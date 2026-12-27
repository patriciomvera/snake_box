import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2576148 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 15369453626) (lf 155659) (lf 155659)) (lf 7046766601) (lf 1504245711217672206) (lf 3195139)) (node (node (lf 43433863667727) (lf 16644874360) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849709) (lf 1540279456911474758) (lf 3227973)) (node (lf 118208171548823) (lf 35737953542169) (lf 13060808269526108487714) (lf 3383707)) (node (lf 15100797073) (lf 11953940565911115726914) (lf 132507057660081) (lf 126454441230366))) (node (node (node (lf 1543626759) (lf 136352327729216) (lf 1543626759) (lf 1543626759)) (lf 12550791339) (lf 62127843434513) (lf 3490065)) (node (lf 113811198828687) (lf 1466419) (lf 66526426882073) (lf 3424599)) (node (lf 17044376608787) (lf 1531963) (lf 1612345298024710182) (lf 131951059927056)) (node (lf 319523) (lf 118211393151111) (lf 16309313747) (lf 14362001443))) (node (node (node (lf 110511187435657) (lf 1015875) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 123709085524113) (lf 3260709)) (node (lf 3422724115) (lf 3825639445) (lf 123709622395033) (lf 3342691)) (node (lf 10671579275) (lf 68723570860061) (lf 136905372803303) (lf 15369175064)) (node (lf 1876137) (lf 13490512009) (lf 2040039) (lf 13087653934))) (node (node (node (lf 13624500363) (lf 136353804124246) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 1744981) (lf 3326259)) (node (lf 17044108140563) (lf 1396146674501828630) (lf 12839492372788570325020) (lf 3539313)) (node (lf 1288046537603203086) (lf 175926223011888) (lf 15168258218) (lf 133051376877596)) (node (lf 127005338443943) (lf 5167996941) (lf 1693419987324829752) (lf 117659958689846)))) (node (node (node (node (lf 1335431) (lf 136351925076026) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 114363102478478) (lf 3293443)) (node (node (lf 87420906365063) (lf 133056342933606) (lf 87420906365063) (lf 87420906365063)) (lf 106114751783057) (lf 14564384979) (lf 3244363)) (node (lf 118208171532435) (lf 106115288719541) (lf 860261) (lf 10939924496)) (node (lf 15100780697) (lf 1876169) (lf 132506990543024) (lf 10604216350))) (node (node (node (lf 9597689991) (lf 14362001475) (lf 9597689991) (lf 9597689991)) (lf 3288703019) (lf 123709085573325) (lf 3244315)) (node (lf 7600842271574581174410) (lf 102816485367955) (lf 53332287234073) (lf 3244381)) (node (lf 32437673615371) (lf 3959775259) (lf 15504007367) (lf 85772107743256)) (node (lf 1368227) (lf 1646665) (lf 1099011914909499570) (lf 15436374118))) (node (node (node (lf 1812062219) (lf 15369617486) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417126) (lf 8855446076609772716176) (lf 3162411)) (node (lf 3422773267) (lf 7852171285) (lf 14832722075) (lf 3506535)) (node (lf 6862900449933387776138) (lf 68723839311917) (lf 136905372803241) (lf 136349643374616)) (node (lf 1026919682631073954) (lf 8560262142083443769480) (lf 1990871) (lf 11677769774))) (node (node (node (lf 42333143965709) (lf 126458870415456) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688749) (lf 5973385237) (lf 3506487)) (node (lf 47832447000599) (lf 100617327796375) (lf 14832803997) (lf 3375481)) (node (lf 1288046537603203086) (lf 12953526449) (lf 16175177933) (lf 10940039198)) (node (lf 127005338427527) (lf 14027432139) (lf 942139) (lf 126456051843126)))) (node (node (node (node (lf 1597579) (lf 113262583201856) (lf 1597579) (lf 1597579)) (lf 8560118009301034123400) (lf 53331750412365) (lf 3482023)) (node (node (lf 113810124972175) (lf 136355548954736) (lf 113810124972175) (lf 113810124972175)) (lf 132503030833297) (lf 1777753) (lf 3457359)) (node (lf 7896026202252887867526) (lf 101717107875993) (lf 1908965) (lf 105562780467216)) (node (lf 12953264273) (lf 1630279) (lf 7852679251) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 1876163) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 132505178595529) (lf 3408159)) (node (lf 10035244958226898321416) (lf 133603213598867) (lf 123709622509769) (lf 3440993)) (node (lf 10671595675) (lf 102816351084699) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 368681) (lf 7047094345) (lf 68727597867093) (lf 16643981347))) (node (node (node (lf 5033385995) (lf 136353267253326) (lf 5033385995) (lf 5033385995)) (lf 97318524510375) (lf 12470512450370236071954) (lf 3359023)) (node (lf 12013723795) (lf 16443154611) (lf 14765605018) (lf 3342697)) (node (lf 10478164998020038606868) (lf 106115557187741) (lf 15906660555) (lf 100066027552796)) (node (lf 30239724199943) (lf 13893214411) (lf 1761463) (lf 133052584837166))) (node (node (node (lf 25839664226311) (lf 15033401440) (lf 25839664226311) (lf 25839664226311)) (lf 62126769446959) (lf 14564368595) (lf 3408193)) (node (lf 30238650327047) (lf 31339772813337) (lf 1585320401323098192) (lf 3506553)) (node (lf 10671595673) (lf 614467) (lf 1974385) (lf 105563719991326)) (node (lf 1384489) (lf 14832771277) (lf 8389566525) (lf 12214829110)))) (node (node (node (node (lf 1105927) (lf 15369502784) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 62127843434569) (lf 3178761)) (node (node (lf 113811198697611) (lf 16644014200) (lf 113811198697611) (lf 113811198697611)) (lf 132504104607889) (lf 53332287348809) (lf 3277139)) (node (lf 10330573028832560988180) (lf 136902151184553) (lf 57731273252903) (lf 117657408552976)) (node (lf 864778000343957648) (lf 118211393167559) (lf 7718199347) (lf 12886237248))) (node (node (node (lf 13356032135) (lf 16241279043) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 132505178595473) (lf 3522847)) (node (lf 14026940559) (lf 3825639475) (lf 136904298930389) (lf 3539297)) (node (lf 12550643867) (lf 102816283967642) (lf 66527500754985) (lf 13087473688)) (node (lf 1417379) (lf 7047028745) (lf 134706483601589) (lf 100067235512366))) (node (node (node (lf 11476787339) (lf 15369683030) (lf 11476787339) (lf 11476787339)) (lf 792729753094504590) (lf 16309215443) (lf 3522863)) (node (lf 14161436819) (lf 1499191) (lf 53332555767837) (lf 3441009)) (node (lf 12684861581) (lf 864795044384964764) (lf 15839543498) (lf 117658213859356)) (node (lf 88858040197222780681601030) (lf 13893197963) (lf 66527500640313) (lf 105565330604086))) (node (node (node (lf 25840603750411) (lf 16108003440) (lf 25840603750411) (lf 25840603750411)) (lf 62126769446953) (lf 16443449557) (lf 3522881)) (node (lf 100615582834835) (lf 66524816023607) (lf 15101305049) (lf 3219847)) (node (lf 10671562897) (lf 1663171) (lf 1657386792527724592) (lf 117658348077086)) (node (lf 3288670217) (lf 1695823) (lf 68726792364093) (lf 113262180548666))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126456320278586) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 114912858300559) (lf 3227907)) (node (node (lf 87420906365067) (lf 1015909) (lf 87420906365067) (lf 87420906365067)) (lf 106114751783081) (lf 1540279456911474710) (lf 3260741)) (node (lf 100615582834823) (lf 66524816023605) (lf 16309346531) (lf 83572547584016)) (node (lf 15101075615) (lf 1679555) (lf 132506789224625) (lf 131951999451166))) (node (node (node (lf 2617368583) (lf 12885917760) (lf 2617368583) (lf 2617368583)) (lf 11745452171) (lf 62128917192781) (lf 3293461)) (node (lf 6420178585566483398790) (lf 63225610018867) (lf 66526963769429) (lf 3473751)) (node (lf 17044376608779) (lf 4094124083) (lf 128108608643271) (lf 133050571571216)) (node (lf 352291) (lf 127007486173319) (lf 16309313715) (lf 14362632278))) (node (node (node (lf 900812294115631238) (lf 1597564) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906250925) (lf 132505178546321) (lf 3309861)) (node (lf 1812127763) (lf 7852204085) (lf 136903761928345) (lf 3359079)) (node (lf 12550660251) (lf 35738221977629) (lf 132506789404873) (lf 126454038577176)) (node (lf 1482925) (lf 14564335817) (lf 2040023) (lf 113261375242286))) (node (node (node (lf 7453250302387237781643) (lf 14362312790) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450033) (lf 5973385299) (lf 3359031)) (node (lf 47830433718291) (lf 1396146674501730326) (lf 15101305045) (lf 3309941)) (node (lf 157232243359766) (lf 175926222979120) (lf 1941613) (lf 136349911810076)) (node (lf 100616656707719) (lf 6241787981) (lf 1121530463204868280) (lf 123157516910646)))) (node (node (node (node (lf 1597575) (lf 12483264570) (lf 1597575) (lf 1597575)) (lf 12416589993) (lf 114363102445710) (lf 3326211)) (node (node (lf 96216999387271) (lf 136354877866086) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607919) (lf 14430134471) (lf 3342667)) (node (lf 100615985488007) (lf 101717107974297) (lf 893029) (lf 95667175669776)) (node (lf 12953297041) (lf 1745101) (lf 132506722107568) (lf 11677319203))) (node (node (node (lf 11208302727) (lf 14362894422) (lf 11208302727) (lf 11208302727)) (lf 4094009387) (lf 132505178595533) (lf 3391773)) (node (lf 7600842271574581174406) (lf 133603213615283) (lf 66526963769369) (lf 3318163)) (node (lf 10404224881745549475850) (lf 103916399648939) (lf 15504007335) (lf 86871619387416)) (node (lf 1400995) (lf 5973286983) (lf 2007157) (lf 16107044899))) (node (node (node (lf 2885804043) (lf 126457662455886) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417102) (lf 1728595) (lf 3244331)) (node (lf 5570453523) (lf 12416622771) (lf 14161633435) (lf 3539303)) (node (lf 33537051025429) (lf 68723839311901) (lf 132506789159081) (lf 10201563160)) (node (lf 1368103) (lf 1663051) (lf 1990839) (lf 15369355310))) (node (node (node (lf 918828892453707914) (lf 131956428636256) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416622121) (lf 7852499029) (lf 3522871)) (node (lf 30238650327059) (lf 828762948696850582) (lf 14832738461) (lf 3424633)) (node (lf 10671579279) (lf 106115490054320) (lf 16175177901) (lf 95668115193886)) (node (lf 8486285992611741450374) (lf 14832738507) (lf 207816020082746) (lf 131953610063926)))) (node (node (node (node (lf 1335443) (lf 117660629778496) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 62127843434573) (lf 3514795)) (node (node (lf 113811198713999) (lf 16107143280) (lf 113811198713999) (lf 113811198713999)) (lf 106114751733905) (lf 53332287348821) (lf 3490127)) (node (lf 7896026205551422750854) (lf 106115288703129) (lf 1941733) (lf 9664225296)) (node (lf 15100747921) (lf 47834058006599) (lf 7852679219) (lf 12482723875))) (node (node (node (lf 13355835527) (lf 15435874371) (lf 13355835527) (lf 13355835527)) (lf 3288702989) (lf 114912858284177) (lf 3440927)) (node (lf 10035389090457605750796) (lf 6863008549520194945170) (lf 123709622509721) (lf 3473761)) (node (lf 10537361555) (lf 103366643826858) (lf 1908841) (lf 102264782405656)) (node (lf 434221) (lf 5436416009) (lf 68727597867061) (lf 16644333688))) (node (node (node (lf 5033517067) (lf 13825441870) (lf 5033517067) (lf 5033517067)) (lf 97318524510351) (lf 14430150867) (lf 3440943)) (node (lf 14161207443) (lf 12685090997) (lf 14094516378) (lf 3244397)) (node (lf 10478164998020038606860) (lf 103916399665309) (lf 15906660523) (lf 102265050841116)) (node (lf 56628540203047) (lf 1679563) (lf 1117025763931635894) (lf 136351119769646))) (node (node (node (lf 25840603766799) (lf 15435874405) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688721) (lf 14832804051) (lf 3440961)) (node (lf 47830836371463) (lf 66524279136309) (lf 193520556802136) (lf 3539321)) (node (lf 10671595665) (lf 680003) (lf 62129454063665) (lf 10603749406)) (node (lf 3825541159) (lf 15906513101) (lf 8389501021) (lf 105565599039546)))) (node (node (node (node (lf 1006706695) (lf 126456722931776) (lf 1006706695) (lf 1006706695)) (lf 11745468587) (lf 44535523123217) (lf 3211529)) (node (lf 96217938911367) (lf 7084346957107568115856) (lf 66526963769431) (lf 3293523)) (node (lf 10330573028832560988168) (lf 136902151184537) (lf 1612345848116297798) (lf 123154966773776)) (node (lf 1008893188419813520) (lf 127007486189767) (lf 63228563054643) (lf 1335363))) (node (node (node (lf 9740205152083657170950) (lf 16241942642) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879686315) (lf 132506252353741) (lf 3178789)) (node (lf 7674638247921714299016) (lf 4094074931) (lf 123709622493337) (lf 3162467)) (node (lf 102815008776339) (lf 1548349) (lf 108807456308923179341512744) (lf 113259898847256)) (node (lf 1482915) (lf 14027399367) (lf 1103514964915290292) (lf 102266258800686))) (node (node (node (lf 13624270987) (lf 126458199326806) (lf 13624270987) (lf 13624270987)) (lf 96768768688294) (lf 14430134419) (lf 3162419)) (node (lf 7748434236364146507923) (lf 31339772796951) (lf 68725987057741) (lf 3457393)) (node (lf 14832607389) (lf 1581121) (lf 15839543466) (lf 123155772080156)) (node (lf 88859811084653856798556166) (lf 1663115) (lf 1693419988130267224) (lf 12214362166))) (node (node (node (lf 43433863536651) (lf 16241279077) (lf 43433863536651) (lf 43433863536651)) (lf 62126769446929) (lf 16443482325) (lf 3547567)) (node (lf 118207768879251) (lf 31339772715033) (lf 15101305041) (lf 3342715)) (node (lf 12953313433) (lf 1728707) (lf 1657386792259289136) (lf 123155906297886)) (node (lf 7046832169) (lf 1504246261309063238) (lf 14020088509751603462204) (lf 117660227125306))))) (node (node (node (node (node (lf 1138823) (lf 131953878499386) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 114363102478534) (lf 3260675)) (node (node (lf 96216999387275) (lf 1876092) (lf 96216999387275) (lf 96216999387275)) (lf 97318524493969) (lf 1540279456911376406) (lf 3293509)) (node (lf 118207768879239) (lf 66524816023593) (lf 8929260084949279064226) (lf 85771570872336)) (node (lf 10537345169) (lf 1679561) (lf 132506990739664) (lf 133051511095326))) (node (node (node (lf 2617434119) (lf 13825065027) (lf 2617434119) (lf 2617434119)) (lf 12550758539) (lf 62128917192777) (lf 3522841)) (node (lf 7600770206283894702214) (lf 92487031319405306755432466) (lf 53332287332377) (lf 3490135)) (node (lf 32437673631771) (lf 4094124059) (lf 15638257863) (lf 136349106503696)) (node (lf 417827) (lf 8486430125394151096454) (lf 16309182643) (lf 15033172003))) (node (node (node (lf 1138699) (lf 117661569302606) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 132506252353681) (lf 3326245)) (node (lf 3422740499) (lf 4094074901) (lf 9150593986187843240136) (lf 3424615)) (node (lf 12550627475) (lf 68723839311925) (lf 132506789404841) (lf 131951596797976)) (node (lf 1876141) (lf 15638077641) (lf 2039991) (lf 117659421818926))) (node (node (node (lf 15944059559947) (lf 15033213024) (lf 15944059559947) (lf 15944059559947)) (lf 35737416622125) (lf 7852433491) (lf 3424567)) (node (lf 30238650343447) (lf 1396146124410372118) (lf 15101305037) (lf 3342709)) (node (lf 157232243359758) (lf 12953559225) (lf 68727060930637) (lf 10469998620)) (node (lf 100617059360903) (lf 5436448781) (lf 1024115) (lf 12214640694)))) (node (node (node (node (lf 1204363) (lf 12885450816) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 113813011087502) (lf 3350935)) (node (node (lf 113809185431687) (lf 15436054630) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849681) (lf 14430134423) (lf 3359055)) (node (lf 118208171532423) (lf 106115288719529) (lf 958565) (lf 100065222246416)) (node (lf 15100780689) (lf 1876173) (lf 1990771) (lf 11678277678))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (lf 3020251149) (lf 114912858316945) (lf 3522845)) (node (lf 7600842271574514024582) (lf 102816619585683) (lf 123709622509781) (lf 3375457)) (node (lf 87421711769747) (lf 103916399648923) (lf 127008828350631) (lf 10939990040)) (node (lf 1466531) (lf 7047028807) (lf 68727597867123) (lf 16241279011))) (node (node (node (lf 5033287691) (lf 131955220676686) (lf 5033287691) (lf 5033287691)) (lf 1360113478899384334) (lf 63227757764691) (lf 3309867)) (node (lf 14161191059) (lf 12685058227) (lf 14765670602) (lf 3211625)) (node (lf 51129237069845) (lf 106115557187765) (lf 9150634525732254580904) (lf 86871887822876)) (node (lf 30239724216359) (lf 1486229663507824650) (lf 1892567) (lf 126455514972206))) (node (node (node (lf 1171471) (lf 133055940280416) (lf 1171471) (lf 1171471)) (lf 62125695688745) (lf 6241820693) (lf 3350935)) (node (lf 47830836371475) (lf 1515577) (lf 1008927826794610844) (lf 3449251)) (node (lf 87421577519247) (lf 1597507) (lf 132507057627309) (lf 100066161770526)) (node (lf 8486322021408760414342) (lf 15906480331) (lf 8389566573) (lf 133053121708086)))) (node (node (node (node (lf 1597587) (lf 123158187999296) (lf 1597587) (lf 1597587)) (lf 25841543503883) (lf 44535523155985) (lf 3547567)) (node (node (lf 96217938911371) (lf 136355683172466) (lf 96217938911371) (lf 96217938911371)) (lf 132504104607913) (lf 66526426882133) (lf 3539279)) (node (lf 1253401) (lf 136902151184565) (lf 2007269) (lf 13087408144)) (node (lf 15101075609) (lf 56630687948871) (lf 64329148424243) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 15436636262) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 132506252353743) (lf 3473695)) (node (lf 10035389090457605750792) (lf 8929043885775664726162) (lf 119311441666201) (lf 3490145)) (node (lf 102814874558603) (lf 103366643826842) (lf 66528037642343) (lf 105563317338136)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 112434676543674628493180980) (lf 1015843))) (node (node (node (lf 11476770955) (lf 123159664394326) (lf 11476770955) (lf 11476770955)) (lf 97318524477583) (lf 16309199059) (lf 3457327)) (node (lf 12013756563) (lf 12685058197) (lf 1810525) (lf 3285391)) (node (lf 12684861595) (lf 103916399599773) (lf 15906463915) (lf 105563585773596)) (node (lf 56628003266567) (lf 1695947) (lf 2039929) (lf 11677958190))) (node (node (node (lf 43432789811215) (lf 15436914790) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446957) (lf 14295916693) (lf 3473729)) (node (lf 47832447049751) (lf 35737953558569) (lf 193520556802128) (lf 3162491)) (node (lf 12953313437) (lf 811075) (lf 1657386792527921232) (lf 13087522846)) (node (lf 7046766631) (lf 15906611405) (lf 8389369917) (lf 12482797626)))) (node (node (node (node (lf 1543577607) (lf 131954281152576) (lf 1543577607) (lf 1543577607)) (lf 12550774955) (lf 62128917192783) (lf 3326217)) (node (lf 113810124955783) (lf 8855234388183685070992) (lf 53332287348761) (lf 3342675)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 1612345848116297766) (lf 15369109520)) (node (lf 1008911880251736208) (lf 118210990497927) (lf 16443662547) (lf 1597603))) (node (node (node (lf 84122371432583) (lf 16643981379) (lf 84122371432583) (lf 84122371432583)) (lf 12684992683) (lf 132505178579089) (lf 3195173)) (node (lf 1204243) (lf 7852171315) (lf 136903762026649) (lf 3260771)) (node (lf 10671579283) (lf 35738222026781) (lf 108807751456828358694338600) (lf 117657945423896)) (node (lf 1417385) (lf 14564270279) (lf 1117027413064843444) (lf 105564793733166))) (node (node (node (lf 11476885643) (lf 131955757547606) (lf 11476885643) (lf 11476885643)) (lf 96768768688270) (lf 16309182611) (lf 3277107)) (node (lf 10182981059645284720658) (lf 31339772698647) (lf 53332555702301) (lf 3482023)) (node (lf 121508719730837) (lf 1441187618913452080) (lf 15839346858) (lf 126454307012636)) (node (lf 100617059377319) (lf 5436448843) (lf 1693419988130267192) (lf 13087719478))) (node (node (node (lf 25840603750407) (lf 16242221170) (lf 25840603750407) (lf 25840603750407)) (lf 106114751783085) (lf 1761367) (lf 3178821)) (node (lf 87421443301511) (lf 66524279136297) (lf 123709823844560) (lf 3391869)) (node (lf 15100797081) (lf 1859779) (lf 132507057856721) (lf 10604027934)) (node (lf 3825541129) (lf 1504246261309063182) (lf 3162371) (lf 123157785346106))))) (node (node (node (node (node (lf 1204359) (lf 133053390143546) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 936862535504150670) (lf 3285391)) (node (node (lf 113809185431691) (lf 131956831289446) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849705) (lf 1540278906820018198) (lf 3342661)) (node (lf 100615985488019) (lf 66524816023577) (lf 827491) (lf 86871082516496)) (node (lf 12953297049) (lf 1745097) (lf 132506990739632) (lf 136350046027806))) (node (node (node (lf 4764917767) (lf 13826023502) (lf 4764917767) (lf 4764917767)) (lf 6862972516324592599178) (lf 62128917192721) (lf 3162395)) (node (lf 7600842263877932630150) (lf 102816619602099) (lf 66526963769417) (lf 3539287)) (node (lf 32437673615379) (lf 3959840795) (lf 15638257831) (lf 9664692240)) (node (lf 811043) (lf 8486466154191170060422) (lf 133605898215603) (lf 15033720928))) (node (node (node (lf 1812045835) (lf 123159127523406) (lf 1812045835) (lf 1812045835)) (lf 1433647) (lf 8265082710607389065360) (lf 3309863)) (node (lf 5570224147) (lf 7852236853) (lf 14832787659) (lf 3457383)) (node (lf 12550627467) (lf 35738221912093) (lf 136905372803273) (lf 133051108442136)) (node (lf 1876149) (lf 15638143177) (lf 1990887) (lf 123156980039726))) (node (node (node (lf 24740957921293) (lf 15369764960) (lf 24740957921293) (lf 24740957921293)) (lf 26941189365777) (lf 6241853525) (lf 3473719)) (node (lf 47830836387863) (lf 12416639155) (lf 15101304989) (lf 3252619)) (node (lf 157232243326990) (lf 12953559217) (lf 13429788191944442740780) (lf 10603487262)) (node (lf 127005875364007) (lf 7315628109) (lf 1024059) (lf 15369420854)))) (node (node (node (node (lf 1335435) (lf 13087801408) (lf 1335435) (lf 1335435)) (lf 15637881001) (lf 1712209) (lf 3449251)) (node (node (lf 96217938927759) (lf 133057014022256) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607917) (lf 972895731106496662) (lf 3440975)) (node (lf 118209782210711) (lf 106115288719513) (lf 1876195) (lf 102264245534736)) (node (lf 15101075613) (lf 1026937276964864194) (lf 7852679267) (lf 12214255651))) (node (node (node (lf 10134610055) (lf 15033983072) (lf 10134610055) (lf 10134610055)) (lf 7315234859) (lf 123709085573321) (lf 3359007)) (node (lf 1187857) (lf 133603213631667) (lf 119311441764505) (lf 3408225)) (node (lf 102815008792731) (lf 103916399583387) (lf 15503777959) (lf 95667712540696)) (node (lf 1859747) (lf 5973352521) (lf 66528306159669) (lf 16241680498))) (node (node (node (lf 2885902347) (lf 133054732320846) (lf 2885902347) (lf 2885902347)) (lf 1360112928808026126) (lf 47834460741651) (lf 3326251)) (node (lf 10403111059) (lf 12148170901) (lf 14765670554) (lf 3309929)) (node (lf 51129237069837) (lf 106115557187757) (lf 9150666052578913616040) (lf 95667980976156)) (node (lf 56628540153895) (lf 13893214411) (lf 1892535) (lf 131953073193006))) (node (node (node (lf 25839664226315) (lf 136354475212896) (lf 25839664226315) (lf 25839664226315)) (lf 35737416622097) (lf 7852433429) (lf 3375425)) (node (lf 47832446984211) (lf 35737953558581) (lf 1843297) (lf 3473785)) (node (lf 87421510402190) (lf 581699) (lf 1080994217999302828) (lf 102265185058846)) (node (lf 8486322024707295297670) (lf 13758980237) (lf 8389566557) (lf 136351656640566)))) (node (node (node (node (lf 873787397950750854) (lf 12885729344) (lf 873787397950750854) (lf 873787397950750854)) (lf 10994520700901422022666) (lf 53331750412361) (lf 3383707)) (node (node (lf 113810124955787) (lf 16241361010) (lf 113810124955787) (lf 113810124955787)) (lf 132503030800529) (lf 48934106603545) (lf 3162451)) (node (lf 48929945346057) (lf 106115288604825) (lf 1892455) (lf 113259361976336)) (node (lf 15101075601) (lf 47834057990151) (lf 7718330419) (lf 12885426211))) (node (node (node (lf 13355901063) (lf 16107044931) (lf 13355901063) (lf 13355901063)) (lf 4094009357) (lf 123709085573265) (lf 3490079)) (node (lf 11879456911) (lf 1482805) (lf 136903762043033) (lf 3514795)) (node (lf 10537361547) (lf 103366643761306) (lf 66527500755017) (lf 10201096216)) (node (lf 1384611) (lf 5973286921) (lf 136905641320661) (lf 1335420))) (node (node (node (lf 10403045515) (lf 14362124374) (lf 10403045515) (lf 10403045515)) (lf 96218744414351) (lf 14295916691) (lf 3506479)) (node (lf 14161240211) (lf 16443220149) (lf 68725987057749) (lf 3375473)) (node (lf 14832345243) (lf 7084401006900703232156) (lf 15235375275) (lf 113260167282716)) (node (lf 56628540137479) (lf 13893197963) (lf 66528305946681) (lf 102266795671606))) (node (node (node (lf 43433863553039) (lf 16107044965) (lf 43433863553039) (lf 43433863553039)) (lf 35737416572945) (lf 14832836821) (lf 3506497)) (node (lf 87421443301523) (lf 35737953558553) (lf 193520556769360) (lf 3187075)) (node (lf 15100797085) (lf 1630403) (lf 1657386792527921200) (lf 113260301500446)) (node (lf 3825606697) (lf 14832738445) (lf 68727329366077) (lf 13087752250)))) (node (node (node (node (lf 2617319431) (lf 133053792796736) (lf 2617319431) (lf 2617319431)) (lf 102816082649227) (lf 53331750412305) (lf 3457297)) (node (lf 113811198697607) (lf 8855301943827363070096) (lf 66526426882121) (lf 3359063)) (node (lf 1269787) (lf 9150418326558640242840) (lf 1612345848116068390) (lf 126453501706256)) (node (lf 1008911880117485712) (lf 127008023109831) (lf 16443662515) (lf 13825761358))) (node (node (node (lf 110510650499207) (lf 16644595832) (lf 110510650499207) (lf 110510650499207)) (lf 15906218155) (lf 132506252353737) (lf 3227941)) (node (lf 1812111379) (lf 4094107701) (lf 136904298930377) (lf 3309923)) (node (lf 102815008776331) (lf 68723839311931) (lf 108807751488355205353373736) (lf 123155503644696)) (node (lf 1482921) (lf 15638012103) (lf 2040051) (lf 11677491246))) (node (node (node (lf 13624369291) (lf 133055269191766) (lf 13624369291) (lf 13624369291)) (lf 96768768655502) (lf 8929188018558074372242) (lf 3309875)) (node (lf 1237015) (lf 1396146674501828646) (lf 68725987057693) (lf 3506545)) (node (lf 1302559) (lf 175926223011896) (lf 129757540335786) (lf 131951865233436)) (node (lf 96218610196615) (lf 6241755211) (lf 1693419988130136120) (lf 113261912113206))) (node (node (node (lf 43432789794823) (lf 16643981413) (lf 43432789794823) (lf 43432789794823)) (lf 97318524526737) (lf 48934106587159) (lf 3195205)) (node (lf 100615985504407) (lf 66524279136281) (lf 1859683) (lf 3416479)) (node (lf 12953313425) (lf 696397) (lf 132507057856689) (lf 15369224222)) (node (lf 7046897705) (lf 1504246261309030414) (lf 3187075) (lf 12483076154))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226e38d82730f8d 0x2276139827b0f79 0x227438582710e21 0x227e20e83fa913b) (w 0x1022450c3c3071d 0x92a451c40d0776 0x1c0436148a580e6 0x18be380862e914f)) (q (w 0x22ae0b188a98cde 0x21ba456c6ed0ca5 0x1d0a457c8690a6a 0x22ce29a88b18956) (w 0x1d1245ac7010cdd 0x22de448886b0956 0xcd245cc0590145 0x10b420448bb819e))) (q (q (w 0x177430886ee917b 0x185433c46ef8d8e 0x1b143768632917f 0x222c45888689183) (w 0xd8c30986769163 0x47c19a48c38c6e 0x231e37686ea918b 0x232e2ee88c98ce6)) (q (w 0x1bac36cc6ed0db1 0x12d625a838e919b 0x1ac2467c7010ca1 0x234e37588d18dda) (w 0x235e2ef88d589ee 0x1ab246cc5350bb5 0x1c0437448db8c5e 0x183c37585de91bb)))) (q (q (q (w 0x237e46d84f68dd7 0x236428d88a70dd1 0x1aac32148e18a6a 0xe04471c1b50d0a) (w 0x177c464836291cb 0x1b1e30886c691cf 0x1942474c8df02c5 0x237433148eb916a)) (q (w 0x23b61ea84cc91bb 0xe3a477c7010dad 0x18e2216c42d0866 0x1b9c36946398c2a) (w 0x159e1c085670d02 0x1b7c310c6b70c41 0x23c611082608da7 0xcda479c1d30491))) (q (q (w 0x9c41b148f58426 0x195436e863491ef 0x1dac110876e91f3 0x23f621384f691f7) (w 0xd8c27b85d90af5 0x23fe33786ad0dae 0x24060d682b1002d 0x5ba32dc6f70cb5)) (q (w 0xbe416f410f821e 0x15d447786c29207 0x241647c81648d87 0xd7c0b2833b1189) (w 0x185c308866f0c6a 0x59a328c6510caa 0x195412648c581ca 0x59c31a89078c22))))) (q (q (q (q (w 0xd8445481669213 0x20ac3d180169217 0x1ee405087de921b 0x244635b86b4921f) (w 0x245627a89138cee 0x1a4a48bc6dd0d21 0x246632b86938d6e 0x13d2307c60f0cc9)) (q (w 0x210c00b491b91b6 0x1e6400b491d8f6e 0x20bc00b4799901e 0x1e5400b47a78f4e) (w 0x10bc1c747958fee 0x247e1cf8404905f 0x12d2417c4e5105d 0x244c1b044af895e))) (q (q (w 0x19563088654896b 0xe3a483c9070ce9 0x50400b49218852 0xdec2664923827a) (w 0x1c04331492586f2 0x24a646e82e2924f 0x19ba495c8c90bbd 0x24be171892d924e)) (q (w 0xb8c498c6130cd1 0x1bb435049338c6e 0x121449bc633126b 0x24ee380869e9273) (w 0x183c319493d8dd2 0x15ec30a86e0927f 0xb9233cc6791283 0x5a4a1c6371262)))) (q (q (q (w 0x19623c8c7dd0f22 0x24d434746158c2a 0x21824a3c485128b 0x252640987e105f2) (w 0x1f8c3f0849b0fdd 0x253649d86ac9297 0x1bf24a7c4f5090a 0x184c31b46fd8dfe)) (q (w 0x22d645a869e8c6f 0x1f8c40a82f910dd 0x184c35a84f492a3 0xd3414181c88c27) (w 0x1fec42c87a30f8a 0x28412e49538482 0xa94303865c92ab 0x1e8c0e446078c82))) (q (q (w 0x19f41c0464190b2 0x22143db81c88f47 0x6d430686448f6f 0xe0416088e28c1b) (w 0x191634683fe8583 0x1ab2471c147066d 0x5ba4abc24d119e 0x25c3cc49598286)) (q (w 0x2576110825a92b7 0x257e09f809502dd 0x19124adc95b1021 0x8842ae46458c2e) (w 0x13d432286ac92c3 0x258e050816e8c8b 0xd824b2c28b06d5 0x1c043464967920e)))))) (q (q (q (q (q (w 0x5824b5c6ad12d3 0x245c31a4161927e 0x216a4b7c3ff12db 0x1a8a4b8c85d0a82) (w 0x22b433249738d8e 0x1f0c4b781668ccb 0xddc1d348ad8ed6 0x25d649c816692df)) (q (w 0x1a3a4bbc76b0f8a 0xcf43b249798dda 0xd2c3ea497b867e 0x14d428f497d8e9e) (w 0x2606461816692ff 0x260e3c687c1002d 0x1e7e413879f002d 0x2644c2c21f04b9))) (q (q (w 0x7ae0d481ea930f 0x16242c383c50a99 0xd3415383329313 0xf0c1e3858a9317) (w 0x263630886da878f 0x263e3e2849b0fa5 0x264611e82450ab9 0x134a4c9c26f06c5)) (q (w 0xd624cac3cb0896 0x12bc247499782b6 0x266e229838e9333 0x22224cec3a10819) (w 0x217a4cfc5cd0b92 0x267e4cf885b0b8e 0x268616582d30669 0x93a4d1c66f06bd)))) (q (q (q (w 0x1bdc2fe49a58cca 0x6d4001863b134f 0x26ae25585de9353 0x217a4d6c17b0e79) (w 0x26c62df89af8b86 0x22544d9c5c910c1 0x172c42f49b59362 0x17243f649b78fc2)) (q (w 0xd824dbc9b70ba2 0xa4dcc24b11d6 0x25ba2fec5ff0bfa 0x23742f045ff8776) (w 0x17fc20449bb85c6 0x185c4d145ff881a 0x11cc27646178cc6 0x6a40d582608cc7))) (q (q (w 0xbdc17c87489347 0x1ee417c87bc937b 0x27060a184ce937f 0x15bc4e1c431071d) (w 0x122c22983f5080a 0x177a245c4d309a2 0xbfc4d549c585fe 0x271e0e985209357)) (q (w 0x27260d7850f0a09 0x272e02e805f0ac1 0x10324e6c5630ab5 0x8fc24549cf87aa) (w 0x27241ea85610ab2 0x111a245c5cd0b92 0x27462c38589078a 0x274e02c805b0ac1))))) (q (q (q (q (w 0x27561b1892d1205 0x17824ebc2f906c5 0x9cc2bd49d991a6 0x23bc34649db884e) (w 0x1846308867491df 0x9724eec03904bd 0x184436d49df8442 0x1b6e17c87708c23)) (q (w 0x27862e085bf0a09 0x278e2e585cf0a09 0x27960a2845b09a5 0x279e1af892d05c1) (w 0xbfc072816105c1 0x27a60a284ce82c3 0x27ae11e824104b9 0x7b24f6c20304b9))) (q (q (w 0x9741308203006a 0x5bc24684d293df 0x252417f89ac93e3 0x115426649ad85b2) (w 0x27d6186836a93e7 0x134a4fbc1430671 0x1a5a4fcc37906f6 0x16b442946978dee)) (q (w 0x20be271882e93f7 0x260a4fec43509f9 0x134a4ffc09d0142 0xefc1084a0187aa) (w 0x9bc39043c18782 0x91c1388a038f9e 0x280e44e8a02940b 0x134a503c2ff1041)))) (q (q (q (w 0x1bb43624a0988b2 0x28361cf840c9417 0xe3a507c4e509a1 0x13942664a1189ca) (w 0xd061a087549427 0x1022494c9290bb9 0xe642024a158142 0x204404e895a942f)) (q (w 0xfae1f584ce92b7 0x153250cc1c3053d 0x286e2c28589041a 0x287625684b1071d) (w 0x284250fc4bf071d 0x12842ef4a1189c6 0x288e15083389443 0x2482512c3db09a5))) (q (q (w 0x284206442f885e 0x289e21a84049243 0x5a32cc9410cb1 0xb82396c7390e5a) (w 0x269c33e47398c1e 0x16f24a0c3810006 0x6dc00b49a785ae 0x28a621f838e836f)) (q (w 0x1d0a157c2af0671 0x12d42794a2b83a6 0x28b635b86de896b 0x13ca517c3d50809) (w 0x181c0da4a31893a 0x28ce15e85930c0f 0x28d60b189370905 0x13ca11cc23911c9))))))) (q (q (q (q (q (q (w 0x28de26a816311b6 0xfac2694a39823e 0x28ee073816287d7 0x1412296c52d1391) (w 0x59a282c5c90b9a 0xd7a51ec2e1127e 0x24ac1af4a3f8696 0x29060a183349257)) (q (w 0x134c521c5570671 0xa542c34a458286 0x12144a684f6948f 0x130425d838e9493) (w 0x98c299858a8977 0x292e18383630bc2 0x28a250fc4b9143d 0xb5c199443b8876))) (q (q (w 0x237c0b242d185a2 0x28a603a841f11bf 0x1782526c12502c5 0x235629a84ab11aa) (w 0x28ec073849d1271 0x266e1bc899a949f 0x10224f6c9ed04c1 0x1ad2528c05f00ae)) (q (w 0x25ac1fd4a2d945a 0x24c43524a5389ee 0x295649f82e09263 0x234635088d109e5) (w 0x296607a8a57890a 0x296e241893702cd 0x3d449cc93902c5 0x297e11282ae94bb)))) (q (q (q (w 0x1c2a530c41709ed 0x80c0f54a63883e 0x146c0fa81d894cb 0x1a9435b86c90a42) (w 0x191c34e84510902 0x182430586ab0cda 0x1efc07980ed0006 0x179c3dd41d98f16)) (q (w 0x7d2533c14503eb 0x28b42ba4a699202 0x1a1c1c04a6b89e6 0x29b608f81628d0f) (w 0x1582537c4d509e5 0x146a538c23f09fe 0x3d40b346c38d86 0x29d60748a4894e7))) (q (q (w 0x1b0a53bc6ad09e9 0x1a9253cc535083a 0x3d44564a7b8d6e 0x103c385876b00ea) (w 0x1f0c27e819302fa 0x263c07a8a3694fb 0x1f142e585bf0f72 0x1dac27187c70b92)) (q (w 0x134c49184cd023e 0x15d2491c7c10f1a 0x1f3c29a88d9119a 0x22fc51f48cd8f9a) (w 0x26fc3a78a378d72 0x5ec0b884f30f7a 0x2a060c8870a94ff 0x16a2335c67b0cd5))))) (q (q (q (q (w 0x29a63e0847b14d2 0x1f1c541ca7d0e5d 0x2a16248898f0942 0x5c5348a67099d) (w 0xf6c3ea878d0f82 0x1012491c9230aa2 0x1b0a533c4090066 0x1124046840d0722)) (q (w 0x112629a8a67081e 0x29e251bca3709e5 0x1f3c22487c3072a 0x107446644498f8e) (w 0x2a0439748cd8f9e 0x1dac1ac8a4f1452 0x1f1419981430272 0x23342b581f5023e))) (q (q (w 0x1f543e98563131e 0x23363e687c5072a 0xfec25080e9128d 0x13f453e840f0e5e) (w 0x1f0c1ca88cd0f8e 0x133c1e5855507aa 0x11e423d859f099a 0x1ee43e685ab0b72)) (q (w 0x1f4c2e487c50b96 0x10d453344798b7e 0x1124538856e8b73 0x11263e685630f96) (w 0x168c2b08331044d 0x251e07a88e8919b 0x179c3dd8a450ed6 0x1dac07a8a38949f)))) (q (q (q (w 0x16a42f387bb148a 0x263c224856b119a 0x133427187d50f8e 0x141c5878d09a6) (w 0x17243e285cb0f72 0x248c23c85bf0fa6 0x227c47785748893 0x128454148cd883a)) (q (w 0x70c2b74a398922 0x29743b581430566 0x138c267811f1472 0x1f3c29a88cd0f8e) (w 0xe2c2b187cb0f1a 0x16fc3e985cb0f72 0x1f143e183950b52 0x29b426742b38b92))) (q (q (w 0x1bb4356863314de 0x121434f86a10e02 0x3a452b46ed81ea 0x133c26a8a7f0e5e) (w 0x1ee4376876b0286 0x1f4c3e2898f03ea 0x26fc14a836a8ddb 0x1adc33482e105da)) (q (w 0x1dac07a84850d4a 0xaac0a1832d0392 0xa843dc87cb0f1a 0x138c2678a3903ea) (w 0x15ac3ea86ed0f8e 0x16a43e183950566 0x11241e5855107aa 0x1ee43e287d308f2)))))) (q (q (q (q (q (w 0x1c2e585c90b7e 0xace2e387cd1246 0xe9a196c41d09e9 0x5921d3c40514ce) (w 0x10742bc444991b6 0x1e3608f894688f3 0xe3c1fa83ed0999 0xace3e587c10566)) (q (w 0x58a466c42709e9 0x64c397492381ea 0x1aec37b867c928f 0x10642d885010702) (w 0x1b242ba88d90a36 0x1c0435b86d70dd2 0x14d4240869f0d4a 0x11541c74419872a))) (q (q (w 0x146a34fc5690cfb 0x1b642ba46a58a6a 0x106424084130d42 0x120a20cc535072a) (w 0xe02350c6b1126a 0x2a1420c46818d02 0xe9c3ea87c3072a 0x1efc1f683f507e6)) (q (w 0x158c3e087c90f16 0x1f3c3e987c50f9a 0xbfc0ca872e8833 0x19f236cc7b9137e) (w 0x16343e087cb0832 0x1ee42e382b30896 0x1a7c2df85c90b96 0xace3e087cb0566)))) (q (q (q (w 0x1ef220cc3d1074d 0xf4c509469f92fa 0x1a1634283809427 0x159a52bc30706bd) (w 0x234c2ed4235846a 0xff44b584f494d3 0x29c620f807514db 0x18d40b24a798796)) (q (w 0xffc348c6910dba 0x51c2694a7d80ea 0x2a0626a84f494ff 0xb82541c0e71491) (w 0x17b44704a8581ea 0x1f3c29a841d0d86 0x1a943e746c38f9a 0x23241af48e18f9a))) (q (q (w 0x25e43624a878bc2 0x294c02683fe8d8b 0x3d438081d90d1a 0x1354537894f0d5a) (w 0x294a0ecc39508c2 0x2972346c5590796 0x50c0fa4701872a 0x28e408f87010ed6)) (q (w 0x172c3dc84e3099e 0xe543ea85bf0fa6 0x1f342e487c50f86 0x25e627188ec8e03) (w 0xd4419a47018e02 0x1f52545c12f1513 0x1f142df83950dda 0x1bb62e587cd0b92))))) (q (q (q (q (w 0x1adc37885ed11b1 0x1ad653584f10d6a 0x13541d387d5081e 0x1bb43e188ed07aa) (w 0x1f343e087cf0a6a 0x1c043e3898f0fa6 0x133a35bc5c90b7e 0x7d20ecc1d90f1a)) (q (w 0x168c0ec876b148a 0x16fc4c7858d09fe 0x172c3dc85c90f8a 0xe542df898f0d1a) (w 0x7663e685c90f8a 0x134c2d1811f149d 0x7643e183d50ab2 0x1adc50d840f0faa))) (q (q (w 0x1f2c38087c7131e 0x172c3dc85bf0566 0xe3a0ecc5c90f8a 0x1f2c3e081d91426) (w 0x1f0c1ca86c28d1b 0x1f5427f83f1074e 0x1f041e98559099a 0x133235bc7c50f9a)) (q (w 0x1adc50d83e907e2 0xe3c34687c7131e 0xacc3e087cb03b2 0x7662df87d30b92) (w 0x227a346c39507f5 0x8f411346b7872a 0x171c0ec46c38656 0x15062a0858483b3)))) (q (q (q (w 0x592376c3071255 0xbdc1b1470180ea 0x27261be89c88f1b 0x7ba296c3770a59) (w 0x14542dd41ef8352 0xad60d682b48b77 0x117a113c1ab044d 0x6a40f6445f86f6)) (q (w 0xe961bb83a483db 0x153a2dec5150b79 0x144c2b7454f8a22 0x1536288854c8adf) (w 0x27fa501c35b1405 0x6bc4f049ff812e 0x278e0d789e293c3 0x14124d3c47b134d))) (q (q (w 0x6b43614505835e 0x14ee284853a8d87 0xf322dac50d0b69 0x68c10b43cd86e2) (w 0x14f6284853c842f 0xa9229fc5090a7d 0xdcc22842a5834a 0x76e0d081da88a3)) (q (w 0x21820d3c1a70a01 0x268c4f74501935a 0x122e4fc848a9347 0xa286c50d1465) (w 0x182c00146098c12 0x180630080028c17 0xa301c6030005 0x18ec0da40038c0a)))))))) (q (q (q (q (q (q (q (w 0x18ee31e81b48c0b 0x6d231ec63f0369 0x19fc1c041b58c86 0xe0634183808c7f) (w 0x17aa321c6fb0bd5 0x1bfc31545eb8dea 0x187e36e861e8c57 0x18b2312c67b0c49)) (q (w 0x1bdc35d462d8cf6 0x189e37b86268cf7 0x17aa324c6f70c91 0x1be430045eb8dee) (w 0x18ee37c863a8c03 0x180a31fc6f90c7d 0x1b9c31e46038dce 0x19fe37386808c7b))) (q (q (w 0xa340c6d50d79 0x1b541c040038daa 0x188e35586228703 0x1822341c6ab0d35) (w 0x1aac34246098d56 0x1876336861c8d0b 0x1982327c66d0c9d 0x19b430546618cda)) (q (w 0x6a60d480168c17 0x5a0ddc1bb002d 0x6ac00b41af835e 0x6b60d680168357) (w 0x5a0dcc1b9002d 0x1da400b466d8f36 0x1aae3d480168d37 0x5a35dc7af002d)))) (q (q (q (w 0x1c2400b46bd8f66 0x2600481c8802f 0x722007c00f0391 0x1e740e440138026) (w 0x141c1ba81a68393 0x141e1be89e0834f 0x269a36ac37d13c5 0xdf428245158a2a)) (q (w 0x6be1be81ae8a0b 0x722336c36d0cd9 0x1dd434d41c99062 0x1aae41a86aa8d37) (w 0x1af235dc83b0d75 0x1c5400b46bd907e 0x14360d2850c802f 0x7643e587c10cf9))) (q (q (w 0x127c24a86848dbb 0x1bd61e985588dcf 0x76415986dd0b42 0x3c00481ac8567) (w 0x1be619e835e8def 0x239237dc30706c5 0x15e229bc5370a72 0x25da308c3610c22)) (q (w 0x182432f46ff80ea 0x177c49e84828e13 0x1da633582e08e2b 0xcd23cdc6910801) (w 0xd24306479d825e 0x22744be83608f53 0xd8c46485e08f5f 0x161413185330f67))))) (q (q (q (q (w 0x1a441fe48318b12 0x20d603a84210d23 0x120c08f844b099d 0x1c52464c0e71476) (w 0x158c2ac471581d2 0x269e11f856e92ef 0x27862ac89ad8ac2 0x6a24f1c0e90905)) (q (w 0xbfc38a49ef8062 0x28ce34286ce8e2b 0x18ec366c6cd0a75 0x293e25086ea8c77) (w 0x1342546c3d509a1 0x17943ea4a8f8286 0xacc549c7d11523 0xb842c985dc952b))) (q (q (w 0x177a54bc60f118e 0x47254cc2e10b2a 0x47c26840438086 0x112c1e584cc9537) (w 0x27861ea89e0953b 0x1cba33cc67906c5 0x6243de889d0df6 0x13da37dc18d031e)) (q (w 0x2a8633b8a9f9222 0x14ea25ac4b50f79 0x173450d453b83fe 0x5c40bd869e9547) (w 0x18fe31f86cc8d3f 0x1b361df83bb0b09 0x2a962c483c50b0d 0x162a553c6830d7d)))) (q (q (q (w 0x140c2ac4aa98532 0xf8c1ef83fa9557 0x134010860a955b 0x1142557c3ff07f6) (w 0x2ac62408485018e 0x31c2288aaf0d39 0xe02063c481090a 0x112c34c81d90752)) (q (w 0x1efc3e484811562 0x14ec2ef4ab38fa2 0x1aa4270453b8bb6 0x15a437a44e18cfe) (w 0xfec02683cc8cff 0x107427b46a987fe 0x15ec1f382348deb 0x1b4211ac5350aea))) (q (q (w 0x244c2794ab58c1a 0x51c5124ab786be 0x51c1ed84d0944b 0x1aa4557868a9573) (w 0x2abe1e583fc8d53 0x13ca55dc5f106bd 0x171c54946a18d42 0x1eec2f387d4957b)) (q (w 0x172c52e87b8957f 0x133c08f81430ed6 0x2af455f87cd072a 0x2afe3e2898f1526) (w 0x294a560c1390669 0x1daa531c17314c6 0x1ee41ca8a6314b2 0x2af43e684d50b96)))))) (q (q (q (q (q (w 0x134c1e587c5131e 0xe141c384ed0272 0x13bc55f8a9303b2 0x29663ea85e70f76) (w 0x1d3c531c4df09e5 0x2aec2ef4abf8272 0x1a9c45f87bd137e 0x1aa4dfc93b0dd2)) (q (w 0x2a9405d856b0316 0x1c2c01f89bf0532 0x1f3c036840f083e 0x1adc20083fb0dba) (w 0x13442e583cb07a6 0x11743e98ab91306 0x2afc35189171526 0x1ac43ea85e70f76))) (q (q (w 0x29642258481126a 0x1f1455e87cd072a 0x24d43588a6f131e 0xe5452c844b0902) (w 0x263c3e28abd0f9a 0xe542e387cc807f 0x296616682b4937f 0x2af619c8a6f866e)) (q (w 0x17245494ac38aaa 0x58a01fc03f158b 0x4d419b4ac79236 0x35c22f4135844a) (w 0xf4c5098ac989a2 0x1202565c38b09ca 0x1ebc3de4acd872a 0x25f64be8a568f5f)))) (q (q (q (w 0x3a43e683950909 0x295e2e587b90b8e 0x1ef43d7897d128d 0x251e10e856e8f5f) (w 0x121237dc6fb0f5d 0x98c0748363116a 0x28e426083c70e5e 0x1142260c43f09fa)) (q (w 0x1fc30584950d3a 0x48c0908485090e 0x125649180f502ce 0x5f439784a114ad) (w 0x18bc49d84950ed6 0x139c3a78a3f0cde 0xfe43c587bf0982 0x1f4c36c87b90566))) (q (q (w 0xfc3e387d10b96 0x3d425086fe892b 0x65c3b5872f0e16 0x12543de8183032a) (w 0x1ee42e387cd072a 0x1f443e287d30b96 0xfc3e387d50bca 0x15844a38558892b)) (q (w 0xd3c10e83368983 0x104c2b285748db3 0x2acc2d888d88827 0x69c35f84130dce) (w 0x1f341ca853511c2 0x229c463898d0b8e 0x19bc33986751276 0x1f4c3df87c90df6))))) (q (q (q (q (w 0x1f542f287d10f8a 0x12543e7803f0f8e 0x10844df88ac8827 0x1cbc38580e700ea) (w 0x60c0ca81970ed6 0x1f4424a87cf0826 0x1f1c1fc87c50bca 0xfe56287d5007e)) (q (w 0x104e27584e9071d 0x15642b083f5134d 0x13a62b48558892b 0xe3a275c547071d) (w 0xf3225ec4c3097a 0xfc445044c38d16 0x15a42c2456588ee 0x1b9e56484cc8d7f))) (q (q (w 0xad219fc33f06bd 0x1bee199833701aa 0x25da37fc60b0d15 0x16ea3c5c5750796) (w 0x8ec14d45bb85ae 0x1f261c38a948f5f 0x1afa450c40f0b15 0x3940b146bf8876)) (q (w 0x22d61f8838e915b 0xcda470c4d51535 0xd141af49478286 0x113c37f83cc92ef) (w 0x1204026802106fe 0x24ec44f83ff018e 0x13c44a786ad12d2 0x16fc549404d883a)))) (q (q (q (w 0xd3c1b5403f807e 0x253e33d86048dff 0xe2c373497d834e 0x23b24d3c9e1092a) (w 0x8fc113447188e2 0x2340438982844f 0x278e24e89e2937f 0x4724d3c3d5134d)) (q (w 0xb64b78037005a 0x134251cca2d0af1 0x11dc2384a578826 0x2a561cd840488e3) (w 0x13ca274c3d109d1 0x73c28e48d391a6 0x47c0b245398a72 0x2b262ca82e0958b))) (q (q (w 0x108c20283911565 0x17b42d88a6b081e 0x1ac449d88c711b2 0x29ae1ea85350d5a) (w 0x1024385845d137d 0x2afc207842709a6 0x179c3dd8a6b09e2 0x163401f87c307aa)) (q (w 0x1022278c7cd0f9e 0x514269470b87b2 0xf4445e47cd88ba 0x22f621589c28f9f) (w 0x10624dfc431142d 0xe2c2624419870a 0x151452344c5870a 0x285e15883389387))))))) (q (q (q (q (q (q (w 0x7642d084e90db9 0x1f54278803f0f86 0x1f142df898f0fa6 0x28ba0ecc5c70b92) (w 0xfc3e181d90862 0x1f143e987d509e2 0x16fc2e4898f0b8e 0x12d236ec7c71526)) (q (w 0x1dac397817b0d3e 0x162c07a80e904c6 0x1b741c883bf090a 0x1ee427986ad1276) (w 0xfc3e181d90862 0x263c3e987d509e2 0x171c2e487c50b7e 0x7663e38a930b96))) (q (q (w 0x1f0a25ac49b09ed 0x7d2278c03f151a 0x137c3a784f10272 0x76426a87c70faa) (w 0x7d653484f683b3 0x15ea278c3f3071d 0x109c47e869f945a 0x1cbe29a857a8dbb)) (q (w 0x18cc2258935090d 0x1f1407a8a7309a6 0xe64036876b14a2 0x1ee44ff89830722) (w 0x1f3453384050812 0x179c3dd83d50b96 0xfc3e187c9085e 0xacc3ea87c10f96)))) (q (q (q (w 0xfe0ec8a910fa2 0xb8a0ecc0e51479 0x98c1b542b38cd6 0x109c51c88fc8733) (w 0x1eee34f84f68e9f 0x85a3e0c1a70a35 0xb023e1c6050c92 0x7dc11983e508d2)) (q (w 0x1f5a119c15302a2 0x28da160c5e70286 0x5fc38643e589be 0x1f2618387ee88d3) (w 0xd823e5c2210671 0xb043f8433d867a 0x1f5628185608583 0xd824c1c5e70fad))) (q (q (w 0x89419c498f8696 0x12ac1838ab693ff 0x25de1818976945b 0x28de132826b0c09) (w 0x28e6132826b0369 0xce2523c14309a5 0x29ae19b8a69859a 0x96a548c41f0e19)) (q (w 0x88419b4a938516 0x2afe4e485609567 0x97a567c5ad0bb5 0x3dc0b74ad18b06) (w 0x149c5684ad3827a 0x27b40f682608a4f 0x2b5601c826095a3 0x35e26880d70999))))) (q (q (q (q (w 0x102a4bac0e712e9 0xaac1994ad78142 0x4fc09d879095b3 0x2b764b583fc95b7) (w 0x1ece13885350f65 0x7b256fc52f03d9 0x14d435a4ae18412 0x23404387908d6b)) (q (w 0x2aac28189ac95c7 0x2aae0f0825a935b 0x2b9619b80d50665 0x1ee4487808f1521) (w 0xa942f385b4921f 0x1b8e15e865f0dc6 0x102e1d0808d0815 0x15e2548c4310809))) (q (q (w 0x18541254ae78ac6 0x19641264ae98426 0x42409e816e8cb3 0x2bb6166835895d7) (w 0x24bc1b14aef8482 0x2bc606881ac925f 0x134c26884731169 0x26a2579c3bb116b)) (q (w 0x87c55e4af58456 0x6ac0d4826095ef 0xddc1bc892095f3 0x24be17b892e95f7) (w 0xad257ec4390e35 0x2bfe19b8339069a 0x1562580c3f50add 0x1cb2113c561044e)))) (q (q (q (w 0x1022581c73d0212 0x1582579c40d15e6 0x158c2ae4b0587aa 0xb941098a22960f) (w 0x19243024a238492 0x1e36138878c9613 0x1bfa585c8eb0491 0x249c16f4b0d851e)) (q (w 0x9142b74b0f8cde 0x2c4e19d89b89623 0x2c5609e80d302dd 0x29fc22f847309a1) (w 0x14006811094ff 0x117e239845e8223 0x25ba58bc1d310d1 0x19c4d44b19877e))) (q (q (w 0x151c2c2406580ca 0x156c1f685609637 0x20142f3889287db 0x2c7e2f38852963b) (w 0x2c8603b80810e0d 0x2c843bb80730e2d 0x2c8e1ca83fe9643 0x1f8a592c4210af5)) (q (w 0x2b7427b4b17962e 0x25d2593c41d15bb 0x3d42414b29872a 0x283e1e98a0e9657) (w 0x2cb63fe85e710e1 0x28f2597c56b0ab5 0x10741fe4b3181ea 0x156c58883369667)))))) (q (q (q (q (q (w 0x2043b84b1187da 0x18243264b359022 0x1c8c144881e966f 0x3c00486ba9673) (w 0x9f40044b3b90fa 0x9f459d4b3d8506 0x9f437b4b3f8506 0x243ca4b418506)) (q (w 0x96a3cac801001e 0x3c00481ab0352 0x15c4f74b438392 0x1e524f7c25d04b6) (w 0x4fc19b47958026 0x2d1e57289ee968b 0xcda5a1c0131685 0x3c34d4b47968e))) (q (q (w 0x1dfc009877f0012 0x3c00987989693 0x1e625a5c8190012 0x4ec0b74b4d8136) (w 0x2545a640f781ee 0x234e46985de969b 0x1e625a7c49b1025 0x134a5a8c13b027e)) (q (w 0xe544094b5381b2 0x171c2e48b559036 0x2d66169833296af 0x816105820504b5) (w 0xcda5adc96b09ed 0x2d625aec21913d6 0x109c4264b598596 0x15ac4c44b5f883e)))) (q (q (q (w 0x10ec2c54b61838a 0x2d964b483fc96c7 0x4345b3c09b02dd 0xc5418c800896d3) (w 0x2dae15a8334862b 0x2bc45b6c0a702dd 0x2dae4d08b6a96df 0x1c8a4fdc9fb109d)) (q (w 0x1f7a5b8c7270b5a 0x8842b04b73872a 0x77c045825896eb 0x86c5974259850a) (w 0xf6c09b84d096ef 0x2de61c58446826f 0x2dee043808d0d35 0x13f25bec5350aed))) (q (q (w 0x110c1c74b7f8876 0x2e0e09c84ce9703 0x1e225c2c9190499 0x128438a4b878bce) (w 0x15a42a1838e8e2b 0x2e261ea84088a87 0x101a5c3cb870edd 0x101e0ac806b07de)) (q (w 0x24c56880bb00aa 0x2ea5c5c20703be 0x7bc0028031080e 0x1022203c2071716) (w 0x1540ac806b07de 0x7bc049825d0176 0x15610384070072 0x56640484a10e65))))) (q (q (q (q (w 0x7be3f784a10e61 0x1cfa103c3c50a9d 0x21ba1e2c49b0942 0xfbe1e28749093a) (w 0x101e42a84ab0e79 0x21822a7c4ab0e55 0x21b25c5c3ef080e 0x20825c6c747093a)) (q (w 0x2d3e2e285d1169e 0x97a5c7c5c70f09 0x29225c8c20d0412 0x87c5784b93872a) (w 0x133a5cac335066e 0x10743ef4b9789aa 0x2043ef4b998fd6 0x141e28785069737))) (q (q (w 0x141236ac50f0da9 0x11ec2dd45058a1e 0x2b7e01c8ade8b77 0x2dea1e2c3c5080d) (w 0x4c37b44078122 0x1b8e2c986e28def 0x150a58dc4311635 0x170c55145438a26)) (q (w 0x2a0e24e8a829547 0x2d8245ac9f91169 0x142429b4b61837a 0x2a400280aa8a6f) (w 0x2ae0e486f68153 0xffa37bc00d15ed 0x2bde1ca841f00ee 0x5223cac8010f29)))) (q (q (q (w 0x2bca0a4c005000e 0x107c393480187aa 0x107c3ab4b7b90a6 0xc241b54b9d8e0a) (w 0x147e1ca851e973f 0x69a5d0c1cb04bd 0x144c2c34ba38d82 0xe544464ba58a22)) (q (w 0x173c0f54ba790a6 0x37c52441eb837e 0x2eae02e89ee9753 0x2eb644685351131) (w 0x211a29ecab50a79 0x1a6a55ac71b0842 0x15ba5d7c09f0132 0x2be25d8c55b07da))) (q (q (w 0x2cf40078bb38026 0x2ed613e82830392 0x2400780130d79 0xf642ff4bb79102) (w 0x263457343d9800a 0x217c2d6886295cf 0x2eee10d825a9773 0x2ef621c84350335)) (q (w 0x2efe1a7834d1685 0x2d1a4fac29513e9 0x16b44424bc18432 0x2cea5e1c88110fa) (w 0x4c35e891d0b5a 0x16b65e18009001e 0x6ba369c6d30169 0x143c004800f0026))))))))) (q (q (q (q (q (q (q (q (w 0x2f1610983329787 0x213a5e3c2a70155 0x10325e4c7230842 0x1f824eec09f13ba) (w 0x2d4c19a41ef83de 0x8845a34b53828a 0xde41c184c09797 0x4843054bcd86fa)) (q (w 0x4e42684bcf8246 0x2f1c1aa833697a3 0x2f56146825c97a7 0x9825e9cbd30671) (w 0x33c19c4bd78116 0x2f6e1ca848697b3 0x2f765d882430ab5 0x1e125efc44b172d))) (q (q (w 0x14d428e4be18bca 0x1e242e58be097c7 0x2f961418aaa97c3 0x2f9e24d85c90ef1) (w 0x15844e984030149 0x2fae0a289ee97d3 0x1de45f6c3950eed 0x2fac50b8a09175e)) (q (w 0xdf427f85510a42 0x72c0ef80b917d2 0x1dac47d895d04ba 0x171c3c085870642) (w 0xd3c1a68b49052a 0x2ebe2d183388ed7 0x19c03485370f0d 0x1ddc21c87070a0e)))) (q (q (q (w 0x54c164846f072a 0x14845d7811f02a2 0x1dcc27f85530a3a 0xb262e387810ece) (w 0x22d2063c395018d 0x10c41ea8561065e 0x16c45f380c70eee 0x1de416485bf0f0e)) (q (w 0x1e043b581d30b92 0x17ec2f287850b8e 0x1dcc3bf85870ac6 0x2f843b6833b0ece) (w 0xd3c1a68b49052a 0x24ec4b486b90c5a 0x1abc37e86ad114e 0x1dec26f840f09ea))) (q (q (w 0xb261a8874d0f12 0xf5445a832f0ab9 0x176c2d880c70eee 0x1e142e487790936) (w 0x15f43c387810bca 0x14cc2a585490a8a 0x25a449d88c70592 0x103c27a86ad0d62)) (q (w 0x2d243b387730efe 0x1e2426f834f069a 0xb263bd83510e9a 0xf545178377074d) (w 0x1ddc20f80c68aa7 0x1cac0c887070aa6 0x17ec2f085b105fe 0x25a449d86fd118e))))) (q (q (q (q (w 0x13cc35686af0d62 0x1dcc2e487790936 0x17943c287810ece 0x15242a285630f0e) (w 0x162c2c485330a96 0x2f843b6833b0592 0xd443a6878909be 0xd3c1a68b49052a)) (q (w 0x16fc3c342c98ef6 0x1de41ca804d0936 0x1dcc2f287850b92 0x16fc3c2404d8ece) (w 0xbb41e0462d8bca 0x154c517829300aa 0x109c46387070bc2 0x13cc35a86b1081e))) (q (q (w 0x1e142e487790936 0x18b43c385e50a6a 0xd345a4804d0eee 0x1e243bd84df069e) (w 0xb243c183510e9a 0x2e3a026c78117c2 0x1e2402680558bca 0xb261108be4809b)) (q (w 0xf062dd84f90bc5 0xbfc25080e91375 0x2d641028bc28b77 0x11f40868b02840b) (w 0x1dae483835c8c5b 0x1dfe00980090355 0x4c00780090f3d 0x77c12d49bb9092)))) (q (q (q (w 0x212c0e987de9607 0x28ce519853e975f 0x1fb25f3c077109d 0x39439e4be98bd2) (w 0x243d34bef81ea 0x1f825f8c00f0026 0x2fce5f7873101ce 0x2fc25fac00f002d)) (q (w 0x243554bf190ce 0x21d643a800f0026 0x242259dc0131675 0x24641fe4bf783a6) (w 0x74c44549198496 0x10e42c54bf98fde 0x2ff6137836097f7 0xe545ffc0810801))) (q (q (w 0x300e07a82e29803 0x17742c7c58f0a39 0x301e18387b2980b 0x6aa604c27106c1) (w 0x211a605c0fb020a 0x2044844c0d8102 0x30460408166981f 0x21b2609c5e910d9)) (q (w 0x260260ac8710bca 0x1b9260bc26f00e6 0x227440e46618cc2 0x23c5ea46e5940a) (w 0x28160398164913b 0x1fea60cc0730ef1 0x179442f4c1b8bce 0x25f62d9897c983b)))))) (q (q (q (q (q (w 0x1ea260fc4d70d09 0x64c39e47a9868a 0x308e02582169843 0x1a1a612cc1d10c5) (w 0x158226bc4db09ae 0x308c1264c2787b6 0x129c5304c238492 0x307e26d8c1e94c3)) (q (w 0x15da546c1391519 0x23da2fbc5dd0bee 0x17cc27a4c299292 0x244433a898d0af2) (w 0x8944714c2b8cee 0x306e60d886291c7 0x217a2b3c3e70acd 0x2144c24c2d8bd2))) (q (q (w 0x30be0c58758930b 0x35a618c09904b9 0xf2c5994c3387aa 0x30de1ea8a66986b) (w 0x16e261cc18910a9 0x2bcc42245b987aa 0xa1c14086409877 0x15a41e8855c987b)) (q (w 0x31062d985dc987f 0x310e2b483d30ab9 0xb924e6c4ff1399 0x65442a4c458396) (w 0x312618b8640988f 0x2522625c4290831 0xeec2c54c4d8b7e 0x314607885fc989f)))) (q (q (q (w 0x2b82629c58d133d 0xc9c0b14c558062 0xc8c39c4c578c5e 0x178a191c1630c66) (w 0x1cf218ec31d0a92 0x107446a4739832a 0x31662df885e91ab 0x147429083ad0a7d)) (q (w 0xf1c1fa838e875b 0xa645fd43c78b12 0x14fe0cb871887eb 0x3ac6284c5b80e6) (w 0xeb60d383ac98a3 0x93262ec2630495 0x1e43044c5f80da 0x2fcc3bc4c6180fa))) (q (q (w 0x60c62d877898c7 0xf1e23b83c698b7 0x267a632c4350b15 0x23e41254c6783a6) (w 0x274c02e8af298d3 0x61439e4c6b8ac2 0x8ec121855c98db 0x162c2b684ea8487)) (q (w 0x10f45c044eb8b12 0xa5c1488640887b 0x2e062f489b68adb 0x13f2450c2631141) (w 0x152c1c74c6f8976 0x31ce02d824298e3 0x31d613780770495 0xa9263bc2f906bd))))) (q (q (q (q (w 0x17bc49547098e12 0x31ee53987d898f3 0x242a4ebc26f13ad 0x179440f4c7d80da) (w 0x32062f2872298ff 0x214249fc93f1805 0x13cc27a849b083e 0x32162f287ec9907)) (q (w 0xcd419c823d06b1 0x180c314812a990f 0x59c47c824e8c53 0x2252644c21311f3) (w 0x1cc4844c8b8bca 0x323e4548164991b 0x32461b78373090d 0x1c22649c221007d))) (q (q (w 0xfa64ac1a50192 0x9dc1b14c9793de 0x2954491427785ea 0x2644f64c9981ea) (w 0x3276039890a9937 0x271a64fc34b0ead 0x8845eb4ca1872a 0x126420b8a4897af)) (q (w 0x27c13043938726 0x328e3078c448933 0x311264ec26f1939 0x311619c825b0542) (w 0x8842c580b917a9 0x328e651863297ab 0x320c279849b0e49 0x1d8c5ce84b49907)))) (q (q (q (w 0x22645bd84b4994b 0x320e6418ca509be 0x2d7c38b841d0e41 0x329e2f286ba994b) (w 0x322c44c4ca9923a 0x1c3417b87029917 0x152414b858a9957 0x9fc12e4cad8872)) (q (w 0x2e6c3b64caf8432 0x26f43e487309737 0x26f450387348f93 0x2fcc074872a937b) (w 0x8745974a0788fa 0x32ce2f2874a9963 0x304265ac5e50e8d 0x32d43a54cb781ce))) (q (q (w 0x32ee2f287b69973 0x1dfe0e4800f0efd 0xa4614882970155 0x26e214bc87d1675) (w 0x1c3259dc26f00ee 0x11e265ec72505f2 0x1a7c196447984e2 0xd2c449469f883a)) (q (w 0x244c47b475f8ebe 0x13643434cbf865a 0x19944814cc189ba 0x17944384665849e) (w 0x33162f387f09987 0x2e160e98b851645 0x2ade24d82f9156d 0x2bda663c0cb0a19))))))) (q (q (q (q (q (q (w 0x2cdc10b4cc992d2 0x332e109824e966f 0x7f62fe81fd0c09 0xd8c666c92d1805) (w 0x31e62fa8c78999f 0x1d7e1af88f70ebd 0x2fd2668c0f50fe1 0x1d825fac0090026)) (q (w 0x32043934cd389be 0x26964d282e49903 0x31a66acaf71115 0x147a66bc9691276) (w 0x126c2f0451f83a6 0x126c5674cd985f2 0x1902567c84f10a2 0xbe44284cdb86a6))) (q (q (w 0xa841724cdd8fbe 0x179c3f94cdf8666 0x338e11d877e99c3 0x592672c17b0f09) (w 0x2043b74ce7824a 0x2c7c3fc4ce98ff2 0x1e542f387b699d7 0x33b62f388968f2b)) (q (w 0x17944034cef8bd2 0x33ce677880b19e3 0x14c06180f1166d 0x15602a8788966f) (w 0x33d61bc83db036d 0x33de1b582990335 0x214267cc395110d 0x2fd267dc73b0956)))) (q (q (q (w 0x12ac44c471d8e3a 0x32dc3c44bf58e96 0x137c3b14cfd8e96 0x1d5c26f88528ec7) (w 0x34062f3870e99ff 0x340e3a5849d10c5 0x1de23b1c7631131 0xa5a682c719140a)) (q (w 0x33f44294d078bca 0x107445b4cfd90c6 0x13bc27984f519f6 0x1c9466a8860916f) (w 0x3426670882299ab 0x33c62e58cef19e1 0x24ec35c86391191 0x2e9a464c4f70d5a))) (q (q (w 0x2044ba8d0b8b9e 0x15c48e4d0d90a6 0x2e2406b84d114ce 0x2326464840f07aa) (w 0xf5408f806d15e5 0x1ae431c8a3b02ce 0x343446484d509e6 0x2214421878901ce)) (q (w 0x2ca2442c49d19e2 0x213c44488c98102 0x127468685cf0bca 0xd345608cf69477) (w 0x15ac5e3877f0612 0xf542ac85610a26 0x28ec08a84ef0daa 0x269a560c5cb110a))))) (q (q (q (q (w 0x28ec5608cf18daa 0x1252560c5cb08fa 0x33de26884d30b4e 0x2aa4686c54b0aa5) (w 0xdac1a88bbd0336 0x33c418682950b9e 0x28ec23e811509de 0x66e4428ac10b96)) (q (w 0x22163fb85e71085 0x1c8a51dcd070f6d 0x2262560c84f083e 0x223a678c8090bce) (w 0x33a2683c8930bca 0x2c9a58fc081163e 0x17944294d0f8102 0x30be26f8c2e9a23))) (q (q (w 0x108c21284a50d0d 0x344e2e58cf2884b 0x218a68ac2a71475 0x34664db8d178bca) (w 0x66e0cd82d90ba2 0x2d96356841f16c9 0x225268dc2250ac1 0x66c5f04d1d8bd2)) (q (w 0x347e0c587288337 0x348639985e70e95 0x276a68fcd1f0e05 0x1b5c2bd49db8a6a) (w 0x347668e88089a47 0x322a692c9db0f0d 0x32d2693c5cb0b8a 0x66e0cd874b0b96)))) (q (q (q (w 0x32d655c845f1449 0x92a694c1ab0ac1 0x1cc6404905920a 0x84c131811f120a) (w 0xd344c58b9f066a 0x2c342e58a3b054e 0x66c18781911a26 0x28ec1a6836a973f)) (q (w 0x8745ee429d853a 0x64414e46ff8dfe 0x344c1238b9f0dfe 0x172c4e4819b061e) (w 0x198c269429d8b9e 0x1bfe1ea866389a2 0x59457b811f109e 0x1ae4356863912d2))) (q (q (w 0x1c8c26f807309e6 0x13bc2f287611112 0x332666486ac973f 0x34ae3938c8310a6) (w 0xf542b0832f0cc5 0x2e7c695888c9a5b 0x2e7e68c85d50936 0xa541b5867f1a5a)) (q (w 0x61c69384ef05b2 0x172c4e48d13061e 0xa740c885d10b9e 0x1254373429d8336) (w 0x2e7c187c38b07a6 0x17440c8829d134e 0xb640c385cb1392 0x66e2e7819b1a4e)))))) (q (q (q (q (q (w 0xa7602780c30c51 0x2e720cdc19b17c1 0x1c8a373cb7b09be 0x25c0b74b9d97ce) (w 0x1b9612386e4973f 0x281a080c1010c59 0xe0c20c462d85b2 0x1afe1c686be8833)) (q (w 0x312a45dc0d11175 0x3465a4a078706 0x26265d2898897c3 0x159a29ec5090a79) (w 0x27e452b450b8a16 0x13ae0e284ea8acf 0x33ca35fc3830d7d 0x2e941e34a5797c2))) (q (q (w 0xc3e33f830e878f 0x32a25f0c5e51239 0x41c08585cb14ae 0x2b7467f4be78336) (w 0x13441e583d50dce 0xa5468a4c4b89aa 0x32d6586836b066a 0x214a66accd510a1)) (q (w 0x107c1fe4acf959e 0x349c5678bb89a4f 0xf2c66a85db16e2 0x84419585330ac2) (w 0xa4018800905d6 0xd346968ba5014e 0x2c344e98cb506ce 0x25a42e789c9061e)))) (q (q (q (w 0x13cc35888c70d5a 0x2f9c0b7806d1896 0x2e2c0ba817f0286 0x91c68985cb0b8a) (w 0x8460cd817b09de 0x1b9e27b86e709e5 0x29fa567c41f1645 0x144c0554b7180b6)) (q (w 0x262e4c5855b0666 0xcd25bcc38716f1 0x8441b28d1305ce 0x17440cd8d130286) (w 0x42c08381aa8423 0x212c4fd88d885cf 0x31741b549fb909a 0xbac35c86c30c2a))) (q (q (w 0x5d404e80310dce 0x5ec2e28b8b02fe 0xb9c0b7806d0426 0x173c4e48b11044a) (w 0x2f3412384ef0b96 0x1b0e0cd8d130422 0x5bc36189a7014d 0x2f34588822505ce)) (q (w 0x91c68985cb1392 0x66c0bf82110b9e 0x8460cd8d130286 0x50c19a86d91a29) (w 0x172c1088365061a 0x66e2e8819b1a26 0x3052108c23f0efd 0x172c0c1819b8336))))) (q (q (q (q (w 0xc360068b70847f 0xd962bd88ef1645 0x1d2c5d38b2112e9 0x1b0e2f289a70f12) (w 0x25d41ca89a7109d 0x1c8c3a3888900e6 0x1b5468c86c30f0a 0x32e2361c2d90b9e)) (q (w 0x1b0c61286e78942 0x10d451746c39916 0x2ee61c88a2e96e3 0x25d41c88b71174d) (w 0x1e24393874b00e6 0x2f9e36185e50b9e 0x22241ca8b71109d 0x1cc4ba83910b9e))) (q (q (w 0x2f9c3c287230e8e 0x322c61286e70d86 0x8fc0cd8197032a 0x8fe09c8a888337) (w 0x1e020cdc5cb0335 0xe543fc46c397da 0x17a43b746e79006 0x2f9e2f4873296e3)) (q (w 0x66a5f6c39510a1 0x245c591419b8b8a 0x31760ac87fa9897 0x7ae16681eb05d5) (w 0x32d61a7834d176d 0x33561a7834d052d 0x2ec268acc911051 0xa0c01f4d19848a)))) (q (q (q (w 0x33ca696c19b1a57 0xfc0ee825b0442 0x34c60ee895c9a5f 0x34b6696819b1a5d) (w 0x262a697c2ad0359 0x126c3fe498b8442 0x262c67947fb8ff6 0x262e4e4836b04fa)) (q (w 0x2f361108bcd168d 0x34b44c5836919e6 0xda62e7819b007e 0x33cc1a782211761) (w 0x66c01f85cf1392 0x15ac5a1436986d2 0xa2c1848989174a 0xda44fa803f12ca))) (q (q (w 0x2efa184c5cf0336 0x66c01f8ba51a62 0x33cc184836706d2 0xc2606b86ba8337) (w 0xda6438849b10c5 0x224a0cdc5cb0335 0x179444c49658bca 0x66e2e8819a9313)) (q (w 0x24124c5c1970e4d 0x304c3fe49f580e6 0x2edc24d8bf09827 0x126c4354bf18c82) (w 0x1fea696c89110ba 0x304c68e849b185a 0x30b63fd88089827 0x1cb2699c1ab1761)))))))) (q (q (q (q (q (q (q (w 0x329a396c799060e 0x1bd44fd4ca794ae 0x13424fdc8c71222 0x2c4269ac3d70282) (w 0x31fc4114d378442 0x19cc4fd867698ff 0x269c19a833b06c2 0x295c65482ad028a)) (q (w 0x31fc13885d11392 0x27ee683803f0336 0x272410f89cb1621 0x32a40a28d369a73) (w 0x27ee4fd89c91a72 0x17444db85e506d1 0x27ec24d84ef05b2 0x35a4fdccf30b96))) (q (q (w 0x27ea69bc3d5092a 0xf6c53f49fb8b96 0xf2c5834d398b96 0x2c4e1098b12960f) (w 0x6aa69dc339066a 0x34f619b8335055a 0xd82573cae70ab9 0x13543504b0b9616)) (q (w 0x1a8626984d10896 0x1c2a69fc8bf11ed 0xf541134d41810e 0x35161118c269a87) (w 0x8846a3c2ad0671 0x6b40d583389a93 0x2540874d4b93f2 0x35361dd83a4821f)))) (q (q (q (w 0x34e6678800d1a71 0x130a2ffc3d50bfd 0xcb435b860b155a 0x17fc428807b072a) (w 0x19bc33b89691222 0x2c2c1b0806d03aa 0x1ec43e982711a76 0x2f4430888b107a)) (q (w 0x352419c82130d7a 0x20fc69e82ad0676 0x66c4108d390d7a 0x1ada03dc9fb1122) (w 0xf54428832d12d6 0x133c26984d50796 0x1af403d8d1d08ba 0x222c44888611a72))) (q (q (w 0x1af203dc5d113f6 0x27ec0a281d5828e 0x172c68e407b80f6 0x213a03dc9fb00f6) (w 0x26840f544c3872a 0x15841bc81ac83d7 0x17fe6a482210672 0x96a261c4c31111)) (q (w 0x309a0eec28703ba 0x204235bc5ff0442 0x82c17547d396aa 0x7041c78aa514ca) (w 0x7ac11e85551476 0xab406984570672 0x134455c8d3d1a96 0x19fc67989f9099e))))) (q (q (q (q (w 0x28b43a3420b9392 0x121467e87d30bca 0x25ae06f82e701f2 0x36c0f5815d06b1) (w 0x36e1568339047a 0x24ec4b58c1d19f9 0x13cc35c86ad0c72 0x3e45c580f905ce)) (q (w 0xcec156833901b6 0x34f42e88d4b07aa 0x33cc4fc8a2509a6 0x1ec10584d5007e) (w 0x130a06dc19b09de 0xe445488ba70bca 0x309424d88d10902 0x13b428985670ba2))) (q (q (w 0x112c26384730ab2 0x13bc10584d501b6 0x1adc4e4807b0cfe 0x101206dc9c919e6) (w 0x179c37340f9917a 0x172c06d415d974e 0x208c26f875481b7 0x11ce0a28ca88417)) (q (w 0x33cc4e480db1396 0x130e4928d2881b7 0x36a35bcb1f170d 0x10e46a040db8b96) (w 0xf5445a8a2e8dcf 0x249616982ea91a3 0xd724b5c3a31391 0x22fc36b86e90bee)))) (q (q (q (w 0x29fa1aec6cb114e 0x10122fbc00d028e 0xa6a202c37706f2 0x144c2c249cb8442) (w 0xefc1d245118a22 0xf5c52884d093f7 0x23dc13889069477 0x1c2e04b870a920f)) (q (w 0x284a532c45b13d1 0x2872244ca1d0912 0x17da1e7c379079e 0x15a450e4a7f87ae) (w 0x247c5138a1b06ee 0xf3e4fe84b1079e 0x318a513c18d0e99 0x65c590462d8c5a))) (q (q (w 0x6bc0dc8d32954b 0x83411d89ca955b 0x8ee2c4855b0b0a 0x5ba4e5c21f15a1) (w 0xfcc2ac4b1f813a 0x19c03488e4983b 0x26f43ec406782a6 0x206c5fb87d880d3)) (q (w 0x1c9a0a9c771166a 0x2d9427a48e580ea 0x1c024dec41f00ee 0x5a5b2c41f1236) (w 0x24cc0b1401780ee 0x318e3528780984f 0xd8a3b4cc570ed1 0x327c4294c578f92)))))) (q (q (q (q (q (w 0x10841398d22993f 0x74c4b34cfd919e 0x1c7c0e9870c9a3b 0x34a60728c109a47) (w 0x1bd2699c21f0355 0xcec5a34d398d5a 0x194269dc35f04c6 0x1fa2328c6650542)) (q (w 0x74c3f549db93b6 0x3944974d41910e 0x24ce4998c109a97 0x1b9421080770cb1) (w 0x24ca6a7c81d0e22 0x34ec1b14d5181ca 0x354e0e98d509a77 0x355607282ff1265))) (q (q (w 0x1e126abc25d007d 0x18b43b64d5994e6 0x74c4d2462d97e6 0x357622584869ab7) (w 0xf226afc937090d 0x1a9a6b0c0330052 0x1b1428f42b38566 0x359601881ec9ac7)) (q (w 0x9726b3c1d3181d 0x216a62ac25b18aa 0x2fde3bc87e117ee 0x59a60ccc190e31) (w 0x9ec4854d6980ea 0x12a43434d6b80ea 0x323c19e4d6d894a 0xf9c2bc433d824a)))) (q (q (q (w 0x108c35686d709ea 0x35be04083fe8847 0x2f4a6b8c4270169 0x31a40b34bd38272) (w 0x25026b9c07318d3 0x7f2236c46d017e 0x30c0238237003a 0x59c05980b502ca)) (q (w 0x2bd2023c2bf00e6 0x30c027802503e6 0x59c0b2824d0496 0x7f615f86390c2a) (w 0x30c012804f0c15 0x30440b2824d0496 0x13e040862f119e 0x14f211bcaa11325))) (q (q (w 0x17e444b42bf83fe 0xd8c0fe83608a7b 0x2fc0b141fd917e 0x222205fc0e10232) (w 0xc4c14b40e18b82 0x2e0c67945f9862e 0x27fe09f89fe9283 0x26da57ac00d1755)) (q (w 0x8844f64bab81ca 0x2a826bbc03f1aeb 0x2a6c4824aa1883a 0x158c1e5855d0426) (w 0x59419486429537 0x185431c804f0496 0x2a6c2bc86e10dae 0x13e1fe87ad1072))))) (q (q (q (q (w 0x16d62da86610549 0x32dc321c1810f09 0x2a6e1a58c088cc3 0x13ca2f5c5eb0f45) (w 0x173442f4d798956 0x28ba6bec49b1af7 0x22921dec3c3077a 0x98c63e43c384e6)) (q (w 0x79447848a5903e 0x126404c81ac98fb 0x2f661568bd8835b 0x2f1c12d8c7304c1) (w 0x2082174c21f05d2 0x11544e04c7381b6 0x2d744f6800e9aff 0x23bc1fe4d81843e))) (q (q (w 0x156c2b58b109b07 0x361e6af81689b0b 0x36263a481930e49 0x2eca6c5cc11007d) (w 0x1062007c00f0012 0x2c6c45e838f0a82 0x1cd407487d88833 0x1a63e480688a83)) (q (w 0x2c6e1fe896d0e01 0x245c2438a9d0801 0x3d43198635126a 0xf2c2004a9d94e6) (w 0x13f420783fc9767 0x363631a84d5122e 0x34ea5e0c2811781 0xcc4784d8f8442)))) (q (q (q (w 0x337666e88109b23 0x364e25080e70905 0x1c3a6cac27b0af1 0x172c626470f832e) (w 0x28fc6cbcc25189b 0x218c27a86b9117e 0x216441584130eb2 0x36661ad838709aa)) (q (w 0x336a461c8c302c9 0x15cc27b4cdb86aa 0x19bc35685e106c6 0x366e319862f118e) (w 0x8641a7827d168d 0xd341a78640968f 0x36763178700869f 0x359612e8d6504b5))) (q (q (w 0x25626cfc2711a95 0x1b439e892f01be 0x22fc6144da184e2 0x135427a86b90b7e) (w 0x3f44868a7f1a6a 0x1dc422814302de 0x3dc0bc8719084e 0x1f840e9835b1b42)) (q (w 0x3de60d806d0f8a 0x288e30a866b1445 0x1ae427a84df10c5 0x1c6413984271446) (w 0x5bc3ac80df02fe 0x3dc409814302ea 0x1f143f081d31836 0x6cc15240f780da))))))) (q (q (q (q (q (q (w 0x233c4938c2305be 0x288e13888f70cde 0x288c1ea858d157d 0x3ac630864d0cbe) (w 0x249c12482e30426 0x1e8447b866f119e 0x21140e985171052 0x3162075c2710102)) (q (w 0x3ac4a4864d9a2e 0x1de43f083211026 0x3ae60d87c501ee 0x197e17f8d171369) (w 0x13d2511c1910e7a 0x218c26f8a63084a 0xb8c5e786691222 0x1cf43168a23184e))) (q (q (w 0x3ac0c581910eb2 0x3dc3bc8c1900fa 0x74c41487a110ae 0x3062075c7c50fc2) (w 0x316c3e240f78306 0x5f4497873c884b 0x30640a1816f01be 0x288e409827100da)) (q (w 0x2afe39e80df125d 0x6043bc8d9f1841 0x215421288131446 0x1f840e98c1b01d6) (w 0x48c62840eb8f8a 0x1e843bc8bf702ca 0x5e4212c7e11052 0x6143ac83470c0a)))) (q (q (q (w 0xbbc32b873d0c6e 0x9344b382f705ea 0x215c4098271120e 0x1f840e985170f42) (w 0x197c1714a238f8a 0x18b446286330c1e 0x5fc0c887790e7a 0x1f143f081d31446)) (q (w 0xee401d465f81d6 0x109c6b886590402 0x9cc12686570c42 0x6d417789069447) (w 0x204c4b38277068e 0x233c33787a110ae 0x288c6238273049a 0x109409186190c12))) (q (q (w 0x341406188290f42 0x74c12686570c6e 0x2fdc07280f10c5a 0x197c38c827301d6) (w 0x1de43f085170f8a 0x11c2138c3884ef 0x61c409890712ce 0x2fdc31682770eb2)) (q (w 0x20a43d088570ef2 0x195c31b86210a2e 0x197c38c8273049a 0x3ac3e287e103a6) (w 0x1e340c18812808f 0x1f1413bc17d0e7a 0x288c30e8686868f 0x741dc811708ce))))) (q (q (q (q (w 0x35c447e865909ea 0xd1c42a84270846 0x2444310882910ae 0x934467866f0cae) (w 0x1f140e9871904e6 0xee42338238803b 0x15e427a80b30402 0x108c6b888fd0cb2)) (q (w 0x195c4888621084e 0x9cc12688cf0dae 0x45c13b8854822f 0x7417182e50572) (w 0x233c307866f008e 0x1c64139824d0ca6 0x215c0e980eb0cbe 0x1f143f088290f42))) (q (q (w 0x216c2e38c24803b 0x31b200ec01d008f 0xad2075c75905ee 0x644316411781b2) (w 0x8e61898c488403 0x1f843bc862d1265 0x2df42f685dc84ef 0x25f42ee43478a6a)) (q (w 0x249c36386e90a3a 0xaec30344238cce 0x177437988bf06be 0x9d613c82750a1a) (w 0x9d428e89cd16f9 0x19d429a88a7131a 0x88469d89b50cde 0x20ac16f82e3018a)))) (q (q (q (w 0x215c3d0832110b6 0x249c3378d8e84eb 0x171c626882b04ea 0x306c00e87e110be) (w 0x141c2ad42759026 0x18660f48498884b 0x2faa13acd1704e9 0x168c3e5833312a6)) (q (w 0x91c2b883211762 0x9d400e8b470442 0x9d66128c1b1056 0x190419982ab1849) (w 0x2d1c12d828312a6 0x91c190882b0442 0x9d40e58c1b003a 0x15c42838bdc8c3b))) (q (q (w 0x72c60d822104b6 0x267a32cc01d04ea 0x218c612858d068e 0x72c110825b04c6) (w 0x19cc463886104ea 0x25246c78675131a 0x7430e88130cb2 0x18ea00ecc1b1056)) (q (w 0x232c51f41fb83f6 0x9d62ea88131292 0xd1e0df82211ac9 0xd841b1834b01d5) (w 0x1ea41af40eb8fc2 0x1cf417b8d6d0c3b 0x136c26f8759030a 0x1f8441487a110ae)))))) (q (q (q (q (q (w 0x47c0a18d048c77 0x197e2098a8c8cb3 0x1de2343c1831a09 0x232e54784d1158a) (w 0x5940b380f1179d 0x2736036895892fb 0x13fc33f867d0b51 0x229c16f851d0542)) (q (w 0xd7c0e9866f124e 0x15142a5894910b6 0x21643f0882b0a92 0x14cc00e885d184a) (w 0x1a0432e467d9026 0x147406282a5034e 0x1a060e982df05c6 0x229c493858d133e))) (q (q (w 0x190411e8b2e9447 0x1a0428e82b709fe 0x16342e3885b03a6 0x19bc45389270a66) (w 0x204c4318321147e 0x19f46268cdb0eb2 0x7442e8c250fc2 0x274211ec33b1836)) (q (w 0x19f6621855d07aa 0x2d941e5811f09a5 0x15f42a98845137a 0x310c1c784550cfa) (w 0x1c6442a88591056 0x14744be8ba28afb 0x194c32b8a0b0c6e 0x137c2be8213049e)))) (q (q (q (w 0x6540c888551832 0xbfc280873d0ef2 0x30942c688290f42 0x21842a5853310c6) (w 0x216c0e982950a92 0x1f8400e885d0a8a 0x1854665857c8a03 0x147442a86cb09be)) (q (w 0x1b0431681a7032a 0x20a43d0897d02ce 0x14cc4318c250b1a 0x216c0e982950a96) (w 0x1f8400e885d0a8a 0x1a022a5cc190ef2 0x183c50585dd0b66 0x2e2c531457d918e))) (q (q (w 0x5ec0c1867d90aa 0x65c0c8867c958b 0x18cc3588ac50a96 0xc843f085010afa) (w 0x14cc4318c250b1a 0x216c60d854910c2 0x1d6400e885d0a8a 0x8f41a7850186a2)) (q (w 0x88462a423d9836 0x254c1a785450a97 0xfc00e885d0642 0x19a33ecc1b047a) (w 0xea429c85b10bde 0x16fc4da854d04ea 0x13fc08f88a70c56 0x156c3e5866f0ce2))))) (q (q (q (q (w 0x2bbc1b08719056e 0x98c1468c3d0afe 0x1e8442b885b1aca 0x30942c687e11052) (w 0x14cc00e885d10c6 0x88433e88130676 0x336c3ac823d007e 0x19e61285c71836)) (q (w 0x19c143820904b5 0x306c11e803f0442 0x1d62033c01d10ba 0x21841a78cdb04ea) (w 0x306c42d89710a8a 0x14cc431801d10ba 0x19ca11ec0670b56 0x204c4a4835f0afa))) (q (q (w 0x30942c683210fc2 0x14e64308c1b10c6 0x16f41c3854d0a02 0xb5c19d85331836) (w 0x140611e851700ce 0x9044c883e909d5 0x151c2db8641071e 0x216441585010a92)) (q (w 0xb5c612801d10ba 0x30f42a543e980ce 0x7442e83e9007e 0x145c03382d71836) (w 0x27645314067847a 0x5d442a8b8b0eb2 0x8f6430818302f6 0x23d216bc3210af9)))) (q (q (q (w 0x194c319824f0cb2 0x171c42d81d305ae 0x2f0438c87c500e6 0x1f8441582390322) (w 0x21744318c250b1a 0x306c0338533003a 0x319c3e2423985da 0x171c1a342d78b1a)) (q (w 0x268408f8c2705ae 0x1de411c862d063e 0x1f841b582ed047a 0x14cc60d8863184a) (w 0x19ba11cc86100ce 0x9d451f85b31446 0x218c61283210fc2 0x8f640985331836))) (q (q (w 0x19cc51188c71881 0x61438c89d70cde 0xc843f0823d0eb2 0x14cc60d8863184a) (w 0x32409542759026 0x58c0b382e10092 0x177437986390cd6 0x28fc51b86270be2)) (q (w 0x3261af897718ae 0x12401185b31929 0x59c17082e30bba 0x18bc49388c702c6) (w 0x2fcc064866f0ce6 0x1f8441487a110ae 0x218c612858d0642 0x204c43085331836)))))))))) (q (q (q (q (q (w 0x8f43ac40c99292 0x19c60d8335025e 0x190410e89468257 0x3243bc812b0556) (w 0x21840338c1b184a 0x252443082751292 0x3245e5803e8193 0x19c60d882b0472)) (q (w 0x108c37786808257 0x14e41a483450be2 0x25245e587c503a6 0x83c42d836b1026) (w 0x218409581f10a8a 0x1f8441587a110ae 0x218c612858d0642 0x14cc60d801d10ba))) (q (q (w 0x4ae61285bf00ce 0x92432b86370cb1 0xcd4109899f03a6 0x83e32082ab0666) (w 0x1f84064828f0532 0x7442e8c250b1a 0x83413180671836 0xcca064c64d0256)) (q (w 0x30f4155820d8442 0x19c09580c9007e 0x306c00e885d184a 0x32601c89ce80cf) (w 0x1c04036884511e2 0x51c3bc890d02ca 0x1f2c08f8143028a 0xcec1b0866f0c5e)))) (q (q (q (w 0x306c61e82ab04c6 0x204c1468719184a 0x83400e885d0516 0x7442e8c3d0556) (w 0x83a095cc1b184a 0xa541478299069e 0x2174612858d0fc2 0x1f141318c1b003a)) (q (w 0x2f14479420d8256 0x3ac33788cf008e 0x1f840df81c30536 0x1f141318c1b10c6) (w 0x83e10688130256 0x1b0436889d70759 0x233c3d48a0b0cde 0x23cc58581f10ca6))) (q (q (w 0x74c199821319c6 0x98c42c87a110ae 0x8e642e856d0e32 0x84c60c812f0671) (w 0x9041ac8b0b12ce 0x218c2b682390676 0x74c409826310ba 0x8406287088473)) (q (w 0x249c6cb82e305be 0x2c2c4b3866f0096 0x83c14d833b01d6 0x8e40df81c3056e) (w 0x163419088290f42 0x306c00e8863184a 0x74c106881304c6 0x4ac3e287e1008e))))) (w 0x43 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,68915929865478614002499726),(9,1026919682631073939),(11,44131105699797614385815567),(14,117659958911062),(16,963870387762241622),(22,569517707961641409315949715604),(31,1425454),(33,4381495706021261461097490666356870),(35,14362132566),(38,8265010643666361106462),(39,3724553878042078718229620873445212446706098190),(42,15503441950),(50,16616688715103144019930474951534026758),(51,128107467423830),(52,1116998272919207993),(61,9150666050926625734753),(84,927837191354318991),(85,1026919683100868776),(95,86448526675474818955157523),(99,465561775529117575319551556915063255744546),(100,113810661818503),(107,14765605011),(109,9150620989088540336225),(112,136905438937190),(117,792346309389260692097780424752),(123,68009973429060337456766991),(124,72846193301955953345216706),(128,968361341193633816),(135,7932924206644854997131),(136,963870386017198219),(139,1089987120515678387),(149,963870387695116374),(154,103366643654795),(155,14765236363),(164,837756402579759239),(169,4665464298171224442130085615886358),(172,9150422813659485626426),(174,1035941176475836487),(176,36572035410387666129330190),(205,16644579511),(211,23757471843),(212,873790146729820294),(213,873792345753075846),(214,512565815771121345115649622159),(215,124804368777350),(218,14905419600110310195234),(219,873791246241448070),(220,873793445264703622),(221,873797843311214726),(228,107214464712872),(234,9150427318912206028920),(236,2066283061724846432270),(237,10847144907794660253702),(238,1085468127255675049),(245,467997858884264306003884032134),(246,1035927981128999046),(247,9150548930945954291766),(250,4464634540575601393744),(253,2271889873848535090615370587144226),(254,8782530966338704686193726175043598),(256,7896075758341933113367),(258,8375664084311025746090),(259,1117024664621293736),(261,864776896872423488),(262,963876435344629846),(264,1067478468093370536),(267,1342104577746755594),(275,1017924578943811722),(281,25942769225122153660684405521167855167062856146970),(282,500916249596007452038377671161135122415682),(283,29319698112935438443733009),(285,72846488512912076565864592),(287,106115422896285),(289,13557440685),(300,788223404620783751),(315,4340886313113935421474037582651430),(328,8892357563211104788625),(331,1089970077414260850),(334,163425616196627736531044589574),(338,11289920815357093109778),(343,1094477526070542490),(345,1544765462204956694),(346,1089971177462849682),(351,297137347494716231541116469282),(352,100066229706806),(356,1040437629345456297),(360,134702725243050),(371,7158160953350030549130),(372,564557181948514960797456326795),(388,8929215034653381017714),(390,8929188004810353401995),(391,133056075317453),(394,9187505475537685807239),(398,9187577559522083152025),(401,18438295717155610424459286),(406,1585329197751697487),(414,2398342468350616248334),(415,1441220604597854264),(416,7084252354570109820987),(430,888878731603387024313852297264),(434,279805884750227058823260405774),(436,1008923972597653593),(448,14794739153262386675778),(457,436896997912944662),(460,106115490054193),(466,1035941177416278150),(467,69521130771167260737863874),(478,14564319433),(480,75264561540101164989128888),(481,11142342353119804121105),(482,1008923974476701785),(483,8892326058356624605360),(486,181424519471114),(487,614091105678909126246164725967),(492,1035945575932084363),(498,4612122915974116999197),(501,14094540954),(502,15168282794),(503,1117015863091470423),(506,1085495067438227601),(514,13960339651),(515,932325396946477086),(517,968388282986668167),(521,1026942224498704541),(524,616566986052641299475461693634),(530,16712040618),(534,8412670175645416308881),(535,8412728724089973891266),(541,8892357587952331268290),(542,8892357580805304238225),(548,194065882890254),(552,1522279351851835410),(559,1089992620221554834),(564,869294794311385104),(566,16617236399593237087901235419493253126),(568,14564368591),(569,1089973924563861638),(572,111225344855148633803726895),(580,1026944424662982850),(581,125358755668122),(586,131956563747018),(588,932341341542989959),(599,8412692696941886718105),(602,1585333595798167632),(605,8412728726838417309849),(606,9187505488733100589209),(608,1080988169074720955),(609,8338919224295212269702),(610,1117015867454570701),(619,123315045737123898500644930),(624,307039356319737415769300418588),(628,132506319446221),(632,8744783628215627874498),(642,1859799),(643,2040035),(645,37480722217142522764345388),(646,4316799350066922192914),(648,16175112400),(650,136355885326525),(655,108202698242195238399959087),(659,8892380109248801398926),(662,133056142303399),(667,2454431560583041301546289728946210),(669,931039717331005828323848421448),(670,1089933789302071357),(671,1013427576855248912),(672,7084369463005371957271),(673,8892398124748299206850),(678,1117020816129196200),(679,5829855740962542395422),(681,1035945575999725768),(690,1026942225639678146),(691,1026931779137937562),(695,131957301805228),(702,69953158878997602000673553393532723247),(711,13208395741161340067878),(726,9150675030637351862389),(730,307044495029234019142147137554),(732,132506252337287),(733,4464580488031405129753),(757,307043587818360484003345612858),(763,1089988771125354635),(764,8929093428119875035250),(766,14351864145614343323654),(767,68311208714765065155330182),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(772,14942159955973048975366),(773,15089733908562725388294),(774,15089887040847405711394),(775,3449143),(776,4169450593402942357552),(777,235851754471504),(778,3547439),(779,170978420686904),(780,1040445325121503367),(782,1012731670813146649329471389730),(783,3481873),(784,3514641),(785,3318037),(786,3547417),(788,163425615864559321056148537350),(789,3416349),(790,963870386419859479),(791,3383583),(795,3514655),(796,3547423),(797,435596990199446067991227401980807037329448),(798,14647165183078376472610),(799,2271889873848535144671761798807592),(800,963869287847886934),(801,1089994814613504030),(802,3579082725451138383886),(804,3186987),(807,3350827),(808,412453301866911401300089199575882694647822),(810,3481903),(812,86446092151167885813399599),(813,3186995),(815,8412647652698604658845),(816,5801368377630819287864423469146137),(817,1008918480274292890),(818,299601136580997818180438376462),(821,3547447),(822,80273610948675),(828,4169432579004432842800),(829,3187043),(831,16175087821),(833,3318099),(834,14942313105852063088706),(835,708169712444666577579755823130),(838,12322888959833724805194),(840,2951834876848101343246),(841,3514703),(843,3187027),(845,711649014735487006),(847,4169432588352093806640),(848,7453178213453494149142),(850,13208413754460270772294),(852,6774522901905032740218755923238930),(853,1035908187906162790),(858,309521583996816496009782427728),(859,927843788423290895),(861,1089951383434608754),(862,1116972981198831736),(863,1085495068646342861),(865,8486430102296889712670),(866,2941263),(867,3481959),(870,132506990485703),(873,13614057440757258764296),(874,1859767),(876,106115422855322),(877,7084261359569871495198),(878,4169432588351825117201),(881,1819518576525467666),(882,1080969473349263407),(883,132505043869835),(885,1896081971361808440),(886,4464634531777360658457),(890,1585329197751664719),(891,8929066404873044705419),(892,1441187618846343197),(893,8929070911221921120426),(894,3416445),(895,1008920129675952282),(896,1288072926217846801),(901,114363102126219),(903,1013416031513165840),(906,4464634531228745654297),(910,810742502202146832),(918,58034047809302028981575737),(919,13577348635934461657136),(924,1013427576855248920),(935,4169450602750334599185),(943,11806997156850951454767),(945,1116978477548707933),(948,130881457249631660283256854),(949,19647258430254539801411598),(959,1026919682631098536),(965,13577821513895402668107),(966,11806425149669825175577),(968,819735405792378934),(970,102266662387880),(972,864771402066083904),(973,2914918868503522131982),(974,846779546229530781),(975,927821796849270862),(977,14315123807345938333762),(979,1008886590141939808),(983,7084346957107501006992),(985,36574175471422335386845231),(987,98967590600828),(989,4169432588351825379376),(992,13209463093723271061574),(993,247605539200120032794440384522),(996,1116992773347090489),(997,102816284008602),(998,133604220297363),(999,113813211979918),(1001,8486466157489234174016),(1002,133606166577322),(1021,8265105217604838694970),(1024,1026934527514329230),(1047,8412728729037776216258),(1048,72846488431799447537066040),(1050,4169319985712931749905),(1082,1035926881885814886),(1090,1597626),(1101,8264925050529462878257),(1102,1085463728873529489),(1103,12322934001327489499206),(1104,132506721067057),(1105,113813011112078),(1106,599221013984257034767646842902),(1107,3383655),(1108,2629919),(1109,176473696845846),(1110,1288059732078313497),(1111,9150621011627119288416),(1112,9150621011629736509529),(1113,69518842983037269615321177),(1114,1026935627563204762),(1115,106394622792125097779667036),(1116,6420237140058287759494),(1117,103366643605651),(1118,8892357580805304344770),(1119,3547457),(1120,2941215),(1121,2398328957551734112270),(1122,1288059732078305294),(1123,3449209),(1124,31133086873890275574669337),(1125,86446313633719801675956238),(1126,1585329197751697425),(1127,3383599),(1128,1026934527917342874),(1129,4464634536726975152184),(1130,36574175471427284128694297),(1131,4464634536726706651192),(1132,13872496542763753201752),(1133,2892063),(1134,3088695),(1135,3579064711049407315982),(1136,13556752411),(1137,12617998475),(1138,648586521364127759),(1139,4464634531777360625712),(1140,3579064711049407315990),(1141,2629935),(1142,14765670607),(1143,3023183),(1144,102816082608270),(1145,11142297321521979711530),(1147,1441214007528063023),(1148,1734183115005848895502),(1149,770202401591640094),(1150,1585329197751664657),(1151,124523824041332732282282032),(1152,8965991420966902775942),(1153,11437526296992653131814),(1154,1771099123350428139534),(1155,4169256925423617753102),(1156,1771099121151404851214),(1157,2398346971950243561486),(1158,963850593868234838),(1159,55011991501149145550733358),(1160,3514721),(1161,2892097),(1162,176478126571600),(1163,3481935),(1164,24181431311148993462222862),(1165,157786428899408),(1166,80273610948732),(1167,1040449725382910154),(1168,932356186829086879),(1169,1288077325875011610),(1170,6973693518111768363158),(1171,3383607),(1172,36574286156372784414244886),(1173,4464634531777360658488),(1174,2629943),(1175,2398324453952576495638),(1176,2810167),(1177,23878351220449002249248790),(1178,3449175),(1179,2810143),(1180,3247018808625449877526),(1181,3383639),(1182,3088727),(1183,10588822942266880737311),(1184,133055672631453),(1185,1292563332980850710),(1186,2810191),(1187,103366643761311),(1189,9150593984536427307062),(1190,2892119),(1191,13097638680886774136866),(1192,9150593972441799458873),(1194,932341891634380959),(1195,1589797059895279630),(1196,102815008735374),(1197,7084265876919165763648),(1198,102816149790886),(1199,842269348257251467),(1200,129755929600175),(1201,932341340804694166),(1202,16107069552),(1203,2398346971951317434382),(1204,3383631),(1205,1089995918286577799),(1206,2744607),(1207,1035945575462789254),(1209,2941271),(1210,3247018808625449869326),(1211,1441220608355999797),(1212,123709354033359),(1213,85766269542459),(1214,1012721392766761445256419581966),(1215,13208413754460270542886),(1216,2398328957551734079502),(1217,102266796220470),(1218,842269899086766219),(1219,932347939015483531),(1220,16643981427),(1221,123708011151376),(1222,3481969),(1223,1441220604597764125),(1224,13557538989),(1225,1441187618644942865),(1226,10335445067),(1227,995401083450196140),(1228,564565645425489045818807885974),(1229,8412683687543608795336),(1230,968387732895285383),(1231,7651246166),(1232,102816753819802),(1233,8486322025257252348046),(1234,16624574905800796888285198),(1235,1090003066387349711),(1236,2028404384168011861222355525255174),(1237,13872496542762679066649),(1238,1094506666350182602),(1239,136905438937174),(1240,16711041110),(1241,136355750281302),(1242,8053997654),(1243,7651115062),(1244,2398346971951317467150),(1245,927840490828922958),(1246,3579082724901046837265),(1247,1085485721589465289),(1248,120960373448863),(1249,1085497268072095913),(1250,13872496542762075086873),(1251,13208332681418425950255),(1252,16242229475),(1253,69520134529876093897367686),(1254,102815008735247),(1255,13893157006),(1256,72846488503903778604712080),(1257,15167774859),(1258,36572404372303933834919974),(1259,11806461178466844139537),(1261,7464496241572475404430595062095889),(1262,932356185352691847),(1263,102816149790862),(1264,131956563632332),(1265,12618009843415447429145),(1266,118211057508499),(1267,2398346976349900914710),(1268,120960373448851),(1269,103915594293390),(1270,96218677321870),(1271,7158129430352400441490),(1272,968384981230633102),(1273,133605428469962),(1274,1771099123350428139537),(1275,102816283967647),(1276,1597594),(1277,1049465170840576134),(1278,1085491220020134095),(1279,102816283877515),(1280,14094557338),(1281,1080959577744744497),(1282,1288055334031802385),(1283,1035951623716331725),(1284,133605092835482),(1285,3449191),(1286,1040449725315760270),(1287,15101173914),(1288,1026944424931295426),(1289,15101214925),(1290,936862535503962271),(1291,1094477525197996179),(1292,8855301946026721869968),(1293,74962293209726508034818248),(1294,8412728726839155589314),(1295,9187505493132019597506),(1296,13872496542762007986201),(1298,14094393483),(1299,1013396787307986972),(1300,3579064710499651502097),(1301,8486186851289478258712),(1302,4464548965583463874585),(1303,13960339654),(1304,1585320401323089945),(1305,2434166482744992868098160277864488),(1306,3247018815222519644182),(1307,117269494144196338226946082),(1308,122105197422654854925770786),(1309,120960239394955),(1310,2066283061724846407694),(1311,1441220604597829661),(1312,103366643826847),(1313,1022428728394137754),(1314,1022432576684834975),(1315,115462278439071),(1316,3579064714900986707990),(1317,931027632500442595834974445593),(1318,1288061931101593622),(1319,15532703509395867631641),(1320,114363102093451),(1321,3579064711052628934726),(1322,1292563883072307222),(1323,16242098315),(1324,1089975025887764626),(1325,3247018815222519611406),(1326,3247018808627060531226),(1327,1094477526070411403),(1328,1585333595798102089),(1329,1585335794821431325),(1330,120960708993171),(1331,114363102478471),(1332,851283146058317978),(1333,102816485294234),(1334,3579082725451138416654),(1335,73146911988722182323912850),(1336,3579082724901046706193),(1337,1288077325875011598),(1338,29319698144468883112124441),(1339,226505905635408),(1340,7489814993672769626129),(1341,3514711),(1342,2951834874649078087697),(1343,1089988771460898955),(1344,193528878342224),(1345,3579060207452397232153),(1346,11437373169657520209951),(1347,4464580488581832212536),(1348,869297544366366874),(1349,869297544366383261),(1350,120960172122269),(1351,120959836577951),(1352,1085481323207401670),(1353,1085473624813813926),(1354,1040445877025063113),(1355,127243907144476693860114454),(1356,7626953570371634206016490371997718),(1357,11806479219254303776797),(1358,66494130168096287231303694),(1359,235851754438736),(1360,1445717609303179343),(1361,8892393618398818992328),(1362,8301962680806012215311),(1363,2908499),(1364,1085495067505336465),(1365,1040428282691272873),(1366,1080970572995838086),(1367,1504313881341321230),(1368,103375628089503363965288518),(1369,103366643802266),(1370,8265069165717538734161),(1371,36573585126071831024336951),(1372,14765482123),(1373,1441220608087564344),(1374,8929066404872709161106),(1375,529884281566592169131521736742),(1376,8929151952371149709393),(1377,73148756757709544305672338),(1379,3579082725447916797974),(1380,93696068076206599713513494),(1381,133056008208589),(1382,12618036865563303231567),(1383,100949106403997718168084494),(1384,8486322025257252274310),(1385,87421443268750),(1386,896312544523829383),(1387,936862535235526815),(1388,1094478076094881962),(1389,6899902026121131114550),(1390,3579064711052628934670),(1391,109413622153383),(1392,1049465169229701254),(1393,7637771781922016583734),(1394,103366643761299),(1395,15680642283243920031792),(1396,1950152650117210126),(1397,118208171499662),(1398,864795044317855900),(1400,873796744135131270),(1401,8412647653798116016270),(1402,873795096478441611),(1403,100949106403997718168330257),(1404,7158124910807975280774),(1405,113812541137055),(1406,8892339564757392293904),(1407,73147133372170714242826386),(1408,131957301944492),(1409,792729753094529159),(1410,15168299178),(1411,11409399883),(1412,11031603344631304355874),(1413,2398346971951317467174),(1414,1085473625619234989),(1415,1445686270402904102),(1416,1080988167933608090),(1417,6973639411135840378894),(1418,116009148244110),(1419,8486511180284925698087),(1420,1049465171377447046),(1421,24181431311139646203895822),(1422,16107651184),(1423,932332544376094855),(1424,927828394320977935),(1425,12322888959833724805134),(1426,13577312602188029493265),(1427,4169401058206027431950),(1428,31133086873890274500878350),(1429,12617969311018801094687),(1430,15033909344),(1432,3209985700644520189966),(1433,12322934001327489499150),(1434,7600923336362504347663),(1435,12462851243135096229352136712359469079),(1436,8929021365024385925136),(1437,2914878330610391531537),(1438,8412584591307564245127),(1439,73147133340642768407642226),(1440,564559297937638673671957897362),(1441,8412526042313250930856),(1442,846779545692659851),(1443,873804443132747949),(1444,810742502202261534),(1445,864790096045736000),(1446,7084337941660231131200),(1447,864791740279365696),(1448,7084391984856363483200),(1449,111063292403859),(1450,8486466149785069477952),(1451,1094480267869478976),(1452,102816753819818),(1453,184174707933264),(1454,842269349196808334),(1455,1080977166776803345),(1456,1117025214175510701),(1457,72846340947976033335263408),(1458,3579082724898160984081),(1459,788217356300238983),(1460,968370137823658119),(1461,73146948904731627220058258),(1462,510083890325488161882828259462),(1463,4178656753193337445729113929236614),(1464,102265185525790),(1465,7600878270131204579382),(1466,124258371461295),(1467,132506319184045),(1468,1008923428546789520),(1469,927820696397815889),(1470,13577348635934797389872),(1471,72846193360509896266252482),(1472,5771845686),(1473,120960373448861),(1474,255041945181199821217651351566),(1475,12483543070),(1476,13960339598),(1477,1117015867252736089),(1478,8929233021562488823895),(1479,127004197142558),(1480,128104850071694),(1481,31133418919791602235465750),(1482,58639839069350577686372486),(1483,14094123101),(1484,8855364996965891448886),(1485,7600878300365559554063),(1486,8929151952371149299727),(1487,932332544376094859),(1488,96768768458791),(1490,16175112368),(1491,1035941172315086919),(1492,5571353607808490274886),(1493,513457638600810519),(1494,1117019159747502185),(1495,8486430115490425069607),(1496,131956563345578),(1497,1504313881274138638),(1498,8412584591307564245134),(1499,1116991675178483832),(1500,13960339527),(1501,96768768712870),(1502,8892272009660182266008),(1503,68915893012529460567990440),(1505,124806650757288),(1506,103366643826731),(1507,8412557571359201657000),(1508,8929151952371149840465),(1509,873801694353686703),(1510,1080967277212729519),(1511,123615100178952994481725446),(1512,120959836577949),(1513,8412557571358597644445),(1514,8892375581457703624849),(1515,842269348726972551),(1516,842273747041968275),(1517,12618036865013211848726),(1518,131956563386538),(1519,10335526995),(1520,80273610948723),(1521,13208413754460270772262),(1522,1040437628540108969),(1523,102264782872600),(1524,133053121257526),(1525,7158178970498392998043),(1526,9150512868060786516039),(1527,963853886832238615),(1528,74961665921321318558793817),(1529,963870386016215063),(1530,1116976278793887833),(1532,9150620988537844391975),(1533,1085495067438088337),(1534,1441187618913378321),(1535,12322780866295170981919),(1536,100949106358957323512569887),(1537,11437373169657520111647),(1538,931039112868091513011654033446),(1539,36574175471422335386771481),(1540,1441214007528095791),(1541,7932973744041330139274),(1542,8265069139324829949967),(1543,2914801762269296582678),(1544,1288072927291629590),(1545,9150675054829426393177),(1546,16242180192),(1547,2398328957001978265617),(1548,7895918111459421577231),(1549,14362820694),(1550,124258841370826),(1551,122408351372412926619615298),(1553,91284893901607603404111910),(1554,16242098262),(1555,2066283055127776673814),(1557,11843372707403870634032),(1558,9150593984536695742522),(1559,64684652445685784689483862),(1560,932341891634380939),(1561,14765645971),(1562,12323339334091253866510),(1563,13960339591),(1565,564565342898841176793141657678),(1567,132505044361386),(1569,16174915754),(1570,767579348133044891700750114838),(1573,15680196381248863199246),(1574,1094492370080809017),(1575,1085495067035623600),(1577,16308289622),(1578,8597218666330316988586),(1579,11807033199947460124720),(1582,9150548933144977547322),(1583,1360165705768886310),(1585,886434587192676242981432901662),(1586,1085495068646301872),(1588,1771099123350428106766),(1589,8412733224940352323723),(1591,68917073743773313179074713),(1592,72846377841457033391915177),(1593,74961887183172657987985472),(1594,11142189240628413808657),(1595,1441218405574606903),(1596,4612231005115496538168),(1597,86445280471873255691771918),(1598,842273747377438855),(1599,16241918016),(1600,16241524752),(1601,106394622638975222121504855),(1602,133053121798198),(1603,7084391996402779259034),(1604,6308998163283954548750),(1605,16644980856),(1606,1771099121151404851217),(1607,176473696845838),(1608,188022327369750),(1609,12550758446),(1610,282270278373146871828672757766),(1611,7158129427602614665262),(1612,3209985700644520189978),(1613,932341341543014539),(1614,2398346971400487747601),(1615,927827290380312637),(1616,108202661326189092844003375),(1617,1292624905967648790),(1618,1080977169931051089),(1619,1089988767366824061),(1620,133050705985670),(1621,6715299469142836846608),(1622,1121528812259319953),(1623,842269349196734606),(1624,132506319282349),(1625,10201489432),(1626,9150454359204419666040),(1627,10551929466763308425241),(1628,16241590296),(1629,98967590600819),(1630,9150404794861318774800),(1631,34155733486838174628380719),(1632,123314123386407213708361757),(1633,15033327712),(1634,12214296630),(1635,4316911943906366947368),(1636,106691504047167206748184593),(1638,11843201539279130247199),(1639,26296534905579585715617823),(1640,819723307741077527),(1641,8928926761944420720733),(1642,8929093430319905046642),(1643,68623707732133345900019043124610875426),(1644,113643491624268673533354039),(1646,9150512907648506642489),(1647,93698687838172068329078806),(1648,105565599539264),(1650,1089977222964330526),(1651,1288061931101593614),(1652,7600896314764337471503),(1653,13825949774),(1654,16241279035),(1655,1982523),(1656,16644522104),(1657,1982650),(1658,111611772813446),(1659,1094506664403820698),(1660,8855473044873370263623),(1661,9150512885652569923662),(1662,11179235872605787774993),(1663,927827291655610446),(1664,102264246083600),(1665,963853891463290969),(1667,16242311280),(1668,12886425664),(1669,927842136874475591),(1670,72846377850465332426825897),(1671,34155733468823776722804767),(1672,13825368142),(1673,1523895),(1674,188030850195478),(1675,14362239062),(1676,1080994217864962218),(1677,124258371461259),(1678,31132238202052500923998222),(1679,869278292845461520),(1680,12483493912),(1681,8486322008206566809616),(1682,7464540800160039567491540285898769),(1683,12322861933837510909966),(1684,10551893424772149927961),(1685,106114751733806),(1686,9150666047630171045977),(1687,7158178974346951868550),(1688,842273747444818089),(1689,7158178969948368552070),(1691,131956563632275),(1692,1855545175393894479),(1694,58639839069354975732777094),(1695,1950120765420929071),(1696,8855473083357954695207),(1697,1017927327722881162),(1698,15168037003),(1699,842273747041992851),(1700,842273747377537171),(1701,2398324453952576544793),(1702,1035942827086372998),(1703,594269252609454745176567570470),(1704,23878351220449002249248793),(1705,31132754692872166214721561),(1706,36572920876629999223037977),(1707,96768432914478),(1708,86447125038209080540717070),(1709,31131869222130632009891854),(1710,1540347076876484630),(1711,1292580927314640918),(1712,8560262142083443318919),(1713,101251374779411120645398575),(1714,8486322025807343861928),(1715,31132754688364718296653846),(1716,1288072926217814033),(1717,34155069282443883503075345),(1718,123314123386405014953541657),(1719,12322785372643577421855),(1721,1771099123350428106769),(1722,102816082632846),(1723,102815679758382),(1724,1585333595798208537),(1725,133056410042454),(1726,8929264529717450252377),(1727,1094495670025805983),(1728,68915671611061580860604555),(1729,1661872248267030542),(1730,1017916331734155418),(1731,26297162157915291007500302),(1732,1117016410699268112),(1733,1288125156241432598),(1734,86748729565011464688320526),(1735,11806790008317904691256),(1736,896319141929336967),(1737,12618117929806504124441),(1738,13577312604387119996945),(1740,66801047699491862306488385),(1741,86744892178375571109584952),(1742,1860030078893899793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576148,get4 s2576148 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576148 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc4938c4d05bd 0xa84409833b06c2 0x84c4a38c188097 0x5ba107cb0b12ce) (w 0x30640978171157e 0x240c4da423980da 0x934329860f047b 0xd2c3ac823904eb)) (q (w 0xaac148804b041e 0x11c0e980210542 0x4ac3e2820d1026 0x163442c87e104c6) (w 0x7442e8863184a 0x74c13a40219836 0xd2c025820e808f 0xd6c0e982390eb2))) (q (q (w 0x19bc493823c8097 0x1634023804b01d6 0x74c60d8863184a 0x35fa023c2a10fc2) (w 0x10f422288551b32 0x2164415858b081e 0x211404087790097 0x18ec27a40eb97f6)) (q (w 0x218c33786ad09ee 0x93c59b83fc8257 0x233c4b4816502ce 0x1de442a812b0c5e) (w 0x162c025840f088a 0x1c645fd884501d6 0x11c132826f04d6 0x306c19088290f42)))) (q (q (q (w 0x19c612801d10ba 0x11e3f081d30042 0xb94075c17f0401 0x30bc27a412b8fc2) (w 0x111442a420d881e 0x19a4488858b041a 0x7442e88630256 0x1ce2106c02100ce)) (q (w 0x26d408f877902c2 0x163422a84cf1382 0x2164415843b0542 0x10d4422807709f6) (w 0x309400e885d0e32 0x11c409820d1836 0x162c3f081d30542 0x84033801d10ba))) (q (q (w 0x14c13387c282c3 0x1dc693824d049e 0x10c41ea88b4841f 0x17ec161820f108a) (w 0x1ab435789690dfa 0xd443ac84df09ea 0xb7c176836b0676 0x185431c866b0cb2)) (q (w 0xc8442c87a110ae 0x83e0e9840f0e32 0xdac5c583151201 0x1d641a88187026a) (w 0x1ae427a84f709be 0x15ac32081f1041e 0x162c20785870ac6 0x204c106816110aa))))) (q (q (q (q (w 0x216441582a1008e 0x7442e8863184a 0x74c01080671836 0x8e44b340478fc2) (w 0x4d60e980af04de 0x211439e82f704ed 0x1c645fd81850096 0x4e45448813026a)) (q (w 0x13d42fa84df0eb2 0x309435c858b081e 0x306c00e885d10c6 0x1f840e9802100ce) (w 0x9dc19d879c8097 0x211439e82f706be 0x7442e8bfb030a 0x1f8401080671836))) (q (q (w 0x9bc11c824c826b 0x74c60d81350e32 0x4d630a88bf0fc2 0x4d43ac8c4d147d) (w 0x22fc4318c251026 0x30443bc41358096 0xb8a0b0c2db02fe 0x4ac422816101d6)) (q (w 0x19c00e885d07ea 0x30ea075c7e103a6 0x1554127806d00ee 0x20ac32c83390426) (w 0x3ac2c3871910b2 0x185431c866b026a 0x306c00e885d0096 0x1f840e9802100ce)))) (q (q (q (w 0x84c07b824e8097 0x47c34340eb8672 0x3ae30a863901d6 0x115403b8aaf0999) (w 0x2d8c20784fb108a 0x3ac34a858b18ca 0x3ae42c882b015e 0x11142c540f78a7e)) (q (w 0x84023804b10aa 0x4ae00e885d00ce 0xccc31b85551195 0x259c126833b0cae) (w 0x319427d884500ee 0x9bc09ac5870b16 0x3dc409812b0e32 0x3094023804b10aa))) (q (q (w 0x19c60d801d10ba 0x11e3f081d30042 0x204c13781d30269 0x162c222871901d6) (w 0x11c155804b10aa 0x309400e885d03a6 0x1f8401080671836 0x2f52023cc2518a6)) (q (w 0x7442e802100ce 0x12e60d80470f8a 0x2bd44f7813b0149 0x168c4e940eb84ba) (w 0x12c07587cb1202 0x88412d825d0062 0x1f14010882b184a 0x2432025cc1b008e)))))) (q (q (q (q (q (w 0x162c4c384030f9a 0x88412d825d0062 0x7442e8c2500ce 0x306c02387c50042) (w 0xd4c5a1401d8096 0x15441d3402186aa 0x141c287837d1436 0x1d458d40478a0a)) (q (w 0x19bc3748a4a8097 0x1f2c01a8af080cf 0x171c5f440f791e2 0x1844f881108257) (w 0x4d664287f080c3 0x87c37b85c71345 0x7c624e84f682c3 0x273a106c7dd01ed))) (q (q (w 0x2e44103420f806e 0x81e2e085310b06 0x23c411cccc50fad 0x32605080c90142) (w 0x284568852f04c1 0x32405089cf047b 0x88c09e879084eb 0x1f9c40080c904ea)) (q (w 0x2c62064c0a10fba 0x1a437c42758a4a 0x3dc4c1427782fa 0x3409e816f0fe2) (w 0x1844d140f78fba 0x1e440a0816f02fa 0x1863eb812b01ee 0x18456d816112bd)))) (q (q (q (w 0x832030c0f70f22 0x1840b78239000a 0x3de0b580618582 0x24ec20089950901) (w 0x9dc0f7866f12d2 0xe542f487ed0b7e 0x60c3ec817d0fd2 0x1b43ef812b003a)) (q (w 0x4ac23e8b808257 0x88450b81348257 0x83606c87ca826b 0x3dc09581350fad) (w 0x18404a809b0f22 0x1860bb80c90ea2 0x1fc207bc5e90fad 0x88450b412b8bca))) (q (q (w 0x4d609587ed0276 0x2ec0b9838500d5 0x1e440ef802b0a9a 0xa3410f825f0b16) (w 0x1c343f58caf113a 0x103c487841f083a 0x1f8c06487df048e 0x1fb42df85c700c2)) (q (w 0x1e4212fc1350256 0x4d44af89590136 0x252c3f1825f1752 0xe5403085c90b7e) (w 0x1f7c3f685c70fd2 0x8e409589b70192 0xdfc22786a880c3 0x25a449d8cd70902))))) (q (q (q (q (w 0x3261ca84f70d5a 0x6c11882c51351 0xd8c05f811903f2 0x284209ac1670236) (w 0x172c68341f9887e 0x66e2e2819a8463 0xd7a09ac13506bd 0x47c455425f9156)) (q (w 0x202417c87f284ef 0xb0e6ac87ec8583 0xb164ff822514dd 0x167419a8515099d) (w 0x92216bc5bf0b3e 0xa1c55542db84e2 0x121c2318450862b 0x654436431f890a))) (q (q (w 0xd1e2b48418868b 0xd821a7c0f51af5 0x35c0db4355991e 0x2e241ea8a3b0066) (w 0xf54635437f945e 0xeb66c18578874f 0xa3e1478295052d 0x9821f4c47d1755)) (q (w 0xfa1fac09b03be 0xf54451440384c2 0x108e10989188833 0x9c419681fd0d71) (w 0x3944c0444f8102 0x28416144eb85ee 0x14560be87848a03 0xc1c3f685c51129)))) (q (q (q (w 0x7f434a804e8a4b 0x21ec41c87ad0102 0x149617b8524809f 0x26ba297c2f913a9) (w 0x5fc3c24539971a 0x152e1e589bc8a7f 0x2a621e88bd0151 0x1c522a6c2251689)) (q (w 0x5ba2b6c5930b32 0xbdc17145839176 0x1b2c3798c048b3b 0x3d46af8a728b3f) (w 0x16ce59188528b57 0x2aa1e3c565078d 0x77412d85658502 0x20d442945b7854e))) (q (q (w 0xd2c64e45bd8e4e 0x206c446875d0e3e 0x224c13888228c4f 0x30444b68bfe8c77) (w 0x329455a886a8c9b 0x19c62f288228cb3 0x223233ec2210ab5 0x209a340c8030bce)) (q (w 0x10841ff4405880a 0xafe1d882be87ff 0x12741d8c0e90909 0x3e429480468d0f) (w 0xe2c27483d10856 0xde42064047870a 0x24243bd437786ee 0x14421e8c86b1136))))))) (q (q (q (q (q (q (w 0x22fc5fe442b886a 0x1abe1978bea8d53 0x1aea358cc7116c5 0x64439146d1828e) (w 0x1c262e88a7e8ddf 0x23da368c1450da1 0x126c2794715961e 0x1ce6146858a8e33)) (q (w 0x34723acc08103f9 0x2a723cec26f00e6 0x15242c547a1872a 0x26c085816e8f53) (w 0xc4417547c38286 0x163a0f1c10303c6 0xfa188c8d90a6a 0x144c108458f83ca))) (q (q (w 0x1e4c3fa86288423 0xc94024801b0296 0x59c05f811b0232 0x22fc31c862506be) (w 0x39c51a84830d4e 0xfc50189668297 0x1afe1c586be8f8b 0x286a1e3cba5078d)) (q (w 0x10d41e747e18a22 0x3e0e4800e879f 0x11a0e4c50903f5 0x4fc6c04047871a) (w 0xb1600682c483f7 0xe9a06dc5d501b5 0x51c18643a78022 0x7ee04a81fa861b)))) (q (q (q (w 0xd52415c2211b09 0x177a1aac07304de 0x2242ac483198e 0xfa189c3170626) (w 0xb5c2d443178102 0xe5403a85aa85af 0x215e07e8b668b53 0x16d242cc5c71035)) (q (w 0xb8415e846f0182 0x3a417f89c50232 0x1a9c33586250942 0x1bd215ec93b0dd2) (w 0x126c469446f9222 0x52e250814a8b6b 0x72236dc6db0ed9 0x244c38c485b84ca))) (q (q (w 0x224e3b8877b06be 0x325244dc0f517b5 0x2a141a180490046 0xd7c53989231806) (w 0x8e45f86390cd6 0x102a1a1c26f13e9 0x13c4204440b885a 0x2e4223442d9146)) (q (w 0x13c64728788888f 0x1dc3c4817f0e4d 0xe5432648a38102 0x1dec6bc87868c9b) (w 0x232e5ee825c9157 0x204246cc21b1ac9 0x34052469f8d3e 0xae464a48e5800e))))) (q (q (q (q (w 0x243e36d878691eb 0x2242160c2c10fad 0x244e3f5881d05f2 0x25261fe8b331569) (w 0x301a4a9cc0d0ef5 0x213439d885119f6 0x204426496d9096 0xbfc46a49718f06)) (q (w 0x1d4c1a5880a91ab 0xa1c2b2497b92f6 0x6b60d682608acb 0x117e268845f09a5) (w 0xf54217882f13e5 0x8442b04983945e 0x4f43cc42118ab2 0x15542c349878282))) (q (q (w 0x944103458792aa 0x14ac2ad42078aae 0x161c2c0820704c2 0x28456b85271242) (w 0x94667c884c840f 0x149e3f480f50f01 0x34e22c3c41d14e9 0x7cc0ed49219276)) (q (w 0x182454282e50c8e 0x49c1ca83970cd6 0x292435c8129064e 0x20e407a84f711d2) (w 0xfa093c5e90f5a 0x3a43a141db83be 0x77e56684830fd2 0x1ffa0f9cd010e4d)))) (q (q (q (w 0x20421cbc8830bce 0x2012323c81d083a 0xa1c3d448e9883a 0x24864908acc8f53) (w 0x26563a985e70ec9 0x221a4d1c5bf19e5 0x149a4d4c84d170a 0x120c2408b2b16e6)) (q (w 0x2142293c4810d86 0x15e420e884b16fa 0x13dc20b84d6935f 0xebc11944d789e6) (w 0x126c2e48c1a8467 0x2766109856093ab 0x2e121b2c53506c9 0x20824f9c07704e6))) (q (q (w 0x1cbe40e881b0e5e 0x19a4facab3007d 0x1b0c63140678942 0x3652501c7830f0e) (w 0x9c42bc4a1b8842 0x28d6478803e9447 0xd8a35fc6bf1439 0xde42b04a1d9856)) (q (w 0x363c51dc22106fa 0x249c56484829497 0xe2c1a34a6f9276 0xedc369857a868f) (w 0x53c05943b7876a 0x109c3108911119a 0x1d46258634829f 0xe3a310cd69083e)))))) (q (q (q (q (q (w 0x11b21dec471077a 0x14142b043b38766 0x11c62df882088db 0x4f450046d38e32) (w 0x4f6408895b08ba 0x13540368b570c89 0x191640a8711083e 0x29164808a4505ad)) (q (w 0x261c53ac45d1a12 0x191404480830f32 0x261e09e8645901e 0x2d542998d630801) (w 0x13ec2e38d611036 0x26c3ec803f09f2 0x179c3f98a450b96 0x20644c38a111046))) (q (q (w 0x4f4409806d101e 0x1f62263c4c70796 0x10844f984f98b96 0xb8a4c3c711103a) (w 0x5f4307854100d2 0x74c12786450ca6 0x172c10985bf0fb2 0xfc2e3881b0ac2)) (q (w 0x131c269845d169a 0x131e09e881300da 0x2dfc40a849b08e1 0x1a3c49a8acd0922) (w 0x206c5aa89870802 0x1e6401f80890b8e 0x112c22e8455169a 0x131c26884cf0796)))) (q (q (q (w 0x204c036880f1032 0x2d845764471827a 0xce454784e70b7e 0x98c1e58815128e) (w 0x9342008af70426 0x1b2430a8693049e 0x1f640e98ca10d96 0x206c4c387110b96)) (q (w 0x256c04d803f0112 0x2d54684806d000e 0x1423884ff0a06 0x11c6409800712b6) (w 0x169c57682450abd 0x179c3f989ff0a9a 0x134432284e71046 0x4f402c805b09a6))) (q (q (w 0x4f453a8798827b 0x5ac2e4880f08e2 0x19240008216827b 0x268a238c6050c0e) (w 0x1cbc10987d9055e 0x18e44c683c314e6 0x1b9435c86b30c2a 0x135454884f5103a)) (q (w 0x1c441ea84d111a2 0x17244098a2f081e 0x20644078983102a 0x13545e8819c898f) (w 0x1ab441084f51346 0x59446f862f0936 0x172440984c7023e 0x28bc40a803f081e))))) (q (q (q (q (w 0xf544c1809f011a 0x1dc4407881900da 0x150601985c7027a 0x2c8c2a6c5c91025) (w 0x157e0b28635122e 0x191626684d50da5 0x112c369c5ab09f1 0xfc60083cb0c8a)) (q (w 0x157c20f87110116 0x18d431789170d5a 0x4f43b8806d02ca 0x1f4c408881b1026) (w 0x22e2a085c70b92 0x1ab40b3847f09e5 0x100434a89690c72 0x134c26783cb09aa))) (q (q (w 0x47c369855f8896 0x4f43b8806d0116 0x17243e988111026 0x31ea045c5410b8e) (w 0x100434a86390b96 0x204c03684d30796 0x297427c46458b92 0x1b4c2258645023e)) (q (w 0x1724409877100da 0x14cc33d87c089f3 0xebc50883c90f46 0x2c8c266840f07ba) (w 0x1e6c50589170796 0x59c08f86330c6a 0x112c23f84630c8a 0x203c40c858d00da)))) (q (q (q (w 0x1dc4014880d102e 0x124440a881b1026 0x17243e9808b09f2 0x171c09e85411022) (w 0x15043e986d30066 0x204c09e877100da 0x1e62019c5c70b92 0x1f2a045c0570266)) (q (w 0x2b467081339202 0x2044019880f07f2 0x16c056c8231402 0xcc045813d09a6) (w 0x118e03685aa875f 0x1f646398a5f1345 0x1dc401987d308c6 0x11fe40a851708fa))) (q (q (w 0xfc26383910da5 0x11fc263c0870132 0x11743cc813709ce 0x1b404583af0896) (w 0x145c09e87710066 0x1dc403684c68117 0x134c2258517027a 0xf74591413780b6)) (q (w 0x1e6c31a83cd122e 0x182c345812519ce 0x4946c380ed01e6 0x1d543b88797101a) (w 0x11fe2d587d8875f 0x1f4c1d787f3055e 0x134c22581371022 0x1b4022805900b6)))))))) (q (q (q (q (q (q (q (w 0x145c23e813d0ee2 0x117405640458116 0x4f401980450f32 0x1e640a28d08808b) (w 0x2164019804500ae 0x172463f40458a9a 0x2b63c583fc8117 0x23b209bc34d15b1)) (q (w 0x200422a81490826 0x42c58f413d870e 0xebe04f8c7c8293 0x104e0cd85cb18fd) (w 0x1c8c0fec07303f9 0x7f2263c8390f0a 0x50c0a441fd84de 0x84c1a18c808293))) (q (q (w 0x47c01f89c90ac2 0x1e221a1c3d508be 0xd0c3c284f98bca 0x172c20983af0b9e) (w 0x10e44d341498292 0x172c2e78b891392 0xd2c3ae4343811a 0xd0c0a443af911a)) (q (w 0xc2c1754149800e 0x4d603c81348617 0xd0e2e881491a25 0x104e2f08d3f0de5) (w 0x104a2a0c2710f75 0x1bb2209c3070942 0x2f640d743c5878a 0x34c0d5454d8ac2)))) (q (q (q (w 0x153419789f909a6 0x172c1ea83430e12 0x172c1a18ca88a9b 0x1534471854d1176) (w 0x6bc0a28d468a9b 0x36c60a46458ac2 0xd6464585cf09ce 0x134469e81eb0b8a)) (q (w 0x88410e819b13f2 0xf542a687090c8a 0x1c2423985cb0686 0x172c67983430b96) (w 0x11ce0d78b048687 0x153606980cf1401 0x272a322cac71659 0x96a369c0050132))) (q (q (w 0x1bb60f282190502 0x1c263e58aed1565 0x118a397c1bf1431 0x22fc55d44638722) (w 0x1e2e2da84f30d72 0x28423ddcaa111ed 0x34642ad47c18736 0x7ec10f8a68901f)) (q (w 0x4dc4e44819972a 0x277c1458bb51196 0x23bc59248598442 0x1cfc2dd886e9197) (w 0x26435e48e38fc6 0x1b8c341845091df 0xb84371c0cb0d07 0x1ae433580e913c6))))) (q (q (q (q (w 0x14fa4c1c6ad1276 0x21643e88b9d0102 0x17341fc887d00da 0x47c331453f99e6) (w 0x21b44de8b650796 0x61c0c881950e46 0x66c3f68d550e8e 0x198c2a5886c930f)) (q (w 0x5fc0a181830e46 0x74c4c3878502ea 0x152e0cd87ed19e6 0xf1c24783bb088d) (w 0x2994068858b09f6 0x2af419c8c5508b6 0x88442c828b17d6 0x20ec43e854b007e))) (q (q (w 0x11f44cf83f90336 0x33cc282867f0b9a 0xbfc15081d8888f 0x5d465c83350f0a) (w 0x1d840c383510272 0x1fb429f844709be 0x225c23e89b50336 0x17e41b5435199e6)) (q (w 0xcbc5338581177a 0x156436881430272 0x213c1ea848b160a 0x21f46798cb106a2) (w 0x23e2197c86d0a0a 0x84c3e881d300e6 0x11f44cf846d16ea 0x36346b443518a0a)))) (q (q (q (w 0xf54427853f088e 0x26d467983510796 0x21f441d848908fa 0x1d1c07281970e46) (w 0x1e140cd87ed032a 0x2332197c32f0306 0x18e4488816511c2 0x158c2ba86e10dbe)) (q (w 0x8d21a8c4270ab2 0x25a425384a30dae 0x213c5998b2714e2 0x109c1a883cb07aa) (w 0x14c211ac87b1072 0x2f745e643518aa2 0x2b9a223c221101e 0x1c0402586350796))) (q (q (w 0x1e1430c884f1792 0xcdc08f89470da2 0x98c1448b390442 0xd6c1648cd5179a) (w 0xa2622389c9111e 0x291c0bf83d5014d 0x3440b7800d000e 0x66c08b82b50276)) (q (w 0x12241a689468913 0x5bc50080a68913 0x45c003800d01a2 0xcc40cd82cb16d6) (w 0x129e244832b02fe 0xf5426f89bd109d 0xcbc22f88970796 0x129c1b5828f0552)))))) (q (q (q (q (q (w 0x5d40bf87610e46 0xcc4195818310da 0x21b2195c7d10912 0x13440c184d5119a) (w 0x246432b83cb1222 0x2f245ce82730496 0x1f44195888f0e46 0x2bfa195c84f0286)) (q (w 0x2dbc19580070426 0x5fc0cd8143058a 0x27435d432b9076 0xcac500880101b2) (w 0x20ec43e8143058a 0x187c059432b8336 0xbc431a81d100ca 0x764608890905f6))) (q (q (w 0x6543b0874701ca 0x21ec41c87ad031e 0x196039819b0fda 0x133c26984d514f1) (w 0x213c5e4806510da 0xa843e882731402 0x36406a80bd0f0a 0x13d2032c32b0e46)) (q (w 0x304431786ad172e 0x217a0e8cac1109e 0x129e07a8489865e 0x1e140cd87ed03a2) (w 0x15241e084ce83a3 0x2254586836b052e 0x1d1c0ec82ff05da 0x1fb40e8886d032a)))) (q (q (q (w 0x36406a82a10336 0xa3c3c2872300e6 0x1944478a010552 0x1f4419580d901aa) (w 0x7460e980e080cb 0x3945008c11109d 0xb843348637051f 0x74417242a981ca)) (q (w 0x225414786330c1e 0x1d1c07282a905fe 0x35406c80650322 0xa840cd87ed0fa2) (w 0x213a032c32b0f0a 0x31a403680811002 0x20ec43e8abd0426 0xdac13180d58336))) (q (q (w 0x1e143f687d101ca 0xad41658a590656 0x298a147c19b00ca 0x53c32b42a98936) (w 0x1cc13983c3120a 0x98c07a80d4829f 0x223c197836b10be 0x1d8455e8213029e)) (q (w 0x1fb40c881870e46 0x65443687850336 0xcac3e8828f0e8e 0x19415a82cb14b2) (w 0x38444a40658336 0xb8417282ff03a6 0x39445686330c1e 0x2b0206ac19b0fda))))) (q (q (q (q (w 0x1ab427a840f186e 0x281444b862f09be 0x6540c8886d0e46 0xa843e880d50e8e) (w 0x1b4408f832b0f0a 0x19603281390ec2 0x39445682ff14a9 0xa3e2078c3681ab)) (q (w 0x137c19684f5109e 0x1ab43688897068a 0xaa443642cb8c5e 0xcae4478489032a) (w 0x1d843e882130786 0xb2c1954345912e 0x64439183450672 0x195444a8065112e))) (q (q (w 0x1d8431786ad0c6a 0x281437742cb830e 0x2f8a195c2cb0fa2 0x194c44781a71416) (w 0x267c0e9824f065e 0x66c3f682c310be 0x1c8c039889502be 0xce44be82130d82)) (q (w 0x1cc0c387610596 0x20e43d681910e46 0x47c0cd87ed0fa2 0xb2e67280650656) (w 0xcae13989571199 0xb0c1a2c40f1235 0x223c2a489b10b16 0x137c44481d30656)))) (q (q (q (w 0x33541b388970b82 0x1e14039819b0fda 0x74c253890889f7 0x1cc070819b0fda) (w 0x13ec1b582630f0a 0x1c8c0bd819510da 0x1f440c387610322 0x53a18dc2cb0636)) (q (w 0x13ec18d888f178a 0x5ec3c2819510da 0x61c0c887610e46 0xb2e03287d10596) (w 0x9a413682b908e1 0x242447c82e505c6 0x18cc307887b0f5a 0x1194341426982ce))) (q (q (w 0x217c6c98a210196 0x225417f81d90b9a 0x9a40e988890b82 0x59c31988c7126a) (w 0xc840cd87ed01ca 0x5fc39141d98e8e 0x222426f81d30656 0x2a2c3b085c1112e)) (q (w 0x7643c2819b0fda 0x235c2f6889684d3 0x1c8c13984270e9e 0x225417f84ab02fe) (w 0x1e140c1886d04d2 0x1940cd87ed03b2 0x1f4444782cb0e8e 0x20040bf8b9c83b3))))))) (q (q (q (q (q (q (w 0x1b441d887d0286 0x2782134c1d90fa2 0x1b443e789cf12d6 0x213c41d887d1002) (w 0x1e1403980810e46 0x1f440ec806d04d2 0x9a65c6848883b3 0xce466a85551385)) (q (w 0x50c5208889148e 0x278c3c283950896 0x18e449d8cb70d0e 0xcbc35c86ad10be) (w 0x9b60cd87ed09e6 0x9a413684df112d 0xb2c0ec874710da 0x65c134c7d100ca))) (q (q (w 0x1ac2136c18b0ec2 0x150c444431b852a 0x98c0e985890b16 0x84c0728d7311f2) (w 0x335452083330f0a 0x66c3f687d10636 0x7e4165874700ca 0x21f441d84e503b2)) (q (w 0x16c4371432b89c6 0x28846c98a8508e3 0x22242e0889505fe 0x24d424487a1112e) (w 0x35a431988c70c1e 0xcac0c1878501ca 0x7643a3819b0fda 0x9b45ce87230596)))) (q (q (q (w 0x1bfa136c7d1109e 0x20ec134884f008e 0x764032823f0ec2 0x122c2a28d0c8657) (w 0xcac1368c65086a 0x21f419a8cd5052a 0x9b2195c1d900ca 0xcac36881d90b72)) (q (w 0x103c5c684f684db 0x9a44278c370912 0x18bc356826d10da 0x1b443c280e502c6) (w 0x1d84195811f0286 0x1940cd87ed047e 0x1960ec82cb0e8e 0x33ca0ecc2b7052d))) (q (q (w 0x11944c1406580ca 0x173449d885f13c6 0x1bd446b88890d5a 0xbfc255841d11aa) (w 0x9a61d38d42847f 0xc22136cd7d1129 0x225a15bc3d5186e 0x17c444b42cb98f2)) (q (w 0xb2c4698a2d0613 0x207c3a383070956 0x4d446242cb80ca 0x1fb40b9878501ca) (w 0x225c1f287610b8a 0x1f4443d88390f5a 0x1fb209ac065103e 0x4d417b832b8b8a))))) (q (q (q (q (w 0x18e43128065103e 0x14e427986b9117e 0xb2c44a874709de 0x213c21c82b6826b) (w 0x278c07482b287cb 0x1e144e0844b136a 0x13543e881d11aa2 0x2254032881f05ee)) (q (w 0x135455c83e503a3 0x4d42e287ed1346 0xf963a382cb112a 0x13443c2811f1159) (w 0x12a42f54489951e 0x1bd450e83e7094a 0x21ec41c841d08f2 0x1f44032881f04e2))) (q (q (w 0x213c1ea848888f3 0x18bc4c6891108f2 0x1e3433786750cee 0x1fb417b83e5111e) (w 0x13544d183210b8a 0x1f441658895026a 0x4d6032881f0e8e 0x8de18384ab046d)) (q (w 0x225426a84891345 0x19bc317823709ea 0xbdc4c986771222 0xb2e3e88065103e) (w 0x217c0e9839f1111 0xe440368687049a 0xb2c2078a2f1712 0x264c33788cf1276)))) (q (q (q (w 0xd0c1ea87ed05ee 0x1c8c1378747109e 0x1f44032881f026a 0x24440e884f48597) (w 0x268c17b89930cee 0x207c20f8237112a 0x225419587d100ca 0x207c391841f046e)) (q (w 0x4d416587d100ca 0x74c62f41358e8e 0x22242e287ed1712 0x19bc467826f0b82) (w 0x1f44032881f1326 0x26fc50841d18e46 0x128442f823787aa 0x20ec43e849109fa))) (q (q (w 0x4d443684350e8e 0xe6c1a880f88597 0xec442f432b870e 0x28bc11b87ed0722) (w 0x319414d834306fe 0x178441885330ad6 0x231c0e888950596 0x264c33786731276)) (q (w 0x1c8c3e8883b10fa 0x10d4032881f0e8e 0x1fb20e8c13510da 0x1d1c0e882f70686) (w 0x207a0e8c065103e 0x14a420642378a4a 0x84c4e4824b00da 0x288c2b1855d0ab2)))))) (q (q (q (q (q (w 0x19d4467898d07aa 0x223c11b89930cde 0x1c8c3e8826f03a2 0x746032881f0e8e) (w 0x1a2c3278cef042d 0x14c1f0822d079a 0x187c12583fd0166 0x19bc33a88cf12d2)) (q (w 0x19440f826f1326 0x213c5ce85250fa2 0x1d1c39187d103a2 0x1d1a029c065103e) (w 0x2ce032881f0a4a 0x1c2c44487c1056d 0x13ac126878503a6 0x2e2451787ed00da))) (q (q (w 0x21b441d887d0686 0x14c207826f026a 0x2cc4c9866f119e 0x1f44032881f0e8e) (w 0x119431f41d18e46 0x271407484830bc2 0x173444a885f0942 0x7340e988890b82)) (q (w 0x19bc49d887b1072 0x207c4c98673118e 0x8de39187d100ca 0x22241ca8bb30ac1) (w 0x1fb42e789b70daa 0x92c1268213046e 0x2f245ce84150836 0x233c4b481d1109e)))) (q (q (q (w 0x14c05989930cde 0x207c3e8872304de 0x26da029c74700ca 0x1d1c3e882d90cc2) (w 0x2ce09a886d00a6 0x284405b83bf18c9 0x111441d8b89145e 0x14c09a886d10fa)) (q (w 0x21b43738445056e 0x1fb20e8c053026a 0x19bc31780b31a52 0x6343c28761147e) (w 0x225c0e8884f0302 0x1d1c09a886d0fa2 0x2ce0298065103e 0x32dc60883e910bd))) (q (q (w 0x223c47b866f0c5e 0x207c3a387d10166 0x21b4029864300ca 0x13ac3c241d1826a) (w 0x2e243f6818100da 0x74442784370686 0x1f44059888f04e2 0x207c3a3813510da)) (q (w 0x1d1c292805300ca 0x2b2a029c065103e 0x225a059c4bb0966 0x22d408f83550696) (w 0x103c21f83fd0796 0x2cc4fe84fd109e 0x1a5403981890ec2 0x21ec0be878503fa))))) (q (q (q (q (w 0x19440f87ad1072 0x21f441d81930e46 0x2c209ac7d100a6 0x85c0d8822d0076) (w 0x180c300864b0c36 0x30c091861f0077 0xd544b38675004a 0xd2c1b0890b1372)) (q (w 0x4d450883a9112e 0x1c8c039826f067a 0x5f40c987610f0a 0x21f441c87ad0312) (w 0x19440f87d11076 0xea058c053022a 0x1f1401280c30246 0x1cc1e1890b06aa))) (q (q (w 0x187c28a803b84e2 0xd2c3378675119e 0x64c3b087231536 0x1eb450884e70752) (w 0x45441d887d1072 0x207c058888f00a6 0x33bc44b87d100ca 0xec1dc80b4826b)) (q (w 0x19bc33a88cf0c3e 0x1b8454d834b0af6 0x1e14263876100e6 0x1c8c0be8189081e) (w 0x33bc09a819309fa 0x21ec41c87ad112e 0x20ec02980b3022a 0x2c4447827110fa)))) (q (q (q (w 0xee3e88065103e 0x113c26a84df009d 0x21ec41c87ad083a 0x207c138803b10da) (w 0x2a6a027c7d100ca 0x13d435c8897117e 0xec43687d1081e 0x2c626a8065103e)) (q (w 0x112c05ac5ab10bd 0x4d61c88a0108b6 0x9b46cd834f1499 0x9a444a89c905f2) (w 0x21b443e88071346 0x1fb4032881f0076 0x6c6027884f0686 0x217c0e982ed199d))) (q (q (w 0xe8423a8889005a 0x2c436888ed0746 0x102440083bd071e 0x21f420c87cf139e) (w 0x207c13880531076 0x1fb41ea87d100ca 0x6c4027884f0686 0x1aec09a8a2e805b)) (q (w 0x23404380b90da2 0x1fb40d8802d00da 0xb6027884f0686 0xb43b0818500a5) (w 0x1c6426a82b6805b 0x1fb2027c03b10da 0xd8c17c80878b9e 0x207c02786b9117e))))))))) (q (q (q (q (q (q (q (q (w 0x10e42e6885f00ca 0x1432046c8950dce 0x9ac59885b519de 0x247c046885f04ca) (w 0xf542ea886d0fa2 0xadc26a8b8900da 0x207c1a187ed05f2 0x30dc35d80bd00ca)) (q (w 0xb4447803b0dce 0x2c60c28662811b 0x272411384e90da2 0x1b9c1ea8c37011a) (w 0xb444780530076 0x14c01d80b0811b 0xd7c2eb84f28163 0x1bf433786ad0bf6))) (q (q (w 0x18c431784df0696 0x47c09c81650ec2 0x21b42ac85630162 0x204032881f0076) (w 0x19fc3e8808d109e 0x225c016888f1392 0x266442f40b199e6 0x132c3cd8391072a)) (q (w 0x14c41d887d023e 0x19fc44487d10102 0xf2c016888f1392 0x93c2be8652817b) (w 0x2af41e482130a66 0x17444cd82f903a6 0x207c3e8848f136e 0x21f4257847d00ca)))) (q (q (q (w 0x2a8a09ac83b00a6 0x4d41ce85d11586 0x4d635d888910fa 0x157c60089451599) (w 0x6c604083950936 0x128c20885370a35 0x19ec26b84f5034e 0x28dc530860d183e)) (q (w 0x25dc132826b1472 0x25a445f87590d5a 0x20e43d684010d2a 0x207c01d886d10f6) (w 0x7463e8808100ca 0x266c22d80410269 0x742020c05310fa 0x123c1c884010d8a))) (q (q (w 0x6c442f84af0082 0x2c41e583db017a 0x21f444b8cf319de 0x14c01d886d1076) (w 0x1f44046884f0102 0x223c4e4867f1112 0x126c2424041805a 0xf6c68d40b1872a)) (q (w 0x217c08280fb0d76 0x18cc49a8cf30162 0x272402080df1822 0xec43680531112) (w 0x1063e8808d109e 0xaec13281c90bb9 0x28f41af83630612 0x20401687ad05f2))))) (q (q (q (q (w 0x18cc46380410a2e 0x18bc3568a610cde 0x213c43687d11822 0x19440f803b011a) (w 0x267a043c041010e 0x21c2e787ed01ea 0x117a020c0410a2e 0x1ab408f8969155e)) (q (w 0x217c24d84f711be 0xec436845308ae 0x20ec43e843d081e 0x10421c884f0102) (w 0x21e3e8802d111e 0x133c1e584d514d9 0x137c53b408d89a6 0x4e40b287610c5e))) (q (q (w 0x33cc043808d023e 0x10e44278081112e 0x21b43e88041081e 0x106016888f0076) (w 0xf2c3568a810999 0x47c0b286910c5e 0x13642f54087811a 0x2f643d883909be)) (q (w 0xd2c51f823306c1 0x19bc35680bd09e6 0x1d84318862f0c56 0x1eb408f813902ca) (w 0xec436887b1072 0x225c1908065103e 0x4d602088951346 0x1a1418e81d91471)))) (q (q (q (w 0xd2c230847b12ce 0x20e43d6876109da 0x207c01d87d110f6 0x14c25e889700ca) (w 0x32c40c2883b10fa 0x170444489c903a6 0x105c09a84cf07d6 0x1f4404080870822)) (q (w 0x268c2e287ed10da 0x10444a80530076 0x280209ac02d111e 0x213c21c8c370da2) (w 0x268c016888f026a 0x2d209ac041112a 0x1b435d839108b6 0x1b9c5c48c37145e))) (q (q (w 0x22542e287ed0872 0x112c016888f0082 0xe54070402d826a 0x17143f689b50b56) (w 0x4d42258041112a 0x1f44016884f0102 0x26e4012829c805b 0x17d44b3890b06aa)) (q (w 0x7f435c84f509be 0x225c012c07304de 0x21ec41c87ad0642 0x19440f886d0fa2) (w 0x103c01687230076 0x8bc0a7404199e6 0x17cc1f3850b09c2 0x233451183b708ce)))))) (q (q (q (q (q (w 0x1cc137842711fa 0x225c6778024816b 0x21b401687230f5a 0x1f44032881f0076) (w 0x198a070c83910f6 0x148c296832b0ace 0x15842ae8a511392 0x28bc45c80a31886)) (q (w 0x2b045c483d5186e 0x1b8405a888f01c2 0x20e43d681fd0d72 0x1f4441d887d10f6) (w 0xec032881f10da 0x104016872302be 0x1060b88760805b 0xb43c2817900a5))) (q (q (w 0x1061a58040816b 0x1e140298065103e 0x5c402940e1805a 0x1c8a09ac02d0f0a) (w 0x13d405a86b90d52 0x1f4409a876109be 0x19440f803b10da 0x225c0208897081e)) (q (w 0x1e14032881f00a6 0x13c44a4041805a 0x198c22d834710be 0x30dc0b586bb1402) (w 0x223c38583d51712 0x244427a88cd1582 0x1c8c13783610cee 0x1f4441d887d016a)))) (q (q (q (w 0xb43c28065103e 0x1d8426f80e10082 0x225c01d886d026a 0xed42ec8a32805b) (w 0x14f42bc403b83fe 0x8fc44a40418dae 0x2294698404f9346 0xcec174819b1aea)) (q (w 0x21f455987cb157a 0xb410f800d01be 0x1961b0881e80a7 0x23c205ac28d111d) (w 0x1f2a01ac035005e 0x20ec35d8af1019e 0x1e12067c02d006a 0x20ec43e881900a6))) (q (q (w 0x1b44067802d006a 0xb8a029c02d006a 0x14ac5bb40cf85fe 0x98c145806481c3) (w 0x4d625083b080cb 0x19bc1b0826317d5 0x5ac3c281650c5e 0xd5c1108d7500da)) (q (w 0xb441d81bf037a 0x207c0aa833b023e 0x6746378198830b 0x2fac264828d0b02) (w 0x111c33e8b7507da 0x55441d887d1392 0x4720d8c02d0442 0x66416982d50166))))) (q (q (q (q (w 0x2f5c14b8029033a 0xd40f4824111e2 0x20ec43e86d117d6 0xb4110818502aa) (w 0xb2059c1430362 0x30406e406580ca 0xa8465181668183 0x8843e5806d04b6)) (q (w 0x13d206ec0f513be 0x19bc35683610082 0x5565598cf28083 0xb413f8285052d) (w 0x363c19f8806830b 0x67617c802d1076 0x6c60f281e701b5 0x74651782750b15))) (q (q (w 0x33cc45a822117d5 0xcbc4ee81d10862 0xf54016883b10fa 0x766144802c83a3) (w 0x79e016806d0a01 0x7460e881d919e5 0x13c0938ce50e8d 0x107440389a31826)) (q (w 0xb4123888f03b2 0x213c0cd87ed09de 0x232093c85f03a2 0x82408b858b081e) (w 0x2fac1a6806d0672 0x277c1108bbf12ba 0x20ec43e8cf31796 0x744427819b005a)))) (q (q (q (w 0x1e1403a823483ff 0x1d1c0c8817b0e46 0x267c02785050a6a 0x268c23e85e7112a) (w 0x223c0ec8127100e 0x1fb40e8884f03fe 0x45c500404f8336 0xbe430b41278686)) (q (w 0xa843f681d19206 0x96c3e581cb0362 0x2f2c1108beb0676 0x2254679802d1076) (w 0x13c40f847d1362 0x23c06e8784809f 0x36404687ed1582 0x49c35d884f1a92))) (q (q (w 0x96c19c8031059a 0x8841868beb00da 0x217c6798bcb13be 0x13e016883b009e) (w 0xb4560841d0169 0x17cc309408d87f2 0xd8430888970cee 0x2bc1468b39111e)) (q (w 0xcec0278263005a 0x6fc1a6829e816b 0x30d44b040dd8482 0x1844020856312d2) (w 0xa0c6ba881f00da 0xb42b880dd052e 0x2d4120833b04c6 0x13d205ac04f011a))))))) (q (q (q (q (q (q (w 0x24441a9889719a6 0x1941438677052e 0xb404680b5111e 0x19602782410676) (w 0x1b443e582cd024d 0xf545ba89c90c32 0xb41108065109e 0x213c6ce804080cb)) (q (w 0x524447881f16be 0x159437d8b3f0e46 0x13c131887d030a 0x1b4408f833315ca) (w 0x1944a387851566 0x2f2020c02d0442 0xff45b2839307be 0x1b4391884f1582))) (q (q (w 0x72c4788bd7035a 0x18d4307891705ca 0x1fb407a89230c66 0x20ec23e8041054e) (w 0x1b4408f8ae50642 0x251c3c283330542 0x2acc09c87610442 0x2f2020c02d00ca)) (q (w 0x29f451484dd0756 0x1e1408f832116ca 0x4e43b08221128e 0x23401680651566) (w 0x12dc08e408d809e 0x352c2978747112a 0x2ce45eb81cb0056 0x14c131802d0e46)))) (q (q (q (w 0xe8404f840c80a7 0x14c3f640b587aa 0x6141538b59059e 0x2d4427808d0e46) (w 0xa843c2804110be 0x2acc19989470da2 0x13c016822100ca 0x33b4403404199e6)) (q (w 0x14e1cd8a90809f 0x267a032c1e917ad 0x17b4510408d8a2e 0x5f439187471436) (w 0x79c161884f0302 0x1b431788c7131a 0x23c433786730cea 0x2254295819d05f2))) (q (q (w 0x234020886d0b82 0x207c2238897111e 0x1fb4679802d0512 0x3a43a340b58b9e) (w 0x1e14493817d05c2 0xbe41b18c990cde 0xa2c08f82a1103e 0x2f2c559833304c6)) (q (w 0x884020886d1076 0x38412d40bd805a 0x1f2c53582970aca 0x1fb405e8cd50166) (w 0x17042e78315112a 0x234016887d0442 0x33ca027c04f016a 0x13c4e4802d088e))))) (q (q (q (q (w 0x104436843f011b 0xa2c18d8d64816b 0x1c2205ec387070a 0x55c55940dd8992) (w 0x174a06ec0dd02b6 0x37427e84b1097e 0x8845ba8cb1017a 0x20ec43e808d19e6)) (q (w 0x13c4e4804110da 0x2d605a802d05b2 0x12c3c2814319e5 0x111408f83cb0e46) (w 0x133c266884f081e 0x12b422983cf09fa 0x23433f838f0ba6 0x20ec43e85d51422))) (q (q (w 0x13c4e4804110da 0xb0a025c0b505b2 0x5f4391878500ea 0x363c17b87470326) (w 0xfec34a88bf0c72 0x213c27e8395081e 0xfb458283cb143e 0x28441108b75136a)) (q (w 0x222441d887d1346 0xb416c804f1392 0x21b40258895016a 0x2162046c81f0082) (w 0x1e1442787a100da 0x8840c189b5160a 0x20ec43e89a31422 0xb402789c91112)))) (q (q (q (w 0x21b40258895016a 0x3152020c08d0082 0x2cc3e5404b8afe 0x15ac0ee8bc70666) (w 0x33cc33e8221088e 0x13c4e4802d10fa 0xb602087ed0336 0x32e2020c8cb07fd)) (q (w 0x171c016404f8b92 0x2ce2df802c811b 0x1f7a05ac5c90059 0x214205ec70d00ea) (w 0x211a06ec72500ea 0x1f8c38d886b13e6 0x38632c87c710d2 0x18cc109860f19bd))) (q (q (w 0x5260e9816711f2 0x21a4435853511c5 0x1faa0abc86f162e 0x29220c2c74501d2) (w 0x117a0cec395083e 0x1ab20d6c14316a6 0x76646b84f714de 0x1c6c07a807307a1)) (q (w 0x9320f3c7e3162e 0x183c0e68c0303ee 0x73631a86550c66 0x1fac39080771351) (w 0x39402741f787f2 0x1022104c62d03ff 0x166c059421f886a 0x8ce0c1876c845b)))))) (q (q (q (q (q (w 0x108a11ac3910f35 0x8de2ac855b0796 0x2fba0fbc1f71099 0x10844f941ff83fe) (w 0x273a134c853047f 0x18640ea426d813e 0x172c4e48b7483ab 0x9b202fc05f0da6)) (q (w 0x17c35e84990072 0x50c3c3405f83aa 0x1e1a136c11f02c6 0x9d603680a102ce) (w 0x19bc317826d0671 0x98c5db8361059a 0x208419d825d13d6 0x98c622425d996a))) (q (q (w 0x18cc0a2890b0c1e 0x27c13a86bd0f0e 0x97403680990142 0x32d4410833b0fde) (w 0x273a04cc3370686 0x20fc0a289ef04aa 0x75456880990072 0x5144f7834304aa)) (q (w 0x9820eac83f0132 0x5140ea849911de 0x49c19c40998132 0x1af40a28a17037e) (w 0x7564f68c9b013e 0x173443080f50131 0x258c12087871aca 0xab45788bb70fde)))) (q (q (q (w 0x514572833914d6 0x75441f8007001a 0x30c404f81b88133 0xcdc5db824113d6) (w 0x2640ea883f14d6 0x218202fc09900be 0x22446b580f51412 0x2d042b287251042)) (q (w 0x98412d808500b6 0x285c02f8851107e 0x1e1c19b833b0672 0x1fbc4408a6b03f6) (w 0x250c6b44085855e 0x26407a89b28133 0x1e1c19c82a110a2 0x1fbc4408a6b03f6))) (q (q (w 0x80c4c287250396 0x214157800503da 0x2c0c65a408580be 0xc44ef41d5967a) (w 0x29cc4d9420384b6 0x19bc12c862f01ba 0x98c1208361176e 0x1e1c19d805f0406)) (q (w 0xabc53583370fde 0x29ac44081d51042 0x26c4f5405f866e 0x3741fa8bb681bb) (w 0xcdc042890100be 0x322c41f833914d6 0x17c2e38c8a80bf 0x1f2c01f405f8442))))) (q (q (q (q (w 0x6940d089a4810b 0x14430440dd8346 0x7561408bba834b 0x2d2200bc0170f3d) (w 0x1dc040871d02fe 0x20441342039376 0x19ac2cf42598eea 0x9b62a7878684bb)) (q (w 0xb213ac4590059 0xaac01642898b96 0xa76281802c852f 0xb214fc9010059) (w 0x168401642a78b4e 0xab62d1802c8557 0xb215ac58d0569 0x117401642b788aa))) (q (q (w 0xb0e2d2802c8577 0xb2165c58d0ba5 0x282401642b18562 0xb4e2c689c8859b) (w 0xb2174ca5f0059 0x163456542ed8f9a 0xc364d6802c8613 0x1bda18dc58d15fd)) (q (w 0x16342d6431d8b1a 0xcbe2c683c08657 0x33ca19ec7d50059 0x33dc016434f8b1a) (w 0xd5e2c68a5686a3 0x329a187c58d061d 0x16342fb437f8b1a 0xe7e2c689408737)))) (q (q (q (w 0x1bea157c2af0059 0x163416243ab8b1a 0xec62c68abc858b 0x117a16bc2d70059) (w 0x275401643b78b1a 0x4de09b802c8773 0xb2022c0450059 0x163408b41338266)) (q (w 0x4f609e802c822f 0x552016c0330059 0x163409340338b1a 0x5562c681ac824f) (w 0x23ca0d6ccbd0e21 0x50c5b4422f845e 0x6bc14584468783 0x88409d813f13de))) (q (q (w 0xb4c09943c39476 0x143c5e181fb0592 0xf0c5358a3b168e 0x2de427643c98442) (w 0x6a4570858b14ca 0x7ec4aa85cd0306 0x144c145889d1526 0xf2433e83ed088e)) (q (w 0x28ec0ba83c314d6 0x7ee0cd83c10442 0x4ca1e1cbf510e1 0xf3e1108a3b0762) (w 0x123c1d289fb189d 0xf7e2e8879087a3 0xf041ef8d4900c1 0x91438443df8286)))))))) (q (q (q (q (q (w 0x17340ad82d30cfa 0x540998ab314ca 0xf3c0a181fb0782 0x50c1e083df05b2) (w 0x257c04a816083f7 0x43e0a181fb021e 0x1404a822315a1 0x7ee4a1816882c3)) (q (w 0x15da111c19503fd 0x252a122c579057e 0xc343f486b5016a 0x13bc20787eb0fe2) (w 0xafe3f783f109aa 0x1db460880b50401 0x1ae431c87f10bca 0x80620784d509ea))) (q (q (w 0x1f7c1ea8439057d 0x8063f885e50402 0x2bcc15f82b70151 0x1f743f383d509a6) (w 0x2a63f885e5048e 0x1f7c57b808d0fd1 0x47c05a801d0152 0x1db4100870d140a)) (q (w 0x1ae431c87f10bca 0x135427a86ad12d2 0x9c0d240a9881e 0x35bc1fe8a390186) (w 0x25a44bb87591822 0x1ab43ec88bf0c72 0x1f9427a80a90d72 0x135420787db0f1e)))) (q (q (q (w 0x1db404087f10fde 0x135420784f50892 0x1f62013c76d0102 0x10e438680a9004a) (w 0x9c3ef83d5057e 0x8e419087f10bca 0x103c3ed878f0fca 0x179405940258eda)) (q (w 0x1f8c012c0250fe2 0x9e3ee87e7105e 0x1fa41b280b30fdd 0x9cc05a808d003a) (w 0x1fac3f8870d0bca 0x1f8c50881f90882 0x9c3ef8b9b004a 0x9620787dd0fce))) (q (q (w 0x9e3ec8069067d 0x2a62738a8d0471 0x2f20d2c1890c59 0x63438641f9831a) (w 0x9d4267811f0e02 0x139c0bb876d003a 0x7e43b642018256 0x59a0fcc0a902ee)) (q (w 0x80423e81f9034a 0x2a43ef81770eda 0x19bc0c48026834b 0x1f5c4d181a50c5e) (w 0x292a013c7f1031e 0x305c31787b90cde 0x1f7c05a862d1ad2 0x5dc3b680a900d2))))) (q (q (q (q (w 0x634386812b004e 0x2cc0c4818f0fb2 0x9bc5c240278256 0x6f410c8d648153) (w 0xf2c04583b6834b 0x50c1d882131232 0x15c4372806d005a 0x1c442108b4d0f7a)) (q (w 0x204a0fcc95b0112 0x20842e8881b06ca 0x10840fc85c50b9e 0x15c404487110dca) (w 0x2d343de895b00da 0x17441cd82ae83f3 0xec419e420196a2 0x8045a8805900b6))) (q (q (w 0x7e43cc805b00b2 0x8fc04588128433 0x8043ec82191036 0x20c02d80590e22) (w 0x256c3de81f90f32 0x7a41304059969a 0x95c2c1405b8136 0x211a041c13b15ca)) (q (w 0x81c22341e987fa 0x23c402d823d0a56 0x7e62e780a10442 0x257c088c17b0221) (w 0x20c02d8aac8403 0xd9c1108a3b11e2 0x277c0cd82010516 0x8060b58ab28107)))) (q (w 0x2e9410082c9177d 0xf2422342018516 0x20e041809b0402 0x8064ae8253128d) (w 0xd6408b815b073d 0x173c0a18a6b0672 0x80611082010106 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,8412526041763293757582),(9,1026919682631073939),(11,62265066808017147323080719),(14,14362787926),(16,68915745429563624255717533),(17,71946777681974904421364665488796540957),(18,8154402232967904018479),(19,123707273224246),(22,864769752597151808),(25,103365838323827),(26,102816082485383),(29,277330306792439746886575341625),(31,1425454),(32,34155991682703462462791694),(33,4381495706021261461097490666356870),(34,105562713768000),(35,132505044361410),(37,72846525437937515333279914),(38,8265010643666361106462),(39,14429650968),(41,1085494517682487497),(42,15503441950),(44,58035339139938382456430656),(45,1040427732599824519),(47,1116995523670392952),(48,100067303481398),(50,1040434330005020807),(51,124528251687765581784162329),(52,1116998272919207993),(61,9150666050926625734753),(65,8523359638489493004447),(66,102816283836462),(67,7748069404107633582094),(69,14429978688),(70,1892466),(76,23878314304437908421132305),(84,2089303614924388980454844436455438),(85,1026919683100868776),(86,911224822558414989116427591694),(88,103367622153040725921095702),(89,2039922),(90,1761394),(94,7600878292668978028559),(95,86448526675474818955157523),(96,10182981059647096684565),(99,465561775529117575319551556915063255744546),(100,18943588268311194510422012578941386775),(103,11437526291493953937430),(106,4464359791307088150553),(107,14765605011),(109,1035928528602734689),(110,247723820377620494),(112,4868347825001918953402195382108247),(117,4178656755611262944001057986052230),(123,102266796138550),(124,72846193301955953345216706),(128,968361341193633816),(135,118210050777247),(136,7896075758342000271499),(139,950359589014364275),(147,932344090925940851),(149,12214755382),(153,58639802121807688792850546),(154,12618117929805699014681),(155,869297544567799922),(158,4624916814658385768171141057273970),(164,465521975853646970280265039886),(165,460550267830307604527801688089),(167,34155733284155848149671953),(169,4665464298171224442130085615886358),(170,7896116294039060602995),(171,5030631862445970836595770831593519),(172,9150422813659485626426),(174,1035941176475836487),(176,1035927981598695563),(194,8855256894083166822423),(205,1581239),(206,31133418919791602167889937),(210,8486344547104082747565),(211,23757471843),(212,873790146729820294),(213,873792345753075846),(214,9150449851753615007760),(215,124804368777350),(216,824254950284402785),(218,14905419600110310195234),(219,873791246241448070),(220,873793445264703622),(221,873797843311214726),(228,277330306866150144393750085666),(230,86743637538542289527496718),(232,4464404832802530803750),(234,132502896615590),(236,2454456317570585903229726376779798),(237,92919940833326),(238,1085468127255675049),(239,846820506821127387566534443087),(241,824256599686324359),(243,326709292092690155242562633906518168559647),(244,100953571006960863132860430),(245,467997858884264306003884032134),(246,1035927981128999046),(247,9150548930945954291766),(248,1585320400987488281),(249,12483428368),(250,4464634540575601393744),(251,39881505337842623694847602782835703855),(252,1040445325926850719),(253,16624574865262352122691598),(254,1072086299601892661338254336017),(255,83566574952471),(256,4685766513304089212809590177128563),(257,62266800964108356585644047),(258,8375664084311025746090),(260,6715326495137976279063),(261,864776896872423488),(262,950362337457684627),(263,113809588076679),(264,124258371403944),(267,1342104577746755594),(271,1085491219147604110),(273,1013416022721683479),(275,1017924578943811722),(278,136895842115635),(279,91277921235013572783104045),(280,16107626608),(281,1013416031244697630),(282,7342159966390974627854),(283,71334961645915842145542158),(284,12483739702),(285,72846488512912076565864592),(287,34155954825249060334985233),(289,13557440685),(290,61146921975065661993044060364001869858),(296,8855473096552094556231),(300,927848736225615887),(302,93998447105074394709819430),(303,2398346976348290105366),(308,510068777055412806015280078865),(310,9150296712870456139806),(315,176482018385942),(324,1499250),(327,13892640849),(328,8892357563211104788625),(331,102816485367922),(334,15504007282),(335,7158178972145177116786),(338,11289920815357093109778),(339,124808731189362),(340,12987070844371909402653),(341,15235440754),(342,15235178610),(343,842273747041992818),(344,102816350888050),(345,1544765462204956694),(346,819754100241612915),(347,14295916658),(349,14161174642),(350,849264348114804446113095409689),(352,9150449853955188408377),(353,14161436786),(354,6899902026121064046707),(357,1117019165787865203),(358,118211057238130),(360,134702725243050),(361,15436898419),(363,8338874180054748971122),(365,11142342363015744405542),(371,7158160953350030549130),(372,842273745968128114),(374,111063224967282),(388,123709421101171),(389,6752323580377926148246),(391,124259176915059),(392,931039112868091517959456620582),(393,8412584594056007590023),(394,1085494515534741673),(395,95662813470735),(397,58337570698438026057629811),(398,6899902034917157068915),(399,103375628089502813068115986),(401,18438295717155610424459286),(405,9150395803062139527283),(406,1585329197751697487),(407,75264192573692292235722867),(414,127007150391410),(416,7084252354570109820987),(417,1695927),(418,157793945133148),(419,75264524628592570807197890),(423,1523827),(424,1080974973257072754),(426,2398346971400487780369),(427,14362435699),(430,888878731603387024313852297264),(434,299615645461887276137289482254),(436,1008923972597653593),(443,13893132430),(447,963850593599725683),(448,14794739153262386675778),(457,436896997912944662),(459,1523813),(460,106115490054193),(466,1035941177416278150),(467,125359493865611),(469,6936818044912748806259),(470,34156139261164601313984526),(471,1035913683047817277),(472,6899902032168378056819),(473,136128400686889749762659555718424179056646),(475,963881381267652723),(476,837736058795597913),(478,1026940025945292994),(481,1117015863091757145),(482,554661820739554943554306932761),(483,1085489020795371696),(486,181424519471114),(488,4888630232188051152108594956255366),(492,1035945575932084363),(501,14094540954),(502,15168282794),(503,1117015863091470423),(513,93469629595694),(514,13960241230),(515,932325396946477086),(517,68916704772862491541774471),(521,36574175475925385258328089),(524,13893181582),(530,16712040618),(533,132506520920271),(534,71637267482341324170477710),(535,8412728724089973891266),(541,8892357587952331268290),(542,8892357580805304238225),(547,131956563468463),(552,1522279351851835410),(561,7342448203917374709791),(564,869294794311385104),(566,14430060714),(567,1932106369059192911),(568,4612231018311381049395),(569,932338591153078406),(575,475423984420481293670821388302),(581,125358755668122),(586,131956563747018),(599,8412692696941886718105),(602,1585333595798167632),(605,8412728726838417309849),(606,9187505488733100589209),(608,1080988169074720955),(609,8338919224295212269702),(610,1117015867454570701),(619,1010265462141132823407404638274),(629,2398324453952106733582),(632,711647914283884559),(636,10604142622),(642,1859799),(643,2040035),(645,37480722217142522764345388),(648,16175112400),(655,108202698242195238399959087),(659,846820507706706249576388157522),(663,4464404830053416173606),(667,2454431560583041301546289728946210),(669,931039717331005828323848421448),(672,34155991763778153507987503),(678,13892771987),(681,1035945575999725768),(690,8892357563211104788655),(694,4464630027627306311705),(695,131957301805228),(707,279803768576640410460558385177),(711,100616522227758),(718,11437274089914821189654),(719,130568453148416927244681254),(724,31133049957884130555584529),(725,3210102802481504575502),(729,100952906554882888905129998),(730,4464634536726975143992),(731,596756014607177867081553363110),(732,132506252337287),(733,4464580488031405129753),(734,62264992930955112015454234),(766,14351864145614343323654),(767,68311208714765065155330182),(769,14647012050793696149510),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(773,15089733908562725388294),(774,15089887040847405711394),(775,3449143),(778,3547439),(780,1040445325121503367),(782,1012731670813146649329471389730),(784,31133418915283601272782865),(785,3318037),(786,3547417),(787,569510452266649154075951882262),(788,163425615864559321056148537350),(789,3416349),(790,963870386419859479),(791,3383583),(795,3514655),(796,3547423),(797,1080969472007086127),(798,14647165183078376472610),(800,963869287847886934),(802,67706708501589802000531478),(803,8855365002463449587776),(804,3186987),(806,31133049944370582357532694),(808,412453301866911401300089199575882694647822),(810,3481903),(812,1080987069696835665),(813,3186995),(815,8412647652698604658845),(817,1008918480274292890),(818,299601136580997818180438376462),(821,3547447),(822,80273610948675),(824,12885844032),(828,4169432579004432842800),(830,129757540212911),(831,16175087821),(832,15436562534),(834,14942313105852063088706),(835,12618009843414642122777),(838,12322888959833724805194),(841,3514703),(843,3187027),(845,711649014735487006),(847,510089328794350763810918760496),(848,7453178213453494149142),(850,13208413754460270772294),(853,1035908187906162790),(855,7158187983745028841627),(856,596756016009261034817843495081),(859,927843788423290895),(862,1116972981198831736),(863,72846340947976033670979778),(865,8486430102296889712670),(867,3481959),(870,132506990485703),(873,8486434621845811880075),(876,106115422855322),(877,7084369466306188484638),(878,4169432588351825117201),(882,1080969473349263407),(885,1896081971361808440),(886,8892172917275381571719),(890,1585329197751664719),(892,1441187618846343197),(900,7084391993653597536410),(903,1013416031513165840),(906,34154552733074675485499430),(908,1585333595798208599),(910,810742502202146832),(918,58034047809302028981575737),(919,1080969475833340048),(924,1085495067505189009),(940,8782530970267750569991162705494047),(943,11806997156850951454767),(945,1116978477548707933),(948,130881457249631660283256854),(949,19647258430254539801411598),(959,1026919682631098536),(965,309521583406471141107037642808),(968,819735405792378934),(970,102266662387880),(972,864771402066083904),(974,31132238202052500856758289),(975,927821796849270862),(977,14315123807345938333762),(979,1008886590141939808),(980,1121528812326477993),(983,7084346957107501006992),(985,36574175471422335386845231),(987,98967590600828),(989,34155733468823776118898735),(993,842273747377578119),(996,1116992773347090489),(997,102816284008602),(1001,8486466157489234174016),(1008,9150670557827942711496),(1021,8265105217604838694970),(1024,1026934527514329230),(1031,131956563484842),(1045,1017916331868397722),(1047,8412728729037776216258),(1050,4169319985712931749905),(1066,511841506800300719987525046715560516452374),(1067,788217356300263559),(1069,2271889873847502041422045460684834),(1082,1035926881885814886),(1090,1597626),(1097,4543735167950094162212434165039134),(1101,103366957998188231465033759),(1103,12322934001327489499206),(1104,132506721067057),(1105,869262903105413135),(1107,3383655),(1108,2629919),(1109,106394622720041111435591705),(1110,1288059732078313497),(1111,9150621011627119288416),(1112,9150621011629736509529),(1113,69518842983037269615321177),(1114,1026935627563204762),(1115,106394622792125097779667036),(1116,6420237140058287759494),(1117,103366643605651),(1118,8892357580805304344770),(1119,3547457),(1120,2941215),(1121,2398328957551734112270),(1122,1288059732078305294),(1123,3449209),(1124,31133086873890275574669337),(1127,3383599),(1128,1026934527917342874),(1129,4464634536726975152184),(1132,8486322025807343886504),(1133,2892063),(1134,3088695),(1135,3579064711049407315982),(1138,927828394523099279),(1139,4464634531777360625712),(1140,8855274878243026100282),(1141,2629935),(1142,14765670607),(1144,102816082608270),(1145,11142297321521979711530),(1146,282270278373169389826809610246),(1147,1441214007528063023),(1148,1734183115005848895502),(1149,770202401591640094),(1151,124523824041332732282282032),(1154,1771099123350428139534),(1155,4169256925423617753102),(1156,1771099121151404851214),(1158,963850593868234838),(1159,9150449851754554531870),(1160,3514721),(1161,9150666030035837517881),(1162,176478126571600),(1163,3481935),(1164,24181431311148993462222862),(1166,80273610948732),(1168,34155954870290006558785615),(1169,1288077325875011610),(1170,6973693518111768363158),(1171,3383607),(1172,36574286156372784414244886),(1173,4464634531777360658488),(1174,2629943),(1175,2398324453952576495638),(1176,2810167),(1177,23878351220449002249248790),(1178,3449175),(1179,2810143),(1180,3247018808625449877526),(1181,3383639),(1182,3088727),(1183,10588822942266880737311),(1187,103366643761311),(1188,827011653689239581708784320526),(1189,9150593984536427307062),(1190,2892119),(1191,13097638680886774136866),(1192,9150593972441799458873),(1193,8265069173412978876431),(1194,932341891634380959),(1196,102815008735374),(1200,129755929600175),(1201,932341340804694166),(1202,16107069552),(1204,3383631),(1206,5030631862445306618670890688716847),(1207,1035945575462789254),(1208,8855364983772758269967),(1209,2941271),(1210,3247018808625449869326),(1212,123709354033359),(1213,102265050898493),(1214,1012721392766761445256419581966),(1215,13208413754460270542886),(1216,2398328957551734079502),(1220,16643981427),(1221,123708011151376),(1222,3481969),(1223,1441220604597764125),(1224,13557538989),(1225,1441187618644942865),(1226,12483526684),(1227,995401083450196140),(1230,968387732895285383),(1232,102816753819802),(1233,2039994),(1237,13872496542762679066649),(1239,911198830801286066893874798640),(1244,2398346971951317467150),(1246,3579082724901046837265),(1248,120960373448863),(1250,13872496542762075086873),(1251,13208332681418425950255),(1254,102815008735247),(1255,13893157006),(1256,72846488503903778604712080),(1257,15167774859),(1259,11806461178466844139537),(1260,15168258091),(1261,7464496241572475404430595062095889),(1263,102816149790862),(1264,131956563632332),(1266,118211057508499),(1267,2398346976349900914710),(1268,120960373448851),(1271,7158129430352400441490),(1272,968384981230633102),(1274,103366643630126),(1275,102816283967647),(1277,1049465170840576134),(1278,1085491220020134095),(1279,102816283877515),(1280,14094557338),(1281,7261716728910819167369514036420638),(1283,1035951623716331725),(1285,3449191),(1286,1040449725315760270),(1287,15101173914),(1288,1026944424931295426),(1289,15101214925),(1290,936862535503962271),(1298,14094393483),(1299,1013396787307986972),(1301,8486186851289478258712),(1302,4464548965583463874585),(1303,13960339654),(1304,1585320401323089945),(1306,102815478431790),(1308,122105197422654854925770786),(1309,13087760559),(1310,2066283061724846407694),(1311,1441220604597829661),(1312,103366643826847),(1313,1022428728394137754),(1315,115462278439071),(1316,3579064714900986707990),(1317,1441254696840339512),(1319,15532703509395867631641),(1321,3579064711052628934726),(1325,3247018815222519611406),(1326,3247018808627060531226),(1328,1585333595798102089),(1330,120960708993171),(1331,114363102478471),(1333,102816485294234),(1335,1022573837773095336522956595222),(1337,1288077325875011598),(1341,3514711),(1345,3579060207452397232153),(1346,11437373169657520209951),(1347,4464580488581832212536),(1351,120959836577951),(1354,1040445877025063113),(1355,127243907144476693860114454),(1356,7626953570371634206016490371997718),(1357,11806479219254303776797),(1359,235851754438736),(1361,8892393618398818992328),(1362,8301962680806012215311),(1363,2908499),(1364,1085495067505336465),(1365,1040428282691272873),(1366,1080970572995838086),(1368,103375628089503363965288518),(1371,36573585126071831024336951),(1382,12618036865563303231567),(1383,100949106403997718168084494),(1384,8486322025257252274310),(1385,87421443268750),(1386,896312544523829383),(1390,3579064711052628934670),(1391,109413622153383),(1393,7637771781922016583734),(1396,1950152650117210126),(1397,118208171499662),(1398,864795044317855900),(1400,873796744135131270),(1403,100949106403997718168330257),(1404,7158124910807975280774),(1405,113812541137055),(1406,8892339564757392293904),(1408,131957301944492),(1410,15168299178),(1411,11409399883),(1412,11031603344631304355874),(1416,1080988167933608090),(1417,6973639411135840378894),(1418,116009148244110),(1419,8486511180284925698087),(1420,1049465171377447046),(1422,16107651184),(1423,932332544376094855),(1424,927828394320977935),(1425,12322888959833724805134),(1427,4169401058206027431950),(1428,31133086873890274500878350),(1430,15033909344),(1432,3209985700644520189966),(1434,7600923336362504347663),(1437,2914878330610391531537),(1438,8412584591307564245127),(1443,873804443132747949),(1444,810742502202261534),(1445,864790096045736000),(1447,864791740279365696),(1449,111063292403859),(1452,102816753819818),(1453,184174707933264),(1454,842269349196808334),(1457,72846340947976033335263408),(1462,510083890325488161882828259462),(1463,4178656753193337445729113929236614),(1464,102265185525790),(1466,124258371461295),(1467,132506319184045),(1468,1008923428546789520),(1469,927820696397815889),(1473,120960373448861),(1475,12483543070),(1476,13960339598),(1477,1117015867252736089),(1479,127004197142558),(1481,31133418919791602235465750),(1483,14094123101),(1484,8855364996965891448886),(1485,7600878300365559554063),(1487,932332544376094859),(1488,96768768458791),(1490,16175112368),(1491,1035941172315086919),(1494,1117019159747502185),(1495,8486430115490425069607),(1496,131956563345578),(1499,1116991675178483832),(1500,13960339527),(1505,124806650757288),(1507,8412557571359201657000),(1511,123615100178952994481725446),(1513,8412557571358597644445),(1515,842269348726972551),(1519,10335526995),(1520,80273610948723),(1522,1040437628540108969),(1523,102264782872600),(1525,7158178970498392998043),(1526,9150512868060786516039),(1528,74961665921321318558793817),(1529,963870386016215063),(1532,9150620988537844391975),(1535,12322780866295170981919),(1536,100949106358957323512569887),(1537,11437373169657520111647),(1539,36574175471422335386771481),(1540,1441214007528095791),(1541,7932973744041330139274),(1543,2914801762269296582678),(1544,1288072927291629590),(1547,2398328957001978265617),(1549,14362820694),(1550,124258841370826),(1551,122408351372412926619615298),(1553,91284893901607603404111910),(1555,2066283055127776673814),(1558,9150593984536695742522),(1561,14765645971),(1563,13960339591),(1567,132505044361386),(1569,16174915754),(1578,8597218666330316988586),(1579,11807033199947460124720),(1582,9150548933144977547322),(1586,1085495068646301872),(1593,74961887183172657987985472),(1594,11142189240628413808657),(1595,1441218405574606903),(1596,4612231005115496538168),(1601,106394622638975222121504855),(1603,7084391996402779259034),(1604,6308998163283954548750),(1606,1771099121151404851217),(1608,188022327369750),(1609,12550758446),(1610,282270278373146871828672757766),(1611,7158129427602614665262),(1612,3209985700644520189978),(1614,2398346971400487747601),(1615,927827290380312637),(1616,108202661326189092844003375),(1621,6715299469142836846608),(1622,1121528812259319953),(1624,132506319282349),(1625,10201489432),(1627,10551929466763308425241),(1629,98967590600819),(1631,34155733486838174628380719),(1632,123314123386407213708361757),(1633,15033327712),(1636,106691504047167206748184593),(1638,11843201539279130247199),(1639,26296534905579585715617823),(1640,819723307741077527),(1644,113643491624268673533354039),(1646,9150512907648506642489),(1652,7600896314764337471503),(1653,13825949774),(1656,16644522104),(1658,111611772813446),(1662,11179235872605787774993),(1663,927827291655610446),(1665,963853891463290969),(1668,12886425664),(1669,927842136874475591),(1671,34155733468823776722804767),(1672,13825368142),(1673,1523895),(1674,188030850195478),(1675,14362239062),(1677,124258371461259),(1679,869278292845461520),(1680,12483493912),(1681,8486322008206566809616),(1682,7464540800160039567491540285898769),(1683,12322861933837510909966),(1684,10551893424772149927961),(1685,106114751733806),(1686,9150666047630171045977),(1687,7158178974346951868550),(1689,7158178969948368552070),(1691,131956563632275),(1694,58639839069354975732777094),(1695,1950120765420929071),(1696,8855473083357954695207),(1698,15168037003),(1702,1035942827086372998),(1703,594269252609454745176567570470),(1705,31132754692872166214721561),(1706,36572920876629999223037977),(1707,96768432914478),(1709,31131869222130632009891854),(1710,1540347076876484630),(1711,1292580927314640918),(1715,31132754688364718296653846),(1716,1288072926217814033),(1718,123314123386405014953541657),(1721,1771099123350428106769),(1722,102816082632846),(1723,102815679758382),(1732,1117016410699268112),(1733,1288125156241432598),(1736,896319141929336967),(1737,12618117929806504124441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576148 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac5d280210e11 0x14ac4a38a3b088e 0x95c0f0808f0136 0x20c0fc820104aa) (w 0x3ae0a187088043 0xf143a041e186a6 0x2d2c1958bb7001e 0xd640bb81711aea)) (q (w 0xca0f0c33b03c2 0x8407581e1025e 0xfc2e080218106 0x25ec1a088228067) (w 0x71c65d80b28107 0x32ea075c1c50382 0x4be0e381c50382 0x98c3d782031231))) (q (q (w 0x1f845d28445081e 0x7140e08389038e 0xfc10980eb0a26 0x30045a441e19092) (w 0x1b243a081790d26 0x8fc28f85bb0e3a 0xf2c01f884903a6 0x1e54108867d13c2)) (q (w 0x2d443a801d0a6a 0x143c16c812f011a 0x3ac4408513071a 0x15c40e381c50382) (w 0x1f9c65d828883f3 0x71c0e281c103f2 0x19f41e581e083f3 0x179404682110ab6)))) (q (q (q (w 0x1edc289850f0f2a 0x10ac0e381c50382 0x154a0f0c1f910f2 0x21241c4812f016a) (w 0x103c2888879083a 0x2320fcc1e110ce 0x7040fc82019976 0x8020fcc1c7038a)) (q (w 0x8060e281c1038e 0xf541e5868d1091 0x13dc35689690422 0x4bc05a864117e2) (w 0x143c0fc820110ea 0x7140e081e110ce 0x2ada075c0eb038e 0x139c5c1412f8be2))) (q (q (w 0x7160d584728383 0x34c1bd802f012e 0x78649e85e0838f 0x1fca0fcc3691131) (w 0x83a041c08312f6 0xd0c0698113005e 0xdec4004113891a 0x71e08981c701d6)) (q (w 0x71c089816d139d 0x5b401b81c482db 0x34c1bd81c70282 0x3ac1c741138226) (w 0x71e07584ae82db 0x10ba100c0eb0915 0x3ac21d420381d6 0x83e07584ba840f))))) (q (q (q (q (w 0x22009c0eb0025 0x3ac551400981d6 0x86607584bc8423 0x2aa11ec0eb1169) (w 0x3ac59e40ab81d6 0x956075882e84a7 0x2d8a12bc0eb1179 0x3ac5e3426181d6)) (q (w 0xafe075877e84eb 0x234207cc0eb01f1 0x3ac14842c981d6 0xc360758a108523) (w 0x3a195c0eb0879 0x3ac5e9400f81d6 0xd06075865e867f 0x1ac21a9c0eb074d))) (q (q (w 0x3ac205436781d6 0xe3607585b68713 0xc4a1c7c0eb0859 0x3ac35f431381d6) (w 0xe7e07585648737 0x20021a3c0eb068d 0x3ac09e43a781d6 0x3ae07583bc827b)) (q (w 0x2a12067c0e9019d 0xecc08d43bd92a2 0x4da1d9c3e30232 0x91c3c488fb0bca) (w 0xa0c13e8b490ede 0xb445ac85e284fb 0x20a407a8d148507 0xf061a7808c85a3)))) (q (q (q (w 0xf1639b817d1059 0x2341e4c5e51081 0xa2c1b1880c879f 0x103c299858b04c6) (w 0x1ab437484f70bc2 0x1204353893b117e 0xf7e1b9836f0936 0x203409a893b00cd)) (q (w 0x5f421a81830e6e 0x2cc41e83df105a 0x47c1d343df86de 0xdbc2d5816300da) (w 0x18e407a837306da 0x1dcc07a8d150d4e 0x1c4a1efc82907be 0x1d420785330e72))) (q (q (w 0x1b1c20083fb0a36 0x3d468a86a3122e 0x20a41ba837106de 0x21021f0c3cf1066) (w 0x23c41f1c7f50bce 0x10041f2c1cb00da 0x1a8c335891705c6 0xdc41b78d150d4e)) (q (w 0x10041f2852087cf 0xdbc35189170d8e 0x20f21f2c37506e2 0x20b424d83e98166) (w 0xdcc1f2848102fa 0xf9c074873706de 0xf7c41283e10ee6 0x2d41e788331052)))))) (q (q (q (q (q (w 0x17a43fa43df8792 0x50c039877287c3 0x209421c83a70e26 0xdc41b7840f07f6) (w 0x1dca1f3c06d06da 0x2e244128bff12b2 0xdc41b7806d07ce 0x3d44fb877287cf)) (q (w 0x158416980b51052 0x93c412821307aa 0x1a4c1b883e70802 0xb8c06f82a10d92) (w 0x185433582df07c6 0xdbc1ba85210d96 0x20cc1ef87bf03a6 0x2d441442df879e))) (q (q (w 0x1b43b985ab0792 0xdcc1b789df12aa 0x4c1bf43df8442 0x170c14180b30012) (w 0x30fc1b682198432 0x1092141c8410442 0x1cdc14182210096 0x203417c82f7107a)) (q (w 0xf7c140828b050e 0x20f410c87368507 0x15a440682f905ee 0x2104140828b050e) (w 0xb7c1b6858b0b0a 0x141c41e42198442 0xa2c33e880d05f2 0xf3c16c8c550096)))) (q (q (q (w 0xf2405a437f8442 0x148416e8d1507bf 0x103c1fd868f1416 0xdbc1f2837f0432) (w 0x20cc16f837506e2 0xbe41f44219879e 0x5fc420880d0bca 0x2ffc03b87730e26)) (q (w 0x20340c8873685bb 0x10021bfc2f905fe 0x1b24349837105ba 0xdd43df81d30a42) (w 0xb761e7883306de 0x1cda1f2c3c90165 0xbe417f880d02f6 0x8021f3c3e5107a))) (q (q (w 0x16ac0b28829023e 0x20f41bf871300e6 0x1b2c31c837307ca 0xb7441283e70ee6) (w 0xdbc1ba81d30a42 0xb7c1e788330f7e 0x864141882485bb 0xb7c1e782d905ba)) (q (w 0x1a9441e421987c6 0x23405988330507 0x271a16ec37506de 0x1b2a16fc37506de) (w 0xdd41b786a51a7e 0xdfe17c8219106e 0x20f41bf808d1065 0xf243df880d07ca))))) (q (q (q (q (w 0x19b41f98c3686ff 0x34dc1a989e10ab2 0xb7c419829d07aa 0x126c24086a30d8e) (w 0xa7610c837306de 0x19ac06781950e6d 0xb7441986cb03a6 0x20f414e882d011a)) (q (w 0x20a410c88370166 0x1efc42085e507be 0x5e439b429d86fe 0x2ffc09a87130ee6) (w 0x20cc3498a7b047e 0xb74046883d0d92 0x20a41b8836f0166 0x86441b829d104a))) (q (q (w 0xf7c42085e50f7e 0xb7e2f480b4853b 0x4d424d83c50ee5 0xdcc1b7848105a2) (w 0x2cc14143739052 0x37c64886a30d8e 0x20cc1ba836f12c6 0x2d44148219106e)) (q (w 0x25cc1b94283853a 0xdbc4d1883d0d4a 0xdce10c883706ea 0x2d441982830286) (w 0x1a8c36382dc8507 0x2d4141877305a2 0x2dd2141c219106e 0xf8414e82dd87aa)))) (q (q (q (w 0x1dca141c28305a6 0xdca1bfc2d10302 0x20cc3fa85e9016a 0xf16169844686e7) (w 0xdcc14e8219016a 0x10841bf871287bf 0x29ec44f83fb105a 0x20dc1b8836f0d26)) (q (w 0xf7c14188250432 0x19b409d81328433 0xb443b981610136 0x1b4200868f126a) (w 0xb641b6837111e2 0xdcc1418825053a 0x1b2429081cb07be 0x20cc1b783750432))) (q (q (w 0x8661e788410bca 0x86610c82890fb5 0x862141c30d13f9 0x5140d442198792) (w 0x7946a28a3b0bfe 0x24842c881f48353 0x111a0fac41d0a6a 0xd3c28b82d30ae2)) (q (w 0xb461958588853b 0x7221b6c9250665 0xdbe2f085df0b5e 0xdc617c85d10fe1) (w 0x32cc17f825d05c5 0x2c444c48bad1816 0x74c4b288430b86 0xd3c1698447007e))))))) (q (q (q (q (q (q (w 0x97606f85e5111a 0xc6e4118c890635 0x17943f885cd04b9 0x1b40b7878884bb) (w 0x1854349824f17fe 0x84c4bf86cb0d92 0x170c58883cb1312 0x123c26988530722)) (q (w 0x179444684911402 0xb4c223803f12ca 0x33f21b9c34f0b9a 0x170c1278727175a) (w 0x5bc109806d0112 0xdcc22d89650762 0xb4c223803f03a6 0x1fc42e6888d069e))) (q (q (w 0x64c43843758bca 0x108420e874b0e4e 0x1b5c2cf80ad05fe 0x195c46786150d26) (w 0x26245d68213049e 0x74c4b285c31622 0xd3c1698447007e 0x1e2404085e5111a)) (q (w 0xb4c223803f06ea 0x17943f885cd069e 0x2b41008852815b 0x9741b9845b123a) (w 0xb4c223803f03a6 0x1fc42e6888d069e 0x307461b40ad8bca 0xfb212ec9e107aa)))) (q (q (q (w 0x18d432a824f0426 0x22340e982d302ca 0x20426085e50b9a 0xfc2f2825d10a6) (w 0xd3c2e682d3088e 0x132c11a848e86e7 0x12441b982358796 0x9744298081023e)) (q (w 0x17341698447007e 0x17941a781430f12 0x14742e18bac86e7 0x7ec31985971416) (w 0x2041b980df02d2 0x24743c4825d10a6 0x2b408f81450286 0x2594223803f03a6))) (q (q (w 0x173444682d3069e 0x2622056c5e50fe2 0x214c0b4cd550b86 0xfc4e78cb303a6) (w 0xd401b802f020a 0x50c3c485cd111a 0x158201bc5e5069e 0x19541278213046a)) (q (w 0x74c04081650c6a 0x2b7c6c84235823e 0x27bc2658287091e 0x3e21b9c22116ea) (w 0xf541bac48f08a6 0xfc11a88530742 0x50c3c4803706e6 0x22342488843069e))))) (q (q (q (q (w 0x173416985e50fe2 0x208c4eb8726806f 0x13d21bfc1950326 0x128c66087a30822) (w 0x48c2fe837f10e2 0x220c3da876512fa 0x1942091c2190102 0x48c0c3882306e2)) (q (w 0x355447c80c30e96 0x18dc1d4801902ca 0x233c33786571222 0x26241098081049e) (w 0x114c2e1816d0762 0x19fc1a78843091e 0xdc100885305a6 0x173444681d30922))) (q (q (w 0x21a091c5e50fe2 0x15544388211081e 0x133c269830d0762 0x48c1ce816d08a6) (w 0x19fc421834f0102 0x80442985cd05a6 0xf0a091c5e5006e 0x275c411818302f6)) (q (w 0x1c9c4c488cf0cde 0x1b404485c3049e 0x1e241d8816f0426 0x22341a781d30246) (w 0xdc2f287f10b9a 0x84611083b08247 0x20418d82f71265 0xe9c659878910a6)))) (q (q (q (w 0x37c0178105021a 0x84401f81d30246 0x210c1a7891d006e 0x2b42f287f1111a) (w 0x5a43c440378b9a 0x214c07d81091966 0xd3c0a2845b1402 0x1e743c440fb8bca)) (q (w 0xa543938b6f1046 0xcec65d81238522 0x155419c833714d6 0x27ec1dd86cd0b16) (w 0x74c07d848f074a 0x22342488843048e 0x17341698cb10bca 0x116c2698a01000e))) (q (q (w 0x29207dc34f028a 0x35d42c583a50886 0x12c65d839f091e 0x1f2c33e8a6b01a2) (w 0x3ec01f810f0442 0x1c0a2845b1402 0xd3c0568cb1006e 0x1fc42e682d30922)) (q (w 0x51c1d840378bca 0xd3c01b800d044a 0x353424740378ba2 0x12c1cf83c70b16) (w 0x1734169855b088e 0x3440038a6508b6 0xd3c3e5821114d6 0xf542e885e51086)))))) (q (q (q (q (q (w 0x48c1e383d0815b 0xb4c4468cb10f6e 0x45c0038a650b9a 0xce453583b101a2) (w 0x17443f88843069e 0xfc1ea83db0bca 0x141440740ad815a 0x8d2056c33b015a)) (q (w 0x35543a581c7020a 0x214c1e9884303a6 0x1f2446140d187aa 0x1c9c41181c700ea) (w 0xa34131828b06e6 0x34401f8beb006a 0x170c446880f1312 0x24743c485cd0a0a))) (q (q (w 0x2b408f81450286 0x17443f88843069e 0xf5442983db07a6 0xdcc01f40758bca) (w 0x1d2c06881c7020a 0x70c150856f01aa 0xccc446855b1312 0x173428285c30756)) (q (w 0xf4c2e887f11086 0x47c03a89470f12 0xf6c1a78145123a 0x231c4e240ad8bca) (w 0xcda068c6330b26 0x1d61a78075015a 0x1e2445680d101a9 0xd3c2f2811f0286)))) (q (q (q (w 0x1d603a846c815b 0x8d442983a106e9 0x2b43a581c7020a 0xfc2e887f1006e) (w 0x210c4f281ab0442 0x17344468075044a 0xd3c28284c10bca 0x1d2a056c5c31312)) (q (w 0x3463318d5506fe 0x34427384f310e1 0x195c46789110cde 0x13544298081049e) (w 0xdc05684d10402 0x74c2e189890426 0x88401f85cd111a 0x17443f8834f00ea))) (q (q (w 0x60c41140ad8bca 0x19bc27989d710e2 0x1c9c32b88cf1222 0x1b404484d5049e) (w 0x1e240a189f1151e 0x22344c481d3015a 0x1fc401b85cd0b86 0x88401f82130ba2)) (q (w 0x179442189e50356 0x2b603a834f044a 0xb4c33f831112c9 0x34650588c70a2e) (w 0x34406ac5cd1119 0x262405685e5006e 0x352068c6530b86 0x1fc406880d583a6))))) (q (q (q (q (w 0x1794110803f0ba2 0x1e22068c34f00ea 0x3543f840fb829e 0x1794110803f0ba2) (w 0x214a082c34f00ea 0x93c036899d1146 0xfc10980d1020a 0x210c4f281ab0442)) (q (w 0x1d41a782250bca 0x234c2c9866481a3 0x5bc26a887100da 0x50c547810d141e) (w 0x88401f8213006e 0x89442189e50356 0xbe40568075069e 0x17443f880d11046))) (q (q (w 0x4162e189890bca 0x199432985930dd5 0x1e22091c2f9049e 0xdc0918081020a) (w 0xfc10985d10fe2 0x26241a780750442 0x179406888230b86 0x226044816e81a3)) (q (w 0x3540684105821a 0x1d41a78221007e 0x3462f285d10fe2 0x1d944b280fb10e1) (w 0x3e4214809d0e4e 0x30dc20683890682 0xe2c06888530742 0x27940d580ad070a)))) (q (q (q (w 0x89410985e51086 0xd3c03a8221007e 0x108411d8964815b 0x208c1378237081e) (w 0xfc04085550aae 0x214c1a780750442 0x179439380ad07aa 0x74c11188f881a3)) (q (w 0x17443f885cd111a 0x88401f80810426 0x3442f283d510a6 0x3461a78075015a) (w 0x21c46938b7b16b5 0xf2c01b872701a2 0x1d4110803f0102 0x2b41ea8853069e))) (q (q (w 0x48c41140d18bca 0x170c2c489890532 0x259456e840f01aa 0x17443f880371a1e) (w 0x2042aa83cb0426 0xd3c03a8221007e 0x179405683d510a6 0x35447c40f981a2)) (q (w 0x3e443881930412 0x84c2e887f101a2 0x88401f808102be 0xf54429834f00ea) (w 0x8da068c5e5015a 0x1b4137887116f6 0x5bc393882302fa 0x1d2c080817902f6)))))))) (q (q (q (q (q (q (q (w 0x162206ac14310a6 0x25942078b7b016e 0xf2c01b8b2715ba 0xf5442980750aaa) (w 0xd3c0a1816f015a 0xde2f280d10f12 0x170c12588eb18ad 0x604411872704de)) (q (w 0x174401b88710306 0x1e2406a81150426 0xf542ab855501a2 0x894110803f015a) (w 0xde2f2834f00ea 0x2b608681091239 0x2b40b7806d006d 0x89406887890286))) (q (q (w 0xde2f2834f00ea 0x1e7c34d8af9062d 0x35d40f6407580da 0x3a056c03f11e2) (w 0x8846ba8b5d14d6 0x3460de88d8801f 0xb94601804911e9 0x18e4335892314e6)) (q (w 0x29cc3ee40d58432 0x5cc5b640f98eea 0x41c096800d000e 0x4061e58adc81f7) (w 0x3a091c0df1ab9 0x29cc491806d023e 0x99416381c8825b 0x5a60a28b1c829f)))) (q (q (q (w 0x1c14f8a4305ad 0xaec2698b1d002a 0x177a0b4c00d02d2 0x25940b441bd91ba) (w 0xe9c2318a2e82d3 0x72617b8992838f 0x29ca0f6c1d3019d 0x180a100cc771152)) (q (w 0x86400142118432 0x88e10c860a8007 0x1a12112c2190701 0x8643d142358432) (w 0x8ee10c8536846f 0x307a148c219179d 0x86406342958432 0xa6610c850a818f))) (q (q (w 0x325216bc2190c51 0x8646b643118432 0x32610c80c8862f 0x1d62011c2190045) (w 0x86426b431b8432 0xee10c803a866f 0xeca0fec21903f9 0x66c5a742198432)) (q (w 0xee284803a86e3 0x2522104c15f0411 0x1274464437387f2 0x86087802086eb) (w 0xdfe07a8d5f1245 0xe0648788930f0d 0x79e01f81e70ef5 0x1e0c3838d250f01))))) (q (q (q (q (w 0xe2e15583528713 0xb342e682d306a5 0xd1453942cd87ae 0xedc1c541c7838e) (w 0xf5c00682cd09a6 0xf5c23683d8859b 0xd16166805700ba 0xb340a3814116e1)) (q (w 0xb341a2805d067a 0x17419e435387ae 0xcf616683d7068a 0x23b44bc84d50c89) (w 0x47c07a837f0896 0x103c2068391028e 0x283400e83530812 0x1742ae838f0686))) (q (q (w 0xd14166805707ae 0x51c19e80f70022 0x130a02bc343059a 0x15c0d780571866) (w 0x3240ce405d81ae 0x3de17f821881af 0x67210cc07715b9 0x3a4166c8631a06)) (q (w 0x2a219ec8630e96 0x268c0fc40a980ee 0x25a435684f7068b 0x34cc031435389de) (w 0x215c33183f7123a 0x2b4c4218143151e 0x35c277834480c7 0xf2c031880b0bd2)))) (q (q (q (w 0xe5427787b507f6 0x208c054803f02e2 0x218c20f833d02f6 0x256409189c080c7) (w 0x24d435684f509aa 0x18c347896906a6 0x18e4318395083e 0x1ab427a820d172d)) (q (w 0x2c8c48e896906a6 0x1b40b580950136 0x208c054803f00c6 0xcf4431841f02f6) (w 0x1e2407a862080c7 0x7e2031c86300c6 0x25a435684f70b8a 0x13bc2788b23012b))) (q (q (w 0x1fc4431841f015e 0x13bc04a40a980c6 0x2544e68b22812b 0x18c3f88863083e) (w 0x37c68980958152 0x268a057c0630fe2 0x67407f81f9012a 0x1fc405480af059a)) (q (w 0x18e277886300c6 0x2a6204ac2350d9d 0xdb400440a985f2 0x79437681dd071a) (w 0x2bc2e783c4815f 0xbc68982210512 0x2be2aa87e0805f 0x79401788f1069d)))))) (q (q (q (q (q (w 0x2f7c279402f8512 0x19dc49d89110906 0x6c16b40d78cde 0x6e024811b017e) (w 0x2fe42882ff0e75 0x3fe61b83d500b9 0x232091c41d010d 0x25d20f2c91d0bca)) (q (w 0x2432106c395093a 0x195c31b80f9016a 0x1e440e98259049e 0x84c52383f9007e) (w 0xde4113828906f6 0x1aac5f081af0356 0x291c45c40f983ca 0x10141bb84c10872))) (q (q (w 0xde4113838306f6 0x6ac07c8827035e 0x28ec44281aa81f3 0x5b207cc0f90356) (w 0xa3401f41e58ad2 0x84434483cc8443 0x103c48881f0846b 0x5fc38141f18cd2)) (q (w 0xa36140803e84b3 0xb92166cb47007d 0x8b60e98ca1045a 0x16d2064c0c91491) (w 0x31e451682d78be2 0x1da4374433d860e 0x7c07b43458de6 0x1ab408d82e309e6)))) (q (q (q (w 0x24ec09486250cd6 0x1a1c52e8a830d4e 0x3de096803e803f 0x13ca007c00f007d) (w 0x1ab408c801b029a 0x1a9c49d86390c4a 0x1a1c52e8975003e 0x4b46c5401b85fe)) (q (w 0x46649b8134803f 0x183c49a80a90905 0x107c68f40a9918e 0x18bc35684f70552) (w 0x1cc43a48d21003e 0x46e395874b0336 0x8da094c29d007d 0xfa0a6cab10d2e))) (q (q (w 0x2dd401f42378f52 0x4b44548a4a853b 0xde407c8560825b 0xa040d24015802a) (w 0x68c0d0824e834b 0x68e0c387508343 0x8e2068c27f01a1 0x1c64428424f81ea)) (q (w 0x24fc539427f865a 0xcb605a8c1a8503 0x6240ac435381ea 0x9ec21388fe82b3) (w 0xdb609a873484f7 0xde620884db09e9 0x183418bc317066d 0x2a2180c3790602))))) (q (q (q (q (w 0x14c141437b81ea 0xc3412a8a9480a7 0x3c607881668507 0x4721bfc0630e4d) (w 0xd3c05a411d841e 0xe2e59d87268707 0x8e417c835313cd 0xc9c1928d131132)) (q (w 0x1782192c34f1016 0xc8c12f4345868a 0x135420780fe8647 0xc8a1c7c719096a) (w 0x22643f882f906a6 0xd3c1928d131016 0xf7402882348647 0x3cc028cb230802))) (q (q (w 0x31e409788d2846b 0x20243fe8c2d025f 0x62469043259836 0x139c267844b0296) (w 0xc7c148869c8297 0xe9c601815d03ae 0x19bc03686a7124e 0x31dc10081210046)) (q (w 0xc940a580830ea6 0x47c1c18c1b01ea 0x1e4c3fb834f0646 0x1f5c1e088031012) (w 0x2152011cd130582 0x73c463893502b2 0x309c31980830692 0x3d44918c9904be)))) (q (q (q (w 0x8c1c18c1b064a 0x202440187d70582 0x179c1e08d130646 0x27c35e40238646) (w 0x20fc50083a70576 0x47c350412180ae 0x8c684414b82c6 0x5661c18c1a8047)) (q (w 0x1fe20e7c27906c5 0xbd40e741d791d2 0x3c603f80f0839f 0x1c3a13cc49509a1) (w 0x236c0a542919ad2 0x68e0d1862c8583 0xf541c7849b0581 0x18cc2ca8a4e8583))) (q (q (w 0x3d45398a5b147a 0x2b5456842f585fe 0x3d4160431f881a 0x2c41608cea8647) (w 0xc964d1868119e2 0x25ba1a4c2c119e1 0x10644e7816d027a 0xb04090413d86ee)) (q (w 0x112c26a81c68243 0x7962a381e4838f 0x57c0cd80f50345 0x61c00d811a8347) (w 0x265467587b506d2 0x57c1cb8cf102ba 0x68c2f389a30782 0x17a405a8c1b024a))))))) (q (q (q (q (q (q (w 0x4940d181210472 0x306c4d1819b023e 0x93a00dc5e9016a 0x46e05a8c1b0336) (w 0x2d460d83c10649 0x58c31989350243 0x6e2f4801b0236 0x1a0411c86b71ab5)) (q (w 0xfc1e0815f0336 0x306c4d183488347 0xca408d81a3016a 0x46a0d1c5e9064e) (w 0xc9460d424f8bd2 0x18cc49a83c105be 0x6c0d1824f02c6 0xae4188401b965a))) (q (q (w 0x74c03e82e505c6 0x3d40ac40498092 0x6c03ec19b0fae 0xd3c160832c82b3) (w 0x268c40487fd02b2 0xdc16541a38036 0x268c1e0819b049f 0x306c6168b928573)) (q (w 0x75c0ac82b9016a 0x200c3fe81a30ff2 0x75e00d89a30782 0x19ac0b1804902cd) (w 0x2e8406a40498c72 0x59c078806d01ab 0x1a9c05a86391836 0x66c3eb828b0242)))) (q (q (q (w 0xd3c0ac87f90ffa 0x3c600d81d70346 0xb9410b80010549 0x181430786490cb6) (w 0x8a417982fd0c66 0x303c4998c1111f2 0x3c401f81d319d2 0x68c3fc8159069e)) (q (w 0x200c3c987ff02be 0x20240cd87d70782 0x2ee200dc01b1346 0x31744bc89750406) (w 0x654155806d0e66 0x268c50389e1027a 0xf041a780b51836 0x3c60af801b0fee))) (q (q (w 0xbfc54b86330521 0x1f5c00d819517ce 0x1f44d188090336 0xbfc0f0813480fb) (w 0x306c404873318ba 0x2d460d8395032a 0x1f5c1e088030036 0x1fe403e89a30336)) (q (w 0x268c404853501e2 0x1f61e08803100a 0x128411c82ff0689 0x33c45d681951a42) (w 0x66c05a8c1b163a 0x46c2f389a30782 0x1f600d807d0bd2 0x2652078c18f0035))))) (q (q (q (q (w 0x3192078c0f1024a 0x65c1df80a30516 0x2e2451780ff061a 0x48621a80570b72) (w 0x2e00580110029 0x1f400d815f0241 0x1fc14580d48023 0x25d401f86a700da)) (q (w 0x31741ca88c9090a 0xf0440187f90e66 0x58a00acc1b1346 0x306c00a80f10232) (w 0x33c40ae8d210472 0x46c0ca80b51836 0x1f400d83c10336 0x2214008834f1346))) (q (q (w 0xaec16982268023 0x28041d384070126 0xeda00ac05707aa 0x6e006814107b6) (w 0x1f6353866b03d9 0x1fe0f689310269 0x26aa049ca15007d 0x1cec05f80e914de)) (q (w 0xe440b589ce81ab 0xf5407486870d42 0x3261ca80c881e3 0xe3a08cc011170d) (w 0x33c469080f1129a 0x7cc074819c81e3 0x3c467586811a42 0xd3c05a8c1b1716)))) (q (q (q (w 0x3c608c817f02f6 0x3fc47682b704ad 0xf044d180f081ff 0x60c08c40f1965a) (w 0x86c01f411981e2 0x27e04f803e8237 0x29a04dc09b007d 0x91c05140a7848e)) (q (w 0x49612d803e8147 0xfa09ec287007d 0x91c14d41418516 0x23e047803e82b3) (w 0xfa050c0a1007d 0x258401f415d850a 0x5ae57c803e82bf 0xfa0c7c31d007d))) (q (q (w 0x94c01f419d95f6 0x75e555803e8347 0xfa0f0cb77007d 0x2fac01f4205840a) (w 0x89e5eb803e8437 0x7aa0eec1dd007d 0x351401f41eb848e 0x95e415803e84a7)) (q (w 0xfa030c061007d 0xc5401f425b8cfa 0xa1e30c803e850b 0xfa145c7c3007d) (w 0xe3401f42918d5e 0xae61cf803e8537 0xfa099c133007d 0x111c01f42bb8da6)))))) (q (q (q (q (q (w 0xc36384803e85bf 0xfa01ac035007d 0x19401f404b8096 0x38612380e080cb) (w 0xfa02fc05f007d 0x6c401f41d583aa 0x6960d2803e8363 0xfa0b0c161007d)) (q (w 0x43c01f405b80b6 0x86010803e821f 0xfa13ec27d007d 0x6a401f42dd85ba) (w 0x3ee12380fa8353 0xfa0f3c24703cd 0xbc01f424797ca 0x4b6096803e805f))) (q (q (w 0xfa18ac31f007d 0x25c1ec403f81a2 0x2e1be800a812f 0x346078819b0471) (w 0x4406881190465 0x24441c740118336 0x178423786f081a3 0x8c5c340f18a6a)) (q (w 0x4468441198022 0x1be406886768467 0xe9a068c2f90eca 0x286050819d0262) (w 0x2a7a0cec1730105 0x103c63b86770772 0xf54050809312f6 0x743fd812e8127)))) (q (q (q (w 0xbe416c880b016a 0x7ca18ec34f0143 0x1ae400a88bf1326 0x74068838f0262) (w 0x24c18e85e7016a 0x8c16c834f110a 0x8cc17c81190022 0xd3c0508232802b)) (q (w 0x11ac49d814c8047 0x31dc55b892b0cde 0x104420b819d05f2 0x18c5d380c903e6) (w 0x1ed41c1801d03f2 0x33ac34080230bce 0x4400a834f072e 0x2cb4119811905b2))) (q (q (w 0x11945538450802b 0x12042ef81a701de 0x29ec3748ca1090a 0x199c33489270d8e) (w 0x5600a8cf08047 0x4d2031c7d306d9 0x249c49d80cf0a32 0x128463b8a870cde)) (q (w 0x5dc690801d0106 0xb64008817d016a 0x1a0411982f9069e 0x268c6788119002a) (w 0x97424a805c8023 0x1b40e3401587aa 0xf541d38a0109a2 0x20e491811f00bb))))) (q (q (q (q (w 0x162a049c4930075 0x28619582d103ca 0xeda064c0e90151 0x3ac02940d187aa) (w 0x14e2e6830907aa 0x461a7808d0021 0x8e2075c5630489 0x1eec4b640118022)) (q (w 0x2c84020870681df 0xde418b41198eee 0x53606d87a68263 0x208440a82a91045) (w 0x466898010833b 0x420e3c37f1119 0xb4c16f41e58642 0xf6c1a841f38022))) (q (q (w 0x86c0ed8133010a 0x4dc5e18d2b024a 0x4416f8c93059a 0x82c4e7869e826f) (w 0x2b409c803904c6 0x14d400784031aae 0x208440a881b008a 0x324c0f98137103a)) (q (w 0xdc436e40398022 0x89c092871104c6 0x206c29a807b0362 0x66c1188821102a) (w 0xe60088c930072 0xbb414e809f035d 0x324c15d83d5062a 0x4b442e409f8022)))) (q (q (q (w 0x1fac05a87831226 0x72056c01106b6 0x1dec4a880b5025a 0x6c6008835b0fc6) (w 0x9fc07b85f30fe1 0x26344888a03135e 0x19d433b862f114e 0xd8405681b10cde)) (q (w 0xce419d829104c6 0x2d4156801d0666 0x7cc04f82df09fe 0xe600880391926) (w 0xeb207bc1290461 0x3dc434884b083a 0xf2c1ea806d04c6 0x15842b18a35024a))) (q (q (w 0x324c169825b0352 0xa2400880390462 0xa2404f40398072 0x441ea829d05a6) (w 0x7cc0598038813f 0x3de14b80108073 0x420d8c34d0021 0x324c008420b843a)) (q (w 0x8ce14f8010843b 0x420a3c1470021 0x4e40084145828a 0x50e0a180108273) (w 0x4209fc13f0021 0x4ec00842398662 0x91619980108277 0x4212ec3350021))))))))) (q (q (q (q (q (q (q (q (w 0x79410b427f8672 0xa5e0f282a4842f 0x4214fc2b10021 0xbb400842a585d2) (w 0xaee36c80108563 0x420afc15f0021 0x2c4400842d193d2 0x63e0c7801085b3)) (q (w 0x42174c9470021 0x268400842ed946a 0xc5e5ac8010862b 0x4213ac2750021) (w 0x22ec008431d944a 0xc865a98010863f 0x42192c1e51845 0x814008404d809a))) (q (q (w 0x86e10d8010840b 0x42188c1e50621 0x7ac0084227844e 0xc9e69e801083d7) (w 0x42194cc870021 0xabc008432b9a36 0xcb61d58010855f 0x42198c9f50021)) (q (w 0x214008433393fe 0xcd64e08010810b 0x4212bc2570021 0x2a3c0084339867e) (w 0xd061a08010867f 0x4212dc25b0021 0xb3400843459aee 0xb161628010859b)))) (q (q (q (w 0x421a4c1e510a9 0x291c008434d94ca 0xa2e1458010869f 0x42148c2910021) (w 0xec4008429b8536 0xd4e0f2860686a3 0x4214ec29d0021 0x2904008435b9962)) (q (w 0xaf60f282bc86c7 0x42099c1330021 0xc3400842df85be 0xd601a8010861b) (w 0x42032c0650021 0x29ac008405f80be 0x5560aa801086db 0x421b8c9f70021))) (q (q (w 0x69400841498292 0x7060e08010834b 0x42087c10f0021 0xcc00840218042) (w 0x16602c80108067 0x4213ec1e504f9 0x6a400842dd85ba 0xdde69780108353)) (q (w 0x421bcc9e50021 0x7c008400f801e 0x460968010803f 0x1d42024c1e50091) (w 0x4b63f787f10552 0x1e1c487849b01e1 0x3c63c187770f02 0x1e1c445889b10a1))))) (q (q (q (q (w 0x74293894b0936 0x2e4554899683cb 0xdb447280d905a2 0xdf6007833106a2) (w 0xd843ec89230ee1 0x20521bfc8bf0c72 0x1f8c3bd89510022 0x741bf86b91906)) (q (w 0x98c0a08221016a 0xcec08f81390522 0xcaa008c24504fe 0x4cc67a831d0556) (w 0x2ac0928c9703b6 0x4407b829f0572 0xe40d2809f049e 0xdf40424011843a))) (q (q (w 0x71c42941db843a 0xa462f281c790e2 0x12c0ed821b0442 0x69410e809f084a) (w 0x4401c80b30b86 0xa6c16981a88023 0x6a610e8085055e 0x6ec01a858f05d5)) (q (w 0x9d41228359062e 0x51c0a2821b051a 0x8740ee83390352 0x4401c81a98336) (w 0xe60a686bc8023 0x3a056c0ad1039 0x58c0b3811f00da 0x58e08782ca829b)))) (q (q (q (w 0x26c00741678022 0x50c04dc1610266 0x4d20b0c01102ce 0xa940994167857a) (w 0x8c403d88690252 0x4414581430352 0x2de411b407b82c2 0x2ac0ad84ed1762)) (q (w 0x23c08b8257099e 0xcc41b682d3061e 0x87404d800f010a 0x440a1807b021e) (w 0xb9c0b74011813e 0x1ec2e28010811f 0x1ee16982dc8023 0x138c580815d06cd))) (q (q (w 0x95c1a68013014a 0xdb400783ed04b6 0xb2c0c7821d06a2 0x1ee03d82d30022) (w 0x1ec003821d06a1 0x138c15b84ce80f7 0xc7415582528137 0xb7c15381c08253)) (q (w 0x68c12082b9061a 0x4a40998031024a 0x3c042833106da 0x1ec094c011043a) (w 0x4ce1b6801280f7 0x9c3a8898f0fe1 0xe6c27e41618fb2 0xb7c02585810596)))))) (q (q (q (q (q (w 0x158412d821b0992 0x87403d82d30022 0x70639783588353 0x1f620edc2ad0489) (w 0x18b4034825f184e 0x1cbc11381cb0326 0x77619d824106b2 0xfe01f815d0155)) (q (w 0x89e66e88350359 0x1b402283cb1186 0x2ac2b7834502be 0x248c05e415f81ee) (w 0x89c64c40bd82ca 0x2f4317866f02c2 0xfc0af82430796 0xa8407b82a71426))) (q (q (w 0x98c10e81dd048a 0x2d400e80ad05be 0x1e2429a835c807f 0x1e1c50186db0ee2) (w 0x2b400e803f0f02 0x2ab409b84ff016a 0x51410d826305be 0x47c0088139028e)) (q (w 0x27c10e81a900f6 0xbb462b802c807f 0x309c31781cb0cde 0xb603481ff029a) (w 0x160427e820f0331 0x4e42b0825b0992 0x86c11081411886 0xac17640ad843a)))) (q (q (q (w 0x97c3ec40298052 0x1caa015c069005a 0x1db43c386c3026a 0x474353862d0056) (w 0xb5419d802906fe 0x6bc5e18245006a 0x4f40568205055a 0x86c62182630282)) (q (w 0x1ec08f8147028a 0x740d2821d013e 0x6a4008803f016a 0xb605a862c8057) (w 0x21412d804b06f9 0x27c0d282d3043a 0x2b40f9403f83e6 0x2cc1698011007e))) (q (q (w 0x4a40b1802b8056 0x208201fc02b0286 0x60c576404b80c6 0x95c042833102ee) (w 0xfc01580110a0e 0x274a015c02b0286 0x214157837705a6 0x874015802f001e)) (q (w 0x64c39688c2807f 0x29413185c5176e 0x6ec0db879902d6 0x86c34d80750372) (w 0xbc0cd8145028e 0x27c10e802b0022 0xfa008c03f023e 0x1f8a008c0110286))))) (q (q (q (q (w 0xb34009402b877a 0x44123836d06a2 0xfe1b68126805f 0x4c120852b0249) (w 0xb7c1a8836d0662 0x75a031c011043a 0xfc052806302ba 0x3c0c78351000e)) (q (w 0x23410e80850022 0x33341af400f8022 0x75429581e0807f 0xa14042836d0156) (w 0x3e10e8011001e 0xa72031c2f90501 0xf540a28147035e 0x8740078011050e))) (q (q (w 0x1ee0a28aac80eb 0x68a04fc00f028e 0x2ae12081c10362 0x18bc3568c831985) (w 0x2592056c27d017a 0xf2c02a85e50b7a 0x2b4184856f0aba 0x2ac19681c30e5e)) (q (w 0x27c03285cd003a 0x47c00881390436 0x19603a821d001e 0x19c204fc0a502d5) (w 0x18bc337833b06c2 0x4740348c98814b 0xa84167802b02c2 0x1ab464180a5048a)))) (q (q (q (w 0x18cc317860f0cde 0x7402a8317017a 0xd401480090b9a 0x504110828d013e) (w 0x51c621821b04c6 0x3c08f8139028a 0x4410e8065050a 0x234008400980ea)) (q (w 0x44004808c801f 0x442e080110b9e 0x874017800e8013 0x86010808c801f) (w 0xa600480110236 0x4940e581d10ce1 0x18419d82410542 0xcc02f832d010a))) (q (q (w 0x240078029021e 0x3e008808d0022 0x4400781c30041 0x16c0dc400f8012) (w 0x4ec09f80110236 0x4400780210012 0x173c00885c10012 0xb4c00a40098022)) (q (w 0x126c6878852801f 0x345c2f2896510e2 0x9e41e580371312 0x240cb82d3009a) (w 0x1c9a010c00f0023 0x25943f8888d04d2 0xa601b8d170bca 0x3c014802104b9))))))) (q (q (q (q (q (q (w 0xa2010c2b50012 0x44014402b8316 0x214a008c009001e 0x32cc3c4888d06ea) (w 0x123c00e81570bca 0x13b423b8387074a 0xac00382d107d6 0x45c18f80290322)) (q (w 0xa4008819704ba 0x460108009001e 0x25944298d031a1d 0x9e466183cb0bca) (w 0x1340c882d30b86 0x65c18c829306d6 0x82c15f800f0052 0xb62007c0110012))) (q (q (w 0x1dc2007c00f05a6 0x7459a87d308fe 0x8ac58483248023 0x214c07a8d668043) (w 0x1fc431d8789111a 0xdc68b85e5002a 0x3e007800905a6 0x1edc4298cad0e4d)) (q (w 0x245c58285b28053 0x29cc47c86350426 0xa2015c0f503a6 0x2422014c08100e6) (w 0x3d401585491142 0x179401b8d170f6e 0xa400481d306b6 0xd6c2f28009049e)))) (q (q (q (w 0x1e242f2888d05a6 0x3e00785e50256 0x2447c821306d9 0xa601b8d1701ea) (w 0x1b404083a710a5 0x74c2f280090052 0x2400785e5111a 0x17943f885e50f12)) (q (w 0xa61168486801f 0x273c207806d0055 0x121c1c88ba7145e 0x183c49a82e50b32) (w 0x3d40e989230c66 0x345c44687890fe2 0xb4c00485e5006e 0x3022007c00f023e))) (q (q (w 0x9c40e782db0042 0x177424f885a8043 0x164c15188910bbe 0x3d4598898111ee) (w 0x18bc3378633118e 0x7e437a402b94e6 0x2c1a017c8531986 0x35cc1fe85790426)) (q (w 0xbc4c582730842 0x245c356882310a6 0x18bc2f28965131a 0x7407a8a730c6a) (w 0x3c2e08009006e 0x218c17c802a805f 0x179401b89890f6a 0x145c00485c1005e))))) (q (q (q (q (w 0xae0078055001e 0x252017c4a105e9 0x11342c8853b0822 0x21c452d8393096a) (w 0xbc659819503f2 0x231c356888310a6 0x18cc31785e51312 0x173400e80f514e6)) (q (w 0x17042b885170ce2 0x216a019c00f0056 0x260454b849f0546 0x262417c837b1662) (w 0x3d453980dd0c66 0x145c0048037003a 0x3c01985c10ae2 0xae00780550056))) (q (q (w 0x2401580811a21 0x128417f81bc8057 0xac02a4033819e 0x3ac2ae402b801e) (w 0xbe417782130456 0x18ec60488f70496 0x32ca01ac7b51046 0xb040178871032a)) (q (w 0x19bc01a85c11312 0x18d4317898d0caa 0x259428b800914e6 0x179443180f507aa) (w 0xe8c48e402f806e 0x1b41d389cf028a 0x179401b8357005e 0x2622017c00f0056)))) (q (q (q (w 0x170400e88710646 0xd62f2803700a6 0xba029c19d0ea9 0xae007802b006a) (w 0x1d8c35e828f09e9 0x152017c0570582 0x3e095800f0056 0x1744007402b8b9e)) (q (w 0x1562e2800e806b 0x21c202dc49b03e9 0x223442981f903ea 0x17944b289891a2e) (w 0x17e015803500aa 0x18639381931965 0x2e9c04080410826 0x214c411863b175a))) (q (q (w 0x17944b289891a2e 0xd402f80550012 0xd6015800f0336 0x1de42e2805b0f0d) (w 0xac3c0800f0ba2 0x10601a87830eee 0x1b0c39581930231 0x174429a87790826)) (q (w 0xac3c085c50f0e 0x66c3b8878304e2 0x1043bd8009001e 0x63464f4035806a) (w 0x9ac180861c8083 0x1ab402dc13104ca 0x66c411405f8cde 0x2c2032c00f0bca)))))) (q (q (q (q (q (w 0x8ea03acc11126e 0x176c5668303089a 0x104446389350bbe 0xe546008a530d1e) (w 0xafc018830a810b 0x1ac0f1840f0176 0x47c09c823911be 0x1c00283b70ac2)) (q (w 0x2b32002c03d0206 0x2143478591126a 0x99400283cb1802 0x2412002c08104c6) (w 0x2ffc02883cb13b2 0x1418d80318d2a 0x834659807501da 0x345c1b481c7072a))) (q (q (w 0x22343da8883006e 0x204169835b0cfe 0x226406d80190012 0x1284030400590e2) (w 0x1954109848518ea 0x18cc31a8561126a 0x243268c110796 0xc201ec863072a)) (q (w 0x64c39381fd04de 0x3cc07380ed1966 0x220c0048081007a 0x174443183950f6a) (w 0xb4c44c888d000a 0x15401a800f10a6 0x8d2002c0650056 0x12015c0c3072a)))) (q (q (q (w 0xe9a002c4f90bca 0xeba018c05700f6 0x31cc40a4035831a 0xd0c002403d8336) (w 0x6ac1a84005801e 0x29c578816e801f 0x2c4c12e40518012 0x32fc5d7405586e2)) (q (w 0x35c1af4061962e 0x4240b7406585ee 0xb1400480a7001e 0x340c2c3406b800a) (w 0x214c4388ba70fe2 0x1ee00e85e51966 0x2160b48179006e 0x41403dc07b12c9))) (q (q (w 0xb14042800f02f2 0xa42042c5c1000a 0x50c04285c1006e 0x16440e4085800a) (w 0x2162e28084812b 0x27e06c806d00a9 0x1d2c3a28a9b0e51 0x3a052c75f05ee)) (q (w 0x34dc055c005058a 0x2b62e082d3010a 0x2c658f81131401 0x50c0428005015a) (w 0x2160428343000a 0x22c0348061120d 0x1ac26a817900da 0x242e6834d15d6))))) (q (q (q (q (w 0x231c06a4061800a 0x19bc33988510fbe 0xfbc0348c570f76 0x29c56940ad84e2) (w 0x1cfa05dc00d02f2 0x19cc43787e30192 0x9c41f78c57015a 0x2ec0b480850ce2)) (q (w 0x7205ec009000a 0x2ac0b480bd00c2 0x1a40ec4061810a 0x43407e801d1716) (w 0x208402c816f01be 0x207440a87d90c8e 0x9ec38b4059800e 0x92c48c88cf10a2))) (q (q (w 0x3f432c816f00da 0x16413880ad02f2 0x37c1f780a8815b 0x1b438d816f02f2) (w 0x19cc467824b18ea 0x25443f188f70cde 0xf2c056884710de 0x9c401b801d076e)) (q (w 0x84c04280590012 0x14030800706a2 0x1b94574405992ca 0x1b404886b906e2) (w 0x28041d3838f01b2 0x15c00780050012 0x2084045801d00b2 0xe9a030c815010a)))) (q (q (q (w 0x140048a01013e 0x15c007816904e2 0x2c402c80610012 0x140a1800500b2) (w 0x2142e7803c801f 0x1b4047403d801e 0x6c1bb805506e2 0x18ec0028009006e)) (q (w 0xf400780090bca 0x214424d8844807b 0x1a5435c83fd09ee 0xcec10982e880b3) (w 0x22fc30a8c090496 0x1a5402c81e880c3 0x17441db83cb00c2 0x5bc0368b1f000e))) (q (q (w 0x22432c86e50216 0x42c0b78095163e 0x4041db4059800e 0x1b400385d11a5a) (w 0x164435884d0cb2 0x42c58f816f0112 0x2140028009007a 0x173c01c400f801e)) (q (w 0x140a1800e8073 0x2ebc2ce873a801f 0x1fc46818064807b 0x37c18f833b1966) (w 0x32ea02cc5e5003a 0x1524331855506da 0x2e405b858b0b12 0x2ec02c816f02e6)))))))) (q (q (q (q (q (q (w 0x24283830f06b6 0x17940e38871000a 0x4ca02cc00f0b82 0x162c2c485490aaa) (w 0x5cc05c80b70cc6 0x29c0b7850706b6 0x36006800902de 0x2ac2e180590ce1)) (q (w 0x994374836e80b3 0x35c1708c57124e 0x1ed4074856d0726 0x32cc41187f110a6) (w 0x19603485e51312 0xdc5c5801d0ae2 0x2ac05d8059001e 0xb2c28b8009000a))) (q (q (w 0x1666618059006e 0xbdc24281d30565 0x340c5d3888d01d2 0x742f28cb30fe2) (w 0x170c2e080090ce2 0x6fc15a8328810b 0x5e40b889d102b2 0xedc33f8555010a)) (q (w 0x1c1a8820b0012 0x3c28385c300b2 0x2e2c0324085800a 0x862032c01d02f2) (w 0x7e4429872716f6 0x194047c5e50117 0x19600383b70796 0xdc03285170595)))) (q (q (q (w 0x1642b880050012 0x1666618085001e 0x7ac19440658ba2 0xddc193810701f6) (w 0xe62e280090072 0x2241db83cb011d 0x6c01c80070216 0x142e2800900ca)) (q (w 0x10a01cccc300b2 0xd1c26281bf062a 0x67c2768359070a 0x115c066899102b6) (w 0x30cc190809108b6 0xe9c500854d07aa 0xe400780050156 0x3c04e83a6801f))) (q (q (w 0xe2007c039000a 0xa2007c00f0686 0x50c0074029872a 0x5fc035400f800a) (w 0x21c201cc19b000a 0x10e1e585e50116 0x5fc0538b15069e 0x66c0558039058a)) (q (w 0x3c2e08009000a 0x3c0cd807a80b3 0x152418c85e280cb 0x4c276847708f6) (w 0xc7c06981b1066a 0x5d415d867f001a 0x16416980650596 0x2405580bb0072))))) (q (q (q (q (w 0x36007819b000a 0xa442e08043076d 0x340bf8037000e 0x50c002800f0012) (w 0xf541bc400d800a 0xb2429482d28027 0xf543318385061e 0x3c01b8175001a)) (q (w 0x4445cf400d800a 0x50c006400f8336 0x604035400d800a 0xe62e8800d000a) (w 0x10e00281810019 0x1794411838b10a5 0x97413f833b0426 0x6c004804300a2))) (q (q (w 0xcba00dc0050072 0xb2c51783151632 0x55414182550652 0x28041ea8c3301b2) (w 0x4c055800d000a 0x340bb801b0156 0x4e00d8343000a 0x1c9c0e488eb18e9)) (q (w 0x179465988530fe2 0x340c080090ce2 0x4c00383510426 0x4c00380d1000a) (w 0x342c2404007806e 0x239c33785911276 0xc1c250826f1326 0x345c65988230e4e)))) (q (q (q (w 0x6042e885e51312 0x1c2e2810b163e 0x24002800d0026 0x1e006800502fa) (w 0x1c00681830009 0x2cc002c0050286 0x360028288800f 0x232009c0050169)) (q (w 0x354c40d401b800a 0x1cd43b887d91022 0x1cec17b87de806f 0x1cac17b876c8073) (w 0x8a430681308087 0x18bc0a988f90d5a 0xbec17880e503a6 0x2cd440d8037118a))) (q (q (w 0x1f6440887351046 0x1dc43cb8817102a 0x21cc02d888c80a3 0x24cc58b81d30e86) (w 0x1ab433780811302 0x1fc202ccc110c5e 0x1f943f1873100b6 0x19bc35681a100b2)) (q (w 0x304431a862f0caa 0x1c3202cc0811302 0x24131826f0142 0xb8c493805e80b7) (w 0x17d4518405f925e 0x214c024803f0d72 0x1cec3ef8baf1096 0x240028059108e)))))) (q (q (q (q (w 0x1e240e9805e80b3 0x1ddc3bd876d0f02 0x1643b3877d0e56 0xa43a140598012) (w 0x24d4307800905ee 0xdd43f440299416 0x18cc01487e30e62 0x10c3e480091822)) (q (w 0x7431680590072 0x6c00480510026 0xd4c000821680a3 0x183c31e82e50c96) (w 0x54c31988f90452 0x8241788d2903a6 0x2cd440d803705f6 0x205c3ec88110e6a))) (q (q (w 0x2400287710f2e 0x9c51f87508003 0xd469140378fe2 0xd7c01b893303a6) (w 0x304460b862f0cde 0xd405a8bf2806b 0xd7a01ac0050012 0x249c38b866f0082)) (q (w 0x2ebc10482e3182e 0x400480350fbe 0x289a01ac01b00a2 0x249c383866f147e) (w 0x2449782e304de 0x74c01680378f12 0xd4395876d0f02 0x1440008009000a)))) (q (q (w 0x13c39e40358036 0x13f2014c2f70052 0x16c22284b909c6 0x9c413787eb1956) (w 0x18bc337802902c2 0x1f240048c110c66 0xd401c8005005a 0x10c028801b0002)) (w 0x600d8001006a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7600932362261376516248),(1,1805962143481282566),(2,1589363),(3,2040002),(4,1589294),(5,195),(6,1589431),(7,7896138814784097435787),(8,4665484109443462419885230689615919),(9,1761474),(10,16107978959),(11,62265066808017147323080719),(13,1892546),(14,14362787926),(15,10551929466763845296150),(16,53175245398901612142931078489875726370),(17,423331371335533432464977019207046794764335),(18,8154402232967904018479),(19,123707273224246),(21,6774579849564802025256273381089294),(22,819742003801505815),(23,7140022261312540744632717338206230),(24,1080977723042676870),(25,4464634531226933575705),(27,37388472560122566874513779057055965206),(29,4132543599405718667321),(30,51512250300960637877750685256005312534),(31,26296534923594534450675743),(34,105562713768000),(35,132505044361410),(36,130870426294833415283007510),(37,56829527426903962384450532925260693559),(38,1008912432087941150),(41,106394622720059807428698176),(42,53803065731056517876408334),(43,1695883),(46,62569069195365333864996895),(48,130872086546841543041736718),(49,36573216069575572896079886),(51,124528251687765581784162329),(52,1116998272919207993),(58,299612622925977310127934660630),(62,103669853607938883508887577),(63,36573806464473370882072601),(65,86445833928244161608605727),(67,7748069404107633582094),(70,1892466),(73,33853797202363193859080249),(75,1035945575932223627),(76,23878314304437908421132305),(77,123709353574514),(81,5829819724262903169071),(82,96722920708970823677304879),(87,74962293182692813964902571),(89,2039922),(90,1761394),(93,7600774714831592800303),(95,9150512885651294593079),(96,10182981059647096684565),(99,56831271426894235268499945912483307554),(107,11843503302996367433750),(110,247723820377620494),(112,4868347825001918953385699486392367),(119,337599989490908789311275045379362437660719),(120,41210936217151953296274312369671954462),(124,94018043199622),(127,1085488470368469106),(144,8892344067256636416158),(145,7748141471047520346126),(150,106394622530888827910414390),(151,309521583406453126157295878199),(156,1286299),(161,1302683),(164,56823313798890575488008206),(165,86445649023949312855629846),(167,19442231328228242143259605249863049250),(169,4665464298171224442130085615886358),(171,5030631862445970836595770831593519),(179,37481165033577533101498393),(182,116561924391106),(194,8855256894083166822423),(205,1581239),(211,23757471843),(214,9150449851753615007760),(215,124804368777350),(218,14905419600110310195234),(226,932351785292611718),(227,8486511197884494512252),(230,86743637538542289527496718),(237,124807187611762),(239,846820506821127387566534443087),(242,56829527426906984994210541569772888146),(243,4868347825001033401583770371022895),(246,93696215596118192817561625),(247,9150548930945954291766),(248,1400734389587599385),(251,39881505337842623694847602782835703855),(253,16624574865262352122691598),(254,130869909614858166656557073),(256,36573216069578322816000014),(257,1013426478418354370),(259,1085491219483205826),(261,1417387),(262,31133418915283601272807438),(264,1787947744971800582),(267,163830185680906),(271,1085491219147604110),(273,1841990940500246534),(274,1805998431794724936),(279,91277921235013572783104045),(281,873796743262683250),(286,114912522731674),(287,34155954825249060334985233),(296,8855473096552094556231),(300,869282149457657872),(302,12617924762),(304,8892375602350840627376),(310,9150296712870456139806),(315,176482018385942),(319,11946770586),(320,3209985700643714883598),(324,1499250),(330,14942425704640249831496),(331,1378164161628233746),(332,4575283473772280610860),(339,124808731189362),(340,12987070844371909402653),(341,15235440754),(342,15235178610),(344,13557194866),(347,14295916658),(352,7637497035402818871318),(353,14161436786),(363,37783396411922746649845816),(372,12617859231),(392,4206091864025759563782),(393,869296444452053127),(398,1720459),(405,15168258187),(409,11946680459),(410,14765670559),(411,123323420671525002857349199),(414,37783396411920547626623001),(415,14765605023),(416,113812876837021),(420,62480652685583583982843168605641965590),(423,14094516383),(425,282280554021248159845097685010),(426,2398346971400487780369),(429,16175087789),(433,12617924767),(434,299615645461887276137289482254),(441,100953570727747032017616910),(448,5030592236878368783466428287647774),(452,7464540824947335655428507786666014),(455,1585380876408856663),(457,436896997912944662),(460,106115490054193),(467,113812473856142),(524,13893181582),(552,1522279351851835410),(564,869294794311385104),(568,4612231018311381049395),(569,932338591153078406),(629,2398324453952106733582),(655,108202698242195238399959087),(663,4464404830053416173606),(672,34155991763778153507987503),(724,31133049957884130555584529),(733,4464580488031405129753),(774,15089887040847405711394),(775,3449143),(778,3547439),(785,3318037),(787,569510452266649154075951882262),(789,3416349),(790,963870386419859479),(791,3383583),(796,3547423),(806,31133049944370582357532694),(810,3481903),(812,1080987069696835665),(817,1008918480274292890),(821,3547447),(828,4169432579004432842800),(831,16175087821),(835,12618009843414642122777),(845,711649014735487006),(848,7453178213453494149142),(865,8486430102296889712670),(882,1080969473349263407),(906,34154552733074675485499430),(908,1585333595798208599),(945,1116978477548707933),(949,19647258430254539801411598),(965,309521583406471141107037642808),(968,819735405792378934),(979,1008886590141939808),(985,36574175471422335386845231),(989,34155733468823776118898735),(1109,106394622720041111435591705),(1111,9150621011627119288416),(1112,9150621011629736509529),(1113,69518842983037269615321177),(1115,106394622792125097779667036),(1120,2941215),(1123,3449209),(1124,31133086873890275574669337),(1127,3383599),(1142,14765670607),(1145,11142297321521979711530),(1147,1441214007528063023),(1148,1734183115005848895502),(1156,1771099121151404851214),(1159,9150449851754554531870),(1160,3514721),(1162,176478126571600),(1163,3481935),(1171,3383607),(1172,36574286156372784414244886),(1173,4464634531777360658488),(1174,2629943),(1177,23878351220449002249248790),(1178,3449175),(1180,3247018808625449877526),(1181,3383639),(1189,9150593984536427307062),(1191,13097638680886774136866),(1192,9150593972441799458873),(1193,8265069173412978876431),(1204,3383631),(1206,5030631862445306618670890688716847),(1208,8855364983772758269967),(1212,123709354033359),(1216,2398328957551734079502),(1222,3481969),(1225,1441187618644942865),(1237,13872496542762679066649),(1239,911198830801286066893874798640),(1244,2398346971951317467150),(1246,3579082724901046837265),(1250,13872496542762075086873),(1251,13208332681418425950255),(1255,13893157006),(1261,7464496241572475404430595062095889),(1285,3449191),(1287,15101173914),(1301,8486186851289478258712),(1304,1585320401323089945),(1308,122105197422654854925770786),(1328,1585333595798102089),(1331,114363102478471),(1337,1288077325875011598),(1357,11806479219254303776797),(1362,8301962680806012215311),(1366,1080970572995838086),(1383,100949106403997718168084494),(1393,7637771781922016583734),(1398,864795044317855900),(1403,100949106403997718168330257),(1406,8892339564757392293904),(1410,15168299178),(1417,6973639411135840378894),(1419,8486511180284925698087),(1424,927828394320977935),(1425,12322888959833724805134),(1428,31133086873890274500878350),(1432,3209985700644520189966),(1434,7600923336362504347663),(1468,1008923428546789520),(1476,13960339598),(1477,1117015867252736089),(1479,127004197142558),(1484,8855364996965891448886),(1485,7600878300365559554063),(1491,1035941172315086919),(1495,8486430115490425069607),(1526,9150512868060786516039),(1532,9150620988537844391975),(1539,36574175471422335386771481),(1543,2914801762269296582678),(1544,1288072927291629590),(1547,2398328957001978265617),(1555,2066283055127776673814),(1563,13960339591),(1579,11807033199947460124720),(1596,4612231005115496538168),(1601,106394622638975222121504855),(1606,1771099121151404851217),(1614,2398346971400487747601),(1627,10551929466763308425241),(1636,106691504047167206748184593),(1639,26296534905579585715617823),(1640,819723307741077527),(1644,113643491624268673533354039),(1646,9150512907648506642489),(1663,927827291655610446),(1681,8486322008206566809616),(1696,8855473083357954695207),(1703,594269252609454745176567570470),(1732,1117016410699268112),(1737,12618117929806504124441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576148 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1cd440d807d0095 0x1414480008053 0x208404680288003 0x14009801d000e) (w 0xa600687d90012 0x2c4a01ac4d5067d 0x5bc12e827f00da 0x8bc3f740398012)) (q (w 0x119c1da88b30532 0x1eec4d786791162 0x233c13888b7083a 0x244433a898d0cde) (w 0x2242020c8f70cee 0x1fac3a2825102ce 0x55c002896d0082 0xcf444840418012))) (q (q (w 0x55c02080ef0e8a 0x4c00e8b8b011a 0xa4002800700d2 0x7c417040418012) (w 0xd8c2aa82a10b12 0xd7c131833b05d2 0x3a406b86a118ae 0x4bc3a440438286)) (q (w 0x8a021c0430e96 0x21bc43481ed072a 0x14004873f108e 0x1a401480430097) (w 0x4c00d8b8b003a 0x1060008041000e 0x1f8c3f7833d0fe1 0x7401480410e62)))) (q (q (q (w 0x10600380131716 0xa84691807700a9 0x24170803d05c6 0x8fc381403d8286) (w 0x614074873b0e86 0x315c496803c8087 0xa43728043007b 0x604004800100d2)) (q (w 0x6c00280b5003a 0x10e0008041000e 0x1c9469185330b75 0x24131826f04c2) (w 0x50c04d80e9007a 0x1dc39d403d800a 0xd2c0e9826f0ed6 0x1d2c3a187290e06))) (q (q (w 0x10c0bb8181007a 0x2405a801d0036 0x1040148001000a 0x89201ec00700d2) (w 0x1c340638699082a 0x6042d880e308a2 0x24ec495848503be 0x1fc4033834b12d2)) (q (w 0x1ecc1d487eb040e 0x740f7816d072a 0x50c50780b50136 0x1cc43f2878f0012) (w 0x1fa401387510fde 0xf43ef8005011a 0xa4000800700d2 0x292000c00d0082))))) (q (q (q (q (w 0x241a0823d04ee 0xf541588aad186e 0x28aa006c057000a 0x1b4372890909d6) (w 0x2400684190866 0xf541588aad186e 0x360008057000a 0x309c08f8045074d)) (q (w 0x39400d881b03a6 0x243b887350fb2 0x4144800700d2 0x12841a44029800a) (w 0x2fe413288c7126a 0xa044c08633039a 0x24e201eca731662 0x87c08f83911716))) (q (q (w 0xa2400e83a7139e 0x28aa020c3d5000a 0x1040368281007a 0x740348009001a) (w 0x3600280010512 0x2b8c3f1821f0fd5 0x7bc38682c1180e 0x3439887e90fde)) (q (w 0x305c00e83d50562 0x14000828900d2 0x4c316801b0012 0xa40028289000e) (w 0x244463c88aa801b 0xb8c3bd86690956 0xb43c48787006e 0x1cac3b6878103a6)))) (q (q (q (w 0x1a4014801b001a 0x141448009000e 0xac404e81ae801b 0x15c1ea8015074e) (w 0x712014c0050286 0xf541d382b1013a 0x25c016c0050286 0x3401ec013006f)) (q (w 0x1f8a000c0010036 0x1f7c39887e9041a 0x17bc4d5400d9736 0x222c46386ad0e32) (w 0x18cc317888d10d2 0x1c62021ccb71192 0xcc02485ef0d72 0x212c428884710a6))) (q (q (w 0x240028043175e 0x1d0c03a873e8067 0x24019873b0e92 0x1a1a019c0010336) (w 0x1e043c3877b00fa 0x24019872b0d86 0xcc006876c8067 0x7431680071716)) (q (w 0x40cd80090026 0x11c4170400d8036 0x128417f89c51b26 0x183c463888d1116) (w 0xf7401d4033926a 0x303c49984970ae6 0x1934464851f1646 0x282c48b803303a6)))))) (q (q (q (q (q (w 0x20400f86330c6a 0xa0200fc0050012 0x7c5d780bf154a 0x1c00e800d0012) (w 0x40cd80130c5a 0x176428f400d8036 0xa0435386cb090a 0x2040e983950092)) (q (w 0x3439d87490e86 0x18b400e80050012 0x6c000819b0026 0x1fc3c3400d800e) (w 0x3439586c30f02 0x4c00e801b0012 0x3600380010336 0x1cc43f481ef1651))) (q (q (w 0x343b68b9b0fbe 0x6c009801d000e 0x36000819b0012 0x7e5fc82c1162d) (w 0x4e431786ad005d 0xac402e814b005f 0xa02019c00507aa 0x21bc17f804100da)) (q (w 0x7c019873f02ae 0x7400d800d0012 0x2e2c000819b0c5a 0x30da019c013000e) (w 0xaac0d789790406 0x4841ea80150562 0xcc00ac00500ae 0x1de2019c001001a)))) (q (q (q (w 0x1ae433581ed0026 0x9b461b840f09ee 0x54158877b0d36 0x1e043c3805707aa) (w 0x1400480330e56 0x1c00d800d0002 0x18b416087e28067 0x1405a8015003a)) (q (w 0x1c3f7876d001a 0x36000819b0066 0x137c0bf89bd0e3d 0x56425875d111a) (w 0xe5417f802303d9 0x140048cff0ec6 0x7b45f684848047 0x1ae4356866b1276))) (q (q (w 0xf2c00a80231462 0x5d400480e90d42 0x40cd801d0036 0x50c00380131716) (w 0x2bdc12c4015801a 0x1ca415486ad12d2 0x1cec3a587490e86 0x6c0ba8009002a)) (q (w 0x4c000819b003a 0x12a00ac00d000e 0x5439f886f05fe 0x40cd801d0036) (w 0x5600380131716 0x50c00a800f0059 0x60c009800d0002 0x11a2007c001001a))))) (q (q (q (q (w 0x1f7a00ac19b15ee 0x6c3f48015006e 0x137c27986ad12d2 0x4c00e87f1093a) (w 0x1d4439880090fc6 0x66c0068175001e 0x400681830002 0x21ac13889088003)) (q (w 0x1dec40a8b1712a6 0x26040408bae801b 0x23044e3400f999e 0x25c4128888714e6) (w 0x112c09140158f06 0x2459a88110022 0x8a4177894e8047 0x23e46078933034e))) (q (q (w 0x5407a8a73039a 0x1eac4268d4110ee 0x143c1881d12e2 0x2fe460740158012) (w 0x9c40078cdd05f2 0x2407a800d0046 0x3c43bd400d803a 0x4c00e8015001a)) (q (w 0x72006c0070036 0x2e6c1388b9906ca 0x1fbc3f587df0fd2 0x343ec87e3016a) (w 0x1c00d80050012 0x19bc1778020801b 0x18d43178c270caa 0x21fc3d88891023e)))) (q (q (q (w 0xb0402e80831042 0xc4200ac0f50012 0x24a400c82c700f2 0xfc1408715184e) (w 0x21bc43588af0f4e 0x7c00a881512a2 0xac402b800901ea 0x4c00e800507aa)) (q (w 0x1e1c24d87b2802b 0x243c3bd87810f06 0x103c53340198ee2 0x1fa43c885350a82) (w 0x1f8c3f7894b0fd6 0x7400c80150fb2 0xf5402b82b10026 0x6c0028009001a))) (q (q (w 0x1d440d400d800e 0x177a00ac8111042 0x80466c800f029e 0xe4c44582f90936) (w 0x18cc463808101ba 0x1212007c0f51822 0xe5428f89330126 0x21c208800f03a6)) (q (w 0x24d450581e50896 0x240408c110c66 0x2e9a007c01d01ea 0x1bcc2ef84850be2) (w 0xfc024849b0d4e 0x33745d7884b10a2 0x140048015001e 0x4c00e80f50ae2))))))) (q (q (q (q (q (q (w 0x3e00d8007001a 0x254458b8933108d 0x7400480f5001e 0x3e00d80070026) (w 0x1e2463c82d70701 0x243c3bd87870936 0x7400780158ee2 0x1e2a007c0070026)) (q (w 0xac0b2401998f2 0x1ae4356863912d2 0x28e410a89b8803f 0xa542fa82230c1a) (w 0x7c5308719066e 0x1fc400c83050606 0x2e6c03a80ed01e6 0x1fbc4a587df0fd2))) (q (q (w 0x1e3c3f287d90fc6 0x4c00e800f0eda 0x3e003801b0012 0xac402e802f0105) (w 0x8607a800507aa 0x1e9c60b8afd14cd 0x3d4010881512a2 0xf5415880570012)) (q (w 0x8e009801d000a 0x5200cc49b0031 0x3c009801d0046 0x1c3200ac007001a) (w 0x299c35c843903fa 0x1f8c3f78791071e 0x1db43c787e50fb2 0xac4009801d002a)))) (q (q (q (w 0x3400783d500ae 0xa2400380050012 0x245454d400d800a 0xf6c195400f89be) (w 0x99c0658352802b 0x8e04c81cd05e6 0x3d4539828102a6 0x64c00e80110e22)) (q (w 0x144088b350026 0x205c3cb800d0002 0x206c0e980071042 0x4600487d90036) (w 0x80c016c2b712f1 0x1402280111712 0x9bc6c44011801a 0x189c0e980631212))) (q (q (w 0x3d40c481931642 0xbe0048001022a 0x32741aa86950055 0xd2c0c9870d03fa) (w 0x1fa45cd87df0ea2 0x1e3c3f287f1004e 0x9e0008009005e 0x80c61b80f908e5)) (q (w 0xf5402b82b1005a 0x44009801d004e 0x1c00680050036 0x207429a8d4e8023) (w 0xa5c0d98216804f 0xc108865d0c96 0xb8c038806f018a 0x233c493824d11e6))))) (q (q (q (q (w 0x1e1c4c9852f0cde 0x1c1c1378007121e 0x1d9c00680010326 0x2e3c3c081d30ee2) (w 0x24008876d000a 0xd2001c0050512 0x1ae41b984f50796 0x1dc13880610d2a)) (q (w 0x5e4000400d884e 0x74c01340118006 0x1f6440d88211022 0x5c1198054804f) (w 0x405d8143000a 0x3438240178012 0x3c00081710eae 0x71c07081f70012))) (q (q (w 0x19640138013003a 0x44372801b0006 0xc0148009000e 0x20446648052801b) (w 0x3e40a881b0e22 0x1c6c39281ad0031 0xc7415380148033 0x2de405740158666)) (q (w 0x2bb427682e9070e 0xd6c33f834f066a 0xe405982ad0586 0x64137801701fa) (w 0x2cc0048001001e 0x6c00981c7003a 0x3400a81430022 0x40b880050006)))) (q (q (q (w 0x6c01e400d8006 0x40be8003001a 0xe00282890006 0x3600181910001) (w 0x1c1c3bb8acf0f01 0x1ab431c896914e6 0x61c000400f8d72 0x3c64140118006)) (q (w 0x303c0118280801f 0x2c5c07a8a730b52 0x1c6c434886f108e 0x3c3bd88650f4a) (w 0x240068b21000a 0x1c00d8013003a 0x3e00180110336 0x1fa4096801f00e9))) (q (q (w 0x1e3c3ef87e30fde 0x34590800f0eda 0x6c009801d0012 0xc008819b000e) (w 0x3e001800102f6 0x3400480a30061 0x12200ac00f00ae 0x1d343ae875101ea)) (q (w 0xc0cd80050012 0x120c6688388802f 0x5c49d898d09be 0x112c35c86ad0d66) (w 0x1d8c476849b071e 0x6c0f3800709aa 0x3c009801d0012 0x5e00680030336)))))) (q (q (q (q (w 0x1c343f589db0fdd 0x1acc4c683890042 0x30dc207801709ea 0x6c0f38007002a) (w 0x3c009801d0012 0x61c00680030336 0x3fa003c0010006 0x3c26a8013800a)) (q (w 0x1e440128c36802b 0xf5401080130562 0x2d400e80b30012 0x3c02b819b000a) (w 0x2c1200bc003000e 0xe6200cc00503b6 0x84c10582490626 0xac430a869b0032))) (q (q (w 0xaa40e983d50d72 0x1e243a687870f02 0x2400b804d0eda 0x74059808d0002) (w 0x15c0cd8005016a 0x5e0018011001e 0x5440fd86230181 0x47c23081b50c56)) (q (w 0xbf413386310676 0x52433184ed05e6 0x4c1408c8d14e6 0x3d403983d5008e) (w 0x2c5c437875b002a 0x1e943f1871b10d2 0x2400b877b10ca 0x2cc0468001022a)))) (q (w 0x1400780b5003a 0x1c008800d0336 0xc000817b0006 0x2c0008003032a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h80 h109 h117 h123 h125 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576148 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4058,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z986 18),(R (R Z1984 u47 47) u55 55),Z3319⟩,⟨⟨Z320,Z4150,Z320,Z320⟩,Z1212,(R (R Z2191 u47 47) u59 59),Z3635⟩,⟨Z545,Z1406,(R Z2513 u53 53),Z3881⟩,⟨(R u80 Z812 80),(R u34 (R Z1729 u2 2) 34),Z2901,Z3975⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4077,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u117 Z1064 117),Z2021,Z3397⟩,⟨Z346,Z1235,Z2233,Z3719⟩,⟨Z619,Z1447,(R (R Z2620 u55 55) u59 59),Z3914⟩,⟨(R u18 (R u1 Z833 1) 18),Z1790,(R u123 Z2952 123),Z3995⟩⟩,⟨⟨⟨Z185,(R Z4101 u126 126),Z185,Z185⟩,(R u82 Z1113 82),Z2055,Z3493⟩,⟨(R u1 Z414 1),(R u18 Z1302 18),Z2267,Z3774⟩,⟨(R u109 Z659 109),Z1510,Z2678,Z3933⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),(R u127 (R u123 Z3049 123) 127),Z4021⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4122,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z3561⟩,⟨Z513,(R (R Z1364 u31 31) u59 59),(R Z2354 u45 45),Z3832⟩,⟨(R (R Z745 u16 16) u31 31),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3958⟩,⟨Z950,(R u34 Z1912 34),(R (R Z3096 u59 59) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),Z3325⟩,⟨⟨Z331,Z4155,Z331,Z331⟩,Z1216,(R u123 Z2199 123),Z3665⟩,⟨Z551,Z1421,(R u34 (R u18 Z2557 18) 34),Z3899⟩,⟨(R u80 Z816 80),(R u98 Z1737 98),(R (R Z2909 u119 119) u128 128),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4081,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1077 18),Z2039,Z3445⟩,⟨Z350,Z1267,Z2241,Z3745⟩,⟨Z632,(R u61 Z1467 61),(R u123 Z2634 123),Z3918⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,(R Z2963 u125 125),Z4006⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4107,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1151 u31 31) u55 55),Z2063,Z3517⟩,⟨(R u1 Z423 1),(R u18 Z1308 18),(R u109 Z2311 109),Z3791⟩,⟨Z665,Z1515,Z2691,Z3938⟩,⟨(R u82 (R Z916 u66 66) 82),Z1850,(R u127 (R u123 Z3056 123) 127),Z4026⟩⟩,⟨⟨⟨Z262,Z4135,Z262,Z262⟩,Z1186,(R u34 Z2132 34),Z3578⟩,⟨Z522,Z1381,(R u109 Z2362 109),Z3858⟩,⟨(R (R Z750 u31 31) u47 47),(R u80 Z1649 80),(R u117 Z2782 117),Z3962⟩,⟨Z962,(R u98 Z1932 98),(R u63 (R u61 Z3137 61) 63),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4067,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1021,Z2013,Z3335⟩,⟨⟨Z335,Z4163,Z335,Z335⟩,Z1224,Z2223,Z3684⟩,⟨Z562,Z1428,(R u98 (R u82 Z2583 82) 98),Z3903⟩,⟨(R u80 Z820 80),Z1746,(R u61 Z2918 61),Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4090,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1087 18),Z2043,Z3462⟩,⟨(R Z374 u16 16),Z1280,Z2254,Z3760⟩,⟨(R u109 Z648 109),Z1490,(R Z2643 u119 119),Z3923⟩,⟨(R u18 Z890 18),(R u34 Z1811 34),Z2977,Z4013⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4112,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1156,(R Z2089 u45 45),Z3536⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3800⟩,⟨(R Z694 u16 16),Z1529,(R u117 Z2732 117),Z3944⟩,⟨Z934,(R u117 Z1881 117),(R u127 (R u123 Z3063 123) 127),Z4031⟩⟩,⟨⟨⟨Z306,(R Z4140 u126 126),Z306,Z306⟩,Z1191,(R u98 Z2145 98),Z3615⟩,⟨Z529,Z1397,(R (R Z2456 u47 47) u64 64),Z3863⟩,⟨(R u80 Z804 80),(R u34 (R u1 Z1666 1) 34),Z2859,Z3966⟩,⟨Z970,(R u98 Z1942 98),(R u61 Z3184 61),(R Z4049 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4072,Z88,Z88⟩,Z1051,Z2017,Z3351⟩,⟨⟨Z342,(R Z4167 u126 126),Z342,Z342⟩,Z1228,Z2228,Z3703⟩,⟨(R Z588 u16 16),Z1438,Z2604,Z3907⟩,⟨(R u80 Z824 80),Z1777,(R u61 Z2931 61),Z3988⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4097,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1095 18),Z2047,Z3467⟩,⟨(R u80 Z388 80),(R u18 Z1290 18),Z2261,Z3764⟩,⟨(R u109 Z654 109),(R (R Z1499 u95 95) u125 125),Z2656,Z3927⟩,⟨(R u82 Z902 82),(R u34 Z1815 34),Z3001,Z4017⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4117,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1176 u95 95),(R u109 Z2102 109),Z3543⟩,⟨(R u65 Z452 65),Z1341,Z2342,Z3828⟩,⟨(R u80 Z711 80),(R Z1552 u126 126),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3950⟩,⟨Z938,(R u117 Z1894 117),Z3091,Z4035⟩⟩,⟨⟨⟨Z314,Z4146,Z314,Z314⟩,Z1200,(R u98 Z2157 98),Z3619⟩,⟨Z541,Z1401,(R u80 Z2474 80),Z3868⟩,⟨(R u80 Z808 80),(R u98 (R u65 Z1692 65) 98),(R (R Z2883 u55 55) u64 64),Z3970⟩,⟨(R u18 Z982 18),Z1958,Z3197,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4059,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),Z1988,Z3321⟩,⟨⟨Z328,(R Z4151 u126 126),Z328,Z328⟩,Z1213,(R (R Z2193 u47 47) u59 59),Z3637⟩,⟨Z546,Z1407,(R u117 Z2525 117),Z3895⟩,⟨(R u80 Z813 80),(R u98 Z1731 98),Z2904,Z3977⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4078 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u117 Z1065 117),Z2025,Z3418⟩,⟨Z347,Z1239,Z2235,Z3721⟩,⟨Z620,(R u61 Z1454 61),Z2623,Z3915⟩,⟨(R u18 (R u1 Z836 1) 18),Z1791,(R u123 Z2953 123),Z3996⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4102 u126 126),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1115 82),Z2056,Z3495⟩,⟨(R u1 Z417 1),(R u18 Z1303 18),Z2269,Z3784⟩,⟨(R u109 Z660 109),Z1512,Z2679,Z3934⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),(R u127 (R u123 Z3050 123) 127),Z4022⟩⟩,⟨⟨⟨Z244,(R Z4123 u126 126),Z244,Z244⟩,Z1182,(R u34 Z2119 34),Z3572⟩,⟨Z516,(R (R Z1366 u31 31) u59 59),(R u109 Z2356 109),Z3848⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2753,Z3959⟩,⟨Z951,(R u34 Z1916 34),(R Z3123 u128 128),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4064 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),Z3327⟩,⟨⟨Z332,Z4156,Z332,Z332⟩,Z1217,(R u123 Z2210 123),Z3670⟩,⟨Z555,Z1423,(R u34 (R u18 Z2560 18) 34),Z3900⟩,⟨(R u80 Z817 80),(R u98 Z1739 98),(R (R Z2910 u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4082,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1081 18),Z2040,Z3452⟩,⟨Z351,Z1268,Z2242,Z3756⟩,⟨(R Z643 u45 45),Z1478,(R u123 Z2635 123),Z3919⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),Z2965,Z4009⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4108,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1153 u31 31) u55 55),Z2064,Z3521⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),(R u109 Z2320 109),Z3792⟩,⟨Z677,Z1516,Z2692,(R Z3939 u126 126)⟩,⟨Z917,Z1852,(R u127 (R u123 Z3057 123) 127),Z4027⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4137,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1187,(R u34 Z2134 34),Z3579⟩,⟨Z524,(R Z1388 u95 95),(R u109 Z2364 109),Z3860⟩,⟨(R u80 Z752 80),(R (R Z1654 u95 95) u128 128),(R u117 Z2783 117),Z3963⟩,⟨Z966,(R u98 Z1936 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,Z2014,Z3337⟩,⟨⟨Z336,(R Z4164 u126 126),Z336,Z336⟩,Z1225,Z2224,Z3686⟩,⟨Z564,Z1432,(R u98 (R u82 Z2586 82) 98),Z3904⟩,⟨(R u80 Z821 80),Z1751,(R u61 Z2919 61),Z3985⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4091,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1088 18),Z2044,Z3463⟩,⟨(R Z377 u16 16),Z1282,Z2256,Z3761⟩,⟨(R u109 Z651 109),(R (R Z1495 u95 95) u125 125),Z2647,Z3924⟩,⟨(R u18 Z894 18),(R u34 Z1812 34),Z2978,Z4014⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4113 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1158,(R u109 Z2091 109),Z3539⟩,⟨(R u65 Z447 65),(R u82 Z1325 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3813⟩,⟨(R Z695 u16 16),Z1532,(R u117 Z2733 117),Z3945⟩,⟨Z935,(R u117 (R u109 Z1886 109) 117),(R u123 Z3068 123),Z4032⟩⟩,⟨⟨⟨Z308,Z4141,Z308,Z308⟩,Z1192,(R u98 Z2148 98),Z3616⟩,⟨Z530,Z1398,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3864⟩,⟨(R u80 Z805 80),(R u34 (R u1 Z1668 1) 34),Z2878,Z3967⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),(R u61 Z3185 61),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4073,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u117 Z1053 117),Z2018,Z3352⟩,⟨Z343,Z1229,Z2229,Z3704⟩,⟨(R Z590 u16 16),Z1439,(R (R Z2615 u55 55) u59 59),Z3909⟩,⟨(R u80 Z825 80),Z1778,Z2932,Z3991⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4098,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1103 82),Z2051,Z3488⟩,⟨Z402,(R u18 Z1293 18),Z2262,Z3765⟩,⟨Z656,Z1500,Z2670,Z3928⟩,⟨(R u82 Z903 82),(R u98 Z1826 98),(R Z3016 u126 126),Z4018⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4118,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1177 u95 95) u119 119),(R u109 Z2103 109),Z3553⟩,⟨Z455,Z1344,Z2343,Z3829⟩,⟨(R u80 Z713 80),Z1606,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3952⟩,⟨Z940,(R u117 (R u109 Z1898 109) 117),(R (R Z3092 u59 59) u64 64),Z4036⟩⟩,⟨⟨⟨Z316,Z4147,Z316,Z316⟩,Z1202,(R u98 Z2160 98),Z3620⟩,⟨Z542,Z1402,(R u80 Z2476 80),Z3872⟩,⟨(R u80 Z809 80),(R u98 (R u65 Z1694 65) 98),(R (R Z2884 u55 55) u64 64),Z3972⟩,⟨(R u18 Z983 18),(R (R Z1979 u47 47) u55 55),(R Z3203 u64 64),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4061,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z3323⟩,⟨⟨Z329,(R Z4152 u126 126),Z329,Z329⟩,Z1214,(R (R Z2195 u47 47) u59 59),Z3639⟩,⟨Z547,Z1412,Z2538,Z3896⟩,⟨(R u80 Z814 80),(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z3978⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4079,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u117 Z1069 117),Z2028,Z3439⟩,⟨Z348,Z1260,Z2236,Z3722⟩,⟨Z621,(R u61 Z1457 61),(R u123 Z2628 123),Z3916⟩,⟨(R u18 (R u1 Z838 1) 18),Z1795,(R u123 Z2954 123),Z3999⟩⟩,⟨⟨⟨Z194,Z4103,Z194,Z194⟩,(R u82 Z1120 82),Z2057,Z3496⟩,⟨(R u1 Z420 1),(R u18 Z1305 18),Z2270,Z3787⟩,⟨(R u109 Z663 109),Z1513,Z2680,Z3936⟩,⟨(R u82 Z912 82),(R u98 Z1837 98),(R u127 (R u123 Z3051 123) 127),Z4023⟩⟩,⟨⟨⟨Z249,Z4133,Z249,Z249⟩,Z1184,(R u34 Z2125 34),Z3575⟩,⟨Z518,(R (R Z1367 u31 31) u59 59),(R u109 Z2357 109),Z3849⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u80 Z1644 80),Z2767,(R Z3960 u126 126)⟩,⟨Z960,(R u34 Z1918 34),(R u63 (R u61 Z3125 61) 63),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4065,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z3328⟩,⟨⟨Z333,(R Z4157 u126 126),Z333,Z333⟩,Z1218,(R u123 Z2212 123),Z3680⟩,⟨Z556,Z1425,(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨(R u80 Z818 80),(R u98 Z1740 98),Z2912,Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4085,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1082 18),Z2041,Z3458⟩,⟨Z352,Z1273,Z2250,Z3758⟩,⟨Z645,Z1479,Z2636,Z3921⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2966,Z4011⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4110,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1154 u31 31) u55 55),Z2067,Z3524⟩,⟨(R u65 Z441 65),(R u82 Z1319 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3794⟩,⟨Z678,Z1527,Z2697,Z3940⟩,⟨Z922,(R (R Z1877 u45 45) u53 53),(R u127 (R u123 Z3061 123) 127),Z4028⟩⟩,⟨⟨⟨Z300,Z4138,Z300,Z300⟩,Z1189,(R u34 Z2135 34),Z3613⟩,⟨Z525,Z1394,(R Z2381 u126 126),Z3861⟩,⟨Z761,Z1659,Z2795,Z3964⟩,⟨Z967,(R u98 Z1937 98),(R u61 Z3182 61),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4070,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1026,Z2015,Z3339⟩,⟨⟨Z340,Z4165,Z340,Z340⟩,Z1226,Z2226,Z3688⟩,⟨Z565,Z1433,(R u98 (R u82 Z2587 82) 98),Z3905⟩,⟨(R u80 Z822 80),Z1763,Z2922,Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4092,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),Z2045,Z3464⟩,⟨(R Z378 u16 16),Z1285,Z2258,Z3762⟩,⟨Z652,(R (R Z1496 u95 95) u125 125),Z2652,Z3925⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),Z2990,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4115,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1161,(R u109 Z2096 109),Z3540⟩,⟨(R u65 Z449 65),(R u82 Z1331 82),Z2329,Z3823⟩,⟨(R u80 Z700 80),Z1534,(R u117 Z2736 117),Z3946⟩,⟨Z936,(R u117 (R u109 Z1892 109) 117),Z3071,(R Z4033 u126 126)⟩⟩,⟨⟨⟨Z309,Z4142,Z309,Z309⟩,Z1197,(R u98 Z2152 98),Z3617⟩,⟨Z531,Z1399,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3865⟩,⟨(R u80 Z806 80),(R u34 (R u1 Z1669 1) 34),(R (R Z2880 u55 55) u64 64),Z3968⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),(R u61 Z3187 61),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4075,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u117 Z1058 117),Z2019,Z3359⟩,⟨Z344,Z1231,Z2230,Z3706⟩,⟨Z615,Z1440,(R (R Z2616 u55 55) u59 59),Z3911⟩,⟨(R u80 Z827 80),Z1781,(R u123 Z2941 123),Z3992⟩⟩,⟨⟨⟨Z172,Z4099,Z172,Z172⟩,(R u82 Z1107 82),Z2053,Z3489⟩,⟨Z406,(R u18 Z1297 18),Z2265,Z3771⟩,⟨(R u109 Z657 109),Z1503,Z2671,Z3929⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R Z3017 u126 126),Z4019⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4120,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1179 u95 95) u119 119),(R u109 Z2109 109),Z3559⟩,⟨(R Z483 u2 2),Z1349,Z2344,Z3830⟩,⟨Z716,(R (R Z1628 u31 31) u64 64),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3955⟩,⟨Z948,(R u34 Z1906 34),(R (R Z3093 u59 59) u64 64),Z4037⟩⟩,⟨⟨⟨Z317,Z4148,Z317,Z317⟩,Z1210,Z2170,Z3632⟩,⟨Z543,Z1403,(R (R Z2482 u111 111) u128 128),Z3874⟩,⟨(R u80 Z810 80),(R u98 (R u65 Z1695 65) 98),Z2897,Z3973⟩,⟨(R u18 Z984 18),(R (R Z1982 u47 47) u55 55),Z3317,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),(R Z2007 u119 119),Z3324⟩,⟨⟨Z330,Z4154,Z330,Z330⟩,Z1215,(R (R Z2196 u47 47) u59 59),Z3641⟩,⟨Z550,Z1413,(R u34 (R u18 Z2551 18) 34),Z3897⟩,⟨(R u80 Z815 80),(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z3979⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4080,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1070,Z2031,Z3441⟩,⟨Z349,Z1262,Z2240,Z3724⟩,⟨Z630,(R u61 Z1466 61),(R u123 Z2629 123),(R Z3917 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1796,Z2958,Z4000⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4105,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1129,Z2059,Z3505⟩,⟨(R u1 Z421 1),(R u18 Z1306 18),(R u109 Z2307 109),Z3789⟩,⟨(R u109 Z664 109),Z1514,Z2690,Z3937⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),(R u127 (R u123 Z3055 123) 127),Z4025⟩⟩,⟨⟨⟨Z261,Z4134,Z261,Z261⟩,Z1185,(R u34 Z2128 34),Z3577⟩,⟨Z519,(R u123 Z1371 123),(R u109 Z2359 109),Z3854⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u80 Z1646 80),(R Z2778 u53 53),Z3961⟩,⟨Z961,(R u34 Z1922 34),(R u63 (R u61 Z3128 61) 63),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4066,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1011 82),Z2011,Z3333⟩,⟨⟨Z334,Z4162,Z334,Z334⟩,Z1223,(R Z2218 u111 111),Z3683⟩,⟨Z557,Z1426,(R u98 (R u82 Z2577 82) 98),Z3902⟩,⟨(R u80 Z819 80),(R u98 (R Z1745 u66 66) 98),(R u61 Z2917 61),Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4086,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1083 18),Z2042,Z3460⟩,⟨Z353,Z1274,Z2253,Z3759⟩,⟨Z647,Z1481,(R u123 Z2640 123),Z3922⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),Z2969,Z4012⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4111,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1155 u31 31) u55 55),Z2068,Z3525⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3799⟩,⟨Z680,Z1528,Z2699,Z3943⟩,⟨Z926,(R u109 Z1880 109),(R u127 (R u123 Z3062 123) 127),Z4030⟩⟩,⟨⟨⟨Z303,Z4139,Z303,Z303⟩,Z1190,(R u34 Z2137 34),Z3614⟩,⟨Z528,Z1395,Z2435,Z3862⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R Z2805 u126 126),Z3965⟩,⟨Z969,(R u98 Z1938 98),(R u61 Z3183 61),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4071,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1048 u53 53),Z2016,Z3341⟩,⟨⟨Z341,(R Z4166 u126 126),Z341,Z341⟩,Z1227,Z2227,Z3697⟩,⟨Z574,Z1437,Z2594,Z3906⟩,⟨(R u80 Z823 80),Z1764,(R u61 Z2930 61),Z3987⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4095,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1093 18),Z2046,Z3465⟩,⟨(R u80 Z387 80),Z1288,Z2259,Z3763⟩,⟨(R u109 Z653 109),(R (R Z1497 u95 95) u125 125),Z2655,Z3926⟩,⟨(R u82 Z901 82),(R u34 Z1814 34),Z2994,(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4116,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1167,(R u109 Z2097 109),Z3542⟩,⟨(R u65 Z450 65),(R u82 Z1332 82),Z2341,Z3826⟩,⟨(R u80 Z701 80),Z1547,(R u117 Z2745 117),Z3949⟩,⟨Z937,(R u109 Z1893 109),Z3087,Z4034⟩⟩,⟨⟨⟨Z310,Z4145,Z310,Z310⟩,Z1199,(R u98 Z2154 98),Z3618⟩,⟨Z539,Z1400,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3866⟩,⟨(R u80 Z807 80),(R u98 (R u65 Z1689 65) 98),(R (R Z2881 u55 55) u64 64),Z3969⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),Z3195,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4076,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1063,Z2020,Z3395⟩,⟨Z345,Z1234,Z2231,Z3716⟩,⟨Z618,Z1444,(R (R Z2619 u55 55) u59 59),Z3912⟩,⟨(R u80 Z829 80),Z1789,(R u123 Z2942 123),Z3994⟩⟩,⟨⟨⟨Z174,Z4100,Z174,Z174⟩,(R u82 Z1109 82),Z2054,Z3491⟩,⟨(R u1 Z411 1),(R u18 Z1299 18),Z2266,Z3773⟩,⟨Z658,Z1504,Z2673,Z3931⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R u127 (R u123 Z3045 123) 127),Z4020⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4121,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1180 u95 95) u119 119),Z2114,Z3560⟩,⟨Z512,(R (R Z1363 u31 31) u59 59),Z2345,Z3831⟩,⟨Z724,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R u117 Z2751 117) u125 125),Z3957⟩,⟨Z949,(R u34 Z1910 34),(R (R Z3094 u59 59) u64 64),Z4038⟩⟩,⟨⟨⟨Z318,Z4149,Z318,Z318⟩,Z1211,Z2174,Z3633⟩,⟨Z544,Z1404,Z2488,Z3875⟩,⟨(R u80 Z811 80),(R u34 Z1723 34),Z2898,Z3974⟩,⟨(R u18 Z985 18),(R (R Z1983 u47 47) u55 55),Z3318,Z4057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
