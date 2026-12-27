import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 15369617486) (lf 155659) (lf 155659)) (lf 1876141) (lf 1712209) (lf 3187075)) (node (lf 2080497675) (lf 166029477363726) (lf 118761685926038) (lf 3195205)) (node (lf 30238650327047) (lf 3825639449) (lf 860261) (lf 3219847)) (node (lf 18144022421519) (lf 127007486189767) (lf 62129454063665) (lf 133051511095326))) (node (node (node (lf 2617434119) (lf 15033213024) (lf 2617434119) (lf 2617434119)) (lf 1035920284480454790) (lf 132506252353743) (lf 3424537)) (node (lf 1187857) (lf 131953275011240) (lf 53332287234073) (lf 3293523)) (node (lf 118209782145159) (lf 4094124059) (lf 127558852821158) (lf 126453501706256)) (node (lf 18144022470673) (lf 7047159881) (lf 134706483716275) (lf 15704342563))) (node (node (node (lf 92919001391241) (lf 1015909) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 133605092925651) (lf 3309861)) (node (lf 1812111379) (lf 7852171315) (lf 123709622395033) (lf 3260771)) (node (lf 7969822190145161576596) (lf 8389107741) (lf 136904835915977) (lf 126454038577176)) (node (lf 53328528744465) (lf 15772262603) (lf 136905641074869) (lf 15369420854))) (node (node (node (lf 13624270987) (lf 16644014200) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 16443416787) (lf 3359031)) (node (lf 7748434236364146507923) (lf 1396146674501730326) (lf 15101173917) (lf 3441009)) (node (lf 10537361547) (lf 680003) (lf 129758144512202) (lf 131951865233436)) (node (lf 417827) (lf 1712333) (lf 136905573990584) (lf 133053390143546)))) (node (node (node (node (lf 1138823) (lf 133054732320846) (lf 1138823) (lf 1138823)) (lf 3691323431) (lf 62128917192783) (lf 3293443)) (node (lf 43432789794823) (lf 401453) (lf 1777753) (lf 3342661)) (node (lf 87421443301523) (lf 101717107974297) (lf 1908965) (lf 3383707)) (node (lf 1288047087694594062) (lf 127007083520135) (lf 1657386792259289136) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 131956428636256) (lf 11208351879) (lf 11208351879)) (lf 3825606697) (lf 123709085556881) (lf 3326235)) (node (lf 82209907429036952849072140) (lf 92487031319405306755432466) (lf 136903762043093) (lf 3473751)) (node (lf 1253401) (lf 12685107371) (lf 1908841) (lf 136349106503696)) (node (lf 2214846489) (lf 13490512009) (lf 134156727894194) (lf 16241279011))) (node (node (node (lf 900812294652502150) (lf 133056342933606) (lf 900812294652502150) (lf 900812294652502150)) (lf 7181017131) (lf 16309215443) (lf 3244331)) (node (lf 5570224147) (lf 4094074901) (lf 9150593986187708924056) (lf 3424615)) (node (lf 1269787) (lf 103916332548268) (lf 132506789159081) (lf 136349643374616)) (node (lf 88521357631633) (lf 15772246155) (lf 66528306077785) (lf 133053121708086))) (node (node (lf 7453250302387237781643) (lf 3288702989) (lf 2007253) (lf 3522871)) (node (lf 954862087250813074) (lf 12416639143) (lf 193520556769360) (lf 3539313)) (node (lf 12550660251) (lf 11953940565911115726914) (lf 129207784521898) (lf 10940039198)) (node (lf 1466531) (lf 1679501) (lf 1024115) (lf 14362001475)))) (node (node (node (node (lf 1335435) (lf 14362124374) (lf 1335435) (lf 1335435)) (lf 6912532487) (lf 62128917192777) (lf 3482023)) (node (lf 113809185431691) (lf 925745) (lf 53332287348809) (lf 3342667)) (node (lf 118208171548823) (lf 136901614297241) (lf 57731273252903) (lf 10939924496)) (node (lf 10805829783) (lf 127008023044231) (lf 132506990543024) (lf 13825064995))) (node (node (node (lf 13356032135) (lf 15435874405) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 132505178546321) (lf 3440927)) (node (lf 97317584773263) (lf 133603213631667) (lf 123709622509721) (lf 3318163)) (node (lf 84628054252200188107210760) (lf 846779546229620890) (lf 66527500754985) (lf 10939990040)) (node (lf 6509830175) (lf 15638143177) (lf 2007157) (lf 1015843))) (node (node (node (lf 2885804043) (lf 133056611369066) (lf 2885804043) (lf 2885804043)) (lf 102815948431499) (lf 1089988771796639890) (lf 3440943)) (node (lf 10134659219) (lf 12416622741) (lf 14161633435) (lf 3178857)) (node (lf 32437673615379) (lf 12483739806) (lf 9150666052578913616040) (lf 100066027552796)) (node (lf 88521223381137) (lf 7315497035) (lf 1693419988130267192) (lf 113262180548666))) (node (node (lf 86321394720907) (lf 15906218155) (lf 1540279456911474758) (lf 3375425)) (node (lf 30238247673875) (lf 3825655861) (lf 123709555343520) (lf 3252619)) (node (lf 1286173) (lf 1745101) (lf 110016824868412175078228012) (lf 113260301500446)) (node (lf 10773348927599370633250) (lf 1504246261309030414) (lf 942139) (lf 15704342595)))) (node (node (node (node (lf 1006706695) (lf 131955757547606) (lf 1006706695) (lf 1006706695)) (lf 127005875314855) (lf 114912858316945) (lf 3293449)) (node (lf 113810124955787) (lf 7583703057) (lf 66526426882073) (lf 3490127)) (node (lf 118208171532435) (lf 1116994424628740264) (lf 1612345298024710182) (lf 113259361976336)) (node (lf 10671546511) (lf 1646665) (lf 64329148424243) (lf 15033172003))) (node (node (node (lf 9740205152083657170950) (lf 16107044965) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637749927) (lf 47834460741651) (lf 3178789)) (node (lf 7674638256168252850316) (lf 8929043885775664726162) (lf 136904298930389) (lf 3490145)) (node (lf 101715094462601) (lf 4094074909) (lf 108807751488355205353373736) (lf 113259898847256)) (node (lf 2214830097) (lf 1663051) (lf 112434676543674628493180980) (lf 113261912113206))) (node (node (node (lf 5033517067) (lf 136355548954736) (lf 5033517067) (lf 5033517067)) (lf 837764100167843978) (lf 7852466261) (lf 3162419)) (node (lf 14161207443) (lf 9002857885867424759956) (lf 1843357) (lf 3342697)) (node (lf 10671595675) (lf 175925887369248) (lf 130307900334283) (lf 123155772080156)) (node (lf 725166411895472272) (lf 14027432139) (lf 136905641238713) (lf 15369453626))) (node (node (lf 1171471) (lf 15906218125) (lf 119311441748167) (lf 3506497)) (node (lf 47832447000599) (lf 3825655833) (lf 1053968771944571042) (lf 3473785)) (node (lf 103914654638221) (lf 56630687948871) (lf 132507057627309) (lf 15369224222)) (node (lf 1417385) (lf 936862535504150670) (lf 8389500989) (lf 1015875))))) (node (node (node (node (node (lf 548875) (lf 126457662455886) (lf 548875) (lf 548875)) (lf 1876149) (lf 53331750412365) (lf 3195139)) (node (lf 43432789794827) (lf 166029477330958) (lf 972895731106496662) (lf 3227973)) (node (lf 47830836371463) (lf 8120639541) (lf 893029) (lf 3375485)) (node (lf 17044242358287) (lf 113812943986823) (lf 1657386792527921232) (lf 136350046027806))) (node (node (node (lf 11208302727) (lf 15369764960) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 123709085573265) (lf 3522841)) (node (lf 44532435656719) (lf 1466419) (lf 66526963769369) (lf 3342675)) (node (lf 6715326495144419672198) (lf 3959840811) (lf 1044962122311188646) (lf 128652524994576)) (node (lf 2214846493) (lf 14027399367) (lf 134706483585203) (lf 15704809578))) (node (node (node (lf 110511187435657) (lf 1876092) (lf 110511187435657) (lf 110511187435657)) (lf 15637749897) (lf 16309199059) (lf 3326245)) (node (lf 5570207763) (lf 4094107701) (lf 136904298930329) (lf 3309923)) (node (lf 7969822186296669536392) (lf 95509714816837451367415836) (lf 136904835915945) (lf 128653061865496)) (node (lf 6509830169) (lf 15772278987) (lf 1103514964915290292) (lf 126456051843126))) (node (node (lf 11476885643) (lf 3020251149) (lf 14295916693) (lf 3424567)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 123159531061404) (lf 3457393)) (node (lf 12550643867) (lf 811075) (lf 129758144512170) (lf 133051376877596)) (node (lf 811043) (lf 15906513101) (lf 1121530463204868280) (lf 136351925076026)))) (node (node (node (node (lf 1204359) (lf 136353267253326) (lf 1204359) (lf 1204359)) (lf 6912548903) (lf 53331750412305) (lf 3326211)) (node (lf 5301723143) (lf 401449) (lf 53332287348821) (lf 3211591)) (node (lf 100615582834835) (lf 136901614297269) (lf 1941733) (lf 83572547584016)) (node (lf 1288047087694561294) (lf 127008023109831) (lf 132507057856689) (lf 12482723875))) (node (node (node (lf 13355835527) (lf 133055940280416) (lf 13355835527) (lf 13355835527)) (lf 3288670217) (lf 132505178579089) (lf 3391773)) (node (lf 82209907429036952849072136) (lf 133602945179827) (lf 119311441764505) (lf 3490135)) (node (lf 48930482233367) (lf 12550824107) (lf 66528037642343) (lf 9664692240)) (node (lf 53328528793625) (lf 14564335817) (lf 134156727763122) (lf 16241680498))) (node (node (node (lf 1138699) (lf 136354877866086) (lf 1138699) (lf 1138699)) (lf 7181131819) (lf 14430134419) (lf 3309867)) (node (lf 3422773267) (lf 7852236853) (lf 1728715) (lf 3457383)) (node (lf 17044376608787) (lf 1532087) (lf 136904835670185) (lf 10201563160)) (node (lf 88521357598865) (lf 1053955576194228362) (lf 66528305946681) (lf 136351656640566))) (node (node (lf 1155085) (lf 4094009357) (lf 1745045) (lf 3211577)) (node (lf 954862087519248530) (lf 12282388631) (lf 193520556769312) (lf 3178869)) (node (lf 12550627475) (lf 1679561) (lf 1941613) (lf 100066161770526)) (node (lf 1859747) (lf 15906480269) (lf 1024107) (lf 15033172035)))) (node (node (node (node (lf 1335443) (lf 15369683030) (lf 1335443) (lf 1335443)) (lf 56628540137479) (lf 62128917192721) (lf 3514795)) (node (lf 87420906365063) (lf 7583703057) (lf 66526963769431) (lf 3359055)) (node (lf 100615582834823) (lf 136901614280857) (lf 1612345848116297798) (lf 100065222246416)) (node (lf 10805829775) (lf 963883583378350214) (lf 132506722107568) (lf 13825761358))) (node (node (node (lf 7305658333200028598407) (lf 15436914790) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 132506252353681) (lf 3473695)) (node (lf 6493974569610265067656) (lf 133602945163411) (lf 136903762043081) (lf 3375457)) (node (lf 84122774184073) (lf 1548349) (lf 66528037642281) (lf 100065759117336)) (node (lf 18143888220177) (lf 14564270217) (lf 68727597867061) (lf 1335420))) (node (node (node (lf 5033287691) (lf 136355146301546) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 1744981) (lf 3457327)) (node (lf 12013707411) (lf 16443187381) (lf 14094516378) (lf 3211625)) (node (lf 32437673615371) (lf 4094107697) (lf 1925227) (lf 102265050841116)) (node (lf 123705863938201) (lf 5167996941) (lf 1693419988130136120) (lf 117660227125306))) (node (node (lf 95117487743115) (lf 12685025453) (lf 1540279456911474710) (lf 3408193)) (node (lf 30238650343447) (lf 31339772813337) (lf 1859683) (lf 3375481)) (node (lf 10478020867438799962132) (lf 125358554317000) (lf 132507057873101) (lf 117658348077086)) (node (lf 1384611) (lf 1504245711217672206) (lf 876603) (lf 16107044931)))) (node (node (node (node (lf 1543577607) (lf 133055269191766) (lf 1543577607) (lf 1543577607)) (lf 127004935774343) (lf 123709085573321) (lf 3457297)) (node (lf 113810124955783) (lf 132503030833297) (lf 66526963769429) (lf 3539279)) (node (lf 118209782145171) (lf 1531963) (lf 128108608643271) (lf 117657408552976)) (node (lf 720663361889681550) (lf 7047028807) (lf 7718199347) (lf 15033720928))) (node (node (node (lf 84122371432583) (lf 16241279077) (lf 84122371432583) (lf 84122371432583)) (lf 12416589993) (lf 63227757748243) (lf 3195173)) (node (lf 7674638256168252850312) (lf 1482805) (lf 123709622493337) (lf 3514795)) (node (lf 119307817394325) (lf 8389107765) (lf 136905372803303) (lf 117657945423896)) (node (lf 53328528777233) (lf 12175328511995280900106) (lf 136905641320661) (lf 117659958689846))) (node (node (node (lf 11476770955) (lf 16107143280) (lf 11476770955) (lf 11476770955)) (lf 1053936882281627786) (lf 5973385237) (lf 3277107)) (node (lf 12013756563) (lf 1499191) (lf 1745053) (lf 3244397)) (node (lf 102814874558611) (lf 175925618933792) (lf 130307900334251) (lf 15369207836)) (node (lf 1008894837821505688) (lf 1679563) (lf 136905641107641) (lf 126456320278586))) (node (node (lf 2080514063) (lf 8707709976289488486540) (lf 118211661586583) (lf 3522881)) (node (lf 30238650327059) (lf 8120639543) (lf 1089997568963535010) (lf 3506553)) (node (lf 12684861589) (lf 98530627489893313900199942) (lf 1067481769849749676) (lf 126454441230366)) (node (lf 1482921) (lf 114363102478478) (lf 68727329366077) (lf 117661569302606))))) (node (node (node (node (node (lf 548883) (lf 128656685744206) (lf 548883) (lf 548883)) (lf 1026919682631073954) (lf 62127843434573) (lf 3227907)) (node (lf 5301723147) (lf 166029074677774) (lf 118761685827734) (lf 3260741)) (node (lf 47832447049751) (lf 8120639513) (lf 958565) (lf 3391869)) (node (lf 10551681742394114621454) (lf 127008023060679) (lf 1657386792527921200) (lf 10604216350))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 3288670247) (lf 132505178595473) (lf 3162395)) (node (lf 44533509529617) (lf 32439284441139) (lf 103972048137830297449857048) (lf 3359063)) (node (lf 7896026202252887867526) (lf 3959840795) (lf 127558852591782) (lf 131951059927056)) (node (lf 53328528793629) (lf 14564270279) (lf 133605898215603) (lf 16107044899))) (node (node (node (lf 110512261177481) (lf 128658296356966) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123400) (lf 14295916691) (lf 3162407)) (node (lf 1812127763) (lf 3825639445) (lf 136903761928345) (lf 3342691)) (node (lf 7969822190145161576584) (lf 103916399665309) (lf 136905372803273) (lf 131951596797976)) (node (lf 6509830161) (lf 13893197963) (lf 1117027413064843444) (lf 128655075131446))) (node (node (lf 13624369291) (lf 7315234859) (lf 1777877) (lf 3473719)) (node (lf 99516339658901) (lf 12416639155) (lf 1843297) (lf 3482023)) (node (lf 10671579283) (lf 696393) (lf 129758144315562) (lf 10469998620)) (node (lf 1368227) (lf 14027432077) (lf 136904768684216) (lf 12483264570)))) (node (node (node (node (lf 1335431) (lf 13825441870) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 62127843434513) (lf 3350935)) (node (lf 5301854223) (lf 7583703081) (lf 66526426882133) (lf 3162443)) (node (lf 118207768879251) (lf 101717107875993) (lf 2007269) (lf 85771570872336)) (node (lf 1288046537603203086) (lf 118211393151111) (lf 132506990739664) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 136354475212896) (lf 11208417415) (lf 11208417415)) (lf 7046832169) (lf 132506252353737) (lf 3359007)) (node (lf 79724190736521) (lf 102816485367955) (lf 123709622509769) (lf 3539287)) (node (lf 84626873552489231146975240) (lf 12550824091) (lf 62129454243913) (lf 85772107743256)) (node (lf 2214846481) (lf 15638077641) (lf 1099011914909499570) (lf 16643981347))) (node (node (node (lf 1812045835) (lf 15436054630) (lf 1812045835) (lf 1812045835)) (lf 7181000715) (lf 133605092909203) (lf 3326251)) (node (lf 5570256915) (lf 12416622771) (lf 1728667) (lf 3506535)) (node (lf 17044376608779) (lf 1532063) (lf 8855486620552901755048) (lf 86871887822876)) (node (lf 123705863954585) (lf 1679437) (lf 66527500640313) (lf 12214829110))) (node (node (lf 15944059559947) (lf 11879686315) (lf 1761367) (lf 3277117)) (node (lf 1237015) (lf 828762948696850582) (lf 193520556703776) (lf 3277173)) (node (lf 12550627467) (lf 1745097) (lf 68727060930637) (lf 102265185058846)) (node (lf 368681) (lf 1504246261309063238) (lf 1024059) (lf 827459)))) (node (node (node (node (lf 89070240874630) (lf 126458199326806) (lf 89070240874630) (lf 89070240874630)) (lf 88859811120682653817520134) (lf 123709085573325) (lf 3547567)) (node (lf 113809185431687) (lf 3288670225) (lf 53332287348761) (lf 3440975)) (node (lf 118207768879239) (lf 136901614182553) (lf 1612345848116297766) (lf 102264245534736)) (node (lf 10671579287) (lf 1035941177416278150) (lf 1990771) (lf 14362001443))) (node (node (node (lf 1122313) (lf 15704342629) (lf 1122313) (lf 1122313)) (lf 12416524455) (lf 1728595) (lf 3490079)) (node (lf 7674566190327676371080) (lf 133603213598867) (lf 119311441666201) (lf 3440993)) (node (lf 101715094462613) (lf 4094124061) (lf 108807456308923179341512744) (lf 102264782405656)) (node (lf 2214830105) (lf 15638012041) (lf 66528305913909) (lf 102266795671606))) (node (node (node (lf 2885902347) (lf 15704490090) (lf 2885902347) (lf 2885902347)) (lf 129204227498123) (lf 5973385299) (lf 3506479)) (node (lf 10403111059) (lf 12685058197) (lf 1843413) (lf 3228009)) (node (lf 10404224881745549475850) (lf 175925887434800) (lf 7315742763) (lf 113260167282716)) (node (lf 123705863938193) (lf 7315529805) (lf 1693419987324829752) (lf 123157785346106))) (node (node (lf 95118293082253) (lf 15906250925) (lf 1540279456911376406) (lf 3440961)) (node (lf 47830836387863) (lf 66524279136309) (lf 106994141370980030466244642) (lf 3424633)) (node (lf 10478020867438799962124) (lf 1630279) (lf 132507057873069) (lf 123155906297886)) (node (lf 1417379) (lf 114912858300615) (lf 8389566573) (lf 16241279043)))) (node (node (node (node (lf 1543626759) (lf 136353804124246) (lf 1543626759) (lf 1543626759)) (lf 127005875298439) (lf 132505178595529) (lf 3490065)) (node (lf 711647915559436422) (lf 132503030800529) (lf 53332287332377) (lf 3162451)) (node (lf 118208171532423) (lf 4094124083) (lf 127008828350631) (lf 123154966773776)) (node (lf 1318945) (lf 5973352521) (lf 63228563054643) (lf 15435874339))) (node (node (node (lf 110510650499207) (lf 16242221170) (lf 110510650499207) (lf 110510650499207)) (lf 11879653513) (lf 12470512450370236071954) (lf 3227941)) (node (lf 7674638256168252833928) (lf 3825639475) (lf 136903762026649) (lf 3539297)) (node (lf 6789122479188201341064) (lf 4094009373) (lf 132506789404873) (lf 123155503644696)) (node (lf 6509830173) (lf 13893214411) (lf 136905641320629) (lf 123157516910646))) (node (node (node (lf 10403045515) (lf 136355683172466) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 14564368595) (lf 3309875)) (node (lf 14161240211) (lf 1396146674501828646) (lf 1679517) (lf 3285391)) (node (lf 10537361555) (lf 581699) (lf 130307900137643) (lf 126454307012636)) (node (lf 319523) (lf 15906480331) (lf 136905574121688) (lf 128655343566906))) (node (node (lf 43432789811215) (lf 3288653839) (lf 118761685926086) (lf 3547567)) (node (lf 47830836371475) (lf 66524279136297) (lf 1089999767986790562) (lf 3539321)) (node (lf 6936696433977169445004) (lf 98531217821732469624815622) (lf 1080994217999302828) (lf 128653464518686)) (node (lf 1876137) (lf 114363102445710) (lf 1711436585663037500) (lf 123159127523406))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131955220676686) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 53331750412361) (lf 3285391)) (node (lf 2080497671) (lf 1450033) (lf 118211594469526) (lf 3293509)) (node (lf 47832446984199) (lf 94300641405253634983526424) (lf 1876195) (lf 3416479)) (node (lf 1288047087694594070) (lf 118210990497927) (lf 1657386792527724592) (lf 12214255651))) (node (node (node (lf 10134610055) (lf 128657893703776) (lf 10134610055) (lf 10134610055)) (lf 3825541159) (lf 132506252353741) (lf 3244315)) (node (lf 82208726765350394861289480) (lf 63225610018867) (lf 123709622509781) (lf 3424599)) (node (lf 7896026205551422750854) (lf 3959775259) (lf 127008761233574) (lf 133050571571216)) (node (lf 18144022437905) (lf 15638012103) (lf 134156727894226) (lf 16107462768))) (node (node (node (lf 900812294115631238) (lf 131956831289446) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 133604958691475) (lf 3162411)) (node (lf 3422740499) (lf 7852204085) (lf 9150593986187843240136) (lf 3359079)) (node (lf 7969822190145161560200) (lf 103916399599773) (lf 136905372803241) (lf 133051108442136)) (node (lf 88521357631641) (lf 129206509461643) (lf 2039929) (lf 131953610063926))) (node (node (lf 13624500363) (lf 4094042157) (lf 16443449557) (lf 3506487)) (node (lf 117108525703317) (lf 101717107957911) (lf 53332287299617) (lf 3506545)) (node (lf 10671579275) (lf 696397) (lf 1062978719843958954) (lf 10603487262)) (node (lf 1400995) (lf 1941709) (lf 1121530463204868280) (lf 13825065027)))) (node (node (node (node (lf 1204363) (lf 123159664394326) (lf 1204363) (lf 1204363)) (lf 6912663591) (lf 62128917192781) (lf 3449251)) (node (lf 87420906365067) (lf 401425) (lf 48934106603545) (lf 3244363)) (node (lf 87421443301511) (lf 136901614297257) (lf 1892455) (lf 86871082516496)) (node (lf 88521357615255) (lf 127007486173319) (lf 132506990739632) (lf 548899))) (node (node (node (lf 13355901063) (lf 15033401440) (lf 13355901063) (lf 13355901063)) (lf 3825541129) (lf 123709085524113) (lf 3408159)) (node (lf 97316511015049) (lf 133603213615283) (lf 136904298930391) (lf 3293529)) (node (lf 84628054252200188107210772) (lf 12550758555) (lf 66527500755017) (lf 86871619387416)) (node (lf 53328528793617) (lf 14027399305) (lf 133605831098546) (lf 16644333688))) (node (node (node (lf 1812062219) (lf 131957099724906) (lf 1812062219) (lf 1812062219)) (lf 90068884532266470469812234) (lf 16309182611) (lf 3359023)) (node (lf 5570453523) (lf 16443154611) (lf 1663131) (lf 3539303)) (node (lf 32437673631771) (lf 1499295) (lf 9150634525732254580904) (lf 10940022812)) (node (lf 123705863954577) (lf 5436448843) (lf 1693419988130267224) (lf 12482797626))) (node (node (lf 42333143965709) (lf 12684992683) (lf 48934106587159) (lf 3350935)) (node (lf 17044108140563) (lf 1515577) (lf 1585320401054597152) (lf 3342709)) (node (lf 6862900449933387776138) (lf 1876169) (lf 68727060930605) (lf 10603749406)) (node (lf 434221) (lf 1504246261309063182) (lf 942187) (lf 15435874371)))) (node (node (node (node (lf 1105927) (lf 128657222615126) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 132505178595533) (lf 3211529)) (node (lf 113810124972175) (lf 7583703081) (lf 66526426882121) (lf 3457359)) (node (lf 118209782161559) (lf 833265998702641304) (lf 1612345848116068390) (lf 9664225296)) (node (lf 10671579279) (lf 1035945575462789254) (lf 7852679219) (lf 14362632278))) (node (node (node (lf 9740205152083120300038) (lf 15705350250) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11342766217) (lf 63227757764691) (lf 3522847)) (node (lf 7674638247921714299016) (lf 6863008549520194945170) (lf 136903762043033) (lf 3473761)) (node (lf 101715631349911) (lf 8389107771) (lf 108807751456828358694338600) (lf 10201096216)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 112434528969722038816768052) (lf 12214362166))) (node (node (node (lf 5033385995) (lf 133057014022256) (lf 5033385995) (lf 5033385995)) (lf 129205167022219) (lf 7852433491) (lf 3522863)) (node (lf 12013723795) (lf 16443220149) (lf 1843405) (lf 3309929)) (node (lf 87421711769739) (lf 175925887434784) (lf 7181459499) (lf 117658213859356)) (node (lf 123705863905425) (lf 5436448781) (lf 136905641238745) (lf 12483076154))) (node (node (lf 112710479126669) (lf 15906349229) (lf 1540278906820018198) (lf 3473729)) (node (lf 30238247673863) (lf 3825655849) (lf 133606435250403) (lf 3449251)) (node (lf 86322065875085) (lf 47834058006599) (lf 130307900154029) (lf 10604027934)) (node (lf 1482915) (lf 114363102478534) (lf 8389566525) (lf 16643981379)))) (node (node (node (node (lf 2617368583) (lf 14362312790) (lf 2617368583) (lf 2617368583)) (lf 819747502366670982) (lf 114912858284177) (lf 3522833)) (node (lf 927828394254614662) (lf 97318323159184) (lf 66526963769417) (lf 3277139)) (node (lf 118209782210711) (lf 4094124075) (lf 127558852821190) (lf 15369109520)) (node (lf 18144022470681) (lf 7047094345) (lf 134706483716307) (lf 15436374118))) (node (node (node (lf 92919001325703) (lf 16643981413) (lf 92919001325703) (lf 92919001325703)) (lf 15637815465) (lf 14430150867) (lf 3260709)) (node (lf 1204243) (lf 4094074931) (lf 136904298930377) (lf 3162467)) (node (lf 7969714099905612644488) (lf 8389107757) (lf 132506789404841) (lf 15369175064)) (node (lf 2214797329) (lf 129206509478091) (lf 134706483601589) (lf 12214640694))) (node (node (node (lf 11476787339) (lf 16241361010) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 1745107) (lf 3326259)) (node (lf 14161436819) (lf 1396146674501828630) (lf 15101239453) (lf 3375473)) (node (lf 102814874558603) (lf 614467) (lf 129207851638955) (lf 128653330300956)) (node (lf 352291) (lf 13758980237) (lf 136905574121656) (lf 131953878499386))) (node (node (lf 5301739535) (lf 166029477363750) (lf 972895731106496662) (lf 3178821)) (node (lf 47832446984211) (lf 66524279136281) (lf 827491) (lf 3187075)) (node (lf 1302559) (lf 118211393167559) (lf 1974385) (lf 131951999451166)) (node (lf 1482925) (lf 113813011087502) (lf 3162371) (lf 13825253454))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c72431c44908f9 0x140c2b848658526 0x21a620483ec90cf 0x21ae1ae83630a25) (w 0x21b60ee81e30a29 0xfea437c3ab06e5 0x1622438c3ff0746 0x1ec14048738522)) (q (w 0x21de38486c690eb 0x1c2431648798ce2 0x61c43dc6710c5b 0x21fe37b865090fb) (w 0x2206412852b1059 0x272441c7090ce1 0x10641fd488580be 0x174430886f8910f))) (q (q (w 0x185433d46f98d96 0x18c2444c35b0cf7 0x19e2445c6c90dee 0x223631a835b0c26) (w 0x19d4447c6f70de9 0x1b82449c5d11123 0x147a44ac6f50dee 0x12d41b9489789ee)) (q (w 0x2266384864e896b 0x226e0c5862d0de5 0x227637a86f70d69 0x173a44fc1b109dd) (w 0x18b435948a18a56 0x1bca452c18b1147 0x1bd42e948a78e12 0x1c2435946f58c1e)))) (q (q (q (w 0x22ae43b86f29153 0x22b63bf84130e1d 0x7c434386b10c81 0x1b2a458c369115f) (w 0x220c32748b38c22 0x220e45386608c9f 0xff2453c2390aa1 0xf6443748b5804e)) (q (w 0x1b7a45cc3fd116f 0x107c1b948bb8e12 0x185431b48bd8832 0x18f437886da8c6f) (w 0x18722b8c1f10ae2 0x83c13f461d8d76 0x230644c86de917f 0x18ca461c29106b5))) (q (q (w 0x1212462c6530dca 0x22e41ff48c7822a 0x6c40d6871c9173 0x13bc2e685889193) (w 0x19c435986df06b6 0x7a415a80149197 0x196637f8658919b 0x1712467c2fb05b9)) (q (w 0x14cc2c248d185a6 0xeac242428d851a 0x22ec36345338746 0x234e44a85848d8f) (w 0xe8c1ca841706e5 0x235e462818891ab 0x23660d580f30315 0x22da46dc2cd056d))))) (q (q (q (q (w 0x12dc2f248dd88ba 0xd6443d818a91bf 0x238e26084f091c3 0x52472c42109e1) (w 0xc3409e48e78f2e 0x23ae35d86b891d3 0x23be27688ed8cf2 0x13c2478c6e50d2d)) (q (w 0x1aec34c48f3885a 0x198a47ac6550d33 0x228c276460f8c1e 0x5740b0801491ef) (w 0xd6247cc1630f1a 0x1ecc00a48fb91de 0x1e6e3cd801491fb 0xdca3c6c78d0029))) (q (q (w 0xe2c1fb48ff8836 0x23fe26b88fe9203 0x194a25ac4ab0969 0x19dc14186538c22) (w 0x241638486609207 0x174a483c88305c1 0x241433849099122 0x199a486c2e11217)) (q (w 0x18d4170890f8c26 0x1a9e37b86a69223 0x245623a89138c62 0x1bcc352c7090d49) (w 0x24663078630922f 0x246e2c486150dd1 0x247631a890f05c5 0x195a3c4c7890029)))) (q (q (q (w 0x1a9c34a46158c2a 0x1eec17d881c923f 0x1eec24987ca9243 0x1a9435949238f7a) (w 0x1c163838704924b 0x20b2493c6130c69 0x18ea494c7bd05f6 0x19ae0f8866b0e02)) (q (w 0x18d414186130ca9 0xaa4303865a8c27 0x1e5c10246078c7e 0x19fc1b446359026) (w 0x210c3d982048cff 0x7c430686428f2f 0xda416288ae8c1b 0x141c28685a8858b))) (q (q (w 0x1ece44c86b28c87 0x1202457c8ed06b1 0x13dc2b1492b8896 0x24be4818358925b) (w 0x1acc498c7090d25 0x24d627683f11267 0x216a0c2c9190309 0x18ca49bc84d0a76)) (q (w 0x14ec40a493991e2 0x22cc354493b9032 0x198e43f8662927b 0xb54235817b01d5) (w 0xfdc030809c82f7 0x24540c542d587fa 0x24fe37b869490ff 0x17b43c082b10ed9)))))) (q (q (q (q (q (w 0x1d924a0c7850bd2 0x21524a1c337066a 0x145a4a2c75f0682 0x22340c549478a56) (w 0xc1e3358306911b 0x169a335c7930029 0x62a3c9c5070a1a 0x164a4a4c283118a)) (q (w 0x794110494b91aa 0x8cc11c85928443 0x163c1d6854e929b 0x53c3ae494f8b22) (w 0x164a4a8c7db0ef6 0x1b8a4a9c3ab0762 0x255e2c489558c22 0x256613782770ac9))) (q (q (w 0x256e28583e30af9 0xd6a4aec38f07f9 0x10d4269495f851e 0x16124b1c3b912c3) (w 0x7fc18c49659182 0xf6c1e5431983f2 0x8ec14f496789a6 0x25ae25a847e92d3)) (q (w 0xffa4b6c43f06e5 0x10041fe496f871a 0x25ce285857a92e3 0x17fa4bac6630509) (w 0x7c400386390dfe 0x936124824d12ef 0x174a4bcc5290ba1 0x193c1ac497b8946)))) (q (q (q (w 0x17fc003497d8502 0xe8c1cb45ff8c02 0x25fe0b2879a8c03 0x220e17088830ba9) (w 0x18061ff860107f5 0x1d224c0c45f09c5 0x11fa4c1c2f905f6 0x10741b9498586ea)) (q (w 0x262617f85d2930f 0x14624bdc2ff12f5 0x141c27d498b841e 0x184433244fb83d6) (w 0x18c0328568931b 0x26461e183fe931f 0x264e02f80610ad1 0x26561ad890b119d))) (q (q (w 0x1a4a4cbc2fb06b5 0x19da45dc5891176 0xa02308c6e30c22 0x112c26946e380f2) (w 0x242c16f499982d6 0xb7a4cec3571337 0x61617f80f3030a 0x1632365c98d0d95)) (q (w 0x2304140498d8a7a 0x267e14385929183 0x174a34ec6ff0d39 0x14a428949a18b62) (w 0x1a3637f868c9347 0x134a4d2c4d511fd 0xa3c39249a78786 0xe041fe49a98522))))) (q (q (q (q (w 0x12041d283949357 0xdfc24249ad890e 0x134a4d8c4ad135f 0x1bdc36449b38892) (w 0x25964b28282936b 0xdca4dbc38b07fd 0x241c2e849b989ae 0x26ee2328372920f)) (q (w 0x14ce1f085330902 0x12124dec37f07ed 0x8fc2a748dd91ba 0xdca4dfc58d0b22) (w 0x121a253c4a7095a 0x12fc1b949c1871a 0x27161d283729387 0x17742f282d30b85))) (q (q (w 0x272626a89b8938f 0xb824e5c19309e1 0x1532365c5170d96 0x27362ee85e10482) (w 0xfda460c8c10b0d 0x246c32b49cf8842 0x1cc639880148caf 0x171248dc60f05bd)) (q (w 0x117c24049d185ae 0x7ce0f9801493a7 0x271a4eac42d06e5 0xdca4ebc5dd0a1a) (w 0x13cc2d449d9875a 0x2776107874093b7 0xdca27cc50709f1 0x13aa022c1fd008a)))) (q (q (q (w 0x104c27748af915e 0x1b9e35d86e693bf 0x231a4f0c4490901 0x11a42d348c7896a) (w 0xf0c1fb49e38886 0x279e24a84ea93cb 0x27a62ee82410bc1 0x27ae24383a50901)) (q (w 0x27b616f890b06b5 0x7c24f7c07b0e25 0xb042cb86078c0e 0x27ce45184ea93e3) (w 0x61a4fac3db09a5 0x147427d49f781ea 0xeb41d185248a3b 0xb7c48c818a93f3))) (q (q (w 0x27f61a0835693f7 0x15ea484c90906ad 0xea4024457b87ce 0x14ec2c949ff804a) (w 0x11d449284ee9403 0x130425d83729407 0xa1c29485928977 0x2816182835b0baa)) (q (w 0x27524e1c4b91385 0x9d42bd4427884e 0x13ba4eac5930b1a 0x28260c48a079146) (w 0x121a505c14f030d 0x1741fd4a0d8716 0x1b9c35c4a0f80ca 0x14b420885828d73))))))) (q (q (q (q (q (q (w 0x14b61e485688823 0x11d416f890f0d55 0x243e48c82de8dcf 0x244c0c54a11830e) (w 0x24540c34a1388e6 0x148250ac105122b 0x101c2774a178a7e 0x1a2634483689433)) (q (w 0x8142be821b142d 0x198645486608437 0x2332355c6bb0d55 0x19ec4fe46bb84ae) (w 0x19f433448a98d7a 0x11f401784808cd3 0xfec01583f6942f 0xe3401383fe9437))) (q (q (w 0x22a42754a1d9382 0x285c1ca847c943f 0xfdc50d83969443 0x289624484ea9447) (w 0x61a513c3e706e5 0x110c1b94a29820a 0x28b629585129457 0x28be35a86a708e5)) (q (w 0x150c29082350bc9 0x28ce17285a89463 0x28d62a182190a41 0x28de2de82ab0b51) (w 0xe4a341c68306d1 0x147c51cc5210062 0x147c45385269477 0x28f629d85dc914f)))) (q (q (q (w 0x23fc51fc3bf1445 0x13cc2894a4186e6 0x11d449284e89487 0x1a1e3438368948b) (w 0x169c2d782cf0b89 0x29262578a20948f 0x292e1f7893309d9 0x1a5c37286330311)) (q (w 0x293603e83f10d2f 0x1a4e384869310d1 0x134a384c4bd0bc1 0x41416f4a4f82da) (w 0x1b2649f86c894a3 0x11f249fc3c106e5 0x14ec2c64a538716 0x295e17c835a94ab))) (q (q (w 0x87a27cc1eb09f1 0x14342e1421f83ca 0x13f60f584fc8b87 0x96215cc1e90571) (w 0x79c12d425983ce 0xade0f482b684b7 0x1712468c50d11a1 0x14242a645c58a1a)) (q (w 0x154628485508a9b 0x153a2bec50b0af9 0x7a446d454f8a12 0x274623489d091b7) (w 0x16e229ac5010a69 0xd741be45b98a0a 0xeee1af83ba86fb 0x14da127c1df049d))))) (q (q (q (q (w 0x140429c45378a02 0x16de28285b68a73 0x10f2154c1e10551 0x77410a443d86c2) (w 0xdee1ae837a842b 0x27c227ac1e309e9 0x77c12645058a0a 0x86e006821a849b)) (q (w 0x1a304c609000d 0x180c003460b8c16 0x1e30280068c07 0x7c2302c63903e1) (w 0x18f40f846398c76 0x18f631f81f08c77 0xda20f8c64103e1 0x1a141b4463f8d02))) (q (q (w 0x18ae383862a86d3 0x186a310c6f70c41 0x19f430f461b8dca 0x188e33e86228c3f) (w 0x1892320c6ff0d7d 0x1bfc32246258dfe 0x191e37f86468c8b 0x18e2301c7010c05)) (q (w 0x1c0431f46398e02 0x19f637886d48c7f 0x18ea003c6f1000d 0x1bc4341463b8de2) (w 0x1a0e36e86c08d03 0xda231ec6dd0c79 0x1ac430c43698dba 0x1a1635886a08c33)))) (q (q (q (w 0x1822350c6b10d5d 0x1ac434346098d62 0x18a633786288d0f 0x197a326c66f0c99) (w 0x19bc305465f8cde 0x7960f280148c17 0x520fbc1f70029 0x79c00a41eb83d6)) (q (w 0x7a60f4801483cf 0x520fac1f50029 0x1e7c00a466f8ed2 0x1ac63d580148d5f) (w 0x5235fc7a70029 0x1ebc00a46c18e9e 0x1b763d180148dab 0x81200ac7110029))) (q (q (w 0x44102400d801a 0x4e00982048023 0x81627f836309e9 0x274227ac50709f9) (w 0x78428244fd8a1a 0x86e285821a8a0b 0x1582372c93d0a25 0x87415b46f18782)) (q (w 0x7e42a78592843b 0x236a2a7c97304ea 0x340f442e785ce 0xcd41ab46f78022) (w 0x1c061f385908dff 0x14be29785311161 0x1c1e1ac86110b0d 0x288a388c6090cb9)))))) (q (q (q (q (q (w 0x11842d7474f877a 0x1a5c1f947698b52 0x164c13a89728f3f 0xcfc30647a38b1a) (w 0x1eae2dd8a3c8f4f 0x96a3d7c9550b0d 0x22442ea493d80be 0x1a5c1f7489186b6)) (q (w 0x274603e840d0d2f 0x1eaa4edc2a313b5 0x9c42be44b98972 0x158452cc56913e3) (w 0x2976076848494b7 0x1b5a52fc02903c9 0x1b4c29a46d78d0e 0x165c2e84a618c72))) (q (q (w 0x298e307888f05be 0x18b444786711409 0x15b44584a658c62 0xf0c52d456f8ade) (w 0x296e01584869163 0x1202492c92508e1 0x14f428f4a678222 0xe1428f4a69870a)) (q (w 0x29a627b8a6894d7 0x29b61d383a30b19 0x29be2c883ad0b1d 0x291a538c6850d85) (w 0x13dc2b04a7389ee 0x175416385b894eb 0x7430542c78b9e 0x29de1f883ed00a6)))) (q (q (q (w 0x11c423a80c90879 0x10f453b86a294f3 0x32623884750192 0x225a1e5c3dd0795) (w 0x15cc3784a7b86ea 0xfb402983ba94fb 0xf7c05a4a7f87e2 0x2a0630686d887bf)) (q (w 0xd5c541c8ed09d5 0x2a1e0b089b2950b 0x1a42544c11713c1 0xfba53bca7f14ee) (w 0x17dc1ab4a8b8772 0x149c1d38520951b 0x2a46082899c951f 0x96a517ca2f09d5))) (q (q (w 0x121a549c27100ce 0x121254ac37501da 0x23dc0c34a978722 0x2a6e07180e09533) (w 0x15f254ec37908e1 0x2a7e2b4856104a6 0x2a86202856d0b05 0x2a8e1b5853d0f45)) (q (w 0x2a9626e84db06e5 0x15842b483e713e1 0x2a9e08e8a9693e3 0x2aa653f868d0cfd) (w 0x148428f8031043d 0x28c42f282e91557 0x15cc2b042e98a42 0x2abe2a28372955b))))) (q (q (q (q (w 0x2ac625984a906e5 0x2a5a535c54114d5 0xe9451d4ab38242 0x12f41b94ab58a3e) (w 0x11a44e34ab7898a 0x2aee29d8a3d1573 0x21be23283e110dd 0x2af61b68545138d)) (q (w 0x1a4219bc33706b1 0x135c4e14abf8c16 0x2b0e18785e49583 0xc54562c0410289) (w 0x2b26136829e958f 0x2b2e2a681fb0b85 0x2aaa566c4010b25 0x113c2d74acf9462))) (q (q (w 0x2a8e1d58aa295a3 0x61a569c8ed09dd 0xf841b94ad581e6 0x16f415785aa95af) (w 0x10e455f83ba95b3 0x11c4029801d06ce 0x1a9443483f10192 0x13a452286b31262)) (q (w 0x1d405940538812 0x29ae27b8a6a957f 0x1812174c4f705d1 0x2b761028adb8c82) (w 0x288a56fc38b0a3d 0x962570c3f7074a 0x22d42424ae384e2 0x11841b948b5871a)))) (q (q (q (w 0x2ae655c85dc95cb 0xfea573c6b90b0d 0xf1c2b48ae980be 0x2bb61c083f695d7) (w 0x13aa556c3bf1559 0x166416f489d913a 0x2bbe082818a8b33 0x169a578c44706e5)) (q (w 0xf6c4dd4af38892 0x2bde1e383fa95eb 0x2be6226811b0901 0x134a57dc5bb0b4d) (w 0x221a57ec44f02d6 0xf742c64887877e 0x105c29d890115ff 0x2c0e1df83f69603))) (q (q (w 0x1e8a4c3c417130d 0x2c161b9841d0a8a 0xba2583c41d1379 0xdac51f4b098a76) (w 0x2c2e22185a6947f 0x2c3630280cb0bfd 0x131a587c23b0b25 0x153a588c36b06e2)) (q (w 0xf0c51143dd87ba 0x288e57f87a28a9f 0x13ba1eec3dd137d 0x124c27749bf8d72) (w 0x121406c8a5295ff 0xec44534b138716 0xc542f248a78a3e 0xf8c1b94b158a86)))))))) (q (q (q (q (q (q (q (w 0x277c35c8588962f 0xe0c1fe49df8826 0xdfc226847c9633 0x2c761c084fa9637) (w 0x2c7e224837f08f9 0xb82590c0f313f5 0xf9c2c64b238cd2 0x2c9e23385c2964b)) (q (w 0x792594c4f70b51 0x1212595c02d01b2 0x191c1274b2d871a 0xee42694b2f8c0a) (w 0xf5c22d82c49663 0x5d40b9822904d2 0xb161a088ae84d3 0x13b2599c3050f95))) (q (q (w 0x13dc2b44b358d7a 0x121422e88b8966f 0xd6259cc9c1071a 0xf141fd4b3b8682) (w 0x2cfe1e183fa967b 0x1f125a0c5ed0f69 0x10941fd4b438bd6 0x128c1828a84968b)) (q (w 0x2d263278280968f 0x2d2e0a881530c15 0x2d36181833b06ad 0x2d3e144828b0c09) (w 0x2d4627084df06e5 0x2d4e144828b03e1 0x1f0400980110f11 0x11742d34b55801a)))) (q (q (q (w 0x6943a84b5788ce 0x2d6e27d856896b3 0x26e25aec4f716ad 0x3d443f49b988ca) (w 0x24ce49983ee90ff 0x27fa5aac7c116a9 0x27fe05a80b9047a 0x2246148852b1121)) (q (w 0x22ae2ea88ab0a2d 0x2d7e04a80910f11 0x296653a84f714b1 0x2ad45b0c3b106e5) (w 0x2b425b1c4f716ba 0x16a25b2c789119a 0x1e225b3c2af0b7a 0xdca5b4c0d5141e))) (q (q (w 0xf442c14b6b8702 0x1b3434c840507da 0x1cf21e8c8770dbe 0x2db617c8929096e) (w 0xfe25b7c1bb0e99 0xff25b8c38d012a 0x27325b9c38d012a 0xfda4e3c9c71596)) (q (w 0x2cac2424acb883a 0x81c4414b7588fa 0x2dde28f85270a52 0xd6a32bc6570505) (w 0x35c0f4490d921a 0x134c22f8ad696f3 0x169c16782b695af 0x23741fe4b7b8b5e))))) (q (q (q (q (w 0x2df622589ac91bb 0x16ba5bfc4490b5d 0xb3e22485a7059e 0x16ba5c0c26112ed) (w 0x2e0e22482cf056e 0x24325c2c9f51375 0x8e410f490d85f2 0xd625c3c51f0a4e)) (q (w 0x1ef25c4c3350372 0x11742424b6d96da 0x1c725c5c38d1382 0xa3c4148b8d884a) (w 0x59c4bf4b8f8522 0x15a4571856092ff 0x12044f58b8495c7 0x2e4e1c585269723))) (q (q (w 0xffc1fd83a315ad 0x2e5e1c28372972b 0x15a25ccc38b170d 0xa4c38a4b9b8786) (w 0x2e7e3238604973b 0x141c2848adf1065 0x295e1488a569743 0xe2c4db88dd1419)) (q (w 0x193e327827e91bb 0x2e8e338890505b9 0x2e961e083e70acd 0x149a5d3c2770af9) (w 0x2e125d4c0290056 0x2eae2438481070a 0x11425d6c3850909 0x3c0924baf88be)))) (q (q (q (w 0x126445041258012 0x2ece10788249763 0x10743d183a707f9 0x8d423385de976b) (w 0x2ede2908aab159e 0x2ee627884df11fd 0xe5a4d1c9a30bb9 0xe941cb4bbb874e)) (q (w 0x2ef62a2858c872f 0x236c1018b610bbd 0x164c2be4b61856e 0x177c18b81f90476) (w 0x2adc1b988b70762 0x2d9c2b185690a16 0x169c06f8b610656 0x216a45bcb570b52))) (q (q (w 0x20325b0c7df0bda 0x10345264bbf8bda 0x2e1c23c8392949b 0x1caa5e0c00915d6) (w 0xf9c3784bc38bda 0x23438746f1916e 0x1ec38c48b780fe 0xfc25e2c8b70ee2)) (q (w 0x10342c44bc786f2 0x2ece5d987bc9793 0x24ce204893309dd 0x24325e5c10508e5) (w 0x1d525e6c291041e 0x2f3e3e88771029e 0x2f463ea85ed105d 0x158a5e9c0f31119)))))) (q (q (q (q (q (w 0x4144fd4bd58aea 0x15a426585a697af 0xb3437b88db04a6 0x177428489e90bc2) (w 0x16a42d380df0de2 0x27a620483ee8de3 0x27c25ecc2910b09 0x343584bdb80ce)) (q (w 0x1e325eec83d0022 0x4c3ec8011001a 0x34008866e97bf 0x2f863bc80130ef2) (w 0x164c5f1c3e312e5 0x22742e94be58b1e 0x2f9e5478392913b 0x14825f4c4f70a4d))) (q (q (w 0x21dc28a4beb89ee 0x102c209880697db 0x2fc6213859297df 0x176e24085db0b55) (w 0x1ee25f9c44d1359 0x12545224bf586f2 0x120450b8122948b 0x10a4217837297ef)) (q (w 0x2fee1388be097f3 0x17b43be82530ed9 0x2543374bfd8bd6 0x10242764bff8122) (w 0x300e3bc89c89803 0x301616982cd0b51 0xa44603c52b0b09 0x147c1d1894c9813)))) (q (q (q (w 0x2f82605c5490a42 0x4fa606c29b053a 0x1da41b94c0f8086 0x304e29d858e9823) (w 0xdca60ac5f10f01 0xa1c4444c178862 0x13dc51986f09113 0x30662f6876c9467)) (q (w 0x306e1d883a5112d 0x86415b800f15c5 0x16f435d8be1183b 0x307e27b85a70b5e) (w 0x2f6e06f8bdb0cdd 0x8642278bc10cdd 0x2f6c2d485bd17c2 0xf8c27b8ba5183e))) (q (q (w 0xdcc1df8a750aee 0x16a210cc77916ba 0x14825e0c5a717b6 0x2ab45e085d70432) (w 0x13dc3bc8b5d06e6 0x2f8210cc381071e 0x13dc2de8bc19462 0x13dc1f18aea97b7)) (q (w 0xf1c52c83c714ea 0x16a451e80df0cde 0xe3c27b821917b6 0x19bc1df8af08433) (w 0x864138825514ea 0x8661c0838f0ef2 0xf1c1b984470cdd 0x1de410c8569174a))))) (q (q (q (q (w 0x8661c0838f09ee 0x307c5f085430a41 0x2e941df8a750aee 0x169c2dd85bd06e6) (w 0xe3c27b87790432 0x2bac33742198702 0x29d41f18a47089e 0x13dc3bc8371077e)) (q (w 0x14fc60e8520888f 0x296413886bb17c2 0x2bae27b8a750ad2 0x111c578c9e306e5) (w 0x1de41c783810432 0x2eac1c9421989ee 0x2f6e0338258888f 0x7e455583a7088d))) (q (q (w 0xacc06d80d717b6 0x13dc3bc800b01be 0x250415b4bdb8432 0xdcc22185a70b7e) (w 0x2f6c33783890782 0x250603384f70ef2 0x13dc3bc83c115e1 0x19c4a088cd0712)) (q (w 0xe44226866e9283 0xe24227866e95e3 0x25042d78769127e 0x250627b877900ce) (w 0x2f6e22783c90cdd 0x291a60ec8f50505 0x1de41b6838917b6 0x35c2234c2189ee)))) (q (q (q (w 0x1542223c00b01b6 0x86c51d81f917aa 0x16fc223866f0722 0x8641e484430b4e) (w 0x30841b987690ac6 0x13dc3bc8941174a 0x169c2df8aea888f 0x13dc1b887690882)) (q (w 0x1de41c88af1148e 0x86a4a0c44709ee 0xdc422185a70b7e 0x123424b868095d7) (w 0x1a9453f84710d1e 0x10342c186df1262 0x8fc21a80b70e1e 0xf8c3bf8551148e))) (q (q (w 0xdcc1e68a7d07d6 0x14a45d4802515d6 0x1de43b98a3b0726 0xdd42a987770ede) (w 0x15ac3c182190ee2 0x111c2b48a7504e2 0x18c4a0439389ee 0x111c2b483931366)) (q (w 0xa1c05b439389ee 0xfae142827f178a 0xfc420685930efd 0x160e05b870f116e) (w 0x1a063b685ed0f09 0x13dc223856904ae 0x19bc2278a46888f 0xe4c1b68389088e))))))) (q (q (q (q (q (q (w 0x2f021c9c4f70ef2 0x2f6c53a856904e2 0x16f427b83a50712 0x150c5fd44478726) (w 0x24fc51d8ba514ea 0x1de4578844706e6 0x16f42dd821909ee 0xc460f44478726)) (q (w 0x9c45f085430a42 0xf041c984f714ea 0x16ec3bc8373174a 0xc627b83930b7a) (w 0xc41c488cd1831 0x1e1427b84470b5e 0x13dc5b38c188063 0x2b8c5ae893e888f))) (q (q (w 0x37c15b82e50bc2 0x22de27b85a70b52 0x111c45b82b10de1 0x16a406f866f0712) (w 0x1de43c280310b4e 0x14b2018c39309ee 0x2f8427b803104aa 0x13dc1c982ab146a)) (q (w 0xe942a08ace888f 0xadc35d8ba506e6 0x13dc3bc85bb0b7a 0xe4c018800f0012) (w 0x13dc22386f1088e 0x23d41f544478726 0x256c11982370b06 0x91c138805b17c2)))) (q (q (q (w 0x15a202dc2070ee2 0x16bc018800917b6 0x16a1f5c4f7088e 0x29d44c9821906ea) (w 0x2f842a1852100ce 0x16f401883eb04aa 0x13dc1c984470b52 0xdcc4a98a3080b7)) (q (w 0x1484119805b0ae6 0x95453a8be10a86 0x1da42de83eb00ce 0xe4c01884470b52) (w 0xdca018c4f70ef2 0x296202dc5730a7a 0x16f402d855106d6 0x2f8415585a90ed2))) (q (q (w 0x19c12a8a75170e 0x149c11c87790012 0x866018889709ee 0x96212acb6704b1) (w 0x962155c5a9055e 0x2d3c13f43938696 0xb7406382a90cb2 0x1bf430a866905c2)) (q (w 0x1ddc3b382fb0ba2 0x14a42ca82590636 0xaec1238207112e 0xe4c3b587830b62) (w 0x8640ff82550556 0x86627b80310a4e 0x2f8210ec21d0cdd 0x149c11c821917fa))))) (q (q (q (q (w 0x866018889709ee 0x87400582b3170d 0x8643c2421d8a4e 0x2f1414989648433) (w 0x264c1e380b70e1e 0x81c44b8529043a 0x15ac2b480310a4e 0x87627b82190ac6)) (q (w 0x93c17a82fd173d 0x9fc14182dd00a2 0x161437486150cd2 0x2ea405b870f0526) (w 0xc6c158876b170e 0x17142d482a3043a 0x15441b683ad076a 0x154c3bb87670f06))) (q (q (w 0x149c11c82070a52 0x1dfc2b58031112e 0x9e413a825d03fe 0x8642b18ba50afa) (w 0x16ec585421d89ee 0xc444b854106e6 0x1de427b8219174a 0x278c02d421d843a)) (q (w 0xc444b8779043a 0xc627b82190ac6 0x16e3f184990e69 0x8663e584990e65) (w 0x1cf210ec3ad0aa1 0x20b212ac4930932 0x95612a8749092a 0x207440784a30e75)))) (q (q (q (w 0x12543fd425584aa 0xe9c51042798e72 0x125441542ab88fa 0x12ec47942b18e8e) (w 0xc43c042f586d6 0xe4e1b58bb485fb 0x2b521f5c54717c9 0xe9c2f24447833e)) (q (w 0xd3c3b6458388fa 0x7143ba48b78696 0x1ee2464c8c90e1e 0x13c249fc7c70812) (w 0x3940a34941894e 0x28d604687b892cb 0x23ea53fc40909dd 0x259219ac335037a))) (q (q (w 0x26e247dcab70626 0x142c2bd49b9895a 0x2b5604b8bfe8af7 0x2ef237bc0130ded) (w 0xdbc55e4aeb883a 0x160e2598582957b 0xb12523c793148d 0x7e41f542c5837a)) (q (w 0x23ee10188fa87d7 0x15ba3a7c36b0e9d 0x1404297456f8a06 0x2bc60e18b468a5f) (w 0x2c2e41781a50ec9 0x16a25a3c7d917bd 0x296a5dac7690b8a 0x2c0b74a5b804e)))))) (q (q (q (q (q (w 0x13dc51c4bc18012 0xf0c5ca4a39912e 0x2034205872a97b7 0x2fee1bc851697bf) (w 0x2ff6284850b0b1d 0x2ffe40683791099 0x154260cc0670c01 0x218260fc521151e)) (q (w 0x14da610c84d0a56 0x10343fe4a819502 0x2e942be4c238e3a 0x2f9c2934c258ac6) (w 0x241e3860097cf 0x13d42d284d2984f 0x4400981ea9853 0x792615c507001a))) (q (q (w 0x11842e14c2d8026 0x170e31e866c88c3 0x271a10cc2190f75 0x14ac2e8466d88d2) (w 0x30be2248a16938f 0x30c60a6814b0c15 0x1b602b806d02e9 0x293a619c6ab08ed)) (q (w 0xe944dd4c358792 0x11da4ddc481090e 0x3543374c3786f2 0x30ee29585149873) (w 0x32261ec3790ee1 0xc43be40c986f2 0x30fe2f485eb0f02 0xbfc24c80f91105)))) (q (q (q (w 0xc2c1878c2a9107 0x2b3c5db89c4861f 0x19c4d949c58a76 0x240c1aa4acf80c6) (w 0x440098730976f 0x310639f800d0e7e 0x4c008800d0db9 0x340f34c43906e)) (q (w 0x343354c458026 0x200640080130022 0x311e401820f0f71 0x14e2624c53b1555) (w 0x1fc40446d78dae 0x17c42f787dc9897 0x414079873a989b 0x1b2e10786ca989f))) (q (q (w 0x44009800d0f35 0x1db407a87d298a3 0x3d43dd4c538e6a 0x1c72627cc4f0e66) (w 0x520d3c1a70356 0x208c6284c558022 0x4c00686ae98a3 0x2f7262bc8330022)) (q (w 0x83c4a44bdd8026 0xa0447a83ee98b3 0x1f2c107884a91eb 0x3176212859298b7) (w 0x218a62fc4491721 0x218a630c3a70762 0xaaa631c3a30756 0x146c06b81e9078a))))) (q (q (q (q (w 0x278c61788630b56 0x31841b98af508d2 0x11244fa8c5f1366 0x300404688a48557) (w 0x319e04683f298cb 0x4141704c6986f2 0x9fc0288b8098d7 0x16c44ed4c6d8506)) (q (w 0x26d42e888cf0a2a 0xd624edc88f0c1e 0x6a41ab4c6f8522 0x4540f34c7185f2) (w 0x2343fe4c73821a 0x31de046894898eb 0x223263cc5f11055 0x177263dc28f00f6))) (q (q (w 0xa8263ec50d0a12 0x138425d4c7f8476 0xc4c18a88009903 0xbe44cd8a569003) (w 0x320e06b84809337 0x622471c1cd11c5 0x1ec3b94c8580f6 0x32262f687d2990f)) (q (w 0x2b72645c5e91035 0xcec3d34add8b66 0x234e46985d08f4f 0x93a646c5eb103d) (w 0x322c40f4c8f80a2 0x9fc64782829923 0x127e24f8a18991f 0x239a50cc5eb102d)))) (q (q (q (w 0x17ec2c2415b82b6 0x2a3c1b945fb8ba2 0x325604a895c9927 0x2caa644cc89103d) (w 0xf0c50d4c97878a 0x2cf60488b3c9933 0x177a64dc1530bfd 0x146c1fe4c9d8a76)) (q (w 0x5ba64fc4210b26 0xefc2b2416f80c6 0x16cc2e84ca18ae6 0x15cc1e085649947) (w 0x137e26f8bf8994b 0x12ee27084bb09e2 0x68c407871b0eae 0x204c0ce81b1035a))) (q (q (w 0x2f22653c1a90e76 0x12e42134ca98532 0x12e65fc84f0884f 0x13b2655c1010bfd) (w 0x32be4758cad8826 0x20524bcc5b112f1 0x38c0934b299652 0x18b419281869963)) (q (w 0x18c418e891a9967 0x19c4638491b830e 0x107c58c4cb58c5a 0x151c2f34cb786e6) (w 0x15145f845e7862a 0x225c55689c49973 0xe6c29c49c589ee 0x289a29cc5150a32))))))))) (q (q (q (q (q (q (q (q (w 0x326a4a9c59112a6 0x3ec6554a2782a2 0x14e610285389937 0x13c2655c0790505) (w 0x13844e14cbb9386 0x2043044cbd89e2 0x313c3b94cbf810e 0x254e23289529983)) (q (w 0xa02661c4210b25 0x13dc5f34cc5918a 0x264c0318b9497cf 0x9d42b24cc78ad2) (w 0x15e45574cc984da 0x305a2bcc5910b26 0x305e2bc8aaf8856 0x332e14e829b0c69))) (q (q (w 0x2b32666c0750171 0xec42f04acd850e 0x334603f83ee999f 0x16e24c6c4311319) (w 0x11662e885d508b2 0x21822dcc2b315a1 0xd5a568c8530bd6 0x1c441544cd385f6)) (q (w 0x2d0e5a187cc8e23 0x31aa4cbc28f132d 0x34c0a14cd59232 0x1c313815481a7) (w 0x223266bc0cb0c4f 0x17a42db4cd9811a 0x1a1c37783d50bfa 0xbdc1788b530c1a)))) (q (q (q (w 0x231414245b78512 0x100405b46ef8316 0x336e2f78854918b 0x252266ec5eb104d) (w 0x21ec0c44cdf80f6 0x338e2f482a899c3 0x10f40aa86290d45 0xd8423b4629819a)) (q (w 0x32c3884ce586ba 0xa541ad471183c2 0x243c514429585ee 0x13c66b4ce7820a) (w 0xd0e2e1834299af 0x15922e1c07b11c1 0xbc45a945778aee 0x17ac2f4885099d3))) (q (q (w 0x33ae1a0875490a3 0x189a676c3791315 0x1bc2677c0830112 0x17922d1c5a30b4a) (w 0x101c5014cf18a96 0xa121bbc3770922 0x94c2bb4cf380aa 0x170e14785c28aef)) (q (w 0x1c9267ac49309d5 0x2fbe5f787190812 0xb7a67bc5e90d61 0x336c42f46618cc2) (w 0x33e614e859299b7 0xdca67dc4250a8e 0x28d43b54cfd80ee 0x1e142f5877c946b))))) (q (q (q (q (w 0x260c599873299ff 0x313c07c872e9667 0x94c5ea4d0188da 0x34162f4874a9a07) (w 0x62a683c5e90e8d 0x342e07a8d09811a 0x1e5a683cd070e95 0x14ec4e24d0d8bd2)) (q (w 0x31160088c44938b 0x1f1a687c3130bc1 0xa7437b4d11820a 0xb043884d138536) (w 0x2f7641e8bdc8583 0x3456147807f12f9 0xf2a3d7c7af0c65 0x216a1e5c0670aba))) (q (q (w 0x230a2aec7610682 0x1eba476cc0111da 0x198c46747af8ad6 0x21dc6764663850a) (w 0x30745e34d1789e6 0x21ec4fe4c1d841e 0x124c17d8a849a33 0x347606785049a37)) (q (w 0x179268fc08d177d 0x8bc3024d218a76 0x242c635422f8bfe 0x333614d8ccc9217) (w 0x2adc20c80770169 0x6c4485835a8833 0x56e0af815a9a47 0x57e1ab88c30ab9)))) (q (q (q (w 0x1b72692c5eb1009 0x189a693c8fd0bd6 0x33dc47e4d2980aa 0x340098c5499ef) (w 0x21464288cda8027 0x4f25dfcbbf0fa1 0x2f0c38a4c5581ca 0x336e2f487e09787)) (q (w 0xd5a186c30d1589 0x3940a04ac599d2 0x25d64ba82e28283 0x9ea674c0710169) (w 0x34ae03a82530aea 0x34b60de81c50e19 0x34be18985bd0bc1 0x32649886a50191))) (q (q (w 0x213a5fdc20f17f5 0x1752698c85b0bd6 0x2d3a699c2fb0926 0x6f450f4d358c82) (w 0xd161a28634943f 0x34de3dc82fb1015 0x23b2542c4931509 0xc545f04d3985de)) (q (w 0x6f43aa4d3b8626 0xde424980529a7b 0x34fe11b814480a7 0x14b2619cc330ccd) (w 0x9b4622452d84ae 0x2d1c2f98c429a83 0x1f442f988049887 0x1f7c4e387e29a87)))))) (q (q (q (q (q (w 0x17cc3b649c78fb6 0x6bc3864d458efa 0x17b43ee4d47834a 0x17cc2f587e48fbb) (w 0x352e58587849a93 0x35363ef824b109d 0x2dbe6a38b6f0e1d 0x351e3e8808d0ed9)) (q (w 0x282a5cecb9d0fbd 0x17b43cb4d4f834a 0x17b442f4b47968e 0x1f926a9c5f11aa3) (w 0x230266dcd5319b6 0x1d62460c2470ad6 0x13ec53e4d558342 0x1dec02987829aaf))) (q (q (w 0x1d9c3b7877f0ee6 0x70c3a24d598ee2 0x6c40e1872e9ab7 0x6ac0d2872c9abb) (w 0x1cbc0db874c834b 0x102450341a5834a 0x279a503cd0b036f 0x1d546a7862d0d66)) (q (w 0x357e07a8a070fa2 0x234204814f1411 0x1cb43a287390e6a 0x358e1bc88469ac3) (w 0x281e0468a0710fe 0x35626afcd5f100d 0x17cc2f887810062 0x1f8a018c76d1a8a)))) (q (q (q (w 0x1c7c0094d598946 0x1d2c25188608027 0x35666ac87348e3f 0x35963a58d0b0f09) (w 0x17b43b68d0b0e69 0x359635e86371aca 0x6be0d781c10e5d 0x6bc38781ab0e15)) (q (w 0x5f423580e8835f 0x7066a487dc81d3 0x1f7624a81ab140d 0x27c2503c993184d) (w 0x21526b3c4d30b4a 0x2f3a6b4cd490382 0x2f3e0c58187011a 0x23426b5cb57148d))) (q (q (w 0x11a42e248d188d2 0x35be45384849adb 0x35c6404840b0e4d 0x1f8c6b9c5ed10c1) (w 0x35de04689329aeb 0x35ba6bcc5e91019 0x24026b7c38b1742 0x229c10e8a53192e)) (q (w 0x143c1c58ba115be 0xf0c4f8421d983e 0x2e862878d6e914f 0x15a264bc38b0909) (w 0x346164d6f84ae 0xe9426440118022 0x22e2264c481090e 0x5840f54c2d8716))))) (q (q (q (q (w 0x21320aec8a702ba 0x216c430880d00a6 0x14e2f687b10ff2 0x30d26bdc29313bd) (w 0x15a26bec851175e 0x235c1404d7f83ce 0x36062f4881e91af 0x360e39a84950fa5)) (q (w 0x30843958d7b10b5 0x1e4c62f4d7b90b6 0x1226c2c44902ce 0x361e05980b9075e) (w 0xaaa625cc4b0e4d 0xb6c68042ab8a12 0x34ae14d8d2a9a03 0x253a6bec00f1af9))) (q (q (w 0x1404540494f97fa 0x32e61b68cb89503 0x170a25dc1d10975 0x6b463d45c3835a) (w 0x252e5fe894a98f7 0x305a2bcc2010af1 0xbec2db4c178402 0x362627b85a68b6f)) (q (w 0x34aa17ac36f05e9 0x35f466d4d2b868e 0x254e5fe89529afb 0x311260bc29b182d) (w 0x14ac4ef427184e2 0x1f6c3f187150526 0xdd41db49df8fbe 0x3636136825a9b17)))) (q (q (q (w 0x1f4261ecc3d0ef5 0x1c8a6c7c7db06f2 0x92e1258d4d0526 0x35363c2819f0ec9) (w 0x2f1a0cfc19f1415 0x33943f44d91881a 0x200c5d8873899cb 0x22825d8c8071016)) (q (w 0x1f5244acc07112a 0x1dd2450c7d30926 0x2dbe5b7871d1aaa 0x35564178493103d) (w 0x1f4e3e98c5308e5 0x21826c9c5e910b5 0xdd452e4d958bd2 0x12b463184f09b2f))) (q (q (w 0x135c2538a209b33 0x8e410e4d9b8892 0x87656f8b931742 0x10a45fc84a713a5) (w 0x11244f18a468473 0x2b7e60a876c8853 0x1f8a5d0cc790fa9 0x22843f14c158be2)) (q (w 0x367606a81e698f3 0x13226cfc1e71849 0xacc08d85ab08ce 0x24aa233c44d15f2) (w 0xc1444844c98236 0x1abc35f873115f3 0x2ec0bc80b68d5f 0x5e62f6874a816f))))))) (q (q (q (q (q (q (w 0x1cd26d0c34b19b5 0x17b44ef4da38386 0x3d43c249df9af6 0x11cc3e981790bda) (w 0x10d427586b30d4a 0xd3c6b483c909a6 0x139412a834b1912 0x35843ee8d5e82f3)) (q (w 0x59c0b086010062 0x32240bc805d00ca 0xc627282550696 0xd3c4478d651761) (w 0x134c1e184eb0d6a 0x16bc27c85ab0b62 0x8820bcc2b3089e 0x23446b682ed03f6))) (q (q (w 0x16ac0bc80d50443 0xc435782b3089e 0x9546d0834b1912 0xd3c6ae403189ca) (w 0x11a42d540318062 0x5e64dd84e305d6 0x26cc2b2816107ce 0x11241e48acf0f26)) (q (w 0x119c6ae86af1ad2 0xc466d84e5069e 0x17b438f40318696 0xc61a580311ab2) (w 0x22ba176c5f7115d 0xbb43ed88950bf2 0x24461342ed8bda 0x322447e805308cf)))) (q (q (q (w 0x35246b481170216 0x8842d5410b8fca 0x7ac159844f0d5f 0xf0c45386010122) (w 0x35a42ca8c8900a6 0x250c45740539a92 0x112462f89ad02ba 0x210c3f2810b00a6)) (q (w 0xa442ca89df05da 0xd2c0188da11ad2 0x17b41a7878480a7 0x14c085c1b1116e) (w 0x3222029c34b16c2 0x14c24484931512 0xc6018834b1b42 0x1afa029c64f06b1))) (q (q (w 0x28ba0aec16d02d6 0x1622176c4d3086a 0x24457b464f937e 0x124c2408c888fa7) (w 0x27cc0c447dd8912 0x1d32468c08d112b 0x1dc24d6c1bd0362 0x6c43bd49bf8362)) (q (w 0x28be0d8866e93bf 0xc6018834b1ae9 0x2ed2544c06715d1 0x2ba60f581f703d2) (w 0x134c08b83c90e61 0x322426484a30fba 0x50a3eec4890926 0x35a21d4c3a50752))))) (q (q (q (q (w 0x10c42c64af78696 0x152402283b69763 0x253c5d8829e808b 0xdcc0fd81ff0a52) (w 0x16c423485c50b9e 0x223c2d785ab0ab2 0x13ac57486b50566 0x1e4c26987dd0792)) (q (w 0xd2c0188af713ea 0x261c1fb45cf9b42 0x2ffc2f68d8e8f27 0x281c28387928fbb) (w 0x1a9423883750fba 0xf2424984eb0d66 0x11242218ae91912 0xd2c2e78435089e))) (q (q (w 0x173e57b8da10062 0x173c4c7816b19ed 0x253e66d885109f6 0x1af2503c3c31afd) (w 0x17430048899112 0x3742d7460180ca 0x23446a24bb181b6 0x1e32468c14902ce)) (q (w 0x350a67bc6dd0be6 0x124c67b860111a2 0x10a42e7834b1912 0x173c4a784f91762) (w 0x1a0468f8d468853 0x124c340889511a3 0x5e267bcc89184e 0x141c2b98cf70892)))) (q (q (q (w 0x59c0b0898f0aca 0x2ba4032805d00c6 0x173c0a484e50696 0xc64a784290062) (w 0x36c06a80dd0d5d 0xc64a785cf0062 0x1960e281c30e15 0x1b0206ec4250fa5)) (q (w 0x42c0184179837a 0x42e0d887788063 0x2792214c4251679 0xff22e7c3c315ae) (w 0x17ec1aa46af80c2 0x21dc33d86df0de6 0x118c09f494f8d9e 0xf742848a22931f))) (q (q (w 0x1424285858c87bb 0x2cf62bd85909447 0x240a08dc11b16f9 0x2e4a481c8c30522) (w 0xe2c5898b7503d6 0x2df66808cc09627 0x22d448083c71625 0x2534011821e9983)) (q (w 0x8e29e8525076e 0x1c2a336c66d1399 0x6fc386494d8372 0x25343964cf7836a) (w 0x34060fa8d9e929b 0x347e0f281f3183d 0x34026a1c67b0dfd 0x64c59f4d0183d6)))))) (q (q (q (q (q (w 0x2e5e5cb88629abf 0x2b226b0c53b1569 0x16442b1858d047e 0x35ee5118b049acb) (w 0x14ec290823307d5 0x142c2b043eb9892 0xb440754c498a0e 0x15826bfc13f028a)) (q (w 0x33dc4a64d8f87c6 0xac0138484929b 0x6b40d1870c99ef 0x367e03e872a8e1b) (w 0x6bc39e81a70ee9 0x6be4df87fc834f 0x1c624dfc1b1104d 0x1cb26d2c7fd038a))) (q (q (w 0xbfc5bb4da78352 0x31c4079887c96ef 0x1cf40df871c98e3 0x3344395406580ca) (w 0x2f82668c80d17be 0x164c2c885470aea 0x1c061f087009b53 0x2b0a6d5c3db1992)) (q (w 0x35c1734ac38a8e 0x273663e89cc85cf 0x169e2ee851b0b4d 0x36b60d580f318c9) (w 0x13c26d3c1a31b4d 0x231a6d7c42f03ae 0x14245554db1870e 0x16326d9c50703fa)))) (q (q (q (w 0x68c3ba4db587c2 0x61a4d6c9ad0eb2 0x10243bf4db79222 0xa441aa4db98ee2) (w 0x18463088bd89b77 0x356a6decb3306b5 0x6d43a64d5b8812 0x20326d3cda70e5e)) (q (w 0x68c3b24ceb99d6 0x1d1417c87c69b7f 0x1c8410787129b83 0x320e6418bf69b87) (w 0x371607d81010c4d 0x371e19982470661 0x30026e4c0f31a11 0xbec4ed4dcb91d6))) (q (q (w 0x37365e2828093b7 0x373e423820f0f8d 0x323a3d9c7b31801 0x24446844dd1973e) (w 0x10bc0e784f09223 0x375607989109ba7 0x375e3a681b90e1d 0x376641681b10f05)) (q (w 0x376e3de81b10ed5 0x31ba6eec5470b19 0x1c346eb4ddf90f6 0x378611d8bdc9baf) (w 0x2df66278b7d0ed5 0x236a372c6e508e1 0x23443f48db85ca 0x15d466485909bc7))))) (q (q (q (q (w 0x36c19688da9bcb 0x37a60e7872a9bcf 0x1ab26f5c91308ed 0x1c041b94b239646) (w 0x37be1078c769bdb 0x1dcc3dd8c591029 0x321e643871a9be3 0x24026f9c07b0315)) (q (w 0xb4c2304df5877a 0x1a22230ca3d1a42 0xc5a6fbc49d0942 0x81c49742d385a6) (w 0x53c6708b889bf3 0x37ee04883fc9713 0x2b926fec95309e1 0x2b962f285e10a8a))) (q (q (w 0x27a26ffc08d07e1 0x23bc1ad4e019272 0x38160a781889c07 0x62a136c26d1bc1) (w 0x378603d8cc5998a 0x8ba0dbc1b71a11 0x314026826b0036 0x62c05480ab0312)) (q (w 0x2e0200dc2c300f6 0x31402a8021044e 0x62c0c482830502 0x13616186370c2a) (w 0x31401080550c15 0x34240c482830502 0x8be046862d1132 0x9ae52a82751401)))) (q (q (q (w 0xd6252ac2311501 0x13633d835b009a 0x3bc09780c1030d 0x1e041a68cda8183) (w 0x2d2540c1b101df 0x5640cd4b81955e 0x4cc0738b809c0f 0x2e0626c87628267)) (q (w 0x1c9c540882b0372 0x1d8c0d180ee9c13 0x2a04415883d0976 0x6d45c04e099c12) (w 0x2a044158e090e8e 0x2b4e2048ad29503 0x1f225c0c6370315 0xd046374e098696))) (q (q (w 0x383625184ea9c17 0xeae1d583a513c9 0x1e9a43ac29310e9 0x383e1ad8357044a) (w 0x2c9a708c14f19cd 0x2460c4b2783f6 0x311249ec25b127a 0x342a60cc3150626)) (q (w 0xb46584c458352 0x237c1228147028a 0x2b0c14e83150082 0x6a448648df8a8e) (w 0x326c0c34ac381e6 0x31c2658c1a30102 0xe8c28f4c718352 0x3d4239451f9476)))))))) (q (q (q (q (q (q (q (w 0xa642c34a3b8932 0x38560d489f69c27 0x15c270bc08d0319 0xb0c19e822700de) (w 0xd6414180a90b0e 0x187c36f8e0b1186 0x1a6c498867b0c2a 0x10942c8406f8372)) (q (w 0x187e40989c88ae3 0xfbc0a483b915ad 0x1acc31b89310312 0x2340d884ed0d7a) (w 0x1004409834d0ee6 0x1dcc64381889c33 0x32241a687729c37 0xbd45a84ca7994e))) (q (q (w 0x387e1a68c889c3b 0xfe01f811311d1 0x2f2474c1631911 0xd12710c8191996) (w 0x204c25d4345868e 0x181432c8ce28977 0xd5c15f82670686 0x49c31680bf0ce2)) (q (w 0x9c0c589fb111a 0x51c09f82ef01da 0x1eec65387951022 0x322411181710636) (w 0x2062671c0790ee6 0x2f43fd8aaf11da 0x1c404882ef0476 0x204c09381f3028a)))) (q (q (q (w 0x338c07180e7194e 0x74425d880f0082 0x33f61db8cfc9c47 0x3ec6944e25817a) (w 0xa043168d090312 0x206414888cb1132 0x20747128401155e 0x51418a823b0482)) (q (w 0x254013802b0ff6 0x338c0738e23002e 0x329c40987e90f2a 0x7440b8831b0f76) (w 0x322402084bb101e 0x13aa465c0790ee6 0x131a671c04d0d7a 0x9041d8813d01ce))) (q (q (w 0x1dc21580bc9a53 0x1754076889a8857 0x21bc2c985291a52 0x10ac55b881d1242) (w 0x12ec0e88ca71026 0x232c24480790082 0x1604277489b8ee6 0x19c435985d506b6)) (q (w 0x1606318862d111e 0x1e54408829119c5 0x12ec4078ca70fd2 0x1dcc465848900f2) (w 0x338a44dc89b1032 0x232c244889b050e 0x1fa43ca881100f2 0x1dcc25d880f194e))))) (q (q (q (q (w 0x203c65384ea9137 0x10643fd48cb8976 0x134461808d1242 0x204446586bd0cf6) (w 0x329c40987e90f2a 0x226c3b9804103a2 0x17944904419850e 0x2d2465cca71186)) (q (w 0x23ac277840119fa 0x49c01788cb0cf2 0x51c0a280e701c6 0x204c11d823f0832) (w 0x12ec40781d1194e 0x232a20cc89b0082 0x230c2c482ef0a52 0x1af433d8ca70522))) (q (q (w 0x100444f86b712aa 0x204c20c80bb10de 0x10425d880f03a2 0x21ba20cc89b0ee6) (w 0x3b46844ce39026 0x1af431b8ce3027e 0x109444f80e70ff6 0x332c05d8401155e)) (q (w 0x329c40984191032 0x7ec25d880f03a2 0x106644d87730082 0x7c02782bf1619) (w 0x19a40c582df05c2 0x13b454c86bd0c6e 0x227e1ad835704ce 0xb7c170801f19ad)))) (q (q (q (w 0x18b4482818b030e 0x2ec200889f0ce2 0x4fc177823b01da 0x1fa43ca8811028e) (w 0x5c418d87bb194e 0x88c25d880f03a2 0x226c3b98c890082 0xca586c4190912)) (q (w 0x1dc0f983730746 0x8ec11a80b300e2 0x39c02081d1026a 0x1dc4ec4cd781c6) (w 0x34224ecc0b3048a 0x232c3fd86710c5a 0xb44ec823f117a 0x335c0a280ed024e))) (q (q (w 0x329c4098aaf1032 0x226c3b9804103a2 0x38c07384190912 0xbc1db48cb961a) (w 0x1dc0a281f306e6 0x2d411d823f00e2 0x39c07188cb0176 0x226c20c8489161a)) (q (w 0x387c02081d11026 0x1fec69c81448083 0x2abc45e886f1032 0xdcc0218077816a) (w 0x49c128806907b6 0x5f407380e311ce 0x203c653881300ea 0x32240208345069a)))))) (q (q (q (q (q (w 0x1a60e884bb11d2 0x21bc27588890175 0x189c0c343b78912 0x19c404080870c5a) (w 0x1fea20cc35b111a 0x206421884251c32 0x106414382910176 0x24841db813f01da)) (q (w 0x204c3f4879511f6 0x203c0b8831b194e 0x2fc1f4834d0ee6 0x3940be807111ce) (w 0x74425d88e90c6a 0x1a46448041068a 0xb6409c80e08833 0x10c1b9846908be))) (q (q (w 0x1c447382ad0832 0x18d4072817d07d2 0x1041a2881300d2 0x1a60e888e91912) (w 0x19ec1ad828b113d 0x1fea070c4ed0d7a 0x2ec1fe828719b2 0x204417780e10802)) (q (w 0x1eec65387e90f2a 0xbc076834d0ee6 0x32240e880690076 0xeda070c4bb101e) (w 0x23ec07089651242 0x5f41f480750c6a 0xd144078ca71026 0x12ec4748c890082)))) (q (q (q (w 0x386034803b03a2 0x22f440c8c650ff5 0x18d403a80b50266 0x3b407080e701ca) (w 0x1dcc4078ca71026 0x12ec6448041069a 0x386034803b03a2 0x39431a807500ed)) (q (w 0x744653881301ce 0x4fc17783b680ef 0xec0708077027a 0x203c653881300d2) (w 0x1a60e884bb0082 0x181432c8d810551 0xb7c1708267044a 0x23ec490835b06ae))) (q (q (w 0x1d405686350576 0x183c338817d07d2 0x18c431680bf01c6 0x9c0c5815b024e) (w 0x329c3ca881101da 0x1dcc0e8831b0f76 0x32240208345069a 0xd0a03bc06900f2)) (q (w 0x1754133822d0bee 0x19ec447835b06ae 0x13ac44e86bd0d6a 0x23ec24482ef103a) (w 0x18d409f813d0576 0x5f41f48075015a 0xc6c65387951022 0x12ec40781d102e2))))) (q (q (q (q (w 0x1a46448041068a 0x1024710407780ee 0x2abc40c40ad8802 0x1341438291017a) (w 0x1fec05684ed0d7a 0x1e54408803b012a 0x1e465388130fd2 0x62c6e2818881c3)) (q (w 0x1e5427686bd0c6e 0xc6c3dd8ca70fd2 0x10c6f641339912 0x10240568819015e) (w 0x12c04887fb0266 0x18d403a80e111ce 0x1dc07380e301ca 0x1dcc034807911d2))) (q (q (w 0x12ec4078041069a 0x3224409817103a2 0x19c456288e08083 0x1cea034c18b0c5a) (w 0x1043ab40778082 0x7ec0ff82a0815b 0x1794261873a815f 0x1792070c2ef05f2)) (q (w 0x21d2072c5dd05a6 0x2d22099c5870aaa 0x4e614888c3011a 0xaa209ec2911585) (w 0x241464782dd03de 0xa4446186711132 0x1464208837a82b7 0xa862ab855503df)))) (q (q (q (w 0x56c1e1859516b5 0x197434582a1102e 0x3ec65f86030c96 0x255413f82e1048e) (w 0x19dc44c890510ee 0x1fa43ca88c30ce2 0x204107850f194e 0xa4404687fb010e)) (q (w 0x255410281ee82b7 0x19dc124826510ee 0xcf463780530ce2 0x180c36181f10d16) (w 0x21c040808d197e 0x382c40f41ef8522 0x3ec0c3862d0ce2 0xbc46c081ef0296))) (q (q (w 0x1043ab815b05ee 0x1e54408813d0e76 0x83c18d8ca70fd2 0x387c3b98c870f76) (w 0xd3464340fb9912 0x2074490889082b7 0x75c27884890986 0x4f43fd873b0846)) (q (w 0x56c1a68773011a 0x329c64480fb101e 0x326a07dc7bb041e 0x1dcc6f88189029a) (w 0x1eec65387e90f2a 0x1d5c19e8605069a 0x195439d89270082 0x24bc17c82f705e2))))))) (q (q (q (q (q (q (w 0x322414889030506 0x143c65387951022 0x7be07d87bb041e 0xcf40f882f11205) (w 0x1e54408892f052a 0xa0c44c8671194e 0x1e540a686090526 0x249c70d80c50fd2)) (q (w 0x40410782830caa 0x1c6c14980fb1be2 0x1eec653850f03de 0x74c65e42958ee6) (w 0x6c2008413101e 0x1d5c481892f1242 0x1dcc6f88b7d052a 0x329c3f487951022))) (q (q (w 0x249c30e850f1026 0x1c6c14982830caa 0x3ec3dd820f03de 0x3ee65786548037) (w 0x6a0f7c2930506 0x1da00dcc89069a 0x2f6a03bc75705f2 0x61c40b87fb0292)) (q (w 0x18b42f58079011a 0x295c17c8671111a 0x1eec653873b16fa 0xa4470f87731026) (w 0x1fec44388b0852b 0x324a150c079011a 0x81c12389e3174a 0x13dc15082830502)))) (q (q (q (w 0x19c42f58899102e 0xa5402087571c16 0x15fc4098ca71916 0x387c3b9801b102a) (w 0xef45b542958522 0xa8645e83fb07fa 0x207a156c2f91119 0x37c15c4295852a)) (q (w 0x2a3c1a08df881bf 0x272426c84f70eae 0x324440f85eb102e 0x20544098cad101e) (w 0x13435e871b0036 0x1dcc4088295190e 0xa443ca87e91c3e 0x13046d7401b994e))) (q (q (w 0xae620f89aa852b 0x329c3b98b7d1221 0x2b742e842d38f76 0x241445986f30a2a) (w 0xafc303437b8cca 0x8b61168a60876f 0x329c490889313f9 0x74c70e44118b8e)) (q (w 0xd6c1a0807683a7 0x1de3dd8ca706b2 0x164a20cc09707f9 0x21bc4a944bb955e) (w 0x29f451585ac8aaf 0x145440b82a309e6 0x241443b85eb05ba 0x20541ab820f0ce2))))) (q (q (q (q (w 0x151c29f85491242 0x324440987bb194e 0x14a400d8819103e 0x814341865a8a93) (w 0xb8428a80c70552 0x2ca430ec20f05ba 0x24142ca85eb102e 0x29f4515468390ee)) (q (w 0x221e29e84f71b12 0x13cc31a826f17a9 0x83c30e85150576 0x16544098887102a) (w 0x205c43b89050a52 0x329c4fe86710bd6 0xd143ab881f0636 0xca4652881684df))) (q (q (w 0x178439d8ab70bd6 0x9bc177892105f2 0x324440987bb0a92 0x322400d8819103e) (w 0x16cc30e426f8666 0x223c30789b50ba2 0xd1420887568a93 0x205449d853f103a)) (q (w 0x207c00d88191912 0xd1613785b10a52 0x24841ab85490ce9 0x165418d87bb194e) (w 0x2074644881f1922 0xd141998529110f 0x25641ec8578868b 0x16ec31a837304e6)))) (q (q (q (w 0x205c1a285470a8a 0x324400d88191026 0x9be2f5826f05ae 0x207a16bcc8d102d) (w 0x1a0c338426f84de 0x329c20889fd0b66 0x207c648831b0f76 0x328a1a2c5291912)) (q (w 0x19c433a8683111e 0x1d5c020871b132e 0xc6c3dd8ca7068a 0x14a4644881f1922) (w 0x1044cb871a868b 0x104437e87570cf6 0x207c3dd8ca70ba2 0x13dc5ea44118a52))) (q (q (w 0x17ac2a48817102a 0x1c6a2a4c5950cea 0x15244cb89fd015a 0xd1419582af0c6a) (w 0x1eec65384110b62 0x206440f8c910636 0x2b664485290036 0xb7c02780cb02a9)) (q (w 0x18dc33481870316 0x18942fb85d10dfa 0x2d346de89fd169e 0x16cc388415586ae) (w 0xb842e8804f003e 0x223c0c3818b05be 0x19c433a862d120a 0x1dcc0568b7d02aa)))))) (q (q (q (q (q (w 0x1fa43ca8811069a 0x165418d87bb194e 0x14a4644881f1922 0x1872056c921103a) (w 0xcec2fb837b0df2 0x17ac1078887067e 0x88c29f88151242 0x1e54408881d015a)) (q (w 0x32442ca831b0f76 0x322400d8819103e 0x2d3c1ad40ad8a52 0xaa436786590cf6) (w 0xb8416e80c70c3a 0x13cc5f64155841e 0xd5c1298bd50ce2 0x329c15d833b0c6a))) (q (q (w 0xd6c69a8204868b 0x241445986710a2a 0x20441a281550cca 0x83c18d8ca70f2a) (w 0x1c0455b41558aa6 0x6c40c88130bc2 0x55417782f90e76 0x14a405685471276)) (q (w 0x20646488595103e 0xd1664487bb0036 0x15d42bc83e504f5 0x16ec31a837304a6) (w 0x32441a288130b7a 0x15142a3826f1912 0x286400d80ad1032 0x1344198427b903e)))) (q (q (q (w 0x185413f82470aca 0x13cc27c85150d9e 0xd161578b6715b2 0xbdc17886151ba1) (w 0x14542a981550d9e 0x1e5440884f309f2 0x28620aac20f0636 0x350412e815517aa)) (q (w 0x24ec10783450c6a 0x165440987bb0a76 0x14a4644881f1922 0x162c11f828704de) (w 0x2b400d881904f6 0x205427b8aaa815b 0x55616b80ad1922 0x2343fd83c31689))) (q (q (w 0xa0c03c834d0ee6 0x19c444c8155041e 0x7ec0ff829f00ee 0xa1c644881f0f76) (w 0x1de00d881905ae 0x52464386131c35 0x9be6538331069a 0x1b1436c89970a71)) (q (w 0x22643d389b50ce2 0x22fc02982230ca2 0x83c13782471a82 0x204c65387951022) (w 0x2064665871b050e 0x13dc11985208447 0x2b4648881502aa 0x56c497415585ae))))) (q (q (q (q (w 0x329c66582230666 0x83c1438819103e 0x6c648859500ee 0x55416b85531912) (w 0x289440740778f76 0x207417780e10bca 0x183c47588cf05ba 0x56c14186510caa)) (q (w 0x1dc15182af1a26 0x329c1438155041e 0x206464888130f76 0x1de0568c890036) (w 0x1fec39d82f905a5 0x10662e8041069a 0x1af42c9840109d9 0x2b400d8819194e))) (q (q (w 0x10440c40e180ee 0x1dc0568c890036 0x56c14140418f76 0x3224020871b051e) (w 0x10630a87bb041e 0x177c38d85bb0975 0xd641778921051e 0x1043ab834113fa)) (q (w 0x207c6488813194e 0x1dc056801b1032 0x187a020c0e10cf6 0x1044078593085a) (w 0x1dc056801b1032 0x2aac27b8be48083 0x3042070c1fb03fe 0x286444b84f70746)))) (q (q (q (w 0x163c1f1881f1026 0x15d450c41558b26 0x6c40c858f103e 0x15a20adc077015a) (w 0x147c10d83f50d76 0x56c5f2889709ee 0x163c1f18c8902aa 0x10440a80e10b26)) (q (w 0x206464880ad00ee 0x2d643b5401b8036 0x1c4c45e809709b6 0x1f044d287bd038a) (w 0x1de0c5876a8083 0x1854141820713f1 0x1ef414984ed0d7a 0x107420d80410f8e))) (q (q (w 0x24402e871315ae 0x1e41fb84010f82 0x113c52f404187fe 0x2b656b84d313f2) (w 0x2742d584691179 0x2e1c0f5816501b6 0xffc6d980ad099a 0xcb42d540e187ee)) (q (w 0x2a941b98bc108d2 0x38404d802913f2 0xf841ff80ad099a 0x24ba056cdb307ee) (w 0xccc46480e19352 0x2bbc6a241558662 0x2e720adc655124e 0x86e14182850496)))))))))) (q (q (q (q (q (w 0x56c0ce8145034d 0x87c11a81550436 0x10741d789f9040e 0x2b5c614801b024e) (w 0x21bc4d28b371366 0x24402e8041170e 0x24007805f0132 0x1e41fb8db3015a)) (q (w 0x1244344404187fe 0x1bcc50240ad8916 0x125427741558ce2 0x69e2f887b482b7) (w 0x29da10dcd430d79 0x32423883670872 0x1acc2f989310d4a 0x25da064c37909de))) (q (q (w 0x8ac00c82670592 0x4c41ad80c1025e 0x10b44e440198316 0x4c61d28af4825f) (w 0xfca111c3fb07fa 0x6c4414422b9b2e 0x9be0d186fe8497 0xd5a00cc01906ad)) (q (w 0x52443e427b90fa 0xb4e17d87e28593 0x1f243c08a8115dd 0xd164d38d6885af) (w 0x20ba1b3c2770af5 0xa4413f437b99ba 0x11dc22a843c874b 0x35443f043e588ea)))) (q (q (q (w 0x206a1fbc34d07eb 0x23ec5ee441191ba 0x3b408284108837 0xc844be4411907a) (w 0x33841ac443991ae 0x10e418f83270977 0xb6c1a8451f811a 0x15e6148851e8a93)) (q (w 0x2b8c2bdc3c3198d 0xc7c6ef458b8786 0x163e14884390312 0x20221efc3d907bd) (w 0x744607461393ca 0x187e1e188708c3b 0x23d2312c36b1b61 0x13435e4635848e))) (q (q (w 0x2341488c010cb3 0x1aee17c8bd28d07 0x265237cc07b11ad 0x6a4590471b85f6) (w 0x102c477475785f2 0x1a4402c83ba8f2b 0x8bc63384050272 0x8be17c82e08273)) (q (w 0x4e46ff440581e6 0xa441ad86711262 0x9841618b2e8273 0x2524470888d044e) (w 0x37ac5774227998a 0x260426947bb820a 0x20465e3880c901f 0x378a409c9a91b99))))) (q (q (q (w 0x1dd240bc3790356 0x20666ae873d0352 0x170a056c60b0159 0x21343ae87210682) (w 0x15762ae8358903b 0x18b44aa86710b0a 0x382c406487d8c66 0x222640388878eaa)) (q (w 0x319a449c29110b5 0x208a44dcd091272 0x308c414410b8216 0x1cc6c3482397de) (w 0x38143c240738012 0x213244fc7e50eca 0x12e2465c7db0bda 0x12f418b48dd98fa))) (q (q (w 0x305c2dd87ab193a 0x9aa25ec1f903fe 0xfc2213c201084e 0xe7c52a47ab881a) (w 0xc4426185e4873f 0x23a607c847491cf 0x2c6452048f5892a 0x36c0f348fb91fe)) (q (w 0x180600486009243 0xf661ff83d907f9 0x20a443289490ee9 0x24e6692880c90cb) (w 0x49dc8c70d61 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073959),(9,810742502202146832),(10,657604719695413264),(12,29233222134314316329596796922178171858345584148490),(13,14362787926),(17,72846304000435343800713398),(24,9150620989088540336225),(31,6752269527285920596103),(32,8966158065149775757494),(34,4888595568657767060404891605606545),(38,1072086299601816092997629239310),(41,270242368740180000),(45,9150422813659485626426),(50,123155504037921),(52,8194341086019048516537196612861966),(54,85836500474483299611451403),(55,55663714498252079242291053965902749710),(57,435807186068978857755702050955),(59,86444911428887246354432014),(86,16617317561422626556905373725637033990),(87,16107610289),(91,62871116281940435107168392),(96,708186330525489717430808944659),(100,1271282688770091462077457424766480533688680471),(105,65288783467237556555505800),(110,1085496716705276043),(111,1089987120515678387),(112,8855085706714825359374),(114,9187523502580377649304),(116,465519862336850895076083253388),(119,16241279006),(125,1364652816010051601),(133,125909115060257),(141,8486470661088258187398),(146,963870386017198219),(151,132506453811409),(152,125358889853127),(153,911215146982866876630619643921),(156,2292174752379835037351927561322527),(158,508936997013020697),(160,65288783476248604570755222),(170,124528251687765581851000857),(173,12986944724889504055321),(174,1080966725309087856),(175,1441283832623333408),(183,6862958997828122402962),(188,5756041752418271895585),(189,12684796050),(194,299598114081900267279946555406),(207,10551803339584254976022),(210,711654513232846881),(211,102266796138550),(215,1008919576832491553),(219,34155733468823773904101398),(224,15704998013),(233,1085492869622636697),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(247,4169401030715082153998),(248,14905419600110310195234),(249,92918531571846),(250,95117554827398),(251,99515601338502),(258,194621209395299),(266,10847144912192706764806),(268,9150548930945954291766),(269,1589803107813163037),(270,9150666051479267893455),(271,100066833784966),(272,74962440756631658067837062),(273,1026940026012426382),(275,17614299328726053404480054956470157322),(277,100953275899578734174461966),(278,2271889873848535090615370587144226),(279,1396146123604959254),(284,8412728725739240865937),(293,1080987063387693087),(294,264949393987766173110248816646),(295,10994736881380184383498),(298,1117015867252736089),(300,102266125508746),(301,128654404575370),(308,25942769221037435847080815516898551768567796441114),(309,1121528813870252205),(310,8929057396574412693618),(311,1441184320109928477),(312,1067478468093370536),(316,7896134288640320413774),(317,2213861508018545573910),(326,1657391190910009385),(330,123708548259985),(336,8523422699330978586766),(340,11289920815357093109778),(341,133606300901530),(342,16624501051264459453153294),(344,8929233021562488823895),(347,837769598330101906),(348,1040445326866129038),(352,289712426013869455805281026054),(354,563003285641232413),(355,931043344219167655751412547668),(356,1445740694684819478),(359,133605831139509),(361,1116994966062047287),(362,7674777888648294695046),(363,86447125146319662665621518),(371,102266997989527),(372,9187573052624995147992),(374,61056435924611024069853206),(378,1085491218744606873),(382,1058472916629209118),(387,2434136757675242939008448914014232),(390,65288746528717261354746001),(391,1121521114201645228),(396,136351858475181),(410,436893148279865373),(411,1441220604195110944),(417,2515266397298923014271456770277404),(418,115462613975194),(435,15906717885),(436,14794739153262386675778),(443,3579060206902842753046),(445,15705309280),(446,12027736550504451858438),(457,1085496166949920910),(459,1035947225669755014),(463,297137347494756763937762803746),(466,166033839439910),(468,7416487435122425118868),(469,129207180583113),(475,2312442301262406305528384630046738),(477,1486246156249423882),(485,130305953980587),(488,13245271208861257801798),(492,113813212414094),(494,74962293200719307437859016),(495,7564079388915934544008),(498,103375628089502813068115986),(501,9187564044875917443254),(506,16241868914),(507,16241647730),(514,1396146123605008409),(520,599232802117798418224710410263),(524,936862535235395729),(525,41377130217061116285878842228112162930),(531,9187573055923462873261),(532,132505043869835),(533,72845344589573134576918664),(540,2176931996571732795406),(542,1522279351851835410),(547,10551785325185745502233),(556,931043344219167655751412285492),(560,9187568552323835429075),(563,8671005660219421368459),(591,12987052816778052313120),(595,1026944424662982860),(602,1026940026482163865),(604,8412728726289198088337),(605,2213825479221526609934),(606,75264598474125004972073105),(612,118761685704851),(623,1026944424125636753),(634,16242262243),(636,15705358563),(637,16242229475),(638,16645005501),(642,4316799350066922192914),(654,133056142303399),(655,355816809376776223),(662,129207784398987),(663,2454431560583041301546289728946210),(665,1026938926635032726),(666,13282160193960348811304),(667,13282196222757367775272),(668,59822521789457141373682874577469112358),(676,12483543095),(678,1080992019110232232),(679,8671005660219488985288),(680,1117024664621220008),(683,132506453745840),(686,11806997156854105505824),(695,2535581007851665260734022372622370),(696,1085497266461343889),(699,1058458625931436205),(700,508950192561848351),(701,1058471271925932171),(702,131957301805228),(704,86744892178375571109511200),(705,1121514518809747640),(709,1058471271925932218),(711,4169229890630640156686),(716,93696068076206599713513494),(721,9187573052623585460403),(723,75264635376620353927921863),(731,4237311745521332736409722774945237298732998690),(732,133605830877331),(737,32987429388305),(738,136355885252788),(743,8670996649171406602394),(749,75264598357019869989716118),(755,9187577559522083152025),(765,7627097172625338603273428251639856),(767,14351864145614343323654),(768,1035945575932190859),(769,14499438098204019736582),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(772,14942159955973048975366),(773,15089733908562725388294),(774,15089887040847405711394),(775,3449143),(776,176479200444520),(777,8929282591950352826446),(778,3547439),(780,3318025),(781,3481873),(782,65289410557456870878118033),(783,129206509445262),(784,3449113),(785,3547417),(786,1026938926030594183),(787,163425615864559321056148537350),(788,34457485285851971472023562),(789,3416349),(790,3383583),(794,6309146804614532038670),(795,3547423),(796,14499591230488700059682),(797,14647165183078376472610),(798,14794739135668052885538),(799,14499591248083033849922),(800,3187043),(801,16309330098),(802,3186983),(803,3186987),(806,3350827),(807,34155991763778153507848224),(809,3481903),(811,4169432579003291844622),(812,874015893316155249013769363470),(815,3350835),(816,1589801458478759958),(817,4464359791307826446350),(820,3547447),(821,927821796849270862),(822,75264561576132711257145544),(823,711649014735487006),(829,3547457),(830,3252585),(831,14315123807345938333762),(832,12483543070),(833,279804675603010478812950691871),(834,3318099),(835,14942313105852063088706),(836,15052993570294320398402),(838,3187019),(841,15237519564973598654534),(843,24181431311140196295327758),(844,3514703),(846,3187027),(848,3318105),(850,3383639),(851,3449175),(853,3514711),(855,936862535571259531),(856,1089951383434608754),(860,3023201),(861,2029358038484431085582),(863,1080944184179867760),(864,702641815480746012),(867,3023207),(868,2941263),(869,3837386676579871416342),(874,1116972981198831736),(875,2434166482744992868098160277864488),(878,1053922586415644778),(881,166035852754986),(882,31435871780660690543067206),(883,26599578080273431238426646),(887,1549697656571709014030),(888,9187577560622870315190),(890,1896081971361808440),(891,1026919683100868776),(892,1771076599854733148177),(895,1441184320109936669),(896,16174915760),(898,3416445),(899,4169450593402606714912),(900,1121530461929537689),(902,85771570913311),(904,282270278373146871828672757766),(909,4464359791308229099552),(911,1116976278793887833),(920,684627416971264024),(935,1035945575999725773),(939,247725469376651278),(948,133605831123122),(964,819735405792378934),(966,837749804301860922),(969,8892357580805170086086),(970,1445708812001738769),(971,98967590600828),(973,1008886590141939808),(975,23879015370781403396653070),(977,1085496168627699916),(979,15089999657227509891106),(981,12322933991431280402446),(983,1292663392767180848),(985,1364652816010436640),(989,26297162157928485549760526),(1001,1058460275534078091),(1006,1035941176475836487),(1024,9187406391946964574286),(1031,1008918480274292890),(1032,100952906554882888905129998),(1033,11142914397691440136234),(1035,31133418919791602167963673),(1036,123155906756641),(1038,8486204914619946098710),(1041,1080987069696835665),(1064,1982698),(1073,133605160050886),(1074,4868332949771883721548032964214798),(1075,13429788191944845393964),(1076,12322934001327489499206),(1077,196819561537603),(1078,196819561537571),(1079,15302598865),(1080,113813011112078),(1081,202317723664464),(1082,1360149212691685393),(1083,3383655),(1084,2941249),(1085,2629919),(1086,86749282697125946347356192),(1087,26599578080260235488075790),(1088,9150621011627119288416),(1089,4464580488031405129753),(1090,770202407363797126),(1091,11806844034466842263584),(1092,11806997184344849236000),(1093,2941215),(1094,2066251526631850164238),(1095,3449209),(1096,4464621029226359226400),(1097,16107143217),(1098,3579064684661128249358),(1099,1094503917638443206),(1100,3383599),(1101,2914918868503589281814),(1102,4464634536726706454560),(1103,86445059002895917297958926),(1104,8265105217604838694970),(1105,2892063),(1106,1589788262728384526),(1107,131957167767759),(1108,1589839391696879645),(1109,36573843430029008950460454),(1110,8855148803293056737310),(1111,436897546393485344),(1112,1080993118353481932),(1113,3481959),(1114,972895730972352647),(1115,12281397278),(1116,8412692695292820635790),(1117,1508768004556062768),(1118,1026937277300465809),(1119,1360143716006101034),(1120,8744526868602383892494),(1121,175929444204576),(1122,6493907013966452818001),(1123,8412683683694915035271),(1124,123155906691105),(1125,15436562534),(1126,1094477525801844870),(1127,1396182408629731366),(1128,113262181203983),(1129,36574286196933771651383344),(1130,72846267160992591470190726),(1131,1771076599854733148174),(1132,10551974489564368805902),(1133,102266997989522),(1134,9187491977384999256209),(1135,5050916743696431468205068545892497),(1136,2213825479221526577166),(1137,1013424278857834649),(1138,1085491219751624864),(1139,1121523865665069209),(1140,12617969311017995788313),(1141,3514721),(1142,508960089508872224),(1143,176478126473248),(1144,3481935),(1145,1085491219751575712),(1146,12618009843414642122777),(1147,157786428801056),(1148,86322065752122),(1149,4766935778193287541307972288364679),(1150,80273610948732),(1151,1026944424327389391),(1152,1040449725382910154),(1153,508937546768842766),(1154,3383607),(1155,36574286156372784414244886),(1156,4464634531777025081376),(1157,11843201539279130247199),(1158,2029358041783033077782),(1159,1292563883072307222),(1160,23878351220444054044270614),(1161,2810143),(1162,26599578080260235488083990),(1163,3088727),(1164,2547999),(1165,151046518514938761147261861910),(1166,1292563332980850710),(1167,2810191),(1168,806238351946498182),(1169,9150593984536427307062),(1170,1589819052812550214),(1171,3514655),(1172,1117015865104793657),(1173,118761685434515),(1174,1094504467595583658),(1175,270242368471695374),(1176,3383631),(1177,34155733468823776722681870),(1178,3579028681705249832974),(1179,1121524408642306150),(1180,15705161806),(1181,4908907689728908343665829107286130),(1182,8634112172072002486443),(1183,8855364996965891448886),(1184,8412728725739174199456),(1185,10469482555),(1186,128653330300989),(1187,13208413754460270542886),(1188,1771058585456223633422),(1189,72846340956976084891861126),(1190,85772108693537),(1191,108505704541429080116363312),(1192,8486340030308973068315),(1193,132505715474608),(1194,3481969),(1195,1914091971019407408),(1196,129206173802669),(1197,131957301846188),(1198,1040445877024571527),(1199,175925618802705),(1200,13557252179),(1201,10335445067),(1202,65288783476248604570755208),(1203,1053957775351300234),(1204,101716705247376),(1205,68916704763853643288092822),(1206,1026938926702100680),(1207,968387732895285383),(1208,113812742193233),(1209,130307833036972),(1210,2029367051181713702926),(1212,1693488165703065656),(1213,13872496542762679066649),(1214,270242368740130830),(1215,1008893738108371040),(1217,136349642858551),(1218,972895731106103367),(1219,1085492868750647503),(1220,13872496542762075086873),(1221,1612345298024710199),(1222,1085497268072161425),(1223,65289853522512868277403784),(1224,129206509420686),(1225,129207784038539),(1228,118211057508499),(1229,4169211886127802425366),(1230,2213861520664204410902),(1231,132506722107441),(1232,1693488158186602552),(1233,108208048433055081740124230),(1234,125359426773199),(1235,129206710821018),(1236,16107307057),(1238,123155906789409),(1239,972895730905194646),(1240,1013428127551529110),(1241,133605092835482),(1242,3449191),(1243,1040449725315760270),(1244,125359426838743),(1245,1026938926634991766),(1246,968388282987135177),(1247,1053965465220816927),(1248,968389382498336903),(1249,1121521666642092236),(1250,616567590700050082071458734262),(1251,931005871798895159290219675704),(1252,15302664392),(1253,1013428677374107791),(1254,9187577558973267247304),(1255,1085491219147604166),(1256,34155069322960886986653713),(1257,118761685950614),(1258,1085496168627863760),(1259,1121529363693240532),(1261,127248408177052279909048358),(1262,1035911480870232088),(1263,1035914782559707169),(1264,133605160050838),(1265,16309305557),(1266,129206576603334),(1267,1585320400987095065),(1268,12322934001327489499150),(1269,118211594494102),(1270,2066283061725987340310),(1271,819734300642762767),(1272,131957167767754),(1273,157786428866592),(1274,14094540954),(1275,10551929440923711389721),(1276,127007620407462),(1277,16926990841650492131688462),(1278,1441220603993653277),(1279,62871485144761566481203340),(1280,1121528813870252208),(1281,29319698144468883111936022),(1283,8670987641968527491206),(1284,29319698112917294823981070),(1285,10551803340134145040406),(1286,1040449725517127830),(1287,114363102093451),(1288,16926990841650492131721238),(1289,26599578134303431016497166),(1290,26599578080272879938953242),(1291,118761685926023),(1293,114363102478471),(1294,968389382498762887),(1295,563003285641297949),(1296,8486475169637500305608),(1297,16175112400),(1299,117570471193471488694116358),(1300,10551929453568162258970),(1302,13208413754460270772294),(1303,5829828728713110102049),(1304,1121523315976634537),(1305,9187577560622870356153),(1306,927841589400092687),(1307,1121529913046130869),(1308,73450914556265487358607560),(1309,12618117929806504124441),(1310,1121530463808970968),(1311,8671005660219488985293),(1313,1612413468148555846),(1314,3579060207452397182998),(1315,1117026313418997970),(1316,75264118786712700272099528),(1317,3579028681705518268430),(1318,34155069304946488477171729),(1319,115462278439051),(1320,11437373169657520209951),(1321,1040450275608510671),(1322,297137347494716231541116469282),(1323,1441214006856777753),(1324,8966198612941531087050),(1325,118211594018951),(1326,118761685827607),(1329,127243907144476693860114454),(1330,86749319824808420141432857),(1331,972895731106177177),(1332,8966203116541158547657),(1333,9187573052624927908041),(1334,132506990485703),(1335,132506990485680),(1336,2908499),(1337,74962366992199753001500882),(1338,1094504467595583690),(1340,103375628089503363965288518),(1341,1094503917638443079),(1342,132506923581645),(1343,12987016787981637378080),(1344,16241279009),(1345,176478126538784),(1346,4464548962834349228064),(1347,1094492920508293259),(1348,114363102224523),(1349,1504313881341321230),(1350,1441220608087490592),(1351,127008761258150),(1352,26296350438138848754270239),(1353,130307833028779),(1354,118211593429015),(1355,1040450275608019079),(1356,3579028655864109285398),(1357,63475173277808086433841299),(1358,12618036865563303231567),(1359,8855495625551522644155),(1360,13577366650333038239821),(1361,1085496168560664777),(1362,15302459549),(1363,1040450275608092807),(1364,55497419007051623021921723318199173186),(1365,1044962122311057576),(1366,1085496717980852429),(1367,1085492868750647441),(1368,1121521666105204940),(1369,1040450275608289415),(1370,8560329705974532849870),(1371,1121521666105114777),(1372,1121529363693338840),(1373,9187568552323835527384),(1374,1121529364297220297),(1375,53199119357155448965939336),(1376,136904500322521),(1377,247724370334834713),(1379,75263602025646816876478609),(1380,97318256050320),(1381,1085481323207401670),(1382,132506721067057),(1383,133605092581515),(1384,16644915320),(1385,11843318655411645177888),(1386,932325396946477086),(1387,1026935627563204762),(1389,13097638680886774136866),(1391,133053390503966),(1392,8486479672687237652682),(1393,1058470170803519626),(1394,75264524628593670587252920),(1395,1589832798117167152),(1396,1117026308049682566),(1397,1121528814205788361),(1398,1040445877025063113),(1399,10551929453568162258958),(1400,66526963531801),(1401,134156727894231),(1402,125358889853128),(1403,1917111),(1404,4464621029226359029785),(1405,1121529913046376658),(1406,133604220297363),(1407,12987052816778589241376),(1408,9187564043225576104141),(1409,1058460275534569670),(1410,75264524655621865488376012),(1411,1085485721589465289),(1412,9187573055923731357912),(1413,1008892086759727135),(1415,1085495067505270953),(1416,1117015867454570701),(1417,8523368657784717525126),(1418,1121523315305160857),(1419,1067478470241165512),(1421,8966090515553747280019),(1422,1089995918286594247),(1423,1094493471136932041),(1425,1544765462204956694),(1426,132506722107597),(1427,134706416525481),(1429,116009685147786),(1430,972895730904776839),(1431,2150183023526277184971203076702218),(1432,14094123083),(1433,136351656902713),(1434,237501021814816),(1435,1094503917571096746),(1436,8412683685340961161351),(1437,1441220603456782365),(1438,1085496167016825004),(1439,129206576603278),(1440,102266796220470),(1441,15704965174),(1443,102266662387880),(1445,123615100291544634567647238),(1446,1441220608355901472),(1447,1747451634491203618),(1448,125359426699421),(1449,1819509228529131554),(1450,819754099772031030),(1451,133605831155925),(1454,1094503917571219669),(1455,7637771781922016583734),(1456,16107651184),(1457,601709892008019875145216278732),(1458,73450582312183234219262006),(1460,62871780391747587306209334),(1462,8265118744350733107257),(1463,1008893188419747873),(1464,7933036814230610911367),(1465,968388282986668167),(1466,972895730300936330),(1467,571996609764109550677863374870),(1468,98416425255046),(1469,8966135548799832473746),(1470,963870386419859479),(1471,133605831139506),(1472,1950076232918024206),(1473,8966135551548611543186),(1474,1026940026146586778),(1475,1040455772025569414),(1476,17833426870879088896253966),(1477,968391031765778567),(1478,8892339564757392293904),(1479,1008921229388415025),(1480,1026938926634582166),(1481,1040455773166624934),(1482,1026934528051200142),(1483,73450766964290252902662348),(1484,8523413693780991590534),(1485,129207784562858),(1487,11031603344631304355874),(1488,133055940870240),(1489,1445686270402904102),(1490,129207784546474),(1491,131957301805245),(1492,127008760782983),(1493,8523422700980447428758),(1494,1040450275608436886),(1495,133055269986450),(1496,133605830647955),(1497,1035951071812124711),(1498,1117026313418735794),(1499,270246767189344270),(1500,8412728726288862544029),(1501,1049465171377447046),(1502,1121528814205796553),(1503,13825949774),(1504,837756402579759239),(1505,12483428368),(1506,113260302041103),(1507,12322888959833724805134),(1508,13577312602188029493265),(1509,12617969311018801094687),(1510,4169428061658695278614),(1511,708163969013848120569928867862),(1512,15033909344),(1514,1085496717980573866),(1515,26296202859679909463449614),(1516,202317723697256),(1517,1058471270650429582),(1518,1089970077414260850),(1519,927820696397815889),(1520,810742502202261534),(1521,130307833077932),(1522,1085496168627437740),(1523,73450914551752541345202310),(1524,1094503917571063974),(1525,1094503917638443174),(1528,8892375604000980631728),(1529,73450730012249808406995078),(1530,7600878270131204579382),(1531,65289927304997658451706002),(1532,1026944424327389329),(1533,13208337187767973437495),(1534,16175112368),(1535,1035941172315086919),(1536,1585329197751590944),(1537,123708481191966),(1538,133605830893749),(1539,13577348635934797389872),(1540,1657391190910009447),(1541,1085494518957547689),(1542,8892141388778314014750),(1545,1121528814205984944),(1546,136351925076083),(1547,1121528812594897041),(1548,9187505471138766872729),(1549,1094503917571219657),(1550,31133049948876931300982798),(1551,9150666051479267508390),(1552,1117019159747502185),(1554,1080993118353195178),(1555,8671005660219421343883),(1556,1053967120931905690),(1557,124806650757288),(1558,69823878775441777262977166),(1559,133605160050823),(1560,123615100178952994481725446),(1561,1400667318371532822),(1562,129206710657163),(1563,12618036865013211848726),(1564,5829869268256850755614),(1565,13208413754460270772262),(1566,8486430102296889712670),(1567,127004197232670),(1568,810742502202212376),(1569,1053944579467083944),(1570,1288077327485624345),(1571,1035941176207327271),(1572,15772459210),(1573,1089984369185931279),(1574,15704998003),(1575,963870386016215063),(1576,1008905284121591904),(1577,7896044219949998620695),(1578,55617266144289887205113992),(1579,1035926881885814886),(1580,31131869213115185679745038),(1581,1117019163639873575),(1583,1094500068206264470),(1584,133606300901577),(1585,133605092892873),(1586,4169401053255070638102),(1587,1504245711217672223),(1588,12322888959833657655327),(1589,11437373169657520111647),(1590,411077715929231053555777610326019267510278),(1591,175929444237344),(1592,270246216292581401),(1593,968367938397724810),(1594,1008919572671356943),(1595,2914801757321091604502),(1596,9150593984536695742522),(1597,30788406132753),(1598,16711983320),(1599,131953811923116),(1600,1026944424662507673),(1601,65289927304997659861041304),(1602,1288047087694594065),(1604,14362820694),(1607,91284894117785883143143462),(1610,1040445877024596103),(1611,1040450275608486038),(1612,129206576603271),(1614,1121530463808970936),(1615,72846304049984285953097870),(1616,1085496716705767594),(1618,132506923409578),(1619,14362001441),(1620,1657386792259280913),(1621,166035852754982),(1622,1585329197751205905),(1623,1932106369058734097),(1624,7890565457472276351061644189843471),(1625,15237276345301798739990),(1626,1292566082095407129),(1627,68916594069878398591811719),(1628,9187564041576979701936),(1629,9187505493131415617696),(1630,9187505493131415257245),(1632,8671010164919097753807),(1633,1085495068646301872),(1634,1771076599854733115406),(1636,129206173704365),(1638,72845455256526777952116878),(1639,1121530463271854264),(1640,12323352861934378295370),(1641,1441218405239021600),(1642,10588822942266880737311),(1645,1982650),(1647,1771058585456223633425),(1650,188030850195478),(1651,26296202859679909463449626),(1652,62870046285209169762017416),(1653,113260167282749),(1654,13208332681419566997559),(1655,1602473784304346536324238242103311),(1656,1121515067961442473),(1657,1360107979998871563),(1658,1585333595798167584),(1659,118761685377159),(1660,1085495067505139857),(1661,1121528812259319953),(1663,15704768542),(1664,1080993112984207494),(1665,1085496717980688557),(1666,10201489432),(1667,16241590296),(1668,1288072926284996630),(1669,10551929466762301792281),(1670,98967590600819),(1671,1121530462130839705),(1672,8855256872091256086551),(1673,8892357563211104788625),(1674,355817358729936913),(1675,15238032978630190686263),(1676,1292601816290426909),(1677,4464548962834349219872),(1678,4316911943906366947368),(1679,74962256293718157952106630),(1680,1121528813870317752),(1681,29319661111355401872654367),(1683,128652659474566),(1685,8892389092256384262289),(1686,85771571437601),(1687,1121529912375025817),(1688,16108044400),(1689,13872496536165609562167),(1690,1598832846787977250),(1691,1117005969499996217),(1692,833228059980718112),(1693,9187311809207024689182),(1694,927827291655487521),(1695,65288783422209257534333078),(1696,1026919682966642856),(1698,128655343992862),(1699,927843788423381007),(1700,1523819),(1701,1008893188419584033),(1702,711654511353274393),(1703,10551974491763392094230),(1705,1982523),(1706,1008923972597653593),(1707,1090003616747274445),(1708,9150422813660022513722),(1709,8855121755855695503393),(1710,86871619936289),(1711,1058460275534209183),(1712,75264524642109967430238414),(1713,8855473044873370263623),(1714,8892393622247847886992),(1715,8966198612939584725146),(1716,1917114),(1717,1117026313419038930),(1718,16645005492),(1719,1058470170803527819),(1720,8929151952371149709393),(1721,16643981371),(1722,16644522104),(1723,34155733468823776722681887),(1724,13825368142),(1725,75264524655613069126918348),(1726,16242098315),(1727,534854175943384603354314457224),(1728,14362239062),(1729,7896044216647773003834),(1730,1094492917622554763),(1731,435805674616520401644369838214),(1732,1099011915513651410),(1733,8560262142083443261511),(1734,128654740119690),(1735,1058470171273437386),(1736,100949475365900790123339790),(1737,16107069552),(1738,16643981427),(1740,1094498418939207840),(1741,73450730070807053285834952),(1742,770200758566076550),(1743,648586521364127759),(1744,1982647),(1745,837753100084658209),(1746,1008919575892967457),(1747,86871888822305),(1748,616566986015657720641381187614),(1749,132506923409581),(1750,4169401053256614141977),(1754,132506990739661),(1755,16926990787607296603275286),(1756,8855364983771751915550),(1757,175929444237368),(1758,11807033199947459985440),(1759,85770228736031),(1760,1080963976328511545),(1761,1035927979517337616),(1763,842270997188419627),(1764,10551893424771143295001),(1765,1932106369059119136),(1767,1080990366620844071),(1769,1013428676904345745),(1770,23878351220444054044270617),(1771,86871888756769),(1772,1117015863494377505),(1773,1008906382692761633),(1774,1121528814205796521),(1775,157787502379040),(1776,1771076599854733115409),(1778,1085496716772851885),(1779,12416606363),(1780,1013398437515722768),(1783,31132754688364717290020886),(1785,1288047087694561297),(1786,1040449725382910157),(1787,123314123386405014953541657),(1789,936862535235281035),(1790,1085491219214500000),(1791,1504246261309030431),(1792,10588940058398791647246),(1793,436893148078538784),(1795,720663362091008142),(1796,133053457252406),(1797,1441220607818858525),(1798,1585333595797717017),(1799,1012731670813146644380528164896),(1800,215419400557778545337688121373),(1801,1657386792527724561),(1802,1288077324264357913),(1803,1288072926217846806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25224bbc16d0d61 0x5ac4bb49818522 0x26565d188c292ef 0x33d24cbc6bd1801) (w 0x23402649ab8d7a 0x2816150880493b3 0x1d0c00d838712d5 0x1f1407680f3020a)) (q (w 0x289654983309433 0xd5a515c08d0ddd 0x142c1384a418ce2 0x297e22185aa84e3) (w 0x38216acdfb05a9 0x18dc68440e18e1a 0x20ba530c4730d5a 0x26fe4df85eb0362))) (q (q (w 0x46a53bc36f1971 0x6a435d411b8016 0x155e5fe85568d77 0x2752039c1f900e5) (w 0x31f455c49d59446 0x2a4e0bf8bce9447 0x8b255cc1a31711 0x2416a422d8a02)) (q (w 0x1161b6804485ab 0x19b246fc1d111bd 0x774707466d98fa 0x286641b8a18958b) (w 0x16da341c1b10d05 0x25c1fd435386a6 0x171c01840978846 0x16de1b786248063)))) (q (q (q (w 0x2862022c4310089 0x6ec3ca462586d6 0x369c14a870c8377 0x214432184d91392) (w 0x35a41a68cff137e 0xa542e187228f2b 0x20dc26689c90c4a 0x5243e28c710e86)) (q (w 0x28662588c2e8c4b 0x12ee03d828f0975 0x18b46178a290035 0xd6445786710912) (w 0x1e403588c495b3 0x23ac0c4817509da 0x19cc33c862d0c56 0x32c40c4406b8ce2))) (q (q (w 0xe741eb8686918b 0x5d427584ed08b6 0x18b431586b302e6 0x7c45a788c50c5e) (w 0xa2c035835705e2 0xec56c82870512 0x189441384bb0e46 0x1d0c3f888350f42)) (q (w 0x58c3af834118e2 0x13e2035c1490f8a 0x11245bf84870722 0x28a40c3801b01da) (w 0x5ce3ca8af710a2 0x21520bac4b7185d 0x1e5457b885100d6 0x35a40b6816b1a4e))))) (q (q (q (q (w 0x13e426685ae80d7 0x12f45f243d790a2 0xa3c44989370e56 0xa1c1eb850f0522) (w 0x214403585eb15ee 0x2344ae880c88b7 0x10042aa88d700f2 0x25542f5858910fa)) (q (w 0xe8453c46258c66 0x189429b83650736 0x16542878d211a62 0x5ac693814910a2) (w 0x171c31886a702da 0x1b4c31e869f05de 0xd6419e83390c72 0x21046b481630eca))) (q (q (w 0x19c41ad82f70f62 0x20ba19ec5eb0c5a 0xcf424484c309d6 0x5d400d845b07ae) (w 0x5cc31686b30f2a 0x2bdc03585eb0f9a 0x35a40b6816b1a4e 0xd6a19ec8510292)) (q (w 0xcf43a582f908b6 0x5cc31686710f2a 0x2bdc03585eb0f9a 0x35a40b6816b1a4e) (w 0x12244d0433d8292 0xd962248c2f0b56 0x125c28882910459 0x11640678bcb08ee)))) (q (q (q (w 0x18f432d86ed0552 0x4146358ce7044a 0x99c19c83650036 0x218417d835b06ae) (w 0x183c3538671067a 0x5cc318862d111e 0x1d943e687b11082 0x165457b806b0bd6)) (q (w 0x52418d879510a2 0x5b40b58d2702c6 0x34742e9406b9ad2 0x7fc12d417388e6) (w 0x134c23480670b8a 0x21442d584fd0662 0x75c25c42259ad2 0xbec4218c7b0e56))) (q (q (w 0x1d2a19ec10504cf 0x12246aa833d1476 0x1d2a19ec46d1796 0x12246aa849904ce) (w 0xb02133c10508da 0x31ac52885d3003e 0x2bbc13382fb009e 0x18dc33486f31452)) (q (w 0x110c19e86ad0d4a 0x16544308225086a 0x35a418d879510a2 0x1fe457b8b4300d6) (w 0x99e1dc8868844b 0x87c01482b90e55 0xe0444985251bc2 0x36344b38c1303f2)))))) (q (q (q (q (q (w 0xca40338a2504b6 0x35a40828795048e 0x27d41b9854109a6 0x16ec57b8b4300d6) (w 0x16bc27c88430b56 0x2032014c851044a 0x238403c808d0572 0x170c395898d1126)) (q (w 0xa4198833306ce 0x27d427c85bb06e6 0x1ac3ca85af0b56 0x210c57b8b43020a) (w 0xa66b48851044a 0xa1c4498aaf1401 0x2343dd88e117fe 0x19e4218105101a))) (q (q (w 0xa8464a80911a4d 0xdd423b425b917a 0x1e435282b987fa 0x224c63788e10ce2) (w 0x96c3a78b051a62 0x170c3958067117a 0x19e421810508da 0x2e5439583bd196d)) (q (w 0x7d4377807900f6 0x213449e820f04a2 0x3782128c2471086 0x2abc59e42c1851e) (w 0x210c1438893182e 0x203412d8250867b 0x1cac19e8cc5011a 0xccc19882470582)))) (q (q (q (w 0x10d4227844300ce 0x214442182250052 0x1ac2368d690f2a 0xa657b8b43020a) (w 0x1d3c693838306e5 0x22f412d8a8907fa 0x331403c808d100a 0x110c2278837048e)) (q (w 0x22f415c406790a2 0x23433888050d4a 0xccc470835900f2 0x10d422180670662) (w 0x11b46b4879510a2 0x2bdc5a1810500d6 0x19e01485eb106e 0x20dc03c808d1409))) (q (q (w 0x23846e38cc4844b 0x11a411284f884a3 0x214403385ab0b5e 0x2d0c035810504a2) (w 0x17ac3ca8d6915ee 0x12f45f140678052 0x14d2112cc131402 0x5cc36c85d1092e)) (q (w 0x31ac5288ac50bee 0x89442982fb06ae 0x35a418d88510a1e 0x17ac41a8b43020a) (w 0x1a9c307888f1a62 0x89631686710c62 0x214c402874f15c9 0xbbc17d83790912))))) (q (q (q (q (w 0x2abc63587bb1796 0x16bc4f1820f086a 0x1a9c11284f9108a 0x21440c586310c1e) (w 0x2d0c082846d0f2a 0xa2c143883715ee 0x19c1488d310512 0x25ca112c0290bd6)) (q (w 0xfec1de8a2504ee 0x23440284250ae2 0xa44698822500f2 0x1ac6b48067050e) (w 0x1c8a033c0290bd6 0xa42f580670582 0x1e5457b8b43020a 0xcc419985c2844b))) (q (q (w 0x19c3918225048e 0x2d0c082806b1ad2 0xa601485eb15ee 0x214c4c1889d104d) (w 0x122425a8ab1094e 0x1ac4fa8469172e 0x13e43218b430f2a 0x11242d585b116fe)) (q (w 0x214457b80290036 0x260c44e882e80cf 0x12d455884a710c2 0x27d42348b970912) (w 0x190c5a1879500d6 0x16ac2d88b7f09f2 0x2bdc014801b0892 0xa603385eb10a2)))) (q (q (q (w 0x35a4014834d19fd 0x19e17c889c8053 0x220a035c4931505 0x2272112c20f0a56) (w 0x38040c542518926 0x9de17d876a84b7 0x1dd215cc2890459 0x41461b433d950a)) (q (w 0x13c00f871086cb 0x28a46358a510672 0x18dc334835715de 0x22f45b9401f8cf6) (w 0x246168b7486cf 0x2e645c98ba90716 0x21c458b83fa8737 0x1dec61e894687af))) (q (q (w 0x11663b987830efe 0x226a22dcd9f0f09 0x18456b44b986f2 0x1f7428944bd80ba) (w 0x368c3ea44fd90ee 0x15c62dd85a68a23 0x169e3ba8e0d0f05 0x1f8a312c9df1049)) (q (w 0x1b8a31cc735060a 0xad42d7463d8c2a 0xaf4388444d889a 0x92e125877e8cb7) (w 0x1e0a369c0bf16f5 0xb4c3da427784ee 0x1f1c17d885885a7 0xd6465786788dc7))))))) (q (q (q (q (q (q (w 0x31d43ba46ed8532 0x1dfc04688068f2b 0x1d4c1a087e4900b 0xad42d548279286) (w 0x2ebc2694853889e 0x23164d289e490fb 0x15a23d7c7af0ac9 0xb8a138c56104e2)) (q (w 0xd3c46448d79866 0x250e6b18806927b 0x251e3e181050ef5 0x2d1a4b3c0f91489) (w 0x2ef411d89738aea 0x270c0978a770bca 0x35a42a2836f06d6 0x26865a087cc931b))) (q (q (w 0xfb434a89b519da 0x380c4648da5069e 0x318c64487dd17a2 0x16341dc88cb0802) (w 0x332449684f315d6 0x350414d8bd504ea 0x336c177823b168e 0xa1c6b4854506de)) (q (w 0xfc453d88ca8d2b 0x1acc498807f178e 0x2f7c40689df89da 0x28163958d6919b6) (w 0x261c2c986950bc9 0x15141b7836d0756 0x1a544a54a259ad2 0x285c535858308fa)))) (q (q (q (w 0xdac66d84491562 0x35a42a2836f06da 0x10c467c8b469297 0x28ee2a2836d182e) (w 0x1c543e8840b13bd 0x35a466d8a050bda 0xc544b98a6e93bf 0x19455b85e50d2a)) (q (w 0x28944a58c8913be 0x35a42a2836f06d6 0x1a564c68a3b17a2 0x17b44068ced0f99) (w 0x22cc35984eb0a22 0x10d423886a90d4a 0x32242d584f30fba 0xb3460288cb17a2))) (q (q (w 0x12fc25983ab0616 0x177c5198489098a 0x35a434a85bd0bba 0x138a185ccdb0a8a) (w 0x2a944378465164a 0x16f42ee86959392 0x2bd4664494b8406 0x155c11d8b470402)) (q (w 0x336c6b4894b0bbe 0x8ec28686948477 0x138c1f38db48477 0x17744e48aa50b76) (w 0x8ee66d823b18fa 0x16f41b98dab168d 0x14246b48cdb0b76 0xd6a286c23b0a8e))))) (q (q (q (q (w 0x66c27e819d0ce2 0x494031805f1912 0xa7c1a88429159e 0x13cc18782591832) (w 0x36ac53e8ca5050e 0x232c2a385290e02 0x35a411d85090a76 0x496177830b19b6)) (q (w 0x17b40ce895f0e29 0xc5c0238cd1027e 0xb3417382ef1a26 0x11e46d800b05ca) (w 0xc3e27683ed1a79 0xc3c20080470b21 0x19c435986cd0d32 0x1f7427e83b90a26))) (q (q (w 0x15d400d89a7101e 0x236c37b848101b6 0x13cc17382cd05ca 0x110c2358afb0b56) (w 0x14a42f0812506e6 0x14ec4658aa50a8e 0x8ec28489c917a2 0xc2c66d8d690a1a)) (q (w 0x232c3ee86e4808f 0x18c4fa84351912 0x13cc12c8a89159e 0xdcc6648a7d194a) (w 0x11942ab8af510de 0x142429d80470912 0x336c6b4823b0a52 0x356c27440478616)))) (q (q (q (w 0x11244dd412589d6 0x1d640dc871c8477 0x17b46c142cd9a5a 0x13ac41181d10e96) (w 0x32240ce84ed13ce 0x1d2c2f6873485cb 0xc3e0e189e68617 0xee43e388690f71)) (q (w 0x1a040ac84d3069e 0x11d423880f5086a 0x1acc49886a511ea 0x139424a84e3061e) (w 0x1f741b6836b008e 0xe9c6b483ad13ca 0x336c2a08c611912 0x10d4369430f8616))) (q (q (w 0x336c2ca847707ca 0xc5c1e88a42862f 0x1a0218bc6850d0e 0xf946e980cd1452) (w 0x19fc206869d0e2a 0xf4431b86991552 0x81428986cf0d9a 0x1f7c3e883170d86)) (q (w 0x352466d85950fae 0x33623b89a10732 0x67c2068de90d01 0xf4431b86991552) (w 0x81428986cf0d9a 0x20343b283170d86 0x3342f6884110b6 0x16546728475091e)))))) (q (q (q (q (q (w 0x6741cc8d4919b6 0x33664489a101f2 0x27c415184cb0b5d 0x1b1430682f305be) (w 0x13cc27f8205041a 0x22cc43685130a2e 0x33435686a90cd2 0x336c2ca89a101f2)) (q (w 0x32246a48d69008e 0xd3c34040cd89b2 0x1ab431b8a93033f 0x35a41d383ad13ca) (w 0x1884180812c85e7 0x2a4c0508631006e 0x30c1a7868103b2 0x183430c868507ca))) (q (q (w 0x82c10886c30d8a 0x144c28b84ff040a 0x352466d859510da 0x11dc0ce830b0732) (w 0x15745e48bc2806f 0x2a4c34081cf1352 0x19ec31b86df1112 0xbcc01b86cf10ee)) (q (w 0x27943ee88cb0a52 0x15046308c89074e 0x152c2de8b4704ba 0xeb41d884f1033a) (w 0x67a01bccdb1ad2 0x33401b80c381ea 0xc3c5e884d909e2 0xec429480470616)))) (q (q (q (w 0xeb44f287dd1196 0x318464483a71ad2 0x16f45a3825d0a82 0xde2a58cdb199e) (w 0x6243d583270e29 0x1a64444855d1026 0x1b3433d86150c6e 0x2f1434089a90d9e)) (q (w 0x4b622a84a4819b 0x3b4179847708ea 0x1b0c07586a10286 0x144c27982050b72) (w 0xa540e6819d019a 0x171c27284d909e2 0xdb46a480470b2a 0xed41d885290732))) (q (q (w 0xeb44f287dd1196 0x15046308c89074e 0x333c01b81290b7a 0x13b2066ccdb1ad2) (w 0x208c46489a90cb2 0x7d41e4856681d7 0x2f408982751a82 0x3ac0e88075028a)) (q (w 0x144c27984ff0b72 0x3ae1b7886b10da 0x11d42738bc7035d 0xb940a280ed0316) (w 0x18dc34c86ab11d6 0x234407586cf0d9a 0x2d1c6448d690d02 0x334271834f17a2))))) (q (q (q (q (w 0x14a41b6836b008e 0x232c2a583b50762 0x35a41d689e50fba 0x15046308c89074e) (w 0xdc6678cdb0b7a 0x3ae4b08476819b 0x1b340fa86ab0792 0x145c06880ed021e)) (q (w 0x5641078147028a 0xdac47184e3038e 0xf441b440d186da 0x17b4420885b101a) (w 0x1a7c351865f0552 0xb8c15e80cf07ca 0x1154367866918d6 0x1b34355847708ea))) (q (q (w 0xa9416f40cf820a 0x203418b81f105e2 0x11544d085ed10b6 0x2f420a1c47708ea) (w 0x2aa438a8409052a 0x1f7c3e88aa11952 0xe646a481430fca 0x50e23b847508aa)) (q (w 0x51e42085ed0fad 0x19a434c820d0285 0x1b3c36680cf0dbe 0x1b0c102851309fa) (w 0x216c40680cf862e 0x352466d85950f62 0x11544658399028e 0x4143ee847708ea)))) (q (q (q (w 0x33c3e841439342 0x50c2f6878b0fbe 0x11dc672847508aa 0x51c6a48cdb0b2a) (w 0x4143ee88cb0732 0x34a067cc891342 0x132c5bd85af01ae 0x22cc28984f304e2)) (q (w 0x34434080cf0d52 0x97401b80cd1342 0x1f7466785bd168e 0x318446589e51912) (w 0xeb41d383b50a96 0x336c29483b10a82 0x232a01bcd69008e 0x35a427984f70a26))) (q (q (w 0x33e0e1830a819b 0x1f7464484b310c5 0x35a466d8375112e 0x34e1e48a8681a3) (w 0x2d820a1c0370bc9 0x2f4464489670812 0x131425f84b30616 0xdc06880470286)) (q (w 0x30c23a4143977e 0xc2c64486b30d4a 0x122426284b3024a 0x3440238bd10bca) (w 0x50c4d08bbf006e 0x4964e185e48187 0x49406183ab0bc9 0x35a41b5836f006e)))))))) (q (q (q (q (q (q (q (w 0xd3c0b78564806f 0x7ec0fc82b70afa 0x178c2d5854d01b6 0xdcc407844308d2) (w 0x27c42838aa509ee 0x367424040c38786 0x286c54484491366 0xf9c1f08a3f0aca)) (q (w 0xf0c4f884f70186 0x1a040d288948187 0x5245078d0102ca 0x286c03c84b71366) (w 0x1224437822315c2 0x141c27b8aa50186 0x11c66d83c313e2 0x30e5e880371ad2))) (q (q (w 0x2d8420488930669 0x17b43b28bbf17a2 0xdc2f68843154a 0x1f920a1c0c3008e) (w 0x1af433d87531c16 0x2efc5e88b611802 0x1f645528753037a 0x11c5e880c30286)) (q (w 0x10042a740c3806e 0x23ac60084ed101a 0x6f441383570cf2 0x36242d582e71376) (w 0x336c271844308d2 0x1d940238b611ad2 0x30c1778bd1154a 0x176a0a1c8431392)))) (q (q (q (w 0x26cc68080d501b6 0x286c2b28449159e 0x30020b7ca750a9e 0x2efc0de82ef0436) (w 0xf041f383e102de 0x1d945e880c30286 0x35a466d8aa51392 0x17b4421804716c2)) (q (w 0x24c0478d008287 0x56409a80e30336 0x2edc03c8abe826b 0x4d40be833304e6) (w 0x10c03a8291041e 0x1cac3cb89a102b2 0xc5418883130d02 0x67406781b1038a))) (q (q (w 0x2f441778b611ad2 0x17b45b08d3902df 0xb744d0419f97a2 0x1a6c2dc82a30cd2) (w 0x81c43481e50b5e 0xee41e484cb0712 0x2964068889717d6 0x67c465854109ee)) (q (w 0x35a466d8bd109c6 0xdb41b5804716c2 0x2efc0a1803705de 0x336c2a082e8833f) (w 0x67c0a184bf1ad2 0x1fc2068c1c834b 0x374c39581c78522 0x68446e872a83cb))))) (q (q (q (q (w 0x1a0470881f1833a 0x2d844dd8c8903ca 0xdb41b58843008e 0x12fc5df803705de) (w 0x67c26c87650286 0x132c0d288cb0bda 0x644505868083cb 0xfb420084f1033a)) (q (w 0x1764478892701a2 0xb7c2d586650cce 0x336c0f280ed05ce 0x12fc5df803705de) (w 0x67c26c87650286 0x79626583b90bda 0x84618e8cb31481 0x1cac07982950615))) (q (q (w 0x17b40f889d10422 0x84619284bf06da 0x374c39581b91a29 0xc8c18e82110d02) (w 0x11c5b083b903ca 0x12fc5df803705de 0x67c26c87650286 0x63c4d941e58bda)) (q (w 0x322422489bb1b32 0xa4c03f840d183a 0x2d8466d8dd30e56 0xdac2f68843008e) (w 0x50c0cf84bf177e 0x63e0f281a51196 0xdd43ee88631911 0xc2c4138c7083cb)))) (q (q (q (w 0x7c4526872b052a 0x2d840c78681029e 0x1d945df836d008e 0x6940f285ed09b2) (w 0x336c0a1819f097e 0x1cac03f87aa831f 0x1a043388dd31262 0xc2c0da857902be)) (q (w 0x7940c789a10622 0x136425f8765034a 0x2d8466d8bbf033e 0xdc17785ed008e) (w 0x21ec137418f8286 0x6746af8681113e 0x136447f876509e2 0xbbc1b685ed1086))) (q (q (w 0x21c403c83ab006e 0x35a40c783c30286 0x40c20780ac833f 0x13b4275815102a6) (w 0x18b447581890316 0x51c46186710cf2 0xbbc2f687b10ff2 0x23f2056cc8900f2)) (q (w 0x26c04c8345089e 0x5bc056868102b2 0x232c0cf8bd109c6 0xeac4388a59163e) (w 0xdb401b818f0786 0x336c2f6814306d6 0x2b60238b611ad2 0xd1404d844f1a01)))))) (q (q (q (q (q (w 0x7920a1cd690132 0x2f1c1f88c890966 0x102460086b31262 0x336c03c8143177e) (w 0x1f420a8c50f16c2 0x1a4a0a9c8ed0c3e 0x296435980d10772 0x2efc4658c010a82)) (q (w 0x5640a9814302a2 0x35a466d84dd154a 0x2b43ec804716c2 0x54606182ef17a2) (w 0x1f945df88a91801 0x50c0b28d0082a7 0x336c0a980990136 0x13b20a1cb611ad2))) (q (q (w 0x35a459f84011152 0xbbc5e880ad0fca 0x1d4c0a181530186 0x2b40238b6102a2) (w 0x50e06182ef17a2 0x9cc3c6808f157d 0x4fc0be810f0212 0x2d1c021813500ea)) (q (w 0x131418a83130e2a 0x2a940ac80cf038a 0x50c0ce81bd0ea6 0x2b43ec8d69008e) (w 0x279a067c0c317a2 0x4266448c53114a 0x2efc47c8b3104b5 0x336c2248b1f142e)))) (q (q (q (w 0x11244dd80ed0966 0x11c5b08cdb0212 0x2f4406786810362 0x2b43ec8aa509ba) (w 0x189c54c41098616 0x10240418089017e 0x285c5df878d01da 0x112458f80d31376)) (q (w 0x2d846b48cdb0966 0x6c43e7878b008e 0x5c45e880cf0d02 0x2b43ec8aa509ba) (w 0x27dc02780188107 0x1af433d86370c46 0x32246298d8313ce 0x51c18581090106))) (q (q (w 0x6c417787cf0f16 0x30c0678bd10d02 0x32c3034109815a 0xd6c16f833b052e) (w 0x32e33d866906ae 0x13b43e88401167d 0x32c0c341359802 0x41409a86bd0c6e)) (q (w 0x165403c80831912 0x1e2c0a38d6919b6 0x1a040d882ef0fca 0x11c5b080cf17a2) (w 0x97418889a1015a 0x4241898315168e 0x3b411d40838186 0x32e577818b1912))))) (q (q (q (q (w 0x32c31686711185 0x42418889a10106 0x11c5b08cdb09ba 0x1a040d882ef0fb2) (w 0x2b45e880c3019e 0x1f9433889fc8107 0x33c34081b105de 0x20c3a98bd10186)) (q (w 0xf044d94109815a 0x52457780cb1912 0xc4462941438312 0x50c0a8cc5f1342) (w 0x6240c5814901da 0x6c43ec8d6919b6 0x2f4406180cf0d02 0x426084862d015a))) (q (q (w 0x42403c88a90269 0x1a040d880830ea6 0x2f4406182ef019e 0x1f940238b611ad2) (w 0x187c4684083815a 0x542061cd6900f2 0x62c065814901da 0x30c3408cdb0312)) (q (w 0x1f644e484d7006e 0x342061c0ad0106 0x2efc3d58bc90a52 0x1f9468c80c28197) (w 0xdc17784d90ea6 0x2b43ec80831392 0x23fc4e5861e8187 0x19dc4aa80ca819f)))) (q (q (q (w 0x51c6a489fd00de 0xa4c3a987e50f16 0x374c38a8bbf081a 0x1c540678bbf00fe) (w 0x2d846b480c31ba6 0x270c26a84d9008e 0x272401b82ef09ae 0xde05687d90106)) (q (w 0x67446e81b90e29 0x13544e18753006e 0x1f6404184d909ae 0x8045a34037815a) (w 0x1bc2023c20303fa 0x1d92041c5bd146e 0x4fa056c7530bda 0x9c2061c03b0396))) (q (q (w 0x2fd44a340838106 0x30f423984711796 0x1b1c51640cb88e2 0xe7413440cf980e) (w 0x285c61c848081a3 0x261c3578b068213 0x30bc644413586fe 0x32f20a1c4890926)) (q (w 0xa544e4415189be 0x138426f894082a7 0x14ec34a8aba82df 0x14ac45d8bc682fb) (w 0x1de40d1875a831f 0xde408286ca833f 0x14a401a8d8a834b 0x23c465480ab0f56))))))) (q (q (q (q (q (q (w 0xa6420689550c36 0x514168813e806b 0x72e15180288157 0x28520aac49902a9) (w 0xa442c341e59286 0xff40308b1283e3 0x2fca108c8b51202 0x165455e423b8016)) (q (w 0x2144157802884b7 0x16ac6f385e084d3 0x2b5c2dd844308ca 0x9be1e1841d130e) (w 0xdca13ac1b50eb1 0x1e4a152c4650756 0xe2c25a84ab077e 0xd2c01b42d1992e))) (q (q (w 0x52447b818885cb 0xba62248a5a85cf 0x1acc0c5846f09d5 0xfcc34d89310c6e) (w 0xbce21a84d30772 0x6e43a081530e41 0x14da187c833036a 0xeec2c4868f0cfa)) (q (w 0x15b4315895500da 0x19dc03783ef0412 0x1fc49787070ce6 0x1c841a08e0b0bd6) (w 0x2fe442688030732 0xc3c26a89a51392 0x1e7441988310802 0x1b62e382910f86)))) (q (q (q (w 0x1fc3bd8dd30e41 0x1aec3bd4311811a 0x1c840eb81cf0e82 0x6741488311006a) (w 0x6c577877a862f 0x279403c837f1abe 0x1f0c18b8803167e 0x20cc4e184f1033a)) (q (w 0x6241a58950862f 0x21143168317066b 0x382c2f586710cee 0x13c40ce875d109a) (w 0xd163bd88331386 0x15d405889690bc9 0x15145758b3f0b26 0x13c41a288471af6))) (q (q (w 0xd1641989c311fe 0x2cfc1b4c5eb1089 0x64c1a2436f909a 0x23fc278836f00f2) (w 0x135c4e189c909aa 0x1dea0c9c4d91066 0xc5c39081cf066a 0x19dc422862d006a)) (q (w 0x67470585eb0ce2 0xc443ae884d09e2 0x22da01ac8331386 0x18b440a8d0b0bda) (w 0x275c338874118c6 0x1b41d68e0b11ce 0x213426a8035061e 0x64c40184d90eba))))) (q (q (q (q (w 0x20cc4e484d71386 0x17f42b58bbc806b 0x16c41ab86730e0a 0x6742f285dd05de) (w 0x211c09788f30a8a 0x1d744e18341006a 0x136426b89c9109a 0x23042b440359066)) (q (w 0x306c1b9406d8ac2 0x43c0cd419396ba 0x2a945e0430f8126 0x132188c36d17b6) (w 0x4fa18bc28f00f6 0xd043ae433588ba 0x20400c4345909a 0xeae1a7881886df))) (q (q (w 0x2dc21d8c44910a1 0xe3446388bd07be 0xd3c085803b012a 0xf460898b8b033a) (w 0x4fa184c30918a9 0x2d445e80e708ca 0xe0c26343df80ea 0xfc186803301ce)) (q (w 0xc241ef800d042e 0xf441a789ad0216 0x67449e80950076 0x132019c11305ca) (w 0xc840ef87d70f9e 0x62430a88af0502 0xfe27586bd0c6e 0x42e193831f0975)))) (q (q (q (w 0x118c19a42178872 0x1f8c21c8782861b 0xa0432a88eb19ea 0x1f8c0858782864f) (w 0xc7c3b643358e52 0xcd424988af007e 0x85c3ea403f864e 0x2ce210bc7750e3a)) (q (w 0xd3c5e0431f85d2 0x261c56b834b09b6 0xf0c50d841d1892 0xa44327432795ee) (w 0xce01983aa866b 0x85a18fc121063d 0x1a0446281ad007e 0x26c0158bc31352))) (q (q (w 0x1a0210bc079012a 0xa64123834f0df2 0xf5c5e180330aca 0xf0c5b088bd11f6) (w 0x5244c8838f1932 0xc7c644821717b6 0xc9c1a582e519b6 0xd3c188403395ee)) (q (w 0xc7c64482170066 0xc9c172834b19b6 0xf0c624403395ee 0x962019caf70066) (w 0x113c2d58d6d03fe 0x3684159834b006e 0x1b7210bc03303ce 0x7ac3c685f31736)))))) (q (q (q (q (q (w 0x16ac27b82208533 0xa401b844f0b72 0xd2c10b82990566 0x85e1a58cdb0066) (w 0x11c406685c90bf9 0x19cc35288770e0a 0xd643f187e50ce2 0xdd405688271572)) (q (w 0xfc5e888c509b2 0x1a045e1828f035a 0x159421a8c890ad6 0x17402f84d318be) (w 0xdc03c80910132 0x14ca01fc57b078a 0x2f6c1fd8c27099a 0x2bdc2bd84f7007e))) (q (q (w 0x368410b83c50696 0x142c2b08c42807f 0x80c28381fd0402 0x85c1a583c5007e) (w 0xf1c5448564807f 0x36406a89a6819b 0xcc0f38298842f 0xce01f82170696)) (q (w 0xb040ef810b044d 0x2641478681035a 0x119c6138bc300f2 0x15ec27b804b0aa6) (w 0x12e0a383c31892 0x2694085ca9917a1 0x369c0a48a0f0802 0x45c4d980d30d02)))) (q (q (q (w 0x3b41a5804b023e 0xcc1e18c49007e 0xfa019c34b19b6 0xce019802905d6) (w 0xfe1ba80790f75 0x307a025cd6b142d 0x154208fc5210482 0x2a32110c3b50486)) (q (w 0x2274113c6bd0cf6 0x2b4c461424189d6 0xace1c089c88487 0xb060ab808f0335) (w 0xbae5c3847b16f5 0x32841df8de504b1 0x2c3c2f24259882e 0x110451043118a8e))) (q (q (w 0xb0218fc36d0952 0x15c423e42c18392 0x5ba193cab106e6 0xbfc6ea416f83aa) (w 0xeae09789408707 0x21421dac5590a45 0x3ec43a43bf934e 0x111c17f890e81f7)) (q (w 0x100464c43c781e6 0x6860d08c8487a3 0x27221efc2bb17b9 0x24435843f185ea) (w 0x43408a84f51322 0x206c10e838b192e 0x87642e84890926 0x2bc4207c5f710bd))))) (q (q (q (q (w 0x70c18284a3113a 0xdbc46c44398e8e 0x1f241a6878101e6 0x20ec3fa87a905ca) (w 0x38221b7c0370386 0x188c01b836f05f2 0x13ac35e867b0c6e 0x9f41ad436f8386)) (q (w 0x1e0417c88d9080a 0x19a41a583f70f92 0xdc0e1867b0c6e 0x24441ba861284fb) (w 0x3cc424820f0d96 0x1e0417c85290a76 0xc441fb87c901ca 0x229a072c7470696))) (q (q (w 0x30044048cc109f6 0x13b420080e510ae 0xac440d827d0d7a 0x214401b836f0912) (w 0x21743a381c309ca 0xd2c1fa40e58872 0x32745938d2084fb 0x28041358969053e)) (q (w 0x2cfc1078caa84d7 0x9ac42482e50f92 0x257c3388899051e 0x2c1c4e4426b8e4e) (w 0xac640d829f8786 0x20ac3a3883d0932 0xed43c9436f81ca 0x206a1dac36d0702)))) (q (q (q (w 0xa7c3e4837511d2 0x21741b7803313ca 0x257c33886a504d6 0x1d1c39381bf107a) (w 0x9ae072882b0842 0xa7e17c80330f91 0x3ba135c74704d6 0x15ac2b2824710ea)) (q (w 0x22644aa83c303e2 0xa7c4af86710cee 0x1c9c0df826b10ae 0x354c12741f18e8e) (w 0x98c1dd86910c9a 0xfbc054805907a6 0x2264498861b0502 0x154c4af86710cee))) (q (q (w 0xb9442e40a9851e 0x9ae17c83050f92 0x7c44048c4b0152 0x2a63a38727037e) (w 0x1d1a0f8c27d0f91 0xacc424429f84d6 0x1f2403c8283041e 0x20f40198b3f13ca)) (q (w 0x100414780e51056 0x257c33888990152 0x1c9c3a381bf053e 0xa3c35d80ee8153) (w 0x2a462581f10e4e 0x372407740a98e8e 0x19c4316827d0f92 0x239214fc74706b6))))))))) (q (q (q (q (q (q (q (q (w 0x73c04b84190262 0x3d415841318866 0x23941118079111a 0x4c43c08a810866) (w 0xe9c66140f5907a 0x2cfc4f289c90162 0x394415883d0866 0x202407a80b18152)) (q (w 0x2a43a38a81053e 0x239207ac0e51056 0x2a421980b112a6 0x3d414380e51056) (w 0x3946fe882a8163 0x9f46e487c88263 0x1d8c4fe86710c5a 0x4c40e781d50f02))) (q (q (w 0xa1c42f80b11012 0x20ac540843301ea 0x2c6054874701ca 0x206c1ba89b914b9) (w 0x1ea46228d090272 0x18b42a9883d0fea 0x2c442b88c30ce2 0x1d1c072882b1502)) (q (w 0x1aec3c040f581de 0x2cfc3e4809700f2 0x202421180330786 0x2c442b829101ea) (w 0x2a43a380e51056 0x2a6428874704d6 0x7b41318039014d 0x180c3248617049e)))) (q (q (q (w 0x53430d8039800e 0x24bc33b8021018a 0xd64470897d0976 0x27241cc885f0682) (w 0x1c9c03d828f1572 0x7340eb87630f02 0x1fd43d483f103a6 0x154c0548129107a)) (q (w 0xe2053ca8110a2 0x38401080c5029a 0x1ec43a88e10976 0x226430d80ef0522) (w 0x382c1a086710cee 0xe6414a87630e4e 0x1fd43d489c909b2 0x154c0548129107a))) (q (q (w 0x29c42b8a8110a2 0x1a0a010cd5310be 0x20ac41d87f50f52 0x19ec70540398042) (w 0x100427686bd10be 0x29e0108a811056 0x10d4058c7bb1035 0x1ac41ba83bf0896)) (q (w 0x27943e9807912ee 0x2a040538b3f1932 0x202401987c910a2 0x10446a740a78072) (w 0xbec10e80790b02 0x53c42e84fb0b1e 0x20f43f080370b16 0x84540882b0152))))) (q (q (q (q (w 0xcc3e488510afe 0xe605380391012 0x107c4f28b1d153d 0x20f41e18aa506d6) (w 0x2022053ccdb10a2 0xe43b180a70d06 0x20ac41d87f50f52 0x2a9201cc57f0042)) (q (w 0x2f72053c0e30c3a 0xdcc0158075008a 0xec21580bb017a 0xb42015c1d1107a) (w 0x2a0467a40e1821a 0x1f82071c0211056 0xd6c19b82fb1c12 0x2a0407186bd0cf6))) (q (q (w 0x325435880e11036 0x20f405480dd084a 0x1412070c85d10be 0xa2c5eb82511aa6) (w 0x2404070881b0512 0xf0c2e38a811056 0x1f2417d8b3f00f2 0x326435880bf0066)) (q (w 0xe442b802101ba 0x29c40740e190a2 0x2b8c5568977054a 0x1ac410b80e109f6) (w 0x20f406e83c31932 0x215c42880a90042 0x41437740a78072 0x1f24225820f1036)))) (q (q (q (w 0x2c0b5803109a6 0x21240108a811056 0x214427d8569048e 0x2ac136802a81c3) (w 0x117c0e884b5028a 0x20f4269880f10fa 0xae054803b0042 0x17f41ab85cb09d5)) (q (w 0xd0438286710d66 0x6243b1862f0c5a 0x1ac4015814902c6 0x15a42b0856b01c2) (w 0x84540882b1ade 0x29f40538809011a 0xe442b885109f6 0x206a015ccdb10be))) (q (q (w 0x1e7c1ba837912d6 0x2a0441e814909a2 0x29f4424808d0152 0xe442b885109f6) (w 0x20f449d40e18772 0x25b451040e38152 0x20f425a80e3070e 0x2a72071c6b10152)) (q (w 0x124c1798c69123e 0x144a072c08d06f2 0x81424d84030a5e 0x2d3c32084eb09da) (w 0x27643598b4d0512 0xfcc34d89310cf6 0x20ac41d87f50f52 0x21442a980211502)))))) (q (q (q (q (q (w 0x112c07140f5811a 0xfcc36480f481c7 0x12d4071847f06ea 0xf2407080e51036) (w 0x20f442f802b0772 0x2a40108a811056 0x21240538809011a 0x215c42884fb14fa)) (q (w 0x124c23a402b8072 0x14b435840e186f2 0x38440d8115021a 0x342431886a719b6) (w 0x212427d802b01da 0x84540882b0152 0xae053880910a2 0xafc144822d0ba1))) (q (q (w 0x27ec1ab835b081e 0x23401c87a905f6 0x18c4447802b0a1e 0x18b4359849f0ce2) (w 0x29c404882b1a12 0x29e0f880211502 0xbec12040e381da 0xdcc12b8ca481cb)) (q (w 0x112c21f83850d62 0x12242408485152e 0x20f442f8cdb01ca 0x21440108a811056) (w 0x9f43e481051036 0x29c01c885701c6 0x2a2c43e402b8056 0x282435981491262)))) (q (q (q (w 0x111440d849309de 0x84540882b087e 0x23441e8aaf0802 0x215c01584251012) (w 0xee452540a78072 0x39617380e389a6 0x1094404808d014e 0x2a04415802b0802)) (q (w 0xae01c88570042 0xd044fe80d106b1 0x18ac33886b309d6 0x6243b1862f0c5a) (w 0x1fd43d4814902c6 0x84540882b1076 0xac42e803710be 0x179c1ef8b52814f))) (q (q (w 0x114c234892f0d0e 0x1ea43b184e30682 0x84540883b0fea 0x20f40548ab710be) (w 0x237c021841a81a3 0x340c06881d1154a 0x2aec42484fb041e 0x101c05389f5156e)) (q (w 0x20f404680e50806 0x1f240bf8a811056 0x8442880370696 0x215c015885d0152) (w 0x25dc1df40a78072 0x29c40484251932 0xdc428803910ae 0x2c2053c02b10ba))))) (q (q (q (q (w 0x1e435883750896 0x37459f8c9913ca 0xd2c3e48a81084a 0xac42e8851006e) (w 0x29c21a803910ae 0x11846ab83728163 0x206c25b843f157a 0x1182068c85d107a)) (q (w 0x1a9c4248bcb0912 0xb5c3dd863106f2 0x1f240bf8a8101a2 0x2a442880370696) (w 0xe442b802b10ba 0x202404680a7086a 0xc5c59a402b8162 0x20ec3fa87a90073))) (q (q (w 0x1c9c0108a811056 0x2a620080a78056 0x14741da8aa5101d 0x159450784fb0a36) (w 0x221404e8ca50ad2 0x2cfc1e18c9913ca 0x32b442b80a71ae2 0x1fd43d483170d7a)) (q (w 0x2a04415883d1076 0xac393817f0042 0x8607780a910a2 0x8c41d085cd0dad) (w 0x27617f82e08057 0x2b2a053c31305b1 0x1cfc4e440a98702 0x17ac3a140b1895a)))) (q (q (q (w 0x156457e40d18e96 0x13545368bf7148e 0x8443189c90892 0x2c439f834d0bd2) (w 0x376068834b0e96 0x3be58d81350e61 0xc2a07ac36d0269 0x64439740dd81ba)) (q (w 0x1ce468c8d088263 0x2c44f080ed033a 0x278409884d90e5a 0x2af4479812505de) (w 0x1cfc4e4836b0a8a 0x49606e874b0162 0x1cfc1b680ef1579 0x4c62348a5e81df))) (q (q (w 0x108445a80ef1391 0x2c439f80dd024a 0x3be1c5821081bb 0x2722092c34d0615) (w 0x377c0c3413598c6 0x278426c80ed1b4e 0x1cbc06e87450162 0x1ce206ecd07024a)) (q (w 0xdfc07683b91136 0x27844e489b306ea 0x1cbc39f8da710c6 0x13640588149024a) (w 0x1cb2058c0dd1a0e 0x1d2c058834109b2 0x13dc53e8b628163 0x4e65f4802081bb))))))) (q (q (q (q (q (q (w 0x49639e81251ab9 0x137426d8ab1172d 0x6465bf8020829b 0x1f6389807d0f71) (w 0x1dfc3c182250ef5 0x21920e7c72f0ed6 0x2ecc38e810500f6 0x8a414141ed8f7a)) (q (w 0x18c4307820918d6 0x2c20f8c6330ca6 0x3162108cb7d01e6 0x1ec42d884d0526) (w 0x89621083fa843b 0x1674114c5af0041 0x2722118c43509e6 0xee431a424198c2))) (q (q (w 0x2142131c5610ac6 0x3c0058029119a 0x8ee11d802084d7 0x67e6d3819f02a5) (w 0x300a136c9ad1bae 0x6a4385427d85ea 0x6b439742958e1e 0x25d20dfc295037e)) (q (w 0x7860ef81e103ba 0xa5653985bf1b11 0x8214fc92d0041 0xabc01042b18892) (w 0xace2d48020855f 0x8215fc5ad0041 0x233401042d189ee 0xb662d0802085af)))) (q (q (q (w 0x82172c5a50041 0x110401042e78b3e 0xbd6221802085e7 0x82182c59508a1) (w 0x16ec0104337889e 0xad615a802086df 0x13ea1d0c9b30041 0x278c01043b58b2a)) (q (w 0xf7e523802087a7 0x821f7ca730041 0x225c01043f594d2 0x10163b4802087ef) (w 0x82207c5951575 0x218c01044119612 0x106e57e80208833 0x82211cb570041))) (q (q (w 0x2e0c010442b963e 0xb3e16780208873 0x82220c6f10041 0x1654511444396ca) (w 0x11265da8020888b 0x82227ca390041 0x2bcc0104451985e 0x1156567802088a7)) (q (w 0x82155c2ab0041 0x317c010445d98c6 0x119e4e2802088c7 0x82235cb370041) (w 0x165466d446f9b12 0x123e6cd802088ff 0x35f2251cd670041 0x361401044a58b2a))))) (q (q (q (q (w 0x12b62ca8ba08953 0x2b7a263cae90041 0x2ec401044cd8b2a 0x13865cb802089bf) (w 0x19b2273c9db0041 0x168c01044f58b2a 0x11862ca846089ef 0x8227dcbeb0041)) (q (w 0x109c01040418082 0x13f62ca8850884f 0x820bac1750041 0x2bec01044ff8c86) (w 0x14362ca887c8a13 0x820a1c1430041 0x9bc01040d381a6 0x1136226802084df))) (q (q (w 0x8228bc8530041 0x16540be40838106 0x64e0c9802082fb 0x82193c3270041) (w 0x286401042eb85d6 0x14764f080208a37 0x8206fc59501bd 0x16541df404b8096)) (q (w 0xc7e18f8020877f 0x82174c2e90041 0x4c4010452397ce 0x4d609a80208263) (w 0x8206ec0dd0041 0x904010414d829a 0x14be69780208483 0x20ba010c2950041)))) (q (q (q (w 0x22b42c342958e3e 0x63229bc77f0eea 0xe7c2c2418d923a 0x17a43e6439f8b0e) (w 0x152e15284fc8a77 0x136c3e38e0b0ea1 0x1c4c33d88bd084a 0x376c27680390d7a)) (q (w 0x1efc4d287bd0f9a 0x10043e087b70f0e 0x117c072454d8ed6 0xe43e38713155e) (w 0x1e1c3df8ddb0d06 0x1f043b584010f6e 0x13942a68a350f72 0x1f0c0378d908073))) (q (q (w 0xa4c22e83f70036 0x1d4438985e90bd6 0xe8c3e387cd1686 0x4bc26c842f075a) (w 0x28d401c87bd1392 0x1e1c3df854d0f72 0x1cca01cc4010f82 0x6e438981b502a6)) (q (w 0x1f043a881bd0f7a 0x376c1a689a080df 0x2d45578c7e875b 0x9cc1a440b38166) (w 0xeb426c806e84e7 0xeb6599801880df 0x96c2a083b5153d 0x32045dc442f888a)))))) (q (q (q (q (q (w 0x15361478c1c888b 0x1d614d80750179 0x11f205ec1150f35 0xa6e05a89ff0766) (w 0x9d609281c304e9 0x118a1d9c61118dd 0x10e40c884df01ae 0x1e2461a8b4281af)) (q (w 0xac44fa8ab108a2 0x1f0406b8191056a 0x1f40ed80b4856b 0x1e424389c1004a) (w 0x1bc0c3818901da 0x1acc0b4862d0ed6 0x11440ba848909d6 0x138c22183e107d2))) (q (q (w 0xad40a4816302da 0x35c158806f07be 0x1ef41e984e50f82 0x5b422184511372) (w 0xf7a012c7c101ae 0x9415883d3056a 0x62c02783ac804b 0x12d40768733030e)) (q (w 0x133c1ed84631562 0x19ec3db87870f7e 0x13ac35e86230c6e 0x1bc3e089b90f7a) (w 0x26841a6876b0912 0x52451a818880fb 0xd343b5807d0742 0x13ac35e86371342)))) (q (q (q (w 0x1bc3e089b90f7a 0x46403b407d8912 0xf1423181eb01da 0x1af431b8025099e) (w 0x1f044dc87bd09d6 0x1e403e848900de 0x5943b5407785d2 0x524507818903d6)) (q (w 0x1e417480770742 0x18dc43780250446 0x26e43de84eb0d7a 0x1f4244806f0f82) (w 0x100454c876a80ef 0x5243c48b6902ce 0x13e43de89a7042e 0x1bc2158a531392))) (q (q (w 0x114401282b10f82 0x1f603b851d01da 0x3543c48c351341 0xac403b851d08a2) (w 0x46444d876a81ab 0xe841dc83c903d6 0x1144012806f01aa 0x1474076841906ea)) (q (w 0x2d0c03e87b900ee 0x1de27989a2804b 0x1e3203ec2790ff9 0x346a06ac16502ce) (w 0x99412741db8bee 0x141c1958562842f 0x17ac27f88370a16 0x7f43cb8d0d008e))))) (q (q (q (q (w 0x384a023c2010406 0x28bc3cd41fd8826 0x80e46480910403 0xd62111c0470889) (w 0x37cc39142799352 0x87439542b58efa 0x218210ecb430bd6 0x132c1ff43ad9aaa)) (q (w 0x49c0138439805e 0x337a221c03301b2 0x1c8c422820f0526 0xab2222c84f0f8a) (w 0x1f34395807b051e 0x7e44ad42ad8e96 0xed42b289f9043e 0xf0c2bd805f097a))) (q (q (w 0x12f602389e51322 0x12f40f381eb0ad1 0x26441e180270f26 0xcc06c82b1087e) (w 0x12f6023844308f6 0xec625e83b10885 0xec40ca81991729 0x11dc00d4195808e)) (q (w 0x10d4076837508f6 0x79c1a682988333 0x10e206cc3b101b2 0x3661d880d90136) (w 0x36606c83c50329 0x6560238ab117ed 0xdca14cca7d09f9 0x11c46a4373808e)))) (q (q (q (w 0x10e602384b48763 0x23fa221c0470a65 0x11c46344b5808e 0x129e02384a6897b) (w 0x22e2267c04712d9 0x11c1f744df808e 0x36023800c87df 0x103a27fc0471609)) (q (w 0x11c558440f808e 0x142e023886e8a0f 0x2ada299c0471549 0x11c560454f808e) (w 0x155e0238b908aa3 0x2e522acc04715ad 0x11c37b4561808e 0x159e0238b848ac7))) (q (q (w 0x2fe22b6c0471755 0x11c4d24571808e 0x160602389868aeb 0x2fc22c7c04715e9) (w 0x11c4dd4595808e 0x118e02384628b3b 0x30b2233c04708cd 0x11c11c459f808e)) (q (w 0x123e023848e8473 0x173a2d0c0470f25 0x11c27045a3808e 0x169602389c889c3) (w 0x2aba2d4c04716a1 0x11c0e945ab808e 0x16b60238d4083a7 0x4ba2d7c0471179)))))))) (q (q (q (q (q (w 0x11c2bd412f808e 0xd9e02383668af7 0xe6a008c0470021 0x11c1eb439b808e) (w 0x546023815087af 0x9ba150c0470541 0x11c5ed426f808e 0x5be023816e8b73)) (q (w 0x64a0bec04702f9 0x11c1934193808e 0xfc602383f0864f 0xa922c5c0470b15) (w 0x11c1d542a5808e 0x54e02381528757 0x532120c0470481 0x11c65d414d808e))) (q (q (w 0x4d602381348b77 0x372010c0470041 0x11c07a40dd808e 0x2ce02380b281eb) (w 0x26e206bc04701ad 0x11c2a545bd808e 0x27607c809c808f 0x164c3a685450a65)) (q (w 0x122c3c1835313fa 0x1ddc3b3877319ea 0x1c0c33882870ede 0x13ac276839d0802) (w 0x3e6148877f0d66 0x2de44d384f90321 0x2dcc28e80ef0212 0x1c3c21480f90562)))) (q (q (q (w 0x12242768401051e 0xa443bf86b309d6 0x36a467f40ef8ee2 0x122424e872f0a5e) (w 0x1e9c1ab40f98f06 0x19c41a986890213 0x3e22a5c28b0e06 0x3bc201854b0936)) (q (w 0x13b42758401073a 0xa1c3b787770ece 0x3be148877f0d66 0x4ca07cc479072d) (w 0x1af435b861512aa 0x3392099c29309da 0x325a1cbc7e9020a 0x1fe223cca5301b2))) (q (q (w 0x141c23c454b8bd6 0x2a622e4cb010b7f 0x17b43e745cb81da 0xb4455681928b9b) (w 0x17662f687f88b9f 0x29f4229846906e5 0x1fe21fac2d107ea 0x1fc41fa85db8bd2)) (q (w 0x2a3c1b945df8a96 0x31ac1518207080a 0x2ab43fb82fb14a2 0x1f9c2ed82d108ce) (w 0x1aa433488f118ce 0x1fa40828ce50d5a 0xb6c1af835d0bbe 0x1dba233c54b0fe2))))) (q (q (q (q (w 0x1f3c23385df869a 0x172c22144678bb2 0x172e2ec87ce8887 0x1c5c0b4807b0edd) (w 0xfb43f384250b72 0x1e41af835d0802 0x176663385de87db 0x1e41f68b3f0fce)) (q (w 0x177a2f3c35f06ba 0xed428e87e9020a 0xf0c6508569054a 0xfcc14287e7048e) (w 0x1b3434c835f0bce 0x19a42e582e101da 0xd8c28c86cf0c2a 0x119c3f7820f06ba))) (q (q (w 0x1e41f68b3e8bcf 0x1b3430a8699050a 0xd7410785190d9e 0xfb623387ef06c6) (w 0x146436686990bb1 0xd741f687e7041e 0x119c3f7836306be 0x1a641af85d887db)) (q (w 0xd8c10785190d9a 0x119e23387ef06ba 0xdca2ecc2fb0fed 0x17842f4854506de) (w 0x1cdc2a787f90bca 0xbbc17d82f90fee 0xfb412387e71942 0x176401b85e708ce)))) (q (q (q (w 0x152c3f843ed8bce 0xd744c543ed87da 0x6042ef446786c6 0x1fcc148828305c2) (w 0x1faa0c0c2fb07da 0x6b40d8871702a2 0x17660ce876f04da 0x319c1cb84790fcd)) (q (w 0x1a94498835f06ba 0x177c43b84670fde 0x8a4268846a872f 0x177e168832d065e) (w 0x1eec07684630fd1 0x16e43f3808d1136 0xd841af835d0bbe 0x27c1c587e886bf))) (q (q (w 0x264c5d487bb170e 0xd742ec835f00f2 0xb443b782db06c2 0xd342ed854b0fe2) (w 0xbdc1308b2e86bf 0x17641ad835905e2 0x1b3c33d8615117e 0xd341af87ef08ce)) (w 0xc6c001878f0fda 0x152c1f687f30522 0x6bf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14647012050793696149510),(6,98967590600839),(8,98967590600871),(9,810742502202146832),(10,657604719695413264),(12,29233222134314316329596796922178171858345584148490),(13,14362787926),(15,71946777681974904163101240706308759581),(16,9150643533480057020530),(17,72846304000435343800713398),(18,118209714733110),(20,1917106),(21,277330306792439746886575341625),(24,1035928528602734689),(25,1695927),(26,136904634540134),(27,2039994),(28,114911180210230),(31,60149335686491133622616095),(32,8523328118240641990770),(34,72845750544066088493457553),(35,119310904819827),(37,9150602992287317287026),(38,1072086299601816092997629239310),(41,270242368740180000),(45,9150422813659485626426),(50,123155504037921),(51,36574286124865179208646681),(52,8194341086019048516537196612861966),(53,1445722007349682208),(54,71032730740470033236230158),(55,12214255649),(57,53199119357152700186869899),(58,72845455256526777952116872),(59,108208048433061136637419590),(62,8265105228602035347534),(65,9187537018878160076914),(75,1013423729169129617),(78,11437526309087280939033),(83,75264635128894884081246356),(84,1085494517682487497),(85,7969808679346279465096),(86,12483526684),(87,16107610289),(88,123709487775768),(89,524942495822559030177147486344),(91,62871116281940435107168392),(94,67707778687504694805348448),(96,708186330525489717430808944659),(97,65287861012938631364616327),(100,1271282688770091462077457424766480533688680471),(101,846820507706706249576388157522),(102,1062978718636040331),(103,36574175493948582075613232),(104,15704719384),(105,1058464120469282930),(106,837756952268292154),(107,1017931725769457778),(108,14161666199),(110,72846451641946876562489458),(111,950359589014364275),(112,103367622153040725921095702),(113,63474287563835883835883534),(114,63472184558449734371762190),(116,465519862336850895076083253388),(117,12618482758210296528918),(119,8356743983540040552318506853728286),(122,1085485721589457035),(124,1035947225468428422),(125,4169401032914105524241),(132,1012731670813146644380595273760),(133,67706708447520218193018902),(141,1035946125621125267),(143,9150666051479267647654),(146,123155503128600),(150,103972048137830297382748184),(151,16175079633),(152,14295646322),(153,34156102444238194497282065),(154,123709488242802),(156,1058472919313989746),(158,508936997013020697),(160,65288783476248604570755222),(161,6862796847897752903769),(163,1523813),(166,1121523315237953650),(168,1121520013012082833),(169,15100747921),(170,124528251687765581783891993),(173,12986944724889504055321),(174,1080966725309087856),(175,1441283832623333408),(183,123709487816849),(185,511841506800300719987525046715560516452374),(186,1121514514984001650),(188,5756041752418271895585),(189,12684796050),(190,1121528813870186611),(192,767614105155943930899762298913),(194,299598114081900267279946555406),(198,16624574865262352122691598),(199,299615645461887276137289482254),(200,124259243802738),(201,1058472920589369458),(202,616559127075475008566062153874),(204,1540347084393595031),(207,1013396788047126561),(208,1288046537804562449),(210,31435871731116144759070751),(211,102266796138550),(215,1008919576832491553),(219,34155733468823773904101398),(221,1445708812001714193),(223,86871620321313),(224,15704998013),(227,4169428079254035685393),(229,1916979),(231,614090803521047510010643013662),(233,132506251927705),(237,37783396501997487976276000),(240,30238918754318),(242,39881505337821465426856402930716893210),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,39881505382408465625774246879419432991),(247,4169401030715082153998),(248,10588822941716185341966),(249,92918531571846),(250,95117554827398),(251,99515601338502),(254,1657386792527863825),(256,8264852994036614610977),(257,67707483562114764608946209),(258,194621209395299),(264,68008792679818029053501463),(266,10847144912192706764806),(267,10994750418568285085706),(268,9150548930945954291766),(269,1589803107813163037),(270,4868357730334736350977173282349078),(271,100066833784966),(272,136355549880457),(273,1013423726350540953),(274,1085491219147604110),(275,1589839395790716960),(276,124258908258418),(277,100953275899578734174461966),(278,277330306866150144393750085666),(279,1396146123604959254),(280,97863179329587),(284,1013428127685329041),(285,8486470661086043594866),(288,128108205891698),(289,4169401058206027284512),(293,1080987066475348001),(294,264949393987766173110248816646),(295,10994736881380184383498),(296,4464634536726639345696),(298,1117015867252736089),(300,8892389103253648261258),(301,1121528812863561843),(305,71335294344835266349760526),(307,12323339334091253866566),(308,15705006261),(309,15705006227),(310,10604478497),(311,9187564045424196706418),(312,1058470170803470504),(313,103916332548273),(314,123155772538913),(315,1116992773749678110),(316,1441283831818059808),(317,2213861508018545573910),(318,8892344041415696916510),(326,1657391190910009385),(330,1117015863091757145),(332,132506319429747),(333,4361238062473167932601977978077324),(335,1062978720179241074),(336,1040448076047851662),(338,129207180583116),(340,11289920815357093109778),(341,128107534303346),(342,55011733251250553362833430),(343,102816485367922),(344,14430134386),(345,134155586650226),(346,86446829890320395137187862),(347,837769598330101906),(348,33853797224871843798065186),(351,1099002567986659442),(352,716158662482206859),(354,563003285641232413),(355,931043344219167655751412547668),(356,1445740694684819478),(358,123155772473377),(359,124259243827314),(360,129208120270962),(361,1116994974383554617),(362,936862535235387531),(363,842271545871089778),(364,134705409581170),(370,124808731189362),(371,134705409843314),(372,118207097659506),(373,4685796232327918672635962653196402),(374,61056435924611024069853206),(377,118211795902578),(378,14295916658),(382,1058472916629209118),(386,963886882650996851),(387,2434136757675242939008448914014232),(388,55315034689386229911437448),(389,12483493912),(390,7859263322892843270280),(391,5903674260600472608903),(392,1121528812863619241),(395,130869909619354619324129297),(396,136351858475181),(399,9187514494833447780466),(403,75264155635162102235725938),(410,4169432588351825379360),(411,14161174642),(414,554644894634229053001608462366),(417,2515266397298923014271456770277404),(418,126454307012669),(425,517249968935709562550014987174282885734434),(431,136901747564599),(434,103366957998188231465033759),(435,968390482009923719),(436,128658296512614),(439,136905641074802),(441,14228750536),(443,3579060206902842753046),(445,15705309280),(446,12027736550504451858438),(449,36572920876625051018059801),(457,1085496166949920910),(459,1860105405909721143),(461,8523413693781327339702),(463,61146921975065661993044060364001869858),(464,118211057238130),(466,166033839439910),(468,7416487435122425118868),(469,1085491219684491424),(470,1117015867252506713),(472,8892366588004559020166),(473,508966138500579360),(474,15436898419),(475,2312442301262406305528384630046738),(477,1486246156249423882),(479,115462613713011),(483,36572035410387666330664985),(485,130305953980587),(488,129206508904529),(489,15168348274),(491,1067469673812541582),(492,113813212414094),(494,74962293200719307437859016),(495,1117016966630621298),(498,103375628089502813068115986),(501,9187564044875917443254),(502,16173785143),(503,9150643533480191475826),(504,132506251952281),(506,1085496718316462194),(507,1058473471284658290),(514,124259109585010),(519,1121528813870317683),(520,9187564045425673175154),(524,118761685827698),(525,111063224967282),(529,124259378307186),(531,9187564043226246914162),(532,132505043869835),(533,972895730905194610),(535,616565171925934021594452549747),(540,119311441690777),(542,1522279351851835410),(544,9187577556224219463794),(545,532377693209419202195355852826),(546,4868357730334736350976623526535190),(547,10551785325185745502233),(548,1117016964482875506),(550,1017931725836279922),(551,71032952232058840738758770),(552,118761685311602),(553,134155586953330),(554,118208976740466),(556,7261716728910819203424703360581662),(557,711647914283884559),(558,118211527385202),(560,9187564043225643245683),(561,118207835979890),(565,1058472919582457970),(567,1099007517198532722),(572,127008090284239),(575,1523827),(583,8486515702033878155378),(591,12987052816778052313120),(593,8855495612355704995954),(594,14362435699),(595,123709622509772),(596,968361341126533234),(598,123157785501792),(602,123709286916303),(604,31133049944370581350899734),(605,270233571908861969),(606,968386083359498375),(611,1116972981198831730),(612,118761685704851),(614,102265185525790),(615,118211661627592),(623,977397681265098894),(624,8523368657785053610098),(627,127243907139973097386860582),(634,9187559539076259971187),(635,9187537010630480781426),(636,15705358563),(637,1058473471284396146),(638,1917043),(639,9187564044874642219212),(642,4316799350066922192914),(643,136903762043084),(644,1121520566325100658),(645,1777873),(646,963881381267652723),(648,1008908581313396769),(651,134152969150578),(653,1013428123927109746),(654,118761685434482),(655,355816809376776223),(657,71032915262005098922950770),(662,129207784398987),(663,1121515066619011186),(665,1638557),(666,13282160193960348811304),(667,911196412728069753011326812190),(668,59822521789457141373682874577469112358),(669,12214755382),(676,12483543095),(677,876611),(678,31133049948876931300728846),(679,136903761952921),(680,16711950553),(683,118211594109078),(684,114912522731674),(686,11806997156854105505824),(688,113813010727054),(689,98968060395688),(691,119311106113690),(694,1040449725516693654),(695,2535581007851665260734022372622370),(696,123709286916241),(698,15101206735),(699,1058458625931436205),(700,508950192561848351),(701,129207784562827),(702,131957301805228),(704,132505379938511),(705,1121514518809747640),(709,129207784562874),(711,14564286664),(714,1085495068646342832),(716,93696068076206599713513494),(718,118211594518678),(719,8523373161384681005198),(720,1085484072322023622),(721,1058459725308936346),(722,1843400),(723,106394622720041107409059865),(724,15101132957),(725,132505379938449),(726,98967926169768),(727,116562259992721),(731,118210990121095),(732,129206509060238),(733,1121520016233693344),(734,15101272279),(735,1121523315238363340),(737,32987429388305),(738,136355885252788),(740,1121528813870309583),(741,1523779),(742,12483272771),(743,8892389116448593272946),(749,942147),(765,7627097172625338603273428251639856),(767,14351864145614343323654),(768,1035945575932190859),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(772,14942159955973048975366),(773,15089733908562725388294),(774,15089887040847405711394),(775,3449143),(778,3547439),(783,129206509445262),(784,3449113),(785,3547417),(786,1035951070201561121),(787,163425615864559321056148537350),(788,34457485285851971472023562),(790,3383583),(795,3547423),(796,1116994972370288697),(797,14647165183078376472610),(798,238053864374314),(799,14499591248083033849922),(802,3186983),(803,3186987),(809,3481903),(811,4169432579003291844622),(813,282270278373169389826809610246),(816,1589801458478759958),(817,4464359791307826446350),(820,3547447),(821,927821796849270862),(823,711649014735487006),(829,3547457),(831,14315123807345938333762),(832,12483543070),(833,34155844189820615089471519),(836,15052993570294320398402),(838,3187019),(843,24181431311140196295327758),(846,3187027),(848,3318105),(850,3383639),(851,3449175),(853,3514711),(860,3023201),(861,247724369865023502),(863,1080944184179867760),(864,702641815480746012),(874,1116972981198831736),(881,1117024661197946937),(883,26599578080273431238426646),(886,508960088233607185),(887,1549697656571709014030),(890,1896081971361808440),(895,1441184320109936669),(900,1121530461929537689),(902,85771570913311),(904,282270278373146871828672757766),(909,4464359791308229099552),(935,1035945575999725773),(939,247725469376651278),(964,819735405792378934),(966,837749804301860922),(970,1008919576832638991),(971,98967590600828),(973,1008886590141939808),(975,23879015370781403396653070),(977,1085496168627699916),(979,15089999657227509891106),(983,86749098436884877575585840),(985,1364652816010436640),(989,26297162157928485549760526),(1006,1035941176475836487),(1024,9187406391946964574286),(1026,1080977170870697999),(1032,100952906554882888905129998),(1035,31133418919791602167963673),(1036,123155906756641),(1038,8486204914619946098710),(1041,1080987069696835665),(1043,12483526717),(1075,13429788191944845393964),(1081,202317723664464),(1083,3383655),(1084,2941249),(1085,2629919),(1087,26599578080260235488075790),(1088,9150621011627119288416),(1089,4464580488031405129753),(1091,11806844034466842263584),(1093,2941215),(1094,2066251526631850164238),(1095,3449209),(1096,4464621029226359226400),(1097,16107143217),(1100,3383599),(1101,2914918868503589281814),(1102,4464634536726706454560),(1104,8265105217604838694970),(1105,2892063),(1107,131957167767759),(1109,36573843430029008950460454),(1111,436897546393485344),(1112,1080993118353481932),(1113,3481959),(1119,1360143716006101034),(1121,175929444204576),(1124,123155906691105),(1125,15436562534),(1127,1396182408629731366),(1128,113262181203983),(1129,36574286196933771651383344),(1131,26297162157928486757777430),(1132,10551974489564368805902),(1135,616566985314505793359047762065),(1136,2213825479221526577166),(1141,3514721),(1143,176478126473248),(1144,3481935),(1147,157786428801056),(1148,86322065752122),(1150,80273610948732),(1152,1040449725382910154),(1153,508937546768842766),(1154,3383607),(1155,36574286156372784414244886),(1156,4464634531777025081376),(1157,11843201539279130247199),(1158,2029358041783033077782),(1160,23878351220444054044270614),(1161,2810143),(1162,26599578080260235488083990),(1163,3088727),(1164,2547999),(1165,151046518514938761147261861910),(1166,1292563332980850710),(1168,806238351946498182),(1169,9150593984536427307062),(1170,1589819052812550214),(1171,3514655),(1172,1117015865104793657),(1173,118761685434515),(1175,270242368471695374),(1176,3383631),(1177,34155733468823776722681870),(1178,3579028681705249832974),(1179,1121524408642306150),(1180,15705161806),(1183,8855364996965891448886),(1185,8855473096552094556231),(1186,128653330300989),(1187,8486322015906839584791),(1188,1771058585456223633422),(1190,85772108693537),(1191,108505704541429080116363312),(1194,3481969),(1195,1914091971019407408),(1196,129206173802669),(1197,131957301846188),(1198,1040445877024571527),(1199,175925618802705),(1201,10335445067),(1202,65288783476248604570755208),(1204,101716705247376),(1207,968387732895285383),(1208,113812742193233),(1212,1693488165703065656),(1213,13872496542762679066649),(1214,270242368740130830),(1215,1008893738108371040),(1216,4169135315038465343502),(1217,136349642858551),(1218,972895731106103367),(1220,13872496542762075086873),(1221,1612345298024710199),(1223,65289853522512868277403784),(1224,129206509420686),(1226,4169216392477416931360),(1227,1945617167941230624),(1228,118211057508499),(1229,4169211886127802425366),(1230,2213861520664204410902),(1231,132506722107441),(1232,12483739702),(1235,129206710821018),(1236,16107307057),(1237,1945621565987807264),(1238,123155906789409),(1239,972895730905194646),(1240,1013428127551529110),(1242,3449191),(1243,1040449725315760270),(1246,968388282987135177),(1247,128657893105695),(1248,968389382498336903),(1251,931005871798895159290219675704),(1254,9187577558973267247304),(1255,1085491219147604166),(1257,118761685950614),(1258,132506856521936),(1260,1072086300081512511404085870623),(1262,1035911480870232088),(1266,129206576603334),(1267,1585320400987095065),(1268,12322934001327489499150),(1269,118211594494102),(1270,2066283061725987340310),(1271,819734300642762767),(1272,131957167767754),(1273,157786428866592),(1274,14094540954),(1276,127007620407462),(1277,16926990841650492131688462),(1278,1441220603993653277),(1281,29319698144468883111936022),(1283,8670987641968527491206),(1284,29319698112917294823981070),(1286,1040449725517127830),(1288,16926990841650492131721238),(1289,26599578134303431016497166),(1291,118761685926023),(1293,114363102478471),(1294,968389382498762887),(1295,563003285641297949),(1299,117570471193471488694116358),(1300,10551929453568162258970),(1301,2914774735723327381526),(1302,13208413754460270772294),(1304,1121523315976634537),(1306,927841589400092687),(1310,1121530463808970968),(1316,75264118786712700272099528),(1319,115462278439051),(1320,11437373169657520209951),(1322,297137347494716231541116469282),(1323,1441214006856777753),(1326,118761685827607),(1328,26599578134329269606932502),(1329,127243907144476693860114454),(1330,86749319824808420141432857),(1331,972895731106177177),(1336,2908499),(1342,132506923581645),(1343,12987016787981637378080),(1345,176478126538784),(1351,127008761258150),(1352,26296350438138848754270239),(1354,118211593429015),(1355,1040450275608019079),(1357,63475173277808086433841299),(1358,12618036865563303231567),(1359,8855495625551522644155),(1361,1085496168560664777),(1363,1040450275608092807),(1364,55497419007051623021921723318199173186),(1365,1044962122311057576),(1369,1040450275608289415),(1370,8560329705974532849870),(1377,247724370334834713),(1379,75263602025646816876478609),(1380,97318256050320),(1382,132506721067057),(1384,16644915320),(1386,932325396946477086),(1389,13097638680886774136866),(1393,1058470170803519626),(1395,1589832798117167152),(1398,1040445877025063113),(1399,10551929453568162258958),(1400,66526963531801),(1403,1917111),(1404,4464621029226359029785),(1407,12987052816778589241376),(1409,1058460275534569670),(1411,1085485721589465289),(1413,1008892086759727135),(1416,1117015867454570701),(1418,1121523315305160857),(1425,1544765462204956694),(1429,116009685147786),(1430,972895730904776839),(1433,136351656902713),(1434,237501021814816),(1437,1441220603456782365),(1439,129206576603278),(1441,15704965174),(1445,123615100291544634567647238),(1446,1441220608355901472),(1447,1747451634491203618),(1450,819754099772031030),(1455,7637771781922016583734),(1456,16107651184),(1462,8265118744350733107257),(1463,1008893188419747873),(1465,968388282986668167),(1466,972895730300936330),(1467,571996609764109550677863374870),(1468,98416425255046),(1470,963870386419859479),(1472,1950076232918024206),(1475,1040455772025569414),(1478,8892339564757392293904),(1479,1008921229388415025),(1485,129207784562858),(1487,11031603344631304355874),(1490,129207784546474),(1491,131957301805245),(1492,127008760782983),(1494,1040450275608436886),(1497,1035951071812124711),(1501,1049465171377447046),(1503,13825949774),(1504,837756402579759239),(1505,12483428368),(1506,113260302041103),(1507,12322888959833724805134),(1510,4169428061658695278614),(1512,15033909344),(1515,26296202859679909463449614),(1516,202317723697256),(1520,810742502202261534),(1531,65289927304997658451706002),(1533,13208337187767973437495),(1535,1035941172315086919),(1536,1585329197751590944),(1540,1657391190910009447),(1541,1085494518957547689),(1542,8892141388778314014750),(1546,136351925076083),(1547,1121528812594897041),(1550,31133049948876931300982798),(1551,9150666051479267508390),(1552,1117019159747502185),(1554,1080993118353195178),(1555,8671005660219421343883),(1556,1053967120931905690),(1557,124806650757288),(1560,123615100178952994481725446),(1562,129206710657163),(1565,13208413754460270772262),(1566,8486430102296889712670),(1567,127004197232670),(1568,810742502202212376),(1571,1035941176207327271),(1574,15704998003),(1575,963870386016215063),(1576,1008905284121591904),(1577,7896044219949998620695),(1579,1035926881885814886),(1581,1117019163639873575),(1586,4169401053255070638102),(1587,1504245711217672223),(1588,12322888959833657655327),(1589,11437373169657520111647),(1590,411077715929231053555777610326019267510278),(1591,175929444237344),(1593,968367938397724810),(1595,2914801757321091604502),(1596,9150593984536695742522),(1597,30788406132753),(1601,65289927304997659861041304),(1604,14362820694),(1607,91284894117785883143143462),(1610,1040445877024596103),(1612,129206576603271),(1615,72846304049984285953097870),(1618,132506923409578),(1619,14362001441),(1622,1585329197751205905),(1626,1292566082095407129),(1633,1085495068646301872),(1634,1771076599854733115406),(1638,72845455256526777952116878),(1641,1441218405239021600),(1642,10588822942266880737311),(1647,1771058585456223633425),(1651,26296202859679909463449626),(1652,62870046285209169762017416),(1653,113260167282749),(1654,13208332681419566997559),(1655,1602473784304346536324238242103311),(1656,1121515067961442473),(1657,1360107979998871563),(1658,1585333595798167584),(1659,118761685377159),(1661,1121528812259319953),(1663,15704768542),(1664,1080993112984207494),(1665,1085496717980688557),(1666,10201489432),(1668,1288072926284996630),(1671,1121530462130839705),(1672,8855256872091256086551),(1675,15238032978630190686263),(1677,4464548962834349219872),(1679,74962256293718157952106630),(1680,1121528813870317752),(1681,29319661111355401872654367),(1683,128652659474566),(1685,8892389092256384262289),(1688,16108044400),(1689,13872496536165609562167),(1690,1598832846787977250),(1691,1117005969499996217),(1692,833228059980718112),(1693,9187311809207024689182),(1695,65288783422209257534333078),(1698,128655343992862),(1699,927843788423381007),(1701,1008893188419584033),(1702,711654511353274393),(1708,9150422813660022513722),(1712,75264524642109967430238414),(1714,8892393622247847886992),(1716,1917114),(1719,1058470170803527819),(1721,16643981371),(1722,16644522104),(1723,34155733468823776722681887),(1724,13825368142),(1727,534854175943384603354314457224),(1728,14362239062),(1731,435805674616520401644369838214),(1735,1058470171273437386),(1737,16107069552),(1738,16643981427),(1747,86871888822305),(1748,616566986015657720641381187614),(1750,4169401053256614141977),(1755,16926990787607296603275286),(1756,8855364983771751915550),(1757,175929444237368),(1758,11807033199947459985440),(1759,85770228736031),(1760,1080963976328511545),(1761,1035927979517337616),(1764,10551893424771143295001),(1765,1932106369059119136),(1767,1080990366620844071),(1771,86871888756769),(1772,1117015863494377505),(1774,1121528814205796521),(1778,1085496716772851885),(1783,31132754688364717290020886),(1786,1040449725382910157),(1787,123314123386405014953541657),(1790,1085491219214500000),(1791,1504246261309030431),(1795,720663362091008142),(1797,1441220607818858525),(1802,1288077324264357913),(1803,1288072926217846806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185433481811185 0x83c51686cf0cf6 0xfb43f9836306ba 0xb2c469435d85f6) (w 0x82427d86050a52 0x1fcc3c787ed040e 0x8dc05d420987da 0x1c5c27d8aab0466)) (q (w 0x161420080a30a52 0x199403c89550b0e 0xa4416d81810506 0x67416883ed0fe6) (w 0xd743f7829f0ad6 0xb7414683b68303 0x194444c860f0dbe 0x15ac32382090302))) (q (q (w 0x91c130829f049e 0x14001878f0fda 0xfb43f982910636 0x1fc41ae87ef05f6) (w 0x1cdc11a8d3e8007 0x122409584fb1556 0x16c42e885d30a52 0xb7407682a30566)) (q (w 0x67416882db05c2 0x1fe2002c60f111e 0x81c27d85290bf6 0x226444786df000a) (w 0x6061f687f30ca2 0x51416f812b0e6d 0x11bc15981990546 0x17442ea85b10912)))) (q (q (q (w 0xb6c447860f0d4e 0x1c5a095c19d05a2 0x162420080a30176 0x88411f812b0dc2) (w 0x13ec60f811f0a52 0xa0410380790272 0xa44001818104fe 0xb4417d83ed0fe6)) (q (w 0x1fc43fb835d0fde 0x8840954003833a 0x4e427d811f0a52 0xd5433a8005040e) (w 0xfb43f982910006 0xd743f782d105f6 0x1fe2001c7f10fee 0x1fcc2e885850bea))) (q (q (w 0xe5a002c7f707da 0xe941238ba50326 0x1429484fb040e 0x19dc44c888f12aa) (w 0xc1ad86710cea 0xbec1ae87ef05a2 0x1fcc148835f0fee 0x176c2a587f107da)) (q (w 0xb442c540038b96 0x11e4211839a800b 0xd2c2e640bb85a2 0xe00187b70ff2) (w 0x372095c4010885 0x240206ec4110b9e 0x1c320c0c4790a16 0x6660bf84d9033e))))) (q (q (q (q (w 0x1fea0cfc5ab0b21 0xdca104c7391c2a 0x29f43cb82338b82 0x17941da85471a06) (w 0x13f4690825b0bc2 0x149211fc5e908fe 0x2a5c59584cf0a7a 0xa52127ca170722)) (q (w 0x11f408683850b4a 0x12240b5844b0ada 0x17a426b829484ff 0x23c41be8aa8851b) (w 0x236431f86330d16 0x20bc20484a1093a 0xf34146893709ae 0x143c420846d0bde))) (q (q (w 0x1e142448479101a 0xa360018d050bd2 0x62c1aac4d91a99 0xa5417f8a630c62) (w 0xa341b985411b2a 0x14946828529011a 0x1e143e680ed022a 0x2acc54b843f1656)) (q (w 0x5c50b8391154e 0x122423c880d11fa 0x37c198428d8bd2 0xd2c2be81ff12b2) (w 0x13f42b283e708fe 0x10b4464891081bf 0xd3401180450f0a 0x243e682fb043e)))) (q (q (q (w 0x149410385e908fe 0x11846ca80458a7a 0x121407680df0696 0x10fc1f38373070a) (w 0x5b41e48c350aca 0x13f423f828d04ae 0x17a42448479101a 0x16946d6882e843f)) (q (w 0xe146c98d050f0a 0x1f34207810d0232 0x132413f856d08fa 0x203410f816b0896) (w 0x12242f4847f08f2 0x11ec1df8394843f 0x36b4682427f805e 0x47408a882f0f0a))) (q (q (w 0x112c1b988fd09ae 0x11f4146c5e9087e 0x17a413f85a3101a 0x13f410f8d930912) (w 0xa5609e8d0484ff 0x23f408e81150f0a 0xd766c985e90f9a 0xee441783551135)) (q (w 0x34143c28dad06ea 0x43408c847d09a6 0x22c4406835d0896 0x1224076827f06d6) (w 0x13f41da820f1b26 0x17a43e6821f109a 0xd56244848084ff 0xa121aec34d08fd)))))) (q (q (q (q (q (w 0x91c4178d4b0f66 0xdcc5d284d70a66 0x1e140468485070e 0x10fc6c9848906ba) (w 0x13f41da820f06aa 0x17a43e6821f109a 0xd7c596880c86bf 0x9fc1aa844b11fa)) (q (w 0x326213fc5e90912 0xd5645883c31b1e 0x674395803b1afd 0x111c0c481a10e96) (w 0x91c5d241a18eca 0x6843198653050a 0xed424484fd06e2 0x17a410f884d041e))) (q (q (w 0xd54406808d153e 0x13f410f83b50bd2 0x134424041a188fe 0x58c0a484890342) (w 0x11fc0b4878502d6 0x45414a41a18bd2 0x5a447e87850342 0x364c107827f02d6)) (q (w 0x1f3410f884d08fe 0xbbc11f41a18bd2 0xe0c488823f9b2a 0x3414107880d1a9a) (w 0xbc01381151322 0x213424484fd01da 0x5a43c28163043e 0x1e7a017c5e908fe)))) (q (q (q (w 0x15a41dc84d1130a 0x18cc3298285048e 0x524107808d0312 0x6741d58b0a84ff) (w 0x120c21f85a0852b 0x9fc406838d0786 0x5a43c2802f052a 0x2134244847f02c6)) (q (w 0x13f453e85e90f9a 0x1212017c21f076a 0x274c1b9427f8912 0xed453e827f070e) (w 0x9fe27e8489043e 0x24421aac34d0f09 0x20341afc1a905f2 0x4742dc8d050f0a))) (q (q (w 0x9fc0768027022a 0x213447e802f041e 0x13f40d085e90f9a 0xd7c3c24027843e) (w 0x3b408681191a0a 0x5ac22583bf101a 0x83c2ce85e908fe 0x13f453e85e9109a)) (q (w 0x9c225821f076a 0x14b42f487cd0342 0x87c1da847f09fa 0x1832013c47f0696) (w 0xf041b9402f8516 0x87e1a5847e8343 0x9fe0d48cb51b91 0x18b4498822b1a11))))) (q (q (q (q (w 0x334c11f422b811a 0xee4115867106ae 0x203413f874b0872 0xf0410f87cd0786) (w 0x20ba11fc5e909fa 0xa540d8835f89b2 0x11fc1a68785047e 0x8fe27e83c10bd2)) (q (w 0x6660d88199105d 0x19c463742958bd2 0x24cc41784a70456 0xee4013808d052a) (w 0x17a41e1880d0782 0x13f4199823f1b26 0x8ae23f85e906aa 0x18c42cb888f1311))) (q (q (w 0x2346e48185047f 0x141c6a58d051b2a 0x23f450b84a70872 0x5240b1816b09a2) (w 0xf0410f87cd004e 0x13f41e1880d0792 0x17a423f834d0f0a 0x285c2db84ce830b)) (q (w 0xd862258556852b 0x10e414a88fd16f2 0xa8c04687570e96 0xd343c281850662) (w 0xf241e1880d0456 0x1f3423f84fd0782 0x1120c2c5e9043e 0x20346ca838514ba)))) (q (q (q (w 0x37c07a825b076a 0x30d421f83730ad2 0x87c2f484fd02da 0x2992022c47f030a) (w 0x62c1568d950862 0x13f40d4842f01be 0x3d6682847f0bd2 0xbe44fc802302bd)) (q (w 0x1f3427e8569076a 0x353431686710bd2 0x3d40a481631c2e 0x3b408e8785011a) (w 0x12145ba8d05101a 0xdcc1c385b70c3e 0x23f450b8cf7087e 0x17a410f8027008a))) (q (q (w 0x11fc0c2899909fa 0x111c11f83c6808b 0x58c0b487650f0a 0x3d623f85e90292) (w 0x37c3c28a651b91 0x134c285834d0386 0x20bc6828d9501ea 0x129c21c8507101a)) (q (w 0x1f340138045008e 0x11fc0c285e9043e 0x13f41f38564808b 0x1982022c045030a) (w 0x6ac44e84eb0b2e 0x27ea023c2ff01e6 0x20340468dc9047e 0x136467b8d4d07fe))))))) (q (q (q (q (q (q (w 0xbfc023882f094e 0x34140798387004e 0x134c21f83730b6e 0x11fc12b899903ce) (w 0x87c3e6804509fa 0x11e2f4835d0f0a 0x11c6ca84b3085d 0x11fc269843f06e6)) (q (w 0x11423f832f09fa 0xa3454b84f4808f 0xdac10f87cd1b26 0x285c67b896f101a) (w 0x95c2f4899903ce 0x11c02284fd08fe 0x29f423083b481bf 0x26640f38a1701be))) (q (q (w 0x11427e847f04ae 0x5f41da40df808e 0x3d61b584fd14fa 0x29fc03c84df1019) (w 0x19e444c88eb0502 0x224c0e18a570ce2 0x1f3401383b50722 0x26640f38247043e)) (q (w 0xdc427e847f04ae 0x34142f48551105e 0x3d46c980df096e 0x3d44f88045008e) (w 0x1e1206fc04709fa 0x165c37a40f581f6 0xbec14286630ca2 0x616046835481f7)))) (q (q (q (w 0x87c3e6802701f6 0x365423f8045048e 0x1caa07dc5e901be 0xa1c449828f033e) (w 0x1bf430a81850502 0x149c294855b0baa 0x83c42683910a4a 0x91c01380fb040e)) (q (w 0x11fc12b899903ce 0x11c1b8804509fa 0x17a410f87cd05f6 0x20ba06fc0df1b2a) (w 0x1cac4648d9301ea 0xd9c2d084150136 0x20341c68c9907fe 0x79c023837101be))) (q (q (w 0x95c12385e91332 0x11e27e847f008a 0x10042068d651b25 0xf2c2af828f04c6) (w 0xf0c4068045011a 0x17a439584fd008e 0x213421c824e8137 0xa146e4820f0e96)) (q (w 0x203404686150c6e 0x83c293884c81bf 0x12f43a540f5840e 0xdd407a86ef01e6) (w 0x364c06f869b07e6 0x87c3e680271aee 0xf041dc8257048e 0x11fc022808d0abe))))) (q (q (q (q (w 0x13f402383c3101a 0x3d2013c1b10bd2 0x37e377889b06ea 0x54c68282110352) (w 0x1f3404d8027105e 0x157c1dc8247043e 0x2034022808d02fe 0x17a427e80470786)) (q (w 0x6a404680de804f 0x31cc2ce409b81e6 0x23f4225809b0e96 0x91c10f87cd004e) (w 0xf041dc847f04ae 0xf0c40680450abe 0x9e2f484fd008e 0x11608e811911f9))) (q (q (w 0x17a423f802706a9 0x11e1e183a0804f 0x167204dc42516e5 0x13c32d40df899e) (w 0x28a457782e318d6 0x3d600186370cd2 0x1d9207dc2d10891 0x6160da81c306be)) (q (w 0xb4427d89790565 0xb8415182070052 0x6ae307888f05be 0xe440f4816d1ad1) (w 0xac4231848701b6 0x64c5d640db8052 0xac4243421f86e6 0xbcc240422b8722)))) (q (q (q (w 0x64210fc193043e 0x2e9422a84631242 0x87e168822b043e 0x24aa11fc34d0efd) (w 0x4e2127c10d096e 0xb6115802d0722 0xa2409cc2cb0459 0x8b60b58b608457)) (q (w 0x9b40d884d91051 0x100405b42638efe 0x10c41484e301ca 0x24bc14389a902a6) (w 0xccc13f874504c6 0x373c198880506e6 0x201c04f84690efe 0x145c1a682d10abe))) (q (q (w 0xd2c3e389f5134e 0x2d8400582d70452 0x3c116833709a6 0x27e6c98b6104d6) (w 0xfe2dc803f13c9 0x87a05bc10d0b39 0x21ec57742298232 0x434240422d99a6)) (q (w 0x936001824c84ff 0x1822003c003000d 0xc305428d8006 0xab6001867e852b) (w 0x17fa159c0030d11 0xc2b742f38006 0xcce0018b4a85ff 0x31b21aac0031861)))))) (q (q (q (q (q (w 0xc51343638006 0xd4e001835286cf 0x1c421b5c0030c4d 0xc67743718006) (w 0x136001804c86fb 0x621c1c0031bed 0xc34140198006 0x32600180c8870b)) (q (w 0x276200fc003003d 0xc01543878006 0xe00183168057 0x61a18bc15d08c5) (w 0x188c00c88d9009e 0x260c35e867b0c6e 0x6543e3874509d6 0x27d40768121022a))) (q (q (w 0xac43d2883908c6 0x5fc2288489013e 0x27cc22341958362 0x287c42d438b8362) (w 0xe2c3a281750dc6 0x6540a481630ec2 0x1f1c22884891052 0x226a0cac23f0696)) (q (w 0x10e423e823f86ea 0xd343bf82630246 0xee41e2834b100e 0x1afc26989f501da) (w 0xac40ca815d062e 0x226c4034195813e 0x169423e842b06ea 0x68c26983b90b7a)))) (q (q (q (w 0xac40ca84d90ec2 0x5742de84508347 0x57607681950346 0x47435f8c351a61) (w 0x27c158815d0efe 0x5762de851c813f 0xaa04fc195013e 0x5fc108402b8a02)) (q (w 0x68e24a8816832b 0x1692108c38105a9 0xcf43c142d59362 0x382c3a6431784ee) (w 0x32b4389433d8f0a 0x15821c5c7c70f7a 0x7b43ba4391878a 0x3c004820283db))) (q (q (w 0x6fa1cac3910132 0xe4404c80910446 0x2446eb8395033a 0x842111c3910132) (w 0x73a108c5a50aea 0x12fc4e78b7d1426 0x6c24480f90982 0x87422240f9886a)) (q (w 0x73c0828b42839f 0x279467f81cf8036 0x24401983c5139e 0x26410885750446) (w 0x2e9c198421d8722 0x33fc34085650946 0x177406787ca872b 0x13cc173856b0526))))) (q (q (q (q (w 0x15943e187130f8e 0xe540e787bb0af6 0x6c26b805f0122 0x3c26a8305086a) (w 0x3e410e83a706ea 0x1e404c82230422 0x241e280330722 0x5ec1d440cf8b4a)) (q (w 0x7641a889690662 0x330c2bd8de505ca 0x8741d380cf0f46 0xf1418280f909e2) (w 0x88c02f809100f2 0x13542ba85a509b2 0x3c093821109ae 0xe4404c80330012))) (q (q (w 0x15d44de83c509a6 0x13f2067c3c50b4a 0xe840c083b50af6 0x104c09940f9878a) (w 0x49e38987c70f8a 0x1c3c3bd820f03dd 0x7f2099c76b0efe 0x15546e18dcf12aa)) (q (w 0x111466289490c66 0x26a403c810515de 0x1eec5a14127824e 0x49c2d0817b86ea) (w 0x88c1c8809100f2 0x117c21a80f90036 0xdec01983c509a6 0x5ec0204127819e)))) (q (q (q (w 0x88c1c88079024e 0x3c28680330036 0xf14269843501f2 0x1061c8809919fe) (w 0x21dc30a80ef0505 0x1e141ba85190d9e 0x1dec099820f0b42 0x33d2077c76b0eea)) (q (w 0x17743e58923124a 0x168401f83751776 0xa94077801b0b02 0x15ec27982e707ce) (w 0x10402f856508d6 0x1434269843508be 0x88c06780f9001e 0xe4403c80910132))) (q (q (w 0x49e00483c50066 0xfc577840111ed 0x104c1498ae68267 0x4cc38987c70716) (w 0x3bc2b5801b024e 0x1594235857b09e6 0x10d422f804100be 0x3e4007850d09a6)) (q (w 0x24404c8223019e 0xf14019839100f2 0x7b42c0803e824f 0x13cc07781270f7a) (w 0x117c020857b08d6 0x6c269850d086a 0x26411180cf01f2 0xe4403c809100be)))))))) (q (q (q (q (q (q (q (w 0xfe01983c5001e 0x1c745d9807b0319 0x10a45b786810256 0xadc07681ff12b6) (w 0x1354098859d0546 0xf5c1f180250562 0x159459f8c27076a 0xcc1e2800f0af6)) (q (w 0x1740b080630292 0x10601f816702da 0xcc62680d70c01 0x10427c803f02da) (w 0x59c0b0826c8083 0x59c266405f807e 0x3512048c03f02da 0x5b4031809108d6))) (q (q (w 0xf1401f804102ce 0x18c2358d688123 0xfc1e2804102da 0x2640b68c4c8133) (w 0x135408540cf807e 0x10040b68149020a 0x6c048805f07f6 0x15941eb8033136e)) (q (w 0x1741e280cf00c6 0x2640d38041007e 0xfe019803f02da 0x10641781b10f09) (w 0x1e1202ec44d01ad 0x33412c405f8332 0x1532031c4170ae6 0xdc1d6407f80fe)))) (q (q (q (w 0x139449886b309de 0x207c205807e8123 0x2f1c1a5809080ff 0x207c20580a108b6) (w 0x1f32048c07f0f9a 0x1fe048807f069e 0x24617d85990ba5 0x10d42b38169006d)) (q (w 0x142c5814099898a 0x6dc49b40a189fa 0x20345ff83790a4a 0x2643c281b10142) (w 0x1d2c261854f105e 0xb8c16f820705f2 0x27ca04cc3750912 0xd541be40a18362))) (q (q (w 0x62c0c3808906ce 0xddc15982ad0142 0x153c41783cd0362 0x12243d888410986) (w 0x1f32050c43b086e 0x166c30780990696 0x21fc509863108fe 0x2034244808d0316)) (q (w 0x298204cc74b0352 0x130c050882f0362 0x266244880d0132 0x1db2050c1cd07e1) (w 0x30ac13840cd8362 0x3be20480e4819f 0x1f8c6ac80670e69 0x3e62b9837280cf))))) (q (q (q (q (w 0x1d9205ec10d0179 0x2aaa085c72b0366 0x263c240412785a2 0x7a4224412b9afe) (w 0x11fc231416183d6 0x5a608e8197069a 0x5a40cd81590599 0x16920bdc19d023a)) (q (w 0xdc18c418d8b6e 0x4ac18681770166 0x2c53380c3028a 0x6340bd803b0336) (w 0x4740b4834f069a 0xfa405a40b3833a 0xec059843907c2 0x6740b4818d02f6))) (q (q (w 0x30e10f80da8167 0x8e406dc5bd09e1 0x5a40ac827482d3 0x4740ce80930336) (w 0x57403241698166 0x474059802702d2 0x26b42db853280cb 0x67406d80651032)) (q (w 0x33606687d48167 0x19446485a91bad 0x369a0aec0b3075e 0x57401d881902de) (w 0x5bc0df415d80ca 0x5be03281699b4e 0x45425884d90255 0x574005819d02de)))) (q (q (q (w 0x16dc26e83728017 0x67408a813f01ce 0x2c4d6881902ba 0x2e059850b00ca) (w 0x19608c816506c1 0x4d42b885e90215 0x2c40ce84f109aa 0x155c08884d90b7a)) (q (w 0x7ac2f880d68167 0x2cc0b3834f01aa 0x352059c0650016 0x2cc158800b0be2) (w 0x31040a9801281cf 0x7d40f981b9036a 0x19400586c103ee 0x13c41d185588027))) (q (q (w 0x12c40cd8061090a 0x15c406d410b8222 0x674009810b129a 0x2cc21f80e709b2) (w 0x5640bc897e8027 0x2e411e80488167 0x27ac1b94049816a 0x36e6df87848173)) (q (w 0x8ea06cc0d908f9 0x5a440c40e7821a 0x17b40c2410b8026 0x42e08581250a22) (w 0x19423184a90165 0x11fc08581110016 0x136413640138026 0x17a085c0130167)))))) (q (q (q (q (q (w 0x42c02fc0cd0bda 0x18467440138026 0x14cc100804308ba 0xac41d089f5016e) (w 0x2064005819d02c6 0x9c00988c9135a 0x18626c8da68017 0xd3413684d90015)) (q (w 0x11fc06b400b8026 0xd341a7801383d6 0x24c08e8e06816f 0x19603281c9016e) (w 0xac2024c29b0091 0x10c4299409386ba 0x7240498049016f 0x444038808f0012))) (q (q (w 0x3a2024c0650582 0x444007815704e6 0x24e03881c90582 0x3a404980730691) (w 0x3c047815700e2 0x3e16081110392 0x3c0fd80af1b0d 0xb0403881110092)) (q (w 0xd340328009011e 0x1a3c1dd40098392 0x3b40614007800e 0xc9c1b684e0801f) (w 0xa8c11840498a0e 0x1961078ced05c6 0x942038c0c91405 0x36e450140738bee)))) (q (q (q (w 0x244239408f987a 0x246447860f0d4e 0x284a049c2f50a11 0xc4c0a040af886a) (w 0x77c0ee82848193 0x3a635a8cf4819b 0x2bba085c1051341 0xa54362410d99aa)) (q (w 0x100c2764111840a 0x4761c184ea8233 0x4ae08c83010c1a 0x2de0e880b71999) (w 0x1914179821519e5 0xa2c5a7810301fa 0xe1c5a68d090312 0x26ac33d86150c6e))) (q (q (w 0x143c0bf82db1a8e 0x1f943f1878b0fae 0x42c0d580e881fb 0x322407e87b505a6) (w 0x1f543f1847f07ea 0xee434d89e881d3 0x351c148806d009a 0x10243c587d702fe)) (q (w 0xb443ea80e90fbe 0x2bc1f7406d88fe 0xb441b383d30206 0x18b43598cf4815f) (w 0x2d3c05780e98312 0x3f6249808d0606 0xe644478535058d 0x18141b986750b6a))))) (q (q (q (q (w 0xd5c48486d10dd6 0x143c19080af07a6 0x2be2f687b105a2 0x174c2ea813906ad) (w 0x18b4203888f0ce2 0x2bc0c48a090c62 0x1ec4145828901fa 0x124c0a385ed0a3e)) (q (w 0x1b42878d73011a 0x32241688a7d0afe 0x2d82057c47f07ea 0x2f44057806d0af2) (w 0x2be019806d977e 0x69c048c1050121 0x32242498cf50d6a 0x305425683c30302))) (q (q (w 0x1b4002806d015e 0x81c143892e800b 0x14f454788270b2a 0x2342d284d509b2) (w 0x1423f8bbf05a2 0x27c426583ee80db 0x1b4057c2d109aa 0xf4a036c47f000a)) (q (w 0x6ac33a40fd85a2 0x4e605485a48217 0xf0c2d2857515d9 0x17a002c00500da) (w 0x2cc002805f82fe 0x1f52002c00502fe 0x13aa036c7e319ea 0x46424f82b30936)))) (q (q (q (w 0x1b6359806c827f 0x50604682910099 0x55e0f481eb0321 0x3222080c1010315) (w 0xe943d2415d88c6 0x1074011416583ba 0x16f427040238702 0x35a20b3c4d509ae)) (q (w 0x4840184169800a 0x1e5a0bbc46302df 0xbbc2948207048a 0x144c28c80750612) (w 0x21dc08981d106ae 0x1acc143874b0cf6 0x2bc4218803d0d7a 0x8142998cf5115e))) (q (q (w 0xccc3ee8bc30d8a 0x5c0a18c8900fe 0x17cc0a4803102ee 0x1d943d8884d0642) (w 0xd7c0198bbf029e 0xf60a788610eca 0xf442d8579177d 0x1f9423f81690066)) (q (w 0x3b4082815c807b 0x21844d082fb133a 0x1f941928321007a 0x9ea01ec47f0292) (w 0x27ac29940759236 0xc40bb816f1782 0x147a018c2b102fe 0x20bc0978241133e))))))) (q (q (q (q (q (q (w 0xcc5df87e50062 0x54c147872a80ff 0x20bc0aa874b0a3e 0x32245e3840119ea) (w 0x18b447886b300fe 0x21343f281890c66 0x5fc4688033177e 0x15e442d407f8066)) (q (w 0x1f944308bbf00fe 0xf423f81690066 0x13ac10d80ac80ff 0x12c421c882f09ba) (w 0x32243a5851d0912 0x1d4076810501e6 0x1f9443087cd05f6 0xf623f803d00fe))) (q (q (w 0x10841c983dd0449 0x4841e4878c80eb 0x1fe23183a10236 0x1aa41dc88f118d1) (w 0x2a72089c0e105da 0x24c435283f312c6 0x31e4089818300da 0x1f443ed87e317a2)) (q (w 0x52403f8c890fba 0x3aa036c0330382 0x12e431883b90d4e 0x1f743e887db1a12) (w 0x7040a4807f1912 0x15c00340eb8066 0x1e5e383f3079e 0xc02bc1531785)))) (q (q (q (w 0x314c08180070d36 0x1b407580c50306 0x52403f8c890fba 0x1f6c3c587d702fe) (w 0xcc3e885eb0382 0xc601887e280db 0x45c413863904f5 0x135c2ce84d901da)) (q (w 0x1b4158803117a2 0xc60b4847f007a 0x5fc5e888d101d1 0x1fe0198c890fc6) (w 0x1a741dd800107c9 0x2f1c1e782ad0d1a 0x23c431886a70f3e 0x123446881870c66))) (q (q (w 0x1f5c0bf8915092e 0x1f743e885eb0fb6 0x12ec38a40018066 0xfc40e981d7104e) (w 0x31bc2fc8c0881d3 0x255433880e916c2 0x3a63ed86330c5a 0x314c07488d10311)) (q (w 0xc4644807f0002 0x5a43f1803300da 0x60bf847f007a 0x2003c103000d) (w 0x4a000c03d0bda 0x2bc2009c11501ce 0x4c18580670bee 0x4e3da87e30faa))))) (q (q (q (q (w 0x4c2de823f0831 0xee41e480470fa2 0x118c1d084f901da 0x11fc01e816901ae) (w 0x2272009c1490002 0x1f5463c803183b6 0x1a8a019cc890fc6 0x1f7410983e506aa)) (q (w 0x1ab448285b918d6 0x52c00f867100f2 0x209c3a98cd3045a 0x41401981c109b2) (w 0xf40a480131912 0x1f6c3f1878b08fe 0x416987b502d2 0x122422884c68027))) (q (q (w 0x34c30385d3017e 0xcfc2fb820d111e 0x284431888270676 0xf40c3827b1b6e) (w 0x1f6c3f1878b0fae 0x13e400982d30f6a 0x5a4000847f01ae 0x287c26e8752803f)) (q (w 0x122425884390faa 0x3b4079851d0e6a 0x1ed401e847f003e 0x16a00fc00105a6) (w 0x1a9c0b989c703a6 0xcfc2fb820d111e 0x9ec6db8631104e 0xcc0828a2919ce)))) (q (q (q (w 0xb4c009801f1912 0xf43f187db0f6a 0xf42f681690002 0x10e44d783728003) (w 0x61c0a482ec8027 0xac44f5848e803f 0x136402f80008067 0x6000817f04da)) (q (w 0xf630a80cd0099 0x13617b829706b5 0x202dc0890201 0xee4633405f806e) (w 0x1b62a0837280cf 0x12615884d70091 0x1c2200fc8a3003d 0x1e45c0407f86de))) (q (q (w 0x1194275859f0d7a 0x283407684790912 0x124c00f40898562 0x49a00fc3c319ea) (w 0x64a05fc53d1816 0x2a40be40d39622 0x2a3c29940a98786 0x2fe16880be81d3)) (q (w 0xb4407e8a7d06e5 0x406082801e81d7 0x4ca081c1e30221 0x151407c4111886a) (w 0xb8415e837081f3 0x13c107808705c6 0x10e406c8012809f 0x62a009c37306fe)))))) (q (q (q (q (q (w 0x18dc3348187009e 0xcdc1da8ae281b3 0xf0c4d385b915aa 0xf846fa4113807e) (w 0x46e200815a822f 0x1c2090c44b04fd 0x15144ea407186f2 0x347a097c4210b4a)) (q (w 0x2c653413383d6 0x29405182828287 0x2962a283728147 0x6a011caa30045) (w 0x53e244849508f2 0x175437d88eb09d1 0x139c33a41558a56 0x14ac16d82d31186))) (q (q (w 0x26520adc20f0fc6 0x83c0ad88bf0646 0x230c33888990522 0x36ec18e88ce82b7) (w 0xde433d86690fa2 0x83c69988ab0dfa 0x57624982fb0a56 0x11fc5b0815b1195)) (q (w 0x564089415b85f6 0x6f40e280ad1786 0x56c2a4800117a2 0x2d840ae88ca82d3) (w 0x56c0a1816917a2 0x1ac37f415b9aea 0x352035c2fb0eca 0xf0c1588047143a)))) (q (q (q (w 0x6c4508030808f 0xb6c3f280470063 0x37a023c47f05f6 0xf0c0228063160e) (w 0x257c5e14045807e 0x56435e81130cf6 0x11400d806b19ea 0x416d80470bda)) (q (w 0x11617d815b0a92 0xc617d82db0061 0x21dc1708a951315 0xba023c20f120a) (w 0xd6c5a6813f067e 0x11c33886b319a6 0xc406b82b109e6 0xbec16d878b0fca))) (q (q (w 0x1145df814708fe 0x245e1402f9196 0x19c4669895f104e 0x35c15884f3008e) (w 0x2623f82fb05b6 0x346c18e899f0e35 0x1c445584010a52 0x2400d83ad17fe)) (q (w 0xbc2f687b1041e 0x11423f8bbf1196 0xbec0ad854905b6 0xcdc54d400997a2) (w 0x3b416088fd005f 0xbec46782e10546 0x29c421e403182b2 0x174c10280ff08ae))))) (q (q (q (q (w 0x1bcc676847508e2 0x199c48288b30d56 0xbc3c640458cca 0xa8c07685ed0582) (w 0x11446782e10062 0xc3c0898bbf0fba 0x2b45e1820f02b2 0x70c092847f1196)) (q (w 0x124c17d81bd038a 0x6742a480010aa6 0x35d45e880090286 0x600086808013) (w 0x31c3ef81031875 0xb84191801d00a2 0x83c45f871b0506 0x19c443b89051132))) (q (q (w 0x2d8414882fb06b6 0xb54019401d88fe 0x274170801b01da 0x209c6698671120a) (w 0x7405084d90616 0x11fc46582fb041e 0x4004855305b6 0x1b7c0518588803b)) (q (w 0x2f0c36788770c2a 0xf0c27980970a2a 0x15a017c2910b16 0xc2c0178bbf038e) (w 0x2d84107852b1106 0x50c00080091196 0x10cc390402f803a 0xc6143828f1bfa)))) (q (q (q (w 0x136418581b50159 0x400e802f0142 0x2f82000cd750012 0x442004c0c9158e) (w 0x762dc89a700f2 0x72017c0770881 0x1792028ca290292 0x15e2a7807f014a)) (q (w 0x67a015c48b0055 0x1c6402b807f0ae6 0x3e42c940638e72 0x2035c5ab033e) (w 0xf0c09c4001806e 0x1de1a984ec80e3 0xb410f822905d5 0xdd45c3409785a2))) (q (q (w 0x276076810f08ea 0x124c5b08243177d 0xbec5e882db0036 0xb6c04b82d10b16) (w 0x4002847f05fa 0xadc07d40979aea 0x14f419b8aab03f6 0xb4407e80eb07de)) (q (w 0x1c0c03b83588143 0x25a03bc6710d66 0xb6c000847f0142 0x28e05080ae812f) (w 0x11fc16d8001012e 0x13ec11b8aaa812f 0x42052c2d10442 0x5140558319046a))))))))) (q (q (q (q (q (q (q (q (w 0x3b4591809c8023 0x2ae16d82070022 0x51469989170139 0x2ac27d811f0a52) (w 0xb440e18493024a 0xb6c0528143033a 0x2c0698bd105f6 0x11fc00282fd012e)) (q (w 0x11fc0508d750002 0x11fc05182db0002 0x28c2000c00105b6 0x2002c543156a) (w 0x153c6874001806e 0x25e2b5839e806f 0x36c0d681510e55 0x11e204ec19d0f0a))) (q (q (w 0x136c15040a1896e 0x16043a784fe8147 0x26840008d688157 0x2b62e784108003) (w 0x202fc05f0d01 0x9f2000c05f069e 0x18440c405f83ae 0x2be08c811c80c3)) (q (w 0x2064c31b0001 0x94c00040d5855e 0x37e12b800081af 0x2075c2d70001) (w 0x5ac00040f982da 0x3f60b1800081f7 0xaa2087c3310001 0xd2c00041118192)))) (q (q (q (w 0x4661a680008227 0x208ec32b0001 0xcbc000411f865a 0x4e61948000824b) (w 0x23e209fc3470001 0x32428241458192 0x54620d8000828f 0x20acca4f0001)) (q (w 0x324647415b986a 0x58e064834282bb 0xdaa0b4c5770001 0x3241b8416b8192) (w 0x5be064862882db 0x20bbcd2b0001 0x3240b941799ade 0x5ee064860682e7))) (q (q (w 0x20becd030001 0x1134000417f84d2 0x60e13580008303 0x20c6c0c9042d) (w 0x32407a41939332 0x604f800081eb 0x362027c0c9009d 0x12c0b0409f8192)) (q (w 0x12e158805d059e 0x36e413b849302a9 0x1763bf877b0f06 0xb3c22983d30b89) (w 0x212c1b2880a8193 0x32c49184930f06 0x2cec3e640d98036 0x34da0aac4d90ea2))))) (q (q (q (q (w 0x19a463580f500b6 0x14ac4a7405b820a 0xac42c18a4881eb 0x2df4257851c82c3) (w 0x4dc641419781da 0x6440b081350b76 0x12bc26b82b108c6 0x4de1b789cc826b)) (q (w 0x4320b0c90b06ad 0x30fc3c2419985f6 0x19c42c4855c8337 0x67e319862d12aa) (w 0x308440682fb0349 0x364c3e68785109a 0x9c6ca8d810bd2 0x69627e83b5114e))) (q (q (w 0x15602c80550d2d 0x69e1308b9f02b9 0x6361328b9f0319 0x213440681051bdd) (w 0x229c3e688930f0a 0xed40138d810bd2 0x27402041b389fa 0x6940d985e9013b)) (q (w 0x1e421283fc8367 0x203467d872a836b 0x2e6c40841b98f2e 0x1bbc319824711e2) (w 0x6f6082820f15de 0x9c6c081991b29 0x2342dc880c837f 0x13f40df81c180f2)))) (q (q (q (w 0x2b344a441bf8bd2 0x1e5c08281bd0a8e 0x5f42f480271b02 0x6e20e1c20f09fa) (w 0x6fc0e1808d00f6 0x13f40be85e9041e 0x1e142f4884d076a 0x6e60d985e90a76)) (q (w 0x10406d81d31a09 0x6e406dc5e9030a 0x7fc61241858366 0xdc12d82328367) (w 0xbe44308d050a9e 0x36042f4810d0332 0x17a427e81c1004e 0x28ac40640378532))) (q (q (w 0x6cc4538105048e 0x17a427e80271b02 0x17a4426820f006e 0x17a43c283b5030a) (w 0x36c01bc5e90f9a 0x17a404e81a481b7 0x11da01bc0db006e 0x1e40de406580ca)) (q (w 0x2ffc4f289910802 0xb8c2cd847706ea 0x28a4318860f0d4e 0x1e143e68105041e) (w 0x17a40138d81109a 0xde01b8149076a 0x1341d281a718dd 0x77c0b2409d8522)))))) (q (q (q (q (q (w 0xde01b84fc81b7 0x174c2e884970571 0x230c2cb82a710b2 0x223c0828bd7111a) (w 0x2bbc31686710c62 0x219c1ea805482cb 0x18ec1cf86db031a 0x31bc14082f104c2)) (q (w 0x210440688931186 0x364c4aa86530ce2 0x18cc31681f10bd2 0x1560828aef03c2) (w 0x171c02a80270035 0x59202ac5530a1e 0x36543d8881f05f6 0x143c02a85e9004e))) (q (q (w 0x15601b819b006e 0x4142f48099081d 0xae204cc0270036 0x22345318497054e) (w 0x365417d809117ae 0x41457781e10c62 0x15fc28780270036 0x66c02a80370132)) (q (w 0x2346bc4055806e 0x13f401b819b00aa 0x98404b856480ab 0xa0417d82f1048e) (w 0x1ec44498c6f1186 0x18b44aa86530ce2 0x364c2878aef0c66 0x17a440f84fd0786)))) (q (q (q (w 0xe3c47e4091804e 0x1e42dc899101f6 0x13f401384a50122 0x24601b80550bd2) (w 0x6c41781011b29 0x17a401380710152 0x1c62458076804f 0xdc02a80270121)) (q (w 0x1b541e884ec804f 0x5202ac03f003e 0x16e41c7842501f6 0x5601f8991167e) (w 0xdc0cd802709f9 0x422013c1130a76 0x2bc144828b0256 0x1de33886b3006f))) (q (q (w 0x246684891301c1 0x1e0628379000d 0x14042818bd91071 0x1d2c0a9872a8133) (w 0x1d240a987288153 0x17a40548040818b 0x9c0d481ad004e 0x35c09f810e804f)) (q (w 0x9c2f4878481af 0x2ecc6e58c46804f 0xa4463780530cf2 0x1d14705872c80a7) (w 0x3860af82f90e96 0x3ee623822f0e71 0x64a080c37900c9 0x46401341098786))))) (q (q (q (q (w 0x87c0c08122804f 0x28d40c5410f85a2 0x11d4356863700b6 0x148c5c3820706ea) (w 0x6c01382d105fa 0x43e016810e80b7 0x48e6e48c470279 0x241451a808d01f5)) (q (w 0x230c1488671111a 0x30450f816a81f7 0x1ce403e880d0412 0x1e5431686210f22) (w 0x19d40408087011a 0xa44461888d0ce2 0x18b403b407d96fa 0x216c3e38aef111a))) (q (q (w 0x201c3a288390f4a 0x6c03e88051052 0x25c14f407d96fa 0x91c13082c312aa) (w 0x3314470863303ba 0x9c0468d0918ee 0x1ee204bc2910a1e 0x3702060c73905f2)) (q (w 0xbf403e80c1012e 0x2064013810f16fa 0x4ac6b084108257 0x9c08782d10b8e) (w 0x1f640c807c8257 0xdb4006853f089d 0xb440be83df0042 0x1e4400c8738801b)))) (q (q (q (w 0x19ec31b86230ffe 0x284c3568081011a 0x1f4006843508e6 0x4ac599825500b6) (w 0x2df400d82fd1032 0x682006c027021e 0x1409380830a82 0x9c1688093000b)) (q (w 0x21640d587c68033 0x342444686310522 0x230a010c027011a 0x201c3dc880b0216) (w 0x8601382fd0042 0x14fc20280d50ac5 0x29f405f844f06e6 0x2ccc059802102fa))) (q (q (w 0x43c5be800d0032 0x2eca006c02705a2 0x19ec0468903132e 0x48c3dc40199186) (w 0x19c431680190e72 0x30043ba40199186 0x19e447580190ee2 0x440c800d1186)) (q (w 0x1acc6004019804e 0x342463b862d1766 0x14740778b6c80b7 0x9c02d80ed0562) (w 0x9c000808d0522 0xbe43b5405b8182 0x6402d807d8e5e 0x213200cc819001a))))))) (q (q (q (q (q (q (w 0x83c3a08831006e 0x23444689111766 0x342431686b30ce2 0x1ccc01b87cc80b7) (w 0x33402d87bf0f7a 0x18b432986710d66 0x2344468d090c66 0x3f450f872c806f)) (q (w 0x1d2c28e84630912 0x3b401380f30e7a 0x16e01b8027004a 0xa1c147806b0e25) (w 0x1b644bd853880d7 0xd5c3d385f70d8a 0xa2c36786fd0ce2 0xb84561809f120a))) (q (q (w 0x311c401880d01e6 0x1e443fe87390f72 0x154c013805b0ffe 0x241403b405b8afe) (w 0x642041c90d05c2 0xac4151804709e6 0x9c03b890505ba 0x83c3c287770ece)) (q (w 0x2bc0428294808f 0x19e444c88eb0506 0x3dc023835b0ce2 0x1e14107808301e2) (w 0x1dc43ba876b0ef6 0x16c3b387770e5e 0x91c6528372808f 0x83c15886ef0b06)))) (q (q (q (w 0xbbc01382f90e82 0x2345998027004a 0x2e40928ca480b7 0x3b403bc2b108c6) (w 0xc7c03e802700b6 0x640238b330182 0x660068819004e 0x200c04f86bd13cd)) (q (w 0xdc3fe87390f72 0x83c0414037804e 0x1dd43b5877b0f0a 0x1d9c3bb872f0ee2) (w 0x4043a04037806e 0x26d4353860f05f2 0x1ccc0d187c2808f 0x342431880470f7a))) (q (q (w 0x2df401b80c100fa 0x3440c80190036 0x13644fe87508033 0x75401840378f9a) (w 0x373c1078dc3068a 0x19c41ab80371222 0x3ec63d888d0c5a 0x313a018c08d1a12)) (q (w 0x9c0188195004a 0xd5c26c8cea8063 0x65417089050ce2 0x6401887b9188e) (w 0x13643a64031801a 0xb84482867113fa 0xcc5be40378f0a 0x1dec107803701da))))) (q (q (q (q (w 0x6401380310ed6 0x2c439d4031801a 0x1aa019c2f9008e 0x55414887c709aa) (w 0x18c431686710066 0x9c0cb8b331a12 0x3401880c11666 0x2cc018807d0032)) (q (w 0x40a006c1130032 0x72c4cd4019810a 0x34415187568063 0x24e40468b430052) (w 0x2bdc0068cff001a 0xc2006c119001a 0x9c39e87bd001e 0x9c0b3400f8016))) (q (q (w 0x230c541800e8067 0x2ccc23c84890002 0x3e013800d0226 0x1c7404d80eb0051) (w 0x3b401f8c7b0112 0x11e01382b1141a 0x16e00681170b7d 0x34c203ec2d1114d)) (q (w 0x1f4018c0d10062 0xdbc0364083804e 0x1b601385e10bca 0x1f408980831685) (w 0x44c02d8b7d004e 0x163c51e405b801a 0x47c16c814f05da 0x6c1f5802906f6)))) (q (q (q (w 0x44c05680230b92 0x9c05680d1004e 0x2b401185a48107 0x2df404180270226) (w 0x34089805b0b92 0x16e1588a1c8047 0x14cc2ac82c901c1 0xf0c0a88d011932)) (q (w 0x2772041c03f004e 0x1e44d489490d76 0x3264041861f083e 0x9c1e181511a02) (w 0xe4041c00d007e 0x340402d8b7d1932 0x44c1e1803f02a2 0xe60068023004e))) (q (q (w 0x1dac3bf8bcd0ef5 0x16c5be80390e5e 0x44c1e181511a02 0x8c006803f004e) (w 0xef428583f88073 0x3ac283838d05d2 0xac40c0819117ee 0x26e01f80270226)) (q (w 0x26c5be80311685 0x34089803909f2 0x7cc06740398046 0x37940a88c9903ee) (w 0x9c01f83c304de 0x24c04d80aa815b 0x9c01c80ad09f2 0x3a011c023001a)))))) (q (q (q (q (q (w 0x2ccc05d8167008e 0x9c00681130046 0x5445d484c6801f 0xb4403e83c3002a) (w 0x2e3a00ac03f004e 0x257464f840115fe 0x36f403c8b77050e 0x19d435a8757071e)) (q (w 0x12640d582a301d6 0xc456880d10052 0x545a180270226 0x3c00d8b7d18f6) (w 0x44c0118b33007e 0xbf467f400f801a 0x131a007c027001e 0xfc1e1810900b6))) (q (q (w 0x8c0068015804e 0xe427c80c88073 0xe60138023001e 0x223c353849902e5) (w 0x18c40f88c5b0512 0x2bbc5eb810d111a 0xdd412a8914808f 0x16e44c882250292)) (q (w 0x26e1e181130036 0x1e4086804713b9 0x6c59980830136 0x1f1a041c00d0226) (w 0x2be45af87bd044a 0x1f2c10c8713003e 0x54404187330f86 0x2ccc63d801b0786)))) (q (q (q (w 0x3c013800d0226 0x44c011803916fa 0x23ac08d83fc8107 0x1d4333837506f6) (w 0xa8c03c8a510dce 0x34401480470932 0x2d0c089803115a2 0xe400d8b7d0106)) (q (w 0x44c011800f1666 0x23ac2d34031801a 0xde01b82e10cce 0xac408489c10cdd) (w 0x3b45be8cff007e 0x1dac3bd820f006e 0x2ccc00780310e5e 0x9c00681130046))) (q (q (w 0x281a006c11900c2 0x234077400f83d6 0x1dec40188250047 0xde1b4884c8063) (w 0xf0c084805b1a01 0x2eca01cc027007e 0x152023cc5b003e 0x27c202ac62d0d66)) (q (w 0x12dc1fa84e107b6 0x9c1688093001a 0x37403e800480b7 0xb44089809300b6) (w 0x56c0754005804e 0xb441588191005a 0x319469b402d804e 0xbf401086e31252))))) (q (q (q (q (w 0xa44162405b804e 0x1ef43e689230f8e 0x1f402d81050ea2 0xb400d802705fa) (w 0x29f405f837280b7 0x18601382d107a6 0x208c4a486571a21 0x440e88bc51352)) (q (w 0xfdc1038b2b0a52 0x4cc1b98389151e 0xcdc4f883c90782 0x29402d807d07de) (w 0x6c06983d300c2 0xbf41688005005a 0x16e00680270226 0x2f43378c650cd5))) (q (q (w 0xe40ad808381da 0xac428e824f0002 0x9c0068175096e 0x2be1b681368137) (w 0x1dfc19e88791315 0x2c60828947187a 0x2ecc3ca89811051 0x23462340b98eea)) (q (w 0x262a05dcd23111a 0x250c4238aef1116 0x203205ec77f100a 0x6dc1488755058a) (w 0x19c42048886817f 0x306148862d033e 0x203467582ff0765 0x14a40608d090f22)))) (q (q (q (w 0xbbc17b82f10bca 0xa44248848b0176 0x36e447740c1817e 0x34d2060c0c1067a) (w 0x4344a4820505e2 0x1e946e78839017a 0x2e4060877f100a 0x21460e40c1804e)) (q (w 0x1dc46dc81030522 0x41c05887750efe 0x9c082894701fe 0x23c05f81e48163) (w 0x153c1e082ed0292 0x2c405c80c10912 0x26c00d8553001a 0xe143dc408f80b6))) (q (q (w 0x1e1c3df87bd0f8e 0x18ca047c08f0ed6 0x2c6684840912ae 0x16142fc818d00a5) (w 0x252404f80810dd2 0x200c3ff8791101a 0x179429480b1188e 0x2ec17782f705e2)) (q (w 0x6c01385530522 0x372c366405380b6 0x14a469c85e48163 0x1dec3b880b117f6) (w 0x26c00d80b900a6 0x64676405380b6 0x36e414880b1183a 0x3fc08387750ee2)))))))) (q (q (q (q (q (w 0x9c0298105128e 0x26c00d805b0aa6 0x97c1788ada8033 0x1bbc63b8911040a) (w 0x2f40828aef03e2 0x1e944038dcf1072 0x14e013877f100a 0x26c00d85530032)) (q (w 0x23c26e854f00b6 0x5044cb4019801a 0x1efc3de87c70f72 0x6600c876b0f0e) (w 0x7402881250f5d 0x1ae429b408f8786 0x1c3c37685f909da 0x26a40f6808f0f0a))) (q (q (w 0x26c00d80af0b5e 0x7ac50d840100b6 0x9c0a888a7007e 0x1592047c0190786) (w 0x13141f18559024a 0x337a058c00d0a9e 0x1dfc6e78725020a 0x26a404d801b011e)) (q (w 0x16c05880af0b5e 0x229c01f81eb1436 0x641e1802702a2 0x1efc0018b34811f) (w 0x7b4389876b0f0e 0x2c405785af011e 0x5440f58a1b0802 0x6445383c3007e)))) (q (q (q (w 0x16c013809b0036 0x93c0ad81568033 0x9c00681750562 0x13ac03889fc811f) (w 0x20c4426875d068a 0x26d433886b30202 0x18c4316860f0d4e 0x2341bb8d0903c2)) (q (w 0x16b46524071820a 0xbbc0318057053a 0x33ac2e181610e32 0x4a40138071188e) (w 0x6c08280ad001a 0x5dc62b4063811e 0x2da038c20f1b86 0x434400871900f2))) (q (q (w 0xc5463d80711222 0x9c26e805705de 0x6c08280ad001a 0xe740964071811e) (w 0x1eec23a8dff0d42 0xde4034869b0d5a 0x1e543fe8341013e 0x1e643ac882f104a)) (q (w 0x41403880631042 0x171c0068129004e 0x18e047801b015a 0xa1c6d484011269) (w 0x21dc0174069925e 0x16ac276836f0d66 0x2f146068da90802 0x34297834100d2))))) (q (q (q (q (w 0x38a034c771004e 0x13dc5e2870f0816 0xc545f080d702ee 0x1d3407e84dd00ae) (w 0x1dec3b8820f00d2 0x18c61e87850eea 0x2b400680270a5e 0x44c047801b0032)) (q (w 0x18f405a406380b6 0x29c065813b0d5a 0x175c21a83e90076 0x27d461582871592) (w 0x79c6ee85910b1a 0x37c08e81250272 0x5a40a880b1048e 0x29f42b983c1194a))) (q (q (w 0x9c00684890a9e 0x44c047801b015a 0xbc43c89fc8077 0x3403f836f05de) (w 0xc445aa402f804e 0x1c4a034cc170b56 0x1ac1ac80690376 0x342978341005e)) (q (w 0x102c072402f804e 0x35c0bb84f70e26 0x137402b831516aa 0xde4017875101fa) (w 0x1ee43e187cd146a 0x14bc031876b0f7a 0x2b4047801b0076 0x3401381130032)))) (w 0x1980b6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131955824672880),(1,15975330746489054158865),(2,16712032487),(3,55497419014480169914902541066792263694),(4,41376602795179631681776243646213005342),(5,1761313),(6,152),(7,1058459721684566150),(8,614083548195174838264646516872),(9,968390482010407065),(10,136355214188751),(12,1121525514865197088),(13,14362787926),(14,581894386057327857961223323679),(15,581894384839842749094849404950),(16,41210936229538909992009540612120641558),(17,7748141471047520354335),(18,118209714733110),(19,115),(20,1917106),(21,33853797202363193859080249),(22,15772475607),(24,569520125665733685037633421344),(25,15503990999),(26,136904634540134),(27,15705358438),(28,131957167677647),(29,9187564045425606074526),(30,15975330754185635553294),(31,1695883),(32,123155906527265),(34,423331371335540864638721484565448774582327),(35,337599158723456006205544379510232677867542),(36,1121523315909517426),(37,9150602992285438263410),(38,1441214006856851488),(39,767557282543071781576851505167),(40,708172734500528820218369409055),(41,39881505337842624211356447292533432352),(42,47691084968259948316869169986203279382),(43,9187564028380088311922),(45,1058472921058754592),(46,5030631862445306753812415889727518),(47,8892344040315849678878),(48,132506923622582),(50,7261949482789720653150695157325846),(51,1504313881274138655),(54,1121523315305447608),(55,12214255649),(57,37783396411919996125904928),(58,74962293200719308578742414),(59,8892389107652164239474),(62,1080993118689026162),(65,304928727942115196528910400144858348920864),(68,69823399115004331484774431),(71,16712032471),(72,299612622925977310126928027670),(73,136904366006386),(75,4766938221428236303729849838854166),(76,24698028133),(78,53175245398903426822932585592702386208),(79,130870426294833414276374550),(80,1121523315238363289),(81,1040445323913339022),(82,74962256311735307656568946),(84,123703379820560),(85,75264524655622965134262479),(86,136905372819663),(87,9187559539076260077682),(89,15100788769),(92,4868347825001918953393396067336214),(93,313094008879793582498460152479569089388566),(95,510078448461942701999125684246),(97,127008022642802),(98,1117016410699268112),(100,136354610208882),(101,846820507706706249576388157522),(105,74962071826276326110314610),(107,1058443780578058394),(108,56829527426906984994210541569772888146),(109,20268843043),(114,63472184558449734371762190),(115,8486470661086244921458),(116,127008760971421),(117,98415552807026),(122,108505704541429080049254448),(124,1269899),(126,1286299),(128,886468442723354571917809344534),(129,4206335084793312657414),(134,26296202859673312393682958),(136,1378164161628233746),(137,183),(140,159),(143,1466523),(144,118761685459091),(151,1121528814071718095),(152,14295646322),(154,41376886882631254195701503049010987122),(161,704545),(162,10537361542),(163,526949196901974034),(166,1121523315237953650),(168,13557194866),(169,15100747921),(172,14094516363),(173,15772303499),(174,11143175551486863441958),(176,26296350438138847948963871),(177,307039355139001662269479469084),(182,4206091864025759563782),(183,4206235996806088712202),(186,1121514514984001650),(187,1085496714423672977),(188,129207784521867),(189,282280554021248159845097685010),(191,1917109),(193,1917075),(199,299615645461887276137289482254),(204,36573216024530230370885646),(207,86749282697123745713487904),(213,127247965455200005283831830),(215,1008919576832491553),(218,1085481322938507279),(227,4169428079254035685393),(233,132506251927705),(240,30238918754318),(257,67707483562114764608946209),(275,1589839395790716960),(277,289711822990003856170797113378),(278,36573216047057574356574222),(293,1080987066475348001),(294,32342455257716895141478406),(296,4464634536726639345696),(305,131951999451169),(307,12323339334091253866566),(310,10604478497),(315,1116992773749678110),(316,1441283831818059808),(326,1823976541990764550),(341,128107534303346),(344,14430134386),(346,86446829890320395137187862),(351,1099002567986659442),(360,129208120270962),(364,134705409581170),(370,124808731189362),(382,1058472916629209118),(387,2434136757675242939008448914014232),(395,614085966046773494987933089822),(410,4169432588351825379360),(414,11806627861684728102942),(433,50180385232885341968700090921890496518),(439,136905641074802),(441,14228750536),(443,3579060206902842753046),(445,15705309280),(463,61146921975065661993044060364001869858),(464,118211057238130),(472,8892366588004559020166),(489,15168348274),(492,113813212414094),(501,9187564044875917443254),(503,9150643533480191475826),(524,118761685827698),(531,9187564043226246914162),(540,119311441690777),(548,1117016964482875506),(552,118761685311602),(556,7261716728910819203424703360581662),(561,118207835979890),(602,123709286916303),(605,270233571908861969),(611,1116972981198831730),(636,15705358563),(653,1013428123927109746),(654,118761685434482),(663,1121515066619011186),(679,136903761952921),(689,98968060395688),(732,129206509060238),(737,32987429388305),(775,3449143),(778,3547439),(786,1035951070201561121),(790,3383583),(795,3547423),(809,3481903),(823,711649014735487006),(829,3547457),(851,3449175),(853,3514711),(860,3023201),(881,1117024661197946937),(883,26599578080273431238426646),(886,508960088233607185),(887,1549697656571709014030),(964,819735405792378934),(970,1008919576832638991),(973,1008886590141939808),(977,1085496168627699916),(1038,8486204914619946098710),(1081,202317723664464),(1083,3383655),(1088,9150621011627119288416),(1094,2066251526631850164238),(1095,3449209),(1096,4464621029226359226400),(1101,2914918868503589281814),(1109,36573843430029008950460454),(1119,1360143716006101034),(1121,175929444204576),(1124,123155906691105),(1127,1396182408629731366),(1131,26297162157928486757777430),(1135,616566985314505793359047762065),(1136,2213825479221526577166),(1141,3514721),(1143,176478126473248),(1144,3481935),(1154,3383607),(1155,36574286156372784414244886),(1160,23878351220444054044270614),(1164,2547999),(1166,1292563332980850710),(1169,9150593984536427307062),(1171,3514655),(1172,1117015865104793657),(1175,270242368471695374),(1176,3383631),(1180,15705161806),(1183,8855364996965891448886),(1186,128653330300989),(1188,1771058585456223633422),(1198,1040445877024571527),(1202,65288783476248604570755208),(1208,113812742193233),(1214,270242368740130830),(1221,1612345298024710199),(1226,4169216392477416931360),(1236,16107307057),(1242,3449191),(1247,128657893105695),(1270,2066283061725987340310),(1271,819734300642762767),(1274,14094540954),(1277,16926990841650492131688462),(1293,114363102478471),(1300,10551929453568162258970),(1306,927841589400092687),(1310,1121530463808970968),(1322,297137347494716231541116469282),(1352,26296350438138848754270239),(1384,16644915320),(1403,1917111),(1407,12987052816778589241376),(1418,1121523315305160857),(1429,116009685147786),(1439,129206576603278),(1441,15704965174),(1478,8892339564757392293904),(1497,1035951071812124711),(1506,113260302041103),(1515,26296202859679909463449614),(1520,810742502202261534),(1533,13208337187767973437495),(1535,1035941172315086919),(1550,31133049948876931300982798),(1551,9150666051479267508390),(1554,1080993118353195178),(1556,1053967120931905690),(1566,8486430102296889712670),(1571,1035941176207327271),(1576,1008905284121591904),(1581,1117019163639873575),(1586,4169401053255070638102),(1588,12322888959833657655327),(1589,11437373169657520111647),(1591,175929444237344),(1595,2914801757321091604502),(1597,30788406132753),(1610,1040445877024596103),(1612,129206576603271),(1618,132506923409578),(1634,1771076599854733115406),(1654,13208332681419566997559),(1656,1121515067961442473),(1658,1585333595798167584),(1663,15704768542),(1664,1080993112984207494),(1668,1288072926284996630),(1675,15238032978630190686263),(1683,128652659474566),(1688,16108044400),(1689,13872496536165609562167),(1691,1117005969499996217),(1693,9187311809207024689182),(1755,16926990787607296603275286),(1756,8855364983771751915550),(1772,1117015863494377505),(1797,1441220607818858525),(1803,1288072926217846806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568015 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3428e84510105 0xbe01382b102b6 0xcf40c484eb0f29 0x1b3433d863711d6) (w 0x121c1ba898b0d9e 0x12c26384f3022a 0x10e426e89f50292 0x56c018802f0912)) (q (w 0x9c158800101ce 0xbe02d8019001a 0x34dc17d8c5b18ed 0x41405c82910176) (w 0x1743ba40318036 0xbc00d80530062 0xbe00c805b0aa6 0xa4449f818f0035))) (q (q (w 0x1f1c3dc87c3146a 0xbc3de80250f96 0x9600c805b004e 0x194c33882f10139) (w 0x524319862d1b6e 0x14441f87ad10b2 0x4142a9801f003a 0xb2c040816c803b)) (q (w 0x26546db8907002e 0x22043cd8161021a 0x74494882d1052 0x54401f8105008e) (w 0xe400d80270786 0x1e0c2498890803b 0x9dc3ba877b0efe 0xcd42008a1a803f)))) (q (q (q (w 0x1f1c3e187890a56 0x743de87cb1246 0x54401c801b003e 0x9c01283c3007e) (w 0x1da00ec01900b6 0x131c22881150956 0x9c15880e702b6 0x8ac2e9401f801a)) (q (w 0x124c1168d330176 0x7841bb884b05f6 0x3424318888f011a 0xac23a4025820a) (w 0x83c1bc8bfb1222 0x10d40728403004a 0x18c435389b501b2 0x6c082808d1a12))) (q (q (w 0x11d42fb8bfe804b 0x124c35686fd0ba6 0x200c4058161013e 0x9c0128d37188e) (w 0x7c00d81050afe 0x9602d8019003a 0x24a45d989110ff9 0x7c00d8105004a)) (q (w 0x9602d8019003a 0x1e0c3c28073062d 0x94015c2770eea 0x6400e801f0036) (w 0x89c128402580b6 0x1c0c4402f89d6 0x1af435986371262 0x1f0c51a809119ea))))) (q (q (q (q (w 0x1e1c3de87cb0f72 0x7c00d80250ed6 0x7400c805b0aa6 0x54402a8050803f) (w 0x9608280270786 0x1e6c63d8b8d1435 0xfc08280251252 0x6c01383c302a2)) (q (w 0x124c0174025802a 0x6c012802a805f 0x6400e801f002a 0x10940018712804b) (w 0x1e2467a8a1b0d7a 0x1e1c3df87bd0f96 0x5400d80250ed6 0x7c1e1803f02a2))) (q (q (w 0x44c00c8027003a 0x661308a54802b 0x241400ec04f1451 0x7e08280270c5a) (w 0x5e2012c8ef1c15 0x249c00e402b8792 0x9c32886550c1e 0xcfc183401d820a)) (q (w 0x2384446820b0676 0xc600681291292 0xe662d8c771015 0x2344828c4705c1) (w 0xbec461888d0ce2 0x2cfa01cc2910072 0x252403c8bc5096a 0x130c01380af1352)))) (q (q (q (w 0x540068153000a 0x91c6528056808f 0x2f1408686ef05de 0xd41078047015a) (w 0x54c0028027020a 0x340201ac015001a 0xfc25a81511436 0x13543dc80ad0786)) (q (w 0xc434d84bb000e 0x1d4414780030682 0x13643e1871313de 0xd43c387bf0f9a) (w 0x142e38553004e 0x6c00a800d02a6 0x24640804031811e 0x27c36786ad1a12))) (q (q (w 0x14a01ac027020a 0x1b8a01cc1050072 0x8417d8d37012e 0x3092010c031020a) (w 0x81c1238c1f03f2 0xa441a0892f12fa 0x13643e38a350ea2 0x18403e80210f9a)) (q (w 0x9c168802d0036 0x131a010c031002a 0x12c4158812102b6 0xb600680270a36) (w 0x6644a4828f0189 0x54c5e2881d041e 0x4a4082803903a6 0x1a6c0034039801a)))))) (q (q (q (q (q (w 0x1c4c00185c30976 0x1ee43a8834102a6 0x1f3426c87c3146a 0x3401c87870f7e) (w 0x12d464c800e8007 0xf0c01f815109aa 0x84016801b0006 0xc400a8553004e)) (q (w 0x1e17d8c5a8007 0x1dfc1a081d30e99 0x1dc45e281c7125e 0x1c3c147820f001a) (w 0x19bc25a8a1a801f 0xf0c01f84d502a2 0x3c00d4021804e 0x1dac006808f02a6))) (q (q (w 0x8401382fd0ef6 0x116414880f48063 0x6c007805f00a6 0xc413b8783005a) (w 0x154c00680210f0a 0xbf43bd820f002a 0x44c001876b004e 0xfbc59580108007)) (q (w 0x3401583d301d2 0x9c05280d305a2 0x14136800b033a 0x192002c0610006) (w 0x194430786a7136a 0x6bc3ca83790506 0x254101400b8286 0x3f41e185b902a2)))) (q (q (q (w 0xc464802704da 0x414148800b001f 0x6c45d9806f0286 0x2e00180050c4a) (w 0x9c46f852f18a1 0x92c0bb803b001a 0x6c4464826d0016 0x5ba005c003000a)) (q (w 0x11d423b8059091a 0xde46348e17050a 0x1aac00781af0f2a 0x199c32988f1124e) (w 0x37644948c6b0cca 0x143128bb30016 0x9b40b881050362 0xc0a1806f004e))) (q (q (w 0x25946788be0800b 0x4c406b83730086 0x3426e854f01fa 0x99c269400b804e) (w 0x235c332843511e2 0x34ec005401185c6 0x3400882a301ae 0x30f407e877b041e)) (q (w 0x572005c02705fa 0x33b432586cf0c2a 0x24081828d04ba 0x22c00580ed01fe) (w 0x36e41488c1d010a 0x50c0ce855304c6 0xbf43bd820f0ece 0x9b426e854f00de))))) (q (q (q (q (w 0x2600680270006 0x5dc46f852f17c1 0x3c2a781af0012 0x9c136800d09ba) (w 0x143ba80031192 0x112468b86f28013 0x5ec0a382bb0ba6 0x83c01382830512)) (q (w 0x13cc15f400b8546 0x32c67685b1086a 0x223c35389b50ba6 0x16cc2e94011804e) (w 0x197443b81110de6 0x9c081828d19da 0x54042800a802b 0x31c08380110ca2))) (q (q (w 0x14c446782e10546 0x6bc61e88ab008a 0x1d9c0208553001e 0xbf43bd820f0eee) (w 0x124c13b806f004e 0xc0a180091bb2 0x44c26c80050eea 0x532001c00304da)) (q (w 0x118c00d4005804e 0x24e2004c0ed020a 0x28415880010046 0x62000c00d004e) (w 0x2384662819f05e2 0x102468481e117ae 0x2fc49c8491011a 0xa4401482a3020a)))) (q (q (q (w 0x3254391400b9a62 0x251401286ed0802 0xe7a007c8550ebe 0x9842aa80118dd2) (w 0x2384662803d05e2 0x56148810517ae 0x14a427686b910e5 0xdbc4f682ef0bc6)) (q (w 0x100420f854f06e6 0x1ec4ae83d90e56 0x21043d8801500f2 0x3ac1c7800f0bd6) (w 0xa8c148800b007e 0x171c00680291a62 0x6c082850f004e 0x153a000c37b0002))) (q (q (w 0xb9408f8a3d13ea 0xa4013800d05b2 0x6000800b87d6 0x1e403d80a30e55) (w 0x215442087b1002a 0xa8c698850f0b8e 0x17e4008400f8052 0xa44470803d067e)) (q (w 0x1ec05187228023 0x1e8441a801100f2 0x319449c800f0bd6 0xa8c14889ed05e2) (w 0x143c2e380291a62 0x9c07e800906f6 0x2c00080050036 0x5641ed84e28003))))))) (q (q (q (q (q (w 0x340ba82b11a4e 0x160c180270126 0x17ac514814b02c5 0x249c63783630492) (w 0x19c406d88bf013a 0x7c00e86670132 0x252417186e9010e 0x1400d8105013e)) (q (w 0xa444ca82f705e2 0xdc69882a3041e 0x427c80270052 0x4c44d89388017) (w 0xe844fa83750772 0x3425b82b10832 0x3e01384f90126 0x31bc12485eb02c5))) (q (q (w 0x19c406d88bf013a 0xbc400f801d0132 0x26544a486e905ee 0xa8c107809f0522) (w 0x9c01480371a62 0x24007801b0023 0x9c005817101fa 0xaac3d140098002)) (q (w 0x140a289f50762 0x5d425b82b10832 0x9c27c8093001a 0xdc01a8938800b) (w 0x24002801b0156 0x9c00084f90126 0xc5a140018006 0x60018cff0002)))) (q (q (q (w 0x27b2002c00319fd 0x34c417d82a30522 0x30a2004cad10052 0x1494290837500ce) (w 0x183c47882e3040e 0xa8c68486310c66 0x349c49c80f90556 0x30c07681150112)) (q (w 0x60c0148027001a 0x3e17d8ad08017 0xdd449c897115fd 0x1b9c03c808d0d6a) (w 0x124c0078bd70356 0xa8c005801b020a 0x9c568802906f6 0xc5a180010006))) (q (q (w 0x5648e8d088017 0x23400a800713f5 0x1cac1ba81b4800f 0x31ec3738bd7101a) (w 0x124c1518091005e 0xdec01b800f0012 0x2d0c0828ad10052 0x13e401380c90036)) (q (w 0x14000800b0006 0x40018af68003 0x400189be8003 0x1b2000c00319fe) (w 0x26a44f682ef09ae 0x6c2b18105084e 0x130c0248b1502a6 0x1601382a3001a))))) (q (q (q (w 0x74c05485eb1289 0x414548800918f6 0x1400780330036 0x5fc000800d0252) (w 0xc5a180290546 0x349c07c8134800b 0x3426b81750026 0x9c27c80930306)) (q (w 0x52c00b824c8013 0xad413c804d0672 0x26a469388bf030e 0x249c3388d310022) (w 0x4bc01f80990ca6 0x1ba43328667120a 0xd404f82e31272 0x54c004801b020a))) (q (q (w 0x60c000800d004e 0xdc10780290546 0x260018b43000a 0x1c03c80751271) (w 0x6c69881050332 0x2b4400780c9132a 0x13e401b820f0012 0x40138b43000a)) (q (w 0x33fc00180290546 0x2cc00040058006 0x4640018af7000a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h23 h32 h59 h61 h95 h96 h97 h109 h110 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4107,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z912 82),Z2011,Z3318⟩,⟨(R u23 Z314 23),(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3633⟩,⟨Z529,(R u32 Z1406 32),(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨Z729,Z1778,Z2878,Z3978⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4133,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z966 u87 87),Z2045,Z3434⟩,⟨Z353,(R (R Z1230 u87 87) u96 96),Z2241,Z3704⟩,⟨Z558,(R u61 Z1457 61),(R (R Z2642 u119 119) u123 123),Z3912⟩,⟨Z779,(R u34 Z1813 34),Z2947,Z4007⟩⟩,⟨⟨⟨Z184,(R Z4151 u126 126),Z184,Z184⟩,(R u82 Z1011 82),Z2093,Z3495⟩,⟨(R u1 Z411 1),(R u18 Z1297 18),Z2267,Z3771⟩,⟨Z614,(R u32 Z1516 32),Z2681,Z3934⟩,⟨Z795,(R u109 Z1886 109),Z3007,Z4043⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4167 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),(R u98 Z2151 98),Z3572⟩,⟨Z455,(R (R Z1366 u31 31) u59 59),(R u110 Z2370 110),Z3828⟩,⟨(R u109 Z653 109),(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),Z3957⟩,⟨(R u18 (R u1 Z838 1) 18),(R u110 (R u98 Z1942 98) 110),(R (R Z3120 u123 123) u128 128),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4111,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z922 23),Z2019,Z3325⟩,⟨Z318,(R u32 (R u23 Z1184 23) 32),Z2223,Z3641⟩,⟨Z539,Z1423,(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨(R (R Z748 u31 31) u47 47),Z1782,(R (R Z2884 u55 55) u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4137,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z981 18),Z2052,Z3449⟩,⟨Z377,Z1260,Z2252,Z3721⟩,⟨Z565,(R u95 Z1475 95),Z2647,Z3916⟩,⟨(R u32 Z783 32),(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4155,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u23 Z1027 23),(R u109 Z2102 109),Z3521⟩,⟨(R u1 Z421 1),(R u18 Z1305 18),Z2275,Z3787⟩,⟨Z618,(R (R Z1548 u96 96) u126 126),Z2692,Z3938⟩,⟨Z805,(R u109 Z1898 109),Z3085,Z4047⟩⟩,⟨⟨Z244,(R u18 Z1088 18),(R u110 (R u98 Z2160 98) 110),Z3579⟩,⟨(R Z509 u66 66),(R u95 Z1372 95),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3832⟩,⟨(R u109 Z660 109),(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z3962⟩,⟨(R u82 (R u65 Z864 65) 82),(R u110 (R u98 Z1949 98) 110),(R u63 (R u61 Z3125 61) 63),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u23 Z936 23),Z2028,Z3335⟩,⟨Z330,(R u32 (R u23 Z1191 23) 32),Z2228,Z3670⟩,⟨Z545,Z1430,Z2604,Z3899⟩,⟨(R u95 Z756 95),Z1792,(R (R Z2909 u119 119) u128 128),Z3993⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),Z2056,Z3463⟩,⟨Z387,Z1274,Z2256,Z3756⟩,⟨Z590,(R Z1498 u125 125),Z2656,Z3921⟩,⟨(R u32 Z787 32),(R u98 Z1839 98),Z2965,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4159,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1057,(R Z2114 u97 97),Z3539⟩,⟨(R u65 Z434 65),(R u82 Z1328 82),(R u109 Z2320 109),Z3793⟩,⟨Z630,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2699,Z3944⟩,⟨Z814,(R u34 Z1911 34),(R (R Z3093 u59 59) u64 64),Z4053⟩⟩,⟨⟨Z275,(R u82 Z1109 82),(R (R Z2191 u47 47) u59 59),Z3614⟩,⟨Z515,(R u32 Z1395 32),(R (R Z2486 u111 111) u128 128),Z3854⟩,⟨Z671,(R u98 Z1739 98),Z2778,Z3969⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1983 u47 47) u55 55),(R u63 (R u61 Z3137 61) 63),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4120,(R u1 Z89 1),(R u1 Z89 1)⟩,Z952,Z2041,Z3357⟩,⟨Z341,(R u32 Z1202 32),Z2233,Z3686⟩,⟨Z551,(R Z1442 u96 96),(R (R Z2620 u55 55) u59 59),Z3906⟩,⟨(R u95 Z767 95),Z1799,Z2922,Z3999⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4145,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1000 82),Z2068,Z3488⟩,⟨Z403,Z1285,Z2261,Z3762⟩,⟨Z599,(R u32 Z1512 32),Z2673,Z3928⟩,⟨(R u32 Z791 32),Z1852,Z2990,Z4038⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4163,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1070 u87 87),(R u34 Z2131 34),Z3553⟩,⟨(R u65 Z447 65),Z1337,(R u110 (R u109 Z2359 109) 110),Z3800⟩,⟨(R u109 Z648 109),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2732,Z3952⟩,⟨(R Z824 u96 96),(R u98 Z1932 98),Z3112,Z4058⟩⟩,⟨⟨Z300,(R u82 Z1121 82),Z2198,Z3618⟩,⟨Z522,(R u32 Z1400 32),(R Z2537 u97 97),Z3862⟩,⟨Z711,Z1763,Z2795,Z3974⟩,⟨(R u82 Z906 82),(R Z2006 u111 111),(R u61 Z3186 61),(R Z4101 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4108,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z914 82),Z2013,Z3319⟩,⟨Z315,(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2220 u123 123),Z3635⟩,⟨Z530,(R u32 Z1407 32),(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨Z735,Z1779,(R (R Z2880 u55 55) u64 64),Z3979⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4134,(R u65 Z117 65),(R u65 Z117 65)⟩,Z970,Z2046,Z3439⟩,⟨Z362,Z1235,Z2242,Z3706⟩,⟨Z559,(R u61 Z1465 61),(R Z2643 u119 119),Z3913⟩,⟨(R u32 Z780 32),(R u98 Z1826 98),Z2948,Z4008⟩⟩,⟨⟨⟨Z185,(R Z4152 u126 126),Z185,Z185⟩,(R u82 Z1012 82),(R u109 Z2096 109),Z3496⟩,⟨(R u1 Z415 1),(R u18 Z1299 18),Z2268,Z3773⟩,⟨Z615,Z1525,Z2682,Z3935⟩,⟨(R u32 Z796 32),(R u109 Z1892 109),(R Z3016 u126 126),Z4044⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1082 18),(R u98 Z2152 98),Z3575⟩,⟨Z486,(R (R Z1367 u31 31) u59 59),(R (R u110 Z2381 110) u126 126),Z3829⟩,⟨(R u109 Z654 109),(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),Z3958⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),(R Z3121 u123 123),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z924 23),Z2020,Z3327⟩,⟨(R u23 Z319 23),(R u32 (R u23 Z1187 23) 32),Z2224,Z3644⟩,⟨Z541,Z1424,(R u98 (R u82 Z2586 82) 98),Z3895⟩,⟨(R (R Z749 u31 31) u47 47),Z1789,Z2898,Z3985⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4138,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z982 18),Z2053,Z3452⟩,⟨Z378,Z1265,Z2253,Z3722⟩,⟨Z572,(R u95 Z1484 95),Z2652,(R Z3917 u126 126)⟩,⟨Z784,(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125),Z4012⟩⟩,⟨⟨⟨Z194,Z4156,Z194,Z194⟩,(R u23 Z1038 23),(R u109 Z2103 109),Z3524⟩,⟨(R u1 Z423 1),(R u18 Z1306 18),(R u110 (R u109 Z2307 109) 110),Z3789⟩,⟨Z619,(R u127 (R u95 Z1592 95) 127),Z2693,(R Z3939 u126 126)⟩,⟨Z808,(R Z1901 u97 97),Z3087,Z4048⟩⟩,⟨⟨Z247,(R u18 Z1093 18),(R u110 (R u98 Z2161 98) 110),Z3582⟩,⟨(R Z510 u66 66),(R u95 Z1379 95),(R (R (R Z2458 u46 46) u47 47) u64 64),Z3842⟩,⟨(R u109 Z663 109),(R u98 Z1735 98),Z2753,Z3964⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1950 98),(R u63 (R u61 Z3126 61) 63),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,Z937,Z2031,Z3337⟩,⟨Z331,(R u23 Z1192 23),Z2229,Z3680⟩,⟨Z546,Z1436,(R (R Z2615 u55 55) u59 59),Z3901⟩,⟨(R u95 Z758 95),(R Z1794 u97 97),(R (R Z2910 u119 119) u128 128),Z3994⟩⟩,⟨⟨⟨Z139,Z4142,Z139,Z139⟩,(R u82 Z997 82),Z2057,Z3464⟩,⟨Z400,Z1277,Z2257,Z3758⟩,⟨Z593,Z1500,Z2665,Z3923⟩,⟨Z788,(R u98 Z1840 98),Z2978,(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4160,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,Z2117,Z3540⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3794⟩,⟨Z632,(R u32 Z1617 32),Z2700,Z3945⟩,⟨Z816,(R u34 Z1912 34),(R (R Z3094 u59 59) u64 64),Z4054⟩⟩,⟨⟨Z276,(R u82 Z1113 82),(R (R Z2193 u47 47) u59 59),Z3615⟩,⟨Z518,Z1397,Z2488,Z3858⟩,⟨(R Z694 u46 46),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2782,Z3970⟩,⟨(R u82 Z901 82),(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3139 61) 63),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4121,(R u1 Z90 1),(R u1 Z90 1)⟩,Z953,Z2042,Z3395⟩,⟨Z344,Z1224,Z2235,Z3688⟩,⟨Z554,Z1447,Z2623,Z3907⟩,⟨(R Z772 u111 111),(R u34 Z1802 34),(R u61 Z2931 61),Z4000⟩⟩,⟨⟨⟨Z172,Z4147,Z172,Z172⟩,(R u82 Z1007 82),Z2080,Z3489⟩,⟨Z404,Z1288,Z2262,Z3763⟩,⟨Z604,(R u32 Z1513 32),Z2678,Z3929⟩,⟨Z792,(R Z1877 u45 45),Z2994,Z4039⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4164 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1072 u87 87),(R u34 Z2132 34),Z3559⟩,⟨(R u65 Z449 65),Z1341,(R u110 (R u109 Z2362 109) 110),Z3813⟩,⟨Z650,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2733,Z3954⟩,⟨(R Z826 u96 96),(R u110 (R u98 Z1936 98) 110),Z3113,Z4059⟩⟩,⟨⟨(R u23 Z308 23),Z1126,Z2211,Z3619⟩,⟨Z524,(R u32 Z1401 32),(R Z2538 u97 97),Z3863⟩,⟨(R u110 Z716 110),Z1768,(R Z2804 u126 126),Z3975⟩,⟨(R u82 Z907 82),(R (R Z2008 u111 111) u119 119),Z3195,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4109,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 (R Z916 u66 66) 82),Z2014,Z3321⟩,⟨(R u23 Z316 23),(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3637⟩,⟨Z531,(R u32 Z1413 32),(R u34 (R u18 Z2561 18) 34),Z3874⟩,⟨(R Z745 u31 31),Z1780,(R (R Z2881 u55 55) u64 64),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4135,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z971 18),Z2047,Z3441⟩,⟨Z373,Z1236,Z2249,Z3716⟩,⟨Z562,(R u61 Z1466 61),(R (R Z2645 u119 119) u123 123),Z3914⟩,⟨Z781,(R u98 Z1827 98),Z2958,Z4009⟩⟩,⟨⟨⟨Z186,Z4153,Z186,Z186⟩,Z1021,(R u109 Z2097 109),Z3498⟩,⟨(R u1 Z417 1),(R u18 Z1302 18),Z2269,Z3774⟩,⟨Z616,Z1532,Z2690,Z3936⟩,⟨(R u32 Z797 32),(R u109 Z1893 109),(R Z3017 u126 126),Z4045⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1083 18),(R u110 (R u98 Z2154 98) 110),Z3577⟩,⟨Z497,(R u95 Z1368 95),Z2435,Z3830⟩,⟨(R u109 Z657 109),(R u34 Z1720 34),(R (R Z2750 u119 119) u125 125),(R Z3960 u126 126)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1944 98),(R (R Z3122 u123 123) u128 128),(R Z4064 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4113 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,Z2021,Z3328⟩,⟨(R u23 Z320 23),(R u23 Z1189 23),Z2226,Z3661⟩,⟨Z542,Z1428,(R u98 (R u82 Z2587 82) 98),Z3896⟩,⟨(R (R Z750 u31 31) u47 47),Z1790,(R (R Z2906 u119 119) u128 128),Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4139,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z983 18),Z2054,Z3460⟩,⟨Z380,Z1267,Z2254,Z3724⟩,⟨Z586,(R u95 Z1485 95),Z2653,Z3918⟩,⟨(R u32 Z785 32),(R u98 Z1837 98),(R Z2963 u125 125),Z4013⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4157 u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u23 Z1039 23),Z2106,Z3525⟩,⟨(R u1 Z424 1),(R u82 Z1316 82),(R u110 (R u109 Z2309 109) 110),Z3791⟩,⟨Z620,(R u127 (R u95 Z1595 95) 127),Z2696,Z3940⟩,⟨Z810,Z1905,Z3091,(R Z4049 u126 126)⟩⟩,⟨⟨Z249,(R u82 Z1103 82),Z2170,Z3602⟩,⟨Z512,(R Z1391 u123 123),(R (R (R Z2459 u46 46) u47 47) u64 64),Z3847⟩,⟨(R u109 Z664 109),(R u98 Z1736 98),Z2767,Z3965⟩,⟨(R u18 Z890 18),(R (R Z1979 u47 47) u55 55),(R u63 (R u61 Z3128 61) 63),Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4118,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z941,Z2039,Z3339⟩,⟨Z333,(R u32 Z1199 32),Z2230,Z3683⟩,⟨Z547,Z1440,(R (R Z2616 u55 55) u59 59),Z3902⟩,⟨(R u95 Z762 95),(R Z1795 u97 97),Z2912,Z3995⟩⟩,⟨⟨⟨Z141,Z4143,Z141,Z141⟩,(R u82 Z998 82),Z2064,Z3465⟩,⟨Z401,Z1280,Z2258,Z3760⟩,⟨Z594,(R u32 Z1503 32),Z2670,Z3924⟩,⟨(R u32 Z789 32),(R u98 Z1841 98),Z2981,Z4034⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4161 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1059,(R u34 Z2119 34),Z3542⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),(R u110 (R u109 Z2356 109) 110),Z3795⟩,⟨(R Z643 u45 45),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u61 Z2709 61),Z3949⟩,⟨Z818,(R u34 Z1917 34),(R (R Z3096 u59 59) u64 64),Z4056⟩⟩,⟨⟨Z287,(R u82 Z1115 82),(R (R Z2195 u47 47) u59 59),Z3616⟩,⟨Z519,Z1398,Z2513,Z3860⟩,⟨(R Z695 u46 46),Z1746,Z2783,Z3972⟩,⟨(R u82 Z902 82),Z1985,(R u61 Z3182 61),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4122,(R u1 Z99 1),(R u1 Z99 1)⟩,Z963,Z2043,Z3397⟩,⟨(R Z347 u87 87),Z1227,Z2236,Z3697⟩,⟨Z556,(R u61 Z1454 61),Z2636,Z3909⟩,⟨Z777,(R u34 Z1810 34),Z2932,Z4005⟩⟩,⟨⟨⟨Z174,Z4148,Z174,Z174⟩,(R u82 Z1008 82),(R Z2089 u45 45),Z3491⟩,⟨Z405,(R u18 Z1290 18),Z2265,Z3764⟩,⟨Z612,(R u32 Z1514 32),Z2679,Z3931⟩,⟨(R u32 Z793 32),(R u109 Z1880 109),Z2995,Z4041⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4165,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,(R u98 Z2145 98),Z3560⟩,⟨(R u65 Z450 65),(R (R Z1363 u31 31) u59 59),(R u110 (R u109 Z2364 109) 110),Z3823⟩,⟨(R u109 Z651 109),(R u34 (R u1 Z1663 1) 34),Z2736,Z3955⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),Z4060⟩⟩,⟨⟨Z309,(R u23 Z1135 23),(R (R Z2217 u111 111) u123 123),Z3620⟩,⟨Z525,Z1403,(R Z2539 u97 97),Z3864⟩,⟨Z718,Z1770,(R Z2805 u126 126),Z3976⟩,⟨(R u82 Z909 82),(R (R Z2009 u111 111) u119 119),(R (R Z3203 u46 46) u64 64),Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4110,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,Z2016,Z3324⟩,⟨(R u23 Z317 23),Z1182,(R (R Z2222 u111 111) u123 123),Z3639⟩,⟨Z532,Z1418,(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨(R (R Z747 u31 31) u47 47),Z1781,(R (R Z2883 u55 55) u64 64),Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4136,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z972 18),Z2051,Z3445⟩,⟨Z374,Z1239,Z2250,Z3719⟩,⟨Z564,(R u61 Z1467 61),(R (R Z2646 u119 119) u123 123),Z3915⟩,⟨Z782,(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4154,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,Z2100,Z3517⟩,⟨(R u1 Z420 1),(R u18 Z1303 18),Z2270,Z3784⟩,⟨Z617,Z1534,Z2691,Z3937⟩,⟨Z804,Z1894,Z3071,Z4046⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1087 18),(R u98 Z2157 98),Z3578⟩,⟨Z498,Z1370,Z2453,Z3831⟩,⟨(R u109 Z659 109),(R u34 Z1723 34),(R Z2751 u125 125),Z3961⟩,⟨(R u82 (R u65 Z862 65) 82),(R u110 (R u98 Z1948 98) 110),(R Z3123 u128 128),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4115,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z935 23),Z2025,Z3333⟩,⟨Z328,(R u32 (R u23 Z1190 23) 32),Z2227,Z3665⟩,⟨Z543,Z1429,Z2594,Z3897⟩,⟨Z751,Z1791,(R (R Z2907 u119 119) u128 128),Z3989⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4140 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z984 18),Z2055,Z3462⟩,⟨Z385,Z1268,Z2255,Z3730⟩,⟨Z588,(R u95 Z1487 95),Z2655,Z3919⟩,⟨Z786,(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125),Z4014⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4158,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1048,(R u109 Z2109 109),Z3536⟩,⟨(R u1 Z426 1),(R u82 Z1323 82),(R u110 (R u109 Z2311 109) 110),Z3792⟩,⟨Z621,(R u127 (R u95 Z1598 95) 127),Z2697,Z3942⟩,⟨Z812,(R u34 Z1906 34),(R (R Z3092 u59 59) u64 64),Z4051⟩⟩,⟨⟨Z262,(R u82 Z1107 82),Z2174,Z3613⟩,⟨Z513,Z1394,(R (R Z2460 u47 47) u64 64),Z3849⟩,⟨Z665,(R u98 Z1737 98),Z2768,Z3967⟩,⟨(R u18 Z894 18),(R (R Z1982 u47 47) u55 55),(R u63 (R u61 Z3135 61) 63),Z4091⟩⟩⟩,⟨⟨⟨⟨Z88,Z4119,Z88,Z88⟩,Z951,Z2040,Z3352⟩,⟨Z335,(R u32 Z1200 32),Z2231,Z3684⟩,⟨Z548,(R Z1441 u96 96),(R (R Z2619 u55 55) u59 59),Z3904⟩,⟨(R u95 Z764 95),(R Z1796 u97 97),(R u61 Z2919 61),Z3996⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4144,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z999 82),Z2067,Z3467⟩,⟨Z402,Z1282,Z2259,Z3761⟩,⟨Z597,(R u32 Z1504 32),Z2671,Z3926⟩,⟨Z790,Z1850,Z2989,Z4036⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4162,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1069,(R u34 Z2125 34),Z3543⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),(R u110 (R u109 Z2357 109) 110),Z3799⟩,⟨Z646,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u61 Z2718 61),Z3950⟩,⟨Z821,(R u34 Z1918 34),Z3111,Z4057⟩⟩,⟨⟨Z288,(R u82 Z1120 82),(R (R Z2196 u47 47) u59 59),Z3617⟩,⟨Z520,(R u32 Z1399 32),Z2525,Z3861⟩,⟨Z702,Z1751,Z2789,Z3973⟩,⟨(R u82 Z903 82),(R (R Z2005 u111 111) u119 119),(R u61 Z3184 61),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4123 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z964 u87 87),Z2044,Z3399⟩,⟨(R Z352 u87 87),(R (R Z1229 u87 87) u96 96),Z2240,Z3703⟩,⟨Z557,(R u61 Z1456 61),(R (R Z2641 u119 119) u123 123),Z3911⟩,⟨Z778,(R u34 Z1811 34),Z2946,Z4006⟩⟩,⟨⟨⟨Z175,Z4149,Z175,Z175⟩,(R u82 Z1009 82),(R u109 Z2091 109),Z3493⟩,⟨Z406,(R u18 Z1293 18),Z2266,Z3765⟩,⟨Z613,(R u32 Z1515 32),Z2680,Z3933⟩,⟨(R u32 Z794 32),Z1881,Z3001,Z4042⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4166 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),(R u110 (R u98 Z2148 98) 110),Z3561⟩,⟨(R u65 Z452 65),(R (R Z1364 u31 31) u59 59),(R u110 Z2368 110),Z3826⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),Z2745,Z3956⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128),Z4061⟩⟩,⟨⟨(R u23 Z310 23),(R (R (R u23 Z1151 23) u31 31) u55 55),(R Z2218 u111 111),Z3632⟩,⟨Z528,Z1404,(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z724,Z1777,Z2859,Z3977⟩,⟨(R u82 Z910 82),(R (R Z2010 u111 111) u119 119),Z3317,Z4106⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
