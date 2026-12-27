import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131955757547606) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 417827) (lf 576496490458316848) (lf 68727597867093)) (node (lf 9731956871) (lf 11879686315) (lf 13557612686) (lf 576527830432464990)) (node (lf 47832446984199) (lf 133603213615283) (lf 16711868569) (lf 131951059927056)) (node (lf 846764701413228684) (lf 136902151184537) (lf 132506789404873) (lf 1335402))) (node (node (node (lf 11208351879) (lf 15435907174) (lf 11208351879) (lf 11208351879)) (lf 56628003282983) (lf 1679561) (lf 1135043461982617780)) (node (lf 114908697043081) (lf 495422350444281870) (lf 132506252353741) (lf 3350935)) (node (lf 118209782210711) (lf 12685058227) (lf 14094516378) (lf 131951596797976)) (node (lf 10671579287) (lf 12685107355) (lf 4501501008774590709802) (lf 131953073193006))) (node (node (lf 2885804043) (lf 8486322021408760414342) (lf 7047094345) (lf 16712114409)) (node (lf 10403094675) (lf 35737416605713) (lf 133605092909203) (lf 3178821)) (node (lf 10268876937) (lf 252231819058266134) (lf 576514084926259232) (lf 133051376877596)) (node (lf 35736342732825) (lf 106115557187757) (lf 7449960495) (lf 105565599039546))) (node (node (lf 112709673787531) (lf 8560118009301034123400) (lf 6241787981) (lf 139104664527037)) (node (lf 117110136348821) (lf 132504104607913) (lf 531476438915366934) (lf 3187075)) (node (lf 10671579283) (lf 66524279136281) (lf 4353927054535982596166) (lf 133051511095326)) (node (lf 123708011454623) (lf 9298023808194401697964) (lf 4501537042520553046098) (lf 131954281152576)))) (node (node (node (node (lf 1204363) (lf 15033213024) (lf 1204363) (lf 1204363)) (lf 1466531) (lf 12953559225) (lf 139104933028083)) (node (lf 11745222795) (lf 15906250925) (lf 53331750363153) (lf 8658067521)) (node (lf 118207768879251) (lf 133603213598867) (lf 16711950537) (lf 85772107743256)) (node (lf 18144022454295) (lf 9150418326558640242840) (lf 136905372803273) (lf 16241680498))) (node (node (node (lf 13356032135) (lf 138553901154406) (lf 13356032135) (lf 13356032135)) (lf 88859811084653856798556166) (lf 1630279) (lf 8121147447)) (node (lf 6493974569610265067656) (lf 97318524477583) (lf 123709085524113) (lf 3195173)) (node (lf 7896026202252887867526) (lf 16443187381) (lf 68725987057749) (lf 86871887822876)) (node (lf 1318945) (lf 846779546229620890) (lf 139104396091597) (lf 102266795671606))) (node (node (lf 9597722763) (lf 3825541159) (lf 13490512009) (lf 8389615731)) (node (lf 12013723795) (lf 62126769446929) (lf 6241820755) (lf 3211601)) (node (lf 1269787) (lf 531454995955236886) (lf 63229100089443) (lf 10940039198)) (node (lf 53330676293661) (lf 139100906021045) (lf 132507057856721) (lf 12483076154))) (node (node (lf 112711552868493) (lf 32438747488267) (lf 15906513101) (lf 16980476092)) (node (lf 1237015) (lf 8855301943827497320616) (lf 14430134423) (lf 86871082516496)) (node (lf 12550627467) (lf 101717107974297) (lf 128108608643271) (lf 12214255651)) (node (lf 106113677893777) (lf 1581231) (lf 134706483716307) (lf 14362001475)))) (node (node (node (node (lf 1543626759) (lf 133055940280416) (lf 1543626759) (lf 1543626759)) (lf 1417379) (lf 12953460897) (lf 139104664576181)) (node (lf 6420178585566483398790) (lf 8707709976289488486540) (lf 16174948557) (lf 8657969249)) (node (lf 100615582834823) (lf 8929061900174174208146) (lf 1117015867253227720) (lf 100065759117336)) (node (lf 144132232251097102) (lf 33539064422427) (lf 1117024664621465800) (lf 100067235512366))) (node (node (node (lf 92919001325703) (lf 16912449642) (lf 92919001325703) (lf 92919001325703)) (lf 127005875314855) (lf 127008023060679) (lf 7986798679)) (node (lf 7674638256168252850312) (lf 1450033) (lf 1728595) (lf 3326245)) (node (lf 252219172996694036) (lf 9002857885867424759956) (lf 68725987057693) (lf 102265050841116)) (node (lf 53328528793629) (lf 35738222026781) (lf 138554573168844) (lf 123157516910646))) (node (node (lf 11476787339) (lf 11342766217) (lf 1646729) (lf 8255332411)) (node (lf 14161436819) (lf 132503030849705) (lf 14295916693) (lf 3309923)) (node (lf 32437673615379) (lf 12282388631) (lf 16242204834) (lf 105563719991326)) (node (lf 53330676293649) (lf 106115557138589) (lf 132506990739664) (lf 133053390143546))) (node (node (lf 1171471) (lf 837765199746654370) (lf 14027415751) (lf 1056879)) (node (lf 47830836387863) (lf 1466419) (lf 15101255893) (lf 100065222246416)) (node (lf 86322065875085) (lf 101717107875993) (lf 127558852821158) (lf 12886237248)) (node (lf 123705863905425) (lf 1532063) (lf 134156727894226) (lf 16107044931)))) (node (node (node (node (lf 9597689991) (lf 868453) (lf 9597689991) (lf 9597689991)) (lf 1482925) (lf 614467) (lf 139104664330421)) (node (lf 114908697059469) (lf 61026184060943) (lf 14027399313) (lf 3187075)) (node (lf 118208171532435) (lf 4094074931) (lf 1117015867253129368) (lf 117657945423896)) (node (lf 423355409148067854) (lf 549472143847866394) (lf 61030076801067) (lf 117659421818926))) (node (node (node (lf 900812294652502150) (lf 136355683172466) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875298439) (lf 15503777927) (lf 66528440393785)) (node (lf 3422740499) (lf 62125695688745) (lf 16309199059) (lf 3211569)) (node (lf 10805780631) (lf 31339772698647) (lf 1843297) (lf 123155772080156)) (node (lf 35736342749201) (lf 68723570860061) (lf 7584211051) (lf 131953610063926))) (node (node (lf 13624500363) (lf 15637815465) (lf 13758980235) (lf 4722929499901061333084)) (node (lf 86321931657363) (lf 106114751766673) (lf 1761367) (lf 3285391)) (node (lf 10671595675) (lf 35737953558581) (lf 958565) (lf 10604027934)) (node (lf 88521357598865) (lf 139101174472861) (lf 132506722107568) (lf 117660629778496))) (node (node (lf 25840603750407) (lf 1417261) (lf 13960298694) (lf 1007711)) (node (lf 47832446984211) (lf 63225878470707) (lf 16711950551) (lf 123154966773776)) (node (lf 103914386137229) (lf 136902151184565) (lf 1908841) (lf 15033720928)) (node (lf 8265006124671624773776) (lf 864793395251757214) (lf 133605831098546) (lf 123159664394326))))) (node (node (node (node (node (lf 1138823) (lf 133055269191766) (lf 1138823) (lf 1138823)) (lf 811043) (lf 576496490458316832) (lf 68727597867061)) (node (lf 10671497359) (lf 15906218155) (lf 1712209) (lf 8658067577)) (node (lf 84023517438318590189256710) (lf 133602810945683) (lf 16711950549) (lf 133050571571216)) (node (lf 846763051944411276) (lf 136901614182553) (lf 132506789404841) (lf 16107044899))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 30239724199943) (lf 1745097) (lf 8121147507)) (node (lf 114910844559501) (lf 495422350444249102) (lf 123709085556881) (lf 3178773)) (node (lf 118209782145159) (lf 16443154611) (lf 1720474) (lf 133051108442136)) (node (lf 10671579279) (lf 103916399648923) (lf 1941613) (lf 133052584837166))) (node (node (lf 5033287691) (lf 8486322024707295297670) (lf 14027399367) (lf 136905641238713)) (node (lf 12013707411) (lf 62126769446957) (lf 16309182611) (lf 3195205)) (node (lf 12416393365) (lf 531455546046693414) (lf 15101206689) (lf 136349911810076)) (node (lf 53328528777241) (lf 106115557187741) (lf 7449927727) (lf 12482797626))) (node (node (lf 112710479093899) (lf 1400875) (lf 14027432139) (lf 16980541676)) (node (lf 954862087250813074) (lf 132503030800529) (lf 531476438915268630) (lf 3219847)) (node (lf 10671579275) (lf 66524816023605) (lf 4353927054535982596134) (lf 136350046027806)) (node (lf 88521223381137) (lf 9298010295745849426076) (lf 4501537042520553046066) (lf 133053792796736)))) (node (node (node (node (lf 1335435) (lf 126458870415456) (lf 1335435) (lf 1335435)) (lf 1859747) (lf 12953559217) (lf 136905641320661)) (node (lf 10671480967) (lf 12684992653) (lf 62128917192721) (lf 8658034801)) (node (lf 87421443301511) (lf 6863008549520194945170) (lf 15101141145) (lf 86871619387416)) (node (lf 17044242358287) (lf 9150449853405299277976) (lf 136905372803241) (lf 16643981347))) (node (node (node (lf 7305658333200028598407) (lf 16107044970) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88859811120682653817520134) (lf 14430052551) (lf 7986896999)) (node (lf 7674566190327676371080) (lf 11879702671) (lf 132505178546321) (lf 3227941)) (node (lf 7896026205551422750854) (lf 12685058197) (lf 53332555767837) (lf 10940022812)) (node (lf 18144022470681) (lf 1548349) (lf 139104396091565) (lf 105565330604086))) (node (node (lf 10403029131) (lf 3825606697) (lf 1712329) (lf 8389615723)) (node (lf 14161207443) (lf 91882494582086001678942224) (lf 7852433491) (lf 3277139)) (node (lf 17044376608787) (lf 12416639155) (lf 106993846205060452603936802) (lf 95668115193886)) (node (lf 35736342700049) (lf 103916399599773) (lf 132507057856689) (lf 126456320278586))) (node (node (lf 112711552966797) (lf 58827831894059) (lf 14027432077) (lf 139104597409980)) (node (lf 17044108140563) (lf 8855234388183685070992) (lf 14430036119) (lf 9663963152)) (node (lf 6862900449933387776138) (lf 136901614297269) (lf 128108608643239) (lf 12215148598)) (node (lf 123705863938193) (lf 1581215) (lf 134706483716275) (lf 15033172035)))) (node (node (node (node (lf 2617368583) (lf 136354475212896) (lf 2617368583) (lf 2617368583)) (lf 1482915) (lf 106115557105825) (lf 139104933028053)) (node (lf 2951695242168969052172) (lf 1433647) (lf 14027432081) (lf 8657969217)) (node (lf 118207768879239) (lf 8929061901273685835922) (lf 1008923978503880856) (lf 102264782405656)) (node (lf 423355959239458838) (lf 67624059232299) (lf 1080992019110232232) (lf 102266258800686))) (node (node (node (lf 92919001391241) (lf 133057014022256) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774343) (lf 127007083520135) (lf 7986798647)) (node (lf 7674638256168252833928) (lf 35737416622125) (lf 12470386349580669698066) (lf 3162407)) (node (lf 84122774184073) (lf 1499191) (lf 6510338135) (lf 105563585773596)) (node (lf 18144022437905) (lf 68723839311931) (lf 131957301805228) (lf 12214640694))) (node (node (lf 13624270987) (lf 15637749927) (lf 15638012041) (lf 8255266875)) (node (lf 7748434236364146507923) (lf 106114751783057) (lf 2007253) (lf 3342691)) (node (lf 32437673615371) (lf 12282290327) (lf 827491) (lf 10603749406)) (node (lf 88521357631641) (lf 139101174472885) (lf 132506990739632) (lf 136351925076026))) (node (node (lf 17043571204103) (lf 783720904639398026) (lf 14027415695) (lf 1056863)) (node (lf 47832447000599) (lf 32439284441139) (lf 16711868629) (lf 102264245534736)) (node (lf 103914386186389) (lf 136901614297257) (lf 1044962122311188646) (lf 14362001443)) (node (lf 123708011454617) (lf 1499311) (lf 134156727894194) (lf 16241279043)))) (node (node (node (node (lf 10134560903) (lf 16107044965) (lf 10134560903) (lf 10134560903)) (lf 98967590600866) (lf 680003) (lf 1135043461982863540)) (node (lf 97316511015049) (lf 25841409253391) (lf 16175079633) (lf 3195139)) (node (lf 118209782145171) (lf 4094107701) (lf 1117015867118911640) (lf 123155503644696)) (node (lf 88521357615247) (lf 549472143847800858) (lf 4501501009324950700106) (lf 123156980039726))) (node (node (node (lf 900812294652559497) (lf 138554706460786) (lf 900812294652559497) (lf 900812294652559497)) (lf 6715398561535624495238) (lf 127008023044231) (lf 576527280676700264)) (node (lf 3422773267) (lf 35737416622097) (lf 14295916691) (lf 3162419)) (node (lf 10268893321) (lf 65424767508519) (lf 576514084926357584) (lf 126454307012636)) (node (lf 53328528793617) (lf 35738221977629) (lf 7584211047) (lf 133053121708086))) (node (node (lf 7453250302387237781643) (lf 12416524425) (lf 13758980235) (lf 4722929499901061333052)) (node (lf 99516339626131) (lf 132504104607917) (lf 52232641470487) (lf 3309941)) (node (lf 10537361555) (lf 35737953558569) (lf 1892455) (lf 126454441230366)) (node (lf 123705863954585) (lf 139100905971869) (lf 1085497268139327664) (lf 123158187999296))) (node (node (lf 87420906365067) (lf 3288703019) (lf 114362766901390) (lf 974959)) (node (lf 30238650327047) (lf 92487031301390908245950482) (lf 15101255833) (lf 9664503824)) (node (lf 6936696433977169445004) (lf 136901614280857) (lf 66528037642343) (lf 15435874339)) (node (lf 8265006124671624741008) (lf 1581121) (lf 2007157) (lf 14362124374))))) (node (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 576496490458251296) (lf 112434676543674628493180980)) (node (lf 11745239183) (lf 12685025453) (lf 62128917192781) (lf 8658067569)) (node (lf 87421443301523) (lf 133603213631667) (lf 15101239449) (lf 136349106503696)) (node (lf 846764701413179532) (lf 7084382990303170461848) (lf 136904835915977) (lf 16107462768))) (node (node (node (lf 11208417415) (lf 133056342933606) (lf 11208417415) (lf 11208417415)) (lf 56628540203047) (lf 1745101) (lf 8121147495)) (node (lf 114910844559497) (lf 495421800352890894) (lf 132505178579089) (lf 3293463)) (node (lf 6715326495144419672198) (lf 12685090997) (lf 1654938) (lf 136349643374616)) (node (lf 10671546511) (lf 12550824107) (lf 68727060930667) (lf 136351119769646))) (node (node (lf 2885902347) (lf 1384489) (lf 1646791) (lf 16712114361)) (node (lf 14161191059) (lf 35737416572945) (lf 1089988771796639890) (lf 3293509)) (node (lf 12416393353) (lf 531455546046693398) (lf 15101198496) (lf 138548935098396)) (node (lf 35736342732817) (lf 139101174472891) (lf 1974385) (lf 117660227125306))) (node (node (lf 95118293082253) (lf 32438747504683) (lf 15906480331) (lf 139104597409980)) (node (lf 954862087519248530) (lf 132504104607889) (lf 4353854987594686316566) (lf 83572547584016)) (node (lf 12550660251) (lf 66524816023593) (lf 4353927054535982366758) (lf 138549069316126)) (node (lf 106113677893785) (lf 1581243) (lf 4501537042520552914994) (lf 136352327729216)))) (node (node (node (node (lf 1335443) (lf 15033253984) (lf 1335443) (lf 1335443)) (lf 10773348927599370633250) (lf 12953559201) (lf 136905641320629)) (node (lf 11745222791) (lf 15906349229) (lf 12396716465226405969936) (lf 8658034785)) (node (lf 100615985504407) (lf 8929061901273753084066) (lf 16711950489) (lf 10939990040)) (node (lf 52228882915351) (lf 1531963) (lf 132506789159081) (lf 16644333688))) (node (node (node (lf 84122371432583) (lf 16241279082) (lf 84122371432583) (lf 84122371432583)) (lf 127005338443943) (lf 15503794375) (lf 7986896983)) (node (lf 7674638247921714299016) (lf 11745419407) (lf 132506252353681) (lf 3260709)) (node (lf 1253401) (lf 16443220149) (lf 68725987057741) (lf 95667980976156)) (node (lf 18144022470673) (lf 35738222026805) (lf 132507057627309) (lf 12214362166))) (node (node (lf 13624254603) (lf 11879653543) (lf 15638077641) (lf 8389615675)) (node (lf 12013756563) (lf 132503030849709) (lf 1745107) (lf 3318163)) (node (lf 32437673631771) (lf 12416639143) (lf 106994141352965631956762658) (lf 100066161770526)) (node (lf 53328528744465) (lf 139100906021037) (lf 132507057660081) (lf 12483117114))) (node (node (lf 918828891648401546) (lf 58827831861259) (lf 15906480269) (lf 1056891)) (node (lf 17044108140551) (lf 8855301943827497320592) (lf 118211661586583) (lf 10939924496)) (node (lf 3394471143134332141588) (lf 106115288719513) (lf 128108608413863) (lf 12482723875)) (node (lf 123708011454621) (lf 1532087) (lf 134706483585203) (lf 15435874371)))) (node (node (node (node (lf 4764852231) (lf 138553498501216) (lf 4764852231) (lf 4764852231)) (lf 1417385) (lf 869298094524989600) (lf 139104933028021)) (node (lf 79724190736521) (lf 26941189349415) (lf 15101206729) (lf 8657838145)) (node (lf 118209782161559) (lf 1482805) (lf 1117015867253227672) (lf 105563317338136)) (node (lf 423355959239458830) (lf 67624059232283) (lf 1117020816129196200) (lf 105564793733166))) (node (node (node (lf 110511187435657) (lf 136355548954736) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 15503909063) (lf 7986667575)) (node (lf 1204243) (lf 62125695688749) (lf 14430150867) (lf 3211559)) (node (lf 101715094462613) (lf 31339772796967) (lf 6510338079) (lf 10469531676)) (node (lf 35736342749209) (lf 68723570860085) (lf 138554371571884) (lf 126456051843126))) (node (node (lf 11476885643) (lf 12416589993) (lf 1663051) (lf 2072701)) (node (lf 1220629) (lf 132504104607919) (lf 1745045) (lf 3309929)) (node (lf 87421711769747) (lf 828762948696850582) (lf 860261) (lf 117658348077086)) (node (lf 88521357631633) (lf 106115557073053) (lf 1085497268139327664) (lf 138550948364346))) (node (node (lf 25840603766799) (lf 837764100167843978) (lf 14027382927) (lf 1007735)) (node (lf 30238650327059) (lf 63225878454323) (lf 14430150809) (lf 105562780467216)) (node (lf 103914386186381) (lf 136901614297241) (lf 127558852591782) (lf 14362632278)) (node (lf 123708011454609) (lf 1499295) (lf 134156727763122) (lf 16643981379)))) (node (node (node (node (lf 13355786375) (lf 16241279077) (lf 13355786375) (lf 13355786375)) (lf 1368103) (lf 811075) (lf 1117027414004367540)) (node (lf 97317584773263) (lf 61026049777679) (lf 15101206673) (lf 3293443)) (node (lf 100615985488007) (lf 7852204085) (lf 14161633435) (lf 126454038577176)) (node (lf 10805829787) (lf 549471593488007194) (lf 4501501009324950700074) (lf 126455514972206))) (node (node (node (lf 1138699) (lf 138555109113976) (lf 1138699) (lf 1138699)) (lf 8486322024707362447522) (lf 1035945575462789254) (lf 576527280676700216)) (node (lf 5570256915) (lf 62126769446959) (lf 16309215443) (lf 3309875)) (node (lf 12416393367) (lf 65424767508503) (lf 576514084926357536) (lf 10469851164)) (node (lf 53330676293663) (lf 35738221912093) (lf 7584210991) (lf 136351656640566))) (node (node (lf 1155085) (lf 15637881001) (lf 1663115) (lf 4722929499901061201980)) (node (lf 99516339658901) (lf 132503030833297) (lf 531476438915366982) (lf 3342709)) (node (lf 10537361547) (lf 35737953558553) (lf 61029808365607) (lf 10604068894)) (node (lf 106113677910161) (lf 139100905906333) (lf 1990771) (lf 126456722931776))) (node (node (lf 9731956875) (lf 4094009387) (lf 13960298638) (lf 974943)) (node (lf 47830836371463) (lf 92487031319405306755432466) (lf 16711868617) (lf 126453501706256)) (node (lf 720662262378037388) (lf 106115288604825) (lf 108807456308923179341512744) (lf 15436374118)) (node (lf 319523) (lf 35738222010417) (lf 68727597867123) (lf 126458199326806))))) (node (node (node (node (node (lf 1335431) (lf 138552827412566) (lf 1335431) (lf 1335431)) (lf 1400995) (lf 576496490189815840) (lf 112434676557187076642734132)) (node (lf 10671480971) (lf 11879686285) (lf 62128917192777) (lf 8658067553)) (node (lf 100615582834835) (lf 133602945163411) (lf 16711852185) (lf 138548129792016)) (node (lf 1302559) (lf 9150449853405433594024) (lf 136904835915945) (lf 16241279011))) (node (node (node (lf 13355901063) (lf 136354877866086) (lf 13355901063) (lf 13355901063)) (lf 56628003266567) (lf 14228750536) (lf 8121147479)) (node (lf 114910844690577) (lf 11879702695) (lf 132506252353737) (lf 3178789)) (node (lf 7895918115861830975622) (lf 12416622741) (lf 14094516378) (lf 138548666662936)) (node (lf 720663361889681550) (lf 12550824091) (lf 110016824881924623227781164) (lf 138550143057966))) (node (node (lf 5033385995) (lf 3288670247) (lf 15638012103) (lf 136905574121656)) (node (lf 10403111059) (lf 62126769446953) (lf 1744981) (lf 3342661)) (node (lf 6789122479188201341064) (lf 531455546046595094) (lf 1859683) (lf 10603487262)) (node (lf 53328528777233) (lf 103916399665309) (lf 62129856716849) (lf 123157785346106))) (node (node (lf 112710479126669) (lf 58827831877675) (lf 13758980237) (lf 16980541628)) (node (lf 954862087519273109) (lf 7084346957107568115856) (lf 14430134471) (lf 85771570872336)) (node (lf 12550627475) (lf 66524816023577) (lf 4353927053985891008550) (lf 11678277678)) (node (lf 123705863938201) (lf 1581239) (lf 4501537041969656250418) (lf 138551351017536)))) (node (node (node (node (lf 89070240874630) (lf 131956428636256) (lf 89070240874630) (lf 89070240874630)) (lf 1384611) (lf 12953526449) (lf 139104664576213)) (node (lf 11745353871) (lf 15906218125) (lf 15101206733) (lf 8658034753)) (node (lf 118208171548823) (lf 8929043885775664726162) (lf 16711753881) (lf 95667712540696)) (node (lf 52228882915343) (lf 33539064487979) (lf 136904835670185) (lf 16912769148))) (node (node (node (lf 92918464454791) (lf 16643981418) (lf 92918464454791) (lf 92918464454791)) (lf 100616656707719) (lf 13490512007) (lf 7986896951)) (node (lf 7674638256168252850316) (lf 792729753094504590) (lf 8855446076609772716176) (lf 3309861)) (node (lf 31338296188951) (lf 16443154581) (lf 53332555702301) (lf 100066027552796)) (node (lf 35736342749213) (lf 35738222026797) (lf 139104127393965) (lf 117659958689846))) (node (node (lf 10403045515) (lf 12416524455) (lf 1908937) (lf 8255332459)) (node (lf 14161240211) (lf 97318524493969) (lf 16443416787) (lf 3162467)) (node (lf 32437539397651) (lf 12282388647) (lf 15436898466) (lf 102265185058846)) (node (lf 53330676293657) (lf 139100906021021) (lf 132506789224625) (lf 131953878499386))) (node (node (lf 918828892453707914) (lf 90068884478223274941366282) (lf 1062963875027697804) (lf 1056887)) (node (lf 30238650343447) (lf 8855301943827497287824) (lf 118211594469526) (lf 95667175669776)) (node (lf 103914654638235) (lf 136902151184567) (lf 127558852821190) (lf 12483584058)) (node (lf 106113677861009) (lf 1532079) (lf 133605898215603) (lf 868419)))) (node (node (node (node (lf 2617434119) (lf 15435874405) (lf 2617434119) (lf 2617434119)) (lf 1482921) (lf 581699) (lf 136905641074869)) (node (lf 97316511015053) (lf 61026184060967) (lf 16174948553) (lf 3162371)) (node (lf 100615985488019) (lf 3825639475) (lf 1117010369560772760) (lf 10201096216)) (node (lf 423355959239426062) (lf 549472143847866410) (lf 1117024664621220008) (lf 11677491246))) (node (node (node (lf 900812294115631238) (lf 138554572243056) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005338427527) (lf 14430036103) (lf 2039929)) (node (lf 1812127763) (lf 35737416622121) (lf 133605092925651) (lf 3244331)) (node (lf 10268893333) (lf 31339772796951) (lf 6376054815) (lf 117658213859356)) (node (lf 53328528793625) (lf 68723570860077) (lf 1135039063399170220) (lf 12214681654))) (node (node (lf 13624369291) (lf 11879653513) (lf 1679563) (lf 68727329366109)) (node (lf 10182981059645553156114) (lf 132503030849681) (lf 16443416725) (lf 3342701)) (node (lf 87421711769739) (lf 1515577) (lf 893029) (lf 123155906297886)) (node (lf 123705863954589) (lf 139101174472877) (lf 132506990543024) (lf 12885450816))) (node (node (lf 25840603750411) (lf 837765199679471754) (lf 13624729743) (lf 1007727)) (node (lf 47830836371475) (lf 32439284424723) (lf 15101255881) (lf 117657408552976)) (node (lf 103914654638221) (lf 106115288703129) (lf 127008761233574) (lf 15033172003)) (node (lf 7084274890716363292816) (lf 1433759) (lf 1099011914909499570) (lf 16912449603)))) (node (node (node (node (lf 10134610055) (lf 16643981413) (lf 10134610055) (lf 10134610055)) (lf 30239724216359) (lf 11953940565911115726914) (lf 1135041812513849524)) (node (lf 97316510998665) (lf 495422350444281894) (lf 16174948497) (lf 3326211)) (node (lf 118208171532423) (lf 12416622771) (lf 1720522) (lf 10201415704)) (node (lf 10805829775) (lf 12685107379) (lf 4501501009324950503466) (lf 11677810734))) (node (node (lf 1812062219) (lf 8486285992611741450374) (lf 1646665) (lf 576527280676601912)) (node (lf 10134659219) (lf 62125695688721) (lf 14430134419) (lf 3350935)) (node (lf 101715094446217) (lf 65424633258023) (lf 4722803383716721328160) (lf 131951865233436)) (node (lf 18143888220177) (lf 68723839311901) (lf 7449960551) (lf 138550679928886))) (node (node (lf 86321394720907) (lf 15637749897) (lf 7315497035) (lf 4722929499900524331068)) (node (lf 117108525703317) (lf 106114751733905) (lf 423386199232135190) (lf 3252619)) (node (lf 12550643867) (lf 66524816023607) (lf 61029808136231) (lf 131951999451166)) (node (lf 123705863954577) (lf 7084401006900703232156) (lf 64329148424243) (lf 12885770304))) (node (node (lf 87420906365063) (lf 4094042157) (lf 13960265870) (lf 909407)) (node (lf 47832447049751) (lf 133602945179827) (lf 14430052505) (lf 9664544784)) (node (lf 846764701413228692) (lf 136902151184553) (lf 136905372803303) (lf 868387)) (node (lf 352291) (lf 292766964886405152) (lf 68727329415253) (lf 14362165334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fe37c82bf0f35 0x210615f82c90f29 0x210437782bd0de9 0x210e22584269083) (w 0x2116240844308f9 0x1e72423c6250ac1 0x1e82424c8230b7a 0x212642485bb0b86)) (q (w 0x101a425c0750541 0x8942b3484d8576 0x214249847c8acf 0x21461648406909f) (w 0x18ea27fc4ff084d 0x101a429c57b0c4a 0x14d42a0485586ce 0x122c37e4857837a))) (q (q (w 0xd7c1a148599046 0x2176129859690b7 0x11fc42fc4631085 0x124c24c842690c3) (w 0x219622c842690c7 0xa7a433c42909b9 0x120c2a04869844a 0x21b615e840690d7)) (q (w 0x11fa437c3b10e7d 0x7342a048718852 0x130c00748738916 0x189431387fc90eb) (w 0x16e42df882290ef 0x209c318880490f3 0x189c3cc487790ee 0x18d43de487b8f4a)))) (q (q (q (w 0x18a43d7487d8c4e 0x120243fc87d100a 0x18a43da488190c2 0x18cc41348838c4a) (w 0xa82441c8830f7a 0x221e3a7888584d6 0x6e437c48898e96 0xc24007488b837a)) (q (w 0x127423f43098412 0x1a9c37086ba911b 0x165217dc20d05f6 0x100235dc4470ada) (w 0x15ec2b2488f8766 0x22462bd863e8acb 0x109a449c6250d06 0x225e22188958922))) (q (q (w 0x65a1c9c3930549 0x226e0db889981de 0x100a44ec31f0615 0xf640c0489f8766) (w 0x228e266885e9143 0x229629285230a8a 0x17d211ac2350ae1 0xf0c3ea48a78c12)) (q (w 0xf3c3e048a98fce 0x1d2a454c8a907b2 0x3a455c3eb07d2 0xdc40a348ad8eea) (w 0x1d5c34a8750915f 0x1c5434a871a9163 0x56c0ae800e9167 0x1f0434a87c6916b))))) (q (q (q (q (w 0x22e63448814916f 0x22ee0af876f1169 0x3a45ec78f001d 0x1de400748bf8ee2) (w 0x1dbe3b7800e9183 0x1512461c43508f1 0x142c2828427091e 0x231e22b8524918b)) (q (w 0x230227fc4f509fd 0x21c00748c9810e 0x232646485330eea 0x1f62465c08f0f35) (w 0x1e62466c7db0a66 0x232e4658533011e 0x233e3cc85330f35 0x201a468c48f084d))) (q (q (w 0x1f62469c7650a6e 0x3a46ac7510a6e 0xe6246bc16102c6 0x217c28f48d985e2) (w 0x189c41e48db8a8a 0x31c09548dd900e 0x1f6431a87aa91bf 0x1d3431a875491c3)) (q (w 0x1dae3b5800e91c7 0x1f643d7835f1009 0x239e31a87be91cb 0x1ec43ed835f1025) (w 0x1dd63ba821a91d3 0x1f4a3c7c78f0435 0x1d8a475c7c50c4e 0x1d8a476c7550c4e)))) (q (q (q (w 0x15f2477c74d0c52 0x1ac22bec5bd0b86 0x1492350c20d0d42 0x14cc3ab46b188ba) (w 0x13b424048f18a6e 0x1f1c29987c491e7 0x23de04388be91eb 0x23e63f286230fc5)) (q (w 0x23ee3d586290fc9 0x23f63d886291025 0x23fe3ec862d0fc5 0x1d92480c6090be5) (w 0x1a0c3f249038d06 0x1a3c3b149058d12 0x10d423f49078ea2 0x242e215847e9213))) (q (q (w 0x1f92486c49b106d 0x1ff2487c68b0d26 0x204a488c8010afe 0x1d8a489c6870d06) (w 0x204a48ac7570d1a 0x175a48bc68b0d22 0x1a343f249198b52 0x1a3c409491b8fb6)) (q (w 0x15d248dc91b0d2a 0x247e116891d8b06 0x24863d8868d0f79 0x248e39386850e41) (w 0x1e62492c1970e95 0x242493c74b0a6e 0x24a623f847900a6 0x1d72495c45d0a3d)))))) (q (q (q (q (q (w 0x1d12496c75f0b72 0x1a02497c3b30762 0xec43e849318c92 0xefc3d349338e82) (w 0xefc41849358e5a 0x14dc40249378e7a 0x1d9c00749398ec6 0x1fe429a87548ecf)) (q (w 0x14d43ad48f191e2 0x15243ae493b9016 0x1524406493d8ec2 0x24fe49e85351022) (w 0x1de63bc85350e91 0x2506405868d104d 0x225c4a1c5ad0ba1 0x81411f4945884e))) (q (q (w 0x93412985d8847f 0x174c2268594928f 0x16ec41549498bae 0x18ac401494b8b7e) (w 0x53439d494d8c62 0x20d24a7c7cb0eb6 0x245e48b880f0d1a 0x2546225844f0bb1)) (q (w 0x12042258463095d 0x17043d0495388fe 0x16e43cf49559056 0x20324aac9550b7a) (w 0x25663cd89578b82 0x18f22dbc4690b6d 0x10e423f495b8bfa 0x257e1df840292bb)))) (q (q (q (w 0xee44b0c26b0735 0x85410c838892c7 0x2596339884c8713 0x259e11280750549) (w 0x16d24b4c2f90731 0x17642e9896b88d2 0x85410c838692db 0x25c612a82e692df)) (q (w 0x25924b9c4370055 0xbe42f1497583a2 0x16942cf49778cf2 0x47c08c800e92f3) (w 0x25f6241847e92f7 0xd224bfc3b90735 0x9ac152498185f2 0x261637086969307))) (q (q (w 0x261e10680010d4e 0xd124c4c5fd0ec5 0x136e33c85e509b6 0xda4c5c4d501c9) (w 0xd7c3ef498d88a2 0x26243b2498f905e 0x264622a859a9313 0xa824c9c3bf0809)) (q (w 0x24cac67f0576 0x10f234bc6990d2e 0x45c00746998886 0xd8431e4117823a) (w 0x197e2d2865e932f 0x196a4ccc02708fd 0x17f42f2499b8bf6 0x267e33c839a933b))))) (q (q (q (q (w 0x23024d0c2f9072d 0xd841a349a382c2 0x269e1ae8346934b 0x1a66240869908f9) (w 0x10124d4c8e50805 0x19cc44f49ab8562 0xd124d6c35d113f 0xeac20149af85e2)) (q (w 0x26ce10e83469363 0x1c924dac2b1080d 0x8f24dbc35d06be 0x9ac3d2423d840a) (w 0xd7c3ca49b98fa6 0x59429149bb8f22 0x26fe24b8426937b 0x270600f80c7001d))) (q (q (w 0x270e33c82f90739 0x1c624e2c2250549 0x136a4e3c8cd06ba 0x89415149c98bfa) (w 0x27361af84069397 0x100a4e7c5fb0cc5 0x274e33989d18762 0x199a4eac2f90685)) (q (w 0x14d438d49d78756 0xd7c3a849d98e16 0x277603882a093b7 0x277e3d885350e99) (w 0xa824f0c2f90bcd 0x1de400749e3857e 0x2796269861c8ef3 0xd844f3c0ef0689)))) (q (q (q (w 0x27ae17c834493d3 0x168c4e749ed86c2 0x14d43a549cf8bc2 0x59c29149ef8f36) (w 0x203429a875c93e3 0x1f1c13589c293e7 0xcb433149c39022 0x168c2cd49f58cd2)) (q (w 0x27e626784c493ef 0x11fa4fdc2df0151 0x17342d949fd892e 0x42c082800e93ff) (w 0x280e2d186689403 0x1742502c1d90ded 0x8742b94a078b02 0x19fc33c85a09413))) (q (q (w 0x28361d584049417 0x22f2507c5a30ba1 0x23c3b34a1182c2 0x15e431f4a138116) (w 0x285e22880b2942b 0x199a428c67310a1 0x23c3ca4a198c26 0xaec3804a1b91aa)) (q (w 0xa4c15e8a1d8f42 0x28764208a1c943f 0x14940678163117d 0x288e46a8a218a3e) (w 0x1202512c26b053d 0x288e46a8a230116 0x1492513c445084d 0x288c0148a2991ae))))))) (q (q (q (q (q (q (w 0x2892511c8d50ee2 0xd843f24a259082 0x168c33487e69457 0xe6c2cf83ab0772) (w 0x126c51287e0945b 0x11fc3e08795093a 0x19fc01483f107ee 0x1f7c46a88cd043a)) (q (w 0x109c216856e944b 0x115c43a84bb0aa2 0x11fa43ac45d001e 0x21d42914a2f885a) (w 0xfdc11d824304a6 0x1dc451288d707ea 0x282a43aca2311aa 0x94c135856f0a8e))) (q (q (w 0xfc4121823b0f82 0x22c50d847707ea 0x23543b88875011e 0x21d651184550fbe) (w 0x10ac46bc4f1084d 0x3c25f8a1b89de 0x22fa511c45d08ae 0x1dc4511811b08ba)) (q (w 0xfd43a84a2390ea 0x13342134a258a6a 0x28ce27b8a1b1463 0x288e5128a230fb5) (w 0x13bc430c4cd10c1 0x288c01080250052 0x842408a2390ea 0x12f42934a258052)))) (q (q (q (w 0x28de21a8480946b 0x11f2468c49511a1 0x28ee2928a39809e 0x12fc25a88bf11a2) (w 0x14d43ed851f147b 0x288c51283f50ea2 0xee43994a2390ea 0x28fe27888d0944b)) (q (w 0x2906012802909dd 0x11ea521c08f08f9 0x11e2522c0210052 0x22c47b4a478856) (w 0x2926278887491ef 0x21d44688a451479 0x109a51eca490a3e 0xa42404a4989ee))) (q (q (w 0x14d43a884bf11ee 0x21d428f8a3d0fb6 0x1f6c29a87511442 0x115c46b4a3d947a) (w 0x235e3a885350fb6 0x10d4215824307ee 0x28f451188750ee2 0x115c21342438052)) (q (w 0x13bc08c88d69447 0x90c51e8875097e 0x28f402988d7801e 0x14d43ed4a4b8ee2) (w 0x13bc08c84f70ea2 0x90c43a8a4b097e 0x1dc451e8053001e 0x293651f847e9497))))) (q (q (q (q (w 0x11fa46bc77111ad 0x292c12188d70896 0x235c22e8a3c91af 0x21d44518a4091af) (w 0x90c23f88d7147a 0x1f9a121c8d70042 0x16cc1ef866912f2 0xec3f08215042e)) (q (w 0x11fc01584950936 0x9ac121867f0cf2 0xee3e087df0f2a 0x21d633f86791459) (w 0x17442eb82590b29 0x235e2d1859e9147 0x1f7a4bcc4d3084d 0x1f040a4845510ea))) (q (q (w 0x13c452448758e66 0x14d451987da945b 0x115c1fb875111aa 0x1f7c43a826b0f2a) (w 0x10dc27748758f82 0x56445a88d51467 0x151245ac7710a3a 0x28cc45f4a3d83ae)) (q (w 0x14740b2816711aa 0x21d645a887500ae 0x109c45f845112e5 0x115c22e84b5097e) (w 0x90e43a82430a46 0x109a45ac49b0bad 0x12ec0074a498a12 0x1dc423888d10076)))) (q (q (q (w 0x76c291845d08aa 0xfc41fb81d703be 0x235422b88cd034e 0x289a01dc8750486) (w 0x148c01d847f099a 0x235201dc87508ae 0x115c2a28a2d033e 0x23da121c03b08e6)) (q (w 0x13bc29a8751097e 0x11dc12188cd0fb6 0x234423c803b8076 0x23da121c4ef096a) (w 0x11e424088d10976 0x90c46a851f10eb 0x23dc24042438076 0x13bc29a84bf0ea2))) (q (q (w 0xec12188cd0fb6 0x292e19083de8487 0x22fc527c0cf0a3d 0xec23e8023009e) (w 0x294601d85250486 0xbb6177821505d9 0xec46884cd0a3d 0x10dc51442ef94a2)) (q (w 0xec3b885350ea2 0xbbc46682430fb6 0x117404388f28077 0x14d43a8877112f6) (w 0x58c293803b0fb6 0x14d43a8897b08ba 0x90e01d87710fb6 0x11ea177c2250ac5)))))) (q (q (q (q (q (w 0x9c52648f388ae 0x1dc44e080c7117e 0x90e121803b0a46 0x90a4bdc0570a3d) (w 0x273c2cd42439256 0x90c274803a9383 0x273e18f83848487 0x2352514c5470b35)) (q (w 0x148c01d82430342 0x11fc26688d094a3 0x4a401388f7119a 0x45c5008a510196) (w 0x90c46a877108ba 0x9c43a41178076 0x235408b8a210a3e 0xee01d8243119a))) (q (q (w 0x11e208bc67f1109 0x1c3400742438936 0x1dc62fd863c8e1b 0x261436048758bea) (w 0x261a360c41f0002 0xbba466c2f305ee 0xbbe33f867d0af6 0x109a107c20f001d)) (q (w 0x109428b44a7894e 0x112c2a248d58842 0x2616269866291ef 0x1f9a500c2250691) (w 0x1502510c6870d2a 0x12e42914a518916 0x29561d8840494a7 0x13ba52bc66d0805)))) (q (q (q (w 0x1d43784a59888a 0x64a52ec79114b7 0xa342d94a5f8cf2 0x199c331846514c3) (w 0x28d40a4819294c7 0x299e314899694cb 0x29a629b80f10325 0x1512535c3b30731)) (q (w 0x1a02536c1f50946 0x110c2ba4a6f8c46 0xa343314a71889a 0x257e344895e94e7) (w 0x29d619185ed0c39 0x18ea53bc68f0805 0xb842e94a798bf6 0x16e42d2859a94f7))) (q (q (w 0x112401c4a7d8c96 0x15fc2ec4449803a 0x2a0652e819694ff 0x2a0e2858505084d) (w 0x129a524c5031491 0x16b421344a78942 0x64a542c9510ba6 0x6b43844a87829a)) (q (w 0x6401c4a898dca 0x13ba00cc0b3015e 0x844944a8b886a 0x15c51c4a8d88fe) (w 0x2a3e1b3863e9473 0x138a548c6250d01 0x26bc2fa4a9381e6 0x2a5e06f8146952b))))) (q (q (q (q (w 0x29a254cc0ff09c5 0x3fc0c94a9b836e 0x8c42c18570953b 0x2a860d8872c953f) (w 0x29a2551c5310a79 0xd5c53b4aa58292 0x1b1e363841e954f 0x51a554c64d0d01)) (q (w 0x2a8429e4aab805a 0x214e42987a09543 0x1e84424857b108d 0x73c20148478f3a) (w 0x2abe4558794955b 0x2312558c4830a7d 0x6ec2a04ab383e6 0x2ade26985f0956b))) (q (q (w 0x11e2429c8530f39 0x14ea55cc47d0046 0x7c2404abb8906 0x2ae255eca33086e) (w 0x1a143404abf8936 0x1bbc041874a9583 0x11e455c843c9587 0x2b1e1f38794958b)) (q (w 0x1c3c564c0f109c5 0x119428f4acb8a1a 0x2b3e1d98396959b 0x1d2a568c1bd0e95) (w 0x1d2a569c6ef0376 0x139c23c4ad594d2 0x161c118857095af 0x183417f85f295b3)))) (q (q (q (w 0x2b7621c857695b7 0x21762b7885d0aed 0x15dc56fc02108fd 0x64c3a54ae18872) (w 0x2b960e7854095c7 0x2aba573c6090cc5 0x64a574c1bb03a2 0x2b9c3d34aeb81de)) (q (w 0x2ba43774aed8d0a 0x183417f85f495df 0x1b16362841e95e3 0x2bce2fd85470be1) (w 0x17c42fc83230c41 0x2bde0e0840295eb 0x15ec312868b0c75 0x2aba57dc5fb15f3))) (q (q (w 0x14f457ec1b7039e 0x2c062808aff8e1e 0x2b0e0de81d11585 0x6ec3ca82e50ddd) (w 0x3fc1a24b03837a 0x2c1e0368182960b 0x1e9a584cac308f9 0x3fc3c84b0b8cc6)) (q (w 0x2c3e0d88192961b 0x1934588ca6b0f29 0x2c562bf85d09627 0x1e9258bc36714ed) (w 0xd742034b1990a6 0x2bb434587a49637 0x153e105854e95db 0x8ea188c2090621)))))))) (q (q (q (q (q (q (q (w 0x82c2a8423b840a 0xc3e104830e8aa3 0x9d2138c20704e1 0x81c1394275840e) (w 0x906102824084e7 0xc32189c2090625 0x824185430d8412 0x81e10382768617)) (q (w 0x287213bc2091139 0x21c509489d87f6 0x9be0ff826e9427 0x215a302c5590c09) (w 0x156430348578d2a 0xbf610082fc8c0f 0x12ca2abc5570b4d 0x7f411544b38836))) (q (q (w 0x8a60fe82288457 0x152a2a6c2030a99 0x14d444d454b8406 0x226e46588f08b4f) (w 0x15f2464c8c911e1 0x1a34533457d8aaa 0x21ce34888729197 0x2942508ca1111a5)) (q (w 0x80417d4a1d8d22 0x136e31784da85f7 0x258a4e4c6271391 0x18bc4bb49638c9a) (w 0x294629984e292ef 0x29aa533c6950a79 0x14d40c94a6b8c9a 0x2c7e2dd8560963b)))) (q (q (q (w 0x24c254cc6351531 0x18d43404b218d12 0x2b2e29b8aca9647 0x2492c9271249) (w 0x1a7c000469d8d3a 0x634d80008d3f 0x83234dc6a70419 0x1aac10646a78d52)) (q (w 0x1aae356820c8d53 0x107a106c6af0419 0x1b84367441f8d86 0x1abe37086b28d5b) (w 0x1a9a000c6e30001 0x1b8c20f46a78dc6 0x1aa636f86a8883f 0x1a92355c6d90d55))) (q (q (w 0x1b3434e46a58d9a 0x1ace36686c48d3b 0x3a34fc6bf0d3d 0x84c0074205840a) (w 0x82e105800e8427 0x3a104c209001d 0x1d2400742118422 0x1b0e3be800e8d7f)) (q (w 0x3a362c789001d 0x1cac00746cd8f0a 0x1b663c6800e8d9f 0x3a36fc781001d) (w 0x1c10d400f8dda 0x2e005821a800f 0x1532006c00d0435 0x10742a5421b883a))))) (q (q (q (q (w 0x86e2a9821a8a97 0x1aea2a5c5530a95 0x133c53a454d84a6 0x1b8623489fe8d77) (w 0x216a371c689111d 0x14dc54e46ed8c52 0x1d2631489e88e57 0xe4a3bec5371531)) (q (w 0x18d454943938cee 0x1e1625884dc8f03 0x1e9c20886890f29 0x1e362df86808f13) (w 0xa2410a85950bb1 0x153c2f8485b8b6a 0x27fe21384d3111f 0x27fa53ac40d0ccd))) (q (q (w 0x8224ffc427099a 0x2742549c00b000e 0x16a43314a9986ce 0x2c962d488a2953b) (w 0x1af2593c3b30809 0x2c5c38746bd8d3a 0x5ac0f081db0f2a 0x19a41d583a302de)) (q (w 0x17e406687a515ea 0x2c443c94b178352 0x29a43a5816503c2 0x1e9c3cc870f0c96) (w 0x2c5c30484f90a1a 0x119423185450352 0x147c0a482f108b6 0x153c29185f10bf2)))) (q (q (q (w 0x1492588c4250f3e 0x3cc2704b1788b6 0x2cae22b8ac49653 0x27fc58884bd091e) (w 0x128457687a09623 0x5244634aed88d2 0x2cbe0d48a69165b 0x17e2598c64b0d01)) (q (w 0x1a02599c5f3099e 0x6543a54b3592aa 0x2ce643d8680966f 0x17442ec82890b69) (w 0x2cf61b384029677 0x2cfe3cf8a7d0f41 0x6740b581ed1625 0x52459f849b0a8a))) (q (q (w 0x5bc0b54b138f26 0x126c185854507ea 0x1e9c3338a630642 0x11541d380cd1626) (w 0xbc428f85231256 0x109c26985470bea 0x199a531c427156e 0x2c4e3318ab794c2)) (q (w 0x298e21384cd14c5 0x29f25a0c19d0a45 0x24d42024b438a8e 0x10e43b34b459082) (w 0x2d260f58544968f 0x21044c94b4b8946 0x6a40f081df0f2a 0x2d364da85d69327)))))) (q (q (q (q (q (w 0x1d9a5a7c4110bad 0x2d46005800d000e 0x1a025a9c0e9034d 0x10343344b558c52) (w 0x1c40ca4b578b52 0x2d6e0da8a6896b3 0x2d762bf89ab0bb1 0x1a025afc0ff032d)) (q (w 0xf9c5864b618ca6 0x2d843c94b0d9156 0x2d962478a6296c7 0x12f45b3c4570a3d) (w 0x10940f9851716d3 0x13c0484b6b8a8a 0x115c23e8ab90a4a 0x160c14282e696db))) (q (q (w 0x16a42e885d70cd2 0x76c0f88b6c96df 0x2d942a284250a2e 0x2d3459f4b6d94c6) (w 0x46c0918766967f 0x2bd42a38b3e96e3 0x2cfe3ca81a90f4e 0x2dce33483ab14ed)) (q (w 0xd9c22a8465167e 0x13ec25e870f0a3e 0x6a45b5879516da 0x1e9453184250a8a) (w 0x57c3c94b3f96ca 0x257c201872d0766 0x2dae0ac874a96cb 0x2db60e081b50e5a)))) (q (q (q (w 0x1e425b2c36716ca 0x2554340863507ce 0x2dd63cf864b0942 0x2dde038845708f9) (w 0x1d2c38780f1032e 0x15140d481e103e6 0x2dac49a4b7596ea 0x5240e5840514d2)) (q (w 0x24d4286870e926b 0x12843778525113a 0x2cd249ac4a308c6 0x12c42914b6b8c96) (w 0x264c3964b798292 0x2a94292499383ae 0x264c597874a96f7 0x264e2a287a70f42))) (q (q (w 0x14940ce8b7b0e95 0x264c2bf85d108ca 0x15140d4850d0e1e 0x1e9c5ba8795126a) (w 0x264e0d48a68926b 0x1c3c4c9819d0e95 0x14942a281490a1a 0x24d4573846508d2)) (q (w 0x2c4459f84f90f32 0x130c509493594c6 0x115c23e851f1327 0x24d42478b69124e) (w 0x16a45a7493594c6 0x1a2c3d387950f42 0x29d2597c6830d1e 0x1a4c3d387950c12))))) (q (q (q (q (w 0x151459787a50d0a 0x2cfe49a8a6315da 0x17442ec85a90f11 0x1e9459f87a10afe) (w 0x2bb45888545165e 0x2d423c4c93514c6 0x11fa49ac37906fe 0x298e0298003087a)) (q (w 0x199a576c0f109c1 0xf3c3334b11899e 0x2cfe0108204965f 0x256a5a7c1cb080d) (w 0x2be25bac3670c46 0x1c44384b7b8bfa 0x166a5bfc4e316fb 0x193c3404b818a92))) (q (q (w 0x28e455c87669707 0x19443404b858a3a 0xeac5b68402970f 0xd9c5b287a70cce) (w 0x2db60d98a6896cb 0x1bbc5b683eb0e95 0x2d943ca8545093a 0x2b525c4c5230292)) (q (w 0x6a45b2879503c2 0x1c3c29181491712 0x133428284d30f32 0x2b563d2842709e2) (w 0x1d9a5b2c3d902fd 0x29da5c4c16302c2 0x2e361b38b8b8766 0x65a58fc549163d)))) (q (q (q (w 0x18ac3404b8f81e2 0x2e4e3098b129723 0x14925cac1490a45 0x198a5cbc4550292) (w 0x140c2134b998c26 0x5243954ad595aa 0x17ec2fe8b0a9737 0x2e76196861c9617)) (q (w 0x6140c080c101c5 0x2e8601184ee973f 0x2e763318b9d0cd1 0x15c25d1c60f0be1) (w 0xbe43c84ba5843a 0x19a25d3c3f50f26 0x6f4396879507b2 0xb745a84ba98362))) (q (q (w 0x2eb64c28b9c9757 0x15ba32cc5fd0cb1 0x283a5d7c4310b02 0x11342e94bb18af2) (w 0xb942ec4bb38bae 0x18fc18e8604976b 0x181625b85f0863b 0x18125dbc2310ae9)) (q (w 0xc7431d46058c1e 0xbfc30885f2863b 0x6c40e48aae9773 0x2eee0ac8522955f) (w 0x56c3b34bbd8e96 0x17842a3856e977f 0x10ec08984ee9783 0x2f1623380aa9787))))))) (q (q (q (q (q (q (w 0x8ea5d5c5831755 0x6f42014bc7804a 0x29641a985749793 0x1a5a5e5c4310b02) (w 0x10cc2bb403d807a 0x56403f81a68867 0x1cb43778bcd8216 0x2bf40e481d10e1e)) (q (w 0x22ac3ca874b0352 0x1d9c11c8432979f 0x15dc22385708867 0x2f4e1d0866897a3) (w 0x9ca5eaca150ae9 0x1d2a5ebc28300b2 0x2f663b3811f163a 0xc72587c14d161d))) (q (q (w 0x34a18ec6b30db6 0x33c26246db81b2 0x6bc2024bdb8a4a 0xf9c1fa87950e96) (w 0x2f7e253854497bb 0x23625f0c44f1675 0x236629185f50292 0x1e540e28b450f29)) (q (w 0x2f7a5a2c6ef0e5a 0x160459d4be389e2 0x11542924be58842 0x11a42128b9c97cf) (w 0x2fae2d48b9c97d3 0x14fa59cc4f71671 0x141c213453f8a62 0x2fbe1ab840297db)))) (q (q (q (w 0x9ba558cab116b9 0x1c3a5aec6a90d6e 0x14925f8cafd0a02 0x16d42e94bf390be) (w 0x854126894708c6 0xa45c4823b0a4a 0x15fc2b7857107ea 0x178432b859a97eb)) (q (w 0x148c29284b108aa 0x195e298872d02b2 0x2e9a5fbc0290475 0x11544e04ba787e2) (w 0x270629185250962 0x2fde2b88bf70add 0x109a5fcc1490329 0x13cc2134bfb8b12))) (q (q (w 0x16142b74bfd89fa 0x2fb62878bec97ff 0x1caa600c0f11639 0x30162588c03972a) (w 0x147a603c14d0735 0x56c2914bdb97b6 0x18541b586469813 0x18541e486669817)) (q (w 0x303e1ee8668981b 0x3046211842515a9 0x304e1ed83dd16a1 0x3056074812115c5) (w 0x2ac260bc4c30bf1 0x112c5f24c198766 0x30762bf854e9837 0x3341a583a70615))))) (q (q (q (q (w 0x307e32385f5063e 0x2ff2610c0e91639 0x1e7a611c4bd159a 0xc042fa4b319662) (w 0x308c5734c258c1a 0x309e03280a89847 0x2b9a614c5ab0cc9 0x12e4615c4270b52)) (q (w 0x25542bf879c985b 0x15ba617c79f0b7e 0x11145624c31886a 0x284c59b4ac588f2) (w 0x115c5ed4c3380e2 0x143c2838427186b 0x1e6c5808aff186f 0xb2c35386b89873))) (q (q (w 0x20403e87668597 0x1ae61a6823a8d4f 0x2f6c28f84bb0d4d 0x2e4c2134c3b88fa) (w 0x30fe2128c34987b 0x1e325cccb99084d 0x310e3cf8c418c9e 0x2bfa622c1491865)) (q (w 0x14423e4c4789fe 0x2ba461d86ee80a3 0x192432c4c498a7a 0x2a86550874a8cb3) (w 0x2a2a5c2c0cf1709 0x1d9c11d84b50236 0x115c22e8021084e 0x10d4461847f089e)))) (q (q (q (w 0x15dc55d8c4b84a6 0x15443cd84351862 0x313e3118b34989b 0x845618ac70475) (w 0x15dc2b7847f04a6 0x2a82628c53d158f 0x12ec291815b02c2 0x10e42168767084e)) (q (w 0x312422b845d18a2 0x2c2c31d4aa18aa2 0x2c2e31185790b92 0x1e6c6268abb1541) (w 0x312622b84fe9543 0x313657e870f08f2 0x2a84628c78d0f39 0x1e94311879f0c9e))) (q (q (w 0x2d42550c7a31872 0x1a8261cc3d707a6 0x199a161c2c3058e 0x314e39682c787b2) (w 0x2f0626e84291781 0x1e5262acc390ccd 0xf9c1fa8ad195a2 0x3166217876698af)) (q (w 0x2cd262dc0210475 0x192c62b87910c6a 0x14f45f887990f3e 0x31763d2879b0f4e) (w 0x317e3cd8b010f49 0x2b42630c4691709 0xfe2568c3e507e2 0x314e0c381b118a6)))))) (q (q (q (q (q (w 0x11fc463842d1879 0x1d2c5e780831712 0x182462b8ad118a6 0x122c37784830a7a) (w 0x2b9a629c7a10a76 0x2ade3048457156e 0x1a9c55b886708f5 0x17c42f984b101a2)) (q (w 0x314c3ce854f0c62 0x14ec241848b0dde 0x31743048c5f0f32 0x1e84550879b0f4a) (w 0x1d2c57e8a64956f 0x2dc4090870f08ba 0x1e42532c0e9022a 0x25543258a6516aa))) (q (q (w 0x1e6c25e8a8b0f3e 0x29963d38ab71542 0x21ec5b5cb6b0f3d 0x1e9c31b8a6518a7) (w 0x18945984a65956e 0x1e9c532879d1092 0x113c42e4a65956e 0x6c4604872c9663)) (q (w 0x1a9c04184c30e96 0x317e066852298bb 0x183c631c4b90bea 0x117422b84270ece) (w 0x11fc23e8439085a 0x120c24586ef18ba 0x1e843cd853d0a76 0x11f2532caa114ca)))) (q (q (q (w 0x1c3c3778c5d1892 0x14ec57e84830916 0x211a632c7a10a7a 0x10a43c2885315e6) (w 0x122c3778c5d08fe 0x1e8429e853b0906 0x31943cc879d0c4a 0x2a843cd8ab714ca)) (q (w 0x1e9c325879e8a77 0x2ade30585f094cb 0x230c579c4650ba1 0x1e6a632c4910afe) (w 0x127c59d4c678a7a 0x144c0e684250dde 0x2c22634c79b0e1e 0x109c2e8879508ca))) (q (q (w 0x1bbc283849f176a 0x306c6338ae918d2 0x14ec2bf879b1602 0x127c59584269613) (w 0x1c3c37785070a1e 0x2c0429e8afd15d2 0x26fe24889be9603 0x14ec3cd8b091601)) (q (w 0x125c2c48b3a9603 0x125c5234b09884e 0x1e7c325878c948f 0x31a625c85f08f1b) (w 0x109a580cb010f49 0x143c57f4c6b930a 0x31b612a85d895ff 0x153c5a8857f0c8e))))) (q (q (q (q (w 0x17d42f885ab0642 0x109c26689850cce 0x2bfc55d8609153a 0x2a843cd87a51602) (w 0x115c4614aff8a76 0x153c25e8af49603 0x18dc55084251602 0x2aec3cd8c4715fe)) (q (w 0x10942884c478f36 0x113c2884c6f8842 0x11fc62f86a698e3 0x13342fa85f10ad2) (w 0x306c2884c5f89a6 0x2cec57486ef18be 0x2bba60dcc6f0f36 0x11fc5618795176a))) (q (q (w 0x223a5dac445089e 0x2ed428884d3099a 0x2a843cd8c671836 0x311c57f86370a76) (w 0x216a447c79b1576 0xc84185485b88ca 0x2bce5798b3a9577 0x29ea42dc85b1145)) (q (w 0x17ec2fa4a7b8b06 0x2c345bf81969837 0x18142134b7f9156 0x13ba623c5a90a9e) (w 0x11fc35384c10212 0x10d462388a298bf 0x11fa623c49f18be 0x2eaa62fc49f18ba)))) (q (q (q (w 0x17442eb88a30c22 0x2eae24f85a9153a 0x2d44633c3210ccd 0x17442ec85ab05c6) (w 0x183c2fa85f10ad2 0x183c3c285f10a9e 0x317c2148bab084e 0x127c3148c470f32)) (q (w 0x315c38786ef0f22 0x18dc29e8afd15d2 0x184418185f48f0b 0x251c0108b510ece) (w 0x16042e885750b56 0x125c5da853c9757 0x14ec57f888f0f0a 0x148a29dcaa10f36))) (q (q (w 0x12e433385f70746 0x18b459a45f78c1e 0x15dc4358c4a8f0b 0x2e42447c4351862) (w 0x30c2550c9550c92 0x1e943ce8aff8afe 0x2cea5c8c6230c56 0x10a422b85610af2)) (q (w 0x1e725dac47f08fa 0x1e6c2a88aa1111e 0x1202447c7a70f46 0x1e143cc4c478872) (w 0x1e9c3d18649111e 0x1e942fe863a98bf 0x2e446188aff0af2 0x1e7c3d3864918a2))))))))) (q (q (q (q (q (q (q (q (w 0x1c3a5c8c7991722 0x10a452880f1186e 0x13642a8857f0ade 0x148a528c7a30c5a) (w 0x10e4258892b177e 0x18ec2bc856f1782 0x12ec2914bbf8c5a 0x6543b381491783)) (q (w 0x16040388021084e 0x30de2b7847f0aee 0x19242988bbf0e59 0x1e943cd853b0bfa) (w 0x15445c8879b14a2 0x31443d18c5f0f4e 0x2e44316879f0c92 0x1e8c62f87a70aa2))) (q (q (w 0x2e463248b3494a3 0x125c4854bbf8c5a 0x12d425f84271426 0x149422b8523111e) (w 0x1cb4528874b02b2 0x1e6c29d87a70a62 0x17f45d385e4911f 0x15443248bf50f4a)) (q (w 0x223c3cc8bbf0c5a 0x1d2c0ac85230962 0x14c439687a314a2 0x242e3cd87a70a76) (w 0x19242a485bf0cad 0x195e3cd853b0f3e 0x18b432b890b0f39 0x29443a5888f0f32)))) (q (q (q (w 0x28ca447c7a70f46 0x56c3a587671842 0x24ac291814902b2 0x223c298872d097a) (w 0x242e3cd853b0f4e 0x115c2618433084d 0x14942918a5308ba 0x294611c8adc8867)) (q (w 0x10cc0ae815b0ece 0x10bc11c85748867 0x130c21387670b0a 0x148c22e84570972) (w 0x30cc2404ba78a4a 0x1d9c21c8a7d08aa 0x2e9c0a4815d02b6 0x1e743c884330a8e))) (q (q (w 0x1cb443d86310c6a 0x1e6c29d87a70a62 0x1e844858799111e 0x130c60444338f3e) (w 0x2fd621c8574977f 0x5743b38c218472 0x10cc2bf8791174e 0x242c3cc887b0c6a)) (q (w 0x1e9c298872d177e 0x10ce447853b0f36 0x125c2c08adf0ae9 0x12e43b384270872) (w 0x1494291845d08ae 0x524619847e90f7 0x21ec0ae87670872 0x223c5df843316d6))))) (q (q (q (q (w 0x1e6c3d385310e5a 0x10ce3cd886b0a76 0x10cc3ce86310f19 0x10ce3d3890b0f32) (w 0x2a2a3c6c24d0ae9 0x15ba447c0cf018e 0x10945f5490b9662 0x52460a823a9663)) (q (w 0x2dae2918a8b1482 0x115c4638c450901 0x2dac25a84bf084e 0x312c129844d086a) (w 0x10d42a88c310aee 0x2e9e2168bfe96d7 0x10e423889470d71 0x184c2b785710c8e))) (q (q (w 0x2e9c61e84270afe 0x1e7c32787848d73 0x1e163d18b6b0f32 0x52403881a3166d) (w 0x12c45f5c523166f 0x2ffc585847e97ff 0x1ae43d287a30ade 0x1544258851f08ae)) (q (w 0xd52585c4330f0a 0x1e541fc83b1154e 0x15343c9862d16fe 0x1e943d18b6b0f32) (w 0x11c42a884570d72 0x31c0b38b890a3e 0x1d9c0ad872d019a 0x148c4958b0b0872)))) (q (q (q (w 0x2f722a6c4330962 0xac41f387950762 0x15442a685d917ee 0x1cb40b387930f0a) (w 0x10e4495876702b6 0x148c28f8b0b08e2 0x251c2b8454d8962 0x2c2c238854d0b06)) (q (w 0x12c428f85510f0a 0x1d2c61b8b348a9b 0x94c010823b07ea 0x1e6431685770ade) (w 0x1e7c327855116d6 0x115c22e847f0f46 0x93411d46b988f2 0x18b443386b88f0b))) (q (q (w 0x15343d18b6b0f32 0x310a2a6c79b10d6 0x1e8c2a6879d0c56 0x1ae623484268a9b) (w 0x199c331846914c1 0x161c1b9864690cf 0x17ec3048b18954f 0x223c0748bd89617)) (q (w 0x2b8a58cc1491516 0x1d9c277811f01d2 0x17e428d80cd0856 0x13fc58c854f0c0a) (w 0x24ac29184570292 0x1e6c25e8c230a3e 0x2b32571c4330a9a 0xa342d988c718c2)))))) (q (q (q (q (q (w 0x147a58cc6630cce 0x2cd622b88c7170a 0x1bbc35384c317d5 0x109c216847f143a) (w 0x21ac2a6879b166a 0x1e6c3d08b190c1e 0x2472435c54d0866 0x2d4448ec4390472)) (q (w 0x33419087670616 0x24ac29185f50742 0x21ec24b8b849633 0x2c6425c84c3084e) (w 0x198c33385ab0b52 0x11742f48baa90f7 0x160423c847f0ade 0x183c59a8427085a))) (q (q (w 0x21ec30789bf1633 0x21ae2a6843310d6 0x1e7c2f9839f16c5 0x1e7c2df854f0cce) (w 0x1e6431884330a9a 0x2dae435879d15c6 0x1e7c2df83ed16c5 0x1e7457187990c62)) (q (w 0x26ec31e4b6390d6 0x1a04329879307ca 0x18c43cf85bf16c6 0x21ac3ce8ae30f32) (w 0x2dac30487a50bf6 0x11fa219c4330a9a 0x194c1cc454d885e 0x231c0a483a30f26)))) (q (q (q (w 0xeac14682f10b66 0x1e7c33186670be6 0x2fc43cc486b9616 0x26ee311862d0f4a) (w 0x2e42571c4351899 0x26ee3cd84331376 0x2c2e21384bb1811 0x30ec22e84570ece)) (q (w 0x2b1c57484390dde 0x26ec5f2855115c6 0x1e9c21985310e5a 0x2b1e3d1879b0a76) (w 0x26ee3d389bb0f45 0x1a9c2cd815b17cd 0x2c0c2eb8bb50b46 0x195c2a485bf0e96))) (q (q (w 0x1e7c3ce862b1542 0x1bbc3d18649158e 0x1e9c298872d15d2 0x195e3cd84330a76) (w 0x1bbc32b849f1375 0x195e3cd843315d2 0x11f423f845d168d 0x13fc59187989377)) (q (w 0x1a9c3c889bb0926 0x1c3c57486ef18ae 0x1cb45df843315fa 0x14ec4aa8a650a62) (w 0x29963d386570f36 0x2a863538a1315a5 0x26ec532849f15dd 0x1cb432b8bbf1542))))) (q (q (q (q (w 0x10cc29d87a70a62 0x22443d24a658f36 0x18c40a3850706ae 0x9c213879901be) (w 0x1d9c217801d086e 0x11f423f845d08ae 0x2a8457e870f0352 0x14c43968657177e)) (q (w 0x1e6c219853b0f4e 0x224653287a10f3a 0x1a0431884ff0f31 0x1bbc249879f0c96) (w 0x1e9c2198afd0e1e 0x1e7c2df88910f36 0x1e743cd843315d2 0x2c0c5de489194ca))) (q (q (w 0x7421380b10972 0x117422b8767085e 0x224424f847d08fe 0x2a8457486ef0352) (w 0x14c43968657177e 0x1e6c219853b0f4e 0x18cc62b87908a77 0x95c60946578f3a)) (q (w 0x17c0c080af0156 0xf742d946ef9472 0x109c30786630cce 0x26ea448c4930932) (w 0x299623f842d1616 0x270461e815b18b1 0x18ac2a488470f4a 0x10a43278a650f3a)))) (q (q (q (w 0x11fc377879f12aa 0x14ec21981a9166a 0x61414785b2908f 0x6a445583d91752) (w 0x2bf4387842701be 0x41422e87669543 0x5640d38bcf0a4a 0x2a843ca83f9037a)) (q (w 0x6a442384930932 0x2bf43878ad118ae 0x211e3cd84330a76 0x1e540ad80d916c9) (w 0x211c353cac30d4e 0x2bf4387853b0352 0x21aa423c79b0866 0x317444889bb0a9e))) (q (q (w 0x1cb442387a3177e 0x1e6c219853b155e 0x15845d8859a908f 0x10a43ce85bf0a92) (w 0x11f423f8a6508aa 0x6a435345618f3e 0x2abc3968afd0e1e 0x2f3c58180b08d4f)) (q (w 0x1e8c5df8767005a 0x1bbc53286570ac2 0x2cd43cf86530d4e 0x211c568849f0f26) (w 0x1cb457e870f0352 0x1e6c219853b155e 0x10ce219879b15de 0x1a0229dcb8f0e95))))))) (q (q (q (q (q (q (w 0x2d34429456190ee 0x145c1b385fd086a 0x1e243d1870f0f4a 0x11fc2228ad508ca) (w 0x10cc60888d108fa 0x1e643168aca8caf 0x1e243d1865709f2 0x234423f8429088a)) (q (w 0x1e6232bc4331822 0x1e8c3c484f7171e 0x1e6407889248d4f 0x1e92377c74b09f2) (w 0x75c0d486ef16ea 0x79c38781ed0f2a 0x1a9c60888d10a8a 0x1d2c387865700e2))) (q (q (w 0x7b40eb81e70f2a 0x304446885450352 0x148232bc7a70866 0x11f40d484e7166e) (w 0x28b422b854508f2 0x1a9e2198c1111a2 0x2d12396cc4f0f49 0x1c437781df03c2)) (q (w 0x143422b870f08fa 0x10cc60888d11492 0x1cb40d487a10cae 0x10cc60888d10a8a) (w 0x2b5232bc7a70c92 0x1cb660888d117c2 0x27412681e105cd 0x17642b886ef0b5a)))) (q (q (q (w 0x14342bf870f0ba2 0x11f403885450352 0x30d439646ef88ae 0x10cc60886a70cae) (w 0x1cb462946578bba 0x10843d3850909ee 0x10cc32b87a30f12 0x18b461786808caf)) (q (w 0x13e42d487990ba2 0x195c60888d11492 0x187433346a78866 0x2e742d98219051a) (w 0x2cdc23d461d9492 0x231c5ed851f09ce 0x15140d4861d08ae 0x10cc60888d10cae))) (q (q (w 0x1e640d4853a8c3b 0x1c4541870f145a 0x2cd456a844508fe 0x10cc60888d10a8a) (w 0x16fc2b9879c8a77 0x7841738681049a 0x254423f809d0a76 0x188c2d5844f088a)) (q (w 0x2cd43d28b9d15aa 0x1544327861d0d4e 0x195c3cf85450f46 0x14ee2198c1111a2) (w 0x14ec3c485091671 0x264c3a5461d8866 0x3cc59b81970a46 0x15140d483ed0f22))))) (q (q (q (q (w 0x142c38784f70f32 0x1e24222847f00e2 0x10cc60888d10a76 0x1e7458c887a8d4f) (w 0x1cb63cf89550b7e 0x1a9c3c986530c39 0x195c29d872d0f3e 0x10ce2198c1111a2)) (q (w 0x14ee2c5864118a9 0x30e430ec6150ccd 0x17642d582e116a2 0x191a32bc53b0ba2) (w 0x16ac213893509a6 0x1cb632086628d4f 0x17423c9c6110ccd 0x1bba396c5a90e5a))) (q (q (w 0x13e43c48b2b0aa2 0x1e6c3d085091492 0x1e82377c6870d0a 0x1a5434887950cae) (w 0x1e2461a46578f4e 0x142452484f90a06 0x10cc37786570f36 0x1bbe2478a488caf)) (q (w 0x124429d86a71731 0x1a1c3ca87a10f4e 0x1bbc3cd86950d22 0x14ee21986570896) (w 0x142c1843d1251 0x104c1e2816b0bb2 0x199c49585231872 0x78421384d3099a)))) (q (q (q (w 0x28b42a281f503da 0x2542209c49b166a 0x126c2a284130822 0x1e6c3d387950f42) (w 0x1a34341868f0d16 0x104e219853b0f4a 0x612219c4d30c3d 0x9642cb453b8286)) (q (w 0x119c036461f889e 0x9406582048caf 0x21fc21a88828d4f 0x1e7e0aa876a8f3b) (w 0x1ee23d0c2630541 0x14c453347a5943a 0x13bc23b85268f4f 0xd9c3de4847897e))) (q (q (w 0x10dc28e848090a7 0x1334440486b9466 0x2246519843710f7 0x15023cfc1570f3d) (w 0x19343d449258a66 0x197e325865e926b 0x1a6a4c9c2bd0809 0x24624ddc2b3056e)) (q (w 0xadc1064a65894a 0x18ac5c34a678566 0x34005876a9543 0x2b0e1538574955f) (w 0x17042df87910f6a 0x111422787b712a2 0x841548784958f 0x16e456387b88553)))))) (q (q (q (q (q (w 0x134c63147858f6e 0x11fc1568576958f 0x16fc3da85c10f22 0x175a565c5510f6e) (w 0x2b1c21384650556 0x14c046876b1596 0x1e443c2847908fe 0x1edc2dc87b90b82)) (q (w 0x2b2e0038aae958f 0x1d32568c4d318d1 0xaec5934ad387ee 0x19fc3388ab495ab) (w 0x1bc424d87b10906 0x2b1c2dc87b9093e 0x17043c88ad30f6e 0x307c2914ab58f6e))) (q (q (w 0x2b1e2bf856f0aa2 0x24aa571c0890901 0x1e142488427099a 0x1eda574c08908fa) (w 0x2ba4577c7b90b72 0x2bf61d5839a95d3 0x1eda574c45d15d1 0x2ba657487910b82)) (q (w 0x2a0c3d78ac90e21 0x10a433f867b145a 0x148c0b0874d156a 0x1dac3c28427099a) (w 0x2ad42df87b50872 0x147a564c7b715d2 0x109422b8bdb0986 0x10e43b584351592)))) (q (q (q (w 0x2ad43db85bf0f6a 0x2a8c3df4ac995d2 0x15b42e582ae9607 0xdc19281469617) (w 0xb5416b8aaf03f2 0x9d458585d905a2 0x2c0c4c286670b56 0x1cbc54d81b10e22)) (q (w 0x5840ad88df0e9a 0x19fc33885230292 0x16e43dc85c10f22 0x10e43b584350f5e) (w 0x2ba43db85bf0f6a 0x11c423b8ac90f62 0x133426984d5156a 0x27c43c28457084e))) (q (q (w 0x1e1422b8427099a 0x16fc3da84390ed6 0x11de5748ab50f6e 0x11dc3c2ca4f0a49) (w 0x16fc3da84390ed6 0x11de5748ab50f6e 0x215a46fc3db0ccd 0x8b42b84a4f8906)) (q (w 0x14542118518955f 0x146624e85448a2b 0x112255acb4b1505 0x2b2605580af04ae) (w 0x2ba61ea83d11595 0x3060c080c10309 0x2cc12f84530031 0xa1414486689607))))) (q (q (q (q (w 0x2c6612982409617 0x2cd6040807d0ed5 0x305a59bc44f084d 0x17ca59cc76b0612) (w 0x175a5a2c3010c1a 0xa2c0364b47850a 0x2b2a5b1c17d02fe 0x109a5b2c37706fa)) (q (w 0x2dd64638b6b885a 0x1d5c0d786730805 0x1f1c0ad87390762 0x140438d4b7f82ce) (w 0xec5bf835d11d2 0x1e125bfc9df11e2 0xfa44f74b8588ae 0x134c4f985f51386))) (q (q (w 0x5245bf8b85084e 0x13bc21580cd02ce 0x277c47884bf018e 0x1d8c4c488ca9387) (w 0x2dfc4fb8bac96ff 0x19e433f85dd0a92 0x27645fe89f308aa 0x14d4478845709fe)) (q (w 0x17c42fd88ca93ef 0x156c2a789f70ec2 0x27645fe87630a3a 0x14d4478845709fe) (w 0x1de45208bd493ef 0x27dc3ad888f086a 0x13fc3b189d906c2 0x115c22e851d17fa)))) (q (q (q (w 0x14d4478867d0ce6 0x2dfe2a8857693ef 0x1de455e8021097a 0x223c21a8481009e) (w 0xfb44ef4b8591e2 0x22241518225170f 0x27bc248875f057e 0x20404684270dd2)) (q (w 0x2ae4240844b00e2 0x2e144f9893b0cfe 0x14d421b8a33096a 0x71c3944b8991e2) (w 0x1d5c5c485249723 0x19e457e86689713 0x2e66048847c95fb 0x1de25d4c4b50a3d))) (q (q (w 0x2c7a5d5c521018e 0x2c7e3b1857b0cfa 0x168c5d8c26b0b39 0x5a4237874f176b) (w 0x11ea237c6790cfe 0x11fa5dec4370102 0x148a5e7c4370102 0x151c2d04bd5818e)) (q (w 0x2f764fb852297b3 0x23c408d81230ef1 0x19f433f89c097cf 0x2f9c4ef49c18cf2) (w 0x117447884ef13ee 0x2ff458f876093ef 0x2c7e25f80cd0bf2 0x2eaa5f0cbe110b5)))))))) (q (q (q (q (q (q (q (w 0x148a55ec8f1157a 0x13bc3ab8abd13ee 0x13c2904bab91e2 0x2eac5f5c45d0902) (w 0x1d7c5fe885a9757 0x153c4f98523163e 0x115c23884290ab6 0x147c22e87790856)) (q (w 0x2c7e4788bab086e 0x19f42f0c9890bc1 0x2343bc4bab8cf2 0x125c23c4bf18112) (w 0x109c22c8a3a97ff 0x10dc2158779112e 0x23c458f84b5097e 0x115c58485e0912f))) (q (q (w 0x26fc33c867d08f2 0x1d8425a84b1112e 0x23c458f84bd127e 0x225e00f8b888bc3) (w 0x1ca41dc85310cbd 0x1de40b4815d0e9e 0x115c29284e91712 0x1d943ab867317fa)) (q (w 0x2eac3af88f1097e 0x1d8449f85e113e6 0x2c7c25888f1097a 0x1de402785248bc3) (w 0x23c425f8481112e 0x11bc2348afc912f 0x1d3c135804b0292 0x24fc4f9852502d2)))) (q (q (q (w 0x12fc21b8779097a 0x225c21584270bc2 0xaba237c8f1096a 0xf7c10a82850482) (w 0x19a41f983e90c2a 0x28e42348663173a 0x5a40ae846f13de 0x109c2928055009e)) (q (w 0x225c21b842b0ef2 0x12f425f85e10ab6 0x27ca02ac8f1096a 0x12f449f87611382) (w 0x23c402a851d0bc2 0x9065ee851e80ab 0x9ac39483b1133d 0x1de43a7803b02b6))) (q (q (w 0x277c21b83ed07ce 0x1174120814913ee 0x1d5c478851f0a46 0x277a237c05513e6) (w 0x27bc1f982418482 0x1563ab805508de 0x2a2c5f58be70481 0x1543ad84350eae)) (q (w 0x2ebc485424191e2 0x115c2a88bfd084e 0x12f402a875b086a 0x1492237c8f1096a) (w 0x1543ad846f170a 0x26cc2bb40558482 0x90454a85508483 0x13cc4ec881306c2))))) (q (q (q (q (w 0x3a433e84f509a6 0x10d45f58be713be 0x23c454580550a6a 0x2ff44cb881288df) (w 0x28d42fa84570bf6 0x2f9c4ef867d0ce6 0x4244ec80c9111e 0x11bc440801f0ef2)) (q (w 0x15429a843517d6 0x2af22f0c8f11516 0x15bc227842708ae 0x2fac23785e10aa2) (w 0x11be47884351516 0x23c45f58abd09dd 0x27bc1f787c68bc3 0xd1c1a2822505f2))) (q (q (w 0x3a4237893b0cfa 0x277c5fe881306c2 0x27642778beb17ce 0x14d42f0845709fe) (w 0x14d440888f100aa 0x7c10445e180aa 0x2b442fc88810192 0x13bc2a78beb0bc2)) (q (w 0x27fa2f0c46f11e2 0x1784215846f16ce 0x9ac2d0489791e2 0x270c1f989ef132f) (w 0x27c429184550f8e 0x14d433c867f0a3e 0x225c49f89f300aa 0x10dc3bc846f1276)))) (q (q (q (w 0x2522237c8f10bc2 0x11ba2f0c215059a 0xfb43e3446f9256 0xa84112826b13be) (w 0x20fc4f7867f0546 0x1c44f980550a6a 0x13c3bc808d0102 0x139c25a8881097e)) (q (w 0x202a44bc46f11e2 0x1de4010889716fe 0x15429a8881009e 0x139c25a84bd097e) (w 0xa8a44bc46f11e2 0x2526149883f0cfe 0x124c4a4808913dd 0x2ff43bc845708f2))) (q (q (w 0x15dc485821d0042 0x15429a888100e2 0x23c427384b5097e 0x22023bcc5c508de) (w 0x139c25a84bf17e2 0x2fca4a4c46f11e2 0x225c478846f096a 0x1f1c1778b86912f)) (q (w 0x282c5fe826b1026 0x225c23c845508ae 0x24fc4f989ef09ce 0x12f42a887791276) (w 0x14d44a488f108de 0x283c2cd42ef80aa 0x24ec49f86790cfe 0x15442138baf089e)))))) (q (q (q (q (q (w 0x115422b885f13e6 0x12d4177880f097a 0x11bc47880550a6a 0x11e452388948ef3) (w 0x139c177880f0ef2 0x11bc25a80550a6a 0xd74201405591e2 0x11be1d882ef8ce6)) (q (w 0xc2a3bcc35d0689 0x22562fc85f10646 0x17e244bc9a70075 0xc8c2fc48f1897a) (w 0x261a49dc4bd0be2 0xc2c2fc427d84fa 0x1de249dc4bd1276 0xb2459347798cfa))) (q (q (w 0x25261fb8054927f 0x15bc2bb82530475 0x269e135880c933f 0xfac02a49b38736) (w 0x27660e0846e9387 0x28ca4efc1c514a9 0x72c42849ef899a 0x203c24f86f893e7)) (q (w 0xd1a4fbc2bd0576 0x11542d049ff8cfa 0x19fc04184811417 0x1be2507c0550cf2) (w 0x15dc2a38a0f169e 0x25243cd89f70ce6 0x4a40638524946b 0x295621c843508e2)))) (q (q (q (w 0x4b452a8a351019 0x268e0b189a294ab 0x28d421c8475034e 0x11d6406805514aa) (w 0x10e423889a30a49 0x4144604a3580aa 0x117423981a70216 0x1ce252ac0550a4a)) (q (w 0x5940ac87c713be 0x11d254ac0550ce6 0x2a5452a871b06ba 0x15dc2a38a0f0df2) (w 0x894405880d146a 0x1e6c4fb821d0666 0xfd402a44759292 0x9ac1f887c6941f))) (q (q (w 0x1ec402a8475101a 0x11d64a4879b141e 0xa8251ac9a70f8d 0xaec1f887c7134e) (w 0x19fc03880830df2 0x269e4a4879b00aa 0x230454ac0cb0a45 0x11fc23e843908ba)) (q (w 0x202c02a89a7034e 0x1e6c50787b1044a 0x25724d3c4751292 0x269c4d18abd8116) (w 0x154112880b08ea 0x283c3d889490f36 0x1e6c33c89b288eb 0x1ce41d881491292))))) (q (q (q (q (w 0x1540b287c702b2 0x26ce3398404934f 0x1ec41ae8a550e35 0x2d4a52ac9a7141e) (w 0x2954151834700e2 0x15433e867f13ee 0x283c3d889490f36 0x2c223ac9a708ea)) (q (w 0x16cc045803505c6 0x109c071800700da 0x1344197828f1182 0x199c334845d018a) (w 0x148c292817f0302 0xec440a8739118e 0x19cc20086e30756 0x27de23a89a700aa))) (q (q (w 0x42c082845d1181 0x295602a81a708fa 0x1c6c57ec8c717d9 0xfec4fb88e906ba) (w 0x27de4d38a0f0f62 0x97c23f8a550891 0x1be42ec80830162 0xac415e82bb101e)) (q (w 0x1e6c02a847513ee 0xfc43e389a71292 0x12fc291447580aa 0x11d41f587da934f) (w 0x113c2ba447580aa 0x1c6408c870c93ef 0x295621a8576941f 0x21c5098965001d)))) (q (q (q (w 0x284e02a808b0106 0x1b620d2c1a500a9 0x284c1af8b1f8a02 0x20c007847503a2) (w 0x154043808b1192 0x2d3e1f5803a9193 0x22c043876b1192 0x21c38683f500aa)) (q (w 0x101a464c0550116 0xaec3398b5391ca 0x74438c8afd0076 0xec423889b0dee) (w 0x23240b083f507d6 0x15404184750a66 0x271c4ba48c9834a 0x226c37b87af0076))) (q (q (w 0x5841fa884707d6 0x15404184750a66 0x696464812d034a 0x1dac01d835d1425) (w 0x22c04383f507d6 0x69400781cd00aa 0x21c041808b1192 0x1c320d2c47500aa)) (q (w 0x211e1ae835f163e 0x1b3c42381c913a5 0x11d4435876b0ede 0x58c0ac83f107ea) (w 0x6941f5803b034e 0x164c323484780aa 0x2cac10b832f0922 0x51c2838bed01ca))))))) (q (q (q (q (q (q (w 0x7621c801d085e 0x11fc240846317d9 0x23944e3801d10d7 0x22b40ac83eb06ae) (w 0x14cc3d781a702c6 0x274c02a83f508ea 0x211c47a87370392 0xfac1f881590076)) (q (w 0x11d42998055034e 0x11bc47a401d834a 0x11d40e1805507e2 0x271a237c055169e) (w 0x11d4299805507d6 0x1ff411289fe908f 0xbba44dc79914e2 0x148c268817f0756))) (q (q (w 0xec0e7889b084e 0x5641f5847f118e 0x1c64423846f0e6e 0x1540858025004e) (w 0x14cc4a480e9034a 0x58c29242ef88ea 0xbbc3d7446f88ba 0x15423788ad023a)) (q (w 0x47600e84750a66 0x89433e83eb112d 0x82c2bb86c30ed6 0x148a177c46f040a) (w 0xbbc27688478342 0x14cc0878a0f01d2 0x1d9c08f846f0242 0x7408e811f08de)))) (q (q (q (w 0x7623a894900aa 0x740b08a95034d 0x267a00ec055034a 0x77401d411d886a) (w 0xaf40ee87da8243 0x1e6c00e8055107e 0x101401d41a59292 0x89c110898683bb)) (q (w 0xc4419186468443 0x740ce8054844f 0x11be15e8b1a85df 0x10d451b88611515) (w 0x1334273888088eb 0x10742a989868ecf 0x1e6e21a85748aa7 0x148a430c3b30edd))) (q (q (w 0x269a177c2ef0ece 0x9ac1cb489782c2 0x9ac33c83969137 0x8401185769193) (w 0x25d615e82a08047 0xbba4e9c951084d 0xbbe00e8055033e 0x233e1778949119d)) (q (w 0x12ba4a4c1590a49 0xfc402a44af94e2 0xaf409086f693ff 0x6a44d94121857e) (w 0x1eba4d9c03b003a 0x74c38c83f508de 0xec4d983b10e6e 0x4844ff88f51386))))) (q (q (q (q (w 0x6a402a86730a66 0x48646782ef003a 0x19cc23783f50f61 0x233c00e81a900aa) (w 0x1ce40e9871b0242 0x48400e80550762 0x45a4d9c055169e 0x11542cf411780e2)) (q (w 0x272617c89c89387 0x15433983eb03b9 0x4840d2801d0352 0xfc447a41219366) (w 0x48617780550242 0xbbc4008533101d 0x31458341218242 0x148c33489f90b56))) (q (q (w 0x201c39b81d50cce 0x26841d583b30762 0x38c58341a59006 0x2efc26786110b56) (w 0x75433385230cd2 0xeac1d8873703a6 0xaec50289c683bb 0x6a433984050806)) (q (w 0xfac01d88cf003a 0xbbc02a83f50f5e 0x271e21789fc9367 0x26cc1d981dd100d) (w 0x11743ff826b034a 0x19e43d7852508ae 0xec1fa8121119e 0x6741f888f507d6)))) (q (q (q (w 0x6961778055003a 0x148a0eeca53084d 0x7744e388c10986 0x14cc292845d08ae) (w 0x6740cf8121034a 0x11fa090c055003a 0x111e24b8b3b088e 0xbe446788c91019)) (q (w 0xfc447a81211022 0x69429987b105de 0x148a464c05507ea 0x3cc3bc48cf9622) (w 0xec439c81d30e36 0x48440882f91192 0x23d40d285330f62 0xfd41f583f10076))) (q (q (w 0x76177801d00aa 0xa8a02ac57f0ae1 0x3cc4d2412180e2 0xbbe21689f6834b) (w 0x15123bcc2bb0809 0x19cc4ad48c98dde 0x232400e48f58cfa 0x10f6222843c92b7)) (q (w 0x21524afc35d12bd 0x15242f148558ce6 0x26ce2c485d0934b 0x264a4fbc6851551) (w 0x27fe34289fd877e 0x281607f863509c1 0x1f6c3a881bb0de9 0x2bf631a8b289427)))))) (q (q (q (q (w 0x1f3c3af814d0e7d 0x2c463498836960f 0x1b12567c64d159d 0x1dba58fc00b000e) (w 0x2ca6006800b000e 0x34003800b0d7d 0x2c00688be96cf 0x16ac2f04b7f800e)) (q (w 0x186e334861a8bc3 0x1762034c0690165 0x1b4c10d4b85894e 0x151423581848da7) (w 0x2e263048664970f 0x51a5cec5490f69 0x42c018898b9316 0x2ebe2a3859c9757))) (q (q (w 0x128e25184a9084d 0x12a616882cd16cd 0x1afa5eec15d0a49 0x251a5f3c07d0102) (w 0x16342b8856f0886 0x108c2538be48887 0x16ac1268b6697e3 0x101a5f9c5d10bb2)) (q (w 0x2ccc2134c118d2a 0x30562bf85d29827 0x129a60fc5ab0cd1 0x1502617c5ab130a) (w 0x743ab8c338d2a 0x1ba40e28483185e 0xf5c3a883dd0e52 0x5aa617c5ab0cd2)))) (w 0x7246194c3580ae 0x30bc256801d0eae 0xf741eb87290ea2 0x30be2d584830cd2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,515043509127709532471063355532),(14,1835103),(17,127008760782983),(29,12885680192),(30,14352192925980401221638),(40,114362766680203),(42,1121528813870399654),(52,62871706577759590912499848),(96,846764701413171340),(139,5276250742471822540847),(142,8523413693779313803398),(144,644075223075119142),(210,4464643538426188316697),(238,133604354621594),(258,91819019944070),(259,102266259726474),(260,98416089710726),(261,124804368777350),(262,14905419600110310195234),(263,92918531571846),(264,95117554827398),(265,99515601338502),(269,194621209362531),(272,17115838850114959986196219847254360074),(275,75264561540079722029277330),(276,10847144907794660253702),(277,10847144912192706764806),(282,1044962122311065775),(285,819750800968704134),(286,1035927981531660455),(287,1035923583082487942),(288,69823804902843752720556054),(289,132506252296390),(311,10994736874783114616842),(312,102266259734699),(313,95669055742090),(314,102266125508746),(315,837771247731761298),(318,16616688737389691836617105506075492358),(340,100067437764751),(353,123616834470152191827386402),(355,139104597057693),(357,2271877479334687806636249575604240),(374,1080969475564880016),(375,15503794342),(381,282280554095039643588122443794),(382,11289920815357093109778),(388,1094477525801844870),(389,837769598330101906),(390,1089973376620331187),(391,1089971177462849682),(392,1089973376486105234),(393,1089973376620322962),(398,174245177351918909838624511247403660673090),(452,1116994424628682904),(457,4538173794148566745102),(521,11677712430),(527,14499591248083033849922),(537,138554908754100),(542,126458200121478),(545,1085494518957547689),(547,1135039610940366990),(548,109412682498185),(567,38689795484593007452487705),(570,127008022642830),(571,12214722614),(593,123709286916241),(595,132506252378321),(596,8892141388779454971934),(599,72544072581561033482879120),(601,1522263958689046546),(621,35063091947850996377903154),(639,14430077081),(650,136354475983000),(652,15100805265),(669,6936809025617322516620),(671,38690238350587407248916509),(677,194620672491619),(678,114362699333767),(679,1884387),(680,1982691),(681,245127845437653925773738852358),(683,13429788193594314162220),(688,74961887282221612415172702),(690,36574359983911165934223398),(691,35667370426252419142180911),(702,13282155690358707970088),(723,436879402505281550),(731,1135039063399211180),(752,9335169526511208620205),(763,1139544311555858619),(770,1139544311555875029),(771,13724936103172250435636),(781,9150688575525389566132),(782,139104932561077),(783,136355549880497),(811,914325292021031050),(812,4722929499351238410332),(815,4722929494952654897212),(843,14351864145614343323654),(844,1035945575596540038),(845,14315123789751604543522),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(850,3318039),(851,116009685147786),(852,14647165183078376472610),(853,14794739135668052885538),(854,3187043),(855,3186983),(856,1261707),(857,14942313105852063088706),(860,130306356682952),(861,136355885244595),(862,11326598117525976858630),(863,711649014735487006),(864,2028448957264014187361744988487686),(865,1035908187906162790),(866,1089951383434608754),(867,15052993570294320398402),(870,1080944184179867760),(871,702641815480746012),(873,224308023312483),(876,1116972981198831736),(877,63475173277808086433841299),(879,80273610948714),(880,130306155094188),(881,562985691509096496),(886,544971292731129894),(887,16711950545),(902,684627416971264024),(917,391843406298734618),(918,1139547611097333965),(932,544965794837291033),(947,14430134414),(949,819735405792378934),(951,837749804301860922),(952,1103452285571088440),(954,963869287847886934),(956,4722659249833927507985),(958,47833453879327),(960,423386198426705945),(962,1654931),(964,1094498417932353582),(966,1044962120431968425),(967,1135006073687965820),(969,139104529907893),(973,127558852731046),(974,136352797999223),(975,6715331001493094449206),(976,770176012641493006),(978,72542264228621425284743185),(979,4612122919272651685917),(1055,8264925050529462878257),(1056,864786795631353905),(1057,14228791500),(1058,13557637262),(1059,14094164119),(1060,131956831797359),(1061,4058499894839557218321),(1062,4722659247634904252433),(1063,112713499271313),(1064,4169392038360845123601),(1065,9150404751430072582169),(1066,4464539943539661078553),(1067,53331683188767),(1068,8855473062466563088465),(1069,76171477306276165937881288),(1070,9150666051479267770566),(1071,14228791499),(1072,56220437682920204058239037),(1073,14228791441),(1074,116561857282187),(1075,139104597442769),(1076,4058747597217511890986),(1077,136902486466702),(1078,4722875425365424463904),(1079,8855139778499468304443),(1080,13959807047),(1081,508960090515251217),(1082,73449991975810790912344120),(1083,136354878636151),(1084,131956831281259),(1085,14161592462),(1086,136351656632407),(1087,136353804632183),(1088,14228701326),(1089,136354878374007),(1090,4058765613815044628494),(1091,460561451242801847882538532878),(1092,460566288716981280709896552462),(1093,1008885485730537503),(1094,123708346867854),(1095,127008022683795),(1096,118207567478919),(1097,563016481458937912),(1098,8966135548799832473746),(1099,14429708435),(1100,3468235601431167705102),(1101,4501487472134567903279),(1102,1080959577744744497),(1103,4612113896130075885600),(1104,9334921783996583198860),(1105,9150670557827942711496),(1106,15100805274),(1107,1139547611231568050),(1108,851266649557827642),(1109,12952387614),(1110,963850593868234838),(1111,55314591967526261657600136),(1112,1008911880251514910),(1113,1008911879848861720),(1114,132506990682288),(1115,1008911882130563130),(1116,1135030260057505857),(1117,86322065752122),(1118,1134987379708313724),(1119,864771402066083904),(1120,1008886590141939808),(1121,127008023118026),(1122,15100805273),(1123,1679514),(1124,16711950496),(1125,544999333096251417),(1126,16616688732438838669006218255830958086),(1127,139102516641946),(1128,15101231313),(1129,1135024764445753439),(1130,136353804820632),(1131,8744306190573187448874),(1132,9003105598136620908603),(1133,123709286924448),(1134,1135043459901522039),(1135,139104596959389),(1136,963875885588340800),(1137,963870386419589150),(1138,9150548936445525671993),(1139,1135007169977966679),(1140,9150593972441799458873),(1141,1117010367815278650),(1142,1117010365936230430),(1143,1116992773750186014),(1144,133605831139506),(1145,114362968227982),(1146,563016481593090104),(1147,15101141152),(1148,1117025761380720704),(1149,1116998272918937664),(1150,1117015865104982112),(1151,1089988770453708864),(1152,1139547611231699122),(1153,1134993976173994014),(1154,136352327803005),(1155,1116998271308406814),(1156,127008023117966),(1157,1117024664487215302),(1158,1135030815182258288),(1159,136352327802993),(1160,9187528005075795230806),(1161,136354475286653),(1162,1117015863494451230),(1163,136355549806721),(1164,1139543210836205744),(1165,136354475802753),(1166,1085494516071604359),(1167,1085494517078286505),(1168,1117015865105063990),(1169,1135039057694302232),(1170,576514084456497184),(1171,963865988372881454),(1172,7674737343057508827270),(1173,1720459),(1174,131951999442974),(1175,1134992872366907451),(1176,4722929497701970985054),(1177,8929061886975671803965),(1178,837769594638655542),(1179,1134992875118403645),(1180,1117010365936238687),(1181,8966135551548611543186),(1182,1089957978155278366),(1183,38690238422629056958955537),(1184,1117019166458519654),(1185,1085495067505434797),(1186,8892375595203209781421),(1187,132505111175335),(1188,13557293213),(1189,16107036775),(1190,133055269232743),(1191,8486340030308973068315),(1192,16174882992),(1193,1080987069159964814),(1194,16107552879),(1195,123152752181295),(1196,123156980162656),(1197,16711417951),(1198,127007552815239),(1199,4611978782641884471321),(1200,4501487472134567878682),(1201,4612167936026263920666),(1202,3505174138770073845777),(1203,33249260316405307319509009),(1204,4501523500931586908186),(1205,138554371612844),(1206,1135039612819210412),(1207,1116998273120780461),(1208,7084382987553988771984),(1209,7932847631706153353351),(1210,4169459592354651783182),(1211,4280162592940209168439),(1212,16443343048),(1213,14094131339),(1214,13288718417),(1215,4612235490020338933786),(1216,4353949547791886106646),(1217,4058765613814977445902),(1218,16980476117),(1219,2028404384168011861222355525255174),(1220,9298275992726473170974),(1221,455616342022563348727372857480),(1222,92368641532038),(1223,1116998267818156087),(1224,7489927593561005318242),(1225,4722875425365692899360),(1226,3505174133821935853582),(1227,36876296263881447094837295),(1228,114359343890567),(1229,9039481125597648617532),(1230,37783433413511580656222258),(1231,8523413684433464967302),(1232,4501523500931586908202),(1233,1008893738108371040),(1234,36876591452328371157786674),(1235,14429667475),(1236,5030567478077582940749641472770080),(1237,797207507151323168),(1238,37782437037097581587726361),(1239,806209208243904534),(1240,851250702679736352),(1241,1121528814205796553),(1242,797207507151290400),(1243,1116976274834137143),(1244,9150422825756194070571),(1245,117269494144196338226946082),(1246,14094393503),(1247,16174973137),(1248,9334746118868748222559),(1249,7489927593561005318186),(1250,4058747597217444741134),(1251,132504641192071),(1252,309521584070567438007828676663),(1253,4058747597217511890958),(1254,4722911454162376327200),(1255,7084382990303103352984),(1256,4722659249284775673885),(1257,132505379897520),(1258,4353949547791953354790),(1259,16980541501),(1260,3505174140419878133785),(1261,7084261359569871495198),(1262,644075223075119146),(1263,4722659249284238778385),(1264,36876591447815424003498039),(1265,4169459582458711384078),(1266,136355885498548),(1267,4353683833214512390169),(1268,4464643520833666670617),(1269,4353949547791953354774),(1270,36574359992890324420861974),(1271,118211795402887),(1272,14094393491),(1273,4169392038360845066257),(1274,16980476085),(1275,4612217505313207337019),(1276,1103514963975757970),(1277,58336906516558436010918024),(1278,38690238422629056153649181),(1279,4612194960922563051549),(1280,4353895502396998934550),(1281,16980082797),(1282,423386199232012319),(1283,1085497268072218825),(1284,1044962122311188519),(1285,7489927593560938135594),(1286,851250702679670816),(1287,48060409819999336426815512),(1288,76170222540319003232927839),(1289,8265006123021417054241),(1290,1049409090042642488),(1291,7674750854956036792460),(1292,139104932765884),(1293,1013428127752880278),(1294,508960090515308561),(1295,1080943079768596527),(1296,138551351058529),(1297,14228742344),(1298,7084252354570109820987),(1299,14228750535),(1300,8375371309099063795786),(1301,9150449786876590481433),(1302,15101255884),(1303,127007553298574),(1304,14161641672),(1305,118211594076295),(1306,1008908577555210283),(1307,127008023068814),(1308,13959913611),(1309,13960298635),(1310,123709018071197),(1311,15101255889),(1312,118211594215559),(1313,114362766712991),(1314,114362766647431),(1315,132505581207753),(1316,16711950540),(1317,7084401006900636123292),(1318,123709488152718),(1319,114905475194911),(1320,127008761110663),(1321,16309199002),(1322,127008761372838),(1323,553978492321464352),(1324,118211594494102),(1325,6715263390866586460175),(1326,6715398548333900587023),(1327,553960348433203222),(1328,131957301805245),(1329,8486466158589485056139),(1330,1139543210634641553),(1331,122105197422654854925770786),(1332,391830761847865369),(1333,562985691509047322),(1334,123708817023121),(1335,4722915988552356315230),(1336,127007620407462),(1337,139104597024941),(1338,139104597057697),(1339,544971293066723360),(1340,1103452285571088488),(1341,1085497268072095913),(1342,563012083009732682),(1343,1121528813870252208),(1344,450662767886117317714666315798),(1345,15101165721),(1346,1085495067773632685),(1347,3468253615829677219862),(1348,5756068777307792465944),(1349,127008023134358),(1350,7674737343058112921744),(1351,4722911483302722936857),(1352,4722915988552020713566),(1353,810746350761476242),(1354,10336002195),(1355,64382089016960390979043464),(1356,38690090632500384821911577),(1357,436896994691334169),(1358,139104597450957),(1359,1085494518957400233),(1360,4722884457306845331515),(1361,4722929486155688968221),(1362,698105773145972761),(1363,1121530463137489065),(1364,4722929497701635309627),(1365,55616491349509745386070151),(1366,4722803367771655045145),(1367,1044962122311000233),(1368,41377110001486973951868260422294929440),(1369,15101075609),(1370,123705595469969),(1371,1121529913046376658),(1372,13960298631),(1373,851282596369686674),(1374,127007552954503),(1375,132506252296327),(1376,4612235522460697346142),(1377,1044962120431968431),(1378,126458200195274),(1379,9187577559523090120902),(1380,62871485144761566481203340),(1381,819754099772031030),(1382,15906521293),(1383,562985691509047338),(1384,16309305557),(1385,100067302621214),(1386,38690238206452975504982033),(1387,118211661660362),(1388,1121523315976364201),(1389,1121529913046130869),(1390,127008760971399),(1391,114362498211975),(1392,127008761315463),(1393,111063963394187),(1394,4722803383715915898905),(1395,139104933011692),(1396,7121294492848293650486),(1397,3468235601431167713305),(1398,4353854987594685997081),(1399,131953610055734),(1400,1121529911972389045),(1401,1135039612819472587),(1402,9298276039463033012434),(1403,4722659249834531463193),(1404,66528239034471),(1405,134698295500903),(1406,423386199232012313),(1407,1121528813870399703),(1408,127008023118029),(1409,70427603630808318149271692),(1410,4353823445353052389407),(1411,8855274911783164182555),(1412,1135044011469996236),(1413,16979992749),(1414,869290391432970263),(1415,3579091721102299471894),(1416,1135039056150757441),(1417,139104597442764),(1418,1121528814205984976),(1419,13758578827),(1420,1049465169229701254),(1421,4722659247085215547417),(1422,436866758121570326),(1423,8929034874177625145458),(1424,4612217506412718964801),(1425,4722915982503632887863),(1426,76473708761179823231574216),(1427,4722929468561154244640),(1428,837768498281513018),(1429,1035945575999709384),(1430,1679387),(1431,139104597008541),(1432,1139547061408899277),(1433,133605831123122),(1434,819735406262214710),(1435,15638102220),(1436,73450582312183234219262006),(1437,1135039612819472588),(1438,4722911454162711740441),(1439,91819019985034),(1440,14094180511),(1441,1022385842474016842),(1442,1121529913046163637),(1443,1085497266528559277),(1444,123709018054801),(1445,123708816728209),(1446,72846488431803294284185632),(1447,10671087680),(1448,810743601982406702),(1449,5030567478077582940749641472671776),(1450,4722915988552020639799),(1451,1139543210634780833),(1452,644066425908224026),(1453,391848903789723673),(1454,2150183021712667094620374800023562),(1455,3468379729263694438414),(1456,4722897968105995878459),(1457,61661120465599488792330378),(1458,7121276478450052571190),(1459,810742502202261534),(1460,16309215437),(1461,127007821758663),(1462,391830211756498961),(1463,626470506182366823995866988688),(1464,7932924206094562181166),(1465,9335115417333908570144),(1466,127007821717658),(1467,13960323087),(1468,679963),(1469,563016481593237607),(1470,13959225359),(1471,864790096045736000),(1472,36876480744838482845556810),(1473,4722897970854976381022),(1474,1085495068646342832),(1475,8301958174457740894356),(1476,1139547611231781052),(1477,4612230989720387518496),(1478,4612230989720387321881),(1479,3468379716619243560974),(1480,5829873742162616893457),(1481,1139547611030266060),(1482,1720347),(1483,614427),(1484,62871595888279701989441670),(1485,698105774689484831),(1486,8486321992267675230262),(1487,64080005226082965445083276),(1488,968389378673074311),(1489,1139544311555858642),(1490,127558852821031),(1491,136904701657289),(1492,14430150858),(1493,3732409076569069647885040536928391),(1494,139104865894636),(1495,8375371309099063795754),(1496,36876296268389996135145519),(1497,132506990485680),(1498,71633356313175553191927855),(1499,1044962120432017577),(1500,1139544311555612853),(1501,14094164125),(1502,968388282651123847),(1503,16308740243),(1504,14295449747),(1505,1040449725516685447),(1506,62871706699349633019265160),(1507,819750800968704151),(1508,4722803367771655045151),(1509,8892371093253520957623),(1510,5903674262249740050567),(1511,118211459817607),(1512,127008761258150),(1513,139104060137627),(1514,14094098579),(1515,130305752416427),(1516,8375371309098996416554),(1517,133055269994698),(1518,13557276811),(1519,132506252378272),(1520,76171477306276165937889483),(1521,132506252402848),(1522,1135039612752363721),(1523,711649015205322782),(1524,1139547061408637133),(1525,14094483595),(1526,16711778457),(1527,833236304170287136),(1528,1135039612752502985),(1529,626470506219260298397712891934),(1530,127558852329607),(1531,8560329705972183711912),(1532,698109621436669966),(1533,1121528814004502732),(1534,16711868620),(1535,132504708784326),(1536,3579060181061500878873),(1537,945803754194862111),(1538,391858801005035551),(1539,4501275802401184669725),(1540,14094147731),(1541,1139547610493149365),(1542,139104932552885),(1543,139104060022941),(1544,436884901741330464),(1545,1094498967956816050),(1546,1121528814205984944),(1547,133605830836371),(1548,338961285132181299076296216168329539706912),(1549,133604757094517),(1550,136905372803299),(1551,139104395690157),(1552,127558852468871),(1553,139104933011671),(1554,1121529911972421813),(1555,53199119357155448965939336),(1556,1139544862318100653),(1557,9335174031211086119112),(1558,9335174031211086110920),(1559,9335137983717805637662),(1560,127558852821207),(1562,7490215850328657715346),(1566,1139547611030192328),(1567,16242098381),(1568,4722897970854775021662),(1571,127007150162055),(1572,14430068889),(1581,819750800968704143),(1586,1121528813870309581),(1587,139104596959411),(1588,134156727894229),(1589,139104060276936),(1590,1085495067505270953),(1591,136354475983053),(1592,1117020815726657748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d44619c6950d01 0x30e634a8402986f 0x1c2c556c6951559 0xdfc1c183ab0ea2) (w 0x162c323866706ae 0x8742b8875a9877 0x1a041a384e30abe 0x1d54385835d01e6)) (q (w 0x15445fe8bed0c9e 0x14e400e85a90eba 0x157e3a686950ec2 0x72420282b10ba5) (w 0x19a41d583cf0e52 0x162c1f686950abe 0x1d322afcc3b0c12 0x1d42621c62f07da))) (q (q (w 0x1d84621855f07ca 0x1cb22afcc3b0c12 0x1d5c61dca490942 0x157e6068b670abe) (w 0x2922621c26b1415 0xf4c61b4c45953a 0x2ff43aa86310cce 0x1d5c00e86630b52)) (q (w 0x1d742df8653188a 0x2d9c2bf875b0c82 0x30de2af874f0b16 0xd5c1bf8aad0ea1) (w 0x292438587570c8e 0x198c1d585a917da 0x24f45d84aad8cce 0x12a43ad874b0b7e)))) (q (q (q (w 0x17645f985710b46 0x2ab430485510ba2 0x12a63a7875d0ca6 0x12a42e68985137d) (w 0x2ab634a8ae48e97 0x1d44572c37f0c8d 0x743ab8613155a 0x2fb452484270e16)) (q (w 0x120c3a585d30b52 0x157c5b384a90896 0x185433144a9986e 0x199c19286468abf) (w 0x12a661b84a90c2a 0x148a3a5c4ab084d 0x113c2cb4aad82be 0x30de2c3857097e7))) (q (q (w 0x31a2622cc2f0bad 0x21423e4c4b8c16 0x19343b24c4d893a 0x1a3441e4c4f8e9e) (w 0x1f6a489c913102a 0x19aa45cca211172 0x11342cb4a2187ba 0x17b4068831098a3)) (q (w 0x11b40364c538646 0xb8416d8b6698ab 0xdfc1bc8b6698af 0x111e210844698b3) (w 0x2baa62ec58b12d9 0xfd43a74aeb8356 0x7443ab4c5f87da 0x13fa445c88b0dd2))))) (q (q (q (q (w 0x16f45544c6180ce 0x237e30888de98c7 0x1efc34086510f76 0xf943d485bd18c6) (w 0x2fb443e801d1242 0x1e4456587af1506 0xb4c16f8c610f72 0x318e033806505ca)) (q (w 0x2b2c639c0dd0309 0x104416c82df00ce 0x2fe40bf4c758816 0x14343d8801d0376) (w 0xb8416d8aca97f3 0x2fe406e87a518ef 0x31d452e86f10376 0x1d3420583e90822))) (q (q (w 0x1ec400e8bed07d6 0x119c23e47a58a1a 0x2fe60388a5d0156 0x31e60d8814d0329) (w 0x1ec43d2872f16ee 0x1d342868bed003a 0x1e961f287a907d6 0x2fe416f844908fd)) (q (w 0xfa4208807114ba 0x6525fcc3eb0e9a 0xfac3a6814d0356 0x2fe438883e50f52) (w 0x119c0c04c7b8f4a 0x6dc0ca81490a4a 0x31ec39785450f62 0x1d34205841117f2)))) (q (q (q (w 0x2fe63d2871107d6 0x6dc5fe8b8f0f5d 0x1c445fc8a490f62 0x31ee1f5874d0f4a) (w 0x164c066895d0411 0x1354323817f0662 0x2b24026842709a6 0x11fc23e8acb088a)) (q (w 0x297417282d905be 0x103c2088c7b00e2 0xfac3a683e90816 0x220263dcbf90f4a) (w 0x2a1c3d44c7d80e2 0x29243d881b707ca 0x1d345fe87af01e2 0x1340374c7f87d6))) (q (q (w 0x31ec63f872e9903 0x1e963d2871117f2 0x7429b84f90f5d 0x3c40d98a8097f3) (w 0x292453687110de2 0x1d345fc83e90a1a 0x6ec0ca4a8187d6 0x60463a81490de2)) (q (w 0x11ac2898c790e5e 0x1d342058411084a 0x112c1f287a907d6 0x6dc0cb4c758f62) (w 0x31d45f6871101e2 0x1e943d78a810f62 0x31d61f5874d17f2 0x61458e814d0e5d)))))) (q (q (q (q (q (w 0x1c4426a80f1036e 0x28c2498bed084e 0x2a043d88c7514ba 0xfa420584110f5e) (w 0x1e9422583e50f52 0x2a061f5874d17f2 0x19a43df86870a81 0x1c4423487b1036e)) (q (w 0x2a042808bfd09f2 0x102c5fc87a50906 0x1cba3d2c3eb0e9a 0x2a060a4814d0302) (w 0xbac0dd8287032a 0x1cba143ca5d0de2 0x6540a4814d02fe 0x2b2c16c828697f3))) (q (q (w 0x2874378428798ee 0x31dc3dc828705be 0x65402e8a80850f 0xb7c565405d8126) (w 0x524452409385b2 0xa1c3d881951503 0xf943d4840b0822 0xfa41f5874d14ba)) (q (w 0x141446842878126 0x1ec4462871098eb 0x104414381bb0366 0x24c37883eb0e9a) (w 0x31e651f8544850f 0x31ee00e85370f5e 0xbaa63fc14d12c5 0xe62175c4a70946)))) (q (q (q (w 0x1c423e4c83829a 0xbc42fd8330990b 0x5b41cc865d01aa 0x2e6206ac64d0772) (w 0x5b61f583e91572 0x195c0c280e11445 0x38610c8a3902da 0x65436380770d3d)) (q (w 0x118424380eb01da 0x6dc29e85410326 0x37428d40eb898e 0x3ac3dc40ed89aa) (w 0x318c17287110a36 0x5fc0c2814901c2 0x1ecc3b487ad01da 0xa1c1f487910816))) (q (q (w 0x1ec41f5874d18f6 0x1e9420885451242 0x35629880d481c3 0x103c19786670f7e) (w 0x248463d82870816 0xf943d4814d0f4a 0x1ec41f5874d0362 0x352075c4110a8a)) (q (w 0x2fe206ac1b1029a 0x18642138465190a 0x3543df86690cce 0x38439781b101d6) (w 0xf943d4840b081e 0xfac3a68c7b050e 0x10442a289210f62 0x111423f40d58f4a))))) (q (q (q (q (w 0x53406a819500e2 0x31ec2a287b10362 0x1ea420883eb0e9a 0x2a6c3d740e187ca) (w 0x1c44076c47f0856 0x12c036809718c6 0x1cbc0bf81850292 0xa1c10c840b01c2)) (q (w 0x1ec41f5874d18f6 0x35421084110a8a 0x3545ac80ec81c3 0x1cbc06e8711036e) (w 0x38463d828701d6 0x1d3420885450f62 0x25c2a640ed87d6 0x1494026821300da))) (q (q (w 0x36c07681490302 0x108407080eb0e5e 0xa1c10c840b01aa 0x10441f5874d18f6) (w 0x38630c842681ab 0x8642db84690cce 0x1c4428282ea81d7 0xfa40dd81b30f62)) (q (w 0x31ec1438219042e 0x35420883eb0e9a 0x5b62e0888481db 0xac437880ed00b9) (w 0x31ec1f287a90816 0x120c20883eb0e9a 0x22143db405d81aa 0x17417287b90b7a)))) (q (q (q (w 0x1ea41f487910562 0x2f1c2ba405d87ca 0x220c43f879d08ea 0x19a43df864d0d02) (w 0x314407589210b7a 0xb9424c849d0f72 0x35402e807114ba 0x1e9463d8287042e)) (q (w 0x102c3c8874d0f52 0x10441f483eb07ca 0x199c234897880bb 0x60206ac44b0cd2) (w 0x42c3b540eb82b2 0x109428940ed820a 0xa2437042878842 0x103e026865685d7))) (q (q (w 0x2c3202ec3e700b9 0xdb45b244c787d2 0x16de4458a128a37 0x3b232bc08317cd) (w 0x183c33140ed821a 0x1e963448b268dc3 0x197a442c00d1525 0x14dc502465f8d0a)) (q (w 0x281629b8b5e9117 0x2ec22a9c2030aa5 0x14cc3c04a138ca6 0x24fe349893e8f03) (w 0x2eaa3d3c1c90f4d 0x85462e4a93842e 0x2c363418a6e9537 0x2bb2593c4211655))))))) (q (q (q (q (q (q (w 0x1a3459e4aed8a6e 0x8860fe82209657 0x2b0259ec537171d 0x1a342a04b598b72) (w 0x2d963478b4c96bf 0x2bf2120c6290481 0x170450945338a66 0x2b563448ad49427)) (q (w 0x25d2237c69308dd 0x1454949758b7a 0x2bf63248b0c9527 0x14fa576c62715d9) (w 0x73c595453f8d0e 0x2cae3258b58961b 0x21b25acc62b1881 0x1a5460c4b8f8d26))) (q (q (w 0x2ac634a8ab09733 0x1d125c1c62d1705 0x2e825d5c8150362 0x140b54ba1803e) (w 0x9c2ba4bb18006 0xa42b68b18978f 0x2f9e02c86988adb 0x2fe62b88bd10b2d)) (q (w 0x38a60ccb1703b9 0x22c4e344d789ae 0x314619686469883 0x317604680890d7d) (w 0x1c005800d0db1 0x17442368b3a98c7 0x31162d58c4498f7 0xe2642c0c70249)))) (q (q (q (w 0x11b4037445388a6 0x322604280ac990f 0x186e2d5861b1851 0x1c005800d0415) (w 0x323600682049917 0x2b12647c4571491 0x2346234c918a86 0x324e25e85f0988f)) (q (w 0x197a64ac15f0a49 0x10bc23d4c97877e 0x13e428681269933 0x22d617088b49937) (w 0x322a64ecb7b0ebd 0x2b963238ae506f2 0x327e1b583731915 0x283a650c4f90039))) (q (q (w 0x199a507c4d9023e 0x5241ce4a7394e6 0x1c36f4ca38a4a 0x174a652c00d0016) (w 0x1762653c6470cc2 0x32ae2c58ca981aa 0x16a43344cad85c2 0x184c658c427195f)) (q (w 0x32a665485890cce 0x32ce33285cb0c8d 0x32d62e185c11041 0x284a659ccb31951) (w 0x15fc5fb4cb78a92 0x32e44d286c29973 0x174199862f05f2 0x1dbc16d864f1916))))) (q (q (q (q (w 0x1c58f8ca507ca 0x182430a800d0016 0x32b41f48cb30bf6 0x226a4d2cca905b6) (w 0x2d42654c2f90ca2 0x32946548b5187d2 0x2c7c1e28b290756 0x3464588851202)) (q (w 0x32a64d283d307ae 0xf5c65483e71595 0x191a654c9a507a6 0x17042cf4cad8c12) (w 0xe6a659c65304d6 0x19444b44cbb8ca6 0x32fe2528426997b 0x32a4170858b194d))) (q (q (w 0x329e20489a5934a 0x329c4d286430ccd 0xde42d58b50994f 0x2ca2654c9a506fe) (w 0x2fdc3618cb707ca 0x1b146538ca90526 0x340038ca51202 0x16ac645800b110a)) (q (w 0xdfc1b783790b46 0x8944ea4ca7934a 0x2c7c1f28b290c66 0xd5c10486c31202) (w 0xdfc645836f1596 0xde400389a506f2 0xdfc00589a506fe 0xde400689a506f2)))) (q (q (q (w 0xa4c65c89a506fe 0xde41bf8c8b06de 0xdfc1bc8b51134a 0x190c614436f934a) (w 0xf5c16d89a50ba6 0x1f321b7cca706de 0x2092321c6510c9e 0x3bc38c49a58c66)) (q (w 0x18bc1a24b5181fe 0x9ac3db4ca785f2 0x1c4604ca98f52 0x1b2660c00b001a) (w 0x12e0c2817f0096 0x1eba4eac62f13a9 0x330e5a8871101e2 0x33160d981b70df1))) (q (q (w 0x1b0a663c00b001d 0x3326005800d000e 0x5b258fc00d163d 0x127c2ec4ccb80ea) (w 0x333e25e8522999b 0x2baa668c0ff068d 0x6d45c74cd3829a 0x127c2ea4cd586ce)) (q (w 0xd740da84028bab 0x2dc17b834899af 0xe64022826e99b3 0x185448d426f872e) (w 0x1d40cb4cdb9172 0x337e5d3842699bb 0x200a670c667100d 0x1a02671c62f0c6a)))))) (q (q (q (q (q (w 0x21043f04ce5803a 0x9541744a1f943e 0x1a4c347883499cf 0x33ae2d28a1299d3) (w 0x4c2676c4d30a2d 0x200206bc6a301ae 0x16ac098c7ff0b72 0xeb41b184008d47)) (q (w 0x1a545064cef8cde 0x33ce03a875499e3 0x24c2294c5290d65 0x14a2498c803129a) (w 0x8dc56e45298a5a 0xa84009822a8a5b 0x17c0bd4add853e 0x1a6c3578adc99eb))) (q (q (w 0x33de038847e95bb 0x257267cc4c313e1 0x1adc1374cfb8102 0x1a6c357822884df) (w 0x14c45df87368453 0x9be354826e8d5f 0x22b2354c5b913ed 0x9345fb46b79572)) (q (w 0x33f64df8ab897ef 0x197231cc6390805 0x168231cc6390cea 0x11f232ec39b172e) (w 0x33fe03e8b9788ba 0x1e92680c1530d2d 0x15fc3234d038562 0x30de1168c369a0b)))) (q (q (q (w 0x341e1d986890805 0x34263d78cd70e31 0x126c2ec856908fd 0x34363448aa89a17) (w 0x1ada687cb271611 0x1ade357852502ba 0x3392688c08d1159 0xe62689c6890c9a)) (q (w 0x24c40c6c9eb031a 0x338c1d986890c9a 0x9ba498c80305f2 0x2b3c0de87a504f6) (w 0x19343b987fb0ff2 0x126c2a2426f8766 0x6a40de87f91a2b 0x16e44008d071a2f))) (q (q (w 0xb443ba4d198fb2 0x26fc58a85d90b5a 0x2444306860b1612 0x34641ab88e51a0a) (w 0x16e42df88010ffa 0x11746884d198caa 0x109c2228ac51102 0xb2437b4d11964e)) (q (w 0x130c4688d109a37 0x1fe42a785f91666 0x1d541d986891792 0x1ff43198d129a3b) (w 0x23941ae87190a1a 0x34643ec87af1a3a 0x119459d4d198eaa 0x15fc32a86b7162a))))) (q (q (q (q (w 0x1fe268ec5310e6e 0x22b268fc6891792 0x1cda690ccfb08ba 0x1c64691c6f7156a) (w 0x341c0da81b9035e 0x347e3aa83b31a3e 0x341430589bf1a39 0x101268ec1bd1562)) (q (w 0x141c44080851a36 0x6f42f986470ad2 0x347440085a51336 0x1a24326801d0ff2) (w 0xd7438c83570766 0x23941ae87190a1a 0x1f643d78d191a3e 0x12ca4cdc7ff0eaa))) (q (q (w 0x179c35585ff0d96 0xe6413381510bc6 0x12ce1d9864d159e 0x1524498835b06b2) (w 0x1dcc3fd87fd0b7e 0xbe467187550fb2 0x25b22ffc7af1006 0x15c42198219054e)) (q (w 0xd5c47289111a0a 0x16e44008d171a0e 0x156c2a887d90caa 0x1a0417c818c8867) (w 0x1f641d986890c9a 0x1ebc4018ce30eaa 0xd240098196831b 0x99c0a8855301f6)))) (q (q (q (w 0xe6425981bd04da 0x1fec00e87f9159e 0xbe41d9864d0ee6 0xd7438c850d0027) (w 0x634472835b06b2 0x200c67185ff0866 0x1f643d787ff1336 0x1fe2136c7550f8a)) (q (w 0x6f40dc81af1a46 0x341a259c1b50e32 0xfdc13646ab86be 0x1cdc0f688a484db) (w 0x2c9a365c149029a 0x19341cc4931891e 0x2b3e64187369337 0x17fa136c3e904d9))) (q (q (w 0x1012219c7550866 0xecc34482b10966 0x17fe3aa87c50fb2 0x17144b689111351) (w 0x1f641d986890caa 0x1f6268bc7ff0b7e 0x86468b4d198966 0x345c5df830a9a2f)) (q (w 0x345e3e2826d1a32 0x4c268cc5b90ffd 0x2b3c3aa85ff1a2e 0x1d543ec83b30c9a) (w 0x17fe3e2826d05e2 0x1ffa68bca8114d5 0x10ce3e285ff0866 0x65a2ffc0fb0d2d)))))))) (q (q (q (q (q (q (q (w 0x1a6c34b80fb00e6 0x2f2416282c106b2 0x54c1d986890f4a 0x1fe437b8a6b02a2) (w 0x1fa40f381e3003a 0xbc43d787730ff6 0x1a5e0d487c504da 0x342268dc263055d)) (q (w 0x2b3a68ec3b30d12 0xbc43268d1d0d2e 0x1d543ec83b304da 0x340c3e246978f8a) (w 0x14e468987d89a3f 0x17642348bec9a27 0x1f12691c57f182a 0xcac1854d25927e))) (q (q (w 0x19c5df818102fa 0x21fc69286f717da 0x5245354d2584da 0x349e13682f10f8a) (w 0x349c6928d231001 0x344c43f86330ffa 0x1f1434b8d1f0f5e 0x193456787d90866)) (q (w 0x1f641d9826d05e2 0x1fe2689c7c50eaa 0x9b41788d131a2e 0x12cc34b87c50fb2) (w 0x1f1468e87550fb2 0x9ba34bc7550fb2 0xd6c1ac850d0026 0x338c0c68d0911ca)))) (q (q (q (w 0x1d5421986971006 0x9b417882930f5e 0x1f143ec83b30d12 0x21fc340401387ee) (w 0x4e1f48012831b 0x9b61ed83dd0ee9 0x9be3fc86951355 0xb24656858b1001)) (q (w 0x100c202835711ca 0x307c09844338fb2 0x1bdc48784328d2f 0x9541678801195a) (w 0xeac13682d104b2 0xb443c987748867 0x344e0098807059a 0xac4333860916a5))) (q (q (w 0x344c40087d90d26 0x10ce00988070866 0x344e3ec86931351 0x101268bc68f1399) (w 0x347e3fc8d1d8d2a 0x18244d44d238762 0x32b460e89009a4b 0x349e1ab88e5183b)) (q (w 0x232c4024d298806 0x1c643d785fb0c12 0x27645754d2b8ff2 0x1ff42df87fe95d7) (w 0x1c468d4d2d845a 0x19fc33b81950736 0x19c420187d89a37 0x161c2dd87fc9a5f))))) (q (q (q (q (w 0x23946938cad1002 0x349e1368d2f06ae 0x199a697c6710805 0x34bc4728d318c12) (w 0x1ff2693c7d91a4e 0x16342df85d914e2 0x4c42d484270ffe 0x1844697c7751a5a)) (q (w 0x1a5c33386690c1e 0x1fe234bcd270756 0x2a0a61cc3ab1872 0x79c2a28d2788d2) (w 0x201261cc6631872 0x1f6461c860914ee 0x161c2a74c398756 0x23944808cad1a67))) (q (q (w 0x30e61368c3906ae 0x1a0269ac4990a99 0x194c3ff4d378d1e 0x34de00e8d371a73) (w 0x34dc69dc1e71189 0x199c304880510fe 0x10cc34b8c390fb2 0x10ce00988070f8a)) (q (w 0x199a34bc693080d 0x1a5466b83ab1a56 0x30e63d787190ff2 0x34de1d58d090ea9) (w 0x200457385a91491 0x34dc3478693100a 0x220269bc7551872 0x145c22282ef055a)))) (q (q (q (w 0x183c4688bbf1a22 0x30e469b86670c12 0x10cc0098755100e 0x348c3ec44338fb2) (w 0x34a261cc7c50e6e 0x34463ec87f90d2a 0x1bdc5f68465109d 0x34444008d130592)) (q (w 0x1f641d886631872 0x1f1400988070e6e 0xec43fc86951a4a 0x4c40387370fb2) (w 0xec44d44c398f8a 0x10cc3ec87c50e6e 0x1f6428688050d1e 0x151261cc4331872))) (q (q (w 0x5345754d1181aa 0x1f643aa87370e32 0x1ebc3e284331872 0x30e62cc85e295d7) (w 0x344e1588d1f0fb1 0x201268fc4050fb1 0x347c3478d238a1a 0x344e15887d91a26)) (q (w 0x2442265c4cb0c0d 0x15743fe85711a32 0x6522aec547043a 0x154c0a9839d0082) (w 0x15741a480f501f6 0xbe43288ce30bc6 0xd6c33385fb1006 0x201c3d7840711ca)))))) (q (q (q (q (q (w 0xeb41d783ab0562 0x1f643fc8695003a 0x743fc86950d02 0x1ebc401865119c6) (w 0x338c34045538fb2 0x181e40186510abb 0x154e3aa8d3b0aa5 0x1fe268ccd3b0039)) (q (w 0x347e34a868f1a46 0x1ffa2a9c5531a25 0x148c25885e70b32 0x338c68d83970292) (w 0x34b440182f90ca2 0x16663d7866704da 0x19441cc8b790bc9 0x4c40385990bf6))) (q (q (w 0x1ebc40182f919c6 0x91c11445998f8a 0xbe437689eb002e 0x1ffc2df83ad075e) (w 0x1fec40288e5080e 0x1ebc4018ce30ee6 0x34ba114c7d90ce2 0x1a8c11486150c26)) (q (w 0x16641d586670cd2 0x4c40382930f8a 0x347c30387ae8453 0x179668c87c50fb2) (w 0x181a351c5a917d9 0x34642a982291a3e 0x1f6400987af0f8a 0x1d52114caeb0eaa)))) (q (q (q (w 0x200c17c86511906 0x154e3ec83b10f5e 0x8a439b83b11905 0xbe432887550fb2) (w 0x1f143d78aeb1006 0x19c44d587d88453 0x26a64d487d88c0f 0x1a8c0984b798ce2)) (q (w 0x201c2cc8b7915ce 0x19dc3038acf0026 0x8a417887550f8a 0x32b469985f08263) (w 0x9b4185838301a2 0x26a4304866707b6 0x8a409888070bca 0xa3452541318026))) (q (q (w 0x26a43048ae70cce 0x201c09887370aa6 0x347c3e280130452 0x78c62a41318fb2) (w 0xc8c0bf81830cd6 0x2406680c30432 0x31522a9c313061a 0x60c0f18599851e)) (q (w 0x2406680c302fe 0x19a42f58c53112a 0xec439b85530cce 0x1f1411481310756) (w 0x4c63ec8013100e 0xbc417c8aeb1005 0xd12114c7af0f8a 0x330c1ae8d090cde))))) (q (q (q (q (w 0x154e38c87af0eaa 0x17964018ce313d5 0x60c69581eb0b31 0x2406680c302fe) (w 0x19a42f58c53112a 0xeac40384330cce 0x1f642a983b10e6e 0x1f1400982290262)) (q (w 0x1c64661835d0bca 0x1f643d787c50262 0x1f643aa84b30eaa 0x4c62818bde8027) (w 0x612009c3f70025 0x1414251422989aa 0xf5c3ba44338a8a 0x4e1f480128aa7))) (q (q (w 0x18cc2ccc5c30d01 0x181e15e87a48bcb 0xa7c351c33f072d 0x25b42698a849353) (w 0x1ff440089111a0a 0x292e2a38a1293d7 0x1ffa542c01307f1 0x2bae3cc8acf8b82)) (q (w 0x745bccd0d100d 0x4c3ec887f15d6 0x33641cc4c538f8a 0x18cc6864c5585ee) (w 0x168c5094c838ffa 0x26a632689a899b3 0x2fb41c24d098766 0x25b42ec84690432)))) (q (q (q (w 0x20044888c151536 0x342415882bd13d6 0x156c5bc87ff04d6 0x746298aeb1906) (w 0x4c3cc87af0f8a 0x15125bcc7d9100e 0x1bdc0ef8c53895a 0x343610d8a129907)) (q (w 0xaf415d8c831001 0x1e6447286e31907 0x201c3ec8a8516f2 0x1c62689c7c50026) (w 0x1b8c68cc35d0a1a 0x2a145bc8d131906 0x4c3cc87af0fb2 0xd1a371c7c5100e))) (q (q (w 0x4c5754b799986 0x346e1728ccc9a27 0x1fe4343864d0319 0x6363e2801d100e) (w 0x347e152818b0691 0x1f120c6cd130319 0x348e40386871552 0x201c32686a30549)) (q (w 0x20044888ccc8d47 0xae446683969a4b 0x1fa41588d25056a 0x26a432687730ff6) (w 0x1dc03c80750dee 0x201c00987990d46 0x1ebc69186330f8a 0x1a8e0a88d00856b))))))) (q (q (q (q (q (q (w 0xcfc10f869b073a 0x1fa41528223067f 0x19343cc87730ff6 0x26a61da83b70f5e) (w 0xae466188cd0681 0x105469283570702 0x1fec3f4829f0562 0xcfa15cc7af0ee6)) (q (w 0x19343b987fb0fd2 0x1bdc0f482b900f2 0x26a403b807900ea 0xee41db83b50e6e) (w 0x348c31982b50756 0x201c00987990f5e 0x1ffa15ac6e30f8a 0x1f1415a82b984d6))) (q (q (w 0x1fe400e80130f32 0x6363aa8d13031a 0xe6a15ac14d1979 0x634365833f8c9a) (w 0x201c3e286e30eaa 0x1d40b687fe8683 0x127440086f7057e 0x1cdc0f685450936)) (q (w 0x1e643e283410772 0x1d5437188070026 0x3d42ff418d831a 0x1e6415c818c8683) (w 0x29220c6c7c50026 0x7b44ad43b59696 0x88c10f88cc876f 0x6322ffc26504d2)))) (q (q (q (w 0x2f220c6c6e307d6 0xbc444d46e38d2a 0x340648089a98ffe 0x191c2bc85630a8e) (w 0x18cc2e182250c12 0x742f245638f5e 0x34e43d787f90d2a 0x1f6400987990f8a)) (q (w 0x4415c82a48bcb 0xbcc10686a50206 0x1bb41a382b70566 0x2f2462a8b0d0802) (w 0x1f143b987fb1a26 0x1a5400987990f5e 0x16843ff41038ff2 0x26ec02386ad0436))) (q (q (w 0xe5c1cd82f3119a 0x344c20082b3052a 0x1dcc3fd87e90bba 0x88c3fc86950f8a) (w 0x4c3cc87af043e 0x1a9614a84008573 0xae440182f9072e 0x1e643d787c50206)) (q (w 0x34e43fc86950026 0x23942f2880510fe 0x31a2081c7c50fb2 0x30544004b0d8c1e) (w 0xa7c2d182b1057a 0x151c3ff826b0b3a 0x16a42134bc99a02 0x2f265e487fc98ab))))) (q (q (q (q (w 0xcd4634c89b0ffd 0x344c5e487af0572 0x1f140098799031a 0xcd630989be8573) (w 0x152c2f184cb0bcd 0x1a6c35086ad0dba 0xd0a265c35b06b2 0xe5c13284cb0d4a)) (q (w 0x200c67182f91136 0x1f143b987fb0572 0x195400987990f5e 0x18dc3fc8695031a) (w 0x1f142f281031a72 0x344c34041038fb2 0x1f6443f86950573 0x1a02265c01d0ff2))) (q (q (w 0x7415c454b959e 0x178e11286ec8573 0x132e3e28d390995 0x11e0238a030b3d) (w 0x746988ce30a95 0x17961d587f90d2a 0x194467086091005 0x40c1d584cb0bca)) (q (w 0x1e643d787c50fb2 0x40e0c686550026 0x62c265c3eb0ea9 0x1cdc0a684ca8317) (w 0x154e1e985528bcb 0x284a352ca71140d 0x1a74368821b1406 0x1ffc2f283d9008e)))) (q (q (q (w 0x1fa417b85ff0736 0x88c2ee87730ff6 0x1a3443f82b8808f 0x32fa15cc7f9100a) (w 0x4446642f78dc2 0x1f1469c82b88bcb 0xbc42a789008bff 0x156c2b183570686)) (q (w 0x158e3d78633044a 0x158c40182f918d1 0x161c57245638f5e 0x154e1eb85530da3) (w 0x151c2a98cd91711 0x1ffc30487fd1202 0x1e644d487c48aa7 0x40c2b185530026))) (q (q (w 0x1f140098799031a 0x743d7855d0bfe 0x1a4400987990b7a 0x6342ff836f1002) (w 0x1a722a9c7f90206 0x154a2aec07900ee 0xc2a2a9c7c51a72 0x1a44340456381a2)) (q (w 0x1a7630786668bff 0x154c36ec3ab1a61 0x17fa2a9c2b9031a 0x4c3cc8acf003a) (w 0x63415c836f1002 0x338a081c7f90206 0x34e43d781030aa6 0xfc2f241038f8a)))))) (q (q (q (q (q (w 0x1ffc1358cbb054a 0x1bb41a382b70566 0x1dcc3fd87e90802 0xae611285c30d1e) (w 0xd1c02182b70bc9 0x10e2cf829f054a 0x200437b81eb17bd 0x1ffa2a9c2bd0576)) (q (w 0xe3c33485a30086 0x170c3b987fb0fd2 0xae41d783ab044a 0x175a15cc2250dda) (w 0x1ab4256821b19b2 0xaec4dd88010dee 0x1ffc20082b1057a 0x1dcc3fd82f905e6))) (q (q (w 0x1f6447282b90d1e 0x634081880510fe 0x1f143d780130f32 0x1f14009879918d2) (w 0x1fec3f480428437 0x1ab468640438ee6 0x1ffc021821f0d36 0xe3c68986690b46)) (q (w 0xae43b987fb05f2 0x1e64402887f11ca 0xebc1d587af0026 0x1f643e2821b075a) (w 0x12b45a44043831a 0x168c4e18ca28573 0x330c3aa42f38cd2 0x170413582f2871f)))) (q (q (q (w 0x86c1d580430ffe 0x63400987990f8a 0xe6c0c583468087 0x200a0c5c26b054a) (w 0x11e11282f9008e 0x62a10dc1f50a31 0x11e3d787ff008e 0xfac3aa8ab31985)) (q (w 0xeac3b886668317 0x183c5ef42f3808e 0x1eba2cfc1f30cce 0x167c43f84cb16f2) (w 0xb842ec44cb8756 0x129c21387750b02 0x16ac2d4860f0c22 0x8943fe86690cce))) (q (q (w 0xbcc34588010996 0x21fc40280470756 0x11e3d782f91006 0xbce1b08ab30e31) (w 0x1ebc3e28d13008e 0x40c0c680130f32 0xd12023c043100a 0x1ebc17987af0316)) (q (w 0x10c43f88050206 0x349c5d64043808e 0x126c2ec40478a8a 0x151425686f68317) (w 0x20041ff81a90396 0x143438c84010d26 0x19ac30a80e285e7 0x2e1c23584690182))))) (q (q (q (q (w 0x1514524850d0a06 0xeac1d8873703ae 0x1e6464182f28183 0x1f645428d190182) (w 0x63400987af0f8a 0xc2a060c0430206 0x6420c6c5f10986 0x1bda0c8c0750366)) (q (w 0x1c6466181910436 0xfac3aa86cb0a1a 0x1e643e280430182 0x1f1469c81030026) (w 0xecc37187f88027 0x4a060c7c50087 0x181c400410387e6 0x30606088068323))) (q (q (w 0xbce3fc869519c9 0x1d521ffc64d1865 0x4c06084cb87ea 0x167e31c86808183) (w 0x127c21f885b0d6d 0x299c40086f70a52 0x1fa43d282bd0576 0x14c439b87730ff6)) (q (w 0x201400e864d0b3e 0x201c3fc86950766 0x127c69086b68a53 0xaf415d88010dee) (w 0x1e9435785310e6e 0x167c3cc83630a52 0x74326810315d6 0xecc4028755037a)))) (q (q (q (w 0x3043fc87c50d2a 0x30600983f5100e 0x2baa1ffc62307fd 0x741ff85298206) (w 0x200c40287c50ff2 0x340a060c8070182 0x201c3aa87f9037a 0xadc14f43ff8f8a)) (q (w 0x54c0a882fb0442 0x19341cb8cbb062e 0x1dd413c826b0766 0x27ac2ad854f15b6) (w 0x1ffc54d804306ae 0x1fec3f485c507fe 0x30440383330f8a 0x1d5429485dd0026))) (q (q (w 0x201c0c881030f32 0x1fe43aa81bd0f8a 0x2fea021c1030f32 0x8862eb85d90b5a) (w 0x8841ffc4a50e95 0x1fe434a8bee8a53 0x167e3e288070766 0x179617182dd0ee9)) (q (w 0x10e00983f50085 0x1f1440383b304dd 0x4c1f9879884df 0x9be13787d88bff) (w 0x167c4f585c31541 0x1fe434a801d04de 0x10c40180c10f8a 0x1a544c987d90bfe))))))))) (q (q (q (q (q (q (q (q (w 0x1f1440383b30ff2 0x132a021c7d90bfe 0x4c02180c1837a 0x200a021c7f90fb2) (w 0x188c179426f94de 0x2534340459f9006 0x17c44a88c2c8c73 0x188c40146ad8c12)) (q (w 0x1ade55088028d5f 0x1fe434a801d0ac1 0x1ffc2e087c50ca6 0x1f1432982f28ac3) (w 0x336433242f38b82 0x18445dc854719e2 0x155a365c0130f8a 0x1b8e50985a108be))) (q (q (w 0x91468e83af15b9 0xbcc67786cb0eea 0x1fe419987730ff6 0x1f1413585c1100a) (w 0x307a179c0130ab6 0x1a5417984050756 0x1a5400e826f0ff2 0x170432988050ff2)) (q (w 0x53c17d426f8f8a 0xf6c39b83970736 0x4c19987fb062a 0x17743e2826b0ca6) (w 0x15c42d18a4a829f 0xbce2c182310ba6 0xbee2c084ab0bb1 0x1dd4308814f0ccd)))) (q (q (q (w 0x53e00987c505e6 0x199c2d4860f084d 0x175a255c3ab0cd2 0x12ac0a785ab05ee) (w 0xacc37b859f05f6 0x9bc15882bb056e 0x1ffc2e08653100a 0x2b720a7c5610f8a)) (q (w 0x101a137c26b0b82 0xebc15e826f06ca 0x1a542ad8993075a 0x4c19988051002) (w 0x53c3fd87730f8a 0x1fe43ec87ff0ac2 0x18e20a7c5ff0086 0x170c20283ab1a62))) (q (q (w 0x155a137c7c50ca6 0x1684350845f0dae 0x152444d82f51426 0x1dcc3fd86ad1006) (w 0x194c2e185c50caa 0xadc15887c504d6 0x1b8a17ac26f0566 0x34c436b88030a92)) (q (w 0xbd41d583ad0d42 0x9ac13782b70566 0x170c3ff854f0ca6 0x1f143b987fb0ffa) (w 0x9be2e286550d2a 0x30542d582f30ee9 0x302c3e284050562 0xace3ff80130afe))))) (q (q (q (q (w 0x16ac58a83351441 0x34c42a88ad90eea 0xacc1d583b10e6e 0x1f14137857f1816) (w 0x4c3fc8695003a 0xace50c842684df 0x1ada179c2bd19e1 0x20042de87fd1a62)) (q (w 0x2b6430e877485eb 0xbcc17a8d310aa2 0x1a54009826f1002 0xbde3e2801d0ff2) (w 0xa7c10e8bd10565 0x34c42a886690b5e 0x9ac17982f505ee 0x20042de82bd0ffe))) (q (q (w 0x1f142ff814f04de 0x1f643fc8695003a 0x1fe400980c10086 0x21dc2cc40438fb2) (w 0x1f14344864d0ffa 0xecc19f40c18fb2 0x12e428b414f84d6 0x1cdc452852303ce)) (q (w 0x5241fa8755029a 0x264c4008bf1029e 0x1a2402180130ffe 0x3043ec87c50766) (w 0x152a060c8070bfe 0x193406088030c46 0x1f643e288070d12 0x1bda060c5ff100a)))) (q (q (q (w 0x126c4ca87371692 0xfd43aa818f029a 0x10c3ec8013029e 0x1ffc0c887c504d6) (w 0x17fc3ec87c5100e 0x154c66540c18182 0x148c0f584b90dee 0x5240a68737114a)) (q (w 0x10c0a7c26b1976 0x1f643e288070766 0x15245da418f8ffe 0x200425689eb0bae) (w 0xac415e86f706ae 0x200c3d28ad50806 0xecc344864d0086 0x3043ec87c5100e))) (q (q (w 0x132a060c7ff0b82 0x4c2ff80c1031e 0xaf469286f68183 0x6462c68426831f) (w 0x3442137c307182d 0xd9c39b871903ce 0x101420383ab0762 0x2a6439b42b38d1e)) (q (w 0x151454181eb0e32 0x200437b8a65095a 0xacc15882bd0576 0x201434781030f32) (w 0x30402187d90f8a 0x53e36e814e8207 0x184c2d189c317b5 0x9b2159c6670cd2)))))) (q (q (q (q (q (w 0x152439b87fd15b2 0xeac1cd865d029a 0x53c40185510566 0x2b3c3ff865304d6) (w 0xfd43aa83f30f32 0x30402187d90f8a 0x4a021c0130206 0x264456240c187ea)) (q (w 0x53e50a85d88207 0x2922136cc3f1491 0x7c421942b39262 0x12cc060875485e7) (w 0x612021c7d90086 0x252c41040c180ca 0xd7c20142f590f2 0xcd61af872e85ef))) (q (q (w 0xcfe313862d1071 0x273217ec6bd05f9 0x1d450243658576 0x117e1ab89b48867) (w 0x2e0a255c5831999 0x12c444544cb8b82 0x105c20d84e48a97 0x80405d82fc8aa7)) (q (w 0x80650287b68177 0xbf61ad82c5080d 0x155e32586491059 0xbc42b0c6351609) (w 0xa341428c148b33 0x17fe0388a048b3f 0x1ee231cc0750dcd 0x203232ec7b50afe)))) (q (q (q (w 0x161c2ba46ad8c96 0x1af632587be8d6f 0x1ed2365c685101d 0x144a36bc6350c62) (w 0xb8c2ec46dd889e 0x1d7a371c49f0b16 0x1c42376c74d08de 0x1c523a5c9b710a6)) (q (w 0x1c2a429c9b71456 0x21e626c8cc301e6 0x10ce3d584330de9 0x272a466c5ab0bad) (w 0xb8c442494b8b86 0x17043ef499185ba 0x21b61af886c932b 0x26a6382835f0de1))) (q (q (w 0x1b1e297852b0d8d 0xbde3a682f70ec5 0x26de3fc86950fb1 0x18ea4e5c14d0e55) (w 0x1d0a2aac5590aaa 0x1caa2acc72f0c52 0x92414f463b837a 0x280e0de8c1093d7)) (q (w 0x2a250cc0650301 0x346634a218066 0xc8c4424a2b800e 0x1f3c3d288369497) (w 0x29be033817c94cf 0x51a542c3dd1431 0xf6c0bf4a9981ba 0x26e44174aeb81ba))))) (q (q (q (q (w 0x2c162c185d89373 0x12aa436c68f10d9 0x1a4c4c944ab85c6 0x2ed6019814696f3) (w 0x1d825dcc5e30eb5 0x7443734bc98c9e 0x1abc4024bd18392 0x41c35f433f867e)) (q (w 0x153c11c820a8d5f 0x20dc325882a97df 0xf1e1e3877497f7 0x201a19ac3350e85) (w 0x18cc3d748e791ce 0x1b3a36bc6d70ffa 0x30460058007001a 0x305e1c185870c8d))) (q (q (w 0x25343fe862d1049 0x1d8c312875a929b 0x1c00686cc98d3 0x23ec3404c838016) (w 0x32fe30686469947 0x2c52663c1b10e65 0x19443e04cd98b52 0x18bc31587b499c3)) (q (w 0x33944d287ba99cb 0x33be0d88730934b 0x2ca4678c6531949 0x1f44329882c9a03) (w 0x193c3ff4d038c86 0xf5c30d4d0d9006 0x346632788309a27 0x20c4415836f105d)))) (q (q (q (w 0x275e4eb839a9a3b 0x322a690c2db1915 0x318a691c3d707a6 0xddc1be851b0c52) (w 0xf5c1e98d009a4f 0x1f4c329882e9a53 0x1d74329874e9a57 0x6c40dd86e69a5b)) (q (w 0x1d0c63f87629a5f 0x1f3263fc7d3107a 0x192c3ea4d378c9a 0x1a1c41b4d3d8ca6) (w 0x2eac3b24d3f8d22 0x1ea432987b69757 0x1f3c135882a9a83 0x1efc314883c9a87))) (q (q (w 0x1d7432587649a8b 0x34bc5c886e89a8f 0x34be0b6874e9723 0x1d826a4c62b1041) (w 0x193441d4d4b8ca2 0x19243e84d4d8ca2 0x1f4a6a6cd4d0faa 0x1ce26a7c7a90c52)) (q (w 0x332c3824d51835a 0x6f40db87149aa7 0x6f40e7870a9aab 0x1c44319871c9aaf) (w 0x6dc0d887089ab3 0x1c2c0e187289ab7 0x2f243ae4d5b9ab6 0x357603a86f29793))))))) (q (q (q (q (q (q (w 0x357e16c82e51905 0x1c2a6b0c6270ee9 0x1b920e6c1bb039a 0x7360e686e9036e) (w 0x358e40086271069 0x1052115c2470455 0x2c7a123c1e905b2 0x34f469b4d6587a2)) (q (w 0x359e44289009a6f 0x34c453983d31a46 0x163c2894d238c12 0x1f3a2c7ccad15a2) (w 0x35ae4158d698ca6 0x2c72689c2191a25 0x346441d4d6d8292 0x120c67d45578aae))) (q (q (w 0x34f469b88309a33 0x1f2c32988209a7b 0x2bd65688af49adf 0x242a123c3d5048d) (w 0x35c654584350bde 0x35ce3e586250fa5 0x82a01cc4510071 0x2092228c11b0246)) (q (w 0x20ba6bac6230c4a 0x18ac41c4c7f98fe 0x1c0c31187049aef 0x35ee21a890a9af3) (w 0x35f63ea826b1061 0x209a6bfc4650a49 0x208a6bacd751aee 0x7a420a4d778c56)))) (q (q (q (w 0x34e43e24d818786 0x2c0038c8c9a73 0x360e21a8880991b 0x25b26c2c1e902fd) (w 0x361e10a82e10b06 0x15c26c4c029047d 0x1d526c5c23104b2 0x18c44004d8d8c5a)) (q (w 0x58c6674d8f9046 0x114e12f84529b23 0x34da643c28f190d 0x23c62e4d378caa) (w 0x287e1498a1e98bb 0x21e2507c10f141d 0xe0469348798666 0x357e16f8d5e9a4f))) (q (q (w 0x34a229ac535161d 0xdbc6894b0f878a 0x334631a8cd09a27 0x186a694c6270c79) (w 0x18a40d2461b8432 0x226e329889a834b 0x1de2684c67b1a11 0x6e466e4d938372)) (q (w 0x3656346863c99bb 0x260a1dbc3b70039 0x155418e4d978b82 0x15563248ac0863b) (w 0xd92560c60f1625 0xb7429443658d1e 0x199c59880e08a53 0x1bdc313870481c3))))) (q (q (q (q (w 0x35866b08c629b33 0x1c4a6cdc5a51019 0x1b9a6cec71f0ca6 0x2a243854d9f8366) (w 0x1d7c0d5873e9513 0x151442f8bda9b43 0x36961e88cc09b47 0x367a6d3c3d10829)) (q (w 0x2f7a6cfca890356 0x285c00c4da98a0a 0x20b42df88248033 0x20c42df8828942f) (w 0x1be46a887569b57 0x16fc3e54b919722 0x1d437f4d518f9a 0x36866d087209b5b))) (q (q (w 0x1bf26d7c1ab0e71 0x147a6d8c823057e 0xafc4254db3897a 0x36de665880c9b6b) (w 0x1ba2444c8890eb9 0x367c5448729037e 0x352e6a5874e9513 0x367e3e386511021)) (q (w 0x20326dcc6510f9d 0x10526ddc7c70ca6 0x36dc3e34dbd85be 0x36fe1b38b8e9b6f) (w 0x370645f86cd0e1a 0x370e6aa8d570ea1 0x5de05881770159 0x371602780570d31)))) (q (q (q (w 0x1b0a6e3c54f0bf1 0x33d26e4c6cd0b76 0x231c2134cf583c6 0x1aba6e6c42b1b97) (w 0x194c3ef46af821a 0x3640f181469b9f 0x8441098cf09ba3 0x1d42678c76f041e)) (q (w 0x12dc2fa4cc7998e 0x37560f1817a9ba7 0x171e2a085c7080d 0x375e3ef864f0fc5) (w 0x1ca22e3c5c70d01 0x331c6ecc1c9037a 0x1f740de875a998f 0x26364c681469bb7))) (q (q (w 0x377645f81bd0d7d 0x1f7a6efc9b90735 0x1426f0c7dd0b7e 0x2c94213405180b2) (w 0x378e212849100b3 0x1c8a633c32318cd 0x340a6f2c71f0c9e 0x83c6804de787da)) (q (w 0x26fc23c4de98422 0x1d6c2df875c9bd7 0x37be0fd804a9bdb 0x37c606680cf0bf1) (w 0x37ce0e881cf0dc9 0x14826fac1c90d9d 0x71c37a4df788ae 0x11fa0e3cbd10e66)))))) (q (q (q (q (q (w 0x127c67f4bd1893e 0x175615885d499ff 0x37e669887a511a5 0xaec6fc826d0039) (w 0x1ba40d483b70076 0x37e600e895b03d6 0x249c6fc816f12b5 0x199a6fcc74f1762)) (q (w 0x10a6fdca7307be 0x2ec46fc83b70a6e 0x13e41f683f307ea 0x14dc3ff43b7803a) (w 0xacc00e4df98eba 0x37fe4638c3c9bfb 0x317c6fc8ceb0eca 0x15fc2a385370ebe))) (q (q (w 0x15d42bb80430b0a 0x37f411c843907ce 0xfd41f98927076e 0xede00e84f907da) (w 0x1c2a426c3671099 0x740d481e710aa 0x2b4446848558a6e 0x1c2a6fec01d0a8a)) (q (w 0x2bec3334a8f951e 0x27065d889c09c03 0x109a701c1ed0a89 0x2ec2702c8d10a9a) (w 0x37f65298dfd10aa 0x15145d68a6101a9 0x33ac3b289c110aa 0x38146fe8761127a)))) (q (q (q (w 0x742a789310eb6 0x1d7c15e8df91272 0x2b043b248558a6e 0x154424788d119d6) (w 0x10e42bb895d0a8e 0x743af88550472 0xfcc493803b076e 0xf9c021853718be)) (q (w 0x228a42ac3f51bf2 0x271c22a895d11ae 0x19fc42a8abf0936 0x9ac1db801d0cf2) (w 0xfd41f989271bf2 0xf9c021853718be 0x1ba415d8888876f 0x19fc1db80710102))) (q (q (w 0xfd41f989270076 0xede1f380430a6e 0x21563b0898915f1 0x6a420283ab1c01) (w 0xeda444c03b0ce6 0x12f451943b787da 0x2ae2498c1231147 0x2344213898988ae)) (q (w 0xedc09184f713de 0x28b400e43b7803a 0x60a530c4571383 0x45c34c4dfd82be) (w 0x1d7c35f82bd08ba 0x10c493853718be 0xf9c1f683f30076 0x153c13783b71bf2))))) (q (q (q (q (w 0x24ac104411787ea 0x12f42fc826f076e 0x374a08bc1170a9e 0x14c23f4dd38c1e) (w 0xc1c26085f89c03 0x1d6c64e87609c0f 0x2dee5bd8802993b 0x382645685370d7d)) (q (w 0x382e3fe85370eb5 0x383640085370ebd 0x215649c853710a9 0x234c4448047151d) (w 0x19cc49c857b19d6 0xec15e801d0cfa 0x24f45248537124e 0xfcc021853718be))) (q (q (w 0x45c61f83e707da 0x37e47068e0b003a 0x2a3e4fc8b129113 0x383e0048c3f1256) (w 0x2dc2708c1690a49 0x1c340da83f31b82 0xec1db86d9022a 0x23140f383de96e3)) (q (w 0x27941f6838b0cce 0x45c1f38b7106aa 0x84c10286bf1112 0x7410782110412) (w 0x7444484f9076e 0x1e1422b8a1a8717 0xe2c50dc11b097e 0xea1c5c01d1112)))) (q (q (q (w 0x196c1f383ed10c2 0x169433c86730bfa 0xedc36f86cd117a 0x218427c86d890c3) (w 0x45c1db801d0d8a 0x7450d838b1112 0x234451c41179112 0x24ac29284b5003a)) (q (w 0x45e08b845d1112 0xe2e33c867f0b35 0x86414689e50ccd 0x2eb42d9859b975a) (w 0x5845e04861987e 0x10942328bda9113 0x45e1fa81169437 0xedc704845d1589))) (q (q (w 0x2dc608b801d0936 0x14dc62f893d1425 0xf9c1f689270086 0x2eb42d18df907e6) (w 0x382c524854f04de 0x45c00e849b164e 0x2f846484b7196e2 0x7424d8b271492)) (q (w 0x2dc608b8b711783 0x45c5b88d150039 0x13c427b805896e3 0x745f0c49b09f2) (w 0x90c273851e9b83 0x13e427b885b003a 0x45c6e0801d0936 0x113c579411796e2)))))))) (q (q (q (q (q (q (q (w 0x45a5b8cac510b6 0x58c58b411787ea 0x370622d8e10962f 0x14dc3a78b8d0e15) (w 0x28ea5c6c03b0086 0x2f641374a3b88ba 0x19e433f8df904d6 0x234a5ecc78508aa)) (q (w 0x2a0c5ec8b8d10c2 0x28ec704878508ae 0x10c493853718be 0xedc49c83e707e6) (w 0x742a281a907da 0x28ec3c28e089c27 0x747098a4908ae 0x235c5d64e13876e))) (q (q (w 0x2a0c1358b8d11a6 0x115422b8bd91bf2 0x382429b878518be 0xfcc51d8043124e) (w 0x19e433f893907ce 0x15140d483ed076e 0x28ec04848d7803a 0x176423e809d07e6)) (q (w 0x2c542bf8a4908ca 0x45c1db854511ae 0x235e1fa801d1c26 0x230c5c6c4571459) (w 0x235e46b8117003a 0x725d6c4bf13e1 0x28b25ecc8d70936 0x1d3a5f4c4f917d2)))) (q (q (q (w 0x10c3d28c5f8a6e 0x317c3e24e138076 0x7451f88d68f8b 0x72c541870a98bf) (w 0x14dc3748e13003a 0xf9c420803b0086 0x383446983f307da 0x123c24e8bd918be)) (q (w 0x1e12709c01d11ae 0x383c42e8e0908e2 0x2f641db8551187a 0x235c2478495022e) (w 0x45e7098c5f003a 0x169413785470715 0x2b047048a1108aa 0x24ac291851f1bf2))) (q (q (w 0x317c70688d10972 0x745ec848f022e 0x45e1fa88d7076e 0x329a1c5c1f30075) (w 0xe2c38543b781de 0x744e4836106be 0xe2e08b85370e9a 0x21765308ad70a3d)) (q (w 0x45c3a685370f5d 0x15445708bc091af 0x15445704a119c12 0x382c42a8b7a95c3) (w 0x28447068ae110ab 0x30fc52489391c12 0x742a2885d11a6 0xe2c3b04a119256))))) (q (q (q (q (w 0x45c00987c50a6e 0xe2c4f88a108717 0x292449c88d30a8a 0xe2e42e801d187e) (w 0x28462228be51215 0x3274706853716f5 0x145c5088e0b16e2 0x24e4541838b099a)) (q (w 0x234c00e8c3f1492 0x2ec21c5c85d0aa2 0x1c07083db0792 0x842b985810b06) (w 0x25da070c95d0872 0x199c3b0893d0bf6 0x4c3e2816f0a6e 0x24f646b81171762))) (q (q (w 0x199c04084d31c09 0xf9455683a103ee 0x2a0c0708e0b127a 0x21842a2859b0aa2) (w 0x7461f8a490716 0x1c2a070c52310ba 0x14dc43c876113da 0x38244f880130f8a)) (q (w 0x235c08b867d01c2 0x292451d89391506 0x38642e801d187e 0x11fc04e82ab1251) (w 0x145c002844512a2 0x151407084cd098a 0x2a0c524838b10c2 0x38600e885d187e)))) (q (q (q (w 0x74070848f1381 0x11c448588548717 0x126c70684cd0a3e 0x234c00e80e111a2) (w 0x166e1c585511272 0x1ba23e2c45d1c21 0x166a42ac6f70a6e 0x166e00e80e10dde)) (q (w 0x3841c5849b10c1 0x166c61e801d0b36 0x38424d8495091e 0x104401d40e1803a) (w 0xe2e0d485d716ca 0x38425e8a610a3d 0x1c2c29b87188b37 0xd841af803b03e6))) (q (q (w 0x2bca29bc8d7003a 0x19f4339851f142a 0x109c4c48e0890c3 0x2fc443084b90986) (w 0x28ec00e85450a6e 0x33e41fc486181c2 0x845468e0903ea 0x11141778881055a)) (q (w 0x28ec08b801d0a2e 0x28a456842ad81c2 0x115422b8a83055a 0x7433c867f0a3e) (w 0x2624541467f81c2 0x12e426182ad1c12 0x218470685a50cfe 0x24e46fc80e11476)))))) (q (q (q (q (q (w 0x742a2859b11a6 0x2dc44498e0c90c3 0x151429b88611c16 0x166c4698939003a) (w 0x1e1455c8e0890c3 0xc8402548939476 0xe9c0b5830b0432 0x38408b85f5019a)) (q (w 0x135426988a51256 0x123c46885430972 0x38400e8861093a 0x12f45c6851e90c3) (w 0x12e42d1867e91a7 0x14dc07082ad0716 0xab649c801d0a8a 0xec42a8965124d))) (q (q (w 0x2204208809d0556 0x2b44213844512a2 0x115c54182ad0a9e 0x6a46fc80e11126) (w 0x24e400e85450a6e 0x21e41c742ad8b36 0xe3e3b88b128717 0x19cc156889308ae)) (q (w 0x21842a285370cfa 0xab62cd8939003a 0x126c2478ac111a1 0x7443082ad0a6f) (w 0x323c44940e181c2 0x1bbc00e80e11942 0x1f52070c01d01c2 0x1ea2156c74513b2)))) (q (q (q (w 0x1efc2cdc6f1127e 0x19fe1f580e08cfb 0x1dc60e081cb0dcd 0x4a42ac67f0075) (w 0xfc4070486187e2 0x145c2668b409127 0x74070854503b6 0x66c23e485d90ba)) (q (w 0x82a46bc0e10a4a 0x2fe2493c54f157a 0x199a49cc205041e 0x67c440493d9362) (w 0x38442e8423088a 0x21742a2801c90bb 0x1cbc4b187a890bb 0x323c46b493f8f6e))) (q (q (w 0x2a6a42ec85d003a 0x32e42bf8571049a 0x7442e854491af 0xec42989f290bb) (w 0x7451f885c92cb 0x4b43a5885092ef 0x21724d8c1cb022e 0x1c224e0c01d0a6e)) (q (w 0x2144202835d077e 0x1c8a339c2c90ce6 0x1c92428c70313e6 0x1d2c47a870513e6) (w 0x1c82428c851022e 0x20dc3dc873f12be 0x26b437948f5822e 0xeac4b0495f8dca))))) (q (q (q (q (w 0x9ac1fb8788935b 0x217400e849501c2 0x1f3c39f83b90736 0x148c0a4816502b2) (w 0x243441586790972 0x3842478495084e 0x19e642e801d0936 0x1ee4070835f169d)) (q (w 0x45c42e801d0936 0x27241f887ce93b3 0x243433c883313b2 0x20d44bb880101c2) (w 0x217424d81170f72 0x5943e74679803a 0x133c26d852305f2 0x2c4c4ec88330bf6))) (q (q (w 0x1ee421386791382 0x38408b8801106a 0x125424d848f12ee 0x329a26dc85d003a) (w 0x714339467981e6 0x1bca486c6e50e12 0x24344f98771113e 0x127425c852302b2)) (q (w 0x109c070885d003a 0x217400e8495091e 0x1c423b8c4db06be 0x1d2c3b886f113e6) (w 0x127408b867f0076 0x1dc626d885d003a 0x7444fcc7510b9 0x25923b8c771121b)))) (q (q (q (w 0x1c1448687250cfe 0x127408b87710f7a 0x1dc626d885d003a 0x19fc01d874b10a1) (w 0x217400e849d022e 0x123c541877109b6 0x136a01dc01d10ba 0x7424e87071362)) (q (w 0x1c9c42a803b10ba 0x21742478a830076 0xee07083f1003a 0xec58984d311a1) (w 0x217400e848f0936 0x75c0d488f48077 0x257a26dc01d01c2 0x3840eb81a90ce6))) (q (q (w 0x6a408b859b003a 0x1efc15687268b37 0x3840eb84db0b36 0x7424e849b022e) (w 0x256c01d411790ba 0x224c0708b4f022e 0x45e2348ae681c3 0x123c24d84951879)) (q (w 0x38400e803b10ba 0x38a00ec01d113e 0x18a43db403b818a 0xab600e868081c3) (w 0x20da24ac8530f55 0x1f4a26dc68b0d06 0x1a1441a459b9a2e 0x6bc37346738d06))))))) (q (q (q (q (q (w 0x74651467f8372 0x1ec45aa88128d03 0x1c6c66287568dcf 0x6f43ef41cd839a) (w 0x74437f4771901a 0x214e3b8875c90a3 0x1ccc38a81ab0ea1 0x21760da870890ab)) (q (w 0x1c7a449c01d13ed 0x14f244fc7df039e 0x384417453d803a 0x2146428880c81c3) (w 0x37cc38d81cb0df1 0x1f9431287dc91eb 0x243603d86de8c4b 0x256e41086330f6d))) (q (q (w 0x257e34286890fc1 0x217226dc4db1079 0x366c407485d835e 0x25de1f388fc92cb) (w 0x243e4878ce90fc1 0x1d5a44fc89f1019 0x331c3ed8739035e 0x64e00e81929363)) (q (w 0x1f824e0c01d1865 0x1ec24e4c6910d2a 0x1a2c41549d98c66 0x1a3463149ed905e) (w 0x1a2c3af49f39982 0x1a3440649f78ec6 0xe34209826b1372 0x3bc0c94a11803a)))) (q (q (q (w 0x21be43787e0942b 0x1f9a514c6d10a9d 0x2416482883d0d1e 0x217438581c10e51) (w 0x6bc3f3485590aa 0x13ec42a485d8e8a 0x136e33984da947f 0x1b9a339c1ab1429)) (q (w 0x740ca46e7803a 0x27664ec880a832b 0x15da116c22d0d6d 0x205235bc43b046e) (w 0x93c2ba496592ca 0x10ec1198574942b 0x29860a481948467 0x257e4af8b110fcd))) (q (q (w 0x2af641182250f71 0x1b2e69f86cb1029 0x1ba244cc01d1131 0x26c2570c729038a) (w 0x6f43b14b1187e2 0x6f43a64b419026 0x322c6b34b4f8f62 0x2b8633f8ae096ab)) (q (w 0x2dc6314862f1071 0x2dc43dd86230f79 0x1c410e82ae96f7 0x101c0cb83470562) (w 0x740cb4bc1803a 0x137600e84dc832f 0x6622a0c01d0a81 0x744394199803a))))) (q (w 0x138e00e84e290e7 0x1382272c01d09c9 0x7426f44e1803a 0x2c8600e8b2089bf) (w 0x2bf250ec01d1439 0x745434afd803a 0x2c8e00e8b22950f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,117660227911766),(12,62870636630567371377090700),(14,95),(17,127008760782983),(28,92369178402950),(29,954879131560116373),(30,14352192925980401221638),(33,117660630597718),(35,9335169527060628766873),(37,61662153550824910076674192),(40,13960044683),(42,1121528813870399654),(44,76473708761179823500034248),(46,12953460790),(52,62871706577759590912499848),(73,7121262966551994310710),(93,282270278373146871828672757766),(96,6936754982421794029713),(106,16980254908),(107,7869782917070328148496773707644946),(112,136351656632426),(117,846764701547470988),(118,716156463526002742),(129,569517103277019343412544757858),(139,1139547611231559885),(142,8523413693779313803398),(144,644075223075119142),(152,136905372737696),(167,72845455270019982232043576),(182,481917598943272974),(187,62871116281940435107168392),(197,132506722246832),(198,73753441132027985081565363),(199,5050849882842579664500548201472016),(200,1085495617529675945),(201,17594266632214),(202,17594266632206),(203,17594266599438),(204,17044175241230),(210,544983387358937113),(227,864776900026572833),(230,1008893188151312417),(238,133604354621594),(256,6715092272221681606670),(258,91819019944070),(259,102266259726474),(260,98416089710726),(261,124804368777350),(262,14905419600110310195234),(263,92918531571846),(264,95117554827398),(265,99515601338502),(269,15101075601),(272,9187564032779745624237),(275,75264561540079722029277330),(276,959370085461631116),(277,10847144912193310744582),(278,1121523314097250473),(281,1044962121572753543),(282,1044962122311065775),(285,819750800968704134),(286,1035927981531660455),(287,1035923583082487942),(288,69823804902845401987997718),(289,132506252296390),(291,869295894763380881),(310,136905439846614),(311,133605830877331),(312,102266259734699),(313,95669055742090),(314,102266125508746),(315,837771247731761298),(318,16616688737389691836617105506075492358),(323,123159665287320),(340,100067437764751),(342,70376932425838),(345,136904634540246),(346,4243021385370123362333),(348,132506251927697),(353,123616834470152191827386402),(355,139104597057693),(357,2271877479334687806636249575604240),(373,15906513073),(374,1080969475564880016),(375,15503794342),(377,15100747921),(378,16108011631),(379,614073271440088705760091176990),(381,1085494517279621265),(382,4722659247084745785361),(388,1094477525801844870),(389,837769598330101906),(390,1089973376620331187),(391,1089971177462849682),(392,1089973376486105234),(393,1089973376620322962),(398,21270163250966663798660209861500403778),(410,9150404801458388541468),(415,136355683942519),(416,117570471175457090184601610),(434,4464404830053214715921),(439,139104932995265),(452,1116994424628682904),(453,7896026205551489114135),(455,76473413446585376733839416),(457,4538173794148566745102),(474,136904298438801),(475,4243016880121228550169),(483,64684505060910222651138134),(511,132505379938449),(519,111611974123661),(521,11677712430),(527,14499591248083033849922),(537,475423986523432632772171399199),(542,126458200121478),(545,1085494518957547689),(547,138554639982734),(548,109412682498185),(552,1022435325195247754),(553,128103306305670),(559,833263246433067040),(567,4169256924873861890073),(570,127008022642830),(571,12214722614),(586,9150449851754151936057),(593,123709286916241),(595,132506252378321),(596,9335174030106943537182),(597,132506654679185),(599,72544072581561033482879120),(601,963817603619627039),(611,106108710928407),(613,4722884455656973852719),(619,1103480874954039442),(621,138555110064257),(622,64877025181766),(623,47834259308566),(624,64877025181718),(625,64877025083414),(626,531472590289027094),(639,14430077081),(650,136354475983000),(652,15100805265),(653,869296444452053046),(660,1121528812594897041),(662,127008761045127),(665,436896998114123801),(666,436881601528569878),(667,139104530211025),(669,6936809025617322516620),(670,70375254491168),(671,4612122919273658318877),(672,70375254392864),(677,116004315652127),(678,114362699333767),(679,1884387),(680,1982691),(681,531476438915244054),(682,4612217506412920422494),(683,16913416315),(684,1116992773615968284),(686,122406174417886809864421391),(687,139104932954293),(688,391843957598208031),(689,950361788171845811),(690,36574359983911165934223398),(691,35667370426252419142180911),(694,128106460790951),(702,13282155690358707970088),(711,5132066197314019215469570044534936),(716,806192165813674015),(717,74960263297668294092652576),(719,1121528813870096557),(723,436879402505281550),(731,1008911880251637793),(739,2596450522304480526745387827396640),(746,1085497268138811441),(752,9335169526511208620205),(753,4464575972337149952047),(754,8892294512816187121750),(763,1139544311555858619),(767,644062579161038879),(770,1139544311555875029),(771,4612194960923368480800),(781,9335169527061702738093),(782,139104932561077),(783,136355549880497),(786,1117019164310954048),(796,5756032695184325312527),(797,3579060199205053390874),(801,12483256435),(811,80274080784414),(812,4722929499351238410332),(814,9187527987483609186358),(815,563012083009683516),(825,247715023881977881),(828,4243142982560129671193),(830,623978001565707162109170073632),(831,702640711069343775),(832,74960485185556822413393984),(843,508942495779258400),(844,1035945575596540038),(845,14315123789751604543522),(846,139104530112700),(847,15089733908562725388294),(848,15089887040847405711394),(849,117570471193471488694116358),(850,1085497268072161446),(851,116009685147786),(852,4612217505313006010427),(853,4612230989720387510304),(854,123153691926624),(855,6752197464743073595422),(856,1261707),(857,14942313105852063088706),(859,1040455773166362759),(860,130306356682952),(861,136355885244595),(862,1135007169910759478),(863,711649014735487006),(864,2028448957264014187361744988487686),(865,1035908187906162790),(866,1089951383434608754),(867,123314123386407213708361757),(869,138554573062273),(870,1080944184179867760),(871,702641815480746012),(872,75264635322574957832405161),(873,224308023312483),(875,126458199982199),(876,1116972981198831736),(877,63475173277808086433841299),(878,1049461872842670232),(879,80273610948714),(880,139104530301141),(881,136905372278929),(883,74961665777177539824697440),(886,594266230811238884687697133593),(887,16711950545),(902,684627416971264024),(917,391843406298734618),(918,1139547611097333965),(932,544965794837291033),(933,1116992773347090489),(947,14430134414),(949,819735405792378934),(951,837749804301860922),(952,1008911876761067551),(954,963869287847886934),(956,4722659249833927507985),(958,47833453879327),(960,436896997308817433),(962,1654931),(964,1094498417932353582),(966,1044962120431968425),(967,1135006073687965820),(969,139104529907893),(973,127558852731046),(974,136352797999223),(975,6715331001493094449206),(976,770176012641493006),(978,562985691509030944),(979,563003286044024861),(994,1532043),(1055,8264925050529462878257),(1056,864786795631353905),(1057,14228791500),(1058,13557637262),(1059,14094164119),(1060,131956831797359),(1061,4058499894839557218321),(1062,38690090632493787752112145),(1063,112713499271313),(1064,1008885488482263073),(1065,1008911880251326497),(1066,864778000343957537),(1067,53331683188767),(1068,8855473062466563088465),(1069,76171477306276165937881288),(1070,9298023790048297885727),(1071,14228791499),(1072,117659959287894),(1073,14228791441),(1074,116561857282187),(1075,139104597442769),(1076,4058747597217511890986),(1077,136902486466702),(1078,4464621008333423632416),(1079,8855301932278463569979),(1080,13959807047),(1081,62128916733969),(1082,73449991975810790912344120),(1083,136354878636151),(1084,711652309847171095),(1085,14161592462),(1086,136351656632407),(1087,136353804632183),(1088,14228701326),(1089,136354878374007),(1090,98968060395688),(1091,460561451242801847882538532878),(1092,14295490707),(1093,47834259185695),(1094,123708346867854),(1095,127008022683795),(1096,118207567478919),(1097,563014832191553595),(1098,8966135548799832473746),(1099,14429708435),(1100,247715573772001294),(1101,481918149437308975),(1102,1080959577744744497),(1103,1008911879848673313),(1104,9334921783996583198860),(1105,133605092409479),(1106,15100805274),(1107,1139547611231568050),(1108,851266649557827642),(1109,12952387614),(1110,963850593868234838),(1111,55314591967526261657600136),(1112,1008911880251514910),(1113,1008911879848861720),(1114,1085497267669442729),(1115,1008911882130563130),(1116,138553499058305),(1117,86322065752122),(1118,1134987379708313724),(1119,864771402066083904),(1120,1008886590141939808),(1121,127008023118026),(1122,15100805273),(1123,1679514),(1124,16711950496),(1125,544999333096251417),(1126,1139543210835968173),(1127,139102516641946),(1128,15101231313),(1129,16309297367),(1130,136353804820632),(1131,76171514199764864320585902),(1132,9003105598136620908603),(1133,123709286924448),(1134,1135043459901522039),(1135,139104529850525),(1136,963875885588340800),(1137,963870386419589150),(1138,9150548936445525671993),(1139,1135024766056366199),(1140,9150593972441799458873),(1141,1117010367815278650),(1142,1117010365936230430),(1143,1116992773750186014),(1144,133605831139506),(1145,114362968227982),(1146,1008889889078911009),(1147,15101141152),(1148,1117025761380720704),(1149,1116998272918937664),(1150,1117015865104982112),(1151,1089988770453708864),(1152,1139547611231699122),(1153,1134993976173994014),(1154,138555109671041),(1155,1116998271308406814),(1156,127008023117966),(1157,1117024664487215302),(1158,5866722220709424185450),(1159,136355549544577),(1160,9187528005075795230806),(1161,138555109933185),(1162,1117015863494451230),(1163,136355549806721),(1164,1139543210836205744),(1165,136354475802753),(1166,1085494516071604359),(1167,1085494517078286505),(1168,1117015865105063990),(1169,1135039057694302232),(1170,576514084456497184),(1171,1022431475293896842),(1172,7674737343057508827270),(1173,1720459),(1174,131951999442974),(1175,1134992872366907451),(1176,133605092679815),(1177,8929061886975671803965),(1178,837769594638655542),(1179,1134992875118403645),(1180,74962256293718157952106630),(1181,8966135551548611543186),(1182,9335151449979218231328),(1183,56221765929553351871422490),(1184,1117019166458519654),(1185,1085495067505434797),(1186,8892375595203209781421),(1187,132505111175335),(1188,13557293213),(1189,463901001410535438),(1190,133056343752823),(1191,8486340030308973068315),(1192,16174882992),(1193,1080987069159964814),(1194,16107552879),(1195,123152752181295),(1196,123156980162656),(1197,126456051982442),(1198,127007552815239),(1199,138554572800129),(1200,4501487472134567878682),(1201,4612167936026263920666),(1202,1135039062525976672),(1203,33249260316405307319509009),(1204,4501523500931586908186),(1205,138554371612844),(1206,1135039612819210412),(1207,1116998273120780461),(1208,7084382987553988771984),(1209,7932847631706153353351),(1210,508942495175229454),(1211,1117015865843179616),(1212,16443343048),(1213,14094131339),(1214,13288718417),(1215,4612235490020338933786),(1216,4353949547791886106646),(1217,4058765613814977445902),(1218,16980476117),(1219,2028404384168011861222355525255174),(1220,13960323207),(1221,455616342022563348727372857480),(1222,455612715245090992391564951686),(1223,1116998267818156087),(1224,1085466478256726161),(1225,4722875425365692899360),(1226,105560565874735),(1227,36876296263881447094837295),(1228,114359343890567),(1229,562982942729977882),(1230,37783433413511580656222258),(1231,8523413684433464967302),(1232,4501523500931586908202),(1233,1008893738108371040),(1234,133056343490679),(1235,14429667475),(1236,9150404794861318774800),(1237,797207507151323168),(1238,6973418757844581605402),(1239,806209208243904534),(1240,1008911880251736097),(1241,1121528814205796553),(1242,797207507151290400),(1243,1008923977161121878),(1244,1116994973847191595),(1245,117269494144196338226946082),(1246,14094393503),(1247,16174973137),(1248,549504033108009025),(1249,7489927593561005318186),(1250,4058747597217444741134),(1251,132504641192071),(1252,131954281291873),(1253,3209999211442194341917),(1254,4722911454162376327200),(1255,7084382990303103352984),(1256,4722659249284775673885),(1257,132505379897520),(1258,517946396499173414),(1259,9335151446680280580122),(1260,1035951071812313184),(1261,7084261359569871495198),(1262,644075223075119146),(1263,4722659249284238778385),(1264,36876591447815424003498039),(1265,4169459582458711384078),(1266,136355885498548),(1267,4353683833214512390169),(1268,4464643520833666670617),(1269,4058540427786295001129),(1270,136355549028458),(1271,118211795402887),(1272,14094393491),(1273,9150593965844059193473),(1274,16980476085),(1275,1117024659587473438),(1276,1103514963975757970),(1277,58336906516558436010918024),(1278,38690238422629056153649181),(1279,4612194960922563051549),(1280,4353895502396998934550),(1281,436884901741330463),(1282,391843406298734606),(1283,1085497268072218825),(1284,1044962122311188519),(1285,7489927593560938135594),(1286,851250702679670816),(1287,968361341193633816),(1288,9150593962542637735979),(1289,486447590205251631),(1290,1044962120432033961),(1291,133056342933615),(1292,6936754982421794078865),(1293,133056813514957),(1294,62128916791313),(1295,1080969473349263407),(1296,53198971783200660266270860),(1297,14228742344),(1298,7084252354570109820987),(1299,14228750535),(1300,9187577551823958278313),(1301,810742502202146832),(1302,15101255884),(1303,127007553298574),(1304,14161641672),(1305,118211594076295),(1306,1008908577555210283),(1307,127008023068814),(1308,13959913611),(1309,1704075),(1310,123709018071197),(1311,8302003212652903628833),(1312,118211594215559),(1313,114362766712991),(1314,114362766647431),(1315,132505581207753),(1316,16711950540),(1317,134702188298408),(1318,123709488152718),(1319,114905475194911),(1320,127008761110663),(1321,16309199002),(1322,127008761372838),(1323,553978492321464352),(1324,118211594494102),(1325,6715263390866586460175),(1326,6715398548333900587023),(1327,553960348433203222),(1328,85214298890254),(1329,8486466158589485056139),(1330,1139543210634641553),(1331,76171181910608126295801888),(1332,391830761847865369),(1333,562985691509047322),(1334,123708817023121),(1335,7563885732483294199953),(1336,127007620407462),(1337,16980541613),(1338,139104597057697),(1339,544971293066723360),(1340,1103452285571088488),(1341,1085497268072095913),(1342,563012083009732682),(1343,1121528813870252208),(1344,15100805147),(1345,15101165721),(1346,9334831712004035788945),(1347,265729972281516054),(1348,711654513233231905),(1349,127008023134358),(1350,7674737343058112921744),(1351,76473487395738543197880466),(1352,4722915988552020713566),(1353,55616823422433217888854151),(1354,10336002195),(1355,64382089016960390979043464),(1356,55617266144289887205113992),(1357,1135044011469701289),(1358,139104597450957),(1359,1085494518957400233),(1360,4722884457306845331515),(1361,4722929486155688968221),(1362,698105773145972761),(1363,1121530463137489065),(1364,4722929497701635309627),(1365,55616491349509745386070151),(1366,14094393501),(1367,1044962122311000233),(1368,5050916748227246663339448310661152),(1369,15101075609),(1370,123705595469969),(1371,1121529913046376658),(1372,13960298631),(1373,851282596369686674),(1374,8855473083357954695207),(1375,132506252296327),(1376,1139544312495382732),(1377,1044962120431968431),(1378,126458200195274),(1379,9187577559523090120902),(1380,62871485144761566481203340),(1381,819754099772031030),(1382,15906521293),(1383,117655193960495),(1384,16309305557),(1385,100067302621214),(1386,4611978784841914384401),(1387,118211661660362),(1388,1121523315976364201),(1389,1121529913046130869),(1390,149741191130533855208480968389040770711586),(1391,114362498211975),(1392,711654512695713825),(1393,111063963394187),(1394,9187577554575019221164),(1395,139104933011692),(1396,7121294492848293650486),(1397,9334867740801054752921),(1398,544983389170819097),(1399,131953610055734),(1400,1121529911972389045),(1401,1135039612819472587),(1402,1135043461848514770),(1403,4722659249834531463193),(1404,66528239034471),(1405,134698295500903),(1406,68727597850734),(1407,1121528813870399703),(1408,127008023118029),(1409,70427603630808318149271692),(1410,1085494517749383337),(1411,8855274911783164182555),(1412,1135044011469996236),(1413,16979992749),(1414,139104530219221),(1415,1139516821281767547),(1416,1008911882197893153),(1417,139104597442764),(1418,1121528814205984976),(1419,13758619787),(1420,1049465169229701254),(1421,4722659247085215547417),(1422,436866758121570326),(1423,1089970077414260850),(1424,563014832325771329),(1425,576527829895405623),(1426,76473708761179823231574216),(1427,126458200195277),(1428,837768498281513018),(1429,563014832191529054),(1430,1679387),(1431,139104597008541),(1432,1139547061408899277),(1433,133605831123122),(1434,819735406262214710),(1435,15638102220),(1436,73450582312183234219262006),(1437,1135039612819472588),(1438,391830761847857166),(1439,91819019985034),(1440,9150593953745940783137),(1441,1022385842474016842),(1442,1121529913046163637),(1443,1085497266528559277),(1444,123709018054801),(1445,123708816728209),(1446,72846488431803294284185632),(1447,8264961087019841667105),(1448,963853886832238615),(1449,5030567478077582940749641472671776),(1450,9335174031206992150696),(1451,1139543210634780833),(1452,576523981403512926),(1453,391848903789723673),(1454,2150183021712667094620374800023562),(1455,544988887534665760),(1456,4722897968105995878459),(1457,61661120465599488792330378),(1458,72846488431799445993488416),(1459,810742502202261534),(1460,16309215437),(1461,127007821758663),(1462,391830211756498961),(1463,626470506182366823995866988688),(1464,136355683164215),(1465,9335115417333908570144),(1466,127007821717658),(1467,13960323087),(1468,508942496047685664),(1469,136355683680375),(1470,13959225359),(1471,864790096045736000),(1472,36876480744838482845556810),(1473,4722884457307113766999),(1474,1085495068646342832),(1475,8301958174457740894356),(1476,1139547611231781052),(1477,4612230989720387518496),(1478,15101255883),(1479,508942495779250208),(1480,1008893188419747873),(1481,1139547611030266060),(1482,1720347),(1483,13959807115),(1484,41377110001486067257503549450413891616),(1485,698105774689484831),(1486,8486321992267675230262),(1487,64080005226082965445083276),(1488,118211594018951),(1489,1139544311555858642),(1490,127558852821031),(1491,136904701657289),(1492,14430150858),(1493,9298167906338033598497),(1494,14429937811),(1495,8375371309099063795754),(1496,837756402579759239),(1497,132506990485680),(1498,55616823422429918951276689),(1499,1044962120432017577),(1500,569500175105554534359414202398),(1501,14094164125),(1502,968388282651123847),(1503,16308740243),(1504,29080310734375971270807793811272753174),(1505,1040449725516685447),(1506,62871706699349633019265160),(1507,1044962118284271751),(1508,133051511169054),(1509,8892371093253520957623),(1510,5903674262249740050567),(1511,118211459817607),(1512,132504439890062),(1513,139104060137627),(1514,14094098579),(1515,130305752416427),(1517,133055269994698),(1518,13557276811),(1519,132506252378272),(1520,1139543212312764631),(1521,132506252402848),(1522,1135039612752363721),(1523,8486466138244425801862),(1524,1139543761732952273),(1525,14094483595),(1526,16711778457),(1527,1022417731935420554),(1528,1135039612752502985),(1529,136355549880488),(1530,127558852329607),(1531,70126220951324129169359015),(1532,9150666051479267508390),(1533,138554572234864),(1534,16711868620),(1535,132504708784326),(1536,3579060181061500878873),(1537,945803754194862111),(1538,391858801005035551),(1539,4501275802401184669725),(1540,14094147731),(1541,1139547610493149365),(1542,139104932552885),(1543,139104060022941),(1544,810742502202245148),(1545,1094498967956816050),(1546,1121528814205984944),(1547,1121530463137374361),(1548,133604085809291),(1549,133604757094517),(1550,9335174031211085889714),(1551,139104395690157),(1552,127558852468871),(1553,139104933011671),(1554,1121529911972421813),(1555,53199119357155448965939336),(1556,1139544862318100653),(1557,9335174031211086119112),(1558,9335174031211086110920),(1559,9335137983717805637662),(1560,127558852821207),(1562,7490215850328657715346),(1563,1121523315976298665),(1564,302093037177474018723880124459),(1565,139104932995297),(1566,1139547611030192328),(1567,16242098381),(1568,132504641331335),(1569,61357486846451205206925359),(1570,9335137965575863779358),(1571,127007150432391),(1572,14430068889),(1573,136905506963669),(1574,123708615549073),(1575,1135009371282956318),(1576,1121523863249158325),(1577,132506251952273),(1578,1139543212782420168),(1579,8892199937224012447774),(1580,9187347845151808798750),(1581,819750800968704143),(1582,96217066496030),(1584,968360241816281229),(1585,1116991675178483832),(1586,1121528813870309581),(1587,16980025523),(1588,1117019162029252638),(1589,139104060276936),(1590,1085495067505270953),(1591,136354475983053),(1592,1117020815726657748),(1593,6936791011218813034636),(1595,8892199938323725557814),(1596,15101255840),(1597,1135039612819472525),(1598,14228701199),(1599,76171477058538600523563055),(1600,918845935957803149),(1601,1080962878159519856),(1602,6715326496793754263686),(1603,130302598029450),(1604,7674638264414590042248),(1605,124806650757288),(1606,98967590600871),(1607,16711950539),(1608,1035951623716290721),(1609,134156727894231),(1610,13557522589),(1611,4612194984015327404061),(1612,936859786657513607),(1613,9187491945495068295302),(1615,1121521114201645228),(1618,98967590600810),(1619,517946396499173398),(1620,837769589873303595),(1621,9335174030108017426601),(1622,1139547611231748280),(1623,139104395829436),(1624,1139543211104600252),(1625,486447588594638895),(1626,15435948079),(1627,4243237584543737667631),(1628,75264524642109965081100456),(1629,481918149437243418),(1630,517946946456313882),(1631,1121529913448792245),(1632,1008905284121591904),(1633,963870386016215063),(1636,1035926881885814886),(1637,3947868970543292342289),(1638,132506721845393),(1639,16309215386),(1640,391843957598109727),(1641,3468253628474060939289),(1642,4464621008332886630425),(1643,4722659249834464370713),(1644,9335174030110903369933),(1645,1103505066894467201),(1646,3468280645673778593809),(1647,1121523315976601804),(1648,864793391291850816),(1649,133055269232695),(1650,126456051982451),(1651,8855301948225745174700),(1653,4612194984015730008111),(1654,1117027412125221016),(1655,6862891410292029530143),(1656,837749804301860987),(1657,7895918079570966880271),(1658,56825306493165181198278795),(1659,13960265743),(1660,16308986003),(1661,127007552839815),(1662,132505379881095),(1663,16174424203),(1664,837768498281513083),(1665,16241868923),(1666,1121530463808970936),(1667,562985691509096480),(1668,309520977762821076142776508458),(1669,8892371099851597152398),(1670,133055269265494),(1671,76171514199764313759711440),(1672,139103321948320),(1673,1139543762806513837),(1674,16175079584),(1675,544971292731113504),(1676,127003324899409),(1677,132506721984657),(1678,869262905857409130),(1679,2393596696664114799487050347438107),(1680,8892353066758370107560),(1681,1139547611231428776),(1682,75263528270187470340800598),(1683,869296444452053111),(1684,576527280542244920),(1685,136351925100664),(1686,102265185591326),(1687,56220880265119100404219918),(1688,139104933011644),(1689,136904835883177),(1690,110510650540167),(1691,12483272827),(1692,117660227428438),(1693,15100780697),(1694,16912957563),(1696,102266796204086),(1697,1080966172666880043),(1698,1135043457754038391),(1699,138549069307934),(1700,126451824091242),(1701,1089973375009251358),(1702,138554706968699),(1703,1116994974384054330),(1704,126456320352314),(1705,614061785242755238289490698271),(1706,864774697848676383),(1707,711652310518341665),(1708,1035927980054863896),(1709,711654513232846881),(1710,6862837345655286128655),(1711,869293696008462448),(1712,9150548929847785488503),(1713,1117024663345487984),(1714,73147133381172415805235314),(1716,1080966173405610091),(1717,131953878589552),(1718,698111270704111638),(1719,126456320450662),(1720,74962367014717750265667734),(1721,1117019163908300858),(1722,136355684073591),(1723,1080990362393010288),(1724,1117025758159495184),(1725,1117024664487215319),(1726,1135009369000632363),(1727,15906480282),(1728,7121285486749087408273),(1729,127008023150734),(1730,7121289975503831335057),(1731,1135039612752240809),(1732,1035937327380496551),(1733,1040455771018895529),(1734,963857189662777374),(1735,1080990368768385136),(1736,133605092483211),(1737,4722659249833927499793),(1738,545000433883291704),(1739,481917598876090382),(1740,1117010364996706320),(1742,102264782938136),(1743,1089994267609227360),(1744,8855148809893817745441),(1745,1089994819244818592),(1746,67706967192906584519057504),(1747,7121271974300937879709),(1748,132506251952281),(1749,138553901154415),(1750,648576623611994127),(1751,8264843959342521901081),(1752,8855473062466562695215),(1753,16309215434),(1754,4169459582458711498769),(1755,67706708519586609397751825),(1756,1080966173405634672),(1757,123157785567328),(1758,7121289990348245041297),(1759,4464621008332886638617),(1760,13758849163),(1761,864778000075071521),(1762,1035945572442398854),(1763,133606099534002),(1764,8855473063568490938479),(1765,14228717722),(1766,118211728695450),(1767,105561371181115),(1768,55616380669045303061651592),(1769,1139544310817661106),(1770,56825306493165181198278796),(1771,133053792870464),(1772,711654509541597217),(1773,8486367051903113371681),(1774,58034269170230913495998497),(1775,614074480956177139386777296922),(1776,126456723005504),(1777,9335169526511208865992),(1778,133051108515864),(1779,16241844347),(1780,6862999523626490839163),(1781,132505379881158),(1782,126454441304094),(1783,37222521968962590327572612478661722256),(1784,133605830647955),(1786,47153494035810483368894497),(1787,14094540954),(1789,9335151485171711508636),(1790,846779544820154508),(1791,1139547611030159514),(1792,114362834010251),(1793,123709018349725),(1795,1094498968694874259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fa5ccc01d1731 0x74558453f803a 0x2a8600e8aa09563 0x1e9a209c01d0825) (w 0x7459547a7803a 0x2d6600e8b589657 0x2e0a5afc01d16bd 0x745b04b83803a)) (q (w 0x2f6600e8cd296c3 0x1552354c01d0d51 0x745544555803a 0x132e00e84ca9553) (w 0x33722a9c01d0aa5 0x745484c33803a 0x2a8e00e8aa29523 0x20ea00ec01d0b8d))) (q (q (w 0x1a44343883306de 0x2cf40f087608b8f 0x11f434480710fc6 0x126c2d484651076) (w 0x2c545934b3d8352 0x200c2868723167a 0x126c27c8a490a8a 0x1cb63968a48967b)) (q (w 0x65262fc3eb0ec1 0x32760d68c75829a 0x2b9464f8255139d 0x153c2bf8d050bb2) (w 0x2c542a749cf8b5a 0x17c42538a49139e 0x1d324e7c50d0bea 0x1f621c5ccc30716)))) (q (q (q (w 0x1382650c8070d12 0x1c543d58ca381e6 0x328c3df4cc58cde 0x19bc66286890e4e) (w 0x16b45728c9f1942 0x153c58a857f1a0a 0x143427c84a71492 0x273c25885091856)) (q (w 0x28ec21c82048b5b 0x15fc2b8856f0936 0x126c6478ac495cb 0xe2c2704c9f89f2) (w 0x3445728c9e998b 0x16b62d689cf0be6 0x273e3df86890f55 0x19bc663c0f309c5))) (q (q (w 0x337625884e099a7 0x1e242b8826b175d 0x2dfc16889470f13 0x2f7c20887df0f82) (w 0x168c4b686710cda 0x30ac30684a70ba2 0x33a62d686410a12 0x1e3c168824d0f11)) (q (w 0x33a434488310faa 0x25b430686710cda 0x17442d185091856 0x1e262d68641094e) (w 0xfb42148cc7139d 0x1c9c3c7824d0aea 0x19bc1fd86891942 0x334c3d549cf92da))))) (q (q (q (q (w 0xfb465087150852 0x328612682e10aea 0x32840068c8b15c9 0x143427c8789139e) (w 0x16b4320896d0c1a 0x29244a185091856 0x1e262d68641094e 0x13e42538af31589)) (q (w 0x19042848c2b0f12 0xb6c11045ad8b5a 0x2cf428185ac8443 0x1e2607481968b5b) (w 0x1ff43ad85610f69 0x250e3da87cb05f2 0x104a4e7c3e70025 0x1d40cb4ae587d2))) (q (q (w 0x328667986f6967b 0x2ff2669c49317f9 0xabc2094ce988ae 0x338c6748b7099e7) (w 0x20cc43987029a7f 0x20446f587230926 0x13e4279850117fa 0x34fc461843516e2)) (q (w 0x21ce6718333134a 0x104a4d2c3f70825 0xeac4c94b7187de 0x359e33785409a7f) (w 0x65a6cdc66f080d 0xfac3f14df38366 0x11f410e81209bf3 0x8d42b882b10f46)))) (q (q (q (w 0x12842a88b8515e6 0x1eec33d8a490a06 0x3362090c57f10e6 0x381652482358942) (w 0xfb43e841218242 0x382e1fa87609c13 0x48609084f91299 0x104a706c1490325)) (q (w 0x1c40cb4e0f87e6 0x21cc1f387ba9c23 0x1eec1f689329c27 0x264c7074e1590e6) (w 0x384c3f18e151c2f 0x20cc43987bb0cde 0x48646481a90242 0x384e43983f30f75))) (q (q (w 0x3c47098c330f45 0x7ac3f187230e06 0x232409081ed03ce 0x4863b084f91006) (w 0x1eea70ac3e70fc5 0x48470cc87307ea 0x13ec42687228243 0x6e441c83f30f46)) (q (w 0xcfc1f387e31af2 0x21cc3dd866f0242 0x11fa426ce190ec2 0x6d42034d7980fa) (w 0x1c8c1b38e190ec2 0xcfc1f387e309f6 0x20e443987bb0cde 0x24cc2014e1b8242)))))) (q (q (q (q (q (w 0xaf44198be303d6 0x1c8c0da83671c36 0xfb41f987a309f6 0x1f8c70c8761109a) (w 0x48419f883907ce 0x48643987bb0cde 0x109a426c0711211 0x149425a890988ca)) (q (w 0x24ce0ca81490a46 0x1eec1fa87610352 0x35d417d884d10e6 0x1e8c15e88330bae) (w 0x1eec1f387e307e6 0x9ac416484d90e6 0xfd449987609c37 0x2ff2499c8730f76))) (q (q (w 0x24cc038847d08ca 0x175c2ec884d0b12 0x1f8c3d182bd1066 0x21cc3dd83e707e6) (w 0xaf43f1484d8352 0x387643987bb07ce 0x21cc70fc3ed0f75 0x21cc70a87ba9c43)) (q (w 0x388e06281829c2b 0x49a712c4830a81 0x1c8a713c0030012 0x6f40e78761021a) (w 0x48440888730f76 0x19ec2ce410d9c2a 0x38643b0459d8cea 0x19bc71285d89c33)))) (q (q (q (w 0x38a608681211022 0x109c09c846d0309 0xffc58a8be50a26 0x185c19787a70e82) (w 0x302c682883b065a 0xb741718b1f06d6 0x21cc3dd857f1c52 0x253470a81211022)) (q (w 0x2f43604139867e 0x21c426f40bd8992 0x1c403c8077017a 0x1fcc40e8193032e) (w 0x384c3d180e90f0e 0x150424284870a7a 0x20440868e190cde 0x4e44198e250242))) (q (q (w 0x484408866f1006 0x19bc7124077821a 0x43405ec1211022 0x1c4275847e8273) (w 0x3a40cb813900ee 0x1c0a03bce19021a 0x43470c8077167a 0x1de70987a301d2)) (q (w 0x11400b824904f9 0x65415182a1016e 0x333200bc31b032e 0x2de23a833f0afe) (w 0x2c42328bed08a5 0x11f44268ccd0bae 0x2dc4a68d75179e 0x1c0c24f82b100ee))))) (q (q (q (q (w 0x385470987a30576 0x43625f8a8a816f 0x4e60908d671021 0x29fc4a689330bad) (w 0x2ff2124c5890562 0x5c202427d8b52 0x1fcc40e8017880e 0x385433d866f0f0e)) (q (w 0x16a42a88cde85bb 0xfb43e887a51076 0x1eec58a8d0509a6 0x19bc203835710e6) (w 0x3124391431b9c2a 0xcfc41c88c306ce 0x101c09c84830636 0x19a218dc66f1c2a))) (q (q (w 0x9f66ba894d04fa 0x9f441d87a51c11 0x19bc20283ab0636 0x9f670a88730f76) (w 0x2d1a18dc5ab163d 0x43419f446d8b56 0x1de362807714fe 0x1dc6ba82490bb1)) (q (w 0x1c0c038807d0102 0x9f415882bb016e 0x1e8c70a81390906 0x16242ec40779c26) (w 0x2c541448a7e816f 0x9264f58adc8273 0x1e1c40e84071c36 0x3874439867b0cde)))) (q (q (q (w 0x20cc2ad8e130f46 0x1f441d683af00ee 0x19bc4c98e151c42 0x1e8c03b88331c2a) (w 0x15446bd427d9c26 0x20cc70e82dc890b 0x1d8470987a300ee 0x2ddc43987bb07ea)) (q (w 0x35d44a68bfd017a 0x6f4705407784fa 0x4844088e1500ee 0x69a03bc8730f76) (w 0x1c0c0aa80bd8106 0x6a40e4874103a2 0x1b12090c1bd0ec2 0x2aa13ec07f00f6))) (q (q (w 0x16f415642dd87fe 0x69a26fc8330993 0x1c0c090827d02b2 0x1d840e4874103a2) (w 0xab2090c1a9037a 0x16f434a861780ee 0xb72360c7a31066 0x1b040be813301be)) (q (w 0x55c1f883f71a06 0x42c13e86c500be 0x1d043818121020a 0x7240e887610e46) (w 0x4860d481bd039e 0xf440ba89fb163d 0x4846fc427d87aa 0x91c16f8b1e85bb))))))) (q (q (q (q (q (q (w 0x4cc09a80dd0152 0x1b061bb8b1e826b 0x2092426c1350309 0xcc42fd857515f2) (w 0x20e430f815f0626 0x20cc58f837717da 0x19413e82e505be 0xcc63a0817100ce)) (q (w 0x105430fc37d0d81 0x9f442680650662 0x444012801b004e 0x31c0ae86c5003e) (w 0x1d0438187230fc6 0xcc6266852284fb 0x2c45f6844b0a22 0x1b0629c801b0226))) (q (q (w 0x1b04426ca950d89 0x3612360c06700be 0xb7c58f80dd07a2 0x1b063a080650d82) (w 0xf4458f82df1441 0x1b0409a817b07aa 0x1f436241358e82 0x2fe00f817d017e)) (q (w 0x7c05f80491099 0x1c0c3a0827d026a 0x6dc0dd81b10e46 0x1f8c0d482dd0ec2) (w 0xf540c040bf8242 0x218c059413580ca 0x2c7c16f803304fb 0xb7609a80df01ba)))) (q (q (q (w 0x51c0bd80331ac9 0xb7609a861f05ba 0x3740bc8dbd163d 0x369c58f46c18c3e) (w 0x1b040a38033013e 0x1d0409a861f05ba 0x1d840dd81b10e06 0x4843f181a907d6)) (q (w 0x27c0a34135817e 0xb760ba8171082a 0x1941ea853b048d 0x5cc5da8b1e8d83) (w 0x2c7a426c61f07a2 0x213420a82df18e6 0x1d04360861f05ba 0x6a40dd81b10e06))) (q (q (w 0x4d405f81210fc6 0x2fe09087e318be 0x2fc39181b718bd 0x61205fc1210fc6) (w 0x127440841218146 0x20440d48545017e 0x6cc62f4135817e 0x4d639181350e06)) (q (w 0x231216ec1a90a89 0x2fc408861f8352 0x2ca09ac1350d83 0x13220a0c17d0282) (w 0x55c0be484d8d26 0x13345dd493380be 0x1c0c3a085450946 0x6d40e581c10ec2))))) (q (q (q (q (w 0x4d43f186c10e46 0x2fe0d480bf1022 0x1f8a09ac3f10ec1 0x29a43b046c187ca) (w 0x340c29189bd0292 0x2fc3478077055a 0x141440188390e46 0x13342128a2d0a06)) (q (w 0x148a4f5c82d0b82 0x133468189fb8742 0x1dc15684d30cce 0x204434a882d0b82) (w 0xaf400b49eb93d6 0x2b762de8db49443 0x171e34685c71071 0x1f8257cc1650a49))) (q (q (w 0x6cc38a4b47943a 0x2ed624d813896ef 0x2d7a5a3cb470de9 0xa2c0594bbb8906) (w 0x12a43b14c5f850a 0x177427c826c99bf 0x257c6b2c5ad04db 0x321a45cc8b9120a)) (q (w 0x13623e80ad009a 0x3302482c2d71911 0x1f6a4afcb7f0d2a 0x27264e4880f0d26) (w 0x22e2644c5350e65 0x174432089c9153a 0x27242798bfd137e 0x22e45fe85a909f2)))) (q (q (q (w 0x2dba6b3c4f91392 0x360c2d485d70556 0x13c427b8059084e 0x359c48d890f0936) (w 0x1a3c3e04d679172 0x2245f34da78fa6 0x9c613882750006 0x2f9e40586950fb9)) (q (w 0x36d640686950fbd 0x257a636c58b18d9 0x36f645c846d064a 0x257a6fcc2f90ac1) (w 0x22e433489f508da 0x38261c5819288db 0x382e40886950fc5 0x384e48785091391))) (q (q (w 0x108c440819f03ed 0x142c2258545088a 0x20bc34787de9c2b 0x369c1e78dfc9c33) (w 0x85c00280e302da 0x22e420982e70122 0x2dfa6fec0710562 0x148a5bfcc630d1e)) (q (w 0x84c70dc15b1c46 0xb440468b7f07b6 0x385451e8e191bfa 0x22044a885090a16) (w 0x103c22e84450846 0x112c22785d10b56 0x2f9a6fece131172 0x15447058ba71702)))))) (q (q (q (q (q (w 0x168c338866d1a62 0x384c45c844f0ba2 0x246c2258db508aa 0x31b46de4b819bfa) (w 0x19843238dbd9236 0x17446fe891b1702 0x112c45c8e13089e 0x108c2228e131bd6)) (q (w 0x32cc1278cf29703 0x9c44af85cd08e6 0xe841928dbd116e 0x168c22a8d670c8e) (w 0x148c33389850b56 0x134c45c84cd158e 0x115c21385031b6a 0x65445842719702))) (q (q (w 0x11fc03881a30b6e 0x5244c282710b92 0x140c45c84cd0a46 0x68e5c08457084e) (w 0x11fc0b7819b03ed 0x246c24d85451506 0x148c26986670346 0x2e0422b8427099a)) (q (w 0x6740fb419b9172 0x246c2a28a8302de 0x67645c84d30cce 0x26f445b8cb31349) (w 0x29a445941a39b6a 0x26dc0d185b71162 0x11c40ce850317da 0x168c29181490336)))) (q (q (q (w 0x359c2138985099a 0x115c22a88b91702 0x243c52489c88337 0x17ca0cdc4570336) (w 0x2c5c49383df18ce 0x5bc2d781f715f2 0x151457386091a62 0x1e144688bdb084e)) (q (w 0x272428685030a4a 0x22e45c08d67121e 0x30b4262419d8336 0x147c0d1c785099a) (w 0x66c45c8b811ace 0x84c5bf4271833a 0x1e142e6c211041e 0x246c24d8abf1476))) (q (q (w 0x66e0cd819d04e2 0x676392868f0e29 0x9c63af86930ea1 0x22c639086930e29) (w 0x29a43ec86931001 0x9c613888b1165a 0x22e427c8a49046a 0x15140f881df0352)) (q (w 0x2746c148b18336 0x10942d485d70a2e 0x281c63548b38842 0x26de04e8880916f) (w 0x26f621382fb088a 0x115465989050825 0x168c67f851f190e 0x2e54534819c920b))))) (q (q (q (q (w 0x133433383c90086 0x16ac5bf89bd09a6 0x12ac4598a2d116e 0x22e4458890f120e) (w 0x15140f881df0352 0x85c01c419d8336 0x369c1ef8bb1120a 0x66c0f881eb03be)) (q (w 0x199c70c89850b56 0x13342a2852309a6 0x132458c90f1172 0x2dfc040802f05c6) (w 0x22c44f883c90b9a 0x261453186670b56 0x7ac21184d3099a 0x22e45f08c910336))) (q (q (w 0xbe0ce8545121e 0x145c22289b712a1 0x22e44878be1005e 0x6740cd854503e2) (w 0x1cb41388426805f 0xbc27c85090a06 0x15140d481df03e2 0x40a017c8b90336)) (q (w 0x168c338866d17fa 0x240470585490b52 0x2f9c6da8c670a9e 0x336c3338dbd1a0a) (w 0x22e423685ab12be 0x246c0cd89c90dc6 0x12744e4402f805e 0xfe2081c19b093e)))) (q (q (q (w 0x40c017419b86aa 0x40e3c48354805f 0x32f20cec74b0929 0x5bc1ef41df8762) (w 0x7c61f987b882df 0x2b32138c4a30a89 0x1256078846d99ba 0x303a2e6c19d194d)) (q (w 0xbc156472d8b56 0x22c603a81948e97 0x2e5a444c889084d 0x383429148b3810e) (w 0x22e62df880c916f 0x2c6a482c6510559 0x18c41564907836a 0x7fc10185a0921f))) (q (q (w 0x246e1f887548407 0xab24afc49f0bad 0x32840ca498590fe 0x246c02149b78eaa) (w 0x273a259c3fb0966 0x12ce25987d907ca 0x10a48dc3f510c1 0x44445749c9939e)) (q (w 0x57c4e448af8062 0x27c60388194939f 0x19163228329070d 0x5f21e3c3cb078d) (w 0x129405943cb8132 0x37c1ff44a580ce 0x23940a781e30796 0x12945f6880510fe)))))))) (q (q (q (q (q (q (q (w 0xf94017803303c6 0x1e620a7c9cf0026 0x1dcc3fd83ef1442 0x12cc00e86770fd2) (w 0x19c5f6887f11ca 0x1f640178ab50ff2 0x1d54038801307ca 0x2ca0a7c14f1002)) (q (w 0x1fe40f1814f149e 0xf943ec8033156a 0x5f20a7c7550026 0x16f400b44a581b2) (w 0xb3c17187991002 0x1fec038814f0562 0xbc25987e90ee6 0x1d5400983e50fb2))) (q (q (w 0x19c5f68b52829f 0x12cc2a084830156 0xcc55a87f903c6 0x4c1f287d9005e) (w 0x2c2503c2b1029e 0x1fe40f18a07149e 0xf943ec8033156a 0x246c0a787550026)) (q (w 0x246e1f78012829f 0x4c0a783c71431 0x5fa503c1e3139e 0xf1c503877501ba) (w 0x78c4e78013029e 0x1ffc31a87b6829f 0x191c2f58570878f 0x25b24e7c255049a)))) (q (q (q (w 0x1dd44e78b0501aa 0x141c1c2864692db 0x4e465c89bf0bd6 0xea4180896d042a) (w 0x18cc48888010dae 0xfbc1f2887f0f5e 0xc94628496d8026 0x12ac6c986f6939f)) (q (w 0xeac2cf89cf0eea 0x18cc48888010cde 0x12cc4db49118eaa 0x30940678212936f) (w 0x28e467d85e5140f 0x5244db8d25093e 0x104c1f888010c66 0x13342fa45e587de))) (q (q (w 0x218c50cc60b136f 0xa7a1d2c3a500a2 0x19ec33784070676 0x305440082bd053f) (w 0x1b5c25982810506 0xf943ec87af10fe 0x4c13183ef0826 0x2cf419e8d9a84c7)) (q (w 0x9cc1d286f70576 0x338c43f84b304c6 0x1f641f887550f5e 0x4c1f7841307ca) (w 0xac415d818e84c7 0x1b5c488896c831f 0xfc43d78ce310fe 0xfbc20983e50fb2))))) (q (q (q (q (w 0x1cda131c2630026 0x27f46508719029e 0x1dcc3fd801708de 0x19bc3d784b30fd2) (w 0x1f641f887550cf6 0x4c1f7841307ca 0x182419dc8e70503 0xcf63d78ce310fe)) (q (w 0x98c19e86670675 0x1f641f78413031e 0x1ebc319801307ca 0x63c140433b90fe) (w 0xa066988806831f 0x12cc1318d3f0675 0x1f641f784130cde 0x63a131c01307ca))) (q (q (w 0x1f641f784130c66 0x21fc13185e507ca 0x4c3d78ce30dae 0x21fc13183a10502) (w 0x63e00987af19c6 0xab2131c379197d 0x17ec6ca4281831e 0xcf61d58a568677)) (q (w 0x1c621d2c2bd120d 0x4a2f2c4b308de 0x23945c7491187ca 0x28862598b8e92db) (w 0x157410683bd1325 0x3d40c943bd8d22 0xd6c1ac83bd0296 0x1c640a787371442)))) (q (q (q (w 0x1dcc3fd87d9074a 0x1a443d784b30fd2 0x1e6443087551942 0x231207ac01307ca) (w 0x14344b6414b83b6 0xfc43aa83a50e32 0x1fe41f2802f0fb2 0x1ebc259801301ea)) (q (w 0xaf44a540f58f32 0xf943cc87af0fb2 0x229207ac0f50026 0x21b440243bd82ca) (w 0x1f642f287ae9297 0x1cda2f2c7991222 0x12cc2f2814f13fa 0x1e6448887d9005e))) (q (q (w 0x11fc22b8b6a829f 0x2e4a2f2c86308fa 0x17944a58737884a 0x17143d784b300e2) (w 0x1f6407a87fd0f32 0x5c0a788071222 0x12cc3f487730ff6 0xbc43087550b7a)) (q (w 0x1e6448887d9057a 0x3d4650801681eb 0x244401787d9057a 0x1dcc3fd88610eaa) (w 0x1e642de84b30fd2 0x53e2dc82ac81eb 0x3d600983ef01e9 0x198c5898469164d)))))) (q (q (q (q (q (w 0x2c4c1d18d7e8ee7 0x1fee3048d3115ce 0x29da3fec1e71b51 0xd9437b486186be) (w 0x1e6456782809297 0x11fa140cd0d1236 0xab248dc5730552 0xf94017496d8b82)) (q (w 0xa06009828113fb 0x12cc5a683ff1295 0xac41ff85d89297 0x12cc1b284070dee) (w 0x32b237bc4270b1a 0x20041ab88e50b16 0x2886488828101ea 0x252a52bc3ff0bb5))) (q (q (w 0x2e24307880511ca 0x1ebc1e685ab1852 0xbc14080f51002 0xfbc3cc89110fb2) (w 0xe9c2914a638026 0x16a437b4a698bda 0x1dd440288e51296 0x1ebc30886090c1e)) (q (w 0xbc14080f51002 0xfbc3cc89110fb2 0x3d63338a630026 0x13342e9895118a9) (w 0x162c65685f504aa 0x288420142818c12 0x3d41d583c90eea 0x244401787d914c6)))) (q (q (q (w 0x25b207ac0130966 0x1dd63ff86f78c96 0x1dd23ccc5c30559 0x3d440389fd031e) (w 0x4e0098b710026 0x1d8a07ac5c310d1 0x674201418f9206 0x4413389868eeb)) (q (w 0x64c0ca8cbb0082 0x1efc3438aa28023 0x99e01785408083 0x5f23d7c3fb0e95) (w 0xfac017480588d6 0x147c61a8522900f 0x23960d789d090d3 0x240e39e81af0fbd))) (q (q (w 0x24463e9835f0f81 0x252e017892d0559 0xba6108820f05d1 0x20e24c3c5c10e95) (w 0x28863dd87e310da 0xab2531cd550fb5 0x18ac03b4aa38c5e 0x1dc68182ac958f)) (q (w 0x16ec1f4802f07de 0x2b3c2428824959f 0x33a423e44858b8a 0x1216042848519a6) (w 0xabc028828304e9 0x175c21a8b190507 0xb5c5e7847f0bb2 0xfbc2428833093e))))) (q (q (q (q (w 0xfe2157c08507e6 0x2bc22981d903de 0x1e62057cccd015a 0x340c03b83e7005e) (w 0x11fc21a88250826 0x2b3e03b874a890b 0x7a427a84530161 0x1194147806f084e)) (q (w 0xb942ec895f015e 0x10dc23e8485159e 0x104c2e18d030856 0x11fc21a8825055e) (w 0x170c56740af99fe 0x1594674883888a7 0x8942e1842900ee 0x20cc22983e70f76))) (q (q (w 0x104c23e8d03015e 0x11fc21a8825055e 0x20b4681896c815f 0xfdc20983f100ee) (w 0x20b2157c3eb005e 0xa3c33444538b82 0x159623a8802890b 0xbc03b814f1059)) (q (w 0x15b4141414f87f6 0x214666895f08fe 0xa0e24f83f305ae 0x20b42b6c3fb130d) (w 0x20cc03b82830826 0x15b42094825829e 0x1c8c5f688388adb 0x15924c3c35d06be)))) (q (q (q (w 0x29fa2b2c0e901fe 0x261c41c8af98922 0x138c4014b1986be 0x8742bb8a550852) (w 0x149422b8987068e 0x2fc03b81930292 0x285c15787610aca 0x15962a880770f5e)) (q (w 0x65c07d86a30329 0x100c16083ad0d36 0x1e1c40e87f3080e 0x2fc17e82af0ec2) (w 0x1eba4c3c3fb005e 0x261c03b8b19142e 0x1c415583f30f76 0x15b41f987bb0aca))) (q (q (w 0x20cc3e88077105a 0x53e4128703029e 0x34422b2c0ff09c9 0x20e22b6c3d903da) (w 0x1a1434188330b5a 0x20b624d8e02904b 0x7cc4c3cbd90e45 0x20cc41687411a2a)) (q (w 0xabc3b086170b7a 0xfa420983e70f76 0x185e3e8814f0fc6 0xabc3b08ab3130d) (w 0x15b43a083e70f76 0x1f8c30b88251076 0x104a2b6c7d1029e 0x20442e383e909be))))))) (q (q (q (q (q (q (w 0x1dc0a787e30ada 0x15b62d289c289bf 0x200c2d2c4290ef9 0x1c0c24f80af08fe) (w 0xabc3b0807100ea 0xfa420983e70f76 0x2be26f814f0fc6 0x1c8c4018c490a49)) (q (w 0x5240cb80ef01fe 0x6541578761017e 0x1f8c1f387bb015e 0xabc3b080bf029e) (w 0x12403740af9a06 0x12601980b10166 0x2ba037c4631789 0x3374291414f87ca))) (q (q (w 0x1b226fc149055f 0x108427f406d83c6 0x185e4838e1e8b8f 0x5a3a0c1e70a89) (w 0x277423e476180ea 0x1f8e3368a0c8fa3 0x482401c35d13cd 0x184c51340a7814e)) (q (w 0x218c51741218c8e 0x20960f780b29023 0x20b63af86910ead 0xbb241dc8490559) (w 0x1c724c3c2891366 0x26ce3ad880b036e 0x1c6c3ab81b514c5 0x18b403b49c39b86)))) (q (q (q (w 0x119e2338c80942f 0x150e23f854312a5 0x1f1a513c1930ead 0x28464dc8a110d1a) (w 0xe12517c6870ec9 0x14a43058d050a0e 0x5a531c2150432 0x18346824b198562)) (q (w 0x129c289436b86d6 0x341453f84d312a2 0x2c6e0018dc48a27 0x2d36240846308fd) (w 0x2d4e63186830f1d 0x8fe11f8d8915bd 0x2b7e37c868d0e09 0x10d4260811b09dd))) (q (q (w 0x2dfe3398de496d7 0xc3a5c0c3ef1a05 0x6445c2430f98ce 0x2e044f584128323) (w 0x1b042ab8b3113a6 0x155c6558b859a06 0x2e1460686690636 0x109a18dcd030aae)) (q (w 0x174c234849713d6 0xf3458f858b0bb2 0xdbc6eb8c0d0636 0x104c2ab8d03170a) (w 0x22643dd431b9702 0x27ae05f8d0307da 0x1c0c17286171bad 0x340c33689eb00ea))))) (q (q (q (q (w 0x2e0418d82b10826 0x16a450686688c2f 0xc6c15880bf0cda 0x2fb42ab836f1bae) (w 0x273230bc6170e46 0xc6c15880bf0cda 0x1b0430b88390f76 0x4d468183ed1a06)) (q (w 0x5a4362431b9a06 0x1c8c27f80128c2f 0xccc21080ef01fe 0x20e405f81969073) (w 0x10bc431847e9073 0x20e403880750e06 0x387c6818b710846 0x4d668181351a06))) (q (q (w 0x2e6c0028a8f0a45 0x343461f83f11792 0x155c05f831b1a06 0x10dc47948398f76) (w 0x1c403a870310c6 0x20e405f8195084a 0x340c0a483f11792 0xe8433389790826)) (q (w 0xe862ab81351a06 0xe8429184b51b95 0x2d3209ac839026a 0x4d21d0c08d086e) (w 0x4d66f38d0307de 0x148a30bc1670c2d 0x1b1430b870381a2 0x1e8241ccd03026a)))) (q (q (q (w 0xf3410683a90aba 0xd641ad867704f2 0x9cc3f183a8841b 0x1fcc3c38557041a) (w 0x340c30b80bf103a 0xc6c41982bd0526 0x1b1405a8de70f76 0x20cc05f8b8f026a)) (q (w 0xfc45e488390636 0x370461e40b59a06 0xe942878722826b 0x20cc33683f11792) (w 0x340c18d80b5026a 0x28846f387bb0aae 0xc6c41983fb1bce 0x2dc468186c1017e))) (q (q (w 0x295c37f40b59a06 0x2fe15e82bb1056 0x10bc09ac331084d 0x83646380310056) (w 0x2bda13cc4b50a45 0x375c1d5866d06ba 0x340c1e7873d078a 0x193c6f387b70aae)) (q (w 0x11c406431b816a 0xd7c53b81a90392 0xf146eb83ab105e 0x340c2ab83cf0e7a) (w 0xc6c38f8de70f6e 0x176a198c0b50c9e 0x19845ed84631356 0x19b43238bed0a0e)))))) (q (q (q (q (q (w 0x14041e28dd70756 0xf3465283830b16 0x1c7c68185570792 0xcc405a864f0636) (w 0x375c1e7873d0392 0x193c6818557078a 0x264c41543a5816a 0x7245c08413074a)) (q (w 0xf146eb83ab0cda 0x155c68183cf0e7a 0x20321d2c0b50c9e 0x1c7c19883a50a1a) (w 0xc6e05a864f0636 0x1762198c9cd105d 0x2fa46d143a58b16 0x34322aec54509a6))) (q (q (w 0x5246f387b70e56 0x2f240af873d035e 0x2d43278d0302ca 0x1edc27f8b7e8bb7) (w 0x57c39e81491bce 0x5945e480b50c9e 0x1b7a2edc5db1a06 0x11a40b381691572)) (q (w 0x340c33485db08ca 0x2d432785570636 0x185e04089c68bb7 0x2f5a360c4ff0e3d) (w 0xc3a362c3a907de 0x148c29286c501a2 0x340c2ab85db0cd2 0x1f7a187cde70636)))) (q (q (q (w 0x2d4327830f07ca 0x373c3e040b59a06 0xc6e33a84e0861f 0x18f4695455781e2) (w 0x176e2fa85fb0c12 0x19d433685570962 0xfd46968d3d016a 0x12f42ed464f87da)) (q (w 0x19d4336864f0086 0xfb46ce8d3d016a 0x10a2edc3e706ae 0x161c6918b13092a) (w 0x18242a78ae71846 0x2d433a8cad1202 0x36741fa8d2d1a7a 0x193a24ac5db07da))) (q (q (w 0x367469c864f86ce 0x12541f3830f1a56 0x12f443a472387da 0xc3c1b387230f0f) (w 0x19b424a8d2b07ce 0xfb46ce80b50cea 0xeac2328668892b 0x2f2c53b851f084e)) (q (w 0x23c425e8dd30a9e 0x125405a864f0086 0x34b40da83fb1a7a 0xfb46ce836707ea) (w 0x10c1f3830e8087 0x125460e83ed1a56 0xfb469e80b50bb6 0xd54074846c8087))))) (q (q (q (q (w 0x34e457384270ad6 0x1404283850f0a9e 0x19d41ba8cad1202 0x10c1f68d3d016a) (w 0x176e30789b6892b 0x24a2327c67519b9 0x29e42fa47239af2 0x34ac33a866d0c9e)) (q (w 0x15e405a83ed092a 0xd5407481151392 0x153c1f680430ad6 0x19fc44e8404822b) (w 0x11a451d456b8cda 0x116c28f85e90cc6 0xd523d0cd3d016a 0x153c5f7820b178e))) (q (q (w 0xaf46b480be8fc7 0xbcc4d88404817f 0xeac585856b017e 0x184433485d1001a) (w 0x17d456684630462 0x130c3c28bbf06aa 0x104c3d087e3020e 0x10c1fa8d2d07e6)) (q (w 0x176c21381150a9e 0xf9c18780b51a7a 0x350a05fc3ed0cda 0x45615282a3057a) (w 0x194c3e3456b8cee 0x1e861878771037a 0x1f8e37986530dfd 0x153c03880750bca)))) (q (q (q (w 0xaec17d86fe8fe7 0x194c1c984050562 0xaec00b43938cda 0x19dc33686f3103b) (w 0x1f0c3b684131a5a 0x2c6417d48338f92 0x1db43e187c91066 0x19dc10e856b0726)) (q (w 0xf9c3d080bf061e 0xfcc20987f30cda 0x2d469e85db0a9e 0x40c1f683f51a5a) (w 0xfd469687a10fe6 0xfb41f38d3d0bb6 0x142c05a83f30826 0x29da05fc043017e))) (q (q (w 0x19a41d583dd0cfe 0xbcc28584270b5e 0x17a4231851e8207 0x109c58586630bae) (w 0xe4e2d5834d0d4a 0x15ae21385af16e5 0x153c1c985fb1625 0x40c3d0856b0842)) (q (w 0xdc41b48d011a5a 0xd5c021836d061e 0x125469585db017e 0x2d41f68d3d07ea) (w 0xd5c33a866d0c7a 0xfb405f84951a56 0x19d4336863c817f 0x28e40b5410386ae))))))))) (q (q (q (q (q (q (q (q (w 0x23443a08a83118e 0x8e4117823e86db 0xd547128a3b040a 0x3a41b68dbb07e6) (w 0xfd402185db04de 0x19b405a80bf1a7a 0x17cc2fd810307da 0x125405a80bf1a56)) (q (w 0x193c2fc404387da 0x2d405f88f11a72 0xc3a021c04307da 0x128c1f387e30372) (w 0x40e1f387a0817f 0x6a408180bf0a89 0xfd469685db0086 0x10e05a83ed1a7a))) (q (q (w 0x36cc258888b0025 0x350405a885f11b6 0x40e2ed80b4817f 0x2a4c107423f9a7a) (w 0xd5c1af830f161e 0x5642fd863d1a7a 0x34b43348663162e 0x36cc3c288d508d2)) (q (w 0x8fc42f8427017e 0x2d433a866d1a56 0x229447b80431a82 0x45c52440bf9a7a) (w 0x2fe69e80b5017e 0x11a417589d30b65 0x182457385db14e6 0x34b208bcd3d016a)))) (q (q (q (w 0xe4e187836d87d6 0x12563f181d10376 0x10842318db30a21 0x45c11f80b51086) (w 0x1cf22b5c1a9017e 0xdb22d7c7310ca6 0xdb60e4830f0362 0x193e16f837d0829)) (q (w 0x91c412813f0309 0x193c68082d9051e 0xf6433486670c22 0x1532147cd3d016a) (w 0x17c213820f0106 0x1ec174467f80ce 0x2ac16782e300fe 0x3404019867f0166))) (q (q (w 0x148c54284b915d6 0xa3c3d08d2d02b2 0x2d45df85390352 0x125469e836d0b5e) (w 0x73c0db8392851f 0x36ea147c28f1b3a 0x6a42b5828f0a8a 0x19a43628524851f)) (q (w 0x2c42167c3cf02be 0xf944d842e9878a 0x1514167836d87e2 0x1bd21c9c28f0352) (w 0x2b843998751035a 0x15ae42a82f3092b 0x6a41e282e9077a 0x183c35c42e9859e))))) (q (q (q (q (w 0xdb447b86670cd2 0x6a405a82cf05d2 0xa3a174c28f0726 0x192c45e436d87ca) (w 0x6f440a43938dbe 0xef63b8864b0fce 0x1aba352c62f10e5 0x18242f846af8222)) (q (w 0x193e0f7864e8d8b 0x24ca3a0c4251581 0x7ac53747a183aa 0x20ce311899c904b) (w 0x150241cc1b51131 0x7fc5ae48438d22 0x21d631684e290e7 0x204246dc6331401))) (q (q (w 0xc39148118846 0x23ce345863e8e47 0x385a499c68b1521 0x1a5400e46938d26) (w 0x1a060178680803b 0xab24bccdc90559 0xbc202468f8d1e 0x1924419440587f6)) (q (w 0x196634186589067 0xef44cec1a91149 0xdb414783f11a8e 0x192c48149ab85d2) (w 0x351c4d5815f10ba 0xa3c174836d07e2 0xba63958012851f 0x23c4277843b0a9d)))) (q (q (q (w 0x64c00980e9097a 0xa3c02180b50e56 0x52402187b706db 0x34f40b481670726) (w 0x192c1b687be90bb 0xe4c0a4804310ba 0xdb669e816902ce 0xe4e1be8377000d)) (q (w 0x21762588c1b1a51 0x148a35ec6bd0f6d 0x10c35e836d0a96 0x240e07f831a8a97) (w 0x25aa1b6c36d0a45 0x25ae60a8a7f14c6 0xdb24d5cb3d0dfd 0x10c2a58013097a))) (q (q (w 0x1ab440a436d816a 0x20bc325883c8a97 0xdb41f88d468d5b 0x19b44da436d9a7a) (w 0x103c04c867e936b 0x74c4a48181034e 0x1f8a33fc21502b2 0x31bc02489b786ca)) (q (w 0x104c10a8d2b0a8a 0x112c288404987ee 0x35041478049017e 0x104a024c23f0086) (w 0x1f8e3f183f706ca 0xcf433f804903b2 0x42c002828f136a 0x3504695835f047e)))))) (q (q (q (q (q (w 0x7644db40498086 0x1214075467f9a56 0x1433f814701ca 0xcf41fb84130216) (w 0xa3c02483871a02 0x8fc1fd84d906da 0xfc46a08d2b06be 0xb43f140498086)) (q (w 0x10c6a0828f0092 0x1512024c3f11a56 0x2e3c4d240e583b6 0xa3c2138a9d1ad6) (w 0x18440218d4106be 0x16ca075c36d016a 0xcf621082191882 0xcf405a86110cc5))) (q (q (w 0x34ac11f804901d6 0x30b2024c3f106da 0x45c49340eb8a1e 0xdb448080050006) (w 0x1261f88049016a 0x24f208bc5331b39 0xa3c05a866d0c12 0x1246ce835d06da)) (q (w 0x8fe02183f11a82 0x19d4336885d09c1 0x36741ae80f3016a 0x8fc69580431a82) (w 0x1a6a024c04907e2 0x1db43b7803d807a 0x1dfc01e86de847f 0x269201ec23f0ca6)))) (q (q (q (w 0x14c0d3423f856e 0x16bc0ae81d31292 0x14e1d683bb0ede 0xade40c86530f91) (w 0xcf63f786530f85 0x101c13f823f0079 0xcf415b866d0806 0xf40298402807b)) (q (w 0x3cc07c81011b3a 0x12c4261831b01d2 0xf61af80b50cda 0x19d401e833b0be9) (w 0xd7c024828f016a 0x10c1f88d411a56 0x18440b08de8807b 0x2d42fa85231256))) (q (q (w 0x2fc072405386da 0x328c6ce40bf83b6 0x36ec02984b1017e 0x10c6a08675007a) (w 0x36ea01ec04907e2 0x10842848bed022e 0x130c10581631832 0x240430485f50962)) (q (w 0xdb405a8049007a 0xf61f880431a82 0xfc401e83eb061d 0x12611281a4807b) (w 0x14e1478c051205 0xf469680431a82 0x322a072c3e5017f 0x1ef207cc3cd0792))))) (q (q (q (q (w 0xf402187631116 0x222c3d541018962 0x76e07c8666822f 0xdb211fc6090b0e) (w 0x331215bc0b51a62 0x32b415b80f90706 0x404480854f047e 0x10c05a86750962)) (q (w 0x2fc01e84d906da 0x81401088808203 0x15d4222892b19f2 0x113c05a85f90a9e) (w 0xc4130423f888a 0x1d8c1478c02856f 0x229c02187bd007a 0x40605a836d0202))) (q (q (w 0x301218dc9db0e99 0x39402187ab051e 0x39402181168677 0xc6453b41178676) (w 0x158400a803f0176 0x19d431d84e3140a 0xe3414780b50bba 0x5607f8101017e)) (q (w 0x1daa18ccc051115 0x122c51d86f119f6 0xc7219dc8570906 0x1504230852b090e) (w 0x19b43da857b0a7a 0xa3c05a85dd0cea 0x2fc16783350caa 0x1ee43d6863706da)))) (q (q (q (w 0xcec080835f0086 0x2d405f8cf90f72 0x10c080811706be 0x40e081836c863b) (w 0xdb433184691571 0x19b418e863c8677 0x1dac19d85fb0cea 0x45c46381490c76)) (q (w 0x2fc67c8dc10202 0x33f422b8043016a 0x231c0a4863b0ed6 0x40c02184571b82) (w 0x2d405f8cf9022e 0x23440e84128677 0x185c4e386f100e2 0x19b44df8a3b0ed6))) (q (q (w 0x1ecc3b487ad0cee 0xe1c18e838e870f 0xa3c02186750cda 0x2d467c81170202) (w 0x40c19d8427017e 0x106c00a431d86da 0xc7407f835f09c2 0x5608b81010cea)) (q (w 0x115c0a48a831c11 0x27c208bc51f0a46 0x115c463847b0292 0x13842148cc31506) (w 0x19d408b84b109ba 0x14c3d888d109b2 0xf41478043002a 0xbf424640158206))))))) (q (q (q (q (q (q (w 0x107c16186a10d92 0x14e29584610d8e 0x109c3748a650ebd 0x14c21f8489090e) (w 0x1d4c3a3853d0a82 0xdb41dd82b10eb2 0x101c13f874d0206 0xc6c3a8866d0806)) (q (w 0xf40728101002a 0x1532029c28f0086 0x2a0c21381f70cae 0x28ec35f8ab908ae) (w 0x234467c854511a2 0xb3c39480530eae 0xdb405a8103002a 0x5605f80e5007a))) (q (q (w 0x1e1a01ec43b0415 0x5400986750cda 0x82a029c0b50086 0x13fc6e08bad1786) (w 0x350425e88f10a9e 0x54009819d06be 0xfec31b80b50086 0x13bc0b0803c817f)) (q (w 0xf625e8d91199e 0x2f3a029c0bf00a5 0x242433440bf90c6 0x12f46e98db3047e) (w 0x2d402180150026 0x12f44fd80e586da 0x2d402180150026 0x34b43f981948203)))) (q (q (q (w 0xc3c1f4841307d6 0xa3c02988f10202 0x54009836d1ba6 0x34aa029c0b50086) (w 0x4c25e88a701ca 0x2d41b68043002a 0x12f44538d2b13f6 0x10c00a801306da)) (q (w 0x360a029c053016a 0x11f2072c11d0046 0x15d2080c8450d72 0x5246674103928e) (w 0x10c00a801300a6 0x5343e94043816a 0x61c583868b0e86 0x1c14345870080a7))) (q (q (w 0x1c1c3418704822f 0x9fe1e98792847f 0xa3e3e986830fa9 0xb0e3a1868b0e7d) (w 0xb3e3e7868b0fa5 0xbf63a286850e7d 0xc7640a864d0f8d 0xcee3ad86310ea9)) (q (w 0x99a1b6c5410f8d 0x36bc38d438787ce 0x319c442438f9ab6 0x1c4c1b387d28777) (w 0x10fe31482ac883f 0x2ea230ca2f0ead 0xa34442447b862e 0x12164808d3115ce))))) (q (q (q (q (w 0x121e0d481811361 0x1d8a244cb410fc9 0x24443d4431b8636 0x1f841af8834891b) (w 0x3bc58e44d98f72 0x1ea431987ca8a67 0x34c41468ae68c77 0x1a860848dd08cff)) (q (w 0x1ae62eb82590ba1 0x20f2363c1f91315 0x1f52364c60d0c22 0x1d1e4978731077e) (w 0x22fa3acc45d17b9 0x1d2a3c3c16302c2 0x16da3c9c7e10b72 0x16ec3ee47e387ea))) (q (q (w 0x3fc3ad47f38fc2 0x19443dd481d8f6a 0x24d43df47bb8f52 0x10c2a7818c90bb) (w 0x71437c418d816a 0x71e0e387390fb6 0x1c1a1d2c2d10749 0x1d12445c6f30c9a)) (q (w 0x1dca481c7310c9a 0xe0c6158cad0b0e 0x2214611850f0a0e 0x182433f804318ce) (w 0x15121c1c0b51a7a 0x163c1f3852502de 0x153c0c6846508d2 0x113c2c58587187a)))) (q (q (q (w 0x308c6988ae7195a 0x19fc0218c67110a 0xe0c05a8d3d0c12 0x9dc5df83de82df) (w 0x22140b7837f06e6 0x34c433f804318ce 0x229a0b7cd3d016a 0x17d2067c0cf019a)) (q (w 0x6363088c671462 0x6344428c8b1825 0x11413d8872831b 0x291a022c399072e) (w 0x9de21589bf1c02 0x9ee1e283cf10a9 0x22921c1c3e91385 0x2cac3ae442b82be))) (q (q (w 0x1dce05a82ac8b17 0x371a439cb4b1459 0x242618384c116d6 0x1de61fd802f0ef1) (w 0x383a3a5c3e70e95 0x16e43e649118b82 0xcc43db492f8f9e 0xb8458243318fbe)) (q (w 0x1eac0dc86f0926b 0x1c040dc8016927b 0x206c3f8802f143e 0x1cfa3c1c7e10f06) (w 0x10a40dc75f035e 0x2da4c5c0b50602 0x22c205bc427137e 0x2f2c11d49b58372)))))) (q (q (q (q (q (w 0x251c15384bd1482 0x10c42c089510aea 0x8ee06a8caf084e 0xab2218cd871a41) (w 0x1c524e6c26b1a12 0x276e384871b0392 0x22fa4f5cb9d0f6d 0x2e824f8c1090226)) (q (w 0x93465c4a01897a 0x1d7a506c055182a 0x28863f087010372 0x2dda49ec93d0e99) (w 0x1b92517c6f50ffa 0x28bc0da81b90ffa 0x71e0e3853e945f 0x28c603f810b034d))) (q (q (w 0x17c071832b0301 0x210466540e38012 0xfb41f987c10826 0x15fc3f087df0dea) (w 0x1f9431887dd1842 0x104a195c3e70c4e 0xfcc24087c11886 0x8e42bb854707da)) (q (w 0xcac1f380810872 0x1f743ef83f50ea2 0x1f6433d86750c62 0xab2195c3e7117e) (w 0xc3c4b647d9861e 0x28ee01788418fbe 0x104a3ecc02f0fb1 0xbc1f683f31082)))) (q (q (q (w 0x1d82195c3e70656 0x1d43af47618576 0xbc41d48418e02 0x119455c483b87ce) (w 0x2fb4304866308d2 0x29060028c670622 0x20a2523cc5f07c1 0x29441b687a5121e)) (q (w 0xbc4aa851f0bde 0xfb4520816f1392 0x16dc241811106aa 0x22741f3837507ea) (w 0xfcc00180050656 0x26242498463137e 0xdb65f68c3f084a 0xdb4014802110d5))) (q (q (w 0x1f2c30388288053 0x27246c7863106db 0xfb40b7874a90d7 0x5bc1f9883a8e97) (w 0x15fc610483b87da 0x210c241895c913b 0x32b439b86dc921f 0xcac2e2890f10d6)) (q (w 0xa450b8003000a 0x272429c83f30826 0x286421346dd87da 0x10e400f8351169a) (w 0x1c82435cc210b0a 0x26263af880f1802 0x52414883ab1326 0x270c29180a50142))))) (q (q (q (q (w 0x16c4524850712a6 0x12e457880070e6e 0xac19589c9084e 0x1423a895d169a) (w 0x161c2c283e7005e 0x81c2098c2107ea 0xfb400184390472 0x286435889d07e6)) (q (w 0x2963e38a6b1029 0x1bcc103c6070e0d 0x5240528a67143a 0x292428389c30a46) (w 0x182c2fa82f10e6e 0x287c1f684270972 0x1a5c4c440a587ce 0xa44e1835506ae))) (q (q (w 0x147c24781490bde 0x29422b8ab90a4a 0x280450f832b1392 0x104c43580a10102) (w 0xf9c002800307e6 0x8e444e858514a2 0x154461083ed07ea 0xfd44e140a194a2)) (q (w 0x28415940a587ce 0x163c113423989f2 0x7c173897106aa 0x271c30b8987151a) (w 0x109c05b842f0b12 0xfb41f380051612 0x2c9c11c802907e6 0x2662113c0a10a9e)))) (q (q (q (w 0x312c50b4291803e 0xfb44e482270e96 0x104c0508cb50a9e 0x2ae2113c3f507e6) (w 0x2ff2113c22719d2 0x1e62159c2270922 0x15040b7880b0c62 0xfcc0148413014a)) (q (w 0x120c15983ed1392 0x2841f3802f044e 0x21641c342278472 0x2722159c0a1044e) (w 0x18c456383ed1262 0x284113883b0566 0x20ec5c78d8e8567 0xe1e1ab80a1044e))) (q (q (w 0xe1c2c2c1231121 0x16121c3c2b30102 0x1b746c745858102 0x89c05085851076) (w 0xace15983870102 0x8e421b822712a5 0x1d843ab43878b0a 0x161437c83870116)) (q (w 0x1fac42483e7005e 0xacc3bb80a11012 0xfcc20982270472 0x1fe4318883a870f) (w 0x8e4159880b070e 0x28411383f30826 0x1bd424585408143 0x1f6c09189ef017e)))))))) (q (q (q (q (q (q (w 0xc050832b0fc2 0x8e41f3802f000a 0x140401440a1844e 0xa611c80a1014a) (w 0x13fc431806f1779 0x27bc0d4802d0102 0xf9c3f140a18222 0x89e1b48a98817f)) (q (w 0x2ac43180df014d 0x8e66138065050a 0xac06f842f0a21 0x8e4003822f115e) (w 0x2841fa89b1044e 0x6a405f8081005a 0x286088802907ce 0x1dfc3f78819002d))) (q (q (w 0x1db400b40bf82da 0xbc05f87c90f86 0x2fe1f9841307ce 0x2fa113cd2f0eb9) (w 0x104c0388227196a 0x112c1f9854d0562 0x31c42888c2104c2 0x1400183ed0656)) (q (w 0xdc411780a10052 0xfb45008310817f 0x135405f897306aa 0x85c1178371115e) (w 0x8e61fa8111000a 0x1f6a159c06b0301 0x21243b94311968e 0x12f422b8d751bd6)))) (q (q (q (w 0x10dc01483e7005e 0x13fc08889ef1466 0x165c22b8dea86ab 0xa41f983551842) (w 0x4444f784370472 0xbb21aac4ff0b8e 0x17421b4c081011a 0x271c04682e70512)) (q (w 0x2202144c3e70c2e 0x31c442f828906d2 0xf9c22b8427085e 0x8e601483550472) (w 0x10bc5ff83691931 0xa41f385110896 0x51a11cc3550472 0xbc11c84d508be))) (q (q (w 0xcac050811107ce 0x8e61aa8003000a 0x155c2588aa50a45 0x6d405a88a31392) (w 0x36741fa83511a5a 0xf9c02183ed061e 0x26fc58585d68513 0x2d42d586e106a3)) (q (w 0x26fc35c43559a7a 0x142c05f43878dc2 0x153c5868031084e 0x228c1fa82591842) (w 0x2fe1c385a90222 0x774213851d1745 0x1764582858d0a9e 0x10de1c385a91572))))) (q (q (q (q (w 0x2fc21b85c904c1 0xd546808031070e 0xc1469e834f0696 0x2d4021828905fe) (w 0x17bc239851e817f 0x164421c8a510056 0x97c1178029089a 0x16cc3708b3684c3)) (q (w 0x4441308ab908ae 0xc146808d3d017e 0x98605a804305fe 0x34b41308cd51b39) (w 0x34ac1f3830f07ea 0xc1405f8d6b0052 0x23ca130c0b50086 0xc3c33a8d9d06ce))) (q (q (w 0xa4695857b07ce 0x2d402183051ad6 0xdc415b4289817e 0x9846108d6f0512) (w 0x340411783f30826 0x2d402182ff060a 0x78c179823884c3 0x8341f98bb105da)) (q (w 0xf9c1b4822f0222 0xfd46b7828904ae 0x340413082591842 0x10c18282ff017e) (w 0x2fcc610420d816a 0x2fc10682150052 0x35bc57d8a72845f 0x2fc6b580291a56)))) (q (q (q (w 0x10c1828d3d041a 0x28ca05fc22f016a 0x28405241238246 0x33c418380428143) (w 0x29605a80bf07da 0x34f417f86bb1bf5 0x147c292815d0086 0x11741f6816f07ce)) (q (w 0x3472052c0a5016a 0x2fe017868d0d0e 0x2152106ca3f1361 0x8be24a89b105e6) (w 0x6bc367423987ce 0x184028805a835f 0x14603e8a3908b2 0x155202dc1af117d))) (q (q (w 0x9745fc40618c46 0x16e439e41af8ae2 0x1863a1806104bb 0x9865168b5717c5) (w 0xcdc3d987ad0021 0xb1418b81ff0172 0x100c1cd83990326 0x1a241d986530f4a)) (q (w 0x47c08c86d88023 0x5840b2893a8173 0x225201ecccf007a 0x16820b2c4bd07e2) (w 0x151c1f883f71372 0x149c22a882f02ca 0xf408c80b902c6 0x4c33a867b097a)))))) (q (q (q (q (q (w 0x220c31780770c6a 0x69a05cc6290666 0x1d8a0b2c15700f6 0x1f7a05cc6290172) (w 0xf2144c6ff0592 0x18bc03b84bd108e 0xade19986350026 0x2ff2162cc6517f9)) (q (w 0x322c02a42c995f2 0xccc1fc42ed991a 0x98c21842ff871a 0x13cc2bf8c2b05fe) (w 0x1dc15b82c909fa 0xccc31a80130c5e 0xc165fb857085ff 0x4c164857f05fe))) (q (q (w 0x2b0a17fc3330c6a 0x341418f85f509ce 0xb4416682ed0c1a 0x4c2bf82c905fe) (w 0x18bc03b83330c6a 0xbfe0dc87a48593 0x35143648c670be9 0x1c1463187e505fe)) (q (w 0xb5c16882cd05aa 0x1d8c31780770666 0xac415b86290592 0xb6c13f8c6285ff) (w 0x354a1a5c3f905c2 0x35144e688fb05ca 0x19d433d866f0696 0xac415b87630666)))) (q (q (q (w 0x1dc1648413105e 0xd2e314838d0c5e 0x4c1a584bd05fd 0x18bc03b83330c6a) (w 0x316c012889085ff 0x109a1a5ca55023a 0x37c42914355969a 0x18d400984bd1276)) (q (w 0xe3431780770666 0x12f4447852286d3 0x23f40e68b1c86e3 0x44c1488d0b093e) (w 0x2e8421d84ef01d2 0x24ac0a483710db2 0x18d400984bd0a46 0x1dc31487630666))) (q (q (w 0xb2415b83690c5e 0x27343ee42b785fe 0x4c22c8db28593 0xccc31780770c6a) (w 0x220c31a801317fa 0xb2217fc333056e 0xaac006841305c2 0x19042ec89450562)) (q (w 0x13042fc85f10606 0x11e455c847d0d86 0x124433a867b0cde 0x10842128c2b1052) (w 0x18cc5fe854f12b6 0x1dc31a801305fe 0xccc15b88830c5e 0x4c4418bfd08ae))))) (w 0xaae15b83330c6a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,3691708065215589379378009461702673),(9,14362787926),(10,11946385495),(11,174242850776866923983668606799832529756174),(12,62870636630567371377090700),(14,36876591438807673852067872),(17,127008760782983),(20,16711606407),(23,1572993),(28,92369178402950),(29,954879131560116373),(30,8966158069546479771798),(32,9297978721611733532701),(33,1458299),(34,20272877118744098060168285864786772008),(35,9335169527060628766873),(36,4464575984431777832985),(37,61662153550824910076674192),(38,71636529450420747830935688),(40,114362967793803),(41,74962256091017690671734811),(42,1121528813870399654),(44,76473708761179823500034248),(45,58034195383254618657267743),(46,12953460790),(48,9150287690829002579996),(52,62871706577759590912499848),(54,61661563205473305934012554),(55,7564079388915934544008),(59,16241320050),(73,7121262966551994310710),(80,123157584338977),(82,1499259),(83,7711585796857854591121),(87,16241868914),(90,1982587),(91,1121528812595151024),(92,136347428249630),(93,282270278373146871828672757766),(94,720663361889681553),(95,70926017052769),(96,6936754982421794029713),(103,1139547611231117459),(106,16980254908),(107,7869782917070328148496773707644946),(112,136351656632426),(113,524934939482757098784515301515),(114,8523413693781327134894),(117,9335174031211086110873),(118,716156463526002742),(122,463901001410535466),(124,1139535512979595432),(128,130306356625550),(129,8892375605649107108009),(134,127008022642835),(138,72542411861104866728656910),(139,1117024658647949328),(142,8523413693779313803398),(144,9335174025161289031864),(145,118211594346631),(152,136905372737696),(154,13691846810),(156,1121528813870252205),(160,515036254982446491442940616844),(165,15100797081),(167,16241926258),(178,5903674262249538723979),(182,481917598943272974),(183,16711630971),(187,62871116281940435107168392),(197,132506722246832),(198,9335146988170093363368),(199,1135043456143466526),(200,8892344070006086434985),(201,17594266632214),(202,17594266632206),(203,17594266599438),(204,17044175241230),(205,475425196925401661345327464598),(206,1116998272919207993),(209,76473745654659174758957256),(210,544983387358937113),(215,9150666051479267647654),(227,554655171795224603424901955613),(230,1008893188151312417),(237,1139544861378568360),(238,133604354621594),(239,4243043903368260198426),(248,131953140301878),(256,6715092272221681606670),(257,549499634859982883),(258,91819019944070),(259,623965305298594712272333176848),(260,98416089710726),(261,124804368777350),(262,968379483605401633),(263,92918531571846),(264,95117554827398),(265,99515601338502),(269,15101075601),(272,9187564032779745763501),(275,6862900390552511168526),(276,959370085461631116),(277,10847144912193310744582),(278,1121523314097250473),(279,105563720744993),(281,1044962121572753543),(282,9335174030110903509197),(284,100615918420001),(285,76473524293739636361691324),(286,1035927981531660455),(287,1135043455203942416),(288,69823804902845401987997718),(289,132506252296390),(291,869295894763380881),(292,149741191130541283453327168935843458269218),(302,85769491177500),(304,1139543211977138369),(305,1121529913448865973),(307,105559626481696),(310,16711950451),(311,133605830877331),(312,123709286514833),(313,95669055742090),(314,102266125508746),(315,1085485721925001355),(316,14430150810),(317,9334903784441547784225),(318,7822212208757929246856),(319,139104529948853),(320,9335174031211085840553),(321,132503634829457),(323,123159665287320),(324,864770300876505137),(327,1135043458022514746),(328,13959880839),(335,35967941457989171128123424),(340,100067437764751),(341,132499137585207),(342,70376932425838),(343,84670314897430),(345,7564011842069356322970),(346,4243021385370123362333),(348,132506251927697),(353,1117024659453255708),(354,136905372786903),(355,139104597057693),(357,2271877479334687806636249575604240),(359,1117024661466521658),(366,15101198369),(372,7896026148918587023386),(373,15906513073),(374,9187564043223227007144),(375,15503794342),(377,15100747921),(378,16108011631),(379,614073271440088705760091176990),(381,1085494517279621265),(382,1135039057962737692),(386,8560329705972183736494),(388,1094477525801844870),(389,837769598330101906),(390,1089973376620331187),(391,105565599522880),(392,8855446067259896234016),(393,1089973376620322962),(396,47832447057951),(397,9150449851754554531870),(398,1135030263882932320),(405,963870935370252352),(408,74960485185556821339144224),(410,9150404801458388541468),(413,1035945572643561502),(414,12483256387),(415,136355683942519),(416,117570471175457090184601610),(421,8523413693779313803432),(424,1139543212715311277),(426,116561655939214),(434,4464404830053214715921),(437,9187573055923462529205),(438,623991299897157257984005759008),(439,139104932995265),(449,1008902534402867233),(452,1116994424628682904),(453,963870386419859479),(455,8264852999535111446559),(457,869296444452053127),(464,118211258736775),(466,1121528812326477993),(474,136904298438801),(475,4243016880121228550169),(477,139100234809512),(478,9298167925027515932703),(483,117659958960234),(485,63172277740117775260721295),(511,132505379938449),(514,35738154827808),(519,111611974123661),(521,1425454),(527,9150422813657874776121),(533,123707608793245),(536,76171219006821487456190641),(537,475423986523432632772171399199),(542,126458200121478),(543,576527830633791543),(545,1085494518957547689),(547,138554639982734),(548,109412682498185),(552,1022435325195247754),(553,133048558280751),(560,1135030262003933214),(563,111611974221965),(566,1067465819548213270),(567,4169256924873861890073),(570,127008022642830),(571,12214722614),(573,282270278373169389826809610246),(578,9335174031210079223976),(579,67706930294907139951525921),(580,9150593972440189042721),(582,9150449853955188408377),(586,864778000343892001),(593,123709286916241),(594,5903665253401217884300),(595,132506252378321),(596,9335174030106943537182),(597,132506654679185),(599,72544072581561033482879120),(601,14362001441),(611,106108710928407),(612,576527830432489519),(613,576523981403381807),(619,1103480874954039442),(620,9150666030035837517881),(621,138555110064257),(622,64877025181766),(623,64877024731158),(624,64877025181718),(625,64877025083414),(626,531472590289027094),(639,14430077081),(649,75264524642103368145567896),(650,136354475983000),(652,15100805265),(653,869296444452053046),(660,1121528812594897041),(662,127008761045127),(665,3578916065873425023001),(666,436881601528569878),(667,139104530211025),(669,6936809025617322516620),(670,70375254491168),(671,563003285104230429),(672,70375254392864),(673,1080972773025775758),(677,138553498493024),(679,1884387),(680,1982691),(681,64877025058838),(684,1116992773615968284),(686,1139545412141326496),(687,139104932954293),(688,391843957598208031),(689,950361788171845811),(690,4353823459647710224415),(691,35667370426252419142180911),(693,1013415479879106593),(694,61357597580962142333263914),(702,13282155690358707970088),(709,711637468521046046),(711,5132066197314019215469570044534936),(716,806192165813674015),(717,74960263297668294092652576),(718,535987736466440234),(719,1121528813870096557),(722,109407245885471),(723,436879402505281550),(726,1121528813466951794),(727,102265051373596),(731,1008911880251637793),(742,614076294640189571749867085846),(746,1085497268138811441),(749,139104530112690),(752,9335169526511208620205),(753,4464575972337149952047),(754,127007821275278),(763,1139544311555858619),(767,644062579161038879),(770,1139544311555875029),(771,4612194960923368480800),(779,132504641216647),(781,9335169527061702738093),(782,139104932561077),(783,15100747809),(786,1117019164310954048),(796,5756032695184325312527),(797,1035930181091385402),(801,12483256435),(802,1103487474238668968),(807,869298093518168209),(811,80274080784414),(812,563016481593196636),(814,9187527987483609186358),(815,563012083009683516),(825,247715023881977881),(828,4243142982560129671193),(830,623978001565707162109170073632),(831,139104933011629),(832,9150449851752139046976),(839,549505682912428097),(841,824220858578337824),(844,1035945575596540038),(845,14315123789751604543522),(846,139104530112700),(847,15089733908562725388294),(848,64986551913254707258335368),(849,117570471193471488694116358),(850,16241319991),(851,116009685147786),(852,563014832191529019),(853,4612230989720387510304),(854,138555109105784),(855,824242854582894622),(856,1261707),(857,14942313105852063088706),(859,1040455773166362759),(862,138550679920694),(863,711649014735487006),(864,118211191062552),(865,1035908187906162790),(866,1139547611231699154),(867,304924905965468774488509382595634906923144),(869,138554573062273),(870,1080944184179867760),(871,702641815480746012),(872,75264635322574957832405161),(873,224308023312483),(875,126458199982199),(876,1116972981198831736),(877,63475173277808086433841299),(879,80273610948714),(880,139104530301141),(881,136905372278929),(883,74961665777177539824697440),(886,594266230811238884687697133593),(887,16711950545),(891,576529479699882031),(897,12013748371),(902,684627416971264024),(913,936857585822449803),(917,391843406298734618),(918,139104395567261),(923,139104932987093),(928,139104530333909),(931,1135009371148263485),(932,544965794837291033),(940,1286283),(944,21269879245223013181595660981908004881),(947,14430134414),(949,819735405792378934),(951,837749804301860922),(952,1008911876761067551),(954,614076294640189578897095360544),(956,292766964282294289),(958,47833453879327),(960,436896997308817433),(961,594269252609490791014875783182),(962,1654931),(963,864778550032515136),(964,83015275634702),(966,1044962120431968425),(967,1135006073687965820),(969,8855301913587168927808),(973,127558852731046),(974,136352797999223),(975,6715331001493094449206),(976,716158662347989131),(978,562985691509030944),(979,68725986828317),(983,67078129041473),(989,1089973376619864118),(994,1532043),(1000,7674755322264263450666),(1004,864793390956265536),(1017,1080990367291924544),(1021,9335174031211018805427),(1022,132506251927705),(1025,4353724365611158724633),(1026,7711662348705671102612),(1027,1302657),(1032,127007083077774),(1037,8855148809891133005857),(1038,8486322015906839584791),(1042,8301958157414907936913),(1046,1080987066475487262),(1049,563016481592983602),(1052,292764214429425678),(1055,8264925050529462878257),(1056,8855148803294063091727),(1057,62128917184544),(1058,13557637262),(1061,4058499894839557218321),(1062,549504033309073455),(1063,112713499271313),(1064,1008885488482263073),(1065,1008911880251326497),(1066,864778000343957537),(1067,53331683188767),(1069,76171477306276165937881288),(1070,1135009372893569078),(1071,14228791499),(1072,544971293066715168),(1073,14228791441),(1074,116561857282187),(1075,139104597442769),(1076,945858186933665938),(1078,4464621008333423632416),(1079,8855301932278463569979),(1080,13959807047),(1081,123709487816849),(1082,63227757641750),(1083,136354878636151),(1084,711652309847171095),(1085,14161592462),(1086,136351656632407),(1087,136353804632183),(1088,14228701326),(1089,136354878374007),(1090,98968060395688),(1091,460561451242801847882538532878),(1092,112163609108627),(1093,1135009370343432208),(1094,123708346867854),(1095,127008022683795),(1096,118207567478919),(1097,563014832191553595),(1098,8966135548799832473746),(1099,14429708435),(1100,247715573772001294),(1101,481918149437308975),(1103,1008911879848673313),(1104,9334921783996583198860),(1106,15100805274),(1107,1139547611231568050),(1108,851266649557827642),(1109,12952387614),(1110,963850593868234838),(1112,211686776753045521),(1113,13959946379),(1114,1085497267669442729),(1115,115450868654102),(1116,123152752238688),(1117,86322065752122),(1118,1134987379708313724),(1119,864771402066083904),(1120,1008886590141939808),(1121,127008023118026),(1122,15100805273),(1123,1679514),(1124,16711950496),(1125,544999333096251417),(1126,1139543210835968173),(1127,139102516641946),(1128,15101231313),(1129,16309297367),(1130,136353804820632),(1131,76171514199764864320585902),(1132,9003105598136620908603),(1133,463901001544753174),(1134,1135043459901522039),(1135,139104529850525),(1136,963875885588340800),(1137,963870386419589150),(1138,4722659249284775665693),(1139,1135024766056366199),(1140,9150593972441799458873),(1141,1117010367815278650),(1142,1117010365936230430),(1143,1116992773750186014),(1144,133605831139506),(1146,1008889889078911009),(1147,15101141152),(1148,1117025761380720704),(1149,1116998272918937664),(1151,1089988770453708864),(1152,1139547611231699122),(1153,1135009371148738588),(1154,576525631207882811),(1155,4722659247085215539225),(1156,133605092679827),(1157,1117024664487215302),(1158,5866722220709424185450),(1159,8523035347425518428192),(1160,12281831531),(1161,138555109933185),(1162,1117015863494451230),(1163,136355549806721),(1164,1139543210836205744),(1165,70126220951338424229871793),(1166,1085494516071604359),(1167,1085494517078286505),(1168,1117015865105063990),(1169,1135039057694302232),(1170,576514084456497184),(1171,1022431475293896842),(1172,7674737343057508827270),(1173,1720459),(1174,131951999442974),(1175,131953878491194),(1177,549505682576883815),(1178,1085494517749522601),(1179,1134992875118403645),(1180,74962256293718157952106630),(1181,8966135551548611543186),(1182,7084369466307731963937),(1183,56221765929553351871422490),(1184,1117019166458519654),(1185,569517102465632846535715504184),(1187,132505111175335),(1188,13557293213),(1189,8855301933378646753310),(1190,133056343752823),(1191,8486340030308973068315),(1192,16174882992),(1194,16107552879),(1195,123152752181295),(1196,123156980162656),(1197,126456051982442),(1198,127007552815239),(1199,132506990280849),(1200,4501487472134567878682),(1201,4612167936026263920666),(1202,1135039062525976672),(1203,33249260316405307319509009),(1204,4501523500931586908186),(1205,5111783787710920978880936709324945),(1206,576527830432440367),(1207,1116998273120780461),(1208,7084382987553988771984),(1210,508942495175229454),(1211,1117015865843179616),(1212,594280737478681213076761428086),(1213,14094131339),(1214,13288718417),(1215,4612235490020338933786),(1216,4353949547791886106646),(1217,4058765613814977445902),(1218,9150548930944343949422),(1221,12550840443),(1222,455612715245090992391564951686),(1223,1116998267818156087),(1224,1085466478256726161),(1226,105560565874735),(1227,36876296263881447094837295),(1229,562982942729977882),(1230,15100756001),(1231,8523413684433464967302),(1232,4501523500931586908202),(1233,1008893738108371040),(1234,1302574),(1235,14429667475),(1236,9150404794861318774800),(1237,5313139700629523128342),(1238,6973418757844581605402),(1239,806209208243904534),(1240,1008911880251736097),(1241,8486511167094544711713),(1242,292759816382922769),(1243,460557220482111602338044436512),(1244,1116994973847191595),(1245,117269494144196338226946082),(1246,8892371091603850535057),(1247,16174973137),(1248,549504033108009025),(1249,1008911880251703329),(1250,4058747597217444741134),(1251,132504641192071),(1252,14362820694),(1253,3209999211442194341917),(1255,136904768463029),(1256,4722659249284775673885),(1257,132505379897520),(1258,517946396499173414),(1259,9335151446680280580122),(1260,1035951071812313184),(1261,8265006121922442043416),(1262,644075223075119146),(1263,4722659249284238778385),(1264,36876591447815424003498039),(1265,4169459582458711384078),(1266,136355885498548),(1267,4353683833214512390169),(1268,4464643520833666670617),(1269,1035927977571672118),(1270,136355549028458),(1272,7932964726946336424000),(1273,9150593965844059193473),(1274,16980476085),(1275,1117024659587473438),(1276,1103514963975757970),(1277,14094409915),(1278,1532033),(1279,4612194960922563051549),(1280,133605092352135),(1281,436884901741330463),(1282,391843406298734606),(1283,75264598230903135491145862),(1284,1044962122311188519),(1285,7489927593560938135594),(1286,75264524664630714949877934),(1287,968361341193633816),(1288,9150593969142727974955),(1289,486447590205251631),(1290,1044962120432033961),(1293,133056813514957),(1294,62128916791313),(1295,1080969473349263407),(1296,8855301933380123099169),(1297,14228742344),(1298,7084252354570109820987),(1299,8264852966541709492246),(1300,9187577551823958278313),(1301,810742502202146832),(1302,15101255884),(1303,72846082531392026856136735),(1304,5903674260600472608903),(1305,118211594076295),(1306,1008908577555210283),(1307,127008023068814),(1308,13959913611),(1309,864793390955888687),(1310,123709018071197),(1313,114362766712991),(1314,114362766647431),(1315,5111682261211976713559625432178824),(1316,16711950540),(1317,134702188298408),(1318,123709488152718),(1319,114905475194911),(1320,127008761110663),(1321,16309199002),(1322,127008761372838),(1324,118211594494102),(1325,6715263390866586460175),(1326,6715398548333900587023),(1327,553960348433203222),(1328,85214298890254),(1332,134706483388595),(1333,562985691509047322),(1334,123708817023121),(1336,127007620407462),(1337,16980541613),(1338,139104597057697),(1341,1085497268072095913),(1342,563012083009732682),(1343,1121528813870252208),(1344,15100805147),(1345,15101165721),(1346,9334831712004035788945),(1347,265729972281516054),(1348,711654513233231905),(1349,127008023134358),(1350,7674737343058112921744),(1352,576527830633791591),(1354,10336002195),(1355,64382089016960390979043464),(1357,1135044011469701289),(1358,139104597450957),(1359,1085494518957400233),(1360,576523981604839483),(1361,576527830231138359),(1363,1121530463137489065),(1364,576529479699906619),(1365,55616491349509745386070151),(1366,14094393501),(1367,1044962122311000233),(1368,616566985867583820107105140768),(1369,15101075609),(1370,123705595469969),(1371,1121529913046376658),(1372,13960298631),(1373,851282596369686674),(1374,8855473083357954695207),(1375,132506252296327),(1378,126458200195274),(1380,62871485144761566481203340),(1381,819754099772031030),(1382,15906521293),(1383,1089976671128141934),(1384,16309305557),(1385,100067302621214),(1386,4611978784841914384401),(1387,118211661660362),(1388,1121523315976364201),(1389,1121529913046130869),(1390,508932599234945041),(1391,1117015862554927120),(1393,111063963394187),(1394,1581102),(1395,139104933011692),(1396,7121294492848293650486),(1397,9334867740801054752921),(1398,544983389170819097),(1399,131953610055734),(1401,1135039612819472587),(1402,1135043461848514770),(1404,1121528813870227632),(1406,68727597850734),(1407,1121528813870399703),(1408,127008023118029),(1409,70427603630808318149271692),(1410,1085494517749383337),(1411,8855274911783164182555),(1412,1135044011469996236),(1417,139104597442764),(1418,1121528814205984976),(1421,126458199761035),(1422,436866758121570326),(1424,563014832325771329),(1425,576527829895405623),(1426,76473708761179823231574216),(1427,126458200195277),(1428,837768498281513018),(1429,68727396507755),(1430,1679387),(1431,139104597008541),(1432,1139547061408899277),(1433,133605831123122),(1434,819735406262214710),(1436,73450582312183234219262006),(1437,1135039612819472588),(1438,211686776753012753),(1439,91819019985034),(1441,1022385842474016842),(1442,1121529913046163637),(1444,123709018054801),(1445,123708816728209),(1446,13758939278),(1447,8264961087019841667105),(1448,963853886832238615),(1449,9298276004824792498305),(1450,9335174031206992150696),(1452,70376462573671),(1453,391848903789723673),(1455,66526963695648),(1456,576525630872313915),(1457,61661120465599488792330378),(1458,72846488431799445993488416),(1459,810742502202261534),(1460,16309215437),(1462,391830211756498961),(1463,626470506182366823995866988688),(1464,1531950),(1466,127007821717658),(1468,508942496047685664),(1469,136355683680375),(1470,13959225359),(1473,576523981604872279),(1475,8301958174457740894356),(1476,1139547611231781052),(1477,4612230989720387518496),(1478,15101255883),(1479,508942495779250208),(1480,1008893188419747873),(1484,5050916748228279694518374927654944),(1485,698105774689484831),(1487,64080005226082965445083276),(1488,118211594018951),(1490,127558852821031),(1491,136904701657289),(1492,14430150858),(1493,9298167906338033598497),(1494,14429937811),(1495,8375371309099063795754),(1497,132506990485680),(1498,1121528813870391469),(1499,1044962120432017577),(1500,569500175105554534359414202398),(1501,114907086069792),(1503,16308740243),(1504,29080310734375971270807793811272753174),(1510,5903674262249740050567),(1511,118211459817607),(1512,132504439890062),(1513,139104060137627),(1514,14094098579),(1516,265742616665235481),(1517,133055269994698),(1518,13557276811),(1519,132506252378272),(1522,1135039612752363721),(1524,1139543761732952273),(1525,14094483595),(1526,16711778457),(1528,1135039612752502985),(1530,127558852329607),(1533,138554572234864),(1534,16711868620),(1535,132504708784326),(1537,945803754194862111),(1539,4501275802401184669725),(1540,14094147731),(1541,1139547610493149365),(1542,139104932552885),(1544,810742502202245148),(1547,1121530463137374361),(1551,139104395690157),(1552,127558852468871),(1553,139104933011671),(1554,1121529911972421813),(1555,53199119357155448965939336),(1557,9335174031211086119112),(1559,9335137983717805637662),(1560,127558852821207),(1561,292759816382890001),(1563,1121523315976298665),(1564,302093037177474018723880124459),(1565,139104932995297),(1566,1139547611030192328),(1567,16242098381),(1570,9335137965575863779358),(1571,127007150432391),(1574,123708615549073),(1575,1135009371282956318),(1577,132506251952273),(1579,8892199937224012447774),(1580,9187347845151808798750),(1582,96217066496030),(1584,968360241816281229),(1585,1116991675178483832),(1587,16980025523),(1588,1117019162029252638),(1590,1121528812326559913),(1593,6936791011218813034636),(1594,265729972281516046),(1595,8892199938323725557814),(1596,15101255840),(1597,1135039612819472525),(1598,14228701199),(1599,76171477058538600523563055),(1601,1080962878159519856),(1602,6715326496793754263686),(1604,58034195162537549952704534),(1605,124806650757288),(1606,98967590600871),(1607,16711950539),(1609,134156727894231),(1610,13557522589),(1611,4612194984015327404061),(1613,9187491945495068295302),(1614,265729422391386126),(1615,136905372778721),(1618,98967590600810),(1619,517946396499173398),(1620,837769589873303595),(1622,1139547611231748280),(1623,139104395829436),(1624,1139543211104600252),(1626,15435948079),(1627,4243237584543737667631),(1628,75264524642109965081100456),(1630,517946946456313882),(1632,1008905284121591904),(1633,963870386016215063),(1635,531472589483597849),(1636,1035926881885814886),(1638,132506721845393),(1639,16309215386),(1640,391843957598109727),(1641,136903627776145),(1643,4722659249834464370713),(1644,9335174030110903369933),(1646,116006396289046),(1647,9335137963375833579550),(1648,864793391291850816),(1650,126456051982451),(1651,8855301948225745174700),(1653,4612194984015730008111),(1654,1117027412125221016),(1655,6862891410292029530143),(1658,56825306493165181198278795),(1659,13960265743),(1660,16308986003),(1661,127007552839815),(1663,16174424203),(1666,1121530463808970936),(1667,562985691509096480),(1669,8892371099851597152398),(1671,76171514199764313759711440),(1672,139103321948320),(1673,1139543762806513837),(1674,16175079584),(1675,544971292731113504),(1676,127003324899409),(1677,132506721984657),(1679,2393596696664114799487050347438107),(1683,869296444452053111),(1685,136351925100664),(1686,102265185591326),(1688,139104933011644),(1689,136904835883177),(1690,110510650540167),(1691,12483272827),(1693,15100780697),(1694,16912957563),(1696,102266796204086),(1697,1080966172666880043),(1699,138549069307934),(1700,126451824091242),(1701,1089973375009251358),(1702,138554706968699),(1703,1116994974384054330),(1704,126456320352314),(1707,711652310518341665),(1708,1035927980054863896),(1709,711654513232846881),(1710,6862837345655286128655),(1711,869293696008462448),(1712,9150548929847785488503),(1713,1117024663345487984),(1714,136905372737665),(1718,698111270704111638),(1719,126456320450662),(1720,74962367014717750265667734),(1721,1117019163908300858),(1722,136355684073591),(1723,1080990362393010288),(1725,1117024664487215319),(1726,1135009369000632363),(1728,7121285486749087408273),(1729,127008023150734),(1730,7121289975503831335057),(1731,1135039612752240809),(1733,1040455771018895529),(1734,963857189662777374),(1737,4722659249833927499793),(1738,545000433883291704),(1739,481917598876090382),(1740,1117010364996706320),(1742,102264782938136),(1743,1089994267609227360),(1744,8855148809893817745441),(1746,67706967192906584519057504),(1748,132506251952281),(1749,138553901154415),(1750,648576623611994127),(1752,8855473062466562695215),(1753,16309215434),(1755,67706708519586609397751825),(1756,1080966173405634672),(1757,123157785567328),(1759,4464621008332886638617),(1760,13758849163),(1766,118211728695450),(1768,55616380669045303061651592),(1769,1139544310817661106),(1770,56825306493165181198278796),(1772,711654509541597217),(1773,8486367051903113371681),(1774,58034269170230913495998497),(1775,614074480956177139386777296922),(1776,126456723005504),(1777,9335169526511208865992),(1781,132505379881158),(1782,126454441304094),(1783,37222521968962590327572612478661722256),(1784,133605830647955),(1785,139625333820366862),(1786,47153494035810483368894497),(1787,14094540954),(1788,4243142982560129671199),(1789,9335151485171711508636),(1791,1139547611030159514),(1793,123709018349725),(1794,1139547611097522401),(1795,1094498968694874259),(1798,85214298890262),(1799,1499182),(1800,78617229123606),(1805,103364630306956),(1811,963857191877664907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ff215bc5010025 0x18d4009888316d2 0xb2631780770666 0x130417fc1191515) (w 0x360c04580870416 0x4640b1820a86d3 0x12f401e8523023e 0x4660ea8164807b)) (q (w 0x18bc03b803d0591 0xf619986350026 0x22f43668607117d 0x12f417f893a82cb) (w 0x1dc1c6803d0592 0xccc31a80130c5e 0x1de21a8354807b 0x7561e883d50019))) (q (q (w 0xbfe3e986a9105d 0xd564dc83f70ec5 0x65c0c980730d45 0x2be1f780ae80e7) (w 0x29221b8c0ef1679 0xf3460f438794da 0x53e0a78ace886f 0x1e8a0a0c1e30281)) (q (w 0x2d40a7445388a6 0x2ffa057c0af08a6 0x9643c6414f885a 0xfec0178cd684b3) (w 0x10862108b2488a7 0x117e1f383f30f29 0x117a239c59f07c1 0x24cc392448b8b7a)))) (q (q (q (w 0x2bf4393450b89f2 0x1c7439285bf1bc6 0x144428587208a23 0x16fc46980af016a) (w 0x28b427c84f70e3a 0x23445168b010e3e 0x367415644f789e2 0x14463118b2a8a17)) (q (w 0x7da13bc42304ed 0x2d8216ac2d51486 0xecc349451d8b72 0x15561d886928a9b) (w 0x2c4a2abc02f0ee9 0xb5c666457b899e 0x16162e0871e85af 0x1e822c4c3f70e1e))) (q (q (w 0x34c405740e381c6 0x2d340338ac88b23 0xfc428545978926 0x1c6431a85890d2a) (w 0x1c6c6ab83f50e22 0x275414a83968a17 0x1fc386429585f2 0x283c29181a7097e)) (q (w 0x162413c80e28b13 0x355c4ed81590a16 0x1c6c0d483fb11ea 0x142e2e08aa881c7) (w 0x162639386870e3e 0x57466786a51142 0x1c3c1f3871100be 0x16c61f2871307d2))))) (q (q (q (q (w 0x2ff4277801b00dd 0x2efc3868a010876 0x1c9435284bd0a3e 0x6e6ac87110c52) (w 0x1c4c1f485890e1d 0xf9c2d8801b07ca 0x162647880ae80df 0x1a44392836f0e41)) (q (w 0x194c4b645b38d1a 0x6c03785b30e3e 0x1c2c1c781cd0b62 0xf941f5870f0e26) (w 0x1c541f3871b07d2 0x1c9a00dc1a901c6 0x1ec2037c6870b66 0x1c6a2d8c7b90d22))) (q (q (w 0x6ec409406f80de 0x35722d9c7630e0a 0x18e40c98197029a 0x1a4451a45c7832e) (w 0x104c508836f1a86 0xc2c06687028ba3 0x267231cc04318ce 0x1a260cc81970292)) (q (w 0x1bfa349c1f50a89 0x2fa34ac0750436 0x2f643ae40bf8d22 0x1edc0f681e10e7a) (w 0x2fc406802f07ce 0x1a961f5875c8d2f 0x2fc40686971a29 0x1ae60f98da88d2f)))) (q (q (q (w 0xbc3e686970e3e 0xf9441580bf101a 0x3bc3444697805e 0x20341f387b70d2a) (w 0x1c7c352802f017e 0x17144f6850d005e 0x1a2605f880d0d2e 0x17443e386871af9)) (q (w 0x1a241358293005e 0xbc1f288c90ba3 0x1a5468a82ce8d2b 0x9ac01783e50ba2) (w 0x1a1438046958d12 0x1a143dc46978e0e 0x1aee01783e70f7e 0x1b2666086870f1d))) (q (q (w 0x1b763b286850ebd 0xe2c381c0ef09ed 0x1ee434587bc8e1b 0x1d3a345c02f07ce) (w 0x78438986f306e2 0x32a42e881f303ea 0x9ac01783e713fa 0x174634a81a90d12)) (q (w 0x1a2640586871051 0x7cc39386830e49 0x1be234ac02f1226 0xba387c7070d0e) (w 0x2fc406406f80de 0x1ec434387be817f 0x3d438cc02f07ce 0xde41918d050d12)))))) (q (q (q (q (q (w 0xb8415889130d92 0xeea38dc02f05b6 0x1c9601782db05c2 0x332238dc5d10e36) (w 0x322c5a988d701ea 0xa4c1f3831f18ee 0xb6c17082b10ba2 0x1a0c3de474b805e)) (q (w 0x2cf407787738f7e 0x359434a818f047e 0xbc1f381a903c2 0x63c425823e8d2b) (w 0x15123bac5d10ce2 0xfac3ba86470b9e 0x292c392874b0d2a 0xb8417282db0e36))) (q (q (w 0x1a5a2e7c2b1005e 0x1b7415886711096 0xbc1c3802f07d6 0x173c2e884db0d96) (w 0x7d44258116870f 0xe7238dc02f0ce2 0x344448b405380a6 0xc8c1868d310e4b)) (q (w 0xe1c1f284110cce 0xe1e01783e70b9e 0xafc39087491069 0x7cc0fa871b022e) (w 0xfac4fb868b1a22 0x64452542bf805e 0x129c2eb85ab0b52 0x199c178860f057e)))) (q (q (q (w 0xe1c2e883e7061a 0x199a0c8c02f07ca 0xc320c8c1910646 0xf9c0c8861d1a62) (w 0x17c20c8c02f07ca 0x34415fc5a3175e 0xc3418586091712 0x19c433689170c3a)) (q (w 0x2fc01783e507ce 0x173e2d18bae8647 0x19c433682bf0cc9 0xbc1f3830b01a2) (w 0x110c46d8940857f 0x16ac0098a4b01fe 0x183c2138bb314b2 0xe1c17882bf0bd6))) (q (q (w 0xdbc48a8921017e 0x6441f585d10646 0xf9418580d10192 0x32bc633802f07ce) (w 0x6460c885d10646 0xf940c88c670619 0x279a0c8c02f07ce 0xe0403787190cde)) (q (w 0x118448982f106ae 0xafe0c8802f07d6 0x235c68285eb0aa1 0x3fc15b806e8647) (w 0xc8c34488db01de 0xbc414983e7057e 0x118438c89130d96 0xafe01783eb0322))))) (q (q (q (q (w 0x3594223885b08f9 0x1122191c0710936 0x105423f825b0702 0x1a5c0fa849d0162) (w 0xbc26d86dd00ea 0x7d468a425b80e2 0x29fc0c78075047e 0xbc12d849b0646)) (q (w 0x864568830c84b7 0x11f423285b5084e 0x242191cbf11a16 0x86400485b514da) (w 0xc4e1f3830d0626 0xc4c5688ab30a2d 0xf941f3834b0046 0xc2a189c02f07d6))) (q (q (w 0x24a42da80050432 0x15a4121821b08ca 0xf941f383230626 0x361c2ec85d707d6) (w 0xc2a189cbf1005e 0x165442d82170f0a 0xbc1f283e7089e 0x12a189c5d90626)) (q (w 0x1ff420a838909aa 0xc8e01783e703da 0xc4e6b2849b0625 0x6a40f9870d032d) (w 0x1b7435d802f07ce 0x13e42b0801283e7 0x1b740f9841506ae 0x96c18984db0d76)))) (q (q (q (w 0xe1c0c883eb057e 0xbc4149802f07ce 0x112c40284268323 0x6b40cb41f38a8a) (w 0x143400c42bf8d2e 0x1d415f40198946 0x85414580190d2e 0x3fc0f982fd07c6)) (q (w 0x1b7428184f90026 0xf941f384db0d76 0x66017840d07d6 0x30c00c85370a89) (w 0x103455d830d019a 0xc8401783e707ca 0x644017840b0322 0x17741f2830c8033))) (q (q (w 0xc8401783e70b5a 0xa3a061c0190322 0x19b45a983c1072e 0xeac17885d1005e) (w 0x7ce06181910642 0xf9c55d80d115e9 0xa2e0178d870a9e 0xafe01783e70ee5)) (q (w 0x7cc0c883e50515 0x30e0618019005e 0xc320f9c3eb031d 0xbc1f380c313fa) (w 0x32061c1910642 0x22d2145c02f05c2 0x153c2f8802f0cc2 0xa2c442849b160a))))))) (q (q (q (q (q (q (w 0xf5c55d830d01a2 0xf9c00c80c3078a 0x660c88321005e 0x164302843d19ed) (w 0x2c142a785d90b1a 0xc344f980050516 0xf141eb836f1576 0x644190802f07ce)) (q (w 0xa3436440c38032 0x1c3c17286e312be 0xbc489846100ea 0x1d424f8ade8517) (w 0xa2c1b780c3122a 0x640c88321005e 0x1f1c34687d28187 0xeac2e883968517))) (q (q (w 0xa2c33682f10322 0x64401783c506de 0x167c344428d8032 0xe346cb83e3044a) (w 0x1f52189c7191226 0x1b221c3c7c70d0e 0x8941ea86891b0e 0x27f41c38d970626)) (q (w 0xbc061828d0e32 0x6405f81910642 0x153c3688c8a8187 0xc3406886090d8a) (w 0x1b2c1e283d71576 0xc8401783e7122e 0xa341f580c2851b 0x6601781910032)))) (q (q (q (w 0x15fc46b82630aa1 0x347c1ce40c387ce 0xbe4338866f0cda 0xbc05783e5070e) (w 0x89440384610ba2 0x26fc11041918e32 0x2ccc54d860d0d92 0x244c00c802f0be6)) (q (w 0x6460c8855b0a9e 0x17440c882b101e9 0x173c2e940f58e32 0x15fc46b80c30862) (w 0xbc1f386710cda 0x64407a86888323 0x174414980bf1226 0x8fc4b3818e81eb))) (q (q (w 0x4c42e88671057e 0x3d434a802f07d6 0x20a434188268323 0x1f2c4d087b48443) (w 0x16b42ee855111ae 0x174401783e70cda 0x3d40c889fd0756 0x345407a428d8526)) (q (w 0x1d0c603818e857f 0x1a0c15f81ed03c2 0xeac2e8802f0cda 0x3d44fe828d051e) (w 0xc3603a8c9c857f 0xa3c017874503e6 0xf441ea8b5283e7 0x8846c382bf03e6))))) (q (q (q (q (w 0x6444fe828d047e 0x1a4c0174191805e 0x64607a8191095a 0xbc07a81f50d29) (w 0x1a0c64e874483e7 0x64407a825b18fe 0xfac0c783e5051e 0x644191823f005e)) (q (w 0x7cc2a284a70942 0x7cc2a284ad01ea 0x3bc389418f81ea 0x3d46b2818e8323) (w 0x7ce24d847c831f 0x3452110c5f9015d 0x3d40c782e50d2a 0x10440c540f5805e))) (q (q (w 0xba0c7c02f1a2a 0x33b453a423f84c2 0x3454559844f047e 0xbc07a836f031e) (w 0xf4c30c8666831f 0x16ac2d489f3084e 0x27ca11fc02f06de 0x19a42eb89f5050a)) (q (w 0x246a12dc02f06de 0x10b413f85d90aa2 0x16ac11f89f30b02 0xdbc1f3893504b6) (w 0x27144a0423f805e 0x1744338823f04b7 0xf9c07a836f1242 0x27ca130c18f005e)))) (q (q (q (w 0x19c412d428d93ea 0x1d41f389210ba2 0x3d41b7891515be 0xa3212dc18f005e) (w 0xa36017836f14f6 0xa2c17c8ba50691 0x30c400983e501fe 0x1544689828d0b92)) (q (w 0xf9c490866f015e 0x2b7c03a826104b6 0x3d4017836f122a 0x9844df85db031e) (w 0x245456f80750032 0x63c01780f506de 0x32dc11f894084b7 0x127c05f827f015e))) (q (q (w 0x257c1f2828b0b46 0x3d41b7818f05ca 0x13211fc25b005e 0x98403880b103d2) (w 0x16ac11f89f304be 0xb9468d895f093e 0xbc07a836f04b6 0x13601783eb031e)) (q (w 0x45a07ac91b0bb1 0x63e4fb8117861a 0x19c43dc89e30de1 0x1342e8802f07ce) (w 0x1f3c34887c6847f 0x1cfc348873884b7 0x20c4342882a84bf 0x320c3488cc084c3)))))) (q (q (q (q (q (w 0x7d40f0818e8517 0x63e0268917005e 0x1872146ca81122d 0x1a44420428f87a6) (w 0xafe41680750df2 0xbc16c82df0515 0xc364d0825a8517 0x20b40f482bf032d)) (q (w 0x6a4026802f07d6 0x7a45ec825e83d3 0x96c1f5882d01de 0x7a6026802f07ca) (w 0x7bc12f82bf18e9 0x6a40f4806f03ca 0xf9412d83eb105a 0xa820f4c04d005e))) (q (q (w 0x19c4158828b057e 0xbc1f5828f0ba2 0xedc03741ef809a 0x7bc20a83570702) (w 0xf9412d80af03d2 0x13401783eb105a 0x24042e78b8880df 0x1744338866d00de)) (q (w 0x11b4524406f8032 0xe2c00986690cde 0xbc1f383eb09f2 0x286a037c06f0a1a) (w 0x1424309842709f2 0x2fc69886690cce 0x297411f406f80de 0x2fe149802f07ce)))) (q (q (q (w 0x1bc43dc85d115b9 0xf9c02685b10436 0x1d320f4c06f005e 0x1bc0f481ef87d6) (w 0x2322037c02f07ce 0x86c05f874d03c2 0xbc02683e70b62 0xbc206806e817f)) (q (w 0x18245148b5483d3 0x7a4464423f9202 0x19b411f80af061a 0xeac02680190ba2) (w 0x1bc1e283d307ae 0xb0a00cc0bf005e 0x1c92037c271022e 0xb0a05fc019009a))) (q (q (w 0xbc05f81ed031e 0x1344fe82cf122e 0x103403740bf8032 0xfac4fb80bf07b2) (w 0xb3c48b8741005e 0x6402680af13fa 0x1744336805280df 0x1a2c03782cf05f2)) (q (w 0xe72029c04d0032 0x14c4fb81e1051a 0xbe448b85d10cda 0x1bc01783e5059e) (w 0x14e02680190d16 0x279417583290829 0xbc1ec86670cd2 0x177402989170a8a))))) (q (q (q (q (w 0x1be026801900de 0x245c03781ed00a5 0x66026802f0032 0x20dc58389630f9d) (w 0x2f643ea4053830e 0x14e02986850e4e 0x1aea037c1b306e1 0x1b741f2826100a6)) (q (w 0xed417e802f07d6 0x6402686cb09b6 0x6436584db0a1a 0x1bc4914053809a) (w 0x1b7402986970a1a 0x136c35d86cb07d6 0x66017804d0032 0x2ba026c3d91a21))) (q (q (w 0x1c0c5a84053914e 0xbc00c8ae480df 0xab2017c9850033 0xc2405a40bf8032) (w 0x1600480050086 0x2aa208bc1ed0855 0x162c3af418f8032 0x192c39341e98eca)) (q (w 0x192c410423f8e3e 0x97e1d2841284b7 0x12a071c0e30e29 0xc9c192818508d6) (w 0x1ba40da86e48097 0x72c0dc870a84c3 0xd64022426184c2 0x14fa022c24b05f2)))) (q (q (q (w 0x2ea4431424b8362 0x1f4001869908fa 0x11745d4428b88ba 0xa3e431847c851b) (w 0x2412156c0191545 0x6421f42bf8032 0xb3e25e80ae8587 0x2ba175c301015d)) (q (w 0x183405742fd8606 0xc0e30880ae8603 0x2ba186c5f3015d 0x17d405743138be2) (w 0xc2618480ae8647 0x2ba193c5dd0aa1 0x17bc05743718bd6 0xede2f480ae870f))) (q (q (w 0x10021e0c019080d 0x642a043c58032 0xf8e00c853c87af 0x2ba200c609015d) (w 0x6431e44078c1e 0x104600c863e8817 0x2ba21fc4b7015d 0x177426244438972)) (q (w 0x112626180ae888f 0x2ba227c4c1015d 0x6432d44618bda 0x128630580ae88db) (w 0x100a183c307015d 0x177447f44038032 0x12de2ee88f8894f 0x2ba25cc5dd13f1)))))))) (q (q (q (q (q (q (q (w 0x2b9c05744bd94a6 0x130e00c8b228983 0x2ba262c741015d 0x1b8405744db8c0a) (w 0x14fe61180ae8a7b 0x2f6a2a0c8d9015d 0x6455045518bba 0x163656880ae8b17)) (q (w 0x2ba2cac5f7015d 0x24ec05745ad977e 0x16d65a280ae8b63 0x277a0eec1dd015d) (w 0x2ce405745c98032 0x174600c8b588b9f 0x2e0a2f4c901015d 0x645b045eb8032))) (q (q (w 0x17be64980ae8bdb 0x2ba2f8c5dd0c35 0x309405745f3995a 0x17de44a80ae8beb) (w 0x11a2fccccf015d 0x2b6c05740478bba 0x18262ee8c3e8c0b 0x132a305ccf9015d)) (q (w 0x6417b44cb8032 0x183600c8d9285ef 0x253219fc5dd067d 0x64548460f8bba) (w 0x184e2ee8d748c23 0x25e230ccd71015d 0x17746a6461b8032 0x18fe2ee8d128c7b)))) (q (q (q (w 0x367a2c7c58f015d 0x381c057465b8bba 0x9be13780ae8cc3 0x2cc2332cdd3015d) (w 0x17746a5466d8bba 0x19c62ee8be88cdf 0x2dea341cdf1015d 0x36cc05746858bba)) (q (w 0x1a2600c8bc08d0f 0x241a00bc019002d 0x1b14057468b8032 0x1a4661580ae8d1b) (w 0x2392349ca07015d 0x1fec05746958032 0xa0614080ae8d2f 0x249235dc01913a1))) (q (q (w 0x98c05746c58032 0x1b2653480ae84c7 0x2ba365c0190ded 0x25ac057436b86d6) (w 0x15762ee855c8da3 0x2ba05ac5dd0169 0x176c05740eb81d6 0x1b7655b80ae8bb7)) (q (w 0x2ba33fc67f015d 0x2d5405740cf819e 0x9fe13f80ae8dc3 0x2ba37bc8df015d) (w 0x17743dd4485890a 0x1c0e00c896c8bbb 0x2ba373c0190dcd 0x634057470d9212))))) (q (q (q (q (w 0xcc600c8330831b 0x2ba11dc23b015d 0x643b0469d8d3a 0xda61b480ae8e1f) (w 0x2ba264c0190991 0x14dc057471995ea 0x2be50080ae8a6f 0x142a28ec0190a39)) (q (w 0x26a437a40198032 0x1c6e43787ce8a17 0x2fa392c1e302f9 0x18ac05f47418c46) (w 0x1d2e05a80be8e93 0x2fa3b0c35d0805 0x36c0c147738d0a 0x1dd62e0841281b7))) (q (q (w 0x18161b5854f0c09 0x2fa3c6c07112f9 0x18b405f479585ea 0x1cf40d8875c8f33) (w 0x1eee4aa80be8f47 0x3061ec80c10a35 0x2bf23b9c4770ee5 0x1fe63de87e388ee)) (q (w 0x11a42328ad71599 0x33923fdcbfd0cd2 0x11943dc884d1186 0x2fa402c5a908d2) (w 0x1904119880799ca 0xf3456588050cc6 0x1dac1f287ab0ff6 0x104c23b8bad1b82)))) (q (q (q (w 0xfbc5fe80b5181a 0x1c443d881c30082 0x106397850109f2 0x10434284770e95) (w 0x1bc453687aa8083 0x27020dfc1bf0382 0x70e2ee84770d0a 0x30c2119c4771381)) (q (w 0x230a3fdc6630c82 0x33943fd846908ca 0x70c19385dd0466 0x6fc20141c38082) (w 0x13e427d84f7033a 0xec41fd81c30f62 0x1efc02087a90e5e 0x6740e48402837f))) (q (q (w 0x28b45fe84ff0f62 0x1ea439783b107f6 0x1e9c39741c38082 0x1fe2119c1c3037e) (w 0x6fc11987b109f2 0x17743b941bf8386 0x11dc15f41c38082 0x392020c0410f52)) (q (w 0xc9c672823387d2 0x70c27981bf0f56 0x17ac3db40418082 0x106020801308ee) (w 0x6fe3a683eb0f55 0x15420e1c2f30de1 0x1d3227bc51f099a 0x17420a45518326)))))) (q (q (q (q (q (w 0x2db40a48df68bbb 0x138425883b50de2 0x4c66187110c5a 0x1ef427c8a490a1a) (w 0x1dce3a680410fc6 0x6a43d5855d058d 0x148c0a4819316b6 0x4c6618aed0962)) (q (w 0x9b43de87110e9a 0xb1e02087730f7e 0x15140f6868f0f55 0x1a143de84770ce2) (w 0x1efc163826d016a 0x11a136c0410ee6 0x1efc136850d03ce 0x2292136c0410ee6))) (q (q (w 0x104163c1d702b2 0x27fc397426d84da 0x6dc0e781be8ce3 0x70e0e187b08ee7) (w 0x70a3f1c1c9038a 0x1eac0f781b1035a 0x17c07647e38fc6 0x309a3fcc1a70156)) (q (w 0x24c09f80d9166a 0x17741bb80c10a36 0x6a45a787ab07b2 0x12943b540c185e6) (w 0x26403d807f0f3e 0x26409b81a68133 0x1fec0b980d48ff7 0x2b2c12a81468ff7)))) (q (q (q (w 0x1e841ed83dd01da 0x26405487fb030a 0x69c0ba80d48ff7 0x2643fd805f01da) (w 0x199c12a86448133 0x5c40ba80ed028e 0x2c405587f900be 0x20e041809907d6)) (q (w 0x1e7c5428aeb1595 0x304041802d0066 0x1f8c39740838352 0x6ac0df40838106) (w 0x20c388872f0382 0x73c16387b08133 0x20c38883eb0f56 0x1343d540c18132))) (q (q (w 0x1d340db81b50f62 0x20c38880990182 0x50c5c3404d8352 0x1c443d885dd1506) (w 0x24f40d981bb07b2 0x13437881a90e9a 0x252204cc3eb0107 0x1c442a2850510be)) (q (w 0x1eac0e881cb0f62 0x1bc40d480830132 0x7140df4083809a 0x1bc4041872f035a) (w 0x70c388404d809a 0x1d340d581b1035a 0x1c42041c72f07d6 0x71437881c105e6))))) (q (q (q (q (w 0x20c3d581c90f62 0x1743d540838e5e 0x6a40a380ed169e 0x1fe45a787aa80bb) (w 0x17406e81710126 0x2c4033805f1506 0x17604181a90156 0x1dac3d58a31169d)) (q (w 0x5e40b880d9082a 0x266041805f0352 0x1eac20a81750a45 0x3b42138b4f099a) (w 0x6a404c81470896 0x28c041805f08d6 0x24a060c46b1506 0x1e84076417187a2))) (q (q (w 0x29c0b887ab169e 0x5c604181a9028e 0x6ae14283f107c1 0x56404181a90301) (w 0x24c3d58b4f0356 0x2a455a817101ba 0x1340d4805d0182 0x1fc3b5405d8106)) (q (w 0x37c431407b80f6 0x1daa0b8c08300ff 0x51c02780c7003e 0x6a4060817102fa) (w 0x2a0a060c05d0106 0x32c5ea4171904a 0x6a40a3801f0ed6 0x13c0be41ab80ba)))) (q (q (q (w 0x20c0d481ab00be 0x2ad45a741ab80ba 0x20c04987ab0387 0x19c5418098838b) (w 0x30404181a90166 0x3740e240998356 0x36403d80990106 0x176041805d0356)) (q (w 0x6a41be8ae90309 0x339a04cc1430106 0x30605480ab07fe 0x30403d81550e49) (w 0x1eac4b78b4f07ee 0x140427f80670132 0x20c0d484fb09ea 0x291a0d5c05d0286))) (q (q (w 0x69c6ea83cb064a 0x50c09e83f102aa 0x20c02681a90386 0x2b2a09ec7ab00ba) (w 0x2cc0c28255064a 0x6a41da84a312de 0x29a0e1c4250106 0x2a405580c1050a)) (q (w 0x70c5a783f700f6 0x20c0d48425027a 0x29e3d5805d0286 0xfc4060c85d017d) (w 0x2a0c5f68b4f10fe 0x11dc02680a7027b 0x4f2053c7ab0356 0x1343d580a700ce))))))) (q (q (q (q (q (q (w 0x29e0d584770106 0x29c28d80650131 0x109a02ec05d0106 0x6a40bd80df0566) (w 0x129403d40998106 0x26457487ab169e 0x5f203dc0830352 0x6a403d8acb01ba)) (q (w 0x51420a407b8106 0x1e7c5a787ab15d2 0xd404181a900f6 0x25404d8033005a) (w 0xd60418ab500ba 0x69a03dcab50105 0x1eac5a7879f0276 0xb404181a915d2))) (q (q (w 0x1ec01a805d0066 0x4cc67a80ec8133 0x20c0d4879f034e 0x26401a805d005a) (w 0x4fc0498414806b 0x24e04181a901ba 0x19404f851b0829 0x2d3c3d58093030a)) (q (w 0x17403d8099006a 0x1ec201ac0830352 0xfac3a681bb1566 0x1ec202ec0350de2) (w 0x1743d581d1118a 0xd601a86f10352 0x1eac0da82c70e99 0x17604180350e22)))) (q (q (q (w 0x20c43983b5005d 0x45c42e407b88ee 0x20c026805d00f6 0x6cc0e581be80bb) (w 0xd4388805d0de2 0x1743b987b080bb 0x2fa01ac0350e22 0x1334556405d8dae)) (q (w 0x224c3df407b8946 0x20e3d487b908ee 0xeac1ec85570f55 0x128c03d80830d3a) (w 0x21fc55a8035095a 0x15141368873076a 0x23dc676407b83d6 0x24e0f683d90cce))) (q (q (w 0x1eac04cc6390d1d 0x24e06087bd0126 0x10ac0eb8aed0e99 0x4c0498aad0962) (w 0x3252049c7110f7a 0x341c3df409b971a 0x67404c87a9006a 0x31e204cc7bd0f56)) (q (w 0x26c04c80a783da 0x1c3c3c840938126 0x1ecc227876b011a 0x26601a87ad0ed2) (w 0x116404c878909dd 0x1c451e88c30e9a 0x28b42788d83091e 0x1a143ce80a70f56))))) (q (q (q (q (w 0x11dc049887f1106 0x1ee03d86f1006a 0x64a049cad30f21 0x13e4524838b165a) (w 0xb1c3a680350a1a 0x26e3778e028133 0x26403dcd3b00f5 0x220c27c86d68133)) (q (w 0x199c1cf830a8183 0xaac6a740ed98ce 0x16ac29e8350822f 0x4ee0b780be8267) (w 0x32f209ec6410ba5 0xa1409e41a78292 0x4f62d5866914e6 0x6a40e48d150f8d))) (q (q (w 0x1f04398848d0806 0xd7c14a83c48357 0xbe41cb84131372 0xfdc62241bf816a) (w 0xa142018ca70312 0x4f42f883ab197a 0x5341aa41c38266 0x6fc0e1835f066a)) (q (w 0xeac1998cbd072e 0x4f42f883dd079a 0x6fe09982f9016a 0x104c1fb82b51889) (w 0x6fc39987df1136 0xf741d5863f05f2 0x4cc09e85f1050a 0xeac31f83330356)))) (q (q (q (w 0x4f42f883dd079a 0x32d405f413d8266 0x1cc40e487c68357 0xd7c65341bf8f82) (w 0x7162bc84108387 0xf020e5c775017d 0xfdc6ed42858562 0xa560d48d151016)) (q (w 0x141c5f689bf1231 0xd7c1ae88270e3a 0xa561fd82948567 0xb1e2d484910bad) (w 0x1ed21a8c4830d89 0x250a159c2b307e6 0xe946648c0d07ee 0x1ed409e83d70906))) (q (q (w 0x202c159868d07e6 0x2ff405b8a49099a 0x1dd414a854f058e 0xeac20240b79042) (w 0x1ed460585cb0cd6 0x1854158829506ba 0x2dc16682d11992 0x1dd417a836f0fba)) (q (w 0xac414a83c11042 0xbd41b787dd016e 0x2c9a05bc8210eea 0x141c5f68501137e) (w 0x2de17a80b70e3a 0xa5646081bb001d 0xab2159c4c90ebd 0xfa420982c78b7a)))))) (q (q (q (q (q (w 0x1c82166c65b101e 0xfd401a43558992 0xe966ad8756872f 0xb321dac0b50559) (w 0xf941f3804d0362 0xf1632882c6859b 0xb34398873f15ca 0x1361f283e7009a)) (q (w 0x16c4166c6830bf1 0xf861678a328797 0xf84074811f0aa1 0xb3c2918149006a) (w 0x11142698a2287c3 0x31c06684ef0646 0x148c02b83e10ed6 0x1daa02bc2cf0d0e))) (q (q (w 0x10455c87590f0a 0x2ff4009404188ae 0x11dc05f862d0d0a 0x120c02083e1816a) (w 0x9b43d8803507ae 0x11ae2418b008083 0x22fa247c5fd0815 0xc40a344a39bea)) (q (w 0x12962dc80be8063 0x12b639085b90e3d 0x134e0b081630edd 0x13c63a38a250fcd) (w 0x2302282c5bf017d 0x16dc03e851b9bba 0xfb4443875c8a7b 0xf9c3a886e90576)))) (q (q (q (w 0x155e3ba875c8aa3 0x317420980710aa2 0x170c05f45518196 0x12c407484e08af3) (w 0x172e19d87550b63 0x49c01488ed09c1 0x32c3aa84b101d2 0x120432b8550824f)) (q (w 0x3a422e84e50852 0x1abc3aa80cb0962 0x1de43744551824e 0x1d5c6ec83f30826) (w 0x1d443ac87290762 0x1abc1f6874f07ce 0x1f42f245d3824e 0x1abc2e584430ba6))) (q (q (w 0x326c2a88d8d024e 0x49c088855111da 0x21946f5407d8196 0x13a403e412784ee) (w 0x9de45c880a80fb 0x1f3c3e5862b0991 0x65c2668c7c8aa3 0x109a2e5c07d01d2)) (q (w 0x2d341938a710886 0xa4600f85770522 0x2154130849d1691 0x2ad400745d39386) (w 0x174c088805b1182 0xcac2e581bd0372 0x13a403e83e70196 0x231429e848080b7))))) (q (q (q (q (w 0x6a400183e708ba 0x3a470884808223 0x32c03e8e270222 0x16e02d845d09d2) (w 0x5240ae822f0325 0x44622e83e70a4a 0x120620987751b59 0x44603e80e90221)) (q (w 0x1f8229ecddf11d5 0x358427245cb837a 0x844456820f0ba7 0x1cdc22345dd8426) (w 0x84410781650dc2 0x15421e45fd8426 0xfcc3b784130bfa 0x23040de85dd07da))) (q (q (w 0xcac21483e70962 0x4443538c9b0416 0x1f402d84ed004e 0x84c2e980e90196) (w 0x44410788ad0422 0x16c21484ed004e 0x16e06584b101d2 0x2fa03ec9ab0eb9)) (q (w 0x34f405f41119a8e 0x99e13387da8423 0x10f627887470f81 0x16c36b85b10025) (w 0x4ac01380250522 0x2d8a012c05b0196 0x7940be405b9c1a 0xa4614a86be83cb)))) (q (q (q (w 0xa563a781b70e25 0x1b0c3b7854913c1 0x1c0c37f44ed8dbe 0x96274802489e3) (w 0x26bc02145b187ea 0x22c013887a8ba7 0x9406584e90252 0x17b43b740278b62)) (q (w 0xfdc36f877507e2 0x1174065876b0c6a 0x9c08780130216 0x1492013c5b1004a) (w 0x9601380250342 0x10c69e8c670615 0x32e17b8750804f 0x42e27584f51101))) (q (q (w 0x57427f806303c9 0xc092812b026e 0x5740bd406387ce 0x4964c58d3c821f) (w 0x203a094c2ab017d 0x130c0094137894a 0x6861fb877482f7 0x265a17bca7d0fed)) (q (w 0x107420c84130eea 0x154a274c7c3067a 0x13a2275c75301fe 0x40a2a9c3e507d2) (w 0x160c46789bf16ea 0x4f444283a7073e 0x192c021898b0fee 0x13743f445b1867a))))))))) (q (q (q (q (q (q (q (q (w 0x1fd416287e889bb 0x2fc2eec6290c6a 0x16c61f787750b62 0x13ac2d883f709d1) (w 0x124458044eb8bba 0x1c441c45dd89fe 0x1fa42ee87170bfb 0x18fe2a987d709d6)) (q (w 0x5240a68b630e69 0x135424f8b1d03f6 0x22045a6847f17d6 0x10d43f5863f0ece) (w 0x1c5c0da80ef030e 0x1f0c27587e90bba 0x154e2a987d70b62 0x10d42a98b8d0485))) (q (q (w 0x1d4a275c4eb0fd2 0x16c427484eb07ee 0x154e0ad817e89d7 0x1e5a275c4eb0fdd) (w 0xfbc19e45b18ace 0x1fb43198505067b 0x16fc2d887ef09d6 0x13ac3f686330fde)) (q (w 0x1372275c41d082e 0x3a420d84170c32 0xd7c17884eb068a 0x1fd220dc7d70c6e) (w 0x2d433a841b0d2e 0x1fb220dc4eb0086 0x107420b841b0ace 0x19d427587f10b7a)))) (q (q (q (w 0x2fc20bc64b0fee 0x106e27587f10b7a 0x1fc420e841914f9 0x16443fb44dd89d6) (w 0x106c31487f509ba 0x139c50a85f289bb 0xe7c37080530b0e 0xbdc1e6c3cd0792)) (q (w 0x1fb43fa87e909ba 0x106c31986290c6a 0x13ac3f8841d0832 0x1fc42de8417055a) (w 0xf943cb87ef09d6 0xbdc27487ee85ef 0x1fba19ec33d05ef 0x13ac3f8833d094a))) (q (q (w 0x105e6428522867b 0x2a2c5fe85010742 0x1fb417b833307ee 0xb3c31487f50c66) (w 0xcf431786350fd2 0xbdc1f987ac85ef 0x1eb41f684e8867b 0xbde3f7833d05ee)) (q (w 0x135a19ec4351499 0x6060c0818303ce 0x5ae292878502d5 0x11ea0c1c3e50fc1) (w 0x28141a48cd1007e 0x1d421d0c2f70e56 0x98438a86f50366 0x163c69985f28367))))) (q (q (q (q (w 0x10d43be801284c3 0x46c08644198852 0x7060e086ba8237 0x106e14987751061) (w 0x82220ec6290ba5 0x13bc066843b12f6 0x11ee02182cf0bf2 0x1eba26bc2990781)) (q (w 0x1d7a26ec29312aa 0x1c840da84e787e2 0x13ae4a7819489d3 0x173c2c4826f1159) (w 0x198410445058612 0x14144e480570b12 0x1416318862b0c66 0x1b322b3c5011af5))) (q (q (w 0x100a2c7c16702d2 0x20022d8c7e10e36 0x10c4b045dd8e56 0x1f3c06681491056) (w 0x104c0ad81670e36 0x18fe14c84048c33 0x9ba320c0a5017d 0x36e405f46458a9e)) (q (w 0x59c322862b05ea 0xbd415646459046 0x1ee40b38db90ca3 0x153c2c4465b8c8a) (w 0x5242ee80cd0cc3 0x19143dc81610ebe 0xbcc38045dd8cb6 0x36840d881ad101e)))) (q (q (q (w 0x17740d6c73f0ebe 0x20022eec16102b6 0x5240c980ff111e 0x5840ad81ad0ebe) (w 0x17762ee83e70f72 0x64c2d883370731 0x1ee4021871b0f9e 0x5242ee861907e6)) (q (w 0x6b43af8167019a 0x148a066c16102b6 0x59e06681618892 0x59c31689a71001) (w 0x6f40c14337819a 0xcdc3dd41838ebe 0x208a2d8c1671b72 0x2acc40745738ae6))) (q (q (w 0x20045028a210376 0x1c041fb875f097e 0x17746f987208bbb 0xfdc3af80ff0e02) (w 0xbd22eec4bf1002 0x12ec2ee80850bca 0xd242268a088bbb 0x115c213842d08fe)) (q (w 0x1c419382f50a4a 0x12ec0b383370bba 0x3341fb875f01fe 0x15ca2eec4bf1002) (w 0x11fc2a4821d089a 0x139421485e70692 0x2004258833701fe 0x20ac1fb875f097e)))))) (q (q (q (q (q (w 0x59c19380d10086 0x12ec22b842703e2 0xbe41f787ce81a3 0x3441f987b9089b) (w 0x334292816700e2 0x33406885248a93 0x344226816681a3 0x177405f40d183e2)) (q (w 0xcdc3e78db905f2 0x59e1f987b902ce 0x59c50283e51441 0x34404283f30f72) (w 0x20041fb875f0a92 0xf943c140d1897e 0x104c3af884112aa 0x13920b3c3f101a2))) (q (q (w 0x12c407f819716fa 0x13a40b8880e83e3 0x1d7c0f88183035a 0x218c1f287e107e2) (w 0x31425d8337019a 0xfb43dc84bf1002 0x3442d840c582ce 0x3160668523018a)) (q (w 0x70205ec1d90179 0xecc22940cd86ba 0xbdc34f40d18f9e 0x5c617b86b282cf) (w 0xd02000c2f70001 0xbdc351418385ee 0x2ee17b80ba8383 0x1c3a00bc2f7002d)))) (q (q (q (w 0xbdc03941d985ee 0x1c840898a3280e7 0x5240af873f0ce6 0xb3c1f687b90bf2) (w 0x117429341f189ce 0xb3c0f8858f0d9a 0x22436641f1818a 0xa0e1f7828285ef)) (q (w 0x18a19bc187071d 0xccc08b40638012 0xcde19b83a4822f 0x1d2211cc1870471) (w 0x189c66343418b7e 0xe9631a8348871f 0x12a218c4310a9d 0xdbc061404b8432))) (q (q (w 0x866477894a8187 0x652226c2c909d9 0x218c51c44e78c7e 0x5243af88b10e02) (w 0x1bf2274c3f30826 0x1cec1458db10b92 0x5741f387cb0fba 0x104a145c3f30826)) (q (w 0x19a43a344ed96f2 0x1f6a276c4ed0756 0x234427686f5143a 0xa2c23e81010bca) (w 0x13c4e4845d0c62 0x5741f3822f09d2 0xfcc1f683f50886 0x13a42de80bf059e))))) (q (q (q (q (w 0x110c0ae83e7045e 0x2941f9841307ea 0xa2c4df847c8517 0xa2e221845d009e) (w 0x65420283910541 0x57414588688723 0x241f683f50d62 0x272457f87d28517)) (q (w 0x2c82274c62d0c46 0xf9c3e0828b0eea 0xfcc3ea87cd09d2 0x72a274c28b064e) (w 0x2b52276c0a507e6 0xf9c3ef81f310a2 0x21c306875c8a4f 0x20c43ef83b30a4e))) (q (q (w 0x104c67f83e709da 0x21e274845d07e6 0x21c38386cb0dfd 0x21e1f9841319fe) (w 0x10d409384cd17d5 0x21c31689c8824f 0x21e14581270f8a 0x12562db8a2f0929)) (q (w 0x2fc274ccb51c1d 0x149e04380a509db 0x253c04489b50825 0x1174459847d0eb6) (w 0x126c0e3880a8a93 0x1d6439d85490906 0x18ac3ee86fd1052 0x33fc14583e70a4e)))) (q (q (q (w 0x1012043c3ed010e 0x35da0e3c3e7143e 0x18ac4e48a3706da 0x1eec027845d0c5a) (w 0x104c043828b014a 0x122c449436d87e6 0x129c51b87dc8917 0x1f043f3848b0c56)) (q (w 0xa2c22e836d0fc2 0x8bc02783e7010e 0x1d6435883e702c6 0x71c188408787da) (w 0x218c46886690756 0x83451c8101137e 0xf9c22e851f096a 0x574209808707ea))) (q (q (w 0xa2c27b86b1009e 0x184c05f408788ba 0x21e1f98086838f 0x2fc17a828d137d) (w 0xfbc23e8ce50c86 0x22422e8a37010e 0x8342a783ca841b 0x22422e8a3707de)) (q (w 0x330c0c9420d810e 0x1cac577428b8d8e 0x18b44a5862d017e 0x2344013851f0886) (w 0x4c23e800903e6 0x1174044820d010e 0xfa411781690292 0x2bba146c15d02c6))))))) (q (q (q (q (q (q (w 0x52405f892f12d2 0x5a40ae843d02de 0xdb6221892a8623 0x4c1b6862d0621) (w 0xfbe471894a8623 0x122e3dc867d0f55 0xc4443183ef0e56 0x834043801308fa)) (q (w 0x8bc0a4845d0112 0x5a40ae816f02c6 0x13dc1b6431187d2 0x83423e8311137e) (w 0x1302188c45d0112 0x68c61e84690c12 0x11f442283110a3e 0x68e106845d0112))) (q (q (w 0x8544b780370515 0x27d4334821907be 0x11f4422810110c6 0x15ea01bc0270256) (w 0x289a01bc037084a 0x85c4c6838b07ae 0x13443338dfb064a 0x33fc4df81f9099e)) (q (w 0x11f4241851f006e 0x5a40a4845d0112 0x8bc00180090256 0xa340ae816307d2) (w 0xde043820d0346 0x1cbc3df824b0f61 0x12c4065887d0aca 0x68c01b843d0a3e)))) (q (q (q (w 0x120c5718429051a 0x4c22e808908fa 0x8bc0b48087041a 0xde0ae816307d2) (w 0x2bba044c0ff1301 0x14920d1c92d01fe 0x20ba01bc45d006e 0x1edc3ef87cd0d56)) (q (w 0x6ec18e41f99062 0x2a22106c88b189e 0x1b2c3ae424b9566 0xa363b288e30517) (w 0x11f434c8ba9137d 0x1ac4027845d0006 0x3fc52e81948007 0x33941e586d68623))) (q (q (w 0x1ee428e87a8864b 0x64c07f83df8f6e 0xc0a483cb0026 0x1ac40b4854f064a) (w 0xeac33443ef810e 0x284c1cd87bf0b46 0x1edc654893f0f52 0x190c0ae814913d6)) (q (w 0x104c04386b102d2 0xfbc32182ad006e 0x5a401b8413196a 0x34b405f439b8d62) (w 0x153c1928cb507df 0x153c1e58b1a88d3 0x12d604386b102d2 0x6b425a8643058d))))) (q (q (q (q (w 0xc234839b006a 0x57401b8413010e 0xe358816302d2 0x117467f81f31721) (w 0x1ac40b1804f02ba 0xe6e32182ac858f 0xb1c0d685bd02d2 0xdc209815d02c6)) (q (w 0x6b604386b1006a 0x5745c8836d0bc9 0xc3588163009e 0xb1c24e824a858f) (w 0x11f40b1815d045e 0x6b422e86b1009e 0x1d746968702835b 0x104c04388e30497))) (q (q (w 0x28dc0b18169006e 0x1174358804f0006 0x17941888192858f 0x28dc0098149006e) (w 0x1ac4027845d0006 0xdb416381ad010e 0x32a44eb87a88623 0x2428f84b90e56)) (q (w 0x6b40a480370826 0xc51b8013058e 0x190c043804f08ba 0x2635881690622) (w 0x1cbc3d4897f0f7d 0x2439584131952 0x5740a480370c86 0xc4416381ad02d2)))) (q (q (q (w 0x11740018a370026 0xe04386b1009e 0xd12004ccb50825 0xde1af840b0bbe) (w 0x2fa027cdab017d 0x2ad4390408790ee 0x28840de81b5101e 0x5a63f0875f1036)) (q (w 0x4b429c83f70705 0xb1e1f58556835b 0x4b444f81b7035a 0x6b629c81ad0eea) (w 0x1bfa163c3e9058d 0xfa43ba82c70376 0xc461fb85b6858f 0xb1c18887750dfd))) (q (q (w 0x6843ef43118a72 0xb1c2db831103a2 0x172c3af41a18a72 0x1f040de874e8623) (w 0x1d940de87e686db 0xfde17c89e88707 0x1d3a205c2e31609 0x6b405f445d99de)) (q (w 0x11a41f28d2c88d3 0xf9c01a81b70172 0x12d662780be88d3 0x2ca234c3eb08d1) (w 0xb646698bcf0072 0x7341bf8c5900ca 0xc9c2bb40398352 0x87411289b3086a)))))) (q (q (q (q (q (w 0x275409783488973 0x4be25c82f90c5e 0xc8a25cc2c9017d 0x12e217ec2fd0602) (w 0x2cc58182510f36 0x113c17e8b6705be 0x124c03385970cae 0x91c455812f17fa)) (q (w 0xf940b782950072 0xd40d481cd1ab6 0x6dc0d6853907ce 0x11b201cc3eb08d2) (w 0x4be2c386470bf6 0x6de03284f3173d 0x9461f38389048d 0xbf6194831f0645))) (q (q (w 0x6e01c85390035 0xbf201cc0b9017d 0x10544ac83b5059e 0x9461288cc107a2) (w 0xde420481b71981 0x10541238da4836f 0xfa40d48251036e 0x6de1f380350036)) (q (w 0xf9c1f28dbb0dcd 0x1b9a128c37f12b2 0x4bc4ec42fd87ce 0xf9c54d89650e06) (w 0x20340d484150756 0x36ec1ec86e7102a 0x25641288d81082a 0x104c00d83e70352)))) (q (q (q (w 0x4be43981b707d2 0x25dc4068dbb0e05 0x16742a3834a836f 0x20344b2826b0e06) (w 0x98c2c884fd0b26 0xf4420983e702de 0xf941da81b70f8e 0x21cc4078cc10b7a)) (q (w 0x4bc17282df05b2 0x104c00d83e7006a 0x29b4516401b87d2 0x6e1f5801b066e) (w 0x6c54480a70399 0x18439f401b87d6 0x13ec00d40618e8a 0x44c031820e825f))) (q (q (w 0x60e0c1819880c7 0x50427f84630a49 0x18c0a3817302f2 0x193c019837d0d42) (w 0x18e0d4801b05be 0x5061e883d50f1d 0x186a0b9c0650a75 0x4fc05983ff035e)) (q (w 0x2d4630818501be 0xe4c6938c8d0796 0xe041f381731916 0x5740ad841506ee) (w 0x5ce00d81a900c6 0x10540b981431b09 0x318a0a1c1a90036 0x12c428082f91066))))) (q (q (q (q (w 0x5cc0d3852282e7 0x5046458b290796 0xeac1ec83d107aa 0x6c1f380350286) (w 0x2aaa0a0c3e500c6 0x3742a941438226 0x84c02f810e82e7 0xddc06e814302e6)) (q (w 0xd41e283ca821f 0x357c6458b2907ce 0x6c1f2810f0287 0x104c16c80630352) (w 0x50a087c14105a6 0x104c08783c307a2 0x18c0a082d305b2 0x2d9c0d88cc080c7))) (q (q (w 0x113c191410f9822 0x18844cd82f105f2 0x5060a686550772 0x13fc0a280d500d1) (w 0x13d40a0881500d3 0x10541c083e7006a 0x1f1c00d81a905b2 0x6a0a0c1b107ca)) (q (w 0x6a416c841500d2 0xbe416788688287 0x50c5d583b91336 0xf943e3814d0282) (w 0x43c1f380350362 0x6c09780630c9e 0xf9c2ac818e8283 0x1cc416c84150702)))) (q (q (q (w 0x193c08781a907ca 0x504031812f0036 0x50c03487448287 0x43c0d482d9082a) (w 0x18c097801b0c9e 0x17043d141438282 0x1ce41f484130286 0x50609780630282)) (q (w 0x1d720a1c3e90aad 0x51629883b90cbe 0x1ca40a280691755 0xf9422e82d9082a) (w 0x6c327810f0352 0x4bc0a0875700c6 0x1d7c09e84b480d3 0x2e40a183e500d2))) (q (q (w 0xb6420a83810282 0xd40d4864f021e 0x18c097801b07ce 0x140405c83ee80d3) (w 0xf941f380350286 0x1e8c406410f8036 0x117400c8ae48283 0x5161f380350c5e)) (q (w 0x51439c82b50f8d 0x5161f380350282 0xeac6dd89610281 0x43c39c87c7029a) (w 0x4bc03183e90826 0x2cb44b0417380d2 0x104c27f85af0282 0x5cc0d8845d07d2)))))))) (q (q (q (q (q (q (w 0xeac09780630036 0x1a61f2810f00d2 0x1962087c2cf0645 0x1d5c39487630a62) (w 0xffc2eb85a3028a 0xc845d58501021e 0x4bc03183ab065a 0xddc172841507a6)) (q (w 0x13d403481a90036 0x18408741458036 0x32f408740618362 0x18439c87c7029a) (w 0xeac1f380350072 0x6c439f4061825e 0x16f44ac810f8ebe 0xfa4280841300c2))) (q (q (w 0x10541e9832d0642 0xddc031812f0352 0x1860a2801b00d2 0x2fa087c10f101d) (w 0xf9c0d885010ab2 0x51408785bd0036 0xb4c209812f00c6 0x140417e417380c2)) (q (w 0x5cc20985bd0036 0x4bc0318145021e 0xe20b9c06105a6 0xf9c01a85010b7a) (w 0xb4c20981730036 0x18c0a2810f00c2 0x6c46274061825e 0x9fa087c903063a)))) (q (q (q (w 0x43c0348145009a 0x136097806300c2 0x43c026866f04fd 0x1a4097806300c2) (w 0x7040c1404d87ca 0x99410f82230d36 0x18615082a304d2 0x1f1c37c807512b2)) (q (w 0xd43bb88090eae 0x104c158831507ce 0xddc1e8841507ca 0x4bc0268b910352) (w 0x18437940638036 0x89c0dd86fb0dd6 0x11d2030c315006a 0x22444c640698216))) (q (q (w 0x85c06e80710216 0x18c163806106ee 0xac41f3841307ca 0x1345c883d1082a) (w 0x6a400d8377025e 0xc4003406187d2 0x13fa018c1130726 0x56c148406380d6)) (q (w 0x1492035cb9102ba 0xc403581e5081e 0x2e4400d81a907aa 0x42e030812f009a) (w 0x61403580630061 0x6c0d4810b02fe 0x184097804d1722 0x28ac0dd8cc08063))))) (q (q (q (q (w 0x18e17082db18ae 0x1e003800b0521 0xd431482c7017d 0xb0c01a400b87ce) (w 0x4bc1f383e912b2 0x1954106804d0016 0x2e097804d07ca 0x4f420a837d000d)) (q (w 0xf9c01a81a907b2 0x1d92003c0631722 0x18e40a87070376 0x18c00585010b65) (w 0xc406c8061000e 0x4bc0268b910036 0x2e280801a800f 0xfa4209883f1b6d))) (q (q (w 0x1341f287570df2 0x1e0978007101e 0x16cc3148043017d 0xb1c06c830b0016) (w 0xd4030803107ca 0x1345c8800707ce 0x1e1f5801b025e 0x2e08f808b1121)) (q (w 0x13fc03380810155 0x16dc01689b10352 0x1c00582dd1386 0xc66ed880a8037) (w 0x6ca026c36d0f8d 0x1c42a806190e6 0x218a031c4fb0016 0x18c4e185b709ea)))) (q (q (q (w 0x2e003800b0036 0x6e25f815b0a41 0x2c00d8bdd0a35 0x3022031c0071362) (w 0x1ae00389b1097e 0x13fa055c3831029 0x2c035851b08b6 0x18e03180071386)) (q (w 0x18c003806109f6 0x184003856a80c3 0x77c1e5406180c6 0x134c10586cf006a) (w 0x58c0ac83f50f0e 0x2c00385230292 0x77c01a4063912e 0xfd43c384d30d9e))) (q (q (w 0x1c0a4816302b2 0x18c16788970016 0x2f2031c1a9114a 0x73c00780e3141e) (w 0x1c46088bf03a2 0x18403188970016 0x128c4d1406b8006 0x18c035816302b2)) (q (w 0x2c0038061112e 0x2e17f883c800f 0xc8a031c0c50d99 0x104a035c43f0942) (w 0xa0c20940e3810a 0x1c1f880608217 0x1862d68026800f 0xf9c1f583e50282)))))) (q (q (q (q (q (w 0x182087c0b50a72 0x1cf405a83f507e2 0x43c3ef88530392 0x2f3439e410f8a72) (w 0x227c3ef88510392 0x47e29c88530352 0x55c08c80e9055d 0xfd41e3811f0dbe)) (q (w 0x1f7c42881c90e7a 0x1c29c88530966 0x4140aa80bc8233 0x21440e4873d0232) (w 0x14e43ef8853113e 0x3744063817c817b 0x243409540c781b2 0x1fc0a3401f803e))) (q (q (w 0x2a405980c7003e 0xb7c019800707ce 0xf541e88ca506fa 0x4d203fc1a9017a) (w 0x1c00f81770896 0xf4465282df07ce 0x51c54a80bd07aa 0x1fc0bc817500ce)) (q (w 0xf54652837d0066 0x7e05e81a907a2 0x51c074887109c5 0x10540518097013e) (w 0x194652837701ba 0xf9c1e384b30352 0x2f400f864f000e 0x91c6398ca48067)))) (q (q (q (w 0x2f400f864f0352 0x6a40c2407f8066 0x9f204bc01f0066 0xb6404b80df027e) (w 0x6a403f8377194a 0xcc05e801f0c9e 0xf9c1e380be803f 0x1c08781ad0067)) (q (w 0x7e00f871f017a 0x43c00f81a1017d 0x1c05e83e7078e 0x1e8c1f580bc803f) (w 0x1404070401f803e 0x1f3203fc3e7078e 0x32d4572409787ca 0x2ce03f80be813f))) (q (q (w 0x8ca04fc09f016a 0x27c27a832707ce 0xf9c1f283ca813f 0x82a05ec54f013e) (w 0x2a2c09380af0212 0x2552057c2cf00d2 0xf9c1e580af07d2 0x2be05e809f0166)) (q (w 0x2bc23d8109004d 0xf9405e809f07ce 0x1ffc00f872a813f 0x1edc1f5875d013e) (w 0x3fc03f84df07ce 0xfac3ae83e70f6e 0x1d7203fc09f0ffe 0x1c419383691132))))) (q (q (q (q (w 0x2ff42798b4d01ca 0xf9c3db801f086a 0x27e1f4807f0e3e 0x1d7417c80ef0691) (w 0xf941f587cd0796 0x153c410895b044a 0x1c7c1f387b7013e 0x27e1f4841300fe)) (q (w 0xf940b740338066 0x10c41a88a7e815f 0x32d41b788d70186 0x7c057803312aa) (w 0x27c3ff83e90826 0x232c417403387ce 0x1c7c1f387b70066 0x70406b409f80fe))) (q (q (w 0x104c00f877f00f2 0xcc417836107d2 0x1c7c1f387b701de 0x180c300815100fe) (w 0x14cc0cb8831013e 0x1d740778033105e 0x1fc38f83e70f6e 0xec6c2409f803e)) (q (w 0x27c1ec8523119e 0x7c299814900fa 0x3bc39e83e90826 0x1c7c1f387b70eba) (w 0xee1f5809700fe 0xd1c14e85a70d49 0x3841f48413017e 0x1c7c019882f06c2)))) (q (q (w 0x27e1f387b700fe 0x2be05a827f0249 0x27c059c0ef0d49 0xf9c3db803b015e) (w 0x1eda01dc07f0e3e 0x1fc38f83e70166 0x2ce1b085d2813f 0x5c436a857d017d)) (w 0x17b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1769933346462318598),(1,139),(2,12550561915),(3,1761313),(4,15436464239),(5,9298276008119837311089),(6,98967590600851),(7,657604719695413264),(8,3691708065215589379378009461702673),(9,14362787926),(10,11946385495),(11,2231312664056356490545854004060174),(12,563014831788482607),(13,118211057262739),(14,36876591438807673852067872),(15,7114334241),(17,127008760782983),(18,1728663),(19,102266796392571),(20,16711606407),(23,1117010367546867822),(24,8486511185786645037089),(25,136902150537313),(26,12214255649),(27,36574359992903519231729686),(28,1116959785179602974),(29,106109986414620),(30,87419160846391),(32,12214755382),(33,1458299),(34,166076904860040403977992385416869901115438),(35,9335169517710417797235),(36,4464575984431777832985),(37,7711572288258197135504),(38,8265006138415519318049),(39,1135033558257057910),(40,114362967793803),(41,1139547609016713330),(42,1121528813870399654),(43,118209714733110),(44,76473708761179823500034248),(45,4138007747413311392887434908000278),(46,1035945574254198894),(48,837769596786139250),(49,131950657454192),(52,127008022667406),(53,1121514519010885746),(54,61661563205473305934012554),(55,1013393482733314071),(57,117570212826463366564462609),(59,1040449725651288206),(61,1117016414861107254),(62,5829819703915830312982),(63,106113140605025),(65,9298239979326979096630),(67,1117019165787373678),(68,35667554821614120716255263),(73,100059182383134),(75,12952879162),(76,123707273224246),(77,136904298733725),(79,106109986414615),(80,123157584338977),(82,1499259),(83,123709488111773),(85,9298167925029865488417),(87,12953493627),(89,4538444042562338758678),(90,1007731),(91,1139547610358341734),(92,136347428249630),(93,34456525915544701768908806),(94,2474746157232767633509353569771560),(95,8188248174),(96,126458938179703),(98,16107331696),(101,74960485185573310926422046),(102,292766415063326745),(103,1139547605325471858),(104,594267438519785069531676008473),(106,16980254908),(109,6936791009569344217228),(112,136351656632426),(113,9731956782),(114,8523413693781327134894),(117,9335174030109560742002),(118,1139544858358603922),(122,72846340961487381704786102),(124,1139535512979595432),(128,130306356625550),(129,8892375605649107108009),(133,16174424110),(134,127008022642835),(136,1134993975435706398),(138,72542411861104866728656910),(139,1117025211222253623),(141,127008022913171),(142,8523413693779313803398),(144,9335174025161289031864),(145,118211594346631),(148,1085434587788042295),(152,136905372737696),(153,139104395567218),(155,8855446028775244783712),(156,1121528813870252205),(157,136901680873582),(158,139104395567159),(161,106113476190238),(165,15100797081),(167,132506654949577),(176,10335969394),(178,5111761489372904341708802294669344),(179,1841990940500246534),(180,1080969474289303585),(181,909829389914701962),(182,481917598943272974),(183,16711630971),(189,963870384003596343),(192,606658628263976163561364930700),(197,132506722246832),(198,9334971345583723577458),(200,6862873374452841963543),(201,17594266632214),(202,17594266632206),(203,17594266599438),(205,475425196925401661345327464598),(206,1116998272919207993),(209,8855256897381634596887),(210,544983387358937113),(213,126452025442351),(217,864778000075456545),(223,8265006138415385100321),(224,14351832620417824284678),(225,4464630015532946874390),(226,128101225775160),(227,1117019159613300846),(229,95665699864683),(234,869298643206906003),(236,272377034186562443665748516881),(237,1139544861378568360),(238,112163609067634),(244,1135039058096865310),(247,106115086336030),(248,1080982120619196528),(249,132506252296334),(252,76171477085575593195290656),(256,6715092272221681606670),(257,549499634859982883),(258,91819019944070),(259,623965305298594712272333176848),(260,98416089710726),(261,124804368777350),(264,138550948315246),(268,74962256118053584034021406),(269,15101075601),(272,124258908258418),(276,959370085461631116),(277,10847144912193310744582),(278,1121523314097250473),(279,105563720744993),(282,9335174030110903509197),(284,100615783194655),(285,76473450461718548955234418),(286,1035927981531660455),(287,138548666654744),(288,69823804902845401987997718),(289,132506252296390),(292,149741191130541283453327168935843458269218),(293,837756400028737566),(300,127006882013353),(301,126452226809958),(302,85769491177500),(303,1121528812326428718),(304,626472923775778646273631125618),(307,1008911875016491040),(310,123707272880182),(311,124257096065138),(312,123709286514833),(313,95669055742090),(314,102266125508746),(315,126458870489184),(316,14430150810),(317,9334903784441547784225),(319,139101174407282),(320,9335174030107346280562),(321,16174669969),(322,97311141593120),(323,123159665287320),(324,864770300876505137),(325,711637468520505374),(326,9298122883536033013790),(327,116561789722766),(330,6862900447730471485473),(335,35967941457989171128123424),(340,100067437764751),(341,132499137585207),(342,67077927714871),(345,8855148791199837839390),(347,136901412724822),(348,132506251927697),(351,64878904459323),(353,67078330368055),(354,136905372786903),(356,15436013623),(357,2271877479334687806636249575604240),(358,124259243548786),(359,14430134386),(362,4888575758593680116524968045641872),(363,132506721837201),(372,7896026148918587023386),(373,102816485367922),(374,9187564043223227007144),(375,15503794342),(377,15100747921),(378,16108011631),(379,8855225365589321105520),(381,1085494517279621265),(382,9150593972987528855648),(384,136905640812658),(385,139104664068210),(386,8560329705972183736494),(387,100617327632498),(388,842271545871089778),(389,837769598330101906),(390,134155586650226),(391,105565599522880),(392,8855301933377975492641),(393,134155586912370),(396,47832447057951),(397,9150449851754554531870),(401,134154512908402),(402,1035952171592892535),(403,1859699),(405,963870935370252352),(408,9150449851751064797216),(410,9150404801458388541468),(413,1035945572643561502),(414,127008694263950),(415,136353804116083),(416,67077927690343),(421,8523413693779313803432),(424,114905475375136),(426,8855121769602073616408),(434,4464404830053214715921),(436,8523418197380954316914),(437,9187564043223428407410),(439,139104932995265),(440,134705409581170),(451,124808731189362),(453,963870386419859479),(455,544983388365709337),(456,272366455864284397522408169486),(457,869296444452053127),(459,10670751777),(461,102262299803703),(464,19608425347941423705113066569419898886),(466,391843407506751510),(474,7718420535),(475,134705409843314),(477,139100234809512),(478,9298167925027515932703),(480,35737886392352),(485,1017931725769457778),(486,76473745609623726764548210),(491,6510215200),(495,1080966177365082166),(496,112162400788534),(497,6510313504),(507,36574359992890324420911129),(511,132505379938449),(512,139104933027954),(513,35738154893344),(514,35738154827808),(515,139104664330354),(517,1085494517749325969),(519,111611974123661),(520,66528373178424),(521,1425454),(523,7748452252961813487750),(524,1040440927543812127),(525,138546787508271),(526,554009278378598422),(527,9150422813657874776121),(528,9335169526511208890573),(533,123707608793245),(537,475423986523432632772171399199),(539,139104395681965),(542,1135012671697158205),(545,14295916658),(547,963886882650996851),(548,14161174642),(550,4665414766665382679817866978148407),(552,1022435325195247754),(553,292766964819157017),(558,6862900449929494741025),(559,12281446446),(560,134704335839346),(563,111611974221965),(565,127008023093329),(567,4169256924873861890073),(569,623997044324473749823011897524),(570,127008022642830),(571,12214722614),(573,1040449721489907826),(576,783705507449004047),(578,9335174021861143281778),(579,67706930294907139951525921),(580,9150593972440189042721),(581,623994322433396030200021958688),(582,9150449853955188408377),(583,563016481794580536),(586,8892195421527541555231),(592,136905641074802),(594,67078129066091),(595,963875881360449600),(596,9335174030106943537182),(597,132506654679185),(598,131951596789784),(599,72544072581561033482879120),(601,14362001441),(603,1116998268691046464),(604,126452025376823),(606,14295449714),(608,139104932954226),(609,67077591982135),(610,139104328786034),(611,106108710928407),(612,67078129066031),(613,63229099958319),(619,4095469949128779497487),(620,9150666030035837517881),(621,1139534964968824946),(622,1080930988697591855),(623,64877024731158),(624,64877025181718),(625,64877025083414),(626,531472590289027094),(627,33550089841277360153026586),(628,15436537967),(629,569508638951760751621549842446),(630,126456119115894),(632,648585424469876752),(639,14430077081),(642,1017889391081611367),(645,9150449851753615007760),(648,563016481593237611),(649,75264524642103368145567896),(650,136354475983000),(652,15100805265),(653,67706930159792552986853409),(660,1121528812594897041),(662,127008761045127),(666,436881601528569878),(667,139103322120306),(670,5030567476263899036419615915212826),(671,139104932782194),(672,9002956930969869189179),(673,1080972773025775758),(677,138553498493024),(678,6752071343057886732320),(679,1884387),(680,72544035516888265494315055),(681,846764701413179539),(682,6752017273473676345373),(683,95668115726366),(686,1139545410999943283),(687,139104932954293),(688,391843957598208031),(689,950361788171845811),(691,1080990919330291865),(693,1013415479879106593),(694,61357597580962142333263914),(700,67078128984111),(706,83570333179928),(708,124259243802738),(709,63229301415995),(710,15168348274),(712,139104932561010),(714,1139534964834394226),(716,806192165813674015),(717,74960263297668294092652576),(719,1121528813870096557),(722,109407245885471),(726,10537295986),(730,1121520564580032626),(731,1008911880251637793),(739,56220806644775441016283158),(742,614076294640189571749867085846),(743,68311208710241123220471862),(744,7718396007),(746,1085497268138811441),(749,139102516559986),(752,9335169526511208620205),(753,4464575972337149952047),(754,127007821275278),(756,1139547610090455154),(757,63229301448791),(758,64878568890427),(759,134155586953330),(760,9335169526508390031475),(761,1139547610493157490),(762,1121511768487010418),(763,8338874179505261527154),(764,14429667442),(766,644050484533125145),(767,644062579161038879),(770,1121528810648805490),(771,4612194960923368480800),(772,14362976371),(773,12550561906),(774,292766964282286097),(775,126458199466099),(776,67078330368103),(777,136354877857907),(779,132504641216647),(782,139104932561077),(783,15100747809),(786,1117019164310954048),(796,139100704653435),(797,1035930181091385402),(798,138550948356211),(800,12281888878),(801,12483256435),(808,1080990362594336823),(814,9187527987483609186358),(816,126458267058290),(818,1139528917520367730),(822,1139547061341495411),(824,450657327019038351524127694880),(828,4243142982560129671193),(831,139104932438130),(832,9150449851752139046976),(834,136351656632435),(835,14430060658),(836,3549842615918109361077195423080470),(837,292764215570325529),(838,1139547610090717298),(839,549505682912428097),(840,9335174030109628235890),(841,75262532168530987465097330),(842,292766415130451997),(845,14315123789751604543522),(846,139102516641906),(852,563014832191529019),(853,4612230989720387510304),(854,138555109105784),(859,1040455773166362759),(860,132506252222617),(861,292766415130460189),(862,138550679920694),(863,711649014735487006),(864,118211191062552),(865,1035908187906162790),(866,53332153073696),(868,134702725226610),(869,68727396458543),(870,1080944184179867760),(872,5111783787106088958546264502444146),(873,224308023312483),(875,126458199982199),(876,1116972981198831736),(877,63475173277808086433841299),(878,1121520566325100658),(879,80273610948714),(880,9335173996571838972018),(881,136905372278929),(886,594266230811238884687697133593),(891,139100368904306),(897,67078129016879),(902,118209782112370),(908,1135043460707532914),(913,936857585822449803),(917,391843406298734618),(918,139104395567261),(923,139104932987093),(928,67078330409070),(932,67077927714919),(933,7919788142),(944,292766964819165209),(949,819735405792378934),(951,837749804301860922),(952,1008911876761067551),(954,11677851755),(960,436896997308817433),(962,1654931),(964,83015275634702),(966,13288218639),(969,8855301913587168927808),(970,131956831371382),(972,67077927714903),(973,127558852731046),(978,562985691509030944),(979,68725986828317),(983,67078129041473),(989,131953073274998),(1000,7674755322264263450666),(1004,864793390956265536),(1017,1080990367291924544),(1022,132506251927705),(1025,4353724365611158724633),(1027,1035927978041565294),(1032,127007083077774),(1038,8486322015906839584791),(1057,62128917184544),(1062,549504033309073455),(1063,112713499271313),(1065,1008911880251326497),(1066,864778000343957537),(1067,53331683188767),(1072,544971293066715168),(1073,14228791441),(1075,139104597442769),(1078,4464621008333423632416),(1082,63227757641750),(1083,136354878636151),(1084,711652309847171095),(1087,136353804632183),(1088,14228701326),(1089,136354878374007),(1090,98968060395688),(1092,112163609108627),(1094,123708346867854),(1100,247715573772001294),(1101,481918149437308975),(1108,851266649557827642),(1112,211686776753045521),(1115,115450868654102),(1117,86322065752122),(1119,864771402066083904),(1120,1008886590141939808),(1121,127008023118026),(1123,1679514),(1124,16711950496),(1126,1139543210835968173),(1127,139102516641946),(1130,136353804820632),(1131,76171514199764864320585902),(1134,1135043459901522039),(1136,963875885588340800),(1137,963870386419589150),(1139,1135024766056366199),(1140,9150593972441799458873),(1141,1117010367815278650),(1142,1117010365936230430),(1143,1116992773750186014),(1147,15101141152),(1149,1116998272918937664),(1157,1117024664487215302),(1159,8523035347425518428192),(1160,12281831531),(1166,1085494516071604359),(1167,1085494517078286505),(1171,1022431475293896842),(1173,1720459),(1174,131951999442974),(1175,131953878491194),(1179,1134992875118403645),(1180,74962256293718157952106630),(1187,132505111175335),(1189,8855301933378646753310),(1192,16174882992),(1194,16107552879),(1195,123152752181295),(1196,123156980162656),(1198,127007552815239),(1201,4612167936026263920666),(1208,7084382987553988771984),(1210,508942495175229454),(1217,4058765613814977445902),(1221,12550840443),(1223,1116998267818156087),(1224,1085466478256726161),(1226,105560565874735),(1231,8523413684433464967302),(1234,1302574),(1238,6973418757844581605402),(1239,806209208243904534),(1240,1008911880251736097),(1243,460557220482111602338044436512),(1244,1116994973847191595),(1245,117269494144196338226946082),(1246,8892371091603850535057),(1247,16174973137),(1249,1008911880251703329),(1251,132504641192071),(1252,14362820694),(1253,3209999211442194341917),(1255,136904768463029),(1257,132505379897520),(1258,517946396499173414),(1262,644075223075119146),(1272,7932964726946336424000),(1277,14094409915),(1281,436884901741330463),(1282,391843406298734606),(1285,7489927593560938135594),(1286,75264524664630714949877934),(1289,486447590205251631),(1294,62128916791313),(1302,15101255884),(1309,864793390955888687),(1313,114362766712991),(1314,114362766647431),(1316,16711950540),(1319,114905475194911),(1320,127008761110663),(1322,127008761372838),(1325,6715263390866586460175),(1326,6715398548333900587023),(1327,553960348433203222),(1328,85214298890254),(1333,562985691509047322),(1337,16980541613),(1343,1121528813870252208),(1345,15101165721),(1347,265729972281516054),(1348,711654513233231905),(1349,127008023134358),(1350,7674737343058112921744),(1355,64382089016960390979043464),(1358,139104597450957),(1359,1085494518957400233),(1363,1121530463137489065),(1366,14094393501),(1367,1044962122311000233),(1368,616566985867583820107105140768),(1369,15101075609),(1374,8855473083357954695207),(1375,132506252296327),(1378,126458200195274),(1381,819754099772031030),(1382,15906521293),(1388,1121523315976364201),(1394,1581102),(1397,9334867740801054752921),(1399,131953610055734),(1401,1135039612819472587),(1404,1121528813870227632),(1410,1085494517749383337),(1412,1135044011469996236),(1417,139104597442764),(1418,1121528814205984976),(1429,68727396507755),(1431,139104597008541),(1434,819735406262214710),(1437,1135039612819472588),(1439,91819019985034),(1441,1022385842474016842),(1444,123709018054801),(1445,123708816728209),(1446,13758939278),(1453,391848903789723673),(1455,66526963695648),(1458,72846488431799445993488416),(1459,810742502202261534),(1463,626470506182366823995866988688),(1464,1531950),(1466,127007821717658),(1477,4612230989720387518496),(1478,15101255883),(1479,508942495779250208),(1484,5050916748228279694518374927654944),(1485,698105774689484831),(1488,118211594018951),(1491,136904701657289),(1498,1121528813870391469),(1499,1044962120432017577),(1500,569500175105554534359414202398),(1501,114907086069792),(1512,132504439890062),(1513,139104060137627),(1519,132506252378272),(1522,1135039612752363721),(1526,16711778457),(1528,1135039612752502985),(1530,127558852329607),(1533,138554572234864),(1534,16711868620),(1537,945803754194862111),(1547,1121530463137374361),(1552,127558852468871),(1555,53199119357155448965939336),(1559,9335137983717805637662),(1560,127558852821207),(1561,292759816382890001),(1563,1121523315976298665),(1564,302093037177474018723880124459),(1565,139104932995297),(1566,1139547611030192328),(1571,127007150432391),(1574,123708615549073),(1577,132506251952273),(1587,16980025523),(1588,1117019162029252638),(1590,1121528812326559913),(1594,265729972281516046),(1597,1135039612819472525),(1604,58034195162537549952704534),(1605,124806650757288),(1607,16711950539),(1611,4612194984015327404061),(1615,136905372778721),(1618,98967590600810),(1619,517946396499173398),(1620,837769589873303595),(1623,139104395829436),(1624,1139543211104600252),(1626,15435948079),(1628,75264524642109965081100456),(1630,517946946456313882),(1632,1008905284121591904),(1638,132506721845393),(1640,391843957598109727),(1644,9335174030110903369933),(1646,116006396289046),(1647,9335137963375833579550),(1648,864793391291850816),(1650,126456051982451),(1653,4612194984015730008111),(1654,1117027412125221016),(1659,13960265743),(1661,127007552839815),(1666,1121530463808970936),(1667,562985691509096480),(1671,76171514199764313759711440),(1674,16175079584),(1675,544971292731113504),(1676,127003324899409),(1685,136351925100664),(1686,102265185591326),(1690,110510650540167),(1691,12483272827),(1693,15100780697),(1694,16912957563),(1696,102266796204086),(1699,138549069307934),(1700,126451824091242),(1703,1116994974384054330),(1704,126456320352314),(1713,1117024663345487984),(1718,698111270704111638),(1719,126456320450662),(1721,1117019163908300858),(1723,1080990362393010288),(1725,1117024664487215319),(1726,1135009369000632363),(1733,1040455771018895529),(1734,963857189662777374),(1738,545000433883291704),(1740,1117010364996706320),(1749,138553901154415),(1757,123157785567328),(1759,4464621008332886638617),(1766,118211728695450),(1768,55616380669045303061651592),(1773,8486367051903113371681),(1774,58034269170230913495998497),(1776,126456723005504),(1782,126454441304094),(1783,37222521968962590327572612478661722256),(1788,4243142982560129671199),(1789,9335151485171711508636),(1791,1139547611030159514),(1793,123709018349725),(1794,1139547611097522401),(1799,1499182),(1805,103364630306956),(1811,963857191877664907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104405e844107ad 0x17ec5398ca5048a 0x2cc1b083e90826 0xcc41780e1013e) (w 0xf9c3db807f0e3e 0x14bc2958819003e 0xec298883104fe 0x20bc07083611b2a)) (q (w 0x1edc03f871f0066 0xee00f83e307ce 0x27c01d8ca7012d 0x1c7c019882f06c2) (w 0xee1f387b700fe 0xf0415881c50bb1 0x7441583d70906 0x18bc01d87df003e))) (q (q (w 0xe2c653407f816a 0x27e19f80be812f 0x1d82059c22d0825 0x189c05f40bd8766) (w 0x31e47180be8187 0x10a06bcd2b017d 0xdc27040dd8b32 0x38622186dc806f)) (q (w 0x4161ae84d7032d 0x194294859f0451 0x43e019880c80cb 0xb5a022c3fd0089) (w 0x3fc01b41198afe 0x209c2df882e823f 0x49e2df87b6824b 0x4ae6f6881d01fe)))) (q (q (q (w 0x4be0ff81fd0549 0x4d63dc85bb0f69 0x20c209fc25d0e7d 0x341a0a0c8370b72) (w 0x2cac3dc41458636 0x56c36d41478f6e 0x5562248307020e 0x12ca0abc4290481)) (q (w 0x10f4201415d8986 0x5c6355881482c7 0x5ce0388bd10901 0xde07f80370fa5) (w 0x322a0bbc9110f99 0x2eda0bcc72d0dee 0x81452a41838b06 0x6661688b04831f))) (q (q (w 0x11fc10e80711305 0x71461841a18aee 0x6b627d89c8834f 0x6be0ce806f0689) (w 0x1ec20d8c92f017d 0x23417b41b7803a 0x72667587e6838b 0x6540e080fd032d)) (q (w 0x27220e6c2991376 0xcd46fc41cf823e 0x10743d741d18e5e 0x314c24a41df86be) (w 0x1f4a0f2c1a9030e 0x1c04f41fd8aaa 0x1c19f874a813f 0x8362f589c883ff))))) (q (q (q (q (w 0xc9c52886d90236 0x1eba107c82f0006 0x83e05a820f0d0a 0xc52a811b0409) (w 0x1d04107411b94a2 0xd7c0d34213816a 0x20ba10bc6230082 0x1b4575421f9222)) (q (w 0x1cf4652815b1c36 0x10141d583b10be2 0x1b7c54f866d039a 0x1b6001832714a2) (w 0x1b441881cd0f49 0xfcc20987750e3e 0x46c4e4836706c6 0xeb40e6406d864e))) (q (q (w 0xfcc20984030782 0x46c4e4817700da 0x2062036c21f064e 0x24443bf41779222) (w 0x2552036c17700da 0x1b6036817787e6 0x43407481090b99 0xc52a86b7040a)) (q (w 0x160407a41098f7a 0x12ec4df842716ea 0x1b6207ac15b0a46 0xc9c33680f50a5a) (w 0xa0c38241cd8006 0x1cc165421f8582 0x207c2e2821f0d36 0xd641ad80ff0f16)))) (q (q (q (w 0x20f41d984050f7a 0x14d43a181cd194e 0x1dd408489c901fe 0x204c41787bd0b82) (w 0x84c03683270fa6 0x13fc0c882408213 0xc9c33681cf086a 0x73624787d48323)) (q (w 0x19ec3d4848d0322 0x646084821300da 0x1cbc07a852d0ed5 0x19b400183270762) (w 0x1b41af8040839f 0x1eda10fc1090426 0x73c20142239bf2 0xc9c10b89c9023e))) (q (q (w 0x19ec10f82230eea 0x1b40c882171392 0x73e19381090426 0x87c5c5811f0f7d) (w 0x64410b89c9039e 0x1b433d83270212 0x16e441a41098426 0x16e4031411f905e)) (q (w 0x14b408f835f0446 0x35ec49789551392 0x84c036810915de 0x1dd2036c003064e) (w 0x214c2db81ff0506 0x7fa084c06d030e 0x6f4084880f0b72 0x1b60c3806d10a6)))))) (q (q (q (q (q (w 0x117c08d85c10419 0x13fa084c7df064e 0x69c0ce83d708d6 0x120c20c8cf68323) (w 0x6444e48267140a 0x12dc3ed87e5064e 0x6720c8c06d0f56 0xc0d3810d13e2)) (q (w 0x3d20d3c4b70fca 0x17fc23e40f58cda 0x6420e7c4570922 0x26b2084c06d0212) (w 0x10a427185530312 0xc9c22f85c10342 0x1c25981a9016a 0xa0c00c84128313))) (q (q (w 0x3640c480f50fce 0x16dc24f8cfb1bba 0x61c08489c31362 0x1f7c3e08003064e) (w 0x1e4c03684b70fb6 0x2d403687df096e 0x46c2288a8a80db 0x14f2084c003059e)) (q (w 0x1f4c3a1814d0762 0x247436c41899a56 0xfcc0c485ad02f2 0x53a0c4c1090006) (w 0x17541c8414f9416 0x11e403885a30ad2 0x115424f847d1426 0x1dd40ec85a10e0a)))) (q (q (q (w 0x151c1f984131372 0x34ac3e9878b103e 0x294436c4191905e 0x25d20d0c00304de) (w 0x1b6448781ff80e2 0xfcc20989b90b5a 0x64441a81fd0e86 0x122403680030342)) (q (w 0x5e20c8c813030e 0x17e20fec3f9123e 0x2a2c07481930292 0x3fc29a420d859e) (w 0x87e21c891e8427 0x2a2c0748d6d0a45 0x83443f4227859e 0x3fc26f872a8453))) (q (q (w 0x89c119c9c9045b 0x204c0c887bd0452 0x64603681870912 0x24ac104820b0b11) (w 0x1cf2120c2cf0b5a 0x10ec0fe42458d76 0x77a0fec3cb0482 0x17b402641df81fe)) (q (w 0x2943474241830e 0x91e08489c90c4e 0x64a128c7cd1222 0x189c320425d89be) (w 0x160461086de84c7 0x231c29181dd0892 0x10b40c142658006 0xc0c2038427194a))))) (q (q (q (q (w 0x19a433385a90b56 0x60c1d584e68307 0x104c3ba82650292 0x346437f418387e6) (w 0x1dd4209860d16be 0x14c439e85ad0dbe 0x1dd441883b307c6 0x944131818307e6)) (q (w 0x60e08489c90006 0x91e03682470321 0x60c12383f312b1 0x27220c1c19100da) (w 0x5dc05281090186 0x30e0c1819100da 0x2840aac1550a35 0x61c06189c31362))) (q (q (w 0x3b2050c00300da 0xf2c23d83710192 0x45c02b887e8187 0x27220c1c0bf0193) (w 0x350402181df0186 0x28406481910306 0x1b4064821100da 0x18a402b40c38142)) (q (w 0x3a4344418390fe 0xd7c0998a8b04ea 0x77e0018057059e 0x4cc07f82750d11) (w 0x199c2038cb0848f 0x110c2a042518756 0x11dc1af824684c7 0x61c1fc81df1392)))) (q (q (q (w 0x25720efc1830006 0x16b43b5808d1776 0x1dd41f185310e5e 0x91e00187b70f7e) (w 0x91c11383191391 0x64405080c303be 0x87c66040c380da 0x1ce42d686f71182)) (q (w 0x61c09983f90d2a 0x23a43e3800300da 0x1ec40b880a10186 0x64405080c30f8e) (w 0x1b4050818307be 0x8344e4822d0322 0x1b40c880a10306 0xa0c4ac82408187))) (q (q (w 0x6f40c388530b6e 0x214c0de8653026e 0x2840c180c3009a 0x2860c3806d0322) (w 0x151c2d084550f09 0x42419580c384de 0x117c2e0826b0006 0x1f7c18787c100da)) (q (w 0x83411941338142 0x4cc3d588fb026f 0x2572036c0a100da 0x65c45f89bf00e2) (w 0x5c600184490886 0x28409988fb0fb1 0x16e414183108267 0x1b42db81330eea))))))) (q (q (q (q (q (q (w 0x61c05087df0fb6 0x358c2a688dc80db 0x219c2a240a191d6 0x83a099cd150aba) (w 0x46c19f80a50d1e 0x2d2439e4191864e 0x3c4543807d03bf 0x6442e085850f9a)) (q (w 0xfcc20989c9030e 0x46c3048a830936 0x2fa03ec06d064e 0x29403e80f1932a) (w 0x104c193811b067e 0xfcc19f87bb07e6 0x1f619380a50236 0xfcc4aa80a5013d))) (q (q (w 0x1f6036807d03ca 0x272431381890341 0x176c4de409f8212 0x7dc67d820b060e) (w 0xc0b584571506 0x82a0c4cd150936 0x6242d68179123a 0x27c32041898006)) (q (w 0x294436f85c100fa 0x61c001818904de 0x1f403683f30826 0x33b4131841e813f) (w 0x100c22b8a83084e 0x626001843d02d6 0x5245ad88b10dc9 0x2d2428b84430a46)))) (q (q (q (w 0x272405281890ffa 0xfcc209849b0212 0x61c03e809f17e2 0x1704061409f80da) (w 0x1f043ef832b04d6 0xc1f98413013e 0x27e03e8109014a 0x145c2168a8d05dd)) (q (w 0x34a061cd3b1692 0x1c410283b714c2 0x33ec4858353069e 0x39c21682ef1022) (w 0x2a0c213830303ee 0x30c0b584571626 0x14dc2a284c507e6 0x61c084800300da))) (q (q (w 0x282061c09f00fa 0x1f404f86410212 0x28604f81770186 0x1f843f386270d51) (w 0x2843e087e50fbe 0x4244e4809f0186 0x14dc2a2409f80fa 0x1b6424e8cfa8143)) (q (w 0x272432086271b32 0x5dc00185ad0212 0x7942d6832b0372 0x1f4084809f0472) (w 0xbba03ec06d0006 0x27e4e98427054e 0xda061c639017d 0x2a0c4e4819d1bf2))))) (q (q (q (q (w 0x1b43368a2d07c2 0x6c201bc07d0d0a 0xdc03e86850c72 0x1edc57785ea81a7) (w 0x1ebc0e1811e81cf 0x272406980e701fe 0xc9c34280371af6 0x2a0a01bc07d0c72)) (q (w 0xc0b581f708ae 0x1bc66e85f681a7 0x1ff42d681791392 0x664069807b03fa) (w 0x28429b80c90506 0x61c036803707f2 0x2142f2407b80fa 0x3265c68686810b))) (q (q (w 0x10b41778b3f0a85 0x34ec2d680c90a2e 0x1ec262808501a6 0x61c01b80a107f2) (w 0xde001807d00da 0x1a143e9848d0399 0x74203dc07d006e 0x6bc27d89c91396)) (q (w 0x9b403d82f90d0a 0x6ba073c07d00da 0x1ec17c80e70ffa 0x1f4342806d04da) (w 0x1a1401b808281cf 0x2a041c0e700fa 0x1ec65384d906be 0x35ec4e4808301fe)))) (q (q (q (w 0x1f4193868501ce 0x2344ae400b806e 0x16b428b858d0416 0x151406980c903ce) (w 0x126c5f883f90506 0x2bbc017407b8006 0x2c03d8d3d00ae 0x61c036807d006e)) (q (w 0x47c35581408107 0x21fc0d887af01a7 0x2c03d80830192 0x1b40c380371a7a) (w 0x2a0c0d7400b80fa 0x1f0417c88fb0cda 0x1b403e800b0f56 0x1f842dc8680806f))) (q (q (w 0x1f7c18780370107 0x21d201bc07d0016 0xc9c3fe819d02ae 0x2a1c399808301fe) (w 0x22fc0d389c901fe 0x1f9c00c84130a5a 0xc0368327006e 0x1f7c18787e50f82)) (q (w 0x1f400588fb0f56 0x3fc0b88c028033 0x10640388542806f 0xdc2628085032e) (w 0x3fc0c380a107f2 0xde3d580c91392 0x1ec041c6a90fc1 0x23ec00c80370fce)))))) (q (q (q (q (q (w 0x61c00587c10fbe 0x6ca005c07d00da 0x6a469d80198a32 0x61c03dc22f006f) (w 0x1f9a005c06d0016 0x1b63e087df0106 0x2d403ecd51017d 0x20ba041c00b0c26)) (q (w 0x39e30981250bda 0x2c0e341578016 0x49c3da416b816a 0x12fc046844c824f) (w 0x3734291847f0962 0x2d40a48279137e 0x1b02046c0090006 0xd7c11189c907ee))) (q (q (w 0x30e41ce4177824e 0x32f41d586670bf6 0x3fc270417985f2 0x23429189c90962) (w 0x49c0bb81790292 0x184c0b5800907e6 0x55c33680b50016 0xbd43a540838106)) (q (w 0x20e00586130106 0x1f2046c72b1391 0x13a03ec63d0c26 0x2c041863d0c26) (w 0x20c073807c809f 0x1aac09340e78016 0x39c27680bf02af 0x1f431e8613009e)))) (q (q (q (w 0xd02027c00b0106 0x2c3ef87dd19c2 0xd043ee404f809e 0x28144e4407d8fbe) (w 0x2c6b980be8107 0x5ae0f5827081cf 0x21a0bbc9bf08fd 0x13c00581490bf2)) (q (w 0x18e40c4c0a502f3 0x1eda0c8c1790faa 0x2643d841a190c2 0x6240d08d2a834f) (w 0x5e40c88653072a 0x64644180be8313 0xb3c09182090b11 0x162091c26f0006))) (q (q (w 0xc4c1048407138e 0x153c09141a18442 0x13c00580bf10ee 0x2940d7c00b0322) (w 0x35041e5808c8373 0x6240d781b90a9e 0x39a046c04f0016 0x19340bc40a5814a)) (q (w 0x1982073c08d014a 0xecc326839905e2 0x29432680e7010e 0x296046804f0016) (w 0x220c0468d37017d 0x3542046c0a50016 0x1a22052c08d0016 0xf2c1af89c90256))))) (q (q (q (q (w 0x19ec0c384e9024e 0x242f082750a9e 0x2c04681250006 0x2c04682f5009e) (w 0x26046800b1b56 0x2c09284e902ad 0x260528009011a 0x243128de10fb1)) (q (w 0x1c04340098016 0x36ea027c00b0012 0xdc004804f037a 0x21e0048187045e) (w 0x21c13b81e505e9 0x21e004800b037a 0x13e043830f009d 0x1fcc2e1810b0929))) (q (q (w 0x2404387dd009e 0xb9a004c1870016 0x4e453f8947054e 0x954177818c809f) (w 0x4e453f8cd9009e 0x191a027c57f0be6 0x66a043c30106f6 0x1e644e4408d86e2)) (q (w 0x5e0978016814b 0x100433f8aa705d9 0x5bc05240e786d6 0x4960c384ea814b) (w 0x36ea093c6391a79 0xf9c020412b8076 0x55e105818e825f 0x4340ab83270045)))) (q (q (q (w 0x3fc4e484750006 0x1e341eb410d81d2 0x5e620c8157832e 0xbf420c888d09e1) (w 0xf9c0cb807100ea 0xfa4209862f021a 0xf9c0bc4189816a 0x18bc09d8189021a)) (q (w 0x1de2798076821b 0x5b60b6822b1305 0x3502086c10d025d 0xf9c017412f87ce) (w 0xf9c0868057025e 0x1ad40b68032825f 0x156c0ca81530002 0x4bc1f387690f52))) (q (q (w 0x1c42f28a5c8003 0x40d3872e8067 0xfa401987a918ea 0x131c1f3812f0a0e) (w 0xe2c4e480f701fa 0x43402b818707ce 0x52425e400187ce 0xfa40cb81930066)) (q (w 0x61f3810d0002 0xf9c43f810d026e 0xcc086820c8067 0x16840b386d28067) (w 0x1cf207bc26b0406 0x53407b810f0136 0x1b7207bc45502a2 0x17942d084430a8e)))))))) (q (q (q (q (q (q (q (w 0xe8437987cd0536 0x524292845501ee 0x1c401f807900ea 0x3fc31a81970326) (w 0x104c0b780010ab6 0x6086803307d2 0x1dc5458ba1082d 0x272427e82cf0a02)) (q (w 0x4340c383e70002 0xfa43ba40018066 0xf9c00087b70067 0x87404440838106) (w 0x4019803a8113 0x3f61f3847681ef 0x77a086c3e912b1 0x25543ba84810936))) (q (q (w 0x3f407f8a8707d2 0x3dc4e48001021a 0xcc3e640838106 0xd2a000c0010106) (w 0x2954618825307d2 0x8341f38001064e 0xfa446b40018002 0xce1b783e7064e)) (q (w 0xd4041c00702b9 0x255405a83e70002 0xd431a82be81ef 0x3f600384b307ce) (w 0x256207bc3e901ed 0x3f4086c775003e 0x154a07ec3e90002 0x33ec3b780d903aa)))) (q (q (q (w 0x43e001849f0956 0x6ec37982950352 0x3f43e3845d01ee 0x345207ec001030e) (w 0x4de000812f8352 0x267a07bc0fd01ee 0x179421480810416 0x148c258844309ca)) (q (w 0x105207ec0030b5a 0x2a461381750726 0x7c40640a9805a 0x4ae329812a803f) (w 0x12cc00f86350e05 0xd40958413000e 0x5461f483e70002 0x61207ec3e701f9))) (q (q (w 0x28c06f8b2b1152 0x33ec04080a910c6 0x1f341fd80fd1176 0xd407f86350352) (w 0x3dc00384b307ce 0x1bcc0c3829508ba 0x40a887c70376 0x6a408781510f9e)) (q (w 0x1bcc0c3829508ba 0x54400087c70376 0x49c3dd40a387d2 0xd400384b30c6a) (w 0x4dc1f483e70002 0x49c05f40018146 0xee01d880c8147 0x1c0a054c2f50971))))) (q (q (q (q (w 0xec1f48413064a 0x37e00083e70a9e 0xee01d83e90395 0x2ea07bc12b01bd) (w 0x1e41a48347062e 0x64c0cb803f044a 0xf2c4e480ff007f 0xfa4209854f016a)) (q (w 0x1ea4000863b0f96 0x1e606f83e701ee 0x10c05785ad0615 0xf9c03c845d016a) (w 0x37c07b87c7030e 0x3fc0d6806e80f3 0xf9c3d4806f80f2 0x145c26a805a815f))) (q (q (w 0x1bc47b821b11aa 0x7b4559809b014e 0xc1f380790132 0x1e410d85c680b7) (w 0x49c3ca405b80b6 0x41f3854f064a 0x1cbc52e8c748003 0x380c02d80af00de)) (q (w 0x104c68a81f50936 0x1e41f3800107d2 0x380c68a81f51512 0x435c81870936) (w 0xb0c3b1400180f2 0xfac0008d2c80b7 0x1e622b868680df 0x18bc4e4809b97fa)))) (q (q (q (w 0xec00080b90c6a 0x41f381ef00de 0x29e27e80768077 0x104a057c92d017d) (w 0x158c34640bb9486 0x10342c840df8bd2 0x3f60b784b881ef 0x12e2087cded017d)) (q (w 0x16ec051412b9a7a 0x41f3875f0eb6 0x282051c3eb0592 0xe3c38f40a18266) (w 0x40874133905e 0x43e1f381270592 0xec08781e11a29 0x49c05740a38146))) (q (q (w 0x43e00080b907ce 0x8f209bc20b1271 0x8dc20941518526 0x246149809082a7) (w 0xb9a0aec29304e5 0xa4c1fc41678526 0x23e047841282db 0x25c20bac29312a9)) (q (w 0x213c20941878526 0x6361498a8c8313 0x4720c7c29316dd 0x3134209411d8526) (w 0x6561498cb88327 0x104a0cdc29311ad 0x2abc20941a7986e 0x6be1498722835b)))))) (q (q (q (q (q (w 0x2832072c29301c9 0xa4c1a541b98526 0x6f614983048377 0x104a0e1c2d50825) (w 0xa4c24041c78a5a 0x73614985568397 0x23208cc1190825 0xa4c086408d8526)) (q (w 0x7160e28412821b 0x5ca0ccc1990825 0x311c20941738526 0x27e04f841283a3) (w 0x12ca042c0850825 0x77e26581d5800e 0x78402d82ad01ed 0xec000806f0142))) (q (q (w 0x13e44718b2a8143 0xec1f3810f0ebe 0x16a07bc0010eba 0xe2c26f40338066) (w 0x2b9406489630026 0x1ae40f687290066 0x1d7407b82ab1a2a 0x41f3874f0eca)) (q (w 0x2841f5803b00de 0x8741d240338146 0xcc00081428077 0x162c3d4403387d6) (w 0x7ba02dc1350f6a 0x61f380010066 0x2152019c35d0cf1 0x1be52481b31696)))) (q (q (q (w 0x26942db40a18a1a 0x1143d240a38216 0x3264d2874e808b 0x1ca207bc9a50ea1) (w 0x18d43d7410f8d76 0x50e0b787ae826b 0x1cf20f0c6430ca1 0x1f7a066c71f019a)) (q (w 0x40f2c7e1094a 0x30f20f3c62f0c86 0x269449641eb8c12 0xe6c0f080010016) (w 0x24b440184ac8017 0x18bc2b38077011e 0x1824047c327174e 0x79c49782f90016))) (q (q (w 0x1c7a0f6c39b03c2 0x37e40f6835d17da 0x2c04780130b72 0x7840f3892f05f2) (w 0x2e1cd892d0666 0x2c047c00300c5 0x26940f08327038e 0x203c4d283108017)) (q (w 0x1ec0f0c01f0b72 0xaf4198407b8002 0x5d405f41e79056 0x18bc321800b03db) (w 0x134406c84468017 0x18720bfc52302fe 0x37e2f480df0642 0x3220f7c00b0666))))) (q (q (q (q (w 0x6c40b781f58012 0x40fa41b18002 0x22042fe871283eb 0x1f0421a850109e6) (w 0x18d40098d4f0002 0x32419981b10c76 0x32415e859a8193 0x6c600087c10f9e)) (q (w 0x5b20fec16f0991 0x13cc1b482038002 0x153c0fe86350026 0x2c19981b103de) (w 0x4a0d8c0c90f9e 0xccc26486350136 0x34f443687d30016 0x1f043e780c90362))) (q (q (w 0xda407240c98002 0x4a072cbfd084a 0x30a0d8c63509f2 0x18d449780c38666) (w 0x18d410880c903aa 0x32649780c903aa 0xe600080090071 0x400480b903c9)) (q (w 0xd7c00e880c83fb 0x7f405f811f0b72 0x7600080090172 0x2408fc9a50ebd) (w 0x2e400e81ed0002 0x62200ec0010012 0x626589866308ca 0x12920fec4650201)))) (q (q (q (w 0x7c00080090172 0x7b44d2401d803a 0x2405c801d0ebe 0x79c4d2401d8002) (w 0xc3c3298d2d003e 0xccc0008009003a 0x14fc470401d8192 0xccc0b7800103ca)) (q (w 0x32920f3c01d0016 0x16442c383dd07b6 0xa241e083570be6 0x40c4813b0b72) (w 0x2c0f7854f0802 0x1c7c28082e88313 0x4fc0a683b108a6 0xccc0c481430b72))) (q (q (w 0x50e0f3801d0192 0x62631a853f0025 0x7400583330286 0x79e4d2894a8287) (w 0x50c0f3853f11c5 0x2694199816f0002 0x7f20a1c01d0016 0x7142608b130bb6)) (q (w 0x50c20080c501da 0x50e199800b003a 0x50c0f0c1e10105 0x50e00e816f0002) (w 0x40b680e502f5 0x153c005833302de 0x50c0ba801d03de 0x400480f68287))))))) (q (q (q (q (q (q (w 0x40a1806c81ef 0x1b404d88e080db 0x400e800b0666 0x5ee283808480db) (w 0x2a60a18d3d0151 0x50c69e8141017d 0x7f60a1821083cf 0x179205ec0bd0e3d)) (q (w 0xa243d2420f8a0e 0x7f42dc800102f6 0x7403680a903ce 0x7f42dc80bd0192) (w 0x86e064806d03ce 0x25740bd8457095d 0x71436681d102a6 0x2a400e80c50006))) (q (q (w 0x34439040a98436 0x79c03680a9018b 0x2a610d811f0436 0x18d4009800b0135) (w 0x2a6054801d0666 0x2a40ba81430255 0x2a40ba81fc823f 0x50c6be829e8257)) (q (w 0x4ac054806d057a 0x1b406482bd0f4a 0x3443af412b8152 0xccc28080e50e42) (w 0x20dc036801d0016 0x2fc31a80130286 0x34f4199811f0256 0x7605481750286)))) (q (q (q (w 0x34f400081ed03c1 0x740ea86350286 0x418781e4803b 0x238427c88fa80db) (w 0x400e833300da 0x244d2821880db 0x2a619981270002 0x252c64585a50165)) (q (w 0x18d42a789a50dee 0x337402940b38cfe 0x18d40598dfb18ce 0x13e428680130716) (w 0x2a40f78401134a 0x2c1998001024e 0x34f401c400b803a 0x1b406480d30016))) (q (q (w 0x2c10840a98016 0x34ec543813e8167 0x16e4229871e81a3 0x50406281410766) (w 0x13e400981a301a2 0x2a40f480b30666 0x32400e806d0016 0xccc05481b1134a)) (q (w 0x34b4159406d803a 0x1b400080090172 0x1b40ba813a8153 0xccc05481b10152) (w 0x5d4061401d803a 0x1b40ba821100da 0x76064801d007a 0x7403d8d3d0106))))) (q (q (q (q (w 0x30a005c9a50016 0x5d400e81d50c6a 0x75431a82110016 0x2e0058175003a) (w 0x45c3ef870301ed 0x76000830f0016 0xe201ec117017d 0x3d4087406d8c86)) (q (w 0x2c00181c70d7e 0x2400e83270636 0x37b419981f50002 0x42c2db80010012) (w 0x2694005800100da 0x16a4541809680db 0x37b424d821716ca 0xc9c005801d0736))) (q (q (w 0xccc18d806d03ea 0x4bc00080090ec6 0x1b64d2806d0016 0x66203dc68f0ec5) (w 0x1bdc1eb8b670906 0x1ec6f6810f027a 0x1d3c3ab831b1a5a 0x45c00080090666)) (q (w 0x2694036800b003a 0x25e08585b680f7 0x2c00080a300f5 0x16a4266809e80f7) (w 0xeec5b283030646 0x37b424d819916ce 0x4f418d8763017e 0x7408b80010012)))) (q (q (q (w 0xccc03d812700da 0x2a036c9a50016 0x1b603d806d025e 0x45c00080090495) (w 0x18203dc06d0016 0x35ba030c6430666 0xbc4036801d0bc6 0x218400e409f8086)) (q (w 0xbec44480268153 0xa14199800b195e 0x1b44db807b003a 0x2a41d5801d06be) (w 0x45c06b8039013e 0x3a454b40278016 0x4cc271842703a6 0x1e6c214842d0026))) (q (q (w 0x63c0c3825904ae 0x12ac2c18b05128e 0x1bdc1eb8ca50906 0x263c09e833300fe) (w 0x1f344c78245105e 0x9c65a85c112ae 0x7400581170002 0x6fa013c07b00da)) (q (w 0x7c00080610ca6 0x45c013810d017e 0xf2013c06d0016 0xe60058333024e) (w 0x34540a581d70199 0x7401c85c10f9a 0x2c013807b00da 0x55a013c0fd003b)))))) (q (q (q (q (q (w 0xb14009841901fe 0x7400583330e9e 0xf601389a50f8e 0x93c5f68bfd0a25) (w 0x6e40ca81bd0b52 0x2fa030c57f0ae2 0x9c03083270312 0x5bc0058333007a)) (q (w 0xd5c6824027803a 0xbb410e861513aa 0x4f419381a70ae2 0x4a4013403d8afe) (w 0x9e00e816f0016 0x3bc00985010e3d 0xbe41998ca70ac2 0x2dc2df80df1aa2))) (q (q (w 0x1b6199801d0a9e 0x4f403689a50951 0x1b6005801d196a 0x1c7c280860917d9) (w 0x16fc06f806d06ba 0x42a78de1016e 0x1b6013801d0666 0xf43e387810e25)) (q (w 0x157c2d48bfd0026 0xbb430a8d0506f6 0x1842b781ad0852 0x15fc09e8333064e) (w 0x1a4201ec00b003a 0x87402982ef099a 0xd5c2b08cd105e2 0x14fc009857f0be6)))) (q (q (q (w 0x269466f807b8666 0x1b401e8637027a 0xf0203fc01d0016 0x15fc2f98357052e) (w 0xa041bd86e0813f 0xd0c07982f10e3e 0x27c1ab813d068e 0x4c03f85c10fbe)) (q (w 0x15fc01e85f30a7e 0x4013867b00da 0x9e00e800b0666 0x9c00e8c9f0015) (w 0x7400580271c0a 0x740b78083004f 0x1b42df80b680db 0x3454013801d003e))) (q (q (w 0x1b601381a90016 0x9c0d48d150079 0x270a01ec00b00da 0x2924041810d134a) (w 0xf42008a9d17da 0x400e816f004e 0x9e108801d8016 0x341c6d5403d8592)) (q (w 0x35440008de1003a 0x32d440c804480db 0x1ce039869a808b 0x1ca03fc2c10f49) (w 0x70453540738672 0x1a6c039834901f6 0x1dec40b86fd00fe 0xd6417c80450b7e))))) (q (q (q (q (w 0x26946f6404586b6 0x42c036804500e7 0x46f08d510016 0x7469e82c91b56) (w 0x376a022c03d196a 0x43413b85bf134a 0x4022801f007a 0x7c0978044803f)) (q (w 0x26fc687401f8016 0x40048072808b 0x11201ec03d196a 0xccc1e5806d81c2) (w 0x7c2a7801d0016 0xb14009401f807a 0x7c19980270c6a 0x1d92013c00b0072))) (q (q (w 0x43404b4039934a 0xe201ec10d134a 0xe60008009003a 0x400483330289) (w 0x269407b81f50072 0xe42e081f88073 0x4013801d0666 0x9c005803d0073)) (q (w 0x4bc01c403d8002 0x148201cc00b007a 0xec02a403d88e2 0x1d4407f832705f2) (w 0xee19982c50026 0x22fa039c15317e9 0xec64480030b5a 0x1f043a887db01fe)))) (q (q (q (w 0xccc16280130002 0x2c01c857f00e6 0x12ec01e403b803e 0x73c5848b3b007b) (w 0x4c00188bb0ede 0x15fc2b78333058a 0x2c01c801d064e 0x15203fc74f003e)) (q (w 0x26fa041c3270112 0xaa423e403d807a 0x2262bf8a7f15e6 0xc35f815b0079) (w 0x9c33d807f0106 0x15bc03982c50026 0xc9c02a80890afe 0x2c00e801f0072))) (q (q (w 0x14c4558407f8666 0x1f543e387310107 0x10f401c801f0016 0x1d1204bc001003a) (w 0x27e40a87650426 0x2a64e58bed0e11 0x1d5c39485311731 0x25c04f80330152)) (q (w 0x154044849100fe 0xb14009801d064e 0xccc00f800b0072 0x81402a40338076) (w 0xc2d6807f8416 0xa1a039c57f00e6 0x97c59d82ed010e 0x37ba044c57f0272))))))))) (q (q (q (q (q (q (q (q (w 0x12c2398385042a 0x7c00e800b0666 0x58c00081fb0072 0x141c26a8d0506ae) (w 0x22424889bf0942 0xb14085803b0066 0x2c01c801d0002 0x28a019c9a5003e)) (q (w 0xce019800b0002 0x249c0ac84bd137d 0xc39e85ad02da 0x20c45cc83270a62) (w 0x4340cd87df0f9a 0x401985c112ae 0xe4013801d0666 0x138a019c01f0016))) (q (q (w 0x9c33d80bb10f2 0x10a428682c50026 0x126c2bf8af30486 0x2c199801d0066) (w 0x1f3200fc039003e 0x170420d87df017a 0x15140d4850d003e 0x9c00e80010936)) (q (w 0x2e019800b0072 0x240058e0f0e99 0x16a00ec9a50002 0x9e707801f8016) (w 0x37a019c2f50275 0x9e00e80270a9e 0xe60718a1d0de1 0x1efc2a78325028d)))) (q (q (q (w 0x9e707800b004e 0x383c01dc00b0081 0x2dd4067876a8097 0xc39b88810872) (w 0x1ee401c800b00b7 0x74013804b0f62 0x128413140398016 0x2c000848a8113)) (q (w 0x25c0448084812f 0x5bc01c87bf0766 0x12c3d480010f56 0x383c005801d004e) (w 0x9e7078034803b 0x1d2200ec00b003a 0x30405f403982de 0x21659587648097))) (q (q (w 0x1434232819303ed 0x142446484c1187a 0x1bc464781928113 0xec04487bf0022) (w 0x1cbc3a68009029a 0x43d5801d0132 0x269400587b70f52 0x7600580271c1e)) (q (w 0x2c3da85d10f6d 0x12f402b80448113 0x37c3df80110292 0x2408586f10112) (w 0x1ea400087ab003a 0x24c005854f0f6e 0xd4402740118016 0xb144e481190076))))) (q (q (q (q (w 0x4005874d0012 0x1cba044c011003a 0x1efc5cc853100e6 0x1ea43d5801d0112) (w 0x1d34004803b0022 0x70a039c0010016 0x13c5798bdf0a1a 0x126c04c85030316)) (q (w 0x197408c80730f62 0x1714000874d0012 0x442ad800b003a 0x9c70789a50076) (w 0x19043a640118016 0x1d6c2e18640803b 0x2c3a68c690022 0x642013c0010012))) (q (q (w 0x4400587b50b86 0x9e01383f5024e 0x443ae85c10039 0x7600080090016) (w 0x74311810911d9 0x2401387630e9a 0x1d72004c00b0002 0x1c0c008401d8e06)) (q (w 0x35043db803b0306 0x2fa013c00b0f7a 0xfd4013403b92ae 0x80c00840098012) (w 0x240b78550804f 0x4ec004404f8022 0x226038801680e7 0x1f2049c4f90c1d)))) (q (q (q (w 0x1f6004816f0002 0x1ce008817500e5 0xeb41d78249171d 0x9ac3bd8817080a) (w 0x35dc6a4862b057a 0x440ba800b00e6 0x22027c07d009e 0x141436140338066)) (q (w 0x9c014800304de 0x13e027854f0012 0xca03ec7a51061 0x451d4033809e) (w 0x46c253404f8022 0x72204bc001064e 0x9bc224854700a6 0xa400188bf060e))) (q (q (w 0x1f843ef804f012e 0x9c00480010f82 0x452027c0330022 0x295403b821d00e2) (w 0xc9c3168ba71392 0x1cc00881750012 0x1bca039c033009e 0x5c0ec80710bca)) (q (w 0xc1c22483230942 0x2401480030ede 0x1f243b68011057a 0x1cc0198175004e) (w 0x14a03bc011009e 0xc3204bc3070892 0xc04b820b0412 0x1cc04bc4010052)))))) (q (q (q (q (q (w 0x81a04fc009004e 0xa8403880750bca 0xc8c250807d04d6 0xc0b283070892) (w 0x5d400480290002 0x1dc04f8011057a 0x1cc0278033004e 0x2404b8026809f)) (q (w 0xa4027808e80e7 0x29a027c009004e 0x213404b8d8d03fe 0x1d74303826b0eca) (w 0x13c3a787510ebe 0x240b780010066 0xd02019c011004e 0x214c018800902de))) (q (q (w 0x7aa027c0010066 0x1c004804f174e 0xa3a027c033064e 0x141c6e8817d012a) (w 0x146c08380d902b6 0x16dc0d480290006 0x18a03bc9c306ea 0x2ac00180770ada)) (q (w 0x24014816f009e 0x9ac013823902ea 0xcc026801110a6 0xc0aa404d8002) (w 0x4026804f9386 0xcc11c80090052 0x411c8037004e 0xca01bc033004e)))) (q (q (q (w 0xdc008875d03be 0x9c01489b1009e 0x28400080330012 0xce00480010066) (w 0x240088cb50275 0x1c400d8124806f 0x2ff4248845708fa 0xdc315860f0d86)) (q (w 0x2401380290006 0xd34090401b8066 0x182419380550ade 0x11f2026c2c50afe) (w 0x333457982b10112 0x17040ec86f3093e 0x1db43e487cd0f82 0x292027c0110002))) (q (q (w 0x36a031c009058a 0x4e463d82ed139e 0x14c439e815b007a 0x255c3ef88311732) (w 0x81402780630b82 0xc9c02a8ad90ade 0x1342bf80290006 0x9c01980110036)) (q (w 0x1b200dc0010012 0x9c039854f0246 0xf600d80330012 0x2c244df8acd1629) (w 0xc1c22483230942 0xa4001807f01ce 0x156579847c809f 0x12441588af30fa1))))) (q (q (q (q (w 0xf2031c57f15f2 0xcc013801b009e 0xe4004401b8012 0x4400d875b0b86) (w 0x11f415d89dc8073 0x1afc02884590dd2 0x1ac3868bfd137e 0x226c05f82f10676)) (q (w 0xe403987650766 0x1d6c2e1875d04d6 0x44013802902de 0x1d443a780090066) (w 0x7201cc01b0002 0xe402782c51b1a 0x9c004816f0036 0x59a00dc0330022))) (q (q (w 0x24c01b4039813a 0x4c201bc0090036 0xc9c6c581f30072 0x2ed453f804d15e6) (w 0x9c00080370afe 0x6c24d80090022 0x327c00440378066 0x23201ec0330036)) (q (w 0x8c455380911c4e 0x4c404e8a9f06e6 0x2924232810105da 0x29fc281836b0a1a) (w 0xf41628bb5162a 0x9c0148001006e 0x6c24d80090022 0x3428d401b8066)))) (q (q (q (w 0x141c30280510a52 0xc4429834117da 0x1b8c24f89c30052 0x273c0c2400d8b6e) (w 0x2fb4176832f00ce 0x342bf81391a0a 0x16dc1ba849f0dc6 0x5bc00089c31362)) (q (w 0x6a40048033004e 0x400d80a10036 0xfd400f400d8012 0x37c3df401b801a) (w 0x1eac3d487b90c0e 0x24008800b0002 0x341fa854f0036 0x16c045876a8037))) (q (q (w 0x2c004800d0006 0x7c0678160803f 0x1ee430387bf0082 0x2c00087ab0f52) (w 0xfd4008801b0012 0x1b5c2bc401b801a 0x944201401f8f6a 0x153c0a78d0506ae)) (q (w 0x10420080df0a8e 0x43d5800902de 0x2c3db85c11952 0x201c02b40278022) (w 0xa63db85c1058a 0x2c2439781590979 0x1045cc80630a62 0x9c3df8029003e))))))) (q (q (q (q (q (q (w 0x1ec465487b70b82 0x2c00087ab0f52 0x6c006816f0022 0x600683f50012) (w 0x2c3da85c30095 0x4004816f0022 0x152008c00d07ea 0x109c11a8131033e)) (q (w 0x6c24d857f0a06 0x2400080110a12 0x2c0068397001a 0x263cc81d48003) (w 0x2e2548c2f0271 0x2006c38d0001 0xbac000401187ca 0x7e1e480008037))) (q (q (w 0x2013c3090001 0xe8c000402982be 0xce1d480008063 0x201bc3cf0001) (w 0x2dc4000403d87da 0x1361f880008097 0x2027c3a70001 0x2f4c0004051873e)) (q (w 0x18e2ca800080b7 0x2035c5b50001 0x2ab4000406d8b9e 0x1de2fa800080e7) (w 0x203ec60b0001 0x1b2400040898d26 0x2364fd80008117 0x2047c0f90001)))) (q (q (q (w 0x10ac00040919316 0x2560ed80008127 0x204bc27b0001 0x10dc000409f965e) (w 0x1600280008147 0x2052c3cd0001 0x3401f400183e2 0x192c1af87e6801b)) (q (w 0x29e1678718807f 0x1d42018c0310b21 0x2a63b1874d1a2e 0x263a059c64b0fcd) (w 0xc42f4403f807e 0x2de01b817e8063 0x6a405089b11386 0x6ac02540bb800e))) (q (q (w 0x203205ec0b519ca 0x1c7c4c782f31406 0x72c3ef868b00c2 0xed42e0829902ea) (w 0x4419380bd0096 0x1a4011811c8183 0x3bc07f871f0026 0x3041da85c1032e)) (q (w 0x7419380bd0096 0x10405a804b0c5e 0x18bc0f6804a8047 0x94c0dd4069816a) (w 0x280a05aca551862 0xa644ab87df131e 0x3fc0cb83b50b82 0xc9c0cd80b50026))))) (q (q (q (q (w 0x133460140c18096 0x3045f88609084e 0x12c19380b50026 0x4405e802300d2) (w 0x306145876480d3 0x8c025862f00d2 0x1a60ec86f08047 0x8e01e80230081)) (q (w 0x26c200fc01f0c39 0x10605080bb0052 0x62050c029016d 0x8c0d48011008e) (w 0x1c9c17987068033 0x26c405089c2808f 0x8c00381a90032 0x149200cc0230082))) (q (q (w 0x133403940418052 0x1222039c9b1084e 0x1cc5d381690a22 0x10422b83270ee2) (w 0x8c4d880190156 0x28401e80bc8143 0x24c011856b0143 0x4405080230352)) (q (w 0x115c5f280728127 0x125424f80190082 0x2f401189b10126 0x125424f8545007a) (w 0x4404980230352 0x192400c876480e7 0x434004401980e6 0x26011804b0032)))) (q (q (q (w 0x8c0ea862d015d 0x6ca00cc01900e6 0x642b587fd0572 0x2600880230012) (w 0x66a00cc531192d 0x22011c04b00c2 0x1a740b54009809a 0x2411781b3012e)) (q (w 0x22e04580ec80e7 0x1212049c0090a7d 0x10041308095812a 0x286077800c812f) (w 0x1f6a055c6cb0ec9 0x152c26140af8d8a 0x1af405f40b78f62 0x3bc319800c8177))) (q (q (w 0x1d4438a87ab0fba 0x241b88666817b 0x1eac05087dc8187 0x20d455e81a48143) (w 0x1f92062c7b90e42 0x1c543d587dd0092 0x126009819d171e 0x1642064c0510cc9)) (q (w 0x55a052c009014a 0x1c543d587db01de 0x33621a803d0ea2 0x6740258001171e) (w 0x32a067c009007a 0xedc1d584ef0f12 0x1c423286630cd2 0x14dc19e8a2d1186)))))) (q (q (q (q (q (w 0x2d421a80a5019e 0x296004804b007a 0x2401e80bd0095 0x32e0288590817b) (w 0x2942a784010bdd 0x28438a40cf8012 0xf4441804b0ea2 0x6740258b8f0012)) (q (w 0x405280cf007a 0x2410640018012 0xeac06180428143 0x2843b188610d1e) (w 0x15c162804b016a 0x65a052c009007a 0x3a405281cd02e6 0x2402582cf1516))) (q (q (w 0x32406a40a5886a 0x2e205ac009137e 0x33402b80a5041a 0x4004803d058a) (w 0x405a88c3171a 0x6845d08026814b 0x24c00182cf0b12 0x153c26d82cd137e)) (q (w 0x60048001014a 0x93c17782871879 0x7c01e8097070a 0x65c47140938012) (w 0x40425884e100e2 0x198c065846500a6 0x100404984c51492 0xf4000838b0026)))) (q (q (q (w 0x5e43ed40938012 0x29601e87510f56 0x5d43d789af0029 0x36fc3de40b58096) (w 0x2d402587110f72 0x6741c58013014a 0xf4000809310fe 0x1f40108136814b)) (q (w 0x10b417781af08fe 0x29429b84c50a2e 0x4004804b0126 0xc44638b128043) (w 0x842a780938802 0x12406240a58012 0x4c0258021014a 0x31b2010c03d0002))) (q (q (w 0x1dc05788850906 0xf4009817100a6 0x19fc2008d051876 0x2441c240498012) (w 0x1bc423b80bf0dc6 0x1004682803d00f6 0x6c044803280a7 0x127c1c2808f19f6)) (q (w 0x14c31a86f10dc6 0x19fc0ae80491866 0x12c03080130006 0x242008d05007a) (w 0xf4000838b0016 0x13c2ed401b8042 0xce004842703ba 0xcc2d4805b118d))))) (q (q (q (q (w 0x400d85148067 0x220412c80388093 0xe6211842d12a2 0x133433380510645) (w 0x28c01c851719da 0x12c00d80491a2a 0x6e01080010012 0x25c1c289bf18d9)) (q (w 0xf461d806b0b1a 0x153c01080010012 0x428a40398036 0x60404f40498072) (w 0x103c01b80290dee 0x111423f809d03ee 0x145c05189d300fa 0x153c0008063158a))) (q (q (w 0x12429b84211a2a 0x8401c801b0012 0x403989c28003 0x6e004809a8003) (w 0x4c3a888e104b9 0x2fec3d740218716 0x18d4025817508de 0x4c31a825c8073)) (q (w 0x2d0c0364049807a 0x115442b848319f6 0x287439786f10082 0x1ec43db87bf0f4e) (w 0xc01e80490f72 0x1bb438540498012 0x6c1c580210092 0x1260258001007a)))) (q (q (q (w 0x1c403a888d0de9 0x1d4445f8439032e 0xe411f835480a7 0x1bc201cc04b0c6a) (w 0x1efa02dc48319f6 0xe43dc80990ce2 0x1f4029804b007a 0x402580030092)) (q (w 0xf400d838b0026 0x1c402a40498012 0x8601e802080a7 0x15602783870a45) (w 0x4c01187af002a 0x56004803d058a 0x1cbc24f8af30081 0x1ec461987a70de2))) (q (q (w 0x106009863511ce 0x1bfc0cb849f00a5 0x30cc02080150b82 0xf4025857f058a) (w 0x1f455f807e802b 0x242bf849b15e6 0x5414640418006 0xb141c580210082)) (q (w 0xf402580490002 0x1edc36587be802b 0x1b5c05e80390043 0xf4025801b0026) (w 0x11201cc0150002 0x153c07080418036 0x5400080090072 0xf420e87aa802b)))))))) (q (q (q (q (q (q (w 0x1f940ce804b01e2 0x1eac077801511f6 0xe63a88715007a 0x2ec3d7841d0d59) (w 0x67400080a10716 0x11601c803d002a 0x126004803d0451 0x5cc44c4053802a)) (q (w 0xf421a871f0f6e 0x1eda030c04b0b82 0xe2c2e0871f020a 0x11433b84dd00c2) (w 0xe401e804b00a6 0x1d7447780aa808b 0x54000804b008a 0x153c0534045807a))) (q (q (w 0x2400a80450002 0x220c06e87ae80a7 0x14c00980bb007a 0x220c01c819d0002) (w 0x14e01e8015008a 0x1ed438e80ef0209 0xe402580530b86 0x12a01cc03d008a)) (q (w 0xe400ecd47003a 0xf400a80451106 0x1b2c3ef40158002 0xf4003887f0096) (w 0x270c03780010fce 0x17040174039802a 0x4025823f0e3e 0xf44e1806f000e)))) (q (q (q (w 0x30400a8039036a 0x1c4e1806f10fe 0xf40258001002a 0x20a2000c011009a) (w 0x3fc006400784b6 0x1434000400d8026 0xbe27d8000802b 0x1ba415d80150151)) (q (w 0x100460b80948073 0x7e0008009003e 0x140400988e10459 0x2a745f640458002) (w 0x14e00080090802 0x18601480090bf1 0x2400080eb0d19 0x1c4527895c80d7))) (q (q (w 0x10c0018027140a 0x4c31a80bf0012 0x1b602581750036 0x7c03680b7056d) (w 0x1b6000804b02ea 0x20a02ac00900a9 0x170420d873d126e 0x4c029804b026a)) (q (w 0x8c02a80430036 0x18d402a80430076 0x1b4011801b0026 0x73c5f6403b8096) (w 0x184009806d0002 0x143c6ff403b8076 0x153c004809280ab 0x1c00d800c80db))))) (q (q (q (q (w 0x1b402580090cea 0x6c02e40078076 0xec0258cb5000e 0x1c0358040800f) (w 0x11401d854f01c2 0x83c52d40078012 0x5c000804b00e2 0x17043d987b9057a)) (q (w 0x2ac2006c04b0f6e 0x322a00bc531077e 0x1b440f1806505c6 0x242bf80870046) (w 0x5c39780690002 0x1da400680530f7e 0x1edc2e087ab0f66 0xc402a400d8096))) (q (q (w 0x439780190f7e 0x153c3db87b10f56 0x164200cc7b90012 0x2cac3df401b806e) (w 0x1edc3dc80190036 0x6600480570dae 0x1b5c00c806b0175 0x15c2e0800d0a9e)) (q (w 0x12c00387b10f6e 0x140447140078012 0x1d7c00f87651656 0x36003875d0002) (w 0x12c0e68061018d 0x5c394800b1a8e 0x1d44006800b0eca 0x212005c0070eae)))) (q (q (q (w 0x18cc3ae875f00da 0x4f4254400d8eb6 0x1d6c319800d0222 0x1c0e6874d0016) (w 0x8b400940078096 0x9a005c8fb0142 0x2423d81130006 0x2e6c0ee400d8002)) (q (w 0x25745a687050932 0x10e4502807100ea 0xc05a813706be 0x24006801301fe) (w 0x10c00286750096 0x1243d7400d8016 0x12c0ba800b001a 0x287402d400b800e))) (q (q (w 0x1ee4002813716be 0x1daa006c7bd0006 0x120c2858cfb00fa 0x341eb81b703b2) (w 0x5d400481830006 0x1eac3d987690096 0x1ee400387bd0f62 0x21b45fd400b8016)) (q (w 0x9e411d400d8d5a 0x5e004804f00a2 0x102a00cc18d0ae9 0x23411d401b87fe) (w 0x2416780170bb6 0x108c2168176802f 0x3fc0cb80710066 0x5e00580170026)))))) (q (q (q (q (w 0xffc4c888cd1595 0x160400c401b8036 0x6c01989bf16ea 0x2440278051119e) (w 0x60c347804b0086 0x1ef43d5800b0012 0x5c3db85c1000e 0xfc356400b8096)) (q (w 0x2403c84fe802f 0x21fc11640198002 0x6600380190026 0x1af42e08183017d) (w 0x12c00c87b70f7a 0x2e00580070012 0x52421788c703b9 0x240128a5f0056))) (q (q (w 0x2c40f184668037 0x29141268215015a 0x4016804b02a2 0x6e00d88b6803f) (w 0x24011c46101d9 0x115c0318426804b 0xac21780250a3e 0xb400f801b01d2)) (q (w 0x287424186f1166a 0x1ec42a780011086 0x240218027000a 0x185c034401b8006) (w 0x1ee403189bf00b2 0x153c02180270036 0x1da4025800b196a 0x6400387ab0f66)))) (q (q (w 0x1ed430880030012 0x12c65a80190f7a 0x8200cc0070016 0x640538013045a) (w 0x220c025854f0012 0x40a005c0070016 0xcc5b38581092e 0x10e45c7875f027a)) (q (w 0x1d3402580030d7e 0x24400282f11772 0x1a3c3a6804b0086 0x2e43a8804b039a) (w 0x663b1831b0e9a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,152),(1,139),(2,1204347),(3,9187487460589219069984),(4,115),(5,8265006136216495849503),(6,623996742055638899430561013792),(7,657604719695413264),(8,193),(9,14362787926),(10,2040033),(11,9298276011418573021239),(12,76473708540477049854492702),(14,138549069266974),(17,9335002860885980102770),(20,1286299),(23,1843415),(26,12214255649),(27,16980091037),(28,4564017584808666043560696094130206),(30,183),(33,1458299),(35,1135030809477185552),(37,46),(38,159),(62,1204338),(69,1139510773296545906),(89,1135012667468898368),(92,136347428249630),(95,8188248174),(134,123152751779873),(136,1134993975435706398),(200,1117019163639890030),(203,17594266599438),(229,648579372391063567),(234,704545),(236,272377034186562443665748516881),(238,112163609067634),(256,6715092272221681606670),(279,105563720744993),(377,15100747921),(434,4464404830053214715921),(478,9298167925027515932703),(513,35738154893344),(537,475423986523432632772171399199),(579,67706930294907139951525921),(653,67706930159792552986853409),(667,139103322120306),(731,1008911880251637793),(783,15100747809),(862,138550679920694),(983,67078129041473),(1022,132506251927705),(1087,136353804632183),(1179,1134992875118403645),(1198,127007552815239),(1561,292759816382890001),(1626,15435948079),(1690,110510650540167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2574519 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x6e3a680b90039 0xf4003800b0032 0xa40118522800f 0x8bc1de8043000a) (w 0x34d2005c0070012 0x19c28d81dd0102 0xdc03e848700be 0x1c11780290b6e)) (q (w 0x2c05f40198012 0xd431a804b021a 0x442005c00703aa 0xd431a800b0032) (w 0x12c003810d03aa 0x240454007807a 0x1f7a002c0050086 0x192c49b400b8166))) (q (q (w 0x3461987fd008e 0xbc00980ff0806 0x4b40258015002e 0x2c35e80070002) (w 0xd943b14005800a 0x1d3417986e9002a 0x402580050ea2 0x10cc0094005800e)) (q (w 0x1d44ae800e8017 0x65c001853700e2 0x4179804b01fe 0xbc009800900fa) (w 0x17040ec4003800e 0x1da43d987b70de2 0x12c017800b0006 0xe003800105e6)))) (q (q (w 0x2a004c02f000d 0x642005c04b0f5e 0xc00a804b196a 0x1d42001c007000a) (w 0x12c17980030072 0x1a001c0070002 0x72c100400d802a 0x2005c00b0b82)) (q (w 0x21fc005800705e6 0x12c00680090026 0x5400d4005800a 0x187c0038003000a) (w 0x13401e80070002 0x22 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  intro h95 h97 h103 h108 h109 h110 h114 h117 h184
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4120,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1628 u31 31) u160 160),Z2977⟩,⟨(R u103 Z333 103),(R u82 Z1103 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨Z532,Z1268,(R u108 Z2259 108),Z3914⟩,⟨(R Z721 u110 110),Z1439,Z2679,(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4153 u117 117),(R u65 Z126 65),(R u65 Z126 65)⟩,Z924,(R u98 Z1735 98),(R Z3017 u114 114)⟩,⟨Z392,(R (R Z1153 u31 31) u151 151),Z2051,Z3328⟩,⟨Z557,(R u82 Z1319 82),(R (R (R u109 Z2324 109) u110 110) u111 111),Z3936⟩,⟨(R u95 Z762 95),(R u95 Z1476 95),(R Z2726 u181 181),Z4030⟩⟩,⟨⟨(R u1 Z206 1),Z967,(R u34 Z1811 34),(R u108 Z3111 108)⟩,⟨(R u65 Z437 65),Z1196,Z2106,Z3632⟩,⟨(R u108 Z606 108),(R (R Z1362 u31 31) u155 155),(R (R Z2460 u44 44) u176 176),Z3958⟩,⟨Z789,Z1528,(R u63 Z2821 63),Z4050⟩⟩,⟨⟨Z277,Z1021,(R u34 Z1916 34),Z3221⟩,⟨Z504,Z1226,(R (R Z2193 u44 44) u171 171),Z3866⟩,⟨(R u109 Z657 109),Z1404,(R Z2615 u179 179),Z3978⟩,⟨Z813,Z1548,(R Z2933 u185 185),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4133,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z864 65) 82),(R u95 Z1633 95),Z2992⟩,⟨(R u103 Z342 103),(R u82 Z1115 82),Z2029,(R u63 Z3268 63)⟩,⟨Z542,Z1280,(R u108 Z2266 108),Z3918⟩,⟨Z725,Z1444,Z2690,Z4012⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4157,(R u65 Z130 65),(R u65 Z130 65)⟩,Z940,Z1746,(R u63 Z3025 63)⟩,⟨Z400,Z1161,Z2055,Z3489⟩,⟨Z562,(R u82 Z1329 82),Z2341,Z3940⟩,⟨Z777,(R Z1498 u125 125),Z2793,Z4034⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z972 18),(R u98 Z1829 98),(R u63 Z3125 63)⟩,⟨(R u65 Z446 65),Z1202,(R u34 Z2122 34),Z3690⟩,⟨Z618,(R (R Z1367 u31 31) u155 155),Z2499,Z3962⟩,⟨Z793,Z1533,Z2897,Z4057⟩⟩,⟨⟨Z289,Z1037,(R u98 Z1943 98),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨Z512,Z1230,(R u108 Z2200 108),Z3897⟩,⟨(R u109 Z664 109),Z1423,Z2623,Z3983⟩,⟨Z817,(R u127 (R u95 Z1588 95) 127),Z2946,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4138,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z902 82),(R u95 Z1640 95),Z2998⟩,⟨Z347,Z1126,(R u103 Z2040 103),(R u63 Z3272 63)⟩,⟨Z546,Z1286,(R u108 Z2270 108),Z3923⟩,⟨(R (R Z745 u31 31) u143 143),Z1455,(R Z2694 u114 114),Z4017⟩⟩,⟨⟨⟨Z175,(R Z4161 u117 117),Z175,Z175⟩,Z952,Z1780,(R u63 Z3035 63)⟩,⟨Z404,Z1182,Z2064,Z3496⟩,⟨(R (R Z588 u44 44) u140 140),Z1337,Z2345,Z3945⟩,⟨Z781,Z1503,(R (R Z2800 u114 114) u117 117),Z4041⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z999 82),(R u108 (R u98 Z1840 98) 108),(R u63 Z3137 63)⟩,⟨(R u65 Z452 65),Z1215,(R u98 Z2152 98),Z3773⟩,⟨Z630,(R u95 Z1379 95),(R (R (R Z2539 u97 97) u114 114) u117 117),Z3966⟩,⟨Z797,Z1538,(R (R Z2906 u119 119) u128 128),Z4062⟩⟩,⟨⟨Z300,(R Z1071 u117 117),(R u103 Z1985 103),(R u63 Z3234 63)⟩,⟨Z519,Z1235,(R u108 Z2250 108),Z3901⟩,⟨Z702,Z1428,(R (R Z2642 u119 119) u123 123),Z3988⟩,⟨Z821,(R u127 (R u95 Z1595 95) 127),(R (R Z2959 u123 123) u125 125),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4143 u117 117),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z910 82),(R u34 (R u1 Z1666 1) 34),Z3010⟩,⟨Z383,Z1139,(R u103 Z2044 103),Z3318⟩,⟨Z551,(R u18 Z1293 18),(R u108 Z2274 108),Z3929⟩,⟨(R (R Z750 u31 31) u143 143),(R (R Z1470 u31 31) u157 157),Z2713,Z4023⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4165,(R Z191 u66 66),(R Z191 u66 66)⟩,Z963,(R u103 Z1791 103),Z3075⟩,⟨(R u1 Z420 1),Z1189,(R u109 Z2096 109),Z3546⟩,⟨(R u108 Z598 108),Z1349,Z2435,Z3952⟩,⟨Z785,Z1510,(R u63 Z2808 63),Z4046⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1009 82),(R u103 Z1882 103),(R Z3198 u190 190)⟩,⟨Z486,Z1222,Z2170,Z3823⟩,⟨(R u109 Z648 109),Z1395,(R u34 (R u18 Z2561 18) 34),Z3973⟩,⟨Z808,Z1542,(R (R Z2910 u119 119) u128 128),Z4068⟩⟩,⟨⟨Z317,Z1076,(R (R (R u103 Z2005 103) u111 111) u119 119),(R u63 Z3239 63)⟩,⟨Z528,Z1248,(R u108 Z2255 108),Z3909⟩,⟨Z714,Z1433,Z2647,Z4000⟩,⟨Z827,(R u95 Z1600 95),(R (R Z2964 u123 123) u125 125),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4121,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z840 1) 18),(R (R Z1629 u31 31) u160 160),Z2978⟩,⟨(R u103 Z335 103),(R u82 Z1109 82),Z2011,(R u63 Z3265 63)⟩,⟨Z534,Z1271,(R u108 Z2261 108),Z3915⟩,⟨(R Z722 u110 110),Z1440,Z2680,Z4009⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,Z934,(R u98 Z1736 98),(R u63 Z3019 63)⟩,⟨Z395,(R (R Z1154 u31 31) u151 151),Z2052,Z3412⟩,⟨Z558,(R u82 Z1323 82),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3937⟩,⟨(R u95 Z764 95),Z1479,Z2753,Z4031⟩⟩,⟨⟨(R u1 Z207 1),Z969,(R u98 Z1826 98),Z3112⟩,⟨(R u65 Z440 65),Z1197,(R u109 Z2109 109),Z3633⟩,⟨(R u108 Z607 108),(R (R Z1363 u31 31) u155 155),(R u108 Z2479 108),Z3959⟩,⟨Z790,Z1529,(R u63 Z2824 63),Z4051⟩⟩,⟨⟨Z282,Z1023,(R u98 Z1932 98),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨(R Z509 u66 66),Z1227,(R (R Z2195 u44 44) u171 171),Z3868⟩,⟨(R u109 Z659 109),Z1407,(R Z2616 u179 179),Z3979⟩,⟨Z814,Z1551,(R Z2934 u185 185),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4135,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z866 65) 82),(R u95 Z1634 95),Z2994⟩,⟨(R u103 Z344 103),(R u82 Z1119 82),Z2031,(R u63 Z3269 63)⟩,⟨Z543,Z1282,(R u108 Z2267 108),Z3919⟩,⟨Z735,Z1446,Z2691,Z4013⟩⟩,⟨⟨⟨Z139,(R Z4158 u117 117),Z139,Z139⟩,Z941,(R u103 Z1777 103),(R u63 Z3029 63)⟩,⟨Z401,(R u95 Z1163 95),Z2056,Z3491⟩,⟨Z564,(R u82 Z1331 82),Z2342,Z3942⟩,⟨Z778,Z1500,Z2794,Z4035⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z981 18),(R u108 (R u98 Z1836 98) 108),(R u63 Z3126 63)⟩,⟨(R u65 Z447 65),Z1205,(R u34 Z2125 34),Z3703⟩,⟨Z619,(R u95 Z1368 95),Z2511,Z3963⟩,⟨Z794,Z1534,Z2898,Z4059⟩⟩,⟨⟨Z293,Z1038,(R u98 Z1944 98),(R (R Z3229 u110 110) u128 128)⟩,⟨Z513,Z1231,(R u108 Z2205 108),Z3898⟩,⟨Z665,Z1424,Z2624,Z3984⟩,⟨Z818,(R u127 (R u95 Z1589 95) 127),Z2947,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4139,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z903 82),Z1646,Z3003⟩,⟨(R Z377 u136 136),Z1129,(R u103 Z2041 103),(R u63 Z3273 63)⟩,⟨Z547,Z1287,(R u108 Z2271 108),Z3924⟩,⟨(R (R Z747 u31 31) u143 143),Z1456,(R Z2696 u114 114),Z4018⟩⟩,⟨⟨⟨Z184,Z4162,Z184,Z184⟩,Z953,Z1782,(R u63 Z3036 63)⟩,⟨Z405,Z1184,(R Z2086 u45 45),Z3498⟩,⟨Z593,Z1341,(R u63 Z2388 63),Z3946⟩,⟨Z782,Z1504,(R (R Z2802 u114 114) u117 117),Z4042⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1000 82),(R u98 Z1841 98),(R u63 Z3139 63)⟩,⟨Z455,Z1216,(R u108 (R u98 Z2157 98) 108),Z3774⟩,⟨Z632,(R u95 Z1384 95),(R u34 (R u18 Z2551 18) 34),Z3967⟩,⟨Z804,Z1539,(R (R Z2907 u119 119) u128 128),Z4063⟩⟩,⟨⟨Z305,(R Z1072 u117 117),(R u103 Z1988 103),(R u63 Z3235 63)⟩,⟨Z522,Z1236,(R u108 Z2252 108),Z3902⟩,⟨Z703,Z1429,(R Z2643 u119 119),Z3995⟩,⟨Z822,(R u127 (R u95 Z1597 95) 127),(R (R Z2960 u123 123) u125 125),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4145,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 (R u1 Z1668 1) 34),(R Z3013 u114 114)⟩,⟨Z385,Z1141,(R u103 Z2045 103),Z3319⟩,⟨Z554,(R u18 Z1299 18),(R u108 Z2275 108),Z3931⟩,⟨Z752,(R (R Z1471 u31 31) u157 157),(R Z2721 u181 181),Z4025⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4166,(R Z193 u66 66),(R Z193 u66 66)⟩,Z964,Z1792,(R (R Z3092 u44 44) u188 188)⟩,⟨(R u1 Z423 1),Z1190,(R u109 Z2097 109),Z3553⟩,⟨(R u108 Z600 108),Z1350,(R (R Z2456 u44 44) u176 176),Z3955⟩,⟨Z786,Z1512,(R u63 Z2811 63),Z4047⟩⟩,⟨⟨Z244,(R u82 Z1010 82),(R u109 Z1887 109),(R Z3199 u190 190)⟩,⟨Z491,Z1223,Z2183,Z3848⟩,⟨(R u109 Z651 109),Z1399,Z2594,Z3975⟩,⟨Z810,Z1545,(R Z2911 u128 128),Z4070⟩⟩,⟨⟨Z328,(R u18 Z1077 18),(R (R u103 Z2006 103) u111 111),(R u63 Z3241 63)⟩,⟨Z529,Z1259,(R u108 Z2256 108),Z3910⟩,⟨Z718,Z1436,Z2652,Z4005⟩,⟨Z828,Z1606,Z2965,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z859 65) 82),(R (R Z1630 u31 31) u160 160),Z2990⟩,⟨(R u103 Z336 103),(R u82 Z1113 82),Z2025,(R u63 Z3266 63)⟩,⟨Z539,Z1274,(R u108 Z2262 108),Z3916⟩,⟨(R Z723 u110 110),Z1441,Z2681,Z4010⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4155,(R u65 Z128 65),(R u65 Z128 65)⟩,Z935,(R u98 Z1739 98),(R u63 Z3023 63)⟩,⟨Z398,(R (R Z1155 u31 31) u151 151),Z2053,Z3428⟩,⟨Z559,(R u82 Z1325 82),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3938⟩,⟨(R u95 Z767 95),(R u95 Z1484 95),Z2755,Z4032⟩⟩,⟨⟨(R u1 Z211 1),Z970,(R u108 (R u98 Z1827 98) 108),(R u108 Z3113 108)⟩,⟨(R u65 Z441 65),Z1199,(R Z2114 u97 97),Z3639⟩,⟨(R u108 Z611 108),(R (R Z1364 u31 31) u155 155),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3960⟩,⟨Z791,Z1530,Z2859,Z4054⟩⟩,⟨⟨Z287,Z1025,(R u98 Z1937 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z510 u66 66),Z1228,(R Z2196 u171 171),Z3895⟩,⟨(R u109 Z660 109),Z1412,(R Z2619 u179 179),Z3980⟩,⟨Z815,(R u127 (R u95 Z1583 95) 127),(R Z2935 u185 185),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4136 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R Z900 u2 2) 18),(R u95 Z1635 95),Z2995⟩,⟨(R u103 Z345 103),(R u82 Z1120 82),(R Z2034 u39 39),(R u63 Z3270 63)⟩,⟨Z544,Z1283,(R u108 Z2268 108),Z3921⟩,⟨Z737,Z1447,Z2692,Z4014⟩⟩,⟨⟨⟨Z172,(R Z4159 u117 117),Z172,Z172⟩,Z950,(R u103 Z1778 103),(R u63 Z3030 63)⟩,⟨Z402,(R u95 Z1172 95),Z2057,Z3493⟩,⟨Z565,(R u82 Z1332 82),Z2343,Z3943⟩,⟨Z779,Z1501,Z2795,Z4036⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z997 82),(R u98 Z1837 98),(R u63 Z3128 63)⟩,⟨(R u65 Z449 65),Z1212,(R u108 (R u98 Z2145 98) 108),Z3756⟩,⟨Z621,(R u95 Z1372 95),Z2512,Z3964⟩,⟨Z795,Z1535,Z2901,(R Z4060 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1043,(R u98 Z1950 98),(R u63 Z3232 63)⟩,⟨Z517,Z1232,Z2211,Z3899⟩,⟨(R Z694 u142 142),Z1426,Z2630,Z3985⟩,⟨Z819,(R u127 (R u95 Z1592 95) 127),Z2948,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4140,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z906 82),(R Z1658 u128 128),Z3004⟩,⟨Z380,Z1130,(R u103 Z2042 103),(R u63 Z3274 63)⟩,⟨Z548,Z1288,(R u108 Z2272 108),Z3925⟩,⟨(R (R Z748 u31 31) u143 143),Z1457,(R Z2697 u114 114),Z4019⟩⟩,⟨⟨⟨Z185,Z4163,Z185,Z185⟩,Z961,(R u103 Z1789 103),(R u63 Z3037 63)⟩,⟨Z406,Z1186,(R u109 Z2091 109),Z3500⟩,⟨Z594,Z1343,(R u63 Z2392 63),Z3947⟩,⟨Z783,Z1507,(R (R Z2804 u114 114) u117 117),Z4044⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1007 82),Z1852,Z3177⟩,⟨Z459,Z1217,(R u108 (R u98 Z2158 98) 108),Z3799⟩,⟨Z645,(R Z1391 u123 123),(R u34 (R u18 Z2557 18) 34),Z3970⟩,⟨Z805,Z1540,(R Z2908 u119 119),Z4064⟩⟩,⟨⟨Z308,(R Z1074 u117 117),(R u103 Z1991 103),(R u63 Z3237 63)⟩,⟨Z524,Z1242,(R u108 Z2253 108),Z3903⟩,⟨Z705,Z1430,(R (R Z2645 u119 119) u123 123),Z3996⟩,⟨Z823,(R u127 (R u95 Z1598 95) 127),(R (R Z2961 u123 123) u125 125),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4147,(R u65 Z118 65),(R u65 Z118 65)⟩,Z917,(R u34 (R u1 Z1669 1) 34),(R Z3015 u114 114)⟩,⟨Z387,Z1148,(R u103 Z2046 103),Z3325⟩,⟨Z555,(R u18 Z1303 18),(R u109 Z2320 109),Z3934⟩,⟨(R u95 Z753 95),(R (R Z1473 u31 31) u157 157),(R Z2722 u181 181),Z4028⟩⟩,⟨⟨⟨Z194,Z4167,Z194,Z194⟩,Z965,(R Z1796 u97 97),(R (R Z3094 u44 44) u188 188)⟩,⟨(R u1 Z424 1),Z1191,(R u109 Z2102 109),Z3560⟩,⟨(R u108 Z601 108),Z1351,(R (R Z2458 u44 44) u176 176),(R Z3956 u117 117)⟩,⟨Z787,Z1514,(R u63 Z2815 63),Z4048⟩⟩,⟨⟨Z247,(R u82 Z1011 82),(R u109 (R u103 Z1893 103) 109),(R Z3200 u190 190)⟩,⟨Z497,Z1224,(R (R Z2191 u44 44) u171 171),Z3849⟩,⟨(R u109 Z653 109),Z1400,Z2607,(R Z3976 u117 117)⟩,⟨Z811,Z1546,Z2912,Z4073⟩⟩,⟨⟨(R u103 Z330 103),(R u18 Z1081 18),(R (R (R u103 Z2008 103) u111 111) u119 119),(R u63 Z3242 63)⟩,⟨Z530,Z1260,(R u108 Z2257 108),Z3912⟩,⟨(R Z719 u110 110),Z1437,Z2670,Z4006⟩,⟨(R u18 (R u1 Z833 1) 18),Z1617,Z2966,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4123,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z862 65) 82),(R (R Z1631 u31 31) u160 160),Z2991⟩,⟨(R u103 Z341 103),(R u82 Z1114 82),Z2028,(R u63 Z3267 63)⟩,⟨Z541,Z1277,(R u108 Z2265 108),Z3917⟩,⟨Z724,Z1442,Z2682,Z4011⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,Z936,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3024 63)⟩,⟨Z399,(R u95 Z1160 95),Z2054,Z3488⟩,⟨Z560,(R u82 Z1328 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3939⟩,⟨(R Z772 u111 111),(R u95 Z1485 95),Z2779,Z4033⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z971 18),(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z443 65),Z1200,Z2117,Z3641⟩,⟨Z612,(R (R Z1366 u31 31) u155 155),Z2488,Z3961⟩,⟨Z792,Z1532,Z2869,Z4056⟩⟩,⟨⟨Z288,Z1032,(R u98 Z1938 98),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨(R Z511 u66 66),Z1229,(R u108 Z2198 108),Z3896⟩,⟨(R u109 Z663 109),Z1413,(R Z2620 u179 179),Z3982⟩,⟨Z816,(R u127 (R u95 Z1586 95) 127),(R Z2938 u185 185),Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4137,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z901 82),(R u95 Z1637 95),Z2997⟩,⟨(R u103 Z346 103),(R u82 Z1121 82),(R u103 Z2039 103),(R u63 Z3271 63)⟩,⟨Z545,Z1285,(R u108 Z2269 108),Z3922⟩,⟨Z739,Z1452,Z2693,Z4016⟩⟩,⟨⟨⟨Z173,(R Z4160 u117 117),Z173,Z173⟩,Z951,(R u103 Z1779 103),(R u63 Z3031 63)⟩,⟨Z403,(R Z1178 u119 119),Z2063,Z3495⟩,⟨Z571,(R u82 Z1334 82),Z2344,Z3944⟩,⟨Z780,Z1502,Z2799,Z4039⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z998 82),(R u108 (R u98 Z1839 98) 108),(R u63 Z3135 63)⟩,⟨(R u65 Z450 65),Z1214,(R u98 Z2151 98),Z3765⟩,⟨Z624,(R u95 Z1378 95),(R (R (R Z2537 u97 97) u114 114) u117 117),Z3965⟩,⟨Z796,Z1536,Z2904,Z4061⟩⟩,⟨⟨(R Z298 u66 66),Z1046,(R Z1955 u110 110),(R u63 Z3233 63)⟩,⟨Z518,Z1233,(R (R Z2222 u111 111) u123 123),Z3900⟩,⟨Z700,Z1427,(R (R Z2641 u119 119) u123 123),Z3986⟩,⟨Z820,(R u127 (R u95 Z1594 95) 127),Z2958,(R Z4093 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4141,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z907 82),(R u34 (R u1 Z1663 1) 34),Z3007⟩,⟨Z382,Z1136,(R u103 Z2043 103),Z3317⟩,⟨Z550,(R u18 Z1290 18),(R u108 Z2273 108),Z3926⟩,⟨(R (R Z749 u31 31) u143 143),(R (R Z1469 u31 31) u157 157),(R Z2699 u114 114),Z4020⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4164,(R Z190 u66 66),(R Z190 u66 66)⟩,Z962,(R u103 Z1790 103),Z3071⟩,⟨(R u1 Z417 1),Z1187,Z2093,Z3521⟩,⟨(R u108 Z595 108),Z1344,(R u63 Z2401 63),Z3950⟩,⟨Z784,Z1509,(R Z2805 u114 114),(R Z4045 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1008 82),(R u109 (R u103 Z1880 103) 109),Z3194⟩,⟨(R Z484 u2 2),Z1218,(R u98 Z2163 98),Z3817⟩,⟨Z646,Z1394,(R u34 (R u18 Z2560 18) 34),Z3972⟩,⟨Z807,Z1541,(R (R Z2909 u119 119) u128 128),Z4065⟩⟩,⟨⟨Z314,(R Z1075 u117 117),(R u103 Z1997 103),(R u63 Z3238 63)⟩,⟨Z525,Z1247,(R u108 Z2254 108),Z3907⟩,⟨Z711,Z1432,(R (R Z2646 u119 119) u123 123),Z3999⟩,⟨Z824,(R u127 (R u95 Z1599 95) 127),(R Z2963 u125 125),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4149,(R u65 Z125 65),(R u65 Z125 65)⟩,Z922,(R u34 (R Z1729 u2 2) 34),(R Z3016 u114 114)⟩,⟨Z391,(R (R Z1151 u31 31) u151 151),(R u103 Z2047 103),Z3327⟩,⟨Z556,(R u82 Z1316 82),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),(R Z3935 u117 117)⟩,⟨(R u95 Z758 95),(R u95 Z1474 95),(R Z2724 u181 181),(R Z4029 u117 117)⟩⟩,⟨⟨(R u1 Z205 1),Z966,Z1799,(R (R Z3096 u44 44) u188 188)⟩,⟨(R u65 Z434 65),Z1192,(R u109 Z2103 109),Z3613⟩,⟨Z605,Z1356,(R Z2459 u176 176),Z3957⟩,⟨Z788,Z1516,(R u63 Z2817 63),Z4049⟩⟩,⟨⟨Z275,(R u82 Z1012 82),(R u34 Z1911 34),(R Z3201 u190 190)⟩,⟨Z498,Z1225,(R (R Z2192 u44 44) u171 171),Z3854⟩,⟨(R u109 Z654 109),Z1401,Z2613,Z3977⟩,⟨Z812,Z1547,Z2922,(R Z4074 u117 117)⟩⟩,⟨⟨Z331,(R u18 Z1087 18),(R (R (R u103 Z2009 103) u111 111) u119 119),(R u63 Z3244 63)⟩,⟨Z531,Z1265,(R u108 Z2258 108),(R Z3913 u117 117)⟩,⟨(R Z720 u110 110),Z1438,Z2678,(R Z4007 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1627 u31 31) u160 160),Z2971,(R Z4119 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
