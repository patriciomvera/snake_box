import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2568861 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15704342629) (lf 155655) (lf 155655)) (lf 62126769446959) (lf 53332287348761) (lf 3522871)) (node (lf 1543675923) (lf 66524279136281) (lf 8265136760400524181660) (lf 3424633)) (node (lf 102814874558611) (lf 35738222010417) (lf 9298226494919463764140) (lf 105563719991326)) (node (lf 56628540203047) (lf 1974473) (lf 68727329235005) (lf 131953610063926))) (node (node (node (lf 10134610055) (lf 133056611369066) (lf 10134610055) (lf 10134610055)) (lf 63225610018867) (lf 123709622493337) (lf 3293509)) (node (lf 10182981059645553156114) (lf 33539064487979) (lf 893029) (lf 102264245534736)) (node (lf 10478164998020038606868) (lf 1876173) (lf 132506990739632) (lf 12215148598)) (node (lf 15637815465) (lf 102158438002440724053245970) (lf 3227907) (lf 138550948364346))) (node (node (lf 5033517067) (lf 4094074931) (lf 121510733373595) (lf 3440987)) (node (lf 118207768879251) (lf 35738222026797) (lf 66527500509225) (lf 105563317338136)) (node (lf 15100780697) (lf 15638143177) (lf 68727597867123) (lf 16107462768)) (node (lf 8633913990596238000266) (lf 7852433491) (lf 3424537) (lf 15704342595))) (node (node (lf 9961448974183116652550) (lf 31339772698647) (lf 53332555702301) (lf 3342697)) (node (lf 1253401) (lf 139101174472861) (lf 129758144512170) (lf 105563585773596)) (node (lf 1859747) (lf 7315628109) (lf 9150688575524852891828) (lf 11677777966)) (node (lf 15906218125) (lf 1540279456911474710) (lf 3162407) (lf 15369715802)))) (node (node (node (node (lf 1335431) (lf 16241279077) (lf 1335431) (lf 1335431)) (lf 35737416572945) (lf 66526963769369) (lf 3506491)) (node (lf 5570224147) (lf 66524816023577) (lf 1843297) (lf 3187075)) (node (lf 120409073885339) (lf 12953559225) (lf 925743) (lf 123155906297886)) (node (lf 819747502366670982) (lf 1974417) (lf 1711436585126035516) (lf 105565599039546))) (node (node (node (lf 13355901063) (lf 136355548954736) (lf 13355901063) (lf 13355901063)) (lf 92487031301390908245950482) (lf 136904298930329) (lf 3162443)) (node (lf 1237015) (lf 1414163272302936090) (lf 1941733) (lf 123154966773776)) (node (lf 8117414155484147122316) (lf 12027736542807803314182) (lf 1666395641519816754) (lf 12886237248)) (node (lf 58827831877675) (lf 133605361361107) (lf 3326211) (lf 12885729344))) (node (node (lf 11476787339) (lf 4094074901) (lf 120960977551514) (lf 3318163)) (node (lf 118207768879239) (lf 68723570860077) (lf 1080992018976014504) (lf 15369175064)) (node (lf 15101075609) (lf 12175328511995280900106) (lf 112434676543674628493180980) (lf 16644333688)) (node (lf 3020251149) (lf 14564368595) (lf 3359007) (lf 119861129461846))) (node (node (lf 11745239183) (lf 1396146674501730326) (lf 123709890977997) (lf 3211631)) (node (lf 7969822186296669536392) (lf 1581243) (lf 129207784521898) (lf 15369207836)) (node (lf 1417379) (lf 1810637) (lf 1693419988130267224) (lf 136351119769646)) (node (lf 3288719375) (lf 119311441748119) (lf 3326251) (lf 133055537627226)))) (node (node (node (node (lf 89070240874630) (lf 16912449637) (lf 89070240874630) (lf 89070240874630)) (lf 132503030849709) (lf 119311441764505) (lf 3408193)) (node (lf 10403111059) (lf 136902151184565) (lf 23623114840) (lf 3416479)) (node (lf 120409073868947) (lf 680003) (lf 1648379043383132206) (lf 128653464518686)) (node (lf 3825606697) (lf 15101141137) (lf 139104127525053) (lf 123157785346106))) (node (node (node (lf 1138699) (lf 138555109113976) (lf 1138699) (lf 1138699)) (lf 133602945163411) (lf 9150593986187708924056) (lf 3359063)) (node (lf 47830836387863) (lf 103916399648939) (lf 7047274535) (lf 133050571571216)) (node (lf 157232243359758) (lf 1646665) (lf 134706483716275) (lf 14631067738)) (node (lf 90068884532266470469812234) (lf 120410953375891) (lf 3514795) (lf 131954281152576))) (node (node (lf 13624500363) (lf 16443154611) (lf 53332555817037) (lf 3490145)) (node (lf 118208171532423) (lf 68723839311917) (lf 7315742795) (lf 133051108442136)) (node (lf 1008911880251703440) (lf 15772377291) (lf 136905641320629) (lf 102266258800686)) (node (lf 7315267629) (lf 14832836821) (lf 3490079) (lf 14362132566))) (node (node (lf 11745222791) (lf 12282388631) (lf 139103053766861) (lf 3391859)) (node (lf 50031738724379) (lf 1532087) (lf 132507057873101) (lf 133051376877596)) (node (lf 1876137) (lf 1663175) (lf 136905641238745) (lf 12214362166)) (node (lf 11142049619144025096206) (lf 118761685926038) (lf 3244337) (lf 15033221216)))) (node (node (node (node (lf 1543626759) (lf 16241279078) (lf 1543626759) (lf 1543626759)) (lf 132504104607913) (lf 136903762043081) (lf 3547567)) (node (lf 14161240211) (lf 136901614182553) (lf 128658163130530) (lf 86871082516496)) (node (lf 8043618172539944263818) (lf 1679561) (lf 7584161841) (lf 138549069316126)) (node (lf 7046897705) (lf 63228026200147) (lf 139104060407996) (lf 128655343566906))) (node (node (lf 2885804043) (lf 8929061900174174208146) (lf 1558296054712582170) (lf 3539287)) (node (lf 30238650327047) (lf 12550758555) (lf 1908841) (lf 10939990040)) (node (lf 10671595673) (lf 1646791) (lf 134156727894194) (lf 1335398)) (node (lf 129205167055019) (lf 1089988771796639890) (lf 3457297) (lf 14362001475))) (node (node (lf 17043571204107) (lf 9002857885867424759956) (lf 68725718605901) (lf 3195235)) (node (lf 7895918115861830975622) (lf 139100906021037) (lf 130307900334283) (lf 10940022812)) (node (lf 811043) (lf 1053962173263995018) (lf 139104933028021) (lf 119858445107246)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 3227941) (lf 136353804124246))) (node (node (lf 1225005488064806924) (lf 35737953558569) (lf 139103322218701) (lf 3342709)) (node (lf 50029859659787) (lf 1499295) (lf 130307900154029) (lf 10940039198)) (node (lf 1026919682631073954) (lf 1843405) (lf 136905573990584) (lf 12214640694)) (node (lf 1450033) (lf 1777753) (lf 3359031) (lf 136354475212896))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15705350250) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62125695688721) (lf 66526426882073) (lf 3359035)) (node (lf 1812111379) (lf 35737953542169) (lf 9298167940976811344028) (lf 3449251)) (node (lf 120407060603027) (lf 175926223011896) (lf 9298240007367613317292) (lf 10603749406)) (node (lf 56628540137479) (lf 1646737) (lf 1711436585663037532) (lf 133053121708086))) (node (node (node (lf 11208351879) (lf 136355146301546) (lf 11208351879) (lf 11208351879)) (lf 32439284424723) (lf 136903762026649) (lf 3342661)) (node (lf 117108257235091) (lf 33539064487963) (lf 958565) (lf 105562780467216)) (node (lf 10478164998020038606860) (lf 1876181) (lf 1990771) (lf 12482723875)) (node (lf 15637881001) (lf 120410953392339) (lf 3260675) (lf 117660629778496))) (node (node (lf 9597722763) (lf 7852171315) (lf 120410684874907) (lf 3490139)) (node (lf 100615985504407) (lf 35738222026781) (lf 108807456308923179341512744) (lf 117657945423896)) (node (lf 15100780689) (lf 1663051) (lf 68727329415221) (lf 16241279011)) (node (lf 1417261) (lf 6241853525) (lf 3522841) (lf 16107044931))) (node (node (lf 9731956875) (lf 30239992635415) (lf 68725987057693) (lf 3244397)) (node (lf 10330573028832560988180) (lf 139100905971869) (lf 1062978719843958954) (lf 117658213859356)) (node (lf 368681) (lf 1679563) (lf 9298262528114529304756) (lf 128654538260526)) (node (lf 1433647) (lf 1540279456911376406) (lf 3309863) (lf 14630568026)))) (node (node (node (node (lf 1204363) (lf 16242221170) (lf 1204363) (lf 1204363)) (lf 62126769446953) (lf 103972048106303450790821912) (lf 3522875)) (node (lf 3422773267) (lf 136901614297269) (lf 193520556802136) (lf 3219847)) (node (lf 120407194820755) (lf 1581233) (lf 876647) (lf 10604027934)) (node (lf 1384489) (lf 16175079629) (lf 139104664527069) (lf 12482797626))) (node (node (node (lf 13356032135) (lf 138554572243056) (lf 13356032135) (lf 13356032135)) (lf 92487031319405306755432466) (lf 136903761928345) (lf 3342667)) (node (lf 17044108140563) (lf 1414162721943142426) (lf 2007269) (lf 9664512016)) (node (lf 1302559) (lf 14430052551) (lf 1666395641519685682) (lf 14362001443)) (node (lf 58827831894059) (lf 120410819158163) (lf 3350935) (lf 15369502784))) (node (node (lf 13624270987) (lf 12416622771) (lf 120410617757850) (lf 3375457)) (node (lf 118209782161559) (lf 68723570860061) (lf 1117020815994978472) (lf 10201382936)) (node (lf 864778000343957648) (lf 14698520779) (lf 112434676557187076642734132) (lf 16912449571)) (node (lf 7315234859) (lf 14832804051) (lf 3408159) (lf 123159664394326))) (node (node (lf 10671480971) (lf 1396146124410372118) (lf 139103322218715) (lf 3285391)) (node (lf 1269787) (lf 1581239) (lf 1941613) (lf 10469818396)) (node (lf 1482915) (lf 1941709) (lf 1693419988130267192) (lf 138550143057966)) (node (lf 3154468903) (lf 118211661586583) (lf 3359023) (lf 136354072559706)))) (node (node (node (node (lf 1006706695) (lf 16913309820) (lf 1006706695) (lf 1006706695)) (lf 132503030849705) (lf 123709622509769) (lf 3440961)) (node (lf 12013723795) (lf 136901614280857) (lf 193520556802136) (lf 3506557)) (node (lf 120409073868939) (lf 811075) (lf 1974385) (lf 131951999451166)) (node (lf 3288670217) (lf 16174882961) (lf 139104597410012) (lf 12483076154))) (node (node (lf 1006739467) (lf 133603213598867) (lf 1794139) (lf 3408215)) (node (lf 47832447000599) (lf 103916399648923) (lf 6913024071) (lf 136349106503696)) (node (lf 157232243326990) (lf 7047159881) (lf 134706483585203) (lf 15033172003)) (node (lf 129204361732267) (lf 133605092909203) (lf 3547567) (lf 133053792796736))) (node (node (lf 42333143965709) (lf 12685090997) (lf 68725987057755) (lf 3514795)) (node (lf 118209782210711) (lf 68723839311901) (lf 7315742763) (lf 136349643374616)) (node (lf 319523) (lf 14698504331) (lf 139104664576213) (lf 105564793733166)) (node (lf 7315365933) (lf 16443449557) (lf 3522847) (lf 128657222615126))) (node (node (lf 11745353871) (lf 828762948696850582) (lf 121510733389981) (lf 3424627)) (node (lf 32437673615379) (lf 1532079) (lf 132507057873069) (lf 136349911810076)) (node (lf 1482925) (lf 1663119) (lf 136905641238713) (lf 117659958689846)) (node (lf 11879702699) (lf 972895731106496662) (lf 3162419) (lf 128657893703776)))) (node (node (node (node (lf 2617368583) (lf 16643981414) (lf 2617368583) (lf 2617368583)) (lf 7084346957107568115856) (lf 119311441666201) (lf 3178821)) (node (lf 14161436819) (lf 9150449853405433594008) (lf 133056209641634) (lf 10939924496)) (node (lf 8043618172539877081226) (lf 1745097) (lf 16175177961) (lf 11677319203)) (node (lf 11879653543) (lf 63228026216531) (lf 1139544861982818492) (lf 131953878499386))) (node (node (lf 5033287691) (lf 8929061901273685835922) (lf 1558295504352788506) (lf 3293529)) (node (lf 47830836371463) (lf 846779546229620890) (lf 66528037642343) (lf 95667712540696)) (node (lf 15100797085) (lf 14564270279) (lf 134156727763122) (lf 15704342563)) (node (lf 129204361715851) (lf 1089990970819895442) (lf 3522833) (lf 14630469699))) (node (node (lf 17043571204103) (lf 1499191) (lf 68725718605853) (lf 3309923)) (node (lf 7896026205551489900690) (lf 139100906021021) (lf 130307900334251) (lf 95667980976156)) (node (lf 1368227) (lf 1679437) (lf 136905641074869) (lf 123156980039726)) (node (lf 12685025453) (lf 1761367) (lf 3260709) (lf 138552827412566))) (node (node (lf 1225005488064806920) (lf 35737953558553) (lf 139103322218653) (lf 3252619)) (node (lf 50031738740763) (lf 1433759) (lf 139104396091597) (lf 95668115193886)) (node (lf 1368103) (lf 1974477) (lf 136904768684216) (lf 15369420854)) (node (lf 35737416622125) (lf 53332287348821) (lf 3408183) (lf 138553498501216))))) (node (node (node (node (node (lf 1138823) (lf 16107044965) (lf 1138823) (lf 1138823)) (lf 35737416605713) (lf 66526963769429) (lf 3391803)) (node (lf 3422724115) (lf 66524816023605) (lf 9298167940976811278492) (lf 3506553)) (node (lf 102814874558603) (lf 175926223011888) (lf 925803) (lf 117658348077086)) (node (lf 88859811084653856798556166) (lf 1974497) (lf 1711436585663037500) (lf 136351656640566))) (node (node (node (lf 13355835527) (lf 138554169589866) (lf 13355835527) (lf 13355835527)) (lf 63225878470707) (lf 136904298930377) (lf 3342663)) (node (lf 99516339658901) (lf 1414163272303001642) (lf 1876195) (lf 117657408552976)) (node (lf 12684861595) (lf 125358554317000) (lf 64329148424243) (lf 12483584058)) (node (lf 8560118009301034123400) (lf 133605092925651) (lf 3285391) (lf 119859653066816))) (node (node (lf 13624254603) (lf 4094107701) (lf 120960977617098) (lf 3539291)) (node (lf 118208171548823) (lf 68723839311931) (lf 136905372803273) (lf 119856968712216)) (node (lf 15101075613) (lf 50032947060747) (lf 68727597867061) (lf 16241680498)) (node (lf 3288703019) (lf 7852466261) (lf 3391773) (lf 16241279043))) (node (node (lf 9731956871) (lf 1396146674501828646) (lf 105180088500219139439820828) (lf 3309933)) (node (lf 10330573028832560988168) (lf 139100905906333) (lf 129758144315562) (lf 119857237147676)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 9298276040562678857908) (lf 131953073193006)) (node (lf 3288719403) (lf 1540278906820018198) (lf 3244331) (lf 128657491050586)))) (node (node (node (node (lf 1335435) (lf 16643981413) (lf 1335435) (lf 1335435)) (lf 62126769446929) (lf 123709622509781) (lf 3350935)) (node (lf 5570453523) (lf 136901614297257) (lf 193520556802136) (lf 3375485)) (node (lf 120407194820747) (lf 581699) (lf 876591) (lf 15369224222)) (node (lf 3288670247) (lf 15101173905) (lf 139104664527037) (lf 117660227125306))) (node (node (node (lf 1122313) (lf 136355683172466) (lf 1122313) (lf 1122313)) (lf 133603213615283) (lf 9150593986187843240136) (lf 3162451)) (node (lf 17044108140551) (lf 12685107379) (lf 57731273482279) (lf 128652524994576)) (node (lf 1288046537603203086) (lf 14430036103) (lf 1666395090623021106) (lf 14362632278)) (node (lf 58827831861259) (lf 133604958691475) (lf 3449251) (lf 12885737536))) (node (node (lf 11476885643) (lf 12685058227) (lf 1810525) (lf 3408225)) (node (lf 118208171532435) (lf 68723839311925) (lf 1925227) (lf 128653061865496)) (node (lf 1008911880251736216) (lf 15772262603) (lf 139104933028083) (lf 16912769148)) (node (lf 4094042157) (lf 16443416787) (lf 3440927) (lf 14362124374))) (node (node (lf 11745222795) (lf 12416639155) (lf 139103053766869) (lf 3482023)) (node (lf 32437673631771) (lf 1581231) (lf 110016382146554406048989228) (lf 128653330300956)) (node (lf 1417385) (lf 15906611405) (lf 1693419988130136120) (lf 102266795671606)) (node (lf 3154468879) (lf 118761685926086) (lf 3457327) (lf 138553095848026)))) (node (node (node (node (lf 1543577607) (lf 15704342630) (lf 1543577607) (lf 1543577607)) (lf 132504104607919) (lf 136904298930391) (lf 3506497)) (node (lf 14161207443) (lf 136902151184553) (lf 1859683) (lf 3539325)) (node (lf 6862900449933387776138) (lf 630857) (lf 7584194665) (lf 133051511095326)) (node (lf 7046832169) (lf 1080987069563076752) (lf 139104597409980) (lf 15369453626))) (node (node (lf 2885787659) (lf 6863008549520194945170) (lf 1558296054712647754) (lf 3424599)) (node (lf 30238650327059) (lf 12550824107) (lf 6913024039) (lf 138548129792016)) (node (lf 1288046537603203086) (lf 7047028745) (lf 133605898215603) (lf 15033720928)) (node (lf 129205167038635) (lf 133605361344659) (lf 3383707) (lf 136352327729216))) (node (node (lf 918828891648401546) (lf 16443187381) (lf 53332555816989) (lf 3539297)) (node (lf 118209782145159) (lf 106115557187741) (lf 7181459499) (lf 138548666662936)) (node (lf 352291) (lf 15772246155) (lf 139104664576181) (lf 11677491246)) (node (lf 11879686315) (lf 16443482325) (lf 3178789) (lf 131955757547606))) (node (node (lf 6420178585566483398790) (lf 1515577) (lf 139103053766813) (lf 3506547)) (node (lf 50029859659795) (lf 1532063) (lf 139104127639757) (lf 138548935098396)) (node (lf 1876141) (lf 1630351) (lf 136905574121688) (lf 119858981978166)) (node (lf 11745452175) (lf 118761685827734) (lf 3277107) (lf 131956428636256)))) (node (node (node (node (lf 4764917767) (lf 16912449638) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 136903762043033) (lf 3227973)) (node (lf 7748434236364146507923) (lf 9150449853405433495704) (lf 827491) (lf 95667175669776)) (node (lf 1286173) (lf 1876169) (lf 16175177905) (lf 11678277678)) (node (lf 15637749927) (lf 63228026183699) (lf 3162371) (lf 133053390143546))) (node (node (lf 2885902347) (lf 1482805) (lf 121510733439179) (lf 3359067)) (node (lf 47832447049751) (lf 1548349) (lf 66527500755017) (lf 100065759117336)) (node (lf 10537345169) (lf 1777865) (lf 133605831098546) (lf 15704809578)) (node (lf 129205167022219) (lf 1089990970954113170) (lf 3178773) (lf 15033172035))) (node (node (lf 25840603766799) (lf 31339772796967) (lf 68725987057749) (lf 3342691)) (node (lf 7896026205551489900678) (lf 139101174472885) (lf 129207851638955) (lf 100066027552796)) (node (lf 1400995) (lf 6241755211) (lf 139104664330421) (lf 11677769774)) (node (lf 15906250925) (lf 48934106587159) (lf 3309861) (lf 123159932829786))) (node (node (lf 1187983) (lf 66524816023607) (lf 139103053717661) (lf 3375481)) (node (lf 50031738707987) (lf 864793395251757214) (lf 139104396091565) (lf 100066161770526)) (node (lf 56628540153895) (lf 1679505) (lf 1121530463204868280) (lf 12214648886)) (node (lf 35737416622121) (lf 53332287348809) (lf 3424567) (lf 835685))))) (node (node (node (node (node (lf 1204359) (lf 16108003440) (lf 1204359) (lf 1204359)) (lf 62126769446957) (lf 66526963769417) (lf 3440955)) (node (lf 1812127763) (lf 66524816023593) (lf 9298167940976408625308) (lf 3539321)) (node (lf 120407060603019) (lf 175926222979120) (lf 925799) (lf 119857371365406)) (node (lf 783718705347707014) (lf 1843345) (lf 1711436585662906428) (lf 138550679928886))) (node (node (node (lf 11208417415) (lf 133057014022256) (lf 11208417415) (lf 11208417415)) (lf 92484965266054652776169490) (lf 123709622395033) (lf 3424585)) (node (lf 117108525703317) (lf 1414163272303001626) (lf 1908965) (lf 119856431841296)) (node (lf 14832345243) (lf 1630279) (lf 1666395641519816786) (lf 12885426211)) (node (lf 1400875) (lf 118211795902611) (lf 3293443) (lf 123158187999296))) (node (node (lf 10403045515) (lf 7852204085) (lf 120960977617050) (lf 3244381)) (node (lf 100615582834823) (lf 68723570860085) (lf 136905372803241) (lf 123155503644696)) (node (lf 15100747921) (lf 58829979607051) (lf 112434528969722038816768052) (lf 16643981347)) (node (lf 4094009387) (lf 7852433429) (lf 3490077) (lf 16912449603))) (node (node (lf 10671497359) (lf 1396146674501828630) (lf 123709890978005) (lf 3342701)) (node (lf 12416393367) (lf 7084401006900703232156) (lf 1062978719843958954) (lf 123155772080156)) (node (lf 1384611) (lf 15906480331) (lf 2039929) (lf 133052584837166)) (node (lf 3288719399) (lf 119311441748167) (lf 3309867) (lf 131956025983066)))) (node (node (node (node (lf 1335443) (lf 16644874360) (lf 1335443) (lf 1335443)) (lf 91882494582086001678942224) (lf 136903762043093) (lf 3375425)) (node (lf 12013707411) (lf 136901614297241) (lf 23623114844) (lf 3391869)) (node (lf 120409073901723) (lf 614467) (lf 843823) (lf 10604036126)) (node (lf 3825541159) (lf 16175079625) (lf 139104664395965) (lf 119859250413626))) (node (node (node (lf 40134926016521) (lf 138554706460786) (lf 40134926016521) (lf 40134926016521)) (lf 133603213631667) (lf 8265118743802991411352) (lf 3342675)) (node (lf 30238650343447) (lf 12685107371) (lf 7047274567) (lf 131951059927056)) (node (lf 157232243359766) (lf 117661167575174) (lf 134706483716307) (lf 14630469667)) (node (lf 90068884478223274941366282) (lf 133605361377491) (lf 3482023) (lf 128655746220096))) (node (node (lf 13624369291) (lf 12148170901) (lf 53332555817045) (lf 3440993)) (node (lf 118209782145171) (lf 35738221912093) (lf 7315742819) (lf 131951596797976)) (node (lf 1008911880251736208) (lf 129207314784459) (lf 136905641320661) (lf 100067235512366)) (node (lf 3288702989) (lf 14295916693) (lf 3473695) (lf 15369683030))) (node (node (lf 10671480967) (lf 101717107957911) (lf 121510733455517) (lf 3359091)) (node (lf 50029859676187) (lf 1581215) (lf 139104396091627) (lf 131951865233436)) (node (lf 1482921) (lf 15906480269) (lf 1693419987324829752) (lf 105565330604086)) (node (lf 3154436111) (lf 972895731106496662) (lf 3211569) (lf 15369764960)))) (node (node (node (node (lf 2617319431) (lf 16107044966) (lf 2617319431) (lf 2617319431)) (lf 132504104607917) (lf 123709622509721) (lf 3522881)) (node (lf 12013756563) (lf 136902151184537) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 8043618172539944263826) (lf 11953940565911115726914) (lf 7584194609) (lf 136350046027806)) (node (lf 3825541129) (lf 1728595) (lf 139104597278908) (lf 12483084346))) (node (node (lf 1812062219) (lf 8929061901273753084066) (lf 1558296054712647706) (lf 3490135)) (node (lf 47830836371475) (lf 12550824091) (lf 6912794663) (lf 86871619387416)) (node (lf 1302679) (lf 12101532535098123534344) (lf 134156727894226) (lf 835619)) (node (lf 129204227498123) (lf 981902380739747986) (lf 3244303) (lf 138551351017536))) (node (node (lf 1171471) (lf 16443220149) (lf 68725718605909) (lf 3162467)) (node (lf 6715326495144419672198) (lf 139100906021045) (lf 7181262891) (lf 86871887822876)) (node (lf 417827) (lf 129207314768011) (lf 139104933028053) (lf 117659421818926)) (node (lf 12684992683) (lf 16443416725) (lf 3195173) (lf 133055269191766))) (node (node (lf 1187857) (lf 35737953558581) (lf 139103322218709) (lf 3539315)) (node (lf 32437673615371) (lf 1499311) (lf 139104127639725) (lf 10603487262)) (node (lf 1876149) (lf 13557612686) (lf 136905574121656) (lf 123157516910646)) (node (lf 792729753094504590) (lf 118211594469526) (lf 3309875) (lf 133055940280416)))) (node (node (node (node (lf 11208302727) (lf 131957099724906) (lf 11208302727) (lf 11208302727)) (lf 32439284441139) (lf 136904298930389) (lf 3260741)) (node (lf 10182981059645284720658) (lf 1531963) (lf 860261) (lf 100065222246416)) (node (lf 51131384569877) (lf 1745101) (lf 16175145137) (lf 12214255651)) (node (lf 12416589993) (lf 102157552558725185994768402) (lf 3187075) (lf 136351925076026))) (node (node (lf 5033385995) (lf 3825639475) (lf 121510733439131) (lf 3391835)) (node (lf 100615582834835) (lf 35738222026805) (lf 66527500754985) (lf 102264782405656)) (node (lf 12953297049) (lf 1908937) (lf 2007157) (lf 16107044899)) (node (lf 6862972516324592599178) (lf 1744981) (lf 3277077) (lf 835651))) (node (node (lf 25840603750407) (lf 31339772796951) (lf 68725987057741) (lf 3211625)) (node (lf 7896026205551422750854) (lf 139101174472877) (lf 129758144512202) (lf 102265050841116)) (node (lf 1466531) (lf 7315497035) (lf 9298276040563618513076) (lf 15369355310)) (node (lf 15906349229) (lf 1540279456911474758) (lf 3326245) (lf 14630559834))) (node (node (lf 1204243) (lf 66524279136297) (lf 139103053652125) (lf 3408249)) (node (lf 50031738707979) (lf 1581121) (lf 8855504637150434525356) (lf 102265185058846)) (node (lf 30239724199943) (lf 1843401) (lf 2072701) (lf 128655075131446)) (node (lf 35737416622097) (lf 66526963769431) (lf 3506487) (lf 1876070))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80e101820d0ea5 0x80c34e82010d45 0x20ce19e83248407 0x1d8241ac33906ed) (w 0x1d9241bc8170a12 0x20de41b85070a1e 0x183c41cc6970b91 0x1b2a41ec12f1077)) (q (w 0x20ec182483f8812 0x1fd420486ce9083 0x3ec09748439052 0x1fac38b879f108b) (w 0x21260248074908f 0xc1c30bc5b30c2d 0x206c41f87f09097 0xc1c2d88614907f))) (q (q (w 0x1a0c340484d8ba2 0x1e42428c613109f 0x141c3f8485381f6 0x106e20d832490ab) (w 0x19f22f5c6970bd5 0x1a0c32748579072 0x15b424886818d02 0x216e283870e90b3)) (q (w 0x21763f180fb0f2d 0x4cc42fc8390c95 0x218e283871290c3 0x1242432c6970c95) (w 0x1a5c301486790be 0x21ae154864b10d3 0x59431086490bb9 0x219c097486d862e)))) (q (q (q (w 0x215642a87f490df 0x1112438c5070fa1 0xebc222487386a2 0x21de1b1883290eb) (w 0xe0e1be83830649 0x18c42da864b0921 0x21ee283881a90f3 0x16cc2e9487d9052)) (q (w 0x1f9c28387e290ff 0x1f9c22a86ee9103 0x17b433685ce9107 0x221e1938376910b) (w 0x1bba444c0bd1089 0x141c3cd488b8586 0x141c3d6488d8f2e 0x3241fa488f8f62))) (q (q (w 0x141428588169123 0x225607d81309127 0x4244bc87706ed 0x17ca44cc15f0466) (w 0x8a42ea85f38d12 0x9f4132489b82ca 0x227e12a8564913b 0x22862a282c70b09)) (q (w 0x228e19c833d07e9 0x8d2452c0af0265 0x7642ca48a78496 0x21a430748a983ae) (w 0xc0c456c2a51157 0x173409948af858a 0x22ce20e857a9163 0x137a45ac54d0a75))))) (q (q (q (q (w 0x20ec09948b789de 0xb543d048b9860a 0xb6c3c442d58f6e 0x193216ac2d505c2) (w 0x123c45dc68f0d22 0xbbc17686fa917b 0x23063968010917f 0x1854461c6530ca1)) (q (w 0x17f2463c48f118b 0x232613485ad8b5a 0x1842465c85f091d 0x42466c68f0d22) (w 0x18f2467c103020e 0x234e32588d18d2e 0x181246ac5b10c11 0x235e2e586058d22))) (q (q (w 0x1e3a46ac8d50c85 0x4246cc725119e 0x40408287318e62 0xc12080c8d90212) (w 0x1d340084105918e 0x1ca6394801091b3 0x4239ac7350021 0xdfc19247258e4a)) (q (w 0x11dc19248db88d2 0xd2c22448dd88f2 0x104420d48df88e2 0x23861d783ec8837) (w 0x17b2471c8c50609 0x2c08b45af8b5e 0xde419241178232 0x17e22f6c7ab0233)))) (q (q (q (w 0x21442b648e58d2e 0x23a6472860e91cf 0x87415348eb84d2 0x23be2d885fe91db) (w 0x164a478c5d104d2 0x18d2479c4a90956 0x23d62e686358d06 0x1a5c31848f787c6)) (q (w 0x23ee2d685cc91f3 0x23be2e888ef04d5 0x1f62390c7210021 0x23f63d1877304fa) (w 0x1e1247fc4710649 0x24063bb877307fe 0xf8c481c8f90c95 0x1a443474905891e))) (q (q (w 0x17462d885d0920f 0x1fe2484c41d0af1 0x242e3bb87a704fa 0x16c62d88651091d) (w 0x176c11585a50be9 0x1f3c39681788b4b 0x186e30d83168bb7 0x1cb625484ab0b29)) (q (w 0x1d36409874d02f1 0x16ae0b285ab0bbd 0x15e22efc63107c5 0xec41f848138a9a) (w 0x243e0358728921b 0x42488c1b909c9 0x18142fd4913812e 0x245e2a68538922b)))))) (q (q (q (q (q (w 0x18cc48cc6910c7d 0x246e1cd84368c67 0x22c248ec3851055 0x11122fec5fd0d06) (w 0x141438848b186a6 0x1f8a490c713123f 0xb0c37a49238736 0xb0c3754925858a)) (q (w 0xb0c3ce49278f2e 0x213409949298de2 0x24b638e80109257 0x24be37380ef0fb9) (w 0x24c625284ab0a6d 0x1044499c3a707e1 0x61e0ad8186926b 0x132e290833f0995))) (q (q (w 0x24de2858507103d 0x1e5c38780ed0dd5 0x129c25585769273 0x207c28687649277) (w 0x14242828762903f 0xffc3b4481f903e 0x14343f9493d8eae 0x116c3ee493f8eb6)) (q (w 0x13924a0c6e70ff6 0x140a4a1c1d703be 0xe524a2c4a906d6 0xa6a4a3c31b063e) (w 0xc1a14dc29d02de 0x1a0c339429d83fe 0x19ba4a4c6070ce7 0x2334181466f8d2e)))) (q (q (q (w 0x253619683769297 0x1402249c6810925 0x183c18145018952 0x253e45582a68d03) (w 0xc2ea86890b39 0x12e42b5495182ca 0x2556204856c92a7 0x19c24abc5410e2d)) (q (w 0x255c38c46718d22 0x167c2ce800292af 0x256619c832e8b3f 0xdda4adc5410a55) (w 0xf2c243495992b2 0x257e15e830292bb 0x258613d827d0da5 0x1d4a4b1c8ab0551))) (q (q (w 0xc924b2c74f04fa 0x16cc30549678702 0x182e14089548b67 0x126a4aac4090926) (w 0x1a3224dc161094a 0x13c274496990d2 0xd441bb496b809a 0x12402584e892db)) (q (w 0x25c613e830692df 0x14a24b9c4ef09c1 0xaf42cb49758a7e 0x13bc2c949778a7e) (w 0x25ee13e870092f3 0x23fa4bec2250a59 0x25fe22288ff88da 0x260618188e904cd))))) (q (q (q (q (w 0xfbe20d80c107dd 0xa924c1c2510b2d 0x95c2c94915922a 0x89415349858b32) (w 0x26261d48444930f 0x16624c5c3cd0771 0x1a24316498d87aa 0x18a634486288c5b)) (q (w 0x24b246dc46711b5 0x112a4c7c06f00e6 0x155c2cb499186a2 0x1d940ff86ae9327) (w 0x8060f18201132b 0x1ed24cac2031329 0x103419249978502 0x26661fb83f10656))) (q (q (w 0x112a4cdc32b07e9 0xdfc2f6499d875e 0x267e23483248bdb 0x1b824d0c4690889) (w 0xf4419249a38596 0xda44d2c8a307e2 0x1be037890e934f 0xc92487c365088d)) (q (w 0x104c19249a987a6 0xcb41fb4413881a 0xc941e884469357 0x10962128324935b) (w 0x158a4d7c3cb0649 0x9562ba857b04aa 0x15b24cfc467133d 0x68c26449b18806)))) (q (q (q (w 0x4624d9c5750af2 0x1ae4008411986fe 0x16d434685888d73 0x87c11189508b6b) (w 0x59e0b380108447 0x164a1c7c38f0649 0x9ec35d49b587a6 0x129424c49b78e9e)) (q (w 0x26e6471848c8933 0x120e241831f0909 0x1122242c3af07e1 0x22424ddc471069e) (w 0xf5429b48918836 0x26fe2358596937b 0x27062ba81a30af1 0x270e1fb833b07e1))) (q (q (w 0x5924e2c5970ed5 0xabc2ca45a58b4a 0x271e47a83e0855f 0x1134097885f0919) (w 0xebc4ce844501d6 0x243e487844a9393 0x4c24e5c6910b95 0xb1415389cd91ae)) (q (w 0x274646b82a8939f 0x99a4e9c41507e1 0xb4c18145fd8bfa 0x239e473830293ab) (w 0x16d621a85b50c79 0xc9231fc9cb0c7d 0x1092210c4270842 0xe2c1c74425883e))))))) (q (q (q (q (q (q (w 0xe3e43381308717 0x10e2213c0ed025d 0x234c246486788a6 0x18aa4ebc4371397) (w 0xc1a485a90c1a 0x276e27a84de93b3 0x259418149dd869a 0x87413349df8ea6)) (q (w 0x278e47d826693c3 0x13bc3b549e5825e 0x27a6279817893cf 0x194c2ff84b704d5) (w 0x4ca4f5c0bd0ca2 0x27be1f089ed91ea 0xaaa47bc8f7025d 0x162411482c9035e))) (q (q (w 0x194c30486931142 0x1dac229848d0ca2 0x179c2fb883709de 0x2dc00185a70c92) (w 0x133438d87550176 0x61a450c0fb09d6 0x279c41b419b8336 0x12344f8c45313cf)) (q (w 0x21142e486970c96 0x1a44326848c8b93 0x114c2c189f38d1e 0x1bec2e4875093eb) (w 0x1dac16d86da8b93 0x177a4fbc45308aa 0x177e32589eb0d2e 0x271622989f71389)))) (q (q (q (w 0x14fc2a989f50ed5 0x271622689c493d7 0x177e05e85df0919 0x188c18b49c5938a) (w 0x27d613883f08c47 0x27e62a7840f0a76 0x1d6c1c285070ec9 0x1d963b082f10b92)) (q (w 0x1d6c4fdc385106d 0x1aec3b2840913fb 0xfc405480cb01a6 0x20da3b2c76907a6) (w 0x27c44eb49ff89de 0x16a4306862f0742 0x172405680ab0006 0x1d541f884110d76))) (q (q (w 0x3ec1ed83bf0e36 0x1722056c7510df6 0xc417c80ad0152 0x1d7c1388998815b) (w 0xfc406586ba8743 0x1d6c05683f90812 0x8c411780110742 0x27e43b487650a76)) (q (w 0x2b618f85230e3a 0xe864e089e91365 0xe82317c8a70af1 0xfc4049862f045a) (w 0x8b62a7840f0a76 0xe862b584b104d1 0x259417488450ea1 0x1aec06286fb0742))))) (q (q (q (q (w 0x19fc2e585fb0c16 0x114c2c1868f0d22 0x14fc3b0874f09d6 0x27f42a9876b0152) (w 0x17e21d0c3d307e2 0x1a3e133848d10ca 0x23342c44765815e 0x27a6162830310cb)) (q (w 0x1d444f488bf0ea5 0x114c3b286fb05ea 0x13ac41b84ef0ed6 0x104435d8281043a) (w 0xe8429d874f07f2 0x1d3c4b2868e8ecb 0x1dac229868f85d2 0x8742e4883709de))) (q (q (w 0x1d4c4f4875093e3 0x1dac22982ef05ea 0x1aec140883709de 0x1d3c27589f1018a) (w 0x123a4f8c3f10152 0x99c2fc86970c96 0x120a2fcc74f12ca 0x8d412783d9027e)) (q (w 0x1dac22985f905d2 0x102435d883709de 0xfc4054809313e2 0x14ec10e84890eca) (w 0x1d7c11687690742 0x27f43ac80ad0e3a 0x1bec4e285c8815b 0x1d4a116c0b30ec2)))) (q (q (q (w 0xbbc229827513d2 0x13bc28d876b0aee 0xbd40338751072a 0xfe421186bb045a) (w 0x8742a7831f09d6 0x146c2ba40678912 0x19c127c837045b 0x19e3a7854f0eae)) (q (w 0x107c1d0c3851365 0x146c13685768907 0x8c40088063072a 0x14ec241875b00ce) (w 0xc7c3af871d0a9e 0xe52033c32f06ee 0xb143a8407d80fa 0x22fc17a84838ea6))) (q (q (w 0x16242ef85f98df6 0x122c32886530d26 0x1f4277876b08a6 0x874244876109d6) (w 0x1f649e87570e9e 0x1ac37d88a10b91 0x8bc00887510062 0x14ec03e825b0462)) (q (w 0x1d5c18f85230e3a 0x13ac49e89eb0ed2 0x27f4033832f06ee 0x18da033c759015a) (w 0x25a42c4407d8ca6 0x44c3a882cb054e 0x3ac10e80970022 0x14ec38e88cf0db6)))))) (q (q (q (q (q (w 0x113423683d50ed6 0x13ac033844b088a 0x24c1aa801080cf 0x13ac4f540ad87e2) (w 0x1d644fe84d90a6e 0x18de49e89fc8b93 0x136429b854f0b92 0xd5c48984468b93)) (q (w 0xf4c1ea80ad0b92 0x136438e85370a7a 0x185c4ea406780ce 0x186430045c98caa) (w 0xfb401483f08c03 0x228601083768ecb 0x120a467c9ab065a 0x1d3c241c2f105d6))) (q (q (w 0x1a4c2c485f90bbe 0x14ec328821d0ca6 0x244e22989eb0916 0xfe449e854f0459) (w 0x1d6c46787571226 0x1d842758837070a 0x244e4f3875900ce 0x18dc4e2c9eb13f9)) (q (w 0x14dc1e9854f0eca 0x13ac3ac891309b2 0x1724246463780ce 0x244e16582a68b93) (w 0xadc32987510c12 0x1b6c075848b0ca2 0x27563ad821d0ed6 0x14ec4ea824f1279)))) (q (q (q (w 0xf441ea875b0eca 0x1134237846708da 0x18dc033844b088a 0x165a033c63706a2) (w 0x1a4c2c4424f91ba 0x1d4a31bc6510ca6 0x10544d949d585d6 0xc94278883693cf)) (q (w 0x19e3af806713d3 0x10dc469c8d3091d 0x1d4437d80fb13d7 0x16224f8c2f105f2) (w 0x2f42fc49f9917a 0x1a4c318858907c2 0x192c3a786530d2e 0x13ac24589f10ca2))) (q (q (w 0x1d5c116893d08a6 0xc941d283c9079a 0x20dc27784f10ed6 0x1d6c03383970ebe) (w 0x280605e812e8c63 0x18c43ac83a913d1 0xc92033c0670ebe 0x27ec033463186d6)) (q (w 0x193c31a83e080cf 0x280e136857893d3 0x1a5c502c64b0915 0x28264e58434940f) (w 0x10d230ec61d062d 0x17e2505c34311a6 0x283615282ab01f6 0xaaa507c54d0b25))))) (q (q (q (q (w 0x2682508c75101f6 0x3ec21c49a1869e 0x188631083169427 0x159250ac34f0889) (w 0x285e29b853d04a2 0x1d7c50cc37b0649 0x277a50ec8371437 0x9c431749df85f2)) (q (w 0x2b400884e5037a 0x103c1f887650126 0xbc43a74a1f8e3a 0x177e07d85df0ea2) (w 0x69c15a8a0d0ea1 0x108c2bc4a0d843a 0xc0c13a89b71443 0x22fc2fc82f90ea6))) (q (q (w 0x114c2a785df0df6 0x9b4133874e936f 0xf741fc857904ea 0xd0c4338435136e) (w 0x182431e8a0d09ca 0x194c34b86150bfe 0x153c24786510c96 0x19c3b08757043a)) (q (w 0x194c32143dd88a6 0xa9c46a84388c87 0x1d444a180f10686 0xab44e086db02f2) (w 0xf4423e82bd049a 0x1c745078595089a 0x26de10e854f0ebe 0x19c4db83dd0ed5)))) (q (q (q (w 0x10941d043dd8eb6 0x19c3af8a1f07ba 0x28742a7853b063e 0xf76089844a8743) (w 0x25c1e88a030c5d 0x13942258445056a 0x1d4417a86fa8c5f 0x1c741a8862e936f)) (q (w 0x14ec03383a10eb2 0x99a1d0ca1d0a9e 0x154094462f817a 0x3bc0da81bd0db6) (w 0x4bc15e875101d6 0x1a4c2e98587108a 0x194432a86530c32 0x1aea2e9c453091e))) (q (q (w 0xbe4062874f12aa 0xe2427285d30df6 0xfb4054883706e2 0x174e229876907e2) (w 0xc276834510cd 0x226c2ce86630bbe 0x2ec05b86890cf6 0x24142ea85d9017a)) (q (w 0x12bc2fc81d302ca 0x15a42c38199048a 0x1a14349863d0ada 0x194432586530d2e) (w 0x271441b85130916 0x1d542e98757127a 0x1334291875d0e36 0xe843b4831f00ce)))))))) (q (q (q (q (q (q (q (w 0xf5c1e9853f0ec2 0x154c3b5845307aa 0x21cc3ac4199943a 0x28741ea8199048b) (w 0xad4508419993fa 0x1d421a2c21d034e 0x3ec05482710d1e 0xd0c1b8886707ee)) (q (w 0x114c10e834509ca 0x22fc2fc89de868b 0x18f41a285698df6 0x194c34b86150c12) (w 0x114c24686510c96 0x10343ad82450ed2 0x1dac1fc853b0742 0x66450e83d10b26))) (q (q (w 0x177c2b4424580ce 0x2834272834310ce 0x1a5c30a86090c7a 0x122c328864b0ca6) (w 0x1da43b0806708a6 0x27f41a2c757043a 0xfe429d88730eb2 0xf442c9876b048a)) (q (w 0x28741d0819900ce 0x3bc07889b6848b 0x15a605383d8881b 0x27ec3ad893d0689) (w 0xd160cc853b0742 0x16761538a070c05 0x1b6c3a8893d081a 0x11f415e82ad0eb6)))) (q (q (q (w 0x164c2ca844d08ee 0x287403383450ed6 0x66429d821d0742 0xe24185821a868b) (w 0x8d40b788370996 0x4427281bd036e 0x1d940498271015a 0x1d7c38e834507e2)) (q (w 0x66429d83a100ce 0x5cc11a40ad848a 0x25c08a81bf05f2 0x139422582b5009a) (w 0x6de439835108de 0x1d620dec46d0b25 0x19c38e80ad036e 0x2b60cc853b143a))) (q (q (w 0xc0a0ccc0fb0b39 0x9162b781b790a2 0xc2e2a984770b25 0x137a1a2c0bd0e9d) (w 0x119c43943a18686 0x119e25c8520881b 0x161a2cec8dd0b25 0x58424c45d392d2)) (q (w 0x8e60af82388933 0x158a2b0c4ab0ac1 0x5740df45638956 0x7060ae81c0837f) (w 0x8ea0c4c15b0311 0x12ac2af423b82be 0x8de0af82368abf 0x227a11ac15f0469))))) (q (q (q (q (w 0x12ac2b245df8956 0x13fe25484fe8acb 0x140a264c4a70991 0x57c45345038952) (w 0x18f617f89948c07 0x6ba035c06b131d 0x127c26141af82aa 0x152625185488987)) (q (w 0x6c21a4c30f0691 0x128c2a541b182aa 0x151e25185468a97 0x8a2115c1570455) (w 0x55c113422982ae 0x13b625084ec844f 0x6121cfc311073d 0xc34194418582a6))) (q (q (w 0x125e0ac84968653 0x226a328c0c11269 0xc3c4ec468f82ae 0x169e2d380028d27) (w 0xa2d4c5a90005 0x168c00145a18b42 0x168e2ea81648007 0x5922eac5d702c9)) (q (w 0x17740b245d78bb2 0xc5e30f831682cb 0x144219bc627066d 0x1a442e245118cd2) (w 0x170634185c08b8b 0x16e219bc683066d 0x194c2e345b98cda 0x16ee30c85ba8b8f)))) (q (q (q (w 0x195a2e1c6190b85 0x1a242f045d98d12 0x178634586588bbb 0x16822eac68b0ba9) (w 0x19ec2eb45a18cf6 0x186633d861c8baf 0xc5a001c66b0005 0x192431d43178cd6)) (q (w 0x169e32485a68c3b 0x17a230fc6490c41 0x18342d445e98c1a 0x56e0ad80108b53) (w 0x420b5c16b0021 0x574008416182c2 0x57e0af801082bb 0x420b4c1690021))) (q (q (w 0x1ce4008460d8df2 0x189e3a280108c43 0x4231dc7410021 0x1d2400846498db2) (w 0x195e39e80108ca7 0x5e2008c69b0021 0x340bc40098012 0x3e0078178801b)) (q (w 0x5e624e8313092d 0xa9a24bc2730e9d 0x3c448946598c0a 0x9be13786028cd3) (w 0x57a335c9690b09 0xc0a336c00d0012 0x26c29c467b8586 0x12fc4364683876e)))))) (q (q (q (q (q (w 0x169c2fb44bd897a 0x1d8c2858760897f 0x196632c85ca8d13 0x1d8a345c0ef1401) (w 0xf2c4de46918a16 0x14e41e6853c8d2f 0x1b6609886fa8d37 0x16aa37cc63f0875)) (q (w 0x7e4182471d85a2 0x3c004892c8e73 0xe5c29d473d801a 0x4c23a2c21d0e83) (w 0xbac1a2474980ae 0x3544964345917e 0xe5c2234851819e 0x18fc21b489b81d6))) (q (q (w 0x229e41d8302913f 0x165a482c22513c9 0x764281491385b6 0x263e26f84e9126b) (w 0x19f418189770ad9 0x265631c88f90c2e 0x1996276861f0cc9 0x197e2ea865f0985)) (q (w 0xf7c4dbc4b30a4d 0x1d94048892c937b 0x1114223804f07e2 0x15b24ecc3a3138b) (w 0x1a4a4efc2670a4a 0x94c39e49fd86be 0x15e42c9859709ee 0x280e3af85571382)))) (q (q (q (w 0x164a503c0eb0891 0xd444c74a0d8aae 0x28461cb83f0931f 0x287613a853f0af1) (w 0x190212bc2570ac1 0x95c2cc46418ce6 0x1ce429042578b26 0x287e46184908e73)) (q (w 0x1d7c39e4a238c2a 0x11344fb85988e7b 0x2896181875293ef 0x11fe23e847f0649) (w 0x15a62a983a50ad1 0x160a4dac3d11369 0x2541dd4a27920e 0x13b2514c3f507da))) (q (q (w 0xe5c21b46638cc6 0x28b605483f09457 0x14da517c33f0a41 0x2b2518c553074a) (w 0x28ce3af83250752 0x28d6278834f09bd 0x161a4e2c3af1389 0x23142464a3793e6)) (q (w 0x13bc1d04a398606 0x27a64f4848c8743 0xfb251dc4630919 0x232c0974a3d8672) (w 0x112404c83b8947f 0x14ec07588ec9483 0x2c41f14a43888e 0x291e1cb83de948b))))) (q (q (q (q (w 0x292618d83391451 0x149a508c0a91421 0x13ec12b4a4b82f2 0x293e16c873c949b) (w 0x1d4c2fc82750605 0xc92528c8bf0af2 0x24d2237c47308de 0x11ce26f84e906da)) (q (w 0x17962eb85e5035d 0x14b2082c1f90209 0x1d3c11282a71136 0x17e417a82f90ea2) (w 0x39c2bc489b8df6 0x294e1fc8490926b 0x137a52ac3f90af1 0x13141924a5789e2))) (q (q (w 0x1064207832494b3 0x297602681be94b7 0x13e626f84e909f2 0xc9252fca010e9d) (w 0xf82530c42b0846 0xda4419487990f2 0xae452e4a6387a2 0xc6c262825494bb)) (q (w 0x161c50e830294cb 0x29042224a1d858a 0x13dc4a185989483 0x250c52e84e89287) (w 0x297616283029287 0x40c2234a678ea6 0x29ae162830494d3 0x16620a6c0cb0299)))) (q (q (q (w 0xd3c4ed42e185c2 0x250e4a18448869f 0x29b618d833f04a9 0x13dc537c2e50b31) (w 0x14840cf857a94e3 0x86a539c4ef098e 0x126c26f421b83aa 0x13240b7856294eb)) (q (w 0xb8c172873c8ac7 0x29e616289b894ef 0x113422a8a710db5 0x29f616085a294f7) (w 0x14f253fc94b0b0d 0x77c2cb4a81876a 0x9b415b82349507 0x4ba136c24b012e))) (q (q (w 0xd9c22242b7815e 0x11c45074a8586da 0xebc5428a5a950f 0x2a2e1b483249513) (w 0x281a546c28f0af1 0x2a245434a8f889a 0x114c5024a8794b6 0x2a261668302940b)) (q (w 0x293a548c4fd0b29 0x1a0c29b4a4f84a6 0x296c1bd88368d07 0xa8c1134a938ebe) (w 0x12cc35d852d0166 0x162419484230a86 0x18942fb83250b06 0x169c1ad831506be))))))) (q (q (q (q (q (q (w 0x21c01f86930b52 0xf8421a8437003a 0x2344337890707be 0x122c325864d11f2) (w 0xddc3a4889a844f 0x125443f85b30cde 0x195432583e701d6 0x122c439844909be)) (q (w 0x1d7c52d8a6306d6 0x150e1a8876707f2 0x298c43983c91481 0x150e3ac83510a86) (w 0x89a2fbc4f10649 0x2a4c3ab839b067a 0xfe438d87550ebe 0x1d7c2a184cd0ece))) (q (q (w 0x89e3b5875b0d12 0x164a2a1c3c910e5 0x25e441b474994c6 0x1a4c1ad832507a6) (w 0xfc0438689099a 0xf8421a8437003a 0x192c47c88d107be 0xe6c19e8a630916)) (q (w 0x1c6c3af8a930eae 0x89c1fc87670eb6 0x15c03586d886b7 0x195443f88970db3) (w 0x3ac1d883e7091a 0x11c41a588df088a 0xfe43af8a5b081e 0x237e1a58a409137)))) (q (q (q (w 0x10ac21188ff064a 0xf2443986889527 0x2a4c19e8a63085e 0x1d7c1ad87591136) (w 0xca2113c2270eb6 0x16a43498625062a 0x7401f8315810e 0xf841ef8435086e)) (q (w 0x122c32588f911a2 0xd6e0ec81be8653 0x15e2312c0410555 0x17542f7489b8ab6) (w 0x155c4d945d5841e 0x18c1bb45ef8636 0x2a561e683249527 0x28a4192837113b5))) (q (q (w 0x18c49649db9492 0x282c1bb406580ca 0x8403588489417 0x10d41a1837709c6) (w 0xfb41fa8397074e 0x138c1b884de89c7 0x123c32588d109c7 0x2a661c4851b152f)) (q (w 0x2a5c32684eb144d 0x15d429f8a27891e 0xe241bd83251532 0x29243af849b106e) (w 0x2a5e11384330eb6 0xabc129830905cd 0x16542bc88a908fa 0x13bc2ab8a0309c2))))) (q (q (q (q (w 0x126c41b876b13b6 0x10cc3af8689152e 0x18a41a442af844e 0x7418a46298c36) (w 0x7601f83df07c2 0xc5629f822d09bd 0x149e1a184b30a4e 0x18a41af83150b05)) (q (w 0xfc29383df07fa 0x241c21a84370686 0x193447c88d10cde 0xe6c3aa875d0c96) (w 0xdec19283bf099a 0x10d201fc75f0702 0xfc468876b0742 0x126c41b848f0c96))) (q (q (w 0x1d5c3b3839b0ec2 0x1a243ad8227055e 0x23fc5018a40807f 0xf3443942af8ebe) (w 0xc7c46f431587aa 0xc941ea89d88743 0x1d7c4a28a6d045a 0xcfc2ba452786d6)) (q (w 0x250c47f86298b16 0x137c27481d90a4e 0x1d5c344875f06a2 0xc5411645278eb2) (w 0x29b44a283251153 0x18a415748df86d6 0x13a40ec88df1286 0x126c3af835109be)))) (q (q (q (w 0x23fc5068324855f 0xf6c15786908c53 0x1d643b0849b0a4e 0x112201fc227007e) (w 0x13d412b422788de 0xe6c1944257864a 0xa244ea874e855f 0x1dac2a0856d12aa)) (q (w 0xf4c35d884f12f2 0x122c192841b0c9e 0xfe419e8a6306f6 0xca63b387690ebe) (w 0x138a293c541144d 0x2344293876b09de 0xdec192848f0c96 0x126c1948a490712))) (q (q (w 0x1d9c3ac87690ebe 0x23e433789bc8653 0x138e1cd8541140a 0x144433785e11495) (w 0x144c2a084e3140a 0xd0c53a44e38736 0x122c32588d1086a 0xe6c271876b09de)) (q (w 0x20dc1948757127a 0xfc3b4875b0eb2 0x150a194c4cd0ece 0x22f42c144e387a2) (w 0x13ac277876b0a82 0x1da43ad849b09be 0xca41a88767007e 0x1464183403f906e)))))) (q (q (q (q (q (w 0xd3452b43298ade 0x149e45d85868a23 0x2641ef86d9110d 0x21cc224839701d6) (w 0x28c04e454386a2 0x17862a08586813b 0x120201fc03f0d11 0x82c2d546d98636)) (q (w 0x2f40994207840e 0xe5c26a852c8417 0x22ee11f868e910f 0x1bea46fc32b0159) (w 0x214406983531392 0x33c1f840d38152 0x153c29b48518766 0x237e46f83ec9287))) (q (q (w 0x25561da81110895 0xe0405683c91431 0x26f63b086910ebe 0xfa4e4c37b12cd) (w 0x286a4dec837137a 0x1a441c088df074a 0x20dc01f88df8ec2 0x27c43a749d5937a)) (q (w 0x23e452883e1017a 0xe5c3ac854f0c2e 0x28cc19286550c96 0xdec1c0848b015a) (w 0x275434487570ebe 0x20dc01f875b137a 0xfe446f49bd8ed6 0x168c045859e93ab)))) (q (q (q (w 0x824133803700b6 0x2f45008133059a 0x294418183070386 0x18043a787530e7a) (w 0xa5c149861710fe 0x270432a8275051e 0xc942a7848f0af2 0xe241bd83810d3a)) (q (w 0x27543ab84010d76 0x1d7c3b589bd07f2 0x1d6c38d87550eba 0x1a7641b8769007e) (w 0x13bc19e89b50649 0x9d41848a248ebb 0x146c15e86170aee 0x122c50785970caa))) (q (q (w 0x15343af83f914c6 0x25e41e580ac8613 0x26f424c8696937b 0xdec1168325141e) (w 0x15342ba84c50ebe 0x1d6c3b4869d0612 0x2b2184c837007e 0x1a763af8325074a)) (q (w 0xe941e984990a6d 0xdec1c083250d3a 0x1a7641b803f0ebe 0xd1645f83451089) (w 0xb1417c81990df5 0x1d4e1a2875312ca 0x3ac2418a5f0bf1 0x299a241c4471486))))) (q (q (q (q (w 0x120c3ac83450ea6 0x1bea1a2c53b043a 0xbd43a789650c5e 0xd143a8822f05d2) (w 0x18042d9853b043a 0xf4c1e4861710fe 0x298c245842d0caa 0xfe434e87570702)) (q (w 0x20dc01f875b0ebe 0x8be3b583090ace 0x9d405e8023092d 0x1ac2b786fb1092) (w 0x13941bb84af0a6a 0x2a41a1801d09be 0xf7c1f08435064e 0x23e4468884f086e))) (q (q (w 0x192c32783ad0eb2 0xdec24583251466 0x2b403383970712 0x1c6c3aa875f099a) (w 0x1a242b3893d0eae 0x1d6c11788df0702 0x761848837007e 0xc942a989bd0d11)) (q (w 0x741c0875f06f6 0x26ba00ec03f106e 0xffc248403f86ca 0x126c27c898e80cf) (w 0x207c1a884490212 0x1d6423186db089a 0x1d6c00e876b08a6 0x21fc47c854280d7)))) (q (q (q (w 0x1d6c24886550c96 0x6fa117c01d089a 0x126c26f84e909e6 0xd442248109020e) (w 0x1d6423186db089a 0x1a243ad801d08a6 0x29a2035c06b0ed6 0x8bc3484309876a)) (q (w 0xdec1c08a32845f 0x1d8441b850b0ec6 0x1dac229875900d6 0xeea035c01d0eb6) (w 0xd540df43458792 0x27dc1d6c4df09c2 0x1a44216c4ef14f6 0x1d643b0849b106e))) (q (q (w 0x120e00e806b0eb6 0x137a24bc31f1499 0x1ac241835113fe 0x120e3b086910936) (w 0x25e429783810159 0x1d6441b844d085a 0x1d6c00e806b0906 0x272441b40ad8d12)) (q (w 0x4bc42b860a885b 0x2a406986fb0e9e 0xcac49683f701a2 0x14f4218853f012e) (w 0x1aec24c8a310a6e 0x1da41a580eb0836 0x1114458844710e6 0x27141d783f9150e))))))))) (q (q (q (q (q (q (q (q (w 0x74226875b0ebe 0x346056806b0906 0x2b2069c5531391 0x3443ab8761045e) (w 0x293c0ef82e6815b 0x165c53b8293052e 0x283c4e085790d76 0xfe449e84010a9a)) (q (w 0x120c06880ad0eae 0x74226875b00d6 0x1ae1cd83e0803b 0x239a056c39b07bd) (w 0x18cc1f240d18a82 0x2354154422f886a 0xd2e1d78a3c852f 0x7212bc8dd04ad))) (q (q (w 0x15642bc401d93f6 0x120e05785fc87bf 0x28da27cc51b0b25 0x3c421b452f88c6) (w 0x9c04a815a8a87 0x17e619683f482b7 0x29e2319c5070ef9 0x6ec272468988a6)) (q (w 0x1a760e282a88d23 0x26e22e4c4630b91 0x1e1235dc2d308c6 0xb0c18246db8512) (w 0x114c4638a6a8e37 0x1d4e16585888ea3 0xcb41fa83c9112d 0x149434747599356)))) (q (q (q (w 0x1d7e4328a6a8eb7 0x28e23b0c5090e9d 0x1df23b1c4090512 0x3dc2d447698a1e) (w 0xa14544476b81e6 0xc0c12385869093 0x258c5354247859a 0x3e42d34857858a)) (q (w 0xa0c181486581ea 0x142c3be4283857e 0x3439048df8efe 0x24b6004877b001e) (w 0x24f61e983c90a6d 0x1dbc3c381ff0ea1 0xbbc4bc874f0eda 0x138c3ba82fb05ea))) (q (q (w 0x1ddc34f832507a6 0xcf41c2838906f6 0x1d3a4b2c77b14c6 0x25943c0850905f6) (w 0x225402b889692cb 0x1954488887f0eda 0x1e0428484910e9e 0xc9443b837b06d6)) (q (w 0x1bf419e83f90ef6 0x1c43b0487792ca 0x2641bd87210f02 0x112444b8325008e) (w 0xcf4271835110e6 0x1dda3b0c77b14c6 0x1dd43bd811910ee 0x271c42248778ec2))))) (q (q (q (q (w 0x18cc3c049118736 0x1d6a4d7c3850c67 0x275c0cc85870112 0xb1442282050412) (w 0x1db4535824701f6 0x1de417682f30ede 0x1da43a7408988a6 0x185c43f89070112)) (q (w 0x1e1c24886550c9a 0x18cc1c489790d3e 0x21dc1e989af0eee 0x259437e87610eea) (w 0x237c3bd8a6307f2 0x1d6e03683768113 0x122a3b0c3c9076d 0xdec3c0448b88a6))) (q (q (w 0x1dda43bc77d0a0e 0x23e432583850916 0x138c3ba8773015a 0x1dec19e8877064a) (w 0x224193878307f2 0x1d7431949658c66 0x1dec43b89650f0e 0x114c162876292cb)) (q (w 0xbcc3c3876f0eda 0x1e043a7875d05da 0x1af43c285070a1e 0x106c52d877d0eee) (w 0x138c3ba89650826 0x1dec19e8877064a 0x1dcc52286bc92cb 0xfe43bd84130842)))) (q (q (q (w 0x662044c089064e 0x1f4044877708a6 0xb1407d82a70c12 0x1bf43b7876d043a) (w 0xbec17682f30a76 0xc941e483d307f2 0x1d743c3877b067a 0x141c28787810e9e)) (q (w 0x138c3ba89650efa 0xcf43bd8877064a 0x226269858480fb 0x11120ccc5410a4d) (w 0x237a210c4490132 0xb8c2cb407d80fa 0x107e20f838a8a4f 0xd62068c2c501a1))) (q (q (w 0x1dec496474f86c6 0x76c0ee859890ef 0x25961a08324925b 0x26f639088991501) (w 0x111a4e2c0ef0261 0x158c4d949c791fe 0x6240fb425584aa 0x158e173816d03b6)) (q (w 0x26ce0b682110995 0xc124d6c90f1359 0x9ec4c0496392c6 0x23ae47583069303) (w 0x2a2a4eac09302bd 0x276622584490796 0x94411a49db8672 0x14f24f8c53d0a6e)))))) (q (q (q (q (q (w 0x94429e49f7875e 0x14f24fdc3af0a6e 0x27ee1d789fb046a 0xfd2475c27b11d5) (w 0x27fe19689ab0792 0x137a501c3890d51 0x26b21adc4e906b6 0xdda4d6c3f11386)) (q (w 0xd4427449db93b6 0x25264a4852a940b 0x1392506c2250a55 0x28961a18a1b89d6) (w 0xe52513c93b101d 0x8941324a3386d2 0xf241f38896947b 0xc4c24e895087cf))) (q (q (w 0x112c1b883f6893b 0x29060ff8a6a912f 0x1fc250dc1a71435 0xea44e34a438302) (w 0xcf42fb4a45864a 0x138427b866c8bef 0x180c12584a7056a 0x292e2bc89c10aea)) (q (w 0x12a421e8a5b0d05 0xab427084e90b2e 0x153429b8539056a 0x5dc4b28576856b) (w 0x292c15a82350c06 0x153429c85370136 0x139c1588234856b 0x164c2ca8365049a)))) (q (q (q (w 0xb642ca42b189ea 0x92c253866d09ee 0x15e44e085750c06 0xd9449e82b486cb) (w 0x14e429b809b0562 0xd9c27442b18a9a 0x290c3bb42b589c2 0x10f605e83e086cb)) (q (w 0x17f2273c4f309c1 0x2431345fd817a 0x1c92341c80b001a 0x3c3ca800d0012) (w 0x24006860c92cb 0x290e386800f0e1a 0x16642ca83d50ac1 0x3400787289497))) (q (q (w 0x1402526c7ab0012 0x15b2280c52106d6 0xf2c1db44938926 0x15864c68560949f) (w 0x26ca4c6ca830b25 0x13dc2704a5189fa 0x157a52fc1b314af 0x115437a455f8ac2)) (q (w 0x1024362456188a6 0x115436f4a678fd6 0x13bc2904a698f22 0x1b9423187ec94db) (w 0x15342ca45618ac2 0x1d0629f874094eb 0x35a2b0c5611281 0xc924a0c3f10eca))))) (q (q (q (q (w 0x290a1c6c38d0722 0x12021c8c2130422 0x11fc1b488dd11fe 0x143c37d4a7787aa) (w 0x6cc27346fb8e1e 0x29ee0cf852094f3 0x1662540c5310935 0x45253bc59514ee)) (q (w 0xb5c2ca4a83809e 0x142c3874a878ab2 0x2a1c2778a898e22 0x15ec2c58a7a9517) (w 0x1c3453184c71382 0x1c462858710952f 0xaf43808a230605 0x15dc2cb8275052a))) (q (q (w 0x2a6e1fc84c71533 0x1ce62cc82bd0e71 0x2a7627d870d1065 0xfe454e8a230e71) (w 0x131c54b8a9b0aae 0x1ce417487008e73 0x1ce420f87088e73 0x155c4e4441f8e1a)) (q (w 0x107c54bc9c10e73 0x107e3868a8b1486 0x15d2539ca731511 0x231c1814a8b8ab2) (w 0x11fc36b82c31537 0x93c3848597089a 0x9d412982910e02 0x93e26285590e1a)))) (q (q (q (w 0x1c4254ec4ef0b29 0x93c2bc471192f2 0x29cc52185591516 0x1c42127c41f0dfe) (w 0x1c34531870f0ae2 0x1c34531441f849e 0x238c2484711849e 0x26d415e838b0e12)) (q (w 0xcf41fc870d14ee 0x7e410c851d0e02 0x1c242ab8a9891c7 0x148427d8425064a) (w 0xcf41fc870d11c6 0x1c4420f824f1486 0x165c1298576849f 0x107c388824f0ab2))) (q (q (w 0x107e0fc884a849f 0x1c4a388c4530e0d 0x11342cc484b8a12 0xffc20186c691c7) (w 0x1b4c20087f8936b 0x102436149b5936a 0x26c11c4a438f96 0x1f62299c2510a66)) (q (w 0x1fda4dac9b51486 0x152521c6d10802 0xf4c2fb436f86de 0x14062bd85010aee) (w 0xc8c253842f0ae9 0x18aa2fbc31d0956 0x13d42cc462b8bd2 0x165c1b589a894e7))))))) (q (q (q (q (q (q (w 0x26a619e8a6314ee 0x6f2032c06900c9 0x3c33641bd8aa6 0x29460ba8a508cdb) (w 0x29922b4c4110ad1 0x56424e431d863a 0x12764988a1682b3 0x12f22f7c3230bdd)) (q (w 0x1c06e44bd893e 0x11f42b440db81b6 0x15a620c8a4881bb 0x1824d9c1751365) (w 0x2592030c5a10b6e 0x159429c45a18f2a 0x1c08a45b78d36 0x11342234965800a))) (q (q (w 0x29961a889da942f 0x2a2e25384a90a41 0x2a66038806d0c19 0x140a54fc2cb0bc1) (w 0x194a550c4e1056a 0x203c004800d001e 0x141aa89589547 0x13f42af8a90954b)) (q (w 0x3400781608abf 0x1e12553c4a50012 0xcfc2644aa98a82 0x2ab61d787649557) (w 0xf72557c35509d1 0xf442bc43dd86ae 0xcf42bd4ab18aae 0x774270433f867e)))) (q (q (q (w 0xe5c50b4ab39542 0x10dc3a08586942f 0x6660cc848c8e83 0xaaa55ac22504cd) (w 0x111407583971292 0x2432b49498892 0x2ade401800f001a 0x2ae6007800902b9)) (q (w 0x2aee2bb858d0a41 0x159c51389a90af5 0xc9427d8a769353 0x2ac41924abd8aae) (w 0x2af42ca859709f6 0x159c51389a9098a 0x143c28688149353 0x2af607686e49563))) (q (q (w 0x143439ec2ed0e79 0x2a9c0ae8973156e 0x289c007800d0012 0x26a416e82df0ace) (w 0x289e2858ab685bb 0x15da55fc6730b99 0x131c55d4ac18a9a 0xb7616e82191352)) (q (w 0x1e5a4d4c0fb1579 0x13f439e4abb8a16 0x143416e82950522 0xa4427784fd156e) (w 0x188255ec2dd052a 0x143c3ff4ac38a1e 0xa445618009158b 0x32563c2dd052a))))) (q (q (q (q (w 0xa4414a8ac7158a 0x2b140074ac785ba 0xb741488295158e 0xb7414a82910e7a) (w 0x14842b98a908523 0xa4416f821705ba 0x2bc3614291957a 0x115439842dd817a)) (q (w 0x3c00486490e6a 0x2439a4573801a 0x1b5a324c00d001e 0x1b7a39ec0f101f6) (w 0x2c43b94a9181de 0x1b2a16ec2dd0d7a 0x19220c0c181015e 0x2431046498fde))) (q (q (w 0x2af63ff800d001e 0x2252341c00f0d05 0xebc4d64ac580ba 0xce419e88e0935b) (w 0x238605e82688673 0x295a563c0ed056d 0x20ec5004a57836a 0x2b2e13d83029593)) (q (w 0x2b3606080c902b9 0x2b3e0ff805d1255 0x2952506c39b1419 0x129c2ba4a558a7e) (w 0x80c3d844a78956 0x24c1f842018402 0xa5e14b84388407 0x2b463e985050fa9)))) (q (q (q (w 0x1f52166c2cd0e39 0x1174311471d8a0e 0x4f4352445d88be 0x2b56054812e95a7) (w 0x161256bc1a70555 0xd44210494b9296 0x2b6e28787d095b3 0x1f4a56ec50b0fa1)) (q (w 0x16c43044adf8a16 0x114c07d82a915c3 0x5043e54ae3858a 0x2b9e07b859e95cb) (w 0x5bc3e784cb0e39 0x28642644ae98fa2 0x15dc2bc83410792 0x28660b787cf15d2))) (q (q (w 0x22bc47e8a530af1 0xb1415286091186 0x10a42bc4ae98f46 0x1b0c5748ae495d7) (w 0xa94434860f1596 0x1e8c16287d7044a 0x7d44ed4aed8ee6 0x21a43e482a901d6)) (q (w 0x1f3c181860f15c6 0x2862571c1a7058a 0x1e8c571827503e6 0x14e426e84db0a76) (w 0x131c38e44db8fa6 0x2b8c13a88fd0aee 0x13743e884db0bb6 0x1e8c3e981b30a72)))))) (q (q (q (q (q (w 0x9a400d813289b7 0x21a4154876b0172 0x183c22e883911ca 0x239c1818a7f080e) (w 0x1f343dc87d911fa 0x1e8c16287730e56 0x2b8e43887d49433 0x28642a787cf1392)) (q (w 0x136e0d384db0a7e 0x117c331c5d70cc5 0x16142c381d10a2e 0x1a3457483050a7e) (w 0x9d413c82770c1e 0x89415288af10d2 0x1cac3e684db0fae 0x69c3d182c50ee6))) (q (q (w 0x1f441c2871c89b7 0x1c1426d871d8f96 0x219a26dc78d15ba 0xd0c1a887c901f6) (w 0x1f241d489c89433 0x162429f84530a76 0x286427284eb0b0a 0x183c30888d1120e)) (q (w 0x2bbe16287cf0606 0x2bbe57783850f95 0x1e8c47e8ae30e0a 0x141c57787d495e3) (w 0xd342724aef8fa2 0x2962579c4f1069b 0x29842bc857b0a9e 0x9d413d86c315e6)))) (q (q (q (w 0x1f3c28387d515de 0x2bc43e987050fa2 0x29663e987a30ee6 0x18243218a190e39) (w 0xd443e480fb054e 0x894162849b09d2 0x1dcc3e987a30fae 0x2b7452c87051433)) (q (w 0xeda26dc78d09b6 0x136a34dc53d0d36 0x6ec27444db85f6 0x136e17684da8377) (w 0x1d0648389190e81 0xa9a52cc463091d 0x2bc607d8aef95c2 0x235c09a4af588a6))) (q (q (w 0x49c4394af78552 0xd4427485351322 0x14d656e87d2824f 0x92c57481a7024e) (w 0xb1457a87c904a2 0x1f52093c21d0f46 0x11bc3e985050702 0x26c08183091322)) (q (w 0x1f243e78127046a 0x8743d182c515ea 0x49e0a087cb0f1a 0x18244618a590e39) (w 0x49c37180ed054e 0x1e343d182c5043a 0x1b0c16e8980824f 0x8144a849818ee6))))) (q (q (q (q (w 0xc1405a827904ee 0x1744307812f0606 0x1824434805b00b2 0x296616282a7139e) (w 0xb1438281271301 0x1e3426d821d0f46 0x2ba40a387ca824f 0x1b8c0768a590d4a)) (q (w 0x92c50c81a715da 0x49c11b8add04a2 0x1cac3e687b91302 0xb1426d821d0ee6) (w 0x49e382878d0f46 0x7da26dc0b90b3d 0xbec09346a5834e 0x3b42318aee824f))) (q (q (w 0x114c51f4a198596 0xbb40934a5981f6 0x2b761098ae2824f 0x2ba617182e50bb5) (w 0xc1a576c4c70fa9 0x28bc23f4aef918e 0x1f3c57184fd0b32 0x23f429f895295eb)) (q (w 0x283c2c985210fb2 0x2344515853a92a7 0x1f2418380fb0c1e 0x964226847504ea) (w 0x176c2aa80a50b2e 0x2b7457481f90422 0x29841b48978814b 0x153448b85790932)))) (q (q (q (w 0x9663e7827511fa 0x1f6c515cadd15d1 0x153430587d895f3 0x11d457c85970a7e) (w 0x20e442788450f92 0x1f2c183860f0c26 0x2be60fc827b0fb6 0x7742aa8add0bb5)) (q (w 0x28ae51585990b2e 0x2b763ed8af908f6 0xb0c13d88a7158d 0x20e43078aca95f3) (w 0x2945714afb856e 0x1e8c09387db0f1a 0xe0427f40a58e0a 0x14e41b384d9064a))) (q (q (w 0x1f421b3c7cf0b26 0x254c2b587d50976 0x14fc2a6858d0fb2 0x112422383a906ce) (w 0xd9e07580fb0f92 0x141c3ea8a6d15bd 0x1a9225dc19d0fa2 0x20e409882a900ae)) (q (w 0x11d43e444d990d2 0x213c26c80fb06ce 0x1e8c181860f0c26 0xd9e57484bb05ca) (w 0xd9e1b3825915c5 0x1f4428583510fa5 0x3ac07d87c90892 0x15542ed84bb09b2)))))))) (q (q (q (q (q (q (q (w 0x113424744ff8b2e 0x183c30a88c309fe 0x11fa27fcaf50606 0x15342bc85970856) (w 0xd9c27f827511fa 0x14d21b3c7a30f9e 0x166457184ff89de 0x162c5178ae28a6b)) (q (w 0x14ec1cb89ea8b17 0x11fc3e480fb0b16 0xaf429a844d08ea 0xd9e57287cf06ce) (w 0x3ac07d84490f91 0x1e3405283668b17 0x29609387db0e0a 0xd9e3b98add0e09))) (q (q (w 0x7dc02883510381 0x21142c580570f92 0x183c41c84d9114a 0xb945748acb0976) (w 0x49c3ed878d057a 0x14d43b986c305ba 0xb741b381270fb6 0x1e3409386c30e0a)) (q (w 0xe5c45a89b480a3 0x24643258437091a 0x3ec42285cb1072 0x11d423d87c90f96) (w 0x29416e8051089a 0x1f6c38287a30f1a 0x11542a14051824e 0xd9e3e789c8814b)))) (q (q (q (w 0x183c3e488d10149 0x9641b383030752 0x14ec1cb88710faa 0x482052c7a30586) (w 0x16f430d809f08c2 0x2e410f80390b3e 0x4c415382a9016a 0x20e443485c5084e)) (q (w 0x101c202860f0c22 0x1f6447e88e70606 0x1ee4052853f0a9a 0xb0c3b9872b0f9a) (w 0x1c7407080ed0f46 0x1e3409387db0dc6 0x1b0a04fc70500a2 0x144371809f15f2))) (q (q (w 0x1c143d187730f1a 0x27e26a852880a3 0x1f6a052c3c10a95 0x1f4212cc2bd0b2e) (w 0xe40984367896a 0x2e40ac80f70556 0x9ac13c8405816a 0x14fc2948367147a)) (q (w 0x2394434866f04b2 0x1f5c112860f1072 0x1e8c15f82c10ee6 0xd9c202826a84b3) (w 0x2394434866f0a52 0xd9e3eb82251072 0x1f2c0d08a530af5 0x8445388ad08343))))) (q (q (q (q (w 0x10140d085da880b 0x14fc2ac83670c96 0x9d447e82790b2e 0x1f6c3b98259060e) (w 0xafc16082bd03f2 0x68638281410f46 0xd4422388870fa5 0x3ac07d858b0f92)) (q (w 0x19bc1538259854a 0x7e4182860f10d2 0x89438287a30342 0x14820d0c7730fae) (w 0xd9e574858d098e 0x21a4337825909b1 0x2bb212cc7d7044a 0x9d447e857710e2))) (q (q (w 0x12ec12c860f0606 0x1e8c3b9859715d2 0xe5c22387c884b3 0xa9c29580eb01f6) (w 0x1662202c8690cde 0x21c43ea836709fe 0x1014307830311fa 0x49c3ed82590a7e)) (q (w 0x1dcc3eb82250f46 0xaf429a42598f1a 0xd9e09387db04b2 0x13ec2638a610af5) (w 0x6841b344058532 0x14438281270f1a 0x15e452987ca86cf 0x1414107446195d6)))) (q (q (q (w 0x13842f880590fa6 0x70c0eb85d702b2 0x1cac3e6859905ce 0x13f42ed4159892a) (w 0x5e2107c7cf080a 0x141428382070cba 0x14a40ac820f0faa 0x2e4230853f0ab2)) (q (w 0x23f413c8277016a 0xc14213813104ea 0x78c39587cd0606 0x19cc46181270fb6) (w 0x1744434860f0c0e 0x1f5c11282a70c12 0x1b8c16180ed0ee6 0xd9c0acc78d0f46))) (q (q (w 0x6821b3c0510e0a 0xa9c07686e31456 0x7e4182860f10d2 0x68638287a30fb6) (w 0x14d418482e30469 0x21a415380fb0f92 0x1e3447e83030c1e 0x8743d181270fb6)) (q (w 0xb8c1078ae2880b 0x10142a68a0f0b2e 0x83e09387db04b2 0x9d447e854d08c1) (w 0x21a4461860f0606 0x56407682a70c12 0x1e340d0820f0dc6 0x1c143d181270fb6)))))) (q (q (q (q (q (w 0x260a0acc367043a 0x4f41b741a1849a 0x5cc12881290b36 0x8dc0058097011e) (w 0x7841b7420f8476 0x25c0478129027a 0x14c429989f10016 0x1b8c10785970b32)) (q (w 0xd9c0ac82bd0586 0x1e8c09387db0f1a 0x89402887d6811f 0x1463b9878d043a) (w 0x2b1a0acc9810e09 0x1f6a0f0c0ed0cb2 0x1e8c0ac82bd0a6a 0x23e0938051011e))) (q (q (w 0x11ec3e48af10f95 0x566226870508ea 0x167a107c0ed129d 0x4c405a80b90066) (w 0x73c2d180ed084e 0x18242e385d10246 0xc0c13c8277054e 0x1cac3e687b9060a)) (q (w 0x3b422687a30ee6 0x1c140ac86e3041e 0xaac46a8a128067 0x2e42cf80390076) (w 0x3ec0978131016a 0x12341cc840a82b3 0x20e448c864b086e 0x204c3eb81590b96)))) (q (q (q (w 0x10ac2d181650c3a 0x9d447e827d04f2 0x1dcc39587cd0f72 0x1e8c07d833101c2) (w 0x168c1048ad281c3 0x1cac3e687b902b2 0x231c07083071196 0x11fc23d87c90f96)) (q (w 0xb0c15f86e308ea 0x1dcc3e780330582 0xce22687050f46 0x1f243e580fb147d) (w 0x386226847508f6 0x38437182c303c1 0x23c01986c305ba 0x1f6c3b9878d00a2))) (q (q (w 0xbec38287a3024e 0x1460758ad68067 0x165a047c53f12f1 0x21a44c340e18a9a) (w 0x20d451941278c1e 0xce176803282b3 0x2b9a0e7cadb0ead 0x2d426d41e181e6)) (q (w 0x8ee2298586841f 0x5e429480a50a59 0x168c2d585d90cf2 0x96623e89c8814b) (w 0x73a198c4ef0b32 0x110c27440338066 0xdbe04d823486cf 0x1c121ccc5530b2d))))) (q (q (q (q (w 0x3ec3a0440585ba 0xbdc019440b88a6 0x1344ed442b839e 0xd6c221c4e912de) (w 0x23b4205446186a2 0x774272440b81f6 0x22c45d41dd83aa 0x230225dc2a9054a)) (q (w 0xd0423f44d9817e 0x136e4098ac101c2 0x15ac2b783c50a91 0x13ee23f8992878b) (w 0x1bd227fc5010a41 0x2052280c6f10a82 0xc0a295c893126e 0x9f436e453184fa))) (q (q (w 0x12fe25f822a8a67 0x14d641884530fd5 0x19f418185810ad9 0x152e285881a8a93) (w 0x195a2c0c1ff12e1 0x23822c5c6210a16 0x143c40d458d91f6 0x171e28588228b37)) (q (w 0xf922ebc83b0261 0x12fa2ecc30d0622 0x1f9a045c1570116 0x82418344bf8a0a) (w 0x722f8c2790bb7 0x216c389461d8a1e 0x19ce286801c8cb3 0x1a9605e89e31401)))) (q (q (q (w 0x2072361c50f0fc5 0x17445c46e38a1e 0x1c7647c843c8deb 0x7237ac1ff0de9) (w 0xffc246472b85da 0x1d5e284801c8e83 0x15dc1e88341085d 0x1b6c35e43418af2)) (q (w 0x265c36043d192c2 0x2cc35b442f92c2 0x139a1edc3db05ba 0x3455c44e7836a) (w 0x1b6e14985788d7b 0x1a4a1a6c4f50699 0x2214105477386ba 0xb6416b86488f93))) (q (q (w 0x1a0e40586828f97 0x1ace359827d0d3d 0x1a9a2e3c5c71035 0x1c623e6c6b508a6) (w 0xb4c41547118e22 0x3bc3f347cf8dde 0x7ac15547d38dde 0xaa40f283048fb3)) (q (w 0x172c41c86050c1e 0xffc13e8a3890b7 0x221628787f090e3 0x22540f481ed10ad) (w 0x215e16280fb10b6 0x4c40f481ed12c5 0x65c2d1488790b6 0x79c46441978b3e))))))) (q (q (q (q (q (q (w 0xb3422e48bb8b9a 0x232607d876c9183 0x2a1a473c5570af1 0x2fc30648ed89de) (w 0xa4c2a88578817f 0x9f41ff856e8aa3 0x14ce29986f291fb 0x21de43b827d1545)) (q (w 0x34004800f0c75 0x20143e1886c926f 0x114c3f2486d8e7e 0x26c301494f904a) (w 0x169a04dc5370a72 0x1b8207ec0fd01fe 0x108c4e440ff85aa 0x108e076813085ab))) (q (q (w 0x2712264c16f0991 0x1a6a29cc4551196 0x225438c46038cda 0x17429c469b8f42) (w 0x2586287870e92a7 0x180e0078aa70c05 0x3c00680090e61 0x24de403893692c7)) (q (w 0x1e7a4b1c7e112c5 0x102441849718812 0x25c435f49818daa 0x20c423186f292e3) (w 0x264e20086ca9307 0x245a4cbc35106b5 0x13bc1d6466d8cda 0x26d64b78aa4875b)))) (q (q (q (w 0x15922efc3150bbd 0x1a6c3f64565862a 0x1e8407d87ec8d37 0x218602b886093d7) (w 0x17435380fb0d41 0x2a4a4f8c133025e 0x78c41b4a2b86aa 0xfdc19d84309467)) (q (w 0x29a43c7433b87e2 0x28e616581988863 0x1baa529c50f0d95 0x21143724a699432) (w 0x5742744a71884e 0x1ce0398a989527 0xf6a100c1e30401 0x2a2c26543db84b6))) (q (q (w 0x157e0b9855e8997 0x198a332c4a10cc9 0x55c11146638942 0x88e54584fe82af) (w 0x1ee20ecc1d90d79 0x3c43f144ff8bb2 0xffc3c845d98dd6 0xbdc00e478d8f1a)) (q (w 0x2094285881c9533 0x208428588189573 0x1fec1ff87da9043 0x2aee55d87988fb7) (w 0x1bb6375850b0dd9 0x2b063f1850b0fc9 0x20ac563c5071039 0xa9c3a2854295a3))))) (q (q (q (q (w 0xa9a3a2c86911a2 0x2ac400e4ad381da 0x2a7e22d8a9e95af 0xe5c56dc44d10e5) (w 0x1f541ff87f495bb 0x1e343cf4adf9052 0x2b8e22a87ea8f1b 0x2b9639e89a90e0d)) (q (w 0xcea550c15d1541 0x8c4067853b07a6 0x2432118c3b310a2 0x5bc0c3433b819e) (w 0x61e2ef856504e6 0x18821e9c2f7106d 0x14ea2b2c63b0a0e 0x27cc11d45df87aa))) (q (q (w 0x11cc210490d88a6 0x18c552447386a2 0x136606584d893e7 0x27a205fc0c3017d) (w 0x112c2248397089a 0xffc1f8842a8187 0x136435c49e987f2 0x2abc29544d98122)) (q (w 0x2abe1d2853a8d73 0x193c30b884f0651 0x111a194c4910caa 0x4f43574ae788ea) (w 0x2bb628587ae95d3 0xa1c2ed4af18f5a 0x2bd617b8ad68bb7 0x7457cc50f0f2d)))) (q (q (q (w 0x7940fe84ba95fb 0xb14535830303f6 0x1ff43d686170b66 0x114c246850f0caa) (w 0x215c17c870e83f7 0x7428787ad0977 0x2bfe1788afd05d6 0x2bfe57f86e30039)) (q (w 0xaf4024883514ed 0x3ec1aa888709ca 0x143c3d687ff0e1e 0xf4c57f84ef05f2) (w 0x2bd457e82eb003a 0x157a024c2f705e2 0x2bf61d6897303ae 0x2bfe2a082c51219))) (q (q (w 0x1eb43cb84bb1039 0x7424d8afd0a1e 0xf4c56b82eb05e2 0x1e5c0fd881c8977) (w 0xffc00e825b0a1e 0xaf4069859483f7 0x1ffc3cb80fb110e 0xbe4287870f0f5a)) (q (w 0x148c00e81fb09de 0x57c4b985b681a7 0x57e0b0815d02d6 0xf4c17580d30855) (w 0x34e25d8ad705e2 0x8c4498837b0835 0x57c06983b310a2 0xf4c2448ad70976)))))) (q (q (q (q (q (w 0x2bfc46c40498092 0x34e39487250c4e 0x1220fdca271579 0x1be444a404985ee) (w 0x12ee27989b28463 0x1242dbc6c31531 0x21462878a988093 0x132c0ce81a304e5)) (q (w 0x66c0cec4ef14da 0x75c1d6419b84e6 0x142c55e41a392e6 0x24c628787ac910f) (w 0x2b5c277835109bd 0x289e24d804907a6 0xd6a536c9310039 0x26d624d8351136a))) (q (q (w 0x11241d883571585 0xb140cc4aff888e 0x143c3cb8819103a 0x2b5c4da8aff089a) (w 0x1241788a6d003a 0x12a44ed49b585d6 0x2b0c1ab896f09be 0xffc215833b1562)) (q (w 0x7424d89b507f2 0x289c17b804905e2 0x26d616182a892df 0x18824b7c2f712dd) (w 0x742878ab106ae 0x111c22483b505ee 0x1aaa513c04912de 0xffc4f989b903fe)))) (q (q (q (w 0x26741da842b0c42 0x207416283510896 0x143c55887ad0f2e 0xbc422682eb003a) (w 0xbdc024896f144e 0x26ec1c08a4493e7 0x742878ab10ffe 0xf4c4f9804912de)) (q (w 0x34c398496f85ee 0x1edc23186e081a7 0x126c4b5896e9377 0x71434749f395ea) (w 0xc0c15382a9050e 0x151432a86170b66 0x243424681990946 0x66634482c508a6))) (q (q (w 0x1e5a513c8510f59 0x66612d819910a2 0x289c0cc88511039 0x27cc069807f01d6) (w 0x16dc4b782eb05e2 0x26417c811a81a7 0xffc20484d913d2 0xbc44b789f301a6)) (q (w 0x126c1a88a9281a7 0x1b844dd8a388333 0x21463c487b30f6e 0x28da297c2d30a5d) (w 0x14bc36f892515b6 0x16cc34e868e8a5f 0x1e7432a82871432 0x28ec35d85c90e2a))))) (q (q (q (w 0x14042a2854105a6 0x1232280c52f0946 0x13a422681a710d6 0x1e84492835110e6) (w 0x42c08188510a02 0x3ac0cc807f0132 0xd9a0ccc49b12d6 0x136419d89e902ba)) (q (w 0xfe41ff84090856 0xbc4069896b0332 0x25bc175825b15ea 0x107c32a40d38936) (w 0x2bd417b8afc8333 0xbc41e980d30936 0xcee12982e681a7 0xd9e04b80990a79))) (q (w 0x26941ea82710a75 0x2a941d78445090e 0x139425284ef09e2 0x11c026810712d6) (w 0x25bc244815f009e 0x1240698af507a6 0x4e3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,1425454),(25,117660227911766),(31,1026942225236975816),(36,9150566945893011890273),(40,1414224301640867890),(48,163421989087055435124835434502),(50,80274080784430),(51,193522167455831),(53,12618090910408166268950),(55,864778549428609088),(57,96217066496030),(62,14564114486),(68,14020088509751536091179),(69,282270278373146871828672757766),(71,1139543212648267893),(77,9003105606937009922230),(78,64383048328715367900954771),(79,13651113095330942828587),(82,4125806661722910743014263376384913609589063714),(86,12618090910408166268998),(95,6752197464743073595422),(97,66196141802114400809312278),(104,37783396492985339442847800),(105,9150675032284068782177),(109,963870386419859607),(110,9335146994218279608473),(112,1139547611231649980),(126,122407096840672632358789126),(127,7084400972808057208860),(128,707150362641645626),(130,797190466533072956),(139,981886983952629915),(140,15302664404),(147,11843327642267988451354),(166,67707778863162673264296087),(171,2028404386284037923462673126735878),(172,8855446083206707806350),(173,116009685147786),(174,94018043199622),(175,74962367019223544285446278),(176,124804368777350),(178,14905419600110310195234),(179,92918531571846),(180,95117554827398),(181,99515601338502),(188,194620672491619),(192,5608057922228349820951),(194,10847144907794660253702),(195,41875712511468207332971916366540095622),(196,100066833784966),(203,16616688727486171559200521059907477510),(204,194075681103928),(205,42041866001037800211529764890213531782),(206,626472622171607616165485346966),(208,139102986346675),(209,76473450479738993235148974),(215,10994736874783114616842),(216,10994736881380184383498),(219,207262304403512),(221,1058470170803429515),(222,1139544312226996437),(223,837765199746654346),(224,1053944578930204810),(231,14362722390),(236,1067478468093370536),(238,129206173704365),(240,117570471193471488694116358),(253,128654941454504),(256,1080969473349263407),(257,972895731106341011),(259,123616834470152191827386402),(261,1288077325875011598),(263,117570471175457090184601610),(269,7084346957107501006992),(273,76171514199765411257778348),(275,8412701696994047139994),(276,11289920813158069854226),(277,11289920815357093109778),(278,1121530463809020120),(279,27808651550416138681237526),(280,27506087995559712190054414),(282,837769598330101906),(283,1089973376620331187),(284,1089973376486105234),(285,14020088509750865256508),(290,4464580488581832212536),(291,14020966716625669070901),(295,9335174030106943537182),(298,623997044361407790160098787528),(299,626472622208501129055070486728),(300,1139543212178514077),(310,12416606363),(311,837771247530205330),(312,9150409299565088809057),(321,1441187618846318617),(328,139104932995265),(331,27808651491857247890653210),(333,1116998273120780440),(334,1441187618644942865),(343,19109802627395240610011181250073083938),(344,9335174031210683580598),(346,129207784546474),(347,1288059732078313497),(358,123617277192009961460531234),(362,1121528813668999321),(366,963870386016215063),(368,1139540462862344349),(388,1094495670428213395),(389,1139544312227045589),(394,134705946779861),(395,14794739153262386675778),(398,9298280542513911234761),(404,4464621025927824416824),(408,9335137998015148032157),(411,15532626932808100134920),(412,133605361377481),(413,7084401006901038776476),(415,16711753912),(416,75264635291046463315312792),(418,1089990971155439762),(420,1486246156249423882),(421,1094495120471548105),(422,139103993176234),(423,1139539913509396685),(429,8670987639222433071242),(434,1008906378531954727),(435,133605830647955),(439,950361788171845811),(449,15302557841),(453,132506453811412),(454,125359426797713),(455,436897544447148046),(456,8892141388779454971934),(460,1139544311153205436),(463,12470404365078758055954),(464,1089992070801309901),(470,76473450479738993033724076),(482,931043344219167655751412285492),(488,1116992773347090489),(489,1966263),(493,711652309847171095),(494,1058466323049701515),(495,1139547609419415733),(499,1026940026482221198),(503,68916704763853643288092819),(514,7896026205551489368087),(517,8458542304514273450104985848602655),(518,1058469622188777682),(521,1026944424662982860),(525,1026940026482163865),(528,120960977551507),(529,1288061931101593614),(530,1121521666642092236),(531,1288061931101593622),(533,14362820694),(534,15302557870),(535,1116998270905163831),(536,8265123232005697019962),(542,12617969311018801094687),(545,8670996659618042167435),(558,123315045737123898500644930),(560,8670996659618042036398),(563,132506990280809),(567,1026942225773822109),(569,9298240006267967594643),(575,1139536064882999453),(577,2066283061724846432270),(578,1094495120471548054),(581,1585335794821455960),(585,4464634536726975152184),(587,9335169527061703000269),(588,1917155),(589,1982691),(590,9298276039463033012434),(595,16711983320),(605,1117025214511046829),(606,2454431560583041301546289728946210),(607,131956025942106),(609,13282160193960348811304),(612,131957033337013),(613,1117025214578163880),(621,76473745663674069051441309),(625,129207314882773),(627,1085496717980688557),(630,13429734148749316948012),(636,1139544862318469340),(637,76473745596111829109014685),(639,188030850195478),(641,1135039063399170220),(648,132506923581645),(659,1139544860908757149),(661,1966314),(664,1441218405574606903),(665,9150404801458388541468),(666,9298276025712023183453),(668,436899193714614286),(673,12765561280206010277917),(675,13724918087124272185396),(676,1020159311048953521966351392824),(677,16643981419),(680,1121529912375025817),(687,9335169527061702738093),(688,1135030266030686301),(689,31905305734821778495971513306331594886),(690,131951194357894),(692,1121529362753708233),(697,564568365803622983227350941789),(704,11806461178466844139537),(709,128652659474566),(710,10588822942266880737311),(717,16643981359),(718,9335151509363786260680),(719,14351864145614343323654),(720,837768498281513018),(721,14315123789751604543522),(722,2312442300355490579888528234397714),(723,14942159955973048975366),(724,15089733908562725388294),(725,15089887040847405711394),(726,3449143),(727,3481903),(728,28790497372),(729,3547451),(730,37782916774058281973399612),(731,14631231578),(732,3481873),(733,3547409),(736,3449113),(737,3547417),(738,3416349),(739,16644915320),(744,3514655),(745,1418702609883824188),(746,2271877479334687806636249575604240),(747,176473696845838),(748,981870487519322139),(749,1441218405574451217),(750,3186983),(751,1094496219781808306),(752,14020088512500852293692),(754,2150183021712667094620374800023562),(756,3350827),(757,3383599),(758,123709286776896),(759,1139547611030290645),(760,1441187618577784849),(761,3186995),(763,1121522216330772632),(764,118761685434503),(766,3209985700644520189966),(768,3547447),(769,73450656238788712510881960),(770,3416379),(773,13872496542762679066649),(774,711649014735487006),(779,3547457),(780,14647165200672710262850),(781,14315123807345938333762),(782,1425511),(783,14942313105852063088706),(784,80273610948710),(785,15052993570294320398402),(786,11584893080700599877643),(787,1089951383434608754),(788,76473745632148873740386504),(789,2711851),(790,3187027),(791,11437373169657520209951),(792,130307430449352),(793,16107618358),(794,3449175),(795,1589839395187032124),(797,1080944184179867760),(798,1080959577744744497),(799,2842911),(800,3039579),(801,3514715),(804,1008905284121591904),(808,118211795427475),(809,1116972981198831736),(811,1053922586415644778),(812,16107421726),(815,2271889873848535090615370251567138),(817,277331515939561726010775109666),(818,277331515939597768003812868140),(820,11585118278274758623261),(821,1418702609883955260),(822,626472924476817994559859818664),(823,3383667),(824,3416435),(825,1425515),(829,1441187618846343197),(832,226503757889592),(833,1089970077414260850),(836,37782510941183410327478320),(837,10551947485560401289245),(839,282280554095039643588122443794),(840,1062978718233125003),(841,32039338462675541940060166),(843,133605831188693),(845,86447494243346119557873678),(850,3209985700644520189978),(857,9150404794861318774800),(860,131956563329163),(862,1026919682631098536),(865,14630469679),(876,8265136760399987286172),(877,1121530462130839705),(881,16912449583),(886,15704752156),(890,2398346971400487747601),(892,1292583126337929242),(893,11678236702),(904,9298140884736309698590),(909,1441187618846277661),(910,15237406969485557424159),(912,819735405792378934),(914,837749804301860922),(916,864771402066083904),(917,1581102),(918,16980418748),(920,981864992377716826),(922,1008886590141939808),(924,1139547611366039780),(926,711654509138894875),(928,1585333595798208599),(930,8377239354492949303023205873852442),(932,1139544861982884057),(934,1135006073687965820),(935,128657491845258),(936,4612122917623384465456),(937,14020088505352482938909),(939,1425521),(940,1026938922607952007),(941,111063963394187),(942,9335137998015148269772),(943,37782916774043986845720624),(944,981904030141407378),(945,4464548965583463874585),(946,118761685926023),(948,12214255663),(949,123615100291544634567647238),(953,32039965651974048064815110),(966,9150593984536695742522),(996,1364638519540310030),(997,9335061411529963667552),(998,9298140877039728304144),(999,9298239962829606625341),(1001,8855419025868774957083),(1004,11584821018158558404634),(1005,9298167937122211668057),(1033,1139547611231617208),(1039,16108044462),(1040,16242262130),(1049,125358889926860),(1050,13557637262),(1051,1966254),(1052,3383583),(1053,2629919),(1054,176473696845846),(1055,1117015863091576921),(1056,157784281153584),(1057,9150666047626010296409),(1058,1288079525166702614),(1059,86447346669393529881427990),(1060,1441220608355999797),(1061,131951998918686),(1062,157784281120816),(1063,3449209),(1065,8264979067335235330075),(1066,16107962464),(1067,4612095881731566329887),(1068,544999333096521784),(1069,10588723865274370351130),(1070,981886980193509403),(1071,2892063),(1072,194073399123990),(1073,131951999377438),(1074,122407096840658888262115334),(1075,12765709902292852490266),(1076,3383611),(1078,594245071879327059109264850984),(1079,436897544447148054),(1080,36573585126071831024336951),(1081,129207382008018),(1082,1094495670428688586),(1083,74960116241692341310070841),(1084,436897548205703190),(1085,16643981425),(1086,16644964472),(1087,3547423),(1088,16107913306),(1089,8855419025868775497821),(1090,15033172015),(1091,98967590600811),(1092,10551947485560669921311),(1093,8855139778499468304443),(1094,16107651130),(1095,16107700288),(1096,8412683683694915035271),(1097,1966187),(1098,1288079525166702606),(1099,986406529988247702),(1100,1094477525801844870),(1101,1121515068766748853),(1102,11437526296992653131814),(1103,1292583676697788442),(1104,111063963197575),(1105,14430052502),(1106,1288059732078305294),(1107,157784281153592),(1108,75264524669136513131020501),(1109,2629947),(1110,1445688469694595114),(1111,4611978784842518511658),(1112,120960977617035),(1113,1121523864993988761),(1114,1139547611231568050),(1115,1139543212648317130),(1116,2398346971950243561486),(1117,10588683330128273858582),(1118,25569271900),(1119,12952387614),(1120,20771215915288153484462613428554760226),(1121,3514721),(1122,2892097),(1123,21542740060),(1124,6863008500583537827867),(1125,19261038684),(1126,3121473),(1127,118211594502279),(1128,3383643),(1129,23287570524),(1130,2842939),(1131,2580767),(1132,1134987379708313724),(1133,125359426871515),(1134,1139536065151606984),(1135,15704965174),(1136,11437373169657520111647),(1137,139104060145757),(1138,3383607),(1139,1139547609419653304),(1140,2629943),(1141,2398324453952576495638),(1142,9335174030111171633333),(1143,1292563332980850710),(1144,1292563883072208918),(1145,16980418780),(1146,2810143),(1147,3247018808625449877526),(1148,3383639),(1149,2547999),(1150,113643491624268673533354039),(1151,1139536064883155144),(1152,9150593984536427307062),(1153,2892119),(1154,34758794281953104282992662),(1155,3416445),(1156,1121530462063755417),(1157,9150593972441799458873),(1158,4612208489316584456252),(1159,120410617782426),(1160,34759975017706603835285526),(1161,1139544860908806301),(1162,1400652473420890154),(1163,1139547611231699122),(1164,3416411),(1165,12765664863547799822362),(1166,138553565610096),(1167,128653464576030),(1168,131957100101662),(1169,981847947531182163),(1170,1134992872366907451),(1171,837755299443515453),(1172,8929061886975671803965),(1173,2398328957551734079502),(1174,139102986313901),(1175,8265123215508995563547),(1176,12885426223),(1177,972895731307430035),(1178,1121530462130610327),(1179,1080962878159519856),(1180,837756402579324955),(1181,16711983288),(1182,133605831155925),(1183,128657894260832),(1184,65289927304997658451706002),(1185,1121529913046376658),(1186,138554573168812),(1187,131956429463696),(1188,544759813427198308464242081834),(1189,4612208495362153349176),(1190,118211057139847),(1191,9298212975316300472413),(1192,2028404384168011861222355525255174),(1193,3579078203706347593745),(1194,1094495119531794579),(1195,9298275992726473170974),(1196,117661301325958),(1197,13651153631026661179442),(1198,9298167940976341516444),(1199,175934544551992),(1200,10603585566),(1201,981883686357368922),(1202,837756402579759239),(1203,132506453704908),(1204,3121467),(1206,129207314727054),(1207,9150409303963135320161),(1208,9150422813660022513722),(1209,1139543212648317098),(1210,1666466560019808306),(1211,139102985822269),(1212,1139544862318485724),(1213,7084261359569871495198),(1214,13651108582383788974135),(1215,9335079442422691348680),(1216,9298275989428407902297),(1217,9298275991627162722397),(1218,139104060407989),(1219,11585073225236054728730),(1220,1094495670428672202),(1221,1103514963975757970),(1222,139104597278893),(1223,9298240006267967594700),(1224,129207314825370),(1225,684603224963620951),(1226,103674724075314193145274424),(1227,8670987648568281907338),(1228,8412728725739308417174),(1229,118761685852310),(1230,1094495120404332698),(1231,1026944424931451080),(1232,1058469622188753101),(1233,7084252354570109820987),(1234,8412710711340798935190),(1235,1026942225505468566),(1236,981870484633411611),(1237,118211594076295),(1238,8966144560948835467414),(1239,15100985398),(1240,13872496542762007986201),(1241,1117025214578155693),(1242,11584848044703789326362),(1243,13651113095330674655303),(1244,3579082729848245289008),(1246,601707171482019217629267410998),(1247,1139544861244612796),(1248,136905573990569),(1249,118211594494102),(1250,1288079523287638030),(1251,9335079442422691332250),(1252,16175104212),(1253,190771777732696),(1254,173175161962510),(1255,37781330205426611837419534),(1256,1292566082363932698),(1257,1121520016703504534),(1258,98416425255046),(1259,3579082731499056414746),(1260,1026941125121343642),(1261,1026941125120966798),(1262,139103993348301),(1263,7626953570371634206016490371997718),(1264,1396214294534086678),(1265,1292563883072307222),(1266,2066283061724846440470),(1267,75264635363107906382389448),(1269,9298140900131283918875),(1270,188568324718606),(1271,3247018815222519611406),(1272,86446239720610822038478870),(1274,972895731106373811),(1275,1094498968963571890),(1276,563009333559525436),(1277,73450582456316567458594962),(1278,32947139632030936394186758),(1279,118211795402887),(1280,1288077325875011610),(1281,132506184318992),(1282,129207784661162),(1283,120960977551387),(1284,3579082731499056414794),(1285,7305550217668557758546),(1286,111829918476942290041921591),(1287,1139547611231781084),(1288,118761684885527),(1289,12765561280205473407007),(1290,1058466873409683661),(1291,120406858768467),(1293,129206173147179),(1294,940931153109909574209830920251),(1295,28790497368),(1296,1121530461929537689),(1297,21542740056),(1298,129204025663563),(1300,8929206035155875692742),(1301,129205905006731),(1302,118761685925911),(1303,132506990485680),(1304,1139544311555875029),(1305,1966127),(1306,1085496717980950733),(1307,4612208489316651565116),(1310,11437499272096421175334),(1311,436899743470403606),(1312,11806479192865622056977),(1313,8929233021562488823895),(1315,1540347076943732806),(1316,1089990971088363721),(1317,9335169527061367193780),(1318,864790096045736000),(1319,995415378779332754),(1320,1139547061341249709),(1321,10200932376),(1322,136901546647641),(1323,1139539913509134509),(1324,4612122917622981582870),(1325,1121521666105204940),(1326,1441220604597854264),(1327,1139539913509036205),(1328,1121521666105114777),(1329,15302631641),(1330,1058471271455735950),(1331,9150566928848098377817),(1332,47152719110409457467015199),(1333,1441220604597854256),(1335,1139540462862180509),(1336,10552519480646496935958),(1337,1139539913106628796),(1338,1139547611231781052),(1339,1139540463399272636),(1340,1085496717980590253),(1341,1085497268139139241),(1342,960671696029296940649682370594),(1343,4612208486566060326968),(1344,16443531443),(1345,7490215850328657715346),(1346,130306826453197),(1347,1139547610761617589),(1348,15704768542),(1349,16175112368),(1350,1121530462130856089),(1351,120410079993883),(1352,6862891406993494630427),(1353,8670987639219748421766),(1354,1103507267192979656),(1355,9335174030110702108841),(1356,1499182),(1357,436899745752383544),(1358,1139544862318485692),(1359,114852565094406981922807837),(1360,623994324019996159026714984582),(1361,1116991675178483832),(1362,129206978723979),(1363,124806650757288),(1364,9150404784419448447030),(1365,16108036264),(1366,1094495120471548039),(1367,1099011914171326642),(1368,1916975),(1369,9298240006267967250602),(1370,11437499272096421175318),(1371,1053941280395296874),(1372,16913350780),(1373,15704997946),(1374,98967590600806),(1375,3039519),(1376,15705260122),(1377,80273610948655),(1378,10551947470166701629457),(1379,16912449649),(1380,1445703312832978970),(1381,1441187618913443865),(1382,968367938397724810),(1383,2398328957001978265617),(1384,16913399932),(1385,11584825526706189361181),(1386,157240296464410),(1387,1917102),(1388,129207382007955),(1390,129207313866835),(1391,9150666047630171045977),(1392,21140086876),(1393,9150566911255912357917),(1394,981871590654828571),(1395,1139531116342124698),(1396,1080950232500273168),(1397,1121530462734844057),(1398,128655746195520),(1399,436899745752350768),(1400,15705047104),(1401,132506923409578),(1402,1917111),(1403,18136064199188363872485390),(1404,12482723887),(1405,2398346975798534291481),(1406,626472622208528154501192302766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568861,get4 s2568861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a9c496844103b9 0x15540cd819d033e 0x2641b3853b030e 0xf4c13880970122) (w 0x1240698af512de 0x4944df404985ee 0xeec4d540d3862a 0x1672092c00713fe)) (q (w 0x2aba0c3c31909ea 0xe944cc419b8aa6 0x4620cec3790232 0xf6c202419f8746) (w 0x9c60b48aa083bb 0xf6e169854114fd 0xc92138c16104e1 0xdac26f4405900e))) (q (q (w 0x10be217876e883f 0x96012802107e9 0x18fc220c0fb086d 0x215c54c44d9908a) (w 0x1406263896289e3 0x14be13f817d04d1 0x1aaa137c09304dd 0x1814205420d841a)) (q (w 0x284a2cec5cb0817 0xbec00e45c991a6 0x1a764e58a128c7f 0x1b2225fc4bf0fc9) (w 0x23c409741398272 0x1b262778a2e8d77 0x1b62428c6790789 0xa142d146d98632)))) (q (q (q (w 0xb0c453842690d7 0x222e44587b0914f 0x1e6a469c0f10e89 0x2502282c7990a0a) (w 0xf2c2ef42038406 0x1e6605788ea8bbf 0x1cb4496c4ef14ed 0x19b6553866c9283)) (q (w 0x25ae54f89690cd1 0x178615389690bc1 0x7e402b817b03ed 0x1804183813304d2) (w 0x1bf24b4c61710fe 0xa5a0eec2dd03ba 0x23d41f240f181e2 0x150e46a854285bb))) (q (q (w 0x23d609788451521 0x1c6a4b7ca110875 0x24ca2ebc0ed0bae 0x3542fc40cf819e) (w 0x15e42628a948bf3 0x156c341471b8af6 0x2c06c4683864a 0x540cb4933800a)) (q (w 0x38c041812e802b 0x19bc29640838156 0x65e3a783768157 0x1fc2055c0ab0c95) (w 0x3bc07f474f8a16 0xe6c21d40ff81f6 0x26ee12985969333 0x26fe14c82930d79))))) (q (q (q (q (w 0x272e2be851b14ed 0x74e0e981cb0551 0x25e21e8c3d1085d 0x29ba217c3ed079a) (w 0x26ec2be49e989fa 0x13bc28d8ab70ab2 0x8c607d82309377 0x162a27cc4f90af9)) (q (w 0x3400486bd12e6 0x2b5a004caa7001e 0x23fc2cb400d85f6 0x1af61c08628801f) (w 0x7424d8a7915d9 0x1e2402e864b0e8a 0xb6407f8539091e 0x1e9437087a70d46))) (q (q (w 0x15fc3808a4d0f5a 0x142c34940ff857a 0x6402c80530102 0x271409181211426) (w 0x1aa4497879111ea 0x1f743f886e70e12 0x230c24787330f96 0x185441c88d10b8a)) (q (w 0x3fc181860f0c22 0x142c3f94081857a 0x202090c7f101ff 0x129c4e486290aae) (w 0xe241c2837b0702 0x164444389ba8103 0x2a6c324453989fa 0xaf404082e5149a)))) (q (q (q (w 0x2722040c3850a72 0x7e4545853991ce 0x18a615e8a4d060a 0x185c31481750a71) (w 0x3fa29cc48f0caa 0x1fc40eb80ff92e6 0x204c24d85390c92 0x2061c2808104ea)) (q (w 0x1e9c3c8867b0dcd 0x146c2ab85748a73 0x1cb4314ca771392 0x13ec4e446498702) (w 0x20432444fb8702 0x2040b88a968103 0x192647a878e8103 0xe241c282e3029d))) (q (q (w 0x19265388648829f 0x1564324822d150d 0x1a4e247865510fe 0x1cce05489a703b9) (w 0xb0c3f988ed0f21 0x1b1c4978afb0a16 0x1e9c3f886e70eee 0xa4c14587330d26)) (q (w 0x3c2cb89cb0796 0x93c4e4814f09f6 0x2040b981770ab2 0x1ce2040c3850702) (w 0xb940fd414f8956 0x15cc27e859283f7 0x11344bc81fb089a 0x1af20fdc2531382)))))) (q (q (q (q (q (w 0xe141bd81fb045a 0x11340a7859709f2 0x206040844d11e6 0x2a2c22682bd0209) (w 0x1eac47987ef0e5a 0x131c53d857c820b 0x24129857883f7 0x163c0fd8385020a)) (q (w 0x126c07f40098b22 0x234c34040ff8fe2 0x1f7407f881304ea 0x1e9c373879111fe) (w 0x185c181893081ff 0xbec00e848f0caa 0x75c07f881304ea 0x163c00482e505b2))) (q (q (w 0xe141c08105057a 0x126c4b9800c81ff 0x18a400481d701fe 0x261c281050702) (w 0x74558814f12f1 0x2600480ff85f6 0x204004844d01fd 0xd2431581ae8013)) (q (w 0x71c020835d01ff 0xaac15384410876 0x19dc33a85b30c86 0x72082c0fb0a5a) (w 0x2984409414f85e6 0x75e13d892a838f 0x4620fdc2410b49 0x197a116c5970aae)))) (q (q (q (w 0xbcc01942e5832a 0x134421c4033839e 0x286c15441cf8b12 0x188a1a4c2cb0ea6) (w 0x1dfa1aec3fb07fa 0x240c03543fb8a16 0x2542035c4010922 0x64c00981cd0492)) (q (w 0x394183808301c6 0x82443540138266 0x20e1828303040a 0x64e2228a83088d) (w 0xc0a009c0130605 0xb1414b41cd907a 0x1e7c13e87888493 0x1f9c07d879a852f))) (q (q (w 0x241c04482a4888b 0x13f426540898c0a 0x1d7400444ab82da 0x2ad44748a5c8997) (w 0x13e6283881889a3 0x13ee42280fb12dd 0x156627c8389104d 0x1b443fb81411251)) (q (w 0x9f420183ff0606 0x20622b9c7b3053e 0xbec2c7c01d0a1e 0x164e16e812e8b23) (w 0x1fa2314c2bf02c9 0x202c07580fb14ca 0x89a315c5910e2a 0x3b41a886f10702))))) (q (q (q (q (w 0x225409887e901d6 0x20e42c887151016 0x1dcc220465f8c1e 0xc941d187e909f6) (w 0xfd41f8832b072e 0x1b4424d85110836 0x2f405780b50fae 0x4bc17b80a90f06)) (q (w 0x17402c862b0ece 0x234432f805700b6 0x202c3a1860f1072 0x13ee26685910e2a) (w 0x189c0ddc3550375 0xfd419583250ca2 0x126c3ac85110836 0x2a405787d70da2))) (q (q (w 0x1c54405812f1402 0x197e17b87830b22 0x1b4457d828314f9 0x189c03f86510b3e) (w 0x1d0c40487c5065a 0x88a141c5910e2a 0x240f989bf0a36 0x20b452184e909be)) (q (w 0xfe42b9838506e2 0xa0c3eb80bd07c6 0x144453c83250376 0xbfc2c887151016) (w 0x173431a82f70f06 0xe04193862b0cbe 0x15cc41642238936 0x20bc1f684cb0fae)))) (q (q (q (w 0xe5c248886707f2 0xdec1a1843b0fee 0x25b41bb87e9070a 0x246432582230507) (w 0x17c432f85cb1072 0x1643b382f70f06 0x1c54405805b00ba 0x18ac27d82ff0b22)) (q (w 0xbfc40582828447 0xa0e17b87830c56 0x20bc0d382c515ed 0x20b41b8800909d2) (w 0x2f41f1857307f2 0x1e0c2e6863505fe 0xa0c24d832705ee 0x172c48c88390c96))) (q (q (w 0x164438a862b0262 0xaf44a0882e87c7 0x1b4413d8afb14ba 0xcac31383250ca2) (w 0x6ec1f187d7065a 0x1e0c141849b0a22 0x246427d880b05ee 0x4c441c864b0b96)) (q (w 0x209c2ac86b10446 0x1e74410862b09f2 0x24a2141c5910e2a 0x216c41782bd0662) (w 0x4c4141801d1482 0x1c54405862b0446 0x1ac441084fb0b22 0x1e7427c88270ab2))))))) (q (q (q (q (q (q (w 0x1bc415e83308447 0x29042eb8305105e 0x1c54405801d03fe 0x1392141c79d0b22) (w 0x1a0a198c4ef06e6 0x15e453c831d098e 0x20b424d8a610af6 0x2b2c13a827d0da2)) (q (w 0xcc441782c514ba 0xbdc0fa878315e6 0x13ec11180570506 0x202c2ac86b11042) (w 0x88e27c88270f3a 0x64413282a10605 0x13bc1704283831a 0x1ecc176858e8543))) (q (q (w 0xc544bc42238446 0xb861c089c911fe 0x20d2198c3510885 0x2bc49543e386a2) (w 0x9ec241444384f6 0x2f416e820a8907 0x11244ae844a89f3 0x105457580d889f7)) (q (w 0xc14466823a8a37 0x1aac16986f48ab3 0x15ce3d6881d0dd6 0x15e41ddc3cd0775) (w 0x146c2bc4345868a 0x164638887088a37 0x1eb438786f50d55 0x189e28387fe8baf)))) (q (q (q (w 0x13620dcc1b909c1 0xdda315c39b08a6 0x149411d465f86c6 0x241c15384418882) (w 0x3ec2e586051232 0xe82340c453112a 0x11c424b43a188e2 0xc6c1d189c6892f)) (q (w 0x76625481d88d07 0x1a4e2a983a90a75 0x2fa358c3970e39 0x153429b40bf818e) (w 0x2614880088a6f 0x1a0a0c3c321030d 0x1cb453b43218646 0x17960aa85e48647))) (q (q (w 0x132a172c49f05c9 0x129c12a449f8522 0x1262b3804884ab 0x1740ff88410261) (w 0x1a0e4ca83e08997 0x2a9a249c3ff0925 0x29d216cc2d905ae 0x1bf21b6c59706da)) (q (w 0x20d431846bd92f6 0x112408086de8c63 0x406219844d08c6 0x12e023804b13b1) (w 0x2252137c26f0a75 0x1dd2219c2c50b3a 0x46a231c6c5015e 0x8fc045459d808e))))) (q (q (q (q (w 0x1af635e8716847f 0x20a214bc2970ed9 0x1b463c087b104fa 0x77e07081df141d) (w 0x2bea373c27d14b9 0x1c563d386f1858a 0x249436f82d30f41 0x149e2aa85268e3b)) (q (w 0x10e021859d0251 0x26222cec2c50ebd 0x1cb61a8811911b6 0x76626f81d909d1) (w 0x89421d88d50555 0x25e43db47338736 0x20ba39cc44d08a6 0xaa415582c5044a))) (q (q (w 0x1df405e870e8e87 0x2440b0853c8e8b 0xd5c1f8844713aa 0xd5e43a83af0eca) (w 0xa9401e81c50bc9 0xa2438b453d854e 0xbcc3ab47538d6e 0x1d7e112896a8eaf)) (q (w 0x22fa3b2c28f15d5 0x8323b3c70f0a1e 0x189c202420d8a0e 0xdfc23c847711ba) (w 0x11de17b8780880b 0x101223cc2f31575 0x1cf436f4405870a 0x3be4d4878f01de)))) (q (q (q (w 0x270239ec89f025d 0x25dc50647738a9a 0x1e0e3388605130e 0x1e76362827b0f49) (w 0x19b23d9c8c90ee9 0x100c35b47c58ee6 0xfe424544038e2e 0xc76291831c8f97)) (q (w 0x15e23ebc31f1391 0xea4271853b04da 0xe044e489d90a9e 0x94c336426d86a2) (w 0x3844098773094e 0xe9420883f084a7 0xe6623e83988823 0x1c2204dc09b0af1))) (q (q (w 0x20ca23ec7770d4a 0xbcc3c444e389c6 0x1fa632a84908cdb 0x2bc3008ab50cd9) (w 0x1dbc3da84090fd2 0x1242336c6c107a2 0x7bc13447f78812 0x195443f8601114a)) (q (w 0x2bc336801d0fee 0xf443b787b50d82 0x30406487288cdb 0x174e2e982a88fef) (w 0x1bc1da810b1321 0x2026038801c80df 0x1ca2405c7ad0a1e 0x264440cc0470206)))))) (q (q (q (q (q (w 0x1b430e48219016 0x20841da8729104f 0xed44c848219016 0x209e40588270e52) (w 0x1ed400483490f6d 0x20b6246874107f2 0x223c416872d0f4d 0x20e430289070c96)) (q (w 0x21cc22684230b96 0xed4088878906a2 0x209c07580470e52 0x1eac02b88210dc2) (w 0x1eb403787011016 0x1e8c1d7899080df 0xb2c51b472d80de 0x23fc22687a70f6e))) (q (q (w 0x138c19e88731342 0x14ec242853f07f2 0x44404b80910f12 0x11c40c87290dc2) (w 0xebc40587ab0e5a 0x542037c06f0f46 0x74034872d870a 0x3343fb850f111e)) (q (w 0x1a640587290f5a 0x1ca41d9837507ed 0x187403680691016 0x77c12940698f5a) (w 0x204c2128340819b 0x1d6a129c54d038e 0x1504506434186aa 0x259423788728f47)))) (q (q (q (w 0x202e18d8a650752 0xbdc00e82eb1261 0x208607d843a9033 0x209e36581410dd5) (w 0x20b6357805d0e25 0x1f4440d80670fe1 0x20ce2878abc905f 0x207a1b6c54d06d9)) (q (w 0x5b4555483d85ee 0x139454081bf0aee 0x27241b5883d06b6 0xbdc178800506c6) (w 0xa3c063893b04e6 0x131441b416d863e 0x94411c854f064a 0x5b4530857b0af2))) (q (q (w 0x31c139893b000e 0x5b6178828f05ee 0x6fc270850d1005 0x6fe25281750952) (w 0xcfc2bc83d70649 0x197c0df8a6101d2 0x31c00e82f1000a 0xac01182f7051e)) (q (w 0x211200fc16d003e 0xf4a011ca5d1076 0x215c3f1402b870a 0x5b637180e98e1e) (w 0x6620dfc50f01d1 0x24ec545849104ea 0xfe452d87ab0fde 0xdec01582eb0bf2))))) (q (q (q (q (w 0x8e628786aa8333 0x2214215840114a5 0x127c520881c84a3 0x2be42878ab10d56) (w 0x195430b838906f6 0x17dc12888850922 0x206400f82f7003a 0xf4c015819905e2)) (q (w 0x6661aa8690803f 0x94604a80911321 0x1522139c3ff0651 0xa3e31c88f90c2e) (w 0x297219fc51713f1 0x9bc2bc435b918a 0x9be1d2854f07e2 0x7821b1c9930fe1))) (q (q (w 0xf5e099812f00b6 0x278a111c2f30445 0x143605782b70502 0x522a4c0eb0995) (w 0x91c168808701f2 0xc14099813100f6 0x21fc2dd8907053a 0x123c32a864d0c2e)) (q (w 0x5602e81ff08a6 0x199a043c2230b1d 0x6be0d784ed0bd2 0x72401a805309a6) (w 0x171448381230b12 0xd402980fe8447 0x48c15484390392 0x14e2e286051232)))) (q (q (q (w 0xc8a07fc6c91259 0x1c41bb4123945e 0xc8e1a881c9865a 0x6ba269ca2314d5) (w 0x10e40e5804106be 0x29ac30788d10b3a 0x72e1598598835f 0x1b2a159c31b1391)) (q (w 0xc6e1c286cf0a0e 0x186a124c4530491 0x21a276c44f08a2 0xac4043436d86da) (w 0x15de4fb80868563 0x72205c40b010d 0x2bc18d458f910a 0x16ee1cb89d28b3b))) (q (q (w 0x172a2e2c5231495 0x113426c45e98f06 0x22d404345f78f06 0xf7e52d83de8c37) (w 0x55a333c8f10265 0x21a0abc17d0306 0x241c0e7409b8136 0x74433141cf9232)) (q (w 0x3ec16282a683a3 0x89413b853c8d23 0xebc04341918322 0x15562aa8086875f) (w 0x21a29dc53b010d 0x153404347839132 0x154e2a980868a9b 0x21a1d2c3a5010d)))))))) (q (q (q (q (q (q (q (w 0x148c1dc43a98752 0xef629183bc8773 0x21a1dac3b5010d 0x148c11b43b38766) (w 0x153e2a78086846f 0x21a119c233010d 0x148c4c547ab933a 0x126e291849a907b)) (q (w 0x21a24ec49d010d 0xc2c0434841941e 0x21ae2918a288617 0x21a443ca31010d) (w 0x1a5c04340dd81ba 0x6f60de80868d2f 0x292244cc955010d 0x148c12b489f8a46))) (q (q (w 0x22d649e808684af 0x15a21a5c34b010d 0xc2404345698a46 0x22fe4fd80868613) (w 0x21a12ac52304a9 0x245c04348c5937a 0x233655680869193 0x21a2afc5230abd)) (q (w 0xce404348d394ea 0x236e4d680868673 0x21a070c0e1010d 0x136c04348139026) (w 0x66e0cd808689b7 0x125a46ec52315f9 0x57c04344978a46 0x496291812482bf)))) (q (q (q (w 0x21a0cec19d010d 0x21d4043436786ce 0x180e301808690eb 0x21a29bc537010d) (w 0x148c1a241c7838e 0xe8629183a0868b 0xeea349c693010d 0x250c04343bb8a46)) (q (w 0x77e0ef808691cf 0x21a3e2c7c5010d 0x149c043435786ae 0x148e29187428a4f) (w 0x21a3a1c773010d 0x10cc043426d84da 0xe661cc80868867 0x21a129c253010d))) (q (q (w 0x334043406f80de 0x9be1378086819b 0x21a242c485010d 0x202c04344118822) (w 0x1a603480868ee7 0x21a2efc5df010d 0x1acc35140878aa2 0x1a8e445879a8aa3)) (q (w 0xf6a359cae30ff1 0x150c33443db84fa 0x19a633582a48a87 0x95a09ac8ef0269) (w 0x95e18f8319082a 0x53a18cc0970a75 0x145c2c2466b959e 0x124a28bc2c514d6))))) (q (q (q (q (w 0x202e3cf8791052e 0x5d427e81bd1391 0x23b60ed84aa837b 0x5d4477ca630011) (w 0x14842b8800891e3 0x16644c681db0ae3 0x157a478c4fd11e2 0x6f60de88f111da)) (q (w 0x9660ba825913d1 0xb7c10b84fd0245 0x85e558814e8247 0x11e216fc79714ae) (w 0xb7c287801d14f2 0x1d2400442df8936 0x8444d984798ae2 0x13f40ba850f003a))) (q (q (w 0x7e423c881a8423 0x183c33d830504fa 0x1eb4161898710d2 0x5d410885d90dd6) (w 0x6f4091825909fa 0x242c29c412385be 0x9f40db856a8423 0x12ac47781de836f)) (q (w 0x1202091c12302ea 0x6f42ca83d506d2 0x13f409181db0b32 0x22091c38504b2) (w 0x9ec40d86cb05aa 0x1df20dec7ff04fa 0x3a0dec1bd05ee 0x19543f1861712be)))) (q (q (q (w 0x2cc3ff849100d6 0x6f429b82f70efa 0x1f442ab83c90fe2 0x296c4e484250d96) (w 0x1ffc1bd833d14c2 0x241fc86730932 0x14ac14887ad102a 0x1dec19c88fe801f)) (q (w 0xd9c04988da80d7 0x243a049c8bf0aee 0x12742348a850396 0x15dc1d784150826) (w 0xf7446f40b3916a 0x243c52d88cd0e42 0x24c2bb8233075e 0x2a44d541bd8ef6))) (q (q (w 0x43c41c86fd025e 0x23341fc848d0c96 0x6f40758113118a 0x1dec04983af093a) (w 0x2b520e5c697089a 0x11c432a89a510fe 0x2cc3bb81cb091a 0x231437e88cd07f2)) (q (w 0x24c1d78113021e 0x1272059c44d0ef6 0xebc34b81bd00d6 0x1ac07580b280d7) (w 0x2ce03e88cc80d7 0x1ac2238113118a 0x1ae1d7877b0126 0x1c84048807d0909)))))) (q (q (q (q (q (w 0x21d4223804f0166 0x28fc37e40b3875e 0x9440758721021a 0x267c24c87771322) (w 0x1ac1d7877b0696 0x2a446680b3089a 0x1fb2035c07d090a 0x2ce3d2879d09a2)) (q (w 0x1eda087c5350ff1 0x28720dec71d1346 0x189c40341cb8d1a 0x200c0dc801c83b7) (w 0x12a4252850b0a1e 0x141c1c288068373 0x239451e42338ffe 0xb56339880284b3))) (q (q (w 0x5dc0b888330039 0x4e438642df82ea 0x6e60dc87fe8273 0x1d8c07d81390dd1) (w 0x1f84229824901e2 0x7640d3834306a2 0x1294285880309c2 0xb1411987ef0952)) (q (w 0x5d40bb8171149a 0xfe4253880f0ffe 0x29ac30a88c30922 0x1fbc5268a8b03f2) (w 0x5d40b8874d0466 0x4e60dc879502ee 0x5d425283ad05a9 0x12940f9897282e3)))) (q (q (q (w 0x142c3ff41759516 0x4e40b881751006 0x9ca09cc1db0372 0x354092417184fa) (w 0x2a2c10a82de81ab 0x1bea09cc13903b6 0x100a039c09500e6 0x5d630680bf003e)) (q (w 0x1cc05f8aa51511 0x1c1c2c8822e817f 0xfc1a18979070a 0xddc29f84af12da) (w 0x26c42b78a890702 0x23e4283867d0e26 0x841f087170ea6 0x1adc0ba801f0052))) (q (q (w 0x2a405f893301b2 0xbac3808095072e 0x7e09c87050e1e 0x7428483850e25) (w 0x4e408c40bf85ee 0xddc1aa891e82eb 0x18341f5871300e6 0x7c1f480950bf2)) (q (w 0xbac05f815080e7 0x1cc1c4801f0196 0x1ce09c89c8803f 0xddc0318ac300c9) (w 0x1961f485f9012a 0x32c175811902a1 0x54205fc13900ca 0x146c414417785d6))))) (q (q (q (q (w 0x1ec449582750512 0x14240bb831b070a 0x7406582eb0152 0x1941f485f9012a) (w 0x2fc1e68057003e 0x1cb410040bf8eb6 0xbac3ad801d017e 0x1d205fc0650196)) (q (w 0x17e405f80cb85ee 0x1961bb806507d2 0x27c405fc0fb0df1 0x18820bbc6a70d42) (w 0x1942878ab106aa 0x19604a83e90bf2 0x2a6205fc0bf1089 0x2fc3c4406580ca))) (q (q (w 0x25b457a41b98f4a 0x19404a80d90042 0x574502858a83b3 0x2540ec80c702c2) (w 0x3a44bc86e2818f 0x143c55888370f2e 0x206417882f7003a 0x2541db83cd149e)) (q (w 0xdda063c065018e 0x2fc3c840e986b2 0x6ac4da41d98fba 0x1e943f2878f0dca) (w 0x172c30289190876 0x6e20d5c64901de 0x4f415e81770dea 0xbdc00e81ab0252)))) (q (q (q (w 0xd0c1aa8045009e 0x24cc17583970152 0xedc1e78a4f003e 0x25403280c705e2) (w 0xaf428785d68357 0xbac09e83770086 0x175a021c75b003a 0x18c28787ad124e)) (q (w 0x10c3ad801d06ee 0xedc1e782f10356 0x24cc17580a9149e 0x10e04a8065018e) (w 0x1d6c1d489c9103d 0x4e4063804306a6 0x24fc1ff89ee80c7 0xddc411838500ae))) (q (q (w 0xf245468673103e 0x2a403183b9107a 0x1d6c00f8933072e 0x10c178842b06a6) (w 0x18e0328095018e 0x25b40258381106d 0x10c1a9875b00c6 0x27b2021c139018e)) (q (w 0xe5c4ed83e500ae 0x10fc2158353064e 0x3ac2c9404b8272 0xc9c1cb804b0892) (w 0x2a4178842b06a6 0x12e02183eb003e 0x18e09e82f10c91 0x18a032c2f10855))))))) (q (q (q (q (q (q (w 0xc9c1f2863910fe 0x27c2031c065072e 0xbdc215801d05ba 0x18c1788327072e) (w 0x36400f80a90096 0x10c1f580950052 0x59c1de8602803f 0x7c0b5816907d6)) (q (w 0x4e404a80430052 0x265c33986568097 0x12c0b082f105ee 0x2540218029003e) (w 0x25b41c2852a803f 0x25406f80210052 0x298449a4043803e 0xa4010865f01b6))) (q (q (w 0x25441e801f01be 0x2724295404b8272 0xa44b6804b0752 0x7c04a80df0042) (w 0x1f6c418404b8272 0x6f438e878880c7 0x31e1ff887880cb 0x1d3c06cc8230fe6)) (q (w 0xa44b680430096 0xcc04a80df0042 0x59e0548397003e 0xf840b383ff0a95) (w 0x12c06c864b11f2 0x84014896d0086 0x7c019809501be 0x20ba0b3c0a9072e)))) (q (q (q (w 0x2a406c81670a16 0x10c4b68033072e 0x25406f80210052 0x2202021c04b003e) (w 0xbcc025c88d017e 0xd0c1cb8659106e 0x10c01080a906ee 0x7c04a80df0052)) (q (w 0x123c1ff853481b3 0x20e431a864b07c2 0x31c42341678b9a 0x13740fb40c782ce) (w 0x31c2ba809b0a3e 0xbcc1bb834303b2 0x8401480270152 0xc7c073871a804f))) (q (q (w 0x10c06c8761076e 0x4e404a801f01b6 0x114c1ff8a088137 0x1f8c40d87f1103a) (w 0x1aa43e6848e818f 0x26c28780c681b7 0x9c00e83770686 0xe140108033072e)) (q (w 0xf3406c89790ec2 0x10c1de8a4f076e 0x7c04a80df0052 0xa400280e8804f) (w 0xa4505409b8042 0x1c4438380298042 0x25e401380c78e12 0xe5c06c83850136))))) (q (q (q (q (w 0xc7c527801f01be 0x25402183b7079a 0xa62298028804f 0x5740b0837309d1) (w 0x1cc03688368087 0x32404a83a50086 0x27242b2409b804e 0x32404d837706aa)) (q (w 0x9c1d283eb012a 0xe94216409b8272 0x196206cc139004e 0xd0c06c82f30096) (w 0x35c01083771392 0xe5c05483a50136 0x9c1f5801f012a 0xbb40a8404b8272))) (q (q (w 0x8c401487a08137 0x2ad413a834481b3 0x3643ba878f14ce 0x1742d6864b0922) (w 0x7640bb85cd1072 0xddc1a180a913e2 0x35c06383eb0042 0xe5c0138095003e)) (q (w 0x1e943ce8ace81b3 0x75a06fc7750d4e 0x1edc074c05d03fe 0x54636a87870d6a) (w 0x1aa436380e90f4d 0x37c0a880290eee 0x7406380d905d2 0x35c4a389790136)))) (q (q (q (w 0xeec00f83970152 0x12c43583cb012a 0x26e01383e907d6 0x123c39c85810a69) (w 0x4e413a871b1216 0x1e9c39c848e81b3 0x1ddc00a878681bf 0x3643bc871f0ee2)) (q (w 0x192c06f81ff1256 0x17409988390c1e 0x123c4308376802b 0x4435487cd06aa) (w 0xba4179801d002a 0x46435831f0776 0x4fc2b080ef086d 0x246432580db002a))) (q (q (w 0xe5c4f885cb1072 0x296439240158776 0x741a0873511b2 0x21ac18f8011002a) (w 0xd04361801c8023 0x21ac4a380110e62 0x18341a086fa8023 0x25e44a340118022)) (q (w 0x2a404d80c90022 0xf2c04a83bb003e 0xfa41f5804b10d6 0x25e42b24011804e) (w 0xd0c15e85b4802b 0x138427482bb09d6 0x1cf426c80eb0e4a 0x1cc400a88d908a6)))))) (q (q (q (q (q (w 0x18340b089d50e6a 0xe5c05480c9159a 0x21ac1e580950776 0x9c1f483eb0096) (w 0x20ac3ab87a0802b 0xa605480bf0052 0x26e3fa875703b1 0x1e3a014c0a90052)) (q (w 0x7417982ed0166 0xa43ba87e70a12 0x12c1cb80a9018e 0xddc1a180110712) (w 0x7c00a80d70042 0xa601383eb012a 0x211c194866d0e01 0x7417982ed07a2))) (q (q (w 0x1ec2059c0a90a12 0x3e417482810026 0x1cfc36784451052 0x1c4c3c088050f86) (w 0x170c468843b0166 0x1954325861710fe 0x20fa059c0a90922 0xd0c05988430a0e)) (q (w 0x2ce010888106ee 0x17bc059809b0e11 0xe241bb83430052 0x2a400a80d70042) (w 0x21ac04a801f072e 0x9c1f483eb0096 0xfac0088a2b0022 0x126c1984011804e)))) (q (q (q (w 0x58427440158272 0xd44010801502ba 0x25400883af12da 0x14ac008c02707d6) (w 0x4e401383a31392 0x12e0088a888053 0x26e55d80bf1581 0x2a456b875b0686)) (q (w 0xa41f5804b072e 0x162a059c011004e 0x25405983591142 0xfa41f5886b063e) (w 0x85c00880270052 0xbcc40f40b38022 0x9c1d280730022 0x2fc28240c78166))) (q (q (w 0xe5c3ad8343097e 0x31c40f83a500e6 0x12c00880290152 0xfac05983a500e6) (w 0x840cb404b804e 0xa400883eb0b16 0x4604a80270096 0xa604a80210b15)) (q (w 0xfac014819f032d 0xa609c8011004e 0x10a025c139033d 0x8601480950042) (w 0x441c280950ac9 0x2ad44748aca8087 0x26bc15e888d111e 0x7dc1e88ab30b2e))))) (q (q (q (q (w 0x126c179831b05da 0x2ad2059c13913ce 0xaf44468225122a 0x52c1e889af0252) (w 0x69c0d9805505da 0xe141c389e70166 0xf341e7837f007e 0x4e41798119074a)) (q (w 0xddc4b682f30236 0x2b3c3d8403f8cbe 0x32401f883680ab 0xa401083850086) (w 0x7c04a80a902b6 0x86008802707d6 0x142435786d100a9 0x741c383851096))) (q (q (w 0x1406b81490152 0x4404a801f0042 0xe9407383448053 0x9c01481190746) (w 0x8400280d70022 0x7e09c8095003e 0xe1449082f30135 0xd043ad804b0686)) (q (w 0xfac0088021003e 0x4dc1cb80a9004e 0x7e17d858e8023 0xc92010c4c71165) (w 0x4e420d40278272 0xfe09c89a68053 0xfba021c13911fd 0x4e4448404b8272)))) (q (q (q (w 0x25609c841280ab 0x279a04dc1390715 0x4e421240b38272 0x32609c8966818f) (w 0x1d7206bc13914b5 0x4e453140d98272 0x39e09c846e81bf 0x11fa074c13914c1)) (q (w 0x4e43ac41198272 0x4de09c89d88237 0x25fa0a8c13913b5 0x4e41f3415b8272) (w 0x5a609c838c82cf 0x136a0b5c1391349 0x4e411341778272 0x67609c819c832f))) (q (q (w 0x71a0cfc139133d 0x4e411641ab8272 0x6f609c83828373 0xcc20e3c13905c1) (w 0x4e424f41d78272 0x76e09c863083b3 0x1f5a100c1390f89 0x4e413642158272)) (q (w 0x89e09c8a64842f 0x3fa116c13904a5 0x4e423040ff8272 0x8c609c8772845f) (w 0xaca119c13909c5 0x4e41ef42498272 0x95e09c825684a7 0x14ea049c1390125))))))))) (q (q (q (q (q (q (q (q (w 0x2f445341398a7e 0x9ce1cb861a84db 0x1c0a140c2bd0a61 0xa8c31742b385f6) (w 0xb562268a3e8547 0xb7e0fc82bd01fd 0xb8613e83070a62 0xaf408c808f036d)) (q (w 0x148407f86c90972 0xc4c4be408f89de 0xc3c41043138622 0xf2c039431f8622) (w 0x114c50443258892 0x36404a87c70f7a 0xcc61fc8311061e 0xebc439838101cd))) (q (q (w 0xd0628587c0867b 0x89c3c588890f75 0x4bc02b80eb05e6 0x2f4188830d09f2) (w 0x2f427f863910fe 0xc363dc82fb0e06 0xc3c1988a2d017d 0x28fa05fc7030622)) (q (w 0xfe226803f0152 0x264443987bd01d6 0xc3e1d78703070a 0x1cc1bd83a5017d) (w 0xbcc3c5830f0f76 0xaca05fc30d05f6 0x14427442b3863e 0x1eec028c351026e)))) (q (q (q (w 0x16cc32183810566 0x89418986770cea 0x2fc24d82f30f16 0xace2878754817f) (w 0x15e205fc7bf017e 0x2fc1a0430d8a9e 0xce40ad40bf8f7e 0x46a187c3af06a2)) (q (w 0x141c3df411b80e2 0x1dc205fc0bf0f86 0x1efc15980bf05ee 0xace3e58a1c817f) (w 0x65a188c2c315a5 0x213409843138702 0xcc62ad8026863f 0xce64c78351083d))) (q (q (w 0x4521a0c3a3004d 0x270a1a2c4490842 0xd443d5434b8766 0x2761d3809c86cf) (w 0x4ba1a0c34102d5 0xdc11f437393a2 0x2804105826b11c2 0xde05f887f0c02)) (q (w 0x25211fc0fb06e5 0xd5e1d783571342 0x24aa1c1c3a507e1 0x20aa1c5c1331176) (w 0xd8c3e8417782ee 0xe362a7853a86c7 0x1fc440e8a690e1d 0xee62008490876f))))) (q (q (q (q (w 0xeee3d886a315f5 0x76c15580571399 0x11b427484df034e 0x14ac239835110e6) (w 0x42c389809901d6 0x1e04088879b044a 0x21ca1dec49b07a6 0x121424c823306d2)) (q (w 0x26404b80910aee 0xdcc11185ca812f 0xb2c3ea80bd1402 0x67c41586af0696) (w 0x244075846b070e 0x1bbc088879b0e26 0x205c28783d30f02 0x14ac04c8873089a))) (q (q (w 0x4460858103077a 0x1f52111c8cb0fe9 0x4441118a01012e 0xef42958873089a) (w 0x26407583d30f02 0x14aa04cc10b0e26 0xed404c810b9322 0x88e42f87408223)) (q (w 0x130a165c2fb106d 0xcac025434b8cc2 0x5d424787f48097 0xf261d5844d077b) (w 0xe5c1e484950155 0x207c56c8991132e 0x1e6c11280990016 0x12cc40b40ab8222)))) (q (q (q (w 0x13e42e586710a5a 0x1f541cb81110416 0xbee17d87130762 0xbec02b82270a55) (w 0x1e6a17dc4770132 0x1e0411283c985e6 0x44608882fb05ee 0x1c03a8227103d)) (q (w 0xbd408880990016 0xbec1d581bc85f7 0xbe4055878085f7 0x89c03a82fb0222) (w 0x2640058007103e 0x42c1d581bd0222 0x2bc26840758132 0x235c188409984f6))) (q (q (w 0x9ec14e40ab884e 0x114c4638a5c8217 0xecc20b83f08223 0x82a060c7d50182) (w 0x2a6214ec5311076 0x1c4c16282fb8996 0x11ec0ef43118596 0x1e6c22283111056)) (q (w 0xa2c14682f1126e 0x1ec4165871300ea 0x77e0a186af028a 0x165c22282bd15f5) (w 0x1b3c23d854d1226 0xa2e0a287b10282 0xa363cd84450de1 0x74145882b05e6)))))) (q (q (q (q (q (w 0x77c3c0859d159e 0x1b3c165871300ea 0x1abc0a287b10282 0xc7a0efc2750286) (w 0xbdc00e863d00ba 0xa6c17884450517 0x1c4c03a827503be 0x5143d881410596)) (q (w 0xa2a0efc1430d5e 0x1abc36788290512 0x1d41658713088a 0xaf416281768513) (w 0x1e6c222828905f6 0x504165871300ea 0x50c35781450f62 0x19aa0bbc2f103be))) (q (q (w 0x5143d886cf04f6 0x1e042ce81430d5e 0xb2c389814102ee 0xa261cc817483bf) (w 0xa3457d882b057a 0x5dc3c081df088a 0x5040a286cf0f62 0x5de165871300ea)) (q (w 0x1c4c3f384f10f35 0x18f4416831e83bf 0x2412145c713003a 0x1aba146c79b088a) (w 0x9ec14681430cd6 0x167436781450f62 0x5dc1e987810282 0x50e03a82cb0e26)))) (q (q (q (w 0x1e6c176888b130d 0x1c4c0a187d305e6 0x172c30280750596 0x1d40a187d3025e) (w 0x51641b82cb0e26 0xbcc11b81170139 0xe9c05183d90aba 0x20dc202841702ea)) (q (w 0x1674054825b00ea 0x1c4c0a280bd0faa 0x20a204ec1430596 0x8943af85430b76) (w 0x1f9c41583c908b6 0x27405e87d50152 0x1d40a186ef106e 0x2761658713028a))) (q (q (w 0xbac3d881df1055 0x1e0417880750596 0x1a8c17d40a3813a 0x1e0417587b1022f) (w 0x1d40a187d3013a 0x2c436781470d5e 0x1e0417882cb0e26 0x32c1bb40b1813a)) (q (w 0xf941a18327070e 0x173448c86351332 0xe6c058812f0b96 0x1f4c3f3800b000e) (w 0x2743c080750e26 0x14aa003c2cb0286 0x1f54051809504ae 0x33c0b44095800e))))) (q (q (q (q (w 0x1f5404e8781012a 0xb2c0a54095800e 0x2743c082eb0286 0x19440ba4095812a) (w 0x1e00387d5012a 0x50c3e982f1022d 0x1ec403a82cb0e26 0x183c2f885a4812b)) (q (w 0x73441c8241059e 0x2f4345826d13ca 0x25404ec7810da2 0x201439f807f019a) (w 0x50c3e986ef0fce 0x1c03a82cb0e26 0xc340ba40a38f62 0x2f40e682750da2))) (q (q (w 0x7417b87b10f02 0x1ec405187cf0996 0x3040a386af0292 0xb2c38981430fa6) (w 0x272051c00700ea 0x2543d888050e7e 0x51c3578149012b 0x28c20b84290faa)) (q (w 0x1f4c37787e700fe 0x1d416587130286 0x254357409d800e 0x1bbc3f3807f028e) (w 0x30403a87130fa6 0x1fe0a182cb000e 0x1e0413a80bd0399 0x5d204ac7650af2)))) (q (q (q (w 0x1f4c3e780950a9e 0xbcc35140a381be 0x153413a80950516 0x1fc05181471026) (w 0x3043d880df0fa6 0x1c4c0a18007013a 0x1e0a480750596 0xeea03fc2ed106d)) (q (w 0x20dc17b878105e6 0x1c03f86cf0fa6 0xb2c0a180750e26 0x10f410e8272800f) (w 0xaf41fc879b054e 0x153407080cd1226 0x113444184531056 0x18d42e586050fce))) (q (q (w 0x1fd45008a3f0b9a 0x21ba04ac7d5017a 0x28e3c0809d817a 0x169a001c0bf0005) (w 0x2fc2d440b1817e 0x32e05f86188183 0x187a067c0bf062d 0x2fc3114117817e)) (q (w 0x51605f859e8287 0xaba0a3c0bf10c9 0x2fc3b54149817e 0x5a605f84bc8297) (w 0x11720bbc0bf0cc9 0x2fc10741df817e 0x78605f81e0841f 0x3f2045c0bf0115))))))) (q (q (q (q (q (q (w 0x2fc00940fd817e 0x8de05f835c8027 0xf5a030c0bf00c1 0x2fc4604241817e) (w 0x9ce05f84ec84af 0x123205fc0bf02ad 0x170432580e3023e 0x2bec15b85cd1072)) (q (w 0x18ea08fc27b015e 0x4ac077415780da 0x132c0de86ae81df 0xbac3d887130d46) (w 0x142417b801d01d6 0xbe408383a905e2 0xea403982f7003a 0x112c1d480728517))) (q (q (w 0x20d214dc3d306a6 0xabe14d804706a6 0xbe400583690325 0xa6c08382f10516) (w 0x2a940a6816a856f 0xadc01386970932 0xabc0cf804705d6 0xa2c00581070326)) (q (w 0x53617c82f10536 0x560a6801515e9 0x76c4c285630b31 0x20d40ad80430746) (w 0x134176810705e6 0x1b40028353002a 0x48401f88b0829b 0x2a2403983850746)))) (q (q (q (w 0x3ac24d81d70d72 0x7da0c9c10d009a 0x5cc0c485030a3a 0x13942ef823502de) (w 0x67c1b48499090e 0x5340c988750126 0x2c002804d020e 0x1b41a982f3106a)) (q (w 0x1b41a98151002a 0x2f416e8a00820f 0xd4c0368958829b 0x112a002c107000a) (w 0x82a036c353064a 0x1b441b41079196 0x17409a406d800a 0x1bec01f86a906ca))) (q (q (w 0x2a40b989450712 0x177c0b5821d046a 0x21d41d7840d08da 0x126c0ed836b00d6) (w 0x2c0eb84e5154a 0x1400e801506a6 0x44c023804d01d6 0x74558806d021a)) (q (w 0x8bc5584005800a 0x2b64549400b803a 0x10840028161000a 0x11e13e89de802b) (w 0x13636a86910d89 0x1792036c8ad14d5 0x261c15582bf0582 0x89409885cb0c0a))))) (q (q (q (q (w 0x44e0938304821b 0x49e13d80af0519 0x1a8a09ac0390bc9 0xbfc09386cf027a) (w 0xc41d3863a82a3 0x1841be83f1004e 0x2d420e85690236 0x4bc00c842b0152)) (q (w 0x18242e881311402 0x1e6c39f8151130e 0x78c09386cf088a 0xbfc12d86d100ee) (w 0x183c18182050d5e 0x4c40f4801d10d2 0x44c4c386090ba2 0x83a00cc4450f36))) (q (q (w 0x642d185d500b2 0xc0c0f4827904ee 0x17443078131025e 0x261c089860910d2) (w 0x11143cd873f100a 0x83c02c8ae88033 0xc639f8131025e 0xe401a80790d5d)) (q (w 0x1b3c28785e5027a 0xaac0528805099a 0x173c30286710b72 0xc042d180310b96) (w 0x1cfc402827904fa 0x49c3678445044a 0xbfc35182c1057e 0x1e6c2668019058a)))) (q (q (q (w 0xf8450b848c8063 0x183c30a88f91186 0x1e650f85fe806b 0x275a052c0af04ce) (w 0x8ac07c84510a4a 0x16fc2f98145019e 0x2141e380a10b7a 0x3940718335002e)) (q (w 0x170c3f440178486 0x182c2b78269002e 0x29450f86850bfe 0x168a00bc409015e) (w 0x235448d4085828a 0x12b429440a18552 0x33e05789e4814b 0x14c2071c2250a19))) (q (q (w 0x1e22072c9871156 0x264209ec7a501f6 0x9ba081c3b10206 0x294c00e4151881e) (w 0x5ce18d86c682d7 0x256a0c4c3b30631 0xe320c9c4370c82 0x441f6419f874a)) (q (w 0x7de195802683af 0xfda115c4f51081 0x1caa0b3c3f502ce 0xbb430e42439562) (w 0x117c11b849084df 0x18044f0853a8517 0x123424986550a7e 0xec419686568537)))))) (q (q (q (q (q (w 0xabe00283f107ea 0x21ba15bc0fb10dd 0xa042cb42cf8812 0x216432a853f0c2e) (w 0x1e455a42818922 0x90c14087ae85bb 0x20942a088588503 0x9aa140c44d0502)) (q (w 0x2afc3d142f3844a 0x12cc08242fb9112 0x170c0094105829a 0x195407b861710fe) (w 0x122a009c3b910de 0x28c32c42ff86b6 0x5244db80ac8147 0x23e4229839b0a82))) (q (q (w 0x2b6245864b0cde 0x16b431a804707c1 0xea44734047909e 0x61405885e28293) (w 0xc4642987dc861b 0xbca0c8c3010321 0xb1439342f3817a 0xffc2a080ad121a)) (q (w 0xffc43d8ade815b 0xc5e2fb85ca8603 0xfea18cc0bd1221 0xc6e5448745017a) (w 0x1fb43c388890f41 0xb1407289ae864b 0xd4e1ff82b6866b 0xa6e14d86b10c95)))) (q (q (q (w 0x1b9a111c2231111 0xb8c54e435b9446 0x18dc3a042e38aaa 0xd6e1ff835a86bb) (w 0x261a1b5c58d0415 0x1ed43c28831058a 0xe3616280e486fb 0x260436a80af10dd)) (q (w 0xeae07d838e8753 0xaac0d682830109 0x20e430285ad0c1e 0x225418f85cb0b9a) (w 0x6b64f280b9016a 0xffc112827d08f9 0xb0431442839202 0x51405880830bb6))) (q (q (w 0x195402c86170107 0xeac1c480670d3e 0x1de438f80b70176 0xa0c18c89110eee) (w 0xc620a2c0fb0256 0x9f4352428387fe 0x51419a8787044a 0xbec3db433581f6)) (q (w 0xbee21583350ede 0xcd61d289f50335 0xeae3c8878d0915 0x16921d9c3850f21) (w 0xc1c31788fd032a 0x185c300884f05a2 0x193c43880f50a8a 0x114c04e84930caa))))) (q (q (q (q (w 0x10ac3c8878d0756 0xe143cf87230f26 0x1fec04e87868757 0x2f4011406380c6) (w 0x2f41ff886e813b 0x55e03881568773 0x168c2e8820f0481 0x8140c882770c12)) (q (w 0x2c42f343bb8412 0x30606081de8163 0xd12023c0bd008d 0x11ac0ba844901a6) (w 0x302069c00506a2 0x123a060c8010e76 0xf2614583c78caa 0x1dfc1ff80bd05b9))) (q (q (w 0x230c03342dd8fe6 0x193c03343cb8c2a 0xffc0688787008e 0xffc14d8740808f) (w 0xbdc46e429b817a 0x10c421c43cf8936 0x23a1eac78f01de 0x23441ea81f383e6)) (q (w 0xf3c3b682e10c1e 0xd0c46e89730f3e 0xf5624d88b706a2 0x3c622a82c301e1) (w 0x9c08c8371085d 0x36445b8351113e 0x10aa1ebc49b0a22 0x3c436e83d7028a)))) (q (q (q (w 0x69c3bb87850eea 0x22dc1a8834312e6 0x1bca0a2c3cf0936 0xb8410887eb01e2) (w 0x3bc15588690c1e 0xe5c1b883f28423 0x190c097843b0152 0xaac21586090ba2)) (q (w 0x25cc0d380fb0e66 0x22dc28880d90686 0x1faa1b8c2250936 0x894108837103e6) (w 0xd441ea83cf028a 0x25cc45b81a70686 0x2aec0a2c49b11ba 0x237c0a28af483e7))) (q (q (w 0x82418f4211828a 0x50c10785ab00b2 0x1144140840704e6 0xefc1c485c90d5a) (w 0x27941c0837b004e 0xb0415f822504fa 0x3ec39d880101ca 0xaac0be81348287)) (q (w 0xa064728869113a 0x11402780a70251 0xdec08c8359004e 0xcdc30940458492) (w 0x101c01785db0982 0x16410782730b46 0xe2419385c90d56 0x6b4022805706ee)))))))) (q (q (q (q (q (q (w 0x142c36587fd0e6e 0x9f44f280e30286 0xb0415f82bd044a 0x3ec07282c30dda) (w 0x1894086402f9582 0xc7c2e582090c0a 0x11607d8225112a 0x183c10785db0b45)) (q (w 0x1ab402282810076 0x200439d88150712 0xb0415f827d044a 0x176a01dc0fb01ca) (w 0x21a42d180610c1e 0x1cdc155820f035a 0x142c26b83470ffa 0x2e405a802f0076))) (q (q (w 0x3944f282bf0582 0x9f45608ab101f6 0x84411281450b8e 0xbe0a2812103e6) (w 0xee075832100e5 0x1b340548029055d 0x10ac01d80e313ca 0x237c13e822505ba)) (q (w 0x19c404f82aa808b 0x101c172404f8c0a 0x19fc183856d0ad6 0x165c29f804f0c22) (w 0xafc160892708ea 0x9f411280e5057a 0x1a0a027c50b0e6e 0x11d41cb80bd07fe)))) (q (q (q (w 0xec49c8ae70856 0x114285804f01d6 0x2c17b88df04fa 0x125c289849b0256) (w 0x5140f9802f0b8e 0x2234017c1450242 0x15941d380268077 0x20dc08d889f07e2)) (q (w 0x6ec3678029008b 0x38c24d89dd106e 0x3ec13e89e50152 0x112027c2251102) (w 0x2a4027832907f2 0x9f414189e50856 0x6ec17b8633044a 0x277444080fb106e))) (q (q (w 0xec43e88550936 0x2b7c523403b805e 0x25340ad83270856 0x55c31d83e312da) (w 0x1161a8800500ea 0xf8c31c85b300a1 0x13e03a8157008a 0x541d8804b0085)) (q (w 0x20fc21583230aca 0x13c283832902e2 0xbdc319822504fa 0xd3c43e888d106e) (w 0x21541a880050936 0x10aa01dc02f0076 0xec29540439402 0x1104348402f805e))))) (q (q (q (q (w 0x184443488d1120e 0xdf201dc2c50c1e 0x14d407d82f715c2 0x1622025c79f0fd6) (w 0x21a448382a9151e 0x10a027c60f0c22 0x54224832301d6 0x17443468589089a)) (q (w 0x1e140c8860910d2 0x13c52e8a6b05ee 0x137c27484eb034e 0xb1400e804b06a2) (w 0x206c3cf88310a1e 0x10e266849b101a 0x193c42784670ad5 0x114c2c184eb091e))) (q (q (w 0x2bbc22981f9117a 0x150422982f7052e 0x12e3cb850f003a 0x1408183230e49) (w 0xa3c56e83e080a3 0x10ac3c680bd1016 0x1b7a030c2970eda 0xc8c028810107b6)) (q (w 0xd4417b876d00c2 0x143c00e804b0f1e 0x10c3d087970a82 0x1944013404b805e) (w 0x572030c5110702 0x6ec27480610392 0x148c0c6813480c3 0x18042d98895113a)))) (q (q (q (w 0xb0415f822510fe 0xd0c030409f81ca 0x133404f86451426 0xa043074061803a) (w 0x29e13e831f060e 0x59410483890d69 0x5a42b78407022e 0x1843438451089e)) (q (w 0xb0436a80a7013e 0x9f407280e3057e 0xbdc17d8787044a 0x20443a5850f003a) (w 0x126c3f6881d13d6 0x12c0178043099a 0x10ac05685b680c3 0x126266804901aa))) (q (q (w 0x71442482870bc9 0xec53f87790072 0x1a042ac838d0ba6 0xb142a080fb08a6) (w 0x183c25882588077 0x1dd413e86e7036e 0x27e16285410fc6 0x27c01dc8570075)) (q (w 0x10c26680610092 0x392024c04b005e 0x40c4c8806501d6 0x10ac191815d0762) (w 0x11e002827d008e 0xaa4075831309f5 0xb142c286950b66 0x69c02387871552)))))) (q (q (q (q (q (w 0x137c27484eb05ee 0x12451a800b06a2 0xbc24d80430096 0xe3417b87768087) (w 0xbc3fd87f90622 0x1fc4287801d0f22 0xbdc48540478086 0x13ac0d3804f14ba)) (q (w 0x11c1a884df09d2 0x1fec28782c5003a 0x126c02187910fe2 0xec4404043805e) (w 0x2b4419c887d07a6 0x1334017849b111a 0xee02188550086 0x171a017c02f1572))) (q (q (w 0x22406040438076 0x3dc07983330172 0x3442688a7f0c22 0x9f4373838d036e) (w 0x150457a88df044a 0x2aec01782c50086 0xbe01d81210076 0x10e43e803b870a)) (q (w 0xbdc36781270f01 0x20dc446888b0282 0x11e095852b01a6 0x38c024c3d30c65) (w 0x209a025c88d01f6 0x223416180470a0e 0x11c0728048808f 0x34c44080fb0096)))) (q (q (q (w 0x2b44295888d0256 0x10e021802f0076 0x198a023c4170855 0xbdc31940498e7e) (w 0x20dc43e827d0097 0x3ec0768464809f 0x5dc06581d30c8e 0x213c2b585150666)) (q (w 0x184c250836110d2 0x29fc4a583c30c1e 0x224c02780d114ba 0x21f42a0888d058a) (w 0xbc24480430076 0xdc417b876e805f 0x22dc46e83510f4a 0x1edc3c4849b15e2))) (q (q (w 0xee017888f005e 0x3b41a883130dc1 0x223c3c480eb027a 0x27f2021c02f15e2) (w 0x219c2c180b90072 0x1a3409781310556 0x19bc43f85b30c86 0xe622986770cea)) (q (w 0x219c020827f0bc9 0x16cc4688a3d0556 0xb1c32a864b0c02 0x114c11285e10592) (w 0xe429484b5091e 0x1dbc1128193073a 0x1ea4393845305ee 0x7428585410f12))))) (q (q (q (q (w 0x160a01cc7ad0a1e 0xaac22688690d1a 0xbdc3b782251292 0x13a426f81a709d6) (w 0x10c01c87a506a2 0xec2a087890936 0x143c00e8af10f6a 0x1e9a01cc02f0f5a)) (q (w 0x223c01c803b870a 0x5f444e402f805e 0x10641387f08073 0x10441bd81f702cd) (w 0x2bc02b842b0d7e 0x4bc0988a010152 0x1db4170860f1072 0x25c408f80168087))) (q (q (w 0x1e7c39187930d7e 0x12644438072802f 0x36419a80c8809f 0x9a030c04f06f6) (w 0xdec19580d90706 0x20a044c04f02ce 0x46c00e408380b2 0x29e2e88130813f)) (q (w 0x2b629781fb04cd 0x83c04580390b45 0x3e407a80ad0172 0x128c25085848073) (w 0xd5c22685868117 0x15dc29d84990a7e 0x181448382a7043a 0x84c2d040c1875e)))) (q (q (q (w 0xbdc3b682e3011e 0x3240e380ee8193 0xbc52882f70086 0x7455d888d0f3e) (w 0x16c2021c7970a1e 0xb4401c40c988a6 0x18542ff83031092 0xe1406487908073)) (q (w 0x1e4c3c78039111a 0x7417b876d0e46 0xe63cf87970a1e 0x89c1da80710e49) (w 0x3ac01c80051322 0x1e5c287801d1576 0x2342d680ac8073 0x279439e85cd05a2))) (q (q (w 0x1ca046c12f039a 0x32605480ad8822 0x1e4c00b8453011a 0xeac1d9879f0e46) (w 0xbdc14b80390eda 0x22343cb850f003a 0x5e01780430f42 0x23653f853f0311)) (q (w 0xc8c03281150202 0x143d0833d06ce 0xee4215406586a2 0x1e3c1d9812b00ca) (w 0x1db414b8039002e 0x7402187a105ee 0x1e5c4468abb0a1e 0xbc02f0f3e)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(2,1794187),(3,131956496031856),(4,139104932995288),(5,124259512303790),(6,1917087),(7,139104932937830),(8,1728663),(9,136129065442891743825712991867198471610390),(10,1058466873409618054),(11,9150449853947336671263),(12,4868318102952823195203302567895071),(14,1425454),(15,15033688160),(16,9187564034427402395801),(17,37782289463144991978414102),(18,118761685377159),(19,14228750536),(20,119311441690777),(21,1843383),(23,1116998273187340319),(24,39881606779602410751957295374520475679),(25,14362787926),(26,97024377391585950889074710),(27,8782565635006407006921443971874822),(29,132504036835392),(31,8154429269954737201178),(32,56081535696920),(34,56829628883525681144959145951035252848),(35,1013429225653477462),(36,594245072801799372982586802216),(37,16107561014),(38,6369300603218489616740098515394584),(39,1139543212581118066),(40,71032472544639935008972858),(41,69288159443515199456957111334787563537),(42,968386083359498375),(48,1139543211305787506),(49,5111781306087448420057146502406170),(51,193522167455831),(52,968379482598424640),(53,986406528108871734),(54,37781330209935160542363690),(55,8670956108524597166144),(57,1974484),(58,131956093378672),(60,20871651416),(62,14564114486),(63,1966273),(64,9335174030109896605854),(65,435581536260639390488881666959189836161030),(66,247603725516224686323537100806),(67,1121515066619011186),(68,9335137987014796886130),(69,208915598712892),(70,4361101870629923679350866731040824),(71,626470506329796635004422856759),(73,8338914727845095194738),(74,41377089701773414897772038017914232858),(75,986406526297202802),(76,37783174906860529969782809),(77,16175079636),(78,309512516093767536779098251295),(79,118207567421486),(80,284754017687187867269845041178),(81,594266230811450581361732804634),(82,111829918476949987696984103),(83,235847324745742),(85,2398342469450127876118),(86,1085485717965160562),(88,1346594981489491974),(89,9187577558972931694792),(95,255045873415242229076319330314),(96,8458321943937046274774980425637914),(97,66196141802114400809312278),(99,136904298930380),(100,1085485717964865559),(102,1139547609688113266),(103,2066283061724846440473),(105,9335110970919221674142),(107,136903762043084),(108,1139543212648243404),(109,12987642858157554925584),(110,9335020892325443477618),(111,1810649),(112,1139547609687883890),(115,121510733349021),(116,136903761952921),(119,981886983817388059),(120,29319808766378283138105373),(126,14942272559708702466054),(127,1139543212648005808),(130,1282437145754741668977888429077720855931510810),(131,3579082729297818148878),(133,11806208971389616201745),(135,9298276029017134923869),(136,4612122917623384465464),(137,34759015660898587941142554),(140,139103053611165),(144,15705309280),(145,139104395567159),(146,981902926334189683),(155,120410080870554),(156,115460667252850),(158,8043645209524696244251),(163,14942272545964605792262),(164,1121520566727778418),(165,15089702383366206349318),(166,3210102802481504575514),(167,1531950),(168,1121514519010951282),(171,1080960127635415152),(172,8855446083206707806350),(174,94018043199622),(175,74962293205176722878677106),(176,124804368777350),(178,14905419600110310195234),(179,118210788769934),(181,11678187544),(182,76170370127762595951108143),(184,4464621025927757307959),(185,10201333784),(186,1843412),(188,194620672491619),(192,5608057922228349820951),(194,10847144907794660253702),(195,1139544861915750605),(196,1098996516981465202),(200,52174531574135881825906638357912756270),(203,986399382491603098),(204,129758144094347),(205,1139528917520367730),(206,123709487759474),(207,1121514519010885746),(208,139102986346675),(209,76473450479738993235148974),(213,9335174009766783688818),(215,170159794802573447013674270624883453288474),(216,10994736881380184383498),(220,1139547610023690428),(221,129207784300683),(222,1736849),(223,8043492053602328338479),(224,1053944578930204810),(227,139104396075227),(229,1020159315624173911803374870587),(230,2398346976348290105366),(231,126035128862779262621941786),(232,277331515939561726011110653986),(235,118761685827735),(236,1139547611097555148),(237,130306356625550),(238,963870386419859479),(239,15053106169082507141192),(240,14351832620417824284678),(251,118211728736455),(256,9335174016363585175666),(257,65289927304997659861041304),(259,123616834470152191827386402),(261,1288077325875011598),(262,79172421034033),(263,14351814606019314769930),(266,1974477),(267,1121528814138777714),(269,7084346957107501006992),(273,299610809352798466244438581279),(275,129207314366606),(276,11289920813158069854226),(277,9335174026811630264434),(278,76473745564587181741637746),(279,1058470171944370350),(280,581898015011903361951812608114),(281,129207314882764),(282,837769598330101906),(283,15052993577442018517068),(284,9664061456),(285,14020088509750865256508),(287,3357577669831192469526),(288,117578587760863920896786449),(289,1917121),(290,4464580488581832212536),(291,14020966716625669070901),(295,9335174030106943537182),(296,129207314342035),(297,9335174015815440072885),(298,76171514195253017416630387),(299,2535548817784198423395765091368994),(310,26296534919090934823247901),(311,1581159),(312,9298240006262598221958),(324,1139534413400612978),(325,123323420671525002857390167),(326,4868318102952823195198354429829142),(328,139104932995265),(333,299615947472003772754952642591),(334,36573216069578322816000014),(336,9335137998014611202205),(337,767549120744280908782603853851),(343,8634062633576149729386),(344,9335174026812032729202),(345,63145470000320874737957369572219166779),(346,129207784546474),(347,3579078226248215027734),(357,1966239),(358,123617277192009961460531234),(359,4464548932045741694998),(362,995348846043414550),(364,1139535512979595432),(367,1139543212646965297),(368,96723400707168341942870071),(369,9335137998011993661554),(377,93695994163116321102151711),(383,37782510941183410327478328),(384,74962256262186360202010711),(388,990912325082046578),(389,1139540463198052466),(390,252553672137058329290067755014),(391,1139539913039601778),(392,8265123232001669980187),(394,134705946779861),(395,390686196393306489824688778582806392684566),(396,34759975017706603835482143),(397,1053942378966736919),(398,9298280541962477576307),(399,2398328957551734112270),(401,1058466323385147527),(402,708177872841491424612241301535),(408,1121531011081502901),(412,1135039063265132763),(413,7084401006901038776476),(414,8892389109851388878962),(415,4612194978517769224241),(416,8154447287109207785622),(418,66499000662538279307149450),(420,7708093146764150929878369727389722),(421,15053047625036465766440),(422,139103993176234),(425,36573585121568230994075670),(429,37783396411919996394364983),(430,37783396461465091665748028),(433,1008923974476546137),(434,1008906378531954727),(435,1058466323384975474),(437,3209985700643714883598),(438,1139547608681250930),(439,950361788171845811),(441,2213875024314985824278),(453,19647110851797799667941390),(455,436897544447148046),(456,8892141388779454971934),(460,1139527816330846322),(463,12470404365078758055954),(464,1139531116610953331),(466,118211795902578),(468,623996738809016463649493213210),(470,76473450479738993033724076),(471,120410953375858),(474,120410684416114),(475,76170591488721169762705458),(477,10505725093935134790259932359499017140886546030602),(478,1585399024457744476),(482,931043344219167655751412285492),(483,28991823964),(484,130579042646879892885217367),(485,176479737225303),(488,1116998272919207993),(489,1966263),(497,129207314751630),(514,16980386013),(517,1032479775902164654429017956383),(520,968391028141899890),(529,1288061931101593614),(531,1288061931101593622),(533,14362820694),(537,309519467786282299260091490318),(545,2398324453952106733582),(546,8855419042361449373723),(561,8043600154838469697559),(577,2398324455051618361358),(578,986407080079573106),(581,1585335794821455960),(588,1917155),(589,1859699),(605,1117025214511046829),(612,131957033337013),(613,2398346971400487780369),(616,37783174906860530037088278),(617,4612122915974117023792),(620,3394610782212584628246),(627,1085496717980688557),(637,76170591763467142023053466),(640,75264524651112766155096154),(648,132506923581645),(651,114859759342610678389678139),(659,1139531664151781490),(661,1966314),(664,1441218405574606903),(665,9150404801458388541468),(667,1139547610090717298),(670,52174349017582079009859655311515041832),(675,13724918087124272185396),(676,5718783429814243287057),(678,139104933027954),(679,136905641074802),(680,9150449851753615007760),(681,139104664330354),(690,131951194357894),(692,1121516168412733555),(697,623979813995205886171513348118),(709,128652659474566),(712,9298167939323516395550),(717,16643981359),(718,1013393482733314071),(720,837768498281513018),(721,14315123789751604543522),(725,15089887040847405711394),(726,3449143),(727,3481903),(729,3547451),(730,37782916774058281973399612),(732,3481873),(738,9335169523759611019379),(739,16644915320),(740,3579082731498116702239),(744,3514655),(747,58034269161203918065491990),(750,3186983),(754,262473513392659557448776220682),(756,5821678020403071053908916688052250),(757,3383599),(758,123709286776896),(759,1139547611030290645),(760,1441187618577784849),(766,3209985700644520189966),(768,3547447),(770,3416379),(774,711649014735487006),(779,3547457),(781,1139547609016713330),(789,309519770017737215012013072406),(790,3187027),(791,11437373169657520209951),(793,16107618358),(799,1302574),(808,118211795427475),(809,1116972981198831736),(812,16107421726),(819,2066283055127776641038),(820,37783211994004011390222378),(823,3383667),(824,3416435),(832,309519770017737200168606097422),(833,5131994359914411246737367526473750),(836,37782510941183410327478320),(839,282280554095039643588122443794),(840,94905288935630121780789279),(841,1139531116543623282),(845,86447494243346119557873678),(846,29319845736440269612998687),(850,3209985700644520189978),(857,9150593986731289845789),(861,2066283055127776673814),(862,9150449851754554531870),(868,1139543212648112304),(876,1008927827197239452),(877,1121530462130839705),(881,16912449583),(883,11806479223652350386231),(886,15704752156),(906,4543735157975533664551676160458777),(912,819735405792378934),(914,837749804301860922),(916,864771402066083904),(920,981864992377716826),(922,1008886590141939808),(928,1585333595798208599),(929,1139547609419292786),(936,4612122917623384465456),(947,12953305118),(948,12214255663),(961,842271545871089778),(972,2398324453952576544793),(974,8043645190834743615543),(985,8043618185727237677083),(996,1364638519540310030),(1004,11584821018158558404634),(1019,7932964726946336424000),(1028,9597673518),(1036,1499200),(1051,1966254),(1052,3383583),(1055,1117015863091576921),(1056,1139547610761887858),(1058,1288079525166702614),(1063,3449209),(1064,1010272715659251607974130942004),(1066,16107962464),(1068,544999333096521784),(1069,10588723865274370351130),(1070,981886980193509403),(1071,2892063),(1073,131951999377438),(1076,3383611),(1078,594245071879327059109264850984),(1079,436897544447148054),(1080,36573585126071831024336951),(1081,129207382008018),(1082,990912328974811250),(1083,74960116241692341310070841),(1086,16644964472),(1087,3547423),(1088,16107913306),(1090,15033172015),(1092,10551947485560669921311),(1093,8855301932278463569979),(1094,16107651130),(1095,16107700288),(1099,986406529988247702),(1100,986399381619105906),(1101,1121515068766748853),(1105,14430052502),(1106,1288059732078305294),(1108,75264524669136513131020501),(1111,4611978784842518511658),(1114,124259378307186),(1115,1139543212648317130),(1116,2398346971950243561486),(1121,3514721),(1124,1139547610090455154),(1125,19261038684),(1127,118211594502279),(1128,3383643),(1129,1139547610761625714),(1131,2580767),(1132,1134987379708313724),(1134,626472622171607639805522198643),(1135,15704965174),(1136,11437373169657520111647),(1137,139104060145757),(1138,3383607),(1141,2398324453952576495638),(1147,3247018808625449877526),(1148,3383639),(1149,2547999),(1152,9150593984536427307062),(1155,3416445),(1156,1121530462063755417),(1157,9150593972441799458873),(1164,3416411),(1165,12765664863547799822362),(1166,138553565610096),(1169,981847947531182163),(1171,837755299443515453),(1173,2398328957551734079502),(1176,12885426223),(1184,1139543212648104124),(1186,138554573168812),(1191,9298212975316300472413),(1193,3579078203706347593745),(1195,9298275992726473170974),(1196,117661301325958),(1197,13651153631026661179442),(1200,10603585566),(1201,981883686357368922),(1204,1072108970797933207916078424086),(1206,129207314727054),(1209,1139543212648317098),(1210,1666466560019808306),(1212,1139544862318485724),(1217,9298275991627162722397),(1219,11585073225236054728730),(1224,129207314825370),(1229,118761685852310),(1244,3579082729848245289008),(1250,1288079523287638030),(1255,37781330205426611837419534),(1257,1121520016703504534),(1262,139103993348301),(1266,2066283061724846440470),(1269,9298140900131283918875),(1280,1288077325875011610),(1281,132506184318992),(1282,129207784661162),(1283,120960977551387),(1290,1058466873409683661),(1296,1121530461929537689),(1298,129204025663563),(1305,1966127),(1306,1085496717980950733),(1310,11437499272096421175334),(1311,436899743470403606),(1320,1139547061341249709),(1322,136901546647641),(1324,4612122917622981582870),(1326,1441220604597854264),(1327,1139539913509036205),(1333,1441220604597854256),(1337,1139539913106628796),(1340,1085496717980590253),(1343,4612208486566060326968),(1347,1139547610761617589),(1348,15704768542),(1356,1499182),(1361,1116991675178483832),(1368,1916975),(1370,11437499272096421175318),(1372,16913350780),(1373,15704997946),(1374,98967590600806),(1376,15705260122),(1378,10551947470166701629457),(1379,16912449649),(1380,1445703312832978970),(1381,1441187618913443865),(1383,2398328957001978265617),(1384,16913399932),(1394,981871590654828571),(1400,15705047104),(1401,132506923409578),(1402,1917111),(1404,12482723887),(1405,2398346975798534291481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xe605480570111 0x1acc46584270846 0x37403940438ff2 0x32e02180658a66) (w 0x464068c55312f1 0x35610986c900e6 0x222206ec2e31546 0x32c359842b1196)) (q (w 0xb0c57d86d30ff2 0x32e3f580fb0f0a 0x10aa04dc30b0135 0x1e1402180cb04da) (w 0x374379809b038e 0x13bc00e82f70976 0x20c443e85c70a1e 0x238c3a040439036))) (q (q (w 0x20e442d864b057a 0x3761c486aa8197 0x10ac07d80cb158a 0x18427787e30fe2) (w 0xbdc00e8ab10a1e 0x123a015c02b07a6 0x115402980618c9a 0x1dd403280cb8586)) (q (w 0x9f448585510f66 0x13341c481e307a2 0xbc00b802b009e 0x23c109896280cb) (w 0x3ec07787b305c6 0x1a7c06586dc81c7 0x4bc01c81308197 0xc0c16f83068073)))) (q (q (q (w 0x38c01c88390c1e 0x5c015804f00ca 0x21da01cca51005e 0x1dd406582e301aa) (w 0x13340f1827d1216 0x20c34f404f8712 0x2dc05d86170e3e 0xe3c32a84a3017a)) (q (w 0xffc033885910de 0x1ddc56482e080cb 0x38c1c4804f00ca 0x294401780170056) (w 0xd4a027c0390856 0x13c0908ac10636 0xac09580390856 0x4ac17e802f002e))) (q (q (w 0xe601780170056 0xe2027c4ef0135 0x141c4934039870a 0xd340fb40659116) (w 0x8740d381670336 0x4c415382a900ae 0x183c054883910d2 0x2142041c303039a)) (q (w 0x1cdc40b82070a32 0x17c4436409b8ffa 0x113c22886af080e 0x141c1de81bd0922) (w 0x183c32583070136 0x9f42e68839109e 0x9c08c8a728137 0x2a402b81670656))))) (q (q (q (q (w 0xe6404d812f0262 0xafc16080650a56 0x3ec2958083057a 0x28a04dc63304fa) (w 0x26c215830102e2 0xbc021812b10aa 0x26e00b80fb0c66 0x19615e828900c9)) (q (w 0x732041c52b0106 0x20c21580bd00ca 0x18cc07d827d0136 0x10c01580391102) (w 0x1aea015c02f002e 0x19e41e284b10192 0x213c30785f10b56 0xe613e85cd1072))) (q (q (w 0x2a40b3841103ed 0x4ac34d812f00ae 0xb0401c406593d6 0x20e43078303057e) (w 0xdec1c486b500ca 0x9f44f5874b1022 0x143c00e82f70f0e 0xe640e85071056)) (q (w 0xea401c80630855 0xbdc3c389eb0ff6 0x10c40e850f003a 0xac40e8507123a) (w 0xd2015c02f002e 0xe5c09c403581d6 0x149c341856d046a 0x113437686870612)))) (q (q (q (w 0xffc14d826d12d2 0x24c13e842b0636 0x12640958af511be 0x18e1c281208073) (w 0x2c52881c10072 0x10c00281c70932 0xe6017802b002e 0x23e402281710095)) (q (w 0x34c42a80670c96 0x20dc295830f0856 0x5c021812b0072 0x45201cc02f0056) (w 0xcf41b38045812e 0x2802025c0050256 0x1e1c13e85310546 0x185c43f860105ee))) (q (q (w 0x1fea032c0670caa 0x12c2158065070a 0x141c287882b003a 0xac01c881d1572) (w 0xae00b802f0086 0xb1401cc40b00c1 0x1fac01780170056 0x12e05e8a3e8087)) (q (w 0x15fc3fc810f0085 0x114c01c40438056 0xb1413e87750073 0x101c0ef848e80c3) (w 0x16c258814b048a 0x239441c813304d2 0x22c30a88c30c1e 0xb1452e8611120e)))))) (q (q (q (q (q (w 0xa44cd802680cb 0x118c04dc4110107 0xe2435380650152 0x1dd439787e306f6) (w 0x18452e86110816 0x2bcc0fb4065858a 0x15c0d3841102ce 0x4c415480a908c6)) (q (w 0x21a42058065039a 0x297430786111072 0x5ca030c2c500c2 0x8c57d80a9015a) (w 0x1f7418887771216 0xb1402182f700c2 0x5c01581bf003a 0x1842030c02f0256))) (q (q (w 0x237c032c6e70816 0x171c560812115ea 0xac162802f00c2 0xd7c0e84061802e) (w 0x114c344835d0d3a 0x9f414287750e3e 0x28e1ff82c5050e 0x28c17f835b0ee9)) (q (w 0x242c04e40a387fe 0xbdc05187dd0eee 0x6fc00e84cd0086 0x144c09580170056) (w 0x237a021c0610856 0x4842298af510e2 0x10ac02185c71582 0x5c01582c500c2)))) (q (q (q (w 0x1943194043870a 0x74162885505ee 0x4ac00b802b037e 0xbc021887d1102) (w 0x2f40ce842a80c3 0x18cc13e80230152 0x220443e806105ee 0x4ac0df801d0086)) (q (w 0x10e0158017005e 0x89c1da80710ca5 0x112030c0051322 0x116002812b067a) (w 0x7142c485ab0515 0x192c2728a6b09d6 0x9dc0d389070c1e 0xdcc2e5883904f2))) (q (q (w 0x10ac05e8a01039a 0x3ac17b8785008a 0x143c1a8801d00c2 0x1d1c40d85c70ff2) (w 0x732022c2c5101a 0x15c1134035806a 0x9f4226808c80c3 0xc8c035887502be)) (q (w 0x1961a8800506ce 0x1ae09780eb0185 0x71400180f70551 0x2ec114868f0bea) (w 0x29ac29e806b016e 0x195430b887f0b66 0x1de438f890100ce 0xa1c13e82851216))))) (q (q (q (q (w 0xe1a884cd058a 0x82c038c0eb00c1 0x230c03387771402 0x297430786151072) (w 0xbdc032842b0006 0x10c02282c503c6 0xe01780170056 0xe043558549026d)) (q (w 0x7428783510712 0xac02182c50006 0xc6c01a4003802e 0x1b9c13e842b07fe) (w 0x48457a88df0126 0x4ac02280030932 0x10c00b802b058a 0x9c2001c385005e))) (q (q (w 0x10ac1b38323012e 0x1b9c30a88c300ce 0x5c42a82f70c66 0x20dc017802b0afe) (w 0xc002887d0a56 0x3ac06040358086 0x1c4500404586ce 0x20e4022842b053a)) (q (w 0x18cc373860f0c22 0x14ac43e803505ee 0xb140218003106e 0xe01780170056) (w 0x2a43fb82cf0d81 0x4f40cc80690112 0x143c00e84ef0f6a 0x5e001802f0f5a)))) (q (q (q (w 0x10ac1ff80bd056d 0x7417b876f002e 0x1eb43da87890a1e 0x5e00187b70f4a) (w 0x1edc00b804f0f4d 0x1b0200bc003005e 0x296405480af015a 0xac111842a8057)) (q (w 0x143c00e82f70ede 0x1e943d6878908a6 0xc3da80170076 0x2bc4001888f005e) (w 0x62439440178006 0x14118831512b2 0xae037822706a2 0x20641cb814d0edd))) (q (q (w 0x56443a88730856 0xc9c0158073037a 0xd44113896d01d6 0xc017806f0256) (w 0xac2f64035802e 0xc017812b006a 0xe0018af1002e 0x5e21c8a250b11)) (q (w 0xae11580d70199 0x3fa017c31d004d 0x68c4b983ad03aa 0xee20c831c806b) (w 0xc32021c53f1211 0x3cc135818f02a6 0x1212027c225156a 0x217c0354069883a))))))) (q (q (q (q (q (q (w 0x1be2a78a2080d7 0xd4403383ff00d5 0x1c61c4869e80d7 0x252046c1ed0555) (w 0x2340964093888a 0x17fc2fd85d10c0a 0x14a41e0839e811b 0x11b400a40958a5a)) (q (w 0x10ac0ed8323128a 0x17440988a0100ae 0x13a40d382ab0c12 0xd4424d822509be) (w 0x27601f8872812f 0x25b40138231065d 0x8bc42e40a387c6 0x2b624d801d0a1e))) (q (q (w 0x143c365813f076d 0xd405782250256 0xbb4121801d0936 0x18143ec403580fe) (w 0x4bc04685cb04d6 0x90c11280ad006a 0x5aa01ac2ed003a 0x2bc215837b0136)) (q (w 0x2172046c0a9017a 0x2b6075850f06ce 0x15c224844d020d 0x217405bc22706a2) (w 0x3ac056842b0a1e 0x90c1768035003a 0x2761d7809c815b 0x1f8a05dc15100e5)))) (q (q (q (w 0x2b4287809d14b2 0xd4176801d011a 0xfd204ec07f0486 0x342044c08906ea) (w 0x2240088073007e 0x143c04e881d01b2 0xbb400e80ad06f6 0x27601a807f0486)) (q (w 0x2b603582171035 0x3061488a590dc5 0x114c37582a11039 0x206c111844d08aa) (w 0x10ac05687e30182 0xd4046850f013a 0xbb400e824300fe 0xbac176801d0ed2))) (q (q (w 0xd413787f0806b 0xd41378796806b 0xa40eb8082806b 0x1fa014c0270656) (w 0x11a01ac035070a 0x14da023c59d017a 0x1d9a03fc8c906de 0x15aa01ac2ef006a)) (q (w 0x8942a08a3d014a 0xd4400283448107 0x2760d9801c811b 0x72052c1f50039) (w 0x29e400e40ad8722 0x30e0f188dc8183 0x72065c1e3045d 0x78c10d40d192d2))))) (q (q (q (q (w 0x38e52f801c81ab 0x72072c1bb0039 0x78c00540ed8646 0x3be0ab801c8017) (w 0x7204bc0970039 0x19400e405180a2 0x1962628026803b 0x1962079c50f0c7d)) (q (w 0x592080c0350006 0x60c0be82c101fa 0x28f415282ab047a 0x23c4728869015a) (w 0x3c417086d70c1e 0x1c2c37b81c70e0e 0x69c11287010e12 0x30c45b84e10686))) (q (q (w 0x1c3c38b86ff0936 0x96c01a80030d7a 0x23a078c10109de 0x14a047c2e3015a) (w 0x1b5c57284550586 0x143c1c48699011e 0x71c38382e10c22 0x1c0438486ff099a)) (q (w 0x1c5c08080f1006a 0x14e01a80030e1e 0x137c0d384eb0cd1 0x29fa047c35109d2) (w 0x23c38c82c50b22 0xb14112849b12ae 0x14c38086ff0e32 0xd4001825b0d7a)))) (q (q (q (w 0x740338032815b 0x297430a850f1186 0x1bfc16286bd0e2e 0x1c2401a80030e02) (w 0x7601a80030e1e 0x1c2438386bd0221 0x1bfc38c801d0e02 0x2b401a80030e26)) (q (w 0x96c38780530a0e 0x223a00ec0350006 0xb2c00e4053806a 0x126c061863e815b) (w 0x72061c01d015a 0xd449840f18c7e 0x66c03940fd81e2 0x2240548267043a))) (q (q (w 0x2212044c37b01b2 0x96c044803300ce 0x239413e80f10186 0xb8430a88c30c1e) (w 0x3c42cd80ad01fa 0x30e079801c8113 0x20c047823b0fc5 0x20e24d82250a82)) (q (w 0x1bac075844d0691 0xd4419e836710ea 0x20fc062809a811f 0xdec04787e30916) (w 0x143c04180670066 0x19bc483884f1186 0x184c30a88e510d2 0x1b9c162860f0c22)))))) (q (q (q (q (q (w 0x96c07886e315f2 0x9f40568089003a 0x7600e801f01fa 0x7600e80c31035) (w 0x1c3c00e838510c5 0x7e31f80350006 0x7400f83851465 0xf8c05284e8803b)) (q (w 0x17bc013856906a2 0x7e24d89dd01ae 0x17f4075806110b9 0x11d450340618d4a) (w 0x126c0718351012e 0x248c18b812e8107 0x1bac041885d0fc6 0x7400f8033017a))) (q (q (w 0xc4146408984b6 0x22428386ef0106 0x223411280bd0156 0x96c00e801f0066) (w 0xe5400888a28107 0x3ec01f8369037a 0xc3c01581511102 0x7442a8083111a)) (q (w 0x210440481da8023 0xd4423a8693002a 0x113415e80e0802b 0x220442e84d9039a) (w 0x87430d8397002a 0x7413680610dd6 0x8aa00ac0bd111a 0x6ac365402b86d2)))) (q (q (q (w 0x7400a827504f6 0x8cc22281cc802b 0xfe07080cd057a 0x1bbc01f84750125) (w 0xcc05e888d04da 0xfe00e802b04b6 0x9d413d81ab0d9d 0xac00a8507007e)) (q (w 0x196404180110066 0x18fc029801d04b6 0x3ec2f440119466 0x34c32c88811112) (w 0xcc4468011080a 0x13242be401584b6 0x5409d833b05ce 0x6e40ba837f0aae))) (q (q (w 0x101400f89dd018e 0x38c008801d006a 0x101406640158936 0x542a68187018e) (w 0x465198011003a 0x22040758351032d 0xfd434889870656 0x183c054841d10d2)) (q (w 0x297426880330d96 0x207403082c50132 0x4400e825b076e 0x196401a888f044a) (w 0x640d38a04802b 0x141c41582c5115e 0x89424d8011002a 0x196401a888f111a))))) (q (q (q (q (w 0x114c19f8112802b 0xb14283888110ba 0xc45638035111e 0x223c32c80150672) (w 0x126c008803510aa 0x56519863f111a 0x181428386911039 0x4bc4f285cb0062)) (q (w 0x220407d82250022 0x2cc1e682548033 0x11c019856913a6 0x196400c80a9017a) (w 0x126c008825b0672 0x2234029801d002a 0x1b2a00aca330c7e 0x2f4057803300d2))) (q (q (w 0xb5200cc25b0152 0xd441b3887501d6 0xcfc103828a803f 0x183c325827714d6) (w 0x3ac0978839039a 0x6400f8033016e 0x96c28387370ffa 0xe5c0a64019858a)) (q (w 0x4540738327142a 0x25b4051803301d6 0x3bc076822707c6 0x1400c80750aca) (w 0x5432c825b003a 0x220200cc01115a2 0x2b4416280190072 0x223402988550cb2)))) (q (q (q (w 0x6651980150022 0x2f402384850065 0x28a00fc25b0152 0x184402b804506f2) (w 0xae16283051172 0x3bc0b0823102e9 0x7c015820d000e 0x641c380050672)) (q (w 0x196401a888f111a 0x1e0088ad1002a 0x2a405e819d0065 0x12200fc01504b6) (w 0x19e42a385850a2e 0x116422b81c50b56 0x183c00b808b14d6 0x5540d38919120e))) (q (q (w 0x172c41c827904ee 0x7c4228023047e 0xb14003888101f6 0x2234447865915a2) (w 0x742b384cd006a 0x28cc00c80150022 0x4613d82fe800f 0x1e519863f000d)) (q (w 0x5650080eb016d 0xd0200bc9dd03b1 0x23427d87250122 0x141a8805101da) (w 0xcb402a4019946a 0xae3288725003f 0x91c168805b0109 0x241c56585f1114a)))))))) (q (q (q (q (q (q (q (w 0x3e407a861710fe 0x123c51f86550c9a 0xc635f80af08a6 0x9c1c486a10056) (w 0x1e4c391851101ca 0x1e8401a87890f22 0x143c00c878f0dfe 0x1c00e80170f2e)) (q (w 0x1c24d80170076 0xd0c1bb4019803a 0xf9421a8057064e 0x21fc47c88d10266) (w 0x9a015c6550c96 0x8cc26f831d1152 0xe624d801706a2 0x114c1cd802b091d))) (q (q (w 0xcc05e80390f1e 0x1e8437f837b0032 0x126c00b825b0f22 0xfc200cc01d000e) (w 0xe8c274815d04a2 0xae002835101da 0xfe328801f11b1 0x27ac36a827b019d)) (q (w 0xd43db8719007e 0x183422985c8807f 0x1cc439a84e90686 0x116328801f02ba) (w 0x1e9436080af14b1 0x183c0e540478f4e 0x134362886908a6 0x89402380990d8e)))) (q (q (q (w 0x1adc13d8110808f 0x11c38087090e0e 0xec013802b008a 0xac01f80d7002e) (w 0xd401d80d7004e 0xdec00c8225002e 0x126c072801d000e 0x27ac1cd8104807f)) (q (w 0x89438c881d0fda 0x1e9c31587a4808b 0x222446b8690808f 0xd0c27585b48093) (w 0x11a026c4e909c2 0x1402023c701017a 0x3a42bc857b0ab6 0x1b14074802f0d8a))) (q (q (w 0x26426882750092 0xaca017c225017a 0x21a4461860f0d1a 0x69c02640498c12) (w 0xe6c02482a5009b 0xbc38485910e0e 0x11402382c50182 0xdec01f80330072)) (q (w 0x5c266825b006a 0x89400e80070936 0x5b43d6402f8032 0x64017850f0016) (w 0x1c24d8017006a 0x1d4200cc63f003a 0x114c02482a503ca 0x20743f18225058a))))) (q (q (q (q (w 0x2c3cb87ad0fe2 0x126c00b80190a1e 0x2e00e8007006a 0x3a403780650af5) (w 0x16ac11b88f68033 0x1aec10f82c1096e 0xbe05e86a5039a 0x9d413d80190da9)) (q (w 0x17c451f8451005e 0x27ac05e88390c1e 0x20743f683250d6a 0x204438c874b0ff6) (w 0x1c01a87a10f6e 0xbe12d8033003a 0x168404e80d1078d 0x21c00c82750532))) (q (q (w 0x1e2400e800701d2 0x114c05e8031006a 0x1e2437f878f0d42 0xd439187930f22) (w 0x2382018c25b0066 0x70c472862f017e 0x7344b1860f01ee 0x6413a829914ba)) (q (w 0xb143ef80e9010e 0x1004009403f817a 0x2f401f86c50f3a 0x1cbc3ef87dd0fc6) (w 0x12a009c7a50e0e 0xcc01a8701027a 0x96c00e80070176 0x9d4088403f88a6)))) (q (q (q (w 0x100417f40458032 0x77452c86b704f6 0x18fc019803f008a 0x96c1bd80bb042e) (w 0x1b1a01fc01d000e 0x8c38a82750032 0x1e9c3848311017a 0xbc0188013007e)) (q (w 0xd431f8389042e 0xdec05d803303b2 0x96c00e80070016 0x1b2c1b180108027) (w 0x1fc410b87e3008a 0x1b8c28787970f5a 0xdec05d81d90026 0x7400380350016))) (q (q (w 0x143c0df87ac8017 0x4e57c86e30023 0x1e00383850015 0x1b6a005c3cb05c1) (w 0xec42c5401d81d2 0x1c2954023800e 0x3dc00d804e805f 0xbcc05e820b1402)) (q (w 0xfe1c2802e8063 0xd400180071511 0x1c55840478c7e 0x94c1164047808e) (w 0x92c12681a106da 0x1b32025c8c900fe 0x18bc0578033083a 0x1e4112825b156a)))))) (q (q (q (q (q (w 0x12c00483f91576 0x1c24c800f0a16 0x13e12d802f008e 0x13c028c63f049d) (w 0x11c0038ab10246 0xc64028404f805e 0x3a401983a10fca 0x13c13d86cd083a)) (q (w 0x142c00483f90096 0x2ac400781211576 0x96c01a849915e2 0x11c0178123000e) (w 0x18fc5444009807e 0x140118896801f 0x261c560809f01d6 0xc6c43486910066))) (q (q (w 0x18fc30780a91512 0x2ac412d8a5d09a2 0x2bc40048ab9058a 0x1c55d8225006a) (w 0x2a41fc82ae8047 0xbcc13584d30066 0x183c07d88e51582 0xb1412d8a6b0226)) (q (w 0x164053403f844a 0x6441dd860901ee 0x14a452a84d28097 0xfc30784b50cde) (w 0x2054356804b14d6 0x89455888010e76 0x10c019403f84ea 0x16b434680310b0a)))) (q (q (q (w 0x182430388690ba2 0x96c26784d5054a 0x252018c50b044a 0x19c432586810792) (w 0x20e443f80010036 0x18b412081850b96 0x62d185ab0bba 0xb140d4820500d9)) (q (w 0x89413080008037 0x78402c89ce8003 0x902021c0b9041e 0x4021826b11f6) (w 0x1aac018801b0b46 0x142c39b87fd0d96 0x8941628ab1007e 0x9e413d827704ea))) (q (q (w 0xbc1c48023001e 0xd45788abb008e 0x1c55880091572 0xbc1c280070242) (w 0xbc0a480728003 0x11c00380010932 0x179402c8432801f 0xaa40d781c50412)) (q (w 0x12434880fb043e 0x1ab40078ac1129e 0x2ae416285131002 0xd45788abb0012) (w 0x2ac402383890002 0x2112000c02f000e 0x172c3488a5d04be 0x114c0e780490c22))))) (q (q (q (q (w 0x142c0078ac110ba 0x2455c82c50002 0xd40038af11576 0xbc0038063008e) (w 0x2a24003800c8003 0xd2a000c0070002 0x43194007859a 0xdec01c40099532)) (q (w 0xfc41d38720801b 0x1dd452c80a9024a 0x282007c07d0056 0x1ecc1cd8453009a) (w 0x3c215800d0eea 0x1dbc3b68787058a 0xc74013849b01ca 0xdec00081d900fa))) (q (q (w 0x1bf400480350006 0x2962006c0010eee 0x85c3ba804503ba 0x1dbc3bb800d0176) (w 0xdec0ec87870eda 0x2401a86fd0006 0x18fc00483850002 0x2400088de8013)) (q (w 0x35c44d80268013 0x2a64004400d8076 0x22007ca330013 0xe01a800312c2) (w 0x43be850f0011 0xe00182f90003 0x2200dcaf90011 0x126c00780170dc6)))) (q (q (q (w 0x32c00d80110006 0x2ac424d8009006a 0x8540ec40118012 0x1ca00dc003001e) (w 0x20400d8499116a 0x6e0078003006a 0x4c00782170005 0x4400d8009006a)) (q (w 0xc55880088007 0xa7c000c00105f2 0x2616b80008007 0x2007c1b50001) (w 0x42400040118f06 0x6e15d80008027 0x6c2011c2db0001 0xbc400040278006))) (q (q (w 0xbe0a780008057 0x2018c2f50001 0xba400040358572 0xee15680008073) (w 0x201fc8990001 0xb640004043950e 0x62738000808b 0xdaa001c003006d)) (q (w 0x28cc017403784fa 0x126498802e808f 0x12e110827704c9 0x1f8c3f889530d55) (w 0xe141c4870f0dd6 0x1714011850f038e 0x2ac4017804709de 0xa64010404d805e))))))) (q (q (q (q (q (q (w 0x1b2c027c0330043 0x5c5584051817a 0x11c24d802f009a 0x1360578666802f) (w 0x1f8a003c333000d 0x5e44c8865b028e 0x19bc4ad8529072e 0x24ac18f860f04c6)) (q (w 0x13340bf81e7060e 0x9f42a0850f0e6e 0xec4012815c80a7 0x281411380050466) (w 0x1c2b640259322 0x183c33e85310ad6 0xb4453f400784fa 0x10410784530b46))) (q (q (w 0x271402580f9015e 0x943f181310266 0x144402980370066 0x239441c827d0936) (w 0x1ff440e8541000e 0x144c017850f0e6e 0xde02e80dc804b 0x1eb455e818b004a)) (q (w 0x5c017850f1036 0xe4023849b0002 0xbc3b4802f12c2 0xba025c02f1562) (w 0xe2406d40558a1e 0x13c0c04059870a 0xb403d404f817a 0x15f2016c219034a)))) (q (q (q (w 0x1974074817912ea 0x175c24182cd0d96 0x99c13a802d0f5a 0x131c0c587fd0e6e) (w 0x16b42e586710d56 0x4cc2e785b90b9a 0xb202dc02f006e 0x97449587ad052a)) (q (w 0x4cc2e785b900b6 0x131c0bd81e7009e 0xbc01b83890d56 0x13e0578050805b) (w 0xaf40f881a70035 0xe43d685d703fe 0x16b42d7826b043a 0x13c09985cd0b9e))) (q (q (w 0xdc1c486ab005a 0xbc02a881d157a 0x144400084cd002e 0x258424d80470096) (w 0x1da40178ab1005e 0xc741984017805e 0x6e14980e90af2 0x1c3c0f784430d96)) (q (w 0x126c01785110f5a 0x360068032805b 0x3401b87c903e1 0xbc3cc86cb0526) (w 0x5c016849b0a22 0xe402387ad0e1e 0x1b2c13d804c801b 0x1444039855b003a))))) (q (q (q (q (w 0xbc24d81e703d2 0x1c3c0238017001a 0x1e62006c0390f5a 0x6c36581e503d6) (w 0xbc00681a7056a 0x1c3c02380170936 0x10a006c0390f5a 0x11c00b800d09de)) (q (w 0x17ac02981f0801b 0x7613e83070c1e 0x15c02e822700b1 0x1854461802f0e1e) (w 0x9a016c27d060e 0x2d405c803d0162 0x4cc18f801d02c6 0x183c41c802d004a))) (q (q (w 0x1334023802f060e 0x206c13e870f0e6e 0x207401c87ad001a 0x7f40f48024803b) (w 0x1c3c023802f003a 0x3440d80390f5a 0x25041c980d4801b 0x34004897301fe)) (q (w 0x5c0b7849b005e 0xbc2878039008e 0xbc558802f0ed2 0xff412b891a8013) (w 0x4c02087e30916 0x17c4265857305a6 0x3ac01780770216 0x1eb440e87fd0e6e)))) (q (q (q (w 0x192c30785cb1232 0x79c134400d9072 0x5e057827b0886 0x15ac0038195060d) (w 0x6c40d854104fa 0x16b430780170d96 0x4c42e68839109e 0x20743fe87370a26)) (q (w 0xbc28880390f5a 0xdc24d800901d6 0x1504003401b805e 0xcc00686aa800f) (w 0x206c02780210712 0x16b400b86cb000e 0x144c09885cd1072 0x1eb440e87fd0e6e))) (q (q (w 0xdc0c580eb005e 0x401c801b157a 0x143c004802f0936 0x1da40178961005e) (w 0x60178a33005e 0x28cc24d803512e5 0x2ac40008009005e 0x260c2474001805e)) (q (w 0xac000400780d6 0xec0cd40018062 0x41c080731282 0x1c2400587168013) (w 0xe2411c400b8dfa 0xebc467400d959e 0x6e0008216802f 0xe940cf840f0405)))))) (q (q (q (q (w 0x11c000802b00e6 0x7a40f788ea803b 0x1b2c13d80258716 0xbc4b0802f0a1e) (w 0x743b4802b03ba 0x76015802f0092 0x9200bc01702bd 0x143c3be86cb015e)) (q (w 0x7402483d1005e 0x2584017401d8056 0xe4018801d004b 0x20e43258006803b) (w 0x13dc46940078026 0x21c3a18201008a 0x11a009c01d0002 0x1400b401b8036))) (q (q (w 0x160008351007e 0x2f405b80070029 0x242c5678a02800f 0xbc05e80070f4e) (w 0x940028033038e 0xbc3b4801b008e 0x37c00940058056 0x13bc00082b11082)) (q (w 0x23840338364800f 0x183c30a88e51186 0x1ca009c27d05c2 0x436e80230732) (w 0x250436c8598802b 0x47422a89b9057a 0x1dd43bb84ef002a 0x5600380091202)))) (q (q (q (w 0x4c00a81ff00e1 0x12400480330b36 0x11c0038005005e 0x2c00480328027) (w 0x11c00380130e02 0xd54008819e800f 0x2bcc272801f0052 0x143c55e800f09e6)) (q (w 0xbc20e8021010e 0x260238001003a 0x2f400c82750019 0xbc0048033042a) (w 0x40238049003a 0xbc4b0802f0ed2 0x9f456780dc8013 0x324017850f1036))) (q (q (w 0x1243b48001003a 0x2e0048047005e 0x195402f81ef0005 0x9f41ff848b0716) (w 0x206c3f887e3103a 0x401780bd00aa 0x2c01980490ed2 0x240038005005e)) (q (w 0x11a000c02b004a 0xba000c001070a 0xe401880011562 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h55 h59 h80 h95 h97 h103 h104 h115 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568861 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4143,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1191,Z2230,Z3579⟩,⟨(R u1 Z408 1),Z1404,Z2377,Z3860⟩,⟨Z650,Z1617,Z2804,Z3966⟩,⟨Z935,(R u104 (R u103 Z2043 103) 104),Z3196,Z4046⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4159,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1239,Z2262,Z3639⟩,⟨(R Z484 u2 2),Z1452,(R u34 (R u18 Z2560 18) 34),Z3902⟩,⟨(R Z694 u16 16),(R u98 Z1740 98),(R (R Z2907 u119 119) u128 128),Z3984⟩,⟨(R u82 Z1009 82),Z2088,Z3321,Z4064⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1293 18),Z2311,Z3737⟩,⟨Z542,Z1502,Z2667,Z3925⟩,⟨(R u80 Z816 80),(R u98 Z1839 98),Z2966,Z4010⟩,⟨Z1074,(R u34 Z2125 34),Z3434,Z4093⟩⟩,⟨⟨(R Z323 u39 39),Z1349,Z2344,Z3800⟩,⟨Z565,Z1542,(R (R Z2748 u119 119) u125 125),Z3946⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),Z3015,(R Z4028 u115 115)⟩,⟨(R u82 Z1121 82),(R (R Z2193 u47 47) u59 59),Z3498,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1199,Z2242,Z3595⟩,⟨(R u1 Z421 1),Z1413,Z2435,Z3866⟩,⟨Z654,(R u95 Z1633 95),(R u63 (R u55 Z2815 55) 63),Z3972⟩,⟨(R Z967 u115 115),(R u104 (R u103 Z2047 103) 104),(R (R Z3201 u61 61) u64 64),Z4050⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1259,Z2268,Z3661⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3909⟩,⟨Z722,(R Z1769 u39 39),(R (R Z2934 u59 59) u61 61),Z3988⟩,⟨Z1032,Z2096,Z3327,Z4071⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1305 18),(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨Z547,Z1509,(R Z2696 u115 115),Z3933⟩,⟨(R u80 Z822 80),(R Z1875 u39 39),Z2990,Z4014⟩,⟨(R u18 Z1082 18),(R u98 Z2145 98),Z3460,Z4114⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z1366 u31 31) u59 59),Z2357,Z3820⟩,⟨Z615,(R u127 (R u95 Z1583 95) 127),(R (R Z2752 u119 119) u125 125),Z3954⟩,⟨(R u82 Z902 82),(R u104 (R u98 Z1942 98) 104),(R (R Z3092 u59 59) u64 64),Z4032⟩,⟨(R u55 Z1139 55),Z2200,Z3525,Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4151,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1212,Z2253,Z3615⟩,⟨(R u65 Z443 65),Z1433,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z3875⟩,⟨Z663,(R u34 (R u1 Z1668 1) 34),(R u55 (R Z2829 u39 39) 55),Z3976⟩,⟨(R u18 Z981 18),(R u104 Z2055 104),Z3223,Z4056⟩⟩,⟨⟨⟨Z194,Z4167,Z194,Z194⟩,Z1277,Z2275,Z3716⟩,⟨Z519,Z1478,(R u55 Z2601 55),Z3915⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1799,Z2947,Z3998⟩,⟨Z1048,Z2103,Z3337,Z4075⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1323 82),Z2331,Z3762⟩,⟨Z556,Z1515,(R u55 Z2703 55),Z3937⟩,⟨(R u80 Z828 80),(R u103 Z1892 103),Z2995,Z4018⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z3465,(R Z4118 u115 115)⟩⟩,⟨⟨(R u103 Z345 103),(R u95 Z1379 95),Z2363,Z3835⟩,⟨Z628,(R u127 (R u95 Z1592 95) 127),Z2782,Z3958⟩,⟨(R u82 Z909 82),(R u104 (R u103 Z1985 103) 104),Z3111,Z4036⟩,⟨(R Z1150 u31 31),(R (R Z2219 u111 111) u123 123),Z3547,(R Z4135 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4155 u115 115),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1226,Z2257,Z3620⟩,⟨(R u65 Z450 65),Z1440,(R (R Z2537 u97 97) u115 115),Z3897⟩,⟨Z668,(R u98 Z1735 98),(R u55 Z2866 55),Z3980⟩,⟨(R u18 Z985 18),Z2070,(R (R Z3227 u125 125) u128 128),Z4060⟩⟩,⟨⟨(R u1 Z206 1),Z1286,(R (R Z2300 u47 47) u61 61),Z3724⟩,⟨Z529,(R u95 Z1487 95),Z2647,Z3921⟩,⟨(R u80 Z804 80),(R u104 (R u98 Z1826 98) 104),(R (R Z2960 u123 123) u125 125),(R Z4006 u115 115)⟩,⟨Z1064,(R Z2114 u97 97),Z3395,Z4081⟩⟩,⟨⟨Z302,Z1337,Z2337,Z3767⟩,⟨Z560,Z1535,Z2732,Z3942⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1903 u97 97),Z3004,Z4024⟩,⟨(R u82 Z1109 82),Z2166,Z3491,Z4122⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z1399,Z2369,Z3849⟩,⟨Z633,(R u127 (R u95 Z1598 95) 127),Z2789,Z3962⟩,⟨(R u82 (R Z916 u66 66) 82),(R u104 (R u103 Z2039 103) 104),(R (R Z3120 u123 123) u128 128),Z4042⟩,⟨Z1182,Z2223,Z3572,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4144,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1192,Z2233,Z3589⟩,⟨(R u1 Z411 1),Z1406,Z2378,Z3861⟩,⟨Z651,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2805,Z3967⟩,⟨Z937,(R u104 (R u103 Z2044 103) 104),(R (R Z3198 u61 61) u64 64),Z4047⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1247,Z2265,Z3641⟩,⟨Z489,Z1453,(R u34 (R u18 Z2561 18) 34),Z3903⟩,⟨(R Z695 u16 16),(R u98 Z1742 98),Z2912,Z3985⟩,⟨(R u82 Z1011 82),Z2091,Z3323,Z4068⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1297 18),Z2320,Z3739⟩,⟨Z544,Z1503,Z2670,Z3929⟩,⟨(R u80 Z818 80),Z1852,Z2972,Z4011⟩,⟨Z1076,(R u34 Z2128 34),Z3439,Z4095⟩⟩,⟨⟨(R u103 Z330 103),Z1355,Z2345,Z3813⟩,⟨(R Z588 u16 16),Z1545,(R Z2749 u119 119),Z3950⟩,⟨(R u18 Z890 18),(R u104 (R u98 Z1932 98) 104),Z3016,Z4029⟩,⟨Z1129,(R (R Z2195 u47 47) u59 59),Z3505,(R Z4127 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4148,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1200,Z2247,Z3596⟩,⟨(R u1 Z423 1),Z1424,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3868⟩,⟨Z657,(R u95 (R u80 Z1640 80) 95),(R u63 (R u55 Z2817 55) 63),Z3973⟩,⟨Z970,(R u104 Z2051 104),Z3220,Z4051⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1260,Z2269,Z3670⟩,⟨Z513,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),(R Z3912 u115 115)⟩,⟨Z724,(R u103 Z1777 103),(R (R Z2935 u59 59) u61 61),Z3995⟩,⟨Z1038,Z2097,Z3328,Z4072⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨Z548,Z1510,(R Z2697 u115 115),(R Z3934 u115 115)⟩,⟨(R u80 Z824 80),(R u103 Z1880 103),Z2991,Z4015⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),Z3462,Z4115⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z1367 u31 31) u59 59),Z2358,Z3823⟩,⟨Z618,(R u127 (R u95 Z1586 95) 127),Z2753,(R Z3955 u115 115)⟩,⟨(R u82 Z903 82),(R u104 (R u98 Z1943 98) 104),(R (R Z3093 u59 59) u64 64),Z4033⟩,⟨(R u55 Z1142 55),Z2211,Z3536,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4152,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1215,Z2254,Z3616⟩,⟨(R u65 Z446 65),Z1436,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3878⟩,⟨Z664,(R u34 (R u1 Z1669 1) 34),Z2859,Z3977⟩,⟨(R u18 Z982 18),(R u104 Z2056 104),(R (R Z3224 u125 125) u128 128),Z4057⟩⟩,⟨⟨(R u1 Z195 1),Z1280,Z2276,Z3718⟩,⟨Z522,Z1479,(R u55 Z2606 55),Z3916⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1813 34),Z2948,Z3999⟩,⟨Z1053,Z2106,Z3339,Z4076⟩⟩,⟨⟨Z262,(R u82 Z1325 82),Z2332,Z3763⟩,⟨Z557,Z1516,(R u55 Z2704 55),Z3938⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1893 103),Z2997,Z4019⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),Z3467,Z4119⟩⟩,⟨⟨(R u103 Z346 103),(R Z1391 u123 123),Z2364,Z3837⟩,⟨Z630,(R u127 (R u95 Z1594 95) 127),Z2783,Z3959⟩,⟨(R u82 Z910 82),(R u104 (R u103 Z1988 103) 104),Z3112,Z4039⟩,⟨(R u95 Z1157 95),(R Z2220 u123 123),Z3553,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4156 u115 115),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1229,Z2258,Z3632⟩,⟨(R u65 Z452 65),Z1443,(R (R Z2538 u97 97) u115 115),Z3899⟩,⟨Z670,(R u98 Z1736 98),(R u104 Z2897 104),Z3981⟩,⟨(R u82 Z997 82),Z2076,(R Z3229 u128 128),Z4061⟩⟩,⟨⟨(R u1 Z207 1),Z1287,(R (R Z2302 u47 47) u61 61),Z3730⟩,⟨Z530,(R Z1498 u125 125),Z2652,Z3922⟩,⟨(R u80 Z807 80),(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125),Z4007⟩,⟨Z1065,(R Z2115 u97 97),Z3399,Z4083⟩⟩,⟨⟨Z305,Z1341,Z2339,Z3773⟩,⟨Z561,Z1536,Z2733,Z3943⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,Z3007,Z4025⟩,⟨(R u82 Z1113 82),Z2170,Z3493,Z4123⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z1400,Z2371,Z3854⟩,⟨Z634,(R u127 (R u95 Z1599 95) 127),Z2793,Z3963⟩,⟨Z917,(R u104 (R u103 Z2040 103) 104),(R (R Z3122 u123 123) u128 128),Z4043⟩,⟨Z1184,Z2224,Z3574,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4145,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1196,Z2235,Z3591⟩,⟨(R u1 Z414 1),Z1407,Z2379,Z3863⟩,⟨Z652,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u63 (R u55 Z2808 55) 63),Z3970⟩,⟨Z940,(R u104 (R u103 Z2045 103) 104),(R (R Z3199 u61 61) u64 64),Z4048⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4161,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1248,Z2266,Z3651⟩,⟨Z497,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨(R u80 Z700 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2922,Z3986⟩,⟨Z1021,Z2093,Z3324,Z4069⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3741⟩,⟨Z545,Z1504,Z2690,Z3930⟩,⟨(R u80 Z819 80),Z1861,Z2978,Z4012⟩,⟨(R u18 Z1077 18),(R u34 Z2131 34),Z3452,Z4097⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z1363 u31 31) u59 59),Z2351,Z3816⟩,⟨(R Z590 u16 16),Z1546,(R (R Z2750 u119 119) u125 125),Z3951⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),Z3017,Z4030⟩,⟨(R u55 Z1133 55),(R (R Z2196 u47 47) u59 59),Z3521,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4149,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1202,Z2250,Z3613⟩,⟨(R u1 Z426 1),Z1429,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3873⟩,⟨Z659,(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2821 55) 63),Z3974⟩,⟨(R u18 Z971 18),(R u104 Z2052 104),Z3221,Z4054⟩⟩,⟨⟨⟨Z141,Z4165,Z141,Z141⟩,Z1268,Z2270,Z3697⟩,⟨Z517,(R u95 Z1474 95),Z2598,Z3913⟩,⟨(R (R Z746 u16 16) u47 47),(R u103 Z1790 103),(R (R Z2938 u59 59) u61 61),Z3996⟩,⟨Z1043,Z2100,Z3333,(R Z4073 u115 115)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1319 82),Z2329,Z3759⟩,⟨Z551,Z1513,Z2700,Z3935⟩,⟨(R u80 Z826 80),(R u103 Z1881 103),Z2992,Z4016⟩,⟨(R u18 Z1087 18),(R u98 Z2151 98),Z3463,Z4116⟩⟩,⟨⟨(R u103 Z342 103),(R u95 Z1368 95),Z2361,Z3830⟩,⟨Z621,(R u127 (R u95 Z1588 95) 127),Z2776,Z3956⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),(R (R Z3094 u59 59) u64 64),Z4034⟩,⟨(R u55 Z1145 55),(R (R Z2217 u111 111) u123 123),Z3540,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4153 u115 115),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1217,Z2255,Z3618⟩,⟨(R u65 Z447 65),Z1438,Z2488,Z3879⟩,⟨Z665,(R u34 Z1719 34),(R u55 Z2860 55),Z3978⟩,⟨(R u18 Z983 18),(R u104 Z2063 104),(R (R Z3225 u125 125) u128 128),Z4058⟩⟩,⟨⟨(R u1 Z200 1),Z1282,(R (R Z2297 u47 47) u61 61),Z3719⟩,⟨Z524,(R u95 Z1484 95),(R u55 Z2607 55),Z3917⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1815 34),Z2958,Z4000⟩,⟨Z1058,Z2109,Z3341,Z4077⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1329 82),Z2333,Z3764⟩,⟨Z558,Z1529,(R u55 Z2713 55),Z3939⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1894 103),Z2998,Z4020⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),Z3488,Z4120⟩⟩,⟨⟨Z347,Z1394,Z2365,Z3840⟩,⟨Z631,(R u127 (R u95 Z1595 95) 127),Z2787,Z3960⟩,⟨(R u82 Z912 82),(R u104 (R u103 Z1991 103) 104),(R (R Z3118 u123 123) u128 128),Z4040⟩,⟨(R u95 Z1169 95),(R (R Z2221 u111 111) u123 123),Z3559,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4157 u115 115),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,Z2259,Z3635⟩,⟨Z455,Z1445,(R u34 (R u18 Z2551 18) 34),Z3900⟩,⟨Z671,(R u98 Z1737 98),(R u104 Z2901 104),Z3982⟩,⟨(R u82 Z1000 82),Z2083,Z3317,Z4062⟩⟩,⟨⟨(R u1 Z211 1),Z1288,Z2307,Z3733⟩,⟨Z531,Z1500,Z2655,Z3923⟩,⟨(R u80 Z814 80),(R u104 (R u98 Z1836 98) 104),(R (R Z2964 u123 123) u125 125),Z4008⟩,⟨Z1069,(R Z2116 u97 97),Z3412,Z4085⟩⟩,⟨⟨Z308,Z1343,Z2341,Z3774⟩,⟨Z563,Z1539,Z2745,Z3944⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),Z3010,Z4026⟩,⟨(R u82 Z1115 82),Z2174,Z3495,Z4124⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z1401,Z2374,Z3858⟩,⟨Z637,(R u95 Z1600 95),Z2794,Z3964⟩,⟨Z926,(R u104 (R u103 Z2041 103) 104),(R Z3123 u128 128),(R Z4044 u115 115)⟩,⟨Z1187,Z2228,Z3575,(R Z4141 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1197,Z2240,Z3593⟩,⟨(R u1 Z417 1),Z1412,Z2381,Z3864⟩,⟨Z653,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u63 (R u55 Z2811 55) 63),Z3971⟩,⟨(R Z966 u115 115),(R u104 (R u103 Z2046 103) 104),(R (R Z3200 u61 61) u64 64),Z4049⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4162,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1256,Z2267,Z3654⟩,⟨Z498,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3908⟩,⟨(R u80 Z701 80),Z1746,(R (R Z2933 u59 59) u61 61),Z3987⟩,⟨Z1023,Z2094,Z3325,Z4070⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3745⟩,⟨Z546,Z1507,Z2691,Z3931⟩,⟨(R u80 Z821 80),Z1872,Z2989,Z4013⟩,⟨(R u18 Z1081 18),(R u34 Z2137 34),Z3456,Z4101⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z1364 u31 31) u59 59),Z2356,Z3817⟩,⟨(R u80 Z597 80),Z1547,(R Z2751 u125 125),Z3952⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),Z3071,Z4031⟩,⟨(R u55 Z1136 55),Z2198,Z3524,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4150,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1205,Z2252,Z3614⟩,⟨(R u65 Z440 65),Z1430,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z3874⟩,⟨Z660,(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2824 55) 63),(R Z3975 u115 115)⟩,⟨(R u18 Z972 18),(R u104 Z2054 104),Z3222,Z4055⟩⟩,⟨⟨⟨Z160,Z4166,Z160,Z160⟩,Z1274,Z2271,Z3706⟩,⟨Z518,(R u95 Z1475 95),(R u55 Z2600 55),Z3914⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z1796 u97 97) u115 115),Z2946,Z3997⟩,⟨Z1046,Z2102,Z3335,Z4074⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1322 82),Z2330,Z3760⟩,⟨Z554,Z1514,(R u55 Z2701 55),Z3936⟩,⟨(R u80 Z827 80),Z1886,Z2994,Z4017⟩,⟨(R u18 Z1088 18),(R u98 Z2152 98),Z3464,Z4117⟩⟩,⟨⟨(R u103 Z344 103),Z1370,Z2362,Z3833⟩,⟨Z622,(R u127 (R u95 Z1589 95) 127),Z2781,Z3957⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),(R (R Z3096 u59 59) u64 64),Z4035⟩,⟨(R u55 Z1148 55),(R Z2218 u111 111),Z3546,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4154 u115 115),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1223,Z2256,Z3619⟩,⟨(R u65 Z449 65),Z1439,Z2511,Z3881⟩,⟨Z667,(R u34 (R Z1729 u2 2) 34),(R u55 Z2863 55),Z3979⟩,⟨(R u18 Z984 18),Z2064,(R (R Z3226 u125 125) u128 128),(R Z4059 u115 115)⟩⟩,⟨⟨(R u1 Z205 1),Z1283,(R (R Z2299 u47 47) u61 61),Z3722⟩,⟨Z525,(R u95 Z1485 95),(R u55 Z2613 55),Z3919⟩,⟨(R u95 (R u80 Z756 80) 95),(R Z1824 u40 40),(R (R Z2959 u123 123) u125 125),(R Z4005 u115 115)⟩,⟨Z1059,(R Z2112 u97 97),Z3385,Z4078⟩⟩,⟨⟨Z300,(R u82 Z1332 82),Z2335,Z3765⟩,⟨Z559,Z1533,(R u55 Z2716 55),Z3940⟩,⟨(R u18 (R u1 Z838 1) 18),Z1898,Z3003,Z4023⟩,⟨(R u82 Z1107 82),(R u98 Z2163 98),Z3489,Z4121⟩⟩,⟨⟨Z353,Z1395,Z2367,Z3841⟩,⟨Z632,(R u127 (R u95 Z1597 95) 127),Z2788,Z3961⟩,⟨(R u82 Z914 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3119 u123 123) u128 128),Z4041⟩,⟨(R Z1178 u119 119),(R (R Z2222 u111 111) u123 123),Z3560,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1236,Z2261,Z3637⟩,⟨(R Z483 u2 2),Z1447,(R u34 (R u18 Z2557 18) 34),Z3901⟩,⟨Z690,(R u98 Z1739 98),(R u104 Z2904 104),Z3983⟩,⟨(R u82 Z1007 82),Z2086,Z3318,Z4063⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1290 18),Z2309,Z3735⟩,⟨Z541,Z1501,Z2656,Z3924⟩,⟨(R u80 Z815 80),(R u104 (R u98 Z1837 98) 104),Z2965,Z4009⟩,⟨Z1070,Z2117,Z3417,(R Z4091 u115 115)⟩⟩,⟨⟨Z317,Z1344,Z2343,Z3794⟩,⟨Z564,Z1541,(R (R Z2747 u119 119) u125 125),Z3945⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),Z3013,Z4027⟩,⟨(R u82 Z1120 82),(R (R Z2191 u47 47) u59 59),Z3496,Z4125⟩⟩,⟨⟨Z406,Z1403,Z2375,Z3859⟩,⟨Z638,Z1606,Z2802,Z3965⟩,⟨Z934,(R u104 (R u103 Z2042 103) 104),Z3177,Z4045⟩,⟨Z1190,Z2229,Z3578,(R Z4142 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
