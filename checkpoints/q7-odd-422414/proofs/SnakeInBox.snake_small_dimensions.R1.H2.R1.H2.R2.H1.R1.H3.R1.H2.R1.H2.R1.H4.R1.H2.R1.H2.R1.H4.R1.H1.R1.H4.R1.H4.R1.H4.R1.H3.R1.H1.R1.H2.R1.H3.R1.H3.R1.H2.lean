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
private def s2568861 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12416639155) (lf 1941733) (lf 138548935098396)) (node (lf 17044108140563) (lf 1499295) (lf 1666395090623021106) (lf 117660227125306)) (node (lf 15100747921) (lf 13557612686) (lf 3391773) (lf 138554572243056)) (node (lf 12684992683) (lf 123709622509781) (lf 3244399) (lf 12684992683))) (node (node (lf 13355835527) (lf 136901614297241) (lf 136905372803273) (lf 11677319203)) (node (lf 118209782145159) (lf 11953940565911115726914) (lf 139104664576213) (lf 131954281152576)) (node (lf 1417379) (lf 1728595) (lf 3326251) (lf 1417379)) (node (lf 11745419407) (lf 8265118743802991411352) (lf 3219847) (lf 11745419407))) (node (node (lf 11476885643) (lf 103916399648939) (lf 129207784521898) (lf 16107462768)) (node (lf 50029859659787) (lf 5973286983) (lf 136905641238745) (lf 136353804124246)) (node (lf 12282355879) (lf 1089990970819895442) (lf 3440961) (lf 12282355879)) (node (lf 132504104607889) (lf 51133398294557) (lf 128652524994576) (lf 132504104607889))) (node (node (lf 11745353871) (lf 139100906021045) (lf 925743) (lf 136351119769646)) (node (lf 157232243359766) (lf 14698504331) (lf 139104060407996) (lf 15704342629)) (node (lf 90068884478223274941366282) (lf 1540279456911474758) (lf 3424599) (lf 90068884478223274941366282)) (node (lf 8929061901273685835922) (lf 139103322218701) (lf 131951596797976) (lf 8929061901273685835922)))) (node (node (node (lf 1204363) (lf 12282290327) (lf 15637995687) (lf 102265185058846)) (node (lf 30238650327059) (lf 35738222010417) (lf 134156727894226) (lf 15369453626)) (node (lf 1008911880251736208) (lf 1843401) (lf 3440927) (lf 1008911880251736208)) (node (lf 15906349229) (lf 136904298930391) (lf 3359091) (lf 15906349229))) (node (node (lf 40133315338247) (lf 136902151184537) (lf 1925227) (lf 12482723875)) (node (lf 10330573028832560988180) (lf 1745101) (lf 139104933028021) (lf 14362001475)) (node (lf 1876137) (lf 120410953392339) (lf 3408183) (lf 1876137)) (node (lf 62126769446959) (lf 1558296054712582170) (lf 3539325) (lf 62126769446959))) (node (node (lf 918828891648401546) (lf 846779546229620890) (lf 139104396091627) (lf 16912449571)) (node (lf 120409073885339) (lf 14564270279) (lf 136905573990584) (lf 128657491050586)) (node (lf 3825541159) (lf 6241853525) (lf 3547567) (lf 3825541159)) (node (lf 63225878470707) (lf 12839492372788570325020) (lf 138548129792016) (lf 63225878470707))) (node (node (lf 1204243) (lf 139101174472877) (lf 7584194665) (lf 12214362166)) (node (lf 1302683) (lf 6241755211) (lf 3187075) (lf 16241279077)) (node (lf 129205167055019) (lf 119311441748119) (lf 3391835) (lf 129205167055019)) (node (lf 4094074901) (lf 139103053652125) (lf 86871887822876) (lf 4094074901)))) (node (node (node (lf 1006706695) (lf 35737953558569) (lf 15570878630) (lf 119857371365406)) (node (lf 47830836371463) (lf 175926223011888) (lf 2007157) (lf 136351925076026)) (node (lf 811043) (lf 1843345) (lf 3195173) (lf 811043)) (node (lf 3288719403) (lf 136903762043033) (lf 3539315) (lf 3288719403))) (node (node (lf 5033287691) (lf 9150449853405433594008) (lf 130307900334283) (lf 14362632278)) (node (lf 1269787) (lf 14430052551) (lf 9298262528114529304756) (lf 16107044931)) (node (lf 1026919682631073954) (lf 120410819158163) (lf 3359035) (lf 1026919682631073954)) (node (lf 62126769446953) (lf 121510733373595) (lf 10939924496) (lf 62126769446953))) (node (node (lf 25840603766799) (lf 35738222026781) (lf 139104127639725) (lf 11677491246)) (node (lf 120409073868939) (lf 1646729) (lf 1711436585663037500) (lf 138553095848026)) (node (lf 11879653543) (lf 14295916693) (lf 3211591) (lf 11879653543)) (node (lf 133603213615283) (lf 123709890977949) (lf 100065759117336) (lf 133603213615283))) (node (node (lf 12013723795) (lf 1581243) (lf 16175177905) (lf 15369420854)) (node (lf 15100797081) (lf 14832738507) (lf 3326211) (lf 16912449637)) (node (lf 1417261) (lf 118761685926038) (lf 3244381) (lf 1417261)) (node (lf 12685090997) (lf 13060772240729089523746) (lf 105563585773596) (lf 12685090997)))) (node (node (node (lf 4765048839) (lf 66524816023577) (lf 16175145161) (lf 131951999451166)) (node (lf 118207768879239) (lf 581699) (lf 112434676557187076642734132) (lf 15033958464)) (node (lf 1859747) (lf 16175079625) (lf 3211559) (lf 1859747)) (node (lf 3154468879) (lf 136904298930377) (lf 3424633) (lf 3154468879))) (node (node (lf 13624254603) (lf 1414163272302936090) (lf 129758144512170) (lf 1876131)) (node (lf 50031738724379) (lf 14430036103) (lf 66528305946681) (lf 15369683030)) (node (lf 10846892702916925472774) (lf 133605092909203) (lf 3522875) (lf 10846892702916925472774)) (node (lf 132503030849705) (lf 120960977551514) (lf 105562780467216) (lf 132503030849705))) (node (node (lf 10671480971) (lf 68723570860061) (lf 8855504637150434525356) (lf 15369355310)) (node (lf 10478164998020038606860) (lf 14698520779) (lf 139104127525053) (lf 16107962480)) (node (lf 15637815465) (lf 16443482325) (lf 3342667) (lf 15637815465)) (node (lf 6863008549520194945170) (lf 121510733389981) (lf 119856968712216) (lf 6863008549520194945170))) (node (node (lf 14161436819) (lf 1532087) (lf 64329148424243) (lf 136351656640566)) (node (lf 12953297049) (lf 15906611405) (lf 3514795) (lf 136355146301546)) (node (lf 4094042157) (lf 48934106603545) (lf 3228003) (lf 4094042157)) (node (lf 1396146674501828646) (lf 893029) (lf 15369207836) (lf 1396146674501828646))))) (node (node (node (node (lf 1138823) (lf 12416639143) (lf 2007269) (lf 10940039198)) (node (lf 30238650343447) (lf 1433759) (lf 134706483716275) (lf 119859250413626)) (node (lf 15101075609) (lf 1843405) (lf 3490077) (lf 136355683172466)) (node (lf 15906218155) (lf 136903762043093) (lf 3309935) (lf 15906218155))) (node (node (lf 11208417415) (lf 136902151184565) (lf 136905372803241) (lf 11678277678)) (node (lf 6715326495144419672198) (lf 1679561) (lf 139104664576181) (lf 133053792796736)) (node (lf 1482915) (lf 63228026216531) (lf 3244337) (lf 1482915)) (node (lf 792729753094504590) (lf 1794139) (lf 3375485) (lf 792729753094504590))) (node (node (lf 13624369291) (lf 12550824107) (lf 1941613) (lf 16241680498)) (node (lf 50031738740763) (lf 7047159881) (lf 136905641238713) (lf 138552827412566)) (node (lf 11745419399) (lf 1089990970954113170) (lf 3473729) (lf 11745419399)) (node (lf 7084346957107568115856) (lf 68725718605901) (lf 131951059927056) (lf 7084346957107568115856))) (node (node (lf 6420178585566483398790) (lf 139100906021037) (lf 876591) (lf 138550143057966)) (node (lf 157232243359758) (lf 15772246155) (lf 1139544861982818492) (lf 15705350250)) (node (lf 129204361732267) (lf 1540279456911474710) (lf 3490135) (lf 129204361732267)) (node (lf 1482805) (lf 123709890863261) (lf 133051108442136) (lf 1482805)))) (node (node (node (lf 1335435) (lf 828762948696850582) (lf 15235342503) (lf 105563719991326)) (node (lf 47830836371475) (lf 1441187618913452080) (lf 134156727894194) (lf 128655343566906)) (node (lf 1008911880251703440) (lf 1974473) (lf 3490079) (lf 1008911880251703440)) (node (lf 15906218125) (lf 123709622509721) (lf 3391859) (lf 15906218125))) (node (node (lf 900812294115631238) (lf 136901614182553) (lf 7315742763) (lf 12886237248)) (node (lf 10330573028832560988168) (lf 125358554317000) (lf 139104664330421) (lf 14630469699)) (node (lf 1482925) (lf 133605092925651) (lf 3424567) (lf 1482925)) (node (lf 62125695688721) (lf 1558295504352788506) (lf 3383707) (lf 62125695688721))) (node (node (lf 1171471) (lf 1548349) (lf 132507057873101) (lf 100067235512366)) (node (lf 120407194820755) (lf 15638012103) (lf 136904768684216) (lf 131956025983066)) (node (lf 7046766631) (lf 14564368595) (lf 3178821) (lf 7046766631)) (node (lf 63225610002451) (lf 123709890978005) (lf 85772107743256) (lf 63225610002451))) (node (node (lf 1812111379) (lf 139100905971869) (lf 7584194609) (lf 117659958689846)) (node (lf 1302679) (lf 7315497035) (lf 3195139) (lf 16242221170)) (node (lf 129204361715851) (lf 119311441649815) (lf 3440987) (lf 129204361715851)) (node (lf 12416622771) (lf 8265136760400524181660) (lf 95667980976156) (lf 12416622771)))) (node (node (node (lf 2617368583) (lf 35737953558553) (lf 15168225446) (lf 15033679902)) (node (lf 47832447049751) (lf 175926222979120) (lf 68727597867123) (lf 138550948364346)) (node (lf 1368227) (lf 1974417) (lf 3227941) (lf 1368227)) (node (lf 3288719399) (lf 136904298930389) (lf 3342709) (lf 3288719399))) (node (node (lf 2885902347) (lf 9150449853405433495704) (lf 130307900137643) (lf 14631067738)) (node (lf 32437673631771) (lf 1646791) (lf 9298276040562678857908) (lf 119861129461846)) (node (lf 1368103) (lf 133604958691475) (lf 3391803) (lf 1368103)) (node (lf 62126769446929) (lf 120960977617098) (lf 95667175669776) (lf 62126769446929))) (node (node (lf 9731956875) (lf 68723839311931) (lf 130307900154029) (lf 117659421818926)) (node (lf 6862900449933387776138) (lf 15638143177) (lf 1711436585662906428) (lf 1835109)) (node (lf 12416524455) (lf 14832836821) (lf 3342663) (lf 12416524455)) (node (lf 133602810945683) (lf 139103053766869) (lf 102264782405656) (lf 133602810945683))) (node (node (lf 14161207443) (lf 1581239) (lf 16175145137) (lf 128655075131446)) (node (lf 15100797073) (lf 15906480331) (lf 3350935) (lf 16913309820)) (node (lf 3288703019) (lf 118761685827734) (lf 3318163) (lf 3288703019)) (node (lf 16443187381) (lf 16309379299) (lf 117658213859356) (lf 16443187381)))) (node (node (node (lf 9597689991) (lf 136901614297269) (lf 16175145129) (lf 133051511095326)) (node (lf 118209782161559) (lf 614467) (lf 139104933028083) (lf 12885729344)) (node (lf 368681) (lf 15101141137) (lf 3309863) (lf 368681)) (node (lf 3154436111) (lf 123709622395033) (lf 3449251) (lf 3154436111))) (node (node (lf 10403045515) (lf 1414162721943142426) (lf 1062978719843958954) (lf 15704342563)) (node (lf 32437673615379) (lf 1630343) (lf 1693419988130267192) (lf 128657222615126)) (node (lf 11745435815) (lf 133605361344659) (lf 3350935) (lf 11745435815)) (node (lf 132504104607919) (lf 120410617757850) (lf 117657408552976) (lf 132504104607919))) (node (node (lf 11745222795) (lf 35738221912093) (lf 9298226494919463764140) (lf 128654538260526)) (node (lf 12684861595) (lf 15772262603) (lf 139104597410012) (lf 16242180210)) (node (lf 15637881001) (lf 16443416725) (lf 3342675) (lf 15637881001)) (node (lf 8929061901273753084066) (lf 139103053766813) (lf 15033630744) (lf 8929061901273753084066))) (node (node (lf 7748434236364146507923) (lf 1532079) (lf 1666395641519816786) (lf 138550679928886)) (node (lf 15100780697) (lf 15906480269) (lf 3547567) (lf 138554169589866)) (node (lf 3288702989) (lf 66526426882121) (lf 3309923) (lf 3288702989)) (node (lf 1396146674501828630) (lf 958565) (lf 128653330300956) (lf 1396146674501828630))))) (node (node (node (node (lf 1204359) (lf 12416639127) (lf 15638225095) (lf 95668115193886)) (node (lf 47830836387863) (lf 864793395251757214) (lf 134706483585203) (lf 15033909306)) (node (lf 15101075601) (lf 1974477) (lf 3359007) (lf 138554706460786)) (node (lf 12685025453) (lf 119311441764505) (lf 3457393) (lf 12685025453))) (node (node (lf 13355901063) (lf 136901614280857) (lf 132506789159081) (lf 12214255651)) (node (lf 7895918115861830975622) (lf 1745097) (lf 134706483601589) (lf 136352327729216)) (node (lf 1417385) (lf 63228026183699) (lf 3277107) (lf 1417385)) (node (lf 1450033) (lf 1558296054712647754) (lf 3391869) (lf 1450033))) (node (node (lf 13624500363) (lf 12550824091) (lf 68727060930667) (lf 16643981347)) (node (lf 120407060603027) (lf 12101532535098123534344) (lf 136905574121688) (lf 15034171482)) (node (lf 12282290311) (lf 5973385299) (lf 3506497) (lf 12282290311)) (node (lf 8855301943827363070096) (lf 51133398229021) (lf 133050571571216) (lf 8855301943827363070096))) (node (node (lf 9731956873) (lf 139100906021021) (lf 201218144944174) (lf 102266795671606)) (node (lf 157232243326990) (lf 129207314768011) (lf 1139544861982818492) (lf 16107044965)) (node (lf 129205167038635) (lf 1540279456911376406) (lf 3539287) (lf 129205167038635)) (node (lf 4094074931) (lf 139103322218653) (lf 136349643374616) (lf 4094074931)))) (node (node (node (lf 1335443) (lf 1515577) (lf 15571108038) (lf 10603749406)) (node (lf 47832446984211) (lf 1441187618913452080) (lf 134156727763122) (lf 131953878499386)) (node (lf 319523) (lf 1646737) (lf 3522847) (lf 319523)) (node (lf 1433647) (lf 136903762043081) (lf 3424627) (lf 1433647))) (node (node (lf 1006739467) (lf 7084382990303170461848) (lf 7181459531) (lf 1335363)) (node (lf 12416393367) (lf 1630279) (lf 9298276040563618513076) (lf 1835075)) (node (lf 1876141) (lf 118211795902611) (lf 3506487) (lf 1876141)) (node (lf 62126769446957) (lf 121510733439179) (lf 83572547584016) (lf 62126769446957))) (node (node (lf 17043571204107) (lf 35738222026805) (lf 132507057873069) (lf 102266258800686)) (node (lf 120407194820747) (lf 1777865) (lf 2072701) (lf 133055537627226)) (node (lf 3825606697) (lf 14832804051) (lf 3227973) (lf 3825606697)) (node (lf 92487031319405306755432466) (lf 123709890977997) (lf 86871619387416) (lf 92487031319405306755432466))) (node (node (lf 12013707411) (lf 139100905906333) (lf 1657386792527921200) (lf 119858981978166)) (node (lf 10671595665) (lf 7315628109) (lf 3285391) (lf 16643981413)) (node (lf 129205167022219) (lf 118211661586583) (lf 3490139) (lf 129205167022219)) (node (lf 12685058227) (lf 1843421) (lf 100066027552796) (lf 12685058227)))) (node (node (node (lf 2617434119) (lf 66524816023607) (lf 1908841) (lf 15369224222)) (node (lf 47832446984199) (lf 1581245) (lf 68727329415253) (lf 117660629778496)) (node (lf 1400995) (lf 16175079629) (lf 3260709) (lf 1400995)) (node (lf 3288719375) (lf 123709622493337) (lf 3252619) (lf 3288719375))) (node (node (lf 5033517067) (lf 1414163272303001642) (lf 129207851638955) (lf 1835043)) (node (lf 50029859676187) (lf 14430052551) (lf 2039929) (lf 15034138710)) (node (lf 30239724216359) (lf 133605361377491) (lf 3440955) (lf 30239724216359)) (node (lf 91882494582086001678942224) (lf 990912328639266970) (lf 100065222246416) (lf 91882494582086001678942224))) (node (node (lf 9731956871) (lf 33539064438813) (lf 139104396091597) (lf 119858445107246)) (node (lf 8043618172539877081226) (lf 1663051) (lf 1711436585126035516) (lf 1876192)) (node (lf 15637749927) (lf 16443449557) (lf 3457353) (lf 15637749927)) (node (lf 133602945163411) (lf 121510733455517) (lf 105563317338136) (lf 133602945163411))) (node (node (lf 12013756563) (lf 1581231) (lf 132506990739632) (lf 131953610063926)) (node (lf 15101075615) (lf 1810637) (lf 3449251) (lf 131957099724906)) (node (lf 4094009387) (lf 118211594469526) (lf 3514795) (lf 4094009387)) (node (lf 16443220149) (lf 1089999767986790562) (lf 119857237147676) (lf 16443220149)))) (node (node (node (lf 10134610055) (lf 136902151184567) (lf 16712016073) (lf 136350046027806)) (node (lf 118208171532435) (lf 680003) (lf 136905641320661) (lf 15369502784)) (node (lf 10773348927599370633250) (lf 16174882961) (lf 3244331) (lf 10773348927599370633250)) (node (lf 11745452199) (lf 136904298930329) (lf 3539321) (lf 11745452199))) (node (node (lf 11476787339) (lf 12685107379) (lf 129758144315562) (lf 15704809578)) (node (lf 50029859659795) (lf 14430036103) (lf 1693419988130136120) (lf 131955757547606)) (node (lf 12282306727) (lf 981902380739747986) (lf 3375425) (lf 12282306727)) (node (lf 132504104607917) (lf 1810525) (lf 119856431841296) (lf 132504104607917))) (node (node (lf 10671480967) (lf 68723839311901) (lf 9298240007367613317292) (lf 131953073193006)) (node (lf 8117414155484147122316) (lf 129207314784459) (lf 139104597409980) (lf 16644833400)) (node (lf 1400875) (lf 1761367) (lf 3359063) (lf 1400875)) (node (lf 8929043885775664726162) (lf 139103322218709) (lf 15369175064) (lf 8929043885775664726162))) (node (node (lf 86321931657363) (lf 1532063) (lf 1666395641519816754) (lf 105565599039546)) (node (lf 15100780689) (lf 1663175) (lf 3383707) (lf 133057014022256)) (node (lf 7315267629) (lf 48934106505241) (lf 3342691) (lf 7315267629)) (node (lf 1396146674501730326) (lf 1876195) (lf 131951865233436) (lf 1396146674501730326))))) (node (node (node (node (lf 1335431) (lf 12282388647) (lf 15638225063) (lf 100066161770526)) (node (lf 47832447000599) (lf 1581121) (lf 133605898215603) (lf 12483076154)) (node (lf 864778000343957648) (lf 1679505) (lf 3408159) (lf 138555109113976)) (node (lf 15906250925) (lf 123709622509769) (lf 3482023) (lf 15906250925))) (node (node (lf 13356032135) (lf 136902151184553) (lf 9150666052578913616040) (lf 12215148598)) (node (lf 7896026205551422750854) (lf 1876169) (lf 139104933028053) (lf 138551351017536)) (node (lf 1482921) (lf 102158438020455122562727954) (lf 3359031) (lf 1482921)) (node (lf 35737416622097) (lf 1558296054712647706) (lf 3416479) (lf 35737416622097))) (node (node (lf 42333143965709) (lf 12550758555) (lf 110016382146554406048989228) (lf 16644333688)) (node (lf 120407060603019) (lf 1646791) (lf 136905574121656) (lf 14630559834)) (node (lf 6715398561535624495238) (lf 7852433491) (lf 3522881) (lf 6715398561535624495238)) (node (lf 1466419) (lf 68725718605853) (lf 136349106503696) (lf 1466419))) (node (node (lf 1450129) (lf 139101174472885) (lf 1974385) (lf 105565330604086)) (node (lf 1288046537603203086) (lf 1053962173263995018) (lf 3162371) (lf 16108003440)) (node (lf 129204227498123) (lf 1540278906820018198) (lf 3359067) (lf 129204227498123)) (node (lf 7852204085) (lf 139103053717661) (lf 138548666662936) (lf 7852204085)))) (node (node (node (lf 89070240874630) (lf 35737953558581) (lf 15571108006) (lf 117658348077086)) (node (lf 30238650327047) (lf 175926223011896) (lf 133605831098546) (lf 133053390143546)) (node (lf 352291) (lf 1974497) (lf 3178789) (lf 352291)) (node (lf 26941189349415) (lf 119311441666201) (lf 3506547) (lf 26941189349415))) (node (node (lf 2885787659) (lf 9150449853405433594024) (lf 7181262891) (lf 14362001443)) (node (lf 7969822186296669536392) (lf 1468213065706651654) (lf 9150688575524852891828) (lf 15704342595)) (node (lf 1876149) (lf 133605361361107) (lf 3522871) (lf 1876149)) (node (lf 35737416572945) (lf 121510733439131) (lf 85771570872336) (lf 35737416572945))) (node (node (lf 17043571204103) (lf 35738222026797) (lf 139104127639757) (lf 105564793733166)) (node (lf 120409073868947) (lf 1908937) (lf 68727329235005) (lf 136354072559706)) (node (lf 3288670217) (lf 16443416787) (lf 3293509) (lf 3288670217)) (node (lf 133602945179827) (lf 139103322218715) (lf 95667712540696) (lf 133602945179827))) (node (node (lf 10403111059) (lf 7084401006900703232156) (lf 16175177961) (lf 15033876534)) (node (lf 15100797085) (lf 1679563) (lf 3293443) (lf 16644874360)) (node (lf 6862972516324592599178) (lf 118761685926086) (lf 3539291) (lf 6862972516324592599178)) (node (lf 16443154611) (lf 1859683) (lf 102265050841116) (lf 16443154611)))) (node (node (node (lf 4764917767) (lf 66524279136281) (lf 16712081641) (lf 128653464518686)) (node (lf 118207768879251) (lf 1581241) (lf 68727329415221) (lf 119859653066816)) (node (lf 1466531) (lf 15101173905) (lf 3326245) (lf 1466531)) (node (lf 3154468903) (lf 136903762026649) (lf 3375481) (lf 3154468903))) (node (node (lf 9597722763) (lf 1414163272303001626) (lf 129758144512202) (lf 1835171)) (node (lf 50029725442059) (lf 1761479) (lf 66528306077785) (lf 14362124374)) (node (lf 30239724199943) (lf 120410953375891) (lf 3506491) (lf 30239724199943)) (node (lf 132503030849709) (lf 120960977617050) (lf 102264245534736) (lf 132503030849709))) (node (node (lf 11745239183) (lf 68723570860077) (lf 139104396091565) (lf 15033810990)) (node (lf 1286173) (lf 12175328511995280900106) (lf 139104664527037) (lf 15705309290)) (node (lf 12416589993) (lf 14564368533) (lf 3162443) (lf 12416589993)) (node (lf 133603213598867) (lf 139103053766861) (lf 117657945423896) (lf 133603213598867))) (node (node (lf 14161240211) (lf 1581215) (lf 1990771) (lf 133053121708086)) (node (lf 10537345169) (lf 1941709) (lf 3482023) (lf 133056611369066)) (node (lf 3020251149) (lf 1777753) (lf 3162467) (lf 3020251149)) (node (lf 1499191) (lf 827491) (lf 15033663516) (lf 1499191)))) (node (node (node (lf 11208351879) (lf 136901614297257) (lf 16712016041) (lf 138549069316126)) (node (lf 118209782145171) (lf 811075) (lf 136905641320629) (lf 128655746220096)) (node (lf 1384611) (lf 1080987069563076752) (lf 3309867) (lf 1384611)) (node (lf 11745452175) (lf 136903761928345) (lf 3187075) (lf 11745452175))) (node (node (lf 13624270987) (lf 12685107355) (lf 1062978719843958954) (lf 16107044899)) (node (lf 32437673615371) (lf 1646665) (lf 1693419987324829752) (lf 133055269191766)) (node (lf 11342766215) (lf 1089988771796639890) (lf 3408193) (lf 11342766215)) (node (lf 132504104607913) (lf 68725718605909) (lf 15033565200) (lf 132504104607913))) (node (node (lf 11745222791) (lf 103916399665309) (lf 925803) (lf 133052584837166)) (node (lf 1302559) (lf 15772377291) (lf 139104597278908) (lf 16913268860)) (node (lf 58827831894059) (lf 48934106587159) (lf 3408215) (lf 58827831894059)) (node (lf 8929061900174174208146) (lf 123709890928797) (lf 128653061865496) (lf 8929061900174174208146))) (node (node (lf 1237015) (lf 1499311) (lf 1666395641519685682) (lf 12482797626)) (node (lf 15101075613) (lf 1630351) (lf 3522841) (lf 136355548954736)) (node (lf 11879686315) (lf 66526426882073) (lf 3309933) (lf 11879686315)) (node (lf 1396146124410372118) (lf 1908965) (lf 133051376877596) (lf 1396146124410372118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6ae0d581b30c9d 0x6ac2d981a90b71 0x1c2616682aa8357 0x1412385c2c70601) (w 0x1c3629e85058b56 0x16ac29e470f81c2 0x1c4e38682908e23 0x18a38ac0c301c1)) (q (w 0x13ec2a34717807a 0xa4c27c85448a8f 0x166c2cc45458a16 0x1a1238cc5410b33) (w 0xfcc206471b8186 0xe3e1c782aa8e3b 0x14c238fc5ab0b2d 0x75400745318b56))) (q (q (w 0x1c8e23086528e43 0xeca38fc71f0a4d 0x554213472585be 0x1ca619a83b28e4f) (w 0xaaa395c2ef0e11 0x1432396c307061a 0x24c38a450d89f6 0x1cc612885fc8e5f)) (q (w 0x5a630281690c11 0xc02399c0c301c5 0x75c00747358e56 0x8540fc4737822e) (w 0x1cee129828c8e73 0x1cf616382cd06e5 0x137239fc1eb03b1 0x14f23a0c1810306)))) (q (q (q (w 0x1d1611a87438a62 0x15323a3c50901c9 0x153615085710b2a 0x12322b8c141081d) (w 0x1c3407247498936 0x9d4302474b8522 0x3ec309474d84ee 0x13d627a852a8e9f)) (q (w 0x169c29f475183fa 0x1d5614887538b4a 0x14da3abc5ab0acd 0x169c299475989f2) (w 0x15b23adc5070a67 0x18cc00747598eb2 0x1d763ab85a28c67 0x3a3afc3db0dbd))) (q (q (w 0x18dc007462b8c56 0x1d86081860a8c6f 0x1d8e1e683090555 0x1d961f083dd0555) (w 0xdba1c7c385071d 0xc0c1554767866a 0xaac31c800e8ed3 0x1dae2d585268c73)) (q (w 0x12f23b6c71f03f9 0x1dac29e476f8e32 0x14b23b9c1fd0ee3 0x142c0fe877589f2) (w 0x15862cd85608eef 0x1dee1b287798a12 0x165c3bec5ab0ab9 0x1e0627a85088eff))))) (q (q (q (q (w 0x3a3c1c06f014d 0x85436046278c4e 0xaaa3c2c6950cd6 0x169c2d2478787ae) (w 0x13e627c850a8b4b 0x1572285c3910991 0x85436e455d8e22 0x1492388c66f0d32)) (q (w 0x73628a81cd09da 0x13b635c86310261 0x137228ac54b0541 0x145a292c4010806) (w 0x1322279c11d09e6 0x100c24545178936 0x126c245454b87fa 0x1e261f984388c63))) (q (q (w 0x15a23c5c3190ec9 0x1e3e2af878d8b4e 0x105c3804791874e 0x1e5619183a68f27) (w 0x1af23cbc49b0989 0x106c2084799882e 0x166c3a3479b8276 0xb841d9452b8a56)) (q (w 0x186422f86168e8f 0x94c12886008f3b 0x17fc128868e8f3f 0x17ac12e86628bff) (w 0x1e8e2a280e48f43 0x10ea3d2c623001d 0x1e9e16d816308a6 0xe143d4c32d06e1)))) (q (q (q (w 0xffc20184c68f57 0x13de27b85848f5b 0x161637a84630cb9 0x1614230845f0cb5) (w 0x196e23186d68b0b 0xf1c36247af8cae 0x10f23d8c5f70dbe 0x11723d9c1810312)) (q (w 0xc7a3dac40105ee 0x8c23dbc2a50552 0x1632118c233024e 0x163629a82338b36) (w 0x14f42c4c5ab0b11 0x16ae3a9828e8b37 0xa3a22dc40108b5 0x1d0c11b47538a7a))) (q (q (w 0x143c2cf84e68f73 0x12ea3ddc11d0002 0x124c30e47bd882a 0x162e2d3858a8f7f) (w 0x1f0637c82150d3d 0x23dfc7bf0c3d 0x7ea273c4e909ce 0x11fa274c4fd0a4e)) (q (w 0x8542f245278926 0x1d0c14745e58426 0x1f163a182388f87 0x1f1e348815f0cc1) (w 0x1f2632582150c9d 0x14e23e5c30b0555 0x14c42d144fb89f6 0x1f3616f83008a73)))))) (q (q (q (q (q (w 0x1f3e01e803f0881 0x10e23e8c2150525 0x92c26f47d38892 0x112426d47d58922) (w 0x1f6610a860a8faf 0x1e1a3edc1c90901 0x1f761d9878787a6 0x1f7e147877103f5)) (q (w 0x137a3f0c1ef09bd 0x7d426d47e38922 0x72411b47e589c2 0x1fa61a7833e8fcf) (w 0x13823f5c47108b1 0x167c2ab47ed86b2 0x1d8e1e587628aaf 0x1fbe02e80610f49))) (q (q (w 0x137a3f8c2df0775 0x69c2e147f3894e 0x6340d487f58cba 0x1fd60d587f48353) (w 0x1a92222c44509a9 0xadc18047f7842e 0x1fee1e682aa8ff3 0x12ea3fec2590be1)) (q (w 0xbc41db476d8eda 0x71609581c48fff 0xaaa400c3550555 0xdd2401c381070e) (w 0xd4c1db48058572 0xe6415548078556 0x202e16482aa9013 0x12c2406c34d0555)))) (q (q (q (w 0x203e26284cb03e6 0x12f2408c3cb0ff5 0x124425d481386fe 0x205e0a3840e902b) (w 0x13523b4c3090ed1 0x3a27ec4fd0b46 0xc64155411f823e 0x1314201880e9033)) (q (w 0x207612584e09037 0xeca40fc35509b5 0x84c2e748218696 0xb741dc48238c96) (w 0xd64244482587ae 0x20a619783b7104f 0x1322415c3cf09bd 0xdc2416c4c502b6))) (q (q (w 0x472417c3750592 0x1de41b141cd839a 0x1ffe3ff83ba9063 0x141a419c08501c1) (w 0xb1c20848358b4e 0xfcc2444837859e 0x20ee3ad82389073 0x4c2295c52b03f5)) (q (w 0x20b426d81f10312 0x974147483d8992 0x1dbe3b7828e907f 0x13f61d284fd0acd) (w 0x19ea2b3c1bf08e9 0x20d42b4484184a6 0xe6c1ca82aa8ad3 0x20261c988088737))))) (q (q (q (q (w 0x10ea18ac3151031 0xb3439582ab05ee 0x206605980e08877 0x156241ac2b706e9) (w 0x416b84f10a76 0xb6c22784369087 0x4c42268426908b 0x158a423c4a5093a)) (q (w 0x71c0fd47758eea 0x212e3c081fa9093 0x1de4072484d81c2 0x382428c363109f) (w 0x103a3bdc0930ef6 0x215609e88538836 0x214a42bc0b101c1 0x214e098845d027e))) (q (q (w 0x211c2068027081d 0x12942508853024a 0x214e15483f30912 0x9f432782530c99) (w 0x158a42cc6050e9a 0x5b439b45638aea 0x764004816e90b7 0x217e171800e90bb)) (q (w 0xdc2297c5490a5d 0x8da430c36f004a 0xb8c390486384b2 0x211c220840f028e) (w 0x1c861f981250306 0x1174423c30f0cad 0x196442982a90e42 0x1224250848f0c46)))) (q (q (q (w 0x216c42e472187e6 0x10342078027027a 0x7bc09884b3083e 0xfcc244848f0882) (w 0xaac179844f08a6 0x1c8632c86230e42 0x382429c2210b9d 0xbdc155485d8126)) (q (w 0xd8a433c32b10cb 0x54c26548698ac2 0x4c2435c41f081e 0xd3c24f82ab08a6) (w 0x21b61f9886b0992 0x21be20f813d081d 0x21c624f81cf0915 0xd2c1a6883d09bd))) (q (q (w 0x20f6227849b0556 0x2192429c8530c95 0xd3c43248738cb2 0x13f243ac6590e42) (w 0xb542f587a1078e 0x8b4220864f01f6 0x4ac0c182970402 0xd2c22e886b10da)) (q (w 0x122c03c833d0552 0xc8422183a310ea 0x188c41e866307e6 0x1964390865710ce) (w 0x104123816e89fb 0xbe422984410772 0x195419782ab05e6 0x1c8432c862309fa))))))) (q (q (q (q (q (q (w 0x9c42f424787e6 0x109c220840d081e 0x104a27ec1250306 0x1c9c209483d8576) (w 0x1d141484727881a 0xc4422081ab02ba 0xa54326864f05fa 0x71c26f824b047a)) (q (w 0xd3427e848b08ba 0x21cc1548333069e 0x1c9c32b87210c46 0x91c32e865907e6) (w 0x13f620b84c4848f 0x173a123c847048d 0x192c3e482170206 0x1d1624d84da8e43))) (q (q (w 0x12323e4c49109a5 0xe82423c49f039e 0x153c150485f8442 0x123c0f784b28543) (w 0xe5c264454f8912 0x15b62ba856c90cf 0x1812436c0d10775 0x7ea439c64d04fa)) (q (w 0x2e443948758126 0xf4c26d4873816a 0x1c6638c828e87a7 0x128443bc3dd09b5) (w 0x21ee1e5872490f3 0x205a43ec76509b5 0x5bc0ea8125084e 0x1c9c15d8737001e)))) (q (q (q (w 0x1142478489093a 0x188e32c8623061e 0x188c40bc2db0555 0x1e241f984370cb2) (w 0xadc1b74623848e 0x220629c84d290ff 0x77a311c6230cad 0x44c0a341df822e)) (q (w 0x12be20184ae828f 0xfd2258c4030961 0x45c0ee43f58232 0x5be08a816e83bb) (w 0x12b20f0c11703c1 0x45c0ed44ad8806 0x76608b81d883b7 0x1162259c4030965))) (q (q (w 0xffc21344598802 0x1176200845c884f 0x1fd239fc1170e7d 0x1643f747f5850e) (w 0x58608781608fdf 0x126216bc29b05ad 0xfe4223449987f6 0xc9e14e832687f3)) (q (w 0xaba09cc10d0271 0x4441f842af8532 0x111e04b87aa87e3 0x210a3d5c4010fd5) (w 0x13bc00047eb8536 0x13c6278800089df 0x472000c4eb0001 0x144408e44eb8a1e))))) (q (q (q (q (w 0x476289811c8a1f 0x1192162c5550589 0x160c23245118b02 0x14062d3850088cb) (w 0x140a162c5870589 0x152427f45038aea 0x144e2cf857689ff 0x143a000c5a10001)) (q (w 0x16542bc450f8b42 0x4762ca811c8a93 0xa82277c57309dd 0x14ec29042a18ae6) (w 0x13c629d84f08a43 0x3a089c113001d 0x46400741238246 0x45608a800e8233))) (q (q (w 0x3a08bc117001d 0x18b400741218242 0x1556301800e8a77 0x3a2b9c643001d) (w 0x191c00745758c82 0x15e631e800e8aef 0x4c2007c5b1001d 0x2c0984007800e)) (q (w 0x3600681308017 0x4c61fb829f07e1 0x1eaa1f8c3fd07e9 0x90c39f43f585ee) (w 0x1c9c20984c9028a 0x454245830f0576 0xaac199834b069e 0x188c3c482db008a)))) (q (q (q (w 0x91c1f984370cb2 0x160e05c88628b03 0x161e0058007022d 0x173c30280c31065) (w 0xa3a2cac0fb01de 0x86441f459f84a2 0xcf403c848a8b43 0x16c62b480e28b4f)) (q (w 0x180e25e877f06c5 0x188e32587210126 0x209a316c0b510b9 0xd3c247463d869a) (w 0xc3c2c246418916 0xeaa2c0c5810c87 0x62422c46478ad2 0x1eae43b877f89be))) (q (q (w 0x15f2413c49d09f9 0x94c389484389e2 0x1e922cac64d0b2a 0x218e005800d000e) (w 0x173c2f580b51065 0x21a243bc10301fe 0x1932434c50906fe 0xa3c2f582530192)) (q (w 0xe4c413483f907e 0x22162d284d29107 0xd8a443c75d074d 0xdfc04283a70f1e) (w 0xdfc31148898646 0x3d408186050b9e 0x96444285069117 0x1d34138864d01c2)))))) (q (q (q (q (q (w 0x180e0438602910b 0x97442c88770c9d 0x1d5c28685a309a6 0x21cc19183a70ade) (w 0x223e2b483a6911b 0x18142e780b51066 0x134a448c0f50206 0x221e12c80b9110e)) (q (w 0x134c2c18479074d 0x2256386828e9127 0x188c44bc2790c99 0x173c444837f0186) (w 0x17ac07780fb0c0a 0x197c2498323111a 0x157414946238b02 0xdfc10c808506c6))) (q (q (w 0x6ac32785cf0c0a 0x3f407f80fb01de 0x188c1e385eb0abb 0xc8c32e86610cc6) (w 0x2222311c5810cbe 0x40430285cf016a 0x225c390488981e6 0x151c148829304a2)) (q (w 0xe9c32781ab0ade 0x17ac44488731122 0x197c32e83230aba 0x151442e48898b02) (w 0x6ac32587210c0a 0x9c413c827d0c9e 0xa543f1888a911b 0x1343f547e384e6)))) (q (q (q (w 0x2064071808b0122 0x1814140864a9117 0xeac44581c91123 0x14142988757046e) (w 0x6ac12882910a7a 0x223432687e30c9e 0xf1418885b310e6 0x18842ae85eb1112)) (q (w 0xc8c214865d07da 0x198431185810cbe 0xfbc22184368c47 0x22260e4884c8fc7) (w 0x192c390864d0106 0x1d3413982710b9e 0x1d5426947218206 0x1d5624983c704ba))) (q (q (w 0x1fc07580e10c09 0x14f428282b706e6 0xd3c26f824b0522 0x6ac3aa866310fe) (w 0x197443987210c9e 0x99426f47218622 0x124c326866310e7 0xfbc03f847b0e2a)) (q (w 0xc841a7872706e6 0x14142c4887f056e 0x181410c82930a7a 0x3bc32781ab0b9e) (w 0x1c842f580ff01f6 0xfb432c82ab0622 0x19742c0865f0cc2 0x1172311c6230ca6))))) (q (q (q (q (w 0x222e22087218306 0x16842e7488d886e 0x6ac2d481010a8e 0xf1c12e875509a6) (w 0x16122d0c4930c9e 0x21443446238c46 0x3d4302832310ee 0x44a3aac1030b9e)) (q (w 0x85c3014869803e 0x21404388908c07 0xa3c29e877d06c6 0x198c10c84df0496) (w 0x17ac3aa85a10c9e 0x173c32e83230aba 0xe041ca83550ca6 0x1964155862306ee))) (q (q (w 0x160432f866107da 0xfbc248847a8b43 0xa3c3ea84bc8c47 0x15943be85470b2e) (w 0xfe4150857e8eab 0x15fe421813087f3 0xee22d0c30f0b41 0x1c942c247d585be)) (q (w 0x11ec3f184d09087 0x14f429f85890b4a 0x9742c2829105be 0x1342bf47e38926) (w 0x38c23d80910116 0x11b405884b701c2 0x14142c484f70772 0x14f42a1842905be)))) (q (q (q (w 0x624221829108b2 0x198c41584db0496 0x210c190834f0fc6 0x6ac2d986050bd6) (w 0x40407880fb0c9e 0x19441bf85cf0206 0xfb432c82ab0c42 0x11b632e85810cbe)) (q (w 0xdc4430806f0f49 0xca41d983b70086 0xfb432c82ab096f 0x38c025830089ef) (w 0xee41b080b1055a 0x14f416f85050efa 0x92c0c4829108b2 0x1f8c331882b09b6))) (q (q (w 0x3c432781ab0c0a 0x15742f583110206 0x15fe32e88430642 0x2c41dc82df0b09) (w 0xd8c2b2850d1066 0xab43e647a5810a 0x1d540c4836108b2 0x1f8c331882b09b6)) (q (w 0x1fbc32781ab0432 0x173c3d2860501ea 0xcc42ae85eb0afe 0xc444218321069e) (w 0xaac27b865308da 0x160432f83ed0cb2 0x168432a86610cba 0x7ec23c84bc88db)))))))) (q (q (q (q (q (q (q (w 0x11b6187846c88f3 0x11b41a5830f1085 0x196415585a10caa 0xbac3f5446d87da) (w 0x15761e3888689ef 0x72429e85310b05 0x19343258823051e 0xa0442c85eb0c9e)) (q (w 0x3bc07880f504fa 0x7c4431457f81be 0x132426d84df08a2 0x168632c84a7105a) (w 0x2d424880831109 0x17ac264864b078e 0x3fc14b82730b9e 0xc9427b464d8206))) (q (q (w 0xea426a804f009a 0x1d5c2d280e3074e 0xa4429e853f0a0a 0x17ac3d083c7016a) (w 0x194a192c6630c42 0x197c190832310fe 0x13c42a982ae8bd7 0xd9c1b180bd0582)) (q (w 0x134282877d1066 0xa4c3d1853d009e 0x9e42ca4661810a 0x188432886611046) (w 0x3722cac0fb0b9e 0x14f4024850510ae 0xa4c095825f0006 0x83411682850146)))) (q (q (q (w 0x20b4264807f040a 0xd3c1a8832d06e6 0x1654329887f056e 0x19740d5832501f6) (w 0x15fc302864d0c9e 0xc442d984290cc6 0xc3c2d085eb0cbe 0x160432a85850726)) (q (w 0xaac23683ed061e 0x1dfc26d42058cb2 0xeda192c4a704bf 0x2174429432d8162) (w 0x20fc29e85051066 0x83414b86050c9e 0x198c26480b101d2 0xb7c2d0834f0772))) (q (q (w 0xe4c25b865310f6 0xfb4102830f0b0a 0x81623686590556 0x13221f6c2df1119) (w 0x224a236c20d0922 0xe9a25bc3c70172 0x12ba2bfc0b5078e 0x841ba458183ea)) (q (w 0x136c2c084e08b2b 0x168632c88628b03 0xfa61f383e90555 0xfbc24045b389c2) (w 0x188616a83a48bd7 0x1604326c353103d 0xdbc03983408cab 0x1064206465d86e6))))) (q (q (q (q (w 0xa9415a865c8cc3 0x1dfe16784748cc7 0x10da3d0c3f30a9d 0xcac24447a587e6) (w 0x128c24547e38942 0x112c16e84368fdf 0x104c165840e903f 0x8fe11f84e08597)) (q (w 0xdba411c2bd06e5 0x122a41fc2cd058e 0xcfa421c4a303a2 0x11fa429c3b900ee) (w 0x1e342bf48578642 0x11542c048598a0e 0xf641ea82aa90c7 0x110417c872087ab))) (q (q (w 0x14740b043d9886e 0x9c0a3451d823a 0x1c8622a84da804f 0x9e20780270819) (w 0x9a43bc34b0e55 0x103c43584cb0406 0x221622584368407 0x221e1c683830555)) (q (w 0x208a446c41d0819 0xe5c15540a18142 0xd64407439f873e 0x224620b84fd101f) (w 0x224e1a982f50e11 0x94c269846d051d 0x225e059823888db 0x1382429c8530765)))) (q (q (q (w 0x132a3d9c4510f66 0x94c14742298452 0x226e06283b69133 0x80a44ec2530521) (w 0x86c263489f882e 0x98c27048a18952 0x113c11f48a388a2 0x9b4270423f904a)) (q (w 0x132a452c451104b 0x132a453c41f043e 0x1124211847502ae 0xa94154820482af) (w 0x22a62d584d2840b 0x123a435c86b004d 0x1e1c3a248ab8676 0x22be0c484de915b))) (q (q (w 0xaaa458c08301c1 0xfcc10148b385ea 0x22d622b84dc8407 0x1e1c15584550e89) (w 0x169c24448b7865e 0x12de12c84b68b4f 0x1c9245cc2b70819 0xb6442948bb8696)) (q (w 0x22fe0c1816e917b 0xaaa460c0530601 0x155c16b48c3869e 0xd3c39245158a2a) (w 0xc94155455786b2 0x22f615488bc864b 0xaba462c3d50771 0x5e1b18361002e)))))) (q (q (q (q (q (w 0x231e155844f0b01 0x221245dc3531175 0x124c269488585b6 0x232e15283ea9193) (w 0x23360d681b109e5 0x51a467c09301c9 0x127424448d1803e 0xeea46ac32b11a7)) (q (w 0x1f2a46bc33b019e 0x105c10148d9860a 0xb3432682aa8407 0x7b40ec48db8892) (w 0x159e20d856691bb 0xe9a406c2f11019 0x105c45c45b18b62 0x238600e882291bf))) (q (q (w 0x20f2471c2bb0601 0xcec44d48e5828a 0x51415d84109137 0x23a61a5834091cf) (w 0xadc1b9807310fd 0x23b60a8841091d7 0x23be03b806f1069 0x10dc21c82e302dd)) (q (w 0x1034169872691e3 0x218e154886291e7 0x23d620f822b0995 0x131a446c2b31119) (w 0xd8a47bc41f043e 0xc8c1b048f98646 0x1dbe249876e86c3 0x23ee158833906dd)))) (q (q (q (w 0x23f6042832310a1 0x1da2463c765118d 0x195e32c8657040a 0x131232cc4a90991) (w 0x14aa47fc4db1126 0x89c26549018106 0x131c1aa84b09207 0x241e1f9848a920b)) (q (w 0x1c9a484c0b9074d 0x1cc089472787e6 0x5ac21e490b8046 0x243e10c8678921b) (w 0x1102488c2510521 0xc1c173491387e6 0xd2c39a49158602 0x201640282b906e6))) (q (q (w 0x192a48bc45f0ce5 0x118c339491988c2 0x2ec05f84f09237 0x2476230867489e3) (w 0x247e12987c51139 0xf7e1f183df0555 0x189a1f1c3e70fe5 0x1fce338800d0016)) (q (w 0x1fca490c49308f5 0xd2c24447f3800e 0xfbc490492386aa 0x249614186069243) (w 0x192a493c30f0cdd 0x249c33a84610506 0x24ae1f989229253 0x189c33a805f1231))))) (q (q (q (q (w 0xaac01d8077060a 0xb7c39283b90e6a 0x19c444982cd1176 0x24b63b4866e9233) (w 0x20c438a492f8ce2 0x19dc33288318646 0x214325892b04f6 0x19d433585d108c2)) (q (w 0xddc1878381072a 0x19b449783958cde 0x246649486071232 0x117c494c9270ce9) (w 0x246648c892f8ce6 0xc02217c42f0475 0xd2c3a3493180b6 0x224c16683050556))) (q (q (w 0xfcc21d49338ce2 0x5ac45d8725067e 0x19d422f8673056e 0x246433888931266) (w 0xbdc21e443b8012 0x181a49ac2ab1267 0x5ac49a8283072a 0x19c433a845f0ce6)) (q (w 0x249c21d866d059a 0x24a21cac91905fa 0xe5421dc64b08c2 0xd841918790872b) (w 0x19c4154892c8f23 0x86407f8666925b 0x19e42e88493097a 0x165c33788090736)))) (q (q (q (w 0x22ec33683610efa 0x19ec48c82ad06ee 0xb3449682ab0c9a 0x15fc2f689358ce2) (w 0x1e34191864d0cf6 0x22ec33683610abe 0x19c4166892d0556 0x2464156867706ee)) (q (w 0x24401887ea926f 0x38407180690786 0x2c431387910756 0x62c0c480dd0576) (w 0x15fc2f6892708ba 0x10a41ca8625099a 0x1434191835706a6 0xd842af878d0aca))) (q (q (w 0x24b415588bb0cda 0x19dc1bb8671059a 0x19ac49b8919055a 0x1fac04887148063) (w 0xeac11c82e9006a 0x99433280c30f22 0x13ec28683230c4a 0xd842af878d0aca)) (q (w 0x1742048c24b0cf6 0x2d4337839b1066 0x189c03480910bda 0xc433d84df0576) (w 0x19ac1b085650a1a 0xe5448c82ad06ee 0x19b41aa83530852 0xb3449682ab1176))))))) (q (q (q (q (q (q (w 0x246415b86770ce2 0x24615b89188063 0x19e2132c0311249 0x1344249866f1012) (w 0x94c2f689350886 0x9dc3328667096e 0x19d446d867b04fa 0x1694132864b08c2)) (q (w 0x15942af84fb0f1a 0x181c048866b06c2 0xab41bb86770062 0xaac45d866d1232) (w 0x24ac33882cd125a 0xb34338892d0556 0x2461a987fa8063 0x9961dc80770765))) (q (q (w 0x24ba1abc26b09bd 0x4ec20740318062 0xe6e129876e872b 0x1fca25bc2ef05cd) (w 0xfcc44546278ce2 0xb4c155476f8f4a 0x74424f848a8f23 0x1fee3c383b68fe7)) (q (w 0xc04449803b0769 0x203c262488b85c2 0x24660e4847c901f 0x24961b7890b06e5) (w 0xa42403c7ff100d 0x84c3ef47c58f8a 0x24b63b982928fbf 0x45a497c8e906e5)))) (q (q (q (w 0xd34459493580e2 0xb1c459c3bb0772 0x12240f781d8926f 0x21dc1b94939891e) (w 0x24ee19a848e90ef 0xcd424481ef091d 0x24f40ec848e927b 0x84c496493d866a)) (q (w 0x104c0aa8146925b 0x22fc21b493f881a 0x20bc40348bf8882 0xadc209480786e2) (w 0x24de49b8300905f 0x24fa4a0c2b50555 0x72423f4943856e 0x251e3d686ee928b))) (q (q (w 0x7e24a4c2f5063d 0xffc45c494b8392 0x21dc41a494d87fa 0x1eea43bc2b70ff2) (w 0x104a4a7c29f07ee 0xdca4a8c01f0042 0xd341dc42b5856a 0xcfa436c86d067e)) (q (w 0x105c207433f869a 0x54c1aa84c692a7 0x2556207802710d6 0x90c21c84510b0d) (w 0x131439f81eb07fe 0x169a4abc4c9105a 0x137c20083ad110e 0x90c11e84390882))))) (q (q (q (q (w 0xeb624d84890916 0x1cfc0978791098d 0x255c1d6879183b2 0x126c245848900f2) (w 0x10fc12081d8875b 0x136c26e82f103da 0x98c26e4241889e 0x7ac1ff858708a2)) (q (w 0x132441684c50e7e 0xbc449183ac85e3 0x122c24480790482 0x100439542418936) (w 0x1e4412184390882 0x248c245848900f2 0x10e4179844085e3 0xbdc1778436875b))) (q (q (w 0x24c1b142f185e2 0x186405985fc887f 0x113421c472b8d1a 0x1e6442e86188f23) (w 0x118435049578cea 0x255c3c081f892b3 0x104c09984610cea 0x71c17181170576)) (q (w 0x186405a85fc8f03 0x3743c084610d96 0x9f413d8245048e 0x235431e832f06a2) (w 0xeb43c8820d0556 0x10e40c581890882 0x7ac2c3873f02ca 0x13141ff882d0992)))) (q (q (q (w 0x122c244807905e2 0x91e049852a83d7 0xbc4262841d03d5 0x2c003857283d7) (w 0xd341a042f18dd6 0x2c2aa452b875e 0x18540068615000e 0x13741ac84ae8e7f)) (q (w 0x34315478189c2 0x1a7634e80070016 0x116e23a82f708b5 0x104a2aec4930ab9) (w 0xfcc20748d587e6 0x256e1a6833c92af 0x136a257c7ed095d 0x114421c47ed915e))) (q (q (w 0x12b24aec163115f 0x112423a44ad895e 0x257e24d84dc895f 0x137426f82f908b1) (w 0xc5c18d82aa88b3 0x1d943c383ea8637 0x25861ac83e905ea 0x10324b1c1630f21)) (q (w 0x1382212c425058e 0x11d24b0c4dd12c2 0xc3c3094965882e 0x25a602180d292cf) (w 0x103a4b5c4a711b1 0x55c26583f102a6 0x55e27e849b0846 0x136a4b6c44909b9)))))) (q (q (q (q (q (w 0x1184302496f8952 0xb4c164871c92e3 0xb6c17b87a492e7 0x76400488be92eb) (w 0x103a4bbc13d0276 0x259c3b74979883e 0x25f6230861892f7 0x5ac302897b0892)) (q (w 0x155417187a50882 0x103a4bdc3f30666 0x216c39f841b12ee 0x1e94220876f0306) (w 0x129425082fd07e6 0xaac320897b0912 0x185415d82b312ea 0xb942aa485b87e6))) (q (q (w 0xdfc30142e58676 0x112c20c82aa8c07 0x109c151876e8897 0x127c4bac4a30896) (w 0x1cfc0e7848b0c82 0x5ac0b387a5127e 0x55430a8003008a 0x216c38e83f30826)) (q (w 0x1e40a1855482cf 0x1fcc244848b02de 0x50c0b747f3893e 0x122c03c81d10aaa) (w 0x12944ba49778912 0x10cc39f87f312ee 0x104c0aa86150306 0x59c42d871d07e6)))) (q (q (q (w 0x50413c816e92eb 0x118446c861892f7 0x25dc25286050c2a 0x216c20981670256) (w 0x1d3c2f4497f87e6 0x184a3a7c3ab0172 0x166425d82150ec2 0x180c2e6874f0ad6)) (q (w 0xb9419c86110c1e 0x6340a181690aaa 0xc844bd860712fe 0x124425284a30a9e) (w 0x4ac3f989770c3a 0x10541f984130c2a 0xb540b3885b0e3a 0x25f20b3c9750f4a))) (q (q (w 0x58c302816992ce 0x104c0aa81670e7e 0x59e42d871d07e6 0x18140a182e30aa9) (w 0x104c224861908c2 0x59c21c844110b6 0x9ec0ec42e587e6 0x5064b8812b0282)) (q (w 0x109c15284b30916 0x216c38e841302aa 0xeb422e812b0c32 0xfcc0b3843905ca) (w 0xaac0a08640894b 0x186422e84a5083a 0x216c209871d0c2a 0xfcc0b383ad0872))))) (q (q (q (q (w 0x19020a0c96705ca 0x1e44225873f03a6 0x1c7420981550c2a 0xfcc0b3843910b6) (w 0x127439342e58282 0x107415544a5854a 0x1cfc22884a50a9e 0x185403c81d30912)) (q (w 0x216c38e841302aa 0xfcc0b383ad0872 0x12ca0a0c2e50282 0x1172252c73f08a2) (w 0x1074252812b0946 0x50424586410556 0x59c21c83ad05ca 0x216c38e841302aa))) (q (q (w 0xdca0a0c61507e6 0xdfc2e941678412 0xdfc2e842098d22 0xb3c21342e58cf2) (w 0x121403c81de859f 0xbec02444a583de 0xbee0a0861a8093 0x15622a7c42308b5)) (q (w 0x113c27045218a42 0x12ae25582aa8aab 0x4ac3da82f709be 0x137c17b88008ab3) (w 0x15ae166889312c2 0xfd2048c3870121 0x1dc2954387830e 0xf4e25083d287eb)))) (q (q (q (w 0x253a295c00d0b0d 0x100422541118222 0x145614d85148897 0x15622a7c1250a9d) (w 0xe3433145598802 0x8fe1eb823e871b 0x12ce32084b30915 0x34a2c3c01d0b29)) (q (w 0x24da2cac003000a 0x100423a460385be 0x7d4263460587fe 0x185612c88c883eb) (w 0x198e21c83ad08b9 0x1c005800d0aed 0x124c36145778dde 0x1d74269473f8d7e))) (q (q (w 0xc8c23d44d38afe 0x115c25688b488f7 0x2c00681188e9f 0x44a3aec3fd000e) (w 0xd3c2584761801a 0x1fce02f88e28963 0xd4e25383530991 0x20061c4839d0149)) (q (w 0x50630d81410c2d 0x1d7242dc1c903f5 0x202a471c21b043e 0x21ae20b886b12aa) (w 0x3400580070af1 0x1c08a494f8dc6 0x135c23a4955801a 0x15ac26544d7898e))))))))) (q (q (q (q (q (q (q (q (w 0x25824b8c4b5128e 0x25d625382ab08aa 0x137c22a83530555 0x25c4210897509ba) (w 0x17d21a9c4b5128e 0x105c01349718166 0x168613a85a092eb 0x4543e9894f08c6)) (q (w 0x3400580070eba 0x99c13484b5128e 0x8cc284494786a6 0x25ee24d84c692ef) (w 0x135a4bfc4630d15 0x251c0df83530846 0x135e061897086a7 0x89c11184570b41))) (q (q (w 0x115c4a7846306a6 0xd4c11382230892 0x25c60c68974928f 0x88c113875d043a) (w 0x89c11185a106a6 0x130c45a421d86a6 0x9a40de835308ea 0x175a10ec947043a)) (q (w 0x18da1a9c0930106 0x130e005800d000e 0x168605c80c30bd1 0x19aa4a3c0b50bdd) (w 0x26061a985d1010a 0xbc2261c6d50985 0x14439942f1801a 0x201e19a88069307)))) (q (q (q (w 0xdc24c2c09303f9 0x5944574987926a 0x2626109828e915f 0x8d411b803302c1) (w 0x69c02887a29317 0x25161918944931b 0xae16880650055 0x19620183ff0989)) (q (w 0x6a60d481ab0d41 0x134a0d5c00903b1 0x2222168c25d078e 0x1ad2269c66b1302) (w 0x144307498f861e 0x20f60a1883c9323 0x4e24c9c785051d 0x252c00a898b0236))) (q (q (w 0x14c43b5885b0392 0x262e0ae823a8237 0x246635f873f1231 0x1e222d5c5ab09a1) (w 0xb7c132499582c6 0x266609584b2932f 0x139a4cdc0fb0d69 0x94c3e1499d817e)) (q (w 0xf4405887d48f87 0x1f0c11c80c30d66 0x131a3eac15d04a6 0xe74264499f882e) (w 0x241e48386ba9343 0xfcc4bcc13b12f1 0x1f0c44b85f29347 0x1aec0ae82530faa))))) (q (q (q (q (w 0x183c34a849f0f0a 0xfcc4d184b28f87 0x225e18786bc8fab 0x13343e187d509d9) (w 0x1aec35a890702c6 0x1f564c986948f87 0x241e3ea82251341 0x175c3ea839d1059)) (q (w 0x8d4298853d1312 0x1a5412986bf0392 0x241c27649938cd6 0x14f44c485d71326) (w 0x1afc0e482350a62 0x241e335869504a6 0x1e644c9c46b0521 0xfbc0ce87d5081e))) (q (q (w 0x241c248847d09a2 0x14c4119853d0b46 0x1afc0e482350a6a 0x94c33586b50f86) (w 0x1aec0b1815d0d2a 0x1ad422f88968f87 0x1f0e34087c30fab 0x263c1f989990cc5)) (q (w 0xb6c21e4907899a 0x190444682aa9333 0x1ae448383f3075a 0x13c42be49078d76) (w 0x8dc48c80150262 0x14c42c4873910b6 0x133431786a90ed6 0x246635f81c904a6)))) (q (q (q (w 0xb0c176846b07f1 0x2324268817d0692 0x168c39d84bd0976 0x1cfc48c853d0b2e) (w 0x1adc35486c10f0a 0x1afc34a8253099a 0x147c08d417d8cd6 0x22401984ef0a36)) (q (w 0x216c11a8237002a 0x7243b5853103f2 0x94c31786a90ea6 0x1fc435940158d7e) (w 0x11fc05880c30642 0x46e2988589046e 0x14f42d1899309a1 0x13243cc84910236))) (q (q (w 0x175c35a839d0996 0x5f400a820d0426 0x72435d869504a6 0x241c307866b0d7e) (w 0x263c35e4015831a 0x1f0c3ea80148237 0x190419e40158d02 0xa0c00a417d891e)) (q (w 0xb0e0b58440802b 0xc5200ac2750029 0x6cc3cc42ed9106 0x4041ce85bb0996) (w 0xa4410687850d6a 0x8dc298853d051e 0x71c4cd85f30166 0xd26340869504a6)))))) (q (q (q (q (q (w 0x19ac2eb89810fbd 0x94c307834907f3 0x1a0400a81c70d2a 0xd2604784e6802b) (w 0x5613a82830029 0x1af422f89570d75 0x147e0dc815902a2 0x165e135826d09d9)) (q (w 0xfa2257c41b095d 0x1b0622b84e10efe 0x117c35d84511329 0x1b0635c86c10d7a) (w 0xb2a39fc4910f79 0x1e1a3a9c13b07e6 0x147c2cb47998efe 0x128c28f84ec8b2f))) (q (q (w 0x165c27084df030e 0x147e36186b507ca 0xa2c29e85051161 0x147c2f982510166) (w 0x19ac109860f034a 0x141429e89888517 0x20dc155451f9162 0xaaa2cbc6b908aa)) (q (w 0x117c35d87530aaa 0x13b409d85970d7a 0x137c27084a10946 0x1ad22cbc6c10d72) (w 0xfcc35d46c187ca 0x1d4e245889708be 0x1ad43a984a10ed1 0x1d4e00a86c30d72)))) (q (q (q (w 0x132a1a3c3470931 0x8ac22a8423073e 0x12664d086b48457 0x13435d845f0369) (w 0x47408884390a46 0x138413781710302 0x4461f7862f0d6e 0x1ae4115845709d9)) (q (w 0x23342be813082e3 0x4440b886bd08be 0x126424884a908fa 0x8441078089011e) (w 0x2064071820d0f0a 0x18bc35b828f0522 0x8cc00a86c3031a 0x13e4298853d0a6a))) (q (q (w 0x1afc0e482370a6e 0x17cc12880b30cd6 0x266c088c6810d2a 0x12620b8c7530c1e) (w 0xa3c10687850936 0x2cc11b85310a7a 0x1a044cd85f30222 0x183c34a80150d86)) (q (w 0x1f82088c171038e 0x3dc02441b583da 0x4ac0f780dd09ca 0x76c004807500da) (w 0x62c02441e183c2 0x1d403680dd01ee 0x120c25289390012 0x17cc0f084df09c2))))) (q (q (q (q (w 0x5c4088824b04a2 0x1a5400a86c30d02 0x7243a986be8093 0x1b63358681038e) (w 0x215a088c3f90c1d 0x1acc41583b70922 0x14a405880c30b16 0x1afc35a885b09a6)) (q (w 0x183c4c086c30516 0x92c33585d70426 0x1b0a0b8c6950222 0x9442f9824b0b2e) (w 0x1240b886950222 0x5c6340801500da 0x1c54359832d09a5 0x11fc190852d09f2))) (q (q (w 0x216c294858b0922 0x137c340866b1302 0x44412581710d7e 0x19ac02485d70426) (w 0x183c34a80150d86 0x2cc3dc404980da 0x23c01684e68223 0x2cc40c80e30112)) (q (w 0x13e406c817b09d6 0x83c11b85370a06 0x1aa4148828f0422 0x1a54335862f0d6e) (w 0x17cc08880b3077a 0x17ca016c60f0d82 0x1a5401682510d82 0x1b0c340806d0092)))) (q (q (q (w 0x262a00ac283002a 0x126c26f402d8162 0x14f429887e68093 0x23e385894880db) (w 0x21aa00ac2750029 0x4461f9871d110a 0x194c0b8c461112d 0x267200ac0150d6a)) (q (w 0x2241a4417b8176 0x11f41a384808113 0x13cc28985930262 0xfcc12041e189d6) (w 0x9061f388d88457 0x137a145c07903b1 0x2604307432d8942 0x1f3c0208936868f))) (q (q (w 0xb7c45f83498882 0x5fc0c3843c87f3 0x5413f865282ff 0x120e2268964830f) (w 0x25ec02482d307d1 0x73c3f742d38a2e 0x129625484588933 0x1ad218ec31d0b65)) (q (w 0x22aa0b8c18702e2 0x854147418783aa 0x1396191847e89a7 0x139e2fd845f0bf9) (w 0x1b5c276c45f0db1 0x140e38680e289e7 0xa6614c829d06cd 0x195a289c45f0d95))))))) (q (q (q (q (q (q (w 0x6bc14945239236 0x118c30b457d8422 0x165e23186568b27 0x16ce049884b10b9) (w 0x13a629e809309d1 0x10f22ebc0510e95 0x121c0f5445388a6 0x6144b24485890a)) (q (w 0x117c35044878312 0x183e22f86d68be7 0x195a2ebc1a70bad 0x245c33a462f84ea) (w 0x19ae23086568ca7 0x1042340c3230afd 0x118c34f4695883e 0x177c22f85e08d6b))) (q (q (w 0x179448785d08d73 0x17943fb85d48d77 0x260404385cc8d83 0x5943c8435d86ba) (w 0x44620b81108d87 0x13223a9c00b12a9 0x26623c2c4a9044a 0x205c21b4791889e)) (q (w 0x1f0e0a880268f7b 0x185a2a8c551055d 0x118423186190892 0xbc637582f08fab) (w 0x1f7e2e382150b69 0x1f86148828f034e 0x1c023fbc3bd1039 0x1b2a40bc5fd04ba)))) (q (q (q (w 0x8ea40ec5fd016a 0xa42415c1ff032e 0x14cc29e82390322 0x247a0c8c5070a0a) (w 0x64439981950332 0x1f1242bc2530186 0x38c435c1950332 0x9440c848838322)) (q (w 0x22ae20b84ca912f 0x1ace35980930cd9 0x232614987711309 0x1d4628481930ea1) (w 0x1992466c3f30b09 0x129c26449078186 0x1f1e3e386f8921f 0x15de31382150aed))) (q (q (w 0x2c003800d0ae9 0x72419184808c4f 0x11d40c4845a9233 0xaac22787bc923f) (w 0x255624f84c69293 0x105c265839711b1 0x9a43a7498b8442 0x264e05980e2931f)) (q (w 0x2656295800d02f9 0x1a2c30b89830b81 0x9a4133875c9307 0x4ac13384589333) (w 0x1166295817c84cf 0x11124c1c9830d91 0x13d441544458b46 0x266e28385090a66))))) (q (q (q (q (w 0x11624cec4610db1 0x159a22cc00d0eba 0x1b9c31345678892 0x244c0c187a48c4f) (w 0x22fe16f88be934b 0x269e058804b126d 0x18c24d4c4610e01 0x4ac4c749ab8a56)) (q (w 0x26b622488f0931f 0x26be34980c30da1 0x16da4d8c18d0b09 0x38402885bd0186) (w 0x117c37c49b381ca 0xed606383b4936b 0x22e2460c2e31181 0xffc20649b7859e))) (q (q (w 0x21fc1a7865c9373 0xadc1b949bb856e 0x26f623086fe86e7 0x1d820b6c16d0881) (w 0x1cd23b0c00b000e 0x106c22d49bf856e 0x177a0dfc125037e 0x1c542fa49c188c6)) (q (w 0x45422049c39032 0x6e00d802a938b 0xd72015c18d0351 0x8744c741a983ee) (w 0x1eae1ee87aa86bb 0x1eaa3a7c12b0e9d 0x8449747ab8942 0x60c3a940218b0e)))) (q (q (q (w 0x171c1bf85ac8b0f 0x1a0c1e385ee8b5b 0xa6614c86a8925f 0x17024c7c27f0cad) (w 0x5544db49c780a2 0x8da4dbc8b9105e 0x272e12c89c98166 0x184230ac3c70c29)) (q (w 0x198a4e6c5a109ae 0xf6413249cf822a 0x31c46243d985be 0x274e195848c93a3) (w 0x1d3a4eac3db076d 0x275e4d687d30302 0x48c08b87d30965 0x26b24ecc119022a))) (q (q (w 0x1e623e9c7d30302 0x94411c44d989b2 0x1d403b848e8f33 0x276e1a582aa935b) (w 0x824eec2df1165 0x12844e94021800a 0x75419c848e93a7 0x24068886c93bf)) (q (w 0x23ce4dc88f290db 0x23ac4928119105d 0xca43b448eb856e 0x2786195887e9373) (w 0x200a2c6c58d0fcd 0xb8443649e385b2 0x6a60d4834690db 0xc3c18187ab0ed1)))))) (q (q (q (q (q (w 0x46409089ce868f 0x1d9e4a087668f57 0x4bc094822d0f59 0x103c0a8854e9283) (w 0x10da2a7c975082e 0x1ee414649cf85ee 0x1b0433347b98f3e 0x279610b85de8d83)) (q (w 0x15a44f3c0c3074d 0x215c4c745698e2a 0x1314202848893d3 0x27b6141865693d7) (w 0x9a289c5130d91 0x27be1fe812907fe 0xdc449c8071091d 0x1dde3bb80e093e3))) (q (q (w 0x232a4f9c4490efd 0x225440c48cb8546 0x118c37a489584a2 0x27de07c80a293eb) (w 0xa4a398c7310d41 0x117c34649f98d76 0x4ec34a49fb8d16 0xaf40a184128d2b)) (q (w 0x27f6041892c8287 0x14944ffc44912c1 0x26ae3ae89aa9403 0x14e630a85390b05) (w 0x186a30ac4231205 0x241430a4903919e 0x8740938423044e 0x26040d48606844f)))) (q (q (q (w 0x108e1fe83148353 0x127e2d3849f1329 0x169a30ac77906cd 0x126c1ee83cf0846) (w 0x1314210876487bb 0x126c1ee838900ca 0x108e3ac890887bb 0x169e0708715128d)) (q (w 0x23aa2ddc9910b75 0x1fe41838053110e 0x8600e80208ef3 0x12c2470c8e111d5) (w 0x12c627e88ab03e6 0x2062482c1f30459 0x2442484c53d0a0a 0x1ea2281c0b30a06))) (q (q (w 0x1084461409f813e 0x42a210c4cb0992 0x62c06e47a98722 0xc00480a48317) (w 0xcde19b88349187 0x3824a3c4a709f9 0x1ae04080a900d6 0xc02040c05f0ae5)) (q (w 0x2cc2d94981896e 0x16ca4cac1c91323 0xc4c0854a038392 0xd862b18360940b) (w 0x137a503c3230755 0x282625484c903e2 0x1a322c6c58d1289 0x15341e44a0b8392))))) (q (q (q (q (w 0x1d6c42e43c986fa 0x1aee35d86c08a9b 0x2362360c4571049 0x209627e89470806) (w 0x17da4a3c78709bd 0x283634c86850b3e 0x270e4e185a70d05 0x5824b5c40312d5)) (q (w 0xba40b0c2d70a42 0x279c1d58175006a 0x13ec2b6823b046e 0x30c24085910b1e) (w 0x5d605a88b0806b 0x7d216bc27b0cad 0x88c4aa41f583e2 0x131448284ca8447))) (q (q (w 0x15b610987a28a43 0x1c8a252c12b0949 0x5608d801504f6 0xeec41b833b10d1) (w 0xd64396411b9166 0x32c03a8063091a 0x46c1d7893f0232 0x1232391c30113de)) (q (w 0xaac2ca8359048a 0x17400f883707aa 0xc0408d83af0e46 0x233208dc9ef05ea) (w 0xec49f88b30616 0xc044f7811b0006 0x5e40f487ba8237 0x1ac054814f0022)))) (q (q (q (w 0x4607280ab0526 0x1ae1d98969076d 0x2a613082630c4d 0xa3a008c011051d) (w 0x85433e40ab8e1e 0x240c33b414f8d22 0x1b2c061868c82f3 0x5d642c817483d3)) (q (w 0x216a130c75b1395 0x1c3e04383650eea 0x1c8e42d87711131 0x1b6a3b8c2cd063d) (w 0xd1419347758622 0x1bf2193c36506ce 0xa0c32b834588c2 0x216618786da8f77))) (q (q (w 0x60421c47bb8f76 0x21641a2486989c2 0xf9436d43458cae 0x1a3c2ff82530e0a) (w 0x12c43b86be9207 0x1c54399872f00fe 0x24163dd861b0dd6 0x1fe4498889311c1)) (q (w 0x269c0bc4955856e 0xb7c4aa86bf10ba 0x9fc33b89050d9a 0x14f432f86f70a0a) (w 0x240c148846108be 0x1a3c3dd861b0dd6 0x240e30a80e082f3 0xc040588321055a)))))))) (q (q (q (q (q (q (q (w 0x1bda4aac3b90766 0x25544b4c2df08be 0x186c13f86770126 0x186e0bc866b0f76) (w 0x17c2b9896904c9 0x186c230865f00b6 0x24c4040457382f2 0xb7c15b82650ff2)) (q (w 0x118422f865f0dee 0x2060bc85730d7e 0xe7c3c288f505e1 0x178c3818555114a) (w 0x84c10a824b0bfe 0x227414982910e0a 0x19dc48285050a7a 0x117c32f86f704fe))) (q (q (w 0x1b3434786eb08c2 0x1712040c1790102 0x20604081b30eea 0x1bf20bcc2e30585) (w 0x1bf2040c08110b2 0x9d432b8461061e 0x20636d80810d46 0x23643c385570fad)) (q (w 0xb7c1a442c38616 0xd2616f870a85e3 0x155610980830f45 0x132a2b9c2131201) (w 0x131e26384a71016 0x17160498615119d 0x178e1c489a10149 0x24ca2ffc4610b85)))) (q (q (q (w 0xd3c1a0461b85de 0x197e47484c90683 0x13221c9c393121d 0x267432b45e38bc6) (w 0xbb609682ec8cef 0xd5416683150741 0xd56302899f1156 0x2062177c2ef0601)) (q (w 0x16b42dd426184c2 0x204c2ea45ad80a2 0x166429e828f0d4a 0x22f22ddc5090a0a) (w 0xf5c431468f87ae 0x161e20085868d47 0x224a35fc49b0911 0x19440746cd8c0a))) (q (q (w 0x1bae29289608db7 0x16b2087c10f0a39 0x1c4c071451d81be 0xd8a2d6c051034e) (w 0xbe44af46f78eaa 0x1f6430346fd89be 0xc4df89248e07 0x250c4178951056e)) (q (w 0x1c4e38588648e0b 0x15a23aac0b90bed 0xfc45947758646 0x12744f5403f8076) (w 0x6ae0d5816e8f77 0x75e19c81d7091d 0x187206ac03b01a9 0x53c33247d98e06))))) (q (q (q (q (w 0x1a8410a86fe829f 0x6243a2480b8cea 0x85444c47458092 0x204e129851e901f) (w 0x1e7c2f7825d0d25 0xd5e251835684bb 0xde01b80d501b9 0xeea06ac0530211)) (q (w 0x110219fc3b9067e 0x27422c3c4370b0e 0x1d6411d479f85c2 0x1d6619181c90756) (w 0x132a114c39f0451 0xe441b848599012 0x1dc03a874890c7 0x6d44ed848c90cb))) (q (q (w 0x190431c44a38946 0x14ac003875d001a 0x43a003c4a30016 0x8dc11a803302e6) (w 0x3644988908017 0x165a019c461131d 0x9ec335410f84fe 0x128e0e4853882e7)) (q (w 0x1be2110c2211341 0x14e634f86730fa2 0x17ba31cc0fb0bc1 0x1d9205ac0b50b42) (w 0x1a0a2d0c3e50bf2 0x38205ac4d7016a 0x10743b244d7911e 0x1f4624d882c8bf3)))) (q (q (q (w 0x223e2ec82130d2d 0x12ba448c9070cd9 0xdfc2e644af8372 0x1144434437f8c3a) (w 0x229615488d890d3 0x1f4403281f11355 0x26b23e8c0490a2e 0x248c4c348e987e6)) (q (w 0xcb2480c32b0c82 0x14942b5432d87ce 0x19bc2d986128a4b 0x241635188da8ad7) (w 0x8e2384c8bb0e11 0xc3c08548819102 0x1f463a287d0920f 0x254c4b2815112e9))) (q (q (w 0xc44187802a82a3 0x24ce1718930921f 0x25124aac8eb056e 0x25cc155495f8926) (w 0x117c34f49619256 0x25ce06183aa92d3 0x1a844c3c30f0d31 0x9cc13f865708c2)) (q (w 0x1ba423d86b6934f 0xfde1fd83f70d8e 0xfee2e180510c31 0x161223dc49b0df9) (w 0x118434646b784fe 0x7a441985e08dd3 0x105c47346fd8c32 0x239413f88cc9067)))))) (q (q (q (q (q (w 0x2143d149ab9066 0x88430c85e1041a 0x1c2418f84610992 0x269c0b888bd0fd2) (w 0x195c015804b000a 0x9cc02a883300be 0x27742ca83d50e4a 0x9e415d87cd00ba)) (q (w 0xfc447383ff083a 0x1ea218fc8e51356 0x7418f88230712 0xfc43e6805500ba) (w 0x239415d82731356 0x1e4c12583e280bb 0x140c42b85ad0bfa 0x18642e181e907f6))) (q (q (w 0x1fd4230868d0d96 0xc443b4827f0cae 0xa044d388e707fe 0x176419805d04f2) (w 0x17418fc27f0ced 0x1c3438a405d9066 0x1fb413743e39132 0xb8c486479389be)) (q (w 0x71609381c48f53 0x20ce49f836d1271 0x22f62e081b30d3d 0x24363b0875d12a5) (w 0x2012239c4731171 0x20bc4a188d10046 0x234617782aa900b 0x269e46c889313c1)))) (q (q (q (w 0x234615b894d11a1 0x25361b7840513e1 0x1234202807106e9 0x10140eb43758912) (w 0xdd4260836f129a 0x25360e7817c86eb 0x212a040c27b0101 0x85e04188b1042e)) (q (w 0xd12425c19b1191 0x1d6c4c940818102 0x11c0b043459396 0x8e41d48177005e) (w 0x1404299878d01b2 0x11e26c87d6805f 0x1baa06cc9f313fd 0x17c18041618efe))) (q (q (w 0x23b20bbc2df0572 0xc8c01a415982b2 0x9cc13f864e8573 0x14062f9869e8753) (w 0xea205cc0b90be1 0x17743b443a988c2 0x11842e745dd8702 0x173e18785e10506)) (q (w 0x17c63e885f90f2d 0x11842ef89550cad 0x72401a45f988be 0xc842e883ef0bb2) (w 0x2184050814302ee 0x11842fc85df0cae 0xc3c2f085dd08be 0x174c04085cf0b9a))))) (q (q (q (q (w 0x195c1f9814282ef 0x117c23085f90bbe 0x177418785e102ee 0x5de1a7825e8287) (w 0xc3c2f081730285 0x173e46a80808287 0x8d223dc47b0101 0x63e0e4894b031e)) (q (w 0x19d22e8c93b0101 0x50a2eec5e1010e 0xf3c1db45f98106 0x123e24780808c9f) (w 0x103a3c0c4770f01 0x9c447847978f86 0x24644bb80e68f87 0x202073c0930186))) (q (q (w 0x63447847498e92 0xd4e2fc835290c3 0x17f22fcc9b50dfd 0x1784365867502ea) (w 0x520bac6190e02 0x8da458c17104f2 0x2a46ac0c304a6 0x2e0a681c9041e)) (q (w 0x53617083d50769 0x202107c17907f1 0x96430f43b58f12 0xcd619a80808f13) (w 0x2020efc47703bd 0x74404041cf839e 0x74e0e9808083a3 0x202245c48b0101)))) (q (q (q (w 0x123404044898912 0xfce1f98080891b 0xfc239bc7370101 0x11dc0ee43f188ee) (w 0x126e24d808083bb 0x202250c4a10101 0xcbc040432b8656 0xcce1998080865f)) (q (w 0x2021a1c4770685 0xce4040433b8676 0x76e23b81da8673 0x20224ec49d0101) (w 0x11dc3f441d583aa 0x206e23b881a8fd3 0x202414c8290101 0x21e40404847908e))) (q (q (w 0x1e863d0808090f3 0x19722c0c4770b01 0x209c040465d88ee 0x1f8e3f18080904f) (w 0x20238ec71d0101 0x1904040463d8c7a 0xf4e1e980808c83 0x202101c2030101)) (q (w 0x11dc42947a58f4a 0x22de45b808090a7 0x231a46bc8d70101 0x11dc32a48c788ee) (w 0x1c9e39380808cab 0x202476c9230101 0x11dc1c648f191f6 0x23ee4958080871b))))))) (q (q (q (q (q (q (w 0x20244dc89b0101 0x7ac0404923927a 0x1dbe3b7808083d7 0x12b236dc4770db5) (w 0x11dc1fa44ad88ee 0x18c6318808087eb 0x1d3a259c4b30101 0x1fbc040474f88ee)) (q (w 0x24ae4bd80808fdf 0x20249cc9390101 0x201c04048ad915a 0x210e4218080900f) (w 0x202024c0490101 0xb4c04045178a2e 0x126624c808085a7 0x202438c8710101))) (q (q (w 0x8ac040417d82fa 0x44608880808457 0x202489c9130101 0x2334040493b9346) (w 0x24f64d28080919b 0x26ea41cc8390101 0x11dc1ae497b88ee 0x268e4ef808086bb)) (q (w 0x2020c3c1870101 0x11dc4eb49a593a6 0x1a8e23b86a29357 0x202010c4770041) (w 0x11dc43649bb93b2 0x26b64d6808090db 0x202394c7290101 0x121404047678ece)))) (q (q (q (w 0x89e23b8226890b 0x202258c4770961 0x127c040445988b2 0x1afe35f8080893f) (w 0x2021eec3dd0101 0x88c040495792ae 0x46e08d80808447 0x197a1a3c3470101)) (q (w 0xbb4040465f88ee 0x1a3e23b868e85db 0xd022a5c54b0101 0x1eec040434188ee) (w 0x234e46980808f77 0x20219fc477067d 0x219404047458e8a 0xd5e1ab808090cb))) (q (q (w 0x2020ebc1d70101 0x269c0404007800e 0xcb61968080934f 0x202006c4770019) (w 0x23a4040494d929a 0x25864b0808091d3 0x2021fbc47707ed 0x1f4404048339066)) (q (w 0x240648080808fa3 0x20223bc4771209 0x17c4040437586ea 0x16e63ef85b88103) (w 0x160a2f8c7310d19 0x1dac42d44238846 0x115425545838a7a 0x12ae09784e109be))))) (q (q (q (q (w 0x231a3efc7390d9d 0x231e15482a30712 0x214a410c82110a5 0xf5e15482dd07ae) (w 0x6a2482c98d05ad 0x22424e8c07f06e6 0x2c4025827b0c06 0x274407087a31123)) (q (w 0x195c4fc853d0a0a 0x194c30384610366 0x199c35d80ef0cea 0x16d433880ff061e) (w 0x3824e9c03101fa 0x3ec4e880e51122 0xc407786070ce2 0x19d4230864b0ca6))) (q (q (w 0x2102448c505061e 0x9ec10686650726 0x274c0d982910526 0x1da407f80fb0cce) (w 0x224429e80fd0b6a 0xc3c33a84610c96 0x3ec4e948418ce2 0x118413d864a9123)) (q (w 0xf4c46c464b8cea 0x20921e9c12d08ae 0x275e09689d39126 0x61423a84c11049) (w 0x275c260c4e10fda 0x63c14649d788ae 0x151c32b87c7042a 0x72427d82350a5e)))) (q (q (q (w 0x1f9c2a68014851b 0x1fec03580b111de 0x1536141896703ee 0x1e1c3f68581069e) (w 0x9b4131824b025a 0x1d3c0c284570efe 0x1fb22c0c3d313ae 0x1be426c8215102a)) (q (w 0x160414685970b3a 0x1054131824b025a 0x1d3c0c2845708ea 0x195a146c3d313ae) (w 0x118c3f6834f0a9a 0xa3434f84d90556 0x92c351835d025a 0x115c3bf826d04c6))) (q (q (w 0xf4c4eb874f030a 0x13661878684851b 0x275c3a78263051a 0x1aec2dd428d87a6) (w 0x1e0c00a88cf015e 0x259c025801b0b2a 0xa0c0d187fb06de 0x4940fb812b045e)) (q (w 0x9b4131824b06ba 0x10e4203840508ee 0xd6c24884750302 0x1dfc35182ab069e) (w 0x4b41468457008e 0xf4c4eb874f030a 0x1d3c13182848037 0xd740fb801b13ae)))))) (q (q (q (q (q (w 0x3a43fd401b87a6 0x1a8c155834f0036 0xa3422b80470efe 0x275c3a78185025a) (w 0x98c3c0401b87a6 0x168427140478256 0x25940db8974815f 0x904360412b824a)) (q (w 0xb1c3304181825a 0x6f422b8160845f 0x1c44506416184d2 0x2e605c8696837b) (w 0x27fc27083191195 0x4b4095848707e2 0x1e2c342424188ae 0x166425d849109b6))) (q (q (w 0x53c33e828f0a82 0x9a623a84150d22 0x1f9c136c7550d89 0x1c44506853d0a62) (w 0x614134878b03ee 0x904023874f0496 0x115c0b0801b0302 0x12ea146c1f7025a)) (q (w 0x163436242c78e32 0x13940cb87de8633 0x1dac2988589046a 0xa0c32b87e10a7a) (w 0x5418c89cd0172 0x1244187897b0626 0x72414686550fda 0x11c125818504d2)))) (q (q (q (w 0x4b40fb82410e9e 0x5840c0801b08ae 0x2e610a82c6808f 0x9063a286cd1049) (w 0x105436e80b90d31 0x2e60b0845708ea 0x4b405c89d30e89 0xbd41f540b9808e)) (q (w 0x6c26e835904d3 0x115c05c818509c2 0x98c34240b98302 0x1b5c141859684c7) (w 0x1c44136856b051b 0x71c1da89a7002a 0xbd41f5834d091a 0x6c1318741025a))) (q (q (w 0x22d422b84db0302 0x58402380b90922 0x22d40c2824103ee 0xc3c02380b90922) (w 0xd640968314808f 0x11c12584e109ba 0x13741ac826908ae 0x604023824b09c2)) (q (w 0x18da00dc4570036 0x1c440340478132 0x2e649185d1135a 0x24320b0c1ed03b5) (w 0x6dc45584fd03e6 0x84c35c41818372 0x19e03381c4830b 0x6de12e87fd0d4d))))) (q (q (q (q (w 0x6e62a385a308d9 0x1bca0f9c45f0dcd 0x92c1298251015e 0x2be2008403054e) (w 0x15da120c30f0dcd 0x4a4097820d0f5a 0xe740324263825a 0xff420740659282)) (q (w 0x71c2a5426987fe 0x14f43b5894b03f2 0x9ec34480af09a6 0xff41348133004e) (w 0x4a434e826307fe 0x194377812d025e 0xffc2b8406583ee 0x196032867107fa))) (q (q (w 0x19432b84610481 0x9cc4f740658daa 0x9d43e140af80ca 0x194200812d07fa) (w 0x2ba094c1f30dc6 0x19409486050376 0x1184187861880cb 0x184c13f8657015f)) (q (w 0x4b603287688253 0x23aa097c06511b1 0xda4050830100a6 0x9cc3b4810a8377) (w 0x7ce03281bb0136 0x1bfa120c2730215 0x1e8c10682190bc6 0x9040a1830f0d42)))) (q (q (q (w 0x26c139807f08c2 0xda405080730cae 0xd3c02581290376 0xaa0f9c93103e6) (w 0x24c432b81f3120e 0x7ce0dd809b04e6 0x7cc120c27f00c5 0xc040dd83690142)) (q (w 0x7ce06186468377 0x98e2de85b71366 0xb8c0c689070b09 0x26c0dd827311d6) (w 0x1c5204dc3690142 0x26c4c741f383e6 0x1a5c0f9867c8137 0x26c18986b684d3))) (q (q (w 0x28447581bb05c6 0xb9c180409b86d2 0xd0c15480a18b9e 0xcbc15541bb867a) (w 0x1f3417783f1106e 0x9b6032801d0826 0x104c08c801d0376 0x6ee485809b00e6)) (q (w 0xa9e36281f30d09 0x1a0c2fa815f0f31 0x1e341d586970d92 0x270c05a85070a66) (w 0x98c2eb826882bf 0x57c06e80f70496 0xe4021827f0cae 0xc8403f82d505c6)))))))))) (q (q (q (q (q (w 0x256c09488c304e6 0x6ec13c833d06a2 0x1a2a01cc0730136 0xdc18040438b2e) (w 0x165c34f85d70496 0x170201bc9310cae 0x24c413980370b2e 0x1c5c489403781ee)) (q (w 0x3dc01b830101bb 0x37201bc9310006 0x24c4001830100a6 0x1a2c44b85fa81bb) (w 0x3740afc5970d3e 0x195c01b89c3016a 0xd4413c80391262 0x1fc4ad833d0686))) (q (q (w 0x26c0dd88c304e6 0x1eba01bc0730252 0x24c42c28039861e 0x3760dd803705c2) (w 0xec185833f1199 0x3743e6820f007e 0xdc17082791262 0x194039809b0376)) (q (w 0xd9c025884e806f 0xb841568321126e 0xfe03283af02e2 0xfc1dc80b11205) (w 0x5c417082ad0642 0x195c2cb89c6807f 0x1fc13c803e8137 0xfe01b836d0252)))) (q (q (q (w 0x37607b82791385 0x37207bc27902e1 0xab41b385650a1a 0x26ca06ec0f70642) (w 0x9fc0b886570c2a 0xa4207bc2ad0642 0x9e407b41bb8fea 0x4a403f803f01ba)) (q (w 0xdb40398025014a 0xd0c22c403f806e 0x48c090836d023e 0x1cc01b8025007e) (w 0x165c2bc40a580ca 0x46413c827f117e 0xdc012803f014a 0x97433e403780e6))) (q (q (w 0x8c136403f836e 0xdc03980a7004a 0xaa400e80a0814b 0xd0c0118003067a) (w 0x1cc0538025014a 0x8c2e74025806e 0x25541f9893e8143 0xdb41b480370132)) (q (w 0x28405140a5804a 0xdb401b8073014a 0x9d408540a1804a 0xb5403f82a6814b) (w 0x184c1b6801d0602 0x9403980370146 0x69c2b640a78642 0x16fc2ed869900a2))))) (w 0x184c05382710cde 0xdc03f80a50cae 0x14b 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,5132014196880713635240889820708978),(5,427413762655321143917864083924467887513646),(6,9298280541963283046515),(7,657604719695413264),(8,29233222134314316329596799643072931737703702249482),(10,14362787926),(11,12619041168280206852168),(13,139104395567159),(16,981902925864427635),(18,117661905436823),(19,1044959370579132584),(21,1080969473349263407),(22,1414224301640867890),(23,69288159443515199456957111334787563537),(24,14564114486),(25,1499249),(26,2332739577330310856679650824142879),(27,116010758946967),(28,16175153326),(31,1135012671697158205),(33,128655344123962),(35,8265109703064537940106),(36,1139547609687883890),(46,16711606407),(50,229),(51,131954281717937),(53,66499000698567076326113426),(54,11843327642267988451354),(64,9335174022963675201650),(68,117570471175457090184601610),(71,8855446083206707806350),(72,8412728729038447386839),(77,1053937979980242959),(79,972895731307700371),(80,1058461921513234546),(82,67707889629181764143603856),(84,9335133469124001595504),(85,2398346976348290105366),(87,123705661710366),(90,8043618172539943247899),(92,68917110632761708053446770),(106,8265006123022223007883),(108,9335137998015148032176),(115,284755831075917288663582760974),(135,1499243),(136,75264524660125463102210162),(137,91819019944070),(138,94018043199622),(139,98416089710726),(140,124804368777350),(141,66801232117448535281352818),(142,14647165183078376472610),(145,99515601338502),(149,9187564045975093166253),(150,1843412),(151,1974484),(152,23757406307),(156,1324083581899038726),(160,86869069873182),(161,123709487775768),(163,819750800968704134),(166,8412701701392093651083),(167,9150449853955188408377),(168,9187564045975093166254),(171,1139547611097399465),(172,13289005225),(175,710648311794643223101957333018),(176,851282596369686643),(179,972895730301067431),(180,10603585566),(182,1058470170803527819),(183,837765199746654346),(184,14362820694),(185,1532017),(186,5111761497232250424861292434948178),(187,76473413581743949264609484),(188,129207784300683),(189,117570471193471488694116358),(190,8338910223695174844530),(191,129206173704365),(192,9187564041576375525551),(194,8855491081260635725879),(195,1017933924591100018),(197,71636972226331059042861204),(199,6369444173129812637842476311650351),(200,10588723865274370351130),(212,963870386419859479),(213,56221766037669437796352171),(218,139102986346675),(220,1072180602568011019820156330043),(221,11806997166751857778748),(222,96723216163142776045093020),(223,1135039612953567401),(226,1080969475833340048),(230,2312442300355490579888528234397714),(231,100617462112370),(232,102816485367922),(233,99517816004722),(234,100617327632498),(235,1017931725836279922),(236,837769598330101906),(237,837769598330101875),(238,819754100241612915),(239,837768498751094899),(240,503638508511097502809284319162434658304034),(244,8855419042361449373723),(245,9187577556224219463794),(249,3357676757270472679446),(250,136904768463029),(257,9187564045424666198130),(258,123709353738286),(260,9150422813659485626426),(267,4464359791307088150553),(270,139104932995265),(272,1121530462734835865),(273,1121523863517569138),(275,1121528811319795827),(276,9187523509178924015769),(277,1139547610694467698),(279,16175087817),(280,1116998273120780440),(281,3449203),(287,1139539913039519931),(288,6752219978893255327878),(291,3209985700644520189966),(303,9335151511563212128460),(304,4611951758295274070038),(306,120960977551507),(307,9335151511563211907253),(325,950361788171845811),(326,15705309343),(332,188030850195478),(336,14942313105852063088706),(339,67707889516549986782011414),(343,179225227747334),(346,118761685852310),(348,2332739577330310879197648960995359),(353,1139543212648333531),(354,15680200885397776547848),(357,15168250022),(359,136355549880488),(360,37783211917454912755327005),(361,76473745596098084139671666),(363,1531950),(370,9150404799260976144438),(374,1121528813467312242),(375,13758939278),(376,1058471271926030475),(381,129203220398110),(394,132506453811412),(397,125359426797713),(398,76473450484243692306800785),(399,16107962551),(402,626472924366164552817562976456),(403,846853145309220564801958363154),(405,118211795902578),(406,1139527816330846322),(407,120410819158130),(409,117112149532786),(410,120410953375858),(411,120410952876179),(412,118211661160562),(413,120410684416114),(415,8080637785666051260531),(416,1103501769634365555),(418,4611951758295274070030),(419,1139539363887849586),(420,129207314751630),(425,1013393482733314071),(426,9187564033877646639256),(427,1139531664151781490),(432,15827824379233628250182),(441,14497276054),(442,75264229422138395597103218),(447,9150296712869919252510),(451,15906717873),(454,1121516168412733555),(455,1026940026482163865),(457,1139547610023633080),(458,127558516859049),(461,37783396492985339442847800),(463,1121521666105114777),(468,12281847872),(470,129207784546474),(474,129758144053362),(484,20605062405910310313730373769880633369),(489,1139543211574141042),(490,1026942225773822109),(491,9335110967620351402099),(492,9298240006267967594643),(494,9335174030110500823154),(495,1026944424931295389),(497,37782289463144991978414102),(500,1139536064882999453),(502,9298240006267967594700),(504,15705333875),(505,15772442738),(506,121510196109427),(507,1666451723256750181),(508,8670996659618042036398),(509,8855148803294063091727),(528,75264524628593670587252920),(529,37782326473739374294351901),(530,132506319397033),(531,1117024664621220008),(535,11585037204685372932122),(541,12215238710),(543,12617969311018801094687),(546,15200680128819680215100),(547,118211795427475),(549,1085497818096672980),(553,1058458625931321514),(556,68916815462319288170643570),(557,9298244509318241452204),(558,1135039063399170220),(562,222108865871918),(569,132506319511729),(572,7626953570371634206016490371997718),(573,1139547608681250930),(577,1121528814138425517),(578,9187537010630480781426),(580,134155586912370),(581,134155586650226),(582,134154512908402),(583,124258908258418),(588,1139534962821079154),(589,139104933027954),(590,136905641074802),(591,5050884560279532621497785340199026),(592,139104664330354),(593,37783396492986988307603485),(594,9335174029561348718773),(597,9335137989766931775669),(598,9150688572223633391731),(599,1139543212647899305),(600,9298280541962477658227),(601,9298276030114096889970),(603,128657491845258),(608,9335174030111239012525),(609,123157383315624),(611,76473745614134474224230584),(617,1441218405574606903),(619,3394610782210705539094),(620,16174759994),(627,131957100085276),(628,11843201539279130345503),(629,14315123789751604543522),(630,16107962475),(631,14942159955973048975366),(632,123615100291544634567647238),(633,16108044512),(634,3449143),(635,32947139632030936394186758),(636,3514655),(637,3547451),(638,136905574195416),(639,3547417),(640,131957100380224),(641,2398342468350616248334),(642,3383583),(645,1121530462063755417),(646,3547423),(647,14499591230488700059682),(648,217710819360814),(649,131957100593242),(650,32040223946946570214768650),(651,1139547609419415666),(654,614082942625356764696279244815),(655,2398346975798534291481),(656,75264192533143952200892568),(657,128655075688502),(658,16980320444),(659,13651153631026661179442),(661,1026919683100868776),(663,3547447),(664,3383611),(665,3416379),(668,96723216208178772049739824),(669,80273610948675),(674,157784281120816),(675,3547457),(676,3252579),(679,76171514199766513588027566),(680,215509111463942),(682,2398324453952106733582),(683,134705946779861),(684,8855504629451973951669),(686,37783396492986989851140125),(688,3449175),(689,3514711),(691,1139543212648046761),(692,3394610782212584628246),(693,67706561224878637699186714),(697,2398324455051618361358),(698,1080944184179867760),(702,1441187618577784849),(703,12765709898993713274909),(705,11843327641718031310870),(706,16108044462),(707,1058470170803470504),(708,3383667),(709,3416435),(713,128653464035358),(715,1425515),(716,3449209),(717,3039553),(719,1441187618846343197),(722,3416445),(723,10552375365460568563734),(725,4612208495362153349176),(726,2398346971400487780369),(728,3394610782210705539086),(729,3209985700644520189978),(732,9150449851753615007760),(738,3210102802481504575502),(743,129205905178738),(744,1017933926738837618),(747,2398346971400487747601),(750,8855256894083166822423),(754,1116976274834137143),(757,1666456664415027250),(760,8855301948774091194429),(761,131954281111616),(764,136355549888632),(767,131951059394576),(769,1058471271455735950),(775,15705309297),(778,1292580927314640918),(781,15772262570),(784,1558357077675171922),(785,1666466567536140370),(787,1080962878159519856),(789,864771402066083904),(790,10551947485560401289245),(791,1581102),(792,1139547610090455154),(793,981864992377716826),(795,123155101335686),(796,1080987616164053016),(798,124259646742642),(800,124259109585010),(801,15705317550),(805,131953946181686),(806,139104060383445),(807,1139534415481421978),(809,131957100298294),(811,1425454),(812,1139547609419415733),(813,15705309231),(814,8043753311868605218931),(815,9187460449436949430387),(817,9298240006267967209642),(821,1425521),(827,16107962542),(832,104576695600647841765384221),(839,1139531116610953331),(842,136902486646953),(857,8043744286519219970071),(858,128655745876015),(859,16108044471),(860,131957100052504),(861,1116998272919207993),(863,1139547610090717298),(864,1139543211641249949),(865,1085496717980688557),(870,132505983983792),(877,9298280537015010918515),(884,131953878057007),(885,139104060244156),(891,5131994359914411246737367526473750),(894,708174246064032567532456902743),(897,7084369466306188484638),(898,8412733229339069825198),(900,1058471271456252108),(901,13557637262),(902,2629919),(903,284752808613717738307371589657),(904,1117015865776586809),(905,1067478470241108110),(906,1288079525166702614),(907,6420237140058287759494),(909,1008908577219534875),(910,129208187142258),(911,3088695),(912,1139544862318362829),(913,37783174906860530037088278),(914,129207382008018),(915,74962256311733659597586546),(916,990912328974811250),(917,8855274911783164182555),(918,15302557841),(919,10551947485560669921311),(920,8855301932278463569979),(921,1288079525166702606),(922,1026940026280788110),(923,842271545871089778),(924,11437526296992653131814),(925,11806479192865622130736),(926,14430052502),(927,1693488165703065656),(929,2629947),(930,1139547609687761010),(931,120960977617035),(932,1139547609016713330),(933,2398346971950243561486),(934,12952387614),(935,9335169526508390031475),(936,10588683330128273858582),(937,1026919682631098536),(939,3383643),(940,284753715308100463677694885914),(941,2580767),(942,124806650757288),(943,1008927827263987836),(944,1026919682631073959),(945,125359426871515),(946,1139536065151606984),(947,68916852364833878982623346),(948,15302664404),(949,3383607),(950,36574286156372784414244886),(951,9298240006266491060338),(952,1080987070435524752),(953,1445686270402805782),(954,34760011924705550136500246),(955,2066283055127776673814),(956,9187505487633454342278),(957,3247018808627060531226),(958,3383639),(962,1139547609419391129),(963,1139536064883155144),(964,9297870615429802868765),(966,3416411),(967,2842967),(968,139103993176234),(969,76473561092630749182853276),(970,12765664863547799822362),(971,1044959370579157166),(973,132504440135849),(974,131957100101662),(975,1026941124986773643),(976,76171477279253468930523250),(977,2398328957551734079502),(978,129758144315506),(979,1058470171004756141),(980,129758144094347),(981,9298240006262598221958),(983,15705309358),(984,1135030266030686301),(985,1139539913106604205),(986,138554573168812),(987,131956429463696),(988,623968930305139101836910133274),(989,9187451443338951581810),(990,8707921674062834335944),(991,9298275992726473170974),(992,9150639008432972570679),(994,2398346977998698528794),(996,1711502556964552764),(997,132506453704908),(998,129207314727054),(999,129207784038539),(1000,1139547609688113266),(1001,76473450479738993235148974),(1002,1139541008456212510),(1003,1139544862318485724),(1004,9150449851754554531870),(1005,13651108582383788974135),(1006,9335079442422691348680),(1009,1139534964968824946),(1010,139104060407989),(1011,11585073225236054728730),(1012,1103499570611110003),(1013,32039338462675541940060166),(1014,139104597278893),(1015,1139534962686836850),(1016,129207314825370),(1017,13557424263),(1018,1080959577744744497),(1019,139104059367485),(1020,14430060686),(1023,120410617782426),(1024,75263934283211826116313222),(1025,1026944424662982860),(1026,8412733229337056493736),(1027,8412701704137785655410),(1028,1121521666642092236),(1029,9150666030035837517881),(1030,1026942225236975816),(1031,11806479223652350386231),(1032,1026944424931451080),(1033,37781330205429360616488985),(1035,9298239962829606625341),(1036,1288061931101593622),(1037,9298280537014675341427),(1038,8855419025868774957083),(1039,1085496717980950733),(1040,8117553800061971415155),(1041,118761685434503),(1042,139104932995288),(1043,1121528812863660146),(1044,1017933926604423282),(1045,777520038599202472565867233302),(1046,136905573990569),(1047,15168364710),(1048,34759975017706603835285526),(1049,4584356940863936239962730404036722),(1050,14430126230),(1051,1646758),(1052,134156190892146),(1053,1292566082363932698),(1054,15168036999),(1055,14430126281),(1056,123707273224246),(1057,1139534963089514610),(1058,139103993348301),(1059,1121511768218574962),(1060,1396214294534086678),(1061,215421213946507966182945185807),(1062,2066283061724846440470),(1064,3247018815222519611406),(1065,8117553798412569755763),(1066,132506319249577),(1067,4612095881731566329887),(1068,9187523509180333392056),(1069,11437499272096421175318),(1070,1288077325875011610),(1071,616561847416868611005405929655),(1072,8707921672960638025775),(1073,1121514518809354390),(1074,1139547605325471858),(1075,1121530461929537689),(1076,1139539913509404845),(1077,2398346977998631288847),(1078,986405978688807027),(1079,136904365760681),(1080,1121520564311597170),(1081,1139544860908806301),(1082,11437373169657520209951),(1083,125358755201166),(1084,1139540463198052466),(1085,1058469622188777682),(1086,9335151509363786260680),(1087,14497276114),(1088,37783211921946417352228890),(1089,2398346977998631329818),(1090,132506923581645),(1091,1121521666105204940),(1092,34758794281953104282992662),(1093,8412701705241055772811),(1094,16711958729),(1095,8043645190834743615543),(1096,1117016414861107254),(1097,15302631641),(1098,2398342472748662759446),(1100,1441220604597854264),(1101,990912325082046578),(1102,1441220604597854256),(1103,1121528813534773422),(1104,1139547610493149365),(1105,1139539913106481325),(1106,16175104205),(1107,136903694672041),(1108,4612208486566060326968),(1109,136905372663992),(1110,76473745632148873740353650),(1111,1139539913509134509),(1112,1753174),(1113,1026941125121343642),(1115,626472924403031014418811519090),(1116,15571108055),(1117,129207314882773),(1118,8633940996796946661425),(1120,129205905006731),(1122,8412701696994047139994),(1123,626468692683033505402126442611),(1124,26296534905579585715617823),(1126,131956630470770),(1127,1288077325875011598),(1128,118211728703630),(1129,1121520566325100658),(1130,94905288935630121780789279),(1131,986399381619105906),(1132,16175104212),(1133,9335137998015148269772),(1134,851282596369686674),(1135,136905372745943),(1136,118761685377162),(1137,1121521114201645228),(1138,15168102535),(1139,15570755719),(1140,129203019341938),(1141,118761685336198),(1142,124259378307186),(1143,14429675667),(1144,972895730502099058),(1145,1117024664151597254),(1146,136903694557337),(1147,136905573720233),(1148,12618090910408166268950),(1149,129207180632178),(1150,34759975017706601956188174),(1151,9335174031760506552548),(1152,8338896712343852466290),(1154,6899375048331557519377),(1156,1445687918059560982),(1157,116009685147786),(1158,9187564041573959565480),(1159,123707943428143),(1160,1441187618846277661),(1161,129206173646962),(1162,8634058120076220022922),(1163,128655075188790),(1164,111829881506892948957519927),(1165,128655074705455),(1166,131953609588783),(1167,9298244509318241558704),(1168,13651613000388079149138),(1170,972895730300936330),(1171,16174727222),(1172,12214730806),(1173,1139547610493157490),(1174,2398324453952576495638),(1175,8043618171438351753274),(1176,111063963394187),(1177,129205905252491),(1178,98416425255046),(1179,1026941125120966798),(1180,8338874179505261527154),(1181,1121525511576952946),(1182,129206173671538),(1183,1017922379652120710),(1185,1017931725500956806),(1186,111829918476942290041921591),(1187,9335151504965135564988),(1188,9335110972568959090888),(1189,11437499272096421175334),(1190,68312352552513623454531698),(1191,1053941280395296874),(1192,15167774855),(1193,136905372745894),(1195,129208186880114),(1196,131954280759343),(1198,1139539913509036205),(1199,916113412467674390415538610231),(1200,1058471271321927794),(1201,1085496717980590253),(1202,136905372827824),(1203,16174530590),(1204,128655746277440),(1205,139104933028081),(1206,1139544862318485692),(1207,1139547610761887925),(1208,9187564040474582122543),(1209,12765556771658043711519),(1211,3039519),(1212,136904365695145),(1214,131951998918686),(1215,128655343173679),(1216,1053962172860842122),(1217,708172432675303145588157923375),(1218,11437373169657520111647),(1219,16174809152),(1220,1441187618913443865),(1221,1121528813668720793),(1222,2398328957001978265617),(1223,1499182),(1224,26296313544650701335158813),(1225,1288061931101593614),(1226,34759827313132582266462237),(1227,129207382007955),(1228,1139535513248047272),(1229,86742604520875811462660118),(1230,16107962415),(1231,136905574195384),(1232,1121530462734844057),(1233,1017931725567844466),(1234,1139528917520367730),(1235,1085492869354676338),(1236,138554572242991),(1237,626472622171607639805522198643),(1239,9298140900131283918875),(1240,16108044335),(1241,86446239720610822038478870),(1242,136355146301553),(1243,136355549823191),(1244,1026944424797200595),(1245,74962293205176722878677106),(1246,136355548954671),(1247,1026940026482229390),(1248,128653061382168),(1250,8670987639219748421766),(1252,11584825526706189361181),(1253,11585118260681968443421),(1254,981871590654828571),(1255,129207784546506),(1256,972877585674600471),(1258,1139531116342124698),(1265,8412728727938801524939),(1266,8633760840166997958711),(1268,6752071330963258826783),(1270,1302574),(1274,131957099724847),(1275,58337386122903750878314630),(1277,131957100331066),(1278,2398324453952576544793),(1280,1139543212648104124),(1281,34759827313132582266462234),(1282,1085490668384796824),(1283,12765664862997775466522),(1284,1139547609688113333),(1285,8855274888140710928435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568861,get4 s2568861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19410684210e21 0x14434c81a70f46 0x9ec32b85bf014f 0x37632e82a904e2) (w 0x3e43d880b5074d 0x141c3c685bf014e 0x18da053c3211366 0x37405386571266)) (q (w 0x1b3a053c65d0552 0x162c27e893f1242 0xc0402580e50a0e 0x18cc36882e31266) (w 0x1edc1a08321014e 0x1eda053c6130cba 0x29404c80a70fae 0x1cc1a0803700fe))) (q (q (w 0xdb4050865d069a 0x23aa050c02506d2 0x29601283690132 0x1fc36c8173054d) (w 0x28418983210c26 0x28c00e830105aa 0xdb40398037014a 0xdb405088c1004a)) (q (w 0x24cc33b40a1804a 0x45408c8440814b 0xb7c00e88d9014a 0x1cc05083290f9a) (w 0x76032802506da 0xfc4050c90b105d 0x296012801d066a 0x236405289310b09)))) (q (q (q (w 0x74012832906da 0xb8405040a580ca 0xcd400e83f1014a 0x20dc46840a1804a) (w 0x2961b4890b11c2 0x7419588d90f39 0x187a053c065004a 0x136c30587d90e46)) (q (w 0x11bc13d874d0c12 0x250c0c6879d11be 0xd34417840d0046 0x29c32e834107e2) (w 0xdc039807f0c0e 0x74012836d06d2 0x85439140a78142 0x3760f986cf0d2e))) (q (q (w 0x1a440a784930ed9 0x7cc34940dd81ba 0x7cc33240f78da2 0x136c07b80dd0cda) (w 0x24c413d82d504ea 0x250c46f841508de 0x249409983f1081a 0x8c13d894281bb)) (q (w 0x14c18082d5054e 0x249401180dd0f6e 0x29c01b832100fe 0x741f880730682) (w 0xda41b6865d069a 0xfc441780a1004a 0x161206ec01d004a 0xcac097801d04f6))))) (q (q (q (q (w 0x27ea07bc0dd004a 0x24c416a851303e6 0x1614195812f0642 0x74050807f01ee) (w 0x374195812f014e 0x29200ec02506da 0x9400e80dd0656 0x941b488e0803b)) (q (w 0x2844dc89808143 0x19400e802506da 0x941b488ea814b 0x8b426482ce814f) (w 0x9d40d181c502b2 0xc04208882f086a 0x1da41a7830f0622 0x263435040dd80ca))) (q (q (w 0x118430c85c301ef 0xc44106829701f3 0x1aec07c411f861e 0x5d207cc30f0622) (w 0x132407c80ff08c2 0x10c418784db023e 0x26406e8657105e 0x1da4406834f014e)) (q (w 0x2843e683010612 0xc8403f890b014a 0x941b68369006e 0x3da04cc065003a) (w 0x25f423085c31016 0x1fc32b8311061e 0x26400180a30206 0x28600e8073006e)))) (q (q (q (w 0xca419580ad0cbd 0x7401280a10ed2 0xdc04c80030146 0x26da050c06500e6) (w 0xd3c1f880ad0a16 0x24cc3b4830f0656 0x26400180a30142 0xdc012836d003a)) (q (w 0x3ac00ec06500e6 0x76140801c804b 0x49c013846f0ab1 0x19040b681d911ba) (w 0xfcc3d2811502d6 0x1cd201bc2a51226 0x1ce032836b070a 0x266139800313ed))) (q (q (w 0x1d92050c0650555 0x1941c740a580ca 0x2b60328786814f 0xc5206ec0651005) (w 0x19439a40eb80ca 0x3e6032880881ef 0x21f208fc0650f41 0x1943e5412180ca)) (q (w 0x56603288868253 0x236a0b9c0650649 0x194449417580ca 0x6de03288b6834f) (w 0x23fa0e2c06507a9 0x1941cf420f80ca 0x9760328726845b 0x222a131c06507d1)))))) (q (q (q (q (q (w 0x19443b426980ca 0xa5e03288b284db 0x14aa153c065126d 0x1943ee42ab80ca) (w 0xb9e032831a858f 0x22b218ac0650ec5 0x194403431980ca 0xb4e03282d28637)) (q (w 0x44218ec0650639 0x1943de411180ca 0xd060328752864b 0x26fa1a1c0651315) (w 0x194462434d80ca 0xd7603289e286a3 0x20421b4c0650ecd 0x1941ef436b80ca))) (q (q (w 0xe16032894686db 0x11621c7c0650ef1 0x19424f439f80ca 0xeae032872c874f) (w 0xbc2161c0650585 0x1944a442f180ca 0xf560328760875f 0x131a1a3c065068d)) (q (w 0x19438243df80ca 0xff6032871287d3 0x2162114c0650451 0x1943cf43ff80ca) (w 0x100e03288a48803 0x1a203c0650c05 0x1944d3400780ca 0x36032800c8843)))) (q (q (q (w 0x2012218c06512c1 0x19406c443580ca 0x10e6032890c81b3 0x1c221fcc06507f1) (w 0x194040445980ca 0x536032814c8103 0x2e2236c065118d 0x19404840b980ca)) (q (w 0x19603281808123 0x28120c0c0931129 0x1b640d38721045a 0x165c22f828d04ea) (w 0xa3624d84c50dae 0x1b5c146841709d9 0x5062cb8140851b 0xa6635480930531))) (q (q (w 0x11d643f802506e5 0x11d223bc2750b2d 0x127e182848782b2 0x183225dc24b09a5) (w 0xc1405344c78506 0x19fa272c47509c7 0x92c06c44ed84f6 0x85414984d3034a)) (q (w 0xa7414f87da8a17 0xfcc4428430853f 0x152e45d812e8a57 0xa6e14e829b12e5) (w 0x244a14ec54b08e9 0xc140ba454b85fa 0xc3c356417588ea 0xa6e14d84c68a9b))))) (q (q (q (q (w 0x1322016c02d0881 0x4fc2e74441893a 0x15b61f983f88ab3 0xfa22b8c38908e9) (w 0xfa61f9847511da 0x153435884610ca1 0xa6c3c782988aef 0x1fc403886ab106a)) (q (w 0x157c3c6829a8af3 0xce419d82990d56 0x15e4247429b8aee 0x23a4141860d0536) (w 0xfcc0bc883d0a76 0x1abc2c78577053e 0x13b42a686b108be 0xa64263429b8aee))) (q (q (w 0xa6614d85630aee 0x1ab414dc30301b9 0x80a14cc29908ea 0x1d5c0dc42038a56) (w 0x9444e441b98ade 0x38405887f0853f 0x11d200ec07f003a 0xe0407b44c7834e)) (q (w 0x15da07bc2b708ea 0xa6614c866904fe 0x1134096849d059d 0x7bc12182ab076a) (w 0x554244848f1272 0x5141f980050e3a 0xc3c12e43818b9e 0xfcc1528641090a)))) (q (q (q (w 0xed407b833c876b 0x141f989510702 0x3da1c0c5cf028a 0xfcc49f85cf0342) (w 0xccc46944858702 0x4b418782cf0913 0xcf2276c1550226 0x13b40048939076a)) (q (w 0x24fc38e85cf04f6 0xed6242838107e6 0x173c1f98207091d 0xfcc1038640890b) (w 0xcf2103c3b50b9e 0x10c4242820702ce 0xed42e783f3075a 0xa8c3b741678012))) (q (q (w 0x1264320844b084e 0x1e942c381cf10e2 0x5541f98167008a 0x59e1da85cf0e3a) (w 0xe0438e83f309d9 0x2820b3c1670b9e 0x152c0b341cf8566 0x8d4148867c840f)) (q (w 0x141c28285330a7a 0xe0423086fc8703 0xa0407d8205121e 0x45401b826f02d6) (w 0x137c199824b052a 0x22c425081b51072 0xacc15b80a1014a 0x5740e382430576))))))) (q (q (q (q (q (q (w 0x112410381830866 0x73a01bc167089e 0x113c01b816b8c82 0x28201bc16707e6) (w 0x21e43d282b305b6 0x1e9201bc167006e 0x1dba0b3c16705fa 0x10cc01b82a9061e)) (q (w 0x1dba0c1c20702ce 0x10cc01b82a301d6 0xde0c1820702ce 0xdc075c2f70141) (w 0x148201bc1670306 0x11143534167883a 0x1ee429886a10d3e 0x15140714183846e))) (q (q (w 0xfb416f89ce81c7 0xee413280d2836b 0x81641d80e081a7 0xe82103c93b0cad) (w 0x30c1024237893a 0x90e39f848a840b 0x9be05084310569 0x208c4a888fb0699)) (q (w 0xb6c3d2429587e6 0xfcc3f1826f089e 0xce4480811e856b 0xdc208fc3f30012) (w 0x9be218826f0656 0x45402282f70f49 0x9bc1d68295023e 0x1f3c136404587e6)))) (q (q (q (w 0x4940d5411f87e6 0x255c0e9819d028e 0x75c4d18375091e 0x11408f81150672) (w 0xfcc13783ad052a 0x1fc1364045856a 0x1dac4c281fd002a 0x66c0ca82930a7a)) (q (w 0xe2c36c411f8096 0x24c2f0801506e6 0x51e33a807f0106 0x39607287510f45) (w 0x202c33a811f028e 0xb4c380411f850e 0x67615e85ce828f 0xdbc02980dd0ee1))) (q (q (w 0x8c0ce41ab8602 0x12dc3fc4023852a 0x75e15b88f2833b 0x9be23a8391136d) (w 0xa1e35085f10a3d 0x202a14ac61904ea 0x21742cf86bd10c6 0x14dc29884f90a7a)) (q (w 0x178413a86a1053e 0x1dc03780b1052a 0x3142fe80cb0c32 0x19d4067868d0392) (w 0xb4e42e86bc856b 0x2c40c8886b1325 0x17c42fe868d0c32 0x31406586a1019e))))) (q (q (q (q (w 0x17c426943338cae 0x219413a86ff0d42 0x9fc33a80c5019e 0x13442158238869b) (w 0x14f41a6870104b2 0x141c28285330b4a 0x1af4248867510ba 0x161419b848d04fe)) (q (w 0x1bc05888e90dea 0x32c30c807700ea 0x3142fe80cf0d1a 0x1de13f82b480eb) (w 0x724049899b10b9 0x9cc19b86750d7a 0x2c403b86570666 0x1a34065861900de))) (q (q (w 0x1b62037c075019e 0xd6405088f10122 0x1ffc18d8071091a 0x1c619d806f076e) (w 0x71c2d287c90919 0x24c40c82610a0e 0x17f4380807584b2 0x1a341de83d10c9e)) (q (w 0x1bc1db86d90c32 0x1c603886bd0676 0x1bc1db83cf0db1 0xf642c240778676) (w 0x1c403b8283119a 0x9fc46640718cea 0x1c6038818700ef 0x1cdc247827b1199)))) (q (q (q (w 0x2419d8071000a 0x32e13085fc80e3 0x140048935066d 0x8e63f886b6830f) (w 0x9664ea82670be1 0x186215ac3d10db1 0xedc34682b50196 0x8e433a86190126)) (q (w 0x202c05540cb8d7a 0x99c12c872b0d42 0x32c38089d5094a 0x195c14186190126) (w 0x19d40b081db13ea 0x1bc3f881c70472 0x61c35e807100f2 0xcc409686d880f3))) (q (q (w 0x58603782388197 0x1bc2c280cb0fe1 0x8e613d868c830f 0x61a0b0c0cb02c1) (w 0x7141db42598506 0x1c8c0fb880b111a 0x275438086a107e2 0x1c403f868d0fe2)) (q (w 0x1c8a133c06f0196 0x7bc0ed42b58106 0xad203cc07100f2 0x1f42f081db8426) (w 0x1c4350826700f6 0x1e412c86190d1a 0x32c4ea870103ee 0x1e60c3827500de)))))) (q (q (q (q (q (w 0xb4a03dc72b0529 0xa7c29b826f09f2 0x1ec2f082750d42 0x186403c85fd0e56) (w 0x1fc41f881c904b2 0x1a34038806f0196 0x58433a4071830e 0x1fc42c2827b00e2)) (q (w 0xa7a037c06f0196 0x167a038c8190eb6 0x9f434640798b06 0x1f601b858480f7) (w 0x112065c0f10db1 0xdc36c4161813a 0x1bc14181878b0a 0x96607786d883df))) (q (q (w 0x1a82133c21300f1 0x1ec33a826701ea 0x32c2f082810bba 0x96436c85fd0d7a) (w 0xa0c3fa407b83de 0x167c14985fd01da 0x178414086750426 0xc842f540cb8196)) (q (w 0x162414188351286 0x1435080cb0a7a 0x7bc0e4807b013a 0x1a3413b82810cea) (w 0xe2c1b8407b84fa 0x27635e80970672 0x32e269870d119d 0x94c07ac5ad131d)))) (q (q (q (w 0x1d120f7c07b0c32 0x7a40f7870107ca 0x87c13c86270d1a 0x1ec30c806f0436) (w 0x3f42e180ff0d42 0x7a4125851e83df 0xf9424d887309be 0x3fc35080fb0bc2)) (q (w 0x1a340f488128437 0x86c380827b043f 0x19d41a9898d0cae 0x1ec30c806f03de) (w 0x3fc35080fb0bc2 0x7be10680fd0b86 0x195c3fa805101c5 0x9e40f4821b84fe))) (q (q (w 0x1bc10681ef0462 0x1a8407d807b0c32 0x7be07e85c301fe 0x178437f82190435) (w 0x1ec30c81e90b86 0x94c0a3421b80de 0x7a410d80f50496 0x1ec30c806f0d1a)) (q (w 0x170c07f86a101f6 0x51e13c81ef01fa 0x1a842f082131209 0xd4c07e85c301fe) (w 0x186407d81470cea 0xcb409641ef80f6 0x87c28f87010496 0x51c33a81ef03d2))))) (q (q (q (q (w 0x3ec07f85e10d42 0x51e03d861900de 0x186436589e90d19 0x1a84037807b03df) (w 0x38a10dc27904e6 0x186432b87f507f6 0x9fc03180f68463 0x966004807b000a)) (q (w 0xba41b183790791 0x14242b481f30ac2 0x1b9419186fd010a 0x178434686190d96) (w 0x3f412c42678532 0x1ec03782670d7a 0x86c13c814701ae 0x162c4a240d781f6))) (q (q (w 0x1a340f488888437 0x3f448285c284b3 0x3fc350821304b2 0x19d407d83530bc2) (w 0x1ec30c814701ae 0x13fc00840d780de 0x159402685470a1a 0x4614c88f911fa)) (q (w 0xab40a3c3f10825 0x10b423242678266 0xa0c07382388507 0xc040258063031a) (w 0xab416082a10622 0xd9c1e083c505aa 0xc8c3ca8a0711f2 0x1b2c3728009000a)))) (q (q (q (w 0x1584283878d0bfa 0x35c40e80e10a12 0xa6403d861900de 0x9d439887e681cf) (w 0x35c40e827b0d1a 0x14cc037807b0c32 0x35c40e80e10a0e 0x8e603d861900de)) (q (w 0x18a141c1030bc1 0x11d407b80dd062e 0x1407386bd0472 0x23aa073c07b0012) (w 0x1af400483530716 0x1ec30c80e70126 0x7bc38040e7800a 0x1bc03d82730d42))) (q (q (w 0x7be073867504f2 0x1a8407ac5f101e9 0x2074073867504e6 0x4042e1806f01ae) (w 0x1ec30c80850bc2 0x8e6073867504f2 0xab418882410601 0x1584503836705aa)) (q (w 0x38428385090f1a 0x2400283230472 0x1bc30c881d0d96 0x1ec06b80e70cea) (w 0x11b41f881d68473 0x1af40f7838901ba 0x27c17340dd8472 0x1af4073867501ba)))))))) (q (q (q (q (q (q (q (w 0x1ec083409f8472 0x39c33a827301ae 0x111c096409f813e 0x27e11c86bd013e) (w 0x35c40e827901e9 0x1a84037807b0c32 0x14f42be81cc81bb 0x2ac28281e504b6)) (q (w 0x24c3168181109a 0x37407ac6751016 0x1b9431f80690fa2 0x35c40e85fd0d96) (w 0x27c037807b0c32 0x110409641cd8d42 0x24c055820d1016 0x195c13f86a10cea))) (q (q (w 0x1a840e688170b5a 0x27408085c30206 0x1ec30c80d7103a 0x3d20e6c09f00de) (w 0x37435086e50c7e 0x4042e1810301bb 0x7341c5839d0d7a 0x20742fe86cb00d2)) (q (w 0x1bc03d861901ae 0x3742e140f5813e 0x17f436580690202 0x2740378619103a) (w 0x1a606b807b013e 0x83406ec0930155 0x73611084c90cea 0x205c0e6849d0259)))) (q (q (q (w 0x17c20ebc1a7103a 0x8340e6823104f6 0x75c08085170936 0x1a840d3881d00d2) (w 0x35c04f80f5013a 0x40c037807b0c32 0x27613a807c80d3 0x9fc33a827b050d)) (q (w 0x2742f0881d00fa 0x27c037861900d2 0x372034c07b01ae 0x27635086751016) (w 0x13ba034c0690db1 0xa6415040d78532 0x614c800081bb 0x22207ac29909e1))) (q (q (w 0xa640bd40898532 0x1614466843682f7 0x75e02d8574839b 0x26205ac0df0169) (w 0x77c10540998012 0x56e167812702b6 0x1bc02e814511ce 0x220a0f2c6cb04f2)) (q (w 0x186405880c70be2 0x9fc140833f0cae 0x9e434682730d42 0x1bc0f2857505c2) (w 0xeac2e141e58d96 0x1a8430c85f10b5a 0x9fc32b80b104e6 0x31c197827908c2))))) (q (q (q (q (w 0x4bc13f86570502 0x6444c941ef865e 0xeec197812e8443 0xea4350423985c2) (w 0x96e17082a68483 0x96c02d876f0b09 0xb841dc823907b6 0x35412d427b8546)) (q (w 0x356139828104f6 0x28413f82f90399 0xeec197823901aa 0xcbc09682e10772) (w 0x1c2a06ac2e10776 0x8e606a803b05c2 0xbd405080770c79 0x24063806b0472))) (q (q (w 0x3540f7828104f2 0x17042d6869e80d7 0xc4c23180778c2e 0x244c13f865700d6) (w 0x7bc11c82c7007e 0x3540588041018e 0x9cc17082790502 0x10e13f804280d7)) (q (w 0x11d4097834b04d1 0x16b430940d5856e 0x195c0f7c6990b7e 0x31c13f803f061e) (w 0x354436833f0162 0xb8400483130502 0x25f206ac06b04e6 0x16b42ff4239819a)))) (q (q (q (w 0x79211cc2390162 0x16140c887f9003a 0xe8c230868d0c32 0x2c406a806b05c2) (w 0x9fc32b80cd0076 0x3541208273007e 0x140c2fe401d84e6 0x11840f2c6a10d1a)) (q (w 0x16c32b802b12fa 0x354025805300b2 0x7600e825b04e6 0x53415182b10355) (w 0x1cf4200405385c2 0x2419f8053004a 0x74063806b05c2 0x131c436401d81aa))) (q (q (w 0x34417083b900d6 0x1cf4056401d803a 0xcfc1dd83b9004a 0x7403582e10012) (w 0xfd441f80ac80a7 0x92c11c895881ab 0xff409783ab0dd6 0x3541d983290e16)) (q (w 0x74035827305c2 0x356029803b0cae 0x97c189830f0211 0x7c4105840b07f2) (w 0x9cc26f879303da 0xd3c34780c70502 0xecc012830110a6 0x1ac13c80d5003a)))))) (q (q (q (q (q (w 0x1ae029803b05c2 0xec035870b0159 0x9fc00e82e100a6 0x16c17087f8803b) (w 0x24c3e080aa80a7 0x140404e865308be 0x27ec501865280d7 0x1ac4d080d5841a)) (q (w 0x97c01f81070f3a 0xc0c1d9832f0fd2 0xc3c188836b025a 0x7400a870b0012) (w 0x2c4170805b00a6 0x31c066827501a2 0xd2c06a84c880d7 0x60a06ac0150fd2))) (q (q (w 0x6944fd86530392 0x1324204820d0346 0xef40d383590db6 0x2c400480d50e8e) (w 0x344063803f0082 0x1d1c0d387ba81ab 0x3543ce414d865e 0x217206ac0cd029a)) (q (w 0x194c0c1c0930c2a 0xbd41d983210f3a 0xab438580d50142 0x14c00e80151262) (w 0x33405882e100b6 0x208425840d584ea 0x4bc0a6800d0766 0xb84029893101aa)))) (q (q (q (w 0x6dc410882481ab 0xbdc3478318829b 0xb1c056814d02e6 0xb8402d870b01aa) (w 0xeac08440d580a6 0x5341548176829b 0x4261898108829b 0x1c2c16380ad029a)) (q (w 0x33413a82e100b6 0x4220a6c06b018e 0x9d4063806b019a 0x1a7c05586168213) (w 0x19bc36c845f0f82 0x274049891682e7 0x42400a81730c26 0x1ac06a814d007e))) (q (q (w 0x344058801d00a6 0x14e06380cd04ea 0x117405680670f25 0x68c2ab847102fe) (w 0x10f420582f707fa 0x1c2c13a805305e2 0x104170805b1262 0x194a029c0d1018e)) (q (w 0xa9a033c79d0126 0x14e170805b00a6 0x17ec0e4809b0689 0x1bec339868b0c2e) (w 0x131c1dc405b8b2e 0x1714339406b85c2 0x46c15685970282 0x96c02c804b00a6))))) (q (q (q (q (w 0x2419f801d002a 0xeec1dc832100d6 0xf4489405985c2 0x1ac004833f00b2) (w 0x1e2201ec2e104b6 0x164427d87e70faa 0xc8443d861280b3 0xfbc1fe80590902)) (q (w 0x72430b82f1087a 0x2c4029865708c6 0xb8400e86070082 0x182406385e90076) (w 0x50401e80d1019a 0x16601e80cd00a6 0x14c1fe812f0399 0x1ae01e803b05c2))) (q (q (w 0x19cc37d80750bf5 0x1d1c1de897f08c6 0x195c035832f058e 0x1c2c06880c700a6) (w 0x7401d87f9002a 0x104170891300b2 0x60c291406b807a 0x2c402982c70642)) (q (w 0x16418082ad0e16 0xec17087f9002a 0x16a03ac03d003a 0x14c03a85850626) (w 0x1ac06680d1018e 0x98202dc01d007a 0x17dc34286df0392 0x60c19082c710f6)))) (q (q (q (w 0x34406380b10126 0x16418082ad0e16 0x743fc801500d6 0x16c020843d07fa) (w 0xee01e803b05c2 0x10ea01ec30f1239 0x7600e80530076 0x46400e89971389)) (q (w 0x11e201dc265003a 0x1b41484041842a 0x84c041825880a7 0x7cc299842e80b3) (w 0x9b40b8405b8a0e 0x9642d9806b80fe 0x1b60f4868d0392 0x1642f083f104dd))) (q (q (w 0x7240f485b302e2 0x13404440598d1a 0x22616f803a80eb 0x161a063c3f31271) (w 0xef426b40cd8eba 0x356505867481a3 0x85a084c0831099 0x1d0c269411b8392)) (q (w 0x98c255414d8fce 0x30c33e417384d6 0x25c02341778d2e 0x25e0a185da808f) (w 0x11d20a1c3f3004d 0x12ca039c26d00e6 0x15d20bfc119022e 0x77412441ab81ce))))))) (q (q (q (q (q (q (w 0x48e091817e836f 0xe00182bb1229 0x12320bfc39108e9 0x12ec26f41cd9092) (w 0x7c60e481fe83bb 0x257a0f9c27f13a1 0x195a0ffc72f12ee 0x3742bd42398d2a)) (q (w 0x90647c86ce81bb 0x13d42b0804106c5 0x3b43d840418b32 0x92638d86c481db) (w 0x2e42d82890015 0x1062b080410481 0x14bc27d800b1139 0x1c7c4a5400b8a8e))) (q (q (w 0x7c2120c415097e 0x1bc2ba41f18126 0x96e049883084b3 0x17b2000c0010aa1) (w 0x97e420866d0d02 0x15740a688410bd9 0x8540c0426984a6 0x9ae33685f50d9e)) (q (w 0x9ee380845f0df5 0x70a143c2510299 0x25b418e84ad024e 0x70e224874f01b2) (w 0x19e438382530fcd 0x94c0a642898d4a 0xa5607d85de8523 0x1fc049804502e1)))) (q (q (q (w 0x16c43fb81908533 0xfaa0c8c0c30e66 0x13842d78359060e 0x92c12881c312da) (w 0x6540cc80510f8a 0x30c32b84490322 0xc8c34281918d32 0x70e13f817502e2)) (q (w 0x1eba14fc3130135 0x70e0e182a184fe 0x70a0afc15f1305 0x3ec2d341c3861e) (w 0x10428286850412 0x142c049853d0a82 0x5c433e86910cca 0xd40e4866e8083))) (q (q (w 0x63428885490262 0x644191842908ce 0x5c4020830f0646 0x1f92020c1c302ea) (w 0x6c23783d50d9a 0x20bc45c80310836 0x6461f8847508e6 0x1cbc0e4809300b5)) (q (w 0xc8c06186790df2 0x72410a856a80b7 0x30c06f82098cde 0xc3c02d86990547) (w 0x10426c819102e2 0x27a436f40418386 0x1bea02dc30f0d32 0x43c0c8c69f13d2))))) (q (q (q (q (w 0x10402d84d8821f 0x1ae025806a80b7 0x13e439987150e5e 0x30c33c82890a6e) (w 0xa2627185e68387 0xa2414884e30ba9 0xa2623a80310236 0x19ec0e482150b65)) (q (w 0xc8c06182a304d2 0x199c0ff86a684d3 0x70c144817104d2 0x10402d84d90186) (w 0x1b041ab875c8083 0x8bc3e98a0080b7 0x4ba117c3f303ff 0x624326426987ce))) (q (q (w 0xc140978525000e 0x62613f822e800f 0x37c131846302bd 0x1da0afc6570186) (w 0x57c26f824b0b2e 0xc2c189812f0942 0x136413f86570186 0x1de020818901be)) (q (w 0x1084166879b000d 0x1fba003c475056e 0x20f41cf89bb03a6 0xfcc257896302f2) (w 0x14f40de415f800e 0x5c4337872f0a0a 0x74e049866e8313 0xbfc0d1815d040a)))) (q (q (q (w 0x92c1c3813b0f36 0x1b0419684db073e 0x12840c4826902e6 0x1364187830b025e) (w 0xa140af800702e2 0x1e020807701be 0xb8c4a6893d0199 0x1c7203bc3f30012)) (q (w 0x190405082b30832 0x11d403b89bb03aa 0x215447288850862 0x104021807787e6) (w 0x1040038077021e 0x1fc1f186de8087 0x29c19586bb106a 0xc3c23a8305025e))) (q (q (w 0x1c02084d9130e 0xfc05540418086 0x1c441f14077816a 0x1a6436f866f0126) (w 0x1040b884d9061e 0x1b12003c043000e 0x902003c007061e 0x20bc45c83770266)) (q (w 0xcc346404188ea 0x1c18f4043800e 0x33601986ca816b 0x14410c863903c9) (w 0x9fc32b82310fea 0x1bfc06180df0b86 0x2d402180330622 0xce00380cd000e)))))) (q (q (q (q (q (w 0x38c28881af0239 0x15c02584290b86 0x1b402c824f049a 0x1bfc405814d0cae) (w 0x18fc37281e9023e 0xcc00386750d1a 0x1ccc03a87148087 0x13ac0f085910a1a)) (q (w 0x1ac07140598392 0x16410885b3109a 0x6cc029824f049a 0x5c2029c1c90186) (w 0x1c5403f826d03a6 0x38c29e804b0a0a 0x1c442df81b30526 0x222202cc6850186))) (q (q (w 0x11d4136803100fe 0x1ac104817080d7 0x1b7402c80570e22 0x118432b86850186) (w 0x1b1401980df0086 0x1bb422f805280b3 0x1ae33c86910c8a 0x1aec03ac3531099)) (q (w 0x133403585c70202 0x19e40e180c30392 0xa6c23a406b8d22 0x641bd8000819b) (w 0x10fc06080bd06ce 0xc8c42e8093130a 0x1dac3be80cd02e2 0x6cc149853d0a0a)))) (q (q (q (w 0xc442db40c18c52 0x1ac332814f0182 0x30601980590086 0x281c1e2808b0fd5) (w 0x14143ab802f0e2a 0x13c026853d0a7e 0x5c412885031222 0x21040d980cd0bda)) (q (w 0x1ac10a85b90c4a 0x1ae22f84610186 0xc41c581c900e9 0xf143f5407588ea) (w 0x22c3ab802f140e 0x13c026853d0a7e 0x94428182930156 0x21042da85ed0366))) (q (q (w 0x5c450180c30c4a 0x118422f806b00ea 0x10c06083110186 0x216a017c0590066) (w 0x14f4066876b0d66 0x19b436581b30526 0x5c407e826a8087 0x10c2de805701ee)) (q (w 0x19b410a84610cae 0xbc34186cf0d96 0xbe003803300b2 0x16cc28384b90435) (w 0x3340b8825b0e5e 0x1a641d486670392 0x1a8433e81770d2e 0xbe003802f0d4a))))) (q (q (q (q (w 0x1c05a827f00f9 0x240514033805e 0xc1368073033a 0xdc342400380ae) (w 0x1c36c4009805e 0xbc01b86dc8087 0xcc01b871080af 0x16641214059805e)) (q (w 0x4cc28481c712ae 0xa643bb872f0b66 0x5c406183f30cde 0x2402b89b700b2) (w 0xbc003803707e6 0x1c4fd40098066 0x85432940578012 0x24307804280b3))) (q (q (w 0x17e02f81d68087 0x27412983470e01 0x195c02f80f702e2 0xbc0038069023e) (w 0x15c06180090066 0xc45e40698086 0x1184071865708be 0x37c07b80590096)) (q (w 0x22f414940038186 0x1414273853d01fa 0x194c397818108be 0x26d4001817100b2) (w 0x2402b804300d2 0x1b12001c033000e 0x1c0018513006e 0xdc34c4003805e)))) (q (q (q (w 0x1a844b48003005e 0x18a001c0070006 0x2c4203833f000a 0xb7c06f85c70b5a) (w 0x9fc1898657003a 0xb0c3838253053a 0x66411040078d22 0x34c05983bd1102)) (q (w 0x1a1412980df0bee 0xc4c0f740098926 0x195c00483510162 0x1b7c342825304fe) (w 0x37c003830b0586 0xc7c001801d05be 0x1b7c0498722800f 0xa7416181710013))) (q (q (w 0xc342866f0e22 0x118408f402f800e 0x1c8c3af85f68067 0x131c0b880931322) (w 0x118432b87f30076 0x1b6433787110392 0xb7c003802f0d0a 0x23a43f840078006)) (q (w 0xfe441e81150676 0x7400383f31226 0x1e34c800305be 0x944cb830f02b5) (w 0xec0a288e70e4a 0x195c01982df062a 0xaec18787f304ba 0xb7c18a803b0612))))))))) (q (q (q (q (q (q (q (q (w 0x1a82017c003000e 0x18ac18787f30cd6 0xb7c00e831504ca 0x1e0018007005e) (w 0x11d401882150081 0x2754198812e805f 0xc4c2e34041818a 0x1c15087108087)) (q (w 0x14f43f481dc80af 0x1dac1ed804113aa 0x15ac43a85f70162 0x37c33781c9132a) (w 0xbc0b88057005e 0x1b7400182a10d0a 0x19ba020c00707e2 0x5c402080570012))) (q (q (w 0xfc436e8685005e 0x962004c0070542 0x161441e86d708be 0x7400383f10012) (w 0x16a004c6990006 0xbe1ed82850f36 0xc9a020c2bb0f35 0x4642e84057855e)) (q (w 0xf6c44d8747022e 0xaf40174059866a 0xa82017c0b900b2 0x1fc4844059800e) (w 0xbc41a81bd0bee 0x2400180df066a 0x130a017c68500b2 0x226c1ab86370082)))) (q (q (q (w 0x5c40c085f707b6 0x37c1e98285005e 0x1a14001801d0012 0xbe02c87110cde) (w 0x12f403f84910399 0x11d419a8377106a 0x52c1bd84be8083 0x146c1938139055e)) (q (w 0x3d406b85530ab6 0x261400980bf0176 0x5c404980cb10ba 0x1dac3be85990082) (w 0x203c29e85410a0a 0xbc23186df04a6 0x1a1431a866f0e22 0x16400383a30dae))) (q (q (w 0x2600180090dba 0x13ca017c0070ca5 0x2634c80070012 0xf2c1e6809106d1) (w 0x16607e85fa8083 0x161402dc30f0011 0x27ea034c00704fe 0x14e2035c00700b6)) (q (w 0x117c07e853d117a 0x216c0d584e70ed6 0x161410a883d132a 0x1ac32980930bf2) (w 0xfc402d89b702e2 0x1c0348003003a 0x1c1a3406b8012 0x1ca203ac00900d6))))) (q (q (q (q (w 0x1a4017407d86ba 0x8544da402f80b6 0xc3c329407f9016 0x11d4020807c8117) (w 0x27ec05984e68083 0xaba03ec03f0156 0x10fc1b3855306f6 0x434009832101ea)) (q (w 0x1df40588985076e 0x14f405580cb0ed6 0x17e413d880f04a6 0x1fc03e83d113f6) (w 0xbc02081710126 0xc03a806b061e 0xe0348009000e 0x1c34f805b0be5))) (q (q (w 0x1b1c27540038006 0x13aa004c0c302f6 0xf44044402f82f6 0x1a622185aa80b7) (w 0xa4a035c4a70141 0x259203ac2110362 0x94c106849100d2 0x19ec45584fd00ca)) (q (w 0x117c31d40698062 0x2612b800880ff 0x1472044c13f07a9 0x2342048c1050206) (w 0x28204ec4750706 0xc841978017057e 0xee41db855305b2 0x219a00bc0b101ea)))) (q (q (q (w 0xc843f840a3893a 0xfbc11d84810162 0x2ae32b83f9032e 0xc8404583150e49) (w 0x2064284856106c6 0x22444e882e50bda 0x9cc018866f0206 0x9d43d7408b81be)) (q (w 0x2d64f286f88167 0xc3c05a845f0355 0x4cc0a382bb0206 0x91c28484f503e2) (w 0x22c0e4801d119e 0x26a05ac0b302e2 0x206413a859700b2 0x166059808b0126))) (q (q (w 0x15840f8826706c9 0x24c02c850909ea 0x16605a81710116 0x2d402c80910c5d) (w 0x95428740598166 0x31428c87e70bee 0x641dd81390162 0x24c42883650642)) (q (w 0x4342b085070a66 0x142427a81f10292 0x1b4c0e48247119e 0xfbc01683ba8033) (w 0xb7c23f847d0642 0x18dc25c8018805b 0x91c0f3801d0dba 0xec01683150392)))))) (q (q (q (q (q (w 0x7c4055818d0fe6 0x1424299858b09ea 0xb7c0e488cf0a0e 0x17dc29989ca8033) (w 0x2b40e285070dbe 0x2c401d885d062a 0x1f3420383490576 0x16416f80190096)) (q (w 0x660b8808b0392 0x11dc13a86430dad 0xfcc13a83f8805b 0x1a2a00cc019005a) (w 0x3fc069402d88ee 0xb7c3428059862a 0x6400e80df005a 0x55413a84348033))) (q (q (w 0x641f8882f1172 0x186c22c402d84e6 0xa7406686768117 0x23bc04581150fe6) (w 0xb416f82cd052e 0xb600c8475003a 0x2e402083f30165 0x661398019005a)) (q (w 0xb620c84250285 0x960128935091d 0x4ba020c3130b79 0x22e23a88350696) (w 0x1a3437f811b0505 0x9cc36c867503d2 0x24632b84610032 0x270204dc273124d)))) (q (q (q (w 0x72406182170206 0x1ebc34586f90d92 0x17d2055c5970cae 0x1b44362826101fe) (w 0x133c36f40b38392 0x162c18787e7128a 0x1cbc2b485070a66 0x24c05980c30646)) (q (w 0x11f44bb89b28167 0x137406c84910382 0x159c4d583ef1332 0x195c04980b30892) (w 0x24404d81c90156 0x26402340b38032 0x46c25185db0bee 0x1b1412486dd0dbe))) (q (q (w 0x5c40ba808b019a 0x26c05580df0166 0x24426c80190122 0x195c2308186808f) (w 0x19bc01b86728117 0x11c01c808a8123 0x71c41540398032 0x1424320853309ea)) (q (w 0x1c5418580a10a0e 0x1b141248685110a 0xe41f980370532 0x165c023808b0122) (w 0x9d400c82730cae 0xe613a86768033 0x742c282df00b1 0x11e06f803904ea))))) (q (q (q (q (w 0x16616080dd0261 0x1c04048c3930259 0x24c2d98261041a 0x33407f81710bfa) (w 0x19d40f4868d01aa 0x64139865708c2 0xe613a8039008e 0x3422c84b10e49)) (q (w 0x9d42a740478806 0x26610e827307e2 0x125c11d80090469 0x65c09b81350da2) (w 0x7c448c847d021a 0x162c27a866f0392 0x26cc28385090a66 0x5c420182290352))) (q (q (w 0xc4c10e80df04e6 0x9c1f7849f0d0a 0x9d418780470cae 0x105c10e82730132) (w 0x2600c8039044e 0x9d446683f90b09 0xe613a80090116 0x1b5c0df82ed129d)) (q (w 0x87413985970222 0x2413a84170446 0x108a004c0190072 0x1c041918019878e) (w 0xb201cc6cb0bfa 0x11843a6402d87e6 0x26613b80090c32 0x15d204dc38d0139)))) (q (q (q (w 0x9dc30940ab907a 0x18c414586be8167 0x2600480b2816b 0xc5416f801d01a5) (w 0x2e60b186568167 0x1c5a031c18d00c5 0x6340b740bf831a 0x3160c682848183)) (q (w 0x195a065c19f0cad 0x18432b40d38342 0x3563d3865680c3 0x227a013c18d004d) (w 0x63449f40d7831a 0x3760c6894281b3 0x7fa06fc18d07f1 0x6342a740e3831a))) (q (q (w 0x3fe4bc865681ef 0x195a081c95d0cad 0xe5432b410582f2 0x4460c68150821f) (w 0x195a08ac18d0869 0x63441941178f52 0x4760c687968237 0x195a098c18d0375)) (q (w 0x20f432b406580ca 0x4de0c68140826b 0x80a09cc18d07d1 0x6340a1413b831a) (w 0x5060f98656827f 0x22a0a1c18d0ad9 0x17c32b408b831a 0x5160c6829e80bf))))))) (q (q (q (q (q (q (w 0x195a016c18d0059 0x1fcc32b40ab8156 0x1a60348656828f 0x13220a4c7bf1289) (w 0x22035c41d00d6 0x174a004c099061e 0xba04cc21301e2 0x7c442e8013021a)) (q (w 0x84c084402f919e 0x1cbc3ad88d48213 0x1a5c0498774821b 0x92c4b6414b8c16) (w 0x84c0438722829b 0x53e274828e810f 0x184a0a8c09304c1 0x56e004800713da))) (q (q (w 0x51c02d415f819a 0x6a437b405b85be 0x541f280fb06fe 0x166c40741638c3a) (w 0xc8c0b1861f0292 0x7dc00a805b0c22 0xa1c2f4405b8c3a 0x182c02d80b3139a)) (q (w 0x1c30e87030c12 0x7dc0af815b0012 0x52618a803a80b7 0x1ba402dc9ed00b5) (w 0x244ac805a82b7 0x58e4ce805a82bf 0x17f403c80f10bb9 0x118410a81f701de)))) (q (q (q (w 0x25f40fb80cd002a 0x56c004800700b6 0x16c4de815f02c6 0x56e16f833e80f3) (w 0x14bc27d818f0e75 0x1a620afc2530a8e 0x1e418781638012 0x12440a6823482df)) (q (w 0x162439c847d032e 0x142c29e876b0a62 0x38c1f786dd0392 0x16c03c868502de) (w 0xddc1cd86de829b 0x149a0b9c21508ea 0x1c8c0af835f0b22 0x5cc00a86df0736))) (q (q (w 0x16c0e481f7042a 0x5bc342814d0dba 0xbea02dc079061e 0x16c004800713da) (w 0x1140b0811a80f3 0x4fa011c3f30046 0x7641528127084e 0x37c063817d067a)) (q (w 0x8c1f9846100f6 0x8e004800705f6 0x16c03c83f301c6 0x8c4f6407983ee) (w 0x1c02d82fb03ee 0x65c0fc40238012 0x71c3b58531046a 0x94c40786410a7a))))) (q (q (q (q (w 0x85434286df025e 0xbec4f683f302c6 0x16c0118009000e 0xda011c6dd00f2) (w 0xbec4f680230286 0x1e02d8009000e 0x1e12011c2b90029 0x1c422805b845a)) (q (w 0x1d603a81e080f3 0x1ae116806b0995 0x1042063c6210879 0x1074159834901a6) (w 0xb7c0a3803b015a 0x240fb8007018a 0x40c03c84c281a7 0x4242ed800701fe))) (q (q (w 0x72400486990492 0x5fc00340798d0a 0x1a6412481090bb6 0x37e34281c90012) (w 0x1b1403c83ef0046 0x1a1430981c901a6 0x7dc00480c50852 0x10340a983de8047)) (q (w 0x27b203cc41f081e 0x83a011c023133a 0x34e20b844912d6 0x104a011c0070046) (w 0x38e1ea858705fa 0x1314084c41d0149 0x1e407184a91412 0x3fc1a0407981f2)))) (q (q (q (w 0xf841d688610fca 0x9a03cc079089e 0x49408188690212 0x113c07c402780f2) (w 0x282071ca090fca 0x20b40a984a7106e 0x40e20f80f907fe 0x29407c805b02cd)) (q (w 0x4263ae80e307c2 0x8a08dc3090149 0x4b2081c0070206 0x42401181030552) (w 0x240fb8007004e 0x129c09640278046 0x8c01387ed0207 0x8e011811b000e))) (q (q (w 0x8c0038047036a 0xb7c060843c804f 0x101436d40c1803a 0x51c065803b0f9a) (w 0x117416f8459087a 0x3040038023004e 0x8c023802308ba 0x32c0474027800e)) (q (w 0x10f418381470076 0x8c3da802705ba 0xc1401187b50182 0x26bc3ac4027804e) (w 0xba047c61f0da2 0x184c42e81e9035a 0xfdc44c889d0422 0x13e427a82330a7a)))))) (q (q (q (q (q (w 0x8d429b85350a62 0x2434c808f04a6 0x5434281c90046 0x3b42df402f83ee) (w 0x227423581b309aa 0x8d4298853d0b46 0x1b7c03d869904a6 0xd043d581e3005e)) (q (w 0x198c07f813502ba 0x72401180070012 0x1b42017c0270d0a 0x1b1203dc61f0572) (w 0x1ec309808f821a 0x7dc00a84290d32 0x27b403dc3ef0392 0x8c004802f0183))) (q (q (w 0x45c01382d50d0a 0x10dc0608684805f 0x1c0048487005e 0xbe011845d004e) (w 0x30604d80cb0c35 0x30403d87b5086d 0x1a1416d80070012 0x27b40118027005e)) (q (w 0x1b2c42b8618804f 0xbe23086a10e02 0x9a03dc0090dd2 0x89421c4027933a) (w 0x30611688ab11ea 0x1b7c34c80870bb5 0x100c34280150182 0x8c0fb8009093e)))) (q (q (q (w 0x16a2013c007004e 0x94c04984d50016 0x1a1436986df0c26 0xec00a83bd02c6) (w 0x51c221848713da 0x7dc16f843d08a6 0x2e401180070852 0x37c309400b804e)) (q (w 0x23a05cc00b13da 0x184c0fb80150392 0x58c00580230dbe 0x26744f680b90d0a) (w 0x162448c86c48017 0x58c36f889d0a7a 0x69400a83ef0d0a 0x1134241849f0256))) (q (q (w 0x1c0fb800b008e 0x51a005c0270046 0xee401d80e9018a 0x9e00482df062a) (w 0x3ec24882d10bdd 0x83410985d31342 0x23e004867d000e 0x3841b380bd0001)) (q (w 0x13429e85050efa 0xdf42aa82930026 0x174c0d9801113fa 0x1dc07e80fb0b6e) (w 0x1a1c3148093011e 0x8c34980090cfa 0x5401386830646 0x7dc003800b0ae2))))) (q (q (q (q (w 0x25405b84f68003 0x1e541d284d5011a 0x1dac3ab85a503f6 0xc8c147853d0a7e) (w 0x2404c867c8023 0xb141be85d28027 0x16dc07882ad0052 0x3cc18087eb0a2a)) (q (w 0x2dc16a82eb08d2 0x16943ca83a509aa 0x150c24a81cb0eae 0x22a4008853d0a7e) (w 0x24bc2f78013051e 0x18240778061007e 0x1a4c34183230002 0x18a4343867d0d1a))) (q (q (w 0x5401184290012 0x1c00580270ae2 0x1640c1400183ee 0x5dc01a83bf0786) (w 0x182c0a5832304b6 0x2434d86a70d2e 0x15c400a80230852 0x7dc003800b004e)) (q (w 0xc442e440118392 0x1c04368861f00a6 0x12d421486490de2 0x1c00580270046) (w 0x4e000801103ee 0x5442ec80fb0be9 0x642f44029821a 0x18442e6832301f6)))) (q (q (q (w 0x4400980870052 0x2c0138571002a 0x40e481f7000e 0x46374800193da) (w 0x9c0118009005d 0x4400081f70016 0x3bc23080388027 0x400881c90026)) (q (w 0x9c2b880150046 0xc3c0fb80070016 0x35405040018016 0x940228489074e) (w 0x81c09a81050f56 0x26741f9888d036a 0x40fb80070456 0x2c0da80368017))) (q (q (w 0x7dc00383f30456 0x12740e7400b8002 0x105c0f5871d110a 0x1c00083f30016) (w 0x24280400183ee 0x27b43ce40078002 0x2e00080090006 0x1843ce85730d71)) (q (w 0x2234137809d0096 0x14f403a401187e2 0x1dac126824f0b16 0x72443a814f0a52) (w 0x14c18385c08027 0x12d4266868f0a26 0x72400580110f3a 0x18ec370800713f6)))))))) (q (q (q (q (q (q (w 0x177a00cc00108be 0x83400c821300d6 0x117c370863b0026 0x4400a84b5099a) (w 0x1c4fd81c90016 0x4e000879d03ee 0x24200cc9ed0db2 0x17c00e806d041a)) (q (w 0x1e7400980e70356 0x400583f1026a 0x2aa009c9ed0032 0x183a00cc01d00de) (w 0x144c00c845f052a 0x540a8810d09ce 0x1e74001801103b6 0x4c13d83f103ee))) (q (q (w 0x428089fb0392 0x44d889ed0012 0x2d40f684a48023 0x4400081f70c62) (w 0xadc17784868027 0x8e00089fa8033 0x4b2012c00109e5 0x30c2894027865e)) (q (w 0xee411c82ad0ef6 0xd5c06d879d0eba 0x41a014c74513da 0x11ec17980290622) (w 0x3e400a80a50242 0xddc1c48399073a 0x4c24d808113da 0x40fb80090016)))) (q (q (q (w 0x4e01280230022 0x1f410680a30259 0x15a014c00901f6 0x5c2a9855b06fa) (w 0x13c289877d01ea 0x1d2c1f1853d0176 0x170410989890a3e 0x117c03f85df117a)) (q (w 0xeda00bc27b04a6 0x87c28f80b1004e 0x3f41b680170bc2 0x9ec12983090012) (w 0x15c400a80670052 0x4c005879d03ee 0x440118025000e 0x61403e40178002))) (q (q (w 0x540338029002e 0x7dc004879d0ae2 0x4c00380250022 0x26c44f6800b0002) (w 0x2e18780078002 0x27b400480030c25 0x196a008c007061e 0x1c18780110002)) (q (w 0x1ac0ac83548023 0x47422a815702a6 0x105c207811112e2 0x252c106899e8027) (w 0x103c21c81330952 0x105c00d83f101fe 0x14b41b085d8802f 0x5434280170e1e))))) (q (q (q (q (w 0x69c4b7845502b2 0xb241068225070a 0x7d427e899f06ee 0x43c15684390952) (w 0x7dc1f88013081a 0x4420b801b0002 0x44000828d000e 0x247c0c540178016)) (q (w 0x206c1ad896508b6 0x2c41bb84fd00ca 0x13e42b1885d06ca 0x4cc04981f10a5a) (w 0xfc420682ad12a6 0x543428613082e 0x5c008800d093e 0x360fb8001000e))) (q (q (w 0x187c300809300e1 0x83411688aa8037 0x184c0a8814f0b96 0x1a140e4801b010e) (w 0x24182800d007e 0x4424f8015002e 0x360b181f7000e 0x5e08c811312a5)) (q (w 0x209c1cb80090215 0x44189800d025e 0x432d89ed000e 0x50406840018016) (w 0x1e32c82251412 0x263c005c0010cdd 0x464f68606801b 0x29400381030f25)))) (q (q (q (w 0xc41848665139a 0xc8c00486070006 0x210405980370cda 0x400680cd02e2) (w 0x97c1e381b8800f 0x19b401880070cf6 0x181c0598003006e 0x17b433280090cce)) (q (w 0x3406681711082 0x432989ed0002 0xc0084007931e 0xc44128068801b) (w 0x243338007001a 0x1e4c780010cca 0x184c0048003015e 0x1a001c0090006))) (q (q (w 0x433a800d88c2 0xe14080028023 0xf4003401b8016 0x600180010036) (w 0xe00380090189 0x2b41a4830d00c5 0x6e00e82df0076 0xb6c3c8838f017d)) (q (w 0x6e00d84870136 0x82a011c00d0db1 0x189c09e88a71002 0xb8c3d9807911c6) (w 0x3404f857503be 0xc02e80a501c6 0x3601180010612 0xc02e82df0291)))))) (q (q (q (w 0x3403d40258002 0xdc0118025000e 0x1d12006c023004a 0x8041558517034e) (w 0x126c47b8749108e 0x1c00689b08047 0xf5422b84c0801b 0x34c1f8895310de)) (q (w 0x105c41288a1034e 0x9e4bf8006804b 0x1c01280470cb5 0xa60008003001a) (w 0x176404285d70081 0x1a6436f89e904a6 0x127c0b883430d0a 0xc0068007004a))) (q (q (w 0x9601480090002 0x9c23181910d91 0x123424e812e804f 0x7400b81d50676) (w 0xd2c42f401780ba 0x2094011892b059a 0x24013849f082e 0x9409d8003002e)) (w 0x184c0068001000e 0xc00d061e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1523870),(5,15033909430),(7,657604719695413264),(8,16107651254),(9,9335174030110567612463),(10,14362787926),(12,16711868558),(13,626472924181611505198868357167),(14,1794187),(16,981902925864427635),(21,1080969473349263407),(22,8892389099953569284143),(25,9150666024530427109407),(33,136355616063504),(35,9298280541963752792179),(36,1139547609687883890),(45,1139547608614084761),(53,1139547608614109337),(55,131956093378672),(57,14429659278),(68,98967590592647),(69,131956025999407),(75,14429650968),(80,14228750536),(83,119311441690777),(84,9335133469124001595504),(99,104580791318307591615635538),(102,1843415),(105,139104932995307),(107,1121528813534773295),(108,1017922379651792943),(110,1017931725500629039),(114,19647110851797799667941390),(117,15906537672),(123,76171514199766513588027439),(124,136904298930380),(138,1017931725500907567),(140,124804368777350),(143,74962256072979098611605535),(145,9298275986130812846194),(148,16174973132),(151,1974484),(152,11806997150253881720879),(155,86869069389854),(156,1058464122146799663),(157,1121528814137917487),(162,1085496156211109903),(173,8670956120619963531379),(180,10603585566),(181,1017925679327887474),(182,1058470170803527819),(186,139104396075223),(190,8338910223695174844530),(191,16711868569),(211,1810649),(212,963870386419859479),(218,1135039063265132763),(219,465521978768795551508016021619),(232,102816485367922),(245,9187577556224219463794),(278,136903761952921),(283,616568194535689516738900328562),(287,1139539913039519931),(341,98968060395688),(357,15168250022),(363,1531950),(381,129203220398110),(402,1062978719844040904),(471,1139539913509339336),(491,9335110967620351402099),(494,9335174030110500823154),(504,15705333875),(505,15772442738),(509,8855148803294063091727),(513,1974477),(515,129207314366606),(570,1769687),(579,16711868620),(589,139104933027954),(590,136905641074802),(591,16712081623),(626,16174997657),(634,3449143),(638,136905574195416),(642,3383583),(645,96723400707168341942870071),(658,16980320444),(682,2398324453952106733582),(684,1058454775425720434),(688,3449175),(703,12765709898993713274909),(709,3416435),(713,128653464035358),(743,129205905178738),(754,1116976274834137143),(785,1666466567536140370),(787,1080962878159519856),(800,124259109585010),(805,131953946181686),(858,128655745876015),(861,1116998272919207993),(865,1085496717980688557),(904,1117015865776586809),(910,129208187142258),(912,1139544862318362829),(923,842271545871089778),(932,1139547609016713330),(953,1445686270402805782),(962,1139547609419391129),(966,3416411),(992,9150639008432972570679),(998,129207314727054),(1000,1139547609688113266),(1015,1139534962686836850),(1035,9298239962829606625341),(1039,1085496717980950733),(1042,139104932995288),(1043,1121528812863660146),(1044,1017933926604423282),(1047,15168364710),(1057,1139534963089514610),(1061,215421213946507966182945185807),(1090,132506923581645),(1094,16711958729),(1095,8043645190834743615543),(1105,1139539913106481325),(1109,136905372663992),(1111,1139539913509134509),(1116,15571108055),(1124,26296534905579585715617823),(1127,1288077325875011598),(1131,986399381619105906),(1146,136903694557337),(1148,12618090910408166268950),(1165,128655074705455),(1171,16174727222),(1172,12214730806),(1174,2398324453952576495638),(1192,15167774855),(1196,131954280759343),(1203,16174530590),(1214,131951998918686),(1219,16174809152),(1222,2398328957001978265617),(1231,136905574195384),(1234,1139528917520367730),(1236,138554572242991),(1240,16108044335),(1278,2398324453952576544793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xe00082810021 0x600582810001 0x1e4558237133d 0x6000830f0005) (w 0x594000400383a2 0x2e39b80008013 0x2006c0cf0001 0x9e400040118192)) (q (w 0x8e16b8000802f 0x2012c27d0001 0x9c40004027848a 0xbe11e80008053) (w 0x2018c23f0001 0x228c000403591ae 0xe64218000806f 0x201dc16d0001))) (q (q (w 0x1b0c000403d915e 0x1063258000807f 0x2022c0a90001 0xc4c2df4001836e) (w 0x64c0fe404b861e 0x13604182130aaa 0x13e01181451361 0x372029c9b10045)) (q (w 0x54039882f003e 0x39404180930bbe 0xa4231869f0f82 0x8c02780530026) (w 0x246c011859307e2 0x5a401140138046 0x41d8843c803f 0x189c004803708a2)))) (q (q (q (w 0x8b402d88f5008a 0xc4010400180de 0x8c00c84870036 0x6e4ac80228033) (w 0xc606980218052 0x31a000c3d70001 0x2401b8451077a 0xddc3c288f50c4e)) (q (w 0x4365832311f2 0x1584230804d0bc2 0x141c284878d09ea 0x540498023119e) (w 0x1ac10688c88003 0x66c0ca89fd0bc2 0x423083fb060e 0x6400a80d30062))) (q (q (w 0x600f80130046 0xcc06680290d31 0x7c009802302ea 0x261c01040098002) (w 0x8a010c0290033 0x8400f80010066 0x142c18786dc8063 0xde46785050a7a)) (q (w 0x10c10a87730a15 0xc401b80510336 0x2400a80930042 0x4c011801f0002) (w 0x24a423080228003 0x26a401140018002 0x1554183802a8013 0x8c0bf84870bc2))))) (q (q (q (q (w 0x15409840138d42 0x4415d88170602 0x6d4037815b0232 0x1b62008c2df003a) (w 0xc8c2bf85fd01f6 0x1342f080110d96 0x14143c684f50a7a 0x5446785070a12)) (q (w 0x1184350811f0026 0x8c4d880090046 0x178408086d88013 0x65435083fb13fa) (w 0x2401184610336 0x25a004c0290002 0x1a642f280e50106 0x11d424f8305014e))) (q (q (w 0x460048023019a 0xddc06b862309f9 0x132a009c32311f2 0x394106888f045a) (w 0x100c02380130d2e 0x162c0498023082e 0x233c28485610a0e 0x1a6438880e48027)) (q (w 0x4c0498023061e 0x40048011002a 0x44028804a8023 0x3a008c0090046) (w 0x101c15d8313001a 0x42006c01d0f9a 0x55408a400f8052 0x392008c82f1172)))) (q (q (q (w 0x4e231869f0f82 0x65434f87c11191 0x24c00984630336 0x3dc0088013802a) (w 0x4004802307e2 0x8a000c029001e 0x259a004c00112fa 0x104000c0090002)) (q (w 0x600b8001124e 0x2004c2e30075 0x3e43e84001804a 0x424d83dd0e42) (w 0xb2c04480d8801f 0x190401e83af0566 0x5c01183f30fde 0xaec2ac401f8002))) (q (q (w 0x2401e800b0556 0x41f9801f0072 0x8601789a4803f 0x8a015c01f00a5) (w 0x8429240318d6a 0xac23a8001025e 0x12401787488043 0xb341d081a70696)) (q (w 0x40108825001e 0x7c018400f8056 0x3940ca884a8057 0x5c011891b0046) (w 0x7c011802b026e 0x3c35d81a9002a 0x3e00080170042 0x26c400ac3f30369)))))) (q (q (q (q (w 0x86000800f0046 0x4010808b0045 0x118c18985c08043 0x127c003820d131a) (w 0x4011813b0616 0x6a4018830f026e 0x8c010813b093e 0x24b2003c001002e)) (q (w 0x8607281950336 0x3401a89510245 0x41f9801505be 0x5ac06c400d803a) (w 0x400b80230016 0xc0aa82aa8017 0xaec0be871d0b9e 0x2214001c00b000a))) (q (q (w 0x20c0724005807e 0x4e42ef8673028a 0x8c2318001002e 0x177c01086728017) (w 0x24002401d88c6 0x263400e83f3001a 0x118408f800b0352 0x1c35d800f0046)) (q (w 0x4dc0008019002e 0xa401280010046 0x20a40138640800b 0x400f8014800f) (w 0x207c01680a08017 0x41f980070046 0xc92003c0170016 0x7ac24e888d01d6)))) (q (q (w 0x6a005c00107e6 0xbec00580230066 0xa005c0170002 0xfc00888850012) (w 0x1c000802307e6 0x4a2001c0170016 0x4182822d104e 0x1e0018053000a)) (q (w 0x12004c00300a5 0x8c009800909ca 0x8c48d8003000e 0x401181370006) (w 0x148025002e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h48 h55 h59 h80 h95 h97 h103 h104 h115 h125
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2568861 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u95 Z1368 95),(R u98 (R u82 Z2586 82) 98),Z3960⟩,⟨Z513,(R u127 (R u95 Z1598 95) 127),(R (R Z2938 u59 59) u61 61),Z4054⟩,⟨(R u80 Z821 80),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3452,Z4164⟩,⟨(R u82 Z1107 82),Z2250,Z3821,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1430,Z2690,Z3981⟩,⟨Z558,(R u34 (R Z1729 u2 2) 34),Z2997,Z4075⟩,⟨(R u82 Z902 82),Z2064,Z3525,(R u82 Z902 82)⟩,⟨(R u95 Z1172 95),Z2271,Z3868,(R u95 Z1172 95)⟩⟩,⟨⟨(R u65 Z237 65),Z1478,(R (R Z2752 u119 119) u125 125),Z4010⟩,⟨Z633,(R u34 Z1801 34),Z3111,Z4122⟩,⟨(R u115 Z961 115),(R Z2115 u97 97),Z3616,(R u115 Z961 115)⟩,⟨Z1228,Z2336,Z3913,Z1228⟩⟩,⟨⟨(R u103 Z346 103),Z1533,(R u63 (R u55 Z2815 55) 63),Z4032⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u103 Z1893 103),(R (R Z3227 u125 125) u128 128),Z4143⟩,⟨Z1046,(R (R Z2191 u47 47) u59 59),Z3719,Z1046⟩,⟨Z1287,Z2369,Z3936,Z1287⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u95 Z1384 95),(R u115 Z2630 115),Z3965⟩,⟨Z524,Z1617,(R (R Z2959 u123 123) u125 125),Z4058⟩,⟨(R u80 Z827 80),(R u104 (R u103 Z2042 103) 104),Z3463,(R u80 Z827 80)⟩,⟨(R u82 Z1120 82),Z2255,Z3833,(R u82 Z1120 82)⟩⟩,⟨⟨Z148,Z1439,Z2700,Z3985⟩,⟨(R Z588 u16 16),(R u98 Z1739 98),Z3004,Z4081⟩,⟨(R u82 Z909 82),Z2091,Z3574,(R u82 Z909 82)⟩,⟨Z1191,(R (R Z2300 u47 47) u61 61),Z3879,Z1191⟩⟩,⟨⟨(R Z296 u66 66),(R Z1498 u125 125),Z2781,Z4015⟩,⟨Z654,(R u98 Z1827 98),(R (R Z3120 u123 123) u128 128),Z4128⟩,⟨(R u18 Z972 18),(R u34 Z2128 34),Z3620,(R u18 Z972 18)⟩,⟨Z1248,(R Z2355 u48 48),Z3917,Z1248⟩⟩,⟨⟨Z406,Z1541,(R u55 Z2860 55),Z4036⟩,⟨(R u95 (R u80 Z753 80) 95),(R u34 Z1910 34),Z3318,Z4147⟩,⟨Z1064,Z2200,Z3735,Z1064⟩,⟨(R u18 Z1305 18),Z2375,Z3940,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1399,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3971⟩,⟨Z530,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2965,Z4063⟩,⟨(R u18 (R u1 Z840 1) 18),(R u104 (R u103 Z2046 103) 104),Z3489,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u55 Z1133 55),Z2259,Z3841,(R u55 Z1133 55)⟩⟩,⟨⟨(R u1 Z207 1),Z1443,Z2732,Z3996⟩,⟨Z618,(R u103 Z1777 103),Z3016,Z4095⟩,⟨(R u82 (R Z916 u66 66) 82),Z2097,Z3589,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1200,Z2311,Z3899,Z1200⟩⟩,⟨⟨Z308,Z1503,Z2788,Z4020⟩,⟨Z664,(R u104 (R u98 Z1838 98) 104),(R (R Z3199 u61 61) u64 64),Z4132⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3644,(R u82 Z997 82)⟩,⟨Z1268,Z2359,Z3923,Z1268⟩⟩,⟨⟨(R u65 Z446 65),(R u127 (R u95 Z1583 95) 127),(R u104 Z2901 104),Z4043⟩,⟨(R u80 Z810 80),(R u98 Z1936 98),Z3327,Z4151⟩,⟨Z1076,(R (R Z2219 u111 111) u123 123),Z3745,Z1076⟩,⟨(R u82 Z1325 82),(R Z2511 u51 51),Z3946,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1413,(R u115 Z2679 115),Z3977⟩,⟨Z547,(R u34 (R u1 Z1663 1) 34),Z2991,(R Z4070 u48 48)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u104 Z2054 104),Z3500,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u55 Z1145 55),Z2266,Z3860,(R u55 Z1145 55)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1471 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z4004⟩,⟨Z628,(R u103 Z1790 103),Z3087,Z4117⟩,⟨(R Z940 u51 51),Z2106,Z3596,(R Z940 u51 51)⟩,⟨Z1215,(R (R Z2326 u111 111) u125 125),Z3903,Z1215⟩⟩,⟨⟨(R u103 Z341 103),Z1510,Z2802,Z4027⟩,⟨(R Z695 u16 16),(R u103 Z1880 103),Z3223,(R Z4137 u48 48)⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3670,(R u82 Z1009 82)⟩,⟨Z1282,Z2364,Z3930,Z1282⟩⟩,⟨⟨(R u65 Z452 65),(R u127 (R u95 Z1592 95) 127),Z2922,Z4048⟩,⟨(R u80 Z815 80),(R u98 Z1948 98),Z3337,Z4160⟩,⟨(R u18 Z1087 18),Z2227,Z3769,(R u18 Z1087 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3954,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1372 95),(R u98 (R u82 Z2587 82) 98),Z3962⟩,⟨Z518,(R u127 (R u95 Z1599 95) 127),Z2947,Z4055⟩,⟨(R u80 Z822 80),(R u104 (R u103 Z2039 103) 104),Z3456,Z4165⟩,⟨(R u82 Z1109 82),Z2252,Z3824,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1433,Z2691,Z3982⟩,⟨Z559,(R u98 Z1735 98),Z2998,Z4076⟩,⟨(R u82 Z903 82),Z2076,Z3547,(R u82 Z903 82)⟩,⟨(R Z1178 u119 119),Z2276,Z3873,(R Z1178 u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R u95 Z1484 95),Z2753,Z4012⟩,⟨Z634,(R u34 Z1813 34),Z3112,Z4123⟩,⟨(R u115 Z962 115),(R Z2116 u97 97),Z3617,(R u115 Z962 115)⟩,⟨Z1229,Z2337,Z3914,Z1229⟩⟩,⟨⟨Z347,Z1535,(R u63 (R u55 Z2821 55) 63),Z4033⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u103 Z1894 103),(R Z3228 u125 125),Z4144⟩,⟨Z1053,(R (R Z2193 u47 47) u59 59),Z3722,Z1053⟩,⟨Z1288,Z2370,Z3937,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1391 u123 123),(R u115 Z2636 115),Z3966⟩,⟨Z525,(R (R Z1627 u16 16) u31 31),(R (R Z2960 u123 123) u125 125),Z4060⟩,⟨(R u80 Z828 80),(R u104 (R u103 Z2043 103) 104),Z3465,(R u80 Z828 80)⟩,⟨(R u82 Z1121 82),Z2256,Z3835,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1440,(R u55 Z2704 55),Z3988⟩,⟨(R Z590 u16 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3010,Z4083⟩,⟨(R u82 Z910 82),Z2093,Z3575,(R u82 Z910 82)⟩,⟨Z1192,(R (R Z2302 u47 47) u61 61),Z3881,Z1192⟩⟩,⟨⟨Z300,Z1500,Z2782,Z4017⟩,⟨Z657,(R u98 Z1828 98),(R (R Z3122 u123 123) u128 128),Z4129⟩,⟨(R u18 Z974 18),(R u98 Z2145 98),Z3632,(R u18 Z974 18)⟩,⟨Z1251,Z2356,Z3918,Z1251⟩⟩,⟨⟨(R u1 Z411 1),Z1545,(R u55 Z2863 55),Z4039⟩,⟨(R u95 (R u80 Z756 80) 95),(R u34 Z1911 34),Z3319,Z4148⟩,⟨Z1065,Z2205,Z3737,Z1065⟩,⟨(R u82 Z1316 82),Z2377,Z3943,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1400,(R (R (R u115 Z2646 115) u119 119) u123 123),(R Z3972 u48 48)⟩,⟨Z531,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2966,Z4064⟩,⟨(R u82 (R u65 Z859 65) 82),(R u104 (R u103 Z2047 103) 104),Z3491,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u55 Z1136 55),Z2261,Z3849,(R u55 Z1136 55)⟩⟩,⟨⟨(R u1 Z211 1),Z1445,Z2736,Z3998⟩,⟨Z621,(R u115 (R u103 Z1778 103) 115),Z3017,Z4114⟩,⟨Z917,Z2100,Z3591,Z917⟩,⟨Z1202,(R (R Z2323 u111 111) u125 125),Z3900,Z1202⟩⟩,⟨⟨(R u103 Z330 103),Z1504,Z2789,Z4023⟩,⟨Z665,(R u98 Z1839 98),(R (R Z3200 u61 61) u64 64),(R Z4133 u48 48)⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),Z3651,(R u82 Z998 82)⟩,⟨Z1271,Z2361,Z3924,Z1271⟩⟩,⟨⟨(R u65 Z447 65),(R u127 (R u95 Z1586 95) 127),(R u104 Z2904 104),Z4045⟩,⟨(R u80 Z812 80),(R u98 Z1937 98),Z3328,Z4152⟩,⟨(R u18 Z1077 18),(R (R Z2221 u111 111) u123 123),Z3756,(R u18 Z1077 18)⟩,⟨(R u82 Z1329 82),(R u115 Z2525 115),Z3950,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1424,(R u115 Z2680 115),Z3978⟩,⟨Z548,(R u34 (R u1 Z1666 1) 34),Z2992,Z4071⟩,⟨(R u18 Z890 18),(R u104 Z2055 104),Z3505,(R u18 Z890 18)⟩,⟨(R u55 Z1148 55),Z2267,Z3861,(R u55 Z1148 55)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1473 u31 31) u61 61),(R Z2749 u119 119),Z4007⟩,⟨Z630,(R u115 (R u103 Z1791 103) 115),(R (R Z3093 u59 59) u64 64),Z4119⟩,⟨(R u115 Z950 115),Z2109,Z3613,(R u115 Z950 115)⟩,⟨Z1217,(R (R Z2328 u111 111) u125 125),Z3907,Z1217⟩⟩,⟨⟨(R u103 Z342 103),Z1514,Z2804,Z4029⟩,⟨(R u80 Z700 80),(R u103 Z1881 103),(R (R Z3224 u125 125) u128 128),(R Z4138 u48 48)⟩,⟨(R u82 Z1011 82),(R u98 Z2163 98),Z3706,(R u82 Z1011 82)⟩,⟨Z1283,Z2365,(R Z3931 u48 48),Z1283⟩⟩,⟨⟨Z455,(R u127 (R u95 Z1594 95) 127),(R (R Z2933 u59 59) u61 61),Z4049⟩,⟨(R u80 Z816 80),(R u98 Z1950 98),Z3339,Z4161⟩,⟨(R u18 Z1088 18),Z2231,Z3773,(R u18 Z1088 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3956,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1373 95),(R u115 Z2623 115),Z3963⟩,⟨Z519,(R u95 Z1600 95),Z2948,(R Z4056 u48 48)⟩,⟨(R u80 Z823 80),(R u104 (R u103 Z2040 103) 104),Z3460,Z4166⟩,⟨(R u82 Z1113 82),Z2253,Z3829,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1436,Z2692,Z3983⟩,⟨Z560,(R u98 Z1736 98),Z3001,Z4077⟩,⟨(R u82 Z906 82),Z2083,Z3559,(R u82 Z906 82)⟩,⟨Z1182,(R (R Z2297 u47 47) u61 61),Z3874,Z1182⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1485 95),Z2755,Z4013⟩,⟨Z651,(R Z1824 u40 40),(R (R Z3118 u123 123) u128 128),(R Z4124 u48 48)⟩,⟨(R u115 Z963 115),(R u34 Z2119 34),Z3618,(R u115 Z963 115)⟩,⟨Z1234,Z2338,Z3915,Z1234⟩⟩,⟨⟨(R u104 Z386 104),Z1536,(R u55 (R (R Z2829 u39 39) u51 51) 55),Z4034⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1898,(R Z3229 u128 128),Z4145⟩,⟨Z1058,(R (R Z2195 u47 47) u59 59),Z3724,Z1058⟩,⟨(R u18 Z1293 18),Z2371,Z3938,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1394,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3967⟩,⟨Z528,(R (R Z1628 u31 31) u64 64),(R (R Z2961 u123 123) u125 125),Z4061⟩,⟨(R u18 (R u1 Z833 1) 18),(R u104 (R u103 Z2044 103) 104),Z3467,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1129,Z2257,Z3837,Z1129⟩⟩,⟨⟨(R u1 Z195 1),Z1441,(R u55 Z2712 55),Z3991⟩,⟨(R u80 Z597 80),Z1746,Z3013,(R Z4085 u48 48)⟩,⟨(R u82 Z912 82),Z2094,Z3578,(R u82 Z912 82)⟩,⟨Z1197,Z2307,Z3895,Z1197⟩⟩,⟨⟨Z302,Z1501,Z2783,Z4018⟩,⟨Z659,(R u104 (R u98 Z1836 98) 104),Z3177,Z4130⟩,⟨(R u18 Z981 18),(R u98 Z2148 98),Z3635,(R u18 Z981 18)⟩,⟨Z1260,Z2357,Z3919,Z1260⟩⟩,⟨⟨(R u65 Z440 65),Z1546,(R (R Z2885 u40 40) u64 64),Z4040⟩,⟨(R u80 Z805 80),(R u34 Z1922 34),Z3324,Z4149⟩,⟨Z1069,Z2211,Z3739,Z1069⟩,⟨(R u82 Z1319 82),(R u104 (R u80 Z2476 80) 104),Z3944,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1401,Z2647,Z3974⟩,⟨Z532,(R u95 (R u80 Z1635 80) 95),Z2971,Z4068⟩,⟨(R u82 (R u65 Z862 65) 82),(R u104 Z2051 104),Z3493,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u55 Z1139 55),Z2262,Z3854,(R u55 Z1139 55)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1469 u31 31) u61 61),Z2745,(R Z3999 u48 48)⟩,⟨Z622,(R u115 Z1780 115),Z3071,(R Z4115 u48 48)⟩,⟨Z922,Z2102,Z3593,Z922⟩,⟨Z1205,(R Z2324 u111 111),Z3901,Z1205⟩⟩,⟨⟨(R u103 Z333 103),Z1508,Z2793,Z4024⟩,⟨Z670,Z1852,(R (R Z3201 u61 61) u64 64),(R Z4134 u48 48)⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3656,(R u82 Z1000 82)⟩,⟨Z1277,Z2362,Z3925,Z1277⟩⟩,⟨⟨(R u65 Z449 65),(R u127 (R u95 Z1588 95) 127),(R (R Z2907 u119 119) u128 128),Z4046⟩,⟨(R u80 Z813 80),(R u104 (R u98 Z1942 98) 104),Z3333,Z4158⟩,⟨(R u18 Z1081 18),(R (R Z2222 u111 111) u123 123),Z3763,(R u18 Z1081 18)⟩,⟨(R u82 Z1332 82),(R Z2539 u97 97),Z3951,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1427,(R u115 Z2681 115),Z3979⟩,⟨Z551,(R u34 (R u1 Z1668 1) 34),Z2994,Z4072⟩,⟨(R u18 (R Z900 u2 2) 18),(R u104 Z2056 104),Z3521,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u95 Z1166 95),Z2268,Z3864,(R u95 Z1166 95)⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1474 95),(R (R Z2750 u119 119) u125 125),Z4008⟩,⟨Z631,(R u115 Z1792 115),(R (R Z3094 u59 59) u64 64),Z4120⟩,⟨(R u115 Z952 115),(R Z2112 u97 97),Z3614,(R u115 Z952 115)⟩,⟨Z1223,Z2329,Z3908,Z1223⟩⟩,⟨⟨(R u103 Z344 103),Z1516,Z2805,Z4030⟩,⟨Z722,Z1886,(R (R Z3225 u125 125) u128 128),(R Z4139 u48 48)⟩,⟨Z1023,Z2170,Z3716,Z1023⟩,⟨Z1285,Z2367,Z3933,Z1285⟩⟩,⟨⟨Z486,(R u127 (R u95 Z1595 95) 127),(R (R Z2934 u59 59) u61 61),Z4050⟩,⟨(R u80 Z818 80),(R u104 (R u103 Z1985 103) 104),Z3341,Z4162⟩,⟨(R u18 Z1089 18),Z2232,Z3774,(R u18 Z1089 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3957,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u95 Z1378 95),(R u115 Z2624 115),Z3964⟩,⟨Z522,Z1606,Z2958,Z4057⟩,⟨(R u80 Z824 80),(R u104 (R u103 Z2041 103) 104),Z3462,Z4167⟩,⟨(R u82 Z1115 82),Z2254,Z3830,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1438,Z2699,Z3984⟩,⟨Z564,(R u98 Z1737 98),Z3003,Z4078⟩,⟨(R u82 Z907 82),Z2089,Z3572,(R u82 Z907 82)⟩,⟨Z1190,(R (R Z2299 u47 47) u61 61),Z3875,Z1190⟩⟩,⟨⟨Z262,(R u95 Z1487 95),Z2776,Z4014⟩,⟨Z653,(R u104 (R u98 Z1826 98) 104),(R (R Z3119 u123 123) u128 128),Z4125⟩,⟨Z964,(R u34 Z2125 34),Z3619,Z964⟩,⟨Z1235,Z2339,Z3916,Z1235⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z1539,Z2859,Z4035⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1903 u97 97),Z3317,Z4146⟩,⟨Z1059,(R (R Z2196 u47 47) u59 59),Z3733,Z1059⟩,⟨(R u18 Z1303 18),Z2374,Z3939,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1395,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3970⟩,⟨Z529,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2964 u123 123) u125 125),Z4062⟩,⟨(R u18 (R u1 Z836 1) 18),(R u104 (R u103 Z2045 103) 104),Z3488,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1130,Z2258,Z3840,Z1130⟩⟩,⟨⟨(R u1 Z200 1),Z1442,(R u55 Z2716 55),Z3995⟩,⟨Z615,(R (R Z1769 u39 39) u51 51),Z3015,Z4093⟩,⟨(R u82 Z914 82),Z2096,Z3579,(R u82 Z914 82)⟩,⟨Z1199,Z2309,Z3896,Z1199⟩⟩,⟨⟨Z305,Z1502,Z2787,Z4019⟩,⟨Z663,(R u104 (R u98 Z1837 98) 104),Z3196,Z4131⟩,⟨(R u18 Z982 18),(R u98 Z2151 98),Z3639,(R u18 Z982 18)⟩,⟨Z1265,Z2358,Z3922,Z1265⟩⟩,⟨⟨(R u65 Z443 65),Z1547,(R u104 Z2897 104),(R Z4041 u48 48)⟩,⟨(R u80 Z807 80),(R u104 (R u98 Z1932 98) 104),Z3325,Z4150⟩,⟨Z1070,(R (R Z2217 u111 111) u123 123),Z3741,Z1070⟩,⟨(R u82 Z1323 82),Z2488,Z3945,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1404,(R u115 Z2678 115),Z3976⟩,⟨Z542,(R u95 (R u80 Z1638 80) 95),Z2972,Z4069⟩,⟨(R u82 (R u65 Z864 65) 82),(R u104 Z2052 104),Z3496,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u55 Z1142 55),Z2265,Z3858,(R u55 Z1142 55)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1470 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),(R Z4000 u48 48)⟩,⟨Z627,(R u115 (R u103 Z1789 103) 115),Z3085,Z4116⟩,⟨Z934,Z2103,Z3595,Z934⟩,⟨Z1212,(R (R Z2325 u111 111) u125 125),Z3902,Z1212⟩⟩,⟨⟨(R u103 Z336 103),Z1509,Z2794,(R Z4025 u48 48)⟩,⟨Z671,(R Z1875 u39 39),Z3221,(R Z4136 u48 48)⟩,⟨(R u82 Z1007 82),(R u98 Z2158 98),Z3661,(R u82 Z1007 82)⟩,⟨Z1280,Z2363,Z3929,Z1280⟩⟩,⟨⟨(R u65 Z450 65),(R u127 (R u95 Z1589 95) 127),Z2912,Z4047⟩,⟨(R u80 Z814 80),(R u104 (R u98 Z1943 98) 104),Z3335,Z4159⟩,⟨(R u18 Z1082 18),Z2223,Z3765,(R u18 Z1082 18)⟩,⟨Z1341,(R u34 (R u18 Z2551 18) 34),(R Z3952 u48 48),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1429,(R u115 Z2682 115),Z3980⟩,⟨Z554,(R u34 (R u1 Z1669 1) 34),Z2995,Z4074⟩,⟨(R u82 Z901 82),(R u104 Z2063 104),Z3524,(R u82 Z901 82)⟩,⟨(R u95 Z1169 95),Z2269,Z3866,(R u95 Z1169 95)⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1476 95),(R Z2751 u125 125),Z4009⟩,⟨Z632,Z1799,(R (R Z3096 u59 59) u64 64),Z4121⟩,⟨(R u115 Z953 115),(R Z2114 u97 97),Z3615,(R u115 Z953 115)⟩,⟨Z1226,Z2335,(R Z3909 u48 48),Z1226⟩⟩,⟨⟨(R u103 Z345 103),Z1532,(R u63 (R u55 Z2808 55) 63),Z4031⟩,⟨Z724,(R u103 Z1892 103),(R (R Z3226 u125 125) u128 128),(R Z4140 u48 48)⟩,⟨Z1038,Z2174,Z3718,Z1038⟩,⟨Z1286,Z2368,Z3935,Z1286⟩⟩,⟨⟨Z512,(R u127 (R u95 Z1597 95) 127),(R (R Z2935 u59 59) u61 61),Z4051⟩,⟨(R u80 Z819 80),(R u104 (R u103 Z1991 103) 104),Z3439,Z4163⟩,⟨(R u82 Z1103 82),Z2233,Z3816,(R u82 Z1103 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3958,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
