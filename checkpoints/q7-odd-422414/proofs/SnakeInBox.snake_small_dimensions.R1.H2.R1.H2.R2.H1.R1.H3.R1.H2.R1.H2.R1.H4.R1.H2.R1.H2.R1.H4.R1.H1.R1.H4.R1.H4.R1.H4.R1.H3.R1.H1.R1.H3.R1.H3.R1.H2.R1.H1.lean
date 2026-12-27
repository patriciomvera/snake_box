import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2386616 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408231) (lf 155655) (lf 155655)) (lf 12416589993) (lf 14027399305) (lf 1612345848116068390)) (node (node (lf 1140973575) (lf 119856968712216) (lf 1140973575) (lf 1140973575)) (lf 26941189333009) (lf 53331750412361) (lf 132507057856721)) (node (node (lf 954862087250813074) (lf 128657491050586) (lf 954862087250813074) (lf 954862087250813074)) (lf 1499191) (lf 14832804051) (lf 8658034801)) (node (lf 14832345237) (lf 4362575917) (lf 12765570287955625000986) (lf 3178809))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (lf 129204227498123) (lf 120410282221707) (lf 13282196222757367775272)) (node (node (lf 113811198697607) (lf 131951865233436) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 132505178595529) (lf 1666395090623021106)) (node (node (lf 100615582834835) (lf 136355146301546) (lf 100615582834835) (lf 100615582834835)) (lf 101167352037526) (lf 12617996332616565440534) (lf 3514795)) (node (lf 12953264273) (lf 1441222253865271344) (lf 53332555767837) (lf 3547567))) (node (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (lf 11611234445) (lf 14027432139) (lf 1630362445917470794)) (node (node (lf 11879456909) (lf 128655075131446) (lf 11879456909) (lf 11879456909)) (lf 3691421747) (lf 8855446076609772716176) (lf 136905641320661)) (node (lf 10330573028832560988180) (lf 66524816023593) (lf 48934106505241) (lf 3440927)) (node (lf 30239724216359) (lf 47834057990151) (lf 6510338135) (lf 3440975))) (node (node (node (lf 7453250302387237781643) (lf 100065222246416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360112928808026126) (lf 12322848423588720623686) (lf 1639371844329504812)) (node (node (lf 14161207443) (lf 123159127523406) (lf 14161207443) (lf 14161207443)) (lf 3825639475) (lf 133605361377491) (lf 13872528070709319761976)) (node (lf 221195) (lf 136902151184537) (lf 136903762043033) (lf 3408175)) (node (lf 127005875298439) (lf 1035941177416278150) (lf 15101272273) (lf 3440987)))) (node (node (node (node (lf 1204363) (lf 3539303) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 1663051) (lf 128108608413863)) (node (node (lf 3154239499) (lf 131951596797976) (lf 3154239499) (lf 3154239499)) (lf 62125695688721) (lf 62127843434513) (lf 132506990739664)) (node (node (lf 1677910035) (lf 126458870415456) (lf 1677910035) (lf 1677910035)) (lf 1396146674501828646) (lf 16443449557) (lf 8657969217)) (node (lf 157231907782670) (lf 11658630518499183001628) (lf 14832853203) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3539313) (lf 13355835527) (lf 13355835527)) (lf 128654404575370) (lf 129206509461643) (lf 132506789404841)) (node (node (lf 927837190414786694) (lf 100067235512366) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030849681) (lf 132505178595473) (lf 134706483716307)) (node (node (lf 118209782161559) (lf 1966192) (lf 118209782161559) (lf 118209782161559)) (lf 31339772813337) (lf 118211661586583) (lf 3391755)) (node (lf 105563586494608) (lf 106115490054320) (lf 123709890978005) (lf 3260741))) (node (node (node (lf 2885902347) (lf 3219847) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 14832771277) (lf 15906726115)) (node (node (lf 14027202705) (lf 113262583201856) (lf 14027202705) (lf 14027202705)) (lf 3691405331) (lf 63228026200147) (lf 134706416484532)) (node (lf 14563877015) (lf 94300641436780481642561560) (lf 66526963769417) (lf 3178789)) (node (lf 56628003266567) (lf 12027736546106405347334) (lf 6376087631) (lf 3342673))) (node (node (node (lf 42333143965709) (lf 119856431841296) (lf 42333143965709) (lf 42333143965709)) (lf 96218744414351) (lf 114912858300615) (lf 131957302050988)) (node (node (lf 7748434236364146507923) (lf 136353267253326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852204085) (lf 1089988771796639890) (lf 136904835801273)) (node (lf 120407060603019) (lf 9150449853405299277976) (lf 136904298930377) (lf 3522863)) (node (lf 1035927981531652230) (lf 5973286983) (lf 194620672491619) (lf 3244381)))) (node (node (node (node (lf 1543626759) (lf 3441003) (lf 1543626759) (lf 1543626759)) (lf 58827026571307) (lf 50033081278475) (lf 127558852591782)) (node (node (lf 5301985295) (lf 100066027552796) (lf 5301985295) (lf 5301985295)) (lf 62126769446953) (lf 53331750363153) (lf 132506722107568)) (node (node (lf 47832447000599) (lf 136354475212896) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957927) (lf 16443416725) (lf 3195139)) (node (lf 157236471185422) (lf 105565801316508) (lf 14698504347) (lf 3522875))) (node (node (node (lf 7305658333200028598407) (lf 3539315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009387) (lf 1053962173398212746) (lf 136905372803241)) (node (node (lf 44531361882121) (lf 136351119769646) (lf 44531361882121) (lf 44531361882121)) (lf 106114751733905) (lf 132506252353737) (lf 16309182643)) (node (lf 963853893275631750) (lf 66524816023607) (lf 118761685827734) (lf 3211543)) (node (lf 123158188458128) (lf 1745101) (lf 121510733389981) (lf 3211591))) (node (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 14832738445) (lf 15772442827)) (node (node (lf 1812127763) (lf 126456722931776) (lf 1812127763) (lf 1812127763)) (lf 100617462112403) (lf 63227757748243) (lf 66528306077785)) (node (lf 14564139161) (lf 106115288719529) (lf 123709622509781) (lf 3309861)) (node (lf 10847144912192706764806) (lf 127008023060679) (lf 778319) (lf 3408215))) (node (node (node (lf 95118293049483) (lf 131951059927056) (lf 95118293049483) (lf 95118293049483)) (lf 96768768688270) (lf 114363102478534) (lf 1974385)) (node (node (lf 46731190542357) (lf 126458199326806) (lf 46731190542357) (lf 46731190542357)) (lf 12148170901) (lf 5973385299) (lf 1121530463204868280)) (node (lf 119857170497674) (lf 3422904347) (lf 8265118743802991411352) (lf 3277107)) (node (lf 7046766631) (lf 7047159881) (lf 15705358563) (lf 3440993)))) (node (node (node (node (lf 4764917767) (lf 3244397) (lf 4764917767) (lf 4764917767)) (lf 7181000715) (lf 12175328519691929477130) (lf 62129454243881)) (node (node (lf 96216999387271) (lf 119857237147676) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783085) (lf 123709085573325) (lf 63228563054643)) (node (node (lf 5838659591) (lf 133056342933606) (lf 5838659591) (lf 5838659591)) (lf 828762948696850582) (lf 48934106488855) (lf 3326211)) (node (lf 15100780697) (lf 35738222010417) (lf 53332555817037) (lf 3375425))) (node (node (node (lf 84122371432583) (lf 3309941) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 7315497035) (lf 1117020816129196200)) (node (node (lf 9731956873) (lf 117659958689846) (lf 9731956873) (lf 9731956873)) (lf 7084346957107568115856) (lf 8265082710607389065360) (lf 66528306159701)) (node (lf 1253401) (lf 35737953542169) (lf 48934106603545) (lf 3391773)) (node (lf 1482921) (lf 56630151028807) (lf 1008927827197329564) (lf 3293515))) (node (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (lf 25841409253391) (lf 44535523139655) (lf 1941613)) (node (node (lf 12013707411) (lf 136352327729216) (lf 12013707411) (lf 12013707411)) (lf 100067639189650) (lf 120410953392339) (lf 13872528070710125199448)) (node (lf 6107144219) (lf 136901614297241) (lf 136904298930391) (lf 3309863)) (node (lf 127005875314855) (lf 127007486173319) (lf 12987084341976450695248) (lf 3539287))) (node (node (node (lf 918828892453707914) (lf 100065759117336) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416622125) (lf 113813011087502) (lf 13577380161132188991568)) (node (node (lf 117108525703317) (lf 136353804124246) (lf 117108525703317) (lf 117108525703317)) (lf 16443187381) (lf 6241853525) (lf 1925339)) (node (lf 10478020865789331144716) (lf 172627352436762) (lf 51133398278171) (lf 3424567)) (node (lf 11879653543) (lf 15638012103) (lf 57731273252903) (lf 3162467))))) (node (node (node (node (node (lf 141838208024582) (lf 3424615) (lf 141838208024582) (lf 141838208024582)) (lf 11879653513) (lf 15638143177) (lf 1612345298024710182)) (node (node (lf 3154255887) (lf 123155503644696) (lf 3154255887) (lf 3154255887)) (lf 62125695688745) (lf 44535523123217) (lf 132507057856689)) (node (node (lf 954862087519248530) (lf 131956025983066) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772796967) (lf 16443416787) (lf 8658034785)) (node (lf 12684861581) (lf 4362575901) (lf 12765570287955624935450) (lf 3211577))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (lf 129204361715851) (lf 129206375243915) (lf 13282196226605859799080)) (node (node (lf 783705509597364358) (lf 133051376877596) (lf 783705509597364358) (lf 783705509597364358)) (lf 132503030849705) (lf 114912858284177) (lf 16443662563)) (node (node (lf 118207768879251) (lf 1917034) (lf 118207768879251) (lf 118207768879251)) (lf 100617260679318) (lf 119311441748167) (lf 3547567)) (node (lf 15100747921) (lf 12953559225) (lf 53332555702301) (lf 3178821))) (node (node (node (lf 1812062219) (lf 3449251) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 14832738507) (lf 1630362445917470762)) (node (node (lf 14026940557) (lf 131953610063926) (lf 14026940557) (lf 14026940557)) (lf 3557187603) (lf 1728595) (lf 136905641320629)) (node (lf 10330573028832560988168) (lf 66524816023577) (lf 66526426882073) (lf 3473695)) (node (lf 56628003282983) (lf 56630151012359) (lf 6510338127) (lf 3457359))) (node (node (node (lf 1155085) (lf 105562780467216) (lf 1155085) (lf 1155085)) (lf 97318524510375) (lf 12322848423588720623630) (lf 132507057873101)) (node (node (lf 12013756563) (lf 126457662455886) (lf 12013756563) (lf 12013756563)) (lf 4094074931) (lf 120410953375891) (lf 136905641238745)) (node (lf 6107127819) (lf 136901614182553) (lf 136904298930389) (lf 3440943)) (node (lf 819750800968704134) (lf 1035945575462789254) (lf 123709823844560) (lf 3473755)))) (node (node (node (node (lf 9799024774) (lf 3211625) (lf 9799024774) (lf 9799024774)) (lf 15637749897) (lf 50033081294923) (lf 127008828350631)) (node (node (lf 5301723147) (lf 133051108442136) (lf 5301723147) (lf 5301723147)) (lf 35737416605713) (lf 62128917192781) (lf 132506990739632)) (node (node (lf 1677910023) (lf 128657893703776) (lf 1677910023) (lf 1677910023)) (lf 1396146674501828630) (lf 14564368533) (lf 8657838145)) (node (lf 1288081172219478030) (lf 106115557138589) (lf 14832853195) (lf 3440955))) (node (node (node (lf 11208417415) (lf 3391859) (lf 11208417415) (lf 11208417415)) (lf 128654538793098) (lf 981897982156300426) (lf 136904835915977)) (node (node (lf 1187857) (lf 105564793733166) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 132506252353741) (lf 134706483585203)) (node (node (lf 118209782145171) (lf 1982578) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136309) (lf 118761685926086) (lf 3162383)) (node (lf 123155772539024) (lf 178126521466952) (lf 123709890977997) (lf 3293509))) (node (node (node (lf 5033385995) (lf 3416479) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 15906513101) (lf 15906726091)) (node (node (lf 7674638247921714299016) (lf 117660629778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7717969971) (lf 63227623530515) (lf 136355885252788)) (node (lf 12416393365) (lf 106115288719541) (lf 53332287234073) (lf 3195173)) (node (lf 56628540137479) (lf 12027736550504451858438) (lf 778331) (lf 3162451))) (node (node (node (lf 86321394720907) (lf 123154966773776) (lf 86321394720907) (lf 86321394720907)) (lf 792729753094504590) (lf 114912858300559) (lf 1080994218401956012)) (node (node (lf 1220629) (lf 1687630) (lf 1220629) (lf 1220629)) (lf 7852236853) (lf 1089990970819895442) (lf 136905574121688)) (node (lf 85772310036618) (lf 4094058539) (lf 123709622395033) (lf 3178801)) (node (lf 3288670247) (lf 7047028807) (lf 194621209362531) (lf 3342685)))) (node (node (node (node (lf 2617368583) (lf 3457387) (lf 2617368583) (lf 2617368583)) (lf 7181017131) (lf 58829979607051) (lf 127008761233574)) (node (node (lf 81605370723237347941498886) (lf 105563585773596) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62126769446929) (lf 62127843385361) (lf 1990771)) (node (node (lf 3691175955) (lf 1835104) (lf 3691175955) (lf 3691175955)) (lf 101717107957911) (lf 9003002018649834406036) (lf 3227907)) (node (lf 1288081172219478030) (lf 105565801250972) (lf 990912328639266970) (lf 3178813))) (node (node (node (lf 13745036271623) (lf 3178869) (lf 13745036271623) (lf 13745036271623)) (lf 3020251149) (lf 1679437) (lf 132506789159081)) (node (node (lf 10035244958226898321416) (lf 1425454) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 132504104607913) (lf 123709085524113) (lf 133605898215603)) (node (lf 963870386017198226) (lf 31339772715033) (lf 118211594469526) (lf 3375385)) (node (lf 434217) (lf 14228750536) (lf 123709890928797) (lf 3293511))) (node (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (lf 26941189349415) (lf 15906480269) (lf 15772442795)) (node (node (lf 3422740499) (lf 128655746220096) (lf 3422740499) (lf 3422740499)) (lf 133602945179827) (lf 63228026183699) (lf 70926621024345)) (node (lf 7969822186296669536392) (lf 106115288719513) (lf 136903762043093) (lf 3326245)) (node (lf 100617059377319) (lf 118210990497927) (lf 1843297) (lf 3424599))) (node (node (node (lf 112711552835723) (lf 136349106503696) (lf 112711552835723) (lf 112711552835723)) (lf 96768768655502) (lf 936862535504150670) (lf 62129722695729)) (node (node (lf 117108257235091) (lf 128657222615126) (lf 117108257235091) (lf 117108257235091)) (lf 16443154611) (lf 6241820755) (lf 136904768684216)) (node (lf 1286173) (lf 1414163271698956314) (lf 9150562459341049888920) (lf 3309875)) (node (lf 3825606697) (lf 5973286921) (lf 16242229475) (lf 3490145)))) (node (node (node (node (lf 4765048839) (lf 3309933) (lf 4765048839) (lf 4765048839)) (lf 10994736874783114616842) (lf 120410416455883) (lf 66527500755017)) (node (node (lf 113809185431687) (lf 123155772080156) (lf 113809185431687) (lf 113809185431687)) (lf 97318524526737) (lf 132505178595533) (lf 1666395641519816786)) (node (node (lf 5838921751) (lf 136354877866086) (lf 5838921751) (lf 5838921751)) (lf 101167352135846) (lf 12617996333166656897094) (lf 3350935)) (node (lf 12953297041) (lf 1441187618913452080) (lf 53332555816989) (lf 3440961))) (node (node (node (lf 756688309946753158) (lf 3342709) (lf 756688309946753158) (lf 756688309946753158)) (lf 7315365933) (lf 6241787981) (lf 1117024664621220008)) (node (node (lf 114908697059465) (lf 119858981978166) (lf 114908697059465) (lf 114908697059465)) (lf 8855234388183685070992) (lf 8855378520966094717072) (lf 66528306159669)) (node (lf 48929945346069) (lf 66524816023605) (lf 53332287348809) (lf 3522845)) (node (lf 1482925) (lf 43435608825863) (lf 1008927827197264028) (lf 3342667))) (node (node (node (lf 11476885643) (lf 83572547584016) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417126) (lf 44535523139599) (lf 62129722712141)) (node (node (lf 14161191059) (lf 1572928) (lf 14161191059) (lf 14161191059)) (lf 133053122248883) (lf 133605092925651) (lf 13872528070710125199416)) (node (lf 6107144219) (lf 136902151184565) (lf 123709622509721) (lf 3244331)) (node (lf 100617059360903) (lf 127008023044231) (lf 12987084341976450662480) (lf 3211609))) (node (node (node (lf 918828892453732493) (lf 105563317338136) (lf 918828892453732493) (lf 918828892453732493)) (lf 26941189365777) (lf 1712209) (lf 13577380161132188991536)) (node (node (lf 117110136316053) (lf 1753174) (lf 117110136316053) (lf 117110136316053)) (lf 16443220149) (lf 7852466261) (lf 16242262234)) (node (lf 10478164998020038606868) (lf 172626681348122) (lf 51133398212635) (lf 3473719)) (node (lf 12416524455) (lf 13490512009) (lf 56631493189671) (lf 3309923))))) (node (node (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 15638012041) (lf 128108608643271)) (node (node (lf 5301739535) (lf 126454038577176) (lf 5301739535) (lf 5301739535)) (lf 35737416622097) (lf 62128917192783) (lf 132507057660081)) (node (node (lf 954862087519273109) (lf 136354072559706) (lf 954862087519273109) (lf 954862087519273109)) (lf 31339772796951) (lf 14295916693) (lf 8658034753)) (node (lf 8117414155484147122316) (lf 4094074909) (lf 12765570287405265141786) (lf 3309881))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (lf 95669055742090) (lf 129207314800843) (lf 136905372803303)) (node (node (lf 927820697673220230) (lf 136349911810076) (lf 927820697673220230) (lf 927820697673220230)) (lf 106114751783057) (lf 132506252353743) (lf 16443662547)) (node (node (lf 100615582834823) (lf 133057014022256) (lf 100615582834823) (lf 100615582834823)) (lf 1515577) (lf 119311441748119) (lf 3383707)) (node (lf 15101075609) (lf 12953559217) (lf 12839352759550854397980) (lf 3195205))) (node (node (node (lf 2885804043) (lf 3539321) (lf 2885804043) (lf 2885804043)) (lf 12685025453) (lf 15906480331) (lf 1630362445917274154)) (node (node (lf 114910844559501) (lf 136351656640566) (lf 114910844559501) (lf 114910844559501)) (lf 7717953587) (lf 50033618231379) (lf 136905641074869)) (node (lf 10268893321) (lf 66524279021593) (lf 66526963769429) (lf 3490079)) (node (lf 56628540153895) (lf 56630687883271) (lf 794719) (lf 3490127))) (node (node (node (lf 15944059559947) (lf 113259361976336) (lf 15944059559947) (lf 15944059559947)) (lf 97318524510351) (lf 12322848423588720590862) (lf 132507057873069)) (node (node (lf 14161240211) (lf 128656685744206) (lf 14161240211) (lf 14161240211)) (lf 7852171315) (lf 133605092909203) (lf 136905641238713)) (node (lf 745499) (lf 7084382990303170461848) (lf 123709622493337) (lf 3457327)) (node (lf 1035923583082487942) (lf 1646665) (lf 1859683) (lf 3490139)))) (node (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 58829174317131) (lf 127558852821190)) (node (node (lf 3154239495) (lf 136349643374616) (lf 3154239495) (lf 3154239495)) (lf 62126769446957) (lf 62127843418129) (lf 1085497268139327664)) (node (node (lf 3691192343) (lf 131956428636256) (lf 3691192343) (lf 3691192343)) (lf 1396146674501730326) (lf 16443482325) (lf 3162371)) (node (lf 157236471218198) (lf 106115557073053) (lf 14832853147) (lf 3473723))) (node (node (node (lf 13355901063) (lf 3424627) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 1053955576194228362) (lf 136904835915945)) (node (node (lf 44531361898505) (lf 123156980039726) (lf 44531361898505) (lf 44531361898505)) (lf 132504104607917) (lf 123709085556881) (lf 16309313747)) (node (node (lf 118209782145159) (lf 2031736) (lf 118209782145159) (lf 118209782145159)) (lf 35737953558569) (lf 118761685926038) (lf 3244303)) (node (lf 123158188490904) (lf 1679561) (lf 123709890977949) (lf 3342661))) (node (node (node (lf 80396297311661228071944203) (lf 3359103) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 15906218125) (lf 14027432077) (lf 15906726059)) (node (node (lf 1204243) (lf 119859653066816) (lf 1204243) (lf 1204243)) (lf 7717937171) (lf 63228026216531) (lf 2039929)) (node (lf 119309428007061) (lf 101717107974297) (lf 66526963769369) (lf 3227941)) (node (lf 10846928735012546469894) (lf 118211393167559) (lf 6376054863) (lf 3277139))) (node (node (node (lf 95117487743115) (lf 126453501706256) (lf 95117487743115) (lf 95117487743115)) (lf 96768768688294) (lf 114912858267791) (lf 130307833036972)) (node (node (lf 15944596496403) (lf 119861129461846) (lf 15944596496403) (lf 15944596496403)) (lf 12416622771) (lf 1089990970954113170) (lf 136905574121656)) (node (lf 119857237680274) (lf 4094058523) (lf 136904298930329) (lf 3211569)) (node (lf 3825541159) (lf 5973352521) (lf 194621209395299) (lf 3318163)))) (node (node (node (node (lf 4764852231) (lf 3539307) (lf 4764852231) (lf 4764852231)) (lf 3154468875) (lf 12175256455500821782538) (lf 1908841)) (node (node (lf 96216999387275) (lf 113260167282716) (lf 96216999387275) (lf 96216999387275)) (lf 91882494582086001678942224) (lf 62128917192721) (lf 64329148555347)) (node (node (lf 5838659603) (lf 128658296356966) (lf 5838659603) (lf 5838659603)) (lf 101717107859607) (lf 1761367) (lf 3260675)) (node (lf 10537345169) (lf 103915929829532) (lf 1810525) (lf 3309885))) (node (node (node (lf 22541666230281) (lf 3228021) (lf 22541666230281) (lf 22541666230281)) (lf 7315234859) (lf 5436448843) (lf 1117024664621465768)) (node (node (lf 10035389090457605750796) (lf 105565330604086) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030800529) (lf 132505178546321) (lf 1099011914909499570)) (node (lf 963870386017198214) (lf 66524279136297) (lf 1777753) (lf 3424537)) (node (lf 160532187676712) (lf 1630279) (lf 123709890863261) (lf 3342663))) (node (node (node (lf 10403045515) (lf 3473791) (lf 10403045515) (lf 10403045515)) (lf 26941189349391) (lf 8707854109071898132620) (lf 15772246187)) (node (node (lf 5570224147) (lf 131954281152576) (lf 5570224147) (lf 5570224147)) (lf 133602810945683) (lf 12470404365078758055954) (lf 70926621024313)) (node (lf 1269787) (lf 136902151184567) (lf 119311441764505) (lf 3162407)) (node (lf 127005338443943) (lf 127008023109831) (lf 53332555800657) (lf 3473751))) (node (node (node (lf 774704907479523466) (lf 1179664) (lf 774704907479523466) (lf 774704907479523466)) (lf 96218677297294) (lf 114363102478478) (lf 70926084186161)) (node (node (lf 99516339626131) (lf 131955757547606) (lf 99516339626131) (lf 99516339626131)) (lf 12685090997) (lf 7852433491) (lf 1990891)) (node (lf 33537050976269) (lf 172627352502314) (lf 9150593986187708924056) (lf 3359031)) (node (lf 7046832169) (lf 14027399367) (lf 16242262243) (lf 3514795)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3342701) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 96218878664843) (lf 129206509478091) (lf 66527500754985)) (node (node (lf 113811198713999) (lf 126454307012636) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849709) (lf 114912858316945) (lf 1666395641519816754)) (node (node (lf 47832446984199) (lf 1884262) (lf 47832446984199) (lf 47832446984199)) (lf 101167352135830) (lf 12617996333166656897046) (lf 3449251)) (node (lf 15100780689) (lf 1441222253865304120) (lf 51133398294557) (lf 3506497))) (node (node (node (lf 900812294115631238) (lf 3252619) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 7315529805) (lf 1925227)) (node (node (lf 11879456911) (lf 123157516910646) (lf 11879456911) (lf 11879456911)) (lf 8855301943827363070096) (lf 8855446076609906966672) (lf 1675403390463148084)) (node (lf 10330428896601853558792) (lf 66524279119897) (lf 66526963769431) (lf 3359007)) (node (lf 12081004712) (lf 56630687899719) (lf 995415378645057692) (lf 3359055))) (node (node (node (lf 13624369291) (lf 85771570872336) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417102) (lf 44535523106831) (lf 62129722712109)) (node (node (lf 10403111059) (lf 117661569302606) (lf 10403111059) (lf 10403111059)) (lf 133052988022930) (lf 118211795902611) (lf 13872528070710125068344)) (node (lf 221203) (lf 136901614280857) (lf 136903762043081) (lf 3309867)) (node (lf 127005875364007) (lf 1035945575865450695) (lf 15101305049) (lf 3359067))) (node (node (node (lf 1171471) (lf 113259898847256) (lf 1171471) (lf 1171471)) (lf 62125695688749) (lf 53331750412365) (lf 13577380161132188794928)) (node (node (lf 117110136348821) (lf 123159932829786) (lf 117110136348821) (lf 117110136348821)) (lf 16443154581) (lf 7852499029) (lf 1056863)) (node (lf 10478164998020038606860) (lf 1548349) (lf 50033349713947) (lf 3506487)) (node (lf 11342766217) (lf 14564335817) (lf 1612345848116297798) (lf 3342691))))) (node (node (node (node (node (lf 1204359) (lf 3506535) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 8560262142083443769480) (lf 128108608643239)) (node (node (lf 43433863553039) (lf 128653061865496) (lf 43433863553039) (lf 43433863553039)) (lf 62126769446959) (lf 53331750412305) (lf 132506789224625)) (node (node (lf 1237015) (lf 1785946) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 14832836821) (lf 8657969249)) (node (lf 1812127759) (lf 4094009373) (lf 121510733439179) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3506545) (lf 11208351879) (lf 11208351879)) (lf 128654538801323) (lf 120410416439435) (lf 132506789404873)) (node (node (lf 927837190414786698) (lf 1277980) (lf 927837190414786698) (lf 927837190414786698)) (lf 132504104607919) (lf 123709085573265) (lf 16443662515)) (node (node (lf 118207768879239) (lf 136355548954736) (lf 118207768879239) (lf 118207768879239)) (lf 35737953558581) (lf 119311441649815) (lf 3424519)) (node (lf 15101075601) (lf 12953526449) (lf 12839366271999003951132) (lf 3227973))) (node (node (node (lf 5033287691) (lf 3187075) (lf 5033287691) (lf 5033287691)) (lf 11879686285) (lf 13758980237) (lf 1630361895557480490)) (node (node (lf 14026940553) (lf 1490998) (lf 14026940553) (lf 14026940553)) (lf 63225475784723) (lf 63227757764691) (lf 136355885498548)) (node (lf 12416393367) (lf 94300641436780481776877608) (lf 53332287332377) (lf 3522847)) (node (lf 56628540203047) (lf 12027664488512367419398) (lf 6376087639) (lf 3539279))) (node (node (node (lf 24740957921293) (lf 117657408552976) (lf 24740957921293) (lf 24740957921293)) (lf 97318524477583) (lf 12322848423038629232654) (lf 132507057627309)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (lf 4094107701) (lf 981902380739747986) (lf 136905641107641)) (node (lf 120407060603027) (lf 9150418326558640242840) (lf 136903762026649) (lf 3506479)) (node (lf 1035927981128999046) (lf 5436416071) (lf 63229100089443) (lf 3539291)))) (node (node (node (node (lf 2617319431) (lf 3391851) (lf 2617319431) (lf 2617319431)) (lf 3154485291) (lf 58829979639883) (lf 127558852821158)) (node (node (lf 5301723143) (lf 1245208) (lf 5301723143) (lf 5301723143)) (lf 35737416572945) (lf 62128917192777) (lf 132506990543024)) (node (node (lf 5838675991) (lf 133055940280416) (lf 5838675991) (lf 5838675991)) (lf 1396146124410372118) (lf 14832803989) (lf 3187075)) (node (lf 157236471218190) (lf 105565801316524) (lf 14698569931) (lf 3506491))) (node (node (node (lf 13356032135) (lf 3473779) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 1053962173263995018) (lf 136905372803273)) (node (node (lf 44533509398543) (lf 131953073193006) (lf 44533509398543) (lf 44533509398543)) (lf 132503030833297) (lf 132505178579089) (lf 16309313715)) (node (lf 819738705199775878) (lf 35737953558553) (lf 972895731106496662) (lf 3457297)) (node (lf 123158188490896) (lf 1745097) (lf 121510733455517) (lf 3162439))) (node (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (lf 8707709976289488486540) (lf 15906611405) (lf 130307900137643)) (node (node (lf 5570207763) (lf 123158187999296) (lf 5570207763) (lf 5570207763)) (lf 11289920813158069854226) (lf 50033618214931) (lf 70926621122649)) (node (lf 12416393353) (lf 136901614297269) (lf 103972048106303450790821912) (lf 3260709)) (node (lf 10847144907794660253702) (lf 127007486189767) (lf 778327) (lf 3342675))) (node (node (node (lf 112709673787531) (lf 128652524994576) (lf 112709673787531) (lf 112709673787531)) (lf 792729753094504590) (lf 113813078204559) (lf 131957301805228)) (node (node (lf 29139004497941) (lf 123159664394326) (lf 29139004497941) (lf 29139004497941)) (lf 12685058227) (lf 1744981) (lf 136905573990584)) (node (lf 119857237680266) (lf 4093992987) (lf 136903761928345) (lf 3162419)) (node (lf 2751782921) (lf 7047094345) (lf 133606435250403) (lf 3375457)))) (node (node (node (node (lf 2617434119) (lf 3178861) (lf 2617434119) (lf 2617434119)) (lf 7181033515) (lf 12175328513094859710474) (lf 66528037642343)) (node (node (lf 113809185431691) (lf 117658213859356) (lf 113809185431691) (lf 113809185431691)) (lf 91882494649641645356941328) (lf 101553310987325458780586000) (lf 64329148424243)) (node (node (lf 3691175943) (lf 131956831289446) (lf 3691175943) (lf 3691175943)) (lf 100617327796375) (lf 48934106587159) (lf 3293443)) (node (lf 12953297049) (lf 1581121) (lf 53332555817045) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 6241755211) (lf 1080992019110232232)) (node (node (lf 10035389090457605750792) (lf 113261912113206) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607889) (lf 132506252353681) (lf 2007157)) (node (lf 963870385950048390) (lf 66524279136281) (lf 53332287348821) (lf 3522841)) (node (lf 1417385) (lf 47834058006599) (lf 1008927827197329612) (lf 3244363))) (node (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (lf 26941189316623) (lf 1695823) (lf 1062978719843958954)) (node (node (lf 5570256915) (lf 133053792796736) (lf 5570256915) (lf 5570256915)) (lf 133602945163411) (lf 12470512451469814947858) (lf 66527500640313)) (node (lf 237595) (lf 136901614297257) (lf 123709622509769) (lf 3211559)) (node (lf 100616656707719) (lf 118211393151111) (lf 12987084341976450695256) (lf 3490135))) (node (node (node (lf 918820095555379338) (lf 85772107743256) (lf 918820095555379338) (lf 918820095555379338)) (lf 1450033) (lf 114363102445710) (lf 62129454063665)) (node (node (lf 99516339658901) (lf 133055269191766) (lf 99516339658901) (lf 99516339658901)) (lf 12416622741) (lf 5704933397) (lf 1990875)) (node (lf 51131384569869) (lf 172627352502298) (lf 1794139) (lf 3408183)) (node (lf 7046897705) (lf 14564270279) (lf 1892455) (lf 3539297)))) (node (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (lf 129204361732267) (lf 113813212455051) (lf 13282160193960348811304)) (node (node (lf 113811198697611) (lf 128653330300956) (lf 113811198697611) (lf 113811198697611)) (lf 106114751783081) (lf 123709085573321) (lf 1666395641519685682)) (node (node (lf 84023517546404981246148614) (lf 131957099724906) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 828762948696850582) (lf 12617996333166656798742) (lf 3482023)) (node (lf 15101075613) (lf 1441222253865304112) (lf 51133398229021) (lf 3522881))) (node (node (node (lf 900812294652502150) (lf 3375481) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992683) (lf 7315628109) (lf 58830516477995)) (node (node (lf 14026940559) (lf 126456051843126) (lf 14026940559) (lf 14026940559)) (lf 1466419) (lf 8855446076609906933904) (lf 1675405039931916340)) (node (lf 10330573011789929414664) (lf 35737953443865) (lf 53332287348761) (lf 3408159)) (node (lf 1368103) (lf 56630687948871) (lf 6510338139) (lf 3408207))) (node (node (node (lf 13624500363) (lf 95667175669776) (lf 13624500363) (lf 13624500363)) (lf 1360113478899384334) (lf 43435743043599) (lf 1639370194860736556)) (node (node (lf 12013723795) (lf 119860592590926) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 133604958691475) (lf 13872496542763149099064)) (node (lf 6107127827) (lf 136902151184553) (lf 119311441666201) (lf 3359023)) (node (lf 127005338427527) (lf 963883583378350214) (lf 15101305041) (lf 3391835))) (node (node (node (lf 1140973579) (lf 117657945423896) (lf 1140973579) (lf 1140973579)) (lf 35737416622121) (lf 44535523155985) (lf 13577380161131920359472)) (node (node (lf 810733705035423890) (lf 126458467762266) (lf 810733705035423890) (lf 810733705035423890)) (lf 9002857885867424759956) (lf 14564368595) (lf 25636634718)) (node (lf 12684861595) (lf 4362575925) (lf 12765570287955625001034) (lf 3522871)) (node (lf 15637749927) (lf 15638077641) (lf 1612345848116297766) (lf 3359079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22b643582891159 0x24be14482931155 0x24bc42f828710c5 0x24be1fe83b290bf) (w 0x24c623c83f508e9 0x972499c3b50bf9 0x213c3ff49358106 0x1cf6427873c926f)) (q (w 0x210c3b149398f32 0x221249ec8031277 0x213c3cc493f8a9a 0x24342a688889283) (w 0x5940c64943924e 0x251e24e8474928b 0x1c8c3cf4949813a 0x200c42187408f3f))) (q (q (w 0x246c49f89089297 0xe84390879c927f 0x210c420494d8e8a 0x15d23cdc79b129f) (w 0x157c1d9495187fa 0x1d7e427875e8abf 0x176c42088430fe1 0x17142ed47f18dba)) (q (w 0x254e30b86d89083 0x1fba4aac16511fd 0x25660c889578e7a 0x213437f495b9082) (w 0x213c41f47258e4a 0x257e4ab884092bb 0x1fbc4b0c84f1099 0x25962ed89638dfe)))) (q (q (q (w 0x1d423c3c84f0f0d 0xeac0da87ab0fda 0x25a638f880492cf 0x257c0c6496b8c06) (w 0x25864b0883e92db 0x1dd24a9c9530dfe 0xc9418e495d92ba 0x25c60ff863a92df)) (q (w 0x24ba4b9c02508ed 0x25de23b89758882 0xeca4bcc84f1041 0x1d1a4bdc49d0946) (w 0x25fe0c7897d8e46 0x260637f885902ca 0x1d344c1c83d1031 0x1e9a4c2c1b50cbe))) (q (q (w 0x260e1d5865f1306 0xc824c3c1c704b5 0xa1c1d0498983b6 0x263642b86fe9317) (w 0x1d1c37f872310b1 0x1d9441287428e8f 0x26461c188a0931f 0x22624c9c3b508ed)) (q (w 0xc724cac39d0706 0x12542ed4997820e 0x266e0b2818e9333 0x9724bbc97708f1) (w 0x1b5c33f499d842e 0x20841d085db133f 0x21b24d0c7990fde 0x11da4d1c86707aa))))) (q (q (q (q (w 0x211c3b749a5894e 0x1dbe0da82cf0e92 0x18e24d3c3310611 0x1b2a4d4c3f90c12) (w 0x112c34546cb85f2 0xff429849ab8d22 0x25e43ff49ad87ea 0xf8424d83b28fff)) (q (w 0x263c0c7497987ea 0x26c617682d8935f 0x233a3c3c7870f31 0x1a2a4d9c1970332) (w 0x13fc4ba49b58c4a 0x1fa441e87a6936f 0x77430749b98756 0x26f62b086f29377))) (q (q (w 0x26fe1cf89390321 0x1e744e0c7f50fe5 0x1f0a4e1c5d90f3b 0x1fd43e247c3904a) (w 0x271638e87788f8b 0x1f724e3c1690015 0x27263f787dd909e 0x1e224e5c7210f1d)) (q (w 0x273e39f89cd9096 0xe7a4e5c9cb0fc9 0xf5423849c39386 0x214e42986fe93a3) (w 0x9b22afc5550abd 0x1c7c3b249d383ba 0x5bc004816c93ab 0x5be24c83b282db)))) (q (q (q (w 0x23724ebc5cf11f5 0x1dd24ecc5d10b9e 0x276e3cc8775909e 0xc344eec7210ef9) (w 0x210c3e949df8e8a 0x147c4f0c7410fa7 0x27964e2874093c7 0x279e33f87231051)) (q (w 0xb2c3a289dd061d 0x1d94412885493bb 0x27ae12f89e98dfe 0x97c4f6c7230ed1) (w 0x27c63e987c093df 0xc8a4f9c21d04e1 0x14f446249f583ba 0x1d124fbc8bd1172))) (q (q (w 0x158437747218e42 0x27ee0ff81bc93f3 0x22f446783311221 0x27fe14c81bc93fb) (w 0xa7c4594a019166 0x1e8c1d54a019402 0x6d438d87529407 0x1bcc36189fa8e37)) (q (w 0x138c29647538dde 0x281615383a893f7 0xddc503c9cd0eed 0x213c3de4a09861e) (w 0x1f7a505c7ef0f7b 0x283e3e88a0d9096 0x27940c44a118b02 0x285631289289427)))))) (q (q (q (q (q (w 0xf3423b4a17923a 0x286e40186009433 0x287647584a51251 0x287e45982a71251) (w 0x1194510c7c30e85 0x1c7638e8a1a9447 0x54a50dc9690fa9 0x24ec3bc4a258246)) (q (w 0x1c7c3a181908ef3 0x16405147658eca 0x64249dc47708e2 0x5b40304a2793c6) (w 0x1f02514c4430b56 0x172c4764a2b9086 0x7743084a2d8b9e 0x28c60ee8274945f))) (q (q (w 0x11dc23a83e300be 0xe0c4534a33813e 0xe7c4a0884c946b 0x90c13649418dfe) (w 0x28de252829d0d1e 0x64251cc6170c01 0x179c485494d929a 0x28f617881029477)) (q (w 0x1a4251fc76504bd 0x199c346497992f2 0x1374296468d8936 0x18e2521c5551483) (w 0x2916347868b07fe 0x291e17986a705b9 0x29260e9829f04e5 0x215a525c1571139)))) (q (q (q (w 0x1d163a288578fea 0x1a42526c7470321 0x1302527c3fd0806 0x11e41fe8a518882) (w 0x1c7c4114a5388ee 0x19be225866e9047 0x29561d783b10981 0xe8252bc3d908ed)) (q (w 0x210c4164a59850a 0x1a2a3c5c78b105b 0x112c3364a5b8cb2 0x297e348868b14bb) (w 0x298645d81c711fd 0x11da531c83f0dc1 0x1e1c1bb4a6588f6 0x29a63bc826094cf))) (q (q (w 0x1d24535c8470e19 0x20aa536c1b50006 0x85c1304a6f9096 0x20ac425880094e3) (w 0x29d615f831894e7 0x1c36387870d0005 0x11da387c3f507c5 0x281c1874a77805a)) (q (w 0x11d2503c2cb06ea 0x8a2387c4790e1e 0x212c3b04a79847a 0x223253ec78914f7) (w 0xea253fc32f0662 0x6e4540c2b3072a 0x85c4584a83836e 0x2a1625083b29163))))) (q (q (q (q (w 0x1e42543c0dd0015 0x71c30147238e46 0x1c7e38f877a8f23 0xe82544c42508f1) (w 0x185c3704a8b8662 0x434509830a951b 0x20aa509c2cb066e 0x2094409482b94f6)) (q (w 0x8fc12282709027 0x2a460fc8270951f 0xdda38fc71f1009 0x85c32248058596) (w 0x2a56425880e9527 0x140c27447778eee 0x2a661a883a8952f 0xdd254dc5e70c8d))) (q (q (w 0x29ec4074a9d8e46 0x1e8c42387ca901f 0x29ee25285e28f97 0x2a7e457828510e1) (w 0x2a7a550c251050e 0x1bf45464a9f90be 0x2a8e37c88cc951b 0xeca552c33711b1)) (q (w 0x14cc29683cd0aa2 0x2aa61e68530954f 0x11a42984aab8aae 0xecc27f85010bc6) (w 0x200a553caab154e 0x7ec18e4aad9086 0xf5423c4aaf83ca 0x2ace02a84749563)))) (q (q (q (w 0xeca55ac3cd0765 0xbc2994ab78b56 0x141c1d94ab98056 0x2af61e684709577) (w 0x14c255fc1bb0579 0x81431c49b7936e 0xeca560c6890d1e 0x14ca561c5510aae)) (q (w 0x1de412d4ac587ae 0x15a41d94ac7861a 0x2b2e1fb83b29593 0xda2566c2bf0645) (w 0x14041d94acf836e 0x1bcc17c86c895a3 0x16a455b4ad38dd6 0x23442f388d295ab))) (q (q (w 0x2b66234852a95af 0x1c7e300871f0619 0x1bac37782090c6d 0x19fc3ff860095b7) (w 0x88c13a47ff8dfa 0x2b7e409864495bb 0x11c20b7c49f02dd 0x279c3b44ae1894a)) (q (w 0x279e55783228ed3 0x1e8a3bcc7790619 0x1e8e1d5800314d6 0x3c407680370066) (w 0x29b2078c1410286 0xeca535c2c10592 0x18543764aaf8962 0x2b9638588da95c7))))))) (q (q (q (q (q (q (w 0x16ea573c3f707bd 0x209a2dcc5b90762 0x299c1cf45bb8fea 0x2ba6212847094cf) (w 0x2bae37582090ddd 0x22a6454808310c1 0x2bb60c689570bad 0x2bbe2e7810f0319)) (q (w 0xc72578c60b0be5 0x212c39f4af385a2 0x1bfc4b086dc95eb 0x2bde4b185d692c3) (w 0x50a57cca0d10a1 0x1e8a1a2c035068a 0x184257dc40b0822 0xde257ec3ff07ea))) (q (q (w 0x55c5778aff939e 0x2c0e2ac852c9603 0x2c1618589e50321 0xebc2f1819d0975) (w 0x113c3364b078762 0x2c2e159868a9613 0xfee01183fb007d 0x18943484207840e)) (q (w 0x1f7e57a87de961b 0x2bd60b28583128a 0x131626784c50f45 0x15962b585650765) (w 0x9dc2b5c6150d21 0x2c3e1a183a10dc2 0x2aba564c5631591 0x9245844aaf8956)))) (q (q (q (w 0x6f2588c6910d12 0x77c0ea800b043a 0x1a2c33383b29627 0x112c32b4b15949e) (w 0x2c5e1fe89750766 0x2c6637c86f509d5 0x121c0c789570bb5 0x55c0c64b1b810a)) (q (w 0x43c29f89e2963b 0xf542994b1f95de 0x2a4654882749643 0x2c8e23b80271275) (w 0x175a559c05d1565 0x63a592c5811392 0x1eea3a2c6ff0e8a 0xc20b87190f2e))) (q (q (w 0x16ee2dd87f2964f 0x6423f9c9e50615 0x19e24f2c51d13c2 0x278c0c64b29890a) (w 0x183a595c11b13c7 0x176a596c1d90c52 0x15342eb4b2f8902 0x1bfc42b87d69663)) (q (w 0x1bfa599c51f10af 0x1eb41d5485190a2 0x2cd634086ea8f5b 0x213c59bc7ef0bb1) (w 0x1f5a426c6ff109a 0x46c59947d78fea 0xdec3918858909f 0x165457b4b338dfe))))) (q (q (q (q (w 0x1dfe3d0877e9673 0x2cee37f830b10b2 0x14b259ec1a30145 0x11c259fc52b005a) (w 0x11e25a0c4750052 0x12945a04b43804a 0x2d1e3bf830e968b 0x2d2659f83e10a55)) (q (w 0xf8a5a5c4850bb1 0x2b6a5a6c4711682 0x15642f14b4f8ab2 0xc7401581e496a3) (w 0x12542ec4b538636 0x27264e485d896ab 0x178a5abc11b0319 0x20e25acc44f0896))) (q (q (w 0xeac35e87ab0fda 0x2d7630b85fc96b7 0x1bca5afc3510635 0x2d86316860f03f6) (w 0x18b45b1c1d90c1d 0x1e9e3d383aa96cb 0x1834307802f07bd 0x2da61ec861296cf)) (q (w 0x25c630689710c25 0x1e263c4884b10a1 0x18943754b6b86f2 0x2dbe013847696db) (w 0x2d325b8c16506f5 0x7fc31b4b73883a 0x2dde0b2858296eb 0x14ac29981290ae9)))) (q (q (q (w 0x1eae3d583aa96f3 0x188a4c1c2391305 0x7c62fe860303e2 0xeaa5bdc5591691) (w 0x159c37747cb8f96 0x1f963fa87e496fb 0xdda3fac11b0615 0x28ac40147898f12)) (q (w 0x28ae1be83a89007 0x2be637f8af90b01 0x14aa5bfc3bf08c1 0x18943444b8187aa) (w 0x2e160df85fe9707 0x63a5c3c085031d 0x1bba511c0851446 0x36451e4b8986aa))) (q (q (w 0x2a7e1cb8a9e947b 0x290a5c5c70b1081 0x172c4a24a438246 0x26663838998928b) (w 0x28a2583c5b3160d 0x174458d4a298b6a 0x2c7e2e28b1e9637 0x2c924b6c5c512d9)) (q (w 0x17445114b258b7e 0x268638289a09447 0xa38bc7170005 0x1c4400147198e32) (w 0x1c4e38980028e23 0x72001c7150005 0x1ca4026401d8e4e 0x1c563a481b4809b)))))) (q (q (q (q (q (w 0x6d2393c74b0369 0x1d3c0da47298e9a 0x6d63a881b48e93 0xeaa3a5c7a50755) (w 0x216437f43ab8f52 0x1bfe42a86fe8e9b 0x13239cc84b0e71 0x210c39a404d9096)) (q (w 0x76421801c8e6b 0x1cda397c8250e5d 0x1e8439d47378f42 0x1d3e42387f88e77) (w 0x1caa3a8c8470f5d 0x211c3aa472b908e 0x1c4642487108eab 0x1d2a393c8490e4d))) (q (q (w 0x20f441a474b9092 0x1c4e41e87128f43 0x1e9a394c83d0e51 0x207c00147a5907a) (w 0x1d2640f87488007 0x1eca1d5c81f0755 0x1fb43dc47a78fda 0x1c5e3f687168f53)) (q (w 0x1c623d5c7ed0f55 0x7fc4d447198f2e 0x1ebe2e78b568f2f 0x28a23d9c5cb15e9) (w 0x14519445188a2 0x1fb62e7884e8f73 0x6f23fcca1b0bf9 0x2834428481f85fe)))) (q (q (q (w 0x20d61da8470904b 0x1614290818708cd 0x1bfc50687d30f86 0x2dfa41ec85110a6) (w 0x28343df4843881e 0x21264e68376908f 0x9240db86390d21 0x213e560884b8cda)) (q (w 0x2156414897d1289 0x1a3a42cc3830739 0x18744b349a9889e 0x3844f34a1b8c36) (w 0x1c943cc4a29800e 0x2bd6292831c9467 0x1cfa5abc41b1699 0x5643d748499092))) (q (q (w 0x2e36510818e96ff 0x283c2c24b8f88ce 0x2e4e02c842e9723 0x19b25cac47708e2) (w 0x2e5e34486910492 0x4645ccc1150e31 0x2db25cec1911737 0x136c5c04b9f8d82)) (q (w 0x2e8e51983a09743 0x25125d2c0e109cd 0x1f3a5d3c98d0e42 0x1d1c0c64ba98e32) (w 0x12245c684629757 0x18945884b8d810a 0x2ebe15f896e975b 0x2a515c3251455))))) (q (q (q (q (w 0x2ece0958bb1825a 0x11d25dac1f90635 0x13942994bb78836 0x2eee1ed85329773) (w 0x1f025dec563173d 0x2bea5dfc69b105a 0x1f944034bc189a6 0x103c1df85fd0afe)) (q (w 0x2f16519839c9787 0x16400283e308ed 0x62a5e4c42f178f 0x41c5d54bcb93c2) (w 0x2f3e0838530979b 0x2a5e8c1110a39 0xafc4cb4bd3804e 0x2f5635b869a932f))) (q (q (w 0x43c4f24bd78bca 0x202c30f4bd98a86 0x1f525edc7271017 0x179c28d86411026) (w 0x2f76266840f077e 0x264a5efc0590015 0xf224c9c51f00fa 0x2d9a5f0c7190f6a)) (q (w 0x19943454be38c4a 0xc9435b86ee97cb 0x2fa61aa86f297cf 0x14ca514c0e71451) (w 0x1ec41e54beb876a 0x1f2e3e584d68797 0x14aa5f6c71b1039 0x2fbe2bf83b50986)))) (q (q (q (w 0x14c429580e109d5 0xf44313860c97e3 0x2fd6047871897e7 0x1a2a5fbc3d10c19) (w 0x1a425fcc68f07fe 0x442334bfb856e 0x1af25fec3c10a3e 0x2ffe36c86e105d2)) (q (w 0x1182600c1290a61 0x1c62601c43b086e 0x119423080470022 0x301e1da860c980b) (w 0x1692604c4450859 0x2592605c7a50fd2 0x12142ed4c0d890a 0x2eee0968bba981f))) (q (q (w 0x19e433f843f1305 0xed429849838c2e 0x10fc21b86409823 0x305638d880c9827) (w 0x183a51eca3d02a5 0x14c260bc61307f2 0x1e641d04c1987b6 0x3076091800a9837)) (q (w 0x100c5cb4c1f824e 0x308e1df851a9843 0x17aa612c10f1499 0xf445f845eb8e9e) (w 0x189c5cb4c27875e 0x130c34f4c29875a 0x30b651084629857 0x16be2d885af0765)))))))) (q (q (q (q (q (q (q (w 0x16c619286b70dd9 0x1ca6394875b0435 0xea23adc2cd0d3d 0xbc0f14c2f86aa) (w 0xb72618c60f0c1a 0x30ce191832105da 0x30d61e8855d0a61 0x30de26881150a41)) (q (w 0xeca61cc62f0765 0x183261dc55d0aa6 0x18ac5fb4c3d8c56 0x30fe0968c1897ef) (w 0x310630683f716cd 0x15be2b785670765 0x2b4a621c10f12d9 0x18945b68c458a1a))) (q (q (w 0x141c224892e988f 0xebc3178ad2925f 0x312e33186889893 0x6f2626c6c90ddd) (w 0xd843794c4f8402 0xebc1ff8ad298a3 0x214c416869a98a7 0x315e30a860c98ab)) (q (w 0x1bba62cc6150c01 0xbec3644c5b869e 0x317e1ab86f298bb 0x3186220844316a1) (w 0x318e31b81b90d91 0xc825e0c4c91781 0x2b9a632c6e90c0e 0x13346114c67805a)))) (q (q (q (w 0x312e5578c4a9847 0x1a3a42bc8571845 0x1b0c62d4c6988f6 0x2d865b08c3098b7) (w 0x632635c3fd1851 0xd643774c6d821a 0x31c62f78bf698df 0xeca41ac4091069)) (q (w 0xf543064c738cc6 0x11c41fb8b4c98eb 0x31e60b2858098ef 0x1db263dc6c50ddd) (w 0x14c214ac2950e4e 0xeca3b6c3d712e6 0x18940f249738a06 0x14fc5e84c7d8c62))) (q (q (w 0x1bcc1ac8b6097a3 0xb4011815296c3 0x641e4402387c6 0x2fc263fc51d0a36) (w 0x2c82640c3af079a 0x1d2c3d84c838256 0xa34148871a990b 0x18740e285fe990f)) (q (w 0x322608d81908c3b 0x11d2645c2e10edd 0x18543084c8d8812 0x32461fc8470991f) (w 0x14b2649c42908e9 0x251a64ac4e50256 0x11143444947883a 0x126c31289d1192f))))) (q (q (q (q (w 0x326e20e84709933 0x2e5a542c49b1509 0x32761d984a10c5e 0x14b255ec4a11579) (w 0xeb45b94c9f89ca 0x3286100869096e7 0xf544e88b9308ed 0x328e08d89449727)) (q (w 0x212a652c3cd1729 0xbbc16c484b888a 0x325e64b8b9685b3 0x11e2425c84b1581) (w 0xfe45cb4ca78812 0xeb437b86f5172a 0x1f7c0c94ca98942 0x2b42655c1650b06))) (q (q (w 0x1eac41c4ad18886 0x32be29e85da995b 0x106c2fe8615172d 0x32c623b8475076a) (w 0x32ce299846f0b25 0x18425b4c1e116d1 0x13aa65ac1e107b2 0x154c2754cb789fe)) (q (w 0x14c40708b809973 0x100c4b84cbb87aa 0xd8c3794cbd8c1a 0xf3c61e4cbf8c5a) (w 0x33060fc81e2987b 0x176c37086770741 0x1c944e0894f0f32 0x19fa33bc98d10a6)))) (q (q (q (w 0x133428e45bb8b76 0x3316266851a9987 0x2792663c6170cfd 0x14824f2c10f099a) (w 0xde2664c57f141e 0x41c52649cb9396 0x333605e8b229997 0xeca667c15b0b01)) (q (w 0x4345824cd18a1a 0xecc227868899a7 0x335e312860c99ab 0x1bca66cc4991591) (w 0x9dc1d44cdb86be 0x1d6027807499bb 0x1bb466fc5090d91 0x338e17d86ec99c3))) (q (q (w 0xac672c0e10015 0x33a61eb853099cf 0x33ae39287ef1331 0xe7a676c3431189) (w 0x12742174cef8706 0x13fc4bb449d88f2 0x33c656283d70a62 0x33ce0ae81610e31)) (q (w 0x33d613c827f0e29 0x33de0af81630e2d 0x16d62da85b30765 0x10f43304cf98bc6) (w 0xdfc19c839c99f7 0x9e413f81b48673 0x9c1338cc099fb 0x33fe04c82729983)))))) (q (q (q (q (q (w 0x9c2680c2a904e1 0xa7413846858d0a 0x341604f84789a07 0x9d2683c4ff09cd) (w 0x2842684ca9103ce 0x2c9a508ccc5099a 0x141c55b4d0b808e 0x9cc53c8274956f)) (q (w 0x343e114826c9a1b 0x2b22513c10f144d 0x9ca688c5631896 0x19343474d138552) (w 0x2e9627f8ba49a2b 0x308a68bc441085d 0x146a5c8c4cd1722 0x2ffa68cc585141e))) (q (q (w 0x1c2c4c64cad995a 0x347604e82729a37 0x63a68fc1ff03cd 0x220a690c1590b96) (w 0x348e19789fd0ac2 0x11d2692c1bf04e9 0x26c23b4d278146 0x6fc12f4d2987ae)) (q (w 0x34b655685fe9a57 0x164a610cc211095 0x11c423c892f00aa 0x31143754d2f884e) (w 0x2b4c6318ada988b 0x27c050800a98c7 0x34ae4f68d2a9a63 0x34ce2958ce70a61)))) (q (q (q (w 0x244a69ac2cb0615 0xa745224d378b8a 0x1a1c1384d39836e 0x1da63b4825e9a77) (w 0x2b1469eccb70a61 0x37c0054d3f87ae 0x79c0db82289a83 0x342402d8d0d1a12)) (q (w 0x345e68b84769a87 0xf824dbc9b708ed 0x3516299852d07ee 0x8c45364d4789c6) (w 0x352e21685929a93 0x1a2a6a6c1dd0641 0x7fc0f14d4f8486 0x22f26a8c60d0c26))) (q (q (w 0x13fc2984d239a46 0x21aa6a9c3d7158a 0xa1c142890d0952 0x355e2f286469aab) (w 0xdd26acc3db0c25 0x203c3224a7d94fa 0x356e2018610901f 0x180a6aec3d50c25)) (q (w 0xf546a84d5f876a 0x7ec16e831c9ac3 0x358e61981e50372 0x70e0e481c314d9) (w 0x11ca0e4c2cb0d3d 0xf346314d658812 0x1bd42f986569acf 0x321664283c69ad3))))) (q (q (q (q (w 0x1a7a6b5c4490981 0x27b412d4d6d94de 0x35c616583089adf 0x2c826b9c6ad1701) (w 0x26de1ea8ab1136e 0x35d627f852312ed 0x14c26bbc3d50c21 0xd926bcc40307f2)) (q (w 0x1bbc57582f50746 0x90c12680609af7 0xc2c5f3869e9afb 0x358c0138c3297cf) (w 0x29f653e82609aff 0x184a608c5351821 0x32926c0c0270052 0x195a652c3ad135a))) (q (q (w 0x28d41cf4d83841a 0x2e5c1fc84769b0b 0x18943074d878942 0x15ae23d856a9b13) (w 0x356a6c5c651085d 0x293c6394d5b879e 0x2b360df8acc98e7 0xf8a6c6c443085d)) (q (w 0x93c0de4d8f87f2 0x364e1fb83e29b23 0x29b26cac5e10de5 0x1a226cbc06500ce) (w 0x12245114d998c5e 0x24404188649b37 0x34dc2ac89d89b3b 0x36861df84649b3f)))) (q (q (q (w 0x29326d1c4890cfd 0x1c1c6074da58122 0x369e0ab8894981f 0x226a6d4c1571141) (w 0x46c5824dab82ae 0x36be38489289b5b 0x2ca26d8c48508c5 0x1c743e04b298e0e)) (q (w 0x2a7654e874c8e3b 0x27fa6d9c0911191 0x8fc11449ff853e 0x9b402a8bd29b6b) (w 0x36de14e8bd384e2 0x184a6dccc1707bd 0x7ec1364dbb8bde 0x14042734dbd8402))) (q (q (w 0x9d410f8d0c9b7f 0x121c24a88e69b83 0x37162cd88a69b87 0x29126e3c1db04e9) (w 0x153443b4dc98cca 0x15344404dcb914a 0x35e431c4dcd920a 0x374655786909b9f)) (q (w 0x374e21685930df5 0xc8a6eac46d0a65 0x103c2304dd785da 0x376e0198a6c9bb3) (w 0x6f26eec1db0645 0x2b0a6efc35b06be 0x16e422a4de1888a 0x37166e289069bc7))))))) (q (q (q (q (q (q (w 0x379635d8a1b1239 0x13126f3c5e7117d 0x16f2208c4110816 0x244a6f4c3ad075e) (w 0x2cfc0974dc59b8a 0x12cc1d94deb8a5a 0xac13944ad895a 0x100c5ba44b3804a)) (q (w 0x37be37686ef1bdb 0x14241d78b750de5 0x12fa6f8cdef0d92 0x12e225ec4bd075a) (w 0x15c11444bf8762 0x7ec0db8dbd04e6 0x185c33d4dbd8402 0xebc5578c289be7))) (q (q (w 0x37de55785e29beb 0x160a6fcc3a70d21 0x12d41d94dfb881e 0x27c0508d409bfb) (w 0x37fe139831b0642 0x17f2700c50302dd 0x1c1f048039006 0x18ea701c4eb17e2)) (q (w 0x381637482090806 0x183a703c2170c85 0xc7468f4e098c5a 0x5c2705c00701c2) (w 0xd44b34e0d80ba 0x109423a4967806e 0x129c04e84749c1f 0xe440dd83929c23)))) (q (q (q (w 0xf8c2218b948723 0x1c0c4964393969a 0x2b944894e139226 0x385e1aa831a9c2b) (w 0x25ae2f3896b0dfd 0x34ca664c4cd1991 0xffc31d4e19805e 0x38761258a449c37)) (q (w 0x387e29e85431105 0x387c446853f1221 0x23bc2a6887e9c3f 0x388e07382dc9c43) (w 0x18da355c2f30d56 0x12ea69dc3ff1a76 0x23e2712c3af0762 0xc6a710ce1f1c42))) (q (q (w 0x1aac18e4e2785e6 0xd545c4852d1c53 0x14ac1fc8b489c57 0x38be12581bc9c5b) (w 0x15c1364e318d1e 0xc6c06f82dc9c67 0x38cc1394e358642 0x129425b8d9c9c67)) (q (w 0x1bb42848c729c6f 0x9ca639c6f314be 0x11da71cc20503fe 0x361a71dcd8f1a76) (w 0x10bc4984d87875a 0x18c452f4e3d875a 0x14ac1fc86f29c7f 0x14d43798e209c83))))) (q (q (q (q (w 0x391615681bc9c87 0xe0c4e14e478566 0x2e962928ba49387 0x2dda724c50d18b9) (w 0x12846cc4b778b96 0x330e2e38cc28943 0x3772725c21f1a05 0x17244214ddd825a)) (q (w 0x2e1e2e88b869087 0x308a4cdc5cb1335 0x173c61b4c238b92 0x32262e78c88986f) (w 0x346a691c3971a45 0x1c1c5a54d1b8b8a 0x3936385839c9697 0x215a720c55d1c81))) (q (q (w 0x6dc6e448578b92 0x38fe0db8e3e9b93 0x2ff24a9c70112a5 0xeb45ab4bfd8b9a) (w 0x2e362e88b8c96af 0x2e425ecc5cf17b1 0x171c68c4b918b92 0x27962e589e49a33)) (q (w 0x3792513c5cf144d 0x173c5ce4de58d72 0x2f0e2e68bc2973b 0x303a41ec5d11079) (w 0x1c145874c0f8b86 0x29c00280a8961f 0x4cc0038134814f 0x4ce2e08bd08153)))) (q (q (q (w 0x320209ac5c71989 0x170c6d845c18aba 0x2d2e2e18b4a97a3 0x2842655c5cb1955) (w 0x171c6644a118b8e 0x2f762e68bdc998b 0x260a664ca911c75 0x90c33549838e02)) (q (w 0x1c4c39680928cd7 0x38ee0ed8c329b63 0x5ae002800702d5 0x9aa727c6e90d15) (w 0x179c2ff4db59b6a 0xbc3048d1e9ca3 0x23ac24388749ca7 0x38cc12182289cab))) (q (q (w 0xd2c1d44e5784da 0x396e6c784709cb3 0x37da72ecac91711 0x39865748e5f9bd2) (w 0x19b2731c1310639 0xefc3004e65875a 0x1f40df82729ccf 0xb7400381e49cd3)) (q (w 0x39b61778e6b9c6a 0x39be47583bf1239 0x14c2738c4c30d69 0x1abc6c04e7387c2) (w 0x7740e98a449ceb 0x39e601283209cef 0x39ee136864d1cad 0x37ba732ce650c71)))))) (q (q (q (q (q (w 0x38f41f14e7d83ba 0x3a0673e83209cff 0x17d2741c05b17a5 0x305c31d4e858ca6) (w 0xed4517463b8c1e 0x185c4964e878c2a 0x12ec2f14e89923a 0x12ee1d783b10a02)) (q (w 0x732745c09d08ed 0x30543104e8d8eae 0x30561da86108c43 0x17ae38a85eb0c85) (w 0x1bb2747c5f50c19 0xef42624e918c4a 0x238274ac3c51d27 0x29da74bc86b0912))) (q (q (w 0xb4418d4e998142 0x1bb4179831c9d37 0x36e66dc86129d3b 0x3a7e00284290e1d) (w 0x243c47e8cc311dd 0x3a8e20785849d43 0x114e3448453172d 0x292752c47b109d)) (q (w 0x3a9e1398e33004a 0x2812754c21f04d9 0x103c6164eab86fa 0x101401f4c2d8316) (w 0x12a425281aa9d5b 0x3ac604e80ca9d5f 0x3ace238858b14f5 0xc7254cc2b31531)))) (q (q (q (w 0x7fc71a4eb58252 0x3ae603b824e9d6f 0x1b2275dc1dd0c75 0xa7c1d44ebd8a06) (w 0xffc6484ebf86be 0x178463b4c918c6e 0x3b0e30b86da9d83 0x1c62762c02f08ed)) (q (w 0x14e43d64ec78216 0x3b2e01683209d93 0x2aea766c5270261 0x2aee296853307ee) (w 0x39e2767c5431985 0xff43794e79804e 0x15b40984ed187fe 0x199c3474ed38ab2))) (q (q (w 0x3a363938e8c9dab 0xc72732ce6514bd 0x77418d4ed78256 0x15c02f84749db3) (w 0x3b766708be89db7 0x337c3794edf8c62 0x18b4770c6ed19bf 0xd5c0de4ee386be)) (q (w 0x161c2384ee5869e 0x1a4c37d45878a56 0x260604289809dcf 0x3ba647181c7116d) (w 0x266c775c1571131 0x203c4ce4eed831e 0x1894618480f842e 0x1a74415825a9863))))) (q (q (q (q (w 0x85c0ab889e9057 0x3bbe4e6837506ee 0x23f2504c1111411 0x3baa778c8e1081e) (w 0x8ac75c4eeb82ca 0x46c086887e8457 0x1c7e0e3871e90ff 0x213275cc2171181)) (q (w 0x1c0c4b24ef38e06 0x38660028e189deb 0x14013822904e1 0x3be62e884649def) (w 0x3bdc0f34efb810a 0x21e408788b89dfb 0x263c4cd48b990fe 0x20c4374eff84ba))) (q (q (w 0x20c77f4f01842e 0x1d32782c2171e07 0x12a43484d6f9ade 0x2e3e2e88b8e9e0f) (w 0x3522784c11b0619 0x3c2e12f825b008a 0x1b2a786c15718d9 0xa1c1cf4f0f8a12)) (q (w 0x3c4e197839c9e23 0x3c560f682e90369 0x141ae834f025d 0x2444704f178012) (w 0x3c6e0488a3e9e33 0x3a8278ec0910321 0x20c4a64ea18fae 0x13340e44f1f850a)))) (q (q (q (w 0x100405d803c8393 0x15c0278d908177 0xefc20789149b23 0x2352790c46508c6) (w 0x2452791caa110be 0x97c4ce88c1038e 0x2e8e1988ba29e4b 0x2b3a793c0df0a59)) (q (w 0x272c2c14acf8376 0x1cce39e87329397 0x594794c083031d 0x3cb63bf89a69e57) (w 0x2cba797c3431c99 0x4941904b2f8a92 0x3cce3498e349e63 0x96c12e801303a1))) (q (q (w 0x3cde00b81ce9e6b 0x3ce63078e390c75 0x3cd638a87551e69 0x295a79dc07d08ed) (w 0x1f46464f3d8136 0x3cfe4098642991b 0x11927a0c09f04e1 0x2846864e879d0e)) (q (w 0x3d160ed82729e87 0x11d27a3c42719cd 0x3d2e04b8f49884e 0x2d127a6c1610e19) (w 0x15b43774b45884a 0x38260ea8e089e9f 0x297a7a8c157112d 0x1a3a7a9c9b50486))))))))) (q (q (q (q (q (q (q (q (w 0x17145e24f55896e 0x2f1650d85fe8b8b 0x28b252dc61514b5 0x2e7a7abc9d9084a) (w 0xa4c6d14f598a6a 0x3d765de8aae9eb7 0x9ca7afc38d0379 0x12645ab4f6180fa)) (q (w 0x3d962528b0c9ec7 0x3d7a7b3c1bf04d5 0x273c0c94f5f8716 0xd6c377419386f2) (w 0x388457b4f698d86 0x3db608b870c9ed7 0x28127b7c6f71459 0x1a427b8c2ef05da))) (q (q (w 0x347a200c4050802 0x5bc2f14f73804e 0x1afe27a86be9eeb 0x30aa7bbc7550e29) (w 0x18bc6e84c2b8d6e 0x24c46b584749ef3 0x3b0e3808ec29ad7 0x188a7bdc747170d)) (q (w 0x188e2ff860307d6 0x293c7bec44f0765 0xadc7834f7f8d1e 0xcd40e083089f03) (w 0x9840c3830e9f07 0x3d360ae8f4c9f0b 0x44c7b64f878e2a 0x3e2613b825c9edb)))) (q (q (q (w 0x1a8254ec2171539 0x17a435fc69d0d7e 0x1c5438d874f1076 0x17a435d869c8e9f) (w 0x1c5a3fdc7fb036a 0x96a7c5c08d0112 0x11c2c24f8d841e 0x3dfe2838f7e9f1f)) (q (w 0x3d3a7c8c4a50d21 0x263c12e4f9386c2 0x171638585c49f2b 0x153e3a587db0a9d) (w 0x1a3c34886671871 0x37f62578dfc8fb7 0x85c1ba4f978fb6 0x3e6e08389449f33))) (q (q (w 0xc6c71984b31a81 0x37c27cec1dd1a9a 0xdda7cfcdef05e6 0x11ec4b24fa1932e) (w 0x3e962f386a09f47 0x2a687ce331a1d 0x8245b14fa78242 0x2d8e0df86008413)) (q (w 0x1b6c37084fb0d79 0x2fb65f686608d7b 0x1a427d4c4390cc1 0x25027d5c627096a) (w 0x20743304fad850e 0x214454a86469f5f 0xbd418d4fb18bce 0x2444cd4fb385de))))) (q (q (q (q (w 0x3ede7c58cfc9f6b 0x2a4a319c6330765 0x74c71a4a93881e 0x323664686449f73) (w 0x1a2a7ddc0911dfd 0xa9c5a94c7398e6 0x22427dec3550c4a 0x263c1304fbf8662)) (q (w 0x284139498f8322 0x3f0e13988b29f83 0x9dc03e81bf04ae 0x3f1e14783a09f8b) (w 0x3f2608d87f30f5d 0x2a427e5c4951251 0x20c4df4fcd813e 0x3f3e1df8790937f))) (q (q (w 0x26d27e8c3270e29 0x9d27e9c24b048a 0xa144df4fd58142 0x3f5e041885c937f) (w 0x32be4968e55195d 0x21c2202c4050079 0x370e6e18865090a 0x2932576c15915d9)) (q (w 0x6544354fd9810a 0x141c20185709fb7 0x1a427eec6ef0dda 0x3f7e2548631056a) (w 0x21e27f0c29b04e1 0x21ea676ca7f19da 0x305253fca7f154a 0x43c78e4aa5837e)))) (q (q (q (w 0xa840e98272982b 0x1f9428b85809fc7 0x3f9e4f08cc29fcb 0x27aa593c437164d) (w 0xad40de4fe9838e 0xed409a4feb855e 0x26347f28baa9fdb 0x166c5764fe595ee)) (q (w 0x1f5c2bc851c95db 0x15e64c68af71756 0x3fbe439833110c1 0x302602f864f1811) (w 0x16ee24285bb1695 0x1eb27f8c70d102d 0xc822d0c5a30b42 0x5947f245a39a56))) (q (q (w 0x1d3408385a29a57 0x76471a45a3949a 0xd041c081b49fcb 0x1bca7f9c7ab0676) (w 0x46c45d4ff58c4a 0x10d42c14ff791da 0x1664428884d141a 0x3fee519898a9ff3)) (q (w 0x5c6002800702e1 0x24827fec2851e09 0x1cc408f48b19162 0xd341698eb4823f) (w 0x1c141438ba28e63 0x33dc08a8baa9fff 0x74267bc08d1f16 0xc3a800ccf50eaa)))))) (q (q (q (q (q (w 0x1c247d64a6994d2 0x400e107825c9f5b 0x2a802c2cb0f11 0x1602803c5f103c2) (w 0x1bba5e0c5831782 0x399a804c35d0d86 0xd740de500b838e 0x403e0228716a01b)) (q (w 0x23a27dfcfbf1149 0x2592808c8b70662 0x1a82809c53b0902 0x2ca280ac2cb099a) (w 0x1bb2594c3b518ae 0x211c5bb4c578d86 0x405e26387a2908f 0x61c38c8ff90f59))) (q (q (w 0x147a80cc089011a 0x2ffa749c51d1d26 0x165c41c87ad0c36 0x45457b8cf70e32) (w 0x14f404680891d26 0x214c3e98725107e 0x186c2cc8af68c37 0x85c5b8461b8a7a)) (q (w 0x2dc6125868a9073 0x2ffe0b184130b09 0x394267bc23d0379 0x65c44d4e93838e) (w 0x40760ab818ea037 0x2e3280fc0911a41 0x21ba810c40f02b2 0x3cac43250239e56)))) (q (q (q (w 0x40960488eec9e57 0x85c437502791be 0x40ae3838928a053 0x247a816c99d11c9) (w 0x28f475a502f842e 0x6ec15d4a3d8252 0x85c53e50318372 0x239c144886494fb)) (q (w 0x40d60ab8b86a067 0x40de4c687211dd9 0xa2481cc15710b9 0x367481b503b9b52) (w 0x408e8118900a07b 0x15e281fc1071639 0x6aa2bcc53f021e 0x23a2820c3a9056e))) (q (q (w 0x21a2821c87d0a9a 0x3ed448150459f6a 0x41260b28904a08f 0x412e6e68fb52085) (w 0x223c826c54d1259 0x41460cd8868a09f 0x414e43e8da715dd 0x176a82ac10f1639)) (q (w 0x43c6d250579caa 0x25f47da88eaa0b3 0x14fc47d505b8fee 0x413c82b505d911e) (w 0x2bbc041885aa0bf 0x219a831c18f20c3 0x3abc3474f299e52 0x229c80f88eaa0cb))))) (q (q (q (q (w 0x410c2428942a03f 0x419e2e985d70bb2 0x38d2834cdc515ed 0x4164475506b9f66) (w 0x41b60cd8d9ca0b3 0x214c52687d31325 0x416423d810f1327 0x11ec4c9505992ca)) (q (w 0x370c4ad499392ca 0x369c5d5495b9b3a 0x41c60cd906f9b4a 0x32b282cc53f20b1) (w 0x123c21d894f09fa 0x2bdc429861712a6 0x27844a24cad9dea 0x14b283accc320e7))) (q (q (w 0xbc6a250778a12 0x6aa83cc3210a66 0x6e41ca83a90562 0x157431b42b1836e) (w 0x41ee1aa8b890dda 0xe341d482470309 0x41141449046a0fb 0x1cf43f7905ea08b)) (q (w 0x66c6ce818f208f 0x409a83fc18502aa 0x42064be905ba0b6 0x420e6e290670fee) (w 0x415a842c4090f65 0x61282bc73d0fde 0x2cc449650878b6e 0x174c6e2873d0fde)))) (q (q (q (w 0x409c0b28b24a113 0x174c6e290892096 0x266c4834b258272 0x11962329032a04f) (w 0x412e6ce895920bd 0xc74083908b8336 0x370c232825ea11b 0x1ef41da819b1b3a)) (q (w 0x1fdc3f7897113da 0x16542db9067075a 0x1fdc4be902688cb 0x423e09c8d9d20be) (w 0x1a943588af51711 0x1bb430386b495eb 0x28fc1c68cdca123 0x183266ecd9d0356))) (q (q (w 0x2fa2849c52b0dc6 0x1a8c84985270c12 0x2bd418e8e172122 0xc5c2938612a123) (w 0xc843048532a127 0x1a9c5c486ed2126 0x424657a90910d5e 0x4234844902511d5)) (q (w 0x42240c850258272 0x412c475819b0122 0x424e09c8107211b 0x2dc61568b710751) (w 0x41fe1c6807120fd 0x3714844905b20cd 0x6f45b8907f20cf 0x18242ba850b0a0e))))))) (q (q (q (q (q (q (w 0x14cc296800b07a2 0x1ac45dd90930642 0x424481282d305ae 0x1bdc47d81390ba6) (w 0x14a43095025a0b2 0x18244d55093862a 0xab42ba83b30a62 0x119483f509597e6)) (q (w 0x6fc0f0800b212a 0x6f408090930646 0x139426d86ad164a 0x23ec09c85d30986) (w 0xd541a590590dee 0x4e48464465a04a 0x15d428486b4a11b 0x14cc29683d10c16))) (q (q (w 0x4e42e984650646 0x4234083905911f6 0xf4637b902506aa 0x3714844905b0bad) (w 0x142c28381bd20fe 0x14b42ba800b0a6a 0x1ac41888c171776 0x41c1e882d70d5e)) (q (w 0x40941a58355211a 0x1bdc47d81390ba6 0x3e5c0d543d1a0b2 0xab42a983a9071a) (w 0x1a9c0de8b8920f6 0x9441aa8b5305a6 0x416447d81390ba6 0x41c83c446587a2)))) (q (q (q (w 0x9445a986b1211a 0xf4482c86f711f6 0x66c847460b88ca 0x279c55c84c3164a) (w 0x416447d82510646 0x1194846810707a2 0x6148404b258dee 0x176c126824b0fee)) (q (w 0x213c156847b148a 0x423c0cd9066849b 0x142c28381bd049a 0x14d40b885750762) (w 0x14cc2968d4507a6 0x42340838b250d62 0xf44232860b0696 0x23ec09c85d30dea))) (q (q (w 0xac2126d0590dee 0xc8408390912116 0xf461a885d303b2 0x41e40ff86ab0dd9) (w 0x38fa1e9c31d0642 0x14d44ad84658566 0x2bd472083e10a56 0xf4c083812d0dea)) (q (w 0xd442e982b10336 0x66c15843d387a2 0x97c82290328c17 0x417c3fb89ed12fa) (w 0x1ac483c495b9b3a 0x182c8258107063a 0x9341a883d107a6 0x416409c85d311f6))))) (q (q (q (q (w 0x176c7e58874849b 0x21a441c886e87a3 0x1c8c0c883d38106 0x2bd61e887f712fa) (w 0x4192592c165120d 0x30bc720c38d0496 0x6f4353907b055a 0x9448488b5305a6)) (q (w 0x4e48278af49f97 0x2bdc58e8dcaa04b 0xbfa6e5cdc52112 0x31d43518a8501fa) (w 0x41161c583a90d0e 0x3914825cf5f0751 0x42144345045a08a 0x64403e808308f2))) (q (q (w 0x416e2e98dc52112 0x295463a89511ae5 0x2c8c82d90451c36 0x9445a9831b07aa) (w 0x1bdc47d81390ba6 0x2dc26b9c24d20b2 0x35748128ca90c72 0xb4c18b86af037a)) (q (w 0x3f2c37a8d73057e 0x1bdc126905911f6 0x1a3a6b9c1070272 0x40965c989d1088a) (w 0x372a822c4a9056e 0x174c7e58d730336 0x1bdc12688fb0272 0x21d26b9c10720b2)))) (q (q (q (w 0x386c49d4fcb8106 0x41fe3588b20a0cf 0x41fc0f286b11589 0x14c2840c31d0642) (w 0x35cc8405085997a 0x93482c825111f6 0x42060aa81849ae7 0x11ec1c6807112da)) (q (w 0x24ec82d850b0a0e 0x38146ad90450aea 0x2c0de8b810a6a 0xf546ae86110d5a) (w 0xd2c09c85d304a2 0x4b46b9831506aa 0x1bd408388fb0256 0x142e82c86f7049a))) (q (q (w 0x2de26adc4db1509 0x356c35a852b0a12 0x25b2844c5d31276 0x29146be8155209e) (w 0x11a40de800b055a 0xec45cb847b08da 0x422429486b50d96 0x4e465486391f02)) (q (w 0x4ac09681070696 0xd5418986f50be2 0x38342209086a113 0x61422485b6a10f) (w 0x1c4843847900aa 0x6f4080838d0016 0x94449d905b14aa 0x372a82dc1390ba6)))))) (q (q (q (q (q (w 0x6126e5c1390ba6 0x2c559838d00e2 0x14442868a55037a 0x416c29486b50d96) (w 0x66c08388fb0ba6 0x142c2f890891b96 0xc4c47d812d0256 0x1bdc82c8251020e)) (q (w 0x1bd46b983550696 0x2c8c191450b849a 0x41fc1ea90451ab6 0x2c8a822c6f51642) (w 0x279c56283d71ab6 0xf4c0c74d5b8646 0x1fdc0aa897d0e46 0x11a452285db1afa))) (q (q (w 0x2e5c156847b08da 0x2c2ba83b1037a 0x14cc2968ac50a6a 0x356c15f82d70d62) (w 0x32a48228dcf1f02 0x1bd409c85d304a2 0xd5447d850b049a 0x416437b8d730696)) (q (w 0x3294356897087a7 0x2b1637a8b2107aa 0x258c652d04d07a1 0x386471e85749ab7) (w 0x279c0028d530136 0x66c8344d7d8646 0x1ac429685351c7b 0x1b406550458ba6)))) (q (q (q (w 0x356c8228d7ca0b7 0x142c47d83d3158a 0x4e42e982510dea 0xd5412686f720b2) (w 0x1f44ac43d39ae6 0x149c71f8a5307a2 0x2d7c0fc87530a6a 0x1bd41a881b70ba6)) (q (w 0x1a9c5c443d1820e 0xafc2328af50a6a 0xf4608386f507a2 0x25f4285cfcb0321) (w 0x14ac29a85db0fee 0x1d4e425847b08d2 0x1cfc4e68f991245 0x1d4c030807d0322))) (q (q (w 0x18a45af82bf0d62 0xdf40c1817f03fe 0xacc65483a914be 0x174c1a8860b0562) (w 0x9440db86f5044e 0x20c0b2886882ff 0x25f4158c191031a 0x2c0bf8ca50fee)) (q (w 0x23ec096812b07a2 0x93437b9059020e 0x4e41e983510c16 0x1a9c6f7417f8ba6) (w 0xf4637a8465049b 0x7e41e88a5f1ab5 0xc7419081d903fe 0x174c37a860b02fe))))) (q (q (q (q (w 0xf4c1a881b70272 0xf461d8857482ff 0x30bc13b8f1b11d5 0x18947488edd05f6) (w 0xe2c72c43d386aa 0x6ec15d81ab08cb 0x1d4e66e81bd0577 0x9441e9906f0336)) (q (w 0xd540bf81390ba6 0x30ec5f443d3837e 0x41f24acc6251932 0x6ac0de81010892) (w 0x15415d84c114aa 0x10a44e88ab1012e 0xf4c2e089590016 0x174c37c88fb1dae))) (q (q (w 0x385c0bf90590272 0xf4e1aa825116a6 0x189466b852717d1 0x85c048898e92b3) (w 0x1d4e1288752958b 0x6fc4918ac511d5 0x34ba562c1071c2e 0x1b240058b890a4a)) (q (w 0xac49d82bb14aa 0x109c04b8ab095eb 0x25641ea8af50016 0x1bec56288fb1dae) (w 0x2d4c01583d30bea 0x4e42e982511c2e 0xd54083817f20b2 0x3240cd8de287a7)))) (q (q (q (w 0x194432482bb00de 0x184c748800b1876 0x256637c8b8906aa 0x24ec6ce90570321) (w 0x256483d82b70d0e 0x94447d812d0a4e 0xd5437681070ba6 0x29324accb890a6a)) (q (w 0x2bd64338ac58106 0x9742ed84872051 0x27543f7902d16bf 0x36740c887430e7a) (w 0x41ec15b86871276 0x23ec09685270c26 0x9dc29a89590bea 0xbcc6178b890dda))) (q (q (w 0x37c18b82dd05de 0x4e4128835507a6 0xf4e083817f20b2 0x256609c8da52085) (w 0x38f2652c7470561 0x2e9c6e64cdd8ba6 0x4e437c8ca519ba 0x6aa652c3d3020e)) (q (w 0x28fc13b83a91ebe 0x4e42e990711b3a 0x3d7c8324d2f820e 0x24ec34386810752) (w 0x94447d83d518ea 0x5fc2fa90590272 0x106c2384d5b8056 0xea4304824b0cda)))))))) (q (q (q (q (q (q (q (w 0x12a415b8f810d1e 0x5fc37d8d2f1ab6 0x174c3a94d2f837e 0x6fc08390710272) (w 0xf548338c748ea7 0x2eaa6adc25115ea 0x27426b9c19b1ea2 0x32f42958e1b0b1e)) (q (w 0x356c6b983d518ea 0xac69787530df6 0x4164128831b16a6 0x32942fa83d3020e) (w 0x357447d475382fe 0x2b144394d2f8bea 0x1d1c2854ac58a9a 0xfec065450b820e))) (q (q (w 0x1b44b2847b08e6 0xaac0058427012e 0x41c482781bd19ba 0x142c6b9812b025a) (w 0x416409c87530696 0x24a21fdc3d3020e 0x142e47585db090a 0x1fbc816895916bd)) (q (w 0x6443a1873d13aa 0x164a3a9c1071b3a 0x2c425895982d2 0x11ec49d83cd0a52) (w 0x37c2eb85db0b2a 0x2bd40968963158a 0xadc3a98d2f0df6 0x4e42e982512082)))) (q (q (q (w 0x9dc189810720b2 0xb7418b8fb31cb2 0x372a189c17f01be 0x4b4005906f1e92) (w 0x35cc06480bd0336 0x396465283130576 0x37c18b82dd1f66 0x94408383d307f6)) (q (w 0x5fc82c81390ba6 0x39b43128edc8627 0x41e21e9c35505de 0xbc47d8b231972) (w 0x2e247488d630d0e 0x6f417982d11d3a 0xf4c61782ad056e 0xc7419082510df2))) (q (q (w 0x143436443d386aa 0x39c83e85331fba 0xb7430480e301b2 0xaec0d58edd037a) (w 0xd54190831d1f3e 0x154c58c85328577 0x3a745c4860911f6 0xc7419082f305a2)) (q (w 0x14cc47d43fb86aa 0x3b7416e860901ce 0xc841e98f9f07f6 0x3b721e9c355063a) (w 0x27aa1fdc3551d3a 0xadc3438b231b3a 0xb741778c2f04ee 0x94463e8007005e))))) (q (q (q (q (w 0x32422a4753837e 0x6ec1778669185e 0x30ec16e800b00de 0x14c4073858f0b12) (w 0x1bec1aa831d0a66 0xaec0f0860911f6 0xf4c1fd87531f3e 0x9441aa831d0642)) (q (w 0x3cac46f406f8ba6 0x97c13b904a8577 0x1fdc4f6897d1dda 0xf4e09c8d9d20be) (w 0x23ec59083d51a79 0x2c823a9c31d05a2 0x1d4c16e88fb01ce 0x2a123a9c6f9063a))) (q (q (w 0xbc59188fb1aa6 0x9441e9875303ca 0x4e482c817f00de 0x1be41898321037e) (w 0x39c3cb85328ea7 0x6f416e88fb16e2 0x1d4c15b83a905de 0x4e482c817f00de)) (q (w 0x1d4e189831d0642 0xbbc72c827713d5 0x367419081bf063a 0x18245b881bc93d7) (w 0x1c27181e50a66 0xf4c4f582dd11f6 0x4e482c806f04a2 0xc4c19081bf063a)))) (q (q (q (w 0x85c6b743d382fe 0x1a1c63a49eb91e6 0x784005842713a2 0x7946bf8cf0958b) (w 0x396413b89eb158a 0x6fc12882ef05a2 0x2c840f249eb8bea 0xb7447d800709c6)) (q (w 0xc8412886fb13d6 0x182434549eb863a 0x39c12581e50a66 0xb7447d8395000e) (w 0xadc0cd83a905de 0xc843a989eb07a6 0x5fc1898251063a 0x61c1bd43d3a0b2))) (q (q (w 0x8344be87231dda 0x176c0cd86570fee 0x12e4302908d0856 0x1a3c3458b2108f6) (w 0x6f41568665148a 0xfdc29a85750762 0x39c15f85330a5a 0x174c61983230012)) (q (w 0xf4c1a586f911f6 0x4e40bf831300de 0x113425c4753a0b2 0x8345fc868f049e) (w 0x9841568665071a 0x27b44be8eed037a 0x174c82f8d9d0fee 0x14c427f8a8493d7)))))) (q (q (q (q (q (w 0x2b1659083d51646 0x1c55c8d5309d5 0x9444f58ac503ca 0xe8c12749eb837e) (w 0x6f403682210cca 0x1374299406d856e 0x1a2c25787970766 0x2c0de86650d1e)) (q (w 0xd2c0f08fab00da 0x19940de406d856e 0x27ac15b806d148a 0x1bc37c88fb0ea6) (w 0x4e482c817f0626 0x374a036c3d30696 0x164a3a9c5f51aba 0x373c34886fb08d2))) (q (q (w 0x6f415687531a8a 0xfdc2ba85070762 0x38c07385330a5a 0x30cc19180070012) (w 0x14cc304869087ef 0x42541d884d90972 0x94456281bd055a 0x17d45f981390ba6)) (q (w 0x14d47d18bfa8ea7 0x1364299852d0c12 0x4e42e981bd212a 0xfdc37d87530bea) (w 0x1d4e2e981390696 0xab429884ff1629 0x373c0de802f1572 0x23ec1fb875303ca)))) (q (q (q (w 0x9441e9834b00da 0x5fc189806f0ba6 0x420a036c13920b2 0x174c83443d38336) (w 0x20c4cd890287ef 0x258c2ed8875092a 0xfdc0cd85db8e8e 0x23ec29685350df2)) (q (w 0xc4c619832301ce 0xfde036905902fe 0x6fc2e983d312b5 0x5fc189806f00da) (w 0x27421e9c13920b2 0x32f427f865112a2 0xf4c59083d50a62 0x1bc2e986f911f6))) (q (q (w 0x4e482c817f0626 0x23aa1e9c3f700da 0x13fc58c47478122 0xbc47d8ab90a62) (w 0xfdc1e981e5000e 0xf4e82c831304a2 0x1bc4b1904d0a15 0x5fc09c90590626)) (q (w 0xf5484243f780da 0x23ec2fa83f70a17 0xc4c037806d07a6 0xfde09c905902fe) (w 0x25943a9c49510e9 0x3a2437049519252 0x248a4adc853129e 0x9dc6b78963842e))))) (q (q (q (q (w 0x1c16e82ef0752 0xc7419081bf03ca 0x256c49449eb84a2 0x413c562c92d1573) (w 0xf4c1fb89eb064a 0x4e4189806f00da 0x2742036c17f20b2 0x386c5c08c271e8e)) (q (w 0xf5463a8cbd12e2 0x3b146b1406f8c76 0x358a189cc331afe 0xf4e5148c33005e) (w 0x1a421fbc1b91fc9 0x6e471a81ff1f46 0x1b41a882b302fe 0x2664817826093d7))) (q (q (w 0x27044f688750106 0x176c37c898d0e9a 0x27ac09c85d30c16 0x5fc0dc8e35037e) (w 0x14b22edc06d06a2 0x29340838d631452 0x390c5f488730106 0x94471a81d703fe)) (q (w 0x14d41a883f70372 0x176c2a683510c16 0x5fc09c85d300da 0x4e66d288ea80db) (w 0x3b7a0bfc35107ed 0x14c22edc3510372 0x1c94531460b87aa 0x298e0b28bcc93d7)))) (q (q (q (w 0x24457ac16511bd 0x27aa58ac191031a 0x7e41d44b198c2e 0x25da5afc31b16a6) (w 0xbcc16e4bcd87aa 0x309e3148a5e97f7 0x3572652c1b70566 0x149c5734cb99646)) (q (w 0x1a9c3764cbd805a 0x55c041874499bb 0x65c0d088a710ea 0x2bca036c06d111e) (w 0x18945f447458242 0x34be29e88fa95e7 0x34f681882fb185d 0x6dc1028395185d))) (q (q (w 0x356e6f88e349aa7 0x24b26b9c02f03c9 0x20c80e4d7d8a7a 0x374e7358b529b97) (w 0x378e58e89451131 0x23ea71ec0830b45 0x32be39287ef195e 0x25424d7c9af04b9)) (q (w 0x37147b54d2f9a5e 0x2a060db8a809c87 0x2a721c6f91c85 0x39544b24e6b884e) (w 0x222429f88f49d8b 0x3b7e35883229dbb 0x2ea756c20b1d59 0x94479140bb803e))))))) (q (q (q (q (q (q (w 0x36862e68da09e37 0x3d6a6ecc5c91bb1 0x172c5ff4f238e12 0x3a761a78e9c97ff) (w 0x262a771c1b91dc5 0x170c597498b8e12 0x2cbe3188fbc8b87 0x12ea6f9c7011be5)) (q (w 0x173c6d644bb89fe 0x3cae1d78f789b5b 0x2caa2e6c5cd1829 0x1c0c3f845cf8b9e) (w 0x270e38589c28fe3 0x2bb22e3c5c71e41 0x17446d245bf8b7e 0x2cae2e88f7a95db))) (q (q (w 0x170a60ace0f1961 0x17246fd45c38e06 0x314e1fe8c529963 0x16ea6d2c0e71c15) (w 0x1c145d145bb8e0e 0x37ee1578f969747 0x26025e0c5c91781 0x121c23145c98b92)) (q (w 0x12fe1d784be9303 0x11e2705c2430379 0x3ada528c47714a2 0x383e6e781b906a2) (w 0x388e18e8e2320f1 0x55c44189b31135 0x20c61249b3821e 0x418c0ab885d10ee)))) (q (q (q (w 0x241a75bc74d12fa 0x55c7944f2193ca 0x3ca644b898d0e42 0x3d1e439854310b5) (w 0x67c0d381a51d6d 0x29344d9818e9d6f 0x21ac041898d0e42 0x226a4d9c06d072e)) (q (w 0x6840cd888320aa 0x23bc4c687211366 0x3ca475b89b380da 0x26ce4d981a7033e) (w 0x368275bcd1115e5 0xa244374f298f86 0x164a7a4c217205e 0x1642c94f5b89fe))) (q (q (w 0x229c0418d209ed7 0x36827bcc875120e 0x3ee44594f7b8912 0x3e5e1a889b30372) (w 0x2f2a7d1c19f0729 0x34bc4894bcb82b2 0x22cc1d482a51a5f 0x25427d5c92d1366)) (q (w 0xc9456249519c42 0x3aec7d583531c42 0x26cc4598f970bea 0xa94697892c958b) (w 0x66c7214fab8752 0x3eac1a9891312a2 0x25464d988b3158a 0x1f41d38ccb1a99))))) (q (q (q (q (w 0x2b163298a3104da 0x223c721c15715dd 0x2bba7d5c8a711f6 0x3ef647a88891b52) (w 0x3eae4c687211f55 0x25447eec1a5033e 0x34be0d08d2e92a3 0x3d7e4968f5f1f56)) (q (w 0x3eae4539055111d 0x3d7a7f2c1dd20d5 0x22ca4a8c9511f2e 0x3f744a84f5f9f3a) (w 0xd4c50288b292a3 0x2474737896a9f2f 0x25944894fdd9246 0x27ac30a869108f6))) (q (q (w 0x23e4612888ca053 0x90c138807d2052 0xc941a58a45037a 0x2a644598a05054e) (w 0x26cc4a88f971c42 0x184c2368db8984b 0x90c7428d810d1e 0xd2c1368273037a)) (q (w 0x22cc50281dd054e 0x25444d98a99184a 0x39967328a44984b 0x39ba7cbcec51225) (w 0x241c23d83b515d2 0x55c2df896d163e 0x23ec453888f021e 0x29141258e651226)))) (q (q (q (w 0xe8c5418e21074a 0x6f22dfc951184a 0x16fc1c5838d1f72 0xe8c4d988b31fca) (w 0x39e47d345bf984a 0xc661398e330632 0x2c7e138864f0e1d 0x2c7c04f87450015)) (q (w 0x399418c81db1f2e 0x3f94522824b072a 0x1006200803c8633 0x2c7e47d8d7d1225) (w 0x92c1ca8f710632 0x6840cb8a83148a 0xe944598fe50b7e 0x25444d98c250746))) (q (q (w 0x34e42fa8d808633 0x28dc121821f014a 0x16fe13682731c66 0x293c570858b1bed) (w 0x1a444278797075e 0x3f7447d4c259d5e 0x199437d8c251256 0x6fc73b81dd0cce)) (q (w 0x2a6472c81bd0b7e 0xa9c0d381a5033e 0x254418c89b31166 0x3abc6c786908b7f) (w 0x193c73c80a515c2 0x193e13682731c66 0x2ba41d78a4f1cbd 0x3abc34887970c72)))))) (q (q (q (q (q (w 0x39bc0428a269533 0x23ec43a888f11d6 0x398a6bec54315d3 0x193413880a50012) (w 0x3dc432781db1532 0x291412583951cca 0x16fc1d18fe51506 0x6940d388b3054e)) (q (w 0x26cc4a88319033e 0x16fe04f8e9e8633 0x1bdc6e28af71225 0x32ba327c3191c42) (w 0x251448149519326 0x254448449938c2e 0x1c8436c899311e2 0x1c944c686b7107e))) (q (q (w 0x4c437b80f505fe 0xc6c18e81db020e 0xe9c32789ff05a6 0x26cc18c88b3054a) (w 0x33ac43940f59c42 0x388407a8911124e 0x3d64d988b3054a 0x1bdc4c687211bc5)) (q (w 0x6f4169831d020e 0xa7c1d380f5033e 0x26cc18c88b30532 0x101c5288e9681eb) (w 0x180423d8495076a 0x247443a86170cfe 0x214c4108aad1252 0x99c0a281490e4a)))) (q (q (q (w 0xb4c18d831d037e 0xa941d382771402 0xc64459829f0c6a 0x24b407a81a51366) (w 0x774357831a81eb 0xe9c14f80f51d76 0xe944d983191166 0x221482a889c81eb)) (q (w 0x32b4489414591e2 0x193e24987aa8c6b 0x24744968e210c69 0x23ea4a8c6931252) (w 0x1c844a8819f1f56 0x34ba4a8c319131a 0x25464a8892d034a 0x3aec3578ccb0645))) (q (q (w 0x9cc03e8f9d06a2 0x22cc07a895103ba 0x399207ac3191366 0xa9c5028a831c3a) (w 0x39940ff8d0e92a3 0x1c84813499394be 0x9c403e898d14a3 0xa9c4c98d390486)) (q (w 0x1bd44d988b30dee 0xc8a54cc31901ea 0x77413984b31cea 0x25f40c84caf854e) (w 0x1b844964ceb908a 0xc8c710810719d6 0x2c05282d7146e 0x185419280bf195e))))) (q (q (q (q (w 0x1a3c7ce822900fa 0x9b471982730d16 0x22cc15381dd1cae 0x3d437a89b31532) (w 0xe344c94a998632 0x22cc1538a0512a2 0xa9c7ce4ceb8dea 0x2a641a98ceb1166)) (q (w 0x3d64d9831901ea 0x244c0d38e3d10e9 0x2e1418d431980da 0x2a6614488749367) (w 0x24a25c2cccb0639 0x1b448981a71532 0x56461643198632 0x2f3e1da8bce9533))) (q (q (w 0x374a18cc3191165 0x3212616ce3503f2 0x196c24980130d72 0x293434e8b5d0bfe) (w 0x179c6f98da30cfe 0x248c48e8e8910ea 0x208428a81071256 0x24a44298aad0e4a)) (q (w 0x3942249c85114de 0x24ac491891d1d12 0x124c61981bf1a5f 0x3d415f82d11252) (w 0x2ab44ff82a504ee 0x1ed41e3449390a6 0x20467985ff07d6 0x21c42f3896b1fb2)))) (q (q (q (w 0x2ab4492891f122e 0x34bc5d58a4d10a6 0xc7418d8107037e 0xc6415285150926) (w 0x24b407a8853155a 0x39c5f586008633 0x38d416e81bf062e 0x2ab44d9849385de)) (q (w 0x247474485e710a6 0xea449589291246 0x14c218cc31901ea 0x67c1da88a7207e) (w 0x413c2f3891316ba 0xd4c07a892b1246 0x214c556874d12fa 0xc641928ab90a6a))) (q (q (w 0xc66496891d1252 0x67c0838b1d114d 0x27b412d81bf0642 0x69c43a47b592fa) (w 0x258c48987b50512 0x241a3dac74d00da 0xb4c37b831d1f36 0x413c31a49b393fe)) (q (w 0x55c7d046359226 0x1d34391897d163a 0x65c0cf863497d7 0xea41be8beb114e) (w 0x1d344be86931366 0x247418c87b51166 0x1ed61d386359252 0x2a246c48d0c9d)))))))))) (q (q (q (q (q (q (w 0x23ac0838cf113e6 0x1f40428de31166 0x67c81388751ef2 0x325448986f7034e) (w 0x2c644be8535209e 0xc6407a81bd0e9a 0xd441a9834b064a 0x24a448e87b50c6a)) (q (w 0x99423a4319925a 0x40c461646359ad2 0x6e40db83948c9f 0xea42498b530f6b) (w 0x69c48944938c9e 0x22cc249806d0c9f 0x124e48e8853155a 0x26ce4898dc516a9))) (q (q (w 0x1e241bd83870435 0x1c5c18e875d057e 0x1fc04081070212 0x694813888f163a) (w 0x1d34391897d1366 0x26ce453890702b6 0x223c4898dc51661 0x26cc43a81a1034e)) (q (w 0x18f424982510df2 0x1bd449487250fde 0xc6407a89291d12 0x22cc10f82708927) (w 0x63c03e80831367 0xe9c0d3887502ae 0x1d34827897d1226 0x24a445381bd12b6)))) (q (q (q (w 0xd4c1a583250632 0x3ee2249c49306a2 0xa641d4495b8372 0x1d4c33f4b19871a) (w 0x6f41c583a904ee 0x1b4459895b1632 0x1f44cd47538c2e 0x66c3a989129663)) (q (w 0x24a43928821033e 0x67c4894753923a 0xd4c370904f16ab 0x1c9441f8753064a) (w 0x1bd424989291d12 0x1ba18cc92d0632 0x31d46ae850b03fe 0x25fc81d85a280df))) (q (q (w 0x244c0d38d9d0e9a 0x124e03685f500de 0x1f42f08ccb0a61 0x1bc3288ab108e2) (w 0x244c0d3903d07aa 0xc6407a84930df2 0x2caa249c8b300da 0x229c475887502ae)) (q (w 0x1da2d1c5f500de 0x2ac42388d91089a 0x194432481bd049e 0x40f41ea806f0ca6) (w 0x244c0d385a30df2 0xd2c1a883a70746 0x3d4459806d0926 0x2b142fa40778632))))) (q (q (q (q (w 0x5fc03b81dd1d76 0x55c1bb40778632 0xa2404189ae82ff 0x244c0ab81a710ea) (w 0x1b449488a712c6 0x93e03b86f51166 0x3e74357829f0c75 0xc8a1d1c1dd0636)) (q (w 0x3aec71986af1766 0x7741d18351074e 0xc6407a8077049e 0x21d4810890680ef) (w 0x24a449188a711d6 0x1b45aa8076849f 0xa7c7ce44939166 0x1ef474345a386a2))) (q (q (w 0x370c47587ef0b76 0x172447045bba0be 0x16ee2dd886b11fa 0x240c6e1816512d9) (w 0x16542dd890d1286 0x27c02a804f030a 0x38d40838bb305e2 0x67c0cb8d4d0636)) (q (w 0x9dc1d383a5054a 0x1be4518826d00fa 0x3aec03b85f50ca6 0xc6407a81dd0b46) (w 0x38cc5d940778926 0x1abc1d18323074e 0x7742d18ebb00ee 0x1de18c80f50926)))) (q (q (q (w 0xc66459806d1225 0x21d21d1ce190645 0x67c0d388a71b96 0x22cc4c687210632) (w 0x124e26c8dd08633 0x32e22ddd01d114d 0xeca31dc3d5094a 0x1be42d485ab1bea)) (q (w 0x6e41a88a808ea7 0x1d5c00081d09287 0xb8c0f587270ede 0x20e41bc8261046e) (w 0x27344ea8217133a 0x60b2873f0e86 0x6ac70780bf0d21 0x90c1a9831504e2))) (q (q (w 0x29144c989511cae 0x2a1a9c2a71286 0x3b5c75a81ab012a 0x9c47b8834b03b6) (w 0x199432681bd04da 0xa9c4a18a4506a6 0xd4e03b80f50632 0x309470784931a89)) (q (w 0x395c33381db062a 0x291437d899312a2 0x124e0d282a71286 0x3dc41a5807d1709) (w 0x372432681bd04e2 0x250c52283530926 0x3d403b8319054e 0x12e426c8dd486a7)))))) (q (w 0x383c34889ad0766 0x199c72b8271062a 0x264c69c8b190486 0x256a249c2a70df6) (w 0x11940de44b986a2 0x67c0cd84930cca 0x3d425c8a4506a6 0xd4e03b8319054e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,710612040883729943690815594510),(1,220453289410566),(14,127242025229758921382625287),(17,569517707961641409315949715604),(38,126033247002113479417102347),(54,7121267441558950232111),(55,74962330121229603585056975),(58,774704907479539853),(59,9150666030585660571742),(83,113261375783055),(84,117659959230615),(93,114910240563337),(120,5679292589441038684265956960772106),(122,9150548936995348938846),(143,118477903405421912725274630),(153,12618009843415447429145),(154,12618090910408166268998),(156,927811898291118102),(162,86446682568575984750870622),(181,10470252679),(182,14631010459),(183,123709286916303),(184,14631002247),(191,172627352502301),(201,3468258124926527127566),(218,222104838832168),(225,31131758528153741401669642),(228,13651113095329869389879),(248,891425031574052344718489616454),(259,109413823348873),(260,1040455771153162409),(277,39216972464638634777536187064275566730),(294,75264598469620855723155623),(295,8855491117553982603408),(330,33851841631294956146851856),(344,10552519474051776110614),(349,86446239810682817740390447),(364,103916064104594),(393,599232499923529774631753007250),(396,869295345074438238),(412,1441222253865246745),(418,84629271881429188815798289),(425,74962330076172713704030302),(456,12886450332),(457,4746653366473757432139193024839814),(465,7969961814379671502983),(469,220457719136328),(485,14462706768234112671750),(488,9150593986187239162008),(489,73148498539327906527953046),(507,1089998115766198441),(509,9187568547373482696854),(512,8892123369431062618246),(514,1049431081818857606),(520,27506272503543844001349638),(552,8302030241398298624139),(553,1085496168627699853),(582,1824019977129828369),(590,579421832554398342737652990090),(592,1121528814205788361),(598,123709286916241),(601,96768768532615),(604,1089977224978096297),(605,8855450582408893153424),(606,1080987069898670224),(607,1008923428546789520),(610,27506272503542194532073478),(645,74962256293718162583183510),(679,36271058496239748084465688),(687,119311441690777),(690,123709622419609),(693,132502963167313),(695,136903761952921),(700,4722803383716654276633),(707,66801232180508277658476742),(720,1837521980522823709),(721,1040437629077020841),(727,121510733349021),(728,136904767873081),(730,123709890822301),(732,123160135155868),(733,157240632524814),(735,8671005660219421614219),(736,9187568539678377894089),(737,1585333595798102089),(738,53330676514872),(739,827014676888993628745944915982),(740,70374851731473),(742,1288077327485755417),(743,396364600662482970),(749,9187568552321285021865),(757,7342514559495806952394095774220328),(773,1040450275608486038),(781,21270102386402158194595728658383888399),(782,13208413748962376736809),(784,36271648864101102147436584),(785,891425031574052344718489354278),(793,1085495617529675945),(794,584378731421040985658298343599),(797,596756922740577786780485795984),(807,12953198688),(821,1080994218401956011),(823,131957301846188),(827,316949224232501754411876884536),(834,8892398111550401233038),(838,8892375592454766067885),(853,16443400371),(862,931043344366741608341088698420),(863,112443752355270242096021554),(869,136355885252793),(895,28455207006),(902,213856219643910),(903,8486466158039661658246),(904,216055242899462),(905,218254266155014),(906,213308745809960),(907,222652312666118),(908,224851335921670),(909,224853617901608),(910,1508763056686546982),(911,31435871654542306642878486),(912,3514655),(913,3547451),(914,27717009502),(915,216057524879400),(916,32038452888361113923944458),(917,3186959),(919,3481873),(920,1094492919233421465),(921,2351385),(922,3449113),(923,3547417),(924,3416349),(925,3547421),(926,3383583),(930,828762948898070675),(931,13824811023),(932,220455571390504),(933,216059672625224),(934,28992077918),(935,7504788693721075031186426613301288),(936,3187015),(937,1085494518890602715),(938,3186983),(941,1666395641519685651),(943,3383599),(946,166582320021518),(948,316946806048744545341571121166),(950,972895730972352647),(954,3383607),(955,2974007),(956,1364621477110136854),(959,3547447),(963,2629947),(964,576512433376870426),(965,3039547),(968,13208332681418425950255),(971,136355079839911),(973,3088705),(974,2892097),(975,3547457),(976,3252597),(977,3099395317538511470598),(978,218258695880776),(979,3318087),(980,3318091),(981,222656742391880),(982,224306009833544),(983,157236001693722),(985,50583642390550),(986,12684959900),(988,64685206127272410331078795),(990,3383631),(993,3481935),(994,3514703),(997,34457559077345613054541842),(1001,3449175),(1003,3514711),(1005,9187564032779745624237),(1006,3383643),(1007,2842911),(1010,3514715),(1014,576509136654090295),(1016,36574286124868479958515768),(1017,1292563883072307222),(1018,1396163716999209010),(1020,1544791853705740358),(1021,8195009592078595304595239553302568),(1023,279805884750263087619675389990),(1025,1508763056686776390),(1026,1414193508939915290),(1029,14462751814677760114728),(1031,3984978645766543630350),(1033,3481963),(1039,73751411801024293963628692),(1041,3481969),(1042,23287824478),(1045,287236849347309189185243791398),(1046,3449203),(1050,114363101438023),(1052,1414189112973738031),(1054,38688983926947801589170246),(1056,1585337444088873040),(1057,100949254004974105169363023),(1059,184174372413514),(1060,157783945527322),(1061,74962293200719307437859016),(1062,576514084926357584),(1063,74962293200719307437867208),(1064,27918336094),(1065,28186771550),(1066,24763916310),(1067,38689869442725882091987023),(1068,1441222253865271325),(1071,864786795631353905),(1087,117657945169943),(1108,819750799357165583),(1110,8264925050529462878257),(1112,1117021362126258219),(1116,117659959230487),(1175,14832836817),(1176,113813011112078),(1177,1612398074985767010),(1178,1360113478899417105),(1179,3383655),(1180,2629919),(1181,7674777888649368436870),(1182,2941231),(1183,9150621011629736509529),(1184,576512433712496688),(1185,1085473625350676636),(1186,19193880598),(1187,1058459725644046478),(1188,932357836364963985),(1189,2941215),(1190,38689094508318756312367118),(1191,3449209),(1193,4464634545523806421080),(1194,126458467762203),(1195,2892063),(1196,8117553796212875042955),(1197,1089972277175771305),(1198,3088695),(1199,1292603468309790800),(1200,4722911482202540408888),(1201,15703859243),(1202,576514084926324816),(1203,25390246351217788077613065),(1204,3481959),(1205,38689869460746878073749542),(1206,4722803380417380696086),(1207,100617260548153),(1208,9150666051479267770566),(1209,134704336044232),(1210,119311240405195),(1211,977397681265098894),(1212,72846340956976084891861126),(1213,116562259992721),(1214,3547423),(1216,100948885029553636389298190),(1217,7464226349789387355817909219360840),(1218,4021867631414115401768),(1219,11142297321521979711530),(1220,828762948495392903),(1221,1441214007528063023),(1222,28723642462),(1223,3468199578132176617486),(1224,1080949679992610877),(1225,74962293200719305290145964),(1226,96722109052218387995303992),(1227,101167351095319),(1228,12987016787982040104977),(1229,19193880590),(1230,1360145914559586318),(1231,911162559004888571988586995760),(1232,1020099166546597750554042572848),(1233,7637848342013284106256),(1234,1013423728900579470),(1235,11437526296992653131814),(1236,1085489020191482032),(1237,132506722082992),(1238,118211527385238),(1239,3468204084480851525646),(1240,101717040849042),(1241,1058442681066307630),(1242,1121528814205984944),(1243,1040449725315334286),(1244,191870416814152),(1245,1044962122311065775),(1246,1121523864993988761),(1247,38689094508320955268513809),(1248,3514721),(1249,29319919527915765427994653),(1250,3449143),(1251,986374640459989126),(1252,12802616901239355179088),(1253,28413151371721600210911258),(1254,3416379),(1255,2580767),(1256,1040449725382910154),(1257,1040432131049119914),(1258,3481903),(1259,1753183),(1260,14362984543),(1261,2629943),(1262,1292596318665228310),(1263,1292563883072208918),(1264,2810143),(1265,3468384250458057949206),(1266,4243161012903637884942),(1267,8486326530506415587462),(1268,20335034462),(1269,4722911475605470642232),(1270,3547439),(1271,1950085030084919310),(1272,2810191),(1273,792729753295634571),(1274,1040432131183337622),(1275,9150593984536427307062),(1276,1121530462063755417),(1277,986407080079573139),(1278,9150593972441799458873),(1279,106114953126063),(1280,106114953125934),(1281,213310893555784),(1282,1085473625686343855),(1283,4243021383170227748886),(1284,26296350433632499542474777),(1285,2892111),(1286,3416411),(1287,2842967),(1288,34760011924706101771681818),(1289,4464630010033173897230),(1290,136904835915888),(1291,136904834941030),(1292,968388282987126926),(1293,36573880323514957748928556),(1294,123709084794958),(1295,106114751266862),(1296,2744607),(1297,360331405596770321),(1298,65289927187888124550340744),(1299,396364600662237198),(1300,1035943925054292115),(1301,106114683740217),(1302,14631485535),(1303,1044962120432017583),(1304,1040432130981970062),(1305,21542994014),(1306,10469515325),(1307,8892344067255361183910),(1308,13208413754460270542886),(1309,8634085096041432768608),(1310,534855084556336815274632355976),(1311,3468204084480583057422),(1312,972895731307430035),(1313,118211795427475),(1314,9150670557827942449320),(1315,16443138194),(1316,869295345141883022),(1317,126454307012635),(1318,70375052591118),(1319,132505715417264),(1320,28791488526),(1321,72543814295617704243101838),(1322,1080987070167130256),(1323,1040445877024571527),(1324,11806492703664302841873),(1325,132502963200105),(1326,130307833077932),(1327,1085496168627437740),(1328,8486484158686758821927),(1329,83021718601819),(1330,113812742193233),(1331,4722659249834128965658),(1332,16624574905800796888285198),(1333,2029371555880986820614),(1334,1918659564040838266886),(1335,3416435),(1336,1360145914492403726),(1337,3039591),(1338,828762947891413043),(1339,936862532081139847),(1340,128654740119690),(1341,1085491220020134095),(1342,3947873475242431397902),(1343,1116998270905163831),(1345,1085473625417785500),(1346,132505379938511),(1347,85222285721734),(1348,1058466322848465038),(1349,11806492734451232464944),(1350,113643491664804369251631160),(1351,103915594293390),(1352,96218677321870),(1353,13355929156955451023407),(1354,3416427),(1355,1103514963975757970),(1356,264947581521500075432001847310),(1357,13355960682153647882282),(1358,4722848419710847303727),(1359,1080959577744744497),(1360,1080943079768596527),(1361,129205501902912),(1362,127558851551271),(1363,8302003220902328230038),(1364,972895730905194646),(1365,1013428127551529110),(1366,3449191),(1367,132506252378321),(1368,1040449725315760270),(1369,114363102093451),(1370,968390482010407111),(1371,1013431426891849928),(1372,614090803520804295285907587128),(1373,995413729243398294),(1374,1085485721589465289),(1375,8855301946026721869968),(1376,9150670557827942711496),(1377,123709622509772),(1379,16926990832651539952484374),(1380,136904298930380),(1381,119311240364231),(1382,100615380688935),(1383,1116998273120706712),(1384,121510196502728),(1385,1121529363693240532),(1386,123709890977992),(1387,8634112159971199967296),(1388,7969961829225159319755),(1389,9187577558973267247304),(1390,1058442130840731787),(1391,1914089222441615402),(1392,1085491219147604166),(1393,136905573728361),(1394,12885958753),(1395,977398780709625990),(1396,8486466157486550417496),(1397,136905573990569),(1398,70374046162966),(1399,157236001456153),(1400,133056142303399),(1401,9187564043225643098295),(1402,119860592492571),(1403,576514084926357592),(1404,4722789871818260496410),(1405,27506161805062804009533446),(1406,127007620407462),(1407,157783945461786),(1408,391846155748876313),(1409,1121520016703504534),(1410,3468240117676453838862),(1411,8855450584058294812829),(1412,130307833176236),(1413,1085497268139204777),(1414,1121528813870252208),(1415,931027632500442595834974445593),(1416,1085496168627806416),(1417,8523206506205483950226),(1418,10552519508136636571670),(1419,8670987647470515396778),(1420,869295894897729693),(1421,4722803380417313587217),(1422,157236471242774),(1423,136354475982937),(1424,1040449725517127830),(1425,7674777888649368625296),(1426,1785883),(1427,32039965665507386935296006),(1428,911193692718559914615343013959),(1429,70374045990929),(1430,1085494518957400233),(1431,75264524651099022461124785),(1432,19194306651),(1433,576512432705716250),(1434,9187577559523492823249),(1435,15200693630821596889168),(1436,995365892903387224),(1437,4722789852024635015190),(1438,8301818543626697916550),(1439,118761685926023),(1440,114363102478471),(1441,932356186828890247),(1442,8892389113150192607367),(1443,1950088878576943126),(1444,8486475169637500305608),(1445,1585329197751697487),(1446,8486466158589753508040),(1447,75264635363109005894017224),(1448,1121520017039089872),(1449,8486331036855090659496),(1451,8486488679886492393677),(1452,130307229155533),(1453,4317051569790144544820),(1454,13208413754460270772294),(1455,69520355917831526730317998),(1456,75264192600716640590872729),(1457,1612380482799722566),(1458,1121523315976364201),(1459,8560329705974331457736),(1460,1040455772629557383),(1461,576512433376804890),(1462,1121530463808970968),(1463,936862535235461255),(1464,1085495066498629805),(1465,8671005660219488985293),(1466,1080992019110232231),(1467,190221686366282),(1468,614085967264501865862003212471),(1469,75264118786712700272099528),(1470,1121530461929537689),(1471,1288079527045947421),(1472,1040450275608510671),(1473,1121528814205984976),(1475,157235464585233),(1476,1121530462130938039),(1477,1585320401054597185),(1478,508950193568432145),(1479,355825057190330382),(1480,284757342233196325944452268058),(1481,70730683825120790760251596),(1482,8634058125577939419334),(1483,1085496168627699916),(1484,1842020077893926918),(1485,224855966539786),(1486,1842129483595890698),(1487,9187573055923462799573),(1488,8966158070098450620623),(1489,544987236320862256),(1490,119861331779735),(1491,70375053156374),(1492,186368428949510),(1493,70375052623894),(1494,9187564044875917402320),(1495,100615380738099),(1496,968374535333232778),(1497,118209782145162),(1498,828762948696940713),(1499,986402681496641678),(1500,1094492920239800467),(1501,1040449725516931207),(1502,9187573055923462873301),(1503,1508769654561849426),(1504,856689267197407851383156326406),(1505,2170475350252355925755882562535503),(1506,7261402250730260869058943500255270),(1507,69521130771167260804972683),(1508,4746653365566915466453483746058440),(1509,12654889822959450636302),(1510,8523373161384681005198),(1511,118761684787223),(1512,12322934001327489499150),(1513,792729753094414482),(1514,1666466560019808338),(1515,1666466567536140370),(1516,544983389170769934),(1517,33853797224871843798024232),(1518,284758853980834210783664201807),(1519,111610229284998),(1520,30830486416546749686562822),(1521,75264524642109967228846280),(1522,1085496718383251629),(1523,7505259151439076775040469900345366),(1524,1121523865061171383),(1526,4132561606655254822952),(1527,856719797112265680849350508615),(1528,8929206035155875692742),(1529,1085494518957662409),(1530,1842015679511912458),(1531,1121523315976626377),(1532,132506990485680),(1533,134706416214162),(1534,103375480398456633684475911),(1535,1558304301049856011),(1536,972895730301067417),(1537,12322848430735546228806),(1538,1012735900909727103666564030482),(1539,127558852821063),(1540,130305953980587),(1541,3431499767861029175324),(1542,4722875442960160981071),(1543,1585329197751664719),(1544,118207567044679),(1545,1630361895557636173),(1546,886437913989574825051809439842),(1547,127008761258150),(1548,1040450275608019079),(1549,1855553419583356976),(1550,968358042658750598),(1551,118207768879242),(1552,614091105900292571479078961355),(1553,103367400792108542938767439),(1555,8892384612846214152361),(1556,1085496168560591049),(1557,1666466566462398514),(1559,1121502422705299632),(1560,75264524642109965081100456),(1561,1089971726278901906),(1562,1121523315238314134),(1563,1540294300318351379),(1564,1121528814004502732),(1565,136903762043084),(1566,1121523315976560841),(1567,1040450275608289415),(1568,8560329705974532849870),(1569,38689205292383034576945177),(1570,1121529363693281496),(1571,9187568552323835470040),(1572,1121529364297220297),(1573,8892389116998885998797),(1574,9187568538578664751284),(1575,101716906614956),(1576,1121523865061171353),(1577,136905439715529),(1578,4722888963654916227154),(1579,1121529913448792245),(1580,1612416766616059942),(1581,1121529912375042229),(1582,134706416484541),(1583,1121523865061089449),(1584,1121520016703463627),(1585,75264561576132710451806408),(1586,75264229494205337832972438),(1587,977398780709626007),(1588,132506990280785),(1589,1085496168560664777),(1590,1288081174165667865),(1591,1121530462130856089),(1592,9187573052624927908041),(1593,9187564043773251289260),(1594,1044962122311327951),(1595,8486479672687237652682),(1596,1558297154291458130),(1597,1121515068766748853),(1598,9187564044322335940742),(1599,6937391252185562137352696987500616),(1600,8929206035155875651785),(1601,8523364151436311453843),(1602,25995004526041467670028294),(1603,1842034374364004401),(1604,157236001693710),(1605,34456489031063754745643026),(1606,109415461452963107158966287),(1607,127006881923177),(1608,8855486620551492485288),(1609,1058460275534053515),(1610,1094493471136735379),(1611,1085496168627699915),(1612,9187564043225576104141),(1613,1058460275534569670),(1614,9187564044874642219212),(1615,1094493471136465043),(1616,1085495067505270953),(1617,157236270391351),(1618,1085496168560468137),(1619,113812742193227),(1620,133606837706953),(1621,414381198463385614),(1622,316949224269467305101740458072),(1623,73451135912669879444299911),(1624,12765628834750780792858),(1625,544759813907237043329574289551),(1626,1044962121035997319),(1627,1089990971155439762),(1629,1040450275608486035),(1630,119310837670039),(1631,1121523315305160857),(1632,100067437764751),(1633,12618090910408166268950),(1634,34760011924705551143452694),(1635,111225898316026437949849648),(1636,576949579437753854169768378502),(1638,62871780463817277515817103),(1639,12765570287955625000989),(1640,134705007132872),(1641,3468240117676453863438),(1642,8892375600151817486536),(1643,1121528813870399686),(1644,1121520016837714127),(1645,1121523865061171369),(1646,1121529913448792243),(1647,9187582063672540201140),(1648,9187568547375093317812),(1649,1121523863249158325),(1650,116008611299462),(1651,116009685147786),(1652,972895730904776839),(1653,74962367019220798660870190),(1654,1116992773347090489),(1655,1441222253865205789),(1656,968387729405624455),(1657,27447746566),(1658,1747432393037717551),(1659,98967926169768),(1660,1013428677374443677),(1661,1639371844329545772),(1662,1819489987075645487),(1663,792729752825897095),(1664,1085463728873414798),(1665,1085463729074946190),(1666,932356186829086859),(1667,981904030141407378),(1668,8486322025257252274310),(1669,32039412254177976394047494),(1670,1053938531213361290),(1671,1053939081573400742),(1672,9187564045425740357849),(1673,1085463728604979342),(1674,1085496716772638891),(1675,70730204160228680669446282),(1676,27506309415048039130251290),(1677,28723388481),(1678,932341891634348177),(1679,1049465169229701254),(1680,157236269916174),(1681,67707852753721205614714937),(1682,96218677100583),(1683,62871780481830024744353926),(1684,968388282986668167),(1685,4722803383716721418327),(1686,1896072624640639014),(1688,113811198722191),(1689,972895730300936330),(1690,1396179110161997846),(1691,1835103),(1692,9150670557827942441133),(1693,70428415436174596618125454),(1694,616568195125877223662843969680),(1695,73148055835488931839885447),(1696,98416425255046),(1697,70730646769481062965952646),(1698,8486470663288824971398),(1699,69521315270132641979064454),(1700,18438037404183536125165574),(1701,579422437386256546727319519370),(1702,1040432681274695830),(1703,1085495065357689003),(1704,8523413684433464967302),(1705,75264229323044360253939868),(1706,67707557569739948162424879),(1707,1630427866859126826),(1708,1040455773166289031),(1709,75264561576132708304085172),(1710,1040455773166624934),(1711,1612398074918617126),(1712,69823804979453883109982342),(1713,73148498413213370851410054),(1714,936862535235256395),(1715,5050919226832315711663304863244487),(1716,1062978720112394410),(1717,72543814313632103021019278),(1718,1878064824006098994),(1719,4722789847626051567654),(1720,1396179110161997862),(1721,1035937327380496551),(1722,977399330801049742),(1723,1044962121573064870),(1724,128107534688406),(1725,9187577545776375971992),(1726,569517103203367493799097589785),(1727,73148498413213370851410063),(1728,127008760782983),(1729,1062978719843958827),(1730,1441237651255992368),(1731,1085496166949920910),(1732,1121528813870399654),(1733,1022436975872401546),(1734,1053963823470960778),(1735,1049465171377447046),(1737,1035947225669755014),(1738,1121523865665282232),(1739,15717511525130361974661126),(1740,1121528814205796553),(1741,508950193299996689),(1742,113259361722383),(1743,136903761969247),(1744,12322888959833724805134),(1745,111225898279992691517685777),(1746,8597218682273772396691),(1747,113260167282715),(1748,131951865233435),(1749,123155772080155),(1750,391843957598208014),(1751,16107184193),(1752,23575750664013640577925126),(1753,927847080649941007),(1754,70729134109445421756694666),(1755,8892118868581959295122),(1756,8523413693231168536710),(1757,1094503917571063974),(1758,128655277023401),(1759,995415378779332754),(1760,788225053686874250),(1761,1080977169931051089),(1762,123159933321309),(1763,824254950485901447),(1764,9150670557278186635437),(1766,9150566928848098377817),(1767,9150634525731381903510),(1768,1085495068646342832),(1769,73148498417721920294600872),(1771,833266548525547670),(1772,12322906976431257542726),(1773,128759063745547435294624661513),(1774,968374537145409671),(1775,136902151184556),(1776,1067476821309317323),(1777,1288149350665142294),(1778,69517699266891400625094700),(1779,8486321992267675230262),(1780,121510666248348),(1781,7969961829223346929810),(1782,1080992019110371495),(1783,9187577558973266985127),(1784,75264561576132708304060583),(1785,13577348635934797389872),(1786,1085496168560730313),(1787,1085491220020134100),(1788,1085495067505336505),(1789,1121528812594897041),(1790,132505379938449),(1791,7637780809464317075622),(1792,1103505617925578959),(1793,4908912642396202648349303235002568),(1794,131957033476281),(1795,1630362445917470767),(1796,1121523315976298665),(1797,130304208887976),(1798,119860391796882),(1800,1013423729169260689),(1801,16644833409),(1802,15033958529),(1803,1121502422369714342),(1804,118761685573767),(1805,1117024664621293736),(1807,1117015863091470423),(1808,1117015867252736089),(1809,599232500181779688614419398806),(1810,1080981022584717456),(1811,1103483076057931942),(1812,1103497919532032150),(1813,9187451444437322227862),(1814,8597218685024632193230),(1815,130304812941480),(1816,8892267496166426804392),(1817,96768768655499),(1818,1089972277175812262),(1819,1085491219280551951),(1820,128104850071694),(1821,8929048386624566739079),(1823,1121528814071316649),(1824,72845418453126567274324120),(1825,157236001480729),(1826,1085473625149415592),(1827,132504104632497),(1828,134706416558269),(1829,1085496714558021774),(1830,1441205211435073592),(1831,9187564045974489211056),(1832,13208386729564038815782),(1833,128106460790951),(1834,113259362132049),(1835,1067481766359851174),(1836,869298094457921712),(1837,70428415458710739180142726),(1838,9187577550725185020087),(1840,40047760296415756308813478763324555420),(1841,64684320575458384507191430),(1842,74962293200719305290121384),(1843,13208337187767973437478),(1844,96768767614991),(1845,986402131471908998),(1846,599232499222449917039696265384),(1847,126457662332999),(1848,1099011914909237331),(1849,69521204589668203077222534),(1851,74962293209700666021634215),(1852,101167351849095),(1853,130303940485286),(1854,75264635363083714307678375),(1855,4746653365566915461945481910894726),(1856,75264635363083714307678358),(1857,792729752087707787),(1858,16242204843),(1860,136354877808745),(1861,936862535235526801),(1862,16322417233370934451429382),(1863,1089999768255258822),(1864,1121530463808970936),(1865,108203104088588605979025455),(1866,31133197554356918801719306),(1867,8265069165717538734161),(1868,936862533691826311),(1869,828762948898177171),(1870,1121523862846480534),(1872,1062225701984066208323351543830),(1873,104576031423285595711594522),(1874,74962293200719307169398865),(1875,7600851288121161212048),(1876,1058442681200779430),(1877,1085473625417834557),(1878,128103306305670),(1879,1085482423054205080),(1880,62871780364736984255660168),(1881,72846082653021656684552390),(1882,968375087236792473),(1883,616566986015765835073273209015),(1884,1053942371987087403),(1885,74962256293718160435437736),(1886,134706416476340),(1887,1121502422705234089),(1888,8486515703133926711498),(1889,13872496542763753201720),(1890,7600707147089931124824),(1891,1841985993033531402),(1892,15052944032347686764569),(1893,896317493198766215),(1894,8006783227888810475654),(1895,103367622207080622914215958),(1896,136903225057464),(1897,9187491977930661314694),(1898,1085481873164337325),(1899,968375087236792467),(1900,1040432681274720431),(1901,114363102224523),(1902,8855401009271242760281),(1903,1094490720210043030),(1904,1121529363692978356),(1905,1121529363625943209),(1906,136901614297260),(1907,15705260147),(1908,8486430115490425069607),(1909,14631010331),(1910,1288149350665142286),(1911,15385638485552504651823),(1912,8265123242997524987979),(1913,544988887534764112),(1914,544988887534731344),(1915,8633868956249298886791),(1916,1504246261309030414),(1917,1504246261309030417),(1918,579425458335593382413841268903),(1919,409853957524242446),(1920,1053921480796364815),(1921,409853957524242449),(1922,481935191129317393),(1923,1085495067438088337),(1924,1396163716999208998),(1925,6125438744705404038538038238920710),(1926,1288081174165692441),(1927,136355885293753),(1928,11806492730053185994799),(1929,11806492703664571342873),(1930,1819518574713471015),(1931,1121498024188764299),(1932,1008919572671488015),(1933,1080969473349263407),(1934,1288081175776452630),(1935,38689094508318756245258257),(1936,8043298378478862409742),(1937,13577312602188029632529),(1938,91282533493058971835424782),(1939,972895731106341011),(1940,15680196381248863199246),(1941,1121528813467541680),(1942,15975425339125202829350),(1943,11806461196059701379097),(1944,828762947891437703),(1945,828762948831068275),(1946,6125540256393235927987932551790632),(1947,10847144907794660253719),(1948,74962256293718159898493070),(1949,114363102445583),(1950,1040445877024596103),(1951,1914089222441812010),(1952,932341891634380939),(1953,8634008567837344481415),(1954,824255500577259655),(1955,9150269686874108518416),(1956,8855491076861515391019),(1957,986402681496150155),(1958,26105569286),(1959,1121530462734844057),(1960,117658213859355),(1961,75264524655624065786445995),(1962,1085497267669303441),(1963,129206979223647),(1964,9187573055923462774873),(1965,8117553800061904306330),(1966,9187573055923462873297),(1967,1040432681274703918),(1968,96768768655375),(1969,8486515704233438339277),(1970,9187564043226247192752),(1971,792729753094307879),(1972,1121529912375124149),(1973,8117553796209653702795),(1974,213858702778378),(1975,16309207135),(1976,1085473625216540847),(1977,1049465169229701263),(1978,1013430876934668495),(1979,162181455118376),(1980,1288149350665551919),(1981,100949475365900790123339790),(1982,130306960687304),(1983,1085489020795486384),(1984,1085495067438227601),(1985,11437526291494759424041),(1986,767614100285683728870908674075),(1987,234211372563652614),(1988,1360184397399408654),(1989,222654258888719),(1990,1360113478899441702),(1991,104575551794423928820195339),(1992,1085495068646301872),(1993,1121530462734917785),(1994,1292559484488859662),(1996,1414189110893363247),(1997,19194372187),(1998,1040432681274704047),(1999,75264561576132708304052391),(2001,1013416031715492012),(2002,13651108587333000773682),(2003,824242854582894726),(2004,1639371844329496620),(2006,508958439301939247),(2007,1837530227933806636),(2008,38689869460746878073782314),(2009,103916131229862),(2010,157236270325807),(2011,2398310943704054120463),(2013,409871000021622826),(2014,10552618591730646843504),(2015,9150404801458388541468),(2016,932341891634348167),(2017,96768164479022),(2018,3288653839),(2019,11806492703664302792721),(2020,391843957598208026),(2021,9664061455),(2022,932341341543014539),(2023,108202661326189092844003375),(2024,14314966166514163875880),(2025,1121528813870096557),(2026,932341341542989959),(2027,702640709861343247),(2028,576512434651709457),(2029,1008892638462214160),(2031,1121528812259319953),(2032,788225053955334286),(2033,824254950418817166),(2035,10588949062300115591190),(2036,38689426680315922522431502),(2037,132503232192657),(2038,12618469225971206258775),(2039,9150404794861318774800),(2040,200662080110598),(2041,36573105438660074200866873),(2042,1121528813870317752),(2043,981902378725490711),(2044,4722803383716654194714),(2045,4722875441308947120175),(2046,481935192270168081),(2047,4464621024277013389359),(2048,2068966728099994729561739118305286),(2049,1360113478899441678),(2050,4722884448507866308634),(2051,8634098644228005576842),(2052,1121529912375025817),(2053,108202698242195238399959087),(2054,1121498023584923801),(2055,1823981489793130502),(2056,9150512902143969075257),(2057,4722803383716385775689),(2058,13651108582384393183287),(2059,284752506234715910802440798214),(2060,21269615559050441725917049739062427663),(2061,1008912429671514140),(2063,1288142753595351087),(2064,4169446095851568209937),(2065,86446830160536372779925551),(2066,596757829619378413292138127536),(2067,19194920974),(2069,16107184225),(2071,1080992560945946667),(2072,1080963428250927248),(2073,8855364976073895190575),(2074,157235464609809),(2075,981870489264439310),(2076,85771570864144),(2077,8855139796090580492315),(2083,710652543551367569486052597854),(2084,136354072559643),(2087,136349643186265),(2088,981890832175677456),(2089,10552465437457210073166),(2093,62870636653077122505597064),(2094,117657945514073),(2096,86443804561210571946672143),(2098,8892393606851329228952),(2101,1089975026022015142),(2102,927847636646879247),(2103,7600761190285257859094),(2105,23019085846),(2106,517963990832963606),(2107,1103500120501665942),(2112,8117414155483744403483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2386616,get4 s2386616 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2386616 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xecc26d90770d69 0xc446e78691135a 0x34e43338e57062a 0x33ac2f8899306a2) (w 0x94407a83530dea 0xd4e03b8319054e 0x3a146ae8d810149 0x124e2728c8288cb)) (q (w 0x1194657800b014a 0xd2c705868f017e 0x9cc71985a31f3a 0xa9c1a981dd04da) (w 0x1de07a80770632 0x115207acbb516a5 0x14f4486407380e6 0x3b3a18cc92711ea))) (q (q (w 0x2b3430143539796 0x14c426183b50d42 0x6fc72844658a5a 0x25460df8d0c8edf) (w 0x3ed24bfcb1d1139 0x22124d6c0910002 0x179c2324a81832e 0x2b160e98e3288cb)) (q (w 0x2ae2566c2d71dad 0x4ac4fd4b55a09e 0x32c03581ac93f7 0x32e0c180ca80d7) (w 0x2d5446d8343111d 0x11d4124866e8307 0x10a404f82711ad2 0x1dc0c1466f8446)))) (q (q (q (w 0x119609484648307 0x6d464383811281 0x254c27e87ab0f5a 0xcec245848f123a) (w 0x2ae477a8af70682 0x254e494807711b6 0x2d5619180e71865 0x214c5568a391239)) (q (w 0x2d540df8531076a 0x23ec09485350a5a 0x24a44a981830a7a 0x28e40df8ede970b) (w 0xed448e8853155a 0x23ec094852d0a62 0x2e144a985350a7a 0x23fa0c1c9290306))) (q (q (w 0x2e9c46f4953974e 0x2ed604b8c92970b 0x14d429e852d11f5 0x4a44a28dcc9797) (w 0x3a8c4644beb820e 0x24a612c8d3119a 0x1eb439690130922 0x4408a87190e26)) (q (w 0x27ac1c08a1a8e5b 0x1e641a18f2f0672 0x3fcc1d04c2d8e4a 0x1e6405784911282) (w 0x325464040af8e4a 0x290e521855f0766 0x32060da8011201d 0x1c6a0c1c1831259))))) (q (q (q (q (w 0x5341b44c838702 0xc8c07481d305ee 0xb5c2728acd192a 0x41c5d7414d8256) (w 0x2ebe5d585c50f12 0x2962649cf0f0d69 0x13fc7394a339466 0x1e8a657c4eb075e)) (q (w 0x4d408c8115077a 0x126c03d4cb99986 0x332e04a8d0080f7 0x235c469846510f5) (w 0x13347d24ceb91a2 0xe8411b839c9a5f 0x1e642cc892b1bca 0x1c9457b89eb12c2))) (q (q (w 0x234a6c8c8db1a73 0x372e46888d712d6 0x2fb411d857b16d5 0xd042f38e070c8e) (w 0x248c46d891d0676 0x2a544b1892b1b22 0x364657b859910a2 0x14741e283e70989)) (q (w 0xf1666189190a3e 0x351248cca631ac5 0x2448c4caf995e 0xf14396899a9233) (w 0x1c843eb85970b32 0x1044c68af71dea 0xf1647d853d04a2 0x227c451896b1139)))) (q (q (q (w 0xc7416e82f1030a 0x25041d0837d064a 0x14c1da82771b96 0x6fc23a847704e2) (w 0x32bc619809f1db6 0x16542cd847b14c6 0xf140048af71dea 0x286a178c7250f32)) (q (w 0x11ec16f8ef30b32 0x9c410e8edb037a 0x17141d08277046e 0x214c55686010dae) (w 0x27c2a287250f32 0x1cb61a08fc68daf 0xdfc395871b0126 0x4450187ad0702))) (q (q (w 0x5944cd8ff9175e 0x6fc0e986d712a6 0x32bc61983b508ae 0x15245f5853119d6) (w 0xbc429a854d0a8a 0x1c84556882d0f32 0x244c688530e4a 0x1dc1e282510082)) (q (w 0x16fc76240939232 0x2ba178c8fb0a7a 0x21d481385970b32 0x2bdc77a872111b6) (w 0x1a1432b40af931a 0x88c214809f08ea 0x4a482780ae878b 0x332c17883c5195e)))))) (q (q (q (q (q (w 0x17cc48c80930446 0x24e004818300ee 0x1a4c178c61b204d 0x22cc47d898d0e42) (w 0x20e4491454d923a 0x2e9c06990188b7f 0x263439085bf204e 0x223a2dfc74d0e46)) (q (w 0x3714616861b832a 0x2bdc05785970b32 0x1a162e9891d11b6 0x286c38d83410d79) (w 0x1eb41c0837f106e 0x253c7fc8baf0756 0x247446d885302ca 0x1dc34285450a92))) (q (q (w 0x2b12049c0930d26 0x19c46c846bd8546 0x1b5e45980770306 0x2fac29883d31795) (w 0x14d429e88fb07a7 0x1b5e4c687210dae 0x324c64a454d8a9a 0x2c56682d71452)) (q (w 0x1b5c2f880930a9a 0x1c6c03e90028a9b 0x11dc3d687ab19fa 0xf9c737833b0682) (w 0x236c09a8d39076a 0x165c2cc847b1256 0x2bdc4b287d713da 0x1b5e29e898d0e9a)))) (q (q (q (w 0x23ec4c6872107a5 0x14d403b88b30dae 0x153437a80770d0a 0xeb42228ac087a7) (w 0x2ba2a6cb9508e2 0xed47378477013a 0x1f5c23d892b026a 0x23ec29e898d12ca)) (q (w 0x1a3236bc07707a6 0x290c0de8dcf0552 0x1d14711895b015e 0x30b469c888f064a) (w 0x165c2cc891d11b6 0x1a36095807715ee 0x379438d83410dc1 0x1a3400546bb8d76))) (q (q (w 0x24c1e986d70306 0xdb47fc8a1a8d1b 0x236c1d0839d046e 0x1804368869f058a) (w 0x2ab439287990a8a 0x1dc48e8853105a 0x4ac29a8531076a 0x3b5c0df892b064a)) (q (w 0x2f2c26180e716aa 0x1b5c005812b0d1a 0x1dc342468d8126 0x5360a6800a8d0b) (w 0x53447d853d0d09 0x1dc04983d30d1a 0x6544344093920e 0xf4e28e88fa829b))))) (q (q (q (q (w 0x24ac4918465209d 0x41c09c4465923a 0x258c54d89228273 0x4e2342c91d1256) (w 0x41c1e9852908e2 0x164c2618a291ac6 0x16544c687d71166 0x4e64b2847b15ee)) (q (w 0x2a5409c84090d09 0x22cc04986f910a2 0x358c094904e8273 0x14d429e88fb13f6) (w 0x2a1209cc0930272 0xf4e387847509b2 0x2c28d84e311f5 0xf4c238809f076a))) (q (q (w 0x8b435d43d38986 0x120415487ad1326 0x13f41e988eb1caa 0x179c2c984c318aa) (w 0x1c9441f891d1246 0x11ec2ca898d0fae 0x1aec7d743d38876 0x191c30a82350db2)) (q (w 0xf4c2048c970c82 0x20fc54a847b0876 0x214457b89650bce 0x247449589230e4a) (w 0x4e446d86710df2 0x4e603b81830126 0x214c556882d08c9 0x14d429e88fb0df2)))) (q (q (q (w 0x358a09cc0930272 0xe0c1bc43d39452 0x24c37b813888cb 0x4e654284708127) (w 0x32bc5f58129208d 0x1a161928ed689fb 0x236c51a896316d5 0x3b1423d8ab28d1b)) (q (w 0x1a344598ccb12ca 0x1aee0aa805b02d2 0x834138807d0b75 0x28d44a08b6b04ee) (w 0x22cc4c6872111b6 0x1aec00581670d1a 0x332c0d7416782aa 0x174c0aa868d1166))) (q (q (w 0x2c0b4807700b6 0x14d429e88fb13f6 0x60c03b86fb02ce 0x246448341678126) (w 0x1aee05789068b77 0x16c03b85bb1996 0x13f2368c0930306 0x23ec2dd8ccb078a)) (q (w 0x2402d86d10a7a 0x60c0b385f30126 0x32e42668f8e878b 0x241c2cb891d1256) (w 0x1f5c3f2843b031e 0x263457b89650e42 0x13f604988fb02aa 0x38c46d86851a71))))))) (q (q (q (q (q (q (w 0x1dc1e2800b09fa 0x2a27ec9070126 0x13f45438bcb01ca 0x59c37c8093078a) (w 0x17402a870e82cf 0x1a4c178891c878b 0x22cc483874d12fa 0xf1476242f191f6)) (q (w 0xf16005805b1996 0x1fc41d783b11d49 0xc7435b83250d96 0x38c06e80e50d6a) (w 0x23ec29e82f1078a 0x17c40b380930306 0x30b430d80ae85e3 0x1a3446d891d0b2e))) (q (q (w 0x22cc0aa8ff915ee 0x2be03b8093120e 0x151445985bf120d 0x413a057c0af0a92) (w 0x36dc35d81bd0e62 0x2c02d86bd1996 0x59c05782f10126 0x3b5a057c0770306)) (q (w 0x39464a83c59926 0x24c17880af01c6 0x59c37b85f102ce 0x2ed2049c1670dea) (w 0x134480b40af8952 0xbc6049892c82cf 0x343227ec4a91e95 0x1bdc37c8c33004a)))) (q (q (q (w 0x17d22ddc007000a 0x76c2dd45bf8df2 0x1a1637e8a668c37 0x2d02346c41b1591) (w 0x2b0c69b46bb8836 0x1b2c24c86ba8d97 0x4b41eb85311a6e 0x76c7a146bb93ae)) (q (w 0x17462e888ea8d97 0x1c71d46bb8d76 0x1a1651a86848da3 0x1aec2e5c5cb120d) (w 0x1b5e0038d3e8d77 0x1acc3088e05063d 0x5bc23846d99aba 0x1cae69b85510a4e))) (q (q (w 0x6f2398ccf90351 0x2d3a3f8c9ff13e6 0x1bdc2e548a38d82 0x254e35d800a9233) (w 0x318c4f9c4d91691 0x28a60df8e329437 0x2c54680e312dd 0x164c49b8055107e)) (q (w 0x11c41da852316ba 0x179c20d84750e56 0x34dc491892b1586 0x5bc29a86f90d76) (w 0x2adc4968d370aa2 0x24744948d370aae 0x22ca4b7c9d71232 0x20c13b8a4384e2))))) (q (q (q (q (w 0x25f441081890cfe 0x179c5ae8809126e 0x185c37e892b10ea 0x9dc1448a42926f) (w 0x62404188b29487 0x20a40df897d04ea 0x21bc521867f0ffe 0x1be437e8617126e)) (q (w 0x5544a9805b1252 0xed4234846d0b26 0x1364296852b020e 0x11ec4eb89fb1232) (w 0x25bc69b85e3094e 0x25bc69b85e302de 0x162455a852a8fff 0x24de69b85ab0b52))) (q (q (w 0x25bc49b87ff1259 0x1ffe2e8891d13ae 0xd542c989c70351 0x14ac6ad812908d2) (w 0x2d3c26c86c50a5a 0x27ec253849f02de 0x34dc4eb855916a2 0x24de3ff89190d76)) (q (w 0x5bc5648e5b15a5 0x359c29549539a6e 0x16242c589530ab2 0x34dc49b85ab0b52) (w 0x24de3ff89190d76 0x2b4c2f185891c59 0x367c50d83af18a6 0x34dc3ff893713b2)))) (q (q (q (w 0x9c454f47ff9232 0x1ffc2e5491984ee 0x24de2ee8d368fff 0x2b247608f571841) (w 0x28b469b84a516ae 0x1be45cb8d8f1d66 0x129435d8a2d16ae 0x264a4a9c7ff1a6e)) (q (w 0x38c4f3832304ce 0x199c65980550016 0x11d43958ac10a46 0x213c42585ab15c2) (w 0x129435d85590aae 0x1be44a987ff1a6e 0x162c55e83b281c7 0x38c53d85ab0b52))) (q (q (w 0x38e4a987ff1a6e 0x25c0de82af20b5 0x1ffe1ac8a3c8e57 0x351a071c0e30b95) (w 0x38c2e8484f8256 0x109c559859281c7 0x26ec051800909d2 0x32ec00549538bea)) (q (w 0x2c5d98bb892df 0x2f431d49938bea 0x25c46ae81dd204a 0x2b0c20d8c9b1326) (w 0x1644b785590aae 0x34dc4e883d508ee 0x17444eb80e30d76 0x34dc25285d08c77)))))) (q (q (q (q (q (w 0x13640b746bb8c76 0x1bc2ac8b8112e3 0x18ec69b86f90bea 0x172c2e880e30d76) (w 0x343402d85928d77 0x1aee35d89d69327 0x38c0b78ac31741 0x34dc31d85d10932)) (q (w 0x38e35d8f6f0d76 0x352a104c20907ed 0x20121fbc00901ba 0x106c561463b8f16) (w 0x24b4509888e8d77 0x164c0aa892b118e 0x174423a807d01c6 0x174435d84710a46))) (q (q (w 0x275c69b855b0ab2 0x15440b78d368d77 0x174435d89d71a6e 0x22a439e81888d77) (w 0x1a141cf82cb0f32 0x62607186fd146a 0x24aa342c0dd0b25 0x66446d8f1b0312)) (q (w 0x350c6f588b3034a 0x11a42c9815501ba 0x14b4295810708da 0x5bc26c8b3f1702) (w 0x129c53d86f901c6 0x34dc35d85d10bc6 0x107456140e393ae 0x2b043318ac28313)))) (q (q (q (w 0x29ec2ab818913a2 0x38e07185ca8313 0x1902234c147025d 0x6fc2f2830d0eee) (w 0x172c37b80e28d77 0x2744214896e81c7 0xf342c346fd8eda 0x24dc07145878766)) (q (w 0x16a42d585868eef 0x34dc07185d10eee 0x275c0718d370bbe 0x27442218b9281c7) (w 0x38e07185ca8b0f 0x113c32b8edb0449 0x1b241d981bb0886 0x71c4d345cb8a1a))) (q (q (w 0x10ba2e8c8c3122e 0x80c01d4777800a 0x22ba101c691080e 0x3bc4b345d18ba2) (w 0x35ea3c5c1410286 0x189462048af98ba 0x183c0fc8e3e926f 0x2dea4b3cc310c4a)) (q (w 0x271e2ac8b9f09b6 0x275e280850d0d69 0x14aa4ecc42f08f1 0x28d41cd49e787ea) (w 0x286e5d188c09427 0x24a2516ca7f1169 0x32c448347018e02 0x24b251ec92311d6))))) (q (q (q (q (w 0x1e643af899d1436 0xe6e0718a350736 0x34ca50dc2470579 0x2d645604a439ca6) (w 0x140435685bd0c26 0x26ba531cde90a56 0x22cc6ce8eeb12c6 0xe6a533c0e30dea)) (q (w 0xadc46d8ced0e8e 0x2c09188b314ce 0x1a3c13b802d0dea 0x18144eb85bd16b2) (w 0x37a40168d4107c2 0x177c5888a4314c6 0x3064005439b8dea 0x14042de8b591582))) (q (q (w 0x18166f4852d09ca 0x2f4533ce570d1d 0xb41cd8d0d014a 0x2c445218a630c0a) (w 0x3eea1cdc5df0dea 0x1816475890712c6 0xa74154900d0351 0x9dc1d386051166)) (q (w 0x2d64352868f0dde 0x2eb431885bd1692 0x1bd4588839b138e 0x93a1cdc5df1bd2) (w 0x2092127c8db034e 0x24a47758a3d0e12 0x93e37a824f01c6 0x3bac51e87df204d)))) (q (q (q (w 0xe6c127460580fa 0xa9c113424f8b2a 0x2d64228868f047a 0x6946f585010b7a) (w 0x20921cdc0090bbe 0x24b47758a3d0e0a 0x1bd42ca839b11b6 0x1bd42ca860501c6)) (q (w 0x14c423486ee8737 0x2eb45a483e10d4a 0x177c6f4839b0dea 0x93e1278009000a) (w 0x223a1cdc08510b9 0x21d4234c10d0346 0x24a420790210f66 0x248c4758907114e))) (q (q (w 0x93c37a8595118e 0x2c35883a2849f 0xe8e64a8bb10a5a 0x22cc35889f507c1) (w 0x41c80f852d0a62 0x103c3f387b312fa 0x23ac4838eeb147a 0x16541d180051246)) (q (w 0x93e1278de90dea 0x2e9c526808510d1 0x59446643a381c6 0x38c1d18b848c0b) (w 0x20960718c788747 0x290e0ce8b8d10e9 0x290a531c08510e9 0x241c494840f02ca)))))))) (q (q (q (q (q (q (q (w 0x2092521c92311d6 0x130c53fc9450fbe 0x35e4483852b020e 0x2abc58885b507f2) (w 0x1bd452185b30b2a 0x2fbc6ec424f849e 0x38c20787bd0fba 0x2636071898c8b67)) (q (w 0xacc0de4a439382 0x2144238980950f 0x23ac4838875081e 0x1bd42ca89131246) (w 0x26a2423c0e3049e 0x22cc23d85b70552 0x14b47da85d90a02 0x1f74083897d0fde))) (q (q (w 0x103c5bb87b30fce 0x244c49188eb120e 0x1654423819b1c2a 0x38c12785b90dea) (w 0x38c2d98b368f67 0x241c494902b090a 0x1ecc489892311d6 0x93e12786f50b2a)) (q (w 0x2ce22d9c9130bba 0x38c57287b38a6a 0x1d9a3eec5b3049e 0xbfc1698f2514a2) (w 0x2eb437486e30302 0x2a1c1c581970aea 0xab415388b31b3a 0x66c5888f7f04ee)))) (q (q (q (w 0x11241d685b90dea 0x141c2d985d30b6e 0x1eca0c0c7dd049e 0x16cc0c0902b01c6) (w 0x1b0c5b64181849e 0x15d63ef8cb0849f 0x38c0e389e904c1 0x16de22489a88b67)) (q (w 0x21f22dcc63118bd 0xd6475a47b3832a 0x211e071884c8fbb 0x213607189c916ed) (w 0x24b24c0c19d10e9 0x121448149a98e02 0x38c57b49c991be 0x38c4ef818c94a3))) (q (q (w 0x2a1e19d871493bf 0x22024e7c9cf06f5 0x1b4c0784a8d832e 0x5941bb40f18daa) (w 0x1b5610b8d568da7 0xe824c8c99111a9 0x38c2eb4ab399da 0x250607189408baf)) (q (w 0x2ad6496870511b5 0x2b0643681c710c1 0x309a562cf271bd5 0x38c4f44ae5836e) (w 0x2bde0ef8cfe93d3 0x15d60718575031d 0xf6e1ed81df0c25 0x2d2259bcdaf11b5))))) (q (q (q (q (w 0x3fea59cc5010a0e 0x71c4614b8581c6 0x40ac4894ba1922e 0x2ec62868ada975f) (w 0x1a2257cc0e315f1 0x2e9418e4bb58c62 0x2d2459c8e029773 0x38c0c64b398302)) (q (w 0x6460718190831b 0x63a28dc0e30a35 0x38c0c5418f81c6 0x266607189988317) (w 0x16022c1c0e30b05 0x38c2bf458181c6 0x176607185d88aff 0x148228fc0e30a3d))) (q (q (w 0x38c28e452181c6 0x161607185848a3b 0x118a4d0c0e31341 0x38c230446381c6) (w 0x119e071846688c3 0x29323b2c0e30ec9 0x38c51f4a4d81c6 0x2536071894c947f)) (q (w 0x2c72582c0e31609 0x38c59d4b1d81c6 0x1c9607187249677 0x1d324b0c0e312c1) (w 0x38c429474d81c6 0x2146071885090a7 0x301237fc0e30dfd 0x38c5994beb81c6)))) (q (q (q (w 0x2eae0718baa9667 0x31fa5f7c0e31805 0x38c4b24c0381c6 0x30160718cce92cb) (w 0x270a4b5c0e312d5 0x38c63649c381c6 0x309e0718eec9843 0x272a3c4c0e30f11)) (q (w 0x38c78649cb81c6 0x2e8e0718ba2985b 0x3bca62ac0e31de9 0x38c54e4c5f81c6) (w 0x64e0718192953b 0x35ba636c0e31f61 0x38c6954c7981c6 0x324e0718fe898ff))) (q (q (w 0x2daa65cc0e31ff1 0x38c4df4b6b81c6 0x32ee0718f1e937f 0x15e2667c0e31fb1) (w 0x38c7ff457981c6 0x334e0718cd299d7 0x401267fc0e31f59 0x38c6564d2b81c6)) (q (w 0x34de0719022995b 0x1b24d7c0e3135d 0x38c55c406d81c6 0xaee07182ba9573) (w 0x263a54cc0e31531 0x38c81b498f81c6 0x34fe0718de29a73 0x512158c0e30561)))))) (q (q (q (q (q (w 0x38c4f5414581c6 0x350e071906e93d7 0x1da58ac0e31629 0x38c049407781c6) (w 0x28ce0718a328127 0x30926a3c0e31b95 0x38c0c14c2581c6 0xd4e07183528307)) (q (w 0x19da606c0e31819 0x38c4f1467781c6 0x2e9e0718ba693c7 0x25fa6a5c0e31e39) (w 0x38c178497f81c6 0x3a443128cde81c7 0x337e0128dc685e3 0x1a3c5a684451791))) (q (q (w 0x71c51f4bc9894a 0x1f9c4be818c9aaf 0x31845538583020e 0x1f45134d678812) (w 0x11c46b7c475076a 0x278e08789e29b23 0x336a6cfcad51671 0xd6c63d4cdb8c62)) (q (w 0xd7c6708cda9b5f 0x2022670c1b90c62 0x1f5c28f4b47968e 0x24743fc851a9b6f) (w 0x1a3463b47f99cde 0xea26e3c559094a 0x92c3474dcb85b2 0xab461785e11bab)))) (q (q (q (w 0x379616981bc9bc7 0x37945dccbb90d69 0xd5437686311bc6 0xac44594e038dee) (w 0x383e37a86f714ce 0x383c15683a5103d 0x36945578631034e 0x1f644be80db0dda)) (q (w 0x1ad468388b90a3a 0x15b437a85f11c06 0x156437b88fb0a6a 0x207e2f08df881b7) (w 0x36e06d8df98dd2 0x2812707c6f70561 0x38761538f711c62 0x1f644be8e0f1166))) (q (q (w 0x17840d388b90a3a 0x36c6fc86ed0c62 0x15b42ac853511f6 0x36e37a85f11c06) (w 0x1a3c16a824b0729 0x36726e5cdcb0752 0xed4792807d08ee 0x1d0c3e989d50a3e)) (q (w 0x372c13b8d3f0e82 0x67c45c8e1d1166 0x1bb431885e1034e 0x23ec26186b51bf2) (w 0x14d42f88e0301b6 0x1bd437b856d0ab2 0x189440f8e9081b7 0xbc76540db81b6))))) (q (q (q (q (w 0x39e46e5c477103f 0x37e65dc82d70016 0x27b4707c217130d 0x147c7ea87d91166) (w 0x38761da83e3005e 0x1842534c1c714d1 0x3baa35dc9370d76 0x341c68c80e5030a)) (q (w 0x17c473786b50986 0xd3c46381110d76 0x6f417a82ed05ee 0x1a2422986590cce) (w 0x14d419286e90402 0x248c475840f11f6 0x39637b89070dea 0x50c42180ad08cd))) (q (q (w 0xaa439b87c310ea 0x147c45987d90faa 0x103c088832f0e3e 0xb4c7f58ae8815b) (w 0x39bc05688c71772 0x3a4430a8a170be2 0x14d433880e50dda 0x1bdc483855911f6)) (q (w 0x223c37a89231592 0x2b647588db0ada 0x299a072c2d31771 0xcbc38f88b31dfa) (w 0x39bc07288c70222 0x1ba450b81bd0be2 0x38fc3ed86150c4a 0x39646d86710d22)))) (q (q (q (w 0x19644598091101d 0xbc0028b831a1a 0x2b457383dd0052 0x23ac20780e504ee) (w 0x1bdc483855911f6 0x223c37a8923155e 0xa62b480db0ada 0x2abc3128c971b21)) (q (w 0x28347388584815b 0x2c39f816505aa 0x6f415c8fd5204e 0x71c3bc8f2481cb) (w 0x3304072829d1166 0x387423b807d017a 0x37e44638111065e 0x9dc53c86310dd2))) (q (q (w 0x2f242048bc7192e 0x2b42f8891d18ee 0x248c44788db0052 0x36c47d8907155e) (w 0x156429a86f70dea 0x2b1a014c5690ada 0x231c0e38111065e 0xc6c46d8217123a)) (q (w 0x7e415988b30c1e 0x9dc33381bd0546 0x2abc5648dd10d12 0x156449188fb111e) (w 0x1bd435386a30ada 0xa437386e30d86 0x2b615687da8053 0x119a014c0291bed))))))) (q (q (q (q (q (q (w 0x223a06dc3bf1006 0x46c08788c706b2 0xb567e488c681cb 0xf7601485630bc5) (w 0x1ad42618e6f0a41 0x1d0416a87d3057e 0x23ec2f88d3f1dd6 0x67c45c86f50dee)) (q (w 0xc945de8f931712 0xebc53d89c70dde 0x114e01485630d82 0x25f40c88b7f0735) (w 0x144c26185210fb2 0x14820a5c1a90296 0xbdc28984c320e6 0x231c0a5819906ca))) (q (q (w 0x4c57d414b877e 0x368423084cf0a82 0x1f0c290851f0c02 0x1d043a187d3155a) (w 0x52c1ac888f128a 0x1bbc57584ef01ca 0xefc36086eb0c2a 0x247425b847b0ac6)) (q (w 0x114c47d88eb177a 0xebc53d89c707ba 0xa649580290ac6 0x24ac01486f7120d) (w 0x38dc0df8fc28053 0x25a46d0860100fa 0x52e1df847b0f86 0x1bac34486c11ef9)))) (q (q (q (w 0x2d340028d8c85ef 0x1f469243938726 0x25a445984670c02 0x1f8c10689630f86) (w 0x103c1c18a3d1396 0xefc49188a71dd6 0x24741c988eb11b6 0x1bd417b8bad0c2a)) (q (w 0xa42ca892b0b6a 0x2c421cdc8fb120e 0xe6c1eec62f0dea 0xa42ee80291256) (w 0x11d43908b308737 0x272c1bc84090f1e 0x1bd44b18a3502b6 0x24ac0c0859502e6))) (q (q (w 0x114e1cd89070052 0x66431783cd0405 0x80e2ac85b5033a 0x1aee5708ad10a55) (w 0x165439bc1591acd 0x15643b68203114e 0xe6c483892b0302 0x48c64f47798052)) (q (w 0x384404f81a90016 0x114c459877908ea 0x15643b68203114e 0xa41cd892b0302) (w 0x27c60e81a888a7 0x25c0d447799c22 0x231c64a81290016 0x14b43bc88b3038e))))) (q (q (q (q (w 0x2ab42c086010986 0x348439f8741141a 0x11d403e889302b2 0x247444987370eda) (w 0x189435d83b508a6 0x80c6f482f70c2a 0xe6c2ac81810eda 0x241c01485951256)) (q (w 0x6f2101c0290bbe 0x3cac6cc82010492 0x1bac37986c30962 0x80c56a85690c5e) (w 0x22da101c0291256 0x22fa17bc8dd1b5a 0xf721cdc8f11b5a 0xf7649580290962))) (q (q (w 0x1c7c448815b1175 0xb5417b839b077e 0x29413788b31b3a 0x26c4003800903ce) (w 0x22e41928393057e 0x30bc1d489d711f6 0x16dc705824b0b7a 0x17c40dd82ad0d1e)) (q (w 0x1bd45888615175a 0x3da466d81bc84df 0x16f216ac92b0406 0xb5415685b7033e) (w 0xa410186ef0d82 0x2b1435a42d59256 0x2eb436085010be2 0x177c0d3826f0b7a)))) (q (q (q (w 0x1bd41ee8cdb033e 0x16dc16a835506c2 0xa44958203055a 0x80c7b48cdb037a) (w 0x177449586f71256 0x39b45a940298052 0xb56510819084df 0x52c1df87d50a41)) (q (w 0x245410b8b008297 0x79a17bc885113a 0xe9c6ca4393804e 0x1d94792439b8d0e) (w 0xf762ac88b91b3a 0x3124229cad50bc5 0x69437c83dd0e6f 0x1a4c1cd82b704ee))) (q (q (w 0x371c39b43dd8052 0xa4349839b07ba 0xf764be81908737 0x23ac48e82d51b41) (w 0x36744f988fb1172 0x29ec2f181a708f6 0x1f6216acad51bee 0xbdc1df851f07ba)) (q (w 0x367445c837d11d6 0x69c374819f0752 0x15646e388fb1ba2 0x3cac16a85350ac6) (w 0x17d40d289670736 0x22cc01486930df2 0x30bc15b8ae885ab 0x338429a893704de)))))) (q (q (q (q (q (w 0x1a4c37c85f5034a 0xbde16a83550052 0x2e245a982f31ba5 0x254a1cdc35515e6) (w 0x1d4c0f08475056e 0x1a347b286250c1e 0x156417b84a51b8e 0x338416a839b0ac6)) (q (w 0xa434986f90bea 0x371c56a8a7a85ab 0x3daa17bcf2b1eca 0x140c0ed80a500aa) (w 0x30bc5c48e35151e 0x29413943dd86aa 0x247239bc1e71c66 0x22e447d88eb0296))) (q (q (w 0x140c375861509b2 0x5ac21685930986 0x6f41ee8737000a 0x67c0d383b11b5e) (w 0x1be456a8df70bc6 0xa434981a519c2 0xb5415382f71e56 0x11146d286848297)) (q (w 0x1a3c18e866d0262 0x3bdc2f085dd05de 0x378c83581bd14be 0x338437c8355185e) (w 0x5ae2ac82a7034a 0xf7615385e114cd 0x79c77b8aaf0159 0x52c2b1816b07ba)))) (q (q (q (w 0xa43498ce10df2 0x37aa056c2d5054e 0x2b2426c852d07ee 0x26ac5b38ad51ba2) (w 0x2b4312860f03ba 0xb541538f2b05ee 0x1a4c37c81a50bea 0x246f540ad8052)) (q (w 0x17d40ef80a516ce 0x140c332826d04e2 0x2db462881bd1c16 0x374425b8ac91b5e) (w 0x26d47b286910896 0x52e79586251dc6 0x5ae68a85e10ddd 0x77e39f8a0d0b01))) (q (q (w 0x67c1ca82fb02d5 0x1a4c05686fb140a 0x33840f3416b8052 0x5ac1368271004e) (w 0xa4349814b1bbe 0x9b47b9827082d7 0x199410f868b05ab 0x1a4c0a586fb02d6)) (q (w 0x23aa0a5c0ad0052 0x6443a187c308c6 0x36740978caf1172 0x10ac0028009034a) (w 0x12dc25284ab0812 0x1a3c4da8d6908f6 0x2b401486930cca 0x1bea0b5c14b1166))))) (q (q (q (q (w 0xa4349816b015a 0x103c2e388f282d7 0x23fc6d088ec87bb 0x22e429a839a8b8f) (w 0x63a342c5210a36 0x1a143ec873792fa 0x1a4c67084cd02ca 0x3674737890704a2)) (q (w 0xb74731468591f6 0x2a3c73c80a50012 0xa9c0de8a050296 0x69c0d286851166) (w 0x1a163498ce1015a 0xecc34786630df5 0xbec5c485630bc2 0xa9c5028f2b0296))) (q (q (w 0x29ec3424753815a 0x1bbc3a986c90a1a 0xa43498af30736 0x1d960cf894306aa) (w 0x241a3bccd110df5 0x1de43b247e3815a 0x18940148693015a 0x2db45eb860c8ecb)) (q (w 0x330c2908535076a 0x1cfc3a08a6f0fa6 0x18943b288b9128a 0xa426681a50a2a) (w 0x1654204857e8ecb 0xed47378a7b15c2 0x1f4c66185210a6a 0x251439f8741141a)))) (q (q (q (w 0x1d9601484cd0eca 0x1d943bcc10f111d 0x23ec3b2c1a50fc6 0xd547148b888fc7) (w 0x2b445028d269007 0x22bc00380091672 0x140c2758aaf1bee 0x69437986ef0c4a)) (q (w 0x203e2ac8c49034e 0x16f66fb85b70b79 0x1f0c1308ef91dd1 0x1d0c4cd484393aa) (w 0x5ac6ce820d1086 0x11ec0a58ddf1166 0x16f42808b5114f6 0xd6c1d38ebd16da))) (q (q (w 0x14b41da8803101e 0x67c3f185590a62 0xa434980ad034e 0x271469a88c68fc7) (w 0xc940b2818d0e82 0x13ac2818b890dde 0x1a4c0568ba501c2 0x203e3f181070052)) (q (w 0x6f41d3865302d5 0x30c437982f90bea 0xf843128af316da 0x2cfc2958ce11892) (w 0x1d9447d80290d26 0x22be2ac88fa9087 0x210e3b282511086 0x41ac0ee87530d09))))))))) (q (q (q (q (q (q (q (q (w 0xd540148693185e 0x14aa342c2a70296 0x7741f086850ab2 0x52c1aa8c2f20d6) (w 0x22cc15384b31e56 0x1f8c01486931086 0x14345c44685901e 0x29ec153814b0b7a)) (q (w 0x34540b5414b815a 0x36bc37781bd074e 0x318421783b30b96 0x4bc00480a308ea) (w 0x2cfc670814b0736 0x203c3f181a7034a 0x17cc056819f1bd2 0x1a142528a7b188e))) (q (q (w 0x1d9447d80290d26 0x2b44838765115e 0x2b64a586008053 0x6420a5c08310cd) (w 0xd409e416b810a 0x8ec310413d8666 0x27422e5c67f0cfa 0x25f40b546858836)) (q (w 0x1d965e78ef88ea7 0x3af23f1c9570bb1 0x203e5b68ff505f2 0x151e2a3854b0f59) (w 0x3be2421c2f906c9 0xe6a457c25f154a 0x9dc7af439b8b72 0xa247af48dd864a)))) (q (q (q (w 0x23741ce48f384ee 0x5aa46ec39f1e22 0x389c377494b820e 0x252c1904953869e) (w 0x1da441481bf12fa 0x2c723b4c0911b46 0x63a4a5c7990e7a 0x255e0ab8cef1272)) (q (w 0x3b5a4d8c09708ed 0x4ac52049c785a2 0x176421f867c9397 0x19f624587ef1042) (w 0x25ca4ebc12d19d1 0x25ce37986ef0c5e 0x1ca520c0911df1 0x16642ec40738cce))) (q (q (w 0x32415e4a7988fa 0x31606282bc954b 0x3be2562c5270de5 0x35e431b4ac79442) (w 0x2b9e0ab818e95a3 0x256a575c1090e31 0x3e540c84b318402 0x3a4259fc0831673)) (q (w 0x4c25d2c34f1c4e 0x1e8a5d6c0050012 0x96a06bc4f301ae 0x7b46a44bc983da) (w 0x9740688049002e 0x27b40c8818f04be 0x2c825e7c2e712fa 0x9245864bd789c6))))) (q (q (q (q (w 0x19944da42499706 0x327e0fb8620983b 0xb3a674cbc91e69 0x2f3c1cf47718ee2) (w 0x6325e7c79f0742 0x2dd41904cef8e42 0xd6429886f307f2 0x25f43a64d198ac2)) (q (w 0x1da693c18b1a4b 0x247414d4997d2 0x36363cf874c9acf 0x3be26c8c2171665) (w 0x282e24288411416 0x2a49ac2891269 0x345c23c4d95813e 0x11d403d80609b33))) (q (q (w 0x36844f88c2280f7 0x308e0ee861293e3 0x2be26d2c4090b09 0x55c7e44af9899a) (w 0x6744314de38596 0x37e63eb81349bd7 0x72270ec4cd0b09 0x864262463b8c76)) (q (w 0x273450683790b0a 0x1cfc1e083b70b3e 0x2145c38b8f0aea 0x16125c7c40f02b2) (w 0x179c5e147df8fbe 0x388e0d188709787 0x389e3128d1116d9 0x2bba714c199111d)))) (q (q (q (w 0x15b4447810f1fce 0x17d46204e318a6a 0x2ba4620c6251a22 0x38ee2b685590a6a) (w 0x24ca6b7cd6f15c1 0x1f43ea897712d2 0x285c4f28cc30bce 0x248c64b89070c2a)) (q (w 0x38ec6b7841d0d1a 0x1a4c338819d021e 0x23ec2b185350406 0x12ac2b6888f0ab2) (w 0x385459b8ab51592 0x241c0ac8e309267 0x14d41018d6f0d1a 0x2b24255855911f6))) (q (q (w 0x223c49988a7166e 0x35be70a8ab50ada 0x2e0c7378eeb1421 0x165455b844f120e) (w 0x23ec2b485350406 0x2ad456484ab0ab2 0x35bc4998e15166e 0x115406081a8889f)) (q (w 0x2b24255856d0d1e 0x30670a8b37156a 0x17f4404897d1c85 0x179c2b6888f0c2a) (w 0x80c56486631246 0x23ec73780c1166e 0x247470a8ab50ab2 0x24cc4538d6f089e)))))) (q (q (q (q (q (w 0x223c0aa89e2956f 0x2ad42ac88fb0ada 0x1a6a4f1c5351c2a 0x1e7c5378a130b62) (w 0x130c28d87d90fa2 0x26ac13b89e30b26 0x2f742f38907156e 0x30432c86631246)) (q (w 0x14d4101891d1cde 0x236c499855911f6 0x2b242278d6f11d6 0x310470a8b37156a) (w 0x156459b82030d26 0x3066b78e15156a 0x8d40228ff10cc1 0x2a545fe86410c8e))) (q (q (w 0x201c40087c50fae 0x1fe42fe80db09a2 0x248c2f386890c2a 0x10cc29a86710406) (w 0x39bc48e840911d6 0x12ac06084451706 0x156447d8b371592 0x36e6b78e15156a)) (q (w 0x1be44838eeb1721 0x11145c1891d01b6 0x35bc47580c10812 0x23ec29a82031266) (w 0x2ad456484ab0ab2 0x224a060ce15166e 0x311453d40db9bd6 0x2cdc10186930182)))) (q (q (q (w 0x3312227ce15156a 0x11dc44783b5021e 0x129410180bd0346 0x18bc56a89070b2a) (w 0x385453d8ab5089e 0x8a268c0c1166e 0x143c67c81a901ca 0xed466284430766)) (q (w 0x10242ca8ad5120e 0x23ec227862f169a 0x1a4c53d8c47094a 0x2ad40608e150406) (w 0x1f46134023966e 0x134401184770b63 0x15fc3f3897d19f2 0x311c2528b4d0812))) (q (q (w 0x80c26685950d26 0x113c3178ad5120e 0x385453d8ab511f6 0x1a3a011c0c1166e) (w 0x110c21780230c96 0x18bc56a8b4d178e 0x129453d8c47089e 0x2ad459b82030d26)) (q (w 0x10aa011c0c11c2a 0x3bac2c0442b8886 0x46c29087d1141a 0x8941318953118e) (w 0x2ed46b4823d037a 0x311c2ca8b590b6e 0x133434980c10bc6 0x2ad459b8203120e))))) (q (q (q (q (w 0x31bc447423d9c2a 0x2014290813b118e 0x1cec39187d302f6 0x301450887e70fc2) (w 0x236c51a88a71dd6 0x80c48384cd0182 0x4ee70a8ab5166e 0x10ac11e83b30a1a)) (q (w 0x311c48e83bf0b2a 0x37a401188eb0d26 0x80c47d80c10bc6 0x5ee70a8ab5166e) (w 0x29bc09d86b70391 0x133408d85210fa2 0x2ad459b8203120e 0x88c07a41c99c2a))) (q (q (w 0x16dc22182f31ad2 0x1b941d986c916b2 0x231c622813b0a1a 0x16546f4817b0392) (w 0x178c623891d077e 0x30470a82030d26 0x8c4758ab5166e 0x312456a413b91f6)) (q (w 0x80c34985e30276 0x2ad459b80c11c2a 0x4ec62485b48277 0x385410186930bc6) (w 0x4ee55a8b370182 0x241c2668bc31245 0x2c4430a862f15aa 0x165401188eb11f6)))) (q (q (q (w 0x1a4c2f18c47123a 0x2cdc0608e150406 0x1bca09dc13b156a 0x1f043e9852101ca) (w 0x2ad448e83bf1b42 0x11ec01188eb11f6 0x22ca072c0c100fa 0x9dc14e817b84be)) (q (w 0x7ec0de86650d16 0x3be41da8611037e 0x20c441789ed0f86 0x1bcc5b385e50d36) (w 0x3945b686b70d8a 0x23ac0608ab50406 0x2abc258847b0046 0x1f470a8b370276))) (q (q (w 0x72639b87c681cb 0x133411ec6f9120d 0x2ad459b820301ca 0x144a072c8fb1c2a) (w 0x30cc19186e501b2 0x46c463832116aa 0x2ad410186930bbe 0x385459b8aaf0182)) (q (w 0x241c2668521020e 0x2ab430081bf0df2 0xefc6d087c10fa6 0x39430a8625123a) (w 0x23ec55a820300fa 0x4ec23d802311d6 0x2f9a06cce15166e 0x1f643e8877f14de))))))) (q (q (q (q (q (q (w 0x80c08d82cb0a42 0x30470a8ab5166e 0x10ae72581bc81cb 0x3fd437786c51ba6) (w 0x25f44cd444f8b72 0x22cc6ce8ef90f8e 0x16e4227834f0856 0x23ac34980e5118e)) (q (w 0x12dc557847b0046 0x133406080d90276 0x80c47d86f9120e 0x39670a8ab5166e) (w 0x20c413b8d9d13dd 0x10ac34d868b1166 0x179432481bf03f6 0x3fd430886b70d8a))) (q (q (w 0x24743128b6d16ce 0x133407283b5077e 0x80c06c86f9120e 0x23ac47d80c1156a) (w 0x2abc25884b70046 0x36670a8b370276 0xed41df8cd71239 0x23ac47d8ab5166e)) (q (w 0x173444740e58046 0x179c7e788c706b2 0x1f1c4be892311f6 0x39477c87c1155a) (w 0x80c34980d90bea 0x12dc6ce88eb156a 0x11ec0118e15166e 0xfdc098444f8276)))) (q (q (q (w 0x231c2dd83590646 0x180c15f82cb037e 0x1f045378aad0d3a 0x179c07284ab0f7e) (w 0x140c35b8c451246 0x22cc55780c10dd6 0x17d45f1891d089e 0x12c4101869301b2)) (q (w 0x2ad40118e150276 0x353c68143f7966e 0x3be403e81bd053a 0x11ec4758dbd07ee) (w 0x247422788b301ca 0x1a4c06c85f517c6 0x1b1401184b10406 0x2abc55a80c10dd6))) (q (q (w 0xfde70a8b370276 0x241c2668bbf1bb1 0x30437586b707ee 0x39423d88eb11f6) (w 0x17d45f1891d0bce 0x8c09d84b10d26 0x2cdc10180d91246 0x3bea1fbce15156a)) (q (w 0x18542fe88070f8a 0x11ec47583f7089f 0x179c07284b710ea 0x1a4c2fa8be3123a) (w 0x248c011813b0962 0x2ad459b820301b2 0x113c37943f79c2a 0x2f8c48e85e707ee))))) (q (q (q (q (w 0x8c47580c101ca 0x12dc43a84b108f6 0x80c34985f50276 0x248c70a8ab5166e) (w 0x3b9c101402381b2 0x8c70a8aaf09b2 0x2dec31e8b37156a 0x129410186931892)) (q (w 0x2ad40118e15166e 0x12dc53140d98182 0x385459b84a511d6 0xdec1668afa81cb) (w 0x16142048d69041a 0x273450683b90786 0x266c0b2873f1446 0x2cd406c892301ca))) (q (q (w 0x130c26c8503120e 0x1a4c624891d16f6 0x2ad406080230406 0x23ac25b887508f6) (w 0x2cdc55784ef094a 0x2b1c0b540d99c2a 0x41c1da80e5810a 0x364407852d0a56)) (q (w 0x30401182030d26 0x12dc43a847b156a 0x385459b84a511d6 0x367c3b6800a81b3) (w 0x1a4c62485e3188e 0x30470a8b370406 0x4ee06c8023156a 0x18c44e5834f0e56)))) (q (q (q (w 0x367c35d8207188a 0x14b40a381a9188e 0x178c28686ef0a02 0x8c62480d919f2) (w 0x2ad406082030d26 0x3ac21fbce15166e 0x3c5c45980790552 0x231c1b2871f0376)) (q (w 0xc9410381a907ee 0x14b43778107028e 0x33e41d885010a1a 0x31143188615123a) (w 0x311c6cf86bb076a 0x80c34980231892 0x3642f18b37156a 0x6a203cc0c11c2a))) (q (q (w 0x28a103c0bd06ba 0x2f410381bd053a 0xbf451281a8840f 0x81c05e86ef0d92) (w 0x11d405e803d0276 0x1e42de83b318c2 0x367c3b68cf915aa 0x178c6228631188e)) (q (w 0x1a4c0118c4901b2 0x2ad40608e150406 0x51c626413b966e 0x6a415c852d0376) (w 0x4ec004809f09d6 0x16f46308475017a 0x367c31880790766 0x33e46238ad5188a)))))) (q (q (q (q (q (w 0x8c62480d90bc6 0x2ad410186930182 0x242a011ce15166e 0x8a203cc86b1e0a) (w 0x2e0c5b940c19db6 0x3662508a850766 0x169a09dc26d1165 0x2dfa101c5411372)) (q (w 0x1472103c1590fbe 0x1ddc63b43f793c2 0x113e5ca8c3b1b26 0x13460e382cb1055) (w 0x28b2280c1650b09 0x17c22a45b599da 0x68c43d405180a2 0x147420884628b6f))) (q (q (w 0xf041db87d30f86 0x64407287410e86 0x68c4314411810a 0x16f64dd88b28b77) (w 0x134235dc10f01c9 0x28845c344d18bce 0x724231472b88c6 0x1cde1df86ba8393)) (q (w 0x1cee0b287df1335 0x1f0c2f1847b08c5 0x63c2ba87430b2a 0x1c9460d476d881e) (w 0x1efe041818e8eef 0x8c46788591135 0x1f466c6839c8f83 0x31f4017800513b1)))) (q (q (q (w 0x2d9c1fa860c8fc3 0x1fe641186fe8fcf 0x267a400d0111191 0x201e37f87771046) (w 0x1df2415c19910f9 0x15a431b493399de 0x26ae10f8fe0933f 0x8a4dcc7d70a41)) (q (w 0xf7423149d9834e 0x2634390818e87bb 0x35b442849e18122 0x74c71980a493c7) (w 0x117c29049ef9492 0x266a22fc5850316 0x319c3794a11810a 0x12a43474a138642))) (q (q (w 0x28b656f86fe944b 0x338a314c6290d21 0xd6c62b4a4985ea 0x1bac42186f2956b) (w 0x2ade40986fe9087 0xe4e138839304d9 0x2f6a563c4950bb1 0xc0c3114adf83ea)) (q (w 0x188e3e2898c8607 0x28b259accc108ed 0x103c2c24a2d881e 0x218481a8890966f) (w 0x9825a6c1a7033e 0x23325b9c25f1e92 0x1e8a4cac023132a 0x2ddc06a84f1008e))))) (q (q (q (q (w 0x443f28cb9180a 0x2eac4c68721031e 0x211c52883ed02ae 0x441098a6c87db) (w 0x2eac0c78379008a 0x21444e6898d0e42 0x14dc29d87ac96ef 0x1cae042872a96ff)) (q (w 0x33c0c687330281 0x2c3a399c4d701aa 0x25025c8c799107e 0x2ed61cb83830046) (w 0xefc5dfcdb71319 0xa2c1478a869787 0x1802145c39f073a 0xc6c08381bf01e2))) (q (q (w 0x14e409f40f1863a 0x15646cf4bc7821e 0x53c01d4bdb96a2 0x11dc0fd80b9003e) (w 0xf3c37984070c22 0x1caa00fc5690c56 0x247c4738dc3081e 0x10e45f6403b90e2)) (q (w 0x53e01188508173 0x97a203cab70c8d 0x240a2b4c1bf13d2 0x92c5844ab782ca) (w 0x2f9e1658b3297bb 0x18da1fec3fd0981 0x1bb40dc84038806 0x198c06c4bfd9ab6)))) (q (q (q (w 0x310610b8c789837 0x63a626c37f0369 0xc9c19683811f0e 0x1ddc4a0897d022e) (w 0xe5c011874d149a 0xddc1bf871498af 0x3f42633c1871eda 0x319c5d58b3b1e9a)) (q (w 0x8c3a6872314d6 0x22c0478c67872e 0xe8462b8381065a 0x8c3928799073e) (w 0xdac1ce4c57872e 0x8c0f581f30612 0x4345d34c77872e 0x335e04189ae998b))) (q (q (w 0x119a671c1251f4d 0x20c51f4cef8122 0x35b64978f7e9a9f 0x39526b7c6f71771) (w 0x345406582291db6 0x8fc521884108f6 0xbec3778e7d0a6a 0x8fc0e981bd05ea)) (q (w 0x23aa065c3910046 0x1a3c22284731786 0x2b2447d8d8f0956 0x8c29a891d0ab2) (w 0xe4406589128723 0x39f452481491d5a 0xc7408382fb0dde 0x74c0de82f505de)))))))) (q (q (q (q (q (q (w 0x34b442940cb847e 0x1bdc2f3892a8723 0x4ac58088fa888b 0x25f458e44738016) (w 0x24ac2f385ff1012 0x88c49185f11ade 0x229c0a4888f08e6 0x185408380cb0716)) (q (w 0xbec524831d0dde 0x74c0de82f505de 0x83448e837d037e 0x4c2065c273047e) (w 0x6f217ac5591e9e 0x28ec4844473853a 0x28ee506814e9013 0x24a443a8b8d11d5))) (q (q (w 0x30ec2b781309487 0x11dc2f08a52971b 0x35be011898c9a5b 0x25026c6cedd1219) (w 0x8c46a8d8f953e 0x36de28184ea9b3f 0x37ae494828711b5 0x32de65b8db70ddd)) (q (w 0x243217ac2f50ddd 0x17d26dbcdc31d2e 0x38566ae8ab10852 0x220a718c52707c5) (w 0x41c5264e3b821e 0x370c3f181909c7b 0x1f8e56e809f00fa 0x642725cae7114d)))) (q (q (q (w 0x34944cd4e5b821e 0x1b454e890a9cbf 0x39b603c88fc9cc7 0x19fa738cd9d147d) (w 0x63a739c0231bd6 0xd92000c1650002 0x1b045cf8e910ace 0x159e0db81bb1bf6)) (q (w 0x3be26fdcf5d0491 0x1b0c7484e758912 0x2ee462d4e83869e 0x3a1e1a782d30d86) (w 0x1bca5dcc6e31771 0x370274fc3590ada 0x7746dc80051b02 0x293c55785709b73))) (q (q (w 0x3a447fa8b0d0a12 0x3a962df86129d47 0x34b2756cac90de5 0x3322758c1491d9a) (w 0x3ac46a48c630b82 0xac0ee8267054a 0x1a9c7cf4eb380ee 0xc8418e8e811a9a)) (q (w 0x343a75ac07706aa 0x2932760c1bd03a6 0x3b045478ec580fa 0x1bd437b85f11d0e) (w 0xd541d48f9d020e 0xbec6ad4ecb80ee 0xea4765906b1cfa 0x3b2e03b83551f3a))))) (q (q (q (q (w 0x33246a48d9312ed 0x3acc7358c909d9b 0x3b3476b8eb11a92 0x98c1338d5b0d8a) (w 0xac18b81dd1cfa 0xa7c152807706aa 0x34b40168eb09cd7 0x3ac40128d949d63)) (q (w 0x385c71a80df12a6 0xa9403b83551cd6 0x39f436189fe9b2b 0xa646ca8de51c2e) (w 0x3ad44758ecb053e 0x11da6cac07706aa 0x28fa735c4790882 0x22cc0df81071f96))) (q (q (w 0x1bb43048d2c9cfb 0x3ac603b83551712 0xed45df814b147d 0x14d42848d2d179a) (w 0x3ef25e6c1071166 0x263441087210cfe 0x6945c08eb38e4a 0xecc2608503033e)) (q (w 0x182423b8e6b08f6 0x2f346a486150c56 0x7e40de82ab1d62 0x1dc1aa827701ea) (w 0x2282155c317037e 0x193c81d4bcd963a 0x1c845e6867f031a 0x22cc392898d1042)))) (q (q (q (w 0x11dc23d83a9071a 0x1b46a486150c12 0x193e03b83551166 0x216c42e8f491601) (w 0x1bd473e82891346 0x158c7588d2d0d92 0x17dc1be88b3034e 0x193c0a483a9071a)) (q (w 0xaac08381d9037a 0x2eaa327c07706aa 0x2f3644d89a382ae 0xea41c6806d0c9e) (w 0xd541558107037a 0x24a445981d900ee 0x24344568e6c83b3 0x66c0cf86f50dee))) (q (q (w 0x6dc0ff83951dc2 0xaac1d481d916a6 0x22cc036807706aa 0x34f475841d9862e) (w 0x66c5e642ab80ee 0x794155806d034e 0x41c45981d90372 0x310448541d98056)) (q (w 0x67c459890d115a 0x6dc6ad83950dea 0x1b41aa8b5f16a6 0xaae18b81bf1166) (w 0x193e48688ad147d 0x2eb44e88e011701 0x193c0d28ed305ea 0xd54051800900b2)))))) (q (q (q (q (w 0x1f401581bf020e 0x37bc17d82aa8c9f 0x1b41aa864f16be 0x2f32155c3171166) (w 0x66c083806d034e 0x1dc0ec82ab0c9f 0x85c59f41d99166 0x9dc036886b1216)) (q (w 0x20c52642ab985e 0x258c59f8874915b 0x39e4016897696bf 0x291c5c482f50ac6) (w 0x38d437a82ab179b 0x41c1aa8c2f2062 0x193c03b8e1701be 0x2f32155c8b303b2))) (q (q (w 0x193e06f807706aa 0xdf483586f51cc6 0x385c15f83550556 0x76645981d900ee) (w 0x96e12d8f0116e5 0xaae12d8eef0ec1 0x1d8603b85591c55 0x21dc44b80831cb5)) (q (w 0xa24155489790ba 0x9825e6c8f510ce 0x1e3c4ea872120c2 0x3d2481d83730f1a) (w 0x96a155cbcd0556 0xdf4617827713d2 0xafc0df88b30556 0xc843b081a5063a)))) (q (q (q (w 0x1dc0cf835503b2 0x11ec759425b834e 0xaae30a86091276 0x40ec1d4837d0f11) (w 0x22cc0cf82ab04ee 0x7843b081a5057e 0xc7437a8f9f07f6 0xd540ec832104b6)) (q (w 0x244a0ecc1a700ee 0x764489425b80da 0x38d20ecc8b300da 0x97c0df82ab8dea) (w 0x1d0c10b89d511ca 0x369c6ce8ae7135e 0x1dc1aa819f112a 0x764819806d11c2))) (w 0x1fdcd951166 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34458333921665898718289934),(1,220453289410566),(14,127242025229758921382625287),(15,9187519003930297753801),(17,1572993),(20,136905372737729),(29,594281948618137126052138016794),(38,126033247002113479417102347),(40,8707854109071897878667),(53,4543774792309250173201555955736712),(54,869295341987176495),(55,74962330121229603585056975),(57,72845898136035275971076235),(58,774704907479539853),(59,136352395354240),(60,70730425237371957606219823),(61,40047192331988312521137636160897663115),(73,74961887142613322904313953),(83,113261375783055),(84,117659959230615),(86,1292590274572763174),(87,1085496716705276043),(92,4132561606105499009064),(93,114910240563337),(96,1053956675906928811),(98,72543260780689007853240461),(101,5050889500855834488341278529536134),(107,28110587807869520008265734),(108,75264524664632913168072911),(109,1013415473569824784),(113,9150620989088540393569),(114,360331405596737553),(120,267912982446776146631474272224549007351853738952368138),(122,8486331036855090684078),(143,118477903405421912725274630),(153,12618009843415447429145),(154,12618090910408166268998),(156,1085484072322023622),(157,96768433111086),(158,84626836699533480374206481),(162,10552573555734373138534),(165,963849490866233359),(166,981871040697942032),(167,3408064),(179,34759827421229969580310534),(181,157235464552465),(182,14631010459),(183,123709286916303),(184,14631002247),(189,1360182748199043086),(191,172627352502301),(192,1094496220117393614),(193,9150666050926625685601),(196,614091105937163543278098448591),(197,157231907782670),(198,19193348118),(199,19193348110),(200,19193315342),(201,270239069131423758),(218,222104838832168),(225,31131758528153741401669642),(228,360331405865205774),(236,8855369506618604896384),(239,1292583676697788442),(248,891425031574052344718489616454),(257,237712598352011357381414060057),(259,3357699279667662872605),(260,1089998118584770729),(277,39216972464638634777536187064275566730),(286,1925210),(292,1121528813870252205),(294,75264598469620855723155623),(295,9187573055923462799541),(301,1008912431685042223),(311,73148498440240468388593832),(325,117277610995353481179004945),(330,33851841631294956146851856),(341,1058447079784218790),(344,1288149349859450902),(349,10552519508139992268847),(362,8597218666330316988586),(364,103916064104594),(376,9187568552323835166900),(378,75264635295529717749399686),(379,9187564039927309656240),(385,59822521210098784730594229708680224808),(393,599232499923529774631753007250),(396,9150666047630171045977),(412,1441222253865246745),(418,84629271881429188815798289),(425,299616249482075197641676996622),(456,576517933821083686),(457,8486322025807343861928),(461,75264561580628611954041006),(465,981897978129154070),(469,220457719136328),(482,5030639288877022623496438497558675),(485,14462706768234112671750),(488,9150593986187239162008),(489,73148498539319109830754438),(493,1040455773166362759),(494,827014676889547573699134742542),(502,576514084792131613),(507,1292581477406097430),(509,72542670444347899889320014),(510,8855446081008154804368),(512,8892123369431062618246),(513,1080992019110371496),(514,1049431081818857606),(515,576519582752784426),(520,27506309415046939953774609),(533,8892389088408227872910),(546,120403704733795),(551,616564870211051010642616639692),(552,8302030241398298624139),(553,1013430327178821832),(559,7018560560291902968519433935601686),(560,1504246261309063238),(561,1504246261309063182),(562,1414166019941048346),(563,1504245711217672206),(564,123704789360663),(569,1085466478122492072),(582,1824019977129828369),(585,8966158069548157690003),(590,579421832554398342737652990090),(592,1121528814205788361),(598,123709286916241),(601,96768768532615),(604,1089977224978096297),(605,8855450582408893153424),(606,1080987069898670224),(607,1008923428546789520),(610,27506272503542194532073478),(616,287236849679589277140624203818),(638,1085487920612253835),(640,190221619183690),(645,74962256293718162583183510),(653,1540279456911474758),(654,1540279456911474710),(655,1540279456911376406),(656,1540278906820018198),(675,1837521980254421017),(678,614091105900292572028834799814),(679,36271058496239748084465688),(687,119311441690777),(690,123709622419609),(691,616567590700032046229385224337),(692,752171509736661006),(693,132502963167313),(695,136903761952921),(698,3948017612972643008526),(700,576514084724989977),(703,1558296054712647754),(704,1558296054712647706),(705,1558296054712582170),(706,1558295504352788506),(707,70730683838633239379574991),(720,1837521980522823709),(721,1040437629077020841),(727,121510733349021),(728,157244793782415),(729,4722830383870988599310),(730,1116998272919207993),(731,1013415479005937688),(732,1121528812863414441),(733,1013415479542808592),(734,1044962122311065646),(735,16242204891),(736,9187568539678377894089),(737,1585333595798102089),(738,53330676514872),(739,827013467521006100751174983694),(740,70374851731473),(741,500916914189722934589693033385873897816104),(742,1288077327485755417),(743,396364600662482970),(744,6288141257870824840332470433357874),(747,1585337444088905816),(748,1585337444088905808),(749,9187568552321285021865),(757,7342514559495806952394095774220328),(770,119859652853787),(773,1040450275608486038),(781,120408805597319),(782,13208413748962376736809),(784,36271648864101102147436584),(785,2744448),(788,1085494517749383337),(793,1085495617529675945),(794,584378731421040985658298343599),(797,35063091929836598136856602),(807,68009715174664752241762432),(821,1080994218401956011),(823,8855495627750747005067),(827,38690090848694061415014456),(830,15200693639617891115056),(834,8523382168583667310797),(838,9187491979034602627275),(853,16443400371),(861,3210093800231058743313),(862,1085468127255666827),(863,112443752355270242096021554),(869,8634008572235994972295),(872,1089971726882881671),(873,172629432959026),(874,1630427866859126831),(875,8929206034605582499975),(876,330794342172799683370721218246018749218966),(894,8671010164919097753807),(895,3473536),(896,16107184249),(902,213856219643910),(903,8486466158039661658246),(904,216055242899462),(905,218254266155014),(906,213308745809960),(907,222652312666118),(908,224851335921670),(909,224853617901608),(910,1508763056686546982),(911,31435871654542306642878486),(912,3514655),(913,3547451),(914,3383424),(915,216057524879400),(916,32038452888361113923944458),(917,360331405865205777),(918,11806492734451232350225),(919,3481873),(920,68010047283621420145508496),(921,6855736722962762919847370011394073),(922,3449113),(923,3800421136337515782161),(924,3416349),(925,50033282596878),(926,3383583),(930,828762948898070675),(931,13824811023),(932,220455571390504),(933,216059672625224),(934,3539072),(935,7504788693721075031186426613301288),(936,3187015),(937,238049569194001),(938,3186983),(941,1666395641519685651),(943,3383599),(944,8302003213204337115264),(946,100953275899579284265820174),(948,30575955900957339381219707117501800465),(950,68010046828697926813040654),(951,13208620921142909927527),(952,14757908699015465558034),(954,3383607),(955,70373106712624),(956,10201260055),(959,3547447),(963,2629947),(964,70372771119130),(965,46524764912514075155380629188968103953),(968,13208332681418425950255),(971,136355079839911),(973,3088705),(974,2892097),(975,3547457),(976,3252597),(977,3099395317538511470598),(978,218258695880776),(979,3318087),(980,3318091),(981,222656742391880),(982,224306009833544),(983,157236001693722),(985,927827844632526872),(986,12684959900),(988,64685206127272410331078795),(990,3383631),(991,157233317101585),(992,11806925119054230061112),(993,3481935),(994,3514703),(997,34457559077345613054541842),(1000,70373106745400),(1001,3449175),(1003,3514711),(1005,9187564032779745624237),(1006,1121514516997619865),(1007,1292583126337929242),(1008,41377110008946352954966460263096967310),(1009,39881606673133523814349306689716191254),(1010,3514715),(1011,8560329705974331482318),(1014,576509136654090295),(1016,7121253956603356496011),(1017,1292563883072307222),(1018,1396163716999209010),(1020,3022976),(1021,8195009592078595304595239553302568),(1023,616559429491433382307091914888),(1024,9150512907648506642489),(1025,9187451442238298972310),(1026,1414193508939915290),(1027,38690090848689662831632432),(1028,8634112177563386011744),(1029,14462751814677760114728),(1031,9187568552323835429075),(1033,3481963),(1039,109413756493959),(1041,3481969),(1042,190221686366290),(1045,1013423176392753176),(1046,3449203),(1050,114363101438023),(1052,1414189112973738031),(1054,38688983926947801589170246),(1056,1585337444088873040),(1057,75264192533143952200892568),(1059,70375254491216),(1060,157783945527322),(1061,74962293200719307437859016),(1062,4722803382617142591562),(1063,69521315270132644193656966),(1064,3408000),(1065,3440768),(1066,24763916310),(1067,38689869442725882091987023),(1068,1441222253865271325),(1071,864786795631353905),(1087,117657945169943),(1099,86446092011554648097153052),(1105,616567590663134072626495529160),(1108,819750799357165583),(1110,70371898474513),(1111,6775072593529606585026371066912782),(1112,1117021362126258219),(1116,117659959230487),(1134,96722588789161495926153276),(1145,8523224524998146662417),(1164,8855202846491604951089),(1175,14832836817),(1176,113813011112078),(1177,20871069718),(1178,1360149213027319825),(1179,75264524642109967430238414),(1180,2629919),(1181,7674777888649368436870),(1182,2941231),(1183,9150621011629736509529),(1184,70373106745392),(1185,1085473625350676636),(1186,19193880598),(1187,1058459725644046478),(1188,932357836364963985),(1189,21542182934),(1190,4722659247634971279374),(1191,3449209),(1192,1053938529602715687),(1193,1121515066753458342),(1194,126458467762203),(1195,576496489652789262),(1196,8117553796212875042955),(1197,1089972277175771305),(1198,3088695),(1199,1292603468309790800),(1200,576527280542253112),(1201,15703859243),(1202,70375254458448),(1203,75264524655623515695136942),(1204,3481959),(1205,4722884455657577693222),(1206,4722803380417380696086),(1207,8523368657784717525126),(1208,8302021239699354034383),(1209,9187564034978970435768),(1210,119311240405195),(1211,977397681265098894),(1212,72846340956976084891861126),(1213,116562259992721),(1214,3547423),(1215,1288155947734974486),(1216,15100780560),(1217,7464226349789387355817909219360840),(1218,4021867631414115401768),(1219,11142297321521979711530),(1220,828762948495392903),(1221,1441214007528063023),(1222,3506304),(1223,211692274780913678),(1224,1080969474155085885),(1225,4746628607068213612759861215674510),(1226,11806898097456465788984),(1227,101167351095319),(1228,1585329197751664657),(1229,19193880590),(1230,1360145914559586318),(1231,75264487757631218826027176),(1232,124523824041332732282282032),(1233,8590172182),(1234,1013423728900579470),(1235,11437526296992653131814),(1236,16644964481),(1237,1058442131310518414),(1238,34458333921665900396068911),(1239,216198623455821838),(1240,936862535235281035),(1241,1058442681066307630),(1242,1121528814205984944),(1243,1040449725315334286),(1244,1932092074401251350),(1245,1044962122311065775),(1246,1121523864993988761),(1247,4722659249833927426065),(1248,3514721),(1249,3579082725450198679581),(1250,3449143),(1251,968375087236817043),(1252,8855419053355559501905),(1253,972895731307700371),(1254,3416379),(1255,157783274373146),(1256,1040449725382910154),(1257,1040432131049119914),(1258,3481903),(1259,972895730905047175),(1260,15100682369),(1261,2629943),(1262,1292596318665228310),(1263,252231818252861462),(1264,70374046162970),(1265,576524531696025650),(1266,4243161012903637884942),(1267,972895731106586825),(1269,576527279736946744),(1270,3547439),(1271,510089633608674139846841860230),(1272,284757342233196325944519417870),(1273,69521315274641193637101768),(1274,1040432131183337622),(1275,9150593984536427307062),(1276,1121530462063755417),(1277,986407080079843475),(1278,9150593972441799458873),(1279,106114953126063),(1280,106114953125934),(1281,213310893555784),(1282,1085473625686343855),(1283,4243021383170227748886),(1284,26296350433632499542474777),(1285,38689795628726339617996814),(1286,3416411),(1287,2842967),(1288,157236270325777),(1289,616564265157791339876579729574),(1290,136904835915888),(1291,136904834941030),(1292,968388282987126926),(1293,8855301943827094438029),(1294,123709084794958),(1295,106114751266862),(1296,2744607),(1297,360331405596770321),(1298,1085497266461343889),(1299,396364600662237198),(1300,96768768434215),(1301,106114683740217),(1302,4722852930459380867114),(1303,1044962120432017583),(1304,1040432130981970062),(1305,576496490189807633),(1306,10469515325),(1307,8892344067255361183910),(1308,13208413754460270542886),(1309,2842816),(1310,12766200861180407021594),(1311,216198623187353614),(1312,1504246261309030447),(1313,1080977169930862618),(1314,9150670557827942449320),(1315,16443138194),(1316,136904768463029),(1317,126454307012635),(1318,8590114830),(1319,132505715417264),(1320,70375254491224),(1321,72543814295617704243101838),(1322,1080987070167130256),(1323,1040445877024571527),(1324,11806492703664302841873),(1325,132502963200105),(1326,130307833077932),(1327,1085496168627437740),(1328,8486484158686758821927),(1329,9664323599),(1330,113812742193233),(1331,8892384600201830457510),(1332,31131869222130632009891854),(1333,2029371555880986820614),(1334,1918659564040838266886),(1335,3416435),(1336,1360145914492403726),(1337,3039591),(1338,828762947891413043),(1339,936862532081139847),(1340,12987084341976249262157),(1341,1085491220020134095),(1342,3947873475242431397902),(1343,50583642456086),(1344,1035934027704221720),(1345,1085473625417785500),(1346,132505379938511),(1347,14315218372491477352488),(1348,1058466322848465038),(1349,11806492734451232464944),(1350,981890832175677464),(1351,103915594293390),(1352,96218677321870),(1353,13355929156955451023407),(1354,3416427),(1355,1103514963975757970),(1356,32342123342444148407058446),(1357,13355960682153647882282),(1358,576519580202450991),(1359,1080959577744744497),(1360,1080943079768596527),(1361,129205501902912),(1362,8855378513267701153960),(1363,8302003220902328230038),(1364,972895730905194646),(1365,1013428127551529110),(1366,3449191),(1367,132506252378321),(1368,1040449725315760270),(1369,96723215973969597569703984),(1370,1121529913448865973),(1371,131956025983003),(1372,74962256289160680576843832),(1373,995413729243398294),(1374,1085485721589465289),(1375,8855301946026721869968),(1376,8486322008206566809616),(1377,123709622509772),(1378,9187523502031762817175),(1379,12987084350772745043985),(1380,136904298930380),(1381,119311240364231),(1382,1094492919300546707),(1383,1116998273120706712),(1384,8855486620552029077654),(1385,1121529363693240532),(1386,123709890977992),(1387,8634112159971199967296),(1388,7969961829225159319755),(1389,9187577558973267247304),(1390,1058442130840731787),(1391,33853797224871843798065196),(1392,1085491219147604166),(1393,136905573728361),(1394,1085496168560328873),(1395,19193372686),(1396,8486466157486550417496),(1397,1841985993033465862),(1398,70374046162966),(1399,157236001456153),(1400,133056142303399),(1401,9187564043225643098295),(1402,119860592492571),(1403,1040428282691068039),(1404,4722884447410435317786),(1405,27506161805062804009533446),(1406,127007620407462),(1407,157783945461786),(1408,391846155748876313),(1409,1121520016703504534),(1410,252231819058135054),(1411,8855450584058294812829),(1412,130307833176236),(1413,1085497268139204777),(1414,1121528813870252208),(1415,931027632500442595834974445593),(1416,1085496168627806416),(1417,8523206506205483950226),(1418,1288149354020200470),(1419,8670987647470515396778),(1420,869295894897729693),(1421,4722803380417313587217),(1422,19193372694),(1423,136354475982937),(1424,1040449725517127830),(1425,7674777888649368625296),(1426,1785883),(1427,32039965665507386935296006),(1428,911193692718559914615343013959),(1429,70374045990929),(1430,1085494518957400233),(1431,75264524651099022461124785),(1432,1089971727017304233),(1433,70372099964954),(1434,7674777888649905578151),(1435,12765628834200420999194),(1436,216198623455789070),(1437,576491542320398358),(1438,8301818543626697916550),(1439,216198623455789073),(1440,114363102478471),(1441,932356186828890247),(1442,8892389113150192607367),(1443,1616822506151526422),(1444,8486475169637500305608),(1445,1585329197751697487),(1446,10552551026193108426806),(1447,75264635363109005894017224),(1448,1121520017039089872),(1449,8486331036855090659496),(1450,1089987120582672534),(1451,8486488679886492393677),(1452,130307229155533),(1453,4317051569790144544820),(1454,13208413754460270772294),(1455,1053921480863506454),(1456,75264192600716640590872729),(1457,1612380482799722566),(1458,1121523315976364201),(1459,8560329705974331457736),(1460,1040455772629557383),(1461,70372771053594),(1462,1121530463808970968),(1463,936862535235461255),(1464,1085495066498629805),(1465,91282754871981364071415822),(1466,1080992019110232231),(1467,38689574101144475063762962),(1468,614085967264501865862003212471),(1469,75264118786712700272099528),(1470,1121530461929537689),(1471,1837521980254511180),(1472,1040450275608510671),(1473,1121528814205984976),(1474,576522879072927791),(1475,157235464585233),(1476,1121530462130938039),(1477,1585320401054597185),(1478,9187455941986816770182),(1479,32342123373969347879084049),(1480,124528251687765581851271193),(1481,70730683825120790760251596),(1482,8634058125577939419334),(1483,1085496168627699916),(1484,1842020077893926918),(1485,224855966539786),(1486,1842129483595890698),(1487,9187573055923462799573),(1488,8855473083357954695207),(1489,66524816007216),(1490,9187564043223428407462),(1491,8590680086),(1492,186368428949510),(1493,8590147606),(1494,117657945956491),(1495,16107962497),(1496,75264487744115471537578184),(1497,118209782145162),(1498,4362469405),(1499,986402681496641678),(1500,5050921700596626533153960816468146),(1501,1040449725516931207),(1502,9187573055923462873301),(1503,576509136654090262),(1504,856689267197407851383156326406),(1505,4722830402015615115286),(1506,7261402250730260869058943500255270),(1507,10330568541175852204040),(1508,11142090152090762821673),(1509,945838393240854617),(1511,15975456864322124636174),(1512,12322934001327489499150),(1513,792729753094414482),(1514,1666466560019808338),(1515,8523382168583599734931),(1516,544983389170769934),(1517,75264118786712700137881800),(1518,130307833176253),(1519,111610229284998),(1520,30830486416546749686562822),(1521,75264524642109967228846280),(1522,1085496718383251629),(1523,576523977913352218),(1524,1121523865061171383),(1525,123624987840968476690931730),(1526,4132561606655254822952),(1527,1504253408134668358),(1528,8929206035155875692742),(1529,1085494518957662409),(1530,1842015679511912458),(1531,1121523315976626377),(1532,132506990485680),(1533,134706416214162),(1534,616567892968420991323814166711),(1535,1558304301049856011),(1536,972895730301067417),(1537,846849518089030855946956030024),(1538,1558296054712647709),(1539,127558852821063),(1540,130305953980587),(1541,3431499767861029175324),(1542,576522881220673615),(1543,1585329197751664719),(1544,118207567044679),(1545,1630361895557636173),(1546,886437913989574825051809439842),(1547,127008761258150),(1548,1040450275608019079),(1549,75264524660117768534352077),(1550,9187564045425672847533),(1551,118207768879242),(1552,157233853972505),(1553,1040455772025577647),(1554,856725237389638869256136818714),(1555,157244793782286),(1556,1085496168560591049),(1557,1666466566462398514),(1558,157233853997081),(1559,1121502422705299632),(1560,75264524642109965081100456),(1561,1089971726278901906),(1562,1121523315238314134),(1563,1540294300318351379),(1564,1121528814004502732),(1565,136903762043084),(1566,1121523315976560841),(1567,1040450275608289415),(1569,38689205292383034576945177),(1570,1121529363693281496),(1571,9187568552323835470040),(1572,1121529364297220297),(1573,8892389116998885998797),(1574,1819489987679584296),(1575,101716906614956),(1576,1121523865061171353),(1577,136905439715529),(1578,66526963761232),(1579,43435071823920),(1580,1612416766616059942),(1581,1121529912375042229),(1582,134706416484541),(1583,66526963794000),(1584,1121520016703463627),(1585,75264561576132710451806408),(1586,75264229494205337832972438),(1587,19647073908766206983225350),(1588,132506990280785),(1589,1085496168560664777),(1590,4722884455657577725994),(1591,1121530462130856089),(1592,9187573052624927908041),(1593,9187564043773251289260),(1594,1044962122311327951),(1595,96725502843260249536028713),(1596,576487143736950822),(1597,1121515068766748853),(1598,9187564044322335940742),(1599,576514084792131671),(1600,15717659162145441464860687),(1601,1842007985816502312),(1602,25995004526041467670028294),(1603,1842034374364004401),(1604,157236001693710),(1605,34456489031063754745643026),(1606,109415461452963107158966287),(1607,127006881923177),(1608,8855486620551492485288),(1609,4722830383871055749134),(1610,1094493471136735379),(1611,1085496168627699915),(1612,9187564043225576104141),(1613,1058460275534569670),(1614,9187564044874642219212),(1615,36271648864101102483046444),(1616,1085495067505270953),(1617,157236270391351),(1618,1085496168560468137),(1619,113812742193227),(1620,133606837706953),(1621,414381198463385614),(1622,38690090853206458142302296),(1623,599232500292500697545736077446),(1624,12765628834750780792858),(1625,544759813907237043329574289551),(1626,1044962121035997319),(1627,9187568539678109270162),(1628,576514084724908058),(1629,4722659247634904170513),(1630,119310837670039),(1631,1121523315305160857),(1632,100067437764751),(1633,12618090910408166268950),(1634,70374851534873),(1635,111225898316026437949849648),(1636,576949579437753854169768378502),(1637,1085463728873414795),(1638,62871780463817277515817103),(1639,70374045958161),(1640,134705007132872),(1641,252231819058159630),(1642,8892375600151817486536),(1643,216198623455821841),(1644,1121520016837714127),(1645,1121528812863496361),(1646,1121529913448792243),(1647,824254950485975175),(1648,1121529364297031849),(1649,100615582834826),(1650,116008611299462),(1651,116009685147786),(1652,6125540257300004097690147737665578),(1653,544997681681326127),(1654,1116992773347090489),(1655,1504245711217672239),(1656,968387729405624455),(1657,27447746566),(1658,1747432393037717551),(1659,98967926169768),(1660,1013428677374443677),(1661,1639371844329545772),(1662,1819489987075645487),(1663,62126769537071),(1664,1085463728873414798),(1665,1085463729074946190),(1666,932356186829086859),(1667,981904030141407378),(1668,8486322025257252274310),(1669,32039412254177976394047494),(1670,1053938531213361290),(1671,1053939081573400742),(1672,9187564045425740357849),(1673,1085463728604979342),(1674,1085496716772638891),(1675,70730204160228680669446282),(1676,75264487744112170787610774),(1677,28723388481),(1678,932341891634348177),(1679,1049465169229701254),(1680,157236269916174),(1681,67707852753721205614714937),(1682,2351232),(1683,70370489188366),(1684,968388282986668167),(1685,576523978249003034),(1687,111829881547431942942285874),(1688,113811198722191),(1689,972895730300936330),(1690,1396179110161997846),(1691,10552591572331100192815),(1692,119857237458958),(1693,70428415436174596618125454),(1695,157244793782294),(1696,98416425255046),(1697,927827293735608342),(1698,8486470663288824971398),(1699,599233709660938544266187636774),(1701,157235464757270),(1702,1040432681274695830),(1703,216198623187353617),(1704,8523413684433464967302),(1705,75264229323044360253939868),(1706,67707557569739948162424879),(1707,3800277003555106373646),(1708,1040455773166289031),(1709,75264561576132708304085172),(1710,1040455773166624934),(1711,1612398074918617126),(1712,69823804979453883109982342),(1713,73148498413213370851410054),(1714,936862535235256395),(1715,96768768565387),(1716,1062978720112394410),(1717,72543814313632103021019278),(1718,132505983983792),(1719,3506368),(1720,1396179110161997862),(1721,1035937327380496551),(1722,977399330801049742),(1723,1044962121573064870),(1724,128107534688406),(1725,9187577545776375971992),(1726,569517103203367493799097589785),(1727,73148498413213370851410063),(1728,127008760782983),(1729,1062978719843958827),(1730,1441237651255992368),(1731,1085496166949920910),(1732,1121528813870399654),(1733,1022436975872401546),(1734,8855446079355061403737),(1735,8855220860889174908988),(1736,576519579531337754),(1737,1035947225669755014),(1738,8855306450725726322766),(1739,15717511525130361974661126),(1740,8634058125027579117706),(1741,508950193299996689),(1742,113259361722383),(1743,8855301942176216121404),(1744,12322888959833724805134),(1745,111225898279992691517685777),(1746,1558357077607989274),(1747,113260167282715),(1748,131951865233435),(1749,123155772080155),(1750,391843957598208014),(1751,1121515068766822581),(1752,23575750664013640577925126),(1753,927847080649941007),(1754,70729134109445421756694666),(1755,1080987069696835665),(1756,69823804974949733793915053),(1757,1094503917571063974),(1758,128655277023401),(1759,995415378779332754),(1760,788225053686874250),(1761,1080977169931051089),(1762,123159933321309),(1763,75264524637605818181296335),(1764,9150670557278186635437),(1765,7674777880953391005831),(1766,9150566928848098377817),(1767,9150634525731381903510),(1768,1085495068646342832),(1769,73148498417721920294600872),(1770,1085481872090595501),(1771,833266548525547670),(1772,12322906976431257542726),(1773,128759063745547435294624661513),(1774,968374537145409671),(1775,136902151184556),(1776,1067476821309317323),(1777,517961789661962269),(1778,1094475326778867880),(1779,8486321992267675230262),(1780,121510666248348),(1781,131954280636463),(1782,1080992019110371495),(1783,9187577558973266985127),(1784,75264561576132708304060583),(1785,13577348635934797389872),(1786,1085496168560730313),(1787,1085491220020134100),(1788,15827824379233628250182),(1789,9187573055923462873261),(1790,132505379938449),(1791,7637780809464317075622),(1793,5050924179499573091306492118180023),(1794,131957033476281),(1795,1630362445917470767),(1796,1121523315976298665),(1797,130304208887976),(1798,119860391796882),(1799,11142315362309238030383),(1800,1013423729169260689),(1801,16644833409),(1802,73148535450834849361936523),(1803,1121502422369714342),(1804,118761685573767),(1805,1117024664621293736),(1806,12765664862997775466522),(1807,1117015863091470423),(1808,1117015867252736089),(1809,1080987615895617552),(1810,1080981022584717456),(1811,9187577559523358728417),(1812,15100780568),(1814,8597218685024632193230),(1815,130304812941480),(1816,8486479664990051819654),(1817,96768768655499),(1818,1089972277175812262),(1819,1085491219280551951),(1820,128104850071694),(1821,1008889885857865751),(1822,10134487054),(1823,1121528814071316649),(1824,72845418453126567274324120),(1825,157236001480729),(1826,1085473625149415592),(1827,132504104632497),(1828,134706416558269),(1829,19194413070),(1830,1441205211435073592),(1831,9187564045974489211056),(1832,13208386729564038815782),(1833,128106460790951),(1834,113259362132049),(1835,1067481766359851174),(1836,869298094457921712),(1838,9187577550725185020087),(1839,8590680078),(1840,40047760296415756308813478763324555420),(1841,579423645352723829443040526383),(1842,74962293200719305290121384),(1843,13208337187767973437478),(1844,96768767614991),(1845,113813212414094),(1847,126457662332999),(1848,7600707103106110111766),(1849,111230030706454522499825711),(1850,12322933991431280402446),(1851,74962293209700666021634215),(1852,101167351849095),(1853,130303940485286),(1855,4746653365566915461945481910894726),(1856,75264635363083714307678358),(1857,9187573055923462529205),(1858,16242204843),(1859,9187573047676252905653),(1860,136354877808745),(1861,936862535235526801),(1862,16322417233370934451429382),(1863,1089999768255258822),(1864,1121530463808970936),(1865,108203104088588605979025455),(1866,31133197554356918801719306),(1867,8265069165717538734161),(1868,936862533691826311),(1869,828762948898177171),(1870,1121523862846480534),(1871,1121523865665069209),(1872,1062225701984066208323351543830),(1873,75264524642103368145567896),(1874,1089998118115131558),(1875,7600851288121161212048),(1876,1058442681200779430),(1877,1085473625417834557),(1878,1121523865665241272),(1879,1085482423054205080),(1883,616566986015765835073273209015),(1884,1053942371987087403),(1885,74962256293718160435437736),(1886,134706416476340),(1887,1121502422705234089),(1888,8633900484195738050732),(1889,13872496542763753201720),(1890,9597616150),(1891,1841985993033531402),(1892,15052944032347686764569),(1896,136903225057464),(1897,9187491977930661314694),(1898,1085481873164337325),(1899,968375087236792467),(1900,1040432681274720431),(1901,114363102224523),(1904,1121529363692978356),(1905,1121529363625943209),(1906,136901614297260),(1907,15705260147),(1909,14631010331),(1912,8265123242997524987979),(1915,8633868956249298886791),(1916,1504246261309030414),(1919,409853957524242446),(1921,409853957524242449),(1922,481935191129317393),(1923,1085495067438088337),(1924,1396163716999208998),(1925,6125438744705404038538038238920710),(1928,11806492730053185994799),(1929,11806492703664571342873),(1930,1819518574713471015),(1932,1008919572671488015),(1933,1080969473349263407),(1936,8043298378478862409742),(1937,13577312602188029632529),(1938,91282533493058971835424782),(1940,15680196381248863199246),(1941,1121528813467541680),(1942,15975425339125202829350),(1944,828762947891437703),(1945,828762948831068275),(1946,6125540256393235927987932551790632),(1947,10847144907794660253719),(1948,74962256293718159898493070),(1949,114363102445583),(1950,1040445877024596103),(1951,1914089222441812010),(1952,932341891634380939),(1954,824255500577259655),(1955,9150269686874108518416),(1958,26105569286),(1959,1121530462734844057),(1960,117658213859355),(1961,75264524655624065786445995),(1962,1085497267669303441),(1964,9187573055923462774873),(1965,8117553800061904306330),(1968,96768768655375),(1969,8486515704233438339277),(1971,792729753094307879),(1972,1121529912375124149),(1974,213858702778378),(1976,1085473625216540847),(1978,1013430876934668495),(1979,162181455118376),(1980,1288149350665551919),(1981,100949475365900790123339790),(1984,1085495067438227601),(1985,11437526291494759424041),(1986,767614100285683728870908674075),(1987,234211372563652614),(1988,1360184397399408654),(1989,222654258888719),(1990,1360113478899441702),(1992,1085495068646301872),(1993,1121530462734917785),(1996,1414189110893363247),(1997,19194372187),(1998,1040432681274704047),(1999,75264561576132708304052391),(2001,1013416031715492012),(2004,1639371844329496620),(2009,103916131229862),(2010,157236270325807),(2011,2398310943704054120463),(2015,9150404801458388541468),(2016,932341891634348167),(2017,96768164479022),(2018,3288653839),(2020,391843957598208026),(2021,9664061455),(2022,932341341543014539),(2025,1121528813870096557),(2026,932341341542989959),(2027,702640709861343247),(2029,1008892638462214160),(2031,1121528812259319953),(2033,824254950418817166),(2038,12618469225971206258775),(2039,9150404794861318774800),(2042,1121528813870317752),(2043,981902378725490711),(2046,481935192270168081),(2048,2068966728099994729561739118305286),(2051,8634098644228005576842),(2052,1121529912375025817),(2053,108202698242195238399959087),(2054,1121498023584923801),(2058,13651108582384393183287),(2061,1008912429671514140),(2064,4169446095851568209937),(2066,596757829619378413292138127536),(2067,19194920974),(2071,1080992560945946667),(2072,1080963428250927248),(2073,8855364976073895190575),(2076,85771570864144),(2084,136354072559643),(2087,136349643186265),(2088,981890832175677456),(2089,10552465437457210073166),(2094,117657945514073),(2098,8892393606851329228952),(2101,1089975026022015142),(2102,927847636646879247),(2106,517963990832963606),(2112,8117414155483744403483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2386616 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x369c6ce884915cd 0xea40cf837d112a 0x40c41fd484986aa 0x238403b82bf1092) (w 0x365445981d900da 0x41c0df8e7087f7 0x40cc1fd831d1c2e 0x22cc0ec807706aa)) (q (w 0x76447081a71b2a 0x7666ca88b300da 0xfee0ec81a7175d 0x6e40fc8fa30751) (w 0x3372424c351036e 0x67c1ca8c2f040a 0x385c0dc8e35036e 0xd440ec8baf1092))) (q (q (w 0x762424c1d91352 0xeb421749e99352 0x31065ba8c91179b 0x289c28e84331d29) (w 0x31045f48535089e 0x1f4c47d81930432 0xc743a0812b020e 0x1a9c4cd800b02de)) (q (w 0x76c03e809f0d82 0x241c1be8a8f1bde 0xea46ff89231dd6 0x280458c86f50dee) (w 0x223c1aa81bd1ab6 0x24745d78251034a 0x2ad46f68e16889f 0x2b22620c2d31ed2)))) (q (q (q (w 0x18544918be9083a 0x2ab430186010bce 0x11d41da8b1d0e82 0x5bc083826708ee) (w 0xbec362831d185e 0xd540df8def1f3e 0x24ac0cf88a7123a 0xbcc5fe46039882)) (q (w 0x31043018e1712a6 0x113e5d78355089e 0x254c66c8e991da5 0x3e7470b8a0101be) (w 0x94422781dd1a9a 0x30ba227cbaf06aa 0x6fc8358e352062 0x1d0c37a89d504be))) (q (q (w 0x20c4d78e4b12c6 0xa240cf88a702ae 0x23ac43a844f1166 0x27a41aa8929175e) (w 0x7660ec83fb1092 0x35a450684d31b49 0x241c592873f0386 0x28fc106820f042a)) (q (w 0x20c59f86f9204e 0x21d448e892b16be 0x30bc13b82b70d06 0x41c16f8fb305a6) (w 0x37c52386ed1d22 0x7641aa8e170642 0xea40a48e4087f7 0x2e241fd81bd055a))))) (q (q (q (q (w 0x385c19080df148e 0x3e421fdc1d906aa 0x413b85f70c72 0x248c48380831e0a) (w 0x32a437a86f710ea 0x3962227ce130d26 0x1a3c33281bd1f66 0x134c0e1891c8c07)) (q (w 0x16542ee88250dfa 0xb7c1a988fb0312 0x38d41078215020e 0xe9c77f825f0642) (w 0x1be4483860304ee 0x223c495892d094a 0x1cfc50688a7034a 0x20c725874313aa))) (q (q (w 0x6260cf81a710ea 0x24745ec89d111f5 0x19142f386990812 0x9dc34786591c0e) (w 0x248c4b1899d06f6 0x273454a89d50312 0x55c725873f0e86 0x24ac44788a70106)) (q (w 0x67c227892d10ea 0x129418081a7034a 0x6260ec83fb1c26 0x30bc701837d1cc5) (w 0xb7415686f50d5e 0x291c5c482bf037a 0x21aa1fdc07701be 0x30bc15b864f115a)))) (q (q (q (w 0xc8408383fb1f66 0x1dc03683551c2e 0xc4a036c1d90312 0xbcc74e8e910d0e) (w 0xd5418b82d105a6 0x4c4293893a8313 0x325a168ca850292 0x28c189c4750c96)) (q (w 0x2a145c182d10012 0xac5798e910d8a 0x62418e80f5165e 0x2d4a0c4c355056e) (w 0x30bc17782fb1d22 0x1f820c4c3550312 0x39e437a86f70936 0x92c63e826f0d1e))) (q (q (w 0x30bc0de8b711fa6 0x6260c48e4506aa 0x1d9c3908ae7112d 0x1f418942d184be) (w 0x35cc63a868905a2 0x113c5918af10f2e 0x9dc15b81a5033e 0x12940df88b30602)) (q (w 0xc4e0c480771c26 0x3e443cb81a71645 0x1dc70984a50626 0x764459806d0312) (w 0x7946b98b6e80db 0x20c7a3814a8313 0x79670980768297 0x79467086f51c7d)))))) (q (q (q (q (q (w 0x1b44a182b3033e 0x55c66b406d83b2 0xfee03487aa8627 0x1e22036c06d11d5) (w 0x29ea227cbab132e 0x18e42a6858b149e 0x1e5c0ee866515c2 0x12947c88a370d1e)) (q (w 0xd2c1a881bd06aa 0xd5403b8e13054e 0x3abc74581aa86a3 0x18bc5c481491c62) (w 0xbec1c581db063a 0x28147d98f711492 0x79415383511f3a 0x2f4c06e815289a7))) (q (q (w 0x1b2472485930a22 0x2a1206ec6f71d7a 0x2e2406e86fb0d82 0x126c2358d690ade) (w 0x28434790650802 0x8fc547824b013a 0x79426981bd1632 0xa9c1a88f9d140a)) (q (w 0x74c1558ec081bb 0xd4406e81b9036e 0xfe473040dd854e 0x397431c83af149e) (w 0x12943478f910cc6 0x2e245dc86fa8557 0xaac2f88e6505ee 0x250c0de8f7105f6)))) (q (q (q (w 0x3e440cf868f0496 0x28147ce80dd094a 0x1b415388eb06a2 0x18245ba406d83b2) (w 0x766261851a81bb 0x232c46b8d2f1199 0x3742155c8d311a2 0x106c23c42f78c66)) (q (w 0x175a1a8c0a107ae 0x18c434844018a7a 0x134e4d8893a88d7 0x312a2a6c1d70311) (w 0xa401146038762 0x7e24f801e8053 0x213a1a6c34d0e89 0x1c247884633800e))) (q (q (w 0x1bf66ef80228c9f 0x24a3a2c707158d 0x1c1c33e40938e06 0x1c16382872c8cfb) (w 0x1ffa396c3af1145 0x1c2c42647978ac2 0x39e073852c8fc3 0xd4a269c00509a5)) (q (w 0x1c2446e4353821e 0x19de38586768e13 0x9ba36cc6d91641 0x1c0455c426f8bb6) (w 0x1a2c30386568bb7 0x199468180591ad2 0x1c0614e821f04da 0xe7e1cb8023073d))))) (q (q (q (q (w 0x24a385c6fd1351 0x8c6a340938d9a 0xbc60dd82f08fff 0x39a412c7071415) (w 0x1c1c60640e781be 0x1b661ea86d89093 0x27ba426c1291a31 0xd54137484f853e)) (q (w 0x176e36685da84df 0x31ca44bc19510e9 0x159c52e48a38c4a 0x3d822b3c9b5161a) (w 0x1aa429548ad84ee 0x2b9c0ab8afe8d53 0x1b41be88cb8122 0xb3449548d79166))) (q (q (w 0x237602081c30dee 0x8ac32c84451c0d 0x22cc2d585ad11ba 0x35f447d422b9246) (w 0x98411581bc888b 0x2a544ea8e5906f6 0x1cfc3a18277139a 0xe14573831302ae)) (q (w 0x232c0488875070e 0x250c4b188d7034e 0x16b445388b300da 0x16a41d98df5123a) (w 0x79403b89a90b56 0x1116222888e8457 0x23e41df80ad1c85 0x22340df83151af2)))) (q (q (q (w 0x2f740d2826d140a 0x185448d8e650486 0x374417b8df517f2 0x16a403688a515aa) (w 0x8ac15385ab0b5a 0x2b60f280771352 0x9b450283151b9d 0x90c5ee81a5088a)) (q (w 0x37d45fc81a71cca 0x2b456a8dd105ee 0x1b422b822b054e 0x1dc4d485ab0b52) (w 0x69422240ad83ca 0x1be4056422b834e 0x22cc34a8e06815b 0x23ec6dc86df17b2))) (q (q (w 0x18541d48ac3064a 0x1a4432c824b0cce 0x14d422b82ad0d1e 0x287a17bc06d010a) (w 0xde2222c277133a 0x3e741be88b312c6 0x6f41a584451cb2 0x2a544a789d505ee)) (q (w 0x1cfc3a08743139a 0x21d40428ae702ae 0x69c2f0888f114e 0x19c403681a5033e) (w 0x17d4652892d1246 0x26a437b892b0df2 0x98217bc1e500ee 0x6fc0ee88b312c6))))))) (q (q (q (q (q (q (w 0x288c4ea83b50c26 0x21457381570e86 0x11ec25b88a710ea 0x17d417b85e3033e) (w 0x2b403686f90dee 0xbde0f280771352 0x37dc1d789f30455 0x392a2d5c06d08ae)) (q (w 0x11146e84667833e 0x155c31c85510ce2 0x27544a184570456 0x229c0ab818f0e86) (w 0x69c43a8085033e 0x2b44d482f70b56 0x79403b806d125a 0x11143018922888b))) (q (q (w 0x250c56185570c72 0x1b422b819f0456 0x26a449682f70b56 0x2b60f28077015a) (w 0x2a544838a931245 0x22cc2d8827085ef 0x69c0cf80ad1ef2 0x274c115444583ca)) (q (w 0x1cfc17b892d1166 0x1b422b8243088a 0x26a415681e5015a 0x31a454c422b80ee) (w 0x23ec4918085021e 0x241c44788a710ea 0x8ac0d3819f034a 0x79403b89a9055a)))) (q (q (q (w 0x2b0a115c06d015a 0x33ec11542f79daa 0x120c3d5881b05ee 0x1cac2cf859d0bc2) (w 0x21420785750eda 0x229c43a892302b2 0x67c056806d120e 0x8b433881e5034e)) (q (w 0x8ae03b89a9055a 0x223c453835311f5 0x2444d942f7925a 0x1b3c3c5435380fa) (w 0x24b444788a710ea 0x38d46198325020e 0x195c2f286070d36 0x10242058a6f0e6a))) (q (q (w 0x3ed439d873f0e82 0x1c0411084c31166 0x272c07f800b0a26 0xbdc61f8aaf09de) (w 0x1a3c2f085df06a6 0x3724345892b0d8e 0xab411586f50cca 0x69403681bb045a)) (q (w 0x26a40f281a7033e 0x3fe0568077120e 0x8862cf859d0f55 0x16040be84c907f5) (w 0xcc00e83bb0442 0x1b4c0da82cd0e2e 0x21d45928281042a 0x263c117888f114e))))) (q (q (q (q (w 0x1ce43a08907147e 0x64439f8a0d139a 0x1a41198bc4803b 0x16040be84c90d32) (w 0xf0c57d846282fb 0x178c078847b0772 0x5f42ca859f0b3a 0x24740c986d3059a)) (q (w 0x223c4538875164a 0x2940208ac3125a 0x3e74331864d04e2 0x1f0c00e88b31cee) (w 0x27345068735155a 0x1cfc3a087430e72 0x6fc083812d0322 0xdf41778fb3063a))) (q (q (w 0x69403684571cb2 0xb7c0568907034e 0x67c4a181bd0696 0x1dc4d480ff03ca) (w 0xd411081b4803b 0x5dc05a80b30906 0x120c0078bc081e3 0x18403180b50166)) (q (w 0x2c07885830812 0xc8415f812d0da6 0x275412f81bf0636 0x83c4e68a0d0e5e) (w 0x26bc39f8743041a 0x229c43a8b250cce 0x5b448381a5111e 0xd2c4e382df015a)))) (q (q (q (w 0x3fc0cf8943037a 0xa9c05388b304ee 0x115c0d380771352 0x1bea03bc1e500da) (w 0x1a4c0568077003a 0x6d41c38178803b 0xd1409f833d0162 0x1f3408480cf0e66)) (q (w 0x16141d582210f96 0x1ce450687350906 0x1cac2cf859d0a6a 0x15d43b6873f0e82) (w 0x248c0ac8d21081e 0x24b444788a710ea 0x1b400e892b0dea 0x7940d3819f034a))) (q (q (w 0x7628a80ad120e 0x131403282190099 0x120c22c83c11246 0x104451386f508fe) (w 0x43c5ec892b0e7e 0xbdc0ac8d210a86 0x24b444788a711f6 0x241c43a8085003a)) (q (w 0x67c0d280ad00da 0x171a00ec1e5034e 0x41c0c8404d87ba 0x29e296897d00ef) (w 0x219a056c10f1101 0x1cda058c8ed1422 0x69c44788750912 0x1c1c0368913034a)))))) (q (q (q (q (q (w 0xd1c29c8140819f 0x6d407687830f56 0x19c0348d970e4e 0x1c64764814080cf) (w 0xe141bb82c305c2 0x19c077810f02ae 0x2d401a806900ca 0x273439a872f016e)) (q (w 0x1d043a183c1076e 0x23cc0c886bb0e7e 0x223c43a810f0912 0x244c48e81a5034e) (w 0x1b41cb8301019e 0x1c1c00e83550d9a 0x1961fc80dc806b 0x2fc2033c6a518b9))) (q (q (w 0x316c0308b510b1a 0x77413182671a76 0x2d44598a0100c6 0x19c1d4827704be) (w 0x2c18d81bf03fe 0x4ac09684bb0d56 0x10241da85310a56 0x290c511872f13aa)) (q (w 0x12243a18b890de6 0x21d4333855902ae 0x115c5d781a711f6 0xd400e835500da) (w 0x244c0d38a62806b 0x24a401a870700da 0xd40cf88a6806b 0x67c5d74035975e)))) (q (q (q (w 0x24745e188fa80c7 0x1b4667886680cf 0x21b45258b2a819f 0x69c01a80cf1786) (w 0x156429a806d033e 0x9347cf40cf803a 0x33c083831d0642 0x354a067c01d06aa)) (q (w 0xffc63186371882 0x1bcc03684571c4a 0x7206ec01d06aa 0x1bdc6f440ed9aa6) (w 0x1bcc62080ed0c6e 0x3742f1801d06aa 0x37606781a7033e 0x25a40838e6712fd))) (q (q (w 0x1bfc18e81bf0e42 0x356c1798953131a 0x18545c4806d006a 0x37400e83550de6) (w 0x1d82067c0cf033e 0x2cac0cf8f511c7a 0x33c43a806d010a 0x20a2067c035034e)) (q (w 0x41c30a8da30ea6 0x15643b086f311e6 0xd400e835500da 0x353206ec929019e) (w 0x3b600e83551c7a 0x18540df8a130c21 0x22cc144876905a2 0x115c06e808501da))))) (q (q (q (q (w 0x740d2803506aa 0x1224067819f034e 0x3432067c06d1252 0x37666f86130ca6) (w 0x33e0d380cf10e9 0xd4076c25b1165 0xb406e40ef819e 0x3b646a68d411cf2)) (q (w 0x37600e835503ba 0x27fc5238bfd12a5 0x3bc06e86f50966 0xd5470b832101be) (w 0x100c37640f1803a 0x356c25c82f312a6 0x385c07780dd06aa 0x36d461740ff803a))) (q (q (w 0xd5473c80f113fe 0x3bc06e80ff1882 0xc8406f800b003a 0x3c600e83551c2e) (w 0x12143f787bd0099 0x24a409589131696 0x1bdc6e2831d0016 0x3b046f88b190d4e)) (q (w 0x1f41338c2f05f6 0x3c46f781db00da 0x3bc06780dd06aa 0x2a3c61740ff803a) (w 0x7462081bd0532 0x3bc06e80f103a6 0x333c43a40ff81fe 0xc741d48107054a)))) (q (q (q (w 0x3fc6f88f9f05f6 0xd546f7806d006a 0x3bc078801d01ba 0xc7408383a281ff) (w 0xa9401a86f91f3e 0x1bd46ad82fb0752 0x3740788def01fe 0x115c077801d06aa)) (q (w 0x41744b240dd80da 0x3fe3118f7a81e3 0x29340838ad11d39 0x741aa8d5b0372) (w 0x5943954159806a 0x1bdc22b88fd1de2 0x23bc0ac86f51216 0x242474b808501fe))) (q (q (w 0x33c01a890d10d6 0x5620bbc06d08ae 0x1b404281798dee 0x2934087888482fb) (w 0x7964788035032e 0x5f448e80ff11f5 0x3fe0368085006a 0x1c840f28da10161)) (q (w 0x1bfc4c68d390f86 0x5dc6e1803502b2 0x132058c06d08ae 0x200c6a2404d8c46) (w 0x5ac60781070a6a 0x1f1c3de897d0fde 0x56600e806d08ae 0x5f6491840f120d)))))))) (q (q (q (q (q (q (q (w 0x1bd4026815917a2 0x37400280ff0162 0xd40bb84571b86 0xea026c06d010a) (w 0x2c44818ab70dea 0x1b4042817708ae 0x3ca437f403b809a 0xec0bc891711ea)) (q (w 0x115c6e18085009a 0x21d401a817700da 0x74c17d87f08077 0x30bc06e80951bde) (w 0xec00e8355054a 0x9ac10e8394809b 0x30bc0cd804d1f66 0x37400e82a5012a))) (q (q (w 0x33c01a80ed0076 0x23f442a8da28077 0x16543f1890d10d6 0x2b745c6804f08aa) (w 0x17d432486510df2 0x1bb465e86150c26 0x291c6f284bd12a6 0x9dc14c82a513fe)) (q (w 0x41c0778f9d0b46 0x1b422b8e170642 0x33c01a801d06aa 0xec06e8009000a) (w 0x1340ee80ec809b 0xd606780350076 0x9bc01dcfd31145 0x30bc01a83550dea)))) (q (q (q (w 0x265c4c7404d803a 0x134491896314fa 0xdf403682510122 0x6fc00e8355185e) (w 0x3a0c65e8e8e809f 0xc7407a8b2f15e6 0x741aa806d08ae 0xd415682b3037a)) (q (w 0x18547288a168163 0xc5c6f28e9d1256 0x94433889230162 0x24412f8763155a) (w 0xd415682b3037a 0x1b40df8277003a 0x33c37c9026819f 0x24412f87670e42))) (q (q (w 0x1b40df804f04ee 0x108c6c18f02809f 0x23ec0968c3b1a82 0x17cc341809113e2) (w 0x14d443a8e55123a 0xadc4838e910dda 0x291c1cd892b04ee 0x115c37a804d0df2)) (q (w 0xc8406f806d04a2 0xd40278e1706aa 0xadc5af404d803a 0x41c83583a904ee) (w 0x7401a83550642 0xab41598de4819f 0x1c846a540dd806a 0x30bc1be8f990f1e))))) (q (q (q (q (w 0x13449180cf01ba 0x41c70b82bf00da 0x741aa804f0642 0x1c746d0404d9226) (w 0x1e5c48e88fb077e 0x2fc05d84bf0356 0x1a3c30a81bf08f6 0x92c5b8807d04da)) (q (w 0x6dc58c8a8f047e 0x3e74502806d08ae 0xd5402688b3054e 0x23ea027c035003a) (w 0xd5473c800b1dae 0x3c8449540bb803a 0x19b437a86f9111e 0x2ec28a85710762))) (q (q (w 0x6ac04a80bf0d1e 0x18bc5c485350292 0x3dc452482fb063a 0x22cc1538a05072a) (w 0xd400e8355009a 0x6f205dc07d009e 0x2ec0cd838b109e 0x281403684571cf2)) (q (w 0xd5401a804d1166 0x32a027c04f003a 0x13c139827103b6 0x22cc1538f9d140a) (w 0x741aa8035009a 0x2abc3608b88809b 0x6f4125868f0bc2 0x28140268f7105ba)))) (q (q (q (w 0x741aa8035054e 0x2dec2558972809f 0xc74769813117b6 0x213c0528009009e) (w 0xa9c0d38f2b1f3a 0x69401a806d08ae 0x741aa8e79009a 0x2cbc75b80b0809f)) (q (w 0x13400e835501ea 0x19a058c035054e 0x2e944a985350ab2 0xa40368107062e) (w 0xacc15681bd003a 0x19e0588035009a 0x367403385690641 0x115c13b82a71166))) (q (q (w 0xa41aa81a700da 0x19e01a804d003a 0x8fc01a804f1a05 0x1b600e8067185e) (w 0xbbc0cf8dd50729 0xd40268067185e 0x291c5c440b1803a 0x374c16b80b10bc2)) (q (w 0xe5403683551506 0x7461782ef033e 0x3f4c01a804d00ce 0x67c01a82ef072a) (w 0x740338c2f009a 0x2fa42f086908163 0x74033804d006a 0x2468a82288177)))))) (q (q (q (q (q (w 0x9c45c482f50bc2 0x31f40de804f05f6 0x13401a80bb0c62 0xc6c0158067185e) (w 0x741aa80b1063a 0x6dc0368b52809b 0x30bc058803b009a 0x741aa803500ce)) (q (w 0x243c4048390803b 0x417442040359212 0x43445d404d8a2a 0x43459d404f9102) (w 0x22f44418911066e 0x1b65928a3c80cf 0x23ac49189ad120d 0x54c0d0803c8163))) (q (q (w 0x78c0fc8ae48177 0x32e0b28b36817f 0x23f445e8cc51105 0x376086898e819f) (w 0x21f206fc0590861 0x2405240ed998a 0x4345d540ef800e 0x233207ac8bd1106)) (q (w 0x26344a08721128a 0x526149880681ff 0x230c46a8331124d 0x5de2cd83ec82b3) (w 0x3b646f80ed116d 0x218a0bcc95f031d 0x8c46688c90b92 0x78e04888e68357)))) (q (q (q (w 0x7964478b911251 0x146a0ffc2a308e5 0x33442f14221877e 0x180c7138d11003e) (w 0x4d2115c625094a 0x28343e98585106a 0x8ce266873f0e82 0x9361bd82cb1255)) (q (w 0x335212dc56f18a1 0x1472137c507125e 0x1f423342c38986 0xb762838bb085a3) (w 0x2d8a17ac2a308d5 0x8bc39442f78c2a 0xddc1ba8049062f 0xd1637186b4867b))) (q (q (w 0x1ad21a3cdc708a5 0x325416b8acd0dce 0x139424985f1078a 0x311a1a5cc9505ae) (w 0x3d3a137c62504de 0x2ed446a435386b2 0x2a2c49043559142 0x23621c2c8d31182)) (q (w 0x8c46a88d1198e 0xe6e20784628723 0x23220efc1df0319 0x32a1d5c8950706) (w 0x150c5c843b7899a 0xeee10b8b6a8773 0x273469a8a2b1009 0xf063a089c50e7e))))) (q (q (q (q (w 0x21a21e1c9dd1639 0x59445d43c5833a 0x8c78d8bce87bb 0x173443d43ed91aa) (w 0x7444943f99192 0xfee19b83431122 0x17645c5853b0b41 0x330c5078c048807)) (q (w 0xe0c5b5440b899a 0xfec43b441182b6 0x108e3498c4887f7 0xcb467a8f8d0e29) (w 0x5941194431864e 0x1902119c10f128a 0x17fa222c435087a 0x2c32229c1f703da))) (q (q (w 0x306a22cc9b50896 0x1554296446b8762 0x3294722447389b6 0x12ae6f388c088ff) (w 0x4e2259c53d12c9 0x99468a44b9883a 0x12f63e2846684cb 0x131625384a51e35)) (q (w 0x3cc2105c20b0809 0x10a4682440586b2 0x9ca264c96f07aa 0x121c4b245079cee) (w 0x15a600e88da8aaf 0x224a2bac5b7119d 0x160643d8e43033a 0x19fa280c4cd0a01)))) (q (q (q (w 0x20c5e7458d8ff2 0x16760448b988b37 0x222a2cdc2850b35 0x22722cfc8f715de) (w 0x21c22d0c8850332 0x259475045a38106 0x2a7c3bb45ab931a 0x146e081bc8b63)) (q (w 0x6c22e3c0a103b6 0x28400e85c71fc6 0xaf40648e988b8f 0x6e40508273003a) (w 0x17260ed834f0642 0x742e48d130361 0x171c05081db1b82 0x171e0ed8405000a))) (q (q (w 0x2cca2e4c4431681 0x17664b1890702ca 0x17622cdc59b0e99 0x17222ecc2bf0046) (w 0x14441d945c98892 0x15bc0a98ed10dde 0xd6409281891cd6 0x75c0f080270b8e)) (q (w 0x862028021005e 0x33d40ebcf4d15dd 0x17ce4448339080b 0x1ddc390879f050e) (w 0x740118d6f0e9a 0xc94301c8b3001a 0x2adc57788888c93 0xe040eb87148ca3))))))) (q (q (q (q (q (q (w 0x243419c833f19fe 0x3400e80231106 0x2eac2ce8bce83af 0x14ec6c6867d0f5a) (w 0x1676392874d0a6e 0x8c4b2847b1b95 0x33cc5bf4653803a 0x1c946c6859d0cfa)) (q (w 0x167473c86528b3b 0x3400e80230732 0x171c45988fb0ad2 0x17cc4a0459d8042) (w 0x16743a6879f19fe 0x15a4006860303ae 0x35bc390802111f6 0x1d343cf85c71166))) (q (q (w 0x15a4324801d0046 0x75e2e3802111f6 0x223a2cec6251969 0x1f443bb837f080a) (w 0x23ec2b4800d064a 0x22cc6b787210042 0x101600e80230b8e 0x22222f9c4a91681)) (q (w 0x16fa301c90d1886 0x1b5a2dfcb690dee 0x145d98c190db2 0x26c23c464983c2) (w 0xec42178b950982 0xf6400280210ae2 0x16fc3248cb50c56 0xdf46c744c18b3a)))) (q (q (q (w 0xc7c1698101030a 0x5c42b480231d02 0x6a42e485630b7e 0x1c2ce8e05003a) (w 0x111c79e86e306a6 0x13045648cd91682 0x32d41ec81e11b76 0x130466c8a57004a)) (q (w 0x4061ec81e11b76 0x209c4e0804d1225 0x185401182870cfe 0x22cc47d8569196a) (w 0x1924010801d0b8e 0x180a026c59d0b7e 0x1340b8cd8d156e 0x8447d801d0046))) (q (q (w 0x1362ce85bf0c92 0x295a223ce7914ad 0x34da260c04d08f6 0x1f404d825d042e) (w 0x1e6439e875f0982 0x11ec22383251316 0x36ec2b48287009a 0x171c45983d903c2)) (q (w 0x15e4481404d8b7e 0x84026890d1112 0x192447d801d0046 0x2e52026c59d0b7e) (w 0x16c2223c5e30b92 0x1bbc23c83250142 0x5bc24c86c1085e 0x4040268447094e))))) (q (q (q (q (w 0x78400e80231b76 0x16fc002856907b2 0x163450b404d8b3a 0x6f2080c615153e) (w 0x7847ea821f12a6 0x1342fa8cb50c5a 0x3364253810116d2 0x32d42fb801d0046)) (q (w 0x40623d859d0ad2 0x16320b8c17111f5 0x22cc0b8c171050e 0x11ec08085c70042) (w 0x32d430a801d0046 0x16742df86490ad2 0x1afc0838a748203 0x2c94366859f031a))) (q (q (w 0x10f432f88190f42 0x2084537867b0702 0x1ddc20282e70e42 0x33fc6b7872510a2) (w 0x17d431e85e5050e 0x171c459817116d2 0x15a40f0804d0042 0x32d430a85bf0c92)) (q (w 0x5c600e80230b3a 0x1944266810f07ed 0x363449289031112 0x23ec026802102e2) (w 0x5c62ce85bf0c92 0xd4e28683530351 0xecc56485e319f2 0x4040b88c9b1e7a)))) (q (q (q (w 0x2da4315804d0bea 0x13600e83d9196a 0x291c1ac81250639 0x40600383591e9e) (w 0x5c64478b2515dd 0x23ec00e8d6f0e42 0x15644eb41018202 0x16c2080c101063b)) (q (w 0x1a345a043f7864a 0x9dc7a28a9e888f 0x40422385e28983 0x1ddc1928d5a888f) (w 0xecc56d86c10d8a 0x127c00e80231592 0x16b46c2450d8932 0x1d343cf850d088e))) (q (q (w 0x8c02681010ad2 0x162c5a04447803a 0x3d8c564450d8202 0x134080850d0bc6) (w 0x28454f450d863a 0x111c28684a70982 0x16a464e44478ad2 0x2d146e38a7b1ec6)) (q (w 0x13418e8101088e 0xc760128a768203 0x325c31881890642 0x171c0268b41084a) (w 0x101608084050202 0x30cc19186f50bb1 0x13400e83570312 0x4042e388b3000e)))))) (q (q (q (q (q (w 0xc820c4c31d080a 0x13418e81890a9a 0x6c2026c1010b8e 0x1344eb8d290ac2) (w 0x275a026c101003a 0x626026849b1876 0x244a191d05d1225 0x624010832312ca)) (q (w 0x74011804d08f6 0x3f2c12f40218202 0x1d3419089ed037e 0x4b454f801d0046) (w 0x84128810103ae 0x94400e802307ee 0x4b4678404d8042 0x1340eb809b0313))) (q (q (w 0x171a010c0210202 0x84459404d8202 0x1b2a010c569009a 0x347c719404d800a) (w 0x8fc1148c73000a 0x28141538e3f0726 0x75e6b985308203 0x3152191c1b9157d)) (q (w 0x19da1fbc287100e 0x2d446db44058a7a 0x1aa45f9442588f6 0x31c45cb83b307ea) (w 0x30ec5cf8b6d0766 0x2cd21fac62508b2 0xf5463a8d5d0d0e 0x130673583b2888f)))) (q (q (q (w 0x14363188ca10de5 0x2abc25884db1691 0x279c5a444b18ab2 0x158e08689448a9b) (w 0x11521a2c3450c19 0x130203ac0df00ea 0x2e0426d80df87aa 0x6340408f4c8983)) (q (w 0x13dc0a045798322 0x2141cd44f78f16 0x167619c8f868737 0x43461083370fe5) (w 0x29344098c8c8b3f 0x39c5fd45b18dfe 0x39e7fa8b530dde 0x25942cb84810f59))) (q (q (w 0x270453c854714a2 0x3542c245bf931a 0x26343f2815f1756 0x17261b6830a8b8f) (w 0x2eaa21ec43d1309 0x1d343bf810d0b92 0x17661318a5e8b93 0x117a301c3370619)) (q (w 0x27d222fc4cf022a 0x17c6cc42ed85da 0x2bac2a3464988f2 0x195e3128f528ca7) (w 0x197e0ed81dd0125 0x19ee1398e5308ed 0x7e430846958d22 0x126464d41f9840a))))) (q (q (q (q (w 0x1f441b68b3a840b 0x1a661cb80231756 0x28bc0ee8d1d07bd 0xb4c0ff46a795ee) (w 0x62a0ffced91f3a 0x3f4c1c7418b82ca 0xb1c26586a08d53 0x205c40c870d0f4a)) (q (w 0x7d4339866117da 0xfac02380150472 0x27b4728826118f2 0x29bc37f89690e9a) (w 0x179c203843910a2 0xb1e37a892a8473 0x216a265c6f71255 0x153235dc285033a))) (q (q (w 0x29ec2f18df709b6 0x1b1e3118dd88d8b 0x5aa365c1dd1c65 0x387a367c0850eca) (w 0x280a369c5351086 0x22da36bc5970b32 0x23a236cc861010a 0xbfa36fc873010a)) (q (w 0x1c0c42042ff86b6 0x29344d18fd68df7 0xcc03487a28e03 0x1a605b80b507e6) (w 0x8c05ac01d118d 0x24741448d5687e7 0x223a381c0831252 0x1c1e0118e13034a)))) (q (q (q (w 0x2b8c4c3893d1d25 0x1cce08d83f28e3b 0x1ccc47d86b10a65 0x2ad430a8601076a) (w 0xc3c083871d1256 0x71c3b189c5155a 0x3a4448e83f3130e 0x384c0de835b05e6)) (q (w 0xab41598277057e 0xbce4b189230046 0x21d459f810d118d 0x8c00e80290e0e) (w 0x8c15b82f30d63 0x223a179c27712c6 0x2714185871d821a 0x1cde041825d0ec6))) (q (q (w 0x69c453831310e9 0x258c0118baf033e 0x2222179c2f304ee 0x1cdc041828919a6) (w 0x1ce600e8b4c8e6f 0x1c1c0418cd3118d 0x8c0d3801d10ea 0xfcc39b88748ea7)) (q (w 0x6940d387530052 0xed46b247378046 0x196448e871f0c8a 0x28944098b0d0c2a) (w 0x21d43bd84a91f02 0x244041830b11d6 0x8c669810d00fa 0x223c1f98e13175e))))))))) (q (q (q (q (q (q (q (q (w 0x1cdc4918e1306c2 0x8c17983a9064a 0x14b2179c963057e 0xa24494471f8d56) (w 0x69c43a871d1672 0x20c1f98023034a 0x1d864b189d910ea 0x1abc6a847638052)) (q (w 0x12944758a41076a 0x1f0c522868f08f6 0xb6c00383750f1a 0x740de824b05b2) (w 0xafc4b182510046 0x1d8417982ef06fa 0xbbc7d140078ec6 0x1c1798023036e))) (q (q (w 0xbcc17780231c8e 0x38bc51240078ec2 0x23ac43a82b71fbe 0x8c70980910106) (w 0x1c17982ef05b3 0x71c7e9891c85b7 0x384c1be8a7d072a 0x32940de476187e6)) (q (w 0x1d840e3838d123a 0x8c16d83f314fa 0xbcc177837d057e 0x1c5d780071246) (w 0x259c55a85f4800f 0x147a16dc01d0c4a 0x2bf41da83b31eb2 0x229a177c1bf0c22)))) (q (q (q (w 0x20c0ab88750336 0x223c086898f13be 0x8c1d4832506c2 0x71c4b183f31c26) (w 0x43451f42f387e6 0x13444954761911e 0x3dc17f86b70d86 0x20c18988a70ec2)) (q (w 0xadc1568875037a 0x71c17982770566 0x248c00389630046 0x3c22003c3f31c26) (w 0xc943bf87d305de 0x22e475188151022 0xfd412d864311f6 0x17942fa84590cb2))) (q (q (w 0xb6c23f868b0d22 0x8c00e862512ce 0x71c16c898e81ef 0x384c07b891d000e) (w 0x43412889631246 0x30b2159c3f3111e 0xe2c453815715fe 0xb6e1be83f30046)) (q (w 0x2474003888f0566 0x248c70983f301ee 0x21d2159c25112c6 0x64c04182ef8342) (w 0x229c47d81570236 0xdf417d838b13f2 0x1c01182b306c2 0x384c1f980f7123a))))) (q (q (q (q (w 0xbce4b182511246 0x1efc189c157114d 0x1c840d0819710ea 0xbcc16c82610ece) (w 0x24740e380070566 0x248c70983f301ee 0x1e4b182510046 0x21d40e3808301b9)) (q (w 0x376014870707e6 0x64a07bc029000d 0x229c0418157021a 0xfcc011819f0e0e) (w 0x1c4b180f710ea 0x1c01181a706fa 0x69c06e891c81ef 0x1c4b18023194a))) (q (q (w 0xb2c2f589228567 0x196416cc3f312c6 0x1cfc54a828104f6 0x20c1f9810d0322) (w 0x118c05c82d885e7 0x419434788eb08f6 0x1d0c54a87c305e6 0x20c08681910e7e)) (q (w 0x9ec140873705be 0x21d406e83f306ce 0xa438386b1064a 0xea40d2819f034e) (w 0x19c44b18023003a 0x2e615980f7000e 0x1ac206ec4a508e9 0x1c05c8277056e)))) (q (q (q (w 0x632003c9630046 0x6941b340b98782 0x3de011801d0752 0x9ee5d786670045) (w 0xa061f98111111d 0x1e3c44787211859 0x273a159c15706f6 0x24d449442d982ae)) (q (w 0x9ec3a189d505e7 0x69c7e5887512c6 0x1e0118007175e 0x9ee0e083330619) (w 0x1d3a199c4891251 0x34d44028329070e 0x1be44958eeb0596 0x17dc366863d0dea))) (q (q (w 0x271413d810d114e 0x1cfc3a089cd14de 0x1c7e5810d0322 0x223c011819f034e) (w 0x21d4086870284f7 0xa401181a704f6 0x15aa014c3f3111e 0x97c6d0900b04ee)) (q (w 0x1f544f687c312d2 0xb1a13dc1c70fb2 0x1c3a983f30596 0xa41f9888f066e) (w 0xca4014892c8653 0xca6165830e8053 0xa601181a50051 0x3da46d78c490765)))))) (q (q (q (q (q (w 0x3fd4565861086cf 0xfcc0df81c7123a 0x35a456c8b488717 0x1b9428183a9047e) (w 0x26d4347868b0766 0x6f4156866517f2 0x1c61d8cdb06ce 0x3bac31d447f8046)) (q (w 0xdf41c686f9120e 0x1b04156892b0752 0x18c41b383b3037a 0xfcc003862f0dca) (w 0x8c23f88fb0d6e 0x8c1568be486cf 0x134437e86f289a3 0x353a1b3c00706ce))) (q (q (w 0xadc08888750716 0x1344639888f04ee 0x1b9c28486e30ade 0x1c23f88fb06ce) (w 0x241a1b3c02307e6 0x1be44538dc50816 0xa429a8571032e 0x1c1b383b1075a)) (q (w 0x8c47d86c31256 0x23ac4b4900a8717 0xb2c18780d90ef6 0x1c1b386630762) (w 0x18541f981c711f6 0x1ccc7fa891d0de6 0x1ccc1c586fd11f6 0xe2e361892b11f6)))) (q (q (q (w 0x20bc4f687c3115d 0x35a42f2869d1062 0x25d423d8007162e 0x29a4618891c8817) (w 0xb2c205820d1d0a 0x1bcc24d88eb010e 0xfcc128801d0d12 0xd9c33183b10d6e)) (q (w 0x9dc361892b000e 0xbec1d482b710ea 0x11fe01181bd0dfa 0xed41658b470c01) (w 0x24740e386f917e2 0x11fc30a86e30c4a 0xd9c1d883f3000e 0x6f41c586c31256))) (q (q (w 0x1804539869e88ff 0x2fc429683b50986 0x71c37c82cb1256 0x18543718625123a) (w 0xec435b83f3000e 0x32ba2b5c92b06ce 0x89461880050012 0x1be4165840b1d0a)) (q (w 0x1bcc24d88eb010e 0x11fc083856b0d12 0x9dc15b88750716 0x1b0c17d892b0752) (w 0x94400e86fd037a 0xec435b802307e6 0x89600383670cc6 0xec40dd86f50d91))))) (q (q (q (q (w 0x8943188b0a8717 0x1c1b386630716 0x1bf437642258046 0x1dfc1944367844a) (w 0x24740e38cc30fb2 0xfcc11286fd1d22 0x1bd400343298a6a 0x24ac194823c8717)) (q (w 0x62a11ec0070716 0x1df439089070122 0xfcc0e382cb061e 0x62c25c88ea8317) (w 0x1dec4b48601076a 0x71c37c82cb061e 0x18541f98e91123a 0x1c11286fd06ce))) (q (q (w 0x23ec61d8553058e 0x9ea0c5c007047a 0x23ac1108875010e 0x15c406c84cd0342) (w 0x14d448e83f311f6 0x1be4483892b0cc6 0xd9c31783b10dea 0x1c11286fd1d22)) (q (w 0x1c72043c0290046 0x1bf41f9808713f2 0x21fa043c18b044a 0x62c0438c3b0ade) (w 0x55c1e0408787e6 0x1bf404386ee81b3 0x28244474087844a 0x30ec2b7815b11f6)))) (q (q (q (w 0x1be416586ef120e 0x71c11286f51256 0x229c1be83f3123a 0x8fc6b48441071a) (w 0x199434789b50752 0x8c04382ad000e 0x1be44a2890682b7 0x1df439081110317)) (q (w 0x223c37a892b1ae2 0x26d448e81c706c2 0x1c1f98665055a 0x56c1928023010e) (w 0x41c0c58006844b 0xed411288fb0a62 0x1df44b487210c02 0x1bd44958d710ef6))) (q (q (w 0x71c0ad83250dd2 0x13444da8615123a 0xfcc04382ad0cca 0xa45d780070046) (w 0x30b2003c0291c26 0x2147bd402981b2 0x36f469a82c6810f 0x1c740cf8a83064a)) (q (w 0x26a470981a507e6 0x271401180071166 0x1c740c840d98e82 0x12947c8867b00fa) (w 0x384c0d283f3003a 0x1c45989a9054e 0x5aa0adc0d90046 0xfcc0d388750e3a))))))) (q (q (q (q (q (q (w 0x3640118e13034a 0x1a5206cc15b11d6 0x1f404288eb094a 0x26a41538e13003a) (w 0x56e01180071166 0x289c47d8de113a1 0x73c3ac87a70792 0x7bc01b80330bee)) (q (w 0x14d452781430c72 0x129439a888f01b2 0x67c47590651f22 0x1c45989a9054e) (w 0x6443a089c5061a 0x8c0d3887502b6 0xce1f98e130e3a 0xcc2f182651611))) (q (q (w 0x271418681bf04da 0x21d40ad81910e82 0x41941f9871d034e 0x74252867b033e) (w 0x26a41538e131f22 0x23ac01180071166 0xde19b892c8067 0xfcc44781bb0066)) (q (w 0x6f412580f68067 0xa9c47590650066 0x36400388b31352 0xce7098023033e) (w 0x9b40df80370619 0x22cc4d482a7006f 0x1d044e2888f000e 0x69c43a815b0322)))) (q (q (q (w 0xfcc709871d0046 0x67c18981928287 0x8c0d3887502b6 0x62e1f98e130e3a) (w 0xdf40c5820d006d 0x1c45989a9054e 0x6443a089c5111e 0x8c0d3887502b6)) (q (w 0xde1f98e130e3a 0xc9418681bf1cf5 0x1d044e28037140a 0x69c43a815b0322) (w 0xa9c1f98e130e3a 0x8c00388b31352 0x38cc6dd8228806f 0xc3469a81bf1256))) (q (q (w 0x3dc50281bb064a 0x2714106818b06fa 0x29140ad81910e82 0x11ec07283b501b2) (w 0x26a415380370d1e 0x69c43a80071166 0xfcc709871d0046 0x384c0d281430066)) (q (w 0xccc43a40338046 0x1c45982a7054a 0xd7c63940378046 0x7416a8393036e) (w 0x1c45982a70066 0xec1d440d98046 0x1d044e2830d064a 0x96c447810d0322))))) (q (q (q (q (w 0xcc06c862508b2 0x9c403e826d037e 0x8c00388b3054e 0xd7c1c9403b87e6) (w 0xcc00388b3003a 0x1ed41c940d98046 0x22cc00e80d90752 0x2ebc011819f000e)) (q (w 0x394c29540d98076 0x15646bd86f30d4a 0x8c0d28033003a 0x11c42218f7481cb) (w 0x248c5c788eb0932 0x35ec36083b30dea 0x69c43a819f114e 0x23ec37b890706fa))) (q (q (w 0xc3c165892b01ca 0x271418683250752 0x9c403e81910e82 0xfcc0d2871d037e) (w 0xcc315803b175e 0x364136801d1ca6 0x3de01180071166 0x3dc29a82c30689)) (q (w 0xafc3e98e530c0e 0xb2c49580e511f6 0xc3419283a9061e 0x1f40c88741138a) (w 0x69438e81bf04e2 0x364019826d07e6 0xec5d780071166 0x183207bc023003a)))) (q (q (q (w 0x14d428f83b50d46 0x23ec07b86f30dda 0xea4165892b01ca 0x1f4c186830f064a) (w 0x1f40c88741138a 0x3641368271037e 0x1c45981a50e3a 0xfcc5d780330046)) (q (w 0xf0c45340d98076 0x24ac38e80e5833e 0x2ebc0198ab5034a 0xec14c81bd07e6) (w 0x22cc01180d9053e 0x3941f940f7800e 0x742ac88b901cb 0xcc5d7856d0046))) (q (q (w 0xdc1cd41438076 0x39ac3a188eb0f86 0x1bd44838923128a 0x22e40a1892b0dee) (w 0x2ebc2ac8ac90ada 0x99c01d82a510ea 0x394c06c80071166 0x6fc07b8023003a)) (q (w 0xf0c1f940378066 0x69438e80e481ef 0x6fc01b8f691256 0xa640de83f3175e) (w 0x8c06c829f0076 0xde01980071166 0x5d46ae8bc711f5 0x2dc0598a43091a)))))) (q (q (q (q (q (w 0x1afc2fa800f0c7e 0x1d5441d863d039e 0x1c540da871b0e9e 0x20141bd8a1f070e) (w 0x9dc01986cd02ae 0xa7c14c81bd05be 0xdc13a807d0bee 0x223c1f9892b0596)) (q (w 0x8c06c82a510ea 0x3e01d80071166 0x18e011803b00c5 0x2c1418781ed001d) (w 0x271439a8a6f0596 0x6943a1872f0e82 0x1f4573873f139a 0x229c1f9803704ea))) (q (q (w 0xec5d7892b00c6 0x1c7401180071166 0xec1f98baf034a 0x8646ed400f8046) (w 0x191c09e813f046a 0xbfc20480eb0c82 0x178403a86af08e2 0x2a5456482df0bba)) (q (w 0x179426787350e7e 0x36ec33489230c26 0x14744478a27076a 0x241c69087410fa6) (w 0x229c15288750dee 0xdc13a807d00c6 0xfcc3618f930e3a 0x3da42ac88fb0a6a)))) (q (q (q (w 0xa640de8033175e 0x22cc01180d9053e 0xe9401d800f000e 0x3da2007c02301b2) (w 0x2ebc0198ab5133e 0xa7c01d8299037a 0x1c459802301b2 0x2d5c4834037801e)) (q (w 0x223c2f08ae90466 0x1564564856d11f6 0xa945d780330a6a 0x1c459802301b2) (w 0xdc495800f0076 0x1c2c379803280eb 0x22cc01180d90532 0x2ce03a803b000e))) (q (q (w 0x1be44758de91ee9 0x179c2fd89231b36 0xe1c38d883b0d7e 0x287c4e68a6f100a) (w 0x55c07b873f038a 0xcc36682cb163a 0x6f416f82a510ea 0x24ac48e8063114e)) (q (w 0x18dc1d78075006e 0xa64007829f0166 0x8c00388b301b2 0xec1f98baf0e3a) (w 0xec0118baf034a 0x3da4014892a801f 0xfcc08680330046 0x67c453888f072a))))) (q (q (q (q (w 0x3c11f83a5034a 0x2c72014c023175e 0x3c10682cb05b2 0x33dc7b4892b006f) (w 0x67c4538ebf0752 0xa40d2800f0e3a 0x1c4598033175e 0x1a2014c3f30046)) (q (w 0x190c0a084130cea 0x144c2f280eb0c8e 0x2c56d84df0c26 0x11b47e084ef0d82) (w 0x4084475816f093e 0x1bdc139890700fa 0x8741d381a710ea 0x1cd454a82b30592))) (q (q (w 0x6fc3a1872f0e82 0xdc495832513be 0x223c58e873f1252 0x55c1f981a50e3a) (w 0x229c106821f1246 0x2ebc0118033033e 0x22cc00780290e16 0x2ebc2f1847b000e)) (q (w 0x283437b8a3c8077 0xec2ca80371256 0xfcc38e8b1d0e7e 0x87c0cf88a702ae) (w 0x69400780290e16 0x8c00388b3175e 0x7140e58a6a80c7 0x3a4287810480d3)))) (q (q (q (w 0x1a448e85870152 0x32ac0ef84130986 0x1bdc03e890702da 0x18c7e082730016) (w 0x6fc01d85950bbe 0xacc4ef892b057e 0x87c4918157006e 0xd6c1d3822d043a)) (q (w 0x1c7401483250e16 0xfcc0d2819f114e 0x1c459801d175e 0x3c10680330046) (w 0x241c2618bfe8053 0xafc03486f70d6a 0x2734506892b06f6 0x6344ef873f0782))) (q (q (w 0xc94491822d041a 0x17c448e868b0dca 0x87c1538243136a 0x28141b0888f021a) (w 0x1c459800f047e 0xcc01483f30046 0x39440df8dc08077 0x1dec669896900fa)) (q (w 0x248c10e8d350596 0x1a2c30a8325043e 0xa9c12189b5123a 0x28141b0888f021a) (w 0x1c459800f047e 0x18e01983f30046 0x59403184cb120d 0x6f201dc0290076)))))))) (q (q (q (q (w 0xea43778cdb05f6 0xa415380330dfa 0xa601180071166 0x1c846448e69140d) (w 0x83416583750f1e 0x22cc01182a7001e 0x18e1f9811b000e 0x2812014c03b0051)) (q (w 0x8c11f82431c9e 0x3c01980071166 0x1bd4080403b8052 0x7401d86fd1d46) (w 0xcc01180071166 0x67c58088a680d3 0x3c10683a906fa 0x15b4447802311f6))) (q (q (w 0x1d60198029175e 0x241c103873509ed 0x30b437b84090e82 0x1784453887508aa) (w 0x90c0cf81a70bba 0xc94385822d0482 0x1c74219888f00ea 0x2ebc1f98ac90ada)) (q (w 0xa429a800f0066 0x2c72054c02311f6 0x229c1be815715fe 0x1bf40cb811b0752) (w 0x2a401d806907e6 0x23ec007820d0066 0x19a402840698046 0x17742f086f50452)))) (w 0xa9c14c8baf1592 0xcc01180071166 0x1460348029001e 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,34458333921665898718289934),(1,220453289410566),(3,1056815),(7,1392769),(14,1581239),(15,1121523315909451977),(16,136903090692231),(17,1572993),(20,1769601),(25,2031745),(26,599233709661082659456545456166),(27,581027577540616214),(29,132502963724417),(38,1053956124540526727),(39,981884784526180375),(40,16309207169),(49,1085438436414513212),(50,131957033328807),(51,74961665777190734366769202),(53,4543774792309250173201555955736712),(54,1558374128562061404),(55,74962330121229603585056975),(57,72845898136035275971076235),(58,1080981570662563969),(59,19194372110),(60,70730425237371957606219823),(61,40047192331988312521137636160897663115),(67,12322934004626561294353),(73,1035928528602734689),(83,1950177400337350670),(86,981868287690989591),(87,1085496716705276043),(88,70730204155676146331467823),(90,1581110),(92,7121235909211913928726),(93,4381495708741934918596408827347078),(95,72846414748439485005226118),(96,1053956675906928811),(98,72543260780689007853240461),(101,1558304301049856079),(103,8265123229806405615712),(107,28110587807869520008265734),(109,1013415473569824784),(110,1085491219147604110),(111,8523364152535823220878),(113,9150620989088540393569),(115,5050919227134030653212254285447336),(118,8043708257726362550350),(119,113259563843727),(120,963853891731726416),(122,8264961083725534986266),(127,8043645177638590742550),(128,616566985978863318833126883503),(143,118477903405421912725274630),(153,12618009843415447429145),(154,12618090910408166268998),(156,1085484072322023622),(157,96768433111086),(162,10552573555734373138534),(164,38690090848689662831632401),(165,74961296707196870690463759),(166,981871040697942032),(167,3408064),(172,9150666030035837517881),(179,34759827421229969580310534),(181,157235464552465),(183,123709286916303),(184,157244793749591),(187,70375254482973),(188,4722803380417380696078),(189,1360182748199043086),(190,128657490829387),(191,172627352502301),(192,1094496220117393614),(193,9150666050926625685601),(196,968387731620216967),(198,19193348118),(199,19193348110),(200,19193315342),(213,981897981350510656),(218,222104838832168),(225,31131758528153741401669642),(228,360331405865205774),(235,69521204589650608743833750),(236,1540347076943732806),(241,1080977167783157775),(242,124527033950455139498917953),(248,891425031574052344718489616454),(252,127006882013353),(255,8966203114338980913327),(257,237712598352011357381414060057),(258,1058469621383405766),(260,1089998118584770729),(261,128102769434758),(272,12618036865563303231567),(277,9187564045425673248975),(284,2596433188423626103368691254378534),(292,1121528813870252205),(294,1414263327592628250),(295,9187573055923462799541),(311,9187568552323835470024),(320,83571541467159),(325,117277610995353481179004945),(330,33851841631294956146851856),(341,7505090787060779112545626662371378),(344,1288149349859450902),(349,10552519508139992268847),(355,1925234),(360,1504280895925338182),(362,8597218666330316988586),(365,851279844032725017),(366,9187559539076595622088),(374,8523229028602338467990),(375,12953264144),(376,9187568552323835166893),(377,1360219032015683601),(378,1121528812326477993),(379,1612416770911297606),(385,59822521210098784730594229708680224808),(393,1277979),(395,32038452901873012317683722),(396,9150666047630171045977),(398,114363102060679),(401,1080969475833340048),(412,1441222253865246745),(414,777458383419282103826628591656),(419,616566985831266862540575596744),(421,8966171580347039801491),(422,100617461899411),(424,8080642292017880490119),(425,616562149795892952656491282576),(426,1080969474155085872),(450,792356587177400500632945508400),(456,911198831170329078187952701488),(463,175926223011888),(465,981897978129154070),(469,927847086824210493),(475,12765664871794137030735),(476,124528251687765581784162329),(477,576519580202426394),(482,1013429773462618128),(485,14462706768234112671750),(488,9150593986187239162008),(489,73148498539319109830754438),(493,1040455773166362759),(494,119858981683227),(502,130875075275209289555632142),(505,1056822),(506,9187573055923462791344),(507,38690090848694060878143535),(508,86445797025779051504599087),(509,702645112874147868),(510,8855446081008154804368),(512,12987084355170791555159),(513,1010265462251799771552684711965),(514,4464621025927757307960),(515,576519582752784426),(520,576510784444907549),(529,1121528812863561843),(530,75264487699076176057335889),(533,8892389088408227872910),(536,117276946628804866067521574),(542,4021867634162894471208),(546,1630361895557537869),(547,72846304045475188767637681),(551,828762945340538906),(552,8302030241398298624139),(553,1612345298024603689),(556,1121528813870227632),(559,856757880895007686586643202067),(560,1504246261309063238),(561,1504246261309063182),(562,1414166019941048346),(563,1504245711217672206),(564,123704789360663),(565,9187564045424532250829),(569,1094492921246458006),(585,8966158069548157690003),(590,579421832554398342737652990090),(592,1121528814205788361),(597,8634112154473641828406),(598,123709286916241),(600,616567590700027560773914599630),(601,576527279267176528),(605,8855450582408893153424),(606,1932087675817869326),(607,1008923428546789520),(608,73450766910246507081433230),(610,8301976199303757439023),(612,71032915271017248731816070),(613,1794162),(617,936862535235518603),(638,1085487920612253835),(640,1558308699096408138),(643,74962293209700666021634190),(645,74962256293718162583183510),(646,1121528812863619241),(653,1540279456911474758),(654,1540279456911474710),(656,1540278906820018198),(675,1837521980254421017),(678,8486475169637500330190),(679,36271058496239748084465688),(683,576514084523597841),(687,119311441690777),(689,157236270129177),(690,123709622419609),(691,5050921703014773378821449644900497),(692,1499200),(695,136903761952921),(698,864770849491124248),(700,213874204917777),(703,1558296054712647754),(704,86446498002053856360063040),(705,1558296054712582170),(706,1558295504352788506),(710,576522881690370096),(717,70373106638865),(718,792320313167145954026920812550),(719,544965794837250073),(720,1035951616198672408),(721,1080943082922696719),(725,599230686903766729117231874070),(727,121510733349021),(728,62871780148527365951406102),(729,4722830383870988599310),(730,1116998272919207993),(731,1013415479005937688),(732,1121528812863414441),(733,1013415479542808592),(734,1044962122311065646),(735,15053119678231719043097),(736,9187568539678377894089),(737,1585333595798102089),(738,53330676514872),(739,70374851690515),(740,576494291166617625),(741,500916914189722934589693033385873897816104),(742,1288077327485755417),(743,396364600662482970),(744,6288141257870824840332470433357874),(747,1585337444088905816),(748,72846414752939236207714471),(749,1080990362527006776),(761,1085481323206942855),(769,11437526291493953937430),(770,119859652853787),(773,1040450275608486038),(781,120408805597319),(782,13208413748962376736809),(784,36271648864101102147436584),(785,2744448),(788,1085494517749383337),(793,8486488680436113793171),(794,584378731421040985658298343599),(804,8634058125027579355278),(807,1441214007528095791),(808,10552618593929401335895),(809,29319734988387194905903110),(811,9187564044875917033643),(815,824254950284402785),(821,1080994218401956011),(823,8855495627750747005067),(827,4464621025927824416824),(830,1855545175393804336),(834,8523382168583667310797),(838,9187491979034602627275),(842,72845455409661261185933454),(844,35737886449686),(851,574474001590606476478321647761),(852,9187564043224032452788),(853,16443400371),(861,68007870315544916653367320),(862,1085468127255666827),(863,112443752355270242096021554),(866,73451135908183874486337751),(867,4722848418062922276934),(869,1040432131049119883),(871,100955858448327420332859409),(872,1089971726882881671),(873,574471885158684338592804446295),(874,1630427866859126831),(875,1747449987975569480),(876,927841588460568591),(879,1117005966950203407),(893,1585333595798175824),(894,136901614207105),(895,3473536),(896,702640715297316886),(898,1441218405574451217),(900,11806956639300933394492),(902,213856219643910),(903,8486466158039661658246),(904,216055242899462),(905,218254266155014),(906,213308745809960),(907,222652312666118),(908,224851335921670),(909,224853617901608),(910,10200997911),(911,1103500670391443606),(912,3514655),(913,3547451),(914,3383424),(915,216057524879400),(916,32038452888361113923944458),(917,360331405865205777),(918,75264598469620858474914005),(920,68010047283621420145508496),(924,1288153201438744630),(925,50033282596878),(926,3383583),(930,1585329197751697425),(931,13824811023),(932,220455571390504),(933,216059672625224),(934,3539072),(935,7504788693721075031186426613301288),(936,3187015),(938,3186983),(941,1666395641519685651),(943,3383599),(951,13208620921142909927527),(952,14757908699015465558034),(954,3383607),(955,70373106712624),(956,10201260055),(959,3547447),(963,2629947),(964,70372771119130),(968,13208332681418425950255),(973,3088705),(974,2892097),(975,3547457),(978,218258695880776),(980,3318091),(982,224306009833544),(983,157236001693722),(985,927827844632526872),(988,64685206127272410331078795),(990,3383631),(991,157233317101585),(992,11806925119054230061112),(993,3481935),(994,3514703),(997,34457559077345613054541842),(1000,70373106745400),(1001,3449175),(1003,3514711),(1005,9187564032779745624237),(1006,1121514516997619865),(1007,1292583126337929242),(1008,3579082731498519478337),(1010,3514715),(1011,8560329705974331482318),(1014,576509136654090295),(1018,1396163716999209010),(1021,8195009592078595304595239553302568),(1023,73148646198845033249505318),(1024,9150512907648506642489),(1026,1414193508939915290),(1027,38690090848689662831632432),(1028,8634112177563386011744),(1029,14462751814677760114728),(1031,9187568552323835429075),(1033,3481963),(1039,109413756493959),(1041,3481969),(1042,4169401058206027399182),(1045,1013423176392753176),(1046,3449203),(1052,1414189112973738031),(1054,38688983926947801589170246),(1056,1585337444088873040),(1059,70375254491216),(1060,62128917250127),(1061,74962293200719307437859016),(1062,9187559539076192723097),(1064,3408000),(1065,3440768),(1067,38689869442725882091987023),(1068,1441222253865271325),(1071,864786795631353905),(1099,10537345040),(1108,819750799357165583),(1110,96218407903247),(1112,1117021362126258219),(1116,117659959230487),(1164,8855202846491604951089),(1175,14832836817),(1176,113813011112078),(1177,20871069718),(1178,1360149213027319825),(1179,75264524642109967430238414),(1180,2629919),(1183,9150621011629736509529),(1184,70373106745392),(1186,19193880598),(1187,1058459725644046478),(1188,932357836364963985),(1189,21542182934),(1190,4722659247634971279374),(1191,3449209),(1192,1053938529602715687),(1193,1121515066753458342),(1194,126458467762203),(1195,576496489652789262),(1196,8117553796212875042955),(1197,1089972277175771305),(1198,3088695),(1200,576527280542253112),(1201,15703859243),(1202,70375254458448),(1203,75264524655623515695136942),(1204,3481959),(1205,4722884455657577693222),(1206,4722803380417380696086),(1208,8302021239699354034383),(1211,977397681265098894),(1212,72846340956976084891861126),(1213,116562259992721),(1214,3547423),(1216,15100780560),(1217,7464226349789387355817909219360840),(1219,11142297321521979711530),(1220,828762948495392903),(1221,1441214007528063023),(1222,3506304),(1224,1080969474155085885),(1225,4746628607068213612759861215674510),(1226,11806898097456465788984),(1228,1585329197751664657),(1229,19193880590),(1230,1360145914559586318),(1232,124523824041332732282282032),(1234,1013423728900579470),(1235,11437526296992653131814),(1237,1058442131310518414),(1242,1121528814205984944),(1243,1040449725315334286),(1244,1932092074401251350),(1245,1044962122311065775),(1246,1121523864993988761),(1247,4722659249833927426065),(1248,3514721),(1249,3579082725450198679581),(1250,3449143),(1251,968375087236817043),(1252,8855419053355559501905),(1253,972895731307700371),(1254,3416379),(1256,1040449725382910154),(1258,3481903),(1259,972895730905047175),(1261,2629943),(1264,70374046162970),(1265,576524531696025650),(1266,4243161012903637884942),(1269,576527279736946744),(1270,3547439),(1274,1040432131183337622),(1275,9150593984536427307062),(1276,1121530462063755417),(1277,986407080079843475),(1278,9150593972441799458873),(1281,213310893555784),(1282,1085473625686343855),(1286,3416411),(1290,136904835915888),(1292,968388282987126926),(1293,8855301943827094438029),(1294,123709084794958),(1296,2744607),(1297,360331405596770321),(1298,1085497266461343889),(1300,96768768434215),(1302,4722852930459380867114),(1303,1044962120432017583),(1304,1040432130981970062),(1305,576496490189807633),(1306,10469515325),(1307,8892344067255361183910),(1308,13208413754460270542886),(1309,2842816),(1312,1504246261309030447),(1314,9150670557827942449320),(1317,126454307012635),(1318,8590114830),(1320,70375254491224),(1321,72543814295617704243101838),(1322,1080987070167130256),(1324,11806492703664302841873),(1325,132502963200105),(1327,1085496168627437740),(1328,8486484158686758821927),(1329,9664323599),(1330,113812742193233),(1331,8892384600201830457510),(1333,2029371555880986820614),(1334,1918659564040838266886),(1335,3416435),(1336,1360145914492403726),(1340,12987084341976249262157),(1341,1085491220020134095),(1343,50583642456086),(1344,1035934027704221720),(1346,132505379938511),(1347,14315218372491477352488),(1348,1058466322848465038),(1350,981890832175677464),(1351,103915594293390),(1352,96218677321870),(1354,3416427),(1355,1103514963975757970),(1357,13355960682153647882282),(1358,576519580202450991),(1360,1080943079768596527),(1361,129205501902912),(1362,8855378513267701153960),(1363,8302003220902328230038),(1364,972895730905194646),(1365,1013428127551529110),(1366,3449191),(1367,132506252378321),(1368,1040449725315760270),(1369,96723215973969597569703984),(1371,131956025983003),(1373,995413729243398294),(1374,1085485721589465289),(1376,8486322008206566809616),(1377,123709622509772),(1378,9187523502031762817175),(1380,136904298930380),(1383,1116998273120706712),(1384,8855486620552029077654),(1385,1121529363693240532),(1386,123709890977992),(1387,8634112159971199967296),(1389,9187577558973267247304),(1391,33853797224871843798065196),(1395,19193372686),(1398,70374046162966),(1399,157236001456153),(1402,119860592492571),(1404,4722884447410435317786),(1405,27506161805062804009533446),(1406,127007620407462),(1407,157783945461786),(1409,1121520016703504534),(1410,252231819058135054),(1411,8855450584058294812829),(1412,130307833176236),(1414,1121528813870252208),(1415,931027632500442595834974445593),(1416,1085496168627806416),(1417,8523206506205483950226),(1418,1288149354020200470),(1421,4722803380417313587217),(1422,19193372694),(1423,136354475982937),(1424,1040449725517127830),(1426,1785883),(1427,32039965665507386935296006),(1428,911193692718559914615343013959),(1430,1085494518957400233),(1432,1089971727017304233),(1433,70372099964954),(1437,576491542320398358),(1438,8301818543626697916550),(1441,932356186828890247),(1444,8486475169637500305608),(1445,1585329197751697487),(1447,75264635363109005894017224),(1448,1121520017039089872),(1450,1089987120582672534),(1451,8486488679886492393677),(1452,130307229155533),(1453,4317051569790144544820),(1454,13208413754460270772294),(1456,75264192600716640590872729),(1458,1121523315976364201),(1459,8560329705974331457736),(1460,1040455772629557383),(1461,70372771053594),(1462,1121530463808970968),(1465,91282754871981364071415822),(1466,1080992019110232231),(1467,38689574101144475063762962),(1468,614085967264501865862003212471),(1470,1121530461929537689),(1471,1837521980254511180),(1472,1040450275608510671),(1473,1121528814205984976),(1474,576522879072927791),(1475,157235464585233),(1477,1585320401054597185),(1480,124528251687765581851271193),(1481,70730683825120790760251596),(1482,8634058125577939419334),(1485,224855966539786),(1486,1842129483595890698),(1487,9187573055923462799573),(1488,8855473083357954695207),(1489,66524816007216),(1490,9187564043223428407462),(1491,8590680086),(1492,186368428949510),(1493,8590147606),(1494,117657945956491),(1495,16107962497),(1497,118209782145162),(1498,4362469405),(1499,986402681496641678),(1501,1040449725516931207),(1502,9187573055923462873301),(1503,576509136654090262),(1505,4722830402015615115286),(1508,11142090152090762821673),(1509,945838393240854617),(1510,1053962173196869770),(1511,15975456864322124636174),(1514,1666466560019808338),(1515,8523382168583599734931),(1517,75264118786712700137881800),(1519,111610229284998),(1520,30830486416546749686562822),(1521,75264524642109967228846280),(1523,576523977913352218),(1525,123624987840968476690931730),(1526,4132561606655254822952),(1527,1504253408134668358),(1528,8929206035155875692742),(1529,1085494518957662409),(1530,1842015679511912458),(1531,1121523315976626377),(1535,1558304301049856011),(1536,972895730301067417),(1537,846849518089030855946956030024),(1539,127558852821063),(1540,130305953980587),(1541,3431499767861029175324),(1543,1585329197751664719),(1544,118207567044679),(1545,1630361895557636173),(1546,886437913989574825051809439842),(1547,127008761258150),(1550,9187564045425672847533),(1551,118207768879242),(1553,1040455772025577647),(1554,856725237389638869256136818714),(1555,157244793782286),(1556,1085496168560591049),(1557,1666466566462398514),(1558,157233853997081),(1560,75264524642109965081100456),(1561,1089971726278901906),(1562,1121523315238314134),(1563,1540294300318351379),(1564,1121528814004502732),(1565,136903762043084),(1566,1121523315976560841),(1567,1040450275608289415),(1570,1121529363693281496),(1571,9187568552323835470040),(1574,1819489987679584296),(1575,101716906614956),(1576,1121523865061171353),(1577,136905439715529),(1578,66526963761232),(1579,43435071823920),(1580,1612416766616059942),(1583,66526963794000),(1584,1121520016703463627),(1585,75264561576132710451806408),(1586,75264229494205337832972438),(1587,19647073908766206983225350),(1589,1085496168560664777),(1590,4722884455657577725994),(1591,1121530462130856089),(1593,9187564043773251289260),(1594,1044962122311327951),(1595,96725502843260249536028713),(1596,576487143736950822),(1597,1121515068766748853),(1599,576514084792131671),(1600,15717659162145441464860687),(1601,1842007985816502312),(1602,25995004526041467670028294),(1603,1842034374364004401),(1604,157236001693710),(1605,34456489031063754745643026),(1607,127006881923177),(1609,4722830383871055749134),(1610,1094493471136735379),(1612,9187564043225576104141),(1613,1058460275534569670),(1614,9187564044874642219212),(1615,36271648864101102483046444),(1617,157236270391351),(1618,1085496168560468137),(1619,113812742193227),(1620,133606837706953),(1622,38690090853206458142302296),(1623,599232500292500697545736077446),(1624,12765628834750780792858),(1625,544759813907237043329574289551),(1627,9187568539678109270162),(1628,576514084724908058),(1629,4722659247634904170513),(1631,1121523315305160857),(1632,100067437764751),(1636,576949579437753854169768378502),(1637,1085463728873414795),(1638,62871780463817277515817103),(1639,70374045958161),(1648,1121529364297031849),(1649,100615582834826),(1650,116008611299462),(1651,116009685147786),(1652,6125540257300004097690147737665578),(1653,544997681681326127),(1654,1116992773347090489),(1655,1504245711217672239),(1656,968387729405624455),(1657,27447746566),(1658,1747432393037717551),(1659,98967926169768),(1660,1013428677374443677),(1662,1819489987075645487),(1663,62126769537071),(1664,1085463728873414798),(1666,932356186829086859),(1667,981904030141407378),(1668,8486322025257252274310),(1669,32039412254177976394047494),(1670,1053938531213361290),(1671,1053939081573400742),(1672,9187564045425740357849),(1673,1085463728604979342),(1675,70730204160228680669446282),(1677,28723388481),(1679,1049465169229701254),(1681,67707852753721205614714937),(1682,2351232),(1683,70370489188366),(1685,576523978249003034),(1688,113811198722191),(1689,972895730300936330),(1690,1396179110161997846),(1693,70428415436174596618125454),(1695,157244793782294),(1697,927827293735608342),(1701,157235464757270),(1702,1040432681274695830),(1706,67707557569739948162424879),(1708,1040455773166289031),(1710,1040455773166624934),(1711,1612398074918617126),(1712,69823804979453883109982342),(1713,73148498413213370851410054),(1715,96768768565387),(1717,72543814313632103021019278),(1718,132505983983792),(1719,3506368),(1720,1396179110161997862),(1722,977399330801049742),(1723,1044962121573064870),(1727,73148498413213370851410063),(1728,127008760782983),(1731,1085496166949920910),(1732,1121528813870399654),(1733,1022436975872401546),(1736,576519579531337754),(1737,1035947225669755014),(1740,8634058125027579117706),(1742,113259361722383),(1743,8855301942176216121404),(1744,12322888959833724805134),(1747,113260167282715),(1748,131951865233435),(1749,123155772080155),(1750,391843957598208014),(1752,23575750664013640577925126),(1753,927847080649941007),(1758,128655277023401),(1759,995415378779332754),(1760,788225053686874250),(1762,123159933321309),(1763,75264524637605818181296335),(1766,9150566928848098377817),(1771,833266548525547670),(1774,968374537145409671),(1777,517961789661962269),(1781,131954280636463),(1784,75264561576132708304060583),(1785,13577348635934797389872),(1786,1085496168560730313),(1787,1085491220020134100),(1788,15827824379233628250182),(1789,9187573055923462873261),(1790,132505379938449),(1795,1630362445917470767),(1796,1121523315976298665),(1797,130304208887976),(1798,119860391796882),(1799,11142315362309238030383),(1800,1013423729169260689),(1802,73148535450834849361936523),(1804,118761685573767),(1805,1117024664621293736),(1806,12765664862997775466522),(1807,1117015863091470423),(1808,1117015867252736089),(1809,1080987615895617552),(1812,15100780568),(1814,8597218685024632193230),(1817,96768768655499),(1819,1085491219280551951),(1820,128104850071694),(1821,1008889885857865751),(1823,1121528814071316649),(1825,157236001480729),(1829,19194413070),(1830,1441205211435073592),(1832,13208386729564038815782),(1833,128106460790951),(1835,1067481766359851174),(1839,8590680078),(1843,13208337187767973437478),(1844,96768767614991),(1845,113813212414094),(1847,126457662332999),(1849,111230030706454522499825711),(1850,12322933991431280402446),(1855,4746653365566915461945481910894726),(1857,9187573055923462529205),(1859,9187573047676252905653),(1860,136354877808745),(1862,16322417233370934451429382),(1864,1121530463808970936),(1865,108203104088588605979025455),(1869,828762948898177171),(1870,1121523862846480534),(1871,1121523865665069209),(1874,1089998118115131558),(1875,7600851288121161212048),(1876,1058442681200779430),(1877,1085473625417834557),(1878,1121523865665241272),(1884,1053942371987087403),(1885,74962256293718160435437736),(1886,134706416476340),(1888,8633900484195738050732),(1889,13872496542763753201720),(1890,9597616150),(1891,1841985993033531402),(1900,1040432681274720431),(1901,114363102224523),(1904,1121529363692978356),(1905,1121529363625943209),(1906,136901614297260),(1907,15705260147),(1909,14631010331),(1915,8633868956249298886791),(1916,1504246261309030414),(1923,1085495067438088337),(1924,1396163716999208998),(1925,6125438744705404038538038238920710),(1929,11806492703664571342873),(1930,1819518574713471015),(1932,1008919572671488015),(1933,1080969473349263407),(1937,13577312602188029632529),(1938,91282533493058971835424782),(1941,1121528813467541680),(1942,15975425339125202829350),(1945,828762948831068275),(1946,6125540256393235927987932551790632),(1947,10847144907794660253719),(1948,74962256293718159898493070),(1949,114363102445583),(1950,1040445877024596103),(1951,1914089222441812010),(1952,932341891634380939),(1958,26105569286),(1959,1121530462734844057),(1962,1085497267669303441),(1965,8117553800061904306330),(1969,8486515704233438339277),(1971,792729753094307879),(1974,213858702778378),(1978,1013430876934668495),(1979,162181455118376),(1985,11437526291494759424041),(1986,767614100285683728870908674075),(1987,234211372563652614),(1988,1360184397399408654),(1989,222654258888719),(1992,1085495068646301872),(1996,1414189110893363247),(1997,19194372187),(1998,1040432681274704047),(2004,1639371844329496620),(2010,157236270325807),(2011,2398310943704054120463),(2015,9150404801458388541468),(2017,96768164479022),(2018,3288653839),(2020,391843957598208026),(2022,932341341543014539),(2029,1008892638462214160),(2033,824254950418817166),(2038,12618469225971206258775),(2039,9150404794861318774800),(2042,1121528813870317752),(2043,981902378725490711),(2046,481935192270168081),(2048,2068966728099994729561739118305286),(2051,8634098644228005576842),(2052,1121529912375025817),(2054,1121498023584923801),(2058,13651108582384393183287),(2061,1008912429671514140),(2066,596757829619378413292138127536),(2067,19194920974),(2071,1080992560945946667),(2076,85771570864144),(2084,136354072559643),(2087,136349643186265),(2088,981890832175677456),(2089,10552465437457210073166),(2102,927847636646879247),(2106,517963990832963606),(2112,8117414155483744403483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2386616 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec1fa86fd0201 0x15645d786f5054e 0x1c459801d00a2 0x14601480330046) (w 0x338444782db0379 0x83402880290ac2 0xec37e83a9001e 0x23ea007c0330046)) (q (w 0xea41be800f00c6 0xcc011803b0dfa 0x229a007c0511256 0x1d4192819f1bc6) (w 0x2ebc1f9855911f6 0xa40198023001e 0x229a007c0511256 0x144495819f006e))) (q (q (w 0x23ec2b6828107e6 0xcc0148baf0ab2 0x1c459800f054e 0x3e69280078046) (w 0x21ca011c0071d89 0x6744524029854a 0xde0cc871c8067 0x6f201dc0071499)) (q (w 0x2782028c249049e 0x1a64758063800e 0x117a03ac0070b19 0xc9c19e40a982be) (w 0x3aa2059c1f30596 0x16bc4ac40b7853a 0x138449540d9884e 0x3ae169892a81cb)))) (q (q (q (w 0x24aa07bc6c31255 0x17bc49541018d6a 0x4f634986c8820b 0x24aa09fc6930be9) (w 0x1ab449541418d66 0x56e357892a8287 0xe820b6c6a31255 0x1a4c2754175800e)) (q (w 0x64e00388408317 0x1b720e2c0070bad 0x1c37041cb800e 0x7be00386da83bf) (w 0x24aa103c4db1255 0x1a4c274422589be 0x8ce34984ec845b 0x19e211ac4e51255))) (q (q (w 0x1b04495423d800e 0x90616b892a847f 0x19fa125c0070739 0x1c4a6424f800e) (w 0x9963498a9684b7 0x2942133c69315a5 0x1c58d427b800e 0xa660038b3a8503)) (q (w 0x1fb214fc00712d9 0x1a4c5f842ad800e 0xb0e5cf892a8567 0x20f2164cbbd1255) (w 0x1c39242d3800e 0xb66003896085af 0x214a16dc0070e99 0x1c42842df800e))))) (q (q (q (q (w 0xbfe003898c85f7 0x2cca194c0070dfd 0x1c5d54333800e 0xd163498c46867b) (w 0x24aa1adc69318a5 0x1c42b435f992a 0xe1e34985c086cf 0x24aa19cc0070671)) (q (w 0x1a4c6b1438b9952 0xe4e3498c32871b 0x318a1cdc00712c9 0x1a4c6bf439d8d26) (w 0xe963498c448743 0x37c21d3c00712d5 0x1c42343c18d26 0xf263498ee28787))) (q (q (w 0x3c4a1f9c0070f11 0x1c54e440b800e 0x110e00389408883 0x31e222ac00718d9) (w 0x1c63f445f800e 0x12360038a5888ff 0x2bb224cc0071925 0x1c65c44b9800e)) (q (w 0x13460038b6a899f 0x32ea26dc007137d 0x1c66744df800e 0x13960038d2a89c3) (w 0x1ba274c0071959 0x1c4f5406f8d26 0x13b60038d4289d7 0x28ca27bc69312b5)))) (q (q (q (w 0x1a4c3ff450f800e 0x147e396892a8a27 0xf4a0c1c0070305 0x1c5d343d38d26) (w 0x15c63498b548ad7 0x38a2c3c693195d 0x1a4c10440e3800e 0x6060c0892a8413)) (q (w 0x2aca2c6c0070b65 0x1c1d145b3800e 0x1706349880e8747 0x29e2178c69305e1) (w 0x1c5e745d7800e 0x177e0038af88bbb 0x2cc22e5c0070b95 0x1c3bb45eb8d26))) (q (q (w 0x17d63498ebc8bdf 0x255a2fdc00710b1 0x1c5f34607800e 0x18ee0038b768c73) (w 0xa2a31fc007100d 0x1c5e1428b800e 0x101e00384068c8f 0x5da333c0071459)) (q (w 0x1c2004177800e 0x19d60038d268803 0x24aa33cc007177d 0x159c495467b9d06) (w 0xaae34982aa8acf 0x32da33fc6931dc1 0x1c22746898d26 0x1a8e6fd892a889f)))))) (q (q (q (q (q (w 0xd2078c00701e1 0x278a01ac0070d26 0x1a4c70a46a5800e 0x1abe743892a8d5b) (w 0x5e2249c4931255 0x1c2084179800e 0x1ac600387d08823 0x36420a4c0070291)) (q (w 0x1a4c12646b3800e 0x19e0038066849b 0x3fa35ac0071cbd 0x1c07640ff800e) (w 0x100e003840281db 0x3d2067c007019d 0xd2c49540f5800e 0xe1600383848697))) (q (q (w 0x9ba2cdc0070b35 0x1c1dd426f8d26 0x1b060038b848777 0x16fa1fbc00707ed) (w 0x12c449545bf800e 0x1b0e34986d08963 0x39a260c4c11255 0x11cc49540e78d26)) (q (w 0x1676003859c88e7 0x155a1fac3f51255 0x1a4c2d54557800e 0x1c2d845ab800e) (w 0x172600385c88b63 0x24aa2e3c0070b8d 0x1c25941ff83fe 0x8e600382388967)))) (q (q (q (w 0x1b1a362c6c51255 0x1c31146c7800e 0x1a4e3498ea48c47 0x24aa003c0070e01) (w 0x4024495405180a2 0x5ee42f817a8d93 0xe7a368cfef10c5 0xe041b986db845e)) (q (w 0xcb419383050e2a 0x1c7a1b9c7230f3e 0x27e43ee81290ac2 0xa4c2f746dd86b2) (w 0x62e25d818a8dc3 0x244a25dd04f1225 0x137413346e38786 0xa8414d81bc89bb))) (q (q (w 0xa8616582988537 0x1b9619485e71e7d 0xa9c7198d1f14bd 0x2472373c005003a) (w 0x204c32186f58bce 0x1bde10686590652 0x19b42c983b10459 0x24121864d1612)) (q (w 0x1bdc49146fd80b6 0x254c75d46f78c9a 0xe4c2938e0b0d06 0x26ec611820904e6) (w 0x15c004813f03ba 0x15e3268243044e 0x35c41ba83251d55 0x195a37fc77f0e46))))) (q (q (q (q (w 0x183a380cd8904c6 0x3cb416d45d98bb2 0x1c0e463892d0596 0x236c16586ff05b5) (w 0x38cc0df8703118e 0x15c38085d90d06 0x83477386690dfa 0x89c37b813f1812)) (q (w 0x183a02bc64d0486 0x35c2113ce570d06 0x46c18746698662 0x15c11446838596) (w 0x23aa02bc2430c9a 0x83432c89230cce 0x15c26589070c9a 0x19ec2f886ae80af))) (q (q (w 0x19b424d80c08ccf 0x19b602b82430c9a 0x1bde44f83a71139 0x19b4335844b0181) (w 0x306326824300ae 0xb147cc82eb0d49 0x1c72121c2db0e46 0x185c728444b834a)) (q (w 0x19ae03e8a648c9b 0x22d2336c59504f5 0x1bf646888d31d26 0xf4237fc2cb0d65) (w 0x11c70e43d1875a 0x1c340b1818f0e03 0x315413d83e70dae 0x1c8483a81150232)))) (q (q (q (w 0xe3a381c2ff0fca 0x15b43644245848a 0x1c1e2d68180871f 0x30c2385c3310495) (w 0x1c7e0db89b5053a 0x1262392ce0f1235 0x218c468872d8106 0x8747a0472f9746)) (q (w 0x203418186be8e67 0xcb43a4871b106e 0x27f43e04303864e 0x7bc3cd824a8e6b) (w 0x3cdc18441ef8662 0x1ad445d47378616 0x17e430888d08e87 0x1f1430a817b1cea))) (q (q (w 0xb6c17f807513da 0x122445586711e36 0x11ec1cd417b90c6 0x190410c84148bf3) (w 0x230445f84ab0dca 0x1d262668c028c23 0x39d23a6c3ef1815 0x171c3864753876a)) (q (w 0x1d3e1c0874e8ec3 0x3fd45b682f90379 0x4ca3b1c2a3053a 0x1b044864133899a) (w 0x1d9e4dc82fe8ecb 0x1da65f189370845 0x110a3b6ca3511b5 0x5441b2477784ee))))))) (q (q (q (q (q (q (w 0x1dee3ce817486cb 0x10123c1c04d0125 0x4b436144058662 0xa26144872c825b) (w 0x2b6c37783150d59 0x1e2601184788e5b 0x20c01d478b820e 0x1e5e0b287de8f1b)) (q (w 0x109c3cdc8690562 0x130c3c684090016 0x1ab457e84c08f1b 0x275c3c6878a8983) (w 0x1e3608380e10a4a 0x21a43cbc7971289 0x1e8e00e8a3a8f43 0x6140d8850502dd))) (q (q (w 0x16142bf8eeb0b2a 0x15fe00e87a30986 0x63419f80810b39 0x1e7c4be81750322) (w 0x2204466838105b6 0x20600e837d0afe 0x14c040801d01fd 0x9c413b87a108ee)) (q (w 0x2c213805f00ba 0x22cc070852513ae 0x1e2c20481290f1a 0x3845ef81070986) (w 0x2063c5852513ae 0x38429289d70015 0x15fe3cb88cc81ff 0x2b6c0718765119d)))) (q (q (q (w 0x128c26088b30a06 0x9d4253897b0952 0x14944eb801d08ee 0x20404b8315064a) (w 0x1e2c07f805f01fe 0x2adc30a8e7281ff 0x1a8440481830de2 0xb7c19e8821105a)) (q (w 0xc6c45982bf05ae 0x130c08382750982 0x81c23d8525003a 0x185c01a431b8a06) (w 0x38c488890d1212 0x13060df8b750de2 0xc6c260872d00dd 0x4fc281852513ae))) (q (q (w 0x25ec25484a3040e 0x25c07f8477094e 0x17c21484270102 0x3bac19e40818f16) (w 0x275c040800a81ff 0x3882040c0e10a4a 0x1f4c28e814b094e 0x134459803b05be)) (q (w 0x9418e88fb1512 0x130c08381310042 0xc6e671808101c2 0xac471084a70bc5) (w 0xbfc3e987210a3a 0xc7645988fb05be 0x8418e82c70099 0x341c26181070262))))) (q (q (q (q (w 0xc6c07082331b7e 0x49400541318102 0x23f2098c0e10262 0x66407f431b8f2e) (w 0xc5437880e30636 0x28c413a8fcd1a76 0x1426181070f72 0x140c1d78d07175a)) (q (w 0x1024070808109ce 0x38e098805900be 0x240444c821708c9 0x27345068585119a) (w 0xc6e69f8eeb0e7e 0xdf43cd84db0afd 0x22cc18d8185032a 0x10a4029805d01c6))) (q (q (w 0x7426181070812 0x139c2828dbf175a 0x17607080810262 0x38e459800f0561) (w 0x17407f81951a0a 0x2040988bad020e 0x174213878a80bb 0x82475d405d8262)) (q (w 0x4c63b388fa8103 0x14a41da84c3020e 0x1b442f7405d80ba 0x11ec26280830722) (w 0xb5c41084a5094e 0xb42c784788637 0x1740708137004a 0x233c25988d8863b)))) (q (q (q (w 0x11e4163842e875f 0x4dc012802d000a 0x139c1d8823300ba 0x1e22016c0e1063a) (w 0x8c23b42338852 0x10a6592833c863b 0x362c6ae4465820e 0x119637c84648947)) (q (w 0x163c01685290f15 0x136e32482748983 0x3d022bfc7971175 0x3584223809f0c92) (w 0xcc434c4447827e 0x15fc3cb8905119a 0x1cb63248d088aff 0x34cc22381e9013e))) (q (q (w 0x29540ca80fe888f 0xac0978b95088e 0x1194070805d020e 0x149429482b30762) (w 0x136a015c4c1005a 0x65469f40ff813e 0x22cc17f87210562 0x41c002812f01fe)) (q (w 0xac260852901c2 0xae02e8465005a 0xac2178b430015 0x14a415983b101c2) (w 0x119401684c10a4a 0x24a44b189348057 0xace083831c81ff 0x1f4158872d1165)))))) (q (q (q (q (q (w 0x1417f803b0e42 0xffc0a18c74863b 0x25ec18e809f01be 0xacc4bd80e3040e) (w 0x81c23284c1020e 0x17401685290056 0xec03e8d988057 0x11942608529020e)) (q (w 0x8a015c02d0056 0x25c423b4023820e 0x14a40118d9901c7 0x2a0a1c02b005a) (w 0x9d2159c0e1004a 0xe4218ec4790caa 0x129423d84c50b66 0xe440cf80068723))) (q (q (w 0x2d3c16b87991042 0x49c18e88b30946 0x5bc252850319ca 0x11e4735849f094e) (w 0x50c1598a8908ee 0x14a402e810719ce 0xea093c02b005a 0x22cc09f8d610636)) (q (w 0x140b782070466 0x694294810709a6 0x1740938005025e 0x50e016802b01c2) (w 0xb4093852909a5 0x81c0a386888467 0x50c119816f09b2 0x14097802b005a)))) (q (q (q (w 0x50e070805d024e 0x6940a389f90afd 0x11dc204816f0a06 0x50c04f8d0501c6) (w 0xac0938005025e 0x41c02e802d0a52 0x132a015c0e10986 0x25da016c4e7045a)) (q (w 0x40202ec5270aaa 0x24d2070c2c70be2 0x26f2071cba104a6 0x2c7c0ef41018c62) (w 0x50e16584ca824f 0x79a0a3c1110c05 0x8ce00e8e3f0cae 0x68444d815701e9))) (q (q (w 0x17ea07ac01d0336 0x364a159c11b1296 0xac305431b8a46 0xe4661d831d9702) (w 0x25a419443ff9932 0x111e2ac831c885f 0x2b0a232c0a119e1 0xa8c1394205840a)) (q (w 0x5fe1c1817e893f 0x128e18e892f13a1 0x25f40ba88ad0321 0x1f412d44a78f3e) (w 0xc742a889768983 0x43c12d44c587aa 0x22c0b1818e89b7 0x139e0848ec682c7))))) (q (q (q (q (w 0x63401d815f17e9 0x148e2df816309ce 0xb6c4be88cf10f6 0x127e0ea849e8a4b) (w 0x149e31e8ad7080d 0x1a3a256c4ad16a1 0x24e412545519bfa 0x2e1c436457f831a)) (q (w 0x130c29745b391c6 0x16fe2fe86a1076a 0x180e0c7893902e9 0x18c643a81a31225) (w 0x195e55d84d90765 0x1472344caff0319 0x594344472d81ae 0x1cfe3bd87448d13))) (q (q (w 0x2d6a3a2cba3118d 0x23ea3b2c5990b2e 0xab61da83d5055a 0x1ac23bdc12b17ad) (w 0xb5c3cc864f02b2 0x239c40086c08f13 0x984024818e8f17 0x33d467e8f6d1f16)) (q (w 0x174418680d305c6 0x2e8c4e289d50e42 0xb7c19482ff0f12 0x249c46182511742) (w 0x8d2024c39702b2 0x25ec0058c9b027e 0x13fc2af80970136 0x222430589b707aa)))) (q (q (q (w 0x43447d8b210a16 0x230c01d8c89020e 0x1c52285c2ff0e42 0xc341848f6d05c6) (w 0x9fc28582570112 0x2e8c4e282791542 0x249c46182df0f12 0x126024839702b2)) (q (w 0x2f82285c107136d 0x14ec021815f002a 0x41d401d833d0ece 0x15c42c945d1899a) (w 0x1bee29e86fa8c17 0x1e2646783430f81 0x58c3c6cf6d0dad 0xe6c13d87210902))) (q (q (w 0xfa4363479b85fe 0xf2a2eac5d50dae 0x118c23387110902 0xbfc01d87c5022e) (w 0x1e8674d8f328797 0xff23d1c9330615 0x11c429580971586 0x345c55843fd88f2)) (q (w 0xc742b0806e8f4f 0x29043e28d6e8f57 0x23544c886b08f6b 0x1c8412a8ae68f83) (w 0x228417f835509a2 0x320457347d19322 0x1c84162822f03e6 0xfcc26887c106aa)))))))) (q (q (q (q (q (q (q (w 0x264445082ff067a 0x19e422e839a86ab 0xd566d483548f83 0x308c0ee846f1a19) (w 0x29c47db845e88df 0x247a3eac32913aa 0x1be409f47df8bce 0xefc5f783c28fc7)) (q (w 0x1d645bf81cf08fa 0x23c3e087170e32 0x12e419e803b02c2 0x1fb60f682ff0f8a) (w 0x10dc28e85390405 0x1d0453f87970fa6 0x240c2668651021e 0xb2c3d142039112))) (q (q (w 0xb943b24651956e 0x253c3f781cb038a 0x3f243a0873d07ce 0x46c3d785cf053e) (w 0x1fc649388c302b2 0x71417283ef0ec9 0x253c3f781cb03be 0xa7c3d187410e7a)) (q (w 0x48c29642e5831a 0x27c02488b28247 0x26dc59082350016 0x1fce77b8d0e87df) (w 0x39ca05fc0bf03d1 0x129425841e98ce2 0x1fe619281748963 0x3e449800f15cd)))) (q (q (q (w 0x9723ffc59b10b9 0x63c401c39f06de 0xb6c390879f13da 0x1a1c23a48079ade) (w 0x77404f89bb1c66 0xed40ec80d89013 0x362406e88fb163e 0x1f43568613182e)) (q (w 0x117c4ce88a7037e 0x27b446d8285176a 0x85c17f82db0fae 0x202445984cb003a) (w 0x132c09f8923084e 0x202626187668d5b 0x1ab627e86ad10e9 0x1c3c04f80230719))) (q (q (w 0x109c00480050a2a 0x41c1d040238996 0xbfc1d0c7210322 0x132c004807d013e) (w 0x1e24441480f8d5a 0x30ec2aa81931222 0x36ac19e45558a6a 0xc946b380e68f13)) (q (w 0x110c12585b904ee 0x165446d892d0b26 0x7400280930786 0x41c3c482db0f3e) (w 0x27043cf85550a5a 0x1db426c82ff05b6 0x126c26c80d9003a 0x37423a847b150a))))) (q (q (q (q (w 0x8c47d8abd0996 0x1be440784270d5a 0x6fc22185128047 0x9d41da866f04ee) (w 0x109c6828a311ace 0x16c01184cb003a 0x33fc3e8405580aa 0x15445981550046)) (q (w 0x234a073c01d0eda 0x39c00e83bb0df2 0x743b680551166 0x33fc007405582aa) (w 0x181c45040e7803a 0x22cc78d80e711aa 0x8c03e8097013e 0x236a073c01d0eda))) (q (q (w 0x743b6855599fe 0x87415e8e328d5b 0x28c40ee8f3916ca 0x17ac15e480f803a) (w 0xd3c56242bd803a 0x55c26845eb9d3a 0x38cc0df86f71023 0xed4106821d057a)) (q (w 0x2a4450d8f408def 0x341440786f700c2 0x1be409f801d084e 0x1ab46cf46f78996) (w 0x1db401186f71166 0x1ab602a80e7003a 0x743b685551251 0x1c3a2aac0231166)))) (q (q (q (w 0x1e2237bc427000a 0x2aec08382dd0306 0x109c37b84d90b26 0x1ddc71942dd8766) (w 0x24c416e856903ba 0x1ab42aa89491c22 0x109c3b6805501ce 0x244a02ac023003a)) (q (w 0x13647ba839d0306 0x15c40ee86f70636 0x24c406c85af0056 0x109c002809f1a0a) (w 0x39e02a80230996 0x3641d683cd07f9 0xac1e94183884e 0xb7626580050306))) (q (q (w 0x1bdc17f807d0741 0xb76265800905ba 0x30f42388e1b0c19 0x25c5b943a1879e) (w 0x18fc45843cf80fa 0x22cc78d88db08be 0x65470f43fd88f6 0x146c37583fd033a)) (q (w 0x11e423a83b50c12 0x15c427f81bf079e 0x130c015822d04ca 0x1f5c4f683a101b2) (w 0x82449482ff05b6 0x2447d86f9027e 0x22cc265801d084e 0x8c02a80e705ba)))))) (q (q (q (q (q (w 0x4fc3d581b08413 0x25c27f86f902de 0x2ac418e89d10306 0x15407382dd0412) (w 0x8c265801d084e 0x1560db81e68047 0x2ac4002805b1a11 0x16e011809f084e)) (q (w 0x13642c985950dc5 0x16c23a847b150a 0x35aa073c09f084e 0x27c21384750192) (w 0x24a4744824e8307 0xc6c1ce82d71042 0x39c0c1859309b2 0x11ec4988d05000a))) (q (q (w 0x16c55884cb08ea 0x39e13b809f084e 0x2b540b784d90b25 0x109c04f84751262) (w 0xea41e187348307 0x3642c983950b2a 0x11d423d893109b2 0x79c0dc81fb0782)) (q (w 0x394c52f82db0f3e 0x342410e8d051c66 0x1be40c180e7000a 0x109c558805b0996) (w 0x3932104c023013e 0x1db448985130b6a 0xe5408183a902a6 0x3fba081c2db0f3e)))) (q (q (q (w 0x1e7c221824b0526 0x19a4496422d85b6 0xb6c3bf8513118e 0xb2c1d388c084cb) (w 0xdf40c98375127e 0x9941d48913032e 0x164c015831b0206 0x1c8c10483b30892)) (q (w 0xf0417f82db1382 0x7f40fd81b914be 0x38cc0df81e71ca6 0x83410e818301ce) (w 0x16c26586f91a12 0xed44988009000a 0x2ac423a847b1a0a 0x16e011809f084e))) (q (q (w 0xbfc39087af118d 0x16c011815511f6 0x35ac016859281cf 0x40e23a800914aa) (w 0x39c02d8427013e 0x60c0d080f08307 0x109c23a847b1226 0x2022078c05b013e)) (q (w 0x2b540d285931172 0x34141da893101e2 0x23ec04f842701ce 0x297a078c02300b6) (w 0x38cc39981939ca6 0x341401180f1054e 0x38ca078c4270df2 0x3c2445a41938326))))) (q (q (q (q (w 0x6e63cf877f02ea 0x146c290811b13ed 0x16d20f3c8fb0fb2 0x79c0dc832502a6) (w 0x130c01584ff0b82 0x1ec0df80d901fa 0x9dc34385d90c1e 0x34141da81bd0326)) (q (w 0x132c09f802311f6 0xf423a8a850df2 0x24c402d870f093e 0x13f407880dd000a) (w 0xf604f842701ce 0xf601e829d0e65 0x1ee10e824700c1 0x1ec0308a910189))) (q (q (w 0x24bc7ad40c5813e 0x3ce43168aa481fb 0x1ec06282630c1e 0x16c002870f08ea) (w 0x1be421384cb027e 0xf4078809f01ce 0x22e4369867880f7 0x54a062c8fb032a)) (q (w 0x4dc0d680fb018e 0x1db446d86b1064a 0x38444bd80fd018a 0x394c0788475076a) (w 0x2c4c0ea8d050046 0x16c38780091c66 0x39c03d8271000a 0x1d9a03dc09f084e)))) (q (q (q (w 0x130c062c8c70236 0x1ec0c18ad50b26 0x16c47d80e7007a 0x27c6828931076a) (w 0x31201ec023084e 0x136447d8479076a 0x8c2d485930986 0x5bc23a405b884e)) (q (w 0x40a02dc42700b6 0x16c28a807b884e 0xe743928384818b 0x164c4638d750e5e) (w 0x24c423a8d6b14aa 0x132c16d879f13da 0x109c06288fb1562 0x3c6c37c805b0046))) (q (q (w 0x1e22062c03d1166 0x6ba063c1070786 0x109c498805b0b5e 0x143c093887281cf) (w 0xc9416b83af107e 0x185410581b102a6 0x23ec37b860f0b82 0x164c015850509b2)) (q (w 0x3f405f813f01ce 0x11d423d8a850996 0x8c2138005018a 0x16c37c803d1166) (w 0x39e1798874818b 0x136426188b90261 0x2b540b78593034a 0x11d449880c50046))))))) (q (q (q (q (q (q (w 0x3c62138479076a 0x27b4030820d01cd 0x2a141d982db089a 0x11d401e88b309b2) (w 0x24b2030c4271262 0x22e405d8325024e 0x130c16b8767107e 0x170430a850511f6)) (q (w 0x329405f80fd0c1e 0x18403d802d0dee 0xf400480050056 0x1be409f8475018a) (w 0x109c4988479076a 0xb607880230996 0x22f443580831911 0x23ec17f83c30e42))) (q (q (w 0x165422480c70cae 0x3c4016859301b2 0x11d423d803d1166 0xb601184271262) (w 0x2b5423a847b0dc5 0x18621385930b2a 0x1bbc30a836103d1 0x12cc494892d16c2)) (q (w 0xb5c410813f1166 0x1ec08d88bc80f7 0x23ec37b85211172 0x3f428184d90fae) (w 0xed423d897b05fe 0x8c213847908ea 0x1be401e802d09fa 0x24c402d80610986)))) (q (q (q (w 0x2452016c4cb084e 0x184420a81c70c8a 0x94c00b87190f76 0x29c4300891480b7) (w 0xec0c780d100b6 0xb7c55682ff0e42 0x27b479282fb152a 0x38c560405b85b6)) (q (w 0x16a030c097079e 0xecc32c86150866 0x2af43478691076a 0x9dc0308a850272) (w 0x358416d89ed1e4a 0x115c26c86f9027e 0x8c02080050aee 0xb403e803d1166))) (q (q (w 0x14b202dc4270996 0x9dc0308d6d00ee 0xb6c39089ed1e4a 0x1be42c984a305fe) (w 0x22cc011842700b6 0x16e016807d007a 0xbfc3908c89118d 0x16c47d802d00fa)) (q (w 0x1bfc437402d8046 0x1c840c787bf1152 0x8c26588b305fe 0xf437c802d02aa) (w 0x8e01188c680b7 0x13941c181a111a5 0x43437f889f110e 0x16c265833d0046))))) (q (q (q (q (w 0xf4459816902aa 0x1dba011c02d0df2 0xb637987a10c2a 0x302a01ec63b1245) (w 0x2e2c5f7853b0a6e 0x1fbc19487c30786 0x8dc56f405b85ae 0x17142f7848105d6)) (q (w 0x18625982d909d6 0x17d203bcc111df1 0x5045dd407b85fa 0x130c39d40978be2) (w 0x3160ee8ba4817f 0xb6a063c42f1ca1 0x188c6d040d18bba 0x23ec24380ab14c6))) (q (q (w 0x7dc1bf85ca81b3 0x1d42f784431042 0x1a5c18540e385ae 0x241a073c3310396) (w 0x8bc64540f18d6a 0x171c20883f303e6 0x229c3b684430d62 0x1f406e8409033a)) (q (w 0x2c94483830101e2 0x344a07dc01d11b6 0x2a9a07ec1dd013a 0x11dc42583e318c2) (w 0x1f4026838b01ba 0x63c08388eb143a 0x19c45928945170e 0x40e17f8721120e)))) (q (q (q (w 0x156c2ac81e51259 0x60436285350bc2 0xb1c08141318ce2 0x4de04880f08207) (w 0x3ec0988e6f11f5 0x1a440df86150c02 0x12dc154896914ce 0x40c43a82d70652)) (q (w 0xb1c48e801d11b6 0x22cc09b88ea8207 0x21d209bc1030263 0x236c09b80fb1ffa) (w 0xb1c4918907003a 0x218a07dc1031166 0x40e46888d5010e 0x367209bc16500d1))) (q (q (w 0xc942f74139833a 0x344a0b4c3210283 0x43c42d40998132 0xb1c01286c28307) (w 0x9cc6278320804b 0x64c6eb89888327 0x76c01280051b82 0x36e0b580da8327)) (q (w 0x223c0c6833f0b39 0x15a422185ef0702 0xb5c16d879912fa 0x41c1398277001a) (w 0x76c0128193024a 0x6366d487d0804b 0x64e1f983050679 0x6b6197810d0ca1)))))) (q (q (q (q (q (w 0x1ca20d7c9b711f5 0x1ad41c081b9808a 0xcb416583f30c72 0x85c46941d5864e) (w 0x14ec29b8afa83b7 0xd9c26680a905a6 0x1f943eb8721077e 0x15468640a985fe)) (q (w 0x12f417f40558452 0xb2c46141e7877e 0xb9c1f88c9e83d3 0x1fbc1cf8175181e) (w 0x30ec5b641f78f32 0xbc463941fb88b2 0x30ec7fa41fd8c4a 0xbe40fd420988b2))) (q (q (w 0xbb46a642098412 0x94e165859e848f 0x98e40287870e15 0x27040b185c30f19) (w 0x6fc18442658e42 0x8341d4826d064a 0x1e3c402837b06fa 0x148a136c2cb0efa)) (q (w 0xf0a169c2ff0e42 0x1f1423e8463086e 0xad431442d985fe 0xb7651788b2856b) (w 0x541f4870d0dad 0x57c2bd846108c6 0x1c4408f415f82c6 0x266c4a2808f023f)))) (q (q (q (w 0x151450142ed82c6 0x1c840b18f6d0f36 0x7ac14a42f185fe 0x2e8c4d3837f0702) (w 0x18c45942f38e16 0x7860f08d5885fb 0xc16107821514d9 0x1764db805d0639)) (q (w 0x33da18dcd0d1165 0x80613982750402 0x290213ac5350639 0x3bac27243679442) (w 0x77414d8e32870b 0x41c150438b848e 0xe761488714872b 0x14aa070c23f01c1))) (q (q (w 0x2aac1e683a18056 0xf3e04e88b28783 0xd6437980650725 0x22ca032c1291802) (w 0x1dc42443f18552 0x34614380d080ef 0xff62988d750a65 0x1479e83d90939)) (q (w 0x1c4c3db8418800b 0x15ac2eb82f087b3 0xcf2208c2d70fde 0x1f142cc815f05e2) (w 0xbfc2a48c5f0e42 0x247c4728849090a 0xbc608d856a82bf 0xc3a213c08f19e5))))) (q (q (q (q (w 0xec3bf807d12a2 0x1126165842f85b6 0x2f22226c77f0615 0x14645f5446183e6) (w 0xa744594463822a 0xcfc2fd85a6853b 0x1e9419c871b0fd2 0x1cf421b87990f5a)) (q (w 0x43c3cb894514fe 0x1e6436d8688867f 0x251419f873d0702 0xea19fc10f119e) (w 0xe04674449d8f82 0x128e1c0839e893f 0xb9225ec79d0e11 0x39c28e44fd82ca))) (q (q (w 0x39e4a789c50fa6 0x13fe68d87031bf1 0x54021843b0e59 0xec13d87d707ce) (w 0x23f417f8679067a 0x1b5a00ad0750b56 0x4d41f387490ea2 0xbfc13d839b0fae)) (q (w 0xbd617a88b28a07 0x22c0c7804b03cd 0x2fbc240822102ce 0x4644be87d30f86) (w 0xb7c194827b0736 0x59e1df864705b6 0x73c282c7170eb1 0x14760b288fc8a27)))) (q (q (q (w 0x133c70e8d0b031d 0x148617f87e50e42 0x2ce69a83990165 0x1c4404581610ce9) (w 0xc3c19a81cf0eae 0xb6c3bf82cb1a6a 0x77c4ae8d70839f 0x14f427f43358c2a)) (q (w 0x133c5cd8b7e89ff 0x245a281c5030ba2 0x31a291c8e31092 0x8340df86e514b6) (w 0x218c3a9817a8a67 0xbfc3e283ed0bba 0x22cc78d825f037e 0x231a0bdc2db13da))) (q (q (w 0x1556483825f9946 0xf7428187010d69 0x15ee17f87e5117a 0x46c3d785d10a39) (w 0x23ec17f87210af6 0x241419882b28af7 0x3532159c8bb1132 0x14f4274459f8402)) (q (w 0x46c19882e489d3 0x92c14986d085cb 0x3ddc39b439f873e 0x1f142318b7e8b4f) (w 0x17b438c87fc88c7 0x774123859e8b53 0x22440bb88ba8b3f 0xf0c22d85828b57))))))))) (q (q (q (q (q (q (q (q (w 0x160e2d588bc88b7 0x63c083807d0b3d 0x16ae17f8721067a 0x3db42ea45cb82ca) (w 0x231449085d18f36 0x175617f872102c6 0x231a179c2cb05e5 0xcf422d892d04ca)) (q (w 0x99617f8721031e 0x14d4367445b9226 0x176604886b48baf 0x7bc0e846099166) (w 0x1d5c30f86b906fe 0x1c4440687ad19ea 0x9fc00b87190e1a 0x106400c8cee83df))) (q (q (w 0xdc43fd87a90e2e 0x103c3b0401984c2 0x1c840b188c11406 0x16ac22d426185fe) (w 0x18240a78a0d02ca 0x11a436f445b920e 0xdc4634609918a 0x1db41c288c6806f)) (q (w 0x22cc2cf856b006e 0x1ad4031810700fa 0xde22d81650ad6 0xc3e6855509ad) (w 0x32c65885c709e6 0x22cc2cf8923081e 0x3ed4083807d011e 0x58c0b2856b0d6a)))) (q (q (q (w 0x53c17f8a0d0e42 0xde4838037058e 0x3be2cf80ef0725 0x142a1c2c5711795) (w 0x2c9c70e445b80fa 0x26dc47d85df022a 0x41c03e8089011a 0xbfc2b586b50fca)) (q (w 0x3334812450b82ca 0x12942628d5d07aa 0x16ac03488b28c1f 0x22ca308c03715ea) (w 0xdc31e85cb0a16 0x9d447d46118c22 0x18463088ee684eb 0x116e2b5845b0d69))) (q (q (w 0x23ac22d855511f5 0xdc30882ff0e42 0x1f4c7f684708c23 0x5e43a0840908f6) (w 0x13340b2899b0e76 0x1c141c08c4c82f3 0xa2e38687170516 0xb3e1678f8b0ee5)) (q (w 0x34c167461f85c6 0xdc475462385c6 0x27c3248a30806f 0x38cc120800a8c53) (w 0x5d4083827713ea 0x18b60ee879f094e 0x1ee413b84c11a19 0x18a400544c194ce))))) (q (q (q (q (w 0x2fc5bc4629809a 0xeb41d8840900fa 0xf545c989d108ee 0xa7c6aa8078817f) (w 0x2a141038b21020e 0x59405f847b0952 0xc7a03cc31d0a6a 0x28c5d98acf012e)) (q (w 0x401c0fc80bd0572 0x183c2ad902509a6 0xc7416384a5098a 0x236a04bc49307aa) (w 0x18a4459809700f2 0xdc16383d50926 0x6cc40540798c22 0x166424887650e96))) (q (q (w 0x77c0e286fb0b2e 0x24b458f89130396 0x2f60838246812f 0x37d451b84c1037a) (w 0x1fdc4228097094a 0xc946de862d10ea 0x77402681ff0ad2 0x23ec33885f701fa)) (q (w 0x171c30f83ba812f 0x11d420481650d66 0x1f47fe88750952 0x62fb83010002) (w 0x2fe0d1810f10f5 0x22cc491800111b5 0xdc1638079012e 0x307c59040018c22)))) (q (q (q (w 0x102403e873b0986 0x274423b83d1083e 0x1e61ea831d1726 0x2c84083829f1225) (w 0x1e423d8a85040e 0x59418e82c70a6a 0x16d413b860280f3 0x13142ad902500fa)) (q (w 0xc741638079094a 0xdc30888db02ca 0x1db42bf40798002 0xb9446340979dd6) (w 0x5944968b1f1226 0x25a0e2c8db01fb 0xcc408d83b91c52 0x24b42aa88c70e7a))) (q (q (w 0x447d81c511b6 0xa7a04bc61100f2 0x2364467811b0a7a 0x11ec25280fd116a) (w 0x1e447d8165012e 0x600080370c22 0x11dc0df807d14e1 0x124c31440798c26)) (q (w 0x4483409787aa 0x14d40df83348003 0x3f618e8d5d18ea 0x7160b285cb05f9) (w 0x171a0e5c5ab1165 0x72a0fcc217082e 0x7741c2420780c6 0x373445988fb0252)))))) (q (q (q (q (q (w 0x121442483f70966 0x237c482890311fa 0x4dc2e588b2848f 0x1c5209bc001048e) (w 0x11414882479eda 0x1ad42b5838106fe 0xb2c1f9833318ae 0xa7e0b288c5124e)) (q (w 0xae620885490f35 0x59417f87e504c9 0x1cfc03f878c84cb 0x65443282930c06) (w 0x1e8c43e83ab0a92 0xb2c12982630cee 0x239c47488b71002 0x409b816504ca))) (q (q (w 0xbf61488c6685cb 0x45c35a8ba30116 0xb2c13187a30702 0x22f44fe8911121a) (w 0x40b282e511c2 0x5344ca42e5826e 0xcc43cf82931b9a 0x22ec16d8ba31092)) (q (w 0x237c482890311fa 0x4de000813705ca 0xeac2d581391165 0xb6c35a879f0e12) (w 0x40e288e702ca 0x2642172c137029b 0x6b413188890332 0x4dc17281651186)))) (q (q (q (w 0xe0417e41ad8002 0x8b636c822d1746 0x8b40d1871d118d 0x1ad42b5808b011e) (w 0x4dc172829f035a 0x20ac1d541ad8002 0x23a445b826304a6 0x4dc1728165035a)) (q (w 0x12544d04137920e 0x140c47d41ad8526 0x41c03e8089136e 0x1ad42b585ab1166) (w 0x98e0b284570bee 0x1f439e8f9b0b3d 0x5940ba86030f32 0xb961318910853f))) (q (q (w 0x33a217ec2631219 0xcec1c0831f842e 0x262c32782870a16 0x16ac3cf89ed1166) (w 0xc0422b85f705b6 0xb9417e833582ca 0xb9648381370002 0x22cc0c6819d0b45)) (q (w 0xbf60b286b50b56 0x20c1c1803310e5 0x16ac3cf88b30e12 0x59419a82db0d6a) (w 0x409b82e505fa 0x116c2bd4033920e 0xcc09b84570bee 0xcc413a867685cb))))) (q (q (q (q (w 0x240c47e88bb080a 0x4dc00082e5120a 0xf5410242758066 0x97c47d4205863a) (w 0x1ad44be807d098a 0xcc09b825f85b6 0x1b8448142e584ea 0x23ec0ce82b285fb)) (q (w 0xbf4434809d098a 0x22ec1988ceb1166 0x9d417289051206 0xce00081370066) (w 0x22d42b182b90ae9 0x15ac10381ab12fa 0x181446688c905b6 0x1ad403e805c826f))) (q (q (w 0x115c2fb857b04eb 0x98c45a825310f6 0x4dc30288cd119e 0x46c26288fa84a7) (w 0x22d435a856b00fa 0x233409b82530ad2 0x15aa019c03311b2 0x243410388c30572)) (q (w 0x2adc493890311ce 0x388c38e41378002 0x1ad42b588c3010a 0x2adc4818137040e) (w 0x93a09bc00111ce 0x22ca0fbc48503ee 0x71447442538b3e 0x1ea40fc8f8a8567)))) (q (q (q (w 0xd041c081b51e6a 0x33fc14380890676 0x133c45989ed0d82 0x238435a85ab05b6) (w 0x17dc15981c515ea 0xe2c00541c58602 0x30fc1af812910d2 0x37340a488fb1166)) (q (w 0x212425983f70a6a 0x23f44e4890511be 0xb1c2ea4149838a 0x984065815e838b) (w 0x23ec163852d0986 0x13e40e285c30966 0x21242678b4b0a6a 0x1ad40478165090a))) (q (q (w 0xb5c3f7856b020e 0xe720afc2ff0fca 0x17bc7b6838106fe 0x57c4fe88bd0d62) (w 0x52435a856b0116 0x57e0008033026e 0x1f944728bff1b61 0x4416381130f96)) (q (w 0x15ac26782ff0dc2 0x19dc2a485450d6a 0x22dc3c58801080a 0x57c57a88e911c2) (w 0x401981370292 0x302c1da8bee82bf 0x23ec08383830a62 0x1f1429a85490a8a))))))) (q (q (q (q (q (q (w 0x10141e186990d62 0x272419882ff1092 0x237c48288fd1176 0xcc000814902be) (w 0x241c0a68149826e 0x57e23488c0829b 0x1f3c26b811b118d 0x32c42e384f30e32)) (q (w 0x8b40af840f0196 0x1ad42b5808f0c12 0xb6c4be816302ca 0x26520afc2ff0fca) (w 0x22ec19886e1078a 0x53416d879f120a 0x21920e2c149026e 0x3b437081f98346))) (q (q (w 0x5340e2815f1002 0xcc09b8149058e 0x23ec08a8a6c81db 0xe0403e8107136e) (w 0x2242b5833b0682 0x33fc1438807011a 0x24b42d588b30d82 0x3b4000892902ca)) (q (w 0x240974137920e 0x144db805d0f4e 0xcc1634005813a 0x22f44fb86768013) (w 0x41c05083ee80bb 0x14d400284fd14a6 0x2434493831d07aa 0x12602488b31186)))) (q (q (q (w 0x12447d83190fe1 0xcc000890d02b2 0x594004813701da 0x41c08d81ae8067) (w 0x12635a856b00fa 0x9d467640a1918a 0x14370886a825f 0x4bc36086771166)) (q (w 0x1618e83d50a6a 0x4543d68c830c75 0x15ac2678597091e 0xd04460847f0966) (w 0x59419889fd0676 0x4bc178805c825f 0xcc050800511f6 0x97c004813701da))) (q (q (w 0x26da002c13701da 0x41c7fb8869013a 0x33ac34c86e11166 0x241448188bb0662) (w 0x40768137000a 0x22d2002c5690003 0x233401b80050092 0x77407740018002)) (q (w 0x5740f78018800b 0xec17f87c502c2 0x9e413f82db13da 0x23ac2e182d900c6) (w 0x1e7c40182d70fde 0x1d1c48982db13da 0x86c38b875c8013 0x25f43e285d68033))))) (q (q (q (q (w 0xce16d82ff0736 0x18c0a78a6f0011 0xde41081f68013 0xcf406a86b90eb5) (w 0x1c6c7a6870d0f5a 0x2241c08a6f0e2a 0xd04245848f011a 0x34467f814f0676)) (q (w 0x169a024c6c107ee 0x1761c0837f0522 0x9e40308f4d150d 0x18c403811904fe) (w 0x212429e8091093a 0x128c01b40618a7a 0x24406840378f32 0x28608d80e6813b))) (q (q (w 0x66443e834309b5 0x21941428607112a 0x21ea073ce37096e 0x1be400040ed8b76) (w 0x23ac0488e4a81df 0x9dc1928f9d1166 0xbfc22186b10e42 0x2014463412f8eda)) (q (w 0x1ac43918fbf02ae 0x4bc09bc76d05b6 0x24b420089128293 0x2fcc47d82d70fde) (w 0x22ca0a6c0ef027e 0x2d2c489415f9846 0xb5c3f788eb1252 0x40a485af029a)))) (q (q (q (w 0x14a42b841498b2a 0x28c402f8d0c829b 0xaa41d88550835f 0x6bc02c80a5085a) (w 0x5540a68593044e 0x7842d58c230cbe 0x14140e840a5827e 0x5744ce81eb002e)) (q (w 0x24425c8a7102c2 0xc042fb8009040e 0x2647582db13da 0x164c20482d1035d) (w 0x5541da814d11c2 0x16ac61181dd014a 0x15dc49680091166 0x40a4813f0ce2))) (q (q (w 0x5e07782ff0f8a 0xc94611881f07bd 0x24b400481271166 0x20fc00b8b670c2a) (w 0x4fc338857705ae 0x30a2004c00101de 0x245f986270fce 0xca004c0ef027e)) (q (w 0xbcc4634017890e 0x5840ae81ee8067 0x12e4538806305b2 0x170c00b80330122) (w 0x271416b87ef0f32 0x1d1416d89ed05be 0x23ac491892d1226 0x3bc00486710bee)))))) (q (q (q (q (q (w 0x12cc2438032814b 0x271416b879900c2 0x23ac496891305be 0x19c400480a511f6) (w 0x1d7c12e40098bee 0x22c40488287006e 0x22cc4748911124e 0x247c0f78a708067)) (q (w 0xb640b0815d050e 0x81c25c85c3100e 0xb6c4f685f70122 0x239a030c2d70fde) (w 0x342024c0610092 0xcc024890d1e32 0x4fc2fb80811166 0x1cda019c00901de))) (q (q (w 0x1c543aa8f4d00c6 0xe041bf811703d6 0x2e8c38586991ae2 0x239c461815903d2) (w 0xb7c4e282d70f32 0x10fc5948bee8093 0x4dc0b98c0a80c3 0x2d2c42484f900c2)) (q (w 0x4fc00085770b86 0x1f1416b88210fde 0x17dc077804905fe 0x5d4165805c80c3) (w 0x200445b878b0b8a 0x271416b879900c2 0x1862fb804905be 0x2e8c165805d0e15)))) (q (q (q (w 0x18445e89fd19d6 0x1e644e2892d0092 0x2401982d705be 0x46c15040098bee) (w 0x2446d403393fa 0x12610983748013 0x3e2c785875903a1 0x1dec005405d811a)) (q (w 0x110a030cb690046 0x164a02ec80700ba 0x11bc1da815503b2 0x1f5c0118c230b56) (w 0x40043ea40a585fe 0x85c1a0833b00ba 0x17ec3a6812680bb 0x464263805d0876))) (q (q (w 0xed461b86790a36 0x248c05288b300f2 0x12cc200847b0b2a 0x1e7c2bb85f70a7a) (w 0x20fc3f782db13da 0xc0417f87d705ae 0x2403088fb125a 0x244c00080ef027e)) (q (w 0x231c19880fc80bb 0x14f405088c680f3 0x4fc03c88fb05be 0x28401988bc8143) (w 0x24b402e807911f6 0xce00480ef027e 0x1760ee87a10015 0xe6c2af847b0d09))))) (q (q (q (q (w 0xc7407e85350b6a 0x11ec1568f3a80f3 0x23ec1d7853d1912 0x416d897d00f2) (w 0x236400480ef027e 0x15a401988b5119e 0x64c2fd40098066 0xb5c3cc81570706)) (q (w 0x400484ca8067 0x1e608b81908013 0x28601d84270679 0x400485ad025d) (w 0x14b426c8aae814b 0x3f62ad81290bc6 0x38dc00586cb1165 0x136429681070322))) (q (q (w 0x4be2f189fb1bee 0x4bc29a85e1161d 0x223c1a185ef04ee 0x1e6409f81e101fa) (w 0xbfc39082d7107e 0x38dc28388b281fb 0x39c459412f80fa 0x41c28c80051df2)) (q (w 0x1a04343812f0076 0x14d42f1847b096e 0xc4a073c2ff0f8a 0x23ac44782070332) (w 0x185407384eb0686 0x29407e88fb16ce 0x2409f892d1bea 0x13b2052c00101de)))) (q (q (q (w 0xbfc39081910272 0x63c6f5880281cf 0x29404088b30e8e 0xb6c3cc872113da) (w 0x3bc09f82d705fe 0x41c01d40a58ad2 0x405284ca81fb 0xda405e84c0814b)) (q (w 0x77402e832502a2 0x1845968b690046 0x37d456a8a7b027e 0x24252800101de) (w 0x15940f240bd814a 0x372097c5350ce2 0xec420d8573167a 0x4bc49640dd8046))) (q (q (w 0x129405e80dd05ae 0x37d40308ad514f6 0x294077813f16d2 0x1862b480010012) (w 0xb6c4f680ff10e9 0x2467f876d033a 0x4fc04088b31252 0x132c46d806101de)) (q (w 0xcc36c40618002 0x33b47df8ae70346 0x2417f86b10e42 0xa82040c76d00c2) (w 0x231c0cc85b50e3a 0x20603080090102 0x132a052c6d915cd 0x3b2040c0010102)))))))) (q (q (q (q (q (q (w 0x2f60ab8c2d170e 0x67438e84e110c5 0x2405e88930332 0xbfc39088b51192) (w 0x92a040c08100c2 0x16d438e830b13b6 0xed40ab85ce817b 0x106c47d8471114e)) (q (w 0x1db405e85650ab6 0x231c1658535094a 0x3bc6fa8ad514f6 0x18400480810002) (w 0x24b45c8888e817b 0x16d438e830b0eea 0x231c16580bd0332 0x37d456a8a7b0a6a))) (q (q (w 0x240778001094a 0x231a004c0610102 0xcc4496406180c2 0x23ec030811b0d32) (w 0x20409f800900de 0x236c00084cb01de 0x2609680928003 0x9aa030c3831021)) (q (w 0x1f4459806f841a 0x59435a88390c72 0x20616d87230596 0x5a205ec1890125) (w 0xed451c81bf1f8a 0x1f416f8aad07fa 0x45421b8d0a81bb 0x3b600885df0a02)))) (q (q (q (w 0x2d2c2e185451305 0x36c2097c4851092 0x11e402084090b8e 0x1f422b82511b32) (w 0x52618f8914826f 0x9ca037c27700dd 0x298c45982a90cbe 0x1c8435a8fb500fa)) (q (w 0x24b4475890705fe 0x566132890682a3 0x546489815111d6 0x2404c80d910e9) (w 0x542004c0930cbe 0x31dc12340998df2 0x9341bf8381008a 0x2f43a288c70e16))) (q (q (w 0x15ac27f807d11f6 0x1e644838b25204e 0x271417f872105ae 0x1be416d872305be) (w 0x244c000892d01b3 0x36447540998132 0xb5c3f78821025e 0x18f448e892d1252)) (q (w 0x26648980990002 0x24743c1800911d5 0x205c13c86608013 0x18c0488f4d100e) (w 0x3642f988ea81b3 0x101c43a84390812 0x22cc4b1859b1c0e 0x19c4049800d0012))))) (q (q (q (q (w 0x2a5448e89230bce 0x1f3c26a4009829e 0x44c27a871b0102 0x1a741bf8381037e) (w 0x9dc14c87f50d42 0xcc43858d710c3a 0x2446387450596 0x1e7c3bf8aad105a)) (q (w 0x248c16d85e705be 0x404c891d125a 0x2c7c60084ba8013 0x49401840818a6a) (w 0x23ac447809b0072 0x2040ef88490686 0xc6744892d0126 0x41c26185350a5d))) (q (q (w 0xa643508677024e 0xc446382cb0662 0x2d7443a81bf076a 0x179c74481ad0c9a) (w 0x247449689231252 0x20b455682d7107e 0x264000800905be 0x3ea420340099226)) (q (w 0x20ec35f836b0c86 0xdfc1c0871b103a 0x31a018c2df105a 0x17bc01881f503d6) (w 0x1c5a018c5e70d62 0x63c2038011008e 0xb341b6836b067a 0x1c6c0da883b0d7e)))) (q (q (q (w 0xbfc390837f0702 0x63a01cc2df105a 0x4242ce871700fe 0x1c5414a85790216) (w 0xa3c4c04081836a 0x2042cd89808133 0x223c1a185ef0132 0x1db41bf83810332)) (q (w 0x1c8416b87990ce2 0x11418b408185fe 0x229c725806104aa 0xd0c1a0888f0332) (w 0x20435884430676 0x24b431e82ff0e42 0xb3401e40998012 0x664453815702fe))) (q (q (w 0xcec1a18341111e 0xb6c39180810d62 0xf649680090132 0x37cc127823b0879) (w 0x185c19d83410732 0x2660ce886c8103 0x1c8403081b915cd 0xb3400c409b85fe)) (q (w 0x95411780450022 0x18458e8ae702fe 0xb6c39182ff0e42 0x204370898081b3) (w 0x247416b88210eda 0x229a040c63d1252 0x3644478875032a 0x1ac422183430526)))))) (q (q (q (q (q (w 0x24b4004863d0102 0x20601e89290002 0x73403180ff092d 0x1d5c7a6865b07ce) (w 0x1c546f9824f0f92 0xd041cc871b0e4e 0x27b416b88210662 0x6c491892905b6)) (q (w 0x8f206cc38106fe 0x1eb207fc4450cb6 0x3b0c64384fb07d2 0xdfc06c85ef0bb6) (w 0x2d7432682d7107e 0x2ab448e89230bce 0x3a3206cc92905be 0x33fc19d8341051a))) (q (q (w 0x36435884430e16 0x19345ae801b01fe 0x3a2404089230bce 0x2ab454a891d1252) (w 0xb7c0a787991042 0x242e9800105ae 0x2646d803d125a 0x1a6200dc1a30ffd)) (q (w 0x197c190403d8236 0x242658b248103 0x25ec50c83b281b3 0xa441468c6681ff) (w 0xdca085cc570116 0xb6c370807f1eda 0x1fc1454125867a 0x17bc037833280ff)))) (q (q (q (w 0x197c6ee8325057e 0x113a037c0930102 0x1045e64081864a 0x4dc6d8870f07c6) (w 0x1f422b8251009a 0x221423980fe8083 0x22fc436810d128e 0x11944594093820e)) (q (w 0x22cc05e806881ff 0x1be19e810700de 0x5c408a807f112d 0x5dc453806f11f6) (w 0x4403e80fb1226 0xb5c3cc89070d6a 0x1be19e82ff0e42 0x171c2798ba909ad))) (q (q (w 0x248c036817d0196 0x44475808b058e 0xbfc3f289070d6a 0x1ad406e8515067a) (w 0x247419e8107120e 0x364496806f1252 0x18c205ec0010012 0x5c408a84e900fe)) (q (w 0x1bc49480bd11f6 0x241c35a80110012 0xbfc39082d70f32 0x24b4000891d067a) (w 0x225c447406f81b2 0x44c08688a700fe 0x1e6403788c70066 0x1ad416b833d0022))))) (q (q (q (w 0x132c06c892d120e 0x13445940098012 0x1be04086b0809b 0x119c21a804b07b1) (w 0x2aa41d9404b9b42 0x2446d407f8abe 0x1f3c05f84d68013 0x22c06a84f30e32)) (q (w 0x23240d58c251962 0x1ad400888d30c0a 0xbfc3f288cd0ad6 0x196c21d823c8103) (w 0x2c9414040bd8f5a 0x14d448988eb10ea 0x189425f8267017f 0x1bcc2b781b081b3))) (w 0x9dc33185ef064a 0x189406c8b0d1706 0xd98012 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644890816),(1,220453289410566),(2,69823066965558152318287987),(3,85771571027990),(4,2031808),(7,105563585773582),(10,67707889642668919230226454),(11,118204010192913),(12,32038231518424478720802822),(13,8301737478828170010652),(14,1581239),(15,1121523315909451977),(16,136903090692231),(17,14698537099),(18,129204898619527),(20,9150454352606544199696),(21,14161666199),(22,7261719197535645616398669905223783),(24,896304860460459356844454322232),(25,4362526749),(26,70730646958599258543751206),(27,1020098864315165366544086081584),(28,36272017821514868999036968),(29,180238),(30,47833118343223),(32,2609500284231454004302695413803228981461377030),(36,1414189110893363245),(37,454634856566628982002629350537088959889414),(38,1053956124540198958),(39,981884784526180375),(40,75264524642104469267742834),(42,579425458335588876613177131142),(43,15906488491),(45,240187571662398902717920059420),(46,69822255308818908292628595),(48,4362420253),(49,5301985306),(50,616566683083258069028239982707),(51,9150593966942228054066),(52,13824811034),(53,4543774792309250173201555955736712),(54,1558374128562061404),(55,100609676509210),(57,72845898136035275971076235),(58,62129386946608),(59,827008931539970492153197092878),(60,157233853874183),(61,134704335593587),(63,7933054828629254676630),(64,70730462464186957368803392),(67,12322934004626561294353),(73,39050737862767529169879832186316840976),(75,579425761895389517356614410354),(76,1035951619890266128),(77,32038932530729727715246109),(78,62127709102127),(80,27448172566),(82,10552465451750324092957),(83,1950177400337350670),(84,34760417780098970413555718),(86,981868287690989591),(87,1085496716705276043),(88,70730204155676146331467823),(89,6369444173131509765318305196130326),(90,1581110),(91,1085496714558021798),(92,7121235909211913928726),(93,4381495708741934918596408827347078),(94,1010270297401720953201092100168),(95,1008926177862729872),(96,1941675),(98,9187564043223428407471),(99,517972787999858726),(101,1558304301049856079),(103,1008926175513477216),(104,62126769430542),(107,28110587807869520008265734),(108,40047760311273454853229184755560243265),(109,86446498002013718749347862),(111,8523364152535823220878),(112,9187514493733734596722),(113,36271944012010680889122864),(114,120410953375858),(115,123708882935830),(117,100617462112370),(118,7017998481112405523214114291376143),(119,136355214319808),(120,1785870),(122,123158255509600),(123,136905640812658),(126,1237006),(127,968387729405567022),(128,9187564034427402395801),(129,827016490278177945588622549056),(130,129208120270962),(133,4169319980766739947526),(143,25993897478173524536410118),(145,972895731106128019),(146,4169256924872452481039),(150,968374536943755379),(152,14631420078),(153,103367400765086945107173401),(154,12618090910408166268998),(156,1013423176392499215),(157,96768433111086),(158,134704402956403),(159,15705333875),(160,12415672368),(161,14697291827),(162,10552573555734373138534),(163,11437526309087280939033),(164,50183103494211076475845067053226909740),(165,74961296707196870690463759),(166,7933050320630171615347),(167,3408064),(172,1117012566569918543),(173,15235178610),(175,1040455772025577518),(177,157236270325771),(179,4243215061047036272719),(181,157235464552465),(182,16443531378),(183,123709286916303),(184,157244793749591),(186,175926222979120),(187,6510305309),(188,62566154353093210528210958),(189,8855301942176215851022),(190,128657490829387),(192,995415378846400626),(193,684626314036174864),(197,594279228978066643760893263987),(198,1080969474155085871),(199,19193348110),(200,19193315342),(213,981897981350510656),(215,70730683757549201948721294),(218,222104838832168),(225,31131758528153741401669642),(228,360331405865205774),(229,127005874307098),(231,2454456319081410992220804017700870),(234,284758248927457437630618517530),(235,69521204589650608743833750),(237,1053947870216314923),(241,1080977167783157775),(243,463918595677175822),(248,891425031574052344718489616454),(252,1013423176124317712),(253,9187577559523090161840),(254,9187564043223495475315),(255,8892371076209278574706),(256,833264898855452814),(257,594277110922479703185546731548),(258,1058472921126330575),(259,127005874577434),(260,9187564043225575891120),(261,128102769434758),(272,12618036865563303231567),(274,117112149532786),(277,9187564045425673248975),(281,616566985978696676300192800902),(282,118211661160562),(284,284759156212289103443089768486),(287,136905641074802),(288,100617327632498),(289,517972786523054127),(290,105565801316529),(292,1121528813870252205),(294,1414193508604264474),(295,1657386792259289136),(297,1040432129304018990),(301,292764765326065678),(305,8523328107789710794843),(307,1121523865061326963),(310,129362183934707522983092250),(311,9187564043225978699891),(317,6510313560),(324,508963386433069073),(330,33851841631294956146851856),(333,98967926202513),(334,132503030833198),(335,69822218379255779466608688),(341,7505070978810781986962331767668786),(342,1040445326731444279),(344,1288149349859450902),(346,1085494517749325969),(349,10552519508139992268847),(350,72542301482442081034174579),(353,9187564043225643262066),(355,1925234),(356,9187564043226247241842),(359,34456378341592113434738703),(361,53332421500953),(362,8597218666330316988586),(363,413),(364,53331616178190),(365,432),(366,1044962120432017454),(367,420),(374,86441553797220403417120786),(375,12953264144),(378,1121528812326428718),(379,1612416770911297606),(381,416),(383,428),(385,503677388429974213412066372579163946541100),(386,1918673076490464280582),(397,1053933581800390702),(398,127008090284239),(401,1080969475833340048),(404,424),(409,3355787290),(412,175926222954521),(414,213014),(415,4543735149210637131021613456228377),(418,9187564043225978830963),(419,616566985831266862540575596744),(421,8634044614227690414194),(422,100617461899411),(424,8080642292017880490119),(425,616562149795892952656491282576),(426,8855301932278665314322),(429,136903225057395),(434,8006751720835441393832),(435,1292577078822617135),(451,9187460451637516640371),(454,69519986919880963575038067),(455,1121520014421336178),(456,1121523315238363340),(457,824250001341431923),(458,83020845875255),(461,6510280784),(463,792356585627828941553341571132),(464,972895730905170071),(465,119860593033238),(466,1121523865396904051),(467,517972787932479526),(469,927847086824210493),(475,12765664871794137030735),(477,58827899002906),(480,1013428677844263113),(481,6510313552),(484,1121523313761656947),(485,2069045965934911787590733629865994),(487,113809185431598),(489,69521019978094682364231795),(493,1040455773166362759),(494,119858981683227),(502,130875075275209289555632142),(504,132503030603822),(505,4026941466),(506,9187564043225575850098),(508,86445797025779051504599087),(509,702645112874147868),(510,968387732626915470),(511,1121528813870309583),(513,123323420545417065324355613),(515,58830449360938),(517,1441187618913443865),(529,1121528812863561843),(530,75264487699076176057335889),(532,1785878),(533,8892389088408227872910),(535,8633864432300853706774),(536,117276946628804866067521574),(544,58827899027503),(545,4362567728),(547,1121523315909517519),(548,8633864432304880279574),(549,123708010586135),(550,1950089428668399638),(551,101167351169050),(552,8302030241398298624139),(553,1612345298024603689),(554,517972787932512298),(556,1121528813870227632),(559,26391433527334),(560,1360118426701742121),(561,1062181873441894232894583963671),(562,968387731083411591),(565,9187564045424532250829),(569,968391028141899890),(575,53332488708183),(582,1441187618644942865),(588,463901001410535438),(591,50180425807610790001522565350305423402),(592,1121528814205788361),(595,15975668589031089176598),(597,8634112154473641828406),(598,9187491979584224264337),(600,75264524637605817912795250),(604,5301985302),(606,13024441748165763801148),(607,1008923428546789520),(610,1040455223410811022),(612,71032915271017248731816070),(613,1794162),(615,53332421484570),(616,4026875930),(622,75264192533156598530596979),(623,292764765258956817),(624,5301780497),(626,63225945579546),(627,224851805790218),(629,66527433523256),(635,828762948495548531),(640,1558308699096408138),(646,1121528812863619241),(647,35737886384145),(649,30829305680793252013359110),(654,123159932829723),(655,75264487744117670493724786),(656,2332739577028079424304435416940550),(657,8855473096551423549528),(658,8265006119719325524032),(659,69520318695538267999698986),(665,72844274655902706757886055),(675,1837521980254421017),(678,8486475169637500330190),(679,36271058496239748084465688),(680,1085497266796888209),(683,53332220174353),(687,119311441690777),(691,5050916749138885196864423306862706),(692,1499200),(693,745494),(695,136903761952921),(701,554663031953045542353463107662),(704,86446498002053856360063040),(705,1008926175513509942),(706,1558295504352788506),(707,569518312461471699435135221875),(710,463901001343385614),(717,4362461201),(718,96716463844080291867205638),(720,1035951616198672408),(723,6287799533827022899667315317899304),(724,4206335084793312657414),(727,121510733349021),(728,7674777839166848057366),(729,10552573551335520911386),(731,1013415479005937688),(732,1121528812863414441),(734,1044962122311065646),(735,61484056442545548688442607980019204146),(736,9187564043225643245683),(739,6107512851),(740,33538863194137),(742,1288077327485755417),(744,264948488289701302296366997514),(748,6107553839),(750,1950094376000937998),(757,9187523502031762809013),(759,4362534960),(762,134704335847539),(764,14026547288),(765,175926222979101),(770,119859652853787),(773,544759813427500077683198574707),(781,120408805597319),(782,13208413748962376736809),(784,36271648864101102147436584),(785,34456636605016344623243279),(793,8486488680436113793171),(794,584378731421040985658298343599),(796,63225609928730),(803,463919145969901590),(807,1441214007528095791),(809,29319734988387194905903110),(819,75264524655616365983866994),(821,113812741693455),(822,14831853656),(823,8855495627750747005067),(829,9187564043223428407410),(830,1855545175393804336),(831,1121523862913581171),(833,1396179112242372646),(838,9187491979034602627275),(841,1040451923734741107),(842,72845455409661261185933454),(844,35737886449686),(849,9187564043226246914162),(850,63779392602162),(851,574474001590606476478321647761),(852,9187564043224032452788),(853,16443400371),(855,9187496482082192269426),(856,4362567736),(857,58827227914266),(858,745486),(861,68007870315544916653367320),(862,1085468127255666827),(863,112443752355270242096021554),(864,62126769504303),(865,824254949143666803),(866,72846267147486191104483442),(867,481935193277063238),(868,1121515066619011186),(871,100955858448327420332859409),(874,1630427866859126831),(876,927841588460568591),(878,136903627563161),(880,62126769504273),(882,517973337956999210),(883,72846414743941932758958219),(890,126451555590243),(894,7261682063566002567025611843829807),(895,517972784711065626),(899,8302030246898272804978),(900,11806956639300933394492),(902,213856219643910),(903,8486466158039661658246),(904,216055242899462),(906,213308745809960),(907,222652312666118),(908,224851335921670),(911,75264524664630714949877933),(912,3514655),(913,3547451),(917,360331405865205777),(920,68010047283621420145508496),(921,932341891634405515),(923,767611684168065468537604784168),(924,1288153201438744630),(926,3383583),(929,119858981683214),(931,13824811023),(935,61479228978963046655537759659170873384),(945,9187564043225642967215),(948,75264524642109967228846195),(950,12886179901),(952,14757908699015465558034),(956,10201260055),(959,3547447),(968,13208332681418425950255),(975,3547457),(981,72544072590571531473723507),(982,224306009833544),(983,157236001693722),(985,927827844632526872),(986,864735114222420015),(990,3383631),(991,157233317101585),(993,3481935),(994,3514703),(1003,3514711),(1005,9187564032779745624237),(1006,1121514516997619865),(1007,8855491060922825105507),(1008,3579082731498519478337),(1009,15235506291),(1010,3514715),(1011,8560329705974331482318),(1014,29319661214939292209692690),(1017,1053939081573400711),(1018,1396163716999209010),(1020,175934276116528),(1021,8195009592078595304595239553302568),(1027,864726865804648462),(1032,4026875933),(1041,3481969),(1042,4169401058206027399182),(1046,3449203),(1060,62128917250127),(1062,9187559539076192723097),(1099,10537345040),(1108,819750799357165583),(1164,8855202846491604951089),(1176,113813011112078),(1178,1360149213027319825),(1186,19193880598),(1187,1058459725644046478),(1194,126458467762203),(1201,15703859243),(1203,75264524655623515695136942),(1204,3481959),(1212,72846340956976084891861126),(1214,3547423),(1219,11142297321521979711530),(1225,4746628607068213612759861215674510),(1228,1585329197751664657),(1229,19193880590),(1230,1360145914559586318),(1234,1013423728900579470),(1237,1058442131310518414),(1243,1040449725315334286),(1245,1044962122311065775),(1246,1121523864993988761),(1249,3579082725450198679581),(1250,3449143),(1251,968375087236817043),(1253,972895731307700371),(1254,3416379),(1256,1040449725382910154),(1266,4243161012903637884942),(1270,3547439),(1274,1040432131183337622),(1276,1121530462063755417),(1277,986407080079843475),(1281,213310893555784),(1282,1085473625686343855),(1286,3416411),(1290,136904835915888),(1297,360331405596770321),(1298,1085497266461343889),(1300,96768768434215),(1304,1040432130981970062),(1312,1504246261309030447),(1314,9150670557827942449320),(1317,126454307012635),(1328,8486484158686758821927),(1329,9664323599),(1331,8892384600201830457510),(1333,2029371555880986820614),(1334,1918659564040838266886),(1336,1360145914492403726),(1341,1085491220020134095),(1344,1035934027704221720),(1346,132505379938511),(1350,981890832175677464),(1351,103915594293390),(1354,3416427),(1357,13355960682153647882282),(1361,129205501902912),(1366,3449191),(1367,132506252378321),(1371,131956025983003),(1380,136904298930380),(1384,8855486620552029077654),(1387,8634112159971199967296),(1389,9187577558973267247304),(1395,19193372686),(1399,157236001456153),(1402,119860592492571),(1409,1121520016703504534),(1410,252231819058135054),(1411,8855450584058294812829),(1414,1121528813870252208),(1416,1085496168627806416),(1418,1288149354020200470),(1422,19193372694),(1424,1040449725517127830),(1426,1785883),(1444,8486475169637500305608),(1445,1585329197751697487),(1448,1121520017039089872),(1451,8486488679886492393677),(1452,130307229155533),(1458,1121523315976364201),(1462,1121530463808970968),(1466,1080992019110232231),(1470,1121530461929537689),(1471,1837521980254511180),(1475,157235464585233),(1486,1842129483595890698),(1494,117657945956491),(1499,986402681496641678),(1514,1666466560019808338),(1515,8523382168583599734931),(1517,75264118786712700137881800),(1521,75264524642109967228846280),(1526,4132561606655254822952),(1527,1504253408134668358),(1531,1121523315976626377),(1539,127558852821063),(1541,3431499767861029175324),(1545,1630361895557636173),(1546,886437913989574825051809439842),(1550,9187564045425672847533),(1553,1040455772025577647),(1555,157244793782286),(1556,1085496168560591049),(1557,1666466566462398514),(1562,1121523315238314134),(1563,1540294300318351379),(1564,1121528814004502732),(1565,136903762043084),(1566,1121523315976560841),(1567,1040450275608289415),(1576,1121523865061171353),(1579,43435071823920),(1580,1612416766616059942),(1586,75264229494205337832972438),(1587,19647073908766206983225350),(1589,1085496168560664777),(1591,1121530462130856089),(1597,1121515068766748853),(1602,25995004526041467670028294),(1603,1842034374364004401),(1604,157236001693710),(1607,127006881923177),(1614,9187564044874642219212),(1619,113812742193227),(1625,544759813907237043329574289551),(1631,1121523315305160857),(1632,100067437764751),(1636,576949579437753854169768378502),(1637,1085463728873414795),(1656,968387729405624455),(1657,27447746566),(1659,98967926169768),(1660,1013428677374443677),(1663,62126769537071),(1664,1085463728873414798),(1672,9187564045425740357849),(1673,1085463728604979342),(1679,1049465169229701254),(1681,67707852753721205614714937),(1688,113811198722191),(1690,1396179110161997846),(1695,157244793782294),(1701,157235464757270),(1710,1040455773166624934),(1711,1612398074918617126),(1719,3506368),(1720,1396179110161997862),(1723,1044962121573064870),(1728,127008760782983),(1731,1085496166949920910),(1732,1121528813870399654),(1740,8634058125027579117706),(1742,113259361722383),(1744,12322888959833724805134),(1747,113260167282715),(1748,131951865233435),(1750,391843957598208014),(1753,927847080649941007),(1762,123159933321309),(1763,75264524637605818181296335),(1787,1085491220020134100),(1790,132505379938449),(1795,1630362445917470767),(1796,1121523315976298665),(1798,119860391796882),(1799,11142315362309238030383),(1804,118761685573767),(1814,8597218685024632193230),(1819,1085491219280551951),(1820,128104850071694),(1821,1008889885857865751),(1823,1121528814071316649),(1825,157236001480729),(1832,13208386729564038815782),(1843,13208337187767973437478),(1844,96768767614991),(1845,113813212414094),(1847,126457662332999),(1850,12322933991431280402446),(1855,4746653365566915461945481910894726),(1864,1121530463808970936),(1870,1121523862846480534),(1871,1121523865665069209),(1875,7600851288121161212048),(1878,1121523865665241272),(1884,1053942371987087403),(1888,8633900484195738050732),(1900,1040432681274720431),(1901,114363102224523),(1906,136901614297260),(1907,15705260147),(1909,14631010331),(1916,1504246261309030414),(1923,1085495067438088337),(1930,1819518574713471015),(1933,1080969473349263407),(1937,13577312602188029632529),(1941,1121528813467541680),(1945,828762948831068275),(1958,26105569286),(1959,1121530462734844057),(1962,1085497267669303441),(1969,8486515704233438339277),(1971,792729753094307879),(1974,213858702778378),(1978,1013430876934668495),(1985,11437526291494759424041),(1986,767614100285683728870908674075),(1987,234211372563652614),(1988,1360184397399408654),(1989,222654258888719),(1992,1085495068646301872),(2017,96768164479022),(2018,3288653839),(2029,1008892638462214160),(2033,824254950418817166),(2042,1121528813870317752),(2043,981902378725490711),(2054,1121498023584923801),(2058,13651108582384393183287),(2061,1008912429671514140),(2067,19194920974),(2071,1080992560945946667),(2076,85771570864144),(2084,136354072559643),(2088,981890832175677456),(2089,10552465437457210073166),(2102,927847636646879247),(2112,8117414155483744403483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2386616 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37658682a90261 0x1aa40aa80c30309 0xbe4288833d1a7e 0x14b47fa8b6d020e) (w 0xbfc39085530b82 0x241ad826f1bfa 0x1a6c26689068187 0xb7c4168b6d0d6e)) (q (w 0x10a41cd8e3a81f7 0x179407d85350ade 0x12bc06188fb0fce 0x189406c80dd08f6) (w 0x142061cee70012 0xd7437640518a1a 0x5b45f140d981ee 0x3640de83631d22))) (q (q (w 0x30a402881b10ac2 0x2416386250492 0xaec367887481b3 0x22cc3cc873d0f7a) (w 0xfd413b876302ea 0x1f9a06ecff5064a 0x18945b680dd02da 0x2406180d908f6)) (q (w 0x50437640bf817e 0xad413b81bd01ee 0x30c3128249161a 0x22ca06cc0bf0012) (w 0x159c18086a70162 0x12d416185530192 0xb1c05f80d91bfa 0x17dc00486250186)))) (q (q (q (w 0x1ad4008810a8163 0x1fac16c85a4817f 0x36614881748187 0x33cc273808f0321) (w 0x2c9410340dd82c2 0x2fc19e40fb91d6 0x23ac48388c7164a 0x2c605880fb1252)) (q (w 0x1e205fc32d01b1 0xd3c4e34079811e 0x3b9c215858701b3 0x2a436188fb1fc6) (w 0x1f4531808f1166 0x15ac35a8063020e 0x240b288eb123a 0xc3b883328153))) (q (q (w 0x9c42e3837f041a 0xb1c154817d00de 0x1f40458a631166 0x15ac35a80690022) (w 0x2a40b2830111d6 0x6c2054c9070162 0xf941f040fb8156 0x4432985310a9e)) (q (w 0x58c29a8597020e 0xf0c2b586b5099e 0xbfc24287210736 0x1454366812d1252) (w 0x23ac2ec88b302ca 0x49e05480090162 0x2dfc29183bd0269 0x4408a87190f5a))))) (q (q (q (q (w 0x1ad42678597008e 0x59423f85010ad6 0x23ec17f87d70fca 0x241c05480b1024e) (w 0x15ac2318848808f 0x1664494848505fe 0x11c163412788fe 0x1c8432982ec808f)) (q (w 0xbfc2b588490b8e 0x7242cc808b011e 0x5f449484850fc2 0x23ac180851502ca) (w 0x23ec09388ea825f 0x11e0548047025e 0x2a64d58fe30379 0x11e4898047120d))) (q (q (w 0xc2413b820d1ecd 0xb2c0ea8c57049a 0x1a446388eb1166 0x271435a816500fa) (w 0x241c16d872305be 0x49e16380470c7a 0x23ac03681630ba1 0x1c843f28923118e)) (q (w 0x1b648382ff0ad6 0x226a093c047024e 0x1ad401980851fb6 0x238447e88bd019e) (w 0xd12023c047024e 0x14b2067c26f0aba 0x11640fd8c3b0bea 0x49c13b85dc824f)))) (q (q (q (w 0x92423d8a410f8e 0x17ac33f81bd062a 0x26ec4598b651b12 0x189409f860d076a) (w 0x4c637c8046825f 0x26ec4598091025d 0x4be31286f9027e 0x11c09787e30ed1)) (q (w 0x12f2097c8eb0012 0x16542d78b4b0eda 0x93c2ee8828826b 0x1f1a09bc091050e) (w 0x209477c8535014e 0x6bc4c940a7890a 0x4d4053807d1462 0x308c1da814d142a))) (q (q (w 0x24315813f03ba 0x4d650a8008814f 0x22cc09a8485026d 0x4c40238615014e) (w 0x1f1c6038a40814f 0x24a424282870bba 0x4fc4dd88b30122 0x29e0978131014e)) (q (w 0x248c206843f0c89 0x14dc29d836f1816 0x24a442487091696 0xb5c3f787990aee) (w 0x4c447d820702ae 0x11c053814f152a 0x11c26588eb025e 0xaa40608550814f)))))) (q (q (q (q (q (w 0x4be436800b1996 0x9ec29a84231691 0x2d22098c5950b12 0x4ba09ac4d90aa6) (w 0x108a07dc13501f6 0x3ec004412f8aba 0x1854063892281f7 0x11ec03981bd1d3a)) (q (w 0x74c21085350736 0xe4c0058531037e 0x1be4096803b020e 0x37f4154806a80e7) (w 0x1af401f887500d7 0x5c039807d0016 0x1b7409883e101f6 0x4d41d98633025a))) (q (q (w 0x2402380a7025e 0x342ce811e80e7 0x41c13f8279071a 0x201c3cc816102ba) (w 0x24416b80630972 0x145431980731166 0x1ce02380a70602 0x182a063cb7f04f5)) (q (w 0x12c1d38409037e 0x165448e83bf03ce 0x4640aa8cf3018e 0xec0c78107022a) (w 0x1f14390857705b2 0x30dc38c404b85fe 0xf0c23e845d018e 0x22c04782ff0fae)))) (q (q (q (w 0x3ee5bf8166818f 0xefc5f78c370e32 0x23c04580c7123a 0xbfc3eb87c50096) (w 0x29c023807311f6 0x1ce1ab84f68097 0x245464386210179 0x221437c83390a96)) (q (w 0x13e4148828d00ca 0x148c01b8b4b0a6a 0x1e6431986cd122e 0xde16b88210fde) (w 0x41c494848500ed 0x1de17f87c50076 0xb5c3f78b4b1251 0x194c0508546817b))) (q (q (w 0x248c2f38c13111e 0x24a4424853500ca 0x23c04586f9017a 0x53c54a863300ee) (w 0x11c053804b006e 0x33cc07d40378012 0xb6401d818f0232 0x16a032c2ff0e42)) (q (w 0xd5407d817308fa 0xbfc3eb83bf186e 0x1214201805a80ef 0xefc16b87ef00ee) (w 0x194047808b0e32 0xbfc3eb83bf186e 0x12c01b88fb123a 0xde05380470aee))))) (q (q (q (q (w 0x63c08787b31b4d 0x219417f87210076 0xdc475404b8b36 0x16e3a380d0806f) (w 0x244c02380370995 0x49c1928394806f 0x21d415481fd0412 0x19646388eb002e)) (q (w 0x19437c813f12cd 0x352c05940658012 0x23ac31e811b18ae 0x1c8c3b4813f118e) (w 0xb7c16d8721138a 0x2403288fb05fe 0x1fd40ae87ec80cb 0xb2c08d87af0d06))) (q (q (w 0xb7c4e282ff0e42 0xc4109830280ef 0x2ab448e86e50bce 0x196449182df105a) (w 0x231c43a82a90aa2 0x28633886cd0df2 0x248c10b858d1239 0x2844598091118e)) (q (w 0x4bc09a86f9002e 0x1dc46340a191d6 0x2a5405088fb11d6 0x11c0048065029e) (w 0x33cc0c74065806e 0xbfc39080790216 0x2341c08c6680ef 0x1bfc0688cff02c2)))) (q (q (q (w 0x28616b8799017e 0x2d2456d84c317a9 0x2ce2188d70814f 0x42c03b84f90185) (w 0xb5c3f788491696 0xbfc39080790066 0x2f601b88c680ef 0x1de2bb80771251)) (q (w 0x23ac0238065017a 0x23ac03b88c680cb 0x2f6265804680ef 0x112c69f40c380ca) (w 0x31e17f8721033e 0x31c07dc739116d 0x31e00e82ff0e42 0x144a085c19f1dd5))) (q (q (w 0x22c0ae811983da 0xec19e8d35061e 0xb2c2fb844b01ce 0x1c8403c82df138a) (w 0x67c6d3411f85fe 0x47e08f844b067a 0x22dc17f87210e71 0x31c265801d023e)) (q (w 0x25148288d3e818f 0xbfc39083a30156 0x13c00b82ee823f 0x130c06588fd024f) (w 0xbfc3f2801d0a5a 0x158444740cb820e 0x4c406588ea8263 0x47c163810d1246))))))) (q (q (q (q (q (q (w 0x46c08f40cb818e 0x244a065c0cb11f6 0x23ac09bc01d02b2 0x1b62065c0cb018e) (w 0xb4c35a88790342 0x50645e88bb116e 0x32e063801d0196 0x1adc3778361111d)) (q (w 0x4c429684c30d3e 0x43408382df105a 0x46c47d814d8596 0x73a08fc0cb023e) (w 0x412457a815d0026 0xec19e8b15061e 0xb7c4e282ff0e42 0x1bfc39b41518596))) (q (q (w 0xe240d9832b0ff6 0x4dc47488e102ee 0x1c4438b87930eae 0x139411880451eda) (w 0xe5c0b286b50c72 0xb7c41689c50bee 0x4de08b81130596 0x4dc47e812711bd)) (q (w 0x740a8811b11f6 0x47c06580c70bee 0x32c00e81408197 0x31c48940cb818e) (w 0x9c41528a62823f 0x18e40c7820d00fa 0x49e45982ff0e42 0x280c09bc6b91259)))) (q (q (q (w 0x1a7c77c8f4d0902 0x14b429884c3076a 0xb7c41682ff0f8a 0x1eb409b869e8283) (w 0x9ec2408cf301ae 0xb640a085350736 0x41c0938161030e 0xb7c41682cb022e)) (q (w 0x2d2c27c85a481af 0x70411b82971092 0x10642208a71133a 0x1eec3f5876b0796) (w 0x2b9c6798f4d02c2 0x49e048806305b2 0x1fbc39089ed01ae 0xb5c17f82db002e))) (q (q (w 0x15dc2fb83970596 0x23ec08b81130236 0x35e065811f0236 0x6fc13981cf0051) (w 0x23c0ae88b3061e 0x12e44e2807d010a 0xb2c16f803b067a 0x132c47580d70bee)) (q (w 0x30ac29640298196 0x23e1b0856113f2 0x2ea06bc8830596 0x15844fc852d00f6) (w 0x4fc1ed888f06c2 0x1ee61a86f90792 0xb2c03d81271165 0x1fbc2bb85f7072e))))) (q (q (q (q (w 0x1e416d89ed05ae 0x23ec00b82ff0e42 0x44c08688fb01ae 0x32c06381070236) (w 0x1ee01482df105a 0x34d40ae8119061d 0x12e404580bb8596 0x1e403d803b067a)) (q (w 0x271417f87210bee 0x23c43e407985be 0x41c08d810d11f6 0x41b405d407b8596) (w 0xc3c0218da70026 0xb2c03d803b067a 0xb7c4e2882d00f2 0x32c26580290bee))) (q (q (w 0x65c0274029816a 0x26dc03e801d0d6a 0xbfc3908c27020e 0x23ec08389b700fa) (w 0x1a4a03cc0290236 0x8c5eb800b004e 0x23ec1ea89b700f2 0x9e01481070236)) (q (w 0x14d423b85f90a39 0x1e618e83d5098a 0xcf428e853d0029 0x412403c810b11f6) (w 0xa401d833d00fa 0x17e4489407b804e 0x1f426284770117 0xc7429a83d50076)))) (q (q (q (w 0xec335839a811f 0x23e0478028818f 0x32e01186f90891 0xa2063c2ad018d) (w 0x35e013807b0196 0xb2c0ab901b00cd 0x6940a54067803a 0x269443a4119834e)) (q (w 0x20c0338119055a 0xa401d833d00fa 0x35c4598027011e 0xb9c3c2834880cf) (w 0x85c22084611f16 0x14fc1658d3502ba 0x248c06388fb0a7a 0xcf44e289ed0df2))) (q (q (w 0xe5c16f82db0076 0x9c03d808f0052 0x19e03380d71166 0x158403e899b009d) (w 0x46c47d831d136e 0x19f45bf407b820e 0x33cc4818257011f 0xc940098ff50176)) (q (w 0x147429a8d350d06 0x23ec0cf857b002a 0x34fc03e804300f2 0x7403d803b067a) (w 0xb5c01484570bee 0xb7c4e282ff0e42 0x154c06f401580ce 0x112445940d7863a)))))) (q (q (q (q (q (w 0x8c0cf81a7000e 0xa401380150df2 0x9c065801481bf 0x1e041a440cb8052) (w 0x11040f682e70e1a 0xb2c69a815d0d06 0x14fc06588b3011a 0x37c4918913018e)) (q (w 0x4fc61e80d711f6 0xcf403e80430df2 0x271400a80270076 0xe5c03386cd05be) (w 0x2df200ac0b50052 0x542654027847e 0xa429e80c68087 0x13aa033c0b50236))) (q (q (w 0xcdc15681bf191e 0x6644408543028e 0xb7c19e89c51dd6 0x15ac482806711fa) (w 0x23ec08d80430052 0x1b544594067816a 0x16400584651b02 0x248c4e882350812)) (q (w 0xb1c23d89b71642 0x31c1cd8a95020e 0x14d405a801505f6 0x560148067063a) (w 0x1f42ad86b511f9 0x41c08689b7111e 0x1f403c4059863a 0x5402c803b067a)))) (q (q (q (w 0xa40218067016a 0x14fc0b28a8c802b 0x3bac0cf851d018e 0xa447d811b067a) (w 0x1ea02cc043016a 0x1f417f803b0e42 0x10c1ea83911cd6 0x5402c801d016a)) (q (w 0x65c77540158052 0x10e2b08c508053 0x1bfc7c281c71239 0x85c46380598596) (w 0xb6c4f682df138a 0x1e638b879480cf 0x248c00a801d00cd 0xa0c13e8a6a80cf))) (q (q (w 0x22cc03384ca818f 0x1acc31183ba8197 0xf7445d87430ad6 0x22cc0338923003a) (w 0x31c22f40678196 0xc1c0448929042e 0xcf4359818f022e 0x19c17f8721164a)) (q (w 0x19e06588b31246 0x354175861914d9 0xddc350869d0b7e 0x1c8c16f882d155a) (w 0x292a065c10705b6 0x135206ac0151502 0x37e350869d09ea 0x33cc3e780d50bce))))) (q (q (q (q (w 0x35608d8117021a 0x5740b282df105a 0x84c37241198596 0x179c34e8f150cba) (w 0xc3c00987170176 0x94408c803b1a6a 0x58416f882d138a 0x132c49482cb02ba)) (q (w 0x2c9405a80671246 0x1f3437a80de80cf 0xb2c31c82190006 0xb7c41685770996) (w 0x4c430e892c8007 0x3db417580cb0e2a 0x179c11882190d3a 0x2ab427282cb0c72))) (q (q (w 0x43408b82df105a 0x65c45340cb867a 0x244c483888f02ee 0x45c001833d021a) (w 0x19c3d7833d0226 0x2d417f87211246 0x10e420a4003802a 0x46637c800280cf)) (q (w 0x8c400c411f964a 0x139431c8113008a 0x63c46380198022 0x94419e82ff0e42) (w 0x47c001801d0c7a 0x13a022c003058e 0xa2418788690342 0x5944aa8ab714c2)))) (q (q (q (w 0xb7c4e288b3003a 0x1c5208fc2cb002a 0x5dc1c441279f06 0xc1209bc9050263) (w 0xb9c0a681371f06 0x9643868d710f26 0x45c04488fb041e 0x1ebc27286390226)) (q (w 0x46408f833d031e 0x1c8445983970596 0x11416f89c505fe 0xdc406389868233) (w 0x412430a8042818f 0x3e1c2f6832b0bfe 0x83c14187fd0612 0x163424c8cf306e2))) (q (q (w 0x61c08b8ff7009e 0x255416f8aad138a 0x59400e801514c2 0xc3c04680c68087) (w 0x2adc53080430076 0x740b2816112aa 0xb6c4f682df138a 0x71c6af4043802a)) (q (w 0x16a4034809307fa 0x45c03e808911f6 0x63c3d781070226 0x132c02187bf067a) (w 0xc31e801d0232 0x2ab417f87211166 0xe00a804505be 0x243414480f510d5)))))))) (q (q (q (q (q (q (q (w 0xc00a88b31212 0x352001c0b5008a 0x10e0ae81650596 0x10c2178a29061d) (w 0xa9c16f89c5105a 0xc49180438596 0x1a61068332808b 0x1c840c7807d04e2)) (q (w 0xa9c165804504da 0x3742a340458006 0x22dc36c82d90aae 0x24e17f872110c2) (w 0xdc43728067080d 0x139c3dd87cf01be 0x59416f882d021e 0x101a033c15d02c2))) (q (q (w 0x154106802f194e 0xec03e827104e6 0x24c22b802300ce 0xf74448819710f2) (w 0x12ac45f82a702ae 0x3212017c015003a 0x13bc21c83eb0a32 0x101c1d38e510736)) (q (w 0x6fc23d8a850dca 0x9c41398695041a 0x2e1c03e80110db2 0x2ab4017833d031e) (w 0x218417f82df0e42 0x7402288bf0956 0xc1538923002a 0x132c014804e805f)))) (q (q (q (w 0x1b9c1144029803a 0xc341928a05151e 0x1f41388273037e 0xa9c16f89c50076) (w 0xbc0b28029002a 0x1ba4522402f8006 0x347c71c8a051c32 0x304268868b06fa)) (q (w 0x1f41388273041a 0x1c8408d818f11f6 0xa9c00e82ff067a 0xc0178045802a) (w 0x1a4680402f816a 0x9b4390818f00fa 0x10e15382cb0086 0x1f468985331a01))) (q (q (w 0x1c840cd889115ce 0x7402188bf05fe 0x2292021c2a7002a 0x2a3c1fd87f30466) (w 0xc94502819b0342 0x344c68081bf061a 0xb7c01d89c500fa 0x55c0b28029054e)) (q (w 0x132c2c14029808a 0x10c014819b003a 0xa64918003005e 0xb7c4e2821700b1) (w 0xbe00a82db13da 0x61c265858d11fd 0x10c26582b08087 0xbfc390821702ca))))) (q (q (q (q (w 0x116459802f002a 0x11cc1da8c5912f1 0x216c1fe8cf104ee 0x43447d807d08be) (w 0xc1c4368865020e 0x1efc19e87af031e 0x85c02286b300c6 0xb7c55682ff0e42)) (q (w 0x116459802f002a 0x1c846a584cb15e9 0xbc0b2804305fe 0x16c2027c015042e) (w 0x13c2548a250cb2 0x5410b81650086 0xff2021c2b7005e 0x23fc46f8601076a))) (q (q (w 0x8dc14b81f50262 0x117c265876b0f26 0x23ec03e80891eda 0x63c1608307020e) (w 0x18c1dd833d0f5e 0x11405580430d66 0xb7c3908aad005e 0x54338839705fe)) (q (w 0xbe05a88b3042e 0x34c17182cf031d 0x1acc1dd833d0e42 0xa4017404385fe) (w 0xc3a014c0031246 0xb7c4e2803b1cd2 0xa437c8b24805f 0x1c8400c818e808b)))) (q (q (q (w 0xa431e80b904da 0x11400182a704a2 0x744638029058e 0x13e279827a808b) (w 0xba435284d509e2 0x35c410781f3036a 0x17a40e3858d0932 0x1c5c3fe87cf01be)) (q (w 0xb2c08b818719e6 0x27140ae816102ca 0x298202ac2df105a 0x166459830f0df2) (w 0x271402c811b00a9 0x22cc31e816505be 0x49c43940558596 0xc9417383a9056e))) (q (q (w 0x63c7b682591ae2 0x854107837d0f7e 0x18e42728721138a 0x53416582ff05be) (w 0xc459811b11f6 0x54014804500aa 0x7402a833d003a 0xb1c00a80450052)) (q (w 0x244c00e88c70052 0x157c1d0807e8007 0xa014c3b3079a 0x7446380458896) (w 0xcf4085800280ab 0x16637c805580aa 0x19e44881a70149 0x67c44a816b10b9)))))) (q (q (q (q (q (w 0x1c84165802f054a 0xbe19e815705fe 0x10ba034c19f0005 0x8c02c80450286) (w 0x132a03fc01d118e 0x1fc0018045005e 0x1c84034807f00ce 0xbe001801d05fe)) (q (w 0x230c75c893510c1 0x1a40d38007008a 0x16400182db13da 0xbe01788b3003a) (w 0x1a400181a7000d 0x19e02280fa800f 0x3e4434a826905a9 0x5400e82a714ce))) (q (q (w 0x5600184a500b2 0x11444888a915cd 0x22cc0d3819f000e 0xbc00a82ff0e42) (w 0x40e2003c003003a 0x1c8419e8da702d6 0x69c033801585fe 0x7400382ff0e42)) (q (w 0xe02a80690006 0x1e42003c5350cd9 0x15f41bd401d8472 0xb6c39182c50486) (w 0x1162718122805f 0x241a00ec01d1c0d 0x1b1a02ac88f0266 0x23ac73789070912)))) (q (q (q (w 0x2c4202cc92910ea 0x371c1a385e30c5e 0x88c4594067894a 0x1fe10f88b280d3) (w 0x22ca049c2510145 0x77445940a38546 0x27e04f88b2814b 0x22ca04ac0951165)) (q (w 0x340445940ab843a 0x2e651888b2816b 0x22ca060ccc91165 0x9441e940c78c6a) (w 0x35633788b281a7 0x22ca06ec61b1165 0x9444b340df8d7a 0x3ee53388b281eb))) (q (q (w 0x22ca085ce091165 0x27d445941138856 0x46676088b2822f 0x22ca08fced91165) (w 0x9440eb412386a2 0x4c626488b2824f 0x22ca099c1ff1165 0xa6c45940b7816e)) (q (w 0x50639988b2826f 0x22ca0a1c4a71165 0x3144594147857a 0x52e128817a818b) (w 0x22ca0a6c2011165 0x944594151885e 0x1ae03588b2804b 0x22ca002c0051165))))) (q (q (q (q (w 0x2a445941599a62 0x1ce03988b28153 0x22ca020c0411165 0x17445941639d4e) (w 0x25e04b88b280bb 0x22ca096c12d1165 0x40540824169853e 0xc00441058bca)) (q (w 0x1ebc0098f868013 0x2a8a0b6cc890d06 0x23463341738ad6 0xe04813817b8112) (w 0xb5c3cc864f017e 0x5fe49482db12fa 0xcf20c3c00311b5 0x25f48138b250032))) (q (q (w 0x6631e86f905b6 0x71c0448f6d0165 0x247481389070ad6 0x25f44f680190df2) (w 0xb1c0c382db0efe 0x1074063868e8167 0x1132063c6630936 0x223c3ec832f0222)) (q (w 0x30e4379405580aa 0x2c0a088c56f004e 0xeca0c4c8fb020e 0x4d661d8423026a) (w 0x223c19785c90815 0x21d20c9c2d70f32 0x7ac2d341958a1e 0x17bc6b8838106fe)))) (q (q (q (w 0xb2c16d877f0d62 0xc07780b2832f 0x15602a891281df 0xc04001807b02e5) (w 0x3bc16d897d0166 0xc9c3a7407b82fe 0x24a43608cff017e 0x18f400188db0596)) (q (w 0x1e6436680b30bee 0x3bc16f882d05ae 0x32fc80641738032 0x236a0bfc56f1fea) (w 0x23ec165817f00aa 0x1be400183ff08d6 0x5fe05980ef02e6 0x2cc00180b111b5))) (q (q (w 0x1ea058c17f0df2 0x1fe203dc0190df2 0x15bc4188ff50f3e 0xb2c4838055020a) (w 0x1c7c13b88fb030e 0x199460e83ff08d6 0x3bc180807b0df2 0x3a4202ac0b10166)) (q (w 0x12fc133813d06ca 0x18941248c1d055e 0xc04001805502e6 0x6dc0dd80b301de) (w 0x8ac03d40558162 0x1ee02a80ef0166 0x2146d681891609 0xc46488630596))))))) (q (q (q (q (q (q (w 0x3fd419285c100f6 0x34441d285e3096e 0x5cc07780b30c4a 0x65400c407b80aa) (w 0xe942f184b7064a 0x1543128d111fea 0x1ec059817301de 0x30ec2954019858e)) (q (w 0x3fc1eb81230056 0x1162b080448057 0x64c43d810d02a1 0xac165800b008a) (w 0x8c00480190006 0x10241098a9a8057 0x4c3878c670176 0x1ebc341807d02c2))) (q (q (w 0x1dfc4be811b1912 0x23ec17d8a9505b6 0x20cc2f386be808b 0x3d340b080bb064e) (w 0x25f408d87af0fea 0x20b416582db0efe 0x236c02ac92305be 0x1ec08e815080f7)) (q (w 0x8c01588fb0596 0x2436680190006 0xc0403b89128057 0xae015800311b6) (w 0x181446980cb0555 0x20b400188d111aa 0x1de165801905be 0x1ee48e8b250195)))) (q (q (q (w 0x23ec022800d00a9 0x248c49480bf00f6 0x6416b879900ee 0x3601580090d9a) (w 0xac0068047030d 0x1f7c48b400d8006 0xcbc01985a08057 0x5b447d4045832e)) (q (w 0xc9419389f9051a 0x1db4358839f0886 0xc0400181990346 0x2fc16d877f12fa) (w 0x1adc0c982d70f32 0xb7c41685e70d3a 0x3402289290596 0x3600c81871246))) (q (q (w 0x1bf470786731c0d 0x234446a88d315ae 0xe646b840458602 0xb2c22081c71c1e) (w 0x27b40018044808f 0x2a5416f8aad05b6 0x116006801905f6 0x247202ac0191245)) (q (w 0x11402a8047808e 0xb6c4f6877f001a 0x58400980ba801b 0x46c64487af0027) (w 0x2022c8fb0d06 0x266442d40018006 0x14d46918889079e 0x2fdc18e87ab01ae))))) (q (q (q (q (w 0xc061891280ab 0x1dc02a804480ef 0xb5c3f7813f0602 0x6416d877f12fa) (w 0x42fb8197065e 0xcf202ac00d030e 0xb2c187803b0026 0x2c0c08382db0efe)) (q (w 0x3d3c35b86a50986 0xcbc19282cb111e 0x402a8045032e 0x25f400685f7030e) (w 0x248a000c2db0efe 0x40c389290142 0x49444b40018032 0x42658b25204e))) (q (q (w 0x229c49482db12fa 0x60c381930066 0x1caa006c199114d 0x2c94475887502fa) (w 0x84413c89868027 0xe40248302808b 0x2ab416d87230bce 0xcb416f882d0596)) (q (w 0x85c0e3801c8093 0x2ab446988d115ae 0x7616f82fb152a 0x65a024c0491239) (w 0x12417d8a950062 0x433880090d9a 0x12600c81871246 0xc00e80471245)))) (q (q (q (w 0x6416d877f13da 0xa743ed401d8092 0x2d5c08d8428808f 0x12607b89f911f6) (w 0x6f202ac4cb00d9 0x1b454286c9008e 0x38fc26584730ac2 0x1a6413b88fb020e)) (q (w 0x6418085ef007a 0x6f2036c001003a 0x126c17a80470092 0x7400080270222) (w 0x64c036832500aa 0x7400c83011226 0x64a00ec1870012 0x360c38033001a))) (q (q (w 0x9fc0bd401d803a 0x24744c3858d008a 0xb6c4f6892312c6 0x760c3801d0032) (w 0x9e5428b571939 0x1da423d8bb71dcd 0x33044de856f0736 0x3fd40fe888f0a6a)) (q (w 0x65c4898325065e 0x61c31285f70602 0x400c813f1b12 0x23ea019c009003a) (w 0x17bc13b83f5007a 0x61c004801d0002 0x28c0de403d8066 0x3dc1d98459053a)))))) (q (q (q (q (q (w 0x3fd47488c6b047e 0x2400c803d064a 0xce019801d0002 0x123413b856710e9) (w 0x1e6407a813f0bde 0x2fb4703403d85ae 0x9dc22189230702 0x8fc1d9843308b2)) (q (w 0xcb47fa8e9118d6 0x2a5401e8325064e 0x61c338800305f6 0xcc07a813f0bca) (w 0x24180801d0002 0x231c000c00d0032 0x1fc48c85ee801b 0x19fc05481bd064a))) (q (q (w 0x84005812b1d3a 0x7603e80f08033 0x1be41c386370031 0x1404483401981aa) (w 0x6447d870f0812 0x53c5068187003a 0x1be403980210006 0x110a00cc00d0012)) (q (w 0x190430c86730072 0x106c04584748067 0x2c4fd85351876 0x3400480210046) (w 0x1162298038807b 0xf600c803d1dcd 0x138c4fd80071965 0x41c0aa800b003a)))) (q (q (q (w 0x27c01d818f1226 0x25f4010803d00fa 0x1e004800d05b6 0x247472885e70065) (w 0xc6c0df88db1246 0x1b3400180231252 0xbec54a82df155a 0x8438784091dce)) (q (w 0x1c0048019001a 0xa4c04789988067 0x2e7446d87ef10ea 0x25f40c7816105ae) (w 0xf3c489892905b6 0x1c47d803300fa 0xce16380078006 0x229a01ec1410231))) (q (q (w 0xa2024cdc51386 0x16540c281b101f2 0x3834029841f0fc2 0x1bc2014c0030812) (w 0xc842968b750d56 0x1f741ac81290ac2 0x12401489310362 0x236c4838875092a)) (q (w 0x4dc48989290006 0x2c01e8277048a 0x132c35780030696 0x1c01985f10042) (w 0x102014c00d0012 0x171c00885171332 0x241c813833d0b0a 0xb5c3f788fb164a))))) (q (q (q (q (w 0xbfc3f282db12fa 0x1c3c20489131252 0x8401984cb0052 0x460048007001a) (w 0x1c00884cb0039 0x33dc1a7805c800f 0x1cc05c8fc300d2 0x4ac6324011814a)) (q (w 0x4c46ae800b1aee 0x2b2014c0a50042 0x4ec13b825b02d2 0x15a405281bd00fe) (w 0xa447d86f900fa 0x1741928359069e 0x1cc0108011013e 0xa60048007001a))) (q (q (w 0x2ac76d80c9028d 0x29405c831b1f86 0x24a437088748067 0xf3c04f805d064a) (w 0x842b480290066 0xa60048007001a 0x3ac0de815b0215 0x2ac5d68359023e)) (q (w 0x25c12980b90636 0x3405282c70996 0x1060048029000e 0xc94083814305b5) (w 0x564120811f022e 0x29401485690082 0x26a003c007001a 0x1ac4117829105c2)))) (q (q (q (w 0xe0c030844307e6 0x64163402982ae 0x4ac2718b028033 0xc4418a80e88083) (w 0x18dc56d8ead0a22 0x162c2f18f7506b6 0x3d8c34685910b1e 0xc6c00580410e1e)) (q (w 0x640268ee70046 0x2a024c00700e6 0xd643bc4053813e 0x2474491802d0076) (w 0x3d8c16f8ac9155a 0x3b9c029804111f6 0x1c004804900fa 0xb600c800d009a))) (q (q (w 0x5bc1d98edb08a1 0x147c1e0800b1eea 0x6402685590696 0x1c004800d005a) (w 0x10673f8d988077 0x3ab419285ef030d 0x17c20f82770182 0xec3878041007a)) (q (w 0x1c26586af009a 0xb400480190be2 0xb4265801d001a 0x6444cd80ac8033) (w 0x21d41498202803b 0x72016c5fb02ea 0xd6401687990e7a 0xf3c04f805d064a))))))))) (q (q (q (q (q (q (q (w 0x1be4163801100fa 0x942b485d30012 0x34003820511f6 0x1ba439840118032) (w 0x27c236805d06b2 0xcc0af85bd079e 0x440268003027e 0x1c004801f001a)) (q (w 0x32fc0de401f8032 0x2eb4055838f0ada 0x29412980b90636 0x5a4192811e804b) (w 0x21d400582930482 0x27c2b48929120e 0x7c2658025079e 0x640038009088e))) (q (q (w 0x1e0068011009a 0x4bc61d8c7b0765 0x30ec4e583b28023 0x14241d94019825e) (w 0x30425086ed0de6 0x4438786550c96 0x31c0108113069e 0x7e00c800a8023)) (q (w 0x34003809f0042 0x82c0798152804b 0xd34090867f027a 0xb61ac856f18de) (w 0x5e429f800b111e 0x9447d8021120e 0xf3c03e86f9018e 0x240398011013e)))) (q (q (q (w 0xcfa019c007001a 0x13344f285410a72 0x9401688fb1106 0xc019800b11fa) (w 0x1f437c80c70042 0x1cc008809f079e 0x96003800d0012 0x29ec67c83530765)) (q (w 0x942528ac90846 0x31c0398011079e 0x3400380030012 0x9601681b08023) (w 0x641f184770952 0x8c0058d870006 0x13400380091dce 0x2eda016c00d0022))) (q (q (w 0x44773802d0936 0x134005402d800e 0x340088ee70046 0xee57388768067) (w 0x6f2012c0030049 0x126c013804701b2 0xf3c01980250762 0x3b9c039804d005a)) (q (w 0x3400380090022 0x440048ee700ce 0xa7401e4011800e 0x9600380df037a) (w 0x6f2013c22501c1 0x9c542804705ea 0xb1c26586670482 0x132c33380250016))))) (q (q (q (q (w 0x440048021058e 0x3072008c00d000e 0x36240de813f053a 0x1c00480c500e6) (w 0x960068011014a 0xb740a6846d0491 0x2431280c51dca 0x4405280250266)) (q (w 0x76a003c007001a 0xdfc24f40118006 0xb6c67f86c113da 0x34c2964025850e) (w 0x3b44a388fb1876 0x20c19e8875020e 0x409c592890700fa 0x53c17f8a0d0e42))) (q (q (w 0x3401084570006 0x1c37c863d0012 0x98c4834027858e 0x1be4013800d1226) (w 0x2834076402d858e 0x241c068833d029e 0xc0c38929164a 0x23ec31e800708ae)) (q (w 0x9c37c8009088e 0x117a013c2c7005a 0x33404489630386 0x2c40383810292) (w 0x33fc36089ed05ce 0xa1c000800305b6 0x24a40138187000e 0x8c00680090042)))) (q (q (q (w 0xe240468078805b 0x1ad4209865d059a 0xeec359802f02ee 0x181446684070dca) (w 0x234c00888cf15ae 0x9c00188d511a2 0xf1a017c02d000e 0x1d4480852107ce)) (q (w 0x85c1b780350c02 0x70c0da845f0c32 0x1c443d882df155a 0xce044808d1f16) (w 0x42447d884d110d 0x574359833d022a 0xd60038009059a 0xb9c1c080330291))) (q (q (w 0xa1c67f86c1100e 0x1c22b80010006 0xde2019c2db13da 0x2adc01884610072) (w 0x245c817891f0056 0x2a544f680350066 0xc0a782db139a 0x9c00680090d9a)) (q (w 0xae016802f000e 0x132c59280431245 0x9c016c0070002 0x258c012402b8056) (w 0x17dc0008929004b 0x9c0158187000e 0x179c23080388057 0xbe16d89ed042e)))))) (q (q (q (q (q (w 0x33fc3608923123a 0x9c00486cd030e 0x224a019c929000e 0x218c0ce876d1022) (w 0x27b40018011126a 0x17dc012800705b6 0x9c00089290066 0x9c016802b000e)) (q (w 0x251c00f88fa804b 0x21d403e80ed015e 0x53c2cd86b5141a 0x236c59289070ad6) (w 0x3401084570006 0x9400386f90c7a 0xbc1dd401f8012 0x6438740278062))) (q (q (w 0x84254849b0126 0x1a3c03e8f888033 0x102432c8019182a 0x2b5c293800b0dca) (w 0x27b4011802111a2 0xae16f8aad05b6 0x6420484551239 0x6610b80210016)) (q (w 0x1f43478277100d 0x179c3728c150cb2 0x247410b82df155a 0x248c10b802b0032) (w 0x24012800d0006 0x660118007003e 0x1c59280271239 0x2a5449180090d9a)))) (q (q (q (w 0x943388003029e 0x6600f8019030e 0x20c13b8f0710c5 0x234c0088a7108be) (w 0xb6c4f680070006 0x21d413b8f068023 0x444b1859b08be 0x4fc6c481bf000e)) (q (w 0x6400f80090c4a 0xb41638007804a 0x2f445a4007800e 0x22d403288bc8023) (w 0x6600380010006 0x640038003006d 0xc0084019830e 0x61a008c0070002))) (q (q (w 0x440018007006e 0x136413340118032 0x662ac8b0315a2 0x227a00fc00711d5) (w 0x2c7445340218052 0x8e16d897d033a 0x178a012c16b10dd 0x20b42ac80a706b6)) (q (w 0x16b400a402785be 0x8c01285e7004e 0x41c16d897d003e 0x3437c80730032) (w 0x560048011000e 0xcf427080991495 0x54008800711c6 0x340398019020e))))) (q (q (q (q (w 0x161a00ac0110012 0x1cc5818ad109ba 0x24006812d0ab2 0x6600a8011000e) (w 0x2c1c0c58e2d04cd 0x442ac8d3f033a 0x64083812b000e 0x2400682db12fa)) (q (w 0x68c2c04015802a 0x1c00188c90206 0x1c0d190528033 0xc943b686b08047) (w 0x1ac2012c0030642 0x14d437983250072 0x186401281070c8e 0xe9c2fe81bf0c2a))) (q (q (w 0x842f38023077e 0xca44b486cd033a 0x3437c82db12fa 0x179c02284428043) (w 0x219447282930dc2 0x21d2011c32912d2 0x1f0c0038023010e 0x6401086cd0652)) (q (w 0x25f419487c311f6 0x2437c801505b6 0x68c0a240198022 0xfac0714021833a) (w 0x2142448f231cea 0x238c010886d0526 0x44001801911a2 0xca43e188230d9a)))) (q (q (q (w 0x2400a82db12fa 0x2bbc2db4019800e 0x21da012c0030c0a 0x43c03783830346) (w 0x440ce8d3f1dd6 0x94013c2db12fa 0x25f447d8011001a 0x9600c801505b6)) (q (w 0x266c0b28a6301d9 0xb6c4be863d120e 0x1c1d182ff0fca 0x21a41db886e8053) (w 0x1c0148023010e 0x1f9419487c30d9a 0xc01281ab05fe 0x1c004801511f6))) (q (q (w 0x9c2d940238032 0x6401188d112aa 0x5447d82db12fa 0x24a40038003001a) (w 0x12b200cc4cb002b 0x4a011c51f0302 0x1c0c08023084a 0x6400a8011058e)) (q (w 0x1c00180808027 0x3400c80268047 0xb1c00988fb0046 0x4400a80190012) (w 0x8c02c89228047 0x64003801311f6 0x4e00a8009058e 0x4c6ce814b1191))))))) (q (q (q (q (q (q (w 0x367440380070006 0x44001819d1e36 0x224a00ac0070026 0x1c0018db315ce) (w 0x33fc04e83aa8033 0x1c8400a818d0032 0x4c003800305fe 0xc0ce876c8027)) (q (w 0xc9479940158022 0x58c13b83230bde 0x2940038003000a 0x16009800d0ad2) (w 0x132c4758a63204d 0x1e643848015000a 0x1c17f82d70e42 0x56009800d0ad2))) (q (q (w 0x36a4265819d0009 0x4400981cb156e 0x52a002c015001a 0x23246d98019033a) (w 0xc6b787210022 0x1402d8007000a 0x6741f64013800e 0xb6c00181e3031a)) (q (w 0x440028013000e 0x1734048803a800b 0x5600380768027 0xd640ab876d089d) (w 0x400188b51126 0x2e1c14a40198332 0x25f411781f305c2 0x184358844307e6)))) (q (q (q (w 0x8e0ab838305b6 0x2242012c1810d89 0x1c00088b70046 0xc82011c0050ce2) (w 0x9e0df8fc501fa 0x113c6d38e671495 0xca42218969004e 0x18543b688fb000e)) (q (w 0x8c1ac8e9f0dba 0x4400c81990006 0x49c19040198012 0x8e1ac85610202) (w 0x2dfc3d6804f0441 0x23ec6d08b9d0902 0x1f0c3eb81610046 0x18c16c810712fa))) (q (q (w 0x12e416d832905fe 0x233c6d988d1000a 0xc00a88c9116a 0x3a011c0070002) (w 0x3e00380031b66 0x6a013c00703f1 0xa14013809115ce 0x1db416d844312fa)) (q (w 0x640118199001e 0x1aa007c0030012 0x2c1d8803f012a 0x18cc09a812f10c6) (w 0x1cc06e88cf002e 0x3c29288cd0996 0x22d400280071192 0x5e00480010006))))) (q (q (q (q (w 0x5c47d853f02cd 0x232429288cd0996 0x1c007887b119e 0x5600a800311a2) (w 0x16b4367847b16a1 0x23240ce81ab10c6 0xca43e182db12fa 0x242ac8003000e)) (q (w 0x12dc7958bda802f 0x55c5c3886307e2 0x5400280171126 0x1c16d897d1192) (w 0x36a00bc0090006 0x5c47d810f1c86 0x232400a82db12fa 0xc003800f10f6))) (q (q (w 0x6631783a4802f 0x1c5a88bdb0e0e 0x161a00dc559000a 0x272c09683a3020e) (w 0x2abc258854d09b2 0x14003819d0036 0x2d647aa40238ab2 0xc0d4813507e2)) (q (w 0x242ac8005000e 0x3bac3b6806e804f 0x3c0018023004e 0x2400a800d002e) (w 0x5c2658024802f 0x242ac8005000e 0x120c0f84017802a 0x36841df880d0bce)))) (q (q (q (w 0x43c4428b9d110e 0x2145c3816b02c2 0x25f4002867110ea 0xca44b487c305b6) (w 0xbdc07d402391f6 0x8425b8691077e 0x25a437c802307e2 0xb6c4be801f0652)) (q (w 0x86366800511f6 0x3d52011c1830745 0x8c05a83f100ae 0x8400e807d010a) (w 0xb6c4be8007003e 0x5c200ec00511f6 0xb6c4be801d0996 0x23ec00a800f0012))) (q (q (w 0x645ed4015802e 0x1c26c8aaf1bee 0x6a00bc559000a 0x2443da8c2708f6) (w 0xc6b78721003e 0x39c0838531076a 0x442ac8015000e 0x5c07240198012)) (q (w 0x39c0838b030032 0x4400380150012 0x1c00183f8802f 0x414c09c804a8033) (w 0x35bc3908019000e 0x1aec403401b8006 0x1c8404880130b9a 0x1c8400c801b1ade)))))) (q (q (q (q (w 0x3c009c0031ade 0x5c47d8011002a 0x5600988fa801f 0x1cc09f80b70379) (w 0x231c2de80c5014a 0x5e00286250002 0xed403890811445 0x218c0d4800b0d52)) (q (w 0x14441a781bd0a56 0x170423d84b71396 0x37dc7fa8b6d0b72 0x33c2ac8c3f16a2) (w 0x4400686251d3e 0xc00388c9000a 0x5c00a8009001e 0x1894008800d1d3e))) (q (q (w 0xe0048005001e 0x137c0c8836710c9 0x2c0c2958107076a 0x11ec25b8e37064a) (w 0x15645a88ff50b82 0x4400b8007019e 0xc0028009001e 0x5c0068e9f002a)) (q (w 0x1400780090c4a 0x19ec46340038022 0x1a8c00082f5037a 0x2400282c9155e) (w 0x15642b688fb0026 0xc1648aaf00a2 0x1400780090022 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h29 h31 h55 h59 h62 h79 h80 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2386616 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1007 82),(R u98 Z1838 98),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R u15 Z305 15),Z3930,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1188,Z2016,Z2897⟩,⟨⟨(R Z509 u66 66),Z4128,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1341,(R u98 Z2148 98),(R u63 Z3269 63)⟩,⟨(R u80 Z710 80),(R u29 Z1502 29),(R Z2299 u61 61),Z3581⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1059,Z1887,(R Z2671 u50 50)⟩,⟨⟨Z345,Z3957,Z345,Z345⟩,Z1214,Z2043,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z541,Z4160,Z541,Z541⟩,(R (R Z1392 u95 95) u123 123),(R Z2196 u59 59),Z3337⟩,⟨(R u80 Z820 80),(R (R Z1631 u16 16) u31 31),Z2342,Z3620⟩⟩,⟨⟨⟨Z194,Z3860,Z194,Z194⟩,(R u82 Z1108 82),(R u98 Z1932 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u80 Z393 80),Z4045,(R u80 Z393 80),(R u80 Z393 80)⟩,(R u29 Z1236 29),Z2063,Z2994⟩,⟨(R Z588 u16 16),Z1412,Z2232,Z3463⟩,⟨Z922,Z1764,(R u63 Z2388 63),Z3683⟩⟩,⟨⟨⟨Z244,Z3901,Z244,Z244⟩,(R (R Z1155 u31 31) u55 55),(R Z1979 u55 55),(R (R Z2779 u50 50) u62 62)⟩,⟨⟨(R u65 Z447 65),Z4105,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1290 18),Z2102,(R Z3096 u59 59)⟩,⟨(R u29 (R u15 Z632 15) 29),Z1439,Z2259,Z3538⟩,⟨Z963,(R Z1795 u97 97),(R u80 Z2479 80),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3792,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),Z1852,Z2630⟩,⟨⟨(R u15 Z314 15),Z3936,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1192,Z2021,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u15 Z513 15),Z4135,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1363 u31 31) u59 59),(R u98 Z2157 98),(R u63 Z3273 63)⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R Z1526 u62 62),(R u125 Z2308 125),Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1074 u81 81) u93 93),Z1894,Z2680⟩,⟨⟨(R Z351 u79 79),Z4017,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1218,Z2047,Z2946⟩,⟨⟨Z548,(R (R Z4164 u62 62) u126 126),Z548,Z548⟩,Z1397,Z2211,Z3363⟩,⟨(R u80 (R Z824 u79 79) 80),(R (R Z1654 u95 95) u128 128),Z2356,Z3637⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3868,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),(R u98 Z1942 98),(R u125 Z2731 125)⟩,⟨⟨(R u80 Z399 80),Z4067,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u29 Z1247 29),Z2070,(R (R Z3016 u114 114) u126 126)⟩,⟨(R u80 Z598 80),Z1420,Z2240,Z3488⟩,⟨Z936,(R Z1769 u33 33),(R u63 Z2396 63),Z3696⟩⟩,⟨⟨⟨Z262,Z3908,Z262,Z262⟩,Z1167,Z1985,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z455,Z4112,Z455,Z455⟩,(R u18 Z1303 18),(R Z2114 u97 97),Z3117⟩,⟨Z653,Z1446,Z2266,Z3543⟩,⟨(R Z969 u81 81),(R u34 Z1801 34),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3805,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1027,Z1867,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u15 Z320 15),Z3944,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1200,Z2029,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z522,Z4139,Z522,Z522⟩,Z1369,(R u98 Z2163 98),Z3319⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R (R Z1549 u93 93) u126 126),(R u125 Z2322 125),Z3596⟩⟩,⟨⟨⟨Z139,Z3841,Z139,Z139⟩,(R u18 Z1081 18),(R Z1904 u97 97),Z2691⟩,⟨⟨Z366,Z4032,Z366,Z366⟩,Z1225,Z2054,(R u125 Z2957 125)⟩,⟨(R Z560 u79 79),Z1401,(R (R Z2221 u111 111) u123 123),Z3424⟩,⟨(R u80 (R Z828 u79 79) 80),(R u98 Z1739 98),Z2364,Z3644⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,(R u98 Z1949 98),(R u125 Z2743 125)⟩,⟨⟨(R u1 Z417 1),Z4073,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1264,Z2080,Z3085⟩,⟨(R u80 Z610 80),Z1425,Z2250,Z3495⟩,⟨(R Z941 u17 17),Z1780,(R u63 (R u15 Z2402 15) 63),Z3718⟩⟩,⟨⟨⟨Z281,Z3914,Z281,Z281⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2005 u111 111) u119 119),Z2859⟩,⟨⟨Z472,Z4118,Z472,Z472⟩,(R u82 Z1322 82),(R u34 Z2119 34),(R Z3121 u123 123)⟩,⟨(R (R Z670 u79 79) u93 93),(R u29 Z1464 29),Z2271,Z3559⟩,⟨(R u18 Z974 18),(R u34 Z1813 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3813,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1043 29),(R Z1877 u33 33),Z2654⟩,⟨⟨Z332,Z3951,Z332,Z332⟩,Z1210,Z2039,Z2932⟩,⟨⟨(R u15 Z530 15),Z4155,(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1388 u95 95),Z2179,Z3327⟩,⟨(R u80 Z816 80),Z1617,Z2331,Z3614⟩⟩,⟨⟨⟨Z172,Z3848,Z172,Z172⟩,(R u18 Z1089 18),(R u34 Z1911 34),(R Z2697 u114 114)⟩,⟨⟨(R u80 Z384 80),Z4039,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1229,Z2059,Z2968⟩,⟨Z565,Z1406,Z2227,Z3452⟩,⟨(R u82 Z907 82),Z1752,(R Z2378 u126 126),Z3668⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1141,Z1959,Z2753⟩,⟨⟨(R u65 Z440 65),Z4077,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1282 u81 81) u93 93),Z2091,(R Z3092 u59 59)⟩,⟨(R u15 Z622 15),Z1430,Z2255,Z3505⟩,⟨Z952,Z1791,(R Z2459 u16 16),Z3724⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3923,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1184,(R (R Z2010 u111 111) u119 119),(R Z2880 u55 55)⟩,⟨⟨Z498,Z4122,Z498,Z498⟩,(R u82 Z1329 82),(R u34 Z2128 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨(R Z692 u16 16),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2283,Z3575⟩,⟨(R u82 Z997 82),(R u98 Z1828 98),Z2604,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3787,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1008 82),(R u98 Z1839 98),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u15 Z308 15),Z3931,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1189,Z2018,Z2898⟩,⟨⟨(R Z510 u66 66),Z4129,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1343,(R u98 Z2151 98),(R u63 Z3270 63)⟩,⟨(R u80 Z711 80),(R u29 Z1503 29),(R Z2300 u61 61),Z3582⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1065,Z1888,(R Z2673 u50 50)⟩,⟨⟨(R Z347 u79 79),Z3958,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1215,Z2044,(R u125 Z2943 125)⟩,⟨⟨Z542,(R (R Z4161 u62 62) u126 126),Z542,Z542⟩,(R (R Z1393 u95 95) u123 123),Z2198,Z3339⟩,⟨(R u80 Z821 80),(R u80 Z1644 80),Z2344,Z3632⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3861,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),(R u98 Z1936 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u80 Z394 80),Z4046,(R u80 Z394 80),(R u80 Z394 80)⟩,(R u29 Z1241 29),Z2064,Z2995⟩,⟨(R Z590 u16 16),Z1413,Z2233,Z3464⟩,⟨Z924,Z1765,(R u63 Z2390 63),Z3684⟩⟩,⟨⟨⟨Z247,Z3903,Z247,Z247⟩,Z1156,(R Z1982 u55 55),Z2782⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1293 18),Z2103,Z3111⟩,⟨(R u15 Z633 15),Z1440,Z2261,Z3539⟩,⟨(R Z964 u81 81),(R Z1796 u97 97),(R (R Z2482 u111 111) u128 128),Z3738⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3794,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1012 82),Z1854,Z2636⟩,⟨⟨(R u15 Z315 15),Z3937,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1196,Z2025,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u15 Z517 15),Z4136,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1364 u31 31) u59 59),(R u98 Z2158 98),(R u63 Z3274 63)⟩,⟨(R (R u15 Z746 15) u16 16),Z1538,(R u125 Z2310 125),Z3593⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3835,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1075 u81 81) u93 93),(R Z1900 u97 97),Z2681⟩,⟨⟨Z353,Z4019,Z353,Z353⟩,Z1222,Z2051,Z2948⟩,⟨⟨Z554,(R (R Z4166 u62 62) u126 126),Z554,Z554⟩,Z1398,(R (R Z2217 u111 111) u123 123),Z3382⟩,⟨(R u80 (R Z825 u79 79) 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2357,Z3639⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3875,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),(R u98 Z1943 98),(R u125 Z2734 125)⟩,⟨⟨Z402,Z4068,Z402,Z402⟩,(R u29 Z1248 29),Z2074,(R (R Z3017 u114 114) u126 126)⟩,⟨(R u80 Z603 80),Z1421,Z2241,Z3489⟩,⟨Z937,(R Z1770 u33 33),(R u63 (R u15 Z2398 15) 63),Z3697⟩⟩,⟨⟨⟨Z275,Z3909,Z275,Z275⟩,(R Z1176 u95 95),Z1988,(R Z2802 u114 114)⟩,⟨⟨Z459,(R (R Z4113 u62 62) u126 126),Z459,Z459⟩,(R u18 Z1306 18),(R Z2115 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨(R (R Z665 u79 79) u93 93),(R u29 Z1452 29),Z2267,Z3545⟩,⟨(R u18 Z971 18),(R u34 Z1802 34),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3806,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u29 Z1032 29),Z1872,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z323,Z3946,Z323,Z323⟩,Z1202,Z2030,Z2912⟩,⟨⟨(R u15 Z524 15),(R (R Z4140 u62 62) u126 126),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1370,Z2166,Z3321⟩,⟨(R (R u15 Z750 15) u31 31),(R (R Z1550 u93 93) u126 126),(R Z2324 u111 111),Z3598⟩⟩,⟨⟨⟨Z146,Z3842,Z146,Z146⟩,(R u18 Z1082 18),Z1905,Z2692⟩,⟨⟨(R Z374 u16 16),(R (R Z4033 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1226,Z2055,Z2958⟩,⟨(R Z561 u79 79),Z1402,(R (R Z2222 u111 111) u123 123),Z3432⟩,⟨(R u18 Z891 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2368,Z3649⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3883,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1130,(R u98 Z1950 98),(R u125 Z2744 125)⟩,⟨⟨(R u1 Z420 1),Z4074,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1265,Z2083,Z3088⟩,⟨Z615,Z1426,Z2252,Z3496⟩,⟨Z948,Z1781,Z2435,Z3719⟩⟩,⟨⟨⟨Z283,Z3916,Z283,Z283⟩,(R (R Z1180 u95 95) u119 119),(R Z2006 u111 111),Z2872⟩,⟨⟨Z489,Z4119,Z489,Z489⟩,(R u82 Z1323 82),(R u34 Z2122 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z671,(R (R u29 Z1468 29) u31 31),Z2273,Z3560⟩,⟨(R u18 Z981 18),(R u34 Z1814 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3816,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1046 u17 17),Z1880,Z2655⟩,⟨⟨Z333,Z3952,Z333,Z333⟩,Z1211,Z2040,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u15 Z531 15),Z4156,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1389 u95 95) u123 123),(R Z2191 u59 59),Z3328⟩,⟨(R u80 Z817 80),(R (R Z1627 u16 16) u31 31),Z2333,Z3616⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3849,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1094 18),(R u34 Z1916 34),(R Z2699 u114 114)⟩,⟨⟨Z386,Z4040,Z386,Z386⟩,Z1231,Z2060,Z2969⟩,⟨Z569,Z1407,Z2228,Z3458⟩,⟨(R u82 Z910 82),Z1753,(R Z2379 u126 126),Z3670⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3895,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1151 u31 31) u55 55),Z1962,Z2756⟩,⟨⟨(R u65 Z441 65),(R (R Z4078 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1283 u81 81) u93 93),Z2093,(R Z3093 u59 59)⟩,⟨(R u29 Z628 29),Z1433,Z2256,Z3521⟩,⟨Z960,Z1792,(R Z2460 u16 16),Z3726⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3925,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1185,Z2011,(R Z2881 u55 55)⟩,⟨⟨Z501,(R (R Z4123 u62 62) u126 126),Z501,Z501⟩,(R u82 Z1332 82),(R u34 Z2131 34),(R (R u125 (R Z3175 u93 93) 125) u126 126)⟩,⟨(R Z694 u16 16),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2285,Z3577⟩,⟨(R u82 Z998 82),(R u98 Z1829 98),Z2610,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),(R u98 Z1841 98),Z2623⟩,⟨⟨(R u15 Z309 15),Z3934,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1190,Z2019,Z2901⟩,⟨⟨(R Z511 u66 66),Z4131,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1344,(R u98 Z2152 98),(R u63 Z3271 63)⟩,⟨Z722,(R u29 Z1506 29),(R Z2302 u61 61),Z3586⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1070 u81 81) u93 93),Z1892,Z2678⟩,⟨⟨(R Z348 u79 79),Z3959,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1216,Z2045,(R u125 Z2944 125)⟩,⟨⟨Z546,Z4162,Z546,Z546⟩,Z1394,Z2200,Z3341⟩,⟨(R u80 Z822 80),(R u80 Z1646 80),(R Z2354 u62 62),Z3633⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3864,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1113 82),(R u98 Z1937 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z395,Z4048,Z395,Z395⟩,(R u29 Z1242 29),Z2065,Z3007⟩,⟨(R u80 Z596 80),Z1414,Z2235,Z3465⟩,⟨Z926,Z1766,(R u63 (R u15 Z2392 15) 63),Z3686⟩⟩,⟨⟨⟨Z249,Z3906,Z249,Z249⟩,Z1158,(R Z1983 u55 55),Z2783⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1297 18),Z2106,Z3112⟩,⟨(R u29 (R u15 Z634 15) 29),Z1441,Z2262,Z3540⟩,⟨(R Z966 u81 81),Z1799,Z2488,Z3739⟩⟩⟩,⟨⟨⟨⟨Z88,Z3800,Z88,Z88⟩,Z1023,Z1855,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u15 Z317 15),Z3938,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1197,Z2027,(R Z2908 u119 119)⟩,⟨⟨(R u15 Z518 15),Z4137,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1366 u31 31) u59 59),(R u98 Z2160 98),Z3317⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1540,(R u125 Z2312 125),Z3594⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3837,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R Z1901 u97 97),Z2682⟩,⟨⟨Z360,Z4025,Z360,Z360⟩,Z1223,Z2052,(R u125 Z2955 125)⟩,⟨⟨Z558,(R (R Z4167 u62 62) u126 126),Z558,Z558⟩,Z1399,(R (R Z2219 u111 111) u123 123),Z3385⟩,⟨(R u80 (R Z826 u79 79) 80),(R u98 Z1735 98),Z2359,Z3641⟩⟩,⟨⟨⟨Z218,Z3880,Z218,Z218⟩,(R u82 Z1121 82),(R u98 Z1944 98),(R u125 Z2735 125)⟩,⟨⟨Z406,Z4069,Z406,Z406⟩,(R u29 Z1254 29),Z2076,Z3071⟩,⟨Z607,Z1423,Z2242,Z3491⟩,⟨(R Z938 u17 17),Z1777,(R u63 Z2399 63),Z3703⟩⟩,⟨⟨⟨Z276,Z3912,Z276,Z276⟩,(R (R Z1177 u95 95) u119 119),Z1991,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z460,Z4114,Z460,Z460⟩,(R u82 Z1316 82),(R Z2116 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨(R (R Z667 u79 79) u93 93),(R u29 Z1453 29),Z2268,Z3546⟩,⟨(R u18 Z972 18),(R u34 Z1810 34),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3809,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u29 Z1037 29),(R Z1874 u33 33),Z2647⟩,⟨⟨Z329,Z3949,Z329,Z329⟩,Z1205,Z2031,Z2920⟩,⟨⟨(R u15 Z525 15),Z4153,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1375,Z2170,Z3323⟩,⟨(R u80 Z814 80),(R (R Z1551 u93 93) u126 126),Z2329,Z3603⟩⟩,⟨⟨⟨Z158,Z3845,Z158,Z158⟩,(R u18 Z1083 18),(R u34 Z1906 34),(R Z2695 u114 114)⟩,⟨⟨(R Z377 u16 16),Z4035,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1227,Z2056,(R Z2962 u123 123)⟩,⟨(R Z563 u79 79),Z1403,Z2223,Z3434⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1746,Z2370,Z3651⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3884,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1132,Z1955,(R u125 Z2746 125)⟩,⟨⟨(R u1 Z421 1),Z4075,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1271,(R Z2086 u33 33),Z3089⟩,⟨Z618,Z1427,Z2253,Z3498⟩,⟨Z950,Z1789,Z2446,Z3721⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z3917 u62 62) u126 126),(R Z294 u66 66),(R Z294 u66 66)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2008 u111 111) u119 119),Z2874⟩,⟨⟨Z491,Z4120,Z491,Z491⟩,(R u82 Z1325 82),(R u34 Z2125 34),(R u127 (R u125 Z3161 125) 127)⟩,⟨Z688,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2275,Z3572⟩,⟨(R u18 Z983 18),(R u98 Z1826 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3763⟩⟩⟩,⟨⟨⟨⟨Z113,Z3817,Z113,Z113⟩,Z1052,Z1881,Z2656⟩,⟨⟨Z336,Z3955,Z336,Z336⟩,Z1212,Z2041,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z532,(R (R Z4157 u62 62) u126 126),Z532,Z532⟩,(R (R Z1390 u95 95) u123 123),(R Z2193 u59 59),Z3333⟩,⟨(R u80 Z818 80),(R (R Z1629 u16 16) u31 31),Z2336,Z3618⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3854,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),(R u34 Z1917 34),Z2700⟩,⟨⟨(R u80 Z387 80),Z4041,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1234,Z2061,(R (R Z2990 u50 50) u62 62)⟩,⟨(R Z586 u16 16),Z1410,Z2229,Z3460⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1754,(R Z2380 u126 126),Z3680⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3896,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1153 u31 31) u55 55),Z1965,Z2757⟩,⟨⟨(R u65 Z443 65),Z4103,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1286 u81 81) u93 93),Z2094,(R Z3094 u59 59)⟩,⟨(R u29 (R u15 Z630 15) 29),Z1436,Z2257,Z3524⟩,⟨Z961,(R Z1793 u97 97),(R u80 Z2474 80),Z3733⟩⟩,⟨⟨⟨Z300,Z3928,Z300,Z300⟩,Z1186,Z2013,(R Z2883 u55 55)⟩,⟨⟨Z504,Z4124,Z504,Z504⟩,(R u82 Z1334 82),(R u34 Z2134 34),(R u63 Z3235 63)⟩,⟨(R Z695 u16 16),Z1500,Z2294,Z3578⟩,⟨(R u82 Z999 82),(R u98 Z1836 98),(R (R Z2615 u55 55) u59 59),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3791,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),Z1850,Z2624⟩,⟨⟨Z310,Z3935,Z310,Z310⟩,Z1191,Z2020,Z2904⟩,⟨⟨Z512,(R (R Z4132 u62 62) u126 126),Z512,Z512⟩,Z1355,(R u98 Z2154 98),(R u63 Z3272 63)⟩,⟨(R u15 Z735 15),(R u29 Z1508 29),Z2307,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1071 u81 81) u93 93),Z1893,Z2679⟩,⟨⟨(R Z350 u79 79),(R (R Z3960 u62 62) u126 126),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1217,Z2046,(R u125 Z2945 125)⟩,⟨⟨Z547,Z4163,Z547,Z547⟩,Z1395,Z2205,Z3343⟩,⟨(R u80 Z823 80),(R u80 Z1649 80),(R Z2355 u62 62),Z3635⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3866,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1114 82),(R u98 Z1938 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u80 Z397 80),(R (R Z4049 u62 62) u126 126),(R u80 Z397 80),(R u80 Z397 80)⟩,Z1245,Z2067,(R (R Z3013 u114 114) u126 126)⟩,⟨(R u80 Z597 80),Z1416,Z2236,Z3467⟩,⟨Z935,(R Z1768 u33 33),(R u63 Z2394 63),Z3688⟩⟩,⟨⟨⟨Z261,Z3907,Z261,Z261⟩,Z1161,(R Z1984 u55 55),Z2795⟩,⟨⟨(R u65 Z452 65),Z4110,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1299 18),(R Z2112 u97 97),Z3113⟩,⟨Z651,Z1444,Z2265,Z3542⟩,⟨(R Z967 u81 81),(R u34 Z1800 34),Z2499,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3803,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u29 Z1025 29),Z1866,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u15 Z318 15),(R (R Z3939 u62 62) u126 126),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1199,Z2028,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u15 Z519 15),Z4138,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1367 u31 31) u59 59),(R u98 Z2161 98),Z3318⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R (R Z1548 u93 93) u126 126),(R u125 Z2319 125),Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3839,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),(R Z1903 u97 97),Z2690⟩,⟨⟨Z363,Z4030,Z363,Z363⟩,Z1224,Z2053,(R u125 Z2956 125)⟩,⟨(R Z559 u79 79),Z1400,(R Z2220 u123 123),Z3395⟩,⟨(R u80 (R Z827 u79 79) 80),(R u98 Z1736 98),Z2362,Z3642⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1126,(R u98 Z1948 98),Z2736⟩,⟨⟨(R u1 Z415 1),Z4070,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1259 u17 17),Z2077,Z3083⟩,⟨(R u80 Z608 80),Z1424,Z2247,Z3493⟩,⟨(R Z940 u17 17),Z1778,(R u63 (R u15 Z2401 15) 63),Z3706⟩⟩,⟨⟨⟨Z277,Z3913,Z277,Z277⟩,(R Z1178 u119 119),Z1997,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z471,Z4115,Z471,Z471⟩,(R u82 Z1319 82),Z2117,(R (R Z3120 u123 123) u128 128)⟩,⟨(R (R Z668 u79 79) u93 93),(R u29 Z1455 29),Z2269,Z3553⟩,⟨(R u18 Z973 18),(R u34 Z1811 34),Z2525,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3810,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1038 29),(R Z1875 u33 33),Z2652⟩,⟨⟨Z330,Z3950,Z330,Z330⟩,Z1208,Z2033,Z2922⟩,⟨⟨(R u15 Z529 15),Z4154,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1381,Z2174,Z3325⟩,⟨(R u80 Z815 80),Z1606,Z2330,Z3613⟩⟩,⟨⟨⟨Z159,Z3847,Z159,Z159⟩,(R u18 Z1087 18),(R u34 Z1910 34),(R Z2696 u114 114)⟩,⟨⟨(R Z378 u16 16),Z4038,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1228,Z2057,Z2965⟩,⟨(R Z564 u79 79),Z1404,Z2224,Z3439⟩,⟨(R u82 Z906 82),Z1751,(R Z2376 u126 126),Z3665⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1135,Z1958,(R Z2749 u119 119)⟩,⟨⟨(R u1 Z424 1),Z4076,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1277,(R Z2088 u33 33),Z3091⟩,⟨(R u29 (R u15 Z621 15) 29),Z1429,Z2254,Z3500⟩,⟨Z951,Z1790,(R Z2458 u16 16),Z3722⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3918,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1182,(R (R Z2009 u111 111) u119 119),Z2878⟩,⟨⟨Z497,Z4121,Z497,Z497⟩,(R u82 Z1328 82),(R u34 Z2126 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z691,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2276,Z3574⟩,⟨(R u18 Z985 18),(R u98 Z1827 98),Z2594,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1053,Z1882,(R Z2670 u50 50)⟩,⟨⟨Z342,Z3956,Z342,Z342⟩,Z1213,Z2042,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z536,Z4158,Z536,Z536⟩,(R Z1391 u123 123),(R Z2195 u59 59),Z3335⟩,⟨(R u80 Z819 80),(R (R Z1630 u16 16) u31 31),Z2338,Z3619⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3858,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1107 82),(R u34 Z1922 34),Z2719⟩,⟨⟨(R u80 Z388 80),Z4044,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1235,Z2062,(R (R Z2991 u50 50) u62 62)⟩,⟨(R Z587 u16 16),Z1411,Z2230,Z3462⟩,⟨Z917,Z1763,(R u63 Z2385 63),Z3682⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3900,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1154 u31 31) u55 55),Z1971,(R (R Z2778 u50 50) u62 62)⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,Z2100,(R Z3095 u59 59)⟩,⟨(R u15 Z631 15),Z1438,Z2258,Z3536⟩,⟨Z962,(R Z1794 u97 97),(R u80 Z2476 80),Z3735⟩⟩,⟨⟨⟨(R u15 Z302 15),Z3929,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1187,Z2015,(R Z2884 u55 55)⟩,⟨⟨(R Z506 u66 66),Z4127,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1337,(R u98 Z2145 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u80 Z700 80),(R u29 Z1501 29),(R Z2297 u61 61),Z3579⟩,⟨(R u82 Z1000 82),(R u98 Z1837 98),(R (R Z2616 u55 55) u59 59),Z3784⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
