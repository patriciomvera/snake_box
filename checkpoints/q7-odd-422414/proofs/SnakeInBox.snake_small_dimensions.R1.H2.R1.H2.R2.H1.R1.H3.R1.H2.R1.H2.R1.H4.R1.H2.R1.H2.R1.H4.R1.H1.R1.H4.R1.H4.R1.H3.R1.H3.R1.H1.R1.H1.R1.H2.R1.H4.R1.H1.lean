import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2076487 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1679561) (lf 133053792796736) (lf 141838208024582)) (node (lf 12282159239) (lf 119311240331416) (lf 12282159239) (lf 12282159239)) (node (lf 102816082649227) (lf 7449927727) (lf 102816082649227) (lf 102816082649227)) (node (lf 101167352135830) (lf 139104597410012) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 109961364447366) (lf 15638012041) (lf 136355683172466) (lf 109961364447366)) (node (lf 102814874558603) (lf 63229100089443) (lf 102814874558603) (lf 102814874558603)) (node (lf 96768768688270) (lf 134156727894226) (lf 96768768688270) (lf 96768768688270)) (node (lf 16711622809) (lf 8658034801) (lf 16711622809) (lf 16711622809))) (node (node (lf 11745239183) (lf 60478508810254) (lf 11745239183) (lf 11745239183)) (node (lf 1237135) (lf 1908841) (lf 1237135) (lf 1237135)) (node (lf 32439284424723) (lf 991351) (lf 32439284424723) (lf 32439284424723)) (node (lf 68723839311931) (lf 128653061865496) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 12013756563) (lf 16443416787) (lf 12013756563) (lf 12013756563)) (node (lf 1368103) (lf 129207784521898) (lf 1368103) (lf 1368103)) (node (lf 1515669) (lf 136905574121656) (lf 1515669) (lf 1515669)) (node (lf 4228341815) (lf 102266795671606) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 9799024774) (lf 1630279) (lf 1917034) (lf 9799024774)) (node (lf 101715094462601) (lf 67076383981594) (lf 101715094462601) (lf 101715094462601)) (node (lf 102266259726474) (lf 132507057856689) (lf 102266259726474) (lf 102266259726474)) (node (lf 35737953558553) (lf 1056891) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 11476885643) (lf 1679437) (lf 11476885643) (lf 11476885643)) (node (lf 121506840682651) (lf 16242229475) (lf 121506840682651) (lf 121506840682651)) (node (lf 35737416622097) (lf 133605831098546) (lf 35737416622097) (lf 35737416622097)) (node (lf 4501284810151336230954) (lf 3309861) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 6493974569610265067656) (lf 132505178546321) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 35736342732817) (lf 136904835915977) (lf 35736342732817) (lf 35736342732817)) (node (lf 16308953267) (lf 7986896951) (lf 16308953267) (lf 16308953267)) (node (lf 106115557187741) (lf 100066027552796) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 15944596496403) (lf 14832803989) (lf 15944596496403) (lf 15944596496403)) (node (lf 100617059360903) (lf 132507057873101) (lf 100617059360903) (lf 100617059360903)) (node (lf 2007189) (lf 8389615723) (lf 2007189) (lf 2007189)) (node (lf 35738221944865) (lf 128655075131446) (lf 35738221944865) (lf 35738221944865)))) (node (node (node (lf 11208351879) (lf 14564270279) (lf 2064508) (lf 11208351879)) (node (lf 7969822186296669536392) (lf 8389369885) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1433647) (lf 132506990543024) (lf 1433647) (lf 1433647)) (node (lf 12953526455) (lf 1007679) (lf 12953526455) (lf 12953526455))) (node (node (lf 112710479126669) (lf 13758980237) (lf 112710479126669) (lf 112710479126669)) (node (lf 8117414157133615939732) (lf 4353927054535982596134) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106114751783057) (lf 136905641320661) (lf 106114751783057) (lf 106114751783057)) (node (lf 103916399583387) (lf 3309923) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 5570256915) (lf 942163) (lf 5570256915) (lf 5570256915)) (node (lf 12953329821) (lf 136355549880520) (lf 12953329821) (lf 12953329821)) (node (lf 133603213631667) (lf 4722911483303528562776) (lf 133603213631667) (lf 133603213631667)) (node (lf 139100906021021) (lf 100067235512366) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 954848893111279762) (lf 64877092192278) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 100067236438150) (lf 138554371817676) (lf 100067236438150) (lf 100067236438150)) (node (lf 4353710855362368126998) (lf 1007731) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 4722659250934043246624) (lf 105565599039546) (lf 4722659250934043246624) (lf 4722659250934043246624)))) (node (node (node (lf 13356032135) (lf 15638077641) (lf 138553901154406) (lf 13356032135)) (node (lf 3959660571) (lf 121510263619740) (lf 3959660571) (lf 3959660571)) (node (lf 97318524510375) (lf 4501537042520552914994) (lf 97318524510375) (lf 97318524510375)) (node (lf 136902151184567) (lf 576527830432464958) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 1140973575) (lf 15906611405) (lf 1140973575) (lf 1140973575)) (node (lf 1319063) (lf 127558852821190) (lf 1319063) (lf 1319063)) (node (lf 131953275027600) (lf 16980582645) (lf 131953275027600) (lf 131953275027600)) (node (lf 103366643761306) (lf 131951059927056) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 14161191059) (lf 14228807826) (lf 14161191059) (lf 14161191059)) (node (lf 106113677893785) (lf 130307900334251) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548467) (lf 136905641238713) (lf 1548467) (lf 1548467)) (node (lf 16980091037) (lf 126455514972206) (lf 16980091037) (lf 16980091037))) (node (node (lf 10268893319) (lf 8120901657) (lf 10268893319) (lf 10268893319)) (node (lf 32438747504683) (lf 7449960551) (lf 32438747504683) (lf 32438747504683)) (node (lf 101717107957911) (lf 2072701) (lf 101717107957911) (lf 101717107957911)) (node (lf 106115490054304) (lf 138550948364346) (lf 106115490054304) (lf 106115490054304))))) (node (node (node (node (lf 1138823) (lf 1745097) (lf 136352327729216) (lf 1138823)) (node (lf 819738705199775878) (lf 136354006204568) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 129205167055019) (lf 909359) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352037526) (lf 139104597409980) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 11476770955) (lf 1663051) (lf 11476770955) (lf 11476770955)) (node (lf 12550627475) (lf 194621209395299) (lf 12550627475) (lf 12550627475)) (node (lf 96768768655502) (lf 134156727894194) (lf 96768768655502) (lf 96768768655502)) (node (lf 136902151184537) (lf 8658034753) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 11745222795) (lf 1712209) (lf 11745222795) (lf 11745222795)) (node (lf 87971266216078) (lf 66528037642343) (lf 87971266216078) (lf 87971266216078)) (node (lf 63225878470707) (lf 8121147447) (lf 63225878470707) (lf 63225878470707)) (node (lf 68723570860061) (lf 131951596797976) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 14161240211) (lf 14832836821) (lf 14161240211) (lf 14161240211)) (node (lf 30239724216359) (lf 1941613) (lf 30239724216359) (lf 30239724216359)) (node (lf 2007225) (lf 136905573990584) (lf 2007225) (lf 2007225)) (node (lf 4228341807) (lf 105565330604086) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 11208302727) (lf 843847) (lf 1966192) (lf 11208302727)) (node (lf 6789122479188201341064) (lf 67076383916058) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 128654538793098) (lf 132506789224625) (lf 128654538793098) (lf 128654538793098)) (node (lf 66524816023607) (lf 1056887) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 13624369291) (lf 14027432139) (lf 13624369291) (lf 13624369291)) (node (lf 121506572230797) (lf 16242262243) (lf 121506572230797) (lf 121506572230797)) (node (lf 62126769446959) (lf 2007157) (lf 62126769446959) (lf 62126769446959)) (node (lf 4501284810151336230938) (lf 3309867) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 7674566190327676371080) (lf 131955422757064) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35736342700049) (lf 136905372803273) (lf 35736342700049) (lf 35736342700049)) (node (lf 12550824083) (lf 974951) (lf 12550824083) (lf 12550824083)) (node (lf 139101174472891) (lf 105563585773596) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 86321931657363) (lf 16443416725) (lf 86321931657363) (lf 86321931657363)) (node (lf 127005875364007) (lf 139104127639757) (lf 127005875364007) (lf 127005875364007)) (node (lf 1098981675520901268) (lf 1024123) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 4722659250934311747632) (lf 133053121708086) (lf 4722659250934311747632) (lf 4722659250934311747632)))) (node (node (node (lf 13355835527) (lf 15638012103) (lf 128658296356966) (lf 13355835527)) (node (lf 7969822190145161576584) (lf 139103053717661) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4058562945784431853606) (lf 132506722107568) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 12416639129) (lf 974959) (lf 12416639129) (lf 12416639129))) (node (node (lf 112160656171146) (lf 14832771277) (lf 112160656171146) (lf 112160656171146)) (node (lf 10805797007) (lf 4353927054535982366758) (lf 10805797007) (lf 10805797007)) (node (lf 132504104607919) (lf 16712114419) (lf 132504104607919) (lf 132504104607919)) (node (lf 102816351084699) (lf 95667175669776) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 3025491222364862709779) (lf 679955) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 10805780625) (lf 1925227) (lf 10805780625) (lf 10805780625)) (node (lf 133602945163411) (lf 4722911483303528431672) (lf 133602945163411) (lf 133602945163411)) (node (lf 12953559197) (lf 102266258800686) (lf 12953559197) (lf 12953559197))) (node (node (lf 1237015) (lf 1777753) (lf 1237015) (lf 1237015)) (node (lf 126455515504774) (lf 138554573168844) (lf 126455515504774) (lf 126455515504774)) (node (lf 4353710855362368028694) (lf 8255332411) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 106115557171377) (lf 1523770) (lf 106115557171377) (lf 106115557171377)))) (node (node (node (lf 84122371432583) (lf 14027399305) (lf 131957099724906) (lf 84122371432583)) (node (lf 10537361555) (lf 138553297895580) (lf 10537361555) (lf 10537361555)) (node (lf 97318524510351) (lf 4501537041969656250418) (lf 97318524510351) (lf 97318524510351)) (node (lf 136901614297241) (lf 8658067577) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 3154255887) (lf 14832738445) (lf 3154255887) (lf 3154255887)) (node (lf 1319055) (lf 127558852821158) (lf 1319055) (lf 1319055)) (node (lf 1080969475564880016) (lf 16712114389) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 102816283967642) (lf 100065759117336) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 10403111059) (lf 16242073746) (lf 10403111059) (lf 10403111059)) (node (lf 106113677893777) (lf 129758144512202) (lf 106113677893777) (lf 106113677893777)) (node (lf 1466517) (lf 136905641107641) (lf 1466517) (lf 1466517)) (node (lf 4362592315) (lf 128654538260526) (lf 4362592315) (lf 4362592315))) (node (node (lf 12282175639) (lf 136903762026649) (lf 12282175639) (lf 12282175639)) (node (lf 32438747488267) (lf 909419) (lf 32438747488267) (lf 32438747488267)) (node (lf 101717107859607) (lf 4722929499901061201980) (lf 101717107859607) (lf 101717107859607)) (node (lf 106115489988768) (lf 1572928) (lf 106115489988768) (lf 106115489988768))))) (node (node (node (node (lf 1204359) (lf 1745101) (lf 138551351017536) (lf 1204359)) (node (lf 1253401) (lf 136354006106264) (lf 1253401) (lf 1253401)) (node (lf 129204361715851) (lf 1974385) (lf 129204361715851) (lf 129204361715851)) (node (lf 100617260679318) (lf 139104597278908) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 10403045515) (lf 876619) (lf 10403045515) (lf 10403045515)) (node (lf 12550627467) (lf 133606435250403) (lf 12550627467) (lf 12550627467)) (node (lf 96218677297294) (lf 134156727763122) (lf 96218677297294) (lf 96218677297294)) (node (lf 1116998273120780440) (lf 8657969217) (lf 1116998273120780440) (lf 1116998273120780440))) (node (node (lf 11745222791) (lf 7583965201) (lf 11745222791) (lf 11745222791)) (node (lf 1318945) (lf 136905372803303) (lf 1318945) (lf 1318945)) (node (lf 12550856883) (lf 7986896999) (lf 12550856883) (lf 12550856883)) (node (lf 68723839311901) (lf 136349643374616) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 14161436819) (lf 16443449557) (lf 14161436819) (lf 14161436819)) (node (lf 30239724199943) (lf 68727060930667) (lf 30239724199943) (lf 30239724199943)) (node (lf 1548437) (lf 136904768684216) (lf 1548437) (lf 1548437)) (node (lf 4228309039) (lf 1490998) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 13355786375) (lf 13423403142) (lf 1982578) (lf 13355786375)) (node (lf 7969714099905612644488) (lf 67075712827418) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 128655344099466) (lf 132506990739664) (lf 128655344099466) (lf 128655344099466)) (node (lf 66524279136281) (lf 1056879) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 13624500363) (lf 14832738507) (lf 13624500363) (lf 13624500363)) (node (lf 6936696433977169445004) (lf 1892455) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 62125695688721) (lf 68727597867123) (lf 62125695688721) (lf 62125695688721)) (node (lf 4501284810151336165402) (lf 3293509) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 7674638256168252850316) (lf 114912656949392) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 10805813401) (lf 131957033582792) (lf 10805813401) (lf 10805813401)) (node (lf 16308986035) (lf 974903) (lf 16308986035) (lf 16308986035)) (node (lf 12685107357) (lf 1277980) (lf 12685107357) (lf 12685107357))) (node (node (lf 10268876947) (lf 64877092290630) (lf 10268876947) (lf 10268876947)) (node (lf 127005338427527) (lf 139104396091597) (lf 127005338427527) (lf 127005338427527)) (node (lf 1499191) (lf 8389615675) (lf 1499191) (lf 1499191)) (node (lf 4722659250934311747616) (lf 136351656640566) (lf 4722659250934311747616) (lf 4722659250934311747616)))) (node (node (node (lf 11208417415) (lf 13490512009) (lf 131956831289446) (lf 11208417415)) (node (lf 7969822190145161560200) (lf 139103053652125) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4058562945784431853582) (lf 1990771) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 16711622839) (lf 974911) (lf 16711622839) (lf 16711622839))) (node (node (lf 1171471) (lf 15906513101) (lf 1171471) (lf 1171471)) (node (lf 1319067) (lf 4353927053985891008550) (lf 1319067) (lf 1319067)) (node (lf 132503030849681) (lf 16980549875) (lf 132503030849681) (lf 132503030849681)) (node (lf 103366643826858) (lf 105562780467216) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 10134659219) (lf 133604958691475) (lf 10134659219) (lf 10134659219)) (node (lf 12953329817) (lf 4501501009324950503466) (lf 12953329817) (lf 12953329817)) (node (lf 133603213598867) (lf 4722911483302723125304) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980123837) (lf 105564793733166) (lf 16980123837) (lf 16980123837))) (node (node (lf 3691192343) (lf 8120901717) (lf 3691192343) (lf 3691192343)) (node (lf 126456052375686) (lf 7584211047) (lf 126456052375686) (lf 126456052375686)) (node (lf 4353710854812276670486) (lf 1007723) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 106115557105825) (lf 128655343566906) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 110510650499207) (lf 15638143177) (lf 133056611369066) (lf 110510650499207)) (node (lf 10537361547) (lf 138553297830044) (lf 10537361547) (lf 10537361547)) (node (lf 96218744414351) (lf 134706483585203) (lf 96218744414351) (lf 96218744414351)) (node (lf 12953526425) (lf 8658067569) (lf 12953526425) (lf 12953526425))) (node (node (lf 96216999387275) (lf 15906480269) (lf 96216999387275) (lf 96216999387275)) (node (lf 1269911) (lf 127558852591782) (lf 1269911) (lf 1269911)) (node (lf 131954281685136) (lf 8121147507) (lf 131954281685136) (lf 131954281685136)) (node (lf 1548349) (lf 105563317338136) (lf 1548349) (lf 1548349))) (node (node (lf 12013723795) (lf 14564368595) (lf 12013723795) (lf 12013723795)) (node (lf 864779649611399312) (lf 129758144512170) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 2007219) (lf 136904835801273) (lf 2007219) (lf 2007219)) (node (lf 4362592311) (lf 131953073193006) (lf 4362592311) (lf 4362592311))) (node (node (lf 100615582834823) (lf 136903761928345) (lf 100615582834823) (lf 100615582834823)) (node (lf 58827831894059) (lf 7449960495) (lf 58827831894059) (lf 58827831894059)) (node (lf 100617327796375) (lf 4722929499900524331068) (lf 100617327796375) (lf 100617327796375)) (node (lf 106115221553312) (lf 126456722931776) (lf 106115221553312) (lf 106115221553312))))) (node (node (node (node (lf 1204363) (lf 14228750536) (lf 1884262) (lf 1204363)) (node (lf 119307817394327) (lf 67076383981642) (lf 119307817394327) (lf 119307817394327)) (node (lf 129205167022219) (lf 132507057856721) (lf 129205167022219) (lf 129205167022219)) (node (lf 1515577) (lf 139104060407996) (lf 1515577) (lf 1515577))) (node (node (lf 11476787339) (lf 13691871370) (lf 11476787339) (lf 11476787339)) (node (lf 837755303000948874) (lf 15705358563) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1450033) (lf 1099011914909499570) (lf 1450033) (lf 1450033)) (node (lf 1531963) (lf 3293443) (lf 1531963) (lf 1531963))) (node (node (lf 97316510998665) (lf 132505178579089) (lf 97316510998665) (lf 97316510998665)) (node (lf 35736342732825) (lf 132506789404873) (lf 35736342732825) (lf 35736342732825)) (node (lf 12282388627) (lf 974963) (lf 12282388627) (lf 12282388627)) (node (lf 12953559227) (lf 95667980976156) (lf 12953559227) (lf 12953559227))) (node (node (lf 7748434236364146507923) (lf 16443482325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56628540203047) (lf 139104396091627) (lf 56628540203047) (lf 56628540203047)) (node (lf 2007229) (lf 8389615731) (lf 2007229) (lf 2007229)) (node (lf 1581121) (lf 126456051843126) (lf 1581121) (lf 1581121)))) (node (node (node (lf 10134610055) (lf 14027399367) (lf 2031736) (lf 10134610055)) (node (lf 7969822190145161576596) (lf 1810525) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094009387) (lf 132506990739632) (lf 4094009387) (lf 4094009387)) (node (lf 66524816023577) (lf 1056831) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 7453250302387237781643) (lf 15906480331) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8117288054694580748428) (lf 4353927054535982596166) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 62126769446929) (lf 139104933028083) (lf 62126769446929) (lf 62126769446929)) (node (lf 4501284809600976371738) (lf 3318163) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 7674638256168252850312) (lf 1728595) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 10805813393) (lf 136355080093896) (lf 10805813393) (lf 10805813393)) (node (lf 102816619585683) (lf 2039929) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980091067) (lf 128653330300956) (lf 16980091067) (lf 16980091067))) (node (node (lf 10537345173) (lf 64877092290582) (lf 10537345173) (lf 10537345173)) (node (lf 127005875298439) (lf 131957302051020) (lf 127005875298439) (lf 127005875298439)) (node (lf 4353710855362368127014) (lf 8255332459) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 4722659250934311682080) (lf 138550679928886) (lf 4722659250934311682080) (lf 4722659250934311682080)))) (node (node (node (lf 13355901063) (lf 14564335817) (lf 133056342933606) (lf 13355901063)) (node (lf 1269787) (lf 138553297895628) (lf 1269787) (lf 1269787)) (node (lf 4058562945784431820814) (lf 64329148555347) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 106115288719513) (lf 909375) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 1140973579) (lf 14027432077) (lf 1140973579) (lf 1140973579)) (node (lf 10805764239) (lf 128108608643239) (lf 10805764239) (lf 10805764239)) (node (lf 132504104607889) (lf 139104933028053) (lf 132504104607889) (lf 132504104607889)) (node (lf 103366643826842) (lf 1179664) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 10403094675) (lf 16242082003) (lf 10403094675) (lf 10403094675)) (node (lf 12953329809) (lf 4501501008774590709802) (lf 12953329809) (lf 12953329809)) (node (lf 1515699) (lf 136905641238745) (lf 1515699) (lf 1515699)) (node (lf 139101174472861) (lf 1425454) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 10268893331) (lf 8120901705) (lf 10268893331) (lf 10268893331)) (node (lf 1400875) (lf 925807) (lf 1400875) (lf 1400875)) (node (lf 101717107957927) (lf 1007675) (lf 101717107957927) (lf 101717107957927)) (node (lf 106115490054320) (lf 133053390143546) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 109960827576454) (lf 14564270217) (lf 138554169589866) (lf 109960827576454)) (node (lf 12550643867) (lf 1859683) (lf 12550643867) (lf 12550643867)) (node (lf 96768768688294) (lf 133605898215603) (lf 96768768688294) (lf 96768768688294)) (node (lf 16711688377) (lf 8658067521) (lf 16711688377) (lf 16711688377))) (node (node (lf 96216999387271) (lf 60478508843022) (lf 96216999387271) (lf 96216999387271)) (node (lf 1269903) (lf 127008761233574) (lf 1269903) (lf 1269903)) (node (lf 1466419) (lf 8121147495) (lf 1466419) (lf 1466419)) (node (lf 35738222026781) (lf 1245208) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 14161207443) (lf 14832804051) (lf 14161207443) (lf 14161207443)) (node (lf 19596148776) (lf 129758144315562) (lf 19596148776) (lf 19596148776)) (node (lf 1548473) (lf 136905574121688) (lf 1548473) (lf 1548473)) (node (lf 4362592303) (lf 133052584837166) (lf 4362592303) (lf 4362592303))) (node (node (lf 12282159251) (lf 136354006204616) (lf 12282159251) (lf 12282159251)) (node (lf 10994520702001000833034) (lf 909415) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 101167352135846) (lf 139104664527069) (lf 101167352135846) (lf 101167352135846)) (node (lf 178126521466952) (lf 128655746220096) (lf 178126521466952) (lf 178126521466952))))))
set_option maxRecDepth 65536 in
private def p2076487 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108e1db812d07ad 0x4b6096812f07a9 0x4b41d9812b0769 0x4be10b8206825b) (w 0x7c21d9c33f055d 0x39c15a43b58252 0x101c161840e884b 0x101c1d9840e884f)) (q (w 0x10ae15282b88853 0xf460ef81dd07a1 0x10a2216c3770731 0x109e203842705ea) (w 0x44a214c1030249 0x4ac0f8442f81ce 0x10ce0f183d48863 0x10d60ed81dd07c1))) (q (q (w 0x10de1a0834d07d9 0xf4a21cc0fd0229 0x221e9c1df03b6 0x7040f5443b82aa) (w 0x10fe0058020887b 0xc32220c2c30565 0xcbc192444385ce 0x7be0ed81ee888b)) (q (w 0x1042223c36b07f1 0x2740044449873e 0x612226c09b0897 0x62c207444f81d6) (w 0x103a228c3e507f6 0xd9c1bd44538682 0x1156197836286f7 0xf921eac1e507a9)))) (q (q (q (w 0x7da22bc3fb03ba 0xa9416e44598266 0x1176128828888b7 0x103a22fc39b081d) (w 0xbb418844618742 0xfec1d1840e88c7 0x119e0ac817e88cb 0x11a61ba837707e9)) (q (w 0xaf2233c0eb08cd 0x3ac092446b81d6 0x11be1b3839888db 0x102a238c1010241) (w 0x53c0c0447388c2 0x85c10e831288eb 0xf341488410842f 0x11e611a82f288ef))) (q (q (w 0x6aa23dc1c503d9 0x9c024447d8286 0x14053447f8046 0x55c0af81b68903) (w 0x12160a181748907 0x23c10fc21f003d 0x70c1bd44878116 0x20403f80088387)) (q (w 0xdf6172837c8913 0x5ca18cc32d0631 0x62c1e2448b81c2 0x6341a9448d8312) (w 0xa401582e086a7 0x63406a83be8057 0x5b6207816d08a2 0xb720c5c18b03e1))))) (q (q (q (q (w 0x6fc0f6448f85ce 0x124e0a1816e8923 0x12561c381670701 0xefa0b7c13f02dd) (w 0x72c1c2449780ea 0xf7409483b88933 0x3f4089412d825a 0xf760c684028773)) (q (w 0x81a167c2cf0619 0x58c1b2449b8422 0x39c158449d86be 0x4fc0dd449f8582) (w 0x128e08281248943 0x12960fe815f03f5 0x6ea253c1510309 0x84410644a982a2))) (q (q (w 0xa6c102829c8957 0xa7613383208537 0xca20f7c1bf03dd 0x51c0c044ad82a2) (w 0x12be1bb845c828f 0x83e10c820f0579 0x11ea258c15f06c5 0x854010447b873e)) (q (w 0xb14189400d801a 0x12ce11282d6842b 0x12d60ae81670369 0xca225bc3030731) (w 0xc8a25cc32102ba 0x1d413844bb8292 0x12fe06980c2897b 0xd8a25ec2790979)))) (q (q (q (w 0xb0415744c182ae 0x130e0eb81f8855f 0xc92262c20b04e1 0xdb41cc44c78292) (w 0x132e16183b28993 0xd4a266c36b0731 0x54079435384f2 0x12e2267c17f0302)) (q (w 0x7040d444d1854a 0x9b6105826c89a7 0x60226ac19f06c5 0xccc25d44d780be) (w 0x12c625883848977 0x136615d80190419 0xb4415c44db8572 0x137e162835e89bb))) (q (q (w 0x131a270c32f0701 0xeb40ff44c78666 0xcfc1d0835083ff 0x91c18843518586) (w 0xddc04c828a8743 0xb6c0168226875b 0xabc18744e385ba 0xb1418644e5867e)) (q (w 0x60400a817e89cf 0x13ae0cc836289d3 0x128a096c1e70259 0x76c21e41e78086) (w 0x7ce0f98466887b 0x11ba233c36b050d 0xd341cc446f873e 0x61d380008947)))))) (q (q (q (q (q (w 0x206fc3a901bd 0xebc0ff4001875e 0xe7e1cf843c83ff 0x7fe13b827503fd) (w 0xe6213ac06504b1 0xdd41cc427785f2 0xe9e014810a85f3 0xa32085c10b0375)) (q (w 0x97c14e428d844a 0xc8c1308328853b 0xea617d82f884c3 0x137a1d7c09f036d) (w 0x17c12c43318662 0x54c03f8180887b 0xd8415b817e89db 0x119e112846689df))) (q (q (w 0xe62144c0990511 0xbdc1cc44f186e2 0x13d6008800889e7 0xe62136c25104d9) (w 0xa440e144f786e6 0x13e61b882868387 0x81a27dc22d05b5 0x1252149c293052a)) (q (w 0x864187429585ce 0xcd419144fd8622 0xafc10982ba89ff 0x6ec0ac81b88427) (w 0x41c05081b88a03 0xe9e1d381b68143 0x8fa281c15102fd 0x6640fb423f844a)))) (q (q (q (w 0xae400c80f08a0b 0x84426d45078576 0x9ec10342118572 0x68c0fe427d84fa) (w 0x98c119812e8a13 0x142e165849c825f 0x143619c819506c1 0x143e19c81cf0709)) (q (w 0xd8a288c2c50939 0x5140db4513832a 0xadc0c14515839a 0x14660a780088a2f) (w 0x12aa1aec35d0a2d 0x25c0614517802e 0x9b61a2826c8a37 0x6da289c3330a25))) (q (q (w 0x534192451d82a2 0x57c1c1451f8666 0x148e0af83848a43 0x9d619082750645) (w 0xd8a292c2e9040d 0xb1407945278676 0xd940cd850681e7 0x9de1b782768a53)) (q (w 0xa621b7c32d06f5 0x36c0fc437b8406 0x14b60cc81f88a57 0x9c2297c0d103f5) (w 0xb1429445318412 0x14ce09f831a8a53 0x7e229ac25104dd 0xce41c2453783aa))))) (q (q (q (q (w 0x14ee19c83828a73 0xd7e1c0812f06bd 0xa1a257c099095d 0xcd41c1453d84a2) (w 0x13e612884f88a7f 0x150610382390619 0x7e22a1c16706c1 0xa7c158454581a2)) (q (w 0xe541c783548a8f 0x7e40b3836286ab 0x137615284dc8a93 0x152e00a805f0011) (w 0x6e22a6c2fb07d1 0x3dc08a454f8202 0xfb60c783ec8aa3 0x6ea2a9c1030375))) (q (q (w 0xda41be4555820e 0x118e123846286fb 0xc9227bc34509ed 0x974190455784b2) (w 0xfc091455984ca 0x157609a81208ab7 0x48a2afc1030371 0x962185c2b70616)) (q (w 0x5641c2456184ba 0x159608681248ac7 0x10f22b3c1350245 0x5340da443d84ba) (w 0x29405180088ad3 0xb7411782268ad7 0x80c142456d85c2 0x6740fc42838506)))) (q (q (q (w 0x6da2b7c1d3050b 0x74c0fc457182aa 0x36006804a8ae7 0x6d22bac0d703f9) (w 0x14d22bbc1b900c2 0x8941454535868e 0x122e24582be8af3 0x222bdc5330309)) (q (w 0xa8415a457d80ba 0x160608085008aff 0x3722c1c0eb0305 0x3f420440dd8266) (w 0x7be06481ee81fb 0x3f41f94585879a 0xe0c11c829881fb 0x3dc2504587870a))) (q (q (w 0xace07382b28943 0xafa2c4c03b022d 0x20a008c0110026 0x15f2009c003000e) (w 0x162e0c1817f0102 0x10322c6c0e7080d 0x85c292458f864a 0xc36165830c8a4b)) (q (w 0x13042ac832f04e9 0xb822c8c32f0646 0x1322117c2dd045e 0x156413a4593873a) (w 0xf441ea83e28b2b 0xf562c683e487a3 0xc8a2c6c1c50799 0x134a260c5950982))))))) (q (q (q (q (q (q (w 0x41d544d386da 0x9427a40ff81fe 0x482012c121023e 0x2940dc43ab817e) (w 0xe5c122823e89eb 0x16560228008847f 0xc3c189823505e1 0x166602185948b2f)) (q (w 0x832219c43307e1 0xa9415d459b8426 0x55c0af81b48b3b 0xe44128828c8b3f) (w 0x168605a81b6851b 0x9622d1c15702be 0x67422b45a584be 0xf4c21945a78326))) (q (q (w 0xfc40f083e287a7 0xb9c18743f1886a 0xf5c0f283e48867 0x16a61978382886b) (w 0x12402782370065 0x16ae0e381f8846f 0x67c2d545ad833a 0x16be0cf81fc8b57)) (q (w 0x40c11cc23905dd 0x167c177c3850706 0x55c0da45b182c6 0x16d60e585b383f2) (w 0x6da2dbc1cf0369 0x16022dcc1f902ae 0x1dc06145bb814a 0x7242dc45bd8146)))) (q (q (q (w 0x16fe03c80088393 0x115a2e0c4c507f9 0x15b20e4c09f0392 0x71c2dc45c38206) (w 0xf240ee83ca8b73 0xf2e2dc84568793 0xb822d9c1c70b65 0x40c2d942e18206)) (q (w 0x16e622b84350812 0x15e61c884770af1 0xe5c1c8822505a9 0x15e41c182e30723) (w 0x7e40b185b301ee 0xf2c04b81c9038e 0xfba0e4c4570b72 0xc921e5c40503ba))) (q (q (w 0xe122b8c57100c6 0x7e22bcc3830472 0x48a2d8c1c70b62 0x92a008c01101da) (w 0x92e11a8219060e 0x15f400780150245 0xa4c1198298801f 0x874166423384ce)) (q (w 0x15f61b08363060f 0x6da126c2050499 0x5740b384b50052 0x48c013810c8b67) (w 0x17160e581f68b73 0x8ce1c18233070d 0xa222e3c2c5061d 0x73c1c1428986ee))))) (q (q (q (q (w 0xb9c1c145c98672 0x1736128831a8b97 0xfea22fc45f0821 0x6640bf44498892) (w 0x17462d3808e8b9f 0x15222e9c1e107c9 0x9e41df45498332 0x9cc2a48279881e)) (q (w 0x15260ed83fb0ba6 0x9e22eac1db07f5 0x5740bf45d78332 0x2e40ae81808bb3) (w 0x175c13c84eb0bb7 0x17542a485d304e6 0x9e013811e8a93 0x1ec2e8815b0301))) (q (q (w 0xf942d380d504e6 0x15240f081db07f6 0x9e013812283c3 0x165c1b082650a49) (w 0x1fc23a452586ca 0x28c0a581b688eb 0x24052854e8a93 0x9e22cbc1c70a92)) (q (w 0x30a2e8c27306ca 0x5140c045d78ad6 0x2423a84568bbb 0x175c05a85810b2e) (w 0x12d22c0c56b0906 0x1bc04a44b58206 0xbf617e8438812b 0x10e610082050501)))) (q (q (q (w 0xdba06cc0d90add 0xe741be436f8736 0xd4e1a6835286fb 0x45216bc37505ad) (w 0x76c269439b83be 0x10c60ef843089a7 0x15c2245c3430915 0xbec259415582aa)) (q (w 0x9de1a282768967 0x7da1a2c3a50861 0xbd4265443182c6 0x10ac15284d88997) (w 0x120600184808857 0x13660c881d503ed 0x7da2b7c5b9023d 0x1fc0a345718322))) (q (q (w 0x165e1158226828f 0x9c22dcc10d0241 0x2e40fe4271872a 0x174c09185d502f6) (w 0x175e0ac818082f7 0x174c0bd819103ee 0x78c1eb417b8baa 0x175a0bdc17b03c7)) (q (w 0x64425281f7016e 0x2de2ea817b0ba6 0x15f20bdc20b0831 0x18c19445df81d6) (w 0x1fc0a981848bc3 0x178e2ef818282a7 0x9c2012c0290049 0x84c16842718416)))))) (q (q (q (q (q (w 0x5240bf45e58576 0xd560f083548bcf 0x10c09080290185 0xe5c1ca84408bd3) (w 0x101c136840c8883 0x110610584408bd7 0xa7413a45ed880e 0xd460f08350853b)) (q (w 0xb7416d802d0211 0x42606884c2805b 0x754261c19103f1 0x15ca2f8c0d70bdf) (w 0xb141b0457381a2 0x17d60ac84ce8be7 0x17de2c580e90011 0x52419985df02fd))) (q (q (w 0xb7411782f28bf3 0x17ee0ca85d2845f 0x100a2cdc59b057d 0x174c0ed81910bf6) (w 0x17f629a840c8bf7 0x17ec2fc807303c2 0x103c2e981e3060a 0x103c0ae85de8bf3)) (q (w 0x17ec2fc81830302 0x177e18281e30ba6 0x160c0c180e10bda 0x17b60f185d30322) (w 0x60c1fe80e10881 0x78c2e981db0b06 0xff2220c5df0bda 0x55c161818501d6)))) (q (q (q (w 0x17b4220818706aa 0x177c0f185d303b6 0xff4298846a8883 0x61c1aa82c10586) (w 0x177c03981e1072a 0x76c2e9844103c6 0x52415585e486ab 0xd3c1aa817f060a)) (q (w 0x20400481e70bbe 0x78c2e9844100fe 0x1cc0f083950b82 0x10021aac1db0882) (w 0x93c18b829f064e 0xb0c195826f0562 0x3ac0be83fd06a2 0xe5c1ca835501c2))) (q (q (w 0x177c0f181db03c2 0x76e2e9844100e6 0x784220807304e1 0x78c07581e1880e) (w 0x179c15542718ba6 0x179400481e70322 0x2040ed827103c2 0x177c1a7844100fe)) (q (w 0x76e0f185d3060a 0x102a0f0c1910b15 0x2dc0f185d50266 0x16c0db40b783b6) (w 0x76e16c830e80b7 0x4920f1c5190301 0x5440da403f807e 0xac600b818284e3))))) (q (q (q (q (w 0x54428180150301 0xcdc13183628587 0xcde075817e862f 0x6021a7c1cf036d) (w 0x2dc0d6435182be 0xe0c1848360835b 0xb14283435583ee 0x75419c835487fb)) (q (w 0x1006197836086ab 0x110605b81e507c1 0x6d2235c37308f9 0x67c1aa447d8396) (w 0x50c1a4817086ab 0x2dc1a484928a07 0x14c605b85928927 0x6aa2c9c0d703f5))) (q (q (w 0x53427f45c1816e 0x112419c84648ba7 0x177e03f85f68bab 0x10442f3c3350819) (w 0x16cc02d80088bdb 0x5fc0c0801502ce 0x13222d9c15d02c6 0x2dc19a841108be)) (q (w 0x17f2264c4530606 0x132403d85f984f2 0x58c0ae818100e6 0x2b411d80b08993) (w 0x70c16483cd040e 0x7e42fe85d50ba2 0x103403d80b9017a 0xce4199833b0822)))) (q (q (q (w 0x1cc2d983f30992 0x5741958181099e 0xf5c0b1816902ce 0x1034199840e82d3) (w 0x17b20e1c3490686 0x14a11dc37106d6 0x40a0825300d2 0x3e407180e501be)) (q (w 0x26408a811701f6 0xc0c1f9803b00ea 0x6dc1db83bf079a 0x2d406b80d50ae6) (w 0xf9421a83d702ba 0x7dc09381f902d2 0x134a000c16702c6 0x8ec1cc40538286))) (q (q (w 0x5a41f281c3086a 0xf5a000c0010baa 0x600080698606 0x354066858507f5) (w 0x38e05b839881bf 0xc92072c13103f5 0x1042ae40f982a2 0x82c17f824081f7)) (q (w 0x5a608281208283 0x7b201ec03d08e1 0x98412c41c3816e 0x26c061423b8652) (w 0xccc26a424180ee 0x9860cf857284a7 0x92413e8331040d 0xe62123c215048e)))))))) (q (q (q (q (q (q (q (w 0x55c22c4329886e 0x86c189432b82b2 0x2c10f43318442 0x57c0b2808f0116) (w 0xcee03980c2843f 0x11aa071c37301c5 0xcbc1c24343816e 0xdce0a185c08693)) (q (w 0x6a60a180b70351 0x45c0ba80350675 0x11ae15285908677 0x8e62d482390691) (w 0x166a238c2e70621 0x9c00744c9854a 0x3e075858302fe 0x15f226ac0b709ed))) (q (q (w 0xd428d44f782ba 0x6ae05b81170356 0xb9c28dc1630a41 0x115418384008a43) (w 0x16a614982988b0b 0x84c15f80170419 0xb1c12483128b67 0xb1e162850c8493)) (q (w 0x14e2189c3390af1 0x57c0bf450d8526 0xec1cd45d182b2 0x1496292830e8737) (w 0x10861a083470841 0x11ea2eac1290315 0x11ee1fd845708a2 0x17b60a8836f0819)))) (q (q (q (w 0x11ec2f684830301 0x71405a80b908ee 0xfec06280cd079a 0x109223dc411081e) (w 0x40c28044258416 0xfe081803e8bdb 0xc7e18e831f0981 0x6040b3808706c5)) (q (w 0x2d40a2819b036e 0xea42f68408810f 0x112405a84b707ae 0xdac1f2834d08ae) (w 0x21c23d45fb8822 0x88400f40878bf6 0x21e06a80868443 0x102a1b4c36907dd))) (q (q (w 0xd2c1f343ef873a 0x87414043e7869a 0x11ee1b1836104c6 0xeee24683ed0775) (w 0xf7624683dd0779 0xfb619c81a106c5 0x10761b883750839 0x10220dcc5510371)) (q (w 0xbac13e448d86ea 0x17ee13e83ec8aa3 0xe6a2ffc31305da 0xea4204439b8252) (w 0x10341b884a28c03 0x180e1f28303029a 0x180c0dd80f70735 0x34c1fd83b70606))))) (q (q (q (q (w 0x17fa1cdc3d7016a 0x102c2e482e7039e 0xe6c04383fb074a 0x11441da83b6810f) (w 0xf5c06280d307f6 0x1622043c08708ca 0x2e42ee439b8252 0x17760c985dc8bff)) (q (w 0xf5a043c0870172 0xf42301c3fb03be 0x21e04385a70bfe 0x13322d3c5d5081d) (w 0xf841fc834d0606 0x175618184a287f3 0xfe420883e506da 0x4a406f43f98892))) (q (q (w 0x21c1eb83f3076e 0xace10582b281bf 0x139c302c2c1080e 0x1032303c2e70886) (w 0x504203846b0686 0xbf420486070486 0xec09481bf0132 0xf941db840b079a)) (q (w 0xe341f983a5019a 0xf5c1fc80df0716 0x37e069808707a6 0xf9406285a7076d) (w 0x119404383d307ae 0x37e1fd80d301be 0xe6a121c0990b81 0xedc18182fd81c2)))) (q (q (q (w 0x66c05c80d30306 0x37c04383d307ae 0xfcc181842c8737 0xf4c1eb839b08a6) (w 0xbf41db439b810e 0x66c05c80d30306 0xf5c1cd838d08ca 0xfec06f808707a6)) (q (w 0x3840c38182810f 0xd9206fc11703e2 0x56c0454117858a 0xbf60a2834e82b7) (w 0x13a40c1800b02b5 0xb2c1b2400b80fa 0x22a03ec27d040e 0x9cc29a415b80de))) (q (q (w 0x6f40f481b886cb 0x7a623283988373 0x4a42058247076d 0x1492123c1270256) (w 0x844294439b858a 0x2842df80c28423 0xfb2050c5bd013e 0x6da1f6c5c90aa2)) (q (w 0x1ec2ee43f9829a 0x6841998362885b 0xba617483a089d3 0xe861b58375083d) (w 0x8ca212c34d0849 0x10cc23882e70432 0xd8c135808e8433 0x1f60cd827d00fa)))))) (q (q (q (q (q (w 0x8ce08984a10675 0x9ae1a58347082d 0xc8a19dc1430b99 0x99c2d4441782ae) (w 0x99e1c1838709fa 0x13b41ae85610641 0x66c197840108aa 0x684200432180f6)) (q (w 0x102c23185fa86bb 0xf5c09483b70256 0xc0c30181e9024e 0x10021c3c3d706ee) (w 0xacc14f82c1082e 0xace1978303084a 0x105e1bb84b707ad 0xb21dcc3030771))) (q (q (w 0x39c1dc840905ce 0x69c1eb84070552 0x84616282108867 0x10cc108829f0675) (w 0xf92219c377081a 0xd7c27342b38566 0xb1426f827d05da 0x10cc19782b3080e)) (q (w 0xf5c20b83a50816 0xc0c30181e907ca 0x7a61c3837707ae 0xace1eb83b90811) (w 0x69c15982a90059 0x2c07941a785da 0x38416381a70802 0x66c205818300fa)))) (q (q (q (w 0x1ec20b8465074a 0x180c043838703d2 0x101c190840c8017 0xd341a5834707ca) (w 0xe62005c00b08a6 0xddc1eb83030c06 0x6aa03ec00b0892 0x6040c1813f01c2)) (q (w 0x103403d819b048e 0xd2c1a383e5080e 0x70403e8453069a 0x21c1bb800b0822) (w 0x15b2005c3d70606 0x8cc20480f7014a 0xaa407382770226 0x10341a68303080e))) (q (q (w 0xfb41a6860080fb 0x133420840f387ca 0xf5c18180f3034f 0x1092079c3e5069a) (w 0x10320d5c3030542 0x101c15381ab0ba6 0xd7415541ab8812 0xf5c0d58211058a)) (q (w 0x11241d2840b07da 0x2c1f9860301e6 0xbe420440f387ca 0x99a0d5c34d0606) (w 0x69c17482e7039e 0x4a420583b70356 0xd3418181270256 0xf9423281aa8253))))) (q (q (q (q (w 0x6f407b85688257 0x1f407381eb0226 0x1f60948303080e 0x44e1eb85d507c9) (w 0xdc420682a50ba5 0xfcc1f2807d0226 0xd40dc407d87ae 0x7141e6809f0142)) (q (w 0x10440c581eb037a 0x1144094812b00fa 0xf940798465081e 0xf5c1818603010e) (w 0xfca03ec00b07e6 0xfec005807d085a 0x1f619983608017 0x7e2043c20109b9))) (q (q (w 0x35414240a181aa 0x14da089c1c701e7 0x540464129833a 0x2360b38322802b) (w 0x3540fe412b82b2 0x7e403d85d68317 0x44e089800a834f 0x3540e4844107ad)) (q (w 0x69e06a81a68357 0x6e621b85f307cd 0x117c2f9860506c1 0xf942088303099a) (w 0xf5c29b81670372 0x6e600581f90356 0x111a0e2c5370015 0x17541eb41e986ee)))) (q (q (q (w 0xdb41f2800b0356 0x102c208839d07e6 0x2c06a81b9038a 0x44e089800b033a) (w 0x2c0898197034d 0x44e23d83848017 0x133a0cbc09f0a29 0x69e25d8149054a)) (q (w 0x130a0d5c5ff03f1 0x6440d541b983a6 0x75c29541ab838e 0x13410d8020838b) (w 0x2dc0d740498092 0x8460668240835f 0x16a10dc3750965 0x77c1da405b80ba))) (q (q (w 0x9061b8833a8467 0x902123c0b70a05 0x80c1264241869a 0x75409c8570849b) (w 0x9de172840884cf 0x10520a0c2450281 0x101a122c2f705fe 0xcc400f428585fe)) (q (w 0xf5c09984a4803f 0xace0a2817e8543 0x14640db42c781d6 0x40c0a781ba85cb) (w 0xb962a782e4829f 0x158a032c06509ad 0x6fc0d642e982ba 0xbfc17d8412835b))))))) (q (q (q (q (q (q (w 0x18603085e085f3 0x90a190c1010375 0x1d41234243837a 0xcc617384e28647) (w 0x106a19dc3dd07c5 0x13321aec2fb05ee 0x80c14b435f816e 0x32c1db42978402)) (q (w 0xbec1ff40cb877e 0x9de13b840a86db 0xeb219fc33f0a61 0x10221bac3cd044a) (w 0x4d4124438785f6 0x70e0df81c28493 0x10221bdc20106f5 0x32c1fd437586ea))) (q (q (w 0xe76076855a8197 0x1042085c43b0215 0x67422c43ad87de 0x14740148270876b) (w 0xee621e818084e3 0x9ba1eec19f0a4d 0xee419343e38716 0x6600c82b0864f)) (q (w 0xf8a158c149064d 0xe3408a432780ea 0x17641b14115871e 0xfb607583b9832a) (w 0x1552025c0ab0095 0x1c01240ab814a 0x6040748518804b 0x2d428043ef8306)))) (q (q (q (w 0x105607685808827 0x5340958553054d 0x2d40e4441787f2 0xdbe1b784028837) (w 0x100e224853b08c9 0x57c24a812f06c5 0x100c224846502ce 0x93c128858e8807)) (q (w 0x5641478289084b 0x73c14983f3079a 0xc3422483830702 0x11941fd83a50816) (w 0x100c22484650672 0xc3614782868513 0x57c0ab8385084a 0x4ac20643818712))) (q (q (w 0xa9c1c2826d0807 0x17cc23d8273080e 0x21419c838106c6 0x102411283a50816) (w 0xbb42fd83bf05ce 0xa241fd83a50816 0x12c2136c4650892 0x146c1b142898672)) (q (w 0x8b411343818672 0xc9e1288326845b 0x6ba19dc3bb0675 0x29417e43a58286) (w 0xfcc24883cc85fb 0x138a1ddc26d07f6 0xd8a115c2db0456 0x18411d442586ca))))) (q (q (q (q (w 0x59c0ac832480c3 0x10ce0af8542885b 0xa0203ec19f00f9 0x18c12c443b8016) (w 0x4ac03081b68883 0x10540924061829a 0x111e20a81228257 0x126419281550b49)) (q (w 0x72c0a6833502ab 0x110612f84408893 0x10ba22ac5470981 0x7241f043018602) (w 0x2640d643e1816e 0x3d607a8124835b 0x7da217c2a50ad9 0x5141a844638272))) (q (q (w 0xd4407482e486a3 0x612172c0e90ad6 0xb961728351828a 0x204004856b0641) (w 0xb940bc82e500fe 0xc86080848882f3 0x5e60bc85df05c9 0xb9604f84830211)) (q (w 0x7da1b8c3710819 0x7441d7446582ae 0x41e08384f483a3 0x7e41d7c0d70271) (w 0x12a248c5c508e3 0x11e4115404b8152 0x11e61a3840c8153 0xfea250c1df07f5)))) (q (q (q (w 0x11e427844a58b1a 0x15d223cc40d0606 0x39609880e502be 0x101c20782f5067d) (w 0x102c0b381f30afa 0xa840fe81f90822 0x6ac1f981110bde 0x118407141318322)) (q (w 0x178c206834b05ea 0x5740a484070816 0x2e40c085830656 0x6ac1f981910262) (w 0x114c181835e8263 0xf5c22f83f30822 0xfca0f9c1ab0262 0x6442b9847706ea))) (q (q (w 0x136c2f541fd8356 0xe0c155837b0612 0x9e40ae814905d2 0xd5405c80d10302) (w 0x7f42f781d509b2 0x7f60c881310016 0x17bc0ea85db0b95 0xc242b842a18322)) (q (w 0xd8415485f5005a 0xb60c881a70be6 0x59c0c080b90a59 0xa840f9802d02ba) (w 0x64409881ab03fa 0xbac18b8298805b 0x99c1c18385038a 0xeb40ea83390626)))))) (q (q (q (q (q (w 0xb40c8813108e6 0x99410b8280834f 0x10320e2c5f3022e 0x105421441fd89f2) (w 0x35c2e8852c8533 0xbae06a82808543 0xbd6129830700f9 0x74c0dc80db08c5)) (q (w 0x16c00440db8322 0x6040af851c8323 0xc8425441b982a2 0x646138819083a7) (w 0xc020d3c1a704d9 0xcf418c41e583ca 0xc061a384f084e3 0x37a183c34b0989))) (q (q (w 0xe8c1cc40df83be 0xc5e081812083bf 0xac2138c36704e1 0xda41f442b18666) (w 0xc9422083848633 0xe82190c3a1083a 0xcd4190433d8b6e 0x107419e83a10362)) (q (w 0x6c623483a1069e 0xf320aac1cb02a9 0x41c243218132 0x7ce0f9813103aa) (w 0xa6c09885f104cd 0xb40f9813101b6 0xedc211858881b7 0x66427b84ce83e7)))) (q (q (q (w 0x51c004426781b6 0x66413381e101de 0x1032098c13101b6 0x101c0d383f309aa) (w 0xd7c1f94147848a 0xbd40a341e18822 0x36a0a3c1ab01b6 0x141209cc1390542)) (q (w 0x4e606d81390ba2 0x145c15f81e70555 0x60c09c81490772 0x4c406d81990b9e) (w 0x3840f94131828e 0xfcc05b840b0606 0x51c09880eb07ae 0x59c06b852c8273))) (q (q (w 0x60e06d819906c2 0x66405b82b108f1 0x3ac1eb81a707e6 0x13ac06d8131028e) (w 0xadc06b852d02ce 0x4c406d81390306 0xc4206dc1ab028e 0xb406d413185e2)) (q (w 0x36e07582be805b 0xb6a09cc2f309c5 0x18020a3c23d0462 0x86c1fa4183875a) (w 0xc6c09f844e8333 0x69e18a829f0552 0x6ae131812f0a81 0x7ce219846b0599))))) (q (q (q (q (w 0xeda118c29f093d 0x3261e683fb0192 0xfca11ec0d50a11 0xccc260424586ee) (w 0x87417381f284c7 0xa2417484330362 0x86a0f9c34909c2 0x58c291421b81ee)) (q (w 0xa2603a830684cf 0x8d62e382350429 0xcc2063c0c70799 0x15a214dc2e709f6) (w 0x6c00a42a1838e 0x18c02f81b8802b 0x17e0a884ad0476 0xf8a031c0ed0bc9))) (q (q (w 0xa7c16b42b184a2 0xfa407b822500c2 0x2e420a85ed024a 0x7241e880b50176) (w 0x7741cb83f107d6 0x4040cc42e987f6 0x24021846d01ee 0x54c14f80b70102)) (q (w 0x113a0ccc0eb0556 0xaac0cc82f38292 0x162c081859e8333 0x66415281e707ee) (w 0x66617480b701d6 0x129c04085d10321 0x3dc16b42f587a6 0x8941cb80a50952)))) (q (q (q (w 0x24051810a85af 0xf6c17a80ef05ae 0x6641e983df054a 0x42e17484a1053e) (w 0x12841e9805f07bd 0x166c00b82f280bf 0x113a0ccc0db01d6 0x166c00c801702ae)) (q (w 0x17c06dc0eb01b6 0xd4202fc2e90216 0xf4c15f859b002e 0x119c1ed401781b6) (w 0x42e1e3829104a2 0x2ac00480a30905 0x3bc0bb810b05af 0x17c06d83d3002e))) (q (q (w 0x12240f140178942 0x5160a280aa83c7 0x166a174c0ef03c6 0x42a00cc2bf0032) (w 0xf4c00b801905d2 0x5e250805f01b6 0xb5a00cc5330301 0x15ec1e980ef02ee)) (q (w 0xa7c1ca836b0032 0xc5400b82510556 0x514244401980be 0x5c15583d30032) (w 0x69a00cc05f062a 0x12241ca836b04a2 0x3ac18a82ab03ce 0x5e02f80170032))))))))) (q (q (q (q (q (q (q (q (w 0x40c05d80b90255 0xae428b849c8033 0xfa4112853c8217 0xf441e482910032) (w 0x17c00b83f10392 0x5e1fd81dd06d6 0x10a200cc2ab01b5 0x17e0a781e70b2a)) (q (w 0x17c00c81d3094d 0x159202fc0eb013e 0x11b2095c009008a 0xa7c09580430436) (w 0xfd400c81530332 0x662095c0b701d6 0x12240d34145854a 0x5141fb80db04a2))) (q (q (w 0x3ac02f812b03ce 0xdac3018395016e 0xfca00bc457002e 0x5f42c0405f816e) (w 0x10c00181bb024a 0x65c02f40db8202 0x3a42b5412b88ae 0x29406d40e9830a)) (q (w 0x106c0a7c17901b7 0x77427c83ea82a7 0x170c1f4822507f6 0x5c0a984170552) (w 0xf2414883fb03ba 0x160200bc12b029e 0x2e400b80030086 0x2dc1f9814f0392)))) (q (q (q (w 0xb421a40178c06 0x1204061412b802e 0xaa20a7c04500f2 0xc5c099822f0542) (w 0x71c2af41538206 0x15dc00441778166 0x54c0fa80ed020e 0x40c0bb83170852)) (q (w 0x2dc1f9802d0392 0x41e095801706f2 0x3fc14380510515 0xe440878039006e) (w 0xedc112837d047e 0x2dc1b5840904ee 0x11dc083812b0222 0x72406b830501a2))) (q (q (w 0x5c1bc802d00be 0x58c0518556806f 0x71c22c83f90656 0x81412681308073) (w 0xb40e480d70072 0x34423b81fd0266 0x102c0838409044a 0xde4016805f0392)) (q (w 0x5e00b812b006e 0x49201bc19f08b1 0x61201cc0ed008a 0x159c06e40518912) (w 0x1ec2c140d78246 0x376099818a80f7 0x3fe0e6809f0abd 0x11b201fc0ed007d))))) (q (q (q (q (w 0x1fe227807f0b32 0x113c03f81050911 0x79c0ab858a80ff 0xfea03fc07f01d6) (w 0xc2c2714107805a 0x76c26d410f8496 0x10fc027810f821e 0x16e0e6805a809f)) (q (w 0x4ae139849d04f1 0x120c0d9833502a9 0x4c60e581f70542 0x4cc150833505dd) (w 0xb82098c1cb0262 0x72c2af802b045a 0x2942af402b8932 0x2cc21441538396))) (q (q (w 0xaa40a9800901da 0x157c08185770056 0x16c409881cb0af2 0x2d42d8402b8266) (w 0x4cc0e5815d036e 0x168c0fd402b8056 0xae0e5802b03ee 0x1c6134805700e1)) (q (w 0x6dc038819f02d5 0x1242038c1cb05ca 0xd540e5807102ae 0xae287802b0672) (w 0x17e2038c02d07c9 0x1c424b84490056 0xefc03a85fc8057 0x72c079802a8167)))) (q (q (q (w 0x4c62d5826c8057 0x9b409885b508bd 0x104a098c0f701fa 0x3f609880fd01ee) (w 0x9b2098c1c704d9 0x2841df407180e2 0x286038826d00ea 0x17cc20381e500e1)) (q (w 0x49c22f819f02ba 0x55c050415384da 0x7e40b6817082ab 0xf9409f838f0716) (w 0x54c1aa8157005a 0x54e0aa826d01fa 0x11c208ac1270229 0x4441368473033e))) (q (q (w 0x1194136415382a6 0x6a20a9c15902a6 0x23420641558712 0x1c40a980fd02aa) (w 0xfcc15682a7037a 0xb14219408d8262 0x23622f808d080e 0xb141fe807d0555)) (q (w 0x794203416d805a 0x7dc093811102da 0x9b4046845f033e 0x9b2046c07101fa) (w 0x9e419340f381e6 0x9b401683e5077e 0x9b40ea80f282db 0x5de0ea826c81e7)))))) (q (q (q (q (q (w 0xeda0bcc02b04d9 0x616136803b0b26 0x8941c6838905a9 0xeda0c5c40901fa) (w 0x9b401d8185026e 0x4dc07e8114826f 0xe0a08ac08d02ee 0x45413681770862)) (q (w 0x236046818b05c6 0x151208ac3a708f9 0xf342bc826d06b2 0x54c08a83f30132) (w 0x6bc046826d0222 0x50c0f284070a0e 0x3f4016838907e6 0x8e4155840d024e))) (q (q (w 0x4440a98115011a 0x97c2c340fd84da 0x103419784450692 0xfcc13680d10646) (w 0x61c0d183bf02f2 0x9b407e81fb03ee 0x9b401683e502a6 0x234239826d03aa)) (q (w 0x1032046c08d075a 0x142c10340d18562 0x126c15e40fd87ba 0x3840738407022e) (w 0x16841f9411580e2 0xe3c1c581750286 0x7e4199840d00e2 0x4de136819f02ce)))) (q (q (q (w 0x9b207ec0fd04d9 0x45409b4153833e 0x9f41df807502ba 0x3f41ad826506ae) (w 0x80417540fd80e2 0x3f613680fd040a 0xe3c1c5848507e5 0x101c2d0807101ce)) (q (w 0x54c05081f9022e 0xccc20680fd04da 0x9b40a9816703f2 0x54c1b040a182ba) (w 0xe2c22a40fd8142 0x17cc20380e7071a 0xb0403880a102a6 0xd9420640e781fa))) (q (q (w 0x81421d40e781ce 0x3f608880fd0596 0x39c07e827d092d 0x2840a9836300e2) (w 0x9b408883ae8143 0x11ac2c240e78142 0xf3412181f881fb 0x50c1c4810901ce)) (q (w 0x2340a980fd081a 0xf941d6802b07e6 0x39e136802d0142 0xb407ec34307c9) (w 0x75c1e68099037a 0xfcc0a980e703ee 0x28413683ad0056 0x100411884068133))))) (q (q (q (q (w 0x264206846b0b22 0x2341f2838d0716 0x54c13683ad005a 0x3cc0b640998142) (w 0xb9c050c53f081a 0x117c046847302ee 0x1d4068408d8132 0xb41f28279064a)) (q (w 0x81c12f83bf04da 0x11640b1832b05da 0x2341eb826d076a 0xdea04cc0a108e6) (w 0xf5c13681330a5e 0xe1404c8473011a 0xf5c136845902c6 0x54c04cc473011a))) (q (q (w 0x7e406a847a8143 0xce41368099070a 0x9b40ea80a10132 0x8f4050c45f0133) (w 0x4cc1d640d184da 0x2341eb80d101cf 0xf5a068c09904da 0x264136808d01ce)) (q (w 0x42604c83ac81e7 0x3cc05085af04d9 0xf5c07981210176 0x94c1364115811a) (w 0x5541f941378142 0x6f409b840d0262 0xdc038811501ee 0x2341eb826d0212)))) (q (q (q (w 0x10b40fb40378142 0x85c140825d02a6 0xeb4050803704da 0xde079809901a2) (w 0x6f409881a907e5 0xe240a9807103ee 0x45407b80a104da 0xf5c0738037081a)) (q (w 0xde04c826d011a 0xdc1cc40718652 0x26601b83a8811b 0x138a050c0370999) (w 0x96403182050612 0x8ec25c859d063e 0xa94002801101da 0xa940438138800b))) (q (q (w 0x21e01b84f28023 0x38a068c45b0819 0xa9413140e3806e 0x3ce0a4840c81cf) (w 0x1032084c14d0819 0xa9420641158666 0x4de18a82aa8263 0x7aa0a4c03703e1)) (q (w 0x954206414d806e 0x55618a825682a7 0x10320b6c31504b5 0x5442064175863a) (w 0x5de01b81ec82a3 0x10320bcc3150551 0xdc2514185894e 0x666263840c8317))))))) (q (q (q (q (q (q (w 0xd4a0d3c4d10819 0x9d420641a9806e 0x6ee289840c835f 0x7ba0e5c5590819) (w 0x10ac20641cd806e 0x75e161840c83a7 0x10320edc4ff0819 0x147c20640f981f2)) (q (w 0x79e25c840c83cb 0x10320f5c4bb0819 0xdc11941ed8476 0x7c618a842083df) (w 0xc020fac31504d5 0x12a420641f7806e 0x37e01b80de83f7 0x10320fec2530819))) (q (q (w 0x10bc206406180c2 0x70e01b81c28437 0x103203ec07d0819 0xa742064225885a) (w 0x8c618a8370845b 0x10320dcc1b90819 0xdc0f041918322 0x786131840c806f)) (q (w 0x10320f9c1f30819 0xc5400c4145828a 0x8ce264840c8033 0x1032059c3150165) (w 0x14206423989d2 0x46008840c800b 0x232073c0e70819 0x4cc1cd423b8606)))) (q (q (q (w 0x264204413386aa 0x102c17b8036847b 0x8fe00b83ca806f 0xfea121c0170821) (w 0x5c20f41dd83ba 0xd7416282f88497 0x10c08280f484a7 0x8c404640f58006)) (q (w 0x41409b859a84ab 0xc23680eb04af 0x50c13840038086 0x96e13c85348287) (w 0xf320dfc1bf06e5 0x98e1f9825d835a 0x38a072c0e50015 0xc640464265868e))) (q (q (w 0xffc0e183f484d3 0x11441dd41c3879e 0xefc06383fa84d7 0x9c6043840a84db) (w 0x5a211dc23b07ad 0x3c600480f10b32 0xa5a0b4c20303a5 0x4be09781ab0886)) (q (w 0x60a0e9c1350469 0x7da0c1c3e5069a 0x574212420386ba 0xefc0e381b700ea) (w 0xb41a383e5006e 0x6de0cf80b501aa 0x6dc09980010be5 0x7540894001833e))))) (q (q (q (q (w 0x3540cf80010672 0x2ce05983e48003 0x3540008279005a 0x4dc06b85e48003) (w 0x2e405d8299082a 0x44e00085aa81af 0x44c207832d0351 0x10441df84af07e6)) (q (w 0x11dc01683e5079a 0x2c0ce80dc8227 0xd1c08985ad006e 0x98412d41138002) (w 0xb41f283bf00ea 0xefa089c11301b2 0x4ce08980010252 0x61c1f9832307c9))) (q (q (w 0xac01681d503f2 0x609981130002 0x6841f28143081d 0xefc20882510326) (w 0x14841e1411387e6 0x4ce17d82f70782 0x2dc1a38231011a 0x50e08983f30342)) (q (w 0xaec070849307c9 0x146c2e58309026e 0x61c0c9815f02c6 0x99417b840a8353) (w 0xb642f241a98352 0x97c0aa411f823e 0xb6416884da82ab 0x2fc04d812106f6)))) (q (q (q (w 0x3b4078807700ce 0x3c60058579023e 0x1dc033810d0755 0x16e2033c00b000e) (w 0x70a012c0bf004a 0x31406680998132 0xd1c000811d0186 0x482062c00b016e)) (q (w 0x2c01280c50b32 0x2b40648098818b 0x484086847f0046 0x31406080b90112) (w 0x8642b78067004a 0x146c0b0815501e2 0x57c133816302ae 0x400581a90326))) (q (q (w 0x8e05b8347030e 0xef409981df0789 0x411881430046 0x44c1f980b7068e) (w 0xa3c13384768047 0x120c04b809f08ba 0x6cc23640258462 0x940114067889e)) (q (w 0x422b823c8047 0x96005807b068e 0x28c00480ed0851 0x940818501017e) (w 0x8c1df800b0b76 0x226228814c804b 0x266118826307f5 0x214012800101ee)))))) (q (q (q (q (q (w 0xf32062c0cd015b 0xfcc1db80f1839a 0x314090812707f6 0x9400080bb019a) (w 0x2c2062c0850016 0xb1408b8167025e 0xe1c09e806f0be6 0x25c0448231011a)) (q (w 0xedc078834701fa 0x4f2044c12707f6 0x9041c3829f091e 0x704208834701c6) (w 0xfec1f880c50112 0xfcc011807b07ca 0x40058085004a 0x38e12b80088113))) (q (q (w 0x3c6042802507e5 0xf9207ec06f011d 0x8c40618097074a 0x3dc042802300f6) (w 0x38a089c00b0236 0x3c4089807700f2 0x31400580890232 0xf941a384848113)) (q (w 0x94039800107e2 0x384042802300f6 0x2c03b807901c6 0x38e042802507e6) (w 0x17a4004806b0131 0x40628089011e 0x21401280230016 0x6c049409981ee)))) (q (q (q (w 0x3b4091808901a6 0x214011800b008a 0x15c22680a68127 0x10425f808f0052) (w 0x262014c00b01a6 0x24c01480e30126 0x38c0428023004a 0x25c1d283f28053)) (q (w 0xaf202bc0f70462 0x10408e808b0442 0x2c066821100d6 0x22e02084be80d7) (w 0x2b42f4806b0011 0x15c04580c50112 0xf9407180250956 0x8c005807b0052))) (q (q (w 0x56c0a74029810a 0x48c04480d30036 0x38c014804501da 0x21401280230016) (w 0xa6108844a8037 0xfcc1f281bf0799 0x25c014805787f6 0x15a014c231097e)) (q (w 0x15e11883f30642 0xbc05782230619 0xd9404a80470012 0x48406982510462) (w 0x2f402b806f0016 0x224014807300ee 0x4011807b0242 0x6c01c8085004a))))) (q (q (q (q (w 0x8d410340258016 0x1b4004402984fe 0x10405d80c1090e 0x6c01c80250086) (w 0x6e042800b0046 0x8e13c82c50255 0x45a012c0b304e2 0xfb4301402f832a)) (q (w 0x9e4017840b010e 0x55c0284047868e 0x3e075800f004e 0x63c0f7402787ae) (w 0x32c1df83b7081e 0xec06f4051820e 0xc0c29a83b700e6 0x142035c111025a))) (q (q (w 0x41c065806b005e 0x6c0138231008e 0x2e422340278002 0xbe1f881c90176) (w 0x400d8231004a 0x7ba012c027068e 0xefc1f283b70312 0x941eb80cb07f6)) (q (w 0x96000801b004e 0x6c01282730165 0x8541268028804f 0x1ac1eb4029842e) (w 0x9c0838029001e 0x32c01282730506 0x37a007c0010036 0xc0c01d853500e6)))) (q (q (q (w 0x32c1fd83b70166 0x6c088813b0046 0x8e00781270002 0x9cc13c85110279) (w 0x96007801b0002 0xe07580030b15 0x41c00181870291 0x400d80cb0166)) (q (w 0x8c1eb8025024e 0x1fc00c4003801e 0x40018603001f 0x400181dd07ca) (w 0x73c18980d68007 0xbc14c80cf026a 0x7741f8823f07c2 0xc020801b0002))) (q (q (w 0x8e01f80088033 0x4dc18980630011 0x16ec0e785490046 0x15a011c003026a) (w 0x740254025819e 0xb6424a8293041e 0x24076803900c6 0x26c04e80410406)) (q (w 0x4001813500ae 0x2416c8038803b 0x4641098292804f 0x14e41c180270ada) (w 0x26c00e83130672 0x30c02b81d9013a 0x640008023004a 0x7600181350082)))))))) (q (q (q (q (q (q (q (w 0x464018800d057d 0x4d411780a90272 0x104417b846e801b 0x4d400e83fb0816) (w 0x641a380030002 0x73c2a48008803b 0x15c01e83170306 0x113406140238082)) (q (w 0xfca012c041019e 0x1272013c33b0926 0x43c17882670356 0x8542e381c5058a) (w 0xa6124812103a6 0x48c070802707c9 0x6c001801d0082 0xdbc20240278002))) (q (q (w 0xd3c0de847702ee 0xcec136814b0a92 0xf411b80b50012 0x9240108029004e) (w 0x741ce80250046 0x10400d80010032 0x80421f40198006 0x48c02482370066)) (q (w 0x4dc2d9401d873a 0x140408c81030043 0x104000801d00ae 0x4c05e80b90006) (w 0x8200ec01b0032 0x91c1f2402181fe 0x1042011c3f30676 0xe041fd83e500a6)))) (q (q (q (w 0x3dc16c83650046 0x764286402587e6 0x942f2800d0426 0x40928021021a) (w 0x6400980b900e6 0x4d4020801d0036 0xd9424e40218006 0xe1414982c9004f)) (q (w 0x9a014c1d90672 0x12141344027856e 0xa4013800d06ba 0x38409a8073068e) (w 0x14041f883f30046 0x10400080210232 0x2f405c80730006 0x3600e801b0032))) (q (q (w 0x764058837f02d5 0x1cc012813905b6 0x89c02e8055017a 0x16c08680490062) (w 0x2e41ce8083003a 0xc020800d0242 0x6c0d280190026 0x92402740218002)) (q (w 0x1432011c1230242 0x4e408581d90592 0x43401180250042 0x20c024803100b6) (w 0x74006839d0242 0x6403980b90026 0xc00d80010082 0xc1e8823a8007))))) (q (q (q (q (w 0xe11883470002 0x361eb830303ed 0x34001c00f0005 0x600080030c06) (w 0x81a001c1cb035d 0xd8c165856102a6 0x4540af8433044a 0xf941448406801b)) (q (w 0x4e21b8036801f 0x90c05b802b07e5 0x163c22082668033 0x762f380f30302) (w 0xf5a010c29b0529 0x17c2508151066e 0x8e032816d0032 0x75c0c081670321))) (q (q (w 0x8c00080f902a2 0x64301402380be 0x9406d83ee804b 0x2040f1402780be) (w 0x1062014c02700be 0xe5400b817b0afe 0xbf40fd824b072e 0x17c2a980290202)) (q (w 0x5f401280e10046 0x2942fb4017804e 0x17c0128475002e 0x5c159805e802f) (w 0x17c0528488802f 0x9e2b5805e8047 0x170c04b828d0811 0x17c05282ad02f2)))) (q (q (q (w 0xa40a880e88053 0x8e012805f0046 0x64250800107b1 0x19c20340258046) (w 0x9c02f8081008a 0xf62012c023004a 0x12240c280e901de 0x8c01281510012)) (q (w 0x17c05180a50942 0x120c02f40238032 0x115a00bc023002e 0x23400bc0170032) (w 0x127414f82ae8033 0x82c1f2834d03c2 0x8f40738285080e 0x8e00b83e5069a))) (q (q (w 0x9600b834d0479 0x138c1d8822903fd 0x9e169829f0546 0x57409a81db0025) (w 0x8140a381af009a 0x34c030822b09c6 0x159c20540138082 0x82c15a84cb01c2)) (q (w 0x4c0988285080e 0x103c1f2834d004e 0x102a009c04104f2 0x3ec10580278996) (w 0xa7c09882d9080e 0xe142084029881e 0x5640ba85a509a6 0x8440f681e7027e)))))) (q (q (q (q (q (w 0x91413c81ad079a 0x5bc0f6402b87e6 0x15b4092800701c2 0xa4030802b01ee) (w 0x941a680410026 0x62a009c01707ca 0x5c1f28061048a 0xc240b482588053)) (q (w 0xbe2b68121000e 0x1640488163035d 0x242a5801f02a6 0x69c01781050232) (w 0xbdc00282330816 0x9e41398029050a 0x7e1f280250026 0x8cc014c2850119))) (q (q (w 0x114021856d023a 0x5c0308245069a 0xb7407b802a8063 0x940308031003e) (w 0x146c208401f87ca 0x1e409380fd073e 0x102c1608009061e 0x132c1d980cd0422)) (q (w 0x9141f981ad079a 0xfec13980f70206 0x102a015c279081e 0x89c1008427059e) (w 0x139420540318b2e 0xac01a811b0282 0xedc207803105be 0xae203820b050a)))) (q (q (q (w 0x9a018c0170141 0xac018841105ce 0xa1407a84070416 0x4c00f829f0262) (w 0x8c2078451004a 0xf941a683fb04e6 0x411880288027 0x5c1f2834d0026)) (q (w 0xd341ea81728027 0xefc03a83fb0312 0x104200fc01707ca 0x9141b580c703a2) (w 0x5c0c4808d068a 0xb142058171027e 0x62403a801f093a 0xf941fd83bf069a))) (q (q (w 0x9e41eb830304e6 0x4e00b80130016 0x62a00fc01702e1 0x5c0bb4023802e) (w 0x9e00b848a804b 0x952014c0170305 0x5c038402b802e 0x5e00b826a8063)) (q (w 0x39a019c3410979 0x123400c40358002 0x65403285608073 0x6201dc1bb0332) (w 0xbc0d3403d8696 0x41400d813101a2 0x91400c401b8086 0xfe1ae8018805f))))) (q (q (q (q (w 0x792021c2090065 0x6ea022c4830882 0x7f4009404784e6 0xac00081f48027) (w 0x4c13c80470093 0x4e13c804904e6 0x101a023c0010509 0xbdc17f840b0a22)) (q (w 0x4e009827904e6 0xae02381f10055 0x2ac244801d0371 0x114c017401d82a2) (w 0x9404f84a4805f 0x2ac20884890372 0xac0178151003a 0xb41fd840f031e))) (q (q (w 0x1a200ec4530072 0x961428387028a 0xba00ec01d0056 0x9b40cb802b004a) (w 0x9a00ec02d003a 0x4c401040258262 0x9410584068043 0x63424680330412)) (q (w 0x10c012402780ea 0x1d40138019050a 0x641c383e5031a 0xac20783e5004e) (w 0x761df801d086e 0x3cc27740258076 0x9e0ca811503d6 0x4fc1f28189003d)))) (q (q (q (w 0x4c137824f0b1e 0x7e00e81150726 0xf92015c0470091 0x123400c8033869a) (w 0xac00e802501ce 0x9e013801c8073 0xdb42a68075003d 0xe4013801d01ce)) (q (w 0xac012401f8056 0x7cc022847a804b 0x104400e8115048a 0xac1f3801906d6) (w 0x7c142801f004a 0x960168032803f 0x9e00080e70919 0x7c00e80250032))) (q (q (w 0xb4009800e8033 0x94a007c019003e 0x74000807d01ce 0x3a000c00f003e) (w 0x11640344013808e 0x10e410e82cd001a 0x740fe807d033e 0x4c000800f003e)) (q (w 0x66c1634001877e 0x3740948036801b 0x3cc0bf400f833a 0xac00080eb0326) (w 0x68408a85f28027 0x200cc02b0002 0xac010401d81b2 0x2c0098016803f))))))) (q (q (q (q (w 0x91412e40178002 0x1042ae80f707f6 0x2c00b80c907e6 0x47410840178002) (w 0x14119821b0012 0x6e01580010036 0x7e0f4801f08d1 0xc200dc01b070d)) (q (w 0x400f800b0026 0x5c000800b0036 0x179c1168384802f 0x83200dc02b0806) (w 0x6c00881390402 0x160158131000a 0x1421b8469007d 0x5c000800b0026))) (q (q (w 0x14142802e800b 0xb421b800e800b 0x4005800501aa 0x8941898028800b) (w 0x1042b2800704b2 0xc15b856f027a 0x39c00c827b06c2 0x4c11c81150342)) (q (w 0x14000800b0056 0xa1401e84068007 0x121a001c2450006 0x8e41128165087a) (w 0x68c00e814f03f2 0x1400180d501ca 0xe000800b0056 0x87c0b285610029)))) (q (q (w 0x4940da858f0012 0x28c05f80bd016a 0x2ac2a98103096a 0x40308109054e) (w 0xe1c01840058056 0x42400981310362 0x4005802b00c2 0xe1c01140078006)) (w 0x34013803507ca 0xc000800b000e 0xc000800b000a 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076487 : (runProg 5 (evenMask 217) (s2076487,get4 s2076487 0) p2076487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h79 h90 h95 h109 h111 h123 h128 h184
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u137 := (R Z3403 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2076487 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1735 98),Z4076,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z555 79),(R (R Z2271 u107 107) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1063,(R u63 Z2824 63),Z1063,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3224 u125 125) u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u98 Z1841 98),Z4165,(R (R Z191 u66 66) u84 84)⟩,⟨Z652,Z2499,Z652,Z652⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2959 u123 123) u125 125),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u90 Z1436 90),(R u63 Z3269 63),(R u90 Z1436 90),(R u90 Z1436 90)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R u39 Z1983 39) u47 47) u167 167),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u111 (R u79 Z768 79) 111),Z2647,(R u111 (R u79 Z768 79) 111),(R u111 (R u79 Z768 79) 111)⟩,⟨Z1247,(R u63 (R u43 Z3024 43) 63),Z1247,Z1247⟩,⟨Z1504,Z3935,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2151 98),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z917,(R (R Z2752 u119 119) u125 125),Z917,Z917⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z3119 u123 123) u128 128),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u63 Z1566 63),Z4034,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1746,(R (R Z4136 u48 48) u112 112),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z599,(R (R (R u45 Z2299 45) u47 47) u173 173),Z599,Z599⟩,⟨(R (R Z1070 u81 81) u86 86),Z2898,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1400,(R u63 Z3232 63),Z1400,Z1400⟩⟩,⟨⟨(R u65 Z237 65),Z1905,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z701,(R (R (R Z2538 u81 81) u97 97) u114 114),Z701,Z701⟩,⟨Z1190,(R (R Z2964 u123 123) u125 125),Z1190,Z1190⟩,⟨(R Z1469 u157 157),Z3495,(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨Z400,Z2056,Z400,Z400⟩,⟨Z791,Z2681,Z791,Z791⟩,⟨(R u90 Z1265 90),(R u63 Z3031 63),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z1529,Z3944,Z1529,Z1529⟩⟩,⟨⟨Z460,(R u98 Z2161 98),Z460,Z460⟩,⟨Z960,Z2782,Z960,Z960⟩,⟨(R u90 (R u82 Z1334 82) 90),(R u63 Z3126 63),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z1620,Z4045,Z1620,Z1620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1827 98),(R (R Z4140 u48 48) u112 112),(R u65 Z126 65)⟩,⟨Z615,(R u45 Z2339 45),Z615,Z615⟩,⟨Z1129,(R (R Z2909 u119 119) u128 128),Z1129,Z1129⟩,⟨(R u90 Z1421 90),(R u63 Z3240 63),(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩,⟨⟨Z288,(R u98 Z1938 98),Z288,Z288⟩,⟨Z720,(R Z2616 u179 179),Z720,Z720⟩,⟨Z1216,Z2994,Z1216,Z1216⟩,⟨Z1481,Z3773,Z1481,Z1481⟩⟩,⟨⟨(R u1 Z424 1),(R u45 (R u43 Z2076 43) 45),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u79 Z806 79),(R (R Z2699 u84 84) u114 114),(R u79 Z806 79),(R u79 Z806 79)⟩,⟨Z1274,(R Z3092 u188 188),Z1274,Z1274⟩,⟨Z1536,Z4017,Z1536,Z1536⟩⟩,⟨⟨(R Z507 u66 66),(R (R (R u43 Z2195 43) u47 47) u171 171),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2804 u86 86) u114 114),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1364 u155 155),(R u63 (R u45 Z3136 45) 63),(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨(R Z1631 u160 160),Z4050,(R Z1631 u160 160),(R Z1631 u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1837 98),Z4157,(R u65 Z130 65)⟩,⟨(R u45 Z628 45),(R (R Z2377 u109 109) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1156,(R Z2935 u185 185),Z1156,Z1156⟩,⟨Z1427,(R (R u63 (R Z3247 u47 47) 63) u191 191),Z1427,Z1427⟩⟩,⟨⟨(R u39 Z307 39),(R u98 Z1948 98),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u111 (R u79 Z757 79) 111),(R (R Z2641 u119 119) u123 123),(R u111 (R u79 Z757 79) 111),(R u111 (R u79 Z757 79) 111)⟩,⟨(R (R Z1231 u84 84) u86 86),(R u90 Z3004 90),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3914,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z815,Z2733,Z815,Z815⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3112,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u90 Z1545 90),Z4028,(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨(R u79 Z543 79),(R u43 Z2233 43),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1025,(R u63 Z2817 63),Z1025,Z1025⟩,⟨Z1370,Z3177,Z1370,Z1370⟩,⟨(R (R Z1655 u95 95) u128 128),Z4064,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1736 98),Z4077,(R u65 Z24 65)⟩,⟨(R Z562 u107 107),(R (R Z2272 u107 107) u112 112),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨Z1064,(R u63 (R u39 Z2826 39) 63),Z1064,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3225 u125 125) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z226 65),Z1852,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u79 Z656 79),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2960 u123 123) u125 125),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1439,(R u63 Z3271 63),Z1439,Z1439⟩⟩,⟨⟨(R u79 Z340 79),Z2011,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u79 Z771 79) u95 95),Z2652,(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,⟨Z1248,(R u63 Z3025 63),Z1248,Z1248⟩,⟨Z1510,Z3936,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2154 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z922,Z2753,Z922,Z922⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z3120 u123 123) u128 128),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u63 Z1568 63),Z4035,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u43 (R u39 Z1763 39) 43),(R (R Z4137 u48 48) u112 112),(R u65 Z117 65)⟩,⟨Z612,(R (R (R u45 Z2300 45) u47 47) u173 173),Z612,Z612⟩,⟨(R (R Z1072 u81 81) u86 86),Z2904,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1401,(R u63 Z3233 63),Z1401,Z1401⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1932 98),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z706,(R (R (R Z2539 u81 81) u97 97) u114 114),Z706,Z706⟩,⟨Z1191,Z2965,Z1191,Z1191⟩,⟨(R Z1470 u157 157),Z3524,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨Z401,(R (R Z2058 u103 103) u112 112),Z401,Z401⟩,⟨Z794,Z2690,Z794,Z794⟩,⟨(R u90 Z1267 90),(R u63 (R u43 Z3035 43) 63),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z1530,Z3946,Z1530,Z1530⟩⟩,⟨⟨Z486,(R u98 Z2163 98),Z486,Z486⟩,⟨Z961,Z2787,Z961,Z961⟩,⟨(R u90 Z1337 90),(R u63 (R u45 Z3127 45) 63),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z1628 u160 160),Z4047,(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1828 98),Z4153,(R u65 Z127 65)⟩,⟨Z616,Z2374,Z616,Z616⟩,⟨(R Z1151 u151 151),(R (R Z2910 u119 119) u128 128),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨(R u90 Z1423 90),(R u63 Z3241 63),(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 Z1942 98),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R u79 Z752 79),(R Z2619 u179 179),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1217,(R u90 Z2995 90),Z1217,Z1217⟩,⟨Z1490,Z3900,Z1490,Z1490⟩⟩,⟨⟨(R Z429 u137 137),(R u45 (R u43 Z2077 43) 45),(R Z429 u137 137),(R Z429 u137 137)⟩,⟨(R u79 Z808 79),Z2700,(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1277,(R Z3094 u188 188),Z1277,Z1277⟩,⟨(R u90 Z1538 90),Z4018,(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨Z512,Z2223,Z512,Z512⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2805 u86 86) u114 114),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1366 u155 155),(R u63 Z3137 63),(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨Z1643,(R (R Z4056 u48 48) u112 112),Z1643,Z1643⟩⟩⟩,⟨⟨⟨Z172,(R u98 Z1838 98),Z4158,Z172⟩,⟨(R u79 Z645 79),(R (R Z2378 u109 109) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1158,(R Z2938 u185 185),Z1158,Z1158⟩,⟨Z1430,(R u63 Z3265 63),Z1430,Z1430⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1949 98),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u111 (R u79 Z759 79) 111),(R (R Z2642 u119 119) u123 123),(R u111 (R u79 Z759 79) 111),(R u111 (R u79 Z759 79) 111)⟩,⟨(R Z1233 u84 84),(R u90 Z3007 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3923,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z2116 u97 97) u107 107) u109 109),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z817,(R (R Z2747 u119 119) u125 125),Z817,Z817⟩,⟨(R u90 (R u82 Z1322 82) 90),Z3113,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u63 Z1557 63),Z4029,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u79 Z544 79),Z2265,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1037,(R u63 (R u39 Z2820 39) 63),Z1037,Z1037⟩,⟨Z1375,(R Z3200 u190 190),Z1375,Z1375⟩,⟨(R (R Z1656 u95 95) u128 128),(R (R Z4070 u48 48) u112 112),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1739 98),Z4078,(R u65 Z25 65)⟩,⟨Z565,(R (R Z2274 u107 107) u112 112),Z565,Z565⟩,⟨Z1065,Z2859,Z1065,Z1065⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3226 u125 125) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z231 65),(R u45 (R u39 Z1866 39) 45),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u79 Z658 79),Z2525,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2961 u123 123) u125 125),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1445 u84 84),(R u63 Z3273 63),(R Z1445 u84 84),(R Z1445 u84 84)⟩⟩,⟨⟨(R u79 Z343 79),(R u39 Z2021 39),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z777,Z2678,Z777,Z777⟩,⟨(R u90 Z1262 90),(R u63 Z3029 63),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z1516,Z3938,Z1516,Z1516⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2157 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z934,Z2755,Z934,Z934⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z3122 u123 123) u128 128),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u63 Z1571 63),(R (R Z4041 u48 48) u112 112),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z4138 u48 48) u112 112),(R u65 Z118 65)⟩,⟨Z613,(R (R (R u45 Z2302 45) u47 47) u173 173),Z613,Z613⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2906 u119 119) u128 128),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1404,(R u63 Z3234 63),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1936 98),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z718,Z2594,Z718,Z718⟩,⟨Z1192,Z2966,Z1192,Z1192⟩,⟨(R Z1471 u157 157),Z3639,(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨Z403,(R (R Z2059 u103 103) u112 112),Z403,Z403⟩,⟨(R u79 Z804 79),(R (R Z2696 u84 84) u114 114),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R u90 Z1268 90),(R u63 (R u43 Z3037 43) 63),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u90 Z1532 90),(R (R Z3952 u48 48) u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R u43 Z2191 43) u47 47) u171 171),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z962,Z2793,Z962,Z962⟩,⟨Z1341,(R u63 Z3128 63),Z1341,Z1341⟩,⟨(R Z1629 u160 160),Z4048,(R Z1629 u160 160),(R Z1629 u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1829 98),Z4154,(R u65 Z128 65)⟩,⟨Z617,Z2375,Z617,Z617⟩,⟨(R Z1153 u151 151),Z2912,(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨(R u90 Z1424 90),(R u63 Z3243 63),(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨Z300,(R u98 Z1943 98),Z300,Z300⟩,⟨(R u111 (R u79 Z754 79) 111),(R Z2620 u179 179),(R u111 (R u79 Z754 79) 111),(R u111 (R u79 Z754 79) 111)⟩,⟨Z1218,(R u90 Z2998 90),Z1218,Z1218⟩,⟨(R (R Z1495 u95 95) u125 125),Z3903,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z434 65),Z2100,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u79 Z809 79),(R Z2724 u181 181),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1280,(R Z3096 u188 188),Z1280,Z1280⟩,⟨(R u90 Z1539 90),Z4019,(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨(R u43 Z522 43),(R u43 Z2226 43),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z967 u81 81) u84 84),(R u63 Z2811 63),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1367 u155 155),(R u63 (R u45 Z3138 45) 63),(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨Z1646,Z4060,Z1646,Z1646⟩⟩⟩,⟨⟨⟨Z174,(R u98 Z1839 98),Z4159,Z174⟩,⟨(R u79 Z646 79),(R (R Z2379 u109 109) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1167,Z2948,Z1167,Z1167⟩,⟨(R u90 Z1432 90),(R u63 Z3266 63),(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩,⟨⟨Z329,(R u98 Z1950 98),Z329,Z329⟩,⟨(R u111 (R u79 Z763 79) 111),(R (R Z2645 u119 119) u123 123),(R u111 (R u79 Z763 79) 111),(R u111 (R u79 Z763 79) 111)⟩,⟨(R (R Z1234 u84 84) u86 86),(R u63 Z3019 63),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z1500,Z3925,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2145 98),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z829 u112 112),(R (R Z2748 u119 119) u125 125),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z3117,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u63 Z1560 63),Z4030,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z546,Z2269,Z546,Z546⟩,⟨Z1038,(R u63 Z2821 63),Z1038,Z1038⟩,⟨Z1381,(R Z3201 u190 190),Z1381,Z1381⟩,⟨(R (R Z1657 u95 95) u128 128),Z4073,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z4135 u48 48) u112 112),(R u65 Z28 65)⟩,⟨Z598,(R (R (R u45 Z2297 45) u47 47) u173 173),Z598,Z598⟩,⟨Z1069,Z2897,Z1069,Z1069⟩,⟨Z1394,(R (R Z3227 u125 125) u128 128),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1900 u97 97) u103 103) u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z669 u109 109),(R (R (R Z2537 u81 81) u97 97) u114 114),(R Z669 u109 109),(R Z669 u109 109)⟩,⟨Z1182,(R Z2962 u123 123),Z1182,Z1182⟩,⟨Z1447,Z3325,Z1447,Z1447⟩⟩,⟨⟨Z391,Z2053,Z391,Z391⟩,⟨Z789,Z2679,Z789,Z789⟩,⟨(R u90 Z1264 90),(R u63 (R u43 Z3030 43) 63),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u90 Z1527 90),Z3943,(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨Z455,(R u98 Z2160 98),Z455,Z455⟩,⟨Z935,Z2781,Z935,Z935⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u63 Z3125 63),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z1606,Z4044,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1826 98),(R (R Z4139 u48 48) u112 112),(R u65 Z125 65)⟩,⟨Z614,Z2329,Z614,Z614⟩,⟨(R u18 Z1081 18),(R (R Z2907 u119 119) u128 128),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1413,(R u63 Z3236 63),Z1413,Z1413⟩⟩,⟨⟨Z244,(R u98 Z1937 98),Z244,Z244⟩,⟨Z719,(R Z2615 u179 179),Z719,Z719⟩,⟨Z1202,Z2992,Z1202,Z1202⟩,⟨(R Z1473 u157 157),Z3756,(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨Z404,Z2064,Z404,Z404⟩,⟨(R u79 Z805 79),(R (R Z2697 u84 84) u114 114),(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1273,Z3071,Z1273,Z1273⟩,⟨(R u90 Z1533 90),Z3956,(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨(R u90 Z497 90),(R (R (R u43 Z2193 43) u47 47) u171 171),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z963,(R (R Z2802 u86 86) u114 114),Z963,Z963⟩,⟨(R Z1363 u155 155),(R u63 Z3135 63),(R Z1363 u155 155),(R Z1363 u155 155)⟩,⟨(R Z1630 u160 160),Z4049,(R Z1630 u160 160),(R Z1630 u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1836 98),Z4155,(R u65 Z129 65)⟩,⟨Z618,(R (R Z2376 u109 109) u112 112),Z618,Z618⟩,⟨(R Z1154 u151 151),Z2920,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1426,(R u63 Z3245 63),Z1426,Z1426⟩⟩,⟨⟨(R u39 Z304 39),(R u98 Z1944 98),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u79 Z755 79),Z2624,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1228,Z3003,Z1228,Z1228⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3909 u48 48) u112 112),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z2111 u97 97) u107 107) u109 109),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u79 Z811 79),(R Z2726 u181 181),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z3111,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z1542,(R (R Z4025 u48 48) u112 112),Z1542,Z1542⟩⟩,⟨⟨(R u79 Z539 79),(R u43 Z2231 43),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1023,(R u63 (R u39 Z2814 39) 63),Z1023,Z1023⟩,⟨Z1369,(R u63 (R u45 Z3140 45) 63),Z1369,Z1369⟩,⟨(R (R Z1654 u95 95) u128 128),Z4062,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1840 98),Z4161,(R (R Z190 u66 66) u84 84)⟩,⟨(R u79 Z647 79),Z2488,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2958,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u90 Z1433 90),(R u63 Z3268 63),(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩,⟨⟨Z332,(R (R (R u39 Z1982 39) u47 47) u167 167),Z332,Z332⟩,⟨(R u111 (R u79 Z765 79) 111),(R (R Z2646 u119 119) u123 123),(R u111 (R u79 Z765 79) 111),(R u111 (R u79 Z765 79) 111)⟩,⟨Z1235,(R u63 Z3023 63),Z1235,Z1235⟩,⟨Z1503,(R (R Z3931 u48 48) u112 112),Z1503,Z1503⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2148 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R Z2750 u119 119) u125 125),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z3118 u123 123) u128 128),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u63 Z1562 63),Z4031,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z2270 u107 107) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1044 u17 17),(R u63 (R u39 Z2823 39) 63),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3220,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4074,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076487 ok2076487)
