import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577934 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 14362124374) (lf 548871) (lf 548871)) (lf 15906349229) (lf 62128917192721) (lf 16712114361)) (node (lf 113810124972175) (lf 16443154611) (lf 123709622509769) (lf 3326245)) (node (lf 7896026202252887867526) (lf 4094124061) (lf 123709823844560) (lf 10940022812)) (node (lf 1417379) (lf 113812943986823) (lf 7449960551) (lf 117659421818926))) (node (node (node (lf 2617434119) (lf 15436914790) (lf 2617434119) (lf 2617434119)) (lf 96768768688270) (lf 1728595) (lf 2072701)) (node (lf 1204243) (lf 12416639143) (lf 6241804363) (lf 3211601)) (node (lf 32437673615371) (lf 1135011022027194524) (lf 1892455) (lf 95668115193886)) (node (lf 96218610196615) (lf 15638012103) (lf 132506990543024) (lf 12214640694))) (node (node (node (lf 2885804043) (lf 16241279082) (lf 2885804043) (lf 2885804043)) (lf 132503030849681) (lf 14564368533) (lf 1056863)) (node (lf 117110136283283) (lf 136901614297269) (lf 68725987057749) (lf 102264245534736)) (node (lf 1302559) (lf 70372771168304) (lf 132506789404841) (lf 11678277678)) (node (lf 12416589993) (lf 5436448843) (lf 112434676557187076642734132) (lf 133053390143546))) (node (node (lf 1171471) (lf 102816619602099) (lf 1777753) (lf 8657969249)) (node (lf 47832446984199) (lf 4501284810151336230954) (lf 778327) (lf 100065759117336)) (node (lf 15100780697) (lf 1876169) (lf 1941613) (lf 15435874339)) (node (lf 102815948431499) (lf 114912858267791) (lf 1990887) (lf 16107724912)))) (node (node (node (node (lf 1204359) (lf 131955757547606) (lf 1204359) (lf 1204359)) (lf 26941189316623) (lf 123709085573321) (lf 136905641238713)) (node (lf 113811198697611) (lf 16443220149) (lf 136903762043033) (lf 3244331)) (node (lf 14563877015) (lf 8389107765) (lf 1035953273856082082) (lf 13087506460)) (node (lf 1876137) (lf 118211393151111) (lf 7449927727) (lf 126455514972206))) (node (node (node (lf 10134610055) (lf 16108003440) (lf 10134610055) (lf 10134610055)) (lf 3288719405) (lf 5839151123) (lf 4722929499900524331068)) (node (lf 10403094675) (lf 12282290327) (lf 549490837760393242) (lf 3178861)) (node (lf 87421711769739) (lf 516127) (lf 495453140528185382) (lf 13087522846)) (node (lf 127005338427527) (lf 15638143177) (lf 64329148424243) (lf 131953610063926))) (node (node (node (lf 11476770955) (lf 136355548954736) (lf 11476770955) (lf 11476770955)) (lf 1080961229026328720) (lf 1761367) (lf 1007679)) (node (lf 954862087519273109) (lf 136901614280857) (lf 123709890928797) (lf 123154966773776)) (node (lf 3468267126078467915790) (lf 680003) (lf 136904835670185) (lf 548899)) (node (lf 15637749897) (lf 13758980237) (lf 139104933028053) (lf 14362001475))) (node (node (lf 43431850270727) (lf 133603213631667) (lf 66526963769431) (lf 3187075)) (node (lf 118207768879251) (lf 103916399648939) (lf 6376054815) (lf 113259898847256)) (node (lf 123155906789520) (lf 1026937276964864194) (lf 110016824881924623227781164) (lf 16107044899)) (node (lf 837764100167843978) (lf 114363102478478) (lf 1892535) (lf 16644595832)))) (node (node (node (node (lf 1335435) (lf 15369764960) (lf 1335435) (lf 1335435)) (lf 4058562945784431820814) (lf 132505178595473) (lf 1024123)) (node (lf 113811198828687) (lf 31339772698647) (lf 136904298930377) (lf 3277117)) (node (lf 17044376608779) (lf 103916399665309) (lf 827491) (lf 15369207836)) (node (lf 1026919682631073954) (lf 8486466154191170060422) (lf 62129856913457) (lf 136351119769646))) (node (node (node (lf 13355901063) (lf 16644874360) (lf 13355901063) (lf 13355901063)) (lf 62125695688721) (lf 963886882651390098) (lf 139104127525053)) (node (lf 14161207443) (lf 3825655849) (lf 6510321749) (lf 3187075)) (node (lf 102815008776339) (lf 4228309023) (lf 128108608413863) (lf 15369224222)) (node (lf 8486322021408760414342) (lf 5302231115) (lf 549502383035138098) (lf 13087752250))) (node (node (node (lf 13624270987) (lf 138555109113976) (lf 13624270987) (lf 13624270987)) (lf 32439284441139) (lf 423386749323591702) (lf 576527829895462974)) (node (lf 30238650343447) (lf 1116994424628740248) (lf 139103053717661) (lf 131951059927056)) (node (lf 87421510402190) (lf 1728707) (lf 9150666052578913616040) (lf 13825761358)) (node (lf 58827831877675) (lf 15906480269) (lf 9298276040563618513108) (lf 827459))) (node (node (lf 43432789794827) (lf 8929061901273685835922) (lf 66526963769429) (lf 3350935)) (node (lf 100615582834823) (lf 103366643826858) (lf 4722803383716721393744) (lf 15369175064)) (node (lf 417827) (lf 56630687899719) (lf 139104127393965) (lf 16643981347)) (node (lf 4094009387) (lf 44535523155985) (lf 66528306077785) (lf 15369617486)))) (node (node (node (node (lf 873787397950750854) (lf 133055940280416) (lf 873787397950750854) (lf 873787397950750854)) (lf 97318524477583) (lf 132505178546321) (lf 8255332411)) (node (lf 216182128902242312) (lf 279253416822489110) (lf 9150593986187843240136) (lf 3293509)) (node (lf 1946378251) (lf 139100906021021) (lf 1876195) (lf 133051376877596)) (node (lf 56628540203047) (lf 5973286983) (lf 132507057660081) (lf 13087719478))) (node (node (node (lf 756688309946753158) (lf 133056342933606) (lf 756688309946753158) (lf 756688309946753158)) (lf 97318524526737) (lf 14832804051) (lf 139104060407996)) (node (lf 7748434236364146507923) (lf 66524279136281) (lf 6241820701) (lf 86871082516496)) (node (lf 837756402512576650) (lf 576494841190875184) (lf 66528037642343) (lf 133051511095326)) (node (lf 11879653543) (lf 7181262859) (lf 2007157) (lf 15369453626))) (node (node (lf 774704907479523466) (lf 63225610002451) (lf 119311441649815) (lf 1056893)) (node (lf 47830836371475) (lf 33539064487979) (lf 794719) (lf 85772107743256)) (node (lf 10671562897) (lf 1679555) (lf 4501501009324950700106) (lf 15033720928)) (node (lf 90067113590792198824411146) (lf 4058707078566841499718) (lf 2040051) (lf 15435874371))) (node (node (lf 96216999387275) (lf 7852204085) (lf 66526963769369) (lf 3178789)) (node (lf 118208171532435) (lf 102816283967642) (lf 576514084792107088) (lf 133051108442136)) (node (lf 1466531) (lf 56630687883271) (lf 7584211051) (lf 102266258800686)) (node (lf 15906218155) (lf 62127843434513) (lf 576527280542253112) (lf 133054732320846))))) (node (node (node (node (node (lf 548883) (lf 15369683030) (lf 548883) (lf 548883)) (lf 15906218125) (lf 101553901283135817486237712) (lf 16712016089)) (node (lf 113811198713999) (lf 12685090997) (lf 136904298930391) (lf 3211559)) (node (lf 7896026205551422750854) (lf 8389107771) (lf 1859683) (lf 95667980976156)) (node (lf 1482915) (lf 118210990497927) (lf 7449960527) (lf 123156980039726))) (node (node (node (lf 4764917767) (lf 868453) (lf 4764917767) (lf 4764917767)) (lf 96768768655502) (lf 5839167571) (lf 4722929499901061333084)) (node (lf 1812127763) (lf 100617327796375) (lf 6376022091) (lf 3211609)) (node (lf 2080595979) (lf 516155) (lf 61029808365607) (lf 100066161770526)) (node (lf 127005338443943) (lf 13490512009) (lf 132506722107568) (lf 15369420854))) (node (node (node (lf 5033287691) (lf 16643981418) (lf 5033287691) (lf 5033287691)) (lf 132503030833297) (lf 16443482325) (lf 1056831)) (node (lf 117108525703317) (lf 101717107875993) (lf 68725987057741) (lf 13087408144)) (node (lf 423372451913875478) (lf 1597507) (lf 136905372803273) (lf 12214255651)) (node (lf 15637815465) (lf 14027432139) (lf 139104933028083) (lf 136351925076026))) (node (node (lf 17043571204107) (lf 102816485367955) (lf 53332287348821) (lf 1056881)) (node (lf 84023517546404981246148614) (lf 4501284810151336230938) (lf 778319) (lf 102264782405656)) (node (lf 15100780689) (lf 1745101) (lf 68727060930667) (lf 15436374118)) (node (lf 102816082649227) (lf 113813078204559) (lf 1990871) (lf 16241279043)))) (node (node (node (node (lf 1335431) (lf 133055269191766) (lf 1335431) (lf 1335431)) (lf 61026184060943) (lf 132505178595529) (lf 1121530463204868280)) (node (lf 96217938911367) (lf 9002857885867424759956) (lf 136904298930389) (lf 3195187)) (node (lf 14564139161) (lf 8389107757) (lf 8929260084949279064226) (lf 113260167282716)) (node (lf 1482925) (lf 127007486173319) (lf 7449731119) (lf 11677810734))) (node (node (node (lf 11208351879) (lf 16241279077) (lf 11208351879) (lf 11208351879)) (lf 3288719401) (lf 7718199315) (lf 139104664527069)) (node (lf 12013707411) (lf 828762948696850582) (lf 549490837760327706) (lf 3285391)) (node (lf 102815008792731) (lf 4228341815) (lf 495452590436827174) (lf 113260301500446)) (node (lf 6715398561535624495238) (lf 15638012041) (lf 549502933931933778) (lf 133053121708086))) (node (node (node (lf 13624254603) (lf 138554572243056) (lf 13624254603) (lf 13624254603)) (lf 1080961229026295952) (lf 48934106587159) (lf 909407)) (node (lf 1237015) (lf 136901614182553) (lf 139103322218701) (lf 15369109520)) (node (lf 10671579287) (lf 811075) (lf 9150666052579048063144) (lf 1597475)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 139104933028021) (lf 14362894422))) (node (node (lf 25840603766799) (lf 133603213598867) (lf 53332287348761) (lf 3227907)) (node (lf 87421443301511) (lf 103916399583387) (lf 6375989279) (lf 117657945423896)) (node (lf 123155772539024) (lf 1630279) (lf 139104396091597) (lf 16107462768)) (node (lf 837765199679471754) (lf 114363102445710) (lf 1761463) (lf 16913031292)))) (node (node (node (node (lf 1597579) (lf 126458870415456) (lf 1597579) (lf 1597579)) (lf 4058562945234340462606) (lf 132506252353741) (lf 8389615675)) (node (lf 6420178585566483398790) (lf 279253966913945638) (lf 123709622395033) (lf 3350935)) (node (lf 32437673631771) (lf 139100906021045) (lf 860261) (lf 126454307012636)) (node (lf 1368103) (lf 8486466157489704943750) (lf 62129856716849) (lf 138550143057966))) (node (node (node (lf 13356032135) (lf 16913309820) (lf 13356032135) (lf 13356032135)) (lf 3288702993) (lf 1089987672217763986) (lf 139104597410012)) (node (lf 12013756563) (lf 3825655833) (lf 6510321741) (lf 3219847)) (node (lf 102815008776331) (lf 4228243487) (lf 15503777959) (lf 126454441230366)) (node (lf 3825541159) (lf 7181279307) (lf 16443662515) (lf 113262180548666))) (node (node (lf 11476885643) (lf 63225610018867) (lf 423386749323493398) (lf 8658067577)) (node (lf 47830836387863) (lf 1116994424628641944) (lf 139103053652125) (lf 133050571571216)) (node (lf 10671595673) (lf 1859779) (lf 61030211084387) (lf 14362001443)) (node (lf 58827831894059) (lf 8707854109071898132620) (lf 9298276040563618513076) (lf 1876035))) (node (node (lf 43432789794823) (lf 3825639475) (lf 53332287332377) (lf 3326217)) (node (lf 118207768879239) (lf 103366643826842) (lf 576514084926357592) (lf 126454038577176)) (node (lf 811043) (lf 56630687948871) (lf 1135039063399366860) (lf 16644333688)) (node (lf 4094042157) (lf 53331750412361) (lf 66528306077753) (lf 126457662455886)))) (node (node (node (node (lf 1105927) (lf 136354475212896) (lf 1105927) (lf 1105927)) (lf 96218744414351) (lf 132506252353681) (lf 1007723)) (node (lf 11879456911) (lf 101717107957927) (lf 9150593986187843240088) (lf 3342661)) (node (lf 3959660571) (lf 139100905971869) (lf 1908965) (lf 136349911810076)) (node (lf 88858040197222780681601030) (lf 7047159881) (lf 132506789224625) (lf 113261912113206))) (node (node (node (lf 1138699) (lf 136354877866086) (lf 1138699) (lf 1138699)) (lf 132503030849709) (lf 16443416787) (lf 1139544861982818492)) (node (lf 86321931657363) (lf 8120639529) (lf 8389369933) (lf 10939924496)) (node (lf 1286173) (lf 70372905418808) (lf 66527500754985) (lf 136350046027806)) (node (lf 12416524455) (lf 113263389532354) (lf 68727597867123) (lf 126456320278586))) (node (node (lf 918820095555379338) (lf 63225878437907) (lf 14564384919) (lf 8658034801)) (node (lf 30238650327047) (lf 33539064487963) (lf 6510338135) (lf 86871619387416)) (node (lf 15100797081) (lf 1745091) (lf 4501501009324950700074) (lf 1876003)) (node (lf 90068884478223274941366282) (lf 4058707078566841499662) (lf 2040039) (lf 15436636262))) (node (node (lf 96216999387271) (lf 12416622771) (lf 103972048106303450790821912) (lf 3195173)) (node (lf 100615985488007) (lf 1548349) (lf 15101305049) (lf 136349643374616)) (node (lf 1859747) (lf 98531217785703672605851654) (lf 7584211047) (lf 11677491246)) (node (lf 12685025453) (lf 53331750395921) (lf 576527279736946744) (lf 136353267253326))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126458199326806) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8707709976289488486540) (lf 123709085573325) (lf 16712016057)) (node (lf 96217938911371) (lf 16443187381) (lf 123709622509721) (lf 3309863)) (node (lf 1253401) (lf 68723570860061) (lf 63229100089443) (lf 100066027552796)) (node (lf 1417385) (lf 127007083520135) (lf 7449960495) (lf 11677769774))) (node (node (node (lf 9597689991) (lf 1876074) (lf 9597689991) (lf 9597689991)) (lf 96218677297294) (lf 7718215763) (lf 4722929499901061333052)) (node (lf 5570224147) (lf 12282388647) (lf 5570650139) (lf 3318163)) (node (lf 3959676955) (lf 516151) (lf 495453140528414790) (lf 102265185058846)) (node (lf 100617059360903) (lf 14564335817) (lf 1085497268139327664) (lf 126456051843126))) (node (node (node (lf 2885902347) (lf 16912449642) (lf 2885902347) (lf 2885902347)) (lf 132503030800529) (lf 14832803989) (lf 1007727)) (node (lf 117110136348821) (lf 136901614297257) (lf 68725987057693) (lf 113259361976336)) (node (lf 423372451913875470) (lf 581699) (lf 136905372803241) (lf 12215148598)) (node (lf 12416524425) (lf 14832738507) (lf 139104664576213) (lf 138550948364346))) (node (node (lf 43431850270731) (lf 133603213615283) (lf 48934106603545) (lf 1056865)) (node (lf 87421443301523) (lf 4501284810151336165402) (lf 778271) (lf 10201096216)) (node (lf 15100747921) (lf 1876173) (lf 68727060930637) (lf 868387)) (node (lf 837765199746654370) (lf 114363102478534) (lf 1990839) (lf 16241942642)))) (node (node (node (node (lf 1597575) (lf 136353804124246) (lf 1597575) (lf 1597575)) (lf 4058562945784431853606) (lf 132506252353743) (lf 8389615731)) (node (lf 113810124955783) (lf 1499191) (lf 123709622493337) (lf 3309875)) (node (lf 7969822186296669536392) (lf 8389107741) (lf 1089996469384528034) (lf 117658213859356)) (node (lf 1876141) (lf 7896134315035445444742) (lf 1974385) (lf 131953073193006))) (node (node (node (lf 13355835527) (lf 16242221170) (lf 13355835527) (lf 13355835527)) (lf 3288719377) (lf 118211795902611) (lf 139104664527037)) (node (lf 10403111059) (lf 1515577) (lf 549490837089239066) (lf 3309941)) (node (lf 102814874558611) (lf 4228341791) (lf 15638257863) (lf 117658348077086)) (node (lf 8486322024707362447522) (lf 8560262142083443769480) (lf 549502933931933746) (lf 136351656640566))) (node (node (node (lf 10403045515) (lf 136355683172466) (lf 10403045515) (lf 10403045515)) (lf 1080961228892078224) (lf 52232641470535) (lf 909375)) (node (lf 17044108140563) (lf 833265998702641304) (lf 123709890863261) (lf 126453501706256)) (node (lf 10671579279) (lf 1630403) (lf 8855486620552901755048) (lf 1335363)) (node (lf 1400875) (lf 15906513101) (lf 136905641074869) (lf 15033172035))) (node (node (lf 43432789811215) (lf 8929061901273753084066) (lf 48934106505241) (lf 3293443)) (node (lf 100615985504407) (lf 102816351084699) (lf 1843297) (lf 123155503644696)) (node (lf 319523) (lf 47834058006599) (lf 139104396091565) (lf 16241279011)) (node (lf 1417261) (lf 113813011087502) (lf 1117025763931635894) (lf 117661569302606)))) (node (node (node (node (lf 1335443) (lf 15033253984) (lf 1335443) (lf 1335443)) (lf 97318524510375) (lf 132505178579089) (lf 8255332459)) (node (lf 7600770206283894702214) (lf 279253966913945622) (lf 136904298930329) (lf 3178821)) (node (lf 2080612379) (lf 103916399599773) (lf 893029) (lf 10469851164)) (node (lf 30239724216359) (lf 1646665) (lf 132507057856721) (lf 102266795671606))) (node (node (node (lf 9740205152083657170950) (lf 15435907174) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288670225) (lf 1744981) (lf 139104597409980)) (node (lf 14161240211) (lf 8120639543) (lf 8389402717) (lf 83572547584016)) (node (lf 711654513434574986) (lf 4094107697) (lf 1044962122311188646) (lf 10604068894)) (node (lf 7046766631) (lf 7181295691) (lf 16309313715) (lf 117660227125306))) (node (node (lf 13624369291) (lf 32439284424723) (lf 423386199232135190) (lf 8658067569)) (node (lf 47832447000599) (lf 1116994424494424216) (lf 1008927826794610844) (lf 136349106503696)) (node (lf 10671595665) (lf 11953940565911115726914) (lf 61030076801067) (lf 14362632278)) (node (lf 58827026554891) (lf 1695823) (lf 9150688575524852891828) (lf 1597541))) (node (node (lf 43433863667727) (lf 7852171315) (lf 66526963769417) (lf 3244303)) (node (lf 118209782161559) (lf 103366643761306) (lf 576514084926357584) (lf 10201415704)) (node (lf 1368227) (lf 47834057990151) (lf 1080994217999302828) (lf 16912769148)) (node (lf 11879686315) (lf 62128917192783) (lf 576527280542384216) (lf 13825294414)))) (node (node (node (node (lf 1543626759) (lf 138553498501216) (lf 1543626759) (lf 1543626759)) (lf 792729753094504590) (lf 8265082710607389065360) (lf 8255266875)) (node (lf 14027202705) (lf 12416639155) (lf 9150562459341049888920) (lf 3162439)) (node (lf 32437673615379) (lf 139100905906333) (lf 1941733) (lf 138548935098396)) (node (lf 88859811084653856798556166) (lf 14027399367) (lf 132506990739664) (lf 117659958689846))) (node (node (node (lf 2885787659) (lf 138553901154406) (lf 2885787659) (lf 2885787659)) (lf 97318524493969) (lf 14832836821) (lf 1056891)) (node (lf 117108257235091) (lf 8120639513) (lf 6241755165) (lf 95667175669776)) (node (lf 14832345237) (lf 70372905418800) (lf 136905372803303) (lf 138549069316126)) (node (lf 11342766217) (lf 112163810721930) (lf 66528306159669) (lf 12483117114))) (node (node (lf 918828891648401546) (lf 92484965266054652776169490) (lf 14430036119) (lf 8658034785)) (node (lf 47830836371463) (lf 33539064422427) (lf 6510338127) (lf 10939990040)) (node (lf 15100797073) (lf 1679561) (lf 4501501009324950503466) (lf 1335397)) (node (lf 102816082665643) (lf 4058707078566841466894) (lf 2040023) (lf 868419))) (node (node (lf 113809185431687) (lf 12685058227) (lf 123709622509781) (lf 3227941)) (node (lf 118208171532423) (lf 4094124085) (lf 15101305041) (lf 138548666662936)) (node (lf 10773348927599370633250) (lf 118211393167559) (lf 7584211023) (lf 13087653934)) (node (lf 11879686285) (lf 62128917192777) (lf 16712114409) (lf 138552290541646))))) (node (node (node (node (node (lf 1138823) (lf 14362165334) (lf 1138823) (lf 1138823)) (lf 1433647) (lf 132505178595533) (lf 136905641238745)) (node (lf 113810124955787) (lf 12685058197) (lf 136903762043081) (lf 3162411)) (node (lf 12416393367) (lf 4094074909) (lf 106993846205060452603936802) (lf 102265050841116)) (node (lf 1482921) (lf 127008023109831) (lf 7449927759) (lf 15369355310))) (node (node (node (lf 11208302727) (lf 16107044965) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 7718232147) (lf 4722929499901061201980)) (node (lf 3422773267) (lf 12282388631) (lf 549490837760393290) (lf 3162467)) (node (lf 87421711769747) (lf 516143) (lf 495453140528414758) (lf 10603749406)) (node (lf 127005875364007) (lf 15638077641) (lf 1990771) (lf 12214681654))) (node (node (node (lf 9597722763) (lf 133057014022256) (lf 9597722763) (lf 9597722763)) (lf 797232803100295312) (lf 9003002018649834406036) (lf 1007711)) (node (lf 810733705035423890) (lf 136901614297241) (lf 139103322218709) (lf 117657408552976)) (node (lf 423372451913842702) (lf 614467) (lf 132506789159081) (lf 12483584058)) (node (lf 15637881001) (lf 15906480331) (lf 139104664576181) (lf 13826023502))) (node (node (lf 17043571204103) (lf 102816619585683) (lf 53332287348809) (lf 3162371)) (node (lf 100615582834835) (lf 4501284809600976371738) (lf 6376054863) (lf 13087473688)) (node (lf 86871888822416) (lf 1876181) (lf 68727060930605) (lf 1335402)) (node (lf 783720904639398026) (lf 936862535504150670) (lf 1892567) (lf 16643981379)))) (node (node (node (node (lf 1204363) (lf 138552827412566) (lf 1204363) (lf 1204363)) (lf 4058562945784431853582) (lf 123709085573265) (lf 8389615723)) (node (lf 113811198697607) (lf 31339772796951) (lf 136903762026649) (lf 3326259)) (node (lf 1269787) (lf 95509714816837451367415836) (lf 1876069) (lf 123155772080156)) (node (lf 1876149) (lf 8486430125394151096454) (lf 62129856946257) (lf 133052584837166))) (node (node (node (lf 11208417415) (lf 16643981413) (lf 11208417415) (lf 11208417415)) (lf 7583703087) (lf 1089988771796639938) (lf 139104664395965)) (node (lf 12013723795) (lf 3825655861) (lf 1810525) (lf 3252619)) (node (lf 102814874558603) (lf 4228309039) (lf 15638257831) (lf 123155906297886)) (node (lf 8486285992611741450374) (lf 1663051) (lf 549502933931802674) (lf 138550679928886))) (node (node (node (lf 11476787339) (lf 138554706460786) (lf 11476787339) (lf 11476787339)) (lf 1466419) (lf 423386749323591750) (lf 778303)) (node (lf 47830433718291) (lf 1116994424628740264) (lf 139103322218653) (lf 9664544784)) (node (lf 10671546511) (lf 1663171) (lf 9150634525732254580904) (lf 1597603)) (node (lf 58827026571307) (lf 15906611405) (lf 139104664330421) (lf 15033983072))) (node (node (lf 43433863553039) (lf 8929043885775664726162) (lf 66526426882073) (lf 3326211)) (node (lf 118208171548823) (lf 846779546229620890) (lf 53332555800657) (lf 10201374744)) (node (lf 352291) (lf 56630151028807) (lf 132507057627309) (lf 16241680498)) (node (lf 3288703019) (lf 1712209) (lf 2039929) (lf 123159127523406)))) (node (node (node (node (lf 1597587) (lf 131956428636256) (lf 1597587) (lf 1597587)) (lf 97318524510351) (lf 132506252353737) (lf 1007731)) (node (lf 7600842263877932630150) (lf 279253966913847318) (lf 136903761928345) (lf 3195205)) (node (lf 1946378259) (lf 139100906021037) (lf 958565) (lf 131951865233436)) (node (lf 56628540153895) (lf 5436416071) (lf 132507057856689) (lf 12214362166))) (node (node (node (lf 110512261243017) (lf 131956831289446) (lf 110512261243017) (lf 110512261243017)) (lf 7583703057) (lf 14564368595) (lf 139104597278908)) (node (lf 14161436819) (lf 66524279136297) (lf 6510321693) (lf 85771570872336)) (node (lf 837755303000948874) (lf 34088887451696) (lf 1908841) (lf 131951999451166)) (node (lf 3825606697) (lf 5302214667) (lf 1099011914909499570) (lf 123157785346106))) (node (node (lf 13624500363) (lf 63225878470707) (lf 14564384967) (lf 8658067553)) (node (lf 30238650327059) (lf 1531963) (lf 1135028616360984732) (lf 138548129792016)) (node (lf 15100797085) (lf 1646787) (lf 61030076604459) (lf 15033172003)) (node (lf 58827831861259) (lf 61028331806795) (lf 9298262528114529304756) (lf 1876163))) (node (node (lf 81605370723237347941498886) (lf 4094107701) (lf 53332287234073) (lf 3162391)) (node (lf 100615985488019) (lf 846779546229620890) (lf 576514084926324816) (lf 131951596797976)) (node (lf 1400995) (lf 56630151012359) (lf 1135037413527748780) (lf 100067235512366)) (node (lf 12684992683) (lf 53331750412305) (lf 576527280542384184) (lf 131955220676686)))) (node (node (node (node (lf 4764852231) (lf 15435874405) (lf 4764852231) (lf 4764852231)) (lf 96768768688294) (lf 8855378520966094717072) (lf 1007675)) (node (lf 7674638247921714299016) (lf 101717107859607) (lf 9150593986187843141784) (lf 3342663)) (node (lf 2080595987) (lf 851282596235411612) (lf 2007269) (lf 10940039198)) (node (lf 100617059377319) (lf 14564270279) (lf 132506990739632) (lf 123157516910646))) (node (node (node (lf 1812062219) (lf 16107044970) (lf 1812062219) (lf 1812062219)) (lf 132503030849705) (lf 16443449557) (lf 1056879)) (node (lf 99516339626131) (lf 101717107974297) (lf 8389369885) (lf 100065222246416)) (node (lf 8117414155484147122316) (lf 70372905386032) (lf 132506789404873) (lf 11677319203)) (node (lf 15637749927) (lf 1679437) (lf 112434676543674628493180980) (lf 131953878499386))) (node (node (lf 918828892453707914) (lf 92487031319405306755432466) (lf 972895731106496662) (lf 1056889)) (node (lf 47832447049751) (lf 32439015923739) (lf 6510338079) (lf 95667712540696)) (node (lf 10537345169) (lf 1745097) (lf 4501501008774590709802) (lf 1876131)) (node (lf 96218878664843) (lf 4058707078016750108686) (lf 2039991) (lf 1597546))) (node (node (lf 96217938927759) (lf 12148170901) (lf 136903762043093) (lf 3260709)) (node (lf 118209782210711) (lf 4094124077) (lf 15101272273) (lf 86871887822876)) (node (lf 1384611) (lf 127007486189767) (lf 7584210991) (lf 113261375242286)) (node (lf 15906250925) (lf 53331750363153) (lf 16712114393) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x214e11b822f0d79 0x21562bd857d0fe5 0x215e1a2834b0a49 0x21660b681730a4d) (w 0xfa242dc3a506d1 0xe741f4485d87de 0x15fc3c4485f87da 0x16243c64861906e)) (q (w 0xcfa430c8610af6 0x11e43794863845a 0x219e092814290cb 0x1f0c26c88698652) (w 0x2194409486b8e76 0x8dc19f48659076 0x21be09287b690db 0x1dda438c5390be9))) (q (q (w 0xcfa439c327064a 0xca40a34875857a 0x21e62bd865090ef 0x21ee19282b50525) (w 0x216a43ec1930a4d 0x22061f5887f8786 0x832441c36b089d 0xfbc27b48858332)) (q (w 0x2226117833e910f 0x219a445c4b70e2d 0x1c5a433c4db01be 0xdac1f5488d8602) (w 0x224620084f6911f 0x224e19183250f29 0x22562bc8581106d 0x136444bc4e10ffd)))) (q (q (q (w 0x226e09281449133 0x1cba440c88107d9 0x83a44ec4d909ca 0xc8c3bc489f83a6) (w 0x11a427b48a1864e 0x1b1c1c386cc9147 0x5e41358018914b 0x22a607f8150914f)) (q (w 0x22ae1d085310a9d 0x17ea456c3030671 0x22c632988af8a72 0xe741c7840706d1) (w 0xcc406881469167 0x7dc0fc8634916b 0x22e6206859c916f 0xbca45dc3290679))) (q (q (w 0x1d5400c48bd8632 0x2443cd48bf8f96 0x21400c48c18eee 0x1ddc3cc87451187) (w 0x1fac4618792918b 0xc8c19e48c38eea 0x2326332872e918f 0x62195c32b0e49)) (q (w 0x1f12465c12d025e 0x19943db48cd8c22 0x234632c881c919f 0x62469c4e1101d) (w 0x6246ac7750fd6 0x6246bc7590f9e 0x1a6a3d8c7b10e8e 0x236634083550ce2))))) (q (q (q (q (w 0xda246dc38707c9 0x1fba46ec4cb098e 0x1ffa46fc8d7010e 0x1e0a470c4dd09ce) (w 0xda2471c7ef0122 0x13a43f648e5880a 0x139c39648e78e56 0x1e72473c8e709d6)) (q (w 0x138440148e989c2 0x1d7e3af801891d7 0x2072476c4d91021 0x147c31948ef89b2) (w 0x1d1400c48f18a3a 0xad440647458f32 0x1eb247ac79d11e7 0x23de3cf879d08d2))) (q (q (w 0x1e7c47cc2b51035 0x23f6048822091f7 0x64247fc60d0c4d 0xd523aac8030eaa) (w 0x147c31a49018d2a 0x1dd40c849038a3a 0xaa411247759066 0x5f43388680920b)) (q (w 0x1a0619287228ce3 0x241e27484db0e5d 0x242604380850efd 0x4cc485c08502a1) (w 0xc9c19288c0921b 0x4cc0988018921f 0x244e192879e9223 0x237248ac09102a1)))) (q (q (q (w 0x1cc439e8737082e 0x246632f873a922f 0x203248dc4270951 0x1fc446e491d8cbe) (w 0x247e20684170f8e 0x2486397865d0e75 0x248e332865f1035 0x1e02492c1470e41)) (q (w 0x24a493c72109d2 0x24a61f583e500a2 0x1ef2495c34d0721 0x1f82496c61b0c3e) (w 0x1cb2497c7db0af6 0x1cd2498c4e509c2 0x892499c7370af2 0x161c3954935834e))) (q (q (w 0x109c41c49378e66 0x1cac2c187349273 0xc0c180871c9277 0x24fe3068650927b) (w 0x250638c83010f81 0x1e4a4a1c1e30449 0x21124a2c703061a 0x1c824a3c715061a)) (q (w 0x1cea4a4c329064e 0x1df400c494b89ca 0x1d4400c47418e82 0x137c39647518f8e) (w 0x1cd2483c9070ffe 0x20524a6c7390a0a 0x454387494f8a0a 0x254e0f1822092a3)))))) (q (q (q (q (q (w 0x22cc2d149558112 0x6be0ba81ae9167 0x16842cf83a70a9d 0x16042bd883e92af) (w 0xe941d485a292b3 0x20fc2c2878c92b7 0x15fc2bc878a92bb 0x11a43c8495d92ba)) (q (w 0x161440a495f8f02 0x20724b1c78312c3 0xeb24b2c70f097e 0x17e24b3c40b0a7e) (w 0xe2c1f549698b76 0x25b6186833a92d7 0x61c168496f8e1e 0x190443142d185a6))) (q (q (w 0x11bc2fc42d38c9e 0x25ce224889892e3 0xb4c364815f12dd 0x25be40e864f0c82) (w 0x1c3c111802d1195 0xbec186822705e6 0x14ac0c9833b067e 0x95c22f87b706d6)) (q (w 0x16ac2d68421049e 0x193c32586470c82 0x17ac3cf87590f9e 0x16ec2f388130a0a) (w 0x1e0c3ff85e31032 0xb44083810b12de 0x1ffc2f58815055a 0x232e40d881d12e6)))) (q (q (q (w 0x16b24b7c25705c5 0x25d628289738c8e 0xfac1f683c30779 0x167c1e6857692ef) (w 0x25e60c481c70b46 0xb3e0c2818b059d 0x91a4bdc009026d 0x6ec0d6497d8382)) (q (w 0xd341a8845e835b 0x232e26c88ca92ff 0x16b24c0c5630c45 0x2616323898384ae) (w 0x261e40485e3108d 0x20e24c4c51d0aed 0x202a4c5c5e70bc6 0x262c402898d8bc2))) (q (q (w 0x263e32088ae9317 0x264613d828305e5 0x193c32581d30425 0xbe40fb81e69327) (w 0x177444c499585e6 0x24444ca48cb9196 0x1fba4cac087011a 0x1f3c4ca899789c6)) (q (w 0x1ac433349998eb2 0x5f400286791337 0x73e0e781d5133b 0x22720eac5370bed) (w 0x1844c987b71332 0x266626c824f040e 0x1fd439a89950f79 0x210426e84df04ae))))) (q (q (q (q (w 0x266440a87df0ece 0x22624ccc24f040e 0x1cea4ccc9990bc6 0x2664149499f8b76) (w 0x138c47149998c9e 0x268e44e89a189b2 0x6644d149999332 0x179c44b49999332)) (q (w 0x225e26c89991026 0x113415581930a55 0x191c2d685ab049e 0x23446b80f70c96) (w 0x16ec28287ef010e 0x204c47089070ffe 0x17a42f5881b1032 0x20543cf85df0bca))) (q (q (w 0x232c44b84d9103a 0x225e1338994889b 0x22642f585dd11f5 0x179c406444d889a) (w 0x2012470c83b1197 0x238647085db0bba 0x210a483c22d0421 0x267c39e4995856a)) (q (w 0x267e1d785589333 0x268e2ec85dd1015 0x21344d2c5e31019 0x179440549a79346) (w 0x178c3d549a98f3a 0x11324d4c9a90bd6 0x199c002444d89b2 0xe7449546678cd2)))) (q (q (q (w 0x26ae12782988cd3 0xa6415c8257134d 0x158c31449ad852e 0x26c601883ea935f) (w 0xfa24d9c2b3052d 0x7a2334c3ed0cd2 0x89411189b583ea 0x26e6113833c936f)) (q (w 0xcfa4ddc2fb0675 0x5dc11249bd844e 0x26de4db89bf82ea 0x270615982b50df5) (w 0x1e424e1c5050abd 0x1dda4e2c7c303a6 0x13644cb49c7856a 0x206c2dd8972932f))) (q (q (w 0x204c40a85050bba 0x13642f188190bce 0x25da4b9c89911de 0x25de48881330712) (w 0x3e41f6805711ad 0x54417c845d01fa 0x1edc4b9824f12ee 0x206428285bb130a)) (q (w 0x20543cf881b1026 0x265c26c87cf0eb2 0x17742f5844d11de 0x113644c85e30bce) (w 0x2272477c199052d 0xae42fc444d889a 0x25de205836892e7 0x1eda4c2c0cb02a1))))))) (q (q (q (q (q (q (w 0x2726127825705f2 0x1e7a4e5c30d0c4d 0x178c40c85eb1392 0x27360cc82109393) (w 0x8924e7c2b5067d 0x274e0c989d1839a 0xcea4eac0330445 0x95c14949d78602)) (q (w 0x276e17d863693b3 0x27763cf85df1035 0x277e2ef85dd0f39 0x142a4f0c2b50fd1) (w 0x16aa285c5e50bd2 0x13743e349e38be2 0x175445b49e58f9e 0x34414a49e78316))) (q (q (w 0x95c14a49e98572 0x264e0cc899293d7 0x27b631c82890c65 0x27be0fc81ff0441) (w 0x27c60fb81fb0441 0x8824f7c9ef0c72 0xbc0d849f38372 0x27d611082250372)) (q (w 0x8923acc4d90eb1 0x14aa4fbc9b700a6 0x27dc3c149f98c96 0x14144fc81930332) (w 0x20543cf88131032 0xe243ac891109b2 0xd342f185e70bd6 0x227422e815106d6)))) (q (q (q (w 0xa242ea4759932e 0xf141e386390c66 0x113447683bd06c6 0x23b602a85e30bba) (w 0x1e7a4fcc5610ab1 0x27f62f589fb89b2 0x13644e488f90529 0x1774327801900ae)) (q (w 0x54407e80f90196 0x27fe47689fd113a 0x1d043a381991359 0x1d8c4df86dd05f2) (w 0x27fc008817702f2 0x3e407780fd13fa 0x193c47681510196 0x1d1e2f38449113a))) (q (q (w 0x265a476c4210b61 0x1d1e3ac874707da 0x1d1c1a783ed13c9 0x102c1f547478eb2) (w 0x26b62cc85748eb3 0x27964708505134d 0x16723a3c7471131 0x64c29a49fd8a7e)) (q (w 0x13e620084f893ff 0x204a500c08102d5 0x28162f38a0389b2 0x24444e488f90525) (w 0x193c0cc84d90f6e 0x5c00a80090bba 0x27ec44c8a05113a 0x237a47cc8990bd6))))) (q (q (q (q (w 0x265c1ea808d09b2 0xb4a46fc747113a 0x23e446f4911856a 0x265e26c881491f3) (w 0x265c3a380611325 0x179c2f58a0313f6 0x18e247cc8f91132 0x7e44f389938886)) (q (w 0x79c0c681f7116e 0x1134007801511f2 0x81c44c85e30bba 0x1d1c44e89a111be) (w 0x1d1e2068500889b 0x226604680910e81 0x21b244ec5370bf5 0x72a46fc64f0c82))) (q (q (w 0x1b4247cc3a30742 0x265e429878d045a 0x5424d0c5b90bed 0xfb24e4c08d005e) (w 0x14e42fb49e7870e 0x280e21e836893f7 0xf92502c09107d1 0x70c2a74a0786fa)) (q (w 0x1572504c59d0b42 0x12041b44a0b8ac2 0x12441b44a0d88fa 0x28460c282d4941f) (w 0x922509c5610c45 0x16ba124c24b030a 0x1024472424b84ae 0x103c04083e691cb)))) (q (q (q (w 0x285e04883ec942b 0x1f6a50cc40d07c9 0x17ac2f387990332 0x8c41f680610422) (w 0x285c3a08a190fc2 0x13843e58a150d86 0x340098017069a 0x62118c64f0c96)) (q (w 0x8c236ec6e70dba 0x138c3f84231869e 0x286e2dc85f8942b 0xd54002899b0d29) (w 0x94412a899c8d2b 0x95627187fa84a3 0x1d420bfc17f0031 0x105c1b4499b89c6))) (q (q (w 0x287e271879a943b 0x1fb2510c4e30dd1 0xbe2511c4e309c2 0x23640be4a2584d2) (w 0x289e21f863291b3 0x1c32514c1991009 0x13843c04a2b8236 0x28be27086ea945b)) (q (w 0x28c63bb82b30dbd 0x18a247cc8f90721 0x191c3208563097e 0x28ce27088088c53) (w 0xe32284c5190a11 0xc044634a35873e 0x192431e833a946f 0x1ddc03586be9473)))))) (q (q (q (q (q (w 0x28f606981429477 0xc0c1714a3f89d2 0x187c48d4a41865a 0xec41db86949487) (w 0xede32c896c8763 0x15da4b6c65f0675 0xb7c2d84577879e 0x14f42d142df8abe)) (q (w 0x291e09284aa948b 0x108e21484230d29 0x10a6249848d06d1 0x2872507c48b141d) (w 0x4542554a1d8826 0x15da524c61b076a 0x15de2d1859d03fe 0xbc2525c3b50abd))) (q (q (w 0x512526c2810512 0x44c0a14a4f80da 0x11e42fd4a51865a 0x12d42554a538a72) (w 0x27cc1124a558c22 0x15402683e893e7 0x296615e85fa94af 0xf6a52dc8610ca1)) (q (w 0x1b40a34a5d87ee 0x298606f845294bf 0x50a531c4b709e5 0x13da532c33101be) (w 0x12d427943f387e6 0x29a61fb84f694cf 0x1af2535c4af09e5 0xdcc2294a6d87ee)))) (q (q (q (w 0x29c626284f294df 0x1c0a539c5870ca1 0x12d425b87930632 0x1a6e34d835494eb) (w 0x1e3253bc3310eed 0x14e4292487190e2 0x29ee043815094f3 0x194253ec3ef09e9)) (q (w 0x18443284a7f90e6 0x161c27186509503 0x140e28185249507 0x252403680df1249) (w 0x5940ad86bd0e42 0x56c3904a858efe 0x2a260ad8948950f 0xf62438c8710f11))) (q (q (w 0x271c4574a8b86e6 0x2a3e1fa84f6951b 0x2902548c5e514fd 0xb41f24a93824a) (w 0x11bc4b94a9587d2 0x54401883ec952f 0x2a6e2068a949533 0xe4254ec94512d9)) (q (w 0x14021c8c3e5152a 0x34c2294a9f8906 0x2a8623084950dbe 0x113a551c30305c1) (w 0xf342804aa586e6 0x13943284aa7879e 0x2aae1d784a69553 0x13ca543ca870dbd))))) (q (q (q (q (w 0x170c3194aad92be 0x2ac60688142955f 0x2aa234cc69906a9 0xaf419d4aa98c22) (w 0x14e432d85f49567 0x291e30f8a46956b 0x1c8255bc3730a49 0x131c3194a7794ee)) (q (w 0x167255dc5c51573 0x19543284abd8a7a 0x2b0615e896c957f 0xcfa561c115149d) (w 0x5ec2844ac58566 0x6ae0ba81aa8a13 0x10c22e8c51f0ba1 0x147c2ea443186a2))) (q (q (w 0x175e28f85d68bab 0xe4a286c17b0a19 0xd341c64393869a 0x9be0bc826e871b) (w 0x792219c3510865 0x5dc0f441e582ee 0x79e0bb81e683d3 0x6c21a8c351085d)) (q (w 0x5e413841b182ea 0x10be28d88aa84e3 0x174a1c7c34d071d 0x5e413645d38a3e) (w 0x7ae0bb81ea84db 0x15d21dec34f0779 0xd3c1dd45758a3a 0x21fe1a7887e8777)))) (q (q (q (w 0x15322a5c51b0a95 0x146c2a8454d8a36 0x15ce28e85728aa3 0x22622a7c51b0a9d) (w 0x5d40d64899810e 0x22ae0bb89b4835b 0x28d20bdc17b0a15 0x5bc0ed450b869a)) (q (w 0x16fe28b85be83b7 0x97a2e0c5170b81 0x5c412e425f82e2 0x66e0b6819a84bb) (w 0x7622b4c5150ad1 0x5b40ce41d982de 0x6761a2837a82db 0x22d21bdc1730a0d))) (q (q (w 0xdfc4b344df89be 0x22d628e89ac8a0f 0x2952434c4e510d1 0x1984448496789b2) (w 0x22b619188ac9123 0x27d248bc729122d 0xcc443349ad937e 0x23e61a688f890cf)) (q (w 0x73a4dac33113d1 0xcc414a41cf82de 0x27a626d8452937f 0x13ca1d8c3470761) (w 0x184c52049f58cca 0x290626e84f6946b 0x299a527c4eb149d 0xd242114a5589b2)))))))) (q (q (q (q (q (q (q (w 0x299e26c84a88847 0x24fa459c34d1165 0x5444b493f8cb2 0x294e32e8a52912f) (w 0x2492550c4e91541 0x198427c4925924e 0x19b6336800489f3 0x12337c66f0009)) (q (w 0x19e40be40058cd6 0x19e633d817c8cd7 0x5f233dc67d02f9 0x1a5c1aa417d8cfe) (w 0x19f635886a686ab 0x19da33fc6b10d39 0x1ac434346778d62 0x1a2e359868a8d0f))) (q (q (w 0xd5233cc6b30cf1 0x1abc00243558d66 0x19ee357867a800b 0x19b20bec6ab02f9) (w 0x1a9434c466d8d4a 0x19ce34986728d2f 0x19ba347c6930d1d 0x5d400c466f8d26)) (q (w 0x60e0c1801882eb 0x620bbc1770031 0x60400c417982f2 0x1a4e3a680188303) (w 0x6234cc75d0031 0x1d8c00c469d8e3e 0x1a9e3b780188d4b 0x62355c76b0031)))) (q (q (q (w 0x1dcc00c46af8e02 0x1ace3b380188d63 0x64200cc6bb0031 0x440c8400b8016) (w 0x5600a81908023 0xdea0c8c74f0321 0x1d7a1bdc5110696 0xd4c28446bb8fae)) (q (w 0x143628c850c8e03 0x5ea217c1bf085d 0xd0c349417b86a6 0x1a663ea86988d27) (w 0x22d20c8c7d70321 0x1ca434e471f879a 0x1a963ed86a48d3b 0x1aaa353c7e50d4d))) (q (q (w 0x1c2435746ab8fc2 0x1ac63f486b08d5f 0x62359c7df0d65 0x196445640198d86) (w 0x1d362748a648e13 0x29523a7c4e5148d 0x13a4530475d8cae 0x1d8e04888968ebf)) (q (w 0x2aa23b3c4e11485 0x35422a476b8cae 0x1dce1b583e48edf 0x1f5e2c083b51515) (w 0x1dfa44bc5810ca1 0x22b61f7840d0fae 0x7fc0c2854f0b45 0x249e50488b59312))))) (q (q (q (q (w 0x290e008800b02f1 0x276e19d89db0f25 0x129a523c61b0ca1 0xf3c2d04a61876a) (w 0x2a2e02981e694cb 0xbe417981f703cd 0x2b1e18188c69553 0x12b2564c12505c5)) (q (w 0x19b43464acb876a 0x1e242c08a908d1b 0x1e2c30d85e3145a 0x2a462ec87910cbe) (w 0x2822566c1150e99 0x37c4df4acf8ad6 0x2b462c18a46937f 0x1942569c95d0ca1))) (q (q (w 0x1441de4ad58b06 0x2b661f583e515af 0x16742d181ff1311 0x18dc100857495b7) (w 0x2b7e271877e95bb 0x19ba570c12b05e5 0x2b8e0a380dd01b2 0x1a52185c30b0ce1)) (q (w 0x29221b6c37506da 0x17845484375897e 0x1b7c42988748ce3 0x2c6058843090eb) (w 0xcfa548c04f03cd 0x295c4534a319462 0x26f42d04ae585ea 0x2ba62f2877695cf)))) (q (q (q (w 0x4400a800b0e81 0x2bb608784ac95d7 0x168a577c115147d 0x51a578c53d1372) (w 0x7ec1234af381be 0x16742d086390a82 0x176c3c84af58ad6 0x2be628285aa95ef)) (q (w 0xf7257dc9450c4d 0x2bf62c3806906ee 0x10343bf84e31159 0x16ec30b8afa915b) (w 0x1e3c26484af0f26 0x1e1c1b484c70ce2 0x29fa57dc7910efa 0x1e3c30b88610bbe))) (q (q (w 0x28f253fcafb0ce2 0x176c53f4a3d822a 0x17745164a7f95f6 0x29fe57d8a7f15ff) (w 0x176c3c488ad0f15 0x1dfc5558390915b 0x22b4439893f0b0e 0x177c2ee8781084e)) (q (w 0x185c2638793095e 0xda453f85db0f12 0x1e3c57d877d0f0e 0x22b657d8aff0ce2) (w 0x2ada53fc11b0951 0x24ac1f54afb8b02 0x2c0e02880071603 0x2c1e1c88b05877a)))))) (q (q (q (q (q (w 0x1142584c6170ca1 0x1b7c390846f01a6 0x1b7a585c16102ae 0x5943908949147a) (w 0x272a51ec41f02ba 0x272e2dd8617097e 0x2c3607d80f70e81 0x2962587c3190c6d)) (q (w 0x1e243c0846f0a72 0x2a242f485eb0dbe 0x271c19f4b1190e6 0x214c32888610bd2) (w 0x2c2c3818a3d081e 0x1e345888617084e 0x296a4e3c6710f1e 0x2c444e387810bce))) (q (q (w 0x185c3c888ad0a02 0x271e3c686710f1e 0x5d251ec5bb10e1 0xaf44b44b118056) (w 0x18dc17d83409627 0x57442989690f26 0x2c563c68949057a 0xaf458bc9bb0c6d)) (q (w 0x1c0c58a89cb0f26 0x1e0436f84271616 0x118423e848d087e 0x1df43c38369138e) (w 0x19c43c78791115a 0x17a45528788938f 0x1ddc2f487889617 0x1b7c2378b0a962b)))) (q (q (q (w 0x1d1c3bf88731512 0x2b0c3814b0b884e 0x56c0b086bd0e42 0x11bc36f8ac382ca) (w 0x3541b98b149633 0x2b0c36f8451089e 0x1dfc2138b0b1632 0x17ac4394ac38e8e)) (q (w 0x276e58989da9617 0x2c2c53985e70f11 0x1d1c3bf8ac30f02 0x19c43c78617115a) (w 0x2a962138aa494e7 0xef400380871601 0x1e24552877f0722 0x1e3c43989490bd2))) (q (q (w 0x1e0427f84610ce2 0x1e1c1b48a7308fa 0xaf44ed4ac38efa 0x123421f86df1586) (w 0xda44e38a7308c2 0x1e44456877d0f0e 0x2ad24e3c6710f1e 0x14142ac49db8b76)) (q (w 0x2b0e30a865094e7 0x1942580c06107d9 0x57443a4b0b8c32 0x1394390864f02b6) (w 0x138c3bf87470f1a 0x2c5615e88de90eb 0x271c43a847d1459 0x22b43be878706d2))))) (q (q (q (q (w 0xed41ec48758f22 0x159446c49c78b06 0x109c2d545658ace 0x21d42ef88728acf) (w 0x2c66069814691b3 0x2a14213876f0dbd 0x1e243bb878106e6 0x1dfc2ed85df0bba)) (q (w 0x1dbe338878f10ea 0x1a7e337869f0339 0x1724542cadd0c65 0x1d1c2ed8a5a95bb) (w 0x19c43c786170ede 0xda443a848b115a 0x1dbe46c877d0f0e 0x1e2a456c10f0e99))) (q (q (w 0xc3431448d995aa 0x21d457f876e8c53 0x45425f84a88edf 0x296e14485d490eb) (w 0x2b56087824f05e5 0x18e257fc617094d 0x252252dc63314b6 0x89c4634b1b82ae)) (q (w 0x2c7e03083de963b 0x29ca575c78715d5 0x15843c58b21876a 0x134426983689647) (w 0x2c8e30b8b22964b 0x296c513c43d144d 0x2ca62f38a08964f 0x2cae1d0839d0b39)))) (q (q (q (w 0x2cb62d083a70b3d 0x17d42fd82790b7d 0x15842ae878a84f3 0x2cbe4af84f68b7f) (w 0x17524c0c5bb1301 0x29b45204b318502 0x236430d878a94db 0x2cce13e826e91b3)) (q (w 0xbd259ac2f905ea 0x3445744b37825e 0x15ac52d4ae9828e 0x2cee18b8aea9673) (w 0xcfa59ec3b507b5 0x131427a4b3f932e 0x2bc653e8af09683 0x76e33d868903b5))) (q (q (w 0xda233dc56b0c65 0x11fc1b446898a86 0x123c1b44487890e 0xf2c42d4b43892e) (w 0xc4c31b485b887a 0x2cc1374b458b96 0x7625a3c2f105ea 0x175a0ecc66b0d0e)) (q (w 0xd8c3b742898512 0x90c2d245d786be 0x2bc61818af08d0f 0x13da5a4c2010c6d) (w 0x15b431a4b4b88d6 0x2cee1418b3a969b 0x113c25383af0ee5 0x257429e87888ee7))))))) (q (q (q (q (q (q (w 0x113a5a7c78b0b02 0xe7c1c84b51884e 0x216c3194b5387ca 0x1e24282852496ab) (w 0x2d5e1f288db06d6 0x16ac2d882750b81 0x2b7656e83688b83 0x225a5acc40109e9)) (q (w 0x2d763c58b5b8c2a 0x1e225afc8611611 0x1e3c2ed8b5d96ba 0x113c011819c96c3) (w 0x109c3b9419d88a2 0x2d8e02783e88ee7 0x1e2247fc5bb11fd 0xd7c26a4b65912e))) (q (q (w 0x14ec0cb852696cf 0x1e3c2f38b5c8a4f 0x13c42c7862296bb 0xfbc3b9458f8b76) (w 0x1e3c46c877f09e2 0x2d845ae895f0f02 0x13c63c786170f06 0xf92501c3c51405)) (q (w 0xf1c2ce4b5d8742 0x19442c0878a96d3 0x25de203897696d7 0xda2503c40b140d) (w 0x2b5c1f54b6d944e 0x126256bc38711b6 0x21a25b7c35d06c6 0xdf456c4b7181be)))) (q (q (q (w 0x22d61e388b496e7 0x28225bacb6915b5 0x9ac17c48b5916a 0x178c2ec8aac96ef) (w 0x16c2278c78309e2 0xe2c1f64b79849e 0x1e0c25a879296f7 0x179c3c04b7d89e2)) (q (w 0x2dfc5b5878896ff 0x2ce25b5c78f0c2e 0x220c56c4b3986c6 0x2b4c2ed84af1672) (w 0x1e3c21384f10c2e 0x23643bf8b7d16d6 0x1e2c5b28783110e 0x1702441c78f0c2e))) (q (q (w 0x176c3c4878b0a0a 0x257c23386970d5a 0x1124213888308d2 0x12cc258861716d6) (w 0x13c43c1877b0f0a 0x220e3c78b7d0c42 0x28220d5c1b90355 0x2b4e1b4856b155e)) (q (w 0x2d9658183630779 0x2b4e2f1839115a6 0xd4020803d0131 0x89c29d85bf0846) (w 0x100c25080d501c2 0x113c22985a304f2 0xe8433986ad0d42 0x1a5c1aa836b1656))))) (q (q (q (q (w 0xd741ca8ad90d36 0xfbc546878d15a6 0x1e043c8858109ee 0x178c2ec87770f12) (w 0x1e2c30d85e50bc2 0x1dec3c287870efa 0x12bc46c877f0e7e 0x220c2d38b7d0c42)) (q (w 0x1e0c27884b10966 0x178c2ec895e806b 0xd64418783006a 0x1af201ec3630ae9) (w 0x109c22840999122 0x9e60b1803481c3 0x21c2201c8a705e5 0xaf42dd838715ce))) (q (q (w 0x1b7c2308791093a 0x1dbc1e386710f1e 0x23941f483eb073e 0x1df43c380350bae) (w 0x1e02278c8d90efe 0xdac27884831542 0xd42eb88e507d6 0x1df43c388d90efe)) (q (w 0x16fe58c878089e3 0x2492339c6710f1d 0x1c84241878101a6 0x1a5c58987908d2f) (w 0x1b7c0ab850108c2 0x1e1c2eb88e502c2 0x13c403086730efa 0x14040ab81610e42)))) (q (q (q (w 0x1dfc01a85d711ca 0x1e4c3be878711b2 0x2b6c4cb8a3089e3 0x129c213878f0bca) (w 0xebc1be83a10f02 0x175c47283e907d6 0x1df43c388d90efe 0x1e4c30880350ede)) (q (w 0xa4219845e8d2f 0x16fc1be89290012 0xd42eb88e50b4e 0x1df43c388d90efe) (w 0x1e3a2dfc0610e42 0x1a5c03085bf15d2 0x55c0b087210dbe 0x12bc266876f09f6))) (q (q (w 0x9e613c803509e2 0xe1c3c88a091479 0xd42eb88e50906 0x1df43c388d90efe) (w 0x1dcc3c044f188c2 0x1e442f388708b7f 0xf941e38b288d2f 0x1a8450984f08d43)) (q (w 0x28343c885bb0d2e 0x175c47284830902 0x1e1c46c877f006a 0x1e4c25f860d0efa) (w 0x16fc23082790e06 0xd42eb88e508c2 0x1df43c388d90efe 0x1c0c3c984bf0c1a)))))) (q (q (q (q (q (w 0x236c5af44f184f2 0x140413c84d7078a 0x1e1c2eb88e509e2 0x23643bf80350efa) (w 0x1e2c5a78b568b7f 0x16fc2ce8a090a6e 0xf14553835d11b6 0x13c4280827909ae)) (q (w 0x1df43c385d711ca 0x16fe01a88d90efe 0xd741c889cb15ed 0x13c428084d7078a) (w 0x1df43c385d711ca 0x1c0c3c988d90efe 0x19cc13c80350b7e 0x1e3c4ae8b0884f3))) (q (q (w 0x16745a7865089e3 0x175c4728a0f0ad6 0xd413c877d0f0e 0x2ce22dfc8d90efe) (w 0x1df43c3876f11ba 0x185c2df803504f2 0xe7c56c45bf8f1e 0x13c42df867386ba)) (q (w 0x1dfc01a85d711ca 0x16fe3be878711b2 0x1a3e12e868f0d35 0x12a415e8115150d) (w 0x109c1138035067e 0xdf41d087810b46 0x13c45b0879115b2 0x237426584cf0e06)))) (q (q (q (w 0x185c2df8501095e 0x1dfc2eb88e50f1e 0x9e43be878711b2 0x1e2201ac671006a) (w 0x19943c14279954a 0x16fe25b84aa89e3 0x1a5e3c986590069 0xd2350c11b0ecd)) (q (w 0x9e239fc78d0cc6 0x1e043c7859d0a7a 0x283c24186710ad6 0x9e63c3877d08c2) (w 0x1e3c3c08427094d 0x1e2c1da85d90bba 0x18f413c8501095e 0x1e4213cc4f10efe))) (q (q (w 0x171c31a47678cbe 0xd413c87668ee7 0x18ca13cc73f0d2e 0x2c8c31947858b2a) (w 0x18fc2e485db0f12 0x2874263877f006a 0x19c43c787870efa 0x1a5c39f82790ece)) (q (w 0x2bfa13cc03509e2 0xf3c2ce44f1884e 0x199401a467186d2 0x167430386328e7f) (w 0x198c3c688718ad6 0x124450788dd080a 0x9e401a87870efa 0x1d9c34b873f0f06))))) (q (q (q (q (w 0x2aac1f44883806a 0x25f43c7809b084e 0xdf430587810bb2 0x168c56c856d0c56) (w 0x198c3c685430b3a 0x237425782790c7a 0x1404265877d0f0e 0x1e0c34b80351106)) (q (w 0x1a5e01a87670e7e 0x1a5c20686630f19 0x1cfc3c18279006a 0x9e633686ac806b) (w 0x1a5e32486430c49 0x172356c1cd0ab5 0x11ac3c043c98792 0x1ebc18c87048e7f))) (q (q (w 0x1e9a3b3c4b5096e 0x160c3cd48838c36 0x12dc4fa48d98f4e 0x24a60f182f4924b) (w 0x1eb2509c4c513e9 0x12dc27a4a31857a 0x2a1e0e68220947b 0x13da546c4791121)) (q (w 0xd02550c46b09b6 0x1c12555c2bd046e 0x2b4e35f84b702aa 0x8824d7c60f135d) (w 0x48c3364ae99372 0x13241b4466d823e 0x2bde28084c9899a 0xbe2584c66509ed)))) (q (q (q (w 0x2c8e17a8b1384fa 0x1e8c00a80110e89 0x2d3e1fb86be9653 0x6aa5abc5830f4d) (w 0x168c0d5c02b0432 0x14342bc85350f52 0x1e6a5afc7990f4e 0xe7c1d28b5715b2)) (q (w 0x17845af4b5786ba 0xfac3d385810f4a 0x2d7e3d385830f36 0x2b625b0c3c715b1) (w 0x2d7c29e85e716de 0x15e43d485810f4a 0x2dae3d385830f36 0x5843d789cb0e09))) (q (q (w 0x1e641b4849d1672 0x1ea45ab863f0f46 0x13ec3d587ad0af2 0x2d5c1b18ad896af) (w 0x14f42c1879b0bce 0x1e942bc87a916be 0x17845b587a70b02 0x2d5e3d385810f4a)) (q (w 0x2ca25afc4b714cd 0x180c2ce4b6b8016 0x2df62c3879a96df 0x18e25bfc52f043d) (w 0x18fc27b4b818632 0x1e7c23083ef0c96 0x166c1114b83881a 0x2e1e11d8220970b))))))))) (q (q (q (q (q (q (q (q (w 0x2d5c2bc8b830f51 0x2d5e3d385830f36 0x10c25c1c52f1709 0x2d443d54b85886e) (w 0x27cc0d882249713 0x2e3613e86369717 0x2e225c7c5330449 0xdac32584610bc2)) (q (w 0x2e4e31c87ae9723 0x1e941c38b910f39 0x2d5e5ab87a70b02 0x23625c8c2410445) (w 0x2441f54b5796ae 0x2e5e21b80b0972b 0x1ebc0d183131651 0x1eac28689690a6a))) (q (q (w 0x1e92594c7990bc2 0x1e6c5948b9994de 0x13fc1d4839f172a 0x1eb424d849d057a) (w 0x224c327864308c2 0x32c3ce83290e46 0x21cc4f881090dc2 0x2e6e07087aa8937)) (q (w 0x193c230849b0bb2 0x1e6a24dc0cb0f3a 0x141450b8b9d9496 0x176c3d587a51256) (w 0x2e7e1af8b570bb2 0x2e8628485b70bd9 0x142c5d0889d1651 0x127c15e84ff07d2)))) (q (q (q (w 0x10fc1de8b9f0f5a 0x1e9c24d835f06c6 0xbcc17c89f1039a 0x1e64004800f015e) (w 0x224c324864308c2 0x4243708b9710e6 0x2e6a24dc3290e46 0xf0c1de449f8bc2)) (q (w 0x2e6e5ca83ed172f 0x176c3d58aa50f49 0x2e625cfc4610bb2 0xc45cd879b093e) (w 0x126c0808007093f 0x21cc32784610212 0x32c3ce83290e46 0x2b424f87448213))) (q (q (w 0x193c23081090266 0xca439188731126 0x1c8c0a780cb0f3a 0x2d5c58f41098652) (w 0x2e8224dc3b50c9e 0x4c41768b851436 0x1b8415e849b02a2 0x1c8c32184610f32)) (q (w 0x1eb444981090652 0xdcc32787a7173e 0x290224dc79d0f4a 0x1afc3cf849f87ee) (w 0x126c230815902b6 0x126e19487230c86 0x54c3cf8a630e09 0x19245764a1b82b6))))) (q (q (q (q (w 0x18dc3d74a418c9e 0x10dc05c82e912d2 0x127421e8441087e 0x86c28585350752) (w 0x29040a8808b118a 0x109c50d86e1057a 0x126c2f087ab0a1a 0x11843cc8b9f0f5a)) (q (w 0xc9c449864f0c86 0x1e74194872310e6 0x1e9c3cd83b50212 0x2ca40e18b7e886f) (w 0x25a43d78317002a 0x1e8c3d685ed057a 0x2a943d285db0f56 0x1eac1318a1b0dc2))) (q (q (w 0x4c45bb82f905ea 0x118404588c50a16 0xc9c449864f0c86 0x1e74194872310e6) (w 0xbc2220c4370f36 0x27bc005831304ca 0x1e8c25784bf0f5e 0x1e9455287ab0956)) (q (w 0x6e438287450352 0x43c099812b0262 0x11040a88221044a 0x11843cd83b5086e) (w 0x21cc449864f0c92 0x4243ce83290e46 0x56c24c44378f4e 0x17642db843f093a)))) (q (q (q (w 0x142411282ed1712 0xdac1cf838b0066 0x4c45cd8b850e8a 0x10dc04881510266) (w 0x224c32784610f32 0x1e74194872310e6 0x4c43a241098212 0x2ce412644378266)) (q (w 0x1e7c4f78a0d02ba 0x12bc25f84b70f5e 0x1c143cd83b50956 0x4cc09581b91736) (w 0x5441108225021e 0x1e9c22b85dd0f32 0x11062f187a308b6 0x168c3708aab0f51))) (q (q (w 0x17743d684ff090a 0xbd417d807f0d7e 0x6c40df81ab086e 0x193c44984410116) (w 0x1c8c43986430c92 0x6ae08485e70652 0x116e230876709e5 0xaf424cc2270681)) (q (w 0x12140d586e1043e 0xbd417d845b0f3e 0x190c220808b086e 0x17743d6864f0c92) (w 0x224c43983290e46 0x292c46041ab8212 0x2e6c5ce444196ae 0x6ac0e681e30882)))))) (q (q (q (q (q (w 0x26a43d287a70a0a 0x42422485e708ae 0x224c19388730e46 0x4265ab86490652) (w 0xbca0d5c7a316d5 0x141c3d2444184d6 0x116e2bc85810f52 0x126e2ed85e711ed)) (q (w 0x11e423589df0f59 0x142e04182228a0f 0xe841c885dd0a9d 0x14cc0d847678a5a) (w 0xc422e8100918b 0x29060df81b09437 0xbc2555c1a3043d 0x1682576c2f50166))) (q (q (w 0x1fc5a74b1f83f6 0x12aa460c7771182 0x13940a24b29876a 0x156a5b5c115169f) (w 0x7f402c4b8983a6 0x7f620583e480b3 0x157a5ccc5610ab5 0x8ec4ab4b9d839a)) (q (w 0x2e7417c4b9f830a 0x2e8e159833a973b 0xc825d2c64f0c82 0x2e925d3c1fb04fa) (w 0x2bc0bc4ba58602 0x6c40c281e89753 0x2e2c02989b71716 0x2e5e5cb83ea9757)))) (q (q (q (w 0x2cd25d6c1f11339 0x64c14c4baf83c6 0x5dc0ba82249763 0xd341a78a169767) (w 0xe1c02b8b8a976b 0x1b225dbc3eb07d2 0x8bc11688170822 0x95c17c87b2845f)) (q (w 0x27041694bb9849e 0x1bac07c86dc9777 0x2efe47a833e977b 0x26761a585111339) (w 0x20a2294c1990a51 0x2f0628d851d0b3a 0xb82144c62f0511 0x3dc45f4bc383a6))) (q (q (w 0x3c0804bc581f6 0xc344b64101800e 0x1d661c08758978f 0x102c56d83a107d5) (w 0x2f2e205892a9793 0x18e25e6c08d12d5 0xdfc46e45718ae2 0x2f461e283bc979f)) (q (w 0x24aa5e9c64715f1 0xe7c4954bd58742 0x2f6632783b697af 0x1ae25edc5430b39) (w 0x1b125eec06f00ea 0x2f765ee872b00d6 0x239e226848311cd 0x1c8a547c661151d))))) (q (q (q (q (w 0x1c5a199c333065e 0x2f7e3df87370226 0x212a5f0c74d0e6d 0x184c5514be38cc6) (w 0x193c32485be9547 0x2f962ef87c28b7f 0x1ddc5f3c5e50f1d 0x4400586a697d3)) (q (w 0x5dc10f4beb905a 0x5d40c880110016 0x1ec25f6c0110016 0x2fbe3dc80110016) (w 0x2fb2195c32b0e45 0x190c27a4bed8322 0x1345884bf18c9e 0x299a588c221043e))) (q (q (w 0xed42df4bf3884e 0xcce1998a768b7f 0x29de25784bf1725 0x2fb25c9caed1621) (w 0x2e4c17a4bed802a 0x1a025fac1dd1727 0x109c2d746818652 0x2c008869c8b5f)) (q (w 0x2fde39880150e62 0x2fe618684bf135d 0x18e431a84430ba9 0x2ff614e82f097f7) (w 0x2fdc39281f503f6 0x2ffc150821e97ff 0xc8c3928bf703ba 0x1a0416182bf1292)))) (q (q (q (w 0x2ffe11d8b108543 0x2622150c3290541 0x30062cf85a3079a 0x542601c08b13e1) (w 0xbca602c0e50262 0xdcc2954c0784ce 0xfdc27a4c098c9a 0x303614182f09817)) (q (w 0x303e0e081bb043d 0x193c32683b507bd 0x228e1fb88a29823 0x3042609c64917e5) (w 0xc5c5a34c1186e6 0x305e21c8430982b 0xf724c9c9930ba9 0x1edc3d9837307ee))) (q (q (w 0x19343da87bb0d82 0x13e44144c198c9e 0x11a4478859f095e 0x147441886cb1022) (w 0x543aa83210a36 0x301c17c81dd042e 0x17a42f580911832 0xbe260cc15100c2)) (q (w 0x22845758c0703ee 0x54c0ac815b1832 0xc9c19182a1053a 0x306616182c7057e) (w 0x54260dc56d173d 0x27c417a4c1d8116 0x228c46b4c1f83ba 0x642f5815b117e))))))) (q (q (q (q (q (q (w 0x1fc44c87510d62 0x190c0a8808b010a 0xb1c19382a10c9e 0x190c59748a39832) (w 0x1e0c1fb85eb0c9e 0x1af444c877f02b6 0x306415082c702b2 0xa840a888a3064e)) (q (w 0x193c3218a3c9147 0xc9419382a11182 0xa840a881530e0a 0x1e7a460c3251146) (w 0xa8445188c102b6 0x3032451c107064a 0x108453348c184f6 0x6ac14282c91742))) (q (q (w 0xe2c1c482230382 0x16fc3cd8b9b0066 0x192417681dd0f4e 0x22c0998799021e) (w 0x21cc0ad8913096e 0x1e540958705086e 0xc9445182a10646 0xc8c46087948b7f)) (q (w 0x872533c5bf064a 0x1ea2597c1c10376 0x2cbc0d58bff16b2 0x244c25b85bf14ce) (w 0x1c140ac815b0d7e 0x10dc098812b0116 0x190c43987950f32 0xc9419182a10c9e)))) (q (q (q (w 0x264c2e945bf9146 0xfdc20087f68ba7 0x12d425b871c9327 0x2d660d2822494cf) (w 0x4c446b4bff8b7e 0x28f2606c7b70266 0x1efc36087070802 0x193c3218131024e)) (q (w 0x28f43834c198646 0x1b043d884010252 0xc8c32786430f7e 0x56c60682f11832) (w 0x27c411d82390536 0xc8c5ff8221044a 0x53415085bf1146 0x2ab25ffc2a11146))) (q (q (w 0xb1c32786430bd6 0x16fc0ad8783096e 0xa84450812b0e06 0x2ffc556c3271146) (w 0x4c43dc801497ff 0x304e25b8c128f73 0x56c3888811105a 0x126260cc00b0bca)) (q (w 0x5e41788bed05f6 0x17ac3aa8c190d76 0x1ee45f781330256 0x190c5ff819115d6) (w 0x43c1938323055a 0x16fc16182bf1146 0x4ac60c46bb8542 0x1ee43aa817717de))))) (q (q (q (q (w 0x14c08783230322 0x1ee40ee8aac8f73 0x16fc15f82c30d76 0x88a556c2a11146) (w 0x2ab445081a50116 0xafc16187b903ea 0x1aec15088a30b7e 0x30342348a62955b)) (q (w 0x1f0c327864302b6 0x1c1c2df82c70f6a 0x14c55687b1024e 0xc8c45182a10d76) (w 0x4c40ee8740858f 0xa843dc8aad058e 0x16fc16182bf064e 0x17ac45186bb00a6))) (q (q (w 0x28742d142a18b7e 0x16fe1fc83dc858f 0x1aee327864314d1 0x1e243c18a530f19) (w 0x1efa3dcc7910dbe 0x12dc38348a394a6 0x158453b4a698f6e 0xa842ee82d0955b)) (q (w 0x193c3218a6285a3 0x17ac192843695d7 0xb462f582d097df 0x2ffe07e802d02a1) (w 0x306636b85bb0da5 0x1e02610c6430bf1 0x18d2611c79d065e 0x17641374c258b86)))) (q (q (q (w 0x30a628287a4984f 0xbc2615c3cf0ae9 0x6ec1114c2d8626 0x30c619287a4985f) (w 0x2e82619c3250355 0xc943d74ba18bc2 0x30de19286be986b 0x135e1ae835f09ad)) (q (w 0x1a5a4b2ca6712c9 0x178428446978ac6 0x5c22080b50b6e 0x18d461586368a13) (w 0x305a615c28514cf 0x88a61cc5b70bc6 0xbc1114c3b8352 0x8ec5fb4c3d8052))) (q (q (w 0x237426a4c3f847e 0x31062218b250796 0x7a2621c1c10b3d 0x303c622c223009e) (w 0x311e0e081bb030a 0x310631a8c410c71 0x13d2624c53d0b3d 0x138c59e4c4b8cca)) (q (w 0x29fe30f8a7e967b 0x31362e583130c69 0x1a04627c6650ca1 0xa2c2138b7898a3) (w 0x18143968739129a 0x1ccc2d185dd0bb2 0x186c26a84450bb6 0x111609d84ed0e6a)))))) (q (q (q (q (q (w 0x18164608a8b1321 0x1bfc22288dd0e5d 0x1ca42d18543164a 0xf3c18985cb0e62) (w 0x2d2a222cc4d168a 0xb2439686db0cca 0x182c226872f0bba 0xfbc2ca885b122e)) (q (w 0x2d2e2c687310e52 0x2de6276844d18a1 0x27d6276844d13e9 0x1ccc30a858116f1) (w 0x177c2ec85db0e72 0x14c12081e696f3 0xb244c888c102ce 0x237424884cf0c16))) (q (q (w 0x11142cb8b790e5e 0x2d1462687351696 0x188439887290b96 0x18ac0e0860a888b) (w 0x2d2e2a2859d0b46 0x1ca446e89170922 0x314e2c686210e62 0x1cbc257846113e9)) (q (w 0xfbc6254c5598a6 0x11343978c551696 0x31425a5c4af18a6 0x176439c86150bbe) (w 0x176c39987350b02 0x312e2ee872d09b6 0x18dc165831902cd 0x314620d85c90c16)))) (q (q (q (w 0x168c625872f143a 0x312e2a287310e52 0x1cd262aca1d0a01 0x1cbc33287391586) (w 0x16242e48c55089a 0x70439083330c16 0x1cc43948c4b187e 0x177c2ec8b4b0a8a)) (q (w 0xcea199c5db0e66 0x1b6c39782b30cca 0xbec5a18a0f0d02 0x17fc31986370ad6) (w 0x1ca42ef87230666 0x16b2199cb4b0e62 0xccc5fb4c4b929a 0x225c39a4333888a))) (q (q (w 0x1ccc39c86190cca 0xcac39285db0bb2 0x13b422683330bbe 0x2f740cc8906888b) (w 0x311c20d87210d72 0x176c2d18733126e 0x177c19587230382 0x1c8662987470a8a)) (q (w 0x1c8430585c918a9 0x1514222872f18a6 0x111619987310e52 0x1ce436d80d513d5) (w 0xb24391832b0e5a 0x177c2ee85d9055a 0x1c862e587250c16 0x29fa476c8ed088d))))) (q (q (q (q (w 0x12bc59286ff084e 0x241e39c87310e52 0xa1c2b588ed06d1 0x241c31b8633129a) (w 0x1864398872909b6 0x1e1428042878e72 0x95c143872f11ba 0x1764391872d0e72)) (q (w 0x1c842a185df0bba 0x2fdc2e585db0e66 0x1c943988729088a 0x237433d42878666) (w 0x11163988729141e 0x1114397844d189d 0x1cd42c0861d0a86 0xc8c29e87330c0e))) (q (q (w 0x111614383330e4a 0x1cba390c6310b39 0x18d42b58b79141e 0x216c39085cb0e6a) (w 0x2fda390c7290e62 0x111414387211696 0x89c3328ac48e43 0x177c2d187230656)) (q (w 0x2d0c50786db0e5e 0x1cc439486330ad6 0x2c24397432b8bfe 0x25dc50e88e711db) (w 0x11843988729144e 0x239e195859907de 0x15ac507844d11d9 0x1cc439488e70b3e)))) (q (q (q (w 0xccc19583ef08c2 0xa1e3908445050e 0x59a195c5cb0c65 0x131c26782c70482) (w 0x79c31b87310e52 0xcce17882f300a6 0xc4c222ca6b0c6d 0x1b6c39784791242)) (q (w 0xda2390c2870e76 0xccc39048e78832 0x199446843338626 0x2c9418e863a8e43) (w 0x23b64af878291a3 0x241e3e1846f0dc5 0x17ac3c8846f0f01 0x24863bb86df0bbe))) (q (q (w 0x257e37085eb0dd5 0x289e3d6846f0dc1 0x107e048807f083d 0x1ac2535c3a70aa1) (w 0x1bb2584c6dd08de 0x206a5a5c46908de 0x2d2e5a586fb08d6 0x20343ff84790dd5)) (q (w 0x12dc53f4b4b9696 0x2f762f588be96f3 0x314e37c846b1031 0x2fda027c04f043d) (w 0x193443e4c57833e 0x2ede0448bb690fb 0x172027c04f0445 0x178439c4c5987a2)))))))) (q (q (q (q (q (q (q (w 0x70c0df822298b7 0x2f261ae8bc898bb 0x317e1ae83bd10bd 0xbe2630c5451801) (w 0x99c0a88c638436 0x2144a94c6581ee 0x1c040d18bec98cf 0x19245654c698a32)) (q (w 0x109c3ef8acb8c9e 0x1f1c21b85e50fca 0x5d445f8325176a 0x43c099813117de) (w 0x2ed43a84bef82a2 0x78c5d44c6b82ea 0x1e72636c2f305ea 0x44c1714c6f864a))) (q (q (w 0x31ce2e7836898e3 0x1d1244fc585113d 0x143263ac0e501d6 0x14640bd450d86a6) (w 0x14660ff871e82f7 0xf22144c4430511 0x243c34043c98096 0x8c6118844c8e3f)) (q (w 0x2f12084c3250211 0xcc462490f81fe 0x126e2f4849a918b 0x31d2501c34f1405) (w 0x19645634bc581da 0x290e00a8a42958f 0x23fa63ac40b17b5 0x19544d748ff8ca6)))) (q (q (q (w 0x31de27080e0935f 0x292260dc18d1835 0x138c3eb4a4989c6 0x21d627288748faf) (w 0x226a1bac4e306e9 0x138c552489b89ca 0x19ce1d28672954b 0x2a3a579c4e915e5)) (q (w 0x2d5c22d44dd89ba 0x26760b9899c88b7 0x2e223b3c34d0ecd 0x5c3b14a8f8c3a) (w 0x25a632989688ec7 0x2eda4c0c6151301 0x6344684b89800e 0x2ede0c28c6091a3))) (q (q (w 0x272a630c6530ca1 0x196431349cb8ca6 0x145628a856498f3 0x12b22b2c65d1565) (w 0x13842534ab389c2 0x31f626c84f498f7 0x2b1263fc327041d 0xc8c5514ac5864a)) (q (w 0x2c662748b189547 0x2cf25fcc66317f1 0x15e455f4c818b06 0x321632e84f69907) (w 0x2222274c4e915c5 0x186416f4ae3864e 0x163e325858e85bf 0x2b9a275c4eb0ca1))))) (q (q (q (q (w 0xc8c5784c878cbe 0x322626c84f295e3 0x21d2521c1911485 0xcb444d48758c22) (w 0x226e2708b50865b 0x1422579c33115e5 0x1614547426b84d6 0x260632d89808a13)) (q (w 0x2e7a492c4d91249 0x3c5d74a8f831a 0x2e7e3068c6096a3 0x2b425d7c5831495) (w 0x195c5a04ad189c6 0x2e6e0488b9a9683 0x13c2641c60f1905 0x198c57144f189c2))) (q (q (w 0x163e31f858e95c7 0x15d2578c66515e1 0x16cc5984c8b83f2 0x323602a83bc9663) (w 0x31e2647c241058d 0x15ec53c4c91861a 0x12dc08d8bf294f3 0x25ee003897a9927)) (q (w 0x325601985311481 0x87c02781f903d1 0x32661ae8988992f 0x2f2e5028bcb142d) (w 0x326e28d851d0b3d 0x32763fe83731079 0x6be0c385e9035d 0x327e0d3819f12ad)))) (q (q (q (w 0x16fa64ccc990a9d 0x317c49545bf86e6 0x19a2651cb9b1943 0xebc5594ca580ae) (w 0x2c42654c3e9194f 0x1aec36a4cab80a6 0x29be3278a6e995b 0x32be07b80fb1765)) (q (w 0x32c636483f90fdd 0x1924659c4271565 0x23c044869c996b 0x32e604789b0996f) (w 0x2eca65dc5e90e65 0x3ec1554cbd802a 0x543584cbf834a 0x3306418800b0022))) (q (q (w 0x1ffa661c0f702a1 0x27a2662c81918ee 0x16ec4074cc786d6 0x15c4824cc99016) (w 0xe3a665ccaf120b 0xf4402f4ccd86be 0x88c21783ea80bf 0x33460cf82aa999f)) (q (w 0x23fa669c0ad05e5 0x15b431c4cd5897e 0x248454488ec99af 0x15b42e98b4c9513) (w 0x33662f587808ba7 0x1e42537c46f14dd 0x16ec4194cdb8bbe 0x2faa66ec831105a)))))) (q (q (q (q (q (w 0x5435888d50b76 0x337666e800b0022 0x4d202dc05b0409 0x9845214cdf8012) (w 0x1b4c1fc87f899c3 0x339628285b099c7 0x339e42585bb108d 0x1a420ecc1f103b1)) (q (w 0x10045f8417d82fa 0x23c4ea83ec83e3 0x78c05481348d23 0x275617882f30516) (w 0x2bb417a80550269 0x33a606a8c7697e3 0x2ada513ca270f39 0x19343968733129a))) (q (q (w 0xbc45768c26956f 0x15341d38b5c984f 0x2d4c1a683e48a9b 0x2dea5aec4ff16a7) (w 0xc344d74b7b811e 0x1a5e34b8734935f 0x33ae188826105dd 0xaac111823d19c1)) (q (w 0x33b607881a500f6 0x13ca677c26905e1 0x69434e4cf19696 0x33d61da873499e7) (w 0x1a7267bcc3f1291 0xa40568cf9809a 0x19244a6855a99f7 0x1cf439a85630c9a)))) (q (q (q (w 0x33f62378c768ac7 0x266429c83330e6d 0x193c32185f90bf6 0xa8415683230e4a) (w 0x1ce414e82850e76 0x11bc2f285e90e66 0xa8436d85df0e76 0x190c44e85eb0e5a)) (q (w 0x177c39d846f055a 0x17ac39682a10db6 0xc8c39281dd17ee 0x1cda199c6811292) (w 0x156c2b0859f115e 0x1cd432686490c86 0x71c0e08733129a 0x11bc2f285e9055a))) (q (q (w 0xa8436d85eb0e5a 0xcce0e683330e76 0x252244ec18b1855 0xccc46082d5181e) (w 0xc8c39286810bbe 0xc5c5fb43338542 0x2fec01e85d4915f 0x4c34e403d94ce)) (q (w 0x30fc10f4c2b801a 0x33ae0978cea99ff 0x22ba680c5df0d01 0x1ce466a873d0626) (w 0xaac37f85e5033e 0xbe417d80ad025a 0x340439d833315da 0xc8c392868104ce))))) (q (q (q (q (w 0x33cc4a448af9292 0x1a041918725025e 0x1cec66a873c99e7 0x179439c82fb1a02) (w 0xbe467986ff0d02 0x33ce45783230e4a 0x2524189831718ad 0x1a04191872519e6)) (q (w 0x33ce0148cf898af 0xaac67982251291 0x22bc340833318ae 0x315e191872505f2) (w 0x8f439585bf0d71 0x1ccc3968061196e 0x17a42f58225043e 0x33840cf8cff0e6e))) (q (q (w 0x193c3268731062e 0x315c3408261115e 0x1a5a2dfc3230e4a 0x16fc4cc873d05f6) (w 0x1cdc68082690e72 0x1a0462b826119fe 0x1cca34bc3230e4a 0x266434b81a71896)) (q (w 0x93c68086490b7e 0x1a0462b82690e72 0x16fe4a483230e4a 0x1a5e191872505e2) (w 0x315e01e81ff17f5 0x192434b824f1895 0x1a042df8cef0e72 0x1a0465d83230e4a)))) (q (q (q (w 0x252462b8b108d2f 0xbd44578c2b0b1a 0x1a5c4cc82f104c2 0x16fc6808cef0e72) (w 0x1a5e19187250d02 0x1cdc67b8b111291 0xbc417a82610d2e 0x1c944578c2b0b7e)) (q (w 0x158a2dfc6810646 0x7740e68737007a 0x177c2df83230e4a 0xf634085e90e66) (w 0x33dc11180250395 0x3384152869d007a 0xccc398826104ce 0x16fc0f181dd0d02))) (q (q (w 0xaaa012c3230e4a 0x67c11181cb99f6 0x1a041998bf719ee 0xc8c39285bf03ba) (w 0xccc10d81ca8d2f 0x1caa0e5c5bf0d02 0x157c1b983af07da 0x193c326864908a6)) (q (w 0x22be23785bf039a 0x32c01880f10db6 0x1a0419981a50556 0x1caa615c9490e6a) (w 0x168c60485cf12ee 0x27540c982151802 0x5c056812d0556 0x1cc434b8c2b0d3a))))))) (q (q (q (q (q (q (w 0x78c0ee86810666 0x1c9417981cb0b7e 0x25c234bc9490646 0x1a7467686db057a) (w 0xaac11180ad049a 0x61c53385b910fa 0x1cdc01e85630a72 0x9417981cb0d2e)) (q (w 0x73419986430e62 0x177c39d81e303ba 0x1ccc4a685eb0e5a 0x1c944a486810bd2) (w 0xaaa012c5bf0646 0x30ac34e80ad10fa 0x1a0419982f30396 0x1c942df894903c6))) (q (q (w 0x14dc39d87330646 0x23c55b872a807b 0x99c670869d18ba 0x25340128537007a) (w 0x177c2f587330e5a 0x77434087310bd2 0xc8c392894903c6 0x253445740258b7e)) (q (w 0x3c4399873b0db6 0x177c06580290062 0x17ac155872d0bd2 0x1cd43408333034a) (w 0x16fc01282e91292 0x300201ec3230e4a 0x1cdc64f80f19932 0x8545fb83130ac6)))) (q (q (q (w 0x7740e68731033e 0x14842df83230e4a 0x1b6a0e5c6810bbe 0xaac06580e719fa) (w 0xccc2ef873b0396 0x9417487390d02 0x25240f1803d0d3a 0x962df83230e4a)) (q (w 0x32ea01ec46f12d1 0x1a042f5872d004a 0x1cda012c6810bca 0x29f42d141cb93b6) (w 0xa2427d860a8667 0x158e18982f28513 0x1b622dfc5dd145d 0x1be40ab85bb1922))) (q (q (w 0x1bec22686470bc6 0x28bc27286db0b7e 0x17745dd45bf895e 0x1ad45ca86df12be) (w 0x1bf446e837d02ba 0x28bc27286db0b7e 0x113437386f109c2 0x32422dfc44d09fa)) (q (w 0x16fc51046978b76 0x112407e8bbc8b7f 0x22be0488cce90fb 0x54008800b0d65) (w 0x774576494d904a 0x54005817693ab 0x44005875094fb 0xb9255bc7f1002a))))) (q (q (q (q (w 0x161441a4bbb8646 0x228401a4bbd8b12 0x2bee2828afa9813 0x2f0a284c5050a11) (w 0x2a943dd4bc38646 0x312e30e82e49857 0x1eca4b7c61912dd 0x1f043dd87b5154a)) (q (w 0x32661da874e98af 0x327e197819913b1 0x1ef202dc1eb00b5 0x1baa0f5c6190c2a) (w 0x13d265dc0df01a2 0x12dc46b4ced8cba 0x2c46b4cef8d5e 0x2762679c011002a))) (q (q (w 0x7a411049d98646 0x1caa67bc0070056 0x6c267cc4e309ca 0x6b60dd81ad19ee) (w 0x32ec37080d30f39 0x33fe008801899f7 0x1a92679c81119e5 0x208400880150016)) (q (w 0x2fae00a8bea9a03 0xa5a681c4110b45 0xc8c1714d0581be 0x341e127887a85c7) (w 0x3ce07480f302ed 0x342639085cb1245 0x21da2e8c43f0ba1 0x109c1254d0b80d6)))) (q (q (q (w 0x343619480248497 0x1942687c3230ca1 0xed441a4d11889a 0x344e1ee83db06e6) (w 0x227c3d381991069 0x16143fa489f8422 0x197c4244d158b16 0xb2c55b4d178cc6)) (q (w 0x161c1ee4d198592 0x62c5084d1b86e6 0x201c2bc88089423 0x6841114d1d8ada) (w 0x34861138ac69a3f 0xc2a691c0610659 0x8045c943098612 0x349613182f28617))) (q (q (w 0x156a0b6c02102d9 0x4b445f49d193a2 0x202c66489829a4f 0x254a4c1c80f0c26) (w 0x224110495380f2 0x34ae09086669a53 0x1964696c3230675 0x7e46004d2f8606)) (q (w 0x8ec3aa4d319892 0x184c6874d33847e 0x34de4988d358cb2 0x2b2269cc3231a21) (w 0x176c47a4d3b8646 0x34dc2c088051a5e 0x34f632c833a9a6f 0x201a69fc3b50ab1)))))) (q (q (q (q (q (w 0x50a69bc7b51a6e 0xa3e19182e3051e 0x23d269dcd3b0e59 0x15544c14d418bb2) (w 0x262c470825705c2 0x201c2c088050bc2 0x184c310879d0646 0x34bc3da45558606)) (q (w 0x89c11049839a82 0x2445518ac7039a 0x2a8c51186509547 0x1ed432c86130646) (w 0x1e743da880b04ae 0x350e1fb86c69547 0x2a8a6a2c2b51a5d 0x34dc3da85551306))) (q (q (w 0x260e67d88688aab 0x5141728061150d 0x18411142e58646 0x2a8e0e68bba950f) (w 0x17e269bc5e11009 0x28ac1714d479696 0x352606d86669457 0xb926a5cba30dd5)) (q (w 0x350419d4d4d8c8a 0x2c926a8c3231a9f 0x354e2b68639165a 0x325c2c081a31009) (w 0x350419f4d55900e 0x1ed419182271aaf 0xbec6a84d598cca 0x1ed26adc6650f6a)))) (q (q (q (w 0x357e3328d5d9aa2 0xb6c6b0ca4f0fd9 0x64c2d1887b12ee 0xda43aa8c970a8e) (w 0x17142e3856b101a 0x200c31b86390b86 0x1e743da83230f96 0x6c216dc555101e)) (q (w 0x4326b1c1870bc2 0xdc62385b70162 0x33dc6b1875518d2 0x256c596862b192e) (w 0xb6c2688b25027a 0x1f2c4018d531abe 0x35646ad8555101e 0x1ffc0af86c70e5a))) (q (q (w 0x8dc6ab403782c2 0x1b1c33280371012 0xc8c0b0815f0ffe 0x18c459640378f6a) (w 0x4f652083328163 0x1764406865f139d 0x1e743da82270646 0x1ffc332833c85b7)) (q (w 0x187c17243338646 0x1c3422681130602 0xac52042e58e5a 0x16846678c971483) (w 0x178420685d90b46 0x1b1c3da83231ac2 0x198c6a84c4782ca 0xc041728c471012))))) (q (q (q (q (w 0x1cb401b870d0226 0x354201bc2db0f6a 0xcda16dc70d0602 0x21a43da42e585f6) (w 0x6fc64b4c4799f6 0x200c6a982c70eaa 0x31a626786390f96 0xde01b8c470e59)) (q (w 0xcca623c663067d 0x2382199c161044e 0x512291c5ef0a46 0x267409082e70082) (w 0x148c14c80d701b6 0x95c30c83230b5a 0xac431b85b91016 0x1e74191833f11ea))) (q (q (w 0xbfc17d8227101e 0x1ffc332844d05fa 0x11343ff86651a1e 0x343a090c80b0c32) (w 0x267640585238c32 0x48639681610241 0xcca667c1610899 0x4946a641218242)) (q (w 0x102c2d143338f6a 0xda43f688050a7e 0x201c2e785830b02 0x200c6aa856b0eaa) (w 0x16442fb4d4d8f96 0x18fc40688f5067e 0x20242bd88050bb6 0x203c1918d1d1a9a)))) (q (q (q (w 0x16462dc87b50aaa 0x18e20eac8f503a9 0x155440786370b22 0x182a199c33305f6) (w 0x34ea2c8c2cb0a8a 0x1e7440582570c32 0x17246344d1d8f6a 0x1ffc40688090b96)) (q (w 0x2674332865f0cc6 0x1ed42aa880f0c6e 0x4841998d1d05f6 0x1cb42aa87b5199e) (w 0xc046384121806e 0x1cb419181210e1a 0xdc40582570c32 0x3472090c7b50f3a))) (q (q (w 0x176468e43339aba 0xcce199865f101a 0x4fc31d815f18b1 0x2cc055818b0502) (w 0x9b6138826d001e 0x1c3413685b30c6d 0x48419982fb0602 0x4862aa880f0f6a)) (q (w 0x93c12b80371015 0xa5201bc79d0f6a 0x1cb467d82b30646 0xdc09086eb0f3a) (w 0x187c56441218f6a 0xb1a136c72d0646 0x10417342718a86 0x51406b80db0cce)))))))))) (q (q (q (w 0x49430f83230286 0x1f24158866b028b 0xcce3ce87531002 0x19ac11a815f0d8d) (w 0x1d4c40087c9028a 0x1ffc3328333067e 0xc0417e870d099e 0x1e74191826d05fe)) (q (w 0x4844c189310e5a 0x155440787b5006e 0x4860a980378e5a 0x1e743da83231a96) (w 0x19940ab87fe828b 0x51601b814502bf 0x57c136c3231379 0x351a199c6eb0566))) (q (q (w 0x16e42e1880d02ae 0x260e2aa880f0c6e 0x27624cec583100d 0x2441118ac98326) (w 0x1bac159899d0fda 0x1bac15989831016 0x4840a282fb0666 0x1ed43ce803702be)) (w 0x667 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(18,10603716638),(26,95663820357678),(27,7896044233145682477142),(30,4612231017210057261081),(39,96768768655499),(44,797222905616375946),(45,39216363952735839507381492535377657994),(47,1067447680156934282),(76,52593586324489687966351406),(88,9335137990316754706608),(112,517965640100405270),(120,623996742093045888653330841768),(121,7932973744041330139274),(128,963870386017198219),(132,14564114495),(144,64684394357929430786187350),(158,40047658777892803753182232650021847132),(162,64684394357929430785638460),(175,963857741968842838),(182,10847144907794660253719),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,1859767),(190,11695686131284848214050),(191,873791246241448070),(192,873793445264703622),(193,873797843311214726),(200,107214464712872),(205,10846928735012546469894),(206,807167736690852362737047683144),(213,819754099772031030),(214,69520097649902595933044903),(215,824258249289425030),(216,1035927981128999046),(229,594258976039088327015111786526),(231,2170465435547780508135207559380998),(234,614088687310567357556127072342),(236,2028392006581302911773276692037642),(237,2150183021712667094620374800023562),(242,102266259734699),(243,95669055742090),(244,102266125508746),(245,12483256435),(248,508960090381344785),(254,1085481323207401670),(279,8265082711149895884847),(280,113812541005919),(292,131953275027600),(293,4501528034769663123511),(296,16616688732438838669006218255830958086),(298,136353267253343),(302,11289668611578937106450),(303,11289920815357093109778),(309,1099011912359174291),(310,97315369476152),(311,1089971177462849682),(312,616566985757479882396976824496),(316,13761568335255637671942),(323,9335174030106943537182),(324,75264561540101164989128888),(327,302085781556268763423925592090),(336,12416393279),(355,72846340947976033335263408),(359,136351858475181),(360,14429921343),(361,52230560800785),(365,73450139567793172730527803),(367,284759458443721495151372623899),(369,549472143847866394),(370,103908010033200),(388,15089999657227509891106),(389,71636012991137276994363562),(405,1139547610761887925),(406,3959676942),(409,544758301679925250386400501846),(424,133055269994707),(426,14499591248083033849922),(438,16617114724944771795730637837180223498),(442,563008782595252253),(445,194620672491619),(454,963883583378350214),(455,1035941177416278150),(456,69521130771167260737863874),(457,1035945575865442438),(472,247613398214211335395356065798),(475,68723637944349),(477,13826097355),(478,13691871370),(484,111611974123661),(505,4722803383716452884553),(513,73449401725068866288173190),(527,72543260834744847966658703),(529,247614305056154502556540813318),(532,8412728726838417309849),(535,136355079839911),(536,117661972979858),(537,133055135768722),(539,6899902026121131114550),(544,1094478076094660755),(546,76473560948480370761515096),(550,1835103),(557,62569327575904597452873782),(579,9187505488733838868674),(588,97315369484344),(589,127008626122806),(591,576514084523597841),(612,8412728729037172129949),(619,138553297805468),(622,62128917250127),(623,436879402505281550),(628,1012661248707267142652369420298),(629,4722915982502626050079),(632,63228093325386),(636,508960090381549585),(641,1022377595532795974),(643,819708464468508697),(644,4243237584543737667631),(645,932341891634348177),(646,1982691),(650,2535581007851665260734022372622370),(652,15906513073),(657,576523981604765755),(659,4464607518428148195369),(660,4058752127206894788655),(677,1117024664621465768),(678,8855486620551492485288),(679,1117020816129196200),(680,1117024664621220008),(682,7896044233145682206806),(689,1139513522210095258),(690,544988885387018265),(691,549502933931933783),(692,13429788193594314162220),(696,1139531665762648237),(697,138554573168844),(698,131957301805228),(699,9298244508218461757648),(711,2535603294400293739227754827317336),(712,9187577559522083152025),(727,549502933931843634),(735,121506236194840),(736,921064870430277027198275321938),(744,1135043461982863577),(745,76473708765689468830515373),(746,1117027414004367540),(747,1013427025824710702),(770,842274847291981996),(788,563012083009708061),(819,14351864145614343323654),(820,8486466158039661658246),(821,14315123789751604543522),(822,14942159955973921529862),(823,15089733908562725388294),(824,596757225045801650684908077250),(825,14564319433),(827,3186967),(828,14499591230488700059682),(829,1139544862318362829),(830,3187043),(831,3187015),(832,12215107647),(835,8892393620597372199057),(836,75264524651118265860980930),(837,3219763),(838,11326598117525976858630),(839,16617053857906804222975521130776256530),(840,932356185352691847),(841,80273610948675),(842,2028448957264014187361744988487686),(843,4612235524110098858013),(844,80273610948709),(845,15052993570294320398402),(846,711649014735487006),(847,2068998919981883390543564107759622),(848,517964540521439261),(850,1035908187906162790),(851,1089951383434608754),(853,1080944184179867760),(854,6309335972843594014818),(855,702641815480746012),(856,1116972981198831736),(857,80273610948714),(861,436897547668676625),(878,684627416971264024),(896,1884387),(900,68723436617776),(911,100065155334207),(912,16913268865),(927,7895990143215137570841),(928,783706608773414958),(930,819735405792378934),(931,1085491220020134095),(934,47832447049754),(935,50582501416991),(936,927821796849270862),(938,963869287847886934),(940,1085481323139809415),(942,8389402712),(943,396364600662482975),(945,7637794320262058107023),(947,8597119600884155211944),(949,563010433070907423),(951,8301953677456122576942),(953,1139544312226742453),(954,1135006073687965820),(962,9335151512112900833489),(984,837749804301860922),(988,614090803521236669991085342766),(1003,481941790816600143),(1065,95667176218673),(1066,126457662546031),(1067,60480119693379),(1068,60480119693347),(1069,1026942225639678146),(1070,113813010628689),(1071,113813011112078),(1072,131956831797359),(1073,576494840922365969),(1074,9150621011629736509529),(1075,436896996570619935),(1076,3959676950),(1077,9150422816960100966422),(1078,576522878871601169),(1079,1008908577555079195),(1080,76473745654662473696542925),(1081,12215238719),(1082,68724979916829),(1083,51679127060494),(1084,4722915984153504366654),(1085,66524144877606),(1086,7932816107608877383704),(1087,1026940026280878283),(1088,68916778559838786648817806),(1089,12214820918),(1090,33249260347934903160397866),(1091,941322697374941272),(1092,576522878871601199),(1093,1080949679992873053),(1094,1080949679992578107),(1095,114363101986887),(1096,508960090515767313),(1097,12483739711),(1098,131956831281259),(1099,4722915980854969483326),(1100,932332543839166510),(1101,63227824889926),(1102,1139542659738050741),(1103,569507428254630343912859230222),(1104,12483674175),(1105,594267438372170602137740836889),(1106,7637848342013284106256),(1107,8965991420966902775942),(1108,968374535870169230),(1109,102266461053066),(1110,85217990074399),(1111,74961997935707891241967775),(1112,4612231016111619637304),(1113,596757225119620152176533700742),(1114,623996742093014362358575358152),(1115,139104596893867),(1116,1085497268139466959),(1117,70372771102751),(1118,1139513522008596634),(1119,963850593868234838),(1120,102816753819818),(1121,76168193357941247314985006),(1122,109413622153383),(1123,70372771192880),(1124,123155906568222),(1125,136354944974934),(1126,138550948356154),(1127,123157785616442),(1128,76473561164692741804105885),(1129,138552827412575),(1130,1134987379708313724),(1131,1008886590141939808),(1132,113261912383542),(1133,1040449725382910154),(1134,9335079445721964413122),(1135,62128782770193),(1136,8053899350),(1137,8264857495984155508782),(1138,8412728724089973891266),(1139,72846193301957052991029393),(1140,117659958763574),(1141,15369683039),(1142,9150593984535890436142),(1143,3800308533151081553942),(1144,16980418780),(1145,1117010361103884343),(1146,1117010367546572857),(1147,9150593984536427307062),(1148,569517102945257209550647640198),(1149,1117015865104793657),(1150,932341891634380959),(1151,563016481593065532),(1152,14315123807345938333762),(1153,16980418748),(1154,7490202348875288789131),(1155,9150422813659485626426),(1156,716150965162065966),(1157,788217356300238987),(1158,842269348257251467),(1159,824246153117778006),(1160,544987785405521937),(1161,123157516910655),(1162,932341340804694166),(1163,68010231755542662560481310),(1164,136350046101534),(1165,4501523519625499435034),(1166,136353804197974),(1167,9335137992517120303182),(1168,783709904019308590),(1169,16644833409),(1170,6510280733),(1171,623996742093014362358575366344),(1172,846779546028163211),(1173,1035945575462789254),(1174,1523835),(1175,131956831969391),(1176,14362591327),(1177,131951999442974),(1178,1040432130981970062),(1179,1035941174596984862),(1180,1089997560506671187),(1181,113260301770782),(1182,138548934582331),(1183,563013182722654270),(1184,1089973374874959933),(1185,842269348726947979),(1186,1135002774078464046),(1187,138548934950973),(1188,11678236735),(1189,136350046027871),(1190,98967590600810),(1191,1008869545362612320),(1192,1008892084880662555),(1193,842269899086766219),(1194,932347939015483531),(1195,74962293209726508034556072),(1196,16107036775),(1197,132505715417264),(1198,16107552879),(1199,83568655515672),(1200,123152752181295),(1201,123156980162656),(1202,138553498763357),(1203,68725986902042),(1204,563016481593032760),(1205,1040445877024571527),(1206,66524614721592),(1207,4243030393119402549274),(1208,4722911482202070384665),(1209,4722911482202137485337),(1210,4280162597888548659250),(1211,8892357580805304344770),(1212,9298244482376448442537),(1213,102265051635847),(1214,833263249520951440),(1215,118761685803158),(1216,4612231017211802509404),(1217,22199009490247873153967151923432400286731333189688),(1218,87421510336535),(1219,131949046661206),(1220,138554371571884),(1221,7651246166),(1222,127007955238998),(1223,4464621029226829250616),(1224,102816753819802),(1225,1080977166776803345),(1226,136346555850807),(1227,131953073455153),(1228,9298275992726473170974),(1229,927821796849270879),(1231,7489927593561005318242),(1232,1103452285570973752),(1233,16711041110),(1234,136355750281302),(1235,8053997654),(1236,7651115062),(1237,806178421851078678),(1238,8486322025257252348046),(1239,563012083009683485),(1240,936862532081139847),(1241,279253416017076246),(1242,544965794837291033),(1243,837765749099577482),(1244,97315369500732),(1245,103912439267384),(1246,97315369500728),(1247,391843957598208031),(1248,136349642858551),(1249,36876480744837932821069866),(1250,9150422825756194070571),(1251,481936842544504902),(1252,932336942758183047),(1253,68727597850653),(1254,33249260347934903160397838),(1255,576527276918104112),(1256,433329189410821919893883805794),(1257,96216797241383),(1258,846779546028318867),(1259,576494841123766301),(1260,517946396499173414),(1261,4612231017211802476632),(1262,123153356161078),(1263,16710811702),(1264,136352528539703),(1265,36876702128283715625492562),(1266,65977879126102),(1267,1040449725315760270),(1268,436897548205604886),(1269,4243030392569445408790),(1270,139104060407989),(1271,1139531663749259406),(1272,103915594293390),(1273,96218677321870),(1274,6510313560),(1275,837765749099683982),(1276,8744306190573187645514),(1277,4722911482203815600184),(1278,1085497268072218825),(1279,1044962122311188519),(1280,8265073677566389452943),(1281,1026942225639629000),(1282,936862535503962271),(1283,1085485721589465289),(1284,74962293209726508034818248),(1285,8744306190573187448874),(1286,8412728726839155589314),(1287,9187505493132019597506),(1288,136351858401432),(1289,563003286044213277),(1290,15369617503),(1291,932356186829086879),(1292,1085491219147604166),(1293,896316391606640786),(1294,8892357587952331268290),(1295,113261912252470),(1296,113259898986520),(1297,14362984543),(1298,1094477526070542490),(1299,9150548930945954291766),(1300,8486466091509342396455),(1301,64683287283020095793094706),(1302,117659421892654),(1303,117657945497624),(1304,1116992766971658265),(1305,131955757547615),(1306,562982392370028570),(1307,70372703993885),(1308,8254881848),(1309,6715398548333900587023),(1310,576514084926259229),(1311,391847254522282009),(1312,1049465169229701263),(1313,1026919683100868776),(1314,1121528813870252208),(1315,576521232624369726),(1316,481935742965375005),(1317,4501501008774590750762),(1318,134702725243050),(1319,355818457503318033),(1320,423370802646458390),(1321,4464621029226963206169),(1322,70377133580376),(1323,114363102093451),(1324,576527279736946713),(1325,9335169527061367455956),(1326,33249039131134402605752334),(1327,3468343704314898989073),(1328,4501487490828480430159),(1329,576514084926324765),(1330,1085489020191482032),(1331,1139544862250991788),(1332,1008908581582118970),(1333,1117024664621293736),(1334,52593586392043681974181934),(1335,36573806464478319221088278),(1336,4722929486155689426973),(1337,36876480744838482845556810),(1338,6973711528656550731822),(1339,8707709979582653710365),(1340,544997684231815238),(1341,932332544376094859),(1342,68915929865476964667949194),(1343,423388948011114525),(1344,576529479162904638),(1345,576527829425578046),(1346,1139544862251253964),(1347,96768768655375),(1348,74961296806245824178077742),(1349,95669055742107),(1350,4464621025928226742289),(1351,9150670557827942441133),(1352,95669055742095),(1353,563017027590438943),(1354,114363102478471),(1355,4722911482202070376473),(1356,7637861861061993545863),(1357,1085491219147604103),(1358,76168746805287355414937646),(1359,1121520017039089872),(1360,576514084456497177),(1361,770182610516664346),(1362,517970587902730319),(1363,130307229155533),(1364,842270998531358858),(1365,1040428282691272873),(1366,6936795486776598118429),(1367,1139547611231781084),(1368,3468267139272943026201),(1369,549486988798541850),(1370,544999334170386520),(1371,927840490828922958),(1372,1139544861982859477),(1373,1139544312227045589),(1374,1121528814205984976),(1375,4612235519711716819006),(1376,66524614721561),(1377,4722884457307113766974),(1378,70372435558425),(1379,8389091376),(1380,752164363649351735),(1381,481930245407498266),(1382,47832447049757),(1383,626472622171585122908373622984),(1384,70375925473342),(1385,6715330968503584210960),(1386,103366642786331),(1387,1040449725382910156),(1388,114363102494918),(1389,1135039612819472588),(1390,626472924366137526820678467778),(1391,113261375381550),(1392,846779546229530781),(1393,7583760431),(1394,4929140579312767979750745491980422),(1395,8892393607397863047224),(1396,6457126115808912064572),(1397,53332220043293),(1398,103366643761299),(1399,391847254522306585),(1400,616566985867709923647397003323),(1401,47832447049742),(1402,626470506182420868841535291536),(1403,68917073725758914401157277),(1404,4501528034771005661266),(1405,4243233079294843084879),(1406,3800452661534907310087),(1407,517965640368799818),(1408,113813011087375),(1409,69521130771167260804972683),(1410,69521130771167260872106184),(1411,69521130771167260872081602),(1412,74959009283906837427200087),(1413,4722884457306241089595),(1414,6752292044734167334958),(1415,1139544860908806301),(1416,7158129430352400441490),(1417,851283146058317978),(1418,544997683694346257),(1419,9335151500560981016632),(1420,391847254522273806),(1421,123706736353343),(1422,97315369484347),(1423,1085497266528559277),(1424,36876480744838482845556815),(1425,102816485294234),(1426,9335079443521531822237),(1427,9335169527061367455961),(1428,4501487490828480405530),(1429,132506990485703),(1430,132506990485680),(1431,833262149740863630),(1432,136355885252787),(1433,1089975025887764626),(1434,8929066404872709161106),(1435,846779545692643467),(1436,9335169527061703000269),(1437,76471531802160004332847150),(1438,495454788252196878),(1439,8855220860889174884408),(1440,563003286044147741),(1441,9187505488733100589209),(1442,1139547609687875765),(1443,8929070911221921120426),(1444,1139544862049927341),(1445,1117015867252736089),(1446,1139544862318100653),(1447,34086941048846),(1448,8929066404873044705419),(1449,8486479672687237652682),(1450,76473561164708136510693570),(1451,119309226336310),(1452,824254950485901447),(1453,4722884455657577889854),(1454,8486515703133926711498),(1455,549492486356312090),(1456,1067467474789294278),(1457,936862535503929483),(1458,69521130793685808966099144),(1459,1008927826257715356),(1460,1085495067505434827),(1461,34086941073422),(1462,76473265980768111952462018),(1463,1121528814205870288),(1464,47832715681823),(1465,968388282987151561),(1466,1135039612819472587),(1467,1094477525197996179),(1468,436900846404853789),(1469,1040445326933483655),(1470,927841586246377526),(1471,1049465718582927530),(1472,1139540462862295197),(1473,8892380109248801398926),(1474,119311374639250),(1475,1085463729074946190),(1476,7933036814229268979851),(1477,8486322025257252274310),(1478,1139544860908757171),(1479,1040440927074992270),(1480,1085463728604979342),(1481,7158183480145401471146),(1482,936862535235526815),(1483,932356736584630410),(1484,8744306190573187645482),(1485,932353986262196362),(1486,463043377573851748147948961866),(1487,4612231017211601076286),(1488,614092012926626614334463590578),(1489,576494841190866969),(1490,427874403884441625),(1491,1135011021960126620),(1492,873796744135131270),(1493,69520097636387947350704262),(1494,16616688737389691836617105506075492358),(1495,549497984988602410),(1496,752135226322731030),(1497,7158124910807975280774),(1498,113812541137055),(1499,1135044011469701289),(1500,62265952296756033513513011),(1501,549472143847800858),(1502,15435948079),(1503,74961296842296063217352752),(1504,15369633904),(1505,4501487472134567903279),(1506,716156463526002742),(1507,563016478036000797),(1508,1135039611141693582),(1509,596756620066319953411897024646),(1510,1040445877024710791),(1511,626467483757213892971438072002),(1512,14832722058),(1513,4280162597888548659282),(1514,1049465171377447046),(1515,1035947225669755014),(1516,68725852536861),(1517,1121528814205796553),(1518,824239005419749462),(1519,8855274911783164182555),(1520,8855148785700199391258),(1521,138554572284028),(1522,102266863288378),(1523,100616991817774),(1524,95665162469422),(1525,8929251051358054056050),(1526,8412526042313250930856),(1527,463042471359269038271310643263),(1528,7490224873471770607772),(1529,4501523521274766876698),(1530,7158183480145401471149),(1531,810742502202261534),(1532,68727060914205),(1533,9335169527061367193780),(1534,846779546699489450),(1535,968383331963191431),(1536,1135039612819210412),(1537,851276548451590279),(1538,842260551761551502),(1539,846779546565034131),(1540,102266259095598),(1541,4722803383716721319953),(1542,8264857502583775559738),(1543,101716571013289),(1544,3948067150369521131534),(1545,4243188033950035714074),(1546,76473487157030168680571050),(1547,121510397894802),(1548,9298248963432396005392),(1549,9335169526511208620205),(1550,788217356300238983),(1551,842269349196808334),(1552,544999332492337208),(1553,963870387493060671),(1554,1139547611231781052),(1555,9187325328253854843050),(1556,8486321992267675230262),(1557,69520097334598938997153850),(1558,1139513522210095274),(1559,833262699832221838),(1560,126456051843135),(1561,819754099772031039),(1562,138550679928895),(1563,100065222320144),(1564,9003105606939358675090),(1565,1040428282691043463),(1566,96768768532615),(1567,8892141388779454971934),(1568,76473265980763713637466300),(1569,1085497268139139241),(1570,6862981525173181964454),(1571,62126568177712),(1572,1121528814205984944),(1573,3947882487940049616922),(1574,1139547610761617589),(1575,549499634189058110),(1576,2821383228899276531302032309817313008775667870),(1577,8929233021562488823895),(1578,72846193360509896266252482),(1579,73148498552842553901383738),(1581,127004197142558),(1582,128104850071694),(1583,113812943519882),(1584,4612235524109763330110),(1585,6899884020519520125071),(1586,56524034363536646295732371),(1587,842269899086880907),(1589,52896666536813259746492494),(1590,58639839069350577686372486),(1591,117659958689855),(1593,76473598022154291630325941),(1594,1121528814205788361),(1595,63227824889878),(1596,563017031415988284),(1597,549489737913221194),(1598,70375254491216),(1599,495422350444281870),(1600,58829241442318),(1601,563012083009699902),(1602,544988887534731344),(1603,8892393607397393285176),(1604,70375254491224),(1605,131957301805227),(1606,13691871387),(1607,596757225045819665082477830289),(1608,563017031415988253),(1609,4501523521274431103005),(1610,128106460790951),(1611,1067455378080784550),(1612,481935742965604383),(1613,16175112368),(1614,9298194954321929101383),(1615,4243215040154167599151),(1616,69521130766659259036942470),(1617,569517103240364572985693126790),(1618,69521130766643865874161798),(1619,914297800404647962),(1620,62871780211585455974137882),(1621,7158129430351393734795),(1622,74958714018885524687282239),(1623,58639654547857848767987850),(1624,8265069165717538734161),(1625,549502382296875034),(1626,517961790869987354),(1627,7637740263321761865758),(1628,936862533691826311),(1629,963853886832238615),(1630,4624869764775942602002249773301894),(1631,6789226075725204021383),(1632,1116991675178483832),(1633,824246153319178382),(1634,8929233055646141317142),(1635,896269658066968598),(1636,9298249001915302977622),(1637,61360143506397979670143118),(1638,1035945026109628550),(1640,6789226075725204103318),(1641,846779546229465235),(1642,563016481592803357),(1643,1139543211641372845),(1644,100616991588398),(1645,100616991866926),(1646,76171477310752275358351477),(1647,711654513434509447),(1648,8412557571359201657000),(1649,8929151952371149840465),(1650,4501523526773063172146),(1651,9298249016208954138736),(1652,517962341498150937),(1653,6899906541816393212043),(1654,544988887534764112),(1655,8264843986837359870045),(1656,614085967227338116650052075612),(1657,1008905284121591904),(1658,86866720808990),(1659,6862981525173181931655),(1660,13825720415),(1661,963870386016215063),(1662,544998782669103126),(1663,564555065922452710034360025104),(1664,1035926881885814886),(1665,1085495067438088337),(1666,3210012722792375828511),(1667,98414411309094),(1668,134705208270977),(1669,423364205576634385),(1670,1294399),(1671,576527829895462971),(1672,1008876693463351358),(1673,69517293334923592744951822),(1674,13825335343),(1675,16644964481),(1676,9187406391946964574286),(1677,3800452665383265624078),(1679,792729753027199111),(1680,11879292987),(1681,9597050911),(1682,846779546430816403),(1683,64684431138816591129526358),(1684,932341891634380939),(1685,963137300016918435382201303046),(1686,70372771192888),(1687,8389091384),(1688,76171514199765414411894955),(1689,8892294512816187367510),(1690,68726859481147),(1691,133605024907350),(1692,1008876693463351355),(1694,68723637977144),(1695,4501501009324950700111),(1696,1094492369409720377),(1697,7895855035226115416143),(1698,68727597391927),(1700,963137299869344482792256454666),(1703,73450139567777776748970044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577934,get4 s2577934 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577934 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186419181571a21 0x316630c8d38933b 0x260c40583331339 0x1e7409086eb0566) (w 0x51417d803702be 0x89c51b41218f6a 0x56c3ff81458cca 0x48438687b5006e)) (q (w 0xcce191896e82bf 0x25be37582b3066d 0x1e74191822702be 0x1ed4090870d0602) (w 0x231e11b88c682bf 0x33dc18f81870361 0xb6a4c1c201192e 0x28aa16dc7b50242))) (q (q (w 0xb6c405861904ae 0x48438683010f3a 0x17f42cf42db8f6a 0x260c319499d8c5a) (w 0x31524c1c5db133a 0x260c31b85c90bfe 0x198c3ff880d1012 0x1f2c40186650cbe)) (q (w 0x57c0908555101e 0x57401b412185b6 0x113427a87fe82bf 0x168459683ef11ba) (w 0xb6e25787cb1006 0x268c470861910f1 0x182a4c1c5ef0646 0x2d2c2a185db035a)))) (q (q (q (w 0x18ac2b68c9709e6 0x2c94257895b165a 0x1ffc22688030f96 0x1bac159826d099e) (w 0xdc090879d02a6 0x6b63da8555101e 0x9b63ff844d19e1 0x268c470857b18b1)) (q (w 0x6b4404826d0bde 0x203c3da84cf02a6 0x48425780370aaa 0x6b451b870c835b) (w 0x34b2136c2270f6a 0x6b4386899d8602 0x4f24d1c8f50f6a 0xb6c2b68c9719ee))) (q (q (w 0x203c4c188090bb6 0x1ed409084af0aaa 0x1ffc22689a304da 0x9c44638808827b) (w 0x1c3418087cb1006 0x2374263815f0d8e 0x6b413689a3027a 0x203c3da87cb1006)) (q (w 0x25ba09ec1210aaa 0x9c40ad8301044e 0x133c46e84c70e1a 0x198c3ff880d1012) (w 0x200c09e86650cbe 0x1e743da83230f96 0x48401b8555101e 0x48632d89fa806f))))) (q (q (q (q (w 0x2bc209ec5890ca1 0x16244048805096a 0x494147415f8afe 0x184c3ce83230676) (w 0x203c39683030cb2 0x34f20d6c9310f6a 0x1ed4191880f0606 0x57c3c0426d91ea)) (q (w 0x11343ff826d1a6a 0x57e40780370f6a 0x9b6116815d0d8d 0xa3e159815b0dd5) (w 0x1e74136880f0e12 0xdc3c081ad02be 0x162469b415f8f6a 0xb6e19182e0835b))) (q (q (w 0x352208ec11d1a55 0x17244bb40d781ae 0x15562c2880685c3 0xdc3c083230ca2) (w 0x1ed43ff8665089a 0x1c260cc887a8aff 0x15fe3da861f0afd 0x18da128c01d04a1)) (q (w 0xfc12848c78b8a 0x201c0e98c4b0426 0x21ec14b822b0452 0x1d4c40087c90672) (w 0x6642c4865f0646 0x10c11582508453 0x15741068213052e 0x18e42b088070646)))) (q (q (q (w 0x1d4c40087c905b2 0xbfc17d81990b12 0x8a4180870d099e 0x2632106c19910f6) (w 0x23d4106880504ae 0x1e040af857f101a 0x84e3da879d006e 0x1e041098bc3100d)) (q (w 0x202a114c7b5006e 0x19f41bd85e10b5a 0x200443d81950cd6 0x18dc2dc88050ea6) (w 0x24c20cac4cf041a 0x133c31c420d82ae 0x94667d872c8457 0x6542c2820d1a1d))) (q (q (w 0xc0417e870d0426 0x197c11482fb05fe 0x1e043ce87b511ea 0x20342bf815f006e) (w 0x656230850082bf 0x8362db80b51871 0xc8c17381d3100d 0x8a620685a28427)) (q (w 0x95c39681250425 0x1ed42ec880b0f3a 0x57e0af80370f02 0xc04109c1570e19) (w 0x9b4191833685b3 0x57c14782d90f02 0x15fc01b879d0f6a 0x11ea01bc7b50c3e)))))) (q (q (q (q (q (w 0x1a220afc3550d46 0x9b62d085a30ade 0x201a147c41511cd 0x17a41aac8050b02) (w 0xa0c31a437b806e 0xc8c5ad4415850a 0xdec58589a888f7 0x113414687b50646)) (q (w 0xdee01b87ff0cca 0x15be2d08b2d1881 0x343a073c0e7117d 0x10642d1457f8c3a) (w 0xc8c43c45ad8a7e 0x1a260ad89308cfb 0x2012351c5df006d 0x1ed419185e9112e))) (q (q (w 0x203432f8807006e 0x17943da880b0c32 0x151c1b44897806e 0x1a8e351889691cf) (w 0x1bac15e82d90675 0x1ed419189310d12 0x1a8c406864106f6 0xdee4cf8b5285b3)) (q (w 0xb6601b85df05b1 0x1a2638c85bb0e39 0x1a8e44a89591069 0x1fe244ac2b50675) (w 0x1c1244bc8410b06 0x1a3412f496f856a 0x1a3625a885084bf 0x260e18883150355)))) (q (q (q (w 0x273a4c6c1dd1801 0x78c59b499f845a 0x27ee0658c769347 0x340a515c96509e5) (w 0x7dc1904af18a82 0x210a585c2f305f2 0x23c1114b2d96b6 0x16be2dd85ae966f)) (q (w 0x2f0e1a2834908a9 0x64c10482230069 0x97a104c22700c2 0x30ea053c171014e) (w 0x8d419f425f811e 0xc3a61dc2b11873 0x2244f9417d82fa 0x12d43088626861f))) (q (q (w 0x3166186870a9897 0x3122634c74d0f5d 0x213a624c20103f6 0x119c1f94c718c2e) (w 0x333e047822487e7 0x33de2c185790fed 0x264c36283f50da1 0x264e3088c7087eb)) (q (w 0x31c62c585890fe5 0x13cc20084691091 0x13140f84d0389ea 0x151412285a283e3) (w 0x28c43704d118822 0x35436d4a319382 0x1bd268ec44919f6 0x1b7a695c6e90b06))))) (q (q (q (q (w 0x67c1114d2d864e 0x4453e4d35847a 0x112c2544a7d8322 0x5400881349a6f) (w 0x185c30d88409a73 0x34f63a6879e9a77 0x2c941b4856b0c71 0xc5c1898cf29a8f)) (q (w 0x27362c489cc9a93 0x1c6a6a5c2b5137d 0x12dc6444d4d959a 0xad44444d518e2a) (w 0x13cc69b81429113 0x354e30d88149a6f 0x1fd25f5c82d17d5 0xc5c66b4d558c36))) (q (q (w 0x1b5415a86be9aaf 0xcf419d822d1ab3 0x35763a687a89ab7 0x1d026afc3270f05) (w 0x12d44254d61864e 0x359625a86d69ac7 0x212a6b3c4b50e79 0x1c5a6b4c717061a)) (q (w 0x199c3544d6b822a 0x290c53e82f88d53 0x35be306880a9adb 0x35c639188950e75) (w 0x34da6b9c6650ffd 0x14a26bac1250c3e 0xccc40c4d7786e6 0x316e62d87329af3)))) (q (q (q (w 0xb8a66bc31d19ad 0x17d26bdc3010236 0x31fa289c5170a26 0xca432845f5839a) (w 0x35f60308b6a98ff 0x35fe3328329067d 0x12cc27a83c10955 0x349e0978d268783)) (q (w 0x337a6c0c9930ca1 0x33842b14cdf800e 0x5467f4d838022 0x131438c4cff8016) (w 0x361e09287949b0b 0x22224e2c9c51085 0x22b417948898cbe 0x9161228af0915b))) (q (q (w 0x1e9a384c7090e65 0x186c4224af195a2 0x11a42fd4d898c22 0x20fa6c5c665056a) (w 0x5c3524d8d8c36 0xc443aa4d8f8026 0x25be4b7871a9b23 0x364e3cd82b50ff5)) (q (w 0x36560d582b51981 0x4400580150d5d 0x2c00a86aa9b2f 0x8046004d998022) (w 0x12d44224d9b8b3e 0x367e2b58abc9b3b 0x186c09183b90959 0x368e1d789669b43))))))) (q (q (q (q (q (q (w 0x36964058615100d 0x1d7e23483730ebd 0x369e3e1861d1085 0x36a639a861d0e49) (w 0x20d26d5c61b1085 0x18743d34dad8c36 0x187c466461d8f2a 0x1864309884e919b)) (q (w 0x1f1430687c09b5f 0x101c2d04daf9b5e 0x36ce3a6872e9b63 0x36d630b861f0f81) (w 0x2ca26ccc8291b31 0x1b2c67f4b298c36 0x35944488d6299ff 0x36de23586f29ac7))) (q (q (w 0x213a52aca551079 0x2e7c4234d859b0a 0x2ef43284db99096 0x1f0c45187ba9b77) (w 0x279c1a788809147 0x150460049e7870e 0x236c5b085a09b7b 0x18343ba4387870e)) (q (w 0x365e3888d9696c3 0x2fea6dfc8611b01 0x11ac4044dc18bbe 0x11ac3da4dc38dee) (w 0x131447f4dc58dc6 0x235435786b11b8f 0x228c3714dc98d4e 0x1a9c070890e9147)))) (q (q (q (w 0x32326e5c0f70196 0x80c02f4c8d878a 0x80e0488cb680bf 0x347243ec0ef10f9) (w 0xc8c1734cb7851a 0x139e2738d1a85cf 0x271a44ec2831139 0x56c22649c789c6)) (q (w 0x2de626c8b789a37 0x2eba68ec4e51b41 0x2bc6694baf8c36 0x2ac61988ab099a7) (w 0x218a6d0c3251745 0xc9461d4863864e 0x255e64d89569877 0x7622e9c18b0ba5))) (q (q (w 0x4c463241d982de 0x92e30b824a98cb 0x267a138c35f04e1 0xcbc4e6499f864e) (w 0x35de2c38d76939b 0x22ca444c32f1111 0x19742fc48b39936 0x227e191889e9b9b)) (q (w 0x273a689c4e11a25 0x6341364dcf864a 0x136e26d8d0284db 0x3392070c4d901c1) (w 0x946b844d98c2a 0x2afe3068abe9a07 0x27aa682c3311a09 0x195c62549eb8646))))) (q (q (q (q (w 0x2ca62718b289897 0x267a138c35704e1 0x19142c743578cbe 0x227e5de889e8b1f) (w 0x5da4cfc65f1b9d 0x1f226b8c0fb01ee 0x1f8e1a287e31136 0x1a9a678c0ed19e1)) (q (w 0x13b467788bf17e6 0x2d7a6e7c133021e 0x2a943f74dd18236 0x169629b85a49ba7) (w 0x1ed26eac5e910c1 0xc1466a4907920e 0x375e25f8706860b 0x6be13e81af0555))) (q (q (w 0x1f226eccdb50ca1 0x11bc37a4bc39786 0x46c3894ddb900e 0x306427c8ce69bbb) (w 0x1eda27ccd631842 0xc8c3df86c11122 0x358e2bd8a549843 0x1ed63da84690f6d)) (q (w 0x1fda6efc3231842 0x215642a88370b0e 0x1bca6f0c46918ed 0x20e26f1c80508de) (w 0x20f26f2c8410b02 0x255a6f3c8450b02 0x12bc4c040f181e2 0x20ec33e87c29303)))) (q (q (q (w 0x203a6f4c8490cfb 0x1eea40ec81d08d2 0x1c526f5c7bd0b02 0x1b3a6f6c7130b02) (w 0x343c3dd4def80d6 0x37ce10b83e89be3 0x1b8c3db8a8d0d81 0x163e25a858e951b)) (q (w 0x37d63688d6b149d 0x30226fbcdbb0069 0x160c3f94dbb9b76 0x37ee55287f69bf3) (w 0x33ca622cc45043d 0x37f63aa8cc108d2 0x205a6ffc6190f7d 0x3806424880908d2))) (q (q (w 0x1f0a701c6190f85 0x77453e47b58f6a 0x1f0c54687be9c0b 0x1eec4ed87c0951b) (w 0x1b72703c7c50f7e 0xaf43dc4e09857a 0x36fc69684ed064e 0xa8c18a82ee8f73)) (q (w 0x319c4f98225049a 0x5ac099808503c6 0x3824042813302a2 0x1ee42768b4b09f2) (w 0x36fe448801889f3 0x13b45a581551455 0x373e0958dce9457 0x13e66868a2b09f1)))))) (q (q (q (q (q (w 0x99c07b8c650555 0x30644488ce69457 0xab40a8807f1b9a 0x13e451580f70262) (w 0x13b45a58329004a 0x1a8c6c044f98f72 0x55438344f989f2 0x1f14546802514e2)) (q (w 0x13b45a583230652 0xc0c62547b989f2 0x358c448c84b19ce 0x2d2c3dc8e070ca2) (w 0x179427c8daf09da 0x7c43c644f98bd6 0xc9c35e87030f26 0x7c64a4815902a6))) (q (q (w 0x1a9c35289db11a9 0xa840768a2b121a 0x1aaa35ec1f11a1a 0x3b43dcca2b121a) (w 0x276e1508329004a 0x7c627c81f10d7a 0x13b42f5832711d9 0x29c6193878c8d7b)) (q (w 0x3b4515890d17b9 0x11a435e8329004a 0x7c627c82a103e2 0x264e6b189930ca2) (w 0x7c44c986a31b71 0x26a4306881c9327 0x17ac4024a8d8bd6 0xa345464c4b8af6)))) (q (q (q (w 0x2a346258650951b 0x3802546c4ed08d2 0x7c44c98a8d0bd6 0x377a0f8c5e509da) (w 0xca401281590bd6 0x163c41c499389da 0x36bc328857b107a 0x224427c81f11326)) (q (w 0xb6227cc1f11c0e 0x13e4448c4690bd6 0x34b20f8c5e503e2 0xc9c3c4853914b2) (w 0x2640ac894889f3 0x26635e832709f2 0x13e617a83171b05 0x21417c82a30449))) (q (q (w 0x264e0f1890d0266 0x1a9252ccbb51765 0x1b7636e8e0914a6 0xc64546c07f02d5) (w 0x312e09882f302a2 0x264c36e826701ee 0x5646df46dd89da 0xa840768a2b121a)) (q (w 0x1b7619480250dba 0x3b4515890d117d 0x13b42348b4b0542 0x9436e89938bd6) (w 0x2660f880990652 0xc8c37182bd1145 0x1b740ac8c208dbb 0x264194802509da))))) (q (q (q (q (w 0x13b42f587b48dbb 0x26604c86dd0646 0xa8c0b5823d0439 0x31b417c84f90632) (w 0x4c0f18133010a 0x8f641480f70d56 0x243435582671895 0x1e3401289db047a)) (q (w 0x2643df83270652 0x2660f884ed0646 0x360a0f8c08102a1 0xbe20f0c4f903c2) (w 0x31dc363423d8bea 0x99c0bb44f98da6 0x1fe22fac2f505e6 0x3d407346dd8c2e))) (q (q (w 0x4c409586ae81cf 0x228e53484f281eb 0x34ea04cc0990ca1 0x1a8c04c89db8bca) (w 0x541568cd08133 0x158c17d83170676 0x200c13385f501ce 0x39e45f87cb0dd6)) (q (w 0xcfa534cca70cd1 0x38a2c9c4f70b26 0x50c480801d0cee 0x1c3439683c116d6) (w 0x164c32840e39002 0x19de18c85f48b27 0x19d41f983ff00ed 0x36433780050d36)))) (q (q (q (w 0x348c5344005803a 0x2124193887880ef 0xfce04c883b0f22 0x38433ac5e51099) (w 0x203406580ed1696 0x1cec2f5890d14d3 0x15ec62784ed0652 0xfcc04c88491076)) (q (w 0x1fec03f8cac9843 0xa8448a81511696 0x1cec2f58a2b01ee 0x1ac432884ed0652) (w 0x212441d857b1842 0x2646f483f30132 0x312e04288a887e7 0x19d2627c0f71229))) (q (q (w 0xfcc04c86758c2e 0x2124610867c87e7 0x34dc406467d8132 0x1c6c19484b70bd6) (w 0x43c098812d0e76 0xfcc04c867d0d62 0x1ac21f9c0991bd2 0xfca33ec1310266)) (q (w 0x54204cc0990cea 0xfce276808719e2 0x2d2c3f681591a85 0xfcc67684f308d2) (w 0x21c44743f389da 0x2a941f7870b1136 0x1c3438c8469190a 0x17941f984b70e26)))))))) (q (q (q (q (q (q (q (w 0x1e3c070878087e7 0x1be444d86ea8ceb 0x218c1f582bd06d6 0x19d464284f907de) (w 0x5440a980cb1696 0x13e60aa84ed010e 0xc9c4768a6d0efd 0x3845f5467589da)) (q (w 0x8ec0658ceb0eaa 0x319c0a88057061e 0x2d2c043866909f2 0x2642f283f302a6) (w 0x19d46fb44f989da 0x147420e859c8ceb 0x441b083650a36 0x319c67589f30476))) (q (q (w 0x13e433a81e3010a 0x13b404c83f302aa 0xdac59c8ad887e7 0xfbc2578d671136) (w 0x2a943958c8509e6 0x1ccc396873908d2 0x17ac04c85e507e6 0x13e65f9835487e7)) (q (w 0x37946f684b7022a 0x19d62f283290ca2 0x5c60b881730b61 0x3641b8869b0cde) (w 0x109c63b889b01ba 0x3641cb869482e7 0x20e463b889b01ba 0x144c642813d0ec2)))) (q (q (q (w 0xdc627984b30962 0x18e4375c1cd1731 0x203c282831905ea 0xdc4402880b100e) (w 0x13cc3ae87e3095e 0x1bac5fd4371977a 0x78418c82f5030e 0x7843b5881c83c3)) (q (w 0x200c40588070a0a 0x2ef41b88469100a 0xec2768949006a 0xc644d141e18282) (w 0x11a427984b51bce 0x17940f08c7f06aa 0x2d8a0f0c3f30cea 0x17ac0f0437180ae))) (q (q (w 0x6be4c881ae83c3 0x17d41938a7509e5 0xfce6b080170d7a 0x1a3a33ac4691015) (w 0x16ac2d883970b7a 0x1414213844f0142 0x203c427883d11aa 0x144c25884b31b3a)) (q (w 0x13cc642875d0fc6 0x7841f986508d1f 0x19dc25b87128d7b 0x5c2348a551912) (w 0x1af42c486a5100a 0x7841f980350bd6 0x1abc1868dc887e7 0x5ac1508a2b11aa))))) (q (q (q (q (w 0x946e5815100fe 0x1ff235ec4ed0652 0x5546278d650d76 0x1af427984b511aa) (w 0x944c98329004a 0xa8454646bb8652 0x33bc07b8a2b02a2 0x1a9235ec4ed09e6)) (q (w 0x2ed43f287c7154a 0x1af433b80170f96 0x78435d8329004a 0x264c68646bb87e6) (w 0x1aee2f583f30d76 0x1a3c23483550ca1 0x1a942c086b28d1f 0x2b6415688f88d7b))) (q (q (w 0x1c2c19d823f033e 0x2a9417d8d9707de 0x1c4c2fa8563190a 0x5c133870d0e32) (w 0x12bc67784b71672 0x1a3c60d84ed09e6 0x26435d828d05ae 0x1112375c3f303c2)) (q (w 0xc641ad82f31662 0x1aec34786eb0cee 0x111614682d703c2 0x1114234847901cd) (w 0x1aec16b828d0d1e 0x22ca073c1e107e6 0x39a0f0c33f044e 0x1142073c5e50bd6)))) (q (q (q (w 0x1ed40a884270196 0x94625808505b2 0xc8c45087c10652 0x39c6dd83f389da) (w 0xde41cb8422888b 0x31dc22984510eda 0x1ce21bccc771072 0xcb2347c73516b6)) (q (w 0x1f043b68005800a 0x13cc25984b102e6 0x1a3e103803b0d1e 0x1ccc3b080050f75) (w 0xde4065890b0d1e 0x12c425987e30a26 0x81c01d84f3190a 0x30e2002c2d908d2))) (q (q (w 0x17ac00242bb8576 0x1622280e707e6 0x37c460488a10279 0x4f60738c09177a) (w 0x121bccacf06d1 0x313c62b40058bca 0xc8c3d88329004a 0x11161e38a0887e7)) (q (w 0x2b641f2835d06ca 0x11a41f986508a27 0x39c002813d05b2 0x1de092807687e7) (w 0x161c3fa8c4f0e6a 0x1af46f5813d0b02 0x39c16c8427000a 0x313c03b87328d1f)))))) (q (q (q (q (q (w 0x1a3c41a85830fe6 0x37ac6f286bd084e 0xb6409e800507e6 0x101c1bc400581ce) (w 0x17ac002407786c6 0x67c10f40058bca 0x276c00240e7847e 0x4f649485f4800b)) (q (w 0x20d2140c2811719 0x35bc40743f39bf2 0x19445318dec8d1f 0x1aee099812f1a1a) (w 0xf042588d1d02e5 0x373c27984270d3a 0x1a6434986a5117e 0x1aec35985eb0d4e))) (q (q (w 0x5ce69d8005021e 0x13e2279cd0d0ca1 0x37946f684b70bd6 0x4c40968d3b09e6) (w 0x5ce002810f02e6 0x12dc0a180a50951 0x1f24386872d01c6 0x4bc071cd0d0bd6)) (q (w 0x43c1468bdd0266 0x11c423c8469000a 0x38a279c17308ea 0xa342798131025a) (w 0x11e42348005021e 0x34ec0b9847508e2 0x13b419188a281c7 0x5ce0718db50ca2)))) (q (q (q (w 0x5ce0b989251bd9 0x13ce227836b0a25 0x13dc213875107de 0x1a9c3528bdd154a) (w 0x26400281730252 0x13e66868dd882e7 0x1fd2349c0e302e6 0xfce1f985810b0e)) (q (w 0x1a4c1f9888714ad 0x38c00281730272 0x1c1a09cc0e31122 0x194419187c11826) (w 0x37b20b9cdb505b2 0x5cc6f28deb1926 0x43c09385eb05b2 0x38c00281391b6a))) (q (q (w 0x1cd2002c0e309f2 0x13ca09cc7330b02 0x37941f98427110e 0x38c44882d9000a) (w 0x19a2002c5eb0132 0x12071c055009a 0x36ac32840058bca 0x20ec3c88589064e)) (q (w 0x29a44854173800a 0x13b435881731896 0xe641d844f3800a 0x12c452e8afd07ba) (w 0x20bc3b884f509ee 0x1441d85870142 0x1fc3fd86d507ee 0x5440308173189e))))) (q (q (q (q (w 0x5ce00284f301ee 0x20ea1ccc3af1385 0x5cc686884d165a 0x11320b9c5e5000a) (w 0xc0c5dd43b182ba 0x69404789b687bb 0x8940e08e0489e7 0x11141de44f98446)) (q (w 0x2c545198a9b081a 0x23ac003844d18be 0x288c04684e1101a 0x56c51785e91262) (w 0x113449883b10d8e 0x1cca1d8c4e10bbe 0x139439e444589ca 0x1a6627287308d27))) (q (q (w 0x1fda35dc4e30fe5 0x17ac1d846eb89c6 0x1dae0488a588763 0x1a723f1c1e305f1) (w 0x139439b469d89ca 0x14602883ea910f 0x1402447c4e50db5 0x228e22688a191ba)) (q (w 0x139439981cb0e71 0x23b627287348397 0x1ce201cc0390759 0x17ac49848f989ca) (w 0xd341a783e49253 0x264e2828a789293 0x1a7600980170d39 0x15c15382f905b1)))) (q (q (q (w 0xec4071866902a2 0x2956494808709c2 0x214c16c82670479 0x313c0308081145a) (w 0x8f6270864b02a2 0x28cc11e813105b1 0x138448783b1117e 0x8f62f5892914aa)) (q (w 0x8f611e85eb1445 0x214e23e848106f1 0x22d645a851b16e9 0x295656d851b124d) (w 0x2966206848310a5 0xdf450483cf14a9 0x2f5c2894a558a26 0x2f544de82c694bb))) (q (q (w 0x131c32786410a26 0x1f2c52e82bd0e8e 0x28bc226840d11d6 0x177c270880d1a36) (w 0x24a6494823d0762 0x2f54495835d15b5 0x10341d885df0a26 0x8f6494823d089a)) (q (w 0xec628d851d0b39 0x10341d88a591145 0x17ac11e4929889a 0xa9e15382f8847b) (w 0x1eca11ec23d1445 0x138c3fe49bd89c6 0x8f62f5823c94bb 0x1c2a531c4e30d89))))))) (q (q (q (q (q (q (w 0x29b61db8a6989c6 0x120c50683cd164d 0x8f62f4823c94eb 0x19042fb85b9162d) (w 0xbac31c4a798c9e 0x8f42728722959f 0x12144b9888e89cb 0x1134320874708c2)) (q (w 0x16ec2728cf91262 0x72a447c8f91296 0x113444785e7032a 0x656349894b1262) (w 0x13920e5c5e71261 0x19042fb84e5856a 0x16ec0e584450a72 0x221c4a588f90d26))) (q (q (w 0x33e42268195081a 0x144a0cac9310bba 0x72e2268a59069a 0x11140e5898f110d) (w 0x140423084e50bce 0x65467c86991262 0x1a720e5c94b089a 0x2a7c0e5469d801a)) (q (w 0x2a120e5c931089a 0x101427286411342 0x179c2228539032a 0x1034443894b1262) (w 0x177467c844d0396 0x32dc12841959262 0x6542f189308397 0x236c1e28ad6832b)))) (q (q (q (w 0x1134206825194aa 0x1a6467c8931032a 0x144c1be88dc888b 0x1134206844509cb) (w 0x1a7434c8cf9032a 0x652222c9310bce 0x132c5b9488f9302 0x1134447869311ba)) (q (w 0x1a6467c8931032a 0x221c27e88ed0d3a 0x252c0ca844d088a 0x19042fb419591f2) (w 0x178c0ca44458a72 0x65649885dd1262 0x1a4e3898bc71079 0xb4c36b8bc70d6d))) (q (q (w 0x6540ae81570c9e 0xb4c36a4699889a 0x11340ca815d0d32 0x193c6b4896c8d33) (w 0x263c226819502ae 0x193c5e38a5c8d3b 0x4c00b899a910f 0x15ac643488f801a)) (q (w 0x237c37548db8c9e 0x95444388db11db 0x574531815714d2 0x121411e8a1f1382) (w 0x28544478a0d032a 0x138c3fa4887889a 0x11340ad8a3091b7 0x29b247cc195047a))))) (q (q (q (q (w 0xad4226864f15ee 0x297412a823d143e 0x2854443888f1146 0x8c40ca48879446) (w 0x56c51883b68463 0x65411e844d0c9e 0x252e46f884a9263 0x20cc3888bf91781)) (q (w 0x24c438d4711904a 0x339c5fc884092e7 0x1c4a344c6890b76 0x31e41868d69088a) (w 0x1b5a222c6470d12 0x9442f384451296 0x28c40ae8157095e 0x8f4226819502b6))) (q (q (w 0x281434c8a9c84a3 0x55c443864f116a 0x11340ca815b1462 0x179c349869d047a) (w 0x28c4128850108c2 0x1134327815702b6 0x178c4438195047a 0x11340ab897284a3)) (q (w 0x9461288851032a 0x65422681570e21 0x4c45d5425184a2 0xe2422c8bb3122a) (w 0x8f40488b951712 0x28c459f8231032a 0x12140ae85e71252 0x113432786411146)))) (q (q (q (w 0x221c1188195047a 0x2c54365445984a2 0x11340ad815d0de2 0x2b5c4948829032a) (w 0x94422c83651062 0x1112128c8870462 0xd9638b884b097e 0x306436b8c910d6d)) (q (w 0x3f422f44458c8e 0x1a260ca838908b3 0x1f2c4518931101d 0x94427088eb0e1a) (w 0x1a4e226819502ae 0x11340ab89310e19 0x1a6612884e1032a 0x295c34ec10102a1))) (q (q (w 0x8f456c83bd07c6 0x10fc58b46cb832a 0x23cc3278d1b093a 0x23ac34c88d311ba) (w 0x8f4474844d0f96 0x9442708641032a 0xb4c56f42518d26 0x266c1c184588d27)) (q (w 0x12041af81950866 0x1fe21c1c44d1446 0xe840f0445989c6 0x7861af864f0c82) (w 0x138c5dc46998012 0x7a42d8823d143e 0x85c05844e38c8e 0x306c27182f905e6)))))) (q (q (q (q (q (w 0x2d405b8151012e 0x3e434c845f0842 0x12040ca83830012 0x141426b844d1446) (w 0x25e46d86bb08b2 0x2b7a058c00703c1 0x2e944de8b511222 0x10cc058845f0296)) (q (w 0x287c1af8097001e 0x178c5318a69047a 0x14040ae81570bce 0x23e40ca815b1442) (w 0x1134128848104aa 0x57453188ed1446 0x25e22688f9032a 0x94404b835d16e5))) (q (q (w 0x28141698a2c8163 0x654270815d0d8e 0xd74365814b889a 0x56c51782b9012e) (w 0x203411e88e904a2 0x11340ca84e10162 0x2c65d287be812f 0x2e8a0f0c4450da9)) (q (w 0x1774511425185f6 0xf143654383812e 0xe0c226819502b6 0xe0a219c0970bba) (w 0x277c15984330296 0x16fc04b84e10bba 0x52e226819502b6 0x26dc0f481851189)))) (q (q (q (w 0x55c5ec870c8867 0x8f447482b309c2 0x52c54f815b145e 0x11162268195012e) (w 0x176c31983c716b9 0x283c222880f0bfe 0xe0c27088eb0f96 0x25c0a58501153e)) (q (w 0x176c1c84097889a 0x25c27e844c8297 0x29a44988a5c8707 0x1116226819502ae) (w 0x57453189c111bd 0x287c0ca844d02b6 0x346c0ca44d7847a 0x3e407e899a89c7))) (q (q (w 0x117a2dfca23032a 0x288c1c7899b085a 0x146456746998b7e 0xb4c56f8223044a) (w 0x6545ff802d0066 0x298c1c18a23012e 0x73c5888ade85a7 0x15640e6834705f2)) (q (w 0x9642b085990ab6 0x18cc28b85bd049e 0x108421d85ab0b62 0x192c29382d308be) (w 0x28745d289bd0c8e 0x5745318b150dd6 0x29d40ca815714d2 0x113404b8a15111e))))) (q (q (q (q (w 0xe0c2718a210572 0x116446d85051446 0x6c004823d143e 0x1bac50e85bf0d32) (w 0x6540ae8a63162a 0x2854447844514ea 0x288412a844d012e 0x179c35d838309c6)) (q (w 0x1a4a00dca230bc6 0x26f400d813316a2 0x5745348a63174a 0x138c51082b902ae) (w 0x65422682550bc6 0x177411e8a1f1446 0x135c375401b9446 0x6c2268097082e))) (q (q (w 0x212200dca230bba 0x113400d840d06ca 0x21b40f041cf812e 0x193c3208a31039e) (w 0x113400d840f047a 0x237a0f0c105012e 0x95611e81051462 0x95436b84bf0d6d)) (q (w 0x6540ab81cf03c2 0x25c226801b081e 0x73e11e81051462 0x1bf437a8bf90ded) (w 0x6540ab815b0db2 0x25c226801b081a 0x1ea4058871683c3 0x25c00d840d047a)))) (q (q (q (w 0x2c6226819502ae 0x8dc35b8ba50d81 0x103c3278641067e 0x6540ab80970036) (w 0x1afa12ac0b1089a 0x2c412a87ad162a 0x113400d840f047a 0x73c0f040b1812e)) (q (w 0x1aaa0e7c5e70bc6 0x2e720f0c1310266 0x2f4c4ba84a3049e 0x78428286470c96) (w 0x239421d80b10d12 0x23c411e8a3109fe 0x13f40e78a850b72 0x20fc2f18847080a))) (q (q (w 0x56c37b85e7106e 0x113400d840d032a 0x14e453c40b1812e 0x179c20788df0d9a) (w 0x95622680970036 0x103c12a88df0da9 0x8f40ca815b1462 0x13f40e782310162)) (q (w 0x2c600d844d012e 0x8f447488f311bd 0x103c363840d1466 0x1384058844d0036) (w 0x78c5c540b1812e 0x8c62ee80b0839f 0x65622681570329 0x10345198629100d))))))))) (q (q (q (q (q (q (q (q (w 0x6543868097089a 0x65611884e10036 0x65440788dd15b9 0x2c411888eb0f96) (w 0x6c202840d0812 0x6e04b844d09c2 0xda204bcb3305f1 0x542058c8290fc2)) (q (w 0x8c607e8195811a 0x212a11ec01b0ca1 0xeea12ac65b0ca6 0x15f441f4259878a) (w 0x325c2d042d399ee 0x1e544e687ba868f 0x194c32a884886cb 0xeee00d8a608707))) (q (q (w 0x302a222c0d110d1 0x34842d0444d8036 0x128e1e58a6488b3 0xb4e67b82d30fe9) (w 0x214226bc01b1a1d 0x6c254425584aa 0x138632f87fa8953 0x2052271c2271935)) (q (w 0x50a293c7ef0b06 0xd745b341438036 0x120624088dc8b7b 0x21422dfc2b5190d) (w 0x1ff2314c6590cbe 0xe0c12a464198b2 0x1eb408a8ab084ab 0x6c37d871b0e76)))) (q (q (q (w 0x9940ee8a428707 0x192e0c28dbc8c8f 0x1ae2201c9a30805 0x191c179464f889a) (w 0x5dc588464785ea 0x1b22328c12f025a 0x6c253465590c6 0x4b40bb82f0894f)) (q (w 0x100e4d18403114e 0x5da344c65917c5 0xbec5c9469383c6 0x1a6619f833b044e) (w 0x1ae640d8889102d 0x291a35dcaf10f35 0x186c37a46cb8036 0x1c4652786be8dd7))) (q (q (w 0x2982436ca8d02a1 0x210a443c01b0c36 0x228e3fd888f8b06 0x234e3fe85831089) (w 0x12ac00d83d709e9 0x6c0a343d78036 0x113e00d844e828f 0x52227ac01b09ed)) (q (w 0x6c25541498036 0x114e00d84528957 0x114222ac01b08a9 0x6c25644518036) (w 0xf6e00d83da895b 0xf7a1ecc01b07b1 0x6c43b43df8036 0x21de00d893e89ef))))) (q (q (q (q (w 0x294246dc01b173d 0x6c63048df8036 0x23ae00d8afe91d3 0x2d02476c01b15f9) (w 0x6c29148f38036 0xd600d80348a47 0x284a0cec01b0339 0x6c53f48f98036)) (q (w 0x24a600d8c829223 0x3212498c01b16b5 0x6c561493f8036 0x15fe00d857e9297) (w 0x2a024b9c01b1811 0x6c67649758036 0x11ee00d847a9303 0x28f24c7c01b157d))) (q (q (w 0x6c6ba499b8036 0x82600d82089343 0x342a1e0c01b0781 0x6c52f49bd8036) (w 0x21e600d887893bf 0x2f0a48dc01b1235 0x6c0024a138036 0x26600d8098800b)) (q (w 0x5ca2c9c01b0b25 0xa4112401b8036 0x5ce13382a302f2 0x108a50ac5810479) (w 0xf7c1f8806500d2 0x31ec1b983b50fae 0x18f43b6882b076a 0x26b40a840698c7e)))) (q (q (q (w 0x24462f837114ae 0x20e40b380690ff2 0x1b4c2ef89a70592 0x21045f5860b0bb6) (w 0x15b43158c8f047e 0x105c5ed854304e2 0x131c26783950922 0x17bc3f2882d11ba)) (q (w 0xe441e38b0480d3 0x283a1cac40d0b42 0x4540a143f190e2 0x5940ae87390396) (w 0x18ac38c860b12fa 0x177432184cf00d2 0x150c24885df0f56 0x213a034c4af03fe))) (q (q (w 0x1d1c03484238cb2 0x20b4248827117b6 0x180c5b4476d881a 0x108a50fc40d141e) (w 0xe4450f874711ba 0x20b42ee85db0eda 0xe423b6c40d0fca 0x1a42804a21957a)) (q (w 0x20b4248827117b6 0x20b43f288a080d3 0x288e3218a3e9143 0x1a446e83f11141) (w 0x1a621187e5105a 0x176c41c84e7134d 0x17bc0ab873900da 0x1b4c1f7876d0ff2)))))) (q (q (q (q (q (w 0x13e401a43f18836 0x6ec273806100de 0x182c1418beb063e 0x18cc31b85950ada) (w 0x20b42f78643134e 0x176c41c83ef0ff2 0x105c3b688dd0b92 0x2874245841b0da6)) (q (w 0x1a41f887e5105a 0xed41ef40698846 0xfc61b9863f063f 0x72e67d81cb0e45) (w 0x1142211c659101d 0x19643d7476d81aa 0x28b632c86fc9143 0x20ca517c6591079))) (q (q (w 0x19643f548338cb2 0x28ce06a84528fd7 0x51a51ec36b08a5 0xdcc1ef4a478396) (w 0x294632c87fc949f 0x1a252ac6590e79 0xdcc22a4a5d8bb2 0xe61c9803894bf)) (q (w 0xae110802b0361 0x882530c3731465 0x201a520c21f1482 0x129a531c3b51a26) (w 0x12fc4434a65875e 0x29a669c8d6c910f 0x29b621383b518f5 0x22ea53ac4af18f9)))) (q (q (q (w 0x11dc34d4a79846e 0x12d4226447388e6 0x11de2098d9e889b 0x31f253fc061028d) (w 0x3343374a8187de 0x2a361f784f4819b 0x11401081b31759 0x2d3c108820f0146)) (q (w 0xcfc19e8277028e 0x28e2b68b1e8043 0x6ce07580e50d4d 0x522107c57d0479) (w 0x3c655414981be 0x15f669d823c8423 0x213254ec1550e31 0x2ac62348a9f8bb6))) (q (q (w 0x11a455fc5e71015 0x280650081509587 0x3ec6578ca50449 0xf7a567c5e90552) (w 0x11ac64443df80c2 0x2b5e05682f888d7 0xfb256fc42708a9 0xa7417c4af1972e)) (q (w 0x8765d3821c853b 0x292a57bc427094d 0x307c0084afd839a 0x2c2a57fc1e313e6) (w 0x2c5613385f5035e 0x2e258bc03315e1 0x2fba064c3510192 0xfbc49f4351834a))))) (q (q (q (q (w 0xe240a683ea963f 0x2cc630b823c965b 0x18da59fc4af094d 0x12fc48d4b418506) (w 0x2d8e1da8cb296b7 0x1cea5b3c63d0b55 0x2d143aa4b69850e 0x2bec3ef4b8985b2)) (q (w 0x2e5e1da84ac971b 0x1a2441987eb143d 0x120c0a587210c52 0x1fac50784130922) (w 0x1a2439088330c52 0x118444d8a5c8923 0x1a2431484830846 0x120c2118c9d0e42))) (q (q (w 0x176c39086290922 0x1aa42b444918c52 0x124632c84908ad3 0x103441985770e8d) (w 0x196639086890922 0x150c1c883af15ed 0x1d1c25785db0cb2 0x29743f5863d081a)) (q (w 0x124439086290d12 0x56c52a44918846 0x1c8406a80df145a 0xdcc2ef88a108aa) (w 0x124452885db145e 0x1a2452e8423084e 0xeb2211c7210c52 0x12460d88027118a)))) (q (q (q (w 0x1966008800b1979 0x59a344c64313bd 0x62c164897d0122 0x8ec04946a98136) (w 0x1aa4166801502b6 0x177421140938136 0x199467944238c52 0x205a390c1fb0c53)) (q (w 0x1e7a3f5c6650cc6 0x19944098819193e 0x6240c686289067 0x19943e748a1831e) (w 0x18d418b862892fb 0x144a516c423189a 0x13943a34a2f86fa 0x10341d8894914b2))) (q (q (w 0x179c2ee89231a2e 0x2cac28944e58846 0x25243a388dd13fa 0x345c491840d0762) (w 0x197c3e14a518846 0x2bde32f884c94ab 0x2e7621084270b6e 0x12bc32f89110e35)) (q (w 0x248c2118747099e 0x35ec38d49119a2e 0x24445ce824f0cbe 0x133c31e82d705b2) (w 0x132c56c837f0e02 0x2524211874711ba 0x345c491840d0762 0x19f452b81349223))))))) (q (q (q (q (q (q (w 0x248c20682f515da 0x244452a865f1a2e 0x18c431584cf09ca 0x132c5288ad90702) (w 0x2524211874711ba 0x345c491840d0762 0x79c10b8c5e973f 0xe841148b9f06e2)) (q (w 0x2374528856d15b2 0x1d1c1d889490996 0x108c4918d17081a 0xef46f981e694a3) (w 0x2c25cfc1f506e2 0x10342048ba58cc6 0x108c26384cb173e 0x70420a8a7c974f))) (q (q (w 0x16644bb85c90c16 0x28825d5c1f50b36 0x2e7c1ae856b078a 0x1fac450897d1756) (w 0x19ea510c423174e 0x1fac2b5859d0bfa 0x2eb62118501173e 0x1034450897d1755)) (q (w 0x17245d24bb98846 0x85c62e81c10c16 0x9241268409080a 0x28845d68bb90fd6) (w 0x2944272842303ea 0xd6c2638adc975b 0x10242028ba506ce 0x1c3a56ec4230fd6)))) (q (q (q (w 0x2ee633288190d42 0x7dc5168c25119e 0x108c2e481850ada 0x2246524bc3895e) (w 0x7960f281e9000e 0x167c516c5451459 0x2445238b68978f 0x108c321822300c2)) (q (w 0x1c6524bd389ca 0x18a2548c1e71522 0x86c5e982c90596 0x25541de86910cd2) (w 0x16542ef860b1522 0x2c945e181e5178e 0x35cc203840b0bde 0x25dc2ed85c909ca))) (q (q (w 0x2eb464d840d12fa 0x2f0e5288add0846 0x18ea5e9c6651025 0x29fa5ebc56d03ee) (w 0xb2c3348b690396 0xef430586911796 0x25545f685950bbe 0x7945488b45178e)) (q (w 0x17242ed8bc317ae 0x101c64d897d12ee 0x108c3218add081a 0x2eb452885ef09ca) (w 0x150c1de83908d23 0x168c4a483710ad6 0x211a56eca450b42 0xb2c0b34bc38cc6))))) (q (q (q (q (w 0x22dc5488015140a 0x133c528860b113a 0x5dc21187eb0a02 0xe441b08371152a) (w 0x1ea21b0c94909ca 0x190c39b8bdf0292 0x198c21388088293 0x20fc57c8836916f)) (q (w 0x16e445b86630c7a 0x2f542ec8bc306c2 0xdc456c83bd152a 0x2b743f585010996) (w 0x13945288bad0d22 0x2f3c56c43618846 0x176c1b046919292 0x35422a436194a2))) (q (q (w 0x2be65b887be95bb 0x2dc61d8840d1141 0x70420a87211881 0x108c28c859b0c16) (w 0x199440a472192fa 0x12bc2ec8bb8975b 0x25f45b88423164a 0x2f3e3328d3c9773)) (q (w 0x13946b98bb90c65 0x108c2e48bc7119e 0x101c1b485c90e42 0x2dc4205842312fa) (w 0xcda5dcc40d14a2 0x303c01a8665045e 0x182c15682830c52 0xbec5dc856d0b2a)))) (q (q (q (w 0xda42e483610c86 0x25f45b8840b080e 0x2ee6206842314a2 0x233c5e3c8c1168d) (w 0xab42ef85d91066 0x182c2ca8c409067 0xae015821e97af 0x177c4198035181e)) (q (w 0x1c845dc8bd70c86 0xda42ed85c906c2 0x25f45b8840b080e 0x1c862118a51081a) (w 0x2ee62a281c10b45 0x168c2b58543160d 0x2c1e4a485a1148a 0x108c05182830c51))) (q (q (w 0x165c304863497b3 0x4945e74609960e 0x89446780911192 0x177c13d88c505e2) (w 0x15ac123862915b2 0x2f64304859d0ada 0x139458383611ae6 0x29443908bb90846)) (q (w 0x1ec412b89be8c13 0x29a461f8d330356 0x22404886a90126 0x176c1c085df1716) (w 0x31d42b6824715b2 0x297426784cb11ba 0xab45dc86090e8e 0x2c1c4a48b7106c2)))))) (q (q (q (q (q (w 0x108c2728a510e42 0x182633288188127 0x18fc31e855b0a0a 0x233c5d681d317a6) (w 0x1aa6332879e8ab7 0x18a411f855b0069 0x18ac3168b470a02 0x182c2ef85db0b96)) (q (w 0x190c2b0856d0b2e 0x18a22adc4230bb2 0x108c31c89ed0146 0xef41e285010c5b) (w 0x16741c885451606 0x24c2ad8c75157a 0x108c3908949160e 0x24e1b08a5109ca))) (q (q (w 0x16c023804b07d1 0x182c144862b040a 0x252456c88dd0742 0x176428084cf0996) (w 0x177c60a4047831a 0x1fac1b08249008e 0x108c52885d90126 0x2443318148808f)) (q (w 0x30545c582d900c2 0x23741c085db0bbe 0xd84023894915b2 0x1fac28084cf0996) (w 0x17640c684e50126 0x3662023c42314a2 0x92c3df405b8cc6 0xa242dc8b470f52)))) (q (q (q (w 0x2c42a4860b0bbe 0x11c02d86631012 0x2f0c26584c706c2 0x14042118a510bb2) (w 0x11e27280930fd6 0x182c2ed8a650a99 0x22dc02381870b96 0x139431e85d91786)) (q (w 0x108c28084af14a2 0x1efa023c0930fd6 0x17641788bc30d42 0x526477803480b7) (w 0x294413d828300b5 0x202402384af06c2 0x133c331871709ca 0x24c21187eb0a02))) (q (q (w 0x2f0c45b845480b7 0xeb42ec80d506d6 0x7140e387a90dee 0x16c6cc82c50596) (w 0x139433188090162 0x140426584c714a2 0x11c21180930fd6 0x8162ef8a5080b7)) (q (w 0x2f82124cacd0e6d 0xb343df815b0236 0x177c2ec8c150f52 0x6140c587eb0846) (w 0x16c33188090e2e 0x108c28084cf008e 0x1fac1b08a5109ca 0x23f44cb40478126))))) (q (q (q (q (w 0x18dc172805b844e 0x29442e483610c86 0x56c37b82b3098e 0x10242028ba50846) (w 0x198c3d487eb008e 0xebc659424b8126 0x1ea412582488513 0x13944048717040a)) (q (w 0x2be2102c0930cc6 0x177c31b87a90632 0x55c39b86630846 0x13943318809040a) (w 0x108c2638a510b92 0x11c2048405174a 0x182a023c0930fd6 0x197c42140938592))) (q (q (w 0x92632f8cc0840b 0x92e4918bb917b1 0x1ac2166c673008d 0x197c37d42e58cbe) (w 0xc6416c8b1906c3 0x10a421f81670c6e 0x21c57a891906d2 0x11c27286430112)) (q (w 0x108c4a488dd00c2 0x248c2068b71059a 0x213467487ac8a93 0x123437d85e10bd2) (w 0x16822a6c65f08c2 0x15ac1e9816100b2 0x16646e8369093a 0x16432f854d1019)))) (q (q (q (w 0x13941c880470a92 0xb34211894907d2 0x166491840d16e2 0x25241c8847706d1) (w 0x52a1e9c40d0916 0x2dc402c83d312fa 0x108c2728047059a 0x8e01182788297)) (q (w 0x19944ee876d0dd9 0x1824213804708c2 0x2d0c2f784e51ae6 0xf4c0a5897d080e) (w 0x11c1668b7100b2 0x1642ec842309ca 0x52e2028ba480b3 0xb342458b530fd6))) (q (q (w 0x345c02387eb09ca 0x16468b85db00b2 0x9e62828b6680b3 0x14142d585b90c65) (w 0xef21e9cbc3084e 0x2c12202cb0310e2 0x345c418840d00ee 0xb3427284231246)) (q (w 0x152632f8059069e 0xd3c2a48a1f008d 0xf4c41f454d80b2 0x2abc2a68809106e) (w 0x18f45018a0f078e 0xd3c16684e50846 0x1524023866300b2 0x52a1e9c6631782)))))))) (q (q (q (q (q (q (q (w 0x11c24583d3081a 0x8a0a5c549059a 0x31dc44d85c1019e 0x17643048505084e) (w 0x123c1de86ed0076 0x18f443f8407086a 0x197c23084230c42 0x13946b987eb0a92)) (q (w 0x1643ab87cd17a6 0x19944508815008e 0x228450184050296 0x108c2a4814b0fd6) (w 0x164166804709ca 0xee2ed89228047 0x197c38d40cf8046 0x49448c81570297))) (q (q (w 0x17a404b43d38236 0x2aca04bc4230c6e 0xb6452a842707a6 0x25e31e85a7012e) (w 0x25c202c5e115ed 0xef4007805700aa 0xd8c21f843d0916 0x1641d7804709ca)) (q (w 0x108a04bc0cf0046 0x922247cd1715ea 0x1504247823b13da 0x280c1e385a10b3a) (w 0x12745b8840d0852 0x11c27284231a2e 0x8c02c834f059a 0x1c5a023c097019e)))) (q (q (q (w 0x198c39b40598cc6 0x8c2ed8046812f 0x11e33186f68047 0x288c067c6631011) (w 0x25c0238115059b 0x120c507847700b2 0x58c0ae85010846 0x11de4a4802302ca)) (q (w 0x168424e809b13cd 0x123e1ae83630ad6 0x22022a4c9fd16d9 0x16b41cf854d8136) (w 0x288c1b0455b86d2 0xc4c16c8a55024a 0x9242ad843f0c6e 0x123c50685490ada))) (q (q (w 0x11dc68b8919048a 0x140421188f11292 0x916011816502ba 0x29645ae835f16c9) (w 0x345c21188f11292 0x256a21fc2450a02 0x10fc24e839f0a9a 0x23c468b894914b2)) (q (w 0x8c0b285010846 0x25245074245848a 0x2bbc067439f90e2 0xe7c02c8097008e) (w 0x58c0b282450906 0x8c321850102ba 0xdea122c42311e2 0x23c431f863d090e))))) (q (q (q (q (w 0x14142b5856112fa 0x2f4c5d685d90c12 0x3444211862d0bb6 0x91449180230fd6) (w 0x165c2ee8b0686f7 0x18dc125837b0c16 0x18b42b686291a12 0x91449187eb1a22)) (q (w 0x1faa122c4230046 0x92e0118411081e 0x165c51088330c15 0x190c12080350c62) (w 0x90c3148d090bb6 0x3444211824b160e 0xdee49187eb0046 0xe441cfcb0317a1))) (q (q (w 0x176c1bd8c75087f 0x1fac4be824b048a 0xdee49185dd1246 0x108c2b5867306d1) (w 0x25f41bd843d1142 0x2dbc3f5824b048a 0x92c49187eb06f6 0x2cac04d83ea86f7)) (q (w 0x244452a44778b42 0x132c56c837d0c56 0x2dc446e867308ee 0x9141bd80231292) (w 0x2972247c4230496 0x12bc16c848f09e2 0x26c1f483af06fa 0x132c56c83a10452)))) (q (q (q (w 0x25241bd8b7111ba 0x108c011824b048a 0x2e9c04d83e917e2 0x18c456c83a10452) (w 0x252446e815d08ee 0x133c265802316e2 0x108c125824506f6 0x139416680468137)) (q (w 0x5940ae8097022a 0xdec267809b00b2 0x92c0118423048a 0x11e1d08ad88047) (w 0x16601186650fdd 0x26e282863f0a49 0x18f4215825b0b61 0x75c0e88568848b))) (q (q (w 0x18f41228a4b03a3 0xddc42c86210c7e 0x108c31f809b068a 0x141402c87eb0b1a) (w 0x15ac2ce85370ab2 0x2a946b98487077e 0x108c31f863d0a0a 0x25f445087eb08c2)) (q (w 0x26e02c83b51246 0x26c0ebc5d90c11 0x26e5e98bad1246 0x248c2ce86071459) (w 0x2a940eb42458fd6 0x35cc02c892308c2 0x233c122856b090e 0x248c2118bd30136)))))) (q (q (q (q (q (w 0x176c4be88a10fd6 0x18f469f409b9246 0x1b22122c5050c7e 0x164037824b8cca) (w 0xb362ed8bd284b7 0xfbc02c863f1679 0xb321bbc09b175a 0x35cc02c8461154a)) (q (w 0xa3c2ec860908fe 0x22843f5809b12fa 0xddc12d82cd9246 0x8fc195862884b7) (w 0x1fac49184230476 0x88403083da8657 0x14141da8afd0c7e 0xec5e9832b175a))) (q (q (w 0x10742ec83cd0c12 0xe9412d8035059a 0x16404d83ef10b6 0x18f449188a112fa) (w 0x26e01186430c7e 0x8c3e38a0f09c1 0x1a457b425b8136 0x20ec3ed8a0e80d3)) (q (w 0x26a166c09b0cbe 0x5c172432b89fe 0x2e821bbc00d0026 0x1eb20bdc5b702f6) (w 0xdee32f86fb01aa 0xb341b983a588a6 0x123423085e10bca 0x24741b3836304b6)))) (q (q (q (w 0xefe04d848b08fa 0xf3663b85e906f5 0x96c55282cd091a 0x1a4230847d123a) (w 0xd9c04d848b077e 0xc04199436786c6 0xb34552891c877f 0x138404d8461141a)) (q (w 0x92220ec3770046 0x11de0c78189031a 0x1eb223fc4cb1671 0xf3448e448b8cbe) (w 0x11fc20e8a0d0852 0x1184211837708ee 0x363a1e6c09b00d2 0x343e585db154a))) (q (q (w 0x1a4230825b141e 0x96e04d83cd0906 0x200c41284af14d9 0x18f412d87f111e2) (w 0x120c03480230846 0x21c2034c09b079a 0xcac21180690996 0xde2034c09b079a)) (q (w 0xddc1b384230a42 0x1a42d38a5d08ee 0x96e1d4809b0656 0x9221b3c65f1075) (w 0x96c1b385410146 0x26c2d38a5d0656 0x108c034863913da 0xb32051c32b0b3a))))) (q (q (q (q (w 0x13842308a610bc2 0x283448e848b0046 0x169c52e837708ee 0x10a437d809b00d2) (w 0x169c52e837708ee 0x15ac2f2809b00d2 0x197c03484230146 0x96e2f080688147)) (q (w 0xb3648e85e50749 0xb32195c62b0b39 0x247412d836706e6 0x28c46e84810926) (w 0x2974270837708ee 0x8c21180690b4e 0x20da034c09b08c2 0x176c68b40a38cc6))) (q (q (w 0x17645e1425b80d2 0x118412d80a3154a 0x1a468b8483019e 0x198c3fb409b8136) (w 0x1a404d825b8046 0x18fc1b983d880d3 0x177c56e87a88137 0x176c05183730cc6)) (q (w 0x2f0c2ee80cf084e 0x25a051cd170bb2 0x56c0b281611bea 0x198c32180a30dee) (w 0xed447540978fd6 0x33e1da84f08147 0x1a52109c2131ae5 0xf641ed836f00ca)))) (q (q (q (w 0x12f428083ef11da 0x1961da8b29095e 0x1dc4417871b0daa 0x55c0ae82050cbe) (w 0x17742f3892306ce 0x10941a480690c7e 0x194403436f8856 0x5742f786c711c2)) (q (w 0x24743a988010426 0x1a431f836f1ae6 0x10ac21284270692 0xb945a8814880cb) (w 0x190c06580f901fa 0xdac1ef41498916 0xd9c0a4845f02a2 0x56c2f585e71462))) (q (q (w 0x248c48e83d314aa 0x43c2d380690c7e 0x28741958c548293 0x29f2109c5c90bfa) (w 0xbcc30581c104f6 0x18c42a1827105ea 0x2f6a13dc56d11ba 0x27e431988dd09fa)) (q (w 0x1f2c40389e50426 0x18fc31e8d731006 0x17bc04b80690846 0x19425281490bba) (w 0x75a032c421084e 0x140c5ce41d794ba 0x9242e3863504fa 0x151c29480351836))))))) (q (q (q (w 0x17942ce848b0a6e 0x27f448e836706e6 0x287462a88dd0bc6 0x2bdc321863f1576) (w 0x108c034847706ee 0x25c03281d71246 0x2ac14080c684fb 0x131c2e2844702f6)) (q (w 0x112c5188294818f 0x190c16685e5144e 0xddc224817b049e 0x17841b342cd8842) (w 0x315431582cc85cb 0x55c0ad8449018e 0x9f4034892315ee 0x75c1bb84770846))) (w 0x31e04b842100ca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,74961887142613322904313953),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,74961887142624318423302241),(16,21269879245223013070919707286237863950),(17,1695873),(18,10603716638),(21,8486322025807343861928),(26,11677450286),(27,117660227911766),(28,315820256189040086022676158314906763001990),(29,15503982721),(30,4612231017210057261081),(35,1049453076279820489),(39,96768768655499),(40,936862535571259531),(44,15033442382),(45,8855369493972610318385),(47,130302598029450),(50,716143266970099791),(52,1777793),(59,5132063720829625326864846963671234),(73,9187577554574280925337),(75,16107184207),(76,74962256289190918019350625),(77,4759723889612808642634),(81,517972787194380367),(83,282270278373146871828672757766),(88,1080980472493310064),(99,5866645627625894699078),(100,40213487833089871499438319610413367443),(102,1012654900665982928595003195398),(103,517972787194421327),(107,117570471175457090184601610),(112,517967289367846934),(113,8486466158036507517062),(115,1085468127255675049),(120,76171477306276163790143656),(121,7932973744041330139274),(122,6899798441129537486876),(128,963870386017198219),(132,14564114495),(142,117570471193471488694116358),(144,544999334170386488),(156,126454441304094),(158,58639839069354977142194310),(161,34086941048854),(162,97313289101341),(163,34086941016078),(164,5030557564581675232468144159801371),(165,136349911883804),(175,2434136767347830231678982132613144),(182,10847144907794660253719),(184,67077927485475),(185,480377259277109102104450097290),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,74962403921707350382624946),(190,2515266397298923014271456770277404),(191,873791246241448070),(192,873793445264703622),(193,873797843311214726),(200,107214464712872),(202,932332544376094855),(205,10846928735012546469894),(206,98531217830747915955060808),(213,819754099772031030),(214,1094492364644991023),(215,467997858884264306003884032134),(216,1035927981128999046),(217,8928940288138948984946),(229,963870386419859479),(231,69520134529876093897367686),(232,168798665395774055638519414805783537401862),(234,614088687310567357556127072342),(235,136905371951218),(236,247606446115881703097323814922),(237,2150183021712667094620374800023562),(240,8855279415932480438384),(242,8486466158038588162219),(243,95669055742090),(244,102266125508746),(245,12483256435),(248,932332544376094865),(254,1085481323207401670),(257,932341339932188702),(258,16644055146),(260,34088149114895),(262,9003105606939358675099),(263,576527830096666686),(264,873795096478441611),(265,626472924550663518752385728706),(270,623978908149531051570102501518),(276,1085495068646301872),(277,1139540463197847709),(279,8265082711149895884847),(280,968387730009702535),(286,70376932360254),(290,4759777944355021316175),(292,1116991675178483841),(293,123154967044112),(296,851250702478401561),(298,138555110064257),(300,14832746699),(301,16107184206),(302,11289668611578937106450),(303,1040445325188653191),(309,1099011912359174291),(310,75264524556531677361733805),(311,1089971177462849682),(312,9187564041576979701936),(316,4759782451802939383890),(317,2821383229397919601120787753755838010122264730),(320,139102986346675),(323,9335174030106943537182),(324,914297802283737114),(327,8892357580805304238225),(334,842274847426166938),(336,12416393279),(339,842273747041992855),(349,576527276917989393),(355,72846340947976033335263408),(359,136351858475181),(360,14429921343),(361,16107815023),(364,14362820694),(365,549472143847866410),(367,284759458443721495151372623899),(368,626472924550663518751311913154),(369,549472143847866394),(370,136355750355046),(371,549471593488007194),(386,563016481592795165),(388,15089999657227509891106),(389,71636012991137276994363562),(391,932341341543014539),(399,495454788185014286),(406,3959676942),(409,517946946456313882),(419,8892267494516890919078),(424,463044889506092206454371106879),(426,126458199400534),(427,66524144853009),(432,136349643448344),(434,69520097636323618739052558),(435,136354877939814),(438,16617114724944771795730637837180223498),(440,114363102224523),(442,563008782595252253),(443,16644595841),(445,9150404799263660498967),(449,9150404802564007854200),(451,8892371093253386789040),(454,963883583378350214),(455,1035941177416278150),(456,69521130771167260737863874),(457,1035945575865442438),(458,596756620472179850981355831472),(460,61357486868970853215559722),(463,69521389052606440527192264),(472,16175112400),(475,68723637944349),(477,549497984585973839),(478,13691871370),(479,517946396431851546),(480,576527829022908442),(484,111611974123661),(489,1117016411303534619),(491,38690127733175009847926810),(493,495439944778072078),(494,563017027590373402),(495,644075225155715142),(504,4759741912807880908814),(505,15436726383),(506,1080977169931051089),(513,73449401725068867697614982),(514,136354945048690),(522,139104060121269),(527,72543260834744847966658703),(529,2064513),(532,8412728726838417309849),(535,136355079839911),(536,117661972979858),(537,60150922534374572320473226),(539,6899902026121131114550),(543,69521389052606440527167682),(544,1094478076094660755),(546,32439284260889),(550,576529478290366481),(551,48384350765126),(552,48384350765078),(553,48384350666774),(554,47834259308566),(556,1085497266528034875),(557,62569327575904597452873782),(565,576514084792098841),(569,123314123386405014953541657),(571,16644874369),(573,576523981403512891),(575,9335169527061703041229),(579,9187505488733838868674),(581,136351656714294),(584,574473699432974587808892387495),(588,97315369484344),(589,127008626122806),(591,576514084523597841),(593,132505983885488),(595,67076383981642),(596,67076383981594),(597,67076383916058),(598,67075712827418),(612,8412728729037172129949),(619,70376932360251),(620,517972787932577842),(621,74962255829776474208657425),(622,62128917250127),(623,436879402505281550),(624,136353267327054),(625,16175112241),(627,463918595744325646),(628,1012661248707267142652369420298),(629,4722915982502626050079),(632,63228093325386),(633,7637789816663504404615),(634,70375254458448),(635,2080555022),(636,68915671633582329186009230),(643,819708464468508697),(644,4243237584543737667631),(645,932341891634348177),(646,1982691),(649,9150670554527931424966),(650,2535581007851665260734022372622370),(652,15906513073),(657,70376462598203),(659,123159127646304),(677,1117024664621465768),(679,1117020816129196200),(680,1117024664621220008),(682,117655193960495),(689,1139513522210095258),(690,544988885387018265),(691,549502933931933783),(695,76473450484243692709707952),(696,1139531665762648237),(697,138554573168844),(698,131957301805228),(699,9298244508218461757648),(702,133049497796670),(703,70376127029307),(711,37783396492999086425514072),(712,9187577559522083152025),(713,38690127742182208834093112),(722,1085497266528452713),(727,4612235524110098817074),(734,123160135016604),(735,8892393607397393285175),(744,1135043461982863577),(745,9335169527061702738093),(746,1117027414004367540),(747,1013427025824710702),(762,58639839069354975732777094),(770,842274847291981996),(772,133055940403314),(782,102266796204086),(788,1008905284121591937),(800,1135020366264647741),(803,73450656103665879947215002),(805,1135039612752101545),(807,47757883113585165543792670),(808,58639802126322834567553158),(810,8264789933743407562799),(812,68915929865478614002499726),(819,14351864145614343323654),(820,8486466158039661658246),(821,14315123789751604543522),(822,14942159955973921529862),(823,15089733908562725388294),(824,596757225045801650684908077250),(826,8929187968523784953945),(827,626456299680560257235109888134),(828,14499591230488700059682),(829,1139544862318362829),(830,9150427321111833264248),(831,3187015),(832,12215107647),(835,8892393620597372199057),(836,581007784720646161),(837,3219763),(838,1135043453593067613),(839,1135040161366630486),(840,626467483757213892971505246412),(841,7158178969948368552070),(843,4612235524110098858013),(844,58639802121816484214194232),(845,15052993570294320398402),(846,64684246680382504472526987),(847,2068998919981883390543564107759622),(849,16108011631),(850,1035908187906162790),(851,1089951383434608754),(852,123157517180982),(853,1080944184179867760),(854,6309335972843594014818),(855,702641815480746012),(856,1116972981198831736),(857,80273610948714),(860,9150666047622251733039),(861,927841587386892342),(862,1035908187906162799),(869,70376127029310),(878,133054732394574),(885,10201554968),(896,1884387),(900,69519064343934264601337886),(904,55011437810577314846859290),(911,100065155334207),(927,7895990143215137570841),(928,783706608773414958),(930,819735405792378934),(931,1085491220020134095),(934,47832447049754),(935,50582501416991),(936,927821796849270862),(938,963869287847886934),(940,1085481323139809415),(942,8389402712),(943,36573806509518714615291935),(945,7637794320262058107023),(947,8597119600884155211944),(949,7637740263871517638790),(951,8301953677456122576942),(953,1139544312226742453),(954,1135006073687965820),(962,9335151512112900833489),(984,837749804301860922),(986,9150593984536695742522),(988,4868241350068433632791428345151600),(1003,481941790816600143),(1009,842270998598467723),(1038,9298167937122211668057),(1065,42041866001036290677757897717763932354),(1066,131956832059503),(1067,60480119693379),(1069,1026942225639678146),(1070,113813010628689),(1071,113813011112078),(1072,131956831797359),(1073,70372502659089),(1074,9150621011629736509529),(1075,436896996570619935),(1076,3959676950),(1077,9150422816960100966422),(1078,67706302975003145121497238),(1079,1008908577555079195),(1081,12215238719),(1082,68724979916829),(1083,68727195156542),(1084,576527830096863294),(1085,66524144877606),(1086,968361341193633816),(1089,12214820918),(1090,33249260347934903160397866),(1091,563008782796972061),(1092,66528037232687),(1093,1080949679992873053),(1094,1080949679992578107),(1095,136347495817295),(1096,837770144125821017),(1097,12483739711),(1098,576527276918145079),(1099,133054732320879),(1100,932332543839166510),(1101,63227824889926),(1102,139104328556725),(1103,8486321961477389803534),(1105,136353267253359),(1106,7637848342013284106256),(1107,8965991420966902775942),(1108,968374535870169230),(1109,102266461053066),(1110,6936818042707483484191),(1111,74961997935707891241967775),(1112,4612231016111619637304),(1113,72846340956976084891861126),(1114,76171477306276165937881288),(1116,1085497268139466959),(1117,70372771102751),(1118,1139513522008596634),(1119,963850593868234838),(1120,102816753819818),(1121,76168193357941247314985006),(1122,109413622153383),(1123,1139544311153205436),(1124,123155906568222),(1125,136354944974934),(1126,16912957563),(1128,76473561164692741804105885),(1129,138552290541679),(1130,1134987379708313724),(1131,1008886590141939808),(1132,113261912383542),(1133,563016481593212990),(1134,9335079445721964413122),(1135,32437673631766),(1136,8053899350),(1137,8264857495984155508782),(1138,8412728724089973891266),(1139,72846377841457033391915177),(1140,563017031751680062),(1144,16980418780),(1145,68725986951197),(1146,1117010367546572857),(1147,9150593984536427307062),(1148,68725987016733),(1149,1117015865104793657),(1150,932341891634380959),(1151,563016481593065532),(1152,14315123807345938333762),(1153,16980418748),(1154,7490202348875288789131),(1155,9150548933144977547322),(1156,716150965162065966),(1157,788217356300238987),(1158,842269348257251467),(1159,824246153117778006),(1161,123157516910655),(1162,932341340804694166),(1163,68010231755542662560481310),(1164,136350046101534),(1165,549502382632525850),(1166,136353804197974),(1167,9335137992517120303182),(1168,783709904019308590),(1169,16644833409),(1170,6510280733),(1171,623996742093014362358575366344),(1172,68727060914238),(1173,1035945575462789254),(1174,1523835),(1175,131956831969391),(1176,576523981403512894),(1177,131951999442974),(1178,1040432130981970062),(1179,1035941174596984862),(1180,1089997560506671187),(1181,113260301770782),(1182,138548934582331),(1183,66526963761232),(1184,1089973374874959933),(1185,842269348726947979),(1186,1135002774078464046),(1187,138548934950973),(1188,13960339651),(1189,576523981604872254),(1190,98967590600810),(1191,1008869545362612320),(1192,1008892084880662555),(1193,842269899086766219),(1194,932347939015483531),(1195,9150670557827942449320),(1196,16107036775),(1198,16107552879),(1199,83568655515672),(1200,123152752181295),(1201,123156980162656),(1202,138553498763357),(1203,68725986902042),(1204,563016481593032760),(1205,1040445877024571527),(1206,66524614721592),(1207,1116992773615460380),(1208,4722911482202070384665),(1209,12483674158),(1210,70377133686846),(1211,8892357580805304344770),(1212,9298244482376448442537),(1213,102265051635847),(1215,118761685803158),(1216,66526963794000),(1217,6973711533059362496566),(1218,87421510336535),(1219,131949046661206),(1220,138554371571884),(1221,7651246166),(1222,76171219011303095710113963),(1223,563013182924111934),(1224,102816753819802),(1225,4464630041924447559750),(1226,136346555850807),(1227,131953073455153),(1228,9298275992726473170974),(1229,70375254392861),(1230,70372704059421),(1231,8120623152),(1232,38689205310397431878737951),(1233,846779546028187787),(1234,136355750281302),(1235,8053997654),(1236,7651115062),(1237,806178421851078678),(1238,8486322025257252348046),(1239,563012083009683485),(1240,936862532081139847),(1241,279253416017076246),(1242,544965794837291033),(1243,837765749099577482),(1244,97315369500732),(1245,103912439267384),(1246,25840603807761),(1247,391843957598208031),(1248,136349642858551),(1249,36876480744837932821069866),(1250,1116994973847191595),(1251,58829241442374),(1252,932336942758183047),(1253,68727597850653),(1254,463901001410535438),(1255,576527276918104112),(1256,433329189410821919893883805794),(1257,96216797241383),(1258,846779546028318867),(1259,576494841123766301),(1260,517946396499173414),(1261,1499259),(1262,123153356161078),(1263,355818457503285265),(1264,136352528539703),(1265,36876702128283715625492562),(1268,436897548205604886),(1269,517946396499173398),(1270,139104060407989),(1271,1139531663749259406),(1272,103915594293390),(1273,96218677321870),(1274,6510313560),(1275,837765749099683982),(1276,8744306190573187645514),(1277,83020846137431),(1278,1085497268072218825),(1279,1044962122311188519),(1280,67707483566623862532800662),(1282,936862535503962271),(1283,1085485721589465289),(1284,74962293209726508034818248),(1285,8744306190573187448874),(1286,8412728726839155589314),(1287,9187505493132019597506),(1288,136351858401432),(1289,14361845782),(1290,576527829694210110),(1291,932356186829086879),(1292,1085491219147604166),(1293,896316391606640786),(1294,8892357587952331268290),(1298,1094477526070542490),(1299,9150548930945954291766),(1300,8486466091509342396455),(1301,6899911046515867771027),(1303,74962293182696662591201481),(1304,136351656902713),(1305,396364600662482969),(1306,562982392370028570),(1307,70372703993885),(1308,8254881848),(1309,6715398548333900587023),(1310,109407313256470),(1311,391847254522282009),(1312,8597218666330316988586),(1313,1026919683100868776),(1314,1121528813870252208),(1315,64684246675877799292821518),(1316,481935742965375005),(1317,4501501008774590750762),(1318,134702725243050),(1319,4058747614811778531342),(1321,4464621029226963206169),(1322,136351925149754),(1323,114363102093451),(1324,5132046386344455527119172654457026),(1325,9335169527061367455956),(1326,1121528813466951794),(1327,463918595878543382),(1329,69521130329744670011777038),(1331,1139544862250991788),(1332,68915671611059932532818076),(1333,1117024664621293736),(1334,4501523526772325015631),(1335,36573806464478319221088278),(1336,131953073193023),(1337,36876480744838482845556810),(1338,121504625598544),(1339,8707709979582653710365),(1340,576522878737178641),(1341,932332544376094859),(1342,1026919682631098536),(1343,78619242389526),(1344,114907555831900),(1345,576527829425578046),(1346,1139544862251253964),(1347,96768768655375),(1348,74961296806245824178077742),(1349,95669055742107),(1350,114907555831896),(1351,9150670557827942441133),(1352,8486466158037782855851),(1353,563017027590438943),(1354,114363102478471),(1355,4722911482202070376473),(1356,7637861861061993545863),(1357,1085491219147604103),(1358,1089958530729787420),(1359,133056410091634),(1360,576514084456497177),(1361,770182610516664346),(1362,517970587902730319),(1363,130307229155533),(1364,842270998531358858),(1365,1040428282691272873),(1366,6936795486776598118429),(1368,8929264525868018638935),(1370,544999334170386520),(1371,927840490828922958),(1372,1139544861982859477),(1373,1139544312227045589),(1375,133056410042454),(1376,66524614721561),(1377,8929264529717450252377),(1378,70372435558425),(1379,8389091376),(1380,752164363649351735),(1381,481930245407498266),(1382,47832447049757),(1383,529900905883468770265670017166),(1384,70375925473342),(1385,6715330968503584210960),(1386,103366642786331),(1387,842270998262898835),(1388,114363102494918),(1389,1135039612819472588),(1391,63227757641750),(1392,846779546229530781),(1393,7583760431),(1394,4929140579312767979750745491980422),(1395,8892393607397863047224),(1396,6457126115808912064572),(1397,53332220043293),(1398,103366643761299),(1400,113812742193290),(1401,47832447049742),(1403,136355683246194),(1405,4243233079294843084879),(1407,68915671611061580860604555),(1408,113813011087375),(1411,76473745654659174557671600),(1412,74959009283906837427200087),(1413,9298001285247925452954),(1414,6752292044734167334958),(1415,1139544860908806301),(1416,7158129430352400441490),(1417,851283146058317978),(1418,343036863428467489912269571095365558550662),(1419,932336941617201287),(1421,123706736353343),(1422,97315369484347),(1423,114907086069848),(1424,36876480744838482845556815),(1425,102816485294234),(1426,9335079443521531822237),(1427,9335169527061367455961),(1428,58830046748698),(1429,132506990485703),(1430,7933036814227725312135),(1431,833262149740863630),(1432,70376462598206),(1433,1089975025887764626),(1434,8929066404872709161106),(1435,932341891634348167),(1437,76471531802160004332847150),(1438,495454788252196878),(1439,121504222822474),(1440,1139544860908789941),(1441,9187505488733100589209),(1442,1139547609687875765),(1443,8929070911221921120426),(1444,1139544862049927341),(1445,1117015867252736089),(1446,1139544862318100653),(1447,34086941048846),(1448,8929066404873044705419),(1450,76473561164708136510693570),(1451,119309226336310),(1452,824254950485901447),(1453,4612235520809684410394),(1454,8486515703133926711498),(1455,549492486356312090),(1456,9297969755651815989363),(1457,4501523526771989405722),(1460,9335137963375833579550),(1461,34086941073422),(1463,1121528814205870288),(1465,968388282987151561),(1466,1135039612819472587),(1467,1094477525197996179),(1468,53331817357341),(1469,1040445326933483655),(1470,927841586246377526),(1471,1049465718582927530),(1472,1139540462862295197),(1473,8892380109248801398926),(1474,119311374639250),(1475,1085463729074946190),(1476,76473745560083579966652502),(1477,8486322025257252274310),(1478,7194748159885390307407),(1479,1040440927074992270),(1480,1085463728604979342),(1481,7158183480145401471146),(1482,936862535235526815),(1483,549497983914860570),(1484,8744306190573187645482),(1485,932353986262196362),(1487,936862535638196395),(1489,576494841190866969),(1492,873796744135131270),(1493,42041886283445289423724593488393019563),(1494,15033442410),(1495,58830449401898),(1496,752135226322731030),(1497,7158124910807975280774),(1498,113812541137055),(1499,1135044011469701289),(1501,549472143847800858),(1502,15435948079),(1503,74961296842296063217352752),(1506,716156463526002742),(1507,8929070911222122463402),(1508,1135039611141693582),(1509,596756620066319953411897024646),(1510,1040445877024710791),(1512,14832722058),(1513,126458870636646),(1514,1049465171377447046),(1515,344407132494863229838164023287323135803576),(1517,1121528814205796553),(1522,102266863288378),(1523,100616991817774),(1524,95665162469422),(1525,1089970077414260850),(1526,8412526042313250930856),(1527,463042471359269038271310643263),(1528,7490224873471770607772),(1530,7158183480145401471149),(1531,810742502202261534),(1533,9335169527061367193780),(1534,846779546699489450),(1536,1135039612819210412),(1537,851276548451590279),(1538,842260551761551502),(1539,846779546565034131),(1542,8264857502583775559738),(1543,101716571013289),(1544,3948067150369521131534),(1545,4243188033950035714074),(1546,76473487157030168680571050),(1547,121510397894802),(1549,9335169526511208620205),(1550,788217356300238983),(1551,842269349196808334),(1553,963870387493060671),(1554,1139547611231781052),(1555,9187325328253854843050),(1556,8486321992267675230262),(1557,69520097334598938997153850),(1558,1139513522210095274),(1559,833262699832221838),(1560,126456051843135),(1561,819754099772031039),(1562,138550679928895),(1563,100065222320144),(1565,70372435501073),(1566,96768768532615),(1567,8892141388779454971934),(1568,76473265980763713637466300),(1569,1085497268139139241),(1570,837766299459616934),(1571,62126568177712),(1572,1121528813870096557),(1573,7932924206644854997131),(1574,1139547610761617589),(1576,2821383228899276531302032309817313008775667870),(1577,8929233021562488823895),(1578,72846193360509896266252482),(1581,86869069840414),(1582,128104850071694),(1583,113812943519882),(1585,6899884020519520125071),(1587,842269899086880907),(1588,9297978736457355091994),(1589,52896666536813259746492494),(1590,58639839069350577686372486),(1591,117659958689855),(1592,126457662529583),(1593,76473598022154291630325941),(1595,63227824889878),(1597,549489737913221194),(1598,70375254491216),(1600,58829241442318),(1603,8892393607397393285176),(1604,70375254491224),(1605,131957301805227),(1606,14832722075),(1607,596757225045819665082477830289),(1610,128106460790951),(1612,481935742965604383),(1613,16175112368),(1616,69521130766659259036942470),(1617,569517103240364572985693126790),(1620,62871780211585455974137882),(1623,58639654547857848767987850),(1624,8265069165717538734161),(1625,549502382296875034),(1626,517961790869987354),(1628,936862533691826311),(1629,963853886832238615),(1631,6789226075725204021383),(1632,1116991675178483832),(1633,824246153319178382),(1634,8929233055646141317142),(1635,896269658066968598),(1636,9298249001915302977622),(1637,61360143506397979670143118),(1638,1035945026109628550),(1639,932341341542989959),(1641,103366643605651),(1642,563016481592803357),(1643,1139543211641249949),(1644,100616991588398),(1645,100616991866926),(1646,76171477310752275358351477),(1647,86871888846983),(1648,8412557571359201657000),(1649,8929151952371149840465),(1650,4501523526773063172146),(1652,517962341498150937),(1657,1008905284121591904),(1658,86866720808990),(1662,544998782669103126),(1663,810742502202146832),(1664,1035926881885814886),(1665,9150404802562128052254),(1666,391843957598109727),(1667,98414411309094),(1670,1294399),(1674,13825335343),(1676,9187406391946964574286),(1678,58829375266827),(1679,792729753027199111),(1681,9597050911),(1682,846779546430816403),(1683,7896048723000072126550),(1684,932341891634380939),(1685,113259899117592),(1686,95667712679960),(1687,8389091384),(1688,76171514199765414411894955),(1689,8892294512816187367510),(1690,824254950418817166),(1693,1982587),(1696,1094492369409720377),(1698,68727597391927),(1699,626470506071704371203474423965),(1700,9335061411529963667552),(1701,544983387359035423),(1702,9150287688078343987231),(1703,73450139567777776748970044),(1704,702631917728309336),(1705,15033393248),(1706,13825433678),(1707,1139543211641364653),(1708,1116992772810154000),(1709,74960116079538558355341359),(1710,8855256872091256086554),(1711,123156980039743),(1715,1134993974026280990),(1717,1080949679992332315),(1720,7158160953350030549130),(1721,123159664664662),(1723,3837386685927263756335),(1724,73148276660408640485122074),(1726,78619242389533),(1727,53330072436767),(1730,9298248970028995846237),(1731,837769589873172507),(1732,2064507),(1733,544992736026746935),(1734,16107135088),(1736,64684505060910222651138134),(1737,1117005969499996217),(1738,9150404814659709632569),(1739,810742502202245148),(1740,1080962878159519856),(1741,1135039612819316912),(1742,138545579434077),(1744,70372771160089),(1745,111608819621914),(1746,133055269265494),(1747,136351925100664),(1748,102265185591326),(1749,16644006008),(1750,15436046438),(1751,138554706968699),(1752,1085497266461581488),(1753,8264852966545400717338),(1755,8486186877131357364311),(1760,9335142502161846821044),(1761,8855401009271242760281),(1762,7896044216647773003834),(1763,4612231017210728382493),(1766,544999333096521784),(1768,549492486356557853),(1769,67707446474948190558421079),(1770,131953677680751),(1771,837755300987248698),(1773,963853891262038105),(1774,1035913683047768091),(1776,544998783340699670),(1777,8486466127797655748697),(1778,133056342933615),(1779,138553901154415),(1781,126456320352314),(1782,126454307086364),(1783,648576623611994127),(1789,72543149753411655529332823),(1790,74961665921321318558793817),(1791,1080966173405634672),(1792,9150666047630171045977),(1793,1116994970424639603)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577934 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bdc063837305c9 0x31e04b806503ae 0x2bdc06385e31239 0x19604b806503ae) (w 0x1492063c1fb0b3d 0x18a41b981fb0b4a 0x177431c89ed1ae6 0x2eb428284230c7e)) (q (w 0x248c0eb803b17a6 0x1f5c6b9427d812e 0x9f41f782cd8bba 0x248c01d8bad17a6) (w 0x2eb41668bd284fb 0x1672166c9230076 0x9f42a282cd07de 0xed459f80971246))) (q (q (w 0x9f6032863d175a 0x9f42b08b211759 0x248c0eb803b17a6 0xee04b863f0c7a) (w 0xfbc4e3836d11c1 0x12bc25c84bd0a02 0x12b425381170232 0x1c4c3b0881f076a)) (q (w 0x17bc12287d902ae 0xec52e85db0ac2 0x18f4034809700ca 0x201c06a8a5e822f) (w 0x1bd42ef85dd0f4e 0x176c08b883502b6 0x2ae208bc0650076 0x1f5c3ef41198b92)))) (q (q (q (w 0x31543ed85dd0f96 0x14041f786330a3e 0x28c3ef41d78232 0x2974032851f0426) (w 0x25c08b81d7095e 0x28e211803b00d2 0x1d5468087d71299 0x167c06383ef0382)) (q (w 0x177420a86350b3a 0x1a421180a30c16 0x28e2ed8117012e 0x23743ed8b8d0f95) (w 0x146c29b85dd0c66 0x28c2fe853d0a86 0x25c01d8a5d022e 0xdac4ff40a38846))) (q (q (w 0x28c41bd8455052e 0x812063c6430916 0x19431e84af0776 0x17a406341178146) (w 0xec051815b00ca 0x9f62f3891c83af 0xd9a166c0a303ae 0x15841da82cd14e6)) (q (w 0x18cc2ca82050a1a 0x18fc31e81170a02 0x108c03480970076 0x81208bc0a30b4e) (w 0x16e4051806504f2 0x15040634279822e 0x29542f483170492 0x56c032814907a6))))) (q (q (q (q (w 0x143401d8423012e 0x28c10283b50b4e 0x19431e8c41095a 0x8141da827906ce) (w 0x28742e7843b082e 0x28c23b8377012e 0x31e21181170076 0xd9c063859503ad)) (q (w 0x28c2d3850d04f2 0x9e41b3827d012e 0x27f446e40c78146 0xd9c06385010c56) (w 0x1a423b837704f2 0x108c04b803b0146 0x28c20280c7822e 0x178c3eb891c822f))) (q (q (w 0xec034850107de 0x8141b380c715ee 0x247201dc1170146 0x12bc2f183b518f6) (w 0x19431e82050076 0xee05180c715ee 0x140420d86890da9 0x248c034803b1232)) (q (w 0x133c1c14065812e 0x344491842300ca 0xec48c848b06c2 0x190c5b540658cbe) (w 0x1c6c01d891900da 0x59432f86d502c2 0x17ac03240a39246 0x197c36a40658146)))) (q (q (q (w 0xd840b0814a8147 0x190c0a38b6b01a6 0x247401d89191246 0x1245c9406580ca) (w 0x326404f8a5500be 0x23741d58631040a 0x14042d185a1095e 0x28c20d81630482)) (q (w 0x18403a806d006a 0xddc23b891900ca 0x1a421186431246 0x29b2024c03b012e) (w 0x25c0248a5d0c7a 0x15b408c405f895e 0x1ca43988b6906d2 0x19620b84130bde))) (q (q (w 0x1b43eb85db0d99 0x14041f7841b00ca 0xec034842300be 0x1b3a02fc0970092) (w 0x140420d806500da 0x9c43ef88dc813f 0xd41d886cf0482 0x1cd427e807500da)) (q (w 0x108c321805f013e 0x25c024803b00d2 0x4c00b801880bf 0x2eb41da809a813f) (w 0x1241f785db17a6 0x176457d86088137 0x168c5e98537175a 0x904024809b148a)))))) (q (q (q (q (q (w 0x1b401a824b012e 0x190c02f88c900ea 0x17746b9405f8076 0x1b1a04dc05f0092) (w 0x245c051c06d0bba 0x31e2c686210836 0x2f6c2b680a3050d 0x4662ee87ca822f)) (q (w 0x150c08b8c8f0069 0xec439688dd00ea 0x190c06384c70bba 0x28c03240758232) (w 0x26c03a85010836 0x25c034842300be 0x2fb202fc0490076 0x150c2d14065985e))) (q (q (w 0x4540b0870480eb 0x2bcc5a781cb0d52 0x177c02f8643028e 0x108c01d8185050e) (w 0x140204dc049012e 0x35cc16c8c5518a2 0xec03484230232 0x12404b85450312)) (q (w 0x26e02485dd0136 0x17c32182cb148d 0xec0c282870bbe 0x108c04b80490bba) (w 0x16741f787d68147 0x18ac6b98bd3175a 0x624051860b0426 0x26c2ee85450bb6)))) (q (q (q (w 0x108c03480970092 0x1f2c06787de8147 0x12bc2ee80a30fca 0x26e02485d90136) (w 0x17743548af31ae5 0xec464805f0bbe 0x105c2ce40a38092 0x15b402480a30a86)) (q (w 0x1aba063c0970846 0x4c00b872916d6 0x45e26788dd001a 0x52628083ef07b5) (w 0x28c02f80690c7e 0x190c0638117076a 0x28c02f803b0846 0x2dac38a40c7831a))) (q (q (w 0x133c0a5c735022f 0x31c02f803b0c86 0x52a0ebc4230146 0x31541af85c911a2) (w 0x15b406387df03ae 0x1a42118643031a 0x124051805f0076 0x172431940c7812e)) (q (w 0x75e3ef814b98aa 0x25342e58b410c15 0x23c40eb42058b2a 0x45a0ebc501040a) (w 0x1c1a08bc1d7099e 0x43c08a812504f6 0x3154267862b169e 0x131c0a441d78a3a))))) (q (q (q (q (w 0xa1c08b83b50c7e 0x26c05180c70076 0x1a404b804900be 0x1f6a0a4c6430846) (w 0x5240eb85db048a 0xec14381170ac2 0x26c0518a5d018e 0x1a404b804900be)) (q (w 0x1eea0a4c6430846 0x176c1968d01189a 0x26c063803b050e 0x25c024814900be) (w 0xcb414341d78846 0x17c04b80c70076 0x2e22102c4230092 0x45c0eb83f10bba))) (q (q (w 0x26c063803b050e 0x17c04b80a30c86 0x45e21180690092 0x75e6cb8c4d0e0d) (w 0x4540eb84cf022d 0xa1c0a48205169e 0xec2118643018e 0x124051809b00be)) (q (w 0x1e14305403b812e 0x140431b82830093 0x1f1c0a5405f8b96 0x16403484230fe2) (w 0xec12d802309c2 0x26e1168336812f 0x26c01a86ad181d 0x165455b860b055a)))) (q (q (q (w 0x141404b85610ada 0x18dc3f987f505f6 0x106c2e485db0d8a 0x18f42808c5500be) (w 0x138452e86430c7e 0x16401187c70fe2 0x108c034803b04b6 0x59c04589d080bf)) (q (w 0x17742488d190072 0x2f6c2b0862b0c16 0x18f4120823f0476 0x13f42d184cf0c7e) (w 0x1fcc28288dd0a86 0x1a43e3805f0fea 0x16452e84230fe2 0xec12d802309c2))) (q (q (w 0x2adc30287b28073 0x15842b681c10a12 0x1f1c1098bdb0c16 0xd43fa85430fe2) (w 0x13f42d186430072 0x297402f88dd0a86 0x1a402c87c709c2 0x1fcc211825b0fe2)) (q (w 0x13842ef80230076 0x13842ed803b0046 0xd92011c0230076 0x2ef411e4039913e) (w 0x8f202cc9730077 0xe7c319405f8046 0x150c2fe85970722 0x162034c5dd160e))))))) (q (q (q (q (q (q (w 0xfa401183e3044a 0xa1c0e5814700c2 0x23142b685d91a76 0x224c1648ad9030e) (w 0x15ac5cf88c10bbe 0x182c2ee8b070b3a 0xef202cc5cb00d2 0x25e1f48c8d0d3a)) (q (w 0x25c0488081048d 0xa0c164863700b2 0x177c0c385cb0c16 0x15ac2b685dd160e) (w 0xd202cc0690b3a 0x1c7c04880818076 0x5435e40978046 0x2ef401a823f0112))) (q (q (w 0x34ec1d8802d047a 0x1774583856d0bb2 0x20204dc56b15b2 0xfa41de80071716) (w 0x177c01186810136 0x15ac5cf85d91a76 0x20204dc5dd160e 0xef40038b8b10e6)) (q (w 0x16404d809707d2 0x167469d856b173e 0x17640118b0700d2 0x1662ed85dd0bbe) (w 0x1a9435985090f61 0x8b44e640698d4e 0x6635287450032 0x13a202cc94900b1)))) (q (q (q (w 0x112c233869b1a3a 0x13d40a384b10966 0x4641f6806118fa 0xd0c1a683ef0fbe) (w 0x1f3c3ea874b069e 0x8c3948d0d081a 0x25e63e8cf28103 0x277204dc0231501)) (q (w 0x1edc40c81250666 0x176404d8d490e5e 0x16420685ef05f6 0x1edc4eb870e8147) (w 0x3102063cc7d0046 0x204205818d0ada 0x10341f78023012e 0x2c942e48636822f))) (q (q (w 0x45a08cc40b12ee 0x31a051c0590146 0x88a063c2ad0046 0x31c5a38a9114fe) (w 0x343420683ef0232 0x6ec2ec8185050e 0x182c16581cb0382 0x25dc2e485dd0a8a)) (q (w 0x31e2ef80810312 0x31a08bc0230675 0x172430582ad1376 0x28c0c4854512ee) (w 0x176c02c80810046 0x31f411740a39a1a 0xcf45208035018f 0x166c20683ef03ca))))) (q (q (q (q (w 0x52e4a881428293 0x177c0a4c5dd0291 0xbec14183130c16 0x62c2e58d0d0046) (w 0x8162ee81ca83af 0xb041028a810295 0x75c08c8bd70592 0x62c0c785cb050e)) (q (w 0x103420580230146 0x1642ed80811a1a 0x46628f82e08147 0xab468682fb022d) (w 0x20408c86370092 0x20602c80a3095e 0x8c4788a751021 0x1514621860a8147))) (q (q (w 0x25e01180968297 0xc4c30588930291 0x177c01180970506 0x52c17d83ef081a) (w 0x205204bc6310c5e 0x17646bc41498b02 0x1e7c38787b70236 0x25c18e831718fa)) (q (w 0x10342ef802305f6 0x2c0400c409787de 0xd340098017069e 0x31c01c414b801a) (w 0x21c046801915da 0x6601183ef00c2 0xef403481371531 0x29ec08381008073)))) (q (q (q (w 0x19a2034c00701c6 0x1a41de80390012 0x15842ee8019178e 0x4645928c4117ae) (w 0x102c43980350296 0x104420680a3080e 0x25c2ec85df07de 0x23f42cc8c408033)) (q (w 0x28c00c840b176a 0x6604b83ef081a 0x1a40dd88c515e1 0x4645d58bd70446) (w 0x177c0488bb50bba 0x177454840398816 0xd40a58119169a 0x25c00c803910e6))) (q (q (w 0x104420685df0146 0x52c3be401987de 0x177c31b8119176a 0x34ec02f40398822) (w 0x81c4398bbd00d3 0xd204bc5df0bb2 0x166403240c790e6 0xa0c30086330ada)) (q (w 0x2ed404881190092 0x12404b80c68093 0x177c05180190072 0x15f200cc3ef081a) (w 0x21cc0638bbd0bb2 0x6425780390092 0xfbc01185df0146 0x176c02c8081081a)))))) (q (q (q (q (q (w 0xe611d8bf48033 0x177c3cd83250479 0x641f980230032 0x176436e40498bb6) (w 0x8f200cc0490032 0x70c2a54049864e 0x19618b857080b3 0x13aa040ca6307b5)) (q (w 0x10442d040978c22 0x22fc6938d248147 0x4660308b4e820f 0x168a0a5c3151b21) (w 0x100463e41d78a82 0xb6016838c840b 0x812117c60f0479 0x16e46e642058cc2))) (q (q (w 0x91e1048296848b 0x10c2124c2fb1471 0x31bc11e424b816a 0x9c60e584f684b7) (w 0x333a13ccc230479 0x2d3c396427b8352 0x8c2bc86ca84fb 0x4c413e42cb98de)) (q (w 0xb2c403427d821e 0x168c1f085348597 0x15040d182cd8446 0x2e7a170c7551a66) (w 0x18d2172c2230b32 0x1e72195c313149a 0x14cc1724337933e 0xb962b58091142e)))) (q (q (q (w 0xd0e10d853307d9 0x41c1a1850b02d1 0xdc189895516f6 0xa1431b8c8d05ca) (w 0xc4c20a88c11322 0xb2c40482cf05c2 0x3041454169806e 0xb8418982630b9e)) (q (w 0x168c2cf89770ada 0x1f2c0d4852f117e 0xbca167c9551006 0x22fc189826304fa) (w 0x774030808f05c2 0x5a4167821f0446 0x20242f7895518de 0x2b620b4c0370596))) (q (q (w 0x11fc20682290a5a 0x17bc165880902d2 0xb20b4c337044e 0x75c1118535073a) (w 0x8f2016c5410346 0x201c0b487ed0b06 0x5a663780231b4a 0x5a413ec3550479)) (q (w 0x5a66d2802318de 0x9f2167cb430c15 0x176c13ecc6f0046 0x5a66d28169101a) (w 0x3002170c52111c1 0x41a172c59f0616 0x267a083c14b1346 0xc2e3ce814b844e))))) (q (q (q (q (w 0x1f2c18581d505c9 0x17bc1658809006e 0xeda0eac80f0ca6 0xcde34085ef11ea) (w 0xcda1a1c80f0122 0xd0c111842f1736 0x17bc40781070e1a 0xb2c404825f0c96)) (q (w 0x1d5460081e3006e 0x77416588090c96 0x160c12d4107806e 0x75418581070fda) (w 0xb843298cc9100e 0x41e0b4868f101e 0x203c329835504b5 0x5a4347827c83ab))) (q (q (w 0x25b2083c50d020e 0xd5c3634169856a 0x1554083827884b7 0x202c30b81070f02) (w 0xf3c2cb82ce820f 0x9e65a285cb189a 0x41a13ec5850479 0x305c0bd41078046)) (q (w 0x1fb2167c26b04ca 0x347c04782e195a2 0x34cc5c981e3117e 0x9ac40382cf0eaa) (w 0xb3e01187cb0c6e 0x151c2d1897705c1 0x8c401856b06d2 0x171c69988070b8a)))) (q (q (q (w 0x1d54699856f0f96 0x200c3e582cf0b8e 0x20246378037020e 0xb3e08385d90596) (w 0x31bc0118d4f020d 0xb3e16782e185f6 0x1f2c573828f04b5 0xa3c2d1425b9006)) (q (w 0xd5c19f86c7044e 0x15ac147c3690a8e 0x171440688f504b6 0x200c3ce87cb0b86) (w 0x8c08382cb1012 0xc2e167878118de 0xf3c40187cb051d 0xa3e3c086350c6e))) (q (q (w 0x89c14981d71451 0x93c63e899f07de 0x131c21c87ff02f6 0x12bc3e585ef051e) (w 0x269c15a87810c6e 0x8c63789bb0b4e 0x1e741658809020e 0x41c3aa830b1a82)) (q (w 0x2a2c17841d7859e 0x9941898563051f 0xb3c01b810703ae 0xa3e14782f283af) (w 0x1e0440688f504b5 0x2d3401c8c250b8a 0x1f2c0eb83170ada 0x41c16588090f3a)))))))) (q (q (q (q (q (q (q (w 0x75e6378023006e 0x3c2125c4390495 0x6b44ba425b8bc2 0x75c4078023020e) (w 0xe412d41ad98de 0x41c3e581ad006a 0xdc165880903ae 0x75212dcc6f05c2)) (q (w 0x20242a0880d03ae 0x201a0eac25b0596 0x75c40781d50c1e 0x96e2ec810683ab) (w 0x162444241d583aa 0x89c12d8bbe859f 0x7560118c6f03aa 0x1e742ec899f1019))) (q (q (w 0xb92083c227020e 0x1f2c0eb81d5131a 0x1e0408382cb1012 0x2fb201bc037035a) (w 0x1e9a083c3150622 0x6b63d5879b16c6 0x1cac39a8b630e71 0x2d5c084823c83ab)) (q (w 0x1e9c30d80230e8e 0x252457282f083af 0x96c2bf879484b7 0x116c2f688b3173e) (w 0xdfc1c083a10c62 0x2b6459583a306fa 0x75c26384cb11ba 0x10344a480230f46)))) (q (q (q (w 0xd7402341d78f4e 0x2b642968926808f 0x1d9c50c42cb808e 0xb2c25183c50386) (w 0x8f2170c40d0aee 0x8c24e815b0d02 0x1d1c5ab87a70c36 0xd743d181d705c2)) (q (w 0x115c28942e586c6 0xb2c56d430b8bce 0xb843a3830b05ca 0x75e3d1840d03ae) (w 0x1a6a165c3c507c9 0x1d1a170c46308ce 0x2d443a242e5941a 0xcde2f180fd01f2))) (q (q (w 0x78c5a885e11359 0x2442f08ca28687 0x19a42c0839886c3 0x185417c81cd0f4a) (w 0xcdc5d483610f56 0x245404883430f4e 0x31da1b2c799086e 0x1eac1b285db144e)) (q (w 0xd0c01b8bc506c2 0x10dc48a80cb066e 0x317412643378122 0x143429a43618b36) (w 0x18544e143658bc2 0xd9e3d285810f56 0x8fc0b589830c8d 0x75e2ec87a303ae))))) (q (q (q (q (w 0x1e7c3d78abb11c9 0x75c3d48a531162 0x17643d68a271462 0xd841b287a506ce) (w 0x1e643d187a70a32 0x2741f683af0dc2 0x7d40e689b70122 0xc461e8cb9199e)) (q (w 0x24544e480fd01d6 0x26da0ebc0070122 0x7d60488007162e 0xd8620689af0f51) (w 0x1ebc1b088f30f3d 0xfbc28c8c4114ee 0x1c1462f87990f46 0x1e9c04882230256))) (q (q (w 0x2e6c0198ccf05d6 0xd860eb81f5000e 0xf1c1d78a770955 0xbac1b08b9f07d2) (w 0x186c0198ccf0446 0x7d40958b9b0e0a 0x1c0eb810f0f4e 0x2e3c5c541d78122)) (q (w 0x15c21941f58122 0x2441f583e903ea 0x1e7c24d89e886c3 0x286c0f2803702b6) (w 0x29ec0ef80cb08ba 0x7d4219800f00a6 0x75c19b809106d6 0xf0c02b83bc83bf)))) (q (q (q (w 0xd8404881df07da 0x1e7a0fac1d7066e 0x56c21387051ba2 0x15453d810102a6) (w 0x179c3d58037077a 0xf0c0fa8b8b0bc2 0x18741b081df07da 0x75c19b87950122)) (q (w 0x77e01184f483af 0x17842f381ad006d 0x75c11289f30362 0x56c51889d6835b) (w 0x2a8c0d641f58046 0x1e5430e83010236 0x1eac67e87ac835b 0xdc37085e10bb6))) (q (q (w 0xdc5138452866f 0x176456f87aa86c3 0xcdc3d2837306c2 0x32c07c8037066f) (w 0x6b421b815b02a2 0x24321b0c1d70f36 0x1d140d684370686 0xcdc3cd41ad86c2)) (q (w 0x56c07e80370196 0xcde0d681d702a2 0x1c1419b897b0359 0xd9e25f8b2886c3) (w 0xdbe3d3836d8f5e 0xed45948aad0ab9 0x1dcc3d543778c36 0x157c2ae85050ac2)))))) (q (q (q (q (q (w 0xed430d81ab06de 0x1e9c0e681dd05d6 0x1e942c3810f0442 0x237427d849086df) (w 0xcac31b85190b2e 0x6ac1268a4d0626 0xeb20d5c7990f46 0xde627e88dd09f6)) (q (w 0x27c44f78c2700b2 0x1e8c0d5818b0476 0x1e9c1b682150f32 0x684013803306de) (w 0x9e087879b0352 0xbac3d3858306ed 0xd840138225039a 0x6b419b810f02ba))) (q (q (w 0x9e38281d70f36 0x9a02cca830f49 0x161c29141ab829a 0x17640fa41ad8f4a) (w 0xc8c01181ad0f56 0x6b42ed81f4835b 0x1620d6c3230f36 0x1660eb879b0bce)) (q (w 0xe843d4835f1165 0x117c1138237071e 0xbe417d80b70682 0x292a0fac5e705ea) (w 0x1e9c282879b0b0e 0x11244d485e70f4a 0x4240fa81d7039a 0x22c042874500b2)))) (q (q (q (w 0x6b43ca8023029e 0x9c03f86bf0356 0x56c2ee8a310e0a 0x11244d4861703ae) (w 0xfbc59f850080b3 0x1e9c21383b51902 0x16401b80610f36 0x6ae0eb80271106)) (q (w 0x161c1b9831f0f4d 0x1843cd85e10f4a 0x75c35d41ad806e 0x6b43d581ab0212) (w 0x75c013802300b2 0xfdc569402782ae 0x16601184f51912 0x1c1435f83f71335))) (q (q (w 0x141c370815302b2 0x8c0eb879b00b2 0x2402013c0270f3e 0x8f202cc3fb07fe) (w 0x1a8c0118d0d1b1a 0x1f8409e81e10213 0x36620d5c1a7034a 0x67c0d58313062e)) (q (w 0x3434498883e8357 0x8c2f288470f72 0x6940cf8d990506 0x27c20d6c1a7106e) (w 0x343418a87171afa 0x6b40d281e10e6e 0x212c351887683af 0x30443fb41f5908e))))) (q (q (q (q (w 0x54448a880900c2 0x20fc0fa8d0d0bd6 0x6b40fb81d7144a 0x6b60d581a7106e) (w 0x6b40d287e10279 0x211c3518b30835b 0x69c2ef85e504aa 0x6b40f08d0d0356)) (q (w 0x243408441ab834a 0x7ec6cc41098bd2 0x6ac141821f181e 0xa0c2ef82d4835b) (w 0xbac48a8dfa83af 0x17a42378837035a 0x20240eb82c51092 0xa8437b8d0d0bd6))) (q (q (w 0x34320d6c5e5108e 0xba435582250116 0x6ac0d682ab04ce 0x339441f41ad8212) (w 0x1aac0458935106e 0x1924084824f04ce 0x211c2f58809084e 0x2ff415541d78bca)) (q (w 0x6b40d581d703eb 0xbb460e86aa83af 0x212a084c10904ce 0x22c27c8969113a) (w 0xbcc42481e108de 0xab415085df0dee 0x20240eb81090556 0x211c4148d0d0bd6)))) (q (q (q (w 0x4260d681ab0bca 0x211c0d5c0231295 0x1a8c41f81090bca 0x7843f141098bd2) (w 0x42407b80fb0d56 0x1cdc6868142835b 0x32c0d682f9021e 0x22ec39b41ad8212)) (q (w 0x5cc11380850046 0x6b41518225043e 0x6b608487e105f6 0xa8c112804d02e5) (w 0x1f840d682f105ea 0x1a8c11e41738212 0x343401185e9035b 0x1f840b981e31ae2))) (q (q (w 0x179442386150212 0x10842534109907e 0x75e15a87c282e7 0x1ce212ac1150955) (w 0x1efa18ac7ab15e6 0x15b44ab431f824a 0xe1429a4337830a 0xd8611f8aaa8683)) (q (w 0x32221b6c46f1465 0xdde405836f88d2 0x2afa1bdc2b5153d 0xdec19f438381be) (w 0xe3606f8454870b 0x921c7c8970479 0xad45e243318662 0xe76230860a8733))))))) (q (q (q (q (q (q (w 0x5421cfc31915c1 0x11a427a43a399a6 0xea63318a78874b 0x87c1d5c23b1485) (w 0x8f21d6c26101ce 0x253c40943bb90c2 0xf361b98ade8787 0x3222032c4cb00c9)) (q (w 0x31dc3c043cf92ca 0xc9c39f43d38f1e 0x1221eccd2d1abe 0x21c4a143db8046) (w 0xf8e6e1881687c3 0xd43c183d901c1 0x359c39743f18f02 0xfd4658881687ef))) (q (q (w 0xfee18686b687eb 0x3222202cc130e05 0x109c26c43d987b2 0x107632b873c882f) (w 0x1de4087812b0809 0x10162f587810646 0x1b7c02b885d1541 0x22a40768b0d0f02)) (q (w 0xbcc133889902a2 0x1de4321840505ea 0x108e3bf878f0646 0xfc61f880cb1401) (w 0x17a4212c5df0035 0x190c0768151011a 0x10ac2f583f08857 0x1de418c84ed0f1e)))) (q (q (q (w 0x1dfc21184050646 0xebc65a43f18f1e 0x2cb43c0810f07d2 0x4cc09888990e82) (w 0x190c2eb88e50f1e 0xc8c3bc87870efa 0x1e4423783d2880b 0x22a406585df0f02)) (q (w 0xf4e133889902a2 0x1de40ad86df05e6 0x1de2211c4050646 0x2b7a1e9c32307a6) (w 0x15c1f3842b86d6 0x1e3c0a880cb161a 0x2c3406443e78f02 0xbe41f389091132))) (q (q (w 0xc4c18c83d30bd6 0x1b7c47284050846 0xfc43c1815b0bae 0x1df43c3877f0c86) (w 0xf4e2f283230ef2 0x19242f5891b0f01 0x17943c78793097e 0x1ddc087812b0e06)) (q (w 0xf9e01283230ef2 0x3fc3c0892113f5 0xfc63bb8be70eee 0x177c3c885e90009) (w 0x6bc5858b1b1abe 0x23444c85f504ce 0x190c1f88a7b02a2 0x1ddc3be83230ef2))))) (q (q (q (q (w 0x23458a8898835f 0x54c0768a7b02a2 0x1df41e983e7035e 0xc8c3bc87770efe) (w 0x6be1938325004a 0x6bc19280270049 0x2442f58ca287a7 0x9340e08cbe87cf)) (q (w 0x88c4db81dd05da 0x32bc48a81a5199e 0xf9a0e0c091176a 0xbba0e0c1c10bd2) (w 0x177c24e43e793e2 0xef464683630e8e 0x70462f8bb31536 0x24545da85eb0262))) (q (q (w 0x24520e0c09102b6 0x19a21f8c15712f6 0xfc42f582d90512 0x7042f287c10bd2) (w 0x43c04886490646 0x17ac49541c1922a 0x14c50b885f126a 0x24540e0800700aa)) (q (w 0x241433441c18122 0x2445da8ace87e3 0xa9a0e0c1c101fe 0xf4a202c13303c6) (w 0x7060d780250382 0x78c1f082a305f1 0x2ed41e98caf0266 0xf860d780250122)))) (q (q (q (w 0x108e0488bb51995 0x37142118cc7142d 0x3b41f087b705b2 0xf4c19180cb01fe) (w 0xf860e081af004a 0x12211c00701c5 0x17a42ef87c312f6 0x2454321832302a6)) (q (w 0x2ecc0d289b68863 0x10c40b58129024e 0x1edc0488915176a 0xbb465f44318646) (w 0x5ac0d28ccf0542 0x2434098812b1766 0xf4c1f089150862 0x6bc0128091176a))) (q (q (w 0x24d4071416b8382 0x274111405380a6 0xfc449a81a706e2 0x2ed407d80ff195e) (w 0x27452b40e38122 0x17ac6e240ff8422 0x2fbc606870715d6 0x2620e0c323034a)) (q (w 0x190c1918c0d0bbe 0xa0c53383ce8423 0x177c5a582d5050a 0x2062142c643197e) (w 0xbb414287ff196a 0x89408781370bca 0xebc0e082110012 0x8441c48091122a)))))) (q (q (q (q (q (w 0x28145ca85e9122a 0x34d411c809d0482 0x3fc0aa815902ba 0x2ed407189150122) (w 0x2740e08222813b 0x24540ae815902aa 0x94048816b01c6 0x105204ec3d3035e)) (q (w 0x11bc4b487fd1732 0x177c37485050ff6 0xab415084f90fe6 0xbb43fc8cbf0bd2) (w 0x69411285e5039a 0x193432481311766 0x17ac3f687f10f8e 0xf4c19187b30fea))) (q (q (w 0x54404e8025035e 0x107c28040e3804a 0xd8c1af8b270b3e 0x19240648b9901ff) (w 0x17943fc85050c9a 0xa8410b81cd0fea 0x238c0ab8b0b06f2 0x190c2ef87fb000a)) (q (w 0x22c2f58393040e 0x29f40e381c50f8e 0xa7460381f71322 0x28ac2f487f30fe2) (w 0x1ecc0988267035e 0x941e98323013a 0x274071808b0ea2 0x9448681af004a)))) (q (q (q (w 0xc8c04e87b3035e 0x3dc202875081c7 0x2743d980e301f6 0xc8c01281af07a6) (w 0x940a08d0c804b 0xd341a783ec804b 0x38e59887f8813b 0xe5209bc40d0761)) (q (w 0x9411e416b8a8e 0x7060c58c14835f 0x15d2108c8e7058d 0x2faa11ccc8b0382) (w 0x273c4214285862e 0x192431e8894858f 0xe562a285a286c7 0xf3e4038ddb08a1))) (q (q (w 0x3d21e9c4691b99 0x2cec4b940f58266 0xb3e19782ce87c3 0x11a197c329147d) (w 0x19740024047874e 0xaee32f82ba800b 0x15da1f8c5df184d 0xec450444058762)) (q (w 0xe464a48390883f 0xd2218c9031881 0x29bc01244339512 0x10ee0c886588873) (w 0xc2a0edc16f03b5 0x134029430b8bba 0x14e11c8572809b 0x328a11ccacb0049))))) (q (q (q (q (w 0xc8c4d044478122 0x116e0998afe88af 0xb222ec3271ab5 0x19942c9402d847e) (w 0xf5e31f83d688c7 0x25a0b7c16f03a1 0xca401040978b06 0x74632f823c8043)) (q (w 0xcf207fc0ff14b5 0x17bc00243298046 0x11de32d8878800b 0x1da026c0070099) (w 0x21422d407786b2 0x9e6164827886b3 0x5ea164c74d006d 0x1bd421089710b72))) (q (q (w 0x112469d863d079e 0x8044c443cf9086 0x10860478d1e8403 0x214222dc0eb1839) (w 0x1baa240c8430c1e 0xbcc17d88831746 0x122e4ed86490c7a 0x186c69d85e11069)) (q (w 0xdac5cd8d5506e6 0x17646d5846f08a6 0x220c06a8d3b0266 0x186c359448d93b6) (w 0x124612882f0891f 0x122e245848d0dd5 0x220c324863d0921 0xf3a246c6eb13b6)))) (q (q (q (w 0x7e46128dab0572 0x1f7c24682eb03ce 0x122c6c48d3b0c36 0x1bac4ed888301aa) (w 0x94417942b98266 0x18f437588830572 0x2252128c9db0c92 0x192431e82f305f6)) (q (w 0x17646d589db1106 0x4c424742b99a76 0x18f430d8d50879f 0x5ec12586368917) (w 0xad41228d891a76 0x340ad8d5308d2 0x112415c82eb079e 0x36ac4ed888304a2))) (q (q (w 0x91669d81e30bb2 0x22c4f9861b1299 0x4cc1e783170626 0x9146c482f905e2) (w 0x92e2ec845c848b 0xe7c15cc4690915 0x354a1cfcdab1b12 0x3094128839f02b6)) (q (w 0xa3c0fc8d891a76 0xbec1b1439f848a 0x34ec2ec8dab073e 0x92a1cfc9db1106) (w 0xd44ed8d3b0c7a 0x56417882fb0c92 0x9161288245073e 0x5ee0bd83530b6d))))))))) (q (q (q (q (q (q (q (q (w 0x1f7a122c2451259 0x1d343d6424b8c36 0xd4e15a872284a3 0x1cd21cfc237188d) (w 0xc64456448b8c36 0x24b46c48acd0e2a 0x91424589db1106 0x89c54342458c36)) (q (w 0x123e1e38638891b 0x276c12285e3006d 0x46c38742459a76 0xa061408a428923) (w 0x1eca201c3190805 0x18ca249c72b024a 0x454382449b9692 0x107620e872e893b))) (q (q (w 0x1cea053c273014d 0x75c3ca427386a6 0xfdc20e864e83af 0x1efa1fbc72f0e56) (w 0xc343e2441d888a 0x26da222c93d0e0e 0x8fc1d544a38352 0x1fec2c3883a8757)) (q (w 0x12e62f18d3a894b 0x36b225ec61b1049 0x91413488830332 0xdc20ccc92d1a76) (w 0x37c3994269881a 0x216c33843718f4a 0x8fc1ca443d887a 0x13662ec8d3a872b)))) (q (q (q (w 0x7bc0ed44e19b4e 0x11617182db008a 0xdf44bb8051140d 0x7be0e68bae80a3) (w 0xda171c1a90449 0x15ec41044e58bce 0x132c26388dd0162 0x160437a40b1925e)) (q (w 0x31b46f544e98de6 0x12ac0b3811b122a 0x37b46468035191e 0xe845958631177a) (w 0x10341d888dd0702 0x131c26784af04b2 0xebc1a686450c9a 0x37b2082c6a3020a))) (q (q (w 0x13a40ad813904aa 0x191426784af020a 0x9543994105875e 0x1c5c5b5873684ab) (w 0x18432684cf04b3 0x2184082885f0122 0x1e921c0c0b110aa 0x12a449c85e50e9a)) (q (w 0x1c4c4028733022a 0xdf404883810af6 0x215443080b110be 0x41432284cf095e) (w 0x28145b581388703 0x1845de8ded006a 0x1934267840d07d2 0x4161f98381020a))))) (q (q (q (q (w 0x95632282550e25 0x132c1f9840d15b1 0x15ec12c4381820a 0x193426784af04aa) (w 0xf941d78861172a 0x2c420483eb00c2 0x2c61c08855020a 0x1ef2082c00715e1)) (q (w 0x1e9a12ac7bf0af2 0x46c2554259858e 0xe061b98992858f 0x6240c683b10499) (w 0x12a6180870a849b 0x50c06f87110f35 0x13ee2c1894c89d7 0xd741af85d51509))) (q (q (w 0x2fd4024876e89ff 0x7fc0328d3b0046 0xc5c31c856d09fe 0x126c2ef85d506b6) (w 0x17a435140498316 0x18e42b6804900cb 0x940344049862e 0x1242f480b107aa)) (q (w 0xc5c0c58dc08093 0x38e01280e286b7 0x1e2c3c083810f21 0x1a41938be90f12) (w 0x2cc21c0c5eb051a 0xe04423878d064e 0x177c152821f01c6 0x7e417882d30046)))) (q (q (q (w 0xc5c024835b03fe 0x177c2e940498bd2 0x1262f283170092 0x38e69d82650489) (w 0x188a0fcc4d1118d 0x30a43d341ff8cae 0xd6e6d9879e854b 0x8945c580330209)) (q (w 0x74c16741058122 0xb3e52b8a7a83a7 0x139a1c0c3f91901 0x282c07f449b87de) (w 0x73410b81c7098e 0x158c17c82d50192 0x17bc6f18969107a 0x56c2f5864d0c92))) (q (q (w 0x28ac156826702ae 0xed42f2883902a2 0x34340988835004a 0x1eec61883270f12) (w 0x221c41e40c98646 0xb141608d010092 0x9421380c91076 0x55c38985eb100a)) (q (w 0x20d42f288391456 0x30c419387891a1a 0x243435283230f76 0xc8c3dd83270f12) (w 0x43c5cb40c99a1a 0x17940a88939106a 0x9432480c90116 0xc9c3c485eb100a)))))) (q (q (q (q (q (w 0x2c7a064cc311a1a 0x11a449f42c188d2 0x8b40358020858b 0x202c19786f88043) (w 0x23c4140406b8e72 0x20ac2b388008503 0x134669d85170a22 0x34ec01180250359)) (q (w 0x6b62f483d50bca 0x201441d83a51025 0x942f4803a874b 0xf542f28d3b0046) (w 0x13fe1e383bc8077 0xf54012803b0069 0x140e45a8a948077 0x210c40a8d9d06dd))) (q (q (w 0x17c01183a50b02 0x1d6428183ef081a 0xec0d6808f0bd2 0xf5401285e51a76) (w 0x34ec012805f06aa 0xe962f483d50bca 0xc4c68085811299 0x9428c805f0862)) (q (w 0x2e7a281c00d07aa 0xe94281824d00ee 0x1d642f485e51a76 0x88c11f8ccf03ba) (w 0x6b401d808f034a 0x276c02f403b8bbe 0x13fc20f41ad8d46 0x1f40038759152a)))) (q (q (q (w 0x34ec1dd803b0822 0xf5401280230bca 0x17a40d6424d8bd2 0x1f412681a51722) (w 0x177c1ea80250076 0xa601489b08077 0x13ca03ec9770a25 0x2240e741ad800e)) (q (w 0x14e46c541cf800e 0x3dc07d86ae849b 0x13ce2bc8714874b 0x78c58944ff931e) (w 0x204a281cc6d06b2 0xc9c5f345079b6e 0x142e01388728a13 0x14461928d0d0bd2))) (q (q (w 0x554489844d186d 0xf646af451782ae 0xf660a9864302ae 0x14a619381570f05) (w 0x1b040ab844d0f6d 0xc8c012864302aa 0x3ec0a8444d9a1a 0x2d2c00d8cc48a67)) (q (w 0x54c48580cb0bbe 0x1c0f18157144a 0x14e62f5812b0c86 0x10922a2c3cd0d4d) (w 0x4ac0a8808b0c86 0x10966868511089a 0x20646e985df1695 0x17940ab84250ffe))))) (q (q (q (q (w 0x54c2f5802507aa 0x17942a244259a1a 0x32c07b80fb121e 0x113429c8025084a) (w 0x11aa212cd0d0a22 0x190c28b444d896a 0x204a235cd0d004a 0x14444028643089a)) (q (w 0x10940a986f302ae 0x1444686846b0bd6 0x19341ef8150884b 0x1136443802487bf) (w 0x941da837307bd 0x109c22643df9a1a 0x243c2f286b30d4e 0x113668680fb01ee))) (q (q (w 0x4f417c82a30439 0x4c04281e30266 0xe92009cd0d01f6 0x18846868013089a) (w 0x105c3594013884a 0x99c35288bf0d4e 0x86c0a8421d849e 0xbe458589910556)) (q (w 0x34342f585e5043a 0x33542ef86b0843b 0x87409885e50d4e 0x188468684250a22) (w 0x88a10ec30d0026 0x190c15582ad0932 0xa8e686808b034a 0xc3415182ed0449)))) (q (q (q (w 0x4c10e808b034a 0x87404581511a1a 0x1c5210ec0131a1a 0x1c4c2f5870d07be) (w 0x1c645b187148547 0x1c34151810f0bca 0x17ac009890d043a 0x144468680250c22)) (q (w 0xc946868027084a 0x1f042dd8be48027 0xc8c00988930bca 0xa8e0ad8906843b) (w 0x190c308821d0c4d 0x4c22283231bae 0x336a009c4250c42 0x1e3c4a2870319aa))) (q (q (w 0xc9c06386210bca 0x1424063421d8026 0x336406343a5864e 0x12d429443df864e) (w 0xf6410e80131a1a 0x4c10e83df0892 0x135c3e140139a1a 0x8c58e88fd1146)) (q (w 0x27140e68da70e76 0x47210ec7c305ba 0xc8c0a3814300ce 0xf6604486b085bb) (w 0x1fe204cc0991035 0x343419e43df95a2 0x109609886a6882f 0x18442085791679))))))) (q (q (q (q (q (q (w 0x24403f8ce30ff2 0x11ae009884e889b 0x1eac29987e50279 0x113427c413d864a) (w 0x78c0cf8d710556 0xc9c192878f0f56 0x11ac2b18a7d1a1a 0x20b417982f903ee)) (q (w 0x7de19187c10fca 0x113604580850d4d 0x3b442684390df1 0x11340a885df0196) (w 0x99c40585e91072 0xc943c787ab0bd6 0xc8c3e08d0d064e 0x11345ac41f783ee))) (q (q (w 0x4cc3c787ab0d4e 0xbb46868327064a 0x2ce19187c10166 0x227427c443983ee) (w 0x4c0d28cbf109e 0x1e3c3d586a7089a 0xc9c19281330262 0xc8c3e0882d1a1a)) (q (w 0x7de21c81f70b1a 0xaac0e3849b0b45 0x54411f819f00c2 0xd6418b8d7117d6) (w 0x11ac2b182f305f2 0x1f9441685e91072 0x1eac2f5880b004a 0x7dc4238d0d064a)))) (q (q (q (w 0xc9c3c783230f82 0x10541da8a0a8873 0x89427c8841039a 0x4c0d28cbf109e) (w 0x4cc098844d0d4e 0xc943c787ab0872 0x1934324882d064e 0x343419187c1004a)) (q (w 0x882059c0b3082b 0x11341d5813d05d2 0x1f04416826704c2 0x2cc20a8d0d0646) (w 0x1eaa059c1f7108e 0x1e3a059c0b3064a 0x8f4059c0b3064e 0x7de1c586a6827b))) (q (q (w 0x34ec20ac0230279 0x1e3c42085850873 0x50c05284ac88d7 0x17a43d540a5823e) (w 0xd9224dc0df0933 0x2e4436944ad8b36 0x1fe426e849f108e 0xa226ec02308d6)) (q (w 0x202c62984dd151a 0x11ac04580fd005e 0x3f60d9802309da 0x114c1f7836b1729) (w 0x8c065846b09ea 0x1a9c07c880b18a6 0x137627681b301fa 0x127c36984b71539))))) (q (q (q (q (w 0x314c26e87f91912 0x3f435380f91016 0x3f601184ed0366 0x1c3f2882d0a05) (w 0x3f607e846b0266 0x379449a85e70205 0x22411e810388d6 0x3c00380230166)) (q (w 0x3f469d846b03c6 0x34ec01180b3071e 0x1a9c5d48ad681fb 0x4f444b8de504f6) (w 0x34ec011846b0fca 0x23e40748674827b 0x1c6442685650df2 0x158c18885db109e))) (q (q (w 0x2b43f28ba90166 0x3a617d80fd0d4e 0x15040d1823f0599 0x7740748bea8367) (w 0x211c0d98c6d08d6 0x143444b8de50af2 0x1f94235813d1082 0x8f407e86a7015a)) (q (w 0x3a669d80230166 0xa429a859b108d 0x143444b8de50af2 0x30f401780311082) (w 0x3a411e802f88d6 0x3a669d80230166 0x24d42f3815b0201 0x225c6f280890206)))) (q (q (q (w 0x78c00780e91032 0x3a669d841508d6 0x3f642080b307bd 0x176c3d588951099) (w 0x8c21c8de50bd2 0x1a9c0568c6d05f6 0x11ac05987e501d2 0x2cc69d805f005e)) (q (w 0x15e40d98846815b 0x1434420889717d6 0x2faa074c46b03ba 0x15e442381b30476) (w 0x11ac2868841112e 0x8a429e88ae8207 0xc4c142413d881a 0xb3630983dc850b))) (q (q (w 0xe3e05983830285 0x103409e838700d5 0x11ac0b088971bca 0x2e541c7873880d7) (w 0x37940d385310f56 0x11ac2d18347112e 0x21345618de4827b 0x225c23083d50032)) (q (w 0x206409e83ef09ea 0x1eaa035c94100d6 0x89c6f285e9070a 0xb5c0598bbb00d6) (w 0x18ea035c2cd109e 0x1ac26b413d964a 0x135a166cd3b0046 0x211c69d88410af2)))))) (q (q (q (q (q (w 0x37921a3c023059a 0x15c57840e981d2 0x334239438587da 0x23f40308314819b) (w 0x34c21c3c46b0442 0xc2444a43dd8a7a 0x88c64a83ea8613 0x24d456287aa87bf)) (q (w 0x11ac44b8de50122 0x1be411384390046 0x51438c8153082b 0x2bc20a2c347039a) (w 0x24448a813103ee 0x2b448688971bca 0x4020fbc43908d6 0x46c38c81530bd2))) (q (q (w 0x51408789150bce 0x225c23581f70f82 0xbc35384391bca 0x5140878897122a) (w 0x10e423581f70f82 0x3944558414805f 0x225c48a802f001e 0x514087843908d6)) (q (w 0x2b12017c1f70f82 0x7de11381458046 0x2b463384251229 0xf7c2d1434788d6) (w 0x43c4c289b287bf 0x1eac1a387c1059a 0x15e412f81a7108e 0x88c0c988411bca)))) (q (q (q (w 0x2cc47e8091039a 0x1be4017843908d6 0x225a1a3c439112e 0x11ac21c80ad122a) (w 0xcc5788896882b 0x4c422686a70446 0x10e42358c67082a 0x7340354415805e)) (q (w 0x225c2bc88fd108e 0x1914011846b1082 0x10543e0802f0872 0x1c6420a87c10236) (w 0xb32017c34702a6 0x1ae0e687c1024a 0x179c42684b506ed 0x98c2b1884f07ba))) (q (q (w 0x1ce4011806b01d2 0x21042bc8847005e 0x225c6f2825f0d4e 0x27a2035c46b0872) (w 0x202c1b583831562 0x69c2f383ed0f56 0x1ac027808900ae 0x225c017873908d6)) (q (w 0x262a027c4391bca 0x13c10f81a7070e 0x210444b8de50b02 0x10e2027c43908d6) (w 0xe3c3d5406b9bca 0x43c01787390bd2 0x7f2027c06b009e 0x36144fa40e986fe))))) (q (q (q (q (w 0x40c0c382850622 0x7f602784391bca 0x1a9c1c584ad12d5 0x8540fe82f304c6) (w 0x202c5588b23042e 0x11ac2f485e716a2 0x13c6f28103112e 0x10e44208579108e)) (q (w 0x202c24d8143021e 0xbc39c80b30bce 0x1f02027c4391bca 0x1ce424d804f10d2) (w 0x2afc21c8de5005e 0x262a017c4391bca 0x8c6d0404f8a42 0x237c0b0871883fb))) (q (q (w 0x85637c802f1032 0x37c15a8247133d 0x50402787ab062a 0x176c42685e90166) (w 0x24342128150848f 0x1be2056c46b015a 0x64c14b80d502b6 0x13c01788190166)) (q (w 0xa16123873906f6 0xa14111809101f9 0x91c39c802308d6 0x28dc3e040fd8932) (w 0x2442068bcd015a 0x11ac2bc8897108e 0x8c07e82271082 0xbc40c81570e32)))) (q (q (q (w 0x8c69d80b3047a 0xfa45cf8bf0815b 0x9e423f84f700c2 0x20b417d830d109e) (w 0x15e4423840d0fca 0x225c01788191082 0x13c07e81030936 0xcf438c80ad0e72)) (q (w 0x8c11380b302ce 0x15e44238241015a 0x3f423588410872 0x58456286f88167) (w 0x89c01788190166 0x852017c0fd0046 0x89c01787c1158a 0x13c07e849b0046))) (q (q (w 0x1ac24c80ad0e72 0xd742b5841e805f 0x1bd42c081ae809f 0x1ba452c86f70cb6) (w 0x120c37d86e70de2 0x23a2035c4b90de6 0x9403586fd0c1e 0x1bec37986f50b02)) (q (w 0xba035c5e70906 0x12fc16340ad8bc6 0x3f6192895e8167 0x160c11e81038892) (w 0x1bdc32d806b035f 0x178c69d84830df6 0x179c42942158dea 0x11f410a8a1d0906)))))))) (q (q (q (q (q (q (w 0x6ba10ac6f10dce 0x1bf432986f50c1e 0x120c10a806b0df6 0x1bd42c0822e80d7) (w 0x1bf437d86530de6 0x14207ec44901fa 0x177407e405186be 0x27e459540fd8bce)) (q (w 0x1bcc2828d3b0162 0x237437a83b5005e 0x1ac62a86e90bc6 0x6be07e86e70de2) (w 0x5ce1da8d3b02e5 0x28c41a188630dbd 0x53c37186b50046 0x43c08d815d10fa))) (q (q (w 0x117c52484ab0db6 0x1bd41da81af02e6 0x178c69d84af0dd2 0x1ac62a84cf0db2) (w 0x17ac07e86e70de2 0x23742ee8a2f0bba 0x1bc407e8a1d18aa 0x1b8a0a7c06b0dce)) (q (w 0x4942b086d91702 0xed45a78559022a 0xbc69d86f50a0a 0x343437985870bc6) (w 0x106c35a86db00da 0x131c3a386e90a02 0x5ce03580fd029e 0x104180830703b1)))) (q (q (q (w 0x218c19d855f046a 0x28c4192899f1902 0x17742f5895f0df6 0x161c1f784490dde) (w 0x1b64280841b0d6a 0x34ec0b9802302ae 0xed401786f30a0a 0x1d1c37485e30dea)) (q (w 0x1ac07e814f098e 0x178c034406b8bce 0x1bdc2f386f30af6 0xba034c10300d6) (w 0x12cc480406b8bc2 0x176401740fd8962 0x53e199802e8207 0x5ce35f806d0f35))) (q (q (w 0x6be36a806d0ff5 0x76637b80d50f51 0x85637680d51989 0x76640b81d901c1) (w 0x1682034c0d100d1 0x8be1ae856b0862 0x1f1a123c40d07d1 0x9e61a6834f1432)) (q (w 0x153c1af83a100f9 0xa16196872280fb 0x32ea0a7c5e3029d 0x44c38d406980d2) (w 0xf1c50c4113843a 0x210c69d8a14843b 0x8c2f183d5004a 0x160402f42c79076))))) (q (q (q (q (w 0xf540128118859b 0xf540128ae90e76 0x43c57682fb0046 0x94440641198262) (w 0x1ac42f3873b009a 0x136087827b0cfa 0x108c358803b04a1 0x2034026810f0892)) (q (w 0x1cea026c04d058e 0x940308091028e 0x94574425187aa 0x94401182fb07aa) (w 0x20ec2c08842862b 0x9411e89350677 0xcf601189db07aa 0x1ac408c826705dd))) (q (q (w 0xc5419e8089011e 0x9445d88224867b 0xcf43d683d5004a 0xbbe18a82ef049e) (w 0xf5401289ab05e1 0x64c19e87ad062a 0x333c1ec8224862b 0xbbe1778119062a)) (q (w 0x15f2128c25113e5 0xf54012883b0af6 0x87c11f884916ee 0xc3c04786b10232) (w 0x232a18ac02313e6 0xc542f487ad01be 0x27cc048873b04a2 0x1a3418c871a84a3)))) (q (q (q (w 0x121440d8c8916d6 0x203437d810d08c2 0xf5401280df01a2 0x2ea414c80230156) (w 0x1fa457682f9049e 0x18460783d5004a 0x6f40c980910e76 0x27cc04786b10232)) (q (w 0x9440cf87ad061e 0xbbc06f880c8157 0x7ec39d802b0bce 0x2ea466087ad122a) (w 0x2bb417c8b2304ce 0x1fa4004800f0232 0x23c0c041198156 0x33040fd89f11a52))) (q (q (w 0x2ac3f48b2305ea 0x46402640ab8232 0x266c40d404d8156 0xbbc06a86fb02b6) (w 0xfac40687ad07de 0xb1c01981a50e36 0x19f4095822504f6 0x2ac026873b0406)) (q (w 0x2122019c0230232 0x1e41d586d50752 0xbec17c8225043e 0x2c8c1ac873b05ea) (w 0x37c4d2404d9062 0xcc439d87fb13be 0x1eb44188b2306b2 0x6c40dc89530daa)))))) (q (w 0xcc0268a25000e 0x1e6113821e809b 0x68466083170901 0x26e417a8b23043e) (w 0x1eb419882fb00be 0x2ae0118a2505ea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1035928528602734689),(5,1026919682631073927),(8,1026919682631073931),(9,1024063),(10,1026919682631073939),(12,1139547611097399374),(13,74961887142624318423302241),(16,316945899206742830834602205201),(17,129),(18,639039),(19,100067303481398),(20,114363102060679),(21,8486322025807343861928),(22,72846304045474638944657577),(23,1982578),(25,9150517408498885935224),(26,11677450286),(27,14362787926),(28,8892204445222357557421),(29,963884132261617799),(30,4612231017210057261081),(34,20272877118744098060168285864786772008),(35,15638061257),(36,1139534413333717165),(38,5030639290084841458300667825315960),(39,9335169526511208890573),(40,72846193315466752160186507),(41,8929305125891811532982),(44,117269494288329120636485649),(45,8855369493972610318385),(47,8188182590),(50,16107626607),(52,1013393482733314071),(53,1892466),(58,1121528812326690992),(59,626472622171585122908306514120),(60,96218677297201),(62,614091105863399089378906620072),(64,8486466104705159913486),(73,9187577554574280925337),(75,4722929491652240719903),(76,614090803521236674937680298104),(77,14026547292),(78,13893132430),(79,107212048482320),(81,1085497266461343889),(82,549479840630431763),(83,282270278373169389826809610246),(85,41210996957908550885876039363247145070),(86,1761394),(88,1139537164663234671),(89,563017028597145629),(99,12215238702),(100,1035951619420504127),(102,136129065463146919049809389030130734678022),(103,517972787194421327),(107,117570471175457090184601610),(112,517967289367846934),(113,12550840443),(115,1085468127255675049),(116,1085494517682487497),(120,76171477306276163790143656),(121,7932973744041330139274),(122,842260551895662620),(126,14315123814493904764994),(127,344406966300786559325241626195153539817615),(128,963870386017198219),(129,2039922),(130,8486434619096563007647),(131,68915745429563624255717533),(132,1080966727188471920),(137,74960263707529945312223259),(139,4161241144),(142,117570471193471488694116358),(144,544999334170386488),(155,132506520920271),(156,126454441304094),(158,626471413061289044948746207389),(161,34086941048854),(162,3691380761),(163,34086941016078),(164,123152752238688),(165,11879260215),(167,968306909193363482),(175,2434136767347830231678982132613144),(180,66524614721591),(181,4888637664059896185937870126973097),(182,10847144907794660253719),(183,20605305834445075151186452002658992134),(184,67077927485475),(185,7600878292668978028559),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,9150684072474041794738),(190,2515266397298923014271456770277404),(191,873791246241448070),(192,873793445264703622),(193,873797843311214726),(200,107214464712872),(202,932332544376094855),(204,126452091969575),(205,10846928735012546469894),(206,98531217830747915955060808),(213,63229301448766),(214,932347389729431687),(215,9150512881256066441231),(216,1035927981128999046),(217,8892371099300633370793),(224,9335142475223409205418),(229,963870386419859479),(231,8486434621845811880075),(232,67078330368062),(233,3948067134974747607087),(234,73147612856879250577539098),(235,1116994974383554617),(236,594278925418180404388435787863),(237,262473513392659557448776220682),(239,6510280784),(240,8855279415932480438384),(242,8486466158038588162219),(243,95669055742090),(244,102266125508746),(245,12483256435),(247,94015425626191),(248,932332544376094865),(250,56826413428427738337034390),(251,11878719513),(252,1139544310683238557),(254,4026982425),(255,4612235521360850067548),(256,138554371571901),(258,62128917282833),(260,34088149114895),(262,9003105606939358675099),(263,576527830096666686),(264,596756016009261034817843495081),(265,626472924550663518752385728706),(266,599230686755913535758472503351),(270,8892398120348642025670),(276,1085495068646301872),(277,1139540463197847709),(279,9335137981520191914160),(280,968387730009702535),(284,58829375528986),(286,70376932360254),(290,1458299),(291,1085491219147604110),(292,12684582968),(293,1597563),(294,4464621029226963460151),(298,131953878491194),(300,9150404786067977257008),(301,73449918319471875046326406),(302,11289668611578937106450),(303,1040445325188653191),(308,1085491219147350155),(309,1099011912359174291),(310,75264524556531677361733805),(311,1089971177462849682),(312,7896026205551488917518),(313,1116992773749678110),(316,132506252238926),(317,1040445325121503367),(318,576527829693874223),(320,1139531664017686696),(322,819741997559889934),(323,9335174030106943537182),(324,914297802283737114),(327,846779546229653676),(334,842274847426166938),(336,12416393279),(337,74961702814812763639717946),(338,1035927977571672118),(339,842273747041992855),(348,702629169955872855),(349,66524614565905),(352,114907086069847),(354,66526963753040),(356,963870379506655258),(357,995409880751382726),(358,67077390786622),(359,936862532618076299),(360,14429921343),(361,16107815023),(364,14362820694),(365,549472143847866410),(366,117570471193471488694075409),(367,284759458443721495151372623899),(368,123314123386405015691821122),(369,1040427732599685255),(370,596756016009297069663049056450),(371,549471593488007194),(386,563016481592795165),(388,8295822478326986686161850661666850),(389,1085486821638013135),(399,1080966172666748955),(404,4161241136),(405,1139540460647653546),(406,3959676942),(407,47830836396057),(409,517946946456313882),(411,9335169526511208628397),(413,136354877866095),(416,8560329705973458714759),(417,56523997470041351514079371),(424,463044889506092206454371106879),(425,819742001720664094),(426,126458199400534),(427,66524144853009),(429,8264961087021922312218),(432,1085494515534741673),(433,67628085772343),(434,127558852591782),(435,563008782595235866),(438,544983388365709337),(439,576527279267217495),(440,8486322015906839584791),(442,563008782595252253),(444,626467785988668796628127727752),(448,508965587066691598),(450,113812742430862),(454,391858252256043039),(456,8486466158589753508040),(457,1035945575865442438),(458,1121528812326477993),(460,5866753749205015011385),(462,1121530463204606041),(463,62126568177681),(465,6936818032266620067982),(466,11677876287),(469,8892357563211104788655),(470,596756014607177867081553363110),(472,16175112400),(475,68723637944349),(477,8855473078960982540350),(478,13691871370),(479,517946396431851546),(480,576527829022908442),(481,1035951067315855456),(484,111611974123661),(486,517970587835555862),(487,6899798441129537486971),(489,544999333096513592),(491,4501505506876257329178),(493,8188182575),(495,72845455409661261185933454),(496,9334903783343110029358),(497,8855446079355061403737),(499,56523849896099208473297038),(504,1121499673859096746),(505,15436726383),(506,1080987069696835665),(507,9298167932726447046686),(509,702640715096104976),(513,76473524082046261934661766),(514,1135039612819579088),(523,86870009020464),(526,8855274886487618084889),(527,9150670557827942711496),(528,932341891634372743),(529,1035945575932190859),(532,8412728726838417309849),(533,109409125195798),(535,136355079839911),(536,9335115465721481019580),(537,9150548926543679635502),(539,6899902026121131114550),(541,8412526041763293757582),(542,72846340947973834647601346),(543,69521389052606440527167682),(544,1094478076094660755),(546,138550948626493),(547,69521130766646066038259846),(551,48384350765126),(552,48384350765078),(553,48384350666774),(554,47834259308566),(555,4722803382616873984031),(556,1085497266528034875),(557,788217356300263559),(558,9150404794865546657839),(561,4501514514075243495480),(571,549505682576826430),(573,576523981403512891),(575,9335169527061703041229),(579,9187505488733838868674),(581,10604208158),(582,96218407903247),(583,1139531665762771132),(584,1008892084880891931),(585,927843788423544859),(590,819740897712529435),(593,8523233527801301778567),(594,1117019165250486383),(595,67076383981642),(596,927827290380279867),(604,1761403),(606,1876091),(612,8412728729037172129949),(616,16242098277),(619,70376932360251),(620,2039931),(621,74962255829776474208657425),(623,436879402505281550),(624,12483256440),(625,16175112241),(626,15503638614),(627,463918595744325646),(628,126454038650904),(629,62266394973562412032319514),(632,63228093325386),(633,85769491177500),(635,2080555022),(636,68915671633582329186009230),(637,810742502201876559),(639,5755947164180303822876),(643,8486511163792654278743),(645,100066228953142),(646,1982691),(649,9150670554527931424966),(650,2535581007851665260734022372622370),(652,15906513073),(657,70376462598203),(659,123159127646304),(665,824246153319137415),(680,1117024664621220008),(689,1139513522210095258),(691,549502933931933783),(702,133049497796670),(703,70376127029307),(711,37783396492999086425514072),(712,9187577559522083152025),(727,4612235524110098817074),(734,123160135016604),(735,8892393607397393285175),(744,1135043461982863577),(745,9335169527061702738093),(782,102266796204086),(800,1135020366264647741),(803,73450656103665879947215002),(805,1135039612752101545),(808,58639802126322834567553158),(810,8264789933743407562799),(819,14351864145614343323654),(820,8486466158039661658246),(821,14315123789751604543522),(822,14942159955973921529862),(823,15089733908562725388294),(827,626456299680560257235109888134),(828,14499591230488700059682),(829,1139544862318362829),(830,9150427321111833264248),(831,3187015),(832,12215107647),(835,8892393620597372199057),(837,3219763),(840,626467483757213892971505246412),(841,7158178969948368552070),(843,4612235524110098858013),(844,58639802121816484214194232),(845,15052993570294320398402),(847,2068998919981883390543564107759622),(849,16108011631),(850,1035908187906162790),(853,1080944184179867760),(856,1116972981198831736),(857,80273610948714),(860,9150666047622251733039),(862,1035908187906162799),(885,10201554968),(896,1884387),(900,69519064343934264601337886),(930,819735405792378934),(931,1085491220020134095),(934,47832447049754),(935,50582501416991),(936,927821796849270862),(938,963869287847886934),(940,1085481323139809415),(942,8389402712),(943,36573806509518714615291935),(945,7637794320262058107023),(947,8597119600884155211944),(949,7637740263871517638790),(954,1135006073687965820),(986,9150593984536695742522),(1038,9298167937122211668057),(1066,131956832059503),(1067,60480119693379),(1072,131956831797359),(1073,70372502659089),(1074,9150621011629736509529),(1075,436896996570619935),(1076,3959676950),(1077,9150422816960100966422),(1078,67706302975003145121497238),(1079,1008908577555079195),(1082,68724979916829),(1083,68727195156542),(1085,66524144877606),(1089,12214820918),(1092,66528037232687),(1093,1080949679992873053),(1094,1080949679992578107),(1095,136347495817295),(1096,837770144125821017),(1101,63227824889926),(1105,136353267253359),(1106,7637848342013284106256),(1107,8965991420966902775942),(1114,76171477306276165937881288),(1116,1085497268139466959),(1118,1139513522008596634),(1119,963850593868234838),(1121,76168193357941247314985006),(1126,16912957563),(1129,138552290541679),(1130,1134987379708313724),(1131,1008886590141939808),(1132,113261912383542),(1133,563016481593212990),(1134,9335079445721964413122),(1144,16980418780),(1147,9150593984536427307062),(1148,68725987016733),(1149,1117015865104793657),(1150,932341891634380959),(1151,563016481593065532),(1152,14315123807345938333762),(1157,788217356300238987),(1158,842269348257251467),(1159,824246153117778006),(1162,932341340804694166),(1165,549502382632525850),(1167,9335137992517120303182),(1170,6510280733),(1172,68727060914238),(1173,1035945575462789254),(1174,1523835),(1176,576523981403512894),(1177,131951999442974),(1179,1035941174596984862),(1181,113260301770782),(1183,66526963761232),(1187,138548934950973),(1190,98967590600810),(1196,16107036775),(1198,16107552879),(1200,123152752181295),(1201,123156980162656),(1202,138553498763357),(1203,68725986902042),(1205,1040445877024571527),(1207,1116992773615460380),(1211,8892357580805304344770),(1212,9298244482376448442537),(1213,102265051635847),(1215,118761685803158),(1216,66526963794000),(1219,131949046661206),(1220,138554371571884),(1224,102816753819802),(1226,136346555850807),(1227,131953073455153),(1228,9298275992726473170974),(1230,70372704059421),(1231,8120623152),(1242,544965794837291033),(1243,837765749099577482),(1246,25840603807761),(1247,391843957598208031),(1248,136349642858551),(1253,68727597850653),(1257,96216797241383),(1258,846779546028318867),(1260,517946396499173414),(1261,1499259),(1263,355818457503285265),(1264,136352528539703),(1265,36876702128283715625492562),(1269,517946396499173398),(1272,103915594293390),(1273,96218677321870),(1274,6510313560),(1275,837765749099683982),(1277,83020846137431),(1278,1085497268072218825),(1282,936862535503962271),(1283,1085485721589465289),(1286,8412728726839155589314),(1287,9187505493132019597506),(1288,136351858401432),(1289,14361845782),(1290,576527829694210110),(1294,8892357587952331268290),(1299,9150548930945954291766),(1301,6899911046515867771027),(1304,136351656902713),(1305,396364600662482969),(1306,562982392370028570),(1307,70372703993885),(1309,6715398548333900587023),(1310,109407313256470),(1311,391847254522282009),(1312,8597218666330316988586),(1313,1026919683100868776),(1318,134702725243050),(1319,4058747614811778531342),(1323,114363102093451),(1324,5132046386344455527119172654457026),(1332,68915671611059932532818076),(1333,1117024664621293736),(1336,131953073193023),(1342,1026919682631098536),(1351,9150670557827942441133),(1352,8486466158037782855851),(1353,563017027590438943),(1354,114363102478471),(1355,4722911482202070376473),(1360,576514084456497177),(1362,517970587902730319),(1363,130307229155533),(1364,842270998531358858),(1370,544999334170386520),(1371,927840490828922958),(1373,1139544312227045589),(1376,66524614721561),(1379,8389091376),(1380,752164363649351735),(1384,70375925473342),(1386,103366642786331),(1388,114363102494918),(1393,7583760431),(1397,53332220043293),(1398,103366643761299),(1400,113812742193290),(1401,47832447049742),(1412,74959009283906837427200087),(1413,9298001285247925452954),(1415,1139544860908806301),(1416,7158129430352400441490),(1419,932336941617201287),(1425,102816485294234),(1426,9335079443521531822237),(1429,132506990485703),(1431,833262149740863630),(1432,70376462598206),(1433,1089975025887764626),(1434,8929066404872709161106),(1435,932341891634348167),(1441,9187505488733100589209),(1442,1139547609687875765),(1445,1117015867252736089),(1447,34086941048846),(1448,8929066404873044705419),(1450,76473561164708136510693570),(1451,119309226336310),(1453,4612235520809684410394),(1454,8486515703133926711498),(1455,549492486356312090),(1456,9297969755651815989363),(1461,34086941073422),(1463,1121528814205870288),(1465,968388282987151561),(1466,1135039612819472587),(1467,1094477525197996179),(1468,53331817357341),(1470,927841586246377526),(1471,1049465718582927530),(1473,8892380109248801398926),(1474,119311374639250),(1475,1085463729074946190),(1477,8486322025257252274310),(1480,1085463728604979342),(1481,7158183480145401471146),(1482,936862535235526815),(1484,8744306190573187645482),(1485,932353986262196362),(1495,58830449401898),(1497,7158124910807975280774),(1498,113812541137055),(1499,1135044011469701289),(1501,549472143847800858),(1502,15435948079),(1508,1135039611141693582),(1509,596756620066319953411897024646),(1510,1040445877024710791),(1512,14832722058),(1514,1049465171377447046),(1526,8412526042313250930856),(1527,463042471359269038271310643263),(1531,810742502202261534),(1533,9335169527061367193780),(1536,1135039612819210412),(1537,851276548451590279),(1538,842260551761551502),(1539,846779546565034131),(1542,8264857502583775559738),(1549,9335169526511208620205),(1551,842269349196808334),(1554,1139547611231781052),(1557,69520097334598938997153850),(1558,1139513522210095274),(1561,819754099772031039),(1562,138550679928895),(1565,70372435501073),(1567,8892141388779454971934),(1570,837766299459616934),(1572,1121528813870096557),(1573,7932924206644854997131),(1581,86869069840414),(1582,128104850071694),(1583,113812943519882),(1585,6899884020519520125071),(1587,842269899086880907),(1588,9297978736457355091994),(1589,52896666536813259746492494),(1592,126457662529583),(1593,76473598022154291630325941),(1595,63227824889878),(1598,70375254491216),(1603,8892393607397393285176),(1613,16175112368),(1616,69521130766659259036942470),(1620,62871780211585455974137882),(1625,549502382296875034),(1631,6789226075725204021383),(1632,1116991675178483832),(1633,824246153319178382),(1638,1035945026109628550),(1641,103366643605651),(1643,1139543211641249949),(1646,76171477310752275358351477),(1647,86871888846983),(1648,8412557571359201657000),(1652,517962341498150937),(1658,86866720808990),(1662,544998782669103126),(1663,810742502202146832),(1664,1035926881885814886),(1665,9150404802562128052254),(1666,391843957598109727),(1667,98414411309094),(1670,1294399),(1674,13825335343),(1678,58829375266827),(1681,9597050911),(1682,846779546430816403),(1685,113259899117592),(1687,8389091384),(1693,1982587),(1698,68727597391927),(1699,626470506071704371203474423965),(1701,544983387359035423),(1702,9150287688078343987231),(1705,15033393248),(1706,13825433678),(1707,1139543211641364653),(1708,1116992772810154000),(1710,8855256872091256086554),(1717,1080949679992332315),(1723,3837386685927263756335),(1727,53330072436767),(1731,837769589873172507),(1732,2064507),(1734,16107135088),(1737,1117005969499996217),(1738,9150404814659709632569),(1740,1080962878159519856),(1741,1135039612819316912),(1745,111608819621914),(1748,102265185591326),(1749,16644006008),(1750,15436046438),(1751,138554706968699),(1752,1085497266461581488),(1761,8855401009271242760281),(1763,4612231017210728382493),(1766,544999333096521784),(1770,131953677680751),(1773,963853891262038105),(1774,1035913683047768091),(1776,544998783340699670),(1779,138553901154415),(1781,126456320352314),(1782,126454307086364),(1783,648576623611994127),(1790,74961665921321318558793817),(1791,1080966173405634672),(1792,9150666047630171045977),(1793,1116994970424639603)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577934 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c60189f31981 0xbd402688a70156 0x12943f482f91646 0x22c299404d8066) (w 0x69403c84170157 0x2402682fb1666 0x8f203cc2f50046 0x34ec0118033094a)) (q (w 0x99c3d68325009a 0xf3203cc0790d62 0x312c486880d0196 0xcc3fd8b511a1a) (w 0x13403c802f1076 0x13401984a50afa 0x19f2026c2f90046 0x55c04c40798116))) (q (q (w 0x2660118b0b1802 0x21b41bc8b9901fd 0x71c0e280990cee 0x85c603828314fa) (w 0x1341c98505039a 0x17a4508802f1076 0x28ac07b82a10bca 0xc943d682670bd6)) (q (w 0x22c04280790d62 0x193401283d51a1a 0x210c3f488310c92 0x1e4568884280f3) (w 0x8c04880998ff6 0x9144538d3a81ff 0xba08cc00f0012 0x8c568419f96ee)))) (q (q (q (w 0x26601180988343 0xaac16182bf14f9 0x34c3d686fb04ce 0x6e6065883101be) (w 0x20342f38a151075 0x1cec03c88430372 0xcc10d81dd01fe 0x22404786b10232)) (q (w 0x51c01187e90132 0x18403c80ff0e76 0x3fe26586908113 0x83a08cc2b70a29) (w 0x20439541b98046 0x7161818332837b 0x112101c5e5006d 0x1160db8257055e))) (q (q (w 0x148a0dbc02309ad 0x1794017420f8046 0x946132802e847b 0x1432132c8a7005d) (w 0x16d401742b78b4e 0xb0e011833e857f 0x9ba163c0230671 0x8c2fc426f8b4e)) (q (w 0xc3e01185fa85df 0x189218ac0230bed 0x8c63e43318046 0xcf62d385ec8673) (w 0xba19fc5b3005d 0x8c54b43479576 0xd7e2d38b5086b3 0xba1bbc023146d))))) (q (q (q (q (w 0x8c498420d841a 0xdee220802e86f3 0x15fa135c26b005d 0x169c2e9437f8046) (w 0xe1e2d38cdc8707 0x2fea1c7cc25005d 0x8c23d43938b4e 0xea60118d028743)) (q (w 0x218a1e6c02308ad 0x8c1e043d98046 0xf760118c3a8783 0x36ba20ac02309b5) (w 0x8c00d44178b4e 0x109601186988037 0x11fa21cc647005d 0x8c59844418b4e))) (q (q (w 0x5ee0bd802e889b 0x117222bc0231339 0x8c550445d8046 0x25e011809688d7) (w 0x75212dc25b005d 0x8c1b741d58b4e 0x14e2d3805286df 0x1742239c5a71a75)) (q (w 0x169c59a447b8b4e 0x7062d381c088fb 0x962201c403005d 0x7e401742598046) (w 0x86011802083f3 0xeea23fc0230ca9 0x169c26843bb8046 0x9f6011827c8903)))) (q (q (q (w 0x852011c0230611 0x80c01742158b4e 0x187415a84e0805f 0xc2644687be8407) (w 0x206a241c0131869 0xe245cd4485896e 0xfcc02f4499800e 0xc942f384990937)) (q (w 0x2b423985eb004e 0x127e192805e8933 0xbd2252c18512f1 0x17a1bdc37b0d26) (w 0x1acc3a88583079e 0x17ac21b83250ed6 0xf3e24c81310266 0x1d44192858300bd))) (q (q (w 0x126435984990ed6 0x127c2f383f2886f 0xf3c21b80f9122a 0x10dc2f58026886f) (w 0x2141a144378972 0xf3c21b8c4b121a 0x4a6094890a8687 0x1ecc1e7c5830f79)) (q (w 0x12660d0879a886f 0x18e431b856b18e5 0x2fc09f44ab831e 0x316062813e817f) (w 0x12b632685850069 0x12ce3c980130069 0xdba24cc4990f4d 0x15e43d444b7896e)))))) (q (q (q (q (q (w 0x1a8c02f44bf8f4e 0xc8c61580248997 0x135e285868089a3 0x113226dc5610661) (w 0x32ca26bc4d716ae 0x48c5a780438086 0x27d41cb80fd0cce 0x31dc06c80dd127e)) (q (w 0x1d6120807489bb 0x13d639181cb10d1 0x1ac1b581cf15e1 0x51c0308a3b08a6) (w 0x1e541ea802518ee 0x58c39181cb09ea 0x114e0ab8a27006e 0x1ea227ac4d70159))) (q (q (w 0x1afc27a8747073e 0x2dca1cfc3d5004a 0xe7c26484cd0812 0x1e643d184531462) (w 0x9c391439f82c6 0x16043d344098eee 0x55c686805f08a7 0xe7a266c4730f4a)) (q (w 0x133227ac1610bb6 0x72c4ef45038bce 0x1afc68681610a06 0x55c391879b02c6) (w 0x140c27a84cc8a07 0xe7e0b0839e899b 0x58426680ad04e1 0x1c8c0b1839f02e6)))) (q (q (q (w 0x9c6266810302ae 0x17c1cfc5bf1b55 0xcde035833689eb 0x6220cc4190d0d) (w 0xfcc2cf83d50c0e 0x142608783328a07 0xe4a286c31d0705 0xcda1c9c18b062e)) (q (w 0x15b4115451183f6 0x11cc24d422b863a 0xf5418e856d071e 0x126e19285db0032) (w 0x85228ac9f50f9d 0x121c5a1803713ea 0x134c24d84610a2a 0xe3c1158cd7095e))) (q (q (w 0xc742b6818d051a 0xf4a115c50d042b 0x12e46a98037056a 0x18e4267805f051a) (w 0x15b418e86350b72 0x306c0638bbd064a 0xda243c28d042a 0x1fec05685371aee)) (q (w 0xa3412180a30832 0xabc0e9817c8147 0x1b541ec822d07ba 0x20ec6a380a308ba) (w 0x20bc3b887e91086 0x188460d80c7090e 0x4ec0f6818d051a 0x15b411581f9042a))))) (q (q (q (q (w 0x8ac03540a3863a 0x121438d40a38146 0x1ef209dc339058a 0xc3a0e9c71508ae) (w 0x77401541ed8a6e 0x11cc24f402b830a 0x2ef401c80c6842b 0xe63dd87db062e)) (q (w 0x31c11d802b1bd5 0xa3410a80390b12 0x16845aa80188073 0x31c11d8a8f0a06) (w 0x16042c385890fbe 0x1c4a10ac56d031a 0xa3410a8ddd077e 0xe210ac0390146))) (q (q (w 0xe0a01cc215041e 0xc940b4420f8bb6 0xccc16d8113042b 0x95c10782fb1892) (w 0x11cc01c80a305ae 0x83e0eb81168227 0xe4c1c182fb0226 0x15b419280390bb6)) (q (w 0x46c38d4039851a 0x40c01c83368227 0x1ac20f411b8072 0xe42de838f0796) (w 0x18e431a844309aa 0x28c2b6811b03f6 0xc94058805e83f7 0x321a116c1fb0457)))) (q (q (q (w 0x1ac11684e10406 0xb5c01c8325051a 0x1bc04042038ada 0x2b4006809f00d6) (w 0x103450e891f1a2a 0x8ec063820307de 0x634146811b0486 0xe40fd856d068e)) (q (w 0x342888638801b 0x3601c81030ada 0x1be0818d57041d 0x56c6ac802104e5) (w 0x45c14689c102ca 0x8543b887e7105e 0x27f460d80b1018e 0xd1c0c688dd143a))) (q (q (w 0x3403781030ada 0xa34192803903f6 0x344f08116801b 0x3601c83250206) (w 0xc943ef81a104f1 0x23744fe822a80df 0x18d4221806f143a 0x3417d818d0c72)) (q (w 0x341c12240818ada 0x31c04081991b56 0x287446e89fd1836 0x18e431a844300de) (w 0x3417d838f031a 0x1be14680390ada 0xc944ca84ad09e9 0x13541e585a10476))))))) (q (q (q (q (q (q (w 0x18e403786350886 0x3417d838f0146 0x210a040c0390ada 0x127c4b184ad07a6) (w 0xa34056839f006e 0x168411d8081064a 0x110c03784d50796 0x18e431a838f0b72)) (q (w 0x28c01c800d05f6 0x5b4149400d8ada 0x15ac6d84039852a 0xfbc30185a280df) (w 0x1bc507881303be 0x11841f987db1042 0x1be41a85830032 0xb0c15985df0f49))) (q (q (w 0x1a8c03782270c9a 0x1c4c18d813c8103 0x2d0c409856b124a 0x2043798495092e) (w 0x8fc11d8d010b96 0x208400c846100de 0x12b42c186a30fb6 0xa143ca406f906a)) (q (w 0x27e213819c8103 0x31da051c2d30899 0x4cc1af411b9696 0x60c4f08744827b) (w 0x1efc5bc871682db 0x149c23488a283f7 0x83e04582e28407 0x31a115c2b307b1)))) (q (q (q (w 0x2b5465940c78bd2 0x64418983b50526 0x5d463586b313c2 0x6462398193064a) (w 0x4c4576821b0745 0x90e6ca8116845b 0x64411682fb0626 0x68c0d48325027a)) (q (w 0x6462f480270bb6 0x8fc142c4fb156d 0xed43a8429385a6 0x4c416dccb30d66) (w 0x1d42171c473021e 0xbcc13186b30342 0xb4051430f8626 0x24415b894d0147))) (q (q (w 0x6840518ab6863b 0xb8c15b830f063a 0x4f4192808b0122 0x88a187c5e9006e) (w 0x644013830f0296 0x17a0a5c5e9006e 0x11cc192814b1146 0x52e2f485db004e)) (q (w 0x14d42cd81c314d5 0x2e6a0e1cbcd0716 0x4c40a880cb0856 0x2740e18693063b) (w 0xc3c11282230296 0x176c0138191056e 0x31c2f48037027a 0x4f4048831c813b))))) (q (q (q (q (w 0x97c0d481c2818f 0x176c15b80c70ed6 0x17a401b85e9027a 0x4f62bc805e818f) (w 0x28a0a5c2e302a1 0x20a2051c2b7064a 0x33fc4a68c9b0702 0x230a0c8ca7d156e)) (q (w 0x6420e1c4730b5e 0x93c0e182630146 0x9c04c82e305e6 0x87c2f480370bb6) (w 0x22c030809d018e 0x230a051c07f010a 0x2bb404c80f51396 0x85c04585db05ea))) (q (q (w 0x28e04e80c70146 0x176c01382150131 0x31c05182fb0bd2 0x253449487748133) (w 0xb8c6008b231b32 0x22c013852f064a 0x86c0d381a3010a 0x5a43d740858432)) (q (w 0x69c04280368147 0x21604e80c70132 0x2665188c0502d9 0x319c0d48483022e) (w 0xca207ac2fb0446 0x120c17d80f5044e 0x10ec56086f081eb 0xa4c02f41699982)))) (q (q (q (w 0x5a40d184730446 0xbec07a832102a6 0x17a07ac483018e 0x159a0b4c4730906) (w 0x234c2dd855308e6 0x16ec23983311146 0x80a0b6c8a311a6 0xf417786f502b6)) (q (w 0x1e9c4ca88a30b76 0x31c0b488d302da 0xa5c3a2403d806e 0x264065822d0326) (w 0x6a424180370296 0x149c10180e08133 0x404065815b00be 0x120c01b8099121a))) (q (q (w 0xed4320409988e6 0x43c09582591966 0x28c20a5c47302a2 0x160c320416d8732) (w 0x5b41614191928e 0x228c0c8812b02a2 0x88c0f1822702d2 0x2662418099044a)) (q (w 0x5a6169802d0509 0x5b63ba88db1981 0x52c669803102fd 0x14d40f18227069a) (w 0x68c62e89f30446 0xf404c816902da 0x21406380f5056e 0xf604e8483006e)))))) (q (q (q (q (q (w 0x27425985e90bb6 0x1a8c45c87f08133 0x340428e851b0b0e 0x2760c78189031a) (w 0x6240c78b6100bd 0xc943d140c7831a 0x52e226810281eb 0x177c07a85db013a)) (q (w 0xb1c2718828813b 0x8f44188d9508ee 0x6240c6806b1a02 0x15e4412416d831e) (w 0x11dc41840c7818e 0x1ac6808611013a 0x6340c48775018e 0x183c41240c7831e))) (q (q (w 0x63c0c681890eea 0x17c2c1882482ff 0x31c41481370fe2 0x63c3ba801302fe) (w 0x2092063c18d0312 0x8f42f58755019e 0x6240c7802501ea 0x31c47884af031a)) (q (w 0x3d641281a1019f 0x1fc409b813d1051 0x11cc067882501ea 0xbec04e816c81eb) (w 0x12f428e851f0c6a 0x27606780f5018e 0xe72063cdfd13e9 0x146c08b89f5055a)))) (q (q (q (w 0x18d447884af05f6 0x274408851d0a3e 0x18d417d8242819f 0x63c0c4851d0a3e) (w 0x31a07ac0cf031a 0x12bc06780f50bd6 0x62404e881111e2 0x2092063c18d031e)) (q (w 0x6240c68d010b02 0x176c0a580cf831e 0x7fc13b811881eb 0x13bc238812111fe) (w 0x1d6c5b08387156a 0x62406387750fa6 0xff4418818f031a 0x20441f783b11052))) (q (q (w 0x37f43ae4119813a 0x1dd46808119015a 0x63c0c68189018e 0x46604e881101ea) (w 0x179c090c2c50ea9 0x20440c68189031e 0x4de07a8831013a 0x27440880ad0241)) (q (w 0x63c0c480f51062 0x14ec18a4121831a 0x17ac3d18d950046 0x130c40184750d36) (w 0x260416281df0982 0x4dc6808121070e 0x20443e9875b0a1e 0x20c40638775013a))))) (q (q (q (q (w 0x6340c7818901ea 0x8f408c87a28047 0x8e011844d00d6 0x1ac2f38dfd0b1d) (w 0x27440888290d46 0x63c0c681890eea 0x37f449f41199062 0xfbc0c4818d031e)) (q (w 0x147428d81190b3a 0x46604e88111062 0x462067c0cf0045 0x3d401180cf0bce) (w 0x37f45524023818e 0x177c2f58d010eaa 0x94619823d0bd2 0x6240c7809d0046))) (q (q (w 0x6b40024023831a 0xad42348462813b 0x33e0a48812818f 0x3d601a84ad1bdd) (w 0x214208cc9970651 0xef41f64121903a 0x4f647d847e826f 0x23720a4c02306d1)) (q (w 0x8c506414b8046 0x5fe0118a1c82db 0x10a20c4c023141d 0x8c00a418d8046) (w 0x460118010802b 0x2d0a005c0230015 0x8c592418f8046 0x69e0118a428323)))) (q (q (q (w 0x2fb20e1c02312ed 0x8c67041ff8046 0x86e0118a7c8433 0x1da10fc02314b1) (w 0x8c27c40778046 0x90e0118438845b 0x10ea12cc0230991 0x8c534425f8046)) (q (w 0x84e011821284ef 0x842083c023020d 0x8c1d642118046 0xa4e0118d46850b) (w 0xeaa163c0230879 0x8c03e42e38046 0x3fe01180fe80fb 0xb92028c02300a1))) (q (q (w 0x129407840238046 0xc3e2c48c5a85cb 0x1f3218ac36f0e5d 0x176c0ad87e708d2) (w 0x37c06a87270dca 0x179c3e48a13089e 0xb3218ec349068a 0xc743ec83250c36)) (q (w 0x187c02f42cd8fba 0xcc630d87dc863b 0xcde1a4834b0b61 0xd1e1a48345089d) (w 0x1e5a1afc0ff0a01 0x1e5a1b4c2cd047a 0x1f9a1b7c2cd0bd6 0xda21c0c4690bbe)))))))) (q (q (q (q (q (q (q (w 0xe041a34337866e 0x1e5a1a3c2cd0f2e 0x1f221c0c2cd0bd2 0xb343cb83470bd6) (w 0x12340a343478f9a 0x17c442b43838586 0x1f9c19885ab089e 0x16241b787c90bbe)) (q (w 0xd143bd83810fb2 0xb343cb83490696 0xbfc08b433186d2 0x1a0c345867904ba) (w 0x215c0da819b0be6 0xcdc2d582750a56 0x1d243e8834b068a 0xb341a480030002))) (q (q (w 0x61b48331040e 0xe3ec85810fb9 0x66e1a3815b1a19 0x66c372846f089d) (w 0xc00085eb0f92 0x1e5c1a483450fb2 0x1e5c2f487e7059a 0xb343cb85df059a)) (q (w 0x1402000c36908e6 0xc4469240038c56 0x6d608487be8337 0xa64682803f014d) (w 0x29e000874d15e6 0x1a7a12ec0df09c9 0x119c01f811f003e 0x31dc0a3814308aa)))) (q (q (q (w 0x31da00fc001084e 0x6d4538403f81be 0x109c11c411f8646 0xc8c2f58794828f) (w 0xa8c3da41b5864a 0x13442ef8d0d0646 0xc943ca81b505b2 0xc8c3ca823d0646)) (q (w 0xc8c3ca85e9064a 0x10cc55241b5864a 0xc9401283a50bbe 0xc9c3c485eb0f02) (w 0x2c2455242398bd2 0x8f4012815b04eb 0x235c35285eb117e 0x17a42ef8079000a))) (q (q (w 0x22c0da8a2b121a 0xaaa151c2391a1a 0x8e40da822505da 0xd4468682a302a2) (w 0x8e40da8d0d0546 0x243c5848c768547 0x8e451582a703c6 0x3b407d80cb036a)) (q (w 0xa8c2ef823d1a1a 0x243c13a86a4854f 0x8f42ef82a70266 0x28ac15180fb01da) (w 0x343401285e90472 0x177c4214239836a 0x8e415082d11bb6 0xdcc08781471136))))) (q (q (q (q (w 0x204a0a3c23d004a 0x17a438980c915d6 0x34340da812b01f6 0x4cc2f486a484eb) (w 0xa8e68681b50262 0x9d42f480c90a0d 0xa8468682a301f6 0x8920a3c1470472)) (q (w 0x2014282802503de 0x6942f4823d100e 0x51c3c088bf0116 0x6d419381330262) (w 0x51e11c8d0d05a2 0x2ae0a380ab1a19 0x201c0f7cbaf0049 0x6d4168829d039a))) (q (q (w 0x201c2828239028e 0x201411e823905a2 0x9d611c82d10bd2 0x1acc3528505175d) (w 0x47a150c1cd004a 0x139c1f783f90b46 0x9613a80250d9e 0x9408fc50503dd)) (q (w 0x540e3807f00c2 0x51c0da8d0d1322 0x32440940258472 0x177c03c8005004a) (w 0x85c04282a101ee 0x343411c82d1064e 0x78c0ee80ab039a 0x2352012c23d036a)))) (q (q (q (w 0x5442b180f70026 0x51c0da8d0d04c2 0x2ac0f18025045a 0x1e2a009c239036a) (w 0xc9c11e81cd023e 0x4c19387890026 0x8e40da829d0bd2 0x318c5f74013828e)) (q (w 0xa7c14d8d0d0156 0x51c0da82390026 0xc9c1f082f2804b 0xa6c0dd8147036a) (w 0x12cc01282390026 0xc942858327004a 0x960d080139a1a 0x9b203cc01300bd))) (q (q (w 0xfcc03c407f8476 0x2ae0098294810b 0x2e00582191859 0x1e2064c01316d5) (w 0x37fc02f411f8b12 0x38044fa41478026 0x686009837882a3 0x21520dac6a300f1)) (q (w 0x40c20a41bb8bd2 0x54c40b86d11116 0x4620e3c15b02b2 0x56c40b4119922a) (w 0x27d42ed8e0083df 0x56c0a988171116 0x4c239805f10c2 0x8b40e38808845b)))))) (q (q (q (q (q (w 0xfd44458338838f 0x5640a9815b102e 0x3940e3822d922a 0x8b6072822c838f) (w 0x2b42f384730775 0x71e0e3822d0026 0x27d2116c42703f5 0x7bc424888b1122)) (q (w 0x71c0f081270bbe 0x222c0f742398012 0x53a0f7c1c7024e 0x7843df810f0612) (w 0x20240e381270012 0x16a0a7c2390f52 0x40c0a8405b839a 0x53c224822d102e))) (q (q (w 0x71c093800903c2 0x53e0ad881703de 0x1a8a0a8c5e710a9 0xfd423541c780d6) (w 0x202427686f702aa 0x49c4fd8914839b 0x16433f819c83df 0x12c4235800107fe)) (q (w 0x7bc01a858913ea 0x109c37b88270da2 0x7341ea88091b86 0x554009814f038e) (w 0x1640ab881680b3 0x4c40f881ba80b3 0x3840fd81d90196 0x53c0ae881707c6)))) (q (q (q (w 0x1640e38809084e 0x7360848dd4833b 0xc240dd80130231 0x1640ce80f7039a) (w 0x466159845681ef 0x8ac01a41cd8f52 0x7741f341d98026 0x24405784470132)) (q (w 0x76410382d3122a 0x3dc3d481cd0f7e 0x53c37b800f0012 0x1640ce86d10e2e) (w 0x16c5dd40f7838e 0xc2400986450652 0x1efc08c87a90376 0x67407b810f03c2))) (q (q (w 0x1bdc00480590e2e 0x16e2f58059829e 0x265a07bc15100b1 0x1c5c0938155122a) (w 0x16407c84570586 0x16c3d482b301ee 0x16e009814f0dee 0x1641a185e710c1)) (q (w 0x16402d87be80b3 0x16e009831d00b3 0x1ea415e85df1091 0xbcc17d81fd022e) (w 0x1efc098814f0dee 0x99207bc01300b6 0x5c00480f7089a 0x16c3df8059001e))))) (q (q (q (q (w 0xbec0fe400f8026 0x5c004812d06f6 0x1b4437b89bd006a 0x8f43d4806902c6) (w 0x4c007873702c2 0x1bdc11e87a9083a 0x5e007873702c2 0x202451f81610ded)) (q (w 0x3c39b831f0bd6 0x58c36840598026 0x441387690042 0x16408480351baa) (w 0x166009800f0e6e 0x8202dc5eb1011 0x4009803510c2 0x20dc4ac805e8043))) (q (q (w 0x17e00984730bce 0xc6431c8aa700a5 0x27ac3df4053899e 0x17e02f801681ef) (w 0x240425d83b309e1 0x48c41f80670cce 0x1da40508a3f15e6 0x40078737104e)) (q (w 0x31dc23684650026 0x1ea403481630da2 0x3c39b801700b2 0x17c40481610dee) (w 0x1184029884a80cf 0x17c4048c7700ce 0x1bdc03482b301ee 0x5c02c87a902c2)))) (q (q (q (w 0x50a00bc00f0e6e 0x3c39b80171ad6 0x11cc26540538026 0x20242f380598026) (w 0x3c39b805301be 0x1ea4032814680a7 0x17a4010405f80a6 0x594368805f0212)) (q (w 0x209c3b480d30dee 0x3c02987a90e6e 0x5c39b8d6b0286 0x1ea402d8013001e) (w 0x8f46ae402180a6 0x1cdc00b8d6b130e 0x50a00bc021001e 0x4c16140218026))) (q (q (w 0x17e009832880b7 0xa5a032c013169d 0x4c08b40678026 0x34e009829880d3) (w 0xeda07bc01310ed 0x4c64340f98026 0x45e000866e8213 0xd2091c0010ccd)) (q (w 0x433640358026 0x50e00981aa824f 0x47206bc00101ad 0x4c104411d8002) (w 0x53e0098462828f 0x10920a8c01303a1 0x4c22641558026 0x5be000816e833b))))))) (q (q (q (q (q (q (w 0x57a0d5c0130575 0x4c04b415f8002 0x6ee00082e0812f 0x13fa0e3c01309d5) (w 0x416e41cd8026 0x29600980a483a3 0x6e20ecc01304f9 0x407e41b98026)) (q (w 0x33600080cc81fb 0x1262063c013018d 0x4c01c41e18026 0x3d600980f48073) (w 0x6000801309b9 0xe0a051c0130145 0x4c05341ef8026 0x4e009801e814f))) (q (q (w 0xf200fc16907e5 0x160c03c403d8686 0x7c65de807882d3 0x6d20c2c1850361) (w 0x37c25f41fd83d6 0x351442142099266 0x21143d387bd045b 0x9b65de819c8473)) (q (w 0x168a13ac4d900f1 0x162c03c41ed83da 0xa5608a802084fb 0xad417785a90155) (w 0xa666f38078852f 0x16a14dc06100c9 0x31c403c429d844e 0xa8649b8078853f)))) (q (q (q (w 0x2e42151cd1500f1 0x179c16c407b80f6 0xc7c155c74d054f 0x10602081da8577) (w 0x1c2a0edc1230cd5 0xaf6256858311fa 0x15e42c182790fc1 0xb3606f8de08587)) (q (w 0x672168c9db00f1 0x6144db42dd8b12 0x161c527418583d2 0x21ec4e982e685c3) (w 0xc2612b89b485df 0xc6e18d81910955 0x1c5a18ec2d300f1 0xd20e6c71d039a))) (q (q (w 0x11cc18e431f936e 0x90612080348647 0x2aa192c61d00f1 0xdac1b6432781aa) (w 0x16c11381ec8653 0x53c41f81df07de 0x8ec01a414f88e6 0x7760ee803483db)) (q (w 0x1e2198cc1f0069 0x24b403c43379aa6 0x5560aa8034868b 0x1fea1a3cdab00f1) (w 0x1cec4288349812e 0x1274010434b9086 0xa5c228435184e2 0x6000889a852f))))) (q (q (q (q (w 0x3f2070c0e10f6d 0x226c1cb809f0cfe 0x1c1204fc9f503be 0x2e1c01a436986ea) (w 0xdd61ca803486df 0x3f4091cd1d0245 0x11619a804486f3 0x66a070c7b501c1)) (q (w 0x2df43d2419b825a 0x20540d08812866b 0x36406e81168703 0x27c00983c10376) (w 0xdc406f8452813f 0x68442141178272 0x8ec01541bb9076 0x36406e81228057))) (q (q (w 0x1dc421383cd01fa 0x1ed4435873b1086 0x48e16c846708d2 0x1e9a033c14700cd) (w 0x9c43824097812e 0xc0c18283330477 0x27c021832c860b 0x5c43cf87951b0e)) (q (w 0x21ba021c473084e 0x10c06f874d0026 0x109c239848102e2 0x45c4344013806e) (w 0x27e27987168087 0x45e42585791089 0x1e20b8c3010751 0x33c03c43719b12)))) (q (q (q (w 0x1cf418183a88707 0x8861108034870f 0x6be0308b91035d 0x21421c7c19d00d5) (w 0xcb20e2c7ad038a 0x11d407e80d700e2 0x95c15a80ab029e 0x1d9441188d907ae)) (q (w 0x160c32283d50a4e 0x17a41e7888f024a 0xf3c1c74071871e 0xe5e0b086f48727) (w 0x23644ca830903a6 0xe3c2c183d51146 0x71609281c483a7 0x1c42f481d30725))) (q (q (w 0x179c009407180d6 0xaac3cd40138a42 0x74e03881410926 0x37c3e187b5052d) (w 0x118414b438f85b2 0x37c1c7840d06be 0x1f0c3ca85e705b2 0x1eb21c7c5e903a6)) (q (w 0xd6a1c9c81b10ce 0xb04654435b88d2 0xfc3cf832d00c2 0x109c092814106b6) (w 0x2d5a1adc3930583 0x10341af8461007e 0xe3c2f382d906b6 0x67423985e903a6)))))) (q (q (q (q (q (w 0x17a4199879a83a7 0x1ecc24987fd0606 0x584070435b8282 0x37c43a86e30e0e) (w 0x179c16c842706b2 0x1f0c3ca87c50b76 0x31a2070c5e903a6 0xb6409282c1060a)) (q (w 0x17a407081c50bce 0x1c423981d306b6 0x3861658ad880e3 0x1b8a038c07100d5) (w 0x136c22c41c586da 0x1efa0e9c5bb0606 0x1ea2160c7b30372 0x1c4165c1250556))) (q (q (w 0xa9a182c4730372 0x1fdc3fd879b018e 0x11cc2f482c1060a 0x6e440b430580e2) (w 0x11cc03883050fde 0x17a416582c0860b 0x11cc0dc807108e6 0x12a40b086e88373)) (q (w 0x1fec3cd83330612 0x17a416081250372 0x6e6182847300e2 0xa9a160c5e70f69) (w 0xaec3d442a788d2 0x4a038c5e900e2 0x4e2f481b907aa 0xb62155c1250555)))) (q (q (q (w 0x8dc02d42bb858a 0x1eb415587c28597 0xb64213838c8557 0x20c1f585e706d6) (w 0xd416586c1081e 0xaac3ca81d71112 0x6e42f4801300e2 0x8dc1bb870483af)) (q (w 0xb643a684cd0d7e 0xb6211bc1250bce 0x1842f383e90512 0x8dc2078125065a) (w 0x6e4239807103ae 0x4e03580130bd2 0x76a038c61904f9 0x23fc05141b9860e))) (q (q (w 0x76e04784a283af 0x8de42185791091 0x50a13ec0db09ed 0x2120a1c7a7097e) (w 0xaae009828988e6 0x11cc165cdeb00f1 0x2940b743058026 0xcb400e855f0ab2)) (q (w 0x11240af40a590d2 0x149409180cd0736 0x70c1b581df086a 0xee41f483ed07de) (w 0x18400e80a5075e 0xcb443485050782 0x20ec421833b024a 0x50441787710fd2))))) (q (q (q (q (w 0x336239858d0026 0xfb41f783890575 0x1d6403b83bd07d2 0x3340028d23000e) (w 0xc1415586210026 0x149425089e28247 0xfbc1b58981127e 0x2941d783e907da)) (q (w 0x2042c080610782 0x1e946c387a7054a 0x5041c080cd0246 0xaac2c686210026) (w 0x192040c30508e6 0x3f406b80a580c6 0x1d3c367814f08ea 0x2ac69183e90822))) (q (q (w 0x1d944118257056a 0x65c02040fd824a 0x4fa020c87b05ce 0x52402580550186) (w 0x12e03b8191077a 0x12e025805118bd 0x1f7c37a80fd1a46 0x49419982fb0612)) (q (w 0x35c0d5866a80a3 0xfb420888a500c6 0x184025806107d2 0x207c3b087db065a) (w 0xb3402885810de6 0x95c15a80ab0612 0x37b417f82fd05f6 0x12e09283330602)))) (q (q (q (w 0x208c41a80410659 0xbfc17e825708e6 0xb9a020c1250666 0xb6402580410aae) (w 0x6745de8125059a 0xaac3108013019a 0xc14040825708e6 0x10406781b68083)) (q (w 0x10618284730026 0x12e19d837f1085 0x162028c4530f49 0xb2a020c0130082) (w 0x105c14c4055882e 0x15203bc0130082 0x12e00980410096 0xfcc5de809d0069))) (q (q (w 0x3514028408180f2 0x1dc025808100f2 0x4c0208055082e 0x1edc1d088128083) (w 0x1060098041102a 0x380c025c33b00f1 0x49419740558026 0x87c0c682d909d2)) (q (w 0x10343a38279009e 0xfcc6f580b107aa 0xa64020801300f2 0x11cc00981b50026) (w 0x74a040c0f700ef 0x1834165409d8c1a 0xfcc206809c8163 0x4c02a80b10102))))))))) (q (q (q (q (q (q (q (q (w 0x202020c0770082 0x10600980410d46 0x6b401a4055815a 0x2f2445a824680ef) (w 0x4c6f54081881a 0x10c16c409d868a 0x27411e814100aa 0x1060098041068a)) (q (w 0x176c020404384ea 0x1ce039827c80ab 0xe5467f86c300fd 0x2767008c7680ff) (w 0x20e208808307bd 0x1f0a052c1110149 0x1e2058c2d9038a 0x68439940c380a2))) (q (q (w 0x3de6d48078819b 0x2192013c0270069 0x281401a40fd8bce 0x48e0ed86aa8223) (w 0x1e2092c37306d9 0x3f45a541418272 0x57e0d2803481fb 0xd2047c08f0069)) (q (w 0x22c01a416f8352 0x65e11180348117 0x79a0d0c23f0069 0x89401a41a5840e) (w 0x6ae0f180348353 0xd2048c0910069 0x68c01a41ad842e 0x6de103895c8347)))) (q (q (q (w 0xd20e2c9f70069 0x27cc01a41d393e2 0x78e5bf803483b7 0xd20f3cb830069) (w 0x2e6c01a42179716 0x88e5d98034843f 0xd2112cbb50069 0x30fc01a423f9726)) (q (w 0x9f6588803484f3 0xd214ccb2f0069 0x245401a41ff83fe 0xaae65f8034854b) (w 0xd215dcb950069 0x317401a42cb9796 0xb9e2238034859b 0xd217ec9d50069))) (q (q (w 0x194401a40e781ce 0x90e121803485ff 0xd2180c2071551 0x81c54843059482) (w 0x97e12f8034860f 0xa3a083c1070069 0xb401a428f840e 0xc261b08034805b)) (q (w 0xd213dc27b0069 0x116c01a4285850a 0xcbe2108034865b 0xd2171c2e30069) (w 0x41401a41b38366 0x73e0e78034820b 0xd2199cb370069 0x22401a404d809a))))) (q (q (q (q (w 0xce01980348113 0xd21adc4030069 0x7c01a43618d26 0xae0158034803f) (w 0xd203ac0750069 0x83c01a437786f6 0x3d610380f4841f 0xd2103c3430069)) (q (w 0x4a401a403d807a 0xd0e62280348253 0xd20f7c1ef0069 0x1ec01a4185830a) (w 0x20e041803480f7 0xd20d7c1af0069 0x1fc01a41238246 0xd6177803480ff))) (q (q (w 0xa9207bc93701ed 0x27ac01a80cb021e 0x20e1208082806b 0xbbe014897b0329) (w 0x4a2022c045158d 0x31c38d41298202 0x186421381fb16f2 0xefa0fdc28d006e)) (q (w 0x7ee0fd870f0922 0x1cd2089c1131235 0x7ac03c40cd819a 0x1bd408c871486f7) (w 0x15e406388148703 0xe360a98128818f 0x31c007812303f6 0x24cc11b825503d6)))) (q (q (q (w 0xb4c2f380370026 0x33a2007c28d03fa 0xa3401b86f51bb6 0x464094809e83f7) (w 0x15e402986f70246 0x24cc007815b03f6 0xa3400982370bce 0xd1412a82d303fa)) (q (w 0x1e2007c1fd0bb6 0x7ac0078013836e 0x14e49681b4801f 0x3e029800f00d5) (w 0xa9208cc2c30fbd 0xda091c091038a 0x12dc01b41298652 0xa340a985e70e0e))) (q (q (w 0x7dc11041c58f6e 0x35414b41e983d2 0x71437185e7006e 0xa341bd8deb0582) (w 0x35602087250f86 0x179c15d81290dc5 0x37ac21b840d02b6 0x1f0c39280d5033a)) (q (w 0x4a60078041051a 0x2fdc2d1840b0635 0x341a181b30a5e 0x10415b8729001e) (w 0xa74020893b0272 0x9cc1bd81710dfe 0x5c60948041051a 0x24415a82570069)))))) (q (q (q (q (q (w 0x7ac19d83f3006b 0xd140b88129038b 0x34564834283ef 0xa7415a8129001e) (w 0x121408941fb856a 0x44e0f581530e36 0x115c0f4838d0e35 0xdc0898a310df6)) (q (w 0x7ec45180910bce 0x3c006828d03ee 0x7a61a281710252 0xdc1b584611465) (w 0x179c15d835f0df6 0x7ec451840d02b6 0x3c1468345038a 0x4a60b881e90252))) (q (q (w 0x4e20b8c1510e75 0x1046d4817100d6 0x79408241718252 0x2b4035800d051a) (w 0xfcc1a241c5801e 0x4a40b8806b038a 0x1cd46d481d88253 0x1aa0b8c1290082)) (q (w 0xa9c4218995029e 0x2ef42c289611086 0xe020e2c129068a 0x16143de815b02ae) (w 0x7140b88129068a 0x1bd20b8c2750253 0x26fc06880370912 0x37ac12b828d13d6)))) (q (q (q (w 0x160408185870032 0x716007812900de 0x27ac0c980cb0245 0x340e2828713b2) (w 0x40c1f98deb177a 0x2dba0e2c00f0252 0x1bd40c7856b080e 0x643ef81c50566)) (q (w 0x1bc1f985870b02 0x1be0b88129001e 0x1be03785db0251 0x4a61ae82c70cf5) (w 0x37ac0378d2f1bcd 0x2ef4411804482e3 0x63e0e8866a808b 0x63a0e2c233158d))) (q (q (w 0x47451a418f8522 0x19ac0c780d301b6 0x1d8440f86cd038a 0xabc12b80450b02) (w 0xebc05940458562 0x131419c83ef0222 0xacc37a81531bda 0x20c0b880450272)) (q (w 0x379c6f5800f051a 0xfcc5de806f119a 0x34e28482a48167 0xb2c10b80570d49) (w 0x34c07780eb01ca 0x24405985810de6 0x5c415980450272 0x37ac1f983030106))))) (q (q (q (q (w 0xd146f380cf177a 0x1bc466800f051a 0xbbc02b8184808b 0x55c0488111020a) (w 0x23341468a930272 0x95c5de806f1bce 0xd141f9840d1bd6 0xcea022c00f008a)) (q (w 0x37ac0378de71a8a 0x1160228103068a 0x234c42880350e79 0x15e2f38044806b) (w 0x9cc15a81131381 0xd402b80371a5e 0xd1403788cd051a 0x211201ac0d50082))) (q (q (w 0x35401a8585045a 0xc7a01ac34500de 0x11202bc1230202 0x228a01ac03500d6) (w 0x161411c40b39a8a 0xdac0ad80b081a7 0x24420683eb0bce 0xd1402284370e4a)) (q (w 0x2c600780350082 0x104037828d070d 0x111405140d58162 0x1bc146885102ae) (w 0x10bc02b40a3806a 0x91c1f5815b16ea 0xa34048840d0bce 0x3c01a804500de)))) (q (q (q (w 0x2c406a80a30166 0xd1414680d3068a 0x3e02285db00de 0x17a43914035804e) (w 0xd2022c041001e 0xb7c65940358bd2 0x276c0da4057884e 0x28e6508af080df)) (q (w 0x3c02980550e45 0x14c2f4800f004e 0x156020840880a7 0x1e943d383a10f29) (w 0x10240208103001e 0x176c02a40b1801e 0x1c9202ac0b1001e 0x10439a87330742))) (q (q (w 0x2052058c0550bbe 0x1edc06783c300ae 0x28c1d784230036 0x1dc4ed82d90cd2) (w 0x1de04880578bd6 0x9a416782a90351 0x1034123804f077a 0x24402a805300ee)) (q (w 0x20402b40778162 0x24402a805300ee 0x8f402a85df0162 0x14e02a85e900aa) (w 0x14c007811f0f49 0x154007861c80ab 0x276c0f8805280ab 0x76439a405580aa))))))) (q (q (q (q (q (q (w 0xfac0658a3c80af 0xdfa03bc087059e 0x3c3ca87a70b0a 0x14e02a85e900a6) (w 0xa8202acb7507d1 0x1046d480530082 0x14c07b4041808a 0x14c0078334808b)) (q (w 0x10402185df010f 0x10602085db008a 0x10e02983f306f5 0x102022cc710339) (w 0x1e6a01ac043006a 0x14c007879500e2 0xd602185e9006a 0x3e00780870649))) (q (q (w 0x1ac00780350479 0xd616b800f806a 0x3a020c261001d 0x944007404384c6) (w 0x1c6189800e80a7 0x3a043c311001d 0x4cc00740b184ca 0x34e176800e8167)) (q (w 0x3a06ac12f001d 0x4c400740e58256 0x3de096800e81df 0x3a080c2f1001d) (w 0xbdc007411385ea 0x47e179800e823b 0x3a091c319001d 0x774007412b85f2)))) (q (q (q (w 0x4be0d5800e825b 0x3a098c267001d 0xc5c007413385d2 0x5c6175800e82af) (w 0x3a0c2c763001d 0x2d14007418f949a 0x67e0cf800e8357 0x30320e2caed001d)) (q (w 0x8fc00741d1806a 0x776135800e83b3 0x3a0f2c331001d 0x334c00741e98432) (w 0x7c62b1800e83d7 0x5f20fbc2fd001d 0xbfc007417d806a 0x5560aa800e83f7))) (q (q (w 0x3a0fec243001d 0x9dc00742178602 0x8b6195800e8433 0x3a083c107001d) (w 0x7d40074233851e 0x8e612d800e83eb 0x3a11fc3f1001d 0x11f40074243850a)) (q (w 0x7060e0800e84a3 0x3a024c049001d 0x2c3c00740e381c6 0x73e0e7800e84ab) (w 0x3a01dc03b001d 0x2c8c007404d809a 0x226044800e84af 0x3a019c033001d))))) (q (q (q (q (w 0xd84007425b86b6 0xae015800e84c3 0x3a131c377001d 0xf40074207840e) (w 0x26604c800e807b 0x29a0cdc19b001d 0x2c0074035806a 0x3e45e800e8017)) (q (w 0x794053c1db04bd 0xea0f2c25703b7 0x68419742658bd6 0x29c14d827884cf) (w 0xcec00280ce814f 0x23c58b8332819f 0x36b4126802e84d3 0x6d46c688830972))) (q (q (w 0x1a8c19b86a3068e 0xd8c441402f80b2 0x23c0ed424d80f2 0x67c12b812b02f2) (w 0x76e1228078833f 0x1c8a135c6a301a6 0x12e41644277933e 0x9e603c88830916)) (q (w 0xbe01780590205 0x32438a8191027d 0x47c127887b028e 0x7403181b88323) (w 0x3dc03280211bda 0x8d405e8191021e 0x1d9441186cf0dea 0x7605081f305f6)))) (q (q (q (w 0x36c0a3812700c9 0xe4055887b0d0a 0x35c0104039856a 0x5f4335810f014a) (w 0xe412782530172 0x1bcc36680bd046a 0x742c08761103e 0xbec0f581f30c42)) (q (w 0x34403384de803b 0x3f200ec2b5003a 0x7201cc6f50b02 0x9845038149085a) (w 0x8bc13483bd00ba 0x85402d82fb044e 0x20c0e78079056a 0x76025833d0056))) (q (q (w 0x7401982b502a9 0x7601781410186 0x99c10d807103f9 0x84030810f0146) (w 0xa4a025c0ad09ee 0x96c0fc808f0eb2 0x43c0cf405b8246 0x12e06f80210096)) (q (w 0x18e38288f71249 0x12c39d813902a1 0x2b401b805b00c6 0xbc01581cf003a) (w 0x2c41338218803b 0x11cc12280e300b6 0x135c01f80368097 0x6408185dd08c2)))))) (q (q (q (q (q (w 0xe0a01fc3d5050e 0x73c025803f003a 0x43200ec02f0056 0xb9413081c90176) (w 0xfe1348c0101e2 0x66c025c3890d79 0x6840d6821b15e2 0x300201fc0f3007e)) (q (w 0xa74033c02b060a 0x118423c8039007e 0xf4c6e68ded06aa 0x16ec25a82b50d2e) (w 0x73c015833b1bce 0x362401780791b12 0x1441b84039803a 0xdc201cc01d0072))) (q (q (w 0x2b41aa403f803a 0x379c3ae833b08d2 0xe601c801d007e 0x26241e3876707c9) (w 0xdd40158c010b42 0x379c25a809b0143 0x21c05f804a8137 0x4542138ded06aa)) (q (w 0x259c25383c5021e 0xfa41d783bd0792 0x12d410d81ad15e2 0x21e14e809a8097) (w 0xa2c06481071bd9 0x65c2e680c100c2 0x1af40d880430386 0x2edc13481ff0142)))) (q (q (q (w 0x8fa04dc1cf0056 0x12a050c60b031e 0x9fc171404b839e 0xf14087811d027e) (w 0x37c1de83c90042 0x150c2ee80370722 0xbec18680a11bda 0xce41f7804b00be)) (q (w 0xab404d82270342 0x20c0e78461010e 0xac02881031b12 0x379c3ae8de7096a) (w 0xbc01c803f0272 0x746c48383003a 0x36aa010c289003b 0x220c6aa8dad0ebe))) (q (q (w 0xbe0568037010a 0xbc39d848b02a1 0xcdc00e83f30042 0xfcc13a801d07e6) (w 0x140dd401d803a 0x33c168400584ca 0x2010c01d04ca 0x3dc0c1400188d2)) (q (w 0x84042402f81aa 0x7da010c01d13b6 0x8201cc01502ae 0x206a00ec01d0bbe) (w 0x81c19e4021933e 0x123c1de403f803a 0x317c1038111087e 0x1464218404b8122))))) (q (q (q (q (w 0x28c1348c5f0096 0x442025c2070122 0x27d41f781211b46 0xdc4b282070276) (w 0x5c402580e5021e 0x2440518031054a 0x73c082821f040e 0x89c0138021003a)) (q (w 0x2440e780a304d2 0x214010c01d040e 0xcb41248262804f 0x14407282b880a3) (w 0xad41b9836d0dd6 0x220c6aa8dad1b56 0xfc1038037004e 0xfcc19b801d0042))) (q (q (w 0x1411e40218042 0x32c076811a800b 0x143ff81d1054a 0x161038265047a) (w 0x7400282890479 0xc405140058042 0x2440e782a5043e 0xfcc13a4021840e)) (q (w 0x740028021004f 0x74059804a8063 0x379c5ad8dec807f 0x40c1038037033a) (w 0x140828171007e 0x7401880e5021e 0x1364042800509b2 0x1600285df000a)))) (q (q (q (w 0x52a00ec3050451 0x11040118ad906fa 0xcf402c8023881a 0x33341084031800a) (w 0xc4042403f88be 0xc2c553403188e6 0x30042d08bd51312 0x204289808f035a)) (q (w 0x4b40028059081a 0x6fc0cb40318062 0x212028cc0101e2 0xfa018c4730062) (w 0x2bc01c82e30046 0xcf40b68009016e 0x110412882570256 0x267c26b4039800a))) (q (q (w 0x103403e84050e8e 0x89c0d08289007f 0x13402c803900ce 0x7c201cc0050062) (w 0x93c6a5405f80a6 0x9144418087806e 0x6d425c848b1b56 0x28613b873a8137)) (q (w 0x341401a80731b25 0x64c0cb403581be 0xd6579803500c2 0x5ca039c16b0451) (w 0xd4406481cb02ca 0xdc01a82710e0a 0x2960d080ad006b 0xfcc052848b00f1)))))))) (q (q (q (q (q (q (q (w 0x17c10d81a100e6 0x1404d80ad025a 0x45411d405f8072 0x29601b806515e6) (w 0x1ccc3958cf505c1 0x1440398061014a 0x14601b800501e2 0x6b4039c0810109)) (q (w 0x2b402f8d8900a2 0xe4002812d0136 0x26e0e7819e80bf 0x1a8c08982fb0499) (w 0x6f2026c05f009a 0x7c2d183ef006a 0x2b415f830500c2 0x13401582e303ca))) (q (q (w 0x17c12b812b0136 0xcf200fc0050072 0xfa011c0050046 0x8c03382270342) (w 0xc4002803300b2 0x7a011c473010a 0xc595403184d6 0x4d40c6892b03ba)) (q (w 0x16c027816719be 0xe00280ad081a 0xc04081ad00a1 0x20c20680ad0a26) (w 0x1409681710062 0xe0e78023003e 0x7c08786a304f1 0x2d45c287468063)))) (q (q (q (w 0x14c0c7817b041a 0xac00e80ad014e 0x1438080030062 0xe011801f021e) (w 0xd4c39e80f90dfd 0xfcc13c401d8e76 0xe00f810f0006 0x62430185ff0251)) (q (w 0x106c2c88166803f 0x6ac280825504be 0x1fc04981668047 0x131c27e80750a86) (w 0x1b401184cf0296 0x6410980a500c2 0xc14385dd003e 0x6602c802b000a))) (q (q (w 0x101200fc5dd0005 0x2dd2011c43f008e 0x8c3a38b5d0c06 0xc00c8023881a) (w 0xa2400f8059000a 0x6d2001c0030206 0x5c4122804b0102 0x73c010810501a6)) (q (w 0x6600180050122 0x56c375401f810a 0x36b46aa8883024a 0xdc002801f1b56) (w 0x660018019040e 0x6401380210005 0x12c0118058803f 0x81c082810302e2))))) (q (q (q (q (w 0x6400180b3000a 0xe00c8027003e 0x17ac001401980de 0x2f540d685a2803f) (w 0x994097801f0146 0x1420685130006 0x7b40f4812a803f 0x7c073807d0b46)) (q (w 0x86002840d0006 0x6401085df0005 0xfcc16880028047 0x57c0ba40238046) (w 0x276c00f8084804f 0x1e200fc0030032 0x1c400a80110d7a 0x276c024800b0202))) (q (q (w 0x19403080728017 0x3344ed80e70016 0x6411e8023021e 0x2e0028003003e) (w 0x10409882e304f9 0xc00f80190016 0x1840d4400b8046 0x177c005401180ca)) (q (w 0x994173400b8006 0xb5200ac0b3040e 0x7d40ad82990506 0x8e07d808b0556) (w 0x276c00c80210109 0xb6c45f40218006 0x5400f82430046 0x2cc0778473004e)))) (q (q (q (w 0x6411e8021021e 0x2c1038003000a 0x272001c0030bbe 0x12fc11b8209018e) (w 0x179c01b824503b6 0xa5404f40058006 0xe5c0e6400b801e 0x2c08b887519fa)) (q (w 0x24cc1048579084e 0x179c01b81db046e 0x1600280170006 0x14d41d382cd0aa1) (w 0x5bc1c5808f07d6 0xc15b800504c2 0x76a002c00300d6 0x16095800505a6))) (q (q (w 0x25ac0c38a6b06c9 0x9bc0b7838b011e 0x7ba005c00304c2 0x24cc104800f856a) (w 0x68c0ce84bf046e 0x2c01b80430436 0x1409680030bce 0xc0358473063a)) (q (w 0x1e410a84be800b 0x14019811305f6 0x95c0d3400588e6 0x14191400b8382) (w 0xfaa002c00300d6 0xe2c047853503ce 0x371c3cf401582de 0x5e3d687af0e0a)))))) (q (q (q (q (q (w 0x353400cc96503ad 0x86c0cd80170752 0xdc17d812d0366 0x80200bc2b70bce) (w 0x8a42d0852d043a 0x14b402a401f881a 0x103400f81ad070a 0x54130811f002e)) (q (w 0xc0d9821b03e2 0x10c0968005056e 0x6cc10d801504c2 0xadc09680050006) (w 0x860d0864a802f 0x7c42f3802d0435 0x25c3cd4023825a 0xd2442140278f5e))) (q (q (w 0xea4013821510a2 0x5c011811f05f6 0x8e0018005056e 0x1e9c3d783690f35) (w 0x174062402b8e46 0x58c084841302fe 0xc60b082591462 0x3a01ac53f0681)) (q (w 0xe618a800f81be 0xe439d81af15e5 0x5bc01a814b03c2 0xa0402184af04c2) (w 0x179c01b802d0436 0xadc09680050006 0x9a016c023002e 0x2622007c3f7001e)))) (q (q (q (w 0x964018813f07a2 0x9fc099812f001e 0xd2c0b7803500f6 0x10c13085e7006e) (w 0x1415b80210436 0xb4011812d0006 0x5a4320400f802e 0x3c0158215128e)) (q (w 0x11cc00b802d0696 0x2e005812a801f 0x366a00bc00f0255 0x44c12b82e303c6) (w 0xa005c3090016 0x3c00540218bce 0x1600280170006 0x1d0c01b80010f3d))) (q (q (w 0x1403540018f42 0x24cc0ce40058006 0x2c3a681428017 0x43c00185e7006e) (w 0x109c5af400b800a 0x1d34382879f001f 0x3a42554017806e 0x110420683bd01fe)) (q (w 0x1bfc007872e8047 0x4bc0878023002e 0x86c069824502e2 0x179c01b812d0366) (w 0xadc00a826101ee 0x3e00280030016 0xdc3a680010f59 0x38429684048003))))) (q (q (q (q (w 0x59c085828a802f 0x103400b874708f6 0x5c000801c802f 0x98407b80a9001e) (w 0x6cc00a85e70436 0x4b408780030106 0x14069824502e2 0x2362007c00b056e)) (q (w 0x43c01b819d0e9a 0x14001800f0bce 0xc2f3803703aa 0x140698245021e) (w 0x80c47c400f801e 0x1aa00ac8d30a4e 0x88a007c003001e 0x1c40ff4017812a))) (q (q (w 0x295c0bc401d83b2 0x8b408081c50b32 0x70400e80a700e2 0xc13d8309021e) (w 0xbec00f80188047 0x2c019802303b2 0xc007827b03f6 0x9cc1e94019800a)) (q (w 0x11cc000872f1332 0x14c402a4001806e 0x1bfa00fc1a907d6 0x184032873d1396) (w 0xbc000840d003e 0x640f680a70bce 0x43c13d80330046 0xc007800b000a)))) (q (q (q (w 0xdc0e380a08003 0x742f382270482 0xc24002810f0382 0x4001800f0016) (w 0x2bcc49d819c8033 0x3dc0158021006e 0x14110827d00c2 0x7600c8001001e)) (q (w 0x210c3fd83670e35 0x7e015899f10a2 0x35400b816f0021 0x904050801f01ee) (w 0x400c801d044e 0x1408780030016 0x17a4001806b001e 0x176c00140018006))) (q (q (w 0xc2ed8000800b 0x2e01e806a8003 0x3e0008003025a 0x4604881d30225) (w 0x3c10380990646 0xc03580030002 0x4b41078180801f 0x407780b30006)) (q (w 0xc007800b002f 0x2e00185db0002 0x540a982bd0e29 0x16ec1ac8d2b02b6) (w 0xdc0ce88d911a6 0xdbc04480110382 0x81c04c812d03da 0xc04c8017000a))))))) (q (q (q (q (w 0x1ac0058001040e 0x600185e90006 0x35fc40a400384da 0x176c37a899502ca) (w 0x161410580f5028a 0x160018001033a 0x2e23980130001 0xc002825d09ed)) (q (w 0x16239800100ae 0x1eb4000858502a1 0x1e9c23980030bb6 0x176c0014005800a) (w 0xe2f38002801f 0x4623982a30001 0x12009c29f0001 0x17a45de401585a2))) (q (q (w 0x160028001002a 0x944137818b0349 0x101c09b4015842e 0x53a00bc96b0716) (w 0x176c4ca884308d2 0xdc5de89610f4e 0x40ce85850006 0x17a400d88128007)) (q (w 0x40ce85890bbe 0x3f463b40038006 0xec01b80cb0bb6 0x660ca80eb0462) (w 0x64409846b0de5 0x3ac014803707de 0xc0ca82310076 0x40ce8589000a)))) (q (q (q (w 0x2cc35940038022 0x2ef200cc00501de 0x2cc00c808d002e 0x6742c280110006) (w 0xe00580050002 0x1e94366822b0de5 0x1b5a00bc0010bb6 0x661ec806907f6)) (q (w 0x1bd4367822b0f4d 0x574000819d0b0a 0x330a00dc0050006 0x376c03b401d830a) (w 0x201c42186b3081a 0x740ce8585036e 0x4400d85eb0bbe 0x6e00180050002))) (q (w 0x2400380150001 0x17a402240098036 0x6c00480fb032a 0x140ad8001000a) (w 0xc8408040098006 0x5e40c081770306 0x2407780e50166 0x15800a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589294),(1,15033974899),(2,13020414067),(4,13020381299),(5,16107716723),(6,139104395567159),(7,16711696499),(8,13826015347),(9,126457663209594),(10,138551485317235),(11,9187352347100826435686),(12,1134992877668466735),(18,876623),(27,14362787926),(29,117661637206151),(49,74961665921322416996098102),(53,1892466),(60,999534),(67,7896026217094280831007),(86,1761394),(89,10671579275),(129,2039922),(140,15101091951),(157,9150593952644885831760),(158,9150593966941691183151),(168,8188272750),(204,126452091969575),(239,6510280784),(258,62128917282833),(274,113812541005870),(281,103366039797807),(284,7674777883151541780594),(286,1499250),(290,1458299),(291,1085491219147604110),(293,1597563),(354,66526963753040),(366,7718363183),(387,8486466158037648629807),(391,711631420736790558),(403,391843957598208025),(412,6510313552),(414,1117019165787865203),(415,16443138162),(427,66524144853009),(444,17780452924772093139390933570435563526),(478,13691871370),(493,8188182575),(544,9335169526510873321587),(558,1116992772810178607),(578,1117015860944019485),(604,1761403),(635,2080555022),(860,9150666047622251733039),(885,10201554968),(900,69519064343934264601337886),(1089,12214820918),(1207,1116992773615460380),(1215,118761685803158),(1304,136351656902713),(1354,114363102478471),(1393,7583760431),(1502,15435948079),(1510,1040445877024710791),(1512,14832722058),(1667,98414411309094),(1708,1116992772810154000),(1749,16644006008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577934 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x11040a683bd048d 0x1400480b30006 0x26007800b0022 0x42ef82dd002d) (w 0x3e002800302ba 0xfac1c4803b0679 0x1400a808d179a 0x2c206800f0012)) (q (w 0xc0ad80110006 0x160818003800a 0x2b2004c0030479 0xc035400b8006) (w 0x8f41938036801f 0xc122824f015a 0x8f40028a310dd6 0x45de80790006))) (q (q (w 0x8f44414011801e 0x2ef400880790006 0x1e2008c00f0002 0x21c12240159106) (w 0x2ef41ed8dab0972 0x54002800f0002 0x560078001177a 0x914127800f0e11)) (q (w 0xc3c0a887230002 0x5439d80030002 0x42004c009000a 0x4200ac00902b2) (w 0x1214102401782a6 0x6e162871b0daa 0x6c2008d5915c5 0x6c35c879e8037)))) (q (q (q (w 0x5400b800b006e 0x2e0048001000a 0x1ea436883571091 0x1400080150016) (w 0x66468388828017 0x6200dc2451b56 0x1400d401d9ab2 0x3c0098001001e)) (q (w 0x2a545e88636800b 0x8cc11c833f000e 0x4ec00683ef060e 0x2b401b810300c6) (w 0xbec09e80010006 0x400b810308ba 0x5400780090006 0x2142002c00b000a))) (q (q (w 0x25bc18687af06ae 0x117400b801d0032 0xc00080050206 0x440ad80150012) (w 0x6001823d0012 0xd3c0004003869a 0x1e3a58000800b 0x1f7a004c7d50001)) (q (w 0x2005c7c7004a 0x2c000400d8496 0x42c287de8017 0x2a007c00d00f2) (w 0x3e0078001044a 0x1400183ed0015 0x2c00183e48023 0x1ca40004003800a))))) (q (q (w 0x1f7c0004005801e 0x3e03080108017 0x25fa001c3ef0005 0x77c27b84610196) (w 0x3c00280010f9e 0x112c1bc40118006 0x13dc23380dd01b2 0x1f2c3e781df0672)) (q (w 0x2c00280070022 0xc00780010012 0xc08c80008007 0xd00f2) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  intro h32 h45 h80 h95 h96 h109 h117 h123 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577934 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4116,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1120 82),Z2031,(R u123 Z3101 123)⟩,⟨Z335,(R u82 Z1323 82),Z2254,Z3496⟩,⟨Z562,(R u32 Z1503 32),(R (R Z2482 u111 111) u128 128),Z3942⟩,⟨(R u82 Z902 82),Z1779,(R u63 Z2817 63),Z4023⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4142,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1179 u95 95) u119 119),Z2064,Z3177⟩,⟨Z406,(R u123 Z1376 123),(R u45 Z2281 45),Z3690⟩,⟨Z632,(R Z1552 u96 96),Z2594,Z3963⟩,⟨Z949,(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),Z4042⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4159 u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1218,(R u98 Z2158 98),(R u63 Z3235 63)⟩,⟨Z495,Z1424,Z2341,Z3902⟩,⟨Z724,(R (R u32 (R Z1632 u16 16) 32) u160 160),Z2680,Z3982⟩,⟨(R u82 Z1007 82),(R u34 Z1906 34),Z2991,Z4062⟩⟩,⟨⟨Z300,Z1262,Z2223,(R u63 Z3272 63)⟩,⟨Z532,(R Z1469 u157 157),(R u63 (R u45 Z2394 45) 63),Z3923⟩,⟨(R u80 Z816 80),(R u98 Z1737 98),Z2753,Z4005⟩,⟨Z1057,Z1991,(R u127 (R u123 Z3055 123) 127),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1135,Z2042,Z3112⟩,⟨Z342,(R u82 Z1332 82),Z2259,Z3521⟩,⟨(R u80 Z598 80),(R u32 Z1513 32),(R Z2537 u117 117),Z3948⟩,⟨(R u82 Z909 82),Z1790,(R u63 Z2824 63),Z4028⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4146,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1184 32),(R u45 Z2077 45),(R Z3201 u190 190)⟩,⟨(R u65 Z437 65),(R u123 Z1387 123),(R (R u45 Z2299 45) u173 173),Z3810⟩,⟨Z646,(R u63 (R u32 Z1563 32) 63),(R (R Z2619 u59 59) u179 179),Z3968⟩,⟨Z962,(R u98 Z1839 98),Z2922,Z4046⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4163,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1232 u96 96),Z2170,(R u63 Z3240 63)⟩,⟨(R Z511 u66 66),Z1436,Z2368,Z3909⟩,⟨(R Z750 u143 143),(R u34 (R u1 Z1668 1) 34),Z2693,Z3989⟩,⟨(R u82 Z1012 82),(R u98 Z1938 98),Z3003,Z4081⟩⟩,⟨⟨Z307,Z1274,Z2229,Z3318⟩,⟨Z542,Z1478,(R u63 Z2401 63),Z3928⟩,⟨(R (R u80 Z827 80) u96 96),(R u98 (R Z1745 u66 66) 98),Z2779,Z4009⟩,⟨(R Z1074 u117 117),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4134,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1154 u151 151),Z2047,(R u63 (R u45 Z3127 45) 63)⟩,⟨Z346,Z1349,Z2266,Z3602⟩,⟨Z620,Z1532,(R u34 (R u18 Z2551 18) 34),Z3954⟩,⟨(R u82 (R Z916 u66 66) 82),Z1796,Z2866,Z4032⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4150,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1192,(R Z2112 u109 109),Z3223⟩,⟨(R u65 Z447 65),(R u32 Z1399 32),(R u45 Z2330 45),Z3866⟩,⟨Z656,(R u63 Z1572 63),Z2630,Z3974⟩,⟨Z967,(R u45 Z1854 45),(R (R Z2938 u59 59) u185 185),Z4052⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4167,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1236,(R (R Z2193 u59 59) u171 171),(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z518,(R Z1443 u96 96),Z2374,Z3914⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u65 Z1694 65) 98),Z2699,Z3994⟩,⟨Z1032,(R u98 Z1950 98),Z3012,Z4087⟩⟩,⟨⟨Z315,Z1287,Z2235,Z3328⟩,⟨Z546,(R (R Z1495 u95 95) u125 125),(R Z2456 u176 176),Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),Z1754,Z2799,Z4013⟩,⟨(R u18 Z1081 18),Z2015,Z3085,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4138,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1161,Z2056,(R u63 Z3137 63)⟩,⟨(R (R Z374 u16 16) u136 136),(R (R Z1367 u59 59) u155 155),Z2270,Z3639⟩,⟨(R u45 Z627 45),Z1536,(R u98 (R u82 Z2577 82) 98),Z3958⟩,⟨Z935,(R u34 Z1801 34),Z2901,Z4037⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4155,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1211,(R u98 Z2148 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z455,Z1404,(R u45 Z2336 45),Z3897⟩,⟨(R Z670 u109 109),(R (R u32 Z1628 32) u160 160),Z2652,Z3978⟩,⟨(R u82 Z997 82),(R u45 Z1872 45),Z2965,Z4058⟩⟩,⟨⟨(R Z294 u66 66),Z1251,Z2205,(R u63 (R u32 Z3268 32) 63)⟩,⟨Z525,Z1452,(R u63 (R u45 Z2385 45) 63),Z3918⟩,⟨(R u80 Z808 80),(R u98 Z1731 98),(R Z2721 u181 181),Z4000⟩,⟨Z1044,(R Z1979 u167 167),(R u127 (R u123 Z3045 123) 127),Z4091⟩⟩,⟨⟨Z329,(R u18 Z1303 18),Z2242,Z3488⟩,⟨Z551,(R (R Z1499 u95 95) u125 125),(R (R Z2461 u16 16) u176 176),Z3937⟩,⟨(R u82 (R u65 Z864 65) 82),Z1766,(R u63 Z2808 63),Z4018⟩,⟨(R u82 Z1109 82),Z2021,(R (R Z3094 u59 59) u188 188),Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4117,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z1121 82),Z2034,(R u123 Z3105 123)⟩,⟨Z336,(R u82 Z1325 82),Z2255,Z3500⟩,⟨Z564,(R u32 Z1504 32),Z2488,Z3943⟩,⟨(R u82 Z903 82),Z1781,(R u63 Z2820 63),Z4025⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4143 u117 117),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1180 u95 95) u119 119),(R u45 Z2065 45),(R Z3198 u190 190)⟩,⟨(R u1 Z417 1),Z1381,(R u45 Z2287 45),Z3726⟩,⟨(R u45 Z633 45),(R u63 (R u32 Z1557 32) 63),Z2607,Z3964⟩,⟨Z950,(R u98 Z1829 98),(R (R Z2910 u119 119) u128 128),Z4043⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4160 u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1224,(R u98 Z2160 98),(R u63 Z3236 63)⟩,⟨Z498,Z1428,Z2343,Z3905⟩,⟨(R (R Z747 u16 16) u143 143),Z1659,Z2690,Z3983⟩,⟨(R u82 Z1009 82),(R u98 Z1932 98),Z2992,Z4063⟩⟩,⟨⟨Z302,Z1267,Z2224,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z536,(R Z1470 u157 157),(R u63 (R u45 Z2396 45) 63),Z3924⟩,⟨(R u80 Z818 80),(R u98 Z1739 98),Z2755,Z4006⟩,⟨Z1063,Z1997,(R u127 (R u123 Z3056 123) 127),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4121,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1139,Z2043,(R Z3123 u128 128)⟩,⟨Z343,Z1337,Z2261,Z3555⟩,⟨(R u80 Z610 80),(R u32 Z1515 32),Z2538,Z3949⟩,⟨(R u82 Z910 82),Z1791,(R u63 Z2826 63),(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1187 32),(R u45 Z2083 45),Z3220⟩,⟨(R u65 Z440 65),(R Z1388 u95 95),(R (R u45 Z2300 45) u173 173),Z3823⟩,⟨Z647,(R u63 Z1566 63),(R (R Z2620 u59 59) u179 179),Z3969⟩,⟨Z964,(R u98 Z1841 98),(R (R Z2933 u59 59) u185 185),Z4047⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4164,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1233 u96 96),Z2174,(R u63 Z3244 63)⟩,⟨Z512,Z1440,Z2369,Z3911⟩,⟨(R u80 Z751 80),(R u34 (R u1 Z1669 1) 34),Z2695,Z3990⟩,⟨Z1021,(R u98 Z1942 98),Z3004,Z4082⟩⟩,⟨⟨Z308,Z1280,Z2230,Z3321⟩,⟨Z543,Z1481,(R u63 Z2402 63),Z3929⟩,⟨(R (R u80 Z829 80) u96 96),Z1746,Z2793,Z4010⟩,⟨(R Z1075 u117 117),(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3063 123) 127),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4135,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1155 u151 151),Z2051,(R u63 Z3128 63)⟩,⟨Z347,(R (R Z1363 u59 59) u155 155),Z2267,Z3613⟩,⟨Z621,Z1533,(R u34 (R u18 Z2557 18) 34),Z3955⟩,⟨Z917,Z1798,Z2869,Z4033⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4152,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1196 32),(R Z2115 u109 109),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z449 65),(R u32 Z1400 32),(R u45 Z2331 45),Z3868⟩,⟨Z658,(R u63 Z1573 63),(R u123 Z2640 123),Z3975⟩,⟨(R u18 Z972 18),(R u45 Z1860 45),(R u123 Z2942 123),Z4053⟩⟩,⟨⟨(R u65 Z237 65),Z1239,(R (R Z2195 u59 59) u171 171),(R u63 Z3265 63)⟩,⟨Z519,(R Z1445 u96 96),Z2375,Z3915⟩,⟨(R u80 Z804 80),(R u98 (R u65 Z1695 65) 98),Z2701,Z3995⟩,⟨Z1038,Z1955,Z3013,Z4088⟩⟩,⟨⟨Z318,(R u18 Z1290 18),Z2236,Z3359⟩,⟨Z547,(R (R Z1496 u95 95) u125 125),(R (R Z2458 u16 16) u176 176),Z3934⟩,⟨(R u18 (R u1 Z840 1) 18),Z1763,(R Z2800 u117 117),Z4014⟩,⟨(R u18 Z1087 18),Z2016,Z3086,Z4108⟩⟩⟩,⟨⟨⟨⟨Z88,Z4139,Z88,Z88⟩,Z1167,Z2057,(R u63 (R u45 Z3138 45) 63)⟩,⟨(R u80 Z387 80),Z1369,Z2272,Z3641⟩,⟨(R u45 Z628 45),Z1545,(R u98 (R u82 Z2583 82) 98),Z3959⟩,⟨Z938,(R u34 Z1813 34),Z2904,Z4038⟩⟩,⟨⟨⟨Z194,Z4156,Z194,Z194⟩,Z1212,(R u98 Z2151 98),(R Z3229 u128 128)⟩,⟨Z486,(R u32 Z1412 32),(R u45 Z2337 45),Z3899⟩,⟨Z671,(R (R u32 (R Z1629 u16 16) 32) u160 160),Z2656,Z3979⟩,⟨(R u82 Z998 82),(R (R Z1899 u109 109) u117 117),Z2966,Z4059⟩⟩,⟨⟨(R Z295 u66 66),Z1254,(R u123 Z2206 123),(R u63 Z3269 63)⟩,⟨Z529,Z1453,(R u63 Z2388 63),Z3919⟩,⟨(R u80 Z810 80),(R u98 Z1732 98),(R Z2722 u181 181),Z4002⟩,⟨Z1046,(R Z1982 u167 167),(R u127 (R u123 Z3049 123) 127),Z4092⟩⟩,⟨⟨Z332,(R u82 Z1316 82),Z2247,Z3489⟩,⟨Z555,Z1500,(R u80 Z2474 80),Z3938⟩,⟨(R u82 (R u65 Z866 65) 82),Z1769,(R u63 Z2811 63),Z4020⟩,⟨(R u82 Z1113 82),Z2026,(R (R Z3096 u59 59) u188 188),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4118,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1126,Z2039,(R u123 Z3106 123)⟩,⟨Z340,(R u82 Z1329 82),Z2256,Z3505⟩,⟨Z565,Z1510,Z2499,Z3944⟩,⟨(R u82 Z906 82),Z1782,(R u63 Z2821 63),Z4026⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4144 u117 117),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1181 u95 95) u119 119),(R u45 Z2070 45),(R Z3199 u190 190)⟩,⟨(R u1 Z421 1),(R u123 Z1382 123),(R u45 Z2294 45),Z3756⟩,⟨(R u45 Z634 45),(R u63 (R u32 Z1560 32) 63),(R (R Z2615 u59 59) u179 179),Z3965⟩,⟨Z960,(R u98 Z1836 98),(R Z2911 u128 128),Z4044⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4161 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1227,(R u98 Z2161 98),(R u63 Z3238 63)⟩,⟨Z504,Z1429,Z2345,Z3906⟩,⟨(R (R Z748 u16 16) u143 143),(R u34 (R u1 Z1663 1) 34),Z2691,Z3984⟩,⟨(R u82 Z1010 82),(R u98 Z1936 98),Z2997,Z4064⟩⟩,⟨⟨Z304,Z1268,Z2227,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z539,(R Z1471 u157 157),(R u63 (R u45 Z2398 45) 63),Z3926⟩,⟨(R u80 Z821 80),(R u98 Z1740 98),Z2767,(R Z4007 u117 117)⟩,⟨(R Z1071 u117 117),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3057 123) 127),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4122,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1151 u151 151),Z2045,(R u63 Z3125 63)⟩,⟨Z344,Z1341,Z2262,Z3560⟩,⟨Z615,(R u32 Z1516 32),(R Z2539 u117 117),Z3950⟩,⟨(R u82 Z912 82),Z1794,Z2859,Z4030⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1190 32),Z2094,Z3221⟩,⟨(R u65 Z443 65),Z1394,(R (R u45 Z2302 45) u173 173),Z3848⟩,⟨Z650,(R u63 Z1569 63),(R u123 Z2628 123),Z3970⟩,⟨Z965,Z1850,(R (R Z2934 u59 59) u185 185),Z4048⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4165,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1234 u96 96),Z2181,(R u63 Z3245 63)⟩,⟨Z513,(R Z1441 u96 96),Z2370,Z3912⟩,⟨(R u80 Z752 80),(R u98 (R u65 Z1689 65) 98),Z2696,Z3991⟩,⟨Z1023,(R u98 Z1943 98),Z3007,Z4085⟩⟩,⟨⟨Z309,Z1283,Z2232,Z3325⟩,⟨Z544,Z1490,Z2435,Z3931⟩,⟨(R u18 (R u1 Z833 1) 18),Z1751,Z2794,Z4011⟩,⟨Z1076,(R (R Z2010 u111 111) u119 119),(R u123 Z3068 123),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4136 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1156,Z2053,(R u63 Z3135 63)⟩,⟨Z348,(R (R Z1364 u59 59) u155 155),Z2268,Z3632⟩,⟨(R u45 Z622 45),Z1534,(R u34 (R u18 Z2560 18) 34),(R Z3956 u117 117)⟩,⟨Z922,Z1799,Z2897,Z4034⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4153 u117 117),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u32 Z1199 32),Z2117,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z450 65),(R u32 Z1401 32),(R u45 Z2332 45),Z3895⟩,⟨(R Z666 u109 109),(R u32 Z1617 32),(R Z2643 u119 119),(R Z3976 u117 117)⟩,⟨(R u18 Z974 18),(R u45 Z1866 45),(R u123 Z2953 123),Z4054⟩⟩,⟨⟨(R u65 Z238 65),Z1247,(R (R Z2196 u59 59) u171 171),(R u63 Z3266 63)⟩,⟨Z522,(R Z1446 u96 96),(R Z2377 u109 109),Z3916⟩,⟨(R u80 Z805 80),(R u34 (R Z1729 u2 2) 34),Z2713,Z3996⟩,⟨Z1039,Z1958,Z3015,Z4089⟩⟩,⟨⟨Z320,(R u18 Z1297 18),Z2240,Z3385⟩,⟨Z548,(R (R Z1497 u95 95) u125 125),(R (R Z2459 u16 16) u176 176),(R Z3935 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1764,(R Z2802 u117 117),Z4016⟩,⟨(R u82 Z1103 82),Z2019,(R (R Z3092 u59 59) u188 188),(R Z4109 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4140,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1176 u95 95),Z2059,(R u63 Z3139 63)⟩,⟨(R u80 Z399 80),(R u123 Z1371 123),Z2273,Z3642⟩,⟨Z630,Z1546,(R u98 (R u82 Z2586 82) 98),Z3960⟩,⟨Z940,(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),Z4039⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4157,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1214,(R u98 Z2154 98),(R u63 Z3232 63)⟩,⟨Z489,(R u32 Z1413 32),(R u45 Z2338 45),Z3900⟩,⟨(R u80 Z710 80),(R (R u32 (R Z1630 u16 16) 32) u160 160),Z2678,Z3980⟩,⟨(R u82 Z999 82),(R (R Z1903 u109 109) u117 117),Z2969,(R Z4060 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1256,(R u123 Z2216 123),(R u63 Z3270 63)⟩,⟨Z530,Z1455,(R u63 Z2390 63),Z3921⟩,⟨(R u80 Z812 80),(R u98 Z1735 98),(R Z2724 u181 181),Z4003⟩,⟨Z1051,(R Z1983 u167 167),(R u127 (R u123 Z3050 123) 127),(R Z4093 u117 117)⟩⟩,⟨⟨Z333,(R u82 Z1319 82),Z2250,Z3491⟩,⟨Z556,(R u32 Z1501 32),(R u80 Z2476 80),Z3939⟩,⟨(R u18 (R Z900 u2 2) 18),Z1777,(R u63 Z2814 63),Z4021⟩,⟨(R u82 Z1114 82),Z2028,(R u123 Z3099 123),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4119 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1129,Z2040,Z3111⟩,⟨Z341,(R u82 Z1331 82),Z2257,Z3517⟩,⟨(R u80 Z597 80),(R u32 Z1512 32),Z2511,Z3945⟩,⟨(R u82 Z907 82),Z1789,(R u63 Z2823 63),Z4027⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4145,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R u45 Z2076 45),(R Z3200 u190 190)⟩,⟨(R u1 Z423 1),(R u123 Z1383 123),(R (R u45 Z2297 45) u173 173),Z3765⟩,⟨Z645,(R u63 (R u32 Z1562 32) 63),(R (R Z2616 u59 59) u179 179),Z3967⟩,⟨Z961,(R u98 Z1837 98),Z2912,(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4162,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1229 u96 96),Z2166,(R u63 Z3239 63)⟩,⟨(R Z506 u66 66),Z1430,Z2367,Z3907⟩,⟨(R (R Z749 u16 16) u143 143),(R u34 (R u1 Z1666 1) 34),Z2692,Z3986⟩,⟨(R u82 Z1011 82),(R u98 Z1937 98),Z2998,Z4080⟩⟩,⟨⟨Z305,Z1273,Z2228,Z3317⟩,⟨Z541,(R Z1473 u157 157),(R u63 Z2399 63),Z3927⟩,⟨(R (R u80 Z824 80) u96 96),(R u98 Z1742 98),Z2768,(R Z4008 u117 117)⟩,⟨(R Z1072 u117 117),(R Z2006 u111 111),(R u127 (R u123 Z3061 123) 127),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4123,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1153 u151 151),Z2046,(R u63 Z3126 63)⟩,⟨Z345,Z1344,Z2265,Z3561⟩,⟨Z618,Z1525,Z2541,Z3952⟩,⟨(R u82 Z914 82),Z1795,Z2862,Z4031⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1191 32),(R Z2111 u109 109),Z3222⟩,⟨(R u65 Z446 65),(R u32 Z1395 32),Z2329,Z3854⟩,⟨Z652,(R u63 Z1571 63),(R u123 Z2629 123),Z3972⟩,⟨Z966,Z1852,(R (R Z2935 u59 59) u185 185),Z4049⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4166,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1235,(R (R Z2191 u59 59) u171 171),(R u63 Z3246 63)⟩,⟨Z516,(R Z1442 u96 96),Z2371,(R Z3913 u117 117)⟩,⟨(R u80 Z755 80),(R u98 (R u65 Z1692 65) 98),Z2697,Z3992⟩,⟨Z1027,(R u98 Z1948 98),Z3010,Z4086⟩⟩,⟨⟨Z310,Z1285,Z2233,Z3327⟩,⟨Z545,(R Z1494 u95 95),Z2446,Z3932⟩,⟨(R u18 (R u1 Z836 1) 18),Z1752,Z2795,Z4012⟩,⟨(R u18 Z1077 18),Z2011,Z3071,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4137,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1158,Z2054,(R u63 (R u45 Z3136 45) 63)⟩,⟨Z349,(R (R Z1366 u59 59) u155 155),Z2269,Z3633⟩,⟨(R u45 Z625 45),Z1535,(R u34 (R u18 Z2561 18) 34),Z3957⟩,⟨Z926,(R u34 Z1800 34),Z2898,Z4036⟩⟩,⟨⟨⟨Z187,Z4154,Z187,Z187⟩,(R u32 Z1202 32),(R u98 Z2145 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z452 65),Z1403,(R u45 Z2333 45),Z3896⟩,⟨(R Z669 u109 109),(R (R u32 (R Z1627 u16 16) 32) u160 160),Z2647,Z3977⟩,⟨(R u18 Z981 18),(R u45 Z1867 45),(R Z2963 u125 125),Z4056⟩⟩,⟨⟨(R u65 Z239 65),Z1248,(R u123 Z2204 123),(R u63 Z3267 63)⟩,⟨Z524,Z1447,(R Z2380 u109 109),Z3917⟩,⟨(R u80 Z807 80),(R u98 Z1730 98),Z2716,Z3999⟩,⟨Z1043,Z1961,Z3016,Z4090⟩⟩,⟨⟨Z323,(R u18 Z1299 18),Z2241,Z3422⟩,⟨Z550,(R Z1498 u125 125),(R (R Z2460 u16 16) u176 176),Z3936⟩,⟨(R u82 (R u65 Z862 65) 82),Z1765,(R Z2804 u117 117),Z4017⟩,⟨(R u82 Z1107 82),Z2020,(R (R Z3093 u59 59) u188 188),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4141,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1177 u95 95) u119 119),Z2060,(R u63 (R u45 Z3140 45) 63)⟩,⟨Z402,Z1375,Z2274,Z3651⟩,⟨(R u45 Z631 45),(R Z1547 u96 96),(R u98 (R u82 Z2587 82) 98),Z3962⟩,⟨Z948,(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),Z4041⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4158 u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1215,(R u98 Z2157 98),(R u63 Z3234 63)⟩,⟨Z491,Z1423,(R u45 Z2339 45),Z3901⟩,⟨Z722,(R (R u32 (R Z1631 u16 16) 32) u160 160),Z2679,Z3981⟩,⟨(R u82 Z1000 82),Z1905,Z2990,Z4061⟩⟩,⟨⟨(R Z298 u66 66),Z1260,(R Z2218 u111 111),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z531,Z1464,(R u63 Z2392 63),Z3922⟩,⟨(R u80 Z814 80),(R u98 Z1736 98),(R Z2726 u181 181),Z4004⟩,⟨Z1052,(R Z1984 u167 167),(R u127 (R u123 Z3051 123) 127),(R Z4094 u117 117)⟩⟩,⟨⟨Z334,(R u82 Z1322 82),Z2252,Z3493⟩,⟨Z557,(R u32 Z1502 32),(R u80 Z2479 80),Z3940⟩,⟨(R u82 Z901 82),Z1778,(R u63 Z2815 63),Z4022⟩,⟨(R u82 Z1115 82),Z2029,(R u123 Z3100 123),Z4115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
