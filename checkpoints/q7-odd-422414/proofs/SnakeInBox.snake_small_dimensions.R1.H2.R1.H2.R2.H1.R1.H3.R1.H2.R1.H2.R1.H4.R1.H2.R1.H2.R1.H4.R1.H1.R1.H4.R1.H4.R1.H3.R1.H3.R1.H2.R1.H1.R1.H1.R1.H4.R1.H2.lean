import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133603213598867) (lf 4501537041969656250418) (lf 9518817198302440800262)) (node (lf 7674638256168252850316) (lf 12953559227) (lf 3326211) (lf 7674638256168252850316)) (node (lf 53330676293663) (lf 1712209) (lf 16241279004) (lf 53330676293663)) (node (lf 8633913991695816810658) (lf 4353927054535982366758) (lf 16643981366) (lf 8633913991695816810658))) (node (node (lf 10134610055) (lf 16443154581) (lf 8121147479) (lf 10134610055)) (node (lf 14161436819) (lf 12953460897) (lf 3285391) (lf 14161436819)) (node (lf 1368227) (lf 5973385299) (lf 16241279006) (lf 1368227)) (node (lf 1433647) (lf 16712016103) (lf 126456722931776) (lf 1433647))) (node (node (lf 9597722763) (lf 66524816023593) (lf 16712106168) (lf 9597722763)) (node (lf 1253401) (lf 118211393151111) (lf 126453501706256) (lf 1253401)) (node (lf 127005338443943) (lf 66526426882073) (lf 15704342563) (lf 127005338443943)) (node (lf 1450033) (lf 129758144512170) (lf 126457662455886) (lf 1450033))) (node (node (lf 25840603750407) (lf 32439015923739) (lf 1007735) (lf 25840603750407)) (node (lf 18144022454287) (lf 1695823) (lf 131951596797976) (lf 18144022454287)) (node (lf 15637881001) (lf 576514084926259232) (lf 126455514972206) (lf 15637881001)) (node (lf 132503030833297) (lf 7449927759) (lf 16643981408) (lf 132503030833297)))) (node (node (node (lf 1204363) (lf 1089973376418857106) (lf 134156727894194) (lf 1204363)) (node (lf 1812127763) (lf 12953559213) (lf 3326245) (lf 1812127763)) (node (lf 53328528777233) (lf 62128917192721) (lf 11677319198) (lf 53328528777233)) (node (lf 4094009387) (lf 128108608413863) (lf 117660227125306) (lf 4094009387))) (node (node (lf 13355901063) (lf 531455546046693414) (lf 7986896951) (lf 13355901063)) (node (lf 30238650343447) (lf 680003) (lf 3244411) (lf 30238650343447)) (node (lf 10773348927599370633250) (lf 4353854988144777773078) (lf 442403) (lf 10773348927599370633250)) (node (lf 61026049777679) (lf 16175145129) (lf 136352327729216) (lf 61026049777679))) (node (node (lf 13624270987) (lf 136902151184565) (lf 8255332411) (lf 13624270987)) (node (lf 828746454143238280) (lf 1908935) (lf 136349106503696) (lf 828746454143238280)) (node (lf 1035923583082487970) (lf 1728667) (lf 16241279011) (lf 1035923583082487970)) (node (lf 35737416622097) (lf 16175177963) (lf 136353267253326) (lf 35737416622097))) (node (node (lf 113809185431687) (lf 549472143847866410) (lf 909407) (lf 113809185431687)) (node (lf 423355959239426062) (lf 61028197523471) (lf 1335324) (lf 423355959239426062)) (node (lf 32438747488267) (lf 106994141352965631956762658) (lf 136351119769646) (lf 32438747488267)) (node (lf 132504104607889) (lf 132507057856721) (lf 16241279077) (lf 132504104607889)))) (node (node (node (lf 1543626759) (lf 12416622771) (lf 13724904574675183108148) (lf 1543626759)) (node (lf 10134659219) (lf 12886425774) (lf 3309875) (lf 10134659219)) (node (lf 53330676293649) (lf 16174948497) (lf 548894) (lf 53330676293649)) (node (lf 11611234445) (lf 127558852591782) (lf 128655343566906) (lf 11611234445))) (node (node (lf 10268778631) (lf 1515577) (lf 2039929) (lf 10268778631)) (node (lf 47832446984211) (lf 56630687948871) (lf 95667175669776) (lf 47832446984211)) (node (lf 1482921) (lf 14430126278) (lf 12886237248) (lf 1482921)) (node (lf 495421800352890894) (lf 4501501009324950700106) (lf 15435874371) (lf 495421800352890894))) (node (node (lf 11543879818) (lf 136902151184537) (lf 16443613373) (lf 11543879818)) (node (lf 17044376608787) (lf 1908873) (lf 10200989720) (lf 17044376608787)) (node (lf 7046897705) (lf 6510338127) (lf 11677384750) (lf 7046897705)) (node (lf 62126769446953) (lf 131957302050988) (lf 128657222615126) (lf 62126769446953))) (node (node (lf 783705509597364358) (lf 12685107371) (lf 8658034753) (lf 783705509597364358)) (node (lf 18144022470673) (lf 4058707078016750108686) (lf 12885426204) (lf 18144022470673)) (node (lf 129204361732267) (lf 133056343859362) (lf 13825065014) (lf 129204361732267)) (node (lf 32439284441139) (lf 132506990739632) (lf 133056342933606) (lf 32439284441139)))) (node (node (node (lf 4764917767) (lf 12685090997) (lf 16712114357) (lf 4764917767)) (node (lf 12013723795) (lf 576496490189815840) (lf 3342675) (lf 12013723795)) (node (lf 319523) (lf 14430134419) (lf 827422) (lf 319523)) (node (lf 15906250925) (lf 66527500754985) (lf 12885450816) (lf 15906250925))) (node (node (lf 1812062219) (lf 35737953558553) (lf 4722911483302723125304) (lf 1812062219)) (node (lf 118207768879251) (lf 15503909063) (lf 9664225296) (lf 118207768879251)) (node (lf 30239724216359) (lf 118211594469526) (lf 14362632278) (lf 30239724216359)) (node (lf 11879702671) (lf 130307900334251) (lf 16643981379) (lf 11879702671))) (node (node (lf 43432789811215) (lf 1531963) (lf 1056891) (lf 43432789811215)) (node (lf 32437673615371) (lf 13893197963) (lf 117657945423896) (lf 32437673615371)) (node (lf 12416589993) (lf 6375989279) (lf 113261375242286) (lf 12416589993)) (node (lf 106114751783057) (lf 7584210991) (lf 15435874400) (lf 106114751783057))) (node (node (lf 97317584773257) (lf 1548349) (lf 3162371) (lf 97317584773257)) (node (lf 35736342749209) (lf 936862535504150670) (lf 786460) (lf 35736342749209)) (node (lf 129205167055019) (lf 958565) (lf 15435874358) (lf 129205167055019)) (node (lf 92487031319405306755432466) (lf 1990771) (lf 136355146301546) (lf 92487031319405306755432466))))) (node (node (node (node (lf 1138823) (lf 837768498751226002) (lf 134706483716307) (lf 1138823)) (node (lf 7674638256168252850312) (lf 12685107381) (lf 3350935) (lf 7674638256168252850312)) (node (lf 35736342732825) (lf 62128917192783) (lf 16643981340) (lf 35736342732825)) (node (lf 8633859947400709554314) (lf 4353927053985891008550) (lf 105565599039546) (lf 8633859947400709554314))) (node (node (lf 11208351879) (lf 31339772796951) (lf 8121147447) (lf 11208351879)) (node (lf 99516071190675) (lf 869298094524989600) (lf 3277173) (lf 99516071190675)) (node (lf 1400995) (lf 7852433491) (lf 16643981342) (lf 1400995)) (node (lf 26941189349415) (lf 136904835915945) (lf 128655746220096) (lf 26941189349415))) (node (node (lf 11476770955) (lf 66524816023577) (lf 16712007864) (lf 11476770955)) (node (lf 101715094462601) (lf 127007486173319) (lf 128652524994576) (lf 101715094462601)) (node (lf 127004935774343) (lf 66526963769429) (lf 15704809578) (lf 127004935774343)) (node (lf 35737416622125) (lf 129758144315562) (lf 128656685744206) (lf 35737416622125))) (node (node (lf 43432789794823) (lf 67623924949035) (lf 1007727) (lf 43432789794823)) (node (lf 17044242358287) (lf 61028331806791) (lf 133051108442136) (lf 17044242358287)) (node (lf 15637749897) (lf 4722803383716452892704) (lf 128654538260526) (lf 15637749897)) (node (lf 106114751733905) (lf 7449927727) (lf 15435874405) (lf 106114751733905)))) (node (node (node (lf 1335435) (lf 1482805) (lf 134156727763122) (lf 1335435)) (node (lf 5570224147) (lf 1581243) (lf 3309863) (lf 5570224147)) (node (lf 53330676293661) (lf 16174948559) (lf 442398) (lf 53330676293661)) (node (lf 4094042157) (lf 127558852821190) (lf 12483035194) (lf 4094042157))) (node (node (lf 13356032135) (lf 531455546046693398) (lf 7986798679) (lf 13356032135)) (node (lf 47830836387863) (lf 811075) (lf 83572547584016) (lf 47830836387863)) (node (lf 1384611) (lf 4353854988144777674774) (lf 1335350) (lf 1384611)) (node (lf 495422350444281894) (lf 16712016041) (lf 13825065027) (lf 495422350444281894))) (node (node (lf 13624369291) (lf 136901614280857) (lf 8255266875) (lf 13624369291)) (node (lf 828750302635278472) (lf 1630345) (lf 10200776728) (lf 828750302635278472)) (node (lf 1035920284480454790) (lf 1663131) (lf 16241680498) (lf 1035920284480454790)) (node (lf 62126769446959) (lf 132507057873069) (lf 14362083414) (lf 62126769446959))) (node (node (lf 113811198713999) (lf 549472143847866394) (lf 576527830432464990) (lf 113811198713999)) (node (lf 423355409148067854) (lf 4058707078566841499718) (lf 11677319196) (lf 423355409148067854)) (node (lf 58827831894059) (lf 106994141370980030466244642) (lf 12482723894) (lf 58827831894059)) (node (lf 7084346957107568115856) (lf 132507057856689) (lf 16643981413) (lf 7084346957107568115856)))) (node (node (node (lf 2617368583) (lf 12685058227) (lf 16712114419) (lf 2617368583)) (node (lf 12013707411) (lf 1581121) (lf 3309881) (lf 12013707411)) (node (lf 106113677861009) (lf 1728595) (lf 13825064990) (lf 106113677861009)) (node (lf 15906218155) (lf 127008761233574) (lf 131953878499386) (lf 15906218155))) (node (node (lf 92919001391241) (lf 35737953558581) (lf 4722911483303528562776) (lf 92919001391241)) (node (lf 30238650327047) (lf 14430101703) (lf 9664118800) (lf 30238650327047)) (node (lf 1482925) (lf 118211594469526) (lf 13825064995) (lf 1482925)) (node (lf 11879702699) (lf 4501501009324950700074) (lf 15704342595) (lf 11879702699))) (node (node (lf 1171471) (lf 136901614182553) (lf 2007229) (lf 1171471)) (node (lf 17044376608779) (lf 127557309087880) (lf 102264782405656) (lf 17044376608779)) (node (lf 11879653543) (lf 6510338079) (lf 102266258800686) (lf 11879653543)) (node (lf 62126769446929) (lf 7584211051) (lf 131955757547606) (lf 62126769446929))) (node (node (lf 44532435656719) (lf 12550824091) (lf 8657969249) (lf 44532435656719)) (node (lf 35736342749213) (lf 114912858300559) (lf 548892) (lf 35736342749213)) (node (lf 102815948431499) (lf 133056612294818) (lf 14362001462) (lf 102815948431499)) (node (lf 63225610018867) (lf 132506990543024) (lf 136354877866086) (lf 63225610018867)))) (node (node (node (lf 9597689991) (lf 12416622741) (lf 136355885498548) (lf 9597689991)) (node (lf 14161207443) (lf 12953559225) (lf 3318163) (lf 14161207443)) (node (lf 352291) (lf 133605092909203) (lf 15435874334) (lf 352291)) (node (lf 12684992653) (lf 136905372803303) (lf 113262583201856) (lf 12684992653))) (node (node (lf 2885804043) (lf 66524816023607) (lf 136905641238713) (lf 2885804043)) (node (lf 118207768879239) (lf 14430036103) (lf 113259361976336) (lf 118207768879239)) (node (lf 56628540153895) (lf 53332287348821) (lf 786467) (lf 56628540153895)) (node (lf 11745452175) (lf 130307900137643) (lf 117661569302606) (lf 11745452175))) (node (node (lf 43433863553039) (lf 67624059232307) (lf 1056887) (lf 43433863553039)) (node (lf 12550627475) (lf 129206509461643) (lf 10201333784) (lf 12550627475)) (node (lf 11879653513) (lf 53332287299617) (lf 117659421818926) (lf 11879653513)) (node (lf 132503030849681) (lf 7449960551) (lf 15704342624) (lf 132503030849681))) (node (node (lf 6493974569610265067656) (lf 35738222026781) (lf 3187075) (lf 6493974569610265067656)) (node (lf 53328528793625) (lf 114363102478478) (lf 15435874332) (lf 53328528793625)) (node (lf 129204361715851) (lf 1892455) (lf 15704342582) (lf 129204361715851)) (node (lf 102816485367955) (lf 64329148424243) (lf 133057014022256) (lf 102816485367955))))) (node (node (node (node (lf 1204359) (lf 1089973376486105250) (lf 134706483585203) (lf 1204359)) (node (lf 7674638256168252833928) (lf 12685107373) (lf 3178789) (lf 7674638256168252833928)) (node (lf 53328528777241) (lf 53331750412305) (lf 286750) (lf 53328528777241)) (node (lf 8633913990596238000266) (lf 128108608643271) (lf 12482797626) (lf 8633913990596238000266))) (node (node (lf 13355835527) (lf 65424767508519) (lf 7986896999) (lf 13355835527)) (node (lf 12080816274) (lf 581699) (lf 3252619) (lf 12080816274)) (node (lf 1466531) (lf 1761367) (lf 11677319203) (lf 1466531)) (node (lf 26941189316623) (lf 16712081641) (lf 131954281152576) (lf 26941189316623))) (node (node (lf 10403045515) (lf 94300641436780481642561560) (lf 136905574121656) (lf 10403045515)) (node (lf 720660063086346376) (lf 127008023044231) (lf 131951059927056) (lf 720660063086346376)) (node (lf 127005338427527) (lf 66526963769369) (lf 16107044899) (lf 127005338427527)) (node (lf 62125695688749) (lf 129207784521898) (lf 131955220676686) (lf 62125695688749))) (node (node (lf 43433863667727) (lf 67623924949019) (lf 974959) (lf 43433863667727)) (node (lf 423355959239458838) (lf 44535523106831) (lf 136349643374616) (lf 423355959239458838)) (node (lf 1400875) (lf 1859683) (lf 131953073193006) (lf 1400875)) (node (lf 132504104607913) (lf 7449731119) (lf 15704342629) (lf 132504104607913)))) (node (node (node (lf 1335443) (lf 3825639475) (lf 133605831098546) (lf 1335443)) (node (lf 3422773267) (lf 1581231) (lf 3162411) (lf 3422773267)) (node (lf 53328528744465) (lf 14027448465) (lf 12482723870) (lf 53328528744465)) (node (lf 11879686315) (lf 127558852821158) (lf 12483076154) (lf 11879686315))) (node (node (lf 7305658333200028598407) (lf 531455546046595094) (lf 7986798647) (lf 7305658333200028598407)) (node (lf 47832447000599) (lf 1459221260487196738) (lf 9663905808) (lf 47832447000599)) (node (lf 1417379) (lf 4353854987594686316566) (lf 12482723875) (lf 1417379)) (node (lf 495422350444281870) (lf 1117024664621465768) (lf 14362001475) (lf 495422350444281870))) (node (node (lf 13624500363) (lf 106115288604825) (lf 1702428286762434618) (lf 13624500363)) (node (lf 828750302635262088) (lf 1908945) (lf 10200793112) (lf 828750302635262088)) (node (lf 3825541159) (lf 14094516378) (lf 16643981347) (lf 3825541159)) (node (lf 62125695688721) (lf 15906726061) (lf 14362124374) (lf 62125695688721))) (node (node (lf 113811198697611) (lf 549472143847800858) (lf 8658034801) (lf 113811198697611)) (node (lf 1318945) (lf 4058707078566841499662) (lf 442396) (lf 1318945)) (node (lf 90068884478223274941366282) (lf 133606435250403) (lf 12885426230) (lf 90068884478223274941366282)) (node (lf 8855301943827497320616) (lf 132507057660081) (lf 128658296356966) (lf 8855301943827497320616)))) (node (node (node (lf 4764852231) (lf 12148170901) (lf 136905641320629) (lf 4764852231)) (node (lf 14161191059) (lf 576496490458316832) (lf 3350935) (lf 14161191059)) (node (lf 12886220952) (lf 12470512450370236071954) (lf 14362001438) (lf 12886220952)) (node (lf 12685025453) (lf 1908841) (lf 133053390143546) (lf 12685025453))) (node (node (lf 10268844169) (lf 66524279136309) (lf 4722911483303528562744) (lf 10268844169)) (node (lf 47830836371463) (lf 15503843527) (lf 102264245534736) (lf 47830836371463)) (node (lf 98967590600866) (lf 14430126230) (lf 13825761358) (lf 98967590600866)) (node (lf 11879702695) (lf 4501501008774590709802) (lf 16107044931) (lf 11879702695))) (node (node (lf 17043571204103) (lf 864792845361676440) (lf 1941693) (lf 17043571204103)) (node (lf 32437673631771) (lf 1663051) (lf 105563317338136) (lf 32437673631771)) (node (lf 12416524455) (lf 6376054863) (lf 105564793733166) (lf 12416524455)) (node (lf 132503030849709) (lf 7584211047) (lf 133055269191766) (lf 132503030849709))) (node (node (lf 88520417992841) (lf 12550758555) (lf 8657969217) (lf 88520417992841)) (node (lf 53328528793629) (lf 113813078204559) (lf 13825064988) (lf 53328528793629)) (node (lf 129205167038635) (lf 827491) (lf 786486) (lf 129205167038635)) (node (lf 32439284424723) (lf 132506722107568) (lf 131957099724906) (lf 32439284424723)))) (node (node (node (lf 10134560903) (lf 16443187381) (lf 8121147507) (lf 10134560903)) (node (lf 12013756563) (lf 12953559217) (lf 3260771) (lf 12013756563)) (node (lf 417827) (lf 16309182611) (lf 15704342558) (lf 417827)) (node (lf 15906349229) (lf 16175145191) (lf 117660629778496) (lf 15906349229))) (node (node (lf 5033287691) (lf 66524279136297) (lf 16712106216) (lf 5033287691)) (node (lf 83573018345606) (lf 15503777927) (lf 117657408552976) (lf 83573018345606)) (node (lf 56628540203047) (lf 66526963769431) (lf 1335392) (lf 56628540203047)) (node (lf 11745419407) (lf 129207851638955) (lf 13825212494) (lf 11745419407))) (node (node (lf 25840603750411) (lf 67624059232299) (lf 1056879) (lf 25840603750411)) (node (lf 12550627467) (lf 15772246155) (lf 126454038577176) (lf 12550627467)) (node (lf 15637815465) (lf 576514084926324816) (lf 11677728814) (lf 15637815465)) (node (lf 106114751766673) (lf 7449960527) (lf 16107044960) (lf 106114751766673))) (node (node (lf 7674566190327676371080) (lf 35738221977629) (lf 3227907) (lf 7674566190327676371080)) (node (lf 35736342749201) (lf 114363102445710) (lf 15704342556) (lf 35736342749201)) (node (lf 129205167022219) (lf 4353927054535982596166) (lf 16107044918) (lf 129205167022219)) (node (lf 133603213615283) (lf 4501537042520553046098) (lf 136355548954736) (lf 133603213615283))))) (node (node (node (node (lf 1335431) (lf 1089970077883973778) (lf 134156727894226) (lf 1335431)) (node (lf 1204243) (lf 12953559221) (lf 3309861) (lf 1204243)) (node (lf 35736342732817) (lf 62128917192781) (lf 1335326) (lf 35736342732817)) (node (lf 1417261) (lf 128108608643239) (lf 113262180548666) (lf 1417261))) (node (node (lf 11208417415) (lf 65424767508503) (lf 7986896983) (lf 11208417415)) (node (lf 1237015) (lf 614467) (lf 3187075) (lf 1237015)) (node (lf 1859747) (lf 4353854988144777773126) (lf 11678277678) (lf 1859747)) (node (lf 61026184060943) (lf 136905372803241) (lf 133053792796736) (lf 61026184060943))) (node (node (lf 11476787339) (lf 106115288703129) (lf 8255332459) (lf 11476787339)) (node (lf 828750302635278484) (lf 1712327) (lf 133050571571216) (lf 828750302635278484)) (node (lf 783718705347707014) (lf 1728715) (lf 16107462768) (lf 783718705347707014)) (node (lf 35737416622121) (lf 1941613) (lf 133054732320846) (lf 35737416622121))) (node (node (lf 113809185431691) (lf 270248416591036442) (lf 974943) (lf 113809185431691)) (node (lf 423355959239458830) (lf 61028331806735) (lf 245788) (lf 423355959239458830)) (node (lf 32438747504683) (lf 63229100089443) (lf 133052584837166) (lf 32438747504683)) (node (lf 132503030800529) (lf 62129856716849) (lf 16107044965) (lf 132503030800529)))) (node (node (node (lf 89070240874630) (lf 4094107701) (lf 2007157) (lf 89070240874630)) (node (lf 5570256915) (lf 1532079) (lf 3309867) (lf 5570256915)) (node (lf 53330676293657) (lf 132505178595473) (lf 12885426206) (lf 53330676293657)) (node (lf 12684992683) (lf 1044962122311188646) (lf 126456320278586) (lf 12684992683))) (node (node (lf 9731907719) (lf 531454995955236886) (lf 7986667575) (lf 9731907719)) (node (lf 30238650327059) (lf 1630279) (lf 9663922192) (lf 30238650327059)) (node (lf 1417385) (lf 118211661586583) (lf 12483584058) (lf 1417385)) (node (lf 495422350444249102) (lf 1925227) (lf 786499) (lf 495422350444249102))) (node (node (lf 95117487743115) (lf 136902151184553) (lf 2007277) (lf 95117487743115)) (node (lf 1269787) (lf 1712265) (lf 95667712540696) (lf 1269787)) (node (lf 3825606697) (lf 6510338135) (lf 16644333688) (lf 3825606697)) (node (lf 62126769446957) (lf 16175177901) (lf 126458199326806) (lf 62126769446957))) (node (node (lf 113811198697607) (lf 549471593488007194) (lf 8658034785) (lf 113811198697607)) (node (lf 18144022470681) (lf 4058707078566841466894) (lf 12482723868) (lf 18144022470681)) (node (lf 90068884532266470469812234) (lf 128658297348258) (lf 548918) (lf 90068884532266470469812234)) (node (lf 1466419) (lf 132506990739664) (lf 131956831289446) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 16443154611) (lf 16443662517) (lf 2617434119)) (node (lf 10403111059) (lf 576496490458251296) (lf 3342661) (lf 10403111059)) (node (lf 12886220944) (lf 16309215443) (lf 786462) (lf 12886220944)) (node (lf 11879686285) (lf 66528037642343) (lf 136351925076026) (lf 11879686285))) (node (node (lf 1138699) (lf 35737953558569) (lf 4722911483303528431672) (lf 1138699)) (node (lf 47832447049751) (lf 13893165191) (lf 105562780467216) (lf 47832447049751)) (node (lf 1368103) (lf 14430027926) (lf 14362001443) (lf 1368103)) (node (lf 97318524477583) (lf 130307900334283) (lf 16241279043) (lf 97318524477583))) (node (node (lf 25840603766799) (lf 1116998273120764072) (lf 16376496316) (lf 25840603766799)) (node (lf 32437673615379) (lf 15772278987) (lf 113259898847256) (lf 32437673615379)) (node (lf 15637749927) (lf 6376054815) (lf 11677491246) (lf 15637749927)) (node (lf 132503030849705) (lf 7584211023) (lf 136353804124246) (lf 132503030849705))) (node (node (lf 114909770817679) (lf 846779546229620890) (lf 8657838145) (lf 114909770817679)) (node (lf 18144022437905) (lf 114363102478534) (lf 14362001436) (lf 18144022437905)) (node (lf 129204227498123) (lf 860261) (lf 827446) (lf 129204227498123)) (node (lf 63225878470707) (lf 1085497268139327664) (lf 133056611369066) (lf 63225878470707)))) (node (node (node (lf 11208302727) (lf 12685058197) (lf 8121147495) (lf 11208302727)) (node (lf 14161240211) (lf 12953526449) (lf 3342691) (lf 14161240211)) (node (lf 811043) (lf 133055269986450) (lf 16107044894) (lf 811043)) (node (lf 8707709976289488486540) (lf 132506789404841) (lf 12885688384) (lf 8707709976289488486540))) (node (node (lf 2885902347) (lf 66524279136281) (lf 136905574121656) (lf 2885902347)) (node (lf 117657878806662) (lf 127008023109831) (lf 9664462864) (lf 117657878806662)) (node (lf 88859811084653856798556166) (lf 53332287348761) (lf 15436374118) (lf 88859811084653856798556166)) (node (lf 792729753094504590) (lf 129758144512202) (lf 13825253454) (lf 792729753094504590))) (node (node (lf 43432789794827) (lf 67624059232283) (lf 1056863) (lf 43432789794827)) (node (lf 18144022454295) (lf 128656686538890) (lf 128653061865496) (lf 18144022454295)) (node (lf 12416524425) (lf 576514084926324768) (lf 11677769774) (lf 12416524425)) (node (lf 132504104607917) (lf 7449960495) (lf 16241279072) (lf 132504104607917))) (node (node (lf 7674638247921714299016) (lf 35738221912093) (lf 3293443) (lf 7674638247921714299016)) (node (lf 53328528793617) (lf 113813011087502) (lf 16107044892) (lf 53328528793617)) (node (lf 6862972516324592599178) (lf 4353927054535982596134) (lf 16241279030) (lf 6862972516324592599178)) (node (lf 133602810945683) (lf 4501537042520553046066) (lf 136355683172466) (lf 133602810945683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1572300c3170661 0x1552301c4bf039a 0x12da302c1cd03a6 0x181630284b10396) (w 0xbaa303c3d705d5 0x182618183d706a2 0x182e1ea83d70b81 0x183617f82c705f5)) (q (w 0x1582307c41f06f9 0x1592308c5ef07b2 0x184630883d507c6 0xa62309c0570359) (w 0x4f41c146158392 0x18661a284dc8c2f 0x17f42ee834509c1 0x187602380708c37))) (q (q (w 0x18662f986190bb1 0x8a230fc36d0715 0x8417e46218476 0x189609e81aa8c47) (w 0x13fa313c1cb0531 0x2ec19b462984f6 0xf4c1ed85ee8c57 0x15a4210855a8c5b)) (q (w 0x108421785808c5f 0x175c21185728c63 0x108c2bc46338c62 0x10b42f94635883e) (w 0x6b231ac6350b02 0x1424286863782d6 0x40407e84be8c73 0x494100800e8c77)))) (q (q (q (w 0x18fe0e581aa8c7b 0x3a2320c2c7066d 0x191607d86438152 0x115a323c2110405) (w 0xfba324c18f0326 0xb5c27e464b8792 0x104c205464d89ea 0x19461e483be8c9f)) (q (w 0x1422329c3a50879 0x11dc2874655851a 0x14c400746578a2e 0x196629e800e8a63) (w 0xbda297c52f001d 0xd5c2dd465b857e 0xd5428a465d8a26 0x15c232ec65d06b2))) (q (q (w 0x145232fc5c90846 0x3a330c50b085e 0x8ec2eb452b8a56 0x1602331c59d0ae6) (w 0x19962ba8573067a 0x1782333c3d9035d 0x19a62ba859f0476 0x165a29cc5390269)) (q (w 0x148a335c5890842 0x19be285866d8846 0x19c628f83d70a25 0x120e09484830911) (w 0x145a244c4130881 0x169a339c357069e 0x16a233ac5a9083a 0x178233bc56d0846))))) (q (q (q (q (w 0x102233cc5750846 0xacc17e467b8826 0x19fe209843c8cfb 0x1a062e9839b0b9d) (w 0x1a0e28b846f0a45 0x1a1623684730bc1 0x1a1e2cf846f0b51 0x1a1c23b84710bc1)) (q (w 0x15d423785808d0f 0x87e10f80a48d13 0xbf417b804900e1 0x147c1e9851c8d17) (w 0x146c1f085128d1b 0x144c1ee851c8d1f 0x163c13d84fa8d23 0x140413d85948d27))) (q (q (w 0x149e293800e8d2b 0x145229ac535001d 0x19ce33985cb06a6 0x1a5e2ec83530a35) (w 0x1a6629083670a39 0xd4c2ef83670bb5 0x854052469b8d32 0x14f41a985068d3b)) (q (w 0x176423785f28a7b 0x54c0ab83f48d3f 0xfcc16683f08d43 0xf6c1ea85f48d47) (w 0x146c06a84fa8d4b 0x11bc2fe46a78b1e 0x1592342c6850bba 0x158a354c5f507be)))) (q (q (q (w 0x1aa635483d907a6 0x1aae2ad833d0ad1 0x1ab62ae83df0bb5 0x6760c7819d0785) (w 0x9b2357c2c305f9 0x7dc13546b182d6 0x1ad60aa81488d67 0xbfa35bc345086d)) (q (w 0x7040d646b98582 0x1af618082fc8d77 0x11e235fc1f7045d 0x4a40008485094e) (w 0x17e411d85a28d83 0x11ec23c80008d87 0x11ee1b383b288f3 0x9a235bc23f0d6d))) (q (q (w 0x8fc11646c583ee 0x1b2611c822c8d8f 0xa62365c1ef0455 0x8ec27246cd8382) (w 0x4840a446cf8472 0x165c0b585688293 0x154411d85548da3 0x1b5609e81b08da7)) (q (w 0xbfa1b8c12706e1 0x1241e246d785ae 0x4f40d746d9808e 0x1b7611d82988db7) (w 0xffa36fc3c90781 0xd4c28946e1881e 0xd6428b46e386a2 0xb5c371c6e30b7a)))))) (q (q (q (q (q (w 0x1b9e13d82948dcb 0x6aa374c1f70451 0x8ec28746eb839a 0x15d41a9850a8ddb) (w 0x1bc60fb84008ddf 0x1bce06d83190699 0x8aa29ec53d001d 0x2e419946f58152)) (q (w 0x15741a985088def 0x176c1a9851c8df3 0x1bf618582fc8df7 0xa5a37fc39d07dd) (w 0xb5c1a6470184f2 0x15940e484c48e07 0x16a2382c1a10396 0xacc19b4707847e))) (q (q (w 0x1c2e18b834c8e13 0xbea386c2bf05fd 0xacc17b470f808a 0x1c4e04b83348e23) (w 0x143a38ac2c10671 0xdfa38bc59f06a6 0x8c41154719827a 0x1c7610882548e37)) (q (w 0x1c7e205840f086d 0x1c860f881f50d81 0x11a423383970e31 0x4ae095800e8e47) (w 0x8ba392c1cd035d 0xc5c19a4727827a 0x1cae13d82968e53 0xbda396c4590529)))) (q (q (q (w 0x584220472f85ae 0x15c2594731887a 0x1ada39ac5510e67 0xb1c1c846b78846) (w 0x11c414a4737859a 0x1cee0f283f08e73 0x1cf61eb830305d9 0x39239fc39b07e9)) (q (w 0xd1421c474181aa 0xafc19c4743872e 0xbf4011868a8e8b 0x1c3e025870e8d17) (w 0xcaa3a3c3e508d5 0xc141764749815a 0x164074474b80b2 0x1d3e05b832a8e9b))) (q (q (w 0xdf23a8c0b701c9 0x125c1564753872a 0x125e1cb860e855b 0xd82307c6550aa9) (w 0xfa421e47558602 0xcc4014833487d3 0xbec01282f68eaf 0x1d6e180835c8eb3)) (q (w 0xd723aec0ff06c1 0x3d41b0475f8606 0xe340aa84428ec3 0xb0c1c947638746) (w 0x1d9e1cd843c8ecb 0xd7a3b4c0a901c9 0x40c14a476b81ea 0x107c23684328edb))))) (q (q (q (q (w 0x2e42674433872e 0x8aa3b7c345066a 0x3741a64771816e 0xdf6158837c8ee7) (w 0x3923b0c76109d5 0xafc198477581ea 0x1de61cd83ee8eef 0x1a723bdc2390531)) (q (w 0x49c1b740938126 0x51e090814686df 0x81a1b9c12706e5 0x48c0bf4207824a) (w 0x606091818082ff 0x60a0c2c1230309 0x4840a541838246 0x82609282088297))) (q (q (w 0x80a102c1250409 0x4943234203824a 0x1a7609086b48c8f 0x10420b6c11b02d9) (w 0x46c0b7437986f2 0x7e608e81f882df 0x4fa18ac2a90629 0x47c1b4413f8232)) (q (w 0xdae08f836a86d3 0x1ada208c3530c89 0xd3c195464588de 0x1ade1a980e48d6b) (w 0x1d0a3a7c42f0e9d 0xcfc3a4474388de 0x1df6217846a8e93 0x223fc47f0001)))) (q (q (q (w 0x11f400044818902 0x11f624281288003 0x1132094c4870251 0x129c246444d8952) (w 0x62528000890b 0x11fa243c4a10939 0x1254240447f8936 0x486090800e8903)) (q (w 0x3a093c127001d 0x49400741238246 0x4b6096800e824b 0x3a246c507001d) (w 0x152c00744958a7e 0x12762a3800e8937 0x3a250c4e9001d 0x150c00744a58a9e))) (q (q (w 0x1e0038134801f 0x4d2005c00b0269 0xaac1b4400d801a 0xda6155836a826b) (w 0xda209ac3750269 0x108c310436986ea 0xdd61ab875086d7 0x18fa253c3510e79)) (q (w 0xd5c3a744a987b2 0x141e20f874289d3 0x11aa29fc42f0e91 0x1c092454387b6) (w 0x11fc24845478016 0x152e1ee846a8923 0x80a2a7c4230aa1 0x1a2c1c846218426))))))) (q (q (q (q (q (q (w 0x1d0e02381828e7b 0x12623a4c6cd07e5 0x1c293474f8902 0x11aa3a8c00b001a) (w 0x2dc074477f8846 0x1e0e225846a8f03 0x11aa3c2c3d708d5 0x1d423c3c5510852)) (q (w 0xcda3c4c249049e 0x103c1fe478b814e 0x1e36024852687fb 0xa623c7c44708d5) (w 0x112423547918462 0x1bdc05d85268f27 0x1e142b247958666 0x1e6621485508f2f))) (q (q (w 0xdd23c8c7910881 0x152c2b1479b819e 0x1e7601283388a97 0xe2a3afc75f0ac9) (w 0x1e8615c879f873a 0xcda3d1c2b90715 0xdb43d047a58572 0xb2416383ee8f4f)) (q (w 0x1eae11080c88f53 0xefa3d6c1e907e9 0x105c20447af86da 0xf400884808f63) (w 0x4a201ec2ef05d6 0xa64105827f0482 0x79c2aa8751052e 0x14942af81c103d2)))) (q (q (q (w 0x3d4085860e8483 0xc5401e84988abf 0xf6193832b0116 0x22e25881e10481) (w 0x158c1ce875b0c95 0x15941f083dd0ac2 0x18bc235862f0f0a 0x183e01381468483)) (q (w 0xe4432581530c82 0xf2435182b9073a 0xf841ee85610ac6 0xae4198462f8aca) (w 0x1e14317846a8f67 0x9062b4854f0482 0xe44317c153028d 0xae41ce86a30c56))) (q (q (w 0x1ea43ca47858792 0xdc41df82dd068e 0x152c3c2c3c90f0a 0x9041a284cf0d56) (w 0x11fc04547958ad2 0x34402c806307ee 0x101c07280e9089e 0x192c01b836f01ea)) (q (w 0x149c28482b909d6 0x1d5c05382c70592 0xc5c3b783350662 0x1aac29285570f2a) (w 0x153c3cb85690482 0x85c101408b8ad2 0xe4c164838c8483 0x153e18183628a4b))))) (q (q (q (q (w 0x1aac3b5c76b0a11 0xb1419b479589d6 0xf243d483308f2f 0x1dd606a87748f6b) (w 0x13ac19a80a70a12 0x1ede2248567062e 0x1554369855f0e91 0xc0418284b103d2)) (q (w 0x158c1ae83c90d46 0x13ac2b48567088e 0x1e1426783450116 0x111c2b187950ad2) (w 0x15522afc08b0ace 0xc0c1b0810b0516 0x154c275855f0aca 0x157e04587950f6e))) (q (q (w 0xdbc203844f0f51 0xcc418b87b50572 0xb5430346d3862e 0x1dbc29380dd0e16) (w 0xcc415782bb0ebe 0xc5c36985650606 0x15a43db85530abe 0x1022045c7950116)) (q (w 0x149a2afc41703fa 0xdc2303c0bb0172 0x24405246d3873a 0x1572048c0cb019a) (w 0xc0c1b0408b8116 0x1dbe0ac84428ebf 0xc0c2b283a50c95 0xac0a347858602)))) (q (q (q (w 0x1d8c3dbc38d0716 0x1eee1d0838a8f73 0x110a3d1c3a10f45 0x1e143b047bd84a2) (w 0x14242ae808b0ec3 0x1efe0aa81468f0b 0x1ee22a5c7850a95 0x1e642a547858736)) (q (w 0x1d842ae454b8ace 0x152c22385630a12 0xfc22a5c08b0ace 0x1d861e483a70ede) (w 0x7aa3b7c4190ea1 0xc041f947c1831a 0x1f1616483308f87 0xfda3e3c31d0819))) (q (q (w 0x29c35b47c983c2 0x1f2e18b87c48d6f 0x1f3620a81fd0815 0x1554275810b06c1) (w 0xd7419f84cf04a2 0x157418187cb0ab6 0x152c209843d0882 0xf3c22b47cf8116)) (q (w 0x1f3c1d285648fa3 0x22c2a58413087a 0x152e00180bc8117 0xf6c354839b0ac1) (w 0xafc1c547cf8ac6 0x1f560c9817e8fa7 0x188e1608623066d 0x149e03480670a4d)))))) (q (q (q (q (q (w 0x14223ebc3cd08ad 0xc0429384b10eba 0x156416b82f705fe 0xad417b44b18116) (w 0x8c3df452785ae 0x1cdc1d082ff0886 0x156416b8527056a 0x111c3c345278116)) (q (w 0x1f3c3dc475d8ac6 0x159c29383730eba 0x113c166843c8a4f 0x1e1e227843c8ebb) (w 0xb5c1df82f70592 0xb5c1df875d06e2 0x111c2a1475d86e2 0x15843ae85630f73))) (q (q (w 0x22c2ac87990a4e 0x1e3417e45278ace 0x188e15f865b0c46 0xafc311809b066d) (w 0x11c17d46238eee 0x1e3616b87108ebb 0x1904198809b0961 0x22c2ac878d0566)) (q (w 0x13ae3b584ea8963 0x149c2ae84b10f29 0x1dae1b886508963 0xd1419b8607099d) (w 0x22c31185588c0f 0xc041ae855c8c47 0xc0a3435d8c46 0xe4c0ab835d0c0e)))) (q (q (q (w 0x15a42ae82bf0fa6 0x156425883730a4e 0x8c0a3435d8116 0xe2c17e81570c0f) (w 0xad404585590726 0x1d6c1b9808b0ab2 0x149c2ae835d0d56 0x150c2b0435d8962)) (q (w 0x12c42b1844706ba 0x159c2938569083a 0xa24143875086bb 0xe6409d837e8963) (w 0xe66275855c8277 0xbea275c2b505f9 0x36c1a6452785b6 0xb343974543863a))) (q (q (w 0x10f404585590592 0x15862b4835d0826 0x158e20983a10879 0xbda311c56906ba) (w 0xb241668407068e 0x10f42b0862306de 0x22c2ac85690826 0xacc300456186ba)) (q (w 0x158421886ab0c47 0x157404585590732 0xc2c388408b86ba 0xe6618d833486bb) (w 0x194a2b0c15907e9 0xe7c39d46ab8826 0x1d6e1e486a28e23 0xafc19b809b0eed))))) (q (q (q (q (w 0x1e560a983908f1b 0x1e6604f80970e89 0xe2c19b81570c1d 0x110a307c2bf0726) (w 0x1f3e1d187bf84a6 0xbf23ddc2b50f75 0xc6c19847d3856e 0xacc19847d98566)) (q (w 0xe943c383ee8fb7 0x1f7e20c84408fbb 0x1e243a884190889 0xfbc1fa83cf03ca) (w 0x115c0ef876e8fc3 0x1102258c4b107e6 0x12c422783cf0f12 0x11dc2aa87e1074e))) (q (q (w 0x11cc2b2846f0ad2 0x159c0fb86f48963 0x8c426784130aa2 0x110c3de843d0aa6) (w 0x133e22d86550516 0x8aa2a9c41708ad 0x12c42ae4565814e 0xb3426744b18116)) (q (w 0x22c25884770aaa 0x11bc2ae44b18aba 0x22e04584b10ad2 0xdfa258c19908ad) (w 0x26c09044cf86ca 0xb0419b4555804e 0x15ec1ee85708abb 0x1bd60b281ac8ad3)))) (q (q (q (w 0xc6419c82f50699 0x1dbe12185808673 0xa5a3c4c36d0789 0x36424047e18396) (w 0x71c23e47e381ae 0x10943c947e58386 0x34005852a8f27 0x1fa60da83908fcf)) (q (w 0x6de01181b70c5d 0x15c2317c0070fcd 0x1b417f47e787c2 0x1fb613c826c8fd7) (w 0x1f0a3f7c1410719 0x55c0a547c3878e 0x1a4033852a8297 0x14ac31e87c68fe3))) (q (q (w 0x7f420a84088fe7 0x1fde320872e8feb 0x139a3fcc13d0ddd 0x157433947fb8212) (w 0xc34371455d8dc6 0x1ffe0b583b28ffb 0x1ff4371806705f5 0xb0403482f89003)) (q (w 0xc64389834c85f3 0x14f2401c6730e27 0x19cc17c88031002 0xbf217cc7fd0dc6) (w 0x19f2400c2c100d2 0x200e33986e30ffa 0xc6440182f50661 0x1ff433988010a7a)))))))) (q (q (q (q (q (q (q (w 0xbd637182f905b2 0x14f217cc137035d 0xbda3fec06d00de 0x842ae48038616) (w 0x1b8c15986728abb 0x84023853c900b 0xf1440287f705fe 0x1f6c18c831706e2)) (q (w 0x1fde37186730dca 0x10f429187230ddd 0x115a391c6f9089e 0x1c5c22f829704f2) (w 0x1c5e10b820688bf 0xa2c22f845304ee 0x4240e687230c72 0xc2c16684e70a3e))) (q (q (w 0x11c03680450df2 0xbfc029855d0a7a 0x145c371846905ee 0xc6437d82f5095e) (w 0x1fdc33983170d36 0xff421e410986f6 0x117e1ca837e87fb 0x19cc37182b30211)) (q (w 0x1b8c33987db068e 0x4243bb851a8213 0x147a31cc6730dc6 0xd7437c81370e4a) (w 0x14c29e806d0e6e 0x11a432d82ff0aba 0x146c15f82f5095e 0x18e418c86e30212)))) (q (q (q (w 0x155429242f58ce6 0xbd437282d906e6 0xafc31c8317066e 0x19cc37181090a36) (w 0xcc42aa83368213 0xd760b583b485eb 0x110a2aec1d50d45 0x1f6c37146398ea6)) (q (w 0x185c37c46e58ce6 0xbec29e82af00da 0x119c234875905ee 0x1b8c32d86970632) (w 0x1bbc33986e5068e 0x1a5c18b87f70d36 0x1b941a386e30cb6 0xbe439b44678ce6))) (q (q (w 0x1a5c3fc81ae8a7b 0x180c25f80570a7a 0xc2c2ee86f9061a 0x4241a984670dc6) (w 0x1ff417f410988d2 0xc641a382b30212 0x42633986e30dca 0x101a233c0990249)) (q (w 0x1032120c40d0482 0x85c2064469862e 0x1b0229ec317080e 0x80c20646738312) (w 0x51a29ec3170a7a 0x1a5e1c5839302ae 0x176a34dc2bf066d 0x41c39546e382d6))))) (q (q (q (q (w 0x1b8e371858a820f 0x1b961e287d5077d 0xe4a377c1f70a5d 0x198c14c46f9857e) (w 0x1c8e15783828df7 0xf12395c2bf0d2d 0x73425a475385ae 0x1216242847c8fab)) (q (w 0xe023edc1cb0ef5 0xd9c1bf47f7827a 0xb2419b47f9827a 0x20160b582688ffb) (w 0x201e01180250725 0x8a2404c1cb0359 0xc7c3b9480b847e 0x203e09e85d8901b))) (q (q (w 0xe32408c2b70df9 0x2b436348138736 0x20560e482968d8f 0x115a40bc3a507dd) (w 0x8442a383cd050a 0x28422087310c8e 0x191e2098409080e 0x206602d8065095d)) (q (w 0x206428980570975 0x153e239854e9033 0x15d240dc06501d1 0x72c0d7480f901e) (w 0x2dc2178328903b 0x143c07f84b6903f 0x35427a48218b3e 0x13fa411c5870a26)))) (q (q (q (w 0x20962c9851f01aa 0x166a413c3cb0781 0x19428748298396 0x1c24d482b8b36) (w 0x1c297482d8016 0x1232417c00d0016 0x20c600680070016 0x14c2419c41b08ad)) (q (w 0x20d6003800b001a 0xe4a41bc30506c1 0xac42ce483986da 0xdb41c6483b8b42) (w 0xa141e68832907b 0x15761e7855c907f 0x5c4420c3cd0781 0x141e28385a49087))) (q (q (w 0x4d2422c3c907e1 0xb7c1a64847893e 0x212e20984569093 0xeca426c05100f5) (w 0xf4422b43b386ca 0xcd43ab80bc909f 0x214e23b851690a3 0xfc242ac171104d)) (q (w 0xb1c350485782b2 0x21661d4838d0716 0x216e0aa81530545 0xfc242ec4770531) (w 0x11dc1b0485f8736 0xc040ef850f0222 0xc4425785170212 0x115a430c3cf0d46)))))) (q (q (q (q (q (w 0xfd2431c4190506 0x106421e4865874a 0x21941f5843c90cf 0xfa620c886307d2) (w 0xfdc429810f0ea9 0x94c0ac850f099a 0x1cc4221844f049e 0xfde28b8109074e)) (q (w 0x20c234cc69907fd 0x1a621f4c3e907ee 0xe34285851b03ee 0x1d84221837302aa) (w 0x1484224840f074e 0x5561f4850d0826 0x5541f4c4290a15 0x55639884130a42))) (q (q (w 0x219a1fbc3c908ad 0x5560aa8831074a 0x191a34cc24f087d 0xe8c1c6475586da) (w 0x5fc0a0852490a7 0x21a6026836d1062 0x4bc0b882c90f6d 0x21a61b681ff10d2)) (q (w 0x13443482bd0919 0x21a415e863c90d3 0xc742464869809a 0x134434840d057a) (w 0xb74246486986da 0x113c203486b863a 0xf0415e886b10db 0x1fa434c36d10d2)))) (q (q (q (w 0x6c40d588190382 0x5ec021850907ca 0xf140b285130db2 0xad416582c710d2) (w 0x10e1b68525026e 0x10c246831d10d9 0xdb443487af057a 0xaf605082028087)) (q (w 0xdb4001817b0d2d 0x5140bf47af8086 0x102405081fd091a 0x20c4434c417080e) (w 0xdb41c981570326 0x21b63d780430c3e 0xdb41c9813310d1 0x1a5a434c7af0086))) (q (q (w 0x5c43e38203000a 0x55c434883102ea 0x10c30f836d0726 0x218643083f28f8f) (w 0x201c03f86eb095d 0xf6416682d1091a 0x1424430851f0f8e 0x20c40c6819102e2)) (q (w 0x5943d7886d10d2 0xdb41c98157026e 0x1332375c0430c3e 0x1a5c01380c91016) (w 0x142c1c981370342 0x14240a2886a8f5f 0x84410a866f0f5e 0x105c203840903de))))) (q (q (q (q (w 0xf34291883105a2 0x187c1c981570eaa 0x1bac1e083c50086 0xb5c17d404386da) (w 0xcf41a084da82af 0x139419f85e08683 0xd1426c43418682 0x14261a085d70b96)) (q (w 0x1bae26b833f0b75 0x1ebe2ed833f09bd 0x1f1e0f281df1061 0x1da2403c0430a41) (w 0x44428b476981de 0x15c231dc63b095e 0x9aa405c57d0606 0x1942b8486981aa))) (q (q (w 0x18de1ef863690d7 0x21b613d810b052d 0x151a31dc63b1041 0xc2c40b4547801a) (w 0x207e1ab881e9043 0x1e0209dc4230275 0xd442a7435786ae 0x1d7e239875e8a9f)) (q (w 0x1ffa3c0c133107d 0xd3c29f47ff8896 0xc9e1aa8326869f 0x1d2229fc46f06c5) (w 0x10a41fe483f88e2 0xd461a8875e87fb 0x1f6a3afc3df0ffd 0xf6440447db88ea)))) (q (q (q (w 0x1ee621287b88fff 0x1e3a404c4750c4d 0x64c1e8478f884e 0x1e76010879c90df) (w 0x183224bc3d5092d 0xe240a5487185ae 0x127c1b4402b8056 0xc9e15883268297)) (q (w 0xf041df804d02fd 0x2c00684a482ff 0xf3c4304389800e 0x106e20d87d090c3) (w 0x49a439c3470661 0x21d6003800b001a 0x1d5a43bc00d0241 0x3442404879862e))) (q (q (w 0xb743b9487b81a6 0x21f60e684ae8ee7 0xf243fc2b10a25 0x10c28e403d8562) (w 0xe8c22148818a42 0x92443a4883849e 0x3a34cc43f0d32 0x2216006800b000e)) (q (w 0x221e00680070245 0x3400580070a69 0x170409e85709113 0x22361d384429117) (w 0xf7c1b3842d0e31 0x223e1d284428e33 0x17b2448c3eb087d 0x1d7a449c3e307be))))))) (q (q (q (q (q (q (w 0xe6c3db489586ce 0x1d461468750912f 0x9b244cc413087d 0x1124359489b8896) (w 0x9241e787508d67 0x20ba44ec88f049e 0x1edc24a88950516 0x126c1d2889d0342)) (q (w 0x3400388850cf6 0xf3c43a800b0a8e 0x93c12483c70792 0x4f43744895911e) (w 0x20b4145882f085a 0x8c409284950cf6 0x92412788750c5e 0x93c1248007111e))) (q (q (w 0x924127800b111e 0x93c124800d111e 0x21d40d08897111e 0x1d444478249049e) (w 0x1ba6447824f0492 0x223c1f8843b0fa1 0x2254374828903be 0x112422385908877)) (q (w 0x1d4621685f08dd3 0x136605b80a909b1 0x225609e842d0701 0x225e0fb84290455) (w 0x196244ec46f06c1 0x227e005800d000e 0x136426880ab0ae5 0x3dc07d84be89b3)))) (q (q (q (w 0x34003849481ef 0x11bc23548a18016 0x20b6006882c9147 0x22962c0813d0be5) (w 0x1802453c30f07e9 0xd6417848a9858e 0x22b605b822c9157 0x6bc0d5803b0ce5)) (q (w 0x22c611882a2915f 0x21023b4c0d50ed1 0xda41bf48b382ea 0x8ba45bc49f116b) (w 0x22ee04488b983ea 0x22f605c80bb0245 0x16f245fc4190d0d 0x1940d748c180ca))) (q (q (w 0x15c07448c387ca 0x231e1cd8442918b 0x1bfa464c30b0c95 0x233618588cb8792) (w 0x233e214842f0ba9 0x181638286050b49 0x18dc2bd813d0bd9 0xf7c2e14637835e)) (q (w 0x5640f6470587ca 0x1f40ad81ec91a3 0x94c444415b8102 0x26419a41ed8496) (w 0xac41f082ee91a7 0x235e02b851491ab 0xf1201dc03b02dd 0xec0d7416f85ba))))) (q (q (q (q (w 0x59c0d5403b8356 0x1d960a2876491b3 0x120e11e82350905 0xbf246dc2311011) (w 0x1a435748dd80a6 0x238616b875891bf 0x238e03382d905f5 0x198a472c1c10db9)) (q (w 0x1ce2473c2310882 0x214a474c5d70cc6 0x4042e548538282 0x1054124844091d7) (w 0x2ce059847891db 0x2112113c2270529 0xa405f48ef873e 0x23ce23886dc91e3))) (q (q (w 0x1cc247ac4750531 0x104c47448f78826 0x21b623b886c91d3 0x172c23b88e70529) (w 0x9ec474859d04f6 0x239e2ce858909ee 0x2232474c8cf08d5 0x1124135488d84a6)) (q (w 0x21a613d886891f3 0x16240fb88e70ba9 0x11dc2e548e78ae6 0x122447c85d491f7) (w 0x167414a82310cc6 0x167427b88fb01aa 0x9ec27b48f98a2a 0x1624473859d11f2)))) (q (q (q (w 0x239e2ce851511d6 0x23e61d287870d45 0x14e247dc4490ba9 0xf3442548fd8512) (w 0x112c22485d10baa 0x240614688e691ff 0x22ee0fa88bb04d5 0x110a3afc3c70ebd)) (q (w 0x4e411449038742 0x24160f488a68273 0x8ba09cc23d0271 0x229a483c1b101c6) (w 0x1aca340c5d30d02 0x2bc059490981aa 0x12040a5813a8167 0x201209dc1f50e42))) (q (q (w 0x19ec0a5c5d103de 0xe541bf83650c8e 0xf8c09e8413087e 0x174a0fac573085a) (w 0x4dc292443f908a 0xf2418587789217 0xf641f285d30b76 0x4f41b5490d8b9e)) (q (w 0xf7c48685d0921f 0x38e0718514921b 0x244627b80d50a29 0xe5c21f491384da) (w 0x6bc1c081c1072a 0x461f180110032 0x174c0d781c11089 0xe0c1ca8397002a)))))) (q (q (q (q (q (w 0x120c24f836906fe 0x59c09d8011045a 0x16b42e8891302d2 0x4f41f185370b9a) (w 0x5ac488889a802b 0x8d400886c08033 0x8a4117816902ce 0x17342d682690272)) (q (w 0x52008c13d0a6e 0x642e8801103ee 0x23f2008c13d1176 0x23342dd4015850e) (w 0xf7c1f285d30ba2 0x66480855b07b2 0x11aa09cc7370dfd 0x162400885cf0032))) (q (q (w 0x424480855b0ae6 0x172c2eb846f0c66 0x7143ad85d28023 0x17428a413b8382) (w 0x174c0f28844838b 0x154a11ac395072e 0x174c00a85390792 0xde211ac397046a)) (q (w 0xda41a184870946 0x11bc1bf84350872 0x174c0ef88448687 0x8d61ca8397046a) (w 0x7c409e83430bad 0x1c8403085148687 0x6c40d581c50276 0x8f429b85cd0b5a)))) (q (q (q (w 0x98c1a1813d0bae 0x11242e885d5046a 0x239c31984630896 0x1624480855b0b96) (w 0x8a20e2c5730bae 0x156c2b9813d0c66 0x71600881c51202 0x4ec11ec483116d)) (q (w 0x174429b85cd0356 0x59c11e413b827a 0x4f411a81c50276 0x156c2b985370b9a) (w 0x18cc2eb88e71202 0x175422585d108c6 0x4ee2c480110892 0x14c03288710b75))) (q (q (w 0x129c2dd41c58ab6 0xb5416b85d3047b 0x6c40b287890dbe 0x17441b684630b96) (w 0x98e22485d50896 0x173c28a81c50ab6 0x162422585d10276 0xdb448589010022)) (q (w 0x17442ea813b0b9e 0x1624008844b0892 0x19ec1e6836e8023 0x5429c81ef1096) (w 0x8c4124824f0452 0x10b409e837b03ea 0xb5c11e413b8ae6 0x17440b283c505aa))))) (q (q (q (q (w 0x2014134822f01c6 0x17541b881f70d66 0xdec216813d0276 0x38e21d85d30ae6) (w 0x5409dc3a30d31 0x1d7c42541f58512 0x19ec0fac36503ea 0x8f62e884130b9e)) (q (w 0x52a0fac41303e9 0x24042ad85890eaa 0x38c2e78755047a 0x24042ad85cb11ce) (w 0x15cc47480110b12 0x24042ad83d90212 0x4421d85d308e6 0x11fa071c5cb11ce))) (q (q (w 0x14e20a5c06100ba 0x924127801511fe 0x5422f8898802b 0x1d541b285cf027a) (w 0x11242e885d50c8e 0xf6407184610896 0x1624008843b0ba6 0x239c480855b0ae6)) (q (w 0x38e0c588d88023 0xfe41d782351169 0x8f645185d6846b 0x19ec20381330579) (w 0x11cc235434387a2 0x8f421d85d306f3 0x156c2b9842d07c6 0x239c2e581091202)))) (q (q (q (w 0x173c00c823c8703 0x4242e586330702 0x17440fa83428033 0x16243aa84131096) (w 0x4413c89010ab6 0x173c00c88e70876 0x4241bc41f58702 0x24042ad8381121a)) (q (w 0x239c00c843b0ba6 0x7d446740198b96 0x8d200cc5730032 0x38c1148483093e) (w 0x15cc29b85cd027a 0x98a071c5d50ba2 0xdb428a81c51216 0x24042ad80e30b9e))) (q (q (w 0x96c230846311ce 0x175422585d10022 0x462c480190892 0x442eb80150911) (w 0x239c00c84490baa 0xf241f940118b12 0x6626c8514802b 0x1d1a071c3650dc1)) (q (w 0x18320e2c5bb0cba 0xb5c37281f58db2 0x8f61888864846b 0x96e10e821908ad) (w 0xfd2131c3110dfd 0xde61ce83438622 0x12f21c0c419109d 0x24321e8c1cb0d02))))))))) (q (q (q (q (q (q (q (q (w 0x1a942f6443f87c6 0xf742e344838c5a 0x8ec27644878bee 0x7e624881f88947) (w 0xcb2248c1c90db9 0x7e2253c2a50552 0x185a046c11d011a 0x10c34741f98562)) (q (w 0x10bc3b840438d22 0x19761d584428c5b 0x3a2340c06506ad 0x1a66287808b1056) (w 0xd5a352c3e50b79 0xf4c2e246c180a6 0xf8c2e046d987ba 0xe8c1c846e187ca))) (q (q (w 0x10bc21585788e8f 0xe9c0f383f48ebf 0x21ac2854771861e 0x1b3c3b784d090d7) (w 0x1b3c38384d48edf 0x136405684cc8d9f 0x5d441340ad864a 0x209e00588868e0f)) (q (w 0x1064443c24b0881 0x228e1e783f29137 0x151a45ac3e30db5 0x189a45bc1e103ce) (w 0x111c2e346278476 0xd5c2be48bb8b86 0x239e1ab856c91b3 0xf642e248e99056)))) (q (q (q (w 0x8ec25948fd87ca 0xea41fa48ff8992 0x23a6474850e9203 0x20aa485c2dd0785) (w 0x11dc2ce490d8396 0xac43fb49118b96 0x244e06a83748fef 0x140a440c8810a35)) (q (w 0x6aa48ac4ed0846 0x40442e4917829a 0x18441b686a89233 0x67e13c819e9237) (w 0x17e248ec4490b8d 0x89446146d18da2 0x247e09e88c2844b 0x230a490c39f07e9))) (q (q (w 0x8ec48c4923914a 0x189e2388626924b 0x1f82493c0270195 0x243c28d492988ea) (w 0x24ae2238520921f 0x24b608581110959 0x105612584150881 0x140a0fcc42f03f1)) (q (w 0x8ec2e444a38946 0x10b42b9492f8ae2 0x12823afc75f0b9e 0x12860058007001a) (w 0x1272498c10b06a1 0x24ce0058007001a 0x160a49ac0f509e1 0x63441349378892))))) (q (q (q (q (w 0xfa61f485209273 0x24ee21484250af1 0x1d4649d87510afd 0x17da49ec0f509dd) (w 0x24fe37485950896 0x25062ea84470ba1 0x106a4a1c0b7045d 0x10ec2fc49458512)) (q (w 0x112c2e149478bea 0xcf435a49498b0e 0xa1c43a494b8562 0x112c2fc494d8512) (w 0x112c286494f8b2e 0x3fc25649518a3a 0xa1c42744ad81ea 0x21f428f49538266))) (q (q (w 0x15ac225857a90fb 0x164c0b585f492ab 0x12b43fd84ae92af 0x161c032850c895b) (w 0x1f563ea85928ff7 0x165a4acc4490a41 0x13e24adc56b0846 0xb7409540f181e2)) (q (w 0x40407d84d48257 0x40408784cc92bb 0x15f421185fc92bf 0x3ec07a84ca92c3) (w 0x133408284e692c7 0xf24388410592c6 0x135c1a285c892c7 0x24ae495851c92cb)))) (q (q (q (w 0x259e26983450b2d 0xd844b283030c35 0x434266496586be 0x3ec255410d81fe) (w 0x1b92086c10d095e 0x151c33d44ab85ae 0x2516099894492d3 0x165a4b5c3c902fd)) (q (w 0x17c24b6c58f083e 0x17fa4b7c41d083e 0x25be4b785f3084a 0x21de005800710ed) (w 0x1f5a258c4b1109d 0x23ec2c447d78512 0x138419f85d291f7 0x1ebe3d785d092e3))) (q (q (w 0x25ce264805b0b91 0x2352302c1a10c09 0xd4c3ba48d586aa 0x1dd621d894486a7) (w 0x7e2456c42f1159 0x4cc20d41f987c2 0x1b1e21186c68837 0x2052402c44b1009)) (q (w 0x3f4462481581fa 0x1fde1f087f681fb 0x6b2462c46f086d 0x474390494587ca) (w 0xd661ac881a8e43 0x124201ec3550079 0x10ac3fb435588e2 0x18de44986368923)))))) (q (q (q (q (q (w 0xf211ec1e10479 0xc7c424403d8856 0x206e0c988268fef 0x146a4bac18d0305) (w 0x112425a487f90fe 0x11242694977898e 0x134a4bdc4e312f3 0x130a4bec4df0896)) (q (w 0x25fe0b58957039a 0x260628f80ef09fd 0x162a4c1c4a70b59 0x17122c4c589067a) (w 0x182e30585ef07c2 0x26162fb83db0be1 0x145a219c33d0865 0x3c625684bf01e2))) (q (q (w 0x261e2c883db0b1d 0x1e2a4c4c0ef09f1 0x734309478b855e 0x262e05383588c27) (w 0x163a4c6c3dd0b81 0x17624c7c59307aa 0x14324c8c5dd07aa 0x1124416495992b2)) (q (w 0x11242c7482f905e 0x11242ef49938be2 0x11242c949958b16 0x17724ccc5fb132f) (w 0x266e2fe85d3067a 0x165a4cec4490b2d 0x112c2ed45898b12 0x17ca4d0c58b133f)))) (q (q (q (w 0x20224d1c5fd07aa 0x257c28742438486 0x24340d8495d92ba 0x43c269490d8356) (w 0xf5424a44d38b06 0x19c293495f893a 0x247648e85868a4f 0x5ba49ac9350a1d)) (q (w 0xf9c14c416f82f6 0x111c2d343e786c6 0x11242c349a58b46 0xf9e1f3846a934f) (w 0x26a6085810109cd 0x4042894935926a 0x40424649ab8b36 0xf6c2d149ad8a62))) (q (q (w 0x1343ae49af8b42 0x12541ed800e8ebb 0x1b7c0c7841a9363 0x1154351418f92d6) (w 0x163c1f085869367 0x26de13d826c936b 0x17b241dc83b0b35 0x111c2f6498d931a)) (q (w 0xf842e149b98be2 0x14724c6c98d07b6 0x18324ddc51b07b6 0x1032025c04b008a) (w 0x149a04fc09d013e 0xc3c4714527861e 0x1b94161837091c7 0x1b9600182d70dae))))) (q (q (q (q (w 0x26f628f82430999 0x1be2406c0091019 0xafc3c682f5024e 0x27060548896937f) (w 0x624e1c2d91019 0x7c0a34019815a 0xe4416986a1036a 0x149200fc39d07ea)) (q (w 0xaec19940ad8242 0x20c0cb8050836b 0x1dbc14c407d80fa 0x1a8615c86008667) (w 0x1104398871d0811 0x271616383308e3b 0x2924e3c2c30dad 0x272606280cb0436))) (q (q (w 0x11aa4e5c4230af5 0x1b3c2b6446b8212 0x1b641eb85f4939b 0x15ac45a858e939f) (w 0x94010833693a3 0x15d43bf85e093a7 0x136c07b85168eff 0x26ac2de40f7821a)) (q (w 0x176c08085a2821b 0x166c08884ba9357 0x26ac28e49d58b7a 0x1354077850e9357) (w 0x3e426540ef89e2 0xd7e084835e8997 0xd424e5c9cb0bf1 0x42441b49d78202)))) (q (q (q (w 0x166c1ee85a2906f 0x1764216857493b3 0x166c1f085a093b7 0x1c14146808a93bb) (w 0x107c2d049df8212 0x273c2e149e18b52 0x10b42b846d98db2 0x10b42bd49cf8b82)) (q (w 0x3ec1a849e38bda 0x279e1a8851693cb 0x27a62f7842d0af9 0x132a1b0c10906c1) (w 0xaec31544cb81e6 0x259608489648c57 0x167c27c80f30a2d 0x2642064935926a))) (q (q (w 0x176a120c3350482 0x3924f5c5bd07ba 0x76c1bc40e58212 0x11cc23b85a493db) (w 0x27c614382a293df 0x27ce2de846f0b91 0xe2644f846f0711 0x13f24fac1e503be)) (q (w 0x11bc2ed49f786a6 0x964045816b0da2 0x2a407249f98212 0x18a631485a493f7) (w 0x139a4fec13b06dd 0x3bc26584cd0206 0x130409e84b281df 0x132e46988508207))))))) (q (q (q (q (q (q (w 0x1dfa3a5c1090e95 0x424073477f8212 0x234e0b2894481cf 0xe4a0a0c1410e8d) (w 0x236a0a2c2c5028a 0x39a3a3c443021a 0x222c31f49ff819e 0x17bc09e857c8c7f)) (q (w 0x280e03280e69403 0x190a3a6c1090e99 0x2a41ac46438212 0x281e40485c4940b) (w 0x282628e8a0509bd 0x17fa4b4c87512d1 0x1602505c4230852 0x1076505857f083a))) (q (q (w 0x28362e483dd0bf1 0x7040298137037d 0x42414c80e9045a 0x3a608480e8941f) (w 0x3aa1b1c10906c5 0x42419540eb8212 0xcb6084832c8657 0xbb2194c1090651)) (q (w 0x42417742ed8212 0xbae08482ea85df 0x1d02178c10905e1 0x4243be47418212) (w 0x1e4e08487928efb 0x1ee2045c1090115 0x42429f47b98212 0x1e3e084878e8a7f)))) (q (q (q (w 0x1da23c1c1090f05 0x42444e47698212 0x1a660848698913b 0x3f2253c109094d) (w 0x4244c140fd8212 0x42608483e69307 0xf9e239843b0bf5 0x39a3c3c3a50f0d)) (q (w 0x642854a1181aa 0xabc195401989b2 0x284e00c80e889b3 0xb4a50ac0a701d1) (w 0x144a50bc0250036 0x28662dd85710c5a 0xcaa176c2d505d9 0xa340454a1b8562))) (q (q (w 0x287e02b80e8943b 0x26fa46bc8d70979 0x1be2510c70d00ce 0xafc16b837305ea) (w 0x288e3a888cf0006 0x233c3a882d9137d 0x274c4df4a239446 0x1cdc0e682f8937f)) (q (w 0x131c2b388030bf6 0x274c4df8a210fd6 0x288c32d870d00a6 0x1d444678465057e) (w 0x26fe15782ee839b 0x28860e582251011 0x1d4450583a10f79 0x1a5411387409447))))) (q (q (q (q (w 0xa3c2ca845b0a02 0x28963c582ee844f 0x22a513c74d098d 0x89c0a34a29851e) (w 0x1f3c51185a70c56 0xfa450583a10722 0x89e46787510572 0x89c1f481010bbd)) (q (w 0x171a113ca230b4e 0x3e405481cd06b2 0x22a3e7c22709c6 0x1d441f487cf13da) (w 0x27b622d82988f9f 0x177c2fd80f906a1 0x7342e3822709c6 0x9523e7c3e90f9e))) (q (q (w 0x1f3c5134a0b843a 0x2a40e685c701f2 0x1f3e11384e307d2 0x288e2d380651439) (w 0x171c51184110bbd 0x1f3c11384e3039a 0x14c07441cd87d2 0xfa603282ee844f)) (q (w 0x14023e7c30106c1 0x534339486d90da 0x6b4044803f002e 0x83c07480e7035e) (w 0xfe18c8744802f 0x5e14c8017052d 0x2263bc81990e7d 0x5a0ccc69b0ba9)))) (q (q (q (w 0x7342bf467380ca 0x1d161ec846a839b 0xf942354a238bf6 0x1d12515c5c7144f) (w 0x3d42804a2d839a 0x1d12517c5df0a42 0xa2c2d34a3188ea 0x22ae03288aa9467)) (q (w 0x118c0e58a2f0ce5 0x17a42db854908b2 0x171c5178358946b 0x2dc2bf4a378a42) (w 0x29c19b8a398baa 0x28de3978521146e 0xab4159833b0ba9 0xd841808307146e))) (q (q (w 0x16dc2f4887b06be 0xab62908a2f0a92 0xab405a87090ba9 0xb5c306805301ce) (w 0x28bc05383510b8e 0x89c30640b58a42 0x2d41a885c705ae 0x184a05ac521145e)) (q (w 0xf9c2ff42ad87b2 0x26c424430788de 0x66c042433b81b6 0x554291419b832a) (w 0x20d423b889e87cf 0xf3c21e88bf0c27 0x223c0ac8821074a 0x1a1c18588650d0e)))))) (q (q (q (q (q (w 0x177423a859e90cb 0x2196432847593de 0x21ee129824b104d 0x18b22b0c3a70ac1) (w 0x1e1c410488f83ee 0x15d423b856c8f0f 0x27be50b88109043 0x21942cd84770b79)) (q (w 0x60c026880c90cb 0x1dbe3b789cc901b 0x10f24e6c0a50189 0x1dbc44b4a178f8a) (w 0x22fc12d8444946f 0x6064068180917f 0x1f7634387dd08e9 0x75c0ea88bf0c25))) (q (q (w 0xfb6343847507da 0x29c05b86411221 0xfc2309c65706b2 0x195e3438475074a) (w 0xfb404586131041 0x1f7421e844f0cae 0x1a1c23a8935074a 0x257407c859e87db)) (q (w 0x1d8c3b0837288eb 0x2192309c3a70cfe 0x18542ac43ed87da 0x217c25d89d503aa) (w 0x166c44483cf047a 0x1d9c20c861307da 0x1eea11ec8c70462 0x8f4185808910ea)))) (q (q (q (w 0x8f63b386130832 0x109432bc3ed08d5 0x20b445089b1088e 0x340058007110a) (w 0x10f41e785610832 0x19fc32583ef0886 0x158602b80e6801b 0x3231bc63713a1)) (q (w 0x36185823d074a 0x1a1e1d388570889 0x263437088550ab1 0x1d8e224846a8ec3) (w 0x2843e882850405 0x101c204889b03da 0x3424484130e3a 0x344e7846a8e3b))) (q (q (w 0xdc23e8c3ed047a 0x1f7611e86ab8d56 0x222412d83a50889 0x2112222c3c90d0e) (w 0x106444483a703ae 0x15643ee8761088a 0x343e8898d0dc2 0x222c0d54445847a)) (q (w 0x7042c381790ab2 0x171c0b2875b0892 0x1aac23186470dbe 0x6ae222823d001a) (w 0x6ac1b7871d1175 0x8f611e800d088a 0x43414788090ab1 0x22ec4a484890462))))) (q (q (q (q (w 0x111611e85c50b36 0x5940bc863f0ab1 0xf04224858708c6 0x8f42e2859b0b8e) (w 0x1dea0bcc4450c8e 0x1974444463f81f2 0x18fc26b889b03da 0xa3c2b885590396)) (q (w 0x11242c385c50a26 0xfb41e686470b8e 0x11140bc859b047a 0x1a1e19f835e82f3) (w 0x1f2c07c85bb0b7a 0xf340f684d70a26 0x7bc50c41ed86e2 0x6741a387cb0816))) (q (q (w 0x7b4425825b10ea 0x19fc209823102c2 0x11140bc83710912 0x161a0b0c59b07da) (w 0x1d542e38449051e 0x5e4147894882f3 0x166c1d0874682f3 0x5e42ac823d0b8a)) (q (w 0x24bc2cd416182c2 0x46c08f83b482f3 0x7b618783f2833b 0x42222c8eb0a29) (w 0x11142ce85598516 0x1aae1478010888b 0x1c762e8842f0af5 0xf423a3c3850879)))) (q (q (q (w 0x1e421e8c1c10392 0x116c1e88413088a 0x15cc467842d0c66 0xa3c045828b0b3a) (w 0xc4425e43d18022 0x1cfe0e081c90e7e 0x174c39f822513d9 0x22c1e885bb1442)) (q (w 0xa2c14785150b3a 0x18cc3af84450022 0xc241b042258ae6 0xf4600c83588613) (w 0x1cfe21e8a0b0885 0x11aa184c4730611 0x111437d4761844a 0x18fe0e5863e8df7))) (q (q (w 0x1f823bdc4451011 0x11cc0a5812904fe 0x34405780e484ff 0x1dec11b823304fe) (w 0x14dc2e6859d09ee 0x14542b984450b5a 0x172c008828b0ab6 0x16740e588b484ff)) (q (w 0x44145855b0ae6 0xf64392427f84fe 0x13ae18684ea89ef 0x156c02980650b76) (w 0x9fe28a827f0b9e 0x1c9628a84451425 0x14dc2e6827f002d 0x14541ec84450b5a)))))))) (q (q (q (q (q (q (q (w 0x15642ce81cb07da 0x235c00b427f8ab6 0xfb42ce81cb04fe 0x14dc2e685150ab2) (w 0x156c1ec84450b5a 0xe0213fc011051e 0x96c41943818266 0x54c39b864a8a6f)) (q (w 0x9fc2e9839f11de 0x172c3a584bc8b9b 0x1e0421f81ab04c6 0x10fe1b983c906e2) (w 0x7ae18881eb0eb5 0xb541b9855b087e 0xfcc33186cc887f 0x16742e6843f0ef2))) (q (q (w 0xf0c145851507da 0x441b886ab088a 0x9fc2e983730792 0x198c0f58748887f) (w 0xfb422285390832 0x174c1e484570b3a 0x1ea41c841eb84fe 0x7ac1cf88ef02a6)) (q (w 0x174c1e4828b04e2 0x54e008817504fe 0x4429c828303d5 0x1aac0a9843e83d7) (w 0x1ce20a9c37106e6 0xd5425e443f8476 0x156c11281c48b9b 0xf7c2e882d70d56)))) (q (q (q (w 0x1944355855b0ec2 0x174c3b083df0ba2 0x54c355855b04fe 0x172c41b84bc838b) (w 0xefc16b85bb0622 0x11140e289410792 0x7160a9827f0ba6 0x5d40ae828b03d5)) (q (w 0x174c36f80150c96 0x440a986ab04fe 0x1064448886283d7 0x175422387608b97) (w 0xe3c0db82fc8d9b 0x1b340f585d0836f 0x1bec2ce438f838a 0xf8c2e785590f0a))) (q (q (w 0x174c1fa81c1071e 0x54c355855b04fe 0x11143a44153838a 0x1b361ef846a871f) (w 0x156c1e485d11282 0x8942ce8663071e 0x54c1cd81c50d56 0xe3e2ac827f0ba6)) (q (w 0xf8c2ea87f90ba1 0xe541c785cf03d6 0x8942b981c502a6 0xfb20a9c6ab0ab6) (w 0x54e00881530516 0x71616781171399 0x11143a483110b99 0x12f40e0834283d7))))) (q (q (q (q (w 0x89622283550532 0xe9c44c43438752 0x9fc2e982310cc6 0x7aa1aac55902a6) (w 0xf3c42585d70cc6 0x9fc2e98573050a 0x15642ce83ed02a6 0x7ae008828f0ab6)) (q (w 0x14e42eb86630685 0x174c2b984170826 0x16741f6815304fe 0x44147855b0ab2) (w 0x21ec392434383d6 0xe3e0f581531132 0xe3c2eb86630449 0x13430685bb00ca))) (q (q (w 0xd2413b87430306 0x1024205836f073a 0x15642ce83ed0ae6 0x7ac147855b0a2a) (w 0xd0c22b83c902a6 0x13613f85d30022 0x16741f682250ae5 0x156c13f85d30ab2)) (q (w 0x7f429c8355051e 0x7ac0a98011009a 0x14e413f85d30752 0x54c008804d03fa) (w 0xe9c33f422583d6 0x7f429c82250bae 0x54c13f85d3009a 0xa52026c1eb0022)))) (q (q (q (w 0x9e4141853906aa 0xfb42ce81eb009a 0x13600884450ab2 0x5940a9c3e30c49) (w 0xbfc186807083d7 0x8c39b422585ee 0xbdc17f822504ff 0xa2c30281ae844b)) (q (w 0x6c44bf87d48687 0x4dc1a18355835e 0x22c18587371236 0x11c03386970f12) (w 0x14c17b82250006 0xc5c103422585fe 0xa4c32b43438632 0xe9e07986e6871f))) (q (q (w 0x12f614182851265 0x14562cb823b0b05 0x17fa29cc3df0cad 0x15662bf85a70c4e) (w 0x11aa2adc3170ea1 0xec42d945738852 0x19f21d8c2a70556 0xb6430645bb861a)) (q (w 0x173e0ab893e8b9b 0x1d740c983bb0309 0x73432b45d7837e 0xcb419083148c4b) (w 0xcf42ef46578656 0xd7a331c43b0bfe 0x6343ad46ab867a 0x177a37dc6df12d6)))))) (q (q (q (q (q (w 0x1892392c59510da 0x1ac43847498526 0xf5c1e985c70bee 0x74c2b384c70e92) (w 0x175a3a5c7250396 0x7b417d82fd0056 0xc3c0ed806b114e 0xbee14985388057)) (q (w 0x1cbc1b883850c95 0x238c015830f0956 0xe1417d85f6870b 0x17ec0e6802b0116) (w 0x231c2ff42fb8e96 0x66229cc2310476 0x3a40ccc0a7016e 0x28bc0e6838f130a))) (q (q (w 0x195c2ea45d78a42 0x4dc1c986f9055e 0x1f8c24c8539045a 0x15242db80e501ae) (w 0x14840cc8a2f039a 0x175c02a838f130a 0xdcc2fd8521039a 0x131c3a585950afe)) (q (w 0xe4e438805585f6 0x72424cc1070a01 0xa4c1f685950116 0x5417983c28baf) (w 0x175c0dc81bb0792 0xbec26380550726 0x1d6a02ac74b0bf6 0xe743f441b98372)))) (q (q (q (w 0xbce1e487a90eb6 0x21140e085390531 0xbee14983ed145e 0xe6c0df88e50bfd) (w 0x1b7c1b882fb070e 0x15fc14983ed145e 0xbee0d9875a837f 0x6e62fd81b9037e)) (q (w 0x6e404583e50e91 0x121c23541b98b8e 0xfb43a580550372 0x140202ac1cd0526) (w 0x6fe07381b981aa 0x22c2908065145e 0x288c0454387851a 0x169c2ef8307051a))) (q (q (w 0x13a2183c1cd00aa 0xbf42ea82af0cc6 0x15c263830f0cfa 0x22c2bf852100a6) (w 0x16541c385c7051a 0x6fc18380550b4e 0x1562ca8521145e 0x173c3ac81bb0c39)) (q (w 0xb5c1e183850616 0x6fe02a893f0792 0xa5a183c4630359 0x1164032830704ba) (w 0x76c24c84c684bb 0x1484517825d0ace 0x6fc2e384590b2a 0x15449f80150382))))) (q (q (q (q (w 0x10ec369818e860f 0x192c18385a7051a 0x138a183c055127e 0x103c1108645019a) (w 0x17fc43a82cf0bbe 0x10ec0f2845712d6 0xa3418383c90eea 0xa842bf8055127e)) (q (w 0x1402110c29f053a 0x159c2ef80b5816a 0x159a14fc5fb051a 0x2d62fd828d016a) (w 0x24fc22c8221053d 0x104028422180aa 0x116405a893e8083 0x8843ad85df00aa))) (q (q (w 0x159a05ac055127e 0x28bc0e0825d05e6 0x15449f89590b2a 0x6fc2e380b50b4e) (w 0x6fe02a893f0eb6 0x88602a875b127d 0x8840c681b312d5 0x24fc0df83710dbe)) (q (w 0xd408a418d80aa 0x206028808100fe 0x7d20dfc1cb04b9 0x74c39241f585ae) (w 0x169c306806b098e 0xb5c0c685fb016a 0x1f82110c055127e 0x72c392425d8d2a)))) (q (q (q (w 0x2d42d382210ace 0x5b2110c18d0bf6 0x1c8423f8267091e 0x39402f8063015e) (w 0x17a42db854901ce 0x17e0e881cf145e 0x2be05a86950b4d 0x112c05781b900bd)) (q (w 0x8842e381bf0afe 0x2d42d3818d0bf6 0x165402a8a2f12b2 0xc641ab85d480bf) (w 0x116434a8296815f 0x15451780b50b4e 0xa2c05a405580be 0x2d601880c880bf))) (q (q (w 0x5b600a815d0c95 0x19ca0c6c3ab0f7d 0x5a0dcc46308b2 0xd6404541bf80ae) (w 0x88622c8700839f 0x31a133c44f0881 0x225203ac0c900ea 0x2a4364429f872e)) (q (w 0x116430a42f388c2 0xe1622c8298860f 0x2121c3c33d06c5 0x7542a343938226) (w 0x147c2398516890f 0x1266308846a891f 0x14e628f81cb0a1d 0x17122e7c9710bb9))))))) (q (q (q (q (q (q (w 0x19428d45d59052 0x1856074892a8baf 0x1b444fc846f0b15 0x191621d89f28c3b) (w 0x199a32bc0651451 0x12c2301c5dd0c06 0x11bc26446638826 0x90c2e44667897e)) (q (w 0x19f6147893e8ce7 0x1a5651784590f9d 0x29c05b87fd0099 0x22c34a83f506b2) (w 0x177c517857f0cfa 0x7ec03481248da3 0x1d0c1838277098e 0x200c17e834b05b2))) (q (q (w 0xea4164823b105a 0xc2c14583f5134a 0x22c49f86d11176 0x17fc517857f0cfa) (w 0x7ee29089b30836 0xe942ef869507e9 0x10ec11e41fb83f6 0x1e1448f89b8847b)) (q (w 0x7040458373047a 0xd2e2bf867d03f6 0x70451784590db9 0xd2c2ff857f03f6) (w 0x7ee290893f1466 0x1321a5c0dd0935 0x2a405b84e30c56 0x1a5451780e88d2b)))) (q (q (q (w 0xadc18682fc8d2b 0x19402b88bb098e 0x115a34ac69500a6 0x14de29b88330f56) (w 0x15fc49f86951451 0x36c1a546958a42 0x26e405b87268697 0x212419a87bb1282)) (q (w 0x11840f780a108ce 0x1a5424d834b06e6 0x1bd2233c93f1256 0xa1409482770296) (w 0x8cc11b8463030e 0x60c11082768da3 0x17a42db85490da2 0x68449f834b145e))) (q (q (w 0x15fc0fd85fb0396 0x202434a849b010e 0x119c0fd85fb145e 0x9da110c57f1256) (w 0x2a0b9c28502e6 0x18fc271889b031a 0x8842fd84591256 0x5ca233c57f03f6)) (q (w 0x242338133040e 0x24fc34a834b0442 0x7ec2fd82930ab2 0x28a449f8a33145e) (w 0x8e43b641fb927e 0xa044d2827908b2 0x111c2bd893f09fa 0x42c2ed422183f6))))) (q (q (q (q (w 0x9e42fc823b0e72 0x24fc27e8281134a 0x119e0fd84470af6 0xa0c142888d1109) (w 0x111c11084df127e 0x17d2110c46703f6 0x19f404582210fc2 0x269413c84590216)) (q (w 0x111c49f84fd0502 0x7ec22385db03f6 0x119e170800c8443 0x15661478a090115) (w 0x29c05b81b50099 0x3cc1a480e50af6 0x37449584fd001e 0x111c49f80cf01b6))) (q (q (w 0xadc3fb41b583f6 0xcdc00280030576 0xc0da80050fee 0x15ec2ac893e8c7f) (w 0x18fc05d81fb088e 0x42c0da88bb0fee 0x7ec22384fd0bb6 0x1d5a2acc0050006)) (q (w 0x137a31fc60d068e 0xc1c32182310196 0x1a404584c3022e 0x14c00d806f0042) (w 0xa4c2bd892b0c7e 0x111c27e85db0216 0x24aa00dc55903f6 0x42c029830786ae)))) (q (q (q (w 0x7ec22384fd0bb6 0x18fc3e787d28c7f 0x11642ac801b1282 0x13f42ed810b0af6) (w 0x221200dc1fb088e 0x52c09481870cba 0x26e40e5813d035e 0x1eec49585f50702)) (q (w 0x8cc11d85f9001a 0xdcc2318231046e 0x15ec2d985410bca 0x21c17082210526) (w 0x6c49f89c3001e 0x3604581fb088e 0x13f42ed810b0709 0x7b2043c1fb088e))) (q (q (w 0x72c04085f5079e 0x130c18680870382 0x15ec49580b701fa 0x24fc4e189410526) (w 0x3404581fb088e 0x1832006c93f051e 0x3600682b310e6 0x176c08580a70c29)) (q (w 0x111c006805309fa 0x13dc2fa408183f6 0xb6403388030986 0x15ec09e800d00a6) (w 0x3a043c1fb088e 0x1cac4dc80870672 0x6c0da83730116 0x7ec22382b3001a)))))) (q (q (q (q (q (w 0x20649f828f0102 0x14c04083071281 0x176c085857b001a 0x360fd844709fa) (w 0x25d40c181930d45 0x2841a882770bea 0x176c08580091092 0x3414788bb09fa)) (q (w 0x7ec2238221036a 0x1b544dc4081927e 0xd4403285f50f42 0x5cc0b281811256) (w 0x15ec1b9846304ee 0x22ec27e85db0216 0x6d4006828f0116 0x204007893f0442))) (q (q (w 0x360fd84470036 0x172c043c36b0bf1 0x4cc38b884f0422 0xdcc29289b9027a) (w 0x2041038131028e 0x22c00681ef0af6 0x24fc110801b051e 0x21a0b9c1fb088e)) (q (w 0x26e409e817311f2 0x22c2bd83730a4a 0x4cc38b884f03de 0x341038131028e) (w 0x88400d828f0102 0x3649f81fb088e 0x111c006828b0b45 0x2312006c93f03f6)))) (q (q (q (w 0x112c2d1401b867a 0x267c2c440818b06 0x21e2188011067a 0x320b9c4610651) (w 0x112c27e41818912 0x3d44a8418389de 0xa8a0c1c9a10306 0x24d20c3c1e3049a)) (q (w 0x101a0c1c1830516 0x30423a41938826 0x6d632283ec8183 0xfa20c3c113030d) (w 0xf9445541fb87ca 0xc1e004833a8443 0xd8a19cc0f90c85 0xf8c36a433b88e6))) (q (q (w 0xfa6213832a86d7 0x286a223c42d0e4d 0x10ec0d544758856 0x10e623684388357) (w 0xf2084c4770211 0x11c4235403d87c2 0xa4c1f6829688db 0x11c61ec890c852f)) (q (w 0x1d9a23bc24b0b95 0xcf40b944c38826 0x16cc225858482e7 0x150609e86c689ef) (w 0xcf40c1845906bd 0x1a1c4be45599342 0x11642ac894f04a2 0x156614581831342))))) (q (q (q (q (w 0x15640c086ab129d 0xa2c0c184591342 0xc4c0b989a08303 0x5ce4aa8951016e) (w 0x103c21b8325010d 0x116411d81730816 0x604040800d08c2 0x158c1b7408792aa)) (q (w 0x34043894f0cf6 0xa141418874810f 0xd24437827682e7 0xdbc1cd81731096) (w 0x19ec209867f0e62 0x17222acc087001a 0x22c3a1860d06b2 0xd1c13b828f0c92))) (q (q (w 0x18322b1c1830692 0xd4407485c900a6 0x172c131899a8b97 0xa3c04588150992) (w 0x9e422a83470bc2 0x1164204836f0ac6 0x21c1928183001a 0x148c05b81810b52)) (q (w 0x9da192c5590b02 0xb643068453008e 0x3f4264456381ba 0xd1c3ac45cb861a) (w 0x2dc2b184a50b96 0xc94147808b063a 0x148c2c081810b52 0xc9600680870ab2)))) (q (q (q (w 0x129604586810b01 0xa3c25283250b91 0x21c0c185590a46 0x148c40f8580864b) (w 0xc962ac83250626 0x148c2fe89d70bc1 0xc9432781810b52 0x70417c44a5801a)) (q (w 0x22c351813900ca 0x118c252828f089e 0x193c2058523010e 0x34192840d06de) (w 0x172c11382fc85f3 0x172415a828f0116 0x60c206836f05f2 0x2dc0c085a9010e))) (q (q (w 0xc9432785230b02 0xa3c0e74227801a 0xbe6376850a839f 0xc9622c86ab0ae9) (w 0x12962be854f0ae9 0x60c22c86ab0b3d 0x1c7a0c0c181044e 0x118422c881f0626)) (q (w 0x60c1924559801a 0x8ec2ac4325844e 0x15661138181064a 0x9f401c80130119) (w 0xd5c1ba88ad0c5a 0xcf42d784f9052a 0x341fc84590ab2 0x8ec04382590306)))))))))) (q (q (q (q (w 0x21e1138181064a 0x60c11384590d55 0xdba043c0870a2e 0x13423486010572) (w 0x20020c0c00d010e 0x16c0d84183861a 0x4144c484da844f 0x15661a8859a864b)) (q (w 0x15aa17cc2f90a45 0x141c26a45158a2a 0x141e2cf85a10b52 0x17722b1c61b1189) (w 0x26f429145cb9012 0x15ac216858e8bcb 0x143c17c88f48c2b 0x74e0e9885c8c37))) (q (q (w 0x135a31fc8c10a2d 0x186a321c5c50ce6 0x191628f861b8396 0x192628f80650b89) (w 0x17ca243c1d7090d 0x102a339c5c907c2 0xd3233ec31d0402 0x206c1e2431f863e)) (q (w 0xf542d04687877e 0x2dc28d46958b4a 0x11242bf46d18af2 0x1d8c26946d38ad6) (w 0x24744cc8351145e 0x265416682c90e5e 0x10f410c824907ee 0x118c22c889b0fbe)))) (q (q (w 0x86620c800d08c2 0xdc40068841105d 0x25ec4f2895889a7 0x26643fe88bd0dbb) (w 0x1bb60068177123a 0x14c02d807f12ed 0x64437688fb11aa 0xc0c04584d31272)) (q (w 0x1cbc417891d1086 0xb441d583711326 0x26541d082cd0592 0x16e4cc8219001a) (w 0x9444ac810507a1 0x112427789310b06 0x16c4cc844300aa 0xff)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,16242262139),(7,1053922586415644778),(8,14362820694),(10,132506923434160),(11,174242850776866923983668606799832529756174),(12,14362542103),(13,4464643554371925893176),(15,132506654998726),(21,1085481322133446801),(29,737845512785097024938428432422),(30,2312449737063961360003637638086690),(31,1040449725315334291),(32,11543896205),(33,133604488110110),(37,13892804747),(38,1753174),(42,16241868914),(45,9187568551774213587067),(47,16241926258),(58,6789090952341408063631),(62,7674566190327676354696),(63,5050919226831725280694372083032111),(64,1053947878404218944),(67,128654806835287),(68,1121528813870252205),(69,1425454),(70,282270278373146871828672757766),(72,828761298221342856),(73,1466517),(79,133605830647955),(86,1040455768535548038),(87,599226755274964923006987788302),(89,117570471175457090184601610),(90,828746454143238279),(96,105555331112985),(113,9039926980311222476850),(114,17594266632214),(115,17594266632206),(116,17594266599438),(117,17044175241230),(119,12886147105),(120,1179681),(123,10201727009),(126,292759816382890001),(129,1035907082286850064),(130,10201341985),(131,4722659249284238778385),(132,302093037066712476841127903264),(134,113262583201825),(144,91819019944070),(145,94018043199622),(146,98416089710726),(147,124804368777350),(148,14905419600110310195234),(149,1058457524204880006),(150,95117554827398),(154,194621209362531),(156,132506990731430),(157,75264635322574957832405161),(159,10847144907794660253702),(160,1121523314097250473),(162,1040455773166362759),(163,95668787273862),(164,126455515512999),(165,122406174417886809864421391),(169,463901001410535466),(170,136905372303390),(171,129206576603278),(173,4868293345967603203088656224075916),(176,1121509569798824014),(182,132506923434153),(183,129207784300683),(185,124807254859944),(188,1117005970171084857),(191,8707921672960638042284),(192,15704932475),(193,118211392708743),(194,1053944578930204810),(195,869298093518168209),(198,16711491737),(199,74962330125735402235445422),(201,136905506963666),(204,73148535414754917602287639),(205,7674696810111240904840),(206,549499634859982883),(207,8707655931444491026493),(213,136905372819534),(218,132504976629838),(219,70126220951338424833982641),(220,20438908871767922594345081297543888927),(223,174242850776866923983668606799832529756177),(226,63173458435320734479958160),(230,16241320050),(231,842216563175317526),(233,4169401045560099864593),(245,770172164820566063),(246,1085497266461343889),(250,129207784562827),(252,3800470679781707800623),(253,360331405596942367),(257,102266662445202),(258,133053390684339),(259,133052988022930),(260,133053390676114),(268,1121529360605945979),(271,12684796050),(272,355825057190502431),(274,8966158065149775757486),(275,4058639506428005761041),(282,1058470171139063982),(286,16712081486),(288,1094498968695095482),(289,4464621008332886638617),(301,15839207605),(302,599219198787616088661734842400),(305,132506990731409),(307,16712048824),(319,127007619932295),(331,35738154827808),(335,36574175502955779451183151),(342,508932599234945041),(350,116010960453811),(373,495439944778072134),(374,914291202865094670),(375,495439944778039310),(376,495439394686681102),(377,4538191806347448934425),(378,118210788909194),(380,136352327213086),(381,132506923163819),(387,1053955575052951699),(388,62128916791313),(394,1522279351851835410),(399,1089988771125084306),(402,10200817695),(403,4353895520541424107599),(404,531473140380483606),(405,531473140380385302),(406,531472590289027094),(409,9150269678076404564000),(412,292764214429425678),(413,508960090113048608),(416,136349643120727),(417,118211661430963),(421,1089973924563828850),(423,436896997308817433),(424,62128917176352),(425,436881601528569878),(426,594281947880267362000888446990),(427,391843406298734606),(428,355810211233259542),(430,36876296263881447094837295),(431,70375254458400),(432,70375254392864),(433,576514084523606048),(436,194621209395299),(437,463901001343385614),(439,15705358563),(440,16242229475),(441,16242262243),(442,391843406298734618),(444,132506654736529),(446,35667370430758769427931215),(448,1121528264315601077),(450,553978492052963360),(451,4722911471756710117408),(452,1116991675178483841),(455,67078129041473),(457,62871263855890825760309384),(460,133605092409491),(467,4722659249284775665693),(472,1053909390396850243),(473,8375371309099063795754),(499,132502694854686),(500,517962341498273814),(502,1572993),(507,134156593750204),(510,75264192109763250392547383),(520,436879402505281550),(522,136905506594969),(525,1117025764669620397),(526,16644980855),(537,4464634545523806445655),(540,4464643552723128221752),(541,16712081601),(543,544971293066715168),(546,14362001441),(547,463901001544753174),(550,1783493080055103546),(559,8596714223584733315110),(563,136905372590272),(564,133605831139506),(565,70376932425838),(566,549505682912428097),(568,7600923311622351831078),(570,463919145969901590),(571,9187564019034038345881),(572,14351864145614343323654),(573,36876480744838482845556778),(574,14315123789751604543522),(575,14942159955973048975366),(576,15089733908562725388294),(577,131957100691567),(578,11031603344631304355874),(579,1085466478256726191),(580,16712097976),(582,80273610948638),(583,16107184158),(584,3837386685927263756335),(586,1035908187906162790),(587,544997684231815238),(588,8855473078960982540406),(589,1089951383434608754),(590,1080944184179867760),(592,98967590600732),(593,136343804387356),(594,1080912294382583840),(595,64877025058838),(596,508942495175229478),(597,8670987641971212140682),(598,9664471073),(600,1099010266178748593),(606,1080967826968477808),(609,136905507086567),(613,118211594313880),(615,8375353294700285845542),(620,896281202939060246),(628,396364600662482975),(629,127007485730958),(635,128655343706179),(643,74962256289195867029110840),(644,136353804386393),(650,1116998273186873401),(658,15503999142),(659,1085496716705276043),(661,80273610948662),(663,837749804301860922),(664,864771402066083904),(666,927821796849270862),(667,74962330103191560676098184),(668,1080969466973904926),(670,1094498968694898834),(671,544988887132012576),(672,4464575984431777832985),(673,133604220297363),(675,98968060395688),(677,83573018345611),(679,508960090113040416),(681,133606502006965),(682,116009685147786),(684,7600923311625707454496),(685,126458267328631),(686,16174669997),(687,133605830910133),(688,211686776753045521),(689,5030631838868117036581151470002232),(690,680108418677530674),(692,128656685785142),(697,576527830231138359),(708,1117010367815032890),(733,118211392708750),(741,8854869536682698727456),(742,13892698251),(743,1080981568514555993),(746,8855365002462174257199),(747,1035883994690215951),(754,74962255937845270059155486),(768,16309215430),(769,72541969292386527460245518),(770,1080969473349263407),(771,95668787273871),(772,508960089509019718),(773,131956832059503),(774,13893189774),(775,1040455773166624942),(776,131956831797359),(777,136905372786857),(778,126456320417850),(779,35667370426252419142180911),(780,1117019161626460249),(781,74960484874773808474751006),(782,9150639005139001679915),(783,1094503917638443206),(784,103916332540050),(785,16309215439),(786,1089976671128141934),(787,4464621008333423632416),(788,1080969471201878075),(789,14429659271),(790,391843957598208031),(791,98967590600758),(792,16643973207),(793,16644751479),(794,16644882551),(795,8634112156668168364046),(796,75262421204315027322716230),(797,12886081569),(798,1094477525801844870),(799,113256140496911),(800,14430118038),(801,614090802635468642497459511328),(802,74962256117989255153975326),(803,136905507037410),(804,1080977167783157775),(805,132506923630800),(806,111607544397852),(807,136905506832562),(808,132506923581642),(809,16712106225),(810,12952387614),(811,102809639051279),(812,80273610948704),(813,1040449725382910154),(814,16711614633),(815,136353267245134),(816,14362271774),(817,9187573055373908082865),(818,136353803870262),(819,136349106577424),(820,136352327532601),(821,1117010367815278650),(822,136347428249630),(823,16643973150),(824,131955220668446),(825,1117019165250486383),(826,1117025761380720704),(827,136352327721024),(828,16643973216),(829,136905506963634),(830,134156727574675),(831,16712098024),(832,3210089283435748392991),(833,16644055070),(834,16644964481),(835,1058470170803470504),(836,16644055094),(837,7674777888649368625296),(838,131957099716638),(839,126457662529566),(840,128656685785118),(841,1035930175722233917),(842,1080990367291924544),(843,1040455772025503878),(844,7600923345158597246998),(845,127008023109782),(846,126456253759655),(847,136354877939814),(848,16309346519),(849,16175169712),(850,113257147531311),(851,126456320278555),(852,131957100232815),(853,576527279267176480),(854,128654538301536),(855,1040445877024571527),(856,4501487472134567878682),(857,517946946456313882),(858,4353868498943659786262),(859,680096872194629658),(860,968387732895285383),(861,797197610338566158),(862,113812742193233),(863,4353949547791886106646),(864,644062579161038879),(865,9150639008432972570679),(866,4501523500931586908202),(867,544983387358937113),(868,4353724365610353369110),(869,806209208243904534),(870,576527830432440367),(871,1116998270905163831),(872,126450683011095),(873,133053390217270),(874,4058747597217444741134),(875,129206509420686),(876,131957100494959),(877,4058747597217511890958),(878,73146874960095255932444751),(879,132506923581610),(880,126457662529583),(881,1053944573828915243),(882,73148682988747097684164743),(883,4722659249284775673885),(884,128655343706227),(885,7896134288640320413774),(887,56220437682920203387068467),(888,36876591447815424003498039),(889,118211057508499),(890,770176012641493006),(891,968389381894381715),(892,1040455773166624934),(893,1085496717980680366),(894,132505044304014),(895,132506990731472),(897,129206710821018),(898,128656685785135),(899,1085496717980688557),(900,14430101654),(901,133605092835482),(902,1040449725315760270),(903,114363102093451),(904,1085497268072095913),(905,14430060691),(906,968389382498336903),(907,134706416214162),(908,4243233079294842822703),(909,833230805940977686),(910,128657222721642),(912,2028404386284037923462673126735878),(913,7342335626572483805222),(916,16309215382),(917,8523413693780991524998),(918,553978492321464352),(919,129206576603334),(920,16712106153),(921,648548036309671951),(922,783705503623798799),(923,15503859878),(925,1085497268139204777),(926,70126220870273081181323408),(927,1121523863450353816),(928,265729972281516054),(930,576527830432489519),(931,1121530463137849543),(934,355801964828868625),(935,12507189738243388162054),(937,129207784562858),(938,136905507037415),(939,14430126215),(940,114363102478471),(941,16175161520),(943,15436791927),(945,576525631207882811),(946,1040455772629491847),(947,136905574195431),(948,265742616665235481),(949,1090003616747274442),(951,136352327991353),(952,1121528812259319953),(953,129206710657163),(954,133057081778349),(955,127008023134415),(956,1121528814205984976),(958,576527829895405623),(959,1116963084520243296),(961,576525630872313915),(962,1121528813870399662),(963,16712081615),(964,1094503917571096746),(965,14428987415),(966,127008023109779),(967,576523981604872279),(969,576523981604839483),(970,1044962120431968425),(971,127008022642823),(972,1040449725315375251),(973,698105774689484831),(974,118211594018951),(975,132506655146182),(976,132506655146199),(977,136904701657303),(978,15503909014),(979,1094507216374653143),(980,16175169735),(982,1085495067505336465),(983,1053959970750283865),(984,133605830860978),(985,15503909074),(986,132506923491538),(987,1044962122310992040),(988,70376462573671),(989,136904701657295),(990,136904768495769),(992,7084346957107501006992),(993,132502963200081),(994,15638126802),(995,1085473625149415454),(996,8892393620597372199057),(997,16309362903),(998,1121529911972421813),(1003,134156190752941),(1004,133605092876435),(1005,4169256924873861890073),(1007,16711614645),(1009,123615100291544634567647238),(1010,117269494144196338226946082),(1011,113257147588662),(1013,932356186829086859),(1014,851247403742085146),(1015,1044962122311000233),(1016,932325396946477110),(1017,8966135536152227135542),(1018,1121529913046163637),(1021,927843781712404495),(1022,15638126742),(1023,508942495175229454),(1025,132505044336838),(1026,481918149437308975),(1027,129208119345182),(1028,508942495779250208),(1029,1080977166776803382),(1031,126450280030247),(1032,132505043845255),(1033,1121528813870399654),(1035,136905372827856),(1036,113259361722383),(1038,4169459592354651750414),(1039,396364601467789343),(1041,113262180548635),(1042,131953878499355),(1043,98967590625448),(1045,927847080649941007),(1046,1089970077414260850),(1047,8929061900173704495227),(1048,98967590600734),(1049,1117025764334076084),(1050,864790096045736000),(1052,1094503917571063974),(1053,8486466157489234174016),(1054,1094503917638443174),(1055,72846488431799445993488416),(1057,129207784300717),(1059,224308023312483),(1060,1053957775351300234),(1061,136905507045564),(1062,53199082463660704275710088),(1064,118211594092690),(1065,1121523315976298665),(1068,132506655146153),(1069,869298093518282912),(1071,1121528814205984944),(1072,132502963724318),(1075,16712007861),(1076,4501298320399858393117),(1077,113253321924623),(1080,15772278926),(1082,124806650757288),(1083,98967590600871),(1084,16309215367),(1085,1121498023584948377),(1086,1080943078694838302),(1087,1035941169831927838),(1088,62679277158430),(1089,136904701386921),(1091,136905573703833),(1092,927840490828922958),(1093,1035941169227751463),(1095,4243142982560129671199),(1097,128658296397871),(1099,517946396499173398),(1101,16711590041),(1102,66526963695648),(1103,98967590600800),(1105,132505111232685),(1106,1117019159478525991),(1108,16309215441),(1110,391843957598109727),(1111,1226677109833320969141501487879933566155636742),(1112,869298093987987513),(1113,129207784399021),(1115,1085466478256726161),(1116,4353697344012589121555),(1121,355810761995763743),(1123,136905372786872),(1124,132506923630799),(1125,132506923622608),(1126,132506923622607),(1128,8855301948225745174700),(1129,770158970211262478),(1130,463918595744325646),(1132,8854941606369753817102),(1133,833228057832972320),(1134,114363102445583),(1135,1040445877024596103),(1136,129206576603271),(1139,7083941572658568880142),(1140,7600923297329841561632),(1142,136905506693301),(1143,1085496718316142761),(1144,117661100073106),(1145,544971292731113504),(1147,16712097961),(1149,1089988770051088470),(1150,131955220668463),(1151,1116971876787626000),(1152,132505111232681),(1153,16711999672),(1154,1085495067438227601),(1155,2393596696664114799487050347438107),(1156,4243021385370123362333),(1157,129758144053387),(1159,69517699032671230961770526),(1161,3209999211442194341917),(1162,16643973148),(1163,4058540427786295001129),(1164,436884901741330463),(1165,1094506666081501295),(1166,1089984372004577358),(1168,1085494517749383337),(1169,74961886858856304440893471),(1170,4464548950739385712671),(1171,6789154008234084860039),(1172,508942496047685664),(1174,79171347292193),(1176,508960089508945949),(1177,1080962878159519856),(1178,1572897),(1179,864793391291850816),(1180,98967926169768),(1181,15436013683),(1182,837722860897443871),(1185,4353823444802960932895),(1186,355810761995796494),(1187,1053948423730757738),(1189,36574359938868021761269782),(1190,124807523311784),(1191,1117021362931589240),(1192,128655343706142),(1193,1099010266178789557),(1194,128655343706166),(1195,8855491099955487432747),(1196,133053390217246),(1197,136351925067834),(1199,8855473063568490938479),(1200,136355548946544),(1201,1085496718316282025),(1202,74962256181087484129320992),(1203,9150422813660022513722),(1204,1121529909959033000),(1206,1117019163908300858),(1207,136355684073591),(1209,9150512881256066572303),(1211,1089973374069727248),(1212,837753101829955608),(1213,1089973374606598168),(1216,131948911796249),(1217,117655663566870),(1219,1053968769125048378),(1221,680086977596620831),(1222,128658297176175),(1223,1080990366889271354),(1224,131956831281248),(1226,133053390217312),(1227,1080966173405634672),(1228,1090003063702249584),(1229,1117024663345430617),(1230,1116994970424639603),(1232,128655343706208),(1233,1117024664419237999),(1235,927843786075037774),(1236,6510092321),(1237,128655746220065),(1238,7084207325725359611937),(1239,1053968769527701568),(1241,16174784688),(1242,1035941176476033082),(1243,4501298320399321505818),(1245,128658296397854),(1247,896276804355612686),(1248,4243016880121228550169),(1250,14430126289),(1251,1058472919917772935),(1252,720660063086329992),(1253,136355146293354),(1257,14429577351),(1260,1053955575388168256),(1261,15436013664),(1262,1035941176878686272),(1263,128656686456943),(1264,1117019164310954048),(1265,128658296463466),(1267,62127708831774),(1268,131956831346800),(1269,128656685785184),(1271,1085495067505451143),(1272,869295895300407456),(1274,9150670534185087017089),(1275,8633553661386845052950),(1277,247715573772009497),(1278,75264635336085756714516649),(1279,85214298890254),(1280,1080990361922691111),(1281,355810211233259546),(1282,2914833287466285522969),(1283,72543149586752627638919200),(1286,1117021364273741935),(1287,29080310734375971270807793811272753174),(1288,265729972281516046),(1290,83015275634702),(1291,136905573982418),(1292,963883575189897266),(1294,1581102),(1295,211686776753012753),(1296,294663884419202946561789394975),(1298,7932595391639884849166),(1299,576527830432210991),(1300,1531950),(1301,73147612721771263837487151),(1302,8928800659505587036207),(1303,16241279009),(1304,549504033309073455),(1306,599200157689443801897040732191),(1307,74960485050441682538389526),(1308,1089988765218496535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64627789310b05 0x976517825d0b4d 0x116412e84490321 0x1ef436e4191932a) (w 0x265402d89990322 0x20bc0b8808b123a 0xe420c8c00d0432 0x12ac1b882b50c0e)) (q (w 0x5c40c882d70c1a 0x864417805b02ee 0x1fc4ca4177801a 0xb5c48e82b900ff) (w 0x20bc1e681770786 0x1fa0c8c00d0432 0x22c0c8839105ea 0xb5c48e82dd00b6))) (q (q (w 0x20bc1e681770786 0x23ea03fc00d0432 0xe4409b82f5115a 0x23ec05b8a0e8323) (w 0x160c07981910572 0x13bc03f828d12b2 0x118422c80550892 0x5dc1e182dd00b6)) (q (w 0x3410c882f079a 0xdc41e0407f8da6 0x20bc1e6807f02ee 0x1fe118800d0432) (w 0x5de2c184490b4d 0x1fe02d807f0885 0xf0c16b83511239 0xe120c8c995001a)))) (q (q (q (w 0x8664bd8995021e 0x6ec0bd81151099 0x3410c81cb0116 0x25ec08781d312ee) (w 0x43c0c88177132a 0x113c0bb897b132a 0x8c402d8999087a 0x57c0ac824f04a6)) (q (w 0x16c221807f025e 0x2654496836080b7 0x5dc40b83010622 0x3402d843b0792) (w 0xe9433f805b88b2 0x1184231837c80ff 0x176449884fa82b3 0xd940ac85ef0b42))) (q (q (w 0x25a447681610c8e 0xb3416480110e5e 0x1cc41ca87cb0742 0xf3402d84130cfe) (w 0xdbc0c9415980fe 0x19fc10183a1063a 0x1fc0ac81810702 0x5820acc05b1096)) (q (w 0x167c040872f06a2 0x57e22c82950b4a 0x57c076819b0c75 0xb34118827900fe) (w 0xa2433f82d10592 0x96c209873112d2 0x12240ac805b08aa 0xc0c2cd405b80b6))))) (q (q (q (q (w 0xc0c2c9407f8b4a 0x57e1cb843882b3 0x5de2c983d30b21 0x32e065821b0189) (w 0x1bfa020c0410105 0x23dc4b44083879e 0x66e0eb88ee8323 0x74e28f80f309fd)) (q (w 0x22e210cc1791431 0x7f40c040b18162 0x5341bf421b801a 0xdb404f415182a2) (w 0x93e0b58152813f 0xd1412ec3ed06bd 0x3062d484d50182 0xdf605c80bb0a61))) (q (q (w 0x1e721c2c3c904c5 0x14c47343ab862e 0xf461d5859d0a1e 0x2dc195835b11a9) (w 0x1a42cd883b0ada 0x10ac1e8859f0c76 0x168428783ab0b3a 0x14c01180251072)) (q (w 0x15b449a83568047 0x3a2012c50f00a6 0x29c024837d01de 0x143c02987290e16) (w 0x1ca2024c0250b3a 0x1240228531012e 0x8e012859d0046 0x9609e83e30705)))) (q (q (q (w 0x1faa022c6f50789 0xe1c2d4404985b6 0x20423542db87da 0xcf429f435b87da) (w 0x6fe0e481be8707 0xe1e26280570a3d 0xa6414a81c1033d 0x26c04b8702833f)) (q (w 0xfb423789468757 0x21dc43a881287a3 0xfac15c83908873 0x13160b2826e8957) (w 0x73421786a10099 0x1ed41b744d38852 0x134c12c83170482 0x10a40e6842f009a))) (q (q (w 0x18d43e2867e8483 0x734217804d062e 0x1d1c19844d38852 0x136c36385e08b3b) (w 0xa3c02a46078aea 0x1b76381800c80ab 0x17c2d3810f04b9 0xa6212ec4e3068a)) (q (w 0x8e420882f3034a 0xfb42b3857f0a42 0x138c02f85a7021e 0xfb45168566821f) (w 0x17c23342f380be 0xfb42b381cd1456 0xbcc2fd85ff00be 0x1892087c25d021e)))))) (q (q (q (q (q (w 0x43c2ef425d80be 0x17c51a85a6821f 0x2bc36e42f38ace 0xd4a057c34b0936) (w 0x165411a83710332 0x171c2bf800d0bbe 0x21c4006419985e6 0x2ba1a5c2f30b8e)) (q (w 0xd2c029806900ce 0xbcc2e3857f0332 0xf642358501145e 0x17c1f68567039a) (w 0x29c34d8a38815f 0xf942e383e30be2 0x28bc0d380e90ace 0x219c41641998ace))) (q (q (w 0xc3c3b880890736 0xf8c2f883e50b8e 0x1e406340898ace 0x20b411880a30192) (w 0x5b41e481e1107e 0x17c2d38a2f002a 0xc3c46f849b0bfe 0x15fa03cc10f0a4e)) (q (w 0x66404485ff124a 0x17ec02f85a70bbe 0x10c403c4089815e 0x149c470849b0756) (w 0x97400680af0bf6 0x3416b876b0112 0x2bc2fd808904ba 0xb44141853680f3)))) (q (q (q (w 0x192c0c786df1272 0x43c00a816d0792 0x97400683710862 0x262c05785fb0112) (w 0x159c03c85c7145e 0x22412e800d1196 0x17ec18880af0bf6 0xbb41a64079815e)) (q (w 0x11dc41640a393fe 0xc4400a816d03c2 0x3403c85ff00b6 0x2bc2fd808904ba) (w 0xc2c2e34079821e 0x16dc2a481bf07ca 0x28bc1f685670bd2 0x1e4263805f0b4e))) (q (q (w 0x17dc1ef81be8113 0x159c2f485b70a92 0x17c2d38a2f07da 0x6fa057c079098e) (w 0x152404485fb07b2 0x28bc1f685e90b6e 0x1e4263805f0b4e 0x15240df40898ace)) (q (w 0xfb42b385e90b6e 0x131c02f85a7145e 0x1c3c18f405f80f2 0x238432d80710012) (w 0x17c42e3815705ae 0x22402f83e307ca 0x148405780790ace 0x1bc17f405580aa))))) (q (q (q (q (w 0x1e5202fc2d70582 0x3bc1ac407982ba 0x28943a640898a1e 0x20e402a405980b2) (w 0x3263238054815f 0x1382087c46900a9 0x11bc23984e50876 0x15f4239857482db)) (q (w 0x5b60b684da8333 0x148c26480ff0bc1 0x12fc50f8516839b 0xbb6407860684bb) (w 0x203c25f80570c05 0x255c23986e285e7 0xd2e045861d0876 0xfb21d5c47307a1))) (q (q (w 0xeac2ed43d18876 0x6841a583ec8757 0x17ca1a5c3ed0516 0x10c62e4897311aa) (w 0x1c620b6c16d07d9 0x31c0b64469872a 0x1a2415086830152 0x85405383ed0876)) (q (w 0x1a2405b868288ef 0xe2410884768937 0xfb40f281df0876 0x131e22d822e88ef) (w 0x132434181cd143d 0x23c20e6c3ed0876 0x3dc1b980c703fe 0xfac12e838d0722)))) (q (q (q (w 0x85c10882a108ae 0x4f434f8137042a 0x11bc34481ef098e 0x10ec1c48477039a) (w 0xfb40f481e503be 0x31c2558456818f 0x131c09b813d0d3e 0x1a241c4821708ee)) (q (w 0x77c0f281ef0876 0x198c34240c787da 0xa2c2588217040a 0x101a063c3ed018e) (w 0x212c05083c70766 0xe0410282030826 0xa2c22e84590d0a 0xeca07bc3ab07da))) (q (q (w 0x1cdc34f41cd878e 0x116c1178447026e 0x190402641ff8d12 0x7fe0ff80a70936) (w 0x4f430089430099 0xfd41ce82c90d3e 0x31c0f7845b03fe 0x3dc21d86830d12)) (q (w 0x1a7a10bc3ed0696 0x14941fa825d88d2 0x140a3868903fe 0xdcc10282090262) (w 0x3dc21d821700aa 0x6841f6828b0756 0x31e06381ef0696 0x3de2c5846f0b2d))))))) (q (q (q (q (q (q (w 0x31c13c834b04d1 0x10ec07b845903de 0x7fe06383ed0502 0x64c1b7813b10e9) (w 0x188410280a10826 0xfb434282810512 0x28606381ff0426 0x9ba063c6c500a9)) (q (w 0x117422d8459120e 0x7fe0e081528277 0x132102c45d0da9 0x103402a420991aa) (w 0x117436a869e842f 0xe22137c6890696 0xa861f68289050e 0xe7415a81b707e9))) (q (q (w 0x4f409d41b78616 0x1a240fb81b70d3e 0x4ee0da83ed0876 0x4ec07bc28b01ed) (w 0x1a0c1a583f906e6 0xfca09dc3ed0876 0xc2c227838903be 0xfb421d84090f62)) (q (w 0xad4482873c836f 0xe361f6830b073a 0x4ec02a81b706de 0x4ee0da80a10342) (w 0x1024185844f07e5 0xfb40f2838d06de 0x1cec388825c836f 0x9761f6843b0d12)))) (q (q (q (w 0xfb40f2830b1241 0xe3423d869e871b 0xeac22e8459078e 0x6dc02a83ed0876) (w 0xd2c05081b50276 0x6dc02a825d0342 0x6841d581b50276 0x89c333413b8142)) (q (w 0x1a2409e845d0622 0x1c4434f83f3036f 0x79409d843b0696 0x6dc480422787da) (w 0x79421d813b0696 0x19434141b787da 0x11441d9840884bb 0x2841a5845d08b2))) (q (q (w 0x89e11383c70756 0x13424d80ed01d1 0x1a0c39b88a910b6 0x1a7c490813b04ba) (w 0xfb40f2843b036e 0x11744df41b7844e 0xe7c490838b0602 0xdcc12e82050d3e)) (q (w 0x4ec1a581e5036e 0x6de1f6843b0d12 0x8141b987b70d3d 0xd2c34481a107f2) (w 0x6de0db83ed0876 0x1a2434180f106ad 0x6dc02a88a9009a 0xb341f6843b0622))))) (q (q (q (q (w 0xfb421d826e836f 0xe7435d83f483cb 0x7940db834b08ba 0x4ec1f6843b04ba) (w 0x164c239858a8277 0x13fc23984f8836f 0x24cc239889e83cb 0x146c0a9850a840b)) (q (w 0x9be1438380844f 0x15c25f8473070d 0x78c1024387891e 0x17ba0f1c3ed03ba) (w 0x7921c5c5d908e6 0xa2c0db848f0ed2 0x28421c6c13b07da 0x44c0f2c1e5070e))) (q (q (w 0x123c076838d02da 0x4ec1f6828b036e 0x78c1c381ac871b 0x9bc1a5845d0382) (w 0x5b20f1c13b07da 0xa8c11882511382 0x6dc02a838d03c6 0x4ec1f6848f0516)) (q (w 0x19ec0e6884a83c7 0xd2c22e845903c6 0x6620e6c3ab0142 0x7360e681e38276) (w 0x19ec20989fd12d1 0xd2c22c81b7018e 0xa2413c813b0142 0xfb40e68281050e)))) (q (q (q (w 0x105c4a940a183c6 0x4ec0508684818f 0x4ee145817e8143 0xdc20bfc8d30781) (w 0x57449c83c10742 0x122422784530546 0x110405083ed0832 0x5761f682510f7a)) (q (w 0xa2c0db81e5091d 0xfb40ae811301da 0x1eda089c3ed0876 0x116c22c843d01c6) (w 0x7dc1d083ed1106 0x2840d0875500aa 0xf440cc828b036e 0x92410240e387da))) (q (q (w 0xfb43eb84410e62 0x1afc02a415d8142 0xe2c09e815d0826 0x6dc24780a901c6) (w 0xa2c22d83d10332 0x38e089816d07da 0x3da089c64f00a9 0x116c22c83ff03ee)) (q (w 0x1541fb840f0d12 0x1d6c0ef83890aa6 0xf241f689630542 0x3de07186850142) (w 0x97407b836502fd 0x7041ce88c9036a 0x1a1405083c90eb6 0x7fc3ad40f781c6)))))) (q (q (q (q (q (w 0x59407b869f0d12 0x28407186850dbe 0x253422f873a82bb 0x2841e4845d08b6) (w 0x1a2434f813d0d0a 0x5741b283ed01c6 0x154c4fa416d81ee 0x5741b8816d0eb6)) (q (w 0x38c34283c901ee 0xfb450e83ed0142 0x32071c46b0143 0x2400281810c7a) (w 0x5761cc805481ef 0x1ad2044c0890b35 0x15ca0b6c0e905d2 0x2843b1417f8142))) (q (q (w 0x6d60508a268333 0x1520dbc40f07ed 0x7f402a41cd862e 0x79620b805483c7) (w 0x1520fec40900a9 0xdb402a41ff8816 0x92631e8054840b 0x15212ec3f906e5)) (q (w 0x28414c426f8806 0x81e1fc82068503 0xd7a14cc0a106c5 0x104c02a42a18142) (w 0xc5e050843685d3 0x1521a5c0a10869 0xc6c02a431d863a 0xd7e20280548637)))) (q (q (q (w 0x1521b0c0a106c1 0x28414a42018402 0xd8e1fc8674852b 0xdc21b6c70b00a9) (w 0x2843be437187f2 0xe1e3d3805486e7 0x1521c4c61f00a9 0x150c02a438b8c02)) (q (w 0xe660508792871b 0x1521cfc7d900a9 0x14f402a43ab8c46 0xf463fa80548767) (w 0x152083c0a1020d 0x2843dc43eb8fe6 0x100e33d805487db 0x1e0a202c0a10f1d))) (q (q (w 0x21e402a44078142 0x102e1fc841a8813 0x20ca206c84b00a9 0x1f3402a441387f2) (w 0x106e3e58054882f 0x15221ac8a900a9 0x157c02a44378e52 0x116e244805488b3)) (q (w 0x15222ec75500a9 0x10c02a445f8f12 0x11a648d80548087 0x25ba235c0a112c9) (w 0xfe43ba446f87f2 0x11de1fc899488e7 0x25620c7c3f9031d 0xfe4372447b87f2))))) (q (q (q (q (w 0x10761fc841c8913 0x283a199c0a10665 0x1a8402a448f8142 0x5e05080168937) (w 0x1520c9c19300a9 0xfe438b44ab8cfe 0xe9e05083a68963 0x152263c0a10dcd)) (q (w 0x89402a44db907a 0x138e05086aa844b 0x152006c3f90019 0xfe418f44c38986) (w 0x6460c88054863f 0x1b32280c3f90da5 0x2843bf45218142 0x14de47b80548a4f))) (q (q (w 0x6fa29ec67d00a9 0x27c02a41bf8142 0x8e0118054813f 0x12622a1c0a10e89) (w 0x2840cf44998142 0x67e1fc86dc8143 0x1521fcc55300a9 0x105402a40c7818e)) (q (w 0x105647f84b680ab 0x38a25bc6290b25 0x26340714425884a 0x154e00680e28a93) (w 0xd822afc1cd1091 0xf742c845678602 0x107407145738b0e 0x165638280e28aff)))) (q (q (q (w 0x15f22d3c3df0115 0x1af22dbc57b07a6 0x120c07145c780a6 0x17a621380e28bbf) (w 0x13f627e80f50a39 0x6622f8c93b01c5 0x3d42ba45f7883a 0x38a2fdc4ed0a16)) (q (w 0x9044ad45ff8ebe 0x10340ca89b28c03 0x20a30ec3cf0c0f 0x13430e8635086a) (w 0xfba041c429085e 0x10521f7c41b086a 0x6c29f8179060a 0x19a441f4415867a))) (q (q (w 0x10c220ac4150b3e 0x178426485c9060a 0x1bfc1b7872f082a 0xd842f044158f52) (w 0x1b3c08b80908863 0x19a4050401b8036 0x10c400d80a18b3e 0x13420a8301059e)) (q (w 0x22c22b840f07de 0x6540cb82570c76 0x7840ef81d51272 0x20c09781330d46) (w 0x138c050401b879e 0x169c0df85228143 0x153426485a90bf2 0x1b7c05085b90bd6)))))))) (q (q (q (q (q (q (q (w 0x24e40cb863b0116 0x4cc0f081df03aa 0x13435183cf025e 0xf3c1f7801b079e) (w 0x38a00dc3cf0c0e 0xc443e440838106 0x34383805a8143 0x20e00d83710106)) (q (w 0x7120cbc05b01c5 0x1cfc0a38005004e 0x1de442f813903aa 0x28409781330106) (w 0x6c23983cf074a 0x22c1f2823c8107 0xf3c04186a303aa 0x2863c3898c8107))) (q (q (w 0x145414a810b0b15 0x2182085c58309de 0x65414a889701be 0x20c20582790d66) (w 0x35429140df8036 0x1acc06f823b0946 0x6c041840b04f2 0x4be207834a81bf)) (q (w 0x37c278890910c1 0x102c0ca827908e6 0x11cc085801b0106 0x20c205828504f2) (w 0xd5c026401b8036 0x37e44980e28107 0x1e7a085c3dd01c5 0xd41c941338f52)))) (q (q (q (w 0x14409cc1e90622 0x3c41928009028f 0x65649a85fb0036 0x65428b81390209) (w 0x3c42fd801b00a2 0x2a0cac009126a 0x1020dfc247049a 0x4141888139006a)) (q (w 0x3b407881e90a2e 0x10649a85fb0036 0xfc400581630199 0xa8c22a821f050e) (w 0x1041928147037e 0x3c40f485fb0036 0x2e0ca80ed126a 0x12aa020c0bb0cb1))) (q (q (w 0x150c28f41398742 0x58e1ec817e828f 0x11dc2ee828d0116 0x6fe1ec8654832b) (w 0x5fa082c1050a2d 0x3d40ca41c5801a 0x58a0cac28b0bf6 0x13bc27f8a1d0892)) (q (w 0x58e14585fb032a 0xa34045847b028d 0x10a400581630516 0xc9a0a3c9350bf6) (w 0xf6181803d0646 0x6560878099086d 0x25c21b41df8766 0x15ac3a084ec812f))))) (q (q (q (q (w 0x17ec1ac8551051e 0x142c1d58571014e 0x17ec1a841e1886e 0x1342fd84e2843f) (w 0xf24099424d83c2 0x9342c04133840a 0x95e2718580849b 0x934143c2e90ca5)) (q (w 0x87e2ba821f0afa 0x1baa126c60f1275 0x12942b842cf87ae 0xf5c2be43238bf6) (w 0xc8e3328322864f 0xd2e4f5833d1419 0x231c3b3821d0871 0x7560eb81d5043b))) (q (q (w 0x38a1c9c46d0b91 0x72c0a943a587a6 0xfbe1ea80e28767 0x422205c3db01c5) (w 0xc2220ac23b067a 0xa3409d41118222 0x10c61eb81988277 0x1692239c3e301c5)) (q (w 0xd1c17f44a58202 0x26c05f80210052 0xb6e16d859e8a7f 0x4dc07883610c05) (w 0x1241b8808b0e6e 0xc0436b805303ea 0x49c1e240498e5e 0xc3402485438246)))) (q (q (q (w 0xb5c39780211006 0xcbc04d81cd0dae 0xa2c37740498a7e 0x3a41b389ad0802) (w 0x12342958659092a 0x29c0298021001e 0x24ec006809b0626 0x9742aa86f905fe)) (q (w 0x14fc1978049039a 0x1aa412680e28043 0xcbc40180210fd6 0x14fc0e6825d001a) (w 0x602010c3470092 0x156c3af40498d96 0x28040d182ac849b 0xab626980e28347))) (q (q (w 0x38a17fc8fd1439 0xe942ee432f8482 0xc5224ac5db06cf 0xcb4190808f0e9e) (w 0xe403182b108ea 0x2202047c0e901ca 0xac604585a707c6 0xc562d680b71305)) (q (w 0xa9c04585a706b9 0x16141d784f70556 0x144405b84a68643 0x1ddc010869a894f) (w 0xa2c14683208a7f 0xbac3e183b08643 0xa9c152828f09ee 0x16e22a8c3dd075e)))))) (q (q (q (q (q (w 0x1cc1e388f30ef2 0xbc417583b10602 0x16641d782a7054a 0x121a039c3dd0642) (w 0x1cc27b81810436 0x15440e081db0972 0x8842884073875e 0xbae04582a7054a)) (q (w 0x16b2039c5ab00e6 0xc8621782f18a7e 0x129a1d8c53f0629 0x1cc17880730642) (w 0xf240ea885e80e7 0xa040e0875a85e3 0xbc42dc83c78476 0x1cc2d9828d0b32))) (q (q (w 0xbc6146859880e7 0x1ce2d780730202 0x16121d8c3210761 0x112437843dd851e) (w 0x882154c2a90556 0xec42d582a7054a 0x1ce28880730aae 0x166428883a709e5)) (q (w 0x886147828d0b0a 0x16121d8c6b70669 0xe5409742a98552 0xe560128556825f) (w 0x10b415582a50442 0x92110c0730b62 0x155a012c2ab054a 0x8ec17844878c2e)))) (q (q (q (w 0x129e11081ab0b72 0xa9411d86390b71 0x1cc2d8842d0556 0x129c1f082f10462) (w 0xe5411080730b62 0x16c421682ab054a 0xa3c27b422180e6 0x16c4216840b05e3)) (q (w 0x121c11085b300e6 0x10b411085b307b6 0xaac15280730b62 0x88624b85b880e7) (w 0x1442012c0250b61 0x16b42178395862a 0x16ac19084d28817 0x14fc012432185d6))) (q (q (w 0x16ac2888321062a 0xa3c012c55705d6 0x88602d822085d7 0x1cc2da83ef0b61) (w 0x16c415582a50442 0x88617580730b6a 0xaae012844907b9 0x81414781df0815)) (q (w 0x88415582f1004a 0xe942d942ab804a 0xaa617582a885e3 0xa3c10281df0729) (w 0xbc401282210552 0x9603985b50556 0xa9429f86090b55 0x16c403985b5054e))))) (q (q (q (q (w 0x9421785ad085a 0x81414781de804b 0x15bc01285ae80e7 0x88618883f2804b) (w 0x1e5c2aa839d0721 0x2812152c757058a 0x3ec15040f981f2 0xaa61a38334854f)) (q (w 0xb5c11a870d06e1 0x1124006808b0ff6 0x259c15342ab80a6 0xc64297862b12f2) (w 0x16c224833508ee 0x452175c4490a1a 0x14c40c807d0516 0xc562eb888a85e3))) (q (q (w 0xc8632180650bc9 0xbc203ec11500f9 0x2064320862b005e 0xaa4147808b0d72) (w 0x1bcc2a182eb00a6 0xbe00682eb0552 0x14d2154c6f30a85 0x56a175c48d0cae)) (q (w 0xa2c3da8115138a 0xc6402988b300a2 0x56e40c828f0172 0x22c0ad87b306e1) (w 0xb5c1758319051e 0x56e017800d0552 0x25e423b8345054d 0x14bc05c82a78a1a)))) (q (q (q (w 0x56c224805b133a 0x110c190415b805e 0x45403d82cd11a2 0x14440c805305e2) (w 0x2142028c0ef1056 0x56c05d80050692 0xc44028407b805e 0x206405d801d00fa)) (q (w 0xa436b828f0116 0x56c0068053005e 0x14208ac2850516 0xf341e480518516) (w 0xa436b80bb003a 0xbc147808b00a6 0x9da154c15b001a 0xc44258805102ea))) (q (q (w 0xa2c08a807d08ae 0x206405d801d000a 0xa436b828f0116 0x3403d8053005e) (w 0x267200ec2a902b6 0x2ec00e805b054e 0x76224802f02b6 0x2cc23c80d101c9)) (q (w 0x62c13e81d108fa 0x3cc031843f0502 0x24dc28a8501134e 0xf24146870d132e) (w 0x5ec0b783c306e2 0xdc029850d0556 0x2674006801d05ba 0x13bc2c6852d00b6))))))) (q (q (q (q (q (q (w 0x2022014c0250892 0x1f7c324835102f2 0x81c108882b0c7e 0xa3c13b81470116) (w 0xa2c43883c908aa 0xa40be80dd0786 0x14c00e800905ba 0x19240d8401d801a)) (q (w 0xbe14585a48053 0x132028c2d706d9 0x1ee15782bf09d2 0x81426d812f03f9) (w 0x8b40f781370302 0x126203ec4230456 0x1a6c02640f38342 0x38a08ac0a7016e))) (q (q (w 0x10ac1bf412f93b2 0x9c16280ae82b7 0x37424e40278f2e 0x12dc14a40dd81b6) (w 0x26044fd416f8b4a 0xdd42e941fd8a3e 0xa3443485a48423 0x7dc4cb84ff0a3e)) (q (w 0x9f62be80db0b26 0x27c2fa81810d61 0x164c04e80cf0d66 0x22c2be80db096e) (w 0xb5c26283c4854f 0x265c06784830c16 0x15f406d859303ee 0x36c4cb817f06e2)))) (q (q (q (w 0x25c10842a98afa 0xaa42be851f019e 0x147c07a85dc812f 0x25e04b82a989fe) (w 0x174c3cc86491439 0x33c07280b71422 0x13fc06d85930a3e 0xaae04b857d0552)) (q (w 0x3940b7822304d5 0x27c0c084b70b26 0xaac153827d0afa 0x147c06d809d019e) (w 0xb7a04bc2a9012e 0x77c1b682050f1a 0x15f421784290ba6 0x15f204ec0970012))) (q (q (w 0x2744f440db8852 0x174c3c6855e813b 0x85c102857d085e 0x1406d8249063a) (w 0x2744f480970012 0x17f42b185dc813b 0x65c27085fd047e 0x103c1cf849b0c16)) (q (w 0x10dc05c809903fe 0x1d0204cc31d013a 0x36e2c984ff0552 0x2642e9851f016e) (w 0x114c13b40998afa 0x92410b853d077a 0xc741a68099000a 0xed20b7c009012e))))) (q (q (q (q (w 0x9dc0b2828f08d2 0x3dc0ff845306ca 0x92410b816f0bea 0x141a682d50132) (w 0x26618e80970012 0x5be1f482e50531 0x88e4cb809d01c5 0xd5a13ec2b30ded)) (q (w 0x2362153c51f0c92 0xba155c51f0c92 0xd5c017c51f0202 0x147c30680530bba) (w 0xb1636082fc857f 0xbc1b085c706ad 0x266a017c51f0bba 0x2dc04e832b0f76))) (q (q (w 0x9742e9857d0a3e 0xba166c09905ae 0x15f42e982cd055e 0xbe2be85d3057e) (w 0xc642e982a906ad 0xd1c30642bf8a3e 0x17ba15fc2bf00a6 0xafc2be42cd87da)) (q (w 0xb7e3608870857f 0x8420fec82503f9 0x1c0c0cf85df0a7e 0x27428f82a9104a) (w 0x15f404c8097057e 0x84605c8334813b 0xb32175c28f0139 0x1c0c04e85f5005e)))) (q (q (q (w 0xbe04c8097057e 0x14175872b0599 0x1c0c2fa809904ba 0xbe01782bf012e) (w 0x15f401782a9054d 0x25e2e9828f0116 0xc6419a82a91315 0xa3c28f808b012e)) (q (w 0x88c04bc02f0b8a 0x5bc20840998132 0x173c05580fb0afa 0x174c28f85c509c2) (w 0x25c06d409d8bba 0xa62055c5d3016e 0xcaa06dc0e905ce 0x3ee05b829905c6))) (q (q (w 0x2ae2be80ab0a3d 0x84427081fd0af9 0x25e04b80ab0632 0x2055c0b902b9) (w 0x9423f4001804a 0x7f6012848082df 0x22ba111c0250fc5 0x940a542bf804a)) (q (w 0x2ce01280b28297 0x232166c0250e41 0x9400b408d804a 0x6e601281b8802f) (w 0x23a01ec0250079 0x132c0894025804a 0x147c15481ce811f 0xd3405382d90b8a)))))) (q (q (q (q (q (w 0x102406e8437093a 0x127204bc097039a 0xa3c01540dd80da 0x41619281048057) (w 0x1092058c42f0161 0x107c4a5411387b6 0xb8e2148520851f 0xbba14fc3d5053d)) (q (w 0x108420a42e787ae 0xbbe074851685d7 0xd52178c53f0021 0x38a190c05300ce) (w 0x1b42e6432588de 0x15d418484b280db 0xbcc28b43478afa 0x3407942f38116))) (q (q (w 0x173403380f086ab 0xe56449855286ff 0x1b4045837103ea 0x14fc16c836d1276) (w 0x21f40d18102873f 0x40e44980670642 0x68e25983090af9 0xc2c40182c907e9)) (q (w 0x22c31b81c10206 0xb642e6805300da 0x40c15a82248207 0xe7c004831f00da) (w 0xa84177410385b2 0x12ac4e480190682 0xdfc02982c90596 0x173400180bf009a)))) (q (q (q (w 0xb641cf8009063e 0x147c18484ae8007 0x2fc36081a2817f 0xc401822505e6) (w 0x19c036828b022e 0xc7c026837f0b9a 0x40c16c839f0012 0x4f439188028007)) (q (w 0x145c158851b017e 0x95a05fc08b0a16 0x200c16f82c9087a 0x9bc12680bf009a) (w 0x11c22f81f506ca 0x2418f834d0006 0x1734033837f073e 0xd1a081c2d900da))) (q (q (w 0x2fc026810305be 0x117c0fa8365049a 0xc7c1a68003008e 0x19c1bf839f0012) (w 0x40e16c806d0b9a 0x2fc08182df0ae9 0x7d422f8365049a 0x1341a6831f0006)) (q (w 0x19c023837f073e 0x1b416c80090b9a 0x77c3af40038096 0x254407140099276) (w 0x12e4a88520808f 0x19e04582351125 0x1b607482e50655 0x8ec18b83fb0455))))) (q (q (q (q (w 0x40e33880e2817f 0x27720d1c6e101c5 0x74c2d24225852e 0x95e3fe84aa83a7) (w 0x52137c3e51439 0x147a00ac30f03d2 0x40428642cb894a 0x21d434342d98b06)) (q (w 0x19418180a285cb 0x5ee0bd890a85df 0x3a20f3c1e71241 0x72c00b406380c6) (w 0x10605c804085e7 0x662184c93d0a19 0x19b407143178852 0x59c0b482cc8643))) (q (q (w 0x8ba0b3c26b04da 0x1eda0b4c9db101e 0x3d444f426b840a 0x572136c4a11062) (w 0x17ec05c801b02c6 0xb1c042415d820a 0xcc409680c3009e 0x58c0e68757066a)) (q (w 0xa8c08285fb0036 0x9b40ae80ed03ba 0x7b2027c105030e 0x147428f85130796) (w 0x22c2d383d907ca 0x146a042c1dd051a 0xe2c24d82af053e 0x148c2fd866d0332)))) (q (q (q (w 0x77404282a304a2 0xa2c184828d0116 0x4140c3826d01da 0x147a042c04f0a2e) (w 0x9b402780850036 0x13e08285fb030e 0x176a019c0330121 0xcc136408589fa)) (q (w 0x13c14d80ed020a 0x27c2019c04f0512 0xcc12380ed03d2 0x3b44f8404f820a) (w 0x2460828033048e 0x794220891501c5 0xcc12380f502c6 0x13c15483d9020a))) (q (q (w 0x30e04881d90116 0x58c0f284410a4d 0x22c1ec8105048e 0x13c15480330186) (w 0xc82061c09103b2 0xc5c02a412d87b2 0xf6408285fb025a 0x76404580c30a1a)) (q (w 0x13c15480330122 0x7fc10a80cc8123 0x30e0f281cd006a 0xcc123804f02c6) (w 0x30a027c0ed020a 0x3b4048804f08f6 0xa2c0828033048e 0xb642c5403381e2))))))))) (q (q (q (q (q (q (q (q (w 0xce0198934809f 0x22a048c06b0115 0x81c13b40c38056 0x3c61578336819b) (w 0x38a082c3d905e5 0x734051412d8e3a 0x13f4146808b00ca 0x231c2e185f50606)) (q (w 0x1c744e582510a7e 0x15ec232842913c6 0x224c50e415d8a3a 0x340ae80e282c7) (w 0x277a0b1c16302bb 0x5760ae81630a7e 0xdbc0ae828b03bd 0x61e05d871482c7))) (q (q (w 0x1b62051c0650145 0x57424d41d98a7e 0x2dc4fb415d82c6 0x164428e815d0ba2) (w 0x4c117415d8af6 0x576145815c8027 0xcdc18c82c1001d 0x8ba007c003066a)) (q (w 0x77c28e81f70152 0x278c09e828b0b22 0x15ec29f836f0bda 0xa34045815d09be) (w 0xa2c02d412d825a 0x4b421d86a882c7 0x17d2096c28d02c6 0x13f43d7854f0876)))) (q (q (q (w 0x77609685c302ba 0xa34045812d0b29 0x28c28e416382c6 0x9040e685f50606) (w 0xa2c2c881630852 0x170c2bd84fd03ba 0xa34045812d0e0a 0x12611f80488147)) (q (w 0x28c2fc83450541 0x4b627e815d09be 0x22a0a7c14f122d 0xe4c2cd415d8282) (w 0x167c060850e82c7 0x134318846c8183 0x1b6036829883bb 0x38a0f2c87f069d))) (q (q (w 0x10c07141ed80fa 0x2fe05f832883ff 0x85623a82a10b79 0x8542e0806d0bb1) (w 0x28e05185da842b 0x222421c83d71265 0x4fc0b7848a847f 0x5b6232816c827f)) (q (w 0x2dc2c480db0b0d 0x2dc06d821882df 0x15e206dc1f7009a 0x2dc05f42198fce) (w 0x90623d80e2817f 0x42428f42478d1e 0x17e2128c50f05f2 0x15ea136c5f307b6))))) (q (q (q (q (w 0x1b4405b828987b6 0x4640d8429b9376 0xf542bc41b18236 0x2dc0f6429f8afa) (w 0xb0634a80e28553 0x15c2163c3e10af1 0xb3605b821f843e 0xb661a884e30b91)) (q (w 0x15342f980250b91 0xe0a012c215067a 0x7f424f4215860a 0xdcc222431786d2) (w 0x162c0b780108653 0x2dc3d2801082df 0xf1c2b54341814e 0xf5c1c743458b2e))) (q (q (w 0xdce29f858886d3 0xdfe084833d05e1 0xbca1c5c0b705e1 0x14fc31942f38ff6) (w 0x1be03780dc8727 0x376008807d05d5 0x41e26481070a05 0xe7e13d83c709d9)) (q (w 0x7041a28107052e 0x6d214bc3c90d46 0xe1414b41b58892 0x161c1a8858a852f) (w 0x1aca1c2c2970b26 0x10c42be88250c52 0xa5e1c28297083a 0x7dc224886909e9)))) (q (q (q (w 0xa5e1c282970ae2 0x1454166816f03d9 0xe1c008866b0ad6 0xbca0b7c597052e) (w 0x7b61eb852d0b1a 0x22c03985890531 0x5bc2c9830303da 0x1b2039c2970b16)) (q (w 0xa5c099416f867a 0xbce06a850283db 0xb340b7858106ea 0x8140ef80110c66) (w 0xda2039c073052e 0x15d4334834100fa 0x17840f685dd0cf2 0x372039c29700e6))) (q (q (w 0x15c40bc81df0682 0x17242de81330b8a 0x1ce14b820500e6 0x15ac29f80bf0021) (w 0x223c00840dd86e6 0x2dc1a9850282df 0xa5e29f81ed8022 0xd4e2cb85810bc2)) (q (w 0x14fc1b9c4e30021 0x19a429f816e870b 0xd4c1c2858b0aea 0x27c381416f80e6) (w 0x8d43b28123063a 0xc0b7820508be 0x160a039c07305ae 0x27e1b1859b036a)))))) (q (q (q (q (q (w 0xf241e181b30d45 0x27e039809f0116 0xa9419a83190a61 0xb74060837306fa) (w 0x1cc2cf85a9013e 0xcf4166806c813f 0x27c1c380110842 0x1cc2cd859f0b52)) (q (w 0x24dc0bf856c80db 0x166c03685a507ae 0xb6c008409f80e6 0x1fc04f820503be) (w 0x1b6039859f00da 0x1cc2cf83850b51 0xc9c2b8406d80da 0x8ec03e838e80e7))) (q (q (w 0xad418682f680fb 0x1b649a806c80ff 0x162c15087a10b11 0xc0c44e409f84ba) (w 0x161c2cb858b0b26 0x27ac1a580da82df 0x1e8400885f70ad2 0x27e036825d013e)) (q (w 0x27c36c819902dd 0x17f204fc06d083a 0x27a06dc4e305b2 0xc1402c409f926a) (w 0x3420e838e80b3 0x2e451b416f80da 0x514090803f014e 0x7b42c080030df2)))) (q (q (q (w 0x17842fc85810b4e 0x27c0b7825d0b2e 0x119406e403f80da 0x2e601f809f02de) (w 0x19a206ec27b09d9 0xfc29f801109c6 0x223c2bd4121813e 0x2fc06e8294828b)) (q (w 0x2fe29f8011067a 0x48405f888f0ae9 0x2e429f801108ca 0xfe04f803f02de) (w 0x2e62fc83d30bf9 0x237201fc935007d 0xcf41ab830100f6 0x27c29f801105b6))) (q (q (w 0xfc2b6859f0b52 0x18041c7403f926a 0x1b45068581129e 0xda424d8632813f) (w 0xfc2e4809f0bfa 0x165a04fc06d129e 0x178404f8581052e 0x2fe0e08016813f)) (q (w 0x12d206ec0a7086d 0x23cc02c81c106f2 0x7a02cc5730b0e 0x15aa090c2b9086a) (w 0xaa4008405980b2 0x15ac28a895b00b2 0xfc04f806d0ae6 0x5be211838e80b3))))) (q (q (q (q (w 0x60421b81ef0ac9 0x126c0ee416f82de 0x1f20d9c03f013e 0x6cc4aa807d816e) (w 0x27c24d86330022 0x13d20d9c06d007e 0x8ec05b83a702da 0x4419e81b30ad2)) (q (w 0x1b401f80590936 0x10dc0084059813e 0x27ac33c838e82db 0x16603680591342) (w 0x784211823b02dd 0x18cc03e832282df 0x27c01f816f0022 0x16603680590db2))) (q (q (w 0x42a03ec407009d 0x26ac08686330896 0x1b402c8033009e 0x42e06a89b680b3) (w 0x436319842303c1 0x7e15a830b003d 0xe1402c416f80b2 0x268424a41b3813e)) (q (w 0x434036816f0366 0x1f20b7c03f013e 0x26ac31d802b0d5a 0x40422583670202) (w 0x4340b7804f1356 0xfc036809f00b2 0x13e040812e807f 0x13a02cc261045d)))) (q (q (q (w 0x13e01f806d0cee 0xfc2d4859f070a 0x19dc036835a80fb 0xac1654081807e) (w 0x18ec04085a707a6 0x168c2cf804f00fa 0x392015c06d007e 0x16dc202403f81ba)) (q (w 0x42c276404f8af6 0x1b7c0b2856b0892 0x152203ec02b06e2 0x1f4006808188de) (w 0xac040407d8056 0xf1c2cb4081801a 0xe7c112407d80fa 0x7040ed810701c6))) (q (q (w 0xdc40c7846f0eb6 0x20403e84490056 0xdc416b865080fb 0x38a040c07d0056) (w 0x11bc040800d130e 0x101c2fc409f8056 0x406015846f04da 0x41e006802b0649)) (q (w 0x3a085c2890af1 0x514008822b014e 0x3e085823b03ee 0x1a9c1ed86930d65) (w 0x41c085800f07b6 0x27c080802b08de 0x13e2007c07d0102 0xd442c3407d81aa))))))) (q (q (q (q (q (q (w 0x12d2040c00f0b26 0xb5c306806b0222 0xdc42c98081046a 0x21c2035c02b001e) (w 0x1aa037c02f00de 0x1ae015846f0332 0x11bc03581990b15 0xc6413e406b8056)) (q (w 0x1864008805f12be 0x1bc1ea810905d6 0x118c237829f0476 0x182c00189a30c22) (w 0x3c015806b1322 0x1ae241855280bf 0xac237800f00be 0x17e1ba8010801f))) (q (q (w 0x13c2037c2fb0dbd 0x1bc0c7408181aa 0x44a037c02b06e2 0xac2d185a1126e) (w 0x11bc160800f00de 0x3e015800f126e 0x38a037c3570021 0x1a9a04fc02b12da)) (q (w 0x27c17980e3083e 0x18c000409f8056 0xebc028844d0b0e 0x34c06881df06de) (w 0x33c21b80a709de 0x138c2c540018a5a 0xac00080110b2e 0x5b2000c09f001e)))) (q (q (q (w 0x1cb2031c0a7016e 0x202c1c140d18946 0x35412f80d081a7 0x492000c09f0002) (w 0x55a04fc2171022 0x10dc00882cd0616 0xb3407240d1814e 0x4170803f0022)) (q (w 0xeac02f4101801e 0x15d202fc5810b92 0x4407280b709c6 0x4080805f007e) (w 0xd144c74001801e 0xfe000802b130e 0xf2416b87a91005 0x268c136867300bf))) (q (q (w 0x8ec16381788203 0x4260e687b4820f 0x2634083839f0529 0xac000803f0202) (w 0x4414d848e807f 0x119408581df0476 0x19c2ae818506de 0xfc001805f06de)) (q (w 0x3c01580010202 0x442718990807f 0x40401f860b0756 0x6007802b0002) (w 0x39201fc0810b05 0x3c011803f01a2 0xd442d2403f8002 0x42cf859b007e))))) (q (q (q (q (w 0xfc0118870807f 0x42007c001001e 0x29c21b8023859a 0x3c4d7835a807f) (w 0x6015800113c2 0x3e19e803d0865 0x42000c9350001 0x6c400b403d8bd2)) (q (w 0x2060e8828080cf 0x202068c1590b0d 0x16c2f84081846e 0x41e30a80e28203) (w 0x285a01ec05b0079 0x18ba085c1cd05d2 0x1cfc125885f079e 0xe6c30988c703aa))) (q (q (w 0x16c148817f024b 0x24071412f8002 0x16c097800986e2 0xc4c1fe412f8002) (w 0x5161d082b90662 0xbd443b83cd02f5 0x10f41c881410832 0x97414883a10572)) (q (w 0x16720a0c0010f46 0xffc200840f0626 0x50401e415986ca 0x402d80090002) (w 0xf600081390013 0x5060f0875f032d 0x4660a68119027d 0x12ca09fc3591439)))) (q (q (q (w 0x202c182839b0f5a 0x4fa0a6c5710602 0x269c0bf416d8682 0x4fc0b6c06302da) (w 0x5ee09689a082df 0x5b40b7882301c9 0x35c08c822e82db 0x46621481f7112e)) (q (w 0x5be0b685010afd 0x15d40b7814d06c1 0x5360b6821f02da 0x171c14c416d8716) (w 0x14fc0a6416f81d2 0x1ee03d816e830b 0x9120b7c4770a4d 0x53c0a5820f0926))) (q (q (w 0x35c0b5854d100a 0xcf419f81f7112e 0x4b403d80110b12 0x3a4072805310e2) (w 0x5b40c2814d0526 0x65c0b7828d0116 0x6642b5414f8852 0x53429f8011084e)) (q (w 0x2844276414f829e 0x13ac39a416d8ad6 0x534146816d00a6 0xe1427584c882db) (w 0x5341ab805300ae 0xa34045801102da 0x176c09a835c82df 0x21c416a849f1342)))))) (q (q (q (q (q (w 0x14c030860d0446 0x22c29d835706ea 0x5b40a6837b051a 0x162c0b78011029e) (w 0x211a09ac18502de 0x5ac0ce83b503fa 0x28e16a80d70146 0x21c405184eb0969)) (q (w 0xe403080570c1a 0x2dc07480e500a6 0x16c0b6814d06f6 0x53c09a828d0116) (w 0x169a051c14d05e2 0xdcc2c040d7851a 0x35c096406f80de 0x1bc02988710146))) (q (q (w 0x28c14686ac80df 0x1bc2ba82df00de 0x8ba037c53f0022 0x7dc1ab81358352) (w 0x11941f28571016e 0x36606c8118829b 0x1bc051814d1439 0x162407d41198022)) (q (w 0x119408c85870ad6 0x3ee008806f0146 0x36208cc26f0ae1 0x119405b81f70026) (w 0x464352835706ea 0x9bc2c340138022 0x28c1bd80fb0026 0x2164135401380de)))) (q (q (q (w 0x22c3828205073a 0x1e9206cc2ff051a 0x4d407440fb814e 0x3ec2b881f708ca) (w 0x1bc04580d90026 0x9bc2c3828d0146 0x2382009c0a300de 0x49c244806f84fe)) (q (w 0x1aa41ec8235005e 0x28c14680030116 0x4c21d80a305fe 0x11a411a86a881b3) (w 0xbfc05180d9051a 0x4e009843b0146 0x4c2fd80330651 0x662051c6a9001a))) (q (q (w 0xc242c540d9885e 0xcc22280d901f7 0x1a424441198bf6 0xbc2ee849d095a) (w 0x4c001811907b2 0x1112017c0a30116 0x1a62fd803301b2 0xa3401740a38026)) (q (w 0xbc47e80a2805f 0xbe50e801301f6 0x28e2d384fd0d59 0xbc0098069119a) (w 0x16f407a84f4805f 0x1a404583e5005e 0x4c07d828d0026 0x1a6225817a805f))))) (q (q (q (q (w 0x1114042842f0a41 0x17ec034808b0066 0xb4449340d98026 0xabc28483890d2e) (w 0x85c189832d103e 0x8bc11681ef0462 0x3b422e8525026e 0x11142fd80b7085e)) (q (w 0x36400982050066 0x4a017c28d005e 0x176a009c02f01f6 0x24ec0cc402f825a) (w 0x4c089857881b3 0x44e017806905c6 0x4f40e088b10459 0xc6c1014119849e))) (q (q (w 0x18d43af81930806 0x4c1b780c70a42 0x22c089802f00d2 0xcc2ff40c7851a) (w 0xa3430882ac8227 0x47c18b412d8026 0x4c30880d8823f 0x4de0f085fe826b)) (q (w 0x184409681350026 0x1932096c013051a 0xebc1b680e900ca 0x4427182f2826b) (w 0x354067805b026a 0x18c0b4844900c6 0x18a09ac44904ca 0x4d4072812d0892)))) (q (q (q (w 0x4c146808b018e 0x7841b94063825a 0x16c03185750b02 0x44a031c12d0892) (w 0x1641b541138026 0x111405b80e1027a 0x62c15f40598066 0x4d622386a681c3)) (q (w 0x2dc009828d0116 0x18c2fd8033088a 0x13d2096c12d04ca 0x3ac029806510e2) (w 0xcc22280b701ea 0xa34045812d0bf6 0x18fa07ac0c700c6 0x3d4075805310e2))) (q (q (w 0x2dc096828d0116 0x18c01984450bf6 0x4c1564063818e 0x148421d8634818f) (w 0x4c017828d0116 0xdc437d40f580c6 0x4c07a828d00c6 0x31c38486e0825b)) (q (w 0x4c05380b70022 0x7a41f840c78116 0x21c420d83b71032 0x3a402981df06da) (w 0x10ec012414d819e 0x14c008801310e2 0x134c045814d01d2 0xa3409680c70026)))))))) (q (q (q (q (q (q (q (w 0xec2012c06301ea 0x94072412d839a 0x362012c28d018e 0x31e045857907c6) (w 0x22c2bc83e3026d 0x4c1468025018e 0x16ea03ec07d004b 0x39c00884bf00a6)) (q (w 0x3942de80b70ac2 0x1f4146808b1406 0x44c012c0250aea 0x12b400a86e080fb) (w 0x3d4146808b00fa 0x1f60098063004a 0x544151827902cd 0x2c4116811f0462))) (q (q (w 0x17042df888b03d2 0xb2417e40c79032 0x366260830f120a 0xddc09480e102cd) (w 0x7c40a8815b0296 0x8bc116811f023a 0x31c06c813d0162 0x14c032806100ba)) (q (w 0x2dc3af80ed01d6 0x2c62fd8033088a 0x5ac02c87ed0231 0x3b4017828d0116) (w 0xcc22280b70ebe 0x22a063c5d90bf6 0x1d7c2fd828d00b2 0x9403e85d90066)))) (q (q (q (w 0x15c05840598026 0xf8c0b480eb03ee 0xebc02c828d0116 0x2dc03e85d9018e) (w 0x9401984450bf6 0xfa012c0630026 0x4d40f0403f80be 0x208a02cc08b0026)) (q (w 0xd9435384ed03f2 0x4c02c80110df6 0x33c02840598116 0xfc02f805880a3) (w 0xfe22480d504ca 0x1124011844901b9 0xa3401f80e500be 0x2c031802500d2))) (q (q (w 0x834046402380c6 0x4f4030822f045a 0x4c08340258072 0xf8c50e40398046) (w 0x8c009858f0072 0x2dc38480108073 0xfe05380230ad6 0x3443fd80f105cd)) (q (w 0x2dc008803f0b0e 0x22c2c9858b014e 0xfe011856b051a 0x8d202cc3710469) (w 0x940744061899e 0x22c02c802581ca 0xd642c340638b1e 0x22c30a803f00c6))))) (q (q (q (q (w 0x4c011856b051a 0x4405b8024807f 0xfc1b7800d03be 0x18542c7828d0116) (w 0xe4011856b0026 0x22c09e8060807f 0xa3c2c34061851a 0x162c184803e80fb)) (q (w 0x144096403f8046 0x162c2b580b70022 0x4c14680590046 0x4c30a828d00c6) (w 0x63a028c0230ad6 0x10dc02d8371051a 0x4c05380b70022 0x8c01f80390ad6))) (q (q (w 0x8c0288587027e 0x12d400a807c80a3 0xcc22280ff016e 0x15ac009858f00a2) (w 0xe402d85970b16 0x22a00ac03f0046 0x18542c7828d004a 0x340ef8011016e)) (q (w 0x4c00a836f0072 0x162c18480230ad6 0xeac1b940118046 0x16c008852308f6) (w 0xbc2009c0110a2e 0x147a00ac4d3085e 0x38c02f8011037e 0xba011c013002a)))) (q (q (q (w 0x54071802301ae 0xf8c32a40138026 0xf2409d40158a36 0xe621382f08047) (w 0x4e00880130a15 0x91a011c01b0045 0xfe21480130022 0x40a028c3190421)) (q (w 0x4c008847b0852 0x25340db83fe80b3 0x10a44b1802306ca 0x143423d81f700b2) (w 0x1482011c011007e 0xbc32a8429001a 0x40a011c0110046 0xcbc286402f8cda))) (q (q (w 0xd44289403f8086 0x145c00880438a3e 0xa741fc40598022 0x441e4875b0f8e) (w 0x10c28b406380b2 0x444a8803e8087 0x4c011806300b2 0x64a009c0110a16)) (q (w 0xab2011c403057a 0x26ec071403f80b6 0x18e09380ac80b3 0x22a03ec1a10291) (w 0x684038408d82e2 0x2b60eb808a80e3 0x22a058c1a10521 0x6f404540c78376)))))) (q (q (q (q (q (w 0x3560d0861081a3 0x1a7206bc1a10d51 0x68434540d98342 0x3960d0878481c3) (w 0x1a62075c1a10d2d 0x123c04540ed8342 0x3d6429808a81e3 0x22a07fc1a10f81)) (q (w 0x1fbc04541039086 0x44e0d082b0820f 0x28a08cc19b0115 0x49404540a38342) (w 0xce01984448117 0xf54019842f0481 0x476008851b0a3e 0xf54019842f00c1))) (q (q (w 0x146c291851f072e 0x144a030c0130022 0x14142178061001e 0x146c291851f0066) (w 0x4c0088517023a 0x3c0058012801f 0x4400a80e2801f 0x16c0098033085e)) (q (w 0x10bc02c400f801e 0x3c03480130066 0x201a007c0110a1a 0x4c008800f028e) (w 0x3c0518046801f 0x4c019842f0022 0x17ec009400f943a 0xe642b5400f801e)))) (q (q (q (w 0x139a008c29f0af2 0xcf4019843f04f6 0x1434269851f02be 0x143c28d85230a2e) (w 0x4e007800105f2 0xf1c28789a90a2d 0x429180130a1e 0x3c1604015801e)) (q (w 0xce269801500b6 0xb5c43880c70789 0xfc00a404786e2 0x186007800880b3) (w 0x147a023c0470c15 0x13ea034c51b07aa 0x116a051c98f074e 0x5405180c78462))) (q (q (w 0x263c1d384fe8147 0x11c05183d5018e 0xcc00a805900d2 0x134c00a805b01e6) (w 0x11e16f804c8067 0x29c05b84370099 0x1a63cd804c80b3 0x5401982e10355)) (q (w 0x23604680f08147 0x3c28689b5025d 0x9e420c83f6818f 0x1d6c13480ad1272) (w 0xdc40fb86df02ca 0x28c00a805b018e 0x5401982870066 0x16c05181a28067))))) (q (q (q (q (w 0x5601984d3002a 0xce007806d0a19 0x148c28b833d04a1 0x19b40198449009a) (w 0x14fc007801500da 0x1b401740a3802a 0xcc224800f002a 0x3c49a80150146)) (q (w 0xce1e38522805f 0x143a051c4c709cd 0x54036800b0066 0x201a005c02f001e) (w 0x2c00a800f00da 0xcac15780ea8017 0x2a444d84d4805f 0x7dc214800b0456))) (q (q (w 0x1f7a036c00f0b06 0x40c41a806d0462 0x54005800f01ea 0x13448984f080db) (w 0x10a4005805b02b2 0x3c2c181f7002a 0x3c058850f00da 0x8fc16b82e480db)) (q (w 0x31e1d0873e815b 0x18405680eb9136 0x54058810301ea 0x20c2078c00f0016) (w 0x40c07a80f101d6 0x3c00580150162 0x2c02d814481d7 0x2b2078c365002a)))) (q (q (q (w 0x2c214889b011a 0x18405b80c7002a 0x1b407580f1009a 0x3c00580150162) (w 0x27416783e8811b 0xabc2218253056a 0x2dc04683a302ba 0x3ac078804d00c2)) (q (w 0x3c00580150162 0x236118890280c3 0x186005801500c2 0xb5c088807f095d) (w 0x147c21481990ce2 0x1b400a80610a1a 0x1b612d87de80c3 0xad443880d10721))) (q (q (w 0x16c1b485bd0742 0x2c00a80b10852 0x1842ee800f0b3e 0x464433843880c3) (w 0x2c4030839b0036 0x18600a800b001e 0x186030800f1269 0x2a002c005063d)) (q (w 0x2e030801508ba 0x2c37484290bbd 0x2c374817e802b 0x16941d285a280c3) (w 0x3c015868c813b 0xae0058061002a 0x764026808d111d 0x1a3400a81770056))))))) (q (q (q (q (w 0xe0200ac0610016 0x2c20180230426 0x42864023802a 0x4190402b801e) (w 0x2c04e4061801e 0x27600780010cda 0xf4c11d837f0bb5 0x27407186d90172)) (q (w 0x3c000866d0016 0x428f40138026 0xe92009c013001e 0x21400780010cda) (w 0x428f800b0026 0x3c0008951001e 0x5409c40138016 0x4c005802306de))) (q (q (w 0x3c000850e8027 0x2c3748060802b 0x5417c80a28047 0x56015800f0002) (w 0x8c34880c30c76 0x2c009800f0002 0x18ec06181fe8047 0x5407d80850896)) (q (w 0x180400780010016 0x147200ac0230026 0x3c000800b0096 0x5600a80130c02) (w 0xf42864023807e 0x4c1978023001e 0x282011c01500b6 0x8c00a80130016)))) (q (q (w 0x394083821c8047 0xe6c00d800b04ba 0x8c2618013002a 0x142c005c0150026) (w 0x5600780010027 0x65a008c00b0021 0x8e00a800b053e 0x1d7a015c02104ad)) (q (w 0x2c008802303c2 0x8e2b381568023 0x15d40118091068d 0x4429f804d009e) (w 0x5400881390016 0x8c00b0bf6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136352328269855),(1,1695883),(2,963881381267562611),(3,98967590600839),(4,864793390754938911),(5,1523767),(6,15704481907),(7,1581242),(8,131955288391726),(9,1523742),(10,2031802),(11,2231312664056356490545854004060174),(12,14362542103),(13,16174653495),(14,118205755318287),(15,16175128783),(16,14161666199),(18,2393606614691834101841524385112086),(19,1058472920454586482),(20,72543149739899753377120294),(21,1121514518876905586),(23,571996607402912798446306320406),(25,74962293205132187086880798),(28,1040445325859283059),(29,737845512785097024938428432422),(30,1040437079522000927),(32,968358042658750560),(33,131955220021278),(34,71032730740468381821296654),(35,8670933598766891270175),(36,70726698891498369059069974),(38,1753174),(40,14429659283),(42,136901345615986),(44,62675854024727),(45,16711630971),(47,16175161551),(49,127003392032902),(51,272377034186566954412201467918),(52,963855536099688479),(53,1080992568865374323),(54,16712040629),(55,1058472919917781127),(56,648596970684858415),(57,131955220668470),(58,6789090952341408063631),(60,127006882013353),(61,571990863640075441368765554710),(62,126455112851503),(63,127007486197905),(64,508942495712092192),(65,963800558974787598),(67,128654806835287),(68,7600923333063969464342),(69,9187564043224031346734),(70,16711999545),(71,1121514518809346162),(73,1466517),(75,1080982120619196528),(76,131951261253742),(79,596755410992926355404505563250),(85,118207768846450),(87,1058472919313989746),(89,14351814606019314769930),(90,828746454143238279),(95,3590258876880532227482329226141710),(96,136352327991360),(100,136904970092658),(101,815239503753166984),(102,56826413414912540334506099),(105,72543149780425005882327072),(106,131956831281199),(107,131957099716655),(108,126456253702191),(109,9150666037726714454048),(110,14429339671),(111,1053968764830138415),(112,7674777888648898674735),(113,8188248174),(114,1121528813870399535),(115,17594266632206),(116,17594266599438),(118,7600923284684316868630),(119,12886147105),(121,1080990362594361391),(123,128655411011707),(124,2914878327861612371993),(126,292759816382890001),(127,7084346955458032042031),(128,1121522763535638638),(130,279804674422274725315143262222),(132,132506923491442),(133,16711868530),(134,136347562991730),(135,124259243802738),(137,62679612252190),(138,1040445317067300887),(144,132506655055986),(145,94018043199622),(149,1058457524204880006),(153,132506923622514),(156,16711999602),(160,9187514478883884613686),(163,942113),(169,463901001410535466),(170,136905372303390),(171,129206576603278),(175,4464643552723061112888),(176,1121509569798824014),(177,74961001739423583751225422),(185,124807254859944),(188,1117005970171084857),(191,67077927714871),(192,15704932475),(193,118211392708743),(195,968389382498361479),(198,16711491737),(200,136901278662770),(201,136904365981810),(202,124259243548786),(207,945869731537051763),(213,136905372819534),(220,2494983993135695768517623094181919),(226,128650578870327),(230,14430134386),(231,842216563175317526),(233,131954281152545),(240,14429339702),(241,102816485367922),(242,69520835123296542182850585),(243,1085494517749325969),(245,770172164820566063),(250,129207784562827),(253,360331405596942367),(256,102816350888050),(258,129208120270962),(259,98968060182643),(260,963826950475472910),(266,4464548962835624099857),(268,126457662529590),(269,128655411290235),(272,132506990280849),(275,1035854305728741406),(286,16712081486),(289,4464621008332886638617),(292,842271545871089778),(294,15436767351),(302,15705333875),(305,132506990731409),(307,16712048824),(320,35737886392352),(323,16712081522),(336,6510280736),(339,72543149739887109530312736),(341,8855364958482313109536),(354,62871780463767791505506335),(367,8670902007598802010143),(371,508950743660150798),(372,16712114290),(374,9150620972043559690287),(375,519968972712984417545637593119),(380,136352327213086),(387,1053955575052951699),(394,8486430071507879518223),(399,963881381267652723),(409,1116976274834063392),(412,292764214429425678),(413,508960090113048608),(417,118211661430963),(423,436896997308817433),(424,62128917176352),(426,8855491124145146454063),(427,391843406298734606),(428,355810211233259542),(431,134704335839346),(439,15705358563),(440,15436898419),(444,132506654736529),(448,1121528264315601077),(454,111063224967282),(455,67078129041473),(457,136354945687671),(458,1053968764561678383),(469,14430101618),(473,4169428067157797101610),(483,8892389055965251952672),(488,1121520564580032626),(499,132502694854686),(501,8338770570322331451446),(513,136904365719666),(514,63229301448791),(516,14429511794),(518,136905036890226),(521,1117022462577901683),(523,1121511768487010418),(526,16643973235),(539,14429634674),(556,124257364779122),(557,16711614578),(558,136904970133618),(563,136905372590272),(565,9150666037730405523488),(566,549505682912428097),(568,7600923311622351831078),(569,67078128984111),(574,14315123789751604543522),(578,11031603344631304355874),(582,80273610948638),(584,3837386685927263756335),(589,15503908978),(590,1080944184179867760),(596,508942495175229478),(606,1080967826968477808),(609,136905372786802),(620,896281202939060246),(625,66526963752992),(643,74962256289195867029110840),(644,136353804386393),(656,67078129016879),(661,80273610948662),(666,927821796849270862),(667,16711491698),(668,1080969466973904926),(671,15503909071),(672,4464575984431777832985),(675,98968060395688),(677,83573018345611),(681,128650780237934),(684,7600923311625707454496),(687,8634044613675988369522),(690,680108418677530674),(741,8854869536682698727456),(746,8855365002462174257199),(760,126452025417838),(770,1080969473349263407),(781,74960484874773808474751006),(787,4464621008333423632416),(789,14429659271),(790,391843957598208031),(791,98967590600758),(793,16644751479),(794,16644882551),(799,113256140496911),(800,14430118038),(801,614090802635468642497459511328),(802,74962256117989255153975326),(804,1080977167783157775),(814,16711614633),(815,136353267245134),(816,14362271774),(818,136353803870262),(820,136352327532601),(822,136347428249630),(823,16643973150),(832,3210089283435748392991),(855,1040445877024571527),(865,9150639008432972570679),(867,544983387358937113),(868,4353724365610353369110),(869,806209208243904534),(877,4058747597217511890958),(879,132506923581610),(880,126457662529583),(894,132505044304014),(898,128656685785135),(899,1085496717980688557),(905,14430060691),(909,833230805940977686),(919,129206576603334),(920,16712106153),(921,648548036309671951),(937,129207784562858),(940,114363102478471),(941,16175161520),(943,15436791927),(951,136352327991353),(953,129206710657163),(963,16712081615),(965,14428987415),(974,118211594018951),(978,15503909014),(1005,4169256924873861890073),(1010,117269494144196338226946082),(1016,932325396946477110),(1023,508942495175229454),(1027,129208119345182),(1028,508942495779250208),(1029,1080977166776803382),(1031,126450280030247),(1036,113259361722383),(1038,4169459592354651750414),(1043,98967590625448),(1045,927847080649941007),(1048,98967590600734),(1050,864790096045736000),(1055,72846488431799445993488416),(1077,113253321924623),(1080,15772278926),(1085,1121498023584948377),(1091,136905573703833),(1093,1035941169227751463),(1097,128658296397871),(1105,132505111232685),(1106,1117019159478525991),(1113,129207784399021),(1115,1085466478256726161),(1121,355810761995763743),(1133,833228057832972320),(1136,129206576603271),(1139,7083941572658568880142),(1140,7600923297329841561632),(1145,544971292731113504),(1150,131955220668463),(1159,69517699032671230961770526),(1164,436884901741330463),(1168,1085494517749383337),(1169,74961886858856304440893471),(1172,508942496047685664),(1177,1080962878159519856),(1178,1572897),(1181,15436013683),(1186,355810761995796494),(1200,136355548946544),(1251,1058472919917772935),(1257,14429577351),(1267,62127708831774),(1271,1085495067505451143),(1280,1080990361922691111),(1282,2914833287466285522969),(1283,72543149586752627638919200),(1290,83015275634702),(1296,294663884419202946561789394975),(1300,1531950),(1304,549504033309073455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb8411e80010a15 0x46005800f0022 0x42011c5210a39 0xfe00a805b1462) (w 0xb5c438807f00e1 0x40400a404b8006 0x15b2027c01101aa 0x15f2030c00b001e)) (q (w 0xfe030800b007e 0xfc3af800b03c1 0x4e400a403f809e 0x15b42be8a310072) (w 0x5402d800b001e 0x52008c011007e 0x22008c0110f0e 0x2c007850b00e6))) (q (q (w 0xf40a040398022 0x3c28580730002 0x601c80110016 0x2c00780090281) (w 0x4400582188013 0x2600980150012 0x4005800f0115 0xe61f285708003)) (q (w 0x401c800f0079 0x2400a80110016 0x2612c80018026 0x39a005c28b0001) (w 0x78c000400f803a 0x4e14180008023 0x200ac1750001 0x924000401d82fa)))) (q (q (q (w 0xf613b80008073 0x201fca290001 0x9d4000404f84e6 0x186138800080b7) (w 0x2039c2010001 0xe34000407f850a 0x22e1e88000810b 0x2048c3eb0001)) (q (w 0x2401d409d8ee6 0x28620b80008077 0x2051c4590001 0x5cc00040ad860e) (w 0x2e645980008163 0x2061c7070001 0x3dc00040c78436 0x3ae25e800081a3))) (q (q (w 0x204bc0970001 0x33400040f1839e 0x2600480248003 0x148c17c833d02bd) (w 0xd52012c51f0a36 0xa8417640cd9276 0x3d6389804d0a12 0x48a07bc0f3007d)) (q (w 0x190a07dc31f0c56 0x1dbc06085cb06a2 0x1c4c09180fb0306 0x143a060c01d007e) (w 0x1d4118880911ce 0x1d601f887100a6 0x18fa080c8e90099 0x1d408087ff01b6))))) (q (q (q (q (w 0xc7c04a809b01ea 0xd340a380c1009a 0x59401f84130776 0x11aa03ac00b00c2) (w 0x3ec18f85dd0306 0x127420981d30776 0x35403080750132 0x1d600e800b007e)) (q (w 0x1aa04ac93b01ed 0x12035c93b00ea 0xfc438807113a6 0x1440c8044800b) (w 0x3541b884130776 0x7401f806b0c0a 0x3dc006800b00c2 0x54c18a40059276))) (q (q (w 0x1160e584a9035a 0x11c2035c0d50be1 0xfc2d0856d027a 0x1d4c06a804480e3) (w 0x6e42b8407586e2 0x1d429485770137 0x72c1b8806b0ea6 0x1d4c03881cb044e)) (q (w 0xdc4002803f0016 0x1ac500802880d7 0x1401f875301aa 0xc0c173402986e2) (w 0x29c19b859f055e 0x15b42488359009a 0x20ac2cd8397007e 0x1d4c28785a10b52)))) (q (q (q (w 0xdc4002803f0016 0x1c6313803e80d7 0x1c445288c30b91 0xfc0e583710ea6) (w 0x5a038c06b000a 0x354038857710d6 0x46c1b880050ea6 0xfc03581cb0052)) (q (w 0xfc005806b0c36 0xf14315812a802f 0xd5c27080eb009a 0x171432480f90002) (w 0x147c2be80990b4a 0x3541b88753002e 0x334002800b007e 0x160058935007e))) (q (q (w 0x5e0c484850075 0x3a4054818d09a9 0xa6006887100a6 0x135401dc87b0cb9) (w 0xa441580e90152 0x340028015106a 0xfc005856d0a1e 0x1fc0c688348053)) (q (w 0x135402680510002 0xd642b680a9016e 0x143c01487530b36 0x140058371007e) (w 0xecc01f4001801a 0xce40c684dc8053 0x114006887100a6 0x59400a88270052)))))) (q (q (q (q (q (w 0x4006800501aa 0xfa014c03f012a 0x1940b04045835e 0x11601f81cb008a) (w 0x4f403285e300cd 0xa43a980451116 0x1400580d506e2 0x25400081cb001a)) (q (w 0x113c3984029807e 0x11600682d7077e 0x114028c86b0359 0xdc40b280150c5e) (w 0x72c006800501aa 0xa401f80950002 0x1143a9809a808b 0xdc401485290aee))) (q (q (w 0x25400081cb001a 0x72c0f54029807e 0x142c28d80950002 0xf02014c03f0052) (w 0xfc404823104ce 0x25400680010052 0xc7a000c00506e2 0xb5c47080210c82)) (q (w 0xec2704029833e 0x24cc01485c501f2 0x1400e80150246 0x2c2d2857d0a3e) (w 0xfc06a80950132 0x114439840158002 0x5401e80eb0782 0x3541b88099040e)))) (q (q (q (w 0x154c000803f000a 0x601f80d51276 0x160f982330451 0x600589350001) (w 0x42f8805f0dc1 0x24ec06f4015807e 0x15e200ac03f002a 0x2cc116401d88e6)) (q (w 0x14cc00288f30fca 0x19441581790b7e 0x184209400580ba 0xdc4014c6df0792) (w 0x7044a2403b801a 0x1b7c0d581650eb6 0x6aa022c00d007e 0xfc01d804500ca))) (q (q (w 0xa201dc371001a 0x34061803b02aa 0x61b88001002a 0x25400083c900d9) (w 0xa6188883e802b 0x1b7c1e4875b01fe 0x168400a85f30476 0x40988371007e)) (q (w 0xfc239800b012a 0x24ec01f801d1276 0x5649d803f01be 0xfc00580670b41) (w 0x21c42e0401d8bc6 0x7401f805300ca 0x2c2d0401d8a36 0x7043ad85ef0396))))) (q (q (q (q (w 0x1b7a00ec03f003a 0xee006803f03d6 0xfc09e8463035d 0x24640b08178808b) (w 0x21c4005859b0b7a 0x34022805300ca 0x1b6c01f4045807e 0x21c44f3851280bb)) (q (w 0x11428f805d00a6 0x118c006801d0076 0x3200ec371002a 0xacc026403b8eb6) (w 0x11616f830d0e5e 0x18142d2859f0ab2 0x138202ec03f0016 0x1142e280f9110e))) (q (q (w 0x48a022c03f0832 0x1863a981f50306 0xaec016807705a5 0xd40658037093a) (w 0xd6427080a70166 0x13403085c501f2 0x11f402283ad06ae 0x70c2a285e70132)) (q (w 0x82c02e81cb038e 0x2c302813100fa 0x21c42ea4035807e 0x2c01a805300ca) (w 0x54231800d0076 0x70401f83710002 0x1d6c29c4001803a 0x740e080010016)))) (q (q (q (w 0x600a800d007e 0x17c0b281c100a1 0x118c01f86df0eb6 0xd62bb8066803b) (w 0xfc029887110d5 0x2c01a856c806f 0x15b201ac463007e 0xd40e5803b8016)) (q (w 0x142c00e857d006e 0xdc400a800d0002 0x1b7a000c147007e 0x3cc1b8801580b6) (w 0x76000893b007e 0x33c00780690001 0x24a2007c001003a 0x72c04084a9002e))) (q (q (w 0x5428f88090466 0xf8c09e800b0a1e 0x3c28285190a36 0xebc0008371007e) (w 0x1ccc1868156801f 0x142c073805310d6 0x4067803f001e 0x649d803f072a)) (q (w 0x172400281a511e5 0x1603284290b36 0x39436189190bb5 0xf7c0d380d70b46) (w 0x974000803f038a 0x454074400f8016 0xfc00781c50e0a 0xfc21480230002))))))) (q (q (q (q (q (q (w 0xf7c236400f801a 0x10742c0856d007e 0x97400080e50016 0xfc007857b001a) (w 0x14a4082803a801b 0x562be803f0aee 0x36007850b001a 0x21ac29f84050099)) (q (w 0x3c2bd83df001a 0xf9a006c001007e 0x2c287801b078e 0x143c322800f801a) (w 0x202200bc03f0016 0x3c28f8017011a 0xfc000800b0a1e 0x5e4e3804a801f))) (q (q (w 0x40418a150f49 0x98c40c401d801e 0xf24000803f003a 0x1400e4023801a) (w 0x1601f800f0016 0x58401f88fd02fd 0x8c002801d00ca 0x16007800b007e)) (q (w 0xfc025806f002d 0x5e0298016803b 0x3401f853f0106 0x16002800f0002) (w 0xf9400a80bf0eb5 0x142c01f857110d6 0x2c2b685770a52 0xfa007c005001a)))) (q (q (q (w 0x15dc294850b020a 0x56002800b0ada 0x3400a805f0af9 0x3c00b8005001e) (w 0x6000803f001a 0xc0c1ac878b03f5 0x360098380800b 0x6000800b1269)) (q (w 0x135a007c1cb0665 0x14d2009c88b0d92 0xd2401e401586a2 0x115c00880a10772) (w 0x116c29b80b104aa 0x4600080c905d2 0x8143d281950179 0x8e4048506802f))) (q (q (w 0x1dbc0008097002e 0x5e01f80ef0022 0xfc00b80270045 0x25c07780110ede) (w 0x81401740178002 0x18cc0268001007e 0x141c40482aa8047 0x2ba017c0ef0ede)) (q (w 0x2e4003814309b2 0xbc10280230146 0x13400c86330a12 0x44000803f002e) (w 0x5e0008108800f 0x142a011c0010265 0xbe266851703ca 0xd6425d80290b91))))) (q (q (q (q (w 0x8c044802f01fa 0xf2400b804d0032 0x1dbc01f80ef000e 0x28142cd40078022) (w 0xa626a850f0ada 0x1172017c0ed007d 0x3c450340358002 0x4403803f005e)) (q (w 0xde00485c0805f 0x25a014c029007d 0x3bc014403b9012 0xf6000810a8053) (w 0x10dc0f7856503c1 0xf43b780e30302 0x116000803f0e0a 0xde2024c04908d9))) (q (q (w 0x31c25d85c5116e 0xe3c07e87db010e 0x6407884d70ae2 0x1c3828045009a) (w 0x11601480ef007e 0x784086833909c9 0x4085865f00ca 0x21ac074404b807e)) (q (w 0x12c0268019085e 0xa4077803f008a 0x157c056854a808b 0x374078404b886e) (w 0x22028c0ef0002 0x135c2b885c10152 0x3bc01f800100a2 0xf431a4051808a)))) (q (q (q (w 0x3c201ec04500a2 0x4c2b840518032 0xf400c875f00a2 0xa4077803f008a) (w 0x604027804a8027 0x4261852308da 0xfc01d803f0e0a 0x8e407780070002)) (q (w 0x4c26680290a16 0x11636484cc807b 0x28c0c083430669 0x29c071800106de) (w 0xf428d813d008a 0x142c01f80070e0a 0xfa01ec0130052 0x146c26180010076))) (q (q (w 0x401e866f085a 0xa4285823901de 0xf9a01dc013099a 0x1f6c28f801b0092) (w 0x142c01d80190cc2 0x3bc0148013099a 0x1e01f80070e0a 0x1684054842d0011)) (q (w 0x14fc28784d50ada 0x4e003803f0002 0x404780010055 0x25c00780128053) (w 0x40038029007e 0x143c16f856c801f 0x1b1a009c007009a 0x15f427085fd1402)))))) (q (q (q (q (q (w 0x1dbc02688090053 0x7401f80130022 0x16a2008c00f000e 0x13542b685a10a82) (w 0x4e026876f1012 0x42015c0330a15 0x1a008c00700be 0x1e7401c40338a7e)) (q (w 0xc0e6810f013e 0x3c019836f032a 0x3e00880070002 0x3422d853704a9) (w 0x167a006c0110002 0xce287856d00f6 0x35c1c786cb010d 0x90c2c0403b807e))) (q (q (w 0xec01f84d10afa 0x6402685090066 0x34319876f0022 0xa200cc007001e) (w 0xfc00c800d0026 0x119c006c00f009a 0x7c0064013800e 0xabc1624019800e)) (q (w 0x13542b6859f069e 0xea44f7401f8a1e 0x21c06385470072 0xa6000801b071e) (w 0xc01482a10ae9 0x34026830b003e 0x1d7c008803f1126 0x3c28480070032)))) (q (q (q (w 0x1e00580ef0026 0xfc0008359006d 0xd7c38d8440801b 0x2401f400f83de) (w 0x27401c40098002 0x8140e6810f004e 0xd640bc40118002 0x4403803f005e)) (q (w 0x15d406985808027 0x201c00e8013016e 0x8c008804d0002 0xf342064011806a) (w 0x15429b81910162 0x406480070002 0x5600a80408027 0x203c31f881d0bb9))) (q (q (w 0xfa00cc0d50b3e 0xa9c01f401d8202 0x10dc2048014803f 0x40e6809d000e) (w 0x1c00080970156 0x5e411d8922802b 0x6400e81cb1232 0x9428b4019807e)) (q (w 0x54026801f0032 0x5600980110c6a 0x15e4435880b0411 0x542ba81e10ae2) (w 0x560088001007e 0x172a00cc0010755 0x64023401d8cd2 0x8e322850e803f))))) (q (q (q (q (w 0x14ac19d83010eb1 0x7c2ba86650afa 0xc04280190046 0x401f801505ae) (w 0x2dc00640158026 0x18d400a8017009a 0x143a006c0110026 0x4c00a800d0056)) (q (w 0x72411084b2801b 0x38a00bc03f0382 0xfc1e480170372 0x15b42b885770a52) (w 0xfc370800d0a16 0x5400980110c6a 0x1762006c01500be 0x24d400640118012))) (q (q (w 0x4e0008138801b 0x3a00ac2ef007d 0x64c12680590002 0x4c1b780010806) (w 0x1fc408b400f801a 0xc406c80c5005a 0x8404880b5056e 0x1cc04985710006)) (q (w 0xfc201819306a2 0x341b78575000e 0xa1a00bc57d0002 0x3c00980170002) (w 0x29446d80b4801f 0xc0398021091a 0x1c02184030326 0x341b7808b0a1e)))) (q (q (q (w 0x5e28f803f0002 0x4c00b801b02a9 0x166a007c00f0a16 0x1601f853f000a) (w 0x169400284e30099 0x5e2002c59f0b52 0x5414080390006 0x10dc0e681cb0176)) (q (w 0x1c000803f012e 0xa0434081788027 0x3c42e240158396 0x5605b803f002a) (w 0x15c357830d0991 0x18c11d835700a6 0x2dc00a80030076 0xfc06b8013009a))) (q (q (w 0x740c080d108c2 0x197a009c005007e 0xe3c4b083931442 0xfc06b80050026) (w 0xa82002c00d001e 0x15d400081e10cca 0x16002800f0027 0xe4200ac0010241)) (q (w 0xc440f3401781c2 0x760bc862c8033 0x7e18580791241 0x1341ac801d056a) (w 0x7bc2a3801500b2 0x3401f8181018e 0x126a00ac01b0002 0x1c140b1401d8002)))))))) (q (q (q (q (w 0xad437e4021807e 0xd6407480530042 0x740268633016e 0x3c006803f002a) (w 0x228c3174015800a 0x8600c8311116e 0x5a011c2150ae1 0x8c18582b5073a)) (q (w 0x60406380210966 0x40f0804d007e 0x14000810d08da 0x3c2c085750ada) (w 0x3400a857b07be 0x5e41154005807e 0x7bc31a803f06b2 0x341b78001021e))) (q (q (w 0x14007800100b2 0xc0c38038802b 0x40e6810f002a 0x34002836f000e) (w 0x138c00485f2800f 0x2dc00880b70c6a 0x1431a8007009a 0x160078013001e)) (q (w 0x20c400c8215095d 0x144c404851f0036 0x7c4184007807e 0xb0c404851f0036) (w 0x1340038003091a 0x243c285803f003a 0x60406380d103de 0x34236850b007e)))) (q (w 0x143c000803f0226 0x148c17c850b0cda 0x24d400780050a2e 0x16) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h79 h91 h95 h97 h108 h109 h110 h114 h126 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u100 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106) u114 114)
  have u36 := (R u100 Z1799 100)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1280,(R Z2938 u185 185),(R (R u1 Z18 1) u2 2)⟩,⟨Z403,(R u126 Z1530 126),Z3327,Z403⟩,⟨Z787,Z2011,(R Z3958 u78 78),Z787⟩,⟨Z1071,(R Z2619 u179 179),(R Z4048 u91 91),Z1071⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1334 82),(R u63 Z3024 63),(R u65 Z125 65)⟩,⟨(R u65 Z452 65),(R u95 Z1640 95),Z3823,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2119 34),(R Z3978 u79 79),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1129,(R u100 Z2681 100),Z4073,Z1129⟩⟩,⟨⟨(R u65 Z221 65),Z1412,(R (R (R Z3120 u108 108) u123 123) u128 128),(R u65 Z221 65)⟩,⟨Z565,Z1790,Z3912,Z565⟩,⟨Z950,Z2233,Z4007,Z950⟩,⟨Z1182,(R (R Z2748 u119 119) u125 125),Z4108,Z1182⟩⟩,⟨⟨Z317,Z1464,(R u63 Z3237 63),Z317⟩,⟨Z726,Z1958,Z3936,Z726⟩,⟨(R u82 Z1011 82),(R (R Z2459 u46 46) u176 176),Z4028,(R u82 Z1011 82)⟩,⟨Z1224,(R u63 Z2823 63),(R Z4139 u112 112),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1287 u91 91),(R (R Z2960 u123 123) u125 125),(R u65 Z28 65)⟩,⟨(R u1 Z417 1),(R u126 Z1541 126),Z3496,(R u1 Z417 1)⟩,⟨Z792,Z2031,(R Z3963 u79 79),Z792⟩,⟨(R u18 Z1081 18),Z2630,Z4054,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1363 u31 31) u155 155),(R u63 Z3031 63),(R u65 Z129 65)⟩,⟨Z518,(R u34 (R u1 Z1668 1) 34),Z3869,Z518⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2193 u171 171),(R Z3983 u91 91),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1148,(R u100 Z2692 100),Z4077,Z1148⟩⟩,⟨⟨(R u65 Z233 65),Z1433,(R u63 Z3137 63),(R u65 Z233 65)⟩,⟨(R Z615 u108 108),(R u100 (R u98 Z1828 98) 100),Z3916,(R Z615 u108 108)⟩,⟨(R Z965 u91 91),(R u110 (R u109 Z2309 109) 110),Z4011,(R Z965 u91 91)⟩,⟨Z1190,(R u126 Z2781 126),Z4112,Z1190⟩⟩,⟨⟨Z333,(R (R Z1469 u31 31) u157 157),(R u63 Z3244 63),Z333⟩,⟨(R (R Z749 u31 31) u143 143),Z1977,(R Z3942 u78 78),(R (R Z749 u31 31) u143 143)⟩,⟨Z1037,Z2512,Z4032,Z1037⟩,⟨Z1228,Z2897,Z4147,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1316 82),(R Z2990 u62 62),(R u1 Z99 1)⟩,⟨(R u65 Z434 65),(R u95 (R (R Z1600 u79 79) u91 91) 95),Z3560,(R u65 Z434 65)⟩,⟨Z797,(R u100 Z2056 100),(R Z3967 u79 79),Z797⟩,⟨(R u82 Z1108 82),(R (R Z2645 u119 119) u123 123),Z4060,(R u82 Z1108 82)⟩⟩,⟨⟨(R u100 Z176 100),Z1394,Z3071,(R u100 Z176 100)⟩,⟨Z528,Z1763,Z3900,Z528⟩,⟨(R u82 Z907 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3988,(R u82 Z907 82)⟩,⟨(R (R Z1155 u31 31) u151 151),(R Z2721 u181 181),Z4091,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z1439,(R u126 Z3221 126),(R (R (R Z298 u66 66) u78 78) u102 102)⟩,⟨Z619,(R u100 (R u98 Z1841 98) 100),(R Z3923 u91 91),Z619⟩,⟨(R u18 Z985 18),(R u63 Z2390 63),(R Z4017 u91 91),(R u18 Z985 18)⟩,⟨Z1200,(R (R Z2802 u102 102) u114 114),Z4119,Z1200⟩⟩,⟨⟨(R Z347 u79 79),(R u95 Z1475 95),(R u63 Z3271 63),(R Z347 u79 79)⟩,⟨Z779,(R Z1984 u167 167),(R Z3946 u78 78),Z779⟩,⟨Z1053,(R (R Z2538 u97 97) u114 114),(R Z4038 u91 91),Z1053⟩,⟨Z1236,(R (R Z2907 u119 119) u128 128),Z4155,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1325 82),(R u126 Z3004 126),(R u1 Z103 1)⟩,⟨(R u65 Z446 65),(R (R Z1631 u31 31) u160 160),Z3706,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z2103 109),(R Z3973 u79 79),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1115 82),Z2656,Z4065,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1400,(R Z3096 u188 188),(R u1 Z205 1)⟩,⟨Z542,(R u100 Z1780 100),Z3904,Z542⟩,⟨Z922,(R (R Z2222 u111 111) u123 123),Z3996,Z922⟩,⟨(R u95 Z1163 95),Z2733,Z4099,(R u95 Z1163 95)⟩⟩,⟨⟨Z309,Z1447,(R u63 Z3232 63),Z309⟩,⟨Z632,(R u109 Z1893 109),Z3929,Z632⟩,⟨(R u82 Z1007 82),(R u63 Z2402 63),Z4022,(R u82 Z1007 82)⟩,⟨Z1216,(R u63 Z2815 63),(R Z4135 u112 112),Z1216⟩⟩,⟨⟨Z396,Z1500,Z3317,Z396⟩,⟨Z783,(R Z2006 u111 111),(R (R Z3952 u78 78) u112 112),Z783⟩,⟨Z1064,(R u34 (R u18 Z2561 18) 34),(R Z4044 u91 91),Z1064⟩,⟨Z1260,Z2912,Z4160,Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1282 u91 91),Z2946,(R u65 Z24 65)⟩,⟨Z404,(R u126 Z1533 126),Z3328,Z404⟩,⟨Z789,Z2019,(R Z3959 u78 78),Z789⟩,⟨Z1072,(R Z2620 u179 179),Z4050,Z1072⟩⟩,⟨⟨(R u65 Z126 65),Z1344,(R u63 Z3025 63),(R u65 Z126 65)⟩,⟨Z488,(R Z1658 u128 128),Z3847,Z488⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2125 34),(R Z3979 u79 79),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1130,Z2682,Z4074,Z1130⟩⟩,⟨⟨(R u65 Z226 65),Z1413,(R (R (R Z3122 u108 108) u123 123) u128 128),(R u65 Z226 65)⟩,⟨Z599,Z1791,Z3913,Z599⟩,⟨Z953,Z2235,Z4008,Z953⟩,⟨Z1184,(R (R Z2750 u119 119) u125 125),Z4109,Z1184⟩⟩,⟨⟨Z318,Z1465,(R u63 Z3238 63),Z318⟩,⟨Z735,Z1964,Z3937,Z735⟩,⟨(R u82 Z1012 82),(R Z2460 u176 176),Z4029,(R u82 Z1012 82)⟩,⟨Z1225,(R u63 Z2824 63),Z4141,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1288,(R (R Z2961 u123 123) u125 125),(R u65 Z29 65)⟩,⟨(R u1 Z421 1),(R u127 (R u95 Z1583 95) 127),Z3505,(R u1 Z421 1)⟩,⟨Z793,(R u100 Z2043 100),(R (R Z3964 u79 79) u91 91),Z793⟩,⟨(R u18 Z1087 18),(R (R Z2641 u119 119) u123 123),(R Z4056 u112 112),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1364 u31 31) u155 155),(R u63 Z3035 63),(R u65 Z130 65)⟩,⟨Z519,(R u34 (R u1 Z1669 1) 34),Z3895,Z519⟩,⟨(R u82 Z901 82),(R Z2195 u171 171),(R Z3984 u91 91),(R u82 Z901 82)⟩,⟨(R (R Z1151 u31 31) u151 151),(R u100 Z2693 100),Z4079,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z238 65),Z1436,(R u63 Z3139 63),(R u65 Z238 65)⟩,⟨(R Z616 u108 108),(R u100 (R u98 Z1829 98) 100),(R Z3918 u78 78),(R Z616 u108 108)⟩,⟨(R Z967 u91 91),(R u110 (R u109 Z2311 109) 110),Z4012,(R Z967 u91 91)⟩,⟨Z1191,Z2783,(R Z4115 u112 112),Z1191⟩⟩,⟨⟨Z336,(R (R Z1470 u31 31) u157 157),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z336⟩,⟨(R (R Z750 u31 31) u143 143),(R Z1979 u167 167),(R Z3943 u78 78),(R (R Z750 u31 31) u143 143)⟩,⟨Z1038,Z2513,(R Z4034 u91 91),Z1038⟩,⟨Z1229,Z2898,Z4149,Z1229⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1319 82),(R u126 Z2992 126),(R u1 Z100 1)⟩,⟨(R u65 Z440 65),Z1606,Z3586,(R u65 Z440 65)⟩,⟨Z820,Z2064,(R Z3969 u79 79),Z820⟩,⟨(R u82 Z1109 82),(R (R Z2646 u119 119) u123 123),Z4061,(R u82 Z1109 82)⟩⟩,⟨⟨Z184,Z1395,(R Z3092 u188 188),Z184⟩,⟨Z529,(R u100 Z1777 100),(R Z3901 u91 91),Z529⟩,⟨(R u82 Z910 82),(R (R Z2218 u108 108) u111 111),Z3993,(R u82 Z910 82)⟩,⟨(R u95 Z1157 95),(R Z2722 u181 181),Z4093,(R u95 Z1157 95)⟩⟩,⟨⟨Z300,Z1440,(R u126 (R u110 Z3222 110) 126),Z300⟩,⟨Z620,(R (R u100 Z1850 100) u108 108),Z3924,Z620⟩,⟨(R u82 Z997 82),(R u63 Z2392 63),Z4018,(R u82 Z997 82)⟩,⟨Z1202,(R u63 Z2808 63),Z4120,Z1202⟩⟩,⟨⟨Z362,(R u95 Z1485 95),(R u63 Z3272 63),Z362⟩,⟨Z780,Z1988,(R Z3947 u78 78),Z780⟩,⟨Z1057,(R (R Z2539 u97 97) u114 114),(R Z4039 u91 91),Z1057⟩,⟨Z1239,(R (R Z2909 u119 119) u128 128),Z4156,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1328 82),(R (R Z3015 u106 106) u114 114),(R u65 Z115 65)⟩,⟨(R u65 Z447 65),(R u95 Z1633 95),Z3756,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2106,(R Z3975 u79 79),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1119 82),Z2678,Z4067,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1401,Z3112,(R u1 Z206 1)⟩,⟨Z547,(R u100 Z1781 100),Z3906,Z547⟩,⟨Z926,Z2224,(R Z3999 u112 112),Z926⟩,⟨(R u95 Z1169 95),Z2736,Z4103,(R u95 Z1169 95)⟩⟩,⟨⟨Z310,Z1454,(R u63 Z3233 63),Z310⟩,⟨(R u109 Z663 109),Z1894,(R Z3931 u112 112),(R u109 Z663 109)⟩,⟨(R u82 Z1008 82),Z2453,Z4023,(R u82 Z1008 82)⟩,⟨Z1218,(R u63 Z2817 63),(R Z4136 u112 112),Z1218⟩⟩,⟨⟨Z400,Z1503,Z3318,Z400⟩,⟨Z784,(R (R Z2008 u111 111) u119 119),(R Z3955 u78 78),Z784⟩,⟨Z1065,Z2594,(R Z4045 u91 91),Z1065⟩,⟨Z1267,Z2922,Z4162,Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1283 u91 91),Z2948,(R u65 Z25 65)⟩,⟨Z405,(R u126 Z1535 126),Z3488,Z405⟩,⟨Z790,Z2020,(R Z3961 u79 79),Z790⟩,⟨Z1074,Z2623,Z4051,Z1074⟩⟩,⟨⟨(R u65 Z127 65),Z1350,(R u63 Z3029 63),(R u65 Z127 65)⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),(R u34 (R u1 Z1663 1) 34),Z3854,(R (R (R Z510 u66 66) u78 78) u106 106)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2170,Z3981,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1135,(R u100 Z2690 100),Z4075,Z1135⟩⟩,⟨⟨(R u65 Z231 65),Z1420,(R (R Z3123 u108 108) u128 128),(R u65 Z231 65)⟩,⟨(R Z613 u108 108),Z1792,Z3914,(R Z613 u108 108)⟩,⟨Z962,Z2242,Z4009,Z962⟩,⟨Z1186,(R (R Z2752 u119 119) u125 125),Z4110,Z1186⟩⟩,⟨⟨Z320,Z1466,(R u63 Z3241 63),Z320⟩,⟨(R (R Z747 u31 31) u143 143),Z1965,Z3938,(R (R Z747 u31 31) u143 143)⟩,⟨Z1023,Z2488,Z4030,Z1023⟩,⟨Z1226,(R u63 Z2826 63),Z4143,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1290 18),(R (R Z2964 u123 123) u125 125),(R u65 Z31 65)⟩,⟨(R u1 Z423 1),(R u127 (R u95 Z1588 95) 127),Z3517,(R u1 Z423 1)⟩,⟨Z795,(R u100 Z2044 100),(R Z3965 u79 79),Z795⟩,⟨(R u82 Z1103 82),(R (R Z2642 u119 119) u123 123),Z4057,(R u82 Z1103 82)⟩⟩,⟨⟨Z139,(R (R Z1366 u31 31) u155 155),(R u63 Z3036 63),Z139⟩,⟨Z522,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R Z3896 u78 78),Z522⟩,⟨(R u82 Z902 82),(R Z2196 u171 171),Z3985,(R u82 Z902 82)⟩,⟨(R (R Z1153 u31 31) u151 151),(R Z2695 u114 114),Z4081,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z239 65),Z1437,(R (R Z3149 u45 45) u62 62),(R u65 Z239 65)⟩,⟨(R Z617 u108 108),(R u100 (R u98 Z1837 98) 100),(R Z3919 u79 79),(R Z617 u108 108)⟩,⟨(R u18 Z972 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z4013,(R u18 Z972 18)⟩,⟨Z1192,(R u126 Z2788 126),Z4116,Z1192⟩⟩,⟨⟨Z342,(R (R Z1471 u31 31) u157 157),(R u63 Z3269 63),Z342⟩,⟨Z777,(R Z1982 u167 167),(R (R Z3944 u78 78) u91 91),Z777⟩,⟨Z1046,Z2525,(R Z4035 u91 91),Z1046⟩,⟨Z1230,Z2901,Z4153,Z1230⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1322 82),Z2995,(R u1 Z101 1)⟩,⟨(R u65 Z441 65),(R (R Z1629 u31 31) u160 160),Z3613,(R u65 Z441 65)⟩,⟨(R (R (R Z826 u78 78) u79 79) u112 112),(R Z2089 u45 45),(R Z3970 u79 79),(R (R (R Z826 u78 78) u79 79) u112 112)⟩,⟨(R u82 Z1113 82),Z2647,Z4062,(R u82 Z1113 82)⟩⟩,⟨⟨(R u100 Z185 100),Z1398,(R Z3093 u188 188),(R u100 Z185 100)⟩,⟨Z530,(R u100 Z1778 100),Z3902,Z530⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3994,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u95 Z1160 95),(R Z2726 u181 181),Z4095,(R u95 Z1160 95)⟩⟩,⟨⟨Z305,(R Z1441 u91 91),(R u126 (R u110 Z3223 110) 126),Z305⟩,⟨Z621,Z1852,Z3925,Z621⟩,⟨(R u82 Z998 82),(R u63 Z2399 63),Z4019,(R u82 Z998 82)⟩,⟨Z1212,(R u63 Z2811 63),Z4121,Z1212⟩⟩,⟨⟨Z384,(R u95 Z1487 95),(R u63 Z3273 63),Z384⟩,⟨Z781,Z1997,(R Z3949 u78 78),Z781⟩,⟨Z1058,(R u34 (R u18 Z2551 18) 34),(R (R Z4041 u91 91) u112 112),Z1058⟩,⟨Z1247,(R (R Z2910 u119 119) u128 128),Z4158,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1329 82),(R u63 Z3019 63),(R u65 Z116 65)⟩,⟨(R u65 Z449 65),(R u95 Z1634 95),Z3771,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2109 109),(R Z3976 u79 79),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1120 82),(R u100 Z2679 100),Z4068,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1403,(R (R (R Z3118 u108 108) u123 123) u128 128),(R u1 Z207 1)⟩,⟨(R (R Z559 u79 79) u91 91),(R u100 Z1782 100),Z3907,(R (R Z559 u79 79) u91 91)⟩,⟨Z935,Z2229,(R Z4000 u112 112),Z935⟩,⟨(R u95 Z1172 95),Z2745,(R Z4105 u112 112),(R u95 Z1172 95)⟩⟩,⟨⟨Z314,Z1456,(R u63 Z3234 63),Z314⟩,⟨(R u109 Z664 109),(R u109 Z1898 109),Z3934,(R u109 Z664 109)⟩,⟨(R u82 Z1009 82),(R (R Z2456 u46 46) u176 176),(R Z4025 u112 112),(R u82 Z1009 82)⟩,⟨Z1222,(R u63 Z2820 63),(R Z4137 u112 112),Z1222⟩⟩,⟨⟨Z401,Z1512,Z3321,Z401⟩,⟨Z785,(R (R Z2009 u111 111) u119 119),(R Z3956 u78 78),Z785⟩,⟨Z1069,(R Z2615 u179 179),(R Z4046 u91 91),Z1069⟩,⟨Z1268,(R Z2933 u185 185),Z4163,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1285 u91 91),(R (R Z2959 u123 123) u125 125),(R u65 Z26 65)⟩,⟨Z406,(R u126 Z1539 126),Z3495,Z406⟩,⟨Z791,Z2025,(R Z3962 u79 79),Z791⟩,⟨Z1076,Z2624,Z4053,Z1076⟩⟩,⟨⟨(R u65 Z128 65),Z1351,(R u63 Z3030 63),(R u65 Z128 65)⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),Z3866,Z512⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2191 u171 171),Z3982,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1139,Z2691,Z4076,Z1139⟩⟩,⟨⟨(R u65 Z232 65),Z1432,(R u63 Z3135 63),(R u65 Z232 65)⟩,⟨(R Z614 u108 108),(R u100 (R u98 Z1826 98) 100),Z3915,(R Z614 u108 108)⟩,⟨(R Z964 u91 91),(R u110 (R u109 Z2307 109) 110),Z4010,(R Z964 u91 91)⟩,⟨Z1187,Z2753,Z4111,Z1187⟩⟩,⟨⟨Z330,(R (R Z1468 u31 31) u157 157),(R u63 Z3242 63),Z330⟩,⟨(R (R Z748 u31 31) u143 143),Z1968,(R (R Z3940 u78 78) u79 79),(R (R Z748 u31 31) u143 143)⟩,⟨Z1025,Z2499,Z4031,Z1025⟩,⟨Z1227,Z2869,Z4145,Z1227⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1299 18),Z2965,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u1 Z424 1),(R u127 (R u95 Z1594 95) 127),Z3524,(R u1 Z424 1)⟩,⟨Z796,Z2047,(R Z3966 u79 79),Z796⟩,⟨(R u82 Z1107 82),(R Z2643 u119 119),Z4059,(R u82 Z1107 82)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1367 u31 31) u155 155),(R u63 Z3037 63),(R u100 Z174 100)⟩,⟨Z524,Z1746,(R Z3897 u79 79),Z524⟩,⟨(R u82 Z906 82),Z2211,Z3986,(R u82 Z906 82)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2700,(R Z4085 u112 112),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z276,Z1438,(R u126 (R u110 Z3220 110) 126),Z276⟩,⟨Z618,(R u100 (R u98 Z1838 98) 100),Z3922,Z618⟩,⟨(R u18 Z981 18),(R u63 Z2388 63),Z4014,(R u18 Z981 18)⟩,⟨Z1197,(R u126 Z2794 126),Z4118,Z1197⟩⟩,⟨⟨Z345,(R (R Z1473 u31 31) u157 157),(R u63 Z3270 63),Z345⟩,⟨Z778,(R Z1983 u167 167),(R Z3945 u78 78),Z778⟩,⟨Z1048,(R (R Z2537 u97 97) u114 114),(R Z4036 u91 91),Z1048⟩,⟨Z1235,(R (R Z2906 u119 119) u128 128),Z4154,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1323 82),(R u126 Z2998 126),(R u1 Z102 1)⟩,⟨(R u65 Z443 65),(R (R Z1630 u31 31) u160 160),Z3641,(R u65 Z443 65)⟩,⟨(R (R (R Z827 u78 78) u79 79) u112 112),(R u109 Z2102 109),(R (R Z3972 u79 79) u112 112),(R (R (R Z827 u78 78) u79 79) u112 112)⟩,⟨(R u82 Z1114 82),Z2652,Z4063,(R u82 Z1114 82)⟩⟩,⟨⟨Z194,Z1399,(R Z3094 u188 188),Z194⟩,⟨Z531,(R u100 Z1779 100),Z3903,Z531⟩,⟨Z917,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3995,Z917⟩,⟨Z1161,Z2732,Z4097,Z1161⟩⟩,⟨⟨Z308,(R Z1442 u91 91),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z308⟩,⟨Z630,(R u109 Z1892 109),Z3928,Z630⟩,⟨(R u82 Z1000 82),(R u63 Z2401 63),Z4020,(R u82 Z1000 82)⟩,⟨Z1215,(R u63 Z2814 63),Z4122,Z1215⟩⟩,⟨⟨Z388,(R Z1498 u125 125),(R u63 Z3274 63),Z388⟩,⟨Z782,(R (R Z2005 u111 111) u119 119),(R Z3950 u78 78),Z782⟩,⟨Z1059,(R u34 (R u18 Z2557 18) 34),(R Z4042 u91 91),Z1059⟩,⟨Z1248,(R Z2911 u128 128),Z4159,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1331 82),(R u63 Z3023 63),(R u65 Z117 65)⟩,⟨(R u65 Z450 65),(R u95 Z1637 95),Z3774,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2114 u97 97) u106 106),(R Z3977 u79 79),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1126,Z2680,(R Z4070 u112 112),Z1126⟩⟩,⟨⟨(R u1 Z211 1),Z1404,(R (R Z3119 u123 123) u128 128),(R u1 Z211 1)⟩,⟨(R (R Z564 u79 79) u91 91),Z1789,(R Z3909 u112 112),(R (R Z564 u79 79) u91 91)⟩,⟨Z940,Z2230,Z4006,Z940⟩,⟨(R Z1178 u119 119),(R (R Z2747 u119 119) u125 125),Z4106,(R Z1178 u119 119)⟩⟩,⟨⟨Z315,Z1457,(R u63 Z3235 63),Z315⟩,⟨Z725,(R (R Z1901 u97 97) u102 102),Z3935,Z725⟩,⟨(R u82 Z1010 82),(R (R Z2458 u46 46) u176 176),Z4026,(R u82 Z1010 82)⟩,⟨Z1223,(R u63 Z2821 63),(R Z4138 u112 112),Z1223⟩⟩,⟨⟨Z402,Z1514,Z3325,Z402⟩,⟨Z786,(R (R Z2010 u111 111) u119 119),(R Z3957 u78 78),Z786⟩,⟨Z1070,(R Z2616 u179 179),(R Z4047 u91 91),Z1070⟩,⟨Z1271,(R Z2934 u185 185),Z4165,Z1271⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
