import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 131956831289446) (lf 548875) (lf 548875)) (lf 6912663591) (lf 4058707078566841499662) (lf 7986798679)) (node (lf 2080497675) (lf 7583703057) (lf 14430052505) (lf 3293443)) (node (lf 118207768879251) (lf 66524279136281) (lf 106994141352965631956762658) (lf 10201096216)) (node (lf 8117414157133615890572) (lf 4094107697) (lf 130307900154029) (lf 102266795671606))) (node (node (lf 10134560903) (lf 11342766217) (lf 132505178546321) (lf 8389615675)) (node (lf 97316511015049) (lf 133602945179827) (lf 14161633435) (lf 3309875)) (node (lf 7896026202252887867526) (lf 1116994424494424216) (lf 4353927053985891008550) (lf 10469621788)) (node (lf 18144022470681) (lf 14228750536) (lf 909415) (lf 12483076154))) (node (node (lf 900812294652559497) (lf 129204227498123) (lf 16309182611) (lf 139104127525053)) (node (lf 5570453523) (lf 12416622771) (lf 16980353237) (lf 3342691)) (node (lf 32437673631771) (lf 103916399648939) (lf 136904835915945) (lf 117658348077086)) (node (lf 6509830161) (lf 13490512009) (lf 134706483716275) (lf 16912449603))) (node (node (lf 13624369291) (lf 15906349229) (lf 65426780905495) (lf 909407)) (node (lf 17044108140563) (lf 531455546046595094) (lf 6376054863) (lf 102264245534736)) (node (lf 12550627475) (lf 8389107757) (lf 130307900334251) (lf 14362001443)) (node (lf 811043) (lf 7315497035) (lf 139104664576181) (lf 136353804124246)))) (node (node (node (node (lf 1335431) (lf 131957099724906) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 53331750412365) (lf 2039929)) (node (lf 43432789794823) (lf 132503030833297) (lf 16711852185) (lf 3277079)) (node (lf 100615582834823) (lf 8120639529) (lf 133056343859362) (lf 10201374744)) (node (lf 17044242358287) (lf 70372771168304) (lf 139104127393965) (lf 123157516910646))) (node (node (lf 13355835527) (lf 12416524425) (lf 1080978823225868432) (lf 13946297033705831350330)) (node (lf 114910844690577) (lf 133603213631667) (lf 14765605018) (lf 3178821)) (node (lf 10268893333) (lf 33539064422427) (lf 127558852821190) (lf 126454307012636)) (node (lf 2214846489) (lf 127008023060679) (lf 132507057660081) (lf 133053390143546))) (node (node (lf 5033287691) (lf 1053936882281627786) (lf 7852433491) (lf 139104060407996)) (node (lf 12013723795) (lf 16443187381) (lf 16980353181) (lf 3342709)) (node (lf 10404098780955983101962) (lf 12550758555) (lf 132506789159081) (lf 128653464518686)) (node (lf 88521357598865) (lf 1908937) (lf 134156727894194) (lf 15435874382))) (node (node (lf 95117487743115) (lf 3288653839) (lf 4353854987594686316566) (lf 8658067553)) (node (lf 47832447000599) (lf 12282388647) (lf 576514084926357584) (lf 123154966773776)) (node (lf 88521223397517) (lf 139100906021045) (lf 129758144512170) (lf 15435874339)) (node (lf 1859747) (lf 15906480331) (lf 139104664330421) (lf 128657893703776)))) (node (node (node (node (lf 89070240874630) (lf 133057014022256) (lf 89070240874630) (lf 89070240874630)) (lf 1035920284480454790) (lf 62127843434513) (lf 576527280676700216)) (node (lf 87420906365063) (lf 1466419) (lf 16711753881) (lf 3195173)) (node (lf 118208171532435) (lf 136901614297269) (lf 893029) (lf 133051108442136)) (node (lf 423355409148067854) (lf 581699) (lf 7584211051) (lf 131953610063926))) (node (node (lf 7305658333200028598407) (lf 1400875) (lf 12470512450370236071954) (lf 68727731888189)) (node (lf 7674638256168252850316) (lf 8929061901273753084066) (lf 53332555767837) (lf 3244363)) (node (lf 12416393367) (lf 67623924883483) (lf 1908841) (lf 136349911810076)) (node (lf 6509830175) (lf 117661167575174) (lf 132506722107568) (lf 14362001475))) (node (node (lf 9597722763) (lf 11879686315) (lf 14295916693) (lf 1056887)) (node (lf 14161436819) (lf 9002857885867424759956) (lf 123709890863261) (lf 3219847)) (node (lf 102814874558611) (lf 4094124085) (lf 1117024664621220008) (lf 138549069316126)) (node (lf 123705863938201) (lf 12175328511995280900106) (lf 2007157) (lf 16643981390))) (node (node (lf 112711552868493) (lf 60476361097230) (lf 118211594469526) (lf 1056889)) (node (lf 30238650327047) (lf 828762948696850582) (lf 576514084926259232) (lf 133050571571216)) (node (lf 103914386186389) (lf 139100905971869) (lf 1941613) (lf 16107044899)) (node (lf 1482915) (lf 14027432077) (lf 1135043461982617780) (lf 138553498501216)))) (node (node (node (node (lf 4764852231) (lf 138554706460786) (lf 4764852231) (lf 4764852231)) (lf 3825606697) (lf 123709085556881) (lf 16712016057)) (node (lf 86871016292486) (lf 32439284424723) (lf 1117015867118911640) (lf 3162407)) (node (lf 118209782210711) (lf 136901614280857) (lf 65427854647335) (lf 10469269532)) (node (lf 10671579279) (lf 11953940565911115726914) (lf 7449960551) (lf 12482797626))) (node (node (lf 110511187370119) (lf 7181131819) (lf 14295916691) (lf 4722929499900524331068)) (node (lf 1812127763) (lf 1482805) (lf 15101305045) (lf 3342675)) (node (lf 6789122479188201341064) (lf 549471593488007194) (lf 136905372803303) (lf 100066161770526)) (node (lf 2214830097) (lf 7047094345) (lf 4501537042520553046066) (lf 15704342595))) (node (node (lf 10403045515) (lf 12685025453) (lf 16443482325) (lf 1007727)) (node (lf 117108525703317) (lf 65424633258023) (lf 9298167940976408625308) (lf 85771570872336)) (node (lf 12550643867) (lf 68723570860061) (lf 4501501009324950700074) (lf 12483584058)) (node (lf 1008894837821505688) (lf 128656552321162) (lf 139104933028083) (lf 126458199326806))) (node (node (lf 1171471) (lf 401453) (lf 15101255881) (lf 3162371)) (node (lf 84022336846697872777953286) (lf 3825655849) (lf 123709823778976) (lf 86871619387416)) (node (lf 8117288054694580748428) (lf 1532087) (lf 132507057873101) (lf 16643981347)) (node (lf 98967590600866) (lf 8707854109071898132620) (lf 8121147447) (lf 16241279077))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133056342933606) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88859811120682653817520134) (lf 4058707078566841466894) (lf 7986798647)) (node (lf 43432789794827) (lf 7583703085) (lf 16711868569) (lf 3326211)) (node (lf 87421443301511) (lf 3825639449) (lf 106994141370980030466244642) (lf 10201186328)) (node (lf 1302559) (lf 4094042145) (lf 139104396091597) (lf 12214362166))) (node (node (lf 13355786375) (lf 15637749927) (lf 132506252353681) (lf 8255332459)) (node (lf 114908697059465) (lf 102816485367955) (lf 14765670602) (lf 3211577)) (node (lf 7896026205551422750854) (lf 1531963) (lf 128108608643271) (lf 117658213859356)) (node (lf 2214846493) (lf 1630279) (lf 909391) (lf 126456320278586))) (node (node (lf 1138699) (lf 129205167022219) (lf 1089988771796639890) (lf 139104597410012)) (node (lf 10403094675) (lf 12685058227) (lf 14832803997) (lf 3309929)) (node (lf 32437539397651) (lf 103916399648923) (lf 128108608430249) (lf 123155906297886)) (node (lf 88521357631641) (lf 1712329) (lf 134706483585203) (lf 14362001486))) (node (node (lf 13624500363) (lf 15906218125) (lf 531476438915366982) (lf 576527830432464990)) (node (lf 17044108140551) (lf 531454995955236886) (lf 6376054815) (lf 9664225296)) (node (lf 12550627467) (lf 8389107741) (lf 130307900137643) (lf 14362632278)) (node (lf 1368227) (lf 6241787981) (lf 134706483601589) (lf 138552827412566)))) (node (node (node (node (lf 1204363) (lf 133056611369066) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 53331750412361) (lf 66528440393785)) (node (lf 5301723143) (lf 132503030800529) (lf 16711950537) (lf 3293463)) (node (lf 118207768879239) (lf 8120639513) (lf 133056612294818) (lf 126454038577176)) (node (lf 423355959239458838) (lf 70372771168288) (lf 1080994218401956012) (lf 12214640694))) (node (node (lf 11208417415) (lf 15637881001) (lf 1728595) (lf 2072701)) (node (lf 6493974569610265067656) (lf 133602945163411) (lf 14094516378) (lf 3260741)) (node (lf 10805780631) (lf 67624059232299) (lf 127558852821158) (lf 128653330300956)) (node (lf 53328528793625) (lf 127007083520135) (lf 132506990739664) (lf 136351925076026))) (node (node (lf 2885902347) (lf 1417261) (lf 1745107) (lf 1139544861982818492)) (node (lf 14161207443) (lf 12685058197) (lf 139103322218709) (lf 3252619)) (node (lf 87421711769747) (lf 102816351084699) (lf 136904835670185) (lf 131951999451166)) (node (lf 123705863954585) (lf 1646729) (lf 134156727763122) (lf 15704342606))) (node (node (lf 112709673787531) (lf 7449485351) (lf 14430134471) (lf 1056893)) (node (lf 30238650327059) (lf 12282388631) (lf 436900847076114464) (lf 126453501706256)) (node (lf 103914654638235) (lf 103916399599773) (lf 129758144315562) (lf 15436374118)) (node (lf 10773348927599370633250) (lf 13758980237) (lf 1135043461982863540) (lf 131956428636256)))) (node (node (node (node (lf 1105927) (lf 136355548954736) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 62128917192777) (lf 576527280676601912)) (node (lf 79174434898054) (lf 32439284441139) (lf 1117015867253227720) (lf 3260709)) (node (lf 118209782145171) (lf 101717107875993) (lf 958565) (lf 136349643374616)) (node (lf 10805829787) (lf 614467) (lf 7584211047) (lf 133053121708086))) (node (node (lf 84122371432583) (lf 3959791659) (lf 14430150867) (lf 68727329366109)) (node (lf 7674638256168252850312) (lf 8929043885775664726162) (lf 68725987057741) (lf 3342667)) (node (lf 10805780629) (lf 549472143847866410) (lf 66528037642343) (lf 138548935098396)) (node (lf 18143888220177) (lf 126457260597382) (lf 1085497268139327664) (lf 15033172035))) (node (node (lf 10403029131) (lf 12684992683) (lf 1810645) (lf 1056879)) (node (lf 7748434236364146507923) (lf 1499191) (lf 139103322218653) (lf 3244411)) (node (lf 10537361555) (lf 4094124077) (lf 1925227) (lf 12214255651)) (node (lf 123705863938193) (lf 15772262603) (lf 68727597867123) (lf 16912449614))) (node (node (lf 774704907479523466) (lf 60476361064462) (lf 15101255893) (lf 8657969249)) (node (lf 47830836371463) (lf 1515577) (lf 15101305041) (lf 136349106503696)) (node (lf 103914386186381) (lf 139100905906333) (lf 68727060930667) (lf 16107462768)) (node (lf 1417385) (lf 15906611405) (lf 8121147507) (lf 15435874405)))) (node (node (node (node (lf 2617434119) (lf 138555109113976) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 132505178579089) (lf 136905574121656)) (node (lf 79724190736521) (lf 63225878470707) (lf 14832787659) (lf 3162411)) (node (lf 118209782145159) (lf 136901614182553) (lf 4353927054535982596166) (lf 10940022812)) (node (lf 10671546511) (lf 1679561) (lf 7449960527) (lf 12482887738))) (node (node (lf 92919001391241) (lf 90068884532266470469812234) (lf 16309215443) (lf 139104664527069)) (node (lf 5570224147) (lf 3825639475) (lf 15101305037) (lf 3318163)) (node (lf 1269787) (lf 12685107379) (lf 132506789404873) (lf 102265185058846)) (node (lf 6509830173) (lf 14027399367) (lf 4501537042520552914994) (lf 16107044931))) (node (node (lf 11476787339) (lf 11879686285) (lf 1761367) (lf 1007711)) (node (lf 954862087250813074) (lf 65424633159703) (lf 6510338135) (lf 86871082516496)) (node (lf 10671579283) (lf 4094074909) (lf 4501501009324950503466) (lf 548899)) (node (lf 319523) (lf 1679437) (lf 136905641320661) (lf 128657222615126))) (node (node (lf 2080514063) (lf 401449) (lf 16711950551) (lf 3187075)) (node (lf 84023517438318590189256710) (lf 3825655833) (lf 1859683) (lf 10939990040)) (node (lf 8117414157133615939732) (lf 1532063) (lf 132507057873069) (lf 16644333688)) (node (lf 1368103) (lf 44535523139655) (lf 7986896999) (lf 16643981413))))) (node (node (node (node (node (lf 1138823) (lf 136354877866086) (lf 1138823) (lf 1138823)) (lf 100616656707719) (lf 4058707078016750108686) (lf 7986667575)) (node (lf 5301723147) (lf 7583703081) (lf 16711950549) (lf 3350935)) (node (lf 100615985504407) (lf 8120639541) (lf 133606435250403) (lf 117657945423896)) (node (lf 18144022454287) (lf 3825606689) (lf 139104396091565) (lf 12214452278))) (node (node (lf 10134610055) (lf 12416589993) (lf 1080987069898653896) (lf 8255332411)) (node (lf 97317584773261) (lf 133603213615283) (lf 120960373571738) (lf 3277117)) (node (lf 1253401) (lf 33539064487979) (lf 128108608643239) (lf 123155772080156)) (node (lf 53328528793629) (lf 47834058006599) (lf 1974385) (lf 128655343566906))) (node (node (lf 1812062219) (lf 837764100167843978) (lf 1744981) (lf 139104597409980)) (node (lf 14161191059) (lf 16443154611) (lf 16980353229) (lf 3342701)) (node (lf 32437673615379) (lf 12550824107) (lf 136905372803273) (lf 10604027934)) (node (lf 88521357631633) (lf 15638077641) (lf 133605898215603) (lf 15033172046))) (node (node (lf 7453250302387237781643) (lf 8707709976289488486540) (lf 531476438915366934) (lf 8658067577)) (node (lf 30238650343447) (lf 12416639155) (lf 6375989279) (lf 9664315408)) (node (lf 6862900449933387776138) (lf 95509714816837451367415836) (lf 129207851638955) (lf 15033172003)) (node (lf 1400995) (lf 14027432139) (lf 139104933028053) (lf 15033213024)))) (node (node (node (node (lf 1335435) (lf 136355146301546) (lf 1335435) (lf 1335435)) (lf 819747502366670982) (lf 62128917192783) (lf 576527280676700264)) (node (lf 5301854223) (lf 97318323159184) (lf 15101141145) (lf 3244315)) (node (lf 118209782161559) (lf 94300641405253634983526424) (lf 827491) (lf 128653061865496)) (node (lf 423355959239458830) (lf 70372771102752) (lf 1135037413930401964) (lf 126456051843126))) (node (node (lf 13355901063) (lf 15637749897) (lf 63227757748243) (lf 68727732084829)) (node (lf 7674566190327676371080) (lf 133603213598867) (lf 1810525) (lf 3293509)) (node (lf 101715094462601) (lf 67624059232283) (lf 127558852591782) (lf 131951865233436)) (node (lf 2214846481) (lf 127008023044231) (lf 132506990739632) (lf 138550948364346))) (node (node (lf 5033385995) (lf 4094009387) (lf 14832804051) (lf 1139544861982818492)) (node (lf 12013756563) (lf 16443220149) (lf 123709890928797) (lf 3277175)) (node (lf 87421711769739) (lf 846779546229620890) (lf 1080992019110232232) (lf 133051511095326)) (node (lf 123705863954577) (lf 15638012041) (lf 1099011914909499570) (lf 16107044942))) (node (node (lf 95118293082253) (lf 7449485327) (lf 14430134423) (lf 8658034801)) (node (lf 47830836371475) (lf 100617327796375) (lf 576514084926357536) (lf 128652524994576)) (node (lf 121506840682651) (lf 139100906021037) (lf 1062978719843958954) (lf 15704342563)) (node (lf 1384611) (lf 14832771277) (lf 1117027414004367540) (lf 133055940280416)))) (node (node (node (node (lf 1543626759) (lf 138554572243056) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 62128917192721) (lf 16712114409)) (node (lf 86871083442314) (lf 63225610018867) (lf 1008923978503880856) (lf 3309861)) (node (lf 100615985488007) (lf 136901614297257) (lf 1892455) (lf 138548666662936)) (node (lf 10805829783) (lf 680003) (lf 7584211023) (lf 136351656640566))) (node (node (lf 110510650499207) (lf 3020251147) (lf 133605092925651) (lf 4722929499901061333052)) (node (lf 7674638256168252833928) (lf 8929061900174174208146) (lf 53332555702301) (lf 3162451)) (node (lf 12416393365) (lf 549472143847866394) (lf 108807456308923179341512744) (lf 10603487262)) (node (lf 2214830105) (lf 1646665) (lf 1990771) (lf 827459))) (node (node (lf 11476770955) (lf 11611234445) (lf 2007253) (lf 1056863)) (node (lf 86321931657363) (lf 31339772796967) (lf 139103053717661) (lf 3342715)) (node (lf 102814874558603) (lf 4094124061) (lf 67627146371115) (lf 12215148598)) (node (lf 123705863905425) (lf 13758980235) (lf 66528306159669) (lf 123159664394326))) (node (node (lf 918828891648401546) (lf 60475958411278) (lf 16711868629) (lf 1056881)) (node (lf 47832447049751) (lf 3825655861) (lf 123709890896033) (lf 138548129792016)) (node (lf 121506572230797) (lf 851282596235411612) (lf 110016824881924623227781164) (lf 16241279011)) (node (lf 1482921) (lf 14832738445) (lf 8121147495) (lf 15704342629)))) (node (node (node (lf 4764917767) (lf 11879653543) (lf 132506252353737) (lf 8389615731)) (node (lf 97316511015053) (lf 92487031301390908245950482) (lf 14832787611) (lf 3309867)) (node (lf 6715326495144419672198) (lf 833265998702641304) (lf 4353927054535982596134) (lf 100066027552796)) (node (lf 720663361889681550) (lf 1745097) (lf 909419) (lf 117660227125306))) (node (node (lf 110511187435657) (lf 102815948431499) (lf 14430134419) (lf 139104664527037)) (node (lf 3422773267) (lf 4094107701) (lf 16980386013) (lf 3162467)) (node (lf 17044376608787) (lf 12685107371) (lf 132506789404841) (lf 10603749406)) (node (lf 2214797329) (lf 1646791) (lf 4501537041969656250418) (lf 16241279043))) (node (node (lf 13624270987) (lf 15906250925) (lf 52232641470487) (lf 974959)) (node (lf 954862087519248530) (lf 531455546046693414) (lf 6510338127) (lf 10939924496)) (node (lf 10671579275) (lf 8389107765) (lf 4501501008774590709802) (lf 639011)) (node (lf 352291) (lf 5436448843) (lf 136905641320629) (lf 131955757547606))) (node (node (lf 43432789811215) (lf 401425) (lf 15101255833) (lf 3227907)) (node (lf 87421443301523) (lf 8120639543) (lf 63229100089443) (lf 100065759117336)) (node (lf 8117414157133615939724) (lf 1499295) (lf 139104127639757) (lf 16912449571)) (node (lf 3691323431) (lf 44535523106831) (lf 7986896983) (lf 16912449637))))) (node (node (node (node (node (lf 1204359) (lf 138553901154406) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 1712209) (lf 113038991888536552793096246)) (node (lf 2080497671) (lf 7583703057) (lf 15101239449) (lf 3162391)) (node (lf 118208171548823) (lf 3825541145) (lf 128658297348258) (lf 123155503644696)) (node (lf 18144022421519) (lf 32989107322912) (lf 132507057627309) (lf 117659958689846))) (node (node (lf 11208351879) (lf 15637815465) (lf 1008921229187940496) (lf 8255266875)) (node (lf 114910844559501) (lf 102816619585683) (lf 14765670554) (lf 3350935)) (node (lf 84122774184073) (lf 67624059232307) (lf 127008828350631) (lf 10469810204)) (node (lf 18144022437905) (lf 56630687948871) (lf 62129856716849) (lf 131953878499386))) (node (node (lf 2885804043) (lf 1053944578930204834) (lf 6241820755) (lf 139104597278908)) (node (lf 10403111059) (lf 12685090997) (lf 14832738461) (lf 3285391)) (node (lf 32437673615371) (lf 12550824091) (lf 136905372803241) (lf 126454441230366)) (node (lf 123705863954589) (lf 14027399305) (lf 134156727894226) (lf 827470))) (node (node (lf 86321394720907) (lf 3288686631) (lf 531476438915268630) (lf 8658067569)) (node (lf 47830836387863) (lf 12416639143) (lf 1843297) (lf 117657408552976)) (node (lf 1286173) (lf 103916399665309) (lf 129758144512202) (lf 15033720928)) (node (lf 1466531) (lf 14832738507) (lf 139104933028021) (lf 126458870415456)))) (node (node (node (node (lf 1335443) (lf 138554169589866) (lf 1335443) (lf 1335443)) (lf 1035927981128999074) (lf 53331750412305) (lf 4722911483303528562744)) (node (lf 87420906365067) (lf 131953275011240) (lf 16711950489) (lf 3178789)) (node (lf 100615985488019) (lf 101717107974297) (lf 860261) (lf 131951596797976)) (node (lf 423355959239426062) (lf 70372502667296) (lf 1135039063399170220) (lf 128655075131446))) (node (node (lf 13356032135) (lf 8560118009301034123400) (lf 12470386349580669698066) (lf 68727732084797)) (node (lf 7674638247921714299016) (lf 6863008549520194945170) (lf 68725987057749) (lf 3342661)) (node (lf 10268893321) (lf 32439015923739) (lf 127008761233574) (lf 133051376877596)) (node (lf 53328528793617) (lf 126458200129735) (lf 132506990543024) (lf 639043))) (node (node (lf 5033517067) (lf 4094042157) (lf 16443416787) (lf 1056891)) (node (lf 14161240211) (lf 16443154581) (lf 139103322218701) (lf 3187075)) (node (lf 10671595675) (lf 1548349) (lf 1117020816129196200) (lf 136350046027806)) (node (lf 88521223381137) (lf 1663051) (lf 133605831098546) (lf 16241279054))) (node (node (lf 112710479126669) (lf 60476361097254) (lf 14430036119) (lf 8658034785)) (node (lf 47832446984211) (lf 12282290327) (lf 4722803383716721328160) (lf 131951059927056)) (node (lf 86322065875085) (lf 139100906021021) (lf 129207784521898) (lf 15704809578)) (node (lf 1417379) (lf 15906513101) (lf 1135041812513849524) (lf 136354475212896)))) (node (node (node (node (lf 2617368583) (lf 136355683172466) (lf 2617368583) (lf 2617368583)) (lf 7046766631) (lf 132506252353741) (lf 16712114361)) (node (lf 86871083442310) (lf 63225878454323) (lf 1117010369560772760) (lf 3326245)) (node (lf 118208171532423) (lf 136901614297241) (lf 61029808136231) (lf 86871887822876)) (node (lf 10671579287) (lf 811075) (lf 925807) (lf 138550679928886))) (node (node (lf 92919001325703) (lf 3959775243) (lf 16309199059) (lf 4722929499901061201980)) (node (lf 1204243) (lf 8929061901273685835922) (lf 68725987057693) (lf 3277139)) (node (lf 12416393353) (lf 549472143847800858) (lf 108807751488355205353373736) (lf 10940039198)) (node (lf 53328528777241) (lf 5436416071) (lf 4501537042520553046098) (lf 15435874371))) (node (node (lf 13624254603) (lf 15906218155) (lf 1745045) (lf 1007735)) (node (lf 99516339658901) (lf 65424767508519) (lf 139103053652125) (lf 83572547584016)) (node (lf 10537361547) (lf 8389107771) (lf 4501501009324950700106) (lf 12482723875)) (node (lf 725166411895472272) (lf 15772246155) (lf 112434676557187076642734132) (lf 14362124374))) (node (node (lf 918828892453707914) (lf 1450033) (lf 14430150809) (lf 1056865)) (node (lf 47832446984199) (lf 66524279136309) (lf 15101206689) (lf 85772107743256)) (node (lf 6936696433977169445004) (lf 1135011022429913260) (lf 139104396091627) (lf 16241680498)) (node (lf 1482925) (lf 15906480269) (lf 8121147479) (lf 16107044965)))) (node (node (node (lf 9597689991) (lf 12416524455) (lf 123709085524113) (lf 8389615723)) (node (lf 114908697059469) (lf 92487031319405306755432466) (lf 14832722075) (lf 3162419)) (node (lf 7895918115861830975622) (lf 1116994424628740264) (lf 4353927054535982366758) (lf 102265050841116)) (node (lf 1318945) (lf 1745101) (lf 7449927759) (lf 123157785346106))) (node (node (lf 900812294652502150) (lf 129205167038635) (lf 133605092909203) (lf 139104664395965)) (node (lf 5570256915) (lf 7852236853) (lf 15101304989) (lf 3309923)) (node (lf 17044376608779) (lf 12685107355) (lf 136904835915977) (lf 10603839518)) (node (lf 6509830169) (lf 15638012103) (lf 134706483716307) (lf 16643981379))) (node (node (lf 11476885643) (lf 12684992653) (lf 47834326425623) (lf 974943)) (node (lf 1237015) (lf 531455546046693398) (lf 6510338079) (lf 100065222246416)) (node (lf 12550660251) (lf 4094009373) (lf 130307900334283) (lf 1335374)) (node (lf 417827) (lf 6241755211) (lf 139104664576213) (lf 133055269191766))) (node (node (lf 5301739535) (lf 925745) (lf 16711868617) (lf 3260675)) (node (lf 100615582834835) (lf 66524279136297) (lf 106993846205060452603936802) (lf 102264782405656)) (node (lf 8117414155484147122316) (lf 12483739806) (lf 139104127639725) (lf 16912769148)) (node (lf 3691307015) (lf 4058707078566841499718) (lf 7986896951) (lf 128658296356966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10342ca84dd07fd 0x207e1e183a0903b 0x2002410c5f50a35 0xe3a411c5a10b2e) (w 0x804290482584fa 0x1f9c29987ee904f 0x20ae143838e9053 0x1262416c2fd0c1d)) (q (w 0x1414294482f8786 0x20ce24083a09063 0x13c241ac30b071d 0x198a41bc1b109be) (w 0xbf416e48398b26 0x20f611185509077 0x9ba41fc3e5103d 0x101c27848418402))) (q (q (w 0x211613f838e9087 0x1f62423c3550e59 0x1f82424c5f50bee 0x212e42488050c02) (w 0x21362fb86050f29 0x21343f085f90f0d 0x17d42fc878c909b 0x1e543018804909f)) (q (w 0x8e4138484f909e 0x1ba2429c73b10a3 0x1e7a42ac1b1035a 0xab4008485789e2) (w 0x1b3c34f485983ce 0x7ac14e868f0d3f 0x216e1ab8388853b 0x9ba42ec2c90be1)))) (q (q (q (w 0x14cc309485f84fe 0x218e195827490c3 0x6ac432c0e5031d 0x21a616082ae90cf) (w 0x21ae12982570c89 0x16aa436c3570715 0x112c41f486f8aee 0x12a4253887189f2)) (q (w 0x21d62ec85ca90e7 0x4e243bc7630021 0x19dc3a148798626 0x54c0ab801090f7) (w 0x21fe33b879e90fb 0x220633b866b0fe1 0x21f60ac875910f9 0x42441c77f0021))) (q (q (w 0x1d6400847678ece 0x133c26583a08eb3 0x20ce23b8832910b 0x1f52443c4bd10e5) (w 0x1f0a444c4dd09c2 0x1d02445c73f09c6 0x222e44584e509c2 0x12f427c883f0945)) (q (w 0x1f8c2fb881a911b 0x17b41f78642911f 0x17e43c248918742 0x18143a048938fa2) (w 0x1d5400848958e72 0x1e1c17e87e08eab 0x226626283a0912f 0x226e3c482fd0fdd))))) (q (q (q (q (w 0x22763ea85f70fdd 0x7e244fc61d0c6d 0x1aa41cc47638ec6 0x1dfe3bf81f89143) (w 0x228e3ce85f70f55 0x22963a085f70e9d 0x229e23e848f1099 0x22a639c85f90e9d)) (q (w 0x22ae3a585950e7d 0x1a160f586850d2d 0x1a5e3cf84db0f39 0x22b63c485f90fdd) (w 0x15a2457c5d90b91 0x19c43a748b18a0a 0x22d633887e09167 0x22de3ee85390fb1))) (q (q (w 0x22e633686730fdd 0x1fba45dc5830b5d 0x1cfa45ec6770ce2 0x1d2245fc7470b3e) (w 0x1cea460c73f0b36 0x1874310874d0552 0xd5439948c38ea2 0xd543d448c586ae)) (q (w 0xd8c40748c78e5e 0x13943e848c98e56 0x1d7c00848cb8e9e 0x1d3427e87488ebf) (w 0x233e2638178919b 0x842468c5870b55 0x88c2d8421183c6 0xf142a748d3843a)))) (q (q (q (w 0x1f7a46ac5af0b5a 0x1ca246bc6010bf6 0x23663d187470282 0x22e43f5866f1025) (w 0x236e1e485b09173 0x167440448dd8786 0x15ac28548df8b2e 0x16743f448e180c2)) (q (w 0x94c130856a91c7 0x239e1f7858e91cb 0xe2a474c5d30c21 0x8e419b48eb86c6) (w 0x20921acc35911db 0xa6c19a48ef8caa 0x23ce11588d491e3 0x16b447ac3ef0b19))) (q (q (w 0x7dc18f48f78b62 0x70447748f983e6 0x23f621983a091f7 0x218247fc27704e1) (w 0x8e413a49018caa 0x1b3c33c49038cc2 0x7ac001868f120b 0x2426298860e920f)) (q (w 0xb7a485c0e505c1 0x117632d85bb08ba 0x1984486c27d04e1 0x19ec33c8002921f) (w 0x19ee2b986388cf3 0xb82488c15b0ecd 0xbec17049138602 0x245e44b838a922b)))))) (q (q (q (q (q (w 0x21b248cc2770719 0xa4416f491b8caa 0x247e1a7838a923b 0xe3a490c1fb05c1) (w 0xbf4389492384ee 0x78c107492585f6 0x249e11c87aa841f 0x24a63f684dd0f9d)) (q (w 0x24ae3c484dd0f09 0x24b63f784dd0fa1 0x24be3e984dd0fe1 0xb82498c15f094d) (w 0x80413a49338402 0x14260f48508926b 0x24de02f80610add 0x24e602d805d0add))) (q (q (w 0x1f0a22ec5d308b9 0x9ca49dc7c509b6 0xbf41c7493d8402 0x250617e88fa927f) (w 0x1cfa4a1c5770ad1 0x1d0a4a2c4dd09be 0x25164a287c509ca 0x19544a3c3550715)) (q (w 0x252e14d82dc9293 0x9ba4a6c5770c85 0xa6c2de494f8502 0x2266260889892a3) (w 0x222449d49538946 0x58421e84aa9113 0x255607282de9277 0xa6c16f49578602)))) (q (q (q (w 0x256e2e8864692b3 0x190a4aec161094d 0x14824afc649059a 0x13743af49618cc2) (w 0x16a42c549638ece 0x259e29d85aa92cb 0x19224b4c34f0719 0x13743e4496b88b2)) (q (w 0x1b3c35a496d8fce 0x25be2e987d28d6b 0x20aa4b8c5310c25 0x1794323482b8caa) (w 0x9fc13e86ee92e7 0x240632f890092eb 0xe824bbc23904dd 0x112c1d04979877a))) (q (q (w 0x25f621d84aa92f7 0xe824bfc4bb0951 0x12ec25149818976 0xac01784709307) (w 0x261e22983a0930b 0xe824c4c3ed0786 0xef41d9498b88f2 0x16bc113854e931b)) (q (w 0x11541d0498f8b56 0x264e03083d89323 0xdd24c5c4731315 0x71c27c499584b2) (w 0x266622984a6932f 0x122c1d0499b8742 0x267e2e985b6933b 0x129a190c1f30641))))) (q (q (q (q (w 0x11341d049a187ce 0x269625d898a9347 0x128a4c0c4b91301 0x1fc13849a78896) (w 0x26ae4c484a89353 0x424d6c2c10639 0x174430846fb8df6 0x1aa24d8c5cb135f)) (q (w 0x1aa61cc8003120a 0x24161498299120d 0x424d9c2cd0be1 0x10741d041ed83da) (w 0x26de1408272936b 0x190a4dcc3c309f1 0x13843ed49bb88aa 0x138437249bd8f96))) (q (q (w 0x13843e649bf8dce 0x19541c749c18fba 0x1f2c26e87e89387 0x271e1de83b0938b) (w 0x12a24e4c41509e1 0x171a4e5c4c507a6 0x10dc25389cd88b2 0x27461aa838c939f)) (q (w 0x129a4e9c64f0715 0x193c27649d5897e 0x12f432349d78cb6 0x276e1de847093b3) (w 0x2776312843b1021 0x62a4efc65b0315 0x268425549e18276 0x3341a181649343)))) (q (q (q (w 0x138c073818a93c7 0x279e15485ce93cb 0x14b24f4c5f30cc5 0x171a4f5c3c50776) (w 0x98432149ed8a0a 0x129c4c984a293df 0x23ae33588ea9327 0x16324f8c6710715)) (q (w 0x19d433149f387e6 0x27de2e8860c93eb 0x27e62ca840d0801 0x187c2c885730aad) (w 0x8c1e0803e93f7 0x27fe29c85b093fb 0x280624684870741 0x26d24cec4851339))) (q (q (w 0x9744f949b5882e 0xe82501c5b10b56 0x281646e85ad0b0e 0x62a503c07d0319) (w 0x7c01f4a098282 0x198a00fc0b50162 0x17d43314a0b8b46 0x283e2be8566941b)) (q (w 0x119a508c2a90b91 0x103c2004a1381d2 0x285e03e818e942b 0x14aa50cc0f50315) (w 0x28761038a1b8a7a 0x146a50fc40b09e1 0x12b42764a218a62 0x289610e82109447))))))) (q (q (q (q (q (q (w 0x2792513c4b709d9 0x1abc1cc4a298276 0x28ae31086628d5f 0x7e42c782091435) (w 0x208629988209437 0x13ba516c1bf0715 0x90c42c4a2f880e 0x28ce33386629463)) (q (w 0x28d61f983e90945 0xcca51bc40d09d1 0xe9c2314a3986ae 0x28f62bc899c9477) (w 0x14aa51fc2e50b91 0x1722520c541040e 0xec2521c5dd0542 0x14a4522c52b005e))) (q (q (w 0x14a441e852e948f 0x29260df84f0907b 0x260a525c5d90c85 0x2264525498387a6) (w 0x177415085ca949b 0x11c40868498949f 0x1ab6356839894a3 0x17c2529c3d30945)) (q (w 0x29562e385cf058a 0x254a52bc1b50715 0x19b43064a5987a6 0x14da52dc5330bea) (w 0x85e28d8521042e 0xb7a29bca210b55 0x58c2554a2181ea 0x297e260864294bb)))) (q (q (q (w 0x29862ef84cb0c85 0x190a531c45309f1 0x94c1224a65910a 0x18545234a678682) (w 0xf4c1d04a6988f6 0x29b629c85aa94d7 0x27c2537c6011475 0xbec1c74a718616)) (q (w 0x141e0f4850694e7 0x83215ac1e70569 0x7a4285420d83c6 0xace0f382b28a17) (w 0x91a122c1e50489 0x794124424783ca 0xade0f382b68493 0xaba158c1e70561))) (q (q (w 0x79c43442af83ce 0x299e0f38a6690d3 0x20da29ac50f0a69 0xe4c1e848378cee) (w 0x8ee0ee823a87a3 0xa7a2ebc5130bad 0x14442ba429f83be 0x10c61ca84308a23)) (q (w 0x80a217c395085d 0x784280420383b6 0x13fe0f084fe8a03 0x219a281c1e10a05) (w 0x19cc4e4457589be 0xa760ef829c90cf 0xd6222ec5f708b9 0x7a447043598c42))))) (q (q (q (q (w 0x272626d846691c3 0x13c253ac67709d9 0x13945034a7789ba 0x137e26f818a940f) (w 0x198a430c66f10c1 0x2450d4a798c0a 0x1a0634080029437 0xa341c6830005)) (q (w 0x19fc001467d8cfa 0x19fe34781ea8007 0x7aa347c69103d5 0x1a540f546918d26) (w 0xe66355839883d7 0x18a2303c6cd0c0d 0x1b5431446938da6 0x1a5636786bc8c53))) (q (q (w 0x1a62343c6cf0d0d 0x1b3c34d46998d9e 0x1a3e368868e8d37 0xa33ec6cb0cf9) (w 0x1b1c34840038d8e 0xe6636383988d23 0x1a02345c6bb0d15 0x1aec35646818d76)) (q (w 0x1a0e35386828d57 0x420f1c1e30021 0x7a400841f183e2 0x7960f2801083d3) (w 0x420f3c1e70021 0x1cdc00841ef83de 0x1ab63b580108d4f 0x4235dc7770021)))) (q (q (q (w 0x1c6c00846bd8ee6 0x1b2e3bd80108d8f 0x42366c76f0021 0x240fc40118dba) (w 0x3600681f88013 0x1402007c00f03f1 0xe5c27f41f9872e 0x14061cb850289ff)) (q (w 0x13fa0fcc50d03f1 0x143428044ff8a1a 0x140e1f789648a03 0x20ea367c66b10b5) (w 0x138c50c46d18bf2 0x1b5626e89f88da7 0x238236ec59710bd 0x6bc503471b80be))) (q (q (w 0x1dae32c88628e6f 0x284a3b7c5f510c1 0x138453747738c0a 0x1dee34b88568eef) (w 0xaba41dc42b08c5 0x153c2d848578416 0x216e2c6825d03e6 0x217e006800903cd)) (q (w 0x16ba430c30b128d 0x160c532486387e6 0x25962c1898e91c3 0x1a824fcc3570719) (w 0xf5425446a18d02 0x13e40e584969427 0x29be07484649433 0x173a4e6c44d1399)))))) (q (q (q (q (q (w 0x163253dc5c9089e 0x16362d585b104ba 0x282253ec30b0715 0x9842c54a7f81ce) (w 0xd843424a818c8e 0x2a0e0e984f886c3 0x16ba542c4d10832 0x37c0ce4a879246)) (q (w 0x2a2e0d489e49513 0x16c2501c5391405 0x63a546c5391232 0x189c3314a8f81ea) (w 0x14f412c828c9523 0x160c2d585af0c92 0x19241a789f09527 0x4ec21584a6952b))) (q (q (w 0x2a5e07389e508ca 0x128a514ca291341 0x10fc2384a9987ca 0x2a761d684709537) (w 0x198a54fc4fd0b6d 0x39c2324aa18b2a 0x2a9622786469547 0x163a553c36f0c8d)) (q (w 0x2aae2b78aa984ae 0x198a556c5f311d1 0xd5c4f84aaf8c4a 0x39c0c74ab18616) (w 0x2a0654086429567 0x4ec2534ab58bca 0x2ae609d84a8956f 0x17943214abb879e)))) (q (q (q (w 0x2afe09d86d2957b 0x17b2560c2cd0c91 0xa42384ac3859a 0x190c5618648958b) (w 0x2b1e0dd8a749587 0xe8210dc21b0a69 0x192426bc4d509ae 0x16bc12c86488a6b)) (q (w 0x2b2e22989ba9593 0x14ec2944acd9586 0x16e2568c3a9159f 0xea42944ad389f6) (w 0xefc1dd85aa95ab 0x16bc1e285ac95af 0xeb4105852e95b3 0x2b762828a5495b7))) (q (q (w 0x171a56fc5050acd 0x81c2964ae1886a 0x2b862ef8ae095c7 0x1722572c3a90a59) (w 0x14b2573c2a10bc2 0x5434145438a86 0x2ba620183ff0092 0x118c23380bb0861)) (q (w 0x10c457486b895d7 0x10c623184670176 0x184235cc83b14a9 0x10ba10dc60d0436) (w 0x3062dc85b70182 0x15e4217c3d30acd 0xeb4085847095db 0x2bc61f580ac95df))))) (q (q (q (q (w 0xe2a54ec11b1539 0xbbc2964af38362 0xbbe1d4853b13b6 0x19e257ac2530489) (w 0x55c4be4af78086 0x2bee1eb84a895f3 0xec1174afd82c6 0x2bfe1d5852e845f)) (q (w 0x40c0a780910339 0x12a402f856e9603 0x2bfa582c3d71607 0xefc2954aff8416) (w 0xcfc3244b078a5e 0x2c2e20684f09613 0x95c586c0630491 0x2c461a18648961f))) (q (q (w 0x2c4e1e183c910dd 0x2c562f082a50b91 0x110a58bc0d501a5 0x260c58cc4a9019e) (w 0x2c6e1cf84bb07a6 0x20c258ec9b509f1 0x11cc58e4b1f877a 0xe6c29d858c9643)) (q (w 0xfbc1cf8ac29647 0x2c9e2c18ac2964b 0x33c594c3d90951 0x2cae4c984430016) (w 0xf4c596c4890741 0xe2a597c4910952 0x130c1d04b3185e6 0xfcc5544b33898e)))) (q (q (q (w 0x2a32554c5670ade 0x10342774a2f945e 0x155e3198556951b 0x190a319c02f0419) (w 0x18cc2944b358b06 0x106c2d546338a56 0x15141d04b378af2 0x11fc23a83a09673)) (q (w 0x160402f82449677 0x20da2c0c5670ade 0x14fc56a4b3d881a 0x14a41de8a4695ab) (w 0x2cb62488b2c967f 0x10ac55bcab70da5 0x2d0e2bc85aa9683 0x192258ccb190945))) (q (q (w 0xe82472c57f11ca 0x2d1e3248b458afa 0x3025a4c153094d 0x85c1d383fb0aae) (w 0x179c188861a8183 0x155e1e98a0e87f7 0x2d2e2bf836d0c91 0x179c5a6c3690c8d)) (q (w 0x2d4607389c8969f 0x2d4e4e5857d1611 0x19225aac2cd0bdd 0x2d662bf8b5786e6) (w 0x21ba5adc2510519 0x6fc53a4b5d936a 0x2d0e4da8b4296bf 0x28ba5b0c4410b9d)))))))) (q (q (q (q (q (q (q (w 0xf0c5914b6386ae 0x2d9e29c850696cb 0x2cea5b4c4c51495 0xe825b5c43b146a) (w 0x12b455c4b6d87da 0x2cec5b58b6896df 0x2dae2c2864496d3 0x2dc61d085831495)) (q (w 0x2b525b9c4371132 0x1408e4b758a0a 0x2de6113854c96ef 0x190a5bdc5790741) (w 0x95c1224b7d9312 0x2ad655a83a096ff 0x2af644c8abd0741 0x2b0a5c0cb330951))) (q (q (w 0x124a5c1c3a10afa 0x2e162bb8b131596 0xa7244fc5d3113d 0x9c1064b878576) (w 0x2e2e1f389869713 0x129a5c6c3c91079 0x176c2e34b8f819a 0x16aa5c9c4351723)) (q (w 0x10dc2e34b9587d2 0x2c4c56583a0972f 0xe7c2494b998aee 0xf242494b9b8736) (w 0x216e1f4885a973b 0x263a2c6cb950b19 0x17442e5485b90b6 0x2e7e2bb8ad8972b)))) (q (q (q (w 0x2d225d0c439094d 0x8742964b498882 0x2e365c685289747 0x832593c39f164d) (w 0xc5430d4ba5843a 0x16fc41e4ba78a82 0x2eae0a5819c9753 0x198a5d6c4bf09f1)) (q (w 0x141c52a4baf9096 0x11ec25d8b189763 0x22145c14bb3933a 0x2ed624289b49707) (w 0x13e45dbc48b1109 0x2eee30a86429773 0x2ef61d083f30b55 0x16aa5dfc0df05bd))) (q (q (w 0x264a5ddc5831776 0x2f0e1d08bc18896 0x186c2f7c4550bdd 0x2f1e25b8636978b) (w 0x1d228ec4fb0a39 0x141441e4bc987d6 0xac06581e29797 0x2f3e51184a6979b)) (q (w 0x1d525e8ca230951 0x12dc53a4bd38296 0x2f5e185879497ab 0x2f4a5ecc5050add) (w 0xa1c1c64bd3829a 0x2f76310878097b7 0x63233dc61f0cf5 0x9fc1c64bdf811a))))) (q (q (q (q (w 0x5140a3868297c3 0xc141ae838a97c7 0x9e413d867e97cb 0x134426683a097cf) (w 0x22ee20d88ba97d3 0x2fae13c827b03d5 0x1d525f6c5fb155d 0x2e925f7c00f001a)) (q (w 0x245f74ba5804e 0x2fc62cf878497df 0x1e325f9c455172d 0x16543c24bf197e2) (w 0x9f44fc4bf58f22 0x2fe62828bf297ef 0x128a5fdc2c30c8d 0x191a5fec4a9019e))) (q (q (w 0x2d0c4ce4bff86e2 0x101c41b4c01890a 0x30162d187849807 0x2802603c40f14ed) (w 0x30c0c04c09950a 0xf3400f40c382fa 0x1922605c0b5045a 0x2aaa606c25904ba)) (q (w 0xe82555cadf0a0a 0x2fe459f8c0f8792 0x17742e44c118a0a 0x9642d74c13854a) (w 0x305e32a838a982b 0xbec44d84830e0d 0x4dc11480409833 0x8a611c8558826f)))) (q (q (q (w 0x22642534c1b8ae2 0x307e0fd852e983b 0x9ca610c6410699 0x13ec2ae4c2383f6) (w 0x309e2b88558984b 0x30a61c6834f0c89 0x1572490c9210a59 0x8e44874c2b8472)) (q (w 0x30b61f28426921f 0x1954617c2fb0715 0xb7a619c3551863 0x3240f34c3585f6) (w 0x12a42268b6c986f 0xb141574b6d8956 0x30ba61cc5cf0b8e 0x26342384c2f86aa))) (q (q (w 0x173a61dc43d131b 0xa6c3f68c3d8876 0xb142e74c3f8522 0x241a620c43b0b8e) (w 0xabc2e74907849a 0x30d2621c43b1882 0xa1c4fc4c358cbe 0x5740ad8962988b)) (q (w 0x26844cd4c47928a 0x312632a8a729337 0x14a429782230419 0x31360da8c329897) (w 0x1e22627c1b913a1 0x6f44154c199832 0x9f40de89c298a3 0x197c1704c5385f6)))))) (q (q (q (q (q (w 0x24460ae891098ab 0x2a2262bc4390741 0x2a2613982e100f2 0x10f462cc9db1335) (w 0x244047876718b7 0x31764a2819b1112 0x25141be8c531255 0x1f9a629cc5d0dd2)) (q (w 0x16f410084fb0a5e 0x196c32f86611512 0x3064494829b128a 0xa4238842b0876) (w 0xdf44958889004e 0x25140cd837b0f3e 0x2a2662e86e904fa 0x1c9462fc4811665))) (q (q (w 0x1e7c4448655189e 0x12a413e894506f6 0x1c1c544809300ba 0x24e62e86e918a6) (w 0x10ec4acc9591251 0x37c1bd879f0cbe 0x2224083870705f6 0x2a264a2837d1256)) (q (w 0xdf4495865f12b1 0x25664a2837b0f3e 0x8e44ac8c251885 0x12ac1e783d7138a) (w 0x1c1c4b182fb1512 0x37c08b81070222 0x196c3308093033a 0x1e7c1be892b1112)))) (q (q (q (w 0x2582049c94506f6 0xcd24acc2010cbe 0x25b44ac84fb187e 0x196c23883a3075a) (w 0x24a24acc92b1112 0xd544ac843b11e2 0x53c62381970e4a 0x24ac3cf80930276)) (q (w 0x251432d837d06f6 0x2dfc2b340939112 0x6644a249598ade 0x258e1e4852c92c3) (w 0x15bc1f985090742 0x23ba544c4a90ad6 0xf4c4198b3b124a 0x8c411c89c51512))) (q (q (w 0x9f413884330876 0xa437284710382 0x1e43308091004e 0xdf449584db0f86) (w 0x25144b0837b0f36 0x1c0a330c09309ba 0x24b649689c58906 0x1f0c47d894105f6)) (q (w 0x1b9449584dd09b6 0x316421e875f011e 0x1f0c4a2837d0cc2 0x258404984db09ba) (w 0x1bea0cdc9450336 0xe3a330c7050222 0xbf449648fb912e 0x6ec4a4892d85f6))))) (q (q (q (q (w 0x1374495879b0e42 0x53c1bd837d0126 0x25064a2819b033a 0x22224b0c3a30a41) (w 0x14b44b649419282 0xf2462a81fb0402 0x129c4d084530742 0xbec08b8c4701be)) (q (w 0x24ac08384dd0e06 0x251444481190126 0x13240be4a899282 0x11641d483a096ff) (w 0x268454483d70a0e 0x25f462185cb094e 0xa4414d89290876 0x1c0c1bd879b186a))) (q (q (w 0x45c3af8c471256 0x37c4448119020e 0x24c26e89451282 0xd5c26487e29283) (w 0x6fc6198c310e46 0x1a5c3c38705094e 0xdec08880fd0196 0x25040ad837d033a)) (q (w 0x24c26d89450336 0x66e34d867e8127 0x24a34bc27f14e5 0x80428f4195832a) (w 0x1c0c13b8a729283 0xe6c1e488330b62 0x16bc13b89f89513 0x22641d0892f07e6)))) (q (q (q (w 0x1e6c3e68a89125f 0xdec0cf865509ba 0x10cc254837d1256 0x24c0c989ab0956) (w 0x19544974a89928a 0xdec3cf8093033e 0xdf460c492f928a 0x9dc612c38f128a)) (q (w 0x1fac49783c90b62 0x12ac21989ab1512 0x64c0cf86550952 0x3092497c9450126) (w 0x26ae049819f0caa 0x7143838c2f0e49 0x26ac13e86e90392 0xdec0cf86550f3e))) (q (q (w 0x2514049837d1256 0xe841ea875e9513 0x25b42978ad1075a 0xb724b6c1fb0402) (w 0x16f427d896d125a 0x1c82496c65b0cbe 0x25b61aa87030386 0x1e6c3e6829b1259)) (q (w 0xdec4978a8909ba 0x10cc215837d1256 0x64c62c843b1252 0xe32494c9450126) (w 0x9fc0cf869712da 0xdec32a84dd0f36 0x24a4049837d1256 0x24a413f89ab128a))))))) (q (q (q (q (q (q (w 0x24a60ad8c5a8127 0x25140ca89450126 0x65631f8b548127 0x14ba495c2390665) (w 0x266a013c0270052 0x9c2014c4710752 0x8044b0492d84fe 0x251646e83a0925f)) (q (w 0x25860a784c90951 0x2974221844d0951 0x14005812092db 0x26ae4e887228243) (w 0x9ba049c0931111 0xf3c2ad488983f6 0x117614d845c9513 0x1f9a5aac44d0885))) (q (q (w 0x10dc60e4c258402 0x2a9460e4c318742 0x14aa552c39d0982 0x6f46244c338a72) (w 0x30fe26884f8986b 0xe32489c0e91225 0x6e44a44c4784fa 0x197c32a88e89893)) (q (w 0x2dee46e8b7a98a7 0x197c54f4c558b5e 0xbf43674c5b8cb6 0x28462ec8a1098bb) (w 0x191a630c5450b55 0xd1419d856f0936 0x318e2ec85c70b92 0x303e4348c0f0c35)))) (q (q (q (w 0x17242e380d118c6 0xd041574c638bb2 0x19141f382c30ada 0x318a1a0c57d0c86) (w 0x171c068834117e6 0x163a1a0c5d90b92 0xc740f982250b62 0xe8441f83c90c36)) (q (w 0x304c2b4856f165a 0x3441a08c0f068a 0x15b65f985c90b8e 0x303e2b483e90add) (w 0xec2631c6671455 0x31960028c4b08d6 0xd1415781f70489 0x15e42a68c6501a2))) (q (q (w 0xd1415781f50736 0x186c21780d1181e 0x15b4607834510d2 0xd162e485c701a2) (w 0x10be03f808d0db5 0x10bc39f807b0dc9 0x24c23d888a8adb 0x319e3398b0a98cb)) (q (w 0x1e22634c08d031d 0xd8c5f04c25984a 0x9fc1394c6b8cce 0x3d4302846498db) (w 0x25fe1e9897e98df 0x1c82537c60514dd 0x31c63cd873f0282 0x1e9c3a581410e59))))) (q (q (q (q (w 0x31d62bd856898e7 0x12a263bc6751029 0x188451c4c799552 0x1a76340869c9473) (w 0x31ee00680090d75 0x3c00680090eb1 0x2400686a698fb 0x10ac3bb4c7f801e)) (q (w 0x320e20784ee9903 0x14ba642cb070761 0x14142954c878a0a 0x17ac4b585ec9913) (w 0x103c20a87cc8bd7 0x153e1e4854e882b 0x16b24b5c9b50b61 0xfc40c04c8b8aee))) (q (q (w 0x2632646c4d109f2 0x26841ec4c8f887e 0xf2c09b4c918956 0x324e1f4898a826f) (w 0x1bc24b7c96f0f9d 0x191264ac6f50ba6 0xe9c3c24c978bb2 0x326e27e878c9933)) (q (w 0x156264ec3f30b15 0x32743234c9f89f6 0x107c1d04c9d8c8a 0x95c63f441f8832) (w 0x328e2bd856a9943 0xf5c652c1570951 0x32a61cf8426994f 0x234a10bc3a7042d)))) (q (q (q (w 0x152429585290776 0xa241458c7e9957 0x196c32784f0995b 0xe744da8b22995f) (w 0x161410e8c7e9647 0xe3a658c5ab0b62 0x29ec1d04cb38cee 0x15dc560894c996b)) (q (w 0x32de44c86489583 0x13ba65cc5390b59 0x24c20381c10cee 0x108436d841d0e86) (w 0x32ee2c28649095a 0x161465d825915b1 0x22144dd89b49977 0x13c24ddc5851976))) (q (q (w 0x24c3a18cbd8cee 0x1b6c0dc84071376 0x32ec65b83730e2e 0x1840b249bb8b0a) (w 0x1d0c0dd8cbc997f 0x1c5c4dd84230126 0x101c65d8cb706e6 0xda432249bb8b0a)) (q (w 0x19dc3314cbb8bce 0x139c0498b5e9983 0x2d7e5af86f89987 0x12b42738093165a) (w 0x33145db8742998b 0x33165a78cbb07e6 0x24c256831b16bd 0x16aa5afcbb70e86)))))) (q (q (q (q (q (w 0x26245af861b0c76 0x19dc5164b5f8a8e 0xc6c1a786f9145b 0x151c30d864705e6) (w 0x7ec2958746998f 0x198c17084670a2e 0x1d0437c82fb01d2 0x142c59d8b2d0c46)) (q (w 0x24c2bb85830e92 0x1ce433b874d09ce 0xe3413b85ac8a2f 0xd3c1b787170376) (w 0xde433b85170c92 0x2d7c66385d90a8e 0x17fc1bc87388a2f 0x331c2ec874d0a2e))) (q (q (w 0x105c5dd451796be 0x2d7c28b8743133a 0x191228bccc518fe 0x23844ce4cc58aee) (w 0x1d043008cc091c3 0x24c32185831676 0x189c2a288e10e86 0x18544a687490b32)) (q (w 0x151444c85390e8e 0x1d0a470c5170e76 0x12b42c1899d1986 0x179c30d83190df2) (w 0x31fa661c9890b56 0x2d7e4708cc316be 0x1d0c30d82f31459 0x160c596899d0df2)))) (q (q (q (w 0x28b63238643069e 0x1d1c2cc88cd0451 0x16ac658852b0ae2 0x189c51685d90a16) (w 0x166639d886f0e92 0x31943a181c11979 0x1b6c2038acb136a 0x23362cc8cad0b52)) (q (w 0x24c3a186771491 0x160c596899d0df2 0x166420388cd0b5a 0x145e5af88e10a2e) (w 0x186a2ccc5e70c85 0x145c2f38647058e 0x275a28bc8e116be 0x10841d048cd837e))) (q (q (w 0x28b60ac84a691c3 0x28fe2828a3f0689 0x1542524c4c50c85 0x186630c822b0792) (w 0x256258fc3c9163d 0x14ac10382af0016 0x95c5188c7f0a7a 0x141456f856f1556)) (q (w 0x32c601483b096bf 0x32c265ec0630489 0x32f40f98633077e 0x34415580cd0192) (w 0x282a1dfc505000e 0xabc3a888c30cca 0x10dc2e385e30bbe 0x222c45283d30742))))) (q (q (q (q (w 0xefc35383ad0756 0x18c3a7873f0a0a 0xf4c4e783a0877f 0x21641a583ab0a0a) (w 0x1a9a1a5c063077e 0x1a9a1dfc3ad087e 0x29ec53583ab0882 0x1414031834b0b9e)) (q (w 0x11041eb86a68697 0x2bc21784049187 0x282e1e7893900ae 0x8745058b8f0d4d) (w 0x15fc31d88ab18fe 0x173c52a82c50aee 0x2c1c44588c30b8e 0xeec1d483ab0782))) (q (q (w 0x15a439f83a3073a 0x32c21e0c5050696 0x282e00380cd0192 0x291c0f98c750aa1) (w 0x282c35383ad1436 0x10dc2e385e30bbe 0xe8453d856907ae 0x14141a58c0f0782)) (q (w 0x171c2f18b5e8697 0xe7c53d843515c2 0x2d1452a43c18a0a 0x14141d683bf0782) (w 0x286a1e0c34b15be 0x10dc2e385e30bbe 0x15f435c4a0b873e 0x22941d88a0b0742)))) (q (q (q (w 0x95c1d187411116 0x14141a5856f15be 0x25f402f83c08d73 0x14141a5856f0d72) (w 0x10442d8874a8697 0x2bc36d842f0806 0xef41a543c18b46 0x2b7c2a08ca08697)) (q (w 0xe845358a47181e 0x176c28283bf077a 0x9121dfc34b0bba 0x1504295802f1462) (w 0x10be1a5850518fe 0x18cc01782ab0d4d 0x10bc0f986150a56 0x17742ed83a1181e))) (q (q (w 0xef428285cf0696 0xa841a2402f877e 0x2fe453543bf8b92 0xd12217c50512b2) (w 0x1a9c1d5842f0552 0xbc2e385c901a2 0x22c2017c34b0a0a 0x290463f857f10d6)) (q (w 0x17641a085c90542 0xf5c2b743ab8a0a 0x31fc282802f0482 0x14141a582a11482) (w 0x28c46078978885f 0x14142ed85dd055e 0xd2c017800b000a 0x14142178345085e))))))))) (q (q (q (q (q (q (q (q (w 0x8841e0442f8696 0x15463f88e7043a 0x15ba02ac73f04ae 0x173c01780051186) (w 0x24a1e0c505085e 0x2aac02a839b14d2 0x18c56f89390746 0x90463f85410a56)) (q (w 0x17741d5802f0782 0x14141a5842f0b92 0x1504295821d16f6 0x18c1208adf18fe) (w 0x172453d85dd0782 0x14141a5802f085e 0x15e429d83a0805f 0x15441cd8aaa80ab))) (q (q (w 0x17741a5c5e100aa 0x31fc15085c914f6 0x18c1208adf1896 0x14142978223000a) (w 0x912120c02f1062 0xa9412243c19826 0x178c1a5442f8b92 0x158c63f83c1085e)) (q (w 0x1414297822304ae 0xd2e120802f1062 0x20b235cc3790489 0x19942e888310a62) (w 0x22a439c874f0ea2 0xf0421785e10d72 0x1414017824103ee 0x10be42b86a68783)))) (q (q (q (w 0x18542f846b981a2 0x90435c85c914f6 0xf0463f862b047e 0x20c4282852f0446) (w 0xaac62546b9805e 0x10be297842f000e 0x31fc11f824116c2 0x141429782230782)) (q (w 0x16ba416c02f1062 0x253c36d48579376 0xf343538027015e 0x15444168597078a) (w 0x1d442ec88570e96 0x10bc2e485cf0d72 0x31fc1288255047e 0x8c4120834b0782))) (q (q (w 0x1414297822303f6 0x2e32120c02f1062 0x15a401783ab0aee 0x26da12ac5050482) (w 0x24e405786db0ada 0xbc29781fb085e 0x66a1a5c5970a0a 0x11c11d82f705fe)) (q (w 0xa04137827305ba 0x312c01380af0db6 0xc8c15487391152 0x172414885970696) (w 0xe741e283cd0be2 0x1d1439a874f0aa2 0x14bc11181fb0aa6 0x7dc3a5802f1062))))) (q (q (q (q (w 0x163c131825d0496 0x9042b48255181e 0x176c5cb424b8a0a 0x20c4125853f0742) (w 0x14141208c0f005e 0x92c5fc80548497 0x9042b4802f1062 0x18843a8402f8a0a)) (q (w 0xdcc32642418e76 0xe7c214424b89ae 0xe6c5004255873a 0xd2e211856c85ef) (w 0x1d1c1d5c02f0e99 0x186c22a8b7a8783 0x151c47b43c591ee 0xde41be873a885f))) (q (q (w 0x1b6c0e087428d73 0x1bc419482d90aa 0x215e2f08bfe90ab 0x1922461c08d0f09) (w 0x10343c248e78afa 0x12fc43949398f22 0x26de1f7856a929f 0x1e12505c4d11401)) (q (w 0x5041ac4a1b89ca 0x17a62f483a086b3 0x2642518c59d10a1 0x262465b864707de) (w 0x53c5bf49918786 0xd540dd838c94d3 0x13844d287869557 0x40c3aa4b458126)))) (q (q (q (w 0xdd43244b5f81fa 0x13e21fbc3f700de 0xe7c24a4b7b839a 0x9742814b7f8736) (w 0x65622c81948a07 0x2d7a02bc0571791 0x177c52f4b5f820a 0x2e3633589f894bf)) (q (w 0x227a42fc00f10bd 0x199c33d489f8cca 0x2e3e2718c6e8cf7 0x2a3a5cbc66517c9) (w 0x13746334a8f89c6 0x2a363398a8c9793 0x1dca114c6270451 0x1994556477389b6))) (q (q (w 0x2f9633a8c44955b 0x10ba5eac1bb17a9 0x19944f4442f83e6 0x19ce3398aa097ff) (w 0x18da550c4e31545 0x199c4fc4aa38cd6 0x27e63378a7c8ccf 0x28ca271c4e31565)) (q (w 0x13842314a338b22 0x2ace33784f094fb 0xfda5d9c4851765 0x22e43bd407180e2) (w 0x1dee3388a8687ef 0x25604a8005012d 0x2a3204bc4db14dd 0x167411444db89ba)))))) (q (q (q (q (q (w 0x22e63358bf68453 0x24b234bc6750d2d 0x18745ff4a6f8b2e 0x19ce26e8672951b) (w 0x27e2550c5f71541 0x187c51949f9837e 0x2d4e2628b529467 0x1c25fbc6751089)) (q (w 0x19dc5b1407187ea 0x28be33b8a2e96c7 0x1cca5ffc2570b15 0x1722622c7f1034a) (w 0x2b12633ca7b0be2 0x1c0b24ac5804a 0xd8c5514c6f800a 0x20862c988209943))) (q (q (w 0x129a016c02d0a59 0x14145224cb1895a 0xe9c53e4a459062 0x1f4c1d388069987) (w 0x33262068a76998f 0x332e2958b070aa1 0x206a666cbc90e85 0x284a667c8070a66)) (q (w 0x159a509cc311132 0x33462b48cbd997a 0x2b7c03182510489 0xb3430d4cd39162) (w 0x1ba420887c499ab 0x15a4607858e99af 0x3400786ca8ad3 0x32142974cd98012)))) (q (q (q (w 0x1f7c2e987e2990b 0xf361e6803e99b7 0x33762c285eb16d5 0x7a266fc4d11315) (w 0x3386004800d001e 0x1f3a671c00f03c5 0x2042672c6f10822 0x1a92673c8150ba6)) (q (w 0x174c3ca46918d22 0x33a621d85c68d4b 0x33ae09f813d0d05 0x19ea676c1590951) (w 0xf5c52e467b86c6 0x17ae2f5864494bb 0x33be23883bd130d 0x1b6a678c3ad0a59))) (q (q (w 0x10ac6584cf38502 0x33d61d3873e9963 0x1d22218c3a70861 0x187c67bc74d005e) (w 0xc546704cf98c3a 0x18c4be4cfb8622 0x26943824cfd80be 0x2f6e1b18bda99ff)) (q (w 0x2212680c47b0125 0x6e45ed4d0388f2 0x138467f4bdb8caa 0x198267fc0930e06) (w 0x1bea330c45b022e 0x63a087c10f022a 0x27bc323411588c2 0xce609d833893df))))) (q (q (q (q (w 0x243664d058952 0x792683c00f001a 0x1d7a684c00f0012 0x342e007800d0012) (w 0x34363e482010f09 0x343e2d0859d0ffd 0x186a688c5390c65 0x189c19b4d138bb2)) (q (w 0x23c631288f09a2b 0x252a68bc41b0741 0x1e9268cc6030402 0x200a68dc6250c46) (w 0x3943824d1d8c06 0x180c28f4d1f81ea 0x17fc16f451f8402 0x8e43c74d218536))) (q (q (w 0x19bc2774d238f02 0x3c00487669a4b 0x17fc4a54d27801a 0x1cec073879c9a53) (w 0x39c3c34d2b8dfe 0x1ab268fcd1f0dfa 0x34b6006800f0012 0x28c263dc00f18f5)) (q (w 0x8044024d2f80f6 0x10ec62c4d318f2a 0x25f41e48b8a9a67 0x101269ac43b094e) (w 0x2342024d3789ca 0xb8269cc5a1074e 0xa641714d3b81ea 0x1f1269fc0b91a7b)))) (q (q (q (w 0x2341394d41811a 0xa6c51c4d438b46 0x351603d818e9473 0x1c8c6a3c4c90c8d) (w 0x18143ef4d498fc6 0x24c3314d4b8bfe 0x168c2ce87ca9a9b 0x3546112828e9a9f)) (q (w 0x354e33a86711025 0x1d1a6aac5730451 0x342a6abc70b0352 0x125a6acc3190636) (w 0x167c2014d5b88aa 0x7dc1904d5d874e 0xd4418283888643 0x19dc4b44d5f8ca2))) (q (q (w 0x358e03d87409ac3 0xd826b2c4af0d55 0x11c11d435d86ba 0x12cc25786ae808f) (w 0x9bc023827286c3 0x12ce2598d64808f 0x80a6b2c59d0cc5 0x5e1378271002e)) (q (w 0x5a101cb070741 0x1e7200bc67f0d32 0x10343e14699971a 0x352c28287d89acf) (w 0x14143ef4d698c06 0x35ae3f0884b0be6 0x1c8a6b6c44112b9 0x35be25684b71692))))))) (q (q (q (q (q (q (w 0x18ca6b8c2311111 0x182c1c54d73843a 0x182c32b86368c17 0xcdc55d855c8c17) (w 0x35d60a386789577 0x186a6bbc2771719 0x225c4f84d798a72 0x19ac1c54d7b8fc2)) (q (w 0x12b45514d7d86ae 0x35fe3358a2a9547 0x15e46c0c3d30ad5 0x1b9c60487229b07) (w 0x6c40d681a30faa 0x35f26c2c1a90e0a 0x7ec3684d8785fa 0x14145768c109b13))) (q (q (w 0x363609d894e9b17 0x1d8a6c7c0f10cf1 0x24626c8c37106e6 0x322a6c9c7d50cee) (w 0x2b6426b4d958a7a 0x2cb26cbc5850c92 0x17444844d9987e6 0x3676338893e9b37)) (q (w 0x22626cfc6770719 0xfbc5004da195b2 0x369633a838e9b47 0x13e2555c6771555) (w 0x11242eb4da79322 0x36a636084fe8baf 0x6026d5c4851639 0x11543234dad88ae)))) (q (q (q (w 0x13e4243841e9b5f 0x36ce31387da9b63 0x1f7a6dac5d90c8d 0x16843314db78c4a) (w 0x2e326ddc6031b73 0x101c5364dbd84fe 0x9bc16c83329b7f 0xf1422a8a0485b3)) (q (w 0x1f7445b8cb91af2 0x13ec1144dc18fb2 0x37162d187c29b87 0x9d429082390a01) (w 0x1a1c07d8015003a 0xa4c14c8be70d2a 0x80416e82e11296 0x371e6bf87e28d0f))) (q (q (w 0x1e744268dc50126 0xa6469f83349b93 0x1f643018d7e8533 0x35fe2b882289a7f) (w 0xd5c33586210c6d 0x12b40a78b2e8c6f 0x6fc39187050c6e 0x370231bcb8d0376)) (q (w 0x18dc13b827f0c2e 0x14546b483450ba2 0x37146e38d4b1a7e 0xb6231bc7870fc6) (w 0xc7216cc3570c42 0x16c41f781f7165a 0x22dc65c842f11ee 0x9dc13f8dc10fba))))) (q (q (q (q (w 0x18dc3ed823905b2 0x371469f85151b8e 0x1e7404987d51b92 0x18de1bf87e30f0e) (w 0x7342118a6318a9 0x9fc13e87dd0dce 0xdfc31b86cf04ee 0x2cbe44b879d0fc6)) (q (w 0x237462ac3f30741 0x298c58e8d3f8b5e 0x1b9c0e684231ad3 0x1f74367827704fa) (w 0x8e43f182010dba 0x7e41144dc78fb6 0x298c62a8b1c9b93 0x2c8c0e684230b5e))) (q (q (w 0x9fc13e87dd0dce 0x371c3ec86cf04ee 0x18dc3c38897165e 0x2cbe3ce87e306fe) (w 0x315617d848f0e09 0x302c2d94dc78d9e 0x267424783f307ea 0x1b9c0e6842309f2)) (q (w 0x9dc13f827d0fba 0x18dc5978dc71b97 0x1e743f1878706fe 0x2cbe4a587de8c6f) (w 0x252a6e3c1fd05b9 0x371a4a5c26b0cba 0x2343e142ff85fe 0x35d60a28d749b8f)))) (q (q (q (w 0xcda6e6cb1f0741 0x3ac6c74dcf8c42 0x363e542899c81d7 0x16ba6e8c4bb1339) (w 0x28f63738423147a 0x374e27c84d11339 0xe226eac67715e5 0x180c33b89f90d0e)) (q (w 0x272c61846878b42 0x1c8c2bb814f15b2 0x9dc13f81bb0fba 0x375e33b83890716) (w 0x1f8444b8dd50d0d 0x1e1c3ea87610fae 0x1f6c148892a8d0f 0x36ea6ecc341115e))) (q (q (w 0x1e1c3ea86770126 0x322c2a28a4c9b77 0x9dc13f87dd0aee 0x2cb42be8a4c9bb7) (w 0xe2417d87050922 0x18943ed87df1bb6 0x1e743438dbb0c4e 0x1f5433b86370f0e)) (q (w 0x1f6c2bb88b08d0f 0x5413a82310472 0x1f740f5868b01f6 0x9fc13d82790526) (w 0x27e41c486d105c2 0x1f5c6e28af30532 0x18dc3c3879d0ec2 0x1e7459787d50cee)))))) (q (q (q (q (q (w 0x15743ed40fb8f0e 0x13434a81f91bae 0xcdc149890517ce 0xe2413c82670666) (w 0x16d46e28af30e82 0x1e743b087d70f62 0x7fc3ea86770c6e 0xe2214cc78703fa)) (q (w 0xa6c199868b84ce 0x1e7407d82990fbe 0x1f643ea86770f0e 0x375c0d8874081f7) (w 0x18943ef86770716 0x213407d86270fb6 0x1f5444b86870fc2 0x1f7207dc79d0c6e))) (q (q (w 0x15c413b827f1972 0x1f6c11c855904de 0x15666ec84fb0a0a 0x1f62597c5830741) (w 0x15f445845598ab2 0x24ac1188b2d0fb6 0xbec16a83330e0a 0x37142ac87870532)) (q (w 0xa663ce86370fb2 0x13fc2dc85d70b79 0x19fc34286950d92 0xb7216ac2f905ea) (w 0xccc11982d50d16 0x1f7c6a5829b1256 0x1e743b087d70532 0x19dc31b862b0f0e)))) (q (q (q (w 0xd0214cc6090faa 0x1f6c3ef82d58a0a 0x3ec14c86270c4a 0x18dc3ce86870fb2) (w 0x17246cd852a81f7 0x371433142998a0a 0x1f5442686770ab3 0x80436845d78126)) (q (w 0x14146c48b068d0f 0x15f41d086870fb2 0x132432386490bbe 0x189419387db0fbe) (w 0x1e1c3f085d70c4e 0xd54391834f0c6e 0x36d22ebc79d01f6 0x352c2ac468b8992))) (q (q (w 0x1f5433b80930d16 0x1b261aa8723069e 0x18946a485d90fbd 0xd3c1aa85d70d92) (w 0x18ac3c3879d01f6 0x27ac4b340fb8c6e 0x13fc2ea85b88baf 0x345a364c6bf03d6)) (q (w 0x5448249eb94be 0x21c0408680802b 0x352606882ae9a2f 0x16ba6c4c5df0c8d) (w 0x11400a4d9b8aee 0x1f6c11c8d1504ea 0x1f7437384231b36 0x9fc13e827b04f2))))) (q (q (q (q (w 0xe2436882e104ee 0x19c43b087d70f62 0x366a6ddc2010b42 0x9f43ee86e70846) (w 0xe246ebc27704fe 0x376e33887db1bb3 0x37762d08dd704dd 0xb84024827b0029)) (q (w 0x562ad826f04ea 0x1f7437381d31639 0x1f6a2adc27f04fa 0x19242b88ddd002a) (w 0x1d843eb87b1064a 0xd4c1a782010b42 0x36ec1aa872309a6 0x377621184f89b77))) (q (q (w 0x36ec3684ddf839a 0x19c46ec4dbb8402 0x16bc2b880149bb3 0x9e43ee86e70846) (w 0xe2413b827f04fa 0x1ec46ec87db0472 0x371433887610fae 0x3ec3f0884d112e)) (q (w 0x37663ce87870c6e 0x16ba14cc6710531 0x1a5421181f91afe 0x9f45f387dd0dce) (w 0x1f6c1c4827704fe 0x1f7c6ec81fb0532 0x1f5c148829b0526 0x36ec3ec86710ec2)))) (q (q (q (w 0x3ec3f0884d112e 0x7e63ce87870c6e 0x225c0fc892b1bb5 0x1e7431b80fb0fc2) (w 0x1f642be8dcc83f3 0x1f8442688971b76 0x134c32385df0c92 0xd3c07d83550e46)) (q (w 0x1e1c14d87df03f2 0x52149c6370f3a 0x563b087d70f62 0x7f433f86951b91) (w 0x15c414987db002a 0xa6c1928dc50c92 0x225c6dd87610fae 0xd3c3c387e1109a))) (q (q (w 0x1c8c269835106a6 0x18dc3ce81f906aa 0x177c101401581f6 0x16e43ef42038a0a) (w 0x19fc34a84ff0406 0x1f5c36881fb03fa 0x17443ed87d90ec2 0x1f6c32486470afa)) (q (w 0x2a0a149c4d31b76 0x2a2468242998846 0xc9626986490ae2 0xc9234acd1f0e81) (w 0x54149859d0472 0xd4c1aa83510e46 0x1e7444b81f9069e 0x1f8407d86370f0e)))))))) (q (q (q (q (q (q (q (w 0x114c69f4015909a 0xa4e1de852c83f3 0x12f427c8da31599 0x36d42698722864b) (w 0x1b9a682c34f06aa 0x67c0de8bb90846 0xe2433a87dd070e 0x36a1c3c48f0e0a)) (q (w 0xfbc061864d0bce 0x123c2428c8d07e2 0x134c0e38dd3133a 0x30e1a783550e46) (w 0x31540618dcb070d 0x18dc3c3879d06fe 0xe2200ac01501f6 0x189c3ed8dd70c9e))) (q (q (w 0x14142ab8c108187 0x1f6c3c382010fb2 0x18dc31287df0c4e 0x1b421c3c79d002a) (w 0xe1c0618327864e 0x543c387e1112e 0x30e31b80fb0f3a 0x292c1c3c57d1339)) (q (w 0x189c3ed80c30c9b 0x18dc25e86250fbe 0x5607d879d002a 0x1e741ab8dd50fa9) (w 0x3ee6de87dc8187 0xf5c1d08aff10ed 0x4ec55c89cf07a6 0x546b58dc7031a)))) (q (q (q (w 0x30c3f146379096 0x1f5433b8d4c8187 0x2bfe3108cc09573 0x30c62ac37d0e81) (w 0x141464240c3802a 0x32363058662990b 0xa7269fc4b317d5 0x8e4518833304f2)) (q (w 0x63c0c687db0172 0x1f0c0468aff0c6e 0x5416987d71ade 0x12b42da83050612) (w 0x18840618dc5191a 0x1f843a081b10126 0x1f543ce867706ae 0x30e00a837d0fc6))) (q (q (w 0x2bfa31bc357113d 0x1f540498dc50be6 0x30c3ef87e10f3a 0xc543b140c38fc6) (w 0x10dc5274aff8622 0x151c2a283a10ec6 0x16bc2d8857b0af2 0x94412e856a991b)) (q (w 0x19dc1ab8be09a9b 0x1d040d88b8c9ad7 0x35be3ce87d50fc6 0x35bc13b88431919) (w 0x19dc06187410362 0x210e00a80930faa 0xd5c3a082f315e5 0x1e743ea86770fc6))))) (q (q (q (q (w 0x16c42c38b3895e7 0x106c4704b398b5e 0x2fcc646cb3911c3 0x14542838a430ec6) (w 0x30c2178af31b82 0x9c413b85a5002a 0x1f6c11c890d0dce 0x2343ce8dc51086)) (q (w 0x1f72421c7410f86 0x1d040d8884317c2 0x1f5433b87e306ae 0x19dc59848438f3a) (w 0x1e743f183570faa 0xa2c1448762921b 0x9c403f86e715e7 0x2f45c34b3184ee))) (q (q (w 0x210a5c3c3370666 0x364a421c01506fa 0x35be3ce87e306ae 0x2fb26c9c06d0161) (w 0x35bc4868dc10b42 0x1e743ea86770126 0x2f8442187df0186 0x1f8c1ab87d50cee)) (q (w 0x6c462a40c38f3a 0x1f5400a80c31087 0xb2416386448187 0x27a64f487de921b) (w 0x2abe3ef85f3155d 0x35be3ef85f31571 0x2af26d1c6771245 0x235c3314dbb95da)))) (q (q (q (w 0x171c46e8b729b93 0x17cc3ef4dcb8bb2 0x344c1e48b789baf 0x36d41e484d696f3) (w 0x2fb43ef4dd99a26 0x368e1798da29bb7 0x15dc6d188f31915 0x1d8c12c8cdc91e7)) (q (w 0x15dc486822519a6 0x2b6448f8cb69b47 0x19dc2bb88f31b46 0x21143ee48f385e6) (w 0x1f5433b82f311e6 0x19dc2f08c2891e7 0x142465e89429853 0x7dc46a82771852))) (q (q (w 0x30c2bb87d503ea 0x32f66b087d49853 0x32f432484ad1a49 0x1d8c113886f080e) (w 0x30c2bb87d50126 0x7ec1784da384ee 0x1ec0c780df04e6 0x1b9c2e0837d0e82)) (q (w 0x964144894316d6 0x24c13b8da304a2 0x543ec85a10186 0x1b9c13e8cbc8b83) (w 0x25342ef83a10836 0x7cc65b837509ae 0x17046cd88d515b2 0x30c2bb88f30fc2)))))) (q (q (q (q (q (w 0x94c66e45c19852 0x250c2b38063048a 0x15dc61485c10a12 0x141457345c18186) (w 0x26ae26b89aa91e7 0x26ac614c42112cd 0x368e2bb8277051a 0x368c6cd84071a49)) (q (w 0x7d40fb8ac1095a 0x1f5433b80930f3a 0x94c65b4da38186 0x22c46ca8ad90ec6) (w 0x1562669c57719a6 0x18943ea86770126 0x368c66987df0be6 0x30c3f0879d0b82))) (q (q (w 0x170613f8cbc8ab3 0x212c6608d67195d 0x24c3ea87dd0b2e 0x15f41014caf8ab2) (w 0x1c8c26b86490c8e 0x2c1c1c6834f06aa 0x19dc3ce8763040e 0x54479850504fe)) (q (w 0x332c6b888b08407 0x141410181f30afe 0x2abc3ee827f0b2e 0x15643ee8597195e) (w 0x1f5433b80930f3a 0x3152101c7e10186 0x24c5d7455980f6 0x1e7431387d50cee)))) (q (q (q (w 0x2ae2557c7db0b3a 0x2ae62ce879d0c4e 0x13ec6b08d7f0c89 0x543ce85e115ce) (w 0x15741f08510975f 0xd4c00b4caf8452 0x2ebc3b182131b3e 0x1d843eb8ab91abe)) (q (w 0x16743f087d505a6 0x5428a879d0472 0x1b9c2ac82708427 0xd543918d970512) (w 0x54109838d069e 0x8e42ce87d50cee 0x19dc04989e90f3a 0x167431387e10faa))) (q (q (w 0x50c14e42138f3a 0xdc43918333066e 0x5416987d70572 0x16d43ce82390c4e) (w 0x14ac2b88dc28287 0xa7629e82070b5a 0xae629d84210b61 0x191432385831345)) (q (w 0xa842f081430b96 0x543ce829d0ec6 0x177c1d041438572 0x135c32486470b06) (w 0x15661a783550e46 0x50c2c289eb0b5d 0x35bc15c879d0ab2 0x9f413d82790dce))))) (q (q (q (q (w 0x189c3f0821304ee 0x2abc3ce87db0b3a 0x8e42ce80168287 0x5c184838e802f) (w 0x2f841a8835304fe 0x1f843ee86770a2a 0x1d843ce801505a6 0x1f6c55781430fae)) (q (w 0x5e06187d50406 0x15dc33b8969192d 0x1f6433b879d1bb6 0x80e20d8abc8287) (w 0x9f46cd8ad90dce 0x16842bb814304ee 0x2dac57f41438fb2 0x3724109c5d91bb2))) (q (q (w 0xe341a783550e46 0x1e7431385a1002a 0xf8436285108ab3 0xa5c114855d0d0a) (w 0x372c3ef84fd1256 0x169431587610fae 0x1e7411c86270b42 0x156413c827b04ee)) (q (w 0x1f7c27e8cae852f 0x1c8c34282130d8a 0xa5c1a7835506a2 0x8e42ac827b04f2) (w 0x50c3ed85070c4e 0x1d843eb87d90b42 0x18ac33b80150f3a 0x20fc2b541438b4a)))) (q (q (q (w 0x17943e18b310462 0x15dc4378c8b16fa 0x50c29c83fb1b8a 0xa743b14213802a) (w 0xe3413b8cb90b0a 0x5429c83fb0f3a 0x2b5c52342978fb6 0x290429487630b0a)) (q (w 0xd54391868b0a16 0xfec1098297069e 0x24c3ce81430a72 0x50e00a87d50cee) (w 0x5c0a185c10fb9 0x37646ed42138186 0x2bfc6cf83550e46 0x1f5433b80930f3a))) (q (q (w 0x376a14bc7d9002a 0x1f6414b857f192e 0x1f5433b80930f3a 0x50c3ee827f0b2e) (w 0x14fc1038292852f 0x19242f389ab0ec6 0xa763ce80150c8a 0x2cb410382930929)) (q (w 0xfec30d87630bca 0x135c4b943e195fe 0xf8429f84d78742 0xd54391829d0afa) (w 0x19dc00a879d071a 0x9fc6cf429d8faa 0x15fc511864887c3 0x24c1098297053a))))))) (q (q (q (q (q (q (w 0x1f7413f87d50cee 0x84e06180170286 0x376a14bc27f1ac1 0xe341aa87230d16) (w 0x1f7413f85970fb2 0x14462f38c9c853b 0x1a2c2858a410ec6 0xa741f083550e46)) (q (w 0x540a187dd052e 0x1e7404987d50cee 0x165c444852a8ab3 0x17060a187dd04fe) (w 0x14d62e0853f0a69 0x9bc0fd8b0709ad 0x1a2c28585350b12 0x15641f083550e46))) (q (q (w 0x1f6c11c8297053a 0x1f742cb827f0426 0x24c3ce80170286 0x210c06187d50cee) (w 0x136a00bc7d5002a 0xc2c48d40c3895a 0x1f644258db88287 0x84e3ce866b0c42)) (q (w 0x63409d89cf1b99 0x1d042828aed1b8e 0x1e7407d801506fa 0xd5c6e742978426) (w 0x10dc24b429d8472 0x2ccc43984a703a2 0xdf43a081410e46 0x1f74591829d0276)))) (q (q (q (w 0x5414b87db17c2 0x1e741ab866b002e 0x15214bc7e30426 0x16bc2d881d514c6) (w 0x1b9c18584230e0a 0x2e3445c838b04ee 0x1f6a14ec3570cd6 0x36f43ee829d1aca)) (q (w 0x84c14b87df0be6 0x1f8c3358621002e 0x222a109c7e10f3a 0x84c00a829786fa) (w 0xa7625f8a828427 0x1f8a26bc5391801 0x9f451e45358d32 0x84c00b853504ee))) (q (q (w 0x3ee3ce87e301f6 0x10dc373855b1a5d 0x12fc43984a703a6 0x345409d81410e46) (w 0xd5c00b85358472 0x3ec3ed879d0fc6 0x16bc27e8c1a8ab3 0xbcc3ee84231b82)) (q (w 0xe2c13b827f0dce 0x5c3ef8b8d1172 0x1f8c1ab866b0c42 0x1f6c2ce82130f3a) (w 0x156462a40fb81f6 0xe8207dc01501f6 0xaac5b042138a92 0x1c140e88da68ab3))))) (q (q (q (q (w 0xd3c1aa830b0e46 0x156e338838d071e 0x74c38288610e45 0x22ec21184f91402) (w 0x9fc13e87dd0dce 0x19c425e855b04ee 0x3ec00b879d0fc2 0x170625e864c8ab7)) (q (w 0x1704326cb1b1339 0x14d668285348b83 0x17942b88a891631 0x1a2e25e89d90c92) (w 0x1c8c3ec8a411b21 0xcdc55d814109fa 0x1f7c285868b069e 0x1f6c31382390a6a))) (q (q (w 0xdf43a08dc50b82 0x3ec00b879d097a 0x5200bc0150ab6 0x25c42d840fb86fa) (w 0x156e0ea8db08a6b 0x17060e3814f10e5 0x5c6c280fb0e81 0x13344da8dd2802f)) (q (w 0xf161e285ac81f7 0x133639785d30e65 0x1c72345c2fd0715 0x17f440b469985fa) (w 0x1a8414f46c58bee 0x210e13e893e8d43 0x21861c8839508d1 0x1a860ef80bd0d41)))) (q (q (q (w 0xd92444ca8f0f1d 0x187440543658d22 0xd8c39046918c3e 0x209e1d388269257) (w 0x22fa4b8c6d30f2d 0xd12017c8c1005e 0x2882460c5c30b8a 0x96465c49738c0a)) (q (w 0x23454749a384c2 0xe961d289c89357 0x1bba4e4c5a30f89 0x105620a86e5081a) (w 0x27a62d185a10f91 0x1e324f5c61f0f2d 0x1252510c6050c02 0x28f630d84530792))) (q (q (w 0x1e42541c28b0b61 0x2abe3c28a899792 0x1bf2461c8c30e71 0x1be255cc92517ae) (w 0x2bfe22d8d1f01d2 0x3422598c23f18e9 0x16142d74b61801a 0x24f62d0893c975f)) (q (w 0xc24182835f03d5 0xd7e13f8845071a 0x2f5e144828b10bd 0x306e40985771019) (w 0x1f3a422c2fd1089 0x1e4262ac7cb0c46 0x26ac3c44c9d951e 0x32f6585874a995f)))))) (q (q (q (q (q (w 0x1f324d4c27d1351 0x1b7a669c5a30b2e 0x3652682c6f305fa 0x334c68587c90516) (w 0x34262d18d4f0b42 0x345639683631029 0x1aba6afc61d0fbd 0x1d3a6b0c4b50962)) (q (w 0x1f526b2c7390d16 0x15b45474d678cee 0x25061d389409adf 0x1c8234ec69d0475) (w 0x103c41b49d193a2 0x144c287860c9ae3 0x35fe1448d928a1f 0x27c2659c1b11965))) (q (q (w 0x1b40be46318c62 0x364e1a782649b23 0x365e40a86210f4d 0x1f3a6cfc06f02f1) (w 0xdcc6c84da38c4a 0x369e51587a69b23 0x3640bc4db1902a 0x35c09c4db98986)) (q (w 0x35c1b8817a9b83 0x55c0a9875e9b8b 0x190c16683749b93 0x372e2568ac0859b) (w 0x350a493c9271019 0x8046a142d785ae 0x374e29e85b09b9f 0x1f3a6edcd311a85)))) (q (q (q (w 0x19c44224de18be6 0x378e03380ac908b 0x1d1a6f2c67517c1 0x188c3a64de78d0e) (w 0x6ec0e086d89bd3 0x1b146eb87e09bd7 0x141c10581e88d8b 0x180c2ff83c09baf)) (q (w 0x205430f88088783 0x37be17e86129bdb 0x18144134df18cee 0x37ce4c48178904f) (w 0x1cc26fac3670ec5 0xbf43e846998d32 0x180c3c34df78f0a 0x186a6fcca210fb2))) (q (q (w 0x200a6fdc31b0a82 0x235e46b87d90bfa 0x37f63a785f50e8d 0x34004800f0d79) (w 0x38060dd87209bff 0x28dc218844708c5 0x5e251bc3a7081a 0x2aa701c37704be)) (q (w 0x38160978b2d00d6 0x2d82703c58314d9 0x17fc39c4e0984a2 0x17ec3c64e0b8e9a) (w 0x34743c94e0d8bfe 0x189c6834d1d9c1a 0x189c4054e0f98fa 0x1f6a708cd1b0f52))))) (q (q (q (q (w 0x203a709c7df0c46 0x189c3e54e158c46 0x189c4064e178f36 0x189c39d4e198f56) (w 0x33cc3a54e1b8e92 0x1cc41ac874e99e7 0x1e9270ec7ab1036 0x5045034e1f8c42)) (q (w 0x189c30f87ac9c43 0x311662287509c47 0x38963c086270f1d 0x389e3d382391011) (w 0x38a63708a310dd9 0x38ae3a4861f0ea1 0x38b63cd808d0e75 0x1ffa717ca310e75))) (q (q (w 0x18943a64e318bf6 0xf061e087389c67 0x38d663e86210efd 0x38de31286211031) (w 0x38dc3d6861d0f51 0x1e042fc87aa9c73 0x2e4078869c9c77 0x17dc3e8404f809e)) (q (w 0x1a760df870e81e3 0x38f60d881bf0df1 0x38fe3c885f91025 0x390637e86030e15) (w 0x62a721c0e70e25 0xe9c4004e4598e2 0x392604684e29c8f 0x1cfa6f4cde90e91)))) (q (q (q (w 0x95c56f4cbd997a 0x31c44f24e4b97b2 0x12dc3e94e4d8e06 0x17dc3b14e4f8e42) (w 0x3c607887c29ca3 0x394e3f18601100d 0x39563ee85f71025 0x138a70fce231c3d)) (q (w 0x217c4574e5780f6 0x2fcc2a584949cb3 0x31a47224e5b9a26 0x13b42568a969c8b) (w 0x397631387a6952f 0x6ac54b4e5f9012 0x39862bb8cd0952f 0x2062731c13b09bd))) (q (q (w 0x203a348c6911c2a 0x1ffa70ace231c3e 0x12aa732c7a30c4e 0x2fcc52a49e193c2) (w 0x149e29384709ccf 0x39a63d185f50f55 0x7a2735c39f0931 0x200a736c1130236)) (q (w 0x2032737c5f30bea 0x17ec40b4e1d9c3a 0x27f64fe80ae9ce3 0x1bc4739c5f30de5) (w 0x1f3c20786f09ceb 0x39bc73888049cef 0x204a73cc6631ce3 0x37843e84e7b8be6)))))))))) (q (q (q (q (q (q (w 0x39f62fd88009bc3 0x39fe3e485fb0f9d 0x338a6d9cdb30f39 0x198a671c00d0012) (w 0x27743d34e819a1e 0x11c41de84989d07 0x162422789929d0b 0x3a1e32386490bda)) (q (w 0x1d1a528c3a314a1 0x2f2439f4e89941a 0x3a360a986ca9d17 0x100a747ce390cc5) (w 0x168433182730a32 0x28dc40342818502 0x1df43e088150fa6 0x1e7228cc8230c42))) (q (q (w 0x18743f1479d9b6e 0x36de2fe8740946f 0x3a4640086010fb9 0x34ca749c4b7113d) (w 0xf1c01f4e9582ba 0x1f4201fc0ab0162 0xf32058c6f300fe 0x18ac70f422d845a)) (q (w 0xf360838660878f 0x2bfa082c105021d 0x13846ae410f85a6 0x2bfe2708d388cc3) (w 0x184269cc6051a75 0x197c08a4d3b8bee 0x137626e8a1e822b 0x37c217fc5f905fd)))) (q (q (q (w 0x167c4134d5d8bf2 0x33760fb8cdc904f 0xb62489c5f91225 0x168c4d442d98cba) (w 0x311e0d68c469353 0x25026a2c1ad1a89 0x19bc30849418b3e 0x387e2d182709be3)) (q (w 0x31a20efc1df1209 0x17d4309490589ca 0x182e328860a98d3 0x2aea1afc67506bd) (w 0x17cc3644abb8c4e 0x10c627084308d93 0x210a74bc66f09b9 0x18044a048438ce2))) (q (q (w 0x32361448c8c9283 0x10c2095c12b1c09 0xe7465444318c02 0x38164b78a5a9953) (w 0x110c226839f1651 0x95c5b04e999922 0x191c59385e89d37 0x394466c4e9d9132)) (q (w 0x3a7e12882489ca3 0x1e6a750ccf50e8d 0x1b82751c7a3074e 0x1bfa752c6f10c4a) (w 0x3aa63888ea78c4a 0x3aae38686270dfd 0x1cca531ca63092d 0x2c72756c7510342))))) (q (q (q (q (w 0x224427c4eaf890e 0x12f45664891910a 0x3ace29487a29d63 0x1fc75ac4110cc1) (w 0x218643087b09d6f 0x1c5275cc4bd09f1 0x167c3e24ebb8ba6 0x167c3e94ebd8fce)) (q (w 0x1f4c03e84e29d7f 0x1f8c3a886f50e2a 0x1ca453f87469d83 0x29fe3ec87a30e16) (w 0x2052761c07b0dd9 0x187440d4ec58c3a 0x3b26299860c9d8f 0x262a765cbc90f35))) (q (q (w 0x3b3e21d8ecd9306 0x38ba768c43b0945 0x38be2b6874919e6 0x262a769c08d1461) (w 0x37c48244198832 0x3afe75f88069dab 0x1d1a429c8530e91 0x3b263a5874f1d92)) (q (w 0x1cea726ce4d0e7d 0x189463d4e339c66 0x18943f64ed798fa 0x18943d34ed98f3e) (w 0x3b7631287aa9db7 0x3b2c3cf4edf902e 0x1e7c31387e89d97 0x10ec1eb89e09dc3)))) (q (q (q (w 0x204c2c9880493c3 0x15a60f285689dc7 0x44c2e584551d09 0x1982772c43f0556) (w 0xc2c5fb4ee7881a 0x3bae35e86fb1dd3 0x3a3a110c2210421 0xc2c6f84eed9046)) (q (w 0x3bc60df86fe9ddf 0x1c0a6d8c8231b61 0x212c5858cbd152e 0xde46d8801706fa) (w 0xdf471e4a979096 0x39c47764a97952e 0x128c0308eea9617 0x12b421d8ee5094e))) (q (q (w 0x2a5c58584e709da 0x2a5e1be8e3d06f2 0x2c2a316c62d14e9 0x35ac4034b0b86f2) (w 0x35ae3318e690bea 0x6c4506837d0e8d 0x296c3d14d6b9ad6 0x5a316c6210c5a)) (q (w 0x195c08685198a32 0x16d428c4db18f5a 0x12b453a45198cae 0x146421d898c9dcb) (w 0x16d431687ad1b62 0x2a5c58588231ad6 0xdf43a8451986f2 0x14640d886b90c42)))))) (q (q (w 0x14661bc88231ad6 0x20042fa88231b4d 0x14661bc8519102a 0x12b42648ac70e41) (w 0x189c3e583d70952 0x27d4278840d0f36 0x368c3cd462d8bea 0x18b45e487c8952f)) (q (w 0x18b61bc88230a32 0x12a41eb8e1b1419 0xdf43a387170992 0x146431681bb0362) (w 0x316c3791046 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,117660227911766),(11,14362820694),(15,515043509127709532471063355532),(19,127008760782983),(20,1040449725516693654),(22,1044962118284271751),(23,133601266884638),(31,435805674616520401644369838214),(35,90069032322399539177029670),(39,144292186425721043604700185687782081126423),(42,8892398125847945208020),(43,111611974123661),(56,9334975841487306236045),(73,1835103),(74,10604380303),(75,436896998114123801),(88,136349106503695),(96,1213336651434722115686641546041782171391232590902872426775642896982088),(97,995357646566055968),(117,117570471175457090184601610),(120,136353804116046),(125,9187564039927443488925),(130,824246153117777944),(135,711652309847171095),(138,4390716941745265041422),(144,963870386017198219),(149,75262126214058377735159947),(155,12416319625),(161,4612231006213061738521),(202,134706416558269),(205,11031603344631304355874),(239,2028404386284037923462673126735878),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(252,132505983910064),(257,76473745654671269252628625),(262,100066833784966),(263,126456052383911),(264,126455112851590),(265,1085495617529675945),(267,490026549179689826174310546110334603223112),(269,891355518376345020433892687944),(272,126455045496966),(276,59380809351227),(278,128103306305670),(279,70124486732194071539032209),(285,10994736881380184383498),(288,1135009371282956318),(290,102266125508746),(291,128655344107691),(292,128654404575370),(293,9335151509361906786461),(298,131955691233424),(320,2596450520792954303827132643680270),(329,127558852616358),(331,14362796127),(332,1085491220019650705),(334,123709018054801),(335,11289920815357093109778),(343,837769598330101906),(344,1089973376620331187),(345,1089971177462849682),(346,1089973376486105234),(347,1089973376620322962),(348,1085494517279621265),(358,76473265944723920562520220),(362,9335174031210683621558),(363,4390680905253208326175),(364,4612221979222329393194),(375,8892371093253520957623),(379,15101141145),(383,66524144877609),(400,136351858401432),(402,9335169527060628766873),(403,4538444011226526048294),(412,698125016411553834),(416,9335174031210683580598),(418,9187577560622870315190),(421,1085491219281461263),(428,563008781253074973),(430,15089999657227509891106),(431,122105972402105120113033245),(432,123315045737123898500644930),(434,2515266397298923014271456770277404),(451,1139547610829119713),(460,14794739153262386675778),(466,4353868498393367126038),(469,1058472916629209118),(479,9187577560622870315189),(480,1058445978594369566),(482,76171514199765411257778348),(483,128655343722619),(486,968361341193633816),(488,1486246156249423882),(496,62128917020704),(507,614090803299830711702534963232),(509,1139547610493149365),(522,131951059804241),(524,123709488242833),(527,123709286916241),(535,9298280541963685331113),(536,2312467072757983178882345630973986),(558,309521584070567438007828676663),(601,122408351372412926619615298),(614,9298248970029465772060),(619,1121528814138876129),(621,508960090381475872),(622,576514083919568928),(623,436866758121570326),(625,391830761847857166),(639,194620672491619),(640,194621209395299),(641,130307833077937),(643,15705358563),(644,16242229475),(645,16242262243),(647,70376865316965),(648,76473745650166568704188588),(651,9335174030106943537182),(652,41875712499087294454457318150903701598),(654,8375353294700285845542),(655,495453140528185399),(659,8523418197380820164758),(666,72845455270019982232043576),(667,596758433233287575521941274694),(673,1040442028130115750),(679,136355080093864),(683,139103993348301),(684,133605830877331),(685,123709823328401),(692,623994324019996159026714984582),(694,10604380175),(698,436879402505281550),(704,8670987640872774353051),(710,9298244509318241714379),(716,1139547610761887925),(736,123709823377565),(747,1085497268072161446),(756,1139545409590984885),(757,9335169527061367193780),(759,138554908754100),(771,120897009716031642428686390),(773,4612231019409416093728),(780,16108036281),(788,15053101678128404447290),(790,2765619113909058311576700723536238721521950814),(792,4612240027708249538592),(793,1044962122311057576),(795,563016481593065531),(806,1121529363894640854),(816,463918595744325646),(819,563012079788097568),(825,549504033309335631),(828,14351864145614343323654),(829,563012083009683485),(830,14647012050793696149510),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,66527366144050),(837,576527276783886368),(839,14499591230488700059682),(840,138554707361915),(841,14610379820359375208506),(842,7896026205551489368087),(843,62126098219033),(844,1116992773615460380),(845,3186987),(846,1080947480969617441),(847,3186995),(848,282270278373146871828672757766),(850,9150404784419448447030),(851,711649014735487006),(852,2028448957264014187361744988487686),(853,14942313105852063088706),(854,1035908187906162790),(855,15052993570294320398402),(858,3187027),(860,12281397278),(861,1089951383434608754),(862,1080944184179867760),(866,136355683942519),(867,702641815480746012),(868,549916578125628597215060713394414268252194),(869,1116972981198831736),(870,1053922586415644778),(871,68723436617776),(872,66524144877606),(873,391843406298734618),(874,508960089509019662),(878,7583645734),(893,684627416971264024),(909,1090000867430719627),(923,436892596644823057),(938,819735405792378934),(940,837749804301860922),(943,80273610948686),(945,963869287847886934),(947,1008886590141939808),(949,553976293230952462),(951,544997684231807032),(953,436896997308817433),(955,56630687973455),(957,8892393607397393236000),(959,1135006073687965820),(974,1089988770051088470),(1038,508960089509019718),(1039,14228791500),(1040,544997684231815238),(1041,16108011631),(1042,70372502536209),(1043,463924643528040503),(1044,9150621011627119288416),(1045,508958988453543953),(1046,123155906691105),(1047,1117015867118985368),(1048,1094503917638443206),(1049,14430077081),(1050,576527275978391577),(1051,6510215199),(1052,4722915986902954598494),(1053,950324398870159430),(1054,9150666051479267770566),(1055,14228791499),(1056,495452587550965802),(1057,66524144730129),(1058,66528037232672),(1059,1080949679992578107),(1060,126458199482487),(1061,136354878636151),(1062,136353804632183),(1063,136354878374007),(1064,495454786842656782),(1065,70729023347880444159049742),(1066,968360241816281229),(1067,1139544311152943261),(1068,1094477525801844870),(1069,623996742093032377856596467912),(1070,1135043461982617785),(1071,98968060395688),(1072,963835197752107030),(1073,1085489020191482032),(1074,3468235601431167705102),(1075,508960090515308561),(1076,837771247731761298),(1077,139104596893867),(1078,576529475740041248),(1079,1139543212648366288),(1080,1013430876599050400),(1081,123709823385754),(1082,1139547611231568050),(1083,963850593868234838),(1084,55314591967526261657600136),(1085,123155906568222),(1086,86322065752122),(1087,123157785616442),(1088,16913268865),(1089,1134987379708313724),(1090,139103322218696),(1091,139103321718938),(1092,70728875539728028401917966),(1093,14362591327),(1094,1139534415011659936),(1095,1135043459901522039),(1096,626472622208456084261025775776),(1097,136351656632398),(1098,963870386419589150),(1099,1117010367546572857),(1100,16980353224),(1101,1117015865104793657),(1102,1117015867252465760),(1103,563016481593065532),(1104,14315123807345938333762),(1105,1117010367815278650),(1106,1117010365936230430),(1107,123707273191543),(1108,1116992773750186014),(1109,131951999442974),(1110,1117015865104982112),(1111,1139547611231699122),(1112,1094504467595583658),(1113,136350046101534),(1114,136353804197974),(1115,9187528005075795230806),(1116,68723436421137),(1117,1139543210634641553),(1118,16644833409),(1119,126454441304094),(1120,9187573052623585460403),(1121,100066161770511),(1122,138548934582331),(1123,1089973374874959933),(1124,1135035759427665981),(1125,136350046027871),(1126,67626475421721),(1127,7563885732483294199948),(1128,1085495067505434797),(1129,132505111175335),(1130,9150670557827942449320),(1131,133056343752823),(1132,8486340030308973068315),(1133,132505111437488),(1134,16174882992),(1135,16108044399),(1136,132505379938449),(1137,128657893744736),(1138,1139539913106604205),(1139,1139539913106628796),(1140,4722929499351439794232),(1141,68723235094557),(1142,549497982438301722),(1143,52230560677905),(1144,517946946456313882),(1145,9335147005214604058805),(1146,1135037413930442924),(1147,9298244509318241452204),(1148,136351858475181),(1149,74961296842296063217238048),(1150,118211661627592),(1151,97314161377294),(1152,544997684231790648),(1153,481937390890696718),(1154,43432857034774),(1155,16616688737389691836617105506075492358),(1156,8596759265629327753272),(1157,4353683833213707083801),(1158,139104060121269),(1159,481937390890524686),(1160,1008893738108371040),(1161,544983387358937113),(1162,531454995149824022),(1163,74961296842296063217336352),(1164,97315369484320),(1165,563002184183513120),(1166,806209208243904534),(1167,103912439218208),(1168,70126220825188147109748758),(1169,97315369451552),(1170,136349642858551),(1171,1117021362931564587),(1172,118208171524243),(1173,85770296213565),(1174,62129789288462),(1175,7342335626572483805239),(1176,120960373448863),(1177,531481384637095958),(1178,495452587550916622),(1179,129207784136843),(1180,1080963972637270070),(1181,118211057508499),(1182,56628540211214),(1183,576527276448284704),(1184,468430991934480439),(1185,1139543212648317098),(1186,132505379897520),(1187,576493191654801437),(1188,427874403951575069),(1189,4243251068951186563121),(1190,1139544862318485724),(1191,123705796829338),(1192,36876591447815424003498039),(1193,139102315430088),(1194,4353683833214512390169),(1195,4464643520833666670617),(1196,1058470170803519626),(1197,139102986403957),(1198,120960373448851),(1199,139104060407989),(1200,139101778206877),(1201,127007083511974),(1202,76473708761179823231574216),(1203,1085497268072218825),(1204,103912439152672),(1205,1085495068646342832),(1206,73147908202978552159813771),(1207,1135040155125456974),(1208,76169041809058652980764698),(1209,391843957598208031),(1210,16107307057),(1211,495454786842656806),(1212,14228750535),(1213,14161641672),(1214,133605092835482),(1215,129207717437594),(1216,15101305032),(1217,129207717478605),(1218,118211594215559),(1219,14832730312),(1220,1810641),(1221,15101255884),(1222,1035946125889290374),(1223,9150670557827942711496),(1224,16980254908),(1225,128657626120396),(1226,851282596235452572),(1227,1013430876397363357),(1228,14295908506),(1229,14094499994),(1230,16711950540),(1231,37783433413511580656353362),(1232,14094540954),(1233,1121528813870096557),(1234,15101305047),(1235,14765695178),(1236,5301944337),(1237,391856601981779999),(1238,833265998635532440),(1239,1103452285571088440),(1240,73449991975810790912344120),(1241,1135043461982617789),(1242,132506252378321),(1243,1058460825156141226),(1244,123709823721632),(1245,9335137983717805637662),(1246,128657222615135),(1247,117657408626704),(1248,131955757547615),(1249,52230560808992),(1250,136903626702872),(1251,14362927238),(1252,15033294944),(1253,139103993176218),(1254,133605831188693),(1255,133605831123098),(1256,5755960654634596827168),(1257,67623992098848),(1258,123709152272538),(1259,67626475421728),(1260,139104597319868),(1261,118211594494102),(1262,8855405545307201470523),(1263,553960348433203222),(1264,601709891417323176787494297622),(1265,6973675491067398676618),(1266,391830761847865369),(1267,1094498968359362743),(1268,1884271),(1269,1135007169910759478),(1270,1099011915513651410),(1271,139104597278893),(1272,66524480471072),(1273,1135037413930541228),(1274,549504033309442142),(1275,1103452285571088488),(1276,66526963531801),(1277,563012083009732682),(1278,515043206896254624415253381260),(1279,1121528813870252208),(1280,15101165721),(1281,76171514199766513923891408),(1282,1085495067773632685),(1283,355801964828901393),(1284,3468253615829677219862),(1285,123709890470041),(1286,4722915988552020713566),(1287,1139539913509281994),(1288,9335174031210079281335),(1289,1139544309810544779),(1290,33249039131134402605752334),(1291,3468343687822224572433),(1292,614086269680433218555695661215),(1293,100061933912095),(1294,1085494518957400233),(1295,4722803383715848855584),(1296,126456051982423),(1297,995365892903387168),(1298,126455716831366),(1299,4722929486155688968221),(1300,7748555796712526176281),(1301,4722929497701635309627),(1302,120960373448861),(1303,616566985867583821208428707872),(1304,58827831902222),(1305,563014832191529054),(1306,15906521293),(1307,1135024762096869462),(1308,563013179299782698),(1309,4353895523839958990927),(1310,75264635291046463315312792),(1311,9187577560622870356153),(1312,1121523315976364201),(1313,1121529913046130869),(1314,8966176093294126874824),(1315,1044962122311319752),(1316,139104597409997),(1317,1139547611231781084),(1318,1139547611231781064),(1319,1121529911972389045),(1320,614085967264501865862003089479),(1321,129207381934285),(1322,9298276039463033012434),(1323,576493741410590745),(1324,1139539912435540168),(1325,66528239034471),(1326,129206710657163),(1327,139104530301141),(1328,1139544312227045589),(1329,74961702814824861019668632),(1330,1139544861982859464),(1331,103915862712458),(1332,9334899265998580588684),(1333,129206845006024),(1334,1121528814205984976),(1335,7583645710),(1336,66524480274457),(1337,576490992094674969),(1338,53332622934048),(1339,576514083986726944),(1340,4722915982503632887863),(1341,133605831123122),(1342,531472590289100870),(1343,4665484103397578826118185062481952),(1344,9335151511563212128460),(1345,1085495067505139857),(1346,123708816728209),(1347,8892393607397862998048),(1348,8855256863844382195744),(1349,47830836396057),(1350,563016481593213022),(1351,391843406298734606),(1352,4722897968105995878459),(1353,76473450461721297466007696),(1354,9335115471763492241440),(1355,133053390217294),(1356,120960373629133),(1357,1094492920239800467),(1358,1040449725516931207),(1359,36876591452328371157786706),(1360,544983389170819097),(1361,995364245313847356),(1362,139102516641946),(1363,1139544860908806301),(1364,9298240006267967611082),(1365,53330273763357),(1366,68727597850680),(1367,1080963972637048864),(1368,563016477834477593),(1369,544988887534665760),(1370,76473745650166570851860680),(1371,8117513196186397573151),(1372,136351656902713),(1373,66494978844439860935614506),(1374,1139547610761756872),(1375,698105774689484831),(1376,1139543212648267957),(1377,9335169527061367455956),(1378,118211594018951),(1379,53332622934045),(1380,9335137998564367138989),(1381,16980476117),(1382,1139547061408858332),(1383,1085494518957547718),(1384,1085494518957662409),(1385,8375371313497647243314),(1386,1121523315976626377),(1387,132506990485703),(1388,132506990485680),(1389,1040455773166428295),(1390,76171477315286115515269330),(1391,1094504467595583690),(1392,1139544311555875029),(1393,1044962120432017577),(1394,1044962121573015718),(1395,1139544311555612853),(1396,67959012582317134502898406325194252306),(1397,102158585702499601122754630),(1398,132506923581645),(1399,1040449725516685447),(1400,62871706699349633019265160),(1401,8892294512816187121750),(1402,103916332474506),(1403,14352192925980401221638),(1404,1094492920508293259),(1405,129207381475467),(1406,129207381745803),(1407,463918595677175839),(1408,5903674262249740050567),(1409,1058470172011610251),(1410,129207784669323),(1411,127008761258150),(1412,1139540462862295195),(1414,128656484958379),(1415,130307833028779),(1416,9335115471767922434203),(1417,139104396075209),(1418,1139544311555645621),(1419,63475173277808086433841299),(1420,1089992070465749194),(1421,1090000317541171405),(1422,1085491220020101280),(1423,133606435250377),(1424,1085491220020125856),(1425,9298244509318174744777),(1426,9335169527060293624013),(1427,9335169527061703000269),(1428,1053963272775221386),(1429,8929278094948869767372),(1430,16711778457),(1431,1139543212782420168),(1432,1085496717980688557),(1433,14832697501),(1434,1139544862318362829),(1435,1085496718383489169),(1436,9187564032779745624237),(1437,16711868620),(1438,62128917176351),(1439,127558852821206),(1440,8116959251233207746591),(1441,8892389116998885998797),(1442,995395579582996534),(1443,9335110968169972957372),(1444,133605428011155),(1445,1139539913106481325),(1446,1139544860908806325),(1447,1139547609687875765),(1448,4353868498392762802201),(1449,139103993176251),(1450,1089992620221554834),(1451,1139540462862180509),(1452,1139539913106366621),(1453,97318256050320),(1454,9335137998015416770772),(1455,716156463526002742),(1456,98967590625448),(1457,5050916748228279694519476251222048),(1458,1135039612953878729),(1459,1121528814071783651),(1460,139104933011671),(1461,1139544862318100653),(1462,114912522731674),(1463,13556752411),(1464,76473745663681218024734920),(1465,9335174031211086110920),(1466,9187573052624927908041),(1467,6715326495144419672203),(1468,76473745663680668939780273),(1469,1013430876397363345),(1470,139104597410001),(1471,123159665287320),(1472,111064097464474),(1473,76473708765686172778922184),(1474,9335169526511544565974),(1475,20273039378020927273554197639621591080),(1476,100066833784975),(1477,14832722120),(1478,68723436552224),(1479,47834259185695),(1480,1121529913046376658),(1481,1121529913046393045),(1482,133604757094517),(1483,68727597342752),(1484,139104396075212),(1485,136354475983053),(1486,1117020815726657748),(1487,1139543212648112304),(1488,120960574505107),(1489,1044962120431968425),(1490,100067437764751),(1491,1121530463137489065),(1492,614092315158198623128081989830),(1493,5903674262249538740366),(1494,123709018079389),(1495,1139543210835968173),(1496,76171477315285565692346578),(1497,136905439846602),(1498,136905372737745),(1499,139104932864221),(1500,1139547610023592096),(1501,9335174030110165172429),(1502,8892375600151817486536),(1503,680108418677530674),(1504,128657626144972),(1505,128657626071240),(1506,9298280542513306992820),(1507,38690238463189493702164509),(1508,62128917176352),(1509,74962367014719950362837190),(1510,116009685147786),(1511,7748326135675881242656),(1512,7453178230496528416800),(1513,6715331001493094449206),(1514,68725987065885),(1515,1085466478256726161),(1516,1094503917571096746),(1517,563012082203861009),(1518,837769594638655542),(1519,423381797829861402),(1520,70376327970848),(1521,123615100291544634567647238),(1522,563012079787966481),(1523,1747451634491203618),(1524,123709890822301),(1525,1819509228529131554),(1526,4722884457306845331515),(1527,819754099772031030),(1528,126456051916854),(1529,16309305557),(1530,131953610055734),(1531,7583760416),(1532,133606435250389),(1533,1139544860908757171),(1534,14765605011),(1535,1080994218401956011),(1536,1121528814138884321),(1537,14026547231),(1538,12214722614),(1539,576514083919233041),(1540,123705595469969),(1541,70427603630808318149271692),(1542,139102986313901),(1543,129207784546474),(1544,1094503917571195084),(1545,1121529913046163637),(1546,1085497266528559277),(1547,52230829309984),(1548,1008924526245576761),(1549,9335169524304802873450),(1550,139102315413658),(1551,127008761233447),(1552,76473302842714567560478874),(1553,91816603287566),(1554,1035951071812124711),(1555,8744306190573187645482),(1556,1085497268072161425),(1557,4501501008774590709819),(1558,1008921229120831632),(1559,4722632225486377558041),(1560,1139544310079357082),(1561,1121528813870399654),(1562,427872204391391249),(1563,98416425255046),(1564,8966135548799832473746),(1565,1035946121862733958),(1566,133605831139506),(1567,1013424279126278301),(1568,133605831139509),(1569,8966135551548611543186),(1570,9298167906338033598497),(1571,70372770963473),(1572,427874403951550481),(1573,1040455772025569414),(1574,427874403884441625),(1575,576493191117905937),(1576,508958988453486609),(1577,563016481593090104),(1578,133056611442766),(1579,116012168577171),(1580,118211594109078),(1581,4280162597888548659282),(1582,563016477834666032),(1583,121510464561305),(1584,1121528814205796553),(1585,4612217505313207337019),(1586,16711401567),(1587,9298276039463032750258),(1588,576527279737069624),(1589,68727060299805),(1590,62129789255694),(1591,837756402579759239),(1592,837756402579128347),(1593,8855274911783164182555),(1594,1085496717980573866),(1595,138554572284028),(1596,9298240006267967455386),(1597,1089970077414260850),(1598,837768498281513018),(1599,810742502202261534),(1600,116005389656143),(1601,38689205319407381053177873),(1602,8966176092743229816966),(1603,1094503917571063974),(1604,1094503917638443174),(1605,1139543212648366256),(1606,1121528812594897041),(1607,8966153565944704819334),(1608,128656954572938),(1609,130307229147339),(1610,9298248963432396005392),(1611,1139547611231781052),(1612,819711762869313590),(1613,8486321992267675230262),(1614,72542264296171569928200206),(1615,8375371309099063795754),(1616,563017031415988253),(1617,1085496716369961130),(1618,120959836332171),(1619,129207381500043),(1620,123159598211216),(1621,1085494518957547689),(1622,8892141388778314014750),(1623,67706560945655462345572383),(1624,10335526995),(1625,53330072436767),(1626,1094498967956816050),(1627,139104060244156),(1628,1121528814205984944),(1629,1139547610761617589),(1630,72541378924519127626547230),(1631,7490215850328657715346),(1632,549504033108009054),(1633,531481386717691983),(1634,1139544862318485692),(1635,1135033558256771143),(1636,576522881220599840),(1637,9150666051479267508390),(1638,8264852975890712494110),(1639,9298276032309361516649),(1640,1062978719843827884),(1641,1966191),(1642,1121523863249158325),(1643,1008885488952279121),(1644,1116991675178483832),(1645,9298249001915302977622),(1646,9335169527061702738093),(1647,123709890945181),(1648,124806650757288),(1649,98967590600871),(1650,1089950282312196177),(1651,9298249016208954138736),(1652,134156727894231),(1653,123615100178952994481725446),(1654,120959836577949),(1655,995413729243398294),(1656,1044962121572728967),(1657,1080950781651591198),(1658,711625371812421662),(1659,1040418382992457758),(1660,1040418383730794526),(1661,1121521114201645228),(1662,133605092581515),(1663,121506236194840),(1664,16711868511),(1665,139103322218711),(1666,1116992772810154000),(1667,1053941280395296874),(1668,1139509673315147887),(1669,98967590600782),(1670,126456051646503),(1671,15705358447),(1672,9187564043226314096808),(1673,1139547611231748280),(1674,1135039057962598461),(1675,14942159955973921456143),(1676,517970585956319287),(1677,128655343706227),(1678,133056343490679),(1679,963870386016215063),(1680,517946396499173398),(1681,1053944579600334891),(1682,4464548966684787605536),(1683,1008905284121591904),(1684,517946396499173414),(1685,7896044219949998620695),(1686,1035926881885814886),(1687,481917598943141905),(1688,1117019163639873575),(1689,133605092442262),(1690,133606300901530),(1691,4058639521273291726862),(1692,391843957598109727),(1693,576527280542244920),(1694,4353697344012589121555),(1695,2535548817784198423396314243276834),(1696,123151745015823),(1697,43433930833951),(1698,51679127060497),(1699,139104597016733),(1700,950361788171845811),(1701,133055269232695),(1702,129206173704365),(1703,1917039),(1704,131953811923116),(1705,16644964481),(1706,563012083009732667),(1707,1035914785915191329),(1708,1121498023584800846),(1709,1117027412125221016),(1710,66527433596983),(1711,1089988765957447766),(1712,123314123386407213708361757),(1713,963857187447382031),(1714,74960116142588953004081182),(1715,123159664664662),(1716,1085491219214500000),(1718,133605428256915),(1719,5829819693471006720031),(1720,53331615801361),(1721,8560329705972183736487),(1722,117570471193471488694116358),(1723,97315168149536),(1724,1121530463808970936),(1725,9150548930941524869152),(1726,68723436617760),(1727,72845455256526777952116878),(1728,129758144340138),(1729,132506923409578),(1730,117653515804703),(1731,563016477834666016),(1732,1139544311153205436),(1733,1094507216374653142),(1734,123705796829211),(1735,136904298438801),(1736,76472675437228434505547921),(1737,8707655931444491026493),(1738,9335137998015349260457),(1739,1135039059975954544),(1740,136905104269465),(1741,1139543212648169648),(1742,66524144861216),(1743,66498483964537087903039633),(1744,1139543212715385008),(1746,62126165458976),(1748,224307486441571),(1749,1121528813467697312),(1750,8117526762517664342156),(1751,139102986608828),(1753,1053959973032124502),(1754,1139547611231649980),(1755,963857189662777374),(1756,7859033637662647066764),(1757,76473745654671270997672136),(1758,68727060520992),(1759,1121528814205984849),(1760,55617266144289887205113992),(1761,124801818386491),(1762,76472675473257231524511897),(1763,117653515788303),(1764,86322065752142),(1765,1139543212647948381),(1766,1094503917571178700),(1767,463914196019839007),(1768,16711950557),(1769,1085494517749383337),(1770,53330340937759),(1771,8634098644228005576842),(1772,9335174031207529119901),(1773,74961887138102023406616607),(1774,1085491220019675281),(1775,1085491220019667089),(1776,136355683164238),(1777,62870046285209169762017416),(1778,7583793184),(1779,8486213909171663159326),(1780,1089999763288317982),(1781,85771571437601),(1782,1135039063197180016),(1783,576527280676601911),(1784,545000433883291704),(1785,7711459685072970612876),(1786,64684505060910222651138134),(1787,136351656296505),(1788,126458199982199),(1789,1121530463137374361),(1790,1117019162029252638),(1791,1080962878159519856),(1792,85768417165345),(1793,5111711970866114490478215791067284),(1794,9298248950787475300430),(1795,9335174030110903369933),(1796,98967926169768),(1797,1089971175985963038),(1798,126456051982451),(1799,8633913994994351669371),(1800,133056611958907),(1801,1089999767046414422),(1802,138554170097787),(1803,128655343706190),(1804,1117021362931589240),(1805,1053944577990287390),(1806,76171477274726775934648440),(1807,43433930866702),(1808,2914851293618390671377),(1809,138550948356203),(1810,1053944579600900150),(1811,1080992565912535083),(1812,8633913975194819624974),(1813,1135035759562022942),(1814,102265185058831),(1815,8855491099958575235102),(1816,1053968764628787306),(1817,1089973375009251358),(1818,9297996781647895527547),(1819,138554706452539),(1820,138554706968699),(1821,1116994974384054330),(1822,86871619936289),(1823,1117024661198004336),(1824,1035927980054863896),(1825,9150269673679834308631),(1826,56220880485820769906188310),(1827,8855473044873370263623),(1828,391856600438267929),(1829,1094503917571096749),(1830,56220880485852659434766368),(1831,1134992874514653262),(1832,9150548929847785488503),(1833,1135033564296872055),(1834,1117024663345487984),(1835,391830761847857169),(1836,76473745663672969002844328),(1837,5132066197314019215469570044534936),(1838,1080966173405610091),(1839,1080992565912625264),(1840,9335137998015013798060),(1841,698111270704111638),(1842,1053968769125146726),(1843,1135043461848514770),(1844,1117019163908300858),(1845,1117015866649149592),(1846,1022435325195247754),(1847,133056342990967),(1848,136355684073591),(1849,1116971880411979792),(1850,1117025758159495184),(1851,1089950282312065105),(1852,74962330076136975482339422),(1853,1117024656970113136),(1854,1080990362393010288),(1855,133056342974542),(1856,8634112124787297796190),(1857,8855405545311429419120),(1858,74961665925842512922214550),(1859,626472622208496621054913314989),(1860,569500175364065692858018676766),(1861,711630870041329694),(1862,9150292210922848043128),(1863,76171255697593220784308318),(1864,1080990368768385136),(1865,4612231017210728382493),(1866,1094492917622554763),(1867,544988886527975456),(1868,8929278091646307811466),(1869,130304208887976),(1870,76473708765689469635887285),(1871,128654740119690),(1872,1035914781552861214),(1873,1035930174715650106),(1874,1089973374069727248),(1875,837753101829955608),(1876,1089973374606598168),(1877,1053944577587634200),(1878,9297870667660967288857),(1879,1085491220019675289),(1880,1139547061408858337),(1881,8560307172581151916090),(1882,4169428079254035374094),(1883,508963388580814865),(1884,139103322112160),(1885,9297843626821280489496),(1886,126458870489184),(1887,138553901154415),(1888,76170222553837499367522336),(1889,1053921484755689487),(1890,1135039055748030576),(1891,1135043453794582643),(1892,614090803520939407124630241310),(1893,1008908578696151072),(1894,129207717519570),(1895,133606435201239),(1896,133605428486346),(1897,481928594797756447),(1898,83018429759519),(1899,8929061900173704495227),(1900,1089994267609227360),(1901,1080966173405634672),(1902,1116994970424639603),(1903,1117025760978100344),(1904,1053965470590263392),(1905,1117024664419237999),(1906,121502545199136),(1907,4169428084752130891790),(1908,66528037044249),(1911,545000433883291673),(1912,837753100084658209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x354585c1cf0271 0x368e07f875e9ad7 0x369e0f381e305e1 0xf451281330165) (w 0x110461882f101a6 0x1f2c3e789cb0556 0x1e6c37286270c4a 0x1c0c6d18da70132)) (q (w 0xbcc1858407081a 0x28345fb886709e2 0x110473c413386fa 0x129a6d1cee5094e) (w 0x189440184411dca 0x4cc3d186ad1b46 0x18b41bc88230a32 0x368e1be86a68267))) (q (q (w 0xdf471984c91691 0x368c1be87171d12 0x18b409981bb0362 0x4ce1bc88230a32) (w 0x27d4424843b1cdd 0x4cc0308ee50946 0x277c65e462d9046 0x8840574cbd81be)) (q (w 0x17141784221944a 0x1f3c256856f0946 0x189c3128ac70f96 0x1b94110879b0e42) (w 0xbcc203840d197a 0x4ec5fb886709e2 0x57402f805300c2 0xde402c862d02ae)))) (q (q (q (w 0x263442442218266 0x1ab406380cf13ea 0x8840998823141a 0x4144ef86a68c5b) (w 0x41609d80df018e 0x369a433c9d10f35 0x1034082886702a6 0x2fdc27882f30616)) (q (w 0x4cc110862d04fe 0x55c38b410586f2 0x54c38b422186fa 0x6c4110837d0d4e) (w 0x41609981050376 0x2024099c3d717a1 0x1e9c4118a0d0c4e 0x886082880106f2))) (q (q (w 0x5743a58bdf0f99 0x88608282210276 0x3fc1d38d33002d 0x27e4046870f1a6e) (w 0x1cb41be83550e96 0x129c1e784c90f9a 0x189440884410956 0x18b635e87a7141a)) (q (w 0x12b4251855f0c91 0x8440f9837509da 0xd544f882f305e2 0x173c2e5872d0bc2) (w 0x1894404881102a6 0x31c0678a0d0c4e 0x88435e862d019a 0xde43d388230a32))))) (q (q (q (q (w 0x1d2a108c1051002 0x8440d8822186fa 0x10d42e54105820a 0x10d60e781768423) (w 0x146627885a7071d 0x169e28385591c21 0x198a316c6250f35 0x6c438b45198a32)) (q (w 0x6c439f48678376 0x277e26484a693a3 0x1a9a65ec1b10e8d 0x36f440d4da38362) (w 0x36c641c88129b4f 0x387a744c927066d 0x1f44493874f011a 0x25f469983d70232))) (q (q (w 0x20146d8884b1ce2 0x4141bc881304fe 0x3b962c989f49b63 0x39c4775c1131a65) (w 0x36c43658ee51096 0x36c608288051026 0x1324398827f1555 0x18841eb881b0952)) (q (w 0x3b961bc87ab1c32 0x129c25684db0fa1 0x1b2c1bc8edf0882 0x36c408288131dca) (w 0x204a772c1631b63 0x55c398835517c2 0x36c40828ee50f56 0x164c4258cc09dcb)))) (q (q (q (w 0x31c067898d100a 0x4144098ee50d96 0x2343304ee59b62 0x20143f087d1081a) (w 0x33bc06f89e09ddb 0x10ec4a984a30736 0x1840ae874f1dda 0xd545f049e19026)) (q (w 0x278436581530e62 0x386476f86211036 0x36c477283790f56 0x1d3a4f0c1051026) (w 0x4144f081b106fa 0x27864258e80820b 0x33724b2c9650741 0x36c6730894304a6))) (q (q (w 0x7c40f3894318cd 0xbc2772c1e903ca 0x322c46a82230456 0xbc451282238aee) (w 0x250c1298e60944b 0x36863208da09ddb 0x201c5c68b971a7d 0x198a3b4c7690f46)) (q (w 0x1e6a69fce7113d2 0x2fea779c7a30b3e 0xe9c3b442c5858a 0x1ab23b4c391002e) (w 0x198c2d08d0f07ae 0x12a4220843b1096 0x2fee5118d3f094e 0x34fe5fd83791c71)))))) (q (q (q (q (q (w 0x1c426afcd5f0fc5 0x1ffa77ac70d0c46 0x384277bc8030c46 0x2fec08283791b62) (w 0x385a69fcd3f0a12 0x10ec00b86571476 0x28ee1bc8e650856 0x3be60f781ed1c1d)) (q (w 0x34fc5fd8a3b179d 0x331c3108ea29477 0x11040998ee497f7 0x28ec69f8105179e) (w 0x39c43488e808267 0x28342cf875e9477 0x2f1a506ce390d5a 0x167c3904bc786c6))) (q (q (w 0x13325e3cbc70e52 0x3afc71c8bc7144e 0x24dc50681531d1e 0x4cc51d83790a12) (w 0x384473c44cd9ce2 0xdd2506cd0f06f2 0x36c45064a3b858e 0x41428484cd06f2)) (q (w 0x5745ef8e1a899b 0x189c3ac4a0d8276 0x283470b4bc78d9a 0x4cc1bc89e1178e) (w 0x33406785ce93c3 0x18451184a2941b 0x278421d8c3d03ce 0x4cc2668507141a)))) (q (q (q (w 0x287c3b4883a93c3 0x12b4727850f0946 0x1f4a287c01709da 0x38b404687698c42) (w 0x9040c6883b8482 0x143e425850e943f 0x33bc22c82eb0b95 0x143c21d84a309b2)) (q (w 0x55c2b585770af2 0xde4772806100be 0x2784082813309ce 0x287c331450f899a) (w 0x127c6a64a1f93d2 0x88c1128ce1181a 0x287a111c5e1144a 0x172c111898d1096))) (q (q (w 0x33c0b0815b141a 0x41428780cd018e 0x13344f081330276 0x7040df86d6819f) (w 0x4ce0dd86c6820b 0x6c43a68bed0e75 0xdf465e85a106f2 0xf5c5d84223819e)) (q (w 0x127e25384ab0992 0x5c0d88cf508c5 0x36e424f842b0876 0x20b471e819f00ce) (w 0x32f42fa886709ce 0xaac07f8b16893f 0xde424f8da30882 0xdf44338e3d0446))))) (q (q (q (q (w 0x54c6d14223819e 0xdf4433822302ae 0xf3c69b40cf819e 0x27bc1ba86468447) (w 0x13361be8c6e893f 0x143e049847b052d 0x13843908c490f35 0xc2c41249e1802e)) (q (w 0x28962258442943f 0x1924446816b0999 0x26042f88c91146a 0x279c23984791316) (w 0x24c21d8c4119d2 0x133614b850f000a 0x1f322f8c98b0125 0x3b2427287c914b6))) (q (q (w 0x1744465865f0caa 0x12a4637816b13b2 0x2b0c1f783e909f2 0x24c25e85f1073e) (w 0x141c26682970a1e 0x1d2c77486f893cf 0x139470287cc9763 0x13943e44bb19762)) (q (w 0x6b47144bc78e8e 0x106471789750ada 0x11f45d8819f09f2 0x2f1c28788cb0126) (w 0x2f3e0d487029763 0x279c2f884bb1761 0x141c26682970126 0x1d2c27287cc93cf)))) (q (q (q (w 0xdf41bc89e69763 0xfa449185b293cf 0x2f7e04984170caa 0x23bc37689030dc1) (w 0x12a463781d30ada 0x12ec58e819f17be 0x1c0a477c093073e 0xad25efc6f909ca)) (q (w 0x4dc02082f103ea 0x4de08d80070062 0x7ec102854f11dd 0x31bc0e98095026e) (w 0x28d4254830b08d6 0x232c1bc898f10b6 0x2c9c58e84170736 0x2f7c2878507099a))) (q (q (w 0x17c425d839f08fa 0x4de4f382970126 0x8163d689490e65 0x14ba09bc37d026d) (w 0x2a741d6843b0a16 0x4de14b81370416 0x24c21d89830be1 0x25fc1e98580899b)) (q (w 0x133428480930be2 0x153e1bc8297026e 0xad2477c9751385 0x18640fa82f106f2) (w 0x353412246198aa2 0xde42d789c38ad6 0xf4c30c8055136a 0x14b421984790be2))))))) (q (q (q (q (q (q (w 0x153c1058a9d075a 0xa5c08d8137099a 0x143c00380050126 0xe6c2be8a64826f) (w 0x1a9c272875e8a1f 0x173c175898c8a9f 0x1f4a2f8c43b026e 0x141a30cc75109ca)) (q (w 0xa5c21d85f11d9a 0x177c10849e78126 0x310618583888423 0x25b6005816312d9) (w 0x30ea2a7c1370a9d 0x4dc2a78c3b8226 0x28d4566454f9116 0x24c25e846d1316))) (q (q (w 0x7dc1308e869893 0x264c2198ac30b16 0x312267ac093097a 0x31264f3888b18ca) (w 0x13e45ef819f1dd1 0x33d456183ef08fa 0x2ec404984bd1196 0x4dc624898d0866)) (q (w 0x3126632888b13ce 0x262c67ac3d50945 0x1f3a69fc09308da 0x13943e54e0589ca) (w 0x38143a64e298e92 0x38be2158c5a9c0b 0x34fe2a78d3f1115 0x11ec46585d318b5)))) (q (q (q (w 0x34fc4c6842b0126 0x312430c888b026e 0x2f1c71489e71c0a 0x316e4d280929893) (w 0x2c0a624c88b1892 0x279c2848093097a 0x34fe2a78c4907ae 0x279c1eb85091605)) (q (w 0x34fc554854f1892 0x279c2848c4907ae 0x56c5d0454f8a9e 0xe7c1f48b1893cf) (w 0x1f8427087d09607 0x153e1be854e9743 0x3126239847912c9 0x12a269fc9a509f1))) (q (q (w 0x28d273cc3d502c6 0x17c470285d31c5e 0x18642bc85071c52 0x11e44c58965131e) (w 0x153c23d88cb08e6 0x17c614b8bc70126 0x252639089490f35 0xa5a2f8c37d0be1)) (q (w 0x153c2f884171316 0x39b454d454f8126 0x25722f8c50b03d2 0x142c41e495d887a) (w 0x29c241ec43b08d6 0x2a6e51a8649069e 0xc2c27c819f17ed 0x24c23e8bdf1196))))) (q (q (q (q (w 0x139439d4e2f852e 0x38bc5d84e818f36 0x33d667a89929c5f 0xa5c04989a51c5d) (w 0xa5c049847b06fa 0xde45588e809c5f 0x11ec4658b270c32 0x2f7c4c58b21033e)) (q (w 0xa5c0498e2f08fa 0x148c2f84ab186fa 0x128c67a8a550b1a 0x2ac421d89831536) (w 0x11f4239898b17be 0x11ec59088cb033e 0x38bc2a78093052e 0xa5c4d2813706fa))) (q (q (w 0x139436d41378126 0x2c944c542978dca 0x6f414b44e588f6 0x232c5ef841f0286) (w 0x24c23d847d08e6 0xde4740888b026e 0x50c27286188287 0x50e44581370126)) (q (w 0x10ec25183e51315 0x222c09b80930286 0x4de09b809309e6 0x4da0a1c4f30125) (w 0x286c39c413786fa 0x23a430c4297826e 0x197c32a8b270a9f 0x2f7c180898b1c0a)))) (q (q (q (w 0x24c23d88cb08fa 0x153a2f8c2971116 0x2f7c180865f0caa 0x232c445809308fa) (w 0x20f451a48e9852e 0x38142f888e91586 0x11ec4c5847908e6 0x153a41ec88b0126)) (q (w 0x197c32a883d1706 0xc0423c84731c0a 0x11ec465847d17be 0x153e14b888b0126) (w 0xc042f889011761 0x11ec465847d17be 0x2f1c14b888b0126 0x1954308454f8a9e))) (q (q (w 0x2a644c945f18cbe 0x23a617e8296907b 0x2ec4590819f0ef5 0x11f45ef830113f6) (w 0x10ec25183cf0126 0x295427d82970a9e 0x18644c9839f146a 0x153c21d8e291196)) (q (w 0x222c2a7843b107a 0x190c47489ae852f 0x19544658993146a 0x153c21d82970cbe) (w 0x18660878694852f 0xa5e63282971115 0x222c14b84cd0a9d 0x316214bc88b18b6)))))) (q (q (q (q (q (w 0x14f414681ef02b6 0xfa41ea858d0b5e 0x312c237846b0946 0xa5c27c81cd026e) (w 0x24c4c58b270a16 0x13360c9829688df 0x1e5437e830b0ef5 0x2c4481454f826e)) (q (w 0x20340498297039a 0x153c492877b0f56 0x1334254837b07d2 0x11bc1d6852f03f6) (w 0xa5c27c819f08fa 0x11be049898b0a16 0x12a2297c90f0f01 0x14bc36f454f899a))) (q (q (w 0xa5c0e681370f1e 0x216c2a7452f8126 0x262c59384f908de 0x1fc297446f8126) (w 0x73409b87850dbe 0x23ba297c093052e 0x24c14b81cd033e 0xa5c1bd852f124a)) (q (w 0x13e4237809308fa 0x13344cd446f8126 0x24c27c846f0876 0x13362c1877a88df) (w 0x1eb2039c05300e5 0xa5c462836306f6 0x153e0dc86d68a5f 0xa5c0c9897f1315)))) (q (q (q (w 0x3b3c5c1465f8126 0x197c27c469588e6 0x23aa237c46f0126 0x216e180865f836a) (w 0x222e09b8b450f09 0x1bd2237cc5b08dd 0x314437b48cb98a2 0x264a474c72d0db2)) (q (w 0xa5a477c39f086e 0x24c23789811432 0x2ae40af89e09203 0x73421b89bf094e) (w 0x13e448081c70396 0x24c4c08297026e 0x31343cd490388de 0x26be27087d2921f))) (q (q (w 0x2604480839f1781 0x13844a449018126 0x129c0af8ab9002a 0x2804225819f038e) (w 0xa5c09b809309f2 0x240c4808b1b0742 0x11be049846f1302 0x24060da81bd0db1)) (q (w 0x67c0e58ab911d5 0x240e14b81370126 0x1c3a2a7c54f0ded 0x1b624a4c6ef037a) (w 0x196c64a86f51942 0x15a60f7856893c3 0xa5a50cc37b0029 0x11e42374a1b86f6))))) (q (q (q (q (w 0x67c4154a998126 0x27864f086f29057 0x15a254dc9230b61 0x57457d456983d2) (w 0x2bee0da838e9563 0x2ae40e6882b137d 0x4dc04982970396 0x26be4d787e29057)) (q (w 0x2c9639184e10e41 0x9f43c28c350e05 0x247c4ec4b4589c2 0xdec5a28014923f) (w 0x24c0e581cd137e 0x2d1654c8297026e 0x2cc5d8c25b00ed 0x13843e74bc7815a))) (q (q (w 0x243c5924bdf8fbe 0x33fc44584bf09c2 0xdec24689b9002a 0x11bc14b81370126) (w 0x23a2237cb451532 0x2ae41c7488b9206 0x1e1c270878491d3 0x13843824a99826e)) (q (w 0x14e459f4b458e06 0x54270890e986b 0xdec487ca99026e 0x11bc23d8b25168a) (w 0x24c14b81cb038e 0x14ac10e842e989b 0x13e2217cd110a72 0x24c626848b1302)))) (q (q (q (w 0x196c650446f88de 0x50e0a1846e989b 0x20f262dc47d0125 0x11bc27a89b50866) (w 0x240c39644f58126 0x24c14b81c709ea 0x10ec4c0883c89eb 0x240e23780930786)) (q (w 0x24c20e89811641 0x3134396441d88de 0x313604984ad097e 0xd3c68a814f02f9) (w 0x107c1f8894913e2 0x313423e84731316 0x1e4440982fd19ce 0xa5c09b8093083a))) (q (q (w 0x107627a890308de 0x107440a84171315 0x222a20ec46f0126 0x72c0e381371572) (w 0x16940498297039a 0x314438844f5883a 0x31444f0488b8de2 0x107c4198cff1572)) (q (w 0x12b41f684b9097e 0x107423781370126 0x316c44549499206 0x4dc3c9881705fa) (w 0x4dc62d8ab89117 0xf941ec49e198a6 0x314e4398092989b 0x1cc45f2c1b917c9)))))))) (q (q (q (q (q (q (q (w 0x53c4f086f30f56 0x107c4458c5302be 0x24c4a4883d0866 0x240c27a846f052e) (w 0x107c46544f5883a 0x24c62d871508e6 0x1e5c40d82fd08de 0x107620e84f5026e)) (q (w 0x12f441e843b09c9 0x11ec2378093083a 0x19ec4e0441d8126 0x12f44d784b9136a) (w 0x12fc20e8b25137a 0x13d62378093095a 0x20f2445c45d0f35 0x11bc04989b50896))) (q (q (w 0x31444df48cb89ea 0x72c0e68b45124a 0x107c5f289be9207 0xbf422e8bdf11de) (w 0x107454c846f0126 0x5459284e10f36 0x20ac629815f029e 0x2e8427a8297026e)) (q (w 0x117620e88cb1382 0x270454c8903052d 0x20ae20e80931196 0x19243cd834f11d9) (w 0xe8400a83ef09c2 0x21cc225813b02be 0x26bc41e882b1372 0x24c32d89bd08ba)))) (q (q (q (w 0x10742378297026e 0x2604477445d89ea 0x53c25f8c5289eb 0x243c60b8721033e) (w 0x26bc3cd82fb06ae 0xa5c0498a99168a 0x4dc20e801509c2 0x243c592465b9436)) (q (w 0x24c14b81c71057 0x292a20ec41d168a 0x26745d988cb87de 0x20f420e88730942) (w 0x196c25e845d08de 0x117220eca1b0126 0x1076049841d091e 0x2f7c27083011115))) (q (q (w 0x2a644d780151742 0xf4c4c5445d826e 0x10740498ed109c3 0x2e8442d8a988cb7) (w 0xa5c2e08092907b 0x216c41e8b2490b7 0x2d140a1865b135e 0x246a32dc1430cb6)) (q (w 0x20f60cf81371572 0x2ae441e88eb0e3d 0xa5c0e3819f026e 0x67c0e382050126) (w 0x4dc55c82970126 0x1c7c29789f0907b 0x2404102891b0f56 0x21cc0a78473083e))))) (q (q (q (q (w 0x11bc14b8093107a 0x2ae432d845d0286 0x31406d4205826e 0x174c55c85f088bb) (w 0x1c5438881370e26 0x197a09bc65b040a 0x216c5928a9905f6 0x34044d78b451a02)) (q (w 0xa5c1bd81370286 0x2602102cc5b026f 0x105c500452f8786 0x26fa2f8c09308de) (w 0x2c940a1855b17b6 0xa5c4d78093029e 0x81409b85f11382 0x50c4bf8a008287))) (q (q (w 0x4de20e8093026e 0x4dc04984e508dd 0x24c767841c8287 0x25342ef89b4840b) (w 0x4dc20e84bd08de 0x9fc57d45f18126 0x216c4e082fb164a 0x17c41028a99168a)) (q (w 0x4dc04984bd0caa 0x4dc25e8142840b 0x170414b41438126 0x17060498137097a) (w 0x20fc28785bf141d 0x26e412a8429111a 0x17c410281cb0ab6 0x107425e846f052e)))) (q (q (q (w 0x2d12102c093026e 0xa5c1bd81431056 0xc920a1c2050b82 0x50c0e58c5b0c9a) (w 0x4dc0498297040a 0x24042a74093883a 0x1bfc0da871e826f 0x81604986628287)) (q (w 0x1b6214bc2391c3d 0x1f2220ec1ad0346 0x1f12237c7d10bea 0x6c43f4454f93a2) (w 0x1f140e086e48b83 0x19360e086ec8be3 0x1bda32ac5c10e91 0x24c631465b8352))) (q (q (w 0x198e0df870c8cbf 0x288a415c09309d9 0x6c426d483d8126 0x193632687e890b7) (w 0x1ba2445c0931905 0x4160828707037a 0x218a480cd770b5d 0xf9c6a6886387da)) (q (w 0x1f2430187849207 0x246e26d8742921f 0x252640086030f21 0x196a277c09309dd) (w 0x6b4372465b8346 0x19c43e849af8e7e 0x198e33187e8937b 0x219c39281a30e85)))))) (q (q (q (q (q (w 0x62e049818a937f 0x1d2a4e0c0931981 0xe824e8c73f081a 0x3940c549e19626) (w 0x19cc0dd872c941f 0x13b604984ed1c02 0x206a34ec40d0d39 0x1c5a50dc66b0ce2)) (q (w 0x196e32d86f9036a 0x9c2495c92b0fa5 0x1cca511c56d12ea 0x24c41c4a998346) (w 0x6860d08a0e9073 0x1bd20c6c0930319 0x31f2507c7d31116 0x280a57dc2890516))) (q (q (w 0x6fc34b4a039312 0x2d1610f852c964b 0x2e861d682090a59 0x31da5edc13b0319) (w 0x8043c84bdf8cd6 0x6fc26d4be59002 0x3146046818c982f 0x219250bc093142d)) (q (w 0x9dc6ce48658126 0x132c26789e098a7 0x278607289048997 0x316e38b81b90db5) (w 0x1f12631cbf70f99 0x6ec3f54c659c02 0xdec4df4c778e5a 0x325641587889907)))) (q (q (q (w 0x32863f781b10e9d 0x33063c481b10e71 0x339e3a489e10e19 0x2de267fc577196d) (w 0x338472c4b79844a 0x316e20e8c5a9a03 0x205a4b7c96f0fa1 0x1e5268ac5f90bfe)) (q (w 0x380668a87930be6 0x38163e8859b1019 0x387e3e9859b101d 0x118a0c7c093031d) (w 0x24c27844638126 0x646049819089e3 0x13a2275c09309d5 0x24c23344e98126))) (q (q (w 0x11a6049846888cf 0x1002232c09308c9 0x24c20144018126 0xffe04983fe8807) (w 0x29d2202c0930809 0x24c5464a758126 0x28260498a08951b 0x2ba253cc09314f1)) (q (w 0x24c5754ae98126 0x2d8e0498b6295d7 0x2fb2517c093145d 0x24c5ea4bed8126) (w 0x28ce0498a3297ab 0x2a42559c0931565 0x24c5634a918126 0x34960498d24958f))))) (q (q (q (q (w 0x3512515c0931455 0x24c4fa4d458126 0xa06049828093eb 0x29fa50ac0931429) (w 0x24c5134a7f8126 0x38a60498e44944f 0x33a430c09310c1 0x24c28c40cf8126)) (q (w 0x24e0498bd08a33 0x32e46bc85850bdd 0x22145dd899c97a3 0x19ac40c4e2f8916) (w 0x632717cbb51c5e 0x8944d64e458282 0x14e46bc85b119f6 0x26b62c385790a0e))) (q (q (w 0x26b453689830a0d 0x172c2e389b5133a 0x186439c49ad891e 0x19ac3f146199a3e) (w 0x194466384629cb3 0x3a0623d8e590cd6 0x1e5c743c0e908c9 0x3964328866b0e2a)) (q (w 0x29b46bc858719f6 0x11ec4da899d1d02 0x10ac2458b71091e 0x11ec61a4e81935a) (w 0x83e174820e9d1f 0xa3415281cd06fd 0xdec0eb4ea390be 0xa2415780db02fe)))) (q (q (q (w 0x3a8e75181f704b2 0x2f5c04a80410061 0x3a8c150837d05d6 0x16bc2a381e7041e) (w 0xfac2c684a107aa 0x3445b8848f07d2 0x13e4245847b075e 0x5a40394031933a)) (q (w 0x16bc1fc80a504b6 0x1ce17288688083 0x5404ac61908c9 0x186c2a3885f0542) (w 0x64c020858700e6 0x2bb401884a9068e 0x123c32884f9133a 0x17240688e8f0856))) (q (q (w 0x26d423d8e81135a 0x10633587968063 0x119a052c42b08c5 0x83e328816981d2) (w 0x327a150c42b08c9 0x1dfc10e852b0472 0x193c335880f0f5a 0x2dc447b85dd0ca6)) (q (w 0x26d42d585710916 0x102172c0310c2a 0x14b41bc83a302d2 0x396438a877f043a) (w 0xb9447b86510cd6 0x18542ee848f08f6 0x23442458b710062 0xc430a89b5133a))))))) (q (q (q (q (q (q (w 0x3b041be87968083 0xa2c37a81bd041e 0x396438a877f198e 0x25ac2d585870cd6) (w 0x123c23d89b5133a 0xbae30c846685cb 0xb921d7c619031d 0x17742458b710082)) (q (w 0x185460080310c2a 0xe9c20240318062 0x15ec6a685ae8083 0x38bc242803085cb) (w 0x161e1e783fe8063 0xc23bfc0df031d 0x218c1d040319ba2 0x23461e7840090c7))) (q (q (w 0xe9c10749ad8946 0x327e1d38466841f 0x2fda6b1cd630dcd 0x352a6e8c27f05ae) (w 0x5e2717cd150906 0xd3c5f04e8180ce 0x3a8e604872e9d1f 0x3b0607289050f9d)) (q (w 0x382c71787110352 0x19442784e0b85a6 0x3b36328838e9d93 0x3bee03e81a7031d) (w 0x1c4277ec41b1675 0x3c067178eff8d2e 0x6fc781c47b0fd9 0x38bc3888d151e02)))) (q (q (q (w 0xf4c2c64f019a96 0x12a4219883f1676 0x12dc397814f094e 0x14e440c8b63095a) (w 0x3c1e4918c8a9e0b 0x160c65c4f098ca2 0x142c295821d1676 0x3c1417d85391e12)) (q (w 0x1ea47178711037e 0x382c780881106f6 0x34546a582d31a3a 0x3444783850a9e13) (w 0xbec0df8f051e12 0x352c328837b0f52 0x14e47058e2f0e22 0x347468a8f011022))) (q (q (w 0x34546a58f0305a6 0x30042858c349a2b 0x1ea26a5c53908f6 0xdf43a64e0b86f2) (w 0x352c23d88d69c5f 0x3c0609d818a9a97 0x197467281150805 0x1f3c0468d4b1022)) (q (w 0x123c38841158e9a 0x1f7c3a687cf1c92 0x68c751871099cb 0x33963a68ce50352) (w 0x339437881ad0229 0x45623d874d0fbe 0x1e4a672c8eb0e5d 0x4546a5cd1506fa))))) (q (q (q (q (w 0x11f450f8710822b 0x1b1473a81ad102e 0x352c3a68651022a 0x1d340d4838e943f) (w 0x11f4388830b1a96 0x45440b86510d8a 0x3a8e0fc8b209ceb 0x3a8c0e988c70715)) (q (w 0x9dc13f88110846 0x1c440d4830b1cea 0x1d3450f837908fa 0x45436288171a96) (w 0x45668a87930ca2 0x2cea463c3e90741 0xde43c94a1f8af2 0x39d620384ee9a97))) (q (q (w 0x1aa2751c40709e1 0x241a05fc447017e 0x2e4025801b042a 0x63c0c6827304e2) (w 0x3b243f64215857a 0xd4470542bd822a 0x20aa354cd150f26 0x4fc1b2890786c2)) (q (w 0x2e43288d750d02 0x382a1b2c685120a 0xd9400d82750652 0xe2c3548beb17ce) (w 0x19443ba87bd0ff2 0x23468a87930cba 0x4543f682bd0816 0x1f3c482827904f6)))) (q (q (q (w 0xd861b0860a8037 0x20642d782b9165d 0x1ef43fc8e6f06c2 0x382a1b0c1150fda) (w 0xd8418680e31aea 0x1a3c35586a3088a 0x1fe45f58be70d0a 0x34543c987750f7a)) (q (w 0xe0413c827b04ee 0x27fc24188d6861b 0xc1418188170e22 0x101c482801b061a) (w 0x1f3c204840b1cee 0x9dc08a87ed057a 0x6e3e7808d031a 0x8561c782150719))) (q (q (w 0x19443ba87bd0ff2 0x6c3e7808d0cba 0xaf62c28c7a8037 0x1d32186c5851829) (w 0xc4c117401b8036 0x27fa117c2070a7a 0x32e212eca6d04ba 0xdf400d43618af6)) (q (w 0x85200dcd150f26 0x33243e74365811a 0x1fb4328801b1022 0x6c4717401b822a) (w 0x1e4c08a87ed0036 0xd441c4401b9a2a 0x8dc34081eb05ea 0x9c40fe81ff0466)))))) (q (q (q (q (q (w 0x23846cd411584e6 0x38e470884c913ce 0x9fc408820506f6 0x1f3c2d1811504ee) (w 0x2dc0a5819d00f2 0x6c3ba87bd0ff2 0x1ea41be87930cee 0x1cbc0e086f106f6)) (q (w 0x6c43a6819f0376 0x24404786ba8703 0x1a3e47080ac8c17 0x672351c5970409) (w 0x1bc41c0860b029e 0x1d340dd872f0382 0x8121c0c19f0362 0xf5c4b0460b8036))) (q (q (w 0x1a3a354ce391c22 0x812093c12701b2 0x6c3e7868f8b46 0x1aec1bd86a90cee) (w 0x1cbc1c080fd0206 0x6fc0dd874d0e22 0x262405a43818362 0x5d60ba80ac8d53)) (q (w 0x38e2053c0a70301 0x123444246bb945a 0x34561c087ed182b 0x1cba305c66b0c15) (w 0xe043f681b91416 0x16541024d758de2 0xdec71c86a29c17 0x302439781a30e9a)))) (q (q (q (w 0x19ac1c087ed0036 0x38be6ba8d151032 0x16ac3c985311bdd 0x28041f9801b06fa) (w 0x19ac211848f102e 0x68c3a68d151032 0x38bc4088c090e5e 0x34566ba83810fda)) (q (w 0x1fb26bacb1b0d21 0x37be68a83810ab6 0x1e4c3d48c5d1031 0x35c1be837b1122) (w 0xfc44088179050e 0x1cbc0d6874d082e 0x26e46f786f10372 0x123c40b84871402))) (q (q (w 0xe043f68d15033e 0xe043f6819f09f2 0x6e4397814f1a2a 0x37bc37881ad0e9a) (w 0x31762d187ce9123 0x19d4351460b8c16 0x134c6ef88110d47 0x1d3400d860b1032)) (q (w 0x1bc41c087ed0352 0x1c440da872f037a 0x12fc397460b9122 0x1fb44488711036a) (w 0x5340bc4d158702 0x53c4ef4def80ce 0x107c225860b0d76 0x1bc43978d1509f2))))) (q (q (q (q (w 0x6a40de81b50e9a 0xe043f688910e22 0x71403a460b833e 0x22461bd874c8d77) (w 0x1aee0bf86bb02f5 0x1e4a68ac34f13f1 0x88c2514e2f9d82 0x39de0468d369cdf)) (q (w 0xd92760cbf71021 0x193c32c827f0c16 0x3b263fc87bd0eea 0x2f22781c67509e1) (w 0x31021c0c7cf0702 0x191c40b8711069e 0xe043f68485090e 0x1154229867504fe))) (q (q (w 0x4ec4f2874c8703 0x8147088c1d1262 0x1c4430586710036 0x121424387df102e) (w 0x112c1cf839d1316 0x20444a6880b0b3a 0x279622984550702 0xe74708833f1839)) (q (w 0x2044323894d0896 0x81422a84530702 0x2534405859d0036 0x115422983811022) (w 0xe064f287ed0cee 0x1f7a4f2c27f0429 0x57c2544c419066 0x5840658c909e0b)))) (q (q (q (w 0x3c1e20884028197 0x2aca784c4371261 0x10841014f0b880e 0x2d0c29e89648407) (w 0x3c361cd839f082e 0x2d2109c21316b9 0x1d3a5aec25904be 0x16d45d94f0f8a2e)) (q (w 0x2f7c50d80311767 0x13f429b4f119102 0xc43298651101e 0xfa45368cc7100e) (w 0x2f7c4ce84171e22 0x220450d847b1cb2 0x11ec01885b51636 0x22045ef8a1b133a))) (q (q (w 0x203e2da8b1a8a6f 0x128a29bc66b0a6d 0x19dc69345878b0e 0x1fa469787429103) (w 0x1faa50dc6770dd2 0x1e225efc6770cea 0x19dc3f387ed1a32 0x19141b68880998f)) (q (w 0x34662a385371976 0x2d82693c6770fcd 0x1fa2697c31b0632 0xb1c4404e598cee) (w 0x1e22788c537061a 0xa6c3d34f138cee 0x3c5e33b87ec9e2b 0x3c666a9848b17bd))))))))) (q (q (q (q (q (q (q (q (w 0x1e9a78dc67119b1 0x19d43a54f1d8cea 0x3c8633a870e9e3f 0x1f12791c6750fb9) (w 0xf2430d4f258cee 0x171c5b980d100e6 0x331a793c5d9115e 0xbcc112888107f6)) (q (w 0x16ac2d8861b0b0a 0x2f7c19185071e4e 0x2f0a663c537117a 0x331a5e1c8991776) (w 0x318423f8b2b0c76 0x2f0c1cd839d0792 0x22f429b85071e4e 0x2eea5e1c32317be))) (q (q (w 0x2f0c5898b991132 0x2f0e5ef88bd0a6e 0x22f42d586151a31 0xdec1754cc797be) (w 0xbae6b3865106f2 0x18e124806312d9 0x2cec6b383a705d5 0x21fc6638583165a)) (q (w 0x22f429b8d271786 0x21fa175cf2517be 0x92424e834d12ee 0x14b40fd820d000a) (w 0x114c2e583a1077a 0x3c4444086470582 0x1764689822519f6 0x396459d8b3f0a16)))) (q (q (q (w 0x97443782770b06 0xbac29c89ff14da 0x2f7c45e85370ca6 0x1fc33b86e885d7) (w 0xcec65b46539e4a 0x299c2b58a1a92db 0x30b429b8cb706fa 0x21fc15a82b10016)) (q (w 0x1664525827712da 0x2f7c29b89890b52 0xac617583c3117a 0x87415ac77f05e1) (w 0x185c43d882d1102 0x32dc321837d04b2 0x14dc4c485a90b32 0xac417583c317be))) (q (q (w 0x2c2425442b1917a 0x2f7c29b89890b52 0x21ee17583c3185a 0xa5c72c8ad31cc1) (w 0x32dc32182590ba2 0x3c4c43d887f0536 0x3c94328864f0562 0x292c78b82770786)) (q (w 0x14dc45e8bdf0b52 0x2202158c2eb1312 0x1664158828b0512 0x2f7c45e85370b52) (w 0x264a158c2eb1312 0x106c2ccc44b1732 0x2f7c29b887b91c2 0x2a7a43fc2eb1312))))) (q (q (q (q (w 0x190c72c842b0ba2 0x19443278aed0946 0x3c5c21383ef185a 0x14dc5ef8ca916e2) (w 0x32e46938509117a 0x32a42138b7107de 0x22f429b82b110fe 0xbac1e1898917be)) (q (w 0xac443d86528563 0xbac4c48bdf0a6e 0x19c44ce88048563 0x2b2c58e42eb8562) (w 0xac427b84f30a6e 0x15dc5e08b1c8ca7 0x105c27985370ca6 0x1e52329c2b109ee))) (q (q (w 0x21ee338871301d2 0xe7c29b84530b31 0x22061aa88f090ff 0x14dc4c584bd1655) (w 0x133c59348bd8562 0x25de338879492db 0x14dc4b68b991179 0x267445ec2b110fe)) (q (w 0x133c5dd4a1b8562 0x22f432985371436 0x5ac1ba48bd8562 0x14dc28a89649437) (w 0x22f42da803110fe 0x299e1e482b10ca6 0x3c6a54fc6711009 0x299c54f853d061a)))) (q (q (q (w 0xac42da80310ca6 0x14dc45e864912be 0xbaa533c6530b56 0x26f4328820f1242) (w 0x21fc1d083bd0792 0x22d443d8ab912ee 0x16d40188a011316 0x22ca107c2b1117a)) (q (w 0x26f4058808d1bbe 0x280410787128163 0xac445e85b50062 0x262c27188b4841f) (w 0x16d40188a010e26 0x22ca175c2b1117a 0x2c410782eb06fa 0x160c32984f9033e))) (q (q (w 0x16d4018853714ce 0x12f433882b1117a 0x13e2018c2b10a6e 0x83e0e680b1883e) (w 0x3922175c37d0f21 0x28c478e46538352 0x25d403f837b0062 0x14dc267820f0dde)) (q (w 0x354c2428f190742 0x21ee33a80310562 0xa8243fc2a11469 0x3c7c2478f2101ce) (w 0x194423d8f2310f6 0x28a40188d530562 0x3c8c43d8f1f0352 0xe842478f2108f6)))))) (q (q (q (q (q (w 0xac478c8d53090a 0x39c43f487b8062 0x22d633a87cc9167 0x20242be8a4b1635) (w 0xe84267847b0cea 0xac478c8d53090a 0xc445a887b0a6e 0xac656b8cb68063)) (q (w 0x91a29bc539148d 0x15dc6dd406380c6 0x21ee2c28b56848f 0x63245ac0310409) (w 0x22644f348bd80f6 0x188c10249218742 0x1e7c4a3872492ef 0x189410249bd8062))) (q (q (w 0x240c12986489453 0x29ca481c5851286 0xeec2944a678352 0x19042b54a73948e) (w 0x2b4e0d18720953f 0x6460c8845f0809 0x13ba22fc37b0e81 0x101c1bd87410362)) (q (w 0x6ec2774b1b8cee 0xe742568b330e46 0xc44124b578cee 0x1d046b1818c9783) (w 0x361422f80169787 0x2f7e2688d9e88bf 0x3aba663c68f0f85 0x28625f4c2f717d2)))) (q (q (q (w 0x12b453a4d1986fa 0xdc08488789a4f 0x21e60ac8016806f 0x354e3ee8af30169) (w 0x185e30b82c9063d 0x37ca6b3c36b1be9 0x106c05a4d85813e 0x3644704d9f80de)) (q (w 0x225c29a81cf1b0a 0x367c59687e1109a 0x21e4018803b039e 0x1d843eb89e48a6b) (w 0x117c28c86590f62 0x1bc596884d112e 0x1e40188c090faa 0x14d629a87dd0e82))) (q (q (w 0x73c29a8c030169 0x1d0401d8c090faa 0x279606a81788a6b 0xa2c3ee85970429) (w 0x1f5c03c853504ee 0xc422f87b10ec2 0x2cb447d45358e82 0x13c420380ad00de)) (q (w 0x30243ea81cf08be 0x9dc29a80310076 0x23ec60180b291f7 0xec60487d5039e) (w 0x14d668c85350e82 0x23843ee84db0f85 0xe8401e80ad11f7 0x21dc11e806507ce))))) (q (q (q (q (w 0x5f406c80d5095a 0x1f5422f806d02ee 0x21e400a85351ace 0x2ca1f3c1cf1812) (w 0x225c1c782771636 0x12b43ea845f165a 0x5dc018817b07ea 0x302443c876301ae)) (q (w 0x5429a8d67039e 0x4b40694b1b87ce 0xe8422c844d05a2 0x21dc1518b1b007a) (w 0x5ec0bb83f500ce 0x359c1f3876301ae 0x73c43c80150a6a 0x2b425688fa825b))) (q (q (w 0x35c3b1806d02fa 0xa8e0e7845f01b2 0x2cb43f0866f1079 0xa8c0bd817707ea) (w 0x1f5422f812d0066 0x21e400a85351ace 0x5ea096c1cf1812 0x1f540e7845f1a4e)) (q (w 0x5429a8d671812 0x101c2068d528547 0xf9e22f84ee85a3 0x1f74050803d10c5) (w 0x1f0c1f3840d05a2 0x1b40be84ad0062 0xa8c06c80d70ec6 0x14d46b3812d10f2)))) (q (q (q (w 0x540e78c090faa 0x1f6c302878e825b 0xb461638cd48547 0x1c121f3c44b0b95) (w 0x13c43ea44ef825a 0x1b9c29ac4070846 0x117c13b827d13fe 0xb5e16b8ecc90c7)) (q (w 0x1f0c6e887dd10c6 0x117c00a837b0e82 0x1e1c4268df90ca2 0x7d40fb828e90c7) (w 0x21e630f820490ef 0x37c247dc8630409 0xd3c4e94b1b8ba2 0x335613f8a669807))) (q (q (w 0x221a6a9c61d0409 0xbec277488782be 0x371c3a044ef8e46 0x117c1d74d9f9432) (w 0x367c10a43af8e82 0x117c3d887610fae 0xc450c87410b2e 0x3441594a1984fe)) (q (w 0x36ee60a855a9b3f 0x812288c1f70a21 0x225c4754dc78b36 0x2fa26efc60908be) (w 0xf945cc4be983a2 0x23841468b9e9beb 0x37d42854cb7996e 0x16bc44b89229beb))))))) (q (q (q (q (q (q (w 0x15ac0188df514da 0x142c2bb850908be 0x2a1a6faca190fba 0x1d8c2f38897196e) (w 0x192422c803108be 0x28643ee85770c8a 0x874158852c996f 0xcf465b853d1b2a)) (q (w 0x8fc50c87dd0aee 0x262432442b1802a 0x14f46cac86f0aee 0x32da72cc50b0a12) (w 0x32de00a876306d2 0x142428582b11be9 0x37d61808df08563 0x35e25e1c13b1785))) (q (q (w 0xbf44f845ef8bde 0x3c4642186e69d9b 0x37c43ea412d825a 0x336c3c382fd10c6) (w 0x20943734f138562 0x1f74789845f0846 0x1e1c17e80311432 0x1d8c6298dd29e27)) (q (w 0xbf47898a870af6 0xc4285850908be 0x314e3c38a190fba 0x1b9a5e1c37b1785) (w 0x3a8c4ff4f179782 0x1f5478b845f15e6 0x1f842f782f309ae 0x28643ee845f18a6)))) (q (q (q (w 0xc415885090a16 0xdec6b183ae89af 0x1f7429c83c50632 0xac400a85091432) (w 0x135c0fb81f5051a 0x135c42187e089af 0x135e3c3845f0dce 0x2a6c01888631211)) (q (w 0x1f8444b8cdb1e26 0xac450c87dd08be 0xd8c27745ef8062 0x1e1c22f838d071e) (w 0xc415887e309df 0x14d42d842b189ae 0x17bc29c82b104ee 0x117c284803109ae))) (q (q (w 0x331a158ca190fba 0x80c6bd44d790c6 0x19241a789a90dce 0x28643ee857708be) (w 0x222c37345358462 0x130425e88e10faa 0x250c3e18535095a 0x117c26b8e131abe)) (q (w 0x135e1588a190fba 0x21bc11f8227196d 0x1f746af89431b36 0x81400a82b11432) (w 0x1f0c2d184d710c6 0xac470982048563 0xac63e185a310c6 0x135e5a78d991975))))) (q (q (q (q (w 0xac229ac59d0409 0x238478842b18062 0x16c22f7c45f150e 0xe3c373827711c2) (w 0x1524484c45f1086 0x151c6894a878742 0x28643ee82f3112e 0x23842d94a9b8562)) (q (w 0x1f8444b85ee98a7 0x16145b58c970bbe 0x28643ee878706da 0x2dae00a80310562) (w 0x32de2e18347094d 0x2c361a68b0d0951 0x225c2f78583150d 0x17642ef87630fc2))) (q (q (w 0x28643ee87870bc2 0x17be5b580310562 0xac46898d2f075d 0xebe5b5801506f6) (w 0xebc3f088971211 0x12741a687c3011a 0x141c22683a10a76 0xc43c385c90b96)) (q (w 0x191c1f9837b0e82 0x17bc32285770562 0xebe50c87dd002a 0xc43c3839d1211) (w 0x1d8c54d8a190fba 0xac400a83af054a 0x191c44c854916d6 0x1d8c50c87dd0bde)))) (q (q (q (w 0xac400a83af054a 0x26440fc444d96d6 0x1f842a38d13044a 0xebc1528763089a) (w 0x28643ee85ef0c8e 0xebe5b580150562 0x112c2d688dd165d 0x151c68985cb044a)) (q (w 0x2a6c1c5444d8bb2 0xebc1a783690ec6 0x5422f803116d6 0x117c2a38916875f) (w 0x152650c87dd0062 0x23aa2f7c61f0a69 0x359c39187e308be 0x123c51387d491d7))) (q (q (w 0x23ac44b82fb0e0a 0x117c2a48d670e46 0xebc3f180310f0e 0x1f6a2a4c34f002a) (w 0x377c3f148eb8bde 0x4b43914909875e 0x4b63c3845f1212 0x62c4aa80bd053d)) (q (w 0x2e5c4748be70d3e 0x1d0409687050c32 0x117c3b087d706f6 0x16d443183230f0e) (w 0xebc3f180310562 0x2f644b87e1002a 0x2cc2096c03111f5 0x16743ec87db0a0a)))))) (q (q (q (q (q (w 0x14741a2429f8b42 0x2ce41f88264868b 0x1d8c1d0823f0af6 0x218c1a285dd0bb6) (w 0x152429880150562 0x16843ee85450a8e 0x2f445b87870402 0xc443188eb1432)) (q (w 0x304a132c3af0fc6 0x14721a2c5a10a3a 0x1f6a28ec2010b42 0x147463a854990f2) (w 0x8041a287631c12 0x218c3c388b70b42 0xebc3f180310562 0x9941138531002a))) (q (q (w 0x2102132ca190fba 0x99405e43458b42 0x99601885ee817b 0x1f6c43183af0fc6) (w 0x1f6428286328a3b 0x17be28e80bd0562 0x7d40fb84ef0519 0x9dc1d787e30062)) (q (w 0x117c5e1834c8d3f 0x1d8e11883448e47 0x1f7457982770e46 0x141410e852a8e47) (w 0x2f415887d90bde 0x25a4391451d8a3a 0x1a7c13b803108be 0x1e1c28e80151432)))) (q (q (q (w 0x1a7e68c8d628bdf 0x17bc1528bd7127a 0xac43c382770a3a 0x147600a8a190fba) (w 0xc449e84ef0d3d 0x13be3c383af0fc6 0x108c3ea8b571e11 0x17be2d8840711c2)) (q (w 0x1a7e3e1808d0e82 0x63c13a804f0801 0x1d04096861f031a 0x1a7c2d885ef080e) (w 0x9e413e86e70f86 0x117c3d8876109de 0x28643ee80150646 0x2f41d787e30562))) (q (q (w 0x1e1c10085a10a3a 0xa7c2bd8548809f 0xebc3f1803110c6 0x1f742d682b1002a) (w 0x5628e80bd1432 0x5447b850514e5 0x147402787d90b62 0x1f7415883af017a)) (q (w 0x388438e40159432 0x2ae41c5404f8dbe 0x4b66818acc817b 0xa7e21e843b0565) (w 0x1e5c158c669144d 0x13be01884f0875f 0x14761ab86210c71 0x1d2a2a4c4790d29))))) (q (q (q (q (w 0x32fc253457b831a 0x46c35e45ef8946 0x68c39546698226 0x1a7e17e87aa8d2b) (w 0x7be0f781ed051d 0x1b9e2ad848d1301 0x1e4c3a6860b151d 0x1e4c42288168e47)) (q (w 0x1e1e256851c8ec3 0x27ca3e1c43b1a39 0x23523eac2610c82 0x8123ebc1f30b0a) (w 0xbf43b747d98bfe 0x1f6e00d88b48edf 0x265a26ec4dd120d 0x251c13b872f03f2))) (q (q (w 0xdec3d4860b071e 0xdf43c982fd0062 0x1f8442288108fc3 0x1f861be87930c16) (w 0xdf430587611021 0x384429a47618c12 0x21b440c47e39016 0xdec00d87e29083)) (q (w 0x15dc42047e38062 0x1ea43058ea30ef6 0x1e4c17e803106f6 0x21063f1876106fa) (w 0x1f8642087e10fd9 0x1f8421188250de1 0xbf43b088410fda 0xc41be87930c16)))) (q (q (q (w 0x1d845da88168ec3 0x1c44617872e8fc3 0x182c5dc81cb038e 0xdec3d4837d0f26) (w 0x1f843b088170062 0x15c43c38b7a8e5f 0x9dc13e85af0de2 0x1f843978819171a)) (q (w 0xc41bd87a90c16 0xdec71c87da8e5f 0x3a8c437478798ba 0xc430585390fc6) (w 0x205c3c3872f0fda 0x240c73047e18ec2 0x20961bd87e39732 0x12b413b8bbb1289))) (q (q (w 0x13c4415826f080e 0x804412880b0472 0xe043f085091006 0x1ea41be87930c16) (w 0x1cbc3f6803106f6 0x1d8440b878718ba 0x1cbe66487ec89e3 0x1e4c2be8b2d1dfd)) (q (w 0x20643b0881706fa 0x182c27888111b7a 0x1fb23c3c37b0f52 0x2cb44ce8711182e) (w 0x1f84267872e8fc3 0x1d8440b8031095a 0x13c44088dbd1032 0x1cbe1bd87a90c16)))))))) (q (q (q (q (q (q (w 0x1e1c3978e8f0c91 0x20446de88190062 0xdec3d4860b09e2 0x98c324472f8f9e) (w 0x1cbc70889f484c7 0xdec27888110b2e 0xcac1a244f18036 0x1424123472f871a)) (q (w 0x91e5cf85771972 0x1d863e785a30fb5 0x63409d89cb1065 0x1f8632c82708f0f) (w 0x2343f0832b0719 0x1d3430587e18c9e 0x20963e787a909e2 0x384471c8d9b04ee))) (q (q (w 0x14403b48418ec2 0x14601d80b3016a 0x2b0c227808d1359 0x91c5cf8899129a) (w 0x91e20387cf0aee 0x1ea430582770fc1 0x1f3c3b084f11c66 0x1ea471b8659048e)) (q (w 0x1d8470884f11c66 0x20943b042479082 0x91e123881104fe 0xdfa212c3c30849) (w 0x9fc3f0476185a6 0x10f454787de8f53 0x21061f28af0904b 0x1d32431c2a1094d)))) (q (q (q (w 0xe9c2c3486d89e2 0x366c113886e8b0f 0x22de7778ea8912f 0x1e9c474cb3d0f35) (w 0x2d1a475ce110aee 0x13247088daf0992 0x240e22589de91f7 0x28043ce8a8b1d51)) (q (w 0xe7c4758ed91316 0x240c0a78e330276 0x240e227864291d7 0x2e64483cbc90f4d) (w 0x6c4708879b073e 0x24247588ed89213 0x23ac55e814f1c66 0x240c4ef4909873e))) (q (q (w 0x189426488eb1212 0x9142b548eb848e 0x23ac1d0857d07a6 0x23ae70888fb06e6) (w 0x2cb247dcc510f35 0xe7456189038736 0x1e9c7788be09213 0x193c2458b131db2)) (q (w 0xd3c1ce8ac31c22 0x91c31288eb1212 0x53c35d49098992 0x1d40e788b68d77) (w 0x3b7c32b817f02f6 0x3b7c32b88b680eb 0x1324484864882ff 0x3a9406f8b0a916f))))) (q (q (q (q (w 0xe43cd873709be 0x6c403a813b10fa 0x1d61cd86bb1c66 0x3b6226fc1d11371) (w 0x13245ac84df00ea 0x174412386251c22 0xb3c16488b70c7a 0x1d6475839d0bda)) (q (w 0x5fe03a85d102fd 0x67c75282871069 0x5fc76c89b903a6 0x193c76f80751d52) (w 0x15dc3d384c911d6 0x22dc12386251c22 0x5fe1cd899c80eb 0x2d442af83a71d65))) (q (q (w 0x11fc1de879d1632 0x3b643cd854b0cae 0x2d642f38ed702fe 0x23ac03a84c9073a) (w 0x91c3128e11116e 0x11744ef42c99d52 0xb24719814f0d76 0x23ac1ce8b590736)) (q (w 0x22dc31e84c91c22 0x1d459680750bce 0x351c03ac8eb0736 0x11761cd88328593) (w 0x132426f88e91db1 0x22dc2bb87a711d6 0x137e12386251c22 0x9fc0d4864f0719)))) (q (q (q (w 0x22dc2bb87a7069e 0x3aa412386251c22 0x1d4264864709be 0x137e0e389b880eb) (w 0x3b7c1c482fd16bd 0x3bc403c8903033a 0x9fc5f08401033e 0xd3c26f8ed9081a)) (q (w 0x25841e7879b0592 0x1e9c03a8e33029e 0x189447588b70aee 0x193c70884c9048e) (w 0x299c6a540758cb2 0x196432783648593 0x137e03d821486cb 0x25522a5cb9f19fd))) (q (q (w 0xf2c4c345e785f6 0x5440bb46bb8272 0x121c2468b828f3b 0x147e299851e906b) (w 0x29a0b6c16d02e9 0x17944bc40a78152 0x9fc1b240a98c36 0x22de1e78b6e82eb)) (q (w 0x8120fcc98903f1 0x6a43a148e99046 0x1192475ce3d0e0e 0x1c42484c82b1962) (w 0x26da48bc7150c3a 0x9fc3a5495587ca 0x2cec596811e92f3 0x261e666874a823f)))))) (q (q (q (q (q (w 0x1f324cbc27f1029 0x55474049ad84fe 0x26de0cf89bf105a 0x1faa4f9c08d0e8d) (w 0x1faa20ac41519ae 0x311c37549f58b2e 0xfa50cc0310e8e 0x20e2034c00500d2)) (q (w 0x188440348398bea 0x122418e4a278f46 0x7dc64685db1af2 0x9dc10a431d83e6) (w 0xc442ee8d788bb7 0x23744da84948623 0x299e6bc89ff08aa 0x1cfa543c0cd03c9))) (q (q (w 0x3ba43e84a8b979e 0x2af61bc8e109537 0xaca578c1a11de9 0xe044a24af3858a) (w 0x264a585c69112da 0x251259cc691164e 0x2c9c3238b39089e 0xd3c3454b398d22)) (q (w 0x2af43c9864f1672 0x39d259cc8170c16 0x236c59ec60b0c9e 0x22642568b0b0fda) (w 0x16c246dc6911672 0x12f42a287ed167a 0x3bd2585c4ad1132 0x23842b6890310ca)))) (q (q (q (w 0x182c3c985470b62 0x160c32385e50742 0xdec6f48b0b0c92 0x1a447088abd11b6) (w 0x2c2c5a78649057a 0xaf6708869111b6 0x2ce61ce847f1655 0xfbc59c83810741)) (q (w 0x31ec2a385b10b5a 0x2c2c5a782bd06da 0xaf63488e1111b6 0x9dc708864f0591) (w 0x25a432442c9857a 0x182c3278583098a 0x2cb434882bd04ee 0x24fa164c2c90e22))) (q (q (w 0xaf413b860b0c9e 0xde416488170f26 0xaf670888911c22 0x52164c1d90169) (w 0x3b2462a43819066 0x2044708837b1bd2 0x8f41a642bd857a 0x314c376489186da)) (q (w 0x236e13f827d1012 0x25a61ce84331839 0xd3c32782fb14ad 0x1a44708836f0e56) (w 0xaf43118abd0f1e 0x6ec19287e894af 0x203417e89f1033e 0x1a441b7872b069e))))) (q (q (q (q (w 0x1c3455e878f1c22 0x2c2e15e862314ae 0x2c641f289190b65 0x2cb424481950c7a) (w 0x120c1a7864f0c36 0xdb4683831b0a8e 0x1c34708869106d2 0x2c2c15e862314ae)) (q (w 0x1a441b7872b0376 0x16ce15e86231c22 0x6ec2d98be11011 0xdbc395834f0c9e) (w 0xaf431186911c22 0x16cc24787e88b67 0x188c52b870d1616 0x24fc40645b3857a))) (q (q (w 0x1a2e327868a8c7b 0x2af43c786d31c25 0x56439581a30276 0x188c708815f1bd2) (w 0x20cc5784919857a 0x1cac09d8abd0f1e 0x37a415e862302b2 0x246648c8e1102be)) (q (w 0x1db43fa817518a9 0x56439581a30f72 0x160c404815f1bd2 0x16cc70886491232) (w 0x5d615e86230d22 0x39407a83810e19 0x5d4262818b0f1e 0x5646f4872b0346)))) (q (q (q (w 0x3844348813b02be 0x5d655e82bd0c46 0x3844419837b19cd 0x6ec2628abd0f1e) (w 0x132439584bd0fd2 0x315415e86230d22 0x140ba80071d32 0x92412b8ad89233)) (q (w 0x136c1a688091d3e 0x12b40058c9101a2 0x12f43f481bb1132 0x315434884c90e56) (w 0xaf431185b302ea 0x24d477b42579c22 0x136c046880915a2 0xdec11880631bd2))) (q (w 0x142c32c834d1122 0x6ec44c84ad0f1e 0x132439584bd0fd2 0x2af40ba8c550d22) (w 0x95c3668e110b66 0x18e15e86231232 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,14362787926),(11,14362820694),(13,16241320050),(15,515043509127709532471063355532),(19,127008760782983),(20,1040449725516693654),(22,1044962118284271751),(23,133601266884638),(24,129),(27,6752269527285920596103),(31,435805674616520401644369838214),(32,4058747614811778531342),(35,90069032322399539177029670),(39,450657327719861500639225053215),(40,4219246330294658387534535309074577),(42,8892398125847945208020),(43,111611974123661),(49,1089999767516627067),(52,435807186068978857755702050955),(56,9334975841487306236045),(57,102266997989522),(58,9335142474671975383163),(73,909811795714908192),(74,64684246675877803051376722),(75,436896998114123801),(82,116006396289094),(83,66498631664601462463430801),(84,9335174025161289031864),(88,1013430876665806993),(94,9150404799263593168928),(95,16617236416925606785221221818539524102),(96,1213336651434722115686641546041782171391232590902872426775642896982088),(97,995357646566055968),(101,1053945127276535946),(103,74961887142613322904313953),(117,117570471175457090184601610),(120,136353804116046),(125,9187564039927443488925),(130,123155504037921),(135,711652309847171095),(138,21269879245223012960270768591127855118),(143,9187397369902893514886),(144,963870386017198219),(147,4888456902748607697545472590856332),(149,75262126214058377735159947),(150,9335169527061367496919),(153,5756041752418271895585),(155,85772108693537),(161,837755302798901281),(180,531472589483597849),(182,66800826086393288456257672),(186,133056611704955),(191,16711950537),(197,17594266632214),(198,17594266632206),(199,17594266599438),(200,272373105841875619952715841550),(202,134706416558269),(205,11031603344631304355874),(208,247715023881977881),(239,2028404386284037923462673126735878),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(245,14905419600110310195234),(246,92918531571846),(247,1080961227147001990),(248,99515601338502),(252,16175046832),(257,9335174030111238922385),(258,70376932425838),(262,100066833784966),(263,1013430876665798801),(264,1139544310817661106),(265,76473450479738445022986409),(266,2596420806301637274700660959600654),(267,490026549179689826174310546110334603223112),(269,891355518376345020433892687944),(272,131953677172766),(273,7489873533320495882254),(276,59380809351227),(278,128103306305670),(279,72846303851798961763590289),(285,10994736881380184383498),(288,1135009371282956318),(290,102266125508746),(291,16241868914),(292,128654404575370),(293,9335151509361906786461),(298,131955691233424),(299,1089999767516373115),(302,1121528813870252205),(305,1139531664621674637),(306,8389574763),(320,316949526463983671969749016590),(329,127558852616358),(331,481928594797756430),(332,1085491220019650705),(334,123709018054801),(335,968389930576674995),(336,116006396289046),(337,1053959972763656298),(343,837769598330101906),(344,68725986557981),(345,1089971177462849682),(346,55617340012335915017166862),(347,1089973376620322962),(348,1085494517279621265),(350,133056611442802),(354,139102986346675),(356,4543774787472882829974632714567816),(358,76473265944723920562520220),(360,136904768463029),(362,9335174031210683621558),(363,4390680904153226805279),(364,4612221979222329393194),(370,1085496716772851885),(373,131952066560054),(375,8892371093253520957623),(379,15101141145),(383,66524144877609),(390,1139543210836074669),(392,9187573055923462529205),(398,75264598474125004972073105),(400,136351858401432),(402,9335169527060628766873),(403,4538444011226526048294),(412,698125016411553834),(416,9335174031210683580598),(418,56628540211242),(421,1085491219281461263),(428,563008781253074973),(430,15089999657227509891106),(431,122105972402105120113033245),(432,9187564045425672847533),(434,304563475724576740966628851743),(448,112162401099862),(451,1139547610829119713),(460,14794739153262386675778),(466,4353868498393367126038),(469,1058472916629209118),(471,9297978721611733532701),(479,9187577560622870315189),(480,1058445978594369566),(482,76171514199765411257778348),(483,128655343722619),(486,968361341193633816),(488,1486246156249423882),(496,62128917020704),(499,134156727787698),(507,614090803299830711702534963232),(509,1139547610493149365),(511,495439944778072134),(512,495439944778072078),(513,495439944778039310),(514,495439394686681102),(522,131956428898385),(524,123709488242833),(526,85771570913311),(527,123709286916241),(530,131956429430988),(535,76171514199766513923932342),(536,2312467072757983178882345630973986),(538,56825306493165181198278796),(550,9335174031211085840553),(558,14430052505),(559,14362001441),(561,64877025181766),(562,64877025181718),(563,64877025083414),(564,531472590289027094),(567,136354877857870),(591,9335151500564874297500),(601,122408351372412926619615298),(613,1139543212648308957),(614,76473450358130253859586080),(619,1139547607473234073),(621,508960090381475872),(622,1010197762295234404173017006112),(623,2596420806301637274700660959600657),(624,129207717519563),(625,391830761847857166),(626,9335142496116680614097),(628,70375254491216),(629,53332488618016),(630,72541305137556578294833244),(631,6510215200),(632,16241647730),(634,1094503367412719816),(639,194620672491619),(640,194621209395299),(641,130307833077937),(643,15705358563),(644,16242229475),(645,16242262243),(647,1139544861915750605),(648,9335174029561348718773),(651,9335174030106943537182),(652,38690127764709003667898400),(654,576529479028670523),(655,4464621033075656671287),(659,8523418197380820164758),(663,15101305041),(666,70376932425835),(667,9187564043226314358984),(673,1040442028130115750),(676,1139547060939006167),(677,1139543212648005808),(679,123155906150433),(683,139103993348301),(684,133605830877331),(685,123709823328401),(692,9298240006262598221958),(694,10604380175),(698,436879402505281550),(701,8855148785696508166158),(704,8670987640872774353051),(707,66498668206768152319230031),(710,9298244509318241714379),(716,1139543211641577676),(723,8634112156677228879995),(729,133056611983483),(736,1053965465220816927),(747,1085497268072161446),(749,3590303445745552407862351120031758),(755,531454995955179545),(756,1139545409590984885),(757,9335169527061367193780),(759,8117513250619136376978),(760,123154966626337),(771,120897009716031642428686390),(773,16241279009),(779,134702591033512),(780,963870386419859479),(788,15053101678128404447290),(790,102262836715598),(792,4612240027708249538592),(793,1044962122311057576),(795,563016481593065531),(798,74962034468852535013015584),(806,1053965467771551777),(809,47834057662489),(810,1053965468711075873),(813,86871888822305),(815,563014832191553595),(816,463918595744325646),(817,1053965468308422689),(819,563012079788097568),(820,8855405529915917942896),(825,549504033309335631),(828,14351864145614343323654),(829,563012083009683485),(830,14647012050793696149510),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,66527366144050),(837,554009278647033888),(839,70376932425807),(840,138554707361915),(841,14610379820359375208506),(842,1053928081825472543),(843,62126098219033),(844,1116992773615460380),(845,3186987),(846,8855121755855695503393),(847,1116994966062047287),(848,282270278373146871828672757766),(849,8188248177),(850,9150404784419448447030),(851,711649014735487006),(852,8154253602084701175944),(853,14942313105852063088706),(854,1035908187906162790),(855,15052993570294320398402),(858,3187027),(860,12281397278),(861,66800678634040638034854036),(862,1080944184179867760),(866,136355683942519),(867,702641815480746012),(868,549916578125628597215060713394414268252194),(869,1116972981198831736),(870,1053922586415644778),(871,68723436617776),(872,66524144877606),(873,391843406298734618),(874,508960089509019662),(878,7583645734),(883,15100747921),(893,684627416971264024),(909,1090000867430719627),(913,8929043873676674129934),(919,38690164590613467043856416),(923,436892596644823057),(938,819735405792378934),(940,837749804301860922),(943,80273610948686),(944,12483543095),(945,94015156838448),(947,1008886590141939808),(948,138546720129083),(949,553976293230952462),(951,544997684231807031),(953,436896997308817433),(955,56630687973455),(957,8892393607397393236000),(959,83015275634702),(963,76473229028697973461344270),(974,56826413324833400558870668),(980,4538407992325111545887),(993,1035946125956661367),(1002,130307833176253),(1003,9335169526511208628397),(1004,576527830231138359),(1005,133049095176302),(1008,4538254858941926473759),(1009,1139543212648317114),(1031,1058469621853167731),(1038,508960089509019718),(1039,14228791500),(1040,544997684231815238),(1041,16108011631),(1042,599226755274964923006987788302),(1043,463924643528040503),(1044,9150621011627119288416),(1045,70375254491168),(1046,123155906691105),(1047,1117015867118985368),(1048,1094503917638443206),(1049,14430077081),(1050,9335169527061300387993),(1051,6510215199),(1052,576527830633816167),(1053,1135009371282956303),(1054,121504625598496),(1055,14228791499),(1056,7564079388915934544008),(1057,66524144730129),(1058,66528037232672),(1059,1080949679992578107),(1060,126458199482487),(1061,136354878636151),(1062,136353804632183),(1063,136354878374007),(1064,495454786842656782),(1065,70729023347880444159049742),(1066,968360241816281229),(1067,1139544311152943261),(1068,1094477525801844870),(1069,508960090381475871),(1070,1135043461982617785),(1071,98968060395688),(1072,117655663566870),(1073,990876588336406550),(1074,247715573772001294),(1075,86871888371745),(1076,837771247731761298),(1077,139104596893867),(1078,16241279006),(1079,1139543212648366288),(1080,1013430876599050400),(1081,123709823385754),(1082,1139547611231568050),(1083,16107610289),(1084,576529479699906667),(1085,1139543211641249949),(1086,86322065752122),(1087,1067465819548213270),(1088,517946396431851546),(1089,1134987379708313724),(1090,139103322218696),(1091,1139534413333528735),(1092,70728875539728028401917966),(1093,4722803382616336891921),(1094,1139534415011659936),(1095,1135043459901522039),(1096,9334894772295497367691),(1097,136351656632398),(1098,963870386419589150),(1099,1139543212648169641),(1100,16980353224),(1101,1117015865104793657),(1102,1117015867252465760),(1103,563016481593065532),(1104,14315123807345938333762),(1105,1117010367815278650),(1106,1117010365936230430),(1107,123707273191543),(1108,1116992773750186014),(1109,131951999442974),(1110,1117015865104982112),(1111,1139547611231699122),(1112,1094504467595583658),(1113,8744679993738963181593),(1114,8188248174),(1115,6241738779),(1116,68723436421137),(1117,1139543210634641553),(1118,17594266632209),(1119,126454441304094),(1120,9187573052623585460403),(1121,100066161770511),(1122,138548934582331),(1123,130306356633800),(1124,1135035759427665981),(1125,9335174031209676808397),(1126,67626475421721),(1127,7563885732483294199948),(1128,914291202865094670),(1129,132505111175335),(1130,9150670557827942449320),(1131,133056343752823),(1132,8486340030308973068315),(1133,71335257478441290972348465),(1134,16174882992),(1135,16108044399),(1136,132505379938449),(1137,128657893744736),(1138,1139539913106604205),(1139,1139539913106628796),(1140,1080990362997047414),(1141,123155906756641),(1142,549497982438301722),(1143,133606368051413),(1144,517946946456313882),(1145,9335147005214604058805),(1146,1135037413930442924),(1147,9298244509318241452204),(1148,136351858475181),(1149,837701418675855386),(1150,118211661627592),(1151,97314161377294),(1152,8892393607397661696032),(1153,16711753881),(1154,43432857034774),(1155,8855274878242891710496),(1156,46548366953124181053800470),(1157,4353683833213707083801),(1158,139104060121269),(1159,126456051982414),(1160,1008893738108371040),(1161,544983387358937113),(1162,531454995149824022),(1163,1135040157205880856),(1164,1089999767516274811),(1165,67705675578503866731462686),(1166,806209208243904534),(1167,9335151503309760036896),(1168,1139522869333844115),(1169,97315369451552),(1170,136349642858551),(1171,1117021362931564587),(1172,118208171524243),(1173,138548934721597),(1174,62129789288462),(1175,7342335626572483805239),(1176,120960373448863),(1177,531481384637095958),(1178,495452587550916622),(1179,129207784136843),(1180,1080963972637270070),(1181,118211057508499),(1182,56628540211214),(1184,468430991934480439),(1185,1139543212648317098),(1186,132505379897520),(1187,576493191654801437),(1188,1080990366620901488),(1189,4243251068951186563121),(1190,1139544862318485724),(1191,123705796829338),(1192,36876591447815424003498039),(1193,139102315430088),(1194,129206643695786),(1195,4464643520833666670617),(1196,1058470170803519626),(1197,139102986403957),(1198,120960708993171),(1199,139104060407989),(1200,139101778206877),(1201,127007083511974),(1202,76473708761179823500034248),(1203,1085497268072218825),(1204,139102651064474),(1205,1085495068646342832),(1206,9335169527061703041229),(1207,1135043461780512846),(1208,76169041809058652980764698),(1209,391843957598208031),(1210,16107307057),(1211,576525631207882859),(1212,131951998935070),(1213,14161641672),(1214,133605092835482),(1215,129207717437594),(1216,15101305032),(1217,129207717478605),(1218,118211594215559),(1219,8855446048563836223518),(1220,1810641),(1221,15101255884),(1222,1035946125889290374),(1223,9150670557827942711496),(1224,16980254908),(1225,128657626120396),(1226,851282596235452572),(1227,138554572242993),(1228,14295908506),(1229,14094499994),(1230,16711950540),(1231,37783433413511580656353362),(1232,14094540954),(1233,1121528813870096557),(1234,15101305047),(1235,14765695178),(1236,5301944337),(1237,391856601981779999),(1238,16106766385),(1239,86871082909729),(1240,73449991975810790912344120),(1241,1135043461982617789),(1242,132506252378321),(1243,67707963308071667656384545),(1244,123709823721632),(1245,9335137983717805637662),(1246,8264979100320919912480),(1247,123155906789409),(1248,67078129041505),(1249,8707921659766498533514),(1250,136903626702872),(1251,14362927238),(1252,15033294944),(1253,139103993176218),(1254,133605831188693),(1255,133605831123098),(1256,1080950778497736734),(1257,67623992098848),(1258,123709152272538),(1259,67626475421728),(1260,139104597319868),(1261,118211594494102),(1262,8855405545307201470523),(1263,139102315061402),(1264,355814609279770649),(1265,6973675491067398676618),(1266,66496823744058005826723980),(1267,120960574546067),(1268,1884271),(1269,1135007169910759478),(1270,1099011915513651410),(1271,139104597278893),(1272,66524480471072),(1273,1035914782559559695),(1274,131956428628064),(1275,1103452285571088488),(1276,66526963531801),(1277,563012083009732682),(1278,515043206896254624415253381260),(1279,1121528813870252208),(1280,15101165721),(1281,9298280541963685781725),(1282,1085495067773632685),(1283,355801964828901393),(1284,265729972281516054),(1285,123709890470041),(1286,133605830647955),(1287,76167639874543794892013600),(1288,9335174031210079281335),(1289,1139544309810544779),(1290,4058720588815631785998),(1291,355801964828868625),(1292,1035914785378320444),(1293,6973707028360491966619),(1294,1085494518957400233),(1295,1121528814273126615),(1296,126456051982423),(1297,1080950781652090922),(1298,133055269986450),(1299,1135033562417815654),(1300,576525631207882811),(1301,576529479699906619),(1302,120960373448861),(1303,75264524642039040540377120),(1304,58827831902222),(1305,68727396507755),(1306,15906521293),(1307,1135024762096869462),(1308,563013179299782698),(1309,851282596570955932),(1310,75264635291046463315312792),(1311,9187577560622870356153),(1312,1121523315976364201),(1313,1121529913046130869),(1314,8966176093294126874824),(1315,1044962122311319752),(1316,139104597409997),(1317,1139547611231781084),(1318,1139547611231781064),(1319,1121529911972389045),(1320,614085967264501865862003089479),(1321,129207381934285),(1322,9298276039463033012434),(1324,1139539912435540168),(1325,66528239034471),(1326,129206710657163),(1327,139104530301141),(1328,1139544312227045589),(1329,74961702814824861019668632),(1330,1139544861982859464),(1331,75264524642103368145567896),(1332,9334899265998580588684),(1333,129206845006024),(1334,1121528814205984976),(1335,7583645710),(1336,66524480274457),(1337,1044962122311319761),(1338,6510313504),(1339,576514083986726944),(1340,576527829895405623),(1341,133605831123122),(1342,531472590289100870),(1343,569517102465524759047630012448),(1344,9335151511563212128460),(1345,1085495067505139857),(1346,123708816728209),(1347,806238351946498182),(1348,8855256863844382195744),(1349,86871619780641),(1350,68727597850734),(1351,391843406298734606),(1352,576525630872313915),(1353,76473450461721297466007696),(1354,9335115471763492241440),(1355,133053390217294),(1356,1134992876326101023),(1357,1116954835229605913),(1358,1040449725516931207),(1359,9335110968719057592490),(1360,544983389170819097),(1361,995364245313847356),(1362,139102516641946),(1363,1139544860908806301),(1364,9298240006267967611082),(1365,53330273763357),(1366,68727597850680),(1367,1080963972637048864),(1368,129207381516427),(1369,66526963695648),(1370,76473745650166570851860680),(1371,8117513196186397573151),(1372,136351656902713),(1373,66494978844439860935614506),(1374,133056611934331),(1375,698105774689484831),(1376,1139543212648267957),(1377,9335169527061367455956),(1378,118211594018951),(1379,6510313501),(1380,9335137998564367138989),(1381,16980476117),(1382,1139547061408858332),(1383,1085494518957547718),(1384,1085494518957662409),(1385,85767141728287),(1386,1121523315976626377),(1387,132506990485703),(1388,132506990485680),(1389,1040455773166428295),(1390,76171477315286115515269330),(1391,1094504467595583690),(1392,1139544311555875029),(1393,1044962120432017577),(1394,1044962121573015718),(1395,1139544311555612853),(1396,8295777898883607280199393268129810),(1397,12470530481261688553542),(1398,132506923581645),(1399,1040449725516685447),(1401,9335142493365351112850),(1402,103916332474506),(1403,14352192925980401221638),(1404,1094492920508293259),(1405,8892168412026620747834),(1406,129207381745803),(1407,463918595677175839),(1408,5903674262249740050567),(1409,1090001416717254861),(1410,129207784669323),(1411,127008761258150),(1412,1139540462862295195),(1414,70730277861627785152659610),(1415,130307833028779),(1416,9335115471767922434203),(1417,139104396075209),(1418,1139544311555645621),(1419,63475173277808086433841299),(1420,1089992070465749194),(1421,1103448437078892600),(1422,1085491220020101280),(1423,133606435250377),(1424,1085491220020125856),(1425,9298244509318174744777),(1426,62128916979737),(1427,9335169527061703000269),(1428,1053963272775221386),(1429,8929278094948869767372),(1430,16711778457),(1431,1139543212782420168),(1432,1085496717980688557),(1433,14832697501),(1434,1139544862318362829),(1435,1085496718383489169),(1437,16711868620),(1439,127558852821206),(1440,8116959251233207746591),(1441,8892389116998885998797),(1442,1044962120432033961),(1444,133605428011155),(1445,1139539913106481325),(1446,1139544860908806325),(1447,1139547609687875765),(1449,139103993176251),(1450,1089992620221554834),(1453,97318256050320),(1454,7674696810111240904840),(1455,716156463526002742),(1456,98967590625448),(1457,616566985867709923647262515232),(1458,1135039612953878729),(1459,1121528814071783651),(1460,139104933011671),(1462,114912522731674),(1464,76473745663681218024734920),(1465,9335174031211086110920),(1466,9187573052624927908041),(1467,6715326495144419672203),(1468,76473745663680668939722921),(1470,139104597410001),(1471,123159665287320),(1472,111064097464474),(1473,76473708765686172778922184),(1474,9335169526511544565974),(1475,20273039378020927273554197639621591080),(1476,100066833784975),(1477,14832722120),(1478,68723436552224),(1479,47834259185695),(1480,1121529913046376658),(1481,1121529913046393045),(1482,133604757094517),(1483,68727597342752),(1484,139104396075212),(1485,136354475983053),(1486,1117020815726657748),(1487,1139543212648112304),(1488,1044962121572753543),(1489,1044962120431968425),(1490,100067437764751),(1491,1121530463137489065),(1492,614092315158198623128081989830),(1493,5903674262249538740366),(1494,123709018079389),(1495,1139543210835968173),(1496,918831641232777354),(1497,136904298807411),(1499,139104932864221),(1500,1139547610023592096),(1501,9335174030110165172429),(1502,8892375600151817486536),(1503,680108418677530674),(1504,3758358545),(1506,9298280542513306992820),(1507,515044717463179285298995609736),(1508,62128917176352),(1509,74962367014719950362837190),(1510,116009685147786),(1512,616567288468577138173910843565),(1513,6715331001493094449206),(1514,8389402653),(1515,1085466478256726161),(1516,1094503917571096746),(1517,85214298890254),(1518,837769594638655542),(1519,68009641239055374371422353),(1521,123615100291544634567647238),(1522,1080990366620844071),(1523,1747451634491203618),(1524,132506251927705),(1525,1819509228529131554),(1526,576523981604839483),(1527,819754099772031030),(1528,126456051916854),(1529,16309305557),(1530,131953610055734),(1531,7583760416),(1532,133606435250389),(1533,9298194943326745714759),(1534,14765605011),(1535,1080994218401956011),(1536,1121528814138884321),(1537,103912103673888),(1538,12214722614),(1539,576514083919233041),(1540,123705595469969),(1541,70427603630808318149271692),(1542,139102986313901),(1543,129207784546474),(1544,1094503917571195084),(1545,1121529913046163637),(1546,139103322218649),(1548,1008924526245576761),(1549,9335169524304802873450),(1550,139102315413658),(1551,127008761233447),(1552,76473302842714567560478874),(1553,91816603287566),(1554,1035951071812124711),(1555,8744306190573187645482),(1556,1085497268072161425),(1557,4501501008774590709819),(1558,1008921229120831632),(1560,1139544310079357082),(1561,1121528813870399654),(1562,1121528813870399702),(1563,98416425255046),(1564,8966135548799832473746),(1565,1035946124077326470),(1566,133605831139506),(1567,1013424279126278301),(1568,1089983270278283350),(1569,8966135551548611543186),(1570,9298167906338033598497),(1572,76473708761179824372506832),(1573,1040455772025569414),(1574,128656887865482),(1575,576493191117905937),(1576,43432857034778),(1579,116012168577171),(1580,118211594109078),(1581,86871888756769),(1582,16241279087),(1583,121510464561305),(1584,1121528814205796553),(1585,131946630283296),(1586,123155771932705),(1587,9298276039463032750258),(1588,576527279737069624),(1589,68727060299805),(1590,62129789255694),(1591,837756402579759239),(1592,837756402579128347),(1593,8855274911783164182555),(1595,1080987066341130273),(1596,9298240006267967455386),(1597,1089970077414260850),(1598,837768498281513018),(1599,810742502202261534),(1600,116005389656143),(1601,123157852946465),(1602,8966176092743229816966),(1603,1094503917571063974),(1604,1094503917638443174),(1605,1139543212648366256),(1606,1121528812594897041),(1607,8966153565944704819334),(1608,128656954572938),(1609,130307229147339),(1610,8264961070528979189792),(1611,1139547611231781052),(1612,819711762869313590),(1613,8486321992267675230262),(1614,72542264296171569928200206),(1615,531481386717667350),(1616,1117015863494377505),(1617,1085496716369961130),(1618,120959836332171),(1619,129207381500043),(1620,123159598211216),(1621,1085494518957547689),(1622,8892141388778314014750),(1623,67706560945655462345572383),(1625,53330072436767),(1626,1094498967956816050),(1627,1103515514134028467),(1628,1121528814205984944),(1630,1035914782559707169),(1632,1008906382692761633),(1633,531481386717691983),(1634,1139544862318485692),(1637,9150666051479267508390),(1639,9298276032309361516649),(1640,1062978719843827884),(1641,1966191),(1642,576522878401634329),(1644,1116991675178483832),(1646,9335169527061702738093),(1647,123709890945181),(1648,124806650757288),(1649,98967590600871),(1650,8928926761944420384800),(1652,134156727894231),(1653,123615100178952994481725446),(1654,120959836577949),(1655,995413729243398294),(1656,1044962121572728967),(1657,1080950781651591198),(1658,128657626120331),(1659,1040418382992457758),(1660,1040418383730794526),(1661,1121521114201645228),(1662,133605092581515),(1663,1139543212648104124),(1664,9335174031206992150696),(1665,139103322218711),(1666,1116992772810154000),(1668,1139509673315147887),(1669,98967590600782),(1670,126456051646503),(1671,15705358447),(1672,9187564043226314096808),(1673,1139547611231748280),(1674,103911969792025),(1675,14942159955973921456143),(1677,128655343706227),(1679,963870386016215063),(1680,517946396499173398),(1681,1053944579600334891),(1682,544988887400448032),(1683,14831853600),(1684,517946396499173414),(1685,7896044219949998620695),(1686,1035926881885814886),(1688,1117019163639873575),(1689,133605092442262),(1690,133606300901530),(1691,4058639521273291726862),(1692,391843957598109727),(1693,576527280542244920),(1694,4353697344012589121555),(1695,123709488234656),(1696,123151745015823),(1697,43433930833951),(1698,2080555025),(1700,950361788171845811),(1702,129206173704365),(1703,1917039),(1704,131953811923116),(1705,576529479699947630),(1706,563012083009732667),(1707,1035914785915191329),(1708,1121498023584800846),(1709,1117027412125221016),(1710,66527433596983),(1712,123314123386407213708361757),(1714,74960116142588953004081182),(1716,1085491219214500000),(1717,55616380669045303061651592),(1718,133605428256915),(1719,5829819693471006720031),(1720,53331615801361),(1721,8560329705972183736487),(1722,9298249007968858775675),(1723,97315168149536),(1724,1121530463808970936),(1726,68723436617760),(1727,72845455256526777952116878),(1728,129758144340138),(1729,132506923409578),(1730,63172277740117775260721295),(1731,563016477834666016),(1732,1139544311153205436),(1733,1094507216374653142),(1734,123705796829211),(1735,136904298438801),(1736,76472675437228434505547921),(1737,8707655931444491026493),(1738,1139543212648366268),(1739,1135039059975954544),(1741,1139543212648169648),(1742,66524144861216),(1743,1089987120515678387),(1744,1139543211708489904),(1745,5829828728713110102049),(1746,62126165458976),(1747,9298275971835483349024),(1748,224307486441571),(1749,1121528813467697312),(1750,8117526762517664342156),(1751,139102986608828),(1752,76473708765689471985008826),(1753,1053959973032124502),(1754,1139547611231649980),(1755,963857189662777374),(1756,7859033637662647066764),(1757,139103321661585),(1758,68727060520992),(1759,1121528814205984849),(1760,55617266144289887205113992),(1761,124801818386491),(1762,76472675473257231524511897),(1763,576527830432440399),(1764,86322065752142),(1765,1139543212647948381),(1766,1094503917571178700),(1767,463914196019839007),(1768,4390834039735166697503),(1769,1085494517749383337),(1770,53330340937759),(1771,8634098644228005576842),(1772,9335174031207529119901),(1773,74961887138102023406616607),(1774,1085491220019675281),(1776,136355683164238),(1777,62870046285209169762017416),(1778,7583793184),(1779,8486213909171663159326),(1780,1089999763288317982),(1781,85771571437601),(1782,1135039063197180016),(1783,66496823753066854013345931),(1784,545000433883291704),(1785,7711459685072970612876),(1786,4464643554371925631001),(1787,136351656296505),(1788,126458199982199),(1789,1121530463137374361),(1790,1117019162029252638),(1791,1080962878159519856),(1792,136355683680375),(1793,5111711970866114490478215791067284),(1794,136355146301551),(1795,9335174030110903369933),(1796,98967926169768),(1797,576527830432489551),(1798,126456051982451),(1799,8633913994994351669371),(1800,133056611958907),(1802,138554170097787),(1803,128655343706190),(1804,1117021362931589240),(1805,1053944577990287390),(1806,76171477274726775934648440),(1807,138554169589871),(1809,138550948356203),(1810,1053944579600900150),(1811,1080992565912535083),(1812,6862900449925132443670),(1813,1135035759562022942),(1814,102265185058831),(1815,8929043849481914933273),(1816,1053968764628787306),(1817,1089973375009251358),(1818,9297996781647895527547),(1820,138554706968699),(1821,1116994974384054330),(1822,86871619936289),(1823,1117024661198004336),(1824,1035927980054863896),(1825,9150269673679834308631),(1826,265729972281516046),(1827,8855473044873370263623),(1828,391856600438267929),(1829,1094503917571096749),(1830,56220880485852659434766368),(1831,1134992874514653262),(1832,9150548929847785488503),(1833,1135033564296872055),(1834,1117024663345487984),(1835,391830761847857169),(1836,9335142504913243177129),(1837,5132066197314019215469570044534936),(1838,1080966173405610091),(1839,1080992565912625264),(1841,698111270704111638),(1842,1053968769125146726),(1843,1135043461848514770),(1844,1117019163908300858),(1845,1117015866649149592),(1846,1022435325195247754),(1847,66498668206754957038444558),(1848,136355684073591),(1849,1116971880411979792),(1851,495439394686681119),(1852,120960037904523),(1853,1117024656970113136),(1854,1080990362393010288),(1855,133056342974542),(1857,8855405545311429419120),(1858,74961665925842512922214550),(1859,531472590288904217),(1860,614088988508734372705903009818),(1861,711630870041329694),(1862,9150292210922848043128),(1864,1080990368768385136),(1865,4612231017210728382493),(1866,1094492917622554763),(1867,544988886527975456),(1869,130304208887976),(1870,76473708765689469635887285),(1872,1035914781552861214),(1875,837753101829955608),(1877,1053944577587634200),(1878,9297870667660967288857),(1879,1085491220019675289),(1882,4169428079254035374094),(1883,508963388580814865),(1884,139103322112160),(1885,9297843626821280489496),(1886,126458870489184),(1887,138553901154415),(1888,1090003058869862432),(1889,1053921484755689487),(1890,1135039055748030576),(1891,1135043453794582643),(1892,8928778137109336285215),(1893,1008908578696151072),(1894,66524480462880),(1895,133606435201239),(1896,133605428486346),(1897,481928594797756447),(1898,83018429759519),(1900,1089994267609227360),(1901,1080966173405634672),(1902,1116994970424639603),(1904,1053965470590263392),(1905,1117024664419237999),(1906,74962367019223544285446278),(1907,4169428084752130891790),(1908,66528037044249),(1909,1094492919233200275),(1910,9335137998015013822650),(1912,837753100084658209),(1913,126456320352314),(1915,1089999768120156262),(1916,70729023446979433211150459),(1917,355801414670401553),(1918,1121528812796518545),(1920,85214298890262),(1921,62128917184544),(1922,120959836577951),(1923,4169459600052776476686),(1925,114907086069792),(1926,76473708761182573151494313),(1927,9335137963375833579550),(1930,8855274888140710928435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80426b86d11019 0x22642858b071dee 0xacc0fa820d0d22 0x1e3c2f3870d04ae) (w 0x37a403182910cae 0x384455e891906f6 0xd32031c2bd0c46 0x3445794257961e)) (q (w 0x192425384a904ae 0x3844348817500c6 0x141a031cabd0b66 0x5d661e843b0a4e) (w 0x119215ec9d71379 0x149e07384d78cae 0x17442ec86111c31 0x149c21585b38b96))) (q (q (w 0x385403186570c9e 0x188e1bc837d1c36 0x188c00b843b0b65 0x385403186570c9e) (w 0x16ce17983791d56 0x2da454088b3002d 0x17641e48899149a 0x385403186571a26)) (q (w 0xde4755837d1c36 0xc2c31146918b66 0x38647558db30c47 0x26c2459c3790d22) (w 0xc2c45989198876 0x195c32786911c32 0x1a461bc8eab00c6 0xd3c459c3e90c91)))) (q (q (q (w 0x27c444c89530742 0x10ec108850705de 0x18c3118017187a 0x386c0d48e150d22) (w 0xde4755830b06fa 0x22ba311c3791c32 0x1a443118d1316ce 0xde470a80630b66)) (q (w 0xbc406f887e8b67 0x36cc52683a10a4a 0x120c24484910a0e 0x195c18b8d13115e) (w 0x16cc1bc8e1500c6 0xf9e2ef83e68c47 0x172a348c6570541 0x195c327869113ee))) (q (q (w 0x18c1bc86231c32 0x37c08680170a62 0xde42d9852505e2 0x25d41c6487f8a0e) (w 0x63249fc64f083a 0x23449f8dbb137e 0x191c59a834f1c2e 0x4ec0ab84a30b7e)) (q (w 0x386c0318a1307aa 0xbc24dece151132 0x141c6eb81e9005a 0x9fc72e88da805b) (w 0x36ec4df838c91b7 0xd3c606893f11b6 0x178432485ab001e 0x172c51a83e5040e))))) (q (q (q (q (w 0x11045fe8b4905e2 0x386c4de802d01fe 0x21fc28385b306fa 0x38541f383a11132) (w 0xb61bc864f00c6 0x9d4139827f1c4d 0x277c4df40ff8cb2 0x6c4313879e90ff)) (q (w 0x189c37648db8b82 0x23470b493f8dc2 0x9f415c86ec937b 0x189c3b5838d04ee) (w 0x9f410a476b8c9e 0x386c32c864f0dc2 0x27de3d087990eae 0x1e844fb85db0571))) (q (q (w 0x3fc3b587570f32 0x236c016865903f6 0x386c28389bd0c9e 0x26f415a837906fa) (w 0xde41be8e1b11b6 0xb62d9802d091a 0xd3c1b9841d13e1 0x12f41d085890c92)) (q (w 0x254a07fcdbb091a 0x190c2d785bf07ca 0x175c44c83a1181a 0x2a5215ac58505ce) (w 0xb9e44c83a10b12 0x2a0424e849b0125 0xad432785d10b96 0x3b84173839b0a0e)))) (q (q (q (w 0x383c70d80ff11b6 0xbcc2d98313061e 0x188c70c83e7005a 0x18c1bc8e1506fa) (w 0xbcc32b864f0c22 0xde401686231c32 0x1e843ab8364805b 0x24fc13e87e10f32)) (q (w 0x330c73240ff9b76 0x36cc2e7842b0cae 0xde4031802d187a 0xb9e32b8462856b) (w 0x287470785851591 0x2f242008e5f080e 0x63409d84a9079e 0x38540318ae70cb2))) (q (q (w 0xb4770883d011a 0xde41be8e1b0c9e 0x386c70a80ff056a 0x385c1bc85b306fa) (w 0x6b449f402d86f2 0x67c46d8eb9083e 0xdf470d83e7005a 0xb603183791c2a)) (q (w 0x3fe70a83e700c5 0x29942e882fd0c21 0x386407f83a107de 0xb471286570c9e) (w 0xad670a84bd1372 0x12f415a88cb1339 0x162a15ace1500c6 0x27bc1f78503128a)))))) (q (q (q (q (q (w 0x18c2ec8a4b07ce 0x70449f43139c2a 0xf947688492883b 0x3fc031881f0736) (w 0xc4e0cf82b50626 0x140e38f86270e55 0x6ec28184c90625 0x67c15a8ee11c2a)) (q (w 0x1bc03383d88627 0x24404781ee8b17 0x162c05a80ad0516 0x36446e28e0f0076) (w 0x236c70d814f12c2 0x18c5a484e7033e 0x38540dd85030992 0x6fc75541ef883a))) (q (q (w 0x3ae4770441d83de 0x67c70a8313083a 0x192412b84a88627 0x95e1b781590992) (w 0x221c32d855b18b5 0x95c0cf8c83097a 0x187c44142578626 0x6c43f8441d8d9a)) (q (w 0x16ce2e0861f0ab7 0x171a2e0c39f1685 0x131459345c78bb2 0x188e0038c3a8bb7) (w 0x37ba117c28b045d 0x74c5ef476b838a 0x221e2d18e76903f 0x33a465c5951e0d)))) (q (q (q (w 0xfcc58140cf8cde 0x32e00580ca8cdf 0x1a2432c1a910c9 0x60c714406983e6) (w 0x24d62d0893491b7 0x327a4dec5fd08cd 0x19d466a49f18c02 0x20d624788348ceb)) (q (w 0x184a4fbccd31445 0xe5405f4a578cda 0xa062088280817f 0x49a28cc6770a31) (w 0x167c2184127839e 0x13b601884ec8863 0xe32338c6710409 0x1824067438d8062))) (q (q (w 0x20e63368838819f 0x2f42532c1ad142d 0x19ac28e4a9583ee 0x152623d85488a3b) (w 0x1392140c07f0501 0x193c39744e589e6 0x2604246865a89e7 0x16cc0cf8873129e)) (q (w 0x95c189837b1c56 0x2a6430f86948cd7 0xdec715866b02b2 0x141a12bc31304ae) (w 0x10ec61e8471075a 0x1b4c0c5801501be 0xc4e12b802d00c6 0x107409d802d0f1e))))) (q (q (q (q (w 0x19ae70a816302c2 0x19ac30f83130f2d 0x58420e813b005a 0x34ea189ce1502c6) (w 0x1e3a20ec42b172a 0x3d426b466b93d6 0x1cbe04687d28d2b 0x19ac07a8257031e)) (q (w 0x2343e549eb805a 0x19ac07a8257031e 0x27ae4f5861f005a 0x32e44ff831d11e9) (w 0x24946f887e8863b 0x20cc59d898b101a 0x19ac32b83131342 0x5421d85cb0ba2))) (q (q (w 0x23d6031802d13d6 0x206c4928df10fe1 0x26844198b3b1316 0x174433586570626) (w 0x27ac00a843b0b96 0x23d430f8063005a 0x203430f881a8627 0xc4c1bd8e2a91eb)) (q (w 0x20f477043139c2a 0x20f632789d90c8e 0x15a491c64f1245 0x70c4b0817d0b16) (w 0x15e0f9814f0992 0x144492c843127d 0x7cc70c8eb91736 0xad41e1849280a3)))) (q (q (q (w 0x3894189825700a2 0x2492028c0ff005a 0x15c02889eb8392 0xc4c12b89231806) (w 0xb47128e1905fa 0x15e4f58e1880a3 0x374264826314d1 0x40c00380570272)) (q (w 0x14418f8e0f1806 0x3fc22d831304ae 0xdec7128e1905fa 0xcc4924051805a) (w 0xb4712825700a2 0x3ae2028c37b1c32 0x2fdc72f40578396 0x95c44c83a1166a))) (q (q (w 0x17840168e2505fa 0x4e206ec31300c6 0x12a416382cb0326 0x64e03185e10c8e) (w 0xf640c987d51079 0x18c2f08103000a 0x3b8201cc0390736 0x190c25684bd1056)) (q (w 0xe403185e10c9e 0x386407f805101ba 0xe61bd831304ae 0x385a028c49116e5) (w 0x397c12b80dd9792 0xc4c2ec85cb00a2 0xe42478ee100c6 0x25c755403986f6))))))) (q (q (q (q (q (q (w 0x3fe2158e25012f 0x172c07f891f1dc1 0x95c031864f0bb2 0xe475582fb0626) (w 0x3fe016837b1c4a 0x195c327841d08c9 0x3aac17d80e900c6 0x3fc70c802d1c4a)) (q (w 0x19fa01cc03906f6 0x1d5c3ac80ff95ee 0x1db407f86cc8327 0x67207fc1930c4e) (w 0x55c0e1896100ba 0xd441ad87590a06 0x1fd431387a08327 0x1ee431387988387))) (q (q (w 0x93c13d80fe84c7 0x70c327838b071e 0x64c1c540ff84c6 0x3bc07b8eab01fe) (w 0x110426b80df01d2 0xbf4031864f0856 0x3fc58d85ca81ff 0xc4c12b80630cae)) (q (w 0x389470c82fd0072 0x3be207fc02d06f6 0x129c67a85e102b6 0xc4c25e80630b96) (w 0x72c15a80568327 0x3a1c75540578626 0x3b840c9842b00ae 0xb4712865701fe)))) (q (q (q (w 0x3b8202bc03906f6 0xe6c2458b2d012e 0x11040f4815d1426 0x22bc2ec85cb0856) (w 0xc4c031803900ae 0xe61bd802d1c4a 0x1a5202bc2011225 0x3d434840979682)) (q (w 0x389401c8e1b01ff 0x193c17e89b1005a 0xb471280630cae 0x176407f85ca8327) (w 0x389470d81931c32 0xe4189802d00c6 0xdb41b48ce081ff 0x1d3c5c787948327))) (q (q (w 0x93e2158039005a 0xad632383f3192d 0x150429f81930742 0x1410643518bb2) (w 0xef4124844d0a5a 0xd341d0886b17fe 0x191c64b849d07e6 0x112c1a885d9005a)) (q (w 0xc4c07f88af0a0e 0xc6c04a435b80c6 0xd44689835b0326 0x93c45785070896) (w 0xb403186570856 0x3fc01c845b0626 0x93e1cd8992812b 0x12b425e882b0fdd))))) (q (q (q (q (w 0x21d412b864f049e 0x2ada18dc0630626 0x1e5401c874f04ae 0x25443a8899005a) (w 0x1fba1a8c0630626 0x264c25684bd10b6 0x21d401c874f1026 0xe6c03180950626)) (q (w 0x9dc611435b86a2 0x18ec56c85d7011a 0x19641ad839b1326 0x21d42e580390e9e) (w 0x2542e785070626 0x21d43e8835100c6 0x2560318313012a 0xd4625e8df10e85))) (q (q (w 0xe844d08a351611 0xc4c07f85cb0bbe 0xbf439c435b80c6 0xd6e127835a883b) (w 0x1824327882b1135 0xd446f88cae89af 0xd6c25684bd09ae 0x18c32b85cb0ba2)) (q (w 0xe41898257005a 0x193c64a4351812a 0x12b40468a8f06b7 0x20ac3a144d7897a) (w 0x12f4256864f09ae 0xc4c01c8257005a 0x175e12b89aa89af 0xf94321877b1751)))) (q (q (q (w 0x63409d84a907d2 0xe8c1d3878d011a 0x195c2eb83a108c6 0x18241898257005a) (w 0xd4421b842b012a 0x150a31dc4d700c6 0x16fc0c98a8111a6 0x22442038c4b161a)) (q (w 0xf3c1ec8401000a 0x2340c6813b0952 0xc4c12b802d0cb2 0xe9c3c680630736) (w 0x3fc32b84630746 0x18ec26b83510856 0x2f243c44543805a 0x150e2eb85428c77))) (q (q (w 0x15b44fb85550801 0x1d0c6dd86db0822 0x104632c874b1792 0x36ec2aaca931401) (w 0x64c32345d7936a 0x1a5614585bf0d23 0xe8429d82b90a52 0x20f6470877b0b06)) (q (w 0x1d0c41e8c070db5 0xe8c75084110bae 0x193c232810f08c6 0x1d2421b842b0cae) (w 0x95c01685430e72 0x25407f80390626 0x43e26b806306a2 0x1e2c3a9878306c9)))))) (q (q (q (q (q (w 0x26d42aa4287850e 0xe9c3c682870f22 0x34146b8878905ce 0xa1e17e86091572) (w 0x124c46e8695167d 0xa2c0044411973a 0x10dc22d84108a87 0x1e341d382e68823)) (q (w 0x1e24544842b0822 0xe420e82871b76 0x3fc215843709ae 0x182455c806304ae) (w 0x43c17e831306a2 0x1e1207fc02d012a 0x3fc12b802d012e 0x2e3c21589b0812f))) (q (q (w 0x25403186570c9e 0xb41ad410f85fa 0x25c25e84ad04ae 0x1cfc04a810f0626) (w 0x7a201cc03901fe 0x193c48c4095875a 0xb401c80150cae 0x2bbc0f4409780c6)) (q (w 0x20cc44c8e7912ba 0x10ec61e85070902 0xc4c55c82fd1c4a 0x18c0168039002a) (w 0x56c04a40ff8c12 0x10ec74a8d3308e2 0x25e07f8096812b 0x3fe19f863f094d)))) (q (q (q (w 0x3b4412788c70c91 0xe400a843b0422 0x22641898063005a 0xe400a843b0636) (w 0x3fc0318313005a 0x10ec43a85cb1c32 0xb401c80150626 0x12a2016c09700c6)) (q (w 0x25e25e812d1926 0x1662087ce450f55 0x4b675c8b1d082e 0x1e7a108c60114fd) (w 0x1d02127c7f10c42 0x286212bc7470c02 0x3bc43cf42878c02 0xc4e162885e85cf))) (q (q (w 0x81218dce0302f5 0xab42e743518bf2 0x6bc445435b887e 0x292c130885e835f) (w 0x26fa208c8af1b6a 0x1d3a20bc19f02fa 0x1a7c3c0441d883a 0x1e4417e881289af)) (q (w 0x23841dd84268aab 0xeee2d685b10b06 0x1e8a2cccbf70fd5 0x292a2ebc7810c06) (w 0x35aa130cdb504c2 0x10746d2463f8202 0x1a7e6a087428d2b 0x1d063e68a9b0e05))))) (q (q (q (q (w 0x1d2c34ac27f0d29 0x216e34b8702907b 0x21ae3a5808d0f99 0x1eb2069c10101a5) (w 0x2246462871f06c6 0xab622082ad0b95 0x23162548b550955 0x15ba463c0791269)) (q (w 0x263a2b3c5671d36 0x391c3e648dd88f2 0x1e3407a87469227 0x1e0431287929233) (w 0x94c03a8374923f 0x15ac324895f00be 0xf4c2be84c51396 0x2f22129ce3900c6))) (q (q (w 0x2cb476c87a705ce 0x18c129899d1732 0x248e12386251c72 0x18c2648ca700e9) (w 0x2bd42b540759c72 0x248e4918a96926b 0x3aaa4d8c1ab1c91 0x2e642488ee1119a)) (q (w 0x23361cd84ad176e 0x283a4f5cbdd0f2d 0x2a0c71a49f78c9e 0x15141ce8c8d0842) (w 0x1b84445879a8843 0x222e32789f70c42 0xe6c4458b2d0209 0x12b40bf8421049e)))) (q (q (q (w 0x2fec052417f919a 0xb0400b85cb014b 0x177430d8a3f08fe 0x15144668e1502fe) (w 0x2ef20bfc9230cae 0x118a210c4531312 0x233632b888b97f6 0x17c4d0842b002e)) (q (w 0x35346c1824519fa 0x114c0fc8b8b0742 0x248c70a84210a72 0x5fe0bf889902fe) (w 0xb442a688f305a9 0xb04670454d83ea 0x1f12160c5c710ea 0x24e3278c650126))) (q (q (w 0x13a6415869d09d1 0x11943c680e90e15 0x24e24e80931986 0xfec160842b0936) (w 0x12f4491865703ea 0x12ac06680728583 0x10ac049407390ea 0xc541a0855f00e6)) (q (w 0x5c51e82c11a02 0x2c7c248847f0792 0x248c2ec86570afe 0x275a039c4bd1132) (w 0x3b8428181bb095a 0x248c64b8073097a 0x24e1e48d1280e7 0xdd2039c4c900e5)))))))) (q (q (q (q (q (q (q (w 0xb06320890d0992 0xaf624582f30579 0xaf40cf8b5d0209 0x122c1e582c106e6) (w 0x226425684910786 0x6e4374407380e6 0x24a15ecdeb0e4a 0x1ce491889900e6)) (q (w 0x24e38a86210dfd 0x20c45fd847f002d 0xb0670a89230746 0x1e6a2bfc3d715f1) (w 0x1dcc04946418ed2 0x193c24884e88d3b 0x19040bf84ad049e 0x13a61cd899d00e6))) (q (q (w 0x1ccc12789971555 0x5fc2748b330c42 0x136c6cb464f80e6 0x1c7c0dd8641049e) (w 0x12b4127864f1666 0x2604274807302fe 0x294251407389d2 0x120c00b80730cae)) (q (w 0x2cb41e989231c96 0x10ac46640a59c2a 0x13a65ec888a82ff 0x5c32b8005048a) (w 0x13a2327ce1507a6 0x195c32781ed00be 0x12a45fe80171246 0x38541e984a30856)))) (q (q (q (w 0x120c0528e3500e6 0x141446640a5965a 0x195c6618a2689d3 0xf4c251864f8856) (w 0x1da632080731c2a 0x14142e48a431181 0x128c49185dd0ed2 0xf4c2418017014a)) (q (w 0x2960398e15165a 0x13a41dfc5dd077d 0xe7c24a89830856 0x3854052845b0736) (w 0x2fec34e44e99246 0x93c052845b1822 0x248c70a84e9133a 0x27ac0bf8a4e8d3b))) (q (q (w 0x38542748c110d3a 0x260a0bfc45b1246 0x3854320899d0c9e 0x13a4282858089d3) (w 0x248c4ce897f07a6 0xdf415744e99c2a 0x172c4d8824113ce 0x93c24a843708aa)) (q (w 0x19040bf809309d2 0x248c03980a508b6 0xdf43b989ea82ff 0x26c412083c90582) (w 0x19040bf848b049e 0x1bd2052c0a50126 0x2cea0bfc6e10c42 0x5c76882c187a6))))) (q (q (q (q (w 0x38540398923014a 0x1c7c3108732814b 0x193e1df856689d3 0xfbc72f81ef01b9) (w 0x123c5968b711dc2 0x1cc52584910912 0x3ae206ec923014a 0xfbc72d84a91436)) (q (w 0x150455a850707d2 0x292c68983c90a8e 0xb1442f8b691b6a 0x2940398261005a) (w 0xdd206ec0dd1246 0x37418a88691692 0x98401682c510be 0x29403989231b6a))) (q (q (w 0x128c30c82a081bb 0xd042af865712c2 0x36d4130831506ea 0x2cec00b8b2d03ea) (w 0x248c52580dd0afa 0xe820f7c0a500e6 0x396c1e4855f134e 0x2cec4ce81ef1a26)) (q (w 0x292c06e857d165a 0x7be0398923014a 0x340416883c90a99 0x36d406e857703de) (w 0x1cc05282611496 0x25ec2e540739246 0x32d2052c5e1058a 0x296052885f19c2)))) (q (q (q (w 0x118c5c78c991231 0x3762318ea108ca 0x1d3a0f7c53314ad 0x196a2a3c6f90616) (w 0x5644a7454d86de 0x1da606a879c8d3b 0x10823ceca851315 0x123c32d48698a72)) (q (w 0x1e9c2c887a49117 0x18f631e878e8b23 0x642460c3550e41 0x29841094191879e) (w 0x6b436f42138aee 0x1d2c0d1872c919b 0x24362e0898a91e7 0x1c4c3798dbb0fdd))) (q (q (w 0x248e0da81b90376 0x269e3f781c10de5 0x2cea4d8c007191d 0x3bc69e49d79342) (w 0x18c152802c93cf 0x32e41f789fe93ef 0x1c94627879e941f 0x28662828a0c9427)) (q (w 0x192226ac4d51b11 0x83250dc583098a 0x234c21d898505de 0xe841d4853b0a5a) (w 0x8121d4c9911436 0x1c1a4c2c23905b2 0x1c9251ec6f70376 0x28441ba4a3f836a)))))) (q (q (q (q (q (w 0x284657382611b6a 0x2e6252bcc9b0f1d 0x225c1464a698bb6 0x2cd45944a7f9b36) (w 0x2a5e21d8ac49507 0x64621581910945 0x148610085a10a41 0x30cc65c821d1a21)) (q (w 0x1bbc0d6874a843b 0x233646687389537 0x6a40d68be90dad 0x2ade5fc8dcc9557) (w 0x109c61683ed0945 0x67255ec3c30876 0x5f2562c0910206 0x2c03380db0596))) (q (q (w 0xb2e13e84de81b7 0x137e25f8a25094d 0x28963a581b10fd5 0x176415a4ac98d46) (w 0x2bbe5ae8376856b 0x364a578c37900e5 0x2bce1c7838b04ee 0x26fa187c30f1b81)) (q (w 0x2bd662d865b0dce 0x2bde08b81110d95 0x2540ad815f1885 0xdec61c40959a66) (w 0x249c2ae4af98876 0x203457c84fb06f6 0x57425583cf07ae 0x10ec04a811115ee)))) (q (q (q (w 0x181400a86570cba 0xb4c42785ff0036 0x23c0ce4af78bf2 0x2bdc3a74af9829a) (w 0x65c4eb4b038bf2 0x6c57b843b012a 0xb4c30280150bfe 0x2c265078b3a832f)) (q (w 0x2c2e6718ce11865 0x65e0cb83230ec1 0x3902586cd730a55 0x181400a81b70906) (w 0x2cca587c2d3109e 0x11ec3f34b1b88fe 0x181400a8603161e 0x1f9a587c2d3109e))) (q (q (w 0x1ca4587847b1056 0x213c30186511636 0x181400a84ad032e 0x3244d8465185a6) (w 0x141a587cc390b9e 0x17fc00d8b0f14a6 0x181400a8b3b0646 0x65c169884f0ca2)) (q (w 0x542ff801b0876 0x7a20cbc2d30c0a 0x268408b811102ba 0x2be204ac43b012a) (w 0x26047574651838a 0x9dc0fc42f785ee 0x2c3e2648cec95f3 0x13c41bc8e2f0e99))))) (q (q (q (q (w 0x13c638881bf048e 0x1e4c3a6c379048d 0x205c5788204963b 0x2f0417d830b0f26) (w 0xc400d87cf0b46 0x2bc638886f1037a 0x182c1c7c031071d 0x2c9e0e98ce4963f)) (q (w 0x2c9c2788d690fd9 0x2c7c13b8d9b1032 0x13c43f6860b0846 0x13c63058ec115e2) (w 0x1c4427882fb1639 0x167403187da89e3 0x35d2278c4f11016 0x18c500847d106a))) (q (q (w 0x13c462e87db0e23 0x81476487ce9017 0x6e018801b0b2e 0x33c25588250f25) (w 0x182c3f6800702c2 0x20cc46248259016 0x182c4128bdb09e2 0x142457687cf011a)) (q (w 0x38e400d881100c6 0x3102412cc5d0fb6 0x13c441283cf15fe 0x142457688030f9e) (w 0x204462e87db00c6 0x14245768b990036 0x204462e87db00c6 0x18c441548038036)))) (q (q (q (w 0x1fb4018881905fa 0x1d343c9880b0c16 0x3a723a6cc5d0fb6 0x31ec4b3824706d2) (w 0x366c44b85770512 0x1f6c03188030e9a 0x182400d881118ba 0x182c27787ec8037)) (q (w 0x6e00d84071016 0x91e5ed88d10955 0x1f7a3a6c9a11659 0x60c39188170906) (w 0x31743ed807306f2 0x23400d881709e2 0x3174165401b8f9e 0xc43fc87bd0eea))) (q (q (w 0x6e00d86f10c16 0x13c653f830d19b9 0x253200dc01b10d9 0x89c5d1460b9b42) (w 0x1bc64d18376844f 0x6c5c18ebb14b5 0x11cc23c8ecf0e26 0x2372391c47b0e16)) (q (w 0x1c8c38789b50af2 0x1c8e239898b08f6 0x33441bc8d9d0df9 0x15e428288b104a2) (w 0x18323bac19f04ee 0x17cc38a85d30cca 0x2c843ba801b1706 0x14c423d871308f2))))))) (q (q (q (q (q (q (w 0x262c2bc85af0b82 0x26043918473136a 0x2a3400d45c188f2 0x1c3c2ca847b0e26) (w 0x2b723bac7030b82 0x18ac3ba8bcb08d6 0x1c8c239847908f6 0x152438a45c18b82)) (q (w 0x32dc4ec45c18b82 0x2214102802d0676 0x1bf42fc89770036 0x1c0c2cd803106f2) (w 0x11ec38985c10e1a 0x21e438a472388f2 0x1bf401885f90e46 0x166c23d871306f2))) (q (q (w 0x1c8e38185c10e1a 0x166c3918eab0409 0x1dd638185c10e1a 0x266c09d835711d9) (w 0x1dd42f9801b0876 0x1bfc386847b0e26 0x11e42e087231d56 0x75c0f989fc8eeb)) (q (w 0xdd44ca84710132 0x1bec063837d02d6 0x266c446864912be 0xf941f583e9153a) (w 0x1bf4768843b07aa 0x262c2f985f90036 0x1c8c23d871308e6 0x30720b5c4791302)))) (q (q (q (w 0x11e423d80970876 0x166c0b58204812f 0x1c8c75587030e1a 0xc43ba87150b82) (w 0x75e13f8ed282d7 0x1c321f5c5f31465 0x1c4c2fa85c11466 0x1c8e0b5870b08f6)) (q (w 0xa7c04b8a351621 0xb475589f70552 0x11e444285c11316 0x166c3918715040a) (w 0x17d42e087030e1a 0x11ec389870f0cda 0x1c0a04bc16b0e16 0x1c3c33685f51b8e))) (q (q (w 0x25c031847b0e26 0x1704386816b0e16 0x11ec0b58c48812f 0x25e2398097136a) (w 0x187c38585f51b8d 0x1c4c38a86650e1a 0x25c2e0816b0e06 0x9f436b409788f6)) (q (w 0x2f601880bc82d7 0x15dc5898acb092d 0x11e62d18702840b 0x1daa2e0cc870035) (w 0x48432840db81b6 0x2cec15a801a8243 0xd061a0801a856b 0xa6c69482670665))))) (q (q (q (q (w 0x14762b8851c84cf 0x1c1430289c10e0d 0x2f3464346658dfa 0xe8c1d3819d0e16) (w 0x10ac37d8a7d0122 0x3aac26489df1692 0xdec33280750126 0x1814090814f08f2)) (q (w 0x28f41be86fd0e0a 0x67c08287071c7a 0x24437d41218e06 0xf3462c819d087a) (w 0x8c451c87148ccb 0xf5c03284c90036 0x23da032cca70afe 0x1a4055870f045a))) (q (q (w 0x1c544c2827704fe 0x36a034c70d000a 0x3aac03484c912d2 0x1994047806700ca) (w 0x53c090837b05ce 0x28f423c837d0dfa 0x67c08286771c7a 0x30f400d40658e0e)) (q (w 0x1b7c03e878480d3 0x1bcc03e87d08243 0x33406884a6845b 0xb425e82c5055e) (w 0x4b625e812c88f3 0x199630c80e5012d 0x52336c4bd094d 0x173c00d46778cc2)))) (q (q (q (w 0x13d627a801a8b9f 0x1bee3a383450e71 0x1436289850d0b71 0x52265c4cb1581) (w 0x21d400d451381ea 0xa4e29f82928e0b 0x1c016885900c5 0x26c400d47238016)) (q (w 0x1e4e3738c5a8eeb 0xc451547bd8cb6 0x1f6e44589be8f9f 0x1f7e386861f0e29) (w 0x1fb63e9861f0f95 0x187c3ff47f9920a 0x202e0188e0a9007 0x1b5e36d81a90dad))) (q (q (w 0x1b5c0de81ad0df1 0x2b742f189ec8daf 0x1f6601887d88bc7 0x1e22408c0311451) (w 0x19ce3c287910ce6 0x205e0188cd31451 0x1a3a40cc0311aa5 0xc41a8468f8062)) (q (w 0x10ee21d801a86a3 0x6a152c2a50035 0x178400d45dd8bba 0x17262e4801a8bc3) (w 0x6a2e5c5cb0035 0x141400d45cd8b9a 0x17b62da85ec8a0b 0x142a412c8590035)))))) (q (q (q (q (q (w 0x171400d450b8b6a 0x16fe2df801a8b8b 0xaca1c4c0310711 0x176400d42b38b6a) (w 0x177e2ef801a8bb3 0x184a308c0310c21 0xc430646138062 0x183e018860e8c1b)) (q (w 0x110a21bc4370035 0x110400d44438b6a 0x10fe21f801a8883 0x18e22e1c5c30035) (w 0xc431a46398062 0xade2da82b68c6b 0x6a154c2a90035 0xc41c542ab8556))) (q (q (w 0x1c6e2da871a8717 0x1422415c97d0035 0x273c00d45098b6a 0x216652a801a906b) (w 0x6a436c03114ed 0xc453c48759496 0x2216527801a90f3 0x6a458ca610035)) (q (w 0x16d456148d195ba 0x259e570801a91bb 0x86a418c8310035 0x273400d421b8062) (w 0x25f653d801a92ef 0x6a4cdca5f0035 0x2dd400d49b19726 0x273e56f801a939b)))) (q (q (q (w 0x6a4fec5b51655 0x16d458c4a2996d2 0x28e62da8acc9457 0x6a525c03117d9) (w 0x2fcc00d4a4f9796 0x297e5a4801a94ab 0x6a530cc430035 0x30c400d4a779826)) (q (w 0x29ee0188c4e94f3 0x6a0cac5b50329 0x319c00d48af915e 0x29fe0188a9094fb) (w 0x6a522ca450035 0x16d466e4a9199d2 0x2b2e64b801a9587 0x6a2f5c5b50bd5))) (q (q (w 0x30e400d4acd9a26 0x2b7e67e801a95bb 0x6a526ca4d0035 0x34cc00d4ae19a6a) (w 0x2bfe58a801a95e3 0x6a192c5b50649 0x376400d4b159b6a 0x2b9e573801a9633)) (q (w 0x6a521ca430035 0x2f6400d42d585aa 0x2c7e6b6801a963b 0x3592017c02f0035) (w 0x16d43624b278062 0x235e2da88d68d8b 0x39c2594c03118d1 0x16d473f4b2b8b6a))))) (q (q (q (q (w 0x2cf62da8de09673 0x6a140c0310501 0x16d471c49ed93da 0x2d0e767801a9683) (w 0x3b625a3ce950035 0x156400d4b498b6a 0x2d462da8db08ab3 0x176a337c5b50cdd)) (q (w 0x3b9400d45db8b6a 0x2d5e2da8e3296ab 0x6a272c5b509c9 0x283400d4b599dd6) (w 0x2d762da8e00941b 0x6a477c8ef0035 0x16d44b74b679da2 0x2da65bc801a92df))) (q (q (w 0x25b254ac5b51529 0xc410a496d8b6a 0x4560188114842b 0x6a2e3c5c70035) (w 0x113400d4b6b96e2 0x251e0188946889b 0x6a5b7cc890035 0x16d472c4b71996e)) (q (w 0x2426018890896e7 0x6a188c3110035 0x16d45e2431d863a 0x5d60ba801a96eb) (w 0x6a031c5b500c5 0x16d448b405180a2 0xf9e1f3801a922f 0x23125bccb910035)))) (q (q (q (w 0x16d412948c58b6a 0x986130801a84a7 0x6a5bdcd010035 0x215c00d42138426) (w 0xefe1df801a90af 0x247a208c4110035 0xc429a491f8b6a 0x137601884dc8a6b)) (q (w 0x284a03ac5b500e9 0x15fc00d4a138062 0xd6e1ad801a8aff 0x6a156c2ad0035) (w 0xc431e40a5814a 0x193e327801a8c7b 0x6a1d4c3a90035 0xc416544d589aa))) (q (q (w 0x286650c801a8597 0x23a255bcab70035 0xc40d748e98062 0x13c62da84f0835f) (w 0x1c4226fc5b509bd 0x2af400d47118b6a 0x2bce0188af2957b 0x6a5c1c5b51b3d)) (q (w 0xc44c24b8b9cce 0x2616508801a8063 0x29a204ac0950035 0x2a5c00d45b58b6a) (w 0x29a6642801a9423 0x6a54bcd8b0035 0x334c45a401b8bc6 0x233e0e788ce8bc7))))))))) (q (q (q (q (q (q (q (q (w 0x22d25c7c6011169 0x343c45a4b918bf6 0x2e5603188b49727 0x18e25cec43b1921) (w 0xbec1c546398ae2 0x28f604b8a3c9747 0x2ea63cd859b0f49 0x17a25dacb5d1169)) (q (w 0x17a632486470b06 0x22d25decd4f1169 0x16241254bc38bfa 0x2f1676587a68497) (w 0x29d25e5cbc90f09 0x2a343cb4bcd836e 0x2f466028bb4979f 0x11ec37e8bcd0f11))) (q (q (w 0x2f3638e84ad0906 0x2f666818d270f11 0x6960d2837b0e71 0x2f3c681878917b2) (w 0x1c746028bcd0f2a 0x2f3e53a8788979b 0x2a3231ac5710c69 0x2f763ca8bd9980a)) (q (w 0x2aba5efcb5300c5 0x1e243248be18b06 0x22d25f6cb3b08f6 0x18545d08bf39c1a) (w 0xdb45f78be10c86 0x257473c875517da 0x2d3c23d8789180a 0x6dc5e68b3b17be)))) (q (q (q (w 0x120c37e847b0f12 0x1e240db83af0e3a 0x1c74241847b0dfa 0xebe2098f02836f) (w 0x1e441d786ab06bd 0x1d4c3c580630b6a 0x22d43cb87950f06 0x29d425b84b50962)) (q (w 0x6dc5ae871d180a 0x19c20d2c71d034a 0x262c5ee879717be 0x1e5460281a50f12) (w 0x27020d2c1b716ba 0x6de48f8c0516ba 0xb321afcc051381 0x2abc2c186491346))) (q (q (w 0x247c256835f1c1a 0x6940db871d0376 0x6de38e81bb14ea 0x25c55c81b50715) (w 0x6dc3c4847b08fa 0x6943c0871d06aa 0x6ec1c541b78f2e 0x2cec41987891572)) (q (w 0x1e0438e83551316 0x2f5438e41a5834a 0x2f72166c1a5036e 0x6dc166878908f6) (w 0xe6c73541a5834a 0x264c22589fc836f 0x30145c28b94859b 0x139c0d280150bfa))))) (q (q (q (q (w 0x1e3452b821686bf 0x1e2c166866f14da 0x69400a85fd180a 0x85e3c286090f22) (w 0x85a166cbbb1731 0x1e1420586ab0d86 0x12c425a87830f16 0x101c3c8835f059a)) (q (w 0x2f2c256871d09de 0x28aa10bc71d0376 0xb361cf83d3098a 0x85e10b8ac70e39) (w 0x22d21afcdbb0dbd 0x112c51543af980a 0x17f41d744138946 0x186225ac1a5002a))) (q (q (w 0x12d448f871106f6 0x12d60d282170f12 0x4ec388c18b0e71 0x119421584a71262) (w 0x542fe891f036a 0x280445a86fd097a 0x1c746028a390cde 0x1e2425e80150bfa)) (q (w 0x2e8625a81a5042e 0x26f43c683a30a51 0x190c28589f10c2a 0x267433782cd0f0a) (w 0x1e2425e84b51742 0x85e0d28015042e 0x1e5a25ac1cb1571 0x542fe82171032)))) (q (q (q (w 0x1e120d2cc05034a 0x1bf46c786df1df6 0x1e5423d848f1a3e 0x85e39c81a517b2) (w 0x363c39c8121031d 0x347c36f81a7034a 0x69439c847b1b1e 0x3441a6466f8dfa)) (q (w 0x28b42b18aa50886 0xdbc0ac8ced0a92 0x134c03a80631472 0x85c3cb866f17a2) (w 0x744192466f834a 0x85c3cb866f091e 0x53c4a74217834a 0x69440cc1c70cdf))) (q (q (w 0x12b45e78217842e 0x1ce410b87890362 0x2eee25684ea9743 0x1e225e6cc6b0e39) (w 0x2f6637e81bf097a 0x6ec0dc835f0f11 0x2d7a5eccbd906bf 0x2f760ce80ad00ce)) (q (w 0x2f665ec84c90e39 0x1d525f0cdbb1981 0x23c0488bd313ca 0x4a40ce4bed813e) (w 0x5c44c8412997da 0x89409c41298252 0xdc41b98b5f17de 0x2ac09481810ed6)))))) (q (q (q (q (q (w 0x5cc4c8412997da 0x4a40338b5f033a 0x89430b412997da 0x5cc5af81390c8e) (w 0x2b45ee806702de 0x1e320b9c1290166 0x5429687911dce 0x1bc41989c70b62)) (q (w 0x5e4112821f0456 0x371406a8d6b17de 0x2d7c5e987551b22 0x1e404780910f0a) (w 0x36ec3c4812902e6 0x36446e28bee8253 0x4a4019803b17a6 0x4a65ec819f17c2))) (q (q (w 0x4a6094835f0e39 0x4a437e81b50e39 0x6fc40c878882e7 0x5ce0b981290dfa) (w 0x1bf40b981a90e71 0x5ce46681298252 0x13e4243883f12c1 0x7040de87890dfa)) (q (w 0x1b7c5ec819f02e6 0x6e438e41738252 0x4a609486df02e6 0x1bf20b9cf0513d5) (w 0x6e436f81b50dce 0x6e638e81bb0f12 0x6f609c8b5f1981 0x2f74660435f833e)))) (q (q (q (w 0x19c500835f02de 0x6e40cf80ad00de 0x1d545628cc086bf 0x19c0cf816f01aa) (w 0x19c0cf81bd0372 0x5be1f88a010372 0x2624660876b16bd 0x6f60dc819f0272)) (q (w 0x185e12c837b06ed 0x6e40cf898902f9 0x35c6608617029e 0x5bc0558c09037a) (w 0x6e4094819f06be 0x23c048875482df 0x330440f8a00837b 0x6e45af8755018e))) (q (q (w 0x5bc0cf8139004a 0x5e45d0882a86bf 0x19c02e80590246 0x941af800b011e) (w 0x5bc0dc819f0272 0x48e6048cc0804b 0x9406a81bd0372 0x3542012c1b902de)) (q (w 0x4e605580ad11c2 0x4e40de814b119d 0x20cc03788f91982 0x67c23e84770906) (w 0x5be01281350372 0x10d46c282c715dd 0x4c41bd814b033a 0x3342e54131826a))))) (q (q (q (q (w 0x67c098812286bf 0x48e01281b90252 0x60411282c717dd 0x107c26888f9016a) (w 0xe7c0dc819f1b1e 0x262412c80a68263 0x6f405580ad0272 0xe7c09181311982)) (q (w 0x9409a81b9033e 0x48e4f588b4804b 0x2cb4660884d06f6 0x4a401281319402) (w 0x4c2012c16f180a 0x6e4094802500de 0xdda012c16f180a 0x2ccc0bc413184b2))) (q (q (w 0x33040de8bd301aa 0xcc01e81b9033e 0x6e460480250136 0x4e6163831e826b) (w 0x6720b7cc090371 0x67c6608bd3025e 0x4d401280330372 0x5cc405402582de)) (q (w 0x121c453883f0f0a 0x1e245f484f90f22 0x4a40cf88cd0382 0x4a601286df0372) (w 0x6e40e08a0b0f11 0x9609480250dbe 0x1bf40d488190e71 0x1e22094c1b9004a)))) (q (q (q (w 0x9437e8129037e 0x4a66fc88b4804b 0x107c22589891459 0x4d632f8796825f) (w 0x5be3c08791180a 0x5bc26a834f0179 0x94211841f025e 0x1e746c7884d1812)) (q (w 0x4be0e98bad042e 0x5401284e30e71 0x262c1e98b6682df 0x26820b9c21702de) (w 0x944c5843b17b6 0x10ac4c941b9842e 0x5424b8aa10736 0x1bf40b988ef0372))) (q (q (w 0x1ce410b84bf0f2a 0x4bc36f807f1032 0xd3c2a541738f0a 0x11ec30c8a168373) (w 0x4bc36f8025091e 0x6f63c288190e72 0x5ce0de847d02e5 0x1e140128d8d140d)) (q (w 0x206439c812f0dbe 0x7440b786fc837b 0x4bc090845b037a 0x52097c8190e72) (w 0x33b2097c12f02e6 0xcec157416f87a6 0x38ea0b9c2c50c8e 0x9646d041bd832e))))))) (q (q (q (q (q (q (w 0x161418fc2611596 0xb4c44d8af286ef 0x382412d82bd14ea 0x16140f981f70512) (w 0x2b6425e84c9095a 0x124a12dc8990b0a 0x26d44708c2d16ce 0x192412c8ad9061a)) (q (w 0xc7c2c2899b04b6 0x1cc45a425b8b0a 0x15144c485aa863f 0x16b2243c5851132) (w 0x19244f782590c2a 0x1e7a243c585090e 0xe2c0cf81bb025a 0xe22249c71f09ae))) (q (q (w 0xccc49382fd04ce 0xdb41a780630536 0x134612d84871586 0x124a30bc5d10c1d) (w 0xdb41a782d309a2 0x96c2438ac306e6 0x134654780148927 0x96c24385b50925)) (q (w 0x121e491873084b7 0x124e38f81bb0f3d 0x184a32fcad7159d 0x2edc13046138a62) (w 0x207e13b838e8dfb 0x229e144806d0169 0x258a466c6a30e95 0xdf401248f9877a)))) (q (q (q (w 0x258e1e580ac9247 0x264603281bf147d 0x1f624e3c4c9097a 0x30544e349ef80c6) (w 0x23365ab88cc938f 0x1ca24e3c9c7137d 0x21fa503c7e70376 0x1124661487f8cda)) (q (w 0x2bc2218c40d0862 0x3260348a0d0192 0x2c444d0444994c2 0x262c42c84bb146a) (w 0x2954034843b08f6 0x1a45b88a908977 0x12ec5e74a0b8892 0x282c2568449004a))) (q (q (w 0x37c012818a9417 0xf4c28383ad08e2 0x129c09d8b671416 0x283621d89310e72) (w 0x9406f8e63094d 0x1e2421d89310e72 0x34da506ca0d1316 0x11c41d187851186)) (q (w 0xf3c4988739141a 0x2836602843b16ce 0x10343c88b990245 0x1e2459d886d109e) (w 0x1e142838b4307a6 0x10ec0128471075a 0x28346028b671416 0x37c08b871090db))))) (q (q (q (q (w 0x129c09d802510da 0x181c33947118876 0x181e22d860908f6 0x1e2423e8ab9128d) (w 0x16ac3c886071792 0x148c04180890006 0xecc7128d370a2a 0xe8451a83d30f0a)) (q (w 0xef46028455107e 0x11c438e85cb0746 0x297c06687810e72 0x2dc58f815b018e) (w 0xf3c03087110eaa 0x1e0c3a98b67094e 0x20e505843b004a 0x12b401289a5179d))) (q (q (w 0x282438e40838106 0x4bc373804e8767 0xf7c26d404f804a 0x2ba402486b307a2) (w 0x1e0c3a9881d0806 0x10342ca8553004a 0x228435a8aea8093 0x266c32f83a0877b)) (q (w 0x181e2828aed0aee 0xef2339c083152d 0x1e545598e970812 0x5401287830f16) (w 0x48420143bd8106 0x14c42d584070836 0x2bb42bc84fb0a36 0x111c66141218b3e)))) (q (q (q (w 0x5401283bd14ea 0x18640908b2d0106 0x19cc3c68df90306 0x5407680490f22) (w 0x2c4c52640498106 0x13c3c441218aee 0x60c30c87810092 0x4d43c040498106)) (q (w 0x123431d404f8b2a 0x1e4402782d5149e 0x11840c18619004a 0x20c00a83a70f1a) (w 0x312a027c0490746 0xe8421b8add000e 0x20c40278aed0a76 0xe8c1d3878d0a0a))) (q (q (w 0x12604180150092 0xee435586c30435 0x13bc1f184af0c1a 0x1e545ae86a514ea) (w 0x1e0c3c58515085e 0x18ac10b8789004a 0x13ba027c50b0f22 0x2cec00a4135880e)) (q (w 0x22d42fe8b5d0437 0x2e6454443b9980a 0x18c30e87970f0a 0x85c3c480250772) (w 0x5641e98b808773 0xe6c0d2891f00c6 0x100e5e883bd8772 0x160c5368e0d075d)))))) (q (q (q (q (q (w 0x85c3c4840d0f22 0x1e1420383b9077a 0x9427787970806 0x2f2a1d7c2170f12) (w 0x111e10b8789004a 0x13ec576804f14ad 0x111c3c883af0772 0x13c060878c88c3)) (q (w 0x118420186090f1e 0xe6435b84b30d86 0x13bc22387850816 0x9453a84af0f16) (w 0x85c3c483bd180a 0x1e0c1dc83db075e 0xf4c2bc83f88183 0x103c36f806f0182))) (q (q (w 0x101c22387910f0a 0x9453a84ef095a 0xee410b8789034a 0x69609a8a6c8183) (w 0x943c8804f0af2 0xebc1dc82170f12 0x2f2c0608e0d0806 0x13e10b8789004a)) (q (w 0x2f02060c5950f4d 0x1c1c3c486e905f6 0x19c43e84217820a 0x56c0ae87588733) (w 0xee62c988b4875f 0x14621dec4bf1459 0x165440843db85fa 0x111e12b88b48807)))) (q (q (q (w 0x22d2230cda30ecd 0x167476145198b42 0x16ae71588b48a37 0x15ba304ce151169) (w 0x2542306c1e503d2 0x1b34356875909fa 0x1fa4518879e89fb 0x175e0cb85d68c77)) (q (w 0xb2339cc4b09f9 0x19cc2e446a5923a 0xb40f4875506f6 0x1aae3e18df88ce7) (w 0xb470a82c5055d 0x1ade03a88b48d67 0x28aa361caed00c5 0x22d2388c39f07a6))) (q (q (w 0x21e400a4755832e 0x20c628380688f87 0x1f0216dc2db1169 0x221c3d7486d93f6) (w 0x1ec407a88609413 0xe541cb899e90c3 0xe4c2ce8c2a933f 0x1e642a98263072e)) (q (w 0x282e1bd873c84c7 0xe4c1c88263110e 0x18744cf4a0d8f5e 0x3b3413b81b8933f) (w 0x25420dcc2fd071e 0x25461ca83970c4a 0x28261c983911411 0x141450bcaed156d))))) (q (q (q (q (w 0x28c65048a0a945b 0xe8415780cd1069 0x7dc12d8aed14fa 0xb4c32f821d19a2) (w 0x28343dc8a310a0a 0x28c42bc8ab69463 0x2542506ca0d0f72 0x118a506ca0d0bfe)) (q (w 0x1e621cac3950722 0x282439e8a0d06f6 0x185e298861688c7 0x14861cb83910a41) (w 0x118c506c7b70c06 0x12f45b889d888c7 0x20743d74a318f66 0x28c43dd83930722))) (q (q (w 0xb4031833b08c6 0x28c62a9861f0f82 0x9cc17081871415 0x118c3dd827f0b2e) (w 0x36ec3804a3f85fa 0x6c40d486e30f66 0x28c445a4701835a 0x293e23187bb0b2e)) (q (w 0x6c43718d8f0f65 0x1f6e39e87db035a 0x1eec1cb839313f5 0xad43e049fb88c6) (w 0x1ec42fc87bf13f6 0x2b3215aca4f0c0a 0x1c142a0846b168a 0xdb41b4833b16f6)))) (q (q (q (w 0x1efc3d882b510da 0x180c2fc86050f6e 0x1eec1cb8393149e 0x165c51887d908c6) (w 0xe3a15ac4630f76 0x118c3dd827f0e02 0x1f043df82fd1416 0x1c062ff87bf133e)) (q (w 0x187459d8b530f81 0x1eec2cb88b510c2 0x1c1639e85ff08c6 0x1c12290c5210f6d) (w 0xad43dc870106f6 0x173c2508b1c8e03 0x128628283470692 0x2a3c06f8af10f61))) (q (q (w 0x12843d7808d120a 0xad43dc873d0fb6 0x195c290837b0e02 0xe5c1c888208943) (w 0x183a1cbc4630f76 0x2dbc33f8531057e 0x1d6c3da81fb03fa 0x93411d869b147e)) (q (w 0x1edc17e83230002 0x2dba000c7b9072e 0x413781fb0c26 0x118c3dd827f0b2e) (w 0x1efc1cb87b705fa 0x1eec13f83890f72 0xe3c3df82fd08c6 0x195c25087bf05fa)))))))) (q (q (q (q (q (q (q (w 0xad423187bb04fe 0x1a8c3dd40018e02 0x8242e041fd88c6 0x8fc0f28b61075a) (w 0xd6c1d08c0f0486 0x1ec453b89cd1362 0x7f42fc86050f7e 0x450687b90a0a)) (q (w 0x2ee2000c2b50e02 0x1ecc20386e3039a 0x20741ff873d00fe 0xe4c1c88887080a) (w 0xc43e087af0b2e 0x9fc00087990b2e 0x303a03fc4630f76 0x26c416c83a10462))) (q (q (w 0xb544e685050f82 0x1efc13f807f0f72 0x195c2eb85ff0bf2 0x1e6423187bb05a6) (w 0x1414290407f8002 0x98c3dc82d30892 0x1fc4a8800100fe 0xe52000c0010f32)) (q (w 0x600087b10c0a 0xe3203fc51d139d 0x282439e41cd86aa 0x6000878306fa) (w 0x7f61e988fd094d 0x163c0f985511489 0x8ee47085ae8413 0x7e00f8259051d)))) (q (q (q (w 0x2d0211fc62511f5 0xdec3a8426386f6 0xad60d4890484df 0x2e0215fc3791681) (w 0x82c47c843314d6 0x10cc4cc42d9953a 0xe460d489e086b7 0xe441c9c8330e29)) (q (w 0xf4c15f87970fa6 0xdec3a8861d00c6 0x1fc21cac61d1682 0x6843a843979316) (w 0x4ec0ac815f0e66 0x1d420afcb410c3a 0x245c1bd81bf13c2 0x262c41987d30fe2))) (q (q (w 0x2d0430e82bf0f2e 0x1fc46228bc887ff 0x128623e871488c7 0x3c143e9846302be) (w 0xfcc762816f0952 0x187415f87971b06 0x2d041ca80630ad6 0x6ac53a439587fe)) (q (w 0x12a4256839707e7 0x10cc1d0845d122e 0x187413187510956 0x98c0af839284c7) (w 0x57e30e82bf0f2e 0x14241a488690951 0xe6c5a0806315da 0xafc592879684c7))))) (q (q (q (q (w 0x245c30e8bb30fe2 0x57c1318ec50906 0x196413a415f872a 0x98c046826e84c7) (w 0x18745a083950462 0xeb4309852c84c7 0x98c0fd8201100e 0x90c49d81e50cae)) (q (w 0xbf41ca80631682 0x3b1c30e82bf0f2e 0x57e30e87d302be 0x1df432c81ad0595) (w 0x430e86f50ffa 0x1f4c4f0839283cb 0x57c1e982bf0f2e 0x57e0d8861d00c6))) (q (q (w 0x245c33281a9031d 0x7940af87f10dce 0x2340c182bf0f2e 0x2d04137861d0fa6) (w 0x2fdc76d415f8c3a 0x57c2da806283cb 0x124c5fb426380e6 0x3b6c2a4862504df)) (q (w 0x18c35c84d704c6 0x1d4039818302be 0x592131c62506f6 0x33ba0b2c4a917fa) (w 0x189471642bf8936 0x36bc1d0439384c6 0xcfe62c89db067e 0x23ac3a0808d130d)))) (q (q (q (w 0x57c2a488331676 0xf24437806307a6 0xafc19f88fd0786 0xf4c1c9826302be) (w 0x7645e3433f80c6 0xe5e03c856d072b 0xe521ffc9f31a19 0xe5a231c833105e)) (q (w 0x12f41e1845d006a 0xd244b484a90742 0x98c2b68b0f0ade 0x57c0318b53067e) (w 0xd4231451d8726 0x262c59d84330932 0x14241d684711066 0x57c5878b530a3a))) (q (q (w 0xe4c19f82630ada 0x24ec306806300f2 0x98e0318393067e 0x1d7a19fc93b0c19) (w 0x2f1a24cc6a7011a 0x15b40ec883f0796 0x25a425e84c91132 0x12640b0895d0202)) (q (w 0x57c031833f07a6 0xcfe1bd826300f2 0x3a9c25683f31691 0x404253866d0e76) (w 0x1d6421e80c70222 0x98c19f815f0c4a 0xcfe2128396818f 0x42c0ac81170042)))))) (q (q (q (q (q (w 0x150a1cbc263018e 0x76405583971582 0x42c03c856d0a92 0x31c13181170042) (w 0x56403b806302be 0xe5e031815f1696 0x1096031857d1b01 0x12f42608b3b08c5)) (q (w 0x840af8425072e 0x98c06381170ada 0xe5e1a4815900f2 0xcfe1ca88e1067d) (w 0x98c1cb846d094d 0x42c010833e872b 0x1e413181170ada 0x18c1cb89cb12d2))) (q (q (w 0xe5426484bd018e 0x33ac0d0402182be 0x35841f9433f8002 0x15243cf43958002) (w 0xe841da833f072a 0x3a9c38f89691396 0x1d4637891f0e76 0x42c01087570f42)) (q (w 0x31c009811b022e 0x57c312806304c6 0x136c6fb8bf68043 0x271c34f8b3b10d6) (w 0x12f42bb837b06f2 0x2c3c212856b095a 0xf5c1c9824315fa 0x860af80630042)))) (q (q (q (w 0xc7a063c86b04e9 0x141453e42639046 0x1fc43378750867f 0x6d40df81a90e66) (w 0x1e7437a4393833e 0x3ab40d581a70fe2 0x168c3e941a78ea2 0x2dbc30b85c88357)) (q (w 0xa440fd802d0a0a 0x7ee2fc82df05c2 0x58c03089531c29 0x11c406683ad03ce) (w 0xb421d8af113b6 0x3362ab8ab680c3 0x10ec23843958a0a 0x29544684397875a))) (q (q (w 0x204c6c387a6876b 0x1a21f9c8150f22 0x303c56f8af1150e 0x118e2828397156e) (w 0x11b6411884f1169 0x1d2a24cc1c51755 0x120c38744c186f6 0x14862cf8b8e8a3b)) (q (w 0x6e00d85e113d9 0x1f42296c8d90319 0x1cdc37745319566 0xf24572454398e6) (w 0x15fc639818a8793 0x37c1bc874b0352 0x43438781190cd2 0x15461bc8eda8233))))) (q (q (q (q (w 0xaa472f41198232 0x192a154c063005a 0x1154387855f1a2a 0xf4c1d0883314aa) (w 0x22645a189530fd6 0x365c741881313b6 0xaa408c837900e6 0x30842b541198aa2)) (q (w 0x1d2c4e3818e88ab 0x277c15f80df0222 0x58449d895d1396 0x847628a5d0d7a) (w 0x2bf41eb8454857f 0x10f435e824302c6 0x297215fcec5057e 0xad438744558876))) (q (q (w 0x37c08881010e96 0x115435e87cd0eea 0xafc21d85cf0a0a 0xac1d685c0856b) (w 0x58c35e402b872e 0x21ac72242bf82c2 0x1d2c3d384558e5a 0x23cc0a9816102b6)) (q (w 0xf620adc15302b6 0x15644d084ab0a0a 0x5860ad800b0882 0x1f7421e86690051) (w 0x2c3c881610bfa 0x11044eb402982b6 0x18142ff8e3f0fba 0xa60ad802905a6)))) (q (q (q (w 0x3a444a48e7d16b1 0x8645c3416182b6 0x58210cc38d0716 0x12fc3f540298052) (w 0x1546596870e82c3 0x56c2b7cd27094d 0x12f463b87eb0882 0x11040ad84a713be)) (q (w 0x172601485e28b83 0x1faa2e0c5c11b2e 0xe442a8460d94ea 0x1d2c1a680ff1366) (w 0xdec2b287cd08b2 0x1e4425389a1055a 0x1c41285cf06f2 0x56c22084ab0b82))) (q (q (w 0x2c0ad8c910016 0x6c426044598882 0x116476d85c88aa3 0x2c61b8c588acb) (w 0x17060ad80d1000e 0x173e76d80291169 0x23cc0d883bd0fd5 0x21ac547460f8e96)) (q (w 0x2cb42aa46138e96 0x1d2c2f389730e1e 0x1e442e087dd06f6 0x3442b282a71342) (w 0x346014815b0522 0x1d2c153c86b1939 0x1f741bd83790acb 0x3443918007056a))))))) (q (q (q (w 0x23cc2648aa681a3 0x116476280d106f6 0xad60d8874a81a3 0x15ea2e0ce450e59) (w 0x404677457b98e6 0x1e4430786128bcf 0x185e3ee837b06f2 0x23cc15a816102f5)) (q (w 0x314309837b033e 0xde43c887dd0c2e 0x3b52062c15b06f6 0x31421e8c590c1e) (w 0x1f340ad837b0e96 0x3440ca84a6818b 0x56c06284590b92 0x240c724870e82b7))) (q (w 0x23cc3ee82cd0742 0xda42f6837b0e96 0x1c8c76280d106de 0x10f406287cd08b2) (w 0x168c45a815b0872 0x11642e787cd0052 0x2999a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,14362787926),(11,14362820694),(13,9150643533480057020530),(15,4868293348386008226625727820341388),(16,118205755318287),(18,12214255649),(19,127008760782983),(20,16107331696),(21,1058472920454586482),(22,15704932475),(23,86869069914142),(24,37783433363965933682876464),(27,6752269527285920596103),(28,128654806835287),(31,435805674616520401644369838214),(32,4058747614811778531342),(35,90069032322399539177029670),(36,581888040229869106081342677015),(39,12214755382),(40,9335174030109560742002),(42,8892398125847945208020),(43,544992185599582233),(48,8634116676217560064114),(49,15704481907),(50,123155503128600),(52,124259243802738),(56,9334975841487306236045),(57,16711630971),(58,102265118482547),(63,71032915207917369683574843),(65,118209714733110),(73,1135009370880303128),(74,69823841872940931017334898),(75,123709487775768),(82,76472675576862014193336434),(83,66498631664601462463430801),(84,9335174025161289031864),(88,1013430876665806993),(94,1116992773347049504),(95,2028471242300489109506482273075206),(96,1080966172600033338),(97,995357646566055968),(99,8855148785701742788646),(100,124259243548786),(101,128655411044499),(102,1139539913844998258),(103,1035928528602734689),(105,64987511238522682488291475),(109,4462655047742924050855373231497355),(110,8486322015907913326674),(117,117570471175457090184601610),(120,136353804116046),(125,9187564039927443488925),(127,1139545409993547963),(130,123155504037921),(135,74960263545351978336100366),(138,2231312664358993809855626642341902),(140,1080982120350834800),(143,9187397369902893514886),(144,1139547611097555058),(145,9297996782743782801462),(147,596734554919356978718689050764),(148,1035945574254198894),(149,75262126214058377735159947),(150,139104395993248),(151,123707273224246),(152,1135011022429913265),(153,5756041752418271895585),(154,14026547232),(155,85772108693537),(156,1116996623853338792),(161,837755302798901281),(175,138552894513267),(178,8117477221822117413002),(180,531472589483597849),(181,83572547788824),(182,66800826086393288456257672),(183,1058466872469971101),(185,9335151500564605853842),(186,8634044598283698094194),(191,1135009370343432208),(197,17594266632214),(198,17594266632206),(199,17594266599438),(200,544726865955714034285242695694),(201,1139535512979595432),(202,134705007009907),(203,7986438199),(205,11031603344631304355874),(208,247715023881977881),(210,9187564045975428014112),(211,9298127373939239034905),(213,16912449647),(215,436899746691670033),(219,136354475909272),(220,9335137998007966294048),(222,1116994974384054327),(225,128655343706213),(230,32438814507037),(235,508965587067035679),(239,2028404386284037923462673126735878),(241,91819019944070),(242,8855274892538958774304),(243,98416089710726),(244,124804368777350),(245,14905419600110310195234),(246,92918531571846),(247,545000433682014264),(248,99515601338502),(252,16175046832),(253,69820004526785198222139414),(254,8670960624772635492506),(257,9335174030111238922385),(258,9335169526511544483992),(260,41875712499089411993539923866178617458),(262,100066833784966),(263,1013430876665798801),(264,4665484103397578826118186203275296),(265,76473450479738444485828722),(266,272377034223460435412794990606),(267,1008906382290845792),(268,2474736252199820223820883953008672),(269,136902889357398),(270,9187564045975429071030),(272,131953677172766),(273,7489873533320495882254),(275,127006882013353),(276,59380809351227),(278,1116971880478400527),(279,8892371075658583056529),(285,1085497266796888209),(287,6862742801398186106906),(288,1135009371282956318),(290,102266125508746),(291,63472664173795650820104206),(292,128654404575370),(293,9335151492319476555933),(295,1135030263882932320),(297,112712425103475),(298,131955691233424),(299,1035945572643561502),(301,139104395567159),(302,1121528813870252205),(304,1139547609687761010),(305,1121528264047149174),(306,8389574763),(307,36876480519631560019206193),(311,8264979100322060779576),(320,549501283859030033),(323,8486213921820342149180),(329,136904701452454),(331,481928594797756430),(332,1085491220019650705),(334,123709018054801),(335,968389930576674995),(336,116006396289046),(337,1053959972763656298),(338,102816485367922),(339,72542264503350900373585951),(340,1080992565711298672),(341,100617327632498),(342,134152969150578),(343,837769598330101906),(344,68725986557981),(345,819754100241612915),(346,1080950779504500769),(347,837769598262722675),(348,1085494517279621265),(350,123155772473377),(351,1080966725309087856),(352,136904970002635),(354,139102986346675),(356,4543774787472882829974632714567816),(357,33249149685473313466605585),(358,1139539912703975539),(360,136904768463029),(362,9335174026812368273522),(363,4390680904153226805279),(364,71032915266496053562785927),(365,549499631370035223),(370,1085496716772851885),(371,1008908581313396769),(373,131952066560054),(375,8892371093253520957623),(379,132506251952281),(383,66524144877609),(390,1139543210836074669),(391,55315034689386229911437448),(392,9187564043223428407410),(393,1139531664017686696),(397,623988277582909994478114914452),(398,5111783787106199814651092227203186),(399,136901680873582),(400,136351858401432),(402,9335169517710417797235),(403,4538444011226526048294),(412,698125016411553834),(415,76171477279255116050219122),(416,9335174026812032729202),(418,56628540211242),(421,1085491219281461263),(424,67078330368055),(428,563008781253074973),(429,14430150810),(430,15089999657227509891106),(431,1098993768202395762),(432,9187564045425672847533),(434,304563475724576740966628851743),(443,1139547611097047154),(448,112162401099862),(451,1139547610829119713),(452,4026990640),(453,4026990624),(454,4026925088),(455,3758489632),(456,43434400538649),(457,138546786869273),(458,139103993389170),(459,1040449721490006130),(460,1116959785716924494),(466,4353868498393367126038),(468,76473450461718548955234418),(469,1058472916629209118),(471,837756952268292154),(473,55011880442358691805782038),(474,76171477279255119137489010),(476,67078129066087),(477,76473450466227096385020080),(478,123709152518301),(479,1121525514999603314),(480,1058445978594369566),(482,76171514199765411257778348),(483,128655343722619),(484,127008023060646),(486,968361341193633816),(488,1486246156249423882),(493,36876702141798912486727712),(496,62128917020704),(499,139102516559986),(501,563016481593237611),(505,76171477301748375309123616),(507,614090803299830711702534963232),(509,1139547610493149365),(511,8486322015906839191567),(512,495439944778072078),(513,531487985532264507),(514,495439394686681102),(520,76473745587108476802629746),(521,120960642007155),(522,131956428898385),(523,67707963312575267686416417),(524,123709488242833),(526,1116992773749678110),(527,123709286916241),(528,132506722214088),(530,1139523417076097139),(535,76171514199766513923932342),(536,19608486262035621282707748100801839138),(538,56825306493165181198278796),(539,14295916658),(541,14430134386),(543,118211661160562),(544,14161174642),(545,963886882650996851),(547,8486466131096257806366),(548,1017931725769457778),(550,9335174030107346280562),(554,72541379050628161181319199),(558,14430052505),(559,14362001441),(560,8264852994036614610977),(561,1058472920454709362),(562,64877025181718),(563,64877025083414),(564,531472590289027094),(566,1117024664419745914),(567,136354877857870),(572,9335106467317379678331),(579,1139547055636545569),(585,1008908581581832225),(588,5866771763054372855950),(591,9335151500564874297500),(592,1135030815584911384),(601,122408351372412926619615298),(602,9150598470542459920441),(605,1017937225273794674),(608,131953945608222),(613,1139543212648308917),(614,76473450358130253859586080),(616,7896026148918587023374),(618,1139527816330846322),(619,1116994974383554617),(621,508960090381475872),(622,123315045737123897561071648),(623,8301998689811554254963),(624,129207717519563),(625,391830761847857166),(626,1139534415212978291),(628,1135009371148738588),(629,53332488618016),(630,8855139784000583508060),(631,6510215200),(632,76473708761182572010143859),(633,4538362945333453258784),(634,1053966022158647410),(638,318542514515766924616631700524071519928375),(639,194620672491619),(640,194621209395299),(641,1053944577856069660),(642,129208120270962),(643,15705358563),(644,15436898419),(645,15705333875),(646,549504033443586098),(647,1139544861915750605),(648,9335174029561348718773),(649,963870379506655255),(651,9335174030106943537182),(652,8188248167),(653,1053921485091233807),(654,1121528263039909912),(655,4464621033075656671287),(656,67077122220111),(659,553990588425560089),(662,569508638951760751621549842446),(663,15101305041),(664,1116946039271178272),(666,8188248171),(667,9187564043226314358984),(673,4868238866329340970718378066567199),(675,1116979579207491614),(676,139103993340119),(677,1139543212648005808),(678,9334903784441547784225),(679,123155906150433),(680,1080966722423103521),(682,1117024661197946937),(683,139103993348301),(684,124257096065138),(685,1135030259721445407),(690,8855256897381701705760),(691,1058470170803470504),(692,9298240006262598221958),(694,10604380175),(695,115459056476192),(698,436879402505281550),(701,72542412077327680983531534),(703,1058464120469282930),(704,8670987640872774353051),(707,66498668206768152319230031),(709,1053953923772194957),(710,9298244509318241714379),(712,1080992565912526906),(716,1080987062314139680),(723,8634112156677228879995),(725,9298212942331757051934),(729,9298212978615975682079),(730,1139547061341741171),(735,134705409843314),(736,72541305065464343868727310),(737,134704335839346),(738,124808731189362),(739,1139547610090717298),(741,134154512908402),(742,1099002567986659442),(747,1035930181091385399),(748,139104933027954),(749,1139547061341495411),(750,136905640812658),(751,139104664330354),(752,139104664068210),(753,16107126902),(755,8154429269961918849171),(756,9335137989766931775669),(757,9335169523759611019379),(758,1117027411990839411),(759,8117513250619136376978),(760,123154966626337),(771,1139543212648358002),(772,1135035761441030254),(773,9335151512113034797232),(774,1080987063388176416),(775,8855383014117273894945),(776,66528373276728),(777,8855148785700199391264),(780,963870386419859479),(785,126458267099283),(788,15053101678128404447290),(790,102262836715598),(792,4612240027708249538592),(793,1044962122311057576),(794,1067421839351775292),(795,563016481593065531),(796,1067421839351578684),(797,8634085135073625374734),(798,9150639002935414358048),(799,64986551913254707258335368),(800,138550948356174),(806,1053965467771551777),(807,9187537018878160076914),(808,716158662482206859),(809,47834057662489),(810,1053965468711075873),(813,86871888822305),(815,1085497268072366281),(816,463918595744325646),(817,1053965468308422689),(818,68008792679818029053501463),(819,563012079788097568),(821,1135035761172635702),(822,139103322128538),(824,67078330433646),(825,332154474050080414629932370639396814110802),(826,62126098210841),(827,7896026175310087708686),(828,14351864145614343323654),(829,563012083009683485),(830,14647012050793696149510),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,66527366144050),(837,554009278647033888),(839,8188248143),(840,9335151504415446753448),(841,14610379820359375208506),(842,9150404802561121189918),(843,62126098219033),(844,1116992773615460380),(846,123707608793245),(847,123155906297871),(848,282270278373146871828672757766),(849,8188248177),(850,8633630234125181313046),(851,711649014735487006),(852,8154253602084701175944),(853,126457998655607),(854,1035908187906162790),(855,15052993570294320398402),(857,8634067120680888057979),(858,3187027),(859,837755850273480814),(861,66800678634040638034854036),(862,1080944184179867760),(865,1085491768768553075),(866,136353804116083),(867,702641815480746012),(868,549916578125628597215060713394414268252194),(869,1116972981198831736),(870,1053922586415644778),(871,68723436617776),(872,66524144877606),(873,391843406298734618),(874,508960089509019662),(875,86871620321313),(878,7583645734),(883,15100747921),(888,76171514199764861837590708),(893,8486322015903215337502),(894,1139547610023305330),(904,1058466873074098291),(909,1062974317032202355),(913,128655411011707),(919,138546786852879),(923,436892596644823057),(928,1117024659184402464),(934,136903291781273),(938,67077591752759),(940,837749804301860922),(943,80273610948686),(944,12483543095),(945,94015156838448),(947,1008886590141939808),(948,56826413324833400894414988),(949,8117283551094550700171),(951,544997684231807031),(953,436896997308817433),(954,1035946121862733938),(955,56630687973455),(957,8892393607397393236000),(959,83015275634702),(963,76473229028697973461344270),(969,1013396788047192097),(974,123709487816849),(980,4538407992325111545887),(990,123705662603297),(993,963870384003596343),(999,68727396483131),(1002,130307833176253),(1003,9335169526511208628397),(1004,67077927714871),(1007,1135035759159369752),(1008,4538254858941926473759),(1009,1139543212648317114),(1014,138554169581646),(1020,9298212923084531556374),(1025,1053968765031506022),(1029,67078129066063),(1031,1058469621853167731),(1032,64878904459323),(1035,131949315121211),(1036,15100797085),(1039,11878727712),(1041,16108011631),(1042,842271545871089778),(1043,463924643528040503),(1044,9150621011627119288416),(1045,118211057238130),(1046,123155906691105),(1048,1053968771071754354),(1049,14430077081),(1050,124259109388402),(1051,6510215199),(1052,67078330392679),(1053,1135009371282956303),(1054,9150666024536668110878),(1055,14228791499),(1056,7564079388915934544008),(1057,66524144730129),(1058,66528037232672),(1059,1080949679992578107),(1060,126458199482487),(1061,136354878636151),(1062,136353804632183),(1063,136354878374007),(1064,495454786842656782),(1065,70729023347880444159049742),(1066,968360241816281229),(1067,1139531664151781490),(1068,9298276030116244635762),(1069,684609271002226720),(1070,1135043461982617785),(1071,98968060395688),(1073,990876588336406550),(1074,30238650343438),(1075,86871888371745),(1076,1121528813870358728),(1077,131951999451151),(1079,1139543212648366288),(1080,1013430876599050400),(1081,123709823385754),(1082,1139547610761887858),(1083,16107610289),(1084,67077591982135),(1085,1139543211641249949),(1086,86322065752122),(1087,1139526165050114081),(1088,517946396431851546),(1089,1134987379708313724),(1090,1121511768218574962),(1091,43435675926559),(1092,70728875539728028401917966),(1093,1121520012877856801),(1094,1139534415011659936),(1095,1135043459901522039),(1096,138550948626493),(1097,136351656632398),(1098,963870386419589150),(1099,1139543212648169641),(1100,16980353224),(1101,1117015865104793657),(1102,1117015867252465760),(1103,563016481593065532),(1104,14315123807345938333762),(1105,1117010367815278650),(1106,1117010365936230430),(1107,72845455256526777952116872),(1108,1116992773750186014),(1109,131951999442974),(1110,1117015865104982112),(1111,1139547610090455154),(1112,1139540463198052466),(1113,1139531665762771132),(1114,8188248174),(1115,6241738779),(1116,68723436421137),(1117,1139543210634641553),(1118,17594266632209),(1119,126454441304094),(1120,85767141957691),(1121,100066161770511),(1122,963881381267652723),(1123,78621994049578),(1124,1135035759427665981),(1125,508950193299922958),(1126,8855274911780614070302),(1127,61963241226527355190780044),(1128,76171477279255118197964914),(1129,132505111175335),(1130,9150670557827942449320),(1131,126458199466099),(1132,8486340030308973068315),(1133,837755294745616406),(1134,9335169523761758765171),(1135,16108044399),(1136,132505379938449),(1137,128657893744736),(1138,1139539913106604205),(1139,1139539913106628796),(1140,131956831371382),(1141,123155906756641),(1142,549497982438301722),(1143,128657626144882),(1144,517946946456313882),(1145,1080950782457413665),(1146,1135043461243691128),(1147,9298244509318241452204),(1148,15503794342),(1149,837701418675855386),(1150,118211661627592),(1151,97314161377294),(1152,8892393607397661696032),(1154,43432857034774),(1155,8855274878242891710496),(1156,5682128652790724296726),(1157,4353683833213707083801),(1158,1085496718383653079),(1159,126456051982414),(1160,1008893738108371040),(1161,1080990361923018823),(1162,531454995149824022),(1163,1134990677236408344),(1164,8486322015906839584791),(1165,67705675578503866731462686),(1166,806209208243904534),(1167,837769594504372278),(1168,1139522869333844115),(1169,10670751777),(1170,70729023284837201100595232),(1171,1117021362931564587),(1172,118208171524243),(1173,138548934721597),(1174,62129789288462),(1175,7342335626572483805239),(1176,120960373448863),(1177,531481384637095958),(1178,8707921659766699933834),(1179,129207784136843),(1180,1080963972637270070),(1182,56628540211214),(1183,1053944577050763280),(1184,468430991934480439),(1185,1139543212648317098),(1186,132505379897520),(1187,32439351377949),(1189,4243251068951186563121),(1190,1139544862318485724),(1191,123705796829338),(1193,139102315430088),(1194,129206643695786),(1195,4464643520833666670617),(1196,1058470170803519626),(1197,139102986403957),(1199,139104060407989),(1200,139101778206877),(1201,7674750846158937112716),(1202,76473708761179823500034248),(1203,1139534964968824946),(1204,139102651064474),(1205,1085495068646342832),(1206,9335169526510873321587),(1207,1135043453391888462),(1208,76169041809058652980764698),(1209,391843957598208031),(1210,16107307057),(1211,124259646742642),(1212,131951998935070),(1213,14161641672),(1214,124259109585010),(1215,129207717437594),(1216,15101305032),(1217,129207717478605),(1218,76473745587108477003858034),(1220,1810641),(1221,15101255884),(1222,1035946125889290374),(1223,9150670557827942711496),(1224,123155772538913),(1225,128657626120396),(1226,851282596235452572),(1227,138554572242993),(1229,139104060350578),(1230,16711950540),(1232,14094540954),(1233,1121528813870096557),(1234,15101305047),(1235,1117015862554853409),(1236,5301944337),(1237,391856601981779999),(1238,16106766385),(1239,86871082909729),(1242,132506252378321),(1243,67707963308071667656384545),(1244,123709823721632),(1245,9335137983717805637662),(1246,63227757641750),(1247,123155906789409),(1248,67078129041505),(1249,8707921659766498533514),(1250,136903626702872),(1251,1139532212364083233),(1252,15033294944),(1253,139103993176218),(1256,1080950778497736734),(1257,67623992098848),(1258,123709152272538),(1260,139104597319868),(1261,118211594494102),(1262,8855405545307201470523),(1263,139102315061402),(1264,355814609279770649),(1265,6973675491067398676618),(1266,66496823744058005826723980),(1267,4353823447002319732755),(1268,1884271),(1269,1135009372893569078),(1271,128650578870327),(1272,56630687948822),(1274,131956428628064),(1275,128655411290235),(1276,66526963531801),(1278,8634067136076064587891),(1279,1121528813870252208),(1280,15101165721),(1281,9298280541963685781725),(1282,1085495067773632685),(1283,1035951070067343393),(1287,1121528813870227632),(1288,118207097659506),(1289,8264979100320919846929),(1290,4058720588815631785998),(1291,1085496718316552306),(1292,1058472916428152946),(1293,139104395829436),(1294,1085494518957400233),(1295,1121528814273126615),(1296,126456051982423),(1297,1080950781652090922),(1298,1080987066475348001),(1299,1135033562417815654),(1300,139104932782194),(1301,990909579994415219),(1302,132506923622514),(1303,75264524642039040540377120),(1305,68727396507755),(1306,15906521293),(1307,1135024762096869462),(1308,1139547061006073971),(1309,851282596570955932),(1310,968359691992440856),(1312,1121523315976364201),(1313,1121520564311597170),(1314,8671014676764995158130),(1315,1044962122311319752),(1316,139104597409997),(1317,63229301415995),(1318,1139547610761724018),(1320,614085967264501865862003089479),(1321,129207381934285),(1322,15168348274),(1324,1139539912435540168),(1325,66528239034471),(1326,129206710657163),(1327,120956816351346),(1329,74961702814824861019668632),(1330,43432789852177),(1331,75264524642103368145567896),(1332,8671010163816297185394),(1333,129206845006024),(1334,1121528814205984976),(1335,7583645710),(1336,66524480274457),(1337,1044962122311319761),(1338,6510313504),(1340,1139522869333803122),(1341,32438814482449),(1342,9298276030114096889970),(1343,64878568890427),(1344,9335151511563212128460),(1345,76473561187229433383305354),(1346,123708816728209),(1349,86871619780641),(1350,68727597850734),(1351,391843406298734606),(1353,76473450461721297466007696),(1354,75264524642086874934255731),(1355,1085496718316454002),(1356,1134992876326101023),(1357,1080950781652107297),(1358,1040449725516931207),(1359,9335110968719057592490),(1361,995364245313847356),(1362,139102516641946),(1364,9298240006267967611082),(1365,8892344039765488967711),(1366,68727597850680),(1367,1080963972637048864),(1368,129207381516427),(1369,66526963695648),(1370,76473745650166570851860680),(1371,129208120082546),(1372,136351656902713),(1373,66494978844439860935614506),(1374,1008924528057909362),(1375,698105774689484831),(1376,1139543212648267957),(1378,5903674260600472608903),(1379,6510313501),(1380,8855446048566722609185),(1382,1139547610493157490),(1384,1085494518957662409),(1385,85767141728287),(1386,1121523315976626377),(1389,1040455773166428295),(1390,8338874179505261527154),(1392,128107534303346),(1393,1044962120432017577),(1395,1139534962821079154),(1397,12470530481261688553542),(1398,132506923581645),(1400,118207835979890),(1402,10604478497),(1403,136350113128503),(1404,16175046705),(1405,8892168412026620747834),(1406,129207381745803),(1407,1139534963089514610),(1408,5903674262249740050567),(1409,136347428249630),(1410,129207784669323),(1411,127008761258150),(1412,1121528813870309552),(1413,9187564043223227007144),(1414,1044962122311057585),(1415,139101778436253),(1417,139104396075209),(1418,1139547609687883890),(1419,63475173277808086433841299),(1420,9335174000970690699378),(1421,136904030478493),(1424,1085491220020125856),(1425,9298244509318174744777),(1427,9150404802557564420126),(1428,66527433646136),(1429,136354877857907),(1430,16711778457),(1431,1139543212782420168),(1432,1085496717980688557),(1433,14832697501),(1434,1139544862318362829),(1435,1085496718383489169),(1436,126451824091214),(1437,16711868620),(1438,136347428741198),(1439,127558852821206),(1440,138550948356211),(1441,129207717519474),(1443,968361341126533234),(1445,1139539913106481325),(1446,1139544860908806325),(1447,1139547609687875765),(1448,76473708761182573218447475),(1449,139103993176251),(1450,74962293205176722878677106),(1451,837756400364838942),(1452,968374535534567538),(1453,97318256050320),(1454,136351656632435),(1457,616566985867709923647262515232),(1458,1135039612953878729),(1459,120960709116018),(1460,76473745650164368942637170),(1461,76473745654662473360932978),(1462,114912522731674),(1463,1058473471284396146),(1464,1103502867535650930),(1465,9335137993614417010803),(1466,9298280537012527595635),(1467,6715326495144419672203),(1468,1121520566325100658),(1469,9335173996571838972018),(1470,139104597410001),(1471,123159665287320),(1472,111064097464474),(1473,950359589014364275),(1474,9335169526511544565974),(1476,100066833784975),(1477,1135043460707532914),(1478,68723436552224),(1479,67077592113239),(1480,67077927714919),(1481,128658296488054),(1482,128650780237934),(1483,68727597342752),(1484,139104396075212),(1485,136354475983053),(1486,1053960520640577650),(1487,1139543212648112304),(1489,32989040082969),(1490,100067437764751),(1491,1121530463137489065),(1492,128655343607866),(1495,1139543210835968173),(1496,918831641232777354),(1498,1116992771334234222),(1501,121502545084448),(1502,15704473718),(1503,680108418677530674),(1504,3758358545),(1505,67077927714903),(1506,1080987068353953824),(1508,62128917176352),(1510,6715317473099207065632),(1514,8389402653),(1515,1085466478256726161),(1517,85214298890254),(1519,1139523418216947827),(1521,123615100291544634567647238),(1522,1080990366620844071),(1523,1747451634491203618),(1524,132506251927705),(1525,1819509228529131554),(1527,819754099772031030),(1528,126456051916854),(1529,1035927978041565294),(1530,131953610055734),(1531,7583760416),(1533,9298194943326745714759),(1534,14765605011),(1536,1121528814138884321),(1538,12214722614),(1540,123705595469969),(1541,70427603630808318149271692),(1542,139102986313901),(1548,1008924526245576761),(1549,9335169524304802873450),(1550,139102315413658),(1551,127008761233447),(1554,1035951071812124711),(1555,8744306190573187645482),(1556,1085497268072161425),(1558,1008921229120831632),(1562,1121528813870399702),(1563,98416425255046),(1567,1013424279126278301),(1573,1040455772025569414),(1574,128656887865482),(1576,43432857034778),(1579,116012168577171),(1580,118211594109078),(1581,86871888756769),(1583,121510464561305),(1584,1121528814205796553),(1585,131946630283296),(1590,62129789255694),(1591,837756402579759239),(1592,837756402579128347),(1593,8855274911783164182555),(1595,1080987066341130273),(1596,9298240006267967455386),(1598,837768498281513018),(1599,810742502202261534),(1600,116005389656143),(1605,1139543212648366256),(1606,1121528812594897041),(1608,128656954572938),(1615,531481386717667350),(1616,1117015863494377505),(1617,1085496716369961130),(1618,120959836332171),(1619,129207381500043),(1620,123159598211216),(1621,1085494518957547689),(1622,8892141388778314014750),(1625,53330072436767),(1628,1121528814205984944),(1630,1035914782559707169),(1634,1139544862318485692),(1637,9150666051479267508390),(1639,9298276032309361516649),(1640,1062978719843827884),(1641,1966191),(1644,1116991675178483832),(1647,123709890945181),(1648,124806650757288),(1653,123615100178952994481725446),(1654,120959836577949),(1656,1044962121572728967),(1657,1080950781651591198),(1658,128657626120331),(1659,1040418382992457758),(1660,1040418383730794526),(1661,1121521114201645228),(1663,1139543212648104124),(1666,1116992772810154000),(1668,1139509673315147887),(1669,98967590600782),(1670,126456051646503),(1671,15705358447),(1672,9187564043226314096808),(1675,14942159955973921456143),(1677,128655343706227),(1679,963870386016215063),(1680,517946396499173398),(1681,1053944579600334891),(1682,544988887400448032),(1683,14831853600),(1685,7896044219949998620695),(1686,1035926881885814886),(1688,1117019163639873575),(1692,391843957598109727),(1695,123709488234656),(1697,43433930833951),(1698,2080555025),(1700,950361788171845811),(1703,1917039),(1706,563012083009732667),(1707,1035914785915191329),(1708,1121498023584800846),(1709,1117027412125221016),(1710,66527433596983),(1717,55616380669045303061651592),(1719,5829819693471006720031),(1723,97315168149536),(1724,1121530463808970936),(1726,68723436617760),(1727,72845455256526777952116878),(1729,132506923409578),(1730,63172277740117775260721295),(1731,563016477834666016),(1735,136904298438801),(1738,1139543212648366268),(1739,1135039059975954544),(1741,1139543212648169648),(1742,66524144861216),(1746,62126165458976),(1747,9298275971835483349024),(1748,224307486441571),(1749,1121528813467697312),(1750,8117526762517664342156),(1755,963857189662777374),(1756,7859033637662647066764),(1757,139103321661585),(1758,68727060520992),(1759,1121528814205984849),(1761,124801818386491),(1762,76472675473257231524511897),(1764,86322065752142),(1765,1139543212647948381),(1767,463914196019839007),(1768,4390834039735166697503),(1769,1085494517749383337),(1770,53330340937759),(1773,74961887138102023406616607),(1774,1085491220019675281),(1777,62870046285209169762017416),(1778,7583793184),(1779,8486213909171663159326),(1782,1135039063197180016),(1784,545000433883291704),(1785,7711459685072970612876),(1786,4464643554371925631001),(1787,136351656296505),(1788,126458199982199),(1789,1121530463137374361),(1790,1117019162029252638),(1791,1080962878159519856),(1794,136355146301551),(1795,9335174030110903369933),(1798,126456051982451),(1799,8633913994994351669371),(1802,138554170097787),(1803,128655343706190),(1804,1117021362931589240),(1805,1053944577990287390),(1806,76171477274726775934648440),(1807,138554169589871),(1809,138550948356203),(1810,1053944579600900150),(1811,1080992565912535083),(1813,1135035759562022942),(1814,102265185058831),(1816,1053968764628787306),(1824,1035927980054863896),(1825,9150269673679834308631),(1826,265729972281516046),(1828,391856600438267929),(1830,56220880485852659434766368),(1831,1134992874514653262),(1832,9150548929847785488503),(1833,1135033564296872055),(1834,1117024663345487984),(1835,391830761847857169),(1842,1053968769125146726),(1844,1117019163908300858),(1846,1022435325195247754),(1847,66498668206754957038444558),(1849,1116971880411979792),(1851,495439394686681119),(1853,1117024656970113136),(1854,1080990362393010288),(1858,74961665925842512922214550),(1860,614088988508734372705903009818),(1861,711630870041329694),(1862,9150292210922848043128),(1864,1080990368768385136),(1865,4612231017210728382493),(1867,544988886527975456),(1872,1035914781552861214),(1877,1053944577587634200),(1882,4169428079254035374094),(1883,508963388580814865),(1884,139103322112160),(1886,126458870489184),(1887,138553901154415),(1890,1135039055748030576),(1894,66524480462880),(1898,83018429759519),(1902,1116994970424639603),(1904,1053965470590263392),(1905,1117024664419237999),(1908,66528037044249),(1910,9335137998015013822650),(1913,126456320352314),(1918,1121528812796518545),(1920,85214298890262),(1921,62128917184544),(1925,114907086069792),(1926,76473708761182573151494313),(1927,9335137963375833579550),(1930,8855274888140710928435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ccc253871118ad 0x3460888462818b 0x56e4c584cf09f1 0x58645785251599) (w 0xa21cc0010cf9 0x434040038002 0x133e000868288b3 0x1aba292c0011141)) (q (w 0x433c45c98002 0x185e0008be28b9f 0x12ca325c00119d5 0x468b44b38002) (w 0x3ae00080ea8cd3 0x1a820efc00103bd 0x410a466f8002 0x4560008114842b))) (q (q (w 0x13721b2c00106c9 0x416544dd8002 0x600084308597 0x15ba15fc2bf15e1) (w 0x15be0d884318876 0x208c262886b1cdd 0x1f341d183ad102a 0x42c419847117aa)) (q (w 0x56439681a10e1e 0x1fac0c1856f0276 0x130421d83790f22 0x1d2c30789048343) (w 0xafc06f87cd06f6 0x129a0d0c43b0342 0x3c0421d81a1134a 0x6841de872d0346)))) (q (q (q (w 0x24c21dec0df0876 0x10ec1de874b134a 0x2d0c28343bd8342 0x11c425d83ad0983) (w 0x10ec0d083bd057e 0xafe2a887ea8343 0x6f21dec2d30bad 0x18144f341bd85a6)) (q (w 0x5a62fb81688977 0x19922a8c5f71be1 0x3ec6d5456f8306 0x147e2c9851e81f7) (w 0xf6a06eca2101b9 0xef427e43db8bee 0x175e0c18a2289fb 0x1ca4307c5a10595))) (q (q (w 0x199636c87270e32 0x1e843d187570c1d 0x183e3328e450dc2 0x2bd4307802f088d) (w 0xe3419482708c1f 0x2aac62d4329831a 0x11ec00b4665905a 0x2cac45a46798bfa)) (q (w 0x19fe6878b948cfb 0x1a0670684491bf1 0x14d2341ce1b1169 0xff423345359c36) (w 0x10ec25343fd831e 0x14962e785248d37 0x12822e7c0331081 0x156c3a841a7834e))))) (q (q (q (q (w 0x2fa0d3c1a70943 0x22d205fc3b707c6 0x72c17b43e39d7e 0xbde42588b48397) (w 0x22d22adc9e91169 0x3bcc45a46a1917e 0x1cec32986fe8d5f 0x235c45a46538f36)) (q (w 0xccc02583348d73 0x1fac604870e8097 0x23cc54d81b10352 0x168c37246d98e96) (w 0x32ac1d846e38382 0x3445348c4b1712 0x28431f40d18a0a 0x14e421a85af0272))) (q (q (w 0xe8459b806f0af2 0x3541e4847711c2 0xf261cd80c48143 0xb1c09c8b990de1) (w 0x4e621a81790d76 0x4e404e82b90189 0x35410680a10792 0xa2c6c28dd2813b)) (q (w 0xdf424c80d1013a 0xdec390814b01aa 0x1d7a04ec0fd0b46 0x37dc69040a18b46) (w 0x35e44d18d58818b 0x234a062c195018a 0x29a44bb820d11c2 0x41c3cd80c50a0a)))) (q (q (q (w 0x5dc0bc837b01be 0x5340338651024e 0xdf401285a30e42 0x274050808f033e) (w 0x1c8204ec065033e 0x27456285a3029e 0x139c0df80650376 0x2b7204ec19f0dc6)) (q (w 0x27466940a18a0a 0x31607e8498813b 0x91a068c1b10e75 0x4e60468127881a) (w 0x5a2020c59f0081 0x1e420b4c70f1226 0x2a541e241959e2a 0x37dc1c743c98a72))) (q (q (w 0x15e614d89568933 0x1aee3d58df50dfd 0x13aa371c13b0e6d 0xf7e204840107be) (w 0x63a200c28b1ba5 0x9fc10a40898112 0x22d2275c08d0813 0x17fc35b46f18482)) (q (w 0x25c38347018646 0x1c4658188b48e0b 0xcdc119823703bd 0x6cc39941df866a) (w 0x6cc37947198dea 0x141431941b38e62 0x1cde0af88b48e4f 0x2e0239ec5971021)))))) (q (q (q (q (q (w 0x239c419475b87aa 0xd7e21f835e8efb 0x10fe0f481e714f9 0x1e0e37a81c10fe1) (w 0x2e041f48a39151a 0x269c2d184c715e2 0x20cc23e85f1057a 0x244241819908ba)) (q (w 0x7043f34199822e 0x53c15e45f18dd6 0x67c08b8199033a 0x1ebe1de88b48f33) (w 0x2aa3d8c9e9004a 0x1aca055c0b307e2 0x141f783ed1386 0xfd45b343f1800e))) (q (q (w 0x1ec412983f1015a 0xdf441988410156 0x11f43cc803306f6 0x182055c19f0332) (w 0xfc6129806188c6 0x120c57b84631779 0x20cc1f8837d004a 0x1e6608b837b0156)) (q (w 0x16ec1a7895b1121 0x53c249829b11e2 0x10ac1f88799093a 0x120c419847115ee) (w 0x4ec23e80ab075a 0xdf40ce802506f6 0x2ae08b819f0332 0x13946698a8d0e31)))) (q (q (q (w 0x83c27c8b210366 0x53c4c88a3d08f6 0x112c0cf819d093a 0x269459085e28333) (w 0x17fc0cc8091020a 0x11c4055819f004a 0x6661be8117075a 0x6660cc8117072d)) (q (w 0x18c2a4837b05cd 0x664030815f0c4a 0x13e20ccc0ab022e 0x25d4138823112aa) (w 0x1e40cf89a51642 0x2cac5ca81051316 0x24408289e908f6 0x34fa0d9c1990156))) (q (q (w 0x53c09b43978832 0x45c0d9819d0156 0x53c4c843ad833e 0x6741d68397872e) (w 0x2ac08b819f0366 0x2441cb819c8367 0xe5e0558117033e 0xf0c21483e516cd)) (q (w 0x4140d9852f1642 0xeb61cb819f0156 0x11cc1f2c50710b1 0x56c21d8b4308f6) (w 0x6cc1cb8105075a 0x2ae0cf80ab0332 0x2bd40cf8c3f1315 0x173c419415b8156))))) (q (q (q (q (w 0x2d9c0ad88eb105a 0x66650880ab033e 0x6ce599848111d5 0x2ac57a819919be) (w 0x23ac62f89be8333 0x153a1cbc9a50156 0x120c65085f30d1e 0x26fc0ac819900ea)) (q (w 0xeb6055815b11d6 0xafc32a83eb034d 0x2ac4df816f06de 0xf3c36a82b4857f) (w 0x4c44e58b810c76 0x964004828b057e 0xeb4467817d01ae 0x2d403c82770a9e))) (q (q (w 0x20cc650806f015a 0x6640cf84830902 0x20b401989bf072e 0x2d6055815b11d6) (w 0x1e7a098ccbd0fcd 0x1e7436b40d181a2 0x23ac0bec65b02b7 0x96646f88b48333)) (q (w 0xad623e80ab02f9 0x262423b883f19d9 0xad447589bf016a 0x17cc35b42bf8156) (w 0x1b642ca82bf16ce 0x3284470883f0a9e 0x20b44c4848308ee 0x2d415a88eb137e)))) (q (q (q (w 0x54c25240ab8156 0x329423040b5887a 0x6cc4df80ab016a 0x21fc0d340b5937e) (w 0x69e4df843d02a6 0x11840d9c3d51065 0x2d447580ab034e 0x6ce0d988ea856b)) (q (w 0x317c0bd82c30635 0x118406a843d01a6 0x23ac055819f0366 0x1182069c62b137e) (w 0xad4069815702a6 0x2d605589bf016a 0x1ef405a815b08fa 0x44449440b5816a))) (q (q (w 0x2694107813681a7 0x41c4ea84730223 0x2204224413798b2 0xebc0f486c7004a) (w 0x4ec0ae814f06fa 0x4de06980ab026e 0xebc36388810049 0x4ec0ae814f06fa)) (q (w 0x4dc21d80d30156 0x253c23e811082a7 0x67c09b843302a6 0x20cc57686728223) (w 0x101436a83a30d7a 0x4de2d1837d03d2 0x2e044ac8b0709f9 0x16ec2e88137079e))))))) (q (q (q (q (q (q (w 0x1d7c03c842b03c6 0x17fc14d819d18b2 0x9415b8065079a 0x1d641be81bf0892) (w 0x34c055876703d2 0x4de05a8111033e 0x67402e84811701 0x27220a9c19f020e)) (q (w 0x56e0328701037e 0x1a6c59983c312c5 0x23c033802502b6 0x54c08282e706fa) (w 0x2d4088819f026e 0x23c0998766826f 0x264415e8107033a 0x67c06980ab026e))) (q (q (w 0x244209bc0b50222 0x574099c14f0266 0x2d40698111026e 0x53406d40b58156) (w 0x4de0a589e481b7 0x1d420a9c9db0741 0x68c39d415b9532 0xa435e41b38e3e)) (q (w 0x1a9c0d6801083c7 0x40608087748023 0xe4a088c1110331 0x1d4310869b0992) (w 0x1944c882e7029e 0x44605a81990222 0x34c5788b470265 0x34e08881070156)))) (q (q (q (w 0x34c03a86250925 0x34e088847d016a 0x6ca083c47d0221 0x1182088c0750c4a) (w 0x189c0d386550afe 0x2bd408380d10c42 0x2ac05a80d30222 0xf0c02e8de2816b)) (q (w 0x179c5998461007a 0x10ec34d882b1342 0x23ac055819f02b2 0x17605a882d137e) (w 0x34e06b836702ed 0x41e1bc82b30699 0x1da42308155047a 0x67c0fb806d06d6))) (q (q (w 0x26fc47580b50156 0x41a099c05d105a 0x41e0cf80b501a6 0x32842a785a31519) (w 0x1284475805d0906 0x41c4df80b506de 0x26fc0aa800b00ba 0x105a005c0b511d6)) (q (w 0xf0c1d083ed067a 0x16c0568df301b2 0x34c006803b0016 0x23ac05a819f02aa) (w 0x2e099882d137e 0xec31f82250d51 0x3540698179001e 0x67c005846102a2))))) (q (q (q (q (w 0x26fc47580b50156 0x20b442a8133105a 0x5f2005c8eb137e 0x25a006c00b024a) (w 0x2e005800d08fa 0x3668281ad0839 0x2e05a837b0015 0x112201dc1f1087d)) (q (w 0x36a02ec1e900ea 0x2ae0e2876b08a2 0x1aca05ac5970811 0x1caa069c4c914be) (w 0x198c32681bb1602 0x3662738655033e 0x53432880df10c5 0xdf415180d90d9a))) (q (q (w 0x117c32681bb0e56 0x36e00584e70caa 0x2ccc01e83c30159 0x1b34033808f01b6) (w 0x19340dd872b01b2 0x139c32a819f0cc6 0xfd4229894480cf 0x52c06a843502f6)) (q (w 0xb1c115800e811f 0x26c04f8d6b0b62 0x28c2d7400f84be 0x3c09b86a90faa) (w 0x9dc13f8809011e 0x31403c8d4f022a 0x1e9403380b701fa 0x1cac1be837b0f1e)))) (q (q (q (w 0x1954331864d0376 0x67c27387f50eda 0x10e435883d0801f 0x23e09d890880cf) (w 0x1a9204dc5d31be1 0x1b1445a409f8602 0x2de44a88b48147 0x1c92062c62f0aa1)) (q (w 0x227445a40d98992 0x3f61fe84ee81b7 0x1dca083ce191169 0x7ec45a41159d42) (w 0x4de01788b48267 0x2fa0a5c63114e9 0x29d427787c70eba 0x63c022801901fa))) (q (q (w 0x664de84650316 0x36b205fc43716f1 0x1b464689a308a6 0x5361a78de481fb) (w 0x9d20a8c8390e95 0x33120aac1dd03b6 0x22d20bbc5e106e2 0x5f6770817991c6)) (q (w 0x1e120ccc357164d 0x2932024c0f50092 0x69e2488b2d0afa 0x2aca0d9cb8f0261) (w 0x103c27741c5881e 0x6660cc875083b7 0x1b020f8c2790431 0x16c2115c501099e)))))) (q (q (q (q (q (w 0x21e422f423d9aee 0x21ec4af8ce084bf 0xa8e6c387f084eb 0x9c2159c8ff0b59) (w 0xade11c82b583e2 0x1e7445d895f1329 0x13dc4c58a930b06 0xaf659084730752)) (q (w 0x257a04dc09b0f59 0x25b45cc42bf895a 0x3d42318016858f 0x361c3e9430181be) (w 0xc6e3cd87d10f0a 0xd9e43d885719c1 0x262a09ac1350f89 0x14f4571436b899a))) (q (q (w 0x21ec42b8c7c872f 0xd5c31a8900875b 0x2fa456943af8ba6 0xf360c18a8b0a9e) (w 0xf6a1e8cda90b79 0x22f20fdc01703f6 0x1b8c16c43db8282 0x1cc45dd8ca70d96)) (q (w 0x103c123843d07b6 0x39cc3d587ef045a 0x8b62f986c5167a 0x1f40d788b71429) (w 0x1e6c3cf86e118a2 0x8b611688b4835f 0xf5c25686390ad5 0x16e04c805b194e)))) (q (q (q (w 0x266181868509b9 0x1b46bf8db911c1 0x25a446e406d839e 0xf6e36284c90aee) (w 0x35f41818beb0719 0x38e1ab80e308b2 0xf45c083d31065 0x1b466c803d861e)) (q (w 0x1c4c11781cf00b6 0xf6c40d835701c6 0x1cc416c818f01be 0x4ec0a08147028a) (w 0x1b143bc87fb0306 0x1eac046818d0be6 0x8b611685f3167a 0xe84305844f1839))) (q (q (w 0xc0e2ed854b173e 0x1eb438f88911d25 0x8b611688b487b7 0x4ec181827706c9) (w 0x18b411f87a10eae 0x1e6a11fc6251682 0x8fc11683038b46 0x132465488dc87d7)) (q (w 0x1f4a1f6c57709e2 0x29ec39083ed1172 0x8b42d186e504fa 0xc321f6c3eb047e) (w 0x2b043248d091e16 0x1f442bb8c291132 0xf4685430d8b46 0x3cc02d801700da))))) (q (q (q (q (w 0x116411781cf0026 0x2e5c4fc8beb0e06 0xd5c3ae87c70306 0x51c0a28c7101be) (w 0x9b40c6818f0276 0x1f1418687d3171a 0xfac1f685a30fa2 0xf60c1823f045a)) (q (w 0x135c3d58b5d0135 0x1eac3c081b90f3e 0x168c165405b807a 0x1fec3bc87d10de6) (w 0x26e312868e80db 0x2e02116cb411769 0x2d7404d41fd83fa 0x16d418d803d00b6))) (q (q (w 0x16e5e2803d807a 0xb6411fc43d0d95 0x314216ccca7094e 0x1b1416c830d8276) (w 0xd5439884c91022 0x204c6f288130b2a 0x234669832885b3 0x16da1f5c03d00b6)) (q (w 0x1b0427f8beb0baa 0x1af4009861708b2 0x277c2648ca70856 0x4ec0a3814518e6) (w 0x60c31285530a2a 0xa43fb87710be6 0x16c01e83eb18a2 0xf416c85f31016)))) (q (q (q (w 0x204a16cc05b0c4a 0xfae5ae86251016 0x1af4009861707a1 0x277c2648ca70856) (w 0x154c0c1813b18e6 0xf4601487710c4a 0x1c3c00b84c90ef9 0x15e4369834f108e)) (q (w 0x6543c883d111e2 0x100c28a83eb16ba 0x16c01e82d916ba 0x1f3459e873c832b) (w 0x16c01e819505b3 0xf466d38812832b 0xf441f5c5f30135 0xb640ca805b007a))) (q (q (w 0x28b401ec05b007a 0x6563cf890700b7 0x204a16cc5f70d1d 0x2343fd87790812) (w 0x141421d83b487db 0xb643d48d96876b 0xfb41ca83b5002e 0x16c0ca803d19a6)) (q (w 0x65604680b480b7 0x1ad425983b715d5 0xc142578be717d6 0x2acc6ea8b8d14ea) (w 0x2b821dac7d306ae 0xbb461b8b6f126e 0x1414231802b00d2 0xede35187cc85db)))))))) (q (q (q (q (q (q (q (w 0x19021f6c2ed01e2 0x16c51683ed072a 0xc040fd43ed807a 0xfb43c28df70892) (w 0x1f443e28a2d0f9a 0xf601e850500b6 0x360c38d82e50489 0x12a402a89b515da)) (q (w 0x269448684731316 0x204c2a48da680ab 0xf43d584e100aa 0x156270805480b7) (w 0x12f4448889f0f59 0x12a20fdc4ad097e 0x205c3cd81fb061a 0xf402d85f300aa))) (q (q (w 0x390a02ac03d09c2 0x1f4403689050dce 0x2e340d5405b802e 0x14ec4b58277116a) (w 0x1b64c084b9097a 0x34ac37081d510e5 0x314448282cb0276 0x168c3ab87a10306)) (q (w 0x15402d879b03f6 0x112c4a241d5807a 0xca409d8277094e 0x7ee04685a318a2) (w 0x1c845f484e30e05 0x108c372827d14f6 0x1f4a122c1830696 0x7ec12285b5075e)))) (q (q (q (w 0x16c0ea862500da 0x15440786c5002e 0x6543d3405b807a 0x1b63d087570f36) (w 0x9fc396802909bd 0x3144194813b0282 0x15401e808d19a6 0x18941db81d500b6)) (q (w 0x154362805b03aa 0x16e4488ecc80ab 0x1540eac2ed152d 0x2aa424d88d083f7) (w 0x3342122c5050972 0x2c1c665820903e6 0x25642b483d30416 0x826282855905da))) (q (q (w 0x7ec1ca8245160a 0x7ee02a8505007a 0x20d421b8a190141 0x112454b42e58a0a) (w 0xa7444843018a0a 0x2994370841f1d9a 0xd2e3cd87ab0f02 0x204c40d86211015)) (q (w 0x224476683b2875f 0xbf409943b3875e 0x4cc2ca83f28267 0xd2c1d783b3025e) (w 0x1241728301072a 0x1414224884d002e 0xc6c01e805503f6 0xf602a81fb072a))))) (q (q (q (q (w 0x2c44e809b01a1 0xf40c1854f0362 0x128424d807e80ab 0x12b426184c911a2) (w 0x334104407f937e 0x2a5c1bf809b8a0a 0x26fc068807f194e 0x15401e800b0306)) (q (w 0x60c6ee866480ab 0x165435b407f833e 0x1b144d78a9b019b 0x33438741338016) (w 0x6a40998c091516 0x60c3de84bf00fe 0x15401e800b0d8a 0xe8c60f8d38819b))) (q (q (w 0x94282800d08d2 0x2c22f8049109a 0x1fc04d80a10856 0x1ef425f8a5f194e) (w 0x3340c1803d00aa 0x67c04d82e50162 0x1ef425f807f194e 0x3340c1803d00aa)) (q (w 0x12b453a879e801b 0x2b446a780a2807b 0x18c285889900ab 0x1cc40a08e888137) (w 0x387a050c0630be6 0x2845ca8e05113e 0x3401e809b1122 0x1034692403d895a)))) (q (q (q (w 0x1e6c3d5879f0f4e 0x1cc40468e448137 0x26c40885f3167a 0x12b4006803d11be) (w 0x18c2858054807b 0x369c73d4055801a 0x237c04d88b50be6 0x1324599805500c6)) (q (w 0xf6256800d007a 0x6c426486370fe1 0xf40688ca1137e 0x172201ec183095a) (w 0xae432583a1088a 0x8544438277003a 0x236c04683cf07be 0x4ec0d78e970952))) (q (q (w 0x1c7c1ed8c510bb6 0x1d5c3cd87ab0f3e 0x28a00ec03d0f42 0x15600680630866) (w 0x1544fe8ad10741 0x3428585db1326 0x22440508b9480ab 0xf4006801d00aa)) (q (w 0xe7456889fc803b 0x129c3ad88fc80ab 0x3a34253409b82ae 0x2b6c04d823f153a) (w 0x22d428585f30d8a 0x3401e801d00c6 0x2862f98b94803b 0x142c00e839b00a9)))))) (q (q (q (q (q (w 0x264a00ec03d001a 0x2ed201ec5db11fa 0x760068063003a 0x156493808d1259) (w 0x2d2051c7d11026 0x28405140b18d3e 0x346a7801d001a 0x60c35b89be803b)) (q (w 0x153c2cd800b0d8a 0x340c1801d0caa 0x23bc5288e6e803b 0x10ec1778899011a) (w 0x249c04682b48143 0x284066c81b06ae 0x38643d587fb002e 0x4ce70287d105a6))) (q (q (w 0xd9c29e8c270565 0x23408787310992 0x1f444068e19124e 0x1fec06684fb1c0a) (w 0x1f441698e190f56 0x740c18ca11c0a 0x21ec39841af801a 0x23432f810f1132)) (q (w 0x28745738e510b0a 0x1eac3fd80cd03f7 0x38143e882d31c32 0x4cc0d788b508b6) (w 0x38640c18ca1003a 0x3814051800d1c0a 0x6f445a40a3801a 0x28c3ca8e19019b)))) (q (q (q (w 0x1eb2051c00d1c0a 0x1492099c71f0562 0x4fc079840b0962 0x2acc53a83df027a) (w 0x5c0468c51120a 0x7438f81330142 0x1e6c3ab87a10146 0x4ce0068ba90f3e)) (q (w 0x10ec54e887d0861 0x82613b8214835f 0x23429e83970776 0x1e8426488ef075a) (w 0x8fe5d4879b0eae 0x228c11f8e150d1d 0x1e6c00e8133035e 0x91a099c00d0f3e))) (q (q (w 0x1e6c0c1843b1c5a 0x1e9c20683f71752 0x343cd879f0266 0xc345784133803a) (w 0x6be00e88db01be 0x1f2c11fc8c111d9 0x37c578813b035e 0x74099800d11b6)) (q (w 0x7a442c41af8cae 0xace4778a5f19ea 0xacc5998ed513b5 0xad621d8a9d0142) (w 0x6bc15a8dc90861 0x10ec54e800d0cba 0x43437b41af803a 0x4ec0a0830b15e2))))) (q (q (q (q (w 0x2844488c510716 0x4cc051801d001a 0x1f2c638823e85df 0x60c177823f9c2e) (w 0x346a78133001a 0xad470b88b485df 0x340d782ef1a9e 0xd6439241af803a)) (q (w 0x1a7c3bf89da856b 0x1fc415a82b31666 0x1fa43e288e30142 0x60c21d8a9d035e) (w 0x286099801d001a 0xb640468e450a05 0x340c1823f001a 0x14f41dd8396835f))) (q (q (w 0xb643f08e0f04ee 0x21ec00688ef10ae 0x28400b81af0992 0x8fe00e80a30266) (w 0xb2c20384010dc9 0x1f1c3ae85311a16 0x132442b887b047e 0x4cc0508017035e)) (q (w 0xed20d7c01d0146 0x385416c87c70eba 0x4cc00e800d035e 0x28c05080170bee) (w 0x17dc0be800d1a9e 0x28c00680a1002e 0x91c20685c08143 0x37943e6417d811a)))) (q (q (q (w 0x5f646f817d1182 0x33d40f381e900d1 0x6be21d84c914be 0x79e21d8a9d02fa) (w 0x8fe2fb82d9076d 0x8fc70b87a90551 0x79e00681e7002e 0x2a740be8d270565)) (q (w 0x385411f80170876 0x28c00e800d03ce 0x2c200ec0a10266 0x1fac3f287650306) (w 0x36a00ec0a1003a 0x6c42cd86270016 0x7406886550a9e 0xdfa00ec00d0306))) (q (q (w 0x7600e80a18306 0x862047c08f0315 0x20c42640a38472 0x17e404140b1837a) (w 0x74c70e40db909a 0x2c8449389a91ce6 0x60c5688981007a 0x17cc59e86c50a16)) (q (w 0xf42758812807b 0x17cc59e87fb0ef2 0x1f440ca8812807b 0x22d2099c7fb0ef2) (w 0x34031801d007a 0x125a01ec00d1a9e 0xd9c5f4820711f2 0x23408781fb0e62))))))) (q (q (q (q (q (q (w 0xaf400b80f10bee 0x7400684bd11de 0x148c2384195807a 0x33d442c858d1cda) (w 0x1cc20f3c43b16ce 0x17dc0468be9021e 0x79c00b80f1092e 0x2c8c27a8981136a)) (q (w 0xf400e800d032a 0x5d419082f0821f 0x17bc4f183750226 0x6bc4af864908fa) (w 0x264c54e8cf5146a 0x65625e843b0d36 0x3c472a85f700a9 0x740068195002e))) (q (q (w 0x1560878183007a 0xd7c0ba885d05e1 0x21642f78e6d0556 0x23bc34d8cf50566) (w 0x5d621d8a9d134a 0x228c72a8dbd111d 0x34087805502ea 0x1560c1803d003a)) (q (w 0xe8424b86e71525 0x22d401682e911f2 0x60c0ca8055136a 0x7400684bd11de) (w 0x36ec387403d807a 0x4ca087c27f12ea 0x1d5c1b241338ce2 0x70c15487a904fe)))) (q (q (q (w 0x3401e81331c2e 0x3402a860900aa 0x313201ec00d1a9e 0x13e44a7841302ae) (w 0x340c18af5097e 0xf4005819f003a 0x5c401b800880ab 0xfbc008864906e6)) (q (w 0x107c1d0849702ae 0x3ae44dc8857129e 0x12fc52f800b033e 0x75c406401195ea) (w 0x17dc07888a31caa 0x44005845f0c12 0x2bd425f807f11de 0x7402a8d4f0306))) (q (q (w 0x2aea008c00d007a 0xd5c0f8401d89f6 0x20547138037971a 0xdfa01ec7a70fee) (w 0x22d2008c1830022 0x2cac5c9405588f2 0x3c62da80630022 0x22d2099c0110cf9)) (q (w 0x3c403641719dba 0x5d60088b2b1022 0xf3c23481890081 0x13244ef84a90856) (w 0xe9c09d81410e4a 0x444118174832b 0x1b4c00b40f181e2 0x3c45a0813282eb))))) (q (q (q (q (w 0x1c2a078c01113d2 0xdd2099c72917d2 0x132c67f89950fae 0x3c3410941c39626) (w 0x4473488b483af 0x107c4dc8a6283cf 0x134c6dd879d03a6 0x132434d82f683e3)) (q (w 0x50409d881b0e62 0x201c4ef88d883f7 0x4ec42485f50876 0x19b44ef8724840f) (w 0x86609987e68427 0x22d206cc4bd01b1 0x60c0f381fb040e 0x33a0fdc0f10022))) (q (q (w 0x22421c42078236 0x141c2a986930f36 0x4fc09e82070892 0x277c06f879f0e3e) (w 0x4ec21d8af10cda 0x3242044c7ad0eae 0x192c31485531902 0x1e8c3ab813b0e3e)) (q (w 0x1404480170f36 0x277a09ec0cf0026 0x1e6c09d813d1902 0x1eb43d18089002e) (w 0x12a41e78886827b 0x4ec09e879f097a 0x5c3cd83a70f5a 0x3c40fd87ab0112)))) (q (q (q (w 0x129a09ec0110f46 0xd3c25686470b86 0x6e4766802d14ea 0x11e44e58b98827f) (w 0x1e043d5813f0f3e 0x29e424686fe827f 0x11e421589cb0a4e 0x14cc6ae879f0cda)) (q (w 0x4f43c0813f0f4e 0x1eb43d18089002e 0x4ec07880110f56 0x16fc668408983f6) (w 0x13244ef887b0c86 0x169470c87311836 0x4fe1038af0827b 0x8fe4e58b9f14f1))) (q (q (w 0x324426485c31505 0x9dc11f872b005a 0x4ec0678005071a 0x8fe19681410c4e) (w 0x253432485bf1dd9 0x26a449f42ab8aee 0x3b8439587cb0532 0x8fc10980d90556)) (q (w 0x504313813b027a 0x3204253413d8662 0x4ec09f80171a4e 0x1bd211fc641100e) (w 0x1fc425f82991352 0x206c3998641047e 0x4f61988141027a 0x8fe3e887a91025)))))) (q (q (q (q (q (w 0x60c6388bc90e59 0x2f243bb88008533 0x7ac141838c8567 0x11641c583050612) (w 0xacc3e687c70eba 0x5c14c89df0856 0x4ec067813f0026 0x51e0a281470282)) (q (w 0x24143f580e7021d 0x1c0a087c7a90fc2 0x1f144a78ee903a2 0x5c08787cd0e42) (w 0x8fc0a382130876 0x43e19681410276 0x43c40a87a90c81 0x7ec0788011027a))) (q (q (w 0x1a644e9410f8112 0x206c34589ea827b 0x74649c8ab2828f 0x1a6c21580dd002d) (w 0x4f40a384c913be 0x2240a0832d021e 0x440c1813b03f6 0x36ec375408981e2)) (q (w 0x11ba087c7e70e16 0x170c323413d811a 0x2c4c4c74147869e 0x4f40c641fb8aee) (w 0x4f60448011116a 0x84e25e879d0bdd 0x26d461682ab0945 0x2e7c6cd823b1132)))) (q (q (q (w 0x259211fc5771336 0x266c141c8e11626 0x2342b68e170aee 0x22409e8183031a) (w 0x54a14cc01101e2 0x81c23b845d14b2 0x63434f87d10e82 0x10ec08c8b430f52)) (q (w 0xd4c6f241198306 0x62c076866903d6 0x1d745fb83050612 0x2343e887cd0f8e) (w 0x23ec08c8017031a 0x2f241098ee08233 0x385c15485a70876 0x36ec5e48ee083d7))) (q (q (w 0x5c0c580e71d56 0x63403e86ed03d6 0xa6408c82a91c2e 0x22400888fb0c4e) (w 0x1f60c180f1027a 0x2ccc1d1822316cd 0x81c63789db08e2 0x10ec0c180cf027e)) (q (w 0x46641d818c81cf 0x4f4044807d0306 0x7ae55e81fa80fb 0xf4c2af899b0741) (w 0x62c06f89db12a6 0x62a0fdc43b0892 0x2240fd80170092 0x5d2024c0f100fa))))) (q (q (q (q (w 0x7ee2838e250892 0x1fc41e98d2716cd 0x5c38a847d1066 0x1e5c0c580f501ca) (w 0x4f403e81fb0092 0x12607880110112 0x188c08d83d70eb1 0x1e6a03ecaf11056)) (q (w 0x1340334089920a 0x19e330840507ba 0x22405c818901e6 0x4ec03e801717f6) (w 0xf1c3d187570c56 0x79c08c879b0c3e 0x3c4024862b0022 0xf5c1f2407d8306))) (q (q (w 0x22639886cb0986 0x22409f8a710e09 0x20ac34d810d0236 0x4ec21d8b5915e2) (w 0x18ac008814105ee 0x1f41ab862101e2 0xf3c73b40898092 0x31bc59983a316ce)) (q (w 0x2bc44c689db08e2 0x10ec0c1818b01be 0x130403440b98fa2 0x46631083350522) (w 0x39e237808d01cd 0x17d407381190fcd 0x188445a80b906ae 0x1f4310808905ee)))) (q (q (q (w 0x1f602480f10022 0x176085810100b9 0x24c35d862f13f1 0x1e7c26c88b500ba) (w 0x1e043d5884f0c56 0x17425f805a80bb 0x268428383d706b6 0x1124578882b0d36)) (q (w 0x12431580110876 0x1f43c087ab01e2 0x18bc766405d8276 0x23c3cf40899be2) (w 0x11a205cc01701ea 0x12fc253842b17f6 0x2e445a805b01ea 0x18ac09d805d002e))) (q (q (w 0x443d5884f0092 0x62c02ec07d0f02 0x2d9c263871e8173 0x20cc3cf83d317aa) (w 0x2e407286ff08fa 0x3c400884490a0e 0x5d403e87810092 0x1f3c03e878100ba)) (q (w 0x44024807d109e 0x5a024c01113d2 0x277c34d842b0eee 0x2c17b405d8992) (w 0xf342cf813280fb 0x2e60d481a31046 0x1f6008807d0091 0x15dc44b899b11c1))))))))) (q (q (q (q (q (q (q (q (w 0x6140a2806681cf 0x3c6005845f074e 0x117c0c18c9f0261 0x64422f41198016) (w 0x117c0c387770016 0x1f1407881190016 0x1d94098800b1096 0x1184009879f0c4e)) (q (w 0x68c06c8a5f194e 0x4441278ee115ea 0x1240d8818300fa 0x43c51340d98022) (w 0x143c2df855681e3 0x9541d0888d021f 0x24fc0bf8eb91372 0x44457a84bf033e))) (q (q (w 0x2a2c21b85868233 0x3ae46dd81f1080e 0x12fc005845f033e 0x188440d413395ea) (w 0x3024049413d8f56 0x12fc03f81190266 0x364078811115ea 0x6a40d8807d0306)) (q (w 0x1f60088049035a 0x6c403e80b91d79 0x296a008c0490022 0x43c4c140018002) (w 0x1f650f8a6c8093 0x1fe2bb820310dd 0xa3205ccefd00f9 0x36612e89ff11a6)))) (q (q (q (w 0x100458583fb1a21 0x29ca078c53904ba 0x14e407888e108ea 0x23e421080a481e3) (w 0x27fc70380d9044a 0x29629c8acd04ba 0x32a45be83c3165d 0x186a052c5d9014a)) (q (w 0x2c2206cc5dd0632 0x2f0c00b410f903e 0x4fe0aa82148233 0xe3a0a0cdbd0fa5) (w 0x9fc09f4145850a 0x5d61b88b7a82ab 0x1dd20a2c2f90289 0x2cb438141138226))) (q (q (w 0x1a7c13f8850830b 0x1e841048c8a830f 0x21a20c4c5390eae 0xb04254419188fe) (w 0x82c67841e78322 0x445ed81e683f7 0x9dc18b83c88407 0x80c482813f1a56)) (q (w 0x440c487a10306 0x1e6c0c18e2d03aa 0x22642358e6e8313 0x16320eacad50746) (w 0x80e12384a3080e 0x7540c8853908d6 0x81e29c850b0a52 0x60c2858e2d186a))))) (q (q (q (q (w 0x84e0c480110f36 0x17641bb8ba71615 0x1e8410442238622 0x281447b42098eae) (w 0x88c50188ef0412 0x14e40c482131c5a 0x10220c4c0110306 0x38b43d387570f42)) (q (w 0x14a20c4c1890306 0x79a0eac50b03aa 0x2341034209861a 0x4403981190412) (w 0x2cec09a8e06840f 0x79c0fd8dc8826b 0x9dc58442098a72 0x8961ab838d0427))) (q (q (w 0x81c08c81350fa6 0x4d60c4801100e6 0x2922103cc0d051d 0x95659d86150afa) (w 0x15f41e9807107f1 0x105423f8b3b1132 0xe82142c3fb080e 0x63409d847f1396)) (q (w 0x23414282470866 0xa1600882550022 0x26c03581d91815 0x226456d82070d7a) (w 0x101c20a840d0052 0x2ad42858a410906 0x440c1853f1132 0x14c01f85d680d7)))) (q (q (q (w 0x26c25481d900b2 0x60c71386bd07aa 0x290456d82071e06 0x10f40088899156a) (w 0x120c29f806b048e 0x4d4142850b011a 0x31cc0c6403f8022 0x7a029c1830992)) (q (w 0x1624324837303b2 0x10346ff8ab500e2 0x14a200fc407082a 0x226400f824708d6) (w 0x290401f83fb08fe 0x120c04682850a16 0x7e09a80110306 0x7f201fcb330af5))) (q (q (w 0x60c01f857b17b6 0x4fa01fc08d0a7e 0x23413f86670ffa 0xfe008803f00d7) (w 0x2342bd8b1b194d 0x7ec0c180290d7a 0x62401f806b0022 0x78a01fc01f026a)) (q (w 0x384071409b95b6 0x26c3878043120a 0x142c3b887f7102a 0x7c01f848300d6) (w 0x46409a81890022 0x2b8a00fc01100e6 0x342c67d857d0152 0xf5c25488e50e36)))))) (q (q (q (q (q (w 0xb045fe403f87f6 0xfc52085668087 0xfec021875f07ae 0x226201fc25503f6) (w 0x50401fc03f08fe 0x1624685409b8f9a 0x2ad40a685110c92 0x142c52087cd1132)) (q (w 0x1f3404d814108fe 0x1cc09a801f0232 0x91a00fc1890022 0x2cec0468a351b7e) (w 0x2c6c0be409b8876 0x2a600882ed0876 0x2a467a813903c5 0xbb421d8a9d0136))) (q (q (w 0xf4c55b409b8022 0x14145208a430ace 0x2dfc18b8d788153 0x23bc52383a10b7e) (w 0x88c0468a030406 0x88c5b280a90a72 0x16409540e18152 0x12a40b2854305e2)) (q (w 0xfa418b885702c2 0x12545bd828f0626 0x23bc1308ab51792 0x2a40c18a4d1132) (w 0x16600885d9174e 0x2a0425684db00a5 0x176404680590736 0x1d6a029c0110152)))) (q (q (q (w 0x1ac01e405982ae 0x14c05482d300e6 0x7c04d801101c2 0x2a746e4403d8312) (w 0x14da029c43b0d36 0x14c5b28357003a 0x2d8c11c84ad1c9e 0x2a43e582230fa6)) (q (w 0x349c0a68b14803b 0xf400e87cd0282 0x760088189003e 0x440398b910f45) (w 0xf60c1852c803f 0x2ccc25483e90475 0x9dc0c6813b0742 0xf44d482710dd6))) (q (q (w 0x2bb42fd8e310472 0x142423f84750742 0x4403988b5011a 0x1cc35c801d003e) (w 0xf200fc01d0022 0x2340aa40538992 0x17ec73e806b8fe6 0x1cc45a801d003e)) (q (w 0x292c3cd401f8022 0x7e00e801f0f92 0x2bc44d0811b023d 0x44c5ed809b8876) (w 0x2e3c00b40e18306 0x1cc3d180e101c7 0x3b5457840e1811a 0x47e046811b97b6))))) (q (q (q (q (w 0x151420883151599 0x23bc4c28b6b06e2 0x48402986470a0e 0xa2c69640538bb2) (w 0x1514090c5b1191a 0x101c30084c31666 0x4ac5ed84a68257 0x13bc20786eb110a)) (q (w 0x8f2095c601011a 0xefa09acb330a8a 0x151463081210abe 0x4d425483d30742) (w 0x48415b87fe8243 0x1bac20387f30276 0x180404684ef081e 0x4ac21b818d06ae))) (q (q (w 0x3a440298e53007a 0x1cc30084ef081a 0x5c070808d05a6 0x4403988b5023e) (w 0x26a01ec01f003a 0x2f5c41840538226 0x1bc5b380af07a6 0x54c6378023098e)) (q (w 0x37c03c898d08e2 0x1b94470818b031a 0x60c029813b117a 0x8e21d888508ea) (w 0x8c3e68a290281 0x1f24071879b0022 0x1cc00e801f007a 0x329c0f6401d8022)))) (q (q (q (w 0x284c26482750086 0x15dc0fd82770dd2 0x14e43f18c8b00fe 0x1f140c1869f03aa) (w 0xf1200fc0110a72 0x1f465185a919f6 0x17c1eb89370e36 0x79c0fd80430ece)) (q (w 0x9c2011c1910a72 0x8c3f482390426 0x440c1801f0d3e 0x55200fc01d0f3e) (w 0x1fac0c1869f0fca 0x1cc08c801d003e 0x292c3f3401f8022 0x7e00e879f003e))) (q (q (w 0xae44708b3311dd 0x26a413b86e913fe 0xad434f823904e2 0x1f140c182230fe2) (w 0x1fa2011c0a90fd2 0x8c3f580a9030e 0x3142011c79f0306 0x28a400b8601032a)) (q (w 0x1f1201ec7c50f3e 0x7c0c1869f0236 0x28c0334043803a 0x314407680f304f2) (w 0x5c1d389f1171a 0xf43f883570086 0xb4c03981830d3e 0x1f143f287650f3e))))))) (q (q (q (q (q (q (w 0x4400f80230fce 0x142c078401d803a 0x13a00fc53900fe 0x7400880730fb2) (w 0x1f6400e804e8047 0x74050403d80e6 0x20c6fc831e8087 0x17e1a887aa80a7)) (q (w 0x1c72033c4791c29 0x32ac39340799c8a 0x3043cd407d8a76 0x28e5cd8ab68137) (w 0x97a057ca2d1a9d 0x13244e340c18016 0x167400788e281c3 0x3c6211829c81c7))) (q (q (w 0x1f2007c00f0fd1 0x2bb41d0407d8a0a 0x8aa089c50505ca 0x4ec578411983c2) (w 0xb8415d866e8237 0x114100808705c6 0x1732022c18b031e 0x141c34040878abe)) (q (w 0x22bc6a485c6823f 0x4ae03987ae8243 0x15e02b85330e1d 0x2c8209ac2410d41) (w 0x2c22f414199be 0xef40f7874a829b 0x4420e87470e9e 0x22fc525415585a6)))) (q (q (q (w 0x55e00887470e76 0x20b40bb8cad0475 0x6e42bb874310ce 0x5540ab85771336) (w 0xef409a80110e9e 0x1d413741358022 0xef43d187a70772 0x208c1de881105fa)) (q (w 0x5561de882302e2 0x5560aa850916a1 0x1cc20abc3bd11d1 0x13ec4974161928e) (w 0x2774224811708e2 0xa435e87a705a6 0x15e02b8800822f 0x53c43b80711761))) (q (q (w 0x7240ce80ad0166 0x24402b81030066 0x13bc5948407082a 0xef435e8117002a) (w 0x200401482fd1046 0x211c766405785a6 0x1e9c02b8ab10992 0x11b417e813517ee)) (q (w 0xbf42cc82d302aa 0x297c56286ac80af 0x281c264814f1562 0x1af2038c19f0be2) (w 0x13240a78ab1158a 0x1dbc0148c770dde 0x7040df806500e2 0x55402b819f026a))))) (q (q (q (q (w 0x1f1441489408053 0x53401487e70fd6 0x13cc236402980ae 0x9fc40287ab05a6) (w 0x46441340579026 0x198404580850976 0x34c42068057029a 0x1fbc3e88813100a)) (q (w 0x154c16980290f56 0xa0c0f5402982aa 0xa202bc5771336 0x9dc27940718372) (w 0x1eac4028519047e 0xa40aa83bd00e2 0x1c40058b8480e3 0x2fdc6cb40298052))) (q (q (w 0xbf404487ac80e3 0x22e1de86ae8113 0x361c01483bd07c5 0xef4044408b8116) (w 0x3b32044c0290116 0x289c0448201064e 0x1e7a044c0290116 0x22601480890546)) (q (w 0x4ec19788c70339 0xb8406f80f703be 0xe2413d82010da2 0xef42ad408b85fa) (w 0x2ce2208b168123 0xa4406f86511106 0x53c17e86d105c2 0x194405987588207)))) (q (q (q (w 0x40c14880df0c42 0x53c56286d105c2 0x289c274817f0402 0x6fc03280911682) (w 0xef417e81bb0382 0x2240cf8029026a 0x1fc41ab808a8167 0x1e7c3f287e7049e)) (q (w 0x2240cf814d0166 0x2260148135077a 0x22409e85191009 0x542014c3bd0052) (w 0x3692044c7470372 0x1c5c2ef81f119e6 0xe2c1a7835513b2 0x124214408b8e96))) (q (q (w 0x4b475c89b90266 0x2ce0888241097a 0x22616980890331 0x1f8c0eb83670385) (w 0x9045ab84bd0116 0x107439d80290112 0x1462044c01105a6 0x1684044819f0166)) (q (w 0xa400883bd0e8e 0x5045f482048113 0x5a400a40b3838e 0x9fc4ba8dbb1686) (w 0xbf416981e51b3a 0x70a081c0290122 0xa408180b38166 0x206402d41038112)))))) (q (q (q (q (q (w 0x16e04480290206 0x189403a8a010285 0xb0c043407584a6 0x22c4323849f0946) (w 0x28041d08d5b0896 0x12f440c89b90092 0x1d4005819f0093 0xa4044805b0122)) (q (w 0x365c5fd851e810f 0x16c0a68157144e 0x6d42744103810e 0x2440e588190126) (w 0x22402d80870206 0x3b8c3d7405b8052 0x12d40b0408780b6 0x2d0c0248819033e))) (q (q (w 0xb4c0438edd027a 0x443a787ab0052 0xef428c404980b6 0x4f2043c05b100a) (w 0x1d3c02480870166 0xa6008802900b6 0x1263a385930e95 0x267436b8a850cb5)) (q (w 0x143c4ce405b891e 0x1d2c6de8750810f 0x246407899c8113 0x156a049cabf0029) (w 0xa61de802900e6 0x1894014800d0e21 0x40e5f487928167 0x1e9a08bcb031199)))) (q (q (q (w 0x1f62096c7ab108a 0xbf4312838f1296 0x204a09ec12d026b 0x34581813d0d46) (w 0x4f609686250052 0x1e9c24985970d6d 0x4f4014800d1606 0x204404e89f48287)) (q (w 0x3408b8b030286 0x17a08bc13d0052 0x1b3a0a1c7a70b2e 0x50a0a8c35704ce) (w 0x2c0c08b8075102e 0x45e09e8029001a 0x8b209ecb031021 0x204416987ab0372))) (q (q (w 0x45c014800d1606 0x1e6c09a87d08287 0x1ada09ac1430b46 0x3443cf8493013a) (w 0x3dc0ff82e28287 0x121c17f86c882ab 0x1164346814902ce 0x77411981550872)) (q (w 0xd3c19a83330096 0x16e421685d1198a 0x14542a9850d0b7a 0x189414d814d1606) (w 0x4d40a187e309f6 0xa40068b03022e 0x2740a887f08097 0x168c31282fd0a9e))))) (q (q (q (q (w 0x2c0c0a1804b027a 0x12e014800d026a 0x12c3a7809d0fdd 0x345818143027a) (w 0x17a025c1350052 0xc0c025813500ea 0x2ab43e9405f8166 0x1f4416385a305fa)) (q (w 0x45c025805f0b46 0x119c1d18c4a8097 0x12c1ca802880bf 0xbf403888b480eb) (w 0xa40068b0319a6 0xf443d5407180ea 0xcfa038c07500e2 0x110431981f5055e))) (q (q (w 0xb9408988d10a76 0x1d4038809d8a0a 0x1c616980290096 0x12c038800b0145) (w 0x21c44ac40b38052 0x27446882451562 0x67c03a80b305ca 0x12c1d5850500e2)) (q (w 0x3601482d3001a 0x24d2025cb2d0df1 0x13141e986491562 0x150459f40718afa) (w 0x17fc03985e280eb 0x13bc10b409d801a 0x24d400283b10906 0xf0c113883f1b2a)))) (q (q (q (w 0x101c5be828d0bca 0x15dc645886f00fe 0xb4c04e853904b6 0x192059c029001a) (w 0x340df8065965a 0x44e059800b059a 0x44c3cf85ff102d 0x4140388b2c8227)) (q (w 0x44c29c807f105a 0x1c6014800d0166 0xdd203fc38712bd 0x25fc4738761029e) (w 0x1c425e807f133a 0xf4c4ce407f801a 0x1c425e807f11ca 0x163c6684071801a))) (q (q (w 0x30d2059c07100ff 0xa400680b31676 0xf4c2c08c788167 0x2ce03880b315da) (w 0x41606880230e75 0x29c44889910719 0x33841688b2d08ae 0x9dc14588690742)) (q (w 0x29b465c83c3084e 0x1c4059809d0a72 0x2312053c029001a 0x1364106816d000e) (w 0xf2c469828d174a 0x26240fc84530526 0x29c2af84130842 0xb4c04e85391676)))))))) (q (q (q (q (q (q (w 0x2cc0148071001a 0x28ac2358226800f 0x2cdc4348b5b14a6 0x27429c8d83141e) (w 0x1c1cd839f07a6 0x412003c029001a 0x109a038c79b0b46 0xf0c14482511b06)) (q (w 0x3404e825d06c2 0x242003c0070052 0x1e003800d08f6 0x31e2048c09b0085) (w 0x1fa04dc3d702ba 0xe8429f872703e6 0xb9404d895907a6 0x341bf850505aa))) (q (q (w 0x285c00382d30052 0x1e01480070a0a 0x237c0038d1b0fb1 0x363c37a400d800e) (w 0xa63a8815b035a 0x1fe404827f0c79 0x5ec22880d50885 0x144204dc4c913be)) (q (w 0xb4c45781210586 0x1f0a04ec00d000e 0x53c34d40a788f6 0xd3c0618b148167) (w 0x4b43cd80c39bca 0x3563cf87a7001a 0x136c44884ad0165 0x181400a879b07c2)))) (q (q (q (w 0x1eb4048873b1466 0x34169879f01aa 0x2463d380070f4a 0x19c42280a70f55) (w 0x1e9c003859105a6 0xb4c02a40918122 0x1814003859100ab 0x371415740b3829a)) (q (w 0x388c264814f14be 0x67c00382d3005a 0x3441738493116a 0x1c2c8800d0f4a) (w 0x356048814d0c0a 0x182406a80b30121 0x1644048814d0c0a 0x1c12c4091800e))) (q (q (w 0x1fa059c0111606 0xb4c0598627001e 0x5203fc091000e 0x282059c6051452) (w 0x30c39f40a185a6 0x13b206ac7430e96 0xf3c43a8961095a 0x389c114855d0ae2)) (q (w 0x65c35188090fd6 0x1cc04880a101aa 0x1fc04e84fb001a 0x237c060800711be) (w 0x36003807f00e6 0x3470a87550121 0x332006c00711be 0x154006407f9c2a))))) (q (q (q (q (w 0x237c304800711be 0x360488197000e 0x4400385350e91 0xb4c0694055837a) (w 0x3992048c0071a36 0x1c01682910d0e 0x248444c86b2813b 0x1c0068a1b0572)) (q (w 0x249402a881f05a6 0x274766834f05fa 0x1c08380cd000e 0x1560038d4f037a) (w 0x3c04886270925 0x15407188b5000e 0x33202ac1bd000e 0xb4c003805500ce))) (q (q (w 0x4ac02ac0071a9e 0x2cb459d8a6680cf 0x34445868583043e 0x24629c852b043a) (w 0x24428580b31169 0x3400382d300ce 0x343a033c05500e6 0x24204ec067000e)) (q (w 0x28600382d30a16 0xe3a059c00d00aa 0x14e456682f304d6 0x113418c8b7a819b) (w 0xb7407482910e1a 0x334179825b05c2 0x2b3451480150b3a 0x197404e85390166)))) (q (q (q (w 0x3400382d300ce 0x28404e406780aa 0x2cd2050c00d00aa 0x302059c39b0842) (w 0x1764059899d01c6 0x19c04e85390142 0x34003805500e6 0x19e003860900ab)) (q (w 0x2760038d0f077a 0x1fe003805500fd 0x10c39d80951675 0x19c3028197002a) (w 0x154006842f0a16 0x1c03f82d3013a 0x1b8457d831c80cf 0x1e7c17381c101b2))) (q (q (w 0x34217850b0a72 0x1fc169809d00aa 0x19204ac067000e 0x1fc43c181bf0836) (w 0x29b465c82770062 0x3c04a82290ae2 0xb4c21784fb00ce 0x1c02a8e15001a)) (q (w 0x29a006c07f013a 0x1c02a8e1505a6 0x353a006c00d00fe 0x28ba003c00d000e) (w 0x12dc5b1400d896e 0x1cec0248a4a801f 0x1d42018c0110e8e 0x391437b40499466)))))) (q (q (q (q (w 0x196003892280ab 0x3792033cdbd0f2d 0x92c0ba407f9122 0x2c645968491174e) (w 0x1e4204ac3170bb2 0x19e003878100ce 0x4bc38e827f0399 0x1c3c08791013b)) (q (w 0x1c1be804e8143 0x1ce45fa8042814f 0x3a2c3a140c1800e 0x334c060801d0e96) (w 0x2aba066c37d0183 0x306060837d000e 0x1c06080cd0f11 0xc2050c0a10183))) (q (q (w 0x1ac3a340cd84c6 0x3342fd8e7d1672 0xcac6f2406b9046 0x15b436d892d0502) (w 0x22404585471b76 0x1d1c39d873f0e96 0x1ac41180c10022 0x37f2044c823063e)) (q (w 0x1b439d408b8022 0x5c1a7828680db 0x363c25f8a29162a 0x18045c688070116) (w 0x25d4036847b002e 0x1ac044808b1b1e 0x28a403f40cd8182 0x1fc108801680ff)))) (q (q (w 0x33422a40d38116 0x15b4307406d80da 0x1b403f80d30dce 0x1ac044808b0cae) (w 0x95a035c0cd0182 0x224045806b08f6 0x1ae050837d0182 0x1a8c3c7891f0729)) (q (w 0x1e043c8806714fe 0x19e669806b000e 0x1b65ab83ab1c35 0x19c1be80110d46) (w 0x19c008822100d6 0x33ccd3063e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2454463750349678758144177208942626),(1,1805962143481282566),(3,1523767),(4,98967590600839),(5,1761313),(6,616566985867709923645114810397),(7,616566985867709923645047701533),(8,16644522015),(10,14362787926),(11,14362820694),(12,35667554866665508609187862),(13,9150643533480057020530),(14,8264979115165266214943),(15,9335174030110902853747),(16,118205755318287),(17,8264979077781870870559),(18,12214255649),(19,127008760782983),(20,9298280533162491609121),(21,1058472920454586482),(22,15704932475),(23,86869069914142),(24,9150666050926827257971),(27,309521886265151356122341654560),(28,128654806835287),(29,9298275986130812846194),(30,75263897250088447996330015),(31,626472924181683594132276011086),(32,463918595677175822),(33,1008908578494611487),(34,292188307457499280008945066006),(35,90069032322399539177029670),(36,9297870646769508769822),(37,1121508468004732952),(39,12214755382),(40,9335174030109560742002),(41,75264118611054166419554358),(42,47153715040898917798707214),(43,626472622171607642007095926898),(44,112713364906123),(45,136904298446881),(46,76471420986570526797127759),(47,69823804830794958936662038),(48,1040449721489907826),(49,15704481907),(50,12483551265),(51,131953878548512),(52,124259243802738),(53,131956831895584),(54,1040433779108175902),(56,1008908581716516922),(57,16711630971),(58,1121523315976618153),(60,55011880442358691805782030),(62,8892389116447519326322),(65,118209714733110),(67,1139547611298881761),(69,1117019163908620407),(71,4353868498390212665366),(72,9335174030110903517366),(73,7896026203895711924255),(74,76473745609606132430741618),(75,123709487775768),(76,20771215915283921690592547077647237145),(77,626462344346448235736973123699),(78,8301854550427846492192),(79,70726698891498369059069974),(81,9150643533480996814962),(82,76473745654668521479733362),(83,12483551347),(84,1121525515335164018),(85,66498705320962372656046219),(87,132506654228591),(88,1116994974384054386),(89,1139544862318461133),(90,4169414539314941124622),(91,7896026205549476298782),(92,9187564045425673166993),(94,1116992773347049504),(95,136904366006386),(96,131956429242400),(97,76473745082646489094283296),(98,37783470306988181324013624),(99,8855148785701742788646),(100,124259243548786),(101,128655411044499),(103,1035928528602734689),(104,1008908581716049953),(106,626472924366119478331267350558),(108,1121523862712033394),(109,1116992771267158130),(110,1035927980457254994),(112,139103053266977),(113,128657893744673),(115,9335137998011188256882),(117,14351814606019314769930),(120,132506251927697),(125,1121528813467205789),(126,75264524642080826546430097),(127,1139545409993547963),(128,1035946122064060530),(129,1085491215858868257),(135,9187564043225574866976),(136,837756400364838945),(138,69519064235865466065895449),(140,4206335084793312657414),(141,118207567249435),(143,1053968769125630071),(145,9297996782743782801462),(147,519968972712984417544630951950),(148,1035945574254198894),(151,123707273224246),(152,1035951070201561121),(153,5132063715991265343409813350834209),(155,711635819253612574),(156,63472774989377980657303583),(159,4058734082569265209358),(160,1085491219684130973),(162,62126098292768),(163,9335043409225544777789),(165,4612240027708517974048),(166,704545),(169,968390482211733654),(173,1134993977985957921),(175,138552894513267),(181,83572547788824),(183,1058466872469971101),(185,9335151500564605853842),(188,1053965466295255136),(194,136902888505368),(198,17594266632206),(199,17594266599438),(201,1139535512979595432),(205,11031603344631304355874),(208,1080982120619196528),(210,9187564045975428014112),(211,1139547610694230130),(213,16912449647),(215,9335106461817874989170),(217,69521499480822018141249569),(219,136354475909272),(220,9335137998007966294048),(225,626472622171607642007162798236),(226,544988886527639569),(229,132506251944089),(232,8855256877039729688608),(235,76473708761182573151199346),(237,53331615809553),(244,124804368777350),(247,545000433682014264),(248,9335169517713907490961),(258,9335169526511544483992),(260,616566986015761322674733949006),(263,1013430876665798801),(265,1121528813870309425),(266,33249149604408520173936654),(268,8892366527523834789912),(269,136902889357398),(272,131953677172766),(274,75264524642103913941000224),(279,8892371075658583056529),(285,1085497266796888209),(287,9335137998012329361522),(288,1135009371282956318),(292,128654404575370),(301,139104395567159),(302,1121528813870252205),(306,8389574763),(331,481928594797756430),(335,968389930576674995),(336,116006396289046),(338,102816485367922),(339,72542264503350900373585951),(342,134152969150578),(344,68725986557981),(348,1085494517279621265),(351,139104060088413),(354,139102986346675),(356,4543774787472882829974632714567816),(357,4058734074872683814929),(358,1139539912703975539),(360,136904768463029),(362,9335174026812368273522),(363,4390680904153226805279),(365,549499631370035223),(373,131952066560054),(391,55315034689386229911437448),(392,9187564043223428407410),(398,5111783787106199814651092227203186),(399,136901680873582),(402,9335169517710417797235),(404,4058549434984543019022),(412,698125016411553834),(416,9335174026812032729202),(418,56628540211242),(424,67078330368055),(430,15089999657227509891106),(434,37178158657775350155837471),(435,76473450443706896271777906),(437,626470505961037421953245708320),(443,1139547611097047154),(448,112162401099862),(452,4026990640),(453,4026990624),(454,4026925088),(455,3758489632),(456,43434400538649),(457,138546786869273),(458,139103993389170),(460,1116959785716924494),(466,4353868498393367126038),(468,76473450461718548955234418),(469,1058472916629209118),(480,1058445978594369566),(486,132496385908767),(499,139102516559986),(501,66528171647035),(511,8486322015906839191567),(512,1085494517749325969),(520,76473745587108476802629746),(521,120960642007155),(523,67707963312575267686416417),(526,1116992773749678110),(530,1139523417076097139),(535,76171514199766513923932342),(541,14430134386),(547,8486466131096257806366),(560,8264852994036614610977),(561,1058472920454709362),(588,1116992768380895264),(592,1135030262003892257),(601,14942425704640249831496),(615,1841990940500246534),(616,7896026148918587023374),(618,1139527816330846322),(621,508960090381475872),(622,15053106169082507026464),(631,6510215200),(640,194621209395299),(642,129208120270962),(643,15705358563),(644,15436898419),(645,15705333875),(648,9335174029561348718773),(649,963870379506655255),(651,9335174030106943537182),(652,8188248167),(653,1053921485091233807),(654,1121528263039909912),(656,67077122220111),(675,1116979579207491614),(677,1139543212648005808),(678,9334903784441547784225),(679,123155906150433),(682,1117024661197946937),(684,124257096065138),(690,8855256897381701705760),(694,10604380175),(695,8301854571868054609943),(698,436879402505281550),(709,1053953923772194957),(710,9298244509318241714379),(716,1080987062314139680),(725,9298212942331757051934),(729,9298212978615975682079),(730,1139547061341741171),(737,134704335839346),(738,124808731189362),(739,1139547610090717298),(741,134154512908402),(742,1099002567986659442),(748,139104933027954),(756,9335137989766931775669),(757,9335169523759611019379),(758,1117027411990839411),(771,1139543212648358002),(774,1080987063388176416),(776,66528373276728),(777,8855148785700199391264),(780,963870386419859479),(807,9187537018878160076914),(809,837756402310766650),(810,1053965468711075873),(813,86871888822305),(816,463918595744325646),(821,1135035761172635702),(824,67078330433646),(826,62126098210841),(827,7896026175310087708686),(828,1121520014756601971),(829,563012083009683485),(831,128658296455283),(833,8633913982896099409950),(834,15089887040847405711394),(839,8188248143),(840,9335151504415446753448),(842,9150404802561121189918),(843,62126098219033),(845,120960708722802),(846,123707608793245),(847,123155906297871),(848,1035914783902056478),(853,126457998655607),(865,1085491768768553075),(872,66524144877606),(875,86871620321313),(876,131951999451169),(878,7583645734),(883,15100747921),(888,9297996769549643268126),(893,8486322015903215337502),(894,1139547610023305330),(913,128655411011707),(915,8671014676762847412338),(919,138546786852879),(923,1135025311517139054),(934,136903291781273),(945,94015156838448),(955,56630687973455),(957,8892393607397393236000),(963,76473229028697973461344270),(974,123709487816849),(1004,67077927714871),(1007,1135035759159369752),(1009,1139543212648317114),(1014,138554169581646),(1020,9298212923084531556374),(1025,1053968765031506022),(1032,64878904459323),(1036,15100797085),(1041,16108011631),(1042,842271545871089778),(1043,463924643528040503),(1046,123155906691105),(1049,14430077081),(1051,6510215199),(1054,9150666024536668110878),(1056,7564079388915934544008),(1057,66524144730129),(1058,66528037232672),(1062,136353804632183),(1063,136354878374007),(1065,70729023347880444159049742),(1068,9298276030116244635762),(1069,684609271002226720),(1071,98968060395688),(1074,30238650343438),(1076,1121528813870358728),(1077,131951999451151),(1081,123709823385754),(1084,67077591982135),(1087,1139526165050114081),(1092,70728875539728028401917966),(1093,1121520012877856801),(1096,138550948626493),(1097,136351656632398),(1098,963870386419589150),(1100,16980353224),(1101,1117015865104793657),(1106,1117010365936230430),(1107,72845455256526777952116872),(1108,1116992773750186014),(1109,131951999442974),(1110,1117015865104982112),(1111,1139547610090455154),(1113,1139531665762771132),(1114,8188248174),(1115,6241738779),(1117,1139543210634641553),(1119,126454441304094),(1121,100066161770511),(1124,1135035759427665981),(1125,508950193299922958),(1130,9150670557827942449320),(1135,16108044399),(1136,132505379938449),(1140,131956831371382),(1141,123155906756641),(1143,128657626144882),(1146,1135043461243691128),(1148,15503794342),(1154,43432857034774),(1157,4353683833213707083801),(1159,126456051982414),(1162,531454995149824022),(1163,1134990677236408344),(1164,8486322015906839584791),(1165,67705675578503866731462686),(1166,806209208243904534),(1169,10670751777),(1173,138548934721597),(1175,7342335626572483805239),(1177,531481384637095958),(1180,1080963972637270070),(1182,56628540211214),(1184,468430991934480439),(1185,1139543212648317098),(1187,32439351377949),(1193,139102315430088),(1194,129206643695786),(1199,139104060407989),(1200,139101778206877),(1203,1139534964968824946),(1204,139102651064474),(1207,1135043453391888462),(1208,76169041809058652980764698),(1209,391843957598208031),(1210,16107307057),(1212,131951998935070),(1213,14161641672),(1214,124259109585010),(1216,15101305032),(1225,128657626120396),(1227,138554572242993),(1229,139104060350578),(1232,14094540954),(1236,5301944337),(1237,391856601981779999),(1238,16106766385),(1243,67707963308071667656384545),(1244,123709823721632),(1245,9335137983717805637662),(1247,123155906789409),(1248,67078129041505),(1250,136903626702872),(1253,139103993176218),(1256,1080950778497736734),(1257,67623992098848),(1260,139104597319868),(1261,118211594494102),(1263,139102315061402),(1264,355814609279770649),(1265,6973675491067398676618),(1268,1884271),(1271,128650578870327),(1272,56630687948822),(1275,128655411290235),(1279,1121528813870252208),(1280,15101165721),(1298,1080987066475348001),(1300,139104932782194),(1303,75264524642039040540377120),(1305,68727396507755),(1306,15906521293),(1307,1135024762096869462),(1309,851282596570955932),(1314,8671014676764995158130),(1322,15168348274),(1326,129206710657163),(1333,129206845006024),(1334,1121528814205984976),(1335,7583645710),(1338,6510313504),(1340,1139522869333803122),(1351,391843406298734606),(1355,1085496718316454002),(1358,1040449725516931207),(1359,9335110968719057592490),(1361,995364245313847356),(1362,139102516641946),(1371,129208120082546),(1372,136351656902713),(1376,1139543212648267957),(1379,6510313501),(1380,8855446048566722609185),(1382,1139547610493157490),(1398,132506923581645),(1400,118207835979890),(1402,10604478497),(1404,16175046705),(1406,129207381745803),(1407,1139534963089514610),(1409,136347428249630),(1412,1121528813870309552),(1413,9187564043223227007144),(1415,139101778436253),(1418,1139547609687883890),(1421,136904030478493),(1427,9150404802557564420126),(1430,16711778457),(1432,1085496717980688557),(1434,1139544862318362829),(1437,16711868620),(1441,129207717519474),(1445,1139539913106481325),(1446,1139544860908806325),(1447,1139547609687875765),(1449,139103993176251),(1450,74962293205176722878677106),(1451,837756400364838942),(1457,616566985867709923647262515232),(1460,76473745650164368942637170),(1462,114912522731674),(1464,1103502867535650930),(1465,9335137993614417010803),(1466,9298280537012527595635),(1467,6715326495144419672203),(1470,139104597410001),(1471,123159665287320),(1472,111064097464474),(1473,950359589014364275),(1477,1135043460707532914),(1478,68723436552224),(1482,128650780237934),(1484,139104396075212),(1486,1053960520640577650),(1489,32989040082969),(1495,1139543210835968173),(1503,680108418677530674),(1504,3758358545),(1505,67077927714903),(1510,6715317473099207065632),(1514,8389402653),(1515,1085466478256726161),(1517,85214298890254),(1519,1139523418216947827),(1522,1080990366620844071),(1523,1747451634491203618),(1524,132506251927705),(1525,1819509228529131554),(1527,819754099772031030),(1528,126456051916854),(1529,1035927978041565294),(1531,7583760416),(1536,1121528814138884321),(1538,12214722614),(1548,1008924526245576761),(1554,1035951071812124711),(1562,1121528813870399702),(1576,43432857034778),(1585,131946630283296),(1590,62129789255694),(1593,8855274911783164182555),(1599,810742502202261534),(1616,1117015863494377505),(1622,8892141388778314014750),(1625,53330072436767),(1628,1121528814205984944),(1630,1035914782559707169),(1639,9298276032309361516649),(1641,1966191),(1648,124806650757288),(1659,1040418382992457758),(1660,1040418383730794526),(1670,126456051646503),(1671,15705358447),(1679,963870386016215063),(1681,1053944579600334891),(1688,1117019163639873575),(1697,43433930833951),(1698,2080555025),(1703,1917039),(1706,563012083009732667),(1707,1035914785915191329),(1719,5829819693471006720031),(1726,68723436617760),(1729,132506923409578),(1735,136904298438801),(1742,66524144861216),(1755,963857189662777374),(1757,139103321661585),(1761,124801818386491),(1765,1139543212647948381),(1767,463914196019839007),(1768,4390834039735166697503),(1773,74961887138102023406616607),(1778,7583793184),(1779,8486213909171663159326),(1782,1135039063197180016),(1787,136351656296505),(1788,126458199982199),(1789,1121530463137374361),(1798,126456051982451),(1805,1053944577990287390),(1810,1053944579600900150),(1811,1080992565912535083),(1813,1135035759562022942),(1824,1035927980054863896),(1828,391856600438267929),(1830,56220880485852659434766368),(1831,1134992874514653262),(1835,391830761847857169),(1858,74961665925842512922214550),(1867,544988886527975456),(1872,1035914781552861214),(1882,4169428079254035374094),(1883,508963388580814865),(1890,1135039055748030576),(1894,66524480462880),(1920,85214298890262),(1925,114907086069792),(1927,9335137963375833579550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x151c38b83550711 0xa5a03fc6e70f3a 0x9fc67b807f0ada 0x1d2c39d873f0be6) (w 0x1ac060874f114a 0x1e0203fc01100ce 0x1fc1be8007013a 0x1c03f82eb0182)) (q (w 0x22646586da80ff 0x4bc39c88c300f1 0x19a03cc0070f02 0x276060807f0cf2) (w 0x286060847b00fd 0x156724808d00a9 0x37941a78b151121 0x363c066c48b1302))) (q (q (w 0x34e04e80c100fe 0x3a63818e570dc9 0x19747248709027d 0x123c429856d01d2) (w 0x197406989750ada 0x2a4050801700ce 0x1ac03f8079013a 0x363c63940678182)) (q (w 0x389c4d4818d0dde 0x1ac060809d0152 0x1f34003879100fe 0x19e033886b0e96) (w 0x12142458981041d 0x1e669189a880d7 0x30403f88190199 0x1b7a03fc09d00ce)))) (q (q (q (w 0x1e6003878500f2 0x19c003807f05d5 0x2b24088800080cf 0x2c452814d0e86) (w 0x1d1c39f873500ce 0x19a000c0110e9e 0x443a388ab0266 0x229437880310002)) (q (w 0x4445580670016 0x1cfc2b680888003 0x19c0a68ea10002 0x20441d540018022) (w 0x2294341873b1156 0x4445580670016 0x2f0c0a640018002 0x203fccd30063))) (q (q (w 0x1c033802506fa 0x9400882208003 0x6000800700ce 0x1cc03381b30299) (w 0x222a044c8230002 0x4044809d9b1e 0x123c36b408980ce 0x19c00080a1905a)) (q (w 0x33603980308183 0x19c36c854f0b2a 0x2a401240d38002 0x16423040a9800e) (w 0x946aa84fb0ab2 0x128406889bf000e 0x2db202cc0670caa 0x9c05688410672))))) (q (q (q (q (w 0x1bc0688073033e 0xbc41488033137e 0x82c47583170212 0x342013c007004a) (w 0x1b6432a85731b86 0x16401380670942 0xe8405486550472 0x34c04a84910912)) (q (w 0x9447589bf01a2 0x436c8089000e 0x30404e80c100ce 0x19c03280670002) (w 0x4404586a08003 0x90411f8e1a804f 0x32b40138b5700b3 0x33c0848033061e))) (q (q (w 0x1d0c00387390e9e 0x9e008800117d2 0x1cfc39d83eb0e9d 0xdc3a840658022) (w 0x443a2873b000e 0x4dc0d788a4806f 0x33dc1d58239006e 0x9c39d803780ca)) (q (w 0x3c2c45340658022 0x424019830f18fe 0x9c117806d00ca 0x1d3c0008be90e86) (w 0x9e00880070e72 0x13243f180e706cd 0x22d45ab82411c36 0x4400088bf0116)))) (q (q (q (w 0x194036803680cb 0x25ea01bc0110e76 0x2a7410581b711f2 0x22940a08037806e) (w 0x19403685a3116a 0x1c39c8001004e 0x2292013c0110e7e 0x1b42d188b5006e)) (q (w 0x9c0e781d300ca 0x4439f80070e72 0x1cfc0ed8742804f 0x2f0201bc0110db6) (w 0x401b8be90a8e 0x9e00880270db6 0x1cfa032c547128d 0x22600880678d1e))) (q (q (w 0xdc6568dcb158d 0x386c11f81c30e86 0x1c5c0008b570482 0x22c0448011004e) (w 0x8e408d8336806f 0x17cc4528cf7021a 0x1c39c874f0112 0x1b439d871706aa)) (q (w 0x1c5c01b80650022 0x9e008873b004e 0x1041c1804d066d 0xc11b808504e2) (w 0x1ddc05d80f90d12 0x168c0a6800713e2 0xc08880588007 0x424019830f195a)))))) (q (q (q (q (q (w 0x20b43a180cf0026 0x1ce43a78001137e 0x1cfc39a873b000e 0x443a38027033e) (w 0x9c0008103024a 0x1b5c078865a8007 0x9c000800311d6 0x229403688b48007)) (q (w 0x4439f85a30016 0x14a001c003004e 0x46003801d0046 0x42009c00717e1) (w 0x76001848f13d2 0xa011c47b0005 0x8c008c9e90022 0xca46c7816a8047))) (q (q (w 0x9e04680551c92 0x39341658d8f0dc9 0x194c013875d0f8e 0x27a400880278006) (w 0x460118017003a 0x4400188bf063d 0x8e24186f8803b 0xc1c04c82791719)) (q (w 0x1d443a287351afa 0x1d0c00e85fb1452 0x8c3a3873f0e76 0xc23d80030022) (w 0x8e37e8516803b 0x4445f801d088d 0x1e12008c00300e6 0xf46a785a3007e)))) (q (q (q (w 0xb345cc401d800e 0x5c5e180011a9e 0xc0088073003a 0x104c2af81a4803b) (w 0x393c2568209186a 0x1e143e287d316c6 0x740218d4f0b46 0x44001800700e2)) (q (w 0x2bc021401d8002 0x760088001003a 0x142a019c00308f6 0x14e40198c351802) (w 0x7400080110006 0x5c05780268067 0x74019847b091e 0x5e00080110006))) (q (q (w 0x7628b89bb04b9 0x8943a840278002 0x168c01388b51b6e 0xc00880730002) (w 0x9e00b873f0e76 0x27fc470845311dd 0x8e44d486db195a 0x9c67b83ab0622)) (q (w 0x5c39c873b0e7e 0xc00080070022 0x4406680028023 0x1bc0c0401793d2) (w 0x21a459682d101ae 0x26fc18b849116ea 0x44012819f11d6 0x5c00f8539000e))))) (q (q (q (q (w 0x142c60080030002 0x14e4008800b186a 0x5e00080170006 0x2c2a013c5210261) (w 0x9c18880fd045e 0x2bd407d854f11d6 0x53401280a1002e 0xc0398011033e)) (q (w 0x3012001c001000e 0x29c0014011800e 0x1c8415887d2802f 0x53c02e40278f8a) (w 0x5c00180070f0a 0x2b1a019c0070246 0x39c1448ce1057e 0x389411f85770fc6))) (q (q (w 0x13bc20786df1382 0x1c743c487850002 0x48c00b80070066 0x72c05e4033800e) (w 0x1c741aa80030002 0x4c0198037825e 0x1c3c0878d109e 0x48a009c00306fa)) (q (w 0x38944e04033800e 0x5c00880330c0e 0x1c3c480010026 0xc1be80170162) (w 0xdf40038781006e 0xc00389230006 0xce54b81288027 0x1c041801100e6)))) (q (q (q (w 0xde00080170026 0x2cd41ec80510155 0x258426489df014a 0x5c00980010bb2) (w 0x163201ec003029e 0x23bc25486df11c2 0x1e5c5b184ad1352 0x22d46fc8539007a)) (q (w 0x20c0a780371a46 0x4c00080730006 0x1e140128781002e 0xf600387890022) (w 0xbcc58a8af90711 0xd541bb8acd1476 0x5c00387810e3a 0xfe00080130a72))) (q (q (w 0x47c01f800f0f2d 0x403980371382 0x4401287810026 0x1c01e871d0f12) (w 0x1ac0198078801f 0x4400b80730106 0x40098003001e 0x6001837d000e)) (q (w 0x840c640038646 0x3e1528000800f 0x2008c3690001 0x209400040138486) (w 0xce0b18000802f 0x201bc1590001 0xd34000403d8686 0x10e1b78000807f))))))) (q (q (q (q (q (q (w 0x2026c3790001 0xd1c000405386f6 0x1661a4800080ab 0x202ec33b0001) (w 0xdb40004065867a 0x1b657e800080d7 0x2037cb530001 0x2d3c00040719696)) (q (w 0x1e652e800080e7 0x2023c003008d 0x32c000408995fe 0x2565b880008117) (w 0x204ec0ff0001 0x64c00040a1936e 0x29e5988000814b 0x2054c9f70001))) (q (q (w 0x1a4400040ab8d3a 0x2be2a68000815b 0x2058c2ad0001 0x2f7c00040bb8e46) (w 0x3060b78000817b 0x2065cb0f0001 0x2d3400040cd8342 0xe00180448003)) (q (w 0x254a022c43b1715 0x276c0a988991166 0x1d3c20e81ee819f 0x2c52068c74b0e8e) (w 0x1ce2069c03d093a 0x264a06bc74f1b3a 0x276432485c3146a 0x12f4019803713c6)))) (q (q (q (w 0x22bc06985c68067 0x67c0558af481a7 0x24ac5d1870281cf 0x29bc53a869e81d3) (w 0x191c4ec84ad01c2 0x1941188aa50bda 0x2764256860c81e3 0x2a9436c85ed0c8e)) (q (w 0x23a2078c06501e2 0x25043e940f99c1a 0x3b143cb8807199e 0x3ee0af8a370c3a) (w 0x1b74138834507fd 0x3ec45a40ff84fe 0x3c44118e0d0207 0x3fe41180fe81e3))) (q (q (w 0x1d4c3c583650f09 0x1bec13f80f901fe 0x2f9406340ff84fe 0x1f42063c82301fe) (w 0x9fc4228d311a86 0x1e2c461821481ff 0x31c0ee882301fe 0x1c3a063c69504fe)) (q (w 0x21ac1c88a8f0702 0x31c3a587910f9a 0x31e07880f9084a 0xfc0218873137d) (w 0x67c43f80e11706 0x383408180f1018e 0x66c02340c79046 0x3d410d4047849a))))) (q (q (q (q (w 0x2340c240f1831e 0x18c4e5867504e6 0x1fcc09f410384fe 0x3434100808d020b) (w 0x9fc06388230206 0x230c138410381f2 0x40e081804e820f 0x12e5fb82fb0095)) (q (w 0x18c08187391396 0x3c2081c0c701f2 0x1e443a580c710d6 0x38345ca81031396) (w 0x373c3e940f19046 0x1e5c4cb8751100e 0xb72081c0f90c3a 0x40a084c29505ea))) (q (q (w 0x10c04d40f181e2 0x16c4df88eb0137 0x1282081c00b033e 0x1874081810d8052) (w 0x31e06380f101f2 0x36745f380eb05c1 0x37dc3e3875d0212 0x2fca040c081011a)) (q (w 0x1942f540eb93d2 0x24f2078c9430aee 0x2341e64109870a 0x53407a82e10212) (w 0x42601282011c1a 0x32f40d181a90431 0x57c5478a368223 0x18c3618b990227)))) (q (q (q (w 0x2345cc87d2822f 0x18c30e86c3022e 0x2e643cb41178a12 0x18c30e85090d86) (w 0x3c208dc0c701d6 0x46c08b87510a2e 0x3ac03180a70c3a 0x245a08bc509018e)) (q (w 0xe4c250815b17d2 0x40c078411b8c3a 0x3ac03181170236 0x1f22063c509018e) (w 0x3c63a38105011a 0x9dc2a5827f1001 0x3c6403801101e2 0x41630e8d430fa5))) (q (q (w 0x41408bc7631285 0x1d4208fc0630402 0x1874031811f022e 0x80432c8272822f) (w 0x32cc5968df6823f 0x19d43818dbb0f8a 0x23403d86e50f9a 0x18c08289cb023e)) (q (w 0x12f448d407b8402 0x2fdc20e8073095a 0x1ec3a587510e7e 0x18c30e80f1022e) (w 0x142406380eb0cb2 0x1874397811280e7 0x1ec008854a80f7 0x120438740f180c6)))))) (q (q (q (q (q (w 0x25a41d087cd0722 0x272c13f8a8f002a 0x41404689ac820b 0x3ac03180f100f6) (w 0x1ee0398277018e 0x1d44008854b12f1 0x31c039827700f6 0x1ce075861d00c6)) (q (w 0x152c1188277020d 0x1ee00886591286 0x1964078c78b027d 0x1ec3c888c304fe) (w 0x187403987390f2e 0x31c28480eb00c6 0x18c084811080c7 0x18c706811b0d42))) (q (q (w 0x26e4050824880e7 0x42f4803f059e 0x440708ac1058a 0x67c06381f700e6) (w 0x43407d400180c6 0x403180f90c3a 0x257c2b1803e80e7 0x3842548011058a)) (q (w 0x2e5403180c700e6 0x670680011046 0x409d8c510f91 0x38343508e0d0a32) (w 0x28dc4b8875080c7 0x4ec031861d02be 0x1644a140738002 0x1c049800080f7)))) (q (q (q (w 0x1e00080630276 0x51436e80471bc9 0x1d2c5fb82f504fe 0x1d1c2d0820100f6) (w 0x142400387350e8a 0x1e03985530002 0x1c39c88c30319 0x383433f80010276)) (q (w 0x2041348d9c8003 0x1e04685ff0fa2 0x9ca023c26905c1 0x353c4f7406385b6) (w 0x3c3a03dc04f00e7 0x20603d825b0372 0x1bc0254093907a 0x1ec040874b0126))) (q (q (w 0x1be2da807a8097 0xf0c1d0806512a9 0x2df414685e516e6 0x24465c8a6d003e) (w 0x1ec12d857700de 0x1e1c387401f8002 0x1960c780e517ee 0x9fc3bc87fb0429)) (q (w 0x334c032855505fa 0x134403d804b003e 0x1e02580070096 0x394031827f0a39) (w 0x2f459d4065831e 0x7c669804b00ca 0x19602584d1000e 0x216a037ccd30fb1))))) (q (q (q (q (w 0x1bc01082cd165a 0x1c032808d10d6 0x13c025807b003e 0x7e2ff8736800f) (w 0x8600384d119a6 0x1d44025ccf91169 0x17fc0038cd30042 0x84c03140218002)) (q (w 0x2712031c15f031e 0x18c2d1818f01ca 0x7c268406389a2 0x12a44958aa2803f) (w 0x20cc1cd83d31702 0x63409d896f0fa6 0x63c07287030a26 0x18c00f86590b46))) (q (q (w 0x7e01080070002 0x1c3a885ff0095 0x7c39f85a30002 0x8630e806e803f) (w 0x12e2b680b90001 0x3d460080190d3d 0x14e42ff804b002a 0x1c04687d30042)) (q (w 0xd4200cc001003e 0x1f4400387d30c3a 0x8600f808d0032 0x64010826d0931) (w 0x1a3a00cc01f011a 0x643a8873f19f2 0x1cc2ff80070002 0x1e16586de8003)))) (q (q (q (w 0x60268001009d 0xe2a008c0110a21 0x9e413d809906ba 0xdc4df401989ba) (w 0x1fc200fc05b0206 0x187401840218052 0x334c0d8801f0042 0xdc04d40218002)) (q (w 0xc94055865a8053 0x1bd2018c001033e 0x23aa025c7150dce 0x67c01889bf0052) (w 0x1282014c0010016 0x1fc000861d0096 0x6a40d680210052 0x7c01440218002))) (q (q (w 0x46c45a401f8002 0x168c0a685fd003e 0x860108001079a 0x8430e801f0ea1) (w 0x5342fe8066803f 0x60108001003e 0x10ba00fc4b70cf5 0x245438140218122)) (q (w 0x14c00040299a1a 0x171454f803e8003 0x4c03c83d700da 0x17641a080b103d2) (w 0x15b40c740138002 0xc600088eb01aa 0x23ac06a8f010025 0x4e0008a290c32)))))))) (q (q (q (q (q (q (q (w 0x158425585c5007d 0xfe2ec86450abe 0x1dc5b483c30591 0xfc0358043014a) (w 0x44e58a79006a 0xc40098f01000a 0xb541a08a290c32 0x1600088eb01aa)) (q (w 0x28a40028b7f1731 0x17640438001009a 0x32408e40058002 0x332009c50508c6) (w 0xd6000803197ee 0xfe47580051572 0x54000850500bd 0x2fdc2b2404f909a))) (q (q (w 0x54475805b9572 0x15a01fc005007e 0xac00940578002 0x15e00080570027) (w 0x1ce202fc0010c0d 0x18e37c8743022a 0x1f444cd88e10ef5 0x18c6a289050dca)) (q (w 0x15c00a861900be 0x4475803f0aee 0xe5201fc0051572 0x45a140578002) (w 0x2fdc153405f807e 0x2bc26a81f080c7 0x1960008af50dae 0x54032820500b5)))) (q (q (q (w 0x134002803f00be 0xfe0318014800b 0x16e38182fb0f09 0x18641d5803f120a) (w 0x30d447580010026 0x17e00080130a0a 0x291201fc8eb007d 0x6c1ce80090a7a)) (q (w 0xa8428280a710b2 0x2ae4426804f007e 0x541d5800500be 0x2600080130c32) (w 0x1c9c327853f14d5 0x141405f801b80ea 0x2414631403f8002 0x2ada027c0010756))) (q (q (w 0x457a84bf0182 0x25f4007885e80bf 0x1f452283a10a7a 0x17c02780a715da) (w 0x1864004803f1572 0x2600085050026 0x406688eb17ed 0x10ec0938c18801f)) (q (w 0x3344f4808d0002 0x1ce2009c05b0002 0x4c01fc6f905f6 0x3e4758009001e) (w 0x2bc401b8bd50ded 0x407287070e2a 0x2414000808301be 0x3434487890a8027))))) (q (q (q (q (w 0x4e00987030f0a 0x1d443a287350031 0x1be439f8743071e 0x1646c140138026) (w 0x6621d8af102a6 0xfc000890501be 0x4c55c805b08ea 0x1400488eb001e)) (q (w 0x3e00187c8800b 0x4e00089050f0a 0x4c39c89330e8d 0x16c482803e8027) (w 0x1430c8df90026 0x347a002c00911d6 0x4482856f0106 0x243c2b780028027))) (q (q (w 0x400987850f92 0x1862009c009000a 0x1d1c10082e11686 0x400987390782) (w 0xfa02fc009000a 0x355a009c05f0026 0x37e46c78ab91266 0x2bd401286d70c32)) (q (w 0x2400280130016 0x21408c4005809a 0x4e04a81728013 0x20a01fc0011451) (w 0xb40308291177e 0xfc55c88b500bf 0x19c2030c0011a9e 0x2b42084063813e)))) (q (q (q (w 0xae402a8a7880cf 0x1b943e68bd71176 0x351434b80390152 0x24143818785116a) (w 0x403080150c32 0x18647580051a9e 0x20c06d88650e25 0x45148893011a)) (q (w 0x1814461818e80d7 0x1ac00a861900db 0x17a030c8eb00c2 0x22d433587df05f6) (w 0x22d202fcd4f0002 0x3744041406b8fda 0x3c2037c001019a 0x234584827705ae))) (q (q (w 0x17e42ba871280e7 0x1cc4568083011a 0x17c6a7800100de 0x2e740458b7680df) (w 0x1a5c066407395e2 0x1e1438188eb0002 0x1bc449805b021e 0x184475800500be)) (q (w 0x353c482806a80bf 0x5430c806d00df 0x23ac002806100be 0x37c21d8e8480bf) (w 0x17c2838967120a 0x23ac01f8001000a 0x1f24072800280c3 0x403087030f0a)))))) (q (q (q (q (q (w 0x213a030c05f11d6 0xfe02f8061007e 0x394030c7df1169 0x1d60008083120a) (w 0x1d472089e10105 0x243c03540758002 0x146a7803f00ea 0x241201fc05f11d6)) (q (w 0xa43c2406b8c32 0xfc30c8df900d6 0x1ca014c8eb00be 0x1d3c338802d00aa) (w 0xc46a78001003a 0xbec47580050002 0xc601486f90e72 0xfe3a482650ea1))) (q (q (w 0x3a1202fc9150df1 0x259c016829f1452 0x22d400085070112 0x1d1c100805f01be) (w 0x146a7803f0062 0xd2018c0290e72 0x22a43018747021e 0x1ce417d88eb0062)) (q (w 0x3c3a018c0290df2 0xfc3a5825b00c6 0xc430c88950d2e 0x23ac01486f90e72) (w 0x2412014c0051a9e 0x404180318ade 0x108c1b587d0806b 0x1a5c37280cd1452)))) (q (q (q (w 0x1e1402d856f1a8a 0xa404b8001006a 0x1b943ce80e8806b 0x20c2b780311a8a) (w 0xc601a80290002 0xcc4e98147094d 0x16c45a8039097a 0x353c000806f120a)) (q (w 0x186400a8029000a 0x5430c806d0062 0x6a403040318062 0x1b5c6c7860500ca) (w 0xc40a68af5004a 0xc601480051a9e 0x22d4016803300e5 0x2762019cd4f0002))) (q (q (w 0x22d401c84bd012a 0x8c3a78ecd069e 0xcc00a86970e96 0x1ce437c8d4f0002) (w 0x2252011cd4f0b56 0x8e01188a908f6 0x363c0328e2b10f1 0x8c0a68af50dae)) (q (w 0x353c01480310e72 0x16029804d000a 0x1d3a011c66b1169 0x1e5a014c7390372) (w 0xc63c8812f179a 0xce3c782650f2d 0x1d1c3e481390fcd 0x4482800e806b))))) (q (q (q (q (w 0x201a01ccdf9001f 0x4001405b9006 0x186241800480bf 0x141402680bf0036) (w 0x1e400b401b8002 0x141421d80690056 0x24146fb40178002 0x1f41d0402b809e)) (q (w 0x42828a5515da 0x6c00b80a2809f 0x40d340638002 0x31b43f54065800a) (w 0x1ae4118c250d3e 0x1e2c3c888c30169 0xe2036c7390ea6 0x12cc26d403980c6))) (q (q (w 0xe9441385010d7e 0x1d143a887470e7e 0x42a9806b0072 0x1940308df9002a) (w 0x24413403980c6 0x1d0c39f89d10cc2 0x3d448c80ef01ee 0x18c2a980010072)) (q (w 0x302004c061002a 0x243094039898e 0x260368061002a 0x1644d0842b01b9) (w 0x540028b2d1b06 0x134004804d00c2 0x24bc238400980c6 0x11401d84fb0216)))) (q (q (q (w 0x20cc24083d312a6 0x3340808079006a 0x213c00280010876 0xd603188230012) (w 0x32cc6fb82fd1bb5 0x184c068806b04fe 0x18c4278035002a 0x24e433b40358012)) (q (w 0x20c3c2878d1186 0x18c00080350f12 0xee44d8598806b 0x2d5408584770031) (w 0x421d810100f2 0x3d40074019800a 0x213c01a8019002a 0x2c9a02cc0630012))) (q (q (w 0xa43a888b5018a 0x16420e87430e9e 0x6400a89e9109e 0xa60318009006a) (w 0x9dc13e823b0dbd 0x1641b288b480b3 0x1d4c00085771336 0x8d413840598f16)) (q (w 0x12cc267868517d6 0xc1474b8a7509ba 0x1e5c45a814b0612 0x241407680f300b2) (w 0x1e243ca87851186 0xa439c87530f16 0x213c4f48019002a 0x13401a800900c6))))))) (q (q (q (q (q (q (w 0x6602f87e68013 0xa014c0f50055 0x12001c01501ea 0xd6004802b891e) (w 0x15dc0eb828d11a9 0x15c0028dbb0002 0x17e07f861280b3 0x1b7c3c88eb50f09)) (q (w 0x1642b6805f0f1a 0x12f400a807100ae 0x140008dbb1686 0xa202bc0350012) (w 0x540278031006a 0x5e02b8009002e 0x35ba014c47d0009 0x1a018c0050dce))) (q (q (w 0xc43a9878b0dce 0xa400a800513d2 0x1c5a00bc009002e 0xe343a5836317d2) (w 0x9f4002873f1d6e 0x1643a540318db6 0x19400a80711d6e 0x36ec5a184bd0db6)) (q (w 0x41d58747000a 0x1b9c01840358e7e 0xd43a88029002a 0xeac3a38009000a) (w 0x35a004c0170002 0x5e36d827d0056 0x28a004c04d0011 0x2400d800b0002)))) (q (q (q (w 0x168434f82728017 0x4c40d88c2504fe 0xf3200dc0090016 0x3d400d8a2513e2) (w 0x2c0988025029a 0xe4596400b8012 0x6e0048af5000a 0x174421584fb0b99)) (q (w 0x430880dd104e 0x153c36882910c0a 0x41d587470402 0x6c650841d004a) (w 0x2e0058009029a 0x13400580391401 0x260048af5000a 0x2cb46fd84c500cd))) (q (q (w 0x1400080110bb2 0x17640598b2c8017 0x4629c80050002 0xdc0008b1b0d35) (w 0x1402885c68037 0x2bc400a40318002 0x1fe201ac0df01ea 0x181445a800b01ea)) (q (w 0xe646f8061002a 0x142e280550e99 0x2324006404f8002 0x21e42ce81ab0e56) (w 0xb403080150022 0xb40bc8021009e 0x18400a8605009e 0x21e2006c0390042))))) (q (q (q (q (w 0x84027802d1a9e 0x3400d80150072 0x1aac01a800e801b 0x141c00085c701a6) (w 0x16c0308002801f 0x3400780010cae 0xc03081288007 0xe004800d1a1e)) (q (w 0x28ba006c939106d 0x3382007c4b706c6 0xc740e780fd0516 0x429c80d90042) (w 0x3c38e8007000a 0x1d4c00680110f2e 0x1e3c7859d0f16 0x7c3cb80c30f09))) (q (q (w 0x243c787890e3a 0x2c52006c7910002 0x1e5a008c0430992 0x1e4400680111466) (w 0x20c6fc80090f1e 0xc4011400d8002 0x1c2838df9001a 0x1e243c780830b3a)) (q (w 0xe00480010006 0x2252003c0090015 0x1c3a88a330906 0xc3a480050e96) (w 0x6c05b40078012 0x400e8e2b005e 0x743a8800f0e2e 0x240018743000e)))) (q (q (q (w 0x12400080d4800f 0x180c00487490e96 0x96c28b400b8e8e 0x1d1c301800b0b56) (w 0xc0178739000e 0x1262001c0090002 0x33421d827f0272 0x26ac6fb40078002)) (q (w 0x1f32005c27f071e 0x5407a800b120a 0xc01d88df000e 0x7443c440078012) (w 0x1e00380030f2a 0x2e47a88451bd9 0x15402e89690751 0x2384200400d8002))) (q (q (w 0x24146fb8972801f 0x1540068035002a 0x4004802d0522 0x172c04e83a88023) (w 0x421d800d07ce 0x24146a78398801b 0x3400a884d01ea 0x1c00180090022)) (q (w 0x37dc0238d9c801b 0x46482818f0fa2 0x23845eb8baf17dd 0x7143c2401b801e) (w 0x174552801b0dbe 0x19c401680a900aa 0x1e24003800101b6 0x1e3c2ce80030f2a)))))) (q (q (q (q (q (w 0x23d2003c009001a 0x2f6c01a400d85fa 0xdc62880268037 0x400880350276) (w 0x6c482401d8006 0x1c00e8893011a 0x22d200dc0010006 0x1e54335859d01b6)) (q (w 0x24000801b0f1e 0x33a003c0070006 0x6e06f8035007a 0x213c4828df705bd) (w 0x141c00080690522 0x259c21d801b0012 0x24283800100d2 0x23a00dc0070006))) (q (q (w 0x3d400c80f5109e 0x1c427801b002a 0x22dc62840198006 0x230c3c28a750082) (w 0x54003878d0f12 0x6600c80010106 0x247200dc5c302e5 0x22d407a802d001a)) (q (w 0x11400a80331a1e 0x2428380010032 0x1e0018007109e 0x2a9400781c50db5) (w 0x96c63f805500ba 0x1ce439f8bf70e96 0xb405482911bce 0xbc00486710e72)))) (q (q (q (w 0x107439c8b030002 0x2c0c01f400f8e9e 0x3c00cc0090e72 0x13400180070e86) (w 0x132400d887e8007 0x16cc01680bb006e 0xc004800115ea 0x32c2c58416800f)) (q (w 0x20b400480430992 0x3e0018af5006e 0x2407180071169 0xc0a680250c0a) (w 0x1c00785aa800f 0x38c0a680250c0a 0xe02680090006 0xb400084bd0025))) (q (q (w 0x600180090176 0x2fa4025861f1191 0x3d41c5800b1a8a 0xac0068029002a) (w 0x19ac0018005024a 0x1d3a000c0090002 0x36ec36d802b1086 0x1400087391c56)) (q (w 0x42000c0030012 0xa4426801501ea 0xb2a003c0030056 0x1e2c3c786df0b3a) (w 0x36ec00480070ea6 0xa003c003000a 0x1c00b400b8052 0x1e00180051b76))))) (q (q (w 0x2222006c02b0005 0x3e45a859d0a36 0x3c00186e70009 0x340058015109a) (w 0x62000c0010012 0xc00380010056 0x407380028003 0x53009a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h95 h96 h97 h103 h108 h109 h114 h184
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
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
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4154,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u23 Z935 23),(R Z1982 u167 167),(R u63 Z3035 63)⟩,⟨(R u23 Z314 23),(R u23 Z1192 23),(R u108 Z2258 108),Z3325⟩,⟨Z542,Z1404,Z2512,Z3926⟩,⟨Z723,(R u32 Z1617 32),Z2789,Z4034⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z999 82),Z2056,(R u63 Z3128 63)⟩,⟨Z385,Z1265,(R u109 Z2320 109),Z3560⟩,⟨Z562,(R Z1446 u96 96),(R Z2620 u179 179),(R Z3949 u103 103)⟩,⟨Z778,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u23 Z2824 23) 63),Z4057⟩⟩,⟨⟨(R Z193 u66 66),Z1059,(R u109 Z2109 109),Z3223⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),(R u109 Z2361 109),Z3774⟩,⟨Z621,Z1478,Z2682,Z3970⟩,⟨(R u32 Z797 32),(R u98 Z1829 98),Z2947,Z4101⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1120 82),Z2190,(R u63 Z3244 63)⟩,⟨Z513,(R (R Z1366 u31 31) u155 155),(R u63 Z2399 63),Z3902⟩,⟨(R u109 Z663 109),(R u32 Z1515 32),Z2733,Z3995⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),Z2998,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4158,(R u65 Z26 65),(R u65 Z26 65)⟩,Z953,Z2013,Z3071⟩,⟨Z318,Z1224,(R u108 Z2265 108),Z3427⟩,⟨Z546,(R u32 Z1412 32),(R (R Z2538 u97 97) u114 114),Z3932⟩,⟨Z735,(R (R u32 (R Z1628 u31 31) 32) u160 160),Z2799,Z4041⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1010 82),(R Z2060 u103 103),(R Z3149 u45 45)⟩,⟨Z399,Z1274,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3632⟩,⟨(R u108 Z595 108),Z1455,(R (R Z2641 u119 119) u123 123),Z3955⟩,⟨(R u32 Z783 32),Z1780,Z2901,Z4062⟩⟩,⟨⟨(R u1 Z207 1),(R Z1072 u87 87),(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),(R u109 Z2365 109),Z3849⟩,⟨(R Z640 u45 45),(R u95 Z1487 95),Z2692,Z3976⟩,⟨Z808,(R u108 (R u98 Z1839 98) 108),(R (R Z2960 u123 123) u125 125),(R Z4108 u103 103)⟩⟩,⟨⟨Z276,(R u23 Z1135 23),(R Z2196 u171 171),(R u63 Z3267 63)⟩,⟨Z522,(R u95 Z1378 95),(R (R Z2456 u44 44) u176 176),Z3909⟩,⟨Z699,Z1533,(R (R Z2748 u119 119) u125 125),Z4005⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),Z3010,Z4136⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4162,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z966 u87 87),Z2021,(R (R Z3094 u44 44) u188 188)⟩,⟨Z331,Z1235,(R u108 Z2269 108),Z3489⟩,⟨Z551,Z1424,(R u34 (R u18 Z2560 18) 34),Z3937⟩,⟨(R (R Z750 u31 31) u143 143),(R u34 (R u1 Z1663 1) 34),(R u63 Z2808 63),Z4046⟩⟩,⟨⟨Z139,Z1023,(R Z2089 u45 45),Z3187⟩,⟨Z403,Z1283,Z2342,Z3665⟩,⟨(R u108 Z601 108),Z1467,Z2647,Z3959⟩,⟨(R u32 Z787 32),(R (R Z1794 u97 97) u103 103),(R (R Z2910 u119 119) u128 128),Z4081⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1103 82),(R u98 Z2152 98),(R u63 Z3233 63)⟩,⟨(R u65 Z452 65),Z1337,Z2370,Z3868⟩,⟨Z650,(R u32 Z1501 32),(R Z2699 u114 114),Z3980⟩,⟨Z816,(R Z1877 u45 45),Z2965,(R Z4112 u103 103)⟩⟩,⟨⟨Z289,(R (R (R u23 Z1153 23) u31 31) u151 151),(R (R Z2222 u111 111) u123 123),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z529,(R Z1391 u123 123),(R (R Z2460 u44 44) u176 176),Z3915⟩,⟨Z703,Z1545,Z2753,Z4009⟩,⟨(R u82 Z903 82),(R u98 Z1944 98),(R Z3017 u114 114),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4166,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z981 18),Z2052,(R u108 Z3117 108)⟩,⟨(R (R Z352 u87 87) u103 103),Z1247,(R u108 Z2275 108),Z3498⟩,⟨Z557,Z1436,Z2614,Z3941⟩,⟨(R u95 Z764 95),(R u34 (R Z1729 u2 2) 34),(R u63 Z2817 63),Z4051⟩⟩,⟨⟨Z176,(R u23 Z1038 23),(R u109 Z2097 109),(R Z3201 u190 190)⟩,⟨(R u1 Z417 1),Z1288,(R u109 Z2356 109),Z3706⟩,⟨Z612,(R (R Z1473 u31 31) u157 157),Z2678,Z3964⟩,⟨(R u32 Z791 32),(R u34 Z1811 34),(R Z2934 u185 185),Z4093⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1113 82),(R u98 Z2160 98),(R u63 Z3238 63)⟩,⟨Z498,Z1356,Z2381,Z3896⟩,⟨(R u109 Z654 109),Z1510,(R Z2722 u181 181),Z3986⟩,⟨(R Z826 u96 96),(R (R Z1901 u97 97) u103 103),Z2992,Z4118⟩⟩,⟨⟨Z300,(R u32 (R u23 Z1184 23) 32),(R u108 Z2254 108),Z3317⟩,⟨Z533,(R u32 Z1399 32),(R (R Z2485 u111 111) u128 128),Z3919⟩,⟨Z719,(R u127 (R u95 Z1592 95) 127),Z2782,Z4013⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1955,(R u63 Z3025 63),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4155,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z941,(R Z1983 u167 167),(R u63 Z3036 63)⟩,⟨Z315,(R u32 Z1197 32),(R u108 Z2259 108),Z3327⟩,⟨Z543,(R u32 Z1406 32),Z2513,(R Z3928 u103 103)⟩,⟨Z724,(R u32 Z1620 32),Z2793,Z4036⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1000 82),Z2057,(R u63 Z3135 63)⟩,⟨Z386,Z1267,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3582⟩,⟨Z564,Z1447,Z2623,Z3950⟩,⟨(R u32 Z780 32),Z1746,(R u63 (R u23 Z2826 23) 63),Z4059⟩⟩,⟨⟨Z194,Z1069,(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z437 65),(R u82 Z1319 82),(R u109 Z2362 109),Z3799⟩,⟨Z624,Z1479,Z2683,Z3972⟩,⟨Z804,(R u108 (R u98 Z1836 98) 108),Z2948,(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1121 82),(R (R Z2191 u44 44) u171 171),(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨Z517,(R (R Z1367 u31 31) u155 155),(R u63 Z2401 63),Z3904⟩,⟨(R u109 Z664 109),(R u32 Z1516 32),Z2736,Z3996⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),Z3001,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4159,(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,Z2016,Z3075⟩,⟨(R u23 Z319 23),Z1227,(R u108 Z2266 108),Z3428⟩,⟨Z547,(R u32 Z1413 32),(R (R Z2539 u97 97) u114 114),Z3934⟩,⟨(R (R Z747 u31 31) u143 143),(R (R u32 (R Z1629 u31 31) 32) u160 160),(R Z2802 u114 114),Z4042⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1011 82),Z2064,Z3177⟩,⟨Z400,Z1277,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3637⟩,⟨(R u108 Z598 108),Z1456,(R (R Z2642 u119 119) u123 123),Z3956⟩,⟨Z784,Z1782,(R (R Z2906 u119 119) u128 128),Z4063⟩⟩,⟨⟨(R u1 Z211 1),Z1076,(R u108 (R u98 Z2145 98) 108),(R Z3228 u125 125)⟩,⟨(R u65 Z447 65),(R u82 Z1331 82),Z2367,Z3854⟩,⟨Z645,Z1490,Z2693,Z3977⟩,⟨Z810,(R u108 (R u98 Z1840 98) 108),(R (R Z2961 u123 123) u125 125),(R Z4109 u103 103)⟩⟩,⟨⟨Z277,(R u23 Z1136 23),(R u108 Z2198 108),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z524,(R u95 Z1379 95),(R (R Z2457 u44 44) u176 176),Z3912⟩,⟨Z700,Z1534,(R (R Z2750 u119 119) u125 125),Z4006⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1938 98),(R Z3013 u114 114),Z4137⟩⟩⟩,⟨⟨⟨⟨Z88,Z4163,Z88,Z88⟩,Z970,Z2028,(R (R Z3096 u44 44) u188 188)⟩,⟨(R (R Z349 u87 87) u103 103),Z1236,(R u108 Z2270 108),Z3493⟩,⟨Z554,Z1428,(R u34 (R u18 Z2561 18) 34),Z3938⟩,⟨(R u95 Z753 95),(R u34 (R u1 Z1666 1) 34),(R u63 Z2811 63),Z4047⟩⟩,⟨⟨Z172,(R u23 Z1025 23),(R u109 Z2091 109),Z3194⟩,⟨Z404,Z1285,Z2343,Z3670⟩,⟨(R u108 Z604 108),(R (R Z1469 u31 31) u157 157),Z2652,Z3960⟩,⟨Z788,(R (R Z1795 u97 97) u103 103),(R Z2911 u128 128),Z4085⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1107 82),(R u108 (R u98 Z2154 98) 108),(R u63 Z3234 63)⟩,⟨Z455,Z1341,Z2371,Z3869⟩,⟨(R u109 Z651 109),(R u32 Z1502 32),Z2700,Z3983⟩,⟨Z818,(R u109 Z1886 109),Z2966,(R Z4113 u103 103)⟩⟩,⟨⟨(R Z294 u66 66),(R (R (R u23 Z1154 23) u31 31) u151 151),(R u108 Z2250 108),(R u63 Z3272 63)⟩,⟨Z530,Z1394,(R u108 Z2472 108),Z3916⟩,⟨Z705,Z1546,Z2755,Z4010⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),(R u63 Z3019 63),Z4141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),Z2053,(R (R Z3119 u123 123) u128 128)⟩,⟨Z380,Z1248,(R u109 Z2307 109),Z3517⟩,⟨Z558,Z1440,(R Z2615 u179 179),Z3942⟩,⟨(R u95 Z767 95),(R u98 Z1735 98),(R u63 Z2820 63),(R Z4053 u103 103)⟩⟩,⟨⟨Z184,Z1048,(R u109 Z2102 109),Z3220⟩,⟨(R u1 Z421 1),(R u18 Z1290 18),(R u109 Z2357 109),Z3756⟩,⟨Z618,(R u95 Z1474 95),Z2679,Z3965⟩,⟨(R u32 Z793 32),(R u98 Z1826 98),(R Z2935 u185 185),Z4095⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1114 82),Z2170,(R u63 Z3239 63)⟩,⟨(R Z509 u66 66),Z1361,(R u63 Z2388 63),Z3897⟩,⟨(R u109 Z657 109),(R u32 Z1512 32),(R Z2724 u181 181),Z3989⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,Z2994,Z4119⟩⟩,⟨⟨(R u23 Z308 23),(R u32 (R u23 Z1187 23) 32),(R u108 Z2255 108),Z3318⟩,⟨Z534,(R u32 Z1400 32),Z2488,Z3921⟩,⟨Z720,(R u127 (R u95 Z1595 95) 127),Z2783,Z4014⟩,⟨Z917,Z1959,(R u63 Z3029 63),Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4156,(R u65 Z24 65),(R u65 Z24 65)⟩,Z951,(R Z1984 u167 167),(R u63 Z3037 63)⟩,⟨(R u23 Z316 23),(R u32 Z1200 32),(R u108 Z2261 108),Z3328⟩,⟨Z544,(R u32 Z1407 32),Z2525,Z3929⟩,⟨Z726,(R u32 Z1623 32),Z2794,(R Z4038 u103 103)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1007 82),(R Z2058 u103 103),(R u63 Z3137 63)⟩,⟨Z393,Z1268,(R (R u109 Z2324 109) u111 111),Z3602⟩,⟨Z565,Z1452,Z2624,Z3952⟩,⟨Z781,Z1751,Z2859,Z4060⟩⟩,⟨⟨(R u1 Z205 1),(R Z1070 u87 87),Z2117,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z441 65),(R u82 Z1323 82),(R u109 Z2363 109),Z3817⟩,⟨Z630,(R u95 Z1484 95),Z2690,Z3973⟩,⟨Z805,(R u98 Z1837 98),Z2958,(R Z4105 u103 103)⟩⟩,⟨⟨Z244,Z1126,(R (R Z2193 u44 44) u171 171),(R u63 Z3265 63)⟩,⟨Z518,(R u95 Z1368 95),(R u63 Z2402 63),(R Z3906 u103 103)⟩,⟨Z665,Z1525,Z2745,Z3999⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),Z3003,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4160,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z964 u87 87),Z2019,(R (R Z3092 u44 44) u188 188)⟩,⟨(R u23 Z320 23),(R (R Z1229 u87 87) u96 96),(R u108 Z2267 108),Z3445⟩,⟨Z548,Z1418,(R u34 (R u18 Z2551 18) 34),Z3935⟩,⟨(R (R Z748 u31 31) u143 143),(R (R u32 (R Z1630 u31 31) 32) u160 160),(R Z2804 u114 114),Z4044⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1012 82),Z2080,Z3183⟩,⟨Z401,Z1280,Z2329,Z3639⟩,⟨Z599,Z1457,(R (R Z2645 u119 119) u123 123),Z3957⟩,⟨(R u32 Z785 32),Z1792,(R (R Z2907 u119 119) u128 128),Z4064⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1081 18),(R u98 Z2148 98),(R Z3229 u128 128)⟩,⟨(R u65 Z449 65),(R u82 Z1332 82),Z2368,Z3855⟩,⟨Z646,(R Z1498 u125 125),(R Z2696 u114 114),Z3978⟩,⟨Z812,(R u98 Z1841 98),(R Z2963 u125 125),(R Z4110 u103 103)⟩⟩,⟨⟨Z287,(R u23 Z1139 23),(R u108 Z2200 108),(R u63 Z3269 63)⟩,⟨Z525,Z1381,(R (R Z2458 u44 44) u176 176),Z3913⟩,⟨Z701,Z1535,(R Z2751 u125 125),Z4007⟩,⟨(R u82 Z901 82),(R u98 Z1942 98),(R Z3015 u114 114),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4164,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),Z2031,(R u108 Z3111 108)⟩,⟨(R (R Z350 u87 87) u103 103),Z1239,(R u108 Z2271 108),Z3495⟩,⟨Z555,Z1429,Z2594,Z3939⟩,⟨(R u95 Z756 95),(R u34 (R u1 Z1668 1) 34),(R u63 Z2814 63),Z4048⟩⟩,⟨⟨Z174,(R u23 Z1026 23),Z2093,(R Z3199 u190 190)⟩,⟨Z405,Z1286,Z2344,Z3697⟩,⟨(R u108 Z607 108),(R (R Z1470 u31 31) u157 157),Z2670,Z3961⟩,⟨(R u32 Z789 32),Z1799,Z2912,Z4087⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1108 82),(R u108 (R u98 Z2157 98) 108),(R u63 Z3235 63)⟩,⟨Z486,Z1343,Z2374,Z3872⟩,⟨Z652,(R u32 Z1503 32),Z2720,Z3984⟩,⟨Z821,(R u109 Z1887 109),Z2969,Z4115⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R u23 Z1155 23) u31 31) u151 151),(R u108 Z2252 108),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z531,(R u32 Z1395 32),Z2476,Z3917⟩,⟨Z706,(R Z1547 u96 96),Z2779,Z4011⟩,⟨(R u82 Z907 82),(R u98 Z1949 98),(R u63 Z3023 63),Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z997 82),Z2054,(R u63 Z3125 63)⟩,⟨Z382,Z1259,(R u109 Z2309 109),Z3524⟩,⟨Z559,(R Z1441 u96 96),(R Z2616 u179 179),Z3944⟩,⟨(R Z772 u111 111),(R u98 Z1736 98),(R u63 (R u23 Z2821 23) 63),Z4054⟩⟩,⟨⟨Z185,Z1057,(R u109 Z2103 109),Z3221⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),(R u109 Z2358 109),Z3765⟩,⟨Z619,(R u95 Z1475 95),Z2680,Z3967⟩,⟨(R u32 Z794 32),(R u108 (R u98 Z1827 98) 108),(R Z2938 u185 185),Z4097⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1115 82),Z2183,(R u63 Z3241 63)⟩,⟨(R Z510 u66 66),(R (R Z1363 u31 31) u155 155),(R u63 Z2390 63),Z3899⟩,⟨(R u109 Z659 109),(R u32 Z1513 32),(R Z2726 u181 181),(R Z3993 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),Z2995,Z4120⟩⟩,⟨⟨Z309,(R u32 (R u23 Z1190 23) 32),(R u108 Z2256 108),Z3321⟩,⟨Z539,(R u32 Z1401 32),Z2499,Z3923⟩,⟨Z721,(R u127 (R u95 Z1598 95) 127),Z2787,Z4015⟩,⟨(R u23 Z922 23),Z1965,(R u63 Z3030 63),Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4157,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z2011,Z3042⟩,⟨(R u23 Z317 23),(R u32 Z1202 32),(R u108 Z2262 108),Z3422⟩,⟨Z545,(R u32 Z1411 32),(R (R Z2537 u97 97) u114 114),Z3931⟩,⟨Z729,(R (R u32 (R Z1627 u31 31) 32) u160 160),Z2795,Z4039⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1009 82),(R Z2059 u103 103),(R u63 Z3139 63)⟩,⟨Z395,Z1273,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3613⟩,⟨Z593,Z1454,Z2636,Z3953⟩,⟨Z782,Z1763,Z2869,Z4061⟩⟩,⟨⟨(R u1 Z206 1),(R Z1071 u87 87),(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),(R u109 Z2364 109),Z3823⟩,⟨Z632,(R u95 Z1485 95),Z2691,Z3975⟩,⟨Z807,(R u98 Z1838 98),(R (R Z2959 u123 123) u125 125),(R Z4106 u103 103)⟩⟩,⟨⟨Z275,(R u23 Z1130 23),(R (R Z2195 u44 44) u171 171),(R u63 Z3266 63)⟩,⟨Z519,(R u95 Z1372 95),Z2435,Z3907⟩,⟨Z671,Z1532,(R (R Z2747 u119 119) u125 125),Z4000⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),Z3004,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z965 u87 87),Z2020,(R Z3093 u188 188)⟩,⟨Z328,(R (R Z1230 u87 87) u96 96),(R u108 Z2268 108),Z3488⟩,⟨Z550,Z1423,(R u34 (R u18 Z2557 18) 34),Z3936⟩,⟨(R (R Z749 u31 31) u143 143),(R (R u32 (R Z1631 u31 31) 32) u160 160),(R Z2805 u114 114),Z4045⟩⟩,⟨⟨(R u65 Z130 65),Z1021,(R Z2086 u45 45),Z3184⟩,⟨Z402,Z1282,Z2341,Z3641⟩,⟨(R u108 Z600 108),Z1464,(R (R Z2646 u119 119) u123 123),Z3958⟩,⟨Z786,(R (R Z1793 u97 97) u103 103),(R (R Z2909 u119 119) u128 128),(R Z4079 u103 103)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1087 18),(R u98 Z2151 98),(R u63 Z3232 63)⟩,⟨(R u65 Z450 65),(R u82 Z1334 82),Z2369,Z3866⟩,⟨(R u109 Z648 109),Z1500,(R Z2697 u114 114),Z3979⟩,⟨Z814,Z1852,(R (R Z2964 u123 123) u125 125),(R Z4111 u103 103)⟩⟩,⟨⟨Z288,(R (R (R u23 Z1151 23) u31 31) u151 151),(R u108 Z2205 108),(R u63 Z3270 63)⟩,⟨Z528,(R u95 Z1384 95),(R Z2459 u176 176),Z3914⟩,⟨Z702,Z1536,(R (R Z2752 u119 119) u125 125),Z4008⟩,⟨(R u82 Z902 82),(R u98 Z1943 98),(R Z3016 u114 114),Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4165,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z974 18),Z2051,(R u108 Z3113 108)⟩,⟨(R (R Z351 u87 87) u103 103),Z1242,(R u108 Z2273 108),Z3496⟩,⟨Z556,Z1430,Z2613,Z3940⟩,⟨(R u95 Z762 95),(R u34 (R u1 Z1669 1) 34),(R u63 (R u23 Z2815 23) 63),Z4049⟩⟩,⟨⟨Z175,(R u23 Z1037 23),(R u109 Z2096 109),(R Z3200 u190 190)⟩,⟨Z406,Z1287,Z2345,Z3703⟩,⟨(R u108 Z611 108),(R (R Z1471 u31 31) u157 157),Z2673,Z3962⟩,⟨Z790,(R u34 Z1800 34),(R Z2933 u185 185),Z4091⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1109 82),(R u108 (R u98 Z2158 98) 108),(R u63 Z3237 63)⟩,⟨Z497,Z1350,Z2375,Z3895⟩,⟨(R u109 Z653 109),(R u32 Z1504 32),(R Z2721 u181 181),Z3985⟩,⟨(R Z824 u96 96),(R u109 Z1898 109),Z2991,Z4116⟩⟩,⟨⟨(R Z298 u66 66),Z1182,(R u108 Z2253 108),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z532,Z1398,(R u108 Z2479 108),Z3918⟩,⟨Z718,(R Z1548 u96 96),Z2781,Z4012⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),(R u63 Z3024 63),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z998 82),Z2055,(R u63 Z3126 63)⟩,⟨Z383,Z1260,(R u109 Z2311 109),Z3553⟩,⟨Z560,(R Z1442 u96 96),(R Z2619 u179 179),Z3945⟩,⟨Z777,(R u98 Z1739 98),(R u63 Z2823 63),Z4056⟩⟩,⟨⟨(R Z191 u66 66),Z1058,Z2106,Z3222⟩,⟨(R u1 Z424 1),(R u18 Z1306 18),(R u109 Z2359 109),Z3773⟩,⟨Z620,(R u95 Z1476 95),Z2681,(R Z3969 u103 103)⟩,⟨(R u32 Z796 32),(R u98 Z1828 98),Z2946,Z4099⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1119 82),Z2185,(R u63 Z3242 63)⟩,⟨Z512,(R (R Z1364 u31 31) u155 155),(R u63 Z2392 63),Z3901⟩,⟨(R u109 Z660 109),(R u32 Z1514 32),Z2732,(R Z3994 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),Z2997,Z4121⟩⟩,⟨⟨(R u23 Z310 23),(R u32 (R u23 Z1191 23) 32),(R u108 Z2257 108),Z3323⟩,⟨Z541,Z1403,Z2511,Z3924⟩,⟨Z722,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2788,Z4016⟩,⟨(R u23 Z934 23),(R Z1979 u167 167),(R u63 Z3031 63),Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
