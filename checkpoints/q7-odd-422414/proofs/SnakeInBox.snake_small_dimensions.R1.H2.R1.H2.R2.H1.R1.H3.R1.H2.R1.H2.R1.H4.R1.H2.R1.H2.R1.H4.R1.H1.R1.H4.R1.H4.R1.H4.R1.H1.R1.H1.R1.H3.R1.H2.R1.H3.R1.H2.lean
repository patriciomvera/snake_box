import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2575397 : Store4 := (node (node (node (node (node (lf 548871) (lf 3825639475) (lf 136903762043033) (lf 3277139)) (node (lf 5570256915) (lf 103366643761306) (lf 123709823844560) (lf 123154966773776)) (node (lf 10478164998020038606860) (lf 1876169) (lf 133605831098546) (lf 16241680498)) (node (lf 12416589993) (lf 62128917192721) (lf 3547567) (lf 1876035))) (node (node (lf 10134610055) (lf 3691405351) (lf 120960977617050) (lf 3162467)) (node (lf 12282175639) (lf 68723570745373) (lf 1908903) (lf 119856968712216)) (node (lf 1843353) (lf 5973352521) (lf 9298276040562678857908) (lf 917550)) (node (lf 3288702989) (lf 133605361377491) (lf 3162407) (lf 14362165334))) (node (node (lf 9597722763) (lf 35737953443865) (lf 105181121517887267174711324) (lf 3375473)) (node (lf 10330573028832560988168) (lf 7084401006900703232156) (lf 1630362445917470794) (lf 117658213859356)) (node (lf 1466531) (lf 6107521035) (lf 66527500640313) (lf 136351656640566)) (node (lf 1360113478899384334) (lf 14295916693) (lf 3359035) (lf 136354475212896))) (node (node (lf 774704907479523466) (lf 136902151184537) (lf 139103053652125) (lf 3416479)) (node (lf 120407060603027) (lf 811075) (lf 1657386792527724592) (lf 12886237248)) (node (lf 30239724199943) (lf 15906611405) (lf 139104664527037) (lf 13087801408)) (node (lf 97318323159184) (lf 66526963769431) (lf 3260741) (lf 16643981424)))) (node (node (node (lf 1335431) (lf 7852204085) (lf 136904298930329) (lf 3391835)) (node (lf 12013723795) (lf 35738222026797) (lf 827491) (lf 136349106503696)) (node (lf 14832607389) (lf 1026937276964864194) (lf 68727597867061) (lf 16912769148)) (node (lf 8560118009301034123400) (lf 123159329734800) (lf 3457297) (lf 917571))) (node (node (lf 13355901063) (lf 101717107859607) (lf 53332555817045) (lf 3178857)) (node (lf 118209782161559) (lf 106115557187741) (lf 15235342503) (lf 10201415704)) (node (lf 10537345169) (lf 7047028745) (lf 942167) (lf 102266795671606)) (node (lf 12684992683) (lf 8043744303020015894674) (lf 3162411) (lf 138552827412566))) (node (node (lf 11476787339) (lf 106115288719541) (lf 123709890977949) (lf 3506545)) (node (lf 1269787) (lf 1581121) (lf 1941613) (lf 10469851164)) (node (lf 1384611) (lf 119860459299010) (lf 136905574121688) (lf 13087752250)) (node (lf 26941189333009) (lf 16443482325) (lf 3522875) (lf 917605))) (node (node (lf 3154255887) (lf 9150449853405299277976) (lf 9298167940976811278492) (lf 3383707)) (node (lf 12550627475) (lf 1859779) (lf 7852679219) (lf 14362001443)) (node (lf 11342766215) (lf 5436432399) (lf 139104597278908) (lf 15369502784)) (node (lf 92487031301390908245950482) (lf 53332287332377) (lf 3211591) (lf 138555109113976)))) (node (node (node (lf 1597579) (lf 16443154611) (lf 1794139) (lf 3244381)) (node (lf 14161436819) (lf 68723570860085) (lf 1876195) (lf 10939990040)) (node (lf 1237135) (lf 14430052551) (lf 136905641320629) (lf 548910)) (node (lf 58827831894059) (lf 63228026200147) (lf 3391773) (lf 16643981379))) (node (node (lf 40133852274697) (lf 101167352037526) (lf 68725718605909) (lf 3359083)) (node (lf 12282159239) (lf 139100906021037) (lf 66528037642313) (lf 138548666662936)) (node (lf 15101075601) (lf 14564335817) (lf 2039929) (lf 117659958689846)) (node (lf 15906250925) (lf 5973385299) (lf 3408175) (lf 14630649946))) (node (node (lf 13624500363) (lf 106115288719513) (lf 121510733389981) (lf 3162487)) (node (lf 50031738724379) (lf 175926222979120) (lf 68726792478765) (lf 138548935098396)) (node (lf 1482921) (lf 7315497035) (lf 136904768684216) (lf 12483076154)) (node (lf 62125695688721) (lf 119311441748119) (lf 3408193) (lf 16644874360))) (node (node (lf 9731956871) (lf 1414163272303001626) (lf 53332555800657) (lf 9664053264)) (node (lf 14698373275) (lf 630857) (lf 134706483716307) (lf 15033720928)) (node (lf 3825541159) (lf 183623408467982) (lf 3162371) (lf 136352327729216)) (node (lf 133602810945683) (lf 123709622509781) (lf 3162443) (lf 133602810945683)))) (node (node (node (lf 4764803079) (lf 16443220149) (lf 1558295504352788506) (lf 3473761)) (node (lf 954862087250813074) (lf 35738221912093) (lf 1908963) (lf 105563317338136)) (node (lf 1581213) (lf 1646665) (lf 139104933028021) (lf 15033172014)) (node (lf 94569476931722) (lf 120410953392339) (lf 3227941) (lf 119861129461846))) (node (node (lf 1138699) (lf 66524816023607) (lf 53332555767837) (lf 3539307)) (node (lf 7896026202252887867526) (lf 139101174472877) (lf 16712016041) (lf 102265050841116)) (node (lf 417827) (lf 14564270217) (lf 8121032793) (lf 15369420854)) (node (lf 26941189349391) (lf 5973385237) (lf 3162419) (lf 15369764960))) (node (node (lf 9887797121271134789642) (lf 136901614297241) (lf 139103322218701) (lf 3187075)) (node (lf 10537361547) (lf 1597507) (lf 138554371768492) (lf 12215148598)) (node (lf 1876149) (lf 14832738507) (lf 1711436585663037532) (lf 133053390143546)) (node (lf 62125695639569) (lf 118761685827734) (lf 3547567) (lf 16241279082))) (node (node (lf 10035389090457605750792) (lf 103916399648923) (lf 193520556769360) (lf 9664225296)) (node (lf 1286173) (lf 1679555) (lf 134156727894226) (lf 1335402)) (node (lf 7046897705) (lf 6510223377) (lf 3326211) (lf 14630469699)) (node (lf 133603213598867) (lf 136904298930391) (lf 3457359) (lf 133603213598867))))) (node (node (node (node (lf 9518817198302440800262) (lf 7852171315) (lf 136904298930389) (lf 3293523)) (node (lf 5570453523) (lf 102816283967642) (lf 1859683) (lf 9664544784)) (node (lf 12684861595) (lf 1745101) (lf 2007157) (lf 16643981347)) (node (lf 15637815465) (lf 123709085556881) (lf 3383707) (lf 1876163))) (node (node (lf 11208351879) (lf 3691307031) (lf 120960977551514) (lf 3195235)) (node (lf 14429659287) (lf 95509714830349899516968988) (lf 15637995687) (lf 123155503644696)) (node (lf 1581201) (lf 7047094345) (lf 991347) (lf 16241279022)) (node (lf 7315267629) (lf 120410953375891) (lf 3211559) (lf 14362214486))) (node (node (lf 10403029131) (lf 66524816023593) (lf 123709890978005) (lf 3408241)) (node (lf 10268893333) (lf 9298023808194401697948) (lf 1630362445917470762) (lf 119857237147676)) (node (lf 1859747) (lf 7181262859) (lf 136905641238745) (lf 138550679928886)) (node (lf 1360112928808026126) (lf 14832836821) (lf 3391803) (lf 138553498501216))) (node (node (lf 918820095555379338) (lf 136901614182553) (lf 9298167940976811344076) (lf 3473789)) (node (lf 102814874558603) (lf 1630403) (lf 1657386792259289136) (lf 548899)) (node (lf 10846928731713944436742) (lf 14832738445) (lf 139104664395965) (lf 117660629778496)) (node (lf 105564995944592) (lf 53332287348761) (lf 3293509) (lf 16912449648)))) (node (node (node (lf 1597575) (lf 7852236853) (lf 136903761928345) (lf 3473755)) (node (lf 14161207443) (lf 35738222026781) (lf 860261) (lf 138548129792016)) (node (lf 8117414155484147122316) (lf 1630279) (lf 112434528969722038816768052) (lf 12214255662)) (node (lf 1400875) (lf 123159329702032) (lf 3490065) (lf 1597552))) (node (node (lf 13356032135) (lf 100617327796375) (lf 53332555817037) (lf 3211625)) (node (lf 12282159251) (lf 139101174472891) (lf 1630375) (lf 10201464856)) (node (lf 12953297041) (lf 14027399367) (lf 942135) (lf 105565330604086)) (node (lf 11611234445) (lf 8929188018558074372242) (lf 3244331) (lf 123159932829786))) (node (node (lf 13624270987) (lf 101717107974297) (lf 139103053766869) (lf 3539313)) (node (lf 32437539397651) (lf 1441187618913452080) (lf 68727060930667) (lf 10469900316)) (node (lf 1417379) (lf 112163810721930) (lf 136905574121656) (lf 117660227125306)) (node (lf 62125695688745) (lf 1761367) (lf 3277117) (lf 1876080))) (node (node (lf 3154239499) (lf 1531963) (lf 9298154428528259072156) (lf 83572547584016)) (node (lf 14698111123) (lf 598083) (lf 64329148424243) (lf 14362632278)) (node (lf 12282290311) (lf 183623811153990) (lf 139104060407996) (lf 12885770304)) (node (lf 102816619602099) (lf 66526963769417) (lf 3260743) (lf 102816619602099)))) (node (node (node (lf 1335443) (lf 12685090997) (lf 1558296054712647754) (lf 3318163)) (node (lf 7748434236364146507923) (lf 68723570860077) (lf 1908965) (lf 10200924184)) (node (lf 10335993998) (lf 118210990497927) (lf 139104664576213) (lf 1597486)) (node (lf 90067113590792198824411146) (lf 63228026216531) (lf 3522845) (lf 16644595832))) (node (node (lf 900803498022609030) (lf 100617260679318) (lf 68725718605901) (lf 3391851)) (node (lf 14429642887) (lf 139100906021021) (lf 66528037642281) (lf 10940022812)) (node (lf 1008911880117485712) (lf 15638077641) (lf 8121131113) (lf 119858981978166)) (node (lf 15906349229) (lf 7852433491) (lf 3457327) (lf 133055537627226))) (node (node (lf 7453250302387237781643) (lf 136902151184567) (lf 139103053766813) (lf 3252619)) (node (lf 50031738707987) (lf 12953559225) (lf 110016824868412175078228012) (lf 376867)) (node (lf 1876137) (lf 5436448781) (lf 2072701) (lf 15369453626)) (node (lf 62126769446957) (lf 119311441649815) (lf 3473729) (lf 16912449637))) (node (node (lf 79174434898054) (lf 1414163272302936090) (lf 1585320401323098192) (lf 100065222246416)) (node (lf 120409073868947) (lf 696393) (lf 134706483716275) (lf 1876003)) (node (lf 7046766631) (lf 1712209) (lf 3195139) (lf 138551351017536)) (node (lf 102816619585683) (lf 136903762043093) (lf 3195211) (lf 102816619585683)))) (node (node (node (lf 2617368583) (lf 1499191) (lf 121510733439179) (lf 3490145)) (node (lf 954862087519273109) (lf 68723839311917) (lf 15638225095) (lf 10201096216)) (node (lf 1843357) (lf 5973286983) (lf 9298276040563618513076) (lf 827438)) (node (lf 1417261) (lf 133605092925651) (lf 3260709) (lf 123159664394326))) (node (node (lf 1812062219) (lf 66524279136281) (lf 68725987057741) (lf 3244397)) (node (lf 1253401) (lf 139101174472861) (lf 1117020815994978472) (lf 105563585773596)) (node (lf 811043) (lf 1663051) (lf 8121032761) (lf 12214681654)) (node (lf 1360113478899417126) (lf 14564368595) (lf 3309875) (lf 15033253984))) (node (node (lf 95117487743115) (lf 136902151184565) (lf 123709890863261) (lf 3219847)) (node (lf 12550643867) (lf 581699) (lf 130307430383788) (lf 12482723875)) (node (lf 1026919682631073954) (lf 15906480331) (lf 1711436585663037500) (lf 136351925076026)) (node (lf 62126769446929) (lf 118211594469526) (lf 3178821) (lf 16643981418))) (node (node (lf 10035389090457605734408) (lf 102816351084699) (lf 1585320401323098192) (lf 13087408144)) (node (lf 51129237069837) (lf 1745091) (lf 134156727894194) (lf 917539)) (node (lf 11879653543) (lf 7583965201) (lf 3350935) (lf 14631329882)) (node (lf 6863008549520194945170) (lf 123709622509721) (lf 3490127) (lf 6863008549520194945170))))) (node (node (node (node (lf 1138823) (lf 4094107701) (lf 136903762026649) (lf 3342675)) (node (lf 12013707411) (lf 1548349) (lf 13060808269526108487714) (lf 9664593936)) (node (lf 14832345243) (lf 1876173) (lf 68727597867123) (lf 16644333688)) (node (lf 12416524425) (lf 123709085524113) (lf 3293453) (lf 868419))) (node (node (lf 13355835527) (lf 101717107957927) (lf 120410617757850) (lf 3309923)) (node (lf 100615582834823) (lf 106115557187765) (lf 1859783) (lf 10201374744)) (node (lf 1843345) (lf 7047159881) (lf 991319) (lf 16643981358)) (node (lf 7315365933) (lf 133605092909203) (lf 3309863) (lf 133055269191766))) (node (node (lf 11476770955) (lf 66524816023577) (lf 123709890977997) (lf 3457393)) (node (lf 14563877013) (lf 9298023808194401632412) (lf 1630362445917274154) (lf 123155772080156)) (node (lf 434217) (lf 99740291233316286277107722) (lf 136905641107641) (lf 105565599039546)) (node (lf 1450033) (lf 16443449557) (lf 3473723) (lf 868453))) (node (node (lf 1171471) (lf 7084382990303170461848) (lf 8265136760400524181660) (lf 3506557)) (node (lf 120407060603019) (lf 1663171) (lf 1990771) (lf 1335363)) (node (lf 100616656707719) (lf 15906480269) (lf 139104597410012) (lf 119859653066816)) (node (lf 105564995911824) (lf 66526426882073) (lf 3342661) (lf 136355683172466)))) (node (node (node (lf 1204363) (lf 12416622771) (lf 8265118743802991411352) (lf 3490139)) (node (lf 12013756563) (lf 68723839311931) (lf 893029) (lf 85772107743256)) (node (lf 1269911) (lf 5839069255) (lf 139104933028083) (lf 12482723886)) (node (lf 58827026571307) (lf 1728595) (lf 3522833) (lf 16241279043))) (node (node (lf 7305658333200028598407) (lf 101167352135846) (lf 68725987057755) (lf 3309929)) (node (lf 14429642899) (lf 139100906021045) (lf 127558517047462) (lf 133051108442136)) (node (lf 15100780689) (lf 14564270279) (lf 712759) (lf 12214362166)) (node (lf 15906218155) (lf 8929206032956583854226) (lf 3326251) (lf 15369715802))) (node (node (lf 11476885643) (lf 136901614297269) (lf 121510733455517) (lf 3277173)) (node (lf 50029725442067) (lf 175926223011896) (lf 62129722712141) (lf 133051376877596)) (node (lf 1482915) (lf 119860392116362) (lf 136905573990584) (lf 119859250413626)) (node (lf 35737416622097) (lf 5973401671) (lf 3350935) (lf 16241279077))) (node (node (lf 3154239495) (lf 33539064422427) (lf 9298167940976408625308) (lf 85771570872336)) (node (lf 12550627467) (lf 630851) (lf 7718330451) (lf 14631067738)) (node (lf 819747502366670982) (lf 183623811153934) (lf 1139544861982818492) (lf 12885819456)) (node (lf 133602945179827) (lf 53332287234073) (lf 3293511) (lf 133602945179827)))) (node (node (node (lf 1597587) (lf 16443187381) (lf 1558296054712647706) (lf 3375457)) (node (lf 15944596496403) (lf 68723570860061) (lf 1941733) (lf 100065759117336)) (node (lf 1286297) (lf 14430036103) (lf 139104664576181) (lf 14362001454)) (node (lf 90068884532266470469812234) (lf 63228026183699) (lf 3178789) (lf 16912449603))) (node (node (lf 900812294652502150) (lf 1515577) (lf 68725718605853) (lf 3457387)) (node (lf 14429905047) (lf 139101174472885) (lf 13282196222757233557544) (lf 10469359644)) (node (lf 319523) (lf 14027399305) (lf 8121131097) (lf 123157516910646)) (node (lf 15906218125) (lf 5704933397) (lf 3506479) (lf 136354072559706))) (node (node (lf 1155085) (lf 101717107875993) (lf 139103322218709) (lf 3277175)) (node (lf 50031738707979) (lf 12953526449) (lf 139104127393965) (lf 1335342)) (node (lf 1482925) (lf 7315628109) (lf 68727329366077) (lf 12483117114)) (node (lf 62125695672337) (lf 118761685926086) (lf 3506497) (lf 16913309820))) (node (node (lf 1187857) (lf 1414162721943142426) (lf 193520556802136) (lf 102264245534736)) (node (lf 120409073868939) (lf 11953940565911115726914) (lf 134706483585203) (lf 1876131)) (node (lf 3825606697) (lf 6510223437) (lf 3260675) (lf 14362001475)) (node (lf 133603213631667) (lf 119311441764505) (lf 3359055) (lf 133603213631667)))) (node (node (node (lf 4764852231) (lf 3825655859) (lf 121510733439131) (lf 3514795)) (node (lf 1237015) (lf 68723839311901) (lf 15638225063) (lf 13087473688)) (node (lf 1253521) (lf 7047028807) (lf 9150688575524852891828) (lf 1876014)) (node (lf 4094009387) (lf 118211795902611) (lf 3309861) (lf 14362124374))) (node (node (lf 2885804043) (lf 35737953542169) (lf 53332555702301) (lf 3342701)) (node (lf 48932092846089) (lf 139100905971869) (lf 59930565173291) (lf 10469531676)) (node (lf 1368227) (lf 6107537483) (lf 8120901689) (lf 12214730806)) (node (lf 11142049619144025096206) (lf 14832804051) (lf 3326259) (lf 15033303136))) (node (node (lf 95118293049483) (lf 136901614280857) (lf 139103322218653) (lf 3375485)) (node (lf 14698127515) (lf 614467) (lf 1657386792527921232) (lf 12483584058)) (node (lf 1368103) (lf 14832771277) (lf 1711436585662906428) (lf 138550948364346)) (node (lf 106114751766673) (lf 1777753) (lf 3195205) (lf 16912449642))) (node (node (lf 7674638247921714299016) (lf 103366643826858) (lf 15101305049) (lf 117657408552976)) (node (lf 51131384569869) (lf 1679561) (lf 134156727763122) (lf 1335408)) (node (lf 12416524455) (lf 62128917192781) (lf 3482023) (lf 15033172035)) (node (lf 8929043885775664726162) (lf 136903762043081) (lf 3539279) (lf 8929043885775664726162))))) (node (node (node (node (lf 1204359) (lf 3825639445) (lf 136904298930377) (lf 3359067)) (node (lf 10403111059) (lf 35738222026805) (lf 1089996469384528034) (lf 133050571571216)) (node (lf 12684861589) (lf 1876181) (lf 68727329415221) (lf 16912449571)) (node (lf 15637881001) (lf 114912656949392) (lf 3375377) (lf 1597546))) (node (node (lf 11208417415) (lf 101717107957911) (lf 1810525) (lf 3342691)) (node (lf 118207768879239) (lf 106115557187757) (lf 1859751) (lf 15369175064)) (node (lf 1843393) (lf 5973286921) (lf 991287) (lf 16912449582)) (node (lf 11879686315) (lf 133605361344659) (lf 3326247) (lf 136353804124246))) (node (node (lf 10403045515) (lf 94300641405253634983526424) (lf 139103322218715) (lf 3482023)) (node (lf 14564139161) (lf 9298023808193998979228) (lf 1630361895557480490) (lf 15369207836)) (node (lf 10773348927599370633250) (lf 120410282221707) (lf 136904835801273) (lf 12482797626)) (node (lf 35737416622125) (lf 14564368533) (lf 3506491) (lf 1876074))) (node (node (lf 1140973575) (lf 9150418326558640242840) (lf 9298167940976811344028) (lf 3539325)) (node (lf 120409073885339) (lf 1728707) (lf 7852679267) (lf 1597603)) (node (lf 12282306727) (lf 8707854109071898132620) (lf 139104597409980) (lf 123158187999296)) (node (lf 1466419) (lf 66526963769429) (lf 3162439) (lf 138554706460786)))) (node (node (node (lf 1335435) (lf 12685058227) (lf 9150593986187708924056) (lf 3539291)) (node (lf 14161240211) (lf 33539064504349) (lf 958565) (lf 10200834072)) (node (lf 1269903) (lf 12027664485213765386246) (lf 136905641320661) (lf 12885426222)) (node (lf 32438747488267) (lf 50033618231379) (lf 3522841) (lf 16241942642))) (node (node (lf 13745036271623) (lf 101167352135830) (lf 53332555816989) (lf 3342697)) (node (lf 118209782145171) (lf 103916399599773) (lf 1908841) (lf 136349643374616)) (node (lf 15101075613) (lf 15638012103) (lf 1684412238985347126) (lf 13087719478)) (node (lf 12685025453) (lf 1744981) (lf 3359023) (lf 14630600794))) (node (node (lf 13624369291) (lf 106115288719529) (lf 139103053766861) (lf 3342709)) (node (lf 32437539397643) (lf 175926223011888) (lf 62129722712109) (lf 136349911810076)) (node (lf 1417385) (lf 1679437) (lf 1121530463204868280) (lf 123157785346106)) (node (lf 62126769446959) (lf 5839151175) (lf 3375425) (lf 16242221170))) (node (node (lf 9731956875) (lf 1414163272303001642) (lf 1843297) (lf 10939924496)) (node (lf 14698111115) (lf 696387) (lf 7718330419) (lf 15033172003)) (node (lf 1384489) (lf 183623811121166) (lf 1139544861982818492) (lf 133053792796736)) (node (lf 133603213615283) (lf 66526963769369) (lf 3342663) (lf 133603213615283)))) (node (node (node (lf 873787397950750854) (lf 12685058197) (lf 1558296054712582170) (lf 3408225)) (node (lf 46731190542357) (lf 68723839311925) (lf 2007269) (lf 102264782405656)) (node (lf 1286289) (lf 963880284776317062) (lf 139104933028053) (lf 14630469678)) (node (lf 102815948431499) (lf 102158438002440724053245970) (lf 3195173) (lf 16913031292))) (node (node (lf 900812294652559497) (lf 35737953558553) (lf 68725987057749) (lf 3506539)) (node (lf 118209782145159) (lf 106115557073053) (lf 16712016073) (lf 100066027552796)) (node (lf 352291) (lf 15638143177) (lf 8121131065) (lf 12214640694)) (node (lf 8707709976289488486540) (lf 6241853525) (lf 3522863) (lf 138553095848026))) (node (node (lf 42333143965709) (lf 136901614297257) (lf 123709890928797) (lf 3342711)) (node (lf 10537361555) (lf 106115490054320) (lf 138554371768524) (lf 12214255651)) (node (lf 1876141) (lf 14027432139) (lf 68726792364093) (lf 12483166266)) (node (lf 62126769446953) (lf 118761685926038) (lf 3522881) (lf 917610))) (node (node (lf 10035389090457605750796) (lf 103916399648939) (lf 193520556802128) (lf 105562780467216)) (node (lf 8043618171440365453450) (lf 1646787) (lf 133605898215603) (lf 868387)) (node (lf 7046832169) (lf 7584096337) (lf 3293443) (lf 14362894422)) (node (lf 133602945163411) (lf 123709622509769) (lf 3408207) (lf 133602945163411)))) (node (node (node (lf 11208302727) (lf 3825655847) (lf 120960977617098) (lf 3539297)) (node (lf 10268893331) (lf 68723570810909) (lf 1908935) (lf 117657945423896)) (node (lf 1581209) (lf 4899528713) (lf 9298262528114529304756) (lf 868398)) (node (lf 4094042157) (lf 133605361361107) (lf 3326245) (lf 15369683030))) (node (node (lf 5033287691) (lf 66524816023605) (lf 68725987057693) (lf 3285391)) (node (lf 10330573028832560988180) (lf 139100905906333) (lf 59930564976683) (lf 13087506460)) (node (lf 1400995) (lf 7181393995) (lf 66528306077785) (lf 133053121708086)) (node (lf 1360113478899417102) (lf 16443416787) (lf 3211577) (lf 133055940280416))) (node (node (lf 112711552966797) (lf 136902151184553) (lf 139103053717661) (lf 3391869)) (node (lf 102814874558611) (lf 680003) (lf 1657386792527921200) (lf 12885426211)) (node (lf 30239724216359) (lf 15906513101) (lf 1711436585126035516) (lf 12885450816)) (node (lf 105564995944616) (lf 53332287348821) (lf 3227973) (lf 16241279088))) (node (node (lf 3422773267) (lf 103366643826842) (lf 15101272273) (lf 119856431841296)) (node (lf 10478164998020038606868) (lf 1745097) (lf 1099011914909499570) (lf 16241279011)) (node (lf 11342766217) (lf 62128917192777) (lf 3514795) (lf 15033983072)) (node (lf 8929061900174174208146) (lf 119311441666201) (lf 3162451) (lf 8929061900174174208146))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c623f5c3a107a9 0x134a3f6c68103a2 0x76c38747ef891a 0x73c33b47f183a2) (w 0xdaa3f8c7f10ce2 0xcc418447f386ee 0x1fde33485ce8feb 0x1f843de83ef0d55)) (q (w 0x175e2c085d68ff3 0x32413f47fb85a2 0x1ffe1ff83088ffb 0x1702400c6690b5d) (w 0x1fdc2d745c18cd2 0x200e11a822e8b5f 0x1902402c3a1083d 0x194c31d48078cd2))) (q (q (w 0x202e26985991013 0xbd426988090bbd 0x162e30e858a89a7 0x62c14048098c92) (w 0x203e4008640901b 0x1b2a408c1cf05a1 0x1b2a409c7b1085e 0xe0423c48158516)) (q (w 0x1c942928714902f 0x149429687409033 0x1e9c29387309037 0x59c39e481b9036) (w 0x207e0c881be903b 0xb4423c854109c5 0x15062e786150c82 0x20860a081f9002d)))) (q (q (q (w 0x7a42ca86590b71 0x2d408945b9828e 0x209614682ca9047 0xd2413c2150a41) (w 0x12ac1ec401f803e 0x20ae10681fa9053 0x20b60d481ad0acd 0x1542417c5c10b9d)) (q (w 0x143427e48318802 0x1dcc154875c9067 0xaec15987448553 0x198430b42a98552) (w 0x1bac00b48358cbe 0x160c32e48378eee 0x20ee30e861a9073 0x20fe23b883d8baa))) (q (q (w 0x191c2fc4841859e 0x17ee30e85fa8bf3 0x19842e848438b6a 0x39400b48458cbe) (w 0x19a4303484781c2 0x171a425c6151093 0x19842e1484d8afe 0x2136426860c909f)) (q (w 0x1d2436e88470e99 0x1dec3768016908f 0x39c06f80e30ddb 0x212432e4847908e) (w 0x1c243cb801690a3 0x1d84370801690a7 0x1bc43bf80168dc3 0x1d2436e80168de3))))) (q (q (q (q (w 0x116422a83088dbb 0x1ffe1fa87fe90ab 0x16ca42bc83d059d 0x174c0e085b38afa) (w 0x125c160856690b3 0x216e0ab8159092a 0x107a37ac6f5002d 0x9c242ec2e505ce)) (q (w 0x125c2b2485f83ce 0x14943f44861892a 0x160432548638f52 0x14b4395486589c6) (w 0x1b6400b48678ec6 0x16042db46d98e5e 0x1cc411c87a690d3 0x14b43a1486b8ec6))) (q (q (w 0x21be227830890db 0x1f02438c6610cbd 0x21ce39a87670472 0x21d63cd85250f81) (w 0x15fe2bf861b08ed 0x1bae3cf86eb02b5 0x159a43bc5db05e9 0x56a43cc495092e)) (q (w 0x1d6a384c7d50e12 0x167a43dc74b0a4a 0x17942bdc1470af6 0x1532103c2f5040e) (w 0x21f6204859f8a1a 0xa9c16b81a704f9 0x220624b84fa90ff 0xaac13f48838922)))) (q (q (q (w 0x221e0248282910b 0x704444c8010c29 0x22361d183d69117 0x223e09e81410465) (w 0x3c407680e90dd9 0xb8c17383da9123 0x1cac29387709127 0x1cd429387c0912b)) (q (w 0x22662968734912f 0x11ea405c80b028d 0x143427d447b906a 0x20e641c85f49137) (w 0x17d244ec859059d 0x228630a889f8cd2 0x1522304c6610c11 0xa2c36848a38a1a))) (q (q (w 0xa2c3ac48a5851a 0xa7439348a78d9a 0x1c4c00b48a98d6a 0x223c00b46d58daa) (w 0x125c27c488f9126 0x7ac13e48ab8922 0x125c2a548ad854a 0x15f432248af8926)) (q (w 0x1c541f087249163 0x1f0c21a87aa9167 0x19a431848b58d8a 0xa540c882728cd3) (w 0x53c0aa8266916f 0x22ee0e682d09173 0x18c245ec85905a1 0x22fe26184df100e)))))) (q (q (q (q (q (w 0xb32460c7f70c61 0x19a432e48c3908a 0x834109827e918b 0x23262e782cc918f) (w 0xb3a2b8c6590ae1 0x130a465c1bf0b5e 0x190a318c5830c62 0x3ac37848cd90e2)) (q (w 0x170c33085b0919f 0x8dc11c86ae8b87 0x20be417827291a3 0x234e3ad81910e49) (w 0x203246ac0f10841 0x16042e4480d850a 0x172621f85588b03 0x174a2fac8070be9))) (q (q (w 0x21ba2bec6450afa 0xf1428e46458896 0x21be0798420900f 0x131231ac6470c69) (w 0x198431948d78322 0x23661df83aa8c67 0xa1446dc4c90ad5 0x203e40781be91bb)) (q (w 0x109246fc3c90ad5 0x17fa470c2e505ce 0x17c22ffc5db0cb2 0xaac2b445f18cb2) (w 0x1c840e6868491c7 0x2392473c1cf11cb 0x132c2af48e58fe2 0x23ae0c5828291d3)))) (q (q (q (w 0x109211dc23b0ee1 0x132c27048ed8742 0x23c6222830891df 0xf6a479c2950d75) (w 0xc2247ac0270056 0xfdc18448f78786 0x101c18448f987e2 0x23f60f3823291f7)) (q (w 0x1d1247fc14f04d1 0x85428f49018322 0x23c210ac5490aa2 0x53c0f149038886) (w 0x140c2a441e383ca 0x12bc2a841e5895e 0x16da483c235120b 0x1a4400b45b790ca))) (q (q (w 0x19742af46918d3a 0x15c42ed45838b06 0xbc2b8c2f50006 0x30404b80950062) (w 0x8642904865817e 0x52400b45638ac6 0x152424b82148293 0x242e0fa82329213)) (q (w 0xa02486c1f50505 0xa142b5490f854e 0x244e1e285649223 0x24563cc80d10d81) (w 0x11d218bc32d062d 0xc0c234485790ae 0x1874324446788ce 0x245e1d083d688d3))))) (q (q (q (q (w 0x13e248cc00700e5 0x111c2b4491b8792 0x15240c3854c923b 0x10941ac8420923f) (w 0x248e0fa85009243 0xcf619e83410ae1 0x1592492c3f907ad 0x13c1a549278366)) (q (w 0xb32494c421083e 0x13d428e492b853a 0x4b41c3492d8422 0x24be18182ff0902) (w 0x181a498c0f104fd 0x11ca2c1c4130b06 0xddc499c36d1142 0x24de26584c0926b))) (q (q (w 0x105a47dc40311f5 0x212c23a4939885a 0x1fc4168493b882a 0x11a6234861a927b) (w 0x13ea0ebc1d709bd 0xddc270461b83ea 0x75e25981d6927f 0xdaa259c37708ed)) (q (w 0x13724a0c4791142 0xddc390494386ee 0x17962f282f4928b 0x24aa4a3c4350d69) (w 0xf5a4a4c61f0bae 0x11d24a5c3d50052 0xa5413849499292 0x253e2348472929b)))) (q (q (q (w 0x17d426e495189ba 0x25561bb87f312a7 0x12024abc2570aa1 0x212c23b495987f2) (w 0x257612c869292b7 0x176a4afc2810e19 0x176e17a86210cb2 0x8ba4b0c24f0459)) (q (w 0x257438549638116 0xddc239495d87c6 0x177e2ef82f492cb 0x197c330861712c9) (w 0x259629985588cbf 0x259e26e88cd0ab1 0x15924b4c21904fd 0x22a4387496b8a1a))) (q (q (w 0x13f24b6c11b024e 0x103a4b7c51103da 0x25c61ea83db0152 0x14822f1c5e305e9) (w 0x25ce27c85010422 0xdb44bac8a108ed 0x17fe2ff82f492ef 0x1092306c61d0c19)) (q (w 0x1fdc303461d81ea 0x1fde22585648c0f 0x1c9a4bcc4550ac9 0x25ee213842d0aca) (w 0x15924bec0c90829 0xc2c1b7497f90aa 0x260e11b82d09303 0x7a4c2c2530a99))))))) (q (q (q (q (q (q (w 0x5040ff401f82fe 0x5b609e816c82ff 0x14720ffc2e70751 0x125c28f43a9892e) (w 0x121e0a184868a3b 0xeb20fec14103f9 0x4fc0cc43ad85ce 0xeae17383aa8333)) (q (w 0x7ea28dc4970a35 0x125c41341fb8282 0x148624b85208a3f 0xd2a26dc49509b5) (w 0xb941a4434b85ca 0xd36172834c8693 0x135a25dc4930975 0x125426c44d7892a))) (q (q (w 0x209e0a0882a89b3 0x2362415c2c911c9 0x125c40348d985ce 0xc5e1718316900f) (w 0x158a472c4971259 0xb6c18745638792 0xd1616e8344861f 0x12d20cac1370329)) (q (w 0x123c28544b58916 0x7a609c81e88a17 0x64a1cbc2df072d 0x4d40b14193826e) (w 0x121609d848482c7 0x24ba09cc1390b71 0xb7419e45b988ae 0x15de2bb8002867b)))) (q (q (q (w 0xa2bcc5790005 0x15d400145738ae6 0x15d62ca81468007 0x51a2cac597028d) (w 0x166c0a345978b32 0x51e2ce81468b33 0xbd22cdc5dd05e9 0x195429742f58bc2)) (q (w 0x177632b852e8b3b 0x1642297c6510a5d 0x191c2c445918cc2 0x16362ec858c8b13) (w 0x164a2c7c5d90b1d 0x196431045938bb2 0x178632c85e68bb3 0x16a22d0c6590b41))) (q (q (w 0x196429745a98cb2 0x179e32d86228a5f 0x15ca2f9c65b0be5 0x196c2ca45738cb6) (w 0x166e32d859a8b2b 0x177a2cbc6530b2d 0x18fc2f545df8ca6 0xe31f80028bd7)) (q (w 0xbd22ccc63f0b31 0x184c2c242f58c7e 0x17b630985ec8b0b 0x15da301c6130c05) (w 0x184c2f145778c26 0x169e2e685a68bc7 0x16f22d6c5cd0b59 0x17342bc45bd8b9a))))) (q (q (q (q (w 0x4f609e80168af3 0x5a0a6c14d002d 0x4fc00b41438286 0x5060a08016827f) (w 0x5a0a5c14b002d 0x1c0400b45cd8dca 0x188637e80168c27 0x5a311c6b3002d)) (q (w 0x1be400b463f8e0a 0x5e33780168c8f 0x56a004c00902b5 0x4c0ad400f801e) (w 0x56e373815a8027 0x121624482e10909 0x121a244c7830de9 0xefc47244878922))) (q (q (w 0x158e24b85628ca3 0x17320a1c2e90285 0x1e0c0ad45cd85b2 0x184e3c7861282b7) (w 0x188a310c78b0c41 0x1e4c31f46238d7e 0x191e3c386468c7f 0x253200bc67b002d)) (q (w 0x89c413465381a2 0x3c00481408cab 0x196602681988caf 0xa0c13f81a90331) (w 0x1986006808f0cb7 0x1382337c26d0989 0xa3433dc2cf0afa 0x1b960ae82308d67)))) (q (q (q (w 0x246a373c3470845 0xefc28046f5877a 0x12642a446f989f6 0xf2c380c8190dfb) (w 0x1e0e25283d48e0b 0x1c1638288e58e2a 0xf0c1de83c90dea 0xfc447d88189237)) (q (w 0x1c1638e87130e0a 0x143c392852511c9 0x1c741848705078a 0x2d438547058e26) (w 0x149438a83d70a4e 0x13e41e2850f0e4a 0x1c4c38e83090e0a 0xe6c1df87008e0b))) (q (q (w 0x1c7418487050776 0x6cc26d47018e26 0x24b64bc88e58ad2 0x229426584350b05) (w 0x1c3435a87270e1e 0x1c842dc892d04a6 0x2064385854d03ea 0x1c5438f833f0a5a)) (q (w 0x1c5c38086f91236 0xe7c1cd83bb077e 0x1c741848705071a 0x231449b45b98e26) (w 0x1c1606d827e8e03 0x105a48dc29b0af5 0x10d4068855f10a2 0x2ac0a14851852a)))))) (q (q (q (q (q (w 0x22c4270492d8162 0x1fc4331837b125f 0x25b4092855f0ce2 0x251c4a6c553024e) (w 0x132c4a649478236 0x132c4a3494d884e 0x7fa4a3c71f0e42 0x2440ff496d8116)) (q (w 0x261e241850092f3 0x189a4c4c16b0461 0x6624c5c4850af2 0xdec33d498d8092) (w 0x19c43f8829d131f 0x264609381250e1e 0x13e24c9c8cd0ab5 0x1b524cac01303fe))) (q (q (w 0x265e00780130012 0x79c4ccc38d09f9 0x126425c89949337 0x143416982b50a96) (w 0x26761bd84e0932b 0x49433887f1131d 0xa1439089950e1e 0x25ac2b484c909aa)) (q (w 0xc0c38e88190a1a 0x251c39384590822 0x135432c49958b72 0x15ac4cfc27f04fa) (w 0x268e05a83d89343 0xdac293830b0e16 0x1fc416785cf113e 0x11fc14281270e1e)))) (q (q (q (w 0xd7c2b58721067e 0x116438f83730706 0x251c39389950e4a 0xe344c3447f8b72) (w 0x32420c498783ce 0x1941ed8113071a 0xdec1b5836d0616 0x2124293870b016a)) (q (w 0x1fc416885cf113e 0xcfc39081250ce2 0x1c7c093870f048a 0x12041fd86930e4a) (w 0x1c9c2dc845908fe 0x256223fc995128e 0x265423f896b06be 0x16e44a3872708b2))) (q (q (w 0x251e055822e88ff 0xcfc428499583ee 0x79c40149a58996 0x8b40b586d49007) (w 0x26a631984c0934f 0x1b524d5c2ab0ad5 0x43407583db062a 0xe84490841f068e)) (q (w 0x11fc38b84451032 0x39c38649ad8b72 0x24ac16686b5051a 0x26464c886b4935f) (w 0x1c7c39084cb0236 0xd5c20f49b18e4e 0x26ce22289590742 0xb040b5824d0461))))) (q (q (q (q (w 0x3bc078810d0daa 0xe9c093852d0e16 0x15a420f84230206 0x25ac286835b09aa) (w 0x26b44d987151362 0x16e423f8717088a 0x11fe1d283da8207 0xcf22dcc31507b5)) (q (w 0xc2c1b549ad872a 0x156441c836a936b 0x1c9241cc4cb067e 0x26e639189b78a46) (w 0x26a42fb49bb8206 0x132c19f85829353 0x26f624f83d48b07 0x1c524dfc5290e2a))) (q (q (w 0x26fc2a449c18a52 0xc241e483bd0786 0x40c39187130e3a 0x17e41b849bf9376) (w 0x27164e087229387 0x157432984eb0829 0x13742fa836a89d7 0x27261598568938f)) (q (w 0x13724e5c9b507a9 0x12024e6c5650992 0x13c36a49cf870e 0x252c20f8421010e) (w 0x3ac36a49d187ae 0x132c26e49d381de 0x1204092838693ab 0x1c741848403137e)))) (q (q (q (w 0x15924ddc9bb0e26 0x26fe28b88e591ca 0x275e19d80c90845 0x259a4ecc38d07ad) (w 0x34427549db8a06 0x15f427144eb886a 0x79427149dd85a2 0x278610c83a893bf)) (q (w 0x15aa4f1c02507b5 0xf5a4f0c56513c2 0xbcc1cb49e5816a 0x15e42f78605061e) (w 0x105c00e803b0102 0x265a4f3c7f30826 0x17fc1cb49978e3a 0x27a600e830e8bff))) (q (q (w 0x27ae1bb836d0fe6 0xec00e85790bdd 0x1fcc1b689eb072a 0x27b61bb8413082e) (w 0xc224f7c0a307ad 0x27ba4f8c45f08c2 0x1c7c19f8413071a 0x14e44a989ea93e7)) (q (w 0xfac264871f067e 0x175c2fe495387c2 0x14f44f582cd13eb 0xaec387871f067e) (w 0x1c844a9856b050a 0x1ad4238842707c2 0x10ac2cd85e9085e 0xfac1f387110e36)))))))) (q (q (q (q (q (q (q (w 0xdb44f4836a87cf 0xc2c1c683da87d7 0x27ac24289a888e3 0x166c2f185e90c4a) (w 0x27841e1891292a7 0x26a626585589227 0x104c185838d07a9 0x22c1d649e98fe6)) (q (w 0x27ca4f5c3d907aa 0x1a4c45983dd12b6 0x1c841bb872507de 0xe5c301862492b7) (w 0x104c2608081090a 0x197442486691272 0x279c49a46038ab2 0x227c424871f067e))) (q (q (w 0xddc23985250c2a 0x26dc39286d30e22 0x2044c5495b92b6 0x104c260803b003a) (w 0xdac4c5c36d082e 0x185444f88490cd2 0x1c824f3c33f08e6 0xbcc1f5495b92b6)) (q (w 0x15cc30085e9072e 0xec00e80810006 0xdac1b684170826 0x11cc30a889f1092) (w 0x10b41f387268007 0x13e2040c95b0e4a 0x13ea1f3c5130736 0x27ce0f686018a2a)))) (q (q (q (w 0x11e24fbc33f0e3d 0x27ee32489f99076 0x254c25889fd89ba 0x1c6c264871f067e) (w 0x10a421589b70e22 0x1c94292808112b6 0x1a4a258c72106ee 0xb343f882450252)) (q (w 0x1c3c30f85d7059e 0x15ac14282bb08f2 0x10b439384270e4a 0xddc258842f0d6a) (w 0x2064ad80810e42 0x11062ef86110881 0xdbc1b5803f0689 0x12c605b85b8807f))) (q (q (w 0x1c8c1d0842113a6 0x1c9429385230e16 0x20438b8819084e 0x18461d089d08bbf) (w 0xf524a9c57b0c5d 0x20d423a495b8622 0x20f423a49b78aba 0x259426e49d1859a)) (q (w 0x22c4438871f0996 0xddc23986190c2e 0x259639285df0e42 0xc0c19d89b512e1) (w 0x26d6494841f05fa 0xc444ffc0b507b5 0x185444f89b50c8a 0x1c9c390837708e6))))) (q (q (q (q (w 0x1c2c39183a112ca 0x1c4c40c85270a46 0x1c5c23787250e3a 0x245a2efc5df0102) (w 0x148c38587230152 0x22cc1f786930a4e 0x20438b85df07ba 0xac40cc40818e4a)) (q (w 0xaac14045df8506 0x259614588569167 0xf624dac2190a41 0x83c0fe4a01862a) (w 0xeaa501c2830502 0x8ba502c423011e 0x2443304a07811a 0xbfc18889ea8cc3))) (q (q (w 0x1c2c18889a29413 0x40c1fb87250a4e 0x20438c88191372 0x20661d0895a8103) (w 0x108a4d1c33b0845 0x3404789b98696 0x8b2505c9290756 0x15ec3274a0d83ea)) (q (w 0x11442268308941f 0x2846281854a889b 0x21da509c0b31401 0xf6201fc03f0be2) (w 0x17d427043138626 0x94c16b45f186da 0x1c3c3f886b290ef 0x157a359c119022e)))) (q (q (q (w 0x10fc14a8477106a 0x2856032836e906b 0x8cc118820d02fd 0x2866058816b142f) (w 0x280430c83dd08f1 0x12c1b686d50bf2 0x44c1d1833b00ca 0x286250dc4210846)) (q (w 0x286c07889d301d6 0x14ac38a870b016a 0x251438b87230a52 0x113435a4a1b8e32) (w 0x12d40c98319106a 0x130c31785ab0686 0x139c2bd8597126e 0x157c0bb819f0a0e))) (q (q (w 0x132c26e84e10ab2 0x1b4c38d871d0e26 0x186445886150cd2 0x109c23b861710e2) (w 0x20429889450e42 0xf62283c7270e3e 0x2d42d5c31107fa 0x14a429587150e16)) (q (w 0x286c28386450102 0x1c64391871d0e26 0x1944c045078e2e 0xc22317c11307b2) (w 0x28024c0c3fd07e6 0xf7c2394a1b816e 0x101418443df886e 0xf2410a440b8816)))))) (q (q (q (q (q (w 0xf0c1ae87f4943b 0xcec20d89ca8feb 0x2816502841e9397 0x12d250fc28d0599) (w 0x128c1184a218c5a 0x288e054855107b2 0x5b2512c28d059d 0x12b4013817d0452)) (q (w 0x127c1ec416d87b2 0x12bc2a189cc8453 0x1464126854a939b 0x28a60b68550944f) (w 0xab42b44a2b8622 0x2340fe4a2d8a32 0x141a517c27d0502 0x43450049b19362))) (q (q (w 0xd5c2118a0513a6 0x26c422384810606 0x282a1abc5070e2e 0xbfc199832b1452) (w 0x120424383571376 0x20438989b1088e 0x27021abc7170a0e 0x141c1ab89b187f2)) (q (w 0x8ca1abc7230102 0x2706057850783e6 0x22c42ac81e509b9 0x79630b88710c32) (w 0x1522518c24d0a99 0x95c4cb4a338a2e 0x255e25c8956946b 0x28de17f83031375)))) (q (q (q (w 0x15fa49ec93d0e1d 0x79423b457f86e6 0x1c841bb8a398996 0xd5c216871f0102) (w 0x265a51dc7190e4e 0x27aa15ec2bd057e 0x17426d42bf8a2e 0xe7418186d50216)) (q (w 0xf544f58a1b0782 0x130427684190192 0xc2c32088490cd2 0x1044264895509ba) (w 0x14a438a871f067e 0xddc391852b0e16 0x1ad415e856b0e42 0x12e42578427085e))) (q (q (w 0x227c42489ec873b 0x13744a886410636 0xf061bb833f12aa 0x1824209838d13c9) (w 0xebc4f549558bee 0xc6c1f585e90b36 0x27a4304861708e6 0x13344aa87f30616)) (q (w 0x1c841bb839d0782 0x14a429587150e16 0x1b4c388871b095e 0x1c7c19f87230822) (w 0x20451d871906ae 0xe7626a856a8637 0xaf44cb8a090612 0x1c2c28b851912ae))))) (q (q (q (q (w 0x14a429585490e2a 0x1c74213842f0d6a 0x1c4c1ab84110e46 0xc6c0408a3b0e32) (w 0xebe42489e88637 0xddc23b89550c2a 0x14ac38a870b0e42 0x1c7c19f87230a52)) (q (w 0xc6e18d871906ae 0x25641858373138d 0x14a438a894d13d6 0x85425787210996) (w 0xcfc20887230e3a 0x28dc04083570e3e 0x1fc21e0c7270636 0x227c32084e3024e))) (q (q (w 0xdcc1c1830b06d6 0x14a438a895913d6 0x12dc39089bb10aa 0x1c8c38e8713095e) (w 0xd5c38f833f0822 0x2041e0831b146e 0x1fc43fd85fc929b 0xdcc1c1872106d6)) (q (w 0x2154387830b12b2 0x2824129816d1376 0x14a429587150e16 0x1c744a68551046a) (w 0x1c4c24384110e46 0xc6c1ab871f067e 0x26b20b6c3c10102 0xe344ff431b8722)))) (q (q (q (w 0x21241b584130616 0xe462398615113e 0x1c2c2948715085a 0xf061ee87230a56) (w 0xf023fdc28d10ad 0xd5c0b6894513ee 0x14a41c887148783 0xe461bb852b0e16)) (q (w 0x10bc35a82bd0ad1 0x1c841c8894d884e 0xf741ab85430972 0x1c8c38c83c10e4e) (w 0x25024aac16d0102 0xaf40b384ad0616 0x12b41e98230857b 0x13542a2899702ce))) (q (q (w 0x1ad415e856b0ad2 0x26041ee8427085e 0xaf651387130e3a 0xf7415e83910e41) (w 0x14a438a852b0e16 0xd5c4aa8487128a 0x1c8c38c83c10e4e 0x27dc389808102da)) (q (w 0xa418b42bd86ae 0x5b44d882bc86af 0xf520b6c0810e46 0x144451842bd865e) (w 0xf06461855c8723 0xa461c4b70a91 0xe3698711128a 0x25561bb84cb12a1))))))) (q (q (q (q (q (q (w 0xa4d6c4af0e42 0x279a4d8c16d09ca 0x1c8421683770996 0x1b4c272871f07ba) (w 0x1c64393816d0e22 0xc25c894c9377 0xb3441e84788007 0xaec1bb870f13cb)) (q (w 0x15a435a8721050a 0x26c411a8427085e 0x13941e580030a96 0x14341ee871f067e) (w 0x104a001c16d0102 0x227c42487f3079e 0xf3e1bb84730c2a 0x26c625c8721129a))) (q (q (w 0xcfc1ee83cf0e41 0x26ec00187150e3e 0x6cc2b449e78e32 0x279c213897b13d3) (w 0x152c5138257132e 0x1c54296870b1362 0xf744dd850d0006 0xcfc38c808102da)) (q (w 0x227c1d740038e3e 0x132c26e8641075f 0x1c84216833f06ee 0x11da4bdc4af0e3e) (w 0xec420949bb88d2 0x11cc32e86031092 0xddc26581e50ab2 0x1c841e5842d067e)))) (q (q (q (w 0x1c9c4bd85490a06 0x2040b684e50e3e 0xec61d7861483cb 0x132c1e783cd138d) (w 0xcfc257872106ee 0x7d43fe43cf885a 0xa34424870d082e 0x11d41e08615050a)) (q (w 0x94c349870f07c6 0x1544281823504b2 0x10b4040816d0a92 0x1c54296870b079e) (w 0x1c7c19f872703ca 0xddc1d8847683cb 0x1c841e7c33f0763 0x25744d846038e3e))) (q (q (w 0x253430187150a5a 0x14342a4854d123e 0x5b419f800303ca 0xe38f87190102) (w 0x18ac28582f30969 0x7962cc85950c9a 0x157c0bb820b033e 0x22c443884e10ab2)) (q (w 0x255423986190c2e 0xbce27283770996 0x180e1b0835b083d 0x1b4c38d82f30e41) (w 0x2041ee871f0a62 0x113c4b5464d82da 0x180c32687270ffb 0x1c7438983a11302))))) (q (q (q (q (w 0xbca326c16d0102 0x1c6c39083dd0a62 0x1c7c393816d0da6 0x2542179c0810e32) (w 0x1c844b583770992 0x1c4c25783370c8a 0x257a4a6c3dd0e3a 0x20ac03e828b021e)) (q (w 0x1fd40da83390d6a 0x15a42b3864508a6 0xb4416681c5050a 0x20b423a861f0bae) (w 0x94c12b870f132e 0x2534513854b046a 0x14b438582f30a1a 0x1c74389864d0e2a))) (q (q (w 0xc38b87190102 0x10820dac3dd02da 0x107a179c3a101ba 0x13e424189370676) (w 0x176c24243398a86 0x132c4e38937061a 0x2960528988861b 0x108c07285db8daa)) (q (w 0xe9c206830d0676 0x190433483390776 0x12bc2a3833709ba 0x10dc27287110e36) (w 0x1c54296870b0876 0x109c21f86b505e6 0x5b40018717036a 0x132c38c83770102)))) (q (q (q (w 0xa344f243398e3e 0x94c0fa870f0e1a 0x5b42a584fd046a 0x176c206464d8102) (w 0x108417e80e501c2 0x151428787131252 0x14b438583dd0c9a 0x10fc35a82f30e2a)) (q (w 0xc38b81b5084e 0x1c641bb808102da 0xd0c0c940e18672 0xb3449b84c3051a) (w 0x185424285d70cd2 0x11e42d686250c3e 0xc640cd85e50bc6 0x95c206870f132e))) (q (q (w 0x8d4126825904a6 0xf7427287110e36 0x14b4385843b086e 0x10fc35a82f30e2a) (w 0xc38b81b5084e 0x1c641bb808102da 0x1c320c9c71f0996 0x108c028890d0d66)) (q (w 0x8b40b586d501ca 0xe9c0c9854b09ea 0x14b438580e10776 0x10fc35a82f30e2a) (w 0xc38b81b5084e 0x1c641bb808102da 0x1c8419c871f0996 0x180c4c040e18e4e)))))) (q (q (q (q (q (w 0x27ec4e641938742 0xbce1ee872106ee 0xbcc5138a350a95 0x64c38a852d0e16) (w 0x14344b585690366 0x1c4c0da842701c2 0x1c5c38c80810e3a 0x276a070c16d0006)) (q (w 0x126c39084f90996 0x1c9c38f84af128a 0x23b20dac3d5084e 0x197444f89cb13a6) (w 0x109c2a485030ab2 0xddc1d0894b0c22 0x6d439087270996 0x6d638f86110742))) (q (q (w 0x140c34982590a99 0x12bc4d6896707c6 0xbce39084cb06ee 0xc3419d8427083d) (w 0x1c4438d82f30876 0x1904334816d09ca 0x1374324883b07be 0x1c841bb84af0996)) (q (w 0xf8c23c430d8102 0xd0e12c86930673 0x8ba072c0e5134d 0x39408580990186) (w 0x140c27a855b050a 0x10fc35a805f0a9a 0xe441798997084e 0xe9c32188710972)))) (q (q (q (w 0x1c7425b839f0612 0x192441d83430e26 0xddc25784cb09ba 0x5b4040830d0e42) (w 0x30e0fa827e80bf 0x26bc142828d0e1a 0x1c3c30f85d7059a 0x20411a82530686)) (q (w 0x17c1bb855102da 0x6d438a852d0e16 0x1c7c393808102da 0xaf4322405f8e42) (w 0x1c7438986110742 0x19144f4896a81cb 0x1c2c1c884b7132e 0x247c07287150a5a))) (q (q (w 0x38402f850d0a92 0x1c7438980030e2e 0xe38c808102da 0x13f202fc37713a9) (w 0x1ff2070c51103de 0x13ea072c9810326 0x40a0c9c4f912f2 0x2040b68003096e)) (q (w 0xaf615382d6836b 0x262a179c5fd06dd 0x197444f88490cd2 0x132c19f88390ab2) (w 0x139436987110e3e 0x6d42a485030e4e 0xc0b68103080e 0xf02186c7170102))))) (q (q (q (q (w 0xf021a1c70f1152 0x1c3c0cd8595052e 0x18ac4ab8253132e 0x1c5429684b50e16) (w 0x22c427081771032 0x132c4b385590cc6 0x14c4369871b0e3e 0x144428187270632)) (q (w 0x6d42a882350a92 0x2040b68103080e 0xd0a186c003061a 0xdec338812d0262) (w 0x15242818727061a 0x101c0da8551046a 0x2040b680030206 0x4c6097893c825b))) (q (q (w 0x4c2096c12d0e41 0x24ba098c481070a 0xe1409785d30fe2 0x132c4c884810262) (w 0xccc2a882350e3e 0x109c390848106e6 0x40c2038727025a 0x4b6040800302da)) (q (w 0x101c096850d1185 0x2040b680030206 0x20614a84ea8007 0x153a096c9bf0611) (w 0x11a42704131846a 0x6d6226842282db 0x4e2186c2ff08c9 0x71426f42018402)))) (q (q (q (w 0xd0e2a582d7095e 0x142a1efc35911ed 0x2bc1eb44eb941e 0xe941eb45db874a) (w 0x184610781fa8c07 0xeb2312c3e108f1 0x95c2a546438776 0xc0c26d464d8972)) (q (w 0x1ace23484e28ce3 0x9ca35ac381102e 0x79c11646d3909a 0x1c3e20388548e1b) (w 0x18da389c5150ad1 0x97c2a845fb8bf6 0x1c6e0d885668e33 0x147238ec04100c1))) (q (q (w 0x1c862a5871f878a 0x5b61c0816d102d 0x11e2393c43f136d 0xddc27146b38d66) (w 0x10523fec8b10feb 0x20ec259481981a2 0x9c045813c9073 0x22a60598112909b)) (q (w 0x81a3fdc42d0ff5 0x5d40d083530772 0x11e2080c10101fe 0x17f430f836f079a) (w 0x81e21f89488343 0xd4e14e843f10ad 0xdba1dcc2450e81 0x2892497c5cf113e))))))))) (q (q (q (q (q (q (q (q (w 0x1d0a41fc42d107e 0xa542af493d853a 0x252619f8416928b 0x27424a6c57d11dd) (w 0x15724a8c3ef048a 0x82614b82cd0412 0x255622d84570611 0x10924aec42f12c9)) (q (w 0x83c141495f81e2 0x3c36c49678502 0x1ada4bcc7390026 0x24f622d8459127a) (w 0x13e24bcc00912f1 0xa024bdc3c50776 0xeec0ff49898566 0x23c61e188f09317))) (q (q (w 0x25b20f8c1f109fd 0xcfc263496d8776 0x265e42584129323 0x3a436c49a788ea) (w 0x22841b649ad81da 0x25e639c8978935f 0x13ea4d8c1f904fd 0x15624dfc1ef0a22)) (q (w 0xa944bc453f8a7e 0x23413e49c7854e 0x7440df49cb8502 0x22de06888b6939b) (w 0x8dc43984010d45 0x274e322842090e7 0x23a24edc15d0381 0x152223dc38108f6)))) (q (q (q (w 0x21341ec49e5943a 0x21a40df49e787aa 0x16de2db81c093d3 0x203e4778191101d) (w 0x27b618483c30841 0xb1a4fbc82f059d 0x190c1ec49fb841e 0x283e044814093ff)) (q (w 0x140427c821103f5 0x28c61d08500943b 0xe8427c82110a01 0x28d40fd8500946b) (w 0x24844f64a358742 0x76c4a68a2493db 0x28de14582ce929b 0x233a439c8730e69))) (q (q (w 0x170c13748cf81de 0x1a7c05686908b87 0x28f618883089477 0x11924a7c94f11dd) (w 0x28fe2b4856706c2 0x19d213cc4fb04f2 0x264c26f4a4183a2 0x15442a684af0a06)) (q (w 0x290e45787d09327 0x6ea522c1cf1305 0xcbc1ec45af8b5e 0xa543654a47866e) (w 0x84c16982649493 0x27b2525c54d123e 0x224c1ed83d70622 0x293e20783d6949b))))) (q (q (q (q (w 0x108a528c1cd1449 0x20da529c0dd08a6 0x9fa52ac0b10156 0xef421145df8bbe) (w 0x2e230ec61d0756 0x44a05cc005001a 0x5743864a5794aa 0x21a42c081bb04de)) (q (w 0x8b40588a0e8e1b 0xe7c4e94a598462 0x5740dd4a5b8612 0x297e0db800e94bb) (w 0x336066809501fd 0x138a07fc50d0c35 0xddc4fe4a6186f6 0x298e1bd868093fb))) (q (q (w 0x26be1bb89af08f1 0x11d2532c29d0d89 0x14b43cc4a67887e 0xddc1b64a698e66) (w 0x3c004861294d7 0x2436e4a6d8f9e 0xa0a537c753001e 0x4c5374a7181e2)) (q (w 0x29ce076828094df 0xef41d64a75832e 0x17d41b64a77883a 0x1b822fac33f11de) (w 0x1da4004800f0026 0x13ec37c851e94f3 0x3a407686e08a3f 0x29f6109827c94f7)))) (q (q (q (w 0xd2a53fc3bd03fd 0xea2540c4251242 0x1cc08948df91be 0x2a1621384229507) (w 0x146a106c20d14f9 0x10bc368451b91be 0x26ec27148df885a 0x4cc1fc82689377)) (q (w 0x2a1e1bb847894fb 0x2a2636783ef0d19 0x2a2e3da83ef0d41 0x1212546c89f06d9) (w 0xdaa547c57b0c4e 0xcfc1b64a91867e 0x23d401589fe9527 0xc2c4e1860a952b))) (q (q (w 0x2d444749c38826 0x2a661bc8478952f 0x223a54dc35b11f1 0x2a7605a806f00e2) (w 0x2a0a54fc0f10501 0xeb45274a0f941e 0x1eda527c2fd0606 0x237e46f86c3087e)) (q (w 0x159a550c5050fb1 0xd8426d4aa38a1a 0x26662818998954b 0x2a9e17e82ff08d5) (w 0x15a245ac8df1169 0x5b2552c567154a 0xe141844aa987de 0xbf41c543858706)))))) (q (q (q (q (q (w 0xaac16b43898712 0x146415685668717 0x2ab6109854a9557 0x15ba557c25f0a95) (w 0x12ea556c519155a 0x61e2a38187066e 0x16ec0b1814503d1 0x6c03f85770b4a)) (q (w 0x6ec0df826f04e6 0xb2c2e788010b82 0xec13941458322 0x173c40085c1037e) (w 0x5160c882cb028a 0x15aa25dc1910985 0x12dc1844547884e 0xb0c0aa82c48b4b))) (q (q (w 0xb1612982bc8587 0x15422ddc2530459 0xf943514ab184a6 0xf8c3e043e587c2) (w 0x1a7a1f2c3e50d5e 0x5fa559c79b07de 0x2ad610884f50122 0x2ade17f8303070d)) (q (w 0x8564f282150902 0x2ace1f28ab30f4d 0x20da55cc33f0fb9 0xf8c3544abb911e) (w 0xf8c3df4abd8f76 0x2240bf4abf8d5a 0x2aea560c231045a 0x2d441180ed01d2)))) (q (q (q (w 0xf742a88ab29587 0x124c2068548958b 0x2b1e1808497060e 0x2b2621384211169) (w 0x16842cd800102c5 0x5cc25a86290c56 0xddc39e40018916 0x210614588408c57)) (q (w 0x1032478c3f711e1 0x121a565c2fd0606 0xb9c426448785d2 0x25b61e8896c909b) (w 0x295253bc08f14ed 0xb941ef4a55816a 0x1fde28987f687bf 0x21ca32bc0130cad))) (q (q (w 0x208c52b48738592 0x24a642e892894af 0x17fa4b9c8ab12e5 0x1c50c45ff85be) (w 0x29f60638a7c9433 0x27b2505c85d1415 0x56c32b49ed91c2 0x2b360d684da8caf)) (q (w 0x29ba567c8b90579 0x148427d4a6f8ea6 0x844f145218df2 0x2b4614e83c093c7) (w 0x11d245cc8b905ad 0xad416b4ad39076 0xde43454ad58492 0x2b6612482d695af))))) (q (q (q (q (w 0x8c256dc20f045d 0x21c44744add8042 0x132c2614adf8c2e 0x296c32286e695c3) (w 0xef44e74a5b8022 0x1e24e7c2ff0606 0x12d2017c02f00ce 0x129c27d406792a6)) (q (w 0x2b8e10c854a92a7 0x2b962a58211045d 0x2400780130c7d 0x2ac5034ae78fa2) (w 0x20dc52a8892940f 0x14a43cd4ae98016 0xefc1eb4aeb8f7e 0x2bbe043827e95db))) (q (q (w 0x22b432cc65904fd 0x8ba456c2a502aa 0x7d428f4af18152 0x2bd622d88f895e7) (w 0x12b257bc37b11dd 0x14143ea4af9895e 0x29b257dc7d10f9e 0x4c31f88530a0a)) (q (w 0x2bee57d8009001e 0x18e26b8063036d 0x50a26bc80900f1 0x1244004800f0026) (w 0x2bf60f586569013 0x147257fc0130279 0xdec3434b01877e 0x2c161d084f89607)))) (q (q (q (w 0x23ba583cadf0965 0x2bf2466c8e9119a 0x2c261418281055e 0x8ba585c1f504f9) (w 0x2c360fa8a0d004e 0x9c0b28afd045d 0x146e28d8566804f 0xf6c449832d11ed)) (q (w 0x12bc53048f787ae 0x2c4602181b6961f 0x2a9428d86710751 0x145c1e1854c8ce3) (w 0x2c5641d8a869627 0x154256ec02315b9 0x1472198c3330662 0x2332199c1f503d6))) (q (q (w 0x6c428d451d86f6 0x2bc1174b178ce2 0x8c40b38afc9633 0x26642ae4b1b845e) (w 0x1c845584999882a 0x2c7605b82308e43 0x2c7e2a5871f0aa1 0x2022590c25f0972)) (q (w 0x2abe2a58aaf04b6 0x2c8e12682571011 0x186a592c2ad04fd 0x144476496992d2) (w 0x132c3544b27809a 0x2cae132854c9653 0x28ee1e580b31475 0x15a2596c66109f9))))))) (q (q (q (q (q (q (w 0x243234927924e 0x2cbe3e38013001e 0x2cc60098009027d 0x94c12788090a41) (w 0x1a419f89329667 0x2cd6034881e9267 0x152a508c4af1421 0x10bc4994b378a1a)) (q (w 0x1ae43a7874d0cea 0xcfc3d549338eaa 0x2cee155827c9673 0x1cea59ec2ab0acd) (w 0x1bb259fc7290322 0x2d0631186f1085e 0x2d0e3f2852b0e81 0x2d0c29185270e7d))) (q (q (w 0x1efc29187c09687 0x2d1e549873a968b 0x1efa5a4c889037d 0x4c5364b4b8a46) (w 0x6fc421836c94db 0x2d3619d84c49087 0x19d423783791265 0x2d3e1d08a4c9267)) (q (w 0xcbe19783370fd5 0xf7c37a849b0fd5 0x2384476832f0612 0xcbe1d084211242) (w 0x12d25a8c1cf059d 0x12e438c4b5382e6 0x142c2de864e8e33 0x1e920f4c20303d2)))) (q (q (q (w 0x1522285c52b0a5a 0x297a2dec4970926 0x1db2327c0490082 0x1daa3f8c8e70fe2) (w 0x77a52fc7dd104a 0xbec4b94b558302 0x2c2a5abc2e905ce 0x13f25acc2a7032e)) (q (w 0x55447f4b5b83ea 0x1b4e369841691ff 0x176432084850c61 0x90c29d857509be) (w 0x175c16646318a46 0x246e14b891a96bb 0x23ba01ec03d0329 0xf40e04b5f86ee))) (q (q (w 0x170c0dd403d8376 0x14142848a8e8b87 0x14260bc80668a0b 0x6ec0df801b02c5) (w 0x137419284788037 0x22c45af437f86fe 0x14fc2394a8f8ba6 0x2a3e54782ce8a7f)) (q (w 0x16862ba85a10035 0x134a5afcafd0459 0x10b423b44d386aa 0x15e42f7830e96c3) (w 0x199429e8ad28bdf 0x2742332c55d0782 0x14d633285370a6a 0x19a413989d7098d))))) (q (q (q (q (w 0x46c48a46658b82 0x27460ed8a60922b 0x1be628086f903fd 0x266643886091331) (w 0x275e288825b0a99 0x151a5b0c38116c1 0x20ec27084770992 0x151e2e985d51162)) (q (w 0x17525b1caa31035 0x10bc40c4b659072 0x2da602a81b696cf 0x21aa5b5c4b9166d) (w 0x15a2435c23510fa 0xae4375487d8a1a 0x6ec110826e96db 0x170a5b7c8010b82))) (q (q (w 0x173c412821d043e 0x1e8a2e1c28d16de 0x6442e18825839e 0x1c54398874b0f42) (w 0x1e825b8c7630f52 0x7444664b738322 0x10fc3d087a306f2 0x46433e86c1052a)) (q (w 0x2dc438a874b0246 0x15725bac7a90f36 0x7444774b77885a 0x2dd40938b7096f3) (w 0x2dd641281ba96e3 0x20945b785cf0595 0x8745bdc7a10322 0x17142d98b7496fb)))) (q (q (q (w 0x2df43d0819104de 0x87c5bd4b758e62 0x1c54398874b16ea 0x2b4c31b4b758ec6) (w 0xf743d084bb15a7 0x12dc0c985490906 0x109c22f89f108a6 0x1434551887d0992)) (q (w 0x142c3cd87770f3e 0x206c14586c1050a 0x1cc43a5876316ea 0x2db25bacb710e2a) (w 0x12e45574b6d856a 0x11d25bdc2b916da 0x18dc2a4883b07ba 0x132418484bb096e))) (q (q (w 0x2a8c2138361077a 0x13f42418b7b0ad2 0x14343bb879f1136 0x13245514b7d8f42) (w 0x14342418b7b0976 0xc0c37a812c96f7 0x19142b44b7f85fe 0x7ec59b82b5096e)) (q (w 0x2dfc0488193104e 0x171431a8b7b09f2 0x1ddc3cf81e704de 0x2dc43d081910a1a) (w 0x2dd45be87150e96 0x1d2c38a8b710f36 0x2dfe398850b1036 0x7445c0c1230cf9)))))) (q (q (q (q (q (w 0x7ea5c1c7a30376 0x13e40aa8b858122 0xd845bd84db1136 0x1434551887d0f42) (w 0x2dfc14287150e96 0x2dee40d8b7516e2 0x2df628581e716f9 0x21a43d081911705)) (q (w 0x1cc42858b7b0c72 0x2e0e3a5871516ea 0xa8c06780cb0aed 0x32e0a385990b96) (w 0x32c14781190d81 0x9d45c1816102be 0x136c2c0819b16fa 0x1e841b086390322))) (q (q (w 0x142c551887d16f6 0x1ba43ce87751036 0x154c38a87310e96 0x2dd4164879b16e2) (w 0x1b02065cb7f050a 0xa14145887d08ba 0x8dc435869e819f 0x2dba0afc7630e62)) (q (w 0x1cc416585cf16e6 0x2dc43a580cf02be 0x1d8c40d80cb104a 0x46c360415f8e2a) (w 0x57c28541618516 0x23ec461415f8e62 0x2a8c43e84d510aa 0x96c12f8b6d0dd6)))) (q (q (q (w 0xa3e28687770f3e 0x116443e84b916d9 0xa3c2cf8b3711f6 0x32c5b887770f3e) (w 0x12b2065c15f1036 0x32c285415f890e 0x148c3d340cb8e62 0xbd42ce428f8f4a)) (q (w 0xa340e78a8e8547 0x20e04181e885eb 0x8020f4c19104dd 0x806139826f00fe) (w 0x1e6c38a82f50f41 0x136e3d1874b0f52 0x1d8a2bbc42d0965 0xcdc4f844db89b6))) (q (q (w 0x16662cf8b3710fa 0x8022e5c06906d9 0x5142e782430b82 0x210a435c191059e) (w 0x137a547c069067e 0x21ac0a284cf0a76 0xb3c2e985231162 0x109c25944cf839e)) (q (w 0x2db61ee8a8690d7 0xb4426f837f0a11 0x200441d85cf0c82 0x23f413a437f8b6a) (w 0x133c3d145098192 0x1ba43ce87750e2a 0x1e9c065821b0e96 0x1a7c094867c96df))))) (q (q (q (q (w 0xb4440f824500d2 0x15042a388010e96 0x1c543d181cf06ee 0x2dbc142828b0d82) (w 0x1e6c3d0874b0f4e 0x13341db85708253 0x12cc23c807f064a 0x9bc13984e309c2)) (q (w 0x1b42e088b11076 0x173c2e985d500d6 0x73c1bb82cf1196 0x1e743ba82850f46) (w 0x1d2c38a81910dd2 0x1ae3b1879b0f42 0xdfc2a0ca5d1581 0x15ac2b484c90a32))) (q (q (w 0x15021bfc1cf0a62 0x12dc30f8a2710d2 0xdfc21389f10966 0xa1c11a86c10b32) (w 0xb3c40882890516 0x1e8c0e783770a8e 0x4a438a819100d6 0x1ba43cf879d0f42)) (q (w 0x1e6c065874b0eee 0x8b2035c4db0ec6 0x2812094c20f0426 0x15ac28b84c9169a) (w 0x235a107c447123a 0x49433e437f867e 0x232c2a0c06909b7 0x1c540e78b73051a)))) (q (q (q (w 0x1d2c3d4806b0f46 0x245413945478ec6 0x58416785cf0b82 0x1d2c38a87a10322) (w 0x1c520b0c06b0ec6 0x5843b18571904a 0x13141b484e082c3 0x200433488b1103e)) (q (w 0x18c416885cf0ba6 0xa24143856b0992 0x1e840c884cf050a 0x1e743ba87150f46) (w 0x32c10d874b0dd2 0x151c0358161088e 0x1d8c2b887630f4e 0x33c319820e850f))) (q (q (w 0x207c46585b1050a 0x1c543d081910a82 0x151c03587630e96 0x1d8c2b8828702c2) (w 0x33e03481be80d7 0x14a43f24161839a 0x14943b8420f8a4a 0xda60718b08850f)) (q (w 0x9fc14181a9058d 0xde41bb8684899f 0xaf40d3890e8a83 0xcce1e48332857b) (w 0x1cf22a3c4b90a95 0x14b434a45718a5a 0xf0c19b840c8c63 0x1a5234fc54d0a96)))))))) (q (q (q (q (q (q (q (w 0x1a621dcc8d10772 0x2cc211dc8d10476 0x64a3cec15b001e 0x87c0e047a78a1a) (w 0x20962eb88691176 0x51a468c57d09bd 0xb3c121823f0532 0x1f3a11fc1cf1022)) (q (w 0x196413e42439156 0x235e3e78a6c8cb3 0x232a48ac0690d0d 0x19ca48ec1cd00d2) (w 0xb340e686890472 0x73c49f4239859e 0x281609e822c927f 0x1db252ec009001e))) (q (q (w 0x1a433b4a6d86ee 0x24fc23484b29663 0x12cc2348942969b 0x26ee1bb89ba96df) (w 0x2dc6345842d0cfd 0x2dce365829d0fc5 0x20f6259883d1021 0x2dd63da85270e65)) (q (w 0x2dee3f485270e85 0x1f9a5bec5270d9d 0x59c5604b7f8a46 0x2e1e29287da9707) (w 0x5745c4c2350461 0x1ada5c5c1c105a2 0x20445b94b7d96fa 0x2bf45924b8d859a)))) (q (q (q (w 0x148c3444b25801e 0x1b325c8c687171f 0xa743f44b93887e 0x195c52e4b958d9e) (w 0x28160a08a0494bb 0x7b612581ed15e1 0x27c20cac33f0329 0x181c209424b896e)) (q (w 0x21b643687a8972f 0x50a107c20f051d 0xc6c20a428f82d6 0x14b43d1431b882e) (w 0x7bc13f4b998e7a 0x24009862283df 0x98c2a34b9b801e 0x24009862084c7))) (q (q (w 0x10b43d74b9d801e 0x13245a64b9f8fba 0x14442a54ba1884e 0x2e96279854a9747) (w 0x1d8a5d3c42f0d75 0x17ec49b4ba98a4a 0x64406882729757 0x29be5378b2f1736)) (q (w 0x1e725d6c4650ad5 0xaac3384baf834e 0xa1415c8a6e8ce3 0xae415a880894df) (w 0x1d6c0c887da9763 0x55415a8aa49767 0x1d5c0c887d6976b 0x1a2c4078684976f))))) (q (q (q (q (w 0x203a5dcc6750d06 0x2eee3408a6300d2 0x29760ad801314b9 0x2ef60a8815503c1) (w 0x16d2520ca410ead 0x149c3ad49f993f2 0x11d25e0c729177f 0x1baa4f4c9e90c3e)) (q (w 0x5740c44bc38a5a 0x2f162fe836c8313 0x1f825e3c1670459 0x1bb25e4c73d0a4e) (w 0x1bb6009800f0012 0x1f825cec7cb1739 0x1eb43764bcb8a4a 0x2f361f7875a8ddb))) (q (q (w 0xde434483ef0cd5 0x19f25e7c47508ee 0x2cea5e8c6890a4a 0x1a45e84b3b8f3a) (w 0x1ac41f787e897a7 0x2f365e6869697ab 0x2b5a5ebc43f0d9d 0x2f6623c8475085a)) (q (w 0x2f6e3f1843f0d95 0x2f565e7842d17a9 0x2f7635883e30f51 0x2f625ebcbd70fd1) (w 0x148c46b4bd597aa 0x60c506872097b3 0x2f7e127815102f6 0x11d423b83770ff1)))) (q (q (q (w 0x11ec3ed47f988de 0x1b0223dc6890fc2 0x19fa5f0c6cf0a4a 0x7440e04be380d2) (w 0x2f963d8867f17c6 0xa025e5cbcb0f45 0x290c32b4be781b6 0x2fae32b889a97d3)) (q (w 0x21f449382b51762 0x2ec44bd4bed8a1a 0x1a7c19b887d081a 0x25ee2868b370b3e) (w 0x2e0a5f7c0211215 0x129c2804b8382a2 0x2e925f9c5bb17e3 0x127c3f54ba58932))) (q (q (w 0x12ac1ed4bf59562 0x12b25fcc23117ef 0x2fd42a1822b07a6 0xe845f98ba5160a) (w 0x2fc65f8822c97e7 0x2ac25fac1d1101d 0x8bc2dd896d0942 0x12841184bfb84a6)) (q (w 0x2ad44c2854b07a2 0x2ac25fdc25317f6 0x2a2c54c49bd937a 0x2a665e78bd516e2) (w 0x2cce12486571665 0x253a5eac3c509fd 0x1740854bfd83a2 0x59c4b0405d856e)))))) (q (q (q (q (q (w 0x94c2538af2856f 0x25860fa822f1216 0x2ffe05780b70285 0x1f9a573cbd915cd) (w 0x2b943904b939726 0x148c3ef4bd984a6 0x8cc0488a4c9803 0x285c119808d142e)) (q (w 0x1d740c887dc9807 0x301e1ad8422980b 0x22b2604c24f1705 0x128439048ad83d6) (w 0x12b2605c253115a 0x2aec18a8a01030e 0xa040f98225032e 0x30043f04c0d84fe))) (q (q (w 0x303e29187e09803 0x2b7e21f8adf08e9 0x304630a83791519 0x3c0ad800915fd) (w 0x13e45f9896c95ff 0x128424c897b0462 0x143459b859f0972 0x12941f3840e92f7)) (q (w 0xf9e1eb83db065a 0x103a38dc71b1549 0xcb61eb83db065a 0xb5a5f9c8290461) (w 0x2bb41d44c1382f6 0x5ec57e4807900e 0x21e41c5822f0462 0x94c4bd4aed8556)))) (q (q (q (w 0x4c09e85ba982b 0x305e0d881e08027 0x8665de821910ed 0x23ba550c4cb1541) (w 0x59c32b4c198702 0x2a457881ed0462 0x288e2008a2283db 0x64c173864517d9)) (q (w 0x1264202840109f2 0x167c28684b9096e 0x1ad2202c251166e 0x1c6c16b46b583a2) (w 0x7b45fc8ab50572 0x7b612880a915e2 0x22b45f8800f1099 0x7d41178a4310fe))) (q (q (w 0x1482426ca0d02ce 0x7d450688ad094e 0x2bc63638b9a90ff 0x2e4a5cdc3a117f5) (w 0x2aa25c9cbd70a46 0x28443934aa98996 0x1b2414a81d109c6 0x1d543ee87d70d06)) (q (w 0x28460348bf48e4f 0x150421f866d0d96 0x1c344778a4897af 0x72409c470d8322) (w 0x80c03f868509a2 0x9cc474855f091e 0xb5c142855d03d2 0x6445eb870d038a))))) (q (q (q (q (w 0x16042a084e50436 0x1d5c21f8bfc80ff 0x150403f86750d72 0x1f8c03489cc80ff) (w 0x1fc09cc68b180a 0x21a445888710e4e 0x11e430f86190c2e 0xf8c3d141c98a82)) (q (w 0x71427182038d56 0x21c42ae828505ae 0x11dc30c86171162 0x8c455a810d1592) (w 0x2b1425784a1045a 0x2736281846f17ba 0x15344e68b9b1379 0x4642a081c907ba))) (q (q (w 0x1a0c1c087268393 0xe0436547278fae 0x23a43d849bd8cda 0x292655e87a0939b) (w 0x10fc14a85330ab9 0x1a0c36487db0d6a 0x187c03f87550fae 0x185c43886191162)) (q (w 0x21a409c854108f2 0x1fe2a084790c3e 0xf7455980b517e5 0x11bc0e4807f0273) (w 0xf8c3a5407f8232 0x132c41a41c98d2e 0x1b2c0e8870c956b 0x2aa2386c66d0d92)))) (q (q (q (w 0x1d543ab875b03a2 0x1d74554c6970cea 0x1c8410c854a9593 0x19b435a86ca8e43) (w 0x23a427487de9737 0x21c4393855d03d2 0x186430b85811162 0x10fc14a84750c3e)) (q (w 0x1a2c35a87e289d3 0x19d435a87568e4f 0x13a65cd872709d2 0x153410c84a11581) (w 0x1c8425784e907ba 0x1c3210cc07f0232 0x2a842af44e9937a 0x13a414a855d08f6))) (q (q (w 0x186430b88b110e2 0x30045c984750c3e 0x2dfc3f4447b9552 0x11bc10c813908f6) (w 0x2de203fc07f0232 0x1a243f087db1162 0x11e443185250c32 0x28140b58a588273)) (q (w 0x1fe091807e8433 0x1fa23dc5290c25 0x150409c407f823e 0x1e82274c46f1566) (w 0x4e433e87a31422 0x2acc2a0886310f6 0x1fc129825108de 0x2f52386c0b50273))))))) (q (q (q (q (q (q (w 0x8cc1ed832d0952 0x223c0fb83a50bb6 0x94c128846f0272 0x1b22254c70d00fe) (w 0x1eda390c6c306fe 0x1c844a287dd06fe 0x185c43886150cd2 0x3bc4558b4e8e4f)) (q (w 0x22dc36349458742 0x3c38486ed165e 0x208c0268b10916f 0x132445b81570c9e) (w 0x2a6430f87270b02 0x4e45648945116a 0x93c129824908de 0xb5416982510232))) (q (q (w 0x12a6254870d00fe 0x12c40c384f70959 0x8cc09c8a1b062a 0x12a4058807f02d6) (w 0x12a61d089e28273 0x94c5ab814b1665 0x4e2244c489049e 0x2043da41398246)) (q (w 0x1d6c3f486cf0fca 0x5743e38c028103 0x187c43481c1103e 0x2e445e781d100d2) (w 0x2d45648c011726 0x94c09c8119041e 0x222a327c07f04a2 0xa54366470d80d2)))) (q (q (q (w 0x2dfc291855d0eb2 0x212443880810a66 0x185430b86b50b02 0x11d46008b910c3e) (w 0x2a62040c46f116a 0xe3440c88490c2a 0x2a245e68a8b07ae 0x193c45a808107ba)) (q (w 0x464237820f016a 0x1fc12882530272 0x1a4344407f8246 0x4e60518a3a8103) (w 0x2ba2128c493065d 0xf2c561432f8022 0x193e1268ae48a67 0x2c82393c08915dd))) (q (q (w 0x7ac4b448b782a2 0x26f61098ada92d3 0x273a033c48b00cd 0x4ec28249cf8776) (w 0x28460fc8b2c8a0b 0x6d2269c48d09a5 0x5419741b591c2 0x123e2478504865f)) (q (w 0x2132282c5290dd5 0x258251dc87f0a62 0x28ec169827f021a 0x302c5af4a3b83ea) (w 0x47c56382bd116e 0x2a86237807f1476 0x2bec57884cb0b91 0x2aa65978b9d0e12))))) (q (q (q (q (w 0x2a8403f8a3b041d 0x2c4055813e9543 0xef418189b89587 0x13a24dcca810756) (w 0x864118832f1816 0x3b4086811f0246 0x1fc51d8aa101d2 0x2a86129820e89d3)) (q (w 0x13a603f8a3b09d2 0x46448781671551 0x7ac30b88710462 0x7cc56e813d0092) (w 0xcbc05a8231045e 0x2a6251dc8230796 0x12c51d87f9150a 0xcbc4118add027a))) (q (q (w 0x8c408f81230796 0x28ee05a822f03e6 0x43c0788a950a65 0x7cc51d8a95816a) (w 0x302c05a8231045e 0x263251dc0b50462 0x2d41e58281181a 0x2aa62438a999046)) (q (w 0x8cc13d806315cd 0x3b40748a95149e 0x2d42378aa901e2 0x93c08f81230232) (w 0xb4c12982d50492 0x18e274807f1476 0x9264f1802513fd 0x13a405a896100c5)))) (q (q (q (w 0x6c4338406380fe 0xe2c15588ad0a36 0x10945d6407f80c6 0xbf452c8051159a) (w 0x236428b840d05ee 0x5ec0c1854b0aa2 0x9fc15e879d03e6 0x46415588791166)) (q (w 0x8620c1c38b023e 0x15ac589846505f2 0x3b40748aed0362 0x2ef40c1810d01e2) (w 0xaac237838b00fe 0x2a84091811900c6 0x60e32b8b3a80ff 0x19d2127cbbd162d))) (q (q (w 0x2e0a13dc75702da 0x12fc0de42d584a6 0x21a444f806906da 0x205c1c0861f0c2a) (w 0x1d543ab867504f6 0x245429487a0837b 0x21a40dd81c10322 0x9ee2a084790c3e)) (q (w 0x13a62a885170819 0x574091827b0379 0xae416b81c51582 0x22bc03f82d514ba) (w 0x6f6031820f04a6 0xe0434385290cf9 0x6ec400864109c6 0x2b142578a490322)))))) (q (q (q (q (q (w 0x7140de81c90406 0x57452e82b905ae 0x94c457846f1582 0x83c16a811f0246) (w 0x2b6203fc06300fe 0x1fc0dec2b5177a 0x1be203fc0630246 0x3c40748233094e)) (q (w 0xaac0fa827f021a 0x9ee0e8881e8393 0x1f6a16ac7a10f46 0xb5429287e104f6) (w 0x21a443d8bd317a2 0x48c2a084790c3e 0x2acc031807f0392 0x47c60a846f023e))) (q (q (w 0x1fe031807f08de 0x7261a285f30b45 0xd8454c8a7711ed 0x146c243856905ae) (w 0x6f405a8807049e 0x223a127c2ab10f2 0x9fc02680e902d6 0x93c0fa890b1616)) (q (w 0x93e09180b50556 0x9ee006808d141d 0x1c3440b42d582fe 0x5746008b9103a2) (w 0x2d450c82d50466 0x48c0de83cb065e 0xd16031807f049e 0xb5428dc8290465)))) (q (q (q (w 0x2d41a283dd1432 0x48c0de83cb065e 0xb56031807f049e 0x2f94207830114dd) (w 0x5740b38829147e 0x6f4117823109ea 0xd161f3839b0742 0xbf4390846511b5)) (q (w 0x20a45f2840f16ce 0x28fc328823302ba 0x2124334834505a6 0x187c30a88690b02) (w 0xe6c2a0893308f2 0x2d41f3838d0742 0x93c08f81230232 0x18c03f82d508de))) (q (q (w 0x212430a8bce868b 0xe845458b67085e 0x2a245e683d7071a 0x93c16a834507ba) (w 0x46403f80b500c6 0x1b2216ac11f0246 0x2a5415e434581a2 0x8c41178aed03e6)) (q (w 0x1c13d45a3816a 0xf2c19785a302fe 0x6f405a8253045e 0xb54129897b0246) (w 0x1fc031846f023e 0x1fe26587ba80c7 0x21d20bfcbbb0f75 0x2eea13dc063024e))))) (q (q (q (q (w 0x1eec09187bd0fda 0x94c42682d58e9e 0x30522d1c7c30a62 0x14a43df85a3080a) (w 0x94c45780630f36 0xb9c27c427b84f6 0x9ee093827a880b 0x6445db81d10d05)) (q (w 0x17ce06886d08b47 0x2fa4004800f0025 0x14c41528bdf02b6 0x4e0d78253115e) (w 0x203a0adc915103d 0xf843a741af86f6 0x9ec00146718e96 0x1d2e21684748e1b))) (q (q (w 0x49c407c7ed0f79 0xbec4b848298246 0x3444a4484d85c6 0x236e2648b6891b3) (w 0x2124138899b1031 0x18c5a5497b8b82 0x6ba4cdc003024e 0x2d6424441af83a2)) (q (w 0x2dc05785211012 0x258415b88ad10fe 0x5fc3a742b783ea 0x122621a899882ff) (w 0xc031812705a9 0xade386899b056e 0x18c15b81270f85 0x18c5a242b78006)))) (q (q (q (w 0x14864ad830885ab 0x1c9403181270f81 0xf744ec42b7856e 0x256e37a897290ff) (w 0x212e259884b1291 0x266e0688961885e 0x93e15b824f0e19 0x210a16ac2d50005)) (q (w 0xe84386c0691672 0x20a41f3868114c6 0x7b43de80b50246 0x1ee43a7819105aa) (w 0xc031827b0f76 0x7b609382b7049e 0x2132127c1f31631 0xcb213dc2f705ce))) (q (q (w 0x7dc05784fd078a 0x223215bc3a50bb6 0x2c542ea42d5815e 0x2a60548aba865b) (w 0x2d5c0a18af31409 0x8cc0488a16878b 0x20a61bb8a9087cf 0x213614082b11649)) (q (w 0x213642681971649 0x4ca2b6c4c90ad9 0x44c03780491312 0x62c14288ca911b) (w 0x4c4c28304fe 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,46),(4,1026919682631073927),(7,1026919682631073931),(9,76171513983568989845381297),(11,657604719695413264),(13,91284746309640615218200616),(15,109962371203209),(19,68915671629080378624761991),(23,10035389090458142646279),(30,747805852612901954708832616486),(31,55497419007053436558229601451265015874),(46,66498041301226114029617291),(47,13577366650333239771233),(49,106115153797167),(51,36271648728982117673140258),(53,117660630597718),(63,1008875043591921760),(64,1116971880478531599),(65,36272091640008665855344691),(82,101167351931015),(84,64986515001748312434982998),(92,963870386017198219),(97,1094478076094898330),(101,117660227911766),(102,85837127803408787347546131),(103,1360113478899417105),(112,1121529911972421813),(114,626472924476817990714052501698),(127,9335174031210079281335),(128,25942769225122153660684405521167855167062856146970),(129,133605763907630),(148,103916131229862),(150,76473745596115677668245698),(152,1121530463204868153),(156,118207634554904),(158,873790146729820294),(159,873792345753075846),(160,873796743799586950),(161,124804368777350),(162,155186539079191546771280519075977541050402),(163,14905419600110310195234),(164,873791246241448070),(165,873793445264703622),(166,873797843311214726),(173,747788929053632133517843759151),(175,133056477839526),(176,1360122824748253201),(177,1324087979945549830),(182,4169450602750334599185),(191,554653357963687748722053480495),(193,76472970675220451356410024),(195,15638143161),(196,8560118009301033877543),(201,9003105606939157643476),(202,90068331206513149497139210),(204,11544125578),(208,1945608371177127950),(215,37783101309035418944151566),(218,8412701696994047139994),(222,1139516820879220880),(228,10884056434532260864010),(235,13577348635934797078569),(241,12886352016),(242,2434178864865653355518960026845218),(244,11585037196439035723823),(246,16644579511),(247,1094478076094881946),(248,9003105606938620502163),(253,837769598330101906),(254,1089971177462849682),(255,981902380739747986),(256,52174511276858908223245567086349860904),(257,963853890657984601),(259,4612122915974116999197),(260,14020966716625669070901),(262,102816753819818),(263,16644980950),(266,623997044361371761363683836048),(268,873799495061749898),(276,128107601911958),(284,96723215973965195295293487),(285,1116998270905163831),(287,8194885798074592952549515871928349),(289,15369650290),(292,73148055835457595490033799),(293,76473745618638074992410781),(295,968376736571383955),(296,1094502817254269082),(305,136905573605529),(316,42041784876348427154792627861454028955),(317,1117015867320197303),(323,136352327458880),(327,1022417731935420554),(337,2434171432993476226266909538533430),(340,851266649557827642),(347,74962366942651357987012755),(350,869297544769151130),(351,626472924550668016853850972358),(353,1135012671898730652),(354,9187347846252058771629),(362,986407080079843475),(377,237499880882190),(378,37783101309056310873382959),(390,8265136760399987286172),(391,1468220762355195910),(393,972895730502123655),(395,119311374540934),(397,7017998479299053705291418459914246),(406,176479200354392),(407,13087727702),(408,136903225057464),(409,9298262516566905512115),(412,1585320400987488281),(414,247615514018863101733507317766),(417,911199133549191299056666550380),(418,702619822093459483),(420,14631403723),(421,13691871370),(422,14631395466),(425,4612122915974116933661),(427,119311374540951),(436,68915671624569631903293579),(447,13355929156955450859567),(450,8412728724089973784721),(452,15034097808),(453,1139516821147680944),(456,1121529912375042229),(459,12470512451469814947858),(462,1139531665762648237),(468,1117027414004367540),(469,1089988771796639890),(470,1089990970819895442),(471,1022603762376592208827599511626),(472,65289926868101760922902602),(476,1116992773347090489),(480,4612208486566060326968),(482,623996742166607659126263726214),(487,65289926868107258816594011),(495,1026942225639629000),(498,1117015863091470423),(499,8929174493463661822102),(501,12323893262000872570952),(514,134156727894211),(517,9187505488733100589209),(544,2515266406971510306941989988876316),(550,8412710713539151020189),(563,1135030266232520860),(564,3023201),(568,118207566995527),(573,1089951383434608727),(575,1094492920239800467),(578,23757471843),(579,1982691),(580,1032515441575152628214060523546),(583,4612231018310374096936),(596,1094495120403849351),(600,118211594346631),(601,193521630584924),(602,1621361843598065704),(605,13355929156955920621615),(615,76169411027718040785748122),(617,307042076882487431396084695084),(619,13614057440757258764296),(620,16913375404),(621,123709420126224),(628,5132066197918703486205770220372120),(629,2434178864865468816020628893401122),(642,963869287847886963),(643,842273746773524627),(644,94907429095762128271794218),(645,16242098231),(653,972895729294393494),(654,37783101309053561758679057),(655,9298276039463032791218),(656,68916741679864187696283842),(663,1751966233395904566),(665,968376736503939206),(666,4612231007314788229180),(671,7708187196958688130282974519984208),(672,9664471121),(675,136905573728425),(689,136355885326525),(694,1139544860908814445),(696,12214730839),(697,14499438098204019736582),(698,14315123789751604543522),(699,1585335795895246939),(700,15089733908562725388294),(701,15089887040847405711394),(702,3023169),(703,235859270705244),(704,3547451),(705,37783101309053563839332412),(706,3318029),(708,3481873),(709,3514641),(710,3547409),(711,3547417),(712,3416349),(713,3547421),(714,14499591230488700059682),(715,14647165183078376472610),(716,626472924476817976968210743453),(717,14499591248083033849922),(718,1801505829296980022),(719,1139547611231617208),(720,50180385215554181418736295569766285346),(721,6862837346205176291371),(722,9187528012779088347330),(723,3350823),(724,3186987),(725,136903627710614),(726,3350827),(727,1445681871819456550),(729,3481903),(731,34155991687194967395319822),(732,118211594076295),(733,1121502422369714342),(734,16711983320),(736,3383611),(737,37781330205429361757511722),(740,14020088509751603503133),(741,1504246260973297681),(742,80273610948675),(747,3547457),(748,3187043),(749,1094493471136735379),(750,1837534626315943990),(751,1139513522008572042),(752,3187015),(753,14942313105852063088706),(754,15052993570294320398402),(755,3219811),(757,3285319),(758,3318087),(759,212947450041573385342862573574),(760,4169450593403546238990),(761,9297861642867312123931),(762,37783101309053013345042446),(764,3481935),(765,2974031),(767,282280555275775397087943393298),(768,1139544311555596466),(769,1094493471136465043),(771,2842945),(772,3416411),(774,3514715),(776,851282596369686674),(777,1089951383434608754),(781,1099011914909311159),(782,599229175598864247485581377675),(784,80273610948720),(785,702641815480746012),(786,1585333595798167632),(789,100062068351030),(791,12323397936965328486480),(792,100065759387672),(793,3416427),(794,3481963),(799,1116972981198831736),(801,1089990971155439762),(802,9335079443522806939842),(803,80273610948714),(806,136905573720233),(807,1121523862846480534),(808,136355885244595),(809,11585118278274758623261),(810,837771247530205330),(811,1026919683100868776),(812,103366643826860),(813,102816283836554),(815,1715933586945441880),(816,14161502355),(818,1022604971449958754996294475818),(820,3383659),(823,109411771653769707727052827),(824,8265105217604838694970),(829,4169450593402942357552),(840,684627416971264024),(847,75264635291046463315312792),(857,4169432588351825379376),(858,4169432588351825109009),(873,27808651491857247890653210),(874,80273610948654),(876,819735405792378934),(878,837749804301860922),(880,864771402066083904),(882,101167351906343),(883,990912328303329419),(885,963869287847886934),(886,981883686357368922),(888,1008886590141939808),(890,133605831188693),(892,8966135553199758000274),(894,136905574080728),(896,14056981996249688064074),(898,103366643826845),(900,1135006073687965820),(902,4543799525417410410631884586696721),(903,76473745596118427588305090),(905,1139544311153000629),(908,136903694753961),(909,139104597016753),(910,774704907479539853),(911,1135041812513890484),(912,109415830158160997132918812),(915,103366643605651),(933,1585335794821455960),(961,124809067028690),(974,1026919682631098536),(979,76473745663672971553325268),(1013,1094495120471548102),(1014,1008885488952279089),(1015,13429788191944845393964),(1016,105562780344367),(1017,1504264404458881094),(1018,1657386792259428400),(1019,1139544312226996437),(1020,1585403418477600860),(1021,37782510941183410327478320),(1022,1914091971019546672),(1023,8412692696941886718105),(1024,3383599),(1025,100615380738099),(1026,1094495670428688586),(1027,9150688575523980214422),(1028,124806650757288),(1029,2515288693821595256373964144181282),(1030,102814672461867),(1031,123154966773809),(1032,1441214007528063023),(1033,981870488190722141),(1034,702623118883528763),(1035,1585329197751664657),(1036,12765561280206010277917),(1037,16644751542),(1038,92919940644918),(1039,11142315338119512449038),(1040,8965991420966902775942),(1041,118209782169742),(1042,130868618297737561342353422),(1043,837771247731761298),(1044,12322934006826255736902),(1045,9664208945),(1046,139104596893867),(1047,1445688469694529562),(1048,1121523864993988761),(1049,1139547611231568050),(1050,4612172460518827057181),(1051,963850593868234838),(1052,235852828254300),(1053,3514721),(1054,4169401060404111015983),(1055,37782510941179012280967216),(1056,29319845686888028321480733),(1057,2951812344557387202574),(1058,3121473),(1059,707150362641645626),(1060,3383643),(1061,4169446099150976016410),(1062,76472970648196653763477643),(1063,3416379),(1064,4612172457219889520669),(1065,1134987379708313724),(1066,9335079445721964413122),(1067,3579082729848245289008),(1068,1445681871819423758),(1069,1139536612692541596),(1070,14765744323),(1071,1414228693312036890),(1072,16980418780),(1073,138555109851260),(1074,3122240455364105195389349438561857214248787978),(1075,117660630564928),(1076,3547439),(1077,193528878473313),(1078,138552827887740),(1079,990912328639144083),(1080,3416445),(1081,67707852753721205614714937),(1082,136354475982944),(1083,1121502422705299632),(1084,16980418748),(1085,136353804664890),(1086,1139547611231649980),(1087,118207567044691),(1088,133606032556210),(1089,16309330098),(1090,1139516821147631770),(1091,842270997189091467),(1092,2892079),(1093,1589797059895279630),(1094,626465366808692820440123621515),(1095,7932924192900087103622),(1096,102814740168794),(1097,14430003350),(1098,136352328237120),(1099,136354475720800),(1100,123157516910679),(1101,1139547611231699122),(1102,2398346971951317434382),(1103,3383631),(1104,2892111),(1105,1139547611231748312),(1106,1134992872366907451),(1107,8929061886975671803965),(1108,118207835914375),(1109,16309330130),(1110,106115422937269),(1111,16711983288),(1112,3481969),(1113,1139516821147566234),(1114,1135030266030686301),(1115,1135044011536949417),(1116,74960522106096258035064984),(1117,1441187618644942865),(1118,2398328957552807952398),(1119,34156139382775536758947882),(1120,2974017),(1121,136905573990601),(1122,3121515),(1123,102816753819802),(1124,226503757889592),(1125,2398346971951317467150),(1126,37783101309053563100954672),(1127,1008926723457204320),(1128,1445717610041507888),(1129,1116994970223206443),(1130,120960977617083),(1131,1089970077414260850),(1132,12765628834750780629021),(1133,6936768500368373817357),(1134,139102985756733),(1135,1135026963334570077),(1136,14698438810),(1137,1139544860908855483),(1138,139104597278924),(1139,79169199677487),(1140,14020088508102268911676),(1141,102816283836459),(1142,1094495120404332698),(1143,13577366650333239574576),(1144,68917073748282960992985282),(1145,7084252354570109820987),(1146,118211594215559),(1147,8412710711340798935190),(1148,8412728726839155589314),(1149,9187505493132019597506),(1150,100616455241779),(1151,1116998273120706712),(1152,7084387452663326171179),(1153,8412728729038447247554),(1154,136903694680169),(1155,136903694032953),(1156,9298280542513307254996),(1157,1094477526070509718),(1158,1094477526070542490),(1159,869297544030929050),(1160,139104060407869),(1161,9335169527061367455961),(1162,1089950282311655439),(1163,1094495120471548054),(1164,80823769489546),(1165,123617277192009961460531234),(1166,292766964282376209),(1167,136905573990569),(1168,120410617782426),(1169,1094498968359362743),(1170,1121520016703504534),(1171,139104597278893),(1172,120960977617100),(1173,1441220604597829661),(1174,124806851911818),(1175,176476985540622),(1176,120409141239986),(1177,539798077935070602788583456815),(1178,4169401060405654667278),(1179,13356005721448725102666),(1180,12765709902292852490266),(1181,3579082731499056414746),(1182,68010231737541454230691894),(1183,13577312604388260847663),(1184,436897547735875654),(1185,1657386792527921249),(1186,1094495120403906699),(1187,101167352135827),(1188,1558304301117038618),(1189,118761685926023),(1190,37783101309046965024546833),(1191,309519165923789313520106602544),(1192,4464548965583463874585),(1193,134156727500967),(1194,8412728729037172129949),(1195,136903694672041),(1196,1121520017039089872),(1197,9298276039463033086162),(1198,29319808829428677921341469),(1199,120410617757883),(1200,4169446099150908399642),(1201,950360688727310483),(1202,29319845722916825340444701),(1203,102816485294234),(1204,8966135536155247419546),(1205,1139547611231781084),(1206,119861331779735),(1207,1121529911972389045),(1208,614085967264501865862003212471),(1209,9298276039463033012434),(1210,184174707966032),(1211,436899746759131150),(1212,819754099772031030),(1213,8377239354492949303023205873852442),(1214,1558330689396105298),(1215,76473561164708137047490754),(1216,9187505488733838868674),(1217,1441187618577842201),(1218,1121530462130938039),(1219,133597307232307),(1220,56523849801464234482458638),(1221,981904030141407378),(1222,11544125583),(1223,4169450585156269506577),(1224,1630361895557619754),(1225,616559428347343398083389521968),(1226,133603012305043),(1227,1589821252104241226),(1228,1032515441575152628765896966170),(1229,4169446099150908645405),(1230,1657386792527462417),(1231,9335119967121279770802),(1232,9335043405927614472370),(1233,120960977158219),(1234,4612194984015260246045),(1235,3579082731499056414794),(1236,14020088509751939129436),(1237,1139540462862344379),(1238,842273196279382070),(1239,508960090112999438),(1240,1094478076094660755),(1241,9187573047126564462797),(1242,1135043461982617789),(1243,4612208489316651565116),(1244,8929210537651897254026),(1245,508963939007823920),(1246,103916131229846),(1247,1121529913046163637),(1248,968376736504135827),(1249,7342218522535402225678),(1250,16242098222),(1251,7121294495598012334134),(1252,1139544860908806301),(1253,103366643761299),(1254,114855996206814692429742140),(1255,123709354041488),(1256,1657386792259166225),(1257,76472970792326687394119834),(1258,13577366650333239771216),(1259,1121529912375124149),(1261,1360178899908419598),(1262,4169432579004432842800),(1263,111230362855936439955882032),(1264,9335169527061367455956),(1265,118211594018951),(1266,76171514204269013838307544),(1267,7969961822627082592394),(1268,29319845722907478686253070),(1269,8929206035155875692742),(1270,8412701705241055789210),(1271,118761685926041),(1272,9335079443521531822237),(1273,1139544311555612853),(1274,2744641),(1275,2398346977998698528794),(1276,166582521888848),(1277,9298023808193931870364),(1278,508966138500882520),(1280,118761685434503),(1281,8929066404872709161106),(1282,7158165463545855164550),(1283,101167351947411),(1284,1089990971088363721),(1285,8929215044004330766540),(1286,1094477526137757862),(1287,7158142929604665491590),(1288,134156727574675),(1289,14497276039),(1290,183628039061574),(1291,8929061901822569136274),(1292,133053390708871),(1293,118761685704839),(1294,8966135548799832473746),(1295,1441220604597854264),(1296,1819520227202367528),(1297,1121514517064769689),(1298,1441220604597854256),(1299,1139547610493149365),(1300,9187523508080217874630),(1301,9187523508080217874633),(1302,1139547609687875765),(1303,8929070911221921120426),(1304,1094498968963571890),(1305,1139547610493419733),(1306,73450582456316567458594962),(1307,1441187618846277661),(1308,616559426170573550890861166672),(1310,8412683688093364576450),(1311,76473561110659443088392348),(1312,837748699420827695),(1313,15369437304),(1314,11806425149669825175577),(1315,128107534688406),(1317,9187577545776375971992),(1318,8412701704141543784598),(1320,11806479192865622056977),(1321,139102919409821),(1322,100615448510550),(1323,824243403734728790),(1324,873799495061913738),(1325,76473524235186243129000075),(1326,8412544060560386654376),(1327,96723363592932890121797680),(1328,1657386792259026961),(1329,1008885488952279121),(1330,8264843975289668640829),(1331,1585335794821431325),(1332,119861130215514),(1333,1504264404458881038),(1334,105559626489920),(1336,120409074057386),(1337,103366643761291),(1338,103366643785867),(1340,864790096045736000),(1341,864793943195304000),(1342,537330963897042314827213799568),(1343,995415378779332754),(1344,120410617364618),(1345,693636815651946630),(1346,120410080493661),(1347,193521630584920),(1349,9150566928848098377817),(1350,227054520451086),(1351,32342123342427107184951313),(1352,1504261105521393734),(1353,1504261105521393678),(1355,968374534997622918),(1357,71637267540893617756922050),(1358,968374534997680271),(1359,120409141239978),(1361,1139547611231781052),(1362,139104597016748),(1363,1135028616763613340),(1365,1139547610761617589),(1366,9335174027362191507637),(1367,9187577554575019221164),(1368,1121523865061171383),(1369,1117015867252736089),(1370,37783101309056311880015901),(1371,14295900304),(1372,138546787344459),(1373,6752183951195412414550),(1374,1008889886528970839),(1375,8929233021562488823895),(1376,8929061902373466046630),(1377,873798944500670602),(1381,1008925627905581208),(1382,15906472107),(1383,74960522101592658407694488),(1384,4612208486566060294173),(1385,199567870754904),(1386,1139516820879220912),(1387,1134986279256858705),(1390,101167351849095),(1391,37783101309056312416895005),(1392,13356005721448725102634),(1393,1121523863249158325),(1397,133055941099616),(1400,810742502202245148),(1401,76171477315281164759933111),(1402,68917073748281861346967709),(1403,13577366650333239312401),(1404,124258102853737),(1406,8412557571359201657000),(1407,1026919682631073959),(1408,1135041812513841332),(1409,1089950282312196177),(1410,1099011914909573335),(1411,4612194984015663169596),(1412,68915671624569631903293594),(1413,1094478076094898346),(1414,1094477526137757831),(1415,1657452763560673297),(1421,8412557571909225906326),(1422,968375087236694151),(1423,9298280542513306992820),(1425,1121521114201645228),(1427,1094495120404078731),(1428,684615870421245976),(1429,616567892008974100318041473176),(1431,98967590600810),(1432,864770297587687439),(1434,11142315338119512449041),(1435,1139547611231748280),(1436,1008926170479853643),(1438,1139544861982597307),(1439,837769589873303595),(1440,67707889381477186628796509),(1441,16644980918),(1443,12323244746403310125070),(1444,1589797059895312398),(1446,4169450602750603173935),(1447,8966144560948835467414),(1448,1441214007528095791),(1449,1621361843598065703),(1450,105565532856492),(1451,138555110088899),(1453,1099011913835569335),(1454,238048629981240),(1456,12987070839973862924305),(1457,9335147005763219062966),(1458,176479200354396),(1459,12765583798204147130397),(1461,1139547611231355049),(1462,193528610037857),(1463,508966138500882524),(1464,9298140877039728304144),(1465,1134992875521056829),(1466,136354073067610),(1467,14020088509750865256508),(1469,138555109589116),(1470,136351656935452),(1472,117660696887312),(1474,950361788171845811),(1475,16643866711),(1476,100616455241785),(1477,792372905794208187097280798734),(1478,11807051200046479900719),(1479,136349106462736),(1482,9298275991627162460221),(1483,1445706064028385354),(1484,14362787952),(1486,98967590600816),(1487,1135026959979126877),(1488,8744752048584893407279),(1489,1121529913448792245),(1490,1121529913113247923),(1491,7084252339178893434944),(1492,117660630065216),(1493,12359881541468409315402),(1495,1026919682966642856),(1496,1139535513248047272),(1497,1116994970222714923),(1498,139104597057717),(1499,102262097961003),(1500,623978000163466346395756265486),(1501,4543616315732389673539115950669871),(1503,136351924568119),(1504,136351925583930),(1505,963869287847886903),(1506,237499880914958),(1507,101167352135849),(1508,16644489328),(1509,16644751472),(1512,136353804320784),(1516,76171514204269011489185942),(1517,1134992875521319005),(1518,9298122867041077305433),(1520,136353804419100),(1521,981863889644150799),(1523,103366643761309),(1525,626472924476817994559859818664),(1527,8965959893569615552647),(1531,118211594215574),(1535,1022435325195247754),(1538,1135009369000632363),(1539,1067474072664383642),(1540,1089977225179488425),(1543,16643940464),(1544,1589823999741927438),(1545,869298094524932263),(1547,130304007536784),(1548,111225787599529899735777297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575397,get4 s2575397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0413f81f3027d 0x3a406d862293b3 0x16be2d782ce8c47 0x187c29d85d71021) (w 0x14ee0e784790d66 0x15f440849ff86ee 0x73c29c853d09c6 0x1aa51dc3770a7b)) (q (w 0xf861ee83e107ae 0x29260758a55111d 0x13f2527c42f0965 0x2a43484a6f8736) (w 0x29de0f982828153 0x5240a680bb04d1 0xf2c13d80a9140a 0x9ee5d387648153))) (q (q (w 0x14d6216828d0a69 0x2764028800d0c39 0x177a30ec8e1153e 0x2444b148e18282) (w 0x258e14582728123 0x2922054c0a9106d 0x1402524c3cb01de 0x208a544c08d011e)) (q (w 0x187630e8a9f0092 0x171c166880304e1 0x79c0f445c78baa 0x6444178a369007) (w 0x9260038248905f 0x1402537c51314dd 0x177a54ac1f7074a 0xfe42de4a9983e6)))) (q (q (q (w 0x107e1a3841e9543 0xb8e17382e307a9 0x281411980a104d1 0x5340a4813d0282) (w 0x2aa60468822940b 0x108a373c0ef0dcd 0x21621a3c34701ea 0x11fa42cc811039e)) (q (w 0x11fe243814317fe 0x24a2437c3a310dd 0x73c26f441f883e 0x7d407688869253) (w 0x57425648878a66 0x1f443c98308958b 0xb8a563c3f907ee 0xdec4a64ac987f2))) (q (q (w 0x1cec339872915b3 0x6ba56dc73d0e86 0x1d6c3f081af80d2 0x1fa43ed86890e4a) (w 0x18602180608e4b 0x44a301c0ad0c05 0x76c46640b98172 0x2b960ed899c919b)) (q (w 0x28f2573c29d11d1 0x2bda51ec7eb05c6 0x9944574ae983b6 0x1cf2576c15902a6) (w 0x1d72577c67313a2 0x1ae43aa875715ce 0x2bee46084c095ef 0x2c462868a4b10f9))))) (q (q (q (q (w 0x2c4e07480ed0c41 0xc2258ac29d1199 0x1ca258bc7cb0f16 0x287258cc673129a) (w 0x2c8617482e7002a 0x1a2c3db8c05151d 0x8ec3954a8f8fba 0x1f744a487b68477)) (q (w 0x17ce2f987b6964b 0x23221a4c3590691 0x1eba1acc2730b82 0x64442148c9939a) (w 0x105446449cd867e 0x2cb64388609164a 0x2cce012802107b1 0x1d943b589a50ee5))) (q (q (w 0x1f424d2c76d0d76 0x149c3ed4b3b8a4e 0x2042938672968b 0x183c434881f00d2) (w 0x1cea5a5c33f0826 0x2d2c5ba4b45968a 0x298c4664b4b968a 0x1ef43dd8681051a)) (q (w 0x1da44aa48cd8ece 0x6440014b59934a 0x34414a86d296bf 0x253a5bcc33f16d3) (w 0x1fec3b6894f86ee 0xecc26884ea8ff7 0x157c0ba86fb0f92 0x82450f88e916ee)))) (q (q (q (w 0x132c33743b3851a 0x1fec1d9876d11d2 0x175c4a4833f0826 0x185433488490c3e) (w 0xece23a861710e2 0x13463b2828d1191 0x260a275c7b10cbe 0x1a4421465f83b6)) (q (w 0x260e0f68b448ff7 0x212419f866f1291 0x149c36c466f8cd2 0x2da448e866c96ff) (w 0x2da6146833f0322 0x1a0c40c860714a1 0x2de2303cb690d92 0x217c4cc4a518322))) (q (q (w 0xbf417f846290bf 0x131c4c3841296d3 0x170419f819103d2 0x1ca4c3c6691092) (w 0x304423b4b839666 0x1a625c8c37900d2 0xe344d383ef022a 0x1d9c44a80b507ae)) (q (w 0x2e4e3b2833f0ee2 0x2b5c34581cd151d 0x172c3454a8f84d6 0x170442f45cb95ae) (w 0x256a42fc5cf0ba2 0x2b643444ad78906 0x2f2456d85270fb6 0xa56cc26b112a)))))) (q (q (q (q (q (w 0x46c1c689a50c0e 0x109c56c80b507ae 0x148645585208c0f 0x2892303c1250c0d) (w 0x199c2eb81251056 0x109c303876509a2 0x227c1858a908c0f 0x23a41c6865d07aa)) (q (w 0x2f245a283770b06 0x14d44664ad9912e 0x109c13581170e4a 0x2e4c3b5453588ce) (w 0x14d623384270a6a 0x198c458853900bd 0x13443da87af09d6 0x181c29a87ab0f62))) (q (q (w 0x4bc5be4535884e 0x2f24265833f10a2 0x4be29a81ed1306 0x5dc29f870300cd) (w 0x11cc26e88ef064a 0x19bc30a86410cba 0xa4414983770996 0x2b6444b8bc9168a)) (q (w 0x14d4213812f03da 0x181e0f68b74825f 0x7ea097c535025e 0x16942a44535874a) (w 0x169622b845b0b7a 0x1f5c3658bb716f1 0x73c512472584d6 0x1c96146885f0e4a)))) (q (q (q (w 0x214647489870cb9 0x1c9406886c90d96 0x109c5538b59051a 0x217e2788a288e4b) (w 0x255429084b70622 0x1c9422b845b0b4a 0x1c9609785bd0006 0x15743dd87fd0cc5)) (q (w 0x264c28184af0996 0xb2c11a854d0aa2 0x8d450f4663839e 0x19742ae85030a9a) (w 0xc3eb89870b9e 0x15741bb89de8ffb 0x261c43888b10f76 0x198c2e785d10ba6))) (q (q (w 0x198e00187fd039e 0x198c3b688510ed5 0xc9403346638006 0x11cc26e81cb0ffb) (w 0xddc30a864111de 0x1dac3b384cb0cde 0xa4414986df0eda 0x14c40018663051a)) (q (w 0x17c0bb87fc8cc7 0x185432088ef08e6 0x1d9c265866f06ee 0xa4c36f876d0ed6) (w 0x198a0bbc28d0522 0xa4609784270e4a 0xa42149c0890ca9 0x4642334655824e))))) (q (q (q (q (w 0xa4614886550cc7 0x19562a4849b09f1 0x13e427d825b0a69 0xa29ac9850a9a) (w 0x1b7e512866f839e 0xf24392c65507a9 0x175c36f47fd877a 0x1ec421384d10cce)) (q (w 0x134609382910eca 0x4bc2138a390f5d 0x1ec426887ab06ee 0x3014001412f8522) (w 0x22943ee833f0da6 0x1edc13584270be6 0x12dc42f4291825e 0xf6405a8b7b0b4a))) (q (q (w 0x116c4aa85210622 0x4bc3ea829108ae 0x45c54780028523 0x1dcc14884670f86) (w 0x1f72148c127025e 0x109c14887c3079e 0x4be09787e30f6e 0x7b40fd429188fa)) (q (w 0x45423344d1874a 0xa445b483c3081e 0x1fc3de45f3825e 0x1ef442887ba80ff) (w 0xece27283b28dbf 0xddc3b581cf107d 0x5dc36f83b30fae 0xece27587aa82ef)))) (q (q (q (w 0x14c41d981770005 0x4bc1ee84270be6 0x41441141778522 0x13ae0f688968767) (w 0x5de148866302ed 0xdfa331c069002d 0xcfc49b46df8996 0x217e08a840e90a3)) (q (w 0x8dc05f83b5072d 0x15e43a1809d0c0a 0xc2c00e882307b6 0x1f8c49a87f300ca) (w 0x3540698413071a 0x1f74592833f0192 0x1e5438384e50796 0x227c30f858f0f6e))) (q (q (w 0x1ac423a86151092 0x17cc21383dd0802 0xa440bb87c30ee6 0xa442338119025e) (w 0x5de145891c825f 0xf643f880b51695 0x1484188838d0006 0x115422c8427024a)) (q (w 0x9ac22e885b10aa 0x23645a24291825e 0xe5e4248b7516fa 0x2df45a2899b112d) (w 0xa2c2e343b59792 0x18543fc87670d8a 0x32420a88490c1a 0xe34099806f1046))))))) (q (q (q (q (q (q (w 0xed405a83d70152 0x2a650986030796 0x15e6068828b0da5 0x1eec3628b390322) (w 0x14ee29e853a8be7 0x150442086cf0d96 0x266c3b6453d8be6 0x14f43b3876b0d76)) (q (w 0x2a4001811d0fe2 0xddc33788408153 0x1d9436187ab0f62 0x2a614884270152) (w 0x2f245a283cf112d 0x91408a86a6879f 0x1ee43e88769107a 0xc18889f1162e))) (q (q (w 0x109c1e780b507b2 0x2dd229ec46108be 0x27c418883d9016a 0x2a4148853d0f5a) (w 0xbf418640a9825e 0xc360fd84fa8523 0xb2a189c0b70625 0x12dc42a42cb839e)) (q (w 0x14342a485bd0a7b 0x8a605a82288c0b 0xf6410980a304c9 0x226c537849b147e) (w 0x15242cf8229104e 0x8a6301850d123e 0x4bc054860504d6 0x14342a485bd0496)))) (q (q (q (w 0x13ea054c12f0152 0x56424888ab09a2 0xf3c5ba424b90aa 0x92c0f6842709a3) (w 0x209e09780a904d6 0x209c466c1270521 0x209e05481190152 0x21540f683b516e9)) (q (w 0x4bc0548827092e 0x2a21dac0a9119a 0xc221dac3b50232 0x115422c824b092e) (w 0xc241de83d48497 0x2a8c1b084b70936 0x152448f85351762 0x2a41da850d0b7a))) (q (q (w 0x2152054c12f04d6 0x17cc3b343b587ee 0x11d41cb86148be7 0x109c2f98002872f) (w 0x209e42d83b48be7 0x9ac09780a90be6 0x19b454a8a9c8be7 0x32406884831046)) (q (w 0x25240c884c71722 0x73c4ae485b867e 0x23663b586c90fae 0x1854424866910b5) (w 0x20543b6485b88ea 0xc42d88d8902b 0xf7421385f3072e 0x19bc4b243978152))))) (q (q (q (q (w 0x1d943d586c30f62 0x9ac2138827072e 0xe5e05483dd025e 0x19454e8a631085) (w 0xc0e781910766 0x1eec59c8897056e 0x1ee43b387bd0ffe 0xe5c230845d0152)) (q (w 0x4dc26345f3825e 0x34c2f38573090a 0xb6c00e85e901aa 0x19a43f983eb1292) (w 0x11cc30a889f1092 0x2f2419f8377126a 0x9b45a440d3968a 0x150449d847310ae))) (q (q (w 0x19454e838d0fe2 0x109c05a83b311ee 0x24d403283b281ab 0x3543b5876d067e) (w 0xc6406982b70006 0x109c1e5840f0602 0x3561e183dd09ca 0x1f1c1c6833f134d)) (q (w 0x109c06a87ff1156 0x118422e80a907ba 0x3562f9812f072e 0x914136c83d0005) (w 0x1ec43ff86a1056f 0x1eb43da87650f56 0xe5c22e846101aa 0x356054812f084e)))) (q (q (q (w 0x92a1cbc3b905a1 0x2a413584eb07ee 0x103a125c12f01aa 0x2a41e18291023e) (w 0xece125846f01aa 0xc640f684e501a5 0xecc15d887913e2 0x2a41ee84270796)) (q (w 0x34e125812f01aa 0x34e069860701a9 0x2ce40688b5f0da5 0x3561fc87bb0d8a) (w 0x25ea125c9870c29 0x185412586c901a2 0x109c06a800308ea 0xf0c51f828507ba))) (q (q (w 0x34c1fc812f0a1a 0x19bc3d840d58152 0xf74213876510ae 0x14341e18a3f050a) (w 0xfe406a87ab025e 0x2daa125c0a901a6 0x2ed415c86ed04be 0xf0c51f80d50496)) (q (w 0x34c28680a907f2 0x2d7430740d5825e 0xa1415d84130ed2 0x21e41c68235067e) (w 0x1eb445588af0f8e 0x4bc21380d513e2 0x2a605480d307fa 0xbec5ab8ac908c5)))))) (q (q (q (q (q (w 0xcbc59040d385f2 0x2a61e5826b0152 0x19a44b9848310a1 0x2bdc2c1865d071a) (w 0x1ae43a28757053a 0x2df206ac7550eba 0x2dec5a28bc915ce 0xee416685d110e2)) (q (w 0x149c5ca412f912a 0x109c0978895127a 0x286c44383c4825f 0x354235812f0bb6) (w 0x11f423384270152 0x48423340d588ce 0xfc43c140d581aa 0x119c06a83bd0dea))) (q (q (w 0x2a9c5a8810281ab 0x1edc361829d08ce 0x232433385d70eca 0x1b0c14e84270f62) (w 0x35606a87650f6e 0x4be1ea84a512b5 0x35606a812708cd 0x19d4125c37b1629)) (q (w 0x1d7435c87450eae 0xdec3fd42fb8eaa 0x1db433b83b3867e 0x19b21e2c7f10ed6) (w 0x2b445b986c90766 0x14c0c583c50782 0x15442808a0f046a 0x127c2528111021a)))) (q (q (q (w 0x1c941ea83d70a06 0x15221d9c7f11426 0x140c34187d7161e 0x22c4209855d067e) (w 0x17442e9884910e2 0x11f614e82cf0b9e 0x1db41e2880d0b05 0x1fc423e876b14f6)) (q (w 0x13ae5cb881088fb 0x1b2c346833f046e 0x11f436486bb0d6e 0xece50983b3071a) (w 0xdec0348a8d0b9d 0x1ac4345833f148a 0x1dcc3ee87e30e86 0x221c55d43b38766))) (q (q (w 0xecc23ec3cb016a 0x4943018a1305f6 0x109c08183f90242 0xd8c1a48aa70152) (w 0x3541fc87fd08d6 0x21145a840d588ce 0xa74573810305f7 0x1b0c3b287af0f62)) (q (w 0x2a9c21380d50f6e 0x356233812708ce 0x2802081c33f1721 0x208432d40a7814e) (w 0xc3e2f0830e8693 0xf5c1ec838d1385 0x5ac05b890a8767 0x13406f813e88d7))))) (q (q (q (q (w 0x123a2b9cb0b0186 0x1974428855903ae 0x182c42488b10c6a 0xcfc2c184130536) (w 0x2bd429041d78996 0x17a14dc45708b6 0x20ec320865d0a7e 0xddc26586370cd2)) (q (w 0x17c56b885080bf 0x75c1c6829b0e9e 0x1d743a287570eb6 0x17e21387530eaa) (w 0x11ac30d85630ae5 0xa6e06f814283af 0x4bc27b81090e09 0x4be05480d500be))) (q (q (w 0x2d145e4833f135d 0x4bc1e1885e891f 0x4be06a811b16d2 0xf3a29fc3770fad) (w 0x4bc37a81d710be 0x109c02f811b16d2 0x28aa02fc0d50152 0x16f42788955096e)) (q (w 0x116c1fc85a50a42 0x20e431b412f88ae 0x115e46288e883af 0x1d5c3a781d710a1) (w 0x20420ebc7550eba 0x21cc428845b9182 0x1f0c3dd87670f7a 0x1f5c52286a88b07)))) (q (q (q (w 0x19a44c8876b0e76 0x11d430f86150bae 0x38c140818b0b06 0x160e1ee84830286) (w 0x37e2c180df1361 0x14fa071c0e30535 0xa6e1b8836f067e 0x109c2b980df0005)) (q (w 0xf6a06fc401025e 0x37c18a853f8166 0x4bc24181d70f06 0x109c05480d500be) (w 0x37c27b870481bf 0x17c097848303ae 0x37e21380a901aa 0x75e0fa8b23178d))) (q (q (w 0x37e06a810901bd 0xc2b9c4cb1699 0x1d743a287570e9e 0xbec47445838eaa) (w 0xcfc53187fa85f7 0x16963dd87bd0d02 0xb440dd82350311 0x11dc30f85d710d2)) (q (w 0x1e7425c85a50a82 0x20840c58197078a 0xa040f187f10066 0x36c08a811704fe) (w 0x87c16840338006 0xce4df80328313 0xc14213812f0b06 0x16921e2c1091426)))))))) (q (q (q (q (q (q (q (w 0x44c0c5806513d2 0x45c05982810fe2 0x109c019800301b6 0x4241ee8305025e) (w 0x1bd42318583078a 0x17c0978b6901be 0xce06a80a9084e 0x11ac42388870691)) (q (w 0x1c5a02fc74d16ea 0x17c09787ab169a 0x1d943d787b10996 0x2a421380330f6e) (w 0xce06a811901aa 0x20f202fc0db1151 0x247c59540d5846e 0x37e1de83c901c2))) (q (q (w 0x38641e89071375 0xed43948605177d 0x4be05480330ea6 0x187c142823716b9) (w 0x100423a8a3f0d2e 0x1d3c21383dd0786 0x8d41368756878b 0x1ca421383c50b3e)) (q (w 0x9b628687450e9e 0x27c41e2c9811185 0x1434136846388c2 0x4bc3a980331782) (w 0x2a45e0426d8152 0x152424c85348b07 0xf7409189328a6b 0xcc28680030a6a)))) (q (q (q (w 0x160c28684630152 0x1d3c3a9803304da 0xe5a097c0a9025e 0x104c30785d70242) (w 0x1f8419f81cf04db 0x149c3da87db0ee2 0x2cec1da8521071a 0xc22a8459084e)) (q (w 0xe3413645358066 0xcfc1da81cf0a42 0x1ce439d872b0e7a 0x109c00185350e66) (w 0x9b6019845508b2 0x25044d380a308e1 0xddc1ee83c3081e 0x2d145e483cf067e))) (q (q (w 0xa442138b75112e 0x2b140dd426d84da 0x173c2908801066e 0x159c1cb84f509e6) (w 0x45c0c58acd1056 0x36c08a828104fe 0x118400183110566 0xacc43c89f108be)) (q (w 0x2254097803304da 0x2a9438d8ace84db 0x103c26843378556 0x47c21383370a26) (w 0x9b4155887910aa 0x9b44668033025e 0x1812136c26d0232 0xf0c06f433787f2))))) (q (q (q (q (w 0x526038814881bf 0x2d540c2807d00de 0xe5e24c8809166e 0x25b4089888d0291) (w 0x226c27c82790cae 0x2bb40998a4b072e 0x143451f82b1055a 0xd8c1ae850d1422)) (q (w 0xcdc09780df08ca 0x2faa06fc03304da 0x28fc15881499012 0x247c12e8725077a) (w 0x37c20085bd0b3e 0x9b4286812f066e 0xef439240df8066 0xd844c08127147e))) (q (q (w 0x37c1558b3d10f2 0xcc136850d025e 0xacc43c83c481bf 0x21e44f884610a1a) (w 0x4bc13680df0566 0xe3427540df8066 0x1a5c12285210006 0x1d543ad8745067e)) (q (w 0x115441381210eae 0x25c2097c42708b2 0x104c1e1830b071a 0x227c42483af0fe6) (w 0x109c3ab84b30c2a 0x4bc148874f067e 0x1d543a680df0066 0xadc34b412f8152)))) (q (q (q (w 0x1d6c3ab83b107fe 0x1d5419f874f0e8a 0x1d34097845d13e2 0xcc05484270ea6) (w 0x30c0268b0a825f 0x4bc235847c84bb 0x129423f412f81be 0x4bc003800d152a)) (q (w 0x4be06f81ed01be 0xa14136c5d716a1 0x11d451f87570c3e 0xc11483dd0786) (w 0xcc097850d084e 0xcdc05487450e9e 0x14342318033025e 0x2a43a98033025e))) (q (q (w 0xac40eb88088453 0x11ac0a1825d055a 0x14345ad83a501fe 0x9e6031800283af) (w 0x8a44c283b50e9e 0x4bc28681d70ea6 0xce054803301be 0x4400a892316fd)) (q (w 0x1e4c17482e70016 0x1d2406984f90a1a 0x2a401982e905ce 0x149c29587e48067) (w 0x34e17484048153 0x1aea01bc0370059 0x34436940df8236 0x1f640e8815a825f)))))) (q (q (q (q (q (w 0x56e03a87df0e46 0x138c27081a500cd 0x8a625f87d883af 0x1c8c0e881bf09c2) (w 0xa15bc36d0fbe 0x841244337922a 0xdbc41285fc8043 0x1efc1858379039a)) (q (w 0x4841ec8687122a 0x142c20080a3023a 0x1c8c08f876f0152 0xfa41f685e48493) (w 0x178c0b78a2086c7 0x268c1f5439784ca 0x1b343d985e901ba 0x10fc21d842d0b36))) (q (q (w 0x12cc1f483ed084e 0x1e343e6861f08f2 0xddc12486ad0a5a 0xec608b8686875f) (w 0x24ac16886cd03b6 0xf1612486ad046e 0xf143b78123066d 0x15421d7c3af0bae)) (q (w 0xf741f68aad072e 0x12bc49f84790992 0x10e421e88b11076 0x174c2ea89dd084e) (w 0x8dc52281cf01aa 0x45c09186cd0ede 0x149c10d878d0f9a 0x2a41bb82490d5a)))) (q (q (q (w 0x1f9c19b83978e46 0x1a40014337875e 0xf3e0928686875f 0xcde19b87bf075e) (w 0x1f9c1e281230edd 0x1a1c19b85fd0bae 0x4941cb87be866f 0xcde1d78687066e)) (q (w 0x1f621cbcaf90d69 0x185444f836d067e 0x1b3419b842f0966 0x1efc0918b030232) (w 0x22c415b43af824e 0x185430c8869113e 0x1a1c19b84b30c3e 0x49c3df81231606))) (q (q (w 0xf744fc881e856f 0x43407883d90eb2 0xdb4185833b0846 0x26aa1e2c50b06de) (w 0x56c27087590992 0x17f444f88690c82 0x1f9c39181d1078a 0x1f6415b8427087e)) (q (w 0x2c0c3df83af0f66 0x48c09386cd0d0e 0xa0adc3370232 0x1ab40ad876f148a) (w 0xcec54242b78492 0x22c509861301de 0xf7418583d907aa 0x20ec23c84b30a16))))) (q (q (q (q (w 0x227c1b6836f0baa 0xebe19b82b70b9e 0x1a1c4e884af1451 0x1efc1fc8487024a) (w 0x2a41b7830b075e 0x56c3b783370a16 0x174c45885cf113e 0x4943df43af856e)) (q (w 0xafa1e2cb0306ee 0xdbc10a85490616 0x173c4ee889f095e 0x494343865f03b6) (w 0x8dc19b87cf07f2 0x924356815b0ede 0x2a428583c5075e 0x27ac51987e6842b))) (q (q (w 0x11e4185842d07ba 0x227c41d836f0966 0x1ecc19b85cf0baa 0x2a428583c5075e) (w 0x134a054c2150f7e 0x10b421483ed03a6 0x12cc23c89dd067e 0x20ec257836d1286)) (q (w 0x1754054889f1162 0x1e3415b85cf0ba6 0x56c3b78237066e 0xebc3d982490d5a) (w 0x1f7c10a87bf078a 0x56e5a880028153 0x2772009c2ab0025 0x74e25784a31712)))) (q (q (q (w 0x1c8c1688915125d 0x74c2a88235042b 0xf143b7868703b6 0xf641858127024a) (w 0x1cfc3ef83f9016a 0x76c10a41d38152 0x1dbc3ef807506f6 0x1cfc2a882351562)) (q (w 0xc2c09286870152 0x121c56281c0842b 0x22ec03485cf1002 0x85439181cf079e) (w 0x2ac42a8876f046a 0x856054873f0fbe 0x9260ed823513b9 0x57439189150b6d))) (q (q (w 0x1cfc0ed82490462 0x92658186870152 0x92415bc1270edd 0x8542578125057f) (w 0x12bc15f42158fbe 0x244444e42bf8fbe 0x235c48a885509aa 0x5740b387230e3e)) (q (w 0x23ec20382310a96 0x76c15f864f0f9e 0x1cfc093876f0fbe 0x854343878f0152) (w 0x1c8c48a81c0842b 0x8a41b642bf82ba 0xc114c915037e 0x200444f88b109c2))))))) (q (q (q (q (q (q (w 0x8d416885cf0ba6 0x1a1c58181db042a 0x494093876f0fbe 0x22c411484e0842b) (w 0x173c2e98801113e 0x8a634381db1606 0xcde14e811b0d99 0x12e44ab83170959)) (q (w 0x2624426822b062f 0x121c08d810d114e 0x8a45a883370fce 0x184c0e987cf122a) (w 0x1f7c0ed80b10156 0x1cfc10a81250d0e 0x74e15b80030152 0x1dbc3ef82290005))) (q (q (w 0x2a439f81d303da 0x1ab412282d1024a 0x1cfc0f6876f0242 0x8560e987e50152) (w 0x7b43b781db0fbd 0xf3c0e980a90e7e 0x73c3b741d3842a 0x1efc054873f00c6)) (q (w 0xd54270421583a6 0xdf430a864108ee 0x69448284de856f 0x8d411e8241028e) (w 0xadc4088b510bc6 0x1e343e685cf0c82 0x1cfc031876f0dfe 0x8f60e987bf0152)))) (q (q (q (w 0xade1ba842b08ed 0x2a439f82790edd 0x171a13cc1d30f7e 0x2a9219bc4751076) (w 0x39c584437d8a32 0x2a4050873e875f 0x9040d285a0878b 0xb3c49f83cf840a)) (q (w 0x175c43488b105a2 0xddc23c861f0c32 0x1e9455f87df042a 0x62c1e286ad016a) (w 0x2a439f86ff0f9a 0x1c8c13c81d30f7e 0xb441e782ce878b 0x1efa1e7c5d710d2))) (q (q (w 0x24fa1ffc1d3150e 0x29cc45343cf879e 0x1ea202c28504f2 0x19c178803100b2) (w 0x3e41d886b50702 0x6740a38585080a 0xb3c1028241079e 0x175c2c688b105a2)) (q (w 0x8541ff861f0c32 0x9e43df86ff0f9a 0xe435683c50e46 0x149405580b10c26) (w 0x74c05a87a5157e 0x1f7c054873f0142 0x1660b881ba8063 0x51e1f783e90545))))) (q (q (q (q (w 0x6760c88a250fdd 0x16843ac863b05e2 0x69458d859700ce 0xb3c11a820502f2) (w 0x187c2eb886905a2 0x1f3c40b86b502da 0x2a439f86ff0f9a 0xc413c81d30f7e)) (q (w 0xa8e39187df042a 0xca40db805500f5 0xa142d081d70316 0xb44167820502f2) (w 0x175c434858d1162 0x5b430f86190992 0x66c1c088170d6a 0x200432081d680f7))) (q (q (w 0x92415f832502f2 0x2a439f86ff0462 0xb4410282350062 0xe0429d8229059e) (w 0x8540e987bf0d0e 0x5b613c87230fbe 0x14ec0b6807b0545 0x1f3434381e30702)) (q (w 0x74c3df80a90dfe 0x1f7c10a82790592 0x13a42b3407b8e46 0x9ac01e84cb0fce) (w 0x1324391821503a6 0x2ec0ce87590dca 0x18f42df83cb048e 0xc6417885a90a5e)))) (q (q (q (w 0x75c2ba857b0b2a 0x5e414281a50b42 0xb3c2708235040a 0x175c43488b105a2) (w 0x11e4257861f0c32 0x1cfc37f87cd0d66 0x9e40e987bf0152 0x1c8c3ef82150062)) (q (w 0x5e403340318fca 0x2ee02c85a0807b 0x74c3df83770061 0x74c3df89ff0fbe) (w 0xc639187df04f2 0x9e40e98a3b0f7d 0x5b601887df0e46 0x227c5a6835107d5))) (q (q (w 0xfa40a3823d087a 0x47436686ad07da 0xf2c2ce85eb022e 0x1ec13c878d0f9a) (w 0x8540b687e507ba 0x1efc1bb80310e46 0x2a605487df03a6 0x2a43d2811d157d)) (q (w 0xc6018807b03a6 0x1ee2eb88691715 0xb3c49f82850ad9 0x187c30c85d71162) (w 0x2a61bb81cf08f2 0x108a0a3c29d16a1 0x10b4209416d81e2 0x7cc043828282f3)))))) (q (q (q (q (q (w 0x1d9c21a80de833b 0x59c18b40df885a 0x6de19f87da834b 0xd120e9c20d145d) (w 0xee411d41d783d2 0x8562238a0a841b 0x1dda114c24d0431 0x6e4001423b85c6)) (q (w 0x91e076884c847b 0x1e62124c1cf13b9 0x1e3a13cc7b30a52 0x202a151c7770a52) (w 0x81414c817100ae 0xb3c0e0807709c2 0x163432081471022 0x17f444f85d710d2))) (q (q (w 0x8c41ab855080af 0x1e84296873a82e3 0xafe1098ae28533 0x21a4168821f0375) (w 0xac455142c98bae 0xbc626484cb0f52 0x8d417888d105a1 0x15242a686eb095e)) (q (w 0x5540ef4329923e 0x263405c41df82a2 0xbc44ce40b98332 0x1e8c14c80b90cfa) (w 0xa0440d81250242 0x2e606587310a16 0x109c264896b0f51 0xddc259893f11de)))) (q (q (q (w 0x142c40d87a30532 0x2e41a2c79b0e62 0x62c164861f0c96 0x2e606587310502) (w 0x20ec2e988b10689 0xd1614282cf0baa 0xd463d1837b09b5 0x1ea44b5870f1145)) (q (w 0x138c47784c9095e 0x1e8c14c835109c2 0xb3c2e988b1068a 0x206c3cf8777050a) (w 0xca21a2c7310a16 0x116455288fb02aa 0x1e7c3bb887d0a1a 0x10d417d43298f46))) (q (q (w 0xca44368351853a 0x142c40d87a30532 0x29a406d86c10e62 0x32c1a280b901e2) (w 0x1e8c42582988653 0x29a4194879b085e 0x32406d80f10d82 0x2e606583450172)) (q (w 0xbc43d48aab0dd5 0xa178c4c90996 0x96c5d140b98172 0xd1621f894e8653) (w 0x21b41a281270f35 0x97c38c8b3707ba 0x206c08c86c10f46 0x1cc428580b90ec6))))) (q (q (q (q (w 0xcfc54f879884bf 0xd160df836d0316 0x192c3208869113e 0x19f4034837b09c2) (w 0x1bac17882a70246 0xca400187a304be 0x32c398850b1036 0xd1212fc0b90ec6)) (q (w 0xa9c375434580d2 0xdec1a24357854a 0xd5c00181230cfa 0x192c3208869113e) (w 0x12e43d182f109be 0x142c40d825f095e 0x2e43b180cb0e62 0x2e043b140b98f42))) (q (q (w 0xc3d181cf03a2 0x96c16b40b98172 0x96e205859e8197 0x105a12fc38108ed) (w 0x5541be42f1885e 0xd5e0ed8c18868b 0xef420e808f03fd 0xdf6577872a83ff)) (q (w 0x7040e185a31481 0xed61da89128763 0xe641a5835b13c1 0xd2e2238a810846) (w 0x15d2178c0d105e1 0x2422150c29f0542 0x2e721dcca47169e 0x18821dec2ad0562)))) (q (q (q (w 0x1b2205bc0af016e 0x21d21e2c7dd086a 0x6ea1e7c897016a 0x15f449f41bb839e) (w 0x3cc3308a8087ff 0xffc5a84405801a 0x103e1598be687ff 0x1f0a20bc2b30e09)) (q (w 0x7cc23d441d94d6 0x1a7a214ca5503ea 0xeec2a643338666 0x23ba1d5cb010756) (w 0x14a4018442b839e 0x10f629487628873 0xe7622c82b10739 0x1ef2214c0b10851))) (q (q (w 0xa7417d44598406 0x1d8c3d486c108bf 0x195a231c7a30f42 0x3b411381eb057a) (w 0x10a400281a50852 0x69605a81f5090e 0x271445a843908c5 0x91c32b819706d2)) (q (w 0x121c05a8005062e 0x7ac1158429034a 0x10342a7436983ea 0xc0424b83070926) (w 0x28405a822706d2 0x5c60b8815e86d3 0x1c52206c1f50871 0x190444f836d00d2))))))))) (q (q (q (q (q (q (q (q (w 0x19f419f89d106f6 0x1e843d187630f32 0x6940b884af081a 0x7d41b48125115e) (w 0x5c605a822b044e 0x12dc46a89030665 0xc5c1238b1f0756 0x89c0f581f3115e)) (q (w 0x28400880050456 0x5c40fa80b5090e 0xefc1d641718852 0x1f8c0e78772834b) (w 0xcce5328766862f 0xda62a08a630f79 0x1b521d5c83d0f45 0x29721dfc6f100c6))) (q (q (w 0x103629882531486 0x1eec3e18a510d89 0x10a645a874f0f56 0xc5c0e784cb0ed5) (w 0x2642231c4e309ba 0xdec1b744658316 0x137c191803c88e3 0x5f4463879c88f7)) (q (w 0x12745d1880888ff 0x1c6a249cb2302ce 0x77443b44d18a1a 0x5c411841dd8572) (w 0x135612985bb09a7 0x136e01580291215 0x1c9a26ec02317dd 0x2202274c19d0352)))) (q (q (q (w 0x24340d4847f1012 0x11fe109817d03ea 0x4fc0a182e71245 0x13ce585872709d7) (w 0x340ce84e90331 0x8cc23f80c2833b 0x2a2223fc1f5045e 0x674119847f094e)) (q (w 0x3cc54c419d83ea 0x2394328828289d3 0x1084211834700a2 0x8b2285c0f5088e) (w 0x3427444d389a6 0xc244c0831289d3 0x59412b84d28a27 0x148625d87d68a33))) (q (q (w 0x188a29ac3f1158d 0x143427c454b81da 0x111622286e68adb 0x279a279c25d09e5) (w 0x14443457b85c6 0x160e21a8b788afb 0x27922c2c00d1531 0x3b430e45958b7a)) (q (w 0xee61fe83b88b2f 0x2022196c32d1021 0x2a8a2cec2b1055a 0x1674184856906c2) (w 0x168628684b9096e 0x50a2d1c59d0ad1 0x2d3c1ed80eb062a 0x52a2d2c3a1128a))))) (q (q (q (q (w 0x16a64c680491666 0x111c1da8a9b0845 0x16ee06886c4876b 0x15920dec1230379) (w 0x125c24a87cf0066 0xad615a87128b7f 0x60e15588790305 0x94c25c8b371811)) (q (w 0x10340f645e183da 0x1a022f2c5e1081b 0x7740018069024e 0x1a434245e783da) (w 0xb5c60b8aa28bd7 0x53c15c81dd1582 0x7b426a825302aa 0xb5e0f684d50bca))) (q (q (w 0xb1443b82a50819 0x12842a842c583da 0xe2c15c85e48943 0x7b4129887715aa) (w 0x15ac22789808bcb 0x10e4257879b1562 0x179c4e685b70f56 0x13443dd815d14c6)) (q (w 0xb5c15c81dd0362 0x1dfc3a781bd081a 0x178400180630f7a 0x7b412985311486) (w 0x6f62f281c5024e 0x5ec2988a43048d 0x7b42f2825309a6 0x272c0b583bf037a)))) (q (q (q (w 0x290c09388ad175e 0x94c269817b0a62 0x6f415585e503da 0x7b41298a5882f7) (w 0x49c00180630efe 0x128c1ed8aea837b 0x18c11581f717b2 0x2440bd81270006)) (q (w 0x1bc44a381ed04a6 0xc03181bd02d6 0x24609381ed04a6 0x5fa0dec3771569) (w 0x1ef43e181230fda 0x5ec093800300c6 0x7760f684d502ff 0x298c59c80690be1))) (q (q (w 0x1409185970d02 0x1eec3e1807f0f7a 0x49c0bd800300c6 0xb14009825d038a) (w 0x2440f681dd02ce 0x48c345401382fe 0xa4c27e406380d2 0x2461f1894080ff)) (q (w 0x1d6a0bdc50f0ca9 0x1a520bfc697048a 0x20fc33f41dd8a4e 0x7b633a86770d16) (w 0x8ae1d281f90a01 0x1eda122c04b0699 0x1f8c20e82539572 0x25ac0d986568527)))))) (q (q (q (q (q (w 0x264215cc89b10fa 0x6cc4b542c58322 0x15040f642d790fa 0x17ec1b641ed8d02) (w 0x123c5ba434d8982 0xa743ae43bf912e 0x1b8214ec8a50d72 0x52a206c0ef01d6)) (q (w 0x4c05c43138626 0x9b430f406b80d6 0x8240d1857484db 0xb3c16681750abe) (w 0x40619081008347 0x82612e81991615 0xa1a190c4390171 0x1e7a20ec76f1546))) (q (q (w 0x1afc42a448f8a52 0x206a22ec45d0d8e 0x143448f426184c2 0x1356294806a89a3) (w 0x140635082370ec9 0xcd40a582250059 0xe1c17b83310656 0xb62408125021e)) (q (w 0x91c01682a311f5 0x55c0a781a5124a 0xa044e58927073a 0x15ac0d6827d02e2) (w 0x23ec189402d8562 0x217407a8215025a 0xe740ab8517005a 0x6b414089cb124e)))) (q (q (q (w 0x83c016c2b10ad6 0x52c08688068297 0xa044938155005a 0xb6158856b035a) (w 0x28220a5c33f0be1 0x1194140417191f2 0x104c06484ed034b 0x173c42486691292)) (q (w 0x1e8438a8811067e 0x8d421c87630f46 0xea447d84b70aa2 0x109c158839d02aa) (w 0x55c42a801308aa 0x81401e4215805a 0x148c408815b09be 0x183c30585d71162))) (q (q (w 0x1e8438a81cf1292 0x4c37487630f46 0xa0426480c90a52 0x66c10a882d0ace) (w 0x215418c84270562 0x9e4018802d02ae 0x856151802d088e 0xb8c3c785230a69)) (q (w 0x9e40b8885484f3 0x111c1ce8157042a 0x48447f402d805a 0x6b42758aa3161a) (w 0xb4585825d033a 0x292016c0130562 0x23b401940a584b2 0x1b3c08b868882e3))))) (q (q (q (q (w 0x9e629c8b52842b 0xc9419384d709c5 0x97c07d80768547 0x3ee1c0858b1076) (w 0x13442de82130291 0xf5a17bc87d0b3e 0x170a189c39b07ea 0x14ac39543278322)) (q (w 0x104c27689908657 0x16c419f86090c66 0x16143b981c301be 0x27040ae80030ed6) (w 0x1d840c58049027e 0x1394195802100ca 0x1dc2195c1130822 0x1d9c1fc83318a46))) (q (q (w 0xcfc06f8b910766 0x37e3b5876f0eca 0xa143b687f10a39 0x37c0b68597084e) (w 0x1da40a7884d0ee6 0x1dac05a847f00ca 0xc01186e10096 0x208c53b8a9d0cee)) (q (w 0xa0c1128b1a866b 0x89619a80b50ed2 0x91c19ac2570661 0x8406f86e10ee6) (w 0x1dbc03280b50ed2 0x8654e86770006 0x954099850b0695 0xaa41588afd04ae)))) (q (q (q (w 0x37e13587690ee6 0x96409983b91205 0x12c0b685230ee2 0xf5c59983990dc2) (w 0x154c19a83af14fa 0x7ac0108a9f01be 0x141c1198231153a 0x208c3b08769044a)) (q (w 0x8605a847f0ede 0x42a06fc04b0dc1 0x23fc04c851308a2 0x2b740638a7d0776) (w 0x2a7437085a913c6 0x7ac13b814f0356 0x1d9432d898d03e6 0x1dbc01080490656))) (q (q (w 0x1da405a882308fe 0xb5c17b40218ec2 0x6ae15281ee818f 0x96c2cf88fb0d3d) (w 0xe542f741eb8a1a 0x104c00e803b0726 0x2124549836b1292 0x225200ec33f113e)) (q (w 0x1fc4477403b816a 0x73c35941ef8eda 0x15a449382c0844b 0x23c045847e84ab) (w 0x22e0fa89230df2 0xa7212dc5230061 0x18fa13bc28504ba 0x28d2154c0b3015a))))))) (q (q (q (q (q (q (w 0x2d3c2d280eb01e2 0x2c142b1828085ef 0xcae1d08421143a 0x11b406a88b30075) (w 0x1fac29a83c3112e 0x42425280030fc2 0x248405186af0502 0xcac1d08421084e)) (q (w 0x2b415480ef164e 0xc429387d105ee 0x86c29680b90a56 0x19a446984c68077) (w 0x120c3ed833b0c2a 0xec0568b270656 0xaa41d080ef084a 0x14ac01887d105ee))) (q (q (w 0x149c10d852d0172 0x1fac29a88968077 0x28c01d84a50ff2 0xe8421084271242) (w 0xaa40778b270656 0x149c3e882f7015a 0x14b405c852b0062 0x10bc06a403b8436)) (q (w 0x1a2410a8125112e 0x86c01d8b750a4e 0xdec0348a92866b 0x173c44f83350697) (w 0x86c01d8b75148a 0x1abc00185270fb6 0x49c0908771066b 0x1f821c3c5270fc2)))) (q (q (q (w 0xcd62938771066a 0x44c5be80c912c1 0x14b405c80a3022a 0x1f843ed803b16ea) (w 0x86c1c388970a4e 0x10bc08180028727 0x48c08c868916fa 0x1f6c01d8b75066a)) (q (w 0x86c1c388970a4e 0x234c4c841038726 0xa1411c8770866b 0x1d6c2b585d71356) (w 0x2a4c4e684c90bfa 0x1a241bd81d1069a 0xcc001833f024a 0xec5ba852d0172))) (q (q (w 0x19429387db0436 0x8e629580310206 0x62c2078a4f16f9 0x227c31986151322) (w 0x2dd419f8a6b0bee 0x19429387db0076 0x86c11c88970206 0x17dc3198334869b)) (q (w 0x8e444b834d14d6 0x1f6c081833f00ca 0x86c01d8b750a4e 0xcd609280728473) (w 0x18fc30183dd077e 0xec293810300ca 0xc410d852d0172 0x12f4421434d8a56))))) (q (q (q (q (w 0xc1bd81d10be2 0x19403783878d12 0xd3403883868727 0xcfc03282390726) (w 0x2dd429387db0206 0x86c5e4821b0076 0x120c115875a8473 0x17dc31989370dbe)) (q (w 0xe941ed830b06e2 0x1bc00182a90c7e 0x40c19f806500e2 0x14b405c852b0062) (w 0x2dec01d8b750fb6 0x149c3f0821b0472 0x17c40e880028553 0x132c154868906f6))) (q (q (w 0xcfc11c8b7b0fc2 0x2dd43ed810300ca 0xee10d85270076 0x40e1b9895906d1) (w 0x143c1eb807f0a99 0xe940f842a98736 0x13ec1d2861083e3 0x1b0a1a6c50d0ada)) (q (w 0xa541b686c9067e 0x185444f8293136e 0x1a0a1c3c8b508ea 0xb165f182c500d2) (w 0x11d430a8669070e 0x24841c9c369116a 0x140c08c8123021a 0xca40fd84fd1066)))) (q (q (q (w 0x260400184830932 0xfe41ee8b21143a 0x9ac01d80ad07a2 0x14b405c852b0062) (w 0x7ec27f43298436 0xca40ac8491092e 0x14b405c83d1015a 0x9ac29580310436)) (q (w 0x266c08c8af08653 0x1f1c3e58b050dda 0x5640a9849702ae 0x23450a8112872b) (w 0xf6c27f830b03f6 0xc410d852d0172 0xc321cec26b0a56 0x227c1ce430d874a))) (q (q (w 0xf7418684790c2a 0x14b405c826b0652 0xda429580310436 0x2e401d83f90246) (w 0x1b22186c21b0a5a 0x26dc14a86cb0996 0x44c0648b250ab2 0x2124438838700ca)) (q (w 0x48c30a861706d2 0x143408c88b508ea 0xbdc1fc830d0a06 0xec19483dd072a) (w 0xc410d852d0172 0x1c741b3430d8a56 0x13c1b34245848a 0x914089806101ee)))))) (q (q (q (q (q (w 0x18415a84d880c3 0x4640f881230712 0xcc18681550a22 0x9ac1ca82f71302) (w 0xca4449803b07f2 0x14b405c852b0062 0x20d439040618436 0x2cb40eb88c881ef)) (q (w 0xec411080f70aaa 0x19a443882c50526 0xe4c4348581113e 0x187c30a861706d2) (w 0x46445a84750246 0xe342788aaf05ae 0x126400184a507b6 0x120c24885a50066))) (q (q (w 0x14ac018832900c2 0xec1fc83dd04d6 0x18610d852d0172 0x8dc13880d10d19) (w 0x1604166821d0a02 0x11d4452861f0bae 0x148207bc8b5134a 0x11d430a8b6f0cd2)) (q (w 0x75c4fe881283af 0x132415f8003095e 0x14344b5887d04aa 0xf74135803301ee) (w 0x2e401d840107f2 0x120c030821b0a5a 0x50a0ebc52b0062 0x248405980ad01de)))) (q (q (q (w 0x7c624883a105ee 0xec440f821f14bd 0x175c4348669058a 0x1fc423c861f0c2a) (w 0x1f5a10ec26b06d2 0x19a445884bb09c2 0x25ac30a86190992 0xda43f8821d08f2)) (q (w 0xfe41ee8003022e 0xcc0eb848300c2 0xba4248898103e2 0x86c29680b90076) (w 0x1a2a0ebc52b0062 0x287c16887e303b6 0x1aa44a6866a843b 0x87411b86ab0d62))) (q (q (w 0x8861a6887c843b 0x188432382f50dc1 0x45c07b424590a6 0xec20083f907ba) (w 0x18410d852d0172 0x22ac0568a4c81ef 0xad61d08a3501d6 0xad4019822101ed)) (q (w 0xc4135803b03ae 0x86c29680b90a56 0x1dcc0f7876a81ef 0x18642eb88b1043a) (w 0x3dc1b484790c3e 0xc15a80330442 0x14ac018806103ae 0x10041fc83dd04d6))))) (q (q (q (q (w 0x86c29680b90076 0x2914095876680c3 0x1b7c34086390bae 0x8843e18429035e) (w 0x1a8c3de80030066 0xad43d587bb0802 0x184295803104d6 0x14b405c803b07f2)) (q (w 0x4ac34040f78436 0x9ac2a981af0852 0xb5c55741d78f76 0x12640eb87c30a1a) (w 0x18e42eb8a450ece 0x2ce40018191098e 0x3dc24181f10066 0x1ef429580310f76))) (q (q (w 0x1ee44c084010d46 0x2e41fc80610efe 0x18601d821b0a5a 0xf5203fc07f0a9d) (w 0x3de4c0830902f6 0x130a0bdc09d0225 0x97a09dc1370276 0x25da0ebc1d11116)) (q (w 0x1094210833b084e 0x87612c822e83df 0x860098a7b0041 0x1aea110c4470845) (w 0x1fc440f425f81a2 0x4c0ee42b59662 0xa1416741dd8d5e 0x13242fe856b0bae)))) (q (q (q (w 0xdec03485f106da 0x49433542c5839e 0x1a6419f82c5061b 0x4e45a783b4858b) (w 0xb14350850b01e2 0x1aac34986a910aa 0xfdc353869d03ba 0xf4448542c587f2)) (q (w 0x9744da8b5b12a6 0x11ac0fa819d0d22 0x149c34a85230062 0xfe435783f1058a) (w 0x12c452489ec858b 0x149c01886950742 0x1a9c1fc86af0a46 0xfe40ee432987ee))) (q (q (w 0xa2c068882e83bb 0x1a4c0e7811b0d1a 0xca435082c50d2e 0x1aac0ee86990d52) (w 0x199c2eb815a83bb 0xc2162c5370ab6 0x284c34843298a56 0xe1e0ee80e9069b)) (q (w 0x1d41c389190225 0x2ccc34840758272 0x7741c3811300ea 0x1ac203ac30d0272) (w 0x5c432088ef1622 0x18bc018889f00ae 0x1a3c34a852b0076 0xdec34c81cf0d4a)))))))) (q (q (q (q (q (q (w 0x1ec2fe862e80af 0x4441bd8057061b 0x1a640e780650096 0x6240e0405781da) (w 0x162440085d30223 0x73c1bd80770b0e 0x15403486950d32 0x44202ac6ab00a6)) (q (w 0xdb42fe85d710d2 0x15419d837b00d2 0x1a543558699039e 0x1a454986a080ab) (w 0xc42fe88ed06f6 0x1a540e7852b0592 0x1540c580510d52 0x46c34680570a66))) (q (q (w 0x1407681250cd6 0x1aac0ee869300ea 0x14f445140558d32 0xc9c3588057818e) (w 0xc434981cf0d52 0x1a74353852b0076 0x1a5c34c86ab03ba 0x28f203ac69500aa)) (q (w 0x1aa2088c0330886 0x12041b9867b097e 0x212420c8819084e 0x28dc14585cf13ee) (w 0xe34350868d03b6 0x32407780d90cd6 0x2d4411812507ae 0x15434b869900ea)))) (q (q (q (w 0xc3203ac1dd0d56 0x23b41944189816a 0x1a844e686a8861b 0xdec0c48695061a) (w 0x11c33586931056 0x1d4032804b00de 0x1a5c34c86ab03ba 0x2ccc19a404780aa)) (q (w 0x4e4089804703ba 0x23c1a64055808e 0x774023813907ae 0x156093804780aa) (w 0x238a03aca310061 0xc8209cc1ff09ea 0x1fb438641898026 0xda43dd86810f7a))) (q (q (w 0x143445c41dd8006 0xaac009882d034e 0x7fe0098260834f 0x6c61c581b116c5) (w 0x624155801303fe 0x62400981b083ff 0x129c01b41b18556 0x4341488143094a)) (q (w 0x48c54f80ed021e 0x243c08289cb029e 0x99c43e81390ada 0x49c487814f02aa) (w 0x7fc0d3827d0362 0xde00982ab0312 0xdc155850d1549 0xde009881b0312))))) (q (q (q (q (w 0x2172082c2ab0cb1 0x126459b410d888e 0x2ed209cc0311136 0x20cc01841898a2a) (w 0x6c6019896a834f 0x2e20ffc52d0171 0x48c33942618a52 0x9f61d0803084cf)) (q (w 0xc2148c5110061 0x13e4018430d89f6 0xca627e80308643 0xc219ac4e5090d) (w 0x13c4018434d89ee 0x7f627281fc870f 0xc21c5c4e50759 0xe6c01843938a1a))) (q (q (w 0xe6e1cf8030872b 0xc21cec3a70061 0x7d4018439f874a 0xe86287803083eb) (w 0xc20fcc1f90061 0x23b401841f783ee 0xe9e2728908874b 0xc21d4c9230061)) (q (w 0x242c01843ad92d6 0xec64b78030875f 0xc21dcc9b30061 0x1bd401843bb932a) (w 0xfc63fb8030877f 0x28621fac7eb0061 0x39401843f789ca 0x64e0c9803081cb)))) (q (q (q (w 0xc2207c5db0061 0x28d401843918722 0x10e62728a168853 0xc207fc0ff0061) (w 0x13942ca4443937e 0x11564d8803088a3 0xc2232c51f0061 0x2bcc01844879136)) (q (w 0x130e5828030897b 0xc226bca5b0061 0x186c01844eb961a 0x13d6585803089e3) (w 0xc227bca0d0061 0x180401844f99546 0x13f627288b689f7 0xc227fcb370061))) (q (q (w 0x25a40184501964e 0x94612880308a17 0xc2286cb4f0061 0x21f4018450f9422) (w 0x144e2cc80308a23 0xc228ac9f30061 0x139410745179332 0x14765d28030841f)) (q (w 0xf9a28fca6f0061 0x13942cb43e789ca 0x14de2be80308a43 0x2d0a29cca890061) (w 0xcc018453d89ca 0x11ae23580308067 0xc22a6c8050061 0x11f4018425d84ba)))))) (q (q (q (q (q (w 0x154651e803088fb 0xc22aacb210061 0xd2401845598c06 0x57e272815e8693) (w 0x26e22adc90d0061 0x13940e9455f89ca 0x158e3d3803083a7 0xc22b3c56d0061)) (q (w 0x228c01840d381a6 0x15d64eb80308adb 0xc2061c0c30061 0x168401844938926) (w 0x122624480308afb 0xc21dac4e50769 0x13cc018447f88fe 0x16162728a0289e7))) (q (q (w 0xc22c3c4e50c85 0x1374018419d833a 0x1656441803089bb 0xc226dc4db0061) (w 0x52401842d785ae 0x5c60b880308293 0xc215cc2b90061 0x134401842098412)) (q (w 0x8ae115803089a3 0xc213bc2770061 0x6ac01841eb83d6 0xbde17b80308357) (w 0xc207bc0f70061 0x31c018407f80fe 0xaa61548030818f 0xc22cbc9170061)))) (q (q (q (w 0x7c401843138626 0x22e045803083e3 0xc2195c32b0061 0x139412d44a98952) (w 0x446088803084b7 0xc202bc0570061 0x62401844e596d6 0xc60d880308313)) (q (w 0x288a0d8c8150ead 0x273c1c5459984b2 0x167e18e8a908717 0x26a2d0c27d1501) (w 0x3141e38107042e 0x11541cf83d70126 0x1b62049c0ad03f2 0x160c35d409b952e))) (q (q (w 0x11ec27040c58ed6 0x85e1bb8940820f 0xf1e39d88290e79 0xd0c570818b03a5) (w 0x1cac0e9c50309ce 0x23a457389a9050a 0x1d0c39e873b0996 0x186445886150cd2)) (q (w 0x1adc23a861710e2 0xfe439a83dd084e 0x26ec11e89908687 0x744d3831d09da) (w 0x1cec1e38b47067e 0x19a444f872d0dae 0xddc1ee84750c2a 0x113c399801d8e7a))))) (q (w 0x26041fc87350686 0x14f439c872f084e 0xaac4cf89aa847b 0x21bc0fe89a08687) (w 0x1ce43978981145a 0x78f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,46),(4,1026919682631073927),(7,1026919682631073931),(9,1581239),(11,657604719695413264),(13,91284746309640615218200616),(14,65590940846903752640913462),(15,109962371203209),(16,968376736503873600),(19,68915671629080378624761991),(22,1139534413333717165),(23,10035389090458142646279),(24,9335174027361251942514),(25,121510666362994),(27,139102583791803),(29,2031671),(30,36271648728984866989113378),(31,55497419007053436558229601451265015874),(35,1013428126544494616),(42,123709487775768),(43,76473745596118427252572274),(44,11142090152090762821673),(46,66498041301226114029617291),(47,968376734759108743),(48,14563106871),(49,1135013217291329551),(51,36271648728982117673140258),(53,14362820694),(58,1017933926738837618),(61,130872972157190267312922638),(63,616567892599378012461369319538),(64,1116971880478531599),(65,36272091640008665855344691),(69,8338910223695779127410),(72,3579060207452665987097),(73,968376734557823090),(77,968354193495605302),(82,136901479833735),(83,118761685459079),(84,626471412470475264000929570863),(91,968374535333167216),(92,14362787926),(93,50180385222982426264936842372453842978),(97,846779546565034098),(98,58034195288653183261827114),(99,1139547609688113266),(101,1121502422705283248),(102,85837127803408787347546131),(103,1360113478899417105),(105,16376160370),(106,34155733486830477375823897),(111,7490242865328479584320),(112,616559425727779627279308947503),(113,1022419930287661190),(114,626472923923375135006473601138),(123,616563056268883230543186509938),(125,1062186709440144928164131512334),(127,9335174021861613166706),(128,3166841946426044148030950735741819418986127386),(129,1121517267923894353),(130,1139516821147631788),(131,7464223873909382364845528995692578),(134,139103322202307),(136,68917073748281311591235698),(148,103916131229862),(150,76473745596115677668245698),(151,27808651491857247890653213),(152,1121530463204868153),(156,1139547607271882866),(157,199018853261347),(158,873790146729820294),(159,873792345753075846),(160,873796743799586950),(161,124804368777350),(162,155186539079191546771280519075977541050402),(163,11806479219254303776797),(164,76473745596093685287944306),(165,34156139382768388725407758),(166,873797843311214726),(173,175929444278332),(175,127556637737075),(176,1360122824748253201),(177,1324087979945549830),(182,120960977551547),(184,995413728706117746),(187,2398342467801598631953),(188,12765709902292852555850),(189,10335928343),(191,9150422813657874776121),(193,9334921798841533825192),(195,15638143161),(196,139101174407282),(201,9003029041347177382002),(202,90068331206513149497139210),(204,11544125578),(206,102816619323506),(208,1945608371177127950),(209,7870515857365382719099762832277538),(210,109414723493153454997389403),(211,1139547609016713330),(213,869297544567668850),(215,4612194984013112664081),(216,864793393506418749),(218,8412701696994047139994),(219,136347495653451),(221,11142342363015744405542),(222,4612194984015662899229),(228,10884056434532260864010),(233,33618574432445010053682439894380549546225689264235),(235,34155733486820580630077454),(238,1008926172962881578),(239,12886384817),(241,12886352016),(242,2434178864865653355518960026845218),(244,11585037196439035723823),(245,5132066192780362879432480383238258),(246,623989487689375287313007247376),(247,8080619744875436965902),(248,8375808215993789366386),(250,102816619585650),(251,100617327632498),(252,102816350888050),(253,837769598330101906),(254,819754100241612915),(255,14362787895),(256,52174511276858908223245567086349860904),(257,963853890657984601),(259,4612122915974116999197),(260,846779546565181554),(262,1116998272919207993),(263,16644751475),(266,136347495137296),(267,508960090112999494),(268,873799495061749898),(270,1121496924475826326),(272,1139534415481356442),(274,34155991763778153507987503),(276,9187352347652528423050),(277,1017931725836279922),(284,16980574263),(285,14497112150),(286,547235089522794400029594247222),(287,8194885798074592952549515871928349),(289,15369650290),(290,623979813626244000695099809839),(291,9335079424828693086347),(292,4169432579004432842799),(293,37783101309053562094067729),(295,968376736571383955),(296,1049459124130234482),(297,138553095848011),(298,76473561092630749182853276),(301,991347),(302,846779546564911218),(303,7084252335878412132379),(304,14362787955),(305,136905573605529),(307,106115086336016),(310,1589832795231322159),(315,76169078846690581281251389),(316,1621353596187115559),(317,8043645193034236928064),(318,120410953375858),(323,136352327458880),(327,1022417731935420554),(328,136905640812658),(329,12323560071504010903566),(332,14362787946),(333,1504255607963172878),(334,1135009371148263485),(336,117270416639030957860732957),(337,34155438284886500071055374),(340,9187451444438664429682),(346,91280983579205981667024943),(347,193520556793933),(348,626472923923406661850783613042),(350,869297544769151130),(351,136904768463029),(353,1135012671898730652),(354,37783396483989135304392761),(356,15975173132048042156074),(357,11806425149670160793647),(362,986407080079843475),(363,1139547609687761010),(369,14497276099),(376,12765583798203610259485),(377,237499880882190),(378,37783101309056310873382959),(379,8412701704139664703602),(381,37783101309053562094321711),(390,134155586650226),(391,1751947538879537158),(393,968391028141899890),(395,1135012667535532079),(397,7017998479299053705291418459914246),(400,134155586912370),(403,37782879758955350617096239),(404,134154512908402),(405,5030597196799992800624416151191666),(406,4169401058205087760431),(407,13087727702),(408,136352327688256),(409,8265006121920630620221),(410,1859699),(411,3712052368799887024581642130251802),(412,1585320400987488281),(414,247615514018863101733507317766),(417,9335043405927950016690),(418,139104932561077),(419,990912328303599755),(420,7158178958401281769586),(421,12322934006825852723217),(422,124808731189362),(424,37783101309053012338401309),(425,4612122915974116933661),(427,111225787599529899735916561),(428,2398346977999235399706),(433,123314123386405014953541657),(436,15033565265),(446,13577668429443907780662),(447,13355929156955450859567),(450,8412728724089973784721),(451,134705409843314),(452,15034097808),(453,8302016733896340799603),(456,1121515066753458290),(457,139104933027954),(458,118211795902578),(459,559608745709890800960236019729),(461,120410819158130),(462,120410684416114),(463,118211661160562),(464,136905641074802),(466,986406529451376754),(467,9298280537014675341427),(468,1017928977057505394),(469,64681110432111409580408879),(470,1139547610761887858),(471,842273746773524594),(472,1121511768218574962),(473,65289927034732198289293326),(474,42041865968848338166986069059206070387),(476,9187491979034468393074),(477,101167351881842),(478,1139514622124294256),(479,124259646742642),(480,4612208486566060326968),(482,1134992875118633051),(483,344407132008030926664212384369376087662646),(487,136354475466848),(495,1026942225639629000),(496,63475689917244338323857497),(498,1117015863091470423),(499,7785363769252576936051),(501,12323893262000872570952),(504,1139540462795399282),(506,986407080079966322),(507,102266863411315),(511,4169450602748791193647),(514,14698373267),(517,9187505488733100589209),(518,986393881913376832),(519,972895729294139506),(523,139100771729565),(526,76473265818622576407797824),(527,120960977617035),(532,68312389450507019835555954),(533,111225787599529898595065903),(540,6863013045421294633075),(542,117660630016064),(544,2515266406971510306941989988876316),(545,1121520564580032626),(546,123709756645515),(550,8412710713539151020189),(552,9298280537015010918515),(555,13392899209596144156732),(556,1008923974476628057),(557,1634868791504994351),(558,1139534415615557660),(559,37783101309053562094215197),(561,111230473428312291529064495),(562,9298276030114432434290),(563,1135030266232520860),(564,3023201),(565,968376736503881842),(568,1504264402646474766),(574,7932942225440538411122),(575,842273745968218226),(578,23757471843),(579,1139547610090455154),(580,1032495794575179479080858001434),(583,15369683059),(585,9187500966439627841650),(592,136903694680231),(596,986406525491798130),(600,118211594346631),(601,193521630584924),(602,1621361843598065704),(605,13355929156955920621615),(606,76171477238698530483658866),(609,1099002568590942322),(615,76169411027718040785748122),(616,1139547609419292786),(617,1121499123901980838),(618,14362820723),(619,76472970792321186748522610),(620,16913375404),(621,896319142465953906),(622,842273745229897842),(626,1139547607271809138),(628,1139531114798833811),(629,842274297670066290),(632,1099002566443196530),(633,6936818045460558168178),(634,846779546565165170),(635,842274297670320242),(636,1139547610761625714),(637,1139534962686836850),(638,1135044008248418419),(639,1139547610493157490),(640,986406527370879090),(642,963869287847886963),(643,842273746773524627),(644,94907429095762128271794218),(645,8338770595064497520754),(646,8412701704137785655410),(647,134152969150578),(648,1139547609687883890),(649,626472923923262529070790058098),(650,1139534962821079154),(651,1032495794575179479632694444058),(652,1121499123834757255),(653,972895729294393494),(654,1121521114134503538),(655,1139528917520367730),(656,66195625441946407068024947),(663,1751966233395904566),(665,968376736503939206),(666,1013429227600052344),(667,968376736503914610),(668,124255217016946),(669,4464621025927287545903),(670,16644489331),(671,118211594469511),(672,9664471121),(675,136905573728425),(677,102814740168732),(678,990912328974811250),(680,68916852364833878982623346),(682,107214867447922),(684,118761685409906),(685,842273747041992818),(687,8080637759277235257459),(689,76473745587107379573063794),(691,1139547610090717298),(694,1139547610493419634),(696,12214730839),(697,37783101309056312685371439),(698,1121515067424546930),(699,1585335795895246939),(700,27808651491859996669722653),(701,972895730300936330),(702,5132066194291778466918991987695730),(703,235859270705244),(704,3547451),(705,4612167953619255377949),(706,6899902032168378056819),(707,981904029939548275),(708,3481873),(709,3514641),(710,3547409),(711,3547417),(712,3416349),(713,3547421),(714,15369388146),(715,986407080079573106),(716,136903627563161),(717,14499591248083033849922),(718,1139535512979595432),(719,12322906984128577142857),(720,986406526230020210),(721,9335151504415446753448),(723,3350823),(725,136903627710614),(726,3350827),(727,2398346971951317467174),(729,3481903),(732,118211594076295),(733,8264843959346414444571),(734,16711983320),(735,1139536614437609586),(736,3383611),(739,129361814882671981649944602),(740,14020088509751603503133),(741,100954603745421208274419759),(742,80273610948675),(747,3547457),(748,3187043),(750,1837534626315943990),(751,1139513522008572042),(753,14942313105852063088706),(757,79172353777679),(758,3318087),(760,4169450593403546238990),(762,37783101309053013345042446),(764,3481935),(767,282280555275775397087943393298),(772,3416411),(774,3514715),(784,80273610948720),(786,1585333595798167632),(789,100062068351030),(791,12323397936965328486480),(792,100065759387672),(793,3416427),(794,3481963),(802,9335079443522806939842),(803,80273610948714),(806,136905573720233),(809,11585118278274758623261),(813,102816283836554),(816,14161502355),(817,5387097863744825712655),(818,1022604971449958754996294475818),(820,3383659),(823,7583834161),(824,8265105217604838694970),(829,4169450593402942357552),(847,75264635291046463315312792),(873,27808651491857247890653210),(876,819735405792378934),(878,837749804301860922),(880,864771402066083904),(883,120960977576075),(888,1008886590141939808),(894,136905574080728),(896,14056981996249688064074),(900,1135006073687965820),(908,136903694753961),(933,1585335794821455960),(974,1026919682631098536),(1016,105562780344367),(1017,1504264404458881094),(1018,1657386792259428400),(1024,3383599),(1025,11585361481450796834863),(1031,123154966773809),(1032,1441214007528063023),(1033,981870488190722141),(1034,864776897878794299),(1036,12765561280206010277917),(1037,16644751542),(1038,92919940644918),(1039,11142315338119512449038),(1041,118209782169742),(1045,9664208945),(1046,139104596893867),(1048,1121523864993988761),(1051,963850593868234838),(1053,3514721),(1054,4169401060404111015983),(1055,37782510941179012280967216),(1056,29319845686888028321480733),(1057,2951812344557387202574),(1060,3383643),(1063,3416379),(1064,13356005721448725102683),(1065,1134987379708313724),(1066,9335079445721964413122),(1068,4169256925423617753102),(1072,16980418780),(1073,138555109851260),(1074,3122240455364105195389349438561857214248787978),(1075,117660630564928),(1076,3547439),(1077,193528878473313),(1078,138552827887740),(1079,990912328974688403),(1080,3416445),(1082,136354475982944),(1084,16980418748),(1085,136353804664890),(1087,118207567044691),(1090,1139516821147631770),(1092,2892079),(1095,7932924192900087103622),(1096,102814740168794),(1098,136352328237120),(1099,136354475720800),(1100,123157516910679),(1102,2398346971951317434382),(1103,3383631),(1104,2892111),(1108,118207835914375),(1112,3481969),(1113,1139516821147566234),(1114,1135030266030686301),(1117,1441187618644942865),(1118,2398328957552807952398),(1119,34156139382775536758947882),(1125,2398346971951317467150),(1127,1008926723457204320),(1128,1445717610041507888),(1130,120960977617083),(1133,6936768500368373817357),(1134,139102985756733),(1135,1135026963334570077),(1136,76471716269583697118838918),(1138,139104597278924),(1139,79169199677487),(1140,14020088508102268911676),(1141,102816283836459),(1143,13577366650333239574576),(1144,68917073748282960992985282),(1145,7084252354570109820987),(1146,118211594215559),(1147,8412710711340798935190),(1148,8412728726839155589314),(1149,9187505493132019597506),(1150,100616455241779),(1151,1116998273120706712),(1152,7084387452663326171179),(1153,8412728729038447247554),(1159,869297544030929050),(1165,123617277192009961460531234),(1166,292766964282376209),(1168,120410617782426),(1170,1121520016703504534),(1172,13577312604388730609711),(1173,1441220604597829661),(1174,124806851911818),(1176,120409141239986),(1178,4169401060405654667278),(1179,13356005721448725102666),(1180,12765709902292852490266),(1181,3579082731499056414746),(1183,13577312604388260847663),(1184,436897547735875654),(1189,118761685926023),(1190,37783101309046965024546833),(1192,4464548965583463874585),(1195,136903694672041),(1196,1121520017039089872),(1198,29319808829428677921341469),(1199,120410617757883),(1201,11584848044703789326362),(1203,102816485294234),(1210,184174707966032),(1212,819754099772031030),(1214,1558330689396105298),(1215,76473561164708137047490754),(1216,9187505488733838868674),(1221,981904030141407378),(1222,11544125583),(1223,4169450585156269506577),(1227,1589821252104241226),(1229,4169446099150908645405),(1234,9298140903431966556219),(1235,3579082731499056414794),(1236,14020088509751939129436),(1238,842273196279382070),(1239,508960090112999438),(1243,4612208489316651565116),(1246,103916131229846),(1248,968376736504135827),(1251,7121294495598012334134),(1252,1139544860908806301),(1254,32342123342433154566053902),(1256,1657386792259166225),(1257,76472970792326687394119834),(1258,13577366650333239771216),(1260,58639839069354975732777094),(1261,1360178899908419598),(1262,4169432579004432842800),(1271,118761685926041),(1272,9335079443521531822237),(1274,2744641),(1275,2398346977998698528794),(1277,9298023808193931870364),(1278,508966138500882520),(1280,118761685434503),(1282,74960559017599351705911430),(1283,101167351947411),(1289,14497276039),(1293,118761685704839),(1298,1441220604597854256),(1299,1139547610493149365),(1301,9187523508080217874633),(1302,1139547609687875765),(1307,1441187618846277661),(1311,76473561110659443088392348),(1313,15369437304),(1314,11806425149669825175577),(1316,986406528176316550),(1318,8412701704141543784598),(1321,139102919409821),(1322,100615448510550),(1323,824243403734728790),(1328,1657386792259026961),(1331,1585335794821431325),(1333,1504264404458881038),(1334,105559626489920),(1336,120409074057386),(1338,103366643785867),(1340,864790096045736000),(1341,864793943195304000),(1343,995415378779332754),(1344,120410617364618),(1345,693636815651946630),(1347,193521630584920),(1349,9150566928848098377817),(1352,1504261105521393734),(1353,1504261105521393678),(1355,968374534997622918),(1358,968374534997680271),(1359,120409141239978),(1360,136904567431383),(1362,139104597016748),(1364,968374537212289166),(1367,9187577554575019221164),(1369,1117015867252736089),(1370,37783101309056311880015901),(1371,14295900304),(1373,6752183951195412414550),(1374,1008889886528970839),(1377,873798944500670602),(1381,1008925627905581208),(1384,4612208486566060294173),(1385,199567870754904),(1391,37783101309056312416895005),(1394,1657386792527601681),(1395,114852565058373786924490781),(1396,13577366650333239451665),(1398,1121522214183026840),(1405,1445714861195280458),(1407,1026919682631073959),(1411,4612194984015663169596),(1412,68915671624569631903293594),(1417,102814740168816),(1420,3772978839979452278384916831936566),(1422,968375087236694151),(1425,1121521114201645228),(1426,12766281925968196763674),(1428,684615870421245976),(1431,98967590600810),(1432,864770297587687439),(1433,118761685377159),(1434,11142315338119512449041),(1437,16644874295),(1439,837769589873303595),(1440,67707889381477186628796509),(1442,16644489322),(1443,12323244746403310125070),(1446,4169450602750603173935),(1448,1441214007528095791),(1456,12987070839973862924305),(1458,176479200354396),(1459,12765583798204147130397),(1462,193528610037857),(1464,9298140877039728304144),(1465,1134992875521056829),(1466,136354073067610),(1467,14020088509750865256508),(1469,138555109589116),(1473,972895726676861066),(1474,950361788171845811),(1475,16643866711),(1478,11807051200046479900719),(1479,136349106462736),(1480,436899746356256785),(1484,14362787952),(1486,98967590600816),(1487,1135026959979126877),(1488,8744752048584893407279),(1492,117660630065216),(1493,12359881541468409315402),(1497,1116994970222714923),(1498,139104597057717),(1499,102262097961003),(1500,623978000163466346395756265486),(1501,4543616315732389673539115950669871),(1503,136351924568119),(1505,963869287847886903),(1506,237499880914958),(1508,16644489328),(1509,16644751472),(1512,136353804320784),(1517,1134992875521319005),(1518,9298122867041077305433),(1520,136353804419100),(1531,118211594215574),(1538,1135009369000632363),(1539,1067474072664383642),(1543,16643940464),(1545,869298094524932263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575397 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a62b080a90e79 0x150c18a816902bd 0xac44bc80a90aca 0x1b641a1872b078e) (w 0xf74437834703fa 0x28b41fc87350006 0x2a639c872f1302 0x2a4399842f0039)) (q (w 0x1adc1fc8735047a 0x132c0e989a8803b 0xc0a3872b0e76 0x1cac27e89c68153) (w 0x21c439e81470152 0x185c2eb86691162 0x299c30f86150c32 0x1cd400e8743087e))) (q (q (w 0xc35b83dd07f2 0xfe429e401d8a7a 0x199446e84ba8153 0x301c2b541478cd2) (w 0x9bc13a82850192 0x18542c0814709de 0xc59f8a870c3e 0xf7439787390c8a)) (q (w 0x2b7a0a3c73b0e52 0xf740a38743052a 0x2a439a801d0e52 0x1ce439789810d6e) (w 0x51e39d853d07fa 0x1cf40a3899b0e65 0x1cd400e87290e76 0x7613086b70152)))) (q (q (q (w 0x2a629e83f904c1 0x27320a3c1e70651 0x12bc1be416980d2 0x8f622e856e83a7) (w 0x1eaa12fc25f0ec9 0x73c468426f8b76 0x224286427596a2 0x22621480750a72)) (q (w 0x1ce4044827d11a9 0x24844c085508653 0xd0e39c827d0e5e 0xdf639c80f10111) (w 0x94447a80290959 0xa613e87390a1a 0xa436c85010655 0x22403a81f90686))) (q (q (w 0xca41be83bf0e72 0x2cc13e85b88053 0x1d407586d880eb 0x9f42a68421009e) (w 0x9c42818146809f 0x1d0c3948295136e 0x1adc0b880c901e2 0x9f4226864507be)) (q (w 0x2a1c30f8581084e 0x1ce402788f10e6a 0x1c2a03ac3dd0e5e 0x22cc2f6872b047e) (w 0x168419d850107d6 0x3e423680f1074a 0xf0c1e586d70e6e 0x227c30f85d706ee))))) (q (q (q (q (w 0x23c439a8a870c2a 0x1d0418c83dd0e5e 0x13c03a82fd07fa 0x24dc39d41478e72) (w 0x39c3a183a50676 0x120c0a386b708a6 0x2a1c30a86690052 0xf7439788f10e6a)) (q (w 0x1c2a073c739009e 0x120c39d84c70322 0x2a1c30a86690052 0xf7439788f10e6a) (w 0x39c3948739009e 0x3bc04d40e78e7a 0xcec0b880870166 0x1d417e88f701ce))) (q (q (w 0x1ce4027827d0e7a 0x13c25283f4809f 0x260405c40298052 0x1ce439785290a7a) (w 0x2a1c136872a809f 0x15ac39e82850576 0xf74529846106b6 0x13c0548735003a)) (q (w 0x2d1a027c7430e16 0xde403484791142 0x45c33940758e16 0xf74027873300ea) (w 0x7600e80a90e6a 0x10ac0e882670e55 0x186439d88b111de 0xf7439e8377150e)))) (q (q (q (w 0x7438580a90e6a 0xa744798772803b 0x125c28284f0809f 0x148c27840758922) (w 0x16f2043c4970922 0xc1404387d10a6a 0x125c24884f10a0a 0x21e0ab815902a6)) (q (w 0xa34145823d0fa9 0x125424b8301050a 0x124424781928153 0x512073c307092e) (w 0x1c243e384cb058a 0x2a843e885230b7e 0x2a410d87810de6 0x5640a98a790ea6))) (q (q (w 0x39c3e5808702ae 0x29e43e5866f0006 0x21e0ab815902a6 0x16f2073c1cf0f95) (w 0x1ce459d8aed0812 0xfec4f74087810e 0x125c29184c2828f 0x2a843e88491010e)) (q (w 0x5640ab8bc3010f 0x21c03a417182a6 0x1ce40a9815902ae 0x21c282407582e2) (w 0x21e0ab815902a6 0x79c00181e90f8d 0x2a416785cf0b82 0x21c2ca8a790ea6)))))) (q (q (q (q (q (w 0x54c03a815902ae 0x1d4073800280eb 0x55c0ac815314f2 0x21e032853280eb) (w 0x5642ca8b850485 0x114c2df81928153 0x5642b288790582 0xc1c0ab84970922)) (q (w 0x100457640e7892a 0x8d441e41718b7a 0x54c53c85231486 0x1d43dc815702b2) (w 0x39c00184270f96 0x5c43e840e790c2 0x1ce429685270f3e 0x1f1c17a800282e3))) (q (q (w 0x29e43a980e70e12 0x1ee40ab815902a6 0x20c2073c7cb00ea 0x21e43ea419384b2) (w 0x22c45a8842b050a 0x2a1c30f86190bae 0xddc3e385bd07ba 0x124427885230fa2)) (q (w 0x39c03a87b9092e 0x55c0ac815314f2 0x10b42b940758f96 0xc03a817081cf) (w 0x60c29580a880eb 0x1ce40ab815302b2 0x11ca054c0750026 0x10b41ee833f132e)))) (q (q (q (w 0x1eb42de87c706ee 0x1e7c3e8838d0986 0x14ac29685270486 0x4c39c84970922) (w 0x54c054870900ea 0x2a63e5815902ae 0x149c3cf8aa10fa1 0x1d400987390a5a)) (q (w 0x11da03ac0a90f72 0x20ac16740a9932e 0x13c14e874482a7 0x1a045b88476809f) (w 0x1d1455a877282af 0x1aec3b3876b0eda 0x23bc2348b6082b3 0x1d418441718702))) (q (q (w 0x79e03a88548307 0x23e20fcc0750c89 0x1d447d423d80ea 0x3e03a800e847f) (w 0x25fa004c0750011 0x1d44c0424380ea 0x4b603a812c84db 0x102a072c07501c9)) (q (w 0x1d44f8429d80ea 0xb0603a89d28577 0xe12162c0751499 0x1d41ef430180ea) (w 0xc1e03a8b08860b 0x9a184c07509ad 0x1d4286402780ea 0xca603a85128633))))) (q (q (q (q (w 0x6d2195c0750f39 0x1d42a841b580ea 0xdf603a89028687 0x2bfa123c075048d) (w 0x1d42be438580ea 0xed603a83b4878f 0xae20a4c0750291 0x1d40f542b980ea)) (q (w 0xbde03a82f683d7 0x15a07bc07501ed 0x1d4088405780ea 0x22603a80888223) (w 0x33a03ac07511e1 0x116c3de40cf90d2 0x4c3b380030976 0x158c241852d0e6a))) (q (q (w 0x8d413683c30f36 0xe4c3bf84ff0a92 0x13e41b084c90f76 0x12641df43df8a22) (w 0x1dfc1ef84b70306 0x144427c83610e9e 0x93401384d287bf 0x14b43ba402782aa)) (q (w 0xb7c16e81788817 0x63414b810682f3 0xb2432082cf05a2 0x132c31c86690bae) (w 0x1b8c17082dd126e 0x41e2938789039e 0x1df40c6c1250cf1 0xb6c1b887f300d2)))) (q (q (q (w 0x3941a1429785ba 0x159401883f1089e 0x17dc31984c10992 0xb6416e8393052e) (w 0x41c3ca429785c2 0x1dd43c28107852e 0x14ac293852d0f22 0xfc63c487110ebe)) (q (w 0xb6c3f981270ef9 0x24dc3c2442985ba 0xb742fb8633089b 0x1e24214878905c2) (w 0x1e4414b87848853 0xdc3c4852b0a4e 0x1c441f884290f2a 0x6bc091867887e3))) (q (q (w 0x1d1c3c282970f2a 0xfc429585270f22 0x1c4214bc7110f12 0x1d7c3c28789020e) (w 0x14ac2938791052e 0xddc4ba41078816 0x109c223877d0fe6 0x1af214bc2dd05b6)) (q (w 0x24821f8c0d10236 0x9f416c823d1492 0x107a11ec1070e5a 0xb5418885cd06fa) (w 0x9f4258823d07ea 0x8f6083872d05b2 0x24da16ac5250f21 0x1e5413b878908ae))))))) (q (q (q (q (q (q (w 0xb7421384470892 0x1cb4009875f05c2 0x27da13bc785020e 0x33c2fe440b8516) (w 0xdcc180836b0cf2 0x73c16e82db0902 0x4c3af82d90f12 0x1d1c0c881070e5a)) (q (w 0x3bc21180510ab6 0x1cb413b841f0736 0x33e3c28711020e 0x175c02b8a250f29) (w 0x131c29286390f22 0xb8416c82dd0322 0x41c39680130ebe 0x3c432d42778e22))) (q (q (w 0x9dc3a381f50603 0x1cb4009875f039e 0x1c4411e8775020e 0x33e3c480cf0f0a) (w 0x1af43c4870115cd 0x109c22384490f2a 0x4c3af82e105ba 0x9de3c281070e5a)) (q (w 0x1cb40fa83470601 0xeb43ca4301820e 0x445f84c90996 0x131c31c88690376) (w 0x73c18087470322 0xbac17682e105ba 0x1cb4009875f05de 0x1e443c28711020e)))) (q (q (q (w 0x14943c8823f0f12 0x1dd416c8277019e 0x112c09640cf847a 0x132414b83ac847b) (w 0xb8449b84c10f2a 0x1df43f985f70c66 0x1e1416d82dd019e 0x1e243ba85250f22)) (q (w 0xa5c524842084ef 0x18cc3c289370f2a 0x1df43f984b10bee 0x1e2416d82dd019e) (w 0x9f4083872d05c2 0x3c423f40cf84ee 0xa5e292877484ef 0x2a616f82dd0151))) (q (q (w 0xdcc3ca8bab06d5 0xb6c1fc8959018e 0xcc3c482e105ba 0x31c3ca42d9819e) (w 0x250405483dd085a 0xcc16c877d06ee 0x1e243bc82dd05b6 0x242054c0cf0f0a)) (q (w 0xb7416d877d06ee 0x30a048c69b0f12 0xb2c20c82850192 0x18e431b85d70c1a) (w 0x2440168795126e 0x13dc11a82591646 0x1dd404584a70e22 0xb8416e87850152))))) (q (q (q (q (w 0x1de4009875f05be 0x41c3968789019e 0x113212cc2d50153 0x32420c860b0c6a) (w 0xb7c17082dd08fe 0x1e54083872d0f12 0x1dd405a80cf0ef2 0x966083872d04b2)) (q (w 0xa5c08380b50e59 0xeba165c0a90f22 0xac412e42d5894e 0x8ac28a85cd070a) (w 0x5f412c816b05aa 0xb2c1d781f5045e 0x1e4414b81070e5a 0x45404840a98152))) (q (q (w 0x32435e88230eea 0x17dc304841916ce 0xb7416d877d0fe6 0x1de4054874705be) (w 0x41c3968789019e 0x33c1f887788123 0x96604880a90e8e 0x17e41b5837b0319)) (q (w 0x24412c84190c16 0x1de416f82dd05b6 0x1062048c789019e 0x17dc30482df07e2) (w 0xb6c048806506e2 0x1d1c067877905ba 0x31c3c842598152 0x1a6c10b83dd07de)))) (q (q (q (w 0x1df40bc8795022a 0x109c06886bd04b2 0x17dc30484130832 0x1d1c048806506e2) (w 0x33c3bc87890152 0x24616f82dd05b6 0x76c03c80bd05a1 0x41c39680130ebe)) (q (w 0xdc42fe858d0bae 0x25043c482dd05b6 0x1a6c08b867906f2 0xb6c411811500ca) (w 0x1e6083872d05ba 0x23d4015858707b1 0x36406b84390b9a 0x2d404880dd01b6))) (q (q (w 0x1e603c81070e5a 0x1e4054c5290ee9 0x24203cc77d0122 0x286c04340bd8a52) (w 0x73c2fe83dd00f6 0xb7416d87f3042e 0x1cb405a80130ebe 0x21e3c48711020e)) (q (w 0x1e243f989f502b5 0xb6c04387470516 0x1af405e877505ba 0x1cb4009875f00f2) (w 0x1e2203cc77d020e 0x4c3af807b039e 0x2a2043c1070e5a 0xdc42fe8087016a)))))) (q (q (q (q (q (w 0x41c39682dd05b6 0x1a40c640878122 0x1e63888079010e 0x644062856b0ee5) (w 0x1d9c09282b4810f 0x171413d85b30123 0x21c14282730da6 0x10440c8833f04be)) (q (w 0x1d8c142841c810f 0x21c2138033025e 0x1dcc35d833f0822 0x242043c191018a) (w 0x18dc434860d05e2 0x21c264837f0c72 0x22043c6bb067e 0x2bc16240098a32))) (q (q (w 0xe640c140918746 0x2f607888a88153 0x2cc062c0710225 0x45c54140cf81e2) (w 0x2ac06b800d000e 0x13e406d8b7281b3 0x30c27a8199035a 0x14b45e5873d04ba)) (q (w 0x1d5c14287a30a52 0x260138008820f 0x9e21380c7173d 0x4be1ee842d134d) (w 0xe4c4e48813134d 0x2f240adc3dd0f62 0x2804235812f0fc6 0xc5405983db071a)))) (q (q (q (w 0xcc3eb87b1067e 0x5e61fc8bc8825f 0x2804235812f0f7a 0x45c342412f8166) (w 0x10b41038b910d96 0xb342418afa831b 0xe3414284c90642 0x56c28880310726)) (q (w 0x1db411b818d0fc6 0x1cf420086ab07ba 0x1f5c19f80330006 0x48c342415b8f62) (w 0xc08c88131722 0x6363d887d7067e 0x1ef45e4815b82b6 0x3cc07a8620835b))) (q (q (w 0x3d6295873c81e7 0x1e8c1d180b70589 0xb340ba8200816f 0x76e2eb8581059e) (w 0x14ac29480b70e79 0x1e8a05bc0eb001a 0x80629680610ab2 0x3ac006839d1501)) (q (w 0x116423a40b7816e 0x2a4c3eb42078f7a 0x14ac2008558842f 0x96639e8b990076) (w 0x34003811d1505 0xf8419b425f813e 0x6c43b687571026 0x2f2a14bc7e10026))))) (q (q (q (q (w 0x87414b87bd028e 0x23c58980d7011a 0x1c05b825f0192 0x802046c259013e) (w 0x204c23a409f8a56 0x51e11b88ba81af 0x8063de845901ad 0x96604f80d90e79)) (q (w 0x97e24384fb04d1 0x80406b887f16cd 0xa5e36587b10f7a 0xc15acbb71239) (w 0x1db413581b10d0a 0xa5c09282590026 0x6c42e3860d1076 0x23400980ab0eda))) (q (q (w 0x96436580d104d6 0x1cf212cc0b70f62 0x24a04fc259013e 0x1d5c12cc0e90a56) (w 0xa144ec4297813e 0x3a40068015000e 0x652165c09f0eae 0xd8c1d985ad0682)) (q (w 0x70c06b82b707ba 0x173c2ea88011076 0x45c40982cb059a 0x57445e87f1038e) (w 0x93c4e08021046a 0x19414b873d0026 0x1c05681130006 0x1aac05b87b10f92)))) (q (q (q (w 0x27c3ab80e9011a 0x11fa046c0790f7a 0x1d5c07480ab0a52 0x15c404687a3013e) (w 0x1cf2046c08d0f46 0x1e8c2968529033a 0x2e0a06bc09f0eae 0x44c0928c0f07f2)) (q (w 0x3406b80ad0126 0x23404f875701d2 0x24e03c8864811b 0x178a04fc0790881) (w 0x1e42cd40d780f2 0xfe03c803e832b 0x4020a2c0790289 0x8d42a3407980f2))) (q (q (w 0x11d430f85d7059a 0xef415588130eda 0x4061c982850566 0x28fc1e186fd077d) (w 0x404288839308de 0x1db408382cc833b 0x1044019826b006e 0x175c0ce8329046a)) (q (w 0x144421384750c3e 0x10443c587e30202 0x134c0d484928203 0x32411a827f0506) (w 0x1db40838517059a 0x1cf400981f50116 0x104413587a30a5a 0x185c30f85d7085a)))))))) (q (q (q (q (q (q (q (w 0x1aaa083c1010e96 0xb342978237023a 0x1bec3e481a302a6 0x126455741538796) (w 0x140c0a9876d054e 0x67629882850aba 0x56c2a4838707a9 0x56e00984a50932)) (q (w 0x2dcc07186690349 0x6740ad876d02a6 0x1044298812f0fae 0x38e241842d0aa6) (w 0x1db20a9c33f0fad 0xa8448d86cb0256 0x12140b786270bb2 0x62c0cb84c70656))) (q (q (w 0x1f5c14086fb0f92 0x54c5c886850cd2 0x24e40648003085a 0xc842818b77050a) (w 0x18840a989a7071a 0x38c221822b025e 0x187c2eb842d0822 0x185c43886151092)) (q (w 0x38e08381010e96 0x223a080c4110319 0x8cc1ec804d0056 0x7d41cf80b508fe) (w 0x11dc2c980788057 0x185c307892b059e 0x145c20a86cb0ba2 0x156c14280c901b6)))) (q (q (q (w 0x1f8c216802b09ea 0x1f240fa8033018e 0x4041ee876d0df6 0xae1c684110406) (w 0x1a142eb81171719 0xcfc2098b910c1e 0x8dc1c680030fae 0x31c3f1842d0e7a)) (q (w 0x80c01583dd0066 0x4043b686ab0822 0x103c50d847c8057 0x14040c687bc809b) (w 0x1e65898281024e 0x9b43de89210319 0x2e7438c83d107f2 0x1e2c5e48079054e))) (q (q (w 0x6ac04686210026 0x3cc18c40799626 0x49c08087bc820f 0x1e603c81070f62) (w 0x40603c80f1025d 0xc62095c12f00f1 0x1e4080812b0166 0x2f625480bc80f3)) (q (w 0xf240a782650a9d 0x9b42b6834313f6 0xa1408489510fc2 0x29c454f89670d56) (w 0x1e43b6878b0146 0x41c12889210f7a 0x156c13e8421084e 0x3cc05b86210a02))))) (q (q (q (q (w 0x1d408840b7817a 0x2cc58988d51242 0x1d605b827d0f16 0x9f403a85b9020d) (w 0x20744de826880eb 0x7d4119825d045e 0x1f8403c8bc90a4e 0x23403a812f0c42)) (q (w 0x51a05bc3fb07f2 0xdac34285fd0bae 0x2f244ac83730706 0xcc39e833f0006) (w 0xc4402687d70306 0x1e43b6878b0d56 0xf6418580750f62 0x48405b83d7072a))) (q (q (w 0x2a4408e8102809b 0x10b4209860b0bf2 0x38c063802b0fc6 0xcfc019830b0f7a) (w 0xf641eb838d0fae 0xae03a87b1009a 0xac5e481f50a35 0x2de03a812e8057)) (q (w 0x2dc5e48b1308fd 0x1ec401583dd01c6 0xae02687bd00ea 0x13603a81790359) (w 0x17ac5c689f51525 0x1aac11b81250236 0xdcc3eb80a30e7a 0xcc06387b112b2)))) (q (q (q (w 0x33415b85fe816f 0x21242c8883b0826 0x2dcc2e785d10baa 0x1a1408b86cb171a) (w 0xfb43eb833f1722 0x28c355823707d2 0x2dc3de842d01c6 0x1345e480c70fc6)) (q (w 0xf2c3e4873d0006 0xac3d880790eda 0xac05a80750066 0x136290825c8057) (w 0xed203ac0131409 0x25343394079821a 0x21b458c873c816f 0x2e429688670532))) (q (q (w 0x1ca405b8742817b 0x2de39e873b0e56 0x11f2066c27d0841 0x218c0be89c108d6) (w 0x38e10482130e12 0x38c47f80a105a9 0x38e3ae84bd0026 0x7d427584f3045d)) (q (w 0x22c2a283d881e7 0x214c14784db09e2 0xebc23f80ed01d2 0x133a080c26b01c6) (w 0x13cc42982af01da 0x7d400980ab0162 0x41c13b8100820f 0x38c12682570e12)))))) (q (q (q (q (q (w 0xc5c2d740e384d6 0x3b4141818b0006 0x3cc0ae8853050a 0x38c1dd84f709d6) (w 0x38e009877303ea 0x18b2080c27d03dd 0x24043b540d781ae 0x4362948836820f)) (q (w 0x2a1c10283250079 0x173c30a82cf05a2 0x4461f982a8807b 0xbe41e585350475) (w 0x60a097c5270257 0x161c1ed41478622 0x73c193415387b2 0x5e620080c682b7))) (q (q (w 0xa620c6c1b309b1 0x2b41eb419d8026 0xbfc1a141a38746 0x24840d2c26d01ee) (w 0x1e1c295827d01e2 0x6b60ce80130e76 0x14ac03081f10685 0x14ac04481110367)) (q (w 0x1cec0ce81ad0eaa 0x23ac0e141ad8026 0x14ac11a821f0a3a 0xc7c00c833c8387) (w 0x2fc0608097012a 0x1bdc14d89350386 0xc08f86a90f8a 0x227c30f858f10d2)))) (q (q (q (w 0x1b2421784770c2a 0x1ebc009873b0232 0x660d687d706ee 0x25603481230d05) (w 0x14fa00cc0030032 0x3b420a8647071a 0x96425280190192 0x10bc23b86151092)) (q (w 0x4c39d81190d92 0x6743eb83770f5e 0x8c1cb4019835a 0x32406281130d06) (w 0xc541ed838d1276 0x87c04940978166 0x44c341806503ae 0x1aa43e286f70246))) (q (q (w 0x4c39d8003023e 0x10bc23b861f0b1e 0xf743eb83770f5e 0x6743c3826d069e) (w 0x2cba01cc039035a 0xaf425682851826 0x140c2a2854316ee 0xf4c2b383210fba)) (q (w 0x191c076803907a2 0xc00c8443012e 0x11dc30b887104b2 0x14ac08c86c9085e) (w 0xddc3d780130e76 0xf740d6819d0fae 0x1a0c03281d68033 0xc076812302f6))))) (q (q (q (q (w 0x24ec064865a8073 0x25c1ed838d069a 0x88c01c8647062a 0xc1ee8019013a) (w 0x464364842f04b2 0x4c39d852b0fae 0x660d687af033a 0x2cbc32382a714e9)) (q (w 0x6438c8a130aea 0x1cec295819d04b2 0xa5424440198026 0x26402e86c901a2) (w 0x4c0fd87550222 0xc2c1ea838d12fa 0x227c42480950536 0x191c3ee86150c2e))) (q (q (w 0x15d40638477165e 0x9c38c8a130ab2 0xddc00c875500c2 0x1cec29580330fae) (w 0x1ebc001811f0026 0x4c5a281ad033a 0x9e0ba80588033 0x31c2b684b703f1)) (q (w 0x16614482ce8073 0x1cf202ec4530d89 0x1ca435b873b037a 0x256143806a8127) (w 0x138a04bc1c703b5 0x137a01ec377007a 0x11da04cc48b091a 0xf204ec3750876)))) (q (q (q (w 0xf62e780590c82 0x16609a81bb0df5 0x17205fc42f0af1 0xd6c472405d888e) (w 0x446146889c8183 0x5e20bac52b0039 0xff451541798066 0x396072803882f7)) (q (w 0xbf417f83fd0685 0x6b618583f4833b 0x69613e83b90349 0xf5c1ec8399028d) (w 0x6f6185815e828f 0x2984238815d095e 0x643dd41c38382 0x1d745b087568033))) (q (q (w 0x5c20e3c74d0cea 0x18411d41d783a2 0x2e142b341ef8a5a 0x9b403541f1890e) (w 0xb5c27c83610a5a 0x13fc2b68aaf05a6 0xe4c2aa81f10932 0x14ac01d80130312)) (q (w 0x19b40d780028313 0x7920f8c6b90da2 0x23a40ec81d5053e 0x21c44ea88ef0b92) (w 0x11dc30c86171162 0x19d4265843f0702 0x7563a886db0eba 0x18c3db80ef0201))))))) (q (q (q (q (q (q (w 0xda455a88531336 0x18450985590006 0x1ac29881f103aa 0x62409181190a5a) (w 0x18e29580190076 0xcec3d880ef0749 0x18840c88b910b06 0x2f6c0308a130006)) (q (w 0x1d5c34286cb0fc6 0x14b40358063011a 0x14ac0c481230232 0x2eec3e140638032) (w 0x48c001880f0312 0x64031874f0f7a 0x1b2432987ae80c7 0x4c39d41018fba))) (q (q (w 0x3f4139418980c6 0x20ec07d80770966 0x16c42da884f0b16 0x1a439e81d1103e) (w 0x46435b8003167e 0x19cc1bc81890e52 0x4c03187350246 0x14ac0d281fe80c7)) (q (w 0x18e093806281f7 0x13a07ec1170ced 0x3740da41898236 0x7561968756836b) (w 0x8f20dec15d0379 0x4dc02c41d985fe 0x4de2f5821680b3 0x2efc02b83f903fd)))) (q (q (q (w 0x7963a4852b0436 0xeb20f8c0dd0199 0x1754264883b10d6 0x13e20fdcb5107fe) (w 0x7ec14285111742 0x1d142958bbf03f7 0x1d3c001875700c6 0x10b40f8874c8407)) (q (w 0xffc5a6804f084e 0x1d74265852d0172 0x14ac10d874f0406 0x1d5c03187450eaa) (w 0x7960f281f18006 0x25641b981890cf5 0x14b405c81a50066 0x1d7429384cb0eb6))) (q (q (w 0xc0e781f103ca 0x1d543a4852b0436 0x6263ab80630e8a 0x1a41bd84bf06d9) (w 0x2cd20f2c16115ca 0xe401941f183a2 0x14b403080b9018e 0x86c2aa81890436)) (q (w 0x1f0a101c03b0a56 0x3f40ac415b82b6 0x62453680fd835e 0x80c3b9876b0eda) (w 0x85e00180630ece 0xedc0dd80d704f1 0x12cc2668801064a 0x1fd449f803d150e))))) (q (q (q (q (w 0x3014164861f0c96 0x6243ee87070fa6 0x73c01d85310406 0xfa06bc003042e) (w 0xc9421b8b9f035a 0x12cc04e8061107e 0x20ec3fa8377150e 0x17543e2889f1162)) (q (w 0x289419385cf0ba6 0x73c29680b901ae 0x80c0c4852b0436 0x1fa01fc003042e) (w 0xfd40d9849b0742 0x1ec4044827d05ee 0x18408b86cb0b06 0xc9c473852d0172))) (q (q (w 0xfc3f187d7176e 0x80c0c4852b0436 0xfe00182170076 0xfc3de815b0f75) (w 0x85c10181890006 0x1f740f2868a807f 0xf041e287ae80ff 0x1524281807f064e)) (q (w 0x227c4008463095e 0xb3c2e988b10b9e 0x22409b87b08113 0xb3c11b85cf113e) (w 0x46c3f8804f134a 0x4841b98055024a 0x15c0d2803312b2 0xec03081ef0172)))) (q (q (q (w 0x86c03180030a5a 0xfe01f81890a56 0x1563d783570cfd 0x2da030c30303b1) (w 0x1cf403186730702 0x18c0834089807e 0x2de0ed861e813b 0x31a04bc0970c3d)) (q (w 0x69a06bc98b14fe 0xc32083c1f7073a 0x34e06981430282 0x18c36e82450de1) (w 0x16bc1918000826f 0x64413a84330862 0x1b2426588e90856 0x60e786d10d86))) (q (q (w 0x20642ae838f0105 0x20e3d78101078a 0x4060e081bd06dd 0x24a0a0c4b702f5) (w 0xfc3a18089022e 0x109c27786648113 0xa2c420873303d2 0x19cc08b86b71336)) (q (w 0x170459f873b02c2 0x1b5c394803d1002 0xc315853b039e 0xfc39e80630e56) (w 0x10e455482328127 0x6ec0df815d00ca 0x73c01e88011766 0x148c198875b0e06)))))) (q (q (q (q (q (w 0x24c05a800300c6 0x108c1d180de8287 0x10340fc88230582 0x210a06fc3cb065e) (w 0x1aec08b87f11662 0x37c3b2899b067e 0x29b43a2876b013a 0x37e05a85ab00c6)) (q (w 0x37c3b980fd0ed5 0x18c3a28a6d07ee 0x37e0a180930006 0x108c1d1804b0135) (w 0x27a0adc1f90582 0x3e41db83550aae 0x11e423b84e10546 0xda45dc8133113a))) (q (q (w 0x18c21c8a9d02ba 0x12bc0c980990822 0x1ec325861f0fea 0x2924411815b00ca) (w 0xcbc1fb80b50b56 0x37c0e7803f0796 0x2440a180030126 0x24604983f71492)) (q (w 0x2d421c84ab02a5 0xf5c1ee832c8133 0x2d4503808f046a 0x3e65b6862e813f) (w 0x19403d85fd0c3e 0x2641bb809f1046 0xbca04cc1cf016a 0x2d945a8409f80f6)))) (q (q (q (w 0x50e03188b5009e 0xc06f80910131 0x1ea048c4d50126 0x2d40328a9d0fe2) (w 0x37e0488c0e8133 0x56c3f881110fc5 0x29244118065153a 0x18c3b6878b007e)) (q (w 0x1f2088c08d0eae 0x32402185c70afe 0x45c41188151026 0x1db40e288e7153a) (w 0x27a021c0b5011a 0xc6a0bdc3690bd6 0x2574036860d07da 0x204c064889d0b8e))) (q (q (w 0x45c41188150d96 0x7c021817b153a 0xc2c25181930d56 0x188408887b102a6) (w 0x10e40ae83f70b56 0x1f2437d8003016a 0x2343ab80630eda 0x135404980df0122)) (q (w 0x5741f382c4803f 0x56c3e1828d113a 0x1d3c467882300ca 0x2d403187670efe) (w 0x27a021c03f0e6a 0x73c1b4868100d2 0x6443dd40918f7a 0x1b14137828b13ee))))) (q (q (q (q (w 0x54c18580908127 0x10c04980d9022e 0x148c3e083f70b56 0xfc39a874f016a) (w 0x1ef40318767039e 0x7e26a8003003e 0x1a643b28115010d 0x1dac1ee83ef0b2e)) (q (w 0x12c45244043816a 0x1d94048c27d0632 0x7c433b8117010e 0x10c543861f10d2) (w 0x1cac3b880b50ed6 0x10e01f80630e8a 0x24e315853b0e81 0x5cc12440d9807e))) (q (q (w 0x200400d81bb004e 0x17745d9803d0b4e 0xddc29d875b0e06 0x7c01f8043039e) (w 0x24200dc3cb0006 0x2cc44e64027816a 0x10e04381170fe2 0x29b43b580270eca)) (q (w 0xfc03187450e56 0x2260fd8088810f 0x7c00180870036 0x71c41f80548123) (w 0x17f430f864b0526 0x45c0f6806900f6 0x9c1bb81fb0286 0x21c0e78091016a)))) (q (q (q (w 0x7c00180630036 0x15603180950037 0x1034043c06f0225 0x142406240918dc2) (w 0x7c433b809102d6 0x2a1c30f88690b02 0x1dac083803907ba 0x3f43b940918ec2)) (q (w 0x7c3b5809d0122 0xfc39587450006 0x24602a806314da 0x10e03180430e89) (w 0xc00f80958ed6 0x14a04ec06314da 0x69c416805b0836 0x7ac51382270292))) (q (q (w 0x193456584b711ca 0x5641c980390612 0x7c433b811700de 0x1a6419c861f10d2) (w 0x2ac05086e1081a 0x1d94048876b0162 0x1cac5368055013a 0xfc03187450ec2)) (q (w 0x6c0358003003e 0x15600180d900a7 0x1ec034811d0ce9 0x7540bf86250c3e) (w 0x73c035875b0ce2 0x6c029805506ee 0x3244b1405b8006 0x5840328113042a))))))))) (q (q (q (q (q (q (q (q (w 0xf440085c1103e 0x14943818bb30fb6 0x14c035805b039e 0x2e1a02dc0030036) (w 0x81414480bb0322 0x175c4348b5100b2 0x8940bf861f0916 0x2841f2832d150e)) (q (w 0xfc02a837700b6 0x14c0e7801b00d6 0x7c04440558006 0x16e02a800300a6) (w 0x13c19c81150d2d 0x132c32483ff1076 0x18c3ae87550856 0xf2044c1fb06ee))) (q (q (w 0x17f444f886900b2 0x2ca4358403d839e 0x4dc02780a507fe 0x44c07580ef01ba) (w 0xf8c1e6809f00ca 0x7ec1bb81cf00c6 0x1ac029805500b6 0x24600f80030036)) (q (w 0x5745128c050375 0x187c11885d710d2 0x2761968a87046a 0x2240fd81cf0122) (w 0x1ac029805500b6 0x24600f80030036 0x2965ee82f51579 0x289403f8117009d)))) (q (q (q (w 0x175c43488b116a2 0x294543861f0c32 0x7ec0e780630142 0x16c2988089007a) (w 0x6c035805300aa 0x7b201ec01f0006 0x29404f8069023a 0xddc0e78063079a)) (q (w 0x15402d808903f6 0xc00d806b00a6 0x27401e8091003e 0x16c0fd8089007a) (w 0x1ac02981cf00aa 0x6e00f80030036 0xda43f885eb1399 0xcfc05f86cb022e))) (q (q (w 0x9c3d887d7176e 0x18c3b6803f0e7a 0x7c5e5803d8eae 0x21a029c0030036) (w 0x1ec0d0405581de 0x1db41b487f10bd6 0x1ac01f873d00c6 0x7c00d8003007a)) (q (w 0x32440a835880b7 0x8640628117046a 0x1e2c5db80550c42 0x2343ab80630eda) (w 0xc01f801b0e7a 0x45c365405580b6 0x1f5c5db833f017e 0x1db402d80550f62))))) (q (q (q (q (w 0xc00d875700c6 0x81c0cd80b680ab 0x23945138427173a 0xc243268acb096e) (w 0x1db43e483930072 0x2edc050875700c6 0xc3c58053007a 0x2c431080ef003e)) (q (w 0x23401f873d00aa 0x25c53340538036 0x1b2c02987e306a6 0x18c3b687c9102a) (w 0x2edc05084590eae 0xfc39e803d00aa 0x14e001801b003e 0x1a1419c888902c1))) (q (q (w 0xcfc05f405b86d2 0x45c36580530f62 0x1aac3eb8bb700b6 0xf403580550142) (w 0x1cf43b687570006 0x7c01f80630036 0x1b14137840a8037 0x1eec0c881dd022e)) (q (w 0x21d43de81cf004e 0x1d3c03187670006 0x7c00d803f0e6a 0x1f0c02e8510807b) (w 0x14e142828d0516 0x5742e088030459 0x5142d785cf046a 0x1560c881cf16a2)))) (q (q (q (w 0xa3402983df0f85 0xf43dd8055050a 0x1bbc3b387bd0006 0x7c00d87350e9e) (w 0x2f1200dc03f00c6 0x19d41bd806900f6 0x7943aa401f839e 0x3444fb403d8cea)) (q (w 0xa41458733167e 0x14f440d81cf0d6e 0x18c39587290236 0x2543b24053807e) (w 0x19dc035837b004e 0xcc43b881250a4a 0x6c001805300c6 0x2e3c04081c280b7))) (q (q (w 0x200444f88b1024a 0x1fa451285cf0ba6 0x176291875b039e 0xcec3da8a530d9d) (w 0x247442189cd0516 0x1f6c5c7808106f6 0x1d6c02e81251766 0x7a02ec1cf0a46)) (q (w 0x1d343aa833f024a 0x14c43d8027016a 0x206092801a803f 0x17040ae88fd04e1) (w 0x34403485cf113a 0x1a0c3d7828b146e 0x4d42d740878d92 0x2260c881cf00aa)))))) (q (q (q (q (q (w 0x19b4361837b02d1 0xfc04380890516 0x9c05a811b039e 0x46c5f040278036) (w 0x1c0c3ed80550516 0x204013806b0a4a 0x14c02d805d003e 0x7e001801b007e)) (q (w 0x2edc465811b0361 0x1db409287f10bd6 0x6c0318003003e 0xa14288804e803f) (w 0x18c02781e700c6 0x22c40e9810080a7 0x173c2e98801113e 0x1adc1bd8069146e))) (q (q (w 0x18c39587290ce6 0x11140a3405b807e 0x46c02d80b5152e 0x18c0d181250fe2) (w 0x14a403583f91426 0x176001801b003e 0x34047807314ad 0x16c05a89250716)) (q (w 0x17404087f10236 0x1ac1fc8a130006 0x6c00f80630a52 0x19cc1bd80bc80b7) (w 0x694040803f00c6 0x17602d801b003e 0x19dc3b581af0ee5 0x236a043c0630e8a)))) (q (q (q (w 0x247457280770316 0x1a0c597837b00d2 0x22c42c4803d0112 0x173c2e98801113e) (w 0x255c1c8808716a2 0x15c02782c300ba 0x78c3f8811b007e 0x16c00d801f0006)) (q (w 0x247202ec08100c6 0x18c3958673167e 0x14c0018081007e 0x16c08d805d080e) (w 0x95203bc01b003e 0x18c1c981070452 0x5cc0e48162811f 0xbc44e836d031e))) (q (q (w 0xdec034891d13a2 0xf404486830d52 0x200444f88b10b12 0x21c5a885cf0ba6) (w 0xd3c2228077011e 0x102411f837d00a6 0xc3f8805d080e 0xfc03184110236)) (q (w 0x20402d801b003e 0x1adc59f8176805f 0x1cac394811b0ce6 0x6a029c03f00c6) (w 0x20c035405d8236 0x1fc02a80270002 0x21c44588059007a 0x20042e0889f1092))))) (q (q (q (q (w 0x2d442e785d10ba6 0x15c043805d009e 0x14c0318531007e 0x16c017801f0006) (w 0x10a013c01b0102 0x19dc3b2876b06f6 0x4a40a4404380c6 0xb5c28884a70c9a)) (q (w 0x1762b1839303ce 0x1fc02a80830001 0x21c44588059007a 0x20042e0889f1092) (w 0x2d442e785d10ba6 0x10c02e811b009e 0xfe4201840700d6 0xbc0018053004e))) (q (q (w 0xfc031805b0102 0x600f85310036 0x6c08d81b10569 0x20434280630eda) (w 0x1e5a000c0030002 0x14a40448567051a 0x14c4095806b0f0e 0x1d243c58003003e)) (q (w 0xba4173872f0ec2 0xfc031801b0002 0x6e05a83188003 0x200fc0d70acd) (w 0xab40004027854a 0xf60788000805f 0x201fc0ed0001 0x3a4000404381b6)))) (q (q (q (w 0x14e1408000809f 0x202ac27f0001 0xa0c00040598566 0x1760fa800080b7) (w 0x2031c2ab0001 0x65c000406b83e6 0x206158800080ef 0x2041c2af0001)) (q (w 0xea400040879122 0x23e1d780008113 0x2048c6610001 0x3fc0004095935a) (w 0x2762ef8000812f 0x204fca9f0001 0x243c00040a594f6 0x2ee2838000816f))) (q (q (w 0x205ec3070001 0x13dc00040bf89e2 0x366285800081a3 0x206dc50f0001) (w 0x152c00040dd91c2 0x17e02f800081bf 0x2074c4cf0001 0x196c00040eb9626)) (q (w 0x3be1a4800081db 0x2078c9c10001 0x5b400040fd8ab6 0x41e123800081ff) (w 0x2061c0c30001 0x257c0004111880a 0x4d62ce80008257 0x209bc4d30001))))))) (q (q (q (q (q (q (w 0x11fc0004143878e 0x51e2798000828b 0x20acc5850001 0x24c4000415b882e) (w 0x58e26e800082c3 0x20b4c4e90001 0xb4000416d89b6 0x5ce1048000805b)) (q (w 0x20bbc5a30001 0x2214000417b8356 0x22e045800082ff 0x201bc0370001) (w 0x8400041898a6e 0x63e53880008043 0x2026c04d0001 0xb540004105820a))) (q (q (w 0x2600480008323 0x2067c0cf0001 0xac00040e381c6 0x607980008057) (w 0x55408282111769 0x9e01380ca81e7 0x12bc400889f0201 0x73c40882490b9e)) (q (w 0x95c0b381368197 0x8d425081368203 0xddc54380cb07ba 0x2445fb80f0820b) (w 0xc540af4091815e 0x1b9c05440af82d6 0x4da054c37d083e 0x187c11a886913b6)))) (q (q (q (w 0x32e0e781050196 0x16a017c02f0689 0x16e540842500a2 0x122c24689290f91) (w 0x41609f815881e3 0x56406e805101fd 0xf408880cf03f2 0x2562958094826f)) (q (w 0x1ccc0e7842f01c1 0x7439a872b0d6e 0x7607a80030a56 0x2e419a8141026e) (w 0x157c06780dc81c3 0x54a067c03d02d2 0x24454b80f5862a 0x295c5038218826f))) (q (q (w 0x32c41e8065046a 0x1e6c3608377085e 0x4dc3d187630f32 0x4040838a55019e) (w 0x33e08b80e10006 0x7e406e86e70305 0x50400e811100c2 0x27200ec0b9066a)) (q (w 0x74002800703fa 0x2cc0a9401d805e 0xf40278095062a 0x4b41b2856a80c3) (w 0xaec0fe80850216 0x18400e815b00b2 0xbc19a80b90282 0x19f403480ca803b))))) (q (q (q (q (w 0xda43d187630f36 0x286c0c3821880b3 0x1640488a97015e 0xc00e8101020e) (w 0x117a00ec529019e 0x1cf439d8085887e 0x1cd439586b70e86 0x7400181170a56)) (q (w 0x7f40aa81988123 0x44a04ec0ed02b2 0x2be0398105015a 0x5040b881b50e65) (w 0x1d0c39e86730e76 0x28c099852b0e6a 0x56402880490226 0x2bc00683350fe2))) (q (q (w 0x2460488003003a 0x98404881751425 0x14a403080b88123 0x232048c09100c3) (w 0x2d403d8099039e 0x2f4099407b80ca 0x2a5c03780490b32 0x1e6204cc1011046)) (q (w 0x19ec2168285009a 0x73c3d084cb169a 0x1ea43d1883706ee 0x14a404c843d0f36) (w 0x2164010843c809b 0x8bc0ae8065046a 0x23405580bb14ae 0x14a4026800d00d6)))) (q (q (q (w 0x61c5098058809b 0x295c062802502be 0x1c0b580b10432 0x74001804d000a) (w 0x1e6a026c5290122 0x8d407a843d0756 0x295455d80030432 0x10c02788b50a52)) (q (w 0x244026803f007a 0x13629e801d803a 0x3e202cc01d0661 0x17f430f87c106ee) (w 0x2d4411807b0a46 0x16400e8003041e 0x16600e8c0f009a 0x6fc142818b013d))) (q (q (w 0x1962eb886916a2 0x1ae01e804f01e9 0x13c03a820f0162 0x7402c804d007e) (w 0x1360cc8052803b 0x26a02cc0b300d5 0xf401f80b501ea 0x5fa035c21b009e)) (q (w 0x23600980f303fa 0x13f40f080270655 0x9c007409180ee 0x13f404880b703c2) (w 0x23409180af0a7a 0x1ca013c01d0026 0x3405681130246 0x4c130801d004e)))))) (q (q (q (q (q (w 0x4c04e4027803a 0x9c0038005003a 0x740098094804f 0x1640134073804e) (w 0x74009826100e6 0x19cc142891c803b 0x7f429580550e56 0x5640c58003005e)) (q (w 0x9e29e801d024a 0xcd404e81410151 0x2adc4ac4055803a 0x1661fc8451074e) (w 0x1cec3a183510e79 0x14ac39586b70e66 0x14f4013800300aa 0x9e130801d0236))) (q (q (w 0x2b402ac1251505 0x9c1308073801a 0xd2c3da4027803a 0x96c5c78c0f0fb6) (w 0x884080807b0bfa 0x12c54e8021020e 0x208c03980b5111e 0xf6424f8058811b)) (q (w 0x208c54e80b507f2 0x1a2457487e080b3 0x192c12d87db0fd2 0x2a74046805900f6) (w 0x166411802100e6 0xc00e8027021a 0x41c080820e80e7 0x192c032879880f7)))) (q (q (q (w 0x1a41bd8ae50bea 0x1e843d4867d0996 0x1fc421e85290f46 0x1f8a048c003011b) (w 0x1ec048407f80fe 0x9c02c8073024a 0x15202cc003003a 0x9c02c800d0156)) (q (w 0xfe4599400d803a 0x2cc089853d004f 0x156130800d003a 0x24013802d0119) (w 0x9e0588113024a 0x1e447f89fb0099 0x2e0c0a98b1d0466 0x46c0928007000a))) (q (q (w 0x2c40898023004a 0x3402a8027041e 0x72006c01d0006 0x72006c00d0242) (w 0x72006c00d024e 0xfe44a54023824a 0x1840064025887a 0x53454b8504804f)) (q (w 0x74080802d0012 0x9c006804f007e 0x3ac21a824a8013 0x294323801710a6) (w 0x13c01f808701be 0x13c01f8218802f 0x22c40f2404d801a 0x1e8c02ac801113e))))) (q (q (q (q (w 0x173c2e987a10cfa 0x13411a8b8d0a52 0x5c0588025124a 0xf402780430716) (w 0x2400e8003001a 0x83a004c023004e 0x34004853d00d6 0x2400980608013)) (q (w 0x5dc15c4009801a 0xe4c272869f001b 0x8e0498896803b 0x1522012c00901c9) (w 0xe4c0c8814307a2 0x17428f8097034e 0xc3c31440278012 0x27f418e84b500da))) (q (q (w 0xf744a0816f135e 0x31c19f84c90292 0xcc3b2803105ae 0xf2c001802f004a) (w 0x24015876b0a62 0xa14583404d94da 0x16840288427013e 0x16601e83a5019a)) (q (w 0x29ac26281b911dd 0x186444f86691162 0x1d9419f85770c2a 0x1343b984cb00b2) (w 0xc004802b14da 0x219c3b388950ed6 0x1fc459885f0809b 0xcfc09284cb06e6)))) (q (q (q (w 0xcc3b2877312b2 0xc3b681a500ae 0x16600483f90ed6 0x3fc1bd814b0ec9) (w 0xd6c3f886771662 0x79c12181250992 0xe4c02b8407047e 0xc004876d0ed6)) (q (w 0x13402c886680c3 0x24ec3b2406b912a 0xf41c6827b07ba 0x23d402f857b0192) (w 0x23c0a2816302da 0x1ac0c480b50042 0x51202fc7670012 0x17401e818f1586))) (q (q (w 0x20b40c7406d8012 0x69c06d8b2301ae 0x25c1c9802f003a 0x3fa039c00900ba) (w 0xa140288b07084e 0x1740c7816100da 0x2b4c42840798012 0x22c3b28483085a)) (q (w 0x1dac03980e300f2 0xf8c03580090eda 0x1a643b3805f0ec6 0xa3c12f846480bf) (w 0x23c117800702ca 0x1740c480b50042 0x17c003c7711752 0x362010c00900d6)))))))) (q (q (q (q (q (w 0x58407482bf0932 0x3a202fc05d007a 0x344058824d014a 0x17c04584a7011e) (w 0x2402e80610236 0x1ac010800700b2 0x1c407740078012 0x60403e810f00de)) (q (w 0x12e408184ff030a 0x5241b2835f0cf6 0x15a416b88e5050a 0x9401880330992) (w 0xac0e78393005e 0x20f2010c0030012 0x109c18283a10262 0x33412889210306))) (q (q (w 0xf413e83a5033a 0x55a018c0090006 0x22c441d811703ca 0x2e7c46f8801113e) (w 0x20f42e785d30baa 0xffa02cc3771022 0x1d0c2ee84cb1236 0x90436b87370e76)) (q (w 0xac1e58003046e 0x39c350405f8012 0x16402f86b10d52 0xac29880030062) (w 0x332018c0210012 0xbec21388b5007a 0x79434081170666 0x174c400889f1162)))) (q (q (q (w 0x1eec3e18a450b9e 0xc01886a30e6a 0x1c01080090056 0x81c25988988063) (w 0xb3421385d51076 0x2a94565828511ca 0x8d4132814f09a2 0x1c1c9802f003a)) (q (w 0x7601880b90012 0x22c439d88ef0e85 0xce41968619046e 0x18c41bb81cf07c6) (w 0x1c00e85711132 0x7601880b90006 0x3fc545853b036d 0x6542f483eb0676))) (q (q (w 0x109c1aa83b7064a 0x20f449f8a8713ba 0x227c0e783cb06ee 0x3c42ea883b0b9e) (w 0x225c40885d31162 0x741068003000e 0x7440d80090056 0x8840608564803b)) (q (w 0xc60048393088e 0x1d0a02cc0fb0039 0xdec018864b0856 0x1cec01e873d00ca) (w 0x4943398069039a 0x7400380590006 0xa202cc81b0063 0xc400480590076))))) (q (q (q (w 0x8601081fe8063 0x1b243d783c515a1 0x1fc2a488ef0a06 0x200444f88b1095e) (w 0x4942e785d313ba 0x73c52283730236 0xcc015823712b2 0x24001804707f2)) (q (w 0xc4003801d0042 0x263c339402183fe 0x144409284c9050a 0x15c20381e70486) (w 0x1cf40e780090726 0xd443a140478006 0x1adc39e8733008e 0x1c010873b0236))) (q (w 0x8600e80310006 0x173c2e980550ce5 0x4944088239168a 0x206c00180090056) (w 0x84106801d000e 0x8f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,103366442541170),(1,46),(3,106665514041408),(4,1589363),(6,76473745668173270095298674),(7,98967590600843),(9,1581239),(11,1135012669616685190),(12,15033966698),(13,986406528176308338),(14,1008912982045278360),(15,76473745587107379572523122),(16,1121502972729540760),(17,74961665777169289661825071),(18,1139547609620996290),(19,1139547609352388791),(20,986406528108871734),(21,14429339760),(22,139103321907373),(23,16980582581),(24,986394983908425880),(25,121510666362994),(27,16980295873),(28,9335174018015268716658),(29,2031671),(30,1794203),(31,1269899),(33,1286299),(35,1139517371239022744),(38,1008912982045278272),(39,1269907),(41,12617859226),(45,120410617561242),(46,12282388594),(49,16980123837),(51,36271648728982117673140258),(54,120409543860362),(57,76473745578097979952652440),(58,9150458859502760444038),(59,11611234443),(64,16980091053),(65,12684992669),(66,37783101309056310873284637),(68,124258908299378),(69,1017933376915955826),(71,100616455241842),(77,968354193495605302),(83,118761685459079),(91,106114483306650),(92,14362787926),(95,134155586691186),(97,103366375194738),(104,101167352037490),(105,1098958582689349746),(106,34155733486830477375823897),(109,16375767154),(113,138550747037810),(116,9298023803246062305434),(118,11946639498),(119,873782999367336050),(123,75263565316830446589853810),(126,100616723710066),(127,14765744330),(128,16711606441),(131,139100503212171),(148,103916131229862),(149,14698561738),(151,123709488128055),(154,139103456174248),(156,1139547607271882866),(157,199018853261347),(158,873790146729820294),(162,100615649935474),(163,846777345394131058),(164,9335173996571838972018),(176,14698381490),(182,109413688991858),(185,103366375342194),(188,9335174017465445458034),(189,106115020046450),(193,116561924391106),(196,118209782046834),(198,16913375421),(199,14698299562),(206,1121516718168547442),(235,37783101309056312618115089),(239,12886384817),(255,14362787895),(256,106393737249334766234435696),(270,1121496924475826326),(272,1139534415481356442),(297,138553095848011),(303,626465971271593633750669525106),(305,136905573605529),(307,106115086336016),(318,120410953375858),(327,1022417731935420554),(328,136905640812658),(332,14362787946),(334,1121515617918664857),(363,1139547609687761010),(369,14497276099),(379,986406528109166706),(393,968391028141899890),(406,4169401058205087760431),(409,8265006121920630620221),(424,37783101309053012338401309),(436,15033565265),(452,15034097808),(457,139104933027954),(461,120410819158130),(472,1121511768218574962),(487,136354475466848),(562,9298276030114432434290),(563,1135030266232520860),(579,1139547610090455154),(580,1032495794575179479080858001434),(601,193521630584924),(636,1139547610761625714),(648,1139547609687883890),(672,9664471121),(694,1139547610493419634),(696,12214730839),(701,972895730300936330),(719,12322906984128577142857),(725,136903627710614),(727,2398346971951317467174),(741,100954603745421208274419759),(762,37783101309053013345042446),(784,80273610948720),(789,100062068351030),(817,5387097863744825712655),(820,3383659),(908,136903694753961),(1016,105562780344367),(1031,123154966773809),(1037,16644751542),(1053,3514721),(1054,4169401060404111015983),(1060,3383643),(1075,117660630564928),(1078,138552827887740),(1080,3416445),(1082,136354475982944),(1100,123157516910679),(1103,3383631),(1112,3481969),(1114,1135030266030686301),(1140,14020088508102268911676),(1143,13577366650333239574576),(1166,292766964282376209),(1168,120410617782426),(1174,124806851911818),(1221,981904030141407378),(1222,11544125583),(1236,14020088509751939129436),(1239,508960090112999438),(1258,13577366650333239771216),(1289,14497276039),(1369,1117015867252736089),(1425,1121521114201645228),(1426,12766281925968196763674),(1440,67707889381477186628796509),(1442,16644489322),(1466,136354073067610),(1469,138555109589116),(1478,11807051200046479900719),(1480,436899746356256785),(1508,16644489328),(1509,16644751472),(1512,136353804320784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575397 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x2dec08d83510d6d 0x2f2401d8b4516ea 0x740038003008e 0x2f2a00ec0210062) (w 0x34411a83cf065a 0x1cc0838ab302ce 0x1f2010c0030012 0xd740a881df006a)) (q (w 0x8423682c705fa 0x3fc1cd81090266 0x1444c6804500b6 0x51400d80050352) (w 0xf4036818f02c2 0x2400e805d000e 0x6e0138072800b 0x13c147817d04bd))) (q (q (w 0x2d4076808f045e 0x2400e805d0312 0x2f2c19688748043 0x59c09a40279566) (w 0x9c11a80d10002 0xc00d80210116 0x14004801d000e 0x1eac19984888003)) (q (w 0x174441e801b8d8a 0x10c11a82d1116a 0x51411781cf0192 0x17400180b50056) (w 0x6a013c00901c6 0x175441d82010966 0x8d445a8b8d0ba2 0x51411780c90086)))) (q (q (q (w 0x24071805d0006 0x740028001004e 0x262c2a7401b800e 0x3c24e82910762) (w 0x22c591810101a2 0x3a408b8bd08063 0x247401884a70252 0xfc07e818b0352)) (q (w 0x2ac0a3892d050a 0x9c045801b0162 0x7402e80070002 0x600280030012) (w 0x2fc23285450af5 0x13c09e828f02da 0x2d4076808f045e 0x16004805d0312))) (q (q (w 0x4e200dc91d17a1 0x9e02e84871646 0x1b40c780510441 0xc6004805d007a) (w 0x3f45e8818b1239 0x23c4968125007e 0x9c018808b094e 0xb40108173050a)) (q (w 0xc004801d000e 0x57409440218002 0x46c3f882c70b5e 0x4940c581a9050a) (w 0x2402e818f02c2 0x20c07440278006 0x24b41098b23007e 0x23c06880b1028e))))) (q (q (q (q (w 0x6a016c05d094e 0x30c0c58285024a 0x6e001800901fa 0x13c496828f011d) (w 0x22c016801b007e 0x240108005004e 0x6000801d000e 0x2428880250065)) (q (w 0x9f449080f6800b 0x12003c009033a 0xf4003400580c6 0x3c03b80b6800f) (w 0x5ec38c8a1301de 0x94c2e5400f8012 0x19c2cf867e8037 0x82c0cf81cb03a2))) (q (q (w 0x26a447789d50276 0xda400d84cb11d2 0x19a445888710246 0x185430c8617113e) (w 0x6400783dd08ea 0x22d401585310006 0x140048119000e 0x11dc0918540801f)) (q (w 0x74420a867e8037 0xda41ed88ef071a 0x34c09180b3062a 0x21c459289a90a06) (w 0x186430b88491162 0xfc027801b0c2a 0x64001800f0192 0x46400388b50056)))) (q (q (q (w 0x17d2007c0050012 0xda4407868100d2 0x3c3e187ab0246 0xc0158005000e) (w 0x4c0ff80090032 0x2002c03b0002 0x99a002c005024e 0xc00c833f1722)) (q (w 0x1cd40148733085e 0x4c00481190d6e 0x99a003c0050002 0x132c31584e103a2) (w 0x1d0c001873d0032 0x186445880130e6a 0x1d0c1f1843f08ea 0x1cd400380370172))) (q (q (w 0x46400286b70d2a 0x409380010026 0x98c227800c8003 0xbc01c8393053a) (w 0xbda002c0010012 0x1e00080090146 0x12641b0829d0ad9 0xb5c040801f09f2)) (q (w 0x98c06d814902f2 0x40028393005e 0x21435b40058012 0x36296829910da) (w 0x2e40008899022a 0x2e443385710006 0x19da003c005000e 0x1dcc3b281d7023a)))))) (q (q (q (q (w 0xc3b3876b0eda 0x634029400f8002 0x12c020804906ce 0x5c0c180ef0226) (w 0x100405385ab0626 0x1400080090146 0x2e400688988027 0x3c00183890026)) (q (w 0x408a8467023a 0x7fa002c007000a 0x24002873d0056 0xac01d8022800b) (w 0x206c00280090006 0x2002c005009a 0x1d2002c0050242 0x87401f804f02d6))) (q (q (w 0x174050808f028a 0x160008009000a 0x6002811f0001 0x2c000400585d2) (w 0x261738000800f 0x2005c0110001 0xb94000400d802a 0x26bc19f8786801f)) (q (w 0x43bb82e307ba 0x4bc3bb40118a5a 0x1dfc009c52d0002 0x4ac3bd86210022) (w 0x240008007001a 0x222008c00b001e 0x26c39787770a52 0x1c0008011002b)))) (q (q (w 0x2c0068009000a 0x35409187608023 0x47408b869d1682 0x4310877f0256) (w 0x34003800b0012 0x2c0088663001e 0x54009800d000e 0x1c0008009000a)) (w 0x1800b001a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h39 h59 h79 h80 h95 h111 h115 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2575397 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1290 18),Z2259,Z3703⟩,⟨(R u1 Z424 1),(R (R Z1497 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3909⟩,⟨(R Z695 u16 16),(R u98 Z1737 98),(R (R Z2964 u123 123) u125 125),Z4012⟩,⟨(R u82 Z1007 82),Z2031,Z3339,Z4088⟩⟩,⟨⟨(R u65 Z125 65),(R u59 Z1356 59),(R (R Z2325 u111 111) u125 125),Z3765⟩,⟨(R u79 Z544 79),Z1520,(R u119 (R u115 Z2627 115) 119),Z3930⟩,⟨(R u80 (R u79 Z810 79) 80),(R u34 Z1810 34),Z3017,(R (R Z4030 u87 87) u120 120)⟩,⟨(R u18 Z1088 18),Z2102,Z3498,(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1411,Z2354,Z3826⟩,⟨(R Z590 u16 16),Z1547,(R (R Z2721 u55 55) u61 61),Z3950⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1867 39),Z3091,Z4048⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2152 98),Z3589,Z4139⟩⟩,⟨⟨(R Z294 u66 66),Z1439,Z2375,Z3875⟩,⟨Z651,(R u34 (R u1 Z1669 1) 34),(R (R Z2883 u55 55) u64 64),Z3988⟩,⟨Z934,(R u98 Z1948 98),Z3221,Z4066⟩,⟨(R (R Z1231 u87 87) u120 120),Z2229,Z3637,(R Z4163 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1303 18),Z2268,Z3735⟩,⟨(R u65 Z446 65),Z1502,(R u34 (R u18 Z2551 18) 34),Z3916⟩,⟨(R u80 Z713 80),(R u98 (R Z1745 u66 66) 98),Z2978,Z4016⟩,⟨Z1021,(R (R Z2061 u103 103) u120 120),Z3395,(R Z4095 u120 120)⟩⟩,⟨⟨(R u65 Z129 65),Z1375,Z2330,Z3793⟩,⟨Z548,Z1529,(R u115 Z2636 115),(R Z3935 u117 117)⟩,⟨(R u80 Z814 80),(R u34 Z1815 34),(R u63 (R u59 Z3030 59) 63),Z4034⟩,⟨(R u82 Z1107 82),Z2112,Z3517,Z4123⟩⟩,⟨⟨(R u65 Z232 65),Z1421,Z2359,Z3831⟩,⟨Z618,Z1606,Z2753,(R Z3956 u117 117)⟩,⟨(R u82 Z901 82),(R (R Z1899 u103 103) u117 117),(R (R Z3118 u123 123) u128 128),Z4052⟩,⟨Z1188,(R u98 Z2160 98),Z3596,(R Z4145 u120 120)⟩⟩,⟨⟨(R u39 Z310 39),Z1446,Z2379,Z3881⟩,⟨(R u79 Z656 79),(R u98 (R u65 Z1695 65) 98),(R u59 Z2916 59),Z3995⟩,⟨(R u115 Z953 115),(R u39 Z1962 39),(R (R Z3226 u125 125) u128 128),Z4072⟩,⟨Z1259,Z2236,Z3644,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1323 82),Z2276,Z3745⟩,⟨(R u65 Z452 65),Z1507,(R u98 (R u82 Z2577 82) 98),Z3921⟩,⟨(R u80 (R u79 Z755 79) 80),(R u115 Z1780 115),Z2995,(R Z4020 u87 87)⟩,⟨Z1038,Z2070,Z3452,Z4099⟩⟩,⟨⟨Z159,(R (R Z1392 u95 95) u123 123),Z2335,Z3801⟩,⟨(R u79 Z555 79),Z1535,Z2664,Z3939⟩,⟨(R u80 Z823 80),(R u98 Z1836 98),Z3071,Z4039⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),Z3538,(R Z4129 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z1426,Z2364,Z3850⟩,⟨Z628,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2762,Z3960⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),(R (R Z3122 u123 123) u128 128),Z4057⟩,⟨Z1192,Z2200,Z3615,Z4150⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1470 u31 31) u61 61),Z2446,(R Z3900 u87 87)⟩,⟨(R u79 Z660 79),(R u34 Z1719 34),Z2946,Z4000⟩,⟨(R u18 Z972 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3317,Z4077⟩,⟨Z1271,Z2250,Z3661,Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1332 82),(R (R Z2302 u47 47) u61 61),Z3761⟩,⟨(R Z509 u66 66),Z1514,(R u119 (R u115 Z2621 115) 119),Z3925⟩,⟨(R u80 (R u79 Z806 79) 80),Z1799,Z3004,(R Z4025 u87 87)⟩,⟨(R (R Z1072 u87 87) u117 117),Z2091,Z3491,Z4114⟩⟩,⟨⟨Z194,Z1401,Z2342,Z3809⟩,⟨Z562,Z1541,(R u115 Z2682 115),Z3945⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),(R u59 Z3079 59),Z4043⟩,⟨Z1132,(R u34 Z2132 34),Z3553,Z4134⟩⟩,⟨⟨(R Z272 u2 2),Z1430,Z2369,Z3866⟩,⟨(R u79 Z646 79),Z1659,(R (R Z2801 u117 117) u120 120),Z3984⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),(R (R Z3198 u61 61) u64 64),Z4062⟩,⟨Z1201,(R (R Z2221 u111 111) u123 123),Z3620,(R Z4159 u117 117)⟩⟩,⟨⟨(R Z378 u16 16),Z1479,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3904⟩,⟨Z671,(R u98 Z1731 98),(R (R Z2959 u123 123) u125 125),(R Z4008 u117 117)⟩,⟨(R u18 Z985 18),(R u39 Z2020 39),Z3327,Z4083⟩,⟨Z1280,Z2255,Z3684,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1297 18),Z2261,Z3704⟩,⟨(R u1 Z426 1),(R (R Z1499 u95 95) u125 125),Z2488,(R Z3913 u117 117)⟩,⟨(R u80 Z700 80),(R u98 Z1739 98),Z2965,Z4013⟩,⟨(R u82 Z1009 82),Z2052,Z3341,Z4090⟩⟩,⟨⟨(R u65 Z126 65),(R u59 Z1361 59),(R (R Z2326 u111 111) u125 125),Z3767⟩,⟨(R u79 Z545 79),Z1526,(R u115 Z2630 115),Z3931⟩,⟨(R u80 (R u79 Z811 79) 80),(R u34 Z1811 34),(R u63 (R u59 Z3019 59) 63),(R Z4031 u87 87)⟩,⟨(R u18 Z1089 18),Z2103,Z3500,(R Z4120 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z1412,Z2356,Z3827⟩,⟨(R u80 Z592 80),Z1549,(R (R Z2722 u55 55) u61 61),Z3951⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1868 39),Z3111,Z4049⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),Z3591,Z4140⟩⟩,⟨⟨(R Z295 u66 66),Z1440,Z2376,Z3877⟩,⟨Z652,(R u98 (R u65 Z1689 65) 98),(R (R Z2884 u55 55) u64 64),Z3989⟩,⟨(R Z941 u51 51),(R u98 Z1949 98),Z3222,Z4068⟩,⟨(R (R Z1232 u87 87) u120 120),Z2230,Z3639,(R Z4164 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1306 18),Z2269,Z3738⟩,⟨(R u65 Z447 65),Z1503,(R u34 (R u18 Z2557 18) 34),Z3917⟩,⟨Z722,Z1746,Z2989,(R Z4017 u87 87)⟩,⟨Z1023,(R (R Z2062 u103 103) u120 120),Z3397,(R Z4096 u120 120)⟩⟩,⟨⟨(R u65 Z130 65),Z1381,Z2331,Z3794⟩,⟨(R u79 Z550 79),Z1530,(R u119 (R u115 Z2639 115) 119),(R Z3936 u120 120)⟩,⟨(R u80 Z817 80),(R u98 Z1826 98),(R u63 (R u59 Z3031 59) 63),Z4035⟩,⟨(R u82 Z1108 82),Z2114,Z3521,Z4124⟩⟩,⟨⟨(R u65 Z233 65),Z1423,Z2361,Z3832⟩,⟨Z624,(R (R Z1628 u31 31) u64 64),Z2755,(R Z3957 u120 120)⟩,⟨(R u82 Z902 82),(R (R Z1901 u103 103) u117 117),(R (R Z3119 u123 123) u128 128),Z4054⟩,⟨Z1189,Z2170,Z3602,(R Z4146 u120 120)⟩⟩,⟨⟨(R u39 Z316 39),Z1447,Z2380,Z3895⟩,⟨(R u79 Z657 79),(R u34 Z1714 34),Z2922,Z3996⟩,⟨(R u115 Z963 115),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3227 u125 125) u128 128),(R Z4074 u117 117)⟩,⟨Z1262,Z2240,Z3647,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1325 82),(R (R Z2297 u47 47) u61 61),Z3756⟩,⟨Z455,Z1509,(R u98 (R u82 Z2583 82) 98),(R Z3922 u87 87)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1781,Z2997,(R Z4021 u87 87)⟩,⟨Z1044,Z2076,Z3458,Z4100⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1393 u95 95) u123 123),Z2337,Z3803⟩,⟨(R u79 Z556 79),Z1536,Z2665,Z3942⟩,⟨(R u80 Z829 80),(R u98 Z1837 98),(R u59 Z3073 59),Z4040⟩,⟨(R u82 Z1120 82),(R u34 Z2125 34),Z3540,Z4130⟩⟩,⟨⟨Z244,Z1427,Z2365,Z3854⟩,⟨Z637,(R u80 Z1644 80),Z2778,(R Z3981 u87 87)⟩,⟨(R u82 Z909 82),(R u34 Z1918 34),Z3177,Z4058⟩,⟨Z1197,Z2205,Z3617,Z4151⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z1471 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3901⟩,⟨Z663,(R u34 Z1720 34),Z2947,Z4002⟩,⟨(R u18 Z974 18),Z2011,Z3319,Z4078⟩,⟨Z1273,Z2252,Z3663,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1341,Z2307,Z3762⟩,⟨(R Z511 u66 66),Z1515,(R u115 Z2623 115),Z3926⟩,⟨(R u80 (R u79 Z807 79) 80),(R u34 Z1801 34),Z3013,(R Z4026 u87 87)⟩,⟨Z1076,Z2093,Z3493,Z4115⟩⟩,⟨⟨(R u1 Z205 1),Z1404,Z2343,Z3813⟩,⟨Z565,Z1542,(R Z2699 u120 120),Z3946⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R u59 Z3080 59),(R Z4045 u117 117)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3560,(R Z4136 u117 117)⟩⟩,⟨⟨Z276,Z1433,Z2370,Z3868⟩,⟨(R u79 Z647 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2802 u117 117) u120 120),Z3985⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),(R (R Z3199 u61 61) u64 64),Z4063⟩,⟨Z1202,(R (R Z2222 u111 111) u123 123),Z3632,(R Z4160 u117 117)⟩⟩,⟨⟨(R Z379 u16 16),Z1490,(R (R Z2461 u16 16) u64 64),Z3905⟩,⟨Z680,(R u98 Z1732 98),(R (R Z2960 u123 123) u125 125),(R Z4009 u120 120)⟩,⟨(R u82 Z997 82),(R u39 Z2021 39),Z3328,Z4084⟩,⟨Z1282,Z2256,Z3686,Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1299 18),Z2265,Z3706⟩,⟨(R u65 Z440 65),Z1500,(R Z2512 u51 51),(R Z3914 u120 120)⟩,⟨(R u80 Z701 80),(R u98 Z1740 98),Z2966,Z4014⟩,⟨(R u82 Z1010 82),Z2055,Z3378,(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z127 65),Z1369,(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨Z546,Z1527,(R u119 (R u115 Z2632 115) 119),Z3932⟩,⟨(R u80 (R u79 Z812 79) 80),(R u34 Z1813 34),(R u63 (R u59 Z3024 59) 63),(R Z4032 u87 87)⟩,⟨(R u18 Z1094 18),Z2106,Z3505,Z4121⟩⟩,⟨⟨(R u65 Z226 65),Z1413,Z2357,Z3829⟩,⟨(R u80 Z604 80),Z1550,(R (R Z2724 u55 55) u61 61),Z3952⟩,⟨(R u18 Z891 18),Z1877,Z3113,Z4050⟩,⟨Z1182,(R u98 Z2157 98),Z3594,(R Z4143 u117 117)⟩⟩,⟨⟨Z300,Z1441,Z2377,Z3878⟩,⟨Z653,(R u98 (R u65 Z1692 65) 98),Z2912,Z3991⟩,⟨Z951,(R u98 Z1950 98),(R (R Z3224 u125 125) u128 128),Z4069⟩,⟨(R (R Z1233 u87 87) u120 120),Z2233,Z3641,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1316 82),Z2271,Z3739⟩,⟨(R u65 Z449 65),Z1504,(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨(R u80 (R u79 Z751 79) 80),(R u39 Z1751 39),Z2992,(R Z4018 u87 87)⟩,⟨Z1027,Z2064,Z3399,Z4097⟩⟩,⟨⟨Z139,(R (R Z1389 u95 95) u123 123),Z2332,Z3799⟩,⟨(R u79 Z551 79),Z1533,(R (R u115 Z2644 115) u123 123),Z3937⟩,⟨(R u80 Z818 80),(R u98 Z1827 98),(R u63 (R u59 Z3037 59) 63),Z4036⟩,⟨(R u82 Z1109 82),Z2115,Z3525,Z4126⟩⟩,⟨⟨(R u65 Z237 65),Z1424,Z2362,Z3847⟩,⟨Z625,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2756,Z3958⟩,⟨(R u82 Z903 82),(R (R Z1904 u103 103) u117 117),(R (R Z3120 u123 123) u128 128),Z4055⟩,⟨Z1190,(R u59 Z2178 59),Z3613,Z4147⟩⟩,⟨⟨(R u39 Z319 39),Z1455,Z2381,Z3896⟩,⟨(R u79 Z658 79),(R u34 Z1715 34),(R u59 Z2926 59),Z3998⟩,⟨(R Z964 u87 87),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3228 u125 125),(R Z4075 u120 120)⟩,⟨Z1265,Z2241,Z3649,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1329 82),(R (R Z2299 u47 47) u61 61),Z3758⟩,⟨Z460,Z1510,(R u98 (R u82 Z2586 82) 98),Z3923⟩,⟨(R u80 (R u79 Z804 79) 80),(R u115 Z1792 115),Z2998,(R Z4023 u87 87)⟩,⟨Z1048,Z2083,Z3488,Z4101⟩⟩,⟨⟨(R Z191 u66 66),Z1394,Z2339,Z3806⟩,⟨(R u79 Z557 79),Z1539,(R Z2671 u51 51),(R Z3943 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),(R u59 Z3074 59),Z4041⟩,⟨(R u82 Z1121 82),(R u34 Z2126 34),Z3542,Z4131⟩⟩,⟨⟨Z247,Z1428,Z2367,Z3855⟩,⟨Z638,(R u80 Z1649 80),Z2799,(R Z3982 u87 87)⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),Z3195,(R Z4060 u117 117)⟩,⟨Z1198,(R (R Z2217 u111 111) u123 123),Z3618,Z4152⟩⟩,⟨⟨Z353,(R (R Z1473 u31 31) u61 61),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3902⟩,⟨Z664,(R u34 (R Z1729 u2 2) 34),Z2948,Z4004⟩,⟨(R u18 Z981 18),(R u39 Z2013 39),Z3323,Z4081⟩,⟨Z1274,Z2253,Z3680,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u59 Z1345 59),Z2309,Z3763⟩,⟨Z512,Z1516,(R u115 Z2624 115),Z3927⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 Z1802 34),Z3015,(R Z4027 u87 87)⟩,⟨(R u18 Z1081 18),Z2094,Z3495,Z4116⟩⟩,⟨⟨(R u1 Z206 1),Z1406,Z2344,Z3817⟩,⟨Z585,Z1545,Z2707,Z3947⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1854 39),(R u59 Z3081 59),(R Z4046 u120 120)⟩,⟨(R Z1152 u55 55),(R u98 Z2148 98),Z3561,(R Z4137 u120 120)⟩⟩,⟨⟨Z281,Z1436,Z2371,Z3873⟩,⟨(R u79 Z648 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2880 u55 55) u64 64),Z3986⟩,⟨Z917,(R u98 Z1942 98),(R (R Z3200 u61 61) u64 64),Z4064⟩,⟨Z1222,Z2223,Z3633,(R Z4161 u117 117)⟩⟩,⟨⟨Z402,(R (R Z1495 u95 95) u125 125),(R u80 Z2474 80),Z3907⟩,⟨Z691,(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),(R Z4010 u120 120)⟩,⟨(R u82 Z998 82),Z2025,Z3335,Z4085⟩,⟨Z1285,Z2257,Z3688,Z1285⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1302 18),Z2266,Z3733⟩,⟨(R u65 Z443 65),Z1501,(R Z2539 u117 117),Z3915⟩,⟨(R u80 Z709 80),(R u98 Z1742 98),Z2972,Z4015⟩,⟨(R u82 Z1011 82),(R (R Z2060 u103 103) u120 120),Z3392,(R Z4094 u117 117)⟩⟩,⟨⟨(R u65 Z128 65),Z1370,Z2329,Z3774⟩,⟨Z547,Z1528,(R u119 (R u115 Z2633 115) 119),Z3933⟩,⟨(R u80 (R u79 Z813 79) 80),(R u34 Z1814 34),(R u63 (R u59 Z3025 59) 63),(R Z4033 u87 87)⟩,⟨(R u82 Z1103 82),Z2109,Z3506,Z4122⟩⟩,⟨⟨(R u65 Z231 65),Z1418,Z2358,Z3830⟩,⟨(R u80 Z610 80),Z1552,(R (R Z2726 u55 55) u61 61),Z3954⟩,⟨(R u18 (R Z900 u2 2) 18),Z1887,Z3117,Z4051⟩,⟨Z1184,(R u98 Z2158 98),Z3595,(R Z4144 u117 117)⟩⟩,⟨⟨(R u39 Z307 39),Z1444,Z2378,Z3879⟩,⟨Z654,(R u98 (R u65 Z1694 65) 98),(R u59 Z2914 59),Z3992⟩,⟨(R u115 Z952 115),Z1955,(R (R Z3225 u125 125) u128 128),Z4070⟩,⟨Z1235,Z2235,Z3642,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1319 82),Z2275,Z3741⟩,⟨(R u65 Z450 65),Z1506,(R u34 (R u18 Z2561 18) 34),Z3920⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z1770 u51 51),Z2994,(R Z4019 u87 87)⟩,⟨Z1037,Z2065,Z3439,Z4098⟩⟩,⟨⟨Z146,(R (R Z1390 u95 95) u123 123),Z2333,Z3800⟩,⟨Z554,Z1534,Z2647,Z3938⟩,⟨(R u80 Z819 80),(R u98 Z1828 98),(R u59 (R Z3042 u51 51) 59),Z4037⟩,⟨(R u82 Z1113 82),Z2117,Z3536,(R Z4128 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1425,Z2363,Z3849⟩,⟨Z626,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2757,Z3959⟩,⟨(R u82 Z906 82),Z1905,(R Z3121 u123 123),Z4056⟩,⟨Z1191,(R u59 Z2184 59),Z3614,Z4148⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1469 u31 31) u61 61),Z2435,Z3899⟩,⟨(R u79 Z659 79),(R u34 Z1716 34),(R u59 Z2927 59),Z3999⟩,⟨Z970,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3229 u128 128),Z4076⟩,⟨Z1268,Z2242,Z3651,Z1268⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1331 82),(R (R Z2300 u47 47) u61 61),Z3759⟩,⟨Z472,Z1513,(R u98 (R u82 Z2587 82) 98),Z3924⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z1794 u103 103),Z3003,(R Z4024 u87 87)⟩,⟨Z1057,Z2088,Z3489,Z4102⟩⟩,⟨⟨(R Z193 u66 66),Z1400,Z2341,Z3808⟩,⟨Z558,Z1540,(R u115 Z2681 115),Z3944⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R u59 Z3075 59),Z4042⟩,⟨Z1126,(R u34 Z2128 34),Z3543,Z4132⟩⟩,⟨⟨Z262,Z1429,Z2368,Z3857⟩,⟨(R u79 Z645 79),(R (R Z1654 u95 95) u128 128),(R (R Z2800 u117 117) u120 120),Z3983⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),Z3197,(R Z4061 u120 120)⟩,⟨Z1200,(R (R Z2219 u111 111) u123 123),Z3619,(R (R Z4158 u117 117) u120 120)⟩⟩,⟨⟨(R Z377 u16 16),Z1478,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3903⟩,⟨Z669,(R u98 Z1730 98),Z2958,(R Z4007 u117 117)⟩,⟨(R u18 Z983 18),(R u39 Z2019 39),Z3325,Z4082⟩,⟨Z1277,Z2254,Z3682,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u59 Z1350 59),(R (R Z2323 u111 111) u125 125),Z3764⟩,⟨(R u79 Z539 79),Z1519,(R u119 (R u115 Z2626 115) 119),Z3929⟩,⟨(R u80 (R u79 Z809 79) 80),(R u34 Z1803 34),Z3016,(R (R Z4029 u87 87) u117 117)⟩,⟨(R u18 Z1087 18),Z2096,Z3496,Z4117⟩⟩,⟨⟨(R u1 Z207 1),Z1407,Z2345,Z3823⟩,⟨(R Z588 u16 16),Z1546,Z2710,Z3948⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1866 39),Z3085,Z4047⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3582,Z4138⟩⟩,⟨⟨Z293,Z1438,Z2374,Z3874⟩,⟨Z650,(R u34 (R u1 Z1668 1) 34),(R (R Z2881 u55 55) u64 64),Z3987⟩,⟨Z922,(R u98 Z1943 98),(R (R Z3201 u61 61) u64 64),Z4065⟩,⟨(R (R Z1230 u87 87) u120 120),Z2224,Z3635,(R Z4162 u120 120)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1496 u95 95) u125 125),(R u80 Z2479 80),Z3908⟩,⟨(R Z694 u16 16),(R u98 Z1736 98),(R Z2962 u123 123),Z4011⟩,⟨(R u82 Z999 82),Z2028,Z3337,Z4086⟩,⟨Z1286,Z2258,Z3697,Z1286⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
