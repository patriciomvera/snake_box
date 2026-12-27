import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2569788 : Store4 := (node (node (node (node (node (lf 90119) (lf 3288653839) (lf 14161633435) (lf 9664462864)) (node (lf 79174434898054) (lf 1396146674501730326) (lf 1941613) (lf 16241279011)) (node (lf 7969822190145161576584) (lf 1581243) (lf 3285391) (lf 16241279077)) (node (lf 1482925) (lf 183623811153934) (lf 3440975) (lf 1482925))) (node (node (lf 10134560903) (lf 132503030833297) (lf 1876195) (lf 131951596797976)) (node (lf 3422773267) (lf 66524279136297) (lf 132506990543024) (lf 105565599039546)) (node (lf 10478020867438799962124) (lf 12953460897) (lf 3440927) (lf 10478020867438799962124)) (node (lf 1384489) (lf 12470512451469814947906) (lf 3539297) (lf 1384489))) (node (node (lf 1138699) (lf 102816485367955) (lf 1908841) (lf 10603487262)) (node (lf 30238650343447) (lf 106115288604825) (lf 2007157) (lf 126456722931776)) (node (lf 53328528793625) (lf 127008023060679) (lf 3457327) (lf 53328528793625)) (node (lf 1400875) (lf 1540279456911474710) (lf 3342701) (lf 1400875))) (node (node (lf 95117487743115) (lf 7852236853) (lf 8855486620552901755048) (lf 12215148598)) (node (lf 118207768879239) (lf 12550824107) (lf 136905574121656) (lf 128657222615126)) (node (lf 105563922088080) (lf 14027399305) (lf 3244349) (lf 105563922088080)) (node (lf 3288703019) (lf 66526426882121) (lf 3539321) (lf 3288703019)))) (node (node (node (lf 1204359) (lf 166029074677774) (lf 193520556703776) (lf 136349106503696)) (node (lf 6493974569610265067656) (lf 12416639143) (lf 15906726061) (lf 102266795671606)) (node (lf 17044376608779) (lf 1532063) (lf 3449251) (lf 128658296356966)) (node (lf 1368103) (lf 6510223437) (lf 3293523) (lf 1368103))) (node (node (lf 13355835527) (lf 132504104607889) (lf 1892455) (lf 1335324)) (node (lf 10403094675) (lf 66524816023577) (lf 7852679267) (lf 12483076154)) (node (lf 1288047087694594070) (lf 614467) (lf 3178789) (lf 1288047087694594070)) (node (lf 3288670217) (lf 133605092909203) (lf 3309923) (lf 3288670217))) (node (node (lf 2885902347) (lf 133602945163411) (lf 108807751456828358694338600) (lf 105563719991326)) (node (lf 47830836371475) (lf 7084382990303170461848) (lf 136905641320629) (lf 136352327729216)) (node (lf 35736342732825) (lf 117661167575174) (lf 3277107) (lf 35736342732825)) (node (lf 7181131819) (lf 118761685926086) (lf 3457393) (lf 7181131819))) (node (node (lf 2080514063) (lf 12148170901) (lf 7315742763) (lf 12886237248)) (node (lf 118208171532423) (lf 35738222026797) (lf 942187) (lf 827488)) (node (lf 811043) (lf 8560262142083443769480) (lf 3473729) (lf 811043)) (node (lf 3288702989) (lf 66526963769417) (lf 3277179) (lf 3288702989)))) (node (node (node (lf 1335443) (lf 4362477609) (lf 133606435250403) (lf 100065759117336)) (node (lf 7674638256168252850312) (lf 12282290327) (lf 1657386792527921232) (lf 12214599734)) (node (lf 10404224881745549475850) (lf 35738222010417) (lf 3391763) (lf 131957099724906)) (node (lf 6912532487) (lf 6510223377) (lf 3473751) (lf 6912532487))) (node (node (lf 7305658333200028598407) (lf 1080969475564830864) (lf 1612345298024710182) (lf 14362001436)) (node (lf 12013723795) (lf 106115288719513) (lf 63228563054643) (lf 131953878499386)) (node (lf 10805829787) (lf 11953940565911115726914) (lf 3309861) (lf 10805829787)) (node (lf 12416524455) (lf 7852433491) (lf 3457383) (lf 12416524455))) (node (node (lf 11476770955) (lf 1482805) (lf 132506789404841) (lf 10604027934)) (node (lf 47832447049751) (lf 4094124075) (lf 2039929) (lf 15704342595)) (node (lf 53330676293661) (lf 7047094345) (lf 3408183) (lf 53330676293661)) (node (lf 129205167038635) (lf 118761685827734) (lf 3277173) (lf 129205167038635))) (node (node (lf 2080497675) (lf 16443187381) (lf 130307900334283) (lf 1335392)) (node (lf 1253401) (lf 35738221912093) (lf 2007277) (lf 16107044960)) (node (lf 1859747) (lf 12175328511995280900106) (lf 3178821) (lf 1859747)) (node (lf 12684992683) (lf 136903762043033) (lf 83572547584016) (lf 12684992683)))) (node (node (node (lf 1543626759) (lf 7583703057) (lf 827491) (lf 117657945423896)) (node (lf 3422724115) (lf 66524279136309) (lf 132507057856721) (lf 128655075131446)) (node (lf 12550627475) (lf 1441187618644951072) (lf 3244315) (lf 136355548954736)) (node (lf 127005875298439) (lf 16107839688) (lf 3375457) (lf 127005875298439))) (node (node (lf 110511187370119) (lf 32439284424723) (lf 127558852821158) (lf 15704342556)) (node (lf 14161436819) (lf 136901614297241) (lf 134156727894226) (lf 117660629778496)) (node (lf 18144022470673) (lf 5839069255) (lf 3244331) (lf 18144022470673)) (node (lf 11879653513) (lf 1761367) (lf 3309929) (lf 11879653513))) (node (node (lf 13624270987) (lf 4094107701) (lf 136905372803241) (lf 131951999451166)) (node (lf 100615582834835) (lf 3959775259) (lf 1693419988130136120) (lf 14362083414)) (node (lf 53330676293649) (lf 15638012103) (lf 3522871) (lf 53330676293649)) (node (lf 1053944578930204834) (lf 66526426882133) (lf 3375481) (lf 1053944578930204834))) (node (node (lf 122887) (lf 31339772796951) (lf 129758144512202) (lf 15704342563)) (node (lf 6789122479188201341064) (lf 12685107373) (lf 16376496316) (lf 15704342629)) (node (lf 1482915) (lf 7315497035) (lf 3342663) (lf 1482915)) (node (lf 11879686285) (lf 136354006106264) (lf 102264245534736) (lf 11879686285))))) (node (node (node (node (lf 155659) (lf 166029477363750) (lf 14094516378) (lf 128652524994576)) (node (lf 86871016292486) (lf 1396146124410372118) (lf 13429720636300764741676) (lf 16241680498)) (node (lf 7969822190145161560200) (lf 1581239) (lf 3293443) (lf 16242221170)) (node (lf 1876141) (lf 183623811121166) (lf 3457359) (lf 1876141))) (node (node (lf 11208302727) (lf 106114751733905) (lf 1908965) (lf 133051108442136)) (node (lf 5570256915) (lf 66524279136281) (lf 132506722107568) (lf 12482797626)) (node (lf 1302559) (lf 106115557171377) (lf 3473695) (lf 1302559)) (node (lf 3288670247) (lf 12470512450370236071954) (lf 3162467) (lf 3288670247))) (node (node (lf 1812062219) (lf 133603213615283) (lf 66528037642343) (lf 10940039198)) (node (lf 47830836387863) (lf 136902151184553) (lf 66528306159701) (lf 128655746220096)) (node (lf 35736342749201) (lf 118210990497927) (lf 3506479) (lf 35736342749201)) (node (lf 3959791659) (lf 1540279456911376406) (lf 3285391) (lf 3959791659))) (node (node (lf 9664831626) (lf 7852171285) (lf 9150634525732254580904) (lf 12482723875)) (node (lf 118209782161559) (lf 12550824091) (lf 136905573990584) (lf 131955757547606)) (node (lf 319523) (lf 15638143177) (lf 3350935) (lf 319523)) (node (lf 4094009387) (lf 66526426882073) (lf 3187075) (lf 4094009387)))) (node (node (node (lf 1335431) (lf 1450033) (lf 1585320401054597152) (lf 10200776728)) (node (lf 7674566190327676371080) (lf 12282388647) (lf 16175177901) (lf 105565330604086)) (node (lf 32437673631771) (lf 1499295) (lf 3482023) (lf 131956831289446)) (node (lf 3691323431) (lf 7583965261) (lf 3342675) (lf 3691323431))) (node (node (lf 11208417415) (lf 864788446778294416) (lf 1612345848116297798) (lf 12214255644)) (node (lf 12013707411) (lf 94298575369917379513745432) (lf 7852679219) (lf 15369453626)) (node (lf 1288047087694594062) (lf 680003) (lf 3195173) (lf 1288047087694594062)) (node (lf 7046832169) (lf 16309182611) (lf 3342691) (lf 7046832169))) (node (node (lf 5033385995) (lf 133603213598867) (lf 108807751488355205353373736) (lf 10603749406)) (node (lf 47832446984211) (lf 9150449853405433594024) (lf 16443662517) (lf 14362001475)) (node (lf 53328528777241) (lf 126457260597382) (lf 3309875) (lf 53328528777241)) (node (lf 7181000715) (lf 972895731106496662) (lf 3482023) (lf 7181000715))) (node (node (lf 2080514063) (lf 16443154611) (lf 7181459531) (lf 14362001443)) (node (lf 118209782210711) (lf 35738222026781) (lf 942139) (lf 1876064)) (node (lf 1368227) (lf 1663051) (lf 3506497) (lf 1368227)) (node (lf 7315267629) (lf 66526963769369) (lf 3342715) (lf 7315267629)))) (node (node (node (lf 89070240874630) (lf 7583703081) (lf 1053968771944571042) (lf 102264782405656)) (node (lf 7674638256168252833928) (lf 828762948696850582) (lf 1657386792527921200) (lf 12214640694)) (node (lf 10671579283) (lf 1441187618913452080) (lf 3162391) (lf 133056611369066)) (node (lf 88859811120682653817520134) (lf 7583965201) (lf 3490135) (lf 88859811120682653817520134))) (node (node (lf 84122371432583) (lf 1466419) (lf 128108608643239) (lf 786460)) (node (lf 14161207443) (lf 136902151184567) (lf 134706483716307) (lf 133053390143546)) (node (lf 720663361889681550) (lf 1876169) (lf 3326245) (lf 720663361889681550)) (node (lf 11342766217) (lf 7852466261) (lf 3506535) (lf 11342766217))) (node (node (lf 13624254603) (lf 3825639475) (lf 136904835915977) (lf 15369224222)) (node (lf 47832446984199) (lf 4094124059) (lf 66527500640313) (lf 16107044931)) (node (lf 35736342700049) (lf 7047159881) (lf 3424567) (lf 35736342700049)) (node (lf 129204227498123) (lf 118211594469526) (lf 3309941) (lf 129204227498123))) (node (node (lf 122891) (lf 12685058197) (lf 130307900334251) (lf 1876131)) (node (lf 84628054252200188107210772) (lf 11658617006051033448476) (lf 16443613373) (lf 16241279072)) (node (lf 10773348927599370633250) (lf 15772246155) (lf 3293509) (lf 10773348927599370633250)) (node (lf 11611234445) (lf 136903761928345) (lf 9663905808) (lf 11611234445)))) (node (node (node (lf 4764852231) (lf 62126769446953) (lf 860261) (lf 10201333784)) (node (lf 1812127763) (lf 35737953558569) (lf 132507057856689) (lf 131953610063926)) (node (lf 12550627467) (lf 12953559225) (lf 3391773) (lf 136355683172466)) (node (lf 819747502366670982) (lf 14027391120) (lf 3440993) (lf 819747502366670982))) (node (node (lf 92919001391241) (lf 63225878470707) (lf 1044962122311188646) (lf 16107044892)) (node (lf 12080816274) (lf 106115288703129) (lf 134156727894194) (lf 12885688384)) (node (lf 35736342749213) (lf 6912925767) (lf 3359023) (lf 35736342749213)) (node (lf 15637815465) (lf 48934106587159) (lf 3342697) (lf 15637815465))) (node (node (lf 11476885643) (lf 3825639445) (lf 132506789159081) (lf 133051511095326)) (node (lf 118207768879251) (lf 11584825526706189451290) (lf 1693419987324829752) (lf 14362124374)) (node (lf 88521357598865) (lf 13490512009) (lf 3211577) (lf 88521357598865)) (node (lf 1053936882281627786) (lf 53332287348809) (lf 3424633) (lf 1053936882281627786))) (node (node (lf 253967) (lf 31339772698647) (lf 129758144512170) (lf 15704809578)) (node (lf 7969714099905612644488) (lf 12953559221) (lf 3162371) (lf 15705350250)) (node (lf 1417385) (lf 7315529805) (lf 3244363) (lf 1417385)) (node (lf 15906250925) (lf 1728715) (lf 105562780467216) (lf 15906250925))))) (node (node (node (node (lf 9518817198302440800262) (lf 166029477363726) (lf 193520556769360) (lf 131951059927056)) (node (lf 114909770817679) (lf 12416639155) (lf 16175177963) (lf 16643981347)) (node (lf 1269787) (lf 1581215) (lf 3326211) (lf 16643981413)) (node (lf 1876149) (lf 183623408467982) (lf 3490127) (lf 1876149))) (node (node (lf 10134610055) (lf 132504104607913) (lf 1941733) (lf 136349643374616)) (node (lf 82814444134824463330082835) (lf 66524816023605) (lf 1085497268139327664) (lf 117660227125306)) (node (lf 18144022454287) (lf 869298094524989600) (lf 3490079) (lf 18144022454287)) (node (lf 3825541159) (lf 16309215443) (lf 3228003) (lf 3825541159))) (node (node (lf 2885804043) (lf 133602810945683) (lf 66528037642281) (lf 100066161770526)) (node (lf 47832447000599) (lf 136902151184537) (lf 13724904574675183108148) (lf 131954281152576)) (node (lf 53328528793617) (lf 127007083520135) (lf 3522863) (lf 53328528793617)) (node (lf 7181017131) (lf 1540278906820018198) (lf 3375473) (lf 7181017131))) (node (node (lf 11543879818) (lf 12416622771) (lf 9150666052578913616040) (lf 12483584058)) (node (lf 118208171532435) (lf 846779546229620890) (lf 136904768684216) (lf 133055269191766)) (node (lf 352291) (lf 14564270217) (lf 3375425) (lf 352291)) (node (lf 7315234859) (lf 66526963769429) (lf 3219847) (lf 7315234859)))) (node (node (node (lf 1204363) (lf 4362477613) (lf 1859683) (lf 86871619387416)) (node (lf 7674638247921714299016) (lf 12282388631) (lf 1080994218402152620) (lf 12214362166)) (node (lf 32437673615379) (lf 105565600006302) (lf 3514795) (lf 133056342933606)) (node (lf 6912548903) (lf 6510223433) (lf 3359063) (lf 6912548903))) (node (node (lf 13355901063) (lf 1080969475564863656) (lf 1612345848116297766) (lf 12482723868)) (node (lf 14161191059) (lf 101717107974297) (lf 7718330419) (lf 126456320278586)) (node (lf 1288047087694561294) (lf 811075) (lf 3227941) (lf 1288047087694561294)) (node (lf 7046897705) (lf 133055269986450) (lf 3359079) (lf 7046897705))) (node (node (lf 5033517067) (lf 6863008549520194945170) (lf 136905372803303) (lf 117658348077086)) (node (lf 30238650327047) (lf 1531963) (lf 16712114357) (lf 786499)) (node (lf 35736342732817) (lf 1646665) (lf 3326259) (lf 35736342732817)) (node (lf 90068884532266470469812234) (lf 118761685926038) (lf 3506545) (lf 90068884532266470469812234))) (node (node (lf 139279) (lf 12685090997) (lf 7181262891) (lf 14362632278)) (node (lf 118209782145159) (lf 33539064438813) (lf 876603) (lf 15435874400)) (node (lf 1400995) (lf 7181279307) (lf 3522881) (lf 1400995)) (node (lf 7315365933) (lf 136903762043081) (lf 3416479) (lf 7315365933)))) (node (node (node (lf 1105927) (lf 4362477585) (lf 1089997568963535010) (lf 105563317338136)) (node (lf 1204243) (lf 1515577) (lf 1657386792527724592) (lf 15369420854)) (node (lf 10671579275) (lf 1441187618913452064) (lf 3293463) (lf 136355146301546)) (node (lf 127005875314855) (lf 62128917192721) (lf 3539287) (lf 127005875314855))) (node (node (lf 110510650499207) (lf 32439284441139) (lf 127008828350631) (lf 1875996)) (node (lf 12013756563) (lf 101717107875993) (lf 134706483716275) (lf 136351925076026)) (node (lf 1318945) (lf 1867976) (lf 3162407) (lf 1318945)) (node (lf 15637749927) (lf 5973385237) (lf 3539303) (lf 15637749927))) (node (node (lf 10403045515) (lf 4094074931) (lf 136904835915945) (lf 126454441230366)) (node (lf 84023517438318590189256710) (lf 3959840811) (lf 1693419988130267224) (lf 16241279043)) (node (lf 53328528744465) (lf 14027399367) (lf 3473719) (lf 53328528744465)) (node (lf 129205167022219) (lf 1777753) (lf 3342709) (lf 129205167022219))) (node (node (lf 2080497671) (lf 16443154581) (lf 130307900137643) (lf 15435874339)) (node (lf 84628054252200188107210760) (lf 12953559227) (lf 2007229) (lf 16643981408)) (node (lf 1384611) (lf 15705137290) (lf 3342661) (lf 1384611)) (node (lf 15906218155) (lf 136354006221000) (lf 86871082516496) (lf 15906218155)))) (node (node (node (lf 2617434119) (lf 106114751766673) (lf 893029) (lf 126454038577176)) (node (lf 3422740499) (lf 35737953558553) (lf 132506990739664) (lf 133053121708086)) (node (lf 33537051025429) (lf 12953559217) (lf 3359007) (lf 33537051025429)) (node (lf 1035927981128999074) (lf 1728595) (lf 3490145) (lf 1035927981128999074))) (node (node (lf 110511187435657) (lf 92487031319405306755432466) (lf 127558852591782) (lf 16241279004)) (node (lf 1237015) (lf 136902151184565) (lf 134156727763122) (lf 12885729344)) (node (lf 53328528793629) (lf 6912794631) (lf 3408175) (lf 53328528793629)) (node (lf 15637881001) (lf 48934106488855) (lf 3359083) (lf 15637881001))) (node (node (lf 13624369291) (lf 7852204085) (lf 136904835670185) (lf 136350046027806)) (node (lf 87421443301511) (lf 12685107379) (lf 136905641238713) (lf 15369683030)) (node (lf 106113677861009) (lf 14564335817) (lf 3391803) (lf 106113677861009)) (node (lf 1053944578863022218) (lf 66526963769431) (lf 3449251) (lf 1053944578863022218))) (node (node (lf 87420906365067) (lf 1396146674501828646) (lf 129758144315562) (lf 16107044899)) (node (lf 7969822190145161576596) (lf 12953559213) (lf 3187075) (lf 16107044965)) (node (lf 1482921) (lf 5436448781) (lf 3342667) (lf 1482921)) (node (lf 12684992653) (lf 1728667) (lf 9664225296) (lf 12684992653))))) (node (node (node (node (lf 1138823) (lf 166029477330958) (lf 193520556769312) (lf 133050571571216)) (node (lf 97317584773257) (lf 101717107957911) (lf 132507057873069) (lf 16644333688)) (node (lf 17044376608787) (lf 1532087) (lf 3350935) (lf 16644874360)) (node (lf 1026919682631073954) (lf 1712209) (lf 3539279) (lf 1026919682631073954))) (node (node (lf 11208351879) (lf 132503030800529) (lf 2007269) (lf 10603446300)) (node (lf 10134659219) (lf 66524816023593) (lf 1990771) (lf 12483035194)) (node (lf 17044242358287) (lf 581699) (lf 3522847) (lf 17044242358287)) (node (lf 3825606697) (lf 14430134419) (lf 3260771) (lf 3825606697))) (node (node (lf 5033287691) (lf 102816619585683) (lf 108807456308923179341512744) (lf 102265185058846)) (node (lf 30238650327059) (lf 136901614182553) (lf 16712114419) (lf 133053792796736)) (node (lf 53330676293663) (lf 127008023044231) (lf 3162419) (lf 53330676293663)) (node (lf 3959775243) (lf 118211661586583) (lf 3441009) (lf 3959775243))) (node (node (lf 1171471) (lf 12685058227) (lf 1925227) (lf 12885426211)) (node (lf 118209782145171) (lf 1548349) (lf 1121530463204868280) (lf 136353804124246)) (node (lf 417827) (lf 15638012041) (lf 3440961) (lf 417827)) (node (lf 4094042157) (lf 66526426865689) (lf 3244411) (lf 4094042157)))) (node (node (node (lf 1335435) (lf 7583703085) (lf 106994141370980030466244642) (lf 10939990040)) (node (lf 7674638256168252850316) (lf 100617327796375) (lf 1974385) (lf 117659958689846)) (node (lf 32437673615371) (lf 1581121) (lf 3547567) (lf 136354877866086)) (node (lf 6912663591) (lf 7584096337) (lf 3424599) (lf 6912663591))) (node (node (lf 13356032135) (lf 1080969475564863632) (lf 1612345848116068390) (lf 12885426204)) (node (lf 10403111059) (lf 136901614297269) (lf 7718199347) (lf 128655343566906)) (node (lf 1288046537603203086) (lf 696397) (lf 3260709) (lf 1288046537603203086)) (node (lf 11879653543) (lf 5973385299) (lf 3424615) (lf 11879653543))) (node (node (lf 9597722763) (lf 8929043885775664726162) (lf 132506789404873) (lf 10603986974)) (node (lf 47830836371463) (lf 4094124083) (lf 1117027414004498612) (lf 15435874371)) (node (lf 53328528777233) (lf 5973352521) (lf 3359031) (lf 53328528777233)) (node (lf 102815948431499) (lf 972895731106496662) (lf 3539313) (lf 102815948431499))) (node (node (lf 2080497675) (lf 12416622741) (lf 13355929156955920744490) (lf 786467)) (node (lf 6715326495144419672198) (lf 35738221977629) (lf 207815348928570) (lf 15704342624)) (node (lf 1466531) (lf 7181262859) (lf 3547567) (lf 1466531)) (node (lf 11879686315) (lf 119311441666201) (lf 3383707) (lf 11879686315)))) (node (node (node (lf 1006706695) (lf 7583834161) (lf 1089999767986790562) (lf 10201096216)) (node (lf 1812111379) (lf 35737953558581) (lf 1657386792259289136) (lf 126456051843126)) (node (lf 12550660251) (lf 1441187618913386528) (lf 3522841) (lf 133057014022256)) (node (lf 127004935774343) (lf 132505178546321) (lf 3318163) (lf 127004935774343))) (node (node (lf 92919001325703) (lf 63225610018867) (lf 127558852821190) (lf 15435874332)) (node (lf 14161240211) (lf 136901614297257) (lf 133605898215603) (lf 12885450816)) (node (lf 18144022470681) (lf 1630279) (lf 3162411) (lf 18144022470681)) (node (lf 12416589993) (lf 7852433429) (lf 3211625) (lf 12416589993))) (node (node (lf 11476787339) (lf 7852171315) (lf 136905372803273) (lf 128653464518686)) (node (lf 87421443301523) (lf 3959840795) (lf 1693419988130267192) (lf 16643981379)) (node (lf 53330676293657) (lf 14564270279) (lf 3506487) (lf 53330676293657)) (node (lf 837764100167843978) (lf 53332287348821) (lf 3252619) (lf 837764100167843978))) (node (node (lf 2080497671) (lf 1499191) (lf 129207851638955) (lf 15436374118)) (node (lf 101715094462601) (lf 12685107381) (lf 1941693) (lf 15435874405)) (node (lf 1417379) (lf 5436448843) (lf 3293511) (lf 1417379)) (node (lf 12685025453) (lf 119311374549144) (lf 100065222246416) (lf 12685025453)))) (node (node (node (lf 4764917767) (lf 132504104607917) (lf 958565) (lf 128653061865496)) (node (lf 5570224147) (lf 66524816023607) (lf 132506990739632) (lf 136351656640566)) (node (lf 10478020867438799962132) (lf 12953526449) (lf 3408159) (lf 10478020867438799962132)) (node (lf 1035920284480454790) (lf 47834460741651) (lf 3514795) (lf 1035920284480454790))) (node (node (lf 110512261243017) (lf 133602945179827) (lf 127008761233574) (lf 16643981340)) (node (lf 17044108140563) (lf 136901614280857) (lf 133605831098546) (lf 15369502784)) (node (lf 35736342749209) (lf 98531217821732469624815622) (lf 3440943) (lf 35736342749209)) (node (lf 15637749897) (lf 1540279456911474758) (lf 3244397) (lf 15637749897))) (node (node (lf 13624500363) (lf 4094074901) (lf 9150666052579048063144) (lf 12214255651)) (node (lf 118208171548823) (lf 12685107371) (lf 136905574121688) (lf 126458199326806)) (node (lf 105563922088088) (lf 15638077641) (lf 3522875) (lf 105563922088088)) (node (lf 1417261) (lf 53332287348761) (lf 3506553) (lf 1417261))) (node (node (lf 87420906365063) (lf 1396146674501828630) (lf 129207784521898) (lf 16107462768)) (node (lf 7969822186296669536392) (lf 864795044787683500) (lf 3227907) (lf 16108003440)) (node (lf 1876137) (lf 183623811153990) (lf 3359055) (lf 1876137)) (node (lf 8707709976289488486540) (lf 1663131) (lf 117657408552976) (lf 8707709976289488486540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120a38ec3a50791 0x85c2fd441d883a 0xe3c1bf471f8432 0x1c8e1ae83348e43) (w 0x1472392c5ef0b59 0x1c9e2b2851d8bde 0x177429f47298252 0x1bd2396c5af0e57)) (q (w 0x1592397c6ed0886 0xfac31047318bde 0x15b2399c7190de2 0x1cd618c856d8a1e) (w 0x1cde2d785dd0a41 0x149418c850d0ad5 0x1cee2ee85da8e73 0xc6426b873d8ace))) (q (q (w 0x1d061ae83f88e7f 0xcd23a1c411086d 0x17bc29d474587de 0x176c2ee859a8e8f) (w 0x13643a4c40b0bb7 0x1d360a3840a8e97 0x16623a7c44309a9 0x1d4e09687518a3a)) (q (w 0x16623aac5ef0bb1 0x1c942ec47578bde 0x1d6e28585b08eb3 0x153a29dc7310a75) (w 0x6d423247318eaa 0x1d762f785c48eab 0x16fa293c50f0a4d 0x120e241852d0bae)))) (q (q (q (w 0x17123afc18f0405 0x85c18c47618e8e 0x15042e585228ec7 0x1d9e175863a8ecb) (w 0x8123b4c0e107a1 0x125a3b5c6470392 0x171418c840b09a6 0x4a3b6c5650b32)) (q (w 0x151a3b7c16f0496 0xa7c13e45478bc6 0x84c22284928ee3 0xd541ae83d0888b) (w 0x1dd63b2812a8ee7 0xb4416987778412 0x504060812c8ef3 0x1df6132824c8ef7))) (q (q (w 0x1dfe0f881f509f1 0x13923c0c4850939 0x131c25e478387e2 0x1e1e24284788f0b) (w 0x1e2618b87270259 0x4a3c5c45709bd 0x167c2ce478d8cda 0x10243c8c56b0f1f)) (q (w 0x160a3cac3170f27 0x167c2c245838b96 0x154a2e5c5430b0b 0x1d4420447978a12) (w 0x15762f6855c8f33 0x4a334c6690025 0x199400946718ce2 0x1e6e3c883168ccb))))) (q (q (q (q (w 0x81c2a0c50b0a81 0xbfc27c479d8ad2 0x60c0c28425084e 0x19ce33980128f3f) (w 0xa023d0c5ef0a9d 0x1cf426c47a38e62 0x1e9e3d085648f4b 0x14342ab47a98502)) (q (w 0x1eb629282810f57 0x14842c7c5dd0b1d 0x16323d8c3c30f5f 0x1e5c290458d8bde) (w 0x125c28785ce8f67 0x14943d582828f6b 0x198633080128f6f 0x1b9a3dcc50f0a89))) (q (q (w 0x1eee35c868f053e 0x1a4434783dd0d3d 0x1efe2c685988f7b 0x1bd2286c50d0a49) (w 0x149634886bb053e 0x14bc11e85010a91 0x1b7433681868a03 0x19b62b883308a93)) (q (w 0x1f06212842709f1 0x141e0b985070a65 0x96e198825b0aea 0x12ea299c4c709c5) (w 0x16623e1c421084e 0xe9c1e647c58e8e 0x120e24181728f8f 0x11ea3e4c4c70975)))) (q (q (q (w 0x1e7418b47cb8822 0x1f3e2f7857e8f9b 0x16bc21747d18b32 0x1f5626384de8fa7) (w 0x1f4a3ebc5830a45 0x1cac2a945098a12 0x1cae13980ba8aa7 0x16023e9c7b10259)) (q (w 0xbac31b47d98bba 0xbac35947db8d5a 0x110c21747dd8c7a 0x1f8639c812c8fbf) (w 0x2ea054c0a90175 0x109c25c47e384d2 0x1d9409647e58842 0x5ac0cf47e7840e))) (q (q (w 0x6bc0da84a2833f 0x127c1af84628fd3 0x42c31b47eb8942 0x13823f6c6ad0caa) (w 0x128a3f7c423084e 0x17223f8c35d06c6 0x17bc2de47f38a16 0x17be10a83188b7b)) (q (w 0x1faa3fac7610925 0x60416547f7837a 0x6dc11547f982f6 0x1ff63a283ca8ff7) (w 0x13ea2a9c5530411 0x5cc00285290bc6 0x7160e281cb0fff 0x13620e5c44109ad)))))) (q (q (q (q (q (w 0xfac26c44c38986 0x1c5414f86c29003 0x81429d83169007 0x13f427d8004900b) (w 0xa0439884da89f7 0xa7414f862489fb 0x6760b5819c8e63 0x1362287c50f0abd)) (q (w 0xa8c400455f8546 0x201e1f587491003 0x1052404c18f0861 0x155220ac1710842) (w 0x16423f480b8a16 0xa7c18c480d80ae 0x204622184da901f 0x15fa409c48508f5))) (q (q (w 0x142c2b4457f8eba 0xa7c324450b8b92 0x1d763fa82048b93 0x1fd608c83a70805) (w 0xc5440ac7a704fd 0x16c640585b0902f 0x812405c44f0939 0x85430247618ec2)) (q (w 0xa8c3644819842e 0x20761d284029037 0x135a2eec5dd0b5d 0xbc1e947a38f46) (w 0xd5c1e6481f8056 0x12840dd84629043 0xc2c3454463893a 0x8c40bd822e9047)))) (q (q (q (w 0x10bc2d88280845f 0x16c63b084948463 0x4a2a2c7b50a89 0x1e5c13f460f8c1e) (w 0x8d411c87fe8ec3 0x5d60ba80128f6b 0x104a412c40d0975 0x1e6c20344138842)) (q (w 0xe561ca840a8f37 0xf322e6c59f0b99 0x1d143b44827874a 0x20ae1ef84069053) (w 0x20b626f81bd09c5 0xc62410c82107a5 0x14040b947a78f4e 0x13ac1d287168a03))) (q (q (w 0x4a43d783c0905f 0x20ce3a884069063 0x10f241ac0c30251 0x12e241bc35f06aa) (w 0x1ecc09648398822 0x1e9418a483b84fe 0xe043e884048f4b 0x1134251483d871e)) (q (w 0xf0c3df840a907f 0x82c22084a29083 0xaa418c84db1087 0x211e3a8840a908b) (w 0x42c09448498256 0xfac3a484da9097 0xf7c3d847498886 0x167241ac8350186))))) (q (q (q (q (w 0xe3c24a459d8b9a 0x21361c784088b9b 0x164a427c7d106fd 0x1ecc13f47ab8f56) (w 0xf043d7812c90a3 0x2156423812890a7 0x67a42bc38f0921 0x15d4198419f835e)) (q (w 0x153e3ab854e8aeb 0x164a42cc27f080e 0xd2c1e445938b3e 0x15662b785588b3f) (w 0x216e1e4802d0799 0xcec1df459f8b3e 0x217e068812890bb 0xcc42d185e30ae1))) (q (q (w 0x2186221842a8ae3 0x218e2cd858f0781 0x115421c81b109c9 0x219e14284ba90cb) (w 0x11540cac1950871 0x10dc3aa843e90d3 0x21ae22684de8eab 0x21b60e0836b08f9)) (q (w 0x11f2198c5730661 0x176c26a457383aa 0xe043e8840890df 0x100a439c06b10e3) (w 0x34413f48758236 0x16be3ec85ae90ef 0x1c822d6c7570b59 0x113424e47578676)))) (q (q (q (w 0x1ae035812a8fb3 0x1f8a43cc29d0631 0x5c420947e38156 0x66e0b5819a8827) (w 0x105a267c427099d 0x5bc127441782e2 0x75e0b681d6849f 0x76a0ecc16d03b1)) (q (w 0x5bc12641db82da 0x7760b681dc849b 0x117a246c4250919 0x108c230445f8846) (w 0x1196211846488c3 0x111a3bec16f0ef9 0x107c26244478836 0xcfe193833e898b))) (q (q (w 0x7321b8c32906e1 0x106c22441cd82ca 0x112e20d844a8893 0xe8a11ec1670479) (w 0xcac1d043a38656 0x64e0b181928743 0x712207c169081d 0x140c00241c582ca)) (q (w 0x141628280048a07 0x292002c4ff0009 0x14a40b940a58a22 0x1446295817289ff) (w 0x5ca294c52d02e5 0x14c40b9452b8a5e 0x14b62f384ee82e7 0x13ba297c5e909dd))))))) (q (q (q (q (q (q (w 0x17b428d44ef8bd6 0x2962f680a48a37 0x168a28bc56f0a2d 0x178c28945318bc6) (w 0x14d62f185348a27 0x144229bc5e30a6d 0x175c2d245118bca 0x162eb80048adf)) (q (w 0x169a294c5d70a51 0x170c29545a38b86 0x14562cb85148a57 0x16222bbc5970aed) (w 0x165c28145898b2e 0xcc62cb83308a07 0x14122a6c5630a99 0x5ac00945058ac6))) (q (q (w 0x5e60bc801282d7 0x4a0b8c1710025 0x5bc009416d82da 0x5de0bb801282df) (w 0x4a2b1c6430025 0x1a0c00945978cee 0x169e33f80128b4b 0x4a2e1c6290025)) (q (w 0x19ec00945d78d0e 0x2e00581868027 0x61a007c00f030d 0xcb420740118022) (w 0x108420b41878832 0x105e0a08834881f 0x1df20ccc1990499 0x2c0b74287850e)))) (q (q (q (w 0xbac18a4419801e 0x179628584948bc7 0x4aa2a5c5030a95 0x17a61c285e78fae) (w 0x136a2f5c5050b55 0x11042f6c3190e7a 0x18a6250849d0416 0x20922f3c5e70701)) (q (w 0x30c41846438466 0x19ee06283c08cef 0x111a198c3310b71 0x125a2dcc5110b6e) (w 0x10aa33fc3190a16 0xa41e946838676 0x1cf60a8879a8d0f 0xc52412c01b067d))) (q (q (w 0x113c21b483582ae 0x104443ec34110f7 0xd641aa849c90ff 0x12841af849e9103) (w 0x221613a80fe9107 0x20961c0882506fd 0x128a3b4c3470ed1 0x104423c48878452)) (q (w 0x222e26584ba9113 0x64282488d847e 0x223e1c1837f008e 0xf0c04f83a30b16) (w 0x11c1b8409f877e 0xf42448c38306fe 0x141c2dd4893866e 0x225e278849c912b))))) (q (q (q (q (w 0xc5444cc791080d 0x2084148843c9137 0x13ea44ec341089e 0xd0419a489f8082) (w 0x228e07188269143 0x10e2452c88f0af9 0x101a453c43f06b2 0xbac39e486390c6)) (q (w 0xcdc05e83d29153 0x22b644083c89157 0x1e02457c7990251 0x9fa458c35d06c6) (w 0x8cc13f48b38956 0x22c445648b58ab2 0x90c25d48ad890a 0x113c20a48b78996))) (q (q (w 0x40c05380ba9173 0x8a425040a78202 0x10dc017819a9177 0x1394144802f8872) (w 0xcd245ec43910ca 0xfcc19a48bf87da 0x230e16284e49183 0x1382462c44d1179)) (q (w 0x11ea463c4cd055e 0x6dc27248c985be 0x232e2428459093e 0x1292466c3ab097d) (w 0x167420448cf8442 0x234e1b1833491a3 0x235626482430979 0x13922b8c571030d)))) (q (q (q (w 0x122c27c48d7852a 0x236e22b833491b3 0x118246ec00701dd 0xf7c33d48df8376) (w 0x238645883f48cf7 0x101a471c58d077d 0x34409645db8bb6 0xea407383cc91cb)) (q (w 0x23a6458833491cf 0x128a39ac7350b41 0x99c12648eb836e 0x23b62ce840a84cf) (w 0xd8c3aa48ef8922 0x21bc2054755886e 0x23c616384e490df 0x98426b445588aa))) (q (q (w 0x23d626684e291e7 0x20ea47bc72309bd 0x13c426f48f98182 0x23f626584f891f7) (w 0x5aa47fc38f092d 0x96a480c02b0166 0x69c0f4837d076a 0x1a7a08fc121023e)) (q (w 0x104423f41218552 0x7a61c88408834f 0x96e1f582a91135 0x14121bec53b0409) (w 0x13fa086c10d021e 0x5ca1dac20d0422 0x1982481c20d0422 0x2c34a8011001e)))))) (q (q (q (q (q (w 0x1f4e06187d2920b 0x2412483c7d10701 0x110c2f649058d2a 0x1d6421745ed842e) (w 0x1cec3a7475989b6 0x19843b788cc9213 0x90c26484ba9217 0x95c2e984c4921b)) (q (w 0xdfc1bc84908ba7 0x17142d985850716 0x53c31343798e4a 0x243e27b82e48923) (w 0x13f2488c26b049d 0x10dc21f84410312 0x15162a282069227 0x5ba3d4c7a90631))) (q (q (w 0x9ac12649158162 0xd2a48bc4bf0972 0xf4c1e6834b86ae 0x246e1d284be9233) (w 0xe9425c826b097d 0x24760f187fe84d7 0xe94135824d097d 0x1ea614e87a8923f)) (q (w 0x10dc21f81b50335 0x208641083349243 0x1ffa491c3630879 0x17e20c8c191031a) (w 0x1fbc38349258432 0x24a629b84fe924f 0x21e211dc23b04f9 0x14ec1014879842e)))) (q (q (q (w 0xd8c1ac83d08a77 0x15943d0827c9257 0xf34014834a925b 0xa421f434b87a6) (w 0x22841e9492f804e 0x24ce1d688749263 0x24d60e181c70ffd 0x10e249bc18f0dd9)) (q (w 0x115c24e4939889a 0x11ec24484189277 0x1df4132842305c2 0x24f6271882d09be) (w 0x12ec17083fb08fd 0x138249fc4c70972 0x9343be818511a6 0x12e405c893d127e))) (q (q (w 0x1d7249ec4c70976 0x1ec2fa475d842e 0xe4c24b493f80da 0x23be1c788ee9283) (w 0x180249bc9370d21 0x241c20549438726 0x3441e04907871e 0x1f4e19d87d2928b)) (q (w 0x1ac432c810b0c75 0x252606087e0928f 0x20ea4a5c48708f5 0xe3c1c0494d81a2) (w 0x14262848580929f 0x19224a8c33b0eae 0x2c2d2495380f6 0x19924aac703001e))))) (q (q (q (q (w 0x44355800f0016 0x256619d865492af 0x194c005800f0ac5 0x13e24adc6530022) (w 0x44334495d899e 0x257e35f800b001e 0xd222edc5db09b1 0x104421f4961914e)) (q (w 0x1b0419d86b892c7 0x259e208843892cb 0x25a617c848912b9 0x100a4b5c7250859) (w 0x25b605c837586ea 0x11ea4b7c33b11c5 0xe3c20549718912 0x25d63e7838092e7))) (q (q (w 0x24624bbc485093d 0xb0c00549798752 0xe44205497b857a 0x25fe3e7838492fb) (w 0x2224c0c4c709f1 0x123427c498380ca 0xf3442d80ee930b 0x26264968312930f)) (q (w 0x124a4c5c47d0cad 0x263e10b898d8886 0x10e421b83550fd1 0x89c4ad443788b6) (w 0x113424f49918442 0xdac236898a9327 0x1ee43e782050702 0x24fc20485a10b32)))) (q (q (q (w 0x53c441820b03de 0x193c1c3848b0c4e 0x196a4c5c3970bea 0x262c19a499589d6) (w 0xbdc27c498b8ca6 0x236c2514997899a 0x126447b49998ca6 0x1cd420344998ca6)) (q (w 0xaf4306864902ae 0x13841ea88c1052a 0x1cd6266865309be 0x2664105849b0c9e) (w 0x126626689970932 0x139427881b7093d 0x23aa4ccc459105a 0x266e329872308b2))) (q (q (w 0x1c8c4cd889709c1 0x225e22c86531332 0x256a4ccc4e90cb5 0x126624c8897912e) (w 0x126432384c71329 0x133426f4499905a 0x267632983349337 0x121427c499f88ae)) (q (w 0x256c4cf899a9343 0x82c39a44998932 0x194c391864f0946 0x12664cf8499112e) (w 0x24f239ac3970669 0x1d0a433c41110ce 0xd2244bc36306ae 0x17c0eb43499262)))))))) (q (q (q (q (q (q (q (w 0xbc1ac83489337 0x924058899b02f6 0x104432980090172 0x158c1a283348693) (w 0xb8402f86530692 0xd141d5856285c3 0x17c17084bf066a 0x158a170c4110ca6)) (q (w 0x81a1a4c3ab06e6 0x13c425c499f8b96 0x11ec1a283491347 0x194c19a841105c2) (w 0x24fc105808c85c3 0x19621a4c2090406 0x24fc1c183930946 0xba1c9c08d0bea))) (q (q (w 0xe4c0d7895b111a 0x1441a485430b0a 0x22240fa8337101a 0xd54170847f0382) (w 0x229c0c4835b06b2 0x268a028c411133a 0xd1402885630756 0x10441708889133a)) (q (w 0x12243bf87ca80a3 0x12ec11f886912b6 0xb8620884c7127a 0xcd21a4c37308fd) (w 0x22344ad4393889e 0x6d400381d31242 0x1443a18411087e 0x243648681d690d3)))) (q (q (q (w 0x267625d824303ad 0x6d40fa895b0996 0x1443a18411087e 0xc1c0eb49a390d2) (w 0x151c1da8202934b 0xa0413e809d047a 0x135c2f087b90ab2 0x19041808649053e)) (q (w 0x129c0eb82cd0ca2 0x7040c487430882 0x191432e84c104a2 0x604486899d134a) (w 0x1044028843f10d2 0x6660cc8562813b 0x66400482491241 0x21a44668199887e))) (q (q (w 0x6d404e895b03a2 0x1443a18411087e 0x262e4c584a0921b 0x80c3a385c51281) (w 0x24bc04685f50432 0x24341af83670ac6 0x131c4c5865908ca 0x7cc0e881990976)) (q (w 0x268c04e895b03de 0x62422081c110d2 0x1d0c208843f036a 0x1754262409d80a2) (w 0x135c107850707ce 0x1764249844509b6 0x9f42aa87a10fe6 0xac07f860d0546))))) (q (q (q (q (w 0x62432886411242 0x9941348645087e 0x132c25d8233047e 0x1d544ad836704a2) (w 0x122432e865908ca 0x129c32982e1090a 0x1d0c21f81b50882 0x27423d848100a2)) (q (w 0x114c19a40518822 0x1ad41f18612813b 0xf741f1861a8333 0x18941ef86f485c3) (w 0xfac30c42e185c2 0xfac30643e78db2 0x1d5619d842e888b 0xb8617083e70dcd))) (q (q (w 0xf9e1e483590b3d 0x21a637783df0c3d 0x195a486c3dd0d91 0x1dac102838110da) (w 0x1dae2fa893f0722 0x4a028c0510cb5 0x1bec4bd800f0022 0x1392436c2c3057a)) (q (w 0x137a4a0c3c906b2 0xccc213842307ee 0x262e3c7840492f7 0x2676183830b0c8d) (w 0x1a724d1c38f0d35 0x234424b49a589d6 0x269e03d812e91a3 0x4aa4d4c07b0259)))) (q (q (q (w 0x5443ca49ab80f6 0x4420c479585d6 0x174e25585d28833 0x25024b4c18112d1) (w 0x58c0c8494187da 0x96e0ab825a8323 0xe0a246c1f50919 0x26b619d839100da)) (q (w 0x1a1a4abc6ab12ad 0x109424f4687804a 0x52c31749af8846 0x10e445384649363) (w 0x266e4cd84789367 0x7bc0eb49b588f6 0x26de3e5888900be 0x11224dcc32309f1))) (q (q (w 0x442eb4449912a 0x175e383800b001e 0x100a44ac961087d 0x3ba4b0c40f096e) (w 0x133c46c49bb815e 0x18e03181fe937b 0x2c007801102e1 0x440b549bf8842)) (q (w 0x270e1d284b89383 0x14124e2c3a510b5 0x21324e3c109020e 0xdcc43a49c98f1e) (w 0x272e1ab833490eb 0x10f2267c4cf1309 0x13924e6c413068e 0x27a4e7c35f06ba)))))) (q (q (q (q (q (w 0x31427e409f8676 0x4a27ec2a307c6 0x1bec008800f0016 0x44005816c93a3) (w 0x1384279849e93a7 0x139439184a293ab 0x5fc112845913af 0x134449389d693b3)) (q (w 0x275e268892711b6 0x276e27c849b09c1 0x1bca396c72d040d 0x275a4eec4e9080e) (w 0x113401749db93b6 0x204c27489d093bf 0x3c005895502da 0x131c26689bf0022))) (q (q (w 0x87c4ec89db084e 0x13ac4ab49d793ae 0x1f244aa82f513b3 0x249c00889bf0832) (w 0x275c17d82fd09a2 0x278626384e093b7 0x2752198c3310895 0x275c4ed822508b2)) (q (w 0x13b418089568897 0xaf4242848b13a2 0x21b24eac44b0586 0x1f244aa84e91026) (w 0x26fc0b7816d13af 0x276e22582bd0586 0xb343be81d713ad 0xaf416189bf0566)))) (q (q (q (w 0xbd427c41d78896 0x109c0eb86ab13af 0xb0c15e89db0016 0x25da0ebc9d50896) (w 0x2554274886d1372 0x108c4eb877d0f92 0x27540eb800f084e 0xaf416189bf0566)) (q (w 0xc8c24f41d78896 0x27540eb80110846 0x13e422582bd0586 0x27540eb8011084e) (w 0x75e22582c3057a 0x112c24f84dd11b1 0x27540eb82fd043e 0x18e0ee806283af))) (q (q (w 0x77627584e90d5d 0xace06880c10c31 0x19c2118c18f0461 0xc8e00780110016) (w 0x184c32380c30d49 0x1844061868e8897 0x1bac19142b38566 0x21b600889548647)) (q (w 0x172e10285cb0701 0x255634f818f0e1d 0x1c724dcc3a51041 0x1c724eac35906c6) (w 0xcd24edc35506ba 0x1ec3a949e393aa 0xe124f3c84d13cb 0x27ae19d89e980f6))))) (q (q (q (q (w 0x24724f6c0d10501 0x27be1038203008a 0x12a626b84a90859 0x1dc421684c10c85) (w 0x1cec3cb85dd09ae 0x27c60e889708c87 0x80a4f9c07b0c9d 0x14744d549f58382)) (q (w 0x85c18b49f78aca 0xa7409f831493f3 0x27f611c828293f7 0x3840b649ff8136) (w 0x1ec3f34a0181b6 0x85403487e09407 0x15362a685d4940b 0x1756213842309bd))) (q (q (w 0x206640c871f0d89 0x8b2503c1b70459 0x8b6047808b0372 0x282614e881510f1) (w 0x22ea505c33b0705 0x1a432648bb890a 0x20d61548834941b 0x80c10380450399)) (q (w 0xa8414c8506808b 0x284603d864c941f 0x23fa509c8a70669 0x51c36c48ff8886) (w 0x285e0c48282942b 0x138a50cc5991099 0x13ea50dc4c9057a 0x11444bb4a1d819a)))) (q (q (q (w 0x72e26081ca943f 0x1e52510c4ed0dc1 0x220c19a4a23871e 0x14841678760944b) (w 0x13ac37247618252 0x9f2514c6a5144f 0x23042714a2b8312 0x27242b54a2d898e)) (q (w 0x1fc447d88829393 0x149c03548fb88ae 0x1522035c4090b42 0x12244c04a2f85fa) (w 0x13b427586e10dca 0x10c40e481869463 0x35400c801f0412 0x8e41da85310a26))) (q (q (w 0x9f4140823b046a 0x1fc419a423b831e 0xa840c5827c8fe3 0x61c0d5842c9467) (w 0x141427d85ab09fe 0x80c104806f00ea 0x31c50e4a35831e 0x28de0c3842c943b)) (q (w 0xb5451a820d0405 0x1c943b882350472 0x13ac2b287470f42 0x63c0a3831509da) (w 0x80c12d823a946b 0x15943a387a10e4a 0x1b643658a35031e 0x289211dc6db0cd6))))))) (q (q (q (q (q (q (w 0x28e63718a35890a 0x1b74189820b042e 0x1e8416a87709477 0x1b8451d85650476) (w 0x1ae437387bb09da 0x1dda11dc68f031e 0x1b64326814700f6 0x115c4bb47778d72)) (q (w 0x82c10b86e3066a 0xa544f04a3d8dba 0x15942168a3b0882 0x80c29f87470bba) (w 0x1a3c0c782d5147a 0x13b4370893d081a 0x1ae411d84eb0dca 0x230430c4a3f8d4a))) (q (q (w 0x262414a829d0a66 0x1b843728a3f147a 0x63c11d84ed09d6 0x1ae434786a50dba) (w 0x6428980d48477 0x8241408801076a 0x1d1c3d0873b0406 0x48c51d85650ace)) (q (w 0xb5425d87770982 0x8cc11a823905ae 0x1b64347866b0db6 0x1b7c27686e10822) (w 0x1b9c3dd84eb0dca 0x1dc435286b90476 0x28ec2b287a10d1e 0x1eec37384ed0dc2)))) (q (q (q (w 0x284a289c6a50d72 0x104428987778312 0x13b427586e10dca 0x8ec36f86a50dba) (w 0x2626208893c8a27 0x13b427586e10dca 0x1a9411d86df0a26 0x144e03987b48477)) (q (w 0x8ec51dc2eb0c61 0x193211dc6b90d4a 0x28fe0938a3d860a 0x28f2517c2fb145d) (w 0x20dc4054a41943a 0x1b741078a389487 0x1bc51e4a398416 0x1b8c24287ea948b))) (q (q (w 0x29143da81a10426 0x80c00c820b1472 0x1b7436d86cb0412 0x291e0c784290cd6) (w 0x110c371822512ed 0x7c2f54a498882 0x17ae216842f030e 0x28bc2a4848511f9)) (q (w 0x29262218a490dc6 0xf942d185d10989 0x10b426b84db030e 0x1b8c10f89769497) (w 0x292622084431492 0x293639d85dd1495 0x291e0c78a470501 0x1e843ad85d91495))))) (q (q (q (q (w 0x293429f8a470aaa 0x8d40c786e10dce 0x1ed403a8a3c948f 0x8241018a451472) (w 0xa8433586db0d96 0x4bc51e4a4d8dce 0x16a419e8503148a 0x1434216842f030e)) (q (w 0x293429f85430bba 0x8e40c7866b0d96 0xb54523827905ae 0x13ac37086e51492) (w 0x1a9436c823b09da 0x28f2523c68f0dce 0xb6c104801b021a 0x12ea526c66b0d96))) (q (q (w 0x1b2c2f58095049a 0x10b420686e50cd6 0x140a527c68f031e 0xb64527833d014a) (w 0x16241d08a4d038e 0x94413185a90b56 0x292c0c384c107ca 0x10b421784d709b6)) (q (w 0x15043ad855d0bb2 0x9f42aa85510f42 0x63c36c866b0d96 0x13ac3728a490d1e) (w 0x1b9c35284ed0dc2 0xb6a052ca470476 0x15642878283147e 0x16ac0c3842d0b6a)))) (q (q (q (w 0x8241018a39141e 0x63c370866b0db6 0x43c28a80d484c7 0x7c0c385eb0b52) (w 0xa0c216842f13fe 0x15743cb85dd05b6 0x1b2c131853d0a7e 0x356151818f0cd6)) (q (w 0x16d42ac8a410505 0x13fc2d58187085a 0x3540e381c3141e 0x291c05282990542) (w 0x1b6c365818f1492 0x1b9c11d868f0cd6 0x13ac37284ed0dc2 0x113c37140a58d4a))) (q (q (w 0x3560d08213005e 0xa0452280190f69 0x98e33586db0d96 0xd542ff815d0121) (w 0x18643a1821906b6 0x135c4008441088e 0x16ec13187a10bb2 0x82c51c80d50a0e)) (q (w 0x1b6c104820300ce 0x8d436f84110cd6 0x3fa06ac34d0d1e 0xd6c16082198176) (w 0x186405e8743005e 0x135c40082810882 0x35429f873b0f2e 0x225c119888b0d1e)))))) (q (q (q (q (q (w 0x1b7c36e8411066a 0x28e403c851281ab 0x1b6c36582090406 0x8d634786a50cd6) (w 0x8d42a1850d134d 0xeac06a82a104f2 0xb5425d84bf0982 0x1b64347823305ae)) (q (w 0x1b7c182864d0822 0x13ac37284ed0dc2 0x13fa06ac23b0d4a 0x4bc13e8a1d0532) (w 0x253c2c385270ab2 0x204c1b586e30426 0x7040e382d9034e 0x1b2c10382091472))) (q (q (w 0x104436c866b0db6 0x13ac37284ed0dc2 0xb6c0858630838f 0xa6406680c7126a) (w 0x1e5c519827d0506 0x71c29e853f0aba 0x19ac36d86cb01aa 0x193403d86e70d1e)) (q (w 0x29436f823b060a 0x1b7c20887770d4a 0x13ac37086e5014a 0x29635286dd09da) (w 0x35603a806f0a05 0xb0c5178a310a91 0x234c4f041c7857a 0x1b940e3c1c70a66)))) (q (q (q (w 0x1a9436e80a509d6 0x70c10140a58476 0x119c5248a368387 0x2e41264235894e) (w 0x31e0638a3c84c7 0x292a13cc2ed0c61 0x1e843ad85d911e6 0x140a16dc27d0aaa)) (q (w 0xa0c52280c70032 0x16d43dc85590412 0x283c0b985ab046a 0x9e416d82990542) (w 0x1b6c365818f1492 0x1b94370868f0cd6 0x1de409e86308033 0x193403d87770db2))) (q (q (w 0x6436f8411060a 0xb3c11d86d90dba 0x13b437080a505a2 0x6635284eb0dca) (w 0x1b9400c81c70dcd 0x1a9436e823b09d6 0x29624284a08033 0x1932063c4111425)) (q (w 0xeac12641c78566 0x1d9410242358972 0x9e6185864c8477 0x152216dc4111129) (w 0x11f2176c2af056e 0x152219ec1ef03f6 0x9e21d0c2270442 0x9b427c4279828e))))) (q (q (q (q (w 0x141a287c4cb0a0f 0x3643c6450784e2 0x27841b188de8a27 0x7a42ff45158a66) (w 0x1b9428785490442 0xc642b584eb0f1e 0x121414a820b036e 0x143c3fb89768a1f)) (q (w 0x26f2287c4850dba 0x6dc4db854903ee 0x143c51284850a0e 0x143e35286dd090a) (w 0x85c37388ff0dbd 0x1b8c3b185690fe6 0x14f614a86d90a1e 0x154615682e1080d))) (q (q (w 0x1f2a0cac1bd0329 0x26cc244818913ea 0x6420881950a92 0x1e3c29e8551144e) (w 0x1d8c2b2856b0e8e 0xa5428786e3042e 0x65636c80190d4a 0xcd405e803d01fd)) (q (w 0x18642b2851d1096 0x193412d83170c62 0x13e418582e704e6 0x6435286dd0996) (w 0x10544cd881284e7 0x1fac115820b04e6 0x1b6436e817d0302 0x121435c81950dce)))) (q (q (q (w 0x1e54318419591c2 0x15240dd8781070e 0x82c35c86d90d4a 0x18c41c8879484e7) (w 0x82c13982210bfe 0x289435c86d90d4a 0x6560ca84850dba 0x2892139c3971015)) (q (w 0x289c24286dd136e 0x23420cac6a5032a 0x288c318450f871e 0x1b8c35282170db2) (w 0x13120cac1950d72 0xece26b84db0766 0x14f637084ed0d49 0x154622783970945))) (q (q (w 0x65635281951441 0xbb41c381f70149 0xf543c785330812 0xb9c18b879b0ad6) (w 0x289c24280191302 0x82c51245558d4a 0x288436e84850aaa 0x1e6a2aac6d90d4a)) (q (w 0x1b8a2aec53307aa 0xc5c2b5878f109a 0x1b8c10b86d905ce 0x16260ca86b90aaa) (w 0x28ec275855d0dc9 0x6436c86a505da 0x1b8c10b86a51462 0x1ae40ca85890aaa))))))))) (q (q (q (q (q (q (q (q (w 0x1ae436c801904f2 0x9e612488cc832b 0x8f2176c29f0c55 0x854407454b8a96) (w 0x15763a9840a8aab 0x1c622c4c3370879 0x146408845a9909a 0x1ec4724111800a)) (q (w 0x16ee3b282088a33 0xcac1e245eb825a 0x2842a54631864e 0x214442f40a182ce) (w 0x1a43c4454b81a2 0x1e3601e808c8ecb 0x25123dac33b1011 0x117427247f78b1a))) (q (q (w 0xe34420480f866a 0x1d9219cc33907b6 0xe3c3024765842a 0x153c13f48518722) (w 0x13841b183f68a9f 0x89c25143f789c6 0x225603d86449117 0x48639881210c21)) (q (w 0x206e398881b0c29 0x18322c4c1890b11 0x23361dc82b3018a 0x26a2468c1d11295) (w 0x3c4e948df8186 0x133415f84e291c3 0xec16380fe91e7 0x24d624584a091ff)))) (q (q (q (w 0x5ca4a5c96b0b31 0xc5c15382a505e2 0x10624b5c2170ec6 0x1c0a4cdc221044e) (w 0x1c0c43649a78fca 0x26de036860690db 0x274e304829f0bed 0x27d618b8315042a)) (q (w 0x1b122e6c2170b99 0x1b42fd49ff871e 0x1bee27486fa9427 0x28862e6859d1099) (w 0x1676426859d10ad 0x1d8a511c21712a5 0x19b2513c84d0f22 0x1cb42174a2f87ca))) (q (q (w 0x63c4cf8a0a885f 0x107c20d84d48e5b 0x28c622684e4933f 0x7fa519c45306d1) (w 0x28741da41ff85ce 0x154e2a98282946f 0xe0251cc84d0d35 0x5642f94a3b88da)) (q (w 0x13242714a3d82a2 0x163404f4a3f857e 0x63c3aa409f8f9e 0xa7c1ee84da8eab) (w 0x14c629883b49483 0x175a176c2ed0c7d 0x170a2ebc905053e 0x170e007800b0022))))) (q (q (q (q (w 0x3c00580110b4d 0x132626484e08023 0x1a82522c13d0c5d 0x7bc4704a4789d6) (w 0x292e09e862c9493 0x2742526ca0b0ca9 0x1c4a527c95709da 0x29460ee86b309da)) (q (w 0x294e37284e90dc1 0x180a52ac2fd1379 0x17e252bc709135a 0x295c27686ad135a) (w 0xbf417d89be94af 0x1ad4276871494b3 0x195c276864694b7 0x4f40a285f294bb))) (q (q (w 0x1f3c51d82048be7 0x28ee2d085990f72 0x1f3c0958a4d0c99 0x29362d085990a4e) (w 0x1a6252fc44d0825 0x1c42530c68909da 0x17d20e4c6b10392 0x191a248c5f30922)) (q (w 0x249435845f380f6 0x70424085b0924b 0x4e609c86328b63 0x1b12531c37302e9) (w 0x1852532c62102ae 0x182a533c1470282 0x189a534c141027a 0x29a6534860d0296)))) (q (q (q (w 0x1c2a008c6ff0021 0x266432b4a6b8676 0x29b61f586b49333 0x184a537c4430d81) (w 0xe3c3994a6d94da 0x1f22399c4070812 0x13b43584a718832 0x60452a4a738e22)) (q (w 0x26d624289b494ab 0x1c223e9c07b0fa5 0x1cca53ac6ad09da 0x100c08281290ea2) (w 0x10d621a83d294ef 0x29e607380ed02e1 0x157253dc3910c0d 0xe444ba455d871e))) (q (q (w 0x11fa53ec59912eb 0x2c4e04a7f83aa 0x20bc35849c1801e 0xf4c1ab83f89503) (w 0xe3c32c43f9879a 0x1dd63ba82049507 0x1b8a2e1c6350b85 0x1b82542c62107be)) (q (w 0x1f944dc486990d2 0x1b43044a87874a 0x2a2e13a80a89513 0x23324f1c42313c5) (w 0x75c52a48cd84ee 0x1fae4d787ea94ab 0x26f2224c41b0891 0x109c06349bd8302)))))) (q (q (q (q (q (w 0x1d960a18764818f 0x1fc2502c1431409 0xeb41ba4a8d935e 0x2a460fa88e0951f) (w 0x76a549c1850669 0xff44104a9583de 0x2a6626088d8952f 0x181c54dc4eb0bf1)) (q (w 0x2a7e2758612953b 0x13b43094aa18c46 0x30c4254aa38c3e 0x6660cc86a4954b) (w 0x187a318c6310d95 0x1a9a553c6e107c6 0x2422352c6a507ba 0x4e4327490987ba))) (q (q (w 0x18ca09cc4910c02 0x26543234491826e 0x255c275886c932b 0x1c3427586ac92af) (w 0x1a9c27586f29553 0x2ab627586b09557 0xf743784aaf8e2e 0x1ad2558c7190dc6)) (q (w 0xe3c4204ab389d6 0x2ade3538ab58676 0x2adc2768ab50ddd 0x1a9635286b4956b) (w 0x66452d84ed154d 0x2a9e27686ee8333 0xe3c4374ab78d4e 0xe941b98a769573)))) (q (q (q (w 0x2aee07387c694ef 0x17b255ec38f1415 0x5542fd4abf8552 0x80c511820882ab) (w 0x1d8c53784da9447 0x16842cd856d0e76 0x55c3094a6f8816 0xc2c32c4ac18d42)) (q (w 0x4b2562c1471587 0xe3c03d876d0a3a 0x2b263068ac7842e 0x17b605e85ed0552) (w 0x17b62f68ac70ca9 0x144a37dc6fb0e05 0x14ec18b451381c6 0xfac4a9855c8a77))) (q (q (w 0x157605e86150c92 0x17b405e83eb1591 0x2f4181830b0aba 0x17b61ce88628abb) (w 0xf7455a4ac78806 0xf74563837314ea 0x2f42ae80e3032a 0x125a2aec3070606)) (q (w 0x85c1c788ed91da 0x42c5264ab58886 0x254c203862f071e 0x1afc27586c71372) (w 0x13ac3634a4d8c92 0xf740ca89b91593 0x293635f86a1149a 0x143e10b84430a1d))))) (q (q (q (q (w 0x85c565c7db0f35 0xe94275870c959b 0xf541ee8195079a 0x293428786ad159a) (w 0xc1c181855d0616 0x5560aa86148a1f 0x19222aec4ed0d85 0x29361858a45948a)) (q (w 0x5440a3830b0c4d 0x143c567ca4d159b 0x38c3e3450f8606 0xf741f581950c2a) (w 0xeac3634ad187aa 0x241c1b584eb0806 0x1a841858ad112a6 0xc0c52683030cd2))) (q (q (w 0x255a483c50f060e 0x5dc0bc85131372 0x2aec307867302ea 0xf541ee83eb032a) (w 0x652339c303156a 0x2b2c1ea83dd11ce 0x1ab42cb84eb0e1a 0x143c18383030ce6)) (q (w 0x241c5668907042e 0x156c05f82aa8a1f 0x5cc288812b01aa 0x974109820f0a4e) (w 0x29bc47688550b42 0x1adc1c7840b10de 0x1b0422186670d7a 0x654451861484bb)))) (q (q (q (w 0x9741ea83dd07d6 0x13ac36381150c92 0x976350810504ee 0xf541ee83cd0329) (w 0x12f42608ab88557 0x2dc15584eb0d8e 0x97433480b5015e 0x293436084430d42)) (q (w 0xc0c1838ab504bb 0x27dc18b455b8a1e 0x4142ad86550fb6 0xc1c12e8115042e) (w 0x2a8a2adc50f0606 0x38c3068aa114ee 0x11fc5284673817a 0x19cc1e683a5082a))) (q (q (w 0xf541ee83eb032a 0x17402d81150ab6 0x156e18183070a1e 0x1f6e10b8ab51595) (w 0x144e05785130c1d 0xe9433284eb0b49 0x65428982ab016e 0x156c3ed83dd07d6)) (q (w 0xc0c183850f04ba 0xc0c287825d159a 0x25bc2cc425d860e 0x2ac41ce850f880e) (w 0xdcc40e8403032a 0x13b427587110e2e 0x1c2c18386b10606 0x1664203451384ba))))))) (q (q (q (q (q (q (w 0x1ec419812a8ab7 0x19cc54089188fb7 0x159441a87db1562 0xbac03d812b0a3a) (w 0x41408a86590c76 0x1ac418186c50a26 0x652289c30704ba 0x17a406c833b1372)) (q (w 0x251c12d807b0c42 0x18ec18582eb0cb2 0x1c5c1d5840306d6 0x1bfc18186c509d6) (w 0x4aa06cc5a70d62 0x1684481852701aa 0x1e9415284071152 0x196431d84c105d6))) (q (q (w 0x13ac38b8113097a 0x2d405780b70556 0x169c04a80d9020a 0x19f418186c50a26) (w 0xc1c35886fd0da6 0x1b14562825d0e16 0x1b1a06cc30304ba 0x189a12ec6c309d2)) (q (w 0x144e5228151028e 0x18fc1c782170f29 0x1c6436483070d6a 0x26f206cc30301b2) (w 0x7c64da881303e2 0x19ce0b8816d1025 0x1104149819f12ed 0x1cec26c84d5052a)))) (q (q (q (w 0x13e426084070b36 0x6f41494795890a 0x12144bb87eb036a 0x67e149819f0fb7) (w 0x26bc3f5c4f71449 0x20d6173879b0416 0x100c07183730c1d 0x65455d83eb0556)) (q (w 0x3fa155c3d507ba 0x188a307c35706b6 0x25fa451c61f09d2 0x20d42cc895312ca) (w 0x13a43844835880e 0x7c452848a98e1a 0x239e20a80d9060e 0x110452b83970939))) (q (q (w 0x166c3e7873b09aa 0x241e1ee84070b32 0x26a4419c3eb1065 0x2f40718a5d1546) (w 0x241c0ca89b90616 0x12e419a84c109e2 0x241e18384130fca 0xe741d2850f0329)) (q (w 0xf74181830714ea 0xc1c48383a5032a 0x143e47380d90606 0x2f44d489910ed5) (w 0x1f3c27c87950996 0x82c12487b90a4e 0x19cc2d08599106a 0xdcc20388ad1106))))) (q (q (q (q (w 0x100c155833506d6 0xc1c24283030fca 0x36428788e70616 0x13e428382fe8557) (w 0x12cc25b81d3033e 0x2b1c23c847d017a 0x19cc0ca837307ba 0xc1c15583ab074a)) (q (w 0xc0c473850f090a 0xc1c52842ab81b2 0x12141ff84788ed7 0x36420a876b0f2b) (w 0x2dc25f47e58556 0x121423e4835816a 0xaac339805d00b6 0xcf202dc50f01b2))) (q (q (w 0x1f6c0db89bf07fe 0x20d425e84cb033e 0x16c05a80af016e 0x1f9428782ab01b2) (w 0x5640ab85f080b7 0x56656486a080bb 0x16e1818acf00b5 0x28f4317814f0bf5)) (q (w 0x196455f860c833f 0x143e00689328557 0x108e21184250939 0x17c63b182170f39) (w 0x71a3edc2170925 0x8c0cd41c7919a 0x113c21e83690fd2 0x5ac0ba89b28fcb)))) (q (q (q (w 0x2440fc806482d7 0x228438e408b8116 0x23361aa83c882eb 0x2ea473c3090031) (w 0x241e07d810104de 0x1b0a499c81b0d15 0x195c4b7c6ef028e 0x185409b864892ff)) (q (w 0x4fc30549918c5e 0x244e1518912935f 0x1b44fbca7d0811 0x54c3004a258722) (w 0x1aa02ec05d0c36 0xa1a035c6030722 0x3044f341538162 0x4ec4d742878282))) (q (q (w 0x29161858690935f 0x193a526c3431051 0x144c35d86330276 0x295e3d681288a27) (w 0x219a537c4851105 0x55435d4867898e 0x1d9c362405d80ba 0x10141c78a6482ab)) (q (w 0x5243134767880e 0x26464c889af0c1a 0xb92439c39110e5 0x21ca4d7c2e70382) (w 0xa7c3214145828a 0x1c2c0c7869a8c87 0x1f163e2884c90e7 0x26a2532c4410b39)))))) (q (q (q (q (q (w 0x29de06087ad8f5a 0x1bc253ec18f0c85 0x16fa55ac63b02a2 0x16fe0c3841d0ade) (w 0x29da4a5c40d1295 0x195c384861f031e 0x2ae63e083348e13 0x29c228ac1b70a29)) (q (w 0x116424e4a71937e 0x2afe39389f89577 0x1912562c1b710d9 0x1df20e3c2b3038e) (w 0x160c1c2477d850a 0x63c2a94ac98b22 0x121c19e84a09597 0x121e3d783c4867b))) (q (q (w 0x1a5a566c33b0789 0x2b3e36f8655129a 0x17fa568c3030031 0x6243f34a0d941a) (w 0x2b5629389a895a7 0xb2256bc84d0e2d 0x1e442054ad984e2 0x81c2c4838295b7)) (q (w 0x4aa2c4c7470f9e 0x236c2724add8e4e 0x2b7e03d838291b7 0x253a570c07b0fc1) (w 0x24ac2304ae38fae 0x2b96085812a88c3 0x4b2562c1ef1589 0x2b9e034823b8476)))) (q (q (q (w 0x2ba619b83870705 0x211e4d4838f108d 0x12400e81a51239 0x4ac10382050136) (w 0x96429387b9025a 0x740248504923b 0x4ac10382050136 0x1ec28e87471352)) (q (w 0x1f640fd883e803b 0x11260d6844883f7 0x15b418c891d062d 0x3cc04b8128923b) (w 0x54431e4097817e 0x196c09e863c817f 0x1bcc05f86c7060a 0x2bae184865a817f))) (q (q (w 0x1a7256dc38f15b5 0xc043634aed860e 0x2b6e56d876295df 0xc2c34e829f144d) (w 0xe0a578c71b017e 0x2bce1c7840b0fa2 0x1316262854d0479 0x42c00f80050a59)) (q (w 0x4ac56f809b0212 0x16842cc85270f9e 0x1b5403d884d071e 0x119c32d80bf0d02) (w 0x7e32d80bf13ce 0x1536290879713d9 0x2bd608c80b306e9 0x19a24fbc39113ed))))) (q (q (q (q (w 0x4ba57bc0e901ca 0x7f40494af9890e 0x126432e4afb83ee 0xb1c15f88e095fb) (w 0x2c0615f84e695ff 0x17e0ed805f0a1d 0x143e30a80c50d15 0x1a6a499c1211265)) (q (w 0x4fc46f4b038616 0x2c1605d80fa91bf 0x21ac583c3e709bd 0x137626e83689613) (w 0x2312585c8810669 0x762586c485081e 0x232c207405f80be 0x76622c87d510ca))) (q (q (w 0x1aec35385e30c65 0x30409f87a890cb 0x2c3e1ef8ac68f53 0x11f233fc2170cfd) (w 0xc243264b1189ee 0x2c5656881949627 0xc3c50a8b130329 0x1ae41808ad0942b)) (q (w 0x16842034a15942a 0x11442514ad1923a 0x2c5e3c784069627 0x26a258cc07b1239) (w 0xd745824b1b817a 0x20fc39a85fe960b 0x20fe36e820b042a 0x1392264c2bd0991)))) (q (q (q (w 0xdf256cc4df15b2 0xdf610b876300f6 0x28423d4c2170f51 0x42450e4a1191ce) (w 0x2c7e1808018963b 0x2c8650a884d0db1 0x18640e3829d0fc1 0x1866326868f142a)) (q (w 0x284448e85a11641 0x2854365866b0db6 0x1ae410b88e70c9a 0x2e412748e7963e) (w 0x60426689849423 0x2c8e283895c9643 0x139a0d5c1ab0b71 0x20dc19a44e79182))) (q (q (w 0x1b640a285fe8b73 0x105436e833504e6 0x29ba592c40f090a 0x2c9e19a87350456) (w 0x1cfa592c36b1649 0x193239fc20b0882 0x6423e8309164a 0x239c371840f090a)) (q (w 0x128439f849c964b 0x1b9c3dd8b270e7f 0x1b7450a8549099a 0x121427c84c10d72) (w 0x10f2593c8e70dc6 0x114450f81af1616 0x1b7418082df164e 0x74447386e3090a)))))))) (q (q (q (q (q (q (q (w 0x1c8c0ec41af8032 0x1e040be848512ba 0x2ca6207841508a2 0x642a482f7164d) (w 0x103c0d78b24964f 0x28942ff41af882a 0x11e41b587350db2 0x1b7450a8a53090a)) (q (w 0x2c960d788e70dc6 0x7440dd8301164d 0x1b8c40980a50f02 0x2c9400c81af11ce) (w 0x265c24d84e6835f 0x6bc5294b25899a 0xd840b08b04835f 0x4b406689c6960b))) (q (q (w 0x102436c4b278256 0x1cfc2b583870f1e 0x285417384f3062a 0x1e4c2aa4b2b8982) (w 0xe1c39a85ff0db2 0x2cb636e8a150e7e 0x17fc10587350945 0x1b7450a85550632)) (q (w 0x1eec22c89e0965f 0x6bc47386e3052a 0x1eec5964b31963e 0x23644c084c10dce) (w 0x1b8c34782f90916 0x2c7c35c81af11ce 0x13c45964b338032 0x130426386e70f76)))) (q (q (q (w 0x6bc47386e30d1e 0x28ba596cb1f0d72 0x11bc2038a1d06da 0x14742de878f1352) (w 0x1b6c59785650ad6 0xdb650a86cb0cd6 0x278457f883f0c31 0x6bc47386e30dba)) (q (w 0x641848b1f0d72 0x1eec1b6446f9666 0x1b6403d846f0dce 0xb940e081db0082) (w 0xcd41a6844f07fa 0x12ec25e840d0826 0x2c7c35c86dd0d1e 0x6bc59983090c9a))) (q (q (w 0x13e424286e10902 0x239c3718019165a 0x2c4c0db860e86db 0x1b7c41b843d0fc6) (w 0x6240c780bd038e 0x15943d0827d04fe 0x2c7c35c868f165e 0x8cc47386e30612)) (q (w 0xdb412185491662 0x11be59981af0032 0x11ba2dec6dd0669 0x239c37185bd08b6) (w 0x641b682430a92 0x2a3222dcb33035e 0x11644f087d5036e 0x152422d86e708df))))) (q (q (q (q (w 0x239c371836d0486 0xdb65998019035e 0x27843ea81b70fe1 0x16e4209445b88b2) (w 0x6c40db89770946 0x13dc24f45b98dba 0x2ec0b080f88b7b 0x281430c80bd0756)) (q (w 0xe840dc85ff141a 0x12f42dc85bd0416 0x6bc47386e30976 0x2cc416e83090c9a) (w 0x2ccc00c82f70a92 0x6e658f86b906da 0x11042288a7d0dbd 0x116c3738b2b0372))) (q (q (w 0x152459883150ace 0x2ccc1b682e705ee 0x1a3c50a8b1f0d72 0x6bc47386e30dba) (w 0xf6c2ba40198032 0x204434b41af87ae 0x176442241b98d3e 0xe94127436d8aca)) (q (w 0x229444843a1874e 0x27c1df832f073e 0x166427687cf0b1a 0x1ffa1cfc33b0816) (w 0x6a400b81e704be 0x3d418c809701e6 0xbe400841a9825a 0x6a418a425f85ee)))) (q (q (q (w 0xf6e39483148353 0x116e35a829f0d41 0x1a7432d80bf11c9 0x1c6c14f87628a93) (w 0x1aea2dcc69d0d8e 0x21dc32745bd94ce 0x183e10b82028bff 0xf0c1e283af0745)) (q (w 0x1c5c57886f2875f 0x186626883050d8e 0x37c31187dd04b5 0x2c2c18286c707a2) (w 0x1c0c30c84850612 0x15b42f786068cd7 0x101c31485a10e6a 0x121433586e507ba))) (q (q (w 0x1a7414f80bf0e06 0x186418286c70616 0x19ae379830914a2 0x1c8a347c30914a1) (w 0x121431446d98e06 0x1a7414f80bf0db2 0x186418286c70616 0x1866347866b07aa)) (q (w 0x19ae38188e90d1d 0x204c4da81ef1469 0xc24381841514a2 0x15941b589748d1f) (w 0xc6423e8607136e 0x103c1058ac50e6a 0x127c24e829504e2 0x28c4462886b161a)))))) (q (q (q (q (q (w 0x1bcc335868f089a 0xc1436380bf0e06 0x1732138c6190e36 0x2134379450b8a16) (w 0x1f744fc856b0f1e 0x2fc13887170c33 0x9c618286c70612 0x1ee418b82d10ebd)) (q (w 0x1684426466b8ada 0xa7c46d871a8d1f 0x201236cc703052a 0xc5a36dc77505a6) (w 0x1b6c16882d915ba 0x196c05f86dd80f6 0x1b9610586b304e2 0x2a4a373ca51014a))) (q (q (w 0x29540f8886d1172 0x6ec37386c703ae 0x1b9e52880a50f02 0x9d440381030c45) (w 0x26fc1b086f30982 0x1c8c27c89b50e36 0x75c1128387066a 0x1c0c373848514aa)) (q (w 0xc0c34e8a51017e 0x9d618f831d0642 0x1bcc00fc01f0c79 0x294413882750e2e) (w 0x13e027806484eb 0xc7e01d80910126 0x2944138801f0e2d 0x1c0c13a8a350de6)))) (q (q (q (w 0x1b94363401f94a2 0x29443818a35003e 0x23401e815e84eb 0x23e19a8065011e) (w 0x2afa190c2170db9 0x85c36d812b05a2 0x149c05e81288dcb 0x9d419087168dcf)) (q (w 0x2fc4ca801f0d8e 0x7a13ac6b304e2 0x9c432d401f8602 0x142e28589f88d67) (w 0x6ee05281bb0f01 0xeb405980ad01fd 0xfc46082c70f06 0x24742d0403f88ba))) (q (q (w 0x2b603d8217109a 0x1dc2059c29d1291 0x23e2394c29f0f4e 0x9ec3e647a7827e) (w 0xa743d347bb8f12 0x3f41b283348f4f 0xe2c1b840fd81f2 0x1e4e1c887928fbb)) (q (w 0x19ea3a4c38f0e91 0x28242b284af0b1a 0x110c11847e390f2 0x1f763ee89e88fe3) (w 0x139a403c0690fcd 0xa02273c2bf099a 0x17ba408c0c1053a 0x1e7610a80690f3a))))) (q (q (q (q (w 0x12a62da85e10951 0x239241fc15d0125 0x10aa243c0d1090e 0xe0c1c683890ae2) (w 0x16f21c6c5830eb6 0x85c3244571827e 0x2a1437845bd8cb2 0x26a43eb89e88eb7)) (q (w 0x211603d86548faf 0x214642889430de1 0xf0a1a8c3510891 0x22e61ef88a5818a) (w 0x3342bc818f067d 0x152459383830412 0x149c3e7846d1352 0x16842cc8a250f72))) (q (q (w 0xe1c39a84090c0e 0x2fc34e86d50d02 0x6219fc07b0246 0x1eb405e80d11256) (w 0x113c14f88a9031e 0xcfc18084a304ba 0x1dac34e871314a2 0xd34379871b017e)) (q (w 0x2bac37d863d066a 0xcfc251454994a2 0xd3422b86f30c7a 0x15241848999066a) (w 0x1dac3898a510df6 0x1a74059825c867f 0x2fc5288307003e 0x152619f820b00f6)))) (q (q (q (w 0xc622bcc4391151 0x81c3a385650db2 0x230446288a9031e 0x1bec20781d704ba) (w 0x188c19f820b017e 0x152634e807b0a92 0x63c454887d0669 0x3443a38019040e)) (q (w 0xa7c18c87e10aca 0x82c05f86fb081e 0x1c6c34e807b067e 0xcfe5288aef0a92) (w 0x15264ee83dd0de5 0x2bac5288307067d 0x46c2d2433f94a2 0x1b660af80928c7b))) (q (q (w 0x23163f3821715dd 0x3443118a4d0031 0x16e2473c2770182 0x103c21d84530602) (w 0x2fc19f871714a2 0x1594454834504ee 0x231428e8189031e 0x239c05f8717025a)) (q (w 0x1ec37d8a51067e 0x257444284f8868b 0x1dac34e48859646 0xcd45288aeb068a) (w 0x46431e43458df6 0x231649687628c7b 0xd142d2863d12d9 0x2c7417948e794a2))))))) (q (q (q (q (q (q (w 0x7043ba88050476 0x14a417280d50ac2 0x77c17c817309fe 0x5ce14b829b059a) (w 0x1eec29d80750389 0x5cc0ed82e505ce 0x1b54340829b052e 0x18f405f87130e02)) (q (w 0xcfc38b821714a2 0x169404a876b0d3a 0x1ec2f84173868a 0x2fc0c7817382e6) (w 0x1dac34e833f0e2e 0xcfc0b9871685e7 0xbcc4548777017e 0x103c184899911ce))) (q (q (w 0x22f20b9ca510df6 0xbce490845306ae 0x73e17c81cf05c9 0x23cc007845d11e1) (w 0x26643d4862307e6 0x22a40c787170612 0xcfc0b9833505e6 0x103c1a28a510df6)) (q (w 0x73a179c76b0d3a 0x341798181049e 0x29441a2863d02e6 0x11a43af41738ed6) (w 0x294a179c217131e 0x1c4c37d88a10a92 0xd142078921017e 0xbcc454856b0f1e)))) (q (q (q (w 0x15943a385690fe6 0x1c6c18780bf0b72 0x1c5c3b5869d02e6 0x29445778713067e) (w 0x1c4442686ee82e7 0xbce2d0817309d2 0xe1c1c8888b0c05 0xf544788868867f)) (q (w 0xcfc205434588b2 0xee40b984e9068a 0xbcc37784590b42 0xbce0b984e913a2) (w 0xcfe46c884d0e21 0x115c25282210c05 0x102438883870722 0xcfc19a84f1109a))) (q (q (w 0x294437d82f90dde 0xcfe2d0817309d2 0x101c30f83d51601 0xcd422b86ef1056) (w 0xbcc17b84cd1642 0x13a452886fb067e 0x101a179c5a102e6 0x13a4377833f87ba)) (q (w 0xbcc38a85a102e6 0x102a179c17309d2 0x3044d4434587ba 0x147418489990a93) (w 0x1a6414e83150aca 0x9740a482e70ed6 0x13a4528863905ea 0x11042bc456182e6))))) (q (q (q (q (w 0x1dc426d8189031e 0x15942b387a10e76 0x4ec3d283150956 0xa7c31c82e7081e) (w 0x5cc274876b0d32 0x15e652882f504ba 0x29442bc83091331 0x15e60b984e90e2a)) (q (w 0xb1c22c84f509c1 0x294417b82f913a2 0x5cc27485610c3e 0x85c3cd44e18af2) (w 0xb9c0a884e10e22 0x294431c82f504ba 0x13a4377817309d2 0x54437744e182e6))) (q (q (w 0x2c9c2ba45798c72 0xcdc03d8adf0712 0x18e436886790df2 0x9742bc876b0d32) (w 0x5cc2748a5105ea 0x15d458d83d08aeb 0x14743e783091332 0xf9418a80190aca)) (q (w 0xb9c14f83dd07d2 0x15e4377876b0d32 0xbd412e84e107aa 0x9760b984e914a2) (w 0x97438a82c7101d 0x158430f84e107aa 0x13a417b82f913a2 0x97637d8a5102e6)))) (q (q (q (w 0x1b4433c86f90159 0x45c4cc86390276 0x5cc27486ef14a2 0xf541a18368858f) (w 0x168417984070032 0x1be4105849b1632 0x5cc27486d10cf2 0x1d5452942f5806a)) (q (w 0xf541b483cb0882 0x14742ee8599080e 0x94454812b0a42 0x23c2a880670052) (w 0x1c4446c873505ea 0x1a6412e8035058e 0x4c082830f0ed6 0x18e409d81190236))) (q (q (w 0xcd452881171332 0x13a437783fd0df6 0x41403584f102e6 0x45c4cc86390276) (w 0x5cc27486ef14a2 0x641a187fc80d7 0x2f406080d10c3e 0x137407f408f8d32)) (q (w 0xf2c4348039110a 0x135a163c3d509f2 0x1c4422b8715053e 0x841b48441071e) (w 0x2a2c2608699058e 0xe1c12e806b09f2 0xf54290873b115e 0x4a428e8599080e)))))) (q (q (q (q (q (w 0x4c19a83fd011e 0x1bec3b581190236 0x266431c813b020a 0x13a43778a51022e) (w 0xbcc529406b82e6 0x4a4293806b0686 0x4ec19a83fd011e 0x46c4cc86390026)) (q (w 0x1bec0828119022e 0x1dac0b984e914a2 0x1c1a18a8e80d7 0x23e19a83d10012) (w 0x1d1449983090e11 0x1c4443e808f117e 0x1a64528840f071e 0x1bec19a830f0ed6))) (q (q (w 0x13a431c86ef02a2 0x1ac0048a8f02e6 0x1d1404742c7800e 0x149c4d480c10c3e) (w 0x1bec16384090b42 0x18e437781510d32 0xc244cc817309d2 0x1ac0038009151e)) (q (w 0x1c22047ca510ed6 0x1dac34c840f10fa 0x1c42163c17309d2 0x228c14e82c713ce) (w 0x266404780bd01c2 0x1a645288a8f0612 0x1bec19a806b0ed6 0x13a431c86ef02a2)))) (q (q (q (w 0x23e004800702e6 0x2a540ed81f51105 0x2e405682e50e22 0x3418483751332) (w 0xcd436886790df2 0x18e437781510df6 0x5cc274825d00d6 0xa7c38a42c794a2)) (q (w 0x82c278831909be 0x1594251849d0e8a 0x1d1c3b9892b0c3e 0x17ac10480bd0182) (w 0x1c4443e88a9031e 0x17c4cc80ad00f6 0xb940e783090382 0x1b4433c86f9081e))) (q (q (w 0x54437d83350d32 0x1dac03586390dde 0xb1c0098a5104ba 0x17e0b984e9011e) (w 0x82c59287290e29 0x99431c86ef02a2 0x63c0c08911130a 0xcd420788a71152)) (q (w 0x93c0be819b0df6 0x1a643d3861f058e 0x266403d805f0466 0x9743b5808f0612) (w 0x1ae0b984e914a2 0xa7c3948a371075 0x63c03588fb0e2a 0x229c4cc88a900f6))))) (q (q (q (w 0x19e437c840f0612 0x1bec19a86990da2 0x10431c86ef02a2 0x261412882330026) (w 0x5f40cd81811222 0x23c163805f049e 0x5cc274825d0ed6 0xc04361405f94a2)) (q (w 0x5cc2748a5100be 0x1ae2128a9080bf 0x1a92047c55d0d41 0x13440ca83dd154e) (w 0xe9421a841282e7 0x20ac43241cf9236 0x198c351811084bb 0x10c163c017023a))) (w 0x25c07a80f305a6 0x149c28b8315025a 0x20c41e085950ada 0x179c0c3027e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1080962878159519856),(9,1053922586415644778),(12,14362787926),(14,124836680609126722669117471),(15,16241926258),(23,1044962122311057576),(31,75264561522079068555911321),(34,91284894117785883143143462),(39,11543896205),(40,1058472916629209118),(45,9150620989088540336225),(46,105563317993505),(47,1982698),(49,584378427639960483573223522442),(53,130304208887976),(69,7674566190327676354696),(71,128655746875456),(75,708186330525489717430808944659),(78,136904835916004),(79,8376917447770183825685918350065698),(80,282270278373146871828672757766),(82,132506923434160),(83,7969822201140747640968),(84,12080865429),(86,279804675602951931468039061535),(89,19647073926776208520060942),(95,16241279009),(99,1103515515141021862),(106,14942159955973921456143),(108,9150666050926625734753),(126,8412544047914190815380),(134,123615100291544634567647238),(136,163425615864559321056148537350),(143,25942769221037435847080815516898551768567796441114),(144,1116992773347090489),(156,10604380193),(162,53331280257041),(169,102266997989527),(170,1080969471201878075),(172,133053793386560),(181,74962256293718157952106630),(182,94018043199622),(183,98416089710726),(184,124804368777350),(185,8634040102381926948953),(186,1094501718346629335),(187,95117554827398),(188,99515601338502),(195,194621209395299),(200,255045873673483131460744527882),(201,10847144912192706764806),(202,117660630597718),(204,9150639020532969963609),(205,100066833784966),(206,126456052383911),(207,105562780737569),(211,1094503917571096746),(212,239478555724302879372056982676053456799775627191435274),(213,2271889873848535090615370587144226),(215,123314123386405015691821122),(220,931005871429744064899861381174),(221,132506923434153),(225,1360119526280503334),(226,264949393987766173110248816646),(227,963870386419859479),(228,1080992565912535083),(229,1693488165703065656),(230,10994736881380184383498),(231,8966171580345093513366),(235,16712081601),(236,1121528813870317737),(237,128654404575370),(238,15704998003),(244,193520556310545),(248,9150675064176684843194),(253,1121528813870252205),(255,8707655931444491026493),(268,65288783471741156182868104),(278,594274090083926924079702065292),(279,131954281685136),(280,3837386676579871416342),(282,73753441132027985081565363),(285,1771076599854733115406),(286,11289920815357093109778),(294,837769598330101906),(295,1089971177462849682),(301,544988885588344857),(302,871606508806864325530632847385),(303,1080967826968477808),(305,950361788171845811),(307,851282596369686674),(309,133605831139509),(312,16241647730),(313,1085497268072161425),(314,16241868914),(316,133605830877331),(323,508960087898054681),(341,4868169539872460803255099275345950),(345,963870386016215063),(355,3772679232494424118425318567526409),(365,8966176092743229816966),(368,136353804386393),(374,1116992767508553756),(377,460540294192295783837110362137),(399,62870636648586718225834129),(400,508942495980453919),(401,98967590600800),(408,2434166482744992868098160277864488),(412,436896997509955606),(414,1085496716772851885),(415,1585333595798167584),(418,12987052816778589241376),(420,129207784259723),(421,1035946125889290383),(424,297137347494756763937762803746),(438,1020135437826175646525613670425),(440,1486246156249423882),(442,128656954572938),(444,1616854395612930118),(446,4169256925423282159647),(454,578498967414728263587703776706993809014798),(457,132506789404900),(458,12987016787981636993041),(463,155185875094005305429377068496044394020887),(464,968389930576674995),(465,1522279351851835410),(471,103375628089502813068115986),(473,113652751966364216383176756),(474,14315123796898967068706),(493,19647258430245742634549270),(499,1049465171511795922),(507,1121530461996646552),(508,1117010919181975702),(519,16242262243),(521,15705358563),(522,16242229475),(523,3579060201952221806617),(524,1026919683100868776),(526,1639370194860736556),(529,16175112400),(535,3837386676579334406158),(539,1085494518957547689),(546,5829855740962542395422),(547,13282160193960348811304),(548,297137347494716231541116469282),(549,7896044219949998620695),(554,1121523315305160857),(557,9150449853946866901047),(559,1117024664621465768),(560,8855486620552029077654),(561,74962293209726508034818248),(562,1117024664621220008),(567,136905507086505),(577,269902968788123804504984715298),(579,26297162157928485549760526),(582,131957302050987),(584,52778772979737),(588,1121528809910419486),(596,130568453148416927244681254),(609,13872496542212319518776),(610,35365286459710967164330002),(612,1121529913448865973),(615,74962330121231250302075052),(627,1121523865866379417),(631,224308023345210),(637,14351864145614343323654),(638,4464580488031405129753),(639,14315123789751604543522),(640,2312442300355490579888528234397714),(641,14942159955973048975366),(642,15089733908562725388294),(643,15839207605),(644,1508763056686546982),(645,4169450602748791193632),(646,3514655),(647,7084369463005371957271),(648,14499591230488700059682),(649,12886196257),(650,9187573055373639557289),(651,3547417),(652,1288077325875019807),(653,3416349),(654,3383583),(658,1116998272918749241),(659,3547423),(660,14647165183078376472610),(661,14794739135668052885538),(662,217710953578554),(663,219909976834106),(664,13097638688034136662050),(665,136905506881720),(666,3186983),(667,3186987),(669,2398346971950981890080),(670,128657223270486),(672,3481903),(674,4169432579003291844622),(675,3186995),(676,1288059732145463321),(677,26296202859679909463449626),(678,10588822942266880737311),(679,1589801458478759958),(680,1085494517279621265),(681,2029367051181713702926),(682,11806461178466844016657),(684,3547447),(685,226505905602592),(687,13872496542762075086873),(689,711649014735487006),(694,3547457),(695,3252579),(696,864774693553692697),(697,1062978718233223307),(699,3318087),(703,3023183),(705,3481935),(706,3514703),(708,15238055566996601700366),(710,3383639),(711,3449175),(713,3514711),(715,1035908187906162790),(718,508966138500882464),(719,1035946675981140168),(721,3285347),(723,1080944184179867760),(724,12987624852548561412128),(726,2941281),(727,2941263),(728,8744526868602383892494),(733,157782737469454),(734,1080969474288787486),(735,4206348599445921824812),(737,98967590600732),(740,7084261359569871495198),(741,360328655341436942),(742,1657386792527863873),(745,222109201236019),(746,16711983320),(747,74960116241692341310070841),(749,4464634536726706454560),(750,3449191),(753,11806208973589243494429),(754,1445717610041311280),(755,2951812335760220307470),(756,2730433392477196206094),(757,1549697656571709014030),(758,7784962896653636075542),(759,1441187618644819985),(760,4169256925423013724174),(761,102265185058831),(767,93697580623654449999962162),(775,1360149214235279398),(780,8929061863885860511776),(788,596758433233301074223644999712),(792,188030850195478),(801,1042418959786412277015595376678),(816,819735405792378934),(818,837749804301860922),(820,864771402066083904),(821,130870020295329207393058848),(822,14315123807345938333762),(824,80273610948704),(825,1085496712611577990),(827,26599578134303431016529945),(829,12618009843415447429145),(831,4169432579004432842784),(833,1612345848116297815),(835,118211594018951),(839,237502095695904),(850,1117010367815032890),(857,16241279006),(876,515041091276025262817923924104),(877,19647221500734295821770766),(878,292766414593589279),(882,34154552746572828708651022),(883,1950141653927059482),(910,133605160050886),(911,105562780868657),(912,1504264404458881094),(913,15302598865),(914,3383655),(915,2629919),(916,36572404367797585294180384),(917,12684796050),(918,3800421136335905357838),(919,1117019159009239136),(920,1116976274834137143),(921,12987624852550708895776),(922,132506453680273),(923,2941215),(924,1292568830941724704),(925,3449209),(926,3579064702805016444957),(927,596758433233301089616807788576),(928,136354006179992),(929,1094503917638443206),(930,125358889951385),(931,3383599),(932,36574175471427282584993817),(933,36574286124865180886564896),(934,12986944725439260139551),(935,13872496542763753201752),(936,2892063),(937,1589788262728384526),(938,1612345848116207671),(939,12322934004627232448586),(940,36573843430029008950460454),(941,1080981568514555993),(942,4169450606597081743374),(943,1360143716006101034),(944,151046518514938761147261861910),(945,1441214007528063008),(946,292766963208470545),(947,12987588797365410865240),(948,1040450275608043655),(950,1020099166546597742856454406176),(951,1094477525801844870),(952,11437526296992653131814),(953,118211527385238),(954,1771076599854733148174),(956,2250768510263448821774),(957,10551974489564368805902),(958,102266997989522),(959,16375980203),(960,132506923630800),(961,1121523864993988761),(962,136905506832562),(963,132506923581642),(964,19647258394216945615552526),(965,1121530463808848073),(966,62871559003796005113151628),(967,3514721),(968,2892097),(969,176478126080017),(970,132506923581595),(971,3449143),(972,157786428801056),(973,3579064702805016444960),(974,2398328952054243123217),(975,15369502906),(976,3383607),(977,36574286156372784414244886),(978,36574286084320138514333728),(979,2398324455051618361358),(981,2810167),(982,2066283055127843823638),(983,2810143),(984,1292581477405999126),(985,2547999),(986,1612345298024849463),(987,1292563332980850710),(988,3547439),(990,1117010367546597430),(991,2892119),(992,1876156),(993,16309330098),(994,166583595704352),(995,118761685434515),(996,136905506963634),(997,1094504467595583658),(998,2398346971950713405454),(999,3383631),(1000,2892111),(1001,3800425643782279782425),(1002,136905507012824),(1003,333304857480126486),(1004,1121528814205984976),(1005,1657386792527921217),(1006,827043686792193817293306978314),(1007,13208413754460270542886),(1008,19647110820264355939139598),(1009,2332756908188481746583858545106966),(1010,72846304000435343800713398),(1011,1771058585456223633422),(1012,132505111175335),(1013,132506453516464),(1014,1035930179480633371),(1015,16711983288),(1016,36574175471412439178207254),(1017,3481969),(1018,118211057508499),(1019,15237406969485557424159),(1020,1116998273120780461),(1021,864792845160382608),(1023,2028404384168011861222355525255174),(1024,13872496542762679066649),(1025,9150639008432972570679),(1026,2398346971950981840910),(1027,1771058585456223633425),(1028,1612345298024710199),(1029,1085497268072218825),(1030,129207784038539),(1031,1121521666037842089),(1032,11437274089914821238809),(1033,132506923581610),(1034,1445686270402904086),(1035,19647258430258388293386262),(1036,131954281414705),(1037,1116998270905163831),(1038,133605092835482),(1039,118211594215559),(1040,125358755692694),(1041,105563787100214),(1042,100957333674372041076719688),(1043,133605160050838),(1044,1026938925829267591),(1045,1585320400987095065),(1046,136905573990569),(1047,1080982122229792827),(1049,1292599620018634777),(1050,133605830647955),(1051,127007620407462),(1052,1099011915513651410),(1053,16926990841650492131688462),(1054,508960090112999438),(1055,62871263855890825760309384),(1056,29319698144468883111936022),(1057,132505110650929),(1058,126454441230351),(1059,4169401058202872963094),(1060,29319698112917294823981070),(1061,10551803340134145040406),(1062,193521630584864),(1063,194069171617862),(1064,16107307089),(1065,26599578134303431016497166),(1066,29319698112917294823981078),(1067,1657386792527921249),(1068,29319698004843549425926166),(1069,118761685926023),(1070,1540287703315832914),(1071,10551929453568162258970),(1072,13208413754460270772294),(1073,3579064714901120614422),(1074,11806781000563592462368),(1075,1121529913650503865),(1077,1121530463808970968),(1078,1089970077414260850),(1079,36574286156395326617550880),(1080,436893149286367246),(1081,1080990366620844071),(1082,129206710657163),(1083,11437373169657520209951),(1084,11806425149669825052697),(1085,1085494518957547718),(1086,1085494518957662409),(1087,8966203116541158547657),(1088,132506990485703),(1089,132506990485680),(1090,614091408205471385089817624712),(1091,1085495067505336465),(1092,1094504467595583690),(1094,133605830877365),(1095,1012735900393173226457181380626),(1096,12323911287394498347078),(1097,118761685434439),(1098,100066161770511),(1099,1094503917571219657),(1100,176478126538784),(1101,3579064702805016510496),(1102,8892371093253520957623),(1103,14352192925980401221638),(1104,127008895590599),(1106,12617969311017995788313),(1107,127008761258150),(1109,118211593429015),(1110,1085496717242679497),(1112,132506923507913),(1113,11437508310082001494038),(1114,1950157048700657686),(1115,133605830910133),(1116,12618009843414642122777),(1117,1085496716772778129),(1119,136904500256983),(1120,136904500256921),(1121,1121523865061171353),(1122,34154552733074675485425696),(1123,136904768413877),(1124,1062978719843852475),(1125,1121528814138753193),(1126,972895731106586825),(1127,8892393620597372199057),(1128,1085496717980688557),(1129,15638233305),(1130,1121529911972421813),(1131,136904768684089),(1133,1121528813668991160),(1134,6715326495144419672203),(1135,1288077326546100249),(1136,1026919682631098536),(1137,1860035030454779974),(1138,10551929453568162258958),(1140,132506923598041),(1141,1085495067505270953),(1142,34155991763778153507848224),(1143,4169450606599229603872),(1145,136903694655641),(1146,136903694680245),(1147,1121530463204966609),(1150,133606502006965),(1151,75263602025642968384438417),(1152,116009685147786),(1153,14905419607257672720418),(1154,819754099772031030),(1155,7969714099905612628104),(1156,127243907148985244444270679),(1157,73450582312183234219262006),(1158,9150449805020680085568),(1159,1067455927970775194),(1160,1103514961828012178),(1161,571996609764109550677863374870),(1162,98416425255046),(1163,8966135548799832473746),(1164,1035946125889290374),(1165,133605831139506),(1166,8782530966338704686186579215245326),(1167,8966135551548611543186),(1168,1040455772025569414),(1169,1040450824424702118),(1170,1080966174814453809),(1171,15369437304),(1172,11031603344631304355874),(1173,128107534688406),(1175,127008760782983),(1176,1040456872678277270),(1177,1116998272919207993),(1178,132505111232685),(1179,126456051793959),(1180,1121528813870399654),(1181,1121528814205796553),(1182,1121529913650462902),(1183,10604380175),(1184,1121514518809747640),(1186,12617969311018801094687),(1187,1080966175754420251),(1189,1589895470011703334),(1190,26296202859679909463449614),(1191,1504264404458881038),(1192,34155991790804699544371238),(1193,105563719991311),(1194,1117019163639873575),(1195,1089973376486047912),(1196,1035914781552861214),(1197,810742502202261534),(1198,1117025764334076084),(1199,864790096045736000),(1200,1053967120931905690),(1201,1094503917571063974),(1202,1035945574924869696),(1203,1094503917638443174),(1204,1117025764266959021),(1205,8194885798074592952549514999496733),(1207,1053947873034772511),(1208,129207784284330),(1209,1585329197751664672),(1211,132506923630768),(1212,8966153565944704819334),(1213,136904567341208),(1214,1585320401054203921),(1215,1053947876525031457),(1216,136905507045564),(1217,53199082463660704275710088),(1219,65289927304997658451706002),(1220,1121529913650503862),(1221,235851754438736),(1222,13577348635934797389872),(1224,105563720712225),(1225,1121528814205984944),(1226,133053390503966),(1227,136905036882101),(1229,8892357563211104788625),(1230,12281397278),(1231,206716307021912),(1232,134156593750204),(1233,1080963972637270070),(1234,133053121257526),(1235,15369650290),(1236,157232310509590),(1237,157232310509594),(1238,1504258906900848657),(1239,842270997188419627),(1240,864744459064320025),(1241,9150666051479267508390),(1242,1085496717980680364),(1244,133605965357206),(1245,6715326496793754263686),(1246,1117025764669620397),(1247,124806650757288),(1248,1026919682631073959),(1249,134156727894231),(1250,133605160050823),(1251,123615100178952994481725446),(1252,176479200354336),(1253,15302598855),(1254,8634121186418619629703),(1255,136903225057464),(1257,9150404794861318774800),(1258,133606300901577),(1259,134156257861819),(1260,837768498281513075),(1261,133605092892873),(1263,9187564043226314096808),(1264,136905507012792),(1265,16309362903),(1266,194065950040086),(1267,508960086354550806),(1268,183623408467999),(1269,1504258906229653535),(1270,11437373169657520111647),(1271,411077715929231053555777610326019267510278),(1272,129207784399021),(1273,10603986959),(1274,96723215973965195295293472),(1275,436889847932788750),(1276,1441214007528095776),(1277,11806208974138932191257),(1278,11437247068317056942099),(1279,1080969470195408960),(1280,968367938397724810),(1281,216193674982449174),(1283,1080969476101775532),(1284,34154552728568325870919702),(1285,1504258906229702670),(1287,123617129618052973334986786),(1288,1089987120515678387),(1289,105562780467215),(1290,14362001441),(1291,1396207697397170198),(1292,226506979418144),(1293,1121529912375124149),(1294,117570471175457090184601610),(1295,1085496718316142761),(1296,508966138030858272),(1297,11142698198518026551334),(1298,53331280265233),(1299,508960088569348128),(1300,133055269781590),(1301,1396207697464320050),(1302,1121529913180356761),(1305,75264155639664602150125704),(1306,132506923598000),(1308,12987588791864161386528),(1309,1589829497702973454),(1310,79171347292193),(1311,1121529912375025817),(1312,113643491624268673533354039),(1313,1085497268072161446),(1314,10671095862),(1315,105565599457344),(1316,1026919682966642856),(1317,837722860897443871),(1318,1026938926030594183),(1319,1053944579467083944),(1322,133057081778349),(1323,16926990787607296603275286),(1324,124807523311784),(1325,136355146842232),(1326,128655343992862),(1327,1121528814071783651),(1328,128655344189494),(1329,1058457524204880006),(1330,1049400842832846880),(1332,86871619936289),(1333,1080990361923018823),(1334,9150422813660022513722),(1335,132506923376816),(1336,9187573048773214306472),(1337,131957100331120),(1338,128658297012326),(1339,2066283055127843823641),(1340,1022435325195247754),(1341,1089950282312065105),(1343,1058470170803527819),(1344,1080982122230399088),(1345,1080950778497736734),(1347,16309215382),(1348,136349106503695),(1350,16175014064),(1353,1638581),(1355,125358755242134),(1356,132503769030773),(1357,102264246001680),(1358,133053390389264),(1359,102264782872600),(1360,133053390454808),(1361,128655343943704),(1362,86441406101644783734988825),(1364,133056343523430),(1365,16241868896),(1366,131953878524016),(1367,133057014612080),(1368,1117024663345430617),(1369,136351925076083),(1370,131948912058401),(1371,15704997984),(1372,1638588),(1373,1121528814205796521),(1374,12322934004627232448526),(1376,7084387477404552478753),(1377,131953677172766),(1379,61056435924611024069853206),(1380,188571210792974),(1381,3800277004654282457102),(1382,1540287703248683030),(1383,4665484102188652763256395961466894),(1384,16617317558940399211872201958708469774),(1385,6161428710995370622990),(1386,238046415151126),(1387,12987597830950394535968),(1388,75264192533143952200892568),(1389,4169401058205087760416),(1391,183623811121183),(1392,2398328957551801262102),(1393,1292595221972467726),(1394,10551803340134145040398),(1395,1771076599854733115409),(1396,183632469221390),(1398,133053457252406),(1401,4169401058205423108110),(1402,1053945127276535946),(1403,7932964730244871307328),(1404,26297162157915291007500302),(1405,7674696810111240904840),(1406,1085462078800461854),(1407,9187505471138766872729),(1409,131952066560054),(1410,4239521317094072722497084622782608),(1411,9187577553474769576146),(1412,9187577559522083528914),(1415,61056435924610470622994454),(1416,129206173802666),(1417,1085494517749383337),(1418,14362820694),(1419,235851754438688),(1420,1072086299601892661888010158111),(1424,1121528264315601077),(1426,616566985757308730216631640217),(1428,8929309624545180090537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569788,get4 s2569788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c08e86630221 0x3d407982d30086 0x145c094812d012e 0x13643d285e10a4e) (w 0x12f426084c714b6 0x30c179839d0656 0xc2c52e813f00be 0xb4c1634017860e)) (q (w 0x4b407a80f30082 0xfe405e8a790252 0x17842938517012e 0x131c52d84d90f4a) (w 0x246c1d284bd0982 0x23c09f8017032a 0x2a8c1858a5d00be 0x104a061c295060e))) (q (q (w 0x1c7421080f59142 0xb1e02f81119236 0x1f542ea809d0825 0xf5416381990f92) (w 0xc1c02f83030186 0x27843f788d28187 0xbce061805f0a66 0x66400bc2a9002d)) (q (w 0x23c52d8aa30a7a 0xbd618382f30606 0x17842b6876314e5 0x12f41ea84c109b2) (w 0xaa417a83a5058e 0x296c181808f027e 0xc2c52e805f05e6 0xcd2179c3071546)))) (q (q (q (w 0xe942108413113a 0x17c00b81951236 0xc1c551830f05e6 0xf541638198802f) (w 0xc0c0474195860e 0xc1c52d8195002e 0x278452f87c8802f 0x17c06182f3002e)) (q (w 0x14cc3f788c0802f 0x30e00b805f0572 0x26a20cac4210669 0x1654179c5270a26) (w 0xbd652e839d0782 0x130426a82f30bc1 0xc2c52e82f5097a 0x17c18380c314b6))) (q (q (w 0x38c58a81730882 0x10cc1498303017a 0xc1c0618a5b002e 0x85c0e442f38826) (w 0x1a9a0e4c209040e 0x23c4b7814709da 0x72458b854285eb 0x17e427686028797)) (q (w 0x8542a8860287cb 0x13b43bc87cd0416 0x24742d0897c87d3 0x198c52e85f9042a) (w 0x2b42219c6a90d46 0x1aa421985510416 0xf2c1f486630d46 0x62414881cf02e6))))) (q (q (q (q (w 0xbd40ca808f14b6 0x1ec55b80c30606 0xc2c52e805f0826 0x5cc3d841cf860e) (w 0x38c19b812d0a7a 0x73c149843d017a 0xc2c52e82f500f6 0x5c18182f314b6)) (q (w 0x73e20980c3060e 0x122c1448a430669 0xb1c0b942898842 0x296c0e782b107aa) (w 0xa4618380170186 0x1d8c130867d0355 0x1cec18c831509b6 0x101c2d0859b0ada))) (q (q (w 0xa440ef8429083e 0x6541a684130512 0x293c52e82f5156e 0xac404782b5055a) (w 0x296c0e78295002e 0x176c183830b0186 0xa541588ab705ea 0xc2c52e80c314b6)) (q (w 0xc1c0e780170522 0xefc2c6855a832b 0x29d419d8ab702e6 0x14f425f839d14b6) (w 0xc0c02f81951236 0x7220e7c3070186 0x1ee40c4816104e6 0xa542d0829301fa)))) (q (q (q (w 0x13c405d85db080e 0x5c55b8173066a 0x1304446827914b6 0x65448d84bb084e) (w 0x30c181808f00be 0xc1c1858a5d00f6 0x29ca00bc0bd039e 0x2b542ca41c98916)) (q (w 0x296c0b983c1039f 0x297400b83030a7a 0xc1c48d80c30616 0x17c0ca84bf073a) (w 0x5c18182f4802f 0x5e183830b14ba 0x1fda061c30514b9 0x13b431c4195873a))) (q (q (w 0x4f406142898c5a 0xa24061c151011e 0xb041924291956e 0xc0428942238446) (w 0x12e2149c2910612 0x3c42b842ad898e 0x88e0ae822281e3 0x2bd209bc1371549)) (q (w 0x4fc05942b1801a 0x50e0a1879c8167 0x6aa15ac42308c5 0x5fc01f41ab8836) (w 0xb1e0c284e6807f 0x2b2179c4211651 0x134402d40ad828e 0xbd61998a4c80b7)))))) (q (q (q (q (q (w 0x1e4a1e5c2bf1649 0x854573414f829e 0x1e244d7823a87d3 0x10ce19d84868847) (w 0x95c1db80990989 0xa8c2af80f304fe 0x156428b83e3018a 0xede2c685d90b2a)) (q (w 0x1b2435d83dd158d 0x118e2038ab6886b 0x2ec07f849b87aa 0x15ac3c780dd0012) (w 0x12e610581b70632 0x15542b5878f12f9 0x296c55b831f07ca 0xfd218fc3d502f6))) (q (q (w 0xa4c07d831f06ba 0xc7e06e801714c2 0x15542b5878f08c5 0xc7c0ad817307ca) (w 0xc3c14984b90176 0x298452d829f0012 0xe540e4431f802e 0x15542b5878f00c6)) (q (w 0x56c55b817307ca 0x18e52d8007061e 0x2403180bb01f1 0x1e3c24d406381ba) (w 0xc5405d856b01fe 0x2a6426c41c985ce 0x3fc0ad83d5045e 0x159c39d80bb01f2)))) (q (q (q (w 0x724031820b0632 0xa4c18f82cb149e 0x374004830f0772 0xc245308a5b053e) (w 0x60c19a4063802e 0x18c01c8037149e 0xcec0d540378612 0xefc26d82f10cc6)) (q (w 0x1cec18a83190bc6 0x16642cd856d0b1a 0x123c14484630b42 0x2ada031c34d04a2) (w 0x2a4c0318a7315b6 0xdc26584bd073a 0x17c52d829f02e6 0x5c53083b90526))) (q (q (w 0x21aa01bc30f0612 0x18e263833507e6 0xa4c56d82951459 0x1f24209806314e6) (w 0x1f52031c05f0f86 0x18c07cc3d5013a 0x1f243e18413156e 0xde184805f006e)) (q (w 0x18e2c6859908c5 0x298455183df0cf6 0x131c25e8ab7073a 0xc2401b829300be) (w 0xa742ed41c9802e 0xc54167827e845f 0x16541db856d0ab2 0x130425e839d0782))))) (q (q (q (q (w 0x296c0cc8ab7045e 0x2a8c062829d0392 0xa4c02f84a7006e 0x5c1848a610772) (w 0x6661ee8862806f 0x19940e4c89f09fd 0x724009422f8cc6 0x4e11784ed0cf2)) (q (w 0x1aa20e4c2ef0511 0x1a8a117c6f909da 0xfd6368831f89da 0x4a231c3dd1131) (w 0xc5418c81e70422 0x4e1fa822f08c6 0x34c00981c91135 0xe741d581990196))) (q (q (w 0x4e1ee829f00be 0x12f40e4c4c10bb5 0xa4c02f83dd0026 0x298452d829f006e) (w 0xc2455b80170612 0x3141fd8ac68027 0xf544608ab71546 0x45419a84530faa)) (q (w 0x12f420983ab02e2 0x4c3e484c70f86 0x2984149805f006e 0x722009c309002e) (w 0x17c52d84bd0546 0xf7c00b8a610526 0xe743c28037873a 0xb143e18a2c8937)))) (q (q (q (w 0xc1404744b980be 0x2512009c3090026 0x102c2cc858d0936 0x2984149805f07be) (w 0x126e0098a5d002e 0x102c2d085270a31 0x2a8c25c8a5b07ba 0x297414983870936)) (q (w 0x2adc00b8a610026 0xb5c2ac88768817 0x251433b8595076e 0xa4c02f84a7006e) (w 0x4c52e801714c2 0x17b425e449b89a2 0x7241ee829300be 0x2974068829307ba))) (q (q (w 0x2adc00b8a610026 0xfec58741c9852a 0xb1425e8aa307fa 0x17c0e48a5b098e) (w 0x4c52e8ab701a2 0x726149801714c2 0x17c26384b907ed 0x13160e789448973)) (q (w 0x17c06884bd073a 0x72425c8a5b07ba 0x5c530801314ba 0x137655b83b90526) (w 0xc74250884714e5 0x297406883dd09e6 0x1a43a98394863b 0x8941cac3e514e6))))))) (q (q (q (q (q (q (w 0x87c1ca44a18446 0xc942508a4f043a 0xf7402f84cb063a 0x126a18eca5d01a2) (w 0x137418e8aa30546 0x72425c8a5b07ba 0x5c5308ab70816 0xc0400983b90526)) (q (w 0xe561ee85da863b 0xf920e4c3010391 0xdc551815d00d2 0x149c2c688e5128a) (w 0xf7420385a10b32 0x2adc0e484b914b6 0x297418e83b90526 0x5c1808a610026))) (q (q (w 0xe740cc8ab6806f 0x4c52e80d10526 0x5ca0ccc01714c2 0x1ffa0e4c3b9006e) (w 0x10c00d816304aa 0xf0c0f381a30146 0x2394140827f128a 0x15642c6831910be)) (q (w 0x17842ec856d0a4e 0x13040e487a509b2 0x17c14f8199097a 0x23c1fa822f0526) (w 0x4c52e80d1006e 0xf0200dc01714c2 0xe7407c80d100c6 0x131c3e184bd0826)))) (q (q (q (w 0x297400d8a5b0f92 0xa4c00b805f14c2 0xbdc4df401b8026 0x1234172406385f2) (w 0x1134031898107fa 0x131c3ea882d0826 0x28e00d805f0f92 0x154403d820b0845)) (q (w 0x70424683e90c12 0x13e41fe833505ca 0x2ac207cc7070526 0x1d9430489e704e6) (w 0xb9c27b83350dea 0x17c25d841301f2 0x1c1c00d83b90526 0x197406880370d92))) (q (q (w 0xf54051869f0026 0x86439840f9802e 0x240401187ad0596 0x24840038189032e) (w 0xcdc19d870f087e 0x1b241ce807b090e 0x132c259869f01a2 0x28c32e83ab01f2)) (q (w 0xa4c00b805f07aa 0x1312011c0370026 0x5c32e869f01a2 0x8c1ce80130526) (w 0x10f4003819a8047 0x12341ab81db08de 0xff417283350efe 0x27426380171302))))) (q (q (q (q (w 0x1f243e184130146 0x10f207cc05f0036 0x3e403181b11396 0x1f0c209809d13c2) (w 0x17c01187c90146 0x2b438c401b8036 0x13c440580238dea 0x1c1434286d706ba)) (q (w 0x17c25f84130f0a 0x1e143838334813b 0x4b2051c05f0036 0x8c32e40f995c6) (w 0x1b5c01b86c90026 0x6c3c287050d0a 0x82c569402380be 0x13c44418a4300f6))) (q (q (w 0x1a7c06882930046 0x12f4009865d002e 0x6c25f84130f0a 0x193a00dc0a300be) (w 0x17243224023872a 0xd4c12a81aa8147 0x159426b84d9062a 0x58c10682170e76)) (q (w 0x1f844a685210a3a 0x34403d89a90f5a 0x72610681aa8333 0x1a2c58c80ad054a) (w 0x267c26a868d0cbe 0x166c293873b11ca 0xf7419f807b0b42 0x76e26885250146)))) (q (q (q (w 0xe5434881990d75 0xcd41a681db0046 0x109c25f84130852 0x5c02f84bd0982) (w 0x6c01b80130526 0xe540cc869083b7 0x82c2a885f68333 0x16842b68b190bde)) (q (w 0x1a44056833f0d36 0x66420f868d0cbe 0x17441d941e78852 0x85c39d852b0356) (w 0x59c12b818b041a 0x25343d687e10a42 0x107c0f380d111ca 0x1ec214834d0332))) (q (q (w 0x1a2c06884348317 0x6aa0c5c4d10316 0xc6426d82ef05e2 0x166c2b6873b062a) (w 0xf7419f8a270b42 0x1924320864f0c4e 0x129c214834d0316 0x6660688acc8317)) (q (w 0x1ec34884330dd9 0x12ec2608023072a 0x5c02f818b0826 0x6c01b80130526) (w 0x76c1fd83fd073a 0x62e1888b188047 0x2b44fa85510d35 0x82c349865f0d1a)))))) (q (q (q (q (q (w 0xcec34b818b062e 0x197c349868b077e 0x3442b6858d0d1a 0xcfc56385a10b32) (w 0x8c29280a307ba 0xdc0098293002e 0xff41ce801b09a2 0xcd2009c1db07f6)) (q (w 0x4e02f80130f86 0x12f200dc9730c9d 0x1364011c4c1074a 0x5c00980190bb2) (w 0x104c48d403780be 0x5c009801900be 0x62c1d289308317 0xdc28e8129017a))) (q (q (w 0x4c00c87c30526 0x26e201bc05f002e 0x76e094818b817a 0xa4c17580230f49) (w 0x17c00b80130032 0x4c08880188047 0xf54088c05f002e 0x1d140884037806e)) (q (w 0x4c00c87c31266 0xc3c268805f002e 0x3cc3a2860c83cf 0x9fc0d185010132) (w 0x156428b83d50502 0x19140c586510c82 0x14020c5c4a70612 0x2a8c0d180f30132)))) (q (q (q (w 0x2f406f828104fe 0x8bc52e86631372 0x156418c818b14c2 0xbbc178856d0a2e) (w 0x8c26c87a50bc2 0x44425e83d50982 0x1f0c14984a7074a 0x17c00b80130032)) (q (w 0xa22011c1e7006e 0x76c31340378612 0x130426c85e10a4e 0xe9408884bd07aa) (w 0x4c00c87c30526 0xdc0f3805f002e 0x24cc2ed40238046 0xa4c18086bb0e8a))) (q (q (w 0xf5401184d10f86 0xe9425e84c10222 0x17c00b80130032 0x157c3a28aa2806f) (w 0x1ec09585210e76 0x23c1ea830514ba 0x12f4260803714c2 0xa4c01183a50222)) (q (w 0x5c00980190f86 0x27419a402380be 0x4443e183090cba 0x296c18086c9097a) (w 0x4c00c83a50f0a 0x8c01bc05f002e 0x1aec08e83148047 0x15b428b830101e6))))) (q (q (q (q (w 0x178455b86330c36 0xdc14984d90bb6 0x1d144dc80bd07aa 0x130408880230f86) (w 0x4c00c83a5097a 0x2a8a011c05f002e 0x24cc1808a610546 0xdc3c287450046)) (q (w 0x643e183a50222 0x5e02f80170026 0x8e19d85091415 0x5da01bcac10d4d) (w 0x186a04cc0ed01ce 0x213204eca690922 0x12fa079c94f0fa2 0x282088c3a90496))) (q (q (w 0x28c32e411d84a6 0x68e22d86888317 0x1a6c362829f0e31 0x18543a486c483b7) (w 0x79e35d86c10d92 0x866327837d0de1 0x95632a82ab0cb9 0x196212bc1c10ee9)) (q (w 0x92c25e429380f6 0xeb420142ab8756 0x11e4035847e861f 0xe0c2d787de80d7) (w 0x4540898668863b 0x1a5c0688654875b 0xfa64d286888767 0x6140bf818312ad)))) (q (q (q (w 0x1a8446f899c8817 0x149c13a84eb0606 0xdc4b9441f8b42 0x22fc51483d5083e) (w 0x13ac18188c11542 0x23a4358840b04ea 0x13ac205805f1556 0x3143f1441f84ea)) (q (w 0x2aac3588aa1006e 0x22fc47488c11452 0x13ac205805f0d42 0xde20f83e904ea) (w 0x211c211c3051329 0x3140a581d70d62 0x22fc4608a291542 0x107c1f483d50816))) (q (q (w 0x9d4275862d006e 0x13ac56040379556 0x2aac557859d017e 0xaf422089a10902) (w 0x23d426f826d0a0e 0x133401b805f11e6 0x9b620583348297 0x105402f897112ad)) (q (w 0xa1c074899484eb 0x264550817707d2 0xf9c2308a01074e 0x26602f81d3155e) (w 0x19c036808d1539 0xc0c185851283a7 0x63c2cc83e90812 0x74c50580230f9e)))))))) (q (q (q (q (q (q (q (w 0x29240f980991452 0x2aa44ab838f04ea 0x114c1af836708ba 0x102c2208aab04da) (w 0x266557814b006e 0x18b43508151144d 0x2fc30c86c68297 0x74c275814a83a7)) (q (w 0xa1c211414b9556 0xc0c46183e91542 0xdc27282950296 0x2665558099155e) (w 0x260a0a5c58313d1 0x235c18c41d382be 0x28f420485a10ada 0xe1c39a820b1556))) (q (q (w 0xcd422b893b1106 0x2640eb848502b2 0xde02f840b006e 0x15b418c820b1519) (w 0x14f40ab882b0b42 0xfb40478ab71546 0x1f5414a88e907e6 0xccc01b89e103ae)) (q (w 0x213c204409988ae 0xcd421089c282b3 0x75c3cf833483e7 0xb1417f40998132) (w 0x60c4bd87c1124e 0x134419a81f3030a 0x26fa0ebc037098e 0x7ce156878504ca)))) (q (q (q (w 0xf143ad87db0a1d 0x1c942c985c5077e 0x99619d842b0b66 0x1bb431b81510b39) (w 0x1034132870b0d82 0x286c15782bf127a 0x7cc58a839d14e2 0x20b422089d508a6)) (q (w 0xdc26387d50a66 0x52443242658666 0x1d9c31986bb0c36 0x16542c6856d0b32) (w 0x1a5c062861c84db 0xe74136885d0782 0x132446381f304db 0xa5404c803702fa))) (q (q (w 0x100c05a877c83e7 0x24f4238826d0f0a 0x7cc53882b70586 0xd8c58a83f7052a) (w 0xf5444b83f307da 0x131c04c848904ca 0x12040eb8333006e 0x19ec1428a6083e7)) (q (w 0x5c41585990b1a 0x9944dc8b1484cb 0x75c00b833302a6 0x7cc55b82890186) (w 0xfda132c0371302 0x9b626389e113aa 0xa1421e8a2b14c1 0x1f542d083570ab2))))) (q (q (q (q (w 0x104c58a84531056 0x9941ce82ad1042 0x2a8c136829502a6 0x5c11981d70666) (w 0x7cc55b82890186 0xab2061c0371302 0x93422983ab0826 0xfcc51682b90faa)) (q (w 0x7cc00b8b210186 0x26040eb83330132 0xb0c17f40c3806e 0x13dc283803714e2) (w 0x4dc185864e82a7 0x1e3c20386a70c66 0xf542b2856b0a3a 0xf0a09bc3ed162a))) (q (q (w 0x25940f9c38f073e 0x1664433858d0d82 0x1adc04786a10cce 0xc54432825d0d8a) (w 0xa5401b84a7026e 0x4de1f68b1507aa 0x17609a8afb00b9 0x4dc30a889b0c35)) (q (w 0x5ec17e82c900ba 0xfcc1ae836502a6 0x75c199809907aa 0x13dc283829505ce) (w 0x289c30d41378186 0x16fa0a9c6210c2a 0x19fc21584930716 0x1bb4276833b042e)))) (q (q (q (w 0x1e3c41586a70de2 0x15a42b587250fe6 0x110425383150aca 0x7ca12ec0370faa) (w 0xf7c2cc89650b1a 0x1a8433386c11056 0x97436286b70d76 0x264253805d02a6)) (q (w 0xd7c229829505ce 0x29c417e81df06ce 0x13dc28384c7105a 0x275458a80c30666) (w 0xdc09b87d503ae 0x21342d6842a80bb 0x1b0449e840d12ca 0x110436286bb011e))) (q (q (w 0xe320a9c0370faa 0x1b4c3858a6b00ce 0x21441c7808d0dfa 0x104c11a41f388ce) (w 0x7ca11ac037002e 0x7ce203840907ae 0x1e3c0f986830dd9 0x15942b4856b0e4a)) (q (w 0x11042538153062a 0x24f42068b150faa 0x5343004153806e 0x5360cf86330d76) (w 0x8d40a9813515f6 0x2644ea805d0572 0xd7c229829505ce 0x7f40fb87d506ce)))))) (q (q (q (q (q (w 0x4dc4168a7105fa 0xccc27b8507098e 0x176061803703ae 0x1744f083630a65) (w 0x1ac201bc03703ae 0x5043e9405d871e 0x2dc05a87848133 0xefc19d83b2816f)) (q (w 0xd3c08f40c38782 0xf744e28b14823f 0x15fc24b413787aa 0x8c20a9c4431416) (w 0x3ea0cfc33b01a2 0x24207dc10104de 0x131c416404f809e 0x75e11980168123))) (q (q (w 0x12520f9c09114e1 0x47c20341fd842e 0x166418b83150812 0x147c28e851b0aca) (w 0x54437a411f85d6 0x9760048978846b 0xa6c1da81c309fd 0x32c4fe41c3852e)) (q (w 0x17c121801684cb 0x9be208883484db 0xe9440f889d0335 0xd04227843d0fd2) (w 0x9d63e08723066a 0x182c30d81510c29 0x5260a48632855b 0xabe07883eb080d)))) (q (q (q (w 0x200426180d50ba5 0x1cec3bd809704fe 0x166c29385170ab2 0x3c406082af0b42) (w 0x18541f586670d6e 0x25e499868b0d92 0x35606d80e10cd1 0x1b144b2848504e5)) (q (w 0xeb2078c94f070a 0xabe40e83a50d0e 0x104402b892f0101 0x15e1578965034e) (w 0x1f3c2cc814d0811 0xe4403380570706 0x27da02bc6bb0bf6 0x17ec02b836b029a))) (q (q (w 0x29ba02bc6bb00ce 0xf7441e86c51336 0x91405889b90d72 0x16bc3da40818d7e) (w 0x26e2078c6b901e2 0x104436080f115ee 0xc2c34584bf081a 0xdc36483350102)) (q (w 0xeac201836b0612 0x1fc03e8669075a 0x1aec03386bf00ae 0x1f6183803680af) (w 0xda040c68b0d92 0x1c7435c40f18612 0x160c4248a0b07aa 0x1a1a0d3c12b0a46))))) (q (q (q (q (w 0x23fc0054245874a 0xdc46a833d0152 0xcfc20386c907aa 0x202054c6bf0806) (w 0xe7442e848707ba 0x105c1b586150152 0x27fc1c885fb13d6 0x160c2cc81a7070e)) (q (w 0x1484291851d0b1e 0x192401280670256 0x259436086b900ae 0x9c0148963048a) (w 0xdc4564885c804b 0x2432040c57d035e 0x16042c7885d006e 0x43c04083891416))) (q (q (w 0x1a2c18386a1021a 0x199c35b86bd090e 0x4b41dd84068103 0x161c3e785270b32) (w 0xe74201836b070a 0x19c01281050102 0x15c324801508ce 0x9144b286c10d72)) (q (w 0x1aec013802912c6 0x20c012c0570a26 0x160c1bb8a0a804f 0x2b942f4852306e2) (w 0x14142be85130216 0x42c57c80c9019e 0x18bc32486670d6e 0x1a2c28984868053)))) (q (q (q (w 0x259401486a1060e 0x10402c8403073a 0x15c324846700ce 0x15c01384290772) (w 0x1aec19f86c8804f 0x2b9428e8599006e 0x192403385130d42 0x15433481190c5e)) (q (w 0x9e02b8025004e 0x1b04208880d0105 0x9e02b8025004e 0x246c33480b11371) (w 0x9435f8411101a 0xd2a014c0270d72 0x9402a8669015e 0xa401386b9074a))) (q (q (w 0x207402c80828053 0x15c01386b90052 0x16c423f4025804a 0x225c19a402788f2) (w 0x1564ed839a8053 0x15e10a80691239 0x1bb2040c3dd077d 0x2a636f870f068a)) (q (w 0x7fa086c06f0351 0x43e18c83150416 0x26ca0d3c21711d9 0x11920d7c439037a) (w 0x12f20dec367037e 0x245a0ffc26709ea 0x24e2122c921078e 0x1392133c9c1137e))))))) (q (q (q (q (q (q (w 0x167a157c45911d6 0x13f437a42b7919a 0x2b6a15cc6910c36 0x7c36382a902ae) (w 0xb9c4d042bd87d6 0x176c12d82bf8982 0xfac15e871700be 0x1b1c31181570552)) (q (w 0x4343bd425b803e 0x1a74184865b0182 0x1c0436a868100fa 0x7c363803702ae) (w 0x43414e8aec821b 0x145c01b801f0d8e 0x101c2d0856d0a4e 0x43600f86c702ae))) (q (q (w 0x1dec40882010631 0x9c434e865b053a 0x15b42938559060e 0xdc00f86c702ae) (w 0x1c340c787ac8403 0x196c14e844d0182 0xabc138869d15b2 0x188c00f86c7060e)) (q (w 0x1684204838715ae 0xdc08683d50402 0x7c363862302ae 0x436379825b0e36) (w 0x1c0436a86810159 0x80600f86c70de6 0xad41b382f71109 0x1e040f888131492)))) (q (q (q (w 0x2940dd88e9090a 0x1054268810d0e06 0x96e100871700be 0x204c10581c10475) (w 0xf741e14271814a 0x2f413842af8676 0x17c05f841504b6 0x96e03d82010e2e)) (q (w 0x884436880b1525 0x96c05281bb090a 0x96e100871700be 0x1c5c12d87030e69) (w 0xdac438425b8402 0x1e6409542718806 0x21b215ec271020a 0x2940dd82210796))) (q (q (w 0x1c6c01b87350e06 0x80438b805f04b6 0x1022086c10d0e06 0x1b5434080570b42) (w 0x1b1c05f86f30e02 0x29ec0868607003e 0xcc200fc10d0de6 0x2fe0d6835309a6)) (q (w 0x120a00fc01f0d65 0xa8c140410d86f6 0x6ee1f188a4835b 0x7a100c58b075d) (w 0x24f400f425b92c6 0xcc648d801e8587 0x1bb437884430571 0x1a6a15cc6f5126e))))) (q (q (q (q (w 0x31434d4333908e 0x1cb4387433d8c42 0x27a21a5c69f1512 0x160c1a7c3270652) (w 0xdee03d894c86c7 0x2ae21c5c4bf003d 0x12c41c5438d9106 0x19121cdc39d081a)) (q (w 0x1e1400f43af860a 0x1fbc45f880e876b 0xf0645f88f48777 0x2400b876f00bd) (w 0x97400f43cb801a 0x59c0b1855284bb 0x2184356416782ca 0x1f2c00f43e38d62))) (q (q (w 0x105e222865c8817 0x7a1d2c3a5003d 0x90c00f423f847e 0x107e265801e8487) (w 0x7a211c4bb003d 0x104400f4433897a 0x10d63b7801e8823 0x7a207c4a7081d)) (q (w 0x12dc00f443f896a 0x1166259801e888b 0x7a127c4a7049d 0xeac00f445b898e) (w 0xea61d4801e8757 0x7a125c24b003d 0x207400f42498492 0x1056253841488c3)))) (q (q (q (w 0x7a232c87f003d 0x222400f446f8e86 0x120e38e801e88f3 0x7a246c91f003d) (w 0x242c00f426b84d6 0x126e25389688923 0x7a250c7c9003d 0x270c00f44b1938a)) (q (w 0x12d625389bc8967 0x257225bc981003d 0x129c26744b9894e 0x12f646a801e8977) (w 0x7a25fc917003d 0x276c00f44c393c6 0x131e4dc801e898b 0x7a264c8b7003d))) (q (q (w 0x14cc00f44cb93aa 0x133e4c4801e899b 0x7a063c0c7003d 0x129c52a44d39072) (w 0x1386543801e89bb 0x7a273c4a71555 0x129c0f8427984f2 0x13f6253899483e3)) (q (w 0x7a0bac175003d 0x145400f45018c86 0x14263ea801e8a0f 0x7a28ac4a71221) (w 0x259c00f451b945a 0xbce25382f28a3f 0x17a01fc4a7007d 0x1f0c00f405f894e)))))) (q (q (q (q (q (w 0xc3e253830e8a57 0x7a05bc0b7003d 0x129c1f441f383e6 0x246048801e87d3) (w 0x7a09bc137003d 0xaac00f41118222 0x9d613a801e8557 0x7a137c26f003d)) (q (w 0x9400f40298052 0x7fe0ff801e804b 0x7a122c245003d 0x15400f4533904e) (w 0x129e2538a1080ab 0x7a16dc2db003d 0x28fc00f453d91fa 0x156e38f8206803f))) (q (q (w 0x1ac22aec9d30bf5 0xe941ba455f82aa 0x15c61c786908ac3 0x124a2bac7b7025d) (w 0x195a1a8c49506a2 0x1a2a249c639027a 0xc041f444958602 0x191410b8b188af3)) (q (w 0x1a4c474869b0612 0x17c34a868d0cbe 0x54420385a107d2 0xf5431585790d16) (w 0xc0401b45798d22 0x1ef444a88488aff 0x18ac262813d0216 0x1a5434483e9066a)))) (q (q (q (w 0x1a2a2cfc645070e 0x197c3498301015a 0x12522d2c69b0d1a 0x1a4c39a85f700ae) (w 0x169434a868d0cbe 0x18ac09e84090b42 0x167c02bc645070e 0x125402b8036892b)) (q (w 0x54434840578d22 0xebc09e8690892b 0x125631584950d16 0x167e34589330351) (w 0x169626584c50939 0xe5443783910ab9 0x149439f45ad87ba 0x127422085ad0d76))) (q (q (w 0x18241c8834a893b 0x82c405849d0dea 0x1044009449d9106 0x5821a5c34b0b5b) (w 0x284c05382710262 0x5341ca829f1036 0x1e3c2d680a88263 0x43c036856b0e5a)) (q (w 0x4c435d85250c02 0xe1c39183610696 0x10fc2d28019093a 0x53427c84c108b2) (w 0x29240fb81f90596 0x220c1058221043e 0x122c0bd818104ee 0x17fa054c183066a))))) (q (q (q (q (w 0x2adc3d082330612 0x149408785650026 0x1922087c2770d76 0x63c184820700d2) (w 0x13542db8447011e 0x1cec35e86670a22 0xa842ae82990f72 0xe542d0859b053e)) (q (w 0x77c08783dd067e 0x290c4aa406984ee 0x197406888070312 0x1c5427686b50612) (w 0x13e426080690c12 0x7dc0fc814d1026 0x82c110821f1492 0x5ec0c08277091e))) (q (q (w 0x220c1a6848b0306 0xcd424582770032 0xcd42d280a90306 0x1292034c48b0306) (w 0x7dc19a845711ee 0x60c034845b096e 0xe5c46740698916 0x17c46880368153)) (q (w 0x2c12087c069082a 0x66c004802b01e2 0x1f64521872315b2 0x5ec0c08277021e) (w 0x60c19a84570152 0x2a603484dd0916 0x12d40fb81830fd5 0x18fa034c0690152)))) (q (q (q (w 0x12e2054c6c9046a 0x1a9a078c18105f2 0x43e350862d02a2 0x18d2098c88110f5) (w 0x5363758653027a 0x1cd419a803d107d 0x77e032817b8452 0x4e40a6809d001a)) (q (w 0x144c181849500d2 0x193c0bd8a6883ef 0x1a40a6806503ee 0x144c09c8303092a) (w 0xb0400741f7801a 0xf402741f98576 0x29a439a833502f6 0x4e4114814d0c9e))) (q (q (w 0xc0c24a8069026a 0x6fc081404f8a26 0xbec546849f001e 0x7e419284f70e56) (w 0x1a4027809d03be 0x5341818229092a 0x7dc09a85130272 0x13e0708670801f)) (q (w 0x53600388a11241 0x2720bdc3571245 0x55c0a4409d8246 0x5244d886ba8293) (w 0x29a43274149855a 0x52404ec09d060a 0xc0409e84e682af 0x6fc275862c837f))))))))) (q (q (q (q (q (q (q (q (w 0xc0427e81bf8602 0x54431b41df8a26 0x1aea0fbc6ed0d82 0x130425940f381e6) (w 0x1a5c430874f081a 0x1a542418175066e 0x13e405881fe83f3 0x1304240843313ae)) (q (w 0x24cc221874f11de 0xa43a286970372 0x2084456869b03f2 0x1c9434a8335074a) (w 0x101c2cd873b0b32 0x21720dcc69f092a 0x16341c7809f0762 0xcc405884c6813f))) (q (q (w 0xc0449941f9891a 0x22fc34f86910bb6 0x130424a83d50e8a 0x104c34a81f90966) (w 0x17dc4cd808c83ff 0x1a541c783910d36 0x14c348849502b2 0x198419b835b00b2)) (q (w 0x13140ff84b10906 0x9ac230833506d6 0x104c0fc83310496 0x198443a808d8d2a) (w 0xe9445f84b102ea 0x1a540fc83310496 0x1684373882082b3 0x12c41ea8691080e)))) (q (q (q (w 0x46c08b84910c8a 0x1a540fc83a5092a 0x10ec0dc808c822f 0x12c440f802d07aa) (w 0x1a4434a84c70986 0x2320acc3a502b2 0x5643308875029a 0x7e4198824b074a)) (q (w 0x41408b408d8d2a 0x1a5419a408d811a 0x5c440f89cc822f 0x25ac345414d8236) (w 0xdac41283010aee 0xac4214814d08c2 0x197c34981b90826 0x15b41c7808d0772))) (q (q (w 0x25cc2cc87cf0b42 0xd3424a83d50d22 0x20841f6869f0996 0x18ac34a83a5022e) (w 0x1a440dc8a60829b 0x45e08b83ed07aa 0x167a0a6c69b029a 0x4b402185f7110e)) (q (w 0x2f43088129028a 0x130c26388bf0e8a 0x1a3432f869306d6 0x145c293856d0e46) (w 0x1a5434884070b42 0xc2432283d5092a 0x4aa0a6c14d022e 0x5342308105112a))))) (q (q (q (q (w 0x149c08b83090c8a 0x125434884070b42 0x28e4348411787aa 0x212c28e85990f02) (w 0x45434486450c56 0x1254057866110ea 0xf9c29980bd0962 0x45c0468411056e)) (q (w 0x1f5c322414d874a 0xdac1b9817101ca 0x23424a814d08c2 0x2f424183370962) (w 0x2320a6c1170a66 0x1a5408b848301ea 0xdc3de408d829a 0x1a3432f839f01eb))) (q (q (w 0x1a240468019092a 0x1ef44714117871e 0xe8c42682c30b32 0x15f42c58371065e) (w 0x1c841c1888f008e 0x6424a868d0cbe 0x10441c78467011a 0x166407a8972829b)) (q (w 0x45c34b814d0f9e 0xcd207ac08d092a 0x45e20884850262 0x22c43c541318d2a) (w 0x1a2a0a6c33508b6 0x17dc10582290dba 0xe7c1c38391014a 0x4c434b814d0f7a)))) (q (q (q (w 0x1a3432f80f50d36 0x3243448695092a 0x3d6348808d0032 0x130423c83fb09a5) (w 0xe3c477886f0902 0x1a6c267869f0d22 0x11bc22083bd092a 0x23400c833b0d2e)) (q (w 0x11bc1c980f5066e 0x3d419b833b0d2e 0x3d604680190d2a 0xc52079c0f30d89) (w 0x5362318131853e 0x1d620acc1e50399 0x6e60c7833b0886 0x18d40a889c9062d))) (q (q (w 0x5fc4af87c105ce 0x7fe3758183030a 0x110c3af87b90951 0x257c10b81fe8443) (w 0x1bfc0c1818502fe 0x17c46489a083ff 0x5fc210818513b2 0x5fe2128183084e)) (q (w 0x5fc3e082dd0a55 0x6143e082ff03fe 0x98c4d3417f8306 0xc0c27581850a56) (w 0x5fe0bf83010d56 0x60e0b6817108fd 0xcdc1e383c50031 0x6162c9839d017a)))))) (q (q (q (q (q (w 0x7fe0bf88bf130d 0x1c8a11ac17f0669 0x5fc3a2424b82fe 0x9ae0bf882884c7) (w 0x22fa005c17f0015 0x5fc47442ad82fe 0xb060bf88c0856f 0x1062165c17f1041)) (q (w 0x5fc47042fb82fe 0xcbe0bf899a85ff 0x2bfa0bac17f02e9 0x5fc39a433582fe) (w 0xd360bf88da8697 0x29221abc17f0a35 0x5fc07e436182fe 0xe4e0bf89c081fb))) (q (q (w 0x7ca1cbc17f152d 0x5fc01441f382fe 0xe8e0bf8a348053 0xf02133c17f04cd) (w 0x5fc0fc43b182fe 0x45e0bf811683f3 0x21da062c0c50359 0xc0418f417f8a4a)) (q (w 0xef6184864a835b 0x9ec18c43c193d2 0x1adc10385130fae 0x161c3dc856d00f6) (w 0xca4193864b13d2 0x128c1a585fc8833 0xc2420c820b042a 0x1a417d84510d6e)))) (q (q (q (w 0x119c1fa801704da 0x13d421941ad835a 0x106610583a287eb 0x26d2210c29f0632) (w 0x6b4368841100d2 0x8d2212c4eb059a 0x21f411a442788ca 0xe34139822a8877)) (q (w 0x8ae0be82f7046a 0xb9c105829f0625 0x7641798a1f0dae 0xadc21d822b137e) (w 0x15b42138069090a 0xc0435b89e90b0e 0x10943518329064e 0x8d20d6c1ad0da2))) (q (q (w 0x52c2c8422b914e 0x1b2c06886310297 0x6b61948327035a 0x192c21283090d45) (w 0xdc36b41ad835a 0xb5420c820285e7 0xc9c1e042038d46 0x80c2d985850652)) (q (w 0x16d43dc855904fa 0x63c193832d0862 0xf02101c1ad0d9e 0x10c42d985850652) (w 0x1b3c193832d031e 0xa7c179438d835a 0x1b445d85fc85e7 0xc9c1bf8385070e))))) (q (q (q (q (w 0x161417986b70652 0xe340c784310b66 0x1b3c19683270406 0xe3418f406d835a) (w 0x2022036c06d0da2 0x1b320d6c32d064e 0xd8c2b44203828e 0x1b4c10b82030632)) (q (w 0xa7c1de82f380da 0x1f3c1a7432d8dae 0x125c1c786cc869f 0x1f5a1b1c7830882) (w 0x185c1b186cb01a2 0x80c1798879052a 0x1b4c10b8329064e 0xd3c2e2856500da))) (q (q (w 0xcb418486b70c96 0x1b32101c3010d6e 0x16cc2c282f38e42 0x7e420886cf035a) (w 0x1b4c13b8329064e 0x80c18f86d100da 0x6b610186a309d6 0xc9c1df83dd0d99)) (q (w 0xbca18fc6cb0656 0x1b5c18f85910b06 0xca419381ad006e 0x1b6101806d0da6) (w 0x20619583270101 0x1a320d6c3070d45 0x1f5a03ec06d00fa 0x192c0a384e1017a)))) (q (q (q (w 0xc0c35b8329064e 0xc2c366806d0d1a 0x1a32101c06d0d1a 0x202179c06d0616) (w 0x1b2c19483270296 0x1b34179864b0406 0x20403e86d68103 0x1a3427581ac80fb)) (q (w 0x802036c07d00da 0x1ce4095407d8a0a 0xb9c5218ab88103 0x106410383170312) (w 0x1e5c45984d68297 0xa743d641ad8e76 0x1c9c4fd4201827e 0x8d2101c13f0a92))) (q (q (w 0x12ac2a742f385ea 0x50418fc5db080e 0x1702193c2a30182 0x139a194c41d141e) (w 0x1e0455687631392 0x68c3b9892b148e 0xc2c11a8305026a 0x13ac01b805f0266)) (q (w 0xcae1cb80670612 0x17ca196c3fb0595 0xd8e195834f89d6 0x57a1bfc07b0ac5) (w 0x19c49f808b0602 0x95603d8254871b 0x1d041cbc15f0115 0xd41c643bd84d6))))))) (q (q (q (q (q (q (w 0x24fc11a877305ea 0x1fd41bf83630656 0xd8e1958363065a 0x105a0c1c7f50305) (w 0x233212ac25500f6 0x22b40af822d0496 0x19c4f880650602 0x24fc11a80db074e)) (q (w 0x92c1b2808a877f 0xc041a0815f0792 0x8d449f83bf082a 0x17c1bf83a701b6) (w 0xd96184836300ce 0x139c193c3eb064d 0xdfe1f48647153e 0x199407380e501b6))) (q (q (w 0xd9427580371566 0x139412a40e786c6 0x2241af835d140e 0x27cc1c6815f0732) (w 0x254c032893f00ce 0xef2044c8371322 0xff40ff89870602 0x38401080ed0012)) (q (w 0x39c01680e9127e 0x222016c06706c6 0xac01083970696 0xd8c074893f01c2) (w 0xc04073823500ce 0xc04044425585f2 0x12242428089871a 0x384015802101d2)))) (q (q (q (w 0x39c02f823506c6 0x2240e882e486bf 0xe5c27c834b0a2a 0x3b4004830104aa) (w 0x24fc070802b0042 0x8d4033836301d2 0xd7c073805f005a 0xdc1bf8ab28043)) (q (w 0x3b407480e10042 0x86275836301ce 0xa8c2738a6d063d 0x2f454f815707d2) (w 0xd3c19580df0616 0xb627580371566 0x254c4f98a210525 0x1204242830903be))) (q (q (w 0xb40ea847d0602 0x8602f802106e6 0x9c44a0838f03b5 0x5e42eb402d852a) (w 0x19e1b98a630cd2 0xb92044ca7f0305 0xab4271847b09e6 0xdcc033816d02de)) (q (w 0x22614a89f10112 0x66c0ed8a650879 0xb94127817d0762 0x75423e848109ee) (w 0x10540b8834106e6 0xb41d382950112 0xb6010805f046a 0x114c005841513e1))))) (q (q (q (q (w 0xab427283b108ba 0x39e14a82f51266 0x3c4033857302e1 0x22b41d3834d0112) (w 0x39c0168485056e 0x17c11a83070602 0x19c0c1402d852a 0x24cc1798301060e)) (q (w 0xc04183805f0936 0x2504200818280cf 0x17c033823501ce 0xc1c08d8119052a) (w 0x74a016c02d0602 0x8b2033c2f5006a 0x9c4500838702be 0x5b40c183a7065a))) (q (q (w 0x754010806500ce 0x19e02f823503a2 0x22610083010d89 0xa0c4f680430239) (w 0x149c2ac885f11ca 0x173434840e780da 0x147c0e5842281e3 0x8cc0c480170822)) (q (w 0x1e5c39d827f0502 0x55e0148532823b 0xd1c0afc3a507a5 0x1e403984fa82df) (w 0xc2432c417980da 0x8cc26084228307 0x36c1f887c68337 0xcf43ad8ac68397)))) (q (q (q (w 0x1bc20e9c6f10772 0x251c1ed422d867e 0xdc38c82a90abe 0xc1c3628659027e) (w 0x188418180eb017a 0x2a0416540e381c6 0x11f2071c0e3060e 0x19c17240eb921e)) (q (w 0x80c302820b05ce 0x51401680f30fc2 0x77c04183010c42 0x2f407280db0cb2) (w 0x1fd41b5832d0de2 0x1a6c43a85a70232 0x3aa016c02101c6 0x169c0ea811b06e6))) (q (q (w 0x21d2016c02d074e 0x21cc0444067874a 0x39406d86590c42 0x19c2d3825d017a) (w 0xb41d2838b0822 0x96a016c0e30d36 0x3041004067868e 0x5bc01580668107)) (q (w 0x83413081aa80cf 0x46408d85a68113 0x3ce08c8aac81d7 0x1bc209fc26f002d) (w 0x464004803701b2 0x6ae057825c82df 0x29ac038807700f9 0x34442f85210b1e)))))) (q (q (q (q (q (w 0x19f404a81ab0dc6 0x1a6c0898659020a 0x1c603680f302de 0x1c64116825d0dc5) (w 0x4ac28e8599006e 0x464057810500e2 0x1c607981130cb2 0x18ec32c813d0de1)) (q (w 0x4fc089807100fb 0x1c608c8aad016a 0x1bc415181410bb5 0x2be1ea83ed0e32) (w 0xcdc03e87d70cb1 0x130411a80af0792 0x2c432c86210866 0x138405e80e501b6))) (q (q (w 0xeac038840306d6 0x2c63a8833e815f 0x1bc431d807d1096 0x196406887190d62) (w 0x53205ac0af0dc6 0x1c6434d86c50abe 0x1bc405a86e3060a 0x2ad401b869b015e)) (q (w 0x2d418282770d8a 0x5a057c69b006e 0xed437880d90822 0x2bc12482790012) (w 0x13d417240af8756 0x10d41c582ab08ee 0xeac20180af0012 0x341ba800d00e2)))) (q (q (q (w 0x1d9a057c3ab00e2 0x2ba05ac6f10eb6 0x245416540f3955a 0x44e05c8009001a) (w 0x18840ed82c111fd 0x12243d3894d0022 0xb7427c86590526 0x54451286050612)) (q (w 0xc0431d86f10d8a 0xdac1ba81130dc6 0x91c12084030d36 0x2ac48a80b901e6) (w 0x1c400680090466 0xb0401e8a328157 0x166411680b50e32 0x14741c3833714d6))) (q (q (w 0x34447282bd0fae 0xc1c32c82930d36 0x1bc451286050612 0xdac05ac2350dc6) (w 0xb4079c0710806 0x2ac1e580090602 0x114c20a806a8157 0x2ac447984df007e)) (q (w 0x1b8c0e98ac707aa 0x1a6c06883fb0de2 0x8d418483070cb2 0x1c405583a70dc6) (w 0x1f2035c0af0796 0x1ae03580ab8612 0x100c1b5807d0169 0x1c418483010596))))) (q (q (q (q (w 0x2e4004800d122a 0xc2403e80f2816b 0x114c55840b98602 0x21cc19b843d046a) (w 0x17ac42984870312 0x34405c839d0156 0x704183869b0dc6 0xc2432c807b05ca)) (q (w 0xdd2055c071016a 0x2d405583a7005a 0x26038800d0012 0x2ab400484f500d5) (w 0x3940ab4009815e 0xb60c780c4801b 0x1ae098872711c9 0x712038c0db0799))) (q (q (w 0x1b400240ab80da 0x2be0368502800b 0x19b205ac06d0a09 0x1b427d40b980da) (w 0x3960368190818b 0x27ba079c06d138d 0x1b450e411380da 0x28603680a0827f)) (q (w 0x720a0c06d1239 0x1b40d4401d80da 0x2b603680ac82df 0x2c620c8c06d073d) (w 0x1b408f41a980da 0x2fe03680be823f 0x10ca036c06d013d 0x27e26085a1116a)))) (q (q (q (w 0x5bc3bd80430251 0x16842b685270a2e 0x1a6c31084070e62 0x2f407680e103fe) (w 0xe9433e86fd09c2 0x48c25883d50012 0x1bc418086c5028e 0xcdc3eb416f8306)) (q (w 0x1f407782630792 0xdac18383090cb2 0x3ac2708403017a 0x1f600483a502de) (w 0x26205fc41b017d 0x31405c409987be 0x3ae26087a48173 0x12fa062c0c509fd))) (q (q (w 0x51c323416f8822 0xe3c15e41478d42 0x6ea0d5c07b0307 0x11220ddc62114d6) (w 0xc644b9825906a6 0x7162b28599062e 0x13a0e9c2271625 0x292c323404f81b6)) (q (w 0x806208802e83ff 0x170c4ad813d0645 0xea413183cc8407 0x90604e80db037e) (w 0x18404983550469 0xf341e4817701ee 0x6fc13183a510b6 0x4d410e8325013a)))))))) (q (q (q (q (q (q (w 0x27411182030482 0x24e1a0823480c3 0xcdc05e87f10ca9 0x13ac241853302ea) (w 0xc0c24a829504c6 0x87419282c50cba 0x80c09a830103fe 0x184327809d0446)) (q (w 0x3dc034865881ef 0x1254111820300c2 0x29a030c09d0606 0x1bba01dc03b04c6) (w 0xec10140a78926 0x18418d8135013a 0x23ca01dc06105fa 0x9a4081406187e2))) (q (q (w 0x8d41d2803d0866 0x6fc07bc263083e 0x4d404e803b0576 0x40c27e80f68207) (w 0x27401d82bb026a 0xcdc0af403b8602 0x3de1318532813b 0xee182803b0271)) (q (w 0xec28941038292 0x2adc27681468273 0x4ec323414792fe 0x36c12e413b8c5a) (w 0x40c06f84e081b7 0x40c275810e8207 0x4ec52341038076 0x40c289413b89d6)))) (q (q (q (w 0x93c172403b8076 0xec18481388207 0x29e18280a68077 0x29c36181510c71) (w 0x142bd8370814f 0xc0c18081f88273 0x5d20a8c41300be 0x54402f823507de)) (q (w 0x29c4f2840682a3 0x1a640a886e101a2 0x57e18286570606 0xf7438a82c50999) (w 0xf5402f81510dc2 0x27c1ca415182be 0x20cc2a4409f880e 0x195c2bf8715014e))) (q (q (w 0x54430f83030d32 0x8cc42c4151860a 0x57e1f582a3002e 0x14240bbc4530469) (w 0xa0c119839a837f 0x1922101c18f0f6a 0x18a204bc6bb012e 0xba418b421d870e)) (q (w 0x9060c888408447 0x1082123c38706d9 0x2bc48142558aca 0x5940b18208815f) (w 0x9862cd833e84bb 0x27e04f81950b31 0x23920cac0d101e9 0x2d42d542698a9a))))) (q (q (q (q (w 0x55c58a40b5830e 0x125a137c0bd01a2 0x2a6a0e2c38f038a 0x8d20f4c4e703d2) (w 0x16840f4827184e6 0x12141d1820b0352 0x9ce27586a90cc6 0x1ac213cc48504e1)) (q (w 0x1a9c3548663015a 0x17140e2427384e6 0x9ce27582728547 0x161c4a742a9822e) (w 0x85c013814106d6 0x1aa409185f3004f 0x1ac415dc38f0cc6 0x9cc20886a70552))) (q (q (w 0xba62cc833e858b 0x9a17ec0b10255 0x1c143428719071e 0x48c4a3402780f6) (w 0x5d458a807b05fa 0x104401383210052 0x9e15482c504e6 0x88e2b282230545)) (q (w 0x9c15483210de1 0x130c28f4027858a 0x10440ab8331051e 0xa3e0138a4684e7) (w 0x62451142a9822e 0xcdc16c87b904b6 0xd1457988490b42 0x9cc4a98b1507ba)))) (q (q (q (w 0x27fc36486a10246 0x9c15486c50d76 0x285c12d4273851e 0x168419b82d70ab2) (w 0xf741a2884110aa 0x1a2c0fc826f162a 0x27fc147841104e6 0x1aec36486a10552)) (q (w 0x48c2894027804e 0x1a9a013c02704df 0x16a2139c6b5067e 0x9c02f428f867e) (w 0xe9444e82348553 0xbf60138a5a858b 0x4b428e859904e5 0x58404384a28637))) (q (q (w 0x113c41b817b01fe 0x112c11a80bb01fa 0xa2c14682850636 0x1ec00b823f0492) (w 0xaa409182c5162a 0x17cc15e4087804e 0x50205dc123074a 0x168403d80fd842e)) (q (w 0xe3c05d8b15068a 0x198c35380870d62 0x21e17e82a90d52 0x2b940858679023d) (w 0x1ec117828909da 0x9c55b8087004e 0x21e0138123028e 0xd0426282750fc9)))))) (q (q (q (q (w 0x154411a40bb846a 0x336066812c81ff 0xc320a3c4e11629 0x19f2043c0870246) (w 0xcfa0b0c1630c1e 0x27e06883dd013e 0x21e0138087011d 0x21c0bdc41503e1)) (q (w 0x105415d422f80be 0x13ac043822f0d62 0x432117c05f09ce 0xc444c6849703da) (w 0x43622182a5054e 0x104a0f6c22f148d 0x8be04681f90842 0x3e2076c0ed00b5))) (q (q (w 0x14b4358800500ee 0x7e42098467115a 0x18b4084810701da 0x8d405e836b0d4e) (w 0x4141d284e108c2 0x163417440f98cc6 0x119c1ba839d10ba 0x41431680f309de)) (q (w 0x2c541ee86ad0cc6 0x16c00a800701f2 0x21c0f686b50d4e 0x2bcc0938840802b) (w 0x1a9a079c3dd071e 0x1a2458a86b5013e 0x1ad407c80150346 0x138200ac1ed010e)))) (w 0xe8c31c409f81da 0x16c09b879b0416 0x18cc169810b09da 0x7cc10b0c7e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1787947744971800582),(4,16107331696),(5,98967590600839),(6,8671010164365583343730),(7,16174530593),(8,1080962878159519856),(9,15704932439),(10,74960485203532731975458843),(11,1917106),(12,14362787926),(13,12987219458760961687582),(14,15238852603522245197855),(15,1121515066619011186),(16,14429347855),(17,3837386685927330725902),(18,1058451475145834560),(19,9150643533478849101855),(20,129208120189042),(22,11437526317885521584153),(23,1044962122311057576),(27,2039994),(29,1761313),(31,9187428918740993122419),(34,91284894117785883143143462),(39,968358042658750560),(40,1058472916629209118),(42,118211526918258),(43,114911180210230),(45,1035928528602734689),(46,1080966171660525626),(47,1917043),(48,136903627546777),(49,124807254859944),(51,1058472920454586482),(52,16174653495),(53,299607786041985620508739362830),(54,8376924878735887951176224853385250),(56,972895731106128019),(62,1080982120619196528),(64,19647110820264355939172366),(65,292764214899236889),(67,1117019714067316767),(68,2373319253934111589753369781477410),(69,7674566190327676354696),(70,118209714733110),(71,128655746875456),(72,136903694557298),(73,15503909063),(75,74960485185573317101117504),(76,463924093771833369),(78,118207567249479),(79,8486470648439713448033),(80,34456525915544701768908806),(81,7084369466306188484638),(82,132506923434160),(83,128649974784033),(84,136352327729185),(85,32342455257716895141478406),(86,4169414573951772016671),(87,247607654820326871444354056198),(88,1292599620019085344),(89,2398324453952106733582),(90,34458297014635613919461382),(91,136899600736370),(92,247613398103517339262421909510),(93,8892371093252044406898),(95,4132543599405718667321),(97,103371643899066700337438802),(98,247603725516224686323537100806),(99,1103511116825542770),(102,10551785325735635435527),(106,7932964726946336424000),(108,9150666050926625734753),(109,1035946122064060530),(113,131955825238128),(114,31133529438102815655477258),(115,71946777681972486200700469567958466566),(117,74051170959814380025741344),(118,8486470648441726771297),(120,13577623355512066678838),(121,299615645240526341752062468123),(122,71031254910872691935535127),(123,118207768871026),(124,337600155644358754193399594514639321554971),(125,7969808679346279465096),(126,1072090229865184998748361842702),(127,132506654736529),(129,465521978768795551508016021619),(134,61146942257474661218891827075759939618),(135,105565598990369),(136,1017931725836279922),(137,50180385232885341968700090921890496518),(139,132506923622514),(142,127247965455200005283831830),(143,5821299173574735955843252532518938),(144,1116992773347090489),(152,11806461178467179749408),(155,6862796847897752903769),(156,32039338462675541940060166),(157,864793393640661025),(159,14351814606019314769930),(160,1072086299564922604850210136078),(161,292764764655050769),(162,53331280257041),(163,102264648646742),(164,12886147105),(165,6491118861798751458806268554379278),(166,36573585103541737923993632),(167,176478126055441),(168,128655813328993),(169,36574175471421786637598734),(170,1080969471201878075),(171,1058472920454709362),(172,10994750418568285085706),(175,70726624996401047004192790),(176,1360219033223643171),(179,30238918754318),(181,74962256293718157952106630),(182,94018043199622),(183,71032915243979706371031154),(184,124804368777350),(185,8634040102381926948953),(186,127008090284146),(187,16712016103),(188,213857293451279),(189,9150670557278186717299),(191,6288161053426657768778425201737759),(193,7748141471044366229518),(194,1932160251974828183),(195,194621209395299),(197,9150449851754554531870),(200,18943588268311194510422001581677608983),(201,10847144912192706764806),(202,71031254910872694150127639),(204,12618036865013211652127),(205,124252666609715),(206,126456052383911),(207,3837386685925720252447),(209,9150449853955188408377),(211,34155991763778153507987488),(212,130869909614858716412379167),(213,945818050664595487),(214,127243907144476693860114454),(215,9150666051479267647654),(220,36574175471422336863240247),(221,846823530906563873359207784503),(222,136355549880457),(223,136904701575282),(225,7870322672226120327016601966919714),(226,560846487607681651636061236271834883964960),(227,963870386419859479),(228,277330306866150151540777033762),(229,136903627317395),(230,10994736881380184383498),(231,188568391901206),(233,1085494517749325969),(235,1916979),(236,1121528813870317737),(237,9150666030035837517881),(238,15704998003),(239,10604142625),(243,614090803521092542702476001312),(244,1585369333080416288),(246,9150449853950691901471),(248,9150670557277918281843),(249,1121515066552057970),(251,126456722931745),(252,1017931725769457778),(253,1121528813870252205),(254,1657386792527724609),(255,837756398619541537),(256,8671014676762847412338),(257,108210298300753607003660310),(268,72541378780386344814592032),(270,596758430023418982762189094944),(272,2454456322406842444385121481343014),(273,68457675951880885720854169159995768864),(277,15503999142),(278,12987588758330063642656),(279,53174008461628519665812183550750367776),(280,3837386676579871416342),(282,200),(285,1771076599854733115406),(286,11289920815357093109778),(288,18943588268311194510422007630669299744),(289,102816485367922),(290,4685796232327918672635962653196402),(291,1020135434616293555064157765657),(293,1777873),(294,837769598330101906),(295,819754100241612915),(298,124528251809362770246688800),(299,6309002663585047068686),(301,1058472919313989746),(302,20267163662),(303,1080967826968477808),(304,1891578370459361312),(305,14564384921),(306,11437373171306787553299),(307,9187564043223227007144),(308,26296202859673312393682958),(309,118210788794503),(310,15705006261),(311,12885172255),(312,132506990731409),(313,12987624822859532550176),(314,8892371094353368023154),(316,132506923622545),(323,508960087898054681),(324,15704997916),(327,12987624852547017826336),(328,15704997921),(329,131951999451151),(337,68457675951880885720854163112413380640),(341,134152969150578),(342,16711885015),(343,12618117938603604238358),(344,128655411044499),(345,963870386016215063),(346,9150670557827942711496),(347,16175161561),(348,74962256289190369471234135),(350,7748069404104479465486),(351,132506922688573),(352,16711884953),(353,1121525514999611506),(355,136904768397465),(357,14430126230),(365,8671010163816297185394),(368,136353804386393),(374,1116992767508553756),(377,14429659271),(378,118210990121095),(381,98968060395688),(383,98967590625448),(391,963881381267652723),(398,36574175471417937675730958),(400,508942495980453919),(403,4464630033124864286745),(404,2454441465010640245104871907622946),(407,1085466478256726161),(408,124259243802738),(409,594266228560839694334852063254),(410,1121498023584948377),(412,436896997509955606),(415,1585333595798167584),(418,12987052816778589241376),(420,129207784259723),(421,16174948497),(424,61146921975065661993044060364001869858),(427,136901546942578),(432,98967926169768),(442,128656954572938),(444,1616854395612930118),(445,3209985700644520198175),(446,4169256925423282159647),(457,98967590600871),(464,968389930576674995),(465,16175161520),(466,14430134386),(469,14161174642),(470,864778550032515136),(471,106115086336030),(472,136903627571381),(473,8486322015906839584791),(474,136903291977842),(475,849263441162063704976221536281),(477,136903627571369),(485,15705006227),(493,19647258430245742634549270),(497,886437612163849164542370693178),(498,128655343878160),(499,1049465171511795922),(500,102266796138550),(506,115461405950066),(507,1121530461996646552),(508,1117010919181975702),(517,1062978720179241074),(519,15705333875),(520,129208120270962),(521,15705358563),(522,15436898419),(524,16175161393),(528,96722957958226299228446752),(529,134155586650226),(535,3837386676579334406158),(537,134154512908402),(538,842271545871089778),(539,1085494518957547689),(546,124808731189362),(554,1121523315305160857),(557,16712114290),(559,1117024664621465768),(560,118211057238130),(567,1058473471284658290),(579,26297162157928485549760526),(586,12214255649),(588,1121528809910419486),(592,136904365719666),(595,950359589014364275),(596,130568453148416927244681254),(600,118761685311602),(601,134155586953330),(603,136905036890226),(604,1117022462577901683),(605,74962256307208068395270259),(606,1121511768487010418),(612,124257364779122),(614,136903694680178),(615,1121525515335155826),(624,14429634674),(627,12483190880),(631,224308023345210),(638,102265185525790),(639,14315123789751604543522),(640,1042382087290659613793833115686),(643,9187559539073642471538),(644,136904768684146),(645,4169450602748791193632),(646,3514655),(647,7084369463005371957271),(649,12886196257),(652,1288077325875019807),(654,3383583),(655,1058473471284396146),(658,1116998272918749241),(659,3547423),(660,14647165183078376472610),(662,217710953578554),(663,219909976834106),(664,13097638688034136662050),(665,118761685434482),(666,3186983),(667,3186987),(669,2398346971950981890080),(670,129754990026866),(672,3481903),(674,4169432579003291844622),(675,3186995),(676,1288059732145463321),(677,26296202859679909463449626),(681,2029367051181713702926),(682,11806461178466844016657),(684,3547447),(685,11142698190821445124110),(688,1053960520640577650),(689,711649014735487006),(694,3547457),(695,3252579),(696,100063142092854),(698,16624574865262352122691598),(700,119309226369078),(705,3481935),(706,3514703),(708,15238055566996601700366),(710,3383639),(711,3449175),(713,3514711),(715,1035908187906162790),(718,508966138500882464),(721,3285347),(723,1080944184179867760),(733,157782737469454),(734,1080969474288787486),(741,360328655341436942),(750,3449191),(754,1445717610041311280),(755,2951812335760220307470),(756,2730433392477196206094),(757,1549697656571709014030),(760,4169256925423013724174),(761,102265185058831),(775,1360149214235279398),(820,864771402066083904),(821,130870020295329207393058848),(825,1085496712611577990),(831,4169432579004432842784),(839,237502095695904),(850,1117010367815032890),(876,515041091276025262817923924104),(877,19647221500734295821770766),(882,34154552746572828708651022),(914,3383655),(916,36572404367797585294180384),(919,1117019159009239136),(920,1116976274834137143),(921,12987624852550708895776),(923,2941215),(925,3449209),(926,3579064702805016444957),(931,3383599),(933,36574286124865180886564896),(934,12986944725439260139551),(938,1612345848116207671),(939,12322934004627232448586),(940,36573843430029008950460454),(941,1080981568514555993),(942,4169450606597081743374),(943,1360143716006101034),(944,151046518514938761147261861910),(945,1441214007528063008),(948,1040450275608043655),(950,1020099166546597742856454406176),(952,11437526296992653131814),(954,1771076599854733148174),(960,132506923630800),(963,132506923581642),(964,19647258394216945615552526),(966,62871559003796005113151628),(967,3514721),(968,2892097),(970,132506923581595),(971,3449143),(976,3383607),(977,36574286156372784414244886),(979,2398324455051618361358),(981,2810167),(982,2066283055127843823638),(983,2810143),(985,2547999),(986,1612345298024849463),(987,1292563332980850710),(988,3547439),(990,1117010367546597430),(991,2892119),(994,166583595704352),(998,2398346971950713405454),(999,3383631),(1004,1121528814205984976),(1005,1657386792527921217),(1006,827043686792193817293306978314),(1007,13208413754460270542886),(1008,19647110820264355939139598),(1011,1771058585456223633422),(1014,1035930179480633371),(1017,3481969),(1018,118211057508499),(1020,1116998273120780461),(1021,864792845160382608),(1025,9150639008432972570679),(1026,2398346971950981840910),(1028,1612345298024710199),(1029,1085497268072218825),(1033,132506923581610),(1034,1445686270402904086),(1035,19647258430258388293386262),(1036,131954281414705),(1037,1116998270905163831),(1041,105563787100214),(1045,1585320400987095065),(1046,136905573990569),(1047,1080982122229792827),(1053,16926990841650492131688462),(1056,29319698144468883111936022),(1057,132505110650929),(1058,126454441230351),(1059,4169401058202872963094),(1060,29319698112917294823981070),(1062,193521630584864),(1064,16107307089),(1066,29319698112917294823981078),(1067,1657386792527921249),(1071,10551929453568162258970),(1081,1080990366620844071),(1082,129206710657163),(1083,11437373169657520209951),(1084,11806425149669825052697),(1088,132506990485703),(1096,12323911287394498347078),(1097,118761685434439),(1098,100066161770511),(1107,127008761258150),(1109,118211593429015),(1110,1085496717242679497),(1116,12618009843414642122777),(1122,34154552733074675485425696),(1123,136904768413877),(1125,1121528814138753193),(1128,1085496717980688557),(1134,6715326495144419672203),(1138,10551929453568162258958),(1142,34155991763778153507848224),(1145,136903694655641),(1154,819754099772031030),(1155,7969714099905612628104),(1156,127243907148985244444270679),(1161,571996609764109550677863374870),(1162,98416425255046),(1164,1035946125889290374),(1168,1040455772025569414),(1170,1080966174814453809),(1172,11031603344631304355874),(1177,1116998272919207993),(1178,132505111232685),(1179,126456051793959),(1183,10604380175),(1186,12617969311018801094687),(1189,1589895470011703334),(1190,26296202859679909463449614),(1192,34155991790804699544371238),(1193,105563719991311),(1194,1117019163639873575),(1196,1035914781552861214),(1197,810742502202261534),(1199,864790096045736000),(1200,1053967120931905690),(1202,1035945574924869696),(1209,1585329197751664672),(1211,132506923630768),(1219,65289927304997658451706002),(1221,235851754438736),(1224,105563720712225),(1225,1121528814205984944),(1227,136905036882101),(1232,134156593750204),(1233,1080963972637270070),(1236,157232310509590),(1237,157232310509594),(1238,1504258906900848657),(1241,9150666051479267508390),(1242,1085496717980680364),(1245,6715326496793754263686),(1247,124806650757288),(1252,176479200354336),(1255,136903225057464),(1263,9187564043226314096808),(1267,508960086354550806),(1268,183623408467999),(1269,1504258906229653535),(1272,129207784399021),(1273,10603986959),(1276,1441214007528095776),(1279,1080969470195408960),(1281,216193674982449174),(1284,34154552728568325870919702),(1285,1504258906229702670),(1289,105562780467215),(1290,14362001441),(1292,226506979418144),(1296,508966138030858272),(1297,11142698198518026551334),(1299,508960088569348128),(1301,1396207697464320050),(1309,1589829497702973454),(1312,113643491624268673533354039),(1314,10671095862),(1315,105565599457344),(1317,837722860897443871),(1323,16926990787607296603275286),(1324,124807523311784),(1325,136355146842232),(1326,128655343992862),(1328,128655344189494),(1329,1058457524204880006),(1333,1080990361923018823),(1334,9150422813660022513722),(1335,132506923376816),(1337,131957100331120),(1338,128658297012326),(1339,2066283055127843823641),(1345,1080950778497736734),(1357,102264246001680),(1361,128655343943704),(1368,1117024663345430617),(1369,136351925076083),(1370,131948912058401),(1371,15704997984),(1373,1121528814205796521),(1374,12322934004627232448526),(1377,131953677172766),(1381,3800277004654282457102),(1383,4665484102188652763256395961466894),(1389,4169401058205087760416),(1391,183623811121183),(1392,2398328957551801262102),(1396,183632469221390),(1406,1085462078800461854),(1409,131952066560054),(1411,9187577553474769576146),(1412,9187577559522083528914),(1416,129206173802666),(1417,1085494517749383337),(1418,14362820694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ca093c3210e31 0x48c3f6863b0676 0x18cc085809f162a 0x21c07c810b024e) (w 0x51a04fc01503da 0x205c07cc0bd01a2 0xd12093c2ed0c56 0x27c09341479346)) (q (w 0x5408582d705a6 0xd6415a401583da 0x38a04fc4850f02 0x1d841ed40e38642) (w 0x121445682b4824f 0x9264568234847f 0x1ad416580ed0d4d 0x82c12b40ed874a))) (q (q (w 0x29624280a508fa 0x11ac3ba88430855 0xe1c05286af08da 0xdac2ee858315be) (w 0x4ac2f485210a46 0x3b458a833b00f6 0x168c29740a58d5a 0x17741f1846b030e)) (q (w 0x17cc09585e90a42 0x3b458a833b014a 0x29609186b50d5a 0x922076c24914b5) (w 0x4dc2034249874a 0x3b41248ab700b6 0xe94095851d0b32 0xb4418b40ed80f6)))) (q (q (q (w 0xcfc55b42578db6 0x95c10583a314b6 0x4ac28e85650b32 0x294076807b162a) (w 0x3b604381ed002a 0x8b212bc6e50e31 0x38c58a82570642 0x1ec095851d0b32)) (q (w 0x5404380ed014a 0x47c31f40a583da 0x2c5406881270a4a 0x7b400a812b0492) (w 0x296c35a86850e0a 0x38e03d80a50d3e 0x65434b82af0d21 0x2c54290858f0842))) (q (q (w 0x7b428e8565045e 0x34415740ed810e 0x3b453a8a61156e 0x163c2b2822f162a) (w 0x7b404385210a3a 0x15602a823e81db 0x5407180ed1355 0x60c37a40e3814a)) (q (w 0x2f416540ed8e32 0x149c116c129023f 0x1c6437a884d0b42 0x2134358422f874a) (w 0x138405e81270d4e 0x95e046829f0b32 0x8bc12b851d0459 0xa3c37a422d874a))))) (q (q (q (q (w 0x4a428e859901c6 0x25cc385422f802a 0x49a12bc3dd055e 0x95c35386910a4a) (w 0x14742c78599045e 0x2c540ca81290a42 0x29400a8087045a 0x2c52071c0e303da)) (q (w 0x7e4119829f0a96 0x104c52d801714c2 0x21c00a80a501c6 0x12c09c401583da) (w 0x33c505838506ee 0x1561d28054814b 0x38e350810b0c5d 0x92409580b11629))) (q (q (w 0x5407186c900f6 0x2c600a86bb03da 0x48c1d289530305 0x42e00a86c503da) (w 0x49e1ee819110a9 0x38c093810b1629 0x199c0f680b113fe 0x21c36086c90d42)) (q (w 0x5404780150d76 0x171c0368908802b 0x52036c3dd0b8a 0xd2c3c0401584de) (w 0x99c46389de810f 0xd2c22681fb03a6 0x1ee412e81408163 0xa6c10d831881c7)))) (q (q (q (w 0x1de03b80cc8217 0xe8a066c0370029 0x49e40989b503de 0xe9422d82ad1611) (w 0x6461b589e88273 0xe9422d82ad160d 0x21c20780b083db 0x24c1e84087889a)) (q (w 0x184c0f7c2630163 0x3440608b1509d6 0x9e454d41fb817a 0x102402f805d0722) (w 0x13ac4d4851d0b32 0x13840fdc4e703f6 0x86e05e80d1162a 0xa0a0a8c151156d))) (q (q (w 0x8aa116c20905aa 0x1044116822b8312 0x3fa116c4ed02a2 0x1ac41c883e50452) (w 0x7e40c182bd0822 0x2c52114c303074a 0x8b4353822904e6 0x14743cb85410b32)) (q (w 0x26a403d85210a46 0x7ee01b821b03f6 0x298210dc30307d2 0xc0c0fd821b01ea) (w 0x298408b833281eb 0x23434887bd01ea 0xdc18181fb0436 0x113c21b820081eb)))))) (q (q (q (q (q (w 0x13ac0ff86a683f7 0x1bba100c0f50246 0x13b40a840a7814e 0xb5c16c855282a3) (w 0xec50a80d1024a 0x4bc16a85ba8437 0x8a603d812f8aea 0x8d445381890436)) (q (w 0xec50a849501a2 0x8040a8841101ea 0x10440fd42018606 0x292c35341fb846a) (w 0x2d207ac0f50402 0x286438540b582d2 0x1ec0968acb0a3a 0x13ac16c80f905ae))) (q (q (w 0x1bb44f98aca82d3 0xb5c16c80f902d2 0x3e20b4c4eb0246 0x213443940f989d6) (w 0x4a428e85990452 0x1bc11c80b48403 0x4bc141842d00ea 0x1bb437889370e5e)) (q (w 0x1e5c2ee820109d6 0x5a407c81290a42 0x3d40a884670606 0x654423406f806e) (w 0x1a6c0468b150f7a 0x13ac01b806f0d22 0x1fb2037c1510606 0x34407a81231596)))) (q (q (q (w 0xc0c24a803b142a 0xb6416b806f024a 0x3e607a8636816b 0x4f407c818f0451) (w 0x125401d8a1501a2 0x3e603780b50606 0x3e449b89f3025d 0x285424a80d1016a)) (q (w 0x48c181806f0076 0x14f44df406f81ea 0xe8c112821f14b2 0x13ac05ac485024e) (w 0x282037c06f02a2 0x1d4141828104a6 0x241a021c043031e 0x249411a815d007a))) (q (q (w 0x60c2a28263074e 0x110c353802100ba 0x63c01b86b50d62 0x2c5405e80f50d5a) (w 0x1a24060861301a2 0xc7203ac06f0606 0x1d402e85f3013a 0x48c05e80d1162a)) (q (w 0x1ac401b86b50d4e 0x1ab41818689031e 0x4b203ac0f500de 0x149c2ac81290086) (w 0x1a9c03a89e68087 0x2b7a03ac06f0d62 0xabc19d85910b06 0x1ad407a86ad00ba))))) (q (q (q (q (w 0xec50a80d1006e 0x1a9c03a83030d12 0xdc0bd405d80de 0x2c5430980f700eb) (w 0x3d405e80d10182 0x1bc02e83030d12 0x734001823c813b 0x1e5c29b85470506)) (q (w 0xa64150852109fe 0x1eb44d485eb03c2 0x1d40c785f31406 0x198c3548123013a) (w 0xc0c34480f50d5a 0x17403780370d6a 0x1a9c09181ff08ce 0x10c2ca400380de))) (q (q (w 0x1ad435386ad055e 0x7e458a80d1006e 0x3d4001841300be 0x3c181806f0d12) (w 0x13f2001c12300ba 0x1c2021c003060a 0x252c0fc405d874e 0xf74120406f909a)) (q (w 0x1c60378b1512b2 0x1d627080df0e65 0x191c320844300e1 0x196402886550606) (w 0x1972038c0031506 0x19540c78071006e 0xc327800300a2 0xc1452e8305016a)))) (q (q (q (w 0xc0c1d780030086 0xc27e40438006 0x27619d824080e3 0x1882050c24d0845) (w 0x5aa016c02d0886 0xec50a40b582e2 0x1d641bc832881eb 0x125c0f5818f0eaa)) (q (w 0x2564541806d10ae 0xf7423386510c82 0x197432c844301ea 0xc32780710caa) (w 0x3c02140718086 0x191c0a8803700e2 0x142007c3050006 0x2974001800f09fa))) (q (q (w 0xeba007c3050006 0xe00783030006 0x110c26d898b0bbd 0x10e19f8018801f) (w 0x1c600182770619 0x291a07bc3370fbd 0x43c51340f98006 0xa7c00186a70d62)) (q (w 0x48e55984eb01f2 0x159a092c41503e2 0x68c35087630a02 0x1ad4221800304ee) (w 0xf7404e4129831e 0x110c0c7806f0d72 0x1b0435d86c513fe 0x9dc00186a10cce))))))) (q (q (q (q (q (q (w 0x1d7c16a88c480df 0x1d1c10b818f0252 0xb2a097c7630aca 0x169c358882f01d2) (w 0x1eac0dd40e98012 0x22a016c70b005a 0x1fc016803302b6 0x2743ac838710a2)) (q (w 0x4dc07480190676 0x19f4358829f0b4e 0x9dc439870b0012 0x5540a68018805b) (w 0xb408a837308c2 0x1c40018a270d62 0x9dc092806f053e 0x1bb409786f0805b))) (q (q (w 0x494037829f005a 0x994002857a805b 0xde42ac85851122 0x11c03c85b50b66) (w 0x63c4a880230fbe 0x1b144ff89650886 0x1a8433386c10d76 0xb3c3b840058006)) (q (w 0xce19d87588047 0x11e1ee829f0371 0x2ad2037c00303ed 0x3d4002806f008e) (w 0x11e233802d0076 0xde41ec83e10171 0x1d6406580d300e6 0xcec118842f0eaa)))) (q (q (q (w 0x1bc449b872f042e 0x11c33786e90dda 0xec07a8005053e 0x162338277005a) (w 0x1c3c35a866b0d1d 0xc3648719042e 0xc00286f50152 0xf7410e8344800b)) (q (w 0xe941a5823e805b 0x1e3c19f403b80aa 0x643da85b3008f 0x1b0436486bb0076) (w 0x103409282770006 0xea02ac005024e 0x1bb203fc005024a 0x1fc00c802d0f6a))) (q (q (w 0x15942b587250f1e 0x121413b8421053e 0x1540028127081a 0x19ac2da87b480ff) (w 0xe8c01d820b0032 0x15403f86b50e1e 0x49c206812504ee 0xd9c0184055800a)) (q (w 0x27c15a819d075a 0xd2c11381330f02 0x17ec05e80250746 0x16142c989ad055e) (w 0x1b2435d87b50b66 0x1c413b80030d82 0x49c2068485024a 0x15407a8135000a))))) (q (q (q (q (w 0xc4c15f84d8804b 0x16d4392856d0bb2 0xa7c07a820b0f6a 0x25dc220803280e3) (w 0xf74037818f00e2 0x49c20680f5053e 0x156401183128067 0xe8c2da820b0ada)) (q (w 0x1a9c37689370f6a 0x103413b829f0066 0x15407a8005024e 0xc02a80a9004a) (w 0xa044558808800b 0x8e0c787a10e4a 0x110c3b1856d0951 0xce1dd895e804b))) (q (q (w 0x15600180cd0c8d 0x128a037c3d7017d 0xdc00240718696 0x10843c8802c800b) (w 0x22e001810e80ff 0x15ac3c7827903d1 0x13ac35a80050842 0x22a04fc0f90246)) (q (w 0x244a045c09f09d6 0x5bc5368613078e 0x55c00680bd01be 0xc013805104ee) (w 0x1ad4002808b0822 0x27c3528ada813f 0x1a840d186b10d4e 0x104409382770006)))) (q (q (q (w 0x91204fc0050116 0x10440338157001a 0x229c1198a2a801b 0x13042ac82350846) (w 0x27fc4b9874b0b42 0xf7420881270d8a 0x14400680190d76 0x140458003004e)) (q (w 0xd6c49040b984ee 0x248201cc1010072 0x2f406e83c3066e 0x56c509855a817f) (w 0x229c0c480bf0072 0x16643dc858d046a 0xa5449989730b42 0x1b1435d83dd0172))) (q (q (w 0xa400c8411024e 0xc0138051001a 0x2e60458277000a 0x231416782d50a75) (w 0x11c2ab40cb842e 0xb3c0758422808f 0x2ac402387710466 0x229c0c480cb0de2)) (q (w 0x642088127046a 0xc0138051001a 0x27c13b80050116 0x32a04fc0b9053e) (w 0x49c38c86b50456 0x1b24002808b0822 0x5e410340b98006 0x1e840c481c304ca)))))) (q (q (q (q (q (w 0x8d411188a70e8e 0x1c6437a82170172 0x1ad436486850e0a 0x3400c8429013e) (w 0x49c001802700a2 0x9dc002808b0822 0x27e56d86b0801b 0x1cec13e819b09b1)) (q (w 0x2e62d0859b0ab2 0x163414a80bf0071 0x10140a485990172 0x27fc11a88a70312) (w 0x49c09a802700a2 0x9dc00280290822 0xc35d83dd0116 0xba01cc00d01ea))) (q (q (w 0x10440de851f0366 0xc01c86c8805f 0x1fe40d883928073 0x155a05cc10101f6) (w 0xa040b78921030a 0x2e405e80d701ba 0xc01380510312 0x49c017800d026a)) (q (w 0x9dc002808b0822 0x35c06380a08173 0x26cc0d7817d0202 0xc01380510172) (w 0x49c017800d026a 0x9dc002808b0822 0xa4001829f0292 0xe40458005001a)))) (q (q (q (w 0x1600680030152 0x1392006c2c111e5 0xa6160802782ee 0xd42002c0370009) (w 0xc066402f8902 0x22e00281dc8073 0x2f408e859b00e9 0x1452d808b09c2)) (q (w 0x1a9404f4075806e 0x4a432386ad00ea 0x1ac413b80150346 0x22c35380030d42) (w 0x2864e489f8813f 0xb9c25b84811441 0x22c04f80a18142 0x1a9c35880030d42))) (q (q (w 0x4ba04fc003021e 0x13b453a829f014e 0x140478a5b14e6 0x22e001808b013e) (w 0x29c03a817315b5 0x29cc2768a5d053e 0x22c0478a5b156e 0x27c0028003002a)) (q (w 0x193c050865880eb 0xdc03a408b8c92 0xc002808e80eb 0x540028a5c811f) (w 0x11c3b8409f8006 0x29d40fc818f0032 0x2adc04782770826 0x1400b823303ba))))) (q (q (q (q (w 0x29e0a6808e808f 0x2f406f815f1545 0x140ee809f09c2 0x1d607f8074813f) (w 0xc642b5878f04e5 0x1d604780750416 0x1d41f2814f0aa9 0x64144808f053e)) (q (w 0x2adc023809f04ee 0x6405382eb000a 0x9dc55b8289013e 0x1452d808f000a) (w 0x11c0028290808f 0x3343224005806e 0x152023c0050006 0x334324405589d6))) (q (q (w 0x4dc47640758006 0xe3c32e80d90886 0x85c04586550cb2 0x33432c864f00a2) (w 0xc02a804700ea 0x11c01c8a5c808f 0xc2c00283e88073 0x23202ac039008f)) (q (w 0x15401c830b000a 0x27405087bc80eb 0x1a2432f89a30d2e 0x15400280030d16) (w 0xe41858075162a 0x2761858038811f 0xe400280031045 0x624168860e813f)))) (q (q (q (w 0x1d1c2b6851f13f2 0x1db42d0844114c2 0x1ef434f8973034e 0x15400286891346) (w 0x27c10b8075011e 0x1540504075813a 0x145818075013e 0x1401c8a450072)) (q (w 0x13f40288a5c8073 0x125c09d806c80ab 0x3d43278a83042e 0x110c32486410072) (w 0xc00a865d0caa 0xc09d805080db 0xc00a8a5d0072 0xe424a830b00da))) (q (q (w 0xc00a8ac3000a 0xe60028039092a 0x1b64f587570c9d 0x1f6a01cc0370071) (w 0x4dc39e40758882 0xe8c105864f00b6 0x197401c84fd14ba 0x189c17580050c8a)) (q (w 0xc00a86470c92 0xdc001801500aa 0x1cf2023c047002b 0x1ef453083a30416) (w 0xbac3488039011a 0x1a24001868b0c56 0x541858047000a 0x161668003806e)))))))) (q (q (q (q (q (q (q (w 0xa00ac3010005 0xbdc00140378486 0x11e0e880028073 0xa02ac1d50005) (w 0x46c001405b886a 0x27608c8002811f 0x73204fc2e50005 0xc1c00140a7800a)) (q (w 0x2e618480028153 0xa05fc2e30005 0xb7c00140c785ba 0x33617c80028197) (w 0x13ba069c0050a59 0x265c00140d7800a 0x37643a800281b3 0xa022c0050089))) (q (q (w 0x132400140df897a 0x3ae158800281d3 0xa031c0630005 0x234400140f593e2) (w 0x3fe00283b681f3 0xa080c26d0005 0xaac001410f8222 0x4561e580028223)) (q (w 0xa08cc00502b1 0x14073411b8fea 0x39e12f8002800b 0xa03ec07d0005) (w 0xf7400740038206 0x195432e8a830316 0x664387400f8cb2 0x30c3de83dd0cba)))) (q (q (q (w 0x1dc00240c38032 0x1dc062400581a2 0x1b14098871880ef 0x5fc34840c58d36) (w 0x48e05e883a8207 0xfd2092c29f04d1 0xbd40b641278756 0x30c0814129861e)) (q (w 0x4be00c87970b1e 0x24cc04b8a210431 0x1540e0811b0252 0x1924243868a8237) (w 0x4c600c895312ca 0x1cbc29f858f0185 0x4ce10b875d040a 0x27cc14787bf0185))) (q (q (w 0x46c00c81310266 0x11d420181df073a 0x70425c82350902 0x188208dc0150196) (w 0x11d409486f1064e 0x2438c84b9046a 0x32c08d86590d36 0x7d425d411b80aa)) (q (w 0x46e08d80cb0972 0x85c102875f1089 0x98c44987de8253 0x14fc30a80190bba) (w 0x288c05e80c101a2 0x1a2c4a9818f0bd6 0x4ce32486c10d92 0x27c03d84a701d9))))) (q (q (q (q (w 0x27e43b182e7053e 0x3b609487470aca 0xdf440285cf0219 0x1a5c34f88950352) (w 0x119c076865f0d26 0x63c11040ed842e 0x1954322865d0146 0x54099821701da)) (q (w 0x159406240ed8236 0x824001874705ce 0x3b443980090526 0xc72062c11b002a) (w 0xf4435d8337071e 0x185400c80bd04c6 0x63c53b819f0f5a 0x179a076c4430d16))) (q (q (w 0x257a026c04d0092 0x98c02e847f14c6 0xcdc09880cd04d6 0xe74253831d013e) (w 0x24cc35d8183071e 0x1a2c4a9818f01da 0x5432486c10d92 0x1bb209ac4150236)) (q (w 0x1d8c2f8818f1392 0x129c1654137853e 0x3441738019013e 0x4ee50187cd017a) (w 0x1ec10b813712aa 0x1a4209ec1350236 0x173c0a4c4971346 0x1a7c44a81410886)))) (q (q (q (w 0x59409e86930d2e 0x31609a8217018a 0x1974051818f0049 0x4d406286550c8a) (w 0xbcc5314025802a 0x1884073801908fe 0xa4c0418003024a 0x21cc00487190d8a)) (q (w 0x105401286590d36 0x144c02f811b002a 0x2540894025802a 0x24a402240958006) (w 0xcd41dd404583c6 0x34430a80a38032 0x257c4a985eb0182 0x17c01281c1008e))) (q (q (w 0x1a2c360818f0c92 0xfc4af40c5802a 0xf340018235019a 0x185400c82c10396) (w 0x1a2c05e80c101a2 0x4c406680328227 0xa0c11984af013e 0x1eb429082950f2e)) (q (w 0x63c06281131352 0x5432486c10d16 0x146400c4033804a 0x15943b182950776) (w 0x1d7c2a187470a1a 0x42403b40c5842e 0x1dd414b82f1020e 0xdf431b850d100a)))))) (q (q (q (q (q (w 0x1bdc094854300f6 0xbfc0d080c50cea 0x17c01281c1008e 0x4ea03bc033042e) (w 0x8ea062c21700f6 0x1ec10b837d04f6 0xbd41a48596820f 0x105400c81cb046a)) (q (w 0x71449b410980be 0x34428e878903c6 0x173c083810911ca 0x1bdc05980e30c3a) (w 0x3140b1818f00f6 0x85c01284d100ee 0x3d448240778066 0x8d4272845d018b))) (q (q (w 0xe0a083c37d052a 0xf442be83370fba 0x159405e8049003a 0x85c3b187e10102) (w 0x197c00c83bb052a 0x12455e86908093 0x6a42c38107018a 0x1a4c34b8579112a)) (q (w 0x9420a80770cbe 0xcc10b805f09d2 0x100c1b5806c80ef 0x18341dd803f0032) (w 0x1d8c43c8235052a 0x150c3a385850aca 0x704023875f12b6 0xcc10b805f004a)))) (q (q (q (w 0xfe03b86450caa 0xb0423d84f109c5 0x17c414a829d0c1a 0x2134327406d8c8a) (w 0x85c3af85430f1e 0x12b43928808818b 0x63c3b188c50aca 0x7944948118820f)) (q (w 0xb9c3dc80948213 0x4240fe850b0b9e 0xa5c14d864f1506 0x644ac80c5020e) (w 0x1b4010807300f2 0x1954322818f007e 0x85c03b86410ca2 0x105402f84e90066))) (q (q (w 0x3440514033804a 0xa4c04185eb0c42 0x940e080470022 0x1b14439869b0cb2) (w 0x20b201fc033002a 0x11ec31084f30582 0xfc04f80e70106 0x9420a8009049e)) (q (w 0x1b14439869b0cb2 0x144c02f80150066 0x32c25c4025802a 0x1054019c813090a) (w 0x1b600a868a807f 0x172a01fc03f00bd 0xdac53783870416 0x8d40e082ff1576))))) (q (q (q (q (w 0x3e440984850f0e 0x105401f807b00be 0xfc24c8032807f 0x1054012805f01f2) (w 0xce00a8512804b 0x187401fc441058d 0xecc00c40778fb6 0x220403d83c90476)) (q (w 0x1e1c0e0823507f6 0x19544098485056e 0x2cc2e7807680f3 0x364360848101c6) (w 0x1de38586f7002a 0x1c3c00a81370d81 0x1ec03c870b00ee 0x5436040778caa))) (q (q (w 0x82c1d1870b042e 0x27ac00c407780ee 0x1d7c2a18585115a 0x70411a836b07f6) (w 0x1e602f88130f0e 0x543a382550c91 0x2bf440981c10ebe 0x1e602f818100f2)) (q (w 0x23cc1e880f70d91 0x256362861504c6 0x1a1438c80ad0a49 0xa5414f83b10e0a) (w 0x159400c80950632 0x2f406080d10bba 0x1f9c00a853f0e8e 0x25603d818f040e)))) (q (q (q (w 0x364163848100e9 0x17c443c818b0c1a 0x15942e280150c92 0x19640c782070e8e) (w 0x1204510864e80eb 0x1924083818b01b2 0x8400c801512b2 0x1e404a865900ea)) (q (w 0x1054012805f00ee 0x1e61d1805e80eb 0xa1c2ce803f0c29 0xfe06c84810d76) (w 0x29c02689ff0d75 0x14a429c803f0266 0x199c35e8213041e 0xfe00a82510d8a))) (q (q (w 0x63c041800d0c41 0xc40428368809b 0x3ec02085a70686 0x2f409f83ef007a) (w 0x8d404187ad0c42 0x1c640ed81250032 0x2427f804d08be 0x844106867d0dfa)) (q (w 0x674128803f042e 0x206403b818f02fa 0x13a403c807b002a 0x82c20a802500be) (w 0xe8c2de403180ea 0x1d41058031002a 0x1ef426a403180be 0x14fc22083e70e76))))))) (q (q (q (q (q (q (w 0x2254102869f0f02 0x82c260805707f6 0x26843c381c101b2 0xe440984850746) (w 0x36424080f0807b 0x1a7c2218148807f 0x38c2e7869b007e 0x54345803f8d26)) (q (w 0x13410b806c809b 0x15e401e869b112a 0x17c01886970c8a 0x960ef8025082a) (w 0x11ea018c2030789 0x4dc14b82f1005e 0x1d8c4fc82170382 0x1c2c36086370252))) (q (q (w 0x159429185410fe6 0x85c535403d8a3a 0x81c2578131078a 0x59c01e818f0aea) (w 0x34420a8795002a 0x148c2a085210b1e 0x94082801910be 0xcdc4f4404d80f6)) (q (w 0xf3a02bc2ad0792 0x295c31080bd04c6 0x1b636281db0106 0x19a4076826b1035) (w 0xcdc03682170d92 0xdac200805713d2 0x81c10481c108fe 0x160c12e803d031e)))) (q (q (q (w 0x8409585230a82 0x23c04e8105009a 0x10540128795002a 0x183c02289f8807b) (w 0x193a022c2170216 0xbd400c404d957a 0x16143068235009a 0x81c2f88543053a)) (q (w 0x1363248217031e 0x183c02281090bc9 0x193c54187c5042e 0x2564083829b052e) (w 0x13401080730032 0x23c3ca85630cb2 0x63c00a8649013a 0xf432086510caa))) (q (q (w 0xf62338025082a 0x122022c4150f29 0x1a7c482836b13d6 0x27e408680f508fe) (w 0x161c2e781c10aca 0x1dd401f80810a3a 0x119c20a812b0282 0x1a5c2bc86930cbe)) (q (w 0x1a2c44a869b042e 0xf43228045002a 0x199a012c025020a 0x17a01ec16502c2) (w 0x2ba421e4025804a 0xa0422081890f02 0xfe05880bd035a 0xfc326802d0c9d))))) (q (q (q (q (w 0x1e842b38485056e 0x15ac3c785650f9e 0x19240348afd0842 0x9c449f402d802a) (w 0x121424c818b005a 0x9402f801500d2 0x6e1ea801a805b 0x6b422080930879)) (q (w 0x159c00d80b1017a 0x19243b1856b0f1e 0x2a0c1a2403f802a 0xfc32680458c9e) (w 0x17c42b581890f1e 0x19640c5865d0ec6 0x9400a8649005a 0x15942208588807f))) (q (q (w 0x12610b87630cfe 0xa5414e80290c19 0x193c5418049009b 0x19240168659007e) (w 0x11201fc025002a 0x19743b1856b0f1e 0x8432686490316 0xfc0168659002a)) (q (w 0x5451386488043 0x192401089f3009a 0xb432c8025002a 0xadc0584021807e) (w 0x15042b2814a805b 0x4b401fc5230a3a 0x116242802d017a 0x2392026c4190fc1)))) (q (q (q (w 0x12140228019007e 0xdcc02a847c807f 0xb406a8096808b 0x15e2428045002a) (w 0xe041c3880b0469 0x8140e0847d06d6 0x15042c183a30416 0x15c00c88e50a46)) (q (w 0x12140108025007e 0xfe010807b00be 0x21c3fd89cf0469 0x121401f89930fb2) (w 0x9402f801500d2 0x15e0f78620807f 0x1241c781ef0c35 0x15e05e80c100ae))) (q (q (w 0x6b426c83530391 0x85c25582370e76 0x59c3f0883b0a42 0x15e2148057025a) (w 0x1f8431280bd03dd 0x15c38c82170166 0x78c084835080af 0x2d411d87890082)) (q (w 0x7bc3b4805d017a 0x1c140a085cf04c6 0xa5c39882170d0a 0x15c0ed829f0536) (w 0xfc00a84670852 0x15e012805f0042 0x136426b83e10391 0x1d8c25582370e32)))))) (q (q (q (q (q (w 0x1cec068894d0fc2 0x239428e85650a42 0x78c15186f480db 0xa7c10b89f90476) (w 0x14742b2806d03b6 0x6406888e502ce 0x9400a842900ae 0x185202bc03f0042)) (q (w 0x5405e80c103de 0x166442686ba80db 0x84036812d0a3a 0x5402b803f0d8a) (w 0x27fc1a2406d804a 0x239428e85990d76 0x15c364806d0032 0x1ec01f8021002a))) (q (q (w 0x122402240578042 0x1da400885a7008b 0x1b6004806108aa 0xd1c01581770879) (w 0x2c4004806d01de 0xa8c30d402b855a 0x8ec14a81e30052 0x85c3b189f910f2)) (q (w 0x59c28e85650056 0xab405880bd025a 0xfc010805f0852 0xae02b802509a2) (w 0x122400183ff08f9 0x11540738011008e 0xe00482c1001a 0x1e9c257875b1289)))) (q (q (q (w 0x6410b80030c42 0x18840e2861a8007 0x8ec14a81e30052 0xc0598319062e) (w 0x14742c787f30aca 0x23940b385210a46 0x10a4015801901a2 0x134401f802100be)) (q (w 0x257a001c02500ae 0x18422a80d5008a 0x5435d4009802a 0x2430a8287001b) (w 0x2600a82ad0162 0x6406889e70019 0x5400186c50012 0xfc010802500be))) (q (q (w 0xe010807b00ae 0x263f08295004d 0x85c2bc80b1017a 0x122006c0150d16) (w 0xacc01482950ae2 0x15e410b800d0012 0x512004c0150d16 0x17dc348847d06d6)) (q (w 0x21c46580d906c2 0x2434d84851326 0x19142bc805f112a 0x29a004c0250006) (w 0x13fc05a85370082 0xa940f1876900ba 0x1e2411d81a50242 0x2c405e8a030fc2))))) (q (q (q (q (w 0x29a006c21708ce 0x14d429b81930002 0x69415281e309fe 0x280c3f087890476) (w 0x640a386908003 0x85c0a085a1001a 0x1a4c32f85790d36 0x3634f80150d16)) (q (w 0x623384190001 0x10a400080bd0059 0x6419f86908003 0x82c0a085a10d3e) (w 0x225400680010746 0x1a2c349865f0c8a 0x1a7c012805f002a 0xc52000c0030012))) (q (q (w 0x2001c2a505de 0x1ebc15740018152 0xcec05240099352 0xcc000400d8136) (w 0x4623b809e8003 0x143c4ff83df1081 0xee435d89650c2a 0x9619d80308043)) (q (w 0x27a000c0b90001 0x3741b984451622 0xb0c088817100aa 0xfda013c00108b6) (w 0x24fc40c87e1052a 0x44c8808b08b6 0x2dc04781708053 0x9e00082c3004e)))) (q (q (q (w 0x11cc2018445013d 0xae22d84f908e2 0x194283835d0db1 0xe4066806303e6) (w 0x411a80350056 0x2643084007800e 0xae41d8acf0d22 0x116c1fb829500f6)) (q (w 0x264400c81c70116 0x7b400083b50466 0x1a016c001099e 0xa4013802d07fa) (w 0x7b400c81c70042 0x44c884cf0586 0x11cc1fe809e800f 0xb2427c803701be))) (q (q (w 0x116c266809100c6 0xadc00340218586 0x1e00080a90042 0x245408781270021) (w 0x118427080dd01de 0x3ba008c001074a 0x862088157021e 0x12c406b801d0035)) (q (w 0x1e3c01e82170002 0x1d8c2b2856b0e8e 0x119c008806703ce 0x1f44c880071266) (w 0xe9448c40118002 0x4400080211376 0x8c00e86548023 0x34c06b856f030e))))))))) (q (q (q (q (q (q (q (w 0xf400083a5011a 0x85c3b185650e8e 0x1f4008806703ce 0x1c49984670002) (w 0x225409640119322 0xf0c2ca8527000a 0xb6c4908189066e 0x64000841100a2)) (q (w 0x1a6c4398268800b 0xae456d86590526 0x6e4c8893303ce 0x96c19b81cf0785) (w 0x3a407a800b032e 0x6c2088051000a 0x4400c81c705c2 0x2e4c880070002))) (q (q (w 0x82008c0010075 0x46000801100ce 0x1aec30a80990d81 0x1ec026401b8c92) (w 0x860008116803b 0x256432e80ff1171 0x74306864f0c8a 0x640e380210036)) (q (w 0x44c8800b0022 0x1e05480071266 0x9643f9802f0815 0x148c0b181c103c6) (w 0x26a4501823b0f12 0x85c214800100f6 0x26a408e85208017 0x4028868b0d92)))) (q (q (q (w 0x1c6408e869a8023 0x26a43f08521042e 0x4400dc00100f6 0x1872008c00100a2) (w 0x163c3cb829d004a 0x26434b401d8bba 0x148400e86910c22 0xab4499401d9352)) (q (w 0x8cc1d0827f130e 0x8600b8101022a 0x14843cb80c1000e 0x185434586490a92) (w 0x8c41580188047 0x152428e85990d76 0x264430a868b0c92 0x186c05986908047))) (q (q (w 0x4e403e82170142 0x232012c07b0002 0x5c27082330246 0x403d80251266) (w 0xa60eb8a08804f 0xb643b87630d35 0x2c4a017c45b07ed 0xb40ec81b70496)) (q (w 0x401782950592 0x91c34f402d8032 0x6c43b874d0c22 0xb449982e10206) (w 0x8cc3cb85650b32 0x4c08085210a3a 0x9c0e380191352 0x9e0118991000e))))) (q (q (q (q (w 0x13842b080eb11b9 0x26a43d98020805b 0x2f41d283f88043 0x9400080070042) (w 0x404689910046 0x4c119802a8043 0x71c00c807b003a 0x264400380270042)) (q (w 0x2fc01640138046 0x760038001002e 0x1964034815f15f9 0x191400e81c70052) (w 0x8c009860d0c9e 0x2e405480071322 0x193c03f865c800f 0x1a009c4850c8a))) (q (q (w 0x2a42674007802a 0x37402d401d8002 0x10441d2833100ce 0x2c36440218002) (w 0x140ed852507ba 0x6400080510022 0x268c0798848800b 0x1a7c3de869b112a)) (q (w 0xcdc00280d10d22 0xe4c0da819708de 0x3d40748235114e 0x64000841100a2) (w 0x40fd40058042 0x16054801d000a 0x7cc0318489096d 0x1c000801f0122)))) (q (q (q (w 0x1c00082c30582 0x13c4f385628017 0x85c3f34011817a 0x1aec49b89f30de2) (w 0x1cdc404401d8c9e 0xa4c535870b11ca 0xa5c298401f8cb2 0x8613487e7030e)) (q (w 0x254c098839d0305 0x7c06880208047 0xa4c33e88730dfa 0x7e00086590d8a) (w 0x1a6c44a80fd0d1d 0x197c349868b0d22 0x2e054800a8043 0x1c29984b10021))) (q (q (w 0x98c00083a501ba 0x1c000807d01b6 0x25545014011800a 0x8c10b8ae1053e) (w 0x7600c80d1003a 0x7c00e800f0c9d 0x1423380110032 0x54c00c400f8016)) (q (w 0x1a5c44a82171346 0x1a44046869f0d36 0x14000800f0d16 0x384270400f8016) (w 0xe9406d80dd0ce6 0x1b02008c0070002 0x136200ec6c90012 0x1ac5208ae10112)))))) (q (q (q (q (q (w 0xce4387829f07ba 0x148439d807b02ce 0xf0a00fc0d11352 0xcec3aa87ad00de) (w 0xaf41c4801f031e 0x163c2ee80c3073a 0x34403d89a90a42 0x344247801d0032)) (q (w 0x2c00780110032 0x24dc3d6401f800a 0x64068801f0a4a 0x14005800f0022) (w 0x19240c58012803f 0x3c0088019003e 0x4aa009c0050016 0x166429387cf001a))) (q (q (w 0x2254004833f0b42 0x197c348869f0d2e 0x4400c80130c8a 0x3c005800508ce) (w 0x268c0a940058152 0x1a6c34b8895042e 0x2e34586910d3e 0x6406883dd108d)) (q (w 0x3e14f8954801b 0x6fa002c5130009 0x4600380010582 0x2f406884e10031) (w 0xe940d5807c8027 0x173c1a8401f8002 0x38c14b81e308d2 0x3444a687890476)))) (q (q (q (w 0x205418c4023842e 0xd5c14a837a804b 0x42508233000e 0x116c25980190826) (w 0x1400884130002 0x1a44050868a8023 0x1422013c69b0002 0x411a83f308ae)) (q (w 0x460088027000e 0x1262013c0010115 0x44322802700d2 0x41d281aa8023) (w 0x1aec36286c9001a 0x1a1403d8022801b 0x94401829f0e0a 0x34400b8233042e))) (q (q (w 0x8c0ed801a8047 0x7c00c80d10852 0x85c00980248037 0x8cc00d86f10a4a) (w 0x440068001002e 0x92006c021000a 0x31c05d401b842e 0x6444b0401f8002)) (q (w 0x62421e8439066e 0x148c3cb85830506 0x8611989a90a42 0x82011c34b03a5) (w 0x2fc17d801308a2 0x400280170202 0x9d40ba401380d2 0xe9400f843309ea))))) (q (q (q (q (w 0x4c006401f8002 0xcbc49a89048027 0xd12010c0230696 0x2254012c3911476) (w 0x40401085f7042a 0x23400c8699002e 0x1a44345800d0002 0x1400980110d3e)) (q (w 0x4e3db89a8801b 0x8cc00083a5023e 0x20ea010c6c1031e 0x3e03d8013001e) (w 0x3a009c4f10949 0x4198800f8466 0xe9408f80050826 0x419880210002))) (q (q (w 0x3400280110826 0x34400e86ba8043 0x3440078016803b 0x140108019003a) (w 0x982007c011001a 0x39200ec019025e 0x8341b785650006 0x2042f4862b0a3a)) (q (w 0xe34981050256 0x100c02c80530f19 0xcbc010c375046a 0xe1c1c885f70006) (w 0x1c00e839d057a 0xcec44a86990d16 0x1a4400480c90016 0x3434b80110d3e)))) (q (q (q (w 0x4007808d0032 0x1400b82330202 0x83402580e48007 0x1604071812b070a) (w 0x30c09785950a42 0x2ba00ec0190676 0x9e2f4877506de 0xcbc01381050041)) (q (w 0xaf41c383910bee 0xa94055801d073a 0x197c003818d0006 0x225434c868b0d26) (w 0x324067833b0016 0x4434f86910012 0x23400c800d0d2e 0x8cc0808001001e))) (q (q (w 0x1c2001c005002e 0x1d642fb8441065e 0x1ef434f868b0286 0x4400586970676) (w 0x34007808d0032 0x1400b81010002 0x11ac1c240078006 0x150c2ee85850862)) (q (w 0xa9405582090a7e 0x1a4c0018007054e 0x225400286990d16 0x2406480cf0676) (w 0x1a5c008869f0d22 0x3c0468019001a 0x2f400d40038002 0x400f84e10cb2))))))) (q (q (q (w 0x85401240078c8a 0x256c01185f5127e 0xf7456d865900d2 0x8cc32280070032) (w 0x1e8c2208012800f 0x12cc16584c1017a 0xd2c0218001074a 0x85432c878f0bea)) (q (w 0x1ca446285570416 0x104c32a818f0ee2 0x5c0808233000e 0x192400286570c8a) (w 0xc327865d0316 0x2e428980a90022 0x2a 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h23 h39 h55 h59 h61 h95 h97 h109 h110 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569788 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u23 Z1135 23),(R u109 Z2320 109),(R Z3909 u112 112)⟩,⟨(R (R Z349 u87 87) u103 103),(R (R Z1366 u31 31) u59 59),Z2753,Z4011⟩,⟨Z616,(R u127 (R u95 Z1583 95) 127),Z3324,Z4147⟩,⟨(R u82 Z910 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3683,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z116 65),Z1224,(R u98 (R u82 Z2577 82) 98),Z3936⟩,⟨(R u1 Z423 1),Z1403,(R (R Z2909 u119 119) u128 128),Z4050⟩,⟨(R Z695 u46 46),(R u95 Z1640 95),Z3463,(R Z695 u46 46)⟩,⟨Z970,(R Z2085 u45 45),Z3764,Z970⟩⟩,⟨⟨Z194,Z1267,Z2647,Z3961⟩,⟨Z518,Z1437,Z2965,Z4073⟩,⟨Z784,Z1780,Z3540,Z784⟩,⟨Z1023,(R (R Z2193 u47 47) u59 59),Z3817,Z1023⟩⟩,⟨⟨Z276,(R u18 Z1306 18),Z2696,Z3984⟩,⟨Z547,(R u95 Z1484 95),(R (R Z3119 u123 123) u128 128),Z4119⟩,⟨(R (R Z827 u78 78) u112 112),(R u98 Z1838 98),Z3601,(R (R Z827 u78 78) u112 112)⟩,⟨(R u18 Z1077 18),Z2231,Z3864,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R Z2459 u46 46) u47 47) u64 64),Z3916⟩,⟨Z400,(R u95 Z1372 95),(R u126 Z2788 126),Z4034⟩,⟨Z620,(R u127 (R u95 Z1595 95) 127),Z3333,Z4153⟩,⟨Z917,(R u39 Z2013 39),Z3704,Z917⟩⟩,⟨⟨(R u65 Z127 65),Z1228,Z2594,(R Z3942 u78 78)⟩,⟨(R u65 Z437 65),Z1413,(R u61 Z2917 61),Z4057⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z3488,(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z982 18),Z2106,Z3773,(R u18 Z982 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1277,Z2671,Z3966⟩,⟨Z525,Z1441,Z2995,Z4077⟩,⟨Z789,(R (R Z1794 u97 97) u103 103),Z3559,Z789⟩,⟨(R u23 Z1038 23),(R (R Z2217 u111 111) u123 123),Z3829,(R u23 Z1038 23)⟩⟩,⟨⟨(R u23 Z308 23),(R u82 Z1322 82),(R u61 Z2709 61),Z3988⟩,⟨Z556,Z1502,(R u63 (R u61 Z3135 61) 63),(R Z4133 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,Z3617,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1088 18),Z2240,Z3870,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u23 Z1187 23),Z2525,Z3923⟩,⟨Z404,(R u95 Z1384 95),(R (R Z2880 u55 55) u64 64),(R Z4041 u112 112)⟩,⟨(R Z643 u45 45),Z1617,Z3403,Z4158⟩,⟨(R u23 Z936 23),(R u39 Z2020 39),Z3721,(R u23 Z936 23)⟩⟩,⟨⟨Z139,(R Z1233 u87 87),(R (R Z2620 u55 55) u59 59),(R Z3950 u78 78)⟩,⟨(R u65 Z446 65),Z1426,Z2932,Z4061⟩,⟨(R u95 Z753 95),(R u34 (R Z1729 u2 2) 34),Z3495,(R u95 Z753 95)⟩,⟨(R u82 Z998 82),(R u34 Z2125 34),Z3789,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1288,Z2680,Z3973⟩,⟨Z531,(R u61 Z1456 61),Z3071,Z4093⟩,⟨Z793,(R u34 Z1811 34),Z3574,Z793⟩,⟨Z1058,(R (R Z2221 u111 111) u123 123),Z3847,Z1058⟩⟩,⟨⟨(R u39 Z315 39),(R u82 Z1329 82),Z2732,(R Z4000 u112 112)⟩,⟨Z565,Z1514,(R u126 (R u110 Z3220 110) 126),(R Z4137 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1877 u45 45),Z3632,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1107 82),Z2259,Z3895,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u23 Z1192 23),(R u34 (R u18 Z2551 18) 34),Z3929⟩,⟨(R u1 Z414 1),Z1398,Z2897,Z4045⟩,⟨(R u109 Z663 109),(R (R Z1631 u31 31) u64 64),Z3445,Z4163⟩,⟨Z963,(R (R (R Z2058 u102 102) u103 103) u112 112),Z3758,Z963⟩⟩,⟨⟨Z176,Z1247,(R (R Z2642 u119 119) u123 123),(R Z3956 u78 78)⟩,⟨(R u65 Z452 65),Z1430,(R (R Z2959 u123 123) u125 125),Z4068⟩,⟨Z779,(R u39 Z1751 39),Z3521,Z779⟩,⟨(R u82 Z1008 82),Z2170,Z3799,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1299 18),Z2691,Z3977⟩,⟨Z541,(R u61 Z1467 61),(R (R Z3094 u59 59) u64 64),(R Z4115 u112 112)⟩,⟨Z797,(R u98 Z1828 98),Z3579,Z797⟩,⟨(R Z1071 u87 87),Z2226,Z3858,(R Z1071 u87 87)⟩⟩,⟨⟨(R u39 (R u23 Z319 23) 39),Z1344,(R (R Z2747 u119 119) u125 125),Z4007⟩,⟨Z612,(R u126 Z1535 126),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4143⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),Z3651,(R u82 Z903 82)⟩,⟨(R u82 Z1114 82),(R (R Z2275 u106 106) u112 112),Z3902,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3913⟩,⟨(R (R Z352 u87 87) u103 103),(R (R Z1367 u31 31) u59 59),(R Z2778 u62 62),Z4012⟩,⟨Z617,(R u127 (R u95 Z1586 95) 127),Z3325,Z4148⟩,⟨(R u82 Z912 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3684,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1225,(R u98 (R u82 Z2583 82) 98),Z3937⟩,⟨(R u1 Z424 1),Z1404,(R (R Z2910 u119 119) u128 128),Z4051⟩,⟨Z724,Z1643,Z3464,Z724⟩,⟨(R u18 Z971 18),(R Z2089 u45 45),Z3765,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1268,Z2652,Z3962⟩,⟨Z519,Z1438,Z2968,Z4074⟩,⟨Z785,Z1781,Z3542,Z785⟩,⟨(R u23 Z1025 23),(R (R Z2195 u47 47) u59 59),Z3823,(R u23 Z1025 23)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),(R u18 Z1308 18),Z2697,Z3985⟩,⟨Z548,(R u95 Z1485 95),(R (R Z3120 u123 123) u128 128),Z4120⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),Z3613,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1081 18),Z2233,Z3866,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1182,(R (R Z2460 u47 47) u64 64),(R Z3918 u78 78)⟩,⟨Z401,(R u95 Z1378 95),(R u126 Z2794 126),Z4035⟩,⟨Z621,(R u127 (R u95 Z1598 95) 127),Z3335,Z4154⟩,⟨(R u23 Z922 23),(R u39 Z2014 39),Z3706,(R u23 Z922 23)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1229 u87 87),(R (R Z2615 u55 55) u59 59),(R Z3944 u78 78)⟩,⟨(R u65 Z440 65),Z1415,(R u61 Z2919 61),Z4058⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z3489,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z983 18),(R u109 Z2109 109),Z3774,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1280,Z2673,Z3967⟩,⟨Z528,Z1442,(R u126 Z2998 126),Z4081⟩,⟨Z790,(R (R Z1795 u97 97) u103 103),Z3560,Z790⟩,⟨(R u23 Z1039 23),(R Z2218 u111 111),Z3830,(R u23 Z1039 23)⟩⟩,⟨⟨(R u39 Z309 39),(R u82 Z1323 82),(R u61 Z2717 61),Z3995⟩,⟨Z557,Z1503,(R u63 (R u61 Z3137 61) 63),(R Z4134 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,Z3618,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1089 18),Z2242,Z3872,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u23 Z1189 23),(R Z2537 u97 97),Z3924⟩,⟨Z405,(R Z1391 u123 123),(R (R Z2881 u55 55) u64 64),Z4042⟩,⟨(R u109 Z657 109),(R (R Z1628 u31 31) u64 64),Z3422,Z4159⟩,⟨Z941,(R u39 Z2021 39),Z3722,Z941⟩⟩,⟨⟨Z172,Z1235,Z2624,(R (R Z3952 u78 78) u112 112)⟩,⟨(R u65 Z447 65),Z1427,Z2946,Z4062⟩,⟨(R Z772 u111 111),(R u98 Z1737 98),Z3496,(R Z772 u111 111)⟩,⟨(R u82 Z999 82),(R u34 Z2131 34),Z3791,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1290 18),Z2681,Z3974⟩,⟨Z532,(R u61 Z1457 61),Z3091,Z4095⟩,⟨Z794,(R u34 Z1813 34),Z3575,Z794⟩,⟨Z1059,(R (R Z2222 u111 111) u123 123),Z3848,Z1059⟩⟩,⟨⟨(R u39 (R u23 Z316 23) 39),(R u82 Z1331 82),Z2733,Z4004⟩,⟨Z588,(R Z1525 u62 62),(R u126 Z3221 126),(R Z4138 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z1898 109),Z3639,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1108 82),Z2269,(R Z3896 u78 78),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1200,(R u34 (R u18 Z2557 18) 34),(R Z3931 u112 112)⟩,⟨(R u1 Z417 1),Z1399,Z2898,Z4046⟩,⟨(R u109 Z664 109),(R u95 Z1633 95),Z3452,Z4165⟩,⟨(R Z964 u87 87),(R (R (R Z2059 u102 102) u103 103) u112 112),Z3760,(R Z964 u87 87)⟩⟩,⟨⟨Z184,Z1248,(R Z2644 u123 123),(R Z3957 u78 78)⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),Z1432,(R (R Z2960 u123 123) u125 125),(R Z4070 u112 112)⟩,⟨Z780,(R u39 Z1763 39),Z3536,Z780⟩,⟨(R u82 Z1009 82),Z2174,Z3800,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1302 18),Z2692,Z3978⟩,⟨Z542,(R Z1468 u31 31),(R (R Z3096 u59 59) u64 64),Z4116⟩,⟨Z808,(R u98 Z1829 98),Z3582,Z808⟩,⟨(R Z1072 u87 87),Z2228,Z3860,(R Z1072 u87 87)⟩⟩,⟨⟨(R u39 (R u23 Z320 23) 39),Z1349,(R (R Z2748 u119 119) u125 125),Z4008⟩,⟨Z613,(R u126 Z1539 126),Z3317,Z4144⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),Z3665,(R u82 Z906 82)⟩,⟨(R u82 Z1115 82),(R u110 (R u109 Z2307 109) 110),Z3903,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3914⟩,⟨Z388,(R u95 Z1368 95),(R u126 Z2781 126),Z4013⟩,⟨Z618,(R u127 (R u95 Z1589 95) 127),Z3327,Z4149⟩,⟨(R u82 Z914 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3686,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1226,(R u98 (R u82 Z2586 82) 98),Z3938⟩,⟨Z429,Z1407,(R Z2911 u128 128),Z4054⟩,⟨Z726,(R Z1658 u128 128),Z3465,Z726⟩,⟨(R u18 Z972 18),(R u109 Z2102 109),Z3769,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1271,Z2665,Z3964⟩,⟨Z522,Z1439,(R Z2990 u62 62),Z4075⟩,⟨Z786,Z1782,Z3543,Z786⟩,⟨(R u23 Z1027 23),(R (R Z2196 u47 47) u59 59),Z3826,(R u23 Z1027 23)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),(R u82 Z1316 82),Z2699,Z3986⟩,⟨Z551,(R Z1498 u125 125),(R (R Z3122 u123 123) u128 128),Z4121⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),Z3614,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1083 18),Z2235,Z3868,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u23 Z1184 23),Z2488,Z3919⟩,⟨Z402,(R u95 Z1379 95),(R Z2802 u102 102),Z4036⟩,⟨Z630,(R u95 (R Z1600 u87 87) 95),Z3337,Z4155⟩,⟨(R u23 Z924 23),(R u39 Z2016 39),Z3716,(R u23 Z924 23)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1230 u87 87),(R (R Z2616 u55 55) u59 59),(R Z3945 u78 78)⟩,⟨(R u65 Z441 65),Z1423,(R u61 Z2930 61),Z4059⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z3491,(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z985 18),(R (R Z2114 u97 97) u106 106),Z3784,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1282,Z2678,Z3970⟩,⟨Z529,Z1447,(R u126 Z3004 126),(R Z4085 u112 112)⟩,⟨Z791,Z1799,Z3561,Z791⟩,⟨Z1048,(R (R Z2219 u111 111) u123 123),Z3831,Z1048⟩⟩,⟨⟨(R u39 (R u23 Z310 23) 39),(R u82 Z1325 82),(R u61 Z2720 61),Z3996⟩,⟨Z558,Z1508,(R u63 (R u61 Z3139 61) 63),(R Z4135 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1855 39),Z3619,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1094 18),Z2257,Z3875,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨Z88,(R u23 Z1190 23),(R Z2538 u97 97),Z3925⟩,⟨Z406,Z1394,(R (R Z2883 u55 55) u64 64),Z4043⟩,⟨(R u109 Z659 109),(R (R Z1629 u31 31) u64 64),Z3428,Z4160⟩,⟨Z952,Z2031,Z3724,Z952⟩⟩,⟨⟨Z174,Z1236,Z2636,(R Z3954 u78 78)⟩,⟨(R u65 Z449 65),Z1428,Z2947,Z4063⟩,⟨Z777,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106),Z3498,Z777⟩,⟨(R u82 Z1000 82),(R u34 Z2132 34),Z3792,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1293 18),Z2682,Z3975⟩,⟨Z534,(R u61 Z1465 61),(R (R Z3092 u59 59) u64 64),Z4097⟩,⟨Z795,(R u98 Z1826 98),Z3577,Z795⟩,⟨Z1069,Z2223,Z3849,Z1069⟩⟩,⟨⟨(R u23 Z317 23),(R u82 Z1334 82),Z2736,Z4005⟩,⟨Z590,(R u126 Z1530 126),(R u126 (R u110 Z3222 110) 126),(R Z4139 u112 112)⟩,⟨(R u82 Z901 82),(R (R (R Z1901 u97 97) u102 102) u103 103),Z3641,(R u82 Z901 82)⟩,⟨(R u82 Z1109 82),(R (R Z2270 u106 106) u112 112),Z3897,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1222,(R u34 (R u18 Z2560 18) 34),Z3934⟩,⟨(R u1 Z420 1),Z1400,(R (R Z2906 u119 119) u128 128),Z4047⟩,⟨Z677,(R u95 Z1634 95),Z3460,Z677⟩,⟨(R Z965 u87 87),Z2064,Z3762,(R Z965 u87 87)⟩⟩,⟨⟨Z185,Z1260,(R (R Z2645 u119 119) u123 123),(R Z3958 u78 78)⟩,⟨Z512,Z1433,(R (R Z2961 u123 123) u125 125),Z4071⟩,⟨Z781,(R u39 Z1765 39),Z3538,Z781⟩,⟨(R u82 Z1011 82),Z2179,Z3801,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1303 18),Z2693,Z3979⟩,⟨Z543,(R u95 Z1474 95),Z3112,Z4117⟩,⟨Z820,(R u98 Z1836 98),Z3591,Z820⟩,⟨(R Z1075 u87 87),Z2229,Z3861,(R Z1075 u87 87)⟩⟩,⟨⟨Z328,(R (R Z1363 u31 31) u59 59),(R (R Z2750 u119 119) u125 125),Z4009⟩,⟨Z614,(R u126 Z1541 126),Z3318,Z4145⟩,⟨(R u82 Z907 82),(R u34 Z1918 34),Z3670,(R u82 Z907 82)⟩,⟨(R u82 Z1119 82),(R u110 (R u109 Z2309 109) 110),Z3904,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R (R Z2458 u46 46) u47 47) u64 64),Z3915⟩,⟨Z396,Z1370,Z2783,Z4014⟩,⟨Z619,(R u127 (R u95 Z1592 95) 127),Z3328,Z4150⟩,⟨(R u82 (R Z916 u66 66) 82),Z2011,Z3688,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1227,(R u98 (R u82 Z2587 82) 98),(R Z3940 u78 78)⟩,⟨(R u65 Z434 65),Z1412,Z2912,(R Z4056 u112 112)⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),Z3467,Z735⟩,⟨(R u18 Z981 18),(R u109 Z2103 109),Z3771,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1273,Z2670,Z3965⟩,⟨Z524,Z1440,(R u126 Z2992 126),Z4076⟩,⟨Z787,Z1792,Z3553,Z787⟩,⟨(R u23 Z1037 23),Z2211,Z3828,(R u23 Z1037 23)⟩⟩,⟨⟨Z300,(R u82 Z1319 82),Z2700,Z3987⟩,⟨Z554,Z1500,(R Z3123 u128 128),Z4122⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z3616,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1087 18),Z2239,Z3869,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u23 Z1186 23),Z2513,Z3921⟩,⟨Z403,Z1381,Z2859,Z4039⟩,⟨Z632,Z1606,Z3339,Z4156⟩,⟨(R u23 Z935 23),(R u39 Z2019 39),Z3719,(R u23 Z935 23)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1232 u87 87),(R (R Z2619 u55 55) u59 59),(R Z3946 u78 78)⟩,⟨(R u65 Z443 65),Z1424,(R u61 Z2931 61),Z4060⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1723 34),Z3493,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z997 82),(R u34 Z2119 34),Z3787,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1285,Z2679,(R Z3972 u112 112)⟩,⟨Z530,(R u61 Z1454 61),(R Z3015 u106 106),Z4091⟩,⟨Z792,(R u34 Z1810 34),Z3572,Z792⟩,⟨Z1057,(R Z2220 u123 123),Z3832,Z1057⟩⟩,⟨⟨(R u23 Z314 23),(R u82 Z1328 82),(R Z2723 u55 55),(R Z3999 u112 112)⟩,⟨Z559,Z1512,(R (R u61 (R Z3149 u45 45) 61) u62 62),(R Z4136 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1868 39),Z3620,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1103 82),Z2258,Z3881,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u23 Z1191 23),(R Z2539 u97 97),Z3926⟩,⟨(R u1 Z411 1),Z1395,(R (R Z2884 u55 55) u64 64),Z4044⟩,⟨(R u109 Z660 109),(R (R Z1630 u31 31) u64 64),Z3439,Z4162⟩,⟨Z953,Z2056,Z3756,Z953⟩⟩,⟨⟨Z175,Z1239,(R (R Z2641 u119 119) u123 123),(R Z3955 u78 78)⟩,⟨(R u65 Z450 65),Z1429,Z2958,Z4065⟩,⟨Z778,Z1746,Z3517,Z778⟩,⟨(R u82 Z1007 82),(R u34 Z2137 34),Z3794,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1297 18),Z2690,Z3976⟩,⟨Z539,(R u61 Z1466 61),(R (R Z3093 u59 59) u64 64),Z4099⟩,⟨Z796,(R u98 Z1827 98),Z3578,Z796⟩,⟨(R Z1070 u87 87),Z2224,Z3854,(R Z1070 u87 87)⟩⟩,⟨⟨(R u39 Z318 39),Z1341,Z2745,Z4006⟩,⟨Z599,(R u126 Z1533 126),(R u126 (R u110 Z3223 110) 126),Z4141⟩,⟨(R u82 Z902 82),(R u34 Z1906 34),Z3649,(R u82 Z902 82)⟩,⟨(R u82 Z1113 82),(R (R Z2271 u106 106) u112 112),Z3901,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1223,(R u34 (R u18 Z2561 18) 34),Z3935⟩,⟨(R u1 Z421 1),Z1401,(R (R Z2907 u119 119) u128 128),Z4048⟩,⟨(R Z694 u46 46),(R u95 Z1637 95),Z3462,(R Z694 u46 46)⟩,⟨(R Z966 u87 87),Z2068,Z3763,(R Z966 u87 87)⟩⟩,⟨⟨Z187,Z1265,(R (R Z2646 u119 119) u123 123),(R Z3959 u78 78)⟩,⟨Z513,Z1436,(R (R Z2964 u123 123) u125 125),Z4072⟩,⟨Z783,Z1770,Z3539,Z783⟩,⟨(R u82 Z1012 82),(R (R Z2191 u47 47) u59 59),Z3813,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1305 18),Z2695,Z3983⟩,⟨Z545,(R u95 Z1475 95),(R (R Z3118 u123 123) u128 128),Z4118⟩,⟨(R (R Z826 u78 78) u112 112),(R u98 Z1837 98),Z3596,(R (R Z826 u78 78) u112 112)⟩,⟨Z1076,Z2230,Z3863,Z1076⟩⟩,⟨⟨Z331,(R (R Z1364 u31 31) u59 59),(R (R Z2752 u119 119) u125 125),Z4010⟩,⟨Z615,(R Z1547 u78 78),Z3321,Z4146⟩,⟨(R u82 Z909 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3680,(R u82 Z909 82)⟩,⟨Z1126,(R u110 (R u109 Z2311 109) 110),Z3907,Z1126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
