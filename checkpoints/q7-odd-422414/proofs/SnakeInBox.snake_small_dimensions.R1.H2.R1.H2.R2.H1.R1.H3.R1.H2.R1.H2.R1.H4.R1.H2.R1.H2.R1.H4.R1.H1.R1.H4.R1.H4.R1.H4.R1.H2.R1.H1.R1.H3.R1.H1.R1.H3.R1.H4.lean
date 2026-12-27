import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 786467) (lf 155655) (lf 155655)) (lf 8560118009301034123400) (lf 15906480331) (lf 1693419988130267224)) (node (node (lf 97316511015049) (lf 13825409102) (lf 97316511015049) (lf 97316511015049)) (lf 11879702673) (lf 14832803989) (lf 3440943)) (node (lf 32437673631771) (lf 66524279119897) (lf 68725987057749) (lf 3473761)) (node (lf 53328528777241) (lf 696397) (lf 8121032777) (lf 9664503824))) (node (node (node (lf 109962438312073) (lf 126455514972206) (lf 109962438312073) (lf 109962438312073)) (lf 129205167055019) (lf 6510207053) (lf 3227907)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 133603213615283) (lf 118211594469526) (lf 3277113)) (node (lf 120409073901723) (lf 32439015923739) (lf 6510338079) (lf 3539307)) (node (lf 352291) (lf 98531217785703672605851654) (lf 129758144315562) (lf 119856968712216))) (node (node (node (lf 11611119757) (lf 12214796342) (lf 11611119757) (lf 11611119757)) (lf 12685025453) (lf 63227623530515) (lf 3244303)) (node (node (lf 30238650327047) (lf 983141) (lf 30238650327047) (lf 30238650327047)) (lf 12148170901) (lf 119311441764505) (lf 3227973)) (node (lf 6936696433977169445004) (lf 33539064438813) (lf 106994141370980030466244642) (lf 3408249)) (node (lf 56628540153895) (lf 13490512009) (lf 892977) (lf 117658213859356))) (node (node (node (lf 11745239183) (lf 14630469699) (lf 11745239183) (lf 11745239183)) (lf 97318524510375) (lf 5973385299) (lf 3309861)) (node (lf 101715094462613) (lf 11437260579666835849238) (lf 121510733439179) (lf 3277139)) (node (lf 88521357615247) (lf 4228309039) (lf 1612345848116297798) (lf 3441023)) (node (lf 3288670247) (lf 14698520779) (lf 2007157) (lf 117658348077086)))) (node (node (node (node (lf 1543626759) (lf 16241279011) (lf 1543626759) (lf 1543626759)) (lf 58827831877675) (lf 1695823) (lf 68727329366109)) (node (node (lf 792713258540826760) (lf 14362124374) (lf 792713258540826760) (lf 792713258540826760)) (lf 1466419) (lf 48934106587159) (lf 3326257)) (node (lf 32437673615379) (lf 12416639157) (lf 68725718491165) (lf 3162467)) (node (lf 10625756950164750401552) (lf 1876169) (lf 128108407095464) (lf 133050571571216))) (node (node (node (lf 1663117) (lf 11677958190) (lf 1663117) (lf 1663117)) (lf 1417261) (lf 794703) (lf 3326211)) (node (node (lf 116560313385109) (lf 1876064) (lf 116560313385109) (lf 116560313385109)) (lf 133053390684339) (lf 53332287348809) (lf 3391803)) (node (lf 33537319477275) (lf 11584834533905444192282) (lf 6376054863) (lf 3441009)) (node (lf 434221) (lf 127008023109831) (lf 8389501035) (lf 126454038577176))) (node (node (node (lf 112711552966797) (lf 117660227125306) (lf 112711552966797) (lf 112711552966797)) (lf 15906349229) (lf 63228026183699) (lf 3359007)) (node (node (lf 118208171548823) (lf 128658296356966) (lf 118208171548823) (lf 118208171548823)) (lf 12685058197) (lf 119311374647448) (lf 3162439)) (node (lf 8117414155484147122316) (lf 68723570745373) (lf 133056612303075) (lf 3506553)) (node (lf 56628540137479) (lf 1663051) (lf 64329148555347) (lf 15369207836))) (node (node (node (lf 113811198713999) (lf 15704342595) (lf 113811198713999) (lf 113811198713999)) (lf 96768768688294) (lf 7852466261) (lf 3309863)) (node (lf 101715094446217) (lf 101717107859607) (lf 120960977617050) (lf 3408215)) (node (lf 87971601793174) (lf 1548465) (lf 128108608643271) (lf 83572547584016)) (node (lf 7046897705) (lf 15772278987) (lf 68727597867093) (lf 15369224222)))) (node (node (node (node (lf 4764917767) (lf 102266258800686) (lf 4764917767) (lf 4764917767)) (lf 10994736881380184383522) (lf 12322848423038629232654) (lf 1711436585663037500)) (node (node (lf 1543675923) (lf 133055269191766) (lf 1543675923) (lf 1543675923)) (lf 32439284424723) (lf 12617996332616565440534) (lf 3424565)) (node (lf 10671595675) (lf 101717107875993) (lf 121510733389981) (lf 3408231)) (node (lf 88521357598865) (lf 125358554317000) (lf 59930564976683) (lf 86871619387416))) (node (node (node (lf 1400987) (lf 117659958689846) (lf 1400987) (lf 1400987)) (lf 4094042157) (lf 630801) (lf 3514795)) (node (node (lf 17044108140551) (lf 983136) (lf 17044108140551) (lf 17044108140551)) (lf 4094074931) (lf 66526426882073) (lf 3178813)) (node (lf 85837127663781805736280076) (lf 102816351084699) (lf 53332555800609) (lf 3391859)) (node (lf 1876137) (lf 598087) (lf 8389500973) (lf 10201563160))) (node (node (node (lf 25840603766799) (lf 15369453626) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349415) (lf 120410953392339) (lf 3490079)) (node (node (lf 117658348617879) (lf 133056611369066) (lf 117658348617879) (lf 117658348617879)) (lf 1499191) (lf 51133398278219) (lf 3195211)) (node (lf 18144022454287) (lf 12685107373) (lf 893029) (lf 3391869)) (node (lf 127005338443943) (lf 58829979639883) (lf 1666395641519685682) (lf 10469965852))) (node (node (node (lf 113811198828687) (lf 117661569302606) (lf 113811198828687) (lf 113811198828687)) (lf 1450033) (lf 14564368595) (lf 3244331)) (node (lf 6789122479188201341064) (lf 101167352037526) (lf 1810525) (lf 3359067)) (node (lf 1318945) (lf 1450145) (lf 127558852821158) (lf 95667175669776)) (node (lf 11342766217) (lf 630859) (lf 112434676557187076642734132) (lf 10604183582)))) (node (node (node (node (lf 110511187435657) (lf 119858445107246) (lf 110511187435657) (lf 110511187435657)) (lf 12550774955) (lf 113813011087502) (lf 25636356158)) (node (node (lf 3422740499) (lf 14630559834) (lf 3422740499) (lf 3422740499)) (lf 92487031301390908245950482) (lf 118211661586583) (lf 3473719)) (node (lf 14698127515) (lf 1531963) (lf 121510263619740) (lf 3359083)) (node (lf 10805813401) (lf 56630687948871) (lf 1630361895557480490) (lf 102264782405656))) (node (node (node (lf 1207006483456327693) (lf 15369420854) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 11879686315) (lf 1728595) (lf 3260685)) (node (node (lf 47832447000599) (lf 15704342629) (lf 47832447000599) (lf 47832447000599)) (lf 7852236853) (lf 66526963769417) (lf 3350935)) (node (lf 103914654638221) (lf 102816283967642) (lf 1859683) (lf 3178869)) (node (lf 125356406571176) (lf 860233) (lf 130307833233580) (lf 100066027552796))) (node (node (node (lf 43432789794823) (lf 12483231802) (lf 43432789794823) (lf 43432789794823)) (lf 11142112670088899674150) (lf 119861130461395) (lf 3178789)) (node (node (lf 48930482233367) (lf 16241361010) (lf 48930482233367) (lf 48930482233367)) (lf 31339772698647) (lf 12765570287955625001034) (lf 3440975)) (node (lf 86441664369572614550798350) (lf 851282596235411612) (lf 1941733) (lf 3539325)) (node (lf 126455515512999) (lf 120410416455883) (lf 134156727894226) (lf 100066161770526))) (node (node (node (lf 2214731791) (lf 15369617486) (lf 2214731791) (lf 2214731791)) (lf 11215841098488869093392) (lf 14832836821) (lf 3391789)) (node (lf 7969822190145161576584) (lf 66524279136309) (lf 53332555816989) (lf 3318163)) (node (lf 18144022437905) (lf 680003) (lf 8121032807) (lf 113259361976336)) (node (lf 15637815465) (lf 761933) (lf 134705476960436) (lf 12482723875))))) (node (node (node (node (node (lf 1161964990027153414) (lf 1876003) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1400875) (lf 15906611405) (lf 1693419988130267192)) (node (node (lf 97316510998665) (lf 13825441870) (lf 97316510998665) (lf 97316510998665)) (lf 11879686289) (lf 16443416725) (lf 3457327)) (node (lf 50029859676187) (lf 66524279021593) (lf 68725987057741) (lf 3490145)) (node (lf 53328528777233) (lf 11953940565911115726914) (lf 8121032745) (lf 15369109520))) (node (node (node (lf 1171597) (lf 128654538260526) (lf 1171597) (lf 1171597)) (lf 15772016811) (lf 647245) (lf 3260675)) (node (node (lf 1220629) (lf 14630715482) (lf 1220629) (lf 1220629)) (lf 133603213631667) (lf 1777753) (lf 3309881)) (node (lf 14698373275) (lf 11584834534455804051498) (lf 6376087639) (lf 3285391)) (node (lf 417827) (lf 118211393167559) (lf 1062978719843958954) (lf 10201333784))) (node (node (node (lf 13758603405) (lf 12214829110) (lf 13758603405) (lf 13758603405)) (lf 11879686285) (lf 63228026216531) (lf 3490073)) (node (node (lf 47830836371463) (lf 1876088) (lf 47830836371463) (lf 47830836371463)) (lf 16443154611) (lf 119311441666201) (lf 3260741)) (node (lf 8117288054694580748428) (lf 68723570860077) (lf 133606435250403) (lf 3424633)) (node (lf 30239724199943) (lf 15638143177) (lf 860209) (lf 119857237147676))) (node (node (node (lf 13892722831) (lf 786499) (lf 13892722831) (lf 13892722831)) (lf 97318524510351) (lf 6241820755) (lf 3326245)) (node (lf 119307280507029) (lf 11437260579116744491030) (lf 121510733439131) (lf 3293523)) (node (lf 88521357582479) (lf 4228309023) (lf 1612345848116297766) (lf 3473791)) (node (lf 3825541159) (lf 15772262603) (lf 68727597867123) (lf 119857371365406)))) (node (node (node (node (lf 2617368583) (lf 983075) (lf 2617368583) (lf 2617368583)) (lf 58827831894059) (lf 5302214671) (lf 68727329366077)) (node (node (lf 792721505079378060) (lf 15369683030) (lf 792721505079378060) (lf 792721505079378060)) (lf 32439284441139) (lf 12617996333166656897094) (lf 3162419)) (node (lf 50029859659795) (lf 101717107974297) (lf 105180088500219139439820828) (lf 3309923)) (node (lf 88521357631641) (lf 1745101) (lf 1925227) (lf 9664659472))) (node (node (node (lf 1269903) (lf 102266795671606) (lf 1269903) (lf 1269903)) (lf 3288703019) (lf 6510206993) (lf 3350935)) (node (node (lf 116560313417877) (lf 15435874400) (lf 116560313417877) (lf 116560313417877)) (lf 133053390700723) (lf 66526963769431) (lf 3473723)) (node (lf 51129505521691) (lf 103916399648939) (lf 6376054815) (lf 3457393)) (node (lf 10773348927599370633250) (lf 117661570236615) (lf 7315742765) (lf 128653061865496))) (node (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 102157552558725185994768402) (lf 3408159)) (node (node (lf 118209782161559) (lf 133056342933606) (lf 118209782161559) (lf 118209782161559)) (lf 16443220149) (lf 119311374549144) (lf 3211591)) (node (lf 8117414157133615890572) (lf 11658617006051033448476) (lf 1876069) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 50033081294923) (lf 64329148424243) (lf 126454307012636))) (node (node (node (lf 11745353871) (lf 16241279043) (lf 11745353871) (lf 11745353871)) (lf 96768768688270) (lf 7852499029) (lf 3326247)) (node (lf 119307280490633) (lf 100617327796375) (lf 120960977551514) (lf 3424599)) (node (lf 87971601793166) (lf 1548449) (lf 128108608413863) (lf 85771570872336)) (node (lf 89464347826477860678582280) (lf 15772377291) (lf 68727597867061) (lf 126454441230366)))) (node (node (node (node (lf 4765048839) (lf 11677491246) (lf 4765048839) (lf 4765048839)) (lf 102816082665643) (lf 113813078204559) (lf 1711436585662906428)) (node (node (lf 1812111379) (lf 14362280022) (lf 1812111379) (lf 1812111379)) (lf 63225878470707) (lf 119311441748167) (lf 3359031)) (node (lf 102815008792731) (lf 12416622745) (lf 121510666338508) (lf 3424615)) (node (lf 10805829785) (lf 1630279) (lf 1630362445917470794) (lf 10200834072))) (node (node (node (lf 1663131) (lf 119858981978166) (lf 1663131) (lf 1663131)) (lf 7315267629) (lf 794697) (lf 3547567)) (node (node (lf 30238650343447) (lf 1015904) (lf 30238650343447) (lf 30238650343447)) (lf 7852171315) (lf 66526963769429) (lf 3244349)) (node (lf 86322065875085) (lf 103366643826858) (lf 6510321697) (lf 3424627)) (node (lf 1482925) (lf 5973286983) (lf 68726792233005) (lf 86871887822876))) (node (node (node (lf 43432789811215) (lf 126456320278586) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349391) (lf 133605092925651) (lf 3522847)) (node (node (lf 117659959230615) (lf 15704457322) (lf 117659959230615) (lf 117659959230615)) (lf 34638441930803) (lf 51133398278171) (lf 3244363)) (node (lf 18144022421519) (lf 12685107357) (lf 958565) (lf 3416479)) (node (lf 127005875314855) (lf 12175256455500821782594) (lf 1666395090623021106) (lf 10469998620))) (node (node (node (lf 927837191354318991) (lf 119860592590926) (lf 927837191354318991) (lf 927837191354318991)) (lf 3288719405) (lf 14832804051) (lf 3309867)) (node (lf 7969714099905612644488) (lf 100617260679318) (lf 53332555817045) (lf 3391835)) (node (lf 18144022470681) (lf 103366442483872) (lf 127558852591782) (lf 100065222246416)) (node (lf 15637749927) (lf 6241755211) (lf 134706483601589) (lf 10604216350)))) (node (node (node (node (lf 110512261177481) (lf 11677728814) (lf 110512261177481) (lf 110512261177481)) (lf 129205167038635) (lf 13893189774) (lf 3162371)) (node (node (lf 5570224147) (lf 15369715802) (lf 5570224147) (lf 5570224147)) (lf 92487031319405306755432466) (lf 118761685926086) (lf 3506487)) (node (lf 120409073885339) (lf 33539064487979) (lf 6510338139) (lf 3391851)) (node (lf 10805813393) (lf 47834057990151) (lf 129207851638955) (lf 10201096216))) (node (node (node (lf 10537279629) (lf 126456051843126) (lf 10537279629) (lf 10537279629)) (lf 12684992683) (lf 50033618231379) (lf 3293453)) (node (node (lf 30238650327059) (lf 15705350250) (lf 30238650327059) (lf 30238650327059)) (lf 93091568025198314593337364) (lf 53332287234073) (lf 3547567)) (node (lf 103914386137229) (lf 1548349) (lf 63229100089443) (lf 3309941)) (node (lf 1368103) (lf 598025) (lf 130307430383788) (lf 102265050841116))) (node (node (node (lf 43433863667727) (lf 12483264570) (lf 43433863667727) (lf 43433863667727)) (lf 11142112670088899674126) (lf 133055269994707) (lf 3195173)) (node (node (lf 84628054252200188107210772) (lf 1015928) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 30239992635415) (lf 12765570287955625000986) (lf 3457359)) (node (lf 86441664369572614550765582) (lf 4228341815) (lf 2007269) (lf 3359103)) (node (lf 126456052383911) (lf 129206509478091) (lf 134156727894194) (lf 102265185058846))) (node (node (node (lf 3288604689) (lf 126457662455886) (lf 3288604689) (lf 3288604689)) (lf 11879702701) (lf 16443449557) (lf 3457325)) (node (lf 7969822190145161560200) (lf 31339772715033) (lf 68725718605909) (lf 3375457)) (node (lf 53328528793625) (lf 811075) (lf 7047274537) (lf 117657408552976)) (node (lf 12416524425) (lf 893005) (lf 66528306077753) (lf 13825064995))))) (node (node (node (node (node (lf 1006706695) (lf 15435874339) (lf 1006706695) (lf 1006706695)) (lf 32438747504683) (lf 14832738445) (lf 1693419988130136120)) (node (node (lf 6493974569610265067656) (lf 119861129461846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879653521) (lf 1761367) (lf 3506479)) (node (lf 32437539397651) (lf 11511025036863824265240) (lf 68725987057693) (lf 3514795)) (node (lf 53328528744465) (lf 1679561) (lf 128108541542600) (lf 126453501706256))) (node (node (node (lf 1269901) (lf 133052584837166) (lf 1269901) (lf 1269901)) (lf 15772115115) (lf 6510207049) (lf 3285391)) (node (node (lf 99516339658901) (lf 14630748250) (lf 99516339658901) (lf 99516339658901)) (lf 102266796671155) (lf 53332287348821) (lf 3326265)) (node (lf 981886983952629915) (lf 11584834534455804051482) (lf 6376087631) (lf 3375473)) (node (lf 811043) (lf 127007486189767) (lf 129207784521898) (lf 10201374744))) (node (node (node (lf 95118293082253) (lf 12482797626) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 50033618214931) (lf 3522841)) (node (node (lf 47832447049751) (lf 1015909) (lf 47832447049751) (lf 47832447049751)) (lf 12685090997) (lf 119311374647496) (lf 3293509)) (node (lf 8117414157133615939732) (lf 68723570860061) (lf 128658297356515) (lf 3449251)) (node (lf 56628540203047) (lf 14564270217) (lf 202317388120112) (lf 10469769244))) (node (node (node (lf 96217938927759) (lf 1876035) (lf 96217938927759) (lf 96217938927759)) (lf 97318524477583) (lf 7852433491) (lf 3162407)) (node (lf 101715094462601) (lf 101717107957927) (lf 120960977617098) (lf 3342675)) (node (lf 720663361889681550) (lf 4228243487) (lf 1612345848116068390) (lf 3506559)) (node (lf 3825606697) (lf 129207314800843) (lf 66528306159669) (lf 10603986974)))) (node (node (node (node (lf 4764852231) (lf 1015843) (lf 4764852231) (lf 4764852231)) (lf 10994520702001000833058) (lf 5302181903) (lf 68727329235005)) (node (node (lf 792721505079378056) (lf 126458199326806) (lf 792721505079378056) (lf 792721505079378056)) (lf 63225610018867) (lf 12617996333166656897046) (lf 3277107)) (node (lf 50031738740763) (lf 12416639145) (lf 105181121517887267174711324) (lf 3342691)) (node (lf 88521357631633) (lf 1876173) (lf 59930565173323) (lf 9664692240))) (node (node (node (lf 1400975) (lf 12214362166) (lf 1400975) (lf 1400975)) (lf 4094009387) (lf 647185) (lf 3449251)) (node (node (lf 1237015) (lf 15704342624) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 53332287348761) (lf 3506491)) (node (lf 51131384569883) (lf 103916399648923) (lf 6375989279) (lf 3482023)) (node (lf 1417385) (lf 126457663258823) (lf 68726792478765) (lf 133051108442136))) (node (node (node (lf 17043571204103) (lf 12483035194) (lf 17043571204103) (lf 17043571204103)) (lf 8707709976289488486540) (lf 102158438002440724053245970) (lf 3440927)) (node (node (lf 118209782210711) (lf 15436021862) (lf 118209782210711) (lf 118209782210711)) (lf 16443154581) (lf 119311240331416) (lf 3342663)) (node (lf 1302559) (lf 11658900734476825231388) (lf 827491) (lf 3219847)) (node (lf 88859811120682653817520134) (lf 58829174317131) (lf 1666395641519816786) (lf 128653330300956))) (node (node (node (lf 13892837519) (lf 983107) (lf 13892837519) (lf 13892837519)) (lf 96768768655502) (lf 6241820693) (lf 3424553)) (node (lf 119309428007061) (lf 101167352135846) (lf 990912328639266970) (lf 3473751)) (node (lf 87971601760398) (lf 1515697) (lf 127008828350631) (lf 86871082516496)) (node (lf 11879653543) (lf 1053962173398221003) (lf 112434528969722038816768052) (lf 128653464518686)))) (node (node (node (node (lf 9740205143287027277830) (lf 113261375242286) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 11745468587) (lf 13893189830) (lf 1711436585126035516)) (node (node (lf 3422724115) (lf 14362312790) (lf 3422724115) (lf 3422724115)) (lf 63225878437907) (lf 119311441748119) (lf 3408183)) (node (lf 120407194837147) (lf 12416524441) (lf 121510666338460) (lf 3457383)) (node (lf 10805829777) (lf 47834058006599) (lf 1630362445917470762) (lf 95667712540696))) (node (node (node (lf 1663147) (lf 12214599734) (lf 1663147) (lf 1663147)) (lf 7315365933) (lf 598033) (lf 3383707)) (node (node (lf 47830836387863) (lf 15435874405) (lf 47830836387863) (lf 47830836387863)) (lf 4094107701) (lf 53332287332377) (lf 3277117)) (node (lf 103914386186389) (lf 103366643826842) (lf 6510288929) (lf 3473779)) (node (lf 1876141) (lf 7047028807) (lf 130307900154029) (lf 10469269532))) (node (node (node (lf 43433863553039) (lf 128655343566906) (lf 43433863553039) (lf 43433863553039)) (lf 34637770743847) (lf 133605361361107) (lf 3244321)) (node (node (lf 117659959279767) (lf 15704490090) (lf 117659959279767) (lf 117659959279767)) (lf 31339772796967) (lf 52232909905995) (lf 3342667)) (node (lf 17044242358287) (lf 12685058205) (lf 1876195) (lf 3441021)) (node (lf 127005875364007) (lf 12175328513094859710530) (lf 134706483585203) (lf 10603487262))) (node (node (node (lf 1187857) (lf 13825212494) (lf 1187857) (lf 1187857)) (lf 3288719401) (lf 16443416787) (lf 3326251)) (node (lf 7969822190145161576596) (lf 1515577) (lf 53332555817037) (lf 3490139)) (node (lf 18144022470673) (lf 581699) (lf 127008761233574) (lf 102264245534736)) (node (lf 12416589993) (lf 7315497035) (lf 134706416615636) (lf 11677319203)))) (node (node (node (node (lf 110512261243017) (lf 11677769774) (lf 110512261243017) (lf 110512261243017)) (lf 15772000427) (lf 13893157006) (lf 3187075)) (node (node (lf 3422773267) (lf 126458467762266) (lf 3422773267) (lf 3422773267)) (lf 102816619602099) (lf 118761685926038) (lf 3522871)) (node (lf 12550660251) (lf 33539064487963) (lf 6510338135) (lf 3441003)) (node (lf 10805780625) (lf 56630687883271) (lf 129758144512202) (lf 113259898847256))) (node (node (node (lf 11611021453) (lf 128655075131446) (lf 11611021453) (lf 11611021453)) (lf 11611234445) (lf 63227757764691) (lf 3326221)) (node (node (lf 47830836371475) (lf 16241279077) (lf 47830836371475) (lf 47830836371475)) (lf 12416622771) (lf 66526963769369) (lf 3178821)) (node (lf 121506572181645) (lf 33539064504349) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 30239724216359) (lf 14564270279) (lf 893033) (lf 10469531676))) (node (node (node (lf 9961593105863934074886) (lf 13825065027) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11142112670088899641358) (lf 133055538430163) (lf 3227941)) (node (lf 84628054252200188107210760) (lf 11437260579666835947558) (lf 12765570287955624935450) (lf 3490127)) (node (lf 86441664369572064459407374) (lf 4228341807) (lf 1892455) (lf 3383707)) (node (lf 126456052433063) (lf 13893214411) (lf 134156727763122) (lf 10603749406))) (node (node (node (lf 79724190736521) (lf 128656685744206) (lf 79724190736521) (lf 79724190736521)) (lf 97318524526737) (lf 14564368533) (lf 3359023)) (node (lf 1269787) (lf 66524279136297) (lf 68725718605901) (lf 3408225)) (node (lf 53328528793617) (lf 630857) (lf 66527500755017) (lf 119856431841296)) (node (lf 15637881001) (lf 630797) (lf 66528305946681) (lf 14362001443))))) (node (node (node (node (node (lf 2617319431) (lf 15704342563) (lf 2617319431) (lf 2617319431)) (lf 58827026571307) (lf 15906480269) (lf 1693419987324829752)) (node (node (lf 720655664502898824) (lf 14362083414) (lf 720655664502898824) (lf 720655664502898824)) (lf 797232803100295312) (lf 48934106587207) (lf 3522863)) (node (lf 50031738724379) (lf 11511308765289616048152) (lf 68725718556701) (lf 3539297)) (node (lf 10625473221738958618640) (lf 1745097) (lf 1049465172316979368) (lf 128652524994576))) (node (node (node (lf 1400973) (lf 11677925422) (lf 1400973) (lf 1400973)) (lf 1053944579064430763) (lf 647241) (lf 3293443)) (node (node (lf 117108525703317) (lf 827488) (lf 117108525703317) (lf 117108525703317)) (lf 133053122248883) (lf 66526426882133) (lf 3359035)) (node (lf 1286173) (lf 11584834534455803985946) (lf 6376087583) (lf 3408241)) (node (lf 434217) (lf 127008023060679) (lf 1941613) (lf 15369175064))) (node (node (node (lf 112710479126669) (lf 113262180548666) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 63227757748243) (lf 3490077)) (node (node (lf 100615985504407) (lf 1876092) (lf 100615985504407) (lf 100615985504407)) (lf 16443187381) (lf 977398781112287384) (lf 3342661)) (node (lf 8117414157133615939724) (lf 68723570810909) (lf 133056343867619) (lf 3473785)) (node (lf 56628003266567) (lf 15638012041) (lf 1990771) (lf 10469810204))) (node (node (node (lf 113810124972175) (lf 15435874371) (lf 113810124972175) (lf 113810124972175)) (lf 792729753094504590) (lf 6241853525) (lf 3211559)) (node (lf 119307280507017) (lf 101717107957911) (lf 990912328639266970) (lf 3359063)) (node (lf 720663361889681550) (lf 1548473) (lf 1612345298024710182) (lf 3539327)) (node (lf 7046832169) (lf 14698537163) (lf 68727329415221) (lf 10604027934)))) (node (node (node (node (lf 2617434119) (lf 100067235512366) (lf 2617434119) (lf 2617434119)) (lf 10994736874783114616866) (lf 43435743043599) (lf 1711436585663037532)) (node (node (lf 792721505079361672) (lf 128657222615126) (lf 792721505079361672) (lf 792721505079361672)) (lf 63225878454323) (lf 12617996333166656798742) (lf 3309875)) (node (lf 50031738707987) (lf 12416639129) (lf 121510733455517) (lf 3359079)) (node (lf 10805829789) (lf 1876181) (lf 59930565173291) (lf 85772107743256))) (node (node (node (lf 1663119) (lf 113261912113206) (lf 1663119) (lf 1663119)) (lf 7315234859) (lf 794701) (lf 3482023)) (node (node (lf 17044108140563) (lf 16241279072) (lf 17044108140563) (lf 17044108140563)) (lf 3825639475) (lf 66526426882121) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 103916399583387) (lf 6510321753) (lf 3359091)) (node (lf 1482921) (lf 126458200129735) (lf 8389501005) (lf 10201530392))) (node (node (node (lf 25839664226311) (lf 12483076154) (lf 25839664226311) (lf 25839664226311)) (lf 1433647) (lf 102158438020455122562727954) (lf 3473695)) (node (node (lf 100066162573463) (lf 15436054630) (lf 100066162573463) (lf 100066162573463)) (lf 9002857885867424759956) (lf 1794139) (lf 3162443)) (node (lf 18144022454295) (lf 12685107381) (lf 860261) (lf 3375485)) (node (lf 100617059377319) (lf 58829979623499) (lf 1666395641519816754) (lf 133051376877596))) (node (node (node (lf 13892968591) (lf 1015875) (lf 13892968591) (lf 13892968591)) (lf 96218677297294) (lf 7852433429) (lf 3162411)) (node (lf 119309428007049) (lf 101167352135830) (lf 120410617757850) (lf 3490135)) (node (lf 87421510402190) (lf 1515681) (lf 127558852821190) (lf 9663963152)) (node (lf 12416524455) (lf 1679437) (lf 112434676543674628493180980) (lf 133051511095326)))) (node (node (node (node (lf 92919001391241) (lf 117659421818926) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 113813011087502) (lf 778303)) (node (node (lf 1812127763) (lf 14630518874) (lf 1812127763) (lf 1812127763)) (lf 92484965266054652776169490) (lf 119311441649815) (lf 3424567)) (node (lf 12550643867) (lf 833265998702641304) (lf 121510666272924) (lf 3539303)) (node (lf 88521223381137) (lf 56630687899719) (lf 1630362445917274154) (lf 100065759117336))) (node (node (node (lf 909820593553129612) (lf 12214640694) (lf 909820593553129612) (lf 909820593553129612)) (lf 90673421238059478307651596) (lf 794641) (lf 3211529)) (node (node (lf 47830433718279) (lf 15436914790) (lf 47830433718279) (lf 47830433718279)) (lf 7852204085) (lf 66526426865689) (lf 3309885)) (node (lf 103914386186381) (lf 103366643761306) (lf 12986944728738600517664) (lf 3506547)) (node (lf 1876149) (lf 729161) (lf 130307833233612) (lf 95667980976156))) (node (node (node (lf 25840603750407) (lf 133053390143546) (lf 25840603750407) (lf 25840603750407)) (lf 25841409253391) (lf 133605361377491) (lf 3277089)) (node (node (lf 1253401) (lf 16241328242) (lf 1253401) (lf 1253401)) (lf 31339772796951) (lf 50033349713947) (lf 3408207)) (node (lf 86441664369572614550798358) (lf 12684992669) (lf 1908965) (lf 3506557)) (node (lf 100067236446375) (lf 12175328519691929477186) (lf 133605898215603) (lf 95668115193886))) (node (node (node (lf 1140973581) (lf 13825253454) (lf 1140973581) (lf 1140973581)) (lf 3288719377) (lf 14295916693) (lf 3375405)) (node (lf 7969822186296669536392) (lf 31339772813337) (lf 68725987057755) (lf 3244381)) (node (lf 53328528793629) (lf 614467) (lf 1908841) (lf 9664225296)) (node (lf 11879653513) (lf 5167996941) (lf 134706416615604) (lf 12214255651)))) (node (node (node (node (lf 109962438246537) (lf 15369355310) (lf 109962438246537) (lf 109962438246537)) (lf 12550791339) (lf 113813011087502) (lf 3195139)) (node (node (lf 5570256915) (lf 128657491050586) (lf 5570256915) (lf 5570256915)) (lf 133602945179827) (lf 118761685827734) (lf 3211577)) (node (lf 14698143899) (lf 33539064422427) (lf 6510338127) (lf 3457387)) (node (lf 319523) (lf 98530627489893313900199942) (lf 129758144512170) (lf 117657945423896))) (node (node (node (lf 13758505101) (lf 133053121708086) (lf 13758505101) (lf 13758505101)) (lf 15906218155) (lf 63228026200147) (lf 3211535)) (node (node (lf 47832446984211) (lf 16242221170) (lf 47832446984211) (lf 47832446984211)) (lf 12685058227) (lf 66526426767385) (lf 3195205)) (node (lf 121508719730837) (lf 68723570860085) (lf 106994141352965631956762658) (lf 3375481)) (node (lf 56628003282983) (lf 15638012103) (lf 7315726385) (lf 113260167282716))) (node (node (node (lf 10671497359) (lf 14362001475) (lf 10671497359) (lf 10671497359)) (lf 11142112669538808283150) (lf 1744981) (lf 3260709)) (node (lf 84122774184073) (lf 11437260579666835947542) (lf 12765570287405265141786) (lf 3162451)) (node (lf 88521357615255) (lf 4228341791) (lf 57731273482311) (lf 3408255)) (node (lf 1384489) (lf 129207314784459) (lf 133605831098546) (lf 113260301500446))) (node (node (node (lf 97316511015053) (lf 133054732320846) (lf 97316511015053) (lf 97316511015053)) (lf 11879702697) (lf 16443482325) (lf 3408175)) (node (lf 17044376608787) (lf 66524279136281) (lf 68725718605853) (lf 3440993)) (node (lf 18143888220177) (lf 696393) (lf 66527500754985) (lf 9664462864)) (node (lf 15637749897) (lf 14832738507) (lf 66527500640313) (lf 14630469667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x206a46ec4570935 0x220246fc77f04ee 0x238e45888e18852 0x23961ba837b0ac1) (w 0x175617785d50939 0x239e0cf81a50ac5 0x1c3a474c05104b5 0x1d74324470f8eba)) (q (w 0x23ae3a286808c93 0x22c2476c02d0835 0x1ea2477c8ab0af2 0x23c646688ab097a) (w 0x1d0a479c0fd0669 0x1d1439448f58e8a 0x43442648f78e86 0x23ee2a1856e91f3))) (q (q (w 0x19f247ec4c30721 0x1d1437f467d8eba 0x18023a1c74311ff 0x43442949018af2) (w 0x192437d4903913a 0x1862483c15b120b 0x194431889098eca 0x1862486c15b1217)) (q (w 0x1cfc487c6350eb6 0x244e3ae873e9223 0x1d6a48ac04b0835 0x1d6e30c86fb0eba) (w 0x1a9a48bc70f0e7d 0x10dc3c246a78eba 0x246e21b876c9233 0x6ac36286f90cc1)))) (q (q (q (w 0x2444302491d8706 0x24863178714923f 0x244448049238ace 0x244e4898692924b) (w 0x180a493c3e509c9 0xe4c20a49119222 0x24ae1d484149253 0x1392496c1f30b11)) (q (w 0xbc20e492f88ae 0x24ce1ee83909263 0x13ac49ac02b0835 0x106a49cc3e7126f) (w 0x18cc329493b87b6 0x24f6110826e8ca7 0x1e2a49fc1c504b1 0x250e4588941886e))) (q (q (w 0x1c924a2c2a305dd 0xa8c19949478cfa 0x1a0c396864e9293 0x25361c9841c9297) (w 0x2b4177494f8096 0x146c28e888492a3 0x221c291889692a7 0x4340ac495392a6)) (q (w 0x146c29087e292ab 0x225c29387e492af 0x82c12d495792ae 0x1a2e3a5868a92b3) (w 0xa660d582990cb2 0x17624adc0cd02dd 0x2576229849d08f6 0x15ae1df856b0b0d))))) (q (q (q (q (w 0x18422c3c2c70bf1 0x17124afc5eb067e 0x17124b0c2750b06 0x16a42bc860711ee) (w 0x5ec059815a91ef 0xaf4152496386c6 0x259e1b7816c92cb 0x1f0c3df83e50f99)) (q (w 0x1bdc39e86c092d3 0x15c2285c50b0706 0x1d4c37e496b83aa 0x3240b6496d8ea2) (w 0x205c064816892df 0x32441849718fae 0x5aa4b9c169018e 0x1c4417497580e2))) (q (q (w 0x18d43a74977901e 0x25ee382870292f3 0x1b7236dc72d0db5 0x18b434b46dd8e0a) (w 0x25fe1ad87da92fb 0x1bec378c75d0de1 0x260e31886ac9303 0x192c4c2c7530d51)) (q (w 0x260e4c186f4930f 0x262608b81191095 0x18624c5c6f10e9d 0x130447e47618ec2) (w 0x2636036887291fb 0x21d24c7c62f0d05 0x1b4438499180da 0x221a4c9c9910a3a)))) (q (q (q (w 0x264c4cac51f0a52 0x64c0b581690192 0x19f633e874e9327 0x265e43a80711035) (w 0x26663ef852b10e1 0x266429685290fc1 0x266e48982e09333 0x1a6a4cec2890649)) (q (w 0x1d14375499f8c62 0x1b9a4d1c64d1343 0x25f432646e78eba 0x19444cf82e2934b) (w 0x26a63968762934f 0x974341c6190d06 0x1a1e31986869357 0x21024d6c21504d5))) (q (q (w 0x26be41a88310956 0x26c624786e70df5 0x19424d9c7530ea1 0x1d3432d46318c62) (w 0x5aa328c1ab0d3e 0x9ec0dc49b580da 0x26e64638829136f 0x197c14d86250d19)) (q (w 0x26e413f88288c4b 0x26e644581b88d1b 0x6e24ddc6bd0705 0x18ac33149bd918e) (w 0x1bc137462b8356 0x26fe1f384ea8cc7 0x1f924e0c06b02d5 0x176a4e1c52b0a3a)))))) (q (q (q (q (q (w 0x107a4e2c5550ab6 0xcca4e3c4ef0932 0x5ba4e4c3350062 0x16824e5c11d00d6) (w 0x1c40b749cd8442 0xc944c28694939f 0x150c2cf49d185c6 0x27563a986f293a7)) (q (w 0xea420e49d78dd2 0x276e1d1841c93b3 0x123c2b289210dd9 0x277e037841c93bb) (w 0x2aa475c8eb0d2d 0x4fe1648481027e 0xb2620e802f0829 0x27863eb835f1021))) (q (q (w 0x27841b2835d0fb5 0x278e1ee841a93c3 0x9ba4f2c3e709c9 0x110c44e49e783aa) (w 0x15924f5c8cb13d3 0x14843f049ed8af2 0x1faa4f7c9c3110e 0x1fb24f8c8ab0a42)) (q (w 0x27d63f789f38a76 0x22bc4fbc53b1159 0x2aa4fcc9f50a42 0x148445449fb8582) (w 0x40c44b49fd8fd2 0x156c2ec49ff8f8a 0x87c1354a018aaa 0x252c0ad4a0380de)))) (q (q (q (w 0x1d92502c36504ba 0xa7419947658e0a 0x18bc3954a07869e 0xcc2d085488e57) (w 0x205c25588269413 0x22cc27f88969417 0x9242d04a0d8f8a 0x1d7438c4a0f8476)) (q (w 0xd1410583269423 0x6b40d983169427 0x251e4a385c4942b 0x212399c7450e65) (w 0x1cba50bc027005a 0x10dc3be475d8eba 0x20cc0e2889c9433 0x28763ae87249437))) (q (q (w 0x287e39887530d29 0x181a397c9790e5d 0xb1419a49798e7e 0x26cc3a042c5857a) (w 0x288e475825e9443 0x289643a8525112d 0x1964513c74b0c35 0x81c514c1ab0006)) (q (w 0x1f6c0338774840f 0x12f43024a2b908e 0x28be2f187f0945b 0x1cfa398c7530e61) (w 0xb7a518c5cf0eba 0x287e30b85cf143e 0x1e8a519c20b04bd 0x264e458899305fe))))) (q (q (q (q (w 0x2aa51ac33b0c21 0xf1400f4a3788fa 0x28be51787f29473 0x186e30e861b0005) (w 0x5aa30ec3e70835 0x1c642ca4a3b831e 0x178c2e847198c6a 0x19fe3a9867e947b)) (q (w 0x28fe42c820b104d 0x2906457851f10fd 0x290e41a851f105d 0x2916458851f1101) (w 0x291e441851f1165 0x289428d851f10e5 0x18ce31986ae944b 0x28b2357c3e50b39))) (q (q (w 0x2b40b74a2d85fe 0x292e0e285669493 0x1d3a2a3c5550a8d 0x14143074a4d8d4e) (w 0x29463178698949f 0xa2414983391099 0x295601985a494a7 0x64c3d14a578062)) (q (w 0x107a52cc8b105fe 0xf9420d4a5b87ca 0x169252fc87514bb 0x21c2530c02d005e) (w 0x1de2531c8750a3a 0x15e43034a65886e 0x147c29087de94cf 0x21d429687e494d3)))) (q (q (q (w 0x255c1f28a6994d2 0x6ec101826e94d7 0x29be110826a94db 0x1dea538c04b04b5) (w 0x14843ec4a73886e 0xa4c2e94a75906a 0xc4016816a94ef 0x29ee532887494f3)) (q (w 0x26545314a7d832a 0x1b7c3a5865894c7 0x14843eb4a7f8356 0x14843f64a819036) (w 0x1cb438f4a83915a 0x9aa355c6ab0e3f 0x9aa120c23b0482 0x294438a4a8583da))) (q (q (w 0x2a1e149832494a3 0x1aae2cb86ab064d 0x1e7a544c7530e35 0xc8a545c2ff0326) (w 0x19fc38d4a8d8c66 0x1c6e0368a428cff 0x10244c8851b1319 0x146c44e498d944a)) (q (w 0x1d2c36f4a8f9156 0x1d2c36746df8d7a 0xe0c1e986bd0d9f 0x2a4e2f188829523) (w 0x13ba54ac5a90c29 0x1d143894a9788ae 0x251e4a3825c8e27 0x2a660ec81ef05dd))))))) (q (q (q (q (q (q (w 0x5aa54dc3a9083d 0xe4254ec26b0062 0x1c420d4a9f88f2 0x2a8e1de849c9543) (w 0x9642b1858f0b89 0x11ec1e283908b1f 0x23ae4758258954b 0x1b5a553c28905e5)) (q (w 0xb8236bc6a90ea6 0x163a554c56514a2 0x18bc39286810e2a 0x1a5c34c86350c5a) (w 0xbfc2bc82e10d26 0x9ba2c7c1c50c2e 0x1c7c2cb462d8446 0x18d6038841e8c5f))) (q (q (w 0x21a340ca9905e5 0x17c04582850042 0xc51386bc8d27 0xa4451446978706) (w 0xb2c2fc4a278516 0x1041ab81409533 0x2ab602f816a9557 0xcda557c2a30671)) (q (w 0x23ac1714ab186a2 0x1512475c1c50c2e 0x6c1c845458aaa 0x147c456401b8362) (w 0xe2c28b4ab390fa 0x115c24e45158a2a 0x2ad623f85d88a2f 0x105255bc45509d2)))) (q (q (q (w 0x2a8c2504ab987ca 0x189631281aa9547 0x14da55dc28104d5 0xffc2744abd920a) (w 0x2d40ab4abf89de 0x15b42a34ac18a56 0x2b163a9864a9587 0x14da563c5e3123d)) (q (w 0x27543af4ac98eb6 0x2b3630c84d91597 0x1a5a567c51b09ee 0x261c1934ad18796) (w 0x1392569c1011582 0x56a56ac4e90066 0x164a56bc2df134a 0xf040104ad98b52))) (q (q (w 0x55a0fdc1fb15b7 0x1bca56ec10d06be 0x137456e86f3958a 0x10ec34b4ac5821a) (w 0x40c26e4adf888a 0xb2c1994ae187a2 0x4040ab4ae38586 0x840474ae586be)) (q (w 0x2ba61d484a095cf 0x9ba575c4f709b9 0xcc49a4a85950a 0x136c4c08536926b) (w 0x18a435c86d495db 0x5b2577c00307aa 0x2bce0338af18322 0x176a57ac4370ee1))))) (q (q (q (q (w 0x44c0b54af78546 0x5aa57cc067031a 0x3245794afb822a 0x267e4cf86ee95e7) (w 0x2bf616382bd0bb9 0x14da4d2c9a505bd 0x1062375c6eb11fe 0x89455744198096)) (q (w 0x2bfe25e853691ff 0x59602f819502c9 0x1d9630c87650ddd 0x242c56e4b01891e) (w 0x2c163af86189607 0x2b22583c5051591 0x1d4c3af4b0989ee 0x1d7e30c87518ea2))) (q (q (w 0x1b1c1c14b0b8c1e 0x2c363a786108d8f 0x106a587c363101d 0x26a438a4b1180da) (w 0x1b40b747158c32 0x1d8e3b186189353 0x1052589c0630835 0x10a440d4b15875e)) (q (w 0x1bbe38286ee962f 0x2c0606283631601 0x2c6630c87510c29 0x186419486330ecd) (w 0xc9452686149637 0xfa440a4b1d868a 0x282c40d4b1f8852 0x2c8e21488149643)))) (q (q (q (w 0x1a72592c1690fad 0xb7c3b3869d8d76 0x2e417f8b278c32 0x18643a886109653) (w 0x1c143ab86148ea3 0xc92381c5370e06 0x1a741714b2b868a 0x2cbe1d6849a965b)) (q (w 0x17642ef82c30bf1 0x106c0318af49663 0x7641764b239646 0xbb40d781d89667) (w 0x2cde2a18b30966b 0x206c58f8b231035 0x2ce60628156963f 0xe0c384874b0d79))) (q (q (w 0x2cee2bc85608d7b 0x2cf637f89a10919 0xe0a59fc30d05d9 0xeac2b746c18d82) (w 0x15bc49685749683 0x1aa43a98b04925b 0x168a5a1c3270d53 0x4341944b4587c6)) (q (w 0xf6e1ed8b14968f 0xe0a58ac10d09b9 0xf7c27246c58d8a 0x2d2e29c85d89693) (w 0x1bd236fc6df0705 0x48c27746f58e0a 0x2d3e06282de969b 0x20425a8c9251041)))))) (q (q (q (q (q (w 0xd42ce4b5386b6 0x1aa41924b558b3e 0x2c3e58787d68d53 0x2b2e30c8acb09b5) (w 0x107a5abc3530669 0xea424d4b598b36 0x167401a89d296b7 0x6ec2b14b5d8a86)) (q (w 0x2d86015816c96bf 0x14c0ac4b6382d2 0x17d62ad85f496cb 0x17da2b5c5570ad5) (w 0x156c2c345f78ab6 0x17e62ad85f88b0f 0x16222c2c5570b09 0x15642dd45898aae))) (q (q (w 0x16de2ac85b68b77 0x255a2dcc5590b71 0x156c552498d931a 0x2a6623f8a98954b) (w 0x17ba107c1a1041d 0xddc1eb45ef8aa6 0xf561bb83d487af 0x8421e9c37707a5)) (q (w 0x154c2f842118342 0x17b62a985ec8be3 0xa5a14dc1a30535 0xde422742978346) (w 0x112e1bc844a889f 0x832226c3790899 0x67c0e6420d8342 0x72e0cf81ca839b)))) (q (q (q (w 0xe7a1d0c3750741 0x69429f439f86ea 0x14f60d2853c8a7f 0x258a2a0c1a50a81) (w 0x1c6c53a49638a42 0x2b762938adc8e37 0x2baa5b3c06b0c59 0x2a2c4494aeb8a36)) (q (w 0x2ce61b18b389517 0x2bba14cc1a30531 0xd6c4e84aef86ee 0x81e0d0820693a3) (w 0x2b4256bc36315ad 0xd7c5694ad186ee 0x2c2628d8b0895a7 0x2bb256fc37915bd))) (q (q (w 0x189c0014aed8a36 0x18a631480028c4f 0xa30fc61f0005 0x188c00146218c42) (w 0x188e32c81aa8007 0x6aa32cc65b0355 0x197c0d5465b8cba 0x6ae33081aa8cbb)) (q (w 0x8da0f5c66d03d5 0x19e411b465f8cf6 0x8de33b82368cc3 0xe0a15dc6910575) (w 0x1b0c1c1466d8d7e 0x18663b386188707 0x7aa330c7530cc1 0x1d1415d41eb8e8a))))) (q (q (q (q (w 0x197e396865e8577 0x191a321c7050c85 0x1aec32246478e0a 0x19de3a587088c8b) (w 0x199233cc74b0d91 0x1d2c33746658e96 0x19ee3a686d08cdf 0x196230fc74d0c3d)) (q (w 0x1d3433646598e9a 0x188639e86208cdb 0x1b0232dc73d0cb5 0x1c8c31c46918e7a) (w 0xe39180028c73 0xe0a32ec7230cb9 0x1be431d43838e46 0x1aee37c86e28c77))) (q (q (w 0x1b12313c6f90c4d 0x1ae431e46bf8df2 0x19ae35c866a8c7b 0x1a2233ac6b90ce9) (w 0x1ae435246898d72 0x18a635c86288d4b 0x14f229fc37b0a7d 0xdec2a0453d86f6)) (q (w 0x14fe2a6853e8a83 0x150229ec54d0a79 0x15542a445418a9a 0x15ae0f9856a8a93) (w 0x2ce235cc55b1531 0xd7450946c18a56 0x1b162938ac48d87 0x2b4a364c0311411)))) (q (q (q (w 0x14ac58046d182e6 0x1be60838b2a8dc7 0x2472382c3b71239 0x1a3a384c57d0afe) (w 0x40c36047238c4e 0x1cf62398ab48e5b 0x1d162ed84750bbd 0x1d8a3a5c1590fad)) (q (w 0x208c56c874d8e3e 0x30c05e86288ea7 0x106a504c15b0ecf 0x262c26e4a138792) (w 0xd1427f81070c2a 0xe6c1ca86969533 0x2ad627f8ae08737 0x2bda562c4391695))) (q (q (w 0x18a43724ad38bc2 0x2cae21c85dc9603 0x59a59cc1bb0ae5 0x16a458c4b4b815a) (w 0x10e42744b199046 0x55a5b4c48d01fa 0x184a5b5c9090c62 0x26cc3884b6d9366)) (q (w 0x262e4c584da96df 0x2dc626d89d70919 0xd14083898b0c25 0x1be42e584da9317) (w 0x8fc2dd4b738c26 0x16745bbc5a516eb 0x2546144895096f3 0x123a5bdc3e509d5)))))))) (q (q (q (q (q (q (q (w 0x16a43a84b7d929e 0x262e27f898a8ea3 0x2dfe2d885af1239 0x2e0631486cd0741) (w 0x12725bcc3e516f1 0x41c5b94b838872 0x13fc26d4b7389fe 0xa2419a4b858206)) (q (w 0x207c0dc4b8781fa 0x1b7e36f844c9713 0x15c2566c3d11599 0x12725c5c5770376) (w 0x16a43074b8d8192 0x2e4622e849a971f 0x136a5c9c5390b9d 0x2e345cac0fd0872))) (q (q (w 0x173a4b8c7d712e2 0x17a43074b8d8a7a 0x2e662a1859c972f 0x180430382b70bdd) (w 0x2e6e1d385728bdf 0x4645cec3eb09d5 0x2e861448b92973f 0x5ac5d1c02f09d5)) (q (w 0x1a4437b850c974b 0x1734050844a8a1b 0xd540dc46918b9e 0x2e9e1c9849e8def) (w 0x184c4b6c96d0a6d 0x2e3e2f18b8e9753 0x2e725d5c119152d 0x5c1004b9d8246)))) (q (q (q (w 0x2ebe4fd80f6975b 0x15c25d8c5e10bb5 0x14da5d9c575077e 0x161c59a4b3d967a) (w 0xb2c2fc4b358bf2 0x2ede15f82a6976b 0xcda5dcc339066e 0x2ef61128bbb822e)) (q (w 0x26725dfc75f0c25 0x2f0627485dd01fa 0x122a5e1c0c315a1 0x86c19b4bc58732) (w 0xe9c5c84bc786a2 0x2b45c14b91870e 0xa2421c85d09707 0x2f2e15182ec9793))) (q (q (w 0x3ea5d8c5391761 0x143c1c840ab8156 0x100c5ba4bcd8a22 0x2e925bac59d0b4a) (w 0x5aa5d2c115031a 0x75c2b84bcf8096 0xbc415e82a897a3 0x116c2724bd385e6)) (q (w 0x188c337820c97ab 0x1d8439985cc97af 0x2f6e00b80f897b3 0x260629b898109b9) (w 0x1d945e2c4431789 0xa8c10d83328ecb 0x2f7e059815697bb 0x15025f0c6bd0a7d))))) (q (q (q (q (w 0x11642ec46bd8d7a 0x2f961518b3297c7 0x188a5f3c15509b5 0x2fae2a08be98cee) (w 0x2dca494c3c91251 0x6340b54b73868a 0x24a426c4bed80ce 0x24a637386f10916)) (q (w 0x2de45ba838b17a9 0x53c07e8b2497ab 0x1bd424684db015a 0x15ba592c1710dde) (w 0x19c0b54bef8752 0x2fce238892697e3 0x2c964848b251591 0xdf41d04bf58886))) (q (q (w 0x25c3148aef0d9a 0x122c26c84db0022 0x47c3a5437d891a 0x122c21c84ef01fa) (w 0x105420d83930096 0xe4c29d85608d9b 0x26ec36783d48e97 0x2fe61f3841497ef)) (q (w 0x11d623f8475124d 0x24c61d489311255 0x13aa5eac3e517a9 0xa342e74bfb979a) (w 0xfa4495428d8bce 0x122c00883a08bcf 0x110c1be4bfd891a 0x2c5c498881486fb)))) (q (q (q (w 0x23b647685a497ff 0x11e45f94c0187d2 0xe961d2841497e7 0x2052601c3e51255) (w 0x151c602cb171802 0xf9449b4c0797fe 0x20641f28b229813 0x2c5c40a882517ea)) (q (w 0x206c6038a0b102e 0x2fd61f3892a9647 0x24b2603c5e30c25 0x2e3c4144c0b8786) (w 0x3036411890f0e9e 0x209a3a1c7430a6d 0x2c8e4128b23181a 0x158a606c66d0d95))) (q (q (w 0x56a607c57f0382 0x110c4944c11818a 0x304e15782989253 0x1362509c0631425) (w 0x17b260acad9158a 0x107260bc6bf0e76 0x341d04c198096 0x30761ff8a9e9837)) (q (w 0x19c24780c30fad 0x105420d86290726 0x1dc43638c150792 0x10dc21784330bc2) (w 0x1bbc37a8a890c1e 0x2c1421d84450e9e 0x16a4592890f1212 0x204c40e8b1f1046)))))) (q (q (q (q (q (w 0x2c5c40a88290fea 0xf4c3a94b25902e 0x26ec33b86cf0a7e 0x183c21784330bd2) (w 0x208c2d4890f0e9e 0x15745ff8b25163e 0x171c58b8813103a 0x206c59188271052)) (q (w 0x8c40f28278964b 0x208c58c85a90b8a 0x10cc3638b1f0d12 0x1cfc3038437085e) (w 0x2d4448785e90e4a 0x20842bc8813103a 0x2c9440d88271052 0x1a262bb857284f3))) (q (q (w 0x2c9648486f509b9 0x2d4615c8469182d 0x18c5ffc3e90835 0x18545a8860e982b) (w 0x20544988a0a96a3 0x56c4b84c17962e 0x2374008800d1032 0x6742b28393073e)) (q (w 0x19b40d586cb03c2 0x8c42f587710d7e 0x183c29a8437085e 0x18c437a87130b8a) (w 0x1d8458c87250e9e 0x208c2d4890f1212 0x204c40e8829163e 0x12cc25584b90fea)))) (q (q (q (w 0x128c50584bd0f2a 0x305c4108579162e 0x209c40d8b2304f2 0x9e61c283da8023) (w 0x107c1edc03302d5 0x282e1d182c892e3 0x5aa58cc2bf0549 0xf2420f4b23926a)) (q (w 0x307e35f873a982f 0x14ec3a984331521 0x208c58b8813103a 0x123c60d890c8ea7) (w 0x19e43b387611342 0x14bc21986c71376 0x30223b3c5030a02 0x4427b881909e2))) (q (q (w 0x2a4658b88151036 0x2a443a989311041 0x140c2808b17102a 0x209440d801109ee) (w 0x20743b34a919052 0x206c00887f51026 0x205c6048753162e 0x13c458b88151522)) (q (w 0x13dc40c85030a02 0x20a4412881b0022 0xe4403689da8ea7 0xf64274881f08a2) (w 0x1d4c3eb811509d6 0x205427885050f6e 0x20a427b8819162e 0x12321ecc81b0022))))) (q (q (q (q (w 0x1bbc033818d1696 0x205421b89090ee2 0x205c40c8115162e 0x454274843907b2) (w 0x1d4c3eb881909e2 0x4427b85050f6e 0x44297881b1052 0x115c4f243d99036)) (q (w 0xf6458b881509e2 0x4441484f71032 0xf9c36643d99036 0x205c48486310dde) (w 0x206458b881507b2 0x4440d882909ee 0xf66008881b0a5e 0x15ba366c47108b9))) (q (q (w 0x14cc1ec47539816 0x1232008c81b0022 0x110c24543d98886 0x2a461aa81408ecf) (w 0xbb258bc3a30935 0x66c3db4b4b8512 0x1c0e28287029817 0x2bd25d4c5051751)) (q (w 0xb4c14b4c1b8336 0x14f42e685cf0882 0x18ac311870d0d16 0x14e42b142d396fe) (w 0x3086033816c8883 0x308e1e181f90b11 0x46c2748bc90669 0x17ac2f48b7e9793)))) (q (q (q (w 0x160c2c082d2984b 0x24041a48347068a 0x2e3c30786050c02 0x1bec3ae85e30c26) (w 0x1bfc47a86fd1366 0x19dc1578b8c85a7 0x16042d489bb16fe 0x240430885010a06)) (q (w 0x178c30986050c02 0x1bf44d986fb0eba 0x181a5c6c6ff11ea 0x1b1a613c5830606) (w 0x136a614c62b085e 0x306c3db4c2b820e 0x30b62a1892c9837 0x30be2fc81b30b75))) (q (q (w 0x1dca618c4f11591 0x271c0b74c33886e 0x20cc418811f07ce 0x1c6c521851b0a3a) (w 0x271e214882e8e37 0x169c2d485a11079 0x30de2148834986b 0x30ca61cc42b0ee5)) (q (w 0x20d461b882f00ce 0x25dc0328c389877 0xad40d54977901e 0x30f611083389873) (w 0x203a61fc4bd1611 0x3106415835d1576 0x210c1a28c350c29 0xcc38d84f90ebe))))))) (q (q (q (q (q (q (w 0x47c41981110f72 0x4740188c411056 0x150c2d2471b9876 0x1c6e38d8834986b) (w 0x1dca620c28104d9 0xd1430a471b8e36 0x16042c18b7e9887 0x20d421b871a988b)) (q (w 0x311e61988348e37 0x30ec38d816b032a 0x30ee25e8ac88e37 0x18a2624c06f0835) (w 0xadc3094c4b8212 0x313e0858626989b 0x314619b82bf0671 0xcda629c8390371))) (q (q (w 0x1a46194c558236 0x11c42ec4c57905e 0x316e2a18c5988f6 0x9ba62ec06f083d) (w 0x2b0a62fca8503b6 0x1c420e4c618b8e 0x3196150833298c7 0x132626483870995)) (q (w 0x2b6a265cc1f0bdd 0x307e043808b03ee 0x319e1ab835518a5 0x245e30389170ac9) (w 0x23c0ff83c715cd 0x2e642a18b7698d3 0x2b165628ad896ef 0x314a635c1d104d1)))) (q (q (q (w 0x1b0a636c351069e 0xc546294c6f820e 0x149c0ac4c718626 0xac2774c738206) (w 0x104c4f789570932 0xd9c19b4c7594d2 0xbc417982bd0552 0x2a5c54081c514ea)) (q (w 0x255c016802b00de 0xea44f884130376 0x104e63a89ef14d2 0x2a5253ac1830f65) (w 0x31d61a286c3149a 0x97263bcb1314d1 0x266c5334c798376 0x31ee38985629337))) (q (q (w 0x255c53483e718ed 0x31f649a84e698ef 0x1f9263fc2930b9d 0x31e2640c76d086e) (w 0x31dc6404c798d0e 0x151c6008a6898ef 0x320e4ab89ef08ae 0x255a642c65b0da5)) (q (w 0x321e53489ef17ea 0x32264ab8bf914d1 0x29a4645c935157d 0x169c58e4c8d92ae) (w 0xc409185a1109a 0x177407e87c50512 0x2a5c45984f10a1e 0x185c535892708ea))))) (q (q (q (q (w 0xe8c646839112ae 0x27f44f78a691912 0x279223acc770a42 0x11d42a289e58e7a) (w 0x255c4fe8c8d0722 0x29a464483a3190e 0xd143e2447593de 0x2c76278850f0c26)) (q (w 0x404273850f0f89 0x15fc53f4c8d81fa 0x15843488209051e 0x1c3c3ae8327064a) (w 0x1d643a783450c66 0x185c2878b1d0f8a 0x229c4ab84cf1386 0x117c63b85211002))) (q (q (w 0x32344588c7d0bc6 0xf9c4598b4d109a 0x27c44ab8a8313f2 0x29a46448393190e) (w 0x31dc2908475115e 0x169401884ee8aff 0x151c4ab857f14d6 0xe4223acc8708ea)) (q (w 0x32241d184751916 0x29a44ab89fd13de 0x255c49b8a6888eb 0x15fe4ab8a6907ce) (w 0x972348c06314d1 0x2a0438b868711be 0x1a44209806f0ace 0x105420d83930096)))) (q (q (q (w 0x24ac4f88c8313f2 0x31dc2908a690c2e 0x15fc27089ef08ae 0x265a209c95708ea) (w 0x93c032877f085a 0x1386035841288eb 0x15fe209811f1449 0x1a463bf842d10e9)) (q (w 0x15fc0b58717832a 0x9aa3acc41309c2 0xf9c550493786e2 0x270e175833892af) (w 0x5aa366c6cd093d 0x213420989ef823a 0x27c41b88a0293e3 0x27c63ac84e1109a))) (q (q (w 0x27e63ac89570825 0x177c2ec82c30549 0x104c49a816e93fb 0x1332534c4e10eb2) (w 0xc41374a6b8716 0x9bc01a8aa09503 0x2a0e27084130eb2 0x28ea58ec5ad0c21)) (q (w 0x13842098a3b8222 0xc9c101893698ef 0x41c2708617130a 0x27c444b8c770f8a) (w 0x2964170493793f2 0x6ec30b89370d2a 0x254c06688351506 0x104c53480ad13f2)))))) (q (q (q (q (q (w 0x1a541a288b28d2b 0x1a564f88c770f8a 0xc431a83a918bd 0x33434a816b0066) (w 0x1d644fc895314d2 0x5aa270c41309c2 0x28942098635823e 0x1d66209806b0d2b)) (q (w 0x128424e83bd0759 0x24de216877e875b 0x115c2ef49f1832a 0x176416185de93f3) (w 0x8b451442c388ae 0xb0c15285de94d3 0x6545324a8388ae 0x31f610f8bb898ef))) (q (q (w 0x138428f8c770825 0x104c4ab87598eb2 0x1c4019816e92af 0x1d6455084130eb2) (w 0xd462f4c838826 0x321e20e841b0752 0x14744428c83019a 0x255c209875900e2)) (q (w 0x25c2270c4e10a36 0xea4209875980da 0x75a4abc953144a 0x25c62b7857503e6) (w 0x104c066898d02d9 0x19c50c4c8392a6 0x322644b8a250826 0x228c17f84bd1335)))) (q (q (q (w 0x2b406487a10c2e 0x20cc0e28c8902da 0x20644ab8a8f1906 0x254c2708413112e) (w 0xbfc1c98aa89337 0x2b406487a30eb2 0x22c4477898d02da 0x2a3c6418835038a)) (q (w 0x2894209861712ae 0x266c28d881b12a6 0x278c1c8495789c2 0x266e20185ba931b) (w 0x1a5402f84e111bd 0x25c44554a258826 0x2acc2a4820b11d6 0x294c05684e11036))) (q (q (w 0x289427784991482 0xb454b8bb9109a 0x5a40668a43005e 0x255c209869514c6) (w 0x264c2f18a1e91d7 0x169429c8a47148a 0x290452980ad11d6 0xb40178a971486)) (q (w 0x298c0b480cd0d2a 0x15fe2bf89570826 0x1a56209863512ad 0x1a5233fc67f0b2d) (w 0x15fe209857f00da 0x147c209805f14c9 0xea42ba457f8afe 0x255e18b837291d7))))) (q (q (q (q (w 0x15fe209806d0afd 0x1a524c9c3930acd 0xe9c1c8457f8afe 0x287e1d489708d2b) (w 0x7bc512c2a905dd 0x29065e981d9035e 0x237a50cc1951431 0x15fc2098a43832a)) (q (w 0x141463a4a4589c2 0x294e13b8774948f 0x158c45685391801 0x248445888ef0b1e) (w 0x157430b82e10d32 0x256c41a81c5148a 0x2b4270881b126a 0x296420980c90f46))) (q (q (w 0x24d44ad88350afe 0x104c49a816f0826 0x15fc28d8a1889c3 0xe7a270c41309c2) (w 0x13822c7c375181a 0x1cc42e844e18c3a 0x286634382588d33 0x22da522c29305b9)) (q (w 0x29962aa855717de 0x138430e89d9151d 0x2a3e249841c89c3 0x28a61bd854d1451) (w 0x1072559c3a90ae5 0xefc24f4bd3892e 0x71429e4c0d8786 0x21d44f8857e9907)))) (q (q (q (w 0x15fa644c41309c2 0x322428f841318ee 0x2dd427544e189c2 0x32261d8856498ef) (w 0xf7c27584030b45 0x322e12485ba8b47 0x180a646c4a3174d 0x147c3bc4c8f8bc6)) (q (w 0x15dc2e2451f8efe 0x324e1d3849e9923 0x325621b842d1321 0x1384209805f0a3e) (w 0x325e60685848a3f 0xcd264cc4cd0939 0x1b428f4c9b86d6 0x1dea270c41309c2))) (q (q (w 0x104c28fc437032a 0x147628e84e10afe 0x2d3422d847309d5 0x327627884ea8aff) (w 0x2d2a538c20314e1 0x18cc12c83230376 0x28843084b4b8d0e 0x116e239845a9443)) (q (w 0x13844ca89910825 0x187453144138a3a 0x104e27089530826 0xc8a270c1c51155) (w 0x14761ad828b067e 0x2a9a4a9c3ff0835 0x9340dc49918376 0x298e2d48610932b))))))))) (q (q (q (q (q (q (q (q (w 0x5aa1d7c3bd075d 0x14ec2e74aa78222 0x167c20085a4993f 0x15402d876c9943) (w 0x1f7c028877880ab 0x10a43bc405580aa 0xd843ec4ca3886e 0x16c4864ca586ca)) (q (w 0x13862708834994f 0x1232654cca3126d 0x11c0474cab818a 0x32be21487e4995b) (w 0x10a443c4cb18fbe 0x32d661b882e9967 0x32de43d84291155 0x211c3ef81010f7d))) (q (q (w 0x32ee28285369973 0x1f7a56bc0c515ad 0x10a44384cbd8852 0x33060448054997f) (w 0xcda198c33114a9 0x322e650859f1916 0x322a546ca8d0c31 0x189c33943318662)) (q (w 0xa043c4420d841a 0x331645f81b89987 0x6e24dbc27f136d 0x25fc3ec4cc790a2) (w 0x2d4e1b08b5292ff 0x9aa664c4ab15d9 0xd7c4154ccb8056 0x32945874ccd86c6)))) (q (q (q (w 0x329608e8168961f 0x474667c21f066d 0x86408e833699a3 0x332a668ccd11712) (w 0x334e66389c1042a 0x2d4a66ac429108d 0xd841ad8cd119a6 0x33344bf4cd18e36)) (q (w 0x334e6658336999b 0x1fa40dc8cd78426 0xd8c66b8c7099b3 0x33445878ccd19b2) (w 0xc541b6836706de 0x1f7a668c30f0626 0x11cc22e4cd7885a 0x1fa40dc44e389c6))) (q (q (w 0x28c6518860299b7 0x16a42bc8a210c05 0x176c3a285869443 0x337e3978c0699bb) (w 0x1d0c3024ce18b9e 0x338e5d983aa8e87 0x15c2672c5430ae9 0x7bc1344ce78a86)) (q (w 0x1c3c2b14ce983ea 0x33262218cc899d7 0x9061098241066d 0x1f4a676c4370ed5) (w 0x2132677c4f709f2 0x33ce3ba8cf1886e 0x1dd267ac11d1099 0x6043ca4cf7886e))))) (q (q (q (q (w 0x6043dd4cf98f6e 0x10a44394cfb8f32 0x1f4425e878e99fb 0x228c25e87a099ff) (w 0x33401589669a03 0x3341b7816892cf 0x10dc40d496792ce 0x314a682c7711a07)) (q (w 0x1c6a683ccc706b6 0x14fa684c35b12ce 0x34363158d0b8e1a 0x2a72678cd0919e1) (w 0x1dd40ca828100ca 0x34244158b5319e2 0x13dc576496792ce 0x3426090833699e3))) (q (q (w 0xe141c5845d1931 0x343e214879c9933 0x33bc3e185051149 0x344e21588729a23) (w 0x1e2268aca9310fd 0x178c4684d17886e 0x1e342f187889a33 0x34762f188a09a37)) (q (w 0xcda3a1c6170e85 0x47468fc16b005a 0x348e15383389a43 0x259c1b783671a41) (w 0x2dc630b8b7092cf 0x34964188361102d 0xf62693c399105d 0x14ec41d46eb8dd6)))) (q (q (q (w 0x2cf630b8b3c9a53 0x1dc2695c02f152d 0x5ac1b0805f192a 0x2c3c08e8b0f0e36) (w 0x34b621b8768992b 0x1e721e5c3cb15bd 0xa046194d2f8856 0x34ce1408c809a63)) (q (w 0x32543f28a031979 0x34ce64a8d331a6b 0x1a469bc0170119 0x10a421b882f0ee6) (w 0x20d4698837318da 0x34cc1b1879719a2 0x1ac64a4c6d992a 0x31b663689ef93de))) (q (q (w 0x34c666d836318a5 0x1dea595c5e11655 0x3322699c8710856 0x328c3484cc98302) (w 0x28366888a0c9a73 0x34ee3f283631069 0x1fb262bc36318ad 0x10dc69d4d3d8b52)) (q (w 0x34ea69fc2810eda 0x32541b982811866 0x27226a0c36313de 0x35061a78d41057a) (w 0x7bc136842918ad 0x325406b83171a76 0x315e6a089ef18da 0x8844e6802f04d5)))))) (q (q (q (q (q (w 0x185454a85a7107a 0x141429b86fd1366 0x34ec3dc817b097a 0xdcc19d83531082) (w 0x31b464a861718ae 0xd8c421836313de 0x9ec13f8d30939b 0x27bc64a8d41139a)) (q (w 0x315e067849c939b 0x27bc4e68d3f1929 0x87c030826a98db 0x27bc4e68d34992b) (w 0x6cc66c49cd98da 0x27be1248245035a 0x79415a83f90e09 0x1714308860f0462))) (q (q (w 0x33a4016826c8e0b 0x17120fac1f503de 0x640794c6d8af2 0x1f7c215876c99d3) (w 0x2c1454485949a63 0x34fe1e884dc9a6b 0x16526a0c11b09d1 0x13dc3f14d438416)) (q (w 0xf0c1de88fa9a8b 0x35262a18c009a8f 0x92c12481490f65 0x1fcc2d385bb1532) (w 0x352e0fe82f09533 0xe9c59883eb08b1 0x35362a187e9070e 0x1f6c4f782a317a1)))) (q (q (q (w 0x167c66d85891532 0x32841c887450e7a 0x16ea54cc5430fd2 0x17cc2418a99035a) (w 0xcc1d584530bb2 0xe441f587e30a4a 0xd42cf8ca11a9a 0x1f7c2a187e90792)) (q (w 0xe2c5bb4a999a92 0x176c66e85d49a9b 0x6bc2c48bd1053e 0x74c6a585708bab) (w 0x17e466d85db054a 0x2cc424c84930baa 0x88c11283ab1a9a 0x2e6411f8d490fd2))) (q (q (w 0x124e2a18a990b4a 0x96402a82710111 0x1f5c4f0868304be 0x29841118225004e) (w 0xf0454c85a50406 0x6ec1d38d491332 0x124e2a184931766 0xd42c4838516ed)) (q (w 0x23ec2a1857503e6 0x1a2c31145d58926 0x176c3a285f88d17 0x7544f782a49333) (w 0x9dc4a349ef8366 0xfa4044876d00aa 0x23ec2bb89e114c2 0x169424985750376))))) (q (q (q (q (w 0x150c2ea859f0b4e 0xa8c4b849478fae 0x17e42ed89ef128e 0x7cc2c48387078e) (w 0x6cc24988fb0aea 0x32842dd824b048a 0x124e2a185d50b3e 0x175629d89230ec5)) (q (w 0x248e1ae81071649 0x33324a3ccd101e9 0x27be1ad83190e36 0x2a6625584b10f45) (w 0x2a643d784ad1161 0x221c25e879e964b 0x352e25e87909a93 0x35365928d491125))) (q (q (w 0x21c26a7c3d111a9 0x18426a8c79d095a 0xefc5974d538e5e 0x2dbc2b14d558936) (w 0x355e035895a96df 0xbb26acc02d04d1 0x12f43f24d5b8552 0x332a6aec7910fe2)) (q (w 0x1ac018816d06e2 0x35746a680cd1aae 0x209a6abc9ef06be 0x355c3ca881b097a) (w 0x31c5b14d5786ba 0x203c6b0c1931abf 0x64c035816c9ac7 0x355c6b1871b018e)))) (q (q (q (w 0x246a1adc35d06b6 0xd5c1b94d63833a 0xb044fd8cdb136e 0x73c6b1894708ee) (w 0x32c24e82ef05e2 0x1f943f884ab0fc2 0xd6c4bf89e10fd2 0x128c1af8d5719a2)) (q (w 0xd5466d435b8632 0x1bc643494786ae 0x321e6ac826c92ff 0x9b26abc4930fdd) (w 0x256a0f9c1f903e6 0x5cc5ef4d59823a 0x359621b878697bf 0x15542a281d10371))) (q (q (w 0x13c42748a0c9acf 0x3e41e0801e9ad3 0xbf43034d6b893e 0x185421985bd184a) (w 0xa146294d6d8c26 0x29407d4d6f8506 0x35ce02d882e9ae3 0x3522638c30f18e1)) (q (w 0x149c58a4a999532 0x32ae2958caa962b 0x1b226a4c52307b1 0x149457046c98aaa) (w 0x2e162938b8495c3 0x2ad25b2c52d16c9 0x149c4aa4ab58a4a 0x2f162928bc492ab))))))) (q (q (q (q (q (q (w 0x28a2608c52b1821 0x28045984a29834a 0x1b7e1bc86de9663 0x1d925fbc37717ed) (w 0x68410647658a4a 0x2dfe2a88b7e841b 0x3092622c54f1889 0x153c3844c258aa2)) (q (w 0x28262958a088e13 0x25525a5c35d1695 0x148c3b3495586be 0x30461b18c108ecf) (w 0x2b32349c1950d25 0x64c6b14acd8a4a 0x24a629189289aeb 0xa5a1bec52306f9))) (q (q (w 0x25c05b82b30e46 0x35242e985cd09b6 0x2de30b853b0886 0x148e310864100b9) (w 0x1f4a6bbc34f0bf1 0x13a26bcc8b302ee 0x14ec2b14d7b89e2 0x1c0e30b87029afb)) (q (w 0x35fe441842b0f19 0x36063b5842b0f7d 0x360e1ad83450e05 0xc346c2c3090371) (w 0x362638685409b0f 0x362e18683091711 0x36364418399119d 0x2ea26c7c2bf05dd)))) (q (q (q (w 0x26cc54a4ba98c2e 0xd420d4d918dfa 0x36560188cca9b27 0x16224eec61713b9) (w 0x1db26cbc5711766 0x10b43c54cd799ae 0x366e21588809b33 0x1a7e32c869f0609)) (q (w 0x8f6135823d0115 0x1db40348d931575 0x1f9421484370fbe 0xadc5f54d9d86be) (w 0x1bfc47a8901171a 0x233c2bc88da8dff 0x2a760358a9c971b 0xd41354d9d9b3a))) (q (q (w 0x265c6d0caa11b3f 0xd743bf842d10ea 0x36824cbcd9d032a 0x10a421b877900e2) (w 0x265e6ce8195132e 0x32c26d0c5d70a8d 0x10726d1c35f132e 0x10dc3b68da580d2)) (q (w 0xd7c48b8da78726 0x27b248bc57906b6 0xd7c39f870f1b4e 0x1bec37f8cea9b4f) (w 0x360c29b85a90b62 0xd6c30b83450a0a 0x358c3c846ff8af2 0xd6c6d386ff184e))))) (q (q (q (q (w 0x1f9c3ea87dd02e2 0x246a37fc91706be 0x33ae3d989178336 0x6ec3f287f30dfe) (w 0x7543f587f11b3a 0xd7c4cb89ef190e 0x19c5ff46ff9b46 0x10dc40a8771132f)) (q (w 0x1bfc18c89e10852 0x302440a4d6386ba 0x13c427b84291032 0x1edc5d288189813) (w 0x3414278850509ee 0x1bfc6b1881a974b 0x24d45f64d0586ba 0x10a421b88150ee2))) (q (q (w 0xd7437f831913c2 0x5c46af8cf897db 0x16a45f687b71b06 0x278440d8d051046) (w 0x27bc37f835d0632 0x1bfe1ae86ff1052 0x1dc45f6c0671645 0x33e62148437102a)) (q (w 0x1dc403381951645 0x206c2148437102a 0x2c8e0368b229a0b 0x27841b88cf91035) (w 0xd7637f835d0632 0x278603883db1541 0xa041b8876d0ef2 0x260627c898099f3)))) (q (q (q (w 0xd7437f835f19f1 0x277267cc4370852 0x221c45581bb11de 0x256c4f3826f015a) (w 0x24d41c98035139e 0x10b443a8c631542 0xd6c03582810efe 0x33e41ae86ff13de)) (q (w 0xd6e1af8cf90fca 0x16ea1aec345180d 0x235a1afc59f1942 0x234a37fc8cb0af2) (w 0x6e24e7c8c90af2 0x338c2ba49e79186 0x225c6a4888693df 0x185267cc8af19c7))) (q (q (w 0x22526afc613184a 0x16626b1c8910bc6 0x185c4c04d8387a2 0x367625e87429303) (w 0x6e21e3c3c70041 0x27226d1c351069e 0x32c1774da7869e 0x36ae1518cdc9b53)) (q (w 0x36b64cc81d30a89 0x17326d7c2a31796 0x14143a14db18886 0x2dbc3084743897a) (w 0x2dfa5b7c5a90a76 0x7b45e54435886a 0x15546c34db397ca 0x22fc2f188c69b0f)))))) (q (q (q (q (q (w 0x36de0dc8db59186 0x36e63c4842d10fd 0x6e26ddc5550371 0x1cbc2e84dbd853a) (w 0x1f4427f88a28e5f 0x173c50e85c49b7f 0x2f5a50ec53b0af2 0x1acc1a54dc1845a)) (q (w 0x178c42046b38cb6 0x371651787ee9b87 0x1f7a6e3c033066d 0x180a6e4c82f06c6) (w 0x8846694dcb8af2 0x34ee2148d3a9b9b 0x373e5878a031999 0x373a69dcd3b1b91))) (q (q (w 0x34ec66689cd06e2 0x34ee22b85d8999b 0x369a07fc0ff0c51 0xa141418cdb1b7a) (w 0x1db40ce83731b93 0x26cc54a833b086e 0xd6c3ed8ccd0dfa 0x37226e7ccd10fd2)) (q (w 0x32c07c4dc98fd2 0x336c25580170fc2 0xdcc1a8834f0fe2 0x336a6e8cdc90946) (w 0xd441a7808d002e 0x5c46e4837300c6 0x33346ba8dd09ba7 0x14dc668835b0fb6)))) (q (q (q (w 0x1db421487df1ba6 0x333430b8dcf086e 0x373e668835b0fb6 0x32c3f084ab0fe1) (w 0xfa42d24dd1999a 0x36f40158bc69ba7 0x151c56181d3083e 0xa8c3f483e90b4a)) (q (w 0xbc4112835b0fb6 0x33446668dd105de 0x1fb465e835b0fb6 0x37463f287911b9e) (w 0x10e422185dd0fdd 0x37541c58d769bab 0x283c2d08b710b76 0x3f409180330fc6))) (q (q (w 0x2b411289c90672 0x33346d487e105de 0x1e446e787ed19a2 0x2d325b8c35b0fb6) (w 0x328447e4d7787d6 0x1284178849d1586 0x110c3f08dd58196 0x1fa421c8d770fc6)) (q (w 0xdf26ebc2250fde 0x1bbc37a873f1202 0x174439b875d0852 0x1f543ee87f1145e) (w 0x1fbc14487911b9e 0x1f6c6668b710546 0x2b0c198437d86b6 0xbc422e8471093e))))) (q (q (q (q (w 0xdf43f080cb1baa 0x375c11287e9099e 0x373c3f68b710546 0xd6c3ed879119a2) (w 0x266c2d04331999a 0xfac5ce8337141e 0x89419887e30246 0x1f6c3c88dcf0fda)) (q (w 0xcc63f28dd106b6 0xdf614182851b79 0x309239bc2d30a6d 0xcc47f4b718866) (w 0x28bc3f687ef0b42 0x1c0c5d485a70b52 0xd6c3ed8ccd1aba 0x1ecc0c080d70676))) (q (q (w 0x1fba6e7c3310fca 0x12f429b82d31292 0x1ecc0c08dcf0fe2 0xd6c3ed8ccd0c2e) (w 0x1f943f387d50fba 0xd4c5dd4dcf8662 0xd6c3ed8dcf1ba3 0x12f44b68b8e9b9f)) (q (w 0x86466d496d8c2e 0x1f6c6668309061a 0x37241b94dd586b6 0x1db43d983531baa) (w 0x33340b881850302 0x1f6a6e4c35b0fb6 0x2b4a6eac35b044a 0x165430787ef0a72)))) (q (q (q (w 0x37543f685a912da 0x1bec37e8a111366 0x185c6ae85370fe2 0x35c1ad87db199a) (w 0xcc46e78dc90406 0x185c57f43318fca 0x12841de8a9e92db 0x108c3634ad3893a)) (q (w 0x373e2588d489b93 0xcc42828dd10f65 0xcc61ad87db0fca 0x1fca6e8c35106bd) (w 0x16a450e43318662 0x178c2bc8b6e9bab 0xd7c122859e96df 0x376613b876c9baf))) (q (q (w 0x35ea6edc1f91b2d 0x106c3ef4d7b8872 0x377e0168d929bbb 0xbbc17881d31b79) (w 0xd46578ddc9bc3 0x27ba198c331005a 0x13542e64caf83a6 0x28443ae890f0b32)) (q (w 0x135627f8c070e9e 0x10e42788cdf0b99 0x13543f18b4d09d6 0x36bc3f789f5145e) (w 0xcc411280350fda 0x1fac3f882030fe6 0x1d7c60344d583a6 0xcec19784d493eb)))))))) (q (q (q (q (q (q (q (w 0x336c18683530f66 0x184a26ac351069e 0x1d3c595c4db1656 0x337e484890f0dea) (w 0xcec1988ddd8826 0x1fcc1a987b309fe 0x379620989f49bc7 0xcec1988de30fde)) (q (w 0x48c3f184ff01fa 0xd4c3d984d50672 0xc3417687f10fe6 0x13561a8834f19b6) (w 0x14146f1c9f50fe1 0xa8c3f784130fca 0x1ecc19d833109aa 0x31aa26ac7f306a6))) (q (q (w 0xe643ef4de784fe 0x1cfc3a78d6c9bd3 0x1f9c3ea87dd121e 0x1d3c6af4d6d8662) (w 0x1f746b684b9121e 0xd3c66d81df0faa 0x14143f887d906a2 0xcec3f983530f66)) (q (w 0x1f9420984d50662 0x1fbc24987ec89ab 0x35b61108de69abf 0x2dfc62284af0c01) (w 0x37b614982de9bd7 0x2a5a6a9cd530b9d 0x1e626f7c031006a 0x2a826f8c35b139a)))) (q (q (q (w 0x37ce10185970792 0x6e26fac02f09dd 0x22ec0dc4df78f4e 0x37ee6dd89989bf3) (w 0x21e40dc4dfd861a 0x21ec0e2882e9bff 0x441ad88109c03 0x381608087c29c07)) (q (w 0x2562703c15912aa 0x19fe1ad820b0cfe 0x1aae1ad820b0d55 0x382643a83d1112d) (w 0x382e1ad83611055 0x321a702c10d1c09 0x80c1344e0d83b6 0x314059879e9c1f))) (q (q (w 0x2aa60e28aa89c23 0x384e415820b1079 0x1e6270ac0ad0939 0x385e209884d1876) (w 0x104c4578c3b0f59 0x60c0c087689877 0x29161ad8a449c33 0x386e083810d0f65)) (q (w 0x20c270ec1030f75 0x38467088797016a 0x387e0e280b30f51 0x5e60bc817b0efd) (w 0xd6c12d894b12a9 0x388e45481b89c43 0x165a712c8b70371 0xa245994e278792))))) (q (q (q (q (w 0x38860288e209c53 0x13a250cca190c31 0x38ae22b8abf15a6 0x2372716c3f90d2d) (w 0x35521dfc3bf0786 0x1cf446e856907ce 0x2a5c1df8391183a 0xefe22b84e9157e)) (q (w 0xb821e1c35b0ec5 0x29a412c4569818a 0x355617a837294d3 0xce2354c35b0d51) (w 0x48c11285a51b42 0x2f746fe4da1969a 0x332a717c3670612 0x88461e833306d2))) (q (q (w 0x38ce14882e29c63 0x18ac71ac5b10c21 0x15042ed870d0bc2 0x83c1914e378a72) (w 0x101c2dd4e3986b6 0x78c15b81aa880f 0x16c43a4e3b8aa6 0x38fe02d8a049c7b)) (q (w 0x144a720c47b0be9 0x390e0a28141008e 0xcc2722c6ef19f1 0x8c4ca4e4786ca) (w 0x7144644995805a 0x392612e8959107a 0x9a2725c5a91a85 0x2522726c33305ca)))) (q (q (q (w 0x211a727c3510432 0x1772728c35b139a 0x9140454e538546 0x6ec6cb4e558496) (w 0x396627881469caf 0x43472dc05102b1 0x2db66128b6c9cbb 0x2f92710c20b1c41)) (q (w 0x36ac1518da71b5e 0x93c1ad8d251092 0x3986209890e9cbf 0x9dc4388b130ef5) (w 0x221c2bc85c50852 0x162c72f8e610e4a 0x22442ae85390792 0x16744474e638a76))) (q (q (w 0xf2429c85a70b1a 0x21c413c8b788b1b 0x399644282798852 0x2bea733c5a71615) (w 0x17ac5f54e6980be 0x18541198beb8bc6 0x140435f4e6b8c26 0x16ce2d986149cdb)) (q (w 0x1b7a737c3e51109 0x39c64fa86130bd2 0x78c1408259102d 0x12cc0ce8b7f06e6) (w 0x249417a82b51a9a 0x39c419d860b0c06 0x2b3c5758203013e 0x22143bd859f09ee)))))) (q (q (q (q (q (w 0x9e421b85a70b1a 0x217c2e28433085e 0x223c29c87fd1112 0x225444388930af2) (w 0x1bd43b1898f0e56 0x23d458289b31212 0x9e6209855d0ec2 0x12cc25c85e30d79)) (q (w 0x39922c6c6070c06 0x14e43fe8e6b09ee 0x79458289b3111e 0x1d8447a842f0b1a) (w 0x15e444388950826 0x217c444855d1126 0x12e435f460b84f2 0x6ac5f589250966))) (q (q (w 0x79430582b50462 0x23d413c842f0b1a 0x1ff4444885f0ec2 0x221c20988930af2) (w 0x9246694279912a 0x8842cf835f1bae 0x1af62d38b548c17 0x2bdc6b14beb8b8a)) (q (w 0xcb46904e658bc2 0x31c0c982ef02d2 0x180c48082f51a9a 0x1f02735c8930af2) (w 0x13dc28288851cd2 0x39a42e0860e9cd3 0x2fac13b877b032a 0x1d043a389b30e56)))) (q (q (q (w 0x391c4438e651cd6 0x225430588171a4a 0xd6c42488930af2 0x9e629c888f04f2) (w 0xc3c0f082dd1061 0x8c414483730356 0x1afc54a85db0676 0x14bc2f085eb033a)) (q (w 0x181c3018d4d0966 0x224c3fe888910be 0x10dc3bd842f0866 0x389a2e0c271110e) (w 0x9ac20d8e278406 0x18c20e4e6b80d2 0x9442b283931ce3 0x39ac40b8e630b2e))) (q (q (w 0x21c43bd85c504e2 0x10dc39589210e3e 0x104c44387630852 0x15e413c88950b52) (w 0x64c4e64e639126 0x39ce7328d4d199a 0xd6c424860311ee 0x15e42e2872911ea)) (q (w 0x23de44a85a91126 0xa8c4cc821f15c5 0x2a2c4e64e7595ee 0x212473a8831199a) (w 0x39cc3034a8b86b6 0xd6c42488930c06 0x21c4735877a9ce7 0x284421484371ceb))))) (q (q (q (q (w 0x23dc1388e730e7e 0x16a440b85791516 0x398c44388951cbe 0x9e42c5853b1122) (w 0x9e62ae85391126 0x1b1a47bcaeb1cdd 0xd7a545c5030a02 0xc8c72fc2290406)) (q (w 0xfac2d24e399c72 0x39be10882589cc7 0xa8c4cc822515c5 0x140c7364ae395ee) (w 0x39ce30a84331cdb 0x223473bc1d5190d 0x1c2c29f4e7984f2 0x11ac2f18be09cf7))) (q (q (w 0x18442e283b907f2 0x343273ec5a9152a 0x2a2a73fc5e30bd6 0x7546ed4e818866) (w 0x7324b5ce7712d6 0x376e12c825b0016 0xcda5f0c43317c1 0x389e08d84eb1c4e)) (q (w 0x962741c00f0395 0x9fc73c4b8b9716 0x223429c81d51b2e 0x10bc2c64e7984f2) (w 0x15c40f98d968b1b 0x38dc1a1862a83e7 0x2914144828b1122 0x160c2b881bb05ba)))) (q (q (q (w 0x14f42c6870d0aee 0x1a7444685390ffa 0x398439f874f0c32 0x222413c88871126) (w 0x3a16209889510be 0x1dec735c2811cd5 0x3a1e214843710e2 0x39e44188e850b52)) (q (w 0x104c44383c30e3e 0x39fc7334e79912a 0x376c10182050b3e 0x16042c18e6d0cd6) (w 0x1634742870b0e1a 0x14e43fe888f0a7a 0x398439f83c3131e 0x222413c88871126))) (q (q (w 0x205c44a841310be 0x2e2c2e24e679cf2 0x205c73385a90416 0x14e41e1898f1cf2) (w 0x22542098279111a 0x39ca5c5ce610e4a 0x18aa733c3430b62 0x7ca739c2fd05f2)) (q (w 0x2faa73cc1d514c2 0x18aa5f5c5710aee 0x167c2d3895f12c2 0x2fac0dd82590406) (w 0xf0c4c78e79102e 0x1c347338e731062 0x217c447853d0e16 0x223429c87fd1112))))))) (q (q (q (q (q (q (w 0x2254443841304f2 0x39843a787251126 0x39b45854e679716 0xd0c2c185fb0356) (w 0x39f44af85c50866 0x1d3c5c58e670b52 0x222442f8e610e4a 0x221c20982790ffa)) (q (w 0x28625c5c893112a 0xcc20d4e678406 0x974101804b066e 0x6ec735881704b2) (w 0x15dc438877b0ae2 0x171421484370676 0x1d3c343871f1cfa 0x243c30c87630e4a))) (q (q (w 0x14e4444885f0b52 0x221c2098279111a 0x2e2c4248893112a 0x223429c8bea9cfb) (w 0x397c7374e8584f2 0x3a140dd868304b2 0x205c33a8e610e4a 0x223c29e860b0e1a)) (q (w 0x14e45c588491cfa 0x183a5c5c41304f2 0x170c2c64e5f9cda 0x2254443888910be) (w 0x398439f8b8b1126 0x17046b186028b1b 0x1a742e18893112a 0x1d3c2c684130c32)))) (q (q (q (w 0x14e45c58e610e7e 0xa4c71b8d628b1b 0x16c471c86110512 0x18cc17c8e730462) (w 0x39e442486191062 0x1ff4444824f0c16 0x2254209888d0a72 0x794730874f1126)) (q (w 0x19d44478b8b0b1a 0x170613c853d0e1a 0xad45aa85a70c21 0x205c1398e7f0c56) (w 0x223c29e870d0b82 0x9e429c87fd1112 0x39843a78893112a 0x17065c5858d03ca))) (q (q (w 0x1c7c2d48e87110d 0x19d620988950ec6 0x184473682311871 0x7942c085fb1616) (w 0x2c2c29786009873 0x19d440b82731cfe 0x217c2e085a91872 0x104c13c87fd1112)) (q (w 0x1cfc4498895110e 0x16340f28e610e9e 0xcb4177458d9716 0x300443845c19a42) (w 0x223c33ac8870852 0x147c4e64b8b8a72 0x147e1ad8849199a 0x64c06385c112e5))))) (q (q (q (q (w 0xb441ad884919a2 0x21c457c87c08b83 0x25ec29b84290302 0x654734860f0eae) (w 0x1e7c54c84370ef6 0x399440b8e470b82 0x223429c851f12d6 0xd6c424861704f2)) (q (w 0x2e2c2d488930b1a 0x5022c6c887112a 0x46c5bd46178076 0x25ce0258a5c8eaf) (w 0x199631186651bb5 0x1f0257cc2230cc5 0x13dc28288850eae 0x1a43bd475789e2))) (q (q (w 0x31fa5bdc437083a 0x1f025c5c8911ac6 0x29c420d4c398236 0x3f447b4a718b42) (w 0x29c41e4859b066e 0x15b460c825c91ef 0xf9c5894a718376 0x1c5638a85629627)) (q (w 0x5aa5acc56d16b1 0x88c1354c7f80ca 0xeaa71cca611c6f 0x9b45d9857500d2) (w 0x1c6638c873e9ccb 0xdca4d6c0611359 0x39ac4384e698676 0x16a41e1871f0852)))) (q (q (q (w 0x221c2098e39111e 0x1c7c2ca4e79912a 0x16a41018d349cfb 0x368c4478cd31a6b) (w 0x74473c88490c16 0x104c2c6888b1cca 0x2dec43841d1912a 0x248459d84290726)) (q (w 0x221c20987630b1a 0x7445394b7b9126 0x7465bd888d110e 0x744732c28114e5) (w 0x2d6413541d1910e 0x334a5acc0691882 0x39e61108d6d1b46 0x7444438b59197d))) (q (q (w 0x39d20e8c88714e6 0x1d8c21484370e3e 0x104c0e8888f0b52 0x221c7328895110e) (w 0x7445bd888c83a3 0x2d663148a8a83a3 0x224045819d15b5 0x10dc2bb877b0ade)) (q (w 0x169c0d6824b0b8a 0x80c025859f06be 0x2fac0dd825904ba 0x1cac30c8687110e) (w 0x104c0e888170ec6 0xc3c54c860496f7 0x23da5f5c2ed05ea 0x184c307833b0b4e)))))) (q (q (q (q (q (w 0x1a1c44a88870eae 0x358c4d989d50c32 0x2c143988b8b1092 0x224c0e888170826) (w 0x1d5e4438cbf0b1a 0x1d5c4188a7117d5 0x1cc444885cf0512 0x150c6b1858d160a)) (q (w 0x1a1c449876111ea 0x74440b84130c32 0x221c5bd8cbf0eaf 0x12cc25c8b7e9063) (w 0x16fc3018601055e 0xac453f844a91ef 0x2c2c30884f70a02 0x2f642e780a111ee))) (q (q (w 0x19d42a188911ac6 0x23d4418827504e6 0x2c143b087311366 0x16343fe888910be) (w 0x224c44a88870826 0x163a33ac1d1102e 0x163a3fec4b30972 0x1ff449285e90866)) (q (w 0x224c21784131112 0x205c0e38887112a 0x2cec2b1842903a2 0x104c2c687631242) (w 0x71e4498579110e 0x22323fece730d8d 0x19d633a81c7838e 0xd4c54a85050f81)))) (q (q (q (w 0x24d443848318676 0x30e444248f78852 0xcda538c4f70a0a 0x2124101883111ee) (w 0x1c7c4d98e4b0b2a 0x16342d48763160a 0x205c44a88870826 0x1d5c60041d183a2)) (q (w 0x9c4443842910e2 0x71c0e8888f0cea 0x7462c48b40838f 0x10cc35f8e6d172d) (w 0x6aa33ac74f085e 0x1d3c33a875792be 0x9cc2d48e4b1422 0x21c61f58da08ceb))) (q (q (w 0x2ab247bc05b02b1 0xf9c6244a7f8222 0xdac1b88cd29683 0x2e2e1518e3096f7) (w 0x39e46b6827b1b75 0x27345038b8b0a8e 0x2e2e110860b16f6 0x2ea25cbc11d11fd)) (q (w 0x63c6904ba98302 0x35b63e08c3986a6 0x2a645cb8d631752 0x349472385c10f3e) (w 0x21244458b8b102e 0x224c44381c706b6 0x147e28f8886972f 0xda41a88d6704d1))))) (q (q (q (q (w 0xa8c50389491332 0x18545388334940f 0x1654508874f1062 0x16341518a070406) (w 0x16a4443835b1092 0x71c5cb888f0a3e 0x23d40dd8bea9063 0x22343aa828916de)) (q (w 0x358c4b586111aa6 0x163441888910a92 0x2e5c447851f0b52 0x1c0a418c1c71126) (w 0x1e7c54c8d6d0302 0x20c440b8e470b82 0x2e5c44785a90a3e 0xd6c42488871126))) (q (q (w 0x29cc443479f838e 0x147e28f81c69063 0x71c1ad89c91091 0x223644a879f0676) (w 0x334c39a82031cf9 0x22446b189b70b9e 0x223414482a3053a 0x2e2c449888f0b52)) (q (w 0xd6c424858d1116 0x22543cf833b038e 0x6541b947358a3e 0x18143bd82f506fa) (w 0x173c3ae873f086e 0xa2415188911ac6 0x35344438893111a 0x1cd440b8e470b82)))) (q (q (q (w 0x22543cf833b0a3e 0x16340e3835b1092 0x2b4486451f9116 0x170608087c08b1b) (w 0x1cd62d48e7d0785 0x11623cfc0fd02dd 0x137240bc5df0e8a 0x2caa2c8c6150b22)) (q (w 0xf0a445c9b313aa 0x30430d488d8e56 0x241db8696940f 0x184c1fe846f0122) (w 0x4bc0ac81570a6e 0x18c44bd874f0262 0xc9435686a70c8e 0xd6c1a281010a0a))) (q (q (w 0x1bcc57040918a42 0x13e4615412f96ca 0xff623285f08263 0x11be2098d4d123d) (w 0x188a2f8c35b150d 0x242c5b246478682 0x23b61f288ec8d4f 0xb72485c2cb06e5)) (q (w 0xb8a538c2fd037a 0x1842543c25f02aa 0x186a570cd431762 0x6f43118b2b8212) (w 0x147454383430386 0x1a743438b1b0646 0x2dbe1ad86190c66 0x158a503c0bb140d)))))))))) (q (q (q (q (q (w 0x6f45134b8b8a82 0x2a325cbc2050386 0x14f2546c35b0416 0x2a325d4c6230cee) (w 0xff42e94bb18512 0x17942e743fd8b9e 0x179638581ab0a7a 0x2fae2b885a71921)) (q (w 0xdca648c0570c4d 0x38443f04d25833a 0x13dc086888a9adb 0x38c666e82ee9b43) (w 0xd6c086899d1b41 0x8e412285a0933b 0x399610583229b43 0xc9c191809d1825))) (q (q (w 0x14ec39a4c1386b6 0x39e64a88b6a9ceb 0x14ec5828a890b31 0x3a1e02d89549d0b) (w 0xbc2744c35b121d 0x3a2e0ad81bb015a 0xc2c6b84e8d84be 0x3a4607380869d1f)) (q (w 0x1f4a749c02f1b41 0x366a74ac7cf0bc6 0x1c8c14d4d9b8956 0x236c27b88a28e47) (w 0x3a6610f8bba9d2f 0x14da74dc3930ae5 0x252c12f4d9b9b36 0x1cbc603494b82b6)))) (q (q (q (w 0xa8c45785e30886 0xde4248472f8512 0x2743914e9d86ea 0x269436047238346) (w 0x1bc54249a5818a 0x3a8627b86129d3f 0x21f2751c5b50b41 0xe645254ea58852)) (q (w 0x14dc255878a9d4f 0x14146bf4d9b9b36 0x366e6cd8d819b02 0x3aa643f842b0f11) (w 0x1e0a755c4431709 0x3abe6de8ead886e 0x344e29b84f71a25 0x220a5dfc4f7177d))) (q (q (w 0x35cc3ec4eb18852 0x384405c87909ae7 0x16c0ad4eb3890a 0x136a75bc0b51d6b) (w 0x374a75cc6f50912 0x7144d54dd3844a 0xfc402b86969d77 0x1374639844908c2)) (q (w 0x27541db865309b6 0x13e458286191592 0x1f4446b84498206 0x3af643688c11016) (w 0x2b244848eb916d5 0x3afe50088be9d73 0x20544128bc51041 0x13dc3be48159032))))) (q (q (q (w 0x35143f94bc58f1a 0x3b062058aea9a8b 0x3ae263ccc7905e1 0x2b463c4eb9821a) (w 0x1aa263cc90d0c32 0x74c6ad4ec38512 0x154c2a786009d8b 0x221406288329d8f)) (q (w 0x27541f884dc9d93 0x22a765c4f5160a 0x86419b4ecd84e2 0x3b4602281469d9f) (w 0x23a769c0170109 0x3a40474ed58076 0x3b6658488429daf 0xbc276dc10d1055))) (q (w 0x13dc75c4edd83e2 0x234a76fc8a311b6 0xc445ed4a3f947e 0xc2c14f8da88623) (w 0xc2c05280f49dc3 0xc2e46183110372 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(8,95663820357678),(13,954875282531164297),(42,927828394320977935),(72,20771215915279992755492794126762762269),(85,534854176828936409132123234440),(91,18582342366498421890572724843370519975576434993427417890308121),(127,123615100178952994481725446),(151,17780290650635751476184418908645834769),(152,104575662488404121520398365),(159,14832607381),(178,87421510402193),(188,79167052046361),(213,14905419600110310195234),(227,14362001470),(229,10847144907794660253702),(230,10847144912192706764806),(232,8523413693231168815272),(245,127243279689435022388150280),(249,1040455770481934478),(250,12416573609),(253,109413823348873),(259,2170465435547780508135207559380998),(262,19949416053143706691321862),(263,1342130966160048171),(264,1342130966965354539),(283,124523344187269095199424524),(286,6494042138999046414478),(288,842269349196808334),(316,117654657196118),(326,13651153627726985224245),(331,11289668611578937106450),(332,282280554095039643588122443794),(333,11289920815357093109778),(349,127243722429311588778786836),(353,1094498968963571893),(354,102816753819802),(356,1695942),(361,480499473734255568198226914068165044748317),(389,4381453612432853169435125130338424),(392,65288746528717261354746001),(408,10603716638),(429,516155),(430,114852565094406981989916701),(431,129207784276138),(446,8412557571359201697937),(449,14794739153262386675778),(461,2028456387322359838346025126608914),(463,12027664488512367419398),(464,12027736546106405347334),(466,127007486197961),(470,1035946125889749142),(471,126458401571015),(479,8966167083895043580058),(481,28454928443),(483,128104380170377),(485,2028466291749516073564784185065478),(489,1486237360290627659),(490,1486246156383649867),(491,1486246157188956235),(492,103367400751576146292432918),(493,111611168940174),(510,921139219441970303187357696050),(515,15906209933),(521,95),(524,113813011087375),(538,309517956149279837918389878801),(544,1612413468148555814),(548,1282428977981075426743574080069569570738003997),(549,12470404365078758055954),(550,12470512451469814947858),(551,12470512453668838203410),(557,133055739773139),(567,7895891077219287023672),(570,96217938911328),(585,1094503917570736158),(612,14564376728),(613,511805285337479959051515661745160391819330),(618,103916399476766),(624,1035927976296177703),(625,133055739748507),(645,2028478672963555933725056765018140),(646,2515266406971510306941989988876316),(650,14832844956),(651,1094495120471548054),(654,11585118260682304167978),(655,1753174),(657,193138595101796551330933891078),(670,194620672491619),(671,194621209362531),(672,194621209395299),(674,15705358563),(675,16242229475),(676,16242262243),(692,93694961032856553415557151),(693,15637995687),(703,8929210537655118815386),(706,15638249672),(707,16443408569),(708,15638003880),(710,5571340082712265613326),(711,247614002861602096447494873094),(712,63145347823023719496319548222385512474),(721,8670987648569556943002),(729,14020088496555383291949),(731,15906717900),(732,15906717868),(733,15906472108),(736,7895909072372517560347),(746,34760565381074805980643366),(754,549957784193497929607120731413282958934050),(755,129208120172751),(758,13724918087124272185396),(759,931043344219167655751412547668),(760,11585073225236054728730),(762,16443654356),(763,16443654324),(764,16443408564),(773,129207784399023),(779,6936696433977169445009),(780,28991799358),(781,1751936541212688390),(782,14698537102),(783,1769950939722170374),(784,1787965338231652358),(785,14315123789751604543522),(786,2312442300355490579888528234397714),(787,1823994135250616326),(788,1842008533760098310),(789,15089887040847405711394),(790,129204361674894),(791,1914089222441615402),(792,3514655),(793,3547451),(794,120407261962382),(796,3285261),(797,3318029),(798,3350797),(801,3514649),(802,3547417),(803,960671695881713977011655163933),(804,3383583),(808,11548112178695171801122),(809,3547423),(812,14499591230488700059682),(813,14647165183078376472610),(814,14794739135668052885538),(815,128452353101016640017219596),(816,126034501461787381667807244),(817,113811198918822),(818,3367551376800435427685103380448792050972033058),(821,3350823),(822,14499591248083033849922),(823,3186987),(826,1393961289354206607811480218777479412896301090),(827,3187043),(828,3187015),(829,3219787),(830,3121455),(831,32644945066125572801159182),(832,1035928531555958934),(833,20334755902),(835,3547439),(836,127006881923177),(837,11326751249810657181730),(838,98967925784622),(840,13825605728),(841,900807346850242700),(842,8523422700980582056135),(843,247613398103517356855681761286),(844,1878064824006098994),(846,3547447),(847,247605237042488134778759692312),(850,3350841),(851,28412671625748202878353425),(852,423371354281492506),(853,32644945066126123295170586),(855,1062978719844098255),(857,247606446115881701997610811420),(860,16443482301),(861,3318099),(862,15772434541),(863,14942313105852063088706),(864,10551929453568162258970),(865,94905289007684416478355482),(866,27808651491856696322809878),(867,15052993570294320398402),(868,133056746512539),(870,8929206034605851328662),(871,3187019),(872,26296350451642499535708185),(875,2744635),(877,3481935),(878,3514703),(879,282280555275775397087943393298),(881,396364600662482975),(883,3383639),(885,2332717293200714834256562932154390),(887,3514711),(888,3383643),(889,2842911),(890,3514715),(891,1026924630433398941),(892,94905288935628472513347613),(895,133056342933609),(897,309517654397539365418002808861),(898,4237642504136466479389822913818292476390613026),(900,2454431560583041301546289728946210),(903,3383655),(905,3449191),(906,3837386691975584399398),(907,113260503490656),(908,1697916440328028202),(909,12215115830),(911,3481963),(913,34456821090472030252523526),(917,3481969),(918,86441553801710807428620317),(919,31074416525650194245387629942215991356),(920,3416435),(921,3449203),(922,4612167957469895024682),(923,11419330893278696252371847398253531304020580499485),(926,133605831188693),(929,2535600817008393585952042715947033),(930,133605831123122),(933,13208765036330985783399),(934,24361287742),(936,4612208494814343708732),(937,1040456873416532166),(939,67133721412309223028738880079508340770),(940,113812742340767),(941,23690199102),(942,3383667),(943,25569247294),(944,28186492990),(945,28454928446),(946,34760417753075723381891134),(947,12618090910408166268998),(975,87421241901083),(1022,20106601885204116591857456178595725346),(1034,6937183316949163745137512682283054),(1035,1094498968896454834),(1048,14362476630),(1080,129208053096635),(1093,8458366497383650343857979038072858),(1094,24763940923),(1134,1094495120471548102),(1135,95667176079409),(1136,13825409121),(1137,1687672),(1138,196819561537603),(1139,196819561537571),(1140,91276186993368266130579473),(1141,1040455773166624934),(1142,129207784661199),(1143,15435898976),(1144,126454038577241),(1145,103366643826715),(1146,3449209),(1147,708130115142863273691581767706),(1148,837722313356206107),(1149,1094503917638443206),(1150,1026940026482163865),(1151,1094503914618151066),(1152,1693419988130259032),(1153,8486484160886587252763),(1154,2892063),(1155,106691171848117653227094030),(1156,28723363902),(1157,1103483075923673248),(1158,3468267126628559273998),(1159,27716730942),(1160,4464634540575399854136),(1161,3088695),(1162,13893189647),(1163,725166411962130462),(1164,126453501706337),(1165,86871083065374),(1166,2028448957264014187371642338213922),(1167,4464634535077439062072),(1168,3481959),(1169,28413151371721600143843357),(1170,4464634540025644253246),(1171,1058466873409683663),(1172,124829228345221518832894039),(1173,127008023109834),(1174,1040456873416392902),(1175,1094495670428688586),(1176,15503909071),(1177,1026937277166215368),(1178,1695899),(1179,9664462927),(1180,14765744335),(1181,129206509478030),(1182,1058448728514674830),(1183,91277699689437103546294314),(1184,9664659553),(1185,1179768),(1186,1094477526137757846),(1187,851272699154243614),(1188,1094478076094898346),(1189,1906700021514556485133593624100878),(1190,13892698183),(1191,13892116495),(1192,101167351095319),(1193,121509928083598),(1194,10551947470165694996494),(1195,56826228947475102713512088),(1196,91277847263391892245962766),(1197,968374535870169230),(1198,1094498968695120022),(1199,14020088512500382261301),(1200,1657391190573965353),(1201,10551974489564368805902),(1202,102266998014131),(1203,118209916428351),(1204,7490080713748104462364),(1205,127008761110703),(1206,106389936675052950703570969),(1207,968361891486441614),(1208,1040455772025569454),(1209,129207314800655),(1210,932341340871843994),(1211,6715330993792620085294),(1212,1855549573910167608),(1213,3514721),(1214,3449143),(1215,118211393011887),(1216,240187873930720264126225162266),(1217,2842939),(1218,3416379),(1219,2580767),(1220,86322065391674),(1221,37783211930970660580843549),(1222,1026937277166190734),(1223,3481903),(1224,100615380688935),(1225,1612398074918617126),(1226,71335035919336430667890831),(1227,129206509101201),(1228,133605830852786),(1229,15906611372),(1230,69292378558580928103273571913132630047),(1231,2810167),(1232,3449175),(1233,2810143),(1234,215420307252143256309569151002),(1235,10588710351726105116694),(1236,113810125045910),(1237,3468267135425726169102),(1238,96768768712849),(1239,117659958714422),(1240,13023824702788266934294),(1241,3416445),(1242,113810192195738),(1243,125356406612143),(1244,963869287847886934),(1245,14315123807345938333762),(1246,98967590600828),(1247,120960977592474),(1248,96218006151322),(1249,6899906535768877908119),(1250,16309330098),(1251,113261912268854),(1252,12617998514),(1253,102816082550934),(1254,102816552321087),(1255,128658296356969),(1256,18136064257745605194104854),(1257,1094504467595583658),(1258,3416411),(1259,2842967),(1260,127008023109774),(1261,118211393167502),(1262,257522661258232982507863982102),(1263,13893157039),(1264,113811198836895),(1265,13893214350),(1266,8966135553749446967503),(1267,98967590600824),(1268,8486484121853924925523),(1269,8929260079443331440723),(1270,1612355193964904486),(1271,1040455773099507878),(1272,88521357131855),(1273,8633787858466026315806),(1274,37783396492988639789695036),(1275,1053905541636317280),(1276,1094498968963571890),(1277,116560246309013),(1278,1094498968359354550),(1279,981870487116439579),(1280,16309330130),(1281,113812004274351),(1282,232747236229651964539936358414),(1283,14351864157160289329175),(1284,8296213655892576266989453028089870),(1285,14430101705),(1286,14631010397),(1287,129206173802669),(1288,3383659),(1289,13892722763),(1290,101717040799896),(1291,792727553399988360),(1292,3468267135425726201894),(1293,8486484158686758821927),(1294,299616552599068435315392135216),(1295,8523413693780991590574),(1296,37783396497499386980827192),(1297,11474154062865580212238),(1298,8929061902373466046614),(1299,2028404386284037923462673126932486),(1300,3652689537967054798854),(1301,6862832853051513225232),(1302,13872496542762679066649),(1303,86869271273502),(1304,36574286205938771480215602),(1305,91277847263391892178780174),(1306,1711471770639171692),(1307,119309092487317),(1308,119308287082633),(1309,10671595662),(1310,13651153631026661179442),(1311,1053944579064004651),(1312,8929260061856581927062),(1313,783714856519598129),(1314,11437499272096421175334),(1315,37782879903070538155925530),(1316,87421510336535),(1317,13208332681418425950255),(1318,3121467),(1319,14020088509751603503133),(1320,2941239),(1321,837748699420827695),(1322,129207784259739),(1323,15772434587),(1324,725166957623975991),(1325,1058466322848465038),(1326,129207314800782),(1327,1058466318485553230),(1328,15772434575),(1329,1711436585663029308),(1330,125908511481958),(1331,1693419987257720888),(1332,27586958531725566733702461551460960173513735553030),(1333,119310770569368),(1334,96216797241383),(1335,1058448728581857422),(1336,93696215411453015573782569),(1337,117657408643158),(1338,5829873742162616893457),(1339,13651108582383788974135),(1340,11476926623),(1341,13825605710),(1342,113260503490638),(1343,87971601817745),(1344,96218408771726),(1345,8966135553749580988598),(1346,96218677321870),(1347,51513710277886982325783510540131491867),(1348,3416427),(1349,123315045737123898500644930),(1350,3948026603128125538351),(1351,977399330801049742),(1352,6678442016945235722380),(1353,927808051544481870),(1354,1711436585058926652),(1355,1094495120404332698),(1356,117657945710681),(1357,1040449725315760270),(1358,96768768606367),(1359,1026942225639637192),(1360,113813010899103),(1361,118211594494102),(1362,134704738697353),(1363,87971601817742),(1364,257522660594037598166517669910),(1365,779210707002671252),(1366,87971601793169),(1367,1094477526070542490),(1368,102815948423322),(1369,1044962121573064870),(1370,104576695564619044209549341),(1371,1094498968963555482),(1372,129207314800838),(1373,96218677125262),(1374,10588867999156358807584),(1375,120410617782426),(1376,86441406115155582617075737),(1377,133056142303399),(1378,109416789780675346681192522),(1379,37783396492988639521259576),(1380,3579091739248066805792),(1381,3468402267056396288026),(1382,3948017612972844769342),(1383,4612122917624525439038),(1384,2028466290842674116885172300431366),(1385,8412710711340798935190),(1386,14765744338),(1387,232759023588511171590498803726),(1388,1630371791766306890),(1389,109412682498185),(1390,10551947470165694996502),(1391,247615514129579597174357114886),(1392,63145672633752686771464434882573721647),(1393,1094503917235429559),(1394,86441664356061815668711446),(1395,60452784991338113027678348),(1396,1040449725517127830),(1397,12765709902292852490266),(1398,29319845736440270149648410),(1399,32039412254177977467813894),(1400,716156463458951310),(1401,968387730009694353),(1402,95667176087598),(1403,1099011914909311159),(1404,129206509232294),(1405,986376289995956366),(1406,133604757151925),(1407,106389936675054052161355801),(1408,1526756559844163590),(1409,28413114347620815381717014),(1410,27918057534),(1411,37782510954694209008042013),(1412,4612122917624927993888),(1413,4612208495364099768382),(1414,1855551773738893372),(1415,100067236364351),(1416,13893189791),(1417,14698537105),(1418,12765561280205473407007),(1419,972895731106570441),(1420,103916332564659),(1421,3468267141473241481242),(1422,14020088509751536091181),(1423,15772008494),(1424,117659421843502),(1425,13892845727),(1426,10201276503),(1427,3468267139824309649430),(1428,36573474423075646063656985),(1429,117570471193471488694116358),(1430,15975159621249294188566),(1431,8486475169637500305608),(1432,133605831114962),(1433,8486331036855090659496),(1434,9039940540592490430638),(1435,8966176092744169717970),(1436,127558852591655),(1437,1612355193965133894),(1438,240188176162233725026115518486),(1439,100617260703910),(1440,14698537135),(1441,3468267142023601274906),(1442,1062978719843983530),(1443,94904034426425421198606367),(1444,1058466873409683661),(1445,1072111691360620170398830813226),(1446,120410617757883),(1447,93694961032856553415655455),(1448,517249969341432039186687935647780430217282),(1449,102266258841655),(1450,15839617250),(1451,102816283861146),(1452,2535548817784198423396313035063302),(1453,1040450275608510671),(1454,133606502392039),(1455,1612380482799722594),(1456,87971601801366),(1457,10738720918),(1458,86441110967250403264249873),(1459,129204361674911),(1460,846817485871376203669716557846),(1461,3468267126628559306774),(1462,69288544881103632464085666617761267746),(1463,170157800717126471842226497721177003540511),(1464,309521584144417470195477839906),(1465,63145348290970495287153816260730904605),(1466,129207784677578),(1467,1094503917571113162),(1468,1058470171944542412),(1469,102816082641057),(1470,103370794952484059514847247),(1471,309517956149306867213540851746),(1472,252563344724350999822212415494),(1473,118761684885527),(1474,12765709898993713274909),(1475,103366642786331),(1476,810743601982406702),(1477,108211921663782136115421222),(1478,15436054633),(1479,14020088512500852416604),(1480,8929264583050610270409),(1481,1666456664482406450),(1482,12766097243746845032539),(1483,2028404386284037923464322595741730),(1484,1094504467595583690),(1485,1044962121573015718),(1486,129207382007995),(1487,129207382007965),(1488,1666456668710273139),(1489,120960977158287),(1490,6420183078717662928942),(1491,118761685434439),(1492,262474119626695491017844785186),(1493,1094495120404332701),(1494,70124486732194071539032209),(1495,534854176828931903333271257224),(1496,6604416315229221642287),(1497,127008761258150),(1498,16443408573),(1499,133053592027315),(1500,1089973926376063130),(1501,103366643761309),(1502,129205234262173),(1503,37783211944483109334401084),(1504,6369280803736156874078513518837819),(1505,136128068501605072126751667825461470355474),(1506,981863890114289680),(1507,129205167038618),(1508,916142128071780891859564265587),(1509,1094477526137757862),(1510,1026942225773822109),(1511,87971601793039),(1512,8560329705972183711912),(1513,977399330532155534),(1514,8929282601847367581903),(1515,247605539200129040543652315170),(1516,4280162592940142247998),(1517,65288783422205408773849233),(1518,8966176069101918019757),(1519,708130114515642441191771029529),(1520,282281160255261600157927047234),(1521,9003105606939157643476),(1522,73450729886136926427529384),(1523,856682920336854876226505072655),(1524,13097638680886774136866),(1525,13577871118370677768240),(1526,113810192195729),(1527,1044962122311327951),(1528,932333094467485841),(1529,1058466323519676623),(1530,127008291610831),(1531,32040223946947669793529928),(1532,14698537158),(1533,8412701696994047139994),(1534,6937391252185562137352696987500616),(1535,15772278926),(1536,15772434639),(1537,1058472920723677391),(1538,129207784292398),(1539,14020088512500852293692),(1540,8670753409704638783534),(1541,783714855579664412),(1542,128107534688406),(1543,13208413748962376736809),(1544,10551929453568162258958),(1545,52174511276858908223245567086349860904),(1546,15772278929),(1547,113812742193227),(1548,13893156879),(1549,783714852358438940),(1550,1026942225639629000),(1551,7342524800849396482188),(1552,932333094467453073),(1553,15638143153),(1554,309521584144417456451582492706),(1555,1693419986250702873),(1556,2028481146122887246488048064856098),(1557,104575551798932480008347677),(1558,8966176092744169619654),(1559,134706080940236),(1560,8153897781426429345824),(1561,100065222598710),(1562,1094503917571096746),(1563,12214460470),(1564,12550660253),(1565,73145620441881706022551584),(1566,1058448728716075162),(1567,37783396411922195216072729),(1568,96218408689806),(1569,14020088505352482938909),(1570,309521583849251543470790049826),(1571,12214992950),(1572,13893189807),(1573,123615100291544634567647238),(1574,14020088496554242416693),(1575,122407096840658888262115334),(1576,102816485294234),(1577,819754099772031030),(1578,986391685037899933),(1579,7969961829223346978968),(1580,133605831155925),(1581,1094503917571219669),(1582,113813011087535),(1583,1035927981598785678),(1584,124807925784691),(1585,113812742463647),(1586,1094478076094881962),(1587,851280396406726710),(1588,8596975459854200217740),(1589,1040428282691272873),(1590,1657391190574424112),(1591,94905289007702009469853725),(1592,101716369547318),(1593,86441553689108172293513230),(1594,37782879880552540019073050),(1595,1058470171944501402),(1596,3732416481538330180594455690862606),(1597,1896072624640639014),(1598,1089973926376104090),(1599,788217906391629969),(1600,10604380190),(1601,13060772240176380764199),(1602,12212194965348715659298),(1603,11812593830),(1604,1612345848116092966),(1605,1058470169796755610),(1606,118207567044679),(1607,13872514559911175979064),(1608,122406174417886809864421391),(1609,1040450275608436886),(1610,102816149790865),(1611,128108541436054),(1612,8929206034605448298646),(1613,102816283893914),(1614,120410080493661),(1615,13651113095330943262770),(1616,129207784546474),(1617,13825605729),(1618,102815075917974),(1619,28412671625756449282711574),(1620,13825605711),(1621,12617969311018801094687),(1622,7563957791726800871560),(1623,8523413693231168676009),(1624,13825720350),(1625,15369617505),(1626,13825916982),(1627,15436726374),(1628,7600896314770914394139),(1629,106390084249006641569333277),(1630,113260301656094),(1631,117661569392726),(1632,510084494751450432356372307983),(1633,1089968428347703312),(1634,1089970077414260850),(1635,837768498281513018),(1636,2454456317570733495200561041195033),(1637,96768768688283),(1638,12215107647),(1639,103366643802266),(1640,12416393279),(1641,846779546095444138),(1642,113262180704314),(1643,113260302041118),(1644,465521978694990563564387024926),(1645,810742502202261534),(1646,133605830893746),(1647,4929066278123741773621262914387994),(1648,309521584107551004197323767858),(1649,103371201321300480420937750),(1650,1094503917571063974),(1651,1094503917638443174),(1652,65289410570967669760229521),(1653,725166407935049756),(1654,85771571437596),(1655,85768417288283),(1656,37782510941183411468107802),(1657,12483428410),(1658,87421577068602),(1659,102264245854266),(1660,103372086783084842814472214),(1661,6862891440531216744481),(1662,119860592648282),(1663,702645111263797276),(1664,981868288160776281),(1665,11677319185),(1666,11678244910),(1667,6863008549519725232191),(1668,986391685037899935),(1669,224308023312483),(1670,282281160255261575416230772770),(1671,113259899002904),(1672,119857237205085),(1673,7139947984606808248101965163397137),(1674,1089984367642452046),(1675,133050571571297),(1676,8929278042715825545322),(1677,1089950282781990928),(1678,8929205985121787617370),(1679,846779545021571226),(1680,103366643679391),(1681,8929066404873380380826),(1682,846777896827822225),(1683,7600878270131204579382),(1684,8486321992267675230262),(1685,1094495120403939471),(1686,83572548182040),(1687,927825092631789585),(1688,927828394321387550),(1689,963883579619418198),(1690,6309349481992537489470),(1691,6494015110253986848910),(1692,1687696),(1693,1099011914909573335),(1694,1053929182612791326),(1695,104576031423286146071388186),(1696,990912328639144093),(1697,13355929156955920621615),(1698,981871586695684126),(1699,1094503917571219657),(1700,12618090910408166268950),(1701,5829855740962542395422),(1702,14362542169),(1703,1053910488633172043),(1704,7896134288640320413774),(1705,37783212025555599678210098),(1706,103365905481785),(1707,1058472916629209118),(1708,968376736504078478),(1709,8929061902373466046630),(1710,86871619870750),(1711,1040418382992457758),(1712,12282224793),(1713,1089988765688963158),(1714,128652524994657),(1715,8634098642579275219111),(1716,115459191160925),(1717,534855083523247076908274466960),(1718,7896026205551489368087),(1719,819754100107386934),(1720,65288783476248604570755208),(1721,7600878300365559554063),(1722,88520954486814),(1723,129207314825403),(1724,85770228736031),(1725,120406858768467),(1726,13208386729564038815782),(1727,113259362353249),(1728,927827294809759837),(1729,13355924648408021327914),(1730,1026922432148373672),(1731,124806986391724),(1732,224308023345251),(1733,833266548055834670),(1734,1035941172315086919),(1735,851281496925184150),(1736,1589839395119923260),(1737,13892935822),(1738,11812593819),(1739,127008760987814),(1740,9664659535),(1741,871572053092650589607825170464),(1742,299616551934913566875400273945),(1743,111612242813070),(1744,129206173704365),(1745,125357010673832),(1746,113812742463633),(1747,12550840498),(1748,968375087236792473),(1749,1094498966815842487),(1750,73450877442072918235619495),(1751,73450877460089516103991465),(1752,13651113095330339184727),(1753,73450729886136926427553966),(1754,16242221173),(1755,1089970077414260853),(1756,133054732566642),(1757,124806650757288),(1758,8412557571359201657000),(1759,981870489063325789),(1760,247606446115881703097323814946),(1761,819723859510845494),(1762,133051511119902),(1763,111613048217770),(1764,15052993570294521724994),(1765,1693419988130259000),(1766,1058449279075877039),(1767,103367622207080622914215958),(1768,1058470169931112618),(1769,129207784562875),(1770,309521584107551009145864208432),(1771,129207784317098),(1772,711647909250457630),(1773,6126015639875800311292665824362536),(1774,601692660903768064224295092250),(1775,1695915),(1776,69823878640316744065187990),(1777,391226835589217649929698639902),(1778,4612231017210392854588),(1779,127005338452137),(1780,7600770183740147687454),(1781,511805451490984385436834557390216818393122),(1782,93695994050526330485137430),(1783,133605361377451),(1784,819743103312715800),(1785,109415424415394409770483819),(1786,120410617364623),(1787,810742502202212376),(1788,1053941280395296874),(1789,1094473677444317352),(1790,8965950886371300622508),(1791,927840490828922958),(1792,8486430115490425069607),(1793,102266259095598),(1794,981870484633411611),(1795,5801308935653081399160779732934670),(1796,981897975645864011),(1797,102266795712559),(1798,1035927981665935528),(1799,96768768655403),(1800,963870386016215063),(1801,8633913996085943459883),(1802,118761685925911),(1803,56220658967264800935460896),(1804,684626314707345437),(1805,711654509138894875),(1806,6862891406993494630427),(1807,69518842685763405895426071),(1808,264946673646399610962649014289),(1809,98967590600800),(1810,1035926881885814886),(1811,896335087443214807461178212459),(1812,8486331036854822174771),(1813,8966144560948835467414),(1814,247616118481759394950677676038),(1815,8966176068552027988146),(1816,1094498966547349654),(1817,93694038682141518159069203),(1818,1711436585662644269),(1819,129204428857486),(1820,129207784308911),(1821,14905496164052754554914),(1822,927794302950825999),(1823,232756605441688001758707834902),(1824,16443654361),(1825,539805937133561809179447034001),(1826,129666223359703027364331542),(1827,10603716655),(1828,6125867125761139547940346212507662),(1829,13356005718149585920047),(1830,56826413437437686773571754),(1831,133603213631661),(1832,927841589534507071),(1833,1099011913835569335),(1834,1067448230181216398),(1835,127008760987687),(1836,6936696433977169379421),(1837,708130114515606412944642097169),(1838,5801001906877113450976767297970193),(1839,8215316761691995404733564278341698),(1840,3383358),(1841,129207784661162),(1842,94904624722236330264117295),(1843,6309209845661721550886),(1844,101166882226237),(1845,13356375050705580163179),(1846,122408351372412926619615298),(1847,6126025544605040431963892701560870),(1848,13893157009),(1849,123617129618052973334986786),(1850,37783175096035906192629802),(1851,127005875372207),(1852,455617246281534447521607442458),(1853,222109000056931),(1854,1914089222441812010),(1855,2535600817310809674953263623241762),(1856,15053106169082507141186),(1857,10847144907794660253719),(1858,34760565381074806249078826),(1859,86441553765684210439553055),(1860,27716730939),(1861,5801224763890659275689838405476366),(1862,411108622873759456144543012968088306180110),(1863,65288746582760457151651976),(1864,65590129361330985631858828),(1865,129204495949967),(1866,1089956879851757596),(1867,119854821285981),(1868,103366643802269),(1869,127558852329543),(1870,1540282755446235158),(1871,113811198918825),(1872,14020088509750865256508),(1873,1058458625931321514),(1874,128656685744225),(1875,108202661326189092844003375),(1876,1089984369185931361),(1877,104576695600647841765384221),(1878,15369109601),(1879,56524034381553794188181601),(1880,13825441889),(1881,6715326495140123959319),(1882,708130115142863273691581767702),(1883,5801001905668814834171443130130457),(1884,1967626492090249233019706968113183),(1885,31133308122215975332732942),(1886,40212311225526804163940967589458739231),(1887,15369650290),(1888,104576695519583047935803407),(1889,806196014372839450),(1890,73148535320217816925634729),(1891,206716307021912),(1892,8043744286519219970071),(1893,3579091738697572794394),(1894,720655664502898737),(1895,103366643785882),(1896,66497856833787026402918545),(1897,53198971783200660266270860),(1898,792721505884709000),(1899,55919313131750608111542412),(1900,55009703870691875865673760),(1901,6863008500583537827867),(1902,828762948092739721),(1903,4421862428525412149074347853873183),(1904,1094492919233421465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232771c4251515 0x288c1714ee580c6 0x3b9e2b685449447 0x3c2774c2930d51) (w 0x6ec50c4eeb802e 0x3bbe1cc85669ddb 0x802778c2a10669 0x16a443e4ef383ba)) (q (w 0xa4c22185d29deb 0x235427b889e9def 0x6ec05682e09df3 0x3bf6214887e9df7) (w 0xd3276ecedd01f1 0x19441834eff95d6 0x13b627884ec8ca3 0x572780c3851859))) (q (q (w 0x82c5a34f039656 0x35240a784da968f 0x5dc3dd4f058886 0x3c260e28d7c9e0f) (w 0x16c0bb810102b1 0x215443e87ed0f9a 0x16c0bb8e069e17 0x212c43987e30f86)) (q (w 0x214c6e588589e1b 0x7e40f685709e1f 0x5dc0be876a9e23 0x3c560eb8d969e27) (w 0x236c3e88c6f1145 0x3c32637c85911a6 0x5f43ba4c7398e6 0x3c666bc87f29e2f)))) (q (q (q (w 0x2ebe0658baf1b51 0x3c6e0d781b3050d 0x29d67898a750ed9 0x3c76423805b0fb5) (w 0x2d9278fc2770ef1 0x64c3e287e50202 0x6e25b2c1710332 0x5dc5724f218ab2)) (q (w 0x31ce63987ba9e47 0x5d43e24e079c0e 0x17062e088489e4b 0x3972793c53b1a85) (w 0x18c458a8bc502fa 0x12ac4a04f298dea 0x1da41418df69e57 0x1e3a796c17d02f6))) (q (q (w 0x1eca797c17b02ee 0x3cc679787910302 0x3cce3ce84bd1101 0x391c7034f358852) (w 0x3cde0cd8ca29c0f 0x3ce63ba8e870ef9 0x3cee451810d10b1 0x216279ec89b0371)) (q (w 0x3a2c12e4f3f897a 0x1e2c25e87689d17 0x3d0629b8f330856 0x38643c781850ed5) (w 0x30d411f8b989c33 0x1ec425e88da9e87 0x1f6c78e8c729e8b 0x3cfe79f879898e7))))) (q (q (q (q (w 0x220a7a3c5050fa1 0x35fa7a4c7bf0a0a 0x2f126bfc53709ee 0x13dc7a24f4b886e) (w 0x3d1c46d4f4d9e82 0x35fe7a68d7e9e8f 0x396e3bd8e5b0fc1 0x1e427a6cf350a6d)) (q (w 0x1da27a7c17d030a 0x3d467a7876d02f6 0x220a7a9c4291bfd 0x17142148f559dea) (w 0x3d660ca8ca29eaf 0x1efa7adc2e51b2d 0x33127aec79d0302 0x10a47ae4f5f958e))) (q (q (w 0x1ffc16988a09ec3 0x218445187c3114a 0x220c77a86149ec7 0x224c6b186129ecb) (w 0x12040544d63912a 0x2b727b3c141028e 0xbba7b4c4f7157a 0x4245ac4f6b81a2)) (q (w 0x24345b5843300ae 0x3db642e87fb10ee 0x3dbe37d8e47121d 0x66c7b8c28306e5) (w 0x3dd61aa8cc49ee7 0x1d845b589a116d1 0x2df27bbc0b516d3 0x2df63b0890d1342)))) (q (q (q (w 0x23d458585bd0c01 0xd5479e4f798ec2 0x3da44394f7b86ae 0x10a443d4f69908e) (w 0x329c65c8b6a9efb 0x13c47bb4f7f9c8e 0x3dde256817b1592 0x2b8a265c46b0995)) (q (w 0xd445ee4f818a86 0x3dde7238f769f07 0x3ac45848ca710e5 0x2df405a84ad02f6) (w 0x12b40bd8e471eee 0xdf45994f77816a 0x74c06882f09f0b 0x13bc2eb8b749f0f))) (q (q (w 0x3b142a34b7589d6 0xbac4fc4f89835e 0x150c6cb8b3712ba 0x3d327c5c4571402) (w 0x3f42788157120a 0xfac5ba890589ca 0x3e2c59983ad015a 0x3ddc72381c708ae)) (q (w 0x3e3612780d702f6 0x1462482c90509dd 0x21c651819b08f2 0xa456a8aa51946) (w 0x241446e83e1005e 0x177c2ee80ad0ada 0x115c72382ef05da 0x55c02d8cb88a33)))))) (q (q (q (q (q (w 0x1c1c5e6865302b6 0xbac2b98f4d074e 0x2b5471583bf09e2 0x280472389050066) (w 0x316459843bf88ae 0xbc428b84a10ada 0x115c28c83bf015a 0xe1c23d8b2e877f)) (q (w 0x151469d8b310a33 0x3e340e38457077e 0x35c0bd8f771c8e 0x316662c84cc954b) (w 0xeb228cc5190b0d 0x146628c85dd05ce 0x3e362c3847f15a9 0x1394126840315a5))) (q (q (w 0x38ac6f78033004a 0x17642ee8dbb05ce 0xd9c22b8a011f1a 0x2a9418481c706da) (w 0x2412272cf771c8e 0x2cc40568ab70066 0x3e367bb8cbe954b 0x6b42a18def06bd)) (q (w 0x2b41f589049f1f 0x241622b8f8f075a 0xefc2a28aa50759 0xc347c68457120a) (w 0x5ec06b8e4709ca 0xf9449a8a9689cb 0x15144f28b30954b 0x279622b8aa517ea)))) (q (q (q (w 0x13967bb84e50a3e 0x194c6398add1e19 0x13dc3624aa58e0e 0x1b1679e89bd198e) (w 0x391c5068aa51e99 0x31ce13b8f38954b 0x1bc47038be71e19 0x3d3438386fb0ca6)) (q (w 0x2f9e7238a0d154a 0x2d12703cf370295 0x87470385130806 0x1b125a2c3570082) (w 0x3cf46ff8df907a2 0x22946808d128d8b 0x344e7a08d7f178a 0x261437d8aff18dd))) (q (q (w 0x31be506864b0c92 0x13dc08684bd15d9 0x3cf44de8cc713ce 0x66c5734d7f82f6) (w 0x144c1c28ca30506 0x3c046174ae79c0e 0x114c17785db0932 0x2d12617c5590a86)) (q (w 0x30bc14f81b90152 0x114c2a18b550ab2 0x1544838d12968b 0x3ccc7b449079c8e) (w 0xd543624f019106 0x38fc138837306ae 0x6ec483819b1e02 0x1b1617782ed015a))))) (q (q (q (q (w 0x2a41ab804115cd 0x2d14362829f1afe 0x2f9c7bb8cbf08a6 0x35c0bd84e50872) (w 0x15cc0228c6895cf 0xbcc0568499120e 0x381c1c2851285e7 0x15b424f8041099a)) (q (w 0x2a466e82f305d2 0x3d6a174c4530612 0xd9c6bf82e90bae 0x2b9c184836f06da) (w 0x32fc06b843917ce 0xba60bd8f7709ca 0x2b42a186c51549 0x365a179c2ef0bbe))) (q (q (w 0x2cdc2a1895d05d6 0x2d161ab8f7295cf 0xbc4703c56d0941 0x2a945a289069c7f) (w 0x38fc1d38c589e1b 0x3c3405684a1093a 0x2804179829f0372 0x2654046890685e7)) (q (w 0x842db849d015a 0x161c1c3838b08f6 0x280466e85dd0a86 0x26540468ca28b0f) (w 0x2b6c266838b0b6e 0x2b9c250849d074e 0xdb41b3858705ce 0x2804179830906de)))) (q (q (q (w 0x139465f80d705d2 0x328a174c17b1eee 0x35c5f38d7f168a 0x2b478642f382f6) (w 0x10e450083ad0372 0x93c599829f05e6 0x3ddc2728cbf01ae 0x932179c2e902f6)) (q (w 0x390c018802b1caa 0x35fc0548ca3008a 0x35c21c845317ce 0x5ec7bb84e5197e) (w 0xd9c1b6836f0612 0xba4179851905e6 0x3c02174cf77197e 0x74c17880ad0852))) (q (q (w 0x66c76a42f3861a 0x2cfc0f88aa50a33 0x26222c3c907050a 0x3f4192885b09ee) (w 0x114c23e8b2e932b 0x26540a180a9070e 0x66c01d83730676 0xa247a68aa509e2)) (q (w 0x19244c286fb0b0e 0xa1402d815b0c96 0x391c05689071e02 0x2a6179830d035e) (w 0x194c12e8c731e3d 0x15468987070d0e 0x10e45f385191c8e 0xeb40dd81f103da))))))) (q (q (q (q (q (q (w 0xbcc18680a905e2 0x35c65f82e90153 0xba62728f7702f6 0x1e1a179cf4b0a6d) (w 0x1443be8775168e 0x1c1c329863302b6 0x434452447d85e6 0x12f44a0451990b6)) (q (w 0x11f60bd847d0b0f 0x241e79f8f2319fd 0x26565068c6f1592 0x2a9612789311665) (w 0x2b9e5ff804b1219 0x5ec552828908fa 0x1394174851f015a 0x39c2552ce471eee))) (q (q (w 0xf40444be78752 0x28040dc828318b3 0x18c738849915b6 0x2a945f38b33053e) (w 0xba428f80d7049e 0x1d4c24f4aa59eee 0xea453285d718df 0x764639c55d15d2)) (q (w 0x147c55282ef05e2 0x2a961748f77049e 0x5ec06b8e471329 0x32fe2c382f2932b) (w 0x13940bd8e470eb6 0x35fc21c8a009e03 0xf1424f4d7f8372 0x3162010c02103f6)))) (q (q (q (w 0x14da0fdc02100c6 0x1bec0a48587141a 0x1774324848308fe 0xe8c24c815b0722) (w 0x2ffc16489350096 0x168412580ad02f6 0x15141f4821d1d46 0x2120a4c5551262)) (q (w 0x39c4031803d15b6 0xb9c66e8dfd0292 0xdb41b7830901ae 0x150c340414986ce) (w 0x283456444839c62 0x18c01e80848b0f 0x3c0406b8d7f0042 0x71c1b7836d0292))) (q (q (w 0x3ddc7238aa50612 0x1dd20a4c2e909ca 0x55c028877d021a 0x5ec5734aa582b6) (w 0x2b9e72380ad05d2 0x168424e8a6b0b75 0x2ffc600802d0bae 0xbbc1f482c90746)) (q (w 0x6b417480d715ce 0x391c0e38149061a 0x36b459f4a6b9eee 0xec0454ae7835e) (w 0xa1403189950336 0xba427280ad08fa 0x29ac57382891c8e 0x18c4c6447d8292))))) (q (q (q (q (w 0x282c2a28f0112ba 0x29ac573847d18e6 0xba40a481b1038e 0x37f20a4cf771c8e) (w 0x2ffc65142e98612 0x94015808508fb 0x272447f81f106d6 0x2f2c7c08b331b66)) (q (w 0x13961518f8305d2 0x369c4cc8e4f1b75 0xc346d7498d8546 0x13944c6cda7131a) (w 0x52612781490546 0x2656282810118e9 0x279a535c0631535 0x1bda62cc9bd1ebe))) (q (q (w 0x12f462c46f786ae 0x2443e84d7f93ce 0x21b440588c111b6 0x10a47a44dad90b2) (w 0x2b1c4414dfd8a6e 0x29946374ea390fe 0x24043e54c6f8752 0x82c46a4f019d2a)) (q (w 0x24c46514f0d90b6 0x3d1c5cf88a29e3f 0x2e7e46d84f109ee 0x2204535c3e914d5) (w 0x3db44414f378852 0x2f9c79cc429108e 0x3cdc7b784bd0a6e 0x3c7e0bd8e471e3e)))) (q (q (q (w 0x12c02d89d91101 0x252e1278a3f1296 0x391c7b78f390a6d 0x24b45fa8b909e6f) (w 0x15741d48a650ea6 0x1d4c25e8f368ea7 0x15246cb81bb1296 0x2b40bd8e471e3e)) (q (w 0x10cc25a86c6925b 0x2b2402b8c4b085e 0x23045cf890d16d6 0x5ec42c886d1016) (w 0x12f46008f369297 0x151c0bd8e471296 0x234c51f8e749297 0x216446d88d7119a))) (q (q (w 0x3ce601d80869e3f 0x35a42748cbf0336 0x25ec20e849915b6 0x2424278804b01fa) (w 0x3cdc564890d16d6 0x24b44a58f1f097a 0x5ec06b824f015a 0x3ddc72381c70292)) (q (w 0x228c0868cf0925b 0x2ba41d484391572 0x252e0bd84291102 0x128c24f83a91e69) (w 0x35c42c88db1296 0x21745ac88829297 0x10a421988770ff6 0x2c43ad8b598a6e)))))) (q (q (q (q (q (w 0x33c60bd8f37015e 0x71c496894b097a 0x11724a5ce471eee 0xea424f84711572) (w 0x71c0a4894b15d2 0x11c64968f771c8e 0x31ba4a5ce4719e1 0x3cd44a54c6f8aba)) (q (w 0x35c238854918de 0x3ddc72381c70292 0x93c5204471925a 0x11c6238892d0292) (w 0x3c9a496c1af1d89 0x1e243c687750b52 0x66c60f4cf18f0e 0x13a46b48029197e))) (q (q (w 0x3f420e841b0932 0x2b40ad81570096 0x13c40bd80d71c8e 0x2b24318897b1482) (w 0x391c0e3894b1212 0xc344968f7702f6 0x252e127814908e2 0x9c12f8bff1981)) (q (w 0x3c7c1af8203005a 0x7c40f686190d0e 0x252c25e8d5b0376 0x6b41868f89125a) (w 0x391c1278471035e 0x329c44044718292 0x32fe6538ea29297 0x2202660c29d1b4d)))) (q (q (q (w 0x283455e4da79d46 0x2f1c07e812302ae 0x2af60568dbb168a 0xbac4e482251ba1) (w 0x2af66608abd1b2e 0x27226e8cca71bfd 0x365c1758dd106a2 0x391c55e85491982)) (q (w 0x272255ec0ad1946 0x2af655e836705ce 0x37465e38dbb1915 0x169456186cd1c7d) (w 0x8946e881230066 0x1b3617782f1053a 0x9340918c990b6d 0xa0c10c803d1562))) (q (q (w 0x1b346518f5306a2 0x369a2dbc2ef053a 0x16dc64cc2f50852 0x11c472381c7157a) (w 0x35c0bd8f770292 0x2a6c0158dd08b6f 0x152466083e9044a 0x16dc55ec1c70ea6)) (q (w 0x11c40a48f771c8e 0x2f1c10d8a548b6f 0x369e07e8b6a94ab 0x3d4c1a88e3f9d9e) (w 0x32fa751c0ad053a 0x252c7518b3305ea 0x11c40bd8e47015a 0x32fe12785b70292))))) (q (q (q (q (w 0x93c751c1d905e1 0x5247238cbf1932 0x240445b4c998b6e 0xa744f38dbd1b6e) (w 0x246468d8900997f 0x249445b4ec58f16 0xa744f38dbd1b6e 0xd440568e3e9e4f)) (q (w 0x2ccc7938ea31c7f 0x1cfc0fd8ec49e6f 0x35fc71f890f086e 0x3cdc17a830906da) (w 0x93c2db8c99038e 0x3ddc0bd80d71c8e 0x14da0fdc4710292 0x28322dbc5051b22))) (q (q (w 0x66c1b949bf937e 0x1d6c6fe4c9986a6 0x328c1428c990eb7 0x179c2a44d7f9c8e) (w 0x74c6bf8d9191d6 0xc346bf4e3f861a 0x3cde0bd847103f6 0x12641428c991ad1)) (q (w 0x12c028841d1d8a 0x2dac486873f01fa 0xc340568ac9121e 0x3b1401480889e83) (w 0x3d7e02580510836 0x80c19b8353137d 0x1cfc49a8f5f04be 0x186448784f10d0e)))) (q (q (q (w 0x6ec0f881ed1592 0x38fc79b8f4105e2 0x391c0fd830d038e 0x11c40a48f7702f6) (w 0x10441f8869683f7 0x2bc058849f0726 0x3ccc4a5805b015a 0x12ec25a84a302f6)) (q (w 0x202c43680d71a9a 0x3cd24a5c4bd1182 0x127a4dfc1fb01ae 0x2af44df4e3f8752) (w 0x3ddc23881491c8e 0x159c217858e937f 0x14ec2d4859504ae 0x3cce112835e957b))) (q (q (w 0x15c55e88d314aa 0x2a2446080ad121a 0x10243b08713160a 0x14ec52a88d2957b) (w 0x1a041448dbd0ba6 0x252c55e849d0872 0x242458286dd0e62 0x353447888c311ae)) (q (w 0x93c4df85471e8a 0x5240bd80d71c8e 0x12ec25a84a308e2 0x1a067bb81fb097a) (w 0x35342148d911101 0x8942d249bf83a6 0x17546e988d29b23 0x127c17883930376)))))))) (q (q (q (q (q (q (q (w 0x242436e894b157a 0x3d146a688f111ae 0x1a0418689bf0a8e 0x128c25a84bb097a) (w 0x391c0a4847103f6 0x5267bb817b01ae 0x21ca0fdc90f12f1 0x55c02d8f1d021a)) (q (w 0x7ea238ce4702b6 0x66c0a244b58af2 0x1a061428f848977 0x252e29f827317d1) (w 0x33724bcc1491979 0x12f43f849bf9eb6 0x183c1a18e7e957b 0x26cc7258961152a))) (q (q (w 0x1c0437e8a110e56 0x1c062d485370df6 0x140c2808be10e69 0x124c3f6820b0e02) (w 0x1f9c3ea87dd0b8e 0x2f862ae87f10fe6 0x2dfc30883430355 0x10cc280874f1cda)) (q (w 0x2b2448783030602 0x1f543ee8a2f158e 0x1fc425e87f30fce 0x39b413981aa9ba7) (w 0x10cc392830318da 0x243c0fd85eb0c12 0x1fac2bc89251592 0x391c6e987ef17c2)))) (q (q (q (w 0x1fcc3f387d50fba 0x376a5f0c7f1097a 0x1c34335862b04e6 0x1d3c29f896112be) (w 0x243c39a86870e4a 0x1fb42d4820b0c32 0x391c16885c70926 0x1fc43f987e70faa)) (q (w 0x14cc7bc44938aba 0x124c3f78a2f0cd7 0x1fc425e87f31c8e 0x374e0a487db17c2) (w 0x39fe599829f19b5 0x2d5429c894d1675 0x2b9a79ac93b0b76 0xcec79a87ed1762))) (q (q (w 0x18c73f828506e6 0x1c4c17a87ef168a 0x24943b081fb145e 0x1db46e987eb0af2) (w 0x2f840b88f311e9e 0x93c4bc87f1097a 0x5243ed80d71c8e 0x10bc21984ca92f3)) (q (w 0x243c56489250e7e 0x13544e444cb8af2 0x8b46ed4be18546 0x6ac308866904e6) (w 0x10cc2808e6d16fe 0xc0c18086870e9e 0x2b1c30c890f1592 0xb446ae87f1145e))))) (q (q (q (q (w 0x1f543ee80d71c8e 0x25e45f087ef0fce 0x1f762ae81490fe6 0xdcc6e9c37d1391) (w 0x3d3c1a9876d1bb7 0x35c3ee81711e62 0x1f764bc81490fd2 0x2af43f88a2f1249)) (q (w 0x2f843f787dd0fd6 0x1f760a489791c8e 0x252429c8d350fd9 0x2b1c3f78dab1f02) (w 0x336c1a882f51c8e 0x12f44bc830d0612 0x5243f987dd0fe2 0x2f742a28daa957b))) (q (q (w 0x2af456387ef17bb 0x336c3f88351097a 0x1f7417a8309061a 0x25e40a48e470fe6) (w 0x1f7621b878c8293 0x25e66fb83551e61 0xbbc2ef8c2f01a1 0x150c6fb8b55053e)) (q (w 0x1e3c1448090957b 0x2af40d98b451332 0x1e942a184370ed2 0x1ec43cc879b0f26) (w 0x3dac4f283be985f 0x2d143d08df7053e 0x1c043b4878f09ee 0x30bc3d58437132a)))) (q (q (q (w 0x1e643c987a50aba 0x27960a487af0f62 0x3e1c47589050151 0x2a60e98e470a86) (w 0xdcc475c33b1519 0x10dc3b482850336 0x2443c780a90f56 0x27940e982ed0512)) (q (w 0x1ec43cd87930f4a 0x3bb2054c1490f32 0x1eac13882ed0416 0x37dc55e8373053e) (w 0x5243cc8e4712f2 0x24167988b4502e2 0xd7c2b8802718d1 0x1eaa4bcc1d30a86))) (q (q (w 0xa2419d8979151a 0x74c14282ed06e6 0x3cc43b48b45120a 0x1e64054817102fa) (w 0x1bdc1b940a98292 0x3b840e849798332 0x16ec0dc8c01070a 0x34920e8c5590a86)) (q (w 0x3d0c1f48ca30506 0x150c5aa81d10492 0x2af675681b893cb 0x2b4617cb7d1945) (w 0x3b8414f851f05de 0x4640a34c699c8e 0x1c04692c4f11e96 0x1e343ba87810ede)))))) (q (q (q (q (q (w 0xd5c02084370f0e 0x1dd269ac55d0332 0x1e1c3b5878d132a 0x31a455e8d35086e) (w 0x31a605489e51282 0xd5401d8c310295 0xeaa69ac19d014a 0x46469d84eb07ce)) (q (w 0x1c0427884f71136 0x152c2ab88030ade 0x37e40dc83890ab6 0x279c6dd8cc7137a) (w 0x1f421c4c55d1a6a 0x3dfa1d5c8d3132a 0x2b4380ce4716fa 0x3b8414f851f05de))) (q (q (w 0x6e44ca87c89a6b 0x34d466389bd1bf2 0x2a44f28e470712 0x18c5ac438998d2) (w 0x25ec05e80c30116 0x2d6672389090e02 0x194c3198e651e15 0x2f9c1448dfd0e0e)) (q (w 0x391c5ac81c71b52 0xcec01e8b4513ca 0x6741c4828306e6 0x1eea69ac0a918d2) (w 0x279469a88550b6e 0xa0c1b9833b168a 0x2a4634819d0712 0x2f9c4bd8dfc8b6f)))) (q (q (q (w 0x2d6419381c70d5a 0x23543e9820b0202 0xdcc19d85b710b6 0xe245a28283007a) (w 0x391c4f28c69033a 0x9141b943898152 0x150c5aa81d10492 0x286429c8e5683a3)) (q (w 0x328a2dbc20b0e6a 0x9c42db46ad98e6 0x1e343ba878312f2 0x5f47238f130f0e) (w 0x183a634c17103a2 0x178427882590cfa 0xbb4167814b0376 0x2941aa803b04e2))) (q (q (w 0x279c4bc85a9053e 0x93c4618a3f11a6 0x3bb41764259968a 0x3de233ec29f04e2) (w 0xb3c0a585e109e2 0x37e414f80a51a6b 0x36ae13883690b6e 0x22ec19d8bb11331)) (q (w 0x25e41b981b70aaa 0x96401d81d11b56 0x34d25d8c1d1168a 0x331c14f80a506aa) (w 0x2d140e882591762 0x82c33e4bb18076 0x216c46a89bd12f2 0x7445a28bb1118e))))) (q (q (q (q (w 0x1cd413a894a8cfb 0x171c2ae82ad0b6e 0xa24570494b8416 0x2c14546874f1512) (w 0xdcc19d8ae1921e 0x252c0dc82831763 0x1ed43e387c90b52 0x19f478c87cd0f76)) (q (w 0x5c40bb81d118d2 0xe260548e470712 0x19f62a18c01195d 0x3b524a5ce47185d) (w 0xd641b94c2f8332 0xa14617819d18d3 0x6b40d7894b002e 0x252e065851f015a))) (q (q (w 0x14fc1a1833f17d1 0x1dbc1058735151a 0x1e343c387750f02 0x23c01d835897d3) (w 0x2fa400b828506e6 0x19f44a5817102fa 0xbc417680cb0512 0x6bc0d681df03a6)) (q (w 0x15742e380a90712 0x391c2e08e5a8153 0xa3c2d485e48713 0x170618281a912be) (w 0x16042c18e6d0d46 0x1cfc3a787310c02 0x2b1c4878b051ef2 0x1ec43d687af0bc6)))) (q (q (q (w 0x1e943c9879b0f32 0x328c55c82f29297 0x375c561890f0df6 0xa1c78d82391ab6) (w 0x2b45b54ac3849e 0x51404180fd01e2 0x30047a94be98296 0x13c45f480a51b76)) (q (w 0xdcc5618b451592 0x2d52561c199125a 0xd5c617cdbb1e42 0x24b45618caf86aa) (w 0x5242ae80a91296 0x152561c2d11c8e 0x263c5e2825d07ca 0x178c1e181bb1ef2))) (q (q (w 0x1e343ba8da11ab6 0xa1c78d87890f16 0x34d61388e47049e 0x147a6d5c06314b9) (w 0x2c5478283c91256 0x10a44408dab1146 0x242437786f5173e 0x21fa58ac85911ae)) (q (w 0x3de42f18e57926a 0x24d44414e5b8852 0x50427884291cb6 0x29458a803b0296) (w 0xdcc561817d1a6a 0x15744a58199195e 0x24b41688e470292 0x399c6eb4b158152))))))) (q (q (q (q (q (q (w 0x2c546ad8dbb0376 0xdcc1388d35168a 0x252c0cc892d195e 0x391c0a4855d0152) (w 0x2b0e561817d05a2 0x1e3468d85051ef1 0x2b2258ac4370ed6 0x391c53a8b151e8e)) (q (w 0x1bec6d58dfc962b 0x391c5648a0d121e 0x34d60548ac3162a 0x3c643e88e950cd5) (w 0x2a45618d3502ee 0x1c0428f466b9c8e 0xafc6c78da9015a 0x2b0e14785e48e03))) (q (q (w 0xa1c56482431a49 0x331a121c24f1c8e 0x2fa40528df90416 0x2d145648a1909e2) (w 0x6ec1b982710486 0x24b433585491b2e 0x1574054894b0332 0x90e1688e470292)) (q (w 0x37e46db87511379 0x349619d835506ae 0x2a4335892d0486 0x16dc3c342439c8e) (w 0x185a69ac78d0eea 0x363e05285331cb6 0x363c6fc85b7198d 0x28fc69a8b451e1a)))) (q (q (q (w 0x93c1b982711432 0x24b42a48d970376 0x90c692817d0332 0x1574054894b125a) (w 0x19ac1688e470292 0x1f342db87ba8487 0x349650c8f0d0a0a 0x22c025858d1449)) (q (w 0xdcc3808359048e 0x6ec5648d2504e2 0x67449685491b2e 0x252c3358243162a) (w 0x391c0a4855d0152 0x28d41b9470185a2 0x16dc48782710e9e 0x1f343dd8e950b52))) (q (q (w 0x1c040bb8f190fa2 0x19ac1218b15033a 0xb44054892d1296 0x2a62ae81491c8e) (w 0x3a32121c0cb1ad5 0x1b0a335c17d00a2 0x34b2380c64b130a 0x14d47a64a258292)) (q (w 0x243c37d852f0bce 0x14be0548e471a9a 0x19f42f3c0cb05e1 0x28d60e8867d83a6) (w 0x12ac3c580511355 0x356c0dd82430a3e 0x32bc1b982711e36 0x26ae0cc84a3049e))))) (q (q (q (q (w 0x2fa400c8bcd1dbd 0x2946b880cb0a3e 0x230c42c89e70616 0x24b45a28caf06e6) (w 0xaa2185c199146a 0x32c6d480f5014a 0x12ac29a830a9a4b 0x24b44d58d250a3e)) (q (w 0xc2e2518199146a 0x19f6297867d13c9 0xaa400f82c101ed 0x32c6d4849f074e) (w 0x250425581c71357 0x391c054852f0946 0x39e233ec67d125a 0x21643e88dad0202))) (q (q (w 0x3d423b89fa93cb 0x27ee0658da9093a 0x12ac3e8817713c9 0x19f40ce89fb0a3e) (w 0x128c723852f0616 0x7c5d7430b8152 0x74c12183a70332 0x1274178849f08a6)) (q (w 0x12ac6968a730196 0x1b12121c4a31282 0x37dc48283bf053e 0x33fc5a28d4d17ce) (w 0x1ec43d58799132a 0x52418580a90486 0xdcc14488ea877f 0x66c1df828515ce)))) (q (q (q (w 0x1ec43d5899519fe 0x2a418582430f32 0x96446d43bf8292 0x1b5c5a34259833a) (w 0x3cf402d83d10822 0x37e46638dff0726 0x2f9c24f85170512 0x147c0658da91dc2)) (q (w 0x2d1425182590956 0x18c25588e084b3 0xa1406580850a3e 0xec12c8311002e) (w 0x216212cc19d0946 0x2122188c8db0756 0x223c3e08895132a 0xeae4fd83110956))) (q (q (w 0x90c1df819d04b2 0x2a425181491c8e 0x26ac53942438616 0x128c4a08d2d0956) (w 0x39b43ab4259925a 0x2c2c13a82730e9e 0x12e42f185b7121e 0x1eac3d787ad0b52)) (q (w 0x1e4c3cd87990f62 0xdca1dfce470f4a 0x28641aa852f84e2 0x12ac0dd8a3f13ce) (w 0x2d14692851f1b2e 0x1524496824f0946 0xefc0ce83ab033a 0xc2c121892d04b2)))))) (q (q (q (q (q (w 0x52472380a90946 0x90e0658a408153 0xbca12cc0cb1d45 0x243c65186fb07ca) (w 0x24d427582f28617 0x2b2465186fb09e2 0x1df2185c30b121e 0xeae1e483e51e52)) (q (w 0xa7c1b98da10371 0x8da1dfcb33195e 0x8141a182730b62 0x1a8431c865d0072) (w 0xeac1df81df060a 0x10a42f58779085e 0x7ec4878909124a 0x1e2c3c687750af2))) (q (q (w 0x1e143c0876f0f06 0x391c168830b02fa 0x664093824f0292 0x147a185c0a9144a) (w 0x93c12c83ab9e56 0x3b7406583aa877f 0x66418584a3077e 0x1daa185c0a9144a)) (q (w 0x10dc564878d0a0a 0xc2c7238a750757 0x12ac12c81c6877f 0x18e659982891b5a) (w 0xbc422981f1175d 0x279233ec0cb093a 0x18e433e851f0956 0xc2c53a83bf0946)))) (q (q (q (w 0x2a45128e47049e 0xa1c11c8dd68617 0x1de21dfccaf06e6 0x19ac12f8bff00b6) (w 0xd7c0dd8203005a 0xefc0d781ad1ab6 0x151c5128b150332 0x186434389090c62)) (q (w 0x93c054830b1c8e 0x29d479583888d8b 0x1e2c101866a8713 0x6b4255835f0cd7) (w 0xe240cc83bf0a3e 0x18c434386c50486 0xc2c2a389090c32 0x2a45128e47049e))) (q (q (w 0x2ccc14f8df68617 0x1a8421983828d8b 0x7ec2f485eb060a 0x15e4217873f1202) (w 0xfac5d546d7921e 0x1b5c3d08d4d0eaf 0xa141b9833b133a 0x2d140cd86c503be)) (q (w 0x2c143cd87a505a2 0x1ebc3d486190c66 0x2444a88f228f07 0x1e4c3d28f2f0f1e) (w 0x1af438248eb8f36 0x178c49286030966 0x1e0c2a387ad0af2 0x1cfc3a7863111d6))))) (q (q (q (q (w 0x1ea448789090e4a 0x1e6c3cc87b10f5e 0x391c12787a50f26 0x1af618580a90292) (w 0x1e0e599829f185d 0x241600b82851da9 0x26ae5a2819d0f06 0x5dc6d649e5849e)) (q (w 0x26744b44a3f8fa2 0x5dc78c87bb0852 0x1864582863316b2 0x91c50782590a3e) (w 0x1e0c14183730676 0x67472389e50b16 0x1af412780a90616 0x6b41428c68848f))) (q (q (w 0xfac5074969835e 0x147c255824694e7 0x2ccc1448a3f04b2 0x2a412789e512d2) (w 0x91e18586bd033a 0x50258ac1d91ab5 0x2941af80270062 0x285c1af4b5986aa)) (q (w 0x2d6458a8017050a 0x2eae2a3819d168a 0x16c78e8cb90651 0x1a1c319825b17fe) (w 0x375c30c8203005a 0xa2415f837304e2 0x2eac4b48b33162a 0x1af40ce82470a8e)))) (q (q (q (w 0xc2c0548e47049e 0x16a41428bb0848f 0x2d140cd86c50617 0x1e64723824f144a) (w 0x52412387ab0f62 0x40438043298152 0x1eb235ec78f11d6 0x82c35e83291cea)) (q (w 0x1e643d887ab0f52 0xca605482470292 0x1e1c35ec5a918d9 0x1c9421b86c58f1a) (w 0xdcc1388919121e 0xa7c55e894106ae 0x1c060cc824f1666 0x23ae3ba8a8d0f0d))) (q (q (w 0xbc40be80510b19 0x1c9413881ed0d8a 0x10dc475458d921e 0xa242c683730676) (w 0x1c0448c8ae71282 0x14bc63647018332 0x243c54687250676 0x331c4de88b70b52)) (q (w 0xa7c4f381b91bf2 0x14be1278b330512 0x6643808b45120a 0xca412380a91c8e) (w 0x22d404887ca8e03 0x214c467880510ce 0x219404887c891d7 0x331c4de854b1006))))))))) (q (q (q (q (q (q (q (q (w 0xeaa048c2890372 0x2a4723824f0c72 0x24163808a750652 0x18c4251867d0711) (w 0x29d448289090756 0xe2638083291c8e 0x233c46489950f95 0x18244b0467d90a6)) (q (w 0x3b1c47284cb0dae 0x18e42bc89011592 0x93c2e3814905a2 0x1c4c487873f0e4a) (w 0x25a4188867d0ec2 0x1c041948389033a 0xc4605482471c8e 0x5dc3e68a8d0f75))) (q (q (w 0xa0c1b9833b0622 0x25a459982890a5e 0x93c3808389033a 0xca412380a91c8e) (w 0x13c42998be88623 0x233c46588c9171e 0x147a1c4c90f0e9e 0x2fa2121c4ab0486)) (q (w 0x16a468c467d9862 0x25640a88b1a8e03 0x3c3442d86190d0e 0x31b4480870111aa) (w 0xa1c1c482430cfa 0x2941b98f1f04e2 0x2c5414481b306aa 0x1c940cc824f1666)))) (q (q (q (w 0x33c21c4c90f0e7e 0x298a33ec919086e 0x232c46489058bc6 0x172446c4995919e) (w 0x15e448085630dae 0x1cfc76387610e26 0x147c74e848d121e 0xb441778da9015a)) (q (w 0x265415489090dde 0xdcc19d8f1f0486 0x77c6ad81bb03da 0x243c3a78389035e) (w 0x524723824f0332 0xc4419480a9048e 0x2c14544867c8553 0xc4405482471c8e))) (q (q (w 0x32c5b48894848f 0x29042788505015a 0x18e42c38ac91e02 0x1cfc5998289147e) (w 0x14d47804389921e 0x243c39f838902ee 0x25a45998289147e 0xc441548247033a)) (q (w 0x2a4723824f0652 0x2a424987da8153 0x1f8c1908aea848f 0x6ec1e483e51432) (w 0x14e46ad8da10b9e 0xefc78d82871a62 0x242437a8a2f049e 0x16dc3f68b050e62))))) (q (q (q (q (w 0x9c43ed87f30fde 0x24b44a3819906e6 0x391c12381490f22 0x266c36442a98152) (w 0x2d6401d81410296 0xaa45a28cdb014a 0xdcc13885b70fda 0x1e447238199128e)) (q (w 0x2a43ed87f30292 0x378a154c247125a 0xaa43d98505068a 0x1fcc72382470fde) (w 0x1fb2123c0a90fb6 0x2d144f28e7f0616 0x93c0cc84370eda 0x1fcc0a487911c8e))) (q (q (w 0xaa605482470fb6 0xdcc37c8a730fc5 0x39fc59982830512 0x2a543b687ed12d2) (w 0x1d3c3198d75086e 0x14141a2890f0c32 0x391c12782a90f66 0x1f6c3f981490f22)) (q (w 0x2492154c0a9048e 0x93c3f88a2f0486 0xaa43f781490f22 0x2a412387eb1c8e) (w 0x257c33a86648153 0x1a1c392874f12c2 0x16a472587211422 0x14e42a187ab0416)))) (q (q (q (w 0x391c168855d137e 0x1ebc3cd87930f4a 0xc341848df70452 0x2a418787990f62) (w 0x1400a42438292 0x6fc13a81eb04ba 0x1afc2f586370356 0x10dc21786030cda)) (q (w 0x1cfc34384b30972 0x243c30c876103f6 0x391c12187a90af2 0x1e6c3c987a505ea) (w 0xc246fb82290f5e 0x2a418787b1061a 0x2b0c5bf40158292 0x178c4fa86111cda))) (q (q (w 0x2c14398890f0e9e 0x6ac5bf8e5e83d7 0x257c2d481ea8487 0x15e42c18243067e) (w 0x12e439f874f0c06 0x178c563890f0966 0xbd472380150f5a 0x1ebc3cd87930f4a)) (q (w 0xc341848df70452 0x2a418787990f62 0x2b743e140158292 0x5243d740a995ca) (w 0x330472781b883d7 0x90e5e581d31186 0x19aa123c5a91615 0x27241b9833706fa)))))) (q (q (q (q (q (w 0xc3c1a98199022e 0x2c4c44042a99186 0x3af44a084291146 0x186431886870552) (w 0x5472382431212 0x228a121c1eb061e 0xcec07e812319be 0x2b9c4e488ff173e)) (q (w 0x236c18782a317ca 0x2b6436783d28617 0x234c252853b1376 0x22044fd8bd50a3e) (w 0x67425183b7085e 0x250456484291146 0x2a241548f471d7a 0x186458286310d0e))) (q (q (w 0xc2c2a388d71212 0x236c43688c1119a 0x93c0f5830f0486 0x32620f5c0151c8e) (w 0x1f443c583531ba6 0x3262121c30f1186 0x90c3d742a98d02 0x5240f5817702fa)) (q (w 0xa8c4e441eb802a 0x13dc6a087a08487 0x1744123843909e2 0x27245de82890f56) (w 0x1eb42f18b050e62 0x5472383530486 0x3e044c6430b8292 0x54194c2a30623)))) (q (q (q (w 0x1eac6018f4c8713 0x91c3d086fb1a9a 0x178c224890f1592 0x1e3c28283890f5a) (w 0x1e940f58e470616 0x5243d8879b0f26 0x10dc15487688617 0x5243d38015049e)) (q (w 0x2f942728ae68553 0x1abc7a643898546 0x1e8437d85a70f56 0x11244878b0b048e) (w 0xe243d685470bc6 0xc2c154878f0a0a 0x7ac00a8e47049e 0x1ec43cd87930f4a))) (q (q (w 0x262419a43898292 0x365c27b82e50893 0x2ef43d58549048e 0x178c48844938632) (w 0x15e4272cbdd0f5a 0x37dc1a8830b0f52 0xe2417a8309061a 0x1ec40f580151c8e)) (q (w 0xd4c121430b8292 0xd4c6ed43899e5e 0x161c18684928b0f 0x1e9c1c487ad0bc6) (w 0x5c40be87690f62 0x37da1c4cf2f06a6 0xbd4184830d09ca 0xe243d485790552))))) (q (q (q (q (w 0x1ec41858f2f06a6 0x7ac00a81491c8e 0xc2e08b8ab08553 0xec72c43898432) (w 0x36dc6fc8247022e 0x15c2249c287137a 0xc2a272c1d303f2 0xd4c1b984930472)) (q (w 0x1524272824f1982 0xd4c0cc8373177a 0x1b343bd430b861e 0x2b421b84ab033a) (w 0x9145b58ac906e6 0x16845068dbb0492 0x3f401981230b4a 0xc2c66082251ba2))) (q (q (w 0x7ac154830f0652 0x1f22122ce47002a 0x91c0dc84938a0a 0x13964de8db71bf2) (w 0x1542558c6f0ef5 0xa0c04545c985e6 0x1442e4819d0c6f 0x94015812302b2)) (q (w 0x272455882eb01fa 0x18c427283510432 0x243c4848d970df6 0xc2c1228cc10a92) (w 0x540f582a90652 0x2df46bf42459c8e 0x2b4065851f0956 0x9140d681b11bc2)))) (q (q (q (w 0xc3c0f580151c8e 0x124c5c742458552 0x33144de8df90372 0x172636287848927) (w 0x243c37d8d9b1a65 0x19963e481b88c73 0x243c39f84371d89 0x19ac25588308cd7)) (q (w 0x2b46d388fe8cdb 0xa8c5f2894515ce 0x86c1434675861e 0x6641b9467d9bae) (w 0x96433646af86a6 0x6b47994259861e 0x1b362a382590d93 0xaa4122867504b1))) (q (q (w 0x93c723801503d6 0x1abc2c6891884b3 0x91433a86cd061e 0x93c723801503d6) (w 0x3da2c6c2a904b2 0x12740f88baf08ee 0x19ac06584a305e2 0xc3c12c858d0cda)) (q (w 0x7ac15482450cea 0x9661278e47002a 0x9e223bc3531779 0x173c25184ab13f6) (w 0x33146db8cbf116e 0x674187828306fa 0xd7a13cc29d0512 0x9e41b983510656))))))) (q (q (q (q (q (q (w 0x6742a3830f08ee 0x37e464f88b68b1b 0x2d141be8cc51b6e 0x19b614e82891932) (w 0x124c13c835106e5 0x2ccc14e858d0cda 0x1d6a13cc19d061e 0x27ec0e344939dca)) (q (w 0x1abc24984a30956 0x67413c8285002e 0x1cfc3a7873104b2 0x19d4187890f160a) (w 0x93c72380150552 0x3dc20e3c1eb048a 0xac042424586a2 0x1abc47f8f13004a))) (q (q (w 0x2f946d9854503e2 0x2f2c66083291332 0x9660b8830f0546 0x1e1436286c90cf9) (w 0x243c392830b0a8e 0x391c53a86af04e2 0x71c12c817d061e 0x93c00a81eb0552)) (q (w 0x15dc255860084f3 0x5c06582010a3e 0x6e46f081d3050a 0x3a544878cc10e7e) (w 0x5dc723830b0f92 0x91412781eb04b2 0xc3c0e3817104f2 0x3c9a249c0150552)))) (q (q (q (w 0x9147238b330a6a 0x1636127801502e2 0x3c6474a833b0ea1 0x1b2435783730f9a) (w 0x124c2a3858d050a 0x5c40bb825904f2 0x7ac154830f038e 0x71e00a8e47049e)) (q (w 0x330466d41eb9236 0x91426a8373050a 0x1e440f5830f033a 0x560a48015038e) (w 0x5265068d4d1591 0x2b220e3c3e71621 0xd6c67b41eb9b02 0x9e620e8ca284b3))) (q (q (w 0x33b2154c1111369 0x35341d54493960e 0x9dc50c458d9c32 0x1be2336c78d1e1a) (w 0x19d668081311306 0x250433ec4bd1a59 0x4440b446c98cd6 0x1b3e0368ca28d9b)) (q (w 0x540c7811102d6 0x2b244768a0c8daf 0xcc7a141eb83d6 0x29842ac895b0372) (w 0xbc414f81d316aa 0x1c862a180cd05de 0x1c846a6854303d5 0x7ae36b8e19002a))))) (q (q (q (q (w 0xeb43a8c06d17fd 0x38641d5477b819a 0xa2433a48318dae 0x1dec17785170872) (w 0x33fc79f8d4d019a 0x7ac41884a31e8a 0x328a0f5c6d7002a 0x386400a8149038e)) (q (w 0x33435682ee8ceb 0x19d636b80150cea 0x340437c89831855 0x283467b849319fe) (w 0x6ec21c84570cda 0xbbc1788b310512 0x16342a280cd12ba 0x1b5c70c81eb0cea))) (q (q (w 0x5aa0f5c259002a 0xdcc08882871d26 0x3d2a249c18f195e 0x545648ca3038e) (w 0x163606686cc838f 0x82c0888bcf04bd 0x71a336c7750f0e 0x19b46a6894b030a)) (q (w 0x6ec2c68763131e 0x63c24985491b2e 0x542ae824f05a2 0x328a0e3c1eb125a) (w 0x3534066849f0752 0x386400a83ab0946 0x9640f586c9038e 0x7ae0ca8a7e838f)))) (q (q (q (w 0x5242148bed1eb9 0xbac08f881684b3 0x365c02f816d02d6 0x18d22c6c5430e42) (w 0x39542dc463580be 0x123c1c987588b73 0x1bec1e886e7108e 0x212c0c085371302)) (q (w 0xd6c3cc87bb10aa 0x3f428f8d4d04b2 0x5ac50680ad019a 0x163402f863502da) (w 0x540ca81eb12d2 0x17c1ed4259838e 0x19b67b08ac887b7 0x335233acd4d141a))) (q (q (w 0x33420d867506b6 0x17c31a83db05e2 0x7ac4b4825903b2 0x540e38195049e) (w 0x9662f1892483b3 0x19d600a81eb038d 0x1f4c3e789f50fa1 0x35344a58ac90302)) (q (w 0xe1434946ad941a 0x2e3c3e646938b76 0x26cc3e987cf0fa2 0x16840a48b050302) (w 0xcec1b982830d26 0x35340ca894b0d5a 0x33244254149941a 0x215c42c86938f76)))))) (q (q (q (q (q (w 0x940a4835b0f32 0x5ac50680fd0062 0x147c02f863507b6 0x3340b64149832a) (w 0x1a4c42b46ad80be 0x3c7c336835b0f32 0x6cc07e803106be 0x2c540b58a0d0836)) (q (w 0x17c31a83db0a8e 0x147c6a681490aba 0x76412782d10d5a 0x540ca867512d2) (w 0x52600a8d61038e 0x8c7b3835705d1 0x4440b4816b05ce 0x71e0c7830f0612))) (q (q (w 0x520ecc543137d 0x27620e3c149038e 0x385c42c467580da 0x1b261b781488d27) (w 0x353467b835b0755 0x52418781c71c32 0x1b360668b62838f 0x71e3648015038e)) (q (w 0xb9c012863705d1 0x52402f816d02d6 0x71e00a81c7032a 0x21643dd85e30e85) (w 0xd6c3cc885b10ae 0x331c1ad8c5885cf 0x5ac0118f6706ae 0xb9c1d546d78222)))) (q (q (q (w 0x1b346a686d71c32 0xc3c18482f5002a 0x1b240e38149061a 0xd6c67d82e68d93) (w 0x1b5c3568d4c85cf 0xa0c62c46d7832a 0x17c0b580250116 0x1b5c17381951a9a)) (q (w 0x54184830d0d92 0x52417a830f038e 0x5436481950d5a 0x1fec05b88728293) (w 0xe6443e887f0f3a 0x2cf42478e9d13d6 0x1d7437886e71a66 0xf1a05bc5370df6))) (q (q (w 0x92c20341c783fe 0x92e0cf8e3a83ff 0x3aca13ec27d1359 0xd6c19242e785a2) (w 0xc9e1ad8326864b 0x1be2191c35b0645 0xd6c4ac43c786b6 0x1ab645b89b6880f)) (q (w 0x3c8a098c51b0261 0xd8c5ef45218a42 0x1b5e0d08bd68d93 0x2b5a37cc1a11b81) (w 0xa8c717452b8a56 0x1d0e1b28e5c8e43 0x26923acc1a3172d 0x14a475b481786c6))))) (q (q (q (q (w 0x20c61b08eba8a53 0x39224a5c35b1635 0xd84554495986b6 0x26060d18a2692bb) (w 0x2d0a4c1c52d194d 0x146c375498986b6 0x26361b08a228dd7 0x2dca4cdc35b16c9)) (q (w 0x6bc6d749a586b6 0x26fe0d68e0c935b 0x2f02296c52d0d4d 0xd9454346a786b6) (w 0x27ae44c8f6293cb 0x17624cec51b1339 0x64c4b74a238a86 0x289e0c78afa944b))) (q (q (w 0x37b22b4c3630ad1 0xd845384a4186b6 0x29c61b18b4e94c7 0x3992292c5251a7d) (w 0x149c3a14a7f86b6 0x14a61b285288a4f 0x2efa3a1c35b168d 0xd944c1451b8a36)) (q (w 0x2a1e017857e9307 0xa8c177815f1935 0xf9c2bf4aa986de 0x19942d48a4e9587) (w 0x2b5e6fc89bd1b6e 0xbca588cf590029 0x15d456183931362 0x152405682eb13de)))) (q (q (q (w 0x2c4e016816e9363 0xcd419b82251362 0x6540b8851f06d6 0x52455481931a9a) (w 0x1c0430a49b1802a 0x2c42380c9410c26 0x364c05b4ac39586 0x2b0c05682d1141a)) (q (w 0x8941d5831902c6 0x63c0ca836b066e 0x26c40c98d4d02e2 0x2c4c00a81491552) (w 0x52400a836b066e 0x2bb42218d16816f 0x35341d5853713d6 0x64c0ca81710a3e))) (q (q (w 0x4845068aa901fa 0x540c78149016e 0x358c1ec88d8816f 0x1b9c4d9833b0e02) (w 0x1bec37e89eb1a42 0x31c6a683ab05e6 0x4745068169015a 0xbce05b8149002a)) (q (w 0x44e08983531a3d 0xeae0908a8702d5 0x38641ecc0c71949 0x44c1d582f30e03) (w 0xbce05b8149002a 0xbcc4d8c11d1559 0xbce05b8149002a 0x169c375861511b1)))))))) (q (q (q (q (q (w 0x168419d8d6313d6 0xbc69089b30c72 0x14dc37e806d044a 0x5a405680c71a9a) (w 0xbcc08e8a0d02d6 0x1c040a48015016e 0x52405b83ab0226 0x52400a89b1002a)) (q (w 0x23fc57340b7816e 0xa8c1948be5023a 0x5412780b705e7 0x393c17443298292) (w 0x52419480b70546 0x654367895a816f 0x5860b08d588653 0x52400a83298652))) (q (q (w 0x3340a48ca5016e 0x6e205bc015016e 0x2f3c2034149847e 0x16a4456423f81fa) (w 0x1ba44d98b8e8c73 0x22b42bf8a0d19f2 0xdac19b8225006a 0x64c59288b1031e)) (q (w 0x2b445788b3110e 0x18420afc0b702be 0x26cc2838601188a 0x2c144fa830111ea) (w 0xd6c1a28ac70ec2 0x24a43a745078bc6 0x2ae444b46cf971e 0x14ec2218875115a)))) (q (q (q (w 0x158c2e8842d0726 0x1cfc387875d0aca 0x22c447788ab0c02 0x378467a8ece8dd3) (w 0xbc414481bb0dd2 0x57c1b7836b05de 0x178c0ca88a90efe 0x22cc4578507109a)) (q (w 0x1e8c4008887164a 0x1f1443188b10326 0x10d20afc0b7031e 0x17142f585e90606) (w 0x1a4221ac6010c0e 0x58c2478393083a 0x16a45704163815a 0x1e7a374c35b068a))) (q (q (w 0x38c414486a914c2 0x58c37488ad0a86 0x23d44d0843511de 0xd141e187610e56) (w 0x57c554884d06b6 0x63c3e2824f11be 0x22c443181950efe 0x64c59288010f46)) (q (w 0x57e05b88b3110e 0x1d9c300855f0b99 0x1d54373875d11ea 0x3a2a0b1c4430e9e) (w 0x93c3bf88df00a2 0x5c4187819d0abf 0x15c2238b808b9b 0x16040ad848d091e))))) (q (q (q (q (w 0x249430080b50a52 0x22c44318b250f46 0x194c487873f1002 0x14a63b089a10c32) (w 0x18644c786530b9a 0x22c42f181710ec6 0x1f9445988af016e 0x2dc0af8e47110e)) (q (w 0x2e3c09686108dd3 0x46c5ab46eb8b52 0x394c35c83348dfb 0x2da442684390546) (w 0x3f44ff8101091a 0x1f144848b6b0dde 0x1440cd877e8e03 0x1e8c05a890d0e02))) (q (q (w 0x221c72381711a9a 0x2dc374815f0fca 0xa8c080884c8e03 0x2b431882ef02b2) (w 0x1f14028890d1212 0xc3c0ce81990efe 0x5c405b87e50e02 0x57e374815f1c8e)) (q (w 0x158a374cde90fd5 0x95629d859504aa 0x24244c786310abd 0x1c0672387e50ec6) (w 0x1e1a3aac0b515c9 0x243a3cfc20b04ee 0x1c943878a1104aa 0x5a212ac5a918da)))) (q (q (w 0x33e405689eb99ea 0x2a1e480873f0dce 0x2a1c6a680c713d5 0x31e45883190756) (w 0xd6c4928d611a99 0x22cc2f180c7109a 0x1a42063c8b1115e 0x225c4598a0d0d9e)) (q (w 0x1b3e05b88ad0226 0x89419d872f0671 0x2832397c11d1a42 0x3534367872f0226) (w 0x225c45888b302be 0xeac1ec80b7110e 0x44e05b815f115e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134342),(8,95663820357678),(10,824245599737724975),(13,954875282531164297),(16,7932933209995349246089),(42,927828394320977935),(72,3772973898799130300159669892808735),(84,708167594684214036332414230550),(85,534854176828936409132123234440),(91,100611824271407),(99,599227663297702430048185483358),(127,123615100178952994481725446),(137,599227663445379965432042864687),(151,17780290650635751476184418908645834769),(152,12765583798204147130397),(159,14832607381),(164,1067478468093370536),(175,963870936376524847),(176,7932942225441545248923),(177,943346884221665707694387560535),(178,87421510402193),(188,79167052046361),(213,14905419600110310195234),(227,15637610633),(229,10847144907794660253702),(230,10847144912192706764806),(232,601709892007821698066826920089),(236,8966176092741283799208),(245,10671595665),(249,1040455770481934478),(250,12416573609),(253,4464580491881910616120),(255,1941645),(259,2170465435547780508135207559380998),(262,19949416053143706691321862),(263,1342130966160048171),(264,1342130966965354539),(283,124523344187269095199424524),(286,6494042138999046414478),(287,747764146627700804244639965211),(288,842269349196808334),(289,133603280773303),(290,842274296999182481),(291,4612208494814343954494),(293,1819518574713471015),(298,2535600816706531250603287019651119),(300,37783396492993587726450750),(316,108861315989601),(318,11745468561),(326,13651153627726985224245),(331,11289668611578937106450),(332,282280554095039643588122443794),(333,11289920815357093109778),(340,113810192195741),(349,127243722429311588778786836),(353,1094498968963571893),(354,102816753819802),(356,1695942),(361,480499473734255568198226914068165044748317),(371,711652309847171095),(372,1094476426558980268),(377,8965959894120512471199),(389,4908915108905888370746390265446447),(392,1094501715594895538),(401,1414163272303001642),(402,1414163272303001626),(403,1414163272302936090),(404,7932942225441545248865),(408,10603716638),(429,516155),(430,114852565094406981989916701),(431,129207784276138),(446,8412557571359201697937),(449,14794739153262386675778),(452,12550774941),(461,2028456387322359838346025126608914),(463,12027664488512367419398),(464,12027736546106405347334),(466,127007486197961),(469,8929210537654111961247),(470,1035946125889749142),(471,126458401571015),(479,581900129562122493580952182928),(481,28454928443),(483,11585118278274758623261),(485,2028466291749516073564784185065478),(489,1486237360290627659),(490,1486246156383649867),(491,1486246157188956235),(493,111611168940177),(510,921139219441970303187357696050),(515,11142315338119512449038),(521,95),(524,113813011087375),(538,511845826872498368560353083923381675565073),(544,1612413468148555814),(548,6936818042712181391418),(549,12470404365078758055954),(550,12470512451469814947858),(551,12470512453668838203410),(557,133055739773139),(567,7895891077219287023672),(568,47524322924691855586246767918727815190),(570,96217938911328),(571,15772115101),(574,129202281103457),(577,8966176066352534896790),(585,71031181087897293939777680),(602,4464575988282283245624),(605,8117414155484147122321),(612,14564376728),(613,168800160878671465421519274137336574099488),(618,103916399476766),(624,1035927976296177703),(625,133055739748507),(626,4908922534430098119874062364426302),(630,986403780672307293),(643,20771641890455974405565916932852654105),(645,2028478672963555933725056765018140),(646,2515266406971510306941989988876316),(650,14832844956),(651,1094495120471548054),(652,981886981669904411),(653,4612208489316584243260),(654,11585118260682304167978),(655,1753174),(656,10551974491763392094230),(657,193138595101796551330933891078),(658,12765628834750780792858),(659,86441553675605619815735313),(660,25257684964182651902629459466459021343),(661,26296202859679909463449614),(662,2914864804417272758289),(663,2709859084135986572718251205146603738165133359),(670,194620672491619),(671,194621209362531),(672,194621209395299),(674,15705358563),(675,16242229475),(676,16242262243),(687,411108622873759471257370348428143848849439),(692,11437373169657520111647),(693,15637995687),(703,8929210537655118815386),(706,15638249672),(707,68915671629080377819373713),(708,15638003880),(710,4929207435328075350563446129418385),(711,247614002861602096447494873094),(712,63145347823023719496319548222385512474),(721,8670987648569556943002),(729,14020088496555383291949),(731,4685652604079615645265570499526703),(732,1067481765285863566),(733,15906472108),(736,2476797177598539945268245632101397246910517682602154147864),(740,111229809516679467396104208),(742,50184158063161937867684718677370200095),(746,34760565381074805980643366),(754,549957784193497929607120731413282958934050),(755,968375087236694169),(758,13724918087124272185396),(759,931043344219167655751412547668),(760,11585073225236054728730),(762,16443654356),(763,16443654324),(764,16443408564),(773,129207784399023),(779,6936696433977169445009),(780,28991799358),(781,1751936541212688390),(782,14698537102),(783,1769950939722170374),(784,1787965338231652358),(785,14315123789751604543522),(786,2312442300355490579888528234397714),(787,1823994135250616326),(788,1842008533760098310),(789,15089887040847405711394),(790,129204361674894),(791,1914089222441615402),(792,3514655),(793,3547451),(794,120407261962385),(795,779210706197266572),(796,128651249950816),(797,3318029),(798,3350797),(801,3514649),(802,3547417),(803,960671695881713977011655163933),(804,3383583),(808,297135834677144667480610062360),(809,3547423),(812,14499591230488700059682),(813,14647165183078376472610),(814,14794739135668052885538),(815,128452353101016640017219596),(816,126034501461787381667807244),(817,113811198918822),(818,810742502202245148),(821,73148498237530650427719742),(822,510078449900788743051032592446),(823,3186987),(826,127008023109791),(827,3187043),(828,3187015),(829,3219787),(830,684626316318482521),(831,32644945066125572801159182),(832,569521333742904006832557506705),(833,20334755902),(835,3547439),(836,127006881923177),(837,11326751249810657181730),(838,98967925784622),(840,13825605728),(841,6862873393145009618976),(842,8523422700980582056135),(843,247613398103517356855681761286),(844,1878064824006098994),(846,3547447),(847,247605237042488134778759692312),(850,3350841),(851,777500098112323837167787278395),(852,423371354281492506),(853,32644945066126123295170586),(854,1035926882221416550),(855,842274297200484505),(857,247606446115881701997610811420),(860,16443482301),(861,3318099),(862,13577366654731286274096),(863,14942313105852063088706),(864,10551929453568162258970),(865,94905289007684416478355482),(866,111229809129357253850562576),(867,15052993570294320398402),(868,86441664338046867269173273),(870,118209782218911),(872,26296350451642499535708185),(875,30225285546890752019488808),(877,3481935),(878,3514703),(879,282280555275775397087943393298),(881,396364600662482975),(883,3383639),(884,8486430102296889712670),(885,940872213253386512708629930011),(887,3514711),(888,3383643),(889,2842911),(890,3514715),(891,125357010518173),(892,30225396254380090710122536),(894,120409074057373),(895,133056342933609),(896,455617248643087008869046935584),(897,309517654397539365418002808861),(898,4237642504136466479389822913818292476390613026),(900,2454431560583041301546289728946210),(903,3383655),(905,3449191),(906,3837386691975584399398),(907,113260503490656),(908,1697916440328028202),(909,12215115830),(911,3481963),(912,1094503914618167479),(913,34456821090472030252523526),(917,3481969),(918,86441553801710807428620317),(920,3416435),(921,3449203),(922,4612167957469895024682),(923,11419330893278696252371847398253531304020580499485),(926,133605831188693),(929,94904624852840169098043423),(930,133605831123122),(933,13208765036330985783399),(934,24361287742),(936,15772278943),(937,1089998118585032911),(938,708130115437997659825648148505),(939,1094503916765896861),(940,247607957310063223079140941863),(941,62265435531205246685003808),(942,3383667),(943,25569247294),(944,28186492990),(945,28454928446),(946,34760417753075723381891134),(947,12618090910408166268998),(957,8671005660769378820255),(961,601709891970928209919810568360),(975,8633724777281293246507),(1006,9664692321),(1022,20106601885204116591857456178595725346),(1034,6937183316949163745137512682283054),(1035,26296202859679909463449626),(1048,3800452647788931833870),(1080,129208053096635),(1093,8458366497383650343857979038072858),(1094,24763940923),(1134,1094495120471548102),(1135,95667176079409),(1136,13825409121),(1137,1687672),(1138,196819561537603),(1139,196819561537571),(1140,91276186993368266130579473),(1141,569508638877730578199262527519),(1142,129207784661199),(1143,15435898976),(1144,126454038577241),(1145,103366643826715),(1146,3449209),(1147,708130115142863273691581767706),(1148,837722313356206107),(1149,1094503917638443206),(1150,1026940026482163865),(1151,1094503914618151066),(1152,1693419988130259032),(1153,8486484160886587252763),(1154,14020088512500852416572),(1155,5801229707492707114780968733630486),(1156,28723363902),(1157,1103483075923673248),(1158,3468267126628559273998),(1159,27716730942),(1160,4464634540575399854136),(1161,3088695),(1162,13893189647),(1163,725166411962130462),(1164,126453501706337),(1165,86871083065374),(1166,2028448957264014187371642338213922),(1167,4464634535077439062072),(1168,3481959),(1169,28413151371721600143843357),(1170,4464634540025644253246),(1171,1058466873409683663),(1172,124829228345221518832894039),(1173,127008023109834),(1174,8929264565456276480169),(1175,1094495670428688586),(1176,15503909071),(1177,1026937277166215368),(1178,1695899),(1179,9664462927),(1180,14765744335),(1181,129206509478030),(1182,1058448728514674830),(1183,91277699689437103546294314),(1184,9664659553),(1185,1179768),(1186,1094477526137757846),(1187,851272699154243614),(1188,1094478076094898346),(1189,423370803921633306),(1190,13892698183),(1191,13892116495),(1192,101167351095319),(1193,121509928083598),(1194,10551947470165694996494),(1195,56826228947475102713512088),(1196,747786514375139103323181146126),(1197,968374535870169230),(1198,31435871654542306642878486),(1199,14020088512500382261301),(1200,1657391190573965353),(1201,10551974489564368805902),(1202,102266998014131),(1203,118209916428351),(1204,6863017550670860615825),(1205,127008761110703),(1206,106389936675052950703570969),(1207,968361891486441614),(1208,1040455772025569454),(1209,129207314800655),(1210,932341340871843994),(1211,6715330993792620085294),(1212,8412544056711290527897),(1213,3514721),(1214,3449143),(1215,118211393011887),(1216,247607957310063223078939590662),(1217,355810211233259542),(1218,3416379),(1219,2580767),(1220,423371354281426970),(1221,37783211930970660580843549),(1222,16624574905800796888285198),(1223,3481903),(1224,100615380688935),(1225,1612398074918617126),(1226,114856882141490211782967356),(1227,129206509101201),(1228,133605830852786),(1229,86444136643141245315014673),(1230,8458542304514273450104985848602655),(1231,2810167),(1232,3449175),(1233,2810143),(1234,7708172398800109287982643586490397),(1235,10588710351726105116694),(1236,113810125045910),(1237,4929207435025843895663087169249425),(1238,8966171564952333508777),(1239,117659958714422),(1240,102815075917969),(1241,3416445),(1242,113810192195738),(1243,125356406612143),(1244,963869287847886934),(1245,14315123807345938333762),(1246,98967590600828),(1247,1035927981665935533),(1248,96218006151322),(1249,6899906535768877908119),(1250,16309330098),(1251,113261912268854),(1252,12617998514),(1253,102816082550934),(1254,102816552321087),(1255,128658296356969),(1256,18136064257745605194104854),(1257,1094504467595583658),(1258,3416411),(1259,2842967),(1260,127008023109774),(1261,118211393167502),(1262,257522661258232982507863982102),(1263,13893157039),(1264,113811198836895),(1265,13893214350),(1266,6288294709540321106910483858055195),(1267,98967590600824),(1268,8486484121853924925523),(1270,1612355193964904486),(1271,1040455773099507878),(1272,88521357131855),(1273,8633787858466026315806),(1274,37783396492988639789695036),(1275,1053905541636317280),(1276,1094498968963571890),(1277,65289927187904618030137497),(1278,1094498968359354550),(1279,981870487116439579),(1280,16309330130),(1281,113812004274351),(1282,232747236229651964539936358414),(1283,14351864157160289329175),(1284,8296213655892576266989453028089870),(1285,14430101705),(1286,14631010397),(1287,129206173802669),(1288,3383659),(1289,13892722763),(1290,101717040799896),(1291,792727553399988360),(1292,3468267135425726201894),(1293,8486484158686758821927),(1294,299616552599068435315392135216),(1295,8523413693780991590574),(1296,37783396497499386980827192),(1297,1099011915513651410),(1298,118208171548814),(1299,120407194837134),(1300,3652689537967054798854),(1301,6862832853051513225232),(1302,13872496542762679066649),(1303,86869271273502),(1304,36574286205938771480215602),(1305,91277847263391892178780174),(1306,73450914551736047127232665),(1307,119309092487317),(1308,119308287082633),(1309,10671595662),(1310,13651153631026661179442),(1311,6862891422939030634527),(1312,11437499272096421175318),(1313,783714856519598129),(1314,11437499272096421175334),(1315,37782879903070538155925530),(1316,87421510336535),(1317,13208332681418425950255),(1318,3121467),(1319,14020088509751603503133),(1320,2941239),(1321,837748699420827695),(1322,129207784399021),(1323,15772434587),(1324,725166957623975991),(1325,1058466322848465038),(1326,129207314800782),(1327,1058466318485553230),(1328,15772434575),(1329,11437526291494759424041),(1330,125908511481958),(1331,1693419987257720888),(1332,27586958531725566733702461551460960173513735553030),(1333,1058472920455176337),(1334,96216797241383),(1335,1058448728581857422),(1336,11437373169657520209951),(1337,129207314653357),(1338,711654512695975969),(1339,13651108582383788974135),(1340,11476926623),(1341,13825605710),(1342,113260503490638),(1343,11585037196439035723823),(1344,96218408771726),(1345,8966135553749580988598),(1346,96218677321870),(1348,3416427),(1349,123315045737123898500644930),(1350,3948026603128125538351),(1351,977399330801049742),(1352,6678442016945235722380),(1353,927808051544481870),(1354,1711436585058926652),(1355,1094495120404332698),(1356,117657945710681),(1357,1040449725315760270),(1358,96768768606367),(1359,1026942225639637192),(1360,113813010899103),(1361,118211594494102),(1362,47524322875161557932398246693529968662),(1363,87971601817742),(1365,779210707002671252),(1366,87971601793169),(1367,1094477526070542490),(1368,102815948423322),(1369,1044962121573064870),(1370,104576695564619044209549341),(1371,1094498968963555482),(1372,129207314800838),(1373,96218677125262),(1374,810742502202146913),(1375,120410617782426),(1376,86441406115155582617075737),(1378,109416789780675346681192522),(1379,37783396492988639521259576),(1380,3579091739248066805792),(1381,3468402267056396288026),(1382,3948017612972844769342),(1383,4612122917624525439038),(1384,2028466290842674116885172300431366),(1385,8412710711340798935190),(1386,14765744338),(1387,940907578502862662986676535393),(1388,1630371791766306890),(1389,109412682498185),(1390,10551947470165694996502),(1391,247615514129579597174357114886),(1392,4928935051342122414287122264973359),(1393,1094503917235429559),(1394,86441664356061815668711446),(1395,1094503364593860777),(1396,1040449725517127830),(1397,12765709902292852490266),(1399,32039412254177977467813894),(1400,716156463458951310),(1401,968387730009694353),(1402,95667176087598),(1403,1099011914909311159),(1404,129206509232294),(1405,986376289995956366),(1406,133604757151925),(1407,106389936675054052161355801),(1408,1526756559844163590),(1409,28413114347620815381717014),(1410,27918057534),(1411,37782510954694209008042013),(1412,4612122917624927993888),(1413,4612208495364099768382),(1414,1855551773738893372),(1415,100067236364351),(1419,972895731106570441),(1420,103916332564659),(1422,14020088509751536091181),(1423,15772008494),(1424,117659421843502),(1425,13892845727),(1427,3468267139824309649430),(1428,36573474423075646063656985),(1429,117570471193471488694116358),(1430,15975159621249294188566),(1431,8486475169637500305608),(1432,133605831114962),(1433,8486331036855090659496),(1434,9039940540592490430638),(1435,8966176092744169717970),(1436,127558852591655),(1437,1612355193965133894),(1438,240188176162233725026115518486),(1439,100617260703910),(1440,14698537135),(1442,101166680875153),(1444,1058466873409683661),(1445,1072111691360620170398830813226),(1446,120410617757883),(1448,517249969341432039186687935647780430217282),(1449,102266258841655),(1450,15839617250),(1451,102816283861146),(1453,1040450275608510671),(1454,133606502392039),(1455,1612380482799722594),(1456,87971601801366),(1457,10738720918),(1459,129204361674911),(1461,3468267126628559306774),(1462,69288544881103632464085666617761267746),(1463,170157800717126471842226497721177003540511),(1464,309521584144417470195477839906),(1466,8966176086145354850458),(1467,1094503917571113162),(1468,1058470171944542412),(1469,102816082641057),(1471,309517956149306867213540851746),(1472,252563344724350999822212415494),(1473,118761684885527),(1474,12765709898993713274909),(1475,103366642786331),(1476,810743601982406702),(1477,108211921663782136115421222),(1478,15436054633),(1479,14020088512500852416604),(1480,8929264583050610270409),(1481,1666456664482406450),(1482,12766097243746845032539),(1484,1094504467595583690),(1485,1044962121573015718),(1486,129207382007995),(1488,1666456668710273139),(1489,120960977158287),(1490,6420183078717662928942),(1491,118761685434439),(1492,262474119626695491017844785186),(1493,40213913808259203209002871412726374545),(1494,70124486732194071539032209),(1497,127008761258150),(1498,16443408573),(1499,133053592027315),(1500,1089973926376063130),(1501,103366643761309),(1502,129205234262173),(1505,136128068501605072126751667825461470355474),(1506,981863890114289680),(1507,129205167038618),(1508,916142128071780891859564265587),(1509,1094477526137757862),(1510,1026942225773822109),(1512,8560329705972183711912),(1513,977399330532155534),(1514,8929282601847367581903),(1516,4280162592940142247998),(1517,65288783422205408773849233),(1518,73450729890642175456633005),(1520,1094477526070444062),(1521,9003105606939157643476),(1522,73450729886136926427529384),(1523,127008023109777),(1525,13577871118370677768240),(1526,113810192195729),(1527,1044962122311327951),(1528,932333094467485841),(1529,1058466323519676623),(1530,127008291610831),(1531,32040223946947669793529928),(1532,14698537158),(1533,8412701696994047139994),(1534,6937391252185562137352696987500616),(1535,15772278926),(1536,15772434639),(1538,129207784292398),(1539,14020088512500852293692),(1540,8670753409704638783534),(1541,783714855579664412),(1542,128107534688406),(1543,13208413748962376736809),(1544,10551929453568162258958),(1545,52174511276858908223245567086349860904),(1546,15772278929),(1547,113812742193227),(1548,13893156879),(1549,783714852358438940),(1550,1026942225639629000),(1551,7342524800849396482188),(1552,932333094467453073),(1553,15638143153),(1554,309521584144417456451582492706),(1555,1693419986250702873),(1556,2028481146122887246488048064856098),(1557,104575551798932480008347677),(1558,8966176092744169619654),(1561,100065222598710),(1562,1094503917571096746),(1563,12214460470),(1564,12550660253),(1565,73145620441881706022551584),(1566,1058448728716075162),(1567,37783396411922195216072729),(1568,96218408689806),(1569,14020088505352482938909),(1570,309521583849251543470790049826),(1571,12214992950),(1572,13893189807),(1573,123615100291544634567647238),(1574,14020088496554242416693),(1575,122407096840658888262115334),(1576,102816485294234),(1577,819754099772031030),(1578,986391685037899933),(1579,7969961829223346978968),(1581,1094503917571219669),(1582,113813011087535),(1583,1035927981598785678),(1584,124807925784691),(1585,113812742463647),(1586,1094478076094881962),(1587,851280396406726710),(1589,1040428282691272873),(1590,1657391190574424112),(1591,1040455773166624918),(1592,101716369547318),(1593,8966158069548157657238),(1594,37782879880552540019073050),(1595,1058470171944501402),(1596,3732416481538330180594455690862606),(1597,1896072624640639014),(1598,1089973926376104090),(1599,788217906391629969),(1600,10604380190),(1601,13060772240176380764199),(1602,12212194965348715659298),(1603,11812593830),(1604,1612345848116092966),(1605,1058470169796755610),(1606,118207567044679),(1607,13872514559911175979064),(1608,122406174417886809864421391),(1609,1040450275608436886),(1610,102816149790865),(1611,128108541436054),(1612,842274297200484497),(1614,120410080493661),(1615,13651113095330943262770),(1616,129207784546474),(1617,13825605729),(1618,102815075917974),(1620,13825605711),(1621,12617969311018801094687),(1622,7563957791726800871560),(1623,129205301215389),(1624,13825720350),(1625,15369617505),(1626,13825916982),(1627,15436726374),(1628,7600896314770914394139),(1629,106390084249006641569333277),(1630,113260301656094),(1632,12550856885),(1633,1089968428347703312),(1634,1089970077414260850),(1635,837768498281513018),(1637,96768768688283),(1638,12215107647),(1639,103366643802266),(1640,12416393279),(1641,846779546095444138),(1642,113262180704314),(1643,113260302041118),(1644,465521978694990563564387024926),(1645,810742502202261534),(1646,133605830893746),(1647,4929066278123741773621262914387994),(1648,309521584107551004197323767858),(1649,103371201321300480420937750),(1650,1094503917571063974),(1651,1094503917638443174),(1652,65289410570967669760229521),(1653,725166407935049756),(1654,85771571437596),(1655,85768417288283),(1657,12483428410),(1658,87421577068602),(1659,102264245854266),(1660,103372086783084842814472214),(1662,119860592648282),(1663,702645111263797276),(1665,11677319185),(1666,11678244910),(1667,6863008549519725232191),(1668,986391685037899935),(1669,224308023312483),(1670,282281160255261575416230772770),(1671,113259899002904),(1672,119857237205085),(1673,871575681714819895502048051232),(1674,1089984367642452046),(1675,133050571571297),(1677,1089950282781990928),(1678,8929205985121787617370),(1680,103366643679391),(1681,8929066404873380380826),(1683,7600878270131204579382),(1684,8486321992267675230262),(1685,1094495120403939471),(1687,927825092631789585),(1691,6494015110253986848910),(1692,1687696),(1693,1099011914909573335),(1694,1053929182612791326),(1696,990912328639144093),(1697,13355929156955920621615),(1698,981871586695684126),(1699,1094503917571219657),(1700,12618090910408166268950),(1701,5829855740962542395422),(1702,14362542169),(1703,1053910488633172043),(1704,7896134288640320413774),(1705,37783212025555599678210098),(1706,103365905481785),(1707,1058472916629209118),(1708,968376736504078478),(1709,8929061902373466046630),(1710,86871619870750),(1711,1040418382992457758),(1712,12282224793),(1714,128652524994657),(1715,8634098642579275219111),(1716,115459191160925),(1717,534855083523247076908274466960),(1718,7896026205551489368087),(1719,819754100107386934),(1720,65288783476248604570755208),(1721,7600878300365559554063),(1722,88520954486814),(1723,129207314825403),(1724,85770228736031),(1725,120406858768467),(1726,13208386729564038815782),(1728,927827294809759837),(1729,13355924648408021327914),(1730,1026922432148373672),(1731,124806986391724),(1732,224308023345251),(1733,833266548055834670),(1734,1035941172315086919),(1736,129207784521915),(1737,13892935822),(1738,11812593819),(1739,127008760987814),(1740,9664659535),(1742,299616551934913566875400273945),(1743,111612242813070),(1744,129206173704365),(1745,125357010673832),(1746,113812742463633),(1748,968375087236792473),(1752,13651113095330339184727),(1753,73450729886136926427553966),(1754,16242221173),(1755,1089970077414260853),(1756,133054732566642),(1757,124806650757288),(1758,8412557571359201657000),(1759,981870489063325789),(1761,819723859510845494),(1762,133051511119902),(1763,111613048217770),(1764,15052993570294521724994),(1765,1693419988130259000),(1766,1058449279075877039),(1767,103367622207080622914215958),(1770,309521584107551009145864208432),(1771,129207784317098),(1772,711647909250457630),(1774,601692660903768064224295092250),(1775,1695915),(1776,69823878640316744065187990),(1778,4612231017210392854588),(1779,127005338452137),(1781,511805451490984385436834557390216818393122),(1783,133605361377451),(1784,819743103312715800),(1785,109415424415394409770483819),(1786,120410617364623),(1787,810742502202212376),(1788,1053941280395296874),(1789,1094473677444317352),(1790,106393072887260610202107936),(1792,8486430115490425069607),(1793,102266259095598),(1794,981870484633411611),(1795,8523418197380820164758),(1796,981897975645864011),(1797,102266795712559),(1799,96768768655403),(1800,963870386016215063),(1801,8633913996085943459883),(1802,118761685925911),(1804,702645114417979425),(1805,711654509138894875),(1806,6862891406993494630427),(1807,69518842685763405895426071),(1808,264946673646399610962649014289),(1809,98967590600800),(1810,1035926881885814886),(1811,896335087443214807461178212459),(1812,8486331036854822174771),(1813,8966144560948835467414),(1814,247616118481759394950677676038),(1816,1094498966547349654),(1817,93694038682141518159069203),(1818,1711436585662644269),(1819,129204428857486),(1820,129207784308911),(1822,927794302950825999),(1823,1040450275608486038),(1824,16443654361),(1825,539805937133561809179447034001),(1826,129666223359703027364331542),(1827,10603716655),(1829,13356005718149585920047),(1830,56826413437437686773571754),(1832,927841589534507071),(1835,133051309768782),(1840,3383358),(1841,129207784661162),(1844,101166882226237),(1845,13356375050705580163179),(1846,122408351372412926619615298),(1847,6126025544605040431963892701560870),(1848,13893157009),(1849,123617129618052973334986786),(1850,37783175096035906192629802),(1851,127005875372207),(1853,222109000056931),(1854,1914089222441812010),(1856,15053106169082507141186),(1857,10847144907794660253719),(1858,34760565381074806249078826),(1859,86441553765684210439553055),(1860,27716730939),(1863,65288746582760457151651976),(1864,65590129361330985631858828),(1866,1089956879851757596),(1867,119854821285981),(1868,103366643802269),(1869,127558852329543),(1871,113811198918825),(1872,14020088509750865256508),(1874,128656685744225),(1875,108202661326189092844003375),(1876,1089984369185931361),(1877,104576695600647841765384221),(1879,56524034381553794188181601),(1880,13825441889),(1882,708130115142863273691581767702),(1884,1967626492090249233019706968113183),(1887,15369650290),(1888,104576695519583047935803407),(1889,806196014372839450),(1891,206716307021912),(1892,8043744286519219970071),(1893,3579091738697572794394),(1894,720655664502898737),(1896,66497856833787026402918545),(1897,53198971783200660266270860),(1899,55919313131750608111542412),(1900,55009703870691875865673760),(1901,6863008500583537827867),(1902,65288783485260751829147798),(1905,123315045737123898500702274),(1907,128658095792295),(1908,4243174508307478405146),(1909,55616823422429918951276689),(1911,13208332681419566997542),(1912,1094478076094881946),(1913,574473698252265859756737241224),(1914,1053955570891857998),(1915,111829881506892948957519927),(1916,1053962166686457949),(1917,11437733509854981980215),(1918,133054732320865),(1919,57495520299320238845096499909224529946),(1920,113647956303820502168436764),(1921,529526884736539489460436963280445837000710),(1923,6862891410292029530143),(1924,108203104088588605979025455),(1927,13872987473606244515896),(1928,127008761061545),(1930,1040455770951762088),(1931,6862837367096501084191),(1932,86871888592929),(1933,99517682008208),(1934,7600896314764337471503),(1938,702614320642777105),(1941,79171347488855),(1942,54408192786748712834834463),(1944,711654513232846881),(1945,129207784399020),(1948,720662261774008456),(1949,981886981401468955),(1950,981883686357368922),(1951,837753100084912186),(1954,83571206004825),(1956,927827291655610446),(1957,119856431898717),(1958,106393072869246211692658720),(1960,711652313672720417),(1962,128656685768782),(1963,13577857593819712462896),(1970,14020579451587936239676),(1971,56826155070416369027842188),(1973,7896035226496384876696),(1978,8929075406574271570034),(1981,981888633891168346),(1982,126457662455905),(1984,1094503917570973879),(1987,69823362117971330620178584),(1988,8929246551057766998185),(1989,73450914551755290728390824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b424985b71159 0x11bc28382f50f8a 0x20044318d4d0f46 0x22c445788b30bc6) (w 0x57c06388ab11be 0x44c426835b049e 0x1f12063cd61016e 0x225c221898b03d6)) (q (w 0x44e5568cf5023e 0x31a1ecc9a5112d 0x22bc45985e30226 0x57c05b88b1110e) (w 0x212c27f87ba818f 0x124e01784e68227 0x1e8c05a8e451211 0x391c44387e51a9a))) (q (q (w 0x7ec5638b8c89cf 0x31c05b84e68d9f 0xbb40f68b3289cf 0x17443e282890616) (w 0x1d8437a8733170a 0x225c22185e31212 0x22c445788b30fca 0x2dc12783730a3e)) (q (w 0x27d2397c30f1c8e 0x22c445788b3141a 0x1cbc19d83531317 0x391c0af80b709ce) (w 0x3434b472f818e 0x33e4248815d095e 0xfcc27d82ef015a 0x137c26d8289052a)))) (q (q (q (w 0x178c08684430ba2 0x22cc3f28897109a 0x22c440088a7115e 0x2754318851f10c6) (w 0x2c1448489a10e66 0x31c72380b70ec2 0xa56273830f0e5e 0x5e40b985870f89)) (q (w 0x1e8c237852905ea 0x2dc44388a91162 0xd441a789e689cf 0xd441a78cc48a53) (w 0x221e1a98c548e5f 0x5d412d87c50406 0x1dfc46f870100a2 0x263c05b87e5049e))) (q (q (w 0x388a4f5ce470ec6 0x22b2543c2851982 0x184427885a9173a 0x2a1c1b9833b13ea) (w 0xc3c3a789eb048a 0x1f942f184e7121e 0x2dc45888af1166 0xa540638e4702be)) (q (w 0x27ae1aa8e2289cf 0x142a4fac17315c9 0x10f46f58b0b07f2 0xc041818581091a) (w 0x11bc2838601016a 0x243c39f8d4d0f46 0x200443187611342 0x22c42f1884d114e))))) (q (q (q (q (w 0xdca237c0b7115e 0x356c78d850b86aa 0x5d412e87c50376 0x1dfc46f855f00a2) (w 0xfac2d0455f849e 0x169c10188ad150f 0x4043088b4b0d86 0x4640a246c3868a)) (q (w 0x308c17585729553 0x3a3c0788bab077a 0x17d400c88ad059e 0x13c42878bcd171e) (w 0x1b0c3e280a51552 0x9c414182851c46 0x2134454824f06e6 0x22bc45888b30bc6))) (q (q (w 0x2d52361c30f016e 0x80c5434ac39f12 0x1f140808989150f 0x16a44568ac3195e) (w 0x1b0c19d86110b4e 0x178c237830f0abe 0x22bc45987e5109a 0x263c318851f1162)) (q (w 0x242430c874f130a 0x2dc4878b050ec6 0x133c0638e4702be 0x23ba063c4e7052a) (w 0x1e8c21a848f1d36 0x200445888631a9a 0x225c1f58b74852b 0x101c07e810d115a)))) (q (q (q (w 0x35843f2805102ba 0x1cfc4d08631052a 0x1d84484872b131e 0x2b41ad83c3121e) (w 0x2f2c59f82f1109a 0x7e40f688b30efe 0xdcc28f8271050a 0x31c0af80b7061a)) (q (w 0x1604218891c83f3 0x153468642958b06 0x16a4725896112be 0x16dc63688aa8863) (w 0x1cac1ad88b10b52 0x7447b544358786 0xa1c3c1829f0b1a 0x21d20e8c36d1c46))) (q (q (w 0x1dfc216828787d2 0x22b40e882831b42 0x57c1278271086a 0x2dc06388b3109a) (w 0x11be21888ac83a3 0x7ec477857903b2 0xc3c6c28d4d0452 0x1d3c0e8837305ea)) (q (w 0xf0c487872b0e3e 0x22cc121884d06b6 0x2dc45888a91002 0x7e406385c702be) (w 0x22c4400846e83a3 0x2a6447781fa83f3 0x6ac28486be88df 0xd3c4d68e2289cf)))))) (q (q (q (q (q (w 0x2b822dbc36706a2 0x16a42db884d06b6 0x2dc459833b115a 0x23bc29c87148b6f) (w 0x2b8c72381bb1156 0x93c1798bcb1f02 0xa1c2d046c3816e 0x31b459d85a70732)) (q (w 0xd7c29c85431156 0x1cac4588b4b0406 0xa1e0d683c31242 0xe741298f030c45) (w 0x11bc2478c130602 0x1e8c7c380b51156 0x218c2e382d11532 0x268445388011162))) (q (q (w 0x18c458289850ec2 0x9cc0ef835b1212 0x28d44d542538fca 0xa1c46f81eb04a6) (w 0x93c0d781ad06b2 0x186428f833b02be 0x16dc361884d06b6 0x2dc06381d106ce)) (q (w 0xa1e124835e84a7 0x225a1cec54313a6 0x1e0c14483c714e6 0x80c1ce87159666) (w 0x186419d824f1696 0xd6c4598b05130a 0x944220491d909a 0x8ec1248c130b3e)))) (q (q (q (w 0x1e0c45588ef08de 0xcec2e382d1049e 0x2c144c288a71162 0x9cc13a884d06b6) (w 0x80c36887e49357 0x1e8c4d5839d0b1a 0xf0c490851f0676 0xe7612788df109a)) (q (w 0x1c522c6c3c7112d 0x1f1448e839d146a 0x2c144c28253195e 0x16dc361884d06b6) (w 0x2dc12783671166 0x31e0e880c702be 0x57e3738dcf1031 0x3cf456b84ab02c5))) (q (q (w 0x1ab44dc8db7198a 0x36f414e88a904f6 0x375445b416384f6 0x36f46da88c7117e) (w 0x7466de88bb0512 0x33ca129c1d51b2d 0x964455439d86b6 0x213212cc8b3115e)) (q (w 0xcca361c8490956 0x14ec38c46d1843e 0x1b3c37f47158b52 0xd144ca46cf83f6) (w 0x8841af46ff919e 0x141c3d1471986a2 0x2c1c4318801115e 0x1fcc3aa87b08a0f))))) (q (q (q (q (w 0x1cfc3188f010a0e 0x2e22283c90f1212 0x1d56701834f06a2 0x185430884ff1d29) (w 0x1f92424c6111a3a 0x22de53a877f1e4a 0x2ffa463c33b180d 0x66c3e5491d80de)) (q (w 0x1eea4cacb071232 0x26ae42d884d160e 0x5c446789951155 0x22cc2558894932b) (w 0x22b44778254912b 0x22bc45588b11166 0x26b60288c7884ab 0xbb212ac0b704a9))) (q (q (w 0x1c94144870f16be 0x78c15a86f894e7 0x158c2ca86110c06 0x1c3c50889b311ea) (w 0x171439287270e52 0x15e42d4853b0bc6 0x20a441088251046 0x22b2393c81d104e)) (q (w 0x1ca645788b3120a 0x391c487874f016e 0x158c009858e920b 0x259e4b38e469533) (w 0x2442561c1730f89 0x22c445985e311de 0x33044cc4911915e 0x225a56bc2a30a8a)))) (q (q (q (w 0x2b864598a0d19be 0x2122576c2770f09 0x21262d48a95193a 0x36e42f1853b1aa5) (w 0x10e45a64b118b52 0x178c55a85d1113a 0x2c44465887b0f96 0x21243a786f10eba)) (q (w 0x1ab435e8df89093 0x1ab613d827f04e2 0x36dc30185791c49 0x1a3444686ac9623) (w 0x9ec13f824f198e 0x28745398c6c8d1b 0x178c29d85790b52 0x216c42b885510a6))) (q (q (w 0x23c44ca46ad86b6 0x214c37f87ca911b 0x10b430e8ef48dff 0x78436b499598da) (w 0x1cac2b1859518da 0x1d1c158870f1422 0x8a47878a310e7e 0x15e42d4853b1442)) (q (w 0x21544298cc70bc6 0xd6c42d8857109e 0x137460b88468e8f 0x1eec0898103156a) (w 0x33fc3e241139096 0x22bc1ec87c4943b 0x1c2c0df8b8a87b3 0x17ac36386bf0c56))))))) (q (q (q (q (q (q (w 0x248439f84230c06 0xf0c48784bf096e 0x218c40084b50452 0x388c3d188ef10ea) (w 0x1c120dfc8ab114e 0xc0425f84b716fe 0x26b43f243038606 0x66c0c788df0efe)) (q (w 0x1a42382c0b702e2 0xd1c31549ad8cea 0x1d3c36389610e52 0x12fc25b85090e4a) (w 0x2b1c1148247121e 0x1e8c71185a90bc6 0x22bc45388631002 0x1ca225bc8ad0f8a))) (q (q (w 0x1f1442683450ebe 0xc3449644bf9166 0x1ca60ca89ac8a13 0x13c450683c9125d) (w 0x4042d48c750d56 0x21343f288ad068a 0x404192475f8f8a 0x1d7c459492d868a)) (q (w 0x160c31385e48ebf 0x56430182050642 0x2c4057840704b6 0x194c39f873105ea) (w 0x2c1463c890d0d0e 0x2be2f18619121e 0x1a447108bf5112d 0x1a1c20349ad915a)))) (q (q (q (w 0x237c0bc80ae9443 0x218c40087a3115e 0x2be701884d114e 0x21d41ad810d0a59) (w 0x328c426877f112e 0x2dc4594a3199ae 0x13fc1ae48299052 0x41c4fc889686bb)) (q (w 0x82c54689890512 0x20a43e288ad068a 0x380c05b8545109a 0x2b5439e8b3094e7) (w 0x40e64ab588ae 0x68c32c82990cce 0x15342a88d428003 0x8c415881e10002))) (q (q (w 0x101c3a1832704be 0x2614544898f0416 0x6086864b0c9e 0x1fc43f583311249) (w 0x225c1448742839b 0x180c2f08d3b0bb6 0x18643b0863311ea 0x22c445687e511de)) (q (w 0xc8a14cc545109a 0x388a32cc33b0406 0x1d0e4dc89e70956 0x2162589c4290f45) (w 0xa041ce46c38d86 0x1eb43a587aa962b 0x1d2e0668193093e 0x14ec0568ba70ac1))))) (q (q (q (q (w 0x1e443d687ab15ca 0x27b250ec4a3143a 0x127c17883930376 0x19f258dc0cb061e) (w 0x1d2c58d8a1d0336 0x12f40b884a30af2 0x1d8438989090c62 0x26442b3467d86b6)) (q (w 0x127c21c83930ba6 0x32ec605474b893a 0x1d2421b897b0ee2 0x206c2bc85e30c02) (w 0x2c844138821104a 0x26460b88829018e 0x9540b08bc71e65 0x151c194881b1486))) (q (q (w 0xedc27341619322 0x91c3e282b508ce 0x9d413985e3120a 0x22b4382891104b2) (w 0x22c445388631002 0x2dc7238255115e 0xb4c4b642559052 0x1edc3ca8505097a)) (q (w 0x10dc3b8819b033a 0x1fd440988251036 0xb4e4138011103a 0x9560b8882904aa) (w 0x674181c3030f45 0x1d8c38089b30e56 0x23bc2f18259160a 0x229c43188011222)))) (q (q (q (w 0x2dc72388af1162 0x3014194c36f02e2 0x20a42a3816104aa 0x141439b416186de) (w 0x209440d8c1b04ab 0x4440e87f51026 0x20a40638b21104e 0x1b434844e782e2)) (q (w 0x1cde05b81951ab2 0x1d4c37588f710e9 0x18c42f18549115a 0x22c458289b31212) (w 0x89419946eb915e 0x2c1439885cf0512 0x56405880fe91ef 0x1c3443a805b1306))) (q (q (w 0x23dc29c853d0ea6 0x1f143d186eb0b16 0x24240cd819d0c62 0x1cdc72387e50e02) (w 0x22c443188010bc6 0x5c441480b7115e 0x5842ae836f06d6 0x5c441482d309ce)) (q (w 0x2062058c36b0486 0x2e941d588151252 0x95207fc6e7104a 0x78437c416182ee) (w 0x173c2b185950562 0x208c2d4853b0c22 0x1c3c2bc881d0e4e 0x26cc39f875d1422)))))) (q (q (q (q (q (w 0x178c41089010e82 0x14da0f0c827104a 0x1a0435742559812 0xac60bd8795061e) (w 0x5843db81e104aa 0x3fc3eb84370ee2 0x240439f874912f6 0x147c05883191042)) (q (w 0x1fd440f881d1642 0x178c008881b1026 0x20a40638827104a 0x1b9c6e7844881ff) (w 0x365c39f80b505ca 0xc3c18686050f2a 0x10dc3b8858705ea 0x178c40f83190a92))) (q (q (w 0x20940b087b706a6 0x4440e87f51026 0x46c0af42d3904e 0x1e545e3873f016a) (w 0xbd41878d8b0c0a 0xb4c68187710b0e 0x34143eb81610f6e 0x209440d85e301fe)) (q (w 0x207440f87f51026 0x31c59088270022 0x3fe05888290a3e 0x57e17a89671221) (w 0x1cac169cb1b0605 0x1d8c25189b30e26 0x244412c8b050ec2 0x23bc2f186cd1c8e)))) (q (q (q (w 0x22c445388631002 0xc0e05b88ab115e 0x10dc12a82b10ee1 0x5843a487b712f6) (w 0x207418c860103c2 0x4440987f5103e 0x20842bc88250bc6 0xdf46b541e1904e)) (q (w 0x27ec6d486af1dba 0x12f43ca80cb061e 0x1f5c0f082558946 0x209c40f881b0d9a) (w 0x3fc05888290606 0xac645b870083c3 0x1bac4c18a6b10e9 0x2b406587a302e6))) (q (q (w 0x1f1415882451bc2 0x2dc3f28e471152 0x1e8c0bc870086fb 0x22a41be830b0b0e) (w 0x2dc3f28e471052 0xccc5d08a548617 0xb9419a437d8436 0x152425b8571022e)) (q (w 0x180c711857706fa 0xc24187830d06ce 0x1cc447a830b05ea 0x1b347238b050ec2) (w 0x2dc45788b10bc6 0x78407f80b11052 0x207c2c38af483c3 0x2f2440c430b9036))))) (q (q (q (q (w 0x36743ae84f109ee 0x18143ca873f02f6 0xd4c18582f5061e 0x1fd440e81610f6e) (w 0x20942f1881b1026 0x4436687d71052 0x209c40f881b04aa 0x3fe05880ff03c2)) (q (w 0x14140bb8b6d0e05 0x158c3db83970e22 0x77c19d835313ba 0xdcc0568be10376) (w 0xbcc5e58be50a72 0x2b8c2bc8db3128a 0x209c56b88210e42 0x78640d88130fea))) (q (q (w 0x17a42f585811851 0x1e5461386050c0e 0x1c7417a830f11ea 0x80c11c859506e6) (w 0x16a44a485390452 0x208c3aa89991712 0x7847c08ae71982 0x20743fa88131036)) (q (w 0x31c59088270022 0xa8c05888290a3e 0x391c57041e181fe 0xd4c07e8b1f016e) (w 0xdcc43888ff0676 0x2b5c39086cd1b66 0x78407f82a30162 0x2c607f82a30622)))) (q (q (q (w 0xf6425f88ed0e2d 0x57c18187050652 0x242437a80c70a8e 0x2c144d986190c66) (w 0x2dc426835b1162 0x3fe41480b11c06 0x47c12e804b12b5 0x290c17883d90376)) (q (w 0x21341ad80cd031e 0x24b20afce03016e 0x1e8c3e289f512a2 0x1f9438085cd0336) (w 0x263c0b8836f02be 0x242437a86310786 0x2c144d986190c66 0x380c05b884d06b6))) (q (q (w 0x169c543415f9052 0xd140808611064e 0x178c3e283d9097e 0x186431989090dea) (w 0xd6c4578b051366 0x2e4c6cb41e1909a 0x57412d81bb0642 0x29ac43a805b04ba)) (q (w 0x956457835b015a 0x12c02d89d910e9 0x95417881bb04ba 0xdcc1388435115a) (w 0x157c5a28e2306aa 0x18c41e1898f0bc6 0x22bc58287311212 0x2dc426835b1162)))))))) (q (q (q (q (q (q (q (w 0x14405742558a12 0x21341ad8e030efe 0x57407e8f66815f 0x8404742f3815a) (w 0x114045804b05e6 0xc3c1b38e23015e 0x78412a830906da 0x14240af86cd0fca)) (q (w 0x242431880ff0aba 0x21341ad88b1018e 0x20a40588e03016e 0xa2422b858c8043) (w 0xdbc06682ef0ef6 0xa240568482815f 0x2bc3f2892d15ca 0xdbc3828a730f8a))) (q (q (w 0x18c401080c702e2 0xd6c30c86331212 0x2c470180b7109a 0x25a471440af9052) (w 0x18cc3e282b1125a 0x20a4426835b0c32 0x3fe70180b70fca 0x5e40dd85e70f45)) (q (w 0x237c380805104ba 0xdca0afc7e50efe 0x16dc29781e1850a 0x95605b884d06b6) (w 0x43444b83eb152d 0x7c417642b181fa 0xc940258289010a 0x2b401d82b102ba)))) (q (q (q (w 0xac435442f386b6 0xcec17982ef0512 0x9543c1828506e6 0x263c07f815f168a) (w 0x18cc48486310786 0x1f94426835b0c32 0x2cea07fce03016e 0x14e420a815f8726)) (q (w 0x162c0df8c0107d2 0xc24187830d0532 0x2bc36680ff05ea 0x31c45583c31242) (w 0x2dc426835b1162 0x171c41480b11c06 0x169c62140af8042 0x2a43258b551366))) (q (q (w 0x261c74340ff815a 0x31bc1448875125a 0x283407fc0ff05de 0x1f142a18ab5112e) (w 0x5c4414884d0ebe 0x2bc39487e506de 0x380c05b80c70042 0x26b442641bf8162)) (q (w 0x1cac5f542558efe 0x281432781bb16aa 0x149a14cc0ad02b6 0x3e2c34288970c62) (w 0xbc40dd81d304ba 0x14412a85430532 0x6fc0cd877f11be 0x5c41b787290fca))))) (q (q (q (q (w 0x2dc426835b018e 0x2bc01080b11c06 0x28340b980fe837f 0x28d455a87a3112e) (w 0x21343af87c50a86 0x6fc36687e51052 0x2dc06380af0042 0x95207fc0b11c06)) (q (w 0x21d20b9c8df02f2 0x56c44b805b17ea 0xe212ac35b15ba 0x198438583f70c76) (w 0x7e429f834304e6 0x26cc3958e4b0b2e 0x16a4325864f1512 0x21d20fcc8ad0416))) (q (q (w 0xd6c0ae805b17ce 0xbc766867e8563 0x43444b8a970792 0x95415880fd02a2) (w 0x5cc03a803b03f2 0x380c05680cb0f46 0x49c2ae85c7109a 0x1a42065c8ad0b52)) (q (w 0x31cc14f81b9168a 0x32c17882ef03a6 0x14414c40cb9152 0x7e63bf88df02f2) (w 0x16ec1c28c1f1859 0x2d540ff81f9168a 0x1e8c2a188a914c2 0x2d141df41f9816e)))) (q (q (q (w 0xbbc0e9829f0372 0x150c51a81f905e2 0x22a441480ff0196 0x1b343f2884d06b6) (w 0x31c0578021037e 0x32e0588e03016e 0xc24045802b1ecd 0x1d7c0b98045061e)) (q (w 0x36140ec83670f46 0x32c1b6830f061a 0x2bc0df86cd0fca 0x2dc06388a90042) (w 0x732010c0b11c06 0x1fc43f78a2f0956 0x2c610f8b7a815f 0x2c4010811d1381))) (q (q (w 0x74446140c78042 0x375c1b940cb9b7a 0x333a07fc7190442 0x58c4a141738246) (w 0xdcc13f81730da2 0x321c66589c282c7 0x58c1b48173843e 0x842a380b101fe)) (q (w 0x6fe1408c9482c7 0x279a0b1c02102c6 0xa74138827b03a2 0x200c432816083a3) (w 0x1d0c4de84e50a96 0x368c2948cc50cca 0xa740e8837306a2 0x58c17882ef039e)))))) (q (q (q (q (q (w 0x151c05880ff015e 0x2be28f80c70042 0x31e17682610665 0x9c413d827f0196) (w 0x3fc057835306e6 0x2be01080b10a8e 0x38944de87151621 0x84c66289e71bf2)) (q (w 0xd9c6e68e4d0406 0xbd4184836d061a 0x2be01080af0197 0x27241a783511bf5) (w 0x58e1518bcb039e 0x58c1b38bdd05d1 0x3abc06341638546 0xdcc13d828104fe))) (q (q (w 0x26f4144884883a3 0xbbc01785291bf2 0x5cc1358ccb039e 0x325410f8a03190e) (w 0xd4c1a7835109aa 0x1b340e8833b06d2 0x2bc2a380b101fe 0x32a057c02102c6)) (q (w 0x36f406340cb82c6 0xdca063c27b04fe 0x321a063c0c70162 0x31c1b48da3039e) (w 0x8406580af1152 0x39dc14e89b6815f 0x3932063c1d505da 0xdb41b38d870426)))) (q (q (q (w 0x2bc4b58555018e 0x1ab442c40af8042 0x10dc2e440c786b6 0x31c3b1872b1282) (w 0x2bc010828104e2 0x31c1118dd6818f 0x732063c5470042 0x279a065cd5d1b8a)) (q (w 0x3fe13f827b0d1a 0x216c42989950ee9 0x1bbc395890906b6 0x2504255848d0dda) (w 0x2b421c845904ca 0x38c43a285df05da 0x2bc28f80ff053e 0x31c010828104e2))) (q (q (w 0x99413c41638a8a 0xbbc2ef82ed0932 0x15140b180ff053e 0x31c0108281015e) (w 0x9ec14f8abc81ff 0x11f20b1c27f0502 0x3fc0b182ed04ca 0x31e0108281018e)) (q (w 0xe744a084ab0cd5 0x6643d440ff8a3e 0x19ac25e867d0dfe 0xd6c58289b301fe) (w 0x151c71c8163815e 0x84063837319e6 0x14ec3a54173815e 0x321c71c82eb11a6))))) (q (q (q (q (w 0x233446b866b0946 0x1d84398871302e6 0x84679835b160a 0x2bc06380ff0a8e) (w 0x215c0b087ba82e7 0x216c42788450ff2 0x141c4d5416186b6 0x73628f8d4d02c2)) (q (w 0x5861ad8f3f02c1 0x127c2518e710eb5 0x1d8438985650726 0x321c0dd82eb02c2) (w 0x28fc4758579039a 0x66c0ca819d0196 0x5c4010828902e6 0x5ce05780c706e6))) (q (q (w 0x236c46b8e7511a5 0x12c135820302c6 0x33cc1ad890d111a 0x36a406680cb1c72) (w 0xdcc0b8802101fe 0x2b42a380af018e 0x37f2066c17305de 0x18c44bd89070836)) (q (w 0x58442c40ff9212 0x9ac01a80ff06b6 0x6540ce80cb00c2 0xbbc05680cd0336) (w 0x5c401080af02e6 0x106a065c0c706e6 0x328c066c06f1b3e 0x58601080c701ff)))) (q (q (q (w 0xa7c13e809119b5 0xbbc0ce80d08123 0x65464381cf0122 0x5c406581610336) (w 0x8405780c706e6 0x216c089885481a3 0x1bc4487835b0662 0x126420f8f4d0df6)) (q (w 0xd42a28d110bbe 0x18413582231bde 0x73c04882ef01a2 0x66c0ca819d190e) (w 0xdcc0b880cb02c2 0x2460578021018e 0x37bc1358ccb1a55 0x9ac013808a818f))) (q (q (w 0x32e1b4836b00c2 0x582068c0611c6d 0x24601080910196 0x1bc20d83e91159) (w 0x32e63686910b52 0x33443a41139156 0x321c0dd89ed0732 0x336455811304e2)) (q (w 0x27b420d839910e9 0x321c13581bb006a 0x22cc06680610502 0x1c94010851f1156) (w 0xd6c3b08713121e 0x244057884d1162 0x178c25182d2819b 0x229c45782591222))))))) (q (q (q (q (q (q (w 0x1c94477880110c6 0x1d84389890f0e9e 0x213445888ab06b6 0x1a42089c8b3015e) (w 0x6ec4f6839313be 0x32e0658271190e 0xd42cb8c491c11 0x22b413585a90406)) (q (w 0xa040688061018e 0x243c39288b30196 0x1d843898b051512 0xd6c0668113018f) (w 0x24442688b11156 0x28c2048c0af0042 0x22dc2dd840309d6 0xac01781410b42))) (q (q (w 0x2d9c1118af90046 0x9ec1b880af0c5a 0x152416083690502 0x39dc2aa89b7053e) (w 0x840ea896b05da 0x38e43a340918122 0x323a065c547049e 0x3d1439f87ad0af2)) (q (w 0x1b3c48784bd11e2 0xbd405780210196 0xc34187836d0612 0x9f407f40cb8122) (w 0x8464382e505d2 0x32e065809106da 0x250411e806911c1 0x279c1b7836d0042)))) (q (q (q (w 0x32c048830d0612 0x32c1b68e768197 0x11ba065c0910042 0x844558911018e) (w 0x22c4048830f05ea 0x2bc065884d06b6 0x85c39a88ac818f 0x94c13485390406)) (q (w 0x213471180c703aa 0xdb418680cb1166 0x8405780910612 0x23409c80888043) (w 0x201c4348b7e8123 0x31e15a8b7e815f 0x31b2065c06515e1 0x2394473892516e2))) (q (q (w 0x1c4c48787250af2 0x4645fd40cd8ec2 0x44e0cb861681ff 0x50209cc2231cc5) (w 0x28e40784161832e 0x128c70a416381ea 0x7361c982c882e7 0x73e0d181a50ba5)) (q (w 0x29840e8cdd704d5 0x14943ef41d98446 0x1cf428941f98fda 0x2bac1f8870883ff) (w 0x7ec4ea85eb0bd2 0x15fa11ecb05123e 0x24b442342538246 0x28f212ac7df0f7e))))) (q (q (q (q (w 0xd142f842598872 0x9f61738d6c84cb 0x2ba14cc9131481 0x12c43ce40af8b52) (w 0xac660781aa853b 0x317a169c69511b9 0x29840b542e5843e 0xba61ff83ec85cf)) (q (w 0x1fb2175ca95113d 0xbb63f187df159a 0xbbe209810d09b5 0x3d443d181790fc9) (w 0x71e0e3808685e3 0x328a179ceb11165 0xc2643a830383d6 0x165c292831f1529))) (q (q (w 0x243c38f86f50e9e 0x16a41ad83c31212 0xa14047430b8826 0x10a4426430d802e) (w 0xd6c7618cde8623 0xe1c28943298826 0x10e4566436f870a 0x714341825e86e3)) (q (w 0x100c0ff437d8826 0xca20ffcb5d0a86 0x1b7c177439d821a 0x275405d83b70966) (w 0x2c145818b091d96 0xeae209810d06b6 0xca2185c3d10615 0xdca1dfc345020e)))) (q (q (q (w 0x5f43bc828112ca 0x121441783ab02e2 0x9a21d5c8770632 0xeac14f81d5136e) (w 0x350c39a8e030406 0x17642ee85390a8a 0xc243ef82ef0872 0x3d94585833b0bc2)) (q (w 0x21e477a887d1102 0x275418c85c710ea 0xd6c58289b31512 0x10a445641d58826) (w 0x13c428a81d50616 0x21cc214889683ab 0x27b20eac1d50613 0x29e42d0430b8392))) (q (q (w 0x10e426c83c9031e 0xd6c58289d5165e 0x144c2018cb10826 0x2cbc21c847305de) (w 0x27541b7851509e2 0xd6c0ea81ff160a 0x26721d5c3090826 0x10a445943d9930a)) (q (w 0xeae1d582f287db 0x5a21cec39d0fc9 0x104c06483ad172a 0x574029818887ef) (w 0x188c32b8a071606 0x2cc429c8c0f0cba 0xbbc19f83430872 0xfdc3f2839d021a)))))) (q (q (q (q (q (w 0x1d844ea86310e26 0x22c441a8b051212 0x218c40088751156 0x35c1ad8897114e) (w 0x33f20c4c4130042 0x104c58289d507ee 0xdcc13880cc873b 0xd0c11e82f505fa)) (q (w 0x21741ad83290676 0x20bc209810d0ff6 0x10a444087df10f6 0x6640c4839d19fa) (w 0x128c1ad84cd0042 0x7540ff8413024e 0x11e4278851506de 0x3a1c3f240cd8756))) (q (q (w 0x3341794189912e 0x234c57f87aa819b 0x2424566897b115a 0x10a43e241d58826) (w 0xa944b28d7083ff 0x28041b888ba847b 0xa8c59a432990f2 0x40c09742a395ee)) (q (w 0x2a242f08ac4825f 0xf445828247159a 0x7143b943718826 0x2cc4c1439d8f0a) (w 0xfde25986de8757 0x10d645983711159 0x1652224c311108d 0x1166441887d1dea)))) (q (q (q (w 0xdc2237c6391165 0x215442d8e031c16 0x3a621b8c413108e 0x12de224848386a6) (w 0x213470180b706e1 0x1d3422c40b78826 0x10a421a43718826 0x80c278853906e2)) (q (w 0x10d65878353066e 0x136c4f281c3189d 0x27544be898f0e16 0x2c143b087630a7e) (w 0x1fec3ef882f06e2 0x7521b8c41310ba 0x1aba0eac1710332 0x9c7b383151e22))) (q (q (w 0x45c19a82a1066e 0x10e41b881d506a6 0x13c421a873d1662 0xcdc101855d0b8e) (w 0x4408b83350512 0xd4c1218c39161e 0xca40dc41d58826 0x13c461c8b0f03aa)) (q (w 0xa8419b82190486 0x2dc1a98117066a 0x145427880cd096e 0xc5435740b78612) (w 0x38044f2882e83ab 0x23241be883c8487 0xa241218acd00b6 0x3f419b83350406))))) (q (q (q (q (w 0x27544be898f09b6 0x4458287610ec6 0x120c1518ccd05da 0x13c422483531872) (w 0x2cc421c8515019a 0x104c05b85450e7a 0x9cc3fe40b78612 0x33606684488487)) (q (w 0xd4c151c1170669 0x33423b80b685db 0x3840a040b78a2a 0xc260648af0819b) (w 0x27c2194c4131595 0x65453d81951946 0x86209802086e3 0xf1a21acd151101))) (q (q (w 0x301a1aec35d149a 0x55a23bc325149a 0x104c0ad41578826 0x120e209848a82b7) (w 0x562245c4130a6d 0x104c0ae41598826 0x12de20984dc82bb 0x136225fc41309b5)) (q (w 0x104c24744cd8826 0x12462098490891f 0x137a246c4130919 0x104c20844d98826) (w 0x136e209890c8823 0x2b2226ec4131409 0x104c56344df8826 0x139e2098ae489cb)))) (q (q (q (w 0x2ca2283c413164d 0x104c48f45098826 0x145620986188a27 0x2c12293c4130ec1) (w 0x104c484452f8826 0x157e20987628a6f 0x2daa2b8c4131295 0x104c4d2457f8826)) (q (w 0x16362098e888b0f 0x2ff2008c4130021 0x104c49145a78826 0x17262098c2a8b6f) (w 0x2f622e6c4130ba9 0x104c49245d58826 0x181620986c88bcf 0x380a303c4131615))) (q (q (w 0x104c35446178826 0xf0e20983c28c33 0x1642316c4130e69 0x104c54645918826) (w 0x193e209888a8c77 0x3a1232bc41316dd 0x104c50c46618826 0x19f62098eb88cd7)) (q (w 0x3b2a33fc4131061 0x104c4c446818826 0x1a162098f4c8d07 0x132a346c4131dd1) (w 0x104c00a44cb8826 0x12d620984b4802b 0x262a123c413048d 0x104c05446a98826))))))))) (q (q (q (q (q (q (q (q (w 0x1ab62098aa48153 0x344a364c4131975 0x104c0fd46cd8826 0x11c6209847083f7) (w 0x19b2367c413160d 0x104c581466d8826 0x104e2098eb48da3 0x123a36fc6f50a6d)) (q (w 0x9f43ec46eb8dde 0x268c248427d9c22 0x1bc61cc84908ddb 0x1be60ab8add1c39) (w 0x1692029c05302b5 0x2a5237fc2211b8e 0x4040ac470189e2 0x118c04f86968e07))) (q (q (w 0x11b404986968e0b 0x11b601e824c8127 0x3aa2387c437115d 0x5c40f58aa700da) (w 0x291c3a888d08e23 0x209446c842910fe 0x9442b808b0502 0x17c0b580fd023a)) (q (w 0x1c443e781830f12 0x79c335471182e2 0x24041058565060e 0x11842328aef073e) (w 0x1b84226838106fe 0x187c00186a30d96 0xb84148828b1922 0x2a6c46581c505c6)))) (q (q (q (w 0x12dc02d805710fe 0x1a7439f892102ba 0x157c24286310dea 0xca429b85151cc2) (w 0x21ac00a883f01aa 0x3f43f780ad1012 0x2aec3c4401586b6 0x2d141428cc483cf)) (q (w 0x37c07080a5010a 0xd54278814a86ff 0xa0c1428cc5002a 0x25e200ac7ad06fe) (w 0x54042801701ca 0x215c45081e7104a 0x45c08c80330062 0x1eb445f803b0056))) (q (q (w 0xc4c66240158f12 0xe0620e8efc83cf 0x1f3a0f3c31503cd 0x34dc6624015802a) (w 0x1140f3837306aa 0xe441de83808e2b 0xd546b884bb08f2 0xa140418cc5014a)) (q (w 0x11402381e70e2a 0x3b4a1c0c7cf117e 0xd5c1aa8cc5050a 0x1f3c1c0837f0282) (w 0xe06318853686ff 0x8c047447982ba 0xd5466280170e2b 0x2a4238bc1e706e6))))) (q (q (q (q (w 0x1fc1428cc5014a 0x3345a247178e2e 0xdfc38b804506ae 0x1eb43c487cf002a) (w 0x1fbc0bd817d02ee 0x50200ac1710e22 0xd5c5a280cd9dae 0x33121bfc283008a)) (q (w 0x1c461bf80a5061a 0x3c40a080171ee9 0x1c461bf81e70e22 0x4ec0f0c1e11989) (w 0x331238bc1e7014a 0x3c400b80830a16 0xdfc0f387110e2e 0x5f40bb87890f9e))) (q (q (w 0x540b881690fde 0xdcc04180f086ff 0x3bf2099c1370266 0x52c0408c1d0836) (w 0x64662835506e6 0x22fc07880f5002e 0x2940f0413783ce 0x79c0998137026a)) (q (w 0x22c02584788267 0x3bc24e8891018a 0x3b5c0a584e3011e 0x2d14668830f107e) (w 0x4cc141804506ae 0x5dc3c487cf01fa 0xdfc00a817102fa 0x4cc5b087ee8267)))) (q (q (q (w 0x4ce00a817106fe 0x1fbc3c4805f02d9 0x4cc3d6817b030a 0x215a00ac171002a) (w 0x14ba099c35b139a 0x3ac04741379366 0x5445741e18286 0x79e0d78588802b)) (q (w 0x5a2187c20b0ae1 0xef455c437f8326 0x391c13b88e8877b 0x48427544e3829a) (w 0x162619d87008a17 0x87c54282410371 0x1c0622183288483 0x1362388c44309b1))) (q (q (w 0xd412946f38de6 0x8d4117832684a7 0x1c6614982e28e2f 0x89a38ec0351a45) (w 0x1bcc4aa422784a6 0x1440ac4253821a 0x214c33f882a8de7 0x110c25f472192b2)) (q (w 0x1ca622184908e4f 0x2a605486f91095 0x123237cc7330a4d 0xefa05ac4b1016a) (w 0x13fc32743bf89fe 0x1cd637784908c9f 0x110c34cc6990a5d 0x6840d285988e6f)))))) (q (q (q (q (q (w 0x1d1602d815c8e83 0x13640ae840f0921 0x181608186048e8f 0x122a317c62f0abd) (w 0x4f4047474989ee 0x1d2e1a98336827b 0x84c1a8827b19a5 0x1d5638f855e8e9b)) (q (w 0x1d6e2d48e611619 0x12da3aec1db04d1 0xf44317475f89f2 0x1d8634387208c5f) (w 0x1d8e1ad89cd1055 0x294a3b8c17d0fb1 0x1de612e825f0f3e 0x172404d84610d2d))) (q (q (w 0x56400486f50d02 0x4042bf85370c62 0xf4a2e4c4df076e 0x12a4363469787e2) (w 0x109c6e4477b894a 0x1d7e083875e884f 0xe64375c6eb0a6d 0x1e7e2f186068f07)) (q (w 0x14da3dbcadf0905 0x1fd624187d78dde 0x1f8a3aac7550b31 0x1ff63b3848f1d92) (w 0x14523b0c7610a29 0x178c2e74815965a 0x207614985709033 0x207e3b482ff0f15)))) (q (q (q (w 0x2086247899f1481 0xddc1bd859310d1 0x1244230844e9047 0x27644484827891e) (w 0x88c2d24829818a 0xd8c198483187d2 0x1c5638a808c86c7 0x24f2424c19719d1)) (q (w 0x21c6110826b03da 0x3c407a83c5153d 0x21e60ce808e878b 0x1bb606286ed1821) (w 0x1ea2445cc7b0a4d 0x22363f588ab02f6 0x1da245fc9f71155 0x35ec24648e5895a))) (q (q (w 0x23a629389a109be 0x1682394c3990e51 0x35143f248eb87c6 0x4de09b8a9491ef) (w 0xcda47fc3a90a3d 0xe044aa49059bbe 0x19f627b867c920f 0x11e2484c3c915b1)) (q (w 0x123a486c14d06c6 0x2446256890f8172 0x34a489caa10661 0xb444e6819312fe) (w 0x2c546cf491f9396 0xcc4489891f00e2 0xb4453e8e509227 0x2bd2489c3311226))))) (q (q (q (q (w 0x20444e6881b032a 0x244c1b082d106b6 0xcc4010871b0662 0xa046ca89748663) (w 0x846664811832a 0xcc6198814d1037 0x137646f84dd0fc9 0x1f92489c1951841)) (q (w 0xcbc665491f80a2 0x248e255848a865f 0x522492ca3701f1 0x381c2a241498ab2) (w 0xdca2acc9f908ae 0x24a60ce8285062a 0x24fa209c3650825 0xd6c381493f86c2))) (q (q (w 0x250621583308e07 0x11c21b2c3650d59 0xd6c3684471829a 0x1b46019871c8d5b) (w 0x902382c3790e09 0x12143fe4241823a 0x61ad80008e3b 0xdf22e4c35b0b91)) (q (w 0x1ac120437d86c2 0x10a421b805c8483 0x250e25588d28ffb 0x1ae42ee49458d92) (w 0x1bc606286f08d73 0x1b9c608894f091d 0x1b9e38386fb0ca6 0x1f124a4c3431639)))) (q (q (q (w 0x4bc469494b820e 0x1f443c588a31b7e 0x110c51e412f91b6 0x225c1df87c4929f) (w 0x222a4a8c8b3109a 0x256645588af117e 0x1e8a4adcd8109bd 0x2d524b3cf311586)) (q (w 0x30fc3f849698b76 0x1e443f187e50fe6 0x1e84059883292d7 0xbfc059850692db) (w 0x25e63f287a31162 0x4944c3c0250295 0x3d40ce801e824b 0xbfc28940f781ee))) (q (q (w 0x21cc08688469313 0x25e441a498b8fbe 0x85e10b875c9323 0x22924cac4291315) (w 0x2cc2bf499d9a9e 0x18ba4cfc8350f46 0x225c43a88ad08de 0x172627c85c88c5f)) (q (w 0x220a4d1ce3d0fc9 0x14c3bf49a589ee 0x4940a2417982f2 0x26964d28872824b) (w 0x13ba4d5c3990905 0x169222dc4eb08b6 0x3a820a4c59d0292 0x31e25984b9018e))))))) (q (q (q (q (q (q (w 0x159207fc3e701fd 0x12c2e184170726 0x16761be893f038a 0x22c044819715b5) (w 0x20ec06287ea8113 0x12342418cab1a4e 0x20ec6368840935b 0x120c4d686e89387)) (q (w 0x26b6771848a8dd3 0x7ea4eecf310fc9 0xa4c1ae49df8946 0xe64062895c86bb) (w 0x1b7e36f852492bb 0x27c61cc853b1675 0x1eea4fac02b066d 0x381442581031c36))) (q (q (w 0xa1400d871493ef 0x1c5610586828037 0x22724fccedb1065 0x228c44f888513e2) (w 0x1c045c38698910b 0x2a642b049f18886 0x280601087b893f7 0x34e2501ca97016d)) (q (w 0x2fc7194a058812 0x284621c84cc817f 0x28660f481e30ac5 0x287622984c10939) (w 0x28c642a853b10a5 0x317a51acd291079 0x82c49f4a3780e2 0x2fcc1de83909473)))) (q (q (q (w 0x24e1dd8092947f 0x8421ddc6dd0821 0xe040ac42118ce6 0x1b761a78ef08703) (w 0x1a0a521c34f18c9 0xe42523c6190eb2 0x1362526cc5b1a8e 0x174a52ac443021a)) (q (w 0xf4a530c2890df2 0x15441fa8235190a 0x22f46d8888887a7 0x22262a9854d1132) (w 0x1df43c5894f0f19 0x236435e88d0929f 0x123235ec8cb11ae 0x100c0a34a6b8dde))) (q (q (w 0x1132024c049049a 0x1bd426c84b708c6 0xcc4340853715de 0xb9603782e4889b) (w 0xf7401f8ddf006d 0x1f1201fc063126a 0x7fc3df806319da 0xf760ff87bf0836)) (q (w 0x9bc00881c51401 0x10741c989ed0376 0x1f443e5855f1242 0x30c4d487b29403) (w 0x12ac24787b7015a 0x1ed43e3842f0866 0x26843e180330fa2 0x1f0420e83930a4e))))) (q (q (q (q (w 0xbc50083e71262 0x1efc1ee8331006a 0x7ea0ffc7c503fe 0x1a621eec5790956) (w 0x23fc20e47b58872 0x1f062de879e8f6f 0x12fa143c2870b3d 0x324473d47c793ae)) (q (w 0x23fe1058407127e 0x19dc648837d0a7d 0x9cc13a86230356 0x23fe1058e4b11fe) (w 0xdfa35ccb190d71 0xa0469c437f8192 0x27345a9876293af 0x185e70586169403))) (q (q (w 0x2cf2539c54314ad 0x12b60c084ad0172 0x26dc0e88a430a8d 0xcc20e8c22114de) (w 0xcc2537c35b0622 0x29bc4e68195140a 0x21d240dc81b0042 0x2caa502c8ad0dbe)) (q (w 0xd6c0ad8157009a 0x6840d2859494df 0x29ee74084de94f3 0x65445789410f11) (w 0x8441f813306c6 0x1c3e38787888267 0x2506033819502d5 0x6545564a7d8e1e)))) (q (q (q (w 0x47453e8db9150b 0x2a1e17f88d694fb 0x2a1c05981330a0d 0x1fbc1448021107e) (w 0x12ac3644a8794fa 0x2a360ce8d168d93 0x232c6cb82250a91 0x80c33581bb038a)) (q (w 0x2a341b982711772 0x4cc54387ad115e 0x6bc5db883f104a 0x2a1e01082a7057a) (w 0x194c0ac805b1cad 0x5407e81330a2a 0x2a1c53e87ef104a 0x194c0998514950f))) (q (q (w 0x1bce0ba86f2951b 0xd9c548c3691759 0x325c0ee89c90e5e 0x2244056887f13b2) (w 0x1b040ab804b00b6 0x1bcc3c4801502b2 0x8441f88250266 0x1f3a379ca8d150e)) (q (w 0xbb654386f305da 0x10dc3c48017142d 0x22bc397836b06d2 0xbb407e83350672) (w 0x26c438742ed950e 0xbb617687ef0326 0x20fc09980b309b5 0x186a1b5c7ad0042)))))) (q (q (q (q (q (w 0xb844dd8095000e 0x10cc21780db01ba 0x2624322869d08d6 0xbfc28a84df0a0e) (w 0x202446b88af097a 0x20fc09988bd10d6 0x1e17687ad0042 0x22bc65281951a2d)) (q (w 0xdac3f78007015a 0x15fa003c01505da 0x18143e7835311e6 0x2a1c09985150ca6) (w 0x54010883f0166 0xbb43d68a7d0fde 0x3f42bf40959142 0x327430a436b8266))) (q (q (w 0x14bc2d486d11366 0x297419d834f11a2 0x25446c836b066a 0x2cc0258a870266) (w 0x5443f8021107e 0x1c53e87ef00b6 0x1e17687ad104a 0x183c25c84690b1d)) (q (w 0x27b422684f70b52 0x71446b88d914f6 0xc31488cb0dc2 0x2406280bb1052) (w 0x1a0438989b30096 0x149c29789070afe 0x22f44358809002a 0x21fc010883f0266)))) (q (q (q (w 0x1fbc4578825021a 0x256450800710ae 0x4cc58484ab11ad 0xe4c59c42ed915e) (w 0x2e417f891105c2 0x228417688d886d7 0x1b451242ed802a 0x12f446b444d90fe)) (q (w 0x181458488d88c0b 0x11343d680150266 0x25417688a11122 0x2564578429115e) (w 0x26d2176c429115d 0x18c52d444d823e 0x22443a983a90a92 0x24e2302c8d70956))) (q (q (w 0x4cc30284df09e2 0x15c4c04605802a 0x9cc13a837d0cae 0x23b446886bd0416) (w 0x1fbc30288cb0a8e 0x10dc3c4819d089a 0x20fc45e886b1012 0x254176887f0042)) (q (w 0x215c1e1872b115e 0x256003882511b2 0x18ac10280390cbd 0x7ec4b0863d0b86) (w 0x1824306843714f6 0xbfc28285030bd6 0x1eb461d8a2d097a 0x149c39588f5012a))))) (q (q (q (q (w 0x22bc46b88d90786 0x20fc0038857002a 0x22f443588090042 0x1362003c8250266) (w 0x1bd4085857f0136 0x65c0f040158a6e 0xe64255848e8073 0x65e08889c0812b)) (q (w 0x171463685831a19 0xbb617f82e083c3 0x330a226c4b1121d 0x2f43a344b1886e) (w 0x12c40034605888a 0x1fbc05680ca8963 0xdac37186eb0f5a 0x232c1d488910956))) (q (q (w 0x6ec1c9856b13da 0x1c034826d083a 0x149c38989a112fa 0x8441f84b10266) (w 0x1e68b8efd11ae 0x209a065cefb02d9 0x1c45741338dca 0x13ac2c48336800f)) (q (w 0x2b642ca83c90406 0x16fc335436b8b52 0x12c62af89211afa 0x4ae0958129180d) (w 0x37922b5c4570d4d 0x178c3ad4589868a 0x16ac10485948c13 0x18f61a286188c1b)))) (q (q (q (w 0x379434684d30d31 0x1a269c5e30526 0x13d44dd464599ca 0x82c32b44f389e6) (w 0xa2c14888fe89eb 0x13d4343871f0526 0x343a32bc5150abe 0x1ccc2e7853911da)) (q (w 0x3cb44ab465f8a4e 0x12ea353c02102e2 0x315a166c2cd0232 0x17e423dc45708f6) (w 0x7ac01082cd0bee 0x2ed423d85f6859b 0x7ac01082cd06aa 0x91c3ab87aa859b))) (q (q (w 0xb34278850f0bea 0x1ec40108df10bc2 0x33c56942cd82e2 0x843d3845708f7) (w 0xef61de8d0e8977 0xa4c2fbc7b518ad 0x2f341de80070f32 0x1af63d187970f4e)) (q (w 0x46c19a82890bed 0x91c3d583bd0d7a 0x37c425d80070bc6 0x1ebc3d187b103d6) (w 0x1e9c5e684f10042 0x14d427243bd8a22 0xd2c149865e8977 0x1eac11a865d0d6a)))))))) (q (q (q (q (q (q (w 0x1e4c1238de50c0e 0x843cb81270f4a 0x12ec17e85330bc6 0x1e5c0b887b11be2) (w 0x8d63d180070042 0x115c2fbc11909d1 0x5c43d783bd046a 0x35044b24235855a)) (q (w 0xef4288847a877b 0xef63d384570bba 0xbd41de84bb000d 0x1ebc353828506e6) (w 0x1ec40108df1046a 0x1e8c0b881eb0f22 0x1ae42b54235859a 0x35ea1dec33b08ae))) (q (q (w 0x1a346f285d101fa 0xef400385e30526 0x145429386330e66 0xcec1a987990f5e) (w 0x37c43cb82cd046a 0x8d60b887b10042 0x1da4513806d1a5d 0x8d63d1823505e2)) (q (w 0x3cc4166c6351c31 0x8d63d18171046a 0x1ec21decc1f0ae5 0xef40dd89d1068a) (w 0x843cb80070526 0x169436f87aa877b 0xc3c3d5447b89f2 0x1e7440887950b4a)))) (q (q (q (w 0x37c41de854708f6 0x2b401880fd07b6 0x4743cc829302da 0x843cb8007038e) (w 0x1e8c02f816b004a 0x1e641df87b0838f 0x1e840e3816b023a 0x5c43c78f3100be)) (q (w 0x188a0e3c2350f46 0x281c30c82dd056a 0xdf413a822b1302 0x2ba43d48e1f0cfe) (w 0x1e4c48680ad0182 0x145434e87a50f36 0x1bd425b83c9122a 0x1e5c19485370872))) (q (q (w 0x4340b880211be2 0x10a43ce82350f42 0x71c0f587910f46 0xf661ec8006877b) (w 0x1446086847b8d1a 0x37da2b5c1f50f29 0x12ec003856b15fa 0xcec1b982f5142a)) (q (w 0x13dc19484390a22 0x4343ca82810f62 0x1e8429781eb0f22 0x1e5c0e387af046a) (w 0x5c40108df10f46 0x144429983bc8a23 0x5f445843bd8f46 0x1372288c7f10f16))))) (q (q (q (q (w 0x13843bf80c500a2 0x10dc1ce44dd906a 0x15ce1c98c168ad7 0x159a2d2c5df000d) (w 0xa3c19245738ae6 0x10e4535428f867a 0x177e08f89c08ba3 0x3a7c49a8529066d)) (q (w 0x9bc0308d988a53 0x14a030c5291102 0x175c6454053934e 0x224c54b83ad025e) (w 0x5d402980ad018a 0xbc3c583530fa2 0x76c0f6826b192a 0x1fc41b180610376))) (q (q (w 0x14a444088c30482 0x2abc420833718a2 0x31f2029c3390512 0x2d5a029c0530042) (w 0x1bc471406181fa 0x5d620584b6825f 0x26320f6c05b0701 0x9060d081a3033e)) (q (w 0xe0627e85af0c0d 0x288a2d7c10b0c09 0x20522ebcb370be6 0xd8440e829304ae) (w 0x18164e980068be7 0x1a30ccd4b0fe1 0xa7c003445788ae 0xa861508006853f)))) (q (q (q (w 0x1a2edc5db000d 0x177400345d98bb2 0x150e2a180068bbb 0x15222fac5c70be9) (w 0x171c15345498b8e 0x11762e3845c854f 0x1a229c453000d 0x171c155445588aa)) (q (w 0x197654b80068557 0x1a2a3c5c70a8d 0x2cc4003465f956e 0x1ad659b80068d4f) (w 0x1a35ec8fb000d 0x2e6400346f38e7a 0x1cbe2e38b908e1f 0x1a39ec8dd000d))) (q (q (w 0x171c5ea474797c6 0x1e3e54180068f13 0x1a161c2c3000d 0x171c5dc479596ee) (w 0x1eb666e80068f4f 0x1a3dac5c71a35 0x34ec00347cf9332 0x20262e38db48fdf)) (q (w 0x1a40ac5c71b6d 0x37bc003482593fa 0x20fe6ee80069053 0x1a28bc517000d) (w 0x30d400348579c56 0x1d4e2e3875290d7 0x1a354c5c70d51 0x2dc003487f96ea)))))) (q (q (q (q (q (w 0x22464978006816f 0x1a169c2d3000d 0x171c21a43bf877e 0x89e2e38226886b) (w 0x1a368c5c70da1 0x171c720489399ce 0x193e32780069143 0x1a457c5c712b1)) (q (w 0x254400345598ab2 0x232e4e28006917b 0x1a22dc5c708b5 0x1d5c00348d19406) (w 0x1b7636e80068eaf 0x1a46bca43000d 0x29cc00348d9949a 0x1ae635c800691bb))) (q (q (w 0x1a2e3c5c71111 0x175c0034889943a 0x49c2c388bc800f 0x26cc4ea8985109a) (w 0x22cc44b881b0a5e 0x175e31e88b28b0f 0x34e2354c81b0d51 0xb92479c37118fe)) (q (w 0x84479807113b2 0x206c27f86de91e7 0x23ce08e88f28dbf 0x13fc1a28591064d) (w 0x88c62f4591820e 0x20a413748fb80d6 0x29241708a410376 0x14ec73e48ff823e)))) (q (q (q (w 0x21ec43e89078abe 0x12ac451490f8662 0x206c0084911912e 0x21542e68852922b) (w 0x24e62bc8d7c925f 0x1fb24a8c2930a0d 0xc3a4abc7cd02ee 0x1640ae49598526)) (q (w 0x41e0838700931b 0x1b3a4ccc71b0fb1 0x1c6c66649a78302 0x162628285889363) (w 0x20ac3ec833b1a41 0x16240b881771bca 0x1ee425186cf0a0a 0x20d442089b11086))) (q (q (w 0x1f5e3eb8d48936b 0x10e43e084f11a81 0xa246e18a3d0c02 0x128c42086fd1086) (w 0x1ccc730873f136a 0x210a4e2c7630a4e 0x18024e8c83509ee 0x27444218dc30f82)) (q (w 0x1cfc42087630946 0x271441987631cc2 0xd0c19f869e938b 0x13946f2860103d2) (w 0x128c3fb88371b86 0x1a7e0bd88431082 0x13c473084df0e7e 0x1f643b188350946))))) (q (q (q (q (w 0x137a4e8c9c51056 0x1cfc41a84a30d3e 0x38d234fc7631cc2 0xee4363862b0686) (w 0x20b43fb88370602 0x1cfc30081e90e9e 0x1702180c4a31cc2 0x160436386bf0d4a)) (q (w 0x18040f483010bce 0x370c27285030a02 0x1fdc41b869f1086 0x210441a84a3105a) (w 0x1ccc730874f0e7e 0x20ac3ec87630a4e 0x5ec4cc4301938a 0x20d40bb87d88b83))) (q (q (w 0x3bc047469f8e36 0x274e6b7808e938b 0xf1234fc69f0f71 0x3ce24fec38b0902) (w 0xdca501c69f02e2 0x287634f81710276 0x3540a189d111a1 0xec031802f0056)) (q (w 0x5c407d80f100be 0x23a501ca030d3e 0x35bc5018171143a 0x23e34f8a03014a) (w 0x1140b8831313a5 0x23e047869f18e2 0x29c1c8802d0091 0x1a7c0b888390282)))) (q (w 0x5824e9c69f18ce 0x274c62980a506aa 0x5c00c802b0d3e 0x1f6047807d0102) (w 0x23c00b8c670d3d 0x59c06f811293a7 0x23c34f81710222 0x89c9d300fa)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,1805979736741134342),(3,8671010171515831754866),(8,11677450286),(10,3357640721874572009491),(13,954875282531287185),(16,183),(28,544759208005242478348265988236),(31,13893214353),(36,507612242114560930430376452250),(41,8486344543255389225080),(42,927828394320977935),(48,102816283861019),(62,6715303973297454497825),(68,60150553536432805996773516),(71,6715303973296984735777),(72,6973661979718022447240),(73,2028471240184499819158772492869638),(74,103367622153040725921095702),(84,708167595791297905581151739926),(85,534854176828936409132123234440),(87,70726772624412777812230184),(88,12550791329),(90,12618117929806504124441),(91,995415378846400626),(95,93694961032858202682998803),(99,4237311749011205331784642703592996993310720034),(101,767573302913578935202796208183),(102,3813551096499689358700880822673548),(104,129204428857489),(123,65289373785574159936569492),(127,1026941125456887965),(131,34760011924705550338056221),(137,6715330999293399449633),(146,544759510679549847462653173908),(149,114852565094406978030247963),(151,11745222776),(152,12765583798204147130397),(153,1010262439420710375717817466898),(155,563008783467921468),(156,129207784661167),(158,66799645508284469707153544),(159,14832607381),(164,1058470170803470504),(171,10551816850933027127318),(172,10551816850933027127310),(173,10551816850933027094542),(174,10551816850382935736334),(175,1612398076126617698),(176,56825306493165181198278796),(177,55616786528941771532173456),(178,87421510402193),(185,118211593576471),(186,12765561280205808680975),(188,708145227342874324502325698582),(196,708167594758010030823435526176),(203,96218006151325),(213,14905419600110310195234),(223,12550791313),(227,7932802596809591758872),(229,10847144907794660253702),(230,1695815),(231,203417369329699),(232,8671005667914660831374),(234,842269898684211353),(236,15772434607),(240,61146942259951145649687419750562758690),(243,15638003893),(245,10671595665),(246,2914864812663677116442),(249,1040455770481934478),(250,12416573609),(252,856725236946700783730016108570),(253,544992735422562360),(255,1277980),(259,2170465435547780508135207559380998),(262,19949416053143706691321862),(263,1342130966160048171),(264,1819512527466627115),(267,71032878224385271357874344),(275,70730241085226080816947315),(282,986406526094942232),(283,124523344187269095199424524),(286,534846318737317434148089176200),(287,747764146627700804244639965211),(288,247723820377620494),(289,164713282643592123120496281015056517685282),(290,842274296999182481),(291,563013732277125182),(293,1819518574713471015),(297,27506087995559712257204238),(298,777488611213829415970521333810),(300,13651540942794041221170),(306,94905289043713214034190362),(316,108861315989601),(318,963870386419859479),(323,129207784415402),(326,13651153627726985224245),(327,11585073224685896048666),(330,2454431559676346891791624455864337),(331,11289668611578937106450),(332,13909362977973501091862),(333,11289920815357093109778),(334,7600743172038122463310),(335,100617462112370),(336,102816485367922),(337,103366643826845),(339,100067639189619),(340,113810192195741),(341,102266796662899),(344,67133275189388981916361330632406958114),(349,127243722429311588778786836),(353,1017933926738862194),(354,102816753819802),(356,1695942),(358,66194592298162647231897633),(361,571997215002210520882378014834),(370,1035941726299537583),(371,1058470167984726170),(372,1053963823470985419),(373,114856586921469712085499964),(374,93696215411453014768295958),(375,12765561280206010277919),(376,86871620321313),(377,1687676),(384,8006706671093661196342),(385,113260369256545),(388,968361341327909006),(389,13208413748960497688583),(390,761196308224680076),(391,481917599077490714),(392,12482895930),(401,1414163272303001642),(402,1414163272303001626),(403,1414163272302936090),(404,414381199000584218),(407,851283145722814619),(408,639039),(429,516155),(430,37783396492986988307603485),(431,129207784276138),(433,10603716663),(434,708167595791243854139286085654),(437,940943845724080294949532033122),(439,14832845001),(440,13825745055),(446,463901001343385614),(447,118208171557017),(448,563013731203260478),(449,14794739153262386675778),(452,12550774941),(461,2028456387322359838346025126608914),(462,8486322008206566809616),(463,12027664488512367419398),(464,12027736546106405347334),(466,127007486197961),(469,2914833287466285522969),(470,1035946125889749142),(471,126458401571015),(477,1932087675817869326),(478,7932784578557020217368),(479,563012631691485213),(481,3473467),(482,564567458592767445992035500180),(483,11585118278274758623261),(485,2028466291749516073564784185065478),(489,269898132273184108093777444898),(490,1486246156383649867),(491,1486246157188956235),(492,1032479775902164654429017956383),(493,111611168940177),(494,4464575989931483578424),(502,1015887),(507,20106885878558996460207921833785753618),(510,921139219441970303187357696050),(515,11142315338119512449038),(520,1504245711217672206),(521,10551893420373096783894),(524,113813011087375),(531,1837523629186342978),(536,4237642543515028428393852107909265964690407458),(538,113257550340174),(544,1612413468148555814),(548,13825949754),(549,12470404365078758055954),(550,12618117929805699014681),(551,12470512453668838203410),(553,118211795902578),(554,120410819158130),(555,120410953375858),(556,13356496664934795034666),(557,986405979695562867),(558,119860996235379),(566,8707709976289488486545),(567,15704367200),(568,708167596529302768272017711126),(570,96217938911328),(571,309521584070553912365539541018),(572,279240221072211982),(573,8458074319052376615179318118834202),(574,129202281103457),(577,1540279456911474758),(581,1585320401323098144),(582,1540279456911474710),(583,1540279456911376406),(584,1540278906820018198),(585,990912328638873743),(598,240188176125317708434662203417),(600,284759156212289098495287443494),(602,544992185666748472),(603,1558296054712582170),(605,37783396492990287043821601),(607,1558296054712647706),(612,14564376728),(613,20605488388509700368837798718706532384),(614,1558296054712647754),(617,309521584070549409865490980919),(618,103916399476766),(620,1558295504352788506),(621,279240771163570190),(622,38218996708215087504283411524578705439),(623,436899747295903776),(624,1035927976296177703),(625,1360112928807968785),(626,4612231017210124419128),(627,10551803340134145040406),(630,986403780672307293),(633,117269494288334069109948482),(634,20771357899574858552920570202153041951),(643,279253966913945622),(644,4464503913093844582425),(645,990912328102273183),(646,2515266406971510306941989988876316),(648,86871083253793),(649,544999332492329016),(650,3539006),(651,986407080079573106),(652,981886981669904411),(653,4612208489316584243260),(654,11585118260682304167978),(655,1753174),(656,10551974491763392094230),(657,193138595101796551330933891078),(658,12765628834750780792858),(659,3440702),(660,932347938948333688),(661,26296202859679909463449614),(662,2914864804417272758289),(663,3407934),(667,3506238),(670,194620672491619),(671,194621209362531),(672,194621209395299),(673,129208120270962),(674,15705358563),(675,15436898419),(676,15705333875),(684,70730241089731879131857010),(687,3473470),(692,11437373169657520111647),(693,8486322008209922318375),(696,32438948806682),(697,108206498447123605403295782),(703,279240771163602966),(706,15638249672),(707,119859250462749),(708,37783396492990287043846173),(710,3383355),(711,247614002861602096447494873094),(712,940939013525403961419945697309),(718,886456349665575011599486672938),(721,8670987648569556943002),(722,124258908258418),(723,846849518089030855946956030024),(727,7018560560291902968517783527350291),(729,14020088496555383291949),(731,3394610777814538248221),(732,1067481765285863566),(733,15906472108),(736,819708462119526425),(739,1666451723256750181),(740,2028481148238286038349670804348957),(742,4243233078742872473638),(744,1932160244524965910),(746,522480785270915134),(747,432378003176267802),(748,134155586912370),(749,134155586650226),(750,134154512908402),(751,120408268603551),(754,549957784193497929607120731413282958934050),(755,544999333499174974),(758,13724918087124272185396),(759,931043344219167655751412547668),(760,11585073225236054728730),(761,34758794277445106273533967),(762,16443408499),(763,120960977617053),(764,16443408564),(770,1062978720179241074),(771,563013732344234046),(772,4612231017211399487548),(773,129207784399023),(774,1630361895557357613),(779,102266796621887),(780,711652310518538270),(781,1751936541212688390),(782,14698537102),(783,1769950939722170374),(784,1787965338231652358),(785,14315123789751604543522),(786,2312442300355490579888528234397714),(787,1823994135250616326),(788,1842008533760098310),(789,15089887040847405711394),(790,563008783870550058),(791,8634058124470977544234),(792,3514655),(793,3547451),(794,120407261962385),(795,779210706197266572),(796,128651249950816),(797,481918149437308975),(798,562982392370012186),(801,3514649),(802,1058472919313989746),(803,960671695881713977011655163933),(804,3383583),(807,1032495794575179479080858001434),(808,297135834677144667480610062360),(809,3547423),(811,20771357899574858663619051791698903071),(812,1414234198319259698),(813,14647165183078376472610),(814,986406529451376754),(815,1017933926604423282),(816,4243233078743140909098),(817,113811198918822),(818,810742502202245148),(821,279249568330498086),(822,62265435778904875726471230),(823,3186987),(826,127008023109791),(827,3187043),(828,3187015),(829,3219787),(830,309514329630169992153807454239),(831,463901001410535438),(832,436899196801892378),(833,32989308600346),(834,12987435652984156684320),(835,3547439),(836,127006881923177),(837,11326751249810657181730),(838,517946946456313882),(840,13825605728),(841,6862873393145009618976),(842,8523422700980582056135),(843,181425459019851),(844,522480784197009458),(846,3547447),(847,100066027552801),(850,3350841),(851,124259042738290),(852,981870488392040508),(853,32644945066126123295170586),(854,409860003831472150),(855,842274297200484505),(857,247606446115881701997610811420),(858,8671010171515966210162),(860,8154406740417702183026),(861,3318099),(862,1058473471284658290),(863,14942313105852063088706),(864,10551929453568162258970),(865,117660227149882),(866,111229809129357253850562576),(867,15052993570294320398402),(868,106390084357094681826557981),(870,106393515834328600525152288),(871,4612122915973915475997),(872,914333540908695667),(875,30225285546890752019488808),(877,3481935),(878,102816485163122),(879,4612167953620597448730),(881,396364600662482975),(883,874048232893662331517752565782),(884,846820507706706249576388157522),(885,396364600662540310),(886,26297162157928485549760526),(887,3514711),(888,103366957998188231465033759),(889,124259646742642),(890,3514715),(891,125357010518173),(892,3039294),(894,120409074057373),(895,1058470169864003759),(896,4243165518152533000218),(897,10551803340134145040398),(898,247616118444883924500303011846),(900,2454431560583041301546289728946210),(903,1062978720179503218),(904,12765664862997775466522),(905,3449191),(906,481918149437284378),(907,1414190210337841178),(908,93695994050526330417889302),(909,12215115830),(910,846816880043695580120248672326),(911,3481963),(912,747786514375157185341655736334),(913,34456821090472030252523526),(915,12765664863547799822362),(916,103367400792108542871592982),(917,3481969),(918,86441553801710807428620317),(919,8523377665534265466995),(920,3416435),(921,3449203),(922,1932092074401251350),(923,4280162589091381624882),(926,986407080079966322),(928,199018785882147),(929,963869287847886937),(930,86441110967258649601458198),(931,9003029041347177382002),(932,12987070831177367224352),(933,102815746990234),(934,12550791341),(936,15772278943),(937,1040455773166624883),(938,481939041164967978),(939,1058466323385000050),(940,247607957310063223079140941863),(941,563013732276879420),(942,8486322025807343861928),(943,12765583798203610259485),(944,579425458483194294470552444942),(945,100066296062006),(946,34760417753075723381891134),(947,12618090910408166268998),(952,6715326464901339422737),(956,747786512751654489700100784142),(957,123314123386405015691821122),(961,3800425643785434152982),(964,8670987648570161225843),(967,8338914727845095194738),(970,1058472919716937842),(975,4612231017211466842174),(979,842273197286178931),(982,124257230536818),(986,648584874647511056),(987,127007485706326),(992,4612231017211265515582),(995,1544785255830536218),(999,124256894992498),(1003,4243161012903638188054),(1006,9664692321),(1015,1099002568590942322),(1018,396364601467912254),(1022,1216025228791111686),(1028,15368888435),(1032,113811198828689),(1034,810742502201925747),(1035,26296202859679909463449626),(1036,13651153631026661310514),(1037,63),(1038,517946396431958042),(1039,684626312023171088),(1040,284752808613717738307371589654),(1041,199027308986435),(1042,1017928976990388338),(1043,846853145309220564801958363154),(1044,120410953048178),(1048,129207784562863),(1055,440744437123730365029233950746),(1060,65289410557456870878118033),(1067,8412701704137785655410),(1077,1058472919582457970),(1080,1058448728514699406),(1084,792717656788664456),(1087,8670956114024571551858),(1090,886435798775263908915116195919),(1091,120409073991837),(1092,968391028141899890),(1093,468430992672538662),(1094,1035914785915191329),(1096,990912328974811250),(1097,1058473471284396146),(1098,117656066662489),(1104,16443449459),(1111,70730646467700851309264934),(1115,86871888756769),(1118,981886983818068064),(1119,1053968764360220768),(1123,14020376745076430102620),(1125,15369388146),(1128,8154429267762761384050),(1131,102816485294194),(1132,8671010171516301705330),(1134,129208119681138),(1135,95667176079409),(1136,13825409121),(1137,1687672),(1138,5608458770086332391440),(1139,196819561537571),(1140,542264284430116438528821035030),(1141,129758144340138),(1142,129207784661199),(1143,15435898976),(1144,126454038577241),(1145,118210050777247),(1146,3449209),(1147,119857371389982),(1148,837722313356206107),(1149,1058472368484507807),(1150,1026940026482163865),(1151,51512027216735803054871186942456168503),(1152,1693419988130259032),(1153,8486484160886587252763),(1154,113812071473306),(1155,4243237584543737692202),(1156,1630414673927823458),(1157,1103483075923673248),(1158,247715023680618510),(1159,70730646877534465519370282),(1160,119852807954519),(1161,113810125013137),(1162,1425454),(1163,725166411962130462),(1164,126453501706337),(1165,86871083065374),(1166,15772278959),(1167,711621520836927503),(1168,3481959),(1169,12987052816778924843040),(1170,455616342022563348727372882056),(1171,1058466873409683663),(1172,103365435662481),(1173,127008023109834),(1174,11585118260681968443421),(1175,579425458482892557694504747046),(1176,15503909071),(1177,1026937277166215368),(1178,1695899),(1179,9664462927),(1180,13208413755560050876454),(1181,129206509478030),(1182,1058448728514674830),(1183,11142297321521979711530),(1184,113810125045905),(1185,1053900593431257175),(1186,871580514429518622655745622045),(1187,851272699154243614),(1188,14020088509751536082989),(1189,702614324535320603),(1190,13892698183),(1191,111833681743350910123655184),(1192,4243030392569445408790),(1193,121509928083598),(1194,10551947470165694996494),(1195,8633787881006215995425),(1196,4243233054552609906714),(1197,62265435742876078438858784),(1198,257522661221303457866307723295),(1199,14020088512500382261301),(1200,1657391190573965353),(1201,10551974489564368805902),(1202,102266998014131),(1203,711654513232322591),(1204,129207784538284),(1205,8043492068445533765662),(1206,8043600154838469697559),(1207,968361891486441614),(1208,1040455772025569454),(1209,129207314800655),(1210,932341340871843994),(1211,6715330993792620085294),(1212,5829855727216297959474),(1213,3514721),(1214,3449143),(1215,118211393011887),(1216,247607957310063223078939590662),(1217,355810211233259542),(1218,3416379),(1219,8117414157133615947924),(1220,4464634531777159290905),(1221,8043708259925788049435),(1222,86441110967249853172858887),(1223,3481903),(1224,6715326495140727996466),(1225,1612398074918617126),(1226,8043708259925788205083),(1227,129206509101201),(1228,12214255646),(1229,86444136643141245315014673),(1230,1053962167894270027),(1231,55011733035043686388588570),(1232,3449175),(1233,927828391099752463),(1234,981897974974750798),(1235,4612122915973915451417),(1236,113810125045910),(1237,12618036865563303231567),(1238,8276094665860160089353458796740640),(1239,117659958714422),(1240,12214329398),(1241,3416445),(1242,977381185167450166),(1243,125356406612143),(1244,963869287847886934),(1245,14315123807345938333762),(1246,98967590600828),(1247,1035927981665935533),(1248,96218006151322),(1249,13577839566227331530800),(1250,65591051802122410878181516),(1251,113261912268854),(1252,12617998514),(1253,102816082550934),(1254,102816552321087),(1255,128658296356969),(1256,66801158240379355563712566),(1257,6973688999116762693665),(1258,3416411),(1259,13825876143),(1260,127008023109774),(1261,118211393167502),(1262,711654513232322590),(1263,977347646572707896),(1264,113811198836895),(1265,13893214350),(1266,6288294709540321106910483858055195),(1267,98967590600824),(1268,8486484121853924925523),(1269,851274898848587872),(1270,1612355193964904486),(1271,1040455773099507878),(1272,465521976333532556917394300990),(1273,8633787858466026315806),(1274,103366643761295),(1275,8043618172539943247899),(1276,8043618185727237677083),(1277,59485062437019639940397353020015870024),(1278,68916926138282329018409110),(1279,981870487116439579),(1280,100067236380735),(1282,70729760938410322925436954),(1283,14351864157160289329175),(1284,8296213655892576266989453028089870),(1285,14430101705),(1286,14631010397),(1287,129206173802669),(1288,1558361475721683018),(1289,13892722763),(1290,101717040799896),(1291,792727553399988360),(1292,1612345298024603689),(1293,8486484158686758821927),(1295,8523413693780991590574),(1296,15975362285431414972430),(1298,118208171548814),(1299,120407194837134),(1300,3652689537967054798854),(1301,6862832853051513225232),(1302,13872496542762679066649),(1303,86869271273502),(1304,8634112156672665083962),(1305,91277847263391892178780174),(1306,8634112154473641828406),(1307,8486434619096563007647),(1308,91277847448039477437923375),(1309,10671595662),(1310,13651153631026661179442),(1311,8670996655769617293516),(1312,11437499272096421175318),(1314,11437499272096421175334),(1315,247607957346974727824092749850),(1317,13208332681418425950255),(1319,14020088509751603503133),(1320,2941239),(1321,837748699420827695),(1322,104576326557677776622018591),(1323,15772434587),(1324,725166957623975991),(1325,1058466322848465038),(1326,129207314800782),(1327,1058466318485553230),(1328,806207561795256382),(1329,11437526291494759424041),(1330,125908511481958),(1331,1693419987257720888),(1332,27586958531725566733702461551460960173513735553030),(1334,96216797241383),(1335,7890565457472423925014783756255249),(1336,11437373169657520209951),(1338,711654512695975969),(1339,13651108582383788974135),(1340,199018853261347),(1341,1010196854678518973768101511200),(1343,11585037196439035723823),(1344,96218408771726),(1346,10671571089),(1348,3416427),(1349,123315045737123898500644930),(1351,977399330801049742),(1352,70124671235663605653512337),(1353,927808051544481870),(1354,1711436585058926652),(1357,1040449725315760270),(1358,96768768606367),(1361,118211594494102),(1363,87971601817742),(1364,8117553784115428565140),(1365,779210707002671252),(1366,87971601793169),(1368,102815948423322),(1369,1044962121573064870),(1375,120410617782426),(1376,86441406115155582617075737),(1382,3948017612972844769342),(1383,4612122917624525439038),(1384,2028466290842674116885172300431366),(1386,14765744338),(1388,1630371791766306890),(1391,247615514129579597174357114886),(1396,1040449725517127830),(1397,12765709902292852490266),(1398,1035907085977919535),(1399,32039412254177977467813894),(1401,968387730009694353),(1405,986376289995956366),(1408,1526756559844163590),(1412,4612122917624927993888),(1415,100067236364351),(1417,10201194520),(1419,972895731106570441),(1420,103916332564659),(1425,13892845727),(1429,117570471193471488694116358),(1436,127558852591655),(1437,1612355193965133894),(1440,14698537135),(1442,101166680875153),(1444,1058466873409683661),(1446,120410617757883),(1448,517249969341432039186687935647780430217282),(1451,102816283861146),(1453,1040450275608510671),(1455,1612380482799722594),(1457,10738720918),(1468,1058470171944542412),(1471,309517956149306867213540851746),(1472,252563344724350999822212415494),(1473,118761684885527),(1478,15436054633),(1479,14020088512500852416604),(1485,1044962121573015718),(1486,129207382007995),(1489,120960977158287),(1492,262474119626695491017844785186),(1497,127008761258150),(1501,103366643761309),(1502,129205234262173),(1505,136128068501605072126751667825461470355474),(1506,981863890114289680),(1507,129205167038618),(1510,1026942225773822109),(1512,8560329705972183711912),(1513,977399330532155534),(1517,65288783422205408773849233),(1526,113810192195729),(1527,1044962122311327951),(1528,932333094467485841),(1531,32040223946947669793529928),(1532,14698537158),(1533,8412701696994047139994),(1535,15772278926),(1536,15772434639),(1539,14020088512500852293692),(1542,128107534688406),(1544,10551929453568162258958),(1546,15772278929),(1547,113812742193227),(1548,13893156879),(1550,1026942225639629000),(1554,309521584144417456451582492706),(1561,100065222598710),(1563,12214460470),(1564,12550660253),(1566,1058448728716075162),(1568,96218408689806),(1569,14020088505352482938909),(1570,309521583849251543470790049826),(1571,12214992950),(1573,123615100291544634567647238),(1574,14020088496554242416693),(1576,102816485294234),(1582,113813011087535),(1583,1035927981598785678),(1584,124807925784691),(1585,113812742463647),(1589,1040428282691272873),(1590,1657391190574424112),(1592,101716369547318),(1594,37782879880552540019073050),(1595,1058470171944501402),(1600,10604380190),(1601,13060772240176380764199),(1603,11812593830),(1604,1612345848116092966),(1605,1058470169796755610),(1606,118207567044679),(1608,122406174417886809864421391),(1609,1040450275608436886),(1610,102816149790865),(1611,128108541436054),(1612,842274297200484497),(1615,13651113095330943262770),(1616,129207784546474),(1620,13825605711),(1621,12617969311018801094687),(1622,7563957791726800871560),(1624,13825720350),(1625,15369617505),(1626,13825916982),(1627,15436726374),(1628,7600896314770914394139),(1630,113260301656094),(1635,837768498281513018),(1637,96768768688283),(1642,113262180704314),(1644,465521978694990563564387024926),(1645,810742502202261534),(1648,309521584107551004197323767858),(1649,103371201321300480420937750),(1653,725166407935049756),(1654,85771571437596),(1655,85768417288283),(1658,87421577068602),(1659,102264245854266),(1662,119860592648282),(1663,702645111263797276),(1667,6863008549519725232191),(1668,986391685037899935),(1669,224308023312483),(1671,113259899002904),(1672,119857237205085),(1680,103366643679391),(1687,927825092631789585),(1692,1687696),(1694,1053929182612791326),(1697,13355929156955920621615),(1698,981871586695684126),(1700,12618090910408166268950),(1702,14362542169),(1704,7896134288640320413774),(1706,103365905481785),(1707,1058472916629209118),(1711,1040418382992457758),(1714,128652524994657),(1715,8634098642579275219111),(1716,115459191160925),(1719,819754100107386934),(1720,65288783476248604570755208),(1721,7600878300365559554063),(1722,88520954486814),(1723,129207314825403),(1724,85770228736031),(1726,13208386729564038815782),(1729,13355924648408021327914),(1732,224308023345251),(1734,1035941172315086919),(1736,129207784521915),(1737,13892935822),(1738,11812593819),(1739,127008760987814),(1744,129206173704365),(1745,125357010673832),(1746,113812742463633),(1757,124806650757288),(1761,819723859510845494),(1763,111613048217770),(1765,1693419988130259000),(1766,1058449279075877039),(1771,129207784317098),(1772,711647909250457630),(1775,1695915),(1778,4612231017210392854588),(1779,127005338452137),(1781,511805451490984385436834557390216818393122),(1785,109415424415394409770483819),(1786,120410617364623),(1787,810742502202212376),(1788,1053941280395296874),(1792,8486430115490425069607),(1796,981897975645864011),(1799,96768768655403),(1800,963870386016215063),(1801,8633913996085943459883),(1804,702645114417979425),(1805,711654509138894875),(1809,98967590600800),(1810,1035926881885814886),(1811,896335087443214807461178212459),(1814,247616118481759394950677676038),(1819,129204428857486),(1823,1040450275608486038),(1825,539805937133561809179447034001),(1829,13356005718149585920047),(1840,3383358),(1844,101166882226237),(1845,13356375050705580163179),(1846,122408351372412926619615298),(1847,6126025544605040431963892701560870),(1848,13893157009),(1849,123617129618052973334986786),(1857,10847144907794660253719),(1859,86441553765684210439553055),(1864,65590129361330985631858828),(1867,119854821285981),(1868,103366643802269),(1874,128656685744225),(1875,108202661326189092844003375),(1877,104576695600647841765384221),(1887,15369650290),(1888,104576695519583047935803407),(1891,206716307021912),(1896,66497856833787026402918545),(1897,53198971783200660266270860),(1899,55919313131750608111542412),(1900,55009703870691875865673760),(1907,128658095792295),(1909,55616823422429918951276689),(1911,13208332681419566997542),(1913,574473698252265859756737241224),(1915,111829881506892948957519927),(1916,1053962166686457949),(1919,57495520299320238845096499909224529946),(1923,6862891410292029530143),(1924,108203104088588605979025455),(1927,13872987473606244515896),(1930,1040455770951762088),(1931,6862837367096501084191),(1932,86871888592929),(1934,7600896314764337471503),(1941,79171347488855),(1944,711654513232846881),(1949,981886981401468955),(1950,981883686357368922),(1956,927827291655610446),(1957,119856431898717),(1962,128656685768782),(1963,13577857593819712462896),(1981,981888633891168346),(1982,126457662455905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d407e8d7308f1 0x20c1408141101e 0x2b407280df06e6 0x5c408987d90ec6) (w 0x59e047869f13a6 0x3d423cc63718e1 0x59c089807d13a2 0x5c423c411382e2)) (q (w 0x3dc4fe84c488f3 0x3de0b8883908f2 0x2dc44489530721 0x1f400b811301ee) (w 0x6441c869f179a 0xf1200cc167011e 0x64023804518e2 0x59c34f81711072))) (q (q (w 0x3a46b783728033 0x1f634f8171014a 0x1140418c7106e5 0x274c03e80190296) (w 0x6634f8171011e 0x1dcc38d87711069 0xa242ee40198032 0x1e5c2e0883480fb)) (q (w 0x38fc13e40198032 0x10e4353408f815a 0x44e028867e81ef 0x18920b3c94b112d) (w 0xb7417080990566 0xb7c74182dc8567 0xc4c18a81b888f3 0x170634a8970898b)))) (q (q (q (w 0x1dd2312c5f31219 0x352231bc7bb0306 0x225a34ac4430f8e 0x97234fc7c302ee) (w 0x281c31181bd04ea 0x8c412d476382a6 0x1dc618f82b5069a 0x1eee29e824b0b9d)) (q (w 0x1dc4191863b040a 0x70c313870b0d6e 0xb8c0a88109038a 0x1a1c14986250a0e) (w 0x1ccc28a86330d3a 0x320c2e747718a4e 0xad415c8a450f87 0x81431387630e16))) (q (q (w 0x53c187868d103a 0x1ccc3b880c10176 0x145429386870d3a 0xcc27442b98526) (w 0x1f23b8c4571122 0xf9c65a407d8bc2 0x1f1c49a865c8f8f 0x20e407f47c7996a)) (q (w 0x1752407c9b5070a 0x158221ec43d08d6 0xa5a1cbc3b9072e 0xabc22387091292) (w 0x1a3c2ea85cf0c02 0x143435f8dc309ca 0x20ec51a843d072e 0x49c41687f7106e))))) (q (q (q (q (w 0x6426f83f9136a 0x1c4c47a88350946 0x14bc4d985270e66 0xc1214bc83d1082) (w 0x1afc3518609056a 0x139430083b903d2 0x20b441b85011b86 0x21041fc88350946)) (q (w 0xee622185a683d3 0x2fbc0f480d70991 0x28fc2bb883d0a92 0x2c246e188330c02) (w 0x6426f882f1072 0x149c47a88350946 0x7a642183311082 0x10f641a881b1db1))) (q (q (w 0x111e00c84a31066 0x26d4180819b1865 0x28fc14b4301906a 0x133c41c840903d2) (w 0x23f428f89c7088e 0x124a0f4c8351072 0x289c0c78169092a 0xc0408a81e90992)) (q (w 0x6425184df09e2 0x26c42238835136a 0x7a440789c683d3 0x644218b091066) (w 0x2c3a14bc8350946 0x26d414b86171872 0x5bc24b8c62852f 0x1dcc2158977105e)))) (q (q (q (w 0xa5c1278835031a 0x65c4da83010222 0x63614b8301136a 0x634263818b032d) (w 0x7a41c58385136a 0xa9a0c5c2970602 0x63619a81450582 0x18ba0f4c5870f89)) (q (w 0x354443a42979036 0x111e472877e8603 0x14da235ce971161 0x64c4e044938e6a) (w 0x844e5811d01a6 0x131e01087a6892b 0x232a264c5a9120d 0x32ca286c1b7054a))) (q (q (w 0x1adc1a5458794ca 0xf3c08182310d7e 0xca466d8c6d0866 0x10e44798587159e) (w 0x17ac2f48ebf0e8e 0x13dc1238137171e 0xe3c2ad85551136 0x230c18c88650a96)) (q (w 0x16a4730874f0e4a 0x6dc0da81b1137a 0x5c469087e88697 0x26e43a189231956) (w 0xcec75f87ef0872 0x156c2aa8137171e 0x6c44de80211072 0x1bec46181b7036a)))))) (q (q (q (q (q (w 0x149c4d08e610e9e 0x1f241a98e26871f 0x2a241c784f10a0a 0x6c44de85a90a5e) (w 0xb721c7c1b7036a 0x10cc144842f0486 0x17a446581c518da 0x2f441238b8f1c4a)) (q (w 0x226c1a584f70022 0x152c2aa85a9071e 0x20e443288030aae 0x6d40d889bd0042) (w 0x1d3c39288c3036e 0x90e28a869d1cc2 0x6d41c6855512d1 0x90e40d82431176))) (q (q (w 0x299429d88150b9d 0x214441c850d0526 0x90c68385270e66 0x6c40db8021036a) (w 0x39cc2c08a8a8697 0x13945c789490c02 0x152c46187431012 0x26f441c88651006)) (q (w 0x6c40db81b51a0e 0x21442c6874f0e7e 0xe3e01082430a1a 0xd2e1c7834b1965) (w 0x1d3c30182fd018d 0x15e42f3879f0e7e 0x21944018a650b1a 0x230c68388511072)))) (q (q (q (w 0x84121850d1012 0x22ec5bc889b09ee 0x26f42aa838d0696 0x31e0db81b50362) (w 0x226c06387371371 0x341c1c6855516f2 0xa4c0d881b7036a 0xd2c45d88511072)) (q (w 0x84121850d1012 0x9dc08940c79966 0x31e06388a88227 0x31c50589330829) (w 0xcc460c84da8363 0x124428f41b58812 0x90e01080d4836f 0x1df21a5c89511b5))) (q (q (w 0x1264164438d82fa 0x50a121c2430593 0x27dc25f438f8332 0x14426d43cf941a) (w 0x14363c288ab02fa 0x152e6a282470fe5 0x1dbc3c386570f19 0x15563ba87770f02)) (q (w 0xbbe3ba82ef0ef9 0xb26164802101a5 0x102419881cd0925 0x32428f80ad0872) (w 0x28f20e6c2430592 0x12640db42438526 0x6de21c80ad0726 0xb261ce843709c1))))) (q (q (q (q (w 0x155e1a981171209 0x317a2adc06d1475 0x1bc5e98b5b1b26 0x13ba037c1cd0042) (w 0x2c5a2c3c3e70232 0x73424d45a7839a 0xe3c35c81408bab 0x213230bc1990042)) (q (w 0xb8c149862f9e2e 0x14341b28019038a 0x149c4be85370c62 0x1f6c0e2871886cb) (w 0x25f41b287eb0fb2 0x43431243658a4e 0x1fac41d889d10a6 0xa4c4f688588a1b))) (q (q (w 0x1f62347c1c505c6 0x64419882b0d5a 0x1c4c4be850d0d1e 0x2b42ab80210a4e) (w 0xe4c20483310022 0x7342c38b5b00de 0x51a286c02101aa 0x9c2ec86a708fe)) (q (w 0x45c5de83370a8a 0x8f42ee455786a6 0x120406f80a50bf2 0x2ffa11ec1470282) (w 0x8040dc40238046 0x283c1b3836901be 0x24d411e861706aa 0x155c41285450046)))) (q (q (q (w 0x2d6c0ee81990b0a 0x73401085a700de 0x33c2ea850d018e 0x126a011c02101aa) (w 0xcc3a588250a1a 0x8c1f48545006a 0x8406a81cd16b6 0x125c26081b08047)) (q (w 0x8406780d50046 0xac02180868047 0x31c47e81991a72 0x6c6142887880df) (w 0xd541ab81b91a72 0x23f4021806f0282 0x66406a80e301ce 0x31c0118021019e))) (q (q (w 0x38e00b8d3880df 0x39e01080cf0046 0xb3a11ec0c70ded 0x1e9c39e82ab0bea) (w 0xa4468836f0042 0x50400f83870782 0x6e401d8199028a 0x8f40a08041004e)) (q (w 0x66406a80e501ce 0x1bc0118021019e 0x2aac26240e7818e 0x33c0cc80e701f6) (w 0x39e063806f0042 0xba45e3872f06c9 0x1d82174c021016e 0x31c00885490b82))))))) (q (q (q (q (q (q (w 0x1e3c169854487d3 0xba41f5874b07d2 0x15401b83ff0722 0x28040088073028e) (w 0x9ec0208239168a 0x6641b982710042 0x24a469c4011818e 0x2b400881b9006f)) (q (w 0x384037802301aa 0x33c07380a7014a 0x138a008c0c70042 0x8c69c407384a2) (w 0x8f409d81b101c3 0x33c07380df0022 0x38c07d40118042 0xd5c11e8135098a))) (q (q (w 0x17d2071c0c70332 0x2dc15582cf08fe 0xdb406f81b9024a 0x66404580870506) (w 0x38c01b80250056 0x1bc0088119022e 0x8406a80cf0046 0xe42008c0e1018e)) (q (w 0x31c47e4025818e 0x1be06386b4806f 0x2f32043c0c70371 0x31c4db40cf818e) (w 0x3860638c1c81bf 0x215a071c0c71b45 0x31c5fd40e7818e 0x6c606382d281f7)))) (q (q (q (w 0x3fa0dcc0c70789 0x31c46c40ff818e 0x74606381d08473 0x1312003c0c7000d) (w 0xcf432340c7818e 0xa4c082863b0c36 0x4160de81c312b2 0x32a2169c0b905d9)) (q (w 0x2a02032c87500ca 0xd6c293897d0196 0x11d40108835109a 0x25d403240cb823a) (w 0x196065816b0196 0x21342c888ff112d 0x1c4010883511e6 0x9ba065c4090662))) (q (q (w 0x2e417081bb1be6 0x1d3c54480cb0a3e 0x14bc37a897d0c66 0x14dc29385151cc2) (w 0x8441a88b308de 0x64c3d1818f0f8a 0x1024198807100ca 0xdc40324071915a)) (q (w 0x296441a406580e2 0x2a72038c0650042 0x34e2065c07106d2 0x32c1b9828113c2) (w 0x196032807105ea 0x13946e58d9711e1 0x136a038c5490bc6 0x9bc140804b05e2))))) (q (q (q (q (w 0x7cc45540cb84d2 0x22c4138826318da 0x165429c85da83e7 0x1c4065820304c7) (w 0xb840dd88b308de 0x14bc47a897d1512 0xaf43d180b30a4e 0x20d41b18313058e)) (q (w 0x8445680650fca 0x1eb2038c2f51162 0x84c2ca8539054a 0x9ec01082690406) (w 0x165429c87ce8427 0x3174704426f8406 0x14e42b68ad90792 0x1564137875d0f9e))) (q (q (w 0xb8428f8289015a 0x84c0dd856905ba 0x22cc13d82f50fca 0x2a24293897d08de) (w 0xd8c0388e230a5e 0x22b4010883500ca 0x6ec522884c8427 0x372c4558d970e9a)) (q (w 0x25f410985490bc6 0x388c459852711ea 0x20d4032836300e2 0x1c617a88b10042) (w 0x136c486806112cd 0x7d4038406186c6 0x176c48587ce80e3 0x80c316853903e6)))) (q (q (q (w 0xa2417081bb0196 0x1e8c4c882ff0166 0x25f445988b10fca 0xd8c73087250a4e) (w 0x18b2065c021106a 0xdcc18d827103c2 0x178416589490eb6 0x257c39285db0f9e)) (q (w 0x277a0f0ce610e9e 0x147c4c0849f0b06 0x2b406280c105ae 0x9ac2b6804b121a) (w 0xa543bf41f384d2 0x7cc13882810b8a 0x824190875b0bd2 0x15142ca82030636))) (q (q (w 0x218c40081e10a72 0x2a2439287e5114e 0x22cc458895f0a5e 0x20d41b18e610e9e) (w 0x84038884d08de 0x3520f0c8ad00ca 0x2b417181bb1566 0x15dc69c80a502c6)) (q (w 0x31b42e28e231156 0x9c413f828104f6 0x1c94293897d1162 0x8441a83631cc2) (w 0x80c635854483e7 0xd5c19187cf1c46 0x7cc1b9833b06aa 0x1f940f0892d0f8a)))))) (q (q (q (q (q (w 0xd8c28a86331166 0x213423780cb106a 0x22b4032802100e2 0x294011816283c3) (w 0xa0413d8e231a72 0x1f1458c837304fe 0x32c0f08289125a 0x11bc45987e5109a)) (q (w 0x22b403885150c66 0x8441a806506c6 0x13c45d18a0c8047 0xcb4195813704d6) (w 0x37c35783730676 0xd8c14482a112f2 0x32e4598021106a 0x9842ca85391b2d))) (q (q (w 0x388c45588d70406 0x9c413f827b18da 0xcbc1b541e19162 0x4dc3e78a0d0a72) (w 0xdcc19d834f06a6 0x22cc01180cb03c2 0x39843a7872508de 0xd8c038852f1512)) (q (w 0x22b4010883500ca 0x3142ff86ea8047 0xe4c0dd851f0ad2 0x34e42b78d970ea6) (w 0x31b42e288ab0aee 0xdcc138827f0502 0x8c2a486090676 0x149c730897d0e4a)))) (q (q (q (w 0x22c403888b308de 0x8441a8363115a 0x2c4011c0650fca 0x664149897880e3) (w 0x3142bf81010f8a 0xd8c01181710a3e 0x1c44268021106a 0x209a058c0650fca)) (q (w 0x312c37280b1129a 0x1dfc0bc804d10ea 0x1f140cc819b0f46 0x1bbc08081090096) (w 0x15fc35684db0c62 0x200428f80c50a6e 0x8441a836310c6 0x1c442681710fca))) (q (q (w 0x164a058c0650046 0x1e3c1e4853908de 0x32e45680210cba 0x72c311853b0c19) (w 0x290417182fb05ee 0x187c33380cb0526 0x1e8c3bf8a6f009a 0x225c3e281990336)) (q (w 0x136c27380fd0212 0x218c400857f0d5a 0x5c40108835114e 0x25f429b8631109a) (w 0x22b42978a890a4e 0xd0415883fc809b 0xa3c34688bf0c7a 0x213445388010526))))) (q (q (q (q (w 0x164445940cb9156 0x1ce4065878f112e 0x276450386270a8a 0x1f1408087030096) (w 0x2ec05987a30332 0x18cc3a7804d0182 0x18c437a87130e66 0x14dc29385151cc2)) (q (w 0x8441a88631002 0x93c42688ad02e2 0x1f94010883506c6 0x2c4032802300e2) (w 0x6744cd877e8197 0x13431880b30f46 0x213401088350a6e 0x1c405880cb10ea))) (q (q (w 0x8441a8363049e 0x8e01180650fca 0x6743e28101133d 0x1360b880210336) (w 0x118404f8b01089d 0x1641cc87830926 0x372032c4db0afe 0x1c61fc80db0126)) (q (w 0x24e1bc837b14ed 0x12b204fc4ab0fe9 0x21bc3cd87bd0a0a 0x64c0c7886310be) (w 0x2c61bc836311e6 0x32e1bd83751495 0x1c4c065893110cd 0x27a065c3610a4e)))) (q (q (q (w 0x218c1b0837906ea 0x204c065885f10da 0x21742148862813f 0x24a04fc09f0197) (w 0x2cec43640938df2 0xdec1ba85270e26 0x1024198886701b7 0x24e1ad809282f3)) (q (w 0x2114433835b01b5 0x16f449e882281b7 0x159c20881bb0096 0x1c4c36d871f0ac2) (w 0xddc1ba85270abe 0x2174433809f06f6 0x27320bcc0db02f2 0x2c604f82d10162))) (q (q (w 0x211206dc0db02f2 0x14dc058c35b0162 0x1364091886082f3 0xde41bb8c3d01fa) (w 0x1c7c56c886e83c3 0x7840f9c8690abe 0x1bd4058837b06ee 0xdec530809f02f2)) (q (w 0x21120bcc0b106f2 0x27a049c1790126 0x36c04985431062 0xdec1bb81f30196) (w 0x8441640938162 0xa7c5e840938126 0xa9204fc543035e 0x224c04f814903a6)))))))) (q (q (q (q (q (q (q (w 0xf9432e409f8a86 0x32e0d682168163 0x137a06dc7050919 0x103424741499e96) (w 0xea4371851e82f3 0x150c3e741d38726 0x9411c8c9283c3 0xa940f3809e83e7)) (q (w 0x1f3c0d78f14813f 0x32842008223013e 0x209422981f3070a 0x114c24e409f8a86) (w 0x27a0f3c23903e6 0x79c2a184011b22 0x328401a870f0042 0x12da04fc54303ce))) (q (q (w 0x345c041e7982e 0x15fc24984a90216 0x24c22187d709b6 0x30450c82de83e7) (w 0x164c117820d0dae 0x14ec2e584d70eaa 0x1c4c4be852f1512 0x7d6049810b0a4e)) (q (w 0x129c5688e2d0999 0x84e0498443095e 0x67c0d28eef1009 0x8be40d888a842f) (w 0x206c4ad842b088d 0x109450384f28473 0x98640d809309be 0x2e6a137c0930735)))) (q (q (q (w 0x206c5674295981a 0x2e7420188ea853f 0xcc64542b1844a 0xb46112886b0a86) (w 0xb8c12581c90c4d 0x206c04980c514e2 0xba640d852e85bf 0xdca176c33b0645)) (q (w 0x398217bc2690cb2 0xc6e37d82fb9036 0x1c02195c81b09bd 0x714169432d9036) (w 0x206c289432f9036 0x97640d825c8663 0x97a12dc81b04b5 0x206c0ab425f9036))) (q (q (w 0x56e40d815a82af 0x5720acc81b02b1 0x206c170415d9036 0xb7640d82dc85c3) (w 0x136a171c81b05c5 0x24c103433d9036 0xd6e40d8ac0840f 0x2c221b0c81b09c9)) (q (w 0x206c28343639036 0xdd640d850886d7 0x149a1bbc81b0a29 0x206c29b43799036) (w 0xe4640d855e86f7 0x18821cdc81b1599 0x24c00143c58126 0xfa604986268007))))) (q (q (q (q (w 0x28221fec0930c51 0xe0a1ffc81b0126 0x24c35f43838126 0x111e04989ba8803) (w 0x186a227c0930d8d 0x24c30f44538126 0x11d640d857e88c3 0x2dfa23fc09316a1)) (q (w 0x206c3b244818126 0x126e0498c44892f 0x312a256c0931849 0x24c10644c18126) (w 0x131640d85cc841b 0x39ba26dc81b0bcd 0x24c6f544df9036 0x139e0498e6c89cb))) (q (q (w 0x29a2283c81b0c0d 0x3792284c81b0126 0x206c41f450d9036 0x14560498a8a8a27) (w 0x281a293c0931921 0x24c4c0452f8126 0x155e0498b2a8a6f 0x1982296c81b0a59)) (q (w 0x24c3ac45599036 0x158640d866a8abf 0x1a0228dc81b0a35 0x24c39145679036) (w 0x24c40d84ca8adf 0x12d640d84b48997 0x7ea123c81b048d 0x206c36741fb9036)))) (q (q (q (w 0x161e40d866c8aff 0x2a2194c81b0651 0x206c3bc40a99036 0x169e40d879e8b27) (w 0x1d6a2dec81b0f05 0x24c3bd45c19036 0x109e04984268b97 0x17222e6c81b0ea9)) (q (w 0x206c47445c98126 0x179e40d86ea8bab 0x148a2fac81b0cf9 0x206c45745238126) (w 0x181e40d895a8bff 0x2622306c81b0d31 0x206c4c846179036 0x2fe40d80be8c37))) (q (q (w 0x26b230fc81b12d5 0x206c4cf46218126 0x18a640d86928c4f 0x291a31ec81b13e1) (w 0x206c50246478126 0x198640d87c08cb3 0x19ae049881b14f5 0x195a00ac81b0029)) (q (w 0x134a32bc0931036 0x206c1c044d39036 0x12c640d84b08703 0x13ca0f6c81b03d9) (w 0x206c2d744f38126 0x12ee40d84ba8b5f 0x13d2304c81b0c11 0x206c1b244f58126)))))) (q (q (q (q (q (w 0x162640d858886cb 0x13221eec81b07b9 0x206c2a544c99036 0x19b640d89a68a97) (w 0x2542249c81b0925 0x206c3eb467d9036 0x1a3e40d87448d03 0x41a349c81b1319)) (q (w 0x206c09b41079036 0x1a6640d8906826f 0x24ba353c81b1465 0x206c15946b59036) (w 0x24c40d87628567 0x11e640d84788d6f 0xae6049881b0571 0x4122aac81b0aa9))) (q (q (w 0x206c16941058126 0x13640d804c85a7 0x196049881b00c9 0x522038c09300e1) (w 0x206c39b40939036 0x7ce40d81f28293 0xb820fac81b03e9 0x11d235cc3770d3a)) (q (w 0x1f41b546bf81fa 0x5344b3407d8662 0x5dc2e446c793ba 0x125647984948b93) (w 0x96a367c02b0c39 0x18c2c946d7863e 0x15543b645938096 0xebe1d784168aab)))) (q (q (q (w 0x105e48a84dd0fc9 0x22aa26ec17d1235 0x310c42646db8226 0x1bae23788b30f8a) (w 0x12ac24186ef06f5 0x1dfc36d87e48907 0x144448a84830def 0x8428f80191682)) (q (w 0x18c03684390726 0x2fe41f384ef0c3a 0x22dc1d280fe8907 0x1b403183e70906) (w 0x282c06743a58c3a 0x1b403188b709d6 0xe961f383a50c3a 0x131c37584370aa9))) (q (q (w 0x1b40168063188e 0x300417d874f0c3a 0x19745a089150a8e 0xe8c07f802107ce) (w 0x13ac278892b17f2 0x1cc1ce40ff87ce 0x1b403185931bb2 0x20d44d7832a80e7)) (q (w 0x12c20a83930dda 0x8428f83a50c3a 0x13ac278843901fe 0x18c64083e709de) (w 0x3fe367861d00da 0x111a1cec45709d1 0x15f464443a588a6 0x12d464689ec882b))))) (q (q (q (q (w 0x27b452882e08907 0x1cf428b8393015a 0x35f449083908afb 0xec41fc87048b27) (w 0xd0c38b86148c3b 0x122c00280708d9f 0x25ec06e815712c6 0x2cc0bd86430c62)) (q (w 0x220417f879c800b 0x1ac06882f080e3 0x150c3d6406b9c6e 0x190e2a1882481bb) (w 0xcb2375c69d06ed 0x54c0a88d490a62 0x1be614485a48ddb 0xdea380c4210b95))) (q (q (w 0x13ca1ddc3990776 0x203446284250a5e 0x3f4194470389ee 0x1c3e27b85a68e13) (w 0x111c38cc4b30655 0x98425984468e47 0x3c1c3ed42618a5e 0x1ebc0bd87f08e5f)) (q (w 0x1cde0bd8cbc8e6b 0x1e2c40f84bd03f5 0x33fc50685868e73 0xc0e39b81810606) (w 0x115c08a8df5144d 0x1cdc1818171059a 0x1ed425e8616822b 0x178c30b42cd8f16)))) (q (q (q (w 0x640f582cc8607 0x45439b81850042 0xbfc1b087d2830b 0x4540c28cff0fa2) (w 0x45601080190302 0x1f2c34e81c505c1 0xf6c48a8a9b06ee 0x244c17f80ad1022)) (q (w 0x1b1c70c87d100ce 0x8400c818102e2 0x12d43f54181822a 0x1864178806313b2) (w 0x156c39a82ff02f6 0x8400c81150302 0x60634e82e2822b 0x1a34343833f0d6d))) (q (q (w 0x6415c862506ee 0xd0c34641858042 0x8400c82b9030a 0x28545a24185821a) (w 0xf6417442b98042 0xdcc3cc833b0f62 0xb363d082851932 0x54448084650651)) (q (w 0x10a4217800d0b1e 0x19fc20a85350a66 0x1cfc0e285790aca 0xf661bc871305f6) (w 0xf643d489311a1d 0x9c43d087a5090a 0xd541b98281122a 0x643d782cd1bee))))))) (q (q (q (q (q (q (w 0x5c411a87910042 0x45479882f10572 0xf6e21c8328859b 0x105616382bd0bb9) (w 0x45417883bd0f31 0x372c13982b2877b 0x2acc3d481c507b2 0x12140ef81fd03de)) (q (w 0x8d43d087930f4a 0x10e438443d985ea 0xf6418b8415058a 0x1cfc34e83bd0632) (w 0x1e4448a82fb06ee 0xb3401080190f5e 0x8d43d087b109ee 0x3b9c20e42c5822a))) (q (q (w 0xb1c15e806b0bb6 0x1a413681ef062e 0xbc401082c50502 0x1ae08a8d0f059a) (w 0x43414984f708ed 0xcec1a987990f62 0xbd425d87b0858b 0x4543d7806b058f)) (q (w 0x5c46fb828506e6 0x1ac16282f10572 0x1e8479887910f5e 0x8400c8115046a) (w 0xbf42d886b2859b 0x13dc25d850d0e1e 0x49c3c987a50f62 0x61401080191e62)))) (q (q (q (w 0x5c41b98281122a 0x49c17887930f4a 0x647988791058a 0x1ac15682c70042) (w 0xb3411a87a10f5e 0x71c70c406b822a 0x1da42ad8d2e830b 0x454035818503d6)) (q (w 0x4560f5893680d7 0x616035855b10ea 0x2ab20e3c2ff1161 0x144a11ac31919ea) (w 0x1f141a284ff0d1a 0x22cc4268167112e 0xb1603580210032 0x59c16282890bad))) (q (q (w 0xb1603587c5109a 0xb1e14080d10045 0x5c411a86350589 0x6143e2817f0efe) (w 0x188a0bfc06b0f46 0x8142e784530aa6 0x28a40c2c1a10526 0x1a0c1028536858b)) (q (w 0xb361bb8633064a 0x19f218bc35d03fd 0xbc206cc36101b2 0xc960bf806b058e) (w 0x1a741aec4e105c1 0x213406c837701ba 0x6445882ff1166 0x5fc3f280b30546))))) (q (q (q (q (w 0x643d18325122a 0x388c15e83550042 0x213206cc06b0572 0x36445689c90cae) (w 0x388c1aa8373057a 0x640b882b91166 0x200419289150042 0x5fc03587e5114e)) (q (w 0x3762a1835c81b3 0xa8e1b98b4513d5 0x195c14489c91099 0x245401088b30c36) (w 0x22b43f288a71002 0x200432b42bd86ce 0x22cc45687e5114e 0x6415e8c99109a))) (q (q (w 0x24540bf806b0042 0x3743e742bd864a 0xbfc14482930d3a 0x84458861b06ee) (w 0xdda06ec7e50166 0x24520c0c4e10302 0x1e8c0bf832501ba 0x6bc010801900d6)) (q (w 0x3640358c99109a 0x138435c40dd857a 0x8433e889306bb 0x138455989a2877b) (w 0x1a7414482e100c2 0xef442683770c36 0x37417a81fd03de 0x1f9405980d9057a)))) (q (q (q (w 0x1ac3d180210032 0x186192891502fe 0xec0a082c11391 0x388c06cc11706aa) (w 0xd7206ec283050a 0x22ca0f7c9150042 0x620fec8ad0cae 0x1ac3d18021038e)) (q (w 0x229c40081fc838f 0x126432241fd909a 0x7bc0fe8007013e 0x21340eb81c70cfa) (w 0x1f9471180b301ba 0x5c403082850506 0x1ac3d180210032 0x1b1c192891502fe))) (q (q (w 0x1184365406182fe 0x5fc03082f080d7 0x189478e890c80c3 0x5fe297890c81bb) (w 0x3e409f813b0071 0xc5400880f1026a 0x1841428929002e 0x3a4046403982e2)) (q (w 0x26f2046c373024a 0xdcc0a38313008a 0xd541ab89bc827f 0x7be015808c838f) (w 0x18401c81c7027e 0x7bc0a3413f82e2 0xc4c79e81ef808a 0x7ba0fecf7b06e6)))))) (q (q (q (q (q (w 0xa8c1898e2306ae 0x18409f81fd09ee 0x4fe278803902e2 0xec0a341ef8232) (w 0x13c40b881ef03fb 0xa4c40a860c83df 0x3f434642bd8872 0x331c3c782bd09d2)) (q (w 0xcec1aa83571b76 0x64278813f03de 0x279a09fc0390042 0x71c6dd878f0a1a) (w 0x8419d835506ae 0x2e0a0f7c13f0072 0xcc41b5860d0946 0x26f466382930bc6))) (q (q (w 0x646dd89e70f1e 0xc4c17a80390042 0x1840b881ef06e6 0x11408c80cc857b) (w 0x7bc1b98061057a 0xac04440cd82e2 0x11cc01280471c86 0x49424e849f1092)) (q (w 0xdc0778cac808f 0x3b446dd4047808e 0x4f404687cf0056 0x3b4074849d08ba) (w 0xc4c4b28047014e 0x184008802106e6 0x11e066803902e2 0x434149847713cd)))) (q (q (q (w 0x71c6638dbb0f9e 0xd5c4a38f7b1632 0x334023833b06aa 0xe40108019027e) (w 0xc4c1c48086808f 0xe403080470d5e 0x3641418086808f 0x226023803902e2)) (q (w 0xb3a046c935016d 0x46404682ab1142 0xec07a81410296 0x8418980a50022) (w 0x5c40308089010e 0xee02382830072 0xea023c4390b49 0x388a01cc039047a))) (q (q (w 0xee3328cdb02ee 0x7a2044c03d1389 0xac0178ab10cba 0xf41418a17010a) (w 0x27fc50683da807b 0x39428b849d0d3e 0xf60308171007a 0x18cc426812b04c9)) (q (w 0xbec1bb89c90e9e 0x64044803d054e 0x1841b988b10042 0x3c640bb81710506) (w 0x18401c89290076 0xd840b98a40807b 0x115c1e7869e810b 0xf401c81fe8113))))) (q (q (q (q (w 0x1fb46af80ca807b 0x1cbc1a28589026e 0x2363d9850519b2 0x12d43f184a30af9) (w 0x1bac16e40cd877e 0x1f6c10d83330512 0x355c3f581c5019a 0xd1c28640d98fe2)) (q (w 0x1fac4848a9a81cb 0x1c340e280630a7e 0x1c7c4b0862b0566 0x1c943ef83450d3a) (w 0x4dc1bb83910bd6 0x34f412382fb0852 0x245425d80d912ae 0x8a478c8505011a))) (q (q (w 0x1f543f387e505ea 0x1fc401080190f66 0x5c401e828306e6 0xe403089290076) (w 0x1fac0e280cc807b 0x12ec1a281371abe 0x2b4170408d8a0a 0x3382066c1c50906)) (q (w 0x1fb206cc7f1145e 0x36409b85390b3e 0x2c643e740d98526 0x178458c85dc81d3) (w 0x1d3c3f1861308ae 0x3be19d82fb077e 0x3c64397850501b2 0x641a8823b0492)))) (q (q (q (w 0x1f9401e833b0042 0x3bca06cc0390f66 0x13541ac4125992e 0x36606c803d0072) (w 0x16ec11286d10b41 0x1aa2055c0ab0716 0x22b405580370562 0x7fc0bb88b10c12)) (q (w 0xcec0108f1906b2 0x18418a8171002e 0xe401e80d90076 0x4f64ab88ac8157) (w 0xe409fc17703fd 0x404346414b81b2 0xd440a587c5109a 0xe401080190156))) (q (q (w 0x2ae06c803d0676 0x52e47784411155 0x22b4389860501d2 0x3c6432b864706f2) (w 0x8400c823b0492 0x40445388010676 0x245406c87c5109a 0xe401e80ab058e)) (q (w 0x5ce01e803906b2 0x22420e3c5851de5 0x1aac2788a0d0792 0x1f1409e846f18ea) (w 0x4fc0b941e99e32 0x28320b9c0d90072 0xcec09b84f10ee2 0xe141c3801a83df))))))))) (q (q (q (q (q (q (q (q (w 0x8416382d1038e 0x7fc0bb8017050a 0x6e0b88061062a 0xec00d81ef0279) (w 0xe40b983511e32 0x6e05580d9007a 0x1fc4282858901dd 0xee3f287b30fb6)) (q (w 0x193c2ee8457112d 0x213408082e90d1a 0x6401d813f0f8a 0xee78c833b0042) (w 0x120201ec4390111 0x17a404682fd0866 0xbec3a786150c26 0x14141a287d50fe2))) (q (q (w 0x2362c487f08113 0xdcc14080891229 0x1f6c282808d01de 0x8400c81710fca) (w 0x18400d8313055a 0x22601c8f1903fe 0xf41af80070295 0x1a0c37a87130406)) (q (w 0x7a41bd83790c8e 0x1e42688a70366 0xdcc16582bf0075 0x5c400389150502) (w 0x6c18980210032 0x21341a2810100c2 0x3c640ff808902ee 0x4041a2868d0072)))) (q (q (q (w 0x3c640448177109a 0xe4010801903fe 0xee15089c8800f 0xb543e1403d869e) (w 0x188c386866f09be 0x2e3c1a482fd1ce6 0xf42f1850d0976 0xde43a786870e66)) (q (w 0x1fc428282fb06ee 0x643f287e70faa 0x3c6418c82ad0042 0xa0448a81ff04e2) (w 0x1c0b8834f06e6 0xe4030801b0626 0x298c5d485ce807b 0x12c4ec89a28113))) (q (q (w 0x236199820304b6 0xa242e785391e29 0x1a1c48a81af011a 0x2361bc873306ee) (w 0x24fc2ff82031bad 0x151c45588ef09c2 0x178c1bb8687011a 0xec458891504e2)) (q (w 0xa040ff803d02ee 0x1c1a78f1906e6 0x5c401c801b0626 0x1e03080210032) (w 0x70c311855702fd 0x96c12e8205037a 0x58a00dc3770d0e 0x29418981af0022))))) (q (q (q (q (w 0x1c45b817100c2 0x22dc0b88aa88073 0x9fc0f88c868077 0xf60b8816301e2) (w 0x2360038011116d 0xec04683670079 0x1a0a01dc00700c2 0x1dd43be803d821a)) (q (w 0xf444b40ab82fa 0x80c64080ab109a 0x7541b982690676 0x58c078827f03e2) (w 0x1c45b806102e2 0x261c0a2403d811a 0x5c401e83670157 0xee01d8007116e))) (q (q (w 0x1c45b81710155 0x1a3431788f68157 0x30448640d98a1a 0x21343bf82cd00a2) (w 0x36428940ef8fca 0xcec3f987e311ee 0x8400c88b706a6 0x1e3423d877c81b3)) (q (w 0x3bc06c817d0eea 0xbec174873f1d8e 0x1444021814301fa 0x77c07a84a3006e) (w 0x6458c823d018e 0xcec01d89150042 0x2ac1ab808d06a6 0x5c40308007116e)))) (q (q (q (w 0x10e08c88b68077 0x10c1c7802901f5 0xd9c0b180f1003a 0x22dc0308171011a) (w 0xec554803b000e 0x7600388b702e2 0x23407983c1093d 0x1840b880cf0986)) (q (w 0xee00e8007116e 0xb42d080730e41 0x34e420d892b0096 0x245420183770d0e) (w 0xf435781b901c2 0x7c18a81f701ea 0x184010817106de 0xec00e8007116e))) (q (q (w 0x24d40a0402d811a 0x740798037080a 0xb40788367116e 0x5c40308007011a) (w 0xd841f68434807b 0xec01e80b70662 0x3cc28884a305ea 0x23401680f1003a)) (q (w 0x76030800702e2 0xb647b817d1789 0x1fca01dc3a70049 0xf6459878d02fa) (w 0x3ea021cbc505dd 0x5f4021407387c2 0x1fac09b8d5e8087 0x1c4c59d804311ee)))))) (q (q (q (q (q (w 0x2ae1bd83790dea 0x3bc3418e0f1229 0x225c086884d114e 0x14e405587e5109a) (w 0x4d4039845d01d2 0x7540f883730676 0x9400f81df03ee 0x127c21c83930782)) (q (w 0x14440538039093a 0x23407c80210032 0x22dc030801d02e2 0xcfc15d401f800e) (w 0xbe414580ab8bd6 0x1f94426801b06f2 0x1e1206cc801114e 0xf8c6d040e189ba))) (q (q (w 0x36602880d881df 0x3bc2aa84dd0fca 0x8400c88b70712 0xdcc13d891504e2) (w 0xe40b8808706ae 0x144445b801d0146 0x1c030801f006e 0x3ce26e855481df)) (q (w 0x3663f280d90efd 0x5442ee85f30ee9 0x246c547817d02a6 0x2aa07cc04b00aa) (w 0x1dd400d855f05f2 0x68412e83790eda 0x10dc1bb868704b6 0x3b1c06c80f90037)))) (q (q (q (w 0x144413882fb0e7e 0x3b1c00d40ab8946 0x6406c82fb0e7e 0x178c0f0401b8042) (w 0x3662bb8c970c02 0x158c2f1809f15d9 0x139c0d540f98c02 0x16042df895f0c2a)) (q (w 0x80c1af853901f2 0x36410081bb04be 0x1cfc3a786870e26 0x9cc3c0876f0aaa) (w 0x5f417d837706f2 0x1544ec812481b3 0x237a07cc24f0096 0x6c6ec8a5301b2))) (q (q (w 0x2ac1b9833b01f2 0x14440518171054a 0x17e404680210032 0x128c01c88b7014e) (w 0x18400f80eb000e 0x3bc0ef81ad003a 0x80c5dd401b849e 0xd4c1bb868704b6)) (q (w 0x152051c007116e 0x28a055c04b13c6 0x6c35780ab04e2 0x22dc030801f006e) (w 0x25fc69c401b800e 0x6c48a8021000e 0x9414a80e08037 0x33410e824d0b6a))))) (q (q (q (q (w 0xde434e871301e6 0x2454020838906ee 0x6428880a7190e 0xd9c17a808d0042) (w 0x18400e8315010e 0xdb40038039116e 0x124012401f8036 0x26fc6ca8215074e)) (q (w 0xdb424f801f03ae 0x234053802102e2 0xc5404380ed06ce 0x22dc030801d0036) (w 0x321a00ec0070072 0x76c33f891504f6 0x1e403d89311156 0x1dfc01080191a72))) (q (q (w 0xe418a8087003a 0x6e030801b000e 0x22b44268a2106ed 0x1c00d803c803b) (w 0x6e015837e800f 0x184003817112de 0x7e1338914800f 0x128201cc1e30ca1)) (q (w 0x1852024c49f151e 0x17140d585330462 0x17a421784ad0802 0xbf417c86010866) (w 0x7ec4d987250e7e 0x18625582e905f6 0x37e203dc05f01a9 0x5c41ab8355061a)))) (q (q (q (w 0x1c03d8090811b 0xd546fc82850042 0x23409d80f106ae 0xd5c6fc8315002e) (w 0x21f2046c17106aa 0xe4c2148091883a 0x128c05686ef091e 0x20c6b880f106f6)) (q (w 0xc4c052837300fe 0x147c0b880451bf2 0x1160468929000e 0x107203fc07b1d21) (w 0x2043f683af03a6 0x20f403f80f11226 0x352019c0330042 0x1fe01080f50222))) (q (q (w 0x1fc25180331d49 0xdcc6fc80a502c2 0x24a40038171168a 0x22a019c045011a) (w 0x1140b881610056 0xcc1898df90506 0xa0c76b808d1252 0x5c401983131bf2)) (q (w 0xce022808d1252 0x840b4807b02d5 0x5c40bd87ed0222 0x359401987ab000e) (w 0x10bc2198bf68067 0xca42db851b08ca 0x10a443e8811122a 0x18d444f84f91172))))))) (q (q (q (q (q (q (w 0x60c3c388d5068a 0xcc3e6817112ae 0x5ac07e811d10aa 0x1e1c4ab817100be) (w 0xce01987cd0306 0x10a44478af310f9 0x13e419588d30956 0x18d444f81eb0f9a)) (q (w 0x1166b281930066 0xca203dc943111d 0x127203fc4751706 0x28f446a40818022) (w 0x1cc404084390107 0x20f442a829305d2 0x298c107408b8042 0x14bc1f486230ce6))) (q (q (w 0x2074346828f0682 0x148408080c10176 0x22c3e6408d8526 0x22e44038855011a) (w 0x1143f68021107a 0xddc319869d0ca6 0x1cc4041408b91a6 0x2fda041c43905d2)) (q (w 0x12e425983fb0852 0x178c1b1860f053e 0x1bf444f88d51df2 0x20421c80830512) (w 0x234c02280331172 0x20604582fb0e9e 0x2bc24d82fd0c05 0x15fc52784b90966)))) (q (q (q (w 0x1cfc01988070bc6 0x141407282fb0e9e 0x20f404087cd11aa 0xf5a040c8d30042) (w 0x3a92041c3c50da6 0x2352045c5490ea6 0x22c46484db0bc6 0x20604084a311a6)) (q (w 0x1f343c7811b0739 0xcac2bf84f11df2 0x27ea045c8d50066 0x111c33b85410852) (w 0x22c21784b90966 0x151446984851172 0x23241bc8713139e 0x21f2040c0810042))) (q (q (w 0x20604084291262 0x1d22045c0ff1d49 0x227c01988d50dce 0x20f4040888f018a) (w 0x250c02287ed0042 0x2367528081111e 0xb8c491833f0071 0x25f437d85f10d9e)) (q (w 0x193432489851366 0x31436088170c96 0x16cc1c140398526 0xc1c32886a10686) (w 0x28c15a8c4c8147 0x122c0f184a50952 0x1bec52082e31246 0x193432489b312fa))))) (q (q (q (q (w 0x1d3a051c2930c96 0x2c1f440a785f6 0xd0c34e81ab05c6 0xbf417c8c070e0e) (w 0x304405388d31246 0x35c01c81090146 0x31442a829311aa 0x1143f68081111e)) (q (w 0x22e40198021107a 0x248c4694039900e 0xe4538869b12f6 0x20f442a82930066) (w 0x223c02287ed0042 0x3438240398102 0x208465580a38762 0x1bbc40b852b018a))) (q (q (w 0x250c1498a710d36 0x215401988b9100e 0x1143f68021107a 0xe42818081111e) (w 0x20403d40a791aa 0xe4c206809080f7 0x12c32689a1091e 0x32ac051848e8123)) (q (w 0x244360837b0dde 0x223c062803300f6 0x201c02287ed0102 0x140c010883d1172) (w 0x123a03dc8d50072 0x140c28a85cb0762 0x4c4a1848e8123 0x20f4040888f018a)))) (q (q (q (w 0x28e02287ed0042 0x17c41a1833f0c55 0x78c04880a30982 0x26144be89a105c6) (w 0x1ec608864b0c9a 0xa4c46a8039014e 0xcc45c880710aa 0x20f4040888f018a)) (q (w 0xe602287ed0042 0x234c0c684f11245 0xcc0cc83530236 0xe4040888f0042) (w 0x25143e6407b811a 0x1b0432486fb00f6 0x8441e888f0066 0x20446a80450fda))) (q (q (w 0xcc255832a80f7 0x2464698081111e 0x1f340cc83530319 0x3f404884f10a0a) (w 0x8401c88d500f6 0xcdc01381468073 0x9e0cc83530236 0x1ee18a827f06e5)) (q (w 0x66403d80411bf1 0x13ac1f3887c8083 0x10403dc9151306 0xcc0a28147014a) (w 0x20f4040888f018a 0x66402287ed0042 0x23427885050f9a 0x314019807a8083)))))) (q (q (q (q (q (w 0x3a203dc4f1111e 0x1ec13f8c871ace 0x1041ab83551bf2 0x1143f68021107a) (w 0x14143e680270102 0x1afc046803909e2 0x20444780c50066 0x1143f68021107a)) (q (w 0x3f42ea402791aa 0x1c1c32986c10073 0x9c019848b011a 0x1fb4010883d018a) (w 0x250c040888f008a 0x1302013c081111e 0x12f4469404180b2 0x2352013c0270f56))) (q (q (w 0x22c44f803306c6 0x42c23a4027804e 0x2c00684c4808b 0x20614982e280f7) (w 0x2452045c74d1229 0x174403e408d90e2 0x1bbc0bc409186f6 0xe5a051c37b067a)) (q (w 0x2961e583fd1b12 0xec400683f901b5 0x11d419e832b0dde 0x226444b837b0bce) (w 0x1872053c6810ffe 0x28c19588770ff6 0x123423a833d001a 0x21d4247837b0dde)))) (q (q (q (w 0x2ae1bd85bd0dde 0x2ae05580a310f5 0xec41dc867909e5 0xdec19586ef0ece) (w 0x35e2078ad8815f 0x32e010827b0195 0x3660e583e90cd1 0x36206dc8f9112d)) (q (w 0xa4c52082e305fa 0x202070c3770d3a 0xd8c42d4081818a 0xd8a072c84b0d86) (w 0x10dc29140e98956 0x2f406183fc81d7 0x2bc0f985670b96 0x6840cf825e815f))) (q (q (w 0x20d44fc80ae81db 0x110c1748731039e 0x1b040f980da815f 0x171c0e780af018a) (w 0xdec17486310e62 0x132a057c51f0886 0x182077c4ab0bea 0x31423a40f18af2)) (q (w 0x3d60628cb481e7 0x3e621489231101 0x202c46680651101 0x11a07dc0ab0956) (w 0x1c32088c4930512 0x4d62a0812587fa 0x245209dc3fd084d 0x3b1c460413d84d6))))) (q (q (q (q (w 0x50632b889e827f 0x2164415842504c1 0x210a0a1c421109e 0x11d40ba84f70e06) (w 0x5161bd863102b2 0x21320a3c4b3089d 0xfdc1cd41438286 0x216442a8923084a)) (q (w 0x108427b8749109e 0x36c086810b0a32 0x31404f851e8217 0x24c428f414b815a) (w 0x2134361874882c3 0x6000895482c7 0x24320b9c04b0d4d 0x24520bac1d31832))) (q (q (w 0x24c4361417983da 0x83c1f4867282ff 0x16426087008357 0x6b619e80a308ea) (w 0x6b20d7c4550c85 0x202c42088b1018a 0x12ac65541b39182 0x12cc31041b98872)) (q (w 0x71e2108425089e 0x15d20ebc4f51229 0xe720edc0810376 0xcac23a84f101fa) (w 0x786060815a83bf 0x98a0f4c0e70a3d 0x8244a485ad0bc2 0xe601c847483df)))) (q (q (q (w 0x7de06281f18956 0x10619e804108e9 0x10406080bb07f9 0x85619082e28403) (w 0x236a0fbc1f70a3d 0x225a10dc8d31c96 0x19ec1ea421d8cb2 0x148c02e80150c7e)) (q (w 0x155c44c862280bb 0xfcc5774229821a 0x241968a55017a 0x8ee4b98158817b) (w 0xdec37a810d0289 0x8f62198514828b 0x8ce10482330b29 0x13c418e825909d1))) (q (q (w 0x3f42f185a70c22 0x10e405a851e8493 0x93667e80da816b 0x7a605680c503d1) (w 0x9212cc9db0049 0x222412c42619276 0x20ec059893b0f52 0x22241304263815a)) (q (w 0xd8c251807e84c3 0xfc4041426589ee 0x154430840838822 0xe8c13042678aa6) (w 0x30c10942618092 0x18c424b85af0e52 0x84e1bd86f50dde 0x16f4134c4af15bd)))))))) (q (q (q (q (q (q (w 0x13641dd815300b2 0x2f0a0a9c0070a3e 0x13444d58493095e 0x16bc27e84fb02a6) (w 0xdec37a86310dde 0x9ee003851f0732 0x14941e883f902a5 0x2b7c00589ec82a7)) (q (w 0x1224257848702ba 0x16f406180a4851f 0xdec37a821702a6 0x147c22283790e26) (w 0x147c211828f000e 0x15e44738631000e 0x12dc19483790e26 0x4ca052c37b0dea))) (q (q (w 0x1a4c24880a107fa 0x209a050c6ef0c62 0x20c37286d91342 0x53c0a881090982) (w 0x20e003851f0732 0x220a02cc05903c1 0x46403940c384ca 0x201c316880c80e7)) (q (w 0x362099c1a1034a 0x1efa06cc1e3033e 0x1af20a7c87d0b22 0x71c45241538aee) (w 0x1ffc17d80410df6 0x225c43986ad1132 0x42a020c6ad1146 0x42e17d84750df6)))) (q (q (q (w 0x209437a840b1421 0x216c1bd833d09ee 0x211c08585431096 0x84020884d1096) (w 0x42e01189148083 0x8040e341898312 0x228c3ff8899114a 0x71e17d86fb028a)) (q (w 0x52c0a680210312 0x30a0c4c37b0c62 0x62443988751316 0x211a0c4c041029a) (w 0x6243fc884b0286 0x21ca020c0210082 0x1ffc44c8897035a 0x28c42341898d5a))) (q (q (w 0x147c06281890d86 0x8465a40418082 0x382020c0410313 0x3cec08487ff0016) (w 0x11d4356847105c6 0x25f41bd8631067a 0x8a0d6c29306f2 0x245410781c70b16)) (q (w 0xdec31880211d0e 0xf14338868d045a 0x20740d080bb0182 0x256423c41e1821a) (w 0xd340d382f90bca 0x21dc43a85c904ca 0x1ac433381e11102 0x8b4297846107d2))))) (q (q (q (q (w 0x43440e868d0342 0xde4399897d0aba 0x69e06080bb0526 0x69c44b81c710e5) (w 0x840d680c50a3e 0x1c8a020c0410aba 0x50c022845309e6 0x211c212842100b2)) (q (w 0x1fe442c884d1096 0xdec3188041109e 0x51441a40418042 0x84415882f1066) (w 0x840208cb48287 0x8c0eb88ac8083 0x2a8c06780371692 0x24b421c87c5093a))) (q (q (w 0xa4c4538801147a 0x2b4062851f1166 0x4240704145909a 0x1640a284750826) (w 0x186c31887330c66 0xa4c1bd837906ee 0x84458884d1002 0x10a4020855d029a)) (q (w 0x127c228803a81c3 0x46455f403b893a 0x28f421c849d006e 0xa4c440888304aa) (w 0x18cc1bc8733108e 0x49429e414586ee 0x220c21a84f50b9e 0x1ccc14987fb10ee)))) (q (q (q (w 0x5143ce412586f2 0x2b406280b30a3e 0x5160708041029a 0x118433381250395) (w 0xb8c08482fd0016 0x51419e847506d6 0x1fec149837912fa 0x15740708881108e)) (q (w 0xcac2788ad481c3 0x115c28b84a30046 0x3f40a58179015a 0x147c070804101ce) (w 0xcaa092c0ad018a 0x21d408c81459e92 0x39c28b84a3024a 0x38405680c50a3e))) (q (q (w 0x150c09c41198082 0x4407341258046 0x28c25581b28273 0x4040ff81390a3e) (w 0x534010847501fa 0x49466a8041024a 0x260c48a40a38082 0x28e08c80e10146)) (q (w 0x2afc251850f0361 0x147c22b81df073a 0x11d407e8cb903e2 0x28c4408875029a) (w 0x10602080e10232 0x290408480d905c5 0x18e46a140a38526 0x62206cc84d1166)))))) (q (q (q (q (w 0x3140b040418082 0x12ac05340e18082 0x276428f847501b6 0xcf423a804b1e76) (w 0x6d2070c0e10082 0x3fc020411983a6 0x20ca070c0e1024b 0x157407f8021015e)) (q (w 0x38402089310812 0x1ee43648842815f 0x4e62fa884281c3 0x20d4010882b1066) (w 0x147c010804101fe 0xf2462e89148297 0x12c21c82530002 0x27645748833107a))) (q (q (w 0x52c1d487c7013e 0x2bc020855d015a 0x20d2000c0211056 0x147c23a89f903e2) (w 0x1ab4419409f9082 0x2bc000809f0f8e 0x2162000c0211056 0x12ac08c40af83e2)) (q (w 0x40a5c0c50082 0x6ec34481fa82f3 0x228c0bc88968313 0x147c06281250d5a) (w 0x52c28f41258002 0x213409288590002 0x60208931024a 0x1d042e683fd1a15)))) (w 0x1061748a890416 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127006075519007),(1,220454363217926),(2,8701401337294121692771898978721817),(3,1761313),(8,10604486807),(10,409868250168680467),(12,12214255649),(13,118208171548815),(14,8633913948806540812302),(15,792727004046802990),(16,183),(17,15704907872),(18,14228750536),(19,15704342625),(22,8043492064049836564513),(25,128649974784033),(27,119311441690777),(28,66192267688615845080326166),(29,8523382169133892862102),(30,86871083286561),(31,13893214353),(32,282282671486210483855344943110),(33,856720400505489514618327146527),(34,409845160357314579),(35,124256760250451),(36,968387732626915470),(38,725159261042597919),(41,8486344543255389225080),(42,927828394320977935),(44,10551893424771143294983),(46,144294845125146091801228233523530016350214),(48,2535600813381726960712028753510433),(50,2312449737668424247267662166745110),(53,179772432990214),(55,1058472920253874290),(56,927825091356991543),(57,120410282197149),(61,517972787932028935),(62,63473070155292609173970966),(63,65289926773522866186215450),(64,93695994163116321102151711),(65,155186373676203131736270024878639024398342),(66,6288079354822128305727094372368439),(67,12081004712),(68,276895188119542529707702894009510433681369394770706466),(69,12550774830),(70,1058448728111824942),(71,69823436008529866393845783),(72,36574212297355938035589142),(73,981863890114248736),(74,103367622153040725921095702),(79,64684394357862901943099414),(80,583943484960902628128693411188128620953622),(81,51509917566327511716527200114661572614),(82,313079884453149373929805626731920300957722),(83,65890700316498841330507798),(84,86446239720617418101612566),(85,69520835082764143993020438),(87,542273955836668836017659437078),(88,8670956121173276180594),(90,12618536832744187748377),(91,995415378846400626),(94,3858185466848698294028083097479201133080797199),(95,11437373171306787553299),(97,532376480151501892357965733914),(99,12416549017),(101,129208052736173),(102,886458767811997354467439075375),(103,121510733349021),(104,129204428857489),(107,109412398843081409199398927),(108,109416420589078797521518639),(109,981886979790856219),(110,4178636939803671142434021946114070),(111,12081045679),(112,871564799537629319040877379616),(113,12685107368),(114,8043744288718713208864),(115,986406526230118514),(116,4612231007314721300512),(117,29319329024914531941474310),(118,166029410197518),(119,20106885885987543685455339830433284127),(120,2535600813079495505808371459833889),(121,391843406298734618),(122,927841584635174935),(123,124259041951827),(124,12987435622747251335200),(125,4665464274594034706920154733994006),(127,1794255),(130,2332742053813671624023010051375133),(131,4243165518152532975645),(133,15704260654),(136,8338441779507691413526),(137,463901001343295505),(138,87421711286351),(140,69823103431138356519755798),(149,114852565094406978030247963),(151,11745222776),(152,12765583798204147130397),(153,15703957539),(154,4206335084794386464774),(155,68726658138172),(156,450639494108703341842704629791),(157,3689727160543600590854),(158,96768432914478),(159,25233760344),(160,38884340751517621634103887353587449887),(161,8043708259918808350751),(162,7600761173242425229344),(163,123314898163171308555829320),(164,522480784801194034),(167,63145348291003441873324978191420997691),(169,1058472919313563753),(171,1288047087694594070),(172,1288047087694594062),(173,1288047087694561294),(174,1288046537603203086),(175,1612398076126617698),(176,15503843414),(177,106393368170289171337265184),(178,87421510402193),(179,981870487116668955),(185,11142477494095115051046),(186,69823103431138356452605974),(191,1040445325859037242),(192,69519949675059811975553046),(194,503637012683250568798615480422418822086662),(196,8523287541306391724071),(197,119309226369078),(198,544750443698991235197847158899),(203,96218006151325),(213,32038231518424479794610182),(215,71032915284526946693070962),(219,188030649950359),(220,103370942648038786932858911),(223,12550791313),(227,539796866832242432592966844447),(230,14161666199),(231,203417369329699),(232,1058472368820052110),(233,8523328116583991533599),(234,842269898684211353),(236,15772434607),(237,6288118973741781913952178510684191),(243,104579721240502737086144538),(244,8080367521303252688919),(245,10671595665),(246,355810211233259546),(247,940943844211168035737010921517),(248,66193153172863779785138198),(249,19109721485375612037220243545558081558),(250,10688513161489111981268767336894274006150851846171),(251,66196584375353379920281631),(252,856725236946700783730016108570),(253,66527433523256),(254,8117414157133615939729),(255,1277980),(256,123615579906902096089448479),(259,264949393471234821048244518918),(262,2140029502325308669958),(264,1819512527466627115),(265,2454456319384417372527687511588895),(266,93693927983656080322551830),(269,13356496617655794884655),(270,8634058124470977789978),(275,70730241085226080816947315),(276,4421711386238358975924283461820422),(279,57181517660198),(281,13355924648405873598509),(282,842261101920002144),(283,124523344187269095199424524),(284,510078449901000413882450829344),(285,86446867058562749476102170),(286,1837537374155579485),(287,747764146627700804244639965211),(288,247723820377620494),(289,111830250545370408382062647),(290,842274296999182481),(291,68727262240860),(292,7708231791210006797421539622346779),(293,1819518574713471015),(294,8043708259921224261659),(300,968390482010407054),(301,1360113478899417102),(302,1360113478899384334),(303,1360112928808026126),(304,71032324934640404693893234),(305,39050737862767529169879832186316906519),(306,64984374927203939310100506),(307,208915598712892),(308,2454419177556055505889333669543942),(311,247614305093061503704348508178),(316,108861315989601),(317,170161290123241283879127072783825478344730),(318,963870386419859479),(323,129207784415402),(326,13651153627726985224245),(331,1053962173397336106),(332,13909362977973501091862),(333,11289920815357093109778),(334,7600743172038122463310),(336,102816485367922),(337,55617081712879596664397920),(339,100067639189619),(340,113810192195741),(348,95118293139601),(353,1017933926738862194),(354,503637011892226689829007205183768970280966),(356,1035927979517403175),(358,247606143921333798935885725702),(360,129208119943282),(361,11437526309087280939033),(366,1396146674501828646),(367,51509958133631061579194132508990234642),(368,1396146674501730326),(369,1396146124410372118),(370,1035941726299537583),(371,1058470167984726170),(372,416),(373,114856586921469712085499964),(374,1414234190802993194),(376,86871620321313),(377,1687676),(379,777481961752963220729441509426),(381,413),(384,963883580156223566),(385,4612231017210124361753),(388,968361341327909006),(389,13208413748960497688583),(391,481917599077490714),(392,12482895930),(395,47152719195987748139262007),(397,353),(401,1414163272303001642),(403,1414163272302936090),(404,50583642456090),(405,53332488683552),(406,517964540790104090),(407,93696215596118192817561625),(414,17594266599438),(421,14362312793),(429,10551929440923711389721),(431,129207784276138),(432,563016481593032760),(433,563003285842886688),(434,4665494006918778561878724394213398),(437,30790016974870),(440,13825745055),(442,544983387359035417),(443,432),(444,420),(445,428),(446,463901001343385614),(448,68727262109773),(454,8043428987816059871263),(456,424),(462,990912328974418034),(463,12027664488512367419398),(464,12027736546106405347334),(466,30226244885683268952932358),(469,2914833287466285522969),(470,1035946125889749142),(479,563012631691485213),(481,3473467),(482,218255339962374),(483,11585118278274758623261),(489,269898132273184108093777444898),(490,1486246156383649867),(494,544992186270933048),(500,222653386473478),(510,224852409729030),(511,123623216985037856403873806),(512,1824012830304206920),(515,11142315338119512449038),(523,569507430616245977644375138336),(524,113813011087375),(536,4237642543515028428393852107909265964690407458),(538,113257550340174),(542,819705165866516512),(547,1747451636638908488),(548,13825949754),(549,12470404365078758055954),(550,12618117929805699014681),(551,1837523629186318408),(553,213857293451270),(555,120410953375858),(556,13356496664934795034666),(557,986405979695562867),(560,216056316706822),(565,14630715485),(566,8707709976289488486545),(567,15704367200),(570,17594266632214),(574,129202281103457),(575,63140865398124028221031242144504447048),(582,1540279456911474710),(585,47834259308566),(586,12550791327),(600,34760639186070445586989094),(602,66527366414392),(603,1558296054712582170),(607,1558296054712647706),(608,15089702383366206349318),(610,517972787932479526),(611,102815746965619),(612,563013182521401386),(613,307045703955139225257006268448),(614,1558296054712647754),(617,37783396492986988374745143),(618,103916399476766),(620,1558295504352788506),(624,1035927976296177703),(625,1360112928807968785),(626,62476251402708054862894843430483329058),(627,14942425704640249831496),(630,986403780672307293),(633,14315123814493904920648),(634,2535566149850188328264132368547871),(643,68727262249052),(644,411077715827796721407849408258558233034758),(645,990912328102273183),(648,86871083253793),(650,15053106169082507141192),(651,986407080079573106),(652,981886981669904411),(654,11585118260682304167978),(655,1753174),(657,23575750736072334194630662),(659,14942074387581001416719),(660,932347938948333688),(662,355801964828901393),(663,1751930493898842135),(667,30225322453892447099748358),(670,194620672491619),(671,194621209362531),(672,194621209395299),(673,129208120270962),(674,15705358563),(675,15436898419),(676,15705333875),(677,8043492048657344897054),(683,14351832620417824284678),(684,517972787932512298),(685,13892837533),(688,26391433527334),(691,53332421484570),(692,11437373169657520111647),(693,8486322008209922318375),(695,4206118886174890352646),(696,32438948806682),(697,108206498447123605403295782),(703,563003285641101341),(706,15638249672),(710,3383355),(712,940939013525403961419945697309),(713,517972787999858726),(718,886456349665575011599486672938),(721,8670987648569556943002),(723,563016481593196636),(727,856757880895007686586643243027),(732,1067481765285863566),(736,68727262240828),(739,1666451723256750181),(740,30226724568576032986357789),(741,15052993577442018517068),(742,58830449360938),(746,66194370657973198062354454),(747,432378003176267802),(748,134155586912370),(751,120408268603551),(758,13724918087124272185396),(759,931043344219167655751412547668),(762,37782510941182860168790047),(763,120960977617053),(764,16443408564),(771,7600761199081552543776),(772,563016481593188412),(773,129207784399023),(780,711652310518538270),(783,981871590386171934),(785,14315123789751604543522),(786,34758794277445106609111062),(787,6715299442752342974490),(788,837753099749113888),(790,563008783870550058),(792,3514655),(793,3547451),(794,120407261962385),(795,6862891436133170233377),(797,481918149437308975),(798,56826413126651923451830359),(801,8671010161618616500338),(809,3547423),(811,309517352276634317414853787679),(813,14647165183078376472610),(815,1017933926604423282),(816,563016481593172060),(817,113811198918822),(821,15053106169082507100192),(822,563003285641076761),(826,127008023109791),(827,3187043),(831,463901001410535438),(832,517963990832963606),(833,32989308600346),(834,12987435652984156684320),(835,3547439),(837,11326751249810657181730),(838,517946946456313882),(839,10551893420373029634070),(840,13825605728),(842,34760011924706101771321366),(843,181425459019851),(844,517973337956999210),(846,3547447),(847,981870486713802783),(850,3350841),(851,11142315338119445266446),(858,70730646787462470421659686),(861,3318099),(864,10551929453568162258970),(865,117660227149882),(866,111229809129357253850562576),(867,86871888822305),(870,106393515834328600525152288),(875,91276150149420264703877134),(877,8485934649710345445393),(878,102816485163122),(879,4612167953620597448730),(881,396364600662482975),(884,846820507706706249576388157522),(885,311),(886,846785747067592254316488155151),(887,3514711),(888,103366957998188231465033759),(889,124259646742642),(890,3514715),(891,8486213921818798383151),(892,124258907734067),(894,120409074057373),(895,1058470169864003759),(903,4612231017211466883163),(904,12765664862997775466522),(905,3449191),(906,481918149437284378),(907,1414190210337841178),(908,544988887400488992),(909,12215115830),(910,846816880043695580120248672326),(911,3481963),(915,12765664863547799822362),(917,3481969),(918,86441553801710807428620317),(921,3449203),(924,45944494276076828241371152),(932,12987070831177367224352),(933,102815746990234),(936,15772278943),(937,1040455773166624883),(939,1058466323385000050),(943,12765583798203610259485),(964,8670987648570161225843),(967,8338914727845095194738),(970,1058472919716937842),(979,842273197286178931),(986,648584874647511056),(987,127007485706326),(989,67133519155187911042231414372339908647),(995,986406528108871734),(1006,9664692321),(1015,1099002568590942322),(1022,1216025228791111686),(1036,13651153631026661310514),(1038,517946396431958042),(1042,1017928976990388338),(1043,846853145309220564801958363154),(1044,120410953048178),(1087,8670956114024571551858),(1090,886435798775263908915116195919),(1091,120409073991837),(1092,968391028141899890),(1094,1035914785915191329),(1115,86871888756769),(1118,981886983818068064),(1119,1053968764360220768),(1123,14020376745076430102620),(1131,102816485294194),(1134,129208119681138),(1135,95667176079409),(1136,13825409121),(1137,1687672),(1139,196819561537571),(1142,129207784661199),(1143,15435898976),(1144,126454038577241),(1146,3449209),(1147,119857371389982),(1149,1058472368484507807),(1153,8486484160886587252763),(1158,247715023680618510),(1159,70730646877534465519370282),(1160,119852807954519),(1161,113810125013137),(1162,1425454),(1163,725166411962130462),(1164,126453501706337),(1165,86871083065374),(1166,15772278959),(1167,711621520836927503),(1168,3481959),(1169,12987052816778924843040),(1170,455616342022563348727372882056),(1171,1058466873409683663),(1172,103365435662481),(1176,15503909071),(1178,1695899),(1180,13208413755560050876454),(1181,129206509478030),(1182,1058448728514674830),(1183,11142297321521979711530),(1184,113810125045905),(1191,111833681743350910123655184),(1196,4243233054552609906714),(1198,257522661221303457866307723295),(1199,14020088512500382261301),(1204,129207784538284),(1206,8043600154838469697559),(1208,1040455772025569454),(1210,932341340871843994),(1213,3514721),(1214,3449143),(1217,355810211233259542),(1218,3416379),(1223,3481903),(1225,1612398074918617126),(1226,8043708259925788205083),(1227,129206509101201),(1228,12214255646),(1230,1053962167894270027),(1232,3449175),(1233,927828391099752463),(1234,981897974974750798),(1236,113810125045910),(1239,117659958714422),(1241,3416445),(1249,13577839566227331530800),(1251,113261912268854),(1252,12617998514),(1258,3416411),(1259,13825876143),(1264,113811198836895),(1266,6288294709540321106910483858055195),(1268,8486484121853924925523),(1270,1612355193964904486),(1271,1040455773099507878),(1273,8633787858466026315806),(1274,103366643761295),(1276,8043618185727237677083),(1277,59485062437019639940397353020015870024),(1279,981870487116439579),(1285,14430101705),(1286,14631010397),(1289,13892722763),(1292,1612345298024603689),(1293,8486484158686758821927),(1295,8523413693780991590574),(1298,118208171548814),(1300,3652689537967054798854),(1301,6862832853051513225232),(1302,13872496542762679066649),(1303,86869271273502),(1304,8634112156672665083962),(1306,8634112154473641828406),(1307,8486434619096563007647),(1308,91277847448039477437923375),(1310,13651153631026661179442),(1312,11437499272096421175318),(1314,11437499272096421175334),(1319,14020088509751603503133),(1323,15772434587),(1324,725166957623975991),(1325,1058466322848465038),(1326,129207314800782),(1327,1058466318485553230),(1329,11437526291494759424041),(1331,1693419987257720888),(1334,96216797241383),(1336,11437373169657520209951),(1338,711654512695975969),(1340,199018853261347),(1343,11585037196439035723823),(1346,10671571089),(1348,3416427),(1352,70124671235663605653512337),(1353,927808051544481870),(1354,1711436585058926652),(1357,1040449725315760270),(1358,96768768606367),(1363,87971601817742),(1368,102815948423322),(1375,120410617782426),(1386,14765744338),(1388,1630371791766306890),(1397,12765709902292852490266),(1398,1035907085977919535),(1399,32039412254177977467813894),(1405,986376289995956366),(1417,10201194520),(1425,13892845727),(1436,127558852591655),(1437,1612355193965133894),(1442,101166680875153),(1444,1058466873409683661),(1446,120410617757883),(1451,102816283861146),(1455,1612380482799722594),(1457,10738720918),(1478,15436054633),(1479,14020088512500852416604),(1497,127008761258150),(1502,129205234262173),(1517,65288783422205408773849233),(1526,113810192195729),(1528,932333094467485841),(1531,32040223946947669793529928),(1536,15772434639),(1544,10551929453568162258958),(1546,15772278929),(1563,12214460470),(1564,12550660253),(1566,1058448728716075162),(1568,96218408689806),(1569,14020088505352482938909),(1571,12214992950),(1576,102816485294234),(1583,1035927981598785678),(1584,124807925784691),(1595,1058470171944501402),(1610,102816149790865),(1612,842274297200484497),(1615,13651113095330943262770),(1621,12617969311018801094687),(1624,13825720350),(1626,13825916982),(1627,15436726374),(1630,113260301656094),(1637,96768768688283),(1642,113262180704314),(1649,103371201321300480420937750),(1653,725166407935049756),(1654,85771571437596),(1655,85768417288283),(1659,102264245854266),(1668,986391685037899935),(1672,119857237205085),(1692,1687696),(1694,1053929182612791326),(1697,13355929156955920621615),(1700,12618090910408166268950),(1702,14362542169),(1706,103365905481785),(1707,1058472916629209118),(1711,1040418382992457758),(1716,115459191160925),(1722,88520954486814),(1723,129207314825403),(1724,85770228736031),(1726,13208386729564038815782),(1729,13355924648408021327914),(1734,1035941172315086919),(1739,127008760987814),(1746,113812742463633),(1757,124806650757288),(1763,111613048217770),(1765,1693419988130259000),(1766,1058449279075877039),(1775,1695915),(1779,127005338452137),(1786,120410617364623),(1792,8486430115490425069607),(1800,963870386016215063),(1801,8633913996085943459883),(1805,711654509138894875),(1844,101166882226237),(1845,13356375050705580163179),(1848,13893157009),(1849,123617129618052973334986786),(1868,103366643802269),(1875,108202661326189092844003375),(1877,104576695600647841765384221),(1888,104576695519583047935803407),(1897,53198971783200660266270860),(1909,55616823422429918951276689),(1915,111829881506892948957519927),(1919,57495520299320238845096499909224529946),(1924,108203104088588605979025455),(1927,13872987473606244515896),(1932,86871888592929),(1941,79171347488855),(1949,981886981401468955),(1956,927827291655610446),(1962,128656685768782),(1963,13577857593819712462896),(1982,126457662455905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573322 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2202013c0271159 0xe140394125853a 0xee01b803a80e7 0x30401d83ef0749) (w 0x1fec43b80ad0176 0x22942f188a28297 0xa6451641798b9e 0x1e8445285e305fe)) (q (w 0x26140a741a79146 0x720a7c9b313aa 0x24420d6c4070066 0xe4c0e984930886) (w 0x5fc34041b1818a 0x25f40ed417f9096 0x64003851f06f2 0x5e20d9c0210002))) (q (q (w 0x6cc29c81799dee 0x6c4399817f0526 0x8400c80c506f2 0x3fc00080070a3e) (w 0x101c29e818482ff 0x1a1c1bc873304b6 0xbb41b9418586ee 0x173a0d8c27104a2)) (q (w 0x101c0c2853d056e 0x6f4260870d0362 0xbd412080810386 0x25f439986870c66) (w 0xddc1b581510212 0x53414980dd06f2 0x6406281710aba 0x4003851f0042)))) (q (q (q (w 0x3760bf844902fe 0x144401e85391031 0xbdc13f82811b2e 0x18cc17a80810376) (w 0xddc1b5897d0e66 0x5c40a6829306f2 0x147c0108019018a 0x5fc0008449000e)) (q (w 0x1eea06ec0dd122a 0x130410283e90e1a 0x1a3453f83230212 0x18cc1bc87330526) (w 0x5fe0e1819f06ee 0x5fc31281510dad 0x18cc34381710362 0x3141b582f506ee))) (q (q (w 0xde44be80810526 0x8400c80070a3e 0xce01988ac82ff 0x146412088990281) (w 0x147c0628151021a 0xfd42e54141800e 0x3646a181d30aa2 0x1c2c1e4853f083e)) (q (w 0xa4429383fd0082 0x2a242ae830f0346 0x243402b804b05d2 0xbd45384185818a) (w 0x4341c680da8367 0x2bbc1f78794836b 0x10c57584450792 0x1c28f814d007a))))) (q (q (q (q (w 0x5040c240438b16 0x64003851f0066 0x1840e98152830b 0x3cec12088991222) (w 0x54408680db0a32 0x1c28f8019018a 0x20041344153830a 0x2bac23584fd114e)) (q (w 0x24441a584b709b2 0xfc3ca83c902ea 0x243402b837b0dea 0x1dfa01fc915018a) (w 0x1443be876f0086 0x54c4868057007e 0x24541bd86f5030a 0x147c0108019018a))) (q (q (w 0x102406e8001000e 0x15b4088403f81fe 0x6ec20e82e30726 0x25f4034828104da) (w 0x74c13c404386f2 0x144448684ab0096 0x5340118043036a 0x147c0108019018a)) (q (w 0x37401f8001000e 0x150c0ec404381fe 0x37401f804300d3 0x15442528446807f) (w 0x350c1ca8cab079a 0x209c21c845901b2 0x1c3437284ef0a7e 0x1042ab84c10792)))) (q (q (q (w 0x42412086a70386 0x82c06280fd02a2 0x1a1c1bd86ef0066 0x147c1748a8906ee) (w 0x220a020c4cf000e 0x1a3c09988770cae 0xcc06280410087 0x1c28f837b0c62)) (q (w 0x245401f80dd0aba 0x10601080010032 0x18c406281410085 0x104003851f06f6) (w 0x401080190066 0x97a020c915007e 0x2ecc0dd82e30642 0x54463b83df004a))) (q (q (w 0xde44be80c501fa 0x1c28f83770d0e 0xfac03987948087 0x1a3c4d181770f7e) (w 0x3140a68043121a 0xdec3188543122a 0x6bc00c80070a3e 0x374020803f0002)) (q (w 0x43412640438042 0xca421c864280e7 0x1a3c4d18873134a 0xdec3188073121a) (w 0x8400c80c5029a 0xfc00080070a3e 0x10c06e8041122a 0xd2c29881368083)))))) (q (q (q (q (q (w 0x10e41718cab063a 0x3144f788250376 0x10e003851f0032 0xb8c17a81bb05ed) (w 0x18cc1bc897d06d6 0x1294137407386ee 0x13bc21c84931956 0x16541e483cd0aa2)) (q (w 0x3140d183210b32 0xba4544837b0dde 0x14e422c810901fa 0x1bbc01980430642) (w 0x2a241bc897d06f6 0x64003851f05d2 0x44617a8e688087 0x6ec10182e1064e))) (q (q (w 0x2434025826d04d6 0xde44be80c502e2 0x1c28f83770c66 0x1ca0a0c0210032) (w 0x5040b880c50086 0x64003851f13ae 0xfc06e80230042 0x5044ca80010082)) (q (w 0x40a6802313ae 0x1040348041007e 0x211c188803f81ba 0x1f2020c03f01fe) (w 0x32ac2fd80438872 0x31442c86c300c2 0x1bbc42687f9109e 0x141c003851f06f6)))) (q (q (q (w 0x213406e85a909ee 0x840008019007e 0x2154020884b10b6 0xbd41b54041807e) (w 0x124c1c9897080d3 0x6406286430872 0x150c003851f0042 0x37606e80410002)) (q (w 0x37414080d10081 0xfc426817d0eea 0x18b442140018002 0xfe51a883d1c26) (w 0x71445a84f5119d 0xa4c4ac89e5033e 0xde44be820b007e 0x8400083770d0e))) (q (q (w 0x714040403f804e 0x1c28f801902fe 0x3fc65a40418042 0x233a06ec02101a3) (w 0x23120a9c8b50cae 0xb8c18e853704ce 0x28e40e2827504e6 0x1d3c013813302a6)) (q (w 0x1a1c1bc897d05f6 0x15c36080c506ee 0x24541bd86311822 0x9d4139853682eb) (w 0x147c0ba80dc82ff 0x151448a803f0f1e 0x54a06ec0010042 0x5d6105837d0482))))) (q (q (q (q (w 0x7141388d5505c1 0xcec0a981859472 0x54418787150346 0x1a1c1bc897d02ea) (w 0x8400c817106ee 0x3740bac019018a 0x1514010878f0a3e 0x245401f80270002)) (q (w 0x17d4132851e807f 0x20cc41a80dd9086 0x72e010803f13f2 0x14643ff88990cad) (w 0x15342b141d7821a 0x1c4c0a9817f0a9e 0x82c2b081a306f2 0x11d418780c105b6))) (q (q (w 0x9c00081cb03ae 0x147a01fc03f122a 0x245401f800702ea 0xfe01380010042) (w 0x174c54a843909d9 0x2b64190831f0792 0x3f441d8a350992 0x5541ff866a82a7)) (q (w 0x1e3c28f809f135e 0xfc011802702a6 0xbec3a787f7106e 0xde4399837b0c62) (w 0x42a282e91512 0x317a04fc0211086 0xfc01384c90406 0x12c00080211076)))) (q (q (q (w 0x794352830482a7 0x270c1ee895f0cd6 0x147c1ad8841135e 0x27c0ac81530f1e) (w 0x8c01388430b52 0x1c9441b883b007e 0xdec31882fb0e9e 0x27e00080210a8a)) (q (w 0x27e401f80dd0045 0x27e010809f1066 0x233c2d482491199 0x1ccc17d874f0002) (w 0x119422540dd86f2 0x14ec0a9c5d30b9e 0x30426086e501ba 0x4341bc8733018a))) (q (q (w 0x37609982930212 0x92c2d582090d31 0xfa4051853b0b9e 0xcf452082e30016) (w 0x25f4127813301ba 0xa4c08483790e66 0x28e00088cc8017 0x13ac278842f08fd)) (q (w 0x18b42cb854d0792 0xba454482fb0e9e 0xb7c2e040dd8b52 0x374190831f0412) (w 0x7c4084837912fa 0x3f406285d50952 0x175401381330696 0x28c07e8023018a))))))) (q (q (q (q (q (q (w 0x1e3c28f80c503e2 0x9c2a280210016 0x404f803f0046 0xc7c34b85968017) (w 0x1b5428a82eb0852 0xba454482fb0e9e 0x3cea051c5a91132 0x72419e800d13da)) (q (w 0x10cc05184c10182 0x2c48185190ffe 0xfc0118027021a 0x404f83790e26) (w 0x227413288ce8017 0xf1432087fc8147 0x3761bd863102b2 0x3720bac52f088d))) (q (q (w 0x2ec011824f0266 0xfc00584750182 0x11c655400b813e 0x1cc25582490512) (w 0x1e142d48281119a 0x9c2a2889d119e 0xfc011817d02e2 0x1d3c00c851f018a)) (q (w 0x1ccc1bd86ef05f6 0x84005800706f2 0x1562023c10d0002 0xb7c27782090792) (w 0x174c2e7819f0872 0x147c149853b0102 0x3f40108019000e 0x3694440409f8212)))) (q (q (q (w 0xe6441281b90a22 0x6428f814d0726 0x17b2099c021000e 0x1cec1238137067e) (w 0x1aec29884a50956 0x31409988270dc6 0xdec37780190a3e 0x1ccc04f8109021a)) (q (w 0x84003837912fa 0x32ac32f80f68267 0x64003851f0696 0x151404f81330042) (w 0x1bbc01f8023004e 0xde4399897d06f6 0x11c07e80010016 0x22640788f3a813f))) (q (q (w 0x27c07bc5190ffe 0x8c00c851f008e 0x840058007007e 0xa040a04047821a) (w 0x29b4040409f8f0a 0x12c1bc897d103a 0x1e2a099c0c5121a 0x50413882810d8a)) (q (w 0x5f404f82fb0e4a 0xfc00580470046 0xf947be400b8002 0xfe07e854718ee) (w 0x23340fb80b11ef9 0xfc00080211076 0x22ac000890301fa 0xd7a01fc00b0002))))) (q (q (q (q (w 0x151c00580cb0446 0x440ff40478002 0x3ea008c14d01ce 0x4428f80c501fe) (w 0x12cc4fd40118002 0x1c3433585410972 0xde438981c70982 0x10bc08688990ffe)) (q (w 0x344f6409f8af2 0x1c4c06081c9067a 0x172c335400d86f2 0x10bc00684c1013e) (w 0x14643ff88991e76 0x40407e858b0022 0x2c023803f021a 0x3444fc40118042))) (q (q (w 0x111a008c0210022 0x7045224047885e 0xdcc2ab862305ea 0x66c02c833b0686) (w 0x21d428e83230502 0xd7c1f282030d22 0x229c07e88b318ee 0xa4c08087c51002)) (q (w 0x32c2a38021106a 0xde44be837b0c62 0x297a02cc3770c66 0x31460880650096) (w 0x18c402c87570a3e 0x200406d87c506f6 0x40108011106a 0xfc08681010016)))) (q (q (q (w 0x68411681aa8023 0x24346881d0176 0x10a452e882e807f 0x18c40ac804b007e) (w 0x162c010837b08ea 0x166008800b049e 0xcac27889270759 0x19622b85170946)) (q (w 0x19428f80ff01e9 0x8402c8475015a 0x16600580110002 0x115c29c815f0941) (w 0x56401f88b10f1e 0x18c438980ad0a3e 0xdec1bc8475018a 0x8402c88351156))) (q (q (w 0x2c127858b0002 0x99442140598022 0x102421b805c80cb 0x159c3fb80090286) (w 0x56401f88351066 0x93c23a837b0c62 0x4400580210b16 0x2474439403f80b2)) (q (w 0x99448e888280bb 0x31428f81c700ba 0x84005847500b2 0x19428f405d8022) (w 0x20cc42080ef0042 0x8402e883b106e 0xfc02c80110002 0x31042a08b5e80b3)))))) (q (q (q (q (q (w 0x14b4100877f0e1a 0x56402583790e26 0x8441a837b0c62 0xb6c2b8405d9002) (w 0x317c1c9820313da 0x147c02e88750092 0x22ac45888ef018a 0x5640258059106a)) (q (w 0x11d43188713015a 0x8401f837b06f2 0x44005858b0002 0xfe318823a8023) (w 0x1664c18e0105c5 0x79451482f911c5 0xdf433f8a45040a 0x1b940a9853d038a))) (q (q (w 0x55407684c10e1a 0x1a1c399858b0212 0x31406084cf06ee 0x2c2a388ed00b2) (w 0x24541bc897d0526 0x17601080010022 0xad43118a631101 0x3804102852f148a)) (q (w 0x1a3440e87fb10ee 0x23b402c805d03da 0x25f448a800b0042 0x42a3801106f2) (w 0xa1c1b9405d8526 0xbd40ce867f04e2 0x1df40aa896d0406 0x44c17189e5148a)))) (q (q (q (w 0x8408689031436 0x1a1c1bc897d122a 0xa4c000854706ee 0x17241ea8efe813f) (w 0x2c646088a3085e 0xad40588a630589 0xf1452286b10da6 0x684102825708a6)) (q (w 0x1a3440e80bb0182 0x27c0f6847502b2 0x2c2c5829300ba 0xdec37a8631122a) (w 0x441bc873312fa 0xc840bf893e80bb 0x16443d88770163 0x260c025805714ba))) (q (q (w 0x25f407e81e9067a 0x1661bb868706f2 0x249c5a480370f39 0x115c251832b09e2) (w 0x2b4059851f0a2e 0x1640f684750d82 0x3cea068c37b0c62 0x9d416e822905f2)) (q (w 0xdf433f8321040a 0xde44be81550182 0x840008a1b1206 0x2c2073c10d0ffe) (w 0x39c19e82e300ae 0x4344818a1b1132 0x1a1c1bc897d0042 0x4d2058c00106ee))))) (q (q (q (q (w 0x15e444040e7834a 0x1c4c43d8e010ac6 0x264a077c1ed06f2 0x3bc1318049038a) (w 0x304025851f01ce 0x56436080ad0176 0x17406880b108ea 0x2454005858b0042)) (q (w 0xde4389837b0c62 0xa8a024c0010022 0x168c138803717b6 0x5543e282030cfe) (w 0x3f4080809f13ca 0x1341bb86870016 0x151c45581130efe 0x1e8c0568a4505ea))) (q (q (w 0x147c14981810166 0x8448a84e10102 0xde000837912fa 0x14bc3118a631161) (w 0x1a3440e82b5040a 0xa4c5228181006e 0x2004453837912fa 0x4448a804909c2)) (q (w 0x2c201bc0210002 0x136000802100b2 0x2b402582610a3d 0x564360862710ea) (w 0xdc02681ed08ea 0x841bd86310092 0xde00889150016 0x1264fc88ed138d)))) (q (q (q (w 0x113c5fb801507f9 0x147c12c845f0866 0x23b44198567017a 0x20bc02580571276) (w 0x1240f6847502b2 0x151c1bd86310dea 0x20dc00089150b16 0x260a00ac0210fee)) (q (w 0x147c07f882f01ea 0xdea024c9f90f8e 0x8461b882f007e 0x20cc0328834807f) (w 0x2454024803f0042 0x2c0088835002a 0x147a026c021006e 0xfc419804d0272))) (q (q (w 0xdc41a80150092 0x840058011122a 0x15e403088828023 0x10a43fd88771102) (w 0x8400c80070a3e 0x4407f80159efa 0x8541be40378002 0x15e4183403f838a)) (q (w 0x39c35185631432 0xb8405f828b0a4e 0x21ec3fd8e0105c6 0xde4389897d0042) (w 0x15c1bd86310d1e 0x1a42024c0c5121a 0x245403982810f12 0x5c42a382930082)))))))) (q (q (q (q (q (q (q (w 0x25f400c851f018a 0x136010800706f2 0x147c04183990615 0x3fc43a4059800e) (w 0x2004267858b00b2 0x1dfc140807280b3 0x3141cc842d0142 0x12c52f837b1002)) (q (w 0x5c44588059121a 0x133c00c851f018a 0x1c1bc87131156 0x54401f40598042) (w 0xfe003851f018a 0x268c073899314b5 0xfc486804b00ae 0x24540c084e10522))) (q (q (w 0x25f4389804d00b2 0x53401b88ab06f2 0x314000800b0b16 0x4400c80070a3e) (w 0xa040da40378042 0x10448a813300e6 0x147c06281710526 0xde44be80370032)) (q (w 0xfe0108011000e 0x147c08680f71205 0x4400380370032 0x79a020c0010042) (w 0x233c37184f70726 0x1bd444e88cd0956 0x314486804b06f6 0x8400c80070a3e)))) (q (q (q (w 0x1a0c08882e0809b 0x9ac13682030376 0x147a02cc37912fa 0x1e3402ec00701e2) (w 0xa043c0876f0a22 0x53400a804d00b2 0x2434025817d02e2 0x64003851f018a)) (q (w 0x16042f740158042 0x114c27b873b09e6 0x111421d81e70a4e 0x12ac371848d0726) (w 0x22d4402889d119a 0x1bd437782fb0e7e 0x243402b804b06f6 0x64003851f018a))) (q (q (w 0x8c4284404d8042 0x28642a782cd0a6e 0x68c14580e7045e 0x71417182e1017e) (w 0x24540248057009a 0xfc020890d002a 0xddc4be87130d0e 0x4005858b06f2)) (q (w 0x64003851f018a 0x440bd80370042 0xa0403c877e802b 0x8400c817100b2) (w 0x286429b40418096 0xb842b080e7040a 0x138402b817f0522 0x1c4c02089150302))))) (q (q (q (q (w 0xde401f890d12fa 0x5445388ab01b6 0x4005858b006e 0x64003851f018a) (w 0xe7a005c0210022 0x214c35a8d7d076a 0x8342e6401190aa 0x54c0fa84d70352)) (q (w 0x4416d85cf0ba6 0x1b8436584490812 0x30405d800308c2 0x214c3fc884f018a) (w 0xde439987131056 0x1122001c8551462 0x11407540118016 0x4420480ff1096))) (q (q (w 0x1fe4001833d00f6 0x8442a884d10a6 0xe127800b0002 0xd8c42c8433028d) (w 0x212c426884f10b6 0x282c01283ef0016 0x1e6444483fd19aa 0x2cc0f480bb0a3e)) (q (w 0x1fe405680c50182 0x2c010884d1056 0x147a008c00301fa 0x2134010878f015e) (w 0x56000800b0a8a 0x148c217800d08fd 0x10dc1b184f70866 0x216c17d874f0b52)))) (q (q (q (w 0x102400a884b008a 0xc008833d19aa 0x20ac42987f9109e 0x2154000884d0042) (w 0x372001c24f0016 0xc23a80c10176 0x213441587f9049e 0xe7a001c00b0042)) (q (w 0x31406080bb00d6 0x215449c88588023 0x20ac0e283790e26 0x5600088530042) (w 0x10cc2e180110ac9 0x21343fc81550cfe 0x214c0e283790e26 0x2c00080211056))) (q (q (w 0x94132885a804b 0x1e3c4258cd50812 0x151442680c50a3e 0x54010882b0002) (w 0x960058003122a 0xb8402b82af0add 0x11d419e803785c6 0x24540e28015004a)) (q (w 0x25f441588530006 0x2c000802106f2 0x216402e885a8007 0x963fc884f002b) (w 0x4010882b10a6 0x2c4268003007f 0x1c4c07385628007 0x11a41d2404186f2)))))) (q (q (q (q (q (w 0x10416c8dcb03f6 0x21642198579085e 0x1fe442780c10176 0x162c426882b10a6) (w 0x2c17d873f0006 0xda020c0010042 0x340754037838a 0x11401b800d90b2)) (q (w 0x12c2048a5d1096 0x10423a833d19aa 0x214c3fc837912fa 0x2134010882b0002) (w 0x1a2a020c0030016 0x19fc14d822b04ea 0x1260a8809d06fa 0x2c426803f0081))) (q (q (w 0x8ac1f48210807f 0x3040aa837d0cfe 0x444f640418176 0xde438984330023) (w 0x214c3fc840910b2 0x844158001109a 0x13600584490016 0x12d4234842f02e9)) (q (w 0x213c42c8f0f0866 0x1cfc42688530ff2 0x13416c800105f6 0x136010800b1056) (w 0x213442987f90019 0x29744258045049e 0xcf420480030096 0x84005882b0002)))) (q (q (q (w 0x2d144b4400d809a 0xd94170893b05ea 0x2a40068915038a 0x20ac429814d14ba) (w 0x18c401f85470006 0x12c1bc897d06f6 0x84005804d067a 0xe00584490002)) (q (w 0x213401080251055 0x2c001800110a6 0x55c01b815a8003 0x299a001c6530d3a) (w 0x21ec4408071024a 0x21cc0a788828017 0x1f6c515816a801b 0xbd40d840258002))) (q (q (w 0xde1bb863306d6 0xb741b5800f07f9 0x17f4217831d089e 0x43c3a48a950bd2) (w 0x3fc3f188f70a96 0x1fcc2198c150fda 0x1f9c3ea87e50fe2 0x407e802517e2)) (q (w 0x1a741bd897b0812 0x1d417d874f06ee 0x1fcc5098aea801f 0x4012c7e50fc6) (w 0x3fc007837b0dea 0x58c5128628807f 0x2134425885b09ee 0x1661408058809b))))) (q (q (q (q (w 0x9201fc997007d 0x132012c37b0dea 0x248a026c37b12f6 0x2a6c2ad851f1a22) (w 0x3642e6821b0792 0x82c41285390a8a 0x13402c891512b2 0x244c03380ad039a)) (q (w 0xfc01380ff004a 0x25ec0008021001e 0x3e1748a8906f6 0x28da012cf2b0125) (w 0x147a018c9750062 0x1b423e403f804a 0x5ca026c0011236 0x24c407e816b0ad6))) (q (q (w 0x7345b1405992b2 0x16433a8545104a 0x13401389e1122a 0x8467b891b007e) (w 0x3c1bb86870002 0x156c18b400f81fe 0x22c442680010fca 0xefc15487c4809b)) (q (w 0x213444b88b3009a 0x407f800f0fca 0x8cc11f8716801f 0x84007899880b3) (w 0x4658400f8002 0x1b631a8d3880cb 0xb9a039c11f05cd 0x1942a3807594ae)))) (q (q (q (w 0x465e4079801e 0x1ca03dc00f00da 0x22cc2f185cf0a72 0x22c414983790e66) (w 0x403d87e5109a 0x1a140f58cee80e7 0x2b406486cd034e 0xdec4bd808196c6)) (q (w 0x40078cbd19aa 0x10a44d2408380e6 0x163437d409d81f2 0x20c28f80e5013a) (w 0x212041c00f00e6 0x147c29e870d1ce6 0x5242e783430872 0x15742f184d3147a))) (q (q (w 0x1ccc1bb869d0526 0x22cc458808586f2 0x229c4268801112e 0x1cc03c858b0106) (w 0x1e6149817880e7 0x327a041c00f1961 0x10a443d88811526 0x1ccc0138cd50526)) (q (w 0x27e039800f06f2 0x138410584b11a85 0x8c45588bf122a 0x2a240138021109a) (w 0x27e039809f05d2 0x25c40b581b71be9 0x845b185df023e 0x15240008cbd0102))))))) (q (q (q (q (q (q (w 0x27c224897b0dde 0x206007807306f6 0x147c65e806d0139 0xdec4bd80010102) (w 0x9244594081801e 0x82c4ac829708de 0x213401189151162 0xde43a787330102)) (q (w 0x1cc013800f05f6 0x206000808280e7 0x11a041c02111f6 0x11e21984cb0966) (w 0x10bc27387190801 0x15043858677008e 0x20c48a81c50ac6 0x21dc44084330af2))) (q (q (w 0x162c039800f10f6 0x11e21483790e26 0x22f2041c8fb1229 0x11c43a806d022a) (w 0x11e0408073001e 0x11c04fc54300e9 0x34e2023c08100e6 0xba4423800d03d6)) (q (w 0x1ec0008cbd0852 0xa5a039c047001e 0x10b4105877f0c6a 0x21340118875122a) (w 0x3c00080730fca 0x844cc8047004e 0x10fc5fb400f8002 0x1d7c09885670866)))) (q (q (q (w 0x1bd43f387b31c36 0x1024007891706f6 0x1f8c3f287db0b16 0x245c3f240478002) (w 0x11e07f804680e7 0x1ee6a6857f0fb9 0x23b42a3893103fe 0x11c0c781950326)) (q (w 0xf1c3be4081801e 0x33dc14984370f1a 0x2861bb863319da 0x282054c93111e1) (w 0x11c0c781950102 0x35341b04081801e 0x151c49888b114b2 0x2be0c988b311da))) (q (q (w 0xa4c05781670bad 0x63c040884d0f8a 0x310a023c00f008e 0x1cc3d940818a0a) (w 0x1d3c3f98d3d0102 0x43ed87e505f6 0x202039c047001e 0x2be3ee80818b52)) (q (w 0x63c0ca80ff0141 0x1582050c00f00e6 0x245446f820b020a 0x213440087c50046) (w 0x6540c780a1114e 0x3c023802700e6 0x3c1b88065008f 0xbfc25a4047808e))))) (q (q (q (q (w 0x1fc430c87910fd6 0x11c0078d751aae 0x15e439c40658002 0x246421b878b0ed2) (w 0x3c0328193032a 0x1ec4988d3880cb 0x64c0ca818f03fe 0x11c00780651aae)) (q (w 0x33404140658002 0x12d434e87131a9a 0x84455837706f2 0x1f9452c88b10326) (w 0x2e424640738002 0x1bc28f8d4d0872 0x1bbc44b81af0f1e 0x150c459837b077e))) (q (q (w 0x1e8c426802100e6 0x1f940c787c50326 0x11c00780650002 0x1fcc0408cea808f) (w 0x1d3c01380010fb6 0x1d3c057406585f6 0x63c67b8ced05f6 0x9c0078065032a)) (q (w 0x8dc5144065808e 0x13c0de828b0522 0x1584316863b00ee 0x213410582fb003a) (w 0x1f14459846f068a 0x63c48a88df0efe 0x1f944268023032a 0x4023802700ca)))) (q (q (q (w 0x1864181400f801e 0xc0200ec7910fe2 0x1df2011c6070472 0x11e3c6876b0b22) (w 0x233a027c0a91a99 0x214c46689e90486 0x1be140891480cb 0x2452039c24f03b9)) (q (w 0x87c48a40778442 0x28613f891480f7 0x287a054c24f12e1 0x37c48a40af849e) (w 0x2f649e89148163 0x245205fca9d1229 0x332c48a40c99cd6 0x36664a891481a3))) (q (q (w 0x89a06dce991229 0x1bfc48a40df849e 0x39e61e891481cb 0x2452075cdcd1229) (w 0x198c48a40ef837e 0x3d6172891481e3 0x245207bc1971229 0x74448a40fb8c16)) (q (w 0x14e02989148203 0x2452082c12f1229 0x125448a41098a52 0x43e1278416821b) (w 0x2452088c24f11bd 0x32c48a41159bce 0xc601889148197 0x1fca092c0070a3d)))))) (q (q (q (q (q (w 0x1f9c3ea812f80ba 0x4c63f287f10fd6 0x20a099c00f0002 0x5442640838042) (w 0x17200ac84f0ff2 0x1d4409941358ede 0x1fec02e88828273 0x50643a88771102)) (q (w 0x20c753853900e9 0xde4389813302e2 0x3c09c8141024a 0x2fa041c139196e) (w 0x840188d3900de 0xc6099800f02e2 0x214a05fc55b0c6d 0xcec0c24015802a))) (q (q (w 0x5b407e80ad0e2a 0x1a1c1be804b02d6 0x4e610583770d3a 0x73457d80651049) (w 0x246401080671226 0x2040ff842910f6 0x5409c88ab119e 0xbec1bc874f0e66)) (q (w 0x20c01385450062 0x3c09281710266 0x7bc144863a802b 0x10ac1e940318686) (w 0x61c29f8d430b32 0x196c31186550cee 0x1a7431d837514c6 0x18cc28e82e91512)))) (q (q (q (w 0x196105812506ee 0x5a2018c0310861 0x19e003817101a6 0x360c4ce853700c9) (w 0x11642cc855100b2 0x1a1c0b8821b1a86 0xba454483770c66 0x2146af40598416)) (q (w 0x1963f387d50fb6 0x246c3a784310191 0x28bc1a1872b0e3e 0x16a409b83c305f6) (w 0x1f8c47b80650a96 0x1fc43f98cbd01fe 0x43ed87d50fca 0x2fc2032c0150aba))) (q (q (w 0x3c0b880bf023e 0x213466a884d00ca 0x1842fd807c8103 0x1a543218027048e) (w 0x244c07e80ad039a 0x10a442380bf17e2 0x216c040884b09ee 0x213c361884d10b2)) (q (w 0x1c0b880210ff2 0x19400a800f024a 0x3fc0b8806c80fb 0x2fc2036c00f00ca) (w 0x60c083878d11ba 0x22942ad81ff141a 0x1f4032801502e2 0x206036800f024a))))) (q (q (q (q (w 0xefa041c55b00c9 0x2fe3be878b0f6a 0x2fc407e868d11b9 0x60c1a28613017e) (w 0x20404181ff141a 0x3c0b882fb0e9e 0x1b403e8065002a 0x22cc042809e8103)) (q (w 0x200445388b1112e 0x3c0b880270102 0x1b403e8065002a 0x60c5f680468103) (w 0x1940b8855b03fe 0xbec3a7808100fa 0xba44ea83770c66 0xc2023c00f00da))) (q (q (w 0x1c943a78a89009a 0x225c45982fb05d2 0x11c40088b10216 0x542ae80810b16) (w 0x150a018c06d00fa 0x1ccc03a853900f2 0x3c092817106f2 0x1b403e8065002a)) (q (w 0x14e402c4047804e 0x6f401b89ef0526 0x1a9c07681bb0386 0x2a9c056804b035a) (w 0x40938b6301ee 0x542ae800702e2 0x1a1c2c5807d00ca 0x1b4018804706ee)))) (q (q (q (w 0x10a4006400f801e 0xba42c5807d001e 0x360368031008e 0x3414b820b0215) (w 0x1b401880470b16 0x44cc400d80fa 0x622000c00d0042 0xe4c4f6400d8726)) (q (w 0x154c2a685ce801f 0xc60e2822e802b 0x113201bc19101a5 0x1a7417f82d3001a) (w 0x361bd86ef06ee 0x2023c14510e9 0x151c07d404d8632 0xfac43f40598002))) (q (q (w 0x36ec05080d101ce 0x3ec03b808b11ae 0x202cc0590002 0x132446d406580f6) (w 0x3bc53a406d919a 0x14ec214845880eb 0x1e67be83910e3e 0x1ee455846f0d31)) (q (w 0x83203ec8870001 0x12c0ac833d012e 0x4c138822b003e 0x2cec65e8f570376) (w 0x1c9429d85791272 0x24841bb865305f6 0x1e47be804d0722 0x7e03a80008027))))))))) (q (q (q (q (q (q (q (q (w 0x1f400f801311c1 0x194013810b01fe 0x13243f9401380b2 0x1e603d88ac80eb) (w 0x203dc2a10001 0x8940004081869e 0x1de03b80008107 0x2042c1230001)) (q (w 0x48400040978236 0x2fe08e8000813f 0x2064c1170001 0xcdc00040d186a6) (w 0x3be19a800081cf 0x207bc3390001 0x272400040fb8432 0x45e5de8000820f))) (q (q (w 0x208dcb4d0001 0x3424000411d898e 0x4865588000823f 0x205ec0bd0001) (w 0x371c00041239aee 0x38e07180008267 0x209cc4d50001 0x326400040d981b2)) (q (w 0x51612280008287 0x206dc0db0001 0x30e4000414783aa 0x39607280008293) (w 0x20a6c50b0001 0x2d5c000414f8e96 0x3ae075800082a3 0x2046c08d0001)))) (q (q (q (w 0x1e9c000408b8116 0x56e4fa800082a7 0x20afc63d0001 0x235c00041638dba) (w 0x3d607a800082cf 0x2080c1010001 0x14c00041698dfa 0x5b6628800080a7)) (q (w 0x2084c1090001 0x4340004173831a 0x5d61688000821b 0x102000c2350001) (w 0x1340014041809a 0x12602680488007 0x26404d8a350ba5 0x34406d404d8176))) (q (q (w 0x26e07088408133 0x115c2fc86f315a9 0x151406dc2c30fde 0x2aa009c01300b2) (w 0x42c09c84ab018a 0x32c2029c05301ce 0x194c02980fd0d82 0x4c28f8377196a)) (q (w 0x4e02c806501fe 0x42c0098099003d 0x49c00f401380b2 0x4e010801280a7) (w 0x1fc446686f11101 0x147c37489af0956 0x20ec264884280b3 0x2ae0a781fe8133))))) (q (q (q (q (w 0x286050814703fd 0x223413e80950015 0x2e00c8125000e 0x3d405880d91a71) (w 0x37204ac06502da 0xe44490857911ce 0x2c623a80c10176 0x2ec058880b01b9)) (q (w 0x147c05184750182 0x1bec65e89c7013a 0x25407e801305f6 0x221443940b181ea) (w 0x3662a3844314ae 0x4146dd80a10015 0x295c065810102ce 0xbec39f805300ee))) (q (q (w 0xdec377805901b2 0x1c09283911242 0x2274760887a8017 0x36342d48a7900ba) (w 0x1bd406286e3121a 0x12ac1c8871f06f6 0x4bc3f54053824a 0x12ac09f80530faa)) (q (w 0x1cfc005803311c2 0x6409280fd05f6 0x25400980f50162 0x12c0dd80bc8017) (w 0x194c49081590ac6 0x295c29c83770722 0x23bc45580fd0216 0x9ec10980a48067)))) (q (q (q (w 0x21d401981251166 0x229c400889701ea 0x2c3f288b11156 0x2e009809501fa) (w 0x141a009cf55121d 0xffa019c5530aa2 0x14e19685cb02aa 0x147a005c0210015)) (q (w 0x16617d86fb013a 0x8400580bf0129 0x1fac03a87ec8017 0x2294264889e80eb) (w 0x26441e4077913a 0x20f43048842812b 0x48404340999082 0x28619d80ee813b))) (q (q (w 0x18c40ac800908e9 0x1b4469400986f6 0x110c0628492814b 0x147c38e8911135e) (w 0x3da058c37b0dde 0x1940a940bd80ca 0x36603281208197 0x1ec06c8115010d)) (q (w 0x2c03280cb017a 0x32e08a80e2817b 0xcb204dc09b1069 0x3663f187f309fe) (w 0x107a00fc01f0215 0x56c09980f118c2 0x19400580cb01ca 0x37604280bc8197)))))) (q (q (q (q (q (w 0x36ea015c02b0119 0xac52b808b0102 0x1bc69c402b817a 0x32c01580eb00df) (w 0x16a427f85a68057 0x3cc41e88431066 0x147c06481ff01b2 0x3f400581090ea6)) (q (w 0xac2a48065017a 0x1bc09e408181ba 0x2f407e81590096 0x2041bd863100ca) (w 0x1b7c06487b280df 0x1fb43f187df0fe6 0xac06e808100de 0x7a037c0bd01fa))) (q (q (w 0x2f4015806f0192 0x59c0458086803f 0x19400f800b022a 0x40c03f400b8042) (w 0x27fc10e401f8946 0x1ecc27f81f88057 0x2a032c7f30fc6 0x284304400b821a)) (q (w 0x2941be88c9119e 0x25403a801300b6 0x80c00582a70106 0x67477540139bbe) (w 0x44c3c5406f862a 0x3c2203ac7f1119a 0x1fe46788d5171a 0x210a009c01302a5)))) (q (q (q (w 0x1040ac407f80fe 0xdec31880ed067a 0x1002040c391131e 0x1c2c2c0846307f2) (w 0x16c429e85c50b4e 0x28f404485cf04e6 0x25f417d87250bc6 0x561bc8733002a)) (q (w 0x226009808302d9 0x9a045c20302d9 0x248403f808b0992 0x1c3c03c408d8722) (w 0x165c1e484eb00ee 0x13c42d483910e3e 0x1d3c46788c9171e 0x234466808b05f6))) (q (q (w 0x4e009800b0112 0x1de1c8898f04b5 0x1e6009854714ad 0x147c04280a31155) (w 0x3f41bd86310d82 0x153c2bd82068113 0x3c2449c806d051a 0x248403f80270a76)) (q (w 0x1ccc02680090722 0x71407e847506f2 0x2c00980790112 0x3c242e1867e8013) (w 0x1e41c889210fda 0x13600580090fd6 0x1c7c56c83c90832 0xe4c3f989f30722))))) (q (q (q (q (w 0x71403c87ed098a 0x1b600580090fd6 0x1b43ef80d70099 0x1fcc4f983910e3e) (w 0x71403c87ed098a 0x2600580090fd6 0x25456c82570ae5 0xba454483790e26)) (q (w 0x12c41e883b146a 0x7b40ac882f1086 0xddc32980090fb2 0x2c009807901fa) (w 0x194c36087b68013 0x2bc005404d86ee 0x1e6041811c80db 0xd8417c82d70029))) (q (q (w 0x56407e807880ff 0x20e65883770ca6 0x5440778f49118d 0xbe400a40899106) (w 0x3f4044828906d6 0x18c43fd858b02ae 0x220c17d874f06f6 0x12cc0a58872802b)) (q (w 0x540aa807f04ca 0x268c2198a2d0f3a 0x1cfc3fd858b0aba 0x1fe02d888305f6) (w 0x147c062801510e9 0x10d4004855d00fe 0x20c005805b1102 0x28f445840159962)))) (q (q (q (w 0x80c21c825f05b6 0x1a1c01d811d157e 0x2c1bc873306ee 0xee05987a3015a) (w 0x225c5c784fb0275 0xec01388b1114e 0x3b417d874f0852 0x30405d83770d0e)) (q (w 0x18c40ac80fd067a 0x147c179800b06f6 0xee1bd86311822 0x1efc03fc19902e5) (w 0x1844278812d0676 0x10d4440879d0b4e 0x3f401d88831eaa 0x18c419e81590166))) (q (q (w 0xee17d874f06f6 0x4b43df819b02e5 0x13c4005805501fa 0x8f44d140558676) (w 0x15423a80bb07fa 0x18443fd887700ae 0x169c17d874f086a 0x16c44188811eaa)) (q (w 0x2c00a80090076 0x25c0b940159962 0x18c460881608077 0x73c035405586f6) (w 0xecc24380450742 0x1ccc05380b11222 0x24c4022c51f06f2 0x1574026815514ba))))))) (q (q (q (q (q (q (w 0x15402b804b0812 0x1ae004800b002a 0x10242ae80ff0089 0x12c026815500ae) (w 0x154035854900da 0x1160058009002a 0x12e452834b1a91 0x1f92026c0ff0029)) (q (w 0x1343f187f101d2 0x1fcc00a89310fc2 0x1eca00ac0450012 0x745278d750076) (w 0x32d200ec7e50272 0x2fdc266403b802a 0x110c1db842f094a 0x3fc41984f706c6))) (q (q (w 0xdec37a8409106e 0x2401d89310a3e 0x20d42c580151086 0x13c403f4045802a) (w 0x7c44918097011e 0x264420809b0676 0x147c1bd897b0fb2 0x13641a818b1262)) (q (w 0x13dc0f9842f00a5 0x20d40268833087a 0x20dc3fb87d90aba 0x147c1bd86310812) (w 0xec02288431262 0x2601080150012 0x22c4451874911b5 0x2ecc2cd845a802b)))) (q (q (q (w 0x5cc17180cf0376 0x5a403e80d10512 0x640038171012e 0x21d4095868e8077) (w 0x35e40ff81771162 0x64062803b008b 0xddc34e837b0c62 0x2409282fb0e9e)) (q (w 0x3aac0ff403b8016 0x50a026c1250d3e 0xdac4a7827105ea 0x544101828900ee) (w 0x16c34780fd0156 0x1ccc1bd8631018a 0x5f4093812506f2 0x21cc4d2815e80a7))) (q (q (w 0x3440928053086a 0x129c1c0826e80a7 0x225c67185e30b5e 0x14c45888751002) (w 0x314058804b009a 0x1bd437786310032 0xde439985c706f6 0xec026c007024a)) (q (w 0x37a01dc00b0012 0x1c022807d01f6 0xdec3188019018a 0x49401d82fb0e9e) (w 0x24026800b0012 0x50443d403b8016 0x314486805b008b 0x2c00481250032))))) (q (q (q (q (w 0x8401d801301fa 0x1362a480a88077 0xcb2029c0ff0075 0x1a7c50681ff0206) (w 0x34408b4055824a 0x2c41c9804d00af 0x14c00380550042 0x228a026c00b0012)) (q (w 0x1ffc44e889700ba 0x23bc270859280ab 0x119c27e8bf71156 0x1c9c38886ed0766) (w 0x2c402580550d02 0x171c1bd86f50dde 0x243400383790e66 0x4940108019018a))) (q (q (w 0x134010801301fa 0x1024004800b00a6 0x139400e40138076 0xbe427888f70a02) (w 0x1841b086610b06 0x1f5417d873f0e9e 0x1fcc01080190fce 0x4943f884ab145e)) (q (w 0x2600480130fca 0x17c0b7803702d5 0x245428d388027 0x2bb200ec009017e) (w 0x80c16485610b3a 0x1a1c0a98c47006a 0x2c1bc871306ee 0x7400489410042)))) (q (q (q (w 0x840058549015e 0x2201ac01d00f2 0x34a01ac035017e 0x844d48b230326) (w 0x2400e8035006f 0xe72004c009017e 0xc1bb401d812e 0x76278801c806b)) (q (w 0x47a01dc4570245 0x104132404b9052 0x1e8c3c987b10f52 0xcba020c96d0166) (w 0x150c600404d8dd6 0xc43d40538012 0x2c00483771306 0x2c1d58b1280ab))) (q (q (w 0xdec25e800480bf 0x1e74440807110ea 0x32d402f88770ff6 0x3842002ccb10042) (w 0x13c01081191262 0x1eca02fc0050aba 0x19b419587e1003a 0x1fcc3f2861f001a)) (q (w 0x13c02f87910fe2 0x7600480050aba 0x25c28f827d0ba9 0x19b441987b90f8e) (w 0x20d44218797087a 0x242ae804f003a 0x1200ec0050042 0xd8c44e405f81fe)))))) (q (q (q (q (q (w 0x13e467804f1156 0xddc02780410005 0x14004800b01fe 0x1062c58021003a) (w 0x2c1bb8003009d 0x9f400e80050012 0x106020805f0042 0x353400180391155)) (q (w 0x2406d851f04fa 0x2c02083770a8a 0x4201cc021003a 0x1ebc3d183630972) (w 0x2cc4b687930f62 0xe402781c50006 0x2c1bc83770e26 0x7400284090012))) (q (q (w 0xd400540038042 0x3343f040058012 0x13417f897d0e26 0x1e443f587f106f2) (w 0xe00e800b0006 0x20cc2fb87c70169 0x15fc1b184f10f72 0xde44d084bd0656)) (q (w 0x1e5c4208843106a 0x8400480030fb2 0x4605681648007 0x200ec00902e9) (w 0x28343428d39032a 0xd617d86fb0003 0x33201cc7510005 0x1063d188b105fe)))) (q (q (q (w 0x52401d80390069 0x2c4a01ac0030012 0x14c4718047001a 0x353428f80030292) (w 0x1344584039806a 0x175201dc7a31156 0x147c0a480230022 0xdc008c003013e)) (q (w 0xcaa011c003013e 0xe401d8023141a 0x2c01a851f1a9a 0x482011c0030292) (w 0x91c3ee403581f6 0x26a40e685d90bc2 0x28342a280271282 0xde05f80090292))) (q (q (w 0x35a454a86851165 0x27c02584570676 0xc0a48001004e 0x2417d874f0df6) (w 0xe600186750003 0x102000c0230001 0x406d804f006e 0x25f400480390a8a)) (q (w 0x8c00183790e26 0xbfc04840018016 0x238c21487a30172 0x343d14023808e) (w 0x3fc50680151246 0x1bec00481490046 0x353428f800305f6 0xf9c008400d8002))))) (q (q (q (q (w 0xcac2788a0d029a 0x147c6a6800d0076 0xc0a4800b0002 0x601080030e36) (w 0x21c14280690285 0x24083828900f6 0x84003827d0032 0x1b1c17882b901a2)) (q (w 0x2fc03340038002 0x600180210002 0xe28f80c500a9 0x22ac006c0c50009) (w 0x30c4394011906a 0x1842fd8246802b 0x7c1954023824a 0x1db43bf877d0ed6))) (q (q (w 0xda47694007800e 0x4840178029010e 0x20a408d816301ce 0x6740048457010a) (w 0x58c04340298002 0x2492017c009010a 0x24a400b806f01a2 0x58c01a802f018e)) (q (w 0x8400480d5010a 0x34e40148001033a 0xa60408f7c802f 0xa601480811155) (w 0x2834023801f10e5 0x16c014800a803f 0x5c00581ff003e 0x32d4658858b00ae)))) (q (q (q (w 0x32d40018021003a 0xe010801d1962 0x31408189a31219 0xa6092869f02ee) (w 0xbe3f5805d0fe1 0x24344ae82af0091 0x229c45588ef0302 0x31402d82410852)) (q (w 0x6409280090016 0x6402281310042 0xe010801d0006 0xc0158429003d) (w 0x3e200ec017141a 0x7fc00e851f0636 0xc6588a0d0056 0x6740fe401d802e))) (q (q (w 0x5200fc0d10002 0x2dc00f80fd03da 0x32c402c80090016 0x27200ac01d002e) (w 0x7b410180fd02ce 0x24a400a8875052e 0x24005801d01a2 0x5c0018cb10002)) (q (w 0x4a40148064802b 0x283478c8a9503fe 0xdec37a8019004e 0x8400a82e91366) (w 0x7600b80030016 0x21c14481b30289 0x674004816301de 0x12fa00fc0011252)))))))) (q (q (q (q (w 0x269425580230086 0x220c1bd86f5024a 0x21d443987fb10ee 0x7c07e868f1102) (w 0x4940138009018a 0x1a741bd86310032 0x2c010801506ee 0x7406880170006)) (q (w 0xc22001cd391962 0x4a00ac0010036 0xc0108015017e 0x4e07f80039a72) (w 0x5dc3ea87e7005d 0x16a4019847e802b 0xd2c25584a9085e 0x26cc28f80270656))) (q (q (w 0x24001805305d2 0x1f943968896802f 0x7fc50680170136 0xdec4bd86310a3e) (w 0x4c00180211262 0x53c07d8086802f 0x24a400dc0c902c6 0x4004801701a2)) (q (w 0x16140638a90803b 0xe8c09080e7013a 0x377c738893502ce 0x2c00080730012) (w 0x7e00e80030042 0x34449480090035 0x1fc400688cc8037 0x7419584ab135e)))) (q (q (q (w 0x36010801f0a3e 0x4601080110fc9 0x147c0088a0d0019 0x6c009801d003e) (w 0x3ec236400d8002 0x16e403d80870506 0xcec4948063020e 0x240298027026e)) (q (w 0x46000819d0006 0x60421c85390df1 0x27fc06283290062 0x1f94455889711de) (w 0x640928009002a 0x2c5068f190042 0x3c640ff8a0d0022 0x400d8013001a))) (q (w 0x3649880028013 0xb2421b891f04b9 0xddc003868704ee 0x2c0098a0d0012) (w 0x43a003c021002e 0x5c003851f004a 0x24010800b0026 0xf))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,152),(1,206),(2,463901000336662550),(3,10604478496),(4,1294481),(5,46),(6,1892567),(7,1612398076126617638),(9,219),(12,12214255649),(16,183),(17,20771641870650747497887740297209987105),(19,1917034),(22,8043492064049836564513),(30,86871083286561),(31,981902376175411232),(41,15772475599),(48,2535600813381726960712028753510433),(58,8486213921820408995887),(59,26391433527310),(73,981863890114248736),(136,79171280052271),(146,704545),(154,2920976504509468409152138410991632),(159,25233760344),(167,11409793178),(172,1288047087694594062),(174,1288046537603203086),(233,8523328116583991533599),(356,1035927979517403175),(372,416),(381,413),(443,432),(444,420),(445,428),(625,1360112928807968785),(648,86871083253793),(655,1753174),(692,11437373169657520111647),(792,3514655),(835,3547439),(846,3547447),(877,8485934649710345445393),(891,8486213921818798383151),(905,3449191),(1115,86871888756769),(1146,3449209),(1164,126453501706337),(1165,86871083065374),(1340,199018853261347),(1348,3416427),(1425,13892845727),(1436,127558852591655),(1571,12214992950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2573322 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x53a006c00d007d 0x80c0ac801181fa 0xdec02880770c62 0x343f2877f0222) (w 0x4c00380090016 0x127c0078074800f 0x1405680c50a3e 0x128c62389190592)) (q (w 0x1c4c009891b0126 0x1c005802106f2 0x1b6c3bf40058012 0x1c00287e5106a) (w 0x1600480210016 0x246c2b481d31671 0x1842bb802d0046 0x12ac2d4813f14f2))) (q (q (w 0x144401e8019024a 0xba454483770d3a 0x5741018010800f 0x1dfc062805109c6) (w 0x18c434380070fca 0xbec1bd83770e7e 0xc0058053004e 0x2445b8019024a)) (q (w 0x1e00980050042 0x5f409f81351231 0x23d4092891b0956 0x144400386f706f2) (w 0x240028019007a 0x2c8a002c0210016 0x400180050326 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h56 h59 h61 h67 h69 h95 h96 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3999 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,(R u98 Z1937 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z385,(R Z4112 u124 124),Z385,Z385⟩,(R u96 Z1216 96),(R u98 Z2161 98),Z3539⟩,⟨Z621,Z1410,Z2341,Z3761⟩,⟨Z790,(R u34 Z1723 34),(R u56 Z2664 56),Z3910⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4028,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1064,(R u40 Z2013 40),Z3321⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1268,(R (R Z2222 u111 111) u123 123),Z3585⟩,⟨Z660,Z1464,(R u63 Z2392 63),Z3809⟩,⟨(R u18 (R u1 Z836 1) 18),Z1769,(R (R Z2750 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u69 Z281 69),(R Z4048 u124 124),(R u69 Z281 69),(R u69 Z281 69)⟩,(R u82 Z1113 82),Z2074,Z3385⟩,⟨⟨Z529,(R Z4149 u124 124),Z529,Z529⟩,(R u82 Z1322 82),Z2253,Z3635⟩,⟨Z718,Z1508,Z2513,Z3859⟩,⟨Z926,(R u98 Z1829 98),(R u56 (R u40 Z2875 40) 56),Z3950⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4083,(R u69 Z329 69),(R u69 Z329 69)⟩,Z1156,(R u34 Z2119 34),Z3495⟩,⟨Z594,(R Z1366 u59 59),Z2307,Z3703⟩,⟨Z752,(R u63 Z1571 63),(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨(R u18 Z971 18),(R u69 Z1887 69),Z2965,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4011,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1032,Z1958,Z3194⟩,⟨⟨(R Z402 u104 104),Z4116,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1235,Z2174,Z3551⟩,⟨Z630,(R u96 Z1421 96),Z2349,Z3765⟩,⟨(R Z803 u32 32),(R u98 Z1737 98),(R (R Z2699 u120 120) u124 124),Z3915⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4033 u126 126),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1076,(R u56 (R u40 Z2019 40) 56),Z3327⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z4134 u112 112),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R (R Z1286 u73 73) u81 81),Z2228,Z3591⟩,⟨Z674,(R Z1473 u61 61),(R u63 Z2399 63),Z3828⟩,⟨(R u18 Z894 18),Z1789,(R u56 Z2755 56),Z3934⟩⟩,⟨⟨⟨Z293,Z4054,Z293,Z293⟩,(R u82 Z1120 82),Z2083,Z3460⟩,⟨⟨Z545,Z4153,Z545,Z545⟩,(R u82 Z1331 82),(R (R Z2272 u112 112) u124 124),Z3642⟩,⟨Z722,Z1520,(R (R Z2539 u81 81) u97 97),Z3863⟩,⟨Z937,Z1852,Z2920,Z3954⟩⟩,⟨⟨⟨Z336,Z4093,Z336,Z336⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3505⟩,⟨Z605,Z1375,(R (R Z2325 u111 111) u125 125),Z3718⟩,⟨(R (R Z773 u95 95) u111 111),(R u128 (R u96 Z1647 96) 128),Z2623,Z3895⟩,⟨(R u18 Z985 18),(R u69 Z1894 69),Z2977,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4018,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1048 u5 5),(R Z1984 u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4121,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1247,(R Z2196 u59 59),Z3566⟩,⟨(R u69 Z646 69),Z1428,Z2364,Z3786⟩,⟨Z808,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2710,Z3919⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4039,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u18 Z1087 18),(R u56 (R u40 Z2027 40) 56),Z3337⟩,⟨⟨Z517,(R (R Z4139 u112 112) u124 124),Z517,Z517⟩,(R u18 Z1293 18),Z2233,Z3598⟩,⟨Z695,Z1490,Z2448,Z3835⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1800 34) 40),(R u56 Z2768 56),(R Z3939 u126 126)⟩⟩,⟨⟨⟨Z308,Z4058,Z308,Z308⟩,Z1130,Z2091,Z3465⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4159,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1341,Z2281,Z3663⟩,⟨Z726,(R u96 Z1528 96),(R u34 (R u18 Z2560 18) 34),Z3874⟩,⟨Z950,Z1866,(R (R Z2935 u59 59) u61 61),(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z346,Z4103,Z346,Z346⟩,Z1182,(R u98 Z2145 98),Z3521⟩,⟨Z612,(R (R Z1392 u95 95) u123 123),Z2329,Z3733⟩,⟨Z777,(R u128 (R u96 Z1652 96) 128),(R (R Z2642 u119 119) u123 123),Z3900⟩,⟨(R u82 Z999 82),(R u40 (R u34 Z1906 34) 40),Z2991,(R Z3979 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4024,Z185,Z185⟩,(R u69 Z1057 69),(R (R Z2007 u104 104) u119 119),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4125,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1259,Z2211,Z3577⟩,⟨(R u69 Z653 69),Z1447,(R (R Z2381 u112 112) u126 126),Z3801⟩,⟨(R u96 Z815 96),Z1763,(R (R Z2726 u55 55) u61 61),Z3924⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4043,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u82 Z1103 82),Z2064,Z3376⟩,⟨⟨Z522,Z4143,Z522,Z522⟩,(R u18 Z1306 18),Z2240,Z3613⟩,⟨Z711,(R (R Z1499 u95 95) u125 125),Z2488,Z3842⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u40 (R u34 Z1811 34) 40),(R (R Z2801 u120 120) u126 126),Z3944⟩⟩,⟨⟨⟨Z318,(R Z4063 u124 124),Z318,Z318⟩,(R Z1151 u55 55),(R (R Z2112 u73 73) u97 97),Z3488⟩,⟨⟨Z572,(R Z4166 u126 126),Z572,Z572⟩,Z1349,(R Z2297 u61 61),Z3683⟩,⟨Z748,(R Z1551 u126 126),(R u98 (R u82 Z2586 82) 98),Z3879⟩,⟨(R (R Z966 u67 67) u81 81),Z1880,(R (R Z2959 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨(R u40 Z362 40),Z4107,(R u40 Z362 40),(R u40 Z362 40)⟩,(R Z1203 u32 32),(R u98 Z2154 98),Z3528⟩,⟨Z616,Z1398,Z2333,Z3756⟩,⟨Z782,(R u34 (R u1 Z1668 1) 34),(R u56 Z2652 56),Z3906⟩,⟨(R u82 Z1009 82),(R u40 (R u34 Z1916 34) 40),(R (R Z3017 u124 124) u126 126),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4002,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1023,(R u98 Z1948 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z391,(R Z4113 u126 126),Z391,Z391⟩,(R u96 Z1222 96),(R u98 Z2163 98),Z3540⟩,⟨Z622,Z1414,Z2343,Z3762⟩,⟨Z792,(R u34 (R Z1729 u2 2) 34),(R u56 Z2665 56),Z3911⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4029,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u69 Z1065 69),(R u56 (R u40 Z2014 40) 56),Z3323⟩,⟨⟨Z459,(R Z4131 u124 124),Z459,Z459⟩,Z1274,Z2223,Z3586⟩,⟨(R u69 Z664 69),(R Z1469 u61 61),(R u63 Z2394 63),Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,(R Z2751 u125 125),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u69 Z282 69),(R Z4049 u126 126),(R u69 Z282 69),(R u69 Z282 69)⟩,(R u82 Z1114 82),Z2076,Z3437⟩,⟨⟨Z530,(R Z4150 u124 124),Z530,Z530⟩,(R u82 Z1323 82),Z2258,Z3637⟩,⟨Z719,Z1509,Z2525,Z3860⟩,⟨Z934,(R u98 Z1839 98),(R u56 (R u40 Z2878 40) 56),Z3951⟩⟩,⟨⟨⟨(R u69 Z330 69),(R Z4085 u112 112),(R u69 Z330 69),(R u69 Z330 69)⟩,Z1158,(R u34 Z2122 34),Z3496⟩,⟨Z595,(R Z1367 u59 59),Z2309,Z3704⟩,⟨Z755,(R u63 Z1572 63),(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨(R u18 Z972 18),(R u69 Z1888 69),Z2966,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4013 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,(R u40 Z1962 40),Z3195⟩,⟨⟨(R Z403 u104 104),Z4117,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1236,(R Z2191 u59 59),Z3553⟩,⟨Z631,Z1423,Z2351,Z3773⟩,⟨Z804,(R u98 Z1739 98),Z2700,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4034,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u18 Z1077 18),(R u40 Z2020 40),Z3328⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4135 u112 112),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R Z1287 u73 73) u81 81),Z2229,Z3594⟩,⟨Z675,Z1478,(R u63 Z2401 63),Z3829⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1794 u67 67) u97 97),(R u56 Z2757 56),Z3935⟩⟩,⟨⟨⟨Z300,Z4055,Z300,Z300⟩,(R u82 Z1121 82),Z2086,Z3462⟩,⟨⟨Z548,Z4155,Z548,Z548⟩,(R u82 Z1332 82),(R (R Z2274 u112 112) u124 124),Z3644⟩,⟨Z723,(R Z1521 u32 32),Z2541,Z3866⟩,⟨Z940,Z1854,Z2922,Z3955⟩⟩,⟨⟨⟨(R u69 Z340 69),Z4097,(R u69 Z340 69),(R u69 Z340 69)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),Z3506⟩,⟨Z606,Z1381,(R (R Z2326 u111 111) u125 125),Z3719⟩,⟨(R (R Z774 u95 95) u111 111),(R u128 (R u96 Z1648 96) 128),Z2630,Z3896⟩,⟨Z995,(R u69 Z1898 69),Z2978,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1051,Z1997,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4122 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1248,Z2198,Z3572⟩,⟨Z647,(R u96 Z1432 96),(R (R Z2376 u112 112) u126 126),Z3787⟩,⟨(R u96 Z809 96),Z1746,(R (R Z2721 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4040,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u18 Z1089 18),(R u56 (R u40 Z2028 40) 56),Z3339⟩,⟨⟨Z518,(R (R Z4140 u112 112) u126 126),Z518,Z518⟩,(R u18 Z1297 18),Z2235,Z3601⟩,⟨Z702,(R (R Z1495 u95 95) u125 125),(R u40 Z2450 40),Z3837⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),Z2773,Z3940⟩⟩,⟨⟨⟨Z309,Z4059,Z309,Z309⟩,Z1132,Z2093,Z3467⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z4160 u124 124),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1342,Z2283,Z3665⟩,⟨Z729,(R u96 Z1529 96),(R u34 (R u18 Z2561 18) 34),Z3875⟩,⟨Z952,(R Z1874 u5 5),(R (R Z2938 u59 59) u61 61),(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4104,(R Z351 u67 67),(R Z351 u67 67)⟩,(R u56 Z1186 56),(R u98 Z2148 98),Z3524⟩,⟨Z613,(R (R Z1393 u95 95) u123 123),Z2330,Z3735⟩,⟨Z778,(R u96 (R Z1653 u95 95) 96),(R (R Z2645 u119 119) u123 123),Z3901⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),Z3001,(R Z3980 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z4025 u112 112),Z186,Z186⟩,Z1058,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3317⟩,⟨⟨(R u1 Z421 1),Z4126,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1260,(R (R Z2217 u111 111) u123 123),Z3578⟩,⟨Z654,Z1452,(R u63 Z2385 63),Z3803⟩,⟨(R u96 Z817 96),Z1764,Z2745,Z3926⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4044,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u82 Z1107 82),Z2065,Z3378⟩,⟨⟨Z524,Z4144,Z524,Z524⟩,Z1311,Z2241,Z3620⟩,⟨Z714,Z1500,Z2499,Z3848⟩,⟨Z917,(R u40 (R u34 Z1812 34) 40),(R (R Z2805 u120 120) u126 126),Z3945⟩⟩,⟨⟨⟨Z320,(R Z4064 u126 126),Z320,Z320⟩,(R Z1153 u55 55),(R (R Z2114 u73 73) u97 97),Z3489⟩,⟨⟨Z588,(R (R Z4167 u124 124) u126 126),Z588,Z588⟩,Z1355,(R Z2299 u61 61),Z3684⟩,⟨Z749,(R u63 Z1566 63),(R u98 (R u82 Z2587 82) 98),Z3880⟩,⟨(R (R Z967 u67 67) u81 81),Z1881,(R (R Z2960 u123 123) u125 125),Z3965⟩⟩,⟨⟨⟨(R u40 Z373 40),Z4108,(R u40 Z373 40),(R u40 Z373 40)⟩,(R u96 Z1210 96),(R u98 Z2157 98),Z3531⟩,⟨Z617,Z1402,Z2335,Z3758⟩,⟨Z784,(R u34 (R u1 Z1669 1) 34),(R u56 Z2654 56),Z3907⟩,⟨(R u82 Z1010 82),(R u40 (R u34 Z1917 34) 40),Z3086,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4005,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1025,(R u98 Z1949 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z400,Z4114,Z400,Z400⟩,(R u96 Z1225 96),Z2170,Z3542⟩,⟨Z624,(R Z1415 u32 32),Z2345,Z3763⟩,⟨Z795,(R u98 Z1735 98),(R (R Z2694 u120 120) u124 124),Z3912⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4031,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u69 Z1069 69),(R u40 Z2016 40),Z3324⟩,⟨⟨Z497,(R Z4132 u126 126),Z497,Z497⟩,(R (R Z1282 u73 73) u81 81),Z2224,Z3587⟩,⟨(R Z667 u73 73),(R Z1470 u61 61),(R u63 Z2396 63),Z3826⟩,⟨(R u18 (R u1 Z840 1) 18),Z1778,(R (R Z2752 u119 119) u125 125),Z3932⟩⟩,⟨⟨⟨Z287,Z4051,Z287,Z287⟩,(R u82 Z1115 82),Z2077,Z3439⟩,⟨⟨Z531,(R Z4151 u126 126),Z531,Z531⟩,(R u82 Z1325 82),(R (R Z2270 u112 112) u124 124),Z3639⟩,⟨Z720,Z1510,(R (R Z2537 u81 81) u97 97),Z3861⟩,⟨Z935,(R u98 Z1840 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z334,Z4088,Z334,Z334⟩,Z1161,(R u34 Z2125 34),Z3498⟩,⟨Z599,Z1369,(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨(R Z771 u95 95),(R u63 Z1573 63),(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨(R u18 Z981 18),Z1892,Z2969,(R Z3972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4015 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1044 u5 5),(R u40 Z1965 40),Z3196⟩,⟨⟨(R Z404 u104 104),Z4118,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1239,(R Z2193 u59 59),Z3559⟩,⟨Z634,(R u96 Z1425 96),Z2354,Z3774⟩,⟨Z805,(R u98 Z1740 98),Z2706,(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4036,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u18 Z1081 18),(R u56 (R u40 Z2021 40) 56),Z3333⟩,⟨⟨Z512,(R Z4136 u112 112),Z512,Z512⟩,Z1288,Z2230,Z3595⟩,⟨Z681,Z1479,(R u63 Z2402 63),Z3830⟩,⟨(R u82 Z906 82),(R (R Z1795 u67 67) u97 97),Z2762,Z3937⟩⟩,⟨⟨⟨Z305,(R Z4056 u112 112),Z305,Z305⟩,Z1126,Z2088,Z3463⟩,⟨⟨Z557,(R Z4156 u124 124),Z557,Z557⟩,(R u82 Z1334 82),(R (R Z2275 u112 112) u124 124),Z3651⟩,⟨Z724,(R Z1526 u32 32),(R u34 (R u18 Z2551 18) 34),Z3868⟩,⟨Z941,Z1855,(R (R Z2933 u59 59) u61 61),Z3956⟩⟩,⟨⟨⟨(R u69 Z341 69),(R Z4099 u124 124),(R u69 Z341 69),(R u69 Z341 69)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2135 34),Z3510⟩,⟨Z607,(R (R Z1389 u95 95) u123 123),(R Z2327 u125 125),Z3721⟩,⟨(R (R Z775 u95 95) u111 111),(R u128 (R u96 Z1650 96) 128),Z2636,Z3897⟩,⟨(R u82 Z997 82),(R Z1899 u97 97),Z2989,Z3976⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),Z4022,(R Z163 u2 2),(R Z163 u2 2)⟩,(R u69 Z1052 69),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z4123 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1254,Z2200,Z3574⟩,⟨Z648,(R u96 Z1437 96),(R (R Z2378 u112 112) u126 126),Z3789⟩,⟨(R u96 Z811 96),Z1751,(R (R Z2722 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R Z4041 u112 112),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u18 Z1094 18),(R u56 (R u40 Z2030 40) 56),Z3341⟩,⟨⟨Z519,Z4141,Z519,Z519⟩,(R u18 Z1299 18),Z2236,Z3602⟩,⟨Z703,(R (R Z1496 u95 95) u125 125),(R u40 Z2453 40),Z3839⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),Z2789,Z3941⟩⟩,⟨⟨⟨Z310,Z4060,Z310,Z310⟩,Z1140,Z2096,Z3471⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z4161 u126 126),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1343,Z2287,Z3670⟩,⟨Z735,(R u96 Z1538 96),(R u98 (R u82 Z2577 82) 98),Z3876⟩,⟨Z961,(R Z1875 u5 5),Z2948,Z3961⟩⟩,⟨⟨⟨Z353,(R Z4105 u112 112),Z353,Z353⟩,(R u56 Z1189 56),(R u98 Z2151 98),Z3525⟩,⟨Z614,Z1394,Z2331,Z3739⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123),Z3902⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),(R (R Z3012 u124 124) u126 126),Z3981⟩⟩⟩,⟨⟨⟨⟨Z187,Z4026,Z187,Z187⟩,(R u69 Z1059 69),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3318⟩,⟨⟨(R u1 Z423 1),Z4127,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1262,(R (R Z2219 u111 111) u123 123),Z3579⟩,⟨(R u69 Z658 69),Z1453,(R u63 Z2388 63),Z3805⟩,⟨(R u96 Z820 96),Z1766,(R (R Z2747 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4045,(R u69 Z276 69),(R u69 Z276 69)⟩,(R u82 Z1108 82),Z2067,Z3380⟩,⟨⟨Z525,Z4147,Z525,Z525⟩,(R u82 Z1316 82),Z2242,Z3632⟩,⟨Z715,Z1506,Z2511,Z3854⟩,⟨Z922,(R u98 Z1827 98),(R u56 (R u40 Z2871 40) 56),Z3947⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4079,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1154 u55 55),(R (R Z2115 u73 73) u97 97),Z3491⟩,⟨Z590,(R Z1363 u59 59),(R Z2300 u61 61),Z3686⟩,⟨Z750,(R u63 Z1568 63),Z2594,Z3881⟩,⟨(R (R Z969 u67 67) u81 81),(R u69 Z1882 69),(R (R Z2961 u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨Z380,Z4109,Z380,Z380⟩,Z1211,(R u98 Z2158 98),Z3536⟩,⟨Z618,Z1403,Z2337,Z3759⟩,⟨Z786,(R u34 Z1719 34),Z2655,Z3908⟩,⟨(R u82 Z1011 82),(R u40 (R u34 Z1918 34) 40),Z3087,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4007,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1027,(R u98 Z1950 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z401 u104 104),(R Z4115 u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,(R Z1231 u120 120),Z2172,Z3543⟩,⟨Z628,(R Z1420 u32 32),Z2348,Z3764⟩,⟨(R Z798 u32 32),(R u98 Z1736 98),(R Z2697 u124 124),Z3913⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z4032 u124 124),(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R Z1071 u81 81),(R u56 (R u40 Z2017 40) 56),Z3325⟩,⟨⟨Z498,(R Z4133 u112 112),Z498,Z498⟩,(R (R Z1285 u73 73) u81 81),Z2226,Z3589⟩,⟨Z671,(R Z1471 u61 61),(R u63 Z2398 63),Z3827⟩,⟨(R u18 Z891 18),Z1780,Z2753,Z3933⟩⟩,⟨⟨⟨Z288,Z4053,Z288,Z288⟩,(R u82 Z1119 82),Z2080,Z3456⟩,⟨⟨Z544,(R Z4152 u126 126),Z544,Z544⟩,(R u82 Z1329 82),(R Z2271 u112 112),Z3641⟩,⟨Z721,Z1519,(R (R Z2538 u81 81) u97 97),Z3862⟩,⟨Z936,(R u98 Z1841 98),Z2912,Z3953⟩⟩,⟨⟨⟨Z335,Z4091,Z335,Z335⟩,(R Z1176 u95 95),(R u34 Z2128 34),Z3500⟩,⟨Z600,Z1370,(R Z2324 u111 111),Z3716⟩,⟨(R Z772 u111 111),(R u128 (R u96 Z1645 96) 128),(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨(R u18 Z983 18),(R u69 Z1893 69),Z2972,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4017,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1046 u5 5),Z1971,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z405 u104 104),Z4119,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1242,(R Z2195 u59 59),Z3560⟩,⟨Z637,(R u96 Z1426 96),Z2362,Z3784⟩,⟨(R u96 Z806 96),(R u98 Z1742 98),Z2707,Z3918⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4038,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u18 Z1083 18),(R u56 (R u40 Z2025 40) 56),Z3335⟩,⟨⟨Z513,(R Z4138 u112 112),Z513,Z513⟩,(R u18 Z1290 18),Z2231,Z3596⟩,⟨Z694,Z1481,(R u40 Z2446 40),Z3833⟩,⟨(R u82 Z907 82),(R (R Z1796 u67 67) u97 97),(R u56 Z2767 56),(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z306,Z4057,Z306,Z306⟩,Z1129,Z2089,Z3464⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z4157 u126 126),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1337,Z2276,Z3661⟩,⟨Z725,(R u96 Z1527 96),(R u34 (R u18 Z2557 18) 34),Z3873⟩,⟨Z948,Z1860,(R (R Z2934 u59 59) u61 61),Z3958⟩⟩,⟨⟨⟨(R u69 Z342 69),(R Z4101 u126 126),(R u69 Z342 69),(R u69 Z342 69)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2137 34),Z3517⟩,⟨Z611,(R (R Z1390 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3722⟩,⟨(R (R Z776 u95 95) u111 111),(R u128 (R u96 Z1651 96) 128),(R (R Z2641 u119 119) u123 123),Z3898⟩,⟨(R u82 Z998 82),Z1905,Z2990,Z3978⟩⟩⟩,⟨⟨⟨⟨Z184,Z4023,Z184,Z184⟩,Z1053,(R (R Z2006 u104 104) u111 111),(R u63 Z3246 63)⟩,⟨⟨(R u1 Z417 1),(R Z4124 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1256,Z2205,Z3575⟩,⟨(R u69 Z652 69),(R Z1444 u124 124),(R (R Z2379 u112 112) u126 126),Z3792⟩,⟨Z814,Z1754,(R (R Z2724 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4042,(R u69 Z244 69),(R u69 Z244 69)⟩,Z1100,(R u56 (R u40 Z2031 40) 56),Z3352⟩,⟨⟨Z521,Z4142,Z521,Z521⟩,(R u18 Z1303 18),Z2239,Z3603⟩,⟨Z705,(R (R Z1497 u95 95) u125 125),(R Z2458 u64 64),Z3840⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1810 34) 40),(R (R Z2800 u120 120) u126 126),Z3943⟩⟩,⟨⟨⟨Z317,Z4062,Z317,Z317⟩,Z1141,Z2102,Z3472⟩,⟨⟨Z565,(R Z4165 u124 124),Z565,Z565⟩,Z1344,Z2294,Z3682⟩,⟨Z747,(R u96 Z1540 96),(R u98 (R u82 Z2583 82) 98),Z3878⟩,⟨(R (R Z964 u67 67) u81 81),(R Z1877 u5 5),Z2958,Z3963⟩⟩,⟨⟨⟨(R u40 Z357 40),Z4106,(R u40 Z357 40),(R u40 Z357 40)⟩,(R u56 Z1192 56),(R u98 Z2152 98),Z3527⟩,⟨Z615,Z1397,Z2332,Z3745⟩,⟨Z781,(R u34 (R u1 Z1666 1) 34),Z2647,Z3904⟩,⟨(R u82 Z1008 82),(R u34 Z1912 34),(R (R Z3013 u124 124) u126 126),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4027,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u69 Z1063 69),(R (R Z2010 u111 111) u119 119),Z3319⟩,⟨⟨(R u1 Z424 1),Z4128,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1265,(R (R Z2221 u111 111) u123 123),Z3582⟩,⟨(R u69 Z659 69),Z1455,(R u63 Z2390 63),Z3806⟩,⟨(R u18 (R u1 Z833 1) 18),Z1768,(R (R Z2748 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4047,(R u69 Z277 69),(R u69 Z277 69)⟩,(R u82 Z1109 82),Z2070,Z3384⟩,⟨⟨Z528,Z4148,Z528,Z528⟩,(R u82 Z1319 82),Z2243,Z3633⟩,⟨Z716,Z1507,Z2512,Z3858⟩,⟨Z924,(R u98 Z1828 98),(R u56 Z2872 56),Z3949⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4081,(R u69 Z328 69),(R u69 Z328 69)⟩,(R Z1155 u55 55),Z2117,Z3493⟩,⟨Z593,(R Z1364 u59 59),(R Z2302 u61 61),Z3697⟩,⟨Z751,(R u63 Z1569 63),Z2597,Z3882⟩,⟨Z970,Z1886,(R (R Z2964 u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨Z382,Z4111,Z382,Z382⟩,(R u96 Z1213 96),(R u98 Z2160 98),Z3538⟩,⟨Z619,Z1404,Z2339,Z3760⟩,⟨Z788,(R u34 Z1720 34),Z2656,(R Z3909 u112 112)⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),Z3091,Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
