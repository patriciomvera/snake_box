import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2574920 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3490139) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1417379) (lf 1876080) (lf 1417379) (lf 1417379)) (lf 14430036103) (lf 7047274595)) (node (node (lf 17043571204103) (lf 126453501706256) (lf 17043571204103) (lf 17043571204103)) (lf 3288719403) (lf 122059348295822) (lf 7584161873)) (node (node (lf 87421443301523) (lf 12215148598) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674501828630) (lf 119311441748119) (lf 68727329366077)) (node (node (lf 120409073901723) (lf 128655343566906) (lf 120409073901723) (lf 120409073901723)) (lf 35738221977629) (lf 53332555817037) (lf 3490079))) (node (node (node (lf 1543626759) (lf 3309929) (lf 1543626759) (lf 1543626759)) (node (lf 819747502366670982) (lf 16912449648) (lf 819747502366670982) (lf 819747502366670982)) (lf 15638012103) (lf 66528037642343)) (node (node (lf 10035389090457605734408) (lf 119856968712216) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 35737416572945) (lf 50033618231379) (lf 134156727894226)) (node (node (lf 6715326495144419672198) (lf 15704809578) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558553) (lf 66526426882121) (lf 1153060609204125884)) (node (node (lf 8117414155484147122316) (lf 136352327729216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100906021021) (lf 139103053766861) (lf 3309875))) (node (node (node (lf 9740205152083657170950) (lf 3252619) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637815465) (lf 15772246155) (lf 130307900334283)) (node (node (lf 10403094675) (lf 13087506460) (lf 10403094675) (lf 10403094675)) (lf 133602945179827) (lf 133605092909203) (lf 139104664576213)) (node (node (lf 14563877001) (lf 15033172014) (lf 14563877001) (lf 14563877001)) (lf 101717107875993) (lf 136904298930389) (lf 3260675)) (node (node (lf 12953313433) (lf 16643981379) (lf 12953313433) (lf 12953313433)) (lf 141300197728441) (lf 1827035) (lf 3473729))) (node (node (node (lf 11476770955) (lf 83572547584016) (lf 11476770955) (lf 11476770955)) (lf 3288703019) (lf 15906480331) (lf 130307900154029)) (node (node (lf 117108525703317) (lf 102265185058846) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 14832804051) (lf 141303956283625)) (node (node (lf 50031738707987) (lf 12214640694) (lf 50031738707987) (lf 50031738707987)) (lf 1414163272302936090) (lf 122610379350171) (lf 3178773)) (node (node (lf 1008893188419813520) (lf 14630649946) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 1646787) (lf 9445746397716005191888) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 1876137) (lf 16644874360) (lf 1876137) (lf 1876137)) (lf 1646665) (lf 6912794663)) (node (node (lf 9961448974183116652550) (lf 136349106503696) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 3154468903) (lf 62128917192777) (lf 62129454063665)) (node (node (lf 100615985504407) (lf 12886237248) (lf 100615985504407) (lf 100615985504407)) (lf 101717107957911) (lf 118211661586583) (lf 1711436585662906428)) (node (node (lf 8043492070650799079562) (lf 138550948364346) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 68723839311901) (lf 68725987057749) (lf 3227941))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (lf 3825541159) (lf 15638012041) (lf 136904835915977)) (node (node (lf 14026940553) (lf 128653061865496) (lf 14026940553) (lf 14026940553)) (lf 106114751733905) (lf 50033618214931) (lf 2007157)) (node (node (lf 7896026205551489900678) (lf 16241680498) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953542169) (lf 53332287332377) (lf 2097374)) (node (node (lf 157232243326990) (lf 14630469699) (lf 157232243326990) (lf 157232243326990)) (lf 139101174472877) (lf 123709890863261) (lf 3424567))) (node (node (node (lf 900812294115631238) (lf 3449251) (lf 900812294115631238) (lf 900812294115631238)) (lf 8560118009301034123400) (lf 5436448843) (lf 129758144512202)) (node (node (lf 12013723795) (lf 10469810204) (lf 12013723795) (lf 12013723795)) (lf 102816619585683) (lf 8929206032956583854226) (lf 136905641074869)) (node (node (lf 17044376608787) (lf 15704342574) (lf 17044376608787) (lf 17044376608787)) (lf 136901614280857) (lf 136903761928345) (lf 3350935)) (node (node (lf 15101075615) (lf 119861129461846) (lf 15101075615) (lf 15101075615)) (lf 1153027620096901296) (lf 1826975) (lf 3178821))) (node (node (node (lf 13624270987) (lf 10939924496) (lf 13624270987) (lf 13624270987)) (lf 4094009357) (lf 14027432077) (lf 1067481769849749676)) (node (node (lf 17044108140563) (lf 119857371365406) (lf 17044108140563) (lf 17044108140563)) (lf 7852171285) (lf 16443449557) (lf 136905641107641)) (node (node (lf 87421711769739) (lf 12214730806) (lf 87421711769739) (lf 87421711769739)) (lf 102816351084699) (lf 122610245066955) (lf 3424537)) (node (node (lf 1008911880117485712) (lf 15033213024) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 1745097) (lf 8634112179769926238370) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 15435956326) (lf 1368103) (lf 1368103)) (lf 4899528713) (lf 127008828350631)) (node (node (lf 10671480971) (lf 10200834072) (lf 10671480971) (lf 10671480971)) (lf 1450033) (lf 15101206733) (lf 1666395641519816786)) (node (node (lf 118209782161559) (lf 14362632278) (lf 118209782161559) (lf 118209782161559)) (lf 101167352135830) (lf 999917328870719638) (lf 141304224719037)) (node (node (lf 51131384569883) (lf 119859653066816) (lf 51131384569883) (lf 51131384569883)) (lf 106115557187765) (lf 68725718491165) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (lf 3825541129) (lf 14698520779) (lf 1049465172316979368)) (node (node (lf 1543675923) (lf 86871887822876) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 120410953392339) (lf 68727597867093)) (node (node (lf 10330573028832560988168) (lf 16912769148) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 66524816023577) (lf 136903762043093) (lf 17249018081)) (node (node (lf 10671546511) (lf 1597541) (lf 10671546511) (lf 10671546511)) (lf 7084401006900703232156) (lf 9298167940976811344028) (lf 3391803))) (node (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (lf 58827831894059) (lf 6241787981) (lf 129207784521898)) (node (node (lf 14161436819) (lf 10469900316) (lf 14161436819) (lf 14161436819)) (lf 6863008549520194945170) (lf 6241820755) (lf 9298276040562678857908)) (node (node (lf 50029725442067) (lf 16912449582) (lf 50029725442067) (lf 50029725442067)) (lf 7084382990303170461848) (lf 51133398278171) (lf 3547567)) (node (node (lf 12953297041) (lf 14362214486) (lf 12953297041) (lf 12953297041)) (lf 680003) (lf 193520556802136) (lf 3293509))) (node (node (node (lf 7453250302387237781643) (lf 105562780467216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992683) (lf 14027415751) (lf 925743)) (node (node (lf 47832447000599) (lf 128653464518686) (lf 47832447000599) (lf 47832447000599)) (lf 16443154611) (lf 1761367) (lf 136904835801273)) (node (node (lf 120407060603027) (lf 105565599039546) (lf 120407060603027) (lf 120407060603027)) (lf 103366643761306) (lf 999920078253867210) (lf 3326235)) (node (node (lf 811043) (lf 15033303136) (lf 811043) (lf 811043)) (lf 1026937276964864194) (lf 860261) (lf 3359063)))) (node (node (node (node (lf 1006706695) (lf 3309923) (lf 1006706695) (lf 1006706695)) (node (lf 100616656707719) (lf 136355146301546) (lf 100616656707719) (lf 100616656707719)) (lf 5973286921) (lf 1044962122311188646)) (node (node (lf 44533509398543) (lf 102264782405656) (lf 44533509398543) (lf 44533509398543)) (lf 62126769446959) (lf 15101206673) (lf 134706483716307)) (node (node (lf 100615985488007) (lf 15033720928) (lf 100615985488007) (lf 100615985488007)) (lf 1515577) (lf 48934106603545) (lf 139104664395965)) (node (node (lf 12684861595) (lf 126456722931776) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 139103322218715) (lf 3457327))) (node (node (node (lf 13356032135) (lf 3539315) (lf 13356032135) (lf 13356032135)) (lf 12416524455) (lf 120410282221707) (lf 7315742795)) (node (node (lf 5570224147) (lf 100066027552796) (lf 5570224147) (lf 5570224147)) (lf 92487031301390908245950482) (lf 120410819158163) (lf 112434676557187076642734132)) (node (node (lf 14563877015) (lf 548910) (lf 14563877015) (lf 14563877015)) (lf 136901614297269) (lf 123709622509721) (lf 3162371)) (node (node (lf 10671595665) (lf 917571) (lf 10671595665) (lf 10671595665)) (lf 1441187618913452080) (lf 15101321431) (lf 3350935))) (node (node (node (lf 5033385995) (lf 3441021) (lf 5033385995) (lf 5033385995)) (lf 129205167022219) (lf 6241755149) (lf 68727060930605)) (node (node (lf 10182981059645553156114) (lf 10603487262) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3825639475) (lf 7852499029) (lf 1693419988130267224)) (node (node (lf 50029859659795) (lf 13087719478) (lf 50029859659795) (lf 50029859659795)) (lf 33539064487979) (lf 1558296054712647706) (lf 3244303)) (node (node (lf 15100747921) (lf 14630559834) (lf 15100747921) (lf 15100747921)) (lf 1728707) (lf 15101305049) (lf 3260743))) (node (node (node (lf 95118293082253) (lf 119856431841296) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 122059750981830) (lf 1648379043383132206)) (node (node (lf 47830836371463) (lf 138549069316126) (lf 47830836371463) (lf 47830836371463)) (lf 9002857885867424759956) (lf 1540279456911474710) (lf 1121530463204868280)) (node (node (lf 102815008776339) (lf 123157785346106) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026797) (lf 990912328639266970) (lf 3359007)) (node (node (lf 1859747) (lf 15435874405) (lf 1859747) (lf 1859747)) (lf 15503794375) (lf 1908965) (lf 3539287))))) (node (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 1482915) (lf 16241279077) (lf 1482915) (lf 1482915)) (lf 15503777927) (lf 7047274567)) (node (node (lf 25840603766799) (lf 128652524994576) (lf 25840603766799) (lf 25840603766799)) (lf 26941189316623) (lf 1712209) (lf 7584161841)) (node (node (lf 100615582834835) (lf 12482723875) (lf 100615582834835) (lf 100615582834835)) (lf 1396146674501730326) (lf 122610110881943) (lf 68727329235005)) (node (node (lf 120409073868947) (lf 12483166266) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311925) (lf 68725987057755) (lf 3522847))) (node (node (node (lf 2617368583) (lf 3359083) (lf 2617368583) (lf 2617368583)) (node (lf 1035920284480454790) (lf 136355683172466) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14564335817) (lf 66528037642313)) (node (node (lf 9731956873) (lf 123155503644696) (lf 9731956873) (lf 9731956873)) (lf 62126769446953) (lf 63227757764691) (lf 134156727894194)) (node (node (lf 7895918115861830975622) (lf 917539) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023607) (lf 48934106505241) (lf 1153060608667254972)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (lf 106115557138589) (lf 121510733389981) (lf 3326259))) (node (node (node (lf 84122371432583) (lf 3375481) (lf 84122371432583) (lf 84122371432583)) (lf 12416524425) (lf 129207314768011) (lf 130307900334251)) (node (node (lf 12013707411) (lf 117658213859356) (lf 12013707411) (lf 12013707411)) (lf 102816485367955) (lf 133605361344659) (lf 139104664576181)) (node (node (lf 14564139161) (lf 827438) (lf 14564139161) (lf 14564139161)) (lf 136901614297257) (lf 136903762026649) (lf 3285391)) (node (node (lf 15100797081) (lf 16644595832) (lf 15100797081) (lf 15100797081)) (lf 17248559293) (lf 14967070879) (lf 3506497))) (node (node (node (lf 13624254603) (lf 85771570872336) (lf 13624254603) (lf 13624254603)) (lf 4094009387) (lf 13758980237) (lf 139104127393965)) (node (node (lf 954848893111279762) (lf 105563719991326) (lf 954848893111279762) (lf 954848893111279762)) (lf 7852204085) (lf 16443416787) (lf 141303956283609)) (node (node (lf 50031738707979) (lf 15369420854) (lf 50031738707979) (lf 50031738707979)) (lf 1414162721943142426) (lf 121510733439179) (lf 3277077)) (node (node (lf 1008911880251736216) (lf 133055537627226) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 1679555) (lf 1859683) (lf 3244363)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 1482925) (lf 16912449637) (lf 1482925) (lf 1482925)) (lf 5436416071) (lf 128108608643271)) (node (node (lf 9731956875) (lf 138548129792016) (lf 9731956875) (lf 9731956875)) (lf 3154468879) (lf 53331750363153) (lf 13577312604388730732592)) (node (node (lf 118208171548823) (lf 1335363) (lf 118208171548823) (lf 118208171548823)) (lf 101717107859607) (lf 999917878962176198) (lf 1711436585126035516)) (node (node (lf 8043618171440365453450) (lf 12885450816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 68723570810909) (lf 68725987057741) (lf 3260709))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (lf 3825606697) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 14027202705) (lf 10201464856) (lf 14027202705) (lf 14027202705)) (lf 97318323159184) (lf 63227757748243) (lf 68727597867123)) (node (node (lf 7896026205551422750854) (lf 16643981347) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023605) (lf 53332287234073) (lf 17249050873)) (node (node (lf 10671579287) (lf 14631329882) (lf 10671579287) (lf 10671579287)) (lf 139101174472861) (lf 139103053717661) (lf 3506487))) (node (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 6241755211) (lf 129758144512170)) (node (node (lf 14161207443) (lf 15369207836) (lf 14161207443) (lf 14161207443)) (lf 133603213631667) (lf 8929206034056095482002) (lf 139104664330421)) (node (node (lf 17044376608779) (lf 917550) (lf 17044376608779) (lf 17044376608779)) (lf 136902151184553) (lf 8265118743802991411352) (lf 3449251)) (node (node (lf 10537345169) (lf 123159664394326) (lf 10537345169) (lf 10537345169)) (lf 1597507) (lf 1843297) (lf 3195205))) (node (node (node (lf 11476885643) (lf 9664053264) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 15906611405) (lf 1135037413527748780)) (node (node (lf 17044108140551) (lf 123155906297886) (lf 17044108140551) (lf 17044108140551)) (lf 12416622771) (lf 16443482325) (lf 141303956185305)) (node (node (lf 102815008792731) (lf 133053121708086) (lf 102815008792731) (lf 102815008792731)) (lf 846779546229620890) (lf 122610245066907) (lf 3490073)) (node (node (lf 319523) (lf 15369764960) (lf 319523) (lf 319523)) (lf 1745101) (lf 8929260084949279064226) (lf 3244369)))) (node (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (node (lf 30239724199943) (lf 136354877866086) (lf 30239724199943) (lf 30239724199943)) (lf 5973352521) (lf 127558852821190)) (node (node (lf 10671480967) (lf 10939990040) (lf 10671480967) (lf 10671480967)) (lf 35737416622125) (lf 14027432081) (lf 1666395641519816754)) (node (node (lf 100615985488019) (lf 14630469667) (lf 100615985488019) (lf 100615985488019)) (lf 828762948696850582) (lf 1777753) (lf 141304224653533)) (node (node (lf 10478164998020038606868) (lf 123158187999296) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 106115557187757) (lf 105181121531399715324264476) (lf 3408169))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (lf 7046897705) (lf 15772262603) (lf 1117020815994978472)) (node (node (lf 1812111379) (lf 10469269532) (lf 1812111379) (lf 1812111379)) (lf 63225878470707) (lf 133605092925651) (lf 68727597867061)) (node (node (lf 10268893333) (lf 12214255662) (lf 10268893333) (lf 10268893333)) (lf 66524279021593) (lf 119311441764505) (lf 17249018049)) (node (node (lf 87421577519247) (lf 1876163) (lf 87421577519247) (lf 87421577519247)) (lf 9298023808193998979228) (lf 9298167940976811278492) (lf 3506491))) (node (node (node (lf 1812062219) (lf 3375485) (lf 1812062219) (lf 1812062219)) (lf 90068884478223274941366282) (lf 7315529805) (lf 1941613)) (node (node (lf 1220629) (lf 133051376877596) (lf 1220629) (lf 1220629)) (lf 8929043885775664726162) (lf 7852433491) (lf 2039929)) (node (node (lf 50029725442059) (lf 102266795671606) (lf 50029725442059) (lf 50029725442059)) (lf 9150418326558640242840) (lf 51133398212635) (lf 3383707)) (node (node (lf 15100780689) (lf 136353804124246) (lf 15100780689) (lf 15100780689)) (lf 811075) (lf 193520556802128) (lf 3342661))) (node (node (node (lf 15944059559947) (lf 9664225296) (lf 15944059559947) (lf 15944059559947)) (lf 11611234445) (lf 14027415695) (lf 876647)) (node (node (lf 47830836371475) (lf 10604118046) (lf 47830836371475) (lf 47830836371475)) (lf 12685090997) (lf 48934106587159) (lf 1153058410180968664)) (node (node (lf 102814874558603) (lf 13087752250) (lf 102814874558603) (lf 102814874558603)) (lf 102816283967642) (lf 8191345281055680184474) (lf 3391773)) (node (node (lf 1368227) (lf 133055940280416) (lf 1368227) (lf 1368227)) (lf 1630279) (lf 893029) (lf 3408215)))) (node (node (node (node (lf 1543577607) (lf 3342691) (lf 1543577607) (lf 1543577607)) (node (lf 127005875314855) (lf 138554169589866) (lf 127005875314855) (lf 127005875314855)) (lf 7047028745) (lf 127558852591782)) (node (node (lf 10035244958226898321416) (lf 105563317338136) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 62125695688721) (lf 123709085556881) (lf 134706483716275)) (node (node (lf 118208171532423) (lf 1335397) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558581) (lf 53332287348809) (lf 139104127525053)) (node (node (lf 14832345243) (lf 128655746220096) (lf 14832345243) (lf 14832345243)) (lf 139100906021045) (lf 123709890977949) (lf 3522863))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766217) (lf 129206375243915) (lf 7181459531)) (node (node (lf 3422773267) (lf 102265050841116) (lf 3422773267) (lf 3422773267)) (lf 92487031319405306755432466) (lf 133604958691475) (lf 139104933028083)) (node (node (lf 12416393365) (lf 1597486) (lf 12416393365) (lf 12416393365)) (lf 106115288719529) (lf 136903762043081) (lf 3187075)) (node (node (lf 12953313437) (lf 1597552) (lf 12953313437) (lf 12953313437)) (lf 175926223011896) (lf 1843423) (lf 3375425))) (node (node (node (lf 5033517067) (lf 3506557) (lf 5033517067) (lf 5033517067)) (lf 837764100167843978) (lf 7315496973) (lf 110016382146554406048989228)) (node (node (lf 86321931657363) (lf 10940039198) (lf 86321931657363) (lf 86321931657363)) (lf 4094074931) (lf 6241820693) (lf 1693419988130267192)) (node (node (lf 32437673615371) (lf 117659958689846) (lf 32437673615371) (lf 32437673615371)) (lf 33539064487963) (lf 1558296054712582170) (lf 3375377)) (node (node (lf 15101075609) (lf 15369715802) (lf 15101075609) (lf 15101075609)) (lf 1859779) (lf 17248821469) (lf 3293511))) (node (node (node (lf 918828891648401546) (lf 123154966773776) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218125) (lf 114362766901390) (lf 7584194665)) (node (node (lf 47832447049751) (lf 376867) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 1540279456911376406) (lf 1153058409375531192)) (node (node (lf 120407194820755) (lf 12483076154) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026781) (lf 999919527894007962) (lf 3408159)) (node (node (lf 434221) (lf 15436914790) (lf 434221) (lf 434221)) (lf 13490512007) (lf 1941733) (lf 3359067))))) (node (node (node (node (node (lf 1204359) (lf 3244381) (lf 1204359) (lf 1204359)) (node (lf 1417385) (lf 16242221170) (lf 1417385) (lf 1417385)) (lf 127008023044231) (lf 7047274535)) (node (node (lf 25840603750411) (lf 9664593936) (lf 25840603750411) (lf 25840603750411)) (lf 3288719399) (lf 62128917192781) (lf 7583965233)) (node (node (lf 118207768879251) (lf 12483584058) (lf 118207768879251) (lf 118207768879251)) (lf 1396146124410372118) (lf 119311441649815) (lf 1711436585663037532)) (node (node (lf 120409073868939) (lf 133053390143546) (lf 120409073868939) (lf 120409073868939)) (lf 35738221912093) (lf 53332555816989) (lf 3178789))) (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 138554706460786) (lf 1384489) (lf 1384489)) (lf 15638077641) (lf 66528037642281)) (node (node (lf 11879456911) (lf 15369175064) (lf 11879456911) (lf 11879456911)) (lf 62126769446929) (lf 63228026200147) (lf 134156727763122)) (node (node (lf 7896026205551489900690) (lf 1335408) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 66524279136297) (lf 66526426882073) (lf 1139544861982818492)) (node (node (lf 157232243359766) (lf 14362001475) (lf 157232243359766) (lf 157232243359766)) (lf 139101174472885) (lf 139103053766813) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3408249) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 8634058123378647646346) (lf 130307900137643)) (node (node (lf 14161191059) (lf 119857237147676) (lf 14161191059) (lf 14161191059)) (lf 133603213615283) (lf 8043744303020015894674) (lf 139104933028053)) (node (node (lf 7969822186296669536392) (lf 1876014) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297241) (lf 136904298930377) (lf 3293443)) (node (node (lf 12953313425) (lf 16912449603) (lf 12953313425) (lf 12953313425)) (lf 17248559289) (lf 1827031) (lf 3522881))) (node (node (node (lf 10403045515) (lf 86871082516496) (lf 10403045515) (lf 10403045515)) (lf 4094042157) (lf 14832771277) (lf 1135037413930598604)) (node (node (lf 954862087519248530) (lf 13087522846) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094074901) (lf 14295916693) (lf 141303956283577)) (node (node (lf 85232590957988797898440714) (lf 126456051843126) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 103916399648939) (lf 121510733439131) (lf 3277079)) (node (node (lf 1008911880251736208) (lf 136354072559706) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 1745091) (lf 106993846205060452603936802) (lf 3342667)))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 1876149) (lf 16913309820) (lf 1876149) (lf 1876149)) (lf 5973286983) (lf 128108608643239)) (node (node (lf 9731956871) (lf 85772107743256) (lf 9731956871) (lf 9731956871)) (lf 3154436111) (lf 62128917192721) (lf 1990771)) (node (node (lf 100615582834823) (lf 1597603) (lf 100615582834823) (lf 100615582834823)) (lf 100617327796375) (lf 999917878962176150) (lf 141304224719085)) (node (node (lf 8043618172539877081226) (lf 13087801408) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 68723570745373) (lf 68725987057693) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (lf 3288670217) (lf 1663051) (lf 136904835670185)) (node (node (lf 7674638247921714299016) (lf 136349643374616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 105564995944592) (lf 102158438002440724053245970) (lf 66528306159701)) (node (node (lf 1253401) (lf 16644333688) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 66526963769369) (lf 17249050849)) (node (node (lf 10671579279) (lf 15033172035) (lf 10671579279) (lf 10671579279)) (lf 139100905971869) (lf 139103053652125) (lf 3522871))) (node (node (node (lf 1006739467) (lf 3539321) (lf 1006739467) (lf 1006739467)) (lf 32438747504683) (lf 7315497035) (lf 129758144315562)) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (lf 133602945163411) (lf 1744981) (lf 9150688575524852891828)) (node (node (lf 32437673631771) (lf 16241279022) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184537) (lf 9150593986187708924056) (lf 3482023)) (node (node (lf 12953297049) (lf 15369683030) (lf 12953297049) (lf 12953297049)) (lf 581699) (lf 1585320401323098192) (lf 3227973))) (node (node (node (lf 13624369291) (lf 100065222246416) (lf 13624369291) (lf 13624369291)) (lf 7315234829) (lf 15906480269) (lf 925803)) (node (node (lf 30238650343447) (lf 15369224222) (lf 30238650343447) (lf 30238650343447)) (lf 12685058227) (lf 14832803989) (lf 141303956185273)) (node (node (lf 120407194837147) (lf 136351656640566) (lf 120407194837147) (lf 120407194837147)) (lf 103366643826858) (lf 122610245001371) (lf 3522841)) (node (node (lf 352291) (lf 126458870415456) (lf 352291) (lf 352291)) (lf 1876173) (lf 8929278099347788546210) (lf 3162451)))) (node (node (node (node (lf 873787397950750854) (lf 3162467) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 56628540203047) (lf 138553901154406) (lf 56628540203047) (lf 56628540203047)) (lf 7047094345) (lf 127558852821158)) (node (node (lf 711647915559436422) (lf 10200924184) (lf 711647915559436422) (lf 711647915559436422)) (lf 35737416622121) (lf 15101206729) (lf 1666395641519685682)) (node (node (lf 118208171532435) (lf 14631067738) (lf 118208171532435) (lf 118208171532435)) (lf 101167352037526) (lf 53332287348821) (lf 139104664527069)) (node (node (lf 10478164998020038606860) (lf 12885729344) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 106115557187741) (lf 123709890978005) (lf 3244331))) (node (node (node (lf 11208417415) (lf 3424627) (lf 11208417415) (lf 11208417415)) (lf 89464347826477860678582280) (lf 13758980235) (lf 1925227)) (node (node (lf 3422724115) (lf 10940022812) (lf 3422724115) (lf 3422724115)) (lf 63225610002451) (lf 118211795902611) (lf 112434528969722038816768052)) (node (node (lf 10268893321) (lf 12482723886) (lf 10268893321) (lf 10268893321)) (lf 106115288719541) (lf 123709622509769) (lf 17248821441)) (node (node (lf 999886538786652302) (lf 15436636262) (lf 999886538786652302) (lf 999886538786652302)) (lf 1581121) (lf 9298154428528259072156) (lf 3522875))) (node (node (node (lf 5033287691) (lf 3391869) (lf 5033287691) (lf 5033287691)) (lf 102815948431499) (lf 5436448781) (lf 68727060930667)) (node (node (lf 15944596496403) (lf 136349911810076) (lf 15944596496403) (lf 15944596496403)) (lf 8929061900174174208146) (lf 5704933397) (lf 66528306077785)) (node (node (lf 50031738724379) (lf 105565330604086) (lf 50031738724379) (lf 50031738724379)) (lf 9150449853405299277976) (lf 1558296054712647754) (lf 3293449)) (node (node (lf 15101075613) (lf 138552827412566) (lf 15101075613) (lf 15101075613)) (lf 1630403) (lf 193520556769360) (lf 3162439))) (node (node (node (lf 9887797121270329483274) (lf 13087408144) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15906218155) (lf 14966939847) (lf 876591)) (node (node (lf 47832446984211) (lf 133051511095326) (lf 47832446984211) (lf 47832446984211)) (lf 16443187381) (lf 1540279456911474758) (lf 1153058410180968632)) (node (node (lf 120407060603019) (lf 117660227125306) (lf 120407060603019) (lf 120407060603019)) (lf 1548349) (lf 999920078253867162) (lf 3490077)) (node (node (lf 1400995) (lf 136354475212896) (lf 1400995) (lf 1400995)) (lf 12027736542807803314182) (lf 958565) (lf 3424599)))) (node (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 127004935774343) (lf 16241279088) (lf 127004935774343) (lf 127004935774343)) (lf 14027399367) (lf 127008761233574)) (node (node (lf 10035389090457605750796) (lf 13087473688) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 35737416605713) (lf 1008921229187940496) (lf 134706483585203)) (node (node (lf 118209782210711) (lf 15435874339) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136309) (lf 66526963769431) (lf 1153060609204256988)) (node (node (lf 121506572230797) (lf 12885819456) (lf 121506572230797) (lf 121506572230797)) (lf 103916399599773) (lf 139103053766869) (lf 3162419))) (node (node (node (lf 22541666230281) (lf 3309941) (lf 22541666230281) (lf 22541666230281)) (lf 15637749927) (lf 15772377291) (lf 7181262891)) (node (node (lf 5570256915) (lf 105563585773596) (lf 5570256915) (lf 5570256915)) (lf 102816619602099) (lf 133605361377491) (lf 136905641320661)) (node (node (lf 14563877013) (lf 14362001454) (lf 14563877013) (lf 14563877013)) (lf 106115288719513) (lf 119311441666201) (lf 3195139)) (node (node (lf 15100797085) (lf 16241279043) (lf 15100797085) (lf 15100797085)) (lf 175926223011888) (lf 15101321375) (lf 3408193))) (node (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (lf 1053936882281627786) (lf 14027432139) (lf 139104127639757)) (node (node (lf 99516339626131) (lf 10603577374) (lf 99516339626131) (lf 99516339626131)) (lf 3557187605) (lf 7852433429) (lf 1693419988130136120)) (node (node (lf 50029859659787) (lf 119858981978166) (lf 50029859659787) (lf 50029859659787)) (lf 1414163272303001642) (lf 1558295504352788506) (lf 3457297)) (node (node (lf 15101075601) (lf 126458467762266) (lf 15101075601) (lf 15101075601)) (lf 630857) (lf 17248821465) (lf 3342663))) (node (node (node (lf 1171471) (lf 9664503824) (lf 1171471) (lf 1171471)) (lf 8707709976289488486540) (lf 122059750981774) (lf 7584194641)) (node (node (lf 47832446984199) (lf 1335342) (lf 47832446984199) (lf 47832446984199)) (lf 31339772796951) (lf 1540278906820018198) (lf 9445854496202495295672)) (node (node (lf 102815008776331) (lf 15369453626) (lf 102815008776331) (lf 102815008776331)) (lf 68723839311931) (lf 1810525) (lf 3440927)) (node (node (lf 10773348927599370633250) (lf 15705350250) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 127008023060679) (lf 2007269) (lf 3391835))))) (node (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 1482921) (lf 16643981413) (lf 1482921) (lf 1482921)) (lf 8486466154191170060422) (lf 6913024071)) (node (node (lf 25840603750407) (lf 133050571571216) (lf 25840603750407) (lf 25840603750407)) (lf 3288719375) (lf 53331750395921) (lf 62129722695729)) (node (node (lf 87421443301511) (lf 12885426211) (lf 87421443301511) (lf 87421443301511)) (lf 101717107957927) (lf 122609976631495) (lf 1711436585663037500)) (node (node (lf 6862900449933387776138) (lf 136351925076026) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723839311917) (lf 68725718605853) (lf 3195173))) (node (node (node (lf 4764917767) (lf 3309933) (lf 4764917767) (lf 4764917767)) (node (lf 3288670247) (lf 138555109113976) (lf 3288670247) (lf 3288670247)) (lf 15638143177) (lf 108807456308923179341512744)) (node (node (lf 14026940559) (lf 126454038577176) (lf 14026940559) (lf 14026940559)) (lf 106114751766673) (lf 63228026216531) (lf 133605831098546)) (node (node (lf 7896026202252887867526) (lf 16241279011) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524279136281) (lf 66526963769429) (lf 2105567)) (node (node (lf 157232243359758) (lf 14362894422) (lf 157232243359758) (lf 157232243359758)) (lf 106115557073053) (lf 123709890928797) (lf 3408183))) (node (node (node (lf 900803498022609030) (lf 3424633) (lf 900803498022609030) (lf 900803498022609030)) (lf 15637749897) (lf 1679437) (lf 129207851638955)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (lf 133602810945683) (lf 8929188018558074372242) (lf 139104933028021)) (node (node (lf 1269787) (lf 15435874350) (lf 1269787) (lf 1269787)) (lf 136902151184565) (lf 136904298930329) (lf 3326211)) (node (node (lf 15100797073) (lf 16913031292) (lf 15100797073) (lf 15100797073)) (lf 17248559281) (lf 14967038111) (lf 3547567))) (node (node (node (lf 11476787339) (lf 9663963152) (lf 11476787339) (lf 11476787339)) (lf 7315267629) (lf 15906513101) (lf 1135037413930598572)) (node (node (lf 1237015) (lf 117658348077086) (lf 1237015) (lf 1237015)) (lf 7852236853) (lf 14832836821) (lf 136905641238745)) (node (node (lf 87421711769747) (lf 128655075131446) (lf 87421711769747) (lf 87421711769747)) (lf 103916399648923) (lf 121510733373595) (lf 3375385)) (node (node (lf 1008911880251703440) (lf 138553095848026) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 1679561) (lf 133606435250403) (lf 3178833)))) (node (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 1026919682631073954) (lf 128658296356966) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 7047028807) (lf 128108608413863)) (node (node (lf 10671497359) (lf 86871619387416) (lf 10671497359) (lf 10671497359)) (lf 11142049619144025096206) (lf 12396716465226405969936) (lf 64329148424243)) (node (node (lf 118207768879239) (lf 14362001443) (lf 118207768879239) (lf 118207768879239)) (lf 101167352135846) (lf 999917878962077846) (lf 141304224719069)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (lf 95509714816837451367415836) (lf 68725718556701) (lf 3326245))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (lf 7046832169) (lf 12175328511995280900106) (lf 1117020816129425608)) (node (node (lf 1204243) (lf 138548666662936) (lf 1204243) (lf 1204243)) (lf 105564995911824) (lf 102158438020455122562727954) (lf 68727329415253)) (node (node (lf 10330573028832560988180) (lf 16912449571) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 66524816023593) (lf 123709622509781) (lf 17249050817)) (node (node (lf 14966579355) (lf 15033983072) (lf 14966579355) (lf 14966579355)) (lf 139100905906333) (lf 8265136760400524181660) (lf 3359035))) (node (node (node (lf 1812045835) (lf 3187075) (lf 1812045835) (lf 1812045835)) (lf 32438747488267) (lf 5167996941) (lf 1062978719843958954)) (node (node (lf 14161240211) (lf 128653330300956) (lf 14161240211) (lf 14161240211)) (lf 133603213598867) (lf 5973385299) (lf 9298262528114529304756)) (node (node (lf 50029859676187) (lf 16643981358) (lf 50029859676187) (lf 50029859676187)) (lf 136901614182553) (lf 1794139) (lf 3514795)) (node (node (lf 15100780697) (lf 128657222615126) (lf 15100780697) (lf 15100780697)) (lf 614467) (lf 1585320401323098192) (lf 3260741))) (node (node (node (lf 13624500363) (lf 102264245534736) (lf 13624500363) (lf 13624500363)) (lf 11879686315) (lf 8707854109071898132620) (lf 925799)) (node (node (lf 47830836387863) (lf 126454441230366) (lf 47830836387863) (lf 47830836387863)) (lf 12148170901) (lf 16443416725) (lf 141303956054201)) (node (node (lf 102814874558611) (lf 138550679928886) (lf 102814874558611) (lf 102814874558611)) (lf 103366643826842) (lf 120410684874907) (lf 3244315)) (node (node (lf 417827) (lf 128657893703776) (lf 417827) (lf 417827)) (lf 1876181) (lf 827491) (lf 3342675)))) (node (node (node (node (lf 1105927) (lf 3228003) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 15704391786) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5436416009) (lf 1044962122311188646)) (node (node (lf 1187857) (lf 100065759117336) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 14027399313) (lf 1666395090623021106)) (node (node (lf 118209782145171) (lf 15033172003) (lf 118209782145171) (lf 118209782145171)) (lf 100617260679318) (lf 66526426882133) (lf 139104664527037)) (node (node (lf 10537361557) (lf 15369502784) (lf 10537361557) (lf 10537361557)) (lf 139101174472891) (lf 123709890977997) (lf 3326251))) (node (node (node (lf 13355901063) (lf 3506547) (lf 13355901063) (lf 13355901063)) (lf 11879653543) (lf 129207314784459) (lf 7315742819)) (node (node (lf 1812127763) (lf 10469359644) (lf 1812127763) (lf 1812127763)) (lf 92484965266054652776169490) (lf 133605361361107) (lf 112434676543674628493180980)) (node (node (lf 12416393367) (lf 12885426222) (lf 12416393367) (lf 12416393367)) (lf 101717107974297) (lf 136904298930391) (lf 1157563659344150720)) (node (node (lf 10671595673) (lf 15705071722) (lf 10671595673) (lf 10671595673)) (lf 35738222010417) (lf 15101321435) (lf 3277117))) (node (node (node (lf 2885902347) (lf 3416479) (lf 2885902347) (lf 2885902347)) (lf 129205167038635) (lf 7315628109) (lf 68727060930637)) (node (node (lf 10182981059645284720658) (lf 138548935098396) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1482805) (lf 7852466261) (lf 66528305946681)) (node (node (lf 32437673615379) (lf 12214362166) (lf 32437673615379) (lf 32437673615379)) (lf 1531963) (lf 12765561280206010400794) (lf 3244301)) (node (node (lf 12953264273) (lf 123159932829786) (lf 12953264273) (lf 12953264273)) (lf 1663171) (lf 1585320401323098192) (lf 3211591))) (node (node (node (lf 95118293049483) (lf 117657408552976) (lf 95118293049483) (lf 95118293049483)) (lf 15906250925) (lf 13624729743) (lf 843823)) (node (node (lf 30238650327047) (lf 136350046027806) (lf 30238650327047) (lf 30238650327047)) (lf 16443220149) (lf 12617969311018801217558) (lf 1153058410180837560)) (node (node (lf 120409073885339) (lf 119859250413626) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026805) (lf 999920078253801626) (lf 3522845)) (node (node (lf 1466531) (lf 138553498501216) (lf 1466531) (lf 1466531)) (lf 14430052551) (lf 1876195) (lf 3490135)))) (node (node (node (node (lf 4764803079) (lf 3211625) (lf 4764803079) (lf 4764803079)) (node (lf 127005875298439) (lf 16643981424) (lf 127005875298439) (lf 127005875298439)) (lf 14564270279) (lf 1908841)) (node (node (lf 10035389090457605750792) (lf 117657945423896) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 62126769446957) (lf 1728595) (lf 133605898215603)) (node (node (lf 118209782145159) (lf 15436374118) (lf 118209782145159) (lf 118209782145159)) (lf 35737953558569) (lf 53332287348761) (lf 1153060609204256956)) (node (node (lf 14832607389) (lf 133053792796736) (lf 14832607389) (lf 14832607389)) (lf 139100906021037) (lf 121510733455517) (lf 3277107))) (node (node (node (lf 40133852274697) (lf 3342709) (lf 40133852274697) (lf 40133852274697)) (lf 12416589993) (lf 14698504331) (lf 13355929156955920744490)) (node (node (lf 5570453523) (lf 10469531676) (lf 5570453523) (lf 5570453523)) (lf 100617462112403) (lf 120410953375891) (lf 136905641320629)) (node (node (lf 12416393353) (lf 14630469678) (lf 12416393353) (lf 12416393353)) (lf 136902151184567) (lf 136903762043033) (lf 3227907)) (node (node (lf 10671562897) (lf 16241942642) (lf 10671562897) (lf 10671562897)) (lf 175926222979120) (lf 14967070935) (lf 3440961))) (node (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (lf 1417261) (lf 14832738507) (lf 139104127639725)) (node (node (lf 99516339658901) (lf 100066161770526) (lf 99516339658901) (lf 99516339658901)) (lf 7852171315) (lf 14564368595) (lf 1693419987324829752)) (node (node (lf 50031738740763) (lf 123157516910646) (lf 50031738740763) (lf 50031738740763)) (lf 1414163272303001626) (lf 122610379350227) (lf 3522833)) (node (node (lf 864778000343957648) (lf 128657491050586) (lf 864778000343957648) (lf 864778000343957648)) (lf 11953940565911115726914) (lf 17248821457) (lf 3162443))) (node (node (node (lf 17043571204107) (lf 15369109520) (lf 17043571204107) (lf 17043571204107)) (lf 26941189349415) (lf 122059750949006) (lf 7584194609)) (node (node (lf 84022336846697872777953286) (lf 12214255651) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1396146674501828646) (lf 122610110882003) (lf 2072701)) (node (node (lf 120407194820747) (lf 126456320278586) (lf 120407194820747) (lf 120407194820747)) (lf 68723570860061) (lf 53332555817045) (lf 3473695)) (node (node (lf 1384611) (lf 917605) (lf 1384611) (lf 1384611)) (lf 15503909063) (lf 1892455) (lf 3440987))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6e14d82a5126d 0xa6c435829910e1 0x28a633889468537 0x10cc515c42307e1) (w 0x28b6393848108fe 0x28be240841d08f9 0x43c00a4a318e4e 0xfdc285850f0982)) (q (w 0x1c9c220843307e2 0x28a65148a109467 0x28a433786771295 0x28d642f87789453) (w 0x28e60d28a378f76 0x27d251dc3ff1451 0x229a51ec9ed0c42 0x217c3dd4a3f8a5a))) (q (q (w 0x290e51b83bc9483 0x287c4f8852d1155 0x291e0af81a4948b 0x29264f288f7130e) (w 0xdba525c0670129 0x124c23e4a4d818e 0x1f163a887c4949f 0x28fc4f64a51877e)) (q (w 0x1d3c3e14a3f9426 0x28fa529c781077e 0x51c1b74a3f8cde 0x295e424884694ab) (w 0x187451f4a598f7e 0x28cc00a8a45006a 0x130434c86490882 0x144c51d850b0a1e)))) (q (q (q (w 0x1cb439585fd0e4e 0x153251fc6c10e1a 0x1a642858a5b8846 0x1cac393864908f2) (w 0x2976360870d0e5a 0x5252fc5e70c25 0x142c287802f0982 0x1c9c212842708fe)) (q (w 0x298e33789ec94c3 0x5421980670c99 0x28b4082810f07e2 0x1c9c28585110a7a) (w 0x299e29e83f094cb 0x1a6432484331466 0x1b0438685fd14ca 0x299651a88429467))) (q (q (w 0x2032534c6dd0352 0x29b64238a6b9092 0x29be19186dd0baa 0x20342ea4a7192d2) (w 0x188631086d894e7 0xfc453086131451 0x11042fe86c10866 0x2022530ca3314ba)) (q (w 0x29de0d48a75946a 0xc8c36e4a798baa 0x210c3378a1f12d2 0x29ee0d487790ea6) (w 0x29ec53ec66f11e5 0x29fe42f884294f7 0x229c477833114d1 0x45408b8a7b1426))))) (q (q (q (q (w 0x39c03e802f002a 0x1a642858511145a 0x29742208a610bce 0x1aa42fe87271466) (w 0x229e51f86c10e56 0x1882516ca6f12c9 0x2022310ca7314ae 0x29d42ea4a3390be)) (q (w 0x1ebe42f87ae947f 0x7f43e888070f19 0x28fc0d24a5d87be 0x2202534c15f14c3) (w 0x298c4f84a6f8106 0x229e51d88a694c7 0x28ee0fa81f90c95 0x884539c2cd0029))) (q (q (w 0x8f4212847f0062 0x29ee1fc861d0c26 0x2a064e886711279 0x229e3868a3b114e) (w 0x1e9253dc72714f5 0x10f42b84a7f94fe 0xf5c1ed86489507 0x229e38688a7150b)) (q (w 0x18ca543c3190621 0x11e42128a89847a 0x1c9c1ff861d0c26 0x19bc5074a8b8e56) (w 0x17f44e78a8b151b 0x15c2545c8a7142e 0xbc23f4a8f897a 0xbc03480149523)))) (q (q (q (w 0x2a5622e8a2a9527 0x3245498a9788fe 0x2a66393850b0a22 0x1a9c54c83ff1519) (w 0x26dc49086c10bfa 0x2a2c45389cf142e 0xfc421a80149533 0x283a54dc3f70802)) (q (w 0x1874289848d0c42 0x234018850f1106 0x117400a847f005e 0x26dc4908727086a) (w 0x10943098a8c886b 0x11141f8806908fe 0x12f42608a9b086a 0x17f43938a8b1532))) (q (q (w 0x26dc49086c10d52 0x27bc3958a19142e 0x10d645389cf0e5a 0x15342ba83e70889) (w 0x1a45498105018e 0x14442858a9508fe 0x29e447846218e4e 0x120c211854d0216)) (q (w 0x1884240847900fa 0x142c288851301ce 0x10d42f4869907fe 0x24844db89ef139e) (w 0x1cac2fe8727114e 0x10d6360870f0e5a 0xfc2310c6711291 0xc42453c493092e)))))) (q (q (q (q (q (w 0x285a53cc103059a 0x29b436e46218c42 0x1d4c40485d49517 0x11f4546c7f10906) (w 0x120451884069527 0x193432480670bce 0x2a6639380030882 0x1474516866f14e1)) (q (w 0x287c3378a12945b 0x120c18b8a63145a 0x10cc324847d0d36 0xe401b803307e2) (w 0x17f4393840307f6 0x1b04396872b0d52 0x28ec2788a99002a 0x1d443c143fb8e1a))) (q (q (w 0x28b60af81a70f07 0x1922538c2cb0621 0x1c9c21e85710d32 0x277254dc70f0e1a) (w 0xdb254ec9e10cde 0x29ec3194a9f8596 0x184c30e86a7047a 0xfec2628a290bce)) (q (w 0x28ec360872b0bfa 0x13c43108a991536 0x22da1fdc70d086a 0xefc1dd81910532) (w 0x1d9424780ff034e 0x1f6439d87430fce 0x9c1fa84510faa 0x13d427c85d1079a)))) (q (q (q (w 0xefa07fc51d0baa 0x27c44a087658532 0x27842c288d08fb3 0x3fc2e8848d0fcf) (w 0x20343ec851d0baa 0x1d2c3bc87f10f7e 0x1b6c42188470ea6 0x287c338894e81ff)) (q (w 0xd5409680ff0fb3 0x68417d83110632 0x11fc139807d0442 0x32c06280cf041e) (w 0x187c11e8425093e 0x29ec309861d0d4e 0x10cc1f8840907f2 0x1c9c2ff85e70c92))) (q (q (w 0x1cb439586a90bfa 0x1b04388870f0e5e 0x2a6454d8a3b0d86 0x2bc002870d09e2) (w 0xefc34285d481ff 0x28ee1f984808e1f 0x234253dc0fb148d 0x3fc5144a9986f6)) (q (w 0x25fc337898281ff 0x2a8607383109537 0x3fc32585e71451 0x1884386843507f6) (w 0x3fe3868621150a 0x26621fdc48d0ba9 0x18864ce84358cde 0x2a8e4ce8671126d))))) (q (q (q (q (w 0x10d207fc72f01fe 0x43c28744358bce 0x19b43398a10954b 0x2aa60af81a6954f) (w 0x25a254bca970901 0x15da555ca110436 0x1c9c21f848100ca 0x186c122830e955b)) (q (w 0xb3c00a4aaf8436 0x213c3ce4ab183ee 0x7f415c87850f3b 0x2ad608e81b49567) (w 0xee255bc32305fd 0xbd436843b986fa 0x1074211850e9573 0x29561ba8a549577))) (q (q (w 0xb4255ec0ed0351 0x9d438f4abf85d6 0x1ebc3dd4ac184e2 0x2b163be81a89587) (w 0xf7c40288410f99 0x2b1e35d86a4900b 0x2b261de8a370351 0x2b2e42a88571015)) (q (w 0xe841b74acd8ba6 0x269c4888014959f 0x2b463a98852934f 0x1f0c407c811101d) (w 0x1ea256ac5d315a7 0x2b661818ad78e96 0x174a3bccad10ef1 0x215c3de4adb94ea)))) (q (q (q (w 0x2b7e1de8add90aa 0x2b860b881750029 0x2024571c85f0ff5 0x2b9e3a787b295cb) (w 0x1dec3d8c8570f61 0x2b9e573880095d3 0x25cc4828ae112ed 0x26ac48a801495c3)) (q (w 0x5dc0b78173122b 0x2b8c42949ab95c2 0x24c44e3801495c3 0x26344848014938f) (w 0x24644d780149213 0x25cc48280149233 0x25ce24a83f0920b 0x25ca575c3ff08f1))) (q (q (w 0x10c42bb49738b2e 0x14cc5334aed8b42 0x2bbe25e850a94cf 0x1e62578cad30779) (w 0x12441f847998e9a 0x3c009818695e7 0xf5c1ec857095eb 0x2be642f87a495ef)) (q (w 0x1eea57dca590db9 0x2bfe1818afd95f2 0x1eaa580c2b106bd 0x1e041818b038e9e) (w 0x17ec2fe871c960b 0x2c2642487f4960f 0x2c3627d8b0b8efa 0x210c587c85f0fe1))))))) (q (q (q (q (q (q (w 0x2c4e56b877c9623 0x5258ac0c70255 0x1e6a480c9591202 0x16841f8479b8ea2) (w 0x256c28e896c962f 0x2c3c4044b1992be 0x2c7642b88549637 0x1fc23a7c74f0f01)) (q (w 0xc8c4fa47819482 0x1e7a520c95f1326 0x1d0e3c582bb0e86 0x24464e68911041d) (w 0x1c7a58fc7c907bd 0x83a590c5fb0bfa 0x189a498ca0d1262 0x1e3a591c6710cee))) (q (q (w 0x1bda3a4c1fd0e92 0x9bc1b6478f8d76 0x1a8a592c3930792 0x1ac1b64b278bfa) (w 0x6040da4b2986de 0xf541ec85109657 0x2cbe35d86a2965b 0x192a598c06b0029)) (q (w 0x1cbc3944b338bce 0x2cde2dd8728966b 0x1fcc59cc8570ff9 0x1a9a59ec5591677) (w 0x129c2ac4b3f8bce 0x1ea44248ac49683 0x11e403480948f53 0xf542034ac588fe)))) (q (q (q (w 0x2d1658681a89687 0x15c25a3c66f1375 0x19b44784b49887e 0xdec46b4b4b91e6) (w 0xdec4664b4d86fa 0xdec4c24b4f92fe 0xe244a8498591a6 0xf6c30e4b51916e)) (q (w 0x294c0d44b5387aa 0x23f449d801496ab 0x2d6617780e496af 0x2d6e463814f13ad) (w 0x2d762fb85fd0d41 0x285a111c1f30445 0xdb25afc6730cde 0x1bd25b0c391057a))) (q (q (w 0xc425b1c5f90bfa 0x12725b2c1030592 0x12042118b6788ba 0x1d344164b6988fe) (w 0x285c33a894a8e9b 0x19c43368948905b 0x14744a74b6b905a 0x19d44f74b6d927a)) (q (w 0x161c4eb4b6f9282 0x19325b8c8c713ee 0x19aa5b9c27104f2 0x12725bac5fb08ce) (w 0x208a5bbc3e907d6 0x100c23f482390be 0x814105835296f3 0x2df614b83be96f7))))) (q (q (q (q (w 0x20c241ac8491069 0x2e063dd8b7f90be 0x1e9a5c1cadd0775 0x20c23d3c83310ae) (w 0x29b42eb4ad195a2 0x1c243a588588baf 0x120c23f474b908e 0xbac179836e908f)) (q (w 0x2e16427873890b3 0x2e1e0fe80010f0a 0x1b72356c6ad0db9 0x1aac47b4b898a5a) (w 0x20ce42b88329717 0x25c5cb8b11f1 0x2d0a39cc73b0e72 0x1e94180473b883a))) (q (q (w 0xdc23f4b8d8ea6 0x2e463558694971f 0x29fe1818a7f0dbd 0x1cee240873b08f9) (w 0x2e4e19083231159 0x24da561cac306c1 0xd8a5cac9330646 0x1d443da4b978566)) (q (w 0x1ed61938b888ea3 0x17aa2ebc52d0bae 0x1c122f5c1f90bee 0x1b43284b898b1a) (w 0x10f42404b9980d6 0x19c03486509737 0x2e7e19183be973b 0x16ba5d0c6a90e39)))) (q (q (q (w 0xdd43904ba389d6 0x1c6c3244ba58d52 0x2c5e2ce8b168e37 0x12fc2bd4ba78ae2) (w 0xbc43904ba98306 0x15f435487209757 0x2ebe159835e975b 0xdca5d8c4e3098d)) (q (w 0xf642bd4bb38302 0x213c3f64bb587ae 0x213c3ef47ed8f92 0x25ce2ca89728fbf) (w 0x1b7a5dbc09316ad 0x187c30b4bb98c3e 0x2ef61cb87209777 0x2efe4a582971109))) (q (q (w 0xa6c5df4bc18532 0x2f0e2ef847e977f 0x6d25e2c3271341 0xfc25e3c093006a) (w 0x144428683f70a5e 0x14d41fb850e9793 0x2f3625e857a9797 0xfc25e7c3ff0901)) (q (w 0x165c2b84bd18b2e 0x2f561bf88bc97a7 0x2f5e01a80390a21 0x1ca25ecc4e707e1) (w 0x117c2ba4bdb8bbe 0x14bc29a83f097bb 0x2f86200851097bf 0xd522a2c54507e1)))))) (q (q (q (q (q (w 0x20c43484be3840a 0xbd436748318ea6 0x2f425f2c6f30df6 0x176c3944be78b2a) (w 0x2fa629286dc8bb7 0x8141564beb8d56 0x91431842ad855e 0x1852157c6f30dee)) (q (w 0x12545794bed8442 0x2fbe11c822295e7 0x525f8c3170622 0x1c2a449c89d1126) (w 0x1f223a9c75310a6 0x22761ef8001170a 0xc5a0ffc1ff0029 0xb2c1b94b858596))) (q (q (w 0x2fd61ba872297e7 0x2fde49983211129 0x17422f4c5f70bd1 0xfac2d94af195e2) (w 0x299c55245b18b62 0x2a9627586a08b67 0x1c825fcc43d08f1 0x91437b45998b32)) (q (w 0x107c2864bfb8de6 0x20c4364bfd8a22 0x1d0c0fe4bff9266 0x300658584f88e87) (w 0x1742601c727179d 0x301e0d28c0594ea 0x2f342b881470afa 0x15ea604c4bd0b7e)))) (q (q (q (w 0x3bc0d24bdd97ba 0x30361bf83609817 0x17aa607c2cb0d4d 0xafc1884c118c22) (w 0x305642b877a9827 0xf601e83330261 0x305e212841d0c35 0xd8260cc5e70d41)) (q (w 0x1ea41804c1b95d2 0xbcc13c820e8f53 0x307637b8bfb0e3a 0x1b3260fc3890775) (w 0xeea610c2f10d3a 0x6041b74afb95f6 0x15543a987fa9847 0x13ec58d85d48ea7))) (q (q (w 0x305660a87fc984b 0xdb22a0c5410a89 0x69a2a2c2f105ee 0x5340d24c27947e) (w 0x3bc28f8b0c9853 0xffc2884c2b9816 0x160c2ad4c2d8b8a 0x1cd439683b2985f)) (q (w 0x11fc0188ac49863 0x1b4032847c9867 0x30de57285d0986b 0x1ee43f24c398ab2) (w 0x30ee000842f0e8e 0x1a8a61ec65d0c91 0xb8c1dd4c3f8596 0x31061c187070706))))) (q (q (q (q (w 0x1942621c6bd0c65 0x2c0c3fb4c458882 0x311e1b789349607 0xc02624c2b10601) (w 0x31360d28c4b9626 0x1fd63fa8a6b0ba1 0x6a2535c6090609 0x314627c8c4f9616)) (q (w 0x3ec586cb0d0349 0x315612c8bf298a7 0x298262bc52d0ba1 0x68445b4c5981de) (w 0x1c14383858706ea 0x215c40585d098b7 0x160c382885590aa 0x317e2e0893e98bb))) (q (q (w 0x22da630c5bb1281 0x16144a88c638742 0xd0418a4c658b06 0x1f4c1ef4c678432) (w 0x31a60a381a48fa7 0x184c635c0390c29 0x1b0433582051886 0x31b61f585e70d42)) (q (w 0x24d2637c1111129 0x28cc3d24c71948e 0x6d23d2c3010ba2 0x2b743854a338122) (w 0x31d624185d298e7 0x127263bcacb0e09 0x1cd439440a7814e 0x31ee399872898f3)))) (q (q (q (w 0x2ac263ec8110fed 0x2c12d4c7f84b2 0x70c0934c8185a2 0x321622080149907) (w 0x321e40987c5183d 0x14323d6c7c70f59 0x11e2644c50b006e 0x1272645c3f30906)) (q (w 0xcc23c4c8d83ae 0xbc2404c8f88fa 0x1742648cbe10802 0xdfc1af4c87990e) (w 0x325607d88dc9927 0x142a64bc36904b5 0x11045394c9987fe 0x310c32886150442))) (q (q (w 0x19ac2f3820504ea 0x251463683eb1276 0x1a8436086a711fa 0x2372539ca290bce) (w 0x323c2034c43811e 0x101c23d4c6d88f2 0x31fc12d44078b8a 0x6e446e4c9b80ce)) (q (w 0xd41114c9d916e 0x325a64fc30f0622 0x31fc6404c9780d6 0x184c30a80390436) (w 0xbc410786d10c56 0x179c35086a70ca2 0x118432e86611452 0x251447e8a7307e2)))))))) (q (q (q (q (q (q (q (w 0x2b942e94a739276 0x2b36566870a9903 0x1782650c0fb0349 0x2252651c46b08ce) (w 0x213c3e44ca583b2 0x20f23e4c3df102a 0x1adc3e88ca7900e 0x2c2427c4ca987be)) (q (w 0xc3a656c80d1957 0x32c1884caf8676 0x185411c86fa9963 0x19841074cb38c56) (w 0x32d627186bf07e2 0x32de2f38cb30dee 0x1984005825b0ca1 0x32e61f884c508c2))) (q (q (w 0x18ac65dc21b0c29 0x1afc16086a2997b 0x138460e8720997f 0x197435d83f109be) (w 0x130c5988576983b 0x194410e8c5d127e 0x18ac230846b0c2a 0x1aec65a83f112a2)) (q (w 0x251447e86a909c6 0x179c53986531276 0x119c5754b319452 0x33061f884c508c2) (w 0x1a8c068893b128a 0x29cc51485e71662 0x1ad465387da9987 0x1224173802707ea)))) (q (q (q (w 0x173438284f509f2 0x215c40488530fe6 0x1d4c3fd87fd10be 0x9d4328842d0aaa) (w 0x1334259866b127a 0x153c2c18cc307d6 0x1a344a289431272 0x17fc539849f0ca6)) (q (w 0x1b4c4a58a290bce 0x325c2bb47db8dfe 0x118423586610ca2 0x1ff62f384b707e2) (w 0x24fa60ec72b1839 0x2cc43ed86a30ffa 0x30744a88a290bce 0x23f44a2893b14e6))) (q (q (w 0x2cc639887288fb7 0x1f6e3ed8c979282 0x14543e6c7cd07bd 0x1f8c49e88410a36) (w 0x156402c842f07fe 0x184c42f87fb0aaa 0xfc43158853088e 0x1aa42718cb50e0a)) (q (w 0x194c31a89431272 0x160c51485e7093e 0x24ec5398c1d12a2 0x28a2653c8fd128a) (w 0x251449d854f1982 0x174a660ca7301a2 0x20ac3e783df090a 0x1c1417386b51076))))) (q (q (q (q (w 0x1fec42f880910a6 0x194421685550ea6 0x19ac49e82750a36 0x33041f584cd0966) (w 0x24e42c18ca70d46 0x127c329868d1286 0x1b4c4a58a290bce 0x29cc60e89510fb6)) (q (w 0x325c47e89451276 0x185410e80148fb7 0x19442bb862b00d6 0x1a8c230846b196a) (w 0x12dc26187fd07e2 0x251447e87db127e 0x28a42f38a731276 0x1fee3548c5c8fb7))) (q (q (w 0x29cc60e89510ca6 0x325e47e89451276 0x155265ac8090ba1 0x9d4328842d186e) (w 0x171426283eb0cd6 0x127c64b86a301a2 0x153c3ed8a290bce 0x29cc60e89510b06)) (q (w 0x30de47e89451276 0x2d44180816b1929 0x24cc55f893706e2 0x22543d58345069a) (w 0x24f4400851f1022 0x10b425985550ea6 0x198413c865107e2 0xac4068820f04ea)))) (q (q (q (w 0x32dc351831905d6 0x30dc2898ca71966 0x179c24f86530b06 0x25443ed87271452) (w 0x251449d8a73183a 0x317c3ed8c6111fa 0x1fec4a847db8fb6 0x34457584c48ff7)) (q (w 0x153c49d87fb0d46 0x31fc16847fb8bce 0x2bac5b64c1d8436 0x118432e84670ff6) (w 0x194c49d894507e2 0x1fee3ed8a2914e6 0x184c30a80391909 0x81413a86330ca2))) (q (q (w 0xb042018220986f 0x18cc10786130c2a 0x18542018c1c98bf 0x307610385e70c26) (w 0x874630c4030c39 0x2a4a642c441002a 0xfcc20184f51936 0x194460e823d0c3a)) (q (w 0x179c62f8c850bce 0x24f45b686a3186e 0x1fec25d84b309c6 0x127c49d894511fa) (w 0x1f6c51485e714e6 0x184c544861c8ff7 0x1a8c3548c5a9513 0x33c06880c512a2)))))) (q (q (q (q (q (w 0x131432e846b08da 0x194c49d894507e2 0x153c51485e714e6 0x24d40af8360818b) (w 0x23743288c7f0496 0x24ec2e484750806 0x19ac39083750bce 0x138c2708c370d46)) (q (w 0x1ecc06283eb0976 0x1fdc42f881110a6 0x24f45b684f50fe2 0x23f43fd87270a0e) (w 0xfcc539849f1276 0x28a42f387db1512 0x323c00a40c5928a 0x11ac261857700d6))) (q (q (w 0xfc4230865108ce 0x24fc2e085e7096e 0x29cc49d88fd018a 0xdba062c9451452) (w 0x1a8c368850785ee 0x32e432e80cf01a2 0x24ec47e83f1098a 0x2a241ff854f14e6)) (q (w 0x1f6c51489450bce 0x1fde39687288fe3 0xfac25d8c370cd6 0x29cc49d88fd0fe2) (w 0x25142f380c51282 0x25042dd87db1452 0x18cc63547f1818a 0x1b440358207002a)))) (q (q (q (w 0x11ac35186510aee 0xfc43fe84610cba 0x24fc25b84c30b6e 0x2a2406289410fe2) (w 0x24ec4a288fd0fb6 0x31651485e714e6 0x1c723edc03108fd 0xd8a3f8c72b0d76)) (q (w 0x10dc5e947fb82be 0x217e11e86308ffb 0x1a92539c6a90e11 0x6a2549c6bf0582) (w 0x1f441ef4bd381ce 0x1a9c17886d08fa3 0xcc41dd4c1d8d42 0x316e53686d8986f))) (q (q (w 0x57c0a78c631269 0x318e2e0872898bf 0x24da3f6c7ed07bd 0x20444004c6b877a) (w 0x32160c2857a9003 0x127264ac0fb0601 0xcc46374c97811e 0x11f2637c937172a)) (q (w 0x1c744a84c9b8bbe 0x32de2be8583194f 0x2fb265cc5951505 0x96c16682050c66) (w 0x2a242018ab1002a 0x1bc35386a10d7a 0x23f649d894511fa 0x23f45f6c43307e1))))) (q (q (q (q (w 0x179c324893b128a 0x23f60628a291666 0xc3a660c33115f5 0x1bda661c311006a) (w 0xf6c2f54cc5867e 0x2d660618b588bd7 0x17a2608c3d51821 0x7dc16a45e983f2)) (q (w 0x8860f9822085ab 0x1b32262c3d90989 0x17f436746cd8bfa 0x17b60fc85ec8d9f) (w 0x1322169c1f705a5 0x7d412d44c987b2 0x9760fa825c84b7 0x132a263c3d9098d))) (q (q (w 0x7dc16844cb87b2 0x2ae62fe8ab885a3 0x1112368c5fd0da1 0x17ec334444587ae) (w 0x2a561eb8a948cd3 0x18c2317c5f90c5d 0x17e431946318bf2 0x19ae2fd866a8c67)) (q (w 0x199a332c5fb0cc9 0x170457646678bf6 0x2afe0fb8abe95db 0x2baa5e6c5bf1799) (w 0xed45df4aeb8b8a 0x2ede0488bb6977f 0x30825d8c3d91761 0x7b41294c218bfa)))) (q (q (q (w 0x189e2f8862684a7 0x10ba35bc5f50d6d 0x17d435c442f879e 0x1ad62fa86b48d73) (w 0xae215dc1ef0575 0x7bc15b42b983de 0x196e2f9865a856f 0x12b2257c3d1095d)) (q (w 0x7ac10b44ad87a2 0xfd61e683f4842f 0x2c8a0f8c1f10bc9 0x17045a445e58be2) (w 0x2d262e28be09647 0x2f1a5e5c5b91795 0x4346334bc78b92 0x2a0e2e08a8297c3))) (q (q (w 0x30ea559c1ef1565 0x2cb45e44c3b879e 0x1d163a280009793 0x23a3c7470001) (w 0x1cfc000473d8e7a 0x63a080008e7f 0x7f23a0c78503f9 0x1e240fe47858f0e)) (q (w 0x1e263c581fc8f0f 0x8d20fec78d03f9 0x1f2c1ef42358f26 0xf7e3e783de8f17) (w 0x1dca33cc8290cf1 0x21243b4477390ae 0x1d76417875c8ed3 0x1dd23b5c8110ed5))))))) (q (q (q (q (q (q (w 0x1f1c3af47759022 0x1db63e3876c8ebf 0x20523bbc7c70eed 0x213c3ea478d909e) (w 0x1f1e42887e08f27 0x1e1239ec8510e79 0x21443c5478590a2 0x1f2e42088168f17)) (q (w 0x1e1a39fc8410e7d 0x21043e647879082 0x641580008f9b 0xf7a3c4c82b0f11) (w 0x201c3aa43df9056 0x1d1640387448eab 0x1dc23e7c8070fa1 0x1ee43cb47718f72))) (q (q (w 0x1e8e3dc87a28f2f 0x523a3c7b90e8d 0x80c00a41f383e6 0x7e60fc80148407) (w 0x520fac1f50029 0x80400a41f783ee 0x1ee648580148403 0x523e8c91b0029)) (q (w 0x247c00a47d591b6 0x201e49480148fc3 0x52408c9250029 0x24b400a4815916a) (w 0x20a64908014902f 0x83a00ac8690029 0x341074007800e 0x46008820e801b)))) (q (q (q (w 0x7c2107c90d041d 0x17a20f8c5ef07a6 0x17dc2f645ef87b6 0x20ae2718c208bdb) (w 0x1ee20fcc3db03f1 0x26c43e843cb8796 0x83e4d9820e8f73 0x1f522ccc72d0b31)) (q (w 0x26d43f047d191ca 0x1f864df88068fab 0x2052403c9bb1021 0x270c40b48119182) (w 0x205e4db8828902b 0x2f2200ac8750029 0x145c3e748298b72 0xfcc23c482f8a42))) (q (q (w 0x100c5988a889083 0x1bc1f884bb03ea 0x7dc20284c49093 0xe40f9484f81a2) (w 0x96c1b78615019e 0x81c10582f70c66 0x2a2442786a30da2 0x10dc394872d0e62)) (q (w 0x251449d884907d6 0x1924599806f11fa 0x16ec51480c50bce 0x213e0aa8c929093) (w 0x7da428c783148d 0x302a42bc00d000e 0x6f444a88dd02be 0xdec1dd4869839e))))) (q (q (q (q (w 0x22d61988c1e90eb 0x230626280d10d45 0x97246dc331077d 0x9c412e490b80d6) (w 0x33c486c37306de 0x30540d3491b8016 0x24863a287a0923f 0x249636e8b1109f1)) (q (w 0x7f2494c673128d 0x295c36f492d905e 0x26ce0a78ca09363 0x2a924dac6731291) (w 0x138c35349bf89c2 0x69c46e4aa58d46 0x11e403484449793 0x30542ae4c2188fe))) (q (q (w 0x324e079874698cf 0xef2663c3870e91 0x2daa664c29b16a2 0xfcc54448499092) (w 0x187c619861a9997 0x31cc1de4ccd87fe 0x33461228632999f 0x69a40dc7471035)) (q (w 0x2baa3bcc70b0ef2 0xa441de4cd3885a 0xefc52c86de8523 0x440038b5694b3) (w 0x127c3524cd5801a 0x187c108861a99af 0x336e0a78c0a99b3 0x337616681130621)))) (q (q (q (w 0x32aa543c2b1150d 0x2d5a655c77d0a4a 0xe5c3914cdf843e 0x338e07d8b5499c3) (w 0x339608b811f16ad 0x339e1be81771269 0x33a660f83bb116e 0x13e40a3849f0ae9)) (q (w 0x1c12675c0ef1816 0xeea568c69115a2 0x2b842ac4ced8f8a 0x156459d84f899df) (w 0x33c6253852501de 0x24922edc5bb0bb5 0x16ec598492581e2 0x24f42dc872899e7))) (q (q (w 0x33de60a855899eb 0x237444a814f1816 0x1c2267cc1c903b6 0x33be1bf815519de) (w 0x1c24427868f0ab1 0x13e43c083be99f7 0x2374292833101de 0x6f414d8937112a)) (q (w 0x33f60e981d5039e 0x237444a814f19e1 0x1922678c1c703b2 0x10b467fc5e30ca6) (w 0x2c742aa86910e0a 0x1eec3de8ae316fe 0x340414d83bc9a03 0x22dc5a8858719e2)))))) (q (q (q (q (q (w 0x24dc4a886ab19fa 0x129c59b87350e5a 0x252c424894d129e 0x3406271872099e3) (w 0x161c1c48adf0e11 0x69446e4adf8d56 0x34161d087209a07 0x19aa67accf119e9)) (q (w 0x34263288d0784ea 0x22d444a4d0b8c92 0xa6c42e81d90f8a 0x161c1c48adf0e12) (w 0x1b6a45ac6ab126e 0x1efc52b8a29199a 0xa6c44a8331077e 0x22dc0e981cf037a))) (q (q (w 0x254435585df116a 0x33d439a872d126e 0x253c678893d0b72 0x2dac4a58849129a) (w 0x32ae0778caa95bf 0x7ca666c0f109f1 0xac45504cf18062 0x2496193892499eb)) (q (w 0x31423a5c74b0db9 0x13e2686c52501de 0x2e9436e4d0f81de 0x2c3c3e288430776) (w 0x16f43944ba58ff2 0x196c3e788269a23 0x7c268ac26b1a27 0x181c348481b9036)))) (q (q (q (w 0x34660348b569a2f 0x1c1a68dca8316d5 0x2dfc58e869119fe 0xef421e87bb0f7a) (w 0x3476355838916d6 0x3e4079807f1035 0x1b540d281a70d22 0x15dc337868b028e)) (q (w 0x10f451a8b7f0e9a 0x19a43dd87c10c6a 0xdd413c8653077a 0x34744a885990e3a) (w 0x22dc68d849f09c6 0x24dc14d886b11ba 0x76c0ec81c3039e 0x23ec49c8525112a))) (q (q (w 0x176c49d894507e2 0x252c2db8849129a 0x31c5ab468b8906 0x15d4036850d1912) (w 0x1d3625886d58ae2 0x16dc49d894507e2 0x1f424047c18bb6 0x13d40a383f3034e)) (q (w 0x10f451a8b0f0aee 0x9e41de86690f76 0x25442cc871d06ea 0x24dc14d88dd1a3a) (w 0x12642db81db0386 0x346c24f8cfd116e 0x10f45b54d1f9296 0x51c691c5771a43))))) (q (q (q (q (w 0x13e43fc87831816 0xfcc5cd4d2581de 0x2e9413c84f50cd2 0x34744a885990e3a) (w 0x2edc49b829b0662 0x225469288dd0392 0x12e467e88b71a3e 0x126468d849f09c6)) (q (w 0x17843e0893d0d16 0x176c49d894507e2 0x252c2db8849129a 0x30d46478b568b33) (w 0x12e4691868b8ade 0xfc42cc85df1a36 0x253c2ed893b128a 0x166656f893f0b6e))) (q (q (w 0x346a3e0c5251981 0x2b7c49f859909be 0x176c49d894507e2 0x176e2268c3a8b33) (w 0x297256fc58719dd 0x2d5a32cc6590cae 0x213a660c17f02f6 0xbcc66a4cef8ea2)) (q (w 0x1bdc38e87210cbe 0x34764a286c517f6 0x342a2ccccf30b31 0x1aa437b4d0b887a) (w 0x161c0aa8cfa9a3f 0x53c2c3855899f7 0x1aa43558ca69a47 0xa6c46d8894994f)))) (q (q (q (w 0x236e0ea81cf126e 0x236a692c2f70d99 0xcc28848db83a6 0x1c7469287229a4f) (w 0x34a622f86489a4b 0x34ae3e1880f0ba9 0x12b266ac94519a9 0x319439147ed8fda)) (q (w 0xc445ca4d2d8afa 0x34c611986269a5f 0x34ce49a82b31265 0x16b62d585ad07e1) (w 0x192469ac5e30d2d 0x34e624f85549a6f 0x192469dc42d0aa9 0x34f647e85e7093e))) (q (q (w 0x143c28580cb0991 0x2096412865a9a7f 0x15623e4c7c903e1 0xff43094d41893e) (w 0x35161df89369a87 0x19226a3c5e71839 0xb8c35b4d498bce 0x12cc35046b78dbe)) (q (w 0x1adc36c4d4b8d82 0x35360e588948d6f 0xc526a7c6c30d45 0x12dc47e4d518436) (w 0x354e4a2893b07e2 0x34c636c8d310db9 0x335217ec2fd056d 0x5d45ab4d55875a))))))))) (q (q (q (q (q (q (q (q (w 0x16fc2b88577097e 0x1c1c13383bc9aaf 0x12f436a4d59870e 0x215438446d58b7e) (w 0x357656985d09ab7 0xfa447e4d5f8776 0x142a6b0c9451a8e 0x23f41fe8a5f084e)) (q (w 0x337e5b28cde9ac7 0x35960c284430aed 0x15e26b3c2f119a9 0xc426b4c1850886) (w 0xbc43664d6b8682 0x35be3c882169adb 0x19aa6b8c56706dd 0x1944062827507ce))) (q (q (w 0x18526b9c5e71a92 0x8826bac61d0842 0xe7c12e4d77840a 0xe5c1b84d7986e6) (w 0x1c8434e836e9af7 0x35fe3a28d6e9afb 0x2bc2656ccad0ba1 0xbdc3684d8186f6)) (q (w 0x36162c685d09b07 0xb4a6c3c4050a1d 0xdcc6c4c37105da 0x363656d81a49b17) (w 0xb2c49983270601 0xb143514d8f8562 0x5cc1b84d918d86 0x4145ab4d9384b2)))) (q (q (q (w 0x33c2634d95821e 0x10dc3fe8d978aee 0x1ff62db83eb0b2e 0x35cc6b0842d1a71) (w 0x366624f84f49a73 0x24da48dc0d11235 0x2d4461b4cc99992 0x366e1ba8708986f)) (q (w 0x24dc6648c371949 0x329612b866a986f 0x351a61bc8db186d 0x36764a28d730ac6) (w 0x19226cccb0f1b31 0xdc2652c651194a 0x36861c98d9f84ae 0x368e1f4841d1a7d))) (q (q (w 0x36961f483fd1a7d 0x33526d3c2cb061d 0x170c3944da9873e 0x168c2cf83f09b57) (w 0x19442358d068b3f 0x1e5412945a38c92 0x1cac39447958f0e 0xcfc39983c89a0f)) (q (w 0x16341bf8acc9b5b 0x184c01c8220959b 0xbac16a4daf8c2a 0x87c6d8c317062a) (w 0x144c2ea4db38232 0x36de28986f69b6b 0x2d426dcc11516ad 0x2a52673c3bd19ce))))) (q (q (q (q (w 0x14c41f84a9589be 0x1ac12d4dbb8a76 0x36f632486510cc2 0x350a6dfc6290c25) (w 0x150c1f84d438c52 0xbc43674dc18a92 0x139c2328a2a9b87 0x365e6cb85709457)) (q (w 0x3716399834d0df5 0x15d26e3c37d0775 0x2d5c25f8dc982e2 0x10e62df8d570872) (w 0x30f26e5c37d0779 0xe7c3914c3d886e 0xe6c3904dcd8cbe 0xb4a6e7c72b0d8e))) (q (q (w 0x37461b68371019a 0x2f926e9c0ef1849 0x372a6eac3e9084a 0xc5a6ebc9370536) (w 0xce437b4dd98592 0x377617b86ce9bb7 0x377e32f83af0e45 0x1a4466a85e31965)) (q (w 0x378639586a90d8e 0x1cac3908bfb1aa9 0x18ac1a186fa9aab 0x37963638cd49bc7) (w 0x379e1f483eb0b31 0x33526f4c60b0c91 0x311a1d7c3ad075e 0x340a6f5c37506b6)))) (q (q (q (w 0x2bc2681c0e7023a 0xaf466a4ded86fa 0x339418a83110436 0x22da6f7c25904ae) (w 0x37c62be85851bbe 0x15526edc6bf1bb5 0x2e0c3844c819902 0xb2c12b836c9707)) (q (w 0x37d66598dae9be7 0x161439083af116d 0x3b40d24df78afa 0x11ac23085709bf3) (w 0x16862d087f09bf7 0x12f42df8dfb1b75 0x37f623283f09bf7 0xdba6ffc3450ded))) (q (q (w 0xb143524e018596 0x37ec2d04e038d7e 0xe0c1dd45a19b76 0x95c5b983709bf7) (w 0xd3c49b8cd519d2 0x1be439983190692 0x2d42702c9510de6 0xe842d74e078396)) (q (w 0x1aec39587f10e3e 0x36a61798da89c13 0xf22460c8c10d41 0x179c6a14e0b8726) (w 0x210621688409a87 0x28a2706c06704b5 0x38462198e0f95d6 0x327267dc37f19f5)))))) (q (q (q (q (q (w 0x155264ec15f02aa 0x2c3c57184f51082 0x144c709ccb51083 0x168c1f58d969c2b) (w 0x11e43058e179a16 0x365a70cc43d18da 0x386e5158a8309be 0x184a70ec2410c61)) (q (w 0x137c5414e1f87fe 0x1f45db8bc89c43 0x24d46f78bf69c47 0xa6c6eb864d077e) (w 0x1f1423c849308ce 0x2dac40983ff0866 0x36ec29f85d11452 0x252c28989451276))) (q (q (w 0xf741fa4dd7926e 0x2dc3a38c3b0fba 0x1564013805907bb 0x37be27c84f50aaa) (w 0x17344048b0f15c6 0x19b43378e150906 0x24e46eb893d094e 0x25344a5851311f6)) (q (w 0xc421c8cc89baf 0x300c30d8a2b0926 0x28a43e283ff15d6 0x36ec21885d11026) (w 0x1cac28989451276 0x10e6399894b0dd6 0x15ec0a38cc11791 0xfcc03e84f5093e)))) (q (q (q (w 0x2f2623c847d191e 0x1e0c587843d1c36 0x1744409880916d6 0x375c49f8439127a) (w 0x1cac39986ef12a2 0x251449d85130e52 0x9d412d44399282 0x36e66dc88dc9993)) (q (w 0x2a462008a910a1d 0x34726ebc6c5055d 0x386e1f88e158b56 0x12026ebc3e91bad) (w 0x22c5ab4e258116 0x10b46404e27811a 0x2ddc71384811903 0xffc24f8d3f096a))) (q (q (w 0x120c2a789411932 0xbc5db8a4a9c53 0x2c7c3ef842e9c57 0x1a5c16f86b89c5b) (w 0x1abc5684e2f8d22 0x7c433e84890f9a 0x1f8c3e387cb0cf2 0x15642248059085e)) (q (w 0x19e649c89430aaa 0x1bdc18c834d1a89 0x19f434287050d52 0x1f1e32f871e8d5f) (w 0x20ec40c81f11c5d 0xf723e5c3df0f9e 0x16427a84f9004e 0xd34703893687bb))))) (q (q (q (q (w 0x1c1438586a90dee 0x2254223844d093a 0x146c28a851f1c5a 0x15542ac805907ba) (w 0x202c5878ae3163a 0x23ec49c89431012 0x25442ff84a71282 0x33323f1cdd50ba6)) (q (w 0xd146fa483b8a3e 0x12e47134ad18df6 0x333623e8d970ae2 0x2bac5488d1908fd) (w 0x12d47148d1987fe 0x24fc64c83ff1a7e 0x38b26a2c4391452 0x156428d851500b2))) (q (q (w 0x375657188410aaa 0xdd45a880dd05f1 0xb0c6ea88530e16 0x19ac66a8b57088e) (w 0x194c13a806704b6 0x323c30586490ca2 0x24e44a1847908fa 0xc3a6fac63512a2)) (q (w 0x1a5c49982b119be 0x1d2449a81f1063e 0xefc6e583870f1a 0x1d4c6208b1f0fa6) (w 0x19f42428685112a 0x17442e9851b0a3e 0x17fc47d89391286 0x1ffc41a88030f8a)))) (q (q (q (w 0x2b8c4298b391016 0xfc426684a70aaa 0x37d421684330882 0x18a431586e10dda) (w 0x1ccc49b89451276 0x1cac4a88635094e 0xc6437c46e19296 0x1a143548753877e)) (q (w 0x214c2e98c418e0a 0x111c6ea87bb1012 0x194432982750cd6 0x37aa6fac6350c92) (w 0x195c38581470562 0x375458e85590d2e 0x20244058ae316fe 0x375625389391286))) (q (q (w 0x1a5c05782e105f9 0xefc6e583bd09fa 0x1f1458488351c4e 0x200c3ff886b0f3a) (w 0x12342428685163e 0x174c28d85150cf2 0x37d42f18dd50ba2 0x250c23c847d07e6)) (q (w 0x254431a84a71272 0x19f462042e19296 0x1f1440588530ba6 0x15544018b3915c6) (w 0x252c37082e1085a 0x1cac4a88733126e 0xb865b585ff094e 0x95c158866b1a6d))))))) (q (q (q (q (q (q (w 0xdf449a837106de 0x111c32b870b06ea 0x16428d85151c5a 0x15542ac814707ba) (w 0x2c3c5718b7f163a 0x250c2e988091016 0x25444a588fb1272 0x320431a85ff094e)) (q (w 0xb845b58483094e 0x28a43958733126e 0x250449f8d45127a 0xb864a687290872) (w 0xbf664c84bf1a31 0x1f45db81a911b9 0x1e0c5b5843d1806 0x120c07385d31026))) (q (q (w 0xffc17e84bf0a1e 0x237217eca291932 0x13cc2bd81a91982 0x10f470b4657893e) (w 0x381418b8d328dc3 0x1a4434b86a90562 0x225432b84fd01ce 0x2c3c5bf8bc90a3e)) (q (w 0x204c40487c50f06 0x1f423c83f3191e 0x333a32bc43d08fa 0x21ac666859f16a2) (w 0x174c33e848d0d0a 0x1b842f186110cae 0x10f423c83f91c32 0x24dc4a589451276)))) (q (q (q (w 0x253439589510e66 0x254232bc2fd127a 0xedc3854bc999ce 0x25446748bc90cfe) (w 0x18a414d87529793 0x1a441f886a9092e 0x15dc24f84e108ca 0x2dfc58e8bc90af6)) (q (w 0x204c404880b0f8a 0x17ac32b84830ba6 0x2dac21e86e10bc6 0x252c49b82e105fa) (w 0x24ec394872b0e66 0x10e44a68941128a 0xbf60a38e2285c3 0x36e221cc59f0aed))) (q (q (w 0x1444073802f0352 0x1e0c5718555093e 0x1f42e888131012 0x2bac23f842d0882) (w 0xfd232bc51307fe 0x9e27c84f5004e 0x143a3a9c4a71c25 0x32641ff8d190196)) (q (w 0x1b6433d87049793 0x1974692467b8d56 0x129c6f74c4187e2 0x333622985d29983) (w 0x333e1f483f71a7d 0x1944673c06708f9 0x178c4184ce98882 0x1734544849f1012))))) (q (q (q (q (w 0x120c2118a2b1a36 0x144c51483ff15d6 0x253435589451276 0x139c7104831929e) (w 0x346e1fc84789a33 0x203458e8a570cf5 0x2f2233dc5cd1016 0x389c5bb46578cae)) (q (w 0xffc64c8d3f096a 0x23745e98c2c9a67 0x389c04783f1096a 0x1f44a2893b0926) (w 0x1444415872497a7 0x31bc5ca83750622 0x19741df8af10632 0x24dc5e9849d0536))) (q (q (w 0x25443e287830e5e 0x108c2e6867b1026 0x24ec69985131456 0x1ca4170894f128a) (w 0x195c24183ff1296 0x34de4a0893f129a 0x14b42878d951129 0x1a0c1df4d458a26)) (q (w 0x30b46378d958dbe 0x1cbc2aa8937093e 0x25443e28ae314ae 0x19ec4098809101a) (w 0x10b42208d450b9a 0x195c2418d371806 0xb844a7894107fe 0x252c4a6893f0e52)))) (q (q (q (w 0x2a445ab4c6f9452 0x35dc3354d3799d2 0x119424e864d182e 0x2ab404580670222) (w 0x14b46a2802f112a 0x1bfc418867b0a1e 0xb844a7894d1282 0x120c3948c0307fe)) (q (w 0x252c637843d15d6 0x15dc25f82fc9063 0x38aa556c43d1506 0x125c64c864d0196) (w 0x2c5c51587131576 0x174c4098783155a 0x120c60189451276 0x2542601c43d15d6))) (q (q (w 0x1ca44a08c031062 0x31da418ca2918de 0x1aac33d85d10cfa 0x1a2a637c94d1807) (w 0x10f45418577019e 0x2b2e56587088d17 0x2c5c4a88c6f1295 0x10f423c83f90d16)) (q (w 0x251449d8753127e 0x28ea3a9c93d129a 0x51c06784f51c46 0x10f45418577093e) (w 0x24d466f88949477 0x360418c8b950662 0x193414d8067077e 0x28c424b8c17116e)))))) (q (q (q (q (q (w 0x28ec58b85a50e26 0x19ec4a8872f126e 0x1e0c3e289451276 0x330449f843d1026) (w 0x17344048b0f15c6 0x23ec31a85ff0906 0x25343a9894b1272 0x20c45b68a29127a)) (q (w 0xb844a789410e52 0x12c408b8c2c85c3 0xc41f88b570442 0x11fc2138431087e) (w 0x251449d8bc915d6 0x1c2233dc23d07fe 0x109454447138d56 0x20c653685d08ea7))) (q (q (w 0x1f5a170c2e116d5 0xfa42d74a318f16 0xa7c151874898df 0xa8e41887b4853f) (w 0x6a263bc68f0601 0x31469e4cdf81f6 0x2ace16c8ab29aef 0x23f431483f914bd)) (q (w 0x10f449f8555093e 0x28a46dccd73085a 0x37564048ae305c2 0x2d5c47e84bb07e1) (w 0x251449d840307f2 0x25046ea85d09bd7 0x1f3c41e86b49bab 0x253c6ea8b6a9bdf)))) (q (q (q (w 0xfc42198d489bab 0x24ec6a18d4b018a 0x37526a1c5e7128a 0x195a6eac94f1a0e) (w 0x25142f38a5f0ea6 0x37543698b6b07fe 0x237232bc94105c2 0x339408e843f1812)) (q (w 0x35845b5475381ce 0xb8432b893f097a 0x230232bcdd50da6 0x19f41f487050d52) (w 0x214c6f585cd1512 0x2b8c21984411016 0x34e42f38d731672 0x25442a7894b128a))) (q (q (w 0x10f46b945cd96d6 0x339649f8b6b1813 0x375436986570b9a 0x1736514894105c2) (w 0x130421284271a6d 0x179c6b18a5f1512 0x2dac32bc3ff128a 0xb846ea86d31a6f)) (q (w 0xfa466584f49ac3 0x332e35088c1093e 0x187c52f83f91aed 0x332c6b1c6a90db2) (w 0x20345878ae314ae 0x1b4c49e89451012 0x2a22665c5e70a9e 0x25141f483eb1bd6))))) (q (q (q (q (w 0x332c2e84d778bce 0x109423c4ccb96d6 0x30f46a983f914be 0x1b7a61ec5e7087a) (w 0x30f45b54cd999b2 0x3584665893f187b 0xb842e68dd51282 0x31d45e445cd9452)) (q (w 0x127c31488fc9997 0x2daa6a9c55514be 0x253c4048ae31b72 0x51418c82fe9ac3) (w 0x87c01a802d1266 0x200c5ab82b10f5a 0x34f427284bb154a 0x84447e80c507e2))) (q (q (w 0x37ac52f861d0c52 0x30242198441127e 0x22545b585e71ae6 0x3584665893d0a3e) (w 0x253c28989451276 0xb9c26b8dee9813 0x332e220847c89af 0x34f626081170a19)) (q (w 0x12cc6b0c6bd0d41 0x1c2c26b87049b73 0x25046048a2889af 0x253c68385cd05c2) (w 0x1b4c69b8b6c9813 0x293e2198a4e9a6f 0x17346048d371451 0x366a170c2e11282)))) (q (q (q (w 0x10cc23c45cd8d52 0x34de52888129813 0x24cc1938cd90605 0x39c52388dd023a) (w 0x13ea66cc3ff185a 0x2b8c6604d9b87e6 0x33062e88809161e 0x214c357c6af0ba5)) (q (w 0x2ce457187c51016 0x359a6eac5551006 0x1944324830f04ea 0x1c126b3c60b0c1e) (w 0x2dfc58e869119fe 0x156267fc8091016 0x38b402c891f923e 0x1f467f85d3090a))) (q (q (w 0x1bec3548d6708f6 0x250c6f183450dee 0x145428d85c911ba 0x147c44a8dd5085a) (w 0x17fc660851316da 0x129c49c88fb0c6a 0x170449f85c5127a 0x203435740598e4e)) (q (w 0x1fcc58487c5163a 0x19e42e946af8ff2 0x1dec51a8b391012 0xfcc23d807d0352) (w 0x24cc07d86af09fa 0x22546ea842d00b2 0x33042898b6d0a3e 0x1c9c47d89390bfe)))))))) (q (q (q (q (q (q (q (w 0x24fc25385c911ba 0x18d42e2893d0b82 0x19e60ae8e2c80b3 0x120c28987e316d9) (w 0x28a433780591982 0x250447d8939128a 0x25442e0893f0e4e 0xb842e2893d129a)) (q (w 0x1665b586351296 0x35cc21684751aa5 0x17444048ae31452 0x23f2357c5c1127e) (w 0x10b43148dd5093e 0x25442f38d7315a2 0x147c44a8a291296 0x24f439386af0a26))) (q (q (w 0x2dac2e0893f0b8a 0x28a45718d388d5f 0x17444048b6b0fc7 0x24fc2e286af16da) (w 0x112433c46af8b82 0x1a9233cc5550ab2 0x25022e6c36f0b9a 0x16602c82e10d5e)) (q (w 0x1bca357c66f1981 0x95c1f88de10c52 0x22dc22383711c2a 0x57c0a787cb126a) (w 0x28a4337814718be 0x24ec5718b7f0ab2 0x1bfc49c8943128a 0x2b4631a86d31296)))) (q (q (q (w 0x1ffc41a866f0f95 0x20242e984850cf2 0x144c28d851515a2 0x24e44a186350d5e) (w 0x252c25386ff11f6 0x2db435744858da6 0x252c5b58635090a 0x121649e88fb1272)) (q (w 0x20f233cc2b10d2d 0x12144a646af8f9e 0x172446e85c50e4e 0x1552242c5c1127e) (w 0x1a8424f8c3907ba 0x18d4514866f0bce 0x17444048ae3161e 0x23ec49c86bb07bb))) (q (q (w 0x358c5144ad19296 0x252c47d893907ba 0x203452b880915c6 0x24f4568894f0ba2) (w 0x17142e08485127e 0x10cc6eb85ae87bb 0x1fc43268b33075e 0x335432f8ac10e3e)) (q (w 0x225437b8bfb0692 0x144c5b6851f0d76 0x1704393894507ba 0x16424285c5127a) (w 0x1665b5894105c2 0xb860778d8f18e1 0x51c62f815f188d 0x121628e85d487bb))))) (q (q (q (q (w 0x2ab247dc3f3108d 0x100440984810f06 0x10f42418d570baa 0x163445b857d0d16) (w 0x1642c1893f0b82 0x342a568cb6b1282 0xbc6c385eb1b7a 0x355c0bb84010902)) (q (w 0x2dac2e0843d0aee 0x22dc2be8ad10a26 0x25442c1893f0b1a 0x1202568c94100b2) (w 0x2ddc5ab8e270806 0x365c2f580cf02ea 0x2a0c21e86e10aee 0x2b445b585c10d16))) (q (q (w 0x22dc2c1893f0afa 0x25444a080590b1a 0x1e0c5878a3a95a3 0x25042ea88131012) (w 0x1642be868b0906 0x211c5304a3b8b82 0x311e10f8c60908f 0x186a630c4c31b91)) (q (w 0x26d2638c21f0806 0x160c67249b59476 0x28a402c894112a2 0x137c2644ad195a2) (w 0x2d5c0178c2d19cb 0x2bac5e4847f00d2 0x341a67fc3ff0b8a 0x4f42a64d398b8a)))) (q (q (q (w 0x108c62f8b770342 0x34cc7118e2700ba 0x171449f84410902 0x24d26a9ccff07fe) (w 0x190466c872518ca 0x2a5c54484df09d2 0x15f44a2893b0846 0x295c40987ad0f06)) (q (w 0x1714240894f101a 0x317c3924c6587fe 0x39c2718641034a 0x143c6448d3f1512) (w 0x16cc44a8c65199e 0x251449d84810866 0x204c3c18d3919fe 0x171402c857d07fe))) (q (q (w 0x317e5688941127e 0x11cc5bb84c91921 0x354c5ab8c5f1c4e 0x204c3c18d3919fe) (w 0x1642be8585116e 0x2b444a0893f0b8a 0x361c26f8a5a88e7 0x2d5c08d85b3185a)) (q (w 0x2edc24084330882 0x33fc69c847311ba 0x17141ff89451276 0xb241ee447395a2) (w 0x2aa455e89351266 0xdd41de43dd834e 0x1cbc39289370536 0x19043488d250d52)))))) (q (q (q (q (q (w 0xfc42138e1f0bc6 0x454616849f09be 0x22541ee88dd011e 0x10cc533807d1b76) (w 0x24ec5758bc908fe 0x2b4402c857d128a 0x16ce1ff85c5129a 0x24ec6328a671129)) (q (w 0x17142408433128a 0x32c64c4bb787fe 0x317e1ff85c50a1e 0x2545bb81b70a99) (w 0x317c2118bb717a6 0x1400585b31a72 0x1f143c18b7f08e6 0x22dc4a588131012))) (q (q (w 0x24fc49e80590b0a 0x24da239c94115a2 0x1a0436f8331166a 0x22541ee877d14ae) (w 0x23746dd8a67129e 0x33fc047843300fa 0x21ac5758bc908fe 0x11cc2ea83fb0906)) (q (w 0xffc4a589451276 0x2b4449f893d0b8a 0x186a239cb6b1282 0x31c61645b3846e) (w 0x36ec5db4bd3819e 0x127c22e84451932 0x1204216806d0aba 0x20243c18ae31c46)))) (q (q (q (w 0x33fc24185d51026 0xffc239814717a6 0x24fc56889451276 0x24f42e2894100b2) (w 0x23741ee8d4c88e7 0x38521eec07d011e 0x28a25dbc72b0a62 0x11046a2447388e6)) (q (w 0x34cc5db8481129e 0x25041ff8bc91a7e 0x22dc51485130b8a 0x1644a0893f0b0a) (w 0x88418586f6976f 0x2a2411e80350e56 0x184c69f850f09c6 0xffc64c8da50c3a))) (q (q (w 0x24a428985c5128a 0x11cc5db89490bda 0xc2e568893b127a 0x1cac31586e71bed) (w 0x2fdc676883888e7 0x1aa410d89370d22 0x32dc1ba83af0756 0x186c2f186410e46)) (q (w 0x24ec6e084730c26 0x161445b857d128a 0x8ec30d44738e56 0x1b1c314842b19aa) (w 0x11cc70a8d5507e2 0x251449d872b1be2 0x10ae2c288b70afa 0x1b9e30984271511))))) (q (q (q (q (w 0x2c3c35488430db1 0x187c11e80271bee 0x2c7c30e86130f26 0x310469284090c82) (w 0x24e44a189451276 0x129c2bf85810afa 0x24a64a785ff129a 0x21141de86830db1)) (q (w 0x24dc41c88330f8a 0x329c1ba83ab0d22 0x2a242f186410e46 0x15f44a2892907d2) (w 0x250402c8585116e 0x24fc4a6830b094e 0x1a0e4a7894b15a2 0x2ec15b8c9d10d5))) (q (q (w 0x1a5c1fd832b0646 0x20cc406870f0aba 0x1fcc58487c51672 0x1e4c0f880270ff2) (w 0x1f4c58f87a30f1a 0xade25389391286 0x39c15883191a5d 0x295c27c86970dbe)) (q (w 0x20244068b0f16fe 0x188c54485d50bc6 0x24dc15b84090912 0x16044a286830e5e) (w 0x252c2ff86350afe 0x10cc215894f085a 0x24fc18584a708f2 0x250402c8ad1129a)))) (q (q (q (w 0x188c62d85d48857 0x3834326470f8912 0x29a422cdf11a5a 0x250424088450cba) (w 0x11cc70d40a78e56 0x1f2c20480a708ba 0x251449d86d30e56 0x2b4437f89391286)) (q (w 0x161445b857f0b02 0x17fc31a894100b2 0xf761ee8e26814f 0x11ce58f8793004d) (w 0x2ddc1ee86830901 0x15f44a2893b1882 0x10245688585116e 0x15fc2ff8b0f08e6))) (q (q (w 0x250c49c80590b02 0x1e0c4048b7f014e 0x24fc18584a71026 0x10ac24185d5129a) (w 0x19e418846839282 0x1cbc5448b950bc6 0x188c36f83190d06 0x29c4a784730812)) (q (w 0x2dfc52b84f901ce 0x1754404880d161e 0x250c4a2842b0906 0x15fc2c08ad11272) (w 0xc2c253894100b2 0x252c2ff893f129a 0xdd41d58c6a814f 0x1cbc15b89368857))))))) (q (q (q (q (q (w 0x11f4216842b0e42 0x1f2c36c83dd0d52 0x1224340868510d6 0x210c2ea83fb0906) (w 0x1f143c18833101a 0x1fe43f98b09161e 0x250c05383f309ea 0x160437f857d1272)) (q (w 0x1642c288b70afe 0x253418584a71282 0x17fc5688635127e 0x31f441b40a79296) (w 0xf763e58473056f 0x37dc33cc6a90d29 0xc54188821b0562 0x3ec44a8933068a))) (q (q (w 0x2dfc27c80e701de 0x12242ea8809161e 0x24e44a186d307ba 0x129c2bf85810dfe) (w 0x37da1eec5ff0c6a 0x1b7c35483191aa2 0x3ec207870f1266 0x13e427a847301ce)) (q (w 0x20244068b0f14ae 0x15fc2c089391286 0x10ac39046838bfe 0x20cc34886850d52) (w 0x1fe43f981f10f8a 0x122458f84730f1a 0xf744a786830baa 0x29c39385c911ba)))) (q (q (q (w 0x15f449c89431296 0x161445b857f0b02 0xc2c253894100b2 0x2b4431a893f129a) (w 0x29e5b58a290bfe 0xf76315834f0df5 0x1cac6f88de51bed 0x250402c83dd16d6)) (q (w 0x147c44a8a290e56 0x13c4053851316da 0x2b444a0893f0616 0x20246da8d86814f) (w 0x2ab45ab8a35005e 0x12fc2bb848100ca 0x1a2c541843d0906 0x170402c857d1282))) (q (q (w 0x340c110430b87fe 0x15d46168bd7028e 0xbf4240442b8b82 0x12fc1f8843115da) (w 0x251449d842b0962 0x120217ec3ff0b82 0x10c45768b5700ca 0x317c28783f1006a)) (q (w 0x20242ea85130e9a 0x120c21282fd146a 0x387c30e867b047a 0x24ec1ff830b0bda) (w 0x1642be8941128a 0xbf656880a70b82 0x144c5b6872b1a39 0x250421e8a3b1b2e))))) (q (q (q (w 0x29c2e080590afa 0x29e17e893d15a2 0x2daa17ec3f91b7d 0xfc2053ca29014e) (w 0x350c32b430b88ce 0x184c11e8cd48857 0x1a841fc8d7505e2 0x195e2f388fd0d4e)) (q (w 0x179c3f882fd0189 0x1adc34085d48cf7 0x2c3c41e880d1086 0x11ce23987cf1612) (w 0x102438780c51741 0x127c33d894f08e6 0x252c215893d0cae 0x15f449c89430bfe))) (q (q (w 0x15fc2c0868d0dfe 0x250449f80591be2 0x1c3e5148ad1014e 0x1a0c2ea848908e5) (w 0x195c33d849f129e 0x15f449c89430bfe 0x15fc2c0868d0dfe 0x2b44053894b1be2)) (q (w 0x2374514894100b2 0x1c3c2e285c9127a 0xd0c37a4473927e 0x11cc5b544898c56) (w 0x19ec2158b6c88e7 0x2b44053847316d6 0x195e4a080590afa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(19,103375185313602399407587400),(30,84629271881429188815798289),(44,15033139246),(83,16242180142),(98,1094505017351143470),(127,1157564208898793578),(248,194620672491619),(249,873790146729820294),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(254,14905419600110310195234),(255,873791246241448070),(256,873793445264703622),(257,873797843311214726),(263,107214464712872),(267,10847144907794660253702),(272,100066833784966),(273,126455112851590),(282,125732122414916735919767560),(297,10994736874783114616842),(301,102266125508746),(302,128654404575370),(328,175933739245628),(333,105562780868657),(335,123616834470152191827386402),(337,36574286124867380446683161),(342,12886352016),(343,77380440032889742756085960),(347,3039575),(348,11289920813158069854226),(349,11289920815357093109778),(360,837769598330101906),(361,1089971177462849682),(362,1089973376486105234),(368,51513386207505097440408281991918903321),(382,136904701657289),(389,8744783628215627874498),(471,1139514620849135662),(476,11806479192865622130736),(485,80273610948675),(494,9445854489054595588249),(495,14794739153262386675778),(506,1468229558448218118),(509,1585329197751664657),(515,569519823360473813782172385414),(533,76473524266718039067254830),(535,1486246156249423882),(538,8966176090542729732160),(540,564567761377705758646892470426),(546,1053962173263995018),(569,1153044664539611182),(578,1585333595798167632),(580,9445854496202427916457),(598,12470512451469814947858),(599,12470512453668838203410),(610,981902380739747986),(611,1089988771796639890),(612,1089990970819895442),(613,1089990970954113170),(619,517249969341432039186687935647780430217282),(643,1103484725191131290),(672,9187505493132019597506),(674,134702725243050),(716,123708749971502),(719,8412710713539151020189),(720,626472924476817990714052501698),(721,1135036313882042570),(726,9335079443521531822237),(728,1135030266232520860),(729,1044962120431968425),(742,940907879848905379600898433116),(747,36574286124867379909812249),(749,32947139632030936394186758),(754,1621353595046060072),(756,128658297348290),(757,16242229475),(758,133056612294850),(759,15705358563),(784,15436611648),(787,13282160193960348811304),(791,136355080093896),(792,128108541313192),(793,136355079848104),(811,9445773420413415276590),(812,20771479616325677961960456857401491490),(813,13429734148749316948012),(818,138554371817676),(819,138554371817644),(820,130307833036972),(821,138554371571884),(828,1666466560019677234),(837,8670969634721743110190),(854,13872496542212319518776),(855,13761721485134651785282),(858,13724918087124272185396),(859,931043344219167655751412547668),(860,13724936103172250435636),(870,1117027414004367540),(871,1135041812513849524),(872,1135043461982617780),(874,8966108532151884111918),(880,76171255918323485575438550),(883,9150625517433354133702),(905,14020088512500852293692),(909,9335110971469111836861),(924,14351864145614343323654),(925,8486502190684971319430),(926,14499438098204019736582),(927,14647012050793696149510),(928,14315123789751604543522),(929,2312442300355490579888528234397714),(930,14942159955973048975366),(931,15089733908562725388294),(932,15089887040847405711394),(933,37783396497491139636985912),(935,3514655),(936,3547451),(937,601705055714242907994843709486),(938,3318025),(942,3481873),(943,3547409),(946,1441214007528063023),(948,3449113),(949,3514649),(950,3547417),(952,3350811),(953,3416349),(954,3514653),(955,3547421),(956,37782916774041236120223758),(960,2810177),(961,3547423),(962,14499591230488700059682),(963,14647165183078376472610),(964,14794739135668052885538),(965,14499591248083033849922),(966,3187043),(967,9445872513350522044600),(969,3187015),(970,2150183021712667094620374800023562),(971,3350827),(972,3481903),(973,3547439),(974,3186995),(977,3350835),(978,29319845722911877269700630),(979,3039543),(980,2066283061724846407694),(982,3547447),(983,3383611),(984,3416379),(986,13872496542762679066649),(988,80273610948709),(992,4464634531227604844569),(994,3547457),(995,9445872510601205874861),(996,262474119626695508612178575426),(998,14647165200672710262850),(999,14942313105852063088706),(1000,711649014735487006),(1001,15052993570294320398402),(1002,1035908187906162790),(1004,2031736),(1005,999913479774462087),(1007,3187019),(1008,1089951383434608754),(1009,1022614643927039393172862754862),(1011,981870488190722141),(1014,2312442308819152052944432278290450),(1016,1139547611231781084),(1018,188572754477144),(1019,16980386014),(1021,11584965138294637936671),(1022,8929282601297611768013),(1024,3514715),(1026,12876277769596593307714),(1027,80273610948720),(1031,3514721),(1032,702641815480746012),(1034,1116972981198831736),(1035,1053922586415644778),(1037,262474119589653374185372729350),(1041,3383659),(1042,14610325769466728251436),(1044,8412728725739308417174),(1045,136355885244595),(1046,1917040),(1047,122408203798455938494070850),(1048,207264452149336),(1049,3416435),(1050,3449203),(1053,12618009843415447429145),(1056,1022605575506972634848449716306),(1059,549705224510091980677318918166),(1060,133605763907630),(1063,11585118278274758623261),(1064,1950108670390165526),(1066,209463475404888),(1067,68915929865480813025755282),(1068,102816753819802),(1071,1049465172316979367),(1076,86446497844394330404905006),(1082,1441187618846343197),(1097,684627416971264024),(1102,2028448957264014187361744988487686),(1107,1026937277300359313),(1114,4564017567580107924412777885974557),(1120,9003105606939157643476),(1133,11806929603410055274542),(1149,122055320805447),(1152,819735405792378934),(1154,837749804301860922),(1156,864771402066083904),(1157,128654404575387),(1158,1053945129088532618),(1160,963869287847886934),(1162,981864992377716826),(1164,1008886590141939808),(1165,128657021952147),(1167,3394610782210705539086),(1168,11326598117525976858630),(1170,36574286084332234618626073),(1174,20106601897586841678289148997976522786),(1176,1135006073687965820),(1209,8412728729038447321282),(1218,8929061886975671803965),(1235,963850593868234838),(1237,707150362641645626),(1240,1896081970556502072),(1241,10551947485560401289245),(1242,8265127689971028385838),(1247,133605831188693),(1251,1134987379708313724),(1300,230),(1301,1026942225639678146),(1302,1950108670390165518),(1303,122059348320398),(1304,12064621030353373036610),(1305,999886538786652299),(1306,3383583),(1307,2629919),(1308,176473696845846),(1310,9150621011627119288416),(1311,157786428866640),(1312,9150593972441799458873),(1313,157784281153584),(1314,1117015863091658841),(1315,1288079525166702614),(1316,86447346669393529881427990),(1317,770202407363797126),(1318,846779546229465235),(1319,1058467971981254798),(1320,238048629948464),(1321,157784281120816),(1322,102816283074587),(1323,3449209),(1324,4464580488581832179760),(1325,9150593986187708997784),(1326,2028448957264014187371642338213922),(1327,1094503917638443206),(1328,3579064711049407315990),(1329,15436873824),(1330,3088671),(1331,8412692696941886718105),(1332,29319808829436924258410518),(1333,11437445235497895346198),(1334,3088737),(1335,8486150848330982481935),(1336,1094477526137757846),(1337,1711502556964552764),(1338,2892063),(1339,194065882857486),(1340,1094475876802961555),(1341,10551947485560669921311),(1342,10604044318),(1343,36573843362457421347078166),(1344,1753174),(1345,129207382008018),(1346,15839617219),(1347,100615380738099),(1348,9150625517433353994438),(1349,1589837196700614712),(1350,188580270710872),(1351,8966117539901095993546),(1352,999917878962159751),(1353,1121529911972389045),(1354,1026940026213769419),(1355,68916963049800270660255886),(1356,702623118883528763),(1357,15436562490),(1358,15436824666),(1359,1094478076094898346),(1360,101167352135703),(1361,1572928),(1362,133605831123122),(1363,1884267),(1364,1288079525166702606),(1365,761200153763561526),(1367,1040440377856114857),(1368,8965991420966902775942),(1369,282280554205729115229634494482),(1370,8191322743262911086734),(1371,11437526296992653131814),(1372,1135043461982617785),(1373,999917328803635350),(1374,1288059732078305294),(1375,837771247731761298),(1376,1153060609203740843),(1377,1445688469694529562),(1378,8191291226311789510790),(1379,1139547611231568050),(1380,2398346971950243561486),(1381,1589839395723903036),(1382,4612172460518827057181),(1383,1139513522008596634),(1384,16913268782),(1385,2892097),(1386,176478126571600),(1387,3449143),(1388,1896046233139855382),(1389,157786428899408),(1390,3121473),(1391,4612208486017445355549),(1392,3121499),(1393,3383643),(1394,2892123),(1395,2842939),(1396,2580767),(1397,127008023118026),(1398,139102919434394),(1399,8966117539351138853062),(1400,3579082729848245289008),(1401,1026944424327389378),(1402,878304192523108507),(1403,122060556427459),(1404,3383607),(1405,4464634531777360658488),(1406,2629943),(1407,1445686270402805782),(1408,1414228693312036890),(1409,2810167),(1410,1292563883072208918),(1411,140754468774108),(1412,3449175),(1413,2810143),(1414,3247018808625449877526),(1415,3383639),(1416,3088727),(1417,2547999),(1418,7896026205551691227270),(1419,9335079443522806939842),(1420,9150593984536427307062),(1421,2892119),(1422,3416445),(1423,14315123807345938333762),(1424,140754468774076),(1425,120960977617035),(1426,9445602263284059619501),(1427,133606032556210),(1428,103366643826827),(1429,8191340759860443791502),(1430,122060220686486),(1431,1139547611231699122),(1432,16711950558),(1433,1094504467595583658),(1434,16980361409),(1435,2097377),(1436,3416411),(1437,2842967),(1438,1544785255830536218),(1439,1094503917571162290),(1440,12765664863547799822362),(1441,1035945575462789254),(1442,3247018808625449844750),(1443,1597543),(1444,118211594076295),(1445,15704768542),(1446,1134992872366907451),(1447,8486340029205837258813),(1448,1134992872366907438),(1449,15503745190),(1450,2398328957551734079502),(1451,80273610948654),(1452,116560246309013),(1453,8265123215508995563547),(1454,16309330130),(1455,1917031),(1456,869297544702107818),(1457,140754200338616),(1458,842274297670213779),(1459,1008921229120831632),(1460,8265141263449455722638),(1461,234),(1462,1117010361842343982),(1463,15705309280),(1464,9298167939323382202461),(1465,129206173802669),(1466,138554371612844),(1467,123159598211216),(1468,1040453573673074823),(1469,1116994424628682904),(1470,1441187618644942865),(1471,3383667),(1472,3039553),(1473,4612208486566060326968),(1474,1094477526070509718),(1475,2028404384168011861222355525255174),(1476,14020088509751603503133),(1477,9298275992726473170974),(1478,1860017436120989718),(1479,999913476620140679),(1480,13651153631026661179442),(1481,1116976274834137143),(1483,11585073224686030372890),(1484,129207784136843),(1485,1058467972921213070),(1486,129207784038539),(1487,1441218405574565936),(1489,9039913523944877555868),(1490,849304247537269564589394632760),(1491,626466576841461225469628711106),(1492,8191340775256492564627),(1493,9445872497403912167603),(1494,1153060605445185629),(1495,11585073225236054728730),(1496,1103514963975757970),(1497,986391134678106271),(1498,122060489121946),(1500,1693481561116835896),(1501,1040455772025438313),(1502,9445872510600199282875),(1503,9664208945),(1504,79169199677487),(1505,1157548814192132238),(1506,9150449786876590481433),(1507,91819892490375),(1508,8523395679932775006254),(1509,123709488177302),(1510,1094495120404332698),(1511,1040453574143328398),(1512,68917073748282960657318082),(1513,127008022683795),(1514,7084252354570109820987),(1516,8412710712439907877058),(1517,15101313233),(1518,999919527894032538),(1519,8412728726839155589314),(1520,100616656593031),(1521,9150449853405299318936),(1522,633901471628318969762189869268),(1523,8412728729038447247554),(1524,13872496542762007986201),(1525,113643639274792352479641625),(1526,8670996651920387014850),(1527,126456253702278),(1528,1035928531555762310),(1529,1094477526070542490),(1530,1153060608667254845),(1532,1058467972921295046),(1533,1153058410180837545),(1534,999917328870744214),(1535,819734300642762767),(1536,1292581477406097430),(1537,37783396492999085485949016),(1538,157786428899416),(1539,3579082729845963309078),(1540,1058467972183072966),(1541,1288077324264357913),(1542,11585118260681431556122),(1543,1094498968359362743),(1544,133056142303399),(1545,828762948898046099),(1546,2842911),(1547,127007620407462),(1548,1099011915513651410),(1549,1292566082363932698),(1550,76171477315282266889027794),(1551,1441220604597829661),(1552,8634076145474074149062),(1553,986391685037965471),(1554,3579064714900986707990),(1555,3579064711049407315982),(1556,1288061931101593622),(1557,3579060201952221806617),(1558,127008023134358),(1559,12765709902292852490266),(1560,9482639867718797721756),(1561,8191291226312393605264),(1562,122059750596747),(1563,96723363741598960986234926),(1564,3579082731499056414746),(1565,32039338462675541940060166),(1566,9335147003014977118254),(1567,1099011914909311159),(1569,79724189958174),(1570,129207784259723),(1571,127008761110663),(1572,1396214294534086678),(1573,1292563883072307222),(1574,2066283061724846440470),(1575,188568324718606),(1576,3247018815222519611406),(1577,3247018808627060531226),(1578,8966176068551893532811),(1579,1585333595798208537),(1580,29319698144468880494641177),(1582,4612208495364301086808),(1583,127008090284179),(1584,8966117539901095518355),(1585,2097371),(1587,1292583126337929242),(1588,157240564899862),(1590,69521425946094587610726594),(1591,8265136760399987286172),(1592,127558852468871),(1593,1445724207111176252),(1594,193528073035868),(1595,93696068076206599713513494),(1596,15101313217),(1597,16711925953),(1598,3514711),(1599,73450914385104509913620614),(1600,7489814993673575350352),(1601,68009973379528992255787142),(1602,8191340772507713495179),(1603,37782510945687009954824221),(1605,122059347337287),(1606,8265082709507608944793),(1607,122059750981767),(1609,1012661248707141040212998701062),(1610,11437373169657520209951),(1611,8265082709507608666255),(1612,1040453574210543826),(1613,1157548814192165006),(1615,1035929081647349928),(1616,1288077325875011610),(1617,9445800442560935297229),(1618,9298217483320551882939),(1620,2515308503280075497729613917339700),(1621,10588976081698453446681),(1622,3579082729849721864214),(1623,869295345343209638),(1624,950360688727310483),(1625,9445854489055267061929),(1626,226505905635416),(1628,8670983146620136890578),(1629,1044962122311065769),(1630,1121523315976364201),(1631,1121529913046130869),(1632,19109802627395240610011181250073083938),(1633,101167352135815),(1634,9445854496201421365431),(1635,1012672734756945604285477224482),(1636,130304611541130),(1637,1058467972182556811),(1638,1585326998728441933),(1639,8929224050653963935945),(1640,136355079848121),(1641,127008023117899),(1643,134156727500883),(1645,10551947485558790660121),(1646,1094475876803010707),(1647,1288077325875011598),(1648,9445872506202152771771),(1649,26296534905579585715560462),(1650,1089990971155439762),(1651,999913480042930315),(1652,1058470172145877131),(1653,6937292253254843064848256382263321),(1655,15975443367817631907869),(1656,873790146729861258),(1657,2040033),(1658,101167351095319),(1659,1292583676697788442),(1660,557131351743828314525192798237),(1661,940939013525403965817992208413),(1662,68007870175959719034372142),(1664,9445872497405590134972),(1666,9445872510600199233693),(1667,16980582622),(1668,9298226495469085360330),(1669,1135036313882026188),(1670,4464503924087350042638),(1671,12617969311018800898073),(1672,17181712543),(1673,2271899778577775247328590166507564),(1674,2271899778577775247328590166507581),(1675,13651113095330674655303),(1676,129207314882773),(1677,1040453573673566409),(1679,1153058408301527157),(1680,1794251),(1681,12765709898993713274909),(1683,8191322758105713991815),(1684,1062978719844114637),(1685,176478126538832),(1688,931039717331005828323848421448),(1690,1666456664415027250),(1691,194068164837424),(1693,1558357077675171922),(1694,8966117537701804040339),(1695,73148203422957272563351750),(1696,1558361475721682970),(1699,623996742166823858302160109778),(1700,1094504467595583690),(1701,1139544311555875029),(1703,1139544311555596466),(1704,1040432681274646678),(1708,14020966716627279683629),(1709,4612208489316651565116),(1710,176478126571608),(1711,3579082729848245289016),(1712,1121529913046376658),(1714,8670969634721742938251),(1716,8670960626972128403595),(1717,824256599686324374),(1718,1117027414004367539),(1719,14905428604010761609222),(1720,8154447280511064170674),(1722,127008761258150),(1723,74962366992199751994261550),(1724,76473192018134937227182218),(1725,1139516821147566234),(1726,633901773638313853795610091674),(1727,2068969201561778894192116961984518),(1728,29319845722916825340444701),(1729,1135043461982617789),(1730,1585335794821431325),(1731,8523395679932774531207),(1732,73146911988722182323912850),(1733,8929066404872709161106),(1734,3579082725447916797974),(1736,1139544311555645621),(1737,1058449279075721355),(1738,113650833504979999760326712),(1739,73148203431966121018425546),(1740,1860102650487038022),(1741,1540340479873966102),(1742,5111781311830621047207447798382638),(1743,1058449279075852442),(1744,1058452027854921882),(1745,73148203422957272563327177),(1746,73148535482366097423524041),(1747,1094477526137757862),(1748,9334903784443359854638),(1749,17181663391),(1750,1121502422705299632),(1751,1044962122311057576),(1752,8929061901822569136274),(1753,73148535320217265558929543),(1755,1153058410180575321),(1756,1121529913046393045),(1757,9187505488733838868674),(1758,8670987640872774353051),(1760,9187505488733100589209),(1761,1135041812513849523),(1762,1121523865061171353),(1763,1441220604597854264),(1765,1441220604597854256),(1766,9445872505652396908717),(1767,1139547609687875765),(1768,8929070911221921120426),(1769,29319698144468883111927833),(1771,77380587629360330569351381),(1772,842273746773524627),(1773,9445854495651665469621),(1774,1135041812513849533),(1775,9445872505652396794013),(1777,9445854489054595702953),(1779,15101239342),(1780,8707921676811948867783),(1782,37782510945687009954848816),(1783,2434178864865468816033824912195636),(1785,8966176069101918019757),(1787,633901773674973092083867017262),(1788,1288059732078313497),(1789,1441220604597829685),(1790,8412710709691464351938),(1791,9445854496201421283481),(1792,1094478076094898330),(1793,1121529911972421813),(1796,5132066197314388150353245138157755),(1797,9445602263284059603117),(1799,14430109898),(1800,129207046373581),(1806,128108541313201),(1807,127558852821207),(1810,999910181239398539),(1811,80274080784430),(1814,262473514573386303199385239562),(1815,921139219441970303187357958226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574920,get4 s2574920 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574920 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ee35d8bfb1bed 0x19ec5b685c50cad 0x2b44053893f0a26 0x28a44a0847300b2) (w 0x195e1f5866888e7 0x1c9c053842b16d5 0x3522215cad108e6 0xfa46bb80c50882)) (q (w 0x18d42f380ff1182 0x29c2158b6b0e56 0x10ae5148ad108e6 0x46c017884711b9) (w 0x30b45e980e716ae 0x1ed2239c14707fe 0x237449981a514ca 0x144408d80e70ea6))) (q (q (w 0x1aa406683f716ae 0x352c35086a70a9a 0x299c44a84730bd2 0x2a0c4a78431028e) (w 0x16842b88b230aea 0x24ec36a84bd0a26 0x1642be8941128a 0x10ac2e08ad1014e)) (q (w 0x29c61e8ad088e7 0x10aa2d0c42b0b82 0x24f42d08947136a 0x9e41d8442b88e6) (w 0xebc1a4834d1b52 0x2fec37b88950e42 0x147c35d87f10e56 0x10ac49e851316da)))) (q (q (q (w 0x250456880a708e6 0x13e202cc0590afa 0x129c27a40a7894e 0xec659b8058875f) (w 0x162215c6ab15f5 0x10cc5b5447383a6 0x11fc20f85990b43 0x379c57985bb08fa)) (q (w 0x17a649d894500b2 0x19ee07784a718a1 0x2f7c341ce1116d5 0x379c579867b127a) (w 0x144c49d894500b2 0x308452f8a288dab 0x21241f38427083e 0x17a403e86d5129a))) (q (q (w 0x379c57985bb127e 0x225449d894500b2 0xfdc5488ac48bd3 0x1c3e2d0847c8dab) (w 0x2a2423c84330bd9 0x2f2449e474d87ce 0x1aac36e8a290a4a 0x25146f38af30b76)) (q (w 0x1cc44a783311276 0x1d4e02c8735126e 0x24d40a385510b99 0x21a460582e1093e) (w 0x212436a893d19fa 0x2c7452b8753129a 0x1ef43df8a3515f2 0x236c46e88950f76))))) (q (q (q (q (w 0x24fc2ee81bd039e 0x25146f38af30b76 0x252c23989511276 0x1641d88731129e) (w 0x166c3458b6a85c3 0x379c57985bb05c2 0xb8649d894500b2 0x16ec51483ff0e99)) (q (w 0x251402c8de715e6 0x16429b8bdf1276 0x11ce346893b128a 0x2efc38785e91885) (w 0x1aac4a785410a8e 0x214c5a88709077a 0x33e442089370f76 0x144c239893d094e))) (q (q (w 0x1646f38af30b76 0x24fc2c3893b128a 0x173617088b712a2 0xb842da845f1c1d) (w 0x379c57985cd0bc2 0x1642dd893b128a 0x17a657383608bbb 0x22d44a78de917c9)) (q (w 0x328c346894b16d6 0x117c1f38c6d08f2 0x2bcc2e685e10b6a 0x16ec49d89451bce) (w 0x24fc2c384a719f2 0x177449e88b712a2 0x11e22dac2e100b2 0x166420f85cd9a42)))) (q (q (q (w 0x1643fe8b6a8bbb 0x2bcc2dd85dd0d1a 0x24ec4a280591bce 0x1732239c5b508e6) (w 0x165c2cc8a2907f2 0x379c57984730bc2 0x16d42dd893b128a 0x22d449f447380b2)) (q (w 0xb8439a894b116e 0x1642398731129e 0xfe42f5447392a2 0x165c23c85a30b32) (w 0x11cc5b5868b087a 0x379c57985bb0d1a 0x11ce49d894500b2 0x28a22ccc0ef0351))) (q (q (w 0x1f8c4a445b59b3a 0x1ef458e870b0caa 0x24fc2c38c370f76 0x11cc4a688b712a2) (w 0x2d44398894f1296 0x1641d88735126e 0x16d434542e185c2 0x25146f38af30b76)) (q (w 0xec417087311276 0x2dac239894d00b2 0xec63968b3685c3 0x1bda02cc05905c2) (w 0x1b1c39042e18d8e 0x16d607687a888e7 0x1bea2e6c0d1098d 0x33dc65045dd8696)))))) (q (q (q (q (q (w 0x13a43674655894e 0x1b562c68d5a8d17 0x1ea387c5e70d45 0x5542ac446388c6) (w 0x1d4e34d864e8e9b 0x19aa3e5c5e71511 0x1c3638686d10416 0x1f8e01a80cb03e5)) (q (w 0x22e23fec4010a1d 0x160c2c2896f0742 0x21162c18dec9083 0x211e4b3866d12d1) (w 0x24cc424c67112d1 0x22562c68c8690d3 0x22d61c4858d15e1 0x25a246dc33112d9))) (q (q (w 0x163457888fd8532 0xa944b449298712 0x24d61bd83bc9267 0x24ee2c18ad51b95) (w 0x1c2a4a1c5e70ca1 0x137c54b494586fe 0x251e5a484010a1e 0x35e39c876101ad)) (q (w 0x19624a4c80f07f5 0xdca311c6230c4a 0x120c647462584b2 0x55c0ad87469297) (w 0x26d61958dfa929f 0xe0c1dd82e30e11 0xa4c14a874085c7 0xdf45618dca9477)))) (q (q (q (w 0x5640ae874494cb 0x174c5728556955b 0x16a42d383f095a3 0x16146c045a78bc2) (w 0xddc19483ba8b53 0xa4c14a81fc95ab 0x2d5e0c0857a96a3 0x258c008800d1201)) (q (w 0x2e860bb8370972b 0x2e525dbc5851871 0x17044ae4b95800e 0x13a426f86a09793) (w 0x2f962e08bf897af 0x291a5fbc5e717ad 0x13125fcc4a71802 0x119c3264c2189be))) (q (q (w 0xebc2538b3c986f 0x30f62e28728967b 0x2f42620c5830ba1 0x1aac5654bd189ce) (w 0x15dc06785709597 0x2d160778b449887 0x13d262dc37d0855 0xdb259dc55d1676)) (q (w 0x1abc35b4c65858a 0x1ade4b18b948d5f 0x34224b1c2cf06dd 0x1a8a5cacd490bce) (w 0xdb2635c2c50d7e 0x69a636c371019a 0xfe41f84c89829e 0x23423f4c9195da))))) (q (q (q (q (w 0x2c5c2ba4c9d8802 0x329e17882d29947 0x32de28587e30a1d 0x187430f821114fd) (w 0x2b0c1de4cd58c26 0x2bfe57f83be99b3 0x2462676cce50a1d 0x3240fb4cf98236)) (q (w 0x15dc2708dfc99fb 0x107620e8cff8af6 0x1a9c35082f105a1 0x11fc54a850e9a07) (w 0x342625e86a6952b 0x12f435082f10d4d 0x347416886a69a3b 0xc8457f4d1d897a))) (q (q (w 0x187411e822095ff 0x137c2874d218c26 0x27c2692c4011692 0x33243244d2d8532) (w 0x109c30d4cc98ca2 0x227c08a88929a5f 0x34e61ff861c9a67 0x1076240841d08f9)) (q (w 0x34826a1c3fd07e1 0x10f43284d4587fe 0x8e416a83109a9b 0x354e6d88223040e) (w 0x1c7c6aac46b0b5d 0x1a8c1b38d578e42 0x359e15986949ac7 0x28226b9c6530c99)))) (q (q (q (w 0xa6457f4d7796c6 0x363e15982fe9b03 0x17dc2fc8e1f13f5 0x2f3c54a8c2c9b3b) (w 0x1d5c03a4a9587fe 0x1c646ee40758e7e 0x1d5e13c866a8e33 0x36a601880330c39)) (q (w 0x33226dac3fd0a1d 0x35e41b7447788ee 0x35ce1258d729af3 0x321426384e10aed) (w 0xc00581269b7f 0x375660b849c9b93 0x342c2d18dbd0aed 0xc3c08c8cfc9b7b))) (q (q (w 0x13842634ddd862a 0x16746808ca29bc3 0x1d2a680cbb507d2 0x2de23a5c6ab0a5a) (w 0xfe46974de58126 0x379e1c38a5c9a5f 0x64a6f4c4211685 0xb4206ac15101aa)) (q (w 0x117c176864f06ca 0x54632e871d0e3e 0x1c7c2b183650c9d 0x15a4394464f8e3a) (w 0x1ca42af87208ad3 0x2afc2b4865106ca 0x36ec21388c10dea 0x3440a883d907e2))))))) (q (q (q (q (q (q (w 0x1cac35d86a30d42 0x14e41a84deb97ae 0x193c1cb88c11c12 0x17ec6bb82d10e3e) (w 0x2f5c6f5820d0412 0x1a8406881510da6 0x54639586bb0d46 0x215c32f839f0e3d)) (q (w 0x1bcc55f82eb0bf2 0x54439586f717f6 0x1a8c35083d901a2 0x118432841518d76) (w 0x3ec27c420d8c96 0x23cc0a688d08c9f 0x17044604deb9306 0x2f5c350872909fe))) (q (q (w 0x274465088f289ff 0x19c44ce4ded92d2 0x37b458982fe9be3 0x314108867112d2) (w 0x7dc20185c90c3a 0xac41b8814700da 0x192c13c86510632 0x8341f88db9055e)) (q (w 0x2fec175885704ae 0x1a8c06886f7157e 0x13fc37985f907b2 0x1ea2062c7290d42) (w 0x15a44604b1381f6 0x3141f48c3d0d42 0x215c55f82570ca2 0x17e45fd86f705d6)))) (q (q (q (w 0xf6406884ff0de6 0xdc2062c6a30d42 0x13fe106864b0eae 0x1f822b4c72f19c1) (w 0x1d5e502800d000e 0x25f400680071209 0x33862538c38957f 0x7d255fc011157d)) (q (w 0x5f41b84db9841e 0x159427084c89bdb 0x1c00687d09beb 0x37de476801111da) (w 0x37ee38f84eb0d99 0x444844dfd8e46 0x38164cb8007001a 0x381e3518aa51571))) (q (q (w 0x382608081790369 0x1b7256fc6ab15bd 0x5f448448319062 0x9c41b74e0d82f2) (w 0x3442bd4e0f86e6 0x384e201803a9c23 0x185270ac5e70c39 0xbcc1b64e178bce)) (q (w 0x197c6fd8dcc9c33 0xe7c6e84dfb873e 0x388627084c49c37 0x3862711c65f0c95) (w 0x161446b4e1985d6 0x14b44504e298b06 0x160c61c4e2b93ca 0x317c3788e1e9c63))))) (q (q (q (q (w 0x38d625a83f09c67 0x38a4462858d13cd 0x222c35588869c6f 0x38ee35d871e9c73) (w 0x19a23fac7f5014d 0x1aa466b466988d6 0x38f6352899e99af 0x1c825b8ce3716e1)) (q (w 0x23ba334c71f0cd2 0x217a53ec21f14fa 0x217e37a86f7084e 0x38fe325806f0c91) (w 0x1514720c06b06dd 0x2e82721c2f105ee 0xe5c1e44ba18742 0x391e03681869c8b))) (q (q (w 0x3926363839b0e3d 0x15d2725c34b1c89 0x109c3194e4d82ee 0x1bc637882451c9f) (w 0x23a246ec67111b9 0x394e2e88e518b06 0x3956213841f14bd 0x23ca46ec8dd11e5)) (q (w 0x18cc6d74e578ce2 0x14944924e59840a 0x396e3768314924b 0xdc272ec43d08f9) (w 0x2db44a04e5f8726 0x3986212863296db 0x35da731c33f0df5 0x228a732c9eb0a3a)))) (q (q (q (w 0x27d2733c51d0a4a 0x399e73388ad0a3e 0x274c4e5852d113d 0x147c4544e699cce) (w 0x32416a4e6b93de 0x1a5a736c315061e 0xade25380a7056e 0x39be28986fb1cd1)) (q (w 0x1b7a3cbc7970fc9 0x1aa417c4e71864a 0xd7c38480d30562 0x1dcc3d88b1d0326) (w 0x14d45e840d386fe 0xf9c1f5854a8a6b 0x17b61ed85ec97a3 0x1c623f1c3d90fc5))) (q (q (w 0x33c6fa471989d6 0x118e03184629beb 0x2ad2577c5bf15dd 0x17145e74ab58b8e) (w 0x37962e48de4979f 0x3912731c7331cc5 0x1cac7244e458e5e 0x38ee3958e3a9c93)) (q (w 0x327264cc5c51931 0x4442b4c9d8b8a 0x34962e28d2490af 0x2a426d1c4231b45) (w 0x17146674a918b8a 0x37ee1058dfa999f 0x1fb260ecb5d1839 0xfbc6eb47ed87a2)))))) (q (q (q (q (q (w 0x36ce0028db29baf 0x374a6f7c5f51bdd 0xf3c7164dd38a3e 0x2a562e28a949c5b) (w 0x324267fcbb519fd 0xfbc6804c9187aa 0x217e5b1885e9a03 0x188a32cc5f30cb1)) (q (w 0x244a346238be2 0x10762e0841c928f 0x49609280050251 0x3312094c20f10ad) (w 0x16ec65c48578e66 0x331629d8cce9973 0x1b82667c72b1bad 0x17144a346e18b82))) (q (q (w 0x1cfc3ac8088928f 0x25f64be8abe9baf 0x2afe55286d10d45 0x1072693c02f1a4d) (w 0x2dec1e44e73887a 0x3c009890896f7 0xb5400282229ceb 0x39e617683109cef)) (q (w 0x22f273dc02f0629 0x35d43194e7d837a 0x1aac36a4e7f8c2a 0x83433546d586fe) (w 0x4440a4e818c96 0x3a0e5048007001a 0x3a1600184410e75 0x272a743c43f0839)))) (q (q (q (w 0x3a264f989d7014e 0x1c22745c0c70311 0xdba570cd2315c2 0x82c5b0890b9216) (w 0x4441884e8d8722 0x3a461658e069d1f 0x3a4e55f821b0bdd 0xdb274ac2cb1b4e)) (q (w 0xdc0914e9784ea 0x28143558a0c9d33 0x1aac3ab4e9b9412 0x340088815138e) (w 0x7e274dce9b000e 0x17dc003800d0022 0x3a7e15e81289d3b 0x34750c01103e5))) (q (q (w 0x1aac50e4ea3841e 0x1e243db4ea59442 0xdc403681888f13 0x3bc05347b798da) (w 0x60c708836e98db 0xf5c1f18ca49c23 0x17042bd4ea787b6 0x52c0a487469d53)) (q (w 0x3aae07587468297 0x1bda642c4431909 0xdc2756cb1d14e6 0x3abe1b98e9f073a) (w 0x3ac615382a91d3d 0xdae1ca816f06d5 0xc52759c0c706e5 0xd41884eb5806e))))) (q (q (q (q (w 0xc4275bc2cb1b4e 0x3ae601a82191d3e 0x37ea14fc29f0fa5 0x107c5ec4dfb8e5e) (w 0x2f662868511165a 0xe4c12b8a9f1bf5 0x3aee1ba836c9bf7 0x1b3275ec525014d)) (q (w 0x195e3348dfd0cae 0x195a366c4050c35 0xfcc5dd4ebf85ea 0x159e2b387b69777) (w 0x39ea760c10d0289 0x108c37d4e7b8062 0x151c0914ec3884a 0xaf43674ec58a6e))) (q (q (w 0x9dc3254ec78596 0x45c188464b9d02 0xc5410d8e9e9d93 0x140c0914ecb8622) (w 0x8dc73183150272 0xdbc6d68e9f0482 0x156466b87088a07 0x2b2e56585d099af)) (q (w 0x3b3637a868b0df5 0x1b62767c34b0c56 0x188e32c86230a42 0xc9c29280f114fd) (w 0x29fe15983008cb3 0x3b4619c83431d39 0x30fa769c39b06dd 0x46c6994ed58a0e)))) (q (q (q (w 0x444494d3389e2 0x229400388a5001a 0x106428a8a5c9127 0x174c22c82690462) (w 0x27c1de83bf0baa 0x1d743dd8809013a 0x205a134c77f146a 0x27f4008800d000e)) (q (w 0x4400381f48833 0xcec74e8abe8ebb 0x19d450749fd867e 0x5344624ed78cee) (w 0x3b6e0d38aa91db3 0x260276ec6bb0de9 0x57c76c4edf8cea 0x3b861cb836c9db3))) (q (q (w 0x1c7a771c6770fa9 0x19dc4fd4ee5872e 0x3ec076889e93f7 0x24642c289149dcf) (w 0x1c48c4ee99022 0x22c2775c00d0022 0x22ea776c15502be 0x3bc4ba4eef829e)) (q (w 0x256a778c89911c2 0x256e773889701de 0x1d5a4f5c9eb1dd5 0x20c5544ee78022) (w 0x2f745ec85749dd7 0xc0a5ecc5bf097a 0x33f42864bdd81f6 0x388e12b8e2299fb)))))))) (q (q (q (q (q (q (q (w 0x3bce74886e5187d 0xf0419a8df313f9 0x3bd637286a493fb 0x1eec77bc2990779) (w 0xeea77cca3513e2 0xf1473d4efb8642 0x3bf608c8727036a 0x1772236c46d0cd5)) (q (w 0x27c22eec7330c56 0x3c064a08eff8ce2 0xbdc7218a4d03e5 0xbd41878311006a) (w 0xa241814f0385e2 0x1df43d88ad706c2 0x17244754f058ef6 0xa5c0418b549e0f))) (q (q (w 0x359e2538d669e13 0x20fa785c66d13e1 0xb7c15c86b50f46 0x36de3548db68f47) (w 0x1bca786c7090ba2 0x2672379c5fd0bf2 0xb4214dcbc10536 0xf9460e4f0f8016)) (q (w 0x2a7a60ec3db07b2 0x2b82788c39304aa 0x1a92570c3890b0e 0x1cbc7724f138596) (w 0x344064850c9dcb 0x82c5f14f158e4e 0x17a62f4855a97c7 0x69a72ec5c11cb9)))) (q (q (q (w 0x209c32d4f178106 0x3c6e2c487ce9e33 0x1f4a663c383198d 0x151278ec58b0b12) (w 0x369c55f87e304b2 0x30fc1658c0f14e2 0x162c78d4a719d22 0x3c7e33889d09e37)) (q (w 0xc52666cccd0e09 0x3c8e10f8f21821a 0x2de2792c68d1cd9 0x160c2e94f27811a) (w 0x3cae21e8c429e53 0x323a796c43f0fc5 0x99c6894f2f887a 0x1c2c26784490826))) (q (q (w 0x214c2ac85d30ba2 0x1ecc3d78801101e 0x57c53283610bd2 0x1bda267c37d0b06) (w 0x1e1c41245e98a8e 0x2096219864c8f0f 0x3cc63538aa50989 0x335e58e8b3919ad)) (q (w 0x3cce1d183a71221 0xc02794c48d1e51 0x104c44e4f358642 0x13426e80b10042) (w 0x17442e9870908aa 0x6540c981a7034a 0x1dd43a7880f10a6 0x16341af87b30f5e))))) (q (q (q (q (w 0x363222ac37f029a 0x3bea79bc15f0b06 0x3ce66fc8a350f76 0x1d3279dcaf30bc1) (w 0x134c35c4f3d8b0a 0x2eae1768baa8d73 0x2eba79fc6bb0e41 0x33a27a0c7bb0f5e)) (q (w 0x160c3844f4396ea 0x3d1e3c681f09e8b 0x1ae434b4f498e82 0x1e3441f81f10d26) (w 0xc7c18d87410e92 0x3d2e2f381508d73 0x3d3604380850e89 0x239a7a7c0d105a1))) (q (q (w 0x57c66b4f5192b6 0x18040f84f538b06 0x107240cc8190c6e 0x3d563288b9d00d6) (w 0x2c060af8b011ea5 0x3d4e13782770c99 0xd841ae80bb1565 0x291c67a835e9567)) (q (w 0xef43dd8a350f5e 0xbcc38f4cf582be 0x109c70e4f5785ea 0x32ea70ec78f1dba) (w 0xb046a74cbb848a 0x1bea7adc5e71eb3 0x3d761a286290a92 0x3d7e17682f3061d)))) (q (q (q (w 0x3d862c18c051dd5 0x116c028826d00e9 0xd8438580e901d6 0x1d4458e8c29032a) (w 0x204c40587830eee 0x235a028c14d06fe 0x283a03ac8d30d56 0xeea075caa716be)) (q (w 0x17240f24a0f8646 0x248649082ba96bf 0x29c02981590102 0x328466f831d060a) (w 0x26444aa8bdd01f6 0x1e0c483898b11c6 0x202458788130f5a 0x289c2c189e49ec7))) (q (q (w 0xb601681449ecb 0xc8c1df82a511e5 0x3d9e2e089e4854b 0x28d440485d10b06) (w 0x289c4b688f719be 0x3dae2c18c049ed3 0x3ca450f4f6d99be 0xa740fe4f6f93ca)) (q (w 0xeec1de831b063e 0x1d2415082689ee3 0x3c6c7b883870706 0x20243dd85d31e3a) (w 0x394a7b9ccdf146a 0x1f0c51a880f19be 0xa5c5cf4e538f76 0x238c7b68990973f)))))) (q (q (q (q (q (w 0x21247b6ce53173e 0x3dd62e088df0106 0x238c2c18d5d173d 0x17047b6808311d2) (w 0x338a7b6cf751abb 0x338e14b83230106 0x3db44d1896f11f2 0x23dc0418f689edb)) (q (w 0xc7c6f34f699eda 0x2d5456484870636 0x20c6f3c0fb1ee6 0x268451388f7052e) (w 0x2c644e08a071256 0x3da428e851b0a2a 0x6dc7b6c4f100b2 0x129c34a4f7396be))) (q (q (w 0x1dc405e81649eeb 0x1f4c03f8ca10c9e 0x160c24589a911d2 0x17542f884d90b16) (w 0x203c36f86dd0ba2 0x394c51a8b0f14ae 0xefc3dd87bf0f86 0x187c73844d98646)) (q (w 0x26643c8861b042e 0x5641f986090e8a 0x328427d807f0102 0x2c3c52b821119be) (w 0x20244068f630f06 0x3ec2c185d11026 0x241c4c588e31322 0x2ab40fe44d989b2)))) (q (q (q (w 0x394e2c189e08c3f 0xa3a738c5d107f6 0xdc418a824b0422 0x6a41ba814701ce) (w 0x1e6c3c183bd034e 0x204c738479b8f8a 0x3dde02c82970f36 0x3de63ea8673102d)) (q (w 0x3ddc7bdc08300b1 0x267a7bbc5c111ba 0x19dc1888cc10596 0x6a402c80e70cea) (w 0x204c3c1898b120e 0x3df64c885830ba2 0x3df47bfc083126d 0x3dde7bb85c111c6))) (q (q (w 0x28827bec2970f35 0x1e6c4098f8187f6 0x23e402c8083052e 0x39c27bbcf771346) (w 0x14747b74e718b82 0x20c3cd85c11026 0x147447b8059052e 0x14744d08a271edf)) (q (w 0x2d7c0db8f731eee 0xeec38185d09ee7 0x1eec4048f838dba 0x3e163be8a3514ae) (w 0x203c3dd88431f05 0x321a7c1c7ab15f2 0x6dc2e1886316e2 0x1acc15d4c879116))))) (q (q (q (q (w 0xdd43cf842b15f6 0xac405d836f0002 0xc040a380530046 0x3ec66f8ca117ba) (w 0x3e147c18c8710ca 0x21cc1ab886d0646 0x1474438888b10ce 0xb2c2f38f309f0f)) (q (w 0x220c4408cc1110e 0x21e42c186750cee 0x3e26433887309e2 0x2d947c5c86b0b82) (w 0x222428e8f871f1b 0x1627b9cf731116 0x20c5b64f699ed2 0x3db62e48f6c96db))) (q (q (w 0x3db47c3cf871111 0x1c9c63189e09edb 0x1f0c4078e709f1f 0xc6402c8297077e) (w 0x340f983169ce3 0x3a7c1078011000e 0x28844a487c29f23 0x39c402c8297077e)) (q (w 0x682738c3190a3a 0x3e567578f9384e6 0x1eec51a81a7028e 0x16414b8083077e) (w 0x282447b8e83073a 0x28260f283191ce2 0x26427cac39d1f29 0x51c0bb81a71ed6)))) (q (q (q (w 0x147402c80831f2a 0x238c4d189a11c0a 0x17240f28a09132e 0x3db419b83410276) (w 0x3e244354a099ee6 0x7947ca816f02ee 0x21c47c8851d190e 0x282443f888b1112)) (q (w 0x4ec7b68341066e 0x21ae7b98319026e 0x32842e881910775 0x2be43a7880f0f76) (w 0x19b446841918f56 0x9c41d9487f919e 0x2882504c36f06e6 0x1eec36f83bf0d12))) (q (q (w 0x29843be8a3514ae 0x17044f34689834a 0x3ec344814f190f 0x25bc46b88f90646) (w 0x3d9e4d98f669edb 0x26cc7b9c5c11321 0x16342e888130f06 0x268445e89550a3a)) (q (w 0x22e27cbc8e31346 0x592494c51d1252 0x6a27ccc73f0ede 0x3e147c18bdd051a) (w 0x1474494832301f6 0x22c419188949253 0x24a628e892911be 0x3d327b6c51d1eda))))))) (q (q (q (q (q (q (w 0x1e0c66f8ca10292 0x174418d881316a2 0x3e0e2c688b5112a 0x2d443e784530e15) (w 0x174c60f8f9b8636 0x2c743dd8809077a 0x14547b3877b146a 0x16341c48f830a36)) (q (w 0x289c46a896d11ee 0x3db44e08a071256 0x6fc0e58f9700b2 0x39c6344f6790d6) (w 0x96433a88ce98d3 0x2f841d9881106e2 0x23427b6c207040a 0x3e0e02c8af10532))) (q (q (w 0x1a4c3828637119d 0x3a7c469807504ae 0xdc41b782b10596 0x2dfc58e8f8306ea) (w 0x232c2e888091016 0x3e762e08b709f07 0x1645b28f6d1f06 0x231467088d29edb)) (q (w 0x39c18885c10596 0x17444098783034a 0x3db428e81471f3a 0x2e1a7b6c51d1162) (w 0xf4435289271406 0x2140438149093e 0xbdc0d481a509f2 0xc44504836f01ce)))) (q (q (q (w 0x3e7e1658a1c9f07 0x4343e8825911e1 0x3e7c18883731f06 0x1d145a84f8396ca) (w 0x249c50189bd16a3 0x39c07983110596 0x69c0d28085010e 0x19d47c1814711ba)) (q (w 0x1e0c5878b1d0e26 0xcac40988091016 0x174414c82950526 0x16341c488b5112a) (w 0xa5628e80591eda 0x13e4493c49f1e25 0xc4450480e71e06 0x2d427b6c2cb183a))) (q (q (w 0x2bc404280870292 0xb5c1ba81a9034a 0xc44504836f01ce 0x3e0e13a837096a3) (w 0xdc41d9844116e5 0x17ac27f4f9f84b2 0xc5474f821f04ae 0x3e7c4e3810d17c2)) (q (w 0x2d4415e86751436 0x20243c18b0f1eda 0x1645b285d11026 0x24bc5068a0b138a) (w 0x14747ce88f911ae 0x33845124b51852a 0xc442e082cb13ce 0x204c3c181a501ce))))) (q (q (q (q (w 0x2d440a38f9d0ba2 0xa5628e829511f2 0x9645a8c6751431 0xc441b9810d03e6) (w 0x3db64e18b65061e 0xc5410f86771425 0x3e7c5a84fa1821a 0x3db415e8fa1102a)) (q (w 0x6fc14a805916ca 0x335c3bd4f6d8396 0x39c0c281a513ca 0x369c75b831103e6) (w 0x3e860a389c30596 0x17c3dd82910159 0x205451a848300ca 0x4d408681a51b1a))) (q (q (w 0x51c0df88f701ce 0x19443398a188523 0x87c2b68a130bd6 0x69a2b6c8150312) (w 0x1e0c1de8673850e 0x129c69188030f8a 0xda42b6818513ca 0x288c1488311062a)) (q (w 0xe247b681471f42 0x289c46a88f70b1a 0x6fc0e58059052a 0x127c71e429196ca) (w 0xbdc1ba84f90e26 0xc44504836f01ce 0x18047a442959346 0xe341c586370466)))) (q (q (q (w 0x2e2436e86930db2 0xb2c4cf86ab0e26 0x2dfc48389950562 0x295c4058b1d1012) (w 0x8ce2c685d1101a 0x8cc1888c690529 0x202458788130f06 0x14742e8880b163a)) (q (w 0x26844d188bd0b1a 0x3d9c14888e3052b 0x15b643581bf0396 0x147444a8929116d) (w 0x95c5b548158632 0x10ac1ba8371116f 0x225450482cb11a6 0x92c02a863e9253))) (q (q (w 0x2a7c46787450bc6 0x37cc0fe82cb1c0e 0xdd4380822f00ea 0xefc4da86df0dba) (w 0x1f144118a570776 0xc644098809101a 0x97c45988c9117e 0x18fe7ce85d080eb)) (q (w 0x69c07c80f300ea 0x3e444948147034a 0x22c440a8341066e 0xc6444a8f851196) (w 0x348c4c840758a3a 0x267c789849f0ad6 0x295c36e86a90d56 0x2824404880d15c6)))))) (q (q (q (q (q (w 0x163411983370ba2 0x1d447188bd1f2e 0x282203ac51d0632 0x51c158823390b2) (w 0x3ec0c886890602 0x235c4d1851d0632 0x205633a8a1a8e03 0x24a612b882380b2)) (q (w 0x1f141dd837506e2 0x2e264d1863f1026 0x8bc0fe8f4d12a1 0xefc0d386df0702) (w 0x1f143c18a570776 0x282c4e28813101a 0x3cc31f825f125e 0x3e445c481470d12))) (q (q (w 0x1c044b78341066e 0x268c50688d711f2 0x1d618c851d00ea 0x174c385867d143d) (w 0x1ef43e18b1d101e 0x307c2c68389045f 0x1d44d08a2711aa 0x6fc2b68319026e)) (q (w 0x193a1c0c86b0396 0x1aa458786a5093e 0xeec57d89f30f76 0x23ac1b783750856) (w 0xe1c1508b868adb 0xeec1df89b5017a 0x31f43dd8ca10c9e 0x2be403f80810e9e)))) (q (q (q (w 0xac41808b130f56 0x26b448b89e90ada 0x337a344c8eb01f6 0xeec3dd8a3516da) (w 0x1c06278836f06ea 0xe1c150861f13ad 0xeec1df89b50b82 0x2043a787bb1942)) (q (w 0xc0458987ab15f2 0x3ec4d6891713d2 0x1c04344461f91d6 0x27dc30f82b111d6) (w 0x2e7c02c461f93ea 0x51c6508a350f76 0x27d44af8a410c3e 0x3b5a30fc99311d6))) (q (q (w 0x24644a0821b04b2 0xd045f08b65061e 0xdbc1cc839d13d6 0x17044eb468986e6) (w 0x2dfc380c695094e 0x27420b804090d7 0x3cc3a2804f0136 0x1d540d381a901f2)) (q (w 0xedc0fe8f7b009f 0x214c389809b870e 0x27a4096886b0eb6 0x1aac15889ad122e) (w 0xcac34482cb13e6 0x21ac421409d865e 0xef434389f095f7 0x214c3dd89930e0e))))) (q (q (q (q (w 0x21ac3ad809b0d0f 0x26b448b89e9025a 0xb2c4f986ab0562 0xcac43d88eb0d12) (w 0x26e4fa8993065e 0x1d043c68f0b03e1 0x1a1c34983870c02 0x26c3bd8a351066)) (q (w 0x1b7436c832b065e 0xac448b89e915f6 0x1a2416589f30d56 0x24b204dc9f51326) (w 0x1c1c1de845704ce 0xcae3dd89b510a6 0x116404080410141 0x1d54417804f08a2))) (q (q (w 0xcac1c383b703fa 0x27a4096832f013a 0x1d6c29089ad122e 0x1aac43587bb136a) (w 0x1a2415882cb13e6 0x1045be80588083 0x1aac158886b0f76 0x10634482cb13e6)) (q (w 0x1043bd88330e01 0xb2c4f986ab0136 0x21ec4fa86890562 0x1064c981b711d6) (w 0x13e34a879b1071 0x1aac25382970106 0x3adc15889f31282 0x69a04dc10d0622)))) (q (q (q (w 0x20c5be809d946e 0x275c04d83191282 0x5cc0b781771232 0x23ac30f8041028e) (w 0x27dc4fa8993036e 0xc42020c38110f6 0x2d7a04dca0910b2 0x164438940418082)) (q (w 0x145c29082bb0fa6 0x28242b6879f05ae 0x5240a582b10002 0xc040298023028e) (w 0x2c7466f8ca117ba 0x1eec3de8a3515f2 0x257c52080fb183e 0x26b448b89e906ae))) (q (q (w 0x231c1c488eb13ea 0x2dba000c9f71326 0xc44086820304b2 0x2d944d78a0906e6) (w 0x163c31189f08143 0x26d43848707065e 0x1eec4218853183e 0xb2c4f986ab10d6)) (q (w 0x245c05081498562 0x264c4638389135a 0x20bc40c40a193ee 0x164434987070db6) (w 0x27cc38986ab0856 0xb2c5bf8b1d14ae 0x1eec3de87bf0562 0xc6419b8c1f1412))))))))) (q (q (q (q (q (q (q (q (w 0xe244d689e90142 0x2864fb8993118e 0x1c4c0a5ccd713e5 0x61458e8b7113ae) (w 0x4340d289190ef6 0x51c4fb831101ce 0x26b448b814916ca 0x5264fb88c70712)) (q (w 0x1acc358804d01ad 0xe245c181950326 0x3e7460f87bd0ee6 0x51c4d68917025a) (w 0x3e407988c713ee 0x1eec51a81a5034e 0x51c0a48319183e 0x231c47580010142))) (q (q (w 0x27dc02081cb037e 0x61c0899313ea 0x337c020c28700b1 0x144c4348af1009b) (w 0x25a2050c7270dee 0xef42e98685009a 0x217442d87c5101e 0x28605086a90e12)) (q (w 0x12bc0b287710fdd 0x2ec53540d7817a 0x1dc43c9816507ea 0x1c1c2f987d3163e) (w 0x1041de87bd163a 0x146c1e680251bde 0x14c06b864f09fa 0x3ec18d8cdf1942)))) (q (q (q (w 0x162c2c485831792 0x1b4c57c8b0f0142 0x5262e0887881af 0x17545e48cdf0132) (w 0x134499886c8133 0x35c026c7bb077a 0x2c743938f0c81af 0xcae51a88090ef6)) (q (w 0xe0678d892303f9 0x115e38385f304ce 0x1a141e8840b1bde 0x162c2ea864f09f6) (w 0x13f222cc0fb0b12 0xe04257c3cd07a2 0x1c1c2f982670cfe 0x144c28d86f70d52))) (q (q (w 0x2f2407d831b08b2 0xef4115832b0b06 0x2c7458487bb1012 0x35c3bd877d146a) (w 0xc1206bc6d30e4e 0x1dbc39f81ef03d6 0x14c01284ab02ca 0x328432784af09f6)) (q (w 0x2c3c5e480fb19be 0x2641de438195f2 0x2661c087bb1012 0x59425580bb0d29) (w 0x1c1c2f987cd0ede 0x1041de87bd163a 0x337c65084af00a6 0x2c3c5bf8bc901f6))))) (q (q (q (q (w 0x146c37b86a9009a 0x16242c180990a26 0x35c39380a10b16 0xa430483f4809b) (w 0x1a3c58f83050f26 0x1a1420584570bea 0x162c2ea864f09f6 0x26607d84af0b12)) (q (w 0x1d2431b81ef0d25 0x99c33f8f1d1a26 0x1bdc35487070be6 0x12bc04c85130a36) (w 0x2f2411580fb0636 0x162c2c48583077a 0x2b5c58487bb1012 0x28d41958833163a))) (q (q (w 0x35c026877b0efa 0x2ec7cc404d8e4e 0x12bc02981eb0046 0x337c6508bdd0602) (w 0x2842c18bc901f6 0x1eec51a8af9161e 0x162026c04d0776 0x2ec49040998506)) (q (w 0x20c0a440d783de 0xa0e14b805882cb 0xd5c1b783750099 0x131c2bc4381831e) (w 0x278c37b84630a86 0xb1417882c30342 0x1c9c105839901be 0x11660b2805888af)))) (q (q (q (w 0x63c026c3570099 0x366c23d45178396 0x15b607d88688a43 0x28a228bc5170001) (w 0x163e393858b87ba 0x15e43eb89d90f09 0x182424f846307ea 0x17540d0840b0052)) (q (w 0x144c09e84fb09f2 0x202418281eb0b1e 0x1df451a8ad71612 0x89407d81cb19be) (w 0x180633689e08b23 0xac40e584590b21 0x11663938b630252 0x163c51a85131969))) (q (q (w 0x11a4290459199be 0x118c030807b161e 0x4f42e881a11012 0x164403e858f0a26) (w 0x72c09484590b06 0xdc4000872716c6 0x27646f3445981f6 0x102c2c4858310f2)) (q (w 0x13ec2e885d503d6 0x2c244048305095e 0x337c3be8a3515ae 0x12ac34a452181f6) (w 0x1c0c22b89a91f32 0x174402981eb0b06 0x20cc4048ca1060a 0x1fcc58787830f5a)))))) (q (q (q (q (q (w 0x11ec1f984fb0ff2 0x5c5df852100fa 0x11a426382030af2 0x1ec289854307c6) (w 0x68437b846300c2 0x37c16282f10586 0x1c9c1ab84f108b2 0xac40e5818f0002)) (q (w 0xdd41b88383070e 0x72c1c088b701f6 0x145c1ba83710002 0xb0e12b884681bf) (w 0x1f4a06fc0df10d1 0xe0628d8515090e 0x17442ea848b1e39 0x163c3a4851308af))) (q (q (w 0x27644898007044a 0x2d8c1ab89ab10f2 0x3cc222cc1770e4e 0x129c2c787571d3a) (w 0x160c2e885590a26 0x5bc0a384f108b2 0xe1c1c188b702ee 0x2ce40c7836d009a)) (q (w 0x12bc51a88090ef6 0x51c650877d1612 0xa1402c404d81f6 0x12ae7408b6a88b3) (w 0x131e39386f70d36 0x145478e8ccd0fa5 0x145435a85178a36 0x27643a4883f08ae)))) (q (q (q (w 0x17cc52e458990f2 0x146c28a8def0e0a 0x30bc2e885d30892 0xef41c385890b06) (w 0x7ac114831b08b2 0xb4c18283010d1a 0x5bc369804d0562 0x1dec58e8b3902ee)) (q (w 0x28d440487bb15ae 0x32843be8b09095e 0x26aa026c0fb028e 0x160c1f9807d0076) (w 0x5042e884fb0a42 0x84422c85130272 0xac417883050dee 0x5dc0e5872706ae))) (q (q (w 0x1df45848ad701f6 0x51c6508a351012 0xc7c15083be8a43 0x1d2428b84568543) (w 0x21e44ec89130542 0x18e433e8d128b13 0x146c28a85f30c3f 0x17442e987050892)) (q (w 0x35642c48583185e 0x148417c86a90b13 0x6640cb81770396 0x1eec3bd8b1d1672) (w 0x2c242578a351012 0x3ec0a38ca10efa 0x6640e5804d05ae 0xb5e31c8d12809b))))) (q (q (q (q (w 0x30bc2ac87050942 0x122c2468b39163a 0x6946c6877b090e 0xe1c19545218b06) (w 0x14862c181a50a42 0x406f804d10d1 0x37e12b8b4a809b 0x2372311c67500b1)) (q (w 0x3282026c1b7009a 0x174231bc0fb1896 0x69433fc55909e6 0x1f0c51a8ae3101e) (w 0x160c14183bf0f76 0xac431b886d12ba 0x37bc2c44687828e 0x156425782e3094e))) (q (q (w 0x2c7458487bb1012 0x1df451a84871672 0x3ec6508d8d0ef6 0x16262c185150a36) (w 0xefa161c2c30d6d 0x2b5c3dd8bdd08b2 0xb0c650877d146a 0x51c343836d0d13)) (q (w 0x2e32343c1770332 0xeec35b87bb01f6 0x1ea349c375073a 0x9cc030812907da) (w 0xac434983710342 0x121c2fa87d284e7 0x174c5c1851b0a2a 0x1d642c180890ba2)))) (q (q (q (w 0xa343a3873f1f32 0xd5c34480bb00a6 0xeec3e1880f03de 0x337c5ee84af0046) (w 0x3ec51a8af9161e 0x1a4c1dd86b70f76 0xdcc1b78375073a 0x2260c7868704e6)) (q (w 0x2b8c407867f0601 0xefc3dd87c315f2 0x37c1b682830562 0x51c0bb88e90b06) (w 0x3e4c1b840bb873a 0x237c6fb839d0176 0xd3c09d808910ca 0x402683190692))) (q (q (w 0xe3a026c1cb036e 0x28c41fa40898f12 0x122c2bf86090177 0x29842e884fb088e) (w 0xb4a1c7c5131b82 0xe3c37b82f1098e 0x97c00b80090e4e 0xa0c18d83bd0112)) (q (w 0xac41b48637060a 0x283450589c506ae 0x2c2456b80fb125e 0x1eec15088090efa) (w 0x25bc0a38ca1146a 0x1f3c3d082ba8507 0x122c2bf84a90636 0x193c2238bdd060a))))))) (q (q (q (q (q (q (w 0xe3c0538a610ba2 0x1c2c785131b82 0x282c4e283571252 0x5c00480fb141a) (w 0x20243be8b0915ae 0x1f2200bcca1146a 0x14542c086070c76 0x157434884fd0a36)) (q (w 0x289425380a70ab2 0x5c17c86a90d7e 0x282c4e2828306da 0x1dec4198b3901f6) (w 0x51c650877d1612 0xb6c044401792de 0x18dc1df83bb053a 0x1eec15080170632))) (q (q (w 0x32844e389e7146a 0x5bc0bb81970332 0x63c1ab814702e6 0x72c445892f1416) (w 0x5e4b781b711f2 0x1eec18284590779 0x2263be8a3515ae 0x337a0ccc08312a1)) (q (w 0xdc41ba81990112 0xe3a044c2b101f6 0x13ec2e880290aa2 0x2c2440483050c9e) (w 0x3ec3be8a3515ae 0x123451041998a26 0x1f423d83f3184a 0xf8c234819919be)))) (q (q (q (w 0x684030846300f6 0x4a42c78513027a 0x283450589c51252 0x23e407d81cb1116) (w 0x2241b282b1036e 0x6dc47c81cb1116 0x2c3c4048f808113 0x1bdc25385130c9e)) (q (w 0x22416282f1144a 0x23e40e5888b0e4e 0x121c3e74089836e 0x3dc42ea84a10816) (w 0x1eec404864f09f6 0x3ec3be8a351612 0x193c2a885d08333 0x1eec3e18b0f101e))) (q (q (w 0x32840408aad1ee2 0x163a0ccc19919be 0x24c40cc82838a26 0xdbc1ba8399073a) (w 0x282c4e289e70112 0x23e40e5888b125e 0x13400b896f036e 0xdba044c5c10002)) (q (w 0x4ec1398931073a 0x22418c8349069e 0x402688f9002e 0x277200bc1b70396) (w 0xc5402c821f0cee 0x1365b28915021a 0x121c5018def0a41 0x128425384f30a36))))) (q (q (q (q (w 0x15642e885d3079e 0x2ce44048383185e 0x1b4c3bd8a350656 0x3dec0d340898b06) (w 0x224026413b828e 0x4ec1658147068a 0x144c0168314809b 0x13400a8f8d021a)) (q (w 0x1482016c34516ca 0x26ac1e587b90d52 0x4e408686f7002a 0x65c016831101ce) (w 0xd5c0a3817302ee 0xd145b281cb0e4e 0x8f47ca8e9e802b 0x1bd409c813d062a))) (q (q (w 0x1c9c1a28b630dee 0x2f847ca8006805b 0xdc403081a0809b 0x59458e8f4480c3) (w 0x2efc1de8ac90f7a 0x8f418a80e700b2 0x1841ba839d1d3e 0x38437d804d03ee)) (q (w 0x1aa4763868b07ca 0x72c16582bd005a 0xd145b2872716c6 0x8f40068db88113) (w 0xe7409c810d0df6 0xdbc188830f0732 0x2d8c00a808906e6 0x41a28b650e4e)))) (q (q (q (w 0x29f418a4015802e 0x2d940b987d1021a 0x4f63158a288113 0x1f44030839d1bee) (w 0x1a2c07086fb009a 0xb2c15e802d1d8e 0x2d943938b63036e 0x8f437d4199868a)) (q (w 0xe7409c8df704e7 0xdbc188830f0732 0x1c9c00a80890332 0x400b8345036e) (w 0x87c33b8a14802b 0x271c086831500b2 0x2261a28b6502e6 0x1640ccc0831591))) (q (q (w 0x8f418a8bbf01ce 0x1841ba839d1d3e 0x38437d804d138e 0xaf40168ec70d16) (w 0x2d943938b630596 0x23e40e5888b068a 0x9cc498429d836e 0xc3c1cc839d0272)) (q (w 0x22414e836f0622 0x1c9c00b8345002a 0x1af45ac40158002 0x5e39386f7028a) (w 0x22606685c10311 0x1bdc34d865116d5 0x1e0c65042738e4e 0x144c2e8881310d2)))))) (q (q (q (q (q (w 0x9ce1698273053b 0x2b4305864b0ccd 0x124c203847b08de 0x1bd42a481411b82) (w 0x9cc10582f10dee 0x614036805f16e2 0x224001800f00ca 0x7940a38369019a)) (q (w 0x1c9c5b181af002a 0x1a142e940898002 0x1f144078969077a 0xcac42e885b1942) (w 0x50635286a90e12 0x129c5708db71871 0x328445c896b12ba 0x1bda139c7270656))) (q (q (w 0x3cc40a08c210d32 0x51c139872709e2 0xe3c0678140871f 0x17040a38b7104e6) (w 0x5120a0c36d06ea 0x22dc0088045053a 0x231214ec72716c6 0xe2445c88d30caa)) (q (w 0x30414e438f84e6 0x51c5b88189018e 0xcac050429d80d6 0x5042e0829c8143) (w 0x380c0678c208283 0x15141ba86f704e6 0x51c39384f106da 0x33c701838e84e7)))) (q (q (q (w 0x2dc4139806b0312 0x2240a085c1028e 0x6bc00a81e50002 0x123c33889508113) (w 0x156c224878b0fd2 0x51c0a0ca0b138a 0x2892139c9e7012e 0x1454139429d9682)) (q (w 0x2dc46c685d10a36 0x20243bd8b3901f6 0x51c4b78ca1146a 0x16414c8a2084e7) (w 0x2242e082728797 0x2260d7801503ca 0x2b8c0d284f31a45 0x225460f87bb146a))) (q (q (w 0x1e1a139c8b912ba 0x135c11386850c72 0x11245ee84af1166 0xe1c1c1851b185e) (w 0xeec2e888c9118a 0x1eec4048c1f077e 0x2ce458e8ad71612 0x36343bd877d146a)) (q (w 0x2dc413980fb1942 0x307c5a088c4879f 0x1dec51a8b390f76 0x2dc413983cf1942) (w 0x51c36985c104e7 0x1eec1e583be879f 0xf3c4b78ca1146a 0x51c00080890632))))) (q (q (q (q (w 0x2260d788dd002a 0xe1c2f987490a2d 0x1dec58e832b0e0a 0x174428986f70d52) (w 0xf2e3938a351012 0x2824158830503d6 0x174428986f70d7e 0x2b5c5848809095e)) (q (w 0x1df451a831f0636 0x1c9c650838f04e6 0x9ce5b880fb0da6 0x19d44668b33119d) (w 0xecc13c80590cee 0x3d3402c438f86e2 0x22cc46488bf03fa 0xf3e12b887e8767))) (q (q (w 0x16441c383830765 0x2d8c09480a1044a 0xb141c783cf0e4e 0x127c2898cac871f) (w 0x1c9c35f8e030dee 0x23140ac838e8767 0xe3e07d83b31412 0xe3c234c3890141)) (q (w 0x2342139c27316e2 0xc7c663438f8ce2 0x214c18087090a2e 0x20dc5bf87ad101e) (w 0x2822237c6951072 0x1aa423782b10a0e 0x129c3fa85130dee 0x232445988d3118a)))) (q (q (q (w 0x3ec2348727117e 0x2242e08b7104e6 0x9ce4348001002a 0xdd409483cf06e1) (w 0x1eec60f83bb1196 0xac407d830115f2 0x1c2c33e896888d3 0x1f0c58e880f0ba6)) (q (w 0x16341c48c1f0f7a 0xd3c50484691172 0x413983190692 0x2372139c089002a) (w 0x54234cb5f037e 0xa0c2e8427384e6 0x28d449488091262 0x2ce414e44c79366))) (q (q (w 0x26cc263877b058a 0xdbc2e089e7029e 0x50214ec37506e2 0x15642e884d50a36) (w 0x1dcc59c88090326 0x26cc6c6877b146a 0x3ec2e089e7029e 0x68c0f28097053a)) (q (w 0x172447c414191ae 0x337a0a0cf9d0282 0x5044b7429d980a 0x54000808904e6) (w 0x1bdc41a86788113 0x30e42ac85130ffe 0xac44698141894e 0xe241b68a9f118a)))))))) (q (q (q (q (q (q (w 0x375a139c72706ea 0x131e45f88b3071e 0xef42898ead0f79 0x1c9c2638287116a) (w 0x69c07c80f300b2 0x1ac139832b034a 0x17045b881890096 0xd145b28097028e)) (q (w 0x12e0d781e511ba 0x19d474f82831981 0x1c9c5b183cf0cee 0xb2c46988b3117e) (w 0xdbc462834500b2 0x25e1ba838906e2 0x3b02139c38f00b1 0xf9427781f70086))) (q (q (w 0x2d9439386f71d8e 0x87c4ee4283868a 0xc541438c89122a 0xa0c289813915e2) (w 0xa0e33b834516ca 0x19c41418f9f142d 0x79415e80590cea 0x17045b8832b0b92)) (q (w 0x4e437b4283868a 0x28241b7831105ee 0x395a1e7c3450e4e 0x17241e780590506) (w 0x17045b8809704e6 0x19c4510404b8096 0x12c141c059012f 0x1c9c0a78140898f)))) (q (q (q (w 0xac446b8c870283 0x54263808889e7 0x3ca44ce40158002 0x6944c88a351012) (w 0x2672044c14702ee 0x266a263c99b0cda 0x164433a800704ae 0x21c44cb80590106)) (q (w 0x31fc263450792aa 0x2241b885071cea 0x255407d83b310e2 0xcac7bf8cde8767) (w 0x255443883b306ea 0x51412380488767 0xfa407080050192 0x1bec17886cf05a6))) (q (q (w 0x267c3fa85130dee 0x268c39389910766 0xece4aa88e301f6 0x255418c8f7f1625) (w 0x141c2e083b28a0f 0xece47188710562 0xecc283c5831ee5 0x3dfc2c843b39346)) (q (w 0xe74702850712aa 0x2241d9836f0732 0x238c438895501f6 0x2260db81cb1346) (w 0x146c52e43b396be 0xe2c25084490452 0x156c18285d1071a 0x2b5c404832b1a46))))) (q (q (q (q (w 0x1df451a83191672 0x26cc6c686370ef6 0x3dcc07d858d029e 0x262c48389950562) (w 0x187a1c5c9a3117a 0x267c26b8cd704d6 0x128425384490a36 0x2024691855b0ba2)) (q (w 0x1dec51a8b39163a 0x26540a789b31b1a 0x3dcc07d858d1316 0x268c45e86d30716) (w 0x2241d981bf11c6 0x22600a800112aa 0xe2e0a38cf70275 0x2424384837500c1))) (q (q (w 0x3845bf804d10a6 0xb43548ec70d2a 0xaf44cf84a70716 0x268c4cb82b10596) (w 0x3812030c34516ca 0x8f40b98e431f2a 0x43437d86f71212 0xc4418781390266)) (q (w 0xd145b289970e4e 0x268c2c180608267 0x35a426340618266 0x2ec4070804d1212) (w 0x26440bb802d1d8e 0xd145b2899700c2 0x13c409982cb057a 0x22400081e511c6)))) (q (q (q (w 0xb62e4801510e2 0xb2c4cf81411ee5 0x6fc47183450562 0x268c0e588bd0b1a) (w 0x1ac75d832a809b 0x4340a38909034a 0x13418883cf01ce 0x6fc471834516ca)) (q (w 0x268c0e588bd0b1a 0x54044802d009b 0xa5c0cc40018002 0x60008f00802b) (w 0x5c12084210091 0x11ec2e885131b8a 0x363451a84831012 0x25a200bc34d034a))) (q (q (w 0xaaa00bc01701f6 0xb4c016c2070416 0xc032812b002e 0xd9c0c483c90f6e) (w 0x13c40a38369019a 0x164338834d0e4e 0x5940a78862802f 0x21a466f81a50106)) (q (w 0xd341b883750656 0x2214041859080c3 0xf24137812910d2 0x1c9c1a68b6306ca) (w 0x15b403040898ce2 0x29ba030c2c50112 0xcac09481a91d9e 0x397c1b883750722)))))) (q (q (q (q (w 0xf22070c72716c6 0x3841b28089005a 0x16433b834d0e4e 0x25740a0896a8113) (w 0x18404480fb1172 0x1641a682b1002e 0x170402c8b71012e 0x5e0e681d70382)) (q (w 0x2372030c07d19bd 0xa7200bc1c1002e 0x2264f281650a3a 0x234428e8c051365) (w 0x20c43140e1943e 0x382099c9b319be 0x6665b880890ce2 0x25742e88a751911))) (q (q (w 0xe2e58c88b917fe 0x2dc427880590332 0xe3628e85d08333 0x5c0eb81cd0331) (w 0x66628e8888802f 0x70446e85c1002d 0x108633889e0802f 0xdd41e4858f0555)) (q (w 0x1c9c1a68b250656 0x28d440485d10a26 0x4cc3388a210a0f 0x3222210c0590842) (w 0x25bc5ff895d0a0e 0x17045b884211172 0x23740e681d7002e 0x2cfc51144218382)))) (q (q (q (w 0x2354691849f094e 0x147450c8a13144e 0x20242e886750cee 0x4cc3bd8a351672) (w 0x13c45b8838b0112 0xb5a044c5c100b2 0x288c26b8cd704d6 0x3ca42438c2f094e)) (q (w 0x2354444814f1a46 0x147428d8515140e 0x202425785d30ba2 0x28d459c8b1d1612) (w 0x2372099c77b0efa 0x73400b84210112 0x278200bc1c103ae 0x3112044c5d3091a))) (q (q (w 0x140c48a85eb06ca 0x368474f8be11d9e 0xcf43938b6316ca 0x277a16bc2bd0596) (w 0x4ec16b838b8c02 0x21e404488130f06 0x23440a08a1c8277 0xb5e33880588283)) (w 0xb2c158833d0282 0x843 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,623989487873968832141090562135),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,2398346971400487747601),(11,5111721884662556526199086653382743),(19,103375185313602399407587400),(22,12148154512),(30,84629271881429188815798289),(32,401423),(37,23021427535668994910518213895273018421693681164353),(38,343046002601127543791068090297127587733568),(39,2085370154293110522287667301888955047198580750),(40,58654720843010786032086032033536745488),(44,46),(48,1288108114348269599),(58,188591443028348073125532825452139253000748692950229079),(68,12987489665942779805713),(75,16912449583),(76,3288653839),(77,623979815139079700915730727062),(78,176473696845838),(80,338958293416051229168196484736664170102815),(83,12618090910408166268950),(93,252569994259103259350857695238),(98,77380440032896890051510454),(105,8458230325794783856397525666996250),(106,85837127803408787347546131),(107,282270278373146871828672757766),(111,842268249550995486),(112,5030423852851373335725802726547487),(117,1917158),(127,1157564208898793578),(146,963870386419859607),(148,1026919683100868776),(153,3200494525675617310443192897566662884258471958),(157,1544941849485666125631610694615903702641616372754159452191),(158,16712016041),(160,2776772207604204781696577095186929943082057759),(164,122605210910736),(165,69290552980784394973034287180846432282),(168,9335174031210683580598),(178,8227896424701978992655),(200,6308069573702868923376358681468957),(204,9150233632238566301712),(248,194620672491619),(249,873790146729820294),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(254,14905419600110310195234),(255,873791246241448070),(256,873793445264703622),(257,873797843311214726),(262,129207784546474),(263,107214464712872),(267,10847144907794660253702),(272,100066833784966),(273,126455112851590),(279,97025447172150481837064252),(281,76169411027720789564817562),(282,125732122414916735919767560),(297,10994736874783114616842),(301,102266125508746),(302,128654404575370),(308,3200293065054567012813739536248985118822244366),(313,1277980),(321,2064508),(328,23021416385296395645206643430641461192145653915713),(330,343045835818860992656294989149569322319903),(333,105562780344367),(334,29319845722928919699775502),(335,18777373889419200718953653516160606242),(336,1441187618577784849),(337,36574286124867380446683161),(338,96719895285268918925770769),(342,12886352016),(343,77380440032889742756085960),(347,34760233285634986286137366),(348,11289920813158069854226),(349,11289920815357093109778),(353,6899902037667077226550),(360,837769598330101906),(361,1089971177462849682),(362,1089973376486105234),(363,113),(368,9445872513348709843125),(369,14020966716625669070901),(382,136904701657289),(389,8744783628215627874498),(405,710652846410155876390106005564),(437,7121285483450149871763),(448,1010189298781429888547734175761),(453,15705260122),(454,1585333595798208599),(455,10469367836),(471,12618090910408166268998),(472,2072801),(473,2810232853475219105287867870230815735571734592),(476,11806479192865622130736),(485,26218462365962734230781268990764257422955822514210),(487,41875732739395452122933130235982594201),(494,9445854489054595588249),(495,14794739153262386675778),(506,1468229558448218118),(509,1585329197751664657),(515,569519823360473813782172385414),(524,1053941280395296874),(526,8412701696993644462222),(528,22747106026780874508515279800060837490663784898591),(533,37783396492985339442855992),(535,1486246156249423882),(538,8966176090542729732160),(540,564567761377705758646892470426),(546,1053962173263995018),(554,2535548817783202240660741470543901),(555,1010265462141132823407404531729),(556,401447),(561,111611974123661),(564,8265145753302369247262),(566,138554371309709),(567,766334582443846973785929015196332231929020033790256627734),(569,9445872513348978311349),(571,8670987637573165375626),(578,1585333595798167632),(580,9445854496202427916457),(597,138553633112234),(598,12470512451469814947858),(599,188022327369750),(610,981902380739747986),(611,15705047104),(612,1089990970819895442),(613,1089990970954113170),(615,170159794802593255868650828357602610855967),(619,517249969341432039186687935647780430217282),(620,1336479799718354315239944318021075125160641844524207013905),(633,2810232853308274559644398634455930211748470815),(639,9298217483319410770074),(666,68917073748282960992985282),(672,9187505493132019597506),(691,547230857286301562250231775387),(692,1139540462862344379),(708,19914565632448970313416465430427330638082866364433),(709,1153058408301404313),(711,1121518917258649753),(712,41376744764617099136777056767917154318),(716,1288077324264349710),(719,8412710713539151020189),(720,1679563),(721,1135036313882042570),(723,5192861427203010442519350592684189),(724,29319808829428677921341469),(726,9335079443521531822237),(728,1135030266232520860),(729,1044962120431968425),(730,2066283061724846432270),(742,1089988771796639923),(747,36574286124867379909812249),(749,32947139632030936394186758),(750,1121523315305357481),(754,1621353595046060072),(756,9445854496202025271449),(757,16242229475),(758,16242262243),(759,15705358563),(784,15436611648),(785,107),(786,1058448728715903115),(787,13282160193960348811304),(791,136355080093896),(792,128108541313192),(793,136355079848104),(795,3209985700644520189978),(799,106394770294029439535423576),(807,12617969311018801094687),(811,633901773822880386368891420844),(812,4464580488031405129753),(813,13429734148749316948012),(818,138554371817676),(820,9445872510601138765996),(821,138554371571884),(825,1288056434617212954),(829,34759975017706601956188174),(833,14430109901),(854,13872496542212319518776),(855,511805285337479959051515661745160391819330),(858,13724918087124272185396),(860,33798608172834084806772845579824859166915435003938),(870,1044962121572728967),(871,1135041812513849524),(872,1135043461982617780),(874,37783396492990288788676637),(880,9298249013467222335702),(883,9150625517433354133702),(888,15638143161),(889,140754200338648),(902,9482743481300378353868),(903,1099011915513651378),(908,134706416558269),(909,9335110971469111836861),(924,14351864145614343323654),(925,8486502190684971319430),(926,14499438098204019736582),(928,14315123789751604543522),(929,2312442300355490579888528234397714),(930,14942159955973048975366),(931,15089733908562725388294),(932,15089887040847405711394),(933,309521584070576447955929595929),(934,12765561280206010277917),(935,3514655),(936,3547451),(937,74055672631994578025996458),(942,68915929865476964667949194),(943,3547409),(946,1441214007528063023),(948,3449113),(949,3514649),(950,3547417),(953,3416349),(954,3514653),(955,3547421),(956,37782916774041236120223758),(960,2810177),(961,3547423),(963,2271899778577775211286597128749090),(965,14499591248083033849922),(966,3187043),(967,9445872513350522044600),(969,3187015),(970,2150183021712667094620374800023562),(971,2711851),(972,3481903),(973,8782746403573205529156259024199694),(974,3186995),(977,36272091640008663909163026),(978,29319845722911877269700630),(979,3039543),(980,2066283061724846407694),(982,3547447),(983,3383611),(984,3416379),(986,13872496542762679066649),(987,65893947393870761792094364),(992,4464634531227604844569),(994,3547457),(995,9445872510601205874861),(997,74962366992199753001402566),(998,14647165200672710262850),(999,14942313105852063088706),(1001,15052993570294320398402),(1002,1035908187906162790),(1004,2031736),(1005,999913479774462087),(1007,3187019),(1008,1089951383434608754),(1009,116009685147786),(1011,981870488190722141),(1014,282280555275775397087943393298),(1016,1139547611231781084),(1018,34760196396652087829258262),(1019,16980386014),(1021,11584965138294637936671),(1022,999917878961684615),(1024,3514715),(1026,12876277769596593307714),(1027,80273610948720),(1031,3514721),(1032,702641815480746012),(1034,138554169589807),(1035,1053922586415644778),(1037,262474119589653374185372729350),(1041,16913350780),(1042,129758144340138),(1044,8412728725739308417174),(1045,136355885244595),(1046,1917040),(1048,4464634536726975152184),(1049,3416435),(1053,12618009843415447429145),(1056,57128644878783260614418486),(1058,37782510941183410327478320),(1059,15704965174),(1060,12214255663),(1063,11585118278274758623261),(1064,1950108670390165526),(1066,209463475404888),(1067,1121530462130938039),(1068,102816753819802),(1071,9445854496202360815783),(1076,1490998),(1082,1441187618846343197),(1097,810742502202212376),(1098,4612122915974116999197),(1102,2028448957264014187361744988487686),(1107,1026937277300359313),(1115,12550774955),(1120,9003105606939157643476),(1133,9150404751430072582169),(1134,1294366),(1149,122055320805447),(1150,819690869933613103),(1152,819735405792378934),(1154,837749804301860922),(1156,864771402066083904),(1157,8633923006042299793579),(1158,1053945129088532618),(1160,963869287847886934),(1162,981864992377716826),(1165,128657021952147),(1167,3394610782210705539086),(1170,4464634531228745654297),(1171,1099011912292032595),(1172,1135009922045796476),(1176,1135006073687965820),(1177,819690869933613073),(1178,1441187618846277661),(1181,37782510941179012280967216),(1185,1094503917571096746),(1186,14020088505352482938909),(1187,1026938922607952007),(1188,1932106369059192849),(1189,122059347779665),(1191,123615100291544634567647238),(1197,963870386016215063),(1201,1094478076094660755),(1209,8412728729038447321282),(1214,837768498281513018),(1218,8929061886975671803965),(1235,963850593868234838),(1240,1896081970556502072),(1241,10551947485560401289245),(1247,133605831188693),(1251,1134987379708313724),(1269,1008905284121591904),(1277,15436914735),(1278,5213203263369193511213903428116658),(1284,76169411027718040785748122),(1287,1441218405574606903),(1300,230),(1301,1026942225639678146),(1302,1950108670390165518),(1303,122059348320398),(1305,999886538786652299),(1306,3383583),(1308,176473696845846),(1309,117269494144196338226946082),(1310,9150621011627119288416),(1311,157786428866640),(1312,9150593972441799458873),(1313,157784281153584),(1314,1117015863091658841),(1315,1288079525166702614),(1316,86447346669393529881427990),(1317,770202407363797126),(1318,846779546229465235),(1319,1058467971981254798),(1320,238048629948464),(1321,157784281120816),(1322,102816283074587),(1323,3449209),(1324,4464580488581832179760),(1325,9150593986187708997784),(1326,2028448957264014187371642338213922),(1327,1094503917638443206),(1328,3579064711049407315990),(1329,15436873824),(1330,4611978784841981575194),(1331,8412692696941886718105),(1332,29319808829436924258410518),(1334,3088737),(1336,76171477315286115179520183),(1337,1711502556964552764),(1338,2892063),(1339,194065882857486),(1340,1094475876802961555),(1341,10551947485560669921311),(1343,11437499272096421175318),(1344,1753174),(1345,129207382008018),(1346,15839617219),(1347,100615380738099),(1348,9150625517433353994438),(1349,1589837196700614712),(1350,188580270710872),(1351,8966117539901095993546),(1352,118761685909639),(1353,1121529911972389045),(1354,1040456872677785742),(1355,68916963049800270660255886),(1356,702623118883528763),(1357,15436562490),(1358,15436824666),(1359,1094478076094898346),(1360,101167352135703),(1361,1572928),(1362,133605831123122),(1363,1884267),(1364,1288079525166702606),(1365,761200153763561526),(1366,122407096840658888262115334),(1367,1040440377856114857),(1368,8965991420966902775942),(1369,52174511276858908223245567086349860904),(1370,968374535870169230),(1371,11437526296992653131814),(1372,1135043461982617785),(1373,999917328803635350),(1374,1288059732078305294),(1375,9298276039463032750258),(1376,1153060609203740843),(1377,1445688469694529562),(1378,8191291226311789510790),(1379,1139547611231568050),(1381,37783396492990289057349692),(1382,4612172460518827057181),(1383,1139513522008596634),(1384,29319845736436971480891418),(1385,2892097),(1386,1441187618846318617),(1387,3449143),(1388,1896046233139855382),(1389,157786428899408),(1390,3121473),(1391,37783396492986989851140125),(1392,37783211917454912755327005),(1393,3383643),(1394,2892123),(1395,2842939),(1396,2580767),(1397,127008023118026),(1398,139102919434394),(1399,1094495120471548102),(1400,3579082729848245289008),(1401,1026944424327389378),(1402,878304192523108507),(1403,122060556427459),(1404,3383607),(1406,2629943),(1407,2398324453952576495638),(1408,8458542304514273450104985848602655),(1409,2810167),(1410,1292563883072208918),(1411,140754468774108),(1412,3449175),(1413,2810143),(1414,3247018808625449877526),(1415,3383639),(1416,3088727),(1417,3209985700644520189966),(1418,7896026205551691227270),(1419,9335079443522806939842),(1420,9150593984536427307062),(1421,2892119),(1422,3416445),(1423,14315123807345938333762),(1424,140754468774076),(1425,120960977617035),(1426,9445602263284059619501),(1427,133606032556210),(1428,103366643826827),(1429,8191340759860443791502),(1430,122060220686486),(1431,1139547611231699122),(1432,16711950558),(1433,1094504467595583658),(1434,16980361409),(1435,2097377),(1436,3416411),(1437,27506309415048039130251290),(1438,34760011924706101771681818),(1440,12765664863547799822362),(1441,1035945575462789254),(1442,3247018808625449869326),(1443,1597543),(1444,118211594076295),(1445,15704768542),(1446,1134992872366907451),(1447,8486340029205837258813),(1448,136355146301487),(1449,15503745190),(1450,2398328957551734079502),(1451,8191340772507713495199),(1452,116560246309013),(1453,8265123215508995563547),(1454,16309330130),(1456,869297544702107818),(1457,140754200338616),(1458,842274297670213779),(1459,1008921229120831632),(1460,8265141263449455722638),(1461,234),(1463,15705309280),(1464,1135030266030686301),(1465,129206173802669),(1466,138554371612844),(1467,123159598211216),(1468,1040453573673074823),(1469,633900260636220797006386667672),(1470,1441187618644942865),(1471,3383667),(1472,3039553),(1474,1094477526070509718),(1475,2028404384168011861222355525255174),(1477,9298275992726473170974),(1479,999913476620140679),(1480,13651153631026661179442),(1481,1116976274834137143),(1482,9298253517067185127626),(1483,11585073224686030372890),(1484,129207784136843),(1485,1058467972921213070),(1486,129207784038539),(1487,11806461178466844139537),(1488,1139531114798727325),(1489,9039913523944877555868),(1490,849304247537269564589394632760),(1491,626466576841461225469628711106),(1492,8191340775256492564627),(1493,1153060607593193651),(1494,1153060605445185629),(1495,11585073225236054728730),(1497,986391134678106271),(1498,122060489121946),(1499,3579078226249758515226),(1500,1693481561116835896),(1501,1040455769877454919),(1502,9445872510600199282875),(1503,9664208945),(1504,79169199677487),(1505,1157548814192132238),(1506,9150449786876590481433),(1507,91819892490375),(1509,123709488177302),(1510,1094495120404332698),(1511,127008023068814),(1512,1008925627905581208),(1513,127008022683795),(1514,7084252354570109820987),(1515,133605831155925),(1516,8966144560948835467414),(1517,15101313233),(1518,11437373169657520111647),(1519,8412728726839155589314),(1520,100616656593031),(1521,1116998273120706712),(1522,129207314809030),(1523,8412728729038447247554),(1524,13872496542762007986201),(1525,113643639274792352479641625),(1526,8670996651920387014850),(1527,126456253702278),(1528,1035928531555762310),(1529,1094477526070542490),(1530,1153060608667254845),(1531,1094503917571219669),(1532,34759975017706603835285526),(1533,1153058410180837545),(1534,999917328870744214),(1535,819734300642762767),(1536,1292581477406097430),(1537,37783396492999085485949016),(1538,157786428899416),(1539,3579082729845963309078),(1540,1058467972183072966),(1541,1288077324264357913),(1542,11585118260681431556122),(1543,1094498968359362743),(1544,133056142303399),(1545,828762948898046099),(1546,2842911),(1547,127007620407462),(1548,1099011915513651410),(1549,1292566082363932698),(1550,138555110088899),(1551,1441220604597829661),(1552,981904030141407378),(1553,986391685037965471),(1554,3579064714900986707990),(1555,3579064711049407315982),(1556,1288061931101593622),(1557,3579060201952221806617),(1558,127008023134358),(1559,12765709902292852490266),(1560,9482639867718797721756),(1561,8191291226312393605264),(1562,122059750596747),(1563,1058460825156141226),(1564,3579082731499056414746),(1565,32039338462675541940060166),(1566,2097367),(1567,1099011914909311159),(1568,1585335794821455960),(1569,999920078253801619),(1571,127008761110663),(1572,1396214294534086678),(1573,1292563883072307222),(1574,2066283061724846440470),(1575,188568324718606),(1576,3247018815222519611406),(1577,3247018808627060531226),(1578,8966176068551893532811),(1579,1585333595798208537),(1580,29319698144468880494641177),(1581,37783396492985339442847800),(1582,4612208495364301086808),(1583,127008090284179),(1584,8966117539901095518355),(1585,2097371),(1586,1094478076094881962),(1587,1292583126337929242),(1589,1121529913046163637),(1590,103367400738063698075312153),(1591,8265136760399987286172),(1592,127558852468871),(1593,1445724207111176252),(1594,193528073035868),(1595,93696068076206599713513494),(1596,15101313217),(1597,16711925953),(1598,3514711),(1599,73450914385104509913620614),(1600,7489814993673575350352),(1601,68009973379528992255787142),(1602,8670969634171383144587),(1604,1288079523287638030),(1605,122059347337287),(1606,8265082709507608944793),(1607,122059750981767),(1608,76473081513328474905436314),(1609,1012661248707141040212998701062),(1610,11437373169657520209951),(1611,8265082709507608666255),(1612,127008090284242),(1613,1157548814192165006),(1614,118211459817607),(1615,1035929081647349928),(1616,1288077325875011610),(1617,626466576841461225469494444186),(1618,9298217483320551882939),(1619,1103514961828012178),(1620,2515308503280075497729613917339700),(1621,10588976081698453446681),(1622,3579082729849721864214),(1623,869295345343209638),(1624,950360688727310483),(1625,9445854489055267061929),(1627,67103352950434546278785162),(1628,1058469622188777682),(1629,1040455771153162409),(1630,1121523315976364201),(1631,1121529913046130869),(1632,19109802627395240610011181250073083938),(1633,101167352135815),(1634,1121529362753708233),(1636,1058470170803519626),(1637,1058467972182556811),(1639,1139547610359202005),(1640,136355079848121),(1641,127008023117899),(1642,571996609764109550677930729494),(1643,1032515441575152628765896966170),(1644,2398346977998698528794),(1645,10551947485558790660121),(1646,1094475876803010707),(1647,1288077325875011598),(1648,34760196396652087829258266),(1649,36573216069575573500059665),(1650,1089990971155439762),(1651,999913480042930315),(1652,1058470172145877131),(1653,6937292253254843064848256382263321),(1654,599230082440861471039386992786),(1655,15975443367817631907869),(1656,873790146729861258),(1657,2040033),(1658,455617246170867498827846647839),(1659,1292583676697788442),(1660,67707778714526292569571424),(1661,940939013525403965817992208413),(1662,549710667370013846312141799558),(1663,68916963058805820916039834),(1664,77380587507757092309532826),(1665,8966135548799832473746),(1666,9445872510600199233693),(1667,16980582622),(1668,1094498968963571890),(1669,1135036313882026188),(1670,4464503924087350042638),(1671,12617969311018800898073),(1672,17181712543),(1674,2271899778577775247328590166507581),(1675,13651113095330674655303),(1676,129207314882773),(1677,1040453573673566409),(1678,73450582456316567458594962),(1679,1153058408301527157),(1680,1040455772025569414),(1681,12765709898993713274909),(1682,118211795402887),(1683,999917328870269063),(1684,1062978719844114637),(1685,176478126538832),(1686,1008859097451601967),(1687,127008157278374),(1688,931039717331005828323848421448),(1689,7932816107608877383704),(1690,1666456664415027250),(1691,194068164837424),(1692,127008761372838),(1693,1558357077675171922),(1694,8966117537701804040339),(1695,73148203422957272563351750),(1696,1558361475721682970),(1697,69823878766432928203858114),(1698,1040455773166420102),(1699,623996742166823858302160109778),(1700,1094504467595583690),(1701,1139544311555875029),(1702,129207784661162),(1703,1139544311555596466),(1704,1040432681274646678),(1705,73148498426729117535846534),(1706,8744765618765524795548),(1707,633901773675225360191439995036),(1709,4612208489316651565116),(1710,303563775970306186350650221308406300794897),(1711,3579082729848245289016),(1712,1121529913046376658),(1713,348491185511917335013650390637992102559899),(1714,8670969634721742938251),(1715,111829918476942290041921591),(1717,824256599686324374),(1718,1117027414004367539),(1719,14905428604010761609222),(1720,8154447280511064170674),(1721,129206173147179),(1722,127008761258150),(1723,140752857792632),(1724,9335106446426121650314),(1725,1139516821147566234),(1726,633901773638313853795610091674),(1727,2068969201561778894192116961984518),(1728,34154552728566677006131222),(1729,1135043461982617789),(1730,1585335794821431325),(1731,8523395679932774531207),(1732,73146911988722182323912850),(1733,8929066404872709161106),(1734,3579082725447916797974),(1735,11437499272096421175334),(1736,1139544311555645621),(1737,1058449279075721355),(1738,113650833504979999760326712),(1739,73148203431966121018425546),(1740,1860102650487038022),(1742,15369691238),(1743,1058449279075852442),(1744,1058452027854921882),(1745,8929224050653896777929),(1746,73148535482366097423524041),(1747,1094477526137757862),(1748,127008760782983),(1749,17181663391),(1750,1121502422705299632),(1751,1044962122311057576),(1752,8929061901822569136274),(1753,8929264565456209174663),(1754,8523395679932774949014),(1757,9187505488733838868674),(1758,76170997623371857770660026),(1759,4908892835657731691631724427624587),(1760,9187505488733100589209),(1761,1135041812513849523),(1762,1121523865061171353),(1763,1441220604597854264),(1764,963870386017198219),(1765,1441220604597854256),(1766,9445872505652396908717),(1767,1139547609687875765),(1768,8929070911221921120426),(1769,3579060207452397232153),(1770,8523404683283000508560),(1771,163421989087055435124835434502),(1772,842273746773524627),(1773,9445854495651665469621),(1774,7158165463547197513866),(1775,9445872505652396794013),(1776,1089992620221554834),(1777,9445854489054595702953),(1778,127007552954503),(1780,1049465171377447046),(1781,837756402579406875),(1782,846779545692659851),(1784,12885426223),(1785,8966176069101918019757),(1786,133055739748507),(1787,810742502202261534),(1788,1288059732078313497),(1789,76473708734137883092770989),(1790,77380587624863328548389044),(1791,9445854496201421283481),(1792,1094478076094898330),(1793,1121529911972421813),(1794,864790096045736000),(1795,9298276039463032791218),(1796,8191196629278802469006),(1797,9445602263284059603117),(1798,7084391984856363483200),(1799,102816283992218),(1800,8191340768108727459987),(1801,8523143442064859005063),(1802,1094503917571063974),(1803,1094503917638443174),(1804,102816753819818),(1805,76473487157030168680571050),(1806,77380587629367477528887473),(1807,127558852821207),(1808,995415378779332754),(1809,1139539913509134509),(1810,999910181239398539),(1811,80274080784430),(1812,1134992874514653275),(1813,9150566928848098377817),(1814,32040223946946570214768650),(1815,921139219441970303187357958226),(1816,4612122917624928157722),(1817,9187519004480523149459),(1818,68916704768357243050016915),(1819,1135026963334570077),(1820,9298248963432396005392),(1821,1139547611231781052),(1823,129758144512139),(1824,846779546229629067),(1825,134702725243019),(1826,1139516821147680944),(1827,7490215850328657715346),(1828,1139547610761617589),(1829,77380587629339986852446377),(1830,8191345281055680061597),(1831,136355079987368),(1832,8043492053604476100638),(1833,981853445760491613),(1834,1094503917571219657),(1835,10603585566),(1836,9150625516332097388717),(1837,9482747978299311702166),(1838,129207314808974),(1839,869297544030929050),(1840,136355079921832),(1841,1121523865061171383),(1842,9445764413211609342039),(1843,1117015863091470423),(1844,1117015867252736089),(1845,8634085116382599127127),(1846,8929061902373466046630),(1847,77379812753510445037584473),(1848,623989184240115470285247356945),(1849,8670996655768073355406),(1851,73148498426727470214742183),(1852,851281496925184150),(1853,101167351849095),(1854,1013415479945461788),(1855,1117019716348870822),(1856,1135036313881641130),(1857,1116991675178483832),(1858,8671005664617937617035),(1859,8412701692592913498251),(1860,846824135148410040490903928854),(1861,8043492070650799120522),(1862,8633945524040772264114),(1863,968375087236792473),(1864,76171477315281164759933111),(1865,5111781311830583937523975525310631),(1866,5111781311830583955540573393682601),(1867,1067456478330634413),(1868,7896102766745155199122),(1869,76171477310752275358351477),(1870,124806650757288),(1871,8412557571359201657000),(1872,564559297457987292910505246854),(1873,8412526040113757872262),(1874,1135040155125457008),(1875,138554237280443),(1876,120410617757850),(1877,1012654900665982928595003260938),(1879,68915671624569631903293594),(1880,68915893003520062491336849),(1881,842270998262898835),(1882,896317493198766215),(1883,1094477526137757831),(1884,68915671629080378624761991),(1886,103367622207080622914215958),(1887,5192923331157146841652487100244140),(1889,1153058407831904440),(1890,75263934283211826116313222),(1891,9298262511619103187123),(1892,968375087236792467),(1893,69823878640316744065187990),(1894,77380550735878780488188084),(1895,633901471628318969210084950185),(1896,1121521114201645228),(1897,1139513522210095258),(1898,73450582312183786861117594),(1899,15705358383),(1900,981870484633411611),(1901,10552519480646496935950),(1902,9445872513350522175672),(1903,128655343173679),(1904,1139516821147631786),(1905,1035908187906162735),(1906,1139544861982597307),(1907,8929251051358054056050),(1908,67707889381477186628796509),(1909,10551947470166701629457),(1910,711654509138894875),(1911,6862891406993494630427),(1912,7896044219949998620695),(1913,77682782163752040904728759),(1914,9482747983798681936050),(1915,1441214007528095791),(1916,10589439957406734319663),(1917,1441187618913443865),(1918,9482495749230777548935),(1919,15033172015),(1920,1835104),(1921,1103488573884522677),(1922,710595718614070529746301829142),(1923,123160268374046),(1924,2398328957001978265617),(1927,837769598330101899),(1928,8965986917367544127627),(1929,1099011913835569335),(1930,1157543865919889555),(1931,1288055334031802385),(1932,14905473674646081077292),(1935,14362001455),(1936,828762947891437703),(1937,1040432681274515591),(1938,6863017558368784269427),(1939,1040453573673099399),(1940,12987070839973862924305),(1941,1058467972988493971),(1942,986404330495336599),(1943,1058467972921294983),(1944,8966135553199758000274),(1945,7896075762190894997590),(1946,11437274089915626496022),(1947,37782510941179011878084630),(1948,2398346975798534291481),(1949,633894217187867487858660638914),(1950,12765583798204147130397),(1951,9445872513350522077372),(1952,11843327642267988451354),(1953,76171071450882748479537291),(1954,14020088509750865256508),(1955,213862125977699),(1957,9335174031210683621558),(1959,950361788171845811),(1960,7896026205551489368087),(1961,129206173704365),(1962,71032804635591001436078219),(1963,1153060608666968245),(1964,1139544311555612853),(1965,9335147005214604058805),(1966,9445854489053589069977),(1967,103916131229862),(1968,309514329630174494103362068497),(1969,3936378285669773731432665558730958883533406225),(1970,9298276025712023183453),(1972,41875712456985848286682631026166652945),(1973,1292601819042373720),(1975,2765595967563527564633130392889597283105513489),(1977,122608432136256),(1978,13651113095329869389874),(1979,343041681981374164794192173759705268281361),(1980,1053968766440915078),(1981,2080514063),(1982,8782746403573205529155708194529294),(1984,12987642803173852905489),(1985,1067456478330593434),(1987,2810231492345751421534014016732386008498888720),(1988,296757298371502292034260431835779345801232),(1989,37056023646230598303653311033253748752),(1990,303562945730295081190870909062158538694672),(1991,14966194266),(1992,68915671624575129729958038),(1996,1825580289944514897476308764278790),(1997,2329486767356351424437063343924869841002446768916767563810),(1998,1135030266366230621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574920 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140e705826f1cbd 0x75c0e684210275 0x390c006413b8382 0xdbc1c8820e8843) (w 0x8f4210818903e6 0x4e40868dc510ae 0x734188830f164a 0x1c9c5b18b650382)) (q (w 0x7345b8813b067a 0x1c9c281413b802e 0x42e0813a8843 0x8403f8c928277) (w 0x200c3c181a7034a 0x1f4c0a784a71a46 0x24ac46a8a2313ca 0x147428a89c1140e))) (q (q (w 0x174c2e884870916 0x141e7658a288a07 0x69c07381470842 0x204c3c18f7b0352) (w 0x338228bc2cb0a06 0x221c28e8521829e 0x1516444886310f2 0x281457184a71a45)) (q (w 0x145c40489db1196 0xb2c5b885450a06 0x14844f345038b82 0x170451288d716e2) (w 0xb2c2818a270a3a 0x53c09981a48a07 0x4ce28e88d513ca 0x7cc62a8e951d39)))) (q (q (q (w 0x145e1878c1d1e62 0xe4428b8f7b0a89 0x6a40d2814706de 0x4cc2e888130f06) (w 0x39c3938b2509e2 0x4ce2818b710622 0x147428bc14f180d 0x4cc46b8a2713ce)) (q (w 0x39c08685c116e2 0x73409d85030622 0x5c19e8b6503ae 0x40e088dd0002) (w 0x123428e8a1e8003 0x3c0200bc5d30ba2 0x164443440018002 0x4a402c81338106))) (q (q (w 0x4ee3938b63058a 0xa744344503916e 0xbc437b829d8a26 0x2d8c04181330252) (w 0x18246bf41338e4e 0x20403f80bd03d6 0xc1432784af09f6 0x2c3c1508cdf1942)) (q (w 0x20243e287830f5a 0x21a42e880fb1026 0x13ac6e1407f8a26 0x4cc03f80818dee) (w 0x22dc15887270a06 0x21c556407f8afa 0xf2c650805902ca 0x16441c3838303fa))))) (q (q (q (q (w 0xb1409480a1044a 0x219c439872716c6 0x28643688b710fa 0x129c2898d1f08dd) (w 0x221c0a487270fea 0x219c43982b10142 0x15f443680fb10fa 0x24a409d407f80fe)) (q (w 0x1fd428980808143 0x2842be8727144a 0x222c07d85c113ce 0x15f41d9807f12de) (w 0x7940cf819b06e2 0x19c450f407f8002 0x20c58983230103 0x28603f82b100b2))) (q (q (w 0x3d8c3c1809919bd 0x17446ae84d91026 0x2844d0851d0b82 0x63c000857d06ae) (w 0x3da204cc07f03ca 0x1fc27880991632 0x147419187a48133 0x268c4b78a2701f6)) (q (w 0x15f4158807f0132 0x1fe03f8f870002 0x72c04cc5c10b61 0x2374000807f0143) (w 0x6dc2e185b080ff 0x67c0cd836e8267 0x4cc03f80990277 0x2efc1df407f8002)))) (q (q (q (w 0x3ec1808af90f76 0x66c1b882c30562 0x4cc0f283b3033e 0xd3c1a483190002) (w 0x28600080a100fe 0x4ec50485610b61 0x1fc00083490142 0x174404181988143)) (q (w 0xc043d5880f00b2 0xefa0a4c0fb1626 0x174440987c51266 0x5244aa886d1632) (w 0x42be84f10396 0x1fc05082b10632 0x8ca050c0010132 0x52609d85b10ac2))) (q (q (w 0x174440987c50549 0x37dc1a788f70a3a 0x66c1b8886501be 0x238c2be819f0396) (w 0xbac05088df08d2 0x4099807f0292 0x2862758ec680ff 0x19d40418f7d1335)) (q (w 0x20542e888131f16 0x8f474f825700b2 0x1bd42898139062a 0x1b4c1a28d770dee) (w 0x284164857d0e4e 0x67c1b881cb00fe 0x3dda050c0010336 0x3dbc44440df8a3a)))))) (q (q (q (q (q (w 0x3ddc7c641998a3a 0x72c03f80010266 0x14740cc89a08467 0x4cc03f81cb0466) (w 0x37c51341998002 0x1fc09981991116 0x16206fc1cb0002 0x3a0c12b819996a2)) (q (w 0x38e45454233857a 0x8cc28e8e710ba2 0x67c1b881cb0afa 0xd0418c80010336) (w 0x1fc05082cb01be 0x381412b84c68467 0x67c1b882bd0466 0x37c1a080010336))) (q (q (w 0x132050c07f0142 0x4cc0f2807f0096 0x13cc512404b8002 0xd14165857d0096) (w 0x12e00080a100fe 0x1fc026c2910529 0x409980a103ca 0x8bc60f40df8096)) (q (w 0x268451388d50712 0x37c18c813700ea 0x409980a10afa 0xf3c026404b8096) (w 0x5242d881e50ac2 0x4099804b0276 0x4cc46e404b80fe 0x262025c04b0002)))) (q (q (q (w 0x3c04000804b039a 0x139c213854a8003 0x1fd2025c6f70dea 0x1fd450e404d8b06) (w 0x3e3a03ac9e10b06 0x26602c807f8ce2 0x225a050c6711155 0x226a06fcb9311b6)) (q (w 0x223a099cb93178a 0x526278895b01e2 0xefa0cfc0a100b1 0x343ae422f850e) (w 0x3cfc1694233841e 0xe840b7819b1b9e 0x22dc2c781288523 0x1b1c1a486f6852b))) (q (q (w 0x23ca161c727054b 0x1f143b289690c6e 0x2b424185d31026 0xc6409f812904ee) (w 0x22c02f8bfb0afa 0x1aec79f878f1c76 0x2c8416981e50312 0x51c1b380cd0522)) (q (w 0xac42e485c10e4e 0xa5202fc0010586 0x197403d413f8586 0x2c06d825d0342) (w 0x3cfc39182d304ea 0x4fc1b8407b8e4e 0x36e39383a11642 0x3240a2413f8a26))))) (q (q (q (q (w 0x1e3c36282d316b2 0x1c9c022834f17f6 0x22dc09442958586 0x1c9c59083710767) (w 0xf3e39386f28797 0x4fe3938291027d 0x25543c783190c6d 0x33402f82d311c6)) (q (w 0x4a41cf83cb028e 0x1c9c09f81e5052a 0xb0c15885c900b2 0x4fe28983cf0002) (w 0x1aec76e860b1ac5 0x23a42c28b3d11ea 0xfcc4348c531162 0x3704249840708f6))) (q (q (w 0x50c001800f0116 0x7943db85490a86 0xa4402f81891642 0x51c1b48367019a) (w 0x42e485c10e4e 0xa4635d88c080bf 0x16b41ed801305a6 0xf2e2e085c500f6)) (q (w 0x241ea8d210c61 0x1b1c2d686f507b6 0x50c1e582071b9e 0xdc406d85490a86) (w 0x1c9c1d081cb1642 0xb0c14a812881b7 0x3cfc6aa8e3a852b 0x373c6aa8e4888d3)))) (q (q (q (w 0x2c8445b829488df 0x19c40a044c78e4e 0x1974391857d0283 0x4c0058dc104ba) (w 0xac402c872705a6 0x50c23488b708de 0x2c841b884c70a86 0x11be00085c10e4e)) (q (w 0x209214ac3cf0529 0x17bc6e084d98cba 0x3b74460862b07b6 0x150c2e085c50d76) (w 0x2872279c72716c6 0x16141c745038532 0x2d8c09484f30282 0xe6c1b282950286))) (q (q (w 0x79404c846f073e 0xac4000872701b6 0x172402c813f00be 0x1bec31683b281b7) (w 0x204c3e28b7d0632 0x1ec2be85ad0ba2 0xdc402c87270586 0x373c1e5407b8742)) (q (w 0x1ec2a485430b5a 0xe840e5837110ca 0x1ee2e488e511da 0x3d407e81531875) (w 0x1fd433a8c390aaa 0x11a422388f5094e 0xdc426385431b82 0x236446f80590e4e))))))) (q (q (q (q (q (q (w 0x202457188e511da 0x23a445885850ba2 0x2bc414c88f2852b 0x161414a837506cb) (w 0x23a403d81e51162 0x1642e0805f01b6 0x17e09f80010b92 0x17444cf857d1e7d)) (q (w 0x28d45848809014e 0x21c40418cdf0efa 0x1ee07d83a10396 0x36e4d985851809) (w 0x25544c8807b117a 0x4fc02f807b91c6 0x172402c85c10e4e 0x17e02c8eff0002))) (q (q (w 0xfc40a280091629 0x1c9c37d862d048e 0x4fe1a785c90b8a 0x241ea8a4b08f5) (w 0x4fc2a48dc1093a 0x974119865d0c8a 0x1c840cb82750d8a 0x2ca45908dcf0e46)) (q (w 0x72c09d836f06da 0x4fe2e487270742 0x65e022834f0289 0x3040cb88b70465) (w 0xdb45948189018e 0xb0c2e485c106de 0xece2898295879e 0x1aec5978bfb1d39)))) (q (q (q (w 0x340c443cb8e4e 0x1c9c2c5846f8022 0xf3c16185c90b82 0xf5c5f644c7873e) (w 0x3940a245218c92 0x974001800b0256 0x1c5c2f5862d0a42 0x2fec1ee86fb0d8a)) (q (w 0xdcc1198045069e 0xecc1cf83cb098e 0xb0c2e485c50e4e 0x25aa022c513079e) (w 0x23fc4ab895d1982 0x17fc40987831942 0x14842be85eb0ba2 0x97431a865d0e46))) (q (q (w 0x1c9c59085c1116e 0x328458580a681cb 0x275c4af89f301f6 0x150c6e0846901ca) (w 0x2c841b682950a92 0x62400981470e4e 0x17242e0836f1652 0x39602c85c91cae)) (q (w 0x131c1b9858f0465 0xa561cd839f079e 0xd921d9c29915e1 0xd9647488b10b0a) (w 0x794022829501c9 0x42e4805f027e 0x29c28183bc852b 0x1df451a8b090f76))))) (q (q (q (q (w 0xeca1e5c0fb1942 0x13cc1e589691082 0x17041b9814708de 0xe6c1cf83750b92) (w 0x25a21d9c72716c6 0x204c14c878319be 0x15f403e85d115e2 0x197421987f1080e)) (q (w 0x37042f780050926 0x1a941ed862b1842 0x171435d8b2f1dba 0x1c9c5b185490b82) (w 0x2bc41e588fc87bb 0xf741c78585029e 0x16404c83b30466 0x2d8c1cd839f06ea))) (q (q (w 0x1c9c03d83650e4e 0xdd42e480590b82 0x3be44d9407b8286 0x264c4eb895f118e) (w 0xdd414a807b11d6 0x11402c85c101ca 0x17c09f85c903ca 0x37345b540458002)) (q (w 0x15f4044405f8e4e 0x3a7a02fc87900be 0x204c02f807b827a 0x21e40b282970f36) (w 0x2d8c02c85c11322 0x13a02fc7270df6 0x221450e8083094e 0xac402c829b0ce2)))) (q (q (q (w 0x1c9c37b86a90596 0x72c02f80591be2 0x144c72b804f868a 0x16477f85c900b2) (w 0x377a02fc0450002 0x204c2e88b6b0afa 0x39604188848113 0x2246f886710f36)) (q (w 0x141c02c87270536 0x1c9c5b1804f0272 0x16477f81cb068a 0x395c022800100be) (w 0x83a027c5c900b2 0x7d437d8275047a 0x2ca409c8dcf0e46 0xc3c661813b06da))) (q (q (w 0x1c9c1d0804f0622 0x1141a28b650002 0x197c3db864c809f 0x17e2e485c104ae) (w 0x2d8c03d813f96d6 0x1c9c1a285130df6 0xa541cf807a852b 0xd1428986fb16c6)) (q (w 0x3ba43fa407b8e4e 0x19741f8800f0fc2 0x2dac2f580e70a42 0x2f846f181970c5a) (w 0xb2c5b28b630b82 0x1bdc3628b590df6 0x4fa0cbc727068a 0x65c74f813f873e)))))) (q (q (q (q (q (w 0x65e393834516c6 0x37040078ee90281 0x17ac5b585210cba 0x1642e08ecb1d72) (w 0xac45b2872716c6 0x65c2a185490596 0x4e409f8345062a 0x26477f8001032e)) (q (w 0x794000805900f6 0x395c02285c9009e 0x3203dc5c900b2 0x83a09fcb29073e) (w 0x7cc1b98d7904ae 0x1bec11e813f0312 0xc3c66181390586 0x2d94027807b0622))) (q (q (w 0x1c9c022834516c6 0x11600085c90b82 0x3c7a027cf2913a1 0x11602280590b8a) (w 0x5940c881cb1189 0xc8c07d8b130602 0x27944ae89910a3a 0xc8c50f407b91d2)) (q (w 0xa5c0418b55027f 0x50607d8671110a 0x2ea0c8c0591092 0x85425084870916) (w 0x13e427d85d50426 0x2b5c5848809060a 0x3ec66f877d146a 0x21c44aa851d0106)))) (q (q (q (w 0x6444ca898b1342 0x174205dc2b100b2 0x295c40786dd175a 0xc8c5cf87bf0f86) (w 0x237c47b88650a3a 0x72c1d080bb11c6 0xac403d80010e4e 0x17042e48059008a)) (q (w 0xefc19188d48177 0x2be43a787bb1366 0xa1c14683050f56 0x4fc589419181f6) (w 0x212415886710322 0x255428e80da8323 0x6460c889a1117a 0x204c3e2876511e5))) (q (q (w 0x147419185850ba2 0x238c46f88f71162 0x170403d80bb0322 0xac402285c900b2) (w 0x1e6c18c8b7c80f7 0x9a05dc2970f8a 0x207c3c9878b07a2 0x1b6469885f1103a)) (q (w 0x15fc24587210d52 0x17442ea857d0b02 0x2ec3fc8813109a 0x19c433b88850106) (w 0x20405dc51d0e4e 0x395c1d080590132 0x64602c81cb1be2 0x33020cbc4410c99))))) (q (q (q (q (w 0x287449189b90b0a 0xa5650f851d11a2 0xb2c33886770cea 0xece1f983ae86cb) (w 0x64402c83650131 0x1724022800100f6 0xc8c2018cd480f7 0x287c40380fb0a3a)) (q (w 0x37c472b8a2912d2 0x97432185c90ce2 0xdb4594816f04ea 0x4ec1d0872306de) (w 0x38209dc0590e4e 0x38646889690b0a 0x23ca0c8c0051a41 0x164338836581c2))) (q (q (w 0xf2e02c807f0b92 0x1ec00080450276 0xd0419b8f908277 0x101e1cf8e9687bb) (w 0x17a0cbc259032d 0x2ec72b405f873e 0x72c1d08df10102 0x190c35340bb80b2)) (q (w 0xdb45948189019e 0x11a62e485c106de 0x3c0c74e80e71ad5 0x1e0c35286a7034a) (w 0x174461c8813093e 0x233c4db8585029e 0x28a438b870e88df 0x395c14a846f08d2)))) (q (q (q (w 0x172433886770cea 0xc4214ac40700b2 0x161428b43dd87ba 0xa5628e8294880f) (w 0xf7408681031021 0x2d7450244699196 0x39c24f84a707ba 0x16140a784071872)) (q (w 0x2dac0cb805f08d2 0x1f6414a8e570a3a 0x26405d80590b92 0x1142e4807b0276) (w 0xa141df40458002 0x28d456b87bb17ba 0x72c46389b30efa 0x290407d8f0910f6))) (q (q (w 0x3bfa02fc99312be 0x16478f8059008a 0x242c1b640458b8a 0x2ee5028ee680f7) (w 0x3e0a09dc39f1b3d 0x191412e4197873e 0x20ac0cb857900de 0x5dc390836f0e46)) (q (w 0x1c9c5d085a50742 0xa562be8bf4832f 0x341eec1f3061d 0x16bc5834469800e) (w 0xfb639383ed07de 0x21e2237ce531441 0x23e2263c88b0b06 0xe2451044f39ca2)))))))) (q (q (q (q (q (q (q (w 0x1940c4450391a2 0x23440a789e08a0f 0x21bc267888a8a2f 0x594145887310fa) (w 0x158633a86710106 0x15b61be80fb0029 0x25dc4ae887913ce 0x57c2c48f608af3)) (q (w 0x260c44289691442 0x1ae22bcc6710af2 0x1b4c2bc458986f2 0x25e22bcc0590b82) (w 0x27dc4af887b0ada 0x15b602280590af2 0x1dec44387b1172d 0x220c523815f1e96))) (q (q (w 0xa2c07d886f1102 0x19d433b8bff0106 0x28a47a58b6a8af3 0xefc15985888b17) (w 0x25a449189ff077a 0xd8a2c4c29b143a 0xacc2c8c3050512 0x162c2c445b181f6)) (q (w 0x1dec51a88330f76 0x1fc2bc89831552 0x16433886770cea 0x15b454086ff0da6) (w 0x395a2b6c0451502 0x1642b685798b92 0xd8414083bc8adb 0x1dec51a87b10f76)))) (q (q (q (w 0x25bc14584ce8b13 0x32840d3896112ae 0x260c5a6815f0b12 0x16433886750132) (w 0x133e54080591dfe 0x16c44678f4b1309 0x1ec456b837b169e 0x29ec3bd877d0b12)) (q (w 0x25a40af86750cee 0x164338898300fe 0x72c72b8a81099e 0x11402c85c90ada) (w 0x15b62e488dc899f 0x23844c38ce310dd 0x50472b458b92a6 0x122c52e41418b92))) (q (q (w 0xde419785810afe 0x2df42e885d506ee 0x28d43dd8809077a 0x25b458c82971dd6) (w 0x255c4ae88df10da 0x17040a0896111fe 0x17c4eb41418b92 0x17242c5814111d6)) (q (w 0x2a0426780590b82 0xdec782405f808a 0x231c4eb8b5b14f6 0x3ec1e58a4112f2) (w 0x19ca0a0c5c100b2 0x16a41bd83cb8b12 0x2c6445c895d02be 0x1640a0895f12a6))))) (q (q (q (q (w 0x357a0a0c5c11502 0x16142c5c51d0646 0x237c47088e906f6 0x50445888f711d6) (w 0x72c0df8a810b82 0x2a8c02284cf00be 0x50606d8f7280bf 0x164267c6711305)) (q (w 0x2aa2300c0450b63 0xdf403f815f0b12 0x1642b086711442 0xd647ba8a1c8ac3) (w 0x1dfc4198799051e 0x2aa467a82110ef6 0xb0c03f86a91cda 0xd1439386f70f1e))) (q (q (w 0x15f4239428f8ce2 0x202404485d10252 0x33d451a878306ea 0xbec03f8aab1552) (w 0x19dc338872716c6 0x144c09c83150622 0x221414b8083051e 0xd1402c86710ac2)) (q (w 0x17c0228a8103ca 0x33d2022c1a30c02 0x1fc0af8a990796 0x30a209cc0590ce2) (w 0xa3e19582b11542 0xd1402281cb0271 0x1642bc860100be 0x15fc52e40459e02)))) (q (q (q (w 0x121c5be85d1065e 0x9a43dd88090916 0x39b209ccaa9146a 0x20c09c42698436) (w 0x248c4ff89b90a3a 0xde41bb8a1f110a 0x4e602c867119ea 0x1eec51a8eeb1109)) (q (w 0x19c409c8319077e 0x17c03f8bbf00b2 0x16454080450c02 0x234428e85a880bf) (w 0x15f46604139943e 0xd6614583608587 0x164338813900fd 0x57c54c85888273))) (q (q (w 0x4e41438edb00fe 0x1804338805f0396 0x16454080450b82 0xa1c1458a64808b) (w 0xdf40af85891552 0x1160228f0080bf 0x4e6143828b19b1 0xf2e2fa85f10db1)) (q (w 0x11655180450ad9 0x112239c37b0b11 0x1d241c040458b8a 0x1ce411887408703) (w 0x1c242298d148463 0xf5430944538e0a 0x2bf45ee456187b6 0xa1456c45a9877e)))))) (q (q (q (q (q (w 0x87c70945f58efa 0x1806021810d011a 0x181e00180050311 0x187e1dd87650a05) (w 0x18ee0068e9f1da5 0x2daa325c2f10251 0x254a32aca290bce 0x4a4234466782be)) (q (w 0xf760fb83dc88d3 0x16043e687eb091d 0x13ec2e884d10816 0x20241e584af09f2) (w 0x1df451a8a571612 0x57c28e8a4714c2 0x12be1a08d50891f 0x19ce18881031e61))) (q (q (w 0x19e612282390c29 0x19f62e085c911d1 0x19fe191851d0dbd 0x1a1e00780130fa9) (w 0x340038011100d 0xacc25386968d13 0x27fc4dc8a5c8d17 0x160c4ef46939246)) (q (w 0x3d3c35146999436 0x58c3a246b18d42 0x1974290416182c2 0x9443fd416387e2) (w 0x1ae613782328d6f 0xdbc1b983930465 0x1b6e00089ca8db3 0x3cc2380c14d034d)))) (q (q (q (w 0x3222381c1290022 0x3cc2387c58515b6 0xbdc35147138252 0x44234471785da) (w 0x4d41244469841e 0x1cfe0e68044826b 0x1df43d88ad70b21 0x19c440345918ef6)) (q (w 0x3400380110eab 0xea41d283ab07da 0x1d5e02280590b82 0x1c8c38f84331745) (w 0x75c15582771ea6 0x1d662e087270792 0x3bfc1b2c36500fd 0x1cfc3ac834d0ce2))) (q (q (w 0x11402c85c90eae 0x1d5e5b585c51502 0x30a4070834d0655 0x23cc51080fb06fe) (w 0x27c44c1896911a2 0x1cfc5b8867100fe 0x17042e28a810eae 0x1d6e02280590b92)) (q (w 0x274424680830e1d 0x21dc46188e71392 0x1d760eb80010e1f 0x17242e085c50e7e) (w 0x1d5c3ad804500b2 0x17143ad87570db6 0x1f9c041829c8db7 0x395c78f858f110a))))) (q (q (q (q (w 0x75c0e685c10b8a 0xa7602c86710b92 0x19c42e481cd06c9 0x11436d829d00b2) (w 0x1642e2867113a2 0x11a214ec0591dfe 0x2daa1b2c3a9074a 0x7341f683650eb2)) (q (w 0x11414e833d0b82 0xe96387893c86cb 0x144c28e858f143d 0x234425780e7080e) (w 0x19c4514807f11e6 0x11414e81cd06ca 0x75c1d280590b92 0x7342e485c10b8a))) (q (q (w 0x19ca1b2cf01008a 0x220c22a85e70562 0x219c2a2886f1102 0x218c445887310fa) (w 0x235428e8f60874b 0x2c021f6c8d71176 0x288c513898706fe 0x15642e884a70a3a)) (q (w 0x28d43d88b391012 0xfb40a78c890ef6 0x19d433b83a50106 0x11541bf828e874b) (w 0x26e44688983051f 0x1156510892313fe 0x276448989a9051d 0xa3e4bb88c513ce)))) (q (q (q (w 0x15e419e867108a9 0x11414e81cd16e2 0x7343ae85c106ca 0x17142e083650b92) (w 0x75c1d244af808a 0x3c7c03f81cd067a 0xa740e68b710af2 0x17041b280450b8a)) (q (w 0x17140e6875d095e 0x17241b280450b82 0x60008978853b 0x213c67d82b10295) (w 0xdfc3d88b39163a 0x75c775887a8297 0x272c000814b0ef6 0x231c5ad8b710b8a))) (q (q (w 0x17044eb89f7039a 0xd9402c829d11d6 0x1c82000c0450b92 0xeb436380458096) (w 0x12c79f414b8e4e 0x122214ec7270d76 0x3a7438943658e4e 0x1c48a43a58022)) (q (w 0x39b21d6c011001a 0x1c9c10d862b1dba 0x279420388d48913 0x2ca47458310895f) (w 0xf240f08eb106de 0x3bc20345458e4e 0x22ac4e888d10af3 0x19c42e5800100fe))))))) (q (q (q (q (q (q (w 0x19ce2e28e690b1f 0x3c7c455851f0b1d 0x19c42e280011cae 0x32474c46db8b96) (w 0xc54187861b0e1f 0x1c4e11b82411452 0x2240418a2d1305 0x1fc15588851bf6)) (q (w 0x1cfe338872716d6 0x1d5e3938b2108d1 0xf240e887130e7d 0x473483ab0e4e) (w 0x2804344473f8b96 0x22442889828d13 0x22ac07786891bf6 0x43938b6b00fe))) (q (q (w 0xcec4e886710b96 0x4734873f066a 0x1b6c33885c50b96 0x28741618dde8113) (w 0x26e428f87130eae 0x52c14e807f1246 0x3c7c4558dad142e 0x171439385cb067e)) (q (w 0xeac33886750cee 0x52c0448e568297 0x37c436d85cb0002 0x52e4ed83ac8113) (w 0x1c8a14ec52d130d 0xce417042c38336 0xeb61198ee085c3 0x3522044c5c90111)))) (q (q (q (w 0x21da36dc94304ea 0x17142b6873f9dd6 0x1d662e289108eaf 0x17442c185c513a9) (w 0x1d5e3ab8a351012 0x1d5c3adc5c512e9 0x21823aec1d10eaf 0x57c7758c0b03a2)) (q (w 0x19c42c18a208edf 0x1dc651a88090ba2 0x1dfe0d4808310dd 0x1dc43b78ef103a2) (w 0x43ae84f10ada 0x14b4513475d8b96 0x1714734476f915e 0x172c000875d0f0b))) (q (q (w 0x3bac028475d867e 0x275448789a51186 0x17142b6875b113e 0x153c2e58b710002) (w 0x1744028c8130f06 0x1e262a785cb16e2 0x1e1214ec29d1131 0x22ba3ccc5cb0002)) (q (w 0x302c145888d181a 0x22ea3cdceed1552 0x15b43cd889919b6 0x1e2440987830ea2) (w 0x1d745b887990ba2 0xcfc2e580010a9e 0x1e260e888788ebb 0xf422b86b30e91))))) (q (q (q (q (w 0x295c3b488090dba 0x20c0d4877d146a 0x1e244e480ef04be 0x26a44ec814b13ca) (w 0x15b44f389131142 0x172c00085c10b8a 0x1d7419f83350632 0x39a42df8e2a88af)) (q (w 0x17144e446b38b96 0x3bc61447898b82 0x17044508977118a 0x1e2440987830cfa) (w 0x18fc3c4c5cb0002 0x43ae86b308ae 0x218222bc33f0b96 0x18fe0af8eeb1816))) (q (q (w 0x13c431f8ef10efd 0xf440f85e48c7f 0x3bc3c58ebd0d5e 0x27145058a270916) (w 0x15fc2c184c7115e 0x20242ea85d108a2 0x28d452b87691612 0x1d5c2b6863f0efa)) (q (w 0x1e142a785cb0002 0x239a01ec5cb0002 0x23722f2c75b0e7e 0x17142f2c5e50c7e) (w 0x172c00088130f06 0x275402788768c7f 0x160c7c084c6809f 0x2182359c54f0ba2)))) (q (q (q (w 0x147c45588af1e52 0x18fc2e2804f0d66 0x1662027c5cb0002 0x19f445089c902ca) (w 0x204c3c185c10b8a 0x278231fc5cb0002 0x21e44e4851f07f6 0x18fc2e085c51142)) (q (w 0x172c00081d1009e 0x28842c688d0809f 0xa3e5b8828e8c7f 0x11ec1eb85a107e1) (w 0xc3c64f860f0c52 0x215c23482f10d92 0x144c3cc83cf1cc6 0x29121e7ce290ba2))) (q (q (w 0x4338858f08aa 0x168671484558b96 0x22c46fb8eed01a5 0x17142d088f911c2) (w 0x1fc71483cf1016 0x78415380a50156 0x1c9c22b83c9009e 0x11ba027c5cb0002)) (q (w 0x17442e084c707f6 0xf242e2871281a7 0x1c9c02783cf8676 0x34a027c5cb0002) (w 0x151428f845783a2 0x172c4ed88a11392 0x22bc28f89d488df 0x1e0c0d28e56898f)))))) (q (q (q (q (q (w 0x10b42638c2f1006 0x100c18a847b01ce 0x18c40fb821f1cf6 0x1b3c1f483e516ee) (w 0xb2c0a3817310ae 0x144c7378e690592 0xaac0698b250842 0x1c9c1e481e1005a)) (q (w 0x13c2e085c508de 0x2732016c5cb0002 0x38a42a285d11cca 0x1714237802d03a2) (w 0x172c00087270b82 0x115c5b8402d809e 0x172c0008e690ba2 0xb419f85c10b8a))) (q (q (w 0x7440b281a8805b 0x22844e4854501de 0x1704000867d13b6 0x20c43044578b8a) (w 0x239a237c1a71816 0x23722d0c8771e2e 0x10840a385a108de 0x11be2e580010556)) (q (w 0x22944658cdb1399 0x11bc0e8854511da 0xf242e085c508ae 0x1e0c2e580010e4e) (w 0x3a4474d8be888af 0x224c74e8e830eb2 0x3bc454446f8632 0x51c6d08675139e)))) (q (q (q (w 0x38e22a2c1a70352 0x2fa47c4814712c6 0x218443b88891816 0x16862e58e691116) (w 0x20c2d081d10b1d 0x15b4734846f0a8a 0xcd419f85c10b8a 0x1e0c52b84570632)) (q (w 0x40168813101a 0x1c9c1e7804f0b96 0xa3a016c5cb0002 0x13e2e0867d0b96) (w 0x1c9c37a860d0955 0xfb424788ba851f 0x1e243388051080e 0x15b473484af0ba2))) (q (q (w 0x48c005825b051e 0xc4464f8cc301ce 0xbb417b8f5f16e2 0x172c000820b0746) (w 0x1462e085c5005a 0x1154447851f11cd 0xa3e2e580010ba2 0x213c06a84d30f45)) (q (w 0x22c43848cfb0e9a 0x115447c888f11c2 0x1ddc3a88ae3163a 0xa3c40988091016) (w 0x11a41d38b71009e 0x1c9c17d86d316c6 0xb41ba85cb0002 0x13e02885c10b8a))))) (q (q (q (q (w 0xe9c5b887890ba1 0x291a06ac5cb0296 0x224c4be80ef0ee2 0x172c73483a71e66) (w 0x15b473480d50b1e 0x1714028804f01ab 0xb42e580010b82 0x14b45658a04809f)) (q (w 0x232c6bb8c3f0b1a 0x24c44498e9d0bfa 0xe441ca839308d2 0x172c0008727009e) (w 0x352027c02d06ea 0x172c00085c10b8a 0x2ec7ce874a80a3 0x224c74e8e831d22))) (q (q (w 0x1441ca83931262 0x13c18c8335067e 0xb41ba85cb0002 0x3bc53b80d2809f) (w 0x59445089c90a3e 0x17042e580010cfa 0x160c19540518b8a 0x28d440480d3098e)) (q (w 0x172c00080510bca 0xf403f40518b8a 0xdd41ca81d100a2 0xb6027833b005a) (w 0xcec2e5813d1cdd 0x439385c50b1e 0x172c027802d11ba 0x401688dd0ce6)))) (q (q (q (w 0x2246f885c90b96 0xc4410f8122805b 0x1a2201ecc9f061e 0x10f436d404f8ce2) (w 0x13e0278a2916d6 0x13c4630803d0582 0x16341c7857d025a 0x22621e8cc880a3)) (q (w 0x15dc647806503f1 0x10f472e86e11886 0x120c02880bb96d6 0x33aa028c57d09e2) (w 0x202458788130f06 0x14472b80d38baa 0x13c05d40518afa 0x15f427880d30906))) (q (q (w 0x13e72b8051066a 0xfcc028cb9b16d5 0x17444048b0f09f6 0x1e0c07781a900fa) (w 0x395c02785d11026 0x4a4597404f812e 0x2f5c316854a8177 0x1ca2069cedd0f1e)) (q (w 0x1ccc06ac3b5005a 0x260c7b0848e8297 0x19c45108a1f13c2 0x147c1da802d009e) (w 0xb459a814b01de 0x20c33d404f876a 0xa3e2f38a7082cb 0x327a176c02f1709))))))))) (q (q (q (q (q (q (q (q (w 0xb2c394828f13fa 0xed40168c7b16d6 0x293401e42f7809e 0x3a7474f8ecb0722) (w 0x120c793403d8bee 0x6140fc8a6103c2 0x3684708814702ee 0x10f42e5803d0726)) (q (w 0x29844a581f6807b 0x95c0a3818506da 0xf047088e9d1b42 0x17ac394803d066a) (w 0x2dac21e86e11d4e 0x13c409683b5005a 0xbdc02780ef0a3e 0x13e03a8a20807b))) (q (q (w 0xbdc01e80758ce2 0xb459a80ef0a3e 0x1c3c30e403d876a 0x86c2f38315061e) (w 0x4b45b584f11452 0x17aa17bc03d0676 0x2daa195c20704d2 0xbdc19584f10dc2)) (q (w 0xbdc03a803d0676 0x352195c0ef0a3e 0xcae19583358e5e 0x48c2018e7b1735) (w 0x86c765830f0192 0x82410286e10bd6 0xcec278812d16d6 0xed401682f700ea)))) (q (q (q (w 0xcac01e80ef0a3e 0xdbc68085cc807b 0x1d60bb85a51c9a 0xed40168b350079) (w 0xbde5ba864c807b 0xa743b78f371c55 0xc543088510853b 0x1a7c284861c8657)) (q (w 0x398432a8e1e867f 0x327c18783ff1866 0x2b121c7c3b5005a 0xe4e1ff861b1cc2) (w 0x2e7452d869f0a15 0x1104562848116ee 0xc341c98a28872b 0x47c1da802d071e))) (q (q (w 0x354399803d1502 0x1a942748c98871f 0x117424b83f10966 0x7cc0458bcf08fe) (w 0x17fc6ce83ff061e 0x186c7278c988747 0xffc1d1830d067e 0xe3c5148117023e)) (q (w 0xb406a8733183a 0xcfe01e8a81076a 0x1a7c1c7c6e70a1d 0x17fc61683ff1b3a) (w 0x32dc52d847e8747 0xc2008e7b1a4a 0x1ca439983a30446 0xcfc5968311062a))))) (q (q (q (q (w 0xed401685cb1502 0x35219fc03d025a 0xcfe19f83a7878a 0x21ba1e7c07d14ed) (w 0x694041887902be 0x195455f43ed8352 0x922200c733040e 0xffc023862f078e)) (q (w 0x1004186839507ee 0x4b41da802d0b96 0xcfc08f81ff0676 0x2a0408b8733183a) (w 0x28a2023c03d01aa 0x1104023808b179e 0xcfc08f811703fe 0x1ccc60e803d1502))) (q (q (w 0xfac2a6404781aa 0xc441d18a288493 0xcec1da802d008e 0x1ccc01e8a81067e) (w 0x3a4c657404781aa 0x11c5b5433f840e 0x45c08f81f8808f 0x3cdc2418aea872b)) (q (w 0x7cc4e3891507ae 0xa7451f43a3920a 0x2bac03e84830352 0xa761d18441179e) (w 0xe3a1d1c1750ae5 0x17521c7c3ff1b3a 0xa742418b9b079e 0xa761ff8393158a)))) (q (q (q (w 0xa741c9c4411c49 0x19c4522880707fe 0x2baa14ec12d0b96 0x398464c8da51e5a) (w 0x367470f86e71512 0xf1e73f85ff07fe 0xa76073829d16d5 0x28a2200c43d1b79)) (q (w 0xb408b811f053a 0x1ccc01e8a81076a 0x57c718429d81aa 0x137c52d8be513c2) (w 0x30b41ff849f0a1e 0x19c45108983148a 0x4b41da802d0b96 0x354399803d1502))) (q (q (w 0x17fc1c7429d853a 0x28a414e8b6a871f 0x9a61038268853b 0x11c14e833b1452) (w 0xe447208202853b 0x13fa22ac2bd16c2 0xcaa22bcda11d3a 0x1b43288c1119da)) (q (w 0xaf412c8457030a 0xc5410f8b2d03e6 0x184a195c3110592 0x19422b446f8bf2) (w 0x11542208259179e 0x45c1ed85ed072a 0x123e54083c7023e 0x191c3db836b0991)))))) (q (q (q (q (q (w 0x34bc23c8be5060e 0xcac2a68a5b0782 0x30b428785ed09be 0x1ca454083ff071e) (w 0xb42e5814b091e 0x11c01e812d076a 0x2baa195ca29053a 0x17b4220825905ee)) (q (w 0x47c08b81ff1a72 0x81410d8ecb16a6 0x2a04514833b0412 0x11c14e832b007a) (w 0x11e1ff850e807b 0x3a8214ec2590ca1 0x83e006820f000e 0xbde39783a90f8d))) (q (q (w 0x1434288841f0a99 0xcee35d885e8657 0x2f3c1b5c3d7152d 0xcd401e43c187fe) (w 0x123e050803d9cae 0x3d0a155c2770555 0x110436d44ab8bce 0x39fc0f98e3f0956)) (q (w 0x30741da802d0bce 0x2dac255cf2314f2 0x38fa257c14b091e 0x134e10285e71e86) (w 0x3c8c1ee84af16d6 0x52c60e848f14f2 0x1202257c3b5005a 0x40c609436b86d6)))) (q (q (q (w 0xf40e680a089d3 0x287436a88d08a8b 0x19c45108983143e 0x1ccc25785450a9b) (w 0x134c25544af81aa 0x29e47918c1d07ba 0xed401687290e66 0xbbc0a244ab891e)) (q (w 0x3c541fe82d50092 0x2a040888e8f0a1e 0x1ca479180810a3a 0x123c28983b5005a) (w 0x52c2558269095e 0x28a45b5848f03ae 0x75e01c82228297 0x9a664f8e771cd9))) (q (q (w 0xf40a5833d0141 0x291c462403d866a 0x1ccc04040a19852 0x3c4474e414b81aa) (w 0xcfc74681f3157e 0xb2c1478da7183a 0x30d45178c8c851f 0x115c344866100ca)) (q (w 0x110412c84550c9a 0x19c45b588071d4e 0x2d941da802d0b96 0x123c19e8f23007a) (w 0x35946f08c8485df 0x14743388b6b009e 0x39c08883dd1502 0x82410d8ecb16a6))))) (q (q (q (q (w 0x3c8c14782ef040a 0xf41da802d16ca 0x123c19e814b0da6 0x13e0fa8650807b) (w 0x5120a5c25907b9 0xf4514428f89ca 0xbbe0dd803d866a 0xcf61eb844107b9)) (q (w 0xcfe455851f13a1 0x1b6a1fece6b139d 0x17ec55a812900da 0x86c1ee8e3f173a) (w 0xc4418a82c1043e 0x11562f38cdd023a 0x278440982b119dd 0x10042c680171e62))) (q (q (w 0x28844c188d1110a 0x179c22a8a810ce2 0xf466e83b5005a 0xbbc06a8733183a) (w 0x1532200cb6b1452 0x47402344558e66 0x172c22a85131cd2 0x35439983b5005a)) (q (w 0x28a4177803d0802 0xf7410f8ddc85df 0xf40e282ee8803 0xbbe1d3803d0382) (w 0x3b7213dc27b08d9 0x42c69943a78e56 0x115e3958f3e88ab 0x522236c72b0f1d)))) (q (q (q (w 0x1cac725414985f6 0x12ae2e08b9a891f 0x2932257c7310bd1 0x81c76744d38192) (w 0x153615e8ed48a8b 0xf022b9c72b1c39 0xbcc73c43c18b8a 0x16862f987868b1f)) (q (w 0x10e2244c3430911 0xe8403a4439976a 0xe3e2e2838e80eb 0xf1a2b3c56706e1) (w 0xf2c35743c78b8a 0x151639985448b9b 0xcea244c2070911 0x3a9c0a5433b8e56))) (q (q (w 0xdbc1b882c916d6 0xbbc06a83c31dfa 0x100451440d5807a 0x5f40bc8b6b1d4e) (w 0xf601e82ef01aa 0xb401e83c50e51 0xebc4d2403d876a 0x2fa206ac3cd137a)) (q (w 0x22ac50f89d11d4a 0x349c0198cec8297 0xf619a803c85df 0xcd643c858510c5) (w 0xeb21e1c2750465 0x5545db43ad8252 0xf3601e8efe878b 0xf64350440198f2))))))) (q (q (q (q (q (q (w 0x17a616481f68bcb 0x18be4ba851d12f1 0x2852330c0831105 0x300a339ca210cde) (w 0x8f41e346af8b06 0xe3e70f8d39071e 0xf1e1bf814d06bd 0x27aa359c24b06b9)) (q (w 0x1b264888e830a3a 0x287c4e8851d13e1 0x1c3e31789868dc3 0x162389c2c91d91) (w 0xb3476444018802 0x1d2e30189b08e7f 0x7d474047578efa 0x1d6e39b87288eb3))) (q (q (w 0x1d76164811717e1 0x19be403866f0fa9 0x13fa3b7c4eb0d49 0x172c3ad47719732) (w 0x160c42a8f448eb7 0xc5c0688db08eff 0x1e1e0ba84388f0b 0x1e261b8839f0c75)) (q (w 0x6d23c5c5850fe9 0x95431d478f811e 0x2bb41f842558f12 0xb240fa463b87ee) (w 0x22c23c4c37106de 0x32b23ccc17d02e6 0x15ec2bb849f0afa 0x1e7e0458cca8f37)))) (q (q (q (w 0x144c28e850d1501 0x1e8e16483728f43 0x20343e28a571b29 0x1a0452c47a59026) (w 0x1a163d285d50d0a 0x2ad23d2c3a10f11 0x1bc67347b78122 0x1f1e33b897e8f73)) (q (w 0x2aa23e4c37d0efd 0x110c6df47cd98ce 0x19dc4cc47d18016 0x1fa60688cb08fc3) (w 0x22f23f5c37b06c1 0x13a3fdc9a30b1a 0x33c353404f95ee 0x2a1c1af47ff819a))) (q (q (w 0x20463e187b30776 0x205621e8cff17c9 0x94440ccac31269 0x332420185ea903b) (w 0x207e001843d0956 0x2d22412c25d1c31 0x20ae0028d250992 0xc4a177c00505dd)) (q (w 0x34e434f861b0de2 0x1bc60bf8a328d3f 0x36fa417c52f1571 0x20a241ac00b030a) (w 0x20a65e580131c6a 0x20fe1ea83d708f1 0x21061ec83d50a15 0x11861f584611b2d))))) (q (q (q (q (w 0xf7418b810906a9 0x80c0ff81f303ee 0x11be23786e690a3 0x34e2373c0911995) (w 0xffc62f8cb703f2 0x215e2ef8b3690ab 0x216e1eb843117bd 0x2f7a42fc43f1069)) (q (w 0x3d42431c3d70866 0x8043ac41498292 0x7cc0ff8e7e8eb3 0x37940fc8de510cb) (w 0x1d660fc875890cf 0x21ae57788411a85 0x21b60bc817d100d 0xfc2438c091100d))) (q (q (w 0x340a439ca011376 0x21de1ed83d90026 0x206a43dc4670c91 0x4cc4aa43d387a6) (w 0x21f615886b28267 0x143a43fc3271151 0x1562019c033005e 0x291c60a855982be)) (q (w 0x222e0e8886e910f 0x36ba157c6f3055d 0x8262fb82090bf2 0x1fda449cb050349) (w 0xf9c63748978b72 0x227e54c899c9133 0x260a452c0df077d 0x1dba459c9810cda)))) (q (q (q (w 0x5bc0fa476f89c2 0x22d654f8e0100d6 0x22fe0b9816f03f1 0x230e27084eb1e25) (w 0x15ca464c0ed15fd 0x3a7405d4573847e 0x38040358a9e8177 0x234e1cf8df29197)) (q (w 0x13ea2f2c3db0bc9 0x52446f48d798fa 0xe475a414992b6 0x230435f870291b3) (w 0x236e58584fc8e07 0x1d32472caf51769 0x291c777474d95ce 0x36ec42a48ed834a))) (q (q (w 0x2bac2e284930116 0xbc17748f5979e 0x1714019885485df 0xa9639582a491fb) (w 0x24d23a4c32d0e91 0x11fa04ec14d013a 0xafc76449058116 0x2b403c81e29217)) (q (w 0x171408f87fc80f3 0x1ff675781e2815b 0x48a487c5c50a19 0x2272488c0030016) (w 0x227205ec4d1017a 0x8c2268c4db0166 0x12fc616401b8036 0x136e6958b7c8463)))))) (q (q (q (q (q (w 0x692023c5c5008d 0x2ce074812f0166 0x35b2312c17d0c49 0x1c9639187250e56) (w 0x3bda44ec72f1779 0x107c5f249158712 0x2b942ad49198846 0x267c15882b69243)) (q (w 0x1f42494cc550c4a 0x1cc468847d18b86 0x147c4d08993125b 0x39c2f189290a4a) (w 0x2644084889b131e 0x44c4848c550fa2 0x1f4608e81191c1a 0x1a5a494cbc3166d))) (q (q (w 0xb24759493196fe 0x24d65888be89267 0x24d2498c9311011 0x39f249acebd0d56) (w 0x24f62c189930b0e 0xc42493c6a9124d 0xb44c9494b8686 0x46c08a8908805b)) (q (w 0x255e00081e692a3 0x15724b5cb0309f5 0xd241194975894e 0x70c4554349869e) (w 0x25fe70c8dd0869f 0x164a4c2c2b31305 0x2552291c523100a 0x4ca2c9c89b01e2)))) (q (q (q (w 0x57c3e6413381be 0x28447689768f9b 0x1408c8db08143 0xb8639582e0900b) (w 0x94a476c5251a1d 0x16c225842f0f2e 0xd7c2ac855d04c6 0x20dc3a8880106c6)) (q (w 0x94e0af86971072 0x302a131c58719ad 0x1f143c183bb14aa 0x1e5e21e8ea88ab3) (w 0x24cfc0010a95 0x15ac26249a583b6 0xdbc3538aa5019e 0x11b22b5c2c50e2e))) (q (q (w 0x34416947179b82 0x26a62c2855a85a7 0x37f20d7c1af0e51 0x190c4bf49ab9eae) (w 0x1b2e3658ee4935b 0x13842b280cf0989 0x305c2618cf09363 0x26ce5da8cff0af6)) (q (w 0x25435284eb114d 0xf6c0fc817b019a 0x8244d985651a42 0x26ce2e084790902) (w 0x23401889731ba9 0x119424089b30012 0x82610485c108f2 0x82400186551a41))))) (q (q (q (q (w 0x2e143e88ef28413 0x156c4c847d19b4e 0x1d6a4d9c42d087a 0x10d4703475b8b92) (w 0x267439882cd19ba 0x2e1221ac5c90e52 0x6d40c589290072 0x110421a89090232)) (q (w 0x1ca221ac5c9087a 0x10d621a85c91936 0x293c74284411729 0x44c08c81e91212) (w 0x172455a81b50212 0x35cc1b04929886a 0x38321b0c37f128a 0xd844b88b850072))) (q (q (w 0x204c4058751163a 0x120424181ab0ba6 0xd860a385c908fa 0x383401c8c7508fd) (w 0x20242e487290fa2 0x22f41b089b315c6 0x264c3fd8929028e 0x1d6a3e8c9a3086a)) (q (w 0xb3466e80cf1dea 0x10f422087d10316 0x264c3fd892906c2 0x1ca44d188bd086a) (w 0x100c310418b8b92 0x202457189b30902 0x264c44d851f0ba2 0x263c0de81b7127a)))) (q (q (q (w 0x26444848119128e 0x51c0b6816702d2 0x2dd20b4c5c9132e 0x1b9c2208d490db6) (w 0x44c08c89091d0a 0x62c0b48ab5036a 0x29a0b4c9a30b92 0x5b628f85d51636)) (q (w 0x174a0c5c37b1031 0x5544d443619242 0x9941728b86886b 0x2cc097822d0032) (w 0x1d6e0d48131077e 0x1f46243848b163d 0x1fee2b88e470ae9 0xbde32f875305ed))) (q (q (w 0x1d4e1cd839f0d11 0x20660b78173100d 0xeea3adc75b0775 0x47c40349099472) (w 0x129c6554921822e 0x27840af89829253 0x189412c8d88927b 0x21841938888932f)) (q (w 0x26ce57483c69353 0x13ec4dacb0314fd 0x29fc57e8dc6936f 0x2706211849c937b) (w 0x6924e2c6711439 0x10f47aa49c791b6 0x276e21e8a2e939b 0x278e19080ed16a9)))))))) (q (q (q (q (q (q (w 0x512283c0cd0a0d 0x9646f640a38146 0x27f6587883a93d7 0x275a501c4e71aad) (w 0x16ec0004a058ba6 0x3ec46d8cde941b 0x14dc2578122942b 0x2d1c5a98686942f)) (q (w 0x1a1e16481f7061a 0xdc4391819b03c5 0xe7c03c86b904ee 0x1e47588e4480f3) (w 0xb0c0f04079857a 0x1c9c2108e450556 0x1c03c81e7073e 0x109c30d8a28800f))) (q (q (w 0x1e63438037061a 0x1bec763862d000d 0x39ec08c80790dee 0xc247618b630056) (w 0x1a1c08683e90e4e 0x18a45144007857a 0xf9c00385410df6 0x1c9c5b186870012)) (q (w 0x16b40c440078612 0x1c9c6e6813b162e 0x272c15b89d68057 0x3dac0d2407993e6) (w 0x271209dc8e713aa 0x1ff209dc13b056e 0x1e401e813b028e 0x3d1201ec2cb0562)))) (q (q (q (w 0xcfa09dc3bd15ba 0xf477f81e38ce2 0x2d8c08f80e700fe 0xc2408680590e4e) (w 0x153c03f403d8232 0x95c02c802b007a 0x18ac2f185ed1d3a 0x16ec514861d0c36)) (q (w 0xb2c3938b63000e 0xc3418482bd0592 0x1a1c01b81190012 0xc2473d8050800f) (w 0xae3438007006e 0x22ac4f0848302d9 0x28a43388b79143a 0x39c54080591dfe))) (q (q (w 0x47c08683091cf6 0x1a1c165802b000e 0x30da003c0071662 0x3704091402b88ba) (w 0xcfc4f8403d9b76 0x19345b98b7480a3 0x172437384411a0e 0x1c5b589eb04b2)) (q (w 0xb0e27184c884ef 0x10864ce85030779 0x109e67282c30ded 0x1bda21dc43b0c99) (w 0x13cc47544c9942e 0x23a414c813a8c5b 0x23cc47588e311f2 0x238c45888f90712))))) (q (q (q (q (w 0xa6612c8b6a8277 0x5cc5b84687800e 0x9e41b846b9830a 0x18ac240812900ca) (w 0x193414e85eb0c16 0x17e43438b6b0882 0x1c9c00382bd0596 0x4ec6c68efe8d0f)) (q (w 0xac01e86f90d52 0x51c61a86b90906 0xc07383711b26 0x110432685fb001e) (w 0xab409a46b984b2 0x2dcc03881290116 0x48c41a86b906ce 0x9ec2f5861b07fe))) (q (q (w 0x1104326829d0bf6 0xaf416482cb04b2 0x1c001830d0612 0x16439587310e4e) (w 0x2dac34382770e66 0x4d64d28b3480e3 0x9ee00085c50245 0x266447780151101)) (q (w 0x1c603887288613 0x1c413dc5bb04f5 0xb24003800304ee 0x1c612c8770800f) (w 0x230213bc7271879 0xd9e4df86a10abe 0x23da2afc7f513c1 0x166445046878b92)))) (q (q (q (w 0x17042e2867d1392 0xf361e680588b33 0x8ce11c88590465 0xd1439885470df5) (w 0x147c07884fa8cfb 0x1dc610d8dd88d73 0x35ec5d5819b0acd 0x1ff61cb872f1dc2)) (q (w 0x20d61ea83d70901 0x2206240845d08fd 0x1f6a473c9b31851 0x2520ebc22303ae) (w 0x16ec1e642239b52 0x1c18a43cd8802 0x1ee461a83728803 0xe401b8b848fb7))) (q (q (w 0x305c376863291df 0x38024d2caaf0c36 0x1a8c779856f0e22 0xb2c22285ef181e) (w 0x1cda2b7ceb70006 0x3a2c1d0839d1da2 0x3cc43238a9f06e6 0x12044d2856f0956)) (q (w 0x464017847f1102 0xc1658035023e 0x26964778eb7000a 0x2b8c40785571409) (w 0x187c24f87bb0f86 0x2dc437281691e26 0x234c1ce87370c0e 0xdcc70c81471d3a)))))) (q (q (q (q (w 0x3adc18c8647153e 0x12ac21680590432 0x23bc16583170062 0x1a8c07f8ef282d3) (w 0x15bc241863502d2 0x87c0eb88810902 0x269418b82190062 0x5a64778eb70596)) (q (w 0x5a60b488ef1785 0xf340b4803105d9 0x24cc13884d282d3 0x264c2c28d8c85db) (w 0x1dec13189a30e5a 0x238c4c888bd034a 0xeec51c88f28aaf 0x5f40c2855705ae))) (q (q (w 0xa641b9814702e6 0x232c1ba8da70632 0x39c16587db0906 0x3bdc3f385d28533) (w 0x2efc24c80591a5a 0x20243dd8483077a 0x23ac2c285d28adf 0x98c40788f90e5a)) (q (w 0x162131c7bd0f86 0x1e6447482631dee 0x15bc51a81a511e6 0x120c46583750596) (w 0x6140be8173028e 0x5cc0be81850aae 0x120c4658375028e 0x5ce07382cb0fb6)))) (q (q (q (w 0x1cec2f78509181d 0x17f475142638902 0x86c30886a30a9a 0x19c037848104c6) (w 0x5cc5f98c5504e2 0x5ce46582cb0532 0x9c41198e9d164d 0xbcc11c82cb17e6)) (q (w 0x1a8c3888ef284c7 0x18445f742998596 0x1b403284810532 0x5cc18b831104c6) (w 0x7ca0b9c2cb1196 0xa641ec8e010ffe 0xc5c1888655181e 0x303a2a6c1730596))) (q (q (w 0x134c0fa81f907b2 0x1f8c6d34557953e 0x155c32a8c0f0532 0xf340b481730a9a) (w 0xc5c1318e0082d3 0x1ca20b9c2cb0622 0x82c70d426382d2 0x1006200830e8533)) (q (w 0x328a2a6c0930369 0x10022abc3e90962 0xf0a10cc2190686 0x241456243c38bf6) (w 0x17ee3b280588adf 0x1a82303c5bf151d 0x9dc1b346e58d76 0x5a6393816884ef))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15034212505),(3,1121499123834839191),(6,1026919682631073931),(8,1026919682631073939),(10,2398346971400487747601),(11,12987624773931600896017),(13,16616688727486171559200523809223426057),(19,103375185313602399407587400),(21,129206643695786),(22,8265145753304180457519),(25,999917878961627271),(30,5050884557558932928429125058838662),(32,401423),(34,5192923331459341321992208565862552),(35,127008090284182),(37,633900564749405747211666915480),(38,37783175050993312446734358),(39,4766925872859400083915588722835590),(40,1008923974476628057),(44,46),(47,4612095881731566329887),(48,1288108114348269599),(56,1135036313881763979),(58,633901773601429377247237071005),(60,4908897787115656909824773274877974),(61,1053945679448522924),(63,14966013999),(64,16643981359),(68,1058470171944370314),(75,16912449583),(76,1826906),(77,623979815139079700915730727062),(78,2398342468350616248334),(80,10552519497145680912406),(81,65288783350142316842197135),(83,12618090910408166268950),(86,118761685704839),(89,86448526675474818955157523),(93,76473745663674068514472104),(94,16617236416925606785221221818539524102),(98,77380440032896890051510454),(105,42540427931314621952137295499015561368),(106,12618662935181008764995),(107,282270278373146871828672757766),(109,29319808829440772280672285),(111,1116992773347090489),(112,614073271366229689465481912351),(114,648579922146877455),(117,1917158),(127,1157564208898793578),(146,963870386419859607),(148,1026919683100868776),(153,1116998272919207993),(154,16980123801),(156,2398346977998631288847),(157,5111721883151362227573967437553694),(158,16712016041),(159,1116954284601581623),(160,4523452739909106235025884312756253),(164,963870386419859479),(165,931007081019916737689854804024),(168,9335174031210683580598),(176,122407096840672632358789126),(177,76473229087284912872554690),(178,284753715345052492021589286929),(180,141303553155255),(182,34760196392146288641253398),(185,1094477526070411414),(197,2398342468351354445850),(200,1040455772025569427),(203,9335169516614865871005),(204,16644915320),(207,1245208),(215,17181171867),(235,1035949974045917351),(241,963853889651286063),(248,194620672491619),(249,873790146729820294),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(254,14905419600110310195234),(255,873791246241448070),(256,873793445264703622),(257,873797843311214726),(260,73450766932766703905980598),(262,129207784546474),(263,1026919682631073959),(267,10847144907794660253702),(268,1121499123834757255),(272,100066833784966),(273,8523413662440682021002),(279,1441187618644942863),(280,1040451924875460755),(281,68915671633577930871070874),(282,125732122414916735919767560),(292,9150593986187239162008),(297,2332739577330310856679650824142879),(298,76472970648196653763477643),(301,102266125508746),(302,128654404575370),(305,133605562474679),(308,73148498426729669506531496),(313,1277980),(315,1099011914909606109),(317,1004389588456849542),(321,2064508),(327,65289853522526062416937096),(328,76473745663672971553325268),(330,1153060608666214461),(332,9335142475223409205418),(333,105562780344367),(334,1058470170803527819),(335,18777373889419200718953653516160606242),(336,1441187618577784849),(337,36574286124867380446683161),(338,1139547609419391129),(341,130304007536784),(342,12886352016),(343,9445854496202361077960),(347,34760233285634986286137366),(348,11289920813158069854226),(349,11289920815357093109778),(353,1103514964244193426),(360,837769598330101906),(361,1089987120515678387),(362,1089973376486105234),(363,113),(368,1139547609419407541),(369,14020966716625669070901),(374,842273747243294867),(375,8929224050653896237191),(379,626471110792823555704424341674),(382,136904701657289),(388,569510452340436130371662635030),(389,8744783628215627874498),(405,614085967522769794793001386134),(410,8043483056850581823504),(413,9335174031210347692199),(414,8670884046535197343878),(415,963853890657984601),(420,9187505471138766872729),(423,123705729351704),(428,11584825526705987993615),(432,3579082731498519478298),(434,9187577554024994889897),(437,8412715216040072102030),(448,136129065463174158265326177157794008154129),(453,15705260122),(454,1585333595798208599),(455,1117025763998843095),(457,1058467971511492747),(458,1022435325195247754),(465,67103500542408132071235723),(466,73450656238788712510881960),(467,1139547611231748280),(470,76472970675220451356410024),(471,12618090910408166268998),(472,2072801),(473,12618469225971206258775),(476,11806479192865622130736),(480,8523422702080295075982),(481,130304208887976),(482,3579078226249758760989),(483,11585118260681968443421),(485,206716307021912),(486,1581239),(487,194073399123990),(489,32040297801453765893636102),(494,7158165463545855164550),(495,14794739153262386675778),(502,86446239720610822038478870),(506,1468229558448218118),(509,1585329197751664657),(510,8634085150470546735193),(512,1121499123901980838),(515,3579078226246335963158),(524,1053941280395296874),(526,8412701696993644462222),(528,11807051219843796566064),(531,77380440023875945290465426),(533,37783396492985339442855992),(535,1486246156249423882),(538,12765583798203610259485),(540,68916963058801972490772634),(541,1062978718434410635),(546,1053962173263995018),(553,517249969260297448407461202620828797698114),(554,968361341193633816),(555,1139547611231649980),(556,401447),(560,73148756843296081651089613),(561,111611974123661),(564,8412544060560386654376),(566,1139547611231617208),(567,1117019716349272262),(569,10588723864723809083418),(571,8670987637573165375626),(578,1585333595798167632),(580,76473745609628124609700009),(583,9335174003719671251113),(597,129207314727054),(598,12470512451469814947858),(599,1121530462734844057),(610,981902380739747986),(611,9298122867041077305433),(612,5192913426427168607982148037787782),(613,1089990970954113170),(615,12482723887),(616,16617236399593237087901235419493253126),(617,103366643605651),(619,517249969341432039186687935647780430217282),(620,139103993176234),(621,29319698112935438443733009),(628,828762948898070675),(633,9298140884736309698590),(639,9298217483319410770074),(641,1134992875521056829),(643,8043586647342552670351),(651,981870488190181403),(656,8707921674062834335944),(657,168796671290074395025922142542957067337753),(666,68917073748282960992985282),(672,9187505493132019597506),(674,9298280542513239957673),(678,999886538786652295),(683,626466576841461228219145928858),(684,1072112597870639041122626953241),(687,539776617878247292703026634774),(688,15571148995),(691,66800641758581733673123996),(692,1139540462862344379),(693,8966135555948537143477),(694,1826846),(695,8191291226311789469830),(697,9335174031210347634857),(700,29319808829440770670043161),(708,10588723865274370351130),(709,36573585126071831024336951),(711,103916131229846),(712,86742604520875811462660118),(713,7084369463005371957271),(716,1288152099175743502),(719,8412710713539151020189),(720,277331515939561726010775109666),(721,1135036313882042570),(723,5192861427203010442519350592684189),(724,26296534905579585715617823),(726,9335079443521531822237),(728,1523770),(729,1044962120431968425),(730,2066283061724846432270),(742,62476231120297846563851675032787419202),(747,36574286124867379909812249),(749,32947139632030936394186758),(750,1121523315305357481),(754,16376553667),(756,7158178974346951868550),(757,16242229475),(758,16242262243),(759,15705358563),(762,10588683330128273858582),(765,175929444278328),(768,1040432129505370247),(771,1094495670428688586),(783,11807051200046479900719),(784,15436611648),(785,107),(786,1058448728715944075),(787,13282160193960348811304),(790,9298167939323516395550),(791,8265105217604838694970),(792,128108541313192),(793,136355079848104),(795,3209985700644520189978),(797,626466576730762747728172171418),(799,1134992875521319005),(805,1103507265045233832),(807,12617969311018801094687),(810,1990883),(811,633901773822880386368891420844),(812,4464580488031405129753),(813,13429734148749316948012),(816,8633724803119682150415),(818,138554371817676),(819,6863008500583537827867),(820,9445872510601138765996),(821,138554371571884),(823,126453636219014),(825,16913318012),(828,127008761127081),(829,34759975017706601956188174),(830,1121523865665069209),(831,113643491624268673533354039),(833,14430109901),(834,4464621025927824416824),(835,136354408103966),(836,98967590600816),(837,111829881506892948957519927),(841,33853022344527157685223464),(844,9298212975316300472413),(847,4929197527577664523119898601504918),(854,13872496542212319518776),(855,37783396492999085485940824),(856,9003105606937009897652),(857,1414224295265525810),(858,13724918087124272185396),(859,94904624852840169098043423),(860,12618009843414642122777),(868,74961665921321318558793817),(869,9335115467920034455733),(870,1044962121572728967),(871,1135041812513849524),(872,1135043461982617780),(874,37783396492990288788676637),(876,68915893003518413156712602),(877,1094503917571096749),(880,1117015867252408409),(882,1139547611231699154),(883,1058467972182696075),(888,999919524471029899),(889,140754200338648),(896,1288061931101593614),(897,5050921699085469258634026959601832),(902,9482743481300378353868),(903,9150593984536695742522),(905,968376736571383955),(907,626472924476817982466171535513),(908,134706416558269),(909,9335110971469111836861),(914,76473487377727443290259635),(924,14351864145614343323654),(926,14499438098204019736582),(927,1094492919300546707),(928,14315123789751604543522),(929,2312442300355490579888528234397714),(930,14942159955973048975366),(931,15089733908562725388294),(932,1012665177679264893948108488729),(933,15532703502249109282872),(934,11621863147636018077725),(935,3514655),(936,3547451),(937,1139514622124294256),(938,80273610948655),(939,10588976090494949449784),(940,9298217465724473000070),(941,29233222134314316329596799643072931737703702249482),(942,8486470650642897723526),(943,3547409),(948,3449113),(949,3514649),(950,3547417),(951,133605495578802),(952,8523238035800787697811),(953,3416349),(954,3514653),(955,3547421),(956,37782916774041236120223758),(959,4612208489316584456252),(960,2810177),(961,3547423),(962,8929174493463661822102),(963,68916963058801972490772619),(964,58639839069354975732777094),(965,34760196392146838866862102),(966,3187043),(967,999886538786652305),(969,3187015),(970,2150183021712667094620374800023562),(971,129207314825370),(973,549711573584510956456020467734),(974,3186995),(975,1058467972182581387),(976,8191300207120281772121),(977,842273747041992851),(978,626456299680560257235109888134),(979,3039543),(980,2066283061724846407694),(982,3547447),(983,3383611),(984,3416379),(986,13872496542762679066649),(987,968374535870169227),(988,122059750727819),(992,4464634531227604844569),(994,3547457),(995,126456319918127),(996,37783211944481459865657403),(997,74962366992199753001402566),(998,3357676757270472679438),(999,14942313105852063088706),(1000,117269494288329120636485649),(1001,15052993570294320398402),(1002,1035908187906162790),(1004,2031736),(1007,3187019),(1008,126456722620463),(1009,116009685147786),(1011,981870488190722141),(1012,116010826260627),(1013,11584848044703789326362),(1014,282280555275775397087943393298),(1016,1139547611231781084),(1018,34760196396652087829258262),(1019,16980386014),(1021,549711876443407409131537268882),(1022,76472048338016765945921694),(1023,133605830647955),(1024,3514715),(1026,8929061901822569209991),(1027,80273610948720),(1031,3514721),(1032,129361814882671981649944602),(1034,71032804617576602792411290),(1035,1053922586415644778),(1036,842259452384034928),(1037,262474119589653374185372729350),(1038,264938815665515144167096033306),(1039,8929282597996861702279),(1041,16913350780),(1042,8633918501343362121866),(1044,8412728725738905321619),(1045,1089990971020722311),(1046,1917040),(1047,76171477324287816272371897),(1048,4464634536726975152184),(1049,3416435),(1050,14899765390),(1053,12618009843415447429145),(1055,14899871939),(1056,122060287959235),(1058,37782510941183410327478320),(1059,15704965174),(1060,12214255663),(1063,11585118278274758623261),(1064,614076899472173896322188918918),(1066,69823657410009291912462470),(1067,1843409),(1068,102816753819802),(1069,8412728727938801524939),(1071,8929224051203585302667),(1073,8670996659068152242379),(1074,74961924229789240857280646),(1075,74961924148724448437092490),(1076,1490998),(1077,4929197530902468817515855537144012),(1078,842260551895662704),(1080,716152614698401904),(1081,116561924391024),(1082,1441187618846343197),(1083,133603750527158),(1085,1058470171273437386),(1086,1414228700761129019),(1087,8633760840166997958711),(1088,122059549622414),(1091,3394610782212584628246),(1093,869296993200455696),(1097,2066283055127776673814),(1098,4612122915974116999197),(1099,16980386007),(1100,1008927827197239452),(1102,1139544860908855483),(1103,864776897878794299),(1106,11807033199947460124720),(1107,1026937277300359313),(1113,15704997946),(1114,73449401725068868234485894),(1115,12550774955),(1119,1022419930287661190),(1120,9003105606939157643476),(1121,1094496219781619895),(1124,2398324453952576544793),(1131,1932092624492609558),(1132,109413756493959),(1133,1292580927314640918),(1134,1294366),(1138,8191340764260302307484),(1139,4611951758295274070038),(1142,12618117929806504124441),(1146,616563963442885804329738051718),(1149,122055320805447),(1150,8523368657783845150858),(1152,819735405792378934),(1156,2398346976348290105366),(1157,968375087236817043),(1158,1053945129088532618),(1159,118761685926038),(1160,963857191877664907),(1162,11806479219254303776797),(1164,129207314882761),(1165,128657021952147),(1167,3394610782210705539086),(1168,968374535333167216),(1170,4464634531228745654297),(1171,1094477526070108243),(1172,86744892187379471762055193),(1174,16711950495),(1176,1589833896957722674),(1178,309521584070549423609117614102),(1181,37782510941179012280967216),(1182,981886980864598043),(1185,1094503917571096746),(1186,14020088505352482938909),(1187,1026938922607952007),(1188,1932106369059192849),(1189,1121496924475957398),(1191,123615100291544634567647238),(1192,7932964730244871307328),(1195,1008928924963684496),(1197,963870386016215063),(1201,1094478076094660755),(1205,1400667868462891030),(1209,8412728729038447321282),(1210,12765664862997775466522),(1214,837768498281513018),(1215,8929070911222122463402),(1218,837732760126152755),(1227,599234010305928438636254216331),(1231,8265145767050157392072),(1235,963850593868234838),(1236,9150269686871960772624),(1237,77380587624863328548389049),(1238,599234616539928354955323711670),(1240,121510397894811),(1242,12654984380961251581974),(1243,284752808613717738307371589654),(1246,37783174906860530037088278),(1247,133605831188693),(1248,1008925627570028688),(1250,16241279023),(1251,3210102802479893921814),(1254,8670996659618042101899),(1261,1058467972921237646),(1265,2398324453952106733582),(1277,15436914735),(1278,15237447501882203758617),(1281,5192923329947446164202375802749084),(1284,76169411027718040785748122),(1286,1826969),(1287,1441218405574606903),(1290,3210102802481504575502),(1300,230),(1301,1026942225639678146),(1303,122059348320398),(1305,999886538786652299),(1306,3383583),(1309,117269494144196338226946082),(1310,9150621011627119288416),(1313,157784281153584),(1314,1117015863091658841),(1315,1288079525166702614),(1316,86447346669393529881427990),(1317,770202407363797126),(1320,238048629948464),(1321,157784281120816),(1323,3449209),(1325,9150593986187708997784),(1327,1094503917638443206),(1328,3579064711049407315990),(1329,15436873824),(1331,8412692696941886718105),(1332,29319808829436924258410518),(1334,3088737),(1337,1711502556964552764),(1338,2892063),(1340,1094475876802961555),(1341,10551947485560669921311),(1343,11437499272096421175318),(1344,1753174),(1345,129207382008018),(1346,15839617219),(1348,9150625517433353994438),(1350,188580270710872),(1352,118761685909639),(1353,1121529911972389045),(1354,1040456872677785742),(1357,15436562490),(1358,15436824666),(1361,1572928),(1362,133605831123122),(1363,1884267),(1364,1288079525166702606),(1366,122407096840658888262115334),(1367,1040440377856114857),(1368,8965991420966902775942),(1369,52174511276858908223245567086349860904),(1371,11437526296992653131814),(1373,999917328803635350),(1374,1288059732078305294),(1375,9298276039463032750258),(1376,1153060609203740843),(1379,1139547611231568050),(1382,4612172460518827057181),(1383,1139513522008596634),(1384,29319845736436971480891418),(1385,2892097),(1386,1441187618846318617),(1387,3449143),(1391,37783396492986989851140125),(1392,37783211917454912755327005),(1393,3383643),(1395,2842939),(1397,127008023118026),(1400,3579082729848245289008),(1401,1026944424327389378),(1402,878304192523108507),(1403,122060556427459),(1404,3383607),(1412,3449175),(1414,3247018808625449877526),(1415,3383639),(1416,3088727),(1417,3209985700644520189966),(1419,9335079443522806939842),(1420,9150593984536427307062),(1421,2892119),(1422,3416445),(1423,14315123807345938333762),(1424,140754468774076),(1425,120960977617035),(1429,8191340759860443791502),(1430,122060220686486),(1431,1139547611231699122),(1432,16711950558),(1433,1094504467595583658),(1434,16980361409),(1435,2097377),(1436,3416411),(1437,27506309415048039130251290),(1440,12765664863547799822362),(1441,1035945575462789254),(1442,3247018808625449869326),(1445,15704768542),(1446,1134992872366907451),(1447,8486340029205837258813),(1450,2398328957551734079502),(1451,8191340772507713495199),(1452,116560246309013),(1458,842274297670213779),(1459,1008921229120831632),(1460,8265141263449455722638),(1461,234),(1463,15705309280),(1465,129206173802669),(1466,138554371612844),(1467,123159598211216),(1468,1040453573673074823),(1469,633900260636220797006386667672),(1470,1441187618644942865),(1471,3383667),(1472,3039553),(1477,9298275992726473170974),(1479,999913476620140679),(1480,13651153631026661179442),(1482,9298253517067185127626),(1484,129207784136843),(1486,129207784038539),(1490,849304247537269564589394632760),(1491,626466576841461225469628711106),(1492,8191340775256492564627),(1495,11585073225236054728730),(1497,986391134678106271),(1498,122060489121946),(1500,1693481561116835896),(1501,1040455769877454919),(1503,9664208945),(1504,79169199677487),(1507,91819892490375),(1510,1094495120404332698),(1511,127008023068814),(1512,1008925627905581208),(1513,127008022683795),(1514,7084252354570109820987),(1515,133605831155925),(1516,8966144560948835467414),(1517,15101313233),(1518,11437373169657520111647),(1519,8412728726839155589314),(1520,100616656593031),(1521,1116998273120706712),(1522,129207314809030),(1523,8412728729038447247554),(1524,13872496542762007986201),(1525,113643639274792352479641625),(1531,1094503917571219669),(1532,34759975017706603835285526),(1533,1153058410180837545),(1534,999917328870744214),(1535,819734300642762767),(1536,1292581477406097430),(1540,1058467972183072966),(1541,1288077324264357913),(1543,1094498968359362743),(1547,127007620407462),(1548,1099011915513651410),(1549,1292566082363932698),(1550,138555110088899),(1551,1441220604597829661),(1552,981904030141407378),(1553,986391685037965471),(1554,3579064714900986707990),(1555,3579064711049407315982),(1556,1288061931101593622),(1557,3579060201952221806617),(1558,127008023134358),(1559,12765709902292852490266),(1560,9482639867718797721756),(1564,3579082731499056414746),(1565,32039338462675541940060166),(1568,1585335794821455960),(1569,999920078253801619),(1571,127008761110663),(1572,1396214294534086678),(1573,1292563883072307222),(1574,2066283061724846440470),(1575,188568324718606),(1576,3247018815222519611406),(1577,3247018808627060531226),(1579,1585333595798208537),(1580,29319698144468880494641177),(1581,37783396492985339442847800),(1582,4612208495364301086808),(1585,2097371),(1586,1094478076094881962),(1587,1292583126337929242),(1589,1121529913046163637),(1590,103367400738063698075312153),(1592,127558852468871),(1593,1445724207111176252),(1595,93696068076206599713513494),(1596,15101313217),(1597,16711925953),(1598,3514711),(1599,73450914385104509913620614),(1600,7489814993673575350352),(1601,68009973379528992255787142),(1605,122059347337287),(1607,122059750981767),(1608,76473081513328474905436314),(1610,11437373169657520209951),(1611,8265082709507608666255),(1612,127008090284242),(1614,118211459817607),(1616,1288077325875011610),(1618,9298217483320551882939),(1619,1103514961828012178),(1620,2515308503280075497729613917339700),(1625,9445854489055267061929),(1627,67103352950434546278785162),(1628,1058469622188777682),(1629,1040455771153162409),(1630,1121523315976364201),(1631,1121529913046130869),(1632,19109802627395240610011181250073083938),(1634,1121529362753708233),(1636,1058470170803519626),(1639,1139547610359202005),(1640,136355079848121),(1641,127008023117899),(1642,571996609764109550677930729494),(1643,1032515441575152628765896966170),(1644,2398346977998698528794),(1646,1094475876803010707),(1647,1288077325875011598),(1650,1089990971155439762),(1652,1058470172145877131),(1657,2040033),(1659,1292583676697788442),(1660,67707778714526292569571424),(1662,549710667370013846312141799558),(1663,68916963058805820916039834),(1665,8966135548799832473746),(1666,9445872510600199233693),(1667,16980582622),(1668,1094498968963571890),(1669,1135036313882026188),(1670,4464503924087350042638),(1675,13651113095330674655303),(1676,129207314882773),(1677,1040453573673566409),(1678,73450582456316567458594962),(1680,1040455772025569414),(1681,12765709898993713274909),(1684,1062978719844114637),(1686,1008859097451601967),(1690,1666456664415027250),(1691,194068164837424),(1692,127008761372838),(1693,1558357077675171922),(1694,8966117537701804040339),(1695,73148203422957272563351750),(1696,1558361475721682970),(1698,1040455773166420102),(1699,623996742166823858302160109778),(1700,1094504467595583690),(1701,1139544311555875029),(1702,129207784661162),(1703,1139544311555596466),(1705,73148498426729117535846534),(1707,633901773675225360191439995036),(1709,4612208489316651565116),(1712,1121529913046376658),(1714,8670969634721742938251),(1715,111829918476942290041921591),(1719,14905428604010761609222),(1720,8154447280511064170674),(1722,127008761258150),(1726,633901773638313853795610091674),(1728,34154552728566677006131222),(1729,1135043461982617789),(1730,1585335794821431325),(1731,8523395679932774531207),(1733,8929066404872709161106),(1734,3579082725447916797974),(1735,11437499272096421175334),(1736,1139544311555645621),(1737,1058449279075721355),(1739,73148203431966121018425546),(1740,1860102650487038022),(1742,15369691238),(1744,1058452027854921882),(1745,8929224050653896777929),(1747,1094477526137757862),(1748,127008760782983),(1749,17181663391),(1751,1044962122311057576),(1752,8929061901822569136274),(1753,8929264565456209174663),(1754,8523395679932774949014),(1757,9187505488733838868674),(1760,9187505488733100589209),(1763,1441220604597854264),(1764,963870386017198219),(1765,1441220604597854256),(1767,1139547609687875765),(1768,8929070911221921120426),(1769,3579060207452397232153),(1771,163421989087055435124835434502),(1772,842273746773524627),(1773,9445854495651665469621),(1776,1089992620221554834),(1778,127007552954503),(1780,1049465171377447046),(1781,837756402579406875),(1784,12885426223),(1786,133055739748507),(1788,1288059732078313497),(1791,9445854496201421283481),(1792,1094478076094898330),(1793,1121529911972421813),(1796,8191196629278802469006),(1799,102816283992218),(1800,8191340768108727459987),(1802,1094503917571063974),(1803,1094503917638443174),(1804,102816753819818),(1808,995415378779332754),(1809,1139539913509134509),(1811,80274080784430),(1814,32040223946946570214768650),(1815,921139219441970303187357958226),(1817,9187519004480523149459),(1819,1135026963334570077),(1821,1139547611231781052),(1826,1139516821147680944),(1830,8191345281055680061597),(1834,1094503917571219657),(1835,10603585566),(1836,9150625516332097388717),(1837,9482747978299311702166),(1838,129207314808974),(1839,869297544030929050),(1840,136355079921832),(1843,1117015863091470423),(1844,1117015867252736089),(1849,8670996655768073355406),(1853,101167351849095),(1854,1013415479945461788),(1855,1117019716348870822),(1858,8671005664617937617035),(1859,8412701692592913498251),(1860,846824135148410040490903928854),(1861,8043492070650799120522),(1870,124806650757288),(1871,8412557571359201657000),(1874,1135040155125457008),(1875,138554237280443),(1877,1012654900665982928595003260938),(1883,1094477526137757831),(1884,68915671629080378624761991),(1886,103367622207080622914215958),(1887,5192923331157146841652487100244140),(1890,75263934283211826116313222),(1893,69823878640316744065187990),(1894,77380550735878780488188084),(1896,1121521114201645228),(1897,1139513522210095258),(1899,15705358383),(1900,981870484633411611),(1903,128655343173679),(1905,1035908187906162735),(1906,1139544861982597307),(1910,711654509138894875),(1915,1441214007528095791),(1917,1441187618913443865),(1919,15033172015),(1920,1835104),(1923,123160268374046),(1924,2398328957001978265617),(1927,837769598330101899),(1929,1099011913835569335),(1932,14905473674646081077292),(1936,828762947891437703),(1938,6863017558368784269427),(1939,1040453573673099399),(1941,1058467972988493971),(1943,1058467972921294983),(1944,8966135553199758000274),(1946,11437274089915626496022),(1948,2398346975798534291481),(1949,633894217187867487858660638914),(1950,12765583798204147130397),(1952,11843327642267988451354),(1955,213862125977699),(1957,9335174031210683621558),(1963,1153060608666968245),(1964,1139544311555612853),(1965,9335147005214604058805),(1966,9445854489053589069977),(1970,9298276025712023183453),(1978,13651113095329869389874),(1980,1053968766440915078),(1991,14966194266),(1992,68915671624575129729958038),(1996,1825580289944514897476308764278790),(1997,2329486767356351424437063343924869841002446768916767563810)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574920 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7219bc33709d1 0x17043784367800a 0x1bc62e48a3289d3 0x153239dc5c316ad) (w 0x210465b454d8b92 0x118623584608ebb 0x155a3b2c5c110bd 0x171442a43ef87de)) (q (w 0x18ee1ea863a8aaf 0x15ba0f6c1ed0f29 0xf4405e456f8006 0xf460058996817b) (w 0x30b2264c7310991 0xedc7cd469f8d3e 0x1b9e2e486e6876f 0xfba13dc5c904f5))) (q (q (w 0x170440a43ef8b7e 0x1e6600789cc8f2b 0x34a3edc5bf10d5 0xffc34f40d38e56) (w 0xa5c52181a68d3f 0x16dc63c48158106 0x21565d284f89083 0xdbc44e89b10d49)) (q (w 0x1474418485f872e 0xe7c1cd8e9c90d7 0x32721cfc7210737 0xf043ae4721914e) (w 0x34e46d483ff0006 0xc2c23e48cb9a8a 0x2c841d6430b945e 0x160c45043ad872e)))) (q (q (q (w 0x17542e9851f098e 0x1a6c18b48d389e2 0x23da477ccbb0472 0xd52482c8eb18ae) (w 0x24ce1e683110002 0x1a9a4cbcf0f04b5 0x6324d2c4c1059e 0xb6406b418d80ca)) (q (w 0xf341aa846885b3 0x25a409f899c88d3 0x26ce0e688aa827f 0x9e622b82790fe1) (w 0x26223f8c1471a81 0x27265a688bb0712 0x17602e818d0341 0x15ea0c6c08b03c9))) (q (q (w 0x38b24e6c5771bc2 0xf0c32849d58892 0x10fc3c343c38c92 0x1eac1f988d68f0f) (w 0x1afc65f80c491af 0x27ce214814493d7 0x281606780cd158d 0x285e447833111ed)) (q (w 0x2eba512cd7d1c99 0x129c4924a2d95ce 0x12be1a284ae9463 0xdb2519c1cf1155) (w 0x22ea283c3710a0e 0x3b644bb814f1dda 0x28de67b81a4829f 0xc5251cc6bb17f5))))) (q (q (q (q (w 0x2642477c21b11de 0x257251fc8a10642 0x86c20046678cce 0x369c122861a9483) (w 0x1e4c3b04a438436 0xb7401f80d907ea 0x1da4097813109aa 0x6a4686877d017e)) (q (w 0x1da4098403f8a4a 0x6a401f877d003e 0xc9c29280ed0b6a 0xfe2898c40803f) (w 0x2bac23f80690aad 0x31dc27c40699522 0x2ea05fcb0f15f2 0x11b451c86f305e6))) (q (q (w 0x1ffa05dc72b08ae 0x2f5c67e42dd8bce 0x12cc1f285c5154a 0x346448c83f085e7) (w 0x1b7c340899c89ab 0x1342379c52d109a 0x8c0428a4d882e 0x694098812f0606)) (q (w 0x1e0c3b687ad157a 0x17542e884510de6 0x14b4483898b132a 0xa3418146f381da) (w 0x204c3c187ad157a 0x226c07680590de6 0x1bce09989551342 0x2ea4c5c07d1429)))) (q (q (q (w 0xe4463240bb84f2 0x4a42b9848e949f 0x15ce35d885f149e 0x1c5c23685410095) (w 0x3c8238bc6bb0e56 0x1bac2374a4f868a 0x39541f846138c26 0xb402c46eb97ee)) (q (w 0x29561e68aa2805b 0x98c2f68c471dad 0x334252cc0590b82 0x12ac0178e7b1cb6) (w 0x100c6388c63182e 0x170421e8c8f043e 0x296652c8a2914bb 0x10c12182bd06a9))) (q (q (w 0xf3401d8317062a 0x51427786f88077 0x90e0868043068a 0x273c4788c0b1151) (w 0x9f40ce872489df 0xe6c1f4850706e2 0xc5c1228e9f0c66 0x323c0178e7b0c8e)) (q (w 0x140018b7910ce 0x31c42fc821f0012 0x98c62385ed1a0e 0x91473d8880833b) (w 0x87c60b8e61093a 0x6721b8cc710806 0xab41b88c8f0c82 0x17b41e68d070762)))))) (q (q (q (q (q (w 0x10020cec263188e 0x149415b43718dda 0x28744f08a1f01ce 0x19c476588ab0562) (w 0x8141228be1155e 0x87c1b885f91cc2 0x129c5c08b908a0f 0x28744f08a1f16fa)) (q (w 0xac433888851442 0xbc73d83170632 0x6741b8850716f2 0x178c39480591502) (w 0x87c2018c71188e 0x28a452c826314aa 0x221404188f2833b 0x17241e689568a0f))) (q (q (w 0x11a20cec19d0b76 0x3adc5218be3104a 0x31c462385f90bda 0x400183cd0806) (w 0x31b447b44698b76 0x274c51189e5115a 0x27440b689e08ddb 0x19c403c8a1d1156)) (q (w 0x914521830f0562 0x120c24c8e611cd2 0x1804638805914b2 0xec0738c470bc6) (w 0x28a4201808d043e 0x15643fc4079833a 0xadc1988ebd0562 0x22ac4e889e111e6)))) (q (q (q (w 0x38543388a1d143e 0x2de42dd84691cd2 0x178c073811900f2 0x100c3008c470076) (w 0x295402c8a29043e 0xee0ce808d14b2 0x22044538dc10485 0x2433e800103ae)) (q (w 0x18c203cc601011a 0x5140e58b5907d2 0x150c4cf836a83af 0x1e40eb85470a92) (w 0x10c3008219011a 0x4341888401033a 0x27ec01d834511b2 0x10e0ce860100b2))) (q (q (w 0x3a2c1ce88b706d9 0xc18b81191c1e 0x14407782b680f3 0x22ac50e89d111e6) (w 0xac416586711f1e 0x1ca42dd80790b92 0x10041b885e31da2 0x28a410f8c71188e)) (q (w 0x164021803b14b2 0x10e2198cc88077 0x1e6527821f1451 0x23cc49e8c0b1155) (w 0x27c462c88aa833b 0x195462341d791e6 0x86452e85ec8433 0x1a7c4154243988e))))) (q (q (q (q (w 0xc2e283951b0e 0x75a15bcc47043e 0x75e4798051127a 0x23cc02f83b11441) (w 0x164338898313c2 0x86410f880514aa 0x11a612182b70076 0x16433881d71501)) (q (w 0x2014241846900f2 0xadc01d8219043e 0x3bc60041d78486 0x23cc455819d094e) (w 0xb5c0288a1d13c2 0x86410f880500f2 0x90c15b803b1502 0x13ac25781de80f3))) (q (q (w 0xfc42a085e10b4e 0x16ec3988c091e4e 0x17b440281d700f2 0x90c15b803b0432) (w 0x31c462386290bf2 0xf34004821f0806 0x75e0178b8e80f3 0x3cba03cc0791451)) (q (w 0x32c0b941df8b82 0xb2c6078f31019e 0x7e40c187a28433 0x1dc42f542438ca2) (w 0x32c0638796856f 0x1cfc3778d3c88d3 0xfcc35c45418e4e 0x151e33b88cc8a87)))) (q (q (q (w 0x39fa2a4c3f31315 0x18ca2d3c615048a 0x2a52123c429048e 0x14246814429811e) (w 0x2b4c6e346019a42 0x1ca43718c188c63 0x1b8e44083f08d3f 0x30b2392c4410eb1)) (q (w 0x2440fc84c1022a 0x1dc62fb83c10126 0x1b8e1ff8d9d0dc5 0x3cc23d1c3311269) (w 0x27144a642c18582 0x37e41938c4a900b 0x1e64044482581da 0xcc429684da9153))) (q (q (w 0x2dc0ae801a89b7 0x69c04f82e3070e 0x2c745be83bd0352 0x202c3e287830ebe) (w 0xa5c2c185d31026 0x14b4342401b8106 0x2de2dd8b34813f 0x175214bc3450621)) (q (w 0x2c2440484fb11f6 0x16ca3afc77d146a 0x124460445b38482 0x23361e68936915b) (w 0x19c446648d99be2 0x1a342f6838e919b 0x23ee1ff806891e3 0x2012269c39909a5))))))) (q (q (q (q (q (q (w 0x160458f49379c2a 0x544402494d8afe 0x363c13f835c92af 0x3424402427f8566) (w 0x271675f86689317 0x273e44483fb143d 0x1a764d8869d1139 0xa624d8c513184d)) (q (w 0x2dea14cc3cd116e 0xf34560826f0d76 0x2dea137c3970e5e 0xf342b484570556) (w 0x22de10283970e5e 0x66c5b5856705ed 0x397c1b681dd116e 0x76c14c839704de))) (q (q (w 0x459a42f78392 0x6bc0f0456785ee 0x391415388b70336 0x9bc72f82f70e5e) (w 0x1b92153c2990ace 0x82c1a9869d0caa 0xdb41538e5f040a 0xe5c14c856704de)) (q (w 0x190c2b9426f879a 0x38ec3348f4b02a2 0xe5c59083cd0d76 0x12a0a8c26f0e5e) (w 0xe5c1e68ee5135a 0x5442f687290b76 0x107c4cf42998e5e 0xeb424785b30bba)))) (q (q (q (w 0x16ec14c86c709d6 0x9bc39785eb0e52 0x16cc514429982a2 0x1bec2ec854b083e) (w 0x123c120823f09d6 0x1cbc363826f075a 0x8fc12086f4854f 0x9bc15383ad091e)) (q (w 0x77402542f78e5e 0x81c1758e450556 0x1cbc1538ee505ee 0x13b406080e285ef) (w 0x38e1a382f88183 0xaa437e85d903c1 0xeb4247823f0482 0xdbc0cd80c101c6))) (q (q (w 0x1cbc1cb82a705ee 0x139c37e419b84de 0x355c247823f0482 0x30407181c9075a) (w 0xe5c0dd836f1846 0x1cec50140c18e5e 0x90432281c90dfa 0x3744169848f047e)) (q (w 0x3b940dd83cd075a 0x38e39783970cd2 0xbac72281c50555 0x3b9406080e3040e) (w 0x1e5c69485ae8183 0xb4c1b4800b04ba 0xdba071c4eb194e 0x37440e480e3035e))))) (q (q (q (q (w 0x6ec06086c70e2a 0xe5c1e682990336 0x3060a8826f0e5e 0x38e32186151451) (w 0xf346e8856900f6 0x8dc120839702a2 0x3046e783ad091e 0x9720cdc72f04de)) (q (w 0x66c653800b01c6 0x37442478241046e 0x22742b48dcf075a 0xe5c1e681510182) (w 0x217a060c26f0e5e 0x15a2071c6c3058a 0x220424e86451132 0xdb40d6847f0902))) (q (q (w 0xe5c0dd836f00f6 0x25a20cdc5c9038a 0x2d120d6c8ab01e2 0x19a200fc083003e) (w 0x6be03d865705e2 0x273211fc3cd10d1 0x186212ec1811c22 0xac434d830111ae)) (q (w 0xc6403d8669138a 0x51c6508e5680f7 0x1eb418082b106de 0xfcc27d87f90f06) (w 0x25fc4d586430c2e 0x8e4122807b1c2e 0x1cbc15483c90632 0x1ee1e68059072e)))) (q (q (q (w 0x1eac447880f1209 0x169a14cc3031126 0x190c2be82990422 0x38647ab8147113a) (w 0x71418c885905ea 0xa660ee872f075a 0x11ea153c6450ff9 0x145a154cb0d07e6)) (q (w 0x2a0472e82a90ce2 0x38c0d780591cd2 0xe5c13780c1075a 0x35c42d742a98e5e) (w 0x1c7c365845f05e2 0xe5c39782a70ad2 0x2ac05282a8854f 0x6bc15382991c8a))) (q (q (w 0x1ec1d6839701c6 0x28a411f8e690292 0x9bc1e68a810182 0x7740e881c50e5e) (w 0x1e2c72e88e8854f 0x2ac15388eb1162 0x6bc14c8e45014a 0x38c40281d1072e)) (q (w 0x39a40a4807b075a 0x28a411f81dd038a 0x9bc1e68a810182 0x65c03a407b8e5e) (w 0x296072867a80eb 0x7e052801f10f1 0x7c444816513c9 0x29c0418c4e803f)))))) (q (q (q (q (q (w 0x1742052c8a110c2 0x3a22055c3fb066a 0x1f9a072c8a301e2 0x3940b2c5d10156) (w 0x21b214ccc7d101e 0x164338819b0806 0x157a0cdc39706de 0xa9e4f881ad0fce)) (q (w 0x206a154c671127d 0x3d4448888d02a6 0x20ec61c869701fa 0xaa425380a701aa) (w 0x3564028e691502 0x129c45087b513c9 0x15f444e86a90d2a 0x2ac4048b0f01aa))) (q (q (w 0x6bc31a8a290bfe 0x212c397839704de 0x8fc03d8299106e 0x3047348805054e) (w 0x2ae1e68a81016e 0xa9c05586711281 0x23740dd819b0562 0x28a41e6826f1502)) (q (w 0x201406080b71cd2 0x1d46d581e08157 0x1ec060872f0156 0x90470b40ab816e) (w 0x179c33c8e45046e 0x38c1d68b6b01ab 0x28a4137872f0156 0x38c06a83ac8157)))) (q (q (q (w 0x7a06ac26f0e5e 0x35440280a50ce2 0x28a42ff8a8116d6 0xf344ad80c11cd2) (w 0x7840c7823f00b2 0x1ec05b80ab0346 0x16940cb8a24803f 0x78400f807502ee)) (q (w 0x1ec05b80ab0346 0x4d406083970e5e 0x1d657c8766803f 0x192a03dc0ed033d) (w 0x1a9c40240a58bfa 0x2de56388048157 0x2a944b187111b05 0x30616787ff0d46))) (q (q (w 0x226a06ac1411179 0x255406a851f0002 0x23642e28993131e 0xd4206ac8e30b76) (w 0x1c7c33187170002 0x1c9c74e839b073e 0x17140a885f707b6 0x249c5f440e38b76)) (q (w 0x15643fc884d11da 0x2b8209ac8050596 0x167c1d14141894e 0x20120a8c43f0b82) (w 0x179c4f541979666 0x6be25e88048337 0x20120f0c68d05a9 0x1afc4024237858e))))) (q (q (q (q (w 0x9be35188048483 0x201214cc6a11009 0x179c40242a98d4a 0xb1634686ce8557) (w 0x17b2163cab11009 0x1aec40242cf8d1a 0xb56360880485a7 0x201207fc0ff1009)) (q (w 0x12dc40242eb8966 0xbde25d880485e3 0x201217cc68d0995 0x130440243358986) (w 0xb2e165880486a3 0x20121a9c6bd1009 0x2f3440242cd859a 0xdb634685ea86d3))) (q (q (w 0x20121cbcc7f1009 0x351c402439b9526 0xe8e3468d3e873f 0x20121d6cd4b1009) (w 0x337440243c994be 0x117e4df8804883f 0x2012247caa51009 0x1a346d944b39a92)) (q (w 0x12ee3468d96896f 0x201225ec68d1b45 0x34f440244c19182 0x132e6ed88048987) (w 0x2012276c7cb1009 0x1a34662455997ae 0x159e5fb88048abf 0x354a2b4cd1d1009)))) (q (q (q (w 0x1a346d845738d1a 0x31606288048b4f 0x20122d7cb951009 0x1a3438c45b398d6) (w 0x179e3468df48bb3 0x20122f5c9631009 0x2afc40245ed965e 0x17f63468ea48bef)) (q (w 0x201230bcd4f1009 0x1a342a24619983a 0x190e78988048a8b 0x20121d3c3a71009) (w 0x340c402464b9c06 0x198e5ec88048caf 0x2012334cd911009 0x11b4402445788ae))) (q (q (w 0x19e67ad880488db 0x201234acf591009 0x3cc4402469b997e 0x1a8666b88048d3b) (w 0x2012351cf4b1009 0x29e440246a59286 0x195632a88048d4f 0x2012358c6b11009)) (q (w 0x1a340a546bb8db6 0xe3e346838e8297 0x2012134c68d04d1 0x34c40246bd9832) (w 0xcee19d880481a7 0x2012230c68d08c1 0x1a3417746bf8e7e 0x1b06346878485df)))))))) (q (q (q (q (q (q (q (w 0x207a361c68d1055 0x1a343b246cb8d1a 0x1b6e3ff88048d9f 0x2012303c6071009) (w 0x1f6c40246e5916a 0x1c4643b88048dfb 0x201238ac8c31009 0xa4440243a5874a)) (q (w 0x1c0e38188048523 0x20122f2c5e51009 0x385c402456b8ad6 0x82610488048e2f) (w 0xf4238cce011009 0x98c40243d18d1a 0x9de13b880484c7 0x109a38fc68d1d99))) (q (q (w 0x5cc40244278d1a 0x1cbe3468d8a82e7 0x201239dc68d19c9 0x1a34161416982d2) (w 0x1cfe6b088048587 0x20123b2c68d1399 0x2814402427984f2 0x1f2e47788048f0b)) (q (w 0x20123edca391009 0xb0440247fd934a 0xb7616e88048583 0x2012375c6eb1009) (w 0x1a3437647718ee2 0x180630088048ddb 0x201215bc68d056d 0xbcc40240bb8176)))) (q (q (q (w 0x15062a0880485e7 0x201210cc2191009 0x1dbc402469f8d3e 0x976346825c8edf) (w 0x2012072c68d01c9 0x38c40240c18182 0x66e0cd880481c7 0x1852130c2610779)) (q (w 0x17e60948e9d0bf2 0x2882346c89f1305 0x19c44f0899d0282 0xb1427585750276) (w 0x183c23f413b8d52 0x50409d86f88283 0x33439482730e56 0x143454082bf079a))) (q (q (w 0xc1c16680d10192 0x2a402c800104d2 0x28c0e581bf03b2 0x140a2823b0092) (w 0xafc16680c90186 0x2782024c2c9060e 0x26745108983108a 0x28e77f86710536)) (q (w 0x238c4b886b71335 0x30c4f940a99322 0xb8437d81e10092 0x2cd2024c72b068a) (w 0x1d3442740c38b8e 0x1eec57c8a7e8277 0x275c28e89e48283 0x37606e81a0828b))))) (q (q (q (q (w 0x222a11dcb1b075d 0x24a4605426987f6 0x9261f38248858b 0x2bca170c01f12dd) (w 0x16ec285806905d6 0xfee21685ae860f 0x2382275c5bf0a15 0x25dc4bc862f01b6)) (q (w 0x21d22dfca811176 0x6ec479460f9e82 0x1ade08a8cf88c5f 0x262c36d80c90cc5) (w 0x5d448045698ad2 0x1aac492466382e2 0x363c3d3868a8e9b 0x260c1e288d08f4f))) (q (q (w 0x1a345168f3c8fff 0x20164c188d112d2 0x206e3fa857d10a9 0x31f440785d101c9) (w 0x20ae7b289f4903f 0xff61fe866d00a1 0x20de4e48bd51345 0x2caa422c5871681)) (q (w 0x47c36145c38b86 0x218616b8a0090bf 0x2bda43bc735166d 0xbe2445caf50b36) (w 0x1b7a447c2630d9e 0x27a448c4f91622 0x120204fc8f7142e 0x155c77148998b8a)))) (q (q (q (w 0xf6444c808b1c4e 0x226628080ad0196 0xf6423c8af303cd 0x226408885c5079a) (w 0xf340f3489d90c2 0xcc42648a1e83cf 0x67c4ce8b550632 0xf34073867103ce)) (q (w 0x2b406580590222 0x1f446e88990a02 0x16414d889d09c6 0x17142408899079a) (w 0x79e0af8c668223 0x132643c886f07da 0x19dc76b84410fa9 0x155c2208b6a90df))) (q (q (w 0x2b408883d910de 0x291a056c0cb0a02 0x2b402c411183ce 0x79e4378e26815b) (w 0x21e64c8811112e1 0x3aa437c86f00b1 0x35347bc48998956 0x277c5348980913b)) (q (w 0x120c3118b6f1cd2 0x1114240847b0b76 0x131417c83eb126e 0x18740fc803b00f2) (w 0x305c17883f0913f 0x12ac0eb8881059e 0xbc30e83d90b82 0x43444f88b190c2)))))) (q (q (q (q (q (w 0x28a430e81f9005e 0x2b446e80cb01ce 0x2834488410d8fc6 0x1faa44fc0ad021a) (w 0x277c4bb88c504a2 0x1ec459c855d1322 0x946050814f0ef6 0xdd4264801510f1)) (q (w 0x16412881a10396 0x10b4220806300da 0x24441e6849f01ce 0x13142728e2111ba) (w 0x2b4086889f111e 0x17424040638196 0x188c4cd801506ea 0x188c441401580b2))) (q (q (w 0x560e583cd002a 0x1a941ba86770611 0x542408a4b00ba 0x16400183cd0396) (w 0x26645a78308802b 0x22c52586a50cee 0x17602c80030902 0x266c4c08473119d)) (q (w 0x2840a7805d0c46 0x223c0318059002a 0x131417c84e5113e 0x24441e680e71c42) (w 0x32c46e80ad021a 0x1943b28654802b 0x223c5b584ab1152 0x43400a85c1087e)))) (q (q (q (w 0x5643080cb015a 0x107427e807d189d 0x10fc1f9849f07b2 0x17643085651502) (w 0x1742bb8147138d 0x10fc2e083f3093e 0x188c330405d9502 0x39c02e406380b2)) (q (w 0x17600a850911ba 0x98c0b48b370001 0x1e0c0e580a1015b 0x127c1f984fd0ff2) (w 0x162086c2f91502 0x1ecc3a780ad07da 0x236c0e780a0829f 0x127c2dd888f1502))) (q (q (w 0x1b842838c5082d3 0x2a0424f82d700b2 0x9465df83bc8343 0x28d41ba87bb0152) (w 0x19941f6807704fa 0xab40f2800d0562 0xb0434e8ce900b2 0x182c31587270f72)) (q (w 0x11b437c8dff16ee 0x5a405681a1068a 0x138c5a1810d029e 0x131417c83e907d6) (w 0xf34073805d1842 0xdc09183f311ba 0x218400a85090196 0x7fc17c83a4801b))))) (q (q (q (q (w 0x3410182010a12 0x32c00a803707b2 0x188c40b405d90c2 0x2c3403e81471ce6) (w 0x269c0ff86c918a2 0x1de43082030402 0xf6403b834507b9 0x3cea03bc3f3093e)) (q (w 0x37a431484e317ce 0x3b1433e84af0e62 0x17403b85c107b2 0x142401b8123001a) (w 0x39c06588dd002a 0x39fc44e407790c2 0x7fc0fc805d00ee 0xdc00687e303ea))) (q (q (w 0x3606583d9002a 0x4ac01780371131 0xd4458800d0196 0x34065812b006e) (w 0x20dc4e48970802b 0x12042dd8b7680bb 0x24dc514407788f6 0xbc03b84450153)) (q (w 0xd400184c507d6 0x4ac01b801505f2 0x320203bc00d0196 0xdc0eb84810906) (w 0xd405440ad805e 0x13141f584450153 0xbc01b84810006 0x5417c800d0256)))) (q (q (q (w 0x160c05640158196 0x7640008014815b 0x56006812500ee 0x23ec23f81e708f1) (w 0x32c1ec88a70e42 0xbac28485010b8a 0x2e7203bc861002a 0xaac690410d8caa)) (q (w 0x1dc0868094824b 0x19ba03bc015021e 0x1dc240810d8882 0x34065810f024a) (w 0x1de00a85090b8a 0x1dc09085090151 0x1de00a80cb001a 0x2a42054c0ff04dd))) (q (q (w 0x32c006812116ee 0x140428480770746 0x11e2095c0150b8a 0xf645bb88fb021a) (w 0x4ac08785c50746 0x140428480770196 0x155c337410d802a 0x32c1ec810f0257)) (q (w 0xa0a087c0150a02 0x27820a7cf01015a 0x127c0a7816985ae 0x32c006810f0242) (w 0x1c720a7c0150b8a 0x333c3958d390c82 0x79637988e28343 0x2cd4193875b1339))))))) (q (q (q (q (q (q (w 0x248c4558a1f02ba 0x23cc4b489ff1372 0x1db4571855d05ae 0x204c40487c50f06) (w 0x29120f3c0e70baa 0x120421681e705ae 0x3c0401781690b8a 0x120c240814f0342)) (q (w 0x43c0908c9d005e 0x32c161800d093e 0x142403b83a309c2 0x43400a85c50a02) (w 0x171408683930fc6 0x395a03bc0150a12 0x174c40987830352 0x1642bb857d1dfe))) (q (q (w 0x12ac03e843d00ca 0x1942086cbe50906 0x434087c1f503f2 0x1dc255843d005e) (w 0x171406583d901ce 0x1de5b580150a12 0x1f8c47e8c170dc5 0x142428080690bfe)) (q (w 0x254a034c5c507b2 0x1d62086c95d0222 0x76404a414f8e5a 0x1dc017800d0242) (w 0x17145ed41a18196 0x26720f3c5c508fe 0x6840f3427d9e12 0x68603b80150a12)))) (q (q (q (w 0x19c4442813f04f9 0x15bc02c84991cae 0x4840ed850901ce 0x32c00681a10006) (w 0x79e00a85c500ee 0x17140d085090add 0x4dc213427d802a 0x9f457984b105d6)) (q (w 0x1dc00a83d903ce 0x340d080030242 0x15ba006c8610196 0x14242e2800d0bbe) (w 0x360d08077002a 0x3400ac5c917b5 0x486373814e80ef 0x11fa09bc0cb1905))) (q (q (w 0x342e485090362 0x75c09b41a180ee 0x1dc00685c90342 0x2cdc0908b6a80ef) (w 0x1dc08c80cb07b2 0x4745404077801a 0x5403b4121801a 0x3a1c2624015801a)) (q (w 0x278203bc86107b2 0x3bdc69680510ffe 0xdec4bc4137877a 0x1f1440481370baa) (w 0x295427b87f9161e 0x16bc1f980bb1cce 0x3a1417c82730902 0x39c5b58e730882))))) (q (q (q (q (w 0x120c02c8121093e 0x124c065811d111e 0xf6445384e109be 0x42400a85c90372) (w 0x340d58861001a 0x13140bf80768213 0x54065810916ee 0x1d5203bc00d023a)) (q (w 0x16400681190196 0x42404880768213 0x1b9c5b54077801a 0x1de0848077001a) (w 0x2dba084c5631c41 0x298a08cc015087a 0x13141f58445126e 0xd401b811905f2))) (q (q (w 0x32c27881271b92 0x2dba08cc01500ee 0x46454086b70882 0x13e208cc015001a) (w 0x49c73481d7151a 0x32c24f80e71502 0x1dc00a800d0b92 0x16410a8d80823b)) (q (w 0x155c22a89010faa 0xf64073880712a2 0x3408d80770196 0xb3c32a41218a02) (w 0x46c03b80eb1a8a 0x4860908441001a 0x172444088b10889 0xdc0068093006a)))) (q (q (q (w 0x32c03b81271b92 0x137c1b541378242 0x4dc07541a190c2 0xfac21884c4826f) (w 0x131c05688a08357 0x202458784f91076 0x47405d88d310d2 0x11fc0d082f90906)) (q (w 0x24c01b8137087a 0x48454081270212 0x32c24f80e70232 0x2b603b800d0b92) (w 0x2242084c733055d 0x27c44fa8a3d064e 0x474734895f1146 0x5424f80e70212))) (q (q (w 0x24c01b81a11502 0x342e480cb024e 0x24dc1f484e300ee 0x2b421e82f9098a) (w 0x1dc0938037006a 0x4745b741098196 0x1ccc6d54015802a 0x6ac0848445002a)) (q (w 0x2b403b80cb1b92 0x1a47bc4015801a 0x46c06584b1087e 0x19546a24069801a) (w 0x46c03b80eb015b 0x172428085090746 0x1a6006801500d2 0x3408d80771a89)))))) (q (q (q (q (q (w 0x1a417582cf10de 0x54006811b0196 0x1a4220812a80d3 0xf6400a811b0a02) (w 0xe9200ac00d0196 0xbe410081ff0406 0x32c1ec843d0882 0x3400a810b020e)) (q (w 0x107200acb6b10c2 0x1a6430801507b2 0xf0c083c6230831 0x8040ff820303f2) (w 0xf64034802f0122 0xbe00a800d0196 0x6cc00a85c90901 0x41a034c02f001a))) (q (q (w 0x8040ff82031152 0x5fc034803703f2 0x32c1ec802f0302 0x16ba017c861001a) (w 0x81c1108e7f1a0e 0x7d4247829d05a2 0x2dac1f586a50556 0xbe426283e91686)) (q (w 0x32c1ec8509006e 0x5403b800d0b92 0x6c4240402f805e 0x342e48015005e) (w 0x1414299836a801b 0x12ea00ac8610b8a 0xfc2017c3eb086e 0x2184533403790c2)))) (q (q (q (w 0x41e4308b1680d3 0x2f7a084c86115e5 0x2184544410b90c2 0x476430836a8233) (w 0x42090c861073d 0x21846dd401190c2 0x4ae4308a2a824f 0x370209bc8610b3d)) (q (w 0x218427641a190c2 0x6c643085ac8357 0x2a520d9c861128d 0x218467f41e790c2) (w 0x806430841c83ff 0x2e9a094c8610251 0x2184648421590c2 0xab6430897284fb))) (q (q (w 0x3b2a157c8611d71 0x21847c842c190c2 0xbe643085208587 0xf02184c8610db1) (w 0x218421c436b90c2 0x95643082548727 0x1e521cfc8611051 0x218431d43a390c2)) (q (w 0xf66430885a8783 0x1bf21eec86110c5 0x21845f343ed90c2 0xd26430834887e3) (w 0xe9220cc86111e9 0x218438143a590c2 0x109e43088a6883b 0x58a218c8610f31))))) (q (q (q (q (w 0x2184107416390c2 0x8ce4308232841f 0xf221cc8611195 0x2184185403d90c2) (w 0x111643087868617 0x1baa22ac8611ce5 0x2184214447390c2 0x11ee43088a88853)) (q (w 0x542258c86109a9 0x2184183415190c2 0x12ee4308568860f 0x2da263c8610a69) (w 0x293409844c9893e 0x11a26ac451025e 0x49c271cc99001a 0x302c1ad8c94824f))) (q (q (w 0x8ba1adc3211df6 0x15f46c6422f8642 0x13b61a9803689cb 0x11ea27bc21d126d) (w 0x156421c45018556 0x14162e282ab09c6 0x14264dc86711271 0x1302290c8ad0215)) (q (w 0x150439445358ab2 0x1e5a2b2c5c50a83 0x39c03b81a5028e 0x138c0958aea80ef) (w 0x15a66c987888257 0xffc271852f0239 0x7c4c9411d8b76 0x119c652452f93ee)))) (q (q (q (w 0x4822cfc2ab0966 0x6ac3ae83e9098a 0xaac39387310c26 0xc0028b37126e) (w 0x49609285ad8762 0x2cc40d583e90241 0xa6405580a50cbe 0x24dc1e4823d0556)) (q (w 0x2cc40d540a5832e 0x9ba055c5bb07d2 0x18a4394830d0e1a 0x2ac26280370a1e) (w 0x65c1068473014a 0x4941e489370556 0x296005800f0b76 0x18cc055c3e70b5d))) (q (q (w 0x1bc1e1869b0d2a 0xf2411e82ab014a 0x17da052c125126e 0x96c166820b0fee) (w 0x1d741f0821903e6 0x8f4155846f0c66 0x24dc09285ad0792 0x16ec59880a50b76)) (q (w 0x123c16681f284b7 0x1c34394429987ca 0xf5c23983070982 0x96c0cb86a5041a) (w 0x16ec05282991662 0xaac49b85ad024a 0x8341fc8036814b 0x49605283d50556))))))))) (q (q (q (q (q (q (q (q (w 0x39fc01c844103e5 0xf54155866b040a 0x29410686a5032e 0x19aa01cccf30556) (w 0x65c01c82cd1cb2 0x49424783e9041a 0xe61d88cf30556 0xf541fc8433006d)) (q (w 0x265a092c4b3014a 0x1cc416682371cb2 0x11c42f08397029e 0x123c22f85bb0806) (w 0x1bc09283e90ab2 0x2941ea82ab0966 0xfac2d741258072 0xe409286450762))) (q (q (w 0x19141d880aa829f 0x1b42055c039024a 0x86411082071662 0x33a420183b10086) (w 0xffc260803708ce 0xf5405585bb0556 0x2ae0a78125014a 0x7ce103862b0da1)) (q (w 0x18540f9841d1cfd 0x53c1ff80ab0982 0xe41d8812504ea 0x62201cc2ab014a) (w 0x3a475540a58db6 0xd0c38f40ab8a12 0x294c0d340e98c56 0x10f443d81de824b)))) (q (q (q (w 0xabc0fa414f9a16 0x43a0c4c25904ae 0x248418a410f9752 0x62638982590312) (w 0x6920f9c35103e9 0x14c16c42219836 0x328466f830517ba 0x8de28487830f5a)) (q (w 0x2a1412dc4731451 0x16ec5e882050cd6 0x28a2102c5c5141a 0x34a102c2050bba) (w 0x16ec1a582050caa 0x882069c5c5141a 0x34c5b5420582be 0x17142ac829081a7))) (q (q (w 0x88639387db0caa 0x1ba439386550189 0xabe2e2853484eb 0x2a0427d85c90291) (w 0x17bc30d83f3161e 0x17142898a0d04ea 0x1ba41578239048a 0x1a643368a2084eb)) (q (w 0x20245b785d11882 0x16ec110851304ea 0xa7c51042af8132 0x4c4097841705ca) (w 0xeec1df85810afe 0x268c2e885d501e2 0x24bc50589f7115e 0x3104531429f8a12))))) (q (q (q (q (w 0x16ec5068099053e 0x34c11085c51502 0x31044b7429f8632 0xabc239829f12be) (w 0x9d43dd87671012 0x88404c86e90bca 0x28342dd8bd10a26 0x96c5b542758b8a)) (q (w 0x2f441a9854b07c2 0x4f437a425b8b8a 0x16ec13a872704b6 0x32401e425b941a) (w 0x1f2c2e48079061e 0x18ac2b083650436 0x28345e88a290686 0x96e12d85bb0b8a))) (q (q (w 0x96c1a1813d0df5 0x1f244c1413d8e4e 0xb5c02889f1133a 0x2fec35485c50506) (w 0xaac65942758e4e 0xabe1108282853f 0xc0425481ef0e85 0xe0c07883211076)) (q (w 0x7bc14f862083df 0x1eb4587886916d6 0x17cc13588131012 0x147c62e8c410efe) (w 0x1c9c5fd86a9044a 0x67c1ab85c51502 0x88412d813d04ea 0xabc50685bb01a6)))) (q (q (q (w 0x34e2dd8f010132 0x14242c0857f1951 0x7be15585f6827b 0x2cb401b84731b69) (w 0x361c0f942258b8a 0x7ce2e28b2d0a1a 0x361c6d4856706d5 0x12ca12dc2ab0b8a)) (q (w 0xeb4112865d0866 0xbcc09042758556 0xa7e155800b06a2 0x11cc11282eb0a19) (w 0x33a2112c5c5165a 0x7d403784b308ce 0x96c2e28b2d053e 0x1be1558225041a))) (q (q (w 0xa7e1558b9d03cd 0x7d40f983510d3d 0x1714596806f053e 0xaac112820d04b6) (w 0x39c0f3406f84ea 0x2be45ee83031502 0xa3414383bf0f76 0xa6c69b41f380fa)) (q (w 0x27c424184270baa 0x14e403485331812 0x283402383ff0a26 0x3b407d88ab1502) (w 0x25a44dd83b501ce 0x6a42fa8b54841b 0x2dac0f9820d044b 0x28a41da813f12d2)))))) (q (q (q (q (q (w 0x2d542fa8cde841b 0x114a13ac0fb03e6 0x310420985150d6a 0x28d458e88090ba6) (w 0xa7e28485830ef6 0xec40c856916d5 0xabe1ba89bb12d2 0xe24467816b09dd)) (q (w 0x51c61786a10c72 0x1e0c40585830b8a 0xb664048ae31026 0x22cc38c87f10c85) (w 0x1c141ba837d0d52 0x2c744048ae30e16 0x3432142eb9016 0xdd438482f38d52))) (q (q (w 0xb2c16c871902e6 0xb4175880b163a 0xb2e2c185cb079a 0x99c559828100b1) (w 0xdf46e38dcb0456 0xbac2f982cb1166 0xf34016858305f6 0x204c3a887c50b96)) (q (w 0xa041fe85d08503 0xa062c185cb0b8a 0x1e6a165c51f0ba9 0x27c427881ad00a2) (w 0xbae213879e85b3 0x2702183c405126d 0x11e4285808b0216 0x1f9c2e8430d8902)))) (q (q (q (w 0x96c01a8306861f 0x11ba12dc82d006b 0x11ac21d430787fe 0x10dc08782591aca) (w 0x2efc1908a50821f 0x6242e789691026 0x1064241802b1156 0x2bac289853f0dde)) (q (w 0x31ec4ce84e30866 0x1ca439889f10b06 0x43c4f08d071442 0x1b427f410f9376) (w 0x1b612c86a50556 0x288447985030ef1 0xc5622d85a08313 0x6241b2c19505c6))) (q (q (w 0x2c743b985031246 0x288460f822b0ef6 0x28d43dd842111a2 0x99c1da88f3034e) (w 0x28d43dd84210312 0x62647983b5034e 0x15413687451e31 0x1c2c05c8021089a)) (q (w 0x694691855b032a 0x28d45718773163a 0x14242c387bb0f7a 0x156c05c85da8043) (w 0xd9205cc5871a46 0x200c571877710a6 0x30ea05cc5870172 0x64c2ad80b1089e))))) (q (q (q (q (w 0x214c3bb8ae3032a 0x161c05c870b10ba 0xb8c18a870a8163 0x1dec3b98b1d032a) (w 0x21c04280b1034a 0x108411580590526 0x161c0c48021183e 0xed44918a210a06)) (q (w 0x278446888f30c6a 0x162409c87008043 0x23444c188f3028e 0x5ec4ce81830d1a) (w 0x2daa058c05902e2 0x328205cca2905ba 0x274415980fb0b22 0x2c41e6823112d2))) (q (q (w 0x23cc063814700b2 0x28a40c1898302f6 0x1e5c5b540b18172 0x4e619a80b10173) (w 0x6fc0db868d04a1 0x2c7453982a882e3 0x30a4473877b0562 0x1620bdc37f01f6)) (q (w 0x7344684193841a 0x2c406880b88457 0x99e0df80508463 0x4c47980610401) (w 0x20b2030c74f0162 0x25a44e88061087a 0x4242e989f080c3 0xd2437c426d8906)))) (q (q (q (w 0x6b428986e10c16 0x13f427a83f10b46 0x11e41f983f904fa 0x2ecc486827104da) (w 0x12e4068857d0bb2 0x15ec2bb825d093e 0x4e4058800b0026 0x203c63e85c113a2)) (q (w 0x8c4486406180c2 0x2c40058061087a 0xfe41368be480c3 0x1d4435942318026) (w 0x288441c864d06fe 0x41c34b88d108c2 0x8c42f18393006e 0x260c2e0800b0112))) (q (q (w 0x12e424f857d0272 0x8c600980b10ac6 0x127c11885e31261 0x10f43cb80890256) (w 0x2c0098b6b1e56 0x260c15985c10162 0x11545b542318272 0x2c0098005012a)) (q (w 0x8cc18b425d8162 0x1f0c51480610582 0xdcc25f80cb04a2 0x246c21e8b7306ea) (w 0x34412e8c230162 0x7040e482d880c3 0x10f4030899d079a 0x1704058825d1236))))))) (q (q (q (q (q (q (w 0x2f92030c4bf13a2 0x4c5b584550a92 0x23c2e1425d893e 0xadc38d85a28527) (w 0x90c79582710d12 0x24343c4858f087a 0x2c40058013000a 0x34406585c10272)) (q (w 0xa4c12e88f284e3 0x32c0588013084e 0x25a425f89d10972 0x28a2030c06104e2) (w 0x9b212ec0610462 0xc645f28b7d15a6 0x25a418b83110c22 0x3cac12e836d0afa))) (q (q (w 0x4c4ce8b6b0112 0x12e406585c10016 0x4e4030805901a2 0x9744b4426d910a) (w 0xdb212ec26d079a 0x4e400580890462 0x37ac0c4423180c2 0xfe41e68393133a)) (q (w 0xdb42be896904fa 0x8c45f2807d011e 0x10f422a80891e56 0x9742138b6b0c6a) (w 0x2c00984b900c2 0x2e42e081390162 0x50443a40618162 0x15540a9842e8113)))) (q (q (q (w 0x10843dd8ae3108a 0x2efc3118d071442 0x145424387d10fbe 0x1f9c3c580170ba6) (w 0x6dc4f8888511a2 0x27fc25381c3037e 0x7044ce806113c2 0x16ca058c50913a2)) (q (w 0x5c6838a090caa 0x6dc4f888850fce 0x1416381c3037e 0x704030800b0026) (w 0x10bc6178a20802f 0x1eec127895715c6 0x62c40e865516d6 0x1f7c02c8bbf04a2))) (q (q (w 0x27fc44284870fa2 0x14540df850902aa 0xe342e985d1143e 0x704346899d0fce) (w 0x2e64f0898311a2 0x4e65b580391451 0x2e40a0c1c313e1 0x348200bc01700c2)) (q (w 0x19dc50882ab08ee 0x164005800516d6 0x5e0db80168173 0x942058c0b113a2) (w 0x23c05c85eb06ea 0x5c205cc7c5133a 0x7044ce80b91c12 0x108205cc8130f8a))))) (q (q (q (q (w 0x6dc3708bbf1a0e 0x2e405381c3037e 0x204c40487c5161e 0x267403089e10162) (w 0x31ca058c9d10382 0x28842108503089a 0x1b840a98d071876 0x1f9c6608b410aaa)) (q (w 0x70c0db89f111a2 0x129c4ce8923015e 0x142403089e113a2 0x3f40e086750cee) (w 0x1644e889690162 0x2e400b40b195c6 0xe141c0401793a2 0xa842e885d30636))) (q (q (w 0x1eec4048b7d04a2 0x221402c89ff1246 0x2c400b40b98a12 0x23444f887e70172) (w 0x6fc5df81b70386 0x25a40e0899d00c2 0x11c514401793a2 0x1f9a05cc1010163)) (q (w 0x1f0c40785d1036e 0x14fc4f8813f16fa 0x221405c85130a72 0x18400b8059037e) (w 0x1a3200bc1c1133a 0x144c0a18af10e26 0x2c403087e7133a 0x4ec51040b193e2)))) (q (q (q (w 0x3c9425389830092 0xac416685e9057e 0x4c0028297068a 0x12603089e10016) (w 0x2bc41ba87890d19 0x2c00980050dc2 0x1844f887e7133a 0x144c25387fe8173)) (q (w 0xa5c02482cd0bd2 0x2efc05889d10172 0x27840058013000a 0x6fc08081c1133a) (w 0x27c40db87e711a2 0x5e03080170386 0x1e842e8880f1021 0x1a344ce89830fce))) (q (q (w 0xa5c0a08a1f079a 0x33c06681470202 0x59c030800510da 0x1f9c0a04049802e) (w 0x2c600b816700c2 0xb7415984a70275 0x1844f08a2916d6 0x2f4c51440b99306)) (q (w 0x2012066c9d1002e 0x2e45104101894e 0x162c50f81010f0a 0x51c4f0899d0d1a) (w 0x2344030800510da 0x27c40b380cd12d2 0x5c02480b10386 0x1ba00bc5c90382)))))) (q (q (q (q (q (w 0x1e0435c4049822a 0x348419083f316fa 0x28a058c05912d2 0x1ca410c82cd0152) (w 0x6e44ce88850162 0x188c45580050376 0x274402c85c90caa 0x27c400b8049067e)) (q (w 0x1845148b6b0072 0xc6443a89828147 0xf3420f8219133a 0x150c69040a980c2) (w 0x1f1458780a912d2 0x1f9c2e888131012 0x22ac00280a311a2 0x12419f89d10caa))) (q (q (w 0x2dac01c89f1002e 0x38ba051c0611452 0x1f1441983bf0662 0x7c401387f90fe6) (w 0x1f3c3c68793107a 0x2a6284848b0fa2 0x2a426d8d07143d 0x2884317899d0536)) (q (w 0x33042c0857f0b06 0x221402c86230cee 0x22ac0d189ff1246 0x274419f85c9094e) (w 0x1844f080170146 0x2492054c1b90a12 0x1cc43968a1f0bfa 0x2a40de89f08163)))) (q (q (q (w 0x39c0bc878e8153 0x1f9c2e487f50ffe 0x5c0e389f100a2 0x278405189d1094e) (w 0x7a205cc0a900c2 0x274402882a7079a 0x26a066c01700c2 0x26e1e682c90762)) (q (w 0xec457188451441 0xf344ce82510f76 0x26c4c1868d02aa 0x1844f083cd0226) (w 0x2e406688d113a2 0x22204dc0a30152 0x7244ce41018642 0x1ca2080c9690202))) (q (q (w 0x26c4b484a70162 0x2e405480cd0b7a 0x5c45580a313a2 0x40204dc06113c2) (w 0x942058c2fb01e2 0x1fdc51041018f8a 0x40440188450283 0x25a41e6899d0d1a)) (q (w 0x51c43689830162 0x2e406685bd0136 0x144e880a911a2 0x5c455806113c2) (w 0x10cc075409b8146 0x1a0a054c47d03ce 0x2c608a839f0922 0xd54231858f01b9))))) (q (q (q (q (w 0x120c6838aeb17c6 0x17442ea8a210afa 0x2df43e1880f1882 0xc5c18c81e90436) (w 0x2f4c06887e90a26 0x1645148c2d008e 0x1844f0808f110a 0x27c44ce85c7002e)) (q (w 0xf3404d81150162 0x11c0f38a28808f 0x183a023c09b022a 0x2344346832102aa) (w 0x260c0e481bd133a 0x23440dc8bbe8173 0x25a41908875077e 0x33600b88ab008e))) (q (q (w 0x30b46a2849f1a69 0x3343dd8b7f1452 0x26c08a8005133a 0x11c4b480a30566) (w 0x203c01f850c819b 0x4ec427849f0f66 0x23443f380c31442 0x2e44f880cd0376)) (q (w 0x1844f083570566 0x45405180171156 0x11c4b4809b0b8e 0x12740878a5a807f) (w 0xdcc3238aeb097a 0x351425a80d10162 0x2dac04788fd185a 0x140bc81b51452)))) (q (q (q (w 0x5c030800b0026 0x26c2e381150146 0xfc4c14047808e 0x14e4286403f808e) (w 0x11e4e8810506a2 0xd4434482f50551 0xc5c4e8823917c6 0x23cc07380ef0622)) (q (w 0x22ac16683cd007e 0x1afc41782a8811f 0x1cc416683510986 0x3c2402c409b8e5a) (w 0x274404d87288163 0x23cc1be890901de 0x287c1988141007e 0x23cc49e89831156))) (q (q (w 0x73c5988061007e 0x26e13181d5133a 0x267445583210161 0x1ec0e9888503aa) (w 0x73c04d89690163 0x26e2dd803f11e6 0x1f41cf84910151 0x23cc03089e11552)) (q (w 0x2484408874f007e 0x24f41e6899d0016 0x260c030803f11e6 0x1d3c0e7819c8173) (w 0xfc479893d1022 0x26744c1837d00c2 0xdf405c89d1079a 0x30e1e6899d1306)))))))) (q (q (q (q (q (q (w 0xca43dd826103d9 0x28d402d863d065a 0x81448481111156 0x30c0738103034a) (w 0x27fc05c89d1094e 0x24f41be805f0136 0x26744c1803f11e6 0x16ec03089e1079a)) (q (w 0x1cc43d18a1e80b7 0x39c08188ab0e52 0x16ec1e6899d13c2 0xdca05cc09b00c2) (w 0x3764188839d0466 0x4c0028b6b0ad2 0x2e4061c2c902de 0x248406140b980b6))) (q (q (w 0x2c02d80b913a2 0x140b787a480b7 0x49205cc00b0026 0x23cc02c8bbf0a0e) (w 0x16c44b8a20819b 0x13e428c852281a3 0x221c0888b090896 0x129c0ce80ef0efa)) (q (w 0x260c47989e113fe 0x274206ec5091156 0xfc03080dd01a2 0x2e404d818f0b96) (w 0x16e0e7805b1442 0x2c204dc8331acd 0x23cc02d8969039e 0x254240405b807e)))) (q (q (q (w 0x1cb42dd85e10932 0x15f4216851307e6 0x25d405384fd1442 0x1425388451682) (w 0x2ce446889e10016 0x6943be8b090ef6 0x23cc030805b0a2e 0x76c45540b1807e)) (q (w 0x25424d847881a3 0x4741ff810b07ba 0x16e45148b6b09c6 0x4c00280b113a2) (w 0x28a2058c03f0016 0x2c03d85390aae 0x2c407d89d10026 0x1ee002803f11e6))) (q (q (w 0xd9c1678e33071d 0x23cc28b80210e26 0xfc1e6899d00c2 0x16402f89828163) (w 0x267451088f313c2 0x2c4030803f079a 0x2c602d807b12d2 0x17f445584af143d)) (q (w 0x28dc57080ef0d52 0x161c05889d1094e 0x145c46889e11442 0xf344ce806111e6) (w 0xfc02d807b12d2 0x3ec484407b8762 0x242404789688163 0x145c09683311e72))))) (q (q (q (q (w 0xfc03d806111e6 0x1cb42818731143e 0x2cdc39a899d00b6 0xcdc32a85f6811f) (w 0x4fc05840dd859a 0x11c06e899d12d2 0x2674281808f1156 0x1c9c39a87310e5a)) (q (w 0x16c28b807b166e 0x11e01f88f300c2 0x16413183591305 0x28d43d781a71266) (w 0xc641a083bb0f76 0x267416683370622 0x11c01f88f3079a 0x18341d3405b8206))) (q (q (w 0xa5a047c33b0bda 0x332058c103059a 0xfc1e6899d0396 0x29206ec6a70632) (w 0x37434681730caa 0x2c08180b100b6 0x16e1e6803f00c2 0x27c44e880510af1)) (q (w 0x150419540a59156 0x2ac3f784ad099a 0x2b8c0d3855b00aa 0x30e440988090f06) (w 0x130c289830f080e 0x13c42e28351022e 0x2bc46887e7014a 0x23cc03089e11246)))) (q (q (q (w 0x22ac02389f1007e 0x159c5b540a580b6 0x130c2b2832b1452 0x11c2e28351022e) (w 0x103c09e40ab80b6 0xcc45f48c2b0dbe 0x1df452b89ff143e 0x28d44048c410ba2)) (q (w 0xc4a058c9d11816 0x17b40658ed1011e 0x2b5405880b704f2 0x15f451080b91306) (w 0x1eec40485d11882 0x27440288c0b146a 0x16c45580a50156 0x27841e682cd133a))) (q (q (w 0x27c401f88f300c2 0xac4264405b808e 0x144c4c1835f0c9e 0x115c05d8d0506ea) (w 0x160c510872b05a6 0x1ec44f0857d0fce 0x23e3be8b090ef6 0x89c24f88870e85)) (q (w 0xeec1df80b705b6 0x18dc4ce825f0562 0xc641a6868917ba 0x1cac3ed846d054a) (w 0x2b5c07d89ff1246 0x328451a87bb0efa 0x196c0fd829e814b 0x1f3c31c8827107a)))))) (q (q (q (q (w 0x2884617844909ae 0x14428d8515014a 0x23c2e88d8d0a26 0x28d459c8b1d1012) (w 0x27844ff8ca10ef6 0x1b4c4e880fb13e2 0x184057808f8a12 0x23cc02d8969008e)) (q (w 0xb7c09e40a5807e 0x202436e85d11882 0x1df451a840b14ae 0x32846298a610c6e) (w 0x36c11540ab81f6 0x11c4f880a50dc2 0x16c4b4806113c2 0x2c601f88f313a2))) (q (q (w 0x25a44ff813f0155 0xc9c05540bb943e 0x1b8405d80b11156 0x27fc4e880a5143e) (w 0xfc479806113c2 0x16c4b4804713e2 0xb7c20a813c814b 0x1b7436f85d11882)) (q (w 0x1df451a8a571012 0x2ae0d28a61189a 0xb1c173835f1305 0x1054154813d0562) (w 0x1b7436f85d50d52 0x28d43d88a571012 0x4c002877b0efa 0x2941a889ff0016)))) (q (q (q (w 0x11c4f88583143e 0x2a2058c06113c2 0x1f407385d50906 0x18143718a108153) (w 0x1aa415482b105fe 0x1eb452b86dd0dbe 0x1f40548813101a 0x1a45fe80b1034e)) (q (w 0x39c28685330026 0x3b445585c506a2 0x11c4f88a1f0156 0x23cc4ff806113c2) (w 0x29402d8969007e 0x1f94223842e8153 0x22ac3a38069154e 0x3dc02a850d185a))) (q (q (w 0x69c2ad80e701da 0x20243c18ae3034a 0x2bc00985d11026 0xfc47989e11246) (w 0x1424030804713e2 0x4fc19389b280ab 0x18402a87e70152 0x17144b4804713e2)) (w 0x16c50f80a506a2 0xab 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15034212505),(3,1121499123834839191),(6,1728663),(8,98967590600851),(10,977399326908276878),(11,87421443268720),(13,170157800778035604002412226907182364614673),(15,139102583791803),(16,623992812235226088661085331482),(19,103375185313602399407587400),(21,129206643695786),(22,1008928924963889216),(23,71032583247640519962632307),(25,999917878961627271),(26,1058472920454586482),(27,116561924391106),(28,1058472921126355058),(29,117660295028871),(30,616559731316978837805251838086),(31,10671513712),(32,401423),(33,1058470171004846218),(34,5192923331459341321992208565862552),(35,15100698736),(36,8671010164365583343730),(37,633900564749405747211666915480),(38,37783175050993312446734358),(39,4766925872859400083915588722835590),(40,1008923974476628057),(42,9150247152384840761370),(44,46),(45,824239553564770330),(46,1135012671697158205),(47,4612095881731566329887),(48,14698045552),(49,128652524380175),(52,977399330331181209),(54,9298217486068189585522),(55,1058472920454709362),(56,1135036313881763979),(58,2547993),(59,10552596076483100991519),(60,16711606407),(61,123704924070000),(63,14966013999),(64,16643981359),(68,34759015656393339046174742),(71,41376765168363263384443223655072350226),(75,16912449583),(76,1826906),(77,126034796857414182844719159),(78,2398342468350616248334),(79,614066017663742552698639335449),(80,10552519497145680912406),(81,87421040345200),(82,963851142013255706),(83,12618090910408166268950),(85,164715609117155299606559870837244756705302),(86,1040449723637481586),(89,86448526675474818955157523),(91,1139547609016713330),(92,1139513522344140947),(93,337592013149150625783680413238704514261018),(94,2028471242300489109506482273075206),(95,1022573837773095336522956595222),(96,9482743470851661914226),(97,842273746169544851),(98,77380440032892491400659058),(102,5829819707215573352474),(104,123708011053080),(105,1121518917392867442),(106,1004408280624365632),(107,282270278373146871828672757766),(109,29319808829440772280672285),(111,1116992773347090489),(112,614073271366229689465481912351),(113,42041886290872627686137295575790714994),(114,56829040619362911808916063675453464631),(116,633901471628269403225032302707),(117,1917158),(127,1157564208897736810),(131,1139532216458084546),(132,123709286916290),(134,539798078894022058797917528086),(140,1117019716349132998),(144,76171477279255118197964914),(147,1121523315238338754),(148,98968060395688),(149,1040453024387514562),(153,1116998272919207993),(154,3793263718511453111298992850067481),(155,995415927595483293),(156,15101280370),(157,37782326473739374294351901),(158,2515308503280075556285756197109812),(162,9150593986729276547159),(164,963870386419859479),(165,931007081019790602812944941112),(167,1135036313882026119),(168,8080619770170714595467),(176,122407096840672632358789126),(177,9335110971468507840706),(178,12987489698381862543448),(180,1785946),(182,34760196392146288641253398),(185,842273745968218226),(189,4259615536234452585869748453236765),(198,8265006123022223007883),(200,1040455772025569427),(201,1116992770662735903),(203,1062978720179241074),(204,16644915320),(205,9445854491254625575026),(206,86446239720618525666967639),(207,1245208),(208,1121515617918664857),(213,9150643533479386071154),(214,819738702582046743),(215,120410953375858),(216,1139532215182966941),(217,118207567478919),(235,122059750563975),(239,129207314808967),(240,837768498751094899),(241,963853889651286063),(242,74960485185573317100970048),(243,127008022642830),(247,76171477279255116050219122),(248,194620672491619),(249,69817864411706235937873935),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(254,14905419600110310195234),(255,8191340771957957787802),(256,986399382088925326),(257,873797843311214726),(260,69823620530024796818686066),(262,9150404777269132648479),(263,98967590600871),(266,76472749431397803013767362),(267,10847144907794660253702),(268,8338910223695779127410),(272,9335174020214425985138),(273,8523413662440682021002),(274,19647110851797799667941390),(279,11806208971389616201743),(281,6899915544067912818842),(282,125732122414916735919767560),(283,8782565635006407006921443971874822),(285,13023919280029776404550),(287,1581110),(288,136905640812658),(289,581898014606079509675604263046),(291,16644907145),(292,1117015867454496920),(296,175931524653116),(297,2332739577330310856679650824142879),(298,9334894775043940892811),(301,1040449720483201136),(305,122058341539954),(307,8265105202763042521177),(308,871568125190600042077030645818),(311,134155586650226),(313,1277980),(314,69818676108978426097295391),(315,1099002568859426930),(316,1139547609687761010),(317,122605681131654),(319,6369444173129812637842476311650351),(320,579423342752194431077464154203),(321,2064508),(327,65289853522526062416937096),(328,76473745587107379573063794),(330,1153060608666214461),(332,68312167945452498931728498),(333,105562780344367),(334,1058470170803527819),(337,36574286124867380446683161),(340,134154512908402),(341,129208120270962),(342,1013431426891784386),(343,7896048722997185847350),(348,11289920813158069854226),(349,11289920815357093109778),(352,8523238036351483216022),(353,6899906541266771706006),(354,36574249204354882658844697),(355,7158178972145177116786),(357,1585320400987488281),(359,15705333875),(360,837769598330101906),(361,139104933027954),(362,139104664330354),(363,113),(368,7896075761092322623542),(373,8670969630322018361483),(374,842273747243294867),(375,8191336271652905345139),(376,120410819158130),(377,842273745766621298),(379,117112149532786),(380,1062978719844040904),(382,136904701657289),(387,1117019716349272279),(388,7121285484550198460570),(389,8744756606617393840270),(390,549710364954064484719310422155),(391,12987489698379715059800),(414,8670884046535197343878),(423,123705729351704),(424,118211661160562),(425,136905641074802),(429,6491138682434297600114784385359897),(432,3579082731498519478298),(436,986406529451376754),(437,1040450825364340878),(438,15436898419),(440,9482747978299580276902),(453,15705260122),(454,1585333595798208599),(455,1117019716349255795),(457,8191340768109532520602),(458,1022435325195247754),(461,1121511768218574962),(465,1058466322378703002),(466,8043744285425212391538),(471,12618090910408166268998),(472,2072801),(473,12618469225971206258775),(475,284361177655804617240852458975203837999482091549876258),(476,11806479192865622130736),(480,9335038907827155951770),(481,1058470170803470504),(482,3579078226249758760989),(483,11585118260681968443421),(484,1058473471284658290),(485,206716307021912),(486,1581239),(487,194073399123990),(488,71031291804385585078034547),(489,32040297801453765893636102),(492,1013430327245988043),(495,14794739153262386675778),(502,69823546729544850863652978),(503,9335038907827223019674),(504,1013431426891710658),(506,1468229558448218118),(509,9298217486069330231371),(512,1121499123901980838),(515,3579078226246335963158),(524,75264155635157703517675654),(531,116562259886225),(532,1040449722094108817),(533,37783396492985339442855992),(536,129207784661131),(538,12765583798203610259485),(540,8523413697629819404470),(546,999919527222550667),(553,517249969260297448407461202620828797698114),(554,1058466321975689358),(555,1139547609687883890),(556,401447),(559,124259646742642),(564,129207314342035),(573,129207784661178),(578,1585333595798167632),(580,76473745609628124609700009),(583,124259109585010),(597,129207314727054),(600,1058466323519602882),(601,1062978720179503218),(603,8523233532200489115763),(605,8338914727845095194738),(608,9003029041347177382002),(610,981902380739747986),(611,8302030249098034733250),(613,9445854480806043885682),(615,12482723887),(616,16617236399593237087901235419493253126),(617,842272646657925267),(618,25577393817150391245302906748612830453105021763590),(620,139103993176234),(625,15503917271),(626,8153897773726022451222),(628,120407194779787),(629,986407080080064710),(630,9187582042779671871602),(633,9298140884736309698590),(635,8671010155020405497970),(639,9298217483319410770074),(640,1058472920723439730),(641,1134992875521056829),(642,1058472920454971506),(643,711647913478316047),(644,67),(651,981870488190181403),(656,71032693937111062030106818),(663,8265105218154795892800),(674,9298280536463375671411),(675,126454306562076),(678,87421510402183),(687,1121516168412733555),(691,1058472920589443186),(692,581890458303198084178522620038),(693,8338932741693915963506),(694,1826846),(695,999913479774388363),(697,69520097640877802478682227),(708,10588723865274370351130),(711,103916131229846),(713,7084369463005371957271),(716,1288152099175743502),(719,76170997645882707940958322),(721,1135036313882042570),(723,6863013045421294633075),(724,26296534905579585715617823),(727,9298217486069330952306),(728,1523770),(730,2066283061724846432270),(735,4543799557759496850596632258363447),(742,62476231120297846563851675032787419202),(747,36574286124867379909812249),(750,1121523315305357481),(755,121510196109427),(756,7158178974346951868550),(763,9298276030114096889970),(764,8523206508404574322854),(765,175929444278328),(766,1134973634403524720),(768,4685796232327918672635962653196402),(771,990912328974811250),(779,1139534962686836850),(780,138555109695602),(783,11807051200046479900719),(784,15436611648),(785,107),(786,1058448728715944075),(787,13282160193960348811304),(790,9298167939323516395550),(792,1589839392301080632),(793,136355079848104),(795,3209985700644520189978),(799,1134992875521319005),(805,1121511768487010418),(807,12617969311018801094687),(810,1859698),(811,8338874179505261527154),(812,4464580488031405129753),(817,8080493645739030790198),(819,8043618185727237677083),(820,1139534963089514610),(825,16913318012),(828,9335110974215340597362),(829,34759975017706601956188174),(831,113643491624268673533354039),(834,4464621025927824416824),(835,136354408103966),(836,98967590600816),(837,111829881506892948957519927),(838,864793393506418749),(841,33853022344527157685223464),(845,1121520564311597170),(846,8338910223695174844530),(849,9335174026812368273522),(850,1058472919582457970),(854,13872496542212319518776),(855,37783396492999085485940824),(856,9003029023752843591794),(860,12618009843414642122777),(861,1058472919582482546),(862,1099007517198532722),(864,7785363769252576936051),(865,981902926334189683),(869,8670956105225995346035),(870,1044962121572728967),(871,986405978688807027),(874,37783396492990288788676637),(880,1117015867252408409),(881,571995401465889123702884384870),(882,58639839069354975934070898),(883,129206576210059),(886,6937198168602709920719459677266008),(888,87421510402187),(896,1288061931101593614),(903,9150593984536695742522),(904,107214867447922),(905,968376736571383955),(906,995412628188094578),(907,1058473471284396146),(914,9298217470675496616070),(919,6899902032168378056819),(924,14351864145614343323654),(925,981904029939548275),(926,14499438098204019736582),(927,1121520566325100658),(928,14315123789751604543522),(930,14942159955973048975366),(932,1012665177679264893948108488729),(933,15532703502249109282872),(934,37783396492984790827851801),(935,3514655),(936,3547451),(937,1139514622124294256),(938,80273610948655),(939,10588976090494949449784),(940,9298217465724473000070),(941,29233222134314316329596799643072931737703702249482),(943,86748618551282849632935958),(946,67103463626397585247453299),(948,3449113),(949,3514649),(950,3547417),(951,121510330515570),(952,69823841881953629843480690),(954,3514653),(959,4612208489316584456252),(961,3547423),(964,58639839069354975732777094),(965,34760196392146838866862102),(966,3187043),(971,129207314825370),(973,549711573584510956456020467734),(974,3186995),(975,1058467972182581387),(979,284755831075917288663650066470),(980,2066283061724846407694),(982,3547447),(983,3383611),(984,3416379),(986,13872496542762679066649),(987,968374535870169227),(992,4464634531227604844569),(994,3547457),(995,126456319918127),(998,3357676757270472679438),(999,14942313105852063088706),(1001,15052993570294320398402),(1004,2031736),(1005,9445872513348709720178),(1008,126456722620463),(1011,981870488190722141),(1012,116010826260627),(1014,282280555275775397087943393298),(1018,34760196396652087829258262),(1021,549711876443407409131537268882),(1022,1017931725836279922),(1024,3514715),(1027,80273610948720),(1031,3514721),(1034,2398346971400487780369),(1036,842259452384034928),(1037,2854839771274149905380743324549368311789846550),(1039,71284395073523871926744963256978956343),(1041,16913350780),(1042,4464359791307088150553),(1045,9298276029017134923869),(1048,4464634536726975152184),(1049,3416435),(1050,14899765390),(1055,14899871939),(1056,15101288641),(1059,15704965174),(1060,12214255663),(1063,11585118278274758623261),(1064,614076899472173896322188918918),(1066,42540427859477222344168563296497500182),(1067,1843409),(1068,102816753819802),(1071,981902928548782195),(1074,74961924229789240857280646),(1075,74961924148724448437092490),(1076,1490998),(1077,4464634536726975143992),(1078,842260551895662704),(1080,716152614698401904),(1081,116561924391024),(1083,1843393),(1086,1414228700761129019),(1087,8633760840166997958711),(1088,122059549622414),(1093,68010268694087151379529883),(1096,36573843362474465589395478),(1097,2066283055127776673814),(1098,4612122915974116999197),(1106,11807033199947460124720),(1113,15704997946),(1119,1022419930287661190),(1124,2398324453952576544793),(1126,12281847872),(1132,12886401088),(1133,1292580927314640918),(1134,1294366),(1138,8191340764260302307484),(1139,4611951758295274070038),(1144,1117021365952241779),(1156,2398346976348290105366),(1157,968375087236817043),(1158,1053945129088532618),(1159,118761685926038),(1160,963857191877664907),(1162,11806479219254303776797),(1164,129207314882761),(1167,3394610782210705539086),(1168,968374535333167216),(1174,16711950495),(1178,309521584070549423609117614102),(1179,1058472919313989746),(1181,37782510941179012280967216),(1182,981886980864598043),(1186,14020088505352482938909),(1188,1932106369059192849),(1189,1121496924475957398),(1190,117269494288334069109948482),(1191,123615100291544634567647238),(1205,1400667868462891030),(1210,12765664862997775466522),(1214,837768498281513018),(1218,837732760126152755),(1236,9150269686871960772624),(1240,8006323821136346038286),(1242,12654984380961251581974),(1243,284752808613717738307371589654),(1246,37783174906860530037088278),(1248,1008925627570028688),(1255,12987624799772003278936),(1258,32040223946949318993838090),(1261,1058467972921237646),(1265,2398324453952106733582),(1278,15237447501882203758617),(1287,1441218405574606903),(1290,3210102802481504575502),(1300,230),(1303,122059348320398),(1304,36574286205931623916429337),(1305,123705595133976),(1306,3383583),(1307,3394610782210705539094),(1309,117269494144196338226946082),(1311,8043645190834743615543),(1312,9187518983037966016681),(1314,1117015863091658841),(1315,1288079525166702614),(1316,86447346669393529881427990),(1317,770202407363797126),(1323,3449209),(1328,3579064711049407315990),(1329,15436873824),(1334,3088737),(1338,2892063),(1341,10551947485560669921311),(1343,11437499272096421175318),(1344,1753174),(1345,129207382008018),(1357,15436562490),(1358,15436824666),(1361,1572928),(1364,1288079525166702606),(1366,122407096840658888262115334),(1371,11437526296992653131814),(1373,999917328803635350),(1374,1288059732078305294),(1382,4612172460518827057181),(1383,1139513522008596634),(1384,29319845736436971480891418),(1386,1441187618846318617),(1387,3449143),(1391,37783396492986989851140125),(1392,37783211917454912755327005),(1393,3383643),(1397,127008023118026),(1403,122060556427459),(1404,3383607),(1412,3449175),(1414,3247018808625449877526),(1415,3383639),(1417,3209985700644520189966),(1420,9150593984536427307062),(1422,3416445),(1423,14315123807345938333762),(1425,120960977617035),(1434,16980361409),(1436,3416411),(1437,27506309415048039130251290),(1445,15704768542),(1458,842274297670213779),(1459,1008921229120831632),(1460,8265141263449455722638),(1461,234),(1463,15705309280),(1466,138554371612844),(1467,123159598211216),(1471,3383667),(1477,9298275992726473170974),(1484,129207784136843),(1486,129207784038539),(1498,122060489121946),(1500,1693481561116835896),(1501,1040455769877454919),(1503,9664208945),(1504,79169199677487),(1507,91819892490375),(1511,127008023068814),(1513,127008022683795),(1522,129207314809030),(1524,13872496542762007986201),(1525,113643639274792352479641625),(1532,34759975017706603835285526),(1535,819734300642762767),(1540,1058467972183072966),(1541,1288077324264357913),(1547,127007620407462),(1552,981904030141407378),(1554,3579064714900986707990),(1555,3579064711049407315982),(1556,1288061931101593622),(1557,3579060201952221806617),(1558,127008023134358),(1559,12765709902292852490266),(1560,9482639867718797721756),(1564,3579082731499056414746),(1565,32039338462675541940060166),(1568,1585335794821455960),(1569,999920078253801619),(1571,127008761110663),(1572,1396214294534086678),(1574,2066283061724846440470),(1576,3247018815222519611406),(1577,3247018808627060531226),(1581,37783396492985339442847800),(1582,4612208495364301086808),(1592,127558852468871),(1597,16711925953),(1598,3514711),(1605,122059347337287),(1610,11437373169657520209951),(1611,8265082709507608666255),(1616,1288077325875011610),(1618,9298217483320551882939),(1628,1058469622188777682),(1629,1040455771153162409),(1630,1121523315976364201),(1632,19109802627395240610011181250073083938),(1641,127008023117899),(1642,571996609764109550677930729494),(1644,2398346977998698528794),(1647,1288077325875011598),(1652,1058470172145877131),(1657,2040033),(1666,9445872510600199233693),(1667,16980582622),(1675,13651113095330674655303),(1677,1040453573673566409),(1680,1040455772025569414),(1681,12765709898993713274909),(1693,1558357077675171922),(1707,633901773675225360191439995036),(1709,4612208489316651565116),(1719,14905428604010761609222),(1722,127008761258150),(1730,1585335794821431325),(1734,3579082725447916797974),(1740,1860102650487038022),(1744,1058452027854921882),(1748,127008760782983),(1751,1044962122311057576),(1763,1441220604597854264),(1769,3579060207452397232153),(1771,163421989087055435124835434502),(1772,842273746773524627),(1778,127007552954503),(1784,12885426223),(1809,1139539913509134509),(1814,32040223946946570214768650),(1819,1135026963334570077),(1835,10603585566),(1838,129207314808974),(1840,136355079921832),(1844,1117015867252736089),(1854,1013415479945461788),(1858,8671005664617937617035),(1870,124806650757288),(1875,138554237280443),(1896,1121521114201645228),(1897,1139513522210095258),(1899,15705358383),(1903,128655343173679),(1919,15033172015),(1920,1835104),(1923,123160268374046),(1939,1040453573673099399),(1941,1058467972988493971),(1946,11437274089915626496022),(1948,2398346975798534291481),(1955,213862125977699),(1966,9445854489053589069977),(1970,9298276025712023183453),(1978,13651113095329869389874),(1996,1825580289944514897476308764278790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574920 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2914054c1050a19 0x171402380550a26 0x156a02ac0a506a2 0x1dec3f68b390892) (w 0x160c0d28a371b1a 0x22ac51085290a56 0x39c0648105016e 0x27fc05785130a1a)) (q (w 0x27c401f88f313c2 0xd442e284f1008e 0x2be02a8061014a 0xdd41d58f391339) (w 0x31042be8a2108ae 0x28d446888090ba2 0x2c607681a5080e 0x2c4455853f0151))) (q (q (w 0x17141a88055015e 0x278402d8969014a 0x27c401f88f300c2 0x14243a24055808e) (w 0x29628483de80b7 0x2c7a054c5090f9d 0x14243e940af8a12 0x2de28487388163)) (q (w 0x2ab2064c5090e79 0x142466040cb8a12 0x406284894e81bb 0xeda081c5090b99) (w 0x14247cc41058a12 0x43e28484528217 0x58206bc50901ad 0x142426841118a12)))) (q (q (q (w 0x476284875a822b 0x6a092c5091bad 0x14244a6401b8a12 0x4fe28484d4825b) (w 0x1cac3a982210e51 0x192c07187288283 0x138422f87150fb6 0x1cac2e58d5709ce)) (q (w 0x38e0a0845705a6 0x50e29d84e31451 0x6c40a186550521 0x50422b80e30b56) (w 0x38e2a789bb1442 0x5065b586550c91 0xfac24f8d3b1949 0x50e2a784c10d7a))) (q (q (w 0xd4c382865305f1 0x195417e81430d52 0x160c37f8a2916d6 0x202c58e880915c6) (w 0x1412071c0e31882 0x17145148b6b04c6 0x96c51440e381c6 0xaa43d68c488287)) (q (w 0x820a9c6a91026 0x2b2010c8f30a2e 0x28a40a185c504c6 0x38e07189f0815b) (w 0x27c4510801b1109 0xf429b82550926 0x248c4ff838f197a 0xf344ce80ad1376))))) (q (q (q (q (w 0x120c27188f300b2 0x45c08f827b0ade 0xc3200dc3ff1242 0xb3c12c84410056) (w 0xf403288808287 0x15bc0a1838f0036 0x3413d84e307fe 0x47c08b80ad1376)) (q (w 0x15aa00dc9e11242 0x17044ed403d8b8a 0xb61e6802c823f 0x21420a1c20f0bf1) (w 0x171421c4161879a 0x39607289ca82cf 0x1120b7c4f1103d 0x6c51440458e56))) (q (q (w 0xc3c05c8a208037 0x30b4289873b1882 0x28a405689e109c6 0x69c06185168173) (w 0x79c616807d0e76 0x204c3c18a2909c6 0x30b205cc0ad0172 0x1ec51484e30e76)) (q (w 0x6c05680b913e2 0x1f9c06e401b91e6 0x248c01083b113e2 0x27441e6899d13c2) (w 0x188c5b585ff0036 0xc642158a1e8173 0x288427f82c11da2 0x201c1d0839d04b2)))) (q (q (q (w 0x206415780c30ad2 0xbec4dd8b6b0172 0x6c01d83cd133a 0xec36788068173) (w 0x87c2d340c380c2 0x78418941719452 0x6267308207048a 0x2784061806102e1)) (q (w 0x184403284aa82e3 0x10fc5b5847b0eca 0x33620c5c5c11452 0x62c2d341b5850e) (w 0x1840b888070186 0x342bd40c393c2 0x10fc2e0817f09d2 0x22141758b6a82e3))) (q (q (w 0x2674479868d102a 0x1640a383cd001e 0x5d417882630ce2 0x71e2e0805902e2) (w 0x5341bd85890e01 0x1f8446e85470f8e 0x3c100414d80b2 0x16bc51441d5887e)) (q (w 0x10fc2bb85a516d6 0x7520f0c3e70b82 0xf340b881e1031a 0xdc2358140831b) (w 0x15ec178800f031a 0x6362e0843f0aee 0x1f40a683f90add 0x166c08483f103aa)))))) (q (q (q (q (q (w 0x15ec2bb82f1031a 0x98c1e6843f001e 0x28ba084c1710b82 0x17040848065087e) (w 0xdc32a845e829b 0x10fc032847d08ca 0x5d43fd814d001e 0x17040b882630016)) (q (w 0x30a084c109038e 0x2dac2c48bcf00ee 0x260c47986771422 0x42421f854f0ce2) (w 0x1640bf8065028e 0xf3446c83cd00ba 0x260c04e88d080bb 0x395c3388077933a))) (q (q (w 0x22c04880590536 0x80204ec3cd00fa 0x3c02e809d087e 0xf9c1fb830c80bb) (w 0x10fc00785c102a2 0x30e55d8478813b 0x274006844507ee 0x17043b2843f0b82)) (q (w 0x5d4084843f0016 0x4ac514405d80ba 0x15dc08486cf001e 0x2762e08185087e) (w 0xf04061405d80ba 0x15dc1f7800d020e 0x3c2e087650af6 0x174084843f0016)))) (q (q (q (w 0x11fc21184ea8187 0x17042f3810707ee 0x15c40068572829b 0xc2e08bcf029a) (w 0x42421f800b001e 0x30c032809d00ba 0x2c0c586c08007 0x2740018571001a)) (q (w 0xe21f85c10212 0x1940018a2f020d 0x10fc00785c10186 0x236c650400380ba) (w 0x10c476b405d81f6 0x15dc007812b06da 0x170402c843f06d2 0x237450a8966813b))) (q (q (w 0x1f410483f30c46 0xc54081d50122 0x127c04e800b0eca 0x10fc2e0857b0aee) (w 0x1a9451440c381d6 0x2c3b280c300ce 0x170421f81d5013a 0xb441058b74813b)) (q (w 0xc2c303859d0ede 0x193472e8e8506da 0x2c00785c10862 0x1940358003087e) (w 0x16476b809d030a 0x2740bf88dc8187 0x3c185814081d7 0x274032843f0b82))))) (q (q (q (q (w 0x286c0bd88ce8213 0x15f476f867512ce 0x42417882151646 0x6140ba8059001e) (w 0x2f3c54085c1145e 0x1a94075800300ca 0x30c04e806b087e 0x27dc15988e68213)) (q (w 0x15f46c688c712f2 0x127c10a8a831972 0x5d40a380fb00ba 0x12041f98a2f030a) (w 0x424075847d0906 0x19341858bcf1502 0x19421f8b6b00d6 0x170400780c3013a))) (q (q (w 0xe00180591092 0xc2e08f2b009d 0x1704621800303f2 0x1760d78574809f) (w 0x2ba032c327027d 0xc0435682b5016e 0xce43f48c2080d7 0xd7a04ec4cb0736)) (q (w 0x42a02bc35d00ae 0x14c09880b30032 0x642c081148167 0x4bc2e885d5082e) (w 0x1eac3b5880f0262 0x16d41808c4d00a6 0x57409f40c381da 0x2af42e885d50032)))) (q (q (q (w 0x1d3c4078131034a 0x30e2075c0ed0ed6 0xaec0ae85810d1e 0x1d8c3ce80b7014a) (w 0x2d426e80d90ec2 0x4c4097841b003a 0x1ac06b40b585be 0x5740118581082a)) (q (w 0x69455e85d10baa 0x1d9c3b68a351026 0x1b7c18182df016a 0x3ac42587ab0f6a) (w 0x1ae29680ed0186 0x1f0c0d48041077d 0x26743b3876b146a 0x6409f4041879a))) (q (q (w 0x27443fa816d0cf6 0x4c449189ff0036 0x24f40ae852d0082 0x86200cc8f30a9e) (w 0x24f400c80ad0caa 0x1a4a00cc54f11e6 0x99411685810afe 0x1eec40483bf0ba2)) (q (w 0x242420b8a3505ca 0x4bc00c8a61034a 0x14b447980410262 0x13a00cc3cd133a) (w 0x195a00dc1df087a 0x3a741e140418556 0x2d63aa8058815b 0x35e2db888b1769))))))) (q (q (q (q (q (q (w 0x42657b85a511c9 0x138c1ed82490961 0x26144b4410b871e 0x15f4391862c822b) (w 0x4fe15988248257 0x3a424483431481 0x57c4b840e98e4e 0xbbc01a41419322)) (q (w 0xaac6d7414d8b8a 0x5b6146805882a3 0x560f3801509c5 0x80c0fc81f70bed) (w 0x102c01280bc82e3 0x3ec4db864f0baa 0x31f431b8b1300a6 0xacc64a87ab101e))) (q (q (w 0x17440a9886a817b 0x5d63d6830082a7 0x78a0bdc2b30609 0x16ec02c8eff0b8a) (w 0x62e0f28992830b 0x263c198868513a1 0x274c2e289cb079a 0x1aa47ba418d8b8a)) (q (w 0x23545678d050562 0x29240a3857d1056 0x302c41987f50f16 0x1fe43f980ef0f06) (w 0x27942e486ed11ee 0x6342e2872713ea 0x129c40d41c7830a 0x1db408e41d58e4e)))) (q (q (q (w 0x27820f0c7c50f06 0xcc434281d583aa 0x28820f2c02d03c7 0x279a0f4c331126a) (w 0x1a140f4897718b6 0xb40f6c1850662 0x23ca0f2c18503ca 0xf3404fc8e3013e)) (q (w 0x6340e381e501de 0x78a0f2c5c9030a 0x6140c6802d030a 0x2cc60541e3838e) (w 0x21343c1876d0b32 0x23a44f38beb112a 0xcc434281e91226 0x1344d141e9830a))) (q (q (w 0xf340f181e91322 0xd5c0e38185031a 0x3bc04f41e383ca 0x6140c683cd03c6) (w 0x7843fc409f8b92 0xb1419884f902ba 0x23ac4c984a701de 0x245c4f489d70b92)) (q (w 0x6341e681c7013e 0x30a04fc5c1030a 0x2b3c00f82b10266 0x32845238147130e) (w 0x1fd43c188d51056 0x23dc07887f901b6 0x24ac4b685c90dda 0x2a040c289e5140e))))) (q (q (q (q (w 0x2a02061c5c5013e 0x36e34285c503aa 0x36c0f6835703d1 0x524540818501be) (w 0xb844a940db8b8a 0xb143fa815f0b06 0xc9c09988df12ba 0x1aa0c6c1491502)) (q (w 0x57c2f8810d1206 0x1e2c16288910aa6 0x2f2086c4a70fea 0x203c0b782cb08a2) (w 0x25744bb8a7f0f56 0x2f6086891313b2 0x23a447089b5014d 0x1aa05ec0bd11be))) (q (q (w 0x241c4aa89950f16 0x1aa086c8e31322 0x25bc0b7c92f1416 0x337a0e3c78b126a) (w 0x1db42c68ca10166 0x1aac42688310f06 0x244c4ae89e717d6 0x2e2c51840b3838e)) (q (w 0x7c05988df11d2 0x63405e8357021a 0x2a040c2814901b6 0x172406185c5013e) (w 0x1e0c08e852e8167 0x1fe44bc87bb0ece 0x1d340af815d017e 0x28c40a4832701ca)))) (q (q (q (w 0x27d44af84a7058a 0x27a44eb85c911d6 0x2a040c280b3122e 0x27e2e085c5013e) (w 0x3102059c3a10dc9 0x1d2409740bd8c62 0x1d8c1af80d906f2 0x1e7405280b10572)) (q (w 0x4b425084a908a2 0x102c27c8ad50ba2 0x1da458487bb1012 0x28d46158a610f62) (w 0x29240af877b0efa 0x24ac50382fb130e 0x3bc20383cd1342 0x356a052c8f713ca))) (q (q (w 0x3d940b9837505e6 0x2cc45f86e5144e 0x235405282190076 0x274c47b80ef080e) (w 0x17244f289c30b8a 0x23cc0778018814b 0xb419886851502 0x17140c2809f014a)) (q (w 0xb4198868513c2 0x6604f8185014a 0x62052c3310269 0xf2200cc5c10b92) (w 0x1df41f98a571772 0x3bc0af8a47161a 0x272c059cf070163 0x264c4fa83310b8a)))))) (q (q (q (q (q (w 0x2c3205fc9d7079a 0x3bc0af8a470eae 0x272c4f685c911d6 0x2fc5b740c38b8a) (w 0x27c0c289790186 0xf344c989f50662 0x3c1a05fc01913ae 0x272c04f80bf014a)) (q (w 0x644c989f50b8a 0x1fe200cc5c1079a 0xaac66a40a582ea 0x182449b8a12817f) (w 0x314c44983f30422 0x6644f2868702be 0x6144b6898701e2 0x37c2e28a81013e))) (q (q (w 0x63c03540d98032 0x25ec2df88e101b7 0x2ea072c9531206 0x171454088f3127a) (w 0x1a1404f89e1076a 0x6406f818501b2 0x127c4fe40d98b92 0x4362e881531012)) (q (w 0x235440481d1139d 0x27945238407146a 0x26844c380f10d0e 0x4d62e28a8112da) (w 0x208434086030c4d 0x12842c080a90206 0x102c27c85d11882 0x298452b8b091012)))) (q (q (q (w 0x57c3be8a351856 0x25744a988df148e 0x40e193833312c2 0x1df4615874b12c9) (w 0x237c523815f0162 0x2c6081895d12a6 0x1df40558a570795 0x1962055ca4702be)) (q (w 0x23720a9c6030c12 0x2c408180e50156 0x7403241739502 0x202409883030ba2) (w 0x2c3c0ad876d0f5a 0x1ae46298dd30ff2 0x2fc0a989dc803b 0x23a44bb801d07e6))) (q (q (w 0x2c40b9891313b2 0x2a040c281490206 0x105c09e401d8b8a 0x31041e58be905d2) (w 0x210c09781310ba2 0x1fe4587876d1012 0x19607886b9184a 0x61409a85c90039)) (q (w 0x7606c8019013e 0x211c07280ab1695 0xe2c2e28a810206 0x27c0c281490332) (w 0x172400e85c50032 0x229422c8302803b 0x23dc07587c30f56 0x2794503892b12da))))) (q (q (q (q (w 0x1a144b440ab81be 0x27e448e806a8163 0x16446e8677080e 0x1941f980bf00d7) (w 0x27841ab85c51502 0x52405586850162 0x742e2809f030a 0x2ae2e4801901be)) (q (w 0x2372058c019108e 0x1c9c42a85510176 0x2a042be8685076a 0x5bc47c40bb8b8a) (w 0x160c2c280bb01b3 0x1714540810d06ae 0x5240cc80b10716 0x742e2809f030a))) (q (q (w 0x1724055801901be 0x7bc14e82c68157 0x2fc01e840308ea 0xb844aa40b18556) (w 0xac405286b88177 0x2fc01e85f707e6 0xf619380f10556 0x164012828d046d)) (q (w 0x1e0c5878cdf0d72 0x23dc62088131012 0x3c400f85c9144e 0x1714540896d1342) (w 0x7445ff40a586ae 0x101c3c188b90352 0x31040a488df1026 0x6144aa80bb0b92)))) (q (q (q (w 0x2ac00e85c50032 0x35406d88e28177 0x3561938907132a 0x3c41ab818500d5) (w 0x172419385c51502 0xc9c03283f3017e 0x61405280bb01e2 0x171400c8a81013e)) (q (w 0x352032c0ab003a 0x172406c406b8b92 0x160c2c2806b003e 0x3c40cc8327021a) (w 0x27c0c28065108e 0xd5c2e280191502 0x2a72032c0ab003a 0x2a0404f8185007a))) (q (q (w 0x7c00c895d13ca 0x1944c8838b0b8a 0x30a00ec01d0156 0x2a044eb89790166) (w 0x2dbc4af83270b8a 0x2a0413a8058807b 0x257c4758a630b8a 0x7c0588a6280cb)) (q (w 0x26bc2e480651326 0x6142e289f512be 0xc9c078803d16de 0x61400e89f512be) (w 0x171400c8a81013e 0x660cf85bb0b82 0x1aac06e8d17075d 0x2dfc5878583094e)))))))) (q (q (q (q (q (q (q (w 0x67200ecc411012 0x68c3e287830bf6 0x27b41558b6e807b 0xc6401e88130ba2) (w 0x9e42be804b04ee 0x6142e2872705a6 0xa6449b403d8032 0x10cc2208475006e)) (q (w 0xaac35d82fd07ae 0x1c9c04e404b80f2 0x1344c440658b8a 0x2fe44c1404d92ee) (w 0x61402c867100fe 0x1ae2e28a8101de 0x2dbc4ef82811435 0xb4025803d0c46))) (q (q (w 0x1941d28a810bfe 0x12e2e2801901a6 0x17442be82790ce5 0x29d400c81851882) (w 0x298c54e80ef148e 0x34c03283a51536 0x1714540804b0032 0x472025c06b0b76)) (q (w 0x1db41908c0b02ba 0x240c4bd87c50f06 0x2fe43fc895312e2 0x472032c0ef014e) (w 0x56c3b5874f0f76 0x29fc62687ab15f2 0x25744bb83210566 0x19448989d91322)))) (q (q (q (w 0x66c5b5406581de 0x12c032806b8e4e 0x171400c81851502 0xac479a8868813b) (w 0x2c2427c849f0552 0x64120818515ae 0x3bc5238a9a813f 0x472052c5c51502)) (q (w 0x25dc51f835b00ea 0x14c48989d912ba 0x29407781a91816 0x188404f87bf0efa) (w 0x12c03280ef013a 0x14e0c285c51502 0x27bc01e8c411435 0x12a4047866d1336))) (q (q (w 0x28d4584880909f2 0x211c523815f0efa 0x2a0400c81850716 0x10cc276403d8b8a) (w 0x1aec358807585fa 0x17fc2d8803d0556 0x6406983a50e22 0x14c0778a290b8a)) (q (w 0x1714540804b00ca 0x8201ec5bb030a 0x19c4269890d1da6 0x16413d8911018e) (w 0x171419c82bd0582 0xb0a010c01900f2 0x8407480110246 0x8600c80790b8a))))) (q (q (q (q (w 0x12e2e282ed0245 0x12c02c86710171 0x1e40c2802d0042 0xf451480190346) (w 0xc840f940218b76 0x1fc4b4899d0cf6 0x16433885c51502 0x865148021030a)) (q (w 0x16433880e300fd 0x64010803d030a 0x862b685c10b76 0xb635d80750189) (w 0xeac1a386c70089 0x645fc80a112fa 0x29c3fc8783003e 0x23742e28a81030a))) (q (q (w 0xf62e283cd0292 0x1a442a585e305f9 0x18ac37a86a90d8a 0x20cc01e85dd0696) (w 0x1c9c25380a70fe6 0x5245408019030a 0x260a01ec5c5079a 0x2fe4050897904d2)) (q (w 0x2c3c40487f90f06 0x1162e28a81014e 0x2d2c3fa865f0255 0xf41d4804511d6) (w 0x52454081850e4e 0x2642e2801f079a 0xf60268978803f 0xdbc158816d0609)))) (q (q (q (w 0x1fe43d688690722 0x2a040a48185014e 0xc22022c5c5079a 0x51c01e80450286) (w 0x151433d8bf91816 0x1fe43c18019003e 0x2a040a48185014e 0x1162e28021079a)) (q (w 0x12e47584f30fe9 0xf40a38da116d5 0x12c5fc8c0b008a 0x61405387f90f06) (w 0xf342e281491502 0x7e04c8021003e 0x641e686a316d5 0x7c0358018807b))) (q (q (w 0xaac0c88040808b 0x2c2427c849f16d6 0x291c586877d07e6 0x2a040c285b102be) (w 0x12e2e283cd0292 0x1c9c1558ea70059 0xb61e6801916d6 0xe94016804b11b9)) (q (w 0x1714010803d008a 0x26400c801f01a6 0x16ec51485c10b92 0x16c3c84019833e) (w 0x51c613401f842e 0x281c0968a368043 0x146c07d84a702be 0x2a0458c81450a3a)))))) (q (q (q (q (q (w 0x60008018805b 0x5ea009c0130169 0x184403401981f6 0x4e0048012807b) (w 0x2022c0fb17f1 0x73445c40018b76 0x3e00780128097 0x1ca2009c3cb140d)) (q (w 0xa542c4404d8002 0x14e0af8aa9123e 0x120c58483b308f1 0x1f34613877d085a) (w 0x4253815f1552 0x1ae28e804480cb 0x1c3a03ac05f00b1 0x309a03fc51309c6))) (q (q (w 0x11041ca408f80fa 0x136204cc1e7179e 0x138c0a680691496 0x2a043708064813b) (w 0x27400a406593e2 0x20c19888ab00ca 0x221402c8b6b019a 0x2764dd815f0346)) (q (w 0x137c2ae842719a5 0xffc2888b39093e 0x194490877b09c6 0x57c03e808b1552) (w 0xe3a04fc0011376 0xcbc11a40998132 0x7f4208840f1672 0xde41bb89751676)))) (q (q (q (w 0x30ec02d80b7015e 0x15fc2c080f319b2 0xa2c1468085010e 0x129c06e8bf9050e) (w 0x26454086e100ca 0x1645b58623013e 0x248c4ff8a21013a 0x1d40af85ff13e2)) (q (w 0x14742718a8080b7 0xb5c02d40658a26 0x16e0b485b10fb2 0x20c1988a3300ed) (w 0x221402c80cd177e 0x1de50f815f0346 0x3c9c5b5879f100d 0x402380770932))) (q (q (w 0x5a402d85b105ae 0x3d1c01640478326 0x2a04253804504a6 0xb64b682b313ea) (w 0x1482023c2d7008d 0x16e00084e307fe 0x138c00a8513011d 0x1a42418c0880ef)) (q (w 0x138c1ff806980ee 0x19b44cd806b1502 0x23344aa813f1136 0x5044c8898d1326) (w 0x26a041c00112e2 0x29ec31b877b0dae 0x266c02d8a81008a 0x23344aa82b30cda))))) (q (q (q (q (w 0x5044c8898d0106 0x11c4d0899d12e2 0x20e18384e2808f 0x91c073828f1155) (w 0x1c5c5308c2b0d7a 0x1b841f9856705aa 0xc2c10d8cbb1502 0x2b42418bcf0902)) (q (w 0x33a45ce86bb0966 0x19e462388070882 0x27c402a89bb0556 0x1d45108b6b0002) (w 0x11c16b8983127a 0x15401c88b280ab 0xec4411408f808e 0x15401c808f00ea))) (q (q (w 0xb5c0c98169008e 0x120c01040479546 0x14f41d1802180fa 0xffc04c8aeb0a26) (w 0x15621e810b09c6 0x1d940ef80210d95 0xc21e8061007a 0x2a0428e86710002)) (q (w 0x11c02c87d900aa 0x832010c0591dfe 0x1d602c80558ce2 0x8602385010042) (w 0x51c03b408f91b2 0x2bac29e83a30906 0x1de21e84e307fe 0x51c5308c8b18a5)))) (q (q (q (w 0x2a0428e80fb0f36 0x23c4aa818b00ee 0x844c989a10346 0x860008047087a) (w 0x41f882ad1a35 0x6c7958188811f 0x87c6388a83001a 0x421e808f009e)) (q (w 0x6ac02c80550137 0x6c02784950806 0x8406b843d011e 0x8655181a3008e) (w 0x41fc849708f1 0x2760108b6a808f 0x27e00081090c31 0x29840fc848303ad))) (q (q (w 0x138c289814717a6 0xfb2050c00101ce 0x2962ca8597098e 0x181a055c1d3119d) (w 0x29627180a507b2 0x43a04ec09d1451 0x2b62e985d10826 0x403e89b10065)) (q (w 0x15f4241801a8067 0x1e6a00dc38d090a 0x2be00081a5028e 0x1c8a058c6c5006d) (w 0x2ce1ba868d0362 0x341a05cc3391215 0x87c36640bb8002 0x8a40f5801e817f))))))) (q (q (q (q (q (q (w 0x30e10e820e803f 0x29fc0ab801f0609 0x29d4057401f8566 0x138c29886e2815f) (w 0x31600088350bfe 0x139c2e883cf06d5 0xc050805d0afa 0x30b407384e30a26)) (q (w 0x52202ec001035e 0xf34423404b8096 0x102424f80268143 0x22e41c987970fba) (w 0x1c0407c81470202 0x1e0c58781a9034e 0x10f400d88131012 0x23fc54085ff0142))) (q (q (w 0x172c1e68b1912da 0x1b544b740278002 0x61c06788b9042a 0x115408f84030cc6) (w 0x1f4050843d0956 0x25644b68b19004e 0x172c00181a3079a 0x2a46b740278002)) (q (w 0x128c205802908a2 0x4c27d85d50ba2 0x127c3cb401398a2 0x178c1b18697028e) (w 0xa602c847b0512 0x20cc56b801916d6 0x337c3bd877d0f62 0x28601382b31502)))) (q (q (q (w 0x120c0a384e5009d 0x12ac72e84550806 0x1f441a8b6b087a 0x2a0401380fb0142) (w 0x21fc50c40278002 0x2c4c050c1db0c46 0x2dbc540823f0566 0x2ac03140a9804e)) (q (w 0x8fc07d8c290c46 0x28453f406396de 0x3ec031877d15ae 0x9c5b78a81047e) (w 0xa400c40638152 0x1df43d8883315ae 0xa61598cdf0ef6 0x27dc46387b1078d))) (q (q (w 0x23c08381370ef6 0x100c0a3804f1942 0x20d42558455023e 0x18c21e802900fa) (w 0x2a04013823f0566 0x14045b540278002 0x14740574027804e 0x25e2014c43d0036)) (q (w 0x188c4c080291082 0x9c4c3895301f6 0x23c4013c3cd1502 0x2402d8f0080c7) (w 0x51c5e98c27016a 0x2f940ff807d0906 0x18c21e89190956 0x138c28983ff0006))))) (q (q (q (q (w 0x2dba004c001004e 0x12ec05282ab00ba 0xf340138009013e 0x8a400940098346) (w 0x2b5c58488090032 0x1ea43be8a3514ae 0x4e15980fb19be 0x7c09289490f55)) (q (w 0xc1200cc15702b6 0x7e011802512d6 0x1df43478a5717d1 0x3ec66f8c510f52) (w 0xf140254023864e 0x2c644ae84a717f2 0x962e581a3079a 0x9e4f0806b143d))) (q (q (w 0x244c3af80191941 0x4c022807d003e 0x4e00082b301f6 0x4c0a2851d0059) (w 0x94013866d0ce2 0x4e2e583cd1502 0x287c09f80691155 0xf6c1ff84e3127a)) (q (w 0xb5c000838f059e 0x17fc1e6801310d2 0x1abc4c440138012 0x25dc03f8983166a) (w 0x172c0048013130e 0xfac1fd40138002 0x127c5718121185e 0x160c6208c391012)))) (q (q (q (w 0x25743338b3512de 0x241e688471632 0x88a00cc0010b96 0x1d7c4558b9d0396) (w 0x287c3708ca102e6 0x19c449e89e101c2 0x68c02c8b6b0caa 0x454080fb0b96)) (q (w 0x22244d486de803f 0x7a012c48d0d02 0x4c0048019079a 0x6432a80828033) (w 0x4fc06840138026 0x25a449e8983143e 0x4c00483cd13e2 0x27c200cc0590ce2))) (q (q (w 0x7e02c86710272 0x2600980090032 0xf6c1f083d50231 0x51c019802e8027) (w 0x305c43981ff08ca 0x234018848316ee 0x27c40fc86cb03be 0x19c421e847b00c2)) (q (w 0x4001805916d6 0x463d80088033 0x9e2c3813a8013 0x2cd2004c0091451) (w 0xf4c345402d8002 0x110c3b2402f81fa 0xc6000800b02fe 0x20d2019c5270159)))))) (q (q (q (q (q (w 0xf8c1f0883f192e 0x2446e40458002 0x201c04986ca8097 0x16402ec671007e) (w 0x312031c04b0006 0x14ac71640698abe 0x36144a2845b00e6 0x203c4298195086a)) (q (w 0x1ecc3d787751002 0x4ec0aa884f094a 0x234451089e106fe 0x27fc08a88ab110a) (w 0xb471b82d71306 0x70431a83cd00c6 0x3c0402581bb038a 0x18e0008c7a8097))) (q (q (w 0x9ba025c04b16d5 0x1aa40cb875110fa 0x36142eb86531026 0x291450f837f159a) (w 0x260c4558a210c7e 0x1ae13982ab05ae 0x28c0b28a6d0049 0x20c23d88671cd2)) (q (w 0x1c4403584830dce 0x7140dd8a290556 0x241e688dd0382 0x463d802d0096) (w 0x143a004cb6b1e02 0x423f40258002 0x1ae00084808097 0x3022039c00116d1)))) (q (q (q (w 0x410a407f8002 0x2860008262813f 0x1d92052c0010add 0x40eb40a98002) (w 0x2ae0fc88648003 0x2b631480b10ded 0x2be2f1868b0555 0x2643b8009047d)) (q (w 0x3662058c11103f9 0x12ac404809f07e6 0x147421e801b023e 0x6dc468401b8126) (w 0x53c2d1804e813f 0x17c4f040c7887a 0xc8405e40cd8ce2 0x275205ec0511156))) (q (q (w 0x23c02740d182ba 0x34e0048aa2811f 0x1cc241809110cd 0x138c1ff880f0baa) (w 0xa6c1df87c300ca 0x1ce4f8803f0012 0x234404480e70851 0x8472b80730372)) (q (w 0x19c419180091452 0x1ce02c80d30b62 0x2bc33f82111775 0x2dfc52b8ab709ea) (w 0x1eec3df8af9161e 0x7c414287a6815f 0xefc1bb8a3b0f1a 0x18d425380af141e))))) (q (q (q (q (w 0x2be19182b30bfe 0x2784018801b100d 0x1b8462d8a21015e 0xfc4f880731502) (w 0xc8c338892313fe 0x28a401080591cae 0x20406985b10012 0x70c0d6401b80b2)) (q (w 0xbec0de88d10112 0x16c54086710646 0x28a401080591cae 0x34c00d85b10012) (w 0x2a200dc0590102 0x9fc1dc4031887a 0xdf43e287ad0ea2 0x1ebc02b802e80e7))) (q (q (w 0x1cc3dd80f51072 0xdf41598dc7137a 0x15e08285d2805f 0x1ce07e82130609) (w 0x180200dc00f0035 0xaac01a806f0092 0x81c31981508093 0x1a7426282d107d2)) (q (w 0x19c401f847b0082 0x8446e80490556 0x28a400d80590012 0x15c1de401b85f6) (w 0x863dd880910a6 0xd741af824d0161 0x15e57c87af00e6 0x1cac0d080ad0df5)))) (q (q (q (w 0x1ce29f84e280df 0x23ca044c0bb0035 0x267451089e100be 0x17e00484cf0ce2) (w 0x15c01040a98112 0xbc28d831b063e 0xdf415980dd0a2a 0x24c438402f8b06)) (q (w 0x27840178a8100d2 0x27fc4ce803f1442 0x2a426786711246 0x17fc31a80091dfe) (w 0xbe044801b1452 0x6651480590032 0xc00c805d1cad 0x6c6798059005e))) (q (q (w 0xbe17b873e8033 0x34c02bc0cd012d 0x1a8c06385b100b2 0x237417d801b0556) (w 0x27a02eca290032 0x1a7424f82b1004e 0x278401f80bd0082 0x133c6f886711442)) (q (w 0x31c02c80491dfe 0x6c15586a30012 0x17400c82fb1452 0xda00cc01b19e6) (w 0x2e005802f0086 0x59a00cc01916d5 0x49c27183eb0ee2 0x2404e88dc8037))))))))) (q (q (q (q (q (q (q (w 0x6600c8868804f 0xbe09383e70189 0x121201bc00911b1 0x278454083f30476) (w 0xc5e7806b0906 0x201c22086e70122 0x1640328671007e 0x12dc77f80271452)) (q (w 0x640138a2900b2 0x5845cc86f08083 0x1af4260800d05ee 0x1cdc623808301fe) (w 0x2402682ab0a02 0x9c51480450c6a 0x1640208080801b 0x365b58019001a))) (q (q (w 0x268c2538adf1cf9 0x10601380091322 0x17f41a7837d0f81 0x133c02086711442) (w 0x4c02d809b1502 0x28a400683b100b2 0xe2009c019004e 0x3451480130a02)) (q (w 0x252006c7d916d6 0x13c083811f008e 0x4e0078003087a 0x10cc26c84191495) (w 0x4c007812700d2 0x1061a2806e804f 0x14445580ef17f1 0x2cc0da80528087)))) (q (q (q (w 0x10426c865d0496 0x24f425380431eba 0x16c416b88f313c2 0x4c0138a8101a6) (w 0x164004872b001e 0x28a4006801900f2 0xc338803c8013 0x3400c807900b2)) (q (w 0x2402b80588027 0x395c2d880d30026 0x7dc34e400980b2 0xf0c2198441024e) (w 0x32f417e869b0016 0x241558501001e 0x3400c80791452 0x4e05d800c8013))) (q (q (w 0x1e421e80d7011d 0x17a013c00d0032 0x28a401380590026 0xc01e40098012) (w 0x260048b6a8027 0x9e049811b0365 0x24ec06e82671781 0x248c4f08a210b06)) (q (w 0x2f3c2418a810ce2 0x110437380910006 0x17fc01b85b10eaa 0x16477f80790c6a) (w 0x3400480190176 0x19c401f40379452 0x2402c8037007b 0xf0c0058724806f))))) (q (q (q (q (w 0xaac34d8cbd05fa 0x6403c80bb006e 0x28a4004800d008a 0x24b4004400b96d6) (w 0xe64004c00b001a 0x3612b80088017 0x2200cc2590011 0x60c0044037858e)) (q (w 0x10e0bb80088083 0x22022c1810011 0x5ac004404782fa 0x13e0bc80088093) (w 0x22029c3a10011 0xe74004405786e6 0x17e5b2800880bb 0x22032c4ff0011))) (q (q (w 0x216400440699bb2 0x206334800880df 0x22041c7130011 0x21b400440898f12) (w 0x24614e8008811f 0x2204ac6250011 0xf4400440979032 0x27605080088137)) (q (w 0x2204fce230011 0x1c00440a18802 0x2a61198008800f 0x22056c72f0011) (w 0x90c00440af8ffa 0x2ce1b880088163 0x2201dc03b0011 0x17a400440bd8182)))) (q (q (q (w 0x3162cf80088183 0x22066c5690011 0x1c4004406d80da 0x174005820e8013) (w 0x176308806a8017 0x3102038c3750e0d 0x1dec58e85830066 0xc0a019ca351012)) (q (w 0x3b419089e3050a 0x3560168aa281a7 0x35446e80bb00e9 0x8e292802280eb) (w 0x1fc4f184930535 0xffc03981271156 0x942039c99d00b2 0x100c281806b011a))) (q (q (w 0x18401881f90086 0xc621e8003018e 0x28dc2aa80d10ba5 0x27c2021c5830a2a) (w 0x23442068043039e 0x129c0538d23142a 0x34c455803113c2 0x2b5c58487bb1012)) (q (w 0x1dec3be8a351672 0x1cc54080fb19be 0x19c44ff899d041a 0x2dac14180590c6a) (w 0x12ac20181f88063 0x18600180c700c2 0xe1c27e8b0f0041 0x146c28a874107ea)))))) (q (q (q (q (q (w 0x16a406e831f0636 0x3244f887d70b06 0x145c0ac81d3016e 0x27fc02c8087010a) (w 0x278425380fb1246 0x160c0ec89f08043 0x27842538021146e 0xbc54080fb00c2)) (q (w 0x141c464820d1156 0x19c41468287133a 0xa0c2ff80590c6a 0x28a403a803100fa) (w 0x1dc085402196d6 0x7f407b80ca8063 0x6a40d38325063a 0x1dfc019883104d6))) (q (q (w 0xc44f0858318ba 0x16c27189f10a26 0x287c49189ff0c6a 0xa40ed89f080e7) (w 0x2342014c063143e 0xcc69189f1039e 0x2ce401489e1094e 0x337c011877b1156)) (q (w 0x17f40398a8101f6 0x18c33889ff143e 0x2dac14180590c6a 0x144c15188aa8047) (w 0x7200ac4e3002a 0x160c00a8a810dc2 0x27840ee85fd13e2 0x248c2838a1f00c2)))) (q (q (q (w 0x16431a80630ce2 0x84011807d0506 0x23745b58a2900ea 0x2cc05f401590d2) (w 0x19200ec04d043e 0x243c0068611019e 0x252c3778011004a 0x45c03480830172)) (q (w 0x7402687590182 0xd0c10d80a08023 0x86c006820e803b 0xc4418b805700de) (w 0x294033802a8043 0xffc01781270022 0x2c2008c0150176 0x19ec4f0843d0006))) (q (q (w 0x1a244558051001a 0x1cc403c8339068a 0x332011c9d1009a 0x247c0a385170016) (w 0x274425380230142 0x1e400989e10b06 0x2884026873113e2 0x174004400b8176)) (q (w 0x1f40508759067a 0x144005834500be 0x4c4f0858301ba 0x4439889d113e2) (w 0x2dac4918a21009a 0x19c433a867700f2 0x5400e80bb00b2 0x1104048400b9452))))) (q (q (q (q (w 0x7603d88068023 0x24840608bd30041 0x13644e040218156 0x8400c808b014a) (w 0x27c439b803110be 0x26402d83ff09c6 0x134338800b079a 0x164514801516d6)) (q (w 0x25c02980cc8043 0x1b8439b80dd0fce 0x274449183cd13e2 0x214c038402393c2) (w 0x23445bf8097019a 0x178c57086530d22 0x2451085fd0c9a 0x7439684410032))) (q (q (w 0x4c4f084a70046 0x134010803b13a2 0xf345b5899d143e 0x19d433b800b002a) (w 0xc42004c0590ce2 0x10423480690152 0x304058800d016a 0x2372001c43d0006)) (q (w 0x7d405640098012 0xb3c32380ac8017 0x2f1c049806b0c3a 0x2232002c0050806) (w 0xc8445788ab122a 0x46c36140138c3e 0x1404d8806802b 0x129c2168ad0800b)))) (q (q (q (w 0x3794540806b0906 0x38dc04980270806 0x114024808f13c2 0x6605d8005028e) (w 0x23c37880070129 0x27c400c80790eaa 0x19c401f8a2916d6 0xea003c00900b2)) (q (w 0x14004401990be 0xc3db8022800b 0xea001c009100e 0x140268003004e) (w 0x10b41b040038012 0x100c6f2806b0906 0x23c4f087e70126 0xc0a380450092))) (q (q (w 0xfc5148b6b13e2 0x16433b86750ce2 0x2a001c0070012 0x162002c0090136) (w 0xec40014007807a 0x3040fa80568017 0x264449a89a0803b 0x4cc44d89a30b26)) (q (w 0x1400380088043 0x1e42b86e6800b 0x342c78c310099 0x7402b81bd0226) (w 0x1400380c10112 0x21a2002c0030012 0x145b540078026 0x366798002800b))))))) (q (q (q (q (q (w 0x242a688570001 0x52a000c0050006 0x1c33887bf14ae 0x4cc00a8a810042) (w 0x1d6400c8049008a 0x13c022804700b2 0x3400580090002 0x2400181c916d6)) (q (w 0x600480030386 0xfe46ba80c31a41 0x185c247809f02c6 0xe000809d0556) (w 0xdc094840309ed 0xc0408011013e 0x28a4001c0010556 0x2daa003cb6b000b))) (q (q (w 0x26000809d0a0a 0x2dac005c2ab018d 0x8ba003c001000e 0xc8407582250f86) (w 0x27fc491805113c2 0x2124338801f1156 0x16446e80391546 0x27400480070292)) (q (w 0x1e5148b6b0002 0x31422e81b90939 0x201c44a8de511a2 0x288403682fd0642) (w 0x2674455805113e2 0x19c40518b6b0caa 0x16400d872b19e6 0x274003804d10d2)))) (q (q (q (w 0x8f473040098002 0x379420183c9126e 0xaac00880bd02e2 0xe000804d0006) (w 0x28a4003800916d6 0x6ac212804a800f 0xdc2018da90792 0x2c03680bd0d3a)) (q (w 0xb41e685050556 0x2dac000804d00c6 0x1e51480070013 0x14000800b1451) (w 0xd40578758800b 0x1af2005c0010556 0x10c087849f0d52 0x31042e9851b0a2a))) (q (q (w 0x28d459c8b1d1012 0x362c186350ef6 0x328428381cb0a2d 0x28844ff800d19be) (w 0x16407d867113c2 0x2c54088dd000e 0x21a4000872b00da 0x1340028001003e)) (q (w 0x15455140059452 0x27446e800500b2 0xc002cb6b0002 0x37945b380c48007) (w 0xbf43388017100e 0x2ec155806d037e 0x14003800100b2 0xc5b5400196d6))))) (w 0x1c0e18a290002 0x3c5148009000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h80 h87 h95 h103 h120 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574920 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3739,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u82 Z902 82),(R Z4146 u120 120),(R u82 Z902 82),(R u82 Z902 82)⟩,(R u103 Z1790 103),(R u55 Z2595 55)⟩,⟨⟨Z305,Z3912,Z305,Z305⟩,(R u55 Z1133 55),(R (R u103 Z2010 103) u119 119),(R u55 Z2865 55)⟩,⟨⟨Z539,Z3984,Z539,Z539⟩,(R (R Z1364 u31 31) u59 59),Z2200,Z3195⟩,⟨⟨Z660,Z4060,Z660,Z660⟩,Z1512,Z2331,Z3465⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z964 u87 87),(R Z4164 u120 120),(R Z964 u87 87),(R Z964 u87 87)⟩,(R u98 Z1828 98),Z2652⟩,⟨⟨(R Z379 u16 16),Z3930,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1199,Z2065,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z559,Z4008,Z559,Z559⟩,Z1400,Z2231,(R Z3226 u125 125)⟩,⟨⟨Z722,Z4077,Z722,Z722⟩,Z1536,Z2363,Z3560⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3854,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1009 82),(R u103 Z1894 103),Z2732⟩,⟨⟨(R u65 Z437 65),Z3948,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1265,Z2106,Z2997⟩,⟨⟨(R u80 Z609 80),(R Z4025 u87 87),(R u80 Z609 80),(R u80 Z609 80)⟩,Z1428,Z2261,Z3323⟩,⟨⟨(R u80 Z809 80),Z4099,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1645,(R u127 (R u103 Z2422 103) 127),Z3617⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3895,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1077 18),(R u98 Z1937 98),Z2789⟩,⟨⟨Z498,Z3965,Z498,Z498⟩,(R u18 Z1299 18),(R u98 Z2148 98),Z3108⟩,⟨⟨Z637,Z4042,Z637,Z637⟩,(R (R Z1471 u31 31) u61 61),Z2306,Z3412⟩,⟨⟨(R u80 Z825 80),(R Z4129 u120 120),(R u80 Z825 80),(R u80 Z825 80)⟩,(R u98 Z1730 98),Z2482,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z909 82),Z4150,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1799,(R u55 Z2613 55)⟩,⟨⟨(R Z323 u39 39),Z3916,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u55 Z1142 55),Z2028,Z2878⟩,⟨⟨Z544,Z3988,Z544,Z544⟩,Z1370,Z2211,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z666,Z4064,Z666,Z666⟩,Z1516,Z2341,Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z972 18),(R u98 Z1841 98),Z2681⟩,⟨⟨(R u80 Z397 80),Z3935,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1225,Z2077,Z2965⟩,⟨⟨Z563,Z4012,Z563,Z563⟩,Z1406,Z2236,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4083,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1541,Z2370,Z3575⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3861,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1021,(R u34 Z1906 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z446 65),Z3953,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1273,Z2115,Z3007⟩,⟨⟨Z619,(R Z4029 u87 87),Z619,Z619⟩,Z1436,Z2269,Z3328⟩,⟨⟨(R u80 Z813 80),Z4114,(R u80 Z813 80),(R u80 Z813 80)⟩,(R Z1654 u95 95),(R u127 (R u103 Z2428 103) 127),Z3632⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3899,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1093 18),(R u98 Z1944 98),(R Z2802 u120 120)⟩,⟨⟨Z513,Z3971,Z513,Z513⟩,(R u18 Z1308 18),(R u98 Z2157 98),Z3113⟩,⟨⟨Z646,(R Z4046 u120 120),Z646,Z646⟩,Z1490,Z2313,Z3434⟩,⟨⟨(R u80 Z829 80),Z4133,(R u80 Z829 80),(R u80 Z829 80)⟩,(R u98 Z1736 98),Z2537,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z4154 u120 120),Z917,Z917⟩,(R u34 Z1803 34),Z2636⟩,⟨⟨(R u103 Z341 103),Z3920,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1182,(R u103 Z2039 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z548,Z3996,Z548,Z548⟩,(R (R Z1390 u95 95) u123 123),(R Z2222 u123 123),Z3216⟩,⟨⟨Z681,Z4069,Z681,Z681⟩,Z1527,Z2349,Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z984 18),(R u103 Z1880 103),(R Z2696 u120 120)⟩,⟨⟨(R u1 Z408 1),Z3940,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,Z2091,Z2977⟩,⟨⟨(R Z590 u16 16),Z4016,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1413,Z2252,(R u127 Z3296 127)⟩,⟨⟨(R u80 Z755 80),Z4089,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1547,Z2378,Z3591⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3868,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1038,(R u34 Z1916 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u65 Z452 65),(R Z3957 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1282,(R u34 Z2122 34),Z3017⟩,⟨⟨Z625,(R Z4033 u87 87),Z625,Z625⟩,Z1441,Z2283,Z3339⟩,⟨⟨(R u80 Z817 80),(R Z4120 u120 120),(R u80 Z817 80),(R u80 Z817 80)⟩,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3639⟩⟩,⟨⟨⟨Z244,Z3903,Z244,Z244⟩,(R u82 Z1107 82),(R u103 Z1985 103),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z522,Z3976,Z522,Z522⟩,(R u82 Z1323 82),Z2170,Z3117⟩,⟨⟨Z651,Z4050,Z651,Z651⟩,(R (R Z1497 u95 95) u125 125),(R Z2323 u125 125),Z3449⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R Z4137 u120 120),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2557 18) 34),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3773,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z951,Z4160,Z951,Z951⟩,(R u34 Z1814 34),(R Z2644 u123 123)⟩,⟨⟨Z363,Z3924,Z363,Z363⟩,Z1191,(R u103 Z2046 103),Z2946⟩,⟨⟨Z555,Z4000,Z555,Z555⟩,Z1394,Z2227,Z3222⟩,⟨⟨(R u80 Z700 80),Z4073,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1532,Z2358,Z3540⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3841,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z998 82),Z1887,(R u55 Z2703 55)⟩,⟨⟨(R u1 Z421 1),Z3944,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1259,Z2097,Z2991⟩,⟨⟨(R u80 Z598 80),(R Z4020 u87 87),(R u80 Z598 80),(R u80 Z598 80)⟩,Z1424,Z2256,Z3317⟩,⟨⟨(R u80 Z805 80),(R Z4095 u120 120),(R u80 Z805 80),(R u80 Z805 80)⟩,(R (R Z1628 u31 31) u64 64),(R u127 Z2414 127),Z3613⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3876,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1069,(R u34 Z1923 34),Z2768⟩,⟨⟨(R Z484 u2 2),Z3961,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1290 18),(R u34 Z2134 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z631,Z4037,Z631,Z631⟩,Z1452,(R (R Z2299 u47 47) u61 61),Z3385⟩,⟨⟨(R u80 Z821 80),Z4125,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u98 (R u65 Z1694 65) 98),(R u80 Z2474 80),Z3647⟩⟩,⟨⟨⟨Z287,Z3908,Z287,Z287⟩,(R u82 Z1120 82),(R (R u103 Z2005 103) u119 119),(R u55 (R Z2829 u39 39) 55)⟩,⟨⟨Z530,Z3980,Z530,Z530⟩,Z1337,(R (R Z2193 u47 47) u59 59),(R Z3121 u123 123)⟩,⟨⟨Z656,Z4056,Z656,Z656⟩,Z1502,(R Z2327 u125 125),Z3460⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4141,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u103 Z1778 103),(R u98 (R u82 Z2583 82) 98),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z903 82),Z4147,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u103 Z1791 103),(R u55 Z2600 55)⟩,⟨⟨Z308,Z3913,Z308,Z308⟩,Z1135,Z2011,(R u55 Z2866 55)⟩,⟨⟨Z541,Z3985,Z541,Z541⟩,(R (R Z1366 u31 31) u59 59),Z2203,Z3196⟩,⟨⟨Z663,(R Z4061 u120 120),Z663,Z663⟩,Z1513,Z2332,Z3467⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3801,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z966 u87 87),Z4165,(R Z966 u87 87),(R Z966 u87 87)⟩,(R u98 Z1836 98),Z2664⟩,⟨⟨(R u80 Z384 80),Z3931,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1200,Z2067,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z560,(R Z4009 u120 120),Z560,Z560⟩,Z1401,Z2232,(R Z3227 u125 125)⟩,⟨⟨Z724,Z4078,Z724,Z724⟩,Z1538,Z2364,Z3561⟩⟩,⟨⟨⟨Z172,Z3858,Z172,Z172⟩,(R u82 Z1010 82),Z1898,Z2733⟩,⟨⟨(R u65 Z440 65),Z3950,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1267,Z2109,Z2998⟩,⟨⟨(R u80 Z610 80),(R Z4026 u87 87),(R u80 Z610 80),(R u80 Z610 80)⟩,Z1429,Z2265,Z3324⟩,⟨⟨(R u80 Z810 80),Z4100,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u80 Z1648 80),(R u127 Z2424 127),Z3618⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3896,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1081 18),(R u98 Z1938 98),Z2799⟩,⟨⟨(R Z507 u66 66),Z3966,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u18 Z1303 18),(R u98 Z2151 98),Z3109⟩,⟨⟨Z638,Z4043,Z638,Z638⟩,(R (R Z1473 u31 31) u61 61),Z2307,Z3417⟩,⟨⟨(R u80 Z826 80),Z4130,(R u80 Z826 80),(R u80 Z826 80)⟩,(R u98 Z1731 98),Z2488,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z910 82),Z4151,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u34 Z1800 34),Z2623⟩,⟨⟨(R u103 Z330 103),Z3917,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u55 Z1145 55),Z2029,(R Z2885 u64 64)⟩,⟨⟨Z545,Z3991,Z545,Z545⟩,Z1375,(R Z2217 u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z669,Z4065,Z669,Z669⟩,Z1519,Z2343,Z3493⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z981 18),Z1850,Z2682⟩,⟨⟨(R u80 Z399 80),(R Z3936 u120 120),(R u80 Z399 80),(R u80 Z399 80)⟩,(R (R Z1231 u87 87) u120 120),Z2080,Z2966⟩,⟨⟨Z564,Z4013,Z564,Z564⟩,Z1407,Z2241,(R u127 Z3291 127)⟩,⟨⟨(R u80 Z751 80),Z4084,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1542,Z2374,Z3578⟩⟩,⟨⟨⟨Z194,Z3863,Z194,Z194⟩,Z1023,(R u34 Z1910 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u65 Z447 65),Z3954,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1274,Z2116,Z3010⟩,⟨⟨Z620,(R (R Z4030 u87 87) u120 120),Z620,Z620⟩,Z1438,Z2271,Z3333⟩,⟨⟨(R u80 Z814 80),Z4115,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1659,Z2435,Z3633⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3900 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),(R u98 Z1948 98),(R Z2805 u120 120)⟩,⟨⟨Z517,Z3972,Z517,Z517⟩,(R u82 Z1316 82),(R u98 Z2160 98),Z3114⟩,⟨⟨Z647,Z4047,Z647,Z647⟩,(R Z1494 u95 95),Z2315,Z3437⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4134,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u98 Z1739 98),Z2538,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z4156,Z934,Z934⟩,(R u34 Z1810 34),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u103 Z344 103),Z3921,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1184,(R u103 Z2041 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z550,Z3997,Z550,Z550⟩,(R Z1391 u123 123),Z2223,Z3217⟩,⟨⟨(R Z694 u16 16),Z4070,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1528,Z2355,Z3509⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z985 18),(R u103 Z1881 103),(R Z2699 u120 120)⟩,⟨⟨(R u1 Z411 1),Z3941,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1248,Z2093,Z2978⟩,⟨⟨(R u80 Z592 80),(R Z4017 u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,Z1414,Z2253,(R u127 Z3297 127)⟩,⟨⟨Z761,Z4090,Z761,Z761⟩,Z1552,Z2379,Z3595⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3873,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1046,(R u34 Z1917 34),Z2753⟩,⟨⟨Z459,Z3958,Z459,Z459⟩,Z1285,(R u34 Z2125 34),Z3071⟩,⟨⟨Z627,Z4034,Z627,Z627⟩,Z1444,Z2285,Z3341⟩,⟨⟨(R u80 Z818 80),Z4122,(R u80 Z818 80),(R u80 Z818 80)⟩,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3641⟩⟩,⟨⟨⟨Z249,Z3904,Z249,Z249⟩,(R u82 Z1108 82),(R u103 Z1988 103),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z525,(R Z3977 u120 120),Z525,Z525⟩,(R u82 Z1325 82),Z2174,(R Z3118 u123 123)⟩,⟨⟨Z652,Z4052,Z652,Z652⟩,(R (R Z1499 u95 95) u125 125),Z2324,Z3452⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4138,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1746,(R u34 (R u18 Z2560 18) 34),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3774,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z952,Z4161,Z952,Z952⟩,(R u34 Z1815 34),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R Z374 u16 16),Z3925,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1192,Z2052,Z2947⟩,⟨⟨Z556,Z4003,Z556,Z556⟩,Z1395,Z2228,Z3223⟩,⟨⟨(R u80 Z701 80),Z4074,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1533,Z2359,Z3543⟩⟩,⟨⟨⟨Z139,Z3847,Z139,Z139⟩,(R u82 Z999 82),Z1888,(R u55 Z2712 55)⟩,⟨⟨(R u1 Z423 1),Z3945,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1260,Z2100,Z2992⟩,⟨⟨(R u80 Z603 80),(R Z4021 u87 87),(R u80 Z603 80),(R u80 Z603 80)⟩,Z1425,Z2257,Z3318⟩,⟨⟨(R u80 Z806 80),(R Z4096 u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u127 (R u103 Z2416 103) 127),Z3614⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3878,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1070 u87 87),(R u34 Z1924 34),Z2776⟩,⟨⟨Z486,Z3962,Z486,Z486⟩,(R u18 Z1293 18),(R u34 Z2135 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z632,Z4039,Z632,Z632⟩,Z1453,(R (R Z2300 u47 47) u61 61),Z3392⟩,⟨⟨(R u80 Z822 80),Z4126,(R u80 Z822 80),(R u80 Z822 80)⟩,(R u98 (R u65 Z1695 65) 98),(R u80 Z2477 80),Z3649⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3909,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1121 82),(R (R u103 Z2007 103) u119 119),(R u55 Z2860 55)⟩,⟨⟨Z531,(R Z3981 u87 87),Z531,Z531⟩,Z1341,(R (R Z2195 u47 47) u59 59),(R Z3122 u123 123)⟩,⟨⟨Z657,Z4057,Z657,Z657⟩,Z1503,(R Z2328 u125 125),Z3462⟩,⟨⟨(R u18 Z894 18),Z4142,(R u18 Z894 18),(R u18 Z894 18)⟩,(R u103 Z1779 103),(R u98 (R u82 Z2586 82) 98),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z906 82),Z4148,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1792,(R u55 Z2601 55)⟩,⟨⟨Z314,(R Z3914 u120 120),Z314,Z314⟩,(R u55 Z1136 55),Z2025,(R u55 Z2869 55)⟩,⟨⟨Z542,Z3986,Z542,Z542⟩,(R (R Z1367 u31 31) u59 59),Z2205,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z664,Z4062,Z664,Z664⟩,Z1514,Z2333,Z3488⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z970,Z4166,Z970,Z970⟩,(R u98 Z1837 98),Z2665⟩,⟨⟨(R u80 Z387 80),Z3933,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1202,Z2070,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z561,(R Z4010 u120 120),Z561,Z561⟩,Z1403,Z2233,(R Z3228 u125 125)⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4081,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1539,Z2365,Z3572⟩⟩,⟨⟨⟨Z184,Z3859,Z184,Z184⟩,(R u82 Z1011 82),Z1903,Z2736⟩,⟨⟨(R u65 Z441 65),Z3951,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1268,Z2112,Z3003⟩,⟨⟨Z615,(R Z4027 u87 87),Z615,Z615⟩,Z1430,Z2266,Z3325⟩,⟨⟨(R u80 Z811 80),Z4101,(R u80 Z811 80),(R u80 Z811 80)⟩,(R u80 Z1651 80),(R u127 (R u103 Z2425 103) 127),Z3619⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3897,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1087 18),(R u98 Z1942 98),(R Z2800 u120 120)⟩,⟨⟨(R Z510 u66 66),Z3968,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1305 18),(R u98 Z2152 98),Z3110⟩,⟨⟨Z643,Z4044,Z643,Z643⟩,Z1478,Z2309,Z3427⟩,⟨⟨(R u80 Z827 80),Z4131,(R u80 Z827 80),(R u80 Z827 80)⟩,(R u98 Z1732 98),Z2511,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z914 82),Z4152,(R u82 Z914 82),(R u82 Z914 82)⟩,(R u34 Z1801 34),Z2624⟩,⟨⟨(R u103 Z333 103),Z3918,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u55 Z1148 55),Z2031,Z2912⟩,⟨⟨Z546,Z3992,Z546,Z546⟩,Z1381,(R Z2219 u123 123),Z3214⟩,⟨⟨Z670,Z4066,Z670,Z670⟩,Z1520,Z2345,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z982 18),Z1852,Z2693⟩,⟨⟨Z402,Z3938,Z402,Z402⟩,(R (R Z1232 u87 87) u120 120),Z2088,Z2968⟩,⟨⟨Z565,Z4014,Z565,Z565⟩,Z1411,Z2242,(R u127 Z3293 127)⟩,⟨⟨(R u80 Z752 80),Z4085,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1545,Z2375,Z3579⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3864,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1025,(R u34 Z1911 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u65 Z449 65),Z3955,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1277,Z2117,Z3015⟩,⟨⟨Z621,(R Z4031 u87 87),Z621,Z621⟩,Z1439,Z2275,Z3335⟩,⟨⟨(R u80 Z815 80),Z4117,(R u80 Z815 80),(R u80 Z815 80)⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2456 u47 47) u64 64),Z3635⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3901,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1095 18),(R u98 Z1950 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z518,Z3974,Z518,Z518⟩,(R u82 Z1319 82),(R u98 Z2161 98),Z3115⟩,⟨⟨Z648,Z4048,Z648,Z648⟩,(R (R Z1495 u95 95) u125 125),Z2317,Z3439⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4135,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u98 Z1740 98),Z2539,Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3765,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z935,Z4157,Z935,Z935⟩,(R u34 Z1811 34),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R Z347 u87 87),(R Z3922 u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,Z1187,(R u103 Z2042 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z551,Z3998,Z551,Z551⟩,(R (R Z1392 u95 95) u123 123),Z2224,Z3220⟩,⟨⟨(R Z695 u16 16),Z4071,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1529,Z2356,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3837,(R u65 Z128 65),(R u65 Z128 65)⟩,Z995,(R u103 Z1882 103),Z2700⟩,⟨⟨(R u1 Z414 1),Z3942,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1251,Z2094,Z2989⟩,⟨⟨(R u80 Z596 80),(R Z4018 u87 87),(R u80 Z596 80),(R u80 Z596 80)⟩,Z1421,Z2254,(R u127 Z3300 127)⟩,⟨⟨(R Z776 u95 95),Z4092,(R Z776 u95 95),(R Z776 u95 95)⟩,Z1606,Z2380,Z3596⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3874,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1057,(R u34 Z1918 34),Z2755⟩,⟨⟨Z460,Z3959,Z460,Z460⟩,Z1286,(R u34 Z2126 34),Z3085⟩,⟨⟨Z628,Z4035,Z628,Z628⟩,Z1446,(R (R Z2297 u47 47) u61 61),Z3357⟩,⟨⟨(R u80 Z819 80),Z4123,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3642⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3905,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1109 82),(R u103 Z1995 103),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z528,Z3978,Z528,Z528⟩,(R u82 Z1329 82),(R (R Z2191 u47 47) u59 59),(R Z3119 u123 123)⟩,⟨⟨Z653,Z4054,Z653,Z653⟩,Z1500,(R Z2325 u125 125),Z3456⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4139,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R Z1769 u39 39),(R u34 (R u18 Z2561 18) 34),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z953,(R Z4162 u120 120),Z953,Z953⟩,(R u98 Z1826 98),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R Z377 u16 16),Z3927,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1196,(R Z2063 u120 120),Z2948⟩,⟨⟨Z557,Z4005,Z557,Z557⟩,Z1398,Z2229,(R Z3224 u125 125)⟩,⟨⟨Z706,(R Z4075 u120 120),Z706,Z706⟩,Z1534,Z2361,Z3553⟩⟩,⟨⟨⟨Z158,Z3848,Z158,Z158⟩,(R u82 Z1000 82),(R u103 Z1892 103),(R u55 Z2716 55)⟩,⟨⟨(R u1 Z424 1),Z3946,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1262,Z2102,Z2994⟩,⟨⟨(R u80 Z604 80),(R Z4023 u87 87),(R u80 Z604 80),(R u80 Z604 80)⟩,Z1426,Z2258,Z3319⟩,⟨⟨(R u80 Z807 80),Z4097,(R u80 Z807 80),(R u80 Z807 80)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u127 Z2418 127),Z3615⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1072 u87 87),(R u98 Z1932 98),Z2787⟩,⟨⟨Z491,(R Z3963 u87 87),Z491,Z491⟩,(R u18 Z1296 18),(R u34 Z2137 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z633,Z4040,Z633,Z633⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2302 u47 47) u61 61),Z3395⟩,⟨⟨(R u80 Z823 80),Z4127,(R u80 Z823 80),(R u80 Z823 80)⟩,(R u34 Z1719 34),(R u80 Z2480 80),Z3651⟩⟩,⟨⟨⟨Z300,Z3910,Z300,Z300⟩,Z1126,(R (R u103 Z2008 103) u119 119),(R u55 Z2862 55)⟩,⟨⟨Z532,(R Z3982 u87 87),Z532,Z532⟩,Z1344,(R (R Z2196 u47 47) u59 59),Z3123⟩,⟨⟨Z658,Z4058,Z658,Z658⟩,Z1504,Z2329,Z3463⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4144,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1780,(R u98 (R u82 Z2587 82) 98),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z907 82),Z4149,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1796,(R u55 Z2606 55)⟩,⟨⟨Z317,Z3915,Z317,Z317⟩,(R u55 Z1139 55),Z2026,Z2872⟩,⟨⟨Z543,Z3987,Z543,Z543⟩,Z1369,Z2207,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z665,Z4063,Z665,Z665⟩,Z1515,Z2339,Z3489⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u18 Z971 18),Z4167,(R u18 Z971 18),(R u18 Z971 18)⟩,(R u98 Z1839 98),Z2670⟩,⟨⟨(R u80 Z388 80),Z3934,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1222,Z2076,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z562,Z4011,Z562,Z562⟩,Z1404,Z2235,(R u127 Z3251 127)⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4082,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,Z1540,Z2368,Z3574⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3860,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1012 82),Z1905,Z2745⟩,⟨⟨(R u65 Z443 65),Z3952,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1271,Z2114,Z3004⟩,⟨⟨Z618,(R Z4028 u87 87),Z618,Z618⟩,Z1433,Z2268,Z3327⟩,⟨⟨(R u80 Z812 80),Z4102,(R u80 Z812 80),(R u80 Z812 80)⟩,(R u80 Z1652 80),(R u127 Z2427 127),Z3620⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3898,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1089 18),(R u98 Z1943 98),(R Z2801 u120 120)⟩,⟨⟨Z512,Z3970,Z512,Z512⟩,(R u18 Z1306 18),(R u98 Z2154 98),Z3111⟩,⟨⟨Z645,Z4045,Z645,Z645⟩,Z1479,Z2311,Z3432⟩,⟨⟨(R u80 Z828 80),Z4132,(R u80 Z828 80),(R u80 Z828 80)⟩,(R u98 Z1735 98),Z2525,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z4153,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R u34 Z1802 34),Z2630⟩,⟨⟨(R u103 Z335 103),Z3919,(R u103 Z335 103),(R u103 Z335 103)⟩,(R Z1150 u31 31),(R Z2034 u39 39),Z2922⟩,⟨⟨Z547,Z3995,Z547,Z547⟩,(R (R Z1389 u95 95) u123 123),(R Z2221 u123 123),Z3215⟩,⟨⟨Z671,Z4068,Z671,Z671⟩,Z1525,Z2348,Z3496⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z983 18),(R Z1875 u39 39),(R Z2694 u120 120)⟩,⟨⟨Z406,Z3939,Z406,Z406⟩,(R (R Z1233 u87 87) u120 120),Z2089,Z2971⟩,⟨⟨(R Z588 u16 16),Z4015,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1412,Z2250,(R u127 Z3294 127)⟩,⟨⟨(R u80 Z754 80),Z4086,(R u80 Z754 80),(R u80 Z754 80)⟩,Z1546,Z2377,Z3589⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3866,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1037,(R u34 Z1912 34),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z450 65),Z3956,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1280,(R u34 Z2119 34),Z3016⟩,⟨⟨Z622,(R Z4032 u87 87),Z622,Z622⟩,Z1440,Z2276,Z3337⟩,⟨⟨(R u80 Z816 80),Z4119,(R u80 Z816 80),(R u80 Z816 80)⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2457 u16 16) u47 47),Z3637⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3902,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1103 82),Z1955,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z519,Z3975,Z519,Z519⟩,(R u82 Z1322 82),(R u98 Z2163 98),Z3116⟩,⟨⟨Z650,Z4049,Z650,Z650⟩,(R (R Z1496 u95 95) u125 125),Z2320,Z3445⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4136,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u98 Z1742 98),(R u34 (R u18 Z2551 18) 34),Z3706⟩⟩⟩,⟨⟨⟨⟨Z88,Z3769,Z88,Z88⟩,⟨Z940,(R Z4158 u120 120),Z940,Z940⟩,(R u34 Z1812 34),(R Z2643 u119 119)⟩,⟨⟨Z353,Z3923,Z353,Z353⟩,Z1190,(R u103 Z2044 103),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z554,Z3999,Z554,Z554⟩,(R (R Z1393 u95 95) u123 123),Z2226,Z3221⟩,⟨⟨(R u80 Z698 80),Z4072,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1530,Z2357,Z3525⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3840,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z997 82),Z1886,(R u55 Z2701 55)⟩,⟨⟨(R u1 Z417 1),(R Z3943 u87 87),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1256,Z2096,Z2990⟩,⟨⟨(R u80 Z597 80),(R Z4019 u87 87),(R u80 Z597 80),(R u80 Z597 80)⟩,Z1423,Z2255,(R Z3316 u120 120)⟩,⟨⟨(R u80 Z804 80),Z4094,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1617,(R u127 Z2411 127),Z3602⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3875,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1058,(R u34 Z1922 34),Z2767⟩,⟨⟨(R Z483 u2 2),Z3960,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1288,(R u34 Z2131 34),Z3087⟩,⟨⟨Z630,Z4036,Z630,Z630⟩,Z1447,(R Z2298 u47 47),Z3375⟩,⟨⟨(R u80 Z820 80),Z4124,(R u80 Z820 80),(R u80 Z820 80)⟩,(R u98 (R u65 Z1692 65) 98),(R (R Z2461 u16 16) u64 64),Z3644⟩⟩,⟨⟨⟨Z281,Z3907,Z281,Z281⟩,(R u82 Z1115 82),(R u103 Z1997 103),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z529,Z3979,Z529,Z529⟩,(R u82 Z1332 82),(R Z2192 u47 47),(R Z3120 u123 123)⟩,⟨⟨Z654,Z4055,Z654,Z654⟩,Z1501,(R Z2326 u125 125),Z3458⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4140,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u103 Z1777 103),(R u98 (R u82 Z2577 82) 98),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3794,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z963,(R Z4163 u120 120),Z963,Z963⟩,(R u98 Z1827 98),Z2647⟩,⟨⟨(R Z378 u16 16),Z3929,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1197,Z2064,Z2958⟩,⟨⟨Z558,Z4006,Z558,Z558⟩,Z1399,Z2230,(R Z3225 u125 125)⟩,⟨⟨(R u80 Z713 80),Z4076,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1535,Z2362,Z3559⟩⟩,⟨⟨⟨Z159,Z3849,Z159,Z159⟩,(R u82 Z1007 82),(R u103 Z1893 103),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z426 1),Z3947,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1264,Z2103,Z2995⟩,⟨⟨(R u80 Z608 80),(R Z4024 u87 87),(R u80 Z608 80),(R u80 Z608 80)⟩,Z1427,Z2259,Z3321⟩,⟨⟨(R u80 Z808 80),Z4098,(R u80 Z808 80),(R u80 Z808 80)⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u127 Z2420 127),Z3616⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1076,(R u98 Z1936 98),Z2788⟩,⟨⟨Z497,Z3964,Z497,Z497⟩,(R u18 Z1297 18),(R u98 Z2145 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z634,Z4041,Z634,Z634⟩,(R (R Z1470 u31 31) u61 61),Z2303,Z3399⟩,⟨⟨(R u80 Z824 80),Z4128,(R u80 Z824 80),(R u80 Z824 80)⟩,(R u34 (R Z1729 u2 2) 34),(R u80 Z2481 80),Z3661⟩⟩,⟨⟨⟨Z302,Z3911,Z302,Z302⟩,Z1130,(R (R u103 Z2009 103) u119 119),(R u55 Z2863 55)⟩,⟨⟨Z533,Z3983,Z533,Z533⟩,(R (R Z1363 u31 31) u59 59),Z2197,Z3177⟩,⟨⟨Z659,Z4059,Z659,Z659⟩,Z1510,Z2330,Z3464⟩,⟨⟨(R u82 Z901 82),(R Z4145 u120 120),(R u82 Z901 82),(R u82 Z901 82)⟩,(R u103 Z1789 103),Z2594,Z3737⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
