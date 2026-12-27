import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 933955) (lf 90119) (lf 90119)) (lf 7315234859) (lf 114363102445710) (lf 3211569)) (node (lf 87420906365067) (lf 3825639475) (lf 66526426865689) (lf 3457387)) (node (lf 100615985504407) (lf 9150449853405299277976) (lf 66527500754985) (lf 117657945423896)) (node (lf 86871888822416) (lf 56630687899719) (lf 136905641074869) (lf 16107044899))) (node (node (node (lf 4764852231) (lf 14362034262) (lf 4764852231) (lf 4764852231)) (lf 97318524510351) (lf 132505178595473) (lf 3178821)) (node (lf 6420178585566483398790) (lf 31339772796951) (lf 6241869901) (lf 3342709)) (node (lf 10330573011789929414664) (lf 12953559221) (lf 59930565173323) (lf 13087506460)) (node (lf 1482915) (lf 5436416071) (lf 136905573990584) (lf 15369355310))) (node (node (node (lf 2885804043) (lf 1015898) (lf 2885804043) (lf 2885804043)) (lf 62125695639569) (lf 7852433491) (lf 3424599)) (node (lf 5570256915) (lf 1515577) (lf 193520221225040) (lf 3539325)) (node (lf 10537361555) (lf 4362575929) (lf 130307430383788) (lf 10603749406)) (node (lf 127005338427527) (lf 58829174317131) (lf 3482023) (lf 12214681654))) (node (node (node (lf 24740957921293) (lf 15436054630) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607913) (lf 1540278906820018198) (lf 3514795)) (node (lf 954848893111279762) (lf 136902151184567) (lf 57731273252903) (lf 15369109520)) (node (lf 1288046537603203086) (lf 1859779) (lf 64329148555315) (lf 12215148598)) (node (lf 15637815465) (lf 100344827939109294114947084) (lf 3440927) (lf 136352327729216)))) (node (node (node (node (lf 1138823) (lf 1015875) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 5436465225) (lf 3326259)) (node (lf 96216999387271) (lf 12416622771) (lf 66526426767385) (lf 3408241)) (node (lf 100615985488019) (lf 1548443) (lf 108807751456828358694338600) (lf 10201415704)) (node (lf 1335331) (lf 56630687883271) (lf 2039929) (lf 16643981347))) (node (node (node (lf 11208351879) (lf 14362165334) (lf 11208351879) (lf 11208351879)) (lf 96768768688294) (lf 50033618231379) (lf 3342661)) (node (lf 26939175837705) (lf 3691405335) (lf 68725718605901) (lf 3424633)) (node (lf 119307280507029) (lf 12684992669) (lf 1630361895557480490) (lf 15369207836)) (node (lf 1482925) (lf 7047094345) (lf 1711436585663037500) (lf 11677876270))) (node (node (node (lf 9597722763) (lf 16107044965) (lf 9597722763) (lf 9597722763)) (lf 97318524526737) (lf 16443416787) (lf 3359067)) (node (lf 10403111059) (lf 31339772715033) (lf 125359560868002) (lf 86871082516496)) (node (lf 711654513434574986) (lf 12953559225) (lf 1657386792527921200) (lf 10603937822)) (node (lf 8486322021408760414342) (lf 58829174300683) (lf 3424519) (lf 12214829110))) (node (node (node (lf 774704907479523466) (lf 1015914) (lf 774704907479523466) (lf 774704907479523466)) (lf 8855234388183685070992) (lf 972895731106496662) (lf 3359079)) (node (lf 30238247673875) (lf 106115288703129) (lf 1612345298024710182) (lf 9664610320)) (node (lf 87421577519247) (lf 1679555) (lf 1666395641519685682) (lf 1597603)) (node (lf 1400875) (lf 14027432077) (lf 3227941) (lf 14362001475)))) (node (node (node (node (lf 1204363) (lf 13825253454) (lf 1204363) (lf 1204363)) (lf 11879686285) (lf 62127843434513) (lf 3162431)) (node (lf 113811198713999) (lf 12685090997) (lf 977398781112287384) (lf 3506545)) (node (lf 118208171532423) (lf 1400987) (lf 132506789404841) (lf 10201563160)) (node (lf 1368227) (lf 127008023060679) (lf 1693419988130136120) (lf 100067235512366))) (node (node (node (lf 13356032135) (lf 14362312790) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 63227623530515) (lf 3359055)) (node (lf 114908697059469) (lf 101717107957911) (lf 8389369885) (lf 3187075)) (node (lf 7969822186296669536392) (lf 532535) (lf 68726792478797) (lf 10469916700)) (node (lf 1368103) (lf 15638012103) (lf 3187075) (lf 12214362166))) (node (node (node (lf 10403045515) (lf 16643981413) (lf 10403045515) (lf 10403045515)) (lf 132503030849705) (lf 14564368533) (lf 3490139)) (node (lf 14161240211) (lf 35737953443865) (lf 893029) (lf 100065222246416)) (node (lf 10478164998020038606860) (lf 1597507) (lf 132507057856689) (lf 10604068894)) (node (lf 3825606697) (lf 112163810721930) (lf 3490065) (lf 117660629778496))) (node (node (node (lf 43431850270731) (lf 16643981426) (lf 43431850270731) (lf 43431850270731)) (lf 1466419) (lf 1777753) (lf 3506535)) (node (lf 47830433718279) (lf 136902151184553) (lf 1044962122311188646) (lf 86871619387416)) (node (lf 12953313437) (lf 1876169) (lf 66528306159701) (lf 14362632278)) (node (lf 96218878664843) (lf 1504246261309063182) (lf 3162411) (lf 1876035)))) (node (node (node (node (lf 1597587) (lf 131955220676686) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 7583965257) (lf 3408193)) (node (lf 96217938911367) (lf 16443154581) (lf 1558296054712647706) (lf 3473779)) (node (lf 7895918115861830975622) (lf 68723839311901) (lf 136905372803241) (lf 95667980976156)) (node (lf 335907) (lf 127008023044231) (lf 136905641107641) (lf 113261375242286))) (node (node (node (lf 92918464454791) (lf 868442) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688721) (lf 116562394103954) (lf 3490127)) (node (lf 1204243) (lf 101167352135846) (lf 193520221225040) (lf 3416479)) (node (lf 50029725442059) (lf 450591) (lf 68726792233005) (lf 10940039198)) (node (lf 100616656707719) (lf 15638143177) (lf 3293443) (lf 12214550582))) (node (node (node (lf 13624369291) (lf 15435907174) (lf 13624369291) (lf 13624369291)) (lf 106114751766673) (lf 1761367) (lf 3408225)) (node (lf 29139004497941) (lf 101717107974297) (lf 1941733) (lf 113259361976336)) (node (lf 1302559) (lf 811075) (lf 132506990543024) (lf 10604216350)) (node (lf 12416524455) (lf 5167996941) (lf 3277083) (lf 126456722931776))) (node (node (lf 43432789811215) (lf 12148170899) (lf 48934106505241) (lf 3342697)) (node (lf 87421443301523) (lf 9150449853405433594024) (lf 66528037642343) (lf 105563317338136)) (node (lf 10537345169) (lf 1026937276964864194) (lf 68727597867093) (lf 15435874339)) (node (lf 1417261) (lf 114912858267791) (lf 3408175) (lf 868419))))) (node (node (node (node (node (lf 286727) (lf 1597554) (lf 286727) (lf 286727)) (lf 4094042157) (lf 113813011087502) (lf 3162419)) (node (lf 96216999387275) (lf 7852171315) (lf 8120901705) (lf 3506539)) (node (lf 118208171548823) (lf 12685041835) (lf 66528037642313) (lf 10201284632)) (node (lf 105563720745104) (lf 56630687948871) (lf 136355885383892) (lf 16107462768))) (node (node (node (lf 79187223900077411688054791) (lf 14362124374) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 97318524477583) (lf 941365585509941392) (lf 3195205)) (node (lf 7600770206283894702214) (lf 3825655847) (lf 8389369947) (lf 3252619)) (node (lf 10330573028832560988180) (lf 12953559213) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 1417385) (lf 7047028807) (lf 136904768684216) (lf 126455514972206))) (node (node (node (lf 5033385995) (lf 15436914790) (lf 5033385995) (lf 5033385995)) (lf 62126769446929) (lf 5704933397) (lf 3473751)) (node (lf 10134659219) (lf 31339772813337) (lf 1859683) (lf 3383707)) (node (lf 10537361547) (lf 4362575921) (lf 1974385) (lf 13087522846)) (node (lf 127005875298439) (lf 58829979623499) (lf 3514795) (lf 131953610063926))) (node (node (node (lf 42333143965709) (lf 16107044970) (lf 42333143965709) (lf 42333143965709)) (lf 132503030800529) (lf 119311441649815) (lf 3539297)) (node (lf 954862087519248530) (lf 101717107875993) (lf 1612345848116297798) (lf 126453501706256)) (node (lf 10671579287) (lf 827469) (lf 64329148424243) (lf 12885426211)) (node (lf 15637881001) (lf 14027432139) (lf 3522847) (lf 12885917760)))) (node (node (node (node (lf 1204359) (lf 1597564) (lf 1204359) (lf 1204359)) (lf 11611234445) (lf 44535523123217) (lf 3522871)) (node (lf 113809185431687) (lf 12685058227) (lf 136903762043093) (lf 3441009)) (node (lf 118208171532435) (lf 12013887643) (lf 108807751488355205353373736) (lf 131951596797976)) (node (lf 352291) (lf 98530627489893313900199942) (lf 66528306077785) (lf 16644333688))) (node (node (node (lf 13355835527) (lf 131955757547606) (lf 13355835527) (lf 13355835527)) (lf 96768768688270) (lf 63227757764691) (lf 3211591)) (node (lf 10035389090457605750796) (lf 3691307031) (lf 68725718605853) (lf 3449251)) (node (lf 12416393367) (lf 106115557138589) (lf 1941613) (lf 126454307012636)) (node (lf 1876141) (lf 7047028745) (lf 1711436585662906428) (lf 136351119769646))) (node (node (node (lf 10403029131) (lf 16108003440) (lf 10403029131) (lf 10403029131)) (lf 132503030849709) (lf 14295916693) (lf 3391835)) (node (lf 12013723795) (lf 66524279136281) (lf 1876069) (lf 9663963152)) (node (lf 1286173) (lf 12953559217) (lf 1657386792527724592) (lf 10604027934)) (node (lf 1384489) (lf 58829979607051) (lf 3358987) (lf 12885450816))) (node (node (node (lf 918820095555379338) (lf 16107061360) (lf 918820095555379338) (lf 918820095555379338)) (lf 8855301943827497320592) (lf 118761685926038) (lf 3408231)) (node (lf 47830433718291) (lf 136902151184565) (lf 128108608413863) (lf 136349106503696)) (node (lf 87421510402190) (lf 1745091) (lf 1666395090623021106) (lf 13825064995)) (node (lf 10994466657705893576714) (lf 8707854109071898132620) (lf 3260709) (lf 14362894422)))) (node (node (node (node (lf 1335435) (lf 15369617486) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 7583965261) (lf 3244351)) (node (lf 96217938911371) (lf 12416622741) (lf 1117012018828214424) (lf 3359091)) (node (lf 118209782210711) (lf 103366039781530) (lf 136904835915977) (lf 86871887822876)) (node (lf 1400995) (lf 127008023109831) (lf 1693419987324829752) (lf 105564793733166))) (node (node (node (lf 13745036271623) (lf 827482) (lf 13745036271623) (lf 13745036271623)) (lf 26941189333009) (lf 63228026216531) (lf 3408207)) (node (lf 14026940559) (lf 101717107859607) (lf 14832795804) (lf 3219847)) (node (lf 1269787) (lf 532527) (lf 68726792478765) (lf 136349911810076)) (node (lf 100617059377319) (lf 13490512009) (lf 3195139) (lf 13087719478))) (node (node (node (lf 11476787339) (lf 16644874360) (lf 11476787339) (lf 11476787339)) (lf 106114751783057) (lf 16443482325) (lf 3539291)) (node (lf 14161436819) (lf 66524816023577) (lf 958565) (lf 105562780467216)) (node (lf 10478164998020038557708) (lf 581699) (lf 132506789224625) (lf 131951999451166)) (node (lf 7046832169) (lf 113263322349706) (lf 3522833) (lf 12885639232))) (node (node (node (lf 25839664226311) (lf 1015922) (lf 25839664226311) (lf 25839664226311)) (lf 11289650596080848748562) (lf 5973401673) (lf 3539303)) (node (lf 47832447000599) (lf 136902151184537) (lf 127558852591782) (lf 10939990040)) (node (lf 10671562897) (lf 1745101) (lf 66528306159669) (lf 737315)) (node (lf 11611234443) (lf 1504246261309030414) (lf 3244331) (lf 1876163)))) (node (node (node (node (lf 873787397950750854) (lf 13825359950) (lf 873787397950750854) (lf 873787397950750854)) (lf 26941189349391) (lf 7583965201) (lf 3473729)) (node (lf 113810124955783) (lf 9002857885867424759956) (lf 1558296054712582170) (lf 3506547)) (node (lf 7896026202252887867526) (lf 68723570810909) (lf 8855486620552901755048) (lf 100066027552796)) (node (lf 10773348927599370633250) (lf 7896134315035445444742) (lf 136904835801273) (lf 117659421818926))) (node (node (node (lf 900812294652502150) (lf 16107044954) (lf 900812294652502150) (lf 900812294652502150)) (lf 35737416605713) (lf 117661905731730) (lf 3539279)) (node (lf 3422724115) (lf 101167352135830) (lf 23623073880) (lf 3441021)) (node (lf 50029859659787) (lf 385055) (lf 132507057627309) (lf 95668115193886)) (node (lf 127005875314855) (lf 15638012041) (lf 3326211) (lf 12214640694))) (node (node (node (lf 13624500363) (lf 131956831289446) (lf 13624500363) (lf 13624500363)) (lf 132504104607917) (lf 1540279456911474758) (lf 3440993)) (node (lf 46731190542357) (lf 136901614297269) (lf 2007269) (lf 117657408552976)) (node (lf 2080595991) (lf 1630403) (lf 132506722107568) (lf 11677319203)) (node (lf 11342766217) (lf 6241787981) (lf 3522845) (lf 12885770304))) (node (node (lf 43433863553039) (lf 12282388627) (lf 66526426882073) (lf 3359083)) (node (lf 100615582834835) (lf 9150449853405433594008) (lf 62129454243913) (lf 10201096216)) (node (lf 12953297049) (lf 1630279) (lf 68727597867061) (lf 15436374118)) (node (lf 3288703019) (lf 113813078204559) (lf 3440943) (lf 1597546))))) (node (node (node (node (node (lf 548871) (lf 16643981379) (lf 548871) (lf 548871)) (lf 7315267629) (lf 1712209) (lf 3277107)) (node (lf 113809185431691) (lf 4094107701) (lf 5973286937) (lf 3285391)) (node (lf 100615582834823) (lf 1548467) (lf 66528037642281) (lf 15369175064)) (node (lf 105563720712336) (lf 47834057990151) (lf 136355885383860) (lf 933923))) (node (node (node (lf 11208302727) (lf 15369683030) (lf 11208302727) (lf 11208302727)) (lf 96218744414351) (lf 1080978823225868432) (lf 3227973)) (node (lf 7600842263877932630150) (lf 3825655831) (lf 6241869853) (lf 3375481)) (node (lf 10330573028832560988168) (lf 12953559197) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 1482921) (lf 4899528713) (lf 68727329366077) (lf 11677810734))) (node (node (node (lf 5033517067) (lf 868453) (lf 5033517067) (lf 5033517067)) (lf 91880723694654925561987088) (lf 14564368595) (lf 3490135)) (node (lf 10403094675) (lf 35737953558553) (lf 63229100089443) (lf 83572547584016)) (node (lf 10671579283) (lf 4362543153) (lf 62129722695729) (lf 113260301500446)) (node (lf 6715398561535624495238) (lf 58829979639883) (lf 3547567) (lf 12214747190))) (node (node (node (lf 95117487743115) (lf 933994) (lf 95117487743115) (lf 95117487743115)) (lf 132504104607889) (lf 118211661586583) (lf 3162467)) (node (lf 954862087519273109) (lf 136901614297257) (lf 1612345848116297766) (lf 9664544784)) (node (lf 10671579279) (lf 11953940565911115726914) (lf 1666395641519816786) (lf 12886237248)) (node (lf 15637749897) (lf 15906480331) (lf 3178789) (lf 13825065027)))) (node (node (node (node (lf 1335431) (lf 117661569302606) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 7583965263) (lf 3244349)) (node (lf 96217938927759) (lf 12148170901) (lf 136903762043081) (lf 3457393)) (node (lf 118209782145171) (lf 1466539) (lf 136905372803303) (lf 10201481240)) (node (lf 417827) (lf 118211393167559) (lf 1693419988130267224) (lf 1015843))) (node (node (node (lf 11208417415) (lf 14362230870) (lf 11208417415) (lf 11208417415)) (lf 96768768655502) (lf 63228026200147) (lf 3391821)) (node (lf 10035389090457605750792) (lf 11437233557518980268054) (lf 8389369941) (lf 3473785)) (node (lf 14563877015) (lf 106115557073053) (lf 68727060930667) (lf 10469851164)) (node (lf 1876149) (lf 14027399367) (lf 1711436585126035516) (lf 11677958190))) (node (node (node (lf 11476770955) (lf 933989) (lf 11476770955) (lf 11476770955)) (lf 106114751783081) (lf 14832836821) (lf 3440987)) (node (lf 14161207443) (lf 35737953542169) (lf 827491) (lf 10939924496)) (node (lf 33537051025429) (lf 12953526449) (lf 1657386792259289136) (lf 15369224222)) (node (lf 3825541159) (lf 113813212455051) (lf 3211535) (lf 13087801408))) (node (node (node (lf 918828892453732493) (lf 136355548954736) (lf 918828892453732493) (lf 918828892453732493)) (lf 8855301943827497287824) (lf 118761685827734) (lf 3424615)) (node (lf 47830836387863) (lf 136901614280857) (lf 127558852821190) (lf 9664692240)) (node (lf 10671595673) (lf 1679561) (lf 2007157) (lf 13825761358)) (node (lf 10994736874783114616866) (lf 1695823) (lf 3309861) (lf 737347)))) (node (node (node (node (lf 1597579) (lf 126457662455886) (lf 1597579) (lf 1597579)) (lf 15906349229) (lf 5436448785) (lf 3277119)) (node (lf 113810124955787) (lf 16443187381) (lf 51133398278219) (lf 3391859)) (node (lf 118209782145159) (lf 1548349) (lf 136904835915945) (lf 10469269532)) (node (lf 1466531) (lf 118211393151111) (lf 136905641238745) (lf 11677491246))) (node (node (node (lf 22541666230281) (lf 1876058) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622097) (lf 63228026183699) (lf 3440975)) (node (lf 14027202705) (lf 100617327796375) (lf 14832730268) (lf 3375485)) (node (lf 50029859676187) (lf 532511) (lf 68727060930637) (lf 10469998620)) (node (lf 96218610196615) (lf 14564335817) (lf 3227907) (lf 113261912113206))) (node (node (node (lf 13624270987) (lf 1015909) (lf 13624270987) (lf 13624270987)) (lf 132504104607919) (lf 16443416725) (lf 3318163)) (node (lf 7748434236364146507923) (lf 66524279021593) (lf 1876195) (lf 9664225296)) (node (lf 12684861581) (lf 614467) (lf 132506990739664) (lf 10604134430)) (node (lf 7046897705) (lf 1679437) (lf 3522841) (lf 12885729344))) (node (node (node (lf 43431850270727) (lf 16644014200) (lf 43431850270727) (lf 43431850270727)) (lf 12282405043) (lf 8120901719) (lf 3211625)) (node (lf 47830836371475) (lf 136901614182553) (lf 127008761233574) (lf 95667712540696)) (node (lf 12953313433) (lf 1876173) (lf 68727329415253) (lf 1335386)) (node (lf 11745452171) (lf 1504245711217672206) (lf 3309867) (lf 15435874371)))) (node (node (node (node (lf 1105927) (lf 136353267253326) (lf 1105927) (lf 1105927)) (lf 11142049619144025096206) (lf 132505178595533) (lf 3522881)) (node (lf 113811198697607) (lf 1499191) (lf 1558295504352788506) (lf 3277173)) (node (lf 1253401) (lf 68723570745373) (lf 9150634525732254580904) (lf 105563585773596)) (node (lf 1384611) (lf 8486430125394151096454) (lf 136905574121688) (lf 11677679662))) (node (node (node (lf 1138699) (lf 933978) (lf 1138699) (lf 1138699)) (lf 62125695672337) (lf 1744981) (lf 3359063)) (node (lf 1812127763) (lf 101167352037526) (lf 23623073872) (lf 3473789)) (node (lf 10404098780955983101962) (lf 1432179869500162078) (lf 131957302001868) (lf 100066161770526)) (node (lf 100617059360903) (lf 1663051) (lf 3350935) (lf 15369420854))) (node (node (node (lf 7453250302387237781643) (lf 15435972710) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030833297) (lf 1540279456911474710) (lf 3473761)) (node (lf 117110136348821) (lf 106115288719529) (lf 1892455) (lf 9664413712)) (node (lf 2080595983) (lf 1663171) (lf 1085497268139327664) (lf 11678277678)) (node (lf 15637749927) (lf 7315628109) (lf 3359007) (lf 131954281152576))) (node (node (lf 43433863667727) (lf 819754100241744018) (lf 8120901717) (lf 3391851)) (node (lf 118207768879251) (lf 9150418326558640242840) (lf 62129454243881) (lf 13087473688)) (node (lf 12953297041) (lf 47834058006599) (lf 68727329169461) (lf 868387)) (node (lf 4094009387) (lf 114363102478534) (lf 3506479) (lf 16107044931))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16644595832) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686315) (lf 5436465229) (lf 3309875)) (node (lf 87420906365063) (lf 7852236853) (lf 8120901657) (lf 3375473)) (node (lf 118209782161559) (lf 1548459) (lf 62129453998121) (lf 126454038577176)) (node (lf 105563586494608) (lf 56630151012359) (lf 134705476960436) (lf 1335410))) (node (node (node (lf 10134610055) (lf 126458199326806) (lf 10134610055) (lf 10134610055)) (lf 792729753094504590) (lf 1728595) (lf 3293509)) (node (lf 1187857) (lf 3691405351) (lf 68725718605909) (lf 3408249)) (node (lf 10330573028832560971784) (lf 12685058205) (lf 1630362445917274154) (lf 10469720092)) (node (lf 1876137) (lf 5973352521) (lf 1711436585663037532) (lf 131953073193006))) (node (node (node (lf 80396297311661228071944203) (lf 1876074) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 106114751783085) (lf 14832804051) (lf 3539287)) (node (lf 12013707411) (lf 66524816023607) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 10671579275) (lf 1441187618913452080) (lf 1657386792527921232) (lf 117658348077086)) (node (lf 8486285992611741450374) (lf 50033081278475) (lf 3383707) (lf 136351656640566))) (node (node (node (lf 95118293049483) (lf 16643981418) (lf 95118293049483) (lf 95118293049483)) (lf 7084346957107568115856) (lf 118761685926086) (lf 3342691)) (node (lf 1237015) (lf 136901614297241) (lf 1612345848116068390) (lf 131951059927056)) (node (lf 10671546511) (lf 1646787) (lf 1666395641519816754) (lf 1597475)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 3195173) (lf 13826023502)))) (node (node (node (node (lf 1597575) (lf 13825163342) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 5436465169) (lf 3277117)) (node (lf 113810124972175) (lf 16443154611) (lf 136903762043033) (lf 3482023)) (node (lf 100615985488007) (lf 1466523) (lf 132506789404873) (lf 136349643374616)) (node (lf 811043) (lf 113812943986823) (lf 1693419988130267192) (lf 1335420))) (node (node (node (lf 13355901063) (lf 136353804124246) (lf 13355901063) (lf 13355901063)) (lf 96218677297294) (lf 50033483997203) (lf 3457357)) (node (lf 9731956877) (lf 101717107957927) (lf 8389369933) (lf 3506553)) (node (lf 14564139161) (lf 864795044384964764) (lf 62129722712109) (lf 131951865233436)) (node (lf 1026919682631073954) (lf 14564270279) (lf 3162371) (lf 105565330604086))) (node (node (node (lf 13624254603) (lf 1876082) (lf 13624254603) (lf 13624254603)) (lf 97318524493969) (lf 16443449557) (lf 3473755)) (node (lf 12013756563) (lf 66524279119897) (lf 860261) (lf 95667175669776)) (node (lf 10478164998020038606868) (lf 106115490054320) (lf 132507057856721) (lf 126454441230366)) (node (lf 7046766631) (lf 113263389532354) (lf 3375377) (lf 113262583201856))) (node (node (node (lf 1171471) (lf 16107143280) (lf 1171471) (lf 1171471)) (lf 8855301943827363070096) (lf 118211594469526) (lf 3457383)) (node (lf 30238247673863) (lf 106115288604825) (lf 127558852821158) (lf 85772107743256)) (node (lf 10671595665) (lf 1745097) (lf 68727597867123) (lf 14362001443)) (node (lf 11745468587) (lf 1504246261309063238) (lf 3326245) (lf 1597530)))) (node (node (node (node (lf 1335443) (lf 13825294414) (lf 1335443) (lf 1335443)) (lf 8707709976289488486540) (lf 62127843418129) (lf 3350935)) (node (lf 113811198697611) (lf 16443220149) (lf 1558296054712647754) (lf 3424627)) (node (lf 6715326495144419672198) (lf 68723839311925) (lf 136905372803273) (lf 10940022812)) (node (lf 1859747) (lf 127007486173319) (lf 136905641238713) (lf 13087653934))) (node (node (node (lf 40133852274697) (lf 15435874394) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446959) (lf 118211795902611) (lf 3457359)) (node (lf 7674638247921714299016) (lf 828762948696850582) (lf 193520221225040) (lf 3391869)) (node (lf 50029725442067) (lf 450607) (lf 68727060930605) (lf 10603487262)) (node (lf 127005338443943) (lf 15638077641) (lf 3260675) (lf 117659958689846))) (node (node (node (lf 11476885643) (lf 1876092) (lf 11476885643) (lf 11476885643)) (lf 132503030849681) (lf 9003002018649834406036) (lf 3375457)) (node (lf 15944596496403) (lf 106115288719541) (lf 1908965) (lf 13087408144)) (node (lf 8117414155484147122316) (lf 680003) (lf 132506990739632) (lf 136350046027806)) (node (lf 11879653543) (lf 6241755211) (lf 3244315) (lf 15369502784))) (node (node (lf 25840603766799) (lf 100617462112403) (lf 5973401625) (lf 3309929)) (node (lf 47830836371463) (lf 7084382990303170461848) (lf 1908841) (lf 100065759117336)) (node (lf 12953313425) (lf 1876181) (lf 68727329415221) (lf 1876003)) (node (lf 783720904639398026) (lf 114912858300615) (lf 3326251) (lf 15436636262)))) (node (node (node (node (lf 1543626759) (lf 13825441870) (lf 1543626759) (lf 1543626759)) (lf 97318524510375) (lf 132505178595529) (lf 3547567)) (node (lf 113811198828687) (lf 3825655859) (lf 6241869909) (lf 3309941)) (node (lf 48929945346069) (lf 11658630518499183001628) (lf 9150666052578913616040) (lf 10469531676)) (node (lf 1417379) (lf 8486466154191170060422) (lf 136905574121656) (lf 11677769774))) (node (node (node (lf 1812062219) (lf 16643981402) (lf 1812062219) (lf 1812062219)) (lf 35737416572945) (lf 5973385299) (lf 3408215)) (node (lf 3422740499) (lf 100617260679318) (lf 23623041104) (lf 3506557)) (node (lf 10671595675) (lf 1581121) (lf 131957302001836) (lf 105563719991326)) (node (lf 127005875364007) (lf 50033081294923) (lf 3449251) (lf 126456051843126))) (node (node (node (lf 15944059559947) (lf 136354877866086) (lf 15944059559947) (lf 15944059559947)) (lf 106114751733905) (lf 1540279456911376406) (lf 3490145)) (node (lf 810733705035423890) (lf 106115288719513) (lf 57731273482311) (lf 9664503824)) (node (lf 2080563215) (lf 1728707) (lf 64329148555347) (lf 12214255651)) (node (lf 12416589993) (lf 7315496973) (lf 3408159) (lf 12885835840))) (node (node (lf 81604190059559036492267526) (lf 1482805) (lf 5973385241) (lf 3441003)) (node (lf 87421443301511) (lf 9150449853405433495704) (lf 66527500755017) (lf 113259898847256)) (node (lf 12953264273) (lf 56630151028807) (lf 112434528969722038816768052) (lf 1335402)) (node (lf 3020251149) (lf 114363102478478) (lf 3522863) (lf 16107724912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21de11c82430f25 0x21dc36782370da5 0x21de1da8378846f 0xffa43cc40507fd) (w 0x19a243dc403075a 0x1b0c2ee487d8d86 0x21fe24387068bbb 0x121c385488189f2)) (q (w 0x14c050488390da 0x163c2e086ac8143 0x171430e46ad8cde 0x21fe43f885e8c3b) (w 0x1a2a442c6ab0d51 0x1534443c6a90d56 0xcc43c848898b1e 0x1aac32d488b8666))) (q (q (w 0x12fc447c6a9111b 0x1632449c5911123 0x177432b489589f2 0x138c43e86a48bbb) (w 0x1b8a44bc4f9112a 0x17b244cc85b0836 0xd940cd86270caa 0x19be2e0866e9137)) (q (w 0x1ab4272489d89d2 0x227e0ee851e8d5b 0x21da450c0270801 0x228e200887787c6) (w 0x178a452c6c30d0d 0x19842e845e38b8a 0x4140de82bc8ba3 0x20ec252872e914f)))) (q (q (q (w 0x22ae1bd84009153 0x1cfa456c41b097d 0x100a457c7af0672 0x5b439248a39146) (w 0x121c4108701094a 0x22c625f84bd08ea 0x5aa301c6b10c05 0x13ac28e48b38226)) (q (w 0xf341fe48b58762 0x156c1f38556916f 0xeb41da846c9173 0x19a645286689177) (w 0x221c2a448bd8a8e 0x221e29684f90b26 0xeb41ce841d06f1 0x23062868556917f))) (q (q (w 0x1f8a461c1bf09dd 0x1ae432c48c5864a 0x232625e88c78d6e 0x232e3f587710035) (w 0x23363c8809f0f69 0x1d84467c0930035 0x1eb2468c7910f66 0x233e3c7880b119e)) (q (w 0x197a469c5c70d69 0x1a3c31b48d58cc2 0x18e633086388c6f 0x17760b085dd0979) (w 0x195c46bc6c30c91 0x1fbc3ba801a91b3 0x236e0a081430eeb 0x6a46ec8d70d69))))) (q (q (q (q (w 0x6a46fc78f1016 0xff2470c7cd0eca 0x27c40748e38726 0x25440748e58f3a) (w 0x1aac32048e78eea 0x18f6361863c91d3 0x1d8400d48eb8d4a 0x17142ff47618f66)) (q (w 0x17fe47486348b8b 0xafa0f8c1f10455 0x11d43e348ed837e 0x18f432b48ef8f6e) (w 0x12f4479c45f11e3 0x23de35c86b691eb 0x170e2e1865f0979 0x1e3c3d68247035d))) (q (q (w 0x27c11548f990ae 0x23e412687ac91f7 0x20943b881ae91f3 0x23f631083648ee3) (w 0x1e3e42b878f035d 0x16f60cd85bd0bdd 0x17be0fa8097045d 0x1cf247fc051045d)) (q (w 0x25447049018662 0x25404987989207 0x6440ca82be920b 0x51c0a28774920f) (w 0x242e049816a9213 0x240c3e7490d828e 0xd6c1af846e9207 0x244619b8792921f)))) (q (q (q (w 0x244e3e787af013e 0x244c19983311199 0x238419887609227 0x51c0a2801a922b) (w 0x246604f816a922f 0x130248dc255069d 0x1314383491d918e 0x24863618630923f)) (q (w 0x24961f989238cae 0x18fc325c6b90c95 0x1d22494c499124f 0x190a495c7550866) (w 0xd6c1cf492d8cde 0x24c60df84f2925f 0x16c499c1bf045d 0x25c20083ff073e))) (q (q (w 0x21742198836926b 0x1d0c2f7801a926f 0x1f4c21987de8bdf 0x1c6418c87ac9273) (w 0x1cfc199873a9277 0xcd419d8792927b 0xd8427a493d927a 0x1e5c00d493f86b6)) (q (w 0x241c00d475d8eba 0x6a4a0c90f120f 0x1d423b6c7e70eda 0x38a4a1c755098a) (w 0x7d4115428d851a 0x156a4a3c097128b 0x92c45c48bf917e 0x71e0c881c69293)))))) (q (q (q (q (q (w 0x15642ab83b70a39 0x6cc126822c9297 0x135c26d859e929b 0x254613d82ba929f) (w 0xee42ad495381f6 0xf8c2124955876a 0x255e2008403076a 0x1eaa2e0c5c10d19)) (q (w 0x10924acc79b08ea 0x19ea4adc36f06e6 0x2576352867b8d86 0xbea4afc3970801) (w 0xbf217dc2ff034a 0x1a5a17fc1a30352 0x1b0c34946978d56 0x258e295855692c3))) (q (q (w 0x156c2ab83e70a81 0x1ad24b2c1a703c6 0x258434349678cf6 0x1a4e469869292d3) (w 0x164a469c88f0981 0x16fc35d496b8d4a 0x15022dfc6a90b56 0x23dc353454189b2)) (q (w 0x25be35885ae92db 0x25c60cd80070bca 0x16424b9c5710b21 0x15bc3ab4975890e) (w 0x25e635c869492ef 0x159c4bdc9610d49 0x1a5435c866a92fb 0x25fe2b584e90d2b)))) (q (q (q (w 0x1a4bbc9770eb1 0x24ba2d7c5b10b5e 0x23dc34445b1875a 0x100c2d883fe9303) (w 0xb14163870e8b63 0xb1e20f8378858b 0x234c4c1c2cb12e9 0x39c0b548d3890e)) (q (w 0x261e25885a6930b 0x13044c4c88f0b25 0x18c645286309317 0x229627c841b0a99) (w 0x8aa4c6c68f0d01 0x8aa4c7c209041e 0x1ae433e499183ae 0x264e16e834e8cfb))) (q (q (w 0x262a4cac41f0801 0x207a4c5c41b09f2 0x27c3ae49978ade 0x13dc2c949998136) (w 0x1e9c11a86e69337 0x14b42d64235846e 0x267e16587e0933b 0x354149845101c9)) (q (w 0x2686296854a81cb 0xaea336c6ab0cd9 0x100a4d1c1c703b2 0x1441ff49a58726) (w 0xb4018846e934f 0x26ae26284e89353 0x240a4d6c09f07fd 0x100a481c7cf0136))))) (q (q (q (q (w 0x16743f049af8062 0x14724d8c56d0ade 0x26ce2aa855903c2 0x11ba4dac46f0fa1) (w 0x25ec2c849b7872a 0x68c180497b8aca 0x168c14a85869373 0x15bc3ef49bb8b3a)) (q (w 0x26fe29687dc937b 0x9aa4e0c47b0b21 0x245a135c26d0346 0x1672136c7cd0eca) (w 0x146a3b2c4f70ada 0x245e2ce85a103c6 0x100a4e1c1e10b45 0x7640e349c5813e))) (q (q (w 0x27264d182be938f 0x1bce37e86f30035 0x171e2e386b50b59 0xd94003896f0c41) (w 0x35c01b80330c43 0x1bf6091812501b6 0x167a0cec19d0035 0xebc1cd496f89ee)) (q (w 0x12cc1b984b49397 0x12d633086908967 0x273601a82d50249 0x273e1df83c70c41) (w 0x171e24b85c70c91 0x115e232846308ad 0x12da232c2610aad 0x10341f884b79246)))) (q (q (q (w 0x274629685228c93 0x12fa4e9c50d0ab5 0x126a4eac45f11e2 0x193a4ebc3c5026a) (w 0x14a424b86810d1e 0xde24ecc3c50d03 0x276e4aa85570a76 0x224624388910b25)) (q (w 0xe4c23749dd89f2 0x2786251849a93bf 0x269a4c8c991045d 0x236425d49a780b2) (w 0x1a6a4f2c49913c7 0x279e32885650cc2 0x151a25ac4b50cbd 0xfba32fc4fb0832))) (q (q (w 0x12ea4f4c4bf1246 0x151a320c641111a 0x121c25d488d881a 0x27b620786ce93d7) (w 0x12ea4f7c1d7038d 0x1ade35b86b90cb2 0xd924f8c4a30f59 0xce43c846298c52)) (q (w 0x22f645e84e293e7 0x27524fac54f0b39 0x198432249f781e6 0x182e30f860a8c8b) (w 0xff24fcc40507f9 0x19324fdc3ff0056 0x12f2354c6a90d56 0x11c423349fd881a))))))) (q (q (q (q (q (q (w 0x27ec1cf49ff86f6 0xb40e3439f87fa 0x12f24fdc2b90576 0x236425e4a018836) (w 0x1a3c32e84be9407 0x1172346c5470d1a 0x13ba502c65b11d2 0x282628a8a078376)) (q (w 0x125a312c62506c9 0x26042d349e393c6 0xe6a506c5471417 0x283e27684ef0062) (w 0x227e276889f09e9 0x146a508c50d0b39 0x41c2494a1383ba 0xd9250ac46708de))) (q (q (w 0x223c2c646278c4e 0x13a40e7850a942f 0x248c25e41cf89c6 0x1e450dc3f11433) (w 0x249425f4a1d881e 0x19463308650924b 0x198649e81131115 0xd3a4f9c9f30e75)) (q (w 0xe0c1f74a1f862a 0x288e1c984669443 0x1392512c50d0aa9 0xdec1f94a278362) (w 0x28ae17085a09453 0x712063c0c70519 0x136c2c141c58322 0x160e26d8586851b)))) (q (q (q (w 0xe6a264c1970991 0x65413e439b86b6 0x10e61af843884fb 0x10ea0fbc19303ed) (w 0x6440e4443b86be 0x161e26b88b48393 0x16121cec35b0739 0xd741e8458589b6)) (q (w 0xf3e1ae83ce87a3 0x21da1e9c35d07a5 0x135c28d487786ba 0x147e26b851e8a37) (w 0x14fa29ec4d90a79 0x135c28e453f89b2 0x8d619f82348a3b 0x272a45ac0951331))) (q (q (w 0xcfc330499986b6 0x7b60c581ec8cc3 0x142a284c4cf0a11 0x134c2bf450b899e) (w 0x6360c682728aff 0xe2a0f5c18b03d5 0x63c263427386a6 0x131e39c85ee8717)) (q (w 0x273a2f7c0151269 0xd6c45f493586aa 0x272e23b89f6917f 0x1a2dcc5b9000d) (w 0x16cc00345bb8b76 0x16d62da80068b67 0x8a003c5b7000d 0x172c02340238b92))))) (q (q (q (q (w 0x16de2f2819a808f 0x66a2e4c5e70335 0x17ac0cd45cb8bd2 0x66e2f6819a8bcb) (w 0xcf22f3c6130679 0x184419e45e98c2a 0xd963118364867b 0xf822f5c62f07c1)) (q (w 0x8a1f0c6b90c5a 0x1a3c2f540238d56 0x11e36180468bd7 0x17522e9c61f0ba5) (w 0x187c2ed45d58c3e 0x17b635886648bb7 0xcf22f8c6b10be1 0x1acc2d9433d8d62))) (q (q (w 0x172635985c88b67 0x16d21b2c6b306c9 0x1a8c2e545b58d46 0x184635186248b97) (w 0x1792003c685000d 0x19542dc45e58d0a 0x184e32a86268b73 0x18222fbc6170bed)) (q (w 0x185c2dd46098c2e 0x6460c8801a8b77 0x6a0d0c1a10035 0x62400d4197832e) (w 0x64e0c9801a8313 0x6a0cac1950035 0x1ce400d419f833e 0x185e3bd801a8c2b)))) (q (q (q (w 0x6a30fc7870035 0x1c5c00d46238f06 0x189e3c5801a8c4b 0x6a316c77f0035) (w 0x340d7401b8d9a 0x4e00981ae801b 0x6ba00bc017035d 0xd641c541af8ed2)) (q (w 0x1354264438b899a 0x161e0ee85868993 0x6220cbc361032d 0x1fcc0d741898ece) (w 0x18563a18614835f 0x187a30bc7f70c2d 0x1ffc311461f9006 0x189639086248c47))) (q (q (w 0x18b2313c8070c4d 0x1b5c00d462d8ff6 0x17be00485ee8037 0x2882317c37b07f9) (w 0x192c3194655878a 0x68c28e855a8ccb 0x26cc342c5410426 0x1a8e17087908d1f)) (q (w 0x1aae009800d0329 0x226a1d3c3a71135 0x2722358c4ff0a02 0x181a359c00b019a) (w 0x23ac22e46b98b72 0x17fc1fa46c38b22 0x1b5e493849c8d9b 0x10041fe805507a1)))))) (q (q (q (q (q (w 0x156c10985408e2f 0x259c4e847398aaa 0x1da646e849a8ecf 0x7da3bdc4ab13ad) (w 0x26042d4477f80a6 0x5c006875c8f07 0x41c23547878026 0x1fce0eb82b88f17)) (q (w 0xfca403c10b0325 0x125a4b3c075070e 0x23dc33549cf8cca 0x237646e849893ef) (w 0x288624c892708b9 0x28b6219847b01da 0x28be34d86510931 0x171a361c0f30d85))) (q (q (w 0x19c2518c52d078a 0xe0c27184970ca2 0xce43514a33878a 0xbac17887868d47) (w 0x14b43d24a358f42 0x169a51cc5a7146f 0x23dc24b85650a42 0x28ee31b83f48a43)) (q (w 0x28f6360861d068d 0x28fe08781090eb9 0x642520c0f308b9 0xb2c3614a438052) (w 0xc642df85908d87 0x15922dfc56f0956 0x1543ae4a4592f2 0x22544ae89d080ab)))) (q (q (q (w 0x1eb24aec56f098a 0x14d444d4a478ade 0x9c42b34a498a6e 0x293629685469497) (w 0x1682527c50d141d 0xe0c2714a518ada 0x295617085a294a7 0x295e09a84ab0931)) (q (w 0x125a52cc6970c99 0x5ec49e49e793ce 0x29761bd846e94b7 0x1e1a52fc02b08dd) (w 0x40c23547878f42 0x15340e8858e94c3 0x14b42d34a638a0a 0xdec213846694cb))) (q (q (w 0x119c066843894cf 0x143c2764a6988da 0x13242764a6b8722 0x29be1c884ec94db) (w 0x13b2538c8d50975 0xa840c64a7386f6 0xf741eb85228543 0xf7635b85aa87af)) (q (w 0x13ba532c56f14c9 0x12ea53ac4f50762 0x12c425d4a05940a 0x266e160899a94ef) (w 0xaea1ccc39908d9 0xe0c22d4a79819e 0xdbc1d68a6894f7 0xdbc1c88a6894fb))))) (q (q (q (q (w 0xdb428787388723 0x29fe25884bc8a1f 0xd3a540c1110731 0x231c2d64a8385c2) (w 0x13b401881c4950b 0x11c42d04a8789de 0x11b40378a289513 0x111443b4a2982d6)) (q (w 0x2a2e28b837890ef 0x2a36246848b06f1 0x283a289c51314dd 0x26ea537c4ed075e) (w 0x1682547c36f0a2e 0xedc4dd4a918b06 0x17c40f54a9386de 0x13dc27645f18b6e))) (q (q (w 0x2a5e13d82be952b 0x17042d387650a8d 0x1d9632c88f70cba 0x99a54cc2970b05) (w 0x6942c14267840e 0x236424d4a9b8a36 0x10cc53d4a9d8976 0x2a7e202855894f7)) (q (w 0x1a0a287c3b50a1d 0x10345264aa191aa 0x2a96191834e9547 0x2a9e38c81710e75) (w 0x116c24b83bd0c5d 0x146a317c63d11ae 0xe4c2764aa983c2 0xff41d7839e9557)))) (q (q (q (w 0x2ab62c085a0873f 0x11b22e4c5c90c01 0x71a300c3951142 0x2902450c5190a1a) (w 0x1542004a4188ee 0x1561c988e30c02 0x12f4471c4b50a95 0x154066846c955f)) (q (w 0x29a202aca230726 0x16aa558c36f071a 0x223c25d4ab38ade 0xd961b2862a911f) (w 0x15fa315c4330c5d 0x13ca317c6130d3e 0xf942aa469f89ee 0xb1e20e82c6956b))) (q (q (w 0xde420f85170e71 0xe361c68716956f 0x1ce21f2c3e50d09 0xf944d94685956a) (w 0x26ce08082ba87cb 0x1e72302c6050319 0x111421c4ab58946 0x11b40668a229573)) (q (w 0xee444f4abb8726 0x285c25f4abd89da 0x2afe20c8503142f 0x482560c6450d35) (w 0x75c0e24ac38066 0x2b1e25a854c958b 0x1172564c41b115a 0x10cc22d4acb8866)))))))) (q (q (q (q (q (q (q (w 0x1aa6354858e959b 0x1b0e2b784330d85 0x249e24b892708c1 0x1eaa567c4330f51) (w 0x9c415c4ad188f6 0x1826304862895a7 0x2b561e289cf0ca9 0x18fa56bc6390d05)) (q (w 0x14342764a45948a 0x2b6e17885a295b3 0x196447b8a370b59 0x1e9c2518add8976) (w 0x8c41a74adf88e2 0x28e2571c31515c3 0xd3c11885490b4a 0x23dc56f85a5862a))) (q (q (w 0x12ec32e86590b82 0x11c43d3879d0946 0x12ea56fc59b09ee 0x1eb2542c4b1150a) (w 0xc843c34adf95be 0x12c456e4ae5954a 0x2b7618a83250e32 0x147c0f081e3069e)) (q (w 0xee423887ad0f4e 0x15b451c4adf95be 0x113c2c14a398b3e 0x6a4574c59f15cf) (w 0x2bae1a7817d04d2 0x23dc3d38a390f59 0x1c6425884bb0cb2 0x2bae23887ad15d6)))) (q (q (q (w 0x19742e08a370a95 0x97c367841b115a 0x11c43d687a715d6 0x22b2575c34f0462) (w 0x2baa576c41b11c6 0xa5c2cf4aeb95be 0x196447b8a3895df 0xc9438c84b10976)) (q (w 0x28e623887ad0f4e 0x2baa578c4b107b9 0x16e251ccadf1472 0x27a406b80ef0792) (w 0xeac1d18127024a 0xf0403183e095d7 0x18a21f0caeb0c52 0x2aac1ea87a30cbe))) (q (q (w 0x1e7c3d08797151a 0x1384284465f8f2a 0x27542b183a5055a 0x1e6c0798a41024a) (w 0x15d41f087990cbe 0x1e7c3cb87a90992 0x17542c4875b0f2a 0x195c31e86630c16)) (q (w 0x196447b85a70a8e 0x14b42a582410962 0x22b432e85c10f4a 0x66c33c841b08e2) (w 0x16b4120831b0b7a 0x23dc3d2852d0a96 0x12c432e86590b82 0x1b3c38c841b115a))))) (q (q (q (q (w 0x1d6c3cf817702e2 0x28d40fc82c108e2 0xce439d82f30dea 0x1e9c51c82e10f22) (w 0x226a1d2cadf0f5a 0x10642828579063a 0x15242d385ad0826 0x19642e088f70a96)) (q (w 0x12c413f84bb0cba 0x5f412c87190f0e 0x1e7c57686cf04be 0x28dc118875b0f2a) (w 0x2b743d58471069e 0xc7c2d543e188e2 0x1794524860f095a 0x22142c88a63059e))) (q (q (w 0x196432d85c111ee 0x1bd420d88ad0cba 0x52c0be817b0d9e 0xcfc3ad87950f3e) (w 0xb3e2b78abf0a6e 0x159c218829f0319 0x199c301838b0aca 0x104e52485bd0b6e)) (q (w 0x22542c8831b0a0a 0x23dc44285ab0b1a 0x195c32c865b12c2 0xb3c38c84b10976) (w 0x1e543cf856f157e 0xb3e29b852d0eb6 0x1ea21f0c3e10f4d 0x196c44285910ade)))) (q (q (q (w 0x5f436788ad0833 0x12ea218c2c108e2 0x1c6425884198832 0x10c616084710862) (w 0x18a418f84af0b59 0x17942de8a490c1e 0x140c2bd857903f2 0x164c2c887870a0a)) (q (w 0x23dc44282d705ba 0xce432c865b0f22 0x5c4367873b115a 0x1e543cf814b02fa) (w 0x12b6160833f0eb6 0xe943d5843107c1 0x29221d2c7ad0f4e 0x104a1f0c57b0af2))) (q (q (w 0xc7418d85050a06 0x169c2c8858d112a 0x25842b785ab14ca 0x221432c88f70cae) (w 0xb3c2d344138cb6 0x16942d542cf8ade 0x168427b856d0863 0x23dc32e85c10b46)) (q (w 0x1ea2257c4bb0cb2 0x23dc25787ab059e 0xe943d384bb0cb2 0x11dc3cd42cf8f5a) (w 0x170447b8430895f 0x71a218c65d0cb2 0xaec15c811500aa 0x1e1c23b82750f36)))))) (q (q (q (q (q (w 0x1b3c0bf82590dea 0x1014206841b0f32 0x7842b68431097a 0x1e442d185a109ee) (w 0x153202ac73b0672 0x19742d185c109ee 0x5dc367841b097a 0x16aa02ac23100aa)) (q (w 0x14142c58a490636 0x170447b854d0a96 0x106c25e865d0cb2 0x5ec0bf87190d9e) (w 0x11f424184870dea 0xd3c11880550f56 0x1563ad87950f3e 0xae2218ca510b55))) (q (q (w 0x168c0ee84e1860a 0x1cec19c8ae50f22 0x12f420d86cf02ee 0xc5421886bf11aa) (w 0x16b22b1c0550696 0x196447b85ab07c2 0x106c57284bd0396 0x121c37a817f0d9e)) (q (w 0xd2c2b187ab0906 0x1e7c1678055062a 0xe943d3875b0f2a 0x1563d68ab50f5a) (w 0x106c25e8a370ec9 0xce439d81770d9e 0x1eb2167c2e10f22 0x27ca1f0c2c10832)))) (q (q (q (w 0x1eaa2b1c17505be 0x1543d382cf07c2 0x1eaa1f0c7ad074a 0x5c4256873b0d46) (w 0x1e9c1f084b10e32 0x2a9a1f0c7ad00aa 0xb3c3c884b10672 0xf8424387ab05c2)) (q (w 0x1e9c02a85630dea 0x64202ac3a50f5a 0x11b2066c02d019a 0xb4c3e342cf872a) (w 0x121c08186f6874b 0x228a1f0c7c711de 0x26dc1ca846d088a 0x162e24387c6895b))) (q (q (w 0x1d822d2c0910455 0x183e3de80170026 0x2b1232fc56f0ac9 0x2792333c0290446) (w 0x343074679894a 0x130e2618a948c1f 0x8aa351c0890459 0x92c1154a3784ae)) (q (w 0x44408587609473 0x298e04b840294a3 0x2a564c881c9045d 0x24a656684331251) (w 0x169c260852b153d 0x1a9c35788f711aa 0x2a9e04f8400953f 0xf424b5c63d12d5))))) (q (q (q (q (w 0x103c4f44ab587c6 0xe0c3668a7a957f 0x10cc36b8a7a8d9b 0x51c0a287608daf) (w 0x183e3de860e958b 0x8a256ec1dd0391 0xc843074adf836e 0xfc43da4ae58646)) (q (w 0x16aa575c06f013a 0x22c20048c99192 0x24744ce4af3872a 0x844034491d8836) (w 0x245a034c55907d6 0x159254dc9bb1536 0x2bde2748af58d2a 0x11b257cc28f04f9))) (q (q (w 0x65257dc467019a 0x252a57ec0cb004e 0x2c060d18aff8496 0x8aa34ac6950acd) (w 0x2ae42364b038aa6 0x2c161ca89b71573 0x652583c3cd0849 0x2ad42004b098196)) (q (w 0x11b2585c9c5156b 0x26dc4e2840110ee 0xebc1ce4877872a 0x2c3e237846b161b) (w 0x2b72588c8850b1d 0x6fc15e4b138a1a 0x64c0c8822e962b 0xd6c1ae89c4962f)))) (q (q (q (w 0x27c08888769633 0xe4c02d8a9490ef 0x1dd258dc40107fe 0x71258ec1110216) (w 0x2c7e27684f503ba 0x13a2590c39309e9 0xe4c58f4b2386f6 0x2c9e55c846e964b)) (q (w 0x13064d084b50981 0x13dc2b687830a91 0x214a3c1c5a30b42 0xd941394b29929e) (w 0x13dc272427386a6 0x135c555884286cb 0x13344b84b2b89aa 0x96c55244cd86b2))) (q (q (w 0xee41d8846c965b 0x14a433e866a965f 0xac5864b3189d2 0x167a599c46f08d6) (w 0xac27a436586ca 0x124c2354b358052 0xdb445d838c966f 0x43c08488ca871b)) (q (w 0x24008811a9177 0x2cee45d816a9673 0xaf415c810f1611 0x25b64b685a8967b) (w 0x10021c7c38f1329 0x107e20f87390762 0x15bc2438a9f0b21 0x257e04d895e8e73))))))) (q (q (q (q (q (q (w 0x15ac2b282830319 0xec44974995898a 0x2d0610b8012967f 0x8ba5a1c3af125d) (w 0x2d1e0188b458622 0x17e02f806112e1 0x25c609b80d7029d 0x1b225a4c4c50acd)) (q (w 0x1b6203ec07b00fa 0x1de03e874500ee 0x153203ec38307e5 0x24443d74b4b8822) (w 0x103434649119116 0xcec19b873c8d1b 0x2d3e20683f0969b 0x280e2528a030935))) (q (q (w 0x17d60f585b90be9 0x213c009800d0c3d 0x934123800c96a3 0x93412386aa96a7) (w 0x10442ac87c296ab 0x19941f84b57880a 0x64c0c882288ccb 0x2d660d78013001a)) (q (w 0x4c11580930e99 0x5d43a64b5b83ea 0x18525afc00d16bb 0xce45af8b5b02ea) (w 0x2d7400b4b5b8c1e 0x2d6e307833916b6 0x15a425d88d50d35 0x11ac3a3892b08ea)))) (q (q (q (w 0x9f4258897701a6 0xc4c13887590eaa 0x11d44f24b5d8eae 0x1d64255892b16bf) (w 0x28c55d87490e8e 0xa40e480510c2a 0x2d74099822b0452 0x2d760f787570e26)) (q (w 0x8ac11480511485 0xce43d981ef1487 0x2d8e21989e496c3 0x128c5b2c7b711de) (w 0x1ee423587c90f8a 0xce40998b6101a2 0x4d42358b6496c3 0x9f43dc84b101a6))) (q (q (w 0x2d8418987c90f8a 0x4bc5ae83390e36 0x5d4095817f02f6 0xb7c5ad832303de) (w 0xbbe17782f305d2 0xb7c0ba8b4d0ac5 0xf1450142ef85de 0x158e5a689f285e7)) (q (w 0xbba4f9c27d0625 0x5c5ac42ef869a 0x22bc19a890096b3 0x340098614915f) (w 0x104444449018e9a 0x2743a7874509f2 0x18c41f84889966a 0x2d6e20883c51342))))) (q (q (q (q (w 0x1bc44484c70e8a 0x1b243a982af045e 0x81c124824b0626 0x1d4411882c11202) (w 0x15bc3a487430992 0xc4a5aec7550eb2 0x2d7400b827b040e 0x5c4804b5d8e9a)) (q (w 0x28f44ce49018e9a 0x8ba5b0c3190956 0x50c30a81bd1112 0x1d242b78b610e26) (w 0x1d643a884c90eaa 0x2d8438948898e86 0x1d643a887490282 0x2d7436487531112))) (q (q (w 0x81c10782490496 0x24043ab82c10462 0x1d1c49585c69113 0x14b425583c50632) (w 0x1d443a487131666 0x8ac189814101a2 0x2d763a2890103de 0x1d544a189770d59)) (q (w 0x1da44ce46ad8eae 0x13e43564769878a 0x6fc3a781b10eae 0x2d9648081ef0452) (w 0x235c3a3892b0931 0x16a423886b508d6 0x25dc2df84ab0632 0x3443aa87490e26)))) (q (q (q (w 0xc4c0998a430282 0x1d4c4a5852b042a 0xacc157875916ca 0xb044448229037e) (w 0x7bc3a687570e86 0x25f42c748899202 0x9c43aa894312ee 0x25b42c7497d8eae)) (q (w 0x24f4444873e92db 0x22bc17182e705b2 0x5c470488985de 0x7bc0fa800d16cb) (w 0x4c5b24b678fae 0x290a5b2c7d7001a 0x41415f4b698496 0x13e45884b6b837a))) (q (q (w 0x6fc2d387d90d76 0x14438e822f0956 0xc3c5b588e10286 0x14b43ef856f0fa6) (w 0x25c4704b118fb6 0x1b4c5ad87cf013a 0x8bc118824900de 0x2c4418982af0452)) (q (w 0x2d9c17387e10582 0xb641718b65127a 0x1f4c3ed87e3115e 0x2c46444833505de) (w 0x2dae11482af0625 0x2c443ee824b16d2 0x2d9449e8b670f9a 0xb641718889066a)))))) (q (q (q (q (q (w 0x26d2588c2ef115e 0x295c274843306f6 0x26d619a88d710fa 0x169c3ee852b15fd) (w 0x13144da86b514ca 0x6fc2b784ab0fb2 0x1f7c3e9871d0362 0x3440a082bf0fb6)) (q (w 0x2c4407d827b0626 0x2d9c17387e10fae 0xb641718b65127a 0xcd417787e3115e) (w 0x13e44b649b59112 0x252c3ee896d8a5a 0x6fc2b787d915ff 0x1f5c11487db0fbe))) (q (q (w 0xc5410782150fc2 0x2d9c5b287e3136a 0xb9c1718889066a 0xb0449e88af05b2) (w 0x264470488985de 0x1f7c2b78afe936b 0xc543ec87d715ff 0x2d9410a820f0fc2)) (q (w 0x156c1f385409623 0xc1c1144b6d8aae 0x244417c81df16df 0xb8c58842f98522) (w 0xa4417782c105f2 0x83c10a8afe85f3 0x1f8417c81d916ca 0xbbc3ec87d70582)))) (q (q (q (w 0x263a17cc291062a 0x7241144aff8132 0x2d94104820f15fe 0xbe417382f51222) (w 0xbd644482ef0522 0xbe63ee8b5b0fa5 0x92c03789130da6 0x8a411782310492)) (q (w 0x2bfe4888b6516ce 0xf241bf85790c41 0xfcc4b3858f0782 0x1a2c4908885169e) (w 0x14b427c888d0d0e 0xf143e943c1881e 0x195c49083c987e2 0x1c742588579897a))) (q (q (w 0x244c369840f02da 0x2224116806f011a 0x1a2e17781df1222 0x3e4588c14502d5) (w 0xf142078a0296e3 0xbbc5a2891096e7 0x7d40d080ff02d6 0x1a2c57f87cd045e)) (q (w 0x2dd617789111112 0x2dd404980990341 0x1a2c57f89110f9a 0x27625bac2ef1112) (w 0x1f4c48984c50946 0x109c0f4816b0fbe 0x3e40a280d50626 0x2bfc144829316ea))))) (q (q (q (q (w 0xbbc3ec88890d16 0x40454b42f585ea 0x26d2345c2f51112 0x40415f49b58126) (w 0x2bfe20784bc93b3 0x5cc38e86d30962 0x23540b5890302da 0x15bc26285670d36)) (q (w 0x28ba5bac1010fbe 0x1f4c38e85690956 0x109c099813f0fbe 0x11c423a87d114c2) (w 0x25845a487de945f 0x2dd451785910d4a 0x4bc5304a2f937a 0x27641388a2e9693))) (q (q (w 0xbd417387e10d16 0xbbc3ec88890582 0x1a2e17789bc85eb 0x1f4c5858b730f9d) (w 0x5cc099871d0da6 0x264004816b02da 0x24440e4803101fe 0x7641778889137b)) (q (w 0x10cc57b49d985ea 0x128c4f34a2f8706 0x2c365868a6093cf 0x279c213846f1352) (w 0x1f642628a2f0fa2 0x279e1e283ed0362 0x1f7a586cb0d08dd 0x2764444810113ce)))) (q (q (q (w 0x279e177868b05ea 0x11d4447c88f0b21 0x29842558b758fa2 0xb040b6812f0e3a) (w 0x71a5bbc88905de 0x226a5bcc029013e 0x16ac28084150636 0x195c35a858f097a)) (q (w 0x235c241847d110a 0x4cc24c89e50c9a 0x109c2558b7902d6 0x5cc5bb871d0da6) (w 0xb044f387cf02da 0x4043b187d50f96 0xb645b281f91112 0x1a2c17a89d903b2))) (q (q (w 0xbbc3e982ef0fb2 0x1f8417389bc882b 0x222417a81d9082a 0x70c13642f585de) (w 0x24440e0826c882b 0x103c2bc4415882a 0x12c4037891308fb 0x4ac38e86d302d6)) (q (w 0xbd420a816d02e6 0x286a241c2ef1112 0x2dd2280c40f078a 0x14043e789031576) (w 0x12c43ef87d30ade 0x5cc097871d0da6 0x1f840b5806f02da 0x105424182e70202))))))))) (q (q (q (q (q (q (q (q (w 0xbd444482ef0582 0x244c54b89028907 0x100c1cb826c8af3 0x195c46b89e1077a) (w 0x1f3c2bc816b0266 0x257e4af826c8d17 0x101425e868b0fa5 0x1f3c2bc816b12be)) (q (w 0x2dcc3e945798962 0x1b4c2bc816b0266 0x1a2e0b6871d02e6 0x15e4345806f08f9) (w 0x4ac38e86d30962 0x2224177816d02e6 0xe6a17ac48305ea 0xbd43ed439b94ea))) (q (q (w 0xe0c3e842f585de 0x764114447d8fb2 0x10cc5af448383be 0x1a2e44e864e8af3) (w 0xbd617782f50fc5 0x257e03785011225 0x15bc5788abb12b1 0x1eb449d87a9014a)) (q (w 0x1eac008800b02d6 0x4bc0b983330e32 0x71c17a888902da 0x2a5c00582e305ce) (w 0x90c2078818937b 0x187446a8347097a 0x27662d586c10d7e 0x276425884a30e4d)))) (q (q (q (w 0x129428049d98ade 0x1cd440f886913c3 0xf0440d49e79082 0x1e1442e886510d6) (w 0xf064ec8801109a 0x21b441f824316b5 0x279c1e08867103a 0x1b942b7896c8783)) (q (w 0x1ba437586e70dc6 0x85458083c10dda 0xc4c18a832f0356 0x5cc0378225013e) (w 0xf0605c816b02da 0xf02426c40f1249 0x2a5c15789bd037e 0xbd444482ef0582))) (q (q (w 0x5aa1e0c2e705b2 0x24c430b496d8132 0x164c1bd838309ee 0x196c490888507e6) (w 0x103c23a84bf0cae 0x189c00d89411196 0x24c04688b50eda 0xb040b5806f0132)) (q (w 0xb9c17a83331112 0x1a7c2c949bd8782 0x256425f865b110a 0x24921ccc7ab0732) (w 0x1a7e3cd89590706 0xac1cc87a308da 0x10e21ccc06f0052 0x2c34236839d06de))))) (q (q (q (q (w 0x103c03787a30d3e 0x5cc36788b50f32 0x249625887ac8d3f 0x25642c984f714d9) (w 0x22141f98a2906f6 0x12f432b865b1242 0x103c1cc869f124a 0x5cc09787190d9e)) (q (w 0x1eac3cb82c102da 0x22d43cc806f05ce 0xbd419983c11112 0xe66444816b137a) (w 0x1f021e0c5010da1 0x222417784a512be 0x1b443dc82f50662 0x5ac0b681730e36))) (q (q (w 0xbd419883991112 0xbbe188812b8256 0xc457d85790f6d 0xbb43e3822f0f8a) (w 0x2640a387b30266 0x2b1444584a5025e 0x22243dc813f0e36 0xbbc17a83310256)) (q (w 0x77c0ec822685db 0xd1c18c87c88733 0x106c25e86630c3a 0x183c5b487c30486) (w 0x129417782ed0732 0x1ee438d81730da2 0x2b140a2813f0132 0x2224160888b0f66)))) (q (q (q (w 0xbb609582f50662 0xbbe207841b1031 0x1a7e25184a50e69 0xbb4445c1bd045d) (w 0x18945b98908924b 0x51400d862d0eda 0x2c644afc133028e 0x5140a3813f162e)) (q (w 0x4ac492822b0492 0x222409581651112 0x5cc4f684bc924b 0x26f624c88d70cae) (w 0x109c5a48acf0f35 0xbd419988890f3a 0x2564167879893b3 0x27644f289bd08e2))) (q (q (w 0x4fc3ae8719094a 0x24943ce8147028a 0x4ac09982f50666 0x2224176810105ce) (w 0x51c4458940859f 0x24960808b4901a2 0x40449280991281 0x15e2492c145028e)) (q (w 0x1ca441a884f094a 0x241c4dec00d10a6 0x51c09f89250ee2 0xb3c0d78787028a) (w 0x4ac09982f50666 0x40417182e705b2 0x26f2167c88905da 0x5143b88193027e)))))) (q (q (q (q (q (w 0x241e02b8133035e 0x2764252895913c9 0x4fc38c879d0266 0xb3c48381ef0666) (w 0xbb416c82e705c6 0xb6644482f50256 0x2bea171c225057d 0x64c15f8031025e)) (q (w 0x243c02b81450616 0xbb416782d90202 0x104a095c8890256 0x2bb2097c8ad0962) (w 0x6fc05242cf8472 0x277c5bc42d99666 0x1ccc24386ee85cf 0x20fc243870285db))) (q (q (w 0x22265b987a485eb 0x2aca483cb2f0a39 0xdec4264925947a 0x26f6235846f08e2) (w 0x127c2ec813d13c9 0xfc41e38935000e 0x195c1c3837f1242 0x176620784bf109a)) (q (w 0x27724ecc4871099 0x1e8c3d389ed8836 0x286e3d586f50d9e 0xf063e083c10f69) (w 0x722514c92107e1 0x8ac114809903b2 0x29b607786fc947b 0xfc2567c3c507dd)))) (q (q (q (w 0x24c00d4b01878a 0x2382586c099011a 0x1d8400d833102ee 0xa2414883129693) (w 0xe64115834d05ee 0x58c5a481f516bf 0x2c3409581110226 0x26a40188ab896eb)) (q (w 0xbca5bcc22f16ef 0xc445bc4b7b881a 0x2dd40b581471692 0xc2c1174b49961a) (w 0x25040de8b7d857e 0x2dd40b581471692 0xca400b4b49961a 0xc4c1a48291030e))) (q (q (w 0x9ec15f81d9044a 0x12ec49183f496eb 0xdec23884ab078a 0x11ac37686e50dba) (w 0x248e18980d308de 0xfd2072c0e508d5 0x1b8c31b84f506f6 0x1a0424b84c50c9e)) (q (w 0x12ac1e280e5084e 0x1bb436e86e90992 0x1b1c00c812b061a 0x14a25bfc6e503d2) (w 0x12941e284bb1542 0x248c1128b7e9543 0x1b4c0b883490d8e 0x1b645ba86d10662))))) (q (q (q (q (w 0x1bc04f808d0dc2 0x2d240a2810b02d6 0x4444b649238256 0x1cc44f0881a9693) (w 0x258c2924b7f907a 0x195c4f6867b1076 0x140425e8703107e 0x258e207812b0582)) (q (w 0x42c095830d01c9 0x2e060fa8b490326 0x219c38489ed10c5 0x15bc4364b8390b2) (w 0x2e1629285650a5a 0x1cac5c3c4ab0a01 0x2e142628837102a 0x12fc32b867b12c2))) (q (q (w 0x2dfc5c2c9e705de 0x11c424989551706 0x20724aac12b0582 0x14b44b188bd1102) (w 0xbb444184c50962 0x279c1778b8510fe 0xdec45f8b8316fe 0x78c277895508da)) (q (w 0x4ac16082fd034e 0x20d45c3872885db 0x61c17880171026 0x21fe053812b13ce) (w 0xbc443f8847002d 0x29c09582ed030e 0xcc43e042ed8216 0xbac0c3487f8fb6)))) (q (q (q (w 0xf02440c0a70256 0x1c6c3dc87c90962 0x121c2b7888e917b 0x140437f881d12ab) (w 0x258e09582c10946 0x234a51dca3b0c9d 0x12c420788d38ade 0x2394381883f1707)) (q (w 0x1bc09589630e4e 0x21925bfc06f16fe 0x1cb443387091706 0x22f44f38b7f102e) (w 0x86409582ed1102 0x7bc0f48923014e 0x894110809f00de 0x42c0b58225057e))) (q (q (w 0x132421b80d3084e 0x7d45a481931702 0x14b42ac87fe85db 0x19ec293852b1016) (w 0x103c25284bd0cae 0xd9c053834d0846 0x1f9c1e2872106d2 0x2502390c7ef1632)) (q (w 0xcc43d988818226 0x643fd872111c2 0x7a44918b4905da 0xcc456242ed83ea) (w 0x1c860a2894111c2 0xbb25bfc1bd057d 0xbc400642ed8622 0x103c25f4b8185d6))))))) (q (q (q (q (q (q (w 0x1f045b987b49707 0x24525c2c71b0f72 0x2456459816b0216 0x1f4c3f184a30a01) (w 0x2e2625187c8970f 0x2e1c19887b90782 0x1bc0538a971226 0x243c0c98a9710fe)) (q (w 0x245404f8167044a 0xbb409f81711692 0x2342176c1f51246 0x86404c89b50662) (w 0x24c4598b5e8783 0x2de4390487f828e 0xa24148831302c6 0x21fc1e0839905ee))) (q (q (w 0x222a468c12b05da 0x234408989410132 0x234609582ed10fe 0x250404c81bd044d) (w 0x19e439149158226 0xa244f949b5901e 0x8ac0b28b498626 0x23441a68349122a)) (q (w 0x234609582ed10fe 0x11ac23889bd1369 0x16dc07785ae922b 0x90418d82ad136b) (w 0x130448e860b0796 0xbbc40c86631406 0x129445c81f90976 0x1c8c40b8a8d002e)))) (q (q (q (w 0x1dac40988110dfe 0xb0448a8357137a 0x279c13880b90032 0x5ac037809f117a) (w 0x6c449180a702e2 0x11bc275846b08e2 0xbf4114810b01a6 0xa241a68a3d15be)) (q (w 0xd24189827b0256 0x245646882ed028a 0x90418d89b50df9 0x198c260891d0baa) (w 0x7e425d82ef1032 0x129409c83d51172 0x1c8c40b8a8d002e 0x204c3f288110dfe))) (q (q (w 0x2e400c82c10ed6 0x1bc04f88bd13ce 0x248c053817102d6 0x11bc275846b08e2) (w 0xbf4114810b01a6 0xa241a68a3d15be 0xd24189827b0256 0x245446882ed028a)) (q (w 0x248c0b5806f137a 0x42c0a2831301a6 0x1f9646882ed0692 0x34c3f289bd11c9) (w 0x248c10c83490626 0x5140b5806f05da 0x1ee23f2c8d10216 0x20d43e98b750662))))) (q (q (q (q (w 0x26f448948e58256 0xb6454b491580de 0x248c05389150016 0x5ac04f82ed10fe) (w 0x1f94468810b028a 0x11c42ec487f8256 0x210c197859d0296 0x135c3bb87f11026)) (q (w 0x2dd40df81ab0996 0x120c17b8301152e 0x10dc18982910b06 0x239443f842701a6) (w 0x5ac037809f0fca 0x234405c81450216 0x4ac49180a705da 0x166c55542ed82b2))) (q (q (w 0x10dc1bc44cb9576 0x6ac10a83eb01ca 0x2bc059832f0966 0x132c05283d302de) (w 0x71c0b583130a26 0x13240058011028a 0xcbe0ec8301121e 0x17665b283330f0d)) (q (w 0xa40c88081030d 0x243c184832902d6 0x1f965bb89408eef 0x1ddc18987f1828e) (w 0x44c095832f0bb2 0xbb448882af03b2 0x51c0a287e4865f 0x44c19782910626)))) (q (q (q (w 0xcbe1768911055e 0x44c04080871281 0x44c18282be8bb3 0x22ca3bbc2ed1222) (w 0x44c19782bf061e 0x61a3f2c2ed1222 0x25040a3804902ae 0x112c223846d0056)) (q (w 0x10e42ec8113088a 0x78c2cd8300888f 0x25459984c909de 0x11ac237802b1282) (w 0xa243bb87e5088e 0x243c19782bf152e 0xbb448881130256 0x14c0158940865f))) (q (q (w 0x25044d482be888f 0x111c45981470616 0xb62223c11308de 0x5ac0ec82e702de) (w 0x51413d8a9701ca 0x44c223800b0022 0x2cc25983ea85b3 0x132c05283d302de)) (q (w 0xc0428983790416 0x7dc0d481ab041a 0x1acc0b581d90992 0x51413d8a97086e) (w 0x44c487800b0022 0xbb4488832f05b2 0xc3415f420b8256 0x14c4a0802905b3)))))) (q (q (q (q (q (w 0x2444197811302d6 0xcbc188820b05da 0x183c19b8a348417 0xb9e17882eb05c2) (w 0x27ca197c07b1179 0xb3a069c31301a6 0x1f243e182cf8a5a 0x15419b86d10f82)) (q (w 0x166c54688b907a7 0xb9c0d582e108e2 0x82c0bb834d05da 0x1a41bc444786be) (w 0x2ac41fc83fb122e 0x29459285830966 0x10dc236816b0992 0x1a61af800b0216))) (q (q (w 0x11b41fdc02b02d5 0x7cc03481930222 0xd7c0d580d3041a 0x1b4419787b480d3) (w 0x222438c432f866e 0x132e367879d0f32 0x132c19b8b850da1 0x11b40cf83950997)) (q (w 0x4cc0b18147028a 0xbac170844700d2 0xd240bb82ed05ce 0xfea034c35f0416) (w 0x131455043fb8222 0x187c31689570fce 0x155c58e81930c4a 0x7a410681f30c2e)))) (q (q (q (w 0x166c4f981c509e6 0x42c088816708e2 0xd34178846f08ce 0xb9c0bb834900d2) (w 0xbb410582e105d6 0x39608580e4888f 0x1ace0f9830d0326 0x122c2cd89db07a5)) (q (w 0x27cc085846b08e2 0x111c1ad83fb0d66 0x6ac17582e10256 0x5dc1a682ed05ce) (w 0xf4e034820b0692 0x243c0cf89b70995 0x4cc0b18147028a 0xb840bb806907a6))) (q (q (w 0x5c4176820b05ce 0x10e459b40698416 0xf4e1b6837305cf 0x203c40b89631035) (w 0x2a7a1fdc9e7137a 0x1bac25185930ade 0xfec37686dd0dd2 0x13dc23584710582)) (q (w 0x13240378b3309de 0x273c1fa43fb921e 0x1c244ec8866888f 0x122e22383c50dca) (w 0x205c40d8963103d 0x4ac34f848b0db2 0x1b744ec883e8917 0xdec245880f0e06))))) (q (q (q (q (w 0x109c21c844508da 0x85c1e9853d07f6 0x1bc0248095055e 0x51c0f988b30626) (w 0x4ac17f81131282 0x5dc1a6817100d2 0x1ee21fdc20b0692 0x4a245c79d066e)) (q (w 0x20d424582dd05ae 0x132e10582ed0eea 0xb9e1b8837705cd 0xb7416b89410026) (w 0xa2406946b38226 0x22fc3e140d38626 0x1efc20189ed08ae 0xcbc36886f70f8e))) (q (q (w 0x12cc09582c1066e 0x22e42a0846488af 0x764277845700aa 0xbf42c281a703c6) (w 0x1ea206fc12b01be 0x1eb43d580550e72 0x119609582c10dea 0xa4c592851d08ad)) (q (w 0x37c0d281ad052a 0x1324232832f10f6 0xbb4029805b02d6 0x1a43598177069a) (w 0xfec265869f0256 0x51c00a820b02e2 0xd2435981471692 0x4ac105806907f6)))) (q (q (q (w 0x1d7419b876081bf 0x16442b787c488af 0x132e25d865b110a 0xfec35980df08ad) (w 0xbb4095820b00d2 0x12c424384ca81bf 0x1bdc38d87c70f92 0xfee09582c1066e)) (q (w 0x1c643d684b108c9 0x10dc1c684928997 0x9ec4e480e51576 0x132a072c10b028a) (w 0x5ac05280e507f6 0x37c00881450216 0x5c403482ed0256 0x37e1058177069a))) (q (q (w 0x39625884870831 0x1bd438c87ad0f56 0x1a4176812b0582 0x2102176c20b02e2) (w 0xe3634f87270962 0x258a1fdc9971035 0x21d4438841980f6 0x132e41f88670dd6)) (q (w 0x279c2c2c56f10c9 0x1a7e1c6807b0a02 0x1ace376856f0dd1 0x1a7c4f3856f1079) (w 0x1b1234fc6b300f6 0x1c2438687110832 0x1a7c44784870e06 0xe3409582c10996)))))))) (q (q (q (q (q (q (q (w 0x20744aa881e8833 0xe3420c86ff1036 0xbb40bb812b0582 0x2c14034820b02e2) (w 0x1a606f81110016 0xc4a06fc88108ad 0xa240d4820b83ee 0x106623d86c285db)) (q (w 0x115e3e183370f4d 0x132e3db83370f35 0x18a42bf85310b4d 0xd42f285bd0d3a) (w 0x49406c80db006e 0x19642ea88f70246 0x11dc25884bb0cc6 0x1c6c36887c10f92))) (q (q (w 0x1ec43dd875f0dee 0x27ca34fc12b0582 0x2b2a361c3130196 0x1ce623b86418c82) (w 0x1a7a3bbc6f50f52 0x1ddc19b86f70e72 0x7dc0fc82ff0b12 0xbb4245838d0d86)) (q (w 0x2ce40b8817702c6 0x132c488812b01ce 0x181c4ca42ed80d2 0x3c458f85b90f7e) (w 0x5ac22e83f90136 0x4dc31e89610c56 0x19e432b81330272 0x11dc19784330976)))) (q (q (q (w 0x1c6c3e087c50992 0x1ec43af86f70f22 0xe3424581770f66 0x1dda197c91102e2) (w 0xcbc19b86f501e6 0x24440b8848b071a 0x122e26287be865f 0x4ac26582ed065d)) (q (w 0xe8c2a642ed80d2 0x1744490869107e6 0x104401b80ad0b9e 0x1b3c19b86d0865f) (w 0x174613c83128b9f 0x213234fc3070905 0xce430a46c38706 0xce430747398ec2))) (q (q (w 0xcc430747779202 0xcc438e47e596ca 0xcc43e9487f8e36 0xcc43e448898f72) (w 0xcc436948b98fc6 0xce43a948bd8da2 0x25dc44748bf8f86 0x23463ab8755090e)) (q (w 0x64c48081b50d45 0x1a8e3a181ef03ea 0x8a404480830321 0x1a8e3a186a30456) (w 0x93c0da8089044d 0x239626484ee8e87 0x8b248ac9a10ea1 0x240248bc027005a))))) (q (q (q (q (w 0x284a491c2510496 0x258e2cf85a10772 0x113c1b78a130b45 0xe9a4cac9630b06) (w 0x80c0e8828507b6 0x15242d485a70a8e 0xe9e272874e83a3 0x18521edc21f0571)) (q (w 0x1d62045c0850116 0x27f24cbc315133a 0xfba4d4c6bf11aa 0xa821f7c45b0bfe) (w 0x158a05fc281017e 0xa0613a82891236 0x126a150c3c50e91 0x14b43a845ff878a))) (q (q (w 0x26de57a84e2936b 0x13ba4dec4a30e91 0x180c2db49cf8a2a 0xdc01a889a8c07) (w 0x279e04883fe93b7 0x11c423a85a30ead 0x284e4de85aa93db 0x23540bd838d0979)) (q (w 0xc5420d8a130d7e 0x2322509c7590ada 0x156438984050962 0x240410a820f065a) (w 0xc5450987530a32 0x23263ac82970ada 0x284e12c81e11201 0x232451ac17f0d91)))) (q (q (q (w 0xae411485629193 0x2a860ee8305060e 0x2bd62cb82971202 0xdbc2248a230a35) (w 0x1d4c4fe87450b06 0x2bd40d182150ab2 0x12ec20284770e8e 0x16ac35f88d5097a)) (q (w 0x284c0be87130962 0x1d6414b856d062a 0x232646486f10b2a 0xae2511c2e11549) (w 0x10cc4934af585c2 0x1f1c23d86f6960b 0x1bcc23d8626964b 0x11d423b870e966f))) (q (q (w 0x2d7e24387009693 0x2c0e1db8b030a35 0x2dd65a48b5f105d 0x20325bcc3c510d1) (w 0xae25c2c6ff08ee 0x25044654b87851e 0x2e2e068846a9283 0x16a25c6c10d0c29)) (q (w 0x6f408c46938d26 0x2e4633784e4971f 0x27dc2724b938d32 0x2e5623b870893ef) (w 0x1b225cbc4770e19 0x232625e841b1192 0x29fa5ccc0530451 0x5ec36487130836)))))) (q (q (q (q (q (w 0x41c3a34a7f82fe 0x2c6e04b8b1a9737 0x24025cccb990459 0x24025cec26104b6) (w 0x13925cfc2f105d6 0x39c0d88acb125a 0x13dc2cd82bb0572 0x2e86457894308e2)) (q (w 0x10cc5658ac10ad5 0x7840ee822c9583 0x2e960858b169747 0x22cc0a381451281) (w 0x2c0c2004ba78226 0xdb420f4ba9967e 0xdb41e8887a883f 0x2eb628c8b6c9757))) (q (q (w 0x2ebe23383b10b45 0xb5c5ac81ef16d5 0x25425b5c34f05ba 0x24c4a249518212) (w 0x2ec60a3816a928b 0x5ac09f817712bd 0x2c445d881911632 0x2ec61c189d49623)) (q (w 0xf14262868b0939 0x10cc1c187fb0d17 0x6fc40186171767 0xcc458c87e7158a) (w 0x9b439081911196 0x4cc0a38909028a 0x12442ce47218362 0xdc426d837709ae)))) (q (q (q (w 0x2c44390816a976b 0x13a449684609623 0x247a5dbc4c50866 0x2584565856508f6) (w 0x15bc55986b50c7a 0x2c643b6491f8866 0xcc43e84bb98322 0x183a5dec7b71777)) (q (w 0x1d82307c26104b6 0x13225dfc0f901fe 0xd7c06644c986c2 0x244e48988ae819b) (w 0x2d7a45dc1131175 0x23c0454b5f88ea 0x2efe0808bbe8117 0x2442355c0170d55))) (q (q (w 0x4545bf43c18782 0x29f61da8a7c9783 0x2cea547c371151d 0x63c2664b3b9166) (w 0x2ebe2468bae899b 0x2c6a269c4d30c5d 0x62c2fa462f8012 0x258e4a789628beb)) (q (w 0x292258dc1a31759 0x3c25644d189a2 0x1ac626786b0895b 0x22ba355c1af0d55) (w 0x123455843c18782 0xa061458280891b 0x2d82524c09f1615 0x5d453f4ab18486))))) (q (q (q (q (w 0x2c2e4c88ba894ff 0xe0c207807b07e5 0x63402186b896c3 0x125c05e80f10506) (w 0x2b2c2b585650932 0x2a92021c4c50866 0x9c52f40bd85fe 0x297e21986788d73)) (q (w 0x26125d4c3931529 0x2acc3e34bad80de 0x2f1617f834e9787 0x2f1e01884eb15b9) (w 0x2f260bb841b0da1 0x135c10a8b590f0d 0x1bb25e5c55b0ab2 0xd3a5e6c81f081e))) (q (q (w 0xb5c5ac4bcf85ae 0xdb42a04bd185ba 0x2f56251857897a7 0xaea5ebc4f716d9) (w 0x2f445ac834f0516 0x263c541894a97b3 0x253411581ab041a 0x155a5edc22d037e)) (q (w 0x21825eec4d709b2 0x15625efc81f0706 0xe742364be18166 0x6fc0d9894a97c7) (w 0x2f9e01382bc97cb 0x26725e9cbd30a39 0x6fc4b14be991ee 0x29245d5892e97d7)))) (q (q (q (w 0x2fbe5f582bc97db 0x147e2778a750a3d 0x1baa53acafd0571 0x26431146c38d86) (w 0x25ae4b5845e95fb 0x2ec2297c52f0b6d 0x13e443a4bf1881a 0x15bc5784bf390c2)) (q (w 0x2fde255874897eb 0x2a609380a902a5 0x2b25fcc0710b71 0x14342cf4bfb80ea) (w 0x2cf40de819097fb 0x2a762528a9c97ff 0x3006084810f162d 0x300e04e80970c29))) (q (q (w 0xae2602cb090571 0xa3c15d427784ee 0x13e44384c078b3e 0x5c58b4c0990ba) (w 0x6bc5a980131817 0x185a606c247049a 0x91c5a98013002e 0x43c15b4b53849a)) (q (w 0xb5c5a94c0f837a 0x189a608c8430fb2 0x214c0068013002e 0x91c16b82e11827) (w 0xe6c27a4c1583be 0x24640848a788737 0x2c6404f8bff1802 0x305e2968aec94f3))))))) (q (q (q (q (q (q (w 0x3c46588bb121d 0x30661e2849c921f 0x306e416856f1061 0x14a260ec95b0921) (w 0x1a415d4c1f878a 0x1c4c25588d09843 0x18543ac87490282 0x2dac114802900a2)) (q (w 0xb8437881ef17b6 0xb040958bd10692 0x246a5edc25517ba 0x2db2611c25516de) (w 0x2d646118c2583ba 0x2f7448d8aa50642 0x14043644c2384aa 0x251c613c0830e8a))) (q (q (w 0x2c4c1144c2980de 0x223a589c1ef05fe 0x128c4684c2b890e 0x28a616c7590e92) (w 0x2cc2768c2907f2 0x156c17881c90456 0x2e7c0f78b130452 0x13243a484a3185a)) (q (w 0x1d4409586f10582 0x27ca617c75904aa 0x2c0d481ef16d2 0x2e7c6164c31801e) (w 0x1bc41608c2f1862 0x522617c3490256 0x2f6c6174c338192 0x30be612822897b7)))) (q (q (q (w 0x2f6c6114c35860e 0xc8461a801697b7 0x9545ee8b6b0646 0x30d45724c238192) (w 0x95461ac91b154a 0x1ee409a82f2986f 0x60421087b50f82 0xbce20283390e36)) (q (w 0x954179812b1869 0xbce5ed83391846 0x1f2428c88ef1509 0x3f448d831515ca) (w 0x162c54240fd8256 0xc5457287c90a32 0x25543e3458b9236 0xbac3e4838d186b))) (q (q (w 0x78c58987770f8a 0x3f437b858b0582 0xbcc2ad85590a56 0x245c5ed83390e36) (w 0x30d207ecc2304aa 0x78c251877705d6 0x7bc5b687c90f72 0xc4c37b82c10f8a)) (q (w 0x3f4192817b1236 0x2f6c19c82551846 0x8a207ec0cb0192 0x2f4415982f383de) (w 0x246a589c25517ba 0xea611cb130646 0xc0c15c403b8776 0xc845ac81b30452))))) (q (q (q (q (w 0x2f74589891b1846 0x30bc57243bb84aa 0x7d4095891b154a 0x3f41dd8761022e) (w 0x2f6c19c8255122e 0x45e0ee8b6e81fb 0x12c42d6852b0aae 0x2b943e4817b0e36)) (q (w 0xce4095891b062a 0x156a1ddc25517b6 0x235425e8405022e 0x1c6c25883bb0d7e) (w 0x246c57287c902f6 0x9545ed83390256 0x2c4e12a8b6e8777 0x2c4c611c9651235))) (q (q (w 0x6d612a81a3036a 0x1eda448c40f1121 0x2c4e0058b25164e 0x2c963e083c50f71) (w 0x149c575852b16ad 0x1a94490867b164a 0x2db427b8b130b26 0x22401587c10da2)) (q (w 0x3f4114822d03d2 0x30c45c087c70582 0x246c1dd825517ba 0x2f6c19c81b515ca) (w 0x2f745e9894a95d7 0x70412a8b6d04aa 0x2f746188b8115d6 0x6d4572891b04aa)))) (q (q (q (w 0x1472575cbdb0672 0x8b40e08b6d071e 0x2e0457587b5013a 0x6d4572891b1862) (w 0x2f6c19c825517ba 0xe3e2108180836b 0x15bc3dc84a3153d 0x13dc24387c90b26)) (q (w 0xb043e387c516da 0x2b9400b891b05d6 0xeec37b825517ba 0x1ce40f78bdb0672) (w 0x308a54fc1b503ea 0x2bae0f78255064a 0xe3c2ad81e3186d 0xeec12a8a9f15d6))) (q (q (w 0x1dea54fcbdb0672 0x1f243dc856f0d52 0xbac3e387c50672 0xce416081e3002e) (w 0x2f845d146a989ee 0x246c2c58ae50a56 0x9545ee81810d52 0x6d439c83bb0dee)) (q (w 0x2f6c19c871b0f6a 0x1f0412a8b6d0b17 0xce454f81f503de 0x2f5c44846a997b6) (w 0x5c16082eb0f8e 0x5f4575891b0da2 0x2a7c3da86a9064a 0x2f740fa81ef0e72)))))) (q (q (q (w 0xce41dd86f704aa 0xc4a354c1b517b6 0x4402889f30502 0x3b423b8a0493e7) (w 0x1ee43db84a30866 0x34c4ef87c50f92 0x27cc39c80a30282 0x5f448d84830392)) (q (w 0xeec37b80fd064a 0x8a40da8bdb0672 0x602069c2550456 0xc8c61249df8122) (w 0x2f6c19c89f315ca 0x954354822b0452 0x2b7428680bc93e7 0x28c059855b0b16))) (q (w 0x8ac06989df13e6 0x9543e086a90452 0x6d41dd8bdb0672 0x8641908bca817b) (w 0xdb438b40d384aa 0x34c541851d0b0e 0x6d60df81b304aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(17,127242025229758921382625287),(29,1049431082355728518),(33,276898478962457506218146157910980581873304172648218649),(35,124824321182498850242396171),(42,131954348769326),(47,16616688715103144019930474951534026758),(52,14429921439),(59,927828394320977935),(62,12322888959833724805134),(69,932325396946477086),(80,6420237140058287759494),(84,386607293668238145668766643469147292467217),(94,1085473625283616926),(95,168229104672791),(99,116560246309013),(102,116009685147786),(105,8892267498366054031528),(111,7932883665451243094150),(114,52592885384221140812275737),(126,1085473624813715607),(139,1049442628838744233),(149,1515673),(151,20771641890461717246030027230554595345),(196,80273610948643),(198,1378131176279400466),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(205,14905419600110310195234),(206,873791246241448070),(207,873793445264703622),(208,873797843311214726),(215,107214464712872),(218,596757526539323730551998111911),(226,819750800968704134),(227,1035923583082487942),(228,1035927981128999046),(231,7302553858654636807934968194465862),(232,34714767393885933500583382057903757640672481845282),(245,1342097980676988938),(246,1342130966160048171),(248,792729753295634571),(251,95669055742090),(261,6936777508117518958730),(282,1080959577744744497),(283,864786795631353905),(307,7084346957107501006992),(309,1080969475564880016),(310,864778550032515136),(313,247614002861602096447494873094),(315,828762948898177171),(318,100067639189650),(320,1085473625216540830),(326,16645005524),(336,711627570298839070),(354,1116976274834137143),(355,8892357580805304344770),(359,4612194984015058821137),(364,100616790917270),(369,6752310067930112114831),(371,9150616503082307207314),(374,846778446986461343),(375,131955220422673),(377,96768768712870),(378,136349643128921),(380,4868253711634366309781395281682446),(381,1116998273120780440),(383,1116994424628682904),(407,34155069318466083049578510),(414,1751935443043467294),(434,108208048433037489554079782),(453,194620672491619),(454,1278045),(455,8892272009660182266008),(456,127008090284233),(460,833262149740863630),(461,8523413693231168536710),(462,1035941177416278150),(463,69521241478653850850771138),(466,9150404751430072582169),(467,108207347069409139836108830),(480,105565331275919),(484,100952389969474986451664910),(487,13826097355),(488,13691871370),(489,9150553447189965881490),(491,1630361895557636173),(493,6789226075725338370219),(494,563013731270459452),(496,9150404803113427607606),(498,74962293182703809416749256),(503,26599578134329822517215302),(509,113257818792014),(521,480499473734255572127530993747382554083357),(522,8523260545002160480320),(524,37783396492986990186651673),(527,132505044328590),(536,114857140314817161924935740),(540,14228807826),(541,14363025554),(547,27808651527896491276943374),(555,131953610571888),(562,74960522092582160483188782),(574,8486466149785069477952),(577,101716571013289),(581,8486321992267675230262),(582,136903627759817),(598,8412683685340961161351),(599,963865983741968409),(601,1810588),(602,3023201),(603,184174372388944),(608,37783101309053563637989424),(609,127006881423459),(611,62568368273167267495198750),(612,227),(613,117659959410774),(614,29922832695026112912244742),(616,2535581007851665260734022372622370),(617,297140974714950986839901093940),(624,103916198355110),(640,3948017612972642934798),(644,13282196222757367775272),(645,13282196226605859799080),(647,132506655072457),(649,1121523315976626377),(653,1080992019110232232),(655,9150666051479267508390),(656,69293514628534381390676508779802746962),(663,960675626661731354803788120098),(670,16108069068),(671,16108069036),(672,15906472108),(689,12215238814),(700,4464630030378501595162),(703,13724918087124272185396),(705,16443408564),(706,68727597867114),(722,932341891634380945),(727,14351864145614343323654),(728,8486466158039661658246),(729,14499438098204019736582),(730,14647012050793696149510),(731,14315123789751604543522),(732,14942159955973048975366),(733,15089733908562725388294),(734,15089887040847405711394),(735,309521584070549424159477661725),(736,3481969),(737,28790456400),(738,3547439),(739,37782916774058281973399612),(740,11252964273515818975266),(741,14647165183078376472610),(743,100067236249616),(744,846776247157735571),(745,3547409),(746,3547417),(748,7932924197847889485967),(749,3547421),(750,3394561214576922378254),(753,3547423),(754,14794739135668052885538),(755,1783460640435060766),(756,1801475038944542750),(757,128452353245149422426865676),(758,3187043),(759,64685206127272410331078795),(760,247603725590029681966163705866),(762,19948973322278186973741062),(763,3350827),(767,12765628834750780792858),(768,972895730972352647),(769,11326751249810657181730),(770,1801469541252227090),(772,11326751267404990971970),(773,3547447),(775,8892199938323725557814),(776,14647165200672710262850),(777,14942313105852063088706),(778,711649014735487006),(779,1035908187906162790),(782,3547457),(783,80273610948722),(784,2028448957264014187361744988487686),(785,1080944184179867760),(786,702641815480746012),(787,1116972981198831736),(788,15052993570294320398402),(789,1022601344229814078840305811543),(790,80273610948714),(791,7933036814229268979851),(792,3023183),(795,3481935),(796,3514703),(798,3383639),(800,4243165518152600313878),(802,3514711),(804,4169378540207890579470),(805,3416411),(808,3514715),(810,100949254004974105169363023),(815,13651153631026661310546),(816,118209178165313),(818,1562793056464879630),(819,100067437764751),(820,3023207),(822,3449191),(823,3481959),(828,409875950105501722),(829,3383659),(830,3416427),(832,32342381650910976496189482),(834,132506722107595),(837,2332742054721546701969483549163546),(838,508966138500808783),(839,74962293182703809416757448),(841,1670904189016703036),(842,1616856045618741298),(843,3449203),(847,103916265398441),(849,54408155924789064631459870),(853,1026919683100868776),(854,74959230455665290903863326),(856,2454431560583041301546289728946210),(857,79172958330896),(859,25569230936),(860,118211594018951),(865,614061785242737239836517326862),(870,284757342233196325944452268046),(875,284757342233196325944452268058),(889,684627416971264024),(894,3122240455364105195389349438561857214248787978),(907,114363102494918),(912,58034896454116558077345926),(924,819742003399049350),(929,788223404620783751),(942,783706608773414958),(944,819735405792378934),(946,874060931337305936670510252112),(947,14056981996249688064074),(948,309519165923766794971609792538),(950,927821796849270862),(952,963869287847886934),(954,80273610948698),(955,819754099772031134),(957,104576695564619044209549341),(959,95669055742095),(961,616559428347343398083389521968),(963,810743601982406702),(965,972895731106373785),(967,98967590600828),(1010,864791196094267560),(1016,64986515064805855184732306),(1017,828762948696940713),(1027,64986920911189875035816070),(1062,396360202615660558),(1083,8412683685342639022215),(1084,113813010628689),(1085,113813011112078),(1086,3383655),(1087,105565331357724),(1088,7932924197847889428614),(1089,1117024659184681049),(1090,3449209),(1091,309521583996834513706558095408),(1092,12886392922),(1093,824254950485901447),(1094,1657386792527921231),(1095,544999332760977464),(1096,4464580483633425621009),(1097,544999332492476472),(1098,13872496542763753201752),(1099,36574286196931022469922886),(1100,1080990364070625361),(1101,2028448957264014187371642338213922),(1102,1914086473058533414),(1103,74962256293719262832951494),(1104,9187564044322335940742),(1105,68916778559838786648817806),(1106,13577348635934461394961),(1107,828762948495417479),(1108,131951865233501),(1109,114363101986887),(1110,193521630511121),(1111,12886392990),(1112,1585384727249887312),(1113,968374535870169230),(1114,932332543839166510),(1115,936862535705477259),(1116,12886392956),(1117,824246153117778006),(1118,105565331259408),(1119,131953610440816),(1120,1121528814205984944),(1121,1044962122311065775),(1122,103914385932352),(1123,3121505),(1124,58491082741188653973826440018365480990),(1125,963850593868234838),(1126,6715330993791345016878),(1127,5866722219609308495918),(1128,9150296679882355359769),(1129,37783396492987539472703513),(1130,3514721),(1131,3383643),(1132,2892123),(1133,86322065752154),(1134,1715922041670615066),(1135,80273610948732),(1136,864771402066083904),(1137,1589832798117167152),(1138,127558852559014),(1139,5866722219609308217422),(1140,3449175),(1141,3088727),(1142,1040432131183337622),(1143,1117010367546597430),(1144,2892119),(1145,1589819052812451862),(1146,3394597274163891191830),(1147,3416445),(1148,869293696008290350),(1149,932341891634380959),(1150,14315123807345938333762),(1151,788223404419539083),(1152,810742502202261534),(1153,7084265876919165763648),(1154,716150965162065966),(1155,9150634525731381903510),(1156,87421577379930),(1157,788217356300238987),(1158,96217938968715),(1159,7195054434899507363926),(1160,12886393006),(1161,105565331251278),(1162,111227005138685257488662558),(1163,96768768532615),(1164,932341340804694166),(1165,1085473625686343855),(1166,37783101309053563637825553),(1167,313085035434784116494421007724866032861206),(1168,3383631),(1169,8892141388779454971934),(1170,309521584070553915114385768496),(1171,27808651550416138681237526),(1172,34760011924706101771681818),(1173,86867257745438),(1174,2941271),(1175,1035945575462789254),(1176,1044962120432017583),(1177,1040432130981970062),(1178,2028466290842674116885172300431366),(1179,126450683011155),(1180,105558955417664),(1181,783712101432008750),(1182,12886327454),(1183,15503745190),(1184,6752183951195412414550),(1185,86868331618334),(1186,96768768598155),(1187,113811266068619),(1188,1085495067303862445),(1189,74962293209726508034556072),(1190,869295345141883022),(1191,16711983288),(1192,101167351980179),(1193,101167351931027),(1194,4612231017210392805401),(1195,8855414550312466382990),(1196,1117010367009726510),(1197,131955691233424),(1198,309521584070648513799190675530),(1199,7600774716481397194886),(1200,3383667),(1201,9187577558973266985127),(1202,1085469226834428073),(1203,12322888955985366491143),(1204,3039601),(1205,36573843362474464784089110),(1206,788217356300238983),(1207,136905573728361),(1208,85837127803408787347546131),(1209,13872496542212319518776),(1210,1693419988129873945),(1211,1116979576859156510),(1212,3416435),(1213,36574286205935472274456632),(1214,74960005462111319493115934),(1215,34760417784597621097512998),(1216,3121521),(1217,1693419988129865753),(1218,87421510336535),(1219,1711436585663037469),(1220,1589837195895308344),(1221,36574175471424535953604625),(1222,3481963),(1223,103915594293390),(1224,96218677321870),(1225,869298094457880745),(1226,75264487744119317680521383),(1227,114854926444280504520507422),(1228,977398780709625990),(1229,1693481565412073560),(1230,14020088508102268911676),(1231,9150449786876590481433),(1232,13577366650333239574576),(1233,69519986937908557633470598),(1234,1040449725315760270),(1235,114363102093451),(1236,209464549146703),(1237,13208386729563971436582),(1238,936862535503962271),(1239,932356184748441735),(1240,70125667395848190443806784),(1241,828762948696793241),(1242,711637468185468958),(1243,35063091988392191936053318),(1244,9150449853405299318936),(1245,1121523865866666196),(1246,86869807964190),(1247,8855301915235832389696),(1248,13872496542762007986201),(1249,1121515066820534441),(1250,932356186829086879),(1251,1035929630799093894),(1252,8486326530506415587462),(1253,391857152744415257),(1254,84629271881429188815798289),(1255,1121523315976249510),(1256,13356005721448725102666),(1257,1121528813870252208),(1258,396364601333694486),(1259,104576031414278396255133725),(1260,4464467888692858593294),(1261,16617053857904990317674203731435069449),(1262,4464621029225822355481),(1264,3948013102772590354446),(1265,414381199403401290),(1266,414381199403401242),(1267,936862535503962257),(1268,396360752975921222),(1269,193522167414809),(1270,8560117999400060117022),(1271,1035925232752582790),(1272,95663753486382),(1274,9187577559523492823249),(1275,1715928639545819174),(1276,113813011087441),(1277,8486331036855090659496),(1278,193521630543951),(1279,118211593576519),(1280,193521630543889),(1281,409871551522119706),(1282,414379550068850710),(1283,1044962122311065769),(1284,1121523315976364201),(1285,1661896989761962076),(1286,37783212016548400826384464),(1287,70126220951341723301773506),(1288,1121530463808970968),(1289,70427050246509851623694366),(1290,74961333870937287085834423),(1291,544999333566283856),(1292,22482223184),(1293,614090803521011477914552041518),(1294,414374601393692689),(1295,106115221553213),(1296,27808651554922487624187926),(1297,1121502422369697965),(1298,1121528814205984976),(1299,1612380482799722594),(1300,1860030631871332366),(1301,1121530462130938039),(1302,299616249518986732073845473305),(1303,287236849531992826346637746214),(1304,309519165923766794971811274812),(1305,2170475350252355925755882562535503),(1306,869281599769002000),(1307,1085463728873414798),(1308,1085463729074946190),(1309,1562792506373488654),(1310,69520060742900351029821599),(1311,6752292044734167334958),(1312,1540278906819895321),(1313,7158129430352400441490),(1314,1544798451580813394),(1315,783692863468625966),(1316,932353986262196362),(1317,1666430276203339874),(1318,13577366650333239771216),(1319,616566985868164851538708725954),(1320,7932919694248597602358),(1321,13208337187768711700559),(1322,1121523865061171383),(1323,12765709898993713274909),(1324,3039579),(1325,95668116103321),(1326,118211594076231),(1327,4243161012903637917722),(1328,972895731106177177),(1329,932356186829086859),(1330,114852565094406983399596124),(1331,118761684885575),(1332,118761685942470),(1333,1085494518957662409),(1334,25577393810342749760629556947743772732714110763015),(1335,70126220951343373106135234),(1336,28790456408),(1337,127558852821063),(1338,58639691477378641496760458),(1339,193522435817501),(1340,7637780809464249835658),(1341,103367400792108542938767439),(1342,14430118089),(1343,12987377106740635901982),(1344,1040450275608092807),(1345,1121502422705299632),(1346,563009332955283485),(1347,8560329705972183711912),(1348,136905573728345),(1349,75264524651118265860980930),(1350,9187505488733838868674),(1351,136905372664009),(1352,1121515068699639988),(1353,1121521666038046921),(1354,8486322025257252274310),(1355,100616455241875),(1356,16443408573),(1357,75264487744119319828267208),(1358,409875949568630810),(1360,8597034019845106376862),(1361,13577366650333239771215),(1362,106115221553325),(1363,936862535235526815),(1364,1080992019110232241),(1365,1044962122311327951),(1366,1121515068766748853),(1367,508966137695436848),(1368,309519165923762277076787503121),(1369,14020088512500852293692),(1370,932356736584630410),(1371,75264524628591471295561922),(1372,968389931650171026),(1373,1040450275608486035),(1374,74962256293719262833090758),(1375,396360202884530193),(1376,34760233285634986286137366),(1377,84628054112583101765001223),(1378,819742553758810166),(1379,1589832797848731696),(1380,508963938403483665),(1381,12618090910408166268950),(1382,12618090910408166268998),(1383,12322906976431257542726),(1384,9150368735829206351897),(1385,101167352037427),(1386,264950301641537240492568870991),(1387,2974031),(1388,1121528813870399686),(1389,1121523865061171369),(1390,1049465169229701254),(1391,1040428282691272873),(1392,106115490054193),(1393,106115220611121),(1394,869298644146520118),(1395,16443449524),(1396,1121523865128206516),(1398,508966137426739217),(1399,1121523863249158325),(1400,563013731001794589),(1401,968388282986668167),(1402,1121502422369714342),(1403,35063091983885842455773222),(1404,134702389682322),(1405,7969961822627082592394),(1406,72542006253456163523870832),(1407,193520221151249),(1408,12322906976431257542670),(1409,70428415436174596618125454),(1410,34760011924705551143452694),(1411,72543260848257297793810571),(1412,873796744135131270),(1413,576949579437753854169768378502),(1414,788217355763310608),(1415,8486470663288824971398),(1416,6457112614357355839622),(1418,1040432681274695830),(1419,7158124910807975280774),(1420,113812541137055),(1421,136905372336297),(1422,968361341193633882),(1423,8523413684433464967302),(1424,1040455773166624934),(1425,1612398074918617126),(1427,118210788769938),(1428,15369437304),(1429,125908511481958),(1430,132504104665261),(1431,128107534688406),(1432,32342566145363964701524006),(1433,8486470663288824971407),(1434,127008760782983),(1435,74959009283906837427200087),(1436,963870386017198219),(1437,6752224487990373728342),(1438,7158165463547197513866),(1439,1049465171377447046),(1440,4787213223945863495938016134922379),(1441,1035947225669755014),(1442,96218408771726),(1443,896312543517196423),(1444,136349643120727),(1445,13577312602188029493265),(1446,12215107631),(1447,1504264403250921486),(1448,810742502202163314),(1449,69521647212432485109850214),(1450,564559297937638673671957897362),(1452,8412526042313250930856),(1453,309519165923762284772831928334),(1454,1410050062271961862698536902454126085266129284136597725214),(1455,117657945710681),(1456,12322888959833657434129),(1457,4243165518152600313882),(1458,864790096045736000),(1459,7084360468456138932288),(1460,72844938756707061037490322),(1461,68915893008023661917364378),(1462,132506721845420),(1463,103915661418662),(1464,87421443268750),(1465,3948013102772590428177),(1466,136353804386393),(1467,968365739173101703),(1468,68175828475979),(1469,4169446095851568209946),(1470,6752296552182353936526),(1471,824256600088952967),(1473,193519952715793),(1474,963883580156223566),(1475,1103483076057931942),(1476,100061799997494),(1477,972895727415115923),(1478,64986515024269059350904862),(1479,529893651627502740749302292626),(1480,1914087023150120998),(1481,1670892643272114214),(1482,83569997979735),(1483,83570534850647),(1484,96768768655499),(1485,6752219983841594097694),(1486,8892199937224012447774),(1487,9187347845151808798750),(1488,338959955620390252054846162353665193205790),(1489,128104850071694),(1490,532372856252041408883350126726),(1491,7932924197847620960342),(1492,532376786146502467953674535046),(1493,113812943519882),(1494,87421509361679),(1495,1121514518809747640),(1496,3800425643785501401110),(1497,482831375739051382383747317786),(1498,136904567341208),(1499,284758551601751309140934049814),(1500,52896666536813259746492494),(1501,117660629778487),(1502,117660630564950),(1503,716156463526002742),(1504,968374537145409671),(1505,940909389972882971943957397558),(1506,74960522106096258035064984),(1507,128106460790951),(1508,7121262955002826727478),(1509,72845455328595368381579310),(1510,113259362353233),(1511,869298094457921712),(1512,68915892994512863035252908),(1513,9150652541780165492904),(1514,4612231017210325950490),(1516,564558995337230871942604849302),(1518,16175112368),(1519,1035941172315086919),(1521,69521204589668203077222534),(1522,614091105974070521880817033383),(1523,828762947891355783),(1524,15385147569556775731260),(1525,75264635363083714307678375),(1526,569517103240364572985693126790),(1527,75264635363083714307678358),(1528,4169428079804328566806),(1529,1117019159747502185),(1530,4612231017210124402717),(1531,711637466842644509),(1532,1002755310541218761608228102150),(1533,82209907568657337390530567),(1534,1121530463808970936),(1535,58639691477383589835980938),(1536,58639654547857848767987850),(1537,7637740263321761865758),(1538,58639691477378641496719494),(1539,9187523484988258820246),(1540,1117019159076413545),(1541,4624869764775942602002249773301894),(1542,8412584591307564245134),(1543,6789226075725204021383),(1544,69520060747404500412448832),(1545,1116991675178483832),(1546,7121276479000144109688),(1547,4612194984015058829329),(1548,12765628834200420999194),(1549,117655865303126),(1550,72543556027690973073178768),(1551,13355924648408021327914),(1552,968374537145278614),(1555,34231170704374499410505400667338948622),(1556,3570137417014290147353042503819294),(1557,544999332760715289),(1558,1116979572764819481),(1561,711654513434615946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28a1ddca2317b1 0x34c0da8b6b00a2 0x6cc12a8bdd0a9e 0x2f5446f40d3837a) (w 0x250431381b58c3e 0x28c1c788db0282 0x2dac095813300a2 0x34c2ad81bd1236)) (q (w 0x3f40d983bb17ca 0x2f4114822b17ba 0xc845ac40d384aa 0x29ec417438f8646) (w 0x217c438881d107e 0x196c31e88850b26 0xe345ba84bb0cae 0x156c34784f7165e))) (q (q (w 0x5f404880b30a76 0x34c160812b17a2 0xeec5f2838f1236 0x8a411581b3037e) (w 0x2f407e825517ba 0xe3c0d982b68167 0x7bc5e8891b0606 0x3f412a8bdd0166)) (q (w 0x96c51140b3817a 0x167c2278a98817b 0x98428c8a8314aa 0x253c14086ab01a7) (w 0x2cc2b180bd05c2 0xeee5748a5481fb 0x2a0c190851d85c2 0x2e7419d87868a9f)))) (q (q (q (w 0x153c13080bd0b0f 0xaec15c802d1142 0x2cc2b182e101fa 0x44064820a8b17) (w 0x118c26484ec8417 0xc84096820b0232 0x153c13081c70b16 0xae401688a114aa)) (q (w 0xb8405e80fd0576 0x185207ec0b30ac6 0x55c0c0454f8676 0xa3614c828d08a6) (w 0x276206ec0dd0301 0x37421c8a1506f6 0x1e6403c828d0536 0xcec37a86cf0f56))) (q (q (w 0xb5444d40dd8ac6 0x13dc2c6858f0902 0x14c4202840b0aaa 0x149c1f8852b0a66) (w 0x17f433e88850c72 0xf1410e85f90bf6 0x1d5c3a4807712ee 0x1d6437887510d92)) (q (w 0x1d2c39d87550e8a 0x269406e87410e6e 0x28402d8057009a 0x29ac0d8827f03d2) (w 0x6a410581190992 0xae415d802d038e 0x60203bc1a50ac6 0x1de03b83130286))))) (q (q (q (q (w 0x1da050c54f0eb9 0xd3c132823101fa 0x82c15c802d0142 0xc842b182d70576) (w 0x1de05981a90502 0x1c643cd81350af1 0xcec3d487ab0f3a 0x10cc23a8a0481bb)) (q (w 0x1d543ab87490e8e 0x41c0bd838d01ba 0x3f415d80e700ee 0x2cc2b182d70502) (w 0x376130899280ef 0xaea132c4871509 0x9842c34281820e 0xa3603b80b304b6))) (q (q (w 0x121c23a8b9b0de1 0x1c4c3aa897715e2 0x2402205c7590eae 0x128c23244818676) (w 0x2cc19d879d0f5a 0x1bc2232c28d01fa 0xb040958465185a 0x12043c340fd81fa)) (q (w 0x1dc05980fd154a 0x2a845b64077851a 0x1dc16e834f0346 0x1de14680b30ac6) (w 0x2ce24384b1111d 0x14b426289f70b51 0x4d42558a2c81fb 0x119618e819a851b)))) (q (q (q (w 0x214c427856f10ad 0x237c2b78b508903 0x3400980170c4e 0x1ac10b454f8902) (w 0x5c0cb45878a7a 0x162e26a800d0026 0x1aaa2fcc1bf0a3d 0x5c0c845fb84ea)) (q (w 0x18e61238aa48bfb 0x1a3e437856f10d5 0x1aa639984ab107d 0x26740a885db0d81) (w 0x1522030c31d00c2 0x131427c856712d2 0x7f60fe85f09137 0x133c282818b008a))) (q (q (w 0x15244e885250b52 0x25842e0898d0d6a 0x14b42b785670d32 0x172c306831e8a0b) (w 0x1c4c19c871a863f 0x23544de84bc8c1b 0x1b2420d854b0d22 0x22bc0be8077117e)) (q (w 0x12f425187b892d3 0x152c34888d51327 0x25a419c86d10836 0x14dc18e860d02fa) (w 0x22bc03b88bf0406 0x264e20d89928407 0x169c1208287063d 0x128c143c52d1342)))))) (q (q (q (q (q (w 0x1eec3af87c10f72 0x19642e088f70836 0xcfc36889930cba 0x5f41018077117e) (w 0x1d4218fc8af0c1a 0x19642e088f7050e 0x80c19f84bd0cba 0x1b2420d874b0e6e)) (q (w 0x18340be831f0672 0x26f44578077117e 0x1ee2143c31f0672 0x12ac18fc7490672) (w 0x1f1a4ecc2871327 0x1d524efc7c50ade 0x27ce4ef833912ee 0x27de178824d069d))) (q (q (w 0x4d4516c92b0e8d 0x1d12535c49b092e 0x294a54cc7b50672 0x294e3a3874f1286) (w 0xe7e1cf835b07f9 0x2a7e3a783390f7d 0x152a550c52d0f81 0x4ac5508ae195c2)) (q (w 0xa1c0a583150302 0x27f432e85c1081a 0x22bc03b88bf13b2 0x17241224aeb8672) (w 0x22342a58b1383a6 0x29c5508b25881a 0xce43af87bb15d6 0xc6c101833f169a)))) (q (q (q (w 0x27f432e85c1050e 0x22bc03b88bf13b2 0x2d344da8b249543 0xa1c18d8203067e) (w 0x27644fe865d0b82 0x1cdc4578077117e 0x22fa575caa10e96 0x2a844578077136a)) (q (w 0x29c0c0812b15c2 0x27f432e85c115d6 0x22bc03b88bf081a 0x2764143814b062a) (w 0x6040f785a49543 0x22bc1a7812b173e 0x2a644f98ae18ac6 0xc54143814b1542))) (q (q (w 0x29fc4c186f093e7 0x1afc35d88d5110a 0x2b843ab89f30b4e 0xc544578077117e) (w 0x2a644ec82870296 0x238a39ec73d1542 0x6043648a7f0836 0x158c39e823104a6)) (q (w 0x52c4578077117e 0x106c557473d850e 0x238e11882530da2 0xc540c0812b069d) (w 0xce447182870296 0x22bc03b88bf0e7a 0x151a4c1c9d90ac6 0xef443c854b1626))))) (q (q (q (q (w 0x8ac0f487c10a4e 0x17044c180a70122 0x2d3432b865d0cf6 0xa1c18d8203067e) (w 0xce447187bb0ebe 0x1dc45f89d90e7a 0x2a8454c8563115e 0x1ce455d81c88407)) (q (w 0x1edc3e38af313ee 0x8b437b8477090e 0x106c368809102fe 0x12ec25e8471080a) (w 0xce447189470406 0x22bc03b88bf0e7a 0x2a8454c89d9062a 0xce43e042038ac6))) (q (q (w 0x1ce629682878ea2 0x22bc03b88bf0406 0x1dc39c88be8407 0x17dc3144739915e) (w 0x12640ff844303d6 0x1141aa8151029e 0x1b4419c86c8808b 0x1afc46a84bd0836)) (q (w 0x24418f84a3133a 0x22bc03b88bf0456 0x7fe2b182870406 0x121c23887830f8d) (w 0xce436886f715da 0x1dc45f817b12d2 0x94c11887390406 0x110e4578563069a)))) (q (q (q (w 0x16f455584fd153d 0x10b403087b70c52 0xc7c52b81350866 0x1d7c3d884c90f8a) (w 0x1ad446b83390f76 0x22fc1018287133a 0x105c27b88af00ee 0x17042a585490752)) (q (w 0xa1c101899d0d7a 0x91c3bb827f0462 0x183412986d1049a 0x22fc39c81ff0886) (w 0xce4457856300ee 0x7fc221860d1326 0x110c4c9860c80c3 0x106c2a543a983fe))) (q (q (w 0xea44ce86bd0b82 0x8c412980610d92 0x1dc45f856303fe 0xa1c39c8203115e) (w 0x128c4d4899c80c3 0x22bc03b88bf063e 0x18454c82870406 0x106c4f386d080c3)) (q (w 0x12f41de8a99080a 0x19ec46a852713fa 0x22fc4ce86b50d7e 0x1ce410188af00ee) (w 0x158c030828703d2 0xc7e251831e83ff 0x29fc45f41ff83fe 0x7fc19c88af00ee))))))) (q (q (q (q (q (q (w 0x105e08e81808753 0x27f420289e71531 0x1dc45f8563097a 0x2804364473d915e) (w 0x19ec29383bd0e7a 0x1dc45f899d0d6a 0x7a439c8203115e 0x7fc19c8061050e)) (q (w 0x1d5c5cf834e8e73 0x110c36488ad090e 0x1dc45f832502fa 0x158c03081ef115e) (w 0x1ce2030c1ff0672 0x186030860d1326 0x196447b831f1339 0x22bc03b88bf00c2))) (q (q (w 0x2fa2030c2870406 0xea430686590962 0xce403086f102f6 0x22fc101828703fe) (w 0x179a030c8af00ee 0x152c0e982390b96 0x1cfc51a841b0a8e 0x267418c831b063a)) (q (w 0x197432c85c111ee 0x1d2c39b8061053a 0x109c3c541ff8a5a 0x1d241de85c714d6) (w 0x2402101c06107fe 0x6cc143c6a30492 0xc7e15d82bd04ea 0x267435a88d70405)))) (q (q (q (w 0x22c53f873f0632 0x1d1425d847112a6 0x1b2425e8405081a 0x18429681ff1402) (w 0x22e37887510256 0x1d1427b848f14a5 0x251c2ab85a1037e 0x1d5449189770452)) (q (w 0x24f40fa812b04ea 0x7fe030856d00ee 0x39c101c92b1409 0x7fc14082bb0e8e) (w 0x2bc432b852b10fa 0x4ac03084bb150a 0x7fe03b873f0632 0xe0c20285ef0e89))) (q (q (w 0x21f446a84e7097a 0x15b42d586b50d7e 0x1d5c27b85170b42 0x6fc23a89ed0e9e) (w 0xa0415c87470362 0x11c403b893d0256 0x1a8c0c143a980c2 0x7fc1d482751246)) (q (w 0xc640a580610022 0x60e03b893d0e7e 0x7fe4a988a70c29 0x1d4c03b893d0306) (w 0x1bc409580610116 0x1d5c47b84308117 0x1d1c4fe84750cb2 0xaf426381070e8a))))) (q (q (q (q (w 0x11c400880090256 0x26543ab418380c2 0x1d1c1898475064e 0x10c63a68107056a) (w 0x25dc27c80fd0ea1 0x9d43aa89950eae 0x6fc3a784310576 0x1d343a981830362)) (q (w 0x1840fa81430256 0x1d4461487488307 0xea413a89230456 0x60e03081f50306) (w 0xea60fa8c290455 0x10c60378097184d 0x26544a185050ead 0x10c411789330e9e))) (q (q (w 0x1d241d489230ea6 0x1d4418b83430eaa 0xc4c39f827104ea 0x1d340c1831502f6) (w 0x86403081430256 0x26044d0418383ea 0x1bc21a1c99d062f 0x296c04587130306)) (q (w 0x60e04587130de2 0x106c12184c10ea1 0x10c63a9873f0d92 0x110e19382750625) (w 0xea63a883a90e91 0x7d422184311246 0x5e40308143127a 0x1c4c378818302f6)))) (q (q (q (w 0x7fc03041798116 0x296c0bc86f10256 0x22e378808b0e26 0x12f432e85c11229) (w 0x1cec11c81798836 0x60e49e80770ea6 0x7fe12c825f0bf5 0x24f40c1817d0d91)) (q (w 0x123e20984ba8863 0x134431e838108bd 0x2a1421585770cae 0x11dc5028af10976) (w 0x102c28a87470e9e 0xaf40f380e7022a 0x17ec0e581b90072 0x7fc1a783150646))) (q (q (w 0x1d4c39b87410e9a 0x1c4c030875500ee 0x47421881810116 0x234201cc93d0116) (w 0x18401c82c105c2 0xc4a01cc93d0116 0x6e415c41e78292 0xc84191800d05ba)) (q (w 0x18543a6806103ce 0x24f430a80390862 0x7fc0c186c88073 0x18419281430626) (w 0x1b220c1c93d0e9a 0x1d3403081ff02f2 0x5e611880770ea6 0x71c4d28b7b0e89)))))) (q (q (q (q (q (w 0xb5c15d82b90232 0x105c12c825f1202 0x16402887490ea2 0x1840bc83130266) (w 0x24f403b8753023a 0xe40c187130012 0xe649e834b0116 0x24f403b89b50ea5)) (q (w 0x295446485a082f3 0x11c424388d50eae 0x5e42d68a850d7e 0xc84191890105ba) (w 0x1dc3a98061062a 0x5e60458713127a 0x121c25d84130ea9 0x1c4c0bc8a830eae))) (q (q (w 0x1d2c39b874100c2 0x24f403b87530116 0xc4a01cc4310072 0x60e19281798282) (w 0xaec16082e11859 0x18413d83130192 0x1d1c23b820283cf 0xb7415d80e7021a)) (q (w 0x79c19083231202 0x22c030803904f6 0xb046164039927a 0x7dc1038aa51446) (w 0x24f404580610022 0x1adc53241e78072 0x1d944fe41ff890e 0xfac3a28a8d081a)))) (q (q (q (w 0x5f405a89a50966 0x5402d8053009a 0x7dc29f811904d2 0x81c01681d7038e) (w 0xb8454182bb0572 0x1d3403081ff0eae 0xc1c0f3808b023a 0x14b43aa8039061a)) (q (w 0x24f403b87530ea2 0x13601782bc8073 0xb40dc85fb0575 0x7fe25a89a083cf) (w 0x17cc0f54203897a 0x17ec16d82b883d7 0x13d212fc74d1202 0xfcc1bd840b8992))) (q (q (w 0x105e0f7822f00de 0x10ae03b840d0ea5 0x9d413d8515050d 0xa1e0df82b90b3e) (w 0xb9412f824905e5 0x6fc20886c9050e 0x167c16d8922850f 0xa1c3a9850d0ab6)) (q (w 0xa1e202842b127a 0xbce0df893f11c9 0xa1c5a58631082d 0x8a412486c90462) (w 0xc4a143c1ef037e 0x300c13d8a970192 0x13dc1438745082f 0x248c107875305e6))))) (q (q (q (q (w 0x7bc0df89330452 0xa1e17282db1202 0x8a4117820f082d 0x2d6c3a4441783de) (w 0x8bc03787510eb2 0x7bc20b87450d92 0x3840be8268882f 0xd3c10584510252)) (q (w 0x1dc48083210536 0x4a657686c881c3 0x6a45118a130462 0x11c43a982bb01c2) (w 0x1dc2cf81dd1456 0x8c412c812881c3 0x77407085fb1446 0x11c403b87530e9a))) (q (q (w 0x1172070c59f1456 0x248c49e41299256 0x118c08c425980ee 0x132427a802f0857) (w 0x78412c851b025a 0xee415e827b04ea 0xb841a782b90b42 0x105a218c93d0646)) (q (w 0x105e11482310492 0x10c63a9843103de 0x163c2b2843f03a1 0x1a5c34386b50b1a) (w 0x149433f867b110a 0x1cdc3a0894309f2 0x1d543a8852d0e96 0x10fe13d82b883a3)))) (q (q (q (w 0x24fc59a81e3033a 0x11ec4b544c789de 0x4343ab80e70e8e 0x18541bd825f152e) (w 0x2cd427a84c709ee 0x4ac37882c109de 0x11744bb8a44898f 0x4343a3892b08f6)) (q (w 0xafc07389170c2a 0x4ac378874d0bf6 0x131c3a789430eaa 0x7bc0fa822d0992) (w 0x14163ab893d115e 0x14ac27c85570ea5 0x263435285250b26 0x4a43ab86430c7a))) (q (q (w 0x434073874708f6 0xb043a881e9152e 0x1d3c4a1812b0de2 0x7d411684c9098e) (w 0x1d5c49e88af03de 0x2f02094c50503c6 0x24f40fa8615061a 0x25dc2c844c7915e)) (q (w 0x182229fc7570582 0x15ac2b2818d0ae2 0xa8420187448bcf 0x13a4294837b077a) (w 0x14fc352887d0cf6 0x131c09481b1044a 0xa8649e875103d2 0x22bc15088c30e9d)))))))) (q (q (q (q (q (q (q (w 0xe9a150c93d0992 0x1a940d881bf10fa 0x13dc0f185930a0a 0x1d5c160893d115e) (w 0x6cc48082db0542 0x6fc3a7894303de 0x179a150c93d115e 0x1d2433583c312f2)) (q (w 0xdec21384e91662 0x11c4244846d08d6 0xb6c4a187570542 0x24043a780b904fe) (w 0x6cc0df82b30c2a 0x1d2c3a081b1037a 0x7bc0f4873f0662 0x1bc449e875103ea))) (q (q (w 0x131a150c8af0256 0x97a1d3c2a10252 0xa841d3848985ca 0xa8649e81ef115e) (w 0x4a430a891705b1 0x7d40f788af0912 0x2f943a94129927a 0x139429284f90a56)) (q (w 0x14fc352887d0cf6 0xb6c4a1875708f6 0x6cc0df89010e9e 0x22bc3a681290362) (w 0x24f43a881ef03d2 0xa843a3812b0de2 0xb74241893c8253 0xe9e21a85ae8543)))) (q (q (q (w 0x1a9c47b84a314c9 0x1d244ba80770ea6 0x1d543a8875912ee 0x1d5c09586f10582) (w 0x12c4389448985c2 0x25dc0e844c782fa 0x1416255876883a3 0x12ac1e28767132d)) (q (w 0xca438989430e92 0x1b2455887488a7f 0x1cfc29f87450122 0x14fe1948713127a) (w 0x139425585c30ce1 0x13dc20289430e92 0x14fc3a985571796 0x6c40df874f0ea2))) (q (q (w 0x8544c787130452 0x24040f78329041e 0xccc49e82c10522 0x1aa29fc4890e7e) (w 0xfa418986150282 0x6f415780490162 0x8a42ac822b042e 0x1ae0f781a91246)) (q (w 0x1c4c0488ab10d91 0x14430a814116ba 0x1d243a882c10446 0x5040a186148163) (w 0x9243648ab10e26 0xacc18980b10456 0x1cfc16081bd055e 0x24f40f781a90a7e))))) (q (q (q (q (w 0x105c3a487510912 0x24f40f7806b0ea6 0x112035c53f0912 0x13a429283d90746) (w 0x19ec0a8849b09ca 0x1ad42ed88d710fa 0xc6425585ad0d82 0x14430a81410e26)) (q (w 0x6f415783130266 0x84c114822b0362 0x1d3c4a1806b0a56 0x7bc39f83330e96) (w 0x1d4429f8489127a 0x165c14340458e92 0x6a4180804505e6 0x116244893d0256))) (q (q (w 0x24ca035c47b1595 0x18540fa831300a2 0x18f40358747021a 0x13dc017858f0d4a) (w 0xafc27784f501ce 0x4ac37882c1037e 0x7d447f83128163 0x2f04159810d0c2a)) (q (w 0x11bc0d88b2282a3 0x24ac3a38151057e 0x21f44b08565084e 0x2bda109c9430eaa) (w 0x11ac1bd81b1084e 0x1d1c0a8846d057e 0x1a942c8847108f6 0x2c43a789430426)))) (q (q (q (w 0x1d54264874912ee 0x17ec48082db0eae 0xb043a6853f008a 0x122449e812b0de2) (w 0x2c60948754808b 0x8a2022c0450eb1 0x24f40ef81d90162 0x2e32022c04505ba)) (q (w 0x106c44940b19782 0x1843ac4129890e 0x1852022c04502a3 0x2f9a109c00f002a) (w 0xed42d142878052 0x26f401c42f3876e 0xf6613a8582876f 0x118c1f4c8a30e89))) (q (q (w 0x47454e8119078a 0x14425187130116 0x1d443a481330286 0xaec57382970626) (w 0x1d342cf844f07b2 0x185423882130eb2 0xae2045c04502a2 0x2b9c1ec81a903ce)) (q (w 0x1d34045859f089e 0x24f2045c151008a 0x6f40e1896300ee 0x784270834e882f) (w 0x24f403b84311202 0x165420b82b904ea 0x2aa2244c151008a 0x1224499822704b2)))))) (q (q (q (q (q (w 0xa1c20b82b904ea 0xee42ca8151008a 0x248c11444178116 0x146c0f082288913) (w 0x1454480453f8772 0x165424484310a7e 0x11415c82750116 0x10c63ac83b702a2)) (q (w 0x22843a989b501c1 0x1d640a88045127a 0x22c21884170b2a 0x19c446a8b8281c3) (w 0x251c4a1874509ca 0xc7c13a86c91246 0x11c40a880450576 0x1c4c4f08748863f))) (q (q (w 0x1bc3a286c90652 0x251c35187510626 0x24044918b690456 0x12c41d4453f8426) (w 0x54452184430e26 0x50c22143a98426 0x21f44a184e48b2f 0x1c4c25884bb0cae)) (q (w 0x11c43ac853f0b2e 0x6fc3a7831f056a 0x3842ca804517d6 0x105c30a81b103ba) (w 0x10c40a8808b09ee 0x38634a84e48117 0x6c413887551286 0xfaa18fc4890a7e)))) (q (q (q (w 0x154425980590096 0x165c18983790aa6 0x9d414b85810752 0x1d643a68615063e) (w 0x15b428b84f70426 0x168c286874f0b42 0x12e0a880450116 0x12c18fc2871115)) (q (w 0xc7a025c151008a 0x2d6a18fc151008a 0x2e643a286c90462 0x6fc0378c030106) (w 0x1d241b7851b1266 0x18543a987590b06 0x1d440d4804b063e 0x11404585a302a2))) (q (q (w 0xea6022808b0b42 0x1d121f5c0450b41 0x2ebc1fe8747145e 0x1d2402c82f30762) (w 0x2a6c4a184390b46 0xa5c2c083130eaa 0x6fc3a783eb0ada 0x240412f85fb0362)) (q (w 0x12c18f86150752 0x22c0a880450e9a 0x22c4e182288097 0x12c0a881b3008a) (w 0x7842708a828097 0x2954022831f83ba 0x22c0a8804b127a 0x15242558a0a8753))))) (q (q (q (q (w 0x1d240ab852d0e26 0x8c4108830f0ea2 0x2a94191845308aa 0x11415c825f07b2) (w 0x15b403b87530eb2 0x24f452a84f71456 0xea404581510096 0x2584495856884bf)) (q (w 0xad423486870e8e 0x1124275854904e2 0x160c4ca82310626 0x1d340d48aa50646) (w 0x15b403b8753008a 0x24f452a84f71456 0x1d5404581510096 0x17ec19083128763))) (q (q (w 0x5443a683b11202 0xea61d4804b127a 0x23dc38984ab0b4d 0x152430a86890286) (w 0xd3c15d8231005a 0x14b41d48309061e 0x1d6402287510e92 0x28ac2b680770ea6)) (q (w 0x12c49e8a5509ee 0x12e12f808b02a2 0xc844ca81bb1201 0x1143a680770646) (w 0x2e842cf408b82a2 0x6fc3a787490b42 0x1140a882b9127a 0x1a6427b8b9084bf)))) (q (q (q (w 0xa5c57385650b46 0x1d3c4a1825f0ada 0x1d54045893d037e 0x3243a383131256) (w 0xae415d81b1021a 0x544022804b04f6 0x24ac522806a8097 0x25dc3a787471286)) (q (w 0x1bc40df80e7021a 0xae415d87550e92 0x9ec3ab804512a6 0x2374559430982a2) (w 0x12c18443a98956 0xc4c06482ba8763 0x247c3a343eb84f6 0x6ec073810d0956))) (q (q (w 0xaec3a887550e92 0x9ec02284e112a6 0xc84480831502a2 0x1c4c3ac83eb0646) (w 0x9ec1d8893d0306 0x12c3ab8151008a 0x105e296889a8763 0x1d3c07ec4f901f9)) (q (w 0xc843a989010376 0xc540a880770646 0x3f2218c56f0362 0x28b42b240fd8ade) (w 0x19ac37889790502 0x6c435684e505a6 0x15bc02281510572 0x250c3ab87550eb2))))))) (q (q (q (q (q (q (w 0x18440f585288893 0x16a41eb84950a66 0x15bc33e88f71566 0x27fc27441eb885a) (w 0x7ac353866b0b22 0x1d1c14086f105a6 0x1d2c3a084271256 0xae40d887490ea2)) (q (w 0x1d642b7804502a2 0x7ae4a183330eaa 0x1c4c5f2832704b1 0x2acc2d484ab0a56) (w 0x7ac2b289610d6a 0x3f43a9844909fe 0x24f40df874f1286 0x185401e84310e7e))) (q (q (w 0x1d240d8802d0ade 0xaec3a887590eaa 0x1d3418a83050572 0x12c3ab8151008a) (w 0x9c15b42598762 0x6f4244822f04ea 0x1dc49e8151008a 0xc641d4874887af)) (q (w 0x165c18987130266 0x1d54025875704ea 0x1dc39f815104b2 0xea61d883d70c2a) (w 0xad41bd8b270e8d 0x1d1418984e90706 0x12244a38a430362 0x96410981511246)))) (q (q (q (w 0xf5c30a8077127a 0xc640f544318762 0x165c38987590752 0x1cfc27f815104ea) (w 0xf5c30a803d00ee 0x12c3ab84f90ea6 0x9c434a41eb8762 0x290c4a183130862)) (q (w 0x24f40f583a99246 0x1d5c27c875300ee 0x1d541d882130096 0x84c1d441eb84b2) (w 0x24f412c87550762 0x9d4224421380ee 0x54403b873f0426 0x1522109c1eb0096))) (q (q (w 0xd3c43e82310d0e 0x1cfc0d8852d09ca 0xae43a889430eb2 0x96402580450892) (w 0xd3c39f43a982a2 0x14b444d8231068a 0x1143a8897d0eb2 0x9643aa804b0eae)) (q (w 0x84c3a983a904e2 0xedc3ac41eb83d6 0x8a40f0851e8427 0x150c10981bf1186) (w 0x13240f5874f0096 0x9d415c421382a2 0x1dc49e81bf0912 0x1d4a12cc151008a))))) (q (q (q (q (w 0x7ac3a782590426 0x84e2198a3283d7 0x12c3aa897703d5 0xae45d185fa8097) (w 0x15920f5c1bd050e 0x24ac4a1856d1726 0xc243a3874f04be 0xaec05881b1037e)) (q (w 0x7ac30a827b0572 0x544022874d09ee 0x12c49e81f503de 0xe0c1f441eb8eaa) (w 0x167c5db844f06f6 0xc243a387490b46 0x2c40d8822501ce 0x6413d82b90576))) (q (q (w 0x7d40a880450e9a 0xae2058c04b0ea2 0x2c430a81bd061a 0x1140f588c30e9e) (w 0x13243aa81f502a2 0x2db2058c04b127a 0x43415d41eb97a6 0x22e04580b084b3)) (q (w 0xd3c103821f03ed 0x12c022808b04bf 0x11412f408b8162 0x2aca12fc0b10096) (w 0x225435388f717ee 0x185412c874708ea 0x24040dd81b90e9e 0xc84389875912ee)))) (q (q (q (w 0x97c18a8209064a 0x544022808b0eae 0x2c403b87530096 0x131c01c408b8eaa) (w 0x22c15c403984d2 0x12c1868151008a 0x14c02d83fe8117 0xaf40dd85fa8373)) (q (w 0x7443ac425f8576 0x7a40a881bb0e9e 0x12c05880770ea6 0x12a0e8c7550b12) (w 0xe43ac4309861a 0xae418381d1069e 0x1dc0a880450612 0x22c0f981f50162))) (q (q (w 0x75c01c41d18096 0xc1c3ac82b91506 0x7d403b8045061a 0x544025808b03e6) (w 0xe605881d10eae 0x1162cf8ae70b45 0x2c52025c2f10a2a 0x1a4c2b3408b8226)) (q (w 0x42408786f28163 0x4c00b86f283a3 0xc26382800d0e0a 0x5c009800d0c59) (w 0x340c94345908e 0x343b643a9802e 0xec640980170026 0x2a1a109c4c50425)))))) (q (q (q (q (q (w 0x23c425c43b78a1a 0xf5e07984771596 0x1dd21f4c07b1035 0x1ed2218c625094a) (w 0x2d42224c7c11602 0x4245ff4469802e 0x125619a80388913 0x1672259c33b0071)) (q (w 0x2d0225cc4db09ae 0x2162024c0530092 0xfcc1f88383078a 0x25144a88bfe80a7) (w 0x136e0468a36898f 0x147a27fc1a91371 0x63229fc4ef1746 0x12c4392418d8c06))) (q (q (w 0x154618a8325133a 0x2cea2cac12b1365 0x6dc4e742e385c6 0x23041068b6c8b53) (w 0x94412587708bcf 0x39c09989188bdf 0x1826099816a8c07 0x246a306c8a50db5)) (q (w 0x2b72308c28b0512 0x14c435846158052 0x1a4e29685488c63 0x16aa34ac2390685) (w 0x1ec40646a38946 0x156c29d8a8a8d5b 0x245c58446c98ab2 0x6fc58a82b91732)))) (q (q (q (w 0x258c14789948de3 0x1cde262856a8e27 0x281a39cc0fb1195 0xa4415c473b83c6) (w 0x13dc513473d8516 0x1d1621985688e83 0x1d261a9835708c1 0x26423a5c41b10dd)) (q (w 0x10244ea474d812e 0x8ba204c37d08e6 0x14343e14473813a 0x1034373474f8f7e) (w 0x1f22177c2ef0db2 0x18603081510672 0x12ec20d847510d9 0x14542794151897a))) (q (q (w 0x114e22983d889e7 0x203a28ac4770df1 0x12ec25f84a3081e 0x11341dc84908ea3) (w 0x1902226c5a10b3e 0x92411547558946 0xe9437b424983de 0x267c37c43a5858a)) (q (w 0xccc37a42c5858a 0x6cc11647598df2 0x4c1d44765849e 0x98c35543a9835e) (w 0x77415c425d84ba 0x11a6427846884c7 0x1b4a3b3c1910571 0x23823b4c7cf00f6))))) (q (q (q (q (w 0x1e8a3bbc75d0666 0x1e743cc87a914f6 0x27f425a888c8f07 0x31422a80e28f17) (w 0x103456389fc818b 0x21bc251883a90f3 0x1bb425186dc911b 0x229e28685a2914b)) (q (w 0xd861b0835b09d9 0x52245fc5fb13f5 0x1d9a464c0090016 0xf642d04767832a) (w 0x17362d985cc91a3 0x4f62da85d70279 0x6430f45b58182 0x2d8442f45d7801e))) (q (q (w 0x205c296881891bb 0x1c8c19383b091c7 0x3400b862491cb 0x5c31148ff8026) (w 0x18a2480c013001a 0x2db2250c4a1093e 0x20e248ac557042a 0x25fa48fc8690946)) (q (w 0x26c2491c383098a 0x14b4506492b89ee 0x4ec1e5849c9287 0x25a610383a88277) (w 0x25ae42c8b610dc9 0x25d60d281a904d1 0x1524bbc1750ac5 0x343ba497d80ee)))) (q (q (q (w 0x24024bfc0170026 0x121c40e49019096 0x20d44bf49818dfe 0x1bac24386c492ff) (w 0x12ec25e8981081e 0x1c4424388749307 0x1c8c258881e9327 0x12ec2518bcc932f)) (q (w 0x128c4c9499f897e 0x11dc41849a99306 0x1aa443a49b18e22 0x267e4d4899e9367) (w 0xb740d281e10775 0x260420688829353 0x219a4dac4bb097a 0x2476375886d123a))) (q (q (w 0x26e643684c110cd 0x1b724dec4770e0d 0x207a4e1c80f00f6 0x297c40d49cf91c6) (w 0x27664068723101e 0x1dcc41d84131079 0x1fb441f87271082 0x1bac46e882e8ee7)) (q (w 0x207c47185ac8fdb 0x20bc60d85aa91bb 0x2ca435549e79062 0x22ae455845e93db) (w 0x229448f82cf1075 0x1d5443542cf8946 0x2c3a4f9c86f1076 0x11be15e846f0062))))))))) (q (q (q (q (q (q (q (q (w 0x229442082f50ea1 0x1d2a17ac983133e 0x12fc25d88a5059e 0xb8460383ba859f) (w 0x206c20786e88e97 0x2af41c8889e8ea3 0xe4626e83931656 0xb844a780bd117d)) (q (w 0xdbc1dc8a90913f 0x27ec13a83bb0a36 0x225442148bf85c2 0x240460985fb0a9e) (w 0x1acc44a498384ea 0x226637588990dce 0x9841a781bb09c1 0xb7406949ff85ba))) (q (q (w 0x281e182834e81a7 0x282e32b840f1451 0x4c0d7800d0bf9 0x28362888b6c8bfb) (w 0x227a509c1a304c2 0x118c4cc4a2981a6 0x4b43a54999805e 0x2952516c50d14aa)) (q (w 0xa5c5414a2f8a1a 0x14b42c2497592ea 0x5fe0bf86ea8b0b 0x13ba519c2391591) (w 0x299251ac1bb03c2 0x187c312862d0962 0x23fa521c8df0c46 0x175c3b347298e52)))) (q (q (q (w 0x100c47380951596 0x12422ebc45f06f6 0x143c3a5844f08c6 0x28bc2868bfd15b2) (w 0x11dc415474b8992 0x267441d48e78e16 0x101420082ee91ff 0x294e5ca8828948b)) (q (w 0x296e37784770e49 0xeee1dd89750b3d 0x29ae3768a3310dd 0x2a1253dc86f17e6) (w 0x70c59e4a7f8a5a 0x27743954a878ece 0x2a2e377872f0e66 0x1d2e170874b1451))) (q (q (w 0x187c45d86410ee9 0x117a548c10901ce 0x164c60d84f714e6 0x221432b863d111e) (w 0x20fa539c4bb0cb6 0x21c44178a998c82 0xfa43744a7394e6 0x190435686da87d3)) (q (w 0x27921f4c9c307d2 0x66c2dc8435026e 0x279c4e68073063a 0x1fa4411882f1042) (w 0x20b439288310ede 0xfb42eb87010db6 0x7a402d821d07d2 0xd3c18981b10462))))) (q (q (q (q (w 0x9fc13a83210572 0x18f433185d50b8a 0x12ec32c88f70cae 0xf40b1810901ce) (w 0x1d2c5ba810f1522 0x8640b8838d02ea 0x1ac4bf40738966 0xc2423487711826)) (q (w 0x27fc07380730baf 0x2dd425d86570c7a 0xe3410c81750e96 0x1ce59684b302e2) (w 0x209424082710e89 0x97c15d884f106a 0x195c4b08b2d00e6 0x5d43a58b750976))) (q (q (w 0x12cc0b8838d0432 0x2940f983a880e7 0x257c157816b0626 0x153c61546ad8736) (w 0x237a3a2c3091826 0x187c379862712aa 0x15dc18d8af092bf 0x297c09c85b90336)) (q (w 0x214441f823301e2 0x1ccc43888050f12 0x164c43a86eb0e1e 0x1bc2ab821d09ee) (w 0x5ac0d881e9041a 0x9ec0a28a970626 0x8ce0fc80e70172 0x51c3c4c09502d5)))) (q (q (q (w 0xb0426486ad12be 0x2016187816a8d5b 0x21460e18b35057e 0x1c044178c1b1855) (w 0x1d1442886ad0466 0xd345398bdd01ce 0x1cc16082d70692 0x198c32d85c5110a)) (q (w 0x5d43a58b750976 0xe3410c84c913fe 0xb9a039c4b302e2 0x2cb415d825f04f6) (w 0x1d2c039811300d2 0x1ce10c84b302ea 0x1bfc3b58043101d 0x24dc1c188171036))) (q (q (w 0x8ce502845f0e92 0x20a441089e11019 0xfa411986db0e4a 0x195c4b088d70c7a) (w 0x79401d42338976 0x31614c80c48077 0x7420f2c1131841 0x25dc48841d18202)) (q (w 0x37e06f80a08533 0x2d4a173c015121d 0x11645d343e99086 0x243e16d8c068e93) (w 0x12a105c0cb0415 0x2f744a5404b834a 0x25de1b88a929297 0x7f22f8c18b0be1)))))) (q (q (q (q (q (w 0xbb42b141fd8316 0x158e0d586c885db 0x1c4a364c94f1329 0x20cc3b94713929e) (w 0x6600c82e68ee7 0x28a2173c3b512ed 0x1ca3a5c74b145a 0x237a039c4b302ee)) (q (w 0x187c312862717ea 0x98413a85d69067 0x175e596834f0626 0xc145b682631295) (w 0xf342a085d70696 0x195c2d8863d00b6 0xe3454884bb0466 0x5c4039829d165a))) (q (q (w 0x8643a58b7502ee 0x58c0b380e702ea 0x1d12119c4b3021e 0xc4c4a5838d041a) (w 0xb5c1a683490562 0x58c11982c105ba 0x8643a5817100e6 0x2072119c4b302ea)) (q (w 0x3640a942638fda 0x14045b0883682a7 0x1acc4b5807b0baf 0x2764131888f1836) (w 0x9840e347ed871a 0xc140b5834f050e 0x25de15e82bb061e 0x1acc1fd85d712d5)))) (q (q (q (w 0x98e131888f1836 0x98c04d809512bd 0x5ac189806f04f6 0x26bc15f426396ea) (w 0xc3c3f6895f07a2 0x4cc0b28147028a 0x1d1429d820d04c6 0xb5c1a683491296)) (q (w 0x24844bb82c105ba 0x8cc1c684bb0cae 0x8643a5807316ea 0x12cc0ba817702e2) (w 0x44c03489768467 0x86425980730466 0x2cec23b8a9080e7 0x20aa0e8c10f03a2))) (q (q (w 0x14b44c3423393e6 0x24043c7854f0e52 0x4240c94263868a 0x1614347453b821e) (w 0x161648e85ab0b5a 0x175e375841b1371 0x21623a5c41b1131 0x1d2c4d0854d09f2)) (q (w 0x10c43145d78bae 0x10e3c0882b10b6 0x175c435870b0ffa 0x161418a834f0462) (w 0x25842e088f7110a 0x196c3b9863d11ae 0x29ec32b865d0cb2 0x16161c68b750976))))) (q (q (q (q (w 0x16141dd831f117d 0x5d40bb8171053a 0xc7e10c84b300e6 0xc8427081bb04c5) (w 0xfcc4e745858646 0x152c27b84ed06f6 0x140440c47818a9a 0xbbc3c086e710c6)) (q (w 0x25452186268fdb 0xad40b5806f0fda 0x81c0e183eb0626 0x8c451a82690a3e) (w 0x170447b8585069e 0x197432c87731242 0x5dc5ba84bb0cae 0x5c41c684c902ea))) (q (q (w 0x226629686e48b0b 0x17041198a330a92 0x247625d8a6b0cba 0x152444cc41b1131) (w 0x22642d3454d8a9a 0x1a2446a88f7097a 0x28ac2b6854d0d22 0x247423889b111ce)) (q (w 0xe34039817502ee 0x4a344c4b302e2 0x8c45528a830642 0x39c0b381d10d12) (w 0x5d45da8171071a 0xeec27b84c91412 0x5dc039831f0b0a 0x1fb2344c2190966)))) (q (q (q (w 0x153441d8623012a 0x195c32e89210b82 0x153603784bb14d6 0x2e141b9895b0e2d) (w 0x239c51588790b06 0x2a94118854d08e2 0x97c13a827b09d6 0x5ac15d82bd10a2)) (q (w 0x2ed41dd84f70d12 0x13240ba81770b0a 0x5c41c6821900e6 0xaea18fc31f0966) (w 0x12cc18f8163061e 0x1bac3658412863f 0x8e454586e90dbe 0x19742e0874b0bae))) (q (q (w 0x104e53d865b110a 0x104c43580430e15 0x258446b863d16ea 0x2b343f440438cae) (w 0x1b92209c3531002 0x1bb437486eb14ca 0x1a3c4e0454d8472 0x160e385886d1056)) (q (w 0xc4c03781e90439 0x160c0a2854d02d6 0xacc15781c30d5a 0x104c021851f0362) (w 0x18f447b88850356 0x196c3b987450b8a 0xb3c33186570cb2 0xd245ba84c9071a))))))) (q (q (q (q (q (q (w 0xb0416e82d705c2 0x5c40bb8175063e 0x1cc259829d0432 0x71c3c088188087) (w 0xdec11881d707e6 0x17041828b27069e 0x132432b865d1242 0x64404a82ef00de)) (q (w 0xaf415d827b050e 0x22cc22c80190226 0x64404a82f502ee 0x116400c88b3050e) (w 0x9ec15e817502ee 0x1fc210ec1130576 0x9ec10e82cf8226 0x87608982bd0576))) (q (q (w 0xeec36484eb164d 0xaf413a827b043a 0x1a40bb81130576 0x10c03984b30432) (w 0x1ae40158ab88087 0x87610683a880e7 0x10c44658b630c3d 0xc7e0a381331212)) (q (w 0x1b6c36e85790dd5 0x297c39743bb8dd2 0x104e435883b1056 0x8e611c84f91591) (w 0x14820fbc20703ed 0x1592218c64b12f2 0x2214566858d09be 0x1ad435d863d12c2)))) (q (q (q (w 0x131456044df8866 0xc5e18b8a648a3f 0x304a0c1c27b0305 0x304a195c32b065a) (w 0x152196c3230642 0x6cc2704521849a 0x14841a780550a9b 0x2c2290c2dd0086)) (q (w 0x14b426281b115a6 0x1eb43d180fd0ade 0x1ea43d387ab0f4a 0x189c23a88328163) (w 0x24622bcc0fb1196 0x7d429d82b70616 0xc4a2c1cb19043e 0x2c440a38585856a))) (q (q (w 0x8bc1f581bd1772 0x160e1f6809f0b06 0x5aa0e8c16303a1 0x8840e882b70616) (w 0x16120e8c21f03ea 0x8bc0de8b1102c6 0x18b403785008443 0x2c3404c87750eda)) (q (w 0x7441f582210126 0x5c41c6834d0b06 0xda413d819483a3 0x59404c85870626) (w 0x8860f7822b0126 0x8842c1c2c10e89 0x14840e88bcf069e 0xe340bb804300aa))))) (q (q (q (q (w 0x137a0e8c17502e2 0x11a44bf826308ea 0x91c1f487710a9e 0x11d44ec422184ea) (w 0xbbc2ee8079101a 0x1442d880e70776 0x52446480590576 0xf6c1f583130266)) (q (w 0xe41c682530442 0x54420d81fe8443 0x21d443688670dd6 0x94c1c68221105e) (w 0xaea0a8c34d0462 0xf6c1f582b9171e 0x196c442898303ff 0x210a110cb750976))) (q (q (w 0x215c427884b082e 0x98e13885fb0902 0x8c4110891f03fe 0x219c60b86ea83ff) (w 0x2dd40ff887510da 0xd34129815102f6 0x14a0a8c231048e 0x195c3b98c1b1242)) (q (w 0x12ec4478413081a 0x9ec189813313b2 0x85c29e8369033e 0x24405780830112) (w 0xb040f7822b00de 0x19020cfcb75071a 0x1d5c387883f01da 0x160c0cf8871105e)))) (q (q (q (w 0xb7c5ba838d0302 0x21842b7885c833f 0x223c359868f1316 0x2404094830883ff) (w 0x15bc60441298a9e 0x224c442859317e6 0x886456841b0cb6 0x7fe0ff88a5111a)) (q (w 0x10cc07684a31409 0x21d43ab870f107e 0x5f40ff8871105e 0xb0416f8b75033e) (w 0x7440a88bcf069e 0x54602180550a42 0x67e2fd8263108d 0x1e3c18480b30e51))) (q (q (w 0x17e40a841d18a9e 0x10c02a85210992 0x98e003860482a3 0x153c3c7847515e1) (w 0xc8419187290ee2 0x2d221b4c315064a 0x23545428a0102fe 0x26cc39985ad0d7e)) (q (w 0x219c296832b10ea 0xda4417887510da 0x5460a88521062a 0x5fe19083230f0d) (w 0x15bc2db82d50165 0xc743d4879f0eb6 0x59418940b38636 0x834114822b055e)))))) (q (q (q (q (q (w 0xb5c4a58bdd16b2 0x83606e891b04aa 0x15bc578833d0165 0x1ea43d686f50e32) (w 0xcfc14e8159041a 0x5d448d897c85ab 0xb543d5432b85be 0x1dc1958171041a)) (q (w 0x10c0a8832b16ea 0x1c640598ab285ab 0xda63d487ad0dea 0xeee48d899b1185) (w 0x22141dd833d06d1 0x12ec32c865b11ee 0x2d621b4c33f053a 0xb5c11483bb83de))) (q (q (w 0x1eac48d81bf04aa 0xe341b443db90a6 0xeea1b4c15902e2 0x95416b822917ba) (w 0xda44be891b037e 0x2dd406e84c907b6 0x54416a80430656 0x1eb45fa871881bb)) (q (w 0xcae3d582d58f52 0xcac5ee854d071d 0xc540a8804316ea 0x374192834b0692) (w 0xadc48b85788657 0x6cc1148b990606 0x5d44be8bdd071e 0xc941a58349062a)))) (q (q (q (w 0x3740a880430656 0x5460f5894a81bb 0xae20f5c4c91669 0x1a1c138887d144e) (w 0x131429685491136 0x1ea43d284f90ade 0x1e9c3d587ad0f46 0xade118834d0086)) (q (w 0x152058ca1f0161 0x24c3a4432b8086 0x9ec15e8bff037a 0x6408981e500d2) (w 0xcac06e836988b2 0xd6c1b58a1487b7 0x1d9c0668bab06d7 0x88c10f83130286))) (q (q (w 0x2f0415d82590572 0x9d40cf89ec819b 0x94c1a58181019a 0x602066c231049a) (w 0xd3c19283070b4a 0xc5a066c639019a 0x237c30f86230946 0x50c46d82ef0c5a)) (q (w 0x96415c821f0626 0xc5e118819f1782 0x1bac41f807916b5 0x21d44368867103a) (w 0x94c1a58181062e 0x18e401c8231049a 0x14b41324317819a 0x237c379862307d3))))) (q (q (q (q (w 0x1d0c04186250c5a 0x67c18181b3044e 0x1ca20cfc31504f6 0x2404209c30907d2) (w 0xae40d983450f1e 0x1bca0cfc315033e 0x20c312862d07d2 0xfa60d98743044e)) (q (w 0xfa2209c4130689 0x6cc15c827b0606 0x17221f4c3150826 0x81450b82450ae6) (w 0x1e3c346840d0396 0x21544c98bf3103e 0xcfc1f488730f1a 0x29c19283210432))) (q (q (w 0x1cbc4418af0840b 0xc54102886f0d1e 0xc94190819f064a 0x267446389b4833f) (w 0x21d443688671366 0xc541928181033e 0x3740668317069e 0x336195863907b6)) (q (w 0xdec4d0866909d1 0x67e1ff8403080a 0x24041848487110d 0x304460a88f9068a) (w 0x86419f8231048e 0x81616e82d70582 0x4a4251817d0db9 0x2502094c74503a2)))) (q (q (q (w 0x251c04e82290566 0x28c29e8048848b 0x8a40de82b307a6 0x11640c08183048a) (w 0x8ac0d582dd05ae 0x124c534404983de 0x14f41b68373073a 0x2440578089042e)) (q (w 0x4a40f7822b0092 0x81416e82d70582 0xc8c19281d08113 0x8ac048881e815f) (w 0x27740f78049081a 0x21bc43087110f1e 0xb5c16080af0112 0x275a044c20505ba))) (q (q (w 0x1ccc40e89b511b2 0x5f404886a9107e 0x304c0f780490456 0x22443a832d10ce) (w 0x33416b82dd040a 0xf6c19580dd0072 0xadc02180b08093 0x382044c04905be)) (q (w 0x17ec42184f9098a 0xd1423489010a9e 0x22431c81b31826 0xaf40d8827504e2) (w 0x12416f8281020e 0x106c2e1404981ba 0x1eb2044c6bf0962 0x28d437840af8086)))))))) (q (q (q (q (q (w 0x6fc2fc893f05ba 0x12602484c90656 0x2c616e824d0de1 0x2bc2066c0430f55) (w 0xcf42b784870166 0x10c38c87a90dea 0x2ce19f829d02ea 0x2ca070c04312f9)) (q (w 0x2be07080af02b2 0x334057817101c1 0xb741c7820c815f 0x9545ee8019098e) (w 0x37422c80af00ee 0xb5c1dd40198092 0x8a449f80b10de2 0x9545ee8019037e))) (q (q (w 0x1a3200cc049015e 0x185c313876d09f2 0x1fcc4fd40498c46 0x11d43068826815f) (w 0x2ce13d82588163 0x122066c4b1091d 0x7bc1d440498a5a 0xd9c1af836a81bb)) (q (w 0x5f602d822a8253 0x1bca0c1c1b31731 0x1b4a0e8c8e105a6 0xccc3ec87dd0472) (w 0x1e4c1698a1a840b 0x1c72106c759040a 0x1f743f187df019a 0x3363e587d50ec6)))) (q (q (q (w 0x334199893b05a9 0x83649e820d02de 0x8320edc1db038d 0xc4a11cc01916ea) (w 0x9bc15a82458652 0x7d44a28991045e 0x61c12cc1470126 0x744049814702d6)) (q (w 0x8e45ba801903fe 0x1c44559870c83a3 0x30220ffc2d30682 0x16442c98c1b1596) (w 0x18f447b888503fe 0x195c32c865b0ee6 0x5bc066838d0976 0x3365ba816b01ce))) (q (q (w 0x8ca15bc13f063d 0xadc0b580cd01ce 0x640e8808d16ea 0x25743ed40cd8472) (w 0x1f3c04b85b1077a 0x1f8c3ef80ed17e2 0x238437c87d90fba 0x33401c83350fa2)) (q (w 0x33611c8b750032 0x1b4c31e80911155 0x2254202841b0d4a 0x13e42b787cf142e) (w 0x1f8c3ef80ed17e2 0x1f4437c87d90fba 0x88434741d1866a 0x23417788930d66))))) (q (q (q (q (w 0x514160816b1232 0xe406689510212 0x8e45ba801903a2 0x1d64243820c819b) (w 0x27e43e741d18032 0xef41bd868d142e 0x15bc4ae84c5112e 0x121c106c4f90a5a)) (q (w 0x1f743f187df0fb6 0xe419a86f90fb2 0x33400c81d106d2 0x9ec08689c8819b) (w 0x1e9c09787a883a3 0x1eb43cf875b0f2a 0x5b410286cf0e32 0xaf2097c93d02e6))) (q (q (w 0x4ac08080931622 0x1f7c10687da840b 0x18b2106c7d90fc6 0x81446f8a790092) (w 0x254c10683350072 0x81401c40498256 0x1243ee8623066a 0x188a024c12b12a6)) (q (w 0x404106c951121a 0x4ac3ee83350072 0x334024812e8443 0x12d405840498032) (w 0x112c1778a611162 0x5b40718237012a 0x51c098817302d6 0xaf43bb827503b6)))) (w 0x11c409589530576 0x58c93d0202 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(12,16644579511),(13,657604719695413264),(17,127242025229758921382625287),(28,1294366),(29,128103306305670),(33,12953509935),(34,136904768422068),(35,124824321182498850242396171),(36,74962256289190918019293272),(37,136904701386921),(38,896317493198766215),(41,100953791849970842697588750),(42,131954348769326),(47,16616688715103144019930474951534026758),(48,1491102),(52,14429921439),(53,103367622207080622914215958),(57,968356393055805575),(59,16174817438),(62,12322888959833724805134),(68,1715940185088434193),(69,8523364137141049614495),(80,783713206380085382),(84,386607293668238145668766643469147292467217),(87,8486331036855090684078),(88,39881505303180605933301176591524438105),(89,118209849516179),(94,1121528811319910573),(95,168229104672791),(98,134700644655253),(99,116560246309013),(102,74962256289190919227359353),(105,1121528811319910569),(110,1026919682832425128),(111,968369587195297926),(112,106115154428062),(114,52592885384221140812275737),(126,309521584070648513799190446118),(139,1049442628838744233),(148,136353871847607),(149,1515673),(157,12765628834200420605963),(158,163418362162067680691423887366),(168,9150670554525783654568),(169,85837127663793350608363532),(188,846774597890318483),(190,914327493124669579),(191,869298643609649198),(193,824255500577480843),(196,80273610948643),(198,247604330274331943912413085714),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(205,14905419600110310195234),(206,873791246241448070),(207,34397871789287390107168702712487739430),(208,873797843311214726),(215,107214464712872),(218,44130884320847185341767706),(220,114363102224523),(226,819750800968704134),(227,1035923583082487942),(228,1035927981128999046),(231,7302553858654636807934968194465862),(232,8486470648443270488198),(242,118209782366367),(243,8412544060559849742471),(245,15503319175),(246,1342130966160048171),(248,792729753295634571),(251,97318457401482),(254,30225396227355194209665034),(255,14020210109689247572025),(257,4612194984015327526960),(258,6752296548333928931462),(261,846772399001231507),(262,594266836196981353227343675504),(265,284758551638698843234070356047),(270,1067478468093370536),(272,72542633550857004295176304),(282,1080959577744744497),(290,801735852837544090),(292,96218878451854),(300,4868253729166299811726647207526539),(302,8892357563211104788625),(303,8523422683936205406358),(305,163424407602926079720237907974),(306,4612231013359954403353),(307,7084346957107501006992),(309,1080969475564880016),(310,864778550032515136),(313,247614002861602096447494873094),(315,828762948898177171),(318,100067639189650),(320,968375087236792473),(323,101167351849095),(326,309521584070549423607439925273),(332,12215238809),(336,833266547787374750),(354,1116998270905163831),(355,8892357580805304344770),(359,7932924202246808494226),(364,100616790917270),(369,3712121717019055393730459348320342),(371,16711819465),(374,103366509641902),(375,131955220938833),(377,136903225057464),(378,1585403422101930128),(380,4868253711634366309781395281682446),(381,1116998273120780440),(383,1116994424628682904),(405,131954348843182),(407,34155069318466083049578510),(414,1751935443043467294),(417,37783101309053563100954672),(418,98967590600810),(432,15571148995),(434,108208048433037489554079782),(436,118209782341791),(453,194620672491619),(454,1278045),(455,8412584596255299461288),(456,9150666051479267893455),(460,833262149740863630),(461,8523413693231168536710),(463,8486479672687237652682),(466,1116992773347090489),(467,963152110539021030930667094022),(472,927840490828922958),(475,75264524642109965081100456),(480,105565331275919),(484,100952389969474986451664910),(487,13826097355),(488,13691871370),(491,34760011924705551545983001),(492,134704402981043),(494,563013731270459452),(496,9150404803113427607606),(498,74962293182703809416749256),(501,846777897297723539),(503,26599578134329822517215302),(509,113257818792014),(516,47834058006550),(517,15503769766),(522,8523260545002160480320),(524,37783396492986990186651673),(527,132505044328590),(533,65591568229887283272237190),(536,1032479775976032704315389599826),(540,14228807826),(541,14363025554),(543,101167352037523),(545,824258249020907674),(547,27808651527896491276943374),(548,100952906816085069752877070),(550,9187577548526832779416),(553,134705006960819),(555,131953610571888),(562,1000293334364073782189368819741),(564,98967590600818),(567,69521167673662056447795350),(569,932341341542989959),(574,8486466149785069477952),(577,101716571013289),(580,58639691477383589836021898),(581,8486321992267675230262),(582,136903627759817),(586,1294401),(592,15052993575243129356354),(598,8412683685340961161351),(599,963865983741968409),(601,1294383),(602,3023201),(603,184174372388944),(604,16711983320),(608,37783101309053563637989424),(609,127006881423459),(611,7158165463547868733599),(612,227),(613,117659959410774),(614,29922832695026112912244742),(616,2535581007851665260734022372622370),(617,297140974714950986839901093940),(621,1085463728873529489),(624,103916198355110),(633,1121523314097201318),(639,1116998273120706712),(640,3948017612972642934798),(642,309519165923762284773637333018),(644,13282196222757367775272),(645,13282196226605859799080),(647,132506655072457),(649,1121523315976626377),(650,864774697312247872),(653,1080992019110232232),(654,1121523863517585588),(655,284758551601751309691830812694),(663,960675626661731354803788120098),(669,7158160953350030549130),(670,16108069068),(671,74962256293718159898493070),(672,15906472108),(680,940899114509532853092702052438),(689,75264524556531677361733805),(703,13724918087124272185396),(709,124806650757288),(714,100617260621977),(715,824258249020907659),(724,1121523315976298665),(727,14351864145614343323654),(728,8486466158039661658246),(729,14499438098204019736582),(730,205517995051910487410682707974),(731,14315123789751604543522),(732,14942159955973048975366),(733,15089733908562725388294),(734,15089887040847405711394),(735,309521584070549424159477661725),(736,3481969),(739,37782916774058281973399612),(741,14647165183078376472610),(742,9998432544218889142278),(743,100067236249616),(744,846776247157735571),(745,3547409),(746,3547417),(748,7932924197847889485967),(749,3547421),(750,3394561214576922378254),(753,3547423),(754,14794739135668052885538),(755,9187564043776405405867),(756,1801475038944542750),(757,128452353245149422426865676),(758,3187043),(759,8892294512816187367510),(760,30225064158939170161885194),(762,19948973322278186973741062),(763,3350827),(765,1026921332368310440),(766,1026919682631073959),(767,12765628834750780792858),(768,972895730972352647),(769,932341340803653655),(772,87421241901083),(773,3547447),(775,8892199938323725557814),(776,1085473625216540847),(777,14942313105852063088706),(778,1049465169229701263),(779,1035908187906162790),(782,3547457),(783,80273610948722),(784,2028448957264014187361744988487686),(785,1080944184179867760),(786,702641815480746012),(787,1116972981198831736),(788,15052993570294320398402),(789,1022601344229814078840305811543),(790,80273610948714),(791,7933036814229268979851),(792,170161290244953076288807293888605725229090),(795,3481935),(796,106115221545133),(798,3383639),(800,4243165518152600313878),(802,3514711),(804,4169378540207890579470),(805,3416411),(808,3514715),(810,100949254004974105169363023),(815,13651153631026661310546),(816,118209178165313),(818,1562793056464879630),(819,100067437764751),(822,3449191),(823,3481959),(828,409875950105501722),(829,3383659),(830,3416427),(832,32342381650910976496189482),(834,132506722107595),(837,2332742054721546701969483549163546),(838,508966138500808783),(841,13577366650333239771184),(842,309519165923766788923020664849),(843,3449203),(847,103916265398441),(849,1711436585662898236),(853,1026919683100868776),(856,2454431560583041301546289728946210),(857,79172958330896),(859,25569230936),(865,614061785242737239836517326862),(868,9187559539074112323751),(870,284757342233196325944452268046),(875,284757342233196325944452268058),(888,8523269561548874842287),(889,684627416971264024),(894,3122240455364105195389349438561857214248787978),(905,9187559539074112315559),(907,114363102494918),(912,58034896454116558077345926),(923,13651108587333000773682),(924,64684283546847403920375894),(925,1040455771153162409),(926,103916131229862),(928,1612416770911297634),(932,968374535870070918),(934,932341341543014539),(935,9187527987483609186358),(936,113259362271313),(938,4612203982418220867606),(940,105564794454040),(942,783706608773414958),(944,819735405792378934),(946,824254950418817166),(947,7158165463545855164550),(948,7600923328665922953231),(950,927821796849270862),(952,963869287847886934),(953,106696854247001263256059992),(954,80273610948698),(955,864786795765776518),(957,104576695564619044209549341),(959,95669055742095),(961,103371644007161887487352878),(963,810743601982406702),(964,932332544376094859),(965,508966138500841551),(967,98967590600828),(1010,864791196094267560),(1026,98416962224270),(1027,64986920911189875035816070),(1049,74959156857859427103604796),(1062,396360202615660558),(1083,8412683685342639022215),(1084,508963938672173104),(1085,113813011112078),(1086,3383655),(1087,105565331357724),(1088,7932924197847889428614),(1090,3449209),(1092,12886392922),(1093,824254950485901447),(1095,544999332760977464),(1096,4464580483633425621009),(1097,544999332492476472),(1099,36574286196931022469922886),(1101,2454458798891753094050231674617904),(1102,1914086473058533414),(1103,75264524637588223578980520),(1104,9187564044322335940742),(1105,68916778559838786648817806),(1106,9664438288),(1107,1121528813870317752),(1108,131951865233501),(1111,12886392990),(1112,1585384727249887312),(1113,968374535870169230),(1114,932332543839166510),(1115,936862535705477259),(1116,12886392956),(1117,824246153117778006),(1118,105565331259408),(1119,75264487744100076159877288),(1120,1121528814205984944),(1121,1044962122311065775),(1122,103914385932352),(1125,963850593868234838),(1126,6715330993791345016878),(1127,5866722219609308495918),(1128,9187451442787450806451),(1129,37783396492987539472703513),(1130,3514721),(1131,3383643),(1134,14020606473185700462652),(1135,80273610948732),(1136,864771402066083904),(1137,1080977168656080974),(1138,7600909833267183206428),(1140,3449175),(1141,3088727),(1142,1040432131183337622),(1143,1117010367546597430),(1144,2892119),(1145,1589819052812451862),(1146,3394597274163891191830),(1147,3416445),(1149,932341891634380959),(1150,14315123807345938333762),(1151,114856807863553935650013244),(1152,1080962878159519856),(1153,7084265876919165763648),(1154,716150965162065966),(1155,9150634525731381903510),(1156,87421577379930),(1157,788217356300238987),(1158,96217938968715),(1159,1121523862846480534),(1160,12886393006),(1161,105565331251278),(1162,132506721951920),(1163,96768768532615),(1164,932341340804694166),(1165,1085473625686343855),(1168,3383631),(1169,284758551601733291994249576486),(1170,309521584070553915114385768496),(1171,27808651550416138681237526),(1172,34760011924706101771681818),(1173,65289078371928562471870528),(1174,2941271),(1175,1035945575462789254),(1176,1044962120432017583),(1177,1040432130981970062),(1178,2028466290842674116885172300431366),(1179,126450683011155),(1180,105558955417664),(1181,783712101432008750),(1182,12886327454),(1184,6752183951195412414550),(1185,37783212016547851070570576),(1186,96768768598155),(1187,113811266068619),(1188,1085495067303862445),(1190,869295345141883022),(1191,16711983288),(1192,101167351980179),(1193,101167351931027),(1194,4612231017210392805401),(1195,8855414550312466382990),(1196,1117010367009726510),(1200,3383667),(1201,9187577558973266985127),(1202,1085469226834428073),(1203,12322888955985366491143),(1204,1026919682966642856),(1206,788217356300238983),(1207,136905573728361),(1208,85837127803408787347546131),(1209,13872496542212319518776),(1210,616568195125877223662843969680),(1212,3416435),(1213,36574286205935472274456632),(1214,106114550317102),(1215,98967590600794),(1216,1117005967486820430),(1218,87421510336535),(1219,1711436585663037469),(1220,1589837195895308344),(1222,3481963),(1223,103915594293390),(1224,96218677321870),(1227,113260167405646),(1228,119310837670039),(1230,14020088508102268911676),(1231,12987624833859011608667),(1232,13577366650333239574576),(1233,69519986937908557633470598),(1234,1040449725315760270),(1235,114363102093451),(1236,1121502422369706153),(1237,13208386729563971436582),(1238,936862535503962271),(1240,117657945735257),(1243,35063091988392191936053318),(1245,1121523865866666196),(1246,1035911484024758359),(1247,8855301915235832389696),(1248,13872496542762007986201),(1250,932356186829086879),(1251,1035929630799093894),(1253,391857152744415257),(1254,84629271881429188815798289),(1256,13356005721448725102666),(1257,1121528813870252208),(1258,396364601333694486),(1261,16617053857904990317674203731435069449),(1263,1116992771535577142),(1264,3948013102772590354446),(1265,414381199403401290),(1266,414381199403401242),(1267,14020642506380766003260),(1268,396360752975921222),(1269,193522167414809),(1270,6789212565475876470904),(1271,1035925232752582790),(1272,95663753486382),(1274,9187577559523492823249),(1275,1121502422705234089),(1278,193521630543951),(1280,193521630543889),(1281,409871551522119706),(1282,414379550068850710),(1283,106115221577904),(1284,1121523315976364201),(1285,1589814104137277454),(1286,1085494515601866921),(1287,70126220951341723301773506),(1288,1121530463808970968),(1289,132506654875817),(1291,544999333566283856),(1292,22482223184),(1294,414374601393692689),(1296,27808651554922487624187926),(1297,1121502422369697965),(1298,1121528814205984976),(1300,9187564042674343698606),(1303,9187564043225643098295),(1304,309519165923766794971811274812),(1306,1040455771018895529),(1307,1085463728873414798),(1308,1085463729074946190),(1309,1562792506373488654),(1310,69520060742900351029821599),(1311,6752292044734167334958),(1312,1540278906819895321),(1314,1080972771884908625),(1315,783692863468625966),(1316,932353986262196362),(1317,1666430276203339874),(1318,13577366650333239771216),(1319,616566985868164851538708725954),(1320,7932919694248597602358),(1321,117657945587801),(1322,1121523865061171383),(1323,12765709898993713274909),(1324,3039579),(1325,963856092365529116),(1326,118211594076231),(1327,4243161012903637917722),(1329,932356186829086859),(1330,114852565094406983399596124),(1331,118761684885575),(1332,118761685942470),(1334,25577393810342749760629556947743772732714110763015),(1335,70126220951343373106135234),(1336,28790456408),(1338,58639691477378641496760458),(1339,193522435817501),(1340,7637780809464249835658),(1342,14430118089),(1343,4612194984015058927645),(1344,1040450275608092807),(1345,1121502422705299632),(1346,563009332955283485),(1347,69822624248208381566926986),(1348,136905573728345),(1350,9187505488733838868674),(1351,136905372664009),(1352,55314222992104143408824408),(1354,8486322025257252274310),(1355,100616455241875),(1356,74957828552649239712948246),(1357,75264487744119319828267208),(1358,409875949568630810),(1361,13577366650333239771215),(1363,936862535235526815),(1365,1044962122311327951),(1366,1121515068766748853),(1368,309519165923762277076787503121),(1369,14020088512500852293692),(1370,932356736584630410),(1371,75264524628591471295561922),(1375,396360202884530193),(1376,34760233285634986286137366),(1377,84628054112583101765001223),(1378,819742553758810166),(1381,12618090910408166268950),(1382,12618090910408166268998),(1383,12322906976431257542726),(1384,9150368735829206351897),(1386,264950301641537240492568870991),(1387,2974031),(1388,1121528813870399686),(1389,1121523865061171369),(1391,1040428282691272873),(1393,106115220611121),(1394,869298644146520118),(1395,16443449524),(1396,1121523865128206516),(1398,508966137426739217),(1399,1121523863249158325),(1400,563013731001794589),(1402,1121502422369714342),(1404,134702389682322),(1405,7969961822627082592394),(1406,72542006253456163523870832),(1407,193520221151249),(1408,12322906976431257542670),(1409,70428415436174596618125454),(1410,34760011924705551143452694),(1411,72543260848257297793810571),(1412,873796744135131270),(1413,576949579437753854169768378502),(1415,8486470663288824971398),(1416,6457112614357355839622),(1418,1040432681274695830),(1419,7158124910807975280774),(1420,113812541137055),(1421,136905372336297),(1422,968361341193633882),(1423,8523413684433464967302),(1424,1040455773166624934),(1427,118210788769938),(1428,15369437304),(1429,125908511481958),(1430,132504104665261),(1431,128107534688406),(1432,32342566145363964701524006),(1433,8486470663288824971407),(1434,127008760782983),(1435,74959009283906837427200087),(1436,963870386017198219),(1439,1049465171377447046),(1441,1035947225669755014),(1442,96218408771726),(1443,896312543517196423),(1447,1504264403250921486),(1450,564559297937638673671957897362),(1452,8412526042313250930856),(1453,309519165923762284772831928334),(1455,117657945710681),(1456,12322888959833657434129),(1458,864790096045736000),(1459,7084360468456138932288),(1460,72844938756707061037490322),(1462,132506721845420),(1463,103915661418662),(1464,87421443268750),(1465,3948013102772590428177),(1466,136353804386393),(1467,968365739173101703),(1468,68175828475979),(1470,6752296552182353936526),(1471,824256600088952967),(1474,963883580156223566),(1475,1103483076057931942),(1476,100061799997494),(1477,972895727415115923),(1483,83570534850647),(1484,96768768655499),(1489,128104850071694),(1490,532372856252041408883350126726),(1492,532376786146502467953674535046),(1493,113812943519882),(1494,87421509361679),(1496,3800425643785501401110),(1497,482831375739051382383747317786),(1500,52896666536813259746492494),(1501,117660629778487),(1502,117660630564950),(1503,716156463526002742),(1504,968374537145409671),(1505,940909389972882971943957397558),(1506,74960522106096258035064984),(1507,128106460790951),(1508,7121262955002826727478),(1511,869298094457921712),(1518,16175112368),(1519,1035941172315086919),(1521,69521204589668203077222534),(1525,75264635363083714307678375),(1526,569517103240364572985693126790),(1527,75264635363083714307678358),(1530,4612231017210124402717),(1532,1002755310541218761608228102150),(1533,82209907568657337390530567),(1534,1121530463808970936),(1535,58639691477383589835980938),(1536,58639654547857848767987850),(1538,58639691477378641496719494),(1541,4624869764775942602002249773301894),(1542,8412584591307564245134),(1543,6789226075725204021383),(1548,12765628834200420999194),(1549,117655865303126),(1550,72543556027690973073178768),(1551,13355924648408021327914),(1561,711654513434615946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c43ee83330f4d 0xda410288ca8163 0x26da071c12b12a6 0x15bc262837b084e) (w 0x41c236846b09f2 0x1f643f187df0fb6 0x38c01c83350fa2 0x11c423a80b10442)) (q (w 0x12606680190092 0x2c63be87f909a1 0x1a8a066c1071281 0x2a5a071c4a30d6e) (w 0x1294320412f9346 0x816046818683b7 0x4044a8890d1195 0xda423a8b750256))) (q (q (w 0x1be409582808443 0x8ce23a84870fa2 0x8de136808102d5 0x8e6136808f02d5) (w 0x1892140c1070e71 0x1bca15bc145027e 0x1bca140c0c90502 0x47418040cd819a)) (q (w 0x3343b3819d0342 0x1f3a094c4590252 0x6763ed87d31832 0x643f083330f55) (w 0x21c216fc04905ab 0x39c0808b7503b6 0x1d5c1b4890d105e 0x12400c87e1066a)))) (q (q (q (w 0x5bc12c430985be 0x1f8419a8757121a 0x12400c83090e66 0x966024883f05be) (w 0x2074037808d0d85 0x4ac48c816b16ea 0xda44a88109105e 0x189c184c3350eae)) (q (w 0x217c00c87e104b2 0x22ca16fc2df0092 0x42448c43178126 0x51419a8756863f) (w 0x96431380190fc2 0x1e0a024c2df0092 0x1b4c04a890316c2 0x5ac48689210c7a))) (q (q (w 0x12ec0738657046e 0x1f6400884a503b6 0xc4a11bc7d30fbe 0x190413884a3118a) (w 0x5ac02d80e71582 0xfba12cc0950b62 0x1f3c23e840f078a 0x10cc3ec84c504b2)) (q (w 0x1f6c0b786d30fa2 0x1f4423a82370e3a 0x1e6a11bc7df0fa6 0x18f41bd845f0666) (w 0x12ec21086570802 0x39c0808b75030e 0x96600c809502d6 0x1e6c25d88f10f05))))) (q (q (q (q (w 0x96612c833312b2 0x136c16fc101030d 0x962192c1f5121a 0x96600c8325071a) (w 0x1e6c192c9f10c81 0x39c5ba83330f52 0xcb604a816b02da 0x1b3c1c183c5157d)) (q (w 0x25643d2879b0f32 0x55a1a0c3330f46 0x128c3c7436b88aa 0x165c3b884690c82) (w 0x16c3a6824b01ce 0x16c4196894502d6 0x9640b68b75012a 0xcb60248019046e))) (q (q (w 0x135c26c84230aa9 0x92c009837106ea 0x24c4a285971322 0x5bc196834103ea) (w 0x12400c823704b2 0xd061c1881a865b 0x26442cb824b12fd 0xe760fa8093128a)) (q (w 0xcb41ce83330f39 0x12400c823704b2 0x11145f142378072 0x2ccc12cc43906de) (w 0x444598113012a 0x297a11bc2370072 0x1f4438e8475026a 0x1282196c3350fbe)))) (q (q (q (w 0x2b3425d85bb0702 0x11d456580f701ea 0x1d8c3ec87df0fa2 0x235432287cb0faa) (w 0x1f8c34d865e81eb 0x1f6c07a8433098a 0xcd43ec87df0fa2 0x3d611b803d0032)) (q (w 0x3d407bc3350fa5 0x24f207ac2370032 0x1b21c0c1590032 0xe0411b406d883a) (w 0x258452583128703 0x12ec0718657062a 0x6c444e439d8946 0x11b415e869906f6))) (q (q (w 0x9c409581070ace 0x11c424382330df2 0x13143f1856f073a 0xcd43ec87df0fb6) (w 0xea60418a36873b 0x3d411b80190739 0x3da07ac38103ea 0x3d611b80f50032)) (q (w 0x15bc25d84310cb1 0x1f6c3f182330866 0x4ba07bc7df0fa2 0x8de084812f84f6) (w 0xe0600c893d0eee 0xe021cec4330e6d 0xc64419438181ea 0x254446f88e10c4a)))))) (q (q (q (q (q (w 0x5ac04681870256 0xcb41c680391522 0x128c07b43bb8032 0x3de47087e304f6) (w 0xfec359840f00a5 0x2340ff888f1836 0x246449088f700de 0x2a4432b865902d6)) (q (w 0x14e19a80390976 0x207c5ef806f1099 0x5bc18f816b114a 0x128c41888df0212) (w 0xe41dd816d00a6 0x88400c80f7066a 0x6407b83350072 0x1252029c38101ea))) (q (q (w 0x87c0a840f78442 0xcd45b282910626 0xe40d9812b09fe 0xda454b827b0166) (w 0x640298129021a 0x14e024838101ea 0x1bc046884d0db9 0x2084407816b0706)) (q (w 0xda4110831f0212 0xcd419980390f3a 0x1f4c07a8775106e 0x2172029c0530032) (w 0x3d6565845f0682 0x22ca0ffc259161d 0x60a110c73f1206 0x6cc114418384a2)))) (q (q (q (w 0x15bc1ee425984a2 0xebc1d98130863f 0x640a3893c8683 0x1ddc0a2893c8703) (w 0x14c1c080530032 0xe419687d28703 0xf0c358432d892a 0x9fc2c6831d085a)) (q (w 0x15bc55989e50936 0x1f8c3ed8b650e3a 0x1d8c3ec87df0fa6 0x23dc32b88d70f96) (w 0x12ec32d88850cb2 0xe419a83af871a 0x51c0a1818316d2 0x6400a801100ae))) (q (q (w 0x1241c080530266 0x1dd40da88ca8767 0x5140a0832c836b 0xeba0dac133036a) (w 0x6cc24a812b09fe 0x5140a080b3057e 0x6d409480cf0192 0x14c09980190766)) (q (w 0xcd437c40cf8702 0xcb42358039020e 0x14c00c81470286 0x4a6067848708e2) (w 0x4a40da828108d5 0x11d423880530032 0x8ca094c0cf090e 0x60c5b485fb01ee))))) (q (q (q (q (w 0x10e4066837700ae 0x4a41af80d10876 0x640678475090e 0x126024838100a6) (w 0x14e02c80510b61 0x1f6c3e784c5183d 0xb52066c7df0fa6 0x128c43a40cf8092)) (q (w 0x4045ba88710c82 0xc5c485882f01ce 0x12441f8627019e 0x1f8207bc237019f) (w 0x12442f80190612 0x1f8424a80cf01ee 0x372067c0190092 0x376116822f03be))) (q (q (w 0x4a039c00b00e5 0xff207bcc0d03e2 0x1a12094c35b06ba 0x16fa0c1c3e509ae) (w 0x13642aa41b585a6 0x36c31441f189ae 0x14b40584233824e 0x60008a6c8163)) (q (w 0xd0a11bc00907a1 0x291c3d442438486 0xb5606c81228503 0x48c09280d913b5) (w 0x7c60f88ab68613 0xcb60a281470c45 0x90a19ac1f51529 0xb143d742438632)))) (q (q (q (w 0x207c2ff8840858b 0x23fc41c434390d2 0xd760888b0886b7 0x1ec1afca0b0979) (w 0xdec2614377881e 0x170456785231546 0x1ad435e89210cf6 0xf144ce852d081a)) (q (w 0xebe1e289d08703 0xece52a8519113d 0x169a121c4110485 0xf141bb43bb91c6) (w 0xf460d18a0c86ef 0x17fc01f80750b69 0x248446b83f1092e 0xf1420784bd0cae))) (q (q (w 0x1f6c1bb86d2807f 0x26341d743778f9e 0x103443143d38c9e 0xf760db84f287b7) (w 0xfd41f983c507b5 0x50c0a0876c87b7 0xfa61e1862087cb 0x125a102c20502d5)) (q (w 0x20721fec3c50cca 0x4340c9441387f6 0x222a086c2bf1782 0x146456d4193804e) (w 0x10761758aac882f 0x14641788ae9082d 0xc40264417834a 0xa601481c88873))))))) (q (q (q (q (q (q (w 0xbc617882eb16b1 0x10ee11486150455 0x5c190891b0415 0xaec57a81e70232) (w 0x2f4069894f0bf6 0x9c03940d385c2 0x11fc2428628888b 0x115614a82f68897)) (q (w 0x11b616d8b870b41 0x64c240c4c90735 0x6fc58a86f1040e 0x124e1cb840a891f) (w 0x132439d44a18386 0x2c5415f84ff0bf6 0x21420044c3837e 0x13661fc8562810b))) (q (q (w 0x5e226fcb2f0a35 0x2e1c5fe417984f6 0x295400c44f385b6 0x4c406285a08a43) (w 0x943e88a5f08e2 0x5ac099826d059e 0x1c744a982bd1206 0x2ffa012c1010256)) (q (w 0x4ac0808953121a 0x11dc0b986f8818b 0x57c51d819c8263 0x6720adc3ed02b6) (w 0x18dc32583f502ba 0x56c23086430c7e 0x103c369415b87da 0x57e25187e282bb)))) (q (q (q (w 0x116c0ad81310e7d 0x57c24b864d11d2 0x2b540ae8383078a 0x2bfc3e7413182be) (w 0x10cc24c88d70cae 0x1f4c09987d10fbe 0x67623b8a5e82bb 0x1b4c0b985498df2)) (q (w 0x1f4409987df02ba 0x2c00481490fa6 0x2b2c3e941498296 0x13e42c986a50c7a) (w 0x1be407682c10fba 0xfa20aec73f0256 0x25cc01b80330176 0x49409185290276))) (q (q (w 0x17544c6864b0d4a 0x191c321863f0c7a 0x3b42198acb1582 0x7a412b86d30fa6) (w 0x13140ae822f045a 0x1f5416d87e10fbe 0x1f6c45787cb0ec6 0x1be449e87d90582)) (q (w 0x1f5c06e873f0256 0xb6c06e40bb927a 0x1f5c05d847b0fc2 0x4ac37c88af127a) (w 0x28c26c84de8177 0x263c10789bb15f6 0x11ac06884370626 0x2d9413d81bf0fae))))) (q (q (q (q (w 0x64405982db16ce 0x24f40d987cd037a 0x1a2c3e740a3915e 0x2441bd8427026a) (w 0x11ac3e987db0e3a 0xca44c787df15f6 0x1f640d8873f0626 0x2d9c5b2827b037e)) (q (w 0x6f40c880b305b6 0x22bc49e81b30f9a 0x6f40c88b8b0146 0x24645787cd127a) (w 0x13143ee84f9136d 0x1f8c3ed8b6d0ade 0x109c0688313043e 0x2bec235890706f6))) (q (q (w 0x13fc18082910fbe 0x6cc23880910fc2 0x4ac13d81bf0fb2 0x24f40de81910166) (w 0x225a051c8af0f9a 0x15bc1bd87dd098a 0x2bec4838b6d0fb6 0xa4418987df043e)) (q (w 0x2443f084ff0602 0x2cc09581bf0fb2 0x64413d87e30146 0x22bc0d987cd037a) (w 0x13144bd4091927a 0x1f7c21387db0ade 0xb6c14987e101aa 0x35616088af04f6)))) (q (q (q (w 0x1f7438e8a7f0fb5 0xc4c4a483150652 0xc045b38a8d0b36 0x1f8c04880d516ca) (w 0x6fc3ec81b30fae 0x644059812b04f6 0x22bc3e6893d037a 0x297427440918146)) (q (w 0x195c43e87db098a 0x6c43ef84a50976 0x1f4c05181bf0fb2 0x24406881410e3a) (w 0x22bc0de87cd0322 0x1243f04091927a 0x582068c2db0147 0x24c423e415d8bc6))) (q (q (w 0xf143ed429386f6 0xa4c0f086f087d3 0x56a149c7cd08fa 0x1cfc14987db078a) (w 0x24f43ef87d10866 0x2ad4201415b915e 0x238427083ea8527 0x24f40d984730e9a)) (q (w 0x10fc4704437915e 0x24f40fa88af013a 0x230c026892e887f 0x10fc5d18bab0526) (w 0x1f3c21b81f50992 0x22bc49e81b302b6 0x1104310404d8fa6 0x152c1ef80330182)))))) (q (q (q (q (q (w 0x2ac056856b0ace 0x174c4bc868702c2 0x18ec31989210bc6 0x1044262832f0792) (w 0x28d403786d30fb2 0x8a41178231049e 0x1cfc3e587630faa 0x1d343e7803d0366)) (q (w 0x24f40fa82590fba 0x1be43ed84c9115e 0x39c08a810711c2 0x2cc15c82bd04e2) (w 0x24f40d987df009a 0x1e4369404d915e 0x1f742f183a902c2 0x1cfc3bd85050ca6))) (q (q (w 0xc543f1893d03ea 0x80421a85f48157 0x307c291856b070e 0x19bc4c6869709d2) (w 0x6c43bd864f0c9a 0x24cc117871d0fb2 0x1cfc3e580510286 0x7d401e88af0966)) (q (w 0x2aa0adc3c5127a 0x2d942cb871d026a 0x8bc15a8313131e 0x24f40fa88af0e7e) (w 0x57432940ab81ce 0x1f720aec1350ef6 0x93e118824b16b6 0xca418982b50452)))) (q (q (q (w 0x57438e859716ca 0x2ac03780830da6 0x1cfc3f187d302b6 0x24f40fa804d115e) (w 0x2d92055c0e70fbe 0x56e2cb8143048a 0xea4369807902b9 0x193c4c683af0fba)) (q (w 0x1c743f187d30ef6 0x1cfc055827102b6 0x24f40fa804d115e 0xbe43f140ab81ce) (w 0x20c2fd86d30496 0x24cc15c823100de 0x13143ec81bf0de2 0x22bc3e687d70156))) (q (q (w 0x1f7c49e81f5009a 0xf4c3bd40ab8fb6 0x10cc23787d0848b 0x296424e42f9884e) (w 0xbe449143c98ad6 0x1f4c3ed81b10fa2 0xaec13882bd03fe 0x1f7c0558b150fb2)) (q (w 0x4400483ed115e 0x10cc09840ab927a 0x1f441e9c7db05f3 0x6fc47087d90166) (w 0x2ac457893d037a 0x45447043df8fbe 0x13d43ec44118166 0xbc3ed84c905f2))))) (q (q (q (q (w 0x10443e88c050fbe 0x2ac45787cd07be 0x10de17c87d08157 0x22bc05583df0579) (w 0x17ec15c40ab8fa6 0x1f5c0de847303de 0x22bc05587cf009a 0x87c13b43df927a)) (q (w 0x13449e8b67115e 0x2cfc112829284ef 0x2ac3e78b6d0572 0x22bc49e86f103de) (w 0xe24131443f8f9a 0x10cc09d84610ad6 0x23a434b86510fa6 0x14b4292867f0d06))) (q (q (w 0x1f64262843f0fba 0x2d9c13f82770de2 0x1f2c3b187cd03d2 0x1f7c39f8339115e) (w 0x238405c87db0fa2 0x4ee49e804d0fc6 0x1f844b182970d91 0x1f8c3ef87dd01fa)) (q (w 0x9de3ec81b1062a 0x12ac3f08a891441 0xa5c38e828d026a 0xe26457873f0886) (w 0x4d425584050bb9 0x854037871d0ab2 0x2d9451c8329041e 0x1f4c0df82770712)))) (q (q (q (w 0x4ec1f589390572 0x32407d86f90fc6 0x1f6c1ef88e11612 0x39c026873f0f9a) (w 0x10443e8893d0fbe 0x16418940fb915e 0x6c43ee8277033e 0x1f643ef84c50fc6)) (q (w 0x118c2d180a28277 0x14c4d384031606 0x24cc026800900b2 0x24f40fa8097115e) (w 0x9de05587cf01f6 0x1b61ff806d00b9 0x2acc27b859f0fc1 0x235c33786b509ca))) (q (q (w 0x1b41de849b0c9e 0x9dc1898315052e 0x4ec1d4824b16ca 0x1f4c26281350956) (w 0x1f8c38e87db0fbe 0x6c415a87d902b6 0x25c118822f1266 0x1cfc07d81f5128e)) (q (w 0x1f3c02688af127a 0x15bc44d406d8156 0x1f8c389852d0fc2 0x17ec51c87dd0fb6) (w 0x1f5c3ef82bb04e2 0x1b458a87d9009a 0x8bc4a38231115e 0x24f40fa87cf012e)))))))) (q (q (q (q (q (q (q (w 0x9ec0c8404d8156 0x2ae15e82bb037a 0x24f43e6806d009a 0x3543f1404d915e) (w 0xb6c3f0847b0622 0x13409586f916ce 0x24f40df87d90366 0xa3438e406d915e)) (q (w 0xa440bc87df0fa6 0x22bc39f85890602 0x356026812b0df2 0x1a5c272892b0ac9) (w 0x193c32684710cde 0x4d42558a571442 0x1f7c26287d31272 0xca40bc40fb8fb6))) (q (q (w 0x4d407d871c826b 0x3543f082db16ca 0x1f44076806d0fc6 0x6cc04881910fb2) (w 0xafc0d881bd037e 0x22bc49e873f0f9a 0x1b6026812b0df2 0x1f6a048c8eb1381)) (q (w 0x35649c87d30262 0x1f3a076c3d30f9d 0x2ec04e80fb81aa 0x134157893d0fb2) (w 0x22bc13d87cd032a 0x2ec0f580dc8177 0xabc13d87cd032a 0x22bc026806d04ea)))) (q (q (q (w 0x65205dc7d7127a 0x1b413d87cd00e6 0x37405d87d1115e 0xabc13a893d0fae) (w 0x1b6457806d009a 0x1f643e981ff086d 0x2445787d70986 0x24f404b87cf0022)) (q (w 0x1f7c026812b00da 0x3543e840738fb6 0x2e640df87d903fe 0x1f8c3e987db049e) (w 0x1cc16d82e516ca 0x25c04187cf0da6 0x2402688af00de 0x1ce49e806d0022))) (q (q (w 0x1314122819f0f9d 0x1f7418987df00b2 0x1f6439f8a39131e 0x8ac11881b11266) (w 0xabc3f1815b0e3a 0x1cc1cc88af045e 0x24f403681f5009a 0x2ec06880128177)) (q (w 0x24cc00487d70fa6 0x1340398399115e 0x1f6c49e806d03ea 0x1ce1078b6480db) (w 0x25c38e815d0f9d 0x39c49e873f02b6 0x1b415887e300de 0x1ca05dc04d115e))))) (q (q (q (q (w 0x238406483130522 0x8bc11487d30176 0xacc49e81930542 0x134457806d0562) (w 0x23ac56540738fb6 0x15bc23d87d31382 0xb6c3f187e10fbe 0x4ac37c82c116ce)) (q (w 0xacc08687d101ce 0x22bc3e6804d0562 0x2ee036893d03ea 0x1174048c56f0121) (w 0xb0449c87df0fc6 0x1be423d806d01ce 0x1aa068c04d0256 0x3443f0406b8122))) (q (q (w 0x4343e880bb05ca 0x13403682b10566 0x1cc0fa88af0f9a 0x2fb4076404d927a) (w 0x244422c804d0fb2 0x1a4c3ee406d8fa6 0x13bc11884f70a1a 0x128c2184073845a)) (q (w 0x14b429285610123 0x87c1568b6d0fba 0x263403981b109d6 0x190c31f860b0b82) (w 0xa4c1bd84610c8e 0x7a43f187d30866 0x23a452040bb8fb6 0x23043ee40d18cfe)))) (q (q (q (w 0x344293852b0a5a 0x1f3c1cd83c5043e 0xc4c0f487db0176 0xbdc0d482910fc6) (w 0x1ebc22c806d0b52 0xbec16086f91222 0x1f7c26487d30866 0x514008800b01ce)) (q (w 0x4240b380f90196 0x95c4df40bb809a 0x1be40c38477150a 0x11dc0ed40d18e3a) (w 0x2d9419380d081ab 0x263c3f189910456 0x24443ed8315060e 0x10c431f8a4081a3))) (q (q (w 0x2d9414d856d0946 0x1f8c20c87e10b52 0x132449c87df00da 0x1f6c068831303de) (w 0x1be40b380bb0fa6 0x30c07c87af1222 0x440a281090196 0x1ca036c04d0016)) (q (w 0x1f643f0864f0b82 0xbe420c84c9092e 0x1f7c3ed83c50866 0x1f4c1e087af0946) (w 0x1f3c07f86f9005a 0x1b4470802f1492 0x1ce3f18911009a 0x15b43ee8a451285)))))) (q (q (q (q (q (w 0x168445384f7178e 0x1f8c3f081c90b46 0x76c23a822f1322 0x4b438e84a50fbe) (w 0x2ce4095817302da 0x1f4c039800903ea 0xf0448880e708b2 0x1b63ed804d00da)) (q (w 0x13403681010a29 0x18fc325849680e7 0x128c21983c50177 0x1f8c3ed80e71596) (w 0x1f4c03987df0f9e 0xdec20289d48187 0x1cc061840307fe 0x1ce026816701ce))) (q (q (w 0x18fc325815f092d 0x1cc1de80e71596 0x1be423b87df0866 0x1f4c026806d0202) (w 0x11dc4798a7680db 0x1594141818c80e7 0x103c1af40c38ad6 0x248432b88b08197)) (q (w 0x103c22c804d07e2 0x5b407586f881a3 0x129424f871d126a 0x1343e987630faa) (w 0x181c05f856881f3 0x24d42dc89730ae2 0xfa406840bf878e 0x6fc27a40d18fa6)))) (q (q (q (w 0x2b341be80be821b 0x196c31e8961110a 0x3c44f184bb0cae 0x76c52f84a5026e) (w 0x5bc37c84750e3a 0x1f2c3b187d502e6 0x2fe3e98433009a 0xfb43e980ed0fb1)) (q (w 0x4ee0e08b1081db 0x4ec0adcb4502d5 0x1da43c980ed02bb 0x2fc36980d100de) (w 0x2fe036804d07da 0x34648683971491 0x4fc38e84750cf1 0x1b448c80ed8266))) (q (q (w 0x5e602687d30866 0x1b404d80ed02d5 0x110a076c04d0fa6 0x13fc18081870efe) (w 0x2a5c15d81bb0256 0x8e40b5890304f6 0x2444076826d0146 0x162405f87cf02f2)) (q (w 0x1f4c219806d009a 0x3c41e5813c8147 0x1f6c32089e313ca 0x11dc0a587e30946) (w 0xaec09586f9030e 0x240c04780b904f6 0x5643e5876302d6 0x1f4c219806d009a))))) (q (q (q (q (w 0x124a05fc3ed1222 0x13405f826d082a 0x1c74095854881db 0x5140a3813f150e) (w 0x1f4c02687cd0266 0x3ac09e89e482f3 0x2b2c1e380f9031b 0xdf4490863d07e2)) (q (w 0x52c25f884d0cae 0x1be40c3840f08ee 0xa1c043812b0da6 0x5643e58763003a) (w 0x1bc3e98433009a 0xe140c68640803b 0x11dc3f1884d0946 0x1b4c05286f9007a))) (q (q (w 0x1d8c0a5816f02da 0x1f4c21981590f96 0x1b40b5806f0f9e 0xfa44f14087809a) (w 0x1c7425286f908ee 0x5cc1bb40a58fa6 0x21c38e84a5014a 0x1f3c0bc816b003a)) (q (w 0x10cc036804d01da 0x7648887930fa6 0x743ec80bf01f5 0x4c40128514810f) (w 0x4fc38e87db14be 0x743ec80870266 0x1f4c219804d1222 0x11641f68148803b)))) (q (q (q (w 0x13409f871d04da 0xaac4d587da810f 0xdec1de87af160a 0x1be455389ad004a) (w 0x297c25e8477080a 0x21c3e780d10fb2 0x193c46b866f0cae 0x4fc38e84a50932)) (q (w 0x1b4026813304da 0x9600e87d30866 0x1f4c3ed815f07f9 0x234369840f00de) (w 0x1f4c21987cf009a 0x1b402680251232 0x134012816b003a 0x7605187e100da))) (q (q (w 0x2d14012c0310525 0x7600e87de80db 0x4cc09f8a9d0e39 0xf142234087809a) (w 0xe540b284008147 0x51416782bc814b 0x42c47040bf8222 0x743e8804d0222)) (q (w 0x1f84162895481a3 0x2143e740ed8df2 0x13dc5e380b510f2 0x2ff42cf87dd04de) (w 0x7240d484a301da 0x9f43f187d30462 0x8bc4c887df15f2 0xd7448881f50456))))))) (q (q (q (q (q (q (w 0x444085810302ce 0x1f4403487cd0226 0x1f6a042c04d003a 0x1b4c3e984a30a02) (w 0x24440378913011a 0x2140268805009a 0x128c1bb40ed8fc6 0x8842ec83ed0fa6)) (q (w 0x1e4c15e82cf02d6 0x1f8c07683690166 0x743e8806902b2 0x280a042c085009a) (w 0x1f4c4e28405077a 0x4fc1ca80a50e3a 0x794488813304da 0x13400e87d1010a))) (q (q (w 0x1f941938186814b 0x18bc189820f016a 0x3440fa874d128e 0x244c052816b0206) (w 0x2140f289110f9e 0x296026801d0fa2 0x1f2c3b1815f007d 0x52c3ed80a502b2)) (q (w 0x3b6026816f0da6 0x1bc04689e10da5 0x3b438e87db014a 0x2140f289110fa6) (w 0x3e6026801d0fa2 0x8bc3f183810391 0xc4c3ee83151322 0x3440c381f50752)))) (q (q (q (w 0x3e40b581110206 0x1f4c076871d094a 0x2140f289110fb6 0x294026801d0fa2) (w 0x136c0f480cc81a3 0x263454087dd0fb2 0x280c3278471081a 0xf142ff86d3010e)) (q (w 0x2140f2891116e6 0x9b409980a507da 0x1c74252801d0fa2 0x13406887d3027e) (w 0x10cc24e401d8fb6 0x4c0068c0a809b 0x2d0c11b839e801b 0x2160948717151a))) (q (q (w 0x39c272892d01e9 0xa2c39e82bb0362 0x1b5c0378608810f 0xd8450740a58d9a) (w 0x346371850d019b 0x72076c43308c1 0x41c24740f5892a 0xeb427640f9962a)) (q (w 0x63c29440fb941e 0x128c25d41078316 0x1b604e806c8253 0x2bba04ec3c51439) (w 0xc8c3b841318522 0x11542d141498642 0xa4114415f8b3a 0x12d450040298456))))) (q (q (q (q (w 0x20c425881799342 0x5c439288290462 0x1d1c0bb86db0836 0x23ec537418d8672) (w 0x1dc40f7859d147a 0x15b441789f705d6 0x151c4c38a6509ee 0x197432c85c111ee)) (q (w 0x1fac29684b11402 0x20c4265834f0836 0x5c439284c91052 0xce43a381770db6) (w 0x15420c6c7b7031a 0x1b6c0c688310112 0x1d1c0b881770e4a 0x20a45de87b70672))) (q (q (w 0xfe42784089905a 0x14440db822d0ab6 0x2eea0c6c7710bde 0xfe4115419f85d6) (w 0x17bc0c689d303de 0x636417850d09da 0x167c5088a6f033e 0x67e417850d0fd6)) (q (w 0xa54547818d149d 0x63641787eb0b32 0x2db4342866707fd 0x2b9c22781a9058e) (w 0x67c0c688a714de 0x13bc41287b70fd6 0x224415882f0a1a 0x136c04f899e831b)))) (q (q (q (w 0x1abc46a80770256 0x52448d82c10b1e 0x20ac1158589177a 0xfe407d419f8112) (w 0x67c27b855b09da 0x20ac3f5822b15be 0x9545dd40fb8112 0x20ac3db882101f6)) (q (w 0x9545de40fb8112 0x223a0cfc0891056 0x246c1608b750946 0x27aa0bdc58902f6) (w 0x1c0425586af11aa 0xb0417487250b1e 0xc1c410891b02f6 0x2db43b884f7177a))) (q (q (w 0x3ec0f7819f07a2 0x224415818d1836 0x2dbc1a740fb9062 0x5445b681e303ba) (w 0x5ee12a858903de 0xa421d81a316d9 0x20ac0bd818d84aa 0x5ee07d8bbd0112)) (q (w 0x2c6c1788149069d 0x63412a882503de 0x20ac0bd882f177a 0x22626480fb0112) (w 0x3ee5fe8ae7114d 0x29da044c0890995 0xba448d41499312 0x1f1c4778bf482f7)))))) (q (q (q (q (q (w 0x63638d87c50f92 0x67e194832716b1 0x11dc25f88f11595 0x72625b86548377) (w 0x78e18d831d0b6d 0x17ec48082910575 0x3d20f5c1b31096 0xc8c0de8221865a)) (q (w 0x10cc051423783d6 0x206441d83830956 0x5ac48c882b00de 0x21ac43180f506d2) (w 0xc8c194872f046e 0x21bc0df885b03d6 0x83431c80f48147 0x6f40f78313055e))) (q (q (w 0x5ac07a41eb8146 0xaec18982d7044a 0x212c0f585fb1202 0x188a051c0a30366) (w 0xd3a0a0c1410286 0x620a1c3eb043e 0x1c4c15d41eb85c2 0xcb407a81eb0032)) (q (w 0x28e0df81bd0146 0x83c480420d857a 0x8de14882290906 0x83448681eb01e9) (w 0xb741918900841b 0x2a5c57e42398522 0x24041078209044e 0x826148820d0146)))) (q (q (q (w 0x822052c3c50149 0x2ac11c80f50d3e 0xf22104c20d0ffe 0x4cc43183c5098a) (w 0x24cc0b5881910b6 0x9ec311809908e6 0x20ec219820d04e2 0x28c43583691056)) (q (w 0x188a107c0a3057e 0x83413d830b12da 0x28c07a820f057e 0x2d545418018841b) (w 0x83415f827b04ea 0x28c42587ff0412 0x82659a89328147 0x188a106c2dd01e9))) (q (q (w 0x28c084810f128a 0x77e48081df041a 0x2e64117808304dd 0x42407a420d83ea) (w 0x144189420f8146 0x9c10781a103ea 0xa4405182b10ffe 0x69410641a185ae)) (q (w 0x8bc29d80f4841f 0x77c16b81a1041e 0x68605182b30ffe 0x5a40a080511865) (w 0x37411b81930626 0x28c15882b31096 0x1460d081ef0352 0x8bc15a82210625))))) (q (q (q (q (w 0x3d206ec0a30326 0xfac31180dd0126 0x376051819300a2 0xc1415c81bf0091) (w 0x28c0c9801901ba 0xc1c06ec86d00a2 0x1441128a748283 0x5a605187ff03ea)) (q (w 0x9d40c9cb5501e9 0x212c11682b904f6 0x1443ff81f50a76 0x5a606e81690146) (w 0x6f4311814301e9 0x7d429d814102d2 0x37405180510ffe 0x50c14b890081bb))) (q (q (w 0x188c15c81b317d6 0x18e405187ff1612 0x89a0a0c05101ba 0x17ec5aa89f70606) (w 0xb401382b904ea 0x1ffc31c81410016 0x37402880a31096 0x50424480f48283)) (q (w 0x50602880a30ffe 0xc4c364829717d5 0x37402880a3056a 0x24c4998009065a) (w 0x24c117814103ea 0x8a20b4c14103ea 0x4442587ff0326 0x9d40b4814103ea)))) (q (q (q (w 0x3d20c9c0510572 0xdec53141a182d2 0x19b43bd84e91032 0x77e2ef85e10c96) (w 0x298c43d84631535 0x58403c881900a6 0x20ec37384c503be 0x94c431813300b2)) (q (w 0xc4c435872f0446 0xc842c08597179e 0x18e45f5886f1202 0x6fc0d9885b0342) (w 0x1d4c0c981b1056a 0x50400481f502d2 0x28c073805101ba 0x258c00c40519096))) (q (q (w 0x10cc05d405985ae 0x154c0be4079959a 0x44c3178aab134a 0x6cc1c740a38126) (w 0x269c02b8b028177 0x7d458540dd813e 0x29e400480dd1166 0x3760d2809f05b6)) (q (w 0xd541ac85230ff1 0x5a619c80388283 0x281a0becb4f103d 0x64e52a82b103c2) (w 0x1aac31c8b2d0655 0xac44a782750326 0x118c20588be8327 0x18e4596812d0232))))))))) (q (q (q (q (q (q (q (q (w 0xad413a827b0d56 0x64c158894f004e 0xac44d48a06804f 0x2e62013c0270233) (w 0xac413a804503c2 0x3e40c24193856a 0x25c00a80fb041a 0x2342041c0830126)) (q (w 0x11428d836f0772 0x61615880f984ea 0x8a4125894f0d55 0x9d40c98083030a) (w 0x9c0fa82b50562 0x92c35540838126 0x61613a82590452 0x64e0b3802701e9))) (q (q (w 0x8ba050c27b0141 0xad405081a1861a 0x10c3bb40a18326 0x2860508a3f04f6) (w 0x64c05082b50341 0x64e229844c8143 0x2d541138303069d 0x77e1588a068343)) (q (w 0x77c4d4840b01f1 0x41408782b501a6 0xac4050802f022a 0x3b61c180ec81a7) (w 0x28408780d301e9 0x34e0fa81848143 0x416229836b07b1 0x9d407d8a2901e9)))) (q (q (q (w 0x284158894f01a6 0x11440ab4115856a 0xca403384910326 0x4540a381010226) (w 0x146435585170142 0x9d4158894f008a 0x61621083ce82af 0x61c02e825d016e)) (q (w 0x51c080827502ce 0x28a4080803b06e6 0x45400482b501a6 0x146435580a103e6) (w 0x9d407d894f008a 0x1e720c9c1570562 0x1e6c3d287a30a3e 0xccc00e41df8f52))) (q (q (w 0x64c0328186841b 0x145c08081570922 0x44c15a80d31452 0x146435580a1022a) (w 0x9d407d894f008a 0x83425741578562 0xb7c08a41938eb2 0x28415a80d31452)) (q (w 0xac413a80fb129e 0xca4033810481a7 0x2dc0c2805c81f7 0x51c12e808100ca) (w 0x7cc00481010076 0x3ec06982750d56 0x55c2d083d906e6 0x9d402285190d56))))) (q (q (q (q (w 0x4540a382b1129e 0x10c10640818142 0x34e0fa822e8087 0x10c0ef40fb812a) (w 0xad405080fb0226 0x1bd2082c27101ce 0x44c0828043095e 0xad405080fb0202)) (q (w 0x1e6c03c879c820b 0xe340c9820d0f52 0xcac03cc26b02de 0x13c1e6853d042e) (w 0x61a027c1f3077a 0x84403380651446 0x61c03c80b680cb 0x1741de80090076))) (q (q (w 0xca4027403b828e 0x2540a3806500ba 0xc8c027406783e6 0x1741fb80670076) (w 0x135c35581f300ca 0x13d42778a0906f6 0x9d404a80fb020a 0x4040898081056a)) (q (w 0xee26480a1028e 0xad4158839b01f1 0x28408980810012 0x77a027c4c90232) (w 0x13241cd8193041a 0x404089800901ce 0xad4050803b009e 0x24c117403b84e2)))) (q (q (q (w 0xad401d804f83ea 0x64c192403b8142 0x78407c40658f36 0x1140418933044e) (w 0x20415a82b104ea 0x152033c0a103ea 0x9c0d080810966 0x28400a894f0076)) (q (w 0x9ec13a82b1056a 0x1e6231892e804f 0x9e01d802701e9 0x20617285190089) (w 0x20415e825f0e25 0x9c13a86ab05ca 0xe841d185468103 0x1ce07980728107))) (q (q (w 0x24240fa8b1d1231 0x27c1c98395152a 0x2844e580888143 0x7414e81750e06) (w 0x10144e2837b0662 0x2ea459c40a1935a 0x118205bc02f03ea 0x2e5c32b84330c7a)) (q (w 0x275452d84a5097a 0x2dc58b810b0112 0x27c58c80e7005e 0xa740ba817106f6) (w 0x3e6198801d0072 0x24340a28b47162d 0x27c58c80f902d6 0x2844d68405138a)))))) (q (q (q (q (q (w 0xbc41a740a18072 0x3e6115838f03de 0x18bc12a8a7d0849 0x2c5c08d8945079a) (w 0xa4a082c09f1632 0x27c0828009005e 0x2ee2082c17502ee 0x27c1168947122e)) (q (w 0x1c0c0398840822b 0x1cc39841198e4e 0x464582870d10e6 0x5c4524838d06f6) (w 0x39c198801d02ea 0xa7408580890022 0x7414e83bd020a 0x1b458b40738662))) (q (q (w 0x1cc0b5890d028a 0xe4050809f1632 0x207c4cb820280e7 0x205c40c82310143) (w 0x203c1eb857e820b 0x1a740448a410882 0xc6c1a785e500d2 0x23dc46e83bb062a)) (q (w 0x8f432b86590c7a 0x265c05084bd0482 0x204440b8105103e 0x5c439186d90ed6) (w 0xbbc40c81750dfe 0x742c4829d02ee 0xfec44940a18662 0x28440e89810596)))) (q (q (q (w 0x5d437f817705de 0x522050c331003a 0x41640f8b6d09ee 0xbfc08241198646) (w 0x260416581191236 0x1bfc0b88723103a 0x7412a829d02ea 0x203a082c0a10662)) (q (w 0x2e1440d80f30c82 0xe3c48d80690112 0x204c08289971636 0xa740ba86ff02e2) (w 0x284198801d04aa 0x1eaa039c03900e6 0x156428c852b04ca 0x2860bf83150ab6))) (q (q (w 0x1eac16584870291 0x14ac2ab84f70a32 0x12f432c88f70b5a 0xc540bf80a1080a) (w 0xa7419b82990dea 0x2862588331003a 0x1c6405082ed069d 0x7419b829d02e2)) (q (w 0xb2c07240a18662 0x5c438c82990dea 0x1eb4198801d053a 0xdc09240e5866e) (w 0xa8c01bc00104e6 0x18ac27284e30556 0x198c32b85d510fa 0x11c40428a7707aa))))) (q (q (q (q (w 0x167c2d084f70aa6 0x216258856d0aea 0xaa4298803709d1 0x10cc21682a7053e) (w 0x23dc2188567130e 0x19642ea887d12c2 0x12c453b86630cae 0xf3406f4037898a)) (q (w 0x11ac0b3810b07fe 0x18041bd89b7084e 0x13dc2a981f114d2 0x11dc2d1841d0996) (w 0x1e74042803708e2 0x1ea41db87a3098a 0xd3413087870992 0x1eac02a80a104b6))) (q (q (w 0x1e843ad87ad01ca 0x1bd43cb879f0f2a 0x1c640bb86cf0532 0xcc400e829d02e2) (w 0x1cc19b87990f4a 0x9415f40378072 0x28fc3ae88b5061e 0xe43c88147028a)) (q (w 0x26c09788b4804b 0x3f43d5407382d6 0x2db402283150f4e 0x6940d181dd0626) (w 0x27bc0e389c7056a 0x1e943d487ad0362 0xd2403240858f46 0x1e743d483130572)))) (q (q (q (w 0x16c042810101ce 0x42445a81130b62 0x196039810f147e 0x9c401d8ad11581) (w 0x4043cd86f500ca 0x131403980e70226 0x1e743d287a90f46 0x74169806a80cb)) (q (w 0x1e6c37a80190f56 0x22cc07381010076 0x9ec0ca88b50f12 0x244353403b8f2e) (w 0x7421982d31382 0x1ae3d487ad0502 0x1e9c11a841b0981 0x87425188c10326))) (q (q (w 0x5c0c3813504ce 0x7403587ab05b6 0x1e6c3ce87ad0f42 0x7ac36786f503ca) (w 0xafc3ae808f03b2 0x1e943c4816b0576 0x194250803b0b2a 0x5e3d687a90f3a)) (q (w 0x1ae0b880d50e31 0x39c03581930ea9 0x1e6c2ca86f5002e 0x194250803b03ca) (w 0x943d687a90f3a 0xdc01c87910f32 0x960ba820c802f 0x2f241c682030f91))))))) (q (q (q (q (q (q (w 0xd3c118860f0f86 0xc1401dc7c102e2 0x2f2434a406584f2 0x2b9420b87c300d7) (w 0x12c40bb86d1062a 0xd3a039c1710e36 0x1f24039831303ee 0x1f04008820d00ca)) (q (w 0x1ce1a482ec80cb 0x1742032c20d00ca 0x441a7803b03ee 0xee18f87c48023) (w 0x4418a87c90962 0x1bdc03287c7090e 0x1cc0b8871b004a 0x83401c8043006e))) (q (q (w 0x1ac3684011802e 0x5c438d84b102ee 0x1f1c1f0803a80cb 0x12c403284571636) (w 0xc54572834b0f92 0x1f0410681710e36 0x1ae243831e8077 0x2a3403c8553116d)) (q (w 0xc4a03cc5a10b3e 0x160414782c70372 0x2c8403587c700f2 0x9840e287c50992) (w 0x19422b841f0c1e 0x1bdc3d987bd0f92 0xd3c3e08095004a 0x83403987890076)))) (q (q (q (w 0x1d843c480250236 0x1ae25887c880cb 0x5dc3688bc902f1 0x6e41478312810b) (w 0x11c41f084050b42 0x1ac3c48a77097a 0x60c57c8078811f 0x107c0dc83ff0626)) (q (w 0x1e62c080788123 0x277c50b86310b4d 0x10f403c87c707c2 0x23dc0488405058e) (w 0x2c843df808f0cb2 0x183c13081c50992 0xc740428457083e 0x8c403287c90636))) (q (q (w 0x1ef43e0803b069e 0x1cc3af87b10f66 0x943c4811b012a 0x5c438d876100d6) (w 0x10c3da8011041a 0x4601c8037002e 0x11dc3dc81db0f89 0x5ac07381110f6e)) (q (w 0x9437b80110136 0x8340b8871b0f6a 0xe400b8043006e 0x1f140ce87b68023) (w 0x5c438d87bd095a 0x5940b187b9041a 0x1bdc0088133158a 0x5c01280430f6a))))) (q (q (q (q (w 0x2792008c0370072 0x11dc21986410c06 0x29f40518b06802f 0x18bc54a89c5016a) (w 0x1d8408a81f5016e 0x21dc56289190216 0x1ef408e80170112 0x13243e28219119a)) (q (w 0x443dc87c90946 0x5e01b80390f6a 0x40c43b8b1102b5 0x24340368ac4804b) (w 0x263c137403b9232 0x264457c88a70626 0x4540fa85a1152a 0x6345df80ff025a))) (q (q (w 0x1ebc38d8319004a 0x4ac0b9816d16e2 0x1ef400b86f702ea 0x58c3e48219119a) (w 0xe400887b50076 0x6f45a24017806e 0x165c02280ce804b 0x24cc58582b3030e)) (q (w 0x43c0a381f501f6 0x5c60081010226 0x4401c809f1632 0x2d0c22788a28077) (w 0xc2c60740438b3e 0x61c0de84730256 0x24340a2813f162e 0x2c6400b803b1232)))) (q (q (q (w 0xee0088039013e 0x1164878b1501b9 0x2c6406e80430a41 0x29e4004894f013e) (w 0x3072021c01905c2 0x6e423684f310f6 0x10c49981bf00b6 0x3dc02281130202)) (q (w 0x64170894f14f2 0x27c00b803b129a 0x14a01dc0110072 0x8b2021c0571266) (w 0x24cc0df81b9016a 0x2d0c2d180ce808b 0x2c2c05a82b3154e 0x16c402d88fb045e))) (q (q (w 0x44c6008043008a 0x10e04f8b19021e 0x24645be81bd1621 0xe401d8043013e) (w 0x2c5a01dc0170022 0x5c3f38145004a 0x5ac01d80390022 0x8fc06140258072)) (q (w 0x19ac30e8979068e 0x155c27b84e50ce6 0x85455884331032 0xec440f880f03f2) (w 0xa442628723003a 0x206c18a819f071e 0x6cc11182250626 0x204c40880370362)))))) (q (q (q (q (q (w 0x5c1b4880d0ed6 0xb0401c808d0db2 0xafc01d8011102e 0x9ec4a888ed102a) (w 0x2643b680b9028a 0x4401c803b004a 0x4401c890d002e 0x1db448280d2804b)) (q (w 0x5c012810f0212 0xec01c80110432 0x11ec2d0881c806f 0x4c4209404388e2) (w 0x21c31f84f70862 0xa5c25580431596 0x203c1d888e50866 0x207c40b898f098a))) (q (q (w 0x6cc15a82b30626 0x24cc40d8815006e 0x1bfc482814703ea 0x43c08481010eda) (w 0xda4406802501ce 0x4410c80170076 0x13ec13940118072 0x84219842d0786)) (q (w 0x126424d84e509d2 0x178c46b887d02c2 0x12ac1dd86c10d6a 0x4cc1f284c50e46) (w 0xc4c2b6881b101e 0xec41908059102e 0x6fc0d98639102a 0x20443cc8819103e)))) (q (q (q (w 0x3d40d880770676 0x255a00bc01102b2 0x2c2a012c12d0856 0x942908a9b091a) (w 0xb40df822304a6 0x1545f585810032 0x6b4190834f0032 0x9607a82b300ee)) (q (w 0x6436481bf00a9 0x1dc19d80c9004a 0x5c008815901ea 0x39c01682b50566) (w 0x7740df817e802f 0xc8400c851d0d92 0x1dc19d80170626 0xad4008815901ea))) (q (q (w 0x9618380178566 0x9a43b380b50371 0x81c3cc87970416 0x941a781d7043e) (w 0xcec01682b3002e 0x440ac80f500ee 0x3d457a8018802f 0x62012c01102b2)) (q (w 0x440ac80f5004e 0xb400b8024805b 0x5e008815900c2 0x96008815900c1) (w 0xaf415d828f0d91 0x641708bef162a 0x18e40d985fa805b 0xb201bc2bd0576))))) (q (q (q (q (w 0x3d4012801700ee 0xcec4be801102b2 0x46008815901ea 0x5e20183e30801) (w 0x2bd4012c0270579 0x9415c402d85c2 0xe628c855a804b 0xee04c810f02d5)) (q (w 0xada021c07701e9 0x2c0e84045828e 0x1565b9801080a7 0x4202bc9e10021) (w 0x22440084059888e 0x196005812e80b7 0x29ba035c0cb0021 0xcbc008406d86c2))) (q (q (w 0x1de280801080e7 0x4203cc72101e9 0x28bc1d940859762 0x360d7800c810f) (w 0x2047c4b91535 0x162402440018006 0x1260a282ce8007 0xe02000c0050001)) (q (w 0x27401f40058946 0x27b42fe82b8807f 0x6417085891652 0x288c54183210123) (w 0x6fc01640958032 0xb400c409b8032 0x2bb4238808e805b 0x18b400d83670a5a)))) (q (q (q (w 0x50c0c888df0c46 0x16041a7823104a6 0xb844b186c9052e 0xb40de80190136) (w 0x13dc43c401b8656 0x6041c6812d0b46 0x24404a85970462 0x14401b86390366)) (q (w 0x1624594832b03ea 0xb8401280110036 0xd2c04a40378032 0x7d403381b30626) (w 0x641708025121a 0x1b2200dc01b028e 0x258c01b801b12ea 0x6e00c82e1004a))) (q (q (w 0xcac0d982530129 0x6c00c82e1004a 0xb40df832a8037 0x2bc2ae401b8036) (w 0xdb4179850f0a82 0xb600c801b05c2 0x2ca412a80bb1235 0xb84012801b0b12)) (q (w 0x44c07040378032 0x167c016844f0922 0xdc04388a1025a 0x2f40f380810576) (w 0xb842c48b29004a 0x1c0a00cc01b0032 0x12f423b89b10946 0x18200dc459097e)))))))) (q (q (q (q (w 0x2102016c0f50032 0x21bc0be803796f2 0x842d74067903e 0x307c56b83f48103) (w 0x23e1428464810f 0xe203eca1900f9 0x1a407a403984a2 0x7ec10d85f48123)) (q (w 0x26840108139026e 0x170456785ff0a4e 0x197449088d70cf6 0xbbc29689fd0cae) (w 0x12c41f686d50dce 0x24845804095878a 0xbbc4fe8657012a 0x25625883ed0dce))) (q (q (w 0x2b3c01085cd00fd 0x4dc32b892107e2 0xf1450184bd0272 0x169c2af86e880ff) (w 0x19ec47b84970a46 0xf1432b865911ae 0x276034891a8137 0xe423b838f0db6)) (q (w 0x14ac04d899f0976 0x1b1403f84050ab2 0x18419c825502ea 0x6436883370b9e) (w 0xfb436586d50dc2 0x1ba201cc0950962 0x84c37140618866 0x2562aa8a2509ee)))) (q (q (q (w 0x10141738ad501a1 0x1ad455986eb012a 0x125c2e388d70a56 0xfb437484c90866) (w 0x28c204ac6db078a 0x1b6c04a86e700c2 0xb445e86cf06d2 0x1b4c18c84ab041a)) (q (w 0x7540e684e480c3 0x23041f389d2812b 0x28624587c08137 0xcd2051c3ed0021) (w 0x189204bc009012e 0x1a8a057c109021e 0x5c1bc40b58ada 0xb6200bc3931656))) (q (w 0x1324205839b005e 0x1bd40da87aa816f 0x2acc3d540b98e32 0x1e9c46b850d0d6a) (w 0xf142558a31092e 0x2ee3d287191276 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,126456119214201),(2,69820078277728850099691580),(3,14794586003383372562438),(6,8412526041763293757582),(8,78),(9,1026919682631073931),(11,571993285735001815661434486886),(12,1581239),(13,193524247748688),(14,1572928),(17,127242025229758921382625287),(18,136901547188390),(19,136901480046743),(20,8486322025807343861928),(22,158),(27,8322146379),(28,477888381105830866381948821520),(29,824254949747802247),(31,264946977058585757371297136657),(33,1974430),(34,87421577379868),(35,124824321182498850242396171),(36,968374536407081115),(37,136904701386921),(38,12765664862997775466522),(39,96218408804491),(40,131953677688944),(41,1035946124077547667),(42,481935189854076945),(43,481935189854003214),(44,3394610782213591580686),(45,544992733274775569),(47,16616688715103144019930474951534026758),(48,475412501027260105832150573072),(50,1035928531287326867),(51,1504334230762520590),(52,14429921439),(53,50582501072910),(54,8560329705974532849870),(57,4169292949821113638926),(59,481935743770566670),(60,7084337946058881679494),(62,3800443658184010883086),(63,145656141010010557112170509976106176847888),(64,117570655692437422308712458),(65,1657386792527667271),(66,463919145969909782),(67,264948790447315183715521740814),(68,14362787926),(69,8523364137141049614495),(71,1000293334364073784938147889181),(72,14429978809),(74,1612345298024603689),(75,1035941725963935883),(77,1121528813870227632),(78,8892299023563378516127),(80,1035927977571672118),(81,207),(82,3225274543752966592563240613109839),(84,386607293668238145668766643469147292467217),(85,7158165463547801419914),(87,6752224489090489335836),(88,37783101318056363772248104),(89,118209849516179),(90,1711502556964544572),(91,8523359645636050116774),(92,41209597394886663501059769785800728622),(93,317181550958218483504517947934630094577710),(95,7932928714642528886919),(97,61479127529774408629065690526653890578),(98,873798944769171609),(99,116560246309013),(101,414374601393577998),(102,8560329705974331457736),(103,1117019163707261062),(113,563013731203350588),(118,103367400792108542871592982),(122,1573022),(123,68915892971990466314748043),(124,75264044855599774532173966),(131,199018785882147),(134,1040455772025577647),(139,1049442628838744233),(148,193522435842136),(149,1515673),(152,136904768463029),(157,8523183983808495141006),(158,163418362162067680691423887366),(160,24294293571),(164,4612231011162810417181),(168,9150670554525783654568),(169,85837127663793350608363532),(173,788221204926480526),(174,1040427731861553294),(175,75264192533143952200892568),(180,1294391),(189,8892199941622327533721),(196,80273610948643),(201,963875885051740249),(203,124804368777350),(205,14905419600110310195234),(207,8412566574709897232541),(221,4243161012353412309014),(228,264950301641537241042660229199),(231,7302553858654636807934968194465862),(237,4243161012903637917718),(241,117270416639030957860732957),(246,1342130966160048171),(254,30225396227355194209665034),(255,8486470661086043586694),(258,58034896418086111723847830),(260,8523413676186657964167),(262,1572911),(281,555387347823282905212107462991795080863752),(289,309519165923766788373600247825),(292,96218878451854),(305,163424407602926079720237907974),(323,101167351849095),(332,12215238809),(362,84628054252211733247762454),(369,3712121717019055393730459348320342),(371,16711819465),(375,131955220938833),(376,75264044855604722401665196),(378,1585403422101930128),(383,1116994424628682904),(388,25577393810344079191474197003519500690074068238353),(395,7932924206644854997131),(410,8486322025255373201542),(414,1751935443043467294),(416,7416487435122425118868),(417,1558358729090105370),(418,98967590600810),(429,14020606428655479636028),(434,108208048433037489554079782),(436,118209782341791),(453,194620672491619),(454,1278045),(455,8412584596255299461288),(456,9150666051479267893455),(461,8523413693231168536710),(462,111829881547431942942285874),(466,1116992773347090489),(467,963152110539021030930667094022),(471,109412398870107956041179215),(487,13826097355),(488,132506654736553),(491,34760011924705551545983001),(493,12323505955181630636046),(494,1121523314097250473),(503,26599578134329822517215302),(516,47834058006550),(526,1121515068766822581),(540,109413756493959),(541,8597218666330316988586),(545,824258249020907674),(546,14429577351),(548,100952906816085069752877070),(549,15052993573043099418649),(564,98967590600818),(567,69521167673662056447795350),(576,1040449175492542598),(611,7158165463547868733599),(612,227),(614,29922832695026112912244742),(616,2535581007851665260734022372622370),(617,297140974714950986839901093940),(621,1085463728873529489),(644,13282196222757367775272),(645,13282196226605859799080),(649,1121523315976626377),(663,960675626661731354803788120098),(669,7158160953350030549130),(671,74962256293718159898493070),(703,13724918087124272185396),(709,124806650757288),(714,100617260621977),(727,14351864145614343323654),(729,14499438098204019736582),(731,14315123789751604543522),(732,14942159955973048975366),(733,15089733908562725388294),(734,15089887040847405711394),(736,3481969),(739,37782916774058281973399612),(741,14647165183078376472610),(743,100067236249616),(744,846776247157735571),(745,3547409),(746,3547417),(748,7932924197847889485967),(749,3547421),(755,9187564043776405405867),(756,1801475038944542750),(757,128452353245149422426865676),(758,3187043),(759,8892294512816187367510),(760,30225064158939170161885194),(763,3350827),(766,1026919682631073959),(767,12765628834750780792858),(773,3547447),(776,1085473625216540847),(777,14942313105852063088706),(779,1035908187906162790),(782,3547457),(783,80273610948722),(784,2028448957264014187361744988487686),(788,15052993570294320398402),(790,80273610948714),(795,3481935),(796,106115221545133),(800,4243165518152600313878),(802,3514711),(804,4169378540207890579470),(816,118209178165313),(822,3449191),(823,3481959),(828,409875950105501722),(829,3383659),(830,3416427),(832,32342381650910976496189482),(838,508966138500808783),(843,3449203),(889,684627416971264024),(894,3122240455364105195389349438561857214248787978),(925,1040455771153162409),(926,103916131229862),(928,1612416770911297634),(932,968374535870070918),(935,9187527987483609186358),(936,113259362271313),(940,105564794454040),(942,783706608773414958),(944,819735405792378934),(946,824254950418817166),(950,927821796849270862),(953,106696854247001263256059992),(954,80273610948698),(961,103371644007161887487352878),(965,508966138500841551),(967,98967590600828),(1027,64986920911189875035816070),(1084,508963938672173104),(1087,105565331357724),(1088,7932924197847889428614),(1090,3449209),(1092,12886392922),(1108,131951865233501),(1113,968374535870169230),(1116,12886392956),(1117,824246153117778006),(1118,105565331259408),(1121,1044962122311065775),(1126,6715330993791345016878),(1127,5866722219609308495918),(1129,37783396492987539472703513),(1130,3514721),(1131,3383643),(1135,80273610948732),(1140,3449175),(1142,1040432131183337622),(1146,3394597274163891191830),(1147,3416445),(1150,14315123807345938333762),(1156,87421577379930),(1157,788217356300238987),(1158,96217938968715),(1160,12886393006),(1162,132506721951920),(1164,932341340804694166),(1165,1085473625686343855),(1168,3383631),(1169,284758551601733291994249576486),(1170,309521584070553915114385768496),(1171,27808651550416138681237526),(1172,34760011924706101771681818),(1174,2941271),(1177,1040432130981970062),(1178,2028466290842674116885172300431366),(1179,126450683011155),(1181,783712101432008750),(1186,96768768598155),(1191,16711983288),(1192,101167351980179),(1195,8855414550312466382990),(1200,3383667),(1202,1085469226834428073),(1203,12322888955985366491143),(1204,1026919682966642856),(1207,136905573728361),(1208,85837127803408787347546131),(1218,87421510336535),(1222,3481963),(1223,103915594293390),(1224,96218677321870),(1228,119310837670039),(1232,13577366650333239574576),(1246,1035911484024758359),(1254,84629271881429188815798289),(1265,414381199403401290),(1266,414381199403401242),(1267,14020642506380766003260),(1268,396360752975921222),(1274,9187577559523492823249),(1278,193521630543951),(1280,193521630543889),(1281,409871551522119706),(1282,414379550068850710),(1289,132506654875817),(1304,309519165923766794971811274812),(1311,6752292044734167334958),(1318,13577366650333239771216),(1320,7932919694248597602358),(1321,117657945587801),(1331,118761684885575),(1336,28790456408),(1346,563009332955283485),(1348,136905573728345),(1350,9187505488733838868674),(1351,136905372664009),(1355,100616455241875),(1356,74957828552649239712948246),(1358,409875949568630810),(1369,14020088512500852293692),(1376,34760233285634986286137366),(1377,84628054112583101765001223),(1378,819742553758810166),(1383,12322906976431257542726),(1388,1121528813870399686),(1393,106115220611121),(1398,508966137426739217),(1400,563013731001794589),(1408,12322906976431257542670),(1410,34760011924705551143452694),(1412,873796744135131270),(1416,6457112614357355839622),(1419,7158124910807975280774),(1420,113812541137055),(1421,136905372336297),(1422,968361341193633882),(1423,8523413684433464967302),(1427,118210788769938),(1429,125908511481958),(1432,32342566145363964701524006),(1435,74959009283906837427200087),(1452,8412526042313250930856),(1455,117657945710681),(1462,132506721845420),(1466,136353804386393),(1467,968365739173101703),(1471,824256600088952967),(1476,100061799997494),(1483,83570534850647),(1489,128104850071694),(1490,532372856252041408883350126726),(1494,87421509361679),(1497,482831375739051382383747317786),(1505,940909389972882971943957397558),(1506,74960522106096258035064984),(1518,16175112368),(1519,1035941172315086919),(1532,1002755310541218761608228102150),(1533,82209907568657337390530567),(1535,58639691477383589835980938),(1551,13355924648408021327914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872411 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xe6c015802f02b5 0x1f1205ec1bf021a 0x1ea2064c01d0662 0x24404540d1841a) (w 0x23b414489688117 0xac017873b045a 0x22c1cd84390412 0x6fc08688c309ae)) (q (w 0x32426480d10057 0x22e00883ed005a 0xae00883ed0055 0x1e9c5478b750171) (w 0x2ec518806d019a 0x1e6c21983ed0f4a 0x1b649d87190956 0x22c015801d0256))) (q (q (w 0x2e6008820d005a 0x16541b780c70681 0x1b406684ed0202 0x1e6c21980b90176) (w 0xac00e801107da 0x1b6106802d0116 0x83438c84ab00ed 0x1bc2ec86cf0f4a)) (q (w 0x2cc15e81c30e92 0xac03680910226 0x1b6264820d005a 0x1bc04680771179) (w 0x24443e0887f0956 0x1b400e8331005a 0x1b4016891102ba 0x7d4403839a8167)))) (q (q (q (w 0xbe27a822f005e 0x2e63e383a51249 0x2ee276899902bd 0x2e405d80050e9d) (w 0x40c3b089450462 0xc6425584dd0216 0x6dc0e087c110fe 0x13240598167005e)) (q (w 0x7419887b30116 0x2444016801107da 0x1ad45e1400580da 0xdec3e188d715b2) (w 0x10cc4938a31092e 0x2cc07380050112 0xc643e084c9078a 0x22c036887f0956))) (q (q (w 0x1600e83310022 0x22f4251803f0f81 0x443af87b102de 0x52c00e8331005a) (w 0xaa045c00500db 0xf1c09e402b8992 0x278c4f280eb01e2 0x278a059c4330c82)) (q (w 0x8343cd84330326 0x1b3a05cc011078a 0x22cc0b7806f00d6 0x1e941e287a90172) (w 0x4fc0b6820d0022 0x64c05940b98056 0x52c0ac80110f52 0x5b437a875b0f2a))))) (q (q (q (q (w 0xb205dc20d0f36 0x128c04580050172 0x128c207807c800b 0x9c067407d8022) (w 0x17f41ba83ce804f 0x554117899100ba 0x242c01383130652 0x2404981f50886)) (q (w 0x9e09f801107da 0x10cc1e284a3124d 0x22ec30f862d0706 0x440738109021e) (w 0x11dc059405d805a 0x1b1436586d50117 0x564008807d0dd2 0x1b6a03ec4a3005a))) (q (q (w 0x128c03e882900ee 0x1740b7816b00de 0x4fc0b683690296 0xb40028027005a) (w 0x128c045885c804f 0x1fd43bc816d0e0e 0x1b41b48027104e 0xb40ac80110296)) (q (w 0x11dc4f14027800a 0x31425583c50e0e 0x1fdc3958859126e 0x9c0028011104e) (w 0x249a02ec02d06d2 0x139a02cc059175a 0xacc2b6886712de 0x8bc2d58ab30362)))) (q (q (q (w 0x24c0fa866f11ee 0x118431686430c7e 0xb40738109021e 0xd1a036c0110706) (w 0x25c40618095047e 0x176c337869700c2 0x193c32684db0c3a 0x1440f482010ca6)) (q (w 0x28c434084970b8e 0xc642558331005a 0x441e284c5003a 0x8a43a0855680c3) (w 0x279c0d8836480ef 0x23dc39e8291052e 0xd1c13a86190626 0x14ac03b82310bde))) (q (q (w 0x1314337898d0a46 0x1de0168369105a 0x6c42d783871661 0x15dc11485b70be2) (w 0x16ac118823f0272 0x193c35e83470bfe 0xc6410680770c36 0x13143b787e91046)) (q (w 0x1441e2805d105a 0x20a400e84ab0486 0x1f6008802d06d2 0x7d4186853b05c5) (w 0x186c11d83468117 0xc6402e807700fa 0x1443f5808b078a 0x20a400e84ab0486)))))) (q (q (q (q (q (w 0x1de008802d06d2 0x307c29185330be1 0x13dc272866b0cfa 0x9d40d883130262) (w 0x2ffc2f78025007a 0xb444a884c7105e 0x1dc16082d3059a 0x12ac106824300a2)) (q (w 0x441e284c5003a 0x1dbc4148061086a 0x22c416805d1046 0x1c0401683690fd6) (w 0xda43f586db018a 0xf1402c403d805a 0xebc0e740518866 0x18d433b867d0cda))) (q (q (w 0x11ec1fa86130c66 0x5ac052806f08f2 0x16425384a9098a 0x441e283830866) (w 0x10344154061805a 0x22c05384db00fe 0x1dbc3f58829007a 0x56400887250fd2)) (q (w 0xe340168369041a 0x101c269403d804e 0x10240018af104fe 0x1e145cb846900fe) (w 0x16458283570852 0xb40ac8011078a 0x7418c8005041a 0x219452981da8007)))) (q (q (q (w 0x5cc073810f0006 0x2340b582490eca 0xe340168369014e 0x17401e8383004e) (w 0x1b410240038022 0x1fec43280c50866 0x9c1c6805d005a 0x2e5c0e4406d807a)) (q (w 0x10cc4018751018a 0xc03683c500b2 0x741f6802d0632 0xf41c18027071a) (w 0x1cc2001c01100ba 0xe0c001872d00a2 0xb4008838d007a 0x2dfa001c05d004e))) (q (q (w 0xf60a38045015e 0x11615f81bd00f1 0x22ec028c3831609 0x43c316861f078a) (w 0xf4255804501ce 0xc0a28147061e 0x9c016801100ba 0x2c9c1c180888007)) (q (w 0x56c0d8803109d2 0x2842ff864f0cde 0x1efc00887c50f82 0x9c43f84ab000a) (w 0xcc456281450266 0xb40018165003a 0x23402b88bc8063 0xc43e0816b00de))))) (q (q (q (q (w 0x21fc016801d0662 0xcd2018c0270006 0x2601681670012 0x1f140288a510111) (w 0x39c00487c1078a 0x1efc43f84ab0062 0xcc401680110006 0xe0138005003a)) (q (w 0x13f4314857d0335 0x47c230400989f6 0x19342ed88e9029e 0x10cc49484990ca6) (w 0x10cc237879a804f 0xc600883ed084e 0x5ac1bf806f07e5 0x125c0998137126a))) (q (q (w 0x16ac2ba80310932 0x248446b88f712ce 0x103c25e86570cb2 0x4043d481730d9e) (w 0x244401680110256 0x1d6c3cf80050f46 0x1c64255801d1276 0x1e9201ec003041a)) (q (w 0x6c40ff879b1246 0xaf4032828704e2 0xb40b580310576 0x1e8c488801107da) (w 0xf143d24031841a 0x1e6c1c1843300b2 0x1e8c01680110cc2 0x83438c84ab003a)))) (q (q (q (w 0x1e92022c0050006 0xc4048879b00c2 0x1e7c00287a3008a 0x83401e86f50f2a) (w 0xc600180d10006 0x9a022c00301a1 0x2fa013c0110706 0x114013879b0122)) (q (w 0x4cc0a281470eba 0x12ac01e86f50062 0x7401687191276 0x1410687a31222) (w 0x111445940278006 0x1e6c089805303fe 0x834488801107da 0x116425180ba8063))) (q (q (w 0xc013813f0062 0x1122001c02d000a 0x24841f6833700f6 0x173c20784bd0cae) (w 0x5c41c6801102ee 0x160018019005a 0x1bf402f85310bd5 0xb2c2c8857b139a)) (q (w 0xb2404785aa804f 0xf5431486fd0882 0x11c401387ab151a 0x16ec0b5846701ce) (w 0xdec1bf84270b72 0x4cc09c813700de 0x17fc5808acf092e 0x19744b387a5078a))))))) (q (q (q (q (q (q (w 0x235c49086630baa 0x1e5c32c88f70cae 0x1d6c3ca879f0f42 0x1e4414c86f50e32) (w 0x12f432d8885000a 0x440bb85cf081e 0x640168171071a 0x132458f403d8006)) (q (w 0x1bc1bd816b0222 0x17fc5808acf0266 0x195c46b89210f4a 0x5dc2e7840f097a) (w 0xb40b8838d0022 0x64044803d0f46 0x1ea201ec0050006 0x1e4437a803d07ae))) (q (q (w 0xe342e7840f000a 0xb414c817102ee 0x1600180190022 0xf623b80f31409) (w 0x8ca022c34b071d 0x112c16480350a0e 0x133c2f985f70b96 0x3a406d862080a3)) (q (w 0x2b4092812700e2 0x133c00080350a0e 0x1cc0748bf880a7 0x400880b10612) (w 0x16629b819b0a6a 0xf1c09c8071008d 0x48c07485b900be 0x14c0cd805901b6)))) (q (q (q (w 0x174c32b84cf0002 0xd1413f805103da 0x5d4384824d048e 0x1df43fc872d0dca) (w 0x198c2ea85350f82 0x8642a5853710f2 0x19742e089a1000a 0x8c40b8838d097a)) (q (w 0xfb40bb854305de 0xc01680190022 0x10b427d80b0808f 0x15b42b385690716) (w 0x219c2f688650b3e 0xa7c16482cb0b6e 0x21e427b84cf069a 0x152c29b865712c2))) (q (q (w 0x5d4384877d0f82 0x17044d0834504fe 0x5c41c684bd0cba 0x5dc2a182ef0462) (w 0xb400c801107da 0x14001824d048e 0x1662d1886680a3 0x1440238471090e)) (q (w 0x19742e089a10e12 0xd3443c84bd09ee 0x5c41c681750462 0xfb40bb854305de) (w 0x11e001802d0022 0x294c243806900b1 0xc6c0fe405188e2 0x104060813d03a6))))) (q (q (q (q (w 0x149c2a585ad0042 0x17fc24b81070282 0x170447b8acf1602 0x196449088d70cf6) (w 0x8640ac86570cba 0xbbc0b8838d000a 0xb41f681770a86 0x441e284cf0006)) (q (w 0x1764fe80598a5a 0x5d400884f700a2 0xc0168171071a 0xe34296878a80bf) (w 0xc016801102e2 0xc6c05a85a080c3 0x196443380b111ee 0x12143c5824100d2))) (q (q (w 0x280443c848708fe 0x18439686e514a6 0xe340ba81770022 0x11c4001802d02e2) (w 0x164030405f80be 0xe340ba8709097a 0x5dc2a182ef02e2 0xc016801107da)) (q (w 0x16bc0778ac280b3 0xe3402e801080cb 0x176001802d02e2 0x278c06081390101) (w 0x4450189e90c92 0x15fc03a83a680db 0x18a41d1850307b6 0x1a8426785430882)))) (q (q (q (w 0x4dc0a6806480e7 0xefc1e380730cf2 0x74c2db85bd00da 0x2bb42d3831d0636) (w 0xfb42a182ef150a 0x133c02c805f0022 0x17543fc877d0f82 0x23dc32b89210cc6)) (q (w 0x1b943968a010cb2 0x5c41c6805d02ee 0x196001802d0032 0x1422036c03317f5) (w 0x49c004857b0756 0x78c16180d901c6 0x16e42dd86750b6e 0x2626785b30b5e))) (q (q (w 0x48421783ab09a1 0x35c07484990636 0x16402f813712e2 0x17543fc877d0f82) (w 0x195c46b86630bb6 0x5dc372872d1402 0x640b8838d00ba 0x1ce0328003005a)) (q (w 0x441e381391405 0x17c039800880ef 0x17543fc877d0f82 0x151403685350a6e) (w 0x280433185d300ca 0x1dc02c86e5071a 0xbbc0b8805d0e5a 0x441f681770a86)))))) (q (q (q (q (q (w 0x260018019005a 0x151400482c900a5 0x174c2ea80650a6a 0x1cb43728a010cc6) (w 0x1743e0877d0ff2 0x150c1778171071a 0x6400883ed02ee 0x16402f8003005a)) (q (w 0x78c06c80a88013 0x1bf407485af0b6e 0xdec1ee40018002 0x1d44b3802310b2) (w 0xd144b885af0066 0xd3c31c83150642 0xb0c16585b710ce 0x416082a3054a))) (q (q (w 0x9042ea85db1242 0x195c32d85370a6a 0x1a3403b88790cc6 0x211439686e51402) (w 0x1843e0877d0ff2 0x11c02c805f0012 0x441f6854305de 0x5c41c68177000a)) (q (w 0x6001802d0032 0x246c4338b1b0089 0x95442382c10596 0x224022809c8013) (w 0x1bf443380f31636 0x218c12a800900b6 0x5dc42288470dca 0x32011c02d0032)))) (q (q (q (w 0x14cc2668ba304fe 0x7bc2938c1f16da 0x9545ee822b03d2 0x441e280050006) (w 0x261416182d48067 0x78c54285330b6e 0x4dc2d780331092 0x17fc03780210266)) (q (w 0x1dc0118acf1602 0x5c41c680050022 0x198c2ea8001005a 0x195c33d88d71242) (w 0x1b92023c0030252 0xb40bb80110072 0x25c401940398006 0x78c567806f0042))) (q (q (w 0x1eec3e187c10892 0x248433d8047067a 0x4a433186570bb6 0x86419f815907da) (w 0xb40b8838d000a 0xe420780770002 0xce00180190022 0xf145678a67092d)) (q (w 0x1464022891a808f 0x211c028886310ce 0x11dc0448069008e 0x5d40088471090e) (w 0x12f432b88d71242 0x78c0a940518032 0x8429c85af0b6e 0x27a403585eb026e))))) (q (q (q (q (w 0xd8c1df80631406 0x176c32e80770066 0x103c02884bd0cc6 0xe3400080110072) (w 0xb4001800502e2 0x63c60f877c8067 0x2b3c3fc40538316 0x14c019805986a6)) (q (w 0x12f432b89210cf6 0xe340088039081e 0xce001802d02e2 0x1c7c363803f0e59) (w 0xb24092403f8e2a 0x4dc00385e9130a 0x17fc03780210266 0x5640088acf1602))) (q (q (w 0x1bc07c40078332 0x16c1df886700d6 0x218c004802304aa 0xcfc00387c1108e) (w 0xd40cc81cb0432 0x17540bb803f00ee 0x195c46b89210cc6 0xe34008840f097a)) (q (w 0x16400c802d02e2 0x12f402886571242 0xfc01c8033081e 0xe340bb80050022) (w 0x4001802d02e2 0x1a45af81488013 0x3e448d870f0582 0x7bc5b68ba3008a)))) (q (q (q (w 0x15c12a806f0456 0x1c24362870b0dde 0x5c400280090e0a 0xc016817502ee) (w 0xed44fa40098002 0x169c21182fd0ada 0xf9c0d481a30c72 0x155c2ad8b6d0a56)) (q (w 0xd400340218032 0x261433a80270a16 0x4cc09b83a30b66 0x2b3c028806f00ea) (w 0x1c2c1e2805700aa 0xcfc3fe88630f86 0x40ba80050432 0x197403b8009099e))) (q (q (w 0x235c49086630baa 0x19ec029865b110a 0xe420784bd0cae 0x5c41c68177007e) (w 0x440018019005a 0x412a80208003 0x103c25e865911ee 0x441f6803f0072)) (q (w 0xe340ba8177000a 0x13dc001802d02e2 0x5ec5ac40018012 0x21ca001cbdd008a) (w 0x179a002c83d0002 0x27c1cd40078a1a 0x1c4400087028013 0x24545e28b6c8043)))))))) (q (q (q (q (q (q (q (w 0xf5a011c01904aa 0x9e3e1883b1152 0x10cc381847b107d 0x2102019c45f08c2) (w 0x441f403587ae 0x2ddc0ad403990ea 0x22e2005c1110016 0x2a01fc8890002)) (q (w 0xcc400e400b8132 0xe3c08b8914803b 0x2592028c25517ba 0x7bc21d40538346) (w 0x2f7400c850d05e2 0x14404e405584aa 0x1ee400087c880a3 0x246404b8ba480af))) (q (q (w 0x1660058b19013e 0x1bc01c88d300cd 0x17600088de80b7 0xcd402fc10b163a) (w 0x195c490805b02d6 0xe3402b802105ea 0x64005805905de 0x5d40bb817100a2)) (q (w 0xb2c01c4061800a 0x6c41898271055a 0x7d44a2802f0696 0x5ac4c2805f002a) (w 0x195c305892100b6 0x15c01082f50cc6 0xbbc00c81750016 0x1841c8838d02ee)))) (q (q (q (w 0x5c400280510992 0xd6c57189a0802b 0x14ba01cc0011076 0x1bf404182c90586) (w 0x10b42d783d511fa 0x4dc4c28471151a 0x1c40238acf092e 0xdc1a1806f00ea)) (q (w 0x1cd403388091082 0x1e3442a86ed10de 0x15c00880391016 0x1a44a781750042) (w 0x235c49086630baa 0x23dc32e85c10cae 0xe3400c84bd0cb2 0x540bb82ef02e2))) (q (q (w 0x4434403780a2 0x1401b80399072 0x255c20e80f6806f 0xe4c58b8b2b002e) (w 0x5dc26e85130096 0x246402c810b0992 0x5401b8b19013e 0x5600c800b00a2)) (q (w 0x51c00bc05d1211 0x5401bc1450016 0x1d82023c01d002b 0x2e2406540519102) (w 0xf1404686d100de 0xdc0b58219119a 0xda408587c10f72 0x2e005804700a2))))) (q (q (q (q (w 0xdc0058317007d 0x235417a400b802a 0x1eb4000879c802b 0x11e112839a806f) (w 0x98a028c40d13d1 0x7bc01440598506 0x13dc52640298346 0xdc426b80cc80b7)) (q (w 0x17e19b805680bb 0x186476830b1265 0x14fa031c4d500b9 0xf143b640098012) (w 0x514484804d0c5a 0xbc0ad404d8266 0xbe264800f0382 0x4ec0b185d10235))) (q (q (w 0x18c1cd85fd043e 0x13240ba824d0032 0xbe051834b005e 0x3e41eb84770ee5) (w 0xe3403180570042 0x6dc17781710036 0x5dc00c8089045a 0x2a6200dc0a302ea)) (q (w 0xe3416086af0b26 0x11427b891b002a 0x5dc5ba8bdd16da 0x6c003800302e2) (w 0x8ac0db813b01ce 0x224051802f045a 0x11c18940038032 0x13241e88b590c22)))) (q (q (q (w 0x2f7404c80a302ca 0x284c1c7400784aa 0x1e12a8bdd000e 0x12c0db84c90011) (w 0x162c02e40098132 0x1c051800916b2 0x1e001834b0642 0x5941898289069d)) (q (w 0x6dc11282230bfa 0x26426480630736 0xe0518003000e 0x1e04c80a30901) (w 0xc00381bf007d 0xe001803e800f 0x28c00184c90179 0x441a4009806e))) (q (q (w 0x6b40d581a70f1e 0x32009c013002b 0x54178400d802a 0xbe00a819e8037) (w 0x54200ac0150089 0x12c401e403f80a6 0x1fa440486fb0e3e 0x5a4005817502e2)) (q (w 0x1e5201ec01d06ae 0x1bea01ec03d066e 0x1e541a88477018a 0x1ec400c87cb0666) (w 0x14a43fc4045807a 0x1b544c684db03d2 0x14420786430ffa 0x1fa402283ef08b6)))))) (q (q (q (q (q (w 0x44199879506d2 0xd5c1ac835506a6 0xf43d880190f96 0xf43d8801901ea) (w 0x11612a8b1a807b 0x2401183070875 0x2c12a82190032 0x246c02280050346)) (q (w 0x954029804302ea 0xfc00180048047 0x108a001c00b05fe 0xa42ad809b05ce) (w 0x246c001801b00aa 0x5d40bb8023002a 0x6400883ed04aa 0x17c01b40038086))) (q (q (w 0xe00c8003002b 0x64016800b0029 0xe402d84ec802b 0x20dc348837b0992) (w 0x29c401a808511ea 0x3cc23b81bb004e 0xbbc02b8021071a 0x2240bb817502e2)) (q (w 0x441f68015005a 0xe00280030032 0x56001820d006d 0x6600180f50056) (w 0x2c15e80490061 0xc07a84590226 0x263460f400b8032 0x1fba00dc6430f3a)))) (q (q (q (w 0x1431689230866 0x1fac3fb81b104e2 0x2ac15e82bb001e 0x2c00c8011121a) (w 0xc07a801512a2 0x13a449680ec801f 0xe0c26287ef0043 0x185c5ff862d000a)) (q (w 0x39c4a880111176 0x6c400180f5021e 0x8e00c800f002a 0x2f7c43084c50041) (w 0x441f680011062 0x117c54480328043 0xe0c27486710c8a 0x8441b8821098a))) (q (q (w 0xe44c7800d052e 0x7d404980050626 0x2c00c80110046 0xc07a810101ce) (w 0xad400a81b30362 0x2ecc002400b801e 0x242445d861717fe 0x6c40058133028e)) (q (w 0x544a880190022 0xc07a800f021e 0x131456087ee8017 0x22ec30b8b370ff6) (w 0x43c07389511612 0xc07a800f0202 0x9c400c8005004a 0x2c027800b0572))))) (q (q (q (q (w 0x2e00180f5002a 0x5140a3810f002d 0x162006c00301ea 0x159400f804101d6) (w 0xfd460f8461073a 0x18dc4c688e90d2e 0xf14262864f0c9a 0x1bcc316804d0866)) (q (w 0x741f689090312 0xc07a8145028e 0x3e01e80110706 0x3d40de809902b5) (w 0x2c095800f0006 0x3600a8005001a 0x20dc39583c51539 0x43c04c806110b2))) (q (q (w 0x3d409f81330022 0x2f430b400f8006 0x1a400883ed032e 0x3d40a281470016) (w 0x1844de40178006 0x5c0878099001e 0x4ac00180f5002a 0x20c2006c00d0016)) (q (w 0x34007c8210002 0x2c00180f500d2 0xc01d80f4801b 0x1a40074017801a) (w 0x3e00180f50016 0x1dd400cc3c5010d 0x18b430b84c50706 0x7e0f4800f0022)))) (q (q (q (w 0x2a5a00cc0190021 0x1c00f80218212 0x3d4005806900de 0x7d40f780170006) (w 0x43ba4007800a 0x5ac08488df0003 0x1c006800301ea 0x12003c01703ea)) (q (w 0x2c07a80690012 0x26001820d03e6 0x143c184c50035 0x1e8c007801107da) (w 0x11ec0048003041a 0x4ac3ac81e9001e 0xc10687a50016 0xb6c0094009800e))) (q (q (w 0x7cc00487ab05ca 0x1c0058003041a 0x2451f816a8013 0x3400180f5041a) (w 0x643ce4009800e 0x1bc0f487a5098a 0xc1068009000a 0x440078383000e)) (q (w 0x441f680b6800b 0xc07a800b00d2 0x2400287a28013 0x16001820d000e) (w 0x83407a8001119d 0x8bc04980210006 0x3d40028015002e 0xbc10240018006))))))) (q (w 0x2c4411282230626 0x4ac00180f5002e 0x415982af03b2 0x15c00a800d0016) (w 0x3003a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h29 h31 h48 h55 h59 h80 h93 h109 h112 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u95 := (R u31 Z1553 31)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u93 Z3154 93) 125) 127)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4097 u121 121),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),Z3546⟩,⟨Z328,(R u18 Z1290 18),Z2239,Z3806⟩,⟨Z544,Z1446,Z2656,Z3929⟩,⟨(R (R u80 Z825 80) u112 112),Z1754,Z3007,Z4009⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4114 u109 109),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1158,Z2047,Z3632⟩,⟨Z347,Z1344,(R u48 Z2331 48),Z3849⟩,⟨(R Z587 u16 16),(R u93 Z1527 93),Z2706,Z3948⟩,⟨(R u82 Z903 82),(R u34 Z1800 34),(R (R Z3120 u123 123) u128 128),Z4027⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4132 u109 109) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1201,(R u34 Z2125 34),Z3719⟩,⟨(R u1 Z424 1),Z1394,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3879⟩,⟨(R u93 Z650 93),(R u31 Z1607 31),(R (R Z2804 u117 117) u126 126),Z3967⟩,⟨Z962,Z1855,Z3335,(R Z4045 u117 117)⟩⟩,⟨⟨⟨Z261,(R Z4157 u126 126),Z261,Z261⟩,Z1226,(R (R Z2196 u47 47) u59 59),Z3763⟩,⟨(R Z507 u66 66),Z1427,Z2604,Z3911⟩,⟨(R (R Z746 u16 16) u47 47),(R u98 (R u65 Z1695 65) 98),Z2921,Z3984⟩,⟨(R u82 Z1009 82),Z1929,Z3463,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4101 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),(R u48 Z2016 48),Z3561⟩,⟨Z332,(R u82 Z1316 82),Z2243,Z3827⟩,⟨Z550,(R u125 (R u93 Z1483 93) 125),Z2671,(R Z3935 u117 117)⟩,⟨Z830,Z1766,Z3071,Z4013⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4119 u117 117),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1177 u95 95) u119 119),Z2065,Z3641⟩,⟨Z365,(R u31 Z1353 31),Z2337,Z3860⟩,⟨Z595,(R u93 Z1534 93),(R (R Z2726 u55 55) u61 61),Z3954⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R (R Z3199 u61 61) u64 64),(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4145,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1211,(R u98 Z2151 98),Z3733⟩,⟨(R u65 Z443 65),Z1402,(R (R Z2539 u117 117) u121 121),Z3897⟩,⟨(R Z666 u109 109),(R u80 Z1644 80),(R (R Z2881 u55 55) u64 64),(R Z3971 u109 109)⟩,⟨Z967,Z1868,Z3343,(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4161 u117 117) u126 126),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1231,(R Z2218 u111 111),Z3784⟩,⟨Z515,Z1432,(R (R Z2620 u55 55) u59 59),(R Z3915 u121 121)⟩,⟨Z761,(R u98 Z1731 98),(R (R Z2935 u59 59) u61 61),Z3992⟩,⟨Z1023,(R u98 Z1944 98),Z3491,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4106,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1114 82),Z2021,Z3606⟩,⟨Z336,(R u82 Z1325 82),(R Z2271 u112 112),Z3831⟩,⟨Z556,(R u125 (R u93 Z1493 93) 125),Z2680,(R Z3939 u126 126)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,(R (R Z3094 u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4123 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2074,Z3680⟩,⟨Z383,Z1370,(R u48 Z2345 48),Z3866⟩,⟨Z615,(R u63 (R u31 Z1560 31) 63),Z2761,(R Z3958 u121 121)⟩,⟨Z917,(R u98 Z1828 98),Z3318,Z4036⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4149,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1215,(R u98 Z2158 98),Z3739⟩,⟨(R u65 Z450 65),Z1411,(R u34 (R u18 Z2560 18) 34),Z3901⟩,⟨(R Z695 u16 16),Z1659,Z2898,(R Z3976 u117 117)⟩,⟨(R u18 Z981 18),(R (R Z1903 u109 109) u117 117),Z3397,Z4068⟩⟩,⟨⟨⟨Z304,(R Z4165 u121 121),Z304,Z304⟩,Z1235,Z2223,Z3791⟩,⟨Z521,Z1438,(R Z2643 u119 119),Z3919⟩,⟨(R u80 Z806 80),(R u98 Z1737 98),Z2968,Z3996⟩,⟨Z1052,(R (R Z1982 u47 47) u55 55),Z3517,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4110,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u48 Z2028 48),Z3615⟩,⟨Z343,(R u82 Z1334 82),(R (R Z2299 u47 47) u61 61),Z3839⟩,⟨Z560,Z1516,Z2691,Z3943⟩,⟨(R u18 Z885 18),Z1792,Z3113,Z4022⟩⟩,⟨⟨⟨Z173,(R (R Z4128 u109 109) u117 117),Z173,Z173⟩,Z1192,(R (R Z2115 u109 109) u121 121),Z3686⟩,⟨Z406,(R (R Z1389 u95 95) u123 123),(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3875⟩,⟨Z627,(R u63 (R u31 Z1572 31) 63),Z2773,Z3962⟩,⟨Z951,(R u98 Z1839 98),Z3325,(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4153 u117 117),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1222,Z2170,Z3759⟩,⟨Z471,Z1423,(R u98 (R u82 Z2586 82) 98),Z3906⟩,⟨Z724,(R u34 (R u1 Z1669 1) 34),(R (R Z2909 u119 119) u128 128),(R Z3980 u126 126)⟩,⟨(R u82 Z998 82),(R u34 Z1912 34),Z3446,Z4073⟩⟩,⟨⟨Z309,(R u93 Z1267 93),Z2232,Z3800⟩,⟨Z539,Z1442,Z2652,Z3925⟩,⟨(R u80 Z814 80),(R u98 (R Z1745 u66 66) 98),Z2977,Z4005⟩,⟨Z1076,Z1991,Z3538,(R Z4093 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4098 u121 121),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z1087 18),(R (R Z2010 u111 111) u119 119),Z3553⟩,⟨Z329,(R u18 Z1297 18),(R u48 Z2240 48),Z3808⟩,⟨Z545,(R u93 Z1478 93),Z2664,(R Z3930 u109 109)⟩,⟨(R (R u80 Z827 80) u112 112),Z1763,(R (R Z3012 u121 121) u126 126),Z4010⟩⟩,⟨⟨⟨Z113,Z4116,Z113,Z113⟩,Z1161,(R Z2059 u112 112),Z3633⟩,⟨Z348,(R u31 Z1346 31),(R u48 Z2332 48),Z3854⟩,⟨(R Z588 u16 16),(R u93 Z1528 93),(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R (R Z3122 u123 123) u128 128),Z4028⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4142,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1202,(R u34 Z2126 34),Z3721⟩,⟨(R u65 Z434 65),Z1397,Z2488,Z3881⟩,⟨(R u93 Z652 93),(R u31 Z1608 31),Z2859,Z3968⟩,⟨Z963,Z1860,Z3337,Z4046⟩⟩,⟨⟨⟨Z262,(R Z4158 u117 117),Z262,Z262⟩,Z1227,Z2205,Z3764⟩,⟨(R Z510 u66 66),Z1428,(R (R Z2615 u55 55) u59 59),Z3912⟩,⟨(R u80 Z751 80),(R u34 Z1724 34),Z2922,Z3987⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),Z3467,(R Z4078 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4102 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1108 82),Z2018,Z3579⟩,⟨Z333,(R u82 Z1319 82),Z2252,Z3828⟩,⟨Z551,(R u93 Z1490 93),Z2673,Z3936⟩,⟨(R u18 (R u1 Z836 1) 18),Z1768,Z3085,Z4014⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4120,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1179 u95 95) u119 119),Z2067,Z3644⟩,⟨(R Z377 u16 16),(R u31 Z1358 31),Z2339,Z3861⟩,⟨(R u80 Z597 80),Z1538,Z2753,Z3955⟩,⟨(R u82 Z912 82),(R u34 Z1815 34),(R (R Z3200 u61 61) u64 64),Z4032⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4146,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1212,(R u98 Z2152 98),Z3735⟩,⟨(R u65 Z446 65),Z1404,Z2541,Z3898⟩,⟨Z671,(R u80 Z1646 80),(R (R Z2883 u55 55) u64 64),Z3973⟩,⟨Z970,Z1872,Z3361,Z4065⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4162 u121 121),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1232,(R (R Z2219 u111 111) u123 123),Z3786⟩,⟨Z516,Z1433,Z2630,Z3916⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1732 98),(R (R Z2938 u59 59) u61 61),Z3993⟩,⟨(R Z1044 u29 29),Z1955,Z3493,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4107,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),(R u48 Z2025 48),Z3609⟩,⟨Z340,(R u82 Z1328 82),(R Z2275 u112 112),Z3833⟩,⟨Z557,(R (R u93 Z1494 93) u95 95),Z2681,Z3940⟩,⟨(R u82 (R u65 Z862 65) 82),Z1789,(R (R Z3096 u59 59) u64 64),Z4019⟩⟩,⟨⟨⟨Z146,(R Z4125 u109 109),Z146,Z146⟩,Z1188,Z2076,Z3682⟩,⟨(R u80 Z388 80),Z1375,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3868⟩,⟨Z618,(R u63 (R u31 Z1562 31) 63),Z2762,Z3959⟩,⟨Z948,(R u98 Z1829 98),Z3319,Z4037⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4150,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1216,(R u98 Z2160 98),Z3741⟩,⟨(R u65 Z452 65),Z1413,(R u34 (R u18 Z2561 18) 34),Z3903⟩,⟨(R Z697 u16 16),(R u34 (R u1 Z1663 1) 34),Z2904,Z3977⟩,⟨(R u18 Z983 18),(R (R Z1904 u109 109) u117 117),Z3399,(R Z4069 u109 109)⟩⟩,⟨⟨⟨Z306,(R (R Z4166 u121 121) u126 126),Z306,Z306⟩,(R Z1256 u29 29),(R u48 Z2228 48),Z3792⟩,⟨Z522,Z1439,(R (R Z2645 u119 119) u123 123),Z3921⟩,⟨(R u80 Z808 80),(R u98 Z1739 98),Z2969,(R Z3997 u109 109)⟩,⟨(R u93 Z1057 93),(R (R Z1983 u47 47) u55 55),Z3521,Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4111 u121 121),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1132,(R u48 Z2031 48),Z3617⟩,⟨Z344,Z1337,(R (R Z2300 u47 47) u61 61),Z3840⟩,⟨Z562,Z1519,Z2696,Z3944⟩,⟨(R u18 (R Z900 u2 2) 18),Z1794,Z3117,Z4023⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4129 u109 109),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1196,(R (R Z2116 u109 109) u121 121),Z3688⟩,⟨(R u1 Z414 1),(R (R Z1390 u95 95) u123 123),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3876⟩,⟨Z633,(R u63 (R u31 Z1573 31) 63),Z2795,Z3963⟩,⟨Z952,(R u98 Z1841 98),Z3327,Z4042⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4154,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1223,(R (R Z2191 u47 47) u59 59),Z3760⟩,⟨Z472,Z1424,(R u98 (R u82 Z2587 82) 98),Z3907⟩,⟨(R u31 Z736 31),(R u98 (R u65 Z1689 65) 98),(R (R Z2910 u119 119) u128 128),Z3981⟩,⟨(R u82 Z999 82),(R u34 Z1916 34),Z3458,(R Z4074 u117 117)⟩⟩,⟨⟨Z310,(R u93 Z1273 93),Z2233,Z3801⟩,⟨Z541,Z1443,Z2653,Z3926⟩,⟨(R u80 Z815 80),Z1746,Z2978,Z4006⟩,⟨(R u18 Z1077 18),Z1997,Z3539,(R Z4094 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4099,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1089 18),Z2011,Z3559⟩,⟨Z330,(R u18 Z1299 18),(R u48 Z2241 48),Z3823⟩,⟨Z546,(R u125 (R u93 Z1480 93) 125),Z2665,Z3933⟩,⟨(R (R u80 Z828 80) u112 112),Z1764,(R (R Z3013 u121 121) u126 126),(R Z4011 u121 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4117,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1167,(R Z2063 u112 112),Z3635⟩,⟨Z349,(R u31 Z1347 31),(R u48 Z2333 48),Z3858⟩,⟨(R Z590 u16 16),(R u93 Z1529 93),(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨(R u82 Z907 82),(R u34 Z1803 34),Z3195,(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4143 u117 117),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1203,(R u98 Z2145 98),Z3722⟩,⟨(R u65 Z437 65),Z1400,Z2499,Z3895⟩,⟨(R u93 Z656 93),(R u31 Z1611 31),Z2872,Z3969⟩,⟨Z964,Z1866,Z3339,(R Z4047 u121 121)⟩⟩,⟨⟨⟨Z276,(R (R Z4159 u117 117) u121 121),Z276,Z276⟩,Z1228,Z2211,Z3765⟩,⟨(R Z511 u66 66),Z1429,(R (R Z2616 u55 55) u59 59),(R Z3913 u117 117)⟩,⟨(R u80 Z752 80),(R u34 (R Z1729 u2 2) 34),(R (R Z2933 u59 59) u61 61),Z3988⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),Z3488,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4103,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),(R u48 Z2019 48),Z3601⟩,⟨Z334,(R u82 Z1322 82),Z2257,Z3829⟩,⟨Z554,(R u125 (R u93 Z1491 93) 125),Z2678,(R Z3937 u121 121)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,(R (R Z3092 u59 59) u64 64),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4121 u121 121),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1180 u95 95) u119 119),Z2070,Z3672⟩,⟨(R Z378 u16 16),(R Z1365 u59 59),(R u48 Z2341 48),Z3862⟩,⟨(R u80 Z598 80),Z1540,Z2755,(R Z3956 u117 117)⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),(R (R Z3201 u61 61) u64 64),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4147 u121 121),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1213,(R u98 Z2154 98),Z3737⟩,⟨(R u65 Z447 65),Z1406,(R u34 (R u18 Z2551 18) 34),Z3899⟩,⟨Z677,(R u80 Z1649 80),(R (R Z2884 u55 55) u64 64),Z3974⟩,⟨(R u18 Z972 18),Z1882,Z3384,Z4066⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4163,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1233,(R (R Z2221 u111 111) u123 123),Z3787⟩,⟨Z519,Z1436,(R (R Z2641 u119 119) u123 123),(R Z3917 u126 126)⟩,⟨(R u80 Z804 80),(R u98 Z1735 98),Z2965,Z3994⟩,⟨(R Z1045 u29 29),Z1958,Z3495,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4108,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1120 82),(R u48 Z2026 48),Z3610⟩,⟨Z341,(R u82 Z1329 82),Z2281,Z3835⟩,⟨Z558,Z1500,Z2682,Z3941⟩,⟨(R u82 (R u65 Z864 65) 82),Z1790,Z3111,Z4020⟩⟩,⟨⟨⟨Z158,(R Z4126 u109 109),Z158,Z158⟩,Z1190,Z2083,Z3683⟩,⟨(R u80 Z399 80),Z1381,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3873⟩,⟨Z622,(R u63 (R u31 Z1563 31) 63),Z2767,(R Z3960 u126 126)⟩,⟨Z949,(R u98 Z1836 98),Z3321,Z4038⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4151 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1217,(R u98 Z2163 98),Z3756⟩,⟨Z455,Z1414,(R u98 (R u82 Z2577 82) 98),Z3904⟩,⟨(R u80 Z711 80),(R u34 (R u1 Z1666 1) 34),(R (R Z2906 u119 119) u128 128),(R Z3978 u121 121)⟩,⟨(R u18 Z985 18),Z1905,Z3439,Z4071⟩⟩,⟨⟨⟨Z307,(R Z4167 u126 126),Z307,Z307⟩,(R u93 Z1262 93),(R u48 Z2229 48),Z3794⟩,⟨Z525,Z1440,(R (R Z2646 u119 119) u123 123),Z3922⟩,⟨(R u80 Z809 80),(R u98 Z1740 98),Z2971,(R Z3998 u109 109)⟩,⟨(R u93 Z1063 93),(R (R Z1984 u47 47) u55 55),Z3524,Z4091⟩⟩⟩,⟨⟨⟨⟨Z88,Z4112,Z88,Z88⟩,(R Z1152 u55 55),Z2040,Z3619⟩,⟨Z345,Z1341,(R (R Z2302 u47 47) u61 61),Z3847⟩,⟨Z565,Z1520,Z2697,Z3946⟩,⟨(R u82 Z901 82),Z1795,(R (R Z3118 u123 123) u128 128),(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z194,(R (R Z4130 u109 109) u121 121),Z194,Z194⟩,Z1198,Z2117,Z3716⟩,⟨(R u1 Z417 1),(R (R Z1392 u95 95) u123 123),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3877⟩,⟨(R Z639 u29 29),(R u31 (R Z1574 u29 29) 31),(R (R Z2800 u117 117) u126 126),Z3964⟩,⟨Z960,Z1852,Z3328,Z4043⟩⟩,⟨⟨⟨Z244,(R Z4155 u121 121),Z244,Z244⟩,Z1224,(R (R Z2193 u47 47) u59 59),Z3761⟩,⟨Z504,Z1425,Z2594,(R Z3908 u109 109)⟩,⟨(R u31 Z738 31),(R u98 (R u65 Z1692 65) 98),(R Z2911 u128 128),Z3982⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),Z3460,Z4075⟩⟩,⟨⟨Z320,(R Z1285 u121 121),(R u48 Z2235 48),Z3803⟩,⟨Z542,Z1444,Z2654,Z3927⟩,⟨(R u80 Z817 80),Z1751,Z2984,(R Z4007 u117 117)⟩,⟨(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),Z3542,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4100,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1103 82),(R u48 Z2013 48),Z3560⟩,⟨Z331,(R u18 Z1306 18),(R u48 Z2242 48),Z3826⟩,⟨Z548,(R u125 (R u93 Z1482 93) 125),Z2666,Z3934⟩,⟨(R (R u80 Z829 80) u112 112),Z1765,(R (R Z3016 u121 121) u126 126),(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4118,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1176 u95 95),Z2064,Z3639⟩,⟨Z353,(R u31 Z1352 31),Z2335,Z3859⟩,⟨(R Z591 u16 16),(R u93 Z1532 93),(R (R Z2724 u55 55) u61 61),(R Z3951 u109 109)⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),(R (R Z3198 u61 61) u64 64),Z4030⟩⟩,⟨⟨⟨Z218,(R Z4144 u117 117),Z218,Z218⟩,Z1210,(R u98 Z2148 98),Z3724⟩,⟨(R u65 Z440 65),Z1401,Z2511,Z3896⟩,⟨(R u93 Z658 93),(R (R Z1632 u16 16) u64 64),(R (R Z2880 u55 55) u64 64),Z3970⟩,⟨Z966,Z1867,Z3341,Z4048⟩⟩,⟨⟨⟨Z281,(R Z4160 u117 117),Z281,Z281⟩,Z1229,(R (R Z2217 u111 111) u123 123),Z3774⟩,⟨Z512,Z1430,(R (R Z2619 u55 55) u59 59),Z3914⟩,⟨(R u80 Z755 80),(R u98 Z1730 98),(R (R Z2934 u59 59) u61 61),Z3990⟩,⟨Z1021,(R u98 Z1943 98),Z3489,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4104 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1113 82),(R u48 Z2020 48),Z3602⟩,⟨Z335,(R u82 Z1323 82),Z2259,Z3830⟩,⟨Z555,(R u125 (R u93 Z1492 93) 125),Z2679,Z3938⟩,⟨(R u18 (R u1 Z840 1) 18),Z1779,(R (R Z3093 u59 59) u64 64),(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1181 u95 95) u119 119),Z2071,Z3675⟩,⟨(R u80 Z381 80),Z1369,(R u48 Z2343 48),Z3863⟩,⟨(R u80 Z610 80),(R Z1552 u126 126),Z2757,Z3957⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),Z3317,Z4035⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4148 u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1214,(R u98 Z2157 98),Z3738⟩,⟨(R u65 Z449 65),Z1410,(R u34 (R u18 Z2557 18) 34),Z3900⟩,⟨(R Z694 u16 16),(R (R Z1654 u95 95) u128 128),Z2897,Z3975⟩,⟨(R u18 Z974 18),(R (R Z1899 u109 109) u117 117),Z3392,Z4067⟩⟩,⟨⟨⟨Z300,(R Z4164 u126 126),Z300,Z300⟩,Z1234,(R (R Z2222 u111 111) u123 123),Z3789⟩,⟨Z520,Z1437,(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨(R u80 Z805 80),(R u98 Z1736 98),Z2966,Z3995⟩,⟨(R u93 Z1051 93),(R (R Z1979 u47 47) u55 55),Z3496,(R Z4084 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4109 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1126,Z2027,Z3613⟩,⟨Z342,(R u82 Z1332 82),(R (R Z2297 u47 47) u61 61),Z3837⟩,⟨Z559,Z1513,Z2690,Z3942⟩,⟨(R u82 (R u65 Z866 65) 82),Z1791,Z3112,Z4021⟩⟩,⟨⟨⟨Z159,(R Z4127 u109 109),Z159,Z159⟩,Z1191,Z2094,Z3684⟩,⟨Z402,(R Z1388 u95 95),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3874⟩,⟨Z625,(R u63 (R u31 Z1571 31) 63),Z2768,Z3961⟩,⟨Z950,(R u98 Z1837 98),Z3323,Z4039⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4152 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1218,Z2166,Z3758⟩,⟨Z460,Z1421,(R u98 (R u82 Z2583 82) 98),Z3905⟩,⟨Z722,(R u34 (R u1 Z1668 1) 34),(R (R Z2907 u119 119) u128 128),Z3979⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z3445,Z4072⟩⟩,⟨⟨Z308,Z1264,(R u48 Z2230 48),Z3799⟩,⟨Z530,Z1441,Z2647,Z3923⟩,⟨(R u80 Z811 80),(R u98 Z1742 98),Z2972,Z4002⟩,⟨(R Z1072 u117 117),Z1985,Z3525,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4113 u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1156,Z2043,Z3620⟩,⟨Z346,(R u31 Z1342 31),(R u48 Z2330 48),Z3848⟩,⟨Z569,(R Z1521 u29 29),Z2699,Z3947⟩,⟨(R u82 Z902 82),Z1796,(R (R Z3119 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4131 u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1199,(R u34 Z2119 34),Z3718⟩,⟨(R u1 Z420 1),(R (R Z1393 u95 95) u123 123),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3878⟩,⟨(R u93 Z647 93),Z1606,(R (R Z2801 u117 117) u126 126),Z3966⟩,⟨Z961,Z1854,Z3333,Z4044⟩⟩,⟨⟨⟨Z249,Z4156,Z249,Z249⟩,Z1225,(R (R Z2195 u47 47) u59 59),Z3762⟩,⟨(R Z506 u66 66),Z1426,Z2597,Z3910⟩,⟨(R u31 Z741 31),(R u98 (R u65 Z1694 65) 98),Z2920,Z3983⟩,⟨(R u82 Z1007 82),(R u34 Z1924 34),Z3462,(R Z4076 u121 121)⟩⟩,⟨⟨Z321,Z1288,(R u48 Z2236 48),Z3805⟩,⟨Z543,Z1445,Z2655,Z3928⟩,⟨(R u80 Z820 80),Z1752,Z2989,(R Z4008 u117 117)⟩,⟨(R u18 Z1082 18),(R (R Z2008 u111 111) u119 119),Z3543,Z4096⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
