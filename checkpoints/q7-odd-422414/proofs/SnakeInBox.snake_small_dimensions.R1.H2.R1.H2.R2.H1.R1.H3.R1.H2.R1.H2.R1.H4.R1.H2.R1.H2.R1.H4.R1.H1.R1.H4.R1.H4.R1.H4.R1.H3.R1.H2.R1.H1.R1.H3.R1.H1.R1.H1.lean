import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2574723 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133057014022256) (lf 155655) (lf 155655)) (lf 11142049619144025096206) (lf 16443482325) (lf 3309875)) (node (lf 113811198697611) (lf 3691307031) (lf 15101321423) (lf 3219847)) (node (lf 120409073868947) (lf 12953551024) (lf 132507057873101) (lf 10603905054)) (node (lf 1876141) (lf 15906513101) (lf 8121032761) (lf 15369502784))) (node (node (lf 1543626759) (lf 35737416622097) (lf 66526963769369) (lf 3195205)) (node (lf 10403111059) (lf 1414163272303001642) (lf 13060808269526108487714) (lf 123154966773776)) (node (lf 157232243359766) (lf 1026937276964864194) (lf 16040943791) (lf 704547)) (node (lf 1384489) (lf 8781650092566125265038) (lf 3162371) (lf 16107724912))) (node (node (lf 1138699) (lf 106114751733905) (lf 990912328639266970) (lf 3318163)) (node (lf 100615985504407) (lf 35738221977629) (lf 130857454813350) (lf 119856968712216)) (node (lf 15101075615) (lf 15638143177) (lf 1990771) (lf 105564793733166)) (node (lf 58827831894059) (lf 114912858316945) (lf 3457297) (lf 827478))) (node (node (lf 9887797121271134789642) (lf 6863008549520194945170) (lf 123709890977997) (lf 3506539)) (node (lf 32437539397651) (lf 139101174472885) (lf 1630361895557480490) (lf 119857237147676)) (node (lf 352291) (lf 8043708269824413548682) (lf 139104664576181) (lf 13087752250)) (node (lf 1417261) (lf 63228026216531) (lf 3522847) (lf 131956428636256)))) (node (node (node (node (lf 1335431) (lf 138554706460786) (lf 1335431) (lf 1335431)) (lf 1360112928808026126) (lf 5973401623) (lf 3473723)) (node (lf 7600842271574581174410) (lf 12282282134) (lf 14966972575) (lf 3506557)) (node (lf 8043618172539877081226) (lf 1663171) (lf 139104396091597) (lf 128653464518686)) (node (lf 10846928731713944436742) (lf 44535523139599) (lf 1711436585663037532) (lf 12885884992))) (node (node (lf 13355786375) (lf 62126769446953) (lf 1558296054712582170) (lf 3195211)) (node (lf 14161240211) (lf 103916399648923) (lf 860261) (lf 133050571571216)) (node (lf 10671579287) (lf 927851487757353094) (lf 1974385) (lf 15033720928)) (node (lf 7046766631) (lf 53331750412361) (lf 3293443) (lf 16912449603))) (node (node (lf 2885902347) (lf 7084346957107568115856) (lf 53332555817037) (lf 3490145)) (node (lf 711652314142883974) (lf 68723839311901) (lf 66528037642313) (lf 131951596797976)) (node (lf 12953297041) (lf 58829174300683) (lf 134706483585203) (lf 131953073193006)) (node (lf 102815948431499) (lf 132506252353743) (lf 3424537) (lf 16241279062))) (node (node (lf 43432789811215) (lf 4094074931) (lf 121510733455517) (lf 3285391)) (node (lf 50031738740763) (lf 139100905971869) (lf 1071986469458690250) (lf 128653330300956)) (node (lf 1400995) (lf 6241755211) (lf 1103514964915290292) (lf 123157785346106)) (node (lf 4094042157) (lf 981901281160872082) (lf 3309861) (lf 15704342629)))) (node (node (node (lf 1597579) (lf 1071953480082866318) (lf 12617969311018801217558) (lf 3350935)) (node (lf 14027202705) (lf 66524279136281) (lf 193520556802136) (lf 85771570872336)) (node (lf 10478020865789331144716) (lf 1679555) (lf 9298226494919463764140) (lf 138549069316126)) (node (lf 100616656707719) (lf 1504245711217672206) (lf 139104664527069) (lf 1597526))) (node (node (lf 11208417415) (lf 132503030849709) (lf 122610379350171) (lf 3457359)) (node (lf 1237015) (lf 103366643761306) (lf 1908965) (lf 86871619387416)) (node (lf 10671595673) (lf 5436416009) (lf 1657386792259289136) (lf 15704809578)) (node (lf 7046897705) (lf 62127843434513) (lf 3514795) (lf 123159127523406))) (node (node (lf 11476787339) (lf 92487031301390908245950482) (lf 51133398229021) (lf 3309923)) (node (lf 10330573028832560988180) (lf 106115557187741) (lf 16175145161) (lf 86871887822876)) (node (lf 15100747921) (lf 120410416455883) (lf 134156727763122) (lf 13087719478)) (node (lf 129205167055019) (lf 132506252353737) (lf 3391773) (lf 14630559834))) (node (node (lf 43432789794823) (lf 7852204085) (lf 139103322218709) (lf 3506545)) (node (lf 120407060603027) (lf 9298023808193998979228) (lf 1941613) (lf 138548935098396)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 991287) (lf 131953878499386)) (node (lf 11879686315) (lf 7852466261) (lf 3309863) (lf 983141)))) (node (node (node (lf 1105927) (lf 35737416622125) (lf 53332287348761) (lf 3506497)) (node (lf 1812111379) (lf 66524816023593) (lf 15101321437) (lf 105562780467216)) (node (lf 14832345243) (lf 1876169) (lf 16175194319) (lf 12483584058)) (node (lf 12282355879) (lf 8781650092566125297862) (lf 139104597278908) (lf 1876035))) (node (node (lf 9740205152083657170950) (lf 132503030849681) (lf 122610245001371) (lf 3359067)) (node (lf 47830836371475) (lf 35738222026797) (lf 15637995687) (lf 105563317338136)) (node (lf 10671562897) (lf 14564270279) (lf 1085498367919587536) (lf 983075)) (node (lf 15637749897) (lf 53331750363153) (lf 3326217) (lf 13825409102))) (node (node (lf 13624500363) (lf 133602810945683) (lf 68725987057741) (lf 3342697)) (node (lf 17044376608787) (lf 103916399599773) (lf 1925227) (lf 105563585773596)) (node (lf 1008911880251736216) (lf 129207314800843) (lf 68727597867123) (lf 128655075131446)) (node (lf 8633913991695816810658) (lf 8265082710607389065360) (lf 3408159) (lf 14630715482))) (node (node (lf 96216999387271) (lf 16443154611) (lf 139103053652125) (lf 3252619)) (node (lf 102815008776339) (lf 175926223011896) (lf 68726792478765) (lf 102265185058846)) (node (lf 1417385) (lf 14832738507) (lf 8121131113) (lf 113262583201856)) (node (lf 15906250925) (lf 14832804051) (lf 3457327) (lf 131957099724906))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107110512) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899417126) (lf 16443416725) (lf 3211577)) (node (lf 113811198697607) (lf 100617327796375) (lf 15101321375) (lf 3375485)) (node (lf 120409073868939) (lf 614467) (lf 132507057873069) (lf 119857371365406)) (node (lf 1876149) (lf 15906611405) (lf 8120901689) (lf 128655746220096))) (node (node (lf 2617368583) (lf 62126769446959) (lf 1794139) (lf 3293509)) (node (lf 12013723795) (lf 1414163272303001626) (lf 16309379299) (lf 15369109520)) (node (lf 157232243359758) (lf 1630279) (lf 1958095) (lf 1335382)) (node (lf 3288670247) (lf 8781650092016033906830) (lf 3187075) (lf 16241942642))) (node (node (lf 1006739467) (lf 132504104607913) (lf 999919527894007962) (lf 3375457)) (node (lf 100615582834823) (lf 68723839311925) (lf 130857454583974) (lf 123155503644696)) (node (lf 10537345169) (lf 15638012041) (lf 7852679267) (lf 13087653934)) (node (lf 102816082665643) (lf 123709085573321) (lf 3490065) (lf 1876054))) (node (node (lf 86321394720907) (lf 8929061900174174208146) (lf 139103322218715) (lf 3539307)) (node (lf 50031738724379) (lf 106115557073053) (lf 130307900334251) (lf 123155772080156)) (node (lf 417827) (lf 8634004080183119200394) (lf 134706483601589) (lf 113262180548666)) (node (lf 3288703019) (lf 133605361361107) (lf 3178789) (lf 133055940280416)))) (node (node (node (node (lf 1597575) (lf 16912449656) (lf 1597575) (lf 1597575)) (lf 97318524510375) (lf 5839151175) (lf 3506491)) (node (lf 7600842271574581174406) (lf 100617260679318) (lf 1008928926708908190) (lf 3539325)) (node (lf 1286173) (lf 1728707) (lf 139104396091565) (lf 131951999451166)) (node (lf 100617059377319) (lf 1504246261309063238) (lf 1711436585663037500) (lf 138551351017536))) (node (node (lf 10134610055) (lf 62126769446929) (lf 1558295504352788506) (lf 3342667)) (node (lf 14161436819) (lf 846779546229620890) (lf 893029) (lf 9664659472)) (node (lf 14966579355) (lf 1646665) (lf 1657386792527921232) (lf 1876003)) (node (lf 3825606697) (lf 44535523123217) (lf 3326211) (lf 16913031292))) (node (node (lf 11476770955) (lf 8855301943827497320616) (lf 68725987057755) (lf 3514795)) (node (lf 1253401) (lf 95509714816837451367415836) (lf 66528037642281) (lf 133051108442136)) (node (lf 15100780689) (lf 99739700883462732043010058) (lf 133605898215603) (lf 11677925422)) (node (lf 129205167038635) (lf 132505178595473) (lf 3522841) (lf 983126))) (node (node (lf 43433863553039) (lf 7852171315) (lf 139103053766861) (lf 3375473)) (node (lf 85232590957988797898440714) (lf 139100905906333) (lf 1071986469458690218) (lf 131951865233436)) (node (lf 1466531) (lf 7315497035) (lf 1135041811574325428) (lf 12483076154)) (node (lf 7315267629) (lf 1089990970752647314) (lf 3326245) (lf 15705350250)))) (node (node (node (lf 1335443) (lf 1071953480082833550) (lf 53332287348821) (lf 3375425)) (node (lf 7674638247921714299016) (lf 35737953542169) (lf 193520556802128) (lf 86871082516496)) (node (lf 10478164998020038606868) (lf 1745091) (lf 9298240007367613317292) (lf 11678277678)) (node (lf 12282306727) (lf 114912858300615) (lf 139104664527037) (lf 14630469699))) (node (node (lf 13355901063) (lf 106114751783081) (lf 121510733439179) (lf 3490127)) (node (lf 17044108140563) (lf 102816283967642) (lf 1941733) (lf 10939990040)) (node (lf 10671595665) (lf 7047159881) (lf 132507192074449) (lf 16107044899)) (node (lf 11879653543) (lf 62128917192781) (lf 3547567) (lf 15369617486))) (node (node (lf 13624270987) (lf 102816619602099) (lf 68725718605853) (lf 3342691)) (node (lf 10330573028832560988168) (lf 139101174472891) (lf 16175145129) (lf 10469269532)) (node (lf 15101075609) (lf 129206509478091) (lf 1099011914909499570) (lf 113261912113206)) (node (lf 129204361715851) (lf 132505178546321) (lf 3490077) (lf 15369715802))) (node (node (lf 43433863667727) (lf 4094074901) (lf 139103322218701) (lf 3539313)) (node (lf 102814874558603) (lf 1581121) (lf 68727060930667) (lf 10940039198)) (node (lf 1384611) (lf 6241755149) (lf 942167) (lf 12483231802)) (node (lf 12684992683) (lf 6241820693) (lf 3326247) (lf 1876088)))) (node (node (node (lf 1006706695) (lf 35737416622121) (lf 66526426882073) (lf 3522881)) (node (lf 1812127763) (lf 66524816023577) (lf 15101321425) (lf 113259361976336)) (node (lf 14832607389) (lf 1745101) (lf 16175194287) (lf 12886237248)) (node (lf 11745419399) (lf 8191291231262545068174) (lf 139104060407996) (lf 1876163))) (node (node (lf 84122371432583) (lf 106114751766673) (lf 999920078253867210) (lf 3391835)) (node (lf 47830836371463) (lf 35738222026781) (lf 16040878247) (lf 13087473688)) (node (lf 12953313433) (lf 15638012103) (lf 1085498367919587504) (lf 1335416)) (node (lf 1044931881915957384) (lf 62128917192721) (lf 3178765) (lf 138552290541646))) (node (node (lf 7453250302387237781643) (lf 102816619585683) (lf 53332555702301) (lf 3359083)) (node (lf 17044376608779) (lf 139100906021037) (lf 1630362445917470794) (lf 13087506460)) (node (lf 1008911880251736208) (lf 120410416439435) (lf 68727597867061) (lf 131953610063926)) (node (lf 8633859947400709554314) (lf 8855378520966094717072) (lf 3440927) (lf 138553095848026))) (node (node (lf 113811198713999) (lf 16443220149) (lf 8265136760400524181660) (lf 3342711)) (node (lf 102815008776331) (lf 175926223011888) (lf 110016824868412175078228012) (lf 105563719991326)) (node (lf 1482921) (lf 15906480331) (lf 8121131097) (lf 12885606464)) (node (lf 15906349229) (lf 16443416787) (lf 3506479) (lf 133056611369066))))) (node (node (node (node (node (lf 1138823) (lf 138554572243056) (lf 1138823) (lf 1138823)) (lf 1360113478899417102) (lf 5973401683) (lf 3359035)) (node (lf 6420178585566483398790) (lf 12282380454) (lf 14967070927) (lf 3391869)) (node (lf 6862900449933387776138) (lf 811075) (lf 139104127639757) (lf 123155906297886)) (node (lf 1026919682631073954) (lf 15906480269) (lf 66527500640313) (lf 131954281152576))) (node (node (lf 2617434119) (lf 62125695688721) (lf 1558296054712647754) (lf 3342661)) (node (lf 14161207443) (lf 1414163272302936090) (lf 8929278099347788546210) (lf 128652524994576)) (node (lf 157232243326990) (lf 13893181639) (lf 1958063) (lf 14630469667)) (node (lf 3825541159) (lf 1712209) (lf 3195139) (lf 983107))) (node (node (lf 2885787659) (lf 132503030800529) (lf 1810525) (lf 3408225)) (node (lf 100615985488019) (lf 35738221912093) (lf 130857051930790) (lf 15369175064)) (node (lf 12953297049) (lf 1663051) (lf 64329148424243) (lf 11677646894)) (node (lf 96218878664843) (lf 132505178595529) (lf 3522833) (lf 15704342614))) (node (node (lf 1171471) (lf 1482805) (lf 123709890977949) (lf 3309933)) (node (lf 32437673615379) (lf 139101174472877) (lf 130307900137643) (lf 10469810204)) (node (lf 811043) (lf 8634058123378647646346) (lf 139104664330421) (lf 12482953274)) (node (lf 4094009387) (lf 133604958691475) (lf 3195173) (lf 15033368672)))) (node (node (node (lf 1204363) (lf 97318524477583) (lf 5839151127) (lf 3522875)) (node (lf 10035389090457605750796) (lf 35737953558553) (lf 1843297) (lf 3383707)) (node (lf 51129237069837) (lf 1859779) (lf 139104127393965) (lf 133051511095326)) (node (lf 96218610196615) (lf 1504246261309063182) (lf 1711436585662906428) (lf 13826023502))) (node (node (lf 11208351879) (lf 106114751783085) (lf 122610379350227) (lf 3359055)) (node (lf 1220629) (lf 103366643826858) (lf 958565) (lf 138548129792016)) (node (lf 14966579351) (lf 5973352521) (lf 1657386792527921200) (lf 1876131)) (node (lf 3288670217) (lf 62128917192783) (lf 3350935) (lf 13825130574))) (node (node (lf 13624254603) (lf 8855234388183685070992) (lf 53332555816989) (lf 3539297)) (node (lf 48929945346057) (lf 106115557187765) (lf 62129453998121) (lf 10201530392)) (node (lf 15101075613) (lf 99740291179273090748661770) (lf 134156727894226) (lf 102266795671606)) (node (lf 129204227498123) (lf 132506252353741) (lf 3244315) (lf 16912449622))) (node (node (lf 25840603750411) (lf 4094107701) (lf 121510733389981) (lf 3457393)) (node (lf 102815008792731) (lf 7084401006900703232156) (lf 1071986469458493610) (lf 133051376877596)) (node (lf 1859747) (lf 7315529805) (lf 991347) (lf 15369453626)) (node (lf 4094009357) (lf 1744981) (lf 3162407) (lf 16108003440)))) (node (node (node (lf 1597587) (lf 1071952929991475342) (lf 53332287348809) (lf 3408193)) (node (lf 1204243) (lf 66524816023605) (lf 193520556769360) (lf 95667175669776)) (node (lf 10478164998020038606860) (lf 1679561) (lf 16175194347) (lf 12215148598)) (node (lf 11342766215) (lf 113813078204559) (lf 139104597410012) (lf 14631329882))) (node (node (lf 13356032135) (lf 97318524493969) (lf 121510733439131) (lf 3539279)) (node (lf 17044108140551) (lf 1548349) (lf 2007269) (lf 100065759117336)) (node (lf 12953313437) (lf 5973286921) (lf 132507057856721) (lf 16107462768)) (node (lf 15637749927) (lf 53331750395921) (lf 3383707) (lf 128656685744206))) (node (node (lf 11476885643) (lf 133602945179827) (lf 68725987057749) (lf 3211625)) (node (lf 10268893321) (lf 103916399665309) (lf 132506789159081) (lf 100066027552796)) (node (lf 15101075601) (lf 129207314784459) (lf 133605831098546) (lf 12214517814)) (node (lf 129205167022219) (lf 132506252353681) (lf 3522845) (lf 128657491050586))) (node (node (lf 96216999387275) (lf 7852236853) (lf 139103322218653) (lf 3309941)) (node (lf 120407060603019) (lf 35738222010417) (lf 62129722712141) (lf 95668115193886)) (node (lf 1417379) (lf 7315496973) (lf 712759) (lf 138550948364346)) (node (lf 15906218155) (lf 7852433429) (lf 3359023) (lf 16912449637)))) (node (node (node (lf 2617319431) (lf 26941189333009) (lf 66526963769429) (lf 3547567)) (node (lf 3422773267) (lf 94300641405253634983526424) (lf 1013431976714764496) (lf 9664380944)) (node (lf 8117414155484147122316) (lf 1876173) (lf 1958123) (lf 1597603)) (node (lf 12282290311) (lf 8781587041621250719886) (lf 1958111) (lf 15704342595))) (node (node (lf 92918464454791) (lf 132504104607917) (lf 999920078253867162) (lf 3490139)) (node (lf 47832447049751) (lf 68723839311931) (lf 15235342503) (lf 113259898847256)) (node (lf 12953313425) (lf 13490512009) (lf 1085498367919390896) (lf 16912449571)) (node (lf 1400875) (lf 123709085573325) (lf 3244301) (lf 14630469718))) (node (node (lf 1155085) (lf 133603213631667) (lf 68725987057693) (lf 3391851)) (node (lf 32437673631771) (lf 139100906021021) (lf 1630362445917470762) (lf 113260167282716)) (node (lf 1008911880117485712) (lf 129206509461643) (lf 112434528969722038816768052) (lf 12214796342)) (node (lf 8633913990596238000266) (lf 8855446076609772716176) (lf 3473695) (lf 15369764960))) (node (node (lf 96217938911371) (lf 1098981675319574676) (lf 9298167940976408625308) (lf 3449251)) (node (lf 120407194820747) (lf 175926222979120) (lf 110016824881924623227781164) (lf 13087522846)) (node (lf 1876137) (lf 13758980237) (lf 8121131065) (lf 119859653066816)) (node (lf 15906218125) (lf 14295916693) (lf 3522863) (lf 15704457322))))) (node (node (node (node (node (lf 1204359) (lf 16241328242) (lf 1204359) (lf 1204359)) (lf 1360113478899384334) (lf 5973401671) (lf 3391803)) (node (lf 7600770206283894702214) (lf 12282380438) (lf 14967070879) (lf 3416479)) (node (lf 8043492070650799079562) (lf 1630403) (lf 139104127639725) (lf 15369224222)) (node (lf 1368103) (lf 1695823) (lf 2072701) (lf 133053792796736))) (node (node (lf 4764917767) (lf 62126769446957) (lf 1558296054712647706) (lf 3162443)) (node (lf 12013756563) (lf 1414162721943142426) (lf 827491) (lf 131951059927056)) (node (lf 1288046537603203086) (lf 13893165191) (lf 16040714415) (lf 14631067738)) (node (lf 2751782921) (lf 53331750412365) (lf 3227907) (lf 1597560))) (node (node (lf 1812062219) (lf 132504104607889) (lf 53332555817045) (lf 3473761)) (node (lf 100615985488007) (lf 68723839311917) (lf 1908841) (lf 128653061865496)) (node (lf 15100780697) (lf 58829979639883) (lf 134706483716275) (lf 123156980039726)) (node (lf 129204361732267) (lf 114912858284177) (lf 3375385) (lf 16107044950))) (node (node (lf 25840603766799) (lf 3825639475) (lf 139103053766869) (lf 3342701)) (node (lf 32437673615371) (lf 139101174472861) (lf 131407411962027) (lf 15369207836)) (node (lf 1368227) (lf 5436448843) (lf 1135041812513980596) (lf 119859250413626)) (node (lf 7315234859) (lf 133605361344659) (lf 3260709) (lf 138553498501216)))) (node (node (node (lf 1335435) (lf 1071953480082866342) (lf 5839052823) (lf 3277117)) (node (lf 10035389090457605750792) (lf 66524816023607) (lf 1585320401323098192) (lf 83572547584016)) (node (lf 51131384569883) (lf 11953940565911115726914) (lf 8855504637150434525356) (lf 10604183582)) (node (lf 11745435815) (lf 1504246261309030414) (lf 1711436585126035516) (lf 704579))) (node (node (lf 13355835527) (lf 97318524526737) (lf 122610379350219) (lf 3408207)) (node (lf 954862087250813074) (lf 103366643826842) (lf 1876195) (lf 85772107743256)) (node (lf 999886538786652302) (lf 7047094345) (lf 1657386792527724592) (lf 15704342563)) (node (lf 3825541129) (lf 53331750412305) (lf 3482023) (lf 119860592590926))) (node (node (lf 10403045515) (lf 1466419) (lf 51133398294557) (lf 3162467)) (node (lf 48932092846101) (lf 106115557187757) (lf 13282196222757233557544) (lf 138548666662936)) (node (lf 12953264273) (lf 99740291233316286277107722) (lf 134156727894194) (lf 105565330604086)) (node (lf 102816082649227) (lf 132505178579089) (lf 3375389) (lf 123159932829786))) (node (node (lf 25840603750407) (lf 3825639445) (lf 139103053766813) (lf 3482023)) (node (lf 102814874558611) (lf 9298010295745849426076) (lf 1071985919098699946) (lf 10469965852)) (node (lf 434217) (lf 5436448781) (lf 991319) (lf 128655343566906)) (node (lf 7315234829) (lf 6241853525) (lf 3211559) (lf 16242221170)))) (node (node (node (lf 873787397950750854) (lf 1450033) (lf 66526963769431) (lf 3473729)) (node (lf 1543675923) (lf 35737953443865) (lf 1585320401323098192) (lf 102264245534736)) (node (lf 12684861595) (lf 1745097) (lf 1974511) (lf 12482723875)) (node (lf 100617059360903) (lf 122609439662223) (lf 139104597409980) (lf 15033983072))) (node (node (lf 7305658333200028598407) (lf 132503030849705) (lf 122610245066907) (lf 3424599)) (node (lf 47830836387863) (lf 35738222026805) (lf 15638225063) (lf 102264782405656)) (node (lf 15100797085) (lf 14027399367) (lf 132507057856689) (lf 16241680498)) (node (lf 15637815465) (lf 62128917192777) (lf 3211529) (lf 131955220676686))) (node (node (lf 13624369291) (lf 133603213615283) (lf 53332555767837) (lf 3309929)) (node (lf 1269787) (lf 139100906021045) (lf 1080992018976014504) (lf 102265050841116)) (node (lf 1008893188419813520) (lf 120410282221707) (lf 2007157) (lf 123157516910646)) (node (lf 6862972516324592599178) (lf 8855446076609906966728) (lf 3359007) (lf 131956025983066))) (node (node (lf 113809185431691) (lf 12685058227) (lf 139103053717661) (lf 3342709)) (node (lf 120409073885339) (lf 1441187618913452080) (lf 62129722712109) (lf 100066161770526)) (node (lf 1482915) (lf 14027432139) (lf 1684412238985347126) (lf 13087801408)) (node (lf 12685025453) (lf 14564368595) (lf 3408175) (lf 16913309820)))) (node (node (node (lf 4764803079) (lf 62125695688745) (lf 66526963769417) (lf 3178821)) (node (lf 14161191059) (lf 1531963) (lf 1859683) (lf 119856431841296)) (node (lf 1302559) (lf 1876181) (lf 16040943823) (lf 13825761358)) (node (lf 6715398561535624495238) (lf 8781650092566125297806) (lf 1949918) (lf 15705071722))) (node (node (lf 900812294652502150) (lf 132503030833297) (lf 999920078253801626) (lf 3539291)) (node (lf 100615582834835) (lf 68723570860061) (lf 130857454813382) (lf 10201251864)) (node (lf 15100797073) (lf 15638077641) (lf 1085498367650955440) (lf 16912769148)) (node (lf 58827026571307) (lf 132505178595533) (lf 3326221) (lf 15033172054))) (node (node (lf 9887797121270329483274) (lf 133602945163411) (lf 123709890978005) (lf 3457387)) (node (lf 50029859676187) (lf 106115557138589) (lf 1630362445917274154) (lf 10469687324)) (node (lf 319523) (lf 129207314768011) (lf 139104664576213) (lf 105565599039546)) (node (lf 8633913991695749628042) (lf 1728595) (lf 3490079) (lf 128657893703776))) (node (node (lf 113810124955787) (lf 1499191) (lf 15101321435) (lf 3187075)) (node (lf 120409073901723) (lf 12953559217) (lf 139104396091627) (lf 113260301500446)) (node (lf 1482925) (lf 14832771277) (lf 8121032793) (lf 123158187999296)) (node (lf 1433647) (lf 16443449557) (lf 3162419) (lf 138554169589866))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203635082250e8d 0x1d0227dc4ab09f5 0x1a623a0c2250456 0x1a563a086950446) (w 0x1f943dc83ad0715 0xcdc1cf47419006 0x1a342eb480f8746 0x184a409c6131023)) (q (w 0x204c17d48158d1a 0x1f8421086c8902f 0x3a409048199006 0x1f6438787731037) (w 0x207e0288084903b 0x186a410c0a1055d 0x208e17e861b8b66 0x177c17e85b10c31))) (q (q (w 0x209e06b82ae904b 0x17d2414c4a3097d 0x2044321482b8d1a 0x1254417c125105b) (w 0x20ce41684949063 0x17a2302c68d0c09 0xc3c0b886230c82 0x20de4198120906b)) (q (w 0x1c0241cc8150be9 0xc34274483b8262 0x6d426b483d8612 0xf041e38320907f) (w 0xf1e2b787fc8783 0x1782420c4a309d1 0x192c2e145e18b66 0x852421c6710b87)))) (q (q (q (w 0x6f4158484583a2 0x17d4091820501ae 0xa1a2ebc5b50bae 0x65c144484784ba) (w 0x20ac33548498186 0x213611182fc9097 0x213e2fc866f0bb9 0x200a428c2bb0dd5)) (q (w 0x15bc3f248538ade 0x215e058828690ab 0x125242cc4a309d5 0x15bc3c4485b8776) (w 0x217e074812290bb 0x21863a5856f0e89 0x218e2b785750eb9 0x218c3e585710ea9))) (q (q (w 0x21960e082048eab 0x1b7a37ac6f50df2 0x1ef435f844d0262 0x125424984170842) (w 0x12542c2853090cf 0x184c321866b05fa 0x178c33f85fe8b0b 0x14b22ffc17104a2)) (q (w 0x48a10fc21f0996 0xad44134869909e 0x184c2ee82f90246 0x17d42fc85b50b5e) (w 0x21ae30286128beb 0x21b615e82f90542 0x81a437c4ff0a71 0x1774438c5af0bf2))))) (q (q (q (q (w 0x6642604873824a 0xbec409812490eb 0x1a14343864490ef 0x5a43dc49310f3) (w 0x192243ec7910e46 0x220630c887f8c96 0x18c2441c2fb0926 0x192c31946318cde)) (q (w 0x20b424946338bf6 0x1a143438614910b 0x16c43248492910f 0x16c430c82fa9113) (w 0x3d400b488b8c92 0x1a3431c488d81e2 0x182a447c6430c73 0x1a1c30348918b62))) (q (q (w 0x18f244ac5d91127 0x22343b3463d9122 0x5a446c7610e32 0x3cc393c7950e4e) (w 0x223644680f701de 0x5a448c6390d05 0x5a44bc73f0f56 0x5a38dc7770e36)) (q (w 0x5a394c7290f2e 0xc8238cc7610e32 0xc823bbc4610786 0x1c02239c47308e2) (w 0x10fa44cc70d0ae6 0x17e244dc46b06a2 0x21c430b45f98b5e 0x22761de832090e3)))) (q (q (q (w 0x227e00880150209 0x10ea396c72d002d 0xa8a450c3090616 0x12d42ca48a3849e) (w 0x19f431b48a58966 0x1f342b7880a8c6f 0x14c42d98672914f 0x1bdc2ba87009153)) (q (w 0x1d4438a80168def 0x22ae2d985fc8e2b 0xc82456c5250b3d 0x1a1c342446b88d6) (w 0x16c62d885de8d0b 0x5c430186810bc9 0x215642a87be8bbf 0x1c8e3e187230309))) (q (q (w 0x165a457c61f061d 0x612458c4b3096a 0x1dca39fc7f70e7e 0x1c3a459c7650ade) (w 0x17aa45ac7010ade 0xab22d6c1710b5a 0x17ae167830103e2 0x22de15780550559)) (q (w 0x81c45cc82b0c85 0x73c39448bb8926 0x18b41c747478e8e 0x1e1a45ec6430b6a) (w 0x1f8a3c3c7890ada 0x15d43ab48bf8ae6 0x230e43c84969183 0x167a438c87105f5)))))) (q (q (q (q (q (w 0x1a3431648c58902 0x18ea463c6430c5b 0x18c42ee48c98d0e 0x14f2465c38f0c63) (w 0x232c09248cd8a12 0xe640298084919f 0x9dc14240858742 0x1fcc2b787c291a3)) (q (w 0x23560cc821491a7 0x204293839f00b2 0xaf415d86f091af 0xc1c18684c491b3) (w 0x2096412812491b7 0x177e3f885df0539 0x1c4e3898743002d 0x1c7e3c6871f002d))) (q (q (w 0x1d0e37180df0f9d 0x237625784b50a99 0x237e04081cf0421 0x23860c582330425) (w 0x238e16682530559 0x239605f825b050d 0x1f3a473c5af0cd9 0x23a637187e708a6)) (q (w 0x23ae0f981fb09d9 0xf7618b831b07b9 0xe82346c68d0cb5 0x70415248ed864e) (w 0x88417e48ef857e 0x23ce425852c91e3 0x205617c88150cb5 0x144247ac88705f1)))) (q (q (q (w 0x19fc2d045118966 0x5c400185e311ef 0x81441c82fa91f3 0x168c2d0800291f7) (w 0x16d432d84dc8b43 0x16d601983a08b47 0x17da32dc1f103b9 0x11f247ec6070d0e)) (q (w 0xa3c36648ff87f2 0x21ac152428f851a 0x1dcc0e0874a90d7 0x240e1e283209203) (w 0x1a0a2d9c5b30c19 0x15c277460d8c0a 0x13c4275490580aa 0x14f419f83d8920f))) (q (q (w 0x14c27749098a76 0x13fc275490b80a2 0x16be2d78616921b 0x19b2487c40108f5) (w 0x19b617e85af8b5e 0x11aa488c4ff0b29 0x244e21d846b88ce 0x197a479c8f30409)) (q (w 0x9ec2ca465f8cde 0x7dc10849158b36 0x70426f491783e6 0x1976343865c9233) (w 0x14e248dc4f10b35 0x212c102491d89a2 0x247e27885389097 0x110a490c4010b35))))) (q (q (q (q (w 0x189a491c3090616 0xd2c30f86278cfe 0x117c3bb4925861e 0x249e1e4849c8eef) (w 0x1a9a494c53f0f09 0x88c3a4c7490442 0x1a543a4492b83fe 0x24b6279858e8e93)) (q (w 0x14ba148c2910f11 0x1184190492f89e6 0x24c615f86d888c3 0xc82499c1f705d9) (w 0x117c230493587f2 0x181c343862e88c3 0x18be1e1889c8c0f 0x17f244ec84b0a5d))) (q (q (w 0x1acc00b45fd9152 0x23dc30f46b38d76 0x5a35dc30f0006 0xf44190417382e6) (w 0x22a612e828a87a3 0xac247bc25d0565 0x38c36f4937859e 0x222c24849398f7a)) (q (w 0x19c632586709117 0x10f449dc4010a99 0x1064248493d87c6 0x216628e8858927f) (w 0x2506090882d0921 0x250e22183790879 0x15524a2c0b70241 0x1a1c2ec494784ba)))) (q (q (q (w 0xa8c44a81229293 0xcdc261494b857a 0x128c2a6494d867e 0x254644a82a4929f) (w 0xbe24a9c0dd128a 0x15242b449558592 0x3fc157454984f2 0xe34463848e92af)) (q (w 0xa419e803e891f 0x18ee4a4863a8053 0x10a21e8c3cd07a1 0xab24a4c34701be) (w 0x48a4acc27904f6 0x1a41d7895b9066 0x257e06e812092bb 0x258602b804f073d))) (q (q (w 0x109c447c88f0921 0x259628284e892c7 0x153a324c6710c91 0x231c1c5467184ba) (w 0x75447b438b892a 0x25a626984c092cf 0xea424a496b8326 0x25be0c8828892db)) (q (w 0x482312c625061d 0x1114248497181ae 0x144c0ca896892e7 0xd42604195830a) (w 0x25d6443858e92d3 0x4824bbc0650249 0x186c4aa4979905a 0xbc1cc497b8c9a))))))) (q (q (q (q (q (q (w 0x25ec248497d873e 0x25fe15f82a292f7 0x48a4c0c3ad0925 0xeb42974983905a) (w 0x21ee43d858e930b 0x187a4c3c0bd0241 0x187e187864f0cfe 0x167a4c4c0a5050d)) (q (w 0x223c212498b8a3a 0x130401a8328884b 0xc9c262488f897e 0x12fc41f84c4931b) (w 0x263e07482a6907f 0xc3a4c8c0b10249 0x9e42b546238c46 0x167a4c9c54d0aaa))) (q (q (w 0x22f424a49958a2a 0x265e2228492917b 0x1652233c4670b29 0x266e2af899988e2) (w 0x249a4cec0d7084d 0x1a409149278902 0xa1c0188284933f 0x1a446581229343)) (q (w 0x98e0b582629197 0xfa20cfc167033d 0x12d42b443e98616 0x12960b684a48ad3) (w 0x75a194c3070651 0x5a40ec41d782d2 0x7760b481dc83b3 0xd820edc16903b5)))) (q (q (q (w 0xc2c1f543618612 0x159e25a856687d7 0x15aa130c16b04c1 0x5a40ef456b896a) (w 0xd96184836483bf 0xd8a287c4b30a1d 0x12c426b43638612 0x144e259851289af)) (q (w 0x1d2244dc4851135 0x5a432d474985e6 0x152625a85488cb7 0xd321a7c303069d) (w 0xc0c1a5434d8606 0x133e25484ce8697 0x9422aec4ad0ab9 0x12ac27e425182c6))) (q (q (w 0x6260af818889fb 0x237a0b2c1650941 0x30c4b744a18a4e 0x17fe0b185fe91bf) (w 0x6522efc7390bbd 0x16a400141958012 0x16ae2d580028b53 0xa2d2c5a50005)) (q (w 0x178c0b840038b4e 0x178e2f281708b4f 0x5c22f2c5e702e1 0x188418741718bd2) (w 0x15de33d8576861f 0x17222e8c6870ba1 0x19bc2e045c98cfa 0x174e32585d28b83))))) (q (q (q (q (w 0x172a2e2c61d0b89 0x18742ea45cb8c3a 0x179e33f864e8bab 0x18a22f4c67f0bd9) (w 0x1a042d245ed8d02 0x178e34085e28b4b 0xa187c681061d 0x19a42f240038cf2)) (q (w 0x16a632085a88bcb 0x16e230ec6410c45 0x18442df45b98c22 0x17ce30885f28b7f) (w 0x5a2d5c6110b55 0x5dc00b416782ce 0x5b60b6801682ef 0x5a0b4c169002d))) (q (q (w 0x5d400b416b82d6 0x1846379801682eb 0x5a310c737002d 0x1cec00b46238e6a) (w 0x5e39880168c53 0x612004c0090309 0x4c0c2400f801e 0x61638e81848027)) (q (w 0x596253830502c9 0x1292182c79b0e59 0xfec2a444a5895e 0x5b6186816c8a93) (w 0x18420c2c79b0309 0x1e8c31046118dfa 0x188e3d086228c43 0x5a314c7a70c51)))) (q (q (q (w 0x12cc0ca40178f3e 0x190605583e8832b 0x5aa325c0e312fd 0xbe2327c00f0012) (w 0x1540ed46698576 0xd5e1ab843e8cdf 0x155233cc3f91275 0x48a1fdc54f07f6)) (q (w 0x19ee1c886318c62 0x144233ec5170b3d 0x19fe29c853f03f2 0x143a340c63b0855) (w 0x1a1e4cc859903f6 0xaba379c5230b3d 0x2e42d540ed81da 0x16b238ec1250176))) (q (q (w 0x3140b642c7858e 0x114c4a4472d818e 0x1cd605283e88e63 0x154239bc05103b5) (w 0x18c41c6473b87be 0x18c23cdc0690c63 0x25123cfc0690762 0x31414347a181be)) (q (w 0x93c14347a384be 0x2526169859a9277 0xbe24b7c19d0511 0x18ec213497f8c36) (w 0x192c2a284269333 0x204c17c45458b1a 0x7d428949a38242 0x59a4d3c4ef134b)))))) (q (q (q (q (q (w 0x93c42b49a9805a 0x267e06e899e9357 0x167a4d6c4f30a55 0x15124d7c4810a3e) (w 0x109a2a2c45301c6 0x166a4d8c0df08a6 0x11e419049b384f6 0x26de2cd89b588ee)) (q (w 0x14e24dcc4d1097d 0x14ea4ddc33b066e 0x20a24dec53d067e 0x128c4c948298a3a) (w 0x270643f8490937f 0x153a4e1c51d1081 0xa224e2c2550ac2 0xd5427449c78326))) (q (q (w 0xeb424a49c98a02 0x21be28a886e9397 0x124232cc5ad0cb1 0x13024e6c2f91102) (w 0xac24e7c4c50676 0xaec44549d185a6 0x274e07b82ae9117 0xac24eac8850241)) (q (w 0x72c28949d781e6 0xac24ecc4ef09d2 0x26c24edc2cf0396 0x97414249dd9192) (w 0x26664cc812093bf 0x124a33bc5ad0ced 0x11a419049e188ba 0xe0c4d2446988da)))) (q (q (q (w 0x21ea4d2c4e909de 0x67a43dc45d057e 0x278e26084bf006a 0x223a4f2c50109d1) (w 0x166a4f3c4bf0672 0x4924f4c50711d6 0xbe2066c08f019a 0x3c421e49eb857a)) (q (w 0x27b615e82fa81e3 0xaba4b2c35512c9 0x166a4f7c2d504a6 0x27ce28389f185d6) (w 0x16324fac50d0b35 0xf9c2aa48f591ea 0xce41a0882893ef 0x209e12e88268673))) (q (q (w 0x25ba30fc61f02c9 0xdfc19049f98186 0x27f620c849493f7 0x26b24ffc25d055d) (w 0xe9448f49ad875a 0x28062858596923f 0x19062a686410a9d 0x1512501c2cf0601)) (q (w 0x7d40eb4545857e 0x22bc313834c940b 0x281e13d82ae869b 0x10fa504c6490a5d) (w 0x1441cf446988d2 0x283619283989417 0x279628f835313c9 0x16b2507c5590b19))))) (q (q (q (q (w 0x492113c2270452 0x99c2ff40bd817a 0x187433a855c8453 0x157633b855c8ceb) (w 0x162413a83f10ce9 0x14642cf42758b1e 0xefe1df890287e3 0x12522c4c8230c99)) (q (w 0x6744c64677882e 0x3c61f380f09047 0x240e0ce83270985 0xc82508c35d03ad) (w 0xc6c2874a138702 0x285e3248530942b 0xa9250cc3bb10b6 0x2dc092463d8c7a))) (q (q (w 0x287612782849437 0x165a50fc5610b31 0x85c1804a2183f2 0xeec504885a9447) (w 0x285e50b84949413 0x20fa512c0e3084d 0x2940b34a278946 0x66c1094a298062)) (q (w 0xa6c2c484949457 0x28b60de82048b13 0x1d724bdc45d12f5 0xaec17d4a2f8536) (w 0x28ce02a81689463 0x163a51ac4a309dd 0x25d44f64a37857e 0x16be2d7892e92eb)))) (q (q (q (w 0x28e6210829b1399 0x28ee07280e70b55 0xb0c17c82710b19 0xaf443589ec947b) (w 0xdb61b684fc947f 0xbe2445c44d1115 0x2332520c2b70526 0x86c0b848cd879e)) (q (w 0xa642d64a438432 0x291e07b82b0948b 0xffe1ff83f70a99 0xffa03cc0790425) (w 0x2041d14a498946 0xfde1fb83e89497 0x852526c2770b31 0x10ea32dc2130cb6))) (q (q (w 0x1302527c43f0152 0xdec1b04a51831e 0xe32529c4ef09d6 0x128c4d34a55918e) (w 0xd0419048419082 0x128c28e8a4913ce 0x269e0c7820e8683 0x279e15880a70559)) (q (w 0x81252bc1f70a79 0x38c4774a59844a 0x297606f812294b7 0x226c52fc3250641) (w 0x23bc306892c9137 0x11ac21e460d857e 0x298e0c3820694c3 0x230e1dd88c31259)))))))) (q (q (q (q (q (q (q (w 0x14ba532c8ab14c5 0x22ac1024a6789e2 0x7044254a69837a 0xddc1ec484b925e) (w 0x21ae43582fa94d7 0x27ea536c0a302d5 0x27ee221843f07f2 0x15542a6827904c1)) (q (w 0x7960f288f894df 0x16be11585af13d9 0x852538c1990511 0x67a539c16902ce) (w 0x67e25f84c5036a 0x23b253ac8fd0549 0x23f415048ed8a46 0x13bc50284e891fb))) (q (q (w 0xe7c19b89fa940b 0x192424b4a778746 0x11743064497925e 0x29e611286968c93) (w 0x165a53dc4f109d9 0x20e41014a7d84f2 0xc2de805e9073 0x29fe28a8a048b7b)) (q (w 0x822540c2bf0dd5 0xbc26248fd91fa 0x8844f6402f805a 0x29a6534864c9507) (w 0x29ea542c0330989 0x61c50e4a7b837a 0x16cc10182a1143b 0x31c5364a879156)))) (q (q (q (w 0x2982544c289050a 0x13ba530c32107c6 0x23ca1bdc4eb06f6 0x1cc34948f38446) (w 0x19c34d4a8b80d6 0x1252546ca8b0dfe 0x1b7252ac3ad14aa 0x2a3e3b186ff01ba)) (q (w 0x1dc438580dd0dd5 0x145428184ea9523 0x19b6111866c9527 0x188254ac3ad0719) (w 0x2a5e3f7800f0012 0x2a66119822d0011 0x1db400780090e31 0x2a6e07f82b28e33))) (q (q (w 0x83a54ec5250421 0x3c004816902ce 0x13c4d44a9f830a 0x258a4d4c211041e) (w 0x4c38c4aa187c2 0x26a64f389a88e33 0xac254fc013153d 0x3c30849a99352)) (q (w 0x1c1c00987070012 0x3c009871a9547 0xa2a3c0c7810012 0x1442552c1970186) (w 0xe0629d853f0702 0x144615981f3055d 0x1312553c9cf0651 0x128c2604aa98946))))) (q (q (q (q (w 0x2ab61fc83e89557 0x196a490c9210ad1 0x13aa557c215038e 0x14840e38ab18a0e) (w 0x159e49085669567 0x24861d783bb0f6d 0x2ad6225844d0de1 0xe3255bc3d10a7d)) (q (w 0x13fc29d4ab98c5a 0x16b432981649577 0x110c4a18362957b 0x250e2908a5286c7) (w 0x1f6a55fc51d0985 0x2b0655a86e108ba 0xe8a3fdc5590ff5 0xe0c2874ac38a46))) (q (q (w 0x250e0e88942958b 0x1cea422c5211089 0x2b04474473b8aae 0x165c562859891d3) (w 0x2b1e23f83e8958b 0x28aa564c4211411 0x63403c4a2b805e 0xac018821280f3)) (q (w 0xa14536859d031b 0x11ac23d4acb8512 0x10044da837f08e6 0x2b360e38a9288e7) (w 0x7619a801d0071 0x9ec4ac8055055d 0x7e41074acf84f2 0x772568c59d03ea)))) (q (q (q (w 0x291a569c21300a2 0xb4c1804a4785ba 0x1c362b9870c95ab 0xe3c19a801f0071) (w 0x7e1d7808f092a 0xe627f89b31221 0x11ea488c5171239 0x11cc2cd491d86fe)) (q (w 0x15c08244738b2e 0x2b5e28b853e9367 0x10a256cc3d10939 0xf4c1904adb868e) (w 0x2b7e174859895bb 0x18040c4816f04a1 0x8c04e85a90be2 0x80c10282a1054a))) (q (q (w 0xbdc309882b0c0a 0x11c152416f8382 0x11e4158605040a 0x70417b816f0c26) (w 0x11e0e0804682df 0x278a128c1c109b9 0x1c1f442f789ae 0x18cc10346018652)) (q (w 0xd84002832895c3 0x2b9610b809295c7 0x140628084d10641 0x2b9e2a783fb0ad5) (w 0xe72574c4450b35 0x14fa1cdc39b0b3a 0x106c35b439d8a32 0xcfc26b4aeb8ee6)))))) (q (q (q (q (q (w 0x1f7420b87f295db 0x105c20d86c295df 0x1b3420c87e48d87 0x108435f46c38d86) (w 0x2bc636187cb0f7e 0x1eb2579c3470ffd 0xc0257ac6bd0832 0x83a57bc22d05ca)) (q (w 0x28c1314af980a2 0x167a131c289050a 0xeec4f04afb8a42 0x53c0a286930da2) (w 0x2be657c821293c3 0x2bf6121823d1545 0x2bfe0db81b50425 0x1d4e3ad83ad0ea5))) (q (q (w 0x2b4127855704f9 0x1a1408982a30b1a 0x2b615f85d11126 0x9f603983ad12b5) (w 0x220a2b2c5650641 0xc34252475b8576 0x220e1858a28894b 0x724e4c5151391)) (q (w 0x157c233401d834e 0x193e009864e88cf 0x2aea4d3c525134d 0x12cc2804a298a2a) (w 0x237646e89928a03 0xd3233ac4ad0ce9 0x248c4fd43038606 0x226e183889a869b)))) (q (q (q (w 0x29da4c9c1b50511 0x1404549fb890a 0x1641b040898112 0x193a045c4e909d6) (w 0x1474420464f830a 0x289e28e8a269083 0x1c624f0c13b13c1 0x1c08247198eda)) (q (w 0xa5c2d34105800a 0x23523b6c5a1058a 0x25a419448d58a4a 0x27024b4c8290946) (w 0xebc3564a7788ba 0xebc36e4abb8f76 0x7d40ee4b018d22 0x22a581c20f15f2))) (q (q (w 0x12bc582c31d0966 0x1efc43d87cc960f 0x12cc29d487b8dbe 0xac1444b098962) (w 0x2c360c281669617 0x2c3e26089cf09ad 0xd5a588c4870b3d 0xd5e0088a6108d6)) (q (w 0x13ac274805903ad 0x1640f881d69627 0x133a58ac8591386 0x100c05746598cb2) (w 0x2c5e25d854e815f 0x2c6635083b10f61 0xa1258dc4750b31 0x2c7e12a8b1d8332))))) (q (q (q (q (w 0x2c86275837b0a25 0x3c539c01314e5 0x8b411981851532 0x3c00986289533) (w 0x1312591c7f30012 0xd1c2704aa7954e 0x154e2b18552964b 0x10fa593c0a1020d)) (q (w 0x19bc1574b2988fe 0xb340bf88e30cdf 0x2cb612183009657 0x247629e855f1239) (w 0x277a597c50b0b35 0x159c5004b318326 0x7d41564b338a16 0x1fbc2ac87f6966b))) (q (q (w 0x210c0474b378fe6 0x3c009816c9087 0x193a59cc4af0012 0x4c0b34b3b84a6) (w 0x2cfe1168a02967b 0xb34471820b0601 0x17962f2860e91c7 0x41a307c2330601)) (q (w 0x279e4f382b100ae 0x27625a0c5271189 0xc4618683090622 0x16aa4ecc4850885) (w 0x18425a1c0db01b2 0x2cea5a2c8e51092 0x2d1e15982b105b2 0xaae16a82530555)))) (q (q (q (w 0x2d2611d82411675 0xa1a5a5c25d0559 0x2d3612e89df0062 0xc40c88b3b050d) (w 0x2d3e2b385968323 0x15a25a8c3b1125d 0x28565628b4f142a 0x2d4e00580110c21)) (q (w 0xaaa016c02d1615 0x28414342ab81e6 0x2d5629084ee9617 0x211642285211215) (w 0x2d5e50a81f9169d 0x2d6659081f909d5 0x2c3a5adc2250d25 0x2bfc59d4b5d836e))) (q (q (w 0x2d7e0cb802d050a 0xa1c14481931675 0x2d8e335892e96c3 0x2a8a5b2c193154d) (w 0x2d9e16782cd0326 0x1cee213873b0b19 0x21e62488879141d 0x22625b3cb670509)) (q (w 0x2d9e37b8b6704ba 0xaba5b4c5231189 0x281c3384b6b85ae 0x2db62428328940f) (w 0x1b1400780130d65 0x492359c6c50012 0x16745154b6f881e 0xcd420988349457))))))) (q (q (q (q (q (q (w 0x124c1b981ed035e 0x23c17d82fd092a 0x17043098643011a 0x5a0d7c5dd1022) (w 0x1fac009800f0012 0x7b60c58288802f 0x2dc6009800902d1 0x1c7a5b9cb3915cd)) (q (w 0x1ecc009800f0012 0x1ac1a3848e96eb 0xa240618156891f 0x3743704b779512) (w 0x2dee091885f16f3 0x1a5c3b1844d091d 0x1dbc36b87690ece 0x2de60748b78891f))) (q (q (w 0x1b42486c5151219 0x1b5a5bec0e301d2 0x2dc3b24b7f81be 0x217a5c0c6b70df2) (w 0x8125c1c205109e 0x4c54b48b99172 0x814319838c970b 0x2e1e0338b828c67)) (q (w 0x12343b183af091d 0x19c42f448f8d2e 0x2e1e0e08b869713 0x20ba1cec3cb0739) (w 0xe42417c98100e6 0x72c5584b8b80e6 0x2e3611182fa9563 0x133a5c7c3850a25)))) (q (q (q (w 0x20840b341a98352 0xa1c018827b159e 0x21ca018c279050a 0xda41814acf80e6) (w 0xda603981248607 0x2e4611080671049 0x1a5649586950f09 0x982495c4f304a1)) (q (w 0xc4c46e4b93801a 0x2d2a46ec30d0616 0x15425cac2cf0392 0x139c0ed4b9784ba) (w 0x18f421444e78a4a 0x1f3458d86de8c7b 0x2b4258dc2bd0576 0xa540b74b998332))) (q (q (w 0x15c62b68571056e 0x179c33581650b45 0xa642c085a70a5a 0x61c58745a38ada) (w 0x6f40eb820302f2 0x14744e1885900b2 0x16222f3c1ff0946 0x1afc3df87cb15e2)) (q (w 0x2e6e03381228b13 0xb1a5cec4550c39 0x8d439142c38586 0x9c433a42c7845e) (w 0x162c17c845908aa 0x1892138c4f3125a 0x256233ac45908aa 0x277c573888303aa))))) (q (q (q (q (w 0x19c412e8947108e 0x107e20f896c92b3 0x2af24b6c4591739 0x15662c585590ab6) (w 0x1a722adc19b1319 0x6645ae498d8286 0x8c0c4487590ea 0x187a011c203040a)) (q (w 0x116422a8543076e 0x239c496858b125e 0xbec30a86170d0a 0x14ac19984948a87) (w 0x13cc2a1452b876e 0x13ee0f384fa8a87 0x213415c82b71489 0x2c3a30fc22305f6))) (q (q (w 0x2492522c4c115fe 0x112c22c8455075a 0x21fc496892f0a56 0x185c30c868511ce) (w 0x249627982fb0c2a 0x8a55ec9cf0641 0x8a2f4c5a70bd2 0x18742f9866509f6)) (q (w 0x132420e83710c4a 0x14bc24a84930996 0x1864473887f0a62 0x128c3e443718c2e) (w 0x1252264c7cb0ada 0x239c43f85310afe 0x260a265c6170c32 0x124a27dc49301ae)))) (q (q (q (w 0x117436f45f38896 0xad4168892d15ff 0x1ef4074870096bb 0x2e7e0398122973b) (w 0x27024bec35912f9 0x163447a86890b06 0x15f42bd89cc8d13 0xd6c1cf457b8d12)) (q (w 0x39c2d0468980ee 0x1406280853c91eb 0x14f24e0c0dd0dbd 0x2e8634e89cd87aa) (w 0x19ac341852b04e1 0x1984346861b10fe 0x9c627984dd0cc6 0x137611b82310e45))) (q (q (w 0xfa2295c1371271 0x1b7a5d1c55507f6 0x232439d4ba5826e 0xb8c391473b8d0a) (w 0x2ea60a4869c974f 0x17ca5d3c2df174d 0xcb435d45f38776 0x10c1fa80970042)) (q (w 0x1244249858d06de 0x45408981230242 0x174c2d8887f0d06 0x1174151860b0c0a) (w 0x1c8a021c2bf01ba 0x28a204bc2e905d6 0x26f44da432d89a6 0x2ba21b7c50b0b36)))))) (q (q (q (q (q (w 0x21fc297849309e2 0x1aee30b861911ce 0x11aa20ec41d0c49 0x287c3914a29937a) (w 0x11345124a1f812e 0x2ba6029887c944b 0x1a723adc44d0eb5 0x12243d64bab8f3e)) (q (w 0x2ebe1728722975b 0x88c15e85431255 0x24ae1128ba88a87 0x2eba47ac0e511e9) (w 0x25344884ba985c2 0x2ac1304baf8a2e 0x2ece2af85989763 0x145627f85150a79))) (q (q (w 0x8843e3869d07aa 0x2af21eac2170446 0x2af628e84a30abe 0x8125d2c2bb1749) (w 0x3a439d4bb5909e 0x6f451f4bb78896 0x28ac46a88f5042e 0x1e3c553802f0032)) (q (w 0x1d540cc87650e42 0x1c451d48f58a4a 0x1102515c121024a 0x235400c844515d2) (w 0xa8c0de80d71476 0x93c12f854b10da 0x23d451580b10516 0x1eb420f8675115e)))) (q (q (q (w 0x11543de88ad090a 0x15ec0cc844b08b2 0x1864408860510fe 0x1f043c782f90c26) (w 0x1d9415e87bf0e42 0x26b2436c7550f96 0x112c2bd48f58cd6 0x149458889ad8f7a)) (q (w 0x1f2c3b282bd0f7e 0x26b2436c86d0e02 0x150c3e349ad890e 0x1e3c4c5867d0f8a) (w 0x1d142a1c7650f82 0xbe4309868d10da 0x1efc3b287cd057a 0xe440e0834e9457))) (q (q (w 0x189c01280270412 0x19d445780e71476 0x1cc20f8123024a 0x11543de84850f5a) (w 0x28ac2bd844b08b2 0x2044415862d10fe 0x1e3c17c86130c32 0xaf43df87210f82)) (q (w 0x21b43a287cb0eca 0xd1c31e40278f9a 0x88c33e87c6869f 0x1e3c4c587c502de) (w 0x1d9415e827f0e42 0x21b43a287550a82 0x1efc0138701135a 0x1f2c3b287cd057a))))) (q (q (q (q (w 0xe462b687ca804f 0x1f2222ac13115fd 0xe443e444598ada 0x2a9a013c0270723) (w 0x14c46a46278946 0x152c220863d80b2 0x30c5368aa701ea 0x12140cc8a71163a)) (q (w 0x112c22e87bd0dbe 0x22b42ce857b088a 0x1afc3b282bd0f22 0x1efc3aa87cb0536) (w 0x242c02a89fa90db 0x23d43e349ad89de 0x262c33e868d0f8a 0x148c3d685810a86))) (q (q (w 0x1f2c43687450b3e 0x25b452145438f7e 0x184c32189ed083e 0x1f342a1802691eb) (w 0x1f1c28188588a87 0x6f40e082230f8a 0x64c15082070e46 0xa241278255030e)) (q (w 0x181409280b1050e 0x1cc47a88111056 0x1ef42a184850f5a 0x21b43a2857b0896) (w 0x1c843e0878f0e02 0x1d943e682bd0f7e 0x1d543e58027052a 0x1efc22a857a852b)))) (q (q (q (w 0x1f3414a8765057a 0x1f2c013829b0d7e 0x7e427640278722 0x249426f429583e2) (w 0x1a340e084f3008e 0xaf411182fb0c26 0x21b61e78adc8a87 0x20ac47aca630511)) (q (w 0xbec43b86130162 0x28ae0e082a0924b 0xa94150809d0451 0x2b76244859e8453) (w 0x2352574c0b11035 0x29b2588c065037a 0x29c41428af9031a 0x241c2c5418d8332))) (q (q (w 0x9e013877a920f 0xa925dcc5170f8d 0x2c46074885f1622 0x206c4d5c9ab0545) (w 0xbec30988110c0a 0xfe439a4bbb81d2 0x15842a88287085a 0x2be456543f984aa)) (q (w 0x2c7c26e818c885b 0x1f2c3aa84590f22 0x1d5239ac7c709bb 0x21d2565c791031a) (w 0x1d143c8818d0992 0x2862264c5290eaa 0x132c17e85810b06 0x2c7c163869d0776))))))))) (q (q (q (q (q (q (q (q (w 0x63410b8875094a 0x1d543e585290f22 0x1cd43df877b0992 0x128c4e242c78e8a) (w 0x132e1e989108993 0x9c3aa84c908b1 0x1c8c0f984728e6b 0x216428a832d137a)) (q (w 0x13fc3c887c3162a 0x1f2c0ff873508b2 0x270a39ac027058e 0x13c43d688591422) (w 0x239c1b8852d075a 0x1e3c30986171056 0x7fc3aa827f0f82 0x141455e437189b2))) (q (q (w 0x26d42cd85990a0b 0xbec15a82bb0dbe 0x13044e784c706e2 0x1e443e187230326) (w 0x128c11185870eca 0x10721b8c7550992 0x124430f83b3076e 0x111443f86130b0a)) (q (w 0x80c2cd85fb1056 0x21640c381bd03e6 0xdc40bc8507161e 0x1c843e0878f0946) (w 0x1f1c11187cb0eca 0x1dec3df873508b2 0xdc63e582c7004e 0xd2a1d9c0671075)))) (q (q (q (w 0x17bc1b383890bda 0x8c24a888b09c2 0x20ac346804710fe 0x184c30c82990b06) (w 0xbec47d816f0dbe 0x1c843c782b5012e 0x1d940e0875504fe 0xbf42c18490808f)) (q (w 0x198c330861b10fe 0x1664278844504a2 0x271424f80470b2e 0x1d543b2817b0ac2) (w 0x247c12840478a82 0x160c346887f092a 0xbec0b786130c32 0x13841b584fc812f))) (q (q (w 0x17dc32e836784a2 0x178c33385ef0046 0x127c04b82b90b5a 0x68426981930982) (w 0x1e3c2b880470e46 0x1efc13f87210f82 0x1d940e087cb0b0e 0x11e2a085290eaa)) (q (w 0x184c14c86050451 0x25e0e082fb02de 0x1eb41d983470c65 0xe941e2869d0b12) (w 0xdbc48887bd047e 0x166c36f89b508de 0x142c04b82b50576 0x1e3c2a0804703c2))))) (q (q (q (q (w 0x1e4439087c30f82 0x7043e5875504fe 0x11e3e584590eca 0xa8415280e10bfd) (w 0x182432f836681c3 0x127c36f866701c2 0x9944e282e90b5a 0x1d5413f87210f82)) (q (w 0x15043b281c10b0e 0xca401e81ba81c3 0x14fc1ce84c3129a 0x14fa01ec4d30326) (w 0x24d20f0c4d107a6 0x15442cb85990a12 0x1c8c12a856101c2 0x1d543c887c3007a))) (q (q (w 0xc8201ec1e10a52 0x166c2cc85090abe 0xad415d86df136a 0xd3a070c7910f86) (w 0x16543de8939088a 0x1eb4190855f08ce 0x11cc1e583cf05d6 0x38401e850b0a7a)) (q (w 0x1d940e087910f86 0x1a7422c803d83c2 0x85c110821b0432 0x11e3e287cb008e) (w 0x5bc27b85810a59 0x185c2b688e7012e 0x166a070c22305f6 0xbf4278858312e6)))) (q (q (q (w 0x197443f861304a2 0x8c2fb85fb1056 0x178c32985ef02ca 0x8e2a081c10b5a) (w 0x138419283450735 0x2c3c2cd849f136a 0x1eb4032818709e2 0xeb44328203043e)) (q (w 0x20ac34688e7074a 0xbf430986170d76 0x1f0c01181a10532 0xad411181c10f22) (w 0xaec36f82b70572 0x9fc3e587c701c2 0x1f0439087650eaa 0x1f1402384590f1e))) (q (q (w 0x1efc3bd87cb06e2 0x26da011c2c7004e 0x14943a240478996 0x145c07087c682df) (w 0x1c843e0878f02de 0x1f2c3aa827f0eca 0x1ac4c686be843f 0x1d9417e88650536)) (q (w 0xeb42c286bb1056 0x148c3e387ad0446 0xaec36f816f0a2e 0x1d943e5821f056a) (w 0x1dec3df851d0f8a 0x19f2011c023004e 0x85c0c6402788fe 0x2c443de416f93da)))))) (q (q (q (q (q (w 0x1d94241847f0e02 0x2044302859f0eaa 0x8c3c8816f0c26 0x1dec3b287cd057a) (w 0x241a0b7c7450eaa 0xa9417c81bd0afa 0x204444986850c26 0x3a403981230bb2)) (q (w 0x120c3d687bd0e02 0x8c33e89af004e 0x128c3bd8765057a 0x162c2bc852c804f) (w 0x1a1447385e709e2 0x184c30a86171056 0x9c3e3822313da 0x1f2c3bd8765057a))) (q (q (w 0x120c23f8b9c804f 0x85c1108ba0843f 0x1e3c27884f9012e 0x1d5413f87210f82) (w 0x1dec3b282bd0046 0x1d9410f859e812f 0x156412842658046 0x86c10c865f0d06)) (q (w 0xa9451f86090c0a 0x25c13281c1057a 0x9c3e280e10f8e 0x1c843e0878f0a82) (w 0x1d9415e875504fe 0x1f340b787cb0ef6 0x217a013c7cb08b2 0x114c39d409780e6)))) (q (q (q (w 0x99626a832082df 0xa92163c25f13ed 0x29c43a2434f8a56 0x217c40d80730162) (w 0x1ef43d687551022 0xf43e443678eca 0x15b43e287c70d3a 0xf5411182210432)) (q (w 0x85c14c8acb0e8a 0x184c01382fb05f2 0x1c043bd87cb06ce 0x8c23f84810906) (w 0x8d45d5403d8b3e 0x14143e28b03068e 0x6643c887c3143e 0x1f1c5cc84590eaa))) (q (q (w 0x1ef43d6875509ba 0x87c24187010f96 0x166c58d847f0902 0x1d9415d86df08ea) (w 0xad401380230ef6 0x24621b3c59f007a 0x298c282436b868e 0x17e41b587c507aa)) (q (w 0x1f242ec85dd0cba 0x1d14039856d0246 0x11d42cd84f106ce 0xad415d8b1b0dbe) (w 0x1e443e187cb007a 0x1c0410f80270ef6 0x1ef424087ad0906 0x1d94011859f08fe))))) (q (q (q (q (w 0xf60c58262804f 0x14743a280e10f89 0x1c843e0878f0a4a 0x1d9415e875504fe) (w 0x1dec01385170f8e 0xa2210fc7cd0f96 0xd9e09281870162 0x182c2fc85b10412)) (q (w 0xd3c38043718c12 0x23ec30980730c0a 0x1cc5c1434f85f6 0x1eb41a78ba50e02) (w 0x14743e281c10a46 0x1dec3b285250e8a 0xd3e3de80270046 0x2ee21cec525004d))) (q (q (w 0xe741d9c7450446 0xd3e1a780270ef6 0x14ba1cec5250765 0x239c43284df0712) (w 0x184c30b882b0d1a 0x166c27885a305fa 0x38415a82b9056e 0x1f140e085230f5a)) (q (w 0x1d1428b87c70a3a 0x1c843e0878f0a4a 0x9c3aa827f0eca 0x87c011834f08c6) (w 0x1dec1ce877b0f96 0x29d44324023804e 0x7bc2de40278382 0x2cc05a8375008a)))) (q (q (q (w 0x257c08a82a50b1e 0x17842ea85b30d0a 0x37415f864d0c8a 0x8840358204808b) (w 0x15bc2b9880681c3 0xa1c10fc25d03df 0x56c0968863069f 0x202c22587d886eb)) (q (w 0x2d1c0e18b3a8713 0xa240f68197060a 0x49406b80b1050e 0x2d7a0e1c8e50246) (w 0x14f429f819715a2 0x1f5c1d287d30e4e 0x124442d84950896 0x12840e188110c86))) (q (q (w 0x61c100430591ca 0x2c41588289037a 0x48c09282b501ae 0x186c45585e105f6) (w 0x1cac3cc8002873b 0x7b40758b470b9a 0x2ec05c8041039e 0x48c09281c30162)) (q (w 0x3dc211810b053e 0x2d1c0e7871e8007 0x1e34216818b032e 0x190c24a83af0f66) (w 0x3dc47280031022 0x8841ce4003890a 0xc141d9c86101d7 0x84c0cb8628860b))))))) (q (q (q (q (q (q (w 0x194033874b0942 0x112c248864d060a 0x1c3c472848b0fb2 0xc1d9864c860b) (w 0x1ee41d78069092a 0x1e243878305090a 0x65c21640038ade 0xc453400b8016)) (q (w 0x22341058b468007 0x8dc59d8aa5050a 0x112c3eb87d30462 0xc1614f849110b6) (w 0x18821d9c1cf13ad 0x82c14480c30ae6 0x239415782b104ba 0x9740cb8620878b))) (q (q (w 0x2c41f082870512 0xf1406b8121084e 0x2dd21e2c8e50896 0x8c411b81cf0556) (w 0xebc24287b70e3e 0x239442d8495060a 0x121438f42ab9092 0x70c1e280690e4e)) (q (w 0x212447283b3168a 0x2c44bb82148387 0x1c6c0d981ed039e 0x7dc17d87810df6) (w 0x18e40e182b505aa 0x1934321861b0bc2 0x212410b88e50556 0x2c403288768387)))) (q (q (q (w 0xad40d981ed042a 0x73c07983b3168e 0x1e2c3fb87110557 0x239442481c3112e) (w 0x15bc3ec41c3842e 0x2d1a1e2c44b060b 0x1ee2124c24903e2 0xf1424283cf8ade)) (q (w 0x19342488495075e 0x218410b8067073a 0x229c00181c3116a 0x3cc5a3400390ba) (w 0x10b4314818b039e 0x9d2005c7a70016 0xed429e84f10ae6 0x17cc2498803074a))) (q (q (w 0x1e9420a87d90896 0x1a2c32684170fe2 0x9d6203838e8387 0x70c24287b9075e) (w 0x884033839d0c6a 0x1c3c577800b10c2 0xaac314400b882e 0x70e10b88e51092)) (q (w 0x201c12483e11339 0xa72155cb4d11be 0x68430982fd147a 0x3cc38e82491022) (w 0x180c15586290082 0x124c1da830f0c4a 0x9fc06587d9078a 0x1ce43f887a511ca))))) (q (q (q (q (w 0xe74345864d0c7e 0x70c4308067042e 0xc8c261429d8f12 0x6dc0d983af071e) (w 0x3dc24282490f72 0x19c1ce8635053a 0x2c10b81c310c2 0x2bbc3c4880b0e1e)) (q (w 0xc20b84150826 0xdd4098886311ca 0x2e2b786aa8007 0xebc3dc40038006) (w 0x70e2488493082e 0xabc15981f305e1 0x204405889708493 0x2cec30982870566))) (q (q (w 0x62c10b822f05f6 0x73c03a82150422 0x1bbc38786290592 0x21242b787f31016) (w 0x213c104407591ca 0x2c40de829d824a 0xa1414382b3030e 0xdd60fa82b08557)) (q (w 0x9c41cd83cb1005 0x127c25e87fd0f72 0x75402c805100e6 0xaac0b38a07037a) (w 0x277c5a682490566 0x23942b981ef04ba 0x1e9c3d2807510c2 0x202c37782c90e1e)))) (q (q (q (w 0x1d60a181390ade 0x4843ec873b0bb1 0xa1c0b380b10206 0x1e9c12e89df169a) (w 0xb2403a81ef01ae 0x202c377870f08ba 0x239409c81430ade 0xe001886310ba)) (q (w 0x48a03ac06710e5 0x1cec3f142719026 0x23a43e78a0f078b 0x1ca42ec81030d0a) (w 0xa1c05880c30242 0xf4e47280d70fce 0x1a7a001c00310a9 0xf560338a8d090a))) (q (q (w 0x124424a83b90ce9 0x1244206897887c3 0x10244cc447392c6 0xe3a239c473080a) (w 0x190c2f0862d16de 0x101c467438f8c9a 0x101e1c784950812 0x2182165c5e50595)) (q (w 0x1286058847594e2 0x21da25ec25d0e19 0x121c37044cb80ce 0x2ad422e84d58da2) (w 0x13f6041821489bb 0x22fa265c2210995 0x10144ee452b84ba 0x105c35545598bb2)))))) (q (q (q (q (q (w 0x19da2b8c1c30922 0x19da2bec6ef1602 0x15f422e880b1576 0xeb435345718ae2) (w 0x24da2bec9210d36 0x2a7a2c2ca0303e2 0x218459f88e11532 0x2a822c4c06500ce)) (q (w 0x1a7c354841701be 0x4822d1c6ab0d22 0x1bbc3ec80df0ab2 0x2cc459c4559882e) (w 0x16242d145bd9746 0xb342c685bd166e 0x48406b82af056a 0x19142f08685024a))) (q (q (w 0x17ac2ac84910c9a 0x87c47482870162 0x238c0e78b0c8ab3 0x35c43082b311c2) (w 0x4940908065151a 0xa142b8864d0bc2 0x168e14380b10bd6 0x105c2dec0df1281)) (q (w 0x1564378880b0fb6 0x30c2d1848511d2 0x51410f82870162 0x218c472813b029e) (w 0x30c51945598006 0x12f414382af055a 0x4ec2ac8b670dfa 0x1566001886311ca)))) (q (q (q (w 0x23022d1c4171005 0xaac3a345cd8ab2 0x1f741e985890566 0x1ca445b82cd056a) (w 0x1f9447282870186 0x1a8438285cd0a56 0x5140a7813b0ab2 0x12143ec40038006)) (q (w 0x70e24881c3082e 0xf4e08d8119055d 0x1ad2295c21f10c5 0x1ae22acc28f145e) (w 0x290a147c28f0522 0xa5c0b842918526 0x162605b836882e3 0x2a5a2e6c12d14e1))) (q (q (w 0x3c5b845d58ae6 0x3c08345e5830a 0x37c23945e78026 0x13fc3fe45ed889a) (w 0x237c00445f39006 0x182616d8b348c07 0x7ba30ac4850609 0x7d40ed84e31746)) (q (w 0xab445b859b01de 0x138e1e982dd055e 0x122438785ed0ddd 0x16f622685bc8bdb) (w 0x1854271856f0bd9 0x167400184850a56 0x97422c44e390aa 0x17d451682ac88b3))))) (q (q (q (q (w 0x11642bd8583056a 0x19c075864d0922 0x14ae3e6844b0442 0x1b7c2f6c2c90af5) (w 0x1d54295869d0286 0x1f2c3bd87cd0896 0x182401886028a57 0x166c2cc80ef10fa)) (q (w 0x9741e982af116e 0x56c16e856d0f92 0x14ac3e587910f86 0x1efc24287bd0e02) (w 0x1d54244886109c6 0xbec02e8ae48063 0x174430982b5022a 0x20441d288b700ee))) (q (q (w 0x4844ea887d0bb2 0x2c406a80c3017e 0x50c36f80df089a 0x122438084850f7a) (w 0x15b43e4825d050e 0x1dec3e587550062 0xab2018c4e30f7e 0x1fbc5c2405d8cde)) (q (w 0x2ce42f284ea822b 0xb6c1ba43d38b3a 0x88403588fa86eb 0x14ae16d8b2e89c7) (w 0x110402c84e503b5 0xabc2cd854906ea 0x11bc16e80f70b32 0x88c4c24375948e)))) (q (q (q (w 0x16741af84ec8a93 0x17d60b382848ba3 0x2292301c009001e 0xc7e18e831f08f6) (w 0xc4245812d069d 0xb4049434f90c6 0xc4c1eb816b0076 0x7e45a58569062e)) (q (w 0x14ac30481fd0a1a 0x1664472817f03ea 0xc4c0b9403b8b36 0x94c32781910ad2) (w 0x646143828904ba 0x30c189c56f0c51 0x40c2cc803b0322 0xee45888e50862))) (q (q (w 0xee01d821f055d 0x40c15489a10625 0x22d403982aa8323 0x6440f7825d079e) (w 0xc24388610076 0x56c01888e50b3a 0x121c2ce800306ea 0x285201dc863069e)) (q (w 0x122a0c8c2b103aa 0x112c3eb421f81ee 0x112c34f42a9900a 0x175c30943138d5a) (w 0x17942f382b2869f 0x8fc514852a87af 0xbf223dc59d0a16 0xe9c20e434f869e)))))))) (q (q (q (q (q (q (q (w 0x124c2488b43083b 0x204443f8123083e 0x166a286c6130c32 0x1892295c59d1452) (w 0x124222dc45b08ae 0x22ea20ec493083a 0x15a6144844d030e 0xa640de82c309c5)) (q (w 0x884035834f0562 0x6842e0801e8587 0xb6417d87230c2e 0x16e416182b505aa) (w 0x193420f84930cea 0x1c0407b80eb0c6a 0x1e3c06581310916 0x1efc1d787210f82))) (q (q (w 0x7e11087ad00d6 0x56c36f84550bd9 0x1a743bd87bf003e 0x4c41ba848a803f) (w 0x686532828881d7 0x121c09688670c9a 0x7c3e680eb02b6 0x1a741d7806b0442)) (q (w 0x1f2c3bd87bf0eaa 0xec43080310f5a 0xb2422e857a803f 0x1072075c7cb0f9a) (w 0xe742d6864d083e 0xb04162834f0532 0x81a161c073056a 0x184c286882b004a)))) (q (q (q (w 0x1cc16182fb10ee 0x13fc22c805c8587 0x1e443e1852b06eb 0x218411187c7042e) (w 0x40c22c82aa873b 0x1c8c46f88e510fa 0x11ec1ce82ab85ae 0x1e3c16182230f8e)) (q (w 0x1e4439087c30f82 0x1c0403981430dbe 0x116a161c8610272 0x20442d68643083e) (w 0x43c1a781230532 0x1cc15a82c1058a 0x942d5845a821f 0x81c20f809b01b6))) (q (q (w 0x2044415887f0246 0xbec43b86130c32 0x166a087c073021e 0x11ec15587cb06ea) (w 0x111408782230f8e 0x1c0403980eb0586 0x50c09c86df0916 0x1dec3d687cb003e)) (q (w 0x1f0c39087910f7e 0x1d54018878f0f82 0x1f6a00fc03b10c2 0x2022018c6e10bda) (w 0x3a4239403b8ada 0x7c431802281d7 0x1b5c2b48766821f 0xaae0988487025a))))) (q (q (q (q (w 0xf54161c31301d5 0x1a7a162c11f00ce 0xe3c24a42c38586 0xebc0d781250812) (w 0xdd61758b2e869f 0x20d21c7c01f1165 0x23c42488299088e 0x184c32183b9076a)) (q (w 0x105c42f8811035e 0x1cf440587db0d5a 0xadc15c87a90fea 0x105c1f04299857a) (w 0x1c943c987db1476 0x48c3ec869f0fa2 0x1864408887f10be 0x21dc17d80bb0c26))) (q (q (w 0xb0c16282210532 0x3ac01887d88177 0xc605d81431582 0x222a05dc19304c5) (w 0xeec0d74299882e 0x1ce435580671712 0xadc2b787a50fe2 0x1aac4088b88835f)) (q (w 0xb0e17d856f0c26 0x15bc3558b870be5 0xb0c15a81af0b36 0x6be18280eb088a) (w 0x6bc161c2210015 0xb162b786ee835f 0xc14075839d889a 0xe3c01881af0286)))) (q (q (q (w 0x121400f802310c2 0xd3c3dc403190aa 0x1e943f887390d56 0x47c546856f056e) (w 0xb0c08f8a8d124a 0x43c01888b30046 0xb120d7c01f10c2 0x37416242c38576)) (q (w 0xbec30988110246 0xd3e03983ce858b 0xa8a162c2c3058a 0x184c17c85df04ce) (w 0x48c2ec88111126 0xd3c2b786ef01ba 0xb1410c821b0586 0x32c45981af0286))) (q (q (w 0x9fc00f802310c2 0xc642a8031021e 0xc40d7c4891169 0x1a6c110888a84cf) (w 0x121c09c86dd0f5e 0x1bfc3b184170262 0x1ac15542c38f72 0x4e434b8221075e)) (q (w 0x22d2155c2c30df2 0xa6434f41318262 0x1bba14cc6ab0d22 0xebc2b787d90eb6) (w 0x4c40ad84870532 0xc413382ab0586 0x7c4308023021e 0x4c609c88b4821f)))))) (q (q (q (q (q (w 0x2a087c031021e 0x218408782210262 0x2154018801f0046 0x43e42e80228063) (w 0x5b200fc01f0062 0x9745a68ba3116e 0xc3418384be8063 0x99e0b68ba28263)) (q (w 0x41a14cc25d169a 0x2daa155c005000e 0xf5a161c00f1676 0x40438f42c58c9e) (w 0x117437641018206 0xe3e13c864e869f 0xed64de8a6b0a79 0xee6175847913e9))) (q (q (w 0x180a1ebc221170d 0x5ac2fa43e18c9e 0x107e22580ea883b 0x1ff222ac7d91016) (w 0x167446644599202 0x22dc4d0816888b7 0x28741044479855a 0x128c5b2447b8542)) (q (w 0x1224381450d8b3a 0x121c3d7452b890a 0x294a2b4c52b0dfe 0x29f45a7457b8b3a) (w 0x7be0f783908b57 0x15ea2dcc19d02d9 0xb5439145c19672 0x179400785c08baf)))) (q (q (q (w 0x1c622e0c4870912 0x166a2f3c2eb05d2 0x4c31145ed88de 0x2c4a2fac00f0012) (w 0x180e2ce84eb03e6 0x18562a68bb10a9d 0x29fa30bc0e30ddd 0x186618680110612)) (q (w 0x180c27483790b35 0x151c2cb461f8b3a 0x136c0de84f1055a 0x188624f84a509c2) (w 0x22a311c1fb09d5 0x2ac230fc59d0c3e 0x8fc34c46338b3a 0x16741d283af0a7a))) (q (q (w 0x197e18a8a268ca7 0x13a4301842f0b35 0x7044c746618b3a 0x1e1428586528ccf) (w 0x198430f4653875a 0x124453489d08c3f 0x1efa218c4450862 0x4ec00f466f8006)) (q (w 0x1aa606e81228d17 0x1ad61a380df0f3d 0x1aee32780131745 0x1a6e37f8b890d35) (w 0x1c2437480730d51 0x2dea376c76f0f6a 0x1d9c3d7870300e6 0xb941708b388e1b))))) (q (q (q (q (w 0x1dcc0e087fc8e37 0x11344428a5c8e3b 0xb941708b228e3f 0x8f4327805c8e4b) (w 0x2d6c385472b8486 0x178410381230e6b 0x193c5d1473d9156 0x1aee24386ba8e8f)) (q (w 0x1d2e13b827b0a9d 0x202c3778a5b0fb1 0x1c323adc7730ffa 0x7043fc470d94ba) (w 0xf6433f47938ee2 0xc6418e84b107b3 0x19fe59c86ba863b 0x257235dc64f16e5))) (q (q (w 0x1f14374841701ba 0x1ed43fe87090d4a 0x4c1f047998ede 0x3540dd43e1830a) (w 0x3560c989c709a6 0xc0417282e107c2 0x1d5400f859d1612 0x15841fc85988377)) (q (w 0x234c1f043f983de 0x8f412187a987f2 0x7c3aa81bb05fe 0x49444a82a08377) (w 0x271c14280b1049e 0x234c45a83e10326 0x1e6443088b30382 0x2a3417282e1056a)))) (q (q (q (w 0x514430813b029e 0xf8217fc755003e 0x5fc12647b58326 0x102436f47b782f6) (w 0x48c092849501ba 0x21942fd85b110fe 0x1f2643088b3116a 0xc0410b81450f32)) (q (w 0x2a340dd857d05fe 0x218400f814f0276 0xbfe4cb859a8377 0x70415083711169) (w 0x1d9420386f88543 0xa8643082a10ec6 0xf8446884b70e95 0xdc62ce8b090702))) (q (q (w 0x1f4614284b715cd 0xe943e8824f0541 0x5fc0fd853d0a76 0x16740f780d506e2) (w 0x5140dd8799056a 0x53c09d8a8d0602 0xa86430801f0eaa 0x264218ec59d0639)) (q (w 0x9542fd82870b62 0x22cc0f788b510ca 0x4ec4308a8d0f32 0x90c18e83e1028a) (w 0x53c1508217047a 0xa860dd801f0eaa 0x1f763b180730df1 0x1c2a3f1c14f003d))))))) (q (q (q (q (q (q (w 0x1fd637c87111096 0x11ea403c1b30511 0x17e42ec88930382 0x101c3b2447b8bba) (w 0x2c4092847b0ec6 0x20d60e088fc9027 0x61c41a8a790ee1 0x204c1438289049e)) (q (w 0x20ee546857d0e6a 0x20ac3ba8b630ee1 0x93c0c38207106a 0x1fd440982870512) (w 0x1fd6546857d1076 0xad418082170f91 0x4ec3cc8a8d0fea 0x15f400f8755028a))) (q (q (w 0x21840dd82a10fc6 0x1cac129805c8377 0xb4c56a88b1047a 0x1cae59881ee8543) (w 0x280c18082cd07c2 0xf823ccc14f063a 0x8f41218b3b1656 0x53c150831d0f32)) (q (w 0x1e660dd801f0eaa 0x239423c825d16ad 0x1e323e4cad505a6 0x1f243c88b53080e) (w 0x4ec546857d11ca 0x2b540a787b7029e 0x6ec00f875510c2 0x1174417478d8f32)))) (q (q (q (w 0x1f1c3e686df0f5a 0x1fac5b047e38162 0x8943518b608fd7 0x2d743e647f58f8e) (w 0x81c2fb86850f8e 0xa240c387eb0fea 0xc040018b670fc6 0x53c546859d1406)) (q (w 0x1f8c38045f7828a 0x48c26e87108fc7 0x16c443f80d70926 0x81c12685fb0b0a) (w 0x1f8c14481870366 0x2a342fb82170006 0x1e3409d814f0afa 0x16740dd81450f32))) (q (q (w 0x6ee00f875510c2 0x17de15a8a2310c9 0x11ee2ee847b0bf2 0x4ec371899f0e09) (w 0x1ac23d878d828a 0x19ba3ccc14f0d42 0x1e643b482a10b3a 0xa863ef801f10c2)) (q (w 0x1f7c00f87990ed1 0x6ec43087550f62 0x167456a866e8f33 0x1f24001466f803e) (w 0x19bc0a787b70f7e 0x1e5c3d882a10f32 0x7c2ce87550376 0xa8625986028377))))) (q (q (q (q (w 0x180c59084b30bc9 0x23aa337c59d1672 0xed62ce8503076a 0x2c4a281c70d0dad) (w 0x167459c85c10966 0x1c3641685708b83 0x16742bd8b050bc9 0x1a2c24547999672)) (q (w 0x6f4278889c8d17 0x2824218891a8f93 0x1c3c3498701082e 0xed41f044318e16) (w 0x193a1dac59d1612 0xed40fb8b390542 0x1d2c0f742a184ee 0x1fae25181ee8d27))) (q (q (w 0x1c3409246938d26 0x53c34983b48e1b 0xed600f81bb0eaa 0x2a34349c8731169) (w 0x61c1da8217029e 0xa8414382850162 0x1d5409d8861029e 0xf82150c01f0376)) (q (w 0xb8438d86610966 0x1c3439a43b585ca 0xa1c05887e30d26 0x5144688277030e) (w 0x218409d814f151a 0xe3446389e08cc3 0x15f437f87110e16 0x2fc0b3470d829e)))) (q (q (q (w 0x1c6e14382851342 0x1cd61448b7714d9 0x89434b80dd0d21 0xa8c3b147f59522) (w 0x176431a8893071a 0x1cf654681230e7a 0x2a3c3fa8ae10719 0x93c39a81870e7a)) (q (w 0xd14184870d0e36 0x7ec0f988eb0ba2 0x16742be86610cde 0x2a340a282a1056a) (w 0x122c1da8861029e 0x7c0dd87550276 0x131c0c38abe871b 0x17e41918531040e))) (q (q (w 0x3742ee88cb11ce 0x1b8c4068b190f1a 0x1da438287e10d42 0x514150838d0f62) (w 0x6ec09d814f151a 0x17ea150c861003e 0x61c10083a51112 0x13b414281bd1222)) (q (w 0x10bc235885504f2 0x165c2578b39088a 0x167427f861f0b36 0x8f430c821710c2) (w 0x61c34942018602 0x85c14382850162 0x21840a78a8d0602 0x7c3aa813b0542)))))) (q (q (q (q (q (w 0x187e12a81ee871b 0x187c59c46619546 0x167410281bd09de 0x17e41af823d042e) (w 0x2a3433081250bba 0x1cd4058823d029e 0x1d92337c14f0512 0x48c2b886939382)) (q (w 0x81a2b8c5b110fe 0x2a3433085710bf6 0xe34337818710aa 0x51430c823d0402) (w 0x53c5468301042e 0x6ec3aa813b0542 0x8063458861003e 0x53c54685710e19))) (q (q (w 0x1da43c686a0871b 0x17ec2d8838d0f62 0x1cd42cd8187040e 0xd14184842f0e36) (w 0x7c40fc82950ba2 0x2a343458201049a 0x514180814f042e 0x1674430813b0542)) (q (w 0x80600f87550376 0x61418c84b1111d 0xb3416783e11672 0x2b3c30842a18b3a) (w 0x2c40c381010e26 0xa144d082af116e 0x22c40014319850e 0x94c2ce8b3b0e46)))) (q (q (q (w 0x276c21c8294871b 0x85c2458319071a 0x239409d82a10602 0x1d540dd859d0402) (w 0xd7c0b94201803e 0x64c14242a18612 0x5ec2868262871b 0x6ec3aa819311be)) (q (w 0x90c06a42638402 0x17445c7805a81ab 0xc440b9810303aa 0x5e42ce82d301aa) (w 0x237c472848b0542 0x12542d187c682e7 0x204447386430a5e 0x2a3421881250bba))) (q (q (w 0x75624588610afa 0x75439481030321 0x64624585ab09e2 0xc43087e30f7d) (w 0x277c14480b10322 0x85c12181b30632 0x51424581730602 0x4ec044826311ca)) (q (w 0x5ec0bc88df029e 0x16740dd87550402 0xd4c4874089803e 0x7e414a859b0b2e) (w 0x1674180814f049a 0x19c38f4173890a 0x1c043de87c70776 0xf820c8c69d0dbe))))) (q (q (q (w 0x1ea20ddc2e505c2 0xc7c0dd8301047a 0x2243aa8485028a 0x2dfc23941d5803e) (w 0x11ec5bd420181d6 0x8043b383d50faa 0x53c2b38b4b116a 0x6ec2cd8597088a)) (q (w 0x12244308145063e 0x7e40b981f10f6e 0x53c0ea8301049a 0x12140a2831f0376) (w 0x5ce00f87550112 0x5cc0c8c1910e89 0x51424481d5029e 0x5ce0448485003e))) (q (q (w 0x7c0b980d50ea9 0x5ce4168b7a81ab 0xe7410041d590b6 0xf5420b81d484c7) (w 0x1d9c3eb87d90d3e 0x756244848504c6 0x2394169803103dd 0x53c24281af03aa)) (w 0x35400f8755028a 0x3540c888610112 0x2242448485029e 0x35642a801f028a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,76171108294829648381157463),(4,1026919682631073927),(5,9664389136),(7,1026919682631073931),(9,1026919682631073939),(11,1053941280395296874),(14,1188999232510689289),(15,1008928924963815577),(17,12886425686),(19,32340979549718945017839630),(20,109412682498185),(22,12282093703),(23,130857051480199),(24,8966099507908252721298),(28,1139543212648267957),(29,138554706460793),(30,8929061901823508865193),(33,2535548817783202240660741470543901),(34,58654720843010786032086032033536745488),(35,626470506366924330677927387281),(46,8633923006042299809964),(58,1771099121151404851217),(60,8781442908838773792903),(66,4827763193918320733557128191672454),(68,1008928925903339673),(69,71939794188743398680805580),(75,10551947481162623344671),(86,1032498818955813392054854328346),(87,1103480874954039442),(93,1089973376687440041),(94,1288077325875011598),(102,5801442612927300169785577878724622),(106,1139533865993748633),(112,11142189240628413808657),(117,3579082731498989117471),(118,846779546229530781),(120,8966117539901095518355),(128,8080601748622762098766),(130,837756402579759239),(135,12886425664),(138,1089970077414260850),(152,15973810371),(178,23757471843),(179,873790146729820294),(180,873792345753075846),(181,873796743799586950),(182,124804368777350),(183,1032515441575152628214060523546),(184,1000285777286411091199117246489),(185,13024383186523576852494),(186,873793445264703622),(187,873797843311214726),(194,107214464712872),(196,1324087979945549830),(198,1071963376224436399),(202,623993719630873345601433862279),(207,8781668101465398689926),(208,15975704609030874193934),(212,1621361843598065703),(215,14966972446),(221,9335079428127630745768),(225,106393699810843989264490513),(235,837765199746654346),(236,1053944579064430763),(237,1053937981860438154),(238,1053944578930204810),(239,1053944579064422538),(240,1085498365570318481),(242,16616688737389691836617105506075492358),(246,100617059377302),(247,242),(256,56220806433131001501376543),(271,67708074074120446423572635),(275,123616834470152191827386402),(276,52174511276858908223245567086349860904),(292,76169411027718040785748122),(296,13355929156955920621615),(304,837769598330101906),(305,6862891410294244565023),(306,72846377841457033391915177),(307,8966099502407942750342),(312,176473696845838),(314,12322825909438941618190),(318,34155733468823774910734362),(327,105563317280823),(328,1000285777286411089550051131417),(332,8966099507358228168842),(334,1734183115005848895502),(340,9298239996914467348573),(341,981871590655615111),(353,626466575550026989830371754123),(354,564566551271195428713596698780),(355,1094498968963309715),(357,2515266397298923014271456770277404),(379,72544330844980315392688296),(383,12987647368352238411856),(385,262473514905463726972644950026),(386,14630469719),(391,14499591248083033849922),(392,9298240007917838819515),(393,9298140877039728304144),(396,36391795026512403070529086064411426864),(398,623994626214571113927941931152),(399,1139536614840287388),(404,113263121064070),(406,1139543212647907497),(412,133606435135689),(416,73450914538243391730843842),(421,12175256455500821782538),(422,68916963058805820916039834),(423,8928926761944420720733),(427,626471110534659224960098320523),(432,981897982156300426),(433,70730351788228314701971594),(434,1053962173263995018),(435,1288130101359403022),(436,1288072927291629590),(437,109411771653779054783848495),(438,13429788193594314203180),(439,5132046388762307026720897019256989),(440,41875611089516366676482827710151098536),(442,1139543211641249949),(445,1071985919098724522),(448,76171219038350535755694252),(452,1135026960918650973),(453,3579064711052628934726),(454,12282380457),(455,1103507265045233832),(456,1982550),(461,936862535504150670),(473,846779546028187787),(474,42041602285142275954330524486066356392),(476,139101979648157),(479,8892357580805304344770),(480,8412670175645416308881),(482,69290552980784394973034287180846432282),(483,15704342615),(487,13825138766),(488,8892357587952331268290),(489,71335294353921087464898728),(490,67403444263210696227151887),(491,32342123274879160088256529),(492,41875570517269519469628730126246674576),(494,1080987070167130256),(496,1026921332435419304),(500,119860996235410),(501,133055538421906),(504,16175055055),(507,119861331779730),(508,1139533313889198261),(509,133605831123122),(511,133605831155925),(515,3579060207453001211918),(526,873798942822842502),(527,4612122917624860860447),(530,3579082731499056414794),(534,71939314388726255191449766),(554,76170369956623062808354847),(556,1053944579064004651),(557,9335137991416534663313),(560,8412728729038447247554),(563,1139544312226996437),(564,564567761377705758646892470426),(565,9335079443522806939842),(570,12282150958),(572,7158183480145871257746),(573,86747548824779654812786702),(583,38884340952089902338810253204984905775),(587,309519165923789313520106602544),(592,12281298967),(594,16242262243),(606,6899906540716075704350),(612,1139544312159592629),(613,2398346971400487747601),(615,1621361843598065704),(618,1004388484850630684),(619,131957033337000),(622,76170554586208780323364894),(625,2914878330610391531537),(627,1076485117055426698),(637,5718927562596719779854),(638,8781582520427289559175),(640,596759038692839532856132255920),(641,47524322924691855586525997143945371662),(642,626471715551038917278355177638),(646,73450914515719344736247942),(647,1080994218401956012),(648,102816283992218),(649,1135039063399170220),(650,1139543212648169648),(661,122609438769182),(673,2535581007247792759327058047754287),(674,940939013525403965817992208413),(676,111225344855148633803726895),(681,8966135550450710519986),(684,100065759207481),(685,1071980970021085319),(686,2434178864865468816020628893401122),(690,76473598022154291630325941),(692,122601586933790),(693,138554908508340),(699,1837534626315943990),(701,71032730835103358228185226),(702,1080977169931051089),(706,106115422855322),(708,10551929466763308425241),(720,14351864145614343323654),(722,14499438098204019736582),(723,14315123789751604543522),(724,14942159955973048975366),(726,15089887040847405711394),(727,37783101309046965024546833),(728,3514655),(729,3547451),(730,71939277558301695017074823),(732,1022417731935420554),(734,3579078226246335963158),(735,3350797),(736,581899222941571783801013862559),(737,3514641),(738,3547409),(740,3449113),(741,3547417),(742,122607828852895),(745,3514653),(746,8929034874177625145431),(747,6973711527561804357718),(751,36269877760486248263516184),(752,3547423),(753,14499591230488700059682),(754,1026919682631098536),(755,9334903783892463099962),(756,50180385215554181418736295569766285346),(757,106115422896301),(758,1139540462795194525),(761,1139541005906608234),(762,8855464075063215849584),(763,91281020306035653770338318),(764,3481903),(766,1364652816480206896),(767,282280554095039643588122443794),(768,8043735295270669844679),(769,71335294344913888814252206),(770,3383611),(771,2744635),(772,1139541010403442861),(774,309519165923766777377276010522),(775,106115489980585),(778,9003105606937009897652),(779,702627518674853915),(781,3547457),(782,14942313105852063088706),(783,12282405043),(784,896345061634804591300392607818),(785,8781708649255677567146),(786,15052993570294320398402),(787,8966189605740598313094),(788,80273610948728),(790,3383631),(791,8412728724089973891266),(792,2951834876848101343246),(793,9335110971469245931693),(795,3449175),(796,3383643),(797,2842911),(798,111612712575115),(800,1099011914909565140),(804,309519165923789295375412863002),(805,11585118278274758623261),(807,1026919683100868776),(809,626465064577174835047200055360),(812,297137347420929252496962289698),(813,71939720181062681064751242),(814,3416427),(815,8966198612941329768646),(819,94904624852840169098043423),(820,1441187618846343197),(822,1661890389269217327),(824,1099011914909311159),(826,123315045737123898500644930),(827,1585333595798167632),(828,133605831188693),(829,2914918868503522131982),(830,1974494),(831,73450656261288018413158559),(832,1292583126337929242),(834,3416445),(835,626471413208890032881827225804),(836,71939277607841844432085131),(838,3383659),(841,837755298369495067),(842,8855301942176215605295),(845,708163967980767366316370124847),(852,1288061931101593614),(857,810742502202212376),(858,34156102417216046910119953),(861,9298253513215471616168),(865,123155503587415),(886,708172432232581287819933990959),(889,1818831),(890,747772005199160331514836926478),(891,12215107614),(905,783706608773414958),(906,819735405792378934),(908,837768498281513018),(910,1053944575439527979),(913,98967590600790),(914,1139516821281767544),(915,981864992377716826),(916,1008886590141939808),(917,12550856873),(918,1022417731398590602),(920,104576695564619044209549341),(923,1053937981860438159),(925,1032515441575152628765896966170),(927,1135006073687965820),(928,100954161383896490955063366),(929,8265123215508995563547),(931,601707776203323052467007324306),(932,1080959577744744497),(933,133605830926517),(937,8855364996965891448886),(938,182),(941,777502515631912647754544775215),(950,1115127105272613118710286232465629873531076614),(955,68917073748282960456048834),(960,864790096045736000),(963,16241918016),(969,8855491099955487432747),(972,581899224122280501407271682186),(973,2951834876848101343249),(975,4169319985712931749905),(976,10551947485558790660121),(977,133602944999571),(980,9335056907380312080552),(986,1026921332435419303),(987,1080963428250927248),(996,71635164107590728847581198),(1000,9298253515964452077746),(1006,7600896314764337471503),(1013,1925347),(1018,4868238866329340970683740094455835),(1021,8929278042715825545322),(1027,100617193595030),(1031,8781650092016033931406),(1032,3383583),(1034,199565723009080),(1035,157784281153584),(1036,1080987066072694873),(1037,1288079525166702614),(1038,10552519497145815859222),(1039,6420237140058287759494),(1040,846779546229465235),(1041,1071980970021150855),(1042,2398328957551734079502),(1043,1094478076094898203),(1044,133606435258566),(1045,3383599),(1048,3579064711049407283214),(1049,157786428866640),(1051,3579064711049407315990),(1052,1445681871819456550),(1054,130857723322563),(1055,8855509137451392762054),(1056,9298253519816232632522),(1057,13614057440757258764296),(1058,8670987630975357599883),(1059,133603213631638),(1061,309519165923712734181814820878),(1062,1441214007528063023),(1064,8855139778499468304443),(1065,16107044951),(1066,1835104),(1067,12282380311),(1068,133606502391978),(1069,1585329197751664657),(1070,12885614656),(1071,1288079525166702606),(1072,1425454),(1073,1491031),(1074,11142315338119512449038),(1076,166578092195854),(1077,2398346977998698528794),(1078,8892357580805304238225),(1079,1139543212648366288),(1080,2398346971951317434382),(1083,2398346971950243561486),(1084,37783396492990289057349692),(1085,76170591479687581155328059),(1087,3514721),(1088,2892097),(1089,116009685147786),(1091,3121473),(1095,8781695138457936527554),(1096,3121499),(1097,3416379),(1098,2580767),(1100,16241639454),(1101,76472970792327787375550618),(1103,878304192523108507),(1104,122060556427459),(1105,1414228693312036890),(1106,16980418780),(1107,2064508),(1108,1094477526070509718),(1109,3547439),(1110,1818799),(1111,14315123807345938333762),(1112,16980418748),(1113,1523770),(1114,1294366),(1115,103366643826827),(1116,1589797059895312398),(1118,3579064711052628901902),(1121,309519165923789313520106438673),(1122,15973753039),(1124,3416411),(1128,103916131229862),(1129,229),(1130,100617059385486),(1131,8191291231261269811339),(1132,1134992872366907451),(1133,15973507238),(1134,16913424579),(1135,100616656593031),(1138,102816619372691),(1139,3481969),(1140,1135030266030686301),(1142,999913480378237063),(1143,94905289007684416478355482),(1145,34156139369243293977493518),(1146,11142657661718971670542),(1147,1094477526070542490),(1148,2028404384168011861222355525255174),(1149,2398346971951317467150),(1151,9298167940976341516444),(1152,837765196256469035),(1153,1071984268556034183),(1154,1071985919098314891),(1156,596759038729692485308101558416),(1157,1071985919098216587),(1158,1139543212648317098),(1161,626466576841461225469628711106),(1162,139104060407989),(1163,1071960626908471438),(1166,344406467860582930799628387324907956338844),(1169,122060489121946),(1171,1085491220020134095),(1172,71939646493174924548374592),(1173,7121150339721562824751),(1174,14020088508102268911676),(1175,13577366650333239574576),(1176,7084252354570109820987),(1177,7084401006900703273116),(1180,981870486445580315),(1181,12282150963),(1182,8966135555399117086874),(1183,1585320401323089945),(1185,71032730812578761746538634),(1186,1288077324264357913),(1187,1094498968359362743),(1188,1139540462862344379),(1189,37781330205426611837419534),(1190,130855911104678),(1191,134156727967954),(1192,1292566082363932698),(1193,26296350451642499535708185),(1194,1441220604597829661),(1195,986391685037965471),(1196,9298253517066849444023),(1197,3579064711049407315982),(1198,3579064710499651502097),(1199,1288061931101593622),(1200,8781650092566124912779),(1202,9335124487216131956941),(1203,8966176068551893532811),(1204,8966189605742343471304),(1205,1085498367248097449),(1206,122408351372412926619615298),(1207,12282151047),(1210,37782916774043986845720624),(1213,4612122915974116999197),(1214,71939757236704607144108167),(1215,238048629981240),(1216,1585329197751697487),(1217,194065882890254),(1219,1288077325875011610),(1220,116010759110803),(1221,1925342),(1225,128105386942614),(1226,16175161566),(1229,1139544312227045589),(1232,12282380423),(1233,2398346976348290105366),(1234,76171182144862937690120394),(1235,96768768688297),(1236,71938244450550581296488618),(1237,11585379470010715684887),(1238,4827795386404672322385959475232907),(1239,15772426447),(1240,12765709898993713274909),(1241,7490215850328657715346),(1242,9335079443521531822237),(1244,1085498367248244934),(1245,1085498367919333575),(1247,9298253517066983866578),(1249,133606502392010),(1251,12282306710),(1252,1085496717980950733),(1253,1585329197751664719),(1254,8892402629996791070865),(1255,130857051955366),(1256,1139516821147566234),(1257,986391685037965469),(1258,3579082725447916797974),(1260,986403781008244890),(1263,133603213631654),(1265,8781695138456325701800),(1266,1085496717980852429),(1267,65893947393870761792094364),(1268,9335124487215729164461),(1269,1441220604597854264),(1271,842273747780214938),(1272,1139540462862180509),(1273,1139539913106366621),(1276,12282175623),(1277,589328375552165305186285469838),(1278,1585320400987488281),(1279,1094478076094898330),(1280,1139544862318100653),(1282,71939757254709658328088714),(1284,4169450602750334599185),(1285,71939277558301698439864459),(1286,8781650092566125297865),(1289,8744783628215627874498),(1291,4169432588351825379376),(1292,4169432588351825117201),(1293,1288077324264349710),(1296,1139544858761240749),(1298,12765583798204147130397),(1299,8966198612941329727686),(1301,11585037196439035723823),(1304,1441187618846277661),(1305,873792346357121158),(1306,1094505567106973866),(1307,14020088505352482938909),(1308,4464548965583463874585),(1309,123615100291544634567647238),(1310,14020966716625669070901),(1312,1441187618846318617),(1313,122105197422654854925770786),(1314,8855509136348458303630),(1316,133606435135701),(1317,71939277553795349765021835),(1318,1139544860908757171),(1319,999920078253801619),(1320,1071984269831037097),(1322,4169401058206027431950),(1323,8892402629995650326701),(1324,11142342353119804006414),(1326,1288079523287638030),(1327,8412670174545703395522),(1328,5132051337499928370875327552438426),(1331,1657454962584191024),(1333,8265082710607321956496),(1334,873796744135131270),(1335,8966135548799832473746),(1336,12282355862),(1337,39549157744366023161490262293113553030),(1339,1932112966128959517),(1341,1071985917487325227),(1344,8855139785649448001595),(1345,11806479192865622056977),(1346,1071980967269425287),(1347,130872971751863002314694698),(1348,873798944165191818),(1349,711647911263723535),(1350,927828394320977935),(1351,7600896314770914394139),(1352,8855274911783164182555),(1353,1085496717980573866),(1354,12322934001327489499150),(1357,986391134678106271),(1358,96768768688270),(1359,71939498793112749145948328),(1361,810742502202261534),(1362,824256600088977543),(1363,1071980969953902726),(1364,1094505567106941094),(1365,1094505567107219622),(1366,121510666330258),(1367,71937949244090909535092874),(1369,1139539913509036205),(1370,1134992874514653275),(1371,596759038582136557562832109744),(1372,1860030631871332366),(1377,999912930287337614),(1378,9335151511563211866284),(1379,1013432525933666450),(1380,36574175493945280184918033),(1382,1085496717980590253),(1385,589330187723269991831885406374),(1386,139101174456496),(1387,132506722107568),(1388,596756016009306079611686912194),(1389,12765628834750780792858),(1390,15973605535),(1391,1139544860908757149),(1393,8043708269824413597895),(1395,1135040711928217778),(1396,1288112512663248927),(1397,837753099548024890),(1398,131957033410728),(1399,125909114495063),(1400,15033630809),(1401,9298212923638247186507),(1402,927825092632322126),(1403,139101174358189),(1404,1071953480082833547),(1405,15772401839),(1406,8892199937224012447774),(1407,702630267856855126),(1411,1071985919300157646),(1413,100617260589203),(1415,1080994767620604070),(1417,71939794188743396533059756),(1419,1099011915781652647),(1420,8265069165717538734161),(1422,12282380463),(1424,76171182144862937689718954),(1425,98967590600824),(1426,13355924648408021327914),(1427,8043492070650799120522),(1428,1013430877135913114),(1429,70729281732942006387622062),(1430,132504104698025),(1432,133603213631657),(1433,9335142504910625865901),(1436,124806650757288),(1437,8412557571359201657000),(1438,564559297457987292910505246854),(1439,106115422871725),(1440,15101190319),(1444,68915893003520062491336849),(1445,1094478076094898346),(1446,133603213631623),(1448,111225787599529898527817745),(1450,1058470170803429546),(1451,76473487395749536770457777),(1452,76171182144862937689759914),(1456,1026923531660001430),(1458,8781668105863512268934),(1459,869298644481982494),(1460,1843407),(1462,1004423126850265222),(1466,927840490828922958),(1468,981870484633411611),(1469,10552519480646496935950),(1470,711654509138894875),(1471,6862891406993494630427),(1472,837756402310529047),(1476,10551947470166701629457),(1477,12322780866295170981919),(1478,1441214007528095791),(1480,2398328957001978265617),(1481,837769598330101899),(1482,8965986917367544127627),(1483,1099011913835569335),(1484,1067475719515660461),(1485,1288055334031802385),(1487,1288072927291629594),(1489,1094498968896159890),(1491,869298643206905942),(1492,1139516821281767510),(1494,122606217510990),(1495,132506990485670),(1497,1139544311153205436),(1498,1292559484488859662),(1499,8458366497383650357368226083987487),(1501,55311713847557664968933407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574723,get4 s2574723 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574723 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2220c8c59d0005 0x2edc2ec41d5835e 0x10c15f8b89049e 0x1f0434e87650722) (w 0x1b7c3e687210f1e 0x5cc0e142958402 0x1d9c3de869f07aa 0xad439d4173852a)) (q (w 0x17641c8825d0062 0x1f3436f80df0246 0x64434e87bd00ce 0x7540a7817311ca) (w 0x1d54244814511d2 0x22424280d5003e 0x646058895e82e7 0xf12001c0030ed1))) (q (q (w 0x1a143258545049e 0x70e15f88931192 0x17640a78b890d41 0x1efc2ce80030386) (w 0x514371874311d2 0x1c1424287cf0fce 0x122406a886102e6 0x1dea001c01f0112)) (q (w 0x15cc365401f90ba 0x2cb459140898d7e 0x166c2cc850b0ac2 0x124442d84451006) (w 0x19c09285e10c9a 0x2dc2b781490d56 0x2cb439140d585ce 0x166c2cc850b0ac2)))) (q (q (q (w 0x124442d84450f8e 0x48c413876482e7 0x5cc32685e110be 0x1ef40a4869d00ce) (w 0x2bc417381ef01aa 0x35624681ff0006 0x5ce0098b390e8d 0x4c00780090e4d)) (q (w 0x7562b786cc8387 0xc06a82958d7e 0x22d4242848d03fe 0x1f642de86ee81ab) (w 0x1b7c2de87bc8543 0x6ea150c2a10ade 0x15bc5d441bb938e 0x8ec3d4439d8e4a))) (q (q (w 0xa24180819302ae 0x15bc05b86cc878b 0x2c40dd83c48863 0x7fc0018af10542) (w 0xa1a150c48d063e 0xabc45b83c5964e 0x11ce18081571692 0x22d424280d50541)) (q (w 0xc04123815681ab 0x12c645883e08543 0x7a2a2c7ed0be9 0x24044a940d581aa) (w 0x20ca2b3c56f1166 0x1b722b8c589075a 0x15c41e745678ace 0x3744ad45a390a6))))) (q (q (q (q (w 0x1af435b8073075a 0x168c2d5c6af0d92 0x12340ff800315e2 0x1f1c349827c8b47) (w 0xc57885a30f5a 0x22ca13ec48d03fe 0x159c039858908f6 0x12340ff800303aa)) (q (w 0x1674269853e8acf 0x1a4c5cf453f8486 0x1bb42b387ad0b47 0x125432685e1065a) (w 0x9f4121853f074a 0x12340ff800315e2 0x162213ec2d3056a 0x1acc039801708f6))) (q (q (w 0x2dd45d483b50e32 0xb4c17282e104fa 0x123424581ff0006 0xa1c410831884fb) (w 0xc6618082171692 0x55c11d82410f51 0x7fc001827d0602 0x1eb213ec8b5091a)) (q (w 0x200a196c7b90ade 0x2bc436687cb0ae2 0x15bc39143b5891a 0x1f4c0e145679646) (w 0x142c11e89088387 0xee62ce83b90292 0x22ac2f08367040d 0x7e42be82fe86cf)))) (q (q (q (w 0xbfe173848d0772 0xbfc1fc82e70961 0xb9c18081490c9a 0x166c533881885ff) (w 0x15f424a8493088a 0x193433982ff0486 0x52410b8a8d06ce 0x12340ff80030602)) (q (w 0x9f645a827d05ce 0x3362f085c50199 0x178417fc5890ef5 0x1dea1fcc64d0773) (w 0xfe424a84b18832 0xeb449443f98ca6 0x1de22e8c59d074a 0x9f437d86b907f2))) (q (q (w 0x12340ff800301aa 0x16642b0878687f3 0x190c2588491088a 0x1de417482ff1022) (w 0x35413e86fb0d72 0xbfe24681ff0006 0x1a6412284d30ba1 0x12541d683af0f0a)) (q (w 0xee432684b10ef2 0x1de41fc82ff0f02 0x35413e86fb0d72 0x56424681ff0006) (w 0x7fc00180d504fa 0x24742cd40d5891a 0x142c500823d1666 0x1ef20acc2e50b3a)))))) (q (q (q (q (q (w 0x85c47a427d860a 0xb9417fc301025a 0x1752182c64d1156 0x4e391867f0026) (w 0x1ac005c00b0d39 0xc7c0098305027a 0xc16243848d026a 0x2bc40ac857d0929)) (q (w 0x121c09e8135091a 0x229400941598912 0x1c8c20c8491088a 0xc18281590d66) (w 0x1224196848d03fe 0x5fc17087a88027 0x4b440340138026 0x24e415141598602))) (q (q (w 0x185a18fc765060b 0x19342d982a30ade 0x5f409681ba8773 0x35400f801302b2) (w 0x121c3d180308027 0x3565c4869c8063 0x1f320ddc69b035e 0x22ca1fcc4910896)) (q (w 0x1a5a22ac56f08aa 0x6ba258c12500ce 0x22d22e8c48b08aa 0x175632685e1012e) (w 0x140e37c87dd0a05 0x17d6211848d0915 0x1e3c36f8b890089 0x1d9435f87cd0e42)))) (q (q (q (w 0x23a40ff8003035e 0x19342f08423091a 0x123447484910bea 0x178428140458846) (w 0x1756211864d0baa 0x12340ff800315e1 0x22d42c486cc8beb 0x19342f086118ade)) (q (w 0x15bc0a486aa8c2f 0x11543de4619875e 0x19862468af08ca7 0x168e3d685a30e01) (w 0x1ef2337caff0f99 0x17842d1c5a3090a 0x19fe33784910c9a 0x1a2e35e8a8f1289))) (q (q (w 0x1b8434dc0b712bd 0x1a2c24286c10ece 0x19342f086170ad2 0x7fc00186610cfe) (w 0x1174377468b891a 0x1afe2b786b9914e 0x1bb636e845d0f75 0x22d235fc6bf0921)) (q (w 0x1c363268a8b06ce 0x178438681bb0ec9 0x1a3a0ddc3f90c9a 0xfe60748b89128a) (w 0x12c2386c0670249 0x6ea1fcc3f91702 0x2bc4211848d0ba2 0x6ee24681ff0006))))) (q (q (q (q (w 0x3563b280d50e01 0x1c020ddc2170375 0x286c35e44b186ce 0x2a3425886170ad2) (w 0x286a258c64d0bc2 0x6bc36087bd07aa 0x7fc00184b1090a 0x85c32685e1091a)) (q (w 0x1eb41d7869c8963 0x15a430c83ce8ad3 0xc33084950292 0x6ec258848d03fe) (w 0x14aa258c3010292 0x6ec25884850ca6 0x1baa0ddc3010292 0x1bb42b8880508ba))) (q (q (w 0x2602258c4910b56 0x1c4437f870b09ba 0xc57884b089bb 0x1baa258c48d03fe) (w 0x2a443b88545015a 0x1eb44c085d9100a 0x1374258866f0b46 0x23a449f87bc8963)) (q (w 0xc25884850d82 0x12c6345848d03fe 0x137655a85f50921 0x1b7c34980ad0e45) (w 0x2ad410087650f9a 0x2a8c5be80ac8a8b 0x151438886f90da2 0x12c455a84dd0c8a)))) (q (q (q (w 0x6ec15081570476 0x12340ff80030602 0xc4c42d82a8815b 0x1254248857d090a) (w 0x32401984c28377 0x6dc14482850146 0x167405683010366 0x2b624681ff0006)) (q (w 0xf845ba83af0d45 0x123424580f713de 0xa8433084948543 0x87c2c242a1847a) (w 0xc0ab82a1049a 0x1fb210fc48d03fe 0x23a43768319075a 0x52424684950922))) (q (q (w 0x11ca150c301048e 0x198415042a98632 0x12340ff8003043e 0x11e210fc301015a) (w 0xa8659d89ef01de 0x5240dd823d0386 0x1b043de84730832 0xc0424687d30f2a)) (q (w 0x1eac150873e8627 0x2bc424842a18fee 0x8f4150844b0633 0x6ea150c301091a) (w 0xc4c0ab82a115e2 0xc056821f090a 0x1f0a150c48d03fe 0x2ad4239849115de))))))) (q (q (q (q (q (q (w 0x121418982a10292 0x12340ff8003043e 0x112c453421f815a 0x16144f783e08543) (w 0xd9c245870701ee 0x7fc0018a8d02ae 0x52400182a88627 0x1ecc03983668553)) (q (w 0x85c0ff82a90e0e 0x108c24542a98602 0x85c154831286cf 0xf5409242a98602) (w 0x1ef423980b70292 0xc29587d30d82 0x322189c48503fe 0x94c07782871342))) (q (q (w 0x2dc38643d593de 0xf8457e86b30d46 0x1a3a23cc23d0e46 0x12c6091894500ce) (w 0x14ae34e8b9b0e01 0x35c29584b10979 0x11e412685eb0b0a 0x7fc001815707aa)) (q (w 0x1e843e143d5891a 0x11cc38386c50dce 0x121418983d50292 0x7fc00183010552) (w 0x1c8a154c5e1091a 0x2a8c3598b750b12 0x87c154864c8627 0x277c0f7421f815a)))) (q (q (q (w 0x87c18081b30553 0x1afc33f40ad815a 0x7fc001821f8cc2 0x1bfa1eac4dd091a) (w 0x108c281881b0baa 0xf54326868b0bc2 0xb7c13b82870162 0x11ec18942df815a)) (q (w 0x12cc0398603002e 0x2a8c59c871916ea 0x87a00bc1ff07c2 0x12340ff80030d16) (w 0xb7c00b82e306ce 0x2b424681ff0006 0x87e2a881ee802f 0xa1c4d080c9014a))) (q (q (w 0x7fc001827704f6 0x124216fc0ad091a 0x70c17188e90d16 0x11545d341c3891a) (w 0x23a4100804485c7 0x6bc57881c305c6 0xc00b848505be 0x5e056848d03fe)) (q (w 0x117421088790fdd 0x12d437387f30ce2 0xf8439f86b31672 0x5c16682d1059e) (w 0xad424681ff0006 0x15b408a4017815a 0xe9429f8016808b 0x7fc0018661092a))))) (q (q (q (q (w 0x19840a481bb091a 0x45624681ff0006 0x178409280b1138d 0x52454681150c9a) (w 0x35208ac8b5002e 0xa8424840d587f2 0x194c06a88110c86 0x45424281af15e2)) (q (w 0x7fc00182d10292 0xbba06ac0ad091a 0x5e40bd80d50e56 0x206200bc0ad002e) (w 0x12442498af5075a 0x230c3fe40ad891a 0x5a06ac6ab1006 0x170418e4115826a))) (q (q (w 0x8f414382550d76 0x1224180812d027a 0xc5c18d83d8835f 0x12dc1b883e9048e) (w 0x1d2c13d84a30aa2 0x16740bf827711a2 0x6ee3d18489090e 0x123c127856f0609)) (q (w 0x216409e87d10eb6 0x7dc0fd81f30a76 0x6bc15a81bb05de 0x16cc244859d03de) (w 0xc57884910c9a 0x123408a88e903fe 0x3a0d7c017090e 0x17ac5d182cd095e)))) (q (q (q (w 0x1e8c12e80310532 0x7bc0d78031890e 0x15bc36f41af802e 0x16145b041bb8dde) (w 0x192a095c12d0256 0x1ac1438691049e 0x4b617f812d027a 0x19342d983b9063d)) (q (w 0x24e42b7875a8387 0x93c5d1873b0946 0x1e8c09682b50386 0x19342d988ab0c8a) (w 0x122419688a71166 0x2b40f7848704fa 0x1224243811511d2 0x7fc00181af002e))) (q (q (w 0x5c0f78031091a 0xbbc0be812a8063 0xc40bd817902b2 0x1f1a00bc017022a) (w 0x68c0c4403190a6 0x2b6a056c2050412 0x7a08ac1230c76 0xed2009c013002e)) (q (w 0xcb42b7870f0cfa 0x19f200bc2f30026 0x5a095c2f30026 0x4c2cf85230196) (w 0x5ec05d401785e6 0xbcc00986f28177 0x7e42f68156825b 0x25620abc3010476)))))) (q (q (q (q (q (w 0x4c4c541598946 0x12ec2aa41af85e6 0x24ac43d41c3850a 0x6bc3e284f31096) (w 0x1eb43e38073075a 0x19f424687cd0eca 0x7de1798013002e 0xeec100c2251095)) (q (w 0x4b40fb423d80ce 0x91e112849683ef 0x19c34f80e90d2d 0x272a13bc1250242) (w 0x190c3d687c715e2 0xabc06b81211022 0x19f45738b39059e 0x262c595848d0162))) (q (q (w 0xe3442386f304ba 0x7fc0fb82a184ba 0x5c06582f30026 0x117406e860c83ef) (w 0xb7e1a7880885a3 0x1fc440580430ddd 0xb8e3b987a50e72 0x2952177c56d1001)) (q (w 0x8f440142ff80e6 0x1dcc40586ab0ffa 0x1dd40e087fe860b 0x1cc1d688308627) (w 0xc7e3e387ad063b 0xc7a129c2531655 0x7dc1c8434f8162 0xbbc40141f7802e)))) (q (q (q (w 0x190c1d78ab885df 0xdc6065866086cf 0x46608c84350555 0x3c0c280091679) (w 0x4c379834e8557 0x55c391434f85e6 0x64c14382551752 0xd1c17f43918512)) (q (w 0x1f1c3e287ad0f7a 0x12341a78391076b 0xbcc00986f31316 0x22ac2f880ac869f) (w 0x12541a4864d0b52 0x70403983ad05fe 0x1f143d680b3016a 0x1e3c3e3831f0eca))) (q (q (w 0x9fc4c586f30e42 0xbcc009812b002e 0x2d61728156815b 0x2b20abca211589) (w 0x4640b440ad86e2 0x2d45b041199292 0x123418f83b50162 0x4c4c582d31162)) (q (w 0x32c2468af105e6 0x7dc056812b002e 0x29dc3054017825a 0x2d65be82a2815b) (w 0x28ca00bc0171169 0xabc15682870142 0x1bf412e8b4d16ce 0x2a408c40cb9132))))) (q (q (q (q (w 0x2d2c4a382af03ea 0x466169825d172a 0x1a3c16881490d5d 0x1b1c0fbc6c9047a) (w 0xbfe00b86b70d9e 0x1a9c15f8067004d 0x1dc43fc8a910dd6 0x260c42d431f900a)) (q (w 0x1ba435280dd00ce 0xb4434843498ede 0xb462798a090d2e 0x70403388b910b5) (w 0xd2416887750d5a 0xc0410b814f063e 0x2b4477431f828a 0x1fe40a28a910dd6))) (q (q (w 0x642056c8050ee2 0x93c32682870bc2 0x1ba422e80430922 0x1e7439787e9028a) (w 0x1a42021c76f0ffe 0x8943fa86970c92 0x894013419185a2 0x1bc435680dd00ce)) (q (w 0x5140a781910eea 0xc7c15a80ad0086 0x4c33e898b05fe 0x19f40fb402785e6) (w 0x1adc367898b0d8e 0x10e1798013002e 0x932056c00d0191 0x1a4c295419183f2)))) (q (q (q (w 0x1b5c06f876683ef 0x1f62168c12316f6 0x8f43b2426384c6 0x1f1434e87c70f9a) (w 0x10a11ec305082e 0x4ac013823d029e 0x13cc3fd4027835e 0x9e01388b48087)) (q (w 0x1b1c2bf85fd10c9 0x4c2b7898b069e 0xc0410b86b705e6 0x1a3c1dd86b100ce) (w 0x1b3409586c90292 0x9c1738145002e 0x9e00b81450112 0x1cc1d684070f95))) (q (q (w 0xbcc00986f30f72 0xbcc009867d1006 0x17e42fb82a48113 0x48c2ec85dd1126) (w 0x1f1434980730382 0x6bc37988b3065a 0x15bc1798013004e 0x89450c40278112)) (q (w 0x257c40d86e08113 0x9e01388b4828b 0x94c0e1800f1105 0x262c3f9859f0bd6) (w 0x277c0c9825d050e 0xbcc009802703de 0xa84365414983fe 0x4c0ff856d0ade)))))))) (q (q (q (q (q (q (q (w 0x5c0a4802705e6 0x94c25d8ae68293 0x262c12e89df0b3e 0x2b9c5ca8b388387) (w 0x23741c68b2b02ce 0x56612e815913be 0x8f60c981b70981 0x23944fc815903dd)) (q (w 0x5260a4802703fe 0x8120acc16909dd 0x111427d42a190d2 0x2a340f8894913a2) (w 0x1bcc12681910afa 0xbcc00981ff0cfa 0x646013814915aa 0x5ec169898b16ad))) (q (q (w 0x2b540d989df0486 0x9c0c882f30026 0x262c12941918292 0x53c11d82410d66) (w 0x4c0ff8ad50322 0x524013801705e6 0x5c0658026802f 0xb7a013c135002f)) (q (w 0x1f12065c6b90ada 0x13cc56441358ade 0x1bac03582008293 0x15f422e86ed0d22) (w 0x2a1c4978a80829f 0x8742ff41918382 0x9ac04e86a709f2 0xa94496858f095a)))) (q (q (q (w 0xc0415a858d1456 0x7040a78191042e 0x16cc2be854104fe 0x1dc422e8246813b) (w 0x15f404e86970dae 0x20140358a58813b 0x53e35683130f76 0x80634883bb0dd5)) (q (w 0x117415f85790b19 0x1a9437487fd0112 0x193404e876f0ff2 0x1914342864711ce) (w 0x22ac0a7857d092a 0x2bc42be84950c9a 0x262c095848d025a 0x22601382f30026))) (q (q (w 0x1ba437582250321 0x8940a4409d8d22 0x1a5c3b787710ee6 0x80404e412d8d6e) (w 0x354021858e813b 0x1a1404e82bf0b1a 0x1934323864511ce 0x4b417780cb0922)) (q (w 0x10c01d880a8087 0x9c0d7848d15e2 0x2a22013c12b0112 0x9a01dc41d033a) (w 0x5c09d8017027a 0x1aac03587b8804f 0x1fe03f812e8087 0x25aa044c1ff0d29))))) (q (q (q (q (w 0x147451a409d8a2e 0x35616e85e68197 0x13f2096c51703c1 0x14744b441498a4e) (w 0x28e0518820829f 0x10b20c6c5250319 0x11c434341918b3a 0x7862548658835f)) (q (w 0x11a2100c4b50a09 0x6041b7421d9246 0x8ee26c86208303 0x6020d7c55f035d) (w 0x70c0f7418185d6 0x7fc1798013004e 0x31c0628168804f 0x70e0fa85e4818b))) (q (q (w 0x90617087b70601 0x3e414584bb1745 0x974157812901fe 0x15bc34e40f985a6) (w 0x10e196804300d6 0x2192094c1350ff9 0x1f143e38135844a 0x200c09a87fc8487)) (q (w 0x10c00582430ade 0x193445580439166 0x4f4379857d092a 0xbcc009859f01f2) (w 0x4ec578802703de 0x262c095848d002e 0x1f7a009c2f30026 0x50442a401789e6)))) (q (q (q (w 0x4c42a40278026 0x4ae1128b5081f3 0x19f45b488030f72 0x1ff409285dd11ce) (w 0x19c4c5856f0862 0x1f1c09587ac826b 0x262c3e2867d16d2 0x4ae45385dd11ce)) (q (w 0x7dc09280b1108d 0x2c03381350256 0x5540a988b5114e 0x9c0f780f9029a) (w 0x46425d828a8257 0x118c08380150142 0x1540ed81f51292 0xb4c12e8b4b055e))) (q (q (w 0x16c430881f6820f 0x2da4021832d0bf6 0x54c2cf81070cfa 0x7bc4c5814d02aa) (w 0x9c0958855116a 0x1532013c01303fe 0x228c14240438616 0x4665758764820f)) (q (w 0x1b1a095c1fb1641 0x2c3a09ac7c50836 0x1da209dc1990a4a 0x26a209ec765082e) (w 0x7de29081d10622 0x90e3f282e30e1d 0x66429288db0319 0x83a126c861048f)))))) (q (q (q (q (q (w 0x13aa129c1990a4a 0x22b4430426b8a42 0x112c2484027804e 0xb4e315834a8517) (w 0x62201ec17b0079 0x178c2ff85ef0002 0x12ac128400182c6 0x9a40d18001094e)) (q (w 0x199c152820903d2 0x19742fc81c110ca 0x3a42ec85dd1126 0x58e28d859e8003) (w 0x83a0d1c6f50e11 0x4f43b9420995a6 0x1cc000809684a3 0xa1410582ac84d3))) (q (q (w 0x62c57c42df9676 0xb9e0b48b2085c7 0x872177c359149d 0xb6c161421d81ea) (w 0x72416142f38562 0x20e417d41c985e6 0xbce30d884c8587 0x1dc1ae851f073d)) (q (w 0x19342c082f285ff 0xbce1118495142e 0x15fc2c1866d0a61 0x147c50243058446) (w 0x1164152431186b2 0xd2602c8a0a863f 0x2b9a171c23705c5 0x5a40bb816b121a)))) (q (q (q (w 0x62c107434b82da 0x26221a7c51b046e 0x9e452640ab8156 0xdc615d82a486df) (w 0x5621c6c3bf0731 0x2a42aa41599142 0xf2c34440a7814e 0x24ec15143918a32)) (q (w 0x93c51543b58c16 0x20c293865a8773 0x3f403f4083832e 0x65e0e782b280ff) (w 0x18ba1e5c2550aa5 0xb9a0d7c3bd035e 0x29ba0bac16d02ea 0x56186830b002a))) (q (q (w 0x109a147c28f0e9d 0xd9c24942e781d2 0x2b6a1b3c3af00d6 0x1ab21dec92d1122) (w 0x5c3f043d58296 0xf6602a88d4802f 0x84a179c30505e5 0x25fa11cc1990472)) (q (w 0x1e12182c63f0576 0x63443043f990a2 0x105e4438b8c880f 0x27fc02a80ef02d1) (w 0x3bc0b644219696 0x5c3f340ef81e6 0x3ce20b892c802f 0x8ea20bc1cf02d1))))) (q (q (q (q (w 0x2d2a11dc6430d1a 0x137a213c9ff00aa 0xc34021442d868e 0x1156241859e8087) (w 0x117618684af07a1 0x22a234c89f1245 0x2dfa1e6c3cd0a6a 0x492238c1211036)) (q (w 0x279c5aa447380d2 0xb242c6447983a2 0x1a4115887688f7 0x125e10b8406891f) (w 0x101e10b8225080d 0x125e17d8b8d092d 0x9c606e82711461 0x1bca253c0770741))) (q (q (w 0x112424944b1890a 0x7f408e44bd874e 0x13065da812483fb 0x1405644dd80ce) (w 0x13ce0d28202815b 0x12401281a503c9 0x48c10382050136 0x9b42f088ab024a)) (q (w 0x7962858a568093 0x17a20f0c1b103c1 0x12417d44f389e6 0x482024c61b05fa) (w 0x26605980d10132 0x5aa059c0ff087d 0xaca0a4c1490102 0x10aa050c25b0142)))) (q (q (q (w 0x664262416b9192 0x250c1d9847884b7 0xece240847f0906 0x14e429e81b71645) (w 0xd1c3fe41e583ca 0xde61bc836088f3 0x13e6007800914e5 0x25841a4808100b5)) (q (w 0x156414744fb86b6 0x72607d81c8851f 0x5160a284710ecd 0x11c64478337097d) (w 0x3a25fc4810659 0x211448b874b031e 0x32c2bd83b300a6 0x11fc240859d0946))) (q (q (w 0x2c2c14c405383a2 0x1034090429984ba 0x16740e386228767 0x183c16f830089fb) (w 0xb7e0c182cd167e 0x1a4435780b708e5 0x2762180c15502a6 0xb642eb450386b2)) (q (w 0x145e2698ad68a0b 0x92e0bd817f0495 0xfec054843707d1 0x95c3a582af0aaa) (w 0x18cc0fc81f68153 0xd4452f41f783f6 0x7e61e0839f0742 0x10a20fdc3bb0925))))))) (q (q (q (q (q (q (w 0x61c4a64257889a 0x124c32688ab040e 0x28dc53d82a4855f 0x105431242bf857e) (w 0x38c12b43518826 0x7a413988f884af 0x26406881ad0036 0x6e09280d305fa)) (q (w 0x10f204cc4a30af5 0xbe20f4c43b1366 0x6644ef401b8036 0x80e111820284e7) (w 0x472209c3591359 0x6dc437443d87fa 0xb7407645158a2a 0x10fc47f844281db))) (q (q (w 0x14ae118864e8a43 0x3220e7c1cf11a9 0x2c643f045358006 0x9740f745398afa) (w 0x7460e8826a8a7f 0x9ae16f818b07c1 0x28c39480130e25 0x14fc4d08287116e)) (q (w 0x4c16687b48027 0x14fc14285eb04d6 0x12bc33880448027 0x1fcc0be8183096a) (w 0x4e29f80130bd6 0x1162cb82791639 0x183c0228af707c1 0x20f40ee40459162)))) (q (q (q (w 0x62c57c820f0322 0xe740bec59d0466 0x116009804505ca 0x62c01e80430321) (w 0x164c17083e10466 0xa12021c4b305ca 0xf84107c1990c3e 0x114021860f0966)) (q (w 0x10e0228b990026 0x642022c36f1639 0x8cc0c5803d11ba 0x236c0c8403d8ace) (w 0x8b6116859d0332 0x8b400980430079 0x3e44304013841e 0xecc4d840138026))) (q (q (w 0xf631c881101be 0x2d2c12e80550789 0xf4387404393fe 0x157207cc56f0c26) (w 0x11ec51e821907ea 0x173c34188610226 0x1e9c06f803d031a 0x1c3c3ae87f10e72)) (q (w 0x114c2b785730aea 0xb2417d81ab042e 0x15bc07c878912aa 0x3a40008122807b) (w 0x6365a6842081f3 0x15bc37787a705b2 0x782116c1ef007a 0x1d72119c52d065e))))) (q (q (q (q (w 0x8b62b78575045a 0x9744a380ab1745 0x9ae13981ee8157 0x64c2f282d50ddd) (w 0x1742b788f713be 0x1bba02ec1ef04ba 0x1744ef819d01de 0x7bc2b7826b0fd6)) (q (w 0x218c0f780ab095e 0x17601e8423045a 0x2a9c002802f155d 0x1dca077c1990a4a) (w 0x1ff202ec56f00ba 0x62c104422d90b2 0xddc1d04273953e 0x126401c42cd8746))) (q (q (w 0x12fc00940398026 0xcc45442df804e 0x7cc05142e1806a 0xc2c4a3432f8142) (w 0x28c1bbc16902da 0x139c4a340a39696 0x3405080a5065e 0x2d3408040a1908e)) (q (w 0x4842ec816f0f5e 0xad436e87bb0dfe 0x97416c824901ae 0x148c16f817f05b6) (w 0x31c13341018162 0x92408080fb01fe 0xb7c0bf82db05b2 0x2342080c0a104ba)))) (q (q (q (w 0x2dd20b7c27b162e 0x5bc08085231662 0x40612e859f108e 0x4042138b4d0145) (w 0x99455b4101908e 0x5fe28c838c82df 0x15420e1c4b30385 0x21212ec55f07c6)) (q (w 0x2c740014085894e 0xb744e9426588fe 0x9ee28d82e284cf 0x2ca171c4850721) (w 0x147455540b3890e 0xe360e58a92865f 0x1fa1c8c5271495 0x109c051407f890a))) (q (q (w 0xe762928a508147 0x7421d0c52709f5 0x120429a41d183ee 0x5f60bc817c83ef) (w 0x13e2098c13108e1 0x147c2094185830a 0xf1602783d88767 0xf32042c0050109)) (q (w 0x12141d043cd8a66 0x7461c681d08743 0xeca0fbc48903ed 0xf241e643b38022) (w 0x88440b8122879b 0x88426e43d980ce 0x4e609c869687eb 0x104e16d82d71671)))))) (q (q (q (q (q (w 0x2b62081c103032d 0x6bc24e419788fe 0x284c1cf41af924e 0x4c0134471901e) (w 0x1aa406e89508027 0x4c23f802688f7 0x4c0a088b4894f 0x53418086de8283)) (q (w 0x251c459430194ba 0x4a40f784a3057e 0x26c421483df068a 0x6ec22980df0e62) (w 0x224c4648685114e 0x2c03483010bb2 0x53425382df04fa 0x9c2ce814102aa))) (q (q (w 0x113c30e41298026 0x79c1b642bf88a2 0xb941e941e789b6 0x126c01c859b0a2a) (w 0x1f1c27f89950932 0xeac15f436d8f86 0x37c1a381150f36 0xe40f2859a857f)) (q (w 0x13642ce88030be6 0x270c05d83d28073 0x14bc27889151292 0x1e7c1a289e9080e) (w 0x177447380390762 0x1aac3ec80df14ba 0x129c16f87a70dde 0x16740a08155029a)))) (q (q (q (w 0x4c24c88a50936 0x2ea01cc0270252 0xf840be8b130946 0x16744a4859b05ca) (w 0x4a40098499114a 0x2a1414440bb804e 0x5cc0c9850d0946 0x167425382df070e)) (q (w 0x9c0098499114a 0x7bc09480bb0a0e 0x2ec02282408177 0x126409481550a52) (w 0xdb2013c013004e 0x4c01c80270ade 0x79c59240278252 0x1944332865d02ca))) (q (q (w 0xd1c15f85d90f36 0x1b7c3e2830101be 0x1e3c3de869d0f82 0x53425382df0ade) (w 0x4a42c3814102aa 0x14a42a080270026 0x19ec205816a8073 0x37c52e83470bb2)) (q (w 0x1bbc3ec87cb0ffa 0x15bc35a87c4808b 0x9f4018800b0376 0xe40a6804502aa) (w 0x5340a08027008a 0x7bc16f84a70026 0x9c034800a804f 0x4c0aa814105be))))) (q (q (q (q (w 0x1e64583800e8027 0xdbc32740278b3a 0x9c269839c8073 0x2e4c5734045959a) (w 0x71c0e88ab30132 0x128c02280270276 0x2ee289808a808b 0x16742bd89050561)) (q (w 0x1adc14d87728253 0xe740db89a68283 0xb6c304859a829b 0x1ebc074876282ab) (w 0x71c04c41658dfe 0xe141be84e882d7 0x2414084417d8b3a 0x196c0e282148213))) (q (q (w 0x2bcc3ed41c58b3a 0x8d42ce807883a3 0x7962b0880a80f3 0x236436b82c90ee9) (w 0x9062b08ade83cf 0x852158c2370a55 0x1dc0ad41498292 0xafe15e897482b7)) (q (w 0x2fc53681d30291 0x5265388b1d0332 0x70e27481c309dd 0xa210ec35b0439) (w 0x1d52014c0930286 0x8e01182df8026 0x124424a83a90ce9 0xc84284859a85cb)))) (q (q (q (w 0x76c5a54301936a 0xb740c641db884e 0x37c5be86d6831b 0x11621b6cb790ece) (w 0x10721b7c2a10ade 0x93c2ff89a1012a 0xbec05a81e3015a 0x1bbc15d8953076a)) (q (w 0x5043f887a70fb2 0x176444985b1051e 0x8c4a288110c26 0xa5c149828d06da) (w 0x256241847f0536 0x15bc37786690ee5 0x25144088613012a 0x120c23f836d0046))) (q (q (w 0x8c42e80230ae6 0x2540ea8022812b 0x15d407c87fc812b 0x8c13e88b30ade) (w 0xaec3d38496816b 0x15bc42e80310eaa 0x204430981bb1166 0x3e6011847f05a2)) (q (w 0x1e9a0eac2bb092d 0x54400541e38ade 0x25407c84bf00d2 0x9cc00a816e81f3) (w 0x8de0bc817b046e 0x54410b8a8d06dd 0x8dc43081e302de 0x166427f85090abe))))))))) (q (q (q (q (q (q (q (q (w 0x5ec0bc82ed0b36 0x126445284810b3a 0x120c23f836d0046 0x5be07c81ef012a) (w 0x1d5205aca8d0169 0x54405a8861163a 0x120427f850b0072 0x120c23f8499114a)) (q (w 0x3e40f78541012a 0x664430409582de 0xf3446d8015016a 0x273429d83d108ba) (w 0x24544cd89330a7a 0x150407c80950b36 0x11fc240859d03de 0x22d42418499114a))) (q (q (w 0x120c45a40958906 0x25616f8094816b 0x3a4239814b0d3d 0x120c23f848102ca) (w 0x8c05b8945012a 0x240421640f9816a 0x13c44f98b990ffa 0x116424f814c82cb)) (q (w 0x7741a384df09b6 0x271c10080ad0ffa 0x1e9c0b281730326 0x13c43aa832d04fa) (w 0x904452859b0b32 0x41a0a6c0230ade 0x1d5413e80e90326 0x53415a82eb02e6)))) (q (q (q (w 0x3e42ec88930cba 0x2d412084830902 0x126445281ef012a 0x8c2b786cd08fe) (w 0x25604a81471166 0xe42f280d50559 0xe614f88a5058a 0x1d5206ac1e30f21)) (q (w 0x2cc43aa40f9813a 0x126416b803903de 0xe6241809508fe 0x41e15685470251) (w 0x3543aa818d0085 0x11fc24181ef0072 0x14fc0aa4039812a 0x1d5424c80950072))) (q (q (w 0xdda021c98b0073 0x2d2c21380a1169a 0xe416d81ef0b3e 0x1c3c20d86b0812b) (w 0x3560588a708143 0x1bbc3b980dd0242 0x1d744c380228253 0x1bbc3b980dd0252)) (q (w 0xc34d86cc8253 0x1cc3dc84810f96 0x1dcc354812910c2 0x4cc35541298dde) (w 0x6a20b2c6ef029b 0x210c298416f8afe 0x29a0c6c333066a 0xec3aa41a98946))))) (q (q (q (q (w 0xcbc4c98b0e83bb 0x1d540ce84c50066 0x128c28e89050c52 0xa9a0f1c1ef0352) (w 0x21840de8b8b0c0e 0x70c5668a93068a 0xfec1e5824f0c9e 0x3e44e4832107c6)) (q (w 0x77445a810903c6 0xb8419388b3065a 0x6744e784c50646 0x147448281a90c52) (w 0x234c0f787550946 0x48207cc7a701ae 0x37440886051356 0x17a084c7551166))) (q (q (w 0x44408985bb06e6 0x1b405c826f0b42 0x48c09085df00de 0x17e39c87a5128a) (w 0x13c42f9858b1015 0x1bc0de822c80df 0x93c251854f0aae 0xa9415181c108b2)) (q (w 0x86402f85d91126 0xbec17c8b8d0436 0x42430985cf0d06 0x9fc0f780dd07b2) (w 0x1f2c3aa80130f12 0xe2a02fc8b310c2 0x220424b406f875a 0x44623b8bb28213)))) (q (q (q (w 0x2aa20d7c039035d 0x1f2427741dd8a3a 0xce419041e389d2 0x148c48142019492) (w 0x8de2918822845b 0x9be11080670091 0x9ce11b8b4d0949 0xc9c0eec1dd03dd)) (q (w 0x16d2139c273033a 0x14041428d8056 0xa3e1118a168107 0xa9e28f848512f9) (w 0x147c1ae834909d9 0xbc0cd8a44855b 0xd0c0dc84d6858b 0x213444089ca8373))) (q (q (w 0x4ae09584ea85a3 0x1d5216bc88113d5 0x149412d42db84fe 0xb8620c842484b7) (w 0x1d72176c2551745 0x1f4544432f85b6 0xb6c3ae88d5041a 0x1d72106c70f0f4e)) (q (w 0x6f410682db04a6 0x16942db420d88b2 0xc461d9831084a7 0xac20fec40303f9) (w 0x95658e824704aa 0x2172158c4631651 0x4c3bd83358026 0x407481268673)))))) (q (q (q (q (q (w 0x49e28e86268003 0xd021a1c24f1639 0x22ba1a0c4a31392 0x1ee21b7c4470892) (w 0xe3a1b9c6ab00d2 0x19c23d437d896a 0xe3e2aa81ee870b 0x1eb20f2c1e503dd)) (q (w 0x1eec3d786dd007a 0x218411c869c873b 0x19403980690f8e 0x1d543e28115077a) (w 0x37c01e82c908a6 0x9f401c859d114e 0x11fc01c839d003e 0x1c4206fc1bb0902))) (q (q (w 0x1b443808703007a 0xe423f80df007b 0xe423f803c81bf 0x91c02f81ba807b) (w 0x204430982fb042e 0x79c011856f0252 0x128c0558039003e 0xf601e847f01be)) (q (w 0x20fc04585371539 0xc5c18d81d31216 0x9e412c864102ee 0x128c2ce8b07008a) (w 0x11609384b9031e 0x1674583865f0175 0x134c0b9405f8946 0x2a625180a9071a)))) (q (q (q (w 0x61201ec03d0ea9 0x2ee2ce8235045e 0x120c16c82cf0079 0x11fc24081cb020e) (w 0x8c0558754820f 0x3a415e82a2822b 0x26fc2b1894e82ef 0x72e42c81ee830b)) (q (w 0x7ba0e9c25903dd 0x151c0f742398a9a 0xa8e2a581ee84b3 0x7ba164c55f03dd) (w 0xf940f742cf87c6 0xe762a083ea871b 0x7ba1d5c3e703dd 0x251c0f7425f84be))) (q (q (w 0xece49e81ee8763 0x7ba1dec96703dd 0x26fc0f743cb9152 0xf4641481ee879b) (w 0x7ba1e9c7a303dd 0xfec0f743e18cf2 0xf9623381ee87c7 0x7ba1f3c9c303dd)) (q (w 0x289c0f743eb8c82 0xffe1ff81ee87f7 0x7ba078c0f103dd 0x29840f744039082) (w 0x53e0a781ee880f 0x7ba1abc35703dd 0x2d2c0f74429969a 0x113e46e81ee885b))))) (q (q (q (q (w 0x7ba228cb9703dd 0x2e8c0f744538992 0x119e39d81ee88bb 0x7ba065c0cb03dd) (w 0x18540f744778a82 0x126628681ee88f7 0x7ba163c2c703dd 0x29c0f7434b8696)) (q (w 0x109e21381ee814f 0x7ba210c42103dd 0x23dc0f74015802a 0x5ce0b981ee8947) (w 0x7ba14cc29903dd 0x14c0f740998132 0x12964ff81ee80a7 0x7ba080c10103dd))) (q (q (w 0xddc0f741af835e 0x129e42381ee86ef 0x7ba051c0a303dd 0x5ac0f7425d84ba) (w 0x90612081ee82d7 0x7ba0edc1db03dd 0xbb40f741118222 0x6a60d481ee85db)) (q (w 0x7ba100c20103dd 0x9540f740ab8156 0x49e09381ee84ab 0x7ba1a0c34103dd) (w 0x17c0f74045808a 0x2a605481ee80bf 0x7ba01ec03d03dd 0x4540f74107820e)))) (q (q (q (w 0x6160c281ee822b 0x29120f7c3f90ee1 0x14242b243f98a4a 0x60e0c1859b0b32) (w 0x12be3f28a250ddd 0x20ca119c2330a5d 0x26e220cc5890832 0x38c3ec44b39376)) (q (w 0x27c1c740e38dde 0xf942598320813f 0xe3e3f589c909fe 0x156a1f2c3890fc9) (w 0x24c43c544b38a4a 0x119445044b583ce 0xe1c08044b9913e 0x1dc1e0839a897f))) (q (q (w 0x134e07486808993 0x136634f869704ee 0x2352269c4d31035 0x134c3af44dd80b2) (w 0xb3c19044df8efa 0x121414682cd129a 0x234c01585230616 0x2bc424a8854851b)) (q (w 0x204424083a50c86 0xd9440d83a30736 0xc6c0ee827d1166 0xac061828d07d2) (w 0x148c262816d04e6 0x220c45a80a50162 0x234c12a83dc8057 0xa340488246851b))))))) (q (q (q (q (q (q (w 0x20405283e90736 0xac24080ad0006 0x1204001808109ba 0xaa048c02b015a) (w 0x7041b8428d8c7a 0x1df43ea87670dc2 0x176444988c90856 0x137a166c14506da)) (q (w 0x50c15a84d90996 0xa3443082cd023a 0xd141ae804d00ae 0x2b400983df0162) (w 0xfa41fe8aad116a 0x2940158091097e 0xa3603b8ac280af 0x6940df805d0595))) (q (q (w 0x2e4403a83f504da 0xa3434b84cb0442 0x1dac38b875f0ede 0xe4443080230ece) (w 0xfd4000877c80eb 0x643080670382 0x2a0c15a81110ffd 0x218400087830996)) (q (w 0x2c40886130722 0x2184009827f04ee 0x42c00980750722 0x207c06540758286) (w 0x1d428f83a30217 0x1d61c880050286 0x147c1d180770215 0x22ca085c391000a)))) (q (q (q (w 0x6bc0d2c7d9095e 0x8c2b783df0616 0x21842b7875b11a6 0x176446488930722) (w 0xfa403a810b028a 0x8c02b83f7155a 0x2b41ce8091097e 0x2c445a802b014a)) (q (w 0x15e46984c88057 0xfd2015c4b10055 0x2c3c480cb08b2 0x218403ac0230ade) (w 0x4c03b808100a2 0x148c4fd405186b6 0x10d41ad830b00a2 0x7e403a405191a6))) (q (q (w 0x13c02a88610a46 0xb3c028843f078a 0xd6c24280130616 0x2c424284bf11a6) (w 0x105c0014051916a 0x51408084a316d2 0xe1c09080d70286 0x42e0e780028123)) (q (w 0x6be01181510202 0xe1c0808b690215 0x6fe18f88b28217 0x42c2b781430349) (w 0x6bc1ef815100ee 0x2420a8c077070e 0xc2c0a8863f0bc2 0xaec0a381ba8123))))) (q (q (q (q (w 0x5464088613092e 0x22ca0a2c1470289 0xcd40a2803102a2 0x120449384bf0046) (w 0x51655683f70616 0x22cc03a834509a5 0x235c1a4886104fa 0xa8c58e40758026)) (q (w 0xc1cb819907f2 0x148c1ef83dd00ea 0x420a830280eb 0x215417387f109a6) (w 0x9442b7827d0016 0x176c46486370822 0x8c43082770bb2 0xf7c1c3807504aa))) (q (q (w 0xfb4020832304fe 0x42a000c8d30026 0x1d61c38101072e 0x2085c74905f5) (w 0xe74048814500ea 0x22d4058805107d2 0xac05280330192 0x4185841c8003)) (q (w 0x6052802b0066 0xae25a81e70ebd 0x148c56e80010ea9 0xce2198aac8003) (w 0xc82028c2f30eb9 0x234c235407591a6 0x296469862e8123 0x3a0a2c8d30799)))) (q (q (q (w 0x234c004400f91a6 0x54646983fa8013 0x27ea0d2c8d30699 0x234c20341af91a6) (w 0x9464698912839f 0x1dda13bc8d31135 0x234c1df428d91a6 0xb364698ab68597)) (q (w 0x11a173c8d306ad 0x234c2f2404791a6 0x5fe469817e8607 0x21b218fc8d308c1) (w 0x234c0b9432191a6 0x72646981c882e7 0xf02029c8d300a5 0x234c155434d91a6))) (q (q (w 0x65e46981968557 0xc021abc8d308e1 0x234c10e430191a6 0x7e646981f8843b) (w 0xc42100c8d30401 0x234c054431191a6 0x2ee46980ba8153 0x9520c2c8d30309)) (q (w 0x234c1a0425591a6 0xd96469838e8683 0x2f43c180130eb1 0x7ec32685e104de) (w 0x1e7421f87c5088a 0x18205ec7e90e5e 0x16c40468123021a 0x5bc10340618b86)))))) (q (q (q (q (q (w 0x16fc32a80610bf6 0x13dc27a8625061e 0xfbc29785310956 0x72030c225031a) (w 0x57c012809b04a6 0x81c0928123011e 0x22ac2f085c5019a 0x216c24980610ce6)) (q (w 0xa040c4401d844a 0x26c0d385a90be2 0x48c047815f004a 0x17842e28207024a) (w 0x89400e864d1156 0x1fac4f28200803b 0x18601c88ac804b 0x2361af89051651))) (q (q (w 0x23e3c7856f0f49 0x167a012c0250681 0x41c130409b8936 0x2812066c27906fa) (w 0xc6c0a883610152 0x117406683eb062e 0x1fac28e89af0b3e 0x66c0ce83d1036a)) (q (w 0x1e002800703ba 0x14743f588ad033d 0x11422e40cd800e 0x17a022c0150fd6) (w 0x82c0e983e30a02 0x340b5857b004e 0xe40298015008a 0x67c066849b0902)))) (q (q (q (w 0xf440da87eb0a3a 0x472013c00703ba 0x180c12f80a7013e 0xde4272816902fa) (w 0x28142bd830906c2 0xcc21e40458156 0x51c0574053958e 0xf842b5405f823a)) (q (w 0x4ac029823900be 0xaac02680591526 0x3448282ed0386 0x120401c803d008a) (w 0x6d43f5851d0906 0x664009800707a2 0x1e4c581dd004e 0x51401c85910939))) (q (q (w 0xd841f5800d07d2 0x72c03a8325066e 0x14741bd82010196 0x9e00383070fd6) (w 0xd40b3835d029d 0x144c0bc8b0f09ae 0x11618387eb0a3a 0xe34022892715c5)) (q (w 0xdec10080cb0396 0xc5c00383070a3a 0x1363f5802707c2 0x2a4c49381950651) (w 0x14741bd82010396 0xf8418b8007060e 0x1340c287eb004e 0xdec06581cb008a))))) (q (q (q (q (w 0x9c18b80070a3a 0x5e417b404d8fd6 0x249c2898b590422 0x3412f8361072a) (w 0x80406581cb009a 0x1c183851d06f6 0x9c1f083e3062e 0x1d2013c0430fd6)) (q (w 0x136183832506a6 0xc54029c6010289 0x1fac28e804d0116 0x1361f38043000e) (w 0x22c24083930939 0x13418d83ff07c2 0x1c3f5851d07ce 0x2a41098a04809b))) (q (q (w 0x1401780350a6e 0x147424e8329029e 0x100c4938317000e 0x13427280430636) (w 0x1fac1ff83e1004e 0x1a017c51d0136 0xd6017804300a6 0x1174055800d03ad)) (q (w 0x6cc105837d13c6 0xcec20182cd07d6 0x1fac28e8315139e 0x13940218007060e) (w 0xbc013804d03ea 0x1c4628034800f 0xc8429e40078a3a 0xbe08b842c804f)))) (q (q (q (w 0x21fc08980cf0921 0x38c15d83b50ba6 0xd637780130f12 0x2c92021c9510241) (w 0xb640b9404d8d1a 0x8a2029c42105aa 0x16cc13f80eb041a 0x163425680230ade)) (q (w 0x1a142c781eb0356 0xbe417d844b0c8a 0x22cc19c864d0c36 0x17c15e88b280bf) (w 0xa64252405f8672 0x22e21182b5084e 0x144425b83810061 0x125c10b80d70552))) (q (q (w 0xc3404582fb08ce 0x186c02f853f0156 0x108c2ce864d0c8a 0xc6419c844b0b0e) (w 0x9c202fc44b091a 0x66419c8191042e 0x1e5c00185750eae 0x1b8c3b480690046)) (q (w 0x1ec435084870e0a 0x4a2034c47f090a 0x18b42f086430cee 0x15bc011408b8c6a) (w 0x257404582748137 0x1aac1b980dd075e 0x12143b9870f0dde 0x15bc03484870046)))))))) (q (q (q (q (q (q (q (w 0x1a6242832d0046 0xae403885a902e1 0x3940738a410036 0x20dc19c8497024a) (w 0x1b4c36d86d5016e 0x108c26a86e50dae 0x172c2f0861b0046 0x22e04784950c9a)) (q (w 0x1bf437b81d50671 0xb043b6409f8d36 0x36406d80710036 0x20dc0928339092e) (w 0x1c5c3b08b810e9a 0x22c04f876b0df2 0x8c2ba85cb0c36 0x125432685e1090e))) (q (q (w 0xd3417f401b811e 0x22e047861c80e3 0x168204fc08f0c49 0x23c51d40a7811e) (w 0x2be047896c8153 0x122066c08f0a85 0x23c1a84049811e 0x36604782e4819f)) (q (w 0x7206dc08f06dd 0xad4252401d811e 0xbe01784a2811f 0xf2071c5050045) (w 0x1494162403d8906 0x41e28f814881cb 0x3f403f80010885 0x2582000c35b090a)))) (q (q (q (w 0xf64353834d0a46 0x443c2870b03de 0xf1443080d70026 0x184c30281be80ff) (w 0x8c2b78861171a 0xad42cd81e681fb 0x19c00e40fd81fa 0x1a643c186fb0efe)) (q (w 0x7e41d280a501fa 0x148c065839f06ae 0x35c1ad80410022 0x1fc21a804f00aa) (w 0x416780f50026 0xf1443083870202 0xb2c1cf401d890a 0x1214027801d0a32))) (q (q (w 0x76167835b0022 0x2c45980dd07b1 0x10643081bb116a 0x1d7c36c81c10709) (w 0x10434c87830df6 0x9dc192821d0056 0xe1c08080130196 0xb2c1a482e30002)) (q (w 0x121422182cf02fe 0x14640d7808110c2 0x762020c01106b6 0x16c1d0809303e2) (w 0x1c402b8063067a 0x442428077069a 0x148c0d7405586b6 0x16e1ad801100af))))) (q (q (q (q (w 0xc941cc83a5055d 0xafc3f340678a46 0x40403380170ed2 0x100c3a48861070e) (w 0x15402d80650102 0x11141c3810108de 0x110c16783390082 0xc54242835b087e)) (q (w 0x5c0ad805a802f 0x1f7a00bc0130002 0x3cc0d186a5017a 0x184c3c983131056) (w 0x1dc3a4810b11f6 0xd6c21f844500ca 0xab402b8861090a 0x1d446b802b0706))) (q (q (w 0x5c17381a5043a 0x1041c381010022 0x10fc22182cf0672 0x4c000848506b6) (w 0x148c1928084802f 0x29418f805b0102 0x110c21f82cf002e 0x4242835b0022)) (q (w 0xd6c291880e802f 0x1062428017009e 0x87c127856f0485 0x8c1bf80750802) (w 0x94418f8523073e 0x13c00e81e90082 0x404000801701ea 0x340088485070e)))) (q (q (q (w 0x562000c75506b6 0x5b4000848505de 0x362428a4f0002 0x14fc21480a3050d) (w 0x133c04586568023 0x14c429781b109ea 0x7619a8022802f 0x1c021865b08b1)) (q (w 0x1674002856f0862 0x674016802308fe 0x51c01e402d81d2 0x2d44fc802c8083) (w 0xe400e88a7057a 0x10a423f827d1166 0xa9c1ac800c803b 0x10e2ba8790805b))) (q (q (w 0x281200ac01502d1 0x5412d81df0a3a 0x5a4184830702da 0x10c38a401586ee) (w 0x248a00ac169002a 0x11a2021c47f0972 0x7a027c8a108de 0xccc0f04055904a)) (q (w 0xbec17e89cb04da 0x93202bc6130c86 0x3a02dc2171486 0x27a007c2eb05d2) (w 0x9cc04140678b5a 0x6cc0db84c280e3 0x8fc122817280ef 0x206009805c80ff)))))) (q (q (q (q (q (w 0x1fac309804d0269 0xa6c0de82b505f2 0xf43bd802f0842 0x1eb4009801d093e) (w 0x1f2c01187bd022a 0x113c240847f0eaa 0x134a01ecaf10072 0x464202800708f2)) (q (w 0x12043dc84830142 0x20e578847f0fb2 0xe440584830101 0xa7c23f841b0fb2) (w 0x28405b808310c6 0x2bc4241803d0836 0xb74210403d852a 0x16f405884a68103))) (q (q (w 0x17c3e680810dbe 0x122c38082730fd6 0x1ef408a8791007a 0x8ea041c4770046) (w 0x113451c8491056a 0x1f341a380ed0dbe 0xf43f5805f0f8a 0x14fc009877b0f96)) (q (w 0x1ef40418bad0046 0x7da041c477022a 0x91c144828504be 0x8dc2b3823d0326) (w 0x9042ce87eb13e6 0xbd415c84f2810b 0x22cc43081bf08b2 0x322050c7390fe2)))) (q (q (q (w 0x1c45388b1d04be 0x1c613f80850142 0xae419881ad00cd 0x1c44d180d305fa) (w 0x17242fc86131482 0x111422484471126 0x20443778837114e 0x3ac2ec85db0bba)) (q (w 0x20742de80e9083e 0x22cc00f87f10e72 0x4c01e856f04fa 0x19e04180b70916) (w 0x16f445380810ddd 0x4c2b7827d00ba 0x9cc055830d053e 0x122c45a80b700ce))) (q (q (w 0x72a02ec083007a 0x12641558507039a 0x19e0028453024e 0x290c038c2b905f5) (w 0x111c04f808b0b5a 0x27f424884bd0752 0xa4c14b86130c86 0x20ac07081648103)) (q (w 0x1fc443084590102 0xc8c03b40858e72 0x187c0e2830300de 0x2c7403e82151006) (w 0x16740cc8255048e 0x1be3d383d30076 0x214040863904ad 0x1ff41a3806f10c2))))) (q (q (q (q (w 0x53203ec7390fe2 0x21841a2803506ce 0x6640e183890506 0x126403382ed08ba) (w 0x1403e87eb024e 0x9f42ce83d30076 0x1e9c4598489065a 0x97c14340358ade)) (q (w 0x264062896f0c52 0x1f63d3848900ce 0x22a037c03d00dd 0x124425e805b07e6) (w 0x190c52082fd01a2 0x11a02dc6130b8e 0x3841b586ab09e2 0xcac02d882b0d1a))) (q (q (w 0x1fc43d381110602 0x127c02640478e72 0x3c17c8b650c26 0xec002859d056a) (w 0x1e9c24483d3008e 0x218422c82d11006 0x1ff41a3803d00de 0xee1828256801f)) (q (w 0x1aac591807f0a2d 0xe941d7824106ea 0xb841c58803088a 0x2184206840f05a2) (w 0xec377806f001e 0x15bc03e87fd068e 0x22cc244832d04fa 0x174009801f006a)))) (q (q (q (w 0xa2a007c03d0106 0xd4007880b05ae 0x15bc13e88b3003e 0x1740418013007a) (w 0x13c403f8026801f 0x1d0426d81e50592 0x102c316868d08a2 0x109432186ab07be)) (q (w 0x1bbc226849106ce 0x21841a388a701da 0x1fac58e87fd00be 0x16742b7827d065a) (w 0xc3429f8489007a 0x17400780ab093e 0x2182007c4770106 0x200c314831d01ca))) (q (q (w 0x1fac0338365058e 0x12143dc87a70b3a 0x1c3c05b84870e1e 0x60a013c7cb090e) (w 0x142c2b3809111a2 0x85c29e8517025a 0x13041d286ab030e 0x1cc20c83f5053a)) (q (w 0x167412a886108b2 0x9c00987890f4e 0x1c3c05b84850f72 0xd63e5803d090e) (w 0x91c35580650175 0x11bc23981250482 0x1934430801b0bc2 0x200c4e5831d075a))))))) (q (w 0x12143dc803d006a 0x3c243870f016e 0x16b406c401b8f96 0x86c30986431482) (w 0x162443b88110432 0xd615e80b700e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14698537099),(1,123160269013145),(3,15772426458),(4,98967590600839),(5,1179664),(6,71939757227697407822217350),(7,67708074128161442525618201),(8,12617998519),(9,1581239),(10,94018043199622),(11,61146921975065359687923792996582498352),(13,5132004294265949924175108572454937),(14,123710024900743),(15,1572928),(17,1523798),(18,1085496717511172290),(19,5132031528948031687632427453972505),(20,515043206896254627164032450700),(21,1135012671697158205),(22,8781708645959156236495),(23,102816619511965),(24,1966192),(25,121510196502674),(26,1393932703973606838094039566775487825130545177),(28,16980386015),(30,14966521945),(32,123710024974489),(33,1013430325769355422),(34,5111761502976603630094018831507602),(36,1072086299564922611997169934350),(39,9335052420823920361630),(40,55010294193519434490363951),(41,65893615347971636235313286),(42,7083801952273960189966),(43,68457675951881792415281933825194950690),(48,16980385967),(52,8228234247457905778832),(56,1441187618846277677),(58,116561924391106),(59,130855172710569),(60,1004398935513636999),(68,1080969473349263407),(69,1824012830304206920),(70,71939757254722304993878155),(71,102816619380797),(74,1139534413333717165),(75,10551947481162623344671),(77,1523833),(78,132506319249577),(81,846779546565009542),(83,1751918947952836614),(84,15089702383366206349318),(85,124259445203127),(86,86871620378763),(87,14942425704640249831496),(89,990912328102273183),(98,7158160953350030549130),(101,15772237994),(102,309519165923802827066224107567),(103,15052993577442018517068),(106,12282355735),(109,14315123814493904920648),(111,8634089659020661211292),(112,11142189240628413808657),(113,103915124400214),(117,3579082731498989117471),(119,8338856165106819391661),(120,999920078253432979),(124,15771852920),(128,122058341539918),(129,986391134678147211),(130,837756402579759239),(131,71032029728204924537479302),(132,13024275114979551092796),(135,12886425664),(138,15168389206),(147,129206442049670),(150,132504641470609),(152,1071984269831315662),(156,837756952133451792),(157,1080988167665213608),(158,1008908579233275962),(160,837753097937174585),(162,138554237419730),(168,131957167554758),(170,1139531664554606765),(171,9335151511563211866289),(177,16175055023),(178,87419227701264),(182,124804368777350),(186,623994324130717167960246534278),(187,94905288935630121780789279),(192,76473450493232199058694301),(200,8228121655819296432294),(203,72846082657526906116276418),(208,15975704609030874193934),(212,15771852947),(220,16108036233),(221,1277980),(223,94909310753740082540675098),(225,8781708649256550039720),(226,70730388533078430749868174),(228,9334894775043940933771),(229,15839617194),(231,76472749431394504344617114),(232,9298212975317508284491),(237,8633923006042635354284),(238,15772205222),(241,4827795385799323491411717003796494),(246,100617059377302),(254,606662256222175263997708968090),(256,129207180558530),(257,11142342363015744405542),(260,71939720181063231424790694),(263,12282405039),(275,123616834470152191827386402),(278,127557241856135),(281,7464223873909382364845528995692578),(283,124258706972807),(286,1071980968410489001),(291,12282364079),(292,76169411027718040785748122),(293,1080969475833340078),(298,16174735535),(300,16443531443),(302,139102919499954),(305,65893320060420229052424223),(306,1004423125709242521),(307,1139531114798792861),(308,282282671080404632232341659679),(309,12550856879),(317,1085468127255666827),(318,1785946),(326,8302030249097497796802),(327,34155991763778153507987503),(328,1000285777286411089550051131417),(330,1245208),(336,1771099123350428139534),(337,15235440819),(340,12550856870),(341,98967590600871),(344,1139534415481356442),(353,2398346971951317467174),(355,124259512279187),(358,72846562326919316359364784),(359,14698586323),(360,34155733468823776118898735),(361,15052948530999511834634),(365,55),(367,193),(377,4464621025927287545903),(392,8670987648569691291822),(399,1013431426891710658),(406,1687630),(407,1491064),(412,1499200),(417,12282355763),(421,8892389096102862864518),(423,1085468127255675049),(433,70730351788228314701971594),(434,9335137999664885489858),(436,1288072927291629590),(440,11584848044703789326362),(443,6899906536317224304774),(469,14698569875),(472,124258908332215),(473,1017935576275001498),(476,11585361481450796834863),(478,1058448729051447435),(483,15704342615),(485,102816619479190),(487,13825138766),(488,15772483782),(490,1135030811692597264),(491,32342123274879160088256529),(498,1135030266030391389),(504,16175055055),(521,1139535512979595432),(524,29319661219454987001913369),(528,7158183480145871085702),(536,83568722436119),(551,2064579),(554,15973752991),(556,1053944579064004651),(557,9335137991416534663313),(570,12282150958),(571,115),(573,1099002566376079540),(583,34155069282443883503075345),(587,11806790006114720686140),(592,12281298967),(593,102816619511962),(594,103366643867802),(595,12550856854),(601,124258706907271),(608,1771099123350428106766),(625,2914878330610391531537),(633,50180385222982426264936842372453842978),(638,8670987650767506497709),(641,1058466323049865370),(647,1080994218401956012),(656,623989487837070846992120512666),(668,1080987069696835665),(671,12550856883),(676,111225344855148633803726895),(691,12081004712),(693,138554908508340),(699,1837534626315943990),(708,10551929466763308425241),(723,14315123789751604543522),(727,37783101309046965024546833),(732,1022417731935420554),(742,122607828852895),(764,3481903),(770,3383611),(781,3547457),(788,80273610948728),(792,2951834876848101343246),(813,71939720181062681064751242),(827,1585333595798167632),(830,1974494),(852,1288061931101593614),(860,1134992876058189917),(865,123155503587415),(889,1818831),(910,1053944575439527979),(917,12550856873),(918,1022417731398590602),(923,1053937981860438159),(937,8855364996965891448886),(938,182),(975,4169319985712931749905),(1013,1925347),(1032,3383583),(1034,199565723009080),(1037,1288079525166702614),(1038,10552519497145815859222),(1045,3383599),(1051,3579064711049407315990),(1062,1441214007528063023),(1066,1835104),(1067,12282380311),(1069,1585329197751664657),(1071,1288079525166702606),(1072,1425454),(1073,1491031),(1074,11142315338119512449038),(1077,2398346977998698528794),(1080,2398346971951317434382),(1083,2398346971950243561486),(1097,3416379),(1098,2580767),(1107,2064508),(1109,3547439),(1110,1818799),(1113,1523770),(1114,1294366),(1118,3579064711052628901902),(1128,103916131229862),(1133,15973507238),(1135,100616656593031),(1138,102816619372691),(1139,3481969),(1142,999913480378237063),(1145,34156139369243293977493518),(1156,596759038729692485308101558416),(1157,1071985919098216587),(1189,37781330205426611837419534),(1195,986391685037965471),(1199,1288061931101593622),(1202,9335124487216131956941),(1213,4612122915974116999197),(1234,76171182144862937690120394),(1251,12282306710),(1252,1085496717980950733),(1253,1585329197751664719),(1255,130857051955366),(1258,3579082725447916797974),(1272,1139540462862180509),(1282,71939757254709658328088714),(1286,8781650092566125297865),(1333,8265082710607321956496),(1336,12282355862),(1354,12322934001327489499150),(1357,986391134678106271),(1362,824256600088977543),(1363,1071980969953902726),(1369,1139539913509036205),(1396,1288112512663248927),(1398,131957033410728),(1400,15033630809),(1404,1071953480082833547),(1405,15772401839),(1415,1080994767620604070),(1417,71939794188743396533059756),(1422,12282380463),(1426,13355924648408021327914),(1436,124806650757288),(1440,15101190319),(1458,8781668105863512268934),(1462,1004423126850265222),(1476,10551947470166701629457),(1478,1441214007528095791),(1480,2398328957001978265617),(1484,1067475719515660461),(1495,132506990485670),(1501,55311713847557664968933407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574723 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x95440181091395 0x229c15e803510c2 0x1e9c01e87730036 0x4c3c487390fe2) (w 0x121c38784850f72 0xbe200dc7cb001e 0x76a01ac8770522 0x22c01a8155056a)) (q (w 0x190c248844508ae 0x20441d383a90c26 0x218403985890832 0x9c13386ef04d6) (w 0x4c3c487390fe2 0x1c3c05b84850f72 0x9e29f87cb090e 0x2bc07b808f0069))) (q (q (w 0x184c32184910d72 0x162420c88110752 0x229c135886100e6 0x1c3c05b801b004e) (w 0x1fc439c87890f72 0x1214009803d0f96 0x1d200dc00f090e 0x1a7410b845b025a)) (q (w 0x1dec3c88b9100aa 0x1cc168803110ae 0xf412e8b1d10c2 0x121c38080130ef6) (w 0x8c29f84850f5a 0x129439580e2804f 0x229c4bd86df01ee 0xa6c007803d004e)))) (q (q (q (w 0x8c00d80130ef6 0x1d5442a801b0ade 0x3c23f8006801f 0xad440a8b248037) (w 0xbc210849f037a 0x1dec14d811501be 0x1eb43e28013003a 0x1f2c01187910f7a)) (q (w 0x1204241847f0eaa 0x3c00d8573004f 0x85c0cc8190805f 0xaf41348bbb10c2) (w 0x1dcc3958052806b 0x1ff43ec844f006a 0x1d7400e875d1016 0x12043dc803908fe))) (q (q (w 0x120c06f87890e1e 0x6c013802f0aea 0x4c431401d801e 0x3c00d8027003a) (w 0x3c00d80270ade 0x51c374400f852a 0x241558aa68027 0x6e0a9800e8013)) (q (w 0x2152004c59d0011 0x76011856f04c6 0x9ec1a780bf0029 0x9e00781ed11be) (w 0x62c5dd82170321 0xd65cc89f0805f 0xad411e825902ad 0xbc58e8247020e))))) (q (q (q (q (w 0xf9401a856711be 0x215413e80eb088a 0x66446d83390ade 0xc10782550b3a) (w 0x744598023001e 0x218c011402f8916 0xbe45a802f0073 0x3c001820f0071)) (q (w 0xbc2e680388077 0x1d52017c00f0006 0x3c001802f04d6 0x2ce41178190805f) (w 0x66446d82550276 0x2ce4004403d8b3a 0xc01e80388013 0xec017800f00d2))) (q (q (w 0x1e40938208808f 0x16740bc818f046a 0xbc242800f0006 0x3c0348047009b) (w 0x7f42b54047805e 0x2acc2758439085e 0x71c077847b09fa 0xc2ce87eb0386)) (q (w 0xbc2428009001e 0x1dcc4a5870e80a7 0xa8c22080d70ade 0x229c0438aa5049e) (w 0x60457c846d14d6 0x8c4484853d175e 0x3bc19c8023090e 0x236c5cc802f090a)))) (q (q (q (w 0x6640e280650b3a 0xd202ac00f0006 0xbc007800308de 0x1ff42d786aa806b) (w 0x229c2b787731006 0xf402a8539006a 0x8c00780030672 0x14c01784850012)) (q (w 0x2601c80470076 0x123a01ac46f0b29 0x1c3c3558803057a 0x229c1e7856f0ee6) (w 0x2db418a850f006a 0x91c093825900ee 0x9c5b280b104ca 0x167419c89c711be))) (q (q (w 0x8c0178487090a 0x3c001818f02f2 0x11c0118863009a 0x10dc25140098012) (w 0x23940b683770762 0xc29f8103154a 0x243aa802f001e 0x102420788bc8007)) (q (w 0xc020800e8013 0x3c00d8002801f 0x19f2007cafb0007 0xd0c0bb401b8006) (w 0x35440d85d91126 0x20445748a70804f 0xc2017c2fd0c26 0x15c29840358036)))))) (q (q (q (q (q (w 0x33c2bb4039875a 0xae415b8039044e 0x11244738613092e 0x275441b85dd1022) (w 0xeb4074827f1036 0x2403984748077 0xeb401d80b10046 0x1ce43d387b90fca)) (q (w 0x1d54459809b0fe2 0x2601a847704fa 0x125c3cf83d50055 0x9c03088db03a2) (w 0x1c01a85250332 0x9e45980e90012 0xa6c15d80130d8d 0x9a44268b8d0ffa))) (q (q (w 0x2044309802710c2 0x11dc0048007006a 0x206a004c8b304fe 0x22cc00480970942) (w 0x4e1eb88608013 0x1d5413e80090659 0x6f427881ca8013 0xae415b84f30466)) (q (w 0x17e43098497109a 0x9fc2ee881111ce 0x50c21840278446 0x2e243558023003a) (w 0x3c4308027103a 0x22cc3f887390f4e 0x26c08f801b0062 0xbc20a8016803b)))) (q (q (q (w 0x239c11583bb10b6 0x111c40886430bba 0x50c056401781d6 0x1aac03d8a710cb6) (w 0x47c0cc8023002e 0x1bbc3fe87f10a46 0x204430984970576 0x13cc42640178f4e)) (q (w 0x5c43084590446 0x184c24b82b9056e 0x9fc2ee88110bf2 0x5e3d387390fe2) (w 0x169c1db84cd051d 0x29c15c82b701b6 0x2e4111806d10d6 0x218422c840901d6))) (q (q (w 0x2c40108a710046 0x1f9400b881d10be 0x22cc07487f10e72 0x47c00d80090062) (w 0x1aaa00bc09b003a 0x1bbc0a58b410026 0x29c422c40138576 0x206c00ec2a50162)) (q (w 0x125c30988110c0a 0x3a43d387fd0026 0x1c01888b30136 0x9f4004801b002e) (w 0xe2003c10f0eaa 0xc2cf40098cd6 0x2a5200bc51d0027 0x78c02483450c6a))))) (q (q (q (q (w 0x18c01440218446 0xd7c48586ab0a42 0x21c41a582170442 0xf440988187033a) (w 0xecc03a84d1139e 0x1fac04e82c71392 0xc28e87a706ca 0x218415e807301f2)) (q (w 0x1e9c1b2800f1016 0x13c1b240278a3a 0x9a014c0030a3a 0x1c01188b30ade) (w 0xeb401040278eaa 0x1cc3f887391006 0x147400788610136 0x22010c0270fd6))) (q (q (w 0x2152004c61300e2 0x140a010c32d0042 0x12cc00a83ab0352 0x43f580cb0622) (w 0x43c003802106b2 0x61c10b8870802b 0x13444e7802b059a 0x8618f845f08ca)) (q (w 0x35c21d83450c61 0x12741d982cf074a 0x14740398021032e 0x47c01487eb0086) (w 0x58c430832d0006 0x47c00a8043004a 0x412010c003000e 0x73c1ed8b650296)))) (q (q (q (w 0x1274098833f15da 0x147423189650402 0x9600180430fd6 0x117c4d280330289) (w 0x2c4a013c7eb0a3a 0x273c587804502f2 0x5d41aa819d03ba 0x1fac163851d140a)) (q (w 0x94013808d001e 0x10c28e82c70042 0x1fac08f8007002a 0xa34506400f8eaa) (w 0x542010c003063e 0x341e183270792 0x3c1ac8021005a 0x1c00a80430a3a))) (q (q (w 0x257a006c10f023e 0x184c4088605003a 0x1dcc06e82bb092e 0x244158204801f) (w 0x200c22c80730446 0x1ce43dc87730fca 0x22540df401590c2 0x1dcc06e82bb0d52)) (q (w 0x6c4568014803b 0xfc200ac003001a 0x8dc31440218006 0x22b2012c001058e) (w 0xb4c27040278006 0xa8433180e70152 0x2bc414740298092 0x23b401b83a50186))))))) (q (q (q (q (q (w 0xc11684c7064e 0x23cc27a80288057 0x131c0dc802b00ca 0x18a42dc8019045a) (w 0x334405846f01e2 0x9c43084590446 0x84401800f0dde 0xe1c0008025093e)) (q (w 0x1fc40038423002a 0x1f943b987a70e72 0xcbc001800d0ffa 0x80c39940018136) (w 0x4087400782be 0x1bbc0a384308003 0x88c22c801d0982 0xcb4018856f00e6))) (q (q (w 0x3401388610046 0x1bcc087801b0002 0xc37940018006 0x3e0018442801b) (w 0xd8a00ac003025d 0xc08040198006 0x7601388608007 0x92a010c1ff0e6d)) (q (w 0x7fc0ed402583fe 0x1dc41688762804f 0x1e0b080068053 0xae16f80011169) (w 0x1c3a000c2df0001 0x1c2c38283ad05e6 0x7400086fb0dfe 0x142000c00d05be)))) (q (q (q (w 0xb600682db0ea6 0xb4017c2df021d 0x34196402d803a 0x68403581388067) (w 0xa40a086770c9a 0x8c0068773027a 0xcc1d680010446 0xa600e802f005a)) (q (w 0x540b280d706e1 0x181443280e100ca 0x1c743fe80091056 0x5c111856f0e72) (w 0xcc00080230052 0xf1a004c01d005e 0x13cc0de81c10396 0x152413682b909e2))) (q (q (w 0x22ac4738b8d000e 0x193432384a90c36 0xb444e5828f0282 0xeb400480c10d86) (w 0x416d802d0066 0x7401782230046 0xa12000c8550062 0x184c0c386050772)) (q (w 0x7041118b8d0586 0xaec09b81ba800f 0x8c2b787fd000e 0x1d5401788b3002e) (w 0xc4015801d0002 0x1e07f80018036 0x2004c0fb0001 0x14fc00040158566))))) (q (q (q (q (w 0xa61d880008047 0x2015c3bd0001 0xaa4000402d8796 0xc61248000805f) (w 0x2019c4a30001 0x72400040378166 0xe00180008073 0x201dc4130001)) (q (w 0x28c000403d894e 0x10e4ab80008083 0x2022c0950001 0x2ac0004027804e) (w 0x12654d8000808f 0x52000c0110001 0x3e00c800f00b2 0x741b480b10079))) (q (q (w 0x61c01740118006 0x17e400e8223040e 0x7400880730bba 0x7c3aa80350006) (w 0x31401e4011916a 0xba00ac0230092 0x64c01740198976 0xfc04940358072)) (q (w 0xc541bf817b004a 0x57401a847d05e2 0x3c01b82cf0236 0x7cc02c80210096) (w 0x12402180050056 0x4400e8007002a 0xea002c7550046 0x11c01780010326)))) (q (q (q (w 0x1d52000c0050eaa 0x4cc005400f807a 0x4c25d88d10062 0x2401981bd09c6) (w 0x31c020872d056a 0x440008047001e 0x1d540018023003e 0x600d8005003a)) (q (w 0x5402480590561 0x138a002c023000e 0x24019800b037a 0x12ec016872d027e) (w 0x9c15a8005008e 0x440098045002e 0x743aa8003003e 0x61c46840038002))) (q (q (w 0x4dc04482f10586 0x4fc0de81f3056a 0x7401180490086 0x11c00c8454800b) (w 0x7c0088003000a 0x3400d80010eaa 0x30401e400185be 0xb7c00080110eaa)) (q (w 0x2001c30d0003 0xa43a840058616 0x14001800105b6 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h59 h80 h92 h95 h107 h115 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574723 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4162,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1150 u31 31),(R u98 Z2160 98),Z3560⟩,⟨Z342,(R u59 Z1361 59),(R u127 Z2416 127),Z3868⟩,⟨Z663,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2782,(R Z3970 u107 107)⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),(R u59 Z3080 59),Z4072⟩⟩,⟨⟨(R u1 Z99 1),Z1190,Z2242,Z3633⟩,⟨(R u65 Z443 65),(R (R Z1469 u31 31) u61 61),(R Z2512 u51 51),Z3909⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 (R Z1745 u66 66) 98),(R u127 Z2847 127),(R Z3995 u107 107)⟩,⟨Z970,Z2009,Z3317,Z4096⟩⟩,⟨⟨Z194,Z1225,(R Z2327 u125 125),Z3756⟩,⟨Z544,Z1512,(R (R u115 Z2642 115) u123 123),Z3930⟩,⟨(R u80 Z813 80),(R u98 Z1839 98),Z2912,Z4019⟩,⟨Z1038,Z2041,Z3395,(R Z4116 u107 107)⟩⟩,⟨⟨(R Z272 u2 2),Z1282,Z2357,Z3808⟩,⟨Z624,Z1539,(R (R Z2726 u55 55) u61 61),Z3951⟩,⟨(R u18 (R u1 Z836 1) 18),Z1900,Z2998,Z4052⟩,⟨Z1076,Z2076,Z3467,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4166,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1155 u31 31) u55 55),(R u59 Z2180 59),Z3594⟩,⟨Z350,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u127 Z2428 127),Z3878⟩,⟨Z670,(R u98 (R u65 Z1692 65) 98),Z2793,Z3976⟩,⟨(R Z941 u51 51),Z1962,(R (R Z3198 u61 61) u64 64),(R Z4077 u124 124)⟩⟩,⟨⟨(R u65 Z118 65),Z1200,(R (R Z2300 u47 47) u61 61),Z3663⟩,⟨(R u65 Z450 65),Z1479,(R u34 (R u18 Z2557 18) 34),Z3915⟩,⟨(R u80 Z751 80),(R Z1794 u107 107),Z2859,Z4000⟩,⟨(R u18 Z974 18),Z2016,Z3325,Z4101⟩⟩,⟨⟨(R u1 Z211 1),Z1229,Z2331,Z3762⟩,⟨(R Z560 u107 107),Z1516,Z2664,Z3936⟩,⟨(R u80 Z817 80),Z1868,Z2948,Z4030⟩,⟨Z1057,Z2045,Z3434,(R Z4121 u107 107)⟩⟩,⟨⟨Z309,(R u18 Z1293 18),Z2362,Z3823⟩,⟨Z634,Z1545,(R Z2747 u125 125),Z3956⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),(R Z3015 u124 124),Z4056⟩,⟨(R u18 Z1087 18),(R Z2112 u107 107),Z3495,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1179 u95 95),(R Z2192 u47 47),Z3613⟩,⟨(R u80 Z399 80),Z1404,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3896⟩,⟨(R Z692 u16 16),(R u98 Z1731 98),Z2804,Z3980⟩,⟨Z951,(R (R Z1984 u47 47) u55 55),Z3220,(R Z4082 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),Z1212,Z2306,Z3684⟩,⟨Z512,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3919⟩,⟨(R u80 Z804 80),(R u34 Z1812 34),(R (R Z2884 u55 55) u64 64),Z4008⟩,⟨(R u18 Z985 18),Z2021,Z3337,Z4105⟩⟩,⟨⟨(R u65 Z232 65),Z1259,Z2338,Z3773⟩,⟨(R Z588 u16 16),Z1529,(R u115 Z2679 115),Z3940⟩,⟨(R u80 Z821 80),Z1880,(R (R Z2961 u123 123) u125 125),Z4037⟩,⟨Z1064,Z2054,Z3452,Z4125⟩⟩,⟨⟨Z318,(R u18 Z1303 18),Z2367,Z3831⟩,⟨Z651,Z1552,Z2753,Z3960⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R u63 (R u59 Z3025 59) 63),Z4061⟩,⟨(R u82 Z1103 82),(R u34 Z2131 34),Z3505,(R Z4149 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z1184,Z2230,Z3618⟩,⟨(R u1 Z411 1),Z1412,(R u80 Z2465 80),Z3903⟩,⟨(R u80 Z701 80),(R u98 Z1737 98),(R u127 Z2840 127),Z3986⟩,⟨(R u115 Z961 115),Z2005,(R (R Z3226 u125 125) u128 128),Z4088⟩⟩,⟨⟨(R Z165 u2 2),Z1218,Z2317,Z3733⟩,⟨Z525,Z1502,(R u115 Z2630 115),Z3925⟩,⟨(R u80 Z808 80),(R u98 Z1827 98),(R Z2906 u128 128),(R Z4013 u124 124)⟩,⟨(R u82 Z1012 82),Z2029,Z3359,(R Z4112 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z1271,Z2343,Z3800⟩,⟨Z619,Z1534,Z2700,Z3946⟩,⟨(R u80 Z826 80),Z1892,Z2966,Z4045⟩,⟨Z1071,Z2059,Z3462,(R Z4131 u124 124)⟩⟩,⟨⟨Z332,(R u82 Z1323 82),Z2375,Z3854⟩,⟨Z656,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2762,Z3965⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R u59 Z3073 59),Z4067⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3540,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4163 u124 124),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),Z3582⟩,⟨Z345,Z1381,(R u127 Z2418 127),Z3873⟩,⟨Z664,(R u34 (R u1 Z1666 1) 34),Z2783,Z3971⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),(R u59 Z3081 59),Z4074⟩⟩,⟨⟨(R u1 Z100 1),Z1191,Z2276,Z3639⟩,⟨(R u65 Z446 65),(R (R Z1470 u31 31) u61 61),(R u115 Z2525 115),Z3911⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1746,(R u127 (R u115 Z2849 115) 127),(R Z3996 u107 107)⟩,⟨(R u18 Z971 18),Z2010,Z3318,Z4098⟩⟩,⟨⟨(R u1 Z195 1),Z1226,(R Z2328 u125 125),Z3758⟩,⟨Z546,Z1513,(R (R u115 Z2645 115) u123 123),Z3931⟩,⟨(R u80 Z814 80),(R u98 Z1841 98),(R u59 Z2914 59),Z4021⟩,⟨Z1051,Z2042,Z3397,(R Z4117 u107 107)⟩⟩,⟨⟨Z275,Z1286,Z2358,Z3809⟩,⟨Z628,Z1540,Z2733,Z3952⟩,⟨(R u18 (R u1 Z838 1) 18),Z1901,Z3001,Z4053⟩,⟨(R u18 Z1077 18),Z2096,Z3488,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4167 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1156,(R u59 Z2184 59),Z3595⟩,⟨Z351,(R (R Z1393 u95 95) u123 123),(R Z2430 u107 107),Z3879⟩,⟨Z671,(R u98 (R u65 Z1694 65) 98),Z2794,Z3977⟩,⟨Z948,(R (R Z1979 u47 47) u55 55),(R (R Z3199 u61 61) u64 64),Z4078⟩⟩,⟨⟨(R u65 Z125 65),Z1202,(R (R Z2302 u47 47) u61 61),Z3670⟩,⟨(R u65 Z452 65),(R Z1494 u95 95),(R u34 (R u18 Z2560 18) 34),(R Z3916 u124 124)⟩,⟨(R u80 Z754 80),Z1799,(R (R Z2880 u55 55) u64 64),Z4002⟩,⟨(R u18 Z981 18),Z2018,Z3327,Z4102⟩⟩,⟨⟨(R u65 Z226 65),Z1230,Z2332,Z3763⟩,⟨Z565,Z1525,Z2665,Z3937⟩,⟨(R u80 Z818 80),Z1874,Z2958,(R Z4032 u124 124)⟩,⟨Z1058,Z2047,Z3439,(R (R Z4122 u107 107) u124 124)⟩⟩,⟨⟨Z310,(R u18 Z1297 18),Z2363,Z3826⟩,⟨Z643,Z1546,(R Z2748 u125 125),Z3957⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),(R Z3017 u124 124),Z4057⟩,⟨(R u18 Z1089 18),(R Z2116 u107 107),Z3496,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1180 u95 95),Z2224,Z3614⟩,⟨Z402,Z1406,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3897⟩,⟨(R Z694 u16 16),(R u98 Z1732 98),Z2805,Z3982⟩,⟨(R u115 Z952 115),Z1985,Z3221,Z4083⟩⟩,⟨⟨(R u65 Z129 65),Z1213,Z2307,Z3686⟩,⟨Z513,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3921⟩,⟨(R u80 Z805 80),(R u34 Z1813 34),Z2891,Z4009⟩,⟨(R u82 Z997 82),Z2025,Z3339,Z4107⟩⟩,⟨⟨(R u65 Z233 65),Z1262,Z2339,Z3774⟩,⟨(R Z590 u16 16),Z1530,(R u115 Z2680 115),Z3941⟩,⟨(R u80 Z822 80),Z1881,(R Z2962 u123 123),Z4038⟩,⟨Z1065,Z2056,Z3456,Z4126⟩⟩,⟨⟨Z320,(R u18 Z1305 18),Z2369,Z3832⟩,⟨Z652,Z1606,Z2755,Z3962⟩,⟨(R u82 Z901 82),(R u34 Z1923 34),(R u63 (R u59 Z3030 59) 63),(R Z4063 u124 124)⟩,⟨(R u82 Z1107 82),(R u34 Z2135 34),Z3506,(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1187,Z2233,Z3619⟩,⟨(R u1 Z417 1),Z1413,(R u80 Z2470 80),Z3906⟩,⟨(R u80 Z713 80),(R u98 Z1739 98),(R u127 Z2841 127),Z3988⟩,⟨(R u115 Z962 115),Z2006,(R (R Z3227 u125 125) u128 128),Z4090⟩⟩,⟨⟨Z172,Z1222,(R Z2323 u125 125),Z3735⟩,⟨Z530,Z1503,(R u115 Z2633 115),Z3927⟩,⟨(R u80 Z809 80),(R u98 Z1828 98),(R Z2907 u128 128),(R Z4014 u124 124)⟩,⟨(R Z1021 u92 92),Z2031,Z3372,Z4113⟩⟩,⟨⟨Z244,Z1273,Z2344,Z3801⟩,⟨Z620,Z1535,(R (R Z2721 u55 55) u61 61),Z3948⟩,⟨(R u80 Z827 80),Z1893,Z2978,Z4046⟩,⟨Z1072,Z2060,Z3463,Z4132⟩⟩,⟨⟨Z336,(R u82 Z1332 82),Z2377,Z3857⟩,⟨Z658,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2778,Z3966⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R u59 Z3074 59),(R Z4068 u107 107)⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3542,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4164,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1153 u31 31) u55 55),(R u59 Z2173 59),Z3589⟩,⟨Z347,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u127 Z2422 127),Z3874⟩,⟨Z665,(R u34 (R u1 Z1669 1) 34),Z2787,Z3972⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),Z3091,Z4075⟩⟩,⟨⟨(R u1 Z102 1),Z1192,(R (R Z2297 u47 47) u61 61),Z3641⟩,⟨(R u65 Z447 65),(R (R Z1471 u31 31) u61 61),Z2539,Z3913⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u115 Z1778 115),(R u127 (R u115 Z2850 115) 127),Z3997⟩,⟨(R u18 Z972 18),Z2011,Z3319,(R Z4099 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z1227,Z2329,Z3759⟩,⟨Z550,Z1514,(R (R u115 Z2646 115) u123 123),Z3933⟩,⟨(R u80 Z815 80),Z1852,Z2922,(R Z4023 u107 107)⟩,⟨Z1052,Z2043,Z3399,(R Z4119 u107 107)⟩⟩,⟨⟨Z300,Z1288,Z2359,Z3816⟩,⟨Z630,Z1541,Z2736,Z3953⟩,⟨(R u18 (R u1 Z840 1) 18),Z1903,Z3010,(R Z4054 u107 107)⟩,⟨(R u18 Z1081 18),Z2100,Z3489,(R Z4139 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1161,(R u59 Z2186 59),Z3596⟩,⟨(R Z377 u16 16),Z1400,Z2435,Z3881⟩,⟨Z680,(R u98 (R u65 Z1695 65) 98),Z2799,Z3978⟩,⟨Z949,(R (R Z1982 u47 47) u55 55),(R (R Z3200 u61 61) u64 64),Z4080⟩⟩,⟨⟨(R u65 Z126 65),Z1210,Z2303,Z3680⟩,⟨Z459,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3917⟩,⟨(R u80 Z757 80),(R u34 Z1810 34),(R (R Z2881 u55 55) u64 64),Z4004⟩,⟨(R u18 Z982 18),Z2019,Z3328,(R Z4103 u107 107)⟩⟩,⟨⟨(R u65 Z227 65),Z1231,Z2333,Z3764⟩,⟨Z574,Z1527,Z2666,(R Z3938 u124 124)⟩,⟨(R u80 Z819 80),Z1875,(R (R Z2959 u123 123) u125 125),Z4034⟩,⟨Z1059,Z2051,Z3445,(R Z4123 u107 107)⟩⟩,⟨⟨Z314,(R u18 Z1299 18),Z2364,Z3829⟩,⟨Z647,Z1547,(R Z2750 u125 125),Z3958⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),(R u63 (R u59 Z3019 59) 63),Z4058⟩,⟨(R u18 Z1093 18),Z2117,Z3498,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1181 u95 95),Z2228,Z3615⟩,⟨Z406,Z1407,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3900⟩,⟨(R Z695 u16 16),(R u98 Z1735 98),(R u127 Z2834 127),Z3984⟩,⟨(R u115 Z953 115),Z1997,(R (R Z3224 u125 125) u128 128),Z4084⟩⟩,⟨⟨(R u65 Z130 65),Z1214,Z2309,Z3688⟩,⟨Z517,Z1500,(R u98 (R u82 Z2587 82) 98),Z3923⟩,⟨(R u80 Z806 80),(R u34 Z1814 34),Z2897,Z4010⟩,⟨(R u82 Z1000 82),Z2026,Z3341,Z4109⟩⟩,⟨⟨(R u65 Z237 65),Z1265,Z2341,Z3794⟩,⟨(R u80 Z596 80),Z1532,Z2692,Z3944⟩,⟨(R u80 Z823 80),Z1886,(R (R Z2964 u123 123) u125 125),(R Z4039 u107 107)⟩,⟨Z1069,Z2057,Z3458,Z4128⟩⟩,⟨⟨Z329,(R u18 Z1306 18),Z2371,Z3848⟩,⟨Z653,Z1617,Z2756,Z3963⟩,⟨(R u82 Z902 82),(R u34 Z1924 34),(R u63 (R u59 Z3037 59) 63),Z4064⟩,⟨(R u82 Z1109 82),(R u34 Z2137 34),Z3536,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1188,Z2235,Z3620⟩,⟨(R u1 Z423 1),Z1418,(R Z2482 u128 128),(R Z3907 u107 107)⟩,⟨Z722,(R u98 Z1740 98),(R u127 (R u115 Z2843 115) 127),Z3992⟩,⟨(R u115 Z963 115),Z2007,(R u127 Z3260 127),Z4093⟩⟩,⟨⟨Z173,Z1223,(R Z2325 u125 125),Z3739⟩,⟨Z531,Z1504,(R u115 Z2636 115),Z3928⟩,⟨(R u80 Z811 80),(R u98 Z1829 98),(R Z2909 u128 128),Z4015⟩,⟨Z1023,Z2039,Z3375,(R Z4114 u107 107)⟩⟩,⟨⟨Z247,Z1274,Z2345,Z3803⟩,⟨Z621,Z1536,(R (R Z2722 u55 55) u61 61),Z3949⟩,⟨(R u80 Z829 80),Z1894,Z2989,(R Z4048 u124 124)⟩,⟨Z1074,Z2063,Z3464,Z4134⟩⟩,⟨⟨Z340,(R Z1337 u92 92),Z2381,Z3861⟩,⟨Z659,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2779,Z3968⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),(R u59 Z3075 59),Z4069⟩,⟨(R u82 Z1121 82),(R u98 Z2152 98),Z3543,(R Z4160 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4165 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1154 u31 31) u55 55),(R u59 Z2178 59),Z3591⟩,⟨Z348,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u127 Z2424 127),Z3875⟩,⟨Z666,(R u98 (R u65 Z1689 65) 98),Z2788,Z3974⟩,⟨Z917,Z1958,Z3177,Z4076⟩⟩,⟨⟨(R u1 Z103 1),Z1197,(R (R Z2299 u47 47) u61 61),Z3661⟩,⟨(R u65 Z449 65),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3914⟩,⟨(R (R Z750 u31 31) u47 47),(R u115 Z1791 115),(R u127 Z2852 127),Z3998⟩,⟨(R u18 Z973 18),Z2013,Z3321,(R Z4100 u124 124)⟩⟩,⟨⟨(R u1 Z205 1),Z1228,Z2330,Z3761⟩,⟨Z555,Z1515,Z2647,Z3935⟩,⟨(R u80 Z816 80),Z1866,Z2947,Z4025⟩,⟨Z1053,Z2044,Z3432,(R Z4120 u107 107)⟩⟩,⟨⟨Z308,(R u18 Z1290 18),Z2361,Z3817⟩,⟨Z632,Z1542,Z2739,Z3954⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),(R Z3013 u124 124),Z4055⟩,⟨(R u18 Z1083 18),Z2109,Z3493,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1177 u95 95),(R u59 Z2190 59),Z3602⟩,⟨(R Z378 u16 16),Z1401,(R (R Z2456 u47 47) u64 64),Z3895⟩,⟨Z681,(R u34 (R Z1729 u2 2) 34),Z2802,(R Z3979 u124 124)⟩,⟨(R u115 Z950 115),(R (R Z1983 u47 47) u55 55),(R (R Z3201 u61 61) u64 64),(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z127 65),Z1211,Z2304,Z3682⟩,⟨(R Z509 u66 66),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3918⟩,⟨(R Z776 u95 95),(R u34 Z1811 34),(R (R Z2883 u55 55) u64 64),Z4007⟩,⟨(R u18 Z984 18),Z2020,Z3335,Z4104⟩⟩,⟨⟨(R u65 Z231 65),Z1235,Z2336,Z3765⟩,⟨Z581,Z1528,(R Z2671 u51 51),Z3939⟩,⟨(R u80 Z820 80),Z1877,(R (R Z2960 u123 123) u125 125),Z4035⟩,⟨Z1063,Z2053,Z3451,Z4124⟩⟩,⟨⟨Z317,(R u18 Z1302 18),Z2365,Z3830⟩,⟨Z650,Z1551,(R Z2752 u125 125),(R Z3959 u124 124)⟩,⟨(R u18 Z891 18),(R u34 Z1918 34),(R u63 (R u59 Z3024 59) 63),Z4060⟩,⟨(R u18 Z1095 18),(R u34 Z2128 34),Z3500,Z4148⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1182,Z2229,Z3617⟩,⟨(R u1 Z408 1),Z1411,(R (R Z2461 u16 16) u64 64),Z3902⟩,⟨(R u80 Z700 80),(R u98 Z1736 98),(R u127 (R u115 Z2837 115) 127),Z3985⟩,⟨Z960,Z2002,(R (R Z3225 u125 125) u128 128),Z4086⟩⟩,⟨⟨Z139,Z1215,Z2315,Z3719⟩,⟨Z519,Z1501,(R u115 Z2624 115),Z3924⟩,⟨(R u80 Z807 80),(R u98 Z1826 98),Z2898,Z4012⟩,⟨(R u82 Z1009 82),Z2028,Z3352,Z4110⟩⟩,⟨⟨(R u65 Z238 65),Z1268,Z2342,Z3799⟩,⟨Z618,Z1533,(R Z2699 u124 124),Z3945⟩,⟨(R u80 Z825 80),Z1887,Z2965,Z4041⟩,⟨Z1070,Z2058,Z3460,Z4129⟩⟩,⟨⟨Z330,(R u82 Z1319 82),Z2374,Z3849⟩,⟨Z654,(R (R Z1628 u31 31) u64 64),Z2757,Z3964⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),(R u59 (R Z3042 u51 51) 59),Z4066⟩,⟨(R u82 Z1113 82),(R u98 Z2145 98),Z3538,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1189,Z2240,Z3632⟩,⟨(R u65 Z441 65),Z1447,Z2488,Z3908⟩,⟨Z724,(R u98 Z1742 98),(R u127 Z2846 127),Z3994⟩,⟨Z964,Z2008,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4094⟩⟩,⟨⟨(R Z191 u66 66),Z1224,(R Z2326 u125 125),Z3741⟩,⟨Z541,Z1510,(R (R u115 Z2641 115) u123 123),(R Z3929 u107 107)⟩,⟨(R u80 Z812 80),(R u98 Z1837 98),(R Z2910 u128 128),Z4016⟩,⟨Z1027,Z2040,Z3380,(R Z4115 u107 107)⟩⟩,⟨⟨(R Z270 u2 2),Z1277,Z2356,Z3806⟩,⟨Z622,Z1538,(R (R Z2724 u55 55) u61 61),(R Z3950 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,Z2997,Z4050⟩,⟨Z1075,Z2064,Z3465,Z4136⟩⟩,⟨⟨Z341,Z1341,(R u127 Z2411 127),Z3866⟩,⟨Z660,(R u80 Z1646 80),Z2781,Z3969⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),(R u59 Z3079 59),Z4070⟩,⟨Z1129,(R u98 Z2157 98),Z3553,Z4161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
