import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15033171992) (lf 155655) (lf 155655)) (lf 368681) (lf 98531217821732469624815622) (lf 68727060930637)) (node (node (lf 25840603750411) (lf 16912769148) (lf 25840603750411) (lf 25840603750411)) (lf 4094042157) (lf 1504245711217672206) (lf 2072811)) (node (node (lf 29139004497941) (lf 128657222615126) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497287824) (lf 1744981) (lf 3211559)) (node (lf 121508719763613) (lf 1548349) (lf 139103322218715) (lf 3408225))) (node (node (node (lf 4765048839) (lf 119857237147676) (lf 4765048839) (lf 4765048839)) (lf 56628003266567) (lf 15638077641) (lf 1974385)) (node (node (lf 113811198697611) (lf 12482797626) (lf 113811198697611) (lf 113811198697611)) (lf 26941189349391) (lf 62127843434513) (lf 16980549853)) (node (node (lf 14429642887) (lf 131956428636256) (lf 14429642887) (lf 14429642887)) (lf 3557187605) (lf 5973401623) (lf 3211577)) (node (lf 87971601793166) (lf 103916399665309) (lf 1585320401323098192) (lf 3285391))) (node (node (node (lf 2885902347) (lf 123155906297886) (lf 2885902347) (lf 2885902347)) (lf 11342766217) (lf 113813212455051) (lf 7852679219)) (node (node (lf 114910844559501) (lf 123158187999296) (lf 114910844559501) (lf 114910844559501)) (lf 35737416622121) (lf 132505178595473) (lf 3547567)) (node (node (lf 50031738724379) (lf 16912449638) (lf 50031738724379) (lf 50031738724379)) (lf 12416606375) (lf 1794139) (lf 3178821)) (node (lf 53328528777241) (lf 1441187618913452080) (lf 1876195) (lf 3416479))) (node (node (node (lf 9887797121270329483274) (lf 14362632278) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 102816082665643) (lf 7315628109) (lf 16443662517)) (node (node (lf 82814444134824463330082835) (lf 16912449603) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 63228026183699) (lf 3391773)) (node (lf 120407194820755) (lf 1581241) (lf 53332555817045) (lf 3277139)) (node (lf 123708011454621) (lf 630851) (lf 16175145129) (lf 15369109520)))) (node (node (node (node (lf 9518817198302440800262) (lf 15704342552) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384611) (lf 113263121064070) (lf 110016824868412175078228012)) (node (node (lf 43433863667727) (lf 113261375242286) (lf 43433863667727) (lf 43433863667727)) (lf 11879686315) (lf 113813078204559) (lf 1990875)) (node (node (lf 1237015) (lf 123159932829786) (lf 1237015) (lf 1237015)) (lf 63225878437907) (lf 7852466261) (lf 3244331)) (node (lf 8117414157133615939724) (lf 68723839311931) (lf 139103322218709) (lf 3539297))) (node (node (node (lf 11208351879) (lf 131951865233436) (lf 11208351879) (lf 11208351879)) (lf 11342766215) (lf 1663051) (lf 1657386792259289136)) (node (node (lf 113811198828687) (lf 123157785346106) (lf 113811198828687) (lf 113811198828687)) (lf 1360112928808026126) (lf 53331750363153) (lf 139104664395965)) (node (node (lf 48932092846101) (lf 1876070) (lf 48932092846101) (lf 48932092846101)) (lf 7852204085) (lf 118211661586583) (lf 3506491)) (node (lf 18144022470681) (lf 106115557073053) (lf 123709890896033) (lf 3482023))) (node (node (node (lf 10403029131) (lf 128653464518686) (lf 10403029131) (lf 10403029131)) (lf 15637815465) (lf 129206509461643) (lf 7718199347)) (node (node (lf 7674638247921714299016) (lf 128655746220096) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688721) (lf 132506252353737) (lf 3293453)) (node (node (lf 50029859659787) (lf 133057014022256) (lf 50029859659787) (lf 50029859659787)) (lf 12349489318) (lf 1558296054712647706) (lf 3293509)) (node (lf 35736342700049) (lf 11806208974138999439392) (lf 7047274595) (lf 85771570872336))) (node (node (node (lf 95118293049483) (lf 15033720928) (lf 95118293049483) (lf 95118293049483)) (lf 129204227498123) (lf 13758980237) (lf 16443416757)) (node (node (lf 14161191059) (lf 13825253454) (lf 14161191059) (lf 14161191059)) (lf 132504104607919) (lf 118211795902611) (lf 3408159)) (node (lf 8043618172539944263826) (lf 1531963) (lf 68725718605909) (lf 3424599)) (node (lf 1008911880453079196) (lf 11953940565911115726914) (lf 59930564976683) (lf 133050571571216)))) (node (node (node (node (lf 1204363) (lf 86871887822876) (lf 1204363) (lf 1204363)) (lf 1482921) (lf 4899528713) (lf 132507057873069)) (node (node (lf 87420906365063) (lf 11677769774) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 114363102445710) (lf 1794235)) (node (node (lf 47830836371475) (lf 128657491050586) (lf 47830836371475) (lf 47830836371475)) (lf 16308936883) (lf 16443416787) (lf 3506479)) (node (lf 1288047087694594070) (lf 68723839311925) (lf 139103322218653) (lf 3342697))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 13356032135) (lf 13356032135)) (lf 3288670247) (lf 58829979639883) (lf 132506990739664)) (node (node (lf 1187857) (lf 128655343566906) (lf 1187857) (lf 1187857)) (lf 96218744414351) (lf 123709085573325) (lf 3195139)) (node (node (lf 84628054252200188107210760) (lf 16108003440) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12685058227) (lf 118211594469526) (lf 3350935)) (node (lf 18144022437905) (lf 7084401006900703232156) (lf 15101198496) (lf 3342709))) (node (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (lf 1400875) (lf 1053962173398212746) (lf 16309182643)) (node (node (lf 1812111379) (lf 13825065027) (lf 1812111379) (lf 1812111379)) (lf 35737416572945) (lf 8265082710607389065360) (lf 3424531)) (node (lf 87421711769739) (lf 11946737814) (lf 121510733439179) (lf 3342667)) (node (lf 88521357631633) (lf 106115490054304) (lf 6913024039) (lf 102264245534736))) (node (node (node (lf 112710479126669) (lf 1335398) (lf 112710479126669) (lf 112710479126669)) (lf 8633913991695816810658) (lf 15906611405) (lf 843863)) (node (node (lf 12013756563) (lf 131955220676686) (lf 12013756563) (lf 12013756563)) (lf 132503030833297) (lf 120410953375891) (lf 3522847)) (node (lf 1286173) (lf 1414163272302936090) (lf 53332555767837) (lf 3359067)) (node (lf 352291) (lf 1745101) (lf 1630362445917274154) (lf 1335320)))) (node (node (node (node (lf 1105927) (lf 105563585773596) (lf 1105927) (lf 1105927)) (lf 1876149) (lf 7047159881) (lf 9298240007368016167084)) (node (node (lf 113810124972175) (lf 131953073193006) (lf 113810124972175) (lf 113810124972175)) (lf 15906349229) (lf 53331750412361) (lf 1711436585663037532)) (node (node (lf 14429642899) (lf 15033213024) (lf 14429642899) (lf 14429642899)) (lf 8929061900174174208146) (lf 16443416725) (lf 3195187)) (node (lf 88521357615247) (lf 95509714816837451367415836) (lf 9298167940976811344028) (lf 3506539))) (node (node (node (lf 1138699) (lf 10603749406) (lf 1138699) (lf 1138699)) (lf 7046832169) (lf 99740291179273090748661770) (lf 1085497268139327664)) (node (node (lf 82209907429036952849072136) (lf 12885450816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96768768655502) (lf 132505178595529) (lf 3326211)) (node (node (lf 17044376608779) (lf 16913309820) (lf 17044376608779) (lf 17044376608779)) (lf 12685058197) (lf 48934106505241) (lf 3473729)) (node (lf 53328528793617) (lf 9298010295745849426076) (lf 827491) (lf 3187075))) (node (node (node (lf 13624500363) (lf 12886237248) (lf 13624500363) (lf 13624500363)) (lf 58827026554891) (lf 7315497035) (lf 68727329415221)) (node (node (lf 3422740499) (lf 835651) (lf 3422740499) (lf 3422740499)) (lf 91882494582086001678942224) (lf 50033618231379) (lf 3424537)) (node (lf 120407060603027) (lf 1405154423310975000) (lf 14698569931) (lf 3490127)) (node (lf 123705863954577) (lf 614467) (lf 62129454243913) (lf 117657408552976))) (node (node (node (lf 1171471) (lf 16107462768) (lf 1171471) (lf 1171471)) (lf 3288703019) (lf 1695823) (lf 16376463544)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 132504104607889) (lf 981902380739747986) (lf 3260709)) (node (lf 85837127663781805736280076) (lf 12550824107) (lf 68725718556701) (lf 3539291)) (node (lf 1466531) (lf 47834058006599) (lf 1941613) (lf 548888))))) (node (node (node (node (node (lf 286727) (lf 827416) (lf 286727) (lf 286727)) (lf 434217) (lf 118211393167559) (lf 68727060930605)) (node (node (lf 43432789794827) (lf 102266258800686) (lf 43432789794827) (lf 43432789794827)) (lf 3288702989) (lf 114912858300615) (lf 2072795)) (node (node (lf 46731190542357) (lf 131955757547606) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827363070096) (lf 5973385299) (lf 3309863)) (node (lf 6936696433977169445004) (lf 35738222026805) (lf 123709890977949) (lf 3473761))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (lf 10846892702916925472774) (lf 14027399305) (lf 1657386792527921232)) (node (node (lf 96217938911367) (lf 113262180548666) (lf 96217938911367) (lf 96217938911367)) (lf 1360113478899417126) (lf 62128917192781) (lf 16980549821)) (node (node (lf 963857191810515078) (lf 133055940280416) (lf 963857191810515078) (lf 963857191810515078)) (lf 7852171315) (lf 5839151127) (lf 3359035)) (node (lf 87971601760398) (lf 103916399599773) (lf 1585320401323098144) (lf 3375473))) (node (node (node (lf 5033385995) (lf 10604027934) (lf 5033385995) (lf 5033385995)) (lf 15637749927) (lf 120410282221707) (lf 64329148424243)) (node (node (lf 114910844690577) (lf 12885729344) (lf 114910844690577) (lf 114910844690577)) (lf 62125695688745) (lf 132506252353741) (lf 3383707)) (node (node (lf 32437673615379) (lf 131957099724906) (lf 32437673615379) (lf 32437673615379)) (lf 12416606359) (lf 51133398212635) (lf 3195205)) (node (lf 35736342732817) (lf 1441187618913452064) (lf 1908965) (lf 3539325))) (node (node (node (lf 86321394720907) (lf 14630469667) (lf 86321394720907) (lf 86321394720907)) (lf 96218878664843) (lf 14027432139) (lf 134706483601589)) (node (node (lf 10134659219) (lf 117661569302606) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 102158438002440724053245970) (lf 3490077)) (node (lf 102815008776331) (lf 1515689) (lf 53332555817037) (lf 3293523)) (node (lf 123708011454609) (lf 696387) (lf 15638012073) (lf 9664512016)))) (node (node (node (node (lf 1138823) (lf 16107044888) (lf 1138823) (lf 1138823)) (lf 1417379) (lf 117661167575174) (lf 110016824881924623227781164)) (node (node (lf 87420906365067) (lf 117659421818926) (lf 87420906365067) (lf 87420906365067)) (lf 12684992683) (lf 114363102478534) (lf 1990843)) (node (node (lf 17044108140563) (lf 14630559834) (lf 17044108140563) (lf 17044108140563)) (lf 11289920812058490978322) (lf 5973385237) (lf 3359023)) (node (lf 8117414155484147122316) (lf 68723570860085) (lf 123709890928797) (lf 3359079))) (node (node (node (lf 13355835527) (lf 133051376877596) (lf 13355835527) (lf 13355835527)) (lf 11745419399) (lf 50033081294923) (lf 132507057856721)) (node (node (lf 6420178585566483398790) (lf 12483076154) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 97318524510375) (lf 62127843385361) (lf 1139544861982818492)) (node (node (lf 48932092846089) (lf 15704342629) (lf 48932092846089) (lf 48932092846089)) (lf 4094074901) (lf 14430126278) (lf 3522875)) (node (lf 18144022470673) (lf 139101174472877) (lf 15101296848) (lf 3506545))) (node (node (node (lf 11476770955) (lf 131951999451166) (lf 11476770955) (lf 11476770955)) (lf 12416524425) (lf 981897982156300426) (lf 16443662547)) (node (node (lf 7674638256168252850316) (lf 131954281152576) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605713) (lf 123709085524113) (lf 3326221)) (node (node (lf 50031738740763) (lf 138554572243056) (lf 50031738740763) (lf 50031738740763)) (lf 12349489302) (lf 1558296054712582170) (lf 3342661)) (node (lf 53328528744465) (lf 106115557105825) (lf 7047274567) (lf 86871082516496))) (node (node (node (lf 112710479093899) (lf 1335397) (lf 112710479093899) (lf 112710479093899)) (lf 102816082649227) (lf 14832771277) (lf 9298262528114529304756)) (node (node (lf 10403111059) (lf 15369617486) (lf 10403111059) (lf 10403111059)) (lf 132503030849681) (lf 133605361361107) (lf 3440927)) (node (lf 8043618172539944263818) (lf 33539064422427) (lf 68725718605901) (lf 3539287)) (node (lf 1008911880453079184) (lf 1679561) (lf 58830516477995) (lf 138548129792016)))) (node (node (node (node (lf 1335435) (lf 10940022812) (lf 1335435) (lf 1335435)) (lf 1876137) (lf 5973352521) (lf 139104396091597)) (node (node (lf 96216999387271) (lf 15369355310) (lf 96216999387271) (lf 96216999387271)) (lf 11879686285) (lf 113813011087502) (lf 1135040162709586106)) (node (node (lf 10256777027746147745798) (lf 131956025983066) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12550824083) (lf 14295916693) (lf 3522863)) (node (lf 1288047087694594062) (lf 35738221912093) (lf 139103053717661) (lf 3359083))) (node (node (node (lf 1122313) (lf 95668115193886) (lf 1122313) (lf 1122313)) (lf 3825541159) (lf 50033081278475) (lf 132506990739632)) (node (node (lf 44531361898509) (lf 131953878499386) (lf 44531361898509) (lf 44531361898509)) (lf 792729753094504590) (lf 132505178595533) (lf 3227907)) (node (node (lf 84628054252200188107194376) (lf 16241279077) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16443154611) (lf 53332287348821) (lf 3375425)) (node (lf 35736342749209) (lf 9298023808194401697964) (lf 123709823778976) (lf 3252619))) (node (node (node (lf 13624270987) (lf 12482723875) (lf 13624270987) (lf 13624270987)) (lf 58827026571307) (lf 1679437) (lf 1099011914909499570)) (node (node (lf 3422724115) (lf 14362001475) (lf 3422724115) (lf 3422724115)) (lf 62126769446953) (lf 8855378520966094717072) (lf 3277077)) (node (lf 102815008792731) (lf 1515577) (lf 14832853203) (lf 3359055)) (node (lf 106113677910173) (lf 106115489988768) (lf 6912794663) (lf 105562780467216))) (node (node (node (lf 112711552868493) (lf 15704342563) (lf 112711552868493) (lf 112711552868493)) (lf 8633859947400709554314) (lf 14832738445) (lf 205616325640278)) (node (node (lf 14161240211) (lf 133054732320846) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 133605092909203) (lf 3178789)) (node (lf 51131384569883) (lf 1414162721943142426) (lf 68725987057741) (lf 3391835)) (node (lf 417827) (lf 1876181) (lf 1630361895557480490) (lf 11677319192)))) (node (node (node (node (lf 2617368583) (lf 10469531676) (lf 2617368583) (lf 2617368583)) (lf 1026919682631073954) (lf 14027399367) (lf 8855504637150434525356)) (node (node (lf 113811198713999) (lf 133052584837166) (lf 113811198713999) (lf 113811198713999)) (lf 15906218125) (lf 44535523123217) (lf 1711436585663037500)) (node (node (lf 10671546503) (lf 15369764960) (lf 10671546503) (lf 10671546503)) (lf 1482805) (lf 1761367) (lf 3277107)) (node (lf 88521357582479) (lf 106115557187765) (lf 9298167940976811278492) (lf 3539307))) (node (node (node (lf 1812062219) (lf 113260301500446) (lf 1812062219) (lf 1812062219)) (lf 7046897705) (lf 99740291233316286277107722) (lf 1990771)) (node (node (lf 88520417992845) (lf 113262583201856) (lf 88520417992845) (lf 88520417992845)) (lf 96218677297294) (lf 114912858284177) (lf 3350935)) (node (node (lf 32437673631771) (lf 15704342630) (lf 32437673631771) (lf 32437673631771)) (lf 16443220149) (lf 53332287332377) (lf 3506497)) (node (lf 53330676293663) (lf 1581121) (lf 860261) (lf 3219847))) (node (node (node (lf 7453250302387237781643) (lf 1335363) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 90067113590792198824411146) (lf 6241787981) (lf 13724904574675183108148)) (node (node (lf 5570224147) (lf 15704342595) (lf 5570224147) (lf 5570224147)) (lf 106114751783085) (lf 63228026200147) (lf 3522841)) (node (lf 102814874558603) (lf 12953526453) (lf 14698504347) (lf 3539279)) (node (lf 123708011454623) (lf 680003) (lf 62129454243881) (lf 119856431841296))) (node (node (node (lf 25840603766799) (lf 16241279011) (lf 25840603766799) (lf 25840603766799)) (lf 4094009387) (lf 1504246261309063238) (lf 1999032)) (node (node (lf 15944596496403) (lf 14362124374) (lf 15944596496403) (lf 15944596496403)) (lf 7084346957107568115856) (lf 1089988771796639890) (lf 3309861)) (node (lf 85837127663781805736230924) (lf 12550824091) (lf 105181121517887267174711324) (lf 3244381)) (node (lf 1859747) (lf 56630151028807) (lf 68727060930667) (lf 13825064984))))) (node (node (node (node (node (lf 548871) (lf 1875992) (lf 548871) (lf 548871)) (lf 434221) (lf 113812943986823) (lf 68726792233005)) (node (node (lf 25840603750407) (lf 105564793733166) (lf 25840603750407) (lf 25840603750407)) (lf 4094009357) (lf 114912858300559) (lf 2072763)) (node (node (lf 10182981059645284720658) (lf 133055269191766) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1466419) (lf 7852433491) (lf 3326247)) (node (lf 8117288054694580748428) (lf 35738222026797) (lf 121510733455517) (lf 3490145))) (node (node (node (lf 13355786375) (lf 15369207836) (lf 13355786375) (lf 13355786375)) (lf 10847144904496058220550) (lf 15638012041) (lf 1657386792527921200)) (node (node (lf 113810124955783) (lf 117660227125306) (lf 113810124955783) (lf 113810124955783)) (lf 1360113478899417102) (lf 53331750395921) (lf 16980484317)) (node (node (lf 48929945346057) (lf 138553498501216) (lf 48929945346057) (lf 48929945346057)) (lf 4094107701) (lf 5839052823) (lf 3391803)) (node (lf 87421510402190) (lf 106115557138589) (lf 1585320401323032608) (lf 3408241))) (node (node (node (lf 5033517067) (lf 15369224222) (lf 5033517067) (lf 5033517067)) (lf 12416589993) (lf 129207314800843) (lf 7718330451)) (node (node (lf 6493974569610265067656) (lf 15369502784) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622097) (lf 123709085556881) (lf 3178761)) (node (node (lf 50029859659795) (lf 133056611369066) (lf 50029859659795) (lf 50029859659795)) (lf 12416508055) (lf 50033349713947) (lf 3227973)) (node (lf 53328528777233) (lf 1441187618913386528) (lf 1941733) (lf 3383707))) (node (node (node (lf 95117487743115) (lf 14631067738) (lf 95117487743115) (lf 95117487743115)) (lf 129204361732267) (lf 14832738507) (lf 16980549845)) (node (node (lf 10403094675) (lf 119860592590926) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 120410953392339) (lf 3522845)) (node (lf 120407194820747) (lf 12953526453) (lf 68725987057755) (lf 3342675)) (node (lf 864779649745649808) (lf 630857) (lf 1080992018976014504) (lf 128652524994576)))) (node (node (node (node (lf 1204359) (lf 16241279000) (lf 1204359) (lf 1204359)) (lf 1482915) (lf 1646665) (lf 139104396091627)) (node (node (lf 96216999387275) (lf 119858445107246) (lf 96216999387275) (lf 96216999387275)) (lf 11611234445) (lf 936862535504150670) (lf 1925339)) (node (node (lf 17044108140551) (lf 15369715802) (lf 17044108140551) (lf 17044108140551)) (lf 12550840499) (lf 6241820693) (lf 3408175)) (node (lf 8117414157133615890572) (lf 68723570860077) (lf 139103322218701) (lf 3178857))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (lf 783718705347707014) (lf 58829174317131) (lf 132507057856689)) (node (node (lf 7600770206283894702214) (lf 15369453626) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 97318524510351) (lf 62128917192721) (lf 3162371)) (node (node (lf 84628054144109948558278664) (lf 15705350250) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 7852236853) (lf 14430126230) (lf 3277117)) (node (lf 35736342749213) (lf 139100905971869) (lf 15101296800) (lf 3539313))) (node (node (node (lf 13624254603) (lf 133051511095326) (lf 13624254603) (lf 13624254603)) (lf 15637881001) (lf 1053955576194228362) (lf 16443662515)) (node (node (lf 7674638256168252850312) (lf 133053792796736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446957) (lf 132505178546321) (lf 3457297)) (node (node (lf 85232590957988797898440714) (lf 138554706460786) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 101167016493206) (lf 12765561280206010400794) (lf 3162439)) (node (lf 53330676293657) (lf 106115288670369) (lf 7047274535) (lf 10939924496))) (node (node (node (lf 112711552835723) (lf 1876131) (lf 112711552835723) (lf 112711552835723)) (lf 129205167055019) (lf 15906513101) (lf 942183)) (node (node (lf 12013723795) (lf 13825261646) (lf 12013723795) (lf 12013723795)) (lf 106114751766673) (lf 133604958691475) (lf 3473695)) (node (lf 8043618171440365453450) (lf 1414163272303001642) (lf 68725718605853) (lf 3211609)) (node (lf 1008911880453062800) (lf 1745097) (lf 1630362445917470794) (lf 10469212184)))) (node (node (node (node (lf 1335443) (lf 95667980976156) (lf 1335443) (lf 1335443)) (lf 1482925) (lf 7047094345) (lf 139104396091565)) (node (node (lf 113809185431687) (lf 11677777966) (lf 113809185431687) (lf 113809185431687)) (lf 15906250925) (lf 1712209) (lf 2072701)) (node (node (lf 10671546515) (lf 133055537627226) (lf 10671546515) (lf 10671546515)) (lf 16308986035) (lf 16443482325) (lf 3211569)) (node (lf 1288047087694561294) (lf 68723839311917) (lf 139103053652125) (lf 3391851))) (node (node (node (lf 9740205152083120300038) (lf 102265185058846) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7046766631) (lf 58829979607051) (lf 132506990543024)) (node (node (lf 44533509398541) (lf 133053390143546) (lf 44533509398541) (lf 44533509398541)) (lf 96768768688294) (lf 114912858316945) (lf 3260675)) (node (node (lf 1269787) (lf 16242221170) (lf 1269787) (lf 1269787)) (lf 12685090997) (lf 53332287348809) (lf 3408193)) (node (lf 53328528793625) (lf 9298023808194401697948) (lf 128658163130530) (lf 3342711))) (node (node (node (lf 11476885643) (lf 12483584058) (lf 11476885643) (lf 11476885643)) (lf 58827831877675) (lf 5436448843) (lf 2007157)) (node (node (lf 5570207763) (lf 14630469699) (lf 5570207763) (lf 5570207763)) (lf 62125695639569) (lf 8855446076609772716176) (lf 3211543)) (node (lf 120407194837147) (lf 35737953542169) (lf 121510733439131) (lf 3408207)) (node (lf 123705863954589) (lf 106115221553312) (lf 13208337187768711561254) (lf 9664225296))) (node (node (node (lf 112711552966797) (lf 15704809578) (lf 112711552966797) (lf 112711552966797)) (lf 8633913990596238000266) (lf 15906480269) (lf 16443580601)) (node (node (lf 14161436819) (lf 138552290541646) (lf 14161436819) (lf 14161436819)) (lf 132504104607913) (lf 133605361344659) (lf 3195173)) (node (lf 85835946946058649289785356) (lf 12685107379) (lf 53332555702301) (lf 3473755)) (node (lf 1368227) (lf 125358554317000) (lf 15906726059) (lf 12482723864)))) (node (node (node (node (lf 2617434119) (lf 113260167282716) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 15638012103) (lf 9298226494919463764140)) (node (node (lf 96217938911371) (lf 138550143057966) (lf 96217938911371) (lf 96217938911371)) (lf 8707709976289488486540) (lf 62128917192783) (lf 1711436585662906428)) (node (node (lf 118208171532423) (lf 15033221216) (lf 118208171532423) (lf 118208171532423)) (lf 3825639475) (lf 5973401683) (lf 3309875)) (node (lf 720663361889681550) (lf 106115557187757) (lf 9298154428528259072156) (lf 3244397))) (node (node (node (lf 2885804043) (lf 117658348077086) (lf 2885804043) (lf 2885804043)) (lf 11879653543) (lf 120410416455883) (lf 7852679267)) (node (node (lf 97317584773263) (lf 117660629778496) (lf 97317584773263) (lf 97317584773263)) (lf 1450033) (lf 132506252353743) (lf 3482023)) (node (node (lf 50029859676187) (lf 16107044966) (lf 50029859676187) (lf 50029859676187)) (lf 16443154581) (lf 53332287234073) (lf 3522881)) (node (lf 18143888220177) (lf 35738222010417) (lf 893029) (lf 3375485))) (node (node (node (lf 15944059559947) (lf 13825761358) (lf 15944059559947) (lf 15944059559947)) (lf 90068884478223274941366282) (lf 7315529805) (lf 16980549875)) (node (node (lf 3422773267) (lf 16107044931) (lf 3422773267) (lf 3422773267)) (lf 97318524526737) (lf 50033483997203) (lf 3244315)) (node (lf 120407060603019) (lf 1515701) (lf 990912328639266970) (lf 3211601)) (node (lf 106113677893777) (lf 811075) (lf 13282128667113555558440) (lf 123154966773776))) (node (node (node (lf 43432789811215) (lf 16241680498) (lf 43432789811215) (lf 43432789811215)) (lf 3020251149) (lf 1504246261309063182) (lf 1900728)) (node (node (lf 29138736029715) (lf 15369683030) (lf 29138736029715) (lf 29138736029715)) (lf 8855234388183685070992) (lf 1089990970819895442) (lf 3326245)) (node (lf 121506840682651) (lf 12550758555) (lf 123709890978005) (lf 3318163)) (node (lf 368675) (lf 56630687948871) (lf 62129722712141) (lf 14362001432))))) (node (node (node (node (node (lf 155659) (lf 835608) (lf 155659) (lf 155659)) (lf 10773348927599370633250) (lf 118211393151111) (lf 110016382146554406048989228)) (node (node (lf 43432789794823) (lf 11677491246) (lf 43432789794823) (lf 43432789794823)) (lf 7315365933) (lf 114912858267791) (lf 1990891)) (node (node (lf 116560313360530) (lf 138552827412566) (lf 116560313360530) (lf 116560313360530)) (lf 32439150206995) (lf 5704933397) (lf 3162411)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 121510733389981) (lf 3514795))) (node (node (node (lf 10134610055) (lf 10469818396) (lf 10134610055) (lf 10134610055)) (lf 11745435815) (lf 1044949476249747592) (lf 1657386792527724592)) (node (node (lf 113811198697607) (lf 119859250413626) (lf 113811198697607) (lf 113811198697607)) (lf 1360113478899384334) (lf 62128917192777) (lf 139104664527037)) (node (node (lf 48932092846103) (lf 835685) (lf 48932092846103) (lf 48932092846103)) (lf 3825639445) (lf 12617969311018801217558) (lf 3473723)) (node (lf 1318945) (lf 139101174472885) (lf 1585320401054597152) (lf 3457393))) (node (node (node (lf 9597722763) (lf 10604036126) (lf 9597722763) (lf 9597722763)) (lf 11879653513) (lf 120410416439435) (lf 7718330419)) (node (node (lf 7674566190327676371080) (lf 12885737536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446959) (lf 132505178579089) (lf 3293449)) (node (node (lf 32437673615371) (lf 138554169589866) (lf 32437673615371) (lf 32437673615371)) (lf 12013854871) (lf 1558296054712647754) (lf 3260741)) (node (lf 53330676293661) (lf 1441187618644951072) (lf 2007269) (lf 9663873040))) (node (node (node (lf 112709673787531) (lf 15033172003) (lf 112709673787531) (lf 112709673787531)) (lf 102815948431499) (lf 15906480331) (lf 16980549813)) (node (node (lf 12013707411) (lf 123159127523406) (lf 12013707411) (lf 12013707411)) (lf 106114751783057) (lf 133605092925651) (lf 3359007)) (node (lf 120409073901723) (lf 12953526441) (lf 53332555816989) (lf 3359063)) (node (lf 1008894837821505680) (lf 696397) (lf 1925227) (lf 131951059927056)))) (node (node (node (node (lf 1335431) (lf 16912449560) (lf 1335431) (lf 1335431)) (lf 1417385) (lf 7047028807) (lf 132507057873101)) (node (node (lf 113809185431691) (lf 123156980039726) (lf 113809185431691) (lf 113809185431691)) (lf 15906218155) (lf 114363102478478) (lf 1925307)) (node (node (lf 47830836387863) (lf 14630568026) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 14832804051) (lf 3457327)) (node (lf 1302559) (lf 68723570860061) (lf 123709890863261) (lf 3211625))) (node (node (node (lf 13355901063) (lf 10603487262) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 58829979623499) (lf 132506789224625)) (node (node (lf 7600842263877932630150) (lf 12483084346) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 97318524477583) (lf 101553901283135817486237712) (lf 3187075)) (node (node (lf 84628054252200188107210772) (lf 16107044965) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416622771) (lf 14430027926) (lf 3326269)) (node (lf 53328528793629) (lf 139100905906333) (lf 123709823778976) (lf 3309941))) (node (node (node (lf 10403045515) (lf 138549069316126) (lf 10403045515) (lf 10403045515)) (lf 15637749897) (lf 1053962173263995018) (lf 134706483585203)) (node (node (lf 1204243) (lf 138551351017536) (lf 1204243) (lf 1204243)) (lf 62125695672337) (lf 132506252353681) (lf 3522833)) (node (lf 87421711769747) (lf 12349390998) (lf 1558295504352788506) (lf 3162443)) (node (lf 53330676293649) (lf 106115490054320) (lf 6913024071) (lf 95667175669776))) (node (node (node (lf 95118293082253) (lf 835619) (lf 95118293082253) (lf 95118293082253)) (lf 129204361715851) (lf 14027432077) (lf 942167)) (node (node (lf 14161207443) (lf 128656685744206) (lf 14161207443) (lf 14161207443)) (lf 132504104607917) (lf 133605361377491) (lf 3490079)) (node (lf 8043618172539877081226) (lf 1414163272303001626) (lf 68725987057749) (lf 3277145)) (node (lf 319523) (lf 1876169) (lf 1630362445917470762) (lf 10603446296)))) (node (node (node (node (lf 89070240874630) (lf 102265050841116) (lf 89070240874630) (lf 89070240874630)) (lf 1876141) (lf 5436416009) (lf 132507057627309)) (node (node (lf 96217938927759) (lf 128654538260526) (lf 96217938927759) (lf 96217938927759)) (lf 12684992653) (lf 53331750412365) (lf 68726792364093)) (node (node (lf 118208171532435) (lf 138553095848026) (lf 118208171532435) (lf 118208171532435)) (lf 16308920467) (lf 14832803989) (lf 3162419)) (node (lf 88521357615255) (lf 68723839311901) (lf 9298167940976811344076) (lf 3457387))) (node (node (node (lf 109962438189190) (lf 105563719991326) (lf 109962438189190) (lf 109962438189190)) (lf 3825606697) (lf 99739700883462732043010058) (lf 132506722107568)) (node (node (lf 82209907429036952849072140) (lf 138550948364346) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96768768688270) (lf 123709085573321) (lf 3293443)) (node (node (lf 17044376608787) (lf 16912449637) (lf 17044376608787) (lf 17044376608787)) (lf 16443187381) (lf 53332287348761) (lf 3440961)) (node (lf 35736342749201) (lf 9298023808194401632412) (lf 133056209641634) (lf 3449251))) (node (node (node (lf 13624369291) (lf 12885426211) (lf 13624369291) (lf 13624369291)) (lf 58827831894059) (lf 6241755211) (lf 68727329415253)) (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 1728595) (lf 3277079)) (node (lf 102814874558611) (lf 35737953443865) (lf 14832853195) (lf 3457359)) (node (lf 106113677910161) (lf 581699) (lf 1908841) (lf 113259361976336))) (node (node (node (lf 918828891648401546) (lf 16107044899) (lf 918828891648401546) (lf 918828891648401546)) (lf 1417261) (lf 8707854109071898132620) (lf 1999080)) (node (node (lf 7748434236364146507923) (lf 119861129461846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030800529) (lf 1089990970954121427) (lf 3227941)) (node (lf 85837127663781805736280084) (lf 12685107371) (lf 68725987057693) (lf 3490139)) (node (lf 1400995) (lf 1630279) (lf 1062978719843958954) (lf 12885426200)))) (node (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (lf 56628003282983) (lf 13490512009) (lf 9298240007367613317292)) (node (node (lf 113810124955787) (lf 105565599039546) (lf 113810124955787) (lf 113810124955787)) (lf 1433647) (lf 53331750412305) (lf 1711436585126035516)) (node (node (lf 14429708439) (lf 128657893703776) (lf 14429708439) (lf 14429708439)) (lf 4094074931) (lf 5973401671) (lf 3326259)) (node (lf 87971601793174) (lf 139101174472891) (lf 53332555800657) (lf 3309933))) (node (node (node (lf 5033287691) (lf 119857371365406) (lf 5033287691) (lf 5033287691)) (lf 12416524455) (lf 129206509478091) (lf 7852679251)) (node (node (lf 114909770817679) (lf 119859653066816) (lf 114909770817679) (lf 114909770817679)) (lf 35737416622125) (lf 123709085573265) (lf 3514795)) (node (node (lf 50029725442067) (lf 16241279078) (lf 50029725442067) (lf 50029725442067)) (lf 9002857885867424759956) (lf 12691760790363645214744) (lf 3547567)) (node (lf 35736342732825) (lf 35738221944865) (lf 958565) (lf 3391869))) (node (node (node (lf 42333143965709) (lf 14362001443) (lf 42333143965709) (lf 42333143965709)) (lf 90068884532266470469812234) (lf 5436448781) (lf 16443662549)) (node (node (lf 5570453523) (lf 16241279043) (lf 5570453523) (lf 5570453523)) (lf 132503030849709) (lf 50033618214931) (lf 3277083)) (node (lf 102815008776339) (lf 12953526441) (lf 1810525) (lf 3162451)) (node (lf 123705863938193) (lf 598083) (lf 16175145161) (lf 9664503824))) (node (node (node (lf 43433863553039) (lf 16912449571) (lf 43433863553039) (lf 43433863553039)) (lf 7315234859) (lf 1504246261309030414) (lf 2072819)) (node (node (lf 46730922074131) (lf 14362132566) (lf 46730922074131) (lf 46730922074131)) (lf 8855301943827497320592) (lf 1089990970954113170) (lf 3162407)) (node (lf 121506840682637) (lf 846779546229620890) (lf 123709890977997) (lf 3375457)) (node (lf 434211) (lf 56630151012359) (lf 62129722712109) (lf 14630469656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22124a7c4ef0a55 0x1f4a4a8c2c905ae 0x25464a887cf058e 0x123a4a9c49d08f5) (w 0x1e2a4aac4930836 0x1f14373478b8f8a 0x1cca4acc73312af 0x25641e2495b8f8a)) (q (w 0x257e0a5819092bb 0x123a4b0c0510155 0x1cf24b1c09b096a 0x25961e3873d8d82) (w 0x1bbc1e386bf0e75 0x25a60a588a892cf 0x169a4b5c7c50e15 0x52c457496d8376))) (q (q (w 0x255c3bf496f921e 0x1c8e3e2872292e3 0x25ce49e84ad0fc5 0x25d642584ad0f95) (w 0x1c2a4bbc23f0695 0xd4c1a5470b92b6 0x25ee013849092f3 0xfd24bec7c50f45)) (q (w 0xfd24bfc4b50976 0x1b0437849818882 0x1d143d9879c8de3 0xaea304c3e90c12) (w 0x25ac3d1426d84da 0x261616383c69307 0x261e38787a90dd9 0x22ba4c4c1090695)))) (q (q (q (w 0x52c0c9498b8ce2 0xa924c7c1bb131b 0x6dc3ee499184ae 0x7640d149938376) (w 0x1bcc3dc8716932b 0x69238bc2070616 0xe241e04997823e 0x266e01180369333)) (q (w 0xfd24cec41b0a5d 0x267e20d84090966 0x1cca4d0c9870325 0xf0c1b689a38e46) (w 0xa9a4d2c1bb0712 0x1bb44d3c6bd0e1e 0x25640ca49a9832a 0x1f043c049ab878a))) (q (q (w 0x12f42d849ad8f7e 0x26c605481a0935f 0x5a4d9c861002d 0x26d6440889d013a) (w 0x1e12361c6c30f79 0x26e639d89b78f0e 0x26f61e289bb8b4a 0xf523abc7a90ead)) (q (w 0x13242d849bf85ea 0x1d663c387589383 0xa9c23f89c38e22 0x271e4b885a4938b) (w 0x27263df87c10e69 0x1dfc4e5c7c50ee1 0x273e35f8728939b 0x1ba44e8c7c10e49))))) (q (q (q (q (w 0x273e4e7877693a7 0x1ef2432c865002d 0x220400b49d59396 0x216642c801693af) (w 0x5a434c869002d 0x1e8437c485590aa 0x41608282070da6 0xf441ea82910771)) (q (w 0xfa435d874a8da7 0x16241fa49d98dfa 0x26e41e249db8b1a 0x1c3e35e870e93bb) (w 0x5a24d3c9a70e71 0xfd20b4c16b0022 0x21b400b416b8962 0xc141b7486d87ea))) (q (q (w 0x1da63db876893bf 0x1b9a3b3c7c50ecd 0x1b043d646e792fa 0x1b0438949e18c52) (w 0x279613182b693c7 0x1efa4f3c7670efd 0x1afc37747bf8f82 0x1bbe121821a8d7f)) (q (w 0x58c4f4c09f0341 0x27b605482b693d7 0x218647e88610435 0x86a4f7c74107d1) (w 0x1bf2440c9391102 0x1d2c35dc2070d76 0x68237ec3e9064e 0x197433d49f1813a)))) (q (q (q (w 0x171c33086ee93e7 0x1bbe0fa867b0cfa 0x21624fac4f10a59 0x7e41a849f7813e) (w 0x57c43249f983ea 0x6924fdc16702c6 0x27fe0b189fd813a 0x6924fbc9f71175)) (q (w 0xba41e74a018152 0x1b0e36187529407 0x67a502c9a70789 0x1f143a94a0782c2) (w 0x11fc505c77f1413 0x283e3e08772941b 0x276c1fa84c30b55 0x19ec33e86650bbe))) (q (q (w 0x284e32e86769423 0x11fc50ac7570dd9 0x286617783d2942f 0x124424580530155) (w 0x15fc0b4805a9437 0x102c248416988ca 0x20b250fc0a1143b 0x209a510c389070e)) (q (w 0x22d2511c8af070e 0x2272512c82b070e 0x652513c815072e 0x214400b4a2992ce) (w 0x27e64fc80169457 0xada42ec85d002d 0x28be0508a2d84d6 0x28c62ca83af0315)))))) (q (q (q (q (q (w 0xfd44cf86170c61 0x28d6274852c9467 0xc6251bc1f50459 0xae251cc3330c9a) (w 0x241251dc22705c2 0x209a51ec6710cda 0x28fe45788470276 0x29062e185c70cf1)) (q (w 0x18a4521c6bd0f4d 0x24942b68908948b 0x11b430f4a479046 0xfc426a461f8b8a) (w 0x1f143c94a4987da 0xe3c12b83708f8b 0x293616283c69497 0x113a527c9a7078d))) (q (q (w 0x25f43c94a5188c6 0xf0a3c9c5ef0c4a 0x45c00b4a539392 0x171430e4a55823a) (w 0x29660e687fc94af 0x1bcc52dc7b90d59 0x96452ec2070012 0xaf431a4a5f84a6)) (q (w 0x298e12b82a894c3 0x2996152870b0789 0x1ab635786ad0011 0x1e92357c41b0815) (w 0xbc2484a678f7e 0x124c357848e94d3 0x29ae4d183c48d5f 0x1c32536c28904e9)))) (q (q (q (w 0xdc2392c7250f82 0xee41e749a39346 0x83c1088a6f85ea 0x29ce25c83f494e3) (w 0x1a7a360c6c10e55 0x17042db472b8bf2 0x1c8c3de45b783f6 0x29de05281a294eb)) (q (w 0x1d4a53cc4450925 0x1af439c475392fa 0x1ea43cb46bd8f4e 0xa2c14882b68f2f) (w 0x25f611e82b68f4f 0x1e5253dc2570be1 0x1b041b647958f82 0x260e4c182a494fb))) (q (q (w 0x1d7e3a087b90ebd 0x1d043a7c7b90e9d 0x16aa21bc3e9086e 0xb143f34a7f897a) (w 0xa7c1638a819132 0x2a064a88a809507 0x19da542c5fb0d3d 0x100c2974a878bae)) (q (w 0x16ac241852e9513 0x2a2429683f50a1e 0x2a362fd86269517 0xfd24bbc977146d) (w 0x15fc1fa4a8f8806 0x2a4e2be85aa9523 0x123a54ac38f1031 0x100c2454a978152))))) (q (q (q (q (w 0x22ec05289f69533 0x2a6e10a830293ef 0x18d254ec4070a61 0x95c44f4a9f897a) (w 0x2a8e28783f49543 0x19dc33e83370cd5 0x2a462be8a90866f 0xbfe180820f05fd)) (q (w 0x792180c58703d9 0x195433b4aa5811e 0x175c33e4aa78bae 0x19ec12685e49553) (w 0x92433e4aab8cee 0x5ae25b816a955b 0x122a557c0a90925 0x27843894ab1897a))) (q (q (w 0x25de4bb83508e27 0x278608a819f01e2 0xf4a3f8c7f1002d 0x1d02559c3d5066a) (w 0x1d061f4800914b6 0xfd2104c209002d 0x171c19b4a5b8992 0x22c0d04ab58cee)) (q (w 0x2ae618a8350956f 0x2aee2d8846b0b59 0x207a4ecc9d9040d 0x68255ec8f70282) (w 0x16d255fc08b03b2 0x27742d145b58b82 0x16641f8859a93bb 0x166e25685a68b33)))) (q (q (q (w 0x14b2560c7870f55 0x93433d4ac389de 0xb9c15b4ac58cee 0x4640908016958f) (w 0x2b2e4b885a29593 0x1ba2566c10f0321 0x274c0c94acf8f82 0x10ac219874095a3)) (q (w 0x2b4e4e983708867 0xf0a56ac13b159a 0x11c430e4ad7872e 0x2b6617a86328c3b) (w 0xda56dc5fb0bd9 0x92c20fc025083e 0x1dce56787728497 0x2b3e0a5854b12be))) (q (q (w 0x152a52dc4c314b5 0x187256ec431027a 0x2b7e31b8631052a 0x64c570c9710b4d) (w 0x2b9609d819095c7 0x2b9e3e381ab0fd9 0xaea574c5650a95 0x13c247497d92fa)) (q (w 0x27342d14aeb80ae 0x25441e34aed8a92 0x1e16560878495df 0x2b062ec84a70c45) (w 0x1fca578c1550341 0x282c23d4af3836a 0x2b840c84af58b4e 0x2bde24e862295c3))))))) (q (q (q (q (q (q (w 0x70441981511029 0x8f451b4af9836a 0x2bf6338888a95f7 0xfa2579caf31065) (w 0x27c0d2474b8e96 0x2c064e4869e95ff 0x2c0e1c481cd0786 0x19da582c4950b49)) (q (w 0x19c444a4b078c56 0x2c2e29b87f29613 0x2b5a586c9710321 0x14b2587c7890e7a) (w 0x122a588c52b005e 0x222a589c48f0056 0x2c3c2d14b0b9616 0x2c561c7836e961f))) (q (q (w 0x2c4a584cb091115 0xbd41e74b17897a 0x2c44204852a9633 0x122c589840a9637) (w 0xc4017834e963b 0x2c861b1867c963f 0x28da591c49d0c4d 0x2c961a4834b005a)) (q (w 0x2bf2593c9cd0b49 0x11b42d54b2989ce 0xd7c1a44b2b88e2 0x2cbe077834a965b) (w 0x1a623a2c74507d1 0x1242598c62314ce 0x10a458e4b338052 0x1dfc2d24b35892a)))) (q (q (q (w 0x214452a8af2966f 0x2bce0a5837294ab 0x86c1b186ef0691 0x5ac21f8b1c9673) (w 0x90c2f24b3b87ea 0x2cfe32a869c967b 0x152a5a0c1df0f9d 0x2d042d94b438296)) (q (w 0xfa22d9c4950942 0x282c2d247498e92 0x127c0dc807d08fa 0x1d7e3af83e89683) (w 0x1dda506ca0d0b4d 0x256c3b847778f0e 0x256e53a869c8ee3 0xd2c1a8823f0459))) (q (q (w 0x119423185aa845b 0xd44018822c968b 0x1f40c9422d8a5e 0x2d261fb847e968f) (w 0x8b456482691671 0x8b644988510cc2 0x9a603e8a170325 0x266a428c3610cf5)) (q (w 0x7ec2da499b8482 0xc660fc83188b6b 0x9c2335c5c70cd5 0x7dc13a427183ee) (w 0x9ce0fb827284eb 0x179230dc5c50c35 0x171430c45e58b86 0x285e0fc8a388c33))))) (q (q (q (q (w 0x29b251cc3bb1501 0x7c412e4a6d83ee 0x10061eb840084bb 0x10e221dc3d90875) (w 0x7c412f443987b2 0x17762dd85dc84bf 0xc2a32dc5bf0cb5 0x7bc111430b83e6)) (q (w 0x182e2de860a8447 0x138a303c5bd0c0d 0x7c412d44e387b6 0x8960f7822484b7) (w 0x1c5a518c0751461 0x163c0b4471783e6 0x297e0f88a5e82d3 0x2842219c3d90865))) (q (q (w 0x85c5194a119482 0x2a060d8895e9467 0x2235bc6b70011 0x1ac400446b98d72) (w 0x1ace35980088d63 0x382004c6b50011 0x1bcc10340e18da2 0x1b4637a82068d6b)) (q (w 0x81a379c6f7040d 0x1bec10346f58df2 0x1bde3a183e8840f 0x19ca1f4c74707d1) (w 0x1f0437046738f6a 0x1b663db86d88dc3 0x1b32070c7b701c1 0x1e1c37146cd8f52)))) (q (q (q (w 0x1b3e39f86ce8dc7 0x1b9236dc73f0db5 0x1ee43a646e58e7e 0x1bee3dc86fe8df3) (w 0x1c6237fc7b90e0d 0x1eec35847078f76 0x1b463dd86d08d63 0x1aca37bc7bb0ded)) (q (w 0x1ecc37946b38f66 0x1c663d987448de7 0x1bd2004c7a10011 0x1e841f446f58f42) (w 0x1b1e3be86c687d3 0x1d8a364c77d0d91 0x1df435b473f8efa 0x1d0e3be87488d6f))) (q (q (w 0x1c12365c7310d95 0x1cc438f47058e62 0x1cbe398872e8e3f 0x5a35cc7310d71) (w 0x83400b41f583ea 0x7ee0fd8016841b 0x5a0fbc1f7002d 0x82c00b41f983f2)) (q (w 0x1cc642d80168417 0x5a3a2c86b002d 0x21c400b47479062 0x1d3643e80168e93) (w 0x5a3b1c879002d 0x21d400b477d9026 0x5e3e680168f0f 0x86a007c00f0435)))))) (q (q (q (q (q (w 0x5410d40138026 0x5a62398168802b 0x2b5210dc00b143d 0x283c3aa47a18352) (w 0x1ece0a08b148f53 0x1ed629683430cf5 0x1a1c2da86531612 0x2ca444983f50cbe)) (q (w 0x1ede44983f5112a 0x28da3dcca750d35 0xa41a847bb8046 0x4c00781f88f83) (w 0x204e1c383c28f9b 0x163c2a481411029 0x29ac44248318abe 0xaf41e687b3071e))) (q (q (w 0x11c42c78635102a 0x19ec0d384c30b56 0x220c4498abb1556 0x19fc3458305113a) (w 0x22343db85b50ca6 0x17a434f485b8d0e 0x272c3df83710a9a 0xf1439987350e46)) (q (w 0xf341c78141110a 0x1a2c31a8883057a 0x163c4ed8815113a 0x130c2d5855f08e2) (w 0x2aec555867b034e 0x1a1c44b87b71126 0x1536446885b09ae 0xf3442dc4710c69)))) (q (q (q (w 0x12c458d8afc879b 0x1cfc38e486b8b56 0x19c4283830b09c6 0xc8406989cb1062) (w 0x1b9436081770f66 0xe3c34e87c30f7a 0x157c2c788150282 0x2aec43581a7111a)) (q (w 0x19543db88950c76 0x220c2a6865d113a 0x3bc4bb45078d16 0x1af4313473f801a) (w 0x192c28347b7878a 0x1dcc0c945078a9a 0x20c610e834e8a9b 0x2c72283c6890a0d))) (q (q (w 0x28540c9486b887a 0x113a43ac48110e3 0x21e6248848b00a6 0x18c431b829514ad) (w 0x287e3b9854e90fb 0x152a535c3950d75 0x15b40a0869f13aa 0xea41e94ac9871e)) (q (w 0xe2435e83c495ab 0x2ca65218626962b 0x41a2d9c5b31029 0x6140c480e30672) (w 0x8dc38b4b39833e 0x2b4656883709697 0x2d3627186b90ec9 0x4c00a800f1455))))) (q (q (q (q (w 0x21c6438847c969f 0x340b64b5180fa 0x1f4250887096a7 0xd2a5abc1b116ab) (w 0x25e25acc317022a 0xd5c38b4979860a 0x2d7611e834896b7 0xaf45afc38107a5)) (q (w 0x2d8e3df869c96c3 0xf0a219c4e10865 0x27542a44b658e7a 0x1a64361847a96cf) (w 0x1ba2361c5fb0862 0x1dcc2a44b6996c6 0x2db62fc863496d7 0x226c5b7c66d1129))) (q (q (w 0x1a725b9c50716e3 0x2d9e1c7814116ce 0xf225bac7570901 0x28721e4c7c30e7a) (w 0x113c50ec0530016 0xf0a5bccb1d16ef 0x11ea5bdc19112b2 0x20ca5bec6230ea6)) (q (w 0x4242974b7f8322 0x2e0e01481f49703 0x1e7a4c4c3051311 0x68a5c2c6070e86) (w 0x15b45b34b878122 0x180c30089d896cf 0x2e263df869a8c07 0x1eca5c5c5fb0c45)))) (q (q (q (w 0x15b4324863f12b6 0x2e3626b852c92b7 0xd845c7c6550cf5 0xf1c35e86289723) (w 0x2e56320869a9727 0x2e5e09e856d0a91 0x13f439fc0f50e7d 0x62407281069733)) (q (w 0xac29840e5831a 0x17b413f860a831b 0x2d3e4498b4e8c17 0xfd23afc75f09c5) (w 0xf0a2c9c5930b2a 0x17ec34c4595839a 0xfdc26b852a9737 0x3bc27e4b9d8a8e))) (q (q (w 0x15225cfc52f0a56 0x10843194ba189ae 0x115c23d4ba38c6a 0x1dec2bd4ba588b6) (w 0xbe41ea457b8e32 0xfc21d477b83ba 0x14ba01fc47f08f6 0x115c2f6443b87ee)) (q (w 0x1aec3c84ba788c2 0xe245b287888f23 0x2ea64e3819096cb 0x2dca5d5c0f10695) (w 0x2e7a5d6c5ab0992 0x6425d7c3ed0836 0x1aec3d84b6b96d6 0x2ece1a983c29763)))))))) (q (q (q (q (q (q (q (w 0x16162c3858507e9 0x161e379870904b9 0x1f3a379c41d066d 0x29543f9808b0396) (w 0x222c419819f0342 0x1d3c4f74bb5834e 0xd841e7403f807e 0x2ee64d6869e976f)) (q (w 0x2eee2bb838f0b4a 0xd441a7832f0631 0x14bc03c8b48977b 0x177c1fa4b49834a) (w 0x15bc29985a0977f 0x168628a83368a67 0x2f061f685df066d 0x2d3a5e1c66b0cf5))) (q (q (w 0x4940ca4bc5848a 0xe241e14bc78172 0x2f2e1c483c49793 0x2f361f68421066d) (w 0x96e35a86ff04b5 0x2f3e4a8807d1451 0x2f4629583f712a5 0xd422a2c4d70a8a)) (q (w 0x2a9c3114bd38626 0x1efc3c18a430d32 0xd7433d4aa78f02 0x19aa5ebc66917ab) (w 0x199433b4bd98676 0xbee14482fa97b7 0x15225eec3ed16e5 0x2c543144bdf939e)))) (q (q (q (w 0x1794108866a962b 0x2bbe577888497c3 0x16ce2af856d0b65 0x10ca4b2c9650eb5) (w 0x47c5bf443389b6 0xe244ee44db8212 0x2f8e3438b7096ff 0x1f3a5f2c66117a9)) (q (w 0x125424f863505e2 0x294e529869c97cf 0x2dc25f4c2f10c71 0x15142a54beb8cfe) (w 0x1e8c50489cb0a8e 0x10c424e85fb0c46 0x7342d245458aca 0x1e043f9888517ce))) (q (q (w 0xfd450783610c2e 0x192c27385470cf6 0x11e44498b1b09ae 0x17842ef8be5169e) (w 0x10c45b885451132 0x15162eb8565112e 0x220a5f3c7850b49 0x73452983890d16)) (q (w 0xd4c1b087f3110a 0x2dc433b867d0caa 0x2c2444e85450aca 0x2f8c4478b710cfe) (w 0x2fb63448b708a8b 0x15162a28bef911a 0x2c6a5f8c9b70f31 0x41c0c54bf3883a))))) (q (q (q (q (w 0x2e2e24e8b8a97eb 0x18c431b86111789 0x20cc5e787ce978b 0x47c44281a703be) (w 0xd842d8859d0212 0x19c444585ab0a5e 0xfac2a0835317ba 0x19ec44a8421083a)) (q (w 0x2f3e5b885450a0e 0x2fde446894f15f9 0x141c44a841d179e 0x16725e7cb710a8a) (w 0x2fe62d585b103be 0x5fc17f822d0539 0x167432781e10302 0x16ac2958bf90b62))) (q (q (w 0x2d3c20e862107d6 0x15042f18bcf0cc2 0x15145ee85070842 0x17ec44b8afd16e2) (w 0x175c44e8b310bf2 0x5fe5e78655112a 0x5fc2508bf90f9d 0x10841f58bdd0a82)) (q (w 0x2fdc5b885450a0e 0x15142838895083a 0xe741e7417f96e2 0x2cc42e588948303) (w 0x1a1c44b85fb0d86 0x5fc33b8655113a 0x294a116c88d16e2 0x8b217fc885144e)))) (q (q (q (w 0x78c17f422d97da 0x1f3c2d881a703be 0x227411684950942 0x19f41a986770caa) (w 0x2bba0bfc54502fe 0x21f2116c1a703c2 0x19dc33e8661178a 0x5fc44c8a5b0bbe)) (q (w 0x141c1f58bdd1126 0x16aa0bfc54516e2 0x15145b885070842 0x16b4265822c85ff) (w 0x2544594422d8b56 0x8b426581e10e72 0x225c2fd85ab0b5a 0xbfc33e835317c6))) (q (q (w 0x15b440a855f0b66 0x22345b885450a0e 0x2264344817f113a 0x2dc40bf855f175a) (w 0x5fe5b8867f0a8a 0x8b604c81d10341 0x52c0a08833102a 0x29540d142ff826a)) (q (w 0x2ed43e78af90132 0x69c0da81cb1066 0x19ea2a2c7f30a36 0x1b4438a45b38cd2) (w 0x25ec29742d985b2 0x199455546c3880e 0x14441fa471587da 0x2540478a2a92f7)))))) (q (q (q (q (q (w 0x27bc3a78438944f 0x29562f08a368e9f 0x1aea577c66507e9 0x1e143134af985a2) (w 0xfb42018b9e95fb 0x2cc6028848e9653 0x2d3e16682d30d75 0xf425d6c31d0e2d)) (q (w 0x221440a836103ba 0x1a2c4418389071e 0xd841e848158702 0x1d0c3d7865a910b) (w 0x2ed6378895e8f5f 0x12b434f88150f9d 0x17ec3c08aa70f7e 0x15225e2c687112e))) (q (q (w 0x1bc44e584db171a 0xbfc34f87c30f7a 0x169425687cf102a 0x2224338888b0a8a) (w 0x2234345888302fe 0x1a1c44b85fb0d12 0x225444e8899178a 0x136e5d8865a85ff)) (q (w 0xcb619685090f5d 0x123a2a2c41d0915 0x46429648158892 0x1a6244cc4f3112b) (w 0x223a196c69f065a 0x2dc433f8b7105fe 0x29ce2598a7285ff 0x14b433d83430ca5)))) (q (q (q (w 0x21f25d8c4e70cbe 0x2f161fa84b90bbe 0x20cc0dc8acb1319 0x1e4047809f0f9e) (w 0x1104344848f111a 0x2f1425986c31456 0x220c34385b51762 0x223c44988990d16)) (q (w 0x5fc4448b7105fe 0x2a6625c8a98979f 0x2c225f1c4f30a59 0x17a41b94bcf979e) (w 0x104c3af832d01be 0x15242a585a50a06 0x274450787bf0efe 0x52c4c686e912ae))) (q (q (w 0x27c3e788330372 0x123c4468079011e 0x2f1422084530d12 0x1a2c5d88a2b1106) (w 0x221c44888931132 0x225c2da851b0c76 0x2224361889d0d0e 0x2ec45e247cf82fe)) (q (w 0x1a1c2da87cf0966 0x2c2c0bf88891126 0xbfc5b8888f179e 0x21f217fcb710cfe) (w 0x1a243438879083a 0x2a8a3e7c4b907d6 0x12242ae483388ca 0x15945f744898a62))))) (q (q (q (q (w 0x2fac44782ff113a 0x14c63c2862885ff 0x16c2202c4050921 0x22245ee888382d6) (w 0x77c446c89302fe 0x13cc295488f85fe 0x5ac2d548918806 0x227608a819e912f)) (q (w 0x222a446c88d05fd 0x28ae31d866f1652 0x2c2420186c31435 0x5ac5b9888d03aa) (w 0x5fc44482ff17ba 0xdc2446c88f1126 0x16742d5488f939e 0x5fc4448bdd02d6))) (q (q (w 0x141c1f5888d1126 0x1a2417f8b6f1136 0x276a283cb6f1136 0x5ac44d85ab1456) (w 0x224c0bf888917ba 0x141c33f82ff0a0e 0x28ae2c085aa911b 0x2f740b58507111a)) (q (w 0x224c0bf888905fe 0x12b457e859a82ff 0x141e29885a685ff 0x1da444c0990345) (w 0x5042a4446988d2 0x224e2eb8628911b 0x2a8e01680ef03e9 0x2dfa57ec4070a5d)))) (q (q (q (w 0x3540824b098aca 0xa0c094850b064e 0x5e40bb8549046e 0x1b944e583c3078a) (w 0xe1c3c4877f0e7a 0x117c28586fc81ab 0x5e40bb82370506 0x4a62bb8b0e820b)) (q (w 0x2f2a141ca0908fd 0x1a7a193c5651376 0x94415b445f871e 0x2f2a37ec3710a17) (w 0x1af45464b0b9602 0x50c0a386b8961f 0x2dc61c883c296df 0xe441e183290d39))) (q (q (w 0xafc16086b496e7 0xe244d18bca96ff 0x2f3e086853e9763 0x2f760a281490d6d) (w 0x2fae2c7858b07e9 0xd541e14bed8b56 0xb041034bef8706 0x93c33e4bf7857e)) (q (w 0x2be220fc41f0496 0x2bb257cc74b0596 0xbac15b4bf98ace 0x73c162832697f7) (w 0x2ffe16f82b697fb 0x1c5a600c0a10925 0x29b415d4c0381be 0x17d431a4a6d8572))))))) (q (q (q (q (q (q (w 0x301e0ea81a0980b 0x30262d189cd0a8d 0x2b52605c4bf0b5d 0xac2974ad585da) (w 0x75c1ea4c0d8346 0x30461488634981f 0x6140c3829700ed 0x30560a08a4a9827)) (q (w 0xf1260bc13d0325 0x29d45424c198702 0x1242525c38f1496 0x19da203c407012a) (w 0x2f8455545a18b42 0x2a8c2974a75866e 0x1c4c1534be18a56 0x2a3412b89828e27))) (q (q (w 0x306e23184d09307 0x7e260ec9a30789 0x29442484c1f81da 0x29b2557caaf14a3) (w 0x281a610c2bb00aa 0x9ec52e4a07822e 0xb5c5878bca9847 0x1136226855c984b)) (q (w 0x309e0fb81f50575 0xdc2614c11d15f9 0x70c1e247258e4a 0x13043ee4c2b870e) (w 0x30b616382c51242 0x1fc2617c117033d 0x682618c7fd022e 0xc641a54c3382ca)))) (q (q (q (w 0x2ef451b8211047e 0x88410f8a5c847f 0x292e2bb8a4a94bb 0xa8a61ac46b09a9) (w 0x1104247470b8e16 0x30e620e852e986f 0x2ef2354c6a917b1 0x14b261dc23f0052)) (q (w 0xb145e54c3d81ea 0x46c08a89b2987f 0xd2408d8c1e9883 0x10742484c43869e) (w 0x5aa43ec4b910fa 0x113a622c5b10b16 0x10742054c4788ca 0x312e14e80129893))) (q (q (w 0x19ea626c5fb0d35 0x5440d04c4f8a2a 0x4fc07d817698a3 0x4fe2ef863081f7) (w 0x22f4629c671118d 0x1fc04487ca98ab 0x20ec03d87d698af 0xff423f4c5798ae)) (q (w 0x316e250862898b3 0x230441b81b90fa5 0x317e2bb85a298bb 0x11f2630c6711279) (w 0x19c447c4c63893a 0x3186630890298cb 0x319e45d8089106d 0x31a63f482e71199))))) (q (q (q (q (w 0x24d4009800f0e99 0xb8416d800e98d7 0xb8416d8c6a98db 0xb8416d87cc98df) (w 0x4c007885498e3 0x28c0d14c73915a 0x31de3d4847c98eb 0x3c0fb81f50569)) (q (w 0x13c5c14c798026 0x31ca5c1c2b7056a 0x5463c4c73802a 0x155428784fc98f3) (w 0x3c00987468aab 0x1d4c23e4c7b908a 0x31f62188753951a 0x31ee422801518f5))) (q (q (w 0x70c2b683c91509 0x5442c43c9872e 0x31fe462800f0026 0x295a640c0a310b1) (w 0x320e319863708da 0x321604e80a30419 0x2162640c09d1901 0x13e2643c15f02c6)) (q (w 0x9945364c898a1e 0x12b44784c8b8576 0x159c4164c8d893e 0x2f9c3144c8f8aca) (w 0x324652d863697cf 0xd42649c55d0d25 0x159c40b4c95865e 0x282423e4c979152)))) (q (q (q (w 0x326e218847a9933 0x30ba64ec43108f9 0x57c6174c9f829e 0x25c04e8016985f) (w 0xc42974ca18146 0x47405181a49947 0xfdc5ba8774994b 0x47c4fc4b758a8e)) (q (w 0x32a61158350994f 0x27e2655c4e907e9 0x32b608f808b0122 0x692657c18b03d9) (w 0x32ce2978cb18056 0x32c265ac0af0349 0x15dc48b4cb1823a 0x1672647cc8f1042))) (q (q (w 0x1e3265bc5ad1576 0x32ee1128cb98df6 0x16721bec37d0575 0x291a65ec3eb07da) (w 0x32f42d64a47991e 0x32fe1b383d4991f 0x1fba660c5fb1091 0x132c1fa4cc38392)) (q (w 0xb415c44c5898a 0xb7c63d4cc5804e 0x1a1c2db4cc785ca 0x2cf433e4cc98bee) (w 0x332e33d866b07da 0x1d1a666c3f109a1 0x1692667c08f012a 0x14413a4cd1893a)))))) (q (q (q (q (q (w 0xbdc63d4cd38572 0xe7c1e74cd585e2 0x3366336884699af 0x2c825efc14117bd) (w 0x7343f74cdb8bc2 0x337e52d85aa99bb 0x2f52670ccd91099 0x13040f34bd58cce)) (q (w 0x3396218883e99c7 0xfd2673c4310a95 0x12f46714ce9899a 0x342044ce38c6a) (w 0xc2a675c4fd173e 0x1c0c38e82250406 0xdc400d80dd0d6e 0x1c8c15182a506da))) (q (q (w 0x95c1e0873312d6 0xa9401d83708407 0x1ccc01dc96b0e46 0x80e12b83c10406) (w 0x17ba01dc2570075 0x159441f471d84ae 0x33be02b816e99db 0x123a678c445091d)) (q (w 0xeda679c4bf0136 0x6021dac3b5042a 0x119443c43b786c2 0x1aaa43ccb1d0816) (w 0xd2267ac593075e 0xc45f04cf786c2 0x19f267dc00b19f3 0x3d418c4cfd86c2)))) (q (q (q (w 0x3406199864f19ff 0x10842f2862f056d 0xfb41f884d29a07 0x341e21889469a0b) (w 0xd2a684c3330691 0x4643a34d0b9a02 0x2fce5f9852a9a1b 0x343e48f85371011)) (q (w 0x344640685371245 0x344e16d83ab079d 0xc6268ac0510569 0x345e1a7834901da) (w 0x31ea68acd150571 0xd2268cc2f505de 0x27e268dcd1706ea 0x47c4cb816302be))) (q (q (w 0x312468184909a3b 0x21f61f5887c9893 0x347e1f5844f12a9 0x19f2690c5e11905) (w 0xd2a691c52b083a 0x28b2692c1150626 0x170c33b4d27813a 0x141124d298b8e)) (q (w 0x1e343c786fb0dee 0x162dd82350bba 0x264c3e581cf1081 0x34ae33483f49327) (w 0x3e41828655067d 0x1efc0bb836f0d3a 0x3e61c786e113a2 0x26f2696c49d0b4d))))) (q (q (q (q (w 0x1aa24dec387038e 0x3cc2aa46a98a2a 0x11a602684688aab 0x2cf230ec5c50c39) (w 0x26c5134b3d8b86 0x310608f8c40944f 0x333a4c9c99318b9 0x543e64c5d8132)) (q (w 0x333e25c813e8f9b 0x32a2697c26517fd 0xfbc5e04ca98242 0x1d7e1ed875e9783) (w 0x1eba38ac3f30e29 0xf643a747af8b7e 0x33d610b8cf48e9f 0x21aa690c20f1a41))) (q (q (w 0x16f4301486b87d6 0x29760f78a5c8c07 0x2aba4adc38f12b5 0xb5c1e44aaf8152) (w 0x31264be8c488793 0x186a06ac14101a9 0x22b4639461b851e 0x636013818c98e7)) (q (w 0x3242698c22b1779 0x262c4524d3385d6 0x34de1cb8a529a6b 0x276269cc02d0345) (w 0x2c5a94d3b850e 0xd6c1d383ce96a7 0x23d424f87ea9a7b 0x35061ad83ce9a7f)))) (q (q (q (w 0x112a6a1c4311591 0x3c418c4d4588c6 0xc640068a369a8f 0x170c2e286329a93) (w 0x3536204852e9a97 0x79a6a7c027069d 0x1efc54240bf817e 0x22726a9c7811aa3)) (q (w 0xccc6a34d55829e 0x102a6a3c1a50696 0x2abe5578d579a3e 0x20626acc0590d5d) (w 0x1545c14d5b8382 0x4545d5889c9abb 0x358604e8c509abf 0xfc428784d30b55))) (q (q (w 0x1e442ee4d6387da 0x359628c81068f23 0x359e621822b03e9 0x35a608a811b184d) (w 0x239a6b5c33b0cf1 0x26526b6c7dd0942 0x2843a34995812e 0x72c3f74d6f814e)) (q (w 0x19e4199834a9ae3 0x35d6330867a9ae7 0x4c6bbc015184d 0x35e616d82e118da) (w 0x31b400980150e91 0x2eaa636c2e105b6 0x11243574bab822a 0x2eac5004d7b8016))))))))) (q (q (q (q (q (q (q (q (w 0x35f60548d671ad2 0x153a6bfc6870b69 0x10c42f94d818862 0x198e33186529b07) (w 0xda6c2c565119d 0x26c0644d87884a 0xe741cd8c789b13 0x363617783b69b17)) (q (w 0x209a6c7c02f0245 0x540fd4d918ada 0x17062e0800f0026 0x7d26c9c30d0f99) (w 0x365e0098d95802a 0x19aa0c0c2db0301 0x12844794d998a22 0x89c6c54d9b8fd2))) (q (q (w 0x1cb637a872c9b17 0x36761b382e1079d 0x15126cfc51514e9 0x12422a2c5e50842) (w 0x13bc5884da18062 0x4e409b86b89b47 0x354e6a98cd09b4b 0x19ea6d3c10d0d71)) (q (w 0x299c5464b3f967e 0xc341bf4a67950a 0xbcc6c94da98742 0x55c1bf4dab85da) (w 0x8a46c9834a82af 0x32a46864dad805a 0x36be332867a9a1b 0x19f26a7c0291a9d)))) (q (q (q (w 0xc343354db18842 0x56c6d44db3862a 0xdfc075834a9b53 0x17e43124db58626) (w 0x36e608c834a9b6f 0xd3a6ddc5e119f9 0xc546704dbd8242 0x19ac2888b109b7f)) (q (w 0x146c08e8c309623 0x45408d87f09863 0x149629281949b83 0x54009800f0f0d) (w 0x3c0fb4dc3925a 0x3c42e4dc5802a 0x371e47580150026 0x1d346e4c66d0e91))) (q (q (w 0x3736336890e9b97 0x26346e7c13b1041 0x19b44574dd18326 0x37560fa83489ba7) (w 0x1f3400a8013001e 0x19ec2e386671baf 0x2c661e782ef1632 0xeac6ebca411bad)) (q (w 0x2b626eccb19074e 0x2c642f086790d4e 0x197433c46a79bb2 0x239c218890895b3) (w 0x37662e9847e9633 0x25146edc66d1275 0x373e0a58dce9bbb 0x2b3a353c3610d4d))))) (q (q (q (q (w 0x19c449f4ddf8862 0x1fc4794de18cde 0x5400788689bc7 0x7043e34de58026) (w 0x52c4084de7838a 0x43c4524de98282 0x1f726f5c7f5106a 0x26326f6c1b1036a)) (q (w 0x5a6f7c2a5130e 0x246c6f24df18026 0x5400787489237 0x31aa6f2c9290026) (w 0x270c23e4c6b802a 0x1ec6f749c3854a 0x37d626086369be7 0x253a6fbc41d129d))) (q (q (w 0x2242404df98836 0xa8c01e8c229bf7 0xb1c1e2403d854e 0x37fe0d988009bfb) (w 0x38062e682350bb9 0x28a2701cdff1181 0x1ec2702c2c500f6 0xc8c185865b0e3e)) (q (w 0x1440238c4a8e3f 0xff4218893a9897 0x232a703c47f08fa 0x2322704ca8312a2) (w 0x2662705c9471332 0x6cc42349999602 0x34946b34b01900e 0x34546214d259a4e)))) (q (q (q (w 0xbb617683d29887 0x64a1e9c88f0a95 0x38360a58d2780f6 0x25526f9c2571be5) (w 0x1afc471898d00f2 0xf4c39484290862 0x31040cf4e0f86e2 0x384e2b787429c23)) (q (w 0x1d2a535c39114d5 0x384a70ac5730ade 0x6c1124e138ae6 0x169a70bc2a3054a) (w 0x386625386230832 0x15cc2b7849d086d 0x2a145468e190aca 0x1cec3df8a43136e))) (q (q (w 0x17ec1e287350e72 0x386e2148b42886f 0x385a70ec1b30ff9 0x299270bc6b50df6) (w 0x296447c4e1f80f2 0x388e04b81a09c43 0xada304c4610c11 0x2345164e2584de)) (q (w 0x389e2b285a4945b 0x3852714c0a1056d 0x2e2439a4e2b8d72 0x29c11582b89713) (w 0x38be0a88ab69c5b 0x23c718c447091d 0x38d60a386ac9c67 0x18d271bc4cf0c69)))))) (q (q (q (q (q (w 0xb7c4304e3994e6 0x12fc2d84e3b85ca 0x4d46038abc9c7b 0x38fe09a8a00980f) (w 0x1ff2720c2d718b5 0x6fc3fe4e438392 0x391e15e82b69c8b 0x392634f85e90a95)) (q (w 0x392e28184130ebd 0x2182563c251158d 0x1e42854e4d8752 0x1b04285c19306e2) (w 0xe947264e4f8de2 0x19841b2867a9c9b 0x394e2568e269ca3 0x2ea272ac4c50b61))) (q (q (w 0x280a72bc14b0aca 0x142a197c331065e 0x2232285c9570e46 0x177c6484e598ace) (w 0x255461a848e9923 0x2c165828634986b 0x16c272dc3ab10c1 0x1f640ec8e5d899e)) (q (w 0x397e16382c51206 0x240a71ac1431c69 0x2a7e2fc85fb153e 0x1a72730c36507a1) (w 0x19945394e638aca 0xe9e1d38e5a9ccb 0x396e04280810d6d 0x16ba733c60d0c69)))) (q (q (q (w 0x16b2734c1d9099e 0x261c1524e6b93b6 0x39be72483709cdb 0x1c8c4e58e718f7e) (w 0x2cd2739c7330e6a 0x39245a185a51c1e 0x393c3bc87890f86 0x52c7398bcb057a)) (q (w 0x1a2448088f70aca 0x229448383890d0e 0x240259ac8f90376 0x15947398e0f8d0e) (w 0x10c45a14e498296 0x393c48087791ceb 0x39de452814b0d0e 0x15947248bcb057a))) (q (q (w 0x6ec45289070712 0x2cd659a88e311f2 0x2cd473cc68911ed 0xd741b18860966b) (w 0x1bdc3b6853e9cf7 0x2cd659a883c8edb 0x10a43de89cb1685 0x177c2fc8b1d0d3e)) (q (w 0x1f642608df50c6a 0x39245e58c3f057a 0x23e40dd83890aca 0x20f459a888b1cf2) (w 0x17c2724c8a5120e 0x95c2fd803b086e 0xb1c1e287330f8a 0x10de707803b8712))))) (q (q (q (q (w 0x23ec4698e491206 0x20f40dd88a5120e 0x392659a888b11f2 0x1a7428280df0e3d) (w 0x283c3df836f0a92 0x52c4c686e913a2 0x185c5df4e7d8aca 0x33a25dfc6350c6e)) (q (w 0x39fe5df8ce9898e 0x238c0448e7d1cf1 0x6ec59a888b1c92 0x241c1c4863b107a) (w 0x2c1259ac8a511f2 0x2c0c4db8b058bf2 0xf0c3fe82df0e76 0xe2447c83531cf6))) (q (q (w 0x2182724c8a5120e 0x39e616f82e517ca 0x39ee15b82630ddd 0x359c04e8e791886) (w 0x23dc2b28e4916b2 0x241c47c8b350d12 0x39e612b836c9c93 0x1ebc1028323170a)) (q (w 0x1a7c34e845d0a12 0x1cd420987230f7e 0xf141938b090e66 0x1a7a284c5650712) (w 0x1cec3df89b7160a 0xc445924b058e6a 0x18dc30885e110c2 0x2dcc26d4e7d8c6a)))) (q (q (q (w 0x1e0428087bf0d3a 0x131c26685a507ea 0xc1453e44db892a 0x1a7c59282570f86) (w 0x39f42fc85e11202 0x136c1a986350c6e 0xafc3ec8b050786 0x142415e82c50582)) (q (w 0x23dc2b28e491116 0x23f447d88d30d12 0x241c1c488f910be 0x136e310863b114a) (w 0xdc41b680dd1759 0x23e452c84da94fb 0x1efc5428e0e89b7 0x98c4304b058e6a))) (q (q (w 0x359c6508227056e 0xb5c6ba8b591886 0xf0c5e58353057a 0x240c4528389160a) (w 0x1a2447b856509b6 0x2c1648388f9166a 0x234c58284371115 0x241c47c88a511f6)) (q (w 0x23e452c84db1206 0x241433688fe886f 0x10de45e843709b7 0x296633d83331995) (w 0x1c8c4af898906dd 0x52c1e2873312ae 0x2c1633f84da9313 0x10c44e14437886e))))))) (q (q (q (q (q (q (w 0xcc419a8348966b 0xb1455f87d89943 0x1e40cf8a651882 0x52c41e8c0703aa) (w 0x10dc34488f7157a 0x4d445e88a50712 0x383e34384da9aeb 0x16c2724c0891319)) (q (w 0x1f6447184bf03be 0x52c0c98e0d0112 0x38ec2fd89029cfb 0x262438f835d0d36) (w 0x257c1b782bd01b2 0x1c8c28587bf0ad2 0x1ccc39a8e7312ae 0x38ee452814b0712))) (q (q (w 0x2a7e54f8b8f0d35 0x9545c7c31d1805 0x2d32601c37106de 0x257c041808701b6) (w 0x300c39486bf131a 0x10c473b854f0ad2 0x1ef43bc8a9f11c6 0xd4c11b850b1c9e)) (q (w 0x38ec5e583c3057a 0x217c47d88d30296 0x22944838389086e 0x18ec7078901117a) (w 0x75404e8e108a17 0x229409a8abd180e 0x207c0ea85ac90bf 0xe24739855f0ada)))) (q (q (q (w 0x359c04e8e7a91f7 0xaf41a98b591886 0x217c47d8bcb0786 0x10dc349850b107a) (w 0x22f445289070712 0x142e47b8e0f1202 0x207c31a856d0e55 0x240c3ec8e7d099e)) (q (w 0xb1c16286bf0f7a 0x2ec43948723057a 0x1cae1c4814b06e2 0x397c5d88d750d25) (w 0x222c12b872b107a 0x22f445288f70a16 0x383c4808907086e 0x142c34484da8a17))) (q (q (w 0x10c453d44db960a 0x1cae1138d168a17 0xa9a42fc5c90c49 0x296c2d8488b8b9a) (w 0x1c944c848fb8b16 0x387441e472584ae 0x2a7e0d385ac94f7 0x10da55ece431179)) (q (w 0x395254fc4db153e 0x6fc3ec881f0b16 0x23f454f87fd0392 0x136c45e81a7086e) (w 0x15945658e0c886f 0x3934176886089b7 0x2a7e21b835b06be 0xf441ea82f31c99))))) (q (q (q (q (w 0x2c9254fc437153e 0xbb2565c36105d2 0xd6c1af8861074e 0xbcc1d34b05886e) (w 0x10dc58283d107aa 0x1acc36e814c874f 0x6544c382a88dbb 0x2c1615c817e930f)) (q (w 0x2c325a6c4a50e95 0x148e57685a30a46 0x148c28e852116d5 0x148e39683988a43) (w 0x26aa396c0a112f9 0x19545b14b0d80f6 0x300e05382ba96d7 0x1f9a586c2c51619))) (q (q (w 0x301e64687d7093a 0x36ca621c08517b9 0x1aa433d4c8d8a2a 0x2cd603f8b348d53) (w 0x13042f082f70c6d 0x383e16e82b69aeb 0xd5c1034e1184c2 0x38ee04481949c3b)) (q (w 0x19bc49f4e43821e 0xb8c11382b89c9f 0x37160098dc49cbf 0x1f32739c6bd0c49) (w 0x31aa73bc2f105ee 0x1fc5324c6b926a 0xb1c5914e7b858a 0x22ec03f87d29647)))) (q (q (q (w 0x33443c28af69cfb 0x12742988cd09d03 0x1fac2b287da8a63 0x33b6676884e9d07) (w 0x3a1641483971295 0x3a1e414813d1225 0x26e666889b91309 0x15c62ba85710e95)) (q (w 0x14822bac6f1182d 0x127c5fe45218296 0x3a2e4ac8ad69d13 0x3a3647281411039) (w 0x874747c353069d 0xdc2748c2a7078e 0x224c33e42a18542 0x364c59248938b3e))) (q (q (w 0xf0c4c28e849d27 0x3c00a8df09d0b 0x2c006816e9be3 0x34ae695867a82df) (w 0x37526f9c2c51be5 0x15942904dd583f2 0x3a5e00584089d2b 0x21d236ac6d50225)) (q (w 0x1a6a74cc3d707b2 0x36cc33d4e9b8652 0x152c21985489d3b 0x23bc2fd88f08867) (w 0x3c00a877c9d3f 0x393c47f4ea18026 0x23544ec4e4f947a 0x1eea751c90b10c6)))))) (q (q (q (q (q (w 0x159448842418482 0xa5c0c247bb928e 0x19fc72742978766 0x3a9e3d48b429d4b) (w 0x2062579c25715e5 0x159c56e4ea98ace 0x52421a854e9d57 0x3ab61448dc4886b)) (q (w 0x1de2757c13b0325 0x3ac675581af0aea 0x3ace2b389c7182d 0x3ad645982571285) (w 0xbf6108821505f9 0x3ade45180891069 0x3ae647882c90fad 0x2a1275dc1af15c9))) (q (q (w 0xe741764ebd8f7a 0x136e0dc84da85db 0x3afe0dd81b50fed 0x169266ec1bb19b9) (w 0x2192449c5a71126 0x3b0600a8013001e 0x3b0e41e8671108d 0x23b4762c66d11e5)) (q (w 0x3b064868ec09d8f 0x1b3e37886cf178d 0x23345e3c66d118d 0x37c63f08df09d93) (w 0x379c3f681cb0f91 0x3b2e03d81949bcf 0x243a766c6710fc5 0x241a767c8f70ce2)))) (q (q (q (w 0x322768c80f0a6e 0x92467e4ed38536 0x3b5e01a812c9dab 0x1f1a6b8c1b91ae1) (w 0x35c66b887cb036a 0x25024dfc35f137d 0x201a76cc9070ce2 0x3b763388edb8a6e)) (q (w 0x345a76fce9f11e9 0x3a7c34f4ee19942 0x1dcc6734ee391ea 0x145c0834ee58326) (w 0x393a28bc1830312 0x3ba628d8ee78d12 0x393a775ca410f99 0x77454f4eed8d16))) (q (q (w 0x3bbe3268850953f 0x3bc614f8361164a 0x3bce45b814b122d 0x18d277ac29f1649) (w 0x11ac2cb4ef788ce 0x2b560ee8ad49df3 0x32277dc24b0a5d 0x1bbc5964efd80ca)) (q (w 0x1bbe777835f041e 0x1ec3ed814b0fa1 0x3bc2596c1950322 0xd8477a46ef8dde) (w 0xc6419988509ddf 0x1bbc77780ed1de3 0x3bd60ae855c9ddf 0x3bfe479849f0fd1))))) (q (q (q (q (w 0xa7c52a800d1de1 0xd2c1a78cfd14b2 0x251a778c3611482 0x3bc2780c8b704ae) (w 0x8fa777c6ef1dde 0x36865de8c3b1b42 0x1cfc5de8031047d 0x3c0e296852f1de3)) (q (w 0x84468b824319f9 0x3bbe777835f0dde 0x8fc782c73f0a59 0x29046c68e929e0f) (w 0x3bbc14f8e9386c2 0x17941f68bc29e13 0xd84592830d19fa 0x3bbc3778f09053e))) (q (q (w 0x3bbe336893c9787 0x127c64c4f099292 0x36ec5e14c998efe 0x3c3633689409e17) (w 0x332c787cd1b079d 0xd7c10982111daa 0x2f0e3778bc31e16 0x3656009800f1b29)) (q (w 0x22475b814b11c9 0x19ea785c1950322 0x8f41e74f119a02 0xc62789c349164a) (w 0x90c51b8b25001a 0x33f433d86671a2e 0x1bbc5e1829f06c2 0x325e64b88a68ddf)))) (q (q (q (w 0x1bbe5e186850ddd 0x3a4a5e1c68719c1 0xcec5db4e939b76 0x376415342fd85fa) (w 0x1eb43d189e31412 0x3c5e1648c5b1e2b 0x3c665208ccb1a2d 0x28da78dc3a51109)) (q (w 0x352468b4f1d8062 0x12b45464d49964a 0x203433688069e3f 0x2b944af88209e43) (w 0x26864d082a49043 0x2402412c8251d41 0x29ba750c93b0ce2 0x111c6ea4a6f841e))) (q (q (w 0x202c29b89029e47 0x3c9654289129207 0x27a2687cd0f1201 0x19c440f49e982a2) (w 0x14dc4524f27904e 0x17ec5dd4f298fea 0x2f7e5ef87b29e57 0x2e1a619c08b1865)) (q (w 0x47c0d14f2d8236 0x108c01b4f2f995a 0x2862211c0c50196 0x19bc6204a198752) (w 0x378e6f187e89e63 0x1f3a127c24f1b0d 0x2a46b747cf8cfe 0x361e14f8e089adf)))))))) (q (q (q (q (q (q (q (w 0x31b254fca9f086d 0x7447174c6d9252 0x35ce1ae8d729c13 0x2b2a686c11f1a19) (w 0xfbc5e64acb8bc2 0x16ee2dd8790979b 0x2e1212dc1f104b5 0xfb464847918b7a)) (q (w 0x18262de8608970b 0x3812586c1b71619 0x85c5df4c91836e 0x381610b8e7e977f) (w 0x2962665ca411995 0x6c43674a599482 0x26661c489988d9f 0x4a2702c2f11c09))) (q (q (w 0x6bc7594129838e 0x38be24f847c835f 0x3472666c3ed1999 0x39fe08f81991946) (w 0x3ace3ed85670f91 0x2fe2799c28f1b89 0x72c3fa4bf98282 0xfdc2134f358fa2)) (q (w 0xbce1798cbe884f 0x33fe1a58cff0a59 0x13c6af8d4f13f1 0x3cde08f819f0346) (w 0x247279cc5fb123d 0x3cf647c8f3b8ce2 0x29da79fce0910d1 0x5044164f418236)))) (q (q (q (w 0x229c2b688169e87 0x3d1e0d887c89e8b 0x20ac03d81ab182d 0x3d2642687e9122a) (w 0x31aa573cae70fdd 0x2b921cec39d0736 0x6a47a34f4b8352 0x7d467b4f4795ce)) (q (w 0x3bac0078013002a 0xd84520839b1daa 0x2b2c33c4f4d8522 0x2b2e1b083310676) (w 0x31621fec3fd121d 0x12844c14c598942 0x209c0a0890e9e9f 0x3d4e18981f89ea3))) (q (q (w 0x168a6bdc0a11af5 0xb9c5af4f558aca 0x358e6b184fc96bf 0x27625c0c3f71701) (w 0x123a4ecc5db0bb2 0x2c6a156ccc9055a 0x8443954f5789ce 0xea416d83ce8e57)) (q (w 0x3d3e1648f4e8753 0xdba07cc0f90dd1 0x3d6e1c78f598276 0x29ba7aec07b1341) (w 0x892537c21106be 0x1b4438b87010002 0x16f438e400183e6 0xc7c11880010b72))))) (q (q (q (q (w 0x2bcc1b882a90502 0x1e5438782571322 0x52c37486ed13a2 0x7ce1af872a8003) (w 0x11da118cb5d1649 0x6f43e5406d80da 0xa067a38ae71022 0x339a18fccd30569)) (q (w 0x5042b38cd1139a 0x211c572882686bf 0x2240008e488b73 0x1c061898db88003) (w 0x1c7672989711319 0x36e24b8c2271a29 0x2347124ae7862e 0x27d608c89f496bb))) (q (q (w 0x108e15b828d0845 0x334e75f8cdd106d 0x334064806303d1 0x3afe0e587d29c4b) (w 0x25da7a3c1d11139 0x187a7afc3130232 0xadc664848f052a 0x3d8613784490142)) (q (w 0x3d8e1a880f51779 0x20427b2ce090ec5 0x1df27b3c16302b6 0xf127b4c15f02a6) (w 0x23c40a470b8e16 0x3afe75f87f69ed7 0x3db60b08c4113f1 0x1d3a7b7c1510fd9)))) (q (q (q (w 0x1d3e2a585490a0a 0x20ea754cea9117d 0x1bf27b8c8bb0376 0x17344e246fd8d82) (w 0x3dce78b89c58b96 0xf0a7bac30512ed 0xe0c4ec4e9b9d36 0x290c1e28629070a)) (q (w 0x3dde04e899693b3 0x255c39989d90dd9 0x3de608a8a0093b3 0x62a3d4c7a91935) (w 0xfb46a64f7b8a32 0x17e42f84f7d89fa 0x1645984f7f84a2 0x3e060468bfa9663))) (q (q (w 0x14b27c1c2df0025 0x27c4cb4f7d9efa 0x25c617289709f0b 0x3e1e17282270569) (w 0x1abc24784e514e5 0x3d607a8b2e9f13 0x8fa597c0a11f11 0x29cc2454f8b8e7e)) (q (w 0x3e3e0f681a29f1b 0x3e4602b804f0d5d 0x3db628d81651ed9 0x1f1a7c9c4850895) (w 0x38ca7cac1cf039a 0x25e41b74e338982 0x25e639d87290786 0x39e27cbc1d502d9)))))) (q (q (q (q (q (w 0x268c6154f99860a 0x29c53649a384ae 0xdec1a84f9b8456 0x3e7e0548c269f3b) (w 0x33f467b8cbd1679 0x14c2484fa183c2 0x35e44f280129f47 0x198e188866293cb)) (q (w 0x14b27d2c65f1555 0x14b27d3c16b09ce 0x3bf2655ca891956 0x17143184efd85e2) (w 0x187431a45c38b86 0x3eae20e84089f53 0x269a7d6c6c106e1 0x20524d3c985058e))) (q (q (w 0xb1c3124815813e 0x44075844c9f5f 0x15462a8848c889b 0x30926cfcd9f1555) (w 0x1fc7a74fb18942 0x3ed60e187c69f67 0x1f225c3c11d170d 0x2f8a7dbc1bf0392)) (q (w 0x3ed43f64be3822e 0x1f9c0e4880a9f6b 0x299e16b8a669f73 0x2a126a8cd510e69) (w 0x72400b4fbb872e 0x19545294fbd8fe2 0x3efe33e867706a6 0x2f122a8c5510a55)))) (q (q (q (w 0x3eec45b4fc18b86 0x3eee40b88b11166 0x3f0e28785150ca5 0x3f1669485151555) (w 0x30327e3c44f0925 0x106c2954fc9823a 0x299e1cb8a669f97 0xf02498c93107e9)) (q (w 0x3a408343c18d7a 0x3f3e0b18abe9f9b 0x6927e8c50f1635 0x3a5c0b64fd3814a) (w 0x32f4296852f09e6 0x19fc2d881d5032e 0xe241e941978d16 0x3ed67db8fb49fab))) (q (q (w 0x2cd265bcfd1196d 0x1fac47a89171e02 0x1ea46734b35928e 0x23d467389168f53) (w 0x192c2954fd7928e 0x3f66210841b0cee 0x34a47ec8f5707e9 0x27e20cbc19708d6)) (q (w 0x32ce08f88991966 0x3f6e60f81fb1f85 0x245a659c1971965 0xf244594f439e86) (w 0x22c43e888b7102e 0xa4c18143c9914e 0x3c9679289109fbb 0x32cc005811f1a99))))) (q (q (q (q (w 0x270a7efc67f197a 0xaf44e1c43104ae 0x2434475892d115a 0x3f8624a8a5b1a96) (w 0x3f5c7f1c5491e49 0x134a7ebc7bf141e 0x5fc7f08fe59fb2 0x163c2d889f100f2)) (q (w 0x3f7c0ea858b18a2 0x1a1c0cb8cb3157e 0x8dc37a41978d16 0x2dcc13c85bf0ec2) (w 0x1a7428284e31796 0x9c29745058786 0x17ec6a146f58056 0x232445d88cf0ec3))) (q (q (w 0x32ce4658819117e 0x212440887611095 0x14123b0c83f1076 0x3f5c1b781f101be) (w 0x1efc4e88a2106e2 0x141637489570e66 0x350e3b08dcf1ba2 0x3f7e12881690b39)) (q (w 0x1c8c3bb87bd1fc5 0x143c7ef83710e52 0x377c4324fdf89ae 0x4843a3878710ba) (w 0x33ec1a84fe18212 0x14b44fc86511fc7 0x3f8644c86871fc2 0x192c702885103c9)))) (q (q (q (w 0x2f942f08b1b0026 0x19fc2e18adf1eae 0x32f47f3c5a90d0e 0x65c0d38fe10cfe) (w 0x3f7c2964fe98abe 0x1e428288210212 0x157c28d8a211a86 0x373c345867f0c76)) (q (w 0x3e82282c6870ec2 0x141465988510c9a 0x69c7f086870cfe 0x4246a645058abe) (w 0x23d448b8431159e 0x3fa4282884f128e 0x1a1c2af8fe10016 0x69c33f8cbd032e))) (q (q (w 0x19440908fe28a0b 0x22647f38b1b10aa 0x2e4434c47618d16 0x22cc7dd85fb113e) (w 0x2b744e587bd0ec2 0x228c45888b7102e 0x157c2828835114e 0x32f40cb868b0d0e)) (q (w 0x6b43e445058cfe 0x141465b4761836e 0x2faa282c67f197a 0x32de2e18adf0bbe) (w 0x20da6a1c109159d 0x212442587cb1f62 0x52c2a44d4d9076 0x77c5aa87ea9f43))))))) (q (q (q (q (q (q (w 0x1f43f54fbb834e 0x16c424a84c508fa 0x152c3ba87571f76 0x245c4a584310296) (w 0x24e4427894711ea 0x257c3b98fa09273 0x1f463b8ce68ee7 0x24b43f0814b0862)) (q (w 0x133c48688eb108a 0x157c65b849514b6 0x3ec44624cb78b16 0x24c4475892d0fc2) (w 0x3ec445f47e197da 0x231648887db1226 0xb5c4cc83531311 0x23943eb88bb0712))) (q (q (w 0x382a475ce9f11e2 0x23244a187e505ae 0x2b3c4ab84310e66 0x348c084835312be) (w 0x42461c492d8a5a 0x135c32587730cee 0x2314343867f125a 0x77c6a687e111d6)) (q (w 0x157c0d385a903c2 0x141465b858f0b16 0x1f8633f8687032e 0x3f94462cd290989) (w 0x163c2c587e10b62 0x1a1c0cb8505196e 0x157c65b89390cfe 0x162c0cb86870cfe)))) (q (q (q (w 0x177c56f458f8a0a 0x22b45f5858b14b6 0x1f425087528b17 0x77c44f87d105ae) (w 0x3f642d8475383c2 0x10c42c588b30ea6 0x228c45888b717d6 0x163c4568835114e)) (q (w 0x1a1c33f81970a0a 0x1bd420441978d16 0x141608f89970a5e 0x1a1c2e18adf0bbe) (w 0x19fc0cb859902fa 0x162e6668ef882fb 0x65c2cc81d102fa 0x33ec0fa417d8cfe))) (q (q (w 0x47c282835102a2 0x2fcc27986510b1f 0x2b7c0cb85990bbe 0x13ce343867f0b86) (w 0x1d4e50c82f91f51 0x382429681171fb5 0x11ac2cb8ccd0a1e 0x16640be8fc909e6)) (q (w 0x326a0bec67f032e 0x10c450489cb173a 0x3f245f189d689e7 0x5f40f547e19c12) (w 0xf3433d48eb832e 0x2fcc287864b0b2e 0x19fc2e18adf032e 0x65c2c588eb0d0e))))) (q (q (q (q (w 0x142441b43cd8cfe 0x1dcc42088431072 0x20fc51488be8a13 0x5fc1a98c570a12) (w 0xb7c33d8109057a 0x143c325852f177e 0x2fcc204801309ae 0x2c2f085df17ca)) (q (w 0x18ec2af89931fc2 0x170c56f817d0c42 0x1a1c33f81970b16 0x3b0412b8dee8a13) (w 0xbd415e8d191b86 0x5fc62b8a191e36 0x37b442048eb85d2 0x23ac496cd711002))) (q (q (w 0x142450c861d0c6a 0x162c0be8599079a 0xf36343867f032e 0x10c403e8ea71c5d) (w 0x251c47a89170fd6 0x157c1e68925109e 0x5f40cb86870cfe 0x13347e88596879b)) (q (w 0x3dc4473450988d6 0x247c0dd88c88b17 0x24c60dd88be91d7 0x38123d4c14b0f51) (w 0x2fcc63d89398a1e 0x170c56f85e117ca 0x4a4ccc6870cfe 0x17845f28bf31272)))) (q (q (q (w 0x170c56f855f1fc2 0x5f41e686870cfe 0x24e46698e029273 0xf340be81971332) (w 0xf340cb867f0a12 0x11ac7e1886c82fb 0x17040098ba30f9a 0x9343a98015001e)) (q (w 0x352c559861d1906 0xbe456a877b03ba 0x5f4126c6870cfe 0x19fc0cb8599079a) (w 0xbe62798b3682fb 0x163a1e6c4f31d79 0x143c328859707d6 0x16645f1811f0a5a))) (q (q (w 0x1c5a284c1970cfe 0xb342c7c31d01b2 0xf0c4af836f046e 0x1cf437886c11796) (w 0x52c1c48ee30f86 0x23a447888e51176 0x275454245c19076 0x2c6442083891686)) (q (w 0x23044908909123e 0x1d4e2fd8aa68c3b 0x424436c77712f1 0x377c5a183891273) (w 0x127442588cb0296 0x2ee24ccc43105f2 0x22fc66885fb0712 0x3f5a4ccc9991226)))))) (q (q (q (q (q (w 0x2ea43c08109171a 0x52c1c4849d19a2 0x212448888c91286 0x19fc31d85c11332) (w 0xf322e0c6870c3a 0xe240dd884b093a 0xe2c2e585ba879b 0x2a1413c8239081e)) (q (w 0x1ef45468b8b0be2 0x272c3d48a430f2e 0x2d0c24e85fb0eea 0xf3441b88cb10ae) (w 0x24c441f42398862 0x8e44758848879b 0x18742e0858b079a 0x5f4343855f0a12))) (q (q (w 0x1f844274239832e 0x69c0e781bb0fd6 0x252c467849d05f2 0x24944a388f5122e) (w 0x1664343855f0472 0x8e60be867f032e 0x5fc03c8eb91305 0x38244f88c51180e)) (q (w 0x23bc478885d02a2 0x1e47a743cd91ce 0x31443ee850982fe 0x21a40a88e0913e2) (w 0x301a2c5c921123e 0x244a2e0c49d1eca 0x18762d282f90ea6 0x5443a9c11f033d)))) (q (q (q (w 0x162c2e0861d0f0e 0x2f8c0e98fc9079a 0x135c7d047e18d0e 0x4243bf852d1396) (w 0x371a42ece570b4a 0x2b540ee8f1b05e6 0x20ec472885d180e 0x2b1c0bf48eb91ce)) (q (w 0x263472485f100f2 0x2d5437887970fba 0x2d0c0a587790eea 0x247c58c88410bf6) (w 0x32a498c9211212 0x1e40bf847305ce 0x143c4c68e490b2e 0x4243bc852d0de2))) (q (q (w 0x212c0ee8ddf1686 0x10c424a849d180e 0x11ce2cc855f05f2 0x11cc489849d0c39) (w 0x127442e44738abe 0x11cc42489111286 0x157c3f088eb1262 0x11ce33f85990d0e)) (q (w 0x1a1c5f18fc90799 0x20ec0da87fa879b 0xf360d388e7079a 0x38243f381cb1015) (w 0x2d84542461d8ec6 0x17ec3d187bd0c4e 0x27c428487da8fc3 0x21940a88e0918a2))))) (q (q (q (q (w 0x14267e487e109e6 0x38243f281cb1011 0x170430e85090f0e 0x69c5f18fc90b16) (w 0x2d7c0bf45098d0e 0x1f842858a851ada 0x1dd44e587970f7a 0x2c6442085fb1686)) (q (w 0x142e4908909123e 0x162e42581b51015 0x162c24e84f30fc1 0x6d43ff458b834e) (w 0x20222c5c58b107e 0x142c2c58849036a 0x11cc0d383cd0a12 0x19fc2cc86870abe))) (q (q (w 0x26d41648b34879b 0x275c7048c510fd6 0x1a1c33f8be31f92 0x6d440744738d16) (w 0xbe40d38473109e 0x23d448b894b093a 0x8e41e68925128e 0x1664343855f02fa)) (q (w 0x21520bec67f032e 0x8e60e88e091f92 0xf3624f81cf05f1 0x8e63458be30471) (w 0x143c5f28e0518e5 0x125456f85e117e6 0x8e441a81bb05f2 0x22c41e687d1115a)))) (q (q (q (w 0x22a445388a30d0e 0x16640be868b0abe 0x1a2c44f867f032e 0x3cd417c423982fa) (w 0x8e412687d1093e 0x228c45385990abe 0x65c45486871162 0x8e6345867f02fa)) (q (w 0x2a3454283bf113d 0x69c3d187bd0fc2 0x22cc24e82f909e6 0x228c45888b70472) (w 0x65c0be88a9114e 0x1a2c343867f0abe 0x65e4e58ce682fb 0x20da11cc77119cd))) (q (q (w 0x6a640c87f70352 0xf4a126c1b30fd9 0x10c41e6c141071e 0x22fc1c48f2488e7) (w 0x244c73a884a89e7 0x142e16f817e8a13 0x39ea2c5c25708e5 0x39ea2e0c2570712)) (q (w 0x32642d2461d84ae 0x1f723f0c49f00fe 0x21767ca88010392 0x34fc3f582c51669) (w 0x271c5a348eb86d2 0xd4c59f4931893e 0x216e235885a9333 0x223e0a5888f1f41)))))))))) (q (q (q (q (q (q (w 0x6dc4dac1b30f8d 0x2a9e16b87e29433 0x339a559cd291555 0x1f0a4eaca8513aa) (w 0x33044254ac79f5a 0xd9c5568cbe95ab 0x1ccc2e5828286cf 0x6ec5938b428507)) (q (w 0x2cd6654817e955b 0x2482126c1ad0499 0x35547974b379e72 0x239424e8912967f) (w 0x142628489429687 0x21025afc43115b5 0x14ba5b0c9091c92 0x141408f816d1d2e))) (q (q (w 0x2e761c38978971b 0x2ee60a0838707a5 0x320e4728e591039 0x334c4608dff1081) (w 0x217475f88c09933 0x1fc47e787c6996f 0x3eda65fc1bf0386 0x1fb43be8f67157e)) (q (w 0x204265fc18f197e 0x3ed2660c7ef037e 0x32fc08e81a30122 0x9346604cbf985e) (w 0x128453341a98352 0x299e5b58734849b 0x2dfa5b5c9c91bf9 0xbdc6394cc196e6)))) (q (q (q (w 0x135c5ba42f785e2 0x145a5bac52d0a5e 0x38243f84d1983d6 0x353624e89429a7f) (w 0x1e8c66883bf1519 0x12743cc87c5136e 0x11fc2188d4c877f 0x2cdc4924d4d8902)) (q (w 0x2dae5b58a84966f 0x3dca6b8c26b03ed 0xe0428b4ded8942 0x132c0ec85b09bff) (w 0x1f416b8a289c07 0x1cde36c87369c17 0x1f2a65fc1a7197d 0x21220e1c8110386))) (q (q (w 0x9144f94ce599ca 0x3a5e2f086309ceb 0x31de2188c770a8d 0x70a5d9cbb313e5) (w 0x3f4467541c38ec2 0x7da3b0c17d1636 0x3a9e1a88ca90232 0x135c2d58baf1635)) (q (w 0x3aac2a7855f1246 0x23cc218813d15ba 0x2b7649f8a3d122a 0x30e4755c6a10ced) (w 0x326c24a85ab0ec2 0x23cc48a852f07ee 0xbac7bf86349d73 0x334424a894917f6))))) (q (q (q (q (w 0x3af621885670b4a 0x5fc75e8eb91245 0x1e404481090fd2 0x1dfc60b8191168e) (w 0x272c37887570f2e 0x28f456e87790eea 0x245409e81ad127e 0x119c5bb4a3d91e6)) (q (w 0x2b7625e8635163a 0x2f043b0ca910ec1 0x2dde49a89050b56 0x33d435583ad18d5) (w 0x5fa562cac5160e 0x1e403f8c17856e 0xd961b285b29d73 0xf3275ec3111dd5))) (q (q (w 0xf3621882570ada 0x311a75fc1b10fa5 0x311e43c8b1d0016 0x22ba771c14107a5) (w 0x16aa77cc827071e 0xccc6a44f1b9522 0x3c961b08851164a 0x22bc42387a1104d)) (q (w 0x381c4804f35900e 0x1aa42d54e078862 0xd8468588508d53 0x337c42d859c9a17) (w 0x3ce603e81948b3b 0x25327a7c36513c9 0x3d9e48a8f658d06 0x1a727b8c5670aee)))) (q (q (q (w 0x98414e4f73872e 0x3e56342894c9eff 0x2eba5c0cb8108fd 0x16b42d889db0b02) (w 0x14f43a54fa9926a 0x7445784fad8a76 0x15dc2b2882b122a 0x3ede08b81a295e3)) (q (w 0x24d42d5813f13b5 0x28441ae8c6b0c2a 0x2e340f24a1199b6 0x1a0c2748ac50d0a) (w 0x296c2d48b1b0cca 0x284425e84cf0992 0x393c49a86a71f52 0x26344ac8bc89423))) (q (q (w 0xb4412d85f0958b 0x293421a86970722 0x283c3ca83c3078e 0x11f43ad87550e7a) (w 0x1f4562843118ee 0x96c347894484b7 0x24cc03e8ac5116a 0x2e3473f8f9c84b7)) (q (w 0x213408f81d50a0a 0xd74635827704b6 0x19ec0d388cd06a6 0x14442d6891510a2) (w 0x3f4426b84e509d2 0x296c58d88f30fd2 0x24d424a84bd099e 0x28445e0894d19b6)))))) (q (q (q (q (w 0x2a5c5cc425b9c9e 0x47c29688330a1e 0x1de403c85748d2f 0x135c4198b97091e) (w 0x336c7498f248aeb 0x123c0508aa5152f 0x1ba4507854b0852 0x42408c81910e9a)) (q (w 0x213409e85750a5a 0x69c41589150d2e 0x2fb4361855f1522 0x96c5bb85ab0b62) (w 0x19c4508894d1782 0x96e49a893f1c9e 0x28d4594858d14e9 0x16ac4fa81191956))) (q (q (w 0x24d404784bf0e9a 0x3c3a2bac6f504b6 0x179459e858d8492 0x19aa34bccfd06c2) (w 0xfb425b8b291456 0x79442882fd0d2e 0x29d435085aa8cd7 0x2ca41f884b11556)) (q (w 0x1d344fa81191956 0x24d42ba866b0142 0x15122bac6f504b6 0xd8467e8ccb0b1a) (w 0x1444295848303ca 0x5ac55587150cd2 0x163612d8935096e 0x19ae49a89db1b3d)))) (q (q (q (w 0x19ac20185511651 0x12fc2c645518b56 0x154612d85750aa2 0x22d44ab87331795) (w 0x56e09a815b0322 0x176c2ec83550c05 0x1ccc3148627078e 0x15d637689571486)) (q (w 0x16c396829318d5 0x1ec0bf8a2f04d6 0x15d45408195116a 0x1d3477a891502b6) (w 0x42408c84870906 0x2534588852d0a56 0x140438a86690a22 0x12dc0b585a91556))) (w 0x21ec46f8935092a 0x233416b880d034e 0x25240ef87e903c2 0xadc93f04b6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663563120083462258719),(2,3874275668825586860071),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(29,20771479611373918284407259527203119136),(30,3367548648892260790728930442054176270729756678),(31,454634856505781752285016908601761049657410),(54,71334740861516989502693515),(95,8265082685865290072207),(106,58654213782778251633642296189116481565),(112,127242468005662085500534803),(114,66498742345067554189582476),(122,14161477779),(124,47689867897405986416921665534679031834),(125,703177750965524787600633831443),(130,212523165492200682788326650029407069528578917757329434),(148,4612122915974116999197),(159,132506990543049),(171,6936818042713054355603),(173,4908900262088857139361712238903327),(180,557139818393957665187208216715),(181,1026944424327389391),(183,981886983952621703),(190,1094496220117393614),(191,1425454),(192,869297544769167533),(198,118211594018951),(203,15237492540627860709402),(212,105563720744993),(215,3579078221848289452046),(225,711654512695713825),(249,1089977225179422889),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(257,155186539809360769894013406616960666820642),(259,14905419600110310195234),(260,92918531571846),(261,95117554827398),(262,99515601338502),(269,7896143326083057836171),(273,1324083581899038726),(274,1324114368224616454),(278,932332544577454225),(280,101167016583342),(284,11843291631065303212058),(287,8929061896873693036678),(288,11678310537),(293,13356179593),(294,309519165923766788373600247825),(295,15637487750),(301,133057082040434),(302,10994736874783114616842),(303,10994736881380184383498),(308,24181431293125797785845777),(310,1058448728514674830),(312,1053944579064430763),(313,1053937981860438154),(314,1053944578930204810),(320,86871888756769),(321,11843282629912624226318),(331,41875144472763757057525538908229812372),(336,94902890714776554564698127),(342,71335294263840300300902575),(364,2271877479334687806636249575604240),(374,869297544030847121),(377,106114214789265),(379,8892168412026620747834),(380,532346559237470941035566325792),(381,7084346957107501006992),(382,9039985566143269421200),(383,34156139337730741036646417),(384,67708000345700844627566736),(389,1378164161628233746),(396,1089973376486105234),(399,8633913992795529773222),(403,309514329630138468605683433504),(406,63140865383266934065693321275441217602),(407,1085473625216540847),(411,1135040162575450324),(431,279806791223248854758038175773),(434,14295769269),(435,12953395360),(446,842269348727054478),(462,8929093430319905046642),(467,9335016373882610393174),(468,869295894897729693),(474,1135012671898730652),(475,106115422879917),(479,7362824205291480153206371719323709),(480,1661864000654606384),(484,41875550224951558102990071812973871160),(486,37782879876059936313434141),(489,27808651491857247890653210),(500,14794739153262386675778),(510,981834202629136455),(512,12027736550504451858438),(514,936862535436583047),(515,968388282986668167),(527,1630345),(529,435807790716392139002450395270),(531,1044949476249239623),(537,57491443542417847953778846112267059206),(538,12765628834200420605963),(539,117660630597718),(540,12175328513094859710474),(541,14429634631),(550,579422437386256546727319494803),(559,14020088505352482938909),(564,111611974123661),(569,309517351981630540618521722909),(580,544759813907237043329574289551),(610,1026944424327389329),(621,309514329630174494103362068497),(625,12470512451469814947858),(633,7707909931336695836263705259753531),(642,968387183005393050),(643,34155991763778153507848224),(644,7018308004812538888719964559761467),(645,132503030833198),(651,56826155070416369027793036),(656,29319845736439718850330655),(657,2515266397298923014271456770277404),(658,10551929462364255281166),(664,34155991763780352463994912),(665,12987070831177098764368),(674,1080992017566744744),(678,1562766664964194318),(680,599230989024509661281516748914),(682,133055739748507),(696,123314123386407213708361757),(701,2515266406971510306941989988876316),(706,1026942225773822109),(707,2150183021712667094620374800023562),(709,309517351981630540618521763869),(711,34458075464564892649193495),(713,1139536064882999453),(714,11806353092076122865689),(716,1135030266232520860),(717,12987016787981636993041),(718,623994625993192167345644503196),(720,1135040162575450333),(729,14295695541),(730,1917155),(731,1982691),(732,86444025976190899132301334),(733,31738066224962816010682402),(736,309517351501898090115840081937),(737,16175112400),(750,1621353597059530792),(754,131957033337000),(771,13429734148749316948012),(772,307042076882487431396084695084),(773,7383693401798483610300883088785451),(780,1135039063399415980),(781,1080994218401956011),(782,264943047090355745753244368913),(783,1135039063399211180),(813,1675403390463148084),(817,1094498968560877749),(821,8929305119295882723442),(825,224308023312470),(851,16980517057),(852,1089994818841977016),(854,14351864145614343323654),(855,963884133267914886),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,3023169),(863,3514655),(864,3547451),(865,118211460325511),(867,3318025),(868,3318029),(869,3350797),(870,3481873),(871,1072082975572320985181528924174),(872,14499591230488700059682),(873,76169447916704787734986908),(874,14462634676551925514246),(876,3449113),(877,3547417),(878,1825580289944514897476308764278790),(880,3416349),(881,3514653),(882,3547421),(883,3023135),(887,1581103),(888,3547423),(889,9298249009617991966919),(890,14429577351),(891,14499591248083033849922),(892,3187015),(893,3186983),(894,130872714015405558066536474),(895,3186987),(896,118210050850963),(898,3350823),(899,3219763),(901,19647258394225192691089440),(903,3481903),(905,34155991687194967395319822),(906,16980508885),(907,34458075442046894512341010),(908,14647165200672710262850),(910,2535581004225145997741678519263246),(911,526983834202693650),(913,3383611),(914,32340979549718945017839630),(917,1089973376754507945),(918,932341341543014539),(919,3350845),(920,80273610948675),(923,2629913),(926,3547457),(927,14161395859),(928,2028448957264014187361744988487686),(929,14942313105852063088706),(930,80273610948709),(931,711649014735487006),(932,80273610948710),(933,15052993570294320398402),(934,1089951383434608754),(935,470970237928200221631537325737655631298570),(937,118208238706842),(939,3481935),(940,3514703),(943,282280555275775397087943393298),(944,8412728729038178861256),(945,1080944184179867760),(947,3383639),(948,3449175),(950,247614909629780805311978291224),(952,2842945),(953,27808651527885493341773846),(955,3514715),(957,1085473625417687185),(958,702641815480746012),(962,3023201),(963,1053922586415644778),(965,3383655),(968,277331515939597768003812868140),(969,34156139382775536758947882),(970,3416427),(971,3481963),(976,26296350451642499535708185),(979,103915594293390),(980,264946977058590268120166260767),(983,35365286459720864111280180),(985,11585118278274758623261),(986,134154848714931),(987,34156139261156903793066016),(988,1418702609883955260),(989,9298212975316300472413),(991,3416445),(992,97866602373255),(994,3383659),(998,1026919683100868776),(999,133606837706953),(1008,29319845682389375690997777),(1016,80273610948632),(1033,11806208973589243494429),(1034,1058460275534192779),(1040,86446239585456102966550550),(1042,810742502202245148),(1048,12349259815),(1049,1026942225236975816),(1064,1999041),(1066,837749804301860922),(1068,864771402066083904),(1069,132505983885488),(1070,123154966519841),(1071,13577312604388663779376),(1072,963869287847886934),(1074,981864992377716826),(1076,1008886590141939808),(1077,986405980098650317),(1078,104879849167558158858846234),(1080,24181431311140196295327758),(1082,23879015370781403396653070),(1084,579422739580835977735416905862),(1086,9298244509316563935374),(1088,1135006073687965820),(1089,1026944424327372960),(1090,12953551008),(1092,932333094467453073),(1093,11142306355109513519118),(1094,12765561280206010277917),(1095,27808651527886044909617183),(1096,1094492920844198035),(1097,911230261175076748907820482592),(1098,14430126227),(1099,1026944424864284879),(1100,16309215379),(1102,87971601793171),(1122,123709286916241),(1141,41875428490876226608705872226968625199),(1149,8892357587952934846621),(1153,1080981565830078553),(1165,1008905284121591904),(1174,123155906691105),(1176,29319845682366284873023505),(1180,104876713198547078530416663),(1191,133605361377478),(1192,864786795631353905),(1193,12322934001327489499206),(1194,113813011112078),(1195,3383583),(1196,2629919),(1197,4612203982417885093917),(1198,1292568831210160160),(1199,10551947470165694996502),(1200,6420237140058287759494),(1201,932357836364963985),(1202,1508741613055508512),(1203,1292568830941724704),(1204,8264979067335235330075),(1205,3383599),(1206,12986944725439260139551),(1207,981886980193509403),(1208,132502896582795),(1209,1080943082252017745),(1210,8855148803293056737310),(1211,97868213043334),(1212,129360597014754399646646298),(1213,1103507267192979656),(1214,96218677321870),(1215,1026937277300465809),(1216,8412670174545636294795),(1217,309519165923712734181814820878),(1218,11806425149669892284448),(1219,14206428078128464511811598),(1220,455589439917763151975300726815),(1221,12482961466),(1222,10551947470165694996494),(1223,86441775180659589822799886),(1224,11142315338119512449038),(1225,1008911880251637793),(1226,1013406134097330321),(1227,118208171557006),(1228,1711436584052031545),(1229,13423141001),(1230,118211527385238),(1231,8892357580805304279174),(1232,14508844018487257410519054),(1233,2170378777931900061016850704842769),(1234,309514328670813196232205615135),(1235,34154552733070276633559054),(1236,14508844000472858901004302),(1237,19647258394216945615552526),(1238,3121505),(1239,132506252337312),(1240,932341340871843994),(1241,963850593868234838),(1242,648554082684100624),(1243,3514721),(1244,279803768724178326555694850080),(1245,1445708812874547232),(1246,29319845686888028321480733),(1247,132504104542368),(1248,132506252288160),(1249,264946674421302480245042307086),(1250,31738103154494604124217358),(1251,1292586425543950368),(1252,3121473),(1253,3383643),(1254,2892123),(1255,2842939),(1256,3416379),(1257,2580767),(1258,309519165923766794971609792538),(1259,1134987379708313724),(1260,26216945751939740300780551935304179265296927047712),(1261,1139536065151606984),(1262,29319845722916825407553568),(1263,1414228693312036890),(1264,783714306764202118),(1265,3547439),(1266,68915892971990466314748043),(1267,2892119),(1268,932333094467510411),(1269,932347937941610635),(1270,932341891634380959),(1271,14315123807345938333762),(1272,788217906391629963),(1273,16980533432),(1274,14698602643),(1275,7084265876919165763648),(1276,82473171107974),(1277,842260551895662682),(1278,788217356300238987),(1279,842269348257251467),(1280,932341340804694166),(1281,1085473625686343855),(1282,19647258394225192422604814),(1283,986406526632845459),(1284,3383631),(1285,2892111),(1286,29319698112943135964528654),(1287,3416411),(1289,16980533480),(1290,2744607),(1291,134702658117778),(1292,79169199546399),(1293,62871780463815627174445190),(1294,7896143326083259367563),(1295,1292583126337929242),(1296,1134992872366907451),(1297,837755299443515453),(1298,8929061886975671803965),(1299,932325396946477102),(1300,19647110820264355939139598),(1301,139103322202320),(1302,842269899086766219),(1303,932347939015483531),(1304,9334975834338937225364),(1305,72846340875904694529400966),(1306,118211795402899),(1307,95668787273862),(1308,1080959577744744497),(1309,106114617516174),(1310,5132048858596944482336549862891549),(1311,837756402579324955),(1312,1876152),(1313,3481969),(1314,1914091971019407408),(1315,1135030266030686301),(1316,1080987070167130256),(1317,309519165923789295375412863002),(1318,11806208971939372072977),(1319,19647110820272602746191886),(1320,70730204160228680669446282),(1321,37783211921949166198521888),(1322,1085495614979235974),(1323,1135037413930401964),(1324,9298249016213182505127),(1325,1085492869623087313),(1326,2089335797133173826439968242941962),(1327,2170465435547780508135207559380998),(1328,132506990542897),(1329,11142315338119445266446),(1330,19647258394225192691040270),(1331,1445790178949693500),(1332,936862532081139847),(1333,123617277192009961460531234),(1334,8633913992245169733770),(1335,9298244486775166017692),(1336,76171218835662161023672476),(1337,1085492868750647503),(1338,9298249016216135565512),(1339,932333094467453063),(1340,1058466322848465038),(1341,963857187447775265),(1342,6368958896100940945220405467365416),(1343,132506252443855),(1345,1080943079768596527),(1346,14020088508102268911676),(1347,1998953),(1348,118211393167510),(1349,68917073721254765286482070),(1350,13577366650333239574576),(1351,8412683688093565944007),(1352,1026944424931451080),(1353,123709756711120),(1354,7084252354570109820987),(1355,133057081778350),(1356,1085485721589465289),(1357,8855301946026721869968),(1358,968389382498336903),(1359,963872585375948886),(1360,7084387452663326171179),(1361,116009685147786),(1363,648580475593957425),(1364,1507433),(1365,134156526584008),(1366,240188176272882659873069162527),(1367,4746623653796788394650044915073158),(1368,1085491219147604166),(1369,16376529096),(1370,138554707345620),(1371,720663361889640587),(1372,133603213492374),(1373,15101173920),(1374,963875879145185297),(1375,1013397337668722827),(1376,13577312604388663763017),(1377,133605361377430),(1378,309512515282083774287235506190),(1379,1715904447336759322),(1380,4612172457219889520669),(1381,1085473625753428145),(1382,10551929440923711389721),(1383,27808651491856696322809878),(1384,18136064199188913963876366),(1385,1292566082363932698),(1386,8855491084563197567006),(1387,11806479192865420607517),(1388,139104530268344),(1389,13356005721448725102666),(1390,596757829398017483857800528048),(1391,76171219020335037466517712),(1392,29319698112917294823981078),(1393,29319698112917294823981070),(1394,10551803340134145040406),(1395,133605092688019),(1396,12765709902292852490266),(1397,114363102093451),(1398,29319845736440270149648410),(1399,1139545411201630408),(1400,599211039165649095810855215197),(1401,94904624852840169098043423),(1402,29319698112943136233275424),(1403,13577312604388730871887),(1404,16617053857906804223007045228454756369),(1405,97318457368710),(1406,118211392749703),(1407,932332544376094859),(1408,86868264230945),(1409,309517654397557380915957006361),(1410,96768164479022),(1411,134156593766609),(1412,309514329630174497402702397472),(1413,309517654212968340240143351840),(1414,2398346971400487747601),(1415,11843372707404541722672),(1416,9298262528113656627335),(1417,114363102478471),(1418,309519165813032273038830600224),(1419,1085491219147604103),(1420,8265123242997524987979),(1421,118211594535112),(1422,963884683359764680),(1423,13356171399),(1424,1900713),(1425,111225344855148633803726895),(1426,101167016558760),(1427,1562802403186180128),(1428,1089990971021189321),(1429,15906644173),(1430,708167595791243854139286085654),(1431,4888625281334440787832879591809158),(1432,114363102224523),(1433,936862535235461255),(1434,118209446469678),(1435,9298240005718076661856),(1436,66498742218955219549765772),(1437,71032804631084653700833480),(1438,131957033336999),(1439,968361891486474385),(1440,3579082724901046706193),(1441,8855419053355559501905),(1442,15101173963),(1443,10551893412126692425745),(1444,100953238753930244409393231),(1445,282280554205720108030715330578),(1446,1010189298781407367250458460177),(1447,123616834470152191827386402),(1448,24181431311140196295327761),(1449,981886983818403975),(1450,34155069322960886986653713),(1451,34155069322960336895287313),(1452,133603012108435),(1453,2312442302471295236162314572079122),(1454,1058442681200550027),(1455,109412398870107956041179215),(1456,5801323809674264364125649811922976),(1457,1878069771875614780),(1458,13023964301730452537376),(1459,4612208486017445355549),(1460,1292601820317450300),(1461,309519165923766780676683456544),(1462,132505111232621),(1463,123615100291544634567647238),(1464,11806479192865420779552),(1465,114859759342597481028821024),(1466,64985297241889629805297678),(1468,70730204191756627444596936),(1469,19647258430245742634549270),(1470,34156139369251542462447686),(1471,117269494144196338226946082),(1472,12323393359143632035854),(1473,792729753094414482),(1474,1085492869622997168),(1475,968361891486376071),(1476,1445724207648178236),(1477,111225787599529900205940815),(1479,34458075581661781965504552),(1480,1581173),(1481,34155991687204313848217632),(1482,14020088509201847386163),(1483,12765709898993713274909),(1485,14020088509751939129436),(1486,129360597014753848078868506),(1487,1089990971021230278),(1488,1558361475721682970),(1489,132506990485680),(1490,1504253408134668358),(1491,1630361895557636173),(1492,29319845686869884500394006),(1493,101165741334675),(1494,34458075464564892649193490),(1495,1089990971021205705),(1496,37781330205425513064038426),(1497,11807055751474863112224),(1498,15975290227836303171606),(1499,12953551024),(1500,27808651491859996669722653),(1501,37782916796570231252451357),(1502,1089973375546343570),(1503,1085484072388919469),(1504,138554707419337),(1505,15771877406),(1506,76171219020332837369405644),(1507,12885844032),(1508,11806479192865622130720),(1509,11806479192865622065184),(1510,138554707157193),(1511,851729648801046377260975841287),(1512,100953238983591281860141130),(1513,102815478497427),(1514,2072757),(1515,1745077),(1516,1135041812513849533),(1517,16980443349),(1518,122407096840658888262115334),(1519,37782326473739374294351901),(1520,118210788909194),(1521,133605092483219),(1522,1990837),(1523,34155991763780352531103776),(1524,8892393620597372199057),(1525,1026944424931295389),(1526,1026944424058880157),(1527,11806208973589042167833),(1528,2974049),(1529,128107534762190),(1530,544757697290793402271590924428),(1531,122105197422654854925770786),(1532,29319808829438023770046493),(1533,1085463728873414798),(1534,309514329630138468605683425297),(1535,1085463729074946190),(1536,932356186829086859),(1537,932341341542989959),(1538,1085496716772638891),(1539,1080977169931051089),(1540,29319845736440270149992480),(1541,1013430876330262673),(1542,968361891486417031),(1543,869295894964723857),(1544,1085497266528559277),(1545,544755278406032920444406988938),(1546,94905289007702009469853725),(1547,96768432914478),(1548,1441255788969852960),(1549,8265082710607321956496),(1550,19647258443765338347929626),(1551,98416425255046),(1552,8633913992245169840270),(1553,16616688737389691836617105506075492358),(1554,309519165923712737481087778833),(1555,788210208669253766),(1556,118211392823431),(1557,11806208973588706598929),(1558,67707557569739948162424879),(1559,968376734960574611),(1560,968361341193633816),(1561,986376289995858059),(1562,72543814313632103021019278),(1563,936862535705018507),(1564,128107534688406),(1565,8929061896873693036687),(1566,118209513701523),(1567,96718677547955175890878481),(1568,87421308977238),(1569,1002758937318736161087940681743),(1570,8412728729037641613469),(1571,70730314890238766813405384),(1572,70427825131357038657519750),(1573,584376614251204040031361687691),(1574,14020088509751939129404),(1575,14832804024),(1576,720663362090942603),(1577,12885614656),(1578,14362869824),(1579,927828394320977935),(1580,100949475365900790123339790),(1581,13577312602188029493265),(1582,932325396946477086),(1583,12987070831177165439005),(1584,16107880560),(1585,12322934001327489499150),(1586,123159664451680),(1587,7600923336362504347663),(1588,8929021365024385925136),(1589,1089970077414260850),(1590,869293696008708198),(1591,73147133340642768407642226),(1592,68915892971992665942253714),(1593,837768498281513018),(1594,788217906391597191),(1596,8412526042313250930856),(1597,810742502202261534),(1598,309519165923762285324668370958),(1599,864790096045736000),(1600,7084337941660231131200),(1601,856720401243413320762238025787),(1602,815247750492995727),(1603,7084391984856363483200),(1604,995415378779332754),(1605,6862977020473640075402),(1606,1135041811104358579),(1607,9298172442926029996188),(1608,2398328957001978265617),(1609,623994928445985477490598428826),(1610,101716973633686),(1611,8265123232005697019962),(1612,123158188507169),(1613,12322906976431257542726),(1614,12322906976431257542670),(1615,968361891486474387),(1616,12685058214),(1617,118208708395143),(1618,968370137823658119),(1619,968361340858089606),(1620,118209446797447),(1622,968361340858146959),(1623,4543804502870635784723267415310476),(1624,968383331963191431),(1625,5111761502069282085085689812615227),(1626,510083890325488161882828259462),(1627,123158188392481),(1628,2957607),(1629,1625855543258439686),(1630,1135028616763613340),(1631,68010010295535138146623521),(1632,528181378281776867204016186337521666637856),(1633,711604477467279377),(1634,96768768532615),(1635,8892141388779454971934),(1636,129758144315562),(1637,9298249016213182513319),(1638,1008923428546789520),(1639,132506990534857),(1640,12987016787981905813536),(1641,105563720261665),(1642,8892141388778314014750),(1643,1139516821147680944),(1644,10604142622),(1645,1974441),(1646,86867928686625),(1647,1085492869623152852),(1648,16241639454),(1649,72846488427326089379168412),(1650,8634058098081557733406),(1651,12765628834750780792858),(1652,1085492868750647441),(1653,73148055835491684713087176),(1654,9298140884736309698590),(1655,8043694749126906568850),(1656,1058466322915647630),(1657,1013423729169260689),(1658,9335151509361906786461),(1659,12953469094),(1660,118208708296839),(1661,14429773959),(1662,1900737),(1663,8929192507862238527638),(1664,134704335896755),(1665,8597124086889448800398),(1666,1080981022584717456),(1667,9298212923638247186507),(1668,134702523916454),(1669,116011430264982),(1670,7932901688646181142558),(1671,1053965472469172313),(1672,1089994262777110615),(1673,1139516820946280621),(1674,96768768655499),(1675,1089973376754548902),(1676,37222278570141407825091914340938940556),(1677,1089975026021990566),(1678,968376734893326470),(1679,8634058125027780444298),(1680,1135039612953428137),(1681,118211594494136),(1682,842274297200631967),(1683,10551749296938616569873),(1684,229),(1685,1026932878649786549),(1686,12987016787981637378080),(1687,1085496714558021774),(1688,8929061897423448850567),(1689,72846340947976033335107729),(1690,14362820666),(1691,37783211921949165929889821),(1692,752189109372567687),(1693,18112759891526742782501747786997104674),(1694,139101174407344),(1695,5866771760855215292440),(1696,106115490029744),(1697,45640344301230065883283487),(1698,981899631557959818),(1699,74055635513298408805941390),(1700,8929061902373264670888),(1701,16175112368),(1702,827016490425324027076103684110),(1703,12349202567),(1704,11843372707404541820988),(1705,309519165923789313519502458912),(1706,87971601817747),(1707,579421832738865784024302960774),(1708,7896138802688328556678),(1709,7084252339176946802713),(1710,792729752087707787),(1711,101165808476307),(1712,788217906391654539),(1713,599235522865317664702025842832),(1714,134702255218834),(1715,828758549375107210),(1716,788217356098846858),(1717,127556033904821),(1718,8265069165717538734161),(1719,932341339932188702),(1720,842269349062525062),(1721,15570739350),(1722,132505044066449),(1723,564555066033151200969620537478),(1724,8412584591307564245134),(1725,1058463574069207179),(1726,932346289680801930),(1727,1990883),(1728,12765628834200420999194),(1729,13355924648408021327914),(1730,9298023757610624966720),(1731,1080969473349263407),(1732,62871780364736984255660168),(1733,68915893012529460567990439),(1734,132504104689837),(1735,963879732268687506),(1736,702630268192399451),(1737,1026923531391565992),(1738,1026919682631073959),(1739,8412526040113757872262),(1740,1135041812513841332),(1741,8929151952371149840465),(1742,106115489980585),(1743,9298249016216135639240),(1744,73147686864567117368443026),(1745,133605361377415),(1746,123615100178952994481725446),(1747,1012654900665982928595003260938),(1748,842272647530389643),(1749,8412584595155989176465),(1750,8412557571908487667847),(1751,16980287672),(1752,14027399352),(1753,1135041810500378803),(1754,846779546632274067),(1755,1657454962584387632),(1756,118209849475219),(1757,16174817449),(1758,118209849376903),(1759,102816350978078),(1760,87421308977176),(1761,1053941280395296874),(1762,1026919682631098536),(1763,927840490828922958),(1764,80273610948723),(1765,133050705985670),(1766,14630674522),(1767,981870484633411611),(1768,86446239585456102966550542),(1769,12483190842),(1770,101164868780166),(1771,101167150760104),(1772,12322888955985366671374),(1773,15704416362),(1774,16242262122),(1775,264946977058585753522872246294),(1776,1982551),(1777,8929151952371149299727),(1778,98967590600806),(1779,85771571437601),(1780,711654509138894875),(1781,963872585442344983),(1782,34155954789203220348674062),(1783,225322920576877649162462814222),(1784,810742502202146832),(1785,264946673867810079443064709137),(1786,1085495067438088337),(1787,1094502817254269129),(1788,1094495120404390089),(1789,12322780866295170981919),(1790,11806425149670160719904),(1791,54407565547911713609842749),(1792,197919140020263),(1793,123708548309137),(1794,132505379643537),(1795,827014676298697814538881425422),(1796,87421711687819),(1797,279798327561762279809043578897),(1798,86441553675605619815735313),(1799,788225053955334286),(1800,842269349196734606),(1801,122408351372412926619615298),(1802,123315045737123898500644930),(1803,50180425894263872336332128754988285986),(1804,111234162421339913628229664),(1805,12766061180315008196639),(1806,1000285777286411091199117246489),(1807,43221496398194944313212960),(1808,1008923970047057953),(1809,788217906391629969),(1810,4543774792309250200223153719959688),(1811,12987070831177367158816),(1812,932341891634380939),(1813,20771215915288153484462596383238602758),(1814,113811266068615),(1815,12322861933837510909966),(1816,986402681496125579),(1817,1085487920612253835),(1818,117570471193471488694116358),(1819,1085497267669303441),(1820,8892393618398617657520),(1821,10551893420373096783894),(1822,123708950970513),(1823,932341340804661275),(1824,13577312602188029632529),(1825,86441406191725022686732313),(1826,963817603619627037),(1827,96218677100593),(1828,86441553765684210439553055),(1829,282280555386464868729791021074),(1830,7896075762190894997590),(1831,1982678),(1832,16309035189),(1833,106390084321065885076029457),(1834,1026944424326987921),(1835,309514329630138465305336471574),(1836,12765583798204147130397),(1837,122406174417886809864421391),(1838,132506251952273),(1839,96218610016398),(1840,106115490029728),(1841,14020088509750865256508),(1842,9335156015712192569551),(1843,1139543212648169648),(1844,1085491220019667089),(1845,1139536065151434912),(1846,1292559484488859662),(1847,63145348290970494991996903881989120026),(1848,69293027771475730904177011535785713690),(1849,1445717610041507888),(1850,139104529817769),(1851,8892357563211104788625),(1852,11585037196439035723823),(1853,23878683284360327426474001),(1854,7600923328665922953231),(1855,7932942216645452226715),(1856,34156139369260889183739936),(1857,9298140877039728304144),(1858,792357796324418850233786949664),(1859,8855419025868774957083),(1860,309514329630133965006056054801),(1861,10588994084000590200861),(1862,8043708243427744768027),(1863,11141300281),(1864,792372904576340262918207832078),(1865,132504104689838),(1866,37782510941182860168790047),(1867,132506990543017),(1868,2914887322415409610766),(1869,940931148534630622182609690656),(1870,1135023666880774323),(1871,8855491110951476633678),(1872,15705227370),(1873,539769061058762446553242501160),(1874,2072790),(1875,7932901688647523549322),(1876,8043645193034236928064),(1877,16980443357),(1878,1026919682966642856),(1879,10551803340134145040398),(1880,32342344752912628957028366),(1881,8043483056850581823504),(1882,8855491099955487432747),(1883,7600896314764337471503),(1884,792726998207307791),(1885,10551974491763392094230),(1886,1094475876534681768),(1887,7084198277837396107289),(1888,981883686357368922),(1889,14362591262),(1890,133054732230734),(1891,16242032718),(1892,16241918016),(1893,10551749296938616537105),(1894,9664389136),(1895,14631485530),(1896,1135024762163830873),(1897,71636529450430093679771784),(1898,12953460905),(1899,381160117260342301880228378392609048100870),(1900,16913186940),(1901,56081603305559),(1902,6510288983),(1903,9298240005716868702286),(1904,1089975026156241062),(1905,27808651491857247890653213),(1906,264946977058585738679398121486),(1907,1794262),(1908,1794135),(1909,828761299496566952),(1910,1753275),(1911,16107069552),(1912,8929174500610688794774),(1913,9298140900131283918875),(1914,8117553796212875042955),(1915,1085481873164558512),(1916,837755300987322429),(1917,118209916354697),(1918,72845455256518530608226440),(1919,8929151952371149709393),(1920,9298212957725321977899),(1921,1089989319807320214),(1922,118209178157203),(1923,8929192507861567193222),(1924,16242311280),(1925,5801308950768048777592174132060182),(1926,16912449651),(1928,116010960486579),(1929,869298094525005998),(1930,111527207249060129654824974),(1931,279805884750195533073965260814),(1932,9298249016213316763828),(1933,1026944424797143240),(1934,109413085282471),(1935,111225787599529899735777297),(1936,1982488),(1937,8080606261020428746886),(1939,14362574876),(1940,963872581348958266),(1941,309519165923789306921090285597),(1942,87971601719431),(1943,968361891486384273),(1944,87421308977267),(1945,1067478468093370536),(1946,56220880485825171643924522),(1947,118209849327775),(1948,10551893412126692392977),(1949,15033172055),(1950,15034138720),(1951,67705712670180088998838368),(1952,113810192195719),(1953,9298140883638609731611),(1954,8043618171438351753274),(1955,716158662750658705),(1956,708174850526816272957429399599),(1957,10551803339584254976022),(1958,106115557187761),(1959,68916630900300209852629131),(1960,981870487519322139),(1961,102816350814342),(1962,12987070831177367224352),(1963,1094492921246892232),(1964,11584825526706189361181),(1965,11585118260681968443421),(1966,14508844018487257410519057),(1967,968376735900000390),(1968,9298240006266692165771),(1969,1089987120783999126),(1970,133055604818034),(1971,133049229394010),(1972,6899798441129537486876),(1973,1058460275534078091),(1974,986406526565703814),(1975,716157562231423000),(1976,1089933788496764957),(1977,14020088509750529499165),(1978,95667579043891),(1979,968370137823658123),(1980,932341340804694163),(1981,74054823978158554413744268),(1982,73148055835488382084071558),(1983,71333560175304735186067596),(1984,1085463728873414795),(1985,72846193157824270782759051),(1986,968387730009702539),(1987,132502896591017),(1988,596756015787895603983505539206),(1989,8929174493463057711238),(1990,8892357580805170086086),(1991,67706930164301650977751182),(1992,963884130113773702),(1993,8043721780623295242378),(1994,133053457334386),(1995,557138910998504083376164716682),(1996,11585361481450796834863),(1997,8634008573885262413959),(1999,7637740263871517638790),(2000,12765561280206010277919),(2001,936862535571259531),(2002,1094506666148929736),(2003,73450656270314461604733078),(2005,128106930692230),(2006,123314123386405014953541657),(2007,13577312604388730609711),(2008,309519165923708233881460408337),(2009,37783101309046414865981457),(2010,85771571175457),(2011,968361891486392462),(2012,1080943082922844193),(2014,5387097863744825860129),(2015,8559852250736550707232),(2016,76171219020324041007947980),(2017,1094498969097773234),(2018,131956228137160),(2019,70730204160229230425260170),(2021,118211594559689),(2022,116562393989269),(2024,995413729444741320),(2025,932332544376094855),(2026,309512818472836928721450778650),(2030,8855301943827094438029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ac5f685831651 0x21342a8815b126a 0x12dc7e2816a82b7 0x24d40ad85ad0b62) (w 0x1aea0adce4f04b6 0x28a4192839306ae 0x1144d043939356 0x369435c83f710ea)) (q (w 0x424086810b0a5e 0x3ce21c9c0890726 0x46461e44838212 0x345415a874d1d4e) (w 0xd74684867a8aa3 0xf541488c6a8aeb 0xd840f182f3110a 0x1bc4241834e8b1b))) (q (q (w 0x316c38987ad043a 0x7cc2f244838112 0x1aa45ec8db1073e 0x7ce4288cfd06c2) (w 0x179421085530b55 0x33f412d81f31b3a 0x14441b080f509fa 0x366c24141f390a2)) (q (w 0x69c0f182bd0fd2 0x96c4a48885176e 0x175c1b088f3109a 0x33f45f981f31136) (w 0x1fa21cfce4f02b6 0x1aa42c684951e2e 0x226c044839f0676 0x21442eb8bf303e6)))) (q (q (q (w 0x96c4a4836119fa 0x24fc0ad88f3109a 0x1a1468b41f39c9e 0x36c453a8b3d0cce) (w 0xe7e33e867b126a 0x120e20e8553173d 0x14441cf85ab0cd6 0x96c33d867d17e6)) (q (w 0x2fca2c6ce4f02b6 0x19ac1f6815b0906 0x1682241c25b1c9e 0x24d424186770d42) (w 0x1fa40848e0a8907 0x2e4a301c4cb133a 0x1f416b83c70506 0x2aac28884c50fd2))) (q (q (w 0x16ac24a86031636 0xd4c40681b30906 0x393c0f988cd0b1a 0x21340ad88f3127e) (w 0x56e12d8949126a 0xc427e81671779 0x5ac282840901e6 0x24d44ce8aab0a22)) (q (w 0x47c296852f04b6 0x25920f9ce4f02b6 0x19f416b8b4906a6 0x23343f48d9b11e6) (w 0x76c0ec8a891872 0x16c43358555034e 0x47c29681f30b56 0x56c12d89491c9e))))) (q (q (q (q (w 0x7ce26c871e82b7 0x65212dc08f0921 0x255c50482839702 0x92c7698c6a8907) (w 0x14bc288867b06ba 0x3d3c54b44d98a5a 0x464127874d1c4a 0xfd426c811f0242)) (q (w 0x177c31a815b126a 0x15d226cc6370bc2 0x266c6de45559336 0x324635835d049e) (w 0x18d426c84750c2e 0x11d631b85e10bbe 0x36e226cc18b03d1 0x36e40fa458d861e))) (q (q (w 0x2954199808d0c07 0x19ae1ae85750cf6 0x136234bc1191469 0x13c7e88bf30a26) (w 0x1a5c656874d011e 0x31ac5df8299176e 0x11d405d86f50cd6 0x18d431b85df0bc2)) (q (w 0xb1c46644d982b6 0x1a840c5466b8dde 0x19dc19b882b0d46 0x30e407980e9035e) (w 0x1a5c204852d122a 0x2f8424e811913ea 0x154442688f30e9a 0x1bd404b809b011a)))) (q (q (q (w 0x248c49a80790176 0xa3406440bb82b6 0x3d41ae824b18d6 0x1d345f081190a5a) (w 0x1554212867c8497 0x12c63580c906ba 0xae467d824b04c6 0x252405d8e5f056e)) (q (w 0x19ac0bf80bb89b2 0x2452125c4d91292 0xd1477d428d93ea 0x98c03282b30192) (w 0x7a219bc35d18d6 0x1d7a212c0c900de 0x14b226cc5030a3a 0x135c28e8905023e))) (q (q (w 0x1d345758f848a07 0x3444482451d8d86 0x169424a8eff0a3a 0x140c2a489cb0efe) (w 0x1546058815b1246 0x1e8c2d284610c4d 0x34422aac4a30efe 0x48457e46a982b6)) (q (w 0x1d7e59e867c8e27 0x36645594965869e 0x25dc18689a18d0a 0x100c2968713053e) (w 0x213404488f30a5e 0x1c4c14f852d1f16 0x2846426808911e6 0xa8c2e68b151ec9)))))) (q (q (q (q (q (w 0x111c251805b04a2 0x24544f7867300c6 0x257c71a8b6f1056 0x21ec46f89331e96) (w 0x1ec3f4808500f2 0x64409a808911e6 0x1bbc46681bb0212 0x2452339c15b1246)) (q (w 0x16942b18a818d22 0x248c25187ab136e 0x1a044a24a9782b6 0x18042fe894d154b) (w 0x248c2518a970c4e 0x5145404a9782b6 0x22d454b89ef0d5a 0x4640c8874d0ce6))) (q (q (w 0x255c4b58a110212 0x6ec43d88df1266 0x56c49186ef119a 0x204042880d0c42) (w 0x213404488f30e26 0x2aa43124673920a 0xd541ab8207050e 0x26146fe874306a6)) (q (w 0x24cc39987a30aaa 0x1bbc466887b11be 0x2912508c15b1246 0x27bc39c8e010946) (w 0x10435683c70f1a 0xa94085810d024e 0x19cc0ca82a70326 0x2034508895712d6)))) (q (q (q (w 0x1aa443d88df1266 0x213437788cd0376 0x25ea3c6c15b1246 0x25ee33e867b0bbe) (w 0x158c2a384550b49 0x22424b84829423 0x13941fa840311e6 0x272c4db8a11122a)) (q (w 0xd4c1e387330e76 0x6ec49a845312f6 0x56c49186ef119a 0x291629684d70a5e) (w 0x1a5447983930af5 0x6ec43d8bc10806 0x56c49186ef119a 0x24cc522874b0a5e))) (q (q (w 0x22423f457b91be 0x1b630b806c952f 0x10f47c486911875 0x139414f857b07ea) (w 0x27d438989350a5a 0x1b3c3c4457b922a 0x15ec3f485a500f6 0x24544fa874d1c66)) (q (w 0x248c37788cd0376 0x1e344a4815b101a 0x1aa44828713109a 0x1cf474783c68af7) (w 0x248c0dd85a50f12 0x19d45194aab82b6 0x18541d786ab0a22 0x25341a7835d18d6))))) (q (q (q (q (w 0x157c2b385651056 0x28dc201857b1556 0x282454b88f30e26 0x248c37788cd053e) (w 0xfdc2968cdb02b6 0x24143c689490a5e 0x31aa2bdc6a9109a 0x1aec4a6866704ee)) (q (w 0xd541ab8a6b0cf6 0x24cc1e383c506a6 0x18543184a3390f6 0x2aae24a86751b32) (w 0x12bc05886831e91 0x185467a882b0726 0x255c43d88df1266 0x6ec66d8a330e66))) (q (q (w 0x248c37788cd109a 0x252433b85df02b6 0x43412c86ac8727 0x1ec64882a50216) (w 0x12042f482a495fb 0x181c57e84af0112 0x2aac1c9894d065a 0xd4c1ae8c6b04ee)) (q (w 0x1efc2cf8f1d069e 0x1cd44b58a090af6 0x1e7c3ae8a330e66 0x1d0c4f786f70e96) (w 0x14b429783f7148a 0x1bbc46681bb10f6 0x203466d8923109a 0x241414f878d1292)))) (q (q (q (w 0x24cc46f815b0d52 0x23cc26084748727 0x1fa403c808905e2 0xd746488a2918d6) (w 0x1bbc46681bb06a6 0x12be084815b1246 0xbc41fa866918d5 0x13042478e250882)) (q (w 0x24d403c808911e6 0xbc4712457b909a 0x19a4260808f18d6 0x114c4bd83f517e6) (w 0x255c3998a330e96 0x24cc49a857b032a 0x1bbc46681bb11be 0x336c0ad8923109a))) (q (q (w 0x19f42ef867b101a 0x2e45198b4c8c0f 0x1bb44ab86cd0e66 0x1ec64881950256) (w 0x19f412786070fd2 0x48408c874d095e 0x23340dd83930212 0x336c491884d0dde)) (q (w 0x24143c68949101a 0x24cc46f815b0d52 0x125c2b185a48727 0x1dbc519853e8c0f) (w 0x237c49983e90e96 0x31ac16f8a2e8a7f 0x19a4588874d17e6 0x25345e588b50e02))))))) (q (q (q (q (q (q (w 0x114c4bd83f50cca 0x19f433d85df0a7e 0x241449a83c706a6 0x1dbc5e786ac8a7f) (w 0x10d450883e913de 0x1a3c3488945122a 0x248c43d88df1266 0x14b426b884d02b6)) (q (w 0xfa608486a9120a 0x24d43898b2f0e99 0x2f04204443593ea 0x1a0c2ac84350456) (w 0x22d47b1898f122a 0x2414296852f07d2 0x65406b81090d52 0x56c49181bb0326))) (q (q (w 0x272c4db83e9909a 0x14fc399873b12ae 0x21340ad89230376 0x10d61c9817f0d52) (w 0xea414c80bf0c69 0xf5463580bf8f4e 0x214450182e90676 0x56c21a88cd06c2)) (q (w 0x2e221ac39302fe 0x1bc7bf453f895a 0x369445a882b0746 0x11844f7874b1c6a) (w 0x24cc2d286270bf2 0x56c491887b11be 0x384445a446185ba 0x23cc4f7809b1c6a)))) (q (q (q (w 0x1fa4230849d0946 0x1b344db81930a7e 0x43409289571486 0x203439987390e76) (w 0xd741e38a2918d6 0x21ec46f893306a6 0x4960ad89230376 0x19f2230c35714d5)) (q (w 0x26c24884030bca 0x241424a849d11e6 0x14fe0ad89231292 0x290c2aa8d3b0c4d) (w 0x1bb44ab835506ae 0x6ec0ca8a291356 0x49c5548b928ebb 0x21ec46f89330eba))) (q (q (w 0x4940ad89230376 0xe4c0bf84351292 0x14fc3f4476f909a 0x56c491876f095a) (w 0x10d44a481250d52 0x2034426839302fe 0xccc6898c6a824b 0x5fc1a7834b14b2)) (q (w 0xf5229fc3610dde 0x12b43f48c690176 0x1bb45218629092a 0x6d429f8109032a) (w 0x248c377817f101a 0x21441b0862102b6 0x393c4668cfd0bae 0x335c3958c6a836b))))) (q (q (q (q (w 0x1dbe377817f1a26 0x3c646cc8a2f17e5 0x4643a68c6f0ede 0xd84377817f0242) (w 0x14fa3b7ccfd10a2 0x1bbc0bf834f044e 0x21443b7853f86c2 0x1f424888f28edf)) (q (w 0xaf463482af036a 0x2cf45db839f083a 0x8442ba833b06ca 0x14fc08f884d0ede) (w 0xd8431086ef02fe 0x393c4668cfd10a2 0xd9619d8850836b 0x2edc6dd828b18d6))) (q (q (w 0x5fc0da894905d2 0x7d21cfc8cd0dde 0x36e408f81e71f02 0xf541d2832f0696) (w 0x1a7229fc22b05d2 0x16943c087bf1722 0x20ac31a8f71092a 0x14fc63583a90532)) (q (w 0x393c0d38ee1073e 0xf544a68381073a 0xd843538dbb176e 0x5fc0da894905d2) (w 0x56c49188cd0dde 0x349408f8cfe836b 0xe7e07a852c873b 0xc6451786911ef9)))) (q (q (q (w 0x8ac1a5839f03ea 0x35940c2453f9c9e 0x157c7b8867b1056 0x1dfc77f81eb0b4a) (w 0x255c7c080a1008e 0x4640ca81f51706 0x21340dd853f0212 0xeec0ad8923073a)) (q (w 0x1e41158e4f036a 0x2be421a439d856e 0x16941fd853b08ae 0x1dfc717847f0b4e) (w 0x203437689570eae 0x237c4998109032a 0x6d40ad892310f6 0x19ea21ac84d127e))) (q (q (w 0x1dbe1a5853f8666 0x264c77f88f3086a 0x32147c080a10fd2 0xeec0ad892303ea) (w 0x1e41158227036a 0x16341ce831b056e 0x25e21cece4f073a 0x3e475d478d936e)) (q (w 0x62c4158f710276 0x19a44a683f510b6 0x177c19d8667067a 0xd2c084867d0cf6) (w 0x265c42681bb0a7e 0x9ac0258055116a 0x248c49a858d03ea 0x8ac72781b502b6)))))) (q (q (q (q (q (w 0xe7a025c39d0562 0x31ac13181f50232 0x89c115839d0096 0x4643a6404b9c9e) (w 0x34541a78d4f01f3 0x12e727804b0572 0x1dfc05c812b0b4d 0x255c16b8e0b0d9a)) (q (w 0x1fa477f88f30dda 0x1e404680a1032a 0x4ae0da815b1246 0xe765d285cf174d) (w 0xe747d68b4f13b1 0x1e543ab877f0b4a 0x14ec37486ed12ae 0x172c57b439d893a))) (q (q (w 0x1f143ac87a308f6 0x17f421685f10f32 0x6440438b6f0e96 0x14f424e839d032a) (w 0x151433e439d8a76 0x24cc1ce88f3085b 0x56c491887b11be 0x9444a4893f036a)) (q (w 0x10b21cec31b00b2 0x345411382b700b2 0x4643a689490256 0x6d41dd8cd30242) (w 0x2134406815b1246 0x12c0848e4f023e 0xdb41c48f648f3f 0x21c004871b0616)))) (q (q (q (w 0x1bc43608915032a 0x2b843c4814b0286 0x1e7c479849d12da 0x2514635831b073a) (w 0x9ac1378263116a 0x345411382b704a2 0x4ac01c887b11be 0x334c09081190e9a)) (q (w 0x56c49181b50776 0x393c08f884d101a 0x4ae02589490212 0xd2c137c53f0631) (w 0x29621cec0110256 0x12c1ce879f8d0a 0x12e095834f0696 0x8ac025839f03e9))) (q (q (w 0x12e095834f1c9e 0x26f2095ccff1c9d 0x2bac41584950ace 0x1d3448a8f7d02a2) (w 0x265c45a8bab1eda 0x8ac1578e4f1a3a 0x6d40ad8923069e 0x47c727439d857a)) (q (w 0xe76025839d073f 0xd2415d826b04dd 0xc0a137c0a10022 0x16c24782930182) (w 0x3c8c594875e8183 0x2c0da83bb0182 0x89c72780a10022 0x34aa060c04b0556))))) (q (q (q (q (w 0x24d479184411652 0x19f23afc0110016 0x1d7c24788cd9a06 0x89c05082df18d6) (w 0x12c727826f0556 0x30402b842c8ebf 0x15e13782270ebe 0x393c060c12101f1)) (q (w 0x3b5a02bc05701f3 0x1adc363826f81a2 0x21c14385d9040e 0x189c314832506ae) (w 0xf141e381951e72 0x1cf437886db1486 0x2b844b687890f06 0x19ea216c49d0376))) (q (q (w 0x20ac031818b067a 0x6441c08173026a 0x1cf43788c6b078a 0x1fa43d6855f05ba) (w 0x92403e86290a62 0x14f433e875d0bae 0x24cc24e842d0a76 0x12c15e887b11be)) (q (w 0x248c0da884d0376 0x203401c88f302b6 0xe74084805701f2 0xc6c21a433d927e) (w 0x1fa477f8c6b00fa 0x252417582df05ca 0x12c02b88f3067a 0x6d41ce884d0376)))) (q (q (q (w 0x31aa02bc15b1246 0x89c1a582df0a7e 0xcf602b804b069e 0x224a216c0570edd) (w 0x1ce439d8a43136e 0x443cf8318886b 0xcf41a7842d0696 0x7ac0c1453180ae)) (q (w 0x1c0407880e7144a 0x10d41e2853103ea 0xa4414987e9095a 0x25242168c6b05ba) (w 0x89c1158e4f067a 0x6ec02b834f0696 0x12c15e839d109a 0x6d41dd815b1246))) (q (q (w 0xd047b1852c8097 0x15e727804b0686 0x267a073c0f906a1 0x185431a852f0d2e) (w 0x30e42f2418385be 0x28944368e58867b 0x28045188de91056 0x31ac49a840907ea)) (q (w 0x20340e6836306ba 0x22d40da815b1246 0xe7602583450456 0x2ec51982d70fd1) (w 0x1d6c0c38fad0e7a 0x326c4158af50ac6 0x12741af843105f2 0xe744ce840311e6)))))))) (q (q (q (q (q (q (q (w 0x3cc07486770d42 0x1c5429683f709ae 0x73446f89330a5e 0x6d40ad8923101a) (w 0x1a044a28949116a 0x60c19e8683122a 0x24d41ae8c6b0456 0x12c1b183451c9e)) (q (w 0x3cc074818a8177 0x157c7b8852d1056 0x1cec25689b70b4a 0xb7414983c70fd2) (w 0x7341a980bb057a 0x6d40ad8923101a 0xd1472781831292 0xd8c1ae8c6b0456))) (q (q (w 0x8ac0fa89350096 0xcf202bc05701ce 0x1a8c24a86770c6a 0xa440e68f710b4a) (w 0x31ac1d7882b0532 0x1cec4db836306ba 0xd4c40683810b2a 0x6d40ad89230096)) (q (w 0x12c02b83451c9e 0x15c148828b056a 0x12c1b1835d18d6 0x145c41540578d0a) (w 0x11c77f81eb035e 0x56c4918079011a 0x12c1ae81b50776 0x13f205dc84d0022)))) (q (q (q (w 0xb7c1a2852d0e2a 0x31ac15b82bb1c9e 0x1a0c025836306ba 0x13c04e80ba81d3) (w 0x1a0c48a80e90142 0x31ac02b82630022 0x2ee025836306ba 0x28404e8a3d1099)) (q (w 0x1a0434180e9128a 0x31ac1318011036a 0x20ac025836306ba 0x31ac02b80bb075e) (w 0x15e025836306ba 0x2d405989970249 0x5dc0bd813500c2 0x3eb43d786cb0202))) (q (q (w 0x26dc34f85a508ba 0x1cd439d86e10f7e 0x2b5c29e853b14a6 0x24cc1cb81290aee) (w 0x56c49181cd11be 0x2ffc4a440b3836a 0xb7419b40b5895a 0x248c24a80b50fd2)) (q (w 0x31ac1318e4f02b6 0x2ee025836306ba 0xacc08382910315 0x14bc295834509ca) (w 0x57403482630022 0x10241f686f281d3 0x57402d844701d2 0x16942af8565122a))))) (q (q (q (q (w 0x56c49181cd126a 0x20ac034800b036a 0xe41318e4f0166 0x203413b8057129a) (w 0xd8c1ae8c6b06a6 0xf1a059c0bb0096 0x1e2439e80bb9c8e 0x20340e683530166)) (q (w 0x98c0da815b1246 0x12c1b1835d18d6 0xf0c6ff882a8167 0x248c40681cd15ae) (w 0x38aa074c1b502b6 0x1694085810d0a7a 0x255c4db8f390b4e 0x213407487330e76))) (q (q (w 0x1fa40f588f31dfe 0x2840278047013a 0x4401c80b3011a 0xeec43d88df1266) (w 0x20340e6835d06a6 0x6d40ad89230096 0x1ae2059c057129a 0x14f470a80e98216)) (q (w 0x16940c981950086 0x3bfc426847d0b4e 0x29c051809311e6 0x21ec46f89330032) (w 0x6d40ad8923039a 0x1ccc504895700f2 0x2522049c73b136e 0x14ec09283e905ae)))) (q (q (q (w 0x6d40ad89230a7a 0x255c025880d06c6 0x1cec4db87331396 0xb7c34b8bbe8203) (w 0x25b42cd84951292 0x65408789050202 0xd8c1ae8c6b109a 0x248c025880d039a)) (q (w 0x255c03c81b502b6 0x1d3439d89b70e66 0x2d2448241018fd2 0x23cc77f85a71a22) (w 0x7340808f79022a 0x6d40ad8923101a 0x1cec4db87331412 0x10c35c41258e9a))) (q (q (w 0x5ee2d2847d1c2a 0x125c4a48b6d0659 0x5ec24a859f093a 0x21ec46f89330a7a) (w 0x56c491880d039a 0x5ee02b894d036a 0x5ec2d185650519 0x21340c98195021a)) (q (w 0x25c16e8e4f11e6 0xd8c1ae8c6b0136 0x6d40ad8923039a 0x1ccc504895700f2) (w 0x1cec4db87350f7e 0x2534049874d019e 0x2cc025880d00ae 0x3bfc52385a4819f)))))) (q (q (q (q (q (w 0x494054814f02c2 0x24c3a680cf0202 0x20340e6873b136e 0x25340da815b1246) (w 0x55a049c0b300ae 0xa415a40cf8626 0xe0413080cf0e9a 0xf0c15e882b116a)) (q (w 0x24c1e38ad71792 0xd8c1ae8c6b06a6 0x248c025880d039a 0x15c4a681b502b6) (w 0x3bfc58740938166 0xb7c16e83c71292 0xadc6018945057a 0x31ac1a9826104da))) (q (q (w 0x20340e6836306ba 0x6d40ad89230096 0x8ac0498057129a 0xd7418c80e6819f) (w 0x33c3a6822b0096 0x2512059c0b30e9a 0x394c54689150d1a 0xaf416e87e9016a)) (q (w 0xd8c1ae8c6b056e 0x248c025880d039a 0x15c4a681b502b6 0x26dc39c8a430126) (w 0x2ffc4a480bb0e76 0xd8c1ae8c6b06a6 0x248c025880d039a 0x2d604981b502b6)))) (q (q (q (w 0x265c426814b0519 0x1c8c1b881351c9e 0x22d41c48bc90e66 0x2cc05a825104c2) (w 0xd4c02b894d0126 0x7341b1835d18d6 0x56c491804b101a 0x914395404b836a)) (q (w 0x21346698a2880af 0x56c4918109023e 0x652049c1b50776 0x2d603d80b39cda) (w 0x2ee144857518d5 0x91468b83790691 0x3e205dc0bb0422 0x11fc479405180a2))) (q (q (w 0x24d42ba8f32819f 0x125426080ce81cf 0x174c66d80e70c6a 0x19ac3f48949127e) (w 0x1c3c3ab82a5058a 0x6d40ca89870dda 0x944084804b1136 0x176431440bb8176)) (q (w 0x26dc3bf87ab0ce6 0x12c44d866b0ce2 0x169c29e8392819f 0x19ac28080cf819e) (w 0x130425a894907ea 0x20345988955092a 0x24fc72780c100b2 0x1fa40ad8923126a))))) (q (q (q (q (w 0x226c04488f300f6 0x48a073c84d0096 0x2ea07cc00b0022 0xe7c426805101ce) (w 0x261c03c80e680a3 0x14410e839f109a 0x944084804b1136 0x2ee0e6880c80a3)) (q (w 0x39e0da815b1246 0xe7c426405180a2 0x4961ab880c8203 0x24fa0abc2330545) (w 0xfd43358501019e 0x130425d84b51292 0x56c4918935092a 0x23cc406818f01ce))) (q (q (w 0x404025889b0112 0x14f429d8392819f 0x12c44d815b1246 0xdac09b852282f7) (w 0x2a34192803d04f6 0x290c1e383c50546 0x17342ed873d13c6 0x2b8428387890f06)) (q (w 0x9bc72d403d8b4e 0x22d209bc0850d8e 0xe141ca81839f2a 0xc941ab8137040e) (w 0x1b6c1e383c50322 0x237c499873d0de2 0x12c44d81b510f6 0x5ec05880e70212)))) (q (q (q (w 0x4de080818f101a 0x94c2ff885f0bdd 0x2f747098f6684a7 0x9be43d88df1266) (w 0x34628680d10e81 0xa264c28737025d 0x34414483551c39 0x21ec46f893304de)) (q (w 0x30401c8109036a 0x4dc3c485a3010a 0x12c44d866b02f6 0x4040c78e4f101a) (w 0x346073815b1246 0x1d0c01a80ff0259 0xd5c10386c71cb6 0x1b6439983c706aa))) (q (q (w 0x3440c886eb12ae 0x4dc3cd87ad04a6 0x5ec01e84a70946 0x21ec46f89330cd6) (w 0x4240da815b1246 0x2034058818f01ce 0x33c7b58945010a 0x2244798e4f0182)) (q (w 0xf6080804b1136 0x15ec15e84af0cf5 0x35d459480371c4a 0x24fc01e89491c66) (w 0x63c0da83bb02b6 0x23cc03c81210182 0x404025889b0112 0x2fda01ec0cf1c9e))))))) (q (q (q (q (q (q (w 0x3d9a067c12f0656 0x1dfc2d185610ade 0x42401e819512ae 0x39c0ad89230202) (w 0x26ac13d80b281a3 0xd541ab8bf7040e 0x24c06783c281ff 0x6d443d893301fe)) (q (w 0x393c406804b1136 0x255c39986eb0db2 0x39c084803d032a 0x19944a640938202) (w 0x11042b283f50cf6 0xd4c719848f122a 0x23cc0988949011e 0x103424c8417094e))) (q (q (w 0x116c06880930e86 0x24d42d385a3092a 0x56c49188df1266 0x1b64727880d0182) (w 0x6544ab877f0dd6 0x4040738109007a 0x253470a869c8127 0x195422983f50cca)) (q (w 0x19ec35d87430bbe 0xd5407f83bd0cfa 0x237c499893506a6 0x65437487bf10f6) (w 0x14f40738109007a 0xb040ad89230a76 0x19ac4a481b5057e 0x63c406809302f6)))) (q (q (q (w 0x33e025889b0202 0x23c31b824f1c49 0x248c24a849711e6 0x3460da83bb02b6) (w 0x245423e8e3311e5 0x3442d2856308ae 0x484060815b1246 0x255c3bf86ed0eae)) (q (w 0x39c084803d032a 0x5ec3358949057a 0x63c727880d0126 0x346025889b0202) (w 0x31ac30a80650539 0x1aec535831b129a 0xf0c1c080d11f5a 0xafc4a48cdb019e))) (q (q (w 0x5ec15e866b0582 0x6544ab87330126 0x393c060880d007a 0x248c43d88df1266) (w 0x12c44d81b502b6 0x63c02880e70212 0x1a0c48a403d8202 0x1d2c4a680518ac2)) (q (w 0x169c2d184a91c26 0x248c46f880d02f6 0x81c35d818f02b6 0x32444d48233064a) (w 0xb1405a827b10f6 0x1dfc49981b5161a 0x1fa403d819512ae 0x424025889b007a))))) (q (q (q (q (w 0x169a049c10101ce 0xf941f384a50726 0x6544ab877f0126 0xf43f482c500f6) (w 0x4240738101031e 0x226c0da815b1246 0x8cc611403d8096 0xa9406b8041003a)) (q (w 0x278c0ca8193054e 0xd62049c3250de2 0x1b4435687210216 0x21ec46f89330d6a) (w 0x9ec41882a28183 0x33e01e804b1136 0x6d439e8125078d 0x39e54088b481a3))) (q (q (w 0x2b8407fce3517ba 0x34406086b5040e 0x24c0428081019e 0xf1c1e28353064a) (w 0x6d443d88df1266 0x278c39e804b1136 0x56c49185a70f12 0x1d3404784748203)) (q (w 0xaf472784071ebe 0x226c16287e90982 0x332096c1b50096 0x101c1258df5049e) (w 0x1fa426082bd1c9e 0x6d4025889b058a 0x24544fa8e4e825f 0x254047898f0e9a)))) (q (q (q (w 0x4b445a812f00f2 0xb143f4815b1246 0x4c60da804b1136 0xcac09984110069) (w 0x1b5c08983550786 0x1ab400486c516fe 0x35c292801f0086 0x38ec54b847d0326)) (q (w 0xb0409888f30112 0x1b6c5048101058a 0x1e243bf873d0de2 0x21ec46f89330b4e) (w 0x226c0da815b1246 0xe440c1401f8096 0x120201ac1b50706 0x38542e985a31416))) (q (q (w 0x10c1548523044a 0x38d435b80410272 0x38ec06b89e30112 0x10e37d86bb0de2) (w 0x2dfc021810d1019 0x24cc1e1803517ee 0x7c24c887b11be 0xafc160815b1246)) (q (w 0x226c3788e3b036a 0xaa201ac8f30096 0x43435b80411062 0x2fdc368872106b2) (w 0xf443d88df1266 0x12c44d82bf0582 0x10e0da835301ae 0x10c080c3551019)))))) (q (q (q (q (q (w 0x278c3788e3b006a 0x12c44d8089036a 0x4040da403591e6 0x40601e834e8087) (w 0x22d4415806f1b59 0x2dfc35d8e350ae2 0x6401480c90086 0xd4c0808a370046)) (q (w 0x21ec46f8933126a 0xafc160815b1246 0xaf40da804b1136 0x2f5c1fa40198bc2) (w 0x1bc038804398d6 0x28dc01180290192 0x322011c04b126a 0x14bc20480250056))) (q (q (w 0x4041ae8c6b00de 0xf0c0b9882b0046 0x6d42ef85e10032 0x18dc15e8e4f007a) (w 0xd43c485a3057a 0x23cc24c8eff092a 0x660ad8923003e 0x92c14d82990311)) (q (w 0xaf472785e118d6 0x20ac18d8a610c6e 0x24cc70a8c5f0d76 0xafc160887b11be) (w 0x157c0da804b1136 0xaf40ad89230b46 0x185430980428047 0x177c2f08635004b)))) (q (q (q (w 0x26dc011894d0c6e 0x24d409a80190e76 0x23cc24c8eff092a 0xaf40ad8923003e) (w 0x177c49a80248033 0x29ac74d40238bc2 0x2534012ce150d76 0x237c49985f90046)) (q (w 0x6d40ad892310f6 0x226c15f82c10c6a 0x248c2d181b50096 0x31aa011c2bd02b6) (w 0x944a6861519b6 0x8c31c85f91ae6 0x1efc399877f0b46 0x640c986e912ae))) (q (q (w 0x24cc15e82c1057e 0xf40da887b11be 0x12c44d8089092a 0x248c00f88f30932) (w 0x1443a5401982b6 0xc940ad89230d76 0x21ec0da83c7078a 0x6d2011c93311be)) (q (w 0x1a1445a4025824a 0xf140128023070a 0x532011c1b5078e 0x1b7c3a585710ac2) (w 0x7402080090d72 0xa9c152899101ae 0x255c4b58e3b0326 0x18344a280230e66))))) (q (q (q (q (w 0x248c43d88df1266 0x12c44d808902b6 0x7402086b88047 0x64c15382a501ae) (w 0x2244ab896b1c76 0xd60928a6a804b 0x9439983c7078a 0x24cc011894d1c2a)) (q (w 0x226c0da887b11be 0x23cc24b84990096 0x640ad8923003e 0x21ec49980348047) (w 0xd60da83c7078a 0xd2c73b830f142d 0x10e35586850c6a 0x10c4a680351c29))) (q (q (w 0xf1c1e283530702 0x248c46f8933126a 0x157c01e81b502b6 0x1b744c88aa4806b) (w 0x740208561129a 0x1d2c2b88e1501ae 0x38ec0c982a7054a 0x1ccc4ab896b004a)) (q (w 0x237c4998023006a 0x22477f849510f6 0x125c24c804b1136 0x56c491801f11e6) (w 0x24c1e3401d8032 0x168c4ee87890e7a 0x23cc0448019003a 0x248c43d88df1266)))) (q (q (q (w 0x12c44d81b502b6 0x81c07f81908033 0x20406880c10d6a 0xc9404980cf010a) (w 0x4c44ee83c706a6 0x1e2439e89e30de2 0x21ec46f89330b46 0x226c0da815b1246)) (q (w 0x3c1a00ec0190096 0xf402586850d86 0x2f2c07340239c9e 0x248c011894d0aca) (w 0x7c24a81b502b6 0xd6426801d0032 0x25140068f751cf1 0x22d41c4868d1b42))) (q (q (w 0x248c2b289150d22 0x12c44d81b502b6 0x3042020c723007a 0x8c4a640438c2a) (w 0x125401a87330082 0x213400e8019003e 0x393c0968f06803b 0xb1409787e9012a)) (q (w 0x226c0da8019003a 0x66426803d0096 0x20340bd812d1de1 0xf4025852f0a5a) (w 0x7600c86a9120a 0x18da00fc4250199 0x1bd420480238bbe 0xd74635841f003e))))))))) (q (q (q (q (q (q (q (q (w 0x56c2978f1d069e 0xaf466d803d0776 0x12c44d82c50fd2 0x743548905036a) (w 0x5ec406401f8032 0x7e00c801f006b 0x13943bf8e271229 0x56c491852d0906)) (q (w 0x12c44d8089007a 0x33d40d7882a8083 0xd743418c6b122a 0x248c332867b160e) (w 0x14666d849502b6 0x33a402880411299 0xd416287e9099a 0x23cc044801f092a))) (q (q (w 0x643548905003a 0x226c0da8935109a 0x1dc456b40198096 0x74409a882b0a92) (w 0x6d46568f2f034a 0x56c4918565007a 0x1414243851c803f 0x154409a8035932e)) (q (w 0xd4c2b2801f0fd2 0x1a5c272897b122a 0x24d4727852f0a5a 0x140c01e815b1246) (w 0x7e1f883ed0032 0x3bc439f869109f9 0x7c727852f0a5a 0x3bc200fc03d0096)))) (q (q (q (w 0x393c297852d0d0a 0x2534020c03d0096 0x54c01a401f803e 0xd3c1a981291056) (w 0x14b478e8ef10e7e 0x393c66d8bc10a5e 0x56c4918041129a 0x6401e804b036a)) (q (w 0x8ec2dd4019803e 0xd60ab8e16803f 0xd7429689a11de1 0x393c297840312ca) (w 0x10600c804b007a 0x1cf41e380930789 0x1cf44f18e9080a3 0x107459e834e80df))) (q (q (w 0x1822038c52f0cfa 0x21342f4853b15e2 0x2c8c2d380791bc6 0x293c1518953152e) (w 0x25ac5048a43136e 0x1cec2ec85cd04ee 0x2e4c63587330e72 0xd741b189851372)) (q (w 0x14bc1fb807106a6 0x226c33581b511be 0x104479849d127e 0x393c40689491246) (w 0x56c025803d0032 0x56c49181b50176 0xf604e8bfe8033 0x2faa020c0111ab9))))) (q (q (q (q (w 0x2832025c5ad1c06 0xe5c6fe4071893a 0x2ee2318f928127 0x25da060c5650a8d) (w 0x285462c40cd8f82 0x3460d887f6819f 0x692073ca510925 0x30c26a40ff86fa)) (q (w 0x47473f834e8203 0x4965f88b5e8227 0x203a094c07d0fcd 0xa9c0bf412d8366) (w 0x4c0078d76825f 0x3562099cd2f0263 0x9c413a800b0142 0x4e609a8548826f))) (q (q (w 0x5362f082450c6d 0x18dc30985df16f1 0x311a0abce670c6a 0x18b433a86ab0d02) (w 0x1c920abc1570bbe 0x28402d415b80f2 0x5ce2238aeb1662 0x5ee143827f06e1)) (q (w 0x39aa0c1c1b31c85 0x39aa0dac1d91c06 0x33ac27b423b9382 0x33d43328e048497) (w 0x287c4c6424f8c2a 0x125423e42538296 0x1bb42af87570b56 0x9be21881931dca)))) (q (q (q (w 0x379213fcb070d55 0x199c144cc6b0cda 0x19f433b8615029a 0x31aa0a6ca130c62) (w 0x379433f828d8cda 0x5342f086150537 0x5342f0829a853b 0x123c4cb8a1c8537)) (q (w 0x11da152c09f15d6 0x19941fa84410d42 0x28fc4ab8d2685f3 0x19b439988470fc6) (w 0xd4c140801d078e 0xbe433d8cf50d0a 0x5fc14982f1057a 0xa9431a867f05be))) (q (q (w 0x177c14e829b0416 0x19fc76485c3029a 0x1cfc44a8156803b 0x19fc34286831a2e) (w 0x53400e863515f6 0x18d414d804305be 0x1b0c727401d853a 0x765ea867f003a)) (q (w 0x248a021c09f1c61 0x16940a6c91d0cda 0x3b220abc73b136e 0x19fc0ab82818786) (w 0x130425e8993092a 0xa22149c381003a 0x1a141d8429b875e 0x85c6d78a72853b)))))) (q (q (q (q (q (w 0xd4c4f9829b053a 0x208a149c01d0526 0xa6e46088a91026 0x3b24512866d1445) (w 0x19ec0ab83530502 0x29cc33f86650d0a 0x12f44c98495042e 0xe1c5d941578982)) (q (w 0x1cf43428c73051a 0x246c41285a50f12 0x12540ab8c7f1bca 0x55e26084bd1326) (w 0x29cc2c9866504fd 0xa4c0ab8d290972 0x55e5ea8cdb003a 0x25da140c5c71cc9))) (q (q (w 0x1e4182871317fe 0x37441b78e4f0212 0x373c4ab87231042 0xa6c1e18ea8851b) (w 0xa2c1c0828c8527 0x21042b3883e851b 0xa4c399828d1022 0x1a1414483af192e)) (q (w 0x264c66d86830cfe 0xd4c1c084c1097a 0xa0413f867b066a 0x55e00e81570abe) (w 0x9fe6f3885d1181 0x31e41a28cf51f1d 0x3f1a144c0a90572 0xa3652a80310016)))) (q (q (q (w 0xa4e006811b1779 0x113c3578697194d 0x7b47c881a08537 0x4c11f8cf5023e) (w 0xa34149829b0022 0x19ec1ae867719b6 0x278467a81ec851b 0xe7c0668c3b0f9a)) (q (w 0x29cc144828d014a 0x12cc25c84bd0982 0x19fc34186810d0a 0x18bc5838cdb1a52) (w 0xa0433d835d0cee 0x3b1200ec01d02ae 0xa0600e88ed0cfe 0x23b2144c2651c1d))) (q (q (w 0x381c23e428d8ce2 0x89c68a80ac8537 0x130431a429d9476 0xbe60de87fc854b) (w 0x22141b083650da5 0xc3e0d38a9f074e 0x69c187839b1cc1 0xc6c17988608637)) (q (w 0xbb60d3830f05da 0xc3e1768e451179 0x207c0d388fd0095 0xbb445e8a7b061e) (w 0x12e17688bd1c42 0x207a176c1a706cd 0x1f641768e4d05f2 0x2af40d388850096))))) (q (q (q (q (w 0x2d02025c04b0fb2 0xd4c4dc42ed8862 0x20fc1af884885f3 0x20ec41a88411096) (w 0xcd46b5430f9022 0xcae25685a48637 0x152a19ac5d71c81 0xb5c78f43378ace)) (q (w 0xe8c1d08c7886d7 0xcde0a0833686fb 0xe4e61c86891569 0x39c21cec7610b55) (w 0x263437489d1141e 0x1a2c4a188b3071e 0x10c45a8439f8d0e 0x1f9c4a188f1180e))) (q (q (w 0x6b60d688128743 0x1d8a1d3c68b1e11 0x19ea1d8c1190242 0x52c45943bd8676) (w 0xb1c15143e59226 0x22147a683d487cf 0x274c7ad43e986c2 0x1a0c340844e880f)) (q (w 0x105e33680188823 0x107e6fe86bd1645 0x26a205dc0530175 0x6dc765442580f6) (w 0xb5c4ae8b46885b 0x19f41248d14886b 0x393a23ac3470686 0xfb474e44839636)))) (q (q (q (w 0x1f32252c67d0bca 0x3e1c15a84a985be 0x290425284af861a 0x11d41a3826b0686) (w 0x12d618a8e4e88eb 0x3c5a25ccf530242 0x36ac1ea44f78942 0x14060d3892d1932)) (q (w 0x140e1e289c91cc5 0x20ec4258b8b109d 0xb1c546450d9092 0x148e76a84a48a3b) (w 0x14965f581df0b59 0x5aa298c2490949 0x9ac257453f8e2a 0x1f8c1cb8b0c8a97))) (q (q (w 0x15464638941104e 0x322178c2f1082e 0x19401b808f0982 0x105c727855117e6) (w 0x42433d8d9905e2 0x1f342ef8dbf0016 0x3a4c0bf867d0bc2 0x152c18a830d0d0a)) (q (w 0xd1c25c83431482 0x32347bd8db280cb 0x19403482f18cf6 0x17843e6837b1a36) (w 0xc3418a86850cfa 0xd1c25c83431482 0x12d608f84b480cb 0x2cdc7d7406580ca))))))) (q (q (q (q (q (q (w 0x24822a5c8c11242 0xaec0bf45719206 0x165628884fc8af7 0x209a23ac4750971) (w 0x377448788471d62 0x14ac727459f882e 0x178c204867b1b32 0xd0c33e84b90016)) (q (w 0x129418a8685061a 0x16ee342834300ca 0x21022f1c5950cf5 0x28546fd45ff99da) (w 0x35b4490460d9c76 0x32342d64613980e 0x1a1428083430cf6 0x69c1a18a41096a))) (q (q (w 0xdd429883ce8a03 0x1a141a180650cfa 0x18e6237848c8a63 0x231c4238b0d0fc5) (w 0x23c18a8381082e 0x211c17885508ccb 0x11c0478665082e 0xd0c25c8109009e)) (q (w 0xc5425a853102fe 0xbc634284750b76 0x2f7402d8447121d 0x385c103806304a2) (w 0xe441ca81350fc6 0x6442168085104e 0x1bc40288093078a 0x18943d6873d13c6)))) (q (q (q (w 0x21bc49382c70bf6 0x231c4a0884711b2 0x8bc20b8f091bba 0x140425c8109094a) (w 0x5fc1a1867d0bae 0x1a3c18a84b50a62 0x19434284750b76 0x178433e406385e2)) (q (w 0x105c2cf891c85e3 0x336c52c834e894b 0xc3418a87cd06c6 0x10c4438431580c6) (w 0xbb62b282ec896b 0x345a25cc3611bad 0x208a280c23d1cea 0x247c49288e70b16))) (q (q (w 0x14c652388a91212 0x3cba2a8cd291ca9 0xb740bf458b83b2 0x16ee250847e8b3f) (w 0x19963128415003d 0x19ae0f182e707a9 0x78434e856d1e4d 0x19545db83d50702)) (q (w 0x37845f2885118da 0x1efc28d83610ce2 0x2e5c0f9869c8ce7 0x3be42b680fb1eb6) (w 0x19bc28d83691e4e 0x283c4e886e10ce2 0x52c56686e90f7e 0xe044ef823083e7))))) (q (q (q (q (w 0x7cc0f083d107aa 0x2b3437489d10ce6 0x24740a58361100e 0x10e2339c6711d2a) (w 0x14e42f4852707f2 0x15ac32d874b0d36 0x137c7d0854f0ad2 0x1c5c3a887b1000e)) (q (w 0x2fbc11b82790d76 0x1da43998bc91796 0x1bac4ab8a0f0f7e 0x19bc0878acd0dd2) (w 0xdc440383890296 0x52c49388d910de 0x19c433988c70712 0xc2c3838720800f))) (q (q (w 0x44411b831d06b2 0x257c5668bc91796 0x1ca439186bf0e66 0x231c0a5866f000e) (w 0x201a003c6710ce6 0xdbc39486bf159a 0x231c1c4814b000e 0x19c442386710ce6)) (q (w 0x26c407581a2800f 0x101459d41118152 0x35ec6b4431d82d6 0x3e421acc0a9023e) (w 0x30c57543f98016 0x2ca462440c38082 0xb41578cfd14ea 0x6041138d92880b)))) (q (q (q (w 0x296221cc34f0696 0xccc7758d130c9a 0xd3c1a5867b044e 0x208441d433386c2) (w 0x238c378811f0d12 0x195434d86710f86 0xe043438e9f0cf6 0x3c6447a81a711da)) (q (w 0x344c1d483d5079e 0x4241b0821505b6 0x105a26fc8a30666 0x19ec4768dc70cc2) (w 0x14e626f8361044e 0xd84520857518e1 0x239232dccf701da 0x239c6038e570d12))) (q (q (w 0x7740e981e11076 0x69c45188f50772 0xf3c6508ee10cfe 0x137c29c865b07aa) (w 0x137e199810906c2 0xc7e63c8227063d 0x240229ccd0d1079 0x1efc3018907189a)) (q (w 0xd8429c88210dd2 0x14e61a381a70212 0x19c476780071281 0x69c29c851b000f) (w 0x252c2b6839e8a73 0x212c4898e871052 0x464452439f8d12 0x14e445788550ce2)))))) (q (q (q (q (q (w 0x28433d8655073e 0x1e9c15a89ed00f2 0x2f9418f83a90516 0x2904343867f0d12) (w 0xe041ea81a7198a 0x3c6229cc361079e 0x14e433d86a30676 0x33f229cc361079e)) (q (w 0x3c8c2a246039892 0x180c6dc8cfd080a 0xaac1578f190cd2 0x290401683470cf6) (w 0x345a016c2e106c2 0xd8401685458aea 0x15161b08544805b 0x19ec15786671af1))) (q (q (w 0xd84520802d0a8a 0xabc3308d78805b 0xb475e8cf70cf6 0x137c29c82e105b6) (w 0xb61b08a410666 0xcce24984630921 0x3af2231c3610461 0x22141ea8ee10522)) (q (w 0xbce67b836105e6 0x213a203c40715c9 0x137e78087eb016a 0x5fa29cca1710a1) (w 0x342c29645458dde 0xb601685448c07 0xd3c1828109080d 0xf42203c36119ee)))) (q (q (q (w 0x2cca1adc35b1942 0x3d721e8ca371e3a 0xbbc6e3465b8276 0x26fc44283d51596) (w 0x190c731466186c2 0x1efc1b786439f42 0x52c37489d1141e 0xd2a339c565131a)) (q (w 0x94418282b70336 0x1d3a350c37106de 0x398c02e805f0a7a 0x26dc3de817918be) (w 0x1ca439186e30eee 0x1fec40e8e8d0d42 0x23a460781d30fae 0x1764728565034e))) (q (q (w 0x12541a581091751 0xadc0998c05065e 0x20ec0a5867300f2 0x23cc472856500ba) (w 0x352c2f386870d1a 0x1a9c47a836111ce 0x2edc1c08661034e 0x12540d7405d85d2)) (q (w 0x1e9c40e863500f2 0x2f9463c83a90532 0x239c6a588e50d26 0x228c02e8bb70d4e) (w 0xb42a282e906c2 0x1743448ec680bb 0x359c145803c80bb 0x3b1c5f28b5918f2))))) (q (q (q (q (w 0x2edc6a5805d1076 0xb42a282e906c2 0x176016836105e2 0x17e1748365176d) (w 0x1a4a178c02d0a8a 0x25ec664855d0cbe 0x16a4020805310a2 0x18d40568a5b0986)) (q (w 0x31e414c828b0f4e 0x20ec203822b05e2 0x7840ed881d14de 0x2edc33588f5034e) (w 0x352c1b086a70cc2 0x228c016854505d2 0x27b4671405d80ba 0x31e41d4828b0532))) (q (q (w 0xf545018d4b00be 0x1746dd82e906c2 0x1a14016c02d0a8a 0x2edc2918f1280bb) (w 0x1014763405f86c2 0x394433482ab0d22 0x8ac6cb839b1a82 0xc541a482270cf6)) (q (w 0x29042a281810872 0x176016805d06c2 0x178c0918d2314e9 0x19a415586911b6a) (w 0xe6c6a08e510cce 0x89c33d822b1b2e 0x10e40ed80630692 0xd8452083e90302)))) (q (q (q (w 0x1016031834e85e3 0x8c221cc36119ee 0x365c1cd8d411406 0x363418a8dad1b76) (w 0xd8452086a70872 0x29da016c05d005a 0x1f4c4c981cb1b82 0x2ae202ec1a70016)) (q (w 0xd22017c031005e 0x178431b41cb880a 0x28c08d81a48463 0xd8c0e5440582ce) (w 0x171479944398452 0x13d427781228a47 0x198612d8a1a89eb 0xf42350c2c71d69))) (q (q (w 0x6ac3e942298452 0x1a8e0e18819106e 0xa02354c1631ed1 0xfbc5c246bd8d4e) (w 0x1b160068f5e87df 0x3702363c14f1e8d 0x98c01e46cb9ede 0x11ce2b68472807b)) (q (w 0xbca368c3ed1f89 0x170c56f42f387d2 0x1b5e50e8b1c8da7 0x3c2a2d0cd290b41) (w 0xfb47d246d9831e 0x1b7600689e08db7 0x24c2226c0ef0899 0xfb47e846df8372)))))))) (q (q (q (w 0x161e0f885868de7 0x2aba330c00b0cc1 0x34a453a47078152 0x108e10784228e43) (w 0x1d3a392cd291b3d 0x1fc27b47298b7e 0x1cde0ec8e3c89ef 0x18445ff80531991)) (q (w 0xfcc36d473f84ca 0x1b6e0db8e0a87e7 0x3c12089c1131e6d 0xb7421147418232) (w 0xa76170829c8847 0x1ec162895d0325 0x2d616280b485c3 0x23da3a1c467089d))) (q (q (w 0xa6e14d847f07fa 0x14021fec1090329 0x345a280c21106c2 0x1d3669e83610cfe) (w 0xf5414883bd0971 0xd9e1b3888506c2 0x83c12483b9176d 0x1c842f28e51077b)) (q (w 0xb423c8d050842 0x32f23a7c3610cfa 0x39441de85e50d12 0x1d3c2d583610cfa) (w 0x37841b381e303c2 0x77b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663563120083462258719),(2,3874275668825586860071),(3,76170370379994962885828640),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(12,1982578),(14,139104395845824),(15,31738066224965565326655522),(17,132505111437488),(18,8377647825138995449960361045000223),(22,1581134),(23,133604018970759),(26,50180425894265383641185104880162127906),(29,20771479611373918284407259527203119136),(30,1085463729074856075),(31,454634856505781752285016908601761049657410),(32,96768768565387),(33,986402681496264843),(37,14362001441),(40,71946493676246668789299004826024402958),(43,1089973376284745897),(46,554659706595213737088952827937),(47,9298239983175673012398),(49,12550824087),(50,132503701971095),(54,72845898136035275971076235),(55,130871754289266088239955982),(56,34155733468823776454246414),(73,96718677764131256539545629),(89,14508844018487257410486286),(90,19646778751849431402987537),(93,119860794843279),(95,40047537110673792343730278093211050142),(96,12765709902292852555850),(97,7637740264971633303691),(102,97868213043343),(103,86744596985428897320542222),(104,864726315042070545),(106,58654213782778251633642296189116481565),(112,127242468005662085500534803),(114,66498742345067554189582476),(115,8634058125027579117706),(116,1012654900665982928595003195398),(122,14161477779),(124,117658348609675),(125,703177750965524787600633831443),(127,6899870504772298784910),(128,72543814259587258091184289),(130,212523165492200682788326650029407069528578917757329434),(136,932341340871843987),(137,7932942225991166812295),(146,106692315775975040398090319),(148,8855085735304879136783),(149,1089973376754548886),(150,1134975280180633631),(151,1360182748199043086),(152,8412526041763293757582),(153,72846451628415734097707150),(155,8634040110628264575147),(156,1558330689396105298),(159,132506990543049),(166,16242180192),(171,1139543210768990366),(173,43223045924703183296651290),(180,557139818393957665187208216715),(181,1026944424327389391),(183,981886983952621703),(185,8080610766818475344011),(189,1414190210337841178),(190,1094496220117393614),(191,1425454),(192,869297544769167533),(193,86441406191734919298015257),(198,118211594018951),(203,15237492540627860709402),(212,105563720744993),(214,11806208973589243486237),(215,3579078221848289452046),(218,1139536065151099025),(225,711654512695713825),(229,12550865062),(249,386275074546600869950696710169),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(257,155186539809360769894013406616960666820642),(259,14905419600110310195234),(260,92918531571846),(261,95117554827398),(262,99515601338502),(269,7896143326083057836171),(273,1324083581899038726),(274,1324114368224616454),(276,936862533624848519),(278,932332544577454225),(280,132505111232681),(284,11843291631065303212058),(285,1139543212178546848),(287,8929061896873693036678),(288,11678310537),(293,8929206032956583952584),(294,309519165923766788373600247825),(295,9335137978770003304593),(297,27506087995559712257204238),(301,936862535235281035),(302,10994736874783114616842),(303,10994736881380184383498),(308,24181431293125797785845777),(310,1058448728514674830),(311,557105359801759038414996586510),(312,1053944579064430763),(313,1053937981860438154),(314,1053944578930204810),(319,1008911880117420065),(320,139104395722830),(321,827030392371196752716760342542),(324,1058442131310518414),(326,13825138766),(329,1089973375546417287),(331,41875144472763757057525538908229812372),(333,100953939995950404038418446),(334,62266800941588708511056006),(336,94902890714776554564698127),(338,1085497266461343889),(342,71335294263840300300902575),(364,2271877479334687806636249575604240),(368,19647258389713345988214801),(374,37782879903088132489469969),(376,1080987618580586671),(377,106114013462673),(379,8892168412026620747834),(380,458071970269077539887304269856),(381,7084346957107501006992),(382,9039985566143269421200),(383,34156139337730741036646417),(384,67708000345700844627566736),(389,1378164161628233746),(391,39881586512057762335909090680954421278),(394,1135032462973755564),(396,1089973376486105234),(397,15570804917),(398,581900735537845483117227393159),(399,70730573000521916825854124),(403,309514329630138468605683433504),(405,12987016787981905428497),(406,63140865383266934065693321275441217602),(407,1085473625216540847),(409,113813212414094),(410,13577853039091116417041),(411,12765583798203610259485),(414,1080992018103337110),(428,1058459723630895255),(429,106115020144800),(431,279806791223248854758038175773),(434,12953559221),(435,1581216),(437,111225787599529899735916561),(446,68915745429563624255717533),(457,9298145419679736864918),(462,8412728725739174215880),(463,623995230898522057162654744590),(464,39881586467469552325583787078661169178),(467,16107659376),(468,869295894897729693),(472,1080982118203474032),(474,1135012671898730652),(475,106115422879917),(478,9298240000768194592855),(479,7362824205291480153206371719323709),(480,1661864000654606384),(484,41875550224951558102990071812973871160),(486,37782879876059936313434141),(488,936862533624856743),(489,27808651491857247890653210),(498,8855419042361449373723),(499,11142342363015744405542),(500,12953542816),(503,132506252288176),(505,16309420245),(508,117661636976779),(510,1288112508703596558),(512,12027736550504451858438),(514,986391134476689543),(515,58336795678420720412778525),(520,139101912785034),(523,1982567),(527,279807093454649707523289243680),(529,6457139636504540332166),(530,14508844000472858901004305),(531,1044949476249239623),(534,10551830369978246414353),(537,57491443542417847953778846112267059206),(538,279798327561780294207553093649),(539,117660630597718),(540,12550742151),(541,14429634631),(550,70730278001249820706267283),(559,14020088505352482938909),(560,1012672734756945604285812719641),(561,106114818908334),(564,111611974123661),(569,37782879876059936313393181),(570,1135009922448482455),(577,133055001510088),(580,544759813907237043329574289551),(594,599233709439694725470430552078),(596,72846193157825370428661928),(599,72846193189350567685996710),(602,264946674421302465400494309390),(604,106114953085096),(610,1026944424327389329),(620,34458075608697675058839570),(621,309514329630174494103362068497),(623,41875428411633556984606132144085139478),(625,12470512451469814947858),(633,7707909931336695836263705259753531),(634,8966104024150317392006),(635,4169432591649756012561),(640,1139516821080514729),(641,309520072249192106574746091552),(642,968387183005393050),(643,34155991763778153507848224),(644,7018308004812538888719964559761467),(645,132503030833198),(646,7464550728467797728603775821422622),(651,56826155070416369027793036),(654,111225787599529898595065903),(656,29319845736439718850330655),(657,130304208887976),(658,1026944423521656977),(664,5111746643766496111482519551737903),(665,12987070831177098764368),(668,106115355795602),(671,9335133490567028809935),(674,1581230),(677,7464550728467797809687260811755567),(678,1562766664964194318),(680,123709286514833),(682,15200626076826045120544),(696,1080987070233444441),(698,1482918),(701,93469629595694),(706,1026942225773822109),(707,262473513392659557448776220682),(709,1013428124329853073),(710,118209849499795),(711,34458075464564892649193495),(713,1139536064882999453),(714,1103514964244193426),(716,1135030266232520860),(717,12987016787981636993041),(718,623994625993192167345644503196),(719,97318390079534),(720,138554707345629),(729,14295695541),(730,1917155),(731,1982691),(732,86444025976190899132301334),(733,12322933991431280402446),(736,309517351501898090115840081937),(737,16175112400),(750,1621353597059530792),(753,1089990970752565394),(754,131957033337000),(767,9298167939323516395550),(769,118210453520534),(771,12986944727088460570656),(772,307042076882487431396084695084),(773,7383693401798483610300883088785451),(774,23879015370789649801011222),(777,1080987069696835665),(780,1135039063399415980),(781,1080994218401956011),(782,264943047090355745753244368913),(783,1135039063399211180),(796,7637875395503328444557),(801,517286689366230118061172669833153459150879),(813,146091433479693359695507202065),(816,7674777888649368551563),(817,1094498968560877749),(818,61146779985817221875004616944688398370),(821,1013416031379906705),(825,2535585955985303143781221217329166),(843,14430150803),(848,72544183090809514660061227),(849,864778000343892001),(851,16980517057),(852,842260551895662620),(854,14351864145614343323654),(855,963884133267914886),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,16980516942),(863,3514655),(864,3547451),(865,118211460325511),(866,118210050769043),(867,87421711704209),(868,3318029),(869,716157563036729368),(870,3481873),(871,1072082975572320985181528924174),(872,16107938005),(873,9298244509318241820880),(874,14462634676551925514246),(875,963884683359748235),(876,708167596529302768272017711126),(877,34155069282441684479819793),(878,95668250337427),(879,3579082724898160984081),(880,3416349),(881,3514653),(882,3547421),(883,3023135),(887,1581103),(888,3547423),(889,121510465020110),(890,14429577351),(891,14499591248083033849922),(892,3187015),(893,3186983),(894,130872714015405558066536474),(895,3186987),(896,118210050850963),(898,3350823),(899,579421832738865770831304278150),(901,19647258394225192691089440),(903,3481903),(905,14430101639),(906,16980508885),(907,34458075442046894512341010),(908,14647165200672710262850),(910,2535581004225145997741678519263246),(911,526983834202693650),(912,1135040163112190152),(913,3383611),(914,1135040163112263880),(916,57491484122092335728539755907505143818),(917,1089973376754507945),(918,932341341543014539),(919,3350845),(920,80273610948675),(923,123708950962321),(926,3547457),(927,1085496714558021771),(928,14429831315),(929,1067481769178652810),(930,80273610948709),(931,711649014735487006),(932,80273610948710),(933,15052993570294320398402),(934,1139516821080506534),(935,76171182014235456067305616),(937,118208238706842),(939,3481935),(940,3514703),(944,8412728729038178861256),(945,1080944184179867760),(947,3383639),(950,247614909629780805311978291224),(952,2842945),(953,27808651527885493341773846),(955,3514715),(957,1085473625417687185),(958,702641815480746012),(962,3023201),(963,1053922586415644778),(965,3383655),(966,106693237896980102620905498),(968,277331515939597768003812868140),(969,34156139382775536758947882),(970,3416427),(971,3481963),(976,26296350451642499535708185),(979,103915594293390),(980,264946977058590268120166260767),(983,35365286459720864111280180),(985,11585118278274758623261),(986,134154848714931),(987,34156139261156903793066016),(988,1418702609883955260),(989,9298212975316300472413),(991,3416445),(994,3383659),(999,133606837706953),(1008,29319845682389375690997777),(1016,80273610948632),(1034,1058460275534192779),(1042,810742502202245148),(1049,1026942225236975816),(1064,1999041),(1066,837749804301860922),(1068,864771402066083904),(1069,132505983885488),(1070,123154966519841),(1074,981864992377716826),(1076,1008886590141939808),(1077,986405980098650317),(1078,104879849167558158858846234),(1080,24181431311140196295327758),(1082,23879015370781403396653070),(1084,579422739580835977735416905862),(1086,9298244509316563935374),(1088,1135006073687965820),(1089,1026944424327372960),(1090,12953551008),(1092,932333094467453073),(1093,11142306355109513519118),(1094,12765561280206010277917),(1095,27808651527886044909617183),(1096,1094492920844198035),(1099,1026944424864284879),(1100,16309215379),(1102,87971601793171),(1122,123709286916241),(1126,7711567781360706060430),(1141,41875428490876226608705872226968625199),(1149,8892357587952934846621),(1174,123155906691105),(1180,104876713198547078530416663),(1191,133605361377478),(1192,864786795631353905),(1193,12322934001327489499206),(1194,113813011112078),(1195,3383583),(1196,2629919),(1197,4612203982417885093917),(1199,10551947470165694996502),(1200,6420237140058287759494),(1201,932357836364963985),(1203,1292568830941724704),(1204,8264979067335235330075),(1205,3383599),(1207,981886980193509403),(1208,132502896582795),(1209,1080943082252017745),(1210,8855148803293056737310),(1211,97868213043334),(1212,129360597014754399646646298),(1213,1085492868683497656),(1214,96218677321870),(1215,1026937277300465809),(1216,8412670174545636294795),(1217,309519165923712734181814820878),(1218,11806425149669892284448),(1220,455589439917763151975300726815),(1221,12482961466),(1222,10551947470165694996494),(1224,11142315338119512449038),(1225,1008911880251637793),(1226,1013406134097330321),(1227,118208171557006),(1228,1711436584052031545),(1229,13423141001),(1230,118211527385238),(1231,8892357580805304279174),(1233,2170378777931900061016850704842769),(1234,309514328670813196232205615135),(1235,34154552733070276633559054),(1236,14508844000472858901004302),(1237,19647258394216945615552526),(1238,3121505),(1239,132506252337312),(1240,932341340871843994),(1241,963850593868234838),(1242,648554082684100624),(1243,3514721),(1245,1445708812874547232),(1246,29319845686888028321480733),(1248,132506252288160),(1249,264946674421302480245042307086),(1250,31738103154494604124217358),(1251,1292586425543950368),(1253,3383643),(1254,2892123),(1255,2842939),(1256,3416379),(1258,309519165923766794971609792538),(1259,1134987379708313724),(1261,1139536065151606984),(1262,29319845722916825407553568),(1265,3547439),(1266,68915892971990466314748043),(1267,2892119),(1268,932333094467510411),(1269,932347937941610635),(1270,932341891634380959),(1271,14315123807345938333762),(1272,788217906391629963),(1273,16980533432),(1274,14698602643),(1275,7084265876919165763648),(1276,82473171107974),(1277,842260551895662682),(1278,788217356300238987),(1279,842269348257251467),(1280,932341340804694166),(1281,1085473625686343855),(1282,19647258394225192422604814),(1283,986406526632845459),(1284,3383631),(1287,3416411),(1291,134702658117778),(1292,79169199546399),(1295,1292583126337929242),(1296,1134992872366907451),(1297,837755299443515453),(1299,932325396946477102),(1300,19647110820264355939139598),(1301,139103322202320),(1302,842269899086766219),(1303,932347939015483531),(1306,118211795402899),(1307,95668787273862),(1308,1080959577744744497),(1309,106114617516174),(1311,837756402579324955),(1312,1876152),(1313,3481969),(1315,1135030266030686301),(1316,1080987070167130256),(1317,309519165923789295375412863002),(1318,11806208971939372072977),(1321,37783211921949166198521888),(1322,1085495614979235974),(1323,1135037413930401964),(1324,9298249016213182505127),(1325,1085492869623087313),(1326,2089335797133173826439968242941962),(1327,2170465435547780508135207559380998),(1329,11142315338119445266446),(1330,19647258394225192691040270),(1331,1445790178949693500),(1332,936862532081139847),(1333,123617277192009961460531234),(1334,8633913992245169733770),(1336,76171218835662161023672476),(1337,1085492868750647503),(1340,1058466322848465038),(1342,6368958896100940945220405467365416),(1343,132506252443855),(1345,1080943079768596527),(1346,14020088508102268911676),(1347,1998953),(1348,118211393167510),(1349,68917073721254765286482070),(1350,13577366650333239574576),(1351,8412683688093565944007),(1352,1026944424931451080),(1353,123709756711120),(1354,7084252354570109820987),(1355,12322785372643577421855),(1356,1085485721589465289),(1357,8855301946026721869968),(1358,968389382498336903),(1360,7084387452663326171179),(1361,116009685147786),(1363,648580475593957425),(1366,240188176272882659873069162527),(1368,1085491219147604166),(1369,16376529096),(1370,138554707345620),(1371,720663361889640587),(1373,15101173920),(1375,1013397337668722827),(1376,13577312604388663763017),(1377,133605361377430),(1378,309512515282083774287235506190),(1379,1715904447336759322),(1380,4612172457219889520669),(1383,27808651491856696322809878),(1384,18136064199188913963876366),(1385,1292566082363932698),(1386,8855491084563197567006),(1387,11806479192865420607517),(1388,139104530268344),(1389,13356005721448725102666),(1390,596757829398017483857800528048),(1393,29319698112917294823981070),(1395,133605092688019),(1396,12765709902292852490266),(1397,114363102093451),(1398,29319845736440270149648410),(1399,1139545411201630408),(1401,94904624852840169098043423),(1403,13577312604388730871887),(1405,97318457368710),(1407,932332544376094859),(1408,86868264230945),(1409,309517654397557380915957006361),(1410,96768164479022),(1411,134156593766609),(1412,309514329630174497402702397472),(1413,309517654212968340240143351840),(1414,2398346971400487747601),(1417,114363102478471),(1419,1085491219147604103),(1420,8265123242997524987979),(1421,118211594535112),(1422,963884683359764680),(1423,13356171399),(1424,1900713),(1426,101167016558760),(1427,1562802403186180128),(1428,1089990971021189321),(1429,15906644173),(1430,708167595791243854139286085654),(1432,114363102224523),(1434,118209446469678),(1435,9298240005718076661856),(1436,66498742218955219549765772),(1438,131957033336999),(1439,968361891486474385),(1441,8855419053355559501905),(1442,15101173963),(1443,10551893412126692425745),(1444,100953238753930244409393231),(1445,282280554205720108030715330578),(1447,123616834470152191827386402),(1448,24181431311140196295327761),(1449,981886983818403975),(1450,34155069322960886986653713),(1451,34155069322960336895287313),(1452,133603012108435),(1453,2312442302471295236162314572079122),(1454,1058442681200550027),(1455,109412398870107956041179215),(1456,5801323809674264364125649811922976),(1457,1878069771875614780),(1458,13023964301730452537376),(1459,4612208486017445355549),(1460,1292601820317450300),(1461,309519165923766780676683456544),(1463,123615100291544634567647238),(1464,11806479192865420779552),(1465,114859759342597481028821024),(1466,64985297241889629805297678),(1469,19647258430245742634549270),(1470,34156139369251542462447686),(1471,117269494144196338226946082),(1472,12323393359143632035854),(1475,968361891486376071),(1476,1445724207648178236),(1477,111225787599529900205940815),(1479,34458075581661781965504552),(1481,34155991687204313848217632),(1482,14020088509201847386163),(1485,14020088509751939129436),(1486,129360597014753848078868506),(1487,1089990971021230278),(1488,1558361475721682970),(1489,132506990485680),(1494,34458075464564892649193490),(1495,1089990971021205705),(1496,37781330205425513064038426),(1498,15975290227836303171606),(1499,12953551024),(1500,27808651491859996669722653),(1501,37782916796570231252451357),(1502,1089973375546343570),(1503,1085484072388919469),(1504,138554707419337),(1505,15771877406),(1506,76171219020332837369405644),(1507,12885844032),(1508,11806479192865622130720),(1509,11806479192865622065184),(1510,138554707157193),(1512,100953238983591281860141130),(1513,102815478497427),(1514,2072757),(1516,1135041812513849533),(1517,16980443349),(1518,122407096840658888262115334),(1519,37782326473739374294351901),(1521,133605092483219),(1522,1990837),(1523,34155991763780352531103776),(1524,8892393620597372199057),(1525,1026944424931295389),(1526,1026944424058880157),(1527,11806208973589042167833),(1529,128107534762190),(1530,544757697290793402271590924428),(1531,122105197422654854925770786),(1532,29319808829438023770046493),(1533,1085463728873414798),(1534,309514329630138468605683425297),(1535,1085463729074946190),(1536,932356186829086859),(1537,932341341542989959),(1539,1080977169931051089),(1540,29319845736440270149992480),(1541,1013430876330262673),(1542,968361891486417031),(1545,544755278406032920444406988938),(1546,94905289007702009469853725),(1547,96768432914478),(1548,1441255788969852960),(1549,8265082710607321956496),(1550,19647258443765338347929626),(1551,98416425255046),(1552,8633913992245169840270),(1554,309519165923712737481087778833),(1555,788210208669253766),(1556,118211392823431),(1557,11806208973588706598929),(1558,67707557569739948162424879),(1559,968376734960574611),(1560,968361341193633816),(1561,986376289995858059),(1562,72543814313632103021019278),(1563,936862535705018507),(1565,8929061896873693036687),(1567,96718677547955175890878481),(1568,87421308977238),(1569,1002758937318736161087940681743),(1570,8412728729037641613469),(1571,70730314890238766813405384),(1572,70427825131357038657519750),(1573,584376614251204040031361687691),(1575,14832804024),(1576,720663362090942603),(1577,12885614656),(1578,14362869824),(1579,927828394320977935),(1581,13577312602188029493265),(1582,932325396946477086),(1584,16107880560),(1585,12322934001327489499150),(1586,123159664451680),(1587,7600923336362504347663),(1593,837768498281513018),(1594,788217906391597191),(1596,8412526042313250930856),(1597,810742502202261534),(1598,309519165923762285324668370958),(1600,7084337941660231131200),(1601,856720401243413320762238025787),(1603,7084391984856363483200),(1604,995415378779332754),(1605,6862977020473640075402),(1607,9298172442926029996188),(1608,2398328957001978265617),(1609,623994928445985477490598428826),(1610,101716973633686),(1612,123158188507169),(1613,12322906976431257542726),(1614,12322906976431257542670),(1615,968361891486474387),(1616,12685058214),(1617,118208708395143),(1618,968370137823658119),(1619,968361340858089606),(1620,118209446797447),(1622,968361340858146959),(1623,4543804502870635784723267415310476),(1624,968383331963191431),(1625,5111761502069282085085689812615227),(1626,510083890325488161882828259462),(1627,123158188392481),(1628,2957607),(1629,1625855543258439686),(1630,1135028616763613340),(1631,68010010295535138146623521),(1632,528181378281776867204016186337521666637856),(1633,711604477467279377),(1634,96768768532615),(1635,8892141388779454971934),(1636,129758144315562),(1637,9298249016213182513319),(1638,1008923428546789520),(1639,132506990534857),(1640,12987016787981905813536),(1642,8892141388778314014750),(1643,1139516821147680944),(1644,10604142622),(1645,1974441),(1646,86867928686625),(1647,1085492869623152852),(1648,16241639454),(1650,8634058098081557733406),(1651,12765628834750780792858),(1652,1085492868750647441),(1654,9298140884736309698590),(1655,8043694749126906568850),(1656,1058466322915647630),(1657,1013423729169260689),(1659,12953469094),(1660,118208708296839),(1662,1900737),(1664,134704335896755),(1666,1080981022584717456),(1667,9298212923638247186507),(1670,7932901688646181142558),(1671,1053965472469172313),(1673,1139516820946280621),(1674,96768768655499),(1676,37222278570141407825091914340938940556),(1678,968376734893326470),(1679,8634058125027780444298),(1680,1135039612953428137),(1681,118211594494136),(1684,229),(1686,12987016787981637378080),(1688,8929061897423448850567),(1689,72846340947976033335107729),(1690,14362820666),(1691,37783211921949165929889821),(1692,752189109372567687),(1694,139101174407344),(1695,5866771760855215292440),(1697,45640344301230065883283487),(1698,981899631557959818),(1699,74055635513298408805941390),(1700,8929061902373264670888),(1702,827016490425324027076103684110),(1703,12349202567),(1704,11843372707404541820988),(1705,309519165923789313519502458912),(1706,87971601817747),(1707,579421832738865784024302960774),(1709,7084252339176946802713),(1711,101165808476307),(1712,788217906391654539),(1713,599235522865317664702025842832),(1715,828758549375107210),(1716,788217356098846858),(1718,8265069165717538734161),(1719,932341339932188702),(1720,842269349062525062),(1722,132505044066449),(1724,8412584591307564245134),(1726,932346289680801930),(1727,1990883),(1728,12765628834200420999194),(1729,13355924648408021327914),(1730,9298023757610624966720),(1731,1080969473349263407),(1732,62871780364736984255660168),(1733,68915893012529460567990439),(1734,132504104689837),(1735,963879732268687506),(1736,702630268192399451),(1737,1026923531391565992),(1738,1026919682631073959),(1745,133605361377415),(1747,1012654900665982928595003260938),(1748,842272647530389643),(1750,8412557571908487667847),(1752,14027399352),(1755,1657454962584387632),(1756,118209849475219),(1757,16174817449),(1761,1053941280395296874),(1762,1026919682631098536),(1763,927840490828922958),(1764,80273610948723),(1765,133050705985670),(1766,14630674522),(1767,981870484633411611),(1769,12483190842),(1770,101164868780166),(1772,12322888955985366671374),(1773,15704416362),(1775,264946977058585753522872246294),(1776,1982551),(1778,98967590600806),(1780,711654509138894875),(1781,963872585442344983),(1782,34155954789203220348674062),(1783,225322920576877649162462814222),(1784,810742502202146832),(1785,264946673867810079443064709137),(1787,1094502817254269129),(1788,1094495120404390089),(1789,12322780866295170981919),(1790,11806425149670160719904),(1792,197919140020263),(1793,123708548309137),(1794,132505379643537),(1796,87421711687819),(1798,86441553675605619815735313),(1800,842269349196734606),(1802,123315045737123898500644930),(1804,111234162421339913628229664),(1805,12766061180315008196639),(1807,43221496398194944313212960),(1809,788217906391629969),(1812,932341891634380939),(1814,113811266068615),(1815,12322861933837510909966),(1817,1085487920612253835),(1818,117570471193471488694116358),(1819,1085497267669303441),(1820,8892393618398617657520),(1821,10551893420373096783894),(1823,932341340804661275),(1824,13577312602188029632529),(1827,96218677100593),(1828,86441553765684210439553055),(1829,282280555386464868729791021074),(1831,1982678),(1832,16309035189),(1833,106390084321065885076029457),(1835,309514329630138465305336471574),(1836,12765583798204147130397),(1837,122406174417886809864421391),(1838,132506251952273),(1839,96218610016398),(1844,1085491220019667089),(1847,63145348290970494991996903881989120026),(1849,1445717610041507888),(1851,8892357563211104788625),(1852,11585037196439035723823),(1853,23878683284360327426474001),(1854,7600923328665922953231),(1856,34156139369260889183739936),(1857,9298140877039728304144),(1858,792357796324418850233786949664),(1860,309514329630133965006056054801),(1861,10588994084000590200861),(1865,132504104689838),(1866,37782510941182860168790047),(1867,132506990543017),(1868,2914887322415409610766),(1871,8855491110951476633678),(1872,15705227370),(1873,539769061058762446553242501160),(1874,2072790),(1875,7932901688647523549322),(1876,8043645193034236928064),(1877,16980443357),(1878,1026919682966642856),(1879,10551803340134145040398),(1881,8043483056850581823504),(1882,8855491099955487432747),(1883,7600896314764337471503),(1884,792726998207307791),(1886,1094475876534681768),(1887,7084198277837396107289),(1888,981883686357368922),(1889,14362591262),(1891,16242032718),(1892,16241918016),(1894,9664389136),(1895,14631485530),(1896,1135024762163830873),(1900,16913186940),(1901,56081603305559),(1902,6510288983),(1903,9298240005716868702286),(1905,27808651491857247890653213),(1906,264946977058585738679398121486),(1907,1794262),(1908,1794135),(1910,1753275),(1911,16107069552),(1913,9298140900131283918875),(1914,8117553796212875042955),(1915,1085481873164558512),(1916,837755300987322429),(1917,118209916354697),(1918,72845455256518530608226440),(1920,9298212957725321977899),(1921,1089989319807320214),(1926,16912449651),(1928,116010960486579),(1930,111527207249060129654824974),(1932,9298249016213316763828),(1933,1026944424797143240),(1936,1982488),(1939,14362574876),(1940,963872581348958266),(1941,309519165923789306921090285597),(1942,87971601719431),(1943,968361891486384273),(1944,87421308977267),(1946,56220880485825171643924522),(1948,10551893412126692392977),(1949,15033172055),(1950,15034138720),(1951,67705712670180088998838368),(1952,113810192195719),(1953,9298140883638609731611),(1954,8043618171438351753274),(1960,981870487519322139),(1961,102816350814342),(1962,12987070831177367224352),(1963,1094492921246892232),(1964,11584825526706189361181),(1968,9298240006266692165771),(1969,1089987120783999126),(1974,986406526565703814),(1977,14020088509750529499165),(1979,968370137823658123),(1982,73148055835488382084071558),(1984,1085463728873414795),(1985,72846193157824270782759051),(1989,8929174493463057711238),(1990,8892357580805170086086),(1995,557138910998504083376164716682),(1996,11585361481450796834863),(1997,8634008573885262413959),(1999,7637740263871517638790),(2000,12765561280206010277919),(2001,936862535571259531),(2003,73450656270314461604733078),(2005,128106930692230),(2006,123314123386405014953541657),(2007,13577312604388730609711),(2008,309519165923708233881460408337),(2009,37783101309046414865981457),(2010,85771571175457),(2011,968361891486392462),(2012,1080943082922844193),(2014,5387097863744825860129),(2015,8559852250736550707232),(2016,76171219020324041007947980),(2017,1094498969097773234),(2018,131956228137160),(2021,118211594559689),(2022,116562393989269),(2025,932332544376094855),(2026,309512818472836928721450778650),(2030,8855301943827094438029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3be45a3855f16d1 0x1f8c51f88470b56 0xc1c35947519282 0x11412e85870e12) (w 0xe041b8836f03e2 0xb3c2de85fb176e 0x316c31182bd05aa 0x1bb41ff89d11486)) (q (w 0x2d5474c82690dd2 0x13dc03e84a1168e 0x1a2420b4045805a 0xb3e0f08dcf04bb) (w 0x241c4a7817d0b55 0x9a4022841707ee 0xb423c84a1059e 0xd8433e85d7034e))) (q (q (w 0x32f46fb8416808b 0x101c2d58b3d059f 0x1143e487eb0fb2 0xef43a883610cfa) (w 0x78442886550e9e 0xd9c0d381db03c6 0x154c65e4045805a 0x20f42d5839d17e6)) (q (w 0x19f423c8a41008a 0x7843a783bd06c2 0xb41b381db03c6 0x16ac167839c808b) (w 0xd845208cfd0e9e 0x11e41b381e103c6 0x33c79c42cf805a 0x1f41678deb114a)))) (q (q (q (w 0x1143e888af106a 0x78c0ed81a7005a 0xb3c630404586ce 0x12e2022c045127a) (w 0x33e1db8bb70736 0x17e02282f100bd 0xe6c167c68b1995 0xd8402281cb00be)) (q (w 0x12e41218b20808b 0x34f466b83ab0e9a 0x11402fc361176e 0x12e46898d488487) (w 0xd844f9850117aa 0x114121868505ab 0x1a1416a805e808b 0x33142ba8d7880bf))) (q (q (w 0x353c1a785451482 0xd3c0768dd506c2 0xa6a076c36119ee 0x334424e877f1412) (w 0x23e40f989088487 0x90c49288a91002 0x37541cf830f0232 0x1a24523834b0336)) (q (w 0xc7c66583a90c9a 0xf54067833b034e 0x290403c82af176e 0x89c016847900be) (w 0xd84076867b0456 0x2eda0f9c545008a 0x394425c82db0f4e 0x7cc2a280ed044e))))) (q (q (q (q (w 0x90e6dc8e4e83e7 0x17c0f98a5903ea 0x1514076822b06c2 0x17c52c824283e7) (w 0xd8407681f30d0e 0x7cc343822b1b96 0x14b2076c54501da 0xd8408f834b1e22)) (q (w 0x5444f8854483e7 0x3b6216ac0ed03a6 0x3c9c3438ea11e56 0x301c69a8e4f18c2) (w 0x7cc016847900be 0xb540f980451e7a 0x2c640a58b5083e7 0x1a2416dc4791212))) (q (q (w 0x210420b8687123e 0x1f74454891d1ada 0xb423c80451242 0x1b3c3d642f183e6) (w 0xf3c15e8a8d05fe 0x17ec41383a5100e 0x3c6420b89411e56 0x11e460383610d12)) (q (w 0xb403e805f05e2 0xbfc12e893a85ff 0x42472b42ff8d1a 0x105c7be8941121e) (w 0x2c02f802d08f2 0x301c72780ed0022 0xc1e016847905e2 0x1d6c378898d1d9d)))) (q (q (q (w 0x424301429b8536 0xb43ad86f11e72 0x175c5c58916861f 0xcac3dd867d0862) (w 0x1bb44ab8a430efe 0x318c3018109032a 0xc1c343829b061e 0x11e4603836105fe)) (q (w 0xb403e805f05e2 0xf9434383a08537 0xbc423c83071226 0x24f412e829b005a) (w 0x9743f1429b8536 0x42430187d885ff 0x1f6c7418e570a42 0x301c14d87eb05fe))) (q (q (w 0x17c178802d08f2 0x21242e58c9a8537 0x282452186870a1a 0x16943bf8783082e) (w 0xb423c8ced107e 0x97442342ff80be 0xa6c42382ff060f 0x11e41788c0703e6)) (q (w 0x10c4453429b805a 0x1a1c3448c631162 0x19c44528417061e 0x1f445788b305e2) (w 0xa6c41a802d0fa2 0x36a40f341f383e6 0x9ac0c082270972 0x1141f480ed0a8a)))))) (q (q (q (q (q (w 0x6061b081f30396 0x89c1bf83cb019d 0x17c4ff826b08ea 0x58c1f483610396) (w 0xbf416741e781da 0x72c33d818103ce 0x60602f836103e6 0x151411382e7019d)) (q (w 0x33e0c083610396 0x89c0f3c33b13c9 0x3b40468a410cf6 0x6041b082e7176e) (w 0xacc13183b883e7 0xf540ee81f31942 0xd84173808d176e 0x33c0c080ed00be))) (q (q (w 0x8f40f340cf8a8a 0x290433d8afb055e 0xb5449641818016 0x604179835b0772) (w 0xfa444283d50522 0x1141b080cf034e 0x3a4a022c0ed00be 0x280a02fc045053e)) (q (w 0x11452082e91b16 0x5fa067c3610396 0x3af202fc0cf00be 0x1141b082ef05ea) (w 0x606336891c81db 0x306a0a6c6870299 0x18d42fb844b098e 0x177c30882650e7e)))) (q (q (q (w 0xb423c867d0972 0x1a1c2db8dbb0d1a 0x1bbc0bf804505d2 0xc5c64941dd86c2) (w 0x280a07ac1f501ea 0x5fc17483d5017e 0x2fe02283610dde 0x280c35383650771)) (q (w 0xd8402f86ef02fe 0x12e20f3c0bf008a 0x79c3bd83a5053a 0x280c01684791a9e) (w 0xd8402286ef02fe 0xd946e241e7817e 0x79c15b8a3b03e7 0xba45018a41017e))) (q (q (w 0xd8402286ef02fe 0xadc3d381f2817f 0x74c5388a031482 0x5fc17483d5017e) (w 0xd84353805f0dde 0x216c07a41e7808a 0x18d45d18c1b09a2 0xcbc25c81dd0532)) (q (w 0x66404e834b069e 0x29c40f38d4f0336 0xf5405f81d703a6 0x1bbc0bf82e91406) (w 0xd84016847900be 0x214202fc0450d4e 0xa6431a8a5b0cbe 0x290419783190972))))) (q (q (q (q (w 0xba40678a0300be 0x25ea05fc361008a 0x48c1ce8b1b0986 0x2b400880bf0696) (w 0xfbc1ea81db053a 0xb423c82e90cd6 0x353c02f80451482 0xba4231402d86c2)) (q (w 0xd1c2ba40bf808a 0x11417a82ef0972 0x180c72740cf817e 0x2fc07680cf062a) (w 0xd843538a4105de 0xb45ff40bf808a 0x2fc5db828b008a 0x29046c68314805b))) (q (q (w 0x33e02286a706c2 0x29c46a483170a71 0x33c1dc802d06c2 0x2edc353833103c2) (w 0x11402f8367017e 0x17841b284b880bf 0x2fc5db804519fa 0x83c0168b24808b)) (q (w 0xb61b0805f008a 0x8546a48317142d 0x262a022c20f164a 0x11433d405f800e) (w 0x1161078b2506ea 0x2b205fc6710e91 0x197c6ea8b5919d2 0x2c6a067c22b0cf6)))) (q (q (q (w 0x17a076c67b0c96 0x3b401684370d12 0x3e0401e8a5b1326 0x19ec32f8e39019e) (w 0xad45d18217005a 0x19fc31a828b17fe 0x1a2c1488299008a 0x3b61218dd4819f)) (q (w 0x19603282b50456 0x28bc34885e30905 0xa2c5d180650022 0x33c14c80450522) (w 0x1941ba834a80cb 0x19410a812a80cb 0x7ac60940f5819e 0x332434680ba8257))) (q (q (w 0x310408a80be8333 0x25ec29541d3813a 0x12f426184091c9e 0xebc252828083af) (w 0x75c33d8ccd17b2 0x33c0cc80f503a6 0x85c31a8bff00f2 0x8ac14c8ba3005a)) (q (w 0x114148828b056a 0x75c04680ec83af 0x3d415a83470456 0x114067828b17fe) (w 0x55c34940ed8522 0x8ac01681d301da 0x33c0cc80f500ca 0xad414c8bff0c6a))))))) (q (q (q (q (q (q (w 0x3b6148828b008a 0x3ac07185850255 0x2843418dcb076a 0x2e8c25e84b3054a) (w 0x19ea075c02d0c6a 0x4ae3418ccd17b2 0x131c6e585850899 0x2e8c10b812b011a)) (q (w 0x2ffc14886350332 0x1572046c28b0532 0x2b4020805312f6 0x23426184cf0b06) (w 0x18d410b8683076a 0xa2c14c8bff0522 0xad4115821701d6 0xa4406780f500ca))) (q (q (w 0xa2c14c804517fe 0x3d40e9802d01da 0x11415a8bff0456 0x1ffa020c28b0522) (w 0x169429b8ed10aca 0x82a022c51b0b4e 0x1522032c1210232 0xa5c0c3408d8a9a)) (q (w 0x33e708817e815b 0x1f4c3f583270fb5 0xc9c41b40eb8fa2 0x3b641f8835109e) (w 0x20ec472814b1145 0x4ae0a58d8081eb 0x22dc4a3843104a5 0x61e47a884f122e)))) (q (q (q (w 0x25e20cccd07122d 0x94475c41d38d7e 0x1ba43ca8d8283af 0x1f7460380ea83b7) (w 0x7765da879a81d7 0x20dc42582d70f95 0x23d2076c0ed03c3 0xe5c45b41e78aca)) (q (w 0x23920f9ca21102e 0x361445f41e783ce 0x34544b88f82847b 0x90e0908347183e) (w 0x3cb2140c2e50951 0x127476f428b83a2 0x2c2a14bc6290c4a 0x314442c42998712))) (q (q (w 0xa6e23c8d5513ee 0xa760b2816110b1 0x264c0d3805d0535 0x23043e981c51032) (w 0x716016843680bb 0xa6e465849d1175 0x8c2167c49d1165 0x183c74b423185ca)) (q (w 0x169c24c8e1485ab 0x47c3f742e78b46 0x416209810485df 0x100c5398fa31531) (w 0x16c4265852485e3 0xbd6563869e85e7 0x2fb455d8cd503c9 0x2114336884d17ca))))) (q (q (q (q (w 0x105a17ec02d108e 0xbf41fa85ab1f86 0xbf62da8847108a 0xc1439987231cf1) (w 0x331c17e83c502fe 0x69c4248635057a 0x20d41c48be5135e 0x213433f884f0d16)) (q (w 0xbf6016883719b2 0xbfe31686d30b55 0x143c7e185150f69 0x2b7463d85ab177e) (w 0x2f9417e82ff1a42 0x3c6c66c884d0cfe 0x16aa17ec5b5108a 0xfb46678bc50d4a))) (q (q (w 0xbf642282fd07d6 0xbfe31886a50da5 0xbfc2ef839d1d85 0xbf642282fd0b56) (w 0x299217fc17d0d25 0x1f2c12b82c51986 0x1e46b78c5d02fe 0x2fac1778a88861f)) (q (w 0x1f2c42281c30392 0x1a7433f884e8387 0x2438d830b0646 0x1efc1b6837101ba) (w 0x1ccc39a801b0e46 0xb141e28a650e16 0x18ec417883904ae 0x90c56a40099092)))) (q (q (q (w 0xa643318fc30a5a 0xfd42da8833057a 0x110420182b7109e 0x123c2488b310cfe) (w 0x1f2c0e1800902fe 0x212444c830f108a 0x11c4664855f0072 0x276c5f583f503e6)) (q (w 0xb441b86610806 0x21140b5868b106a 0x14c62e8d6f12c2 0x2644c87130e8e) (w 0x123c2488465151d 0x220e1c84502d6 0x1b440e140098da2 0x34dc41b40098012))) (q (q (w 0xd4c32a802d034e 0x204433e86770b62 0x160c4278df91bee 0x240be85811522) (w 0x26761855f108a 0xbf20e1c9af0ec1 0x3b0a121c5a91786 0x2442282430386)) (q (w 0x92c24141c399c2 0x1a0c1f884b107d6 0x2bba121c5ab0cfe 0x393a15bc2170842) (w 0x2f6c10b83f5175e 0x1a0c3558243056e 0xa4414a85ab0cfe 0x10745cf8ea48487)))))) (q (q (q (q (q (w 0x19fc2c4821713b6 0x90c75582430b02 0x175c01984268487 0x1d5c72080b90b76) (w 0xb5c2508a430d9a 0x4f46f488168067 0x71205ccdcf114e 0x95c47742958cde)) (q (w 0xbf633881c4856f 0x189a185c1b70869 0xb1c313430f8782 0x169408285a2862b) (w 0x1ccc3bf83c50786 0xe1c37489570dc2 0x34c1908b4a8633 0x5dc1e183c504fa))) (q (q (w 0x34e372873d02f2 0x2f020bbc68902f9 0x6fc3e341798c76 0x19043e987df01a6) (w 0x1b043de87b30d3a 0x50467387791396 0x1f4c1cb856d08e6 0x11742f640d3805a)) (q (w 0x29cc011427d88aa 0x173400f432187ea 0xcbe0db82e08647 0x1fb440081c70fed) (w 0xcc60df8822838f 0x3b2219dcaeb15fd 0x6fc403435b8d16 0x211c70187e286c3)))) (q (q (q (w 0x3f021b2c08900fe 0x15f40b585810d1a 0x1a3449d43678afe 0xd9c49e8b6b0737) (w 0x157c0b585b1034e 0x25041cb89290afa 0xd9e2c188270b02 0x38ec47f81090725)) (q (w 0x76440388470306 0x1ce44ab80330fc6 0x16c40d380930e66 0xce1b288271282) (w 0x10840498a670ced 0x15f42af803306c2 0x209c2c08941072e 0x2a441b388ed0b06))) (q (q (w 0x69c7df40339252 0xcc49e89c10bbe 0x2a444a08827072e 0x157c49485810b06) (w 0x286406887d28067 0x1a2433f823c8127 0x8f60168c5481a3 0xb40d38f411931)) (q (w 0xd960a5854e86c3 0x1421b3c11b1fa5 0x209a1c9c2c500f6 0x113a1cbc941072e) (w 0x2c58986350c2e 0x21bc4938392873f 0x72a1d0c7e311b2 0x34a400743a586a6))))) (q (q (q (q (w 0x8ac0058eed1916 0x19c479a43a9814e 0x1da1d5c1c503e6 0xeac28b84690c72) (w 0x7ac53c83b302de 0x397c6b38b1f15b2 0xea4124824500ae 0x322c006823d005a)) (q (w 0x9440058eed14da 0x29c11582b91806 0x1dc115857480ef 0x5be2328b1280ef) (w 0x18d473b899300bd 0x11ac0b74249838a 0x22bc01d894082df 0xea646c8927123a))) (q (q (w 0x7146308ea10ce2 0x378433f80068757 0x7146f08689031e 0x69c02f43b59dda) (w 0x5ac0e285b1076f 0xef602f81c48773 0x197c32e85c70771 0x2c68f8c468773)) (q (w 0xf041db85ae8783 0x5ac0e2831d0cfe 0x7942c8805e863b 0x2542d885ab034e) (w 0x714016816b063a 0x2c5c343844e80bf 0x17c1f683f11566 0x257a02fc3b90016)))) (q (q (q (w 0xd4c18ecbc912b2 0x243444081b3021e 0x201452088450cfe 0x8641098217115a) (w 0x17e0e2823d00be 0x393a109c00d1a61 0x3e5c1b3405f80be 0x34005805f1e82)) (q (w 0x3ba40e2405f8e26 0x17e3898eed00be 0x80a10bc02714d1 0x236443789410712) (w 0xaf43388ea1115e 0x19fc343800f073e 0xd4c1ae83630c76 0x12440188b1f0526))) (q (q (w 0x71411e85c3014a 0x17c03b817f1dda 0x1d0c124400f9dce 0x2ef41a8867f0d0e) (w 0xb41ae836307a2 0x3bb4005800d0b86 0x3c773805f00ee 0xd3a007c2171626)) (q (w 0x1dc10b800f0452 0x3b32007c71300be 0x13043c4873d149a 0x3bb40e2823d001e) (w 0x1c4c1b0807702fe 0x3b742d3421780be 0x125479d82170433 0xd8477681c5001e)))))))) (q (q (q (q (q (q (q (w 0x393a10bc05f0e26 0x85c1a9867b0cbe 0x3c3898d2914e6 0x27cc6a38678801f) (w 0x211c1a980a50236 0x1e2439e83a1078e 0x28e428385a70bae 0x3c4b9893d053e)) (q (w 0x1c4c76d81c4814b 0x250439e8c3e842f 0x85c2d380a50f12 0x3c4b987e3115e) (w 0x8a63898eec814b 0x1c4c0e240a5814a 0x29433884170d16 0x9263898e4e814b))) (q (q (w 0xeac7aa8cf11d9d 0x169c24a867f1282 0x19c439d8217136e 0x3bb463081c5130a) (w 0x29404a800f00be 0x85e38983530492 0x48454e8f110695 0x2c7c53c8b528493)) (q (w 0xed442383670516 0x9240e28671115e 0x14ba04ac229012a 0x3bb458f82298242) (w 0x393c33f83aa8527 0x85c04a82930492 0x3e007805f014a 0x1de02f871300ed)))) (q (q (q (w 0x319204ac4ef082d 0x17c007891d0e26 0x8f2007c07702fe 0x17c1b0800f0e26) (w 0x1f4c2cd88ca801f 0x2c7cd405f9182 0x98416f82b480ef 0x2cc402d40a58456)) (q (w 0x23c575844100ce 0x85e0e686ca80cf 0x209a11ece4702fd 0x6840d442498cda) (w 0xd861088a9a8527 0xe7e4258c25106d 0x2b5a1d0c6890031 0x16ac30942398472))) (q (q (w 0x13247ab43ab892a 0xfb47ab43b594b6 0xee67e58b1a876f 0x1f1a1e0c5651239) (w 0xec42c43cb984a 0x1d8c3a287310f0e 0x30943ee43cf93ae 0x34c3e443d18c26)) (q (w 0x3b6c48e40d38fb6 0xfa60ea8d5487ab 0x388a203c5371811 0x77c179442183b2) (w 0x16b44e08a9083bf 0x3a60748fac884f 0x10d65e5877115d1 0x3ce21adc02d06b5))))) (q (q (q (q (w 0x29b40bf44378362 0x337c27383b88897 0x1fc2226ca7f0b56 0xbc222ac89105e2) (w 0x113420b42f187da 0x79222ec807100a 0x160c0588463805a 0x38ea232c18f02fa)) (q (w 0x78c3f987f71d16 0x201423287c71a66 0x2b0c08481a70ff6 0xbbc0be85830fda) (w 0x19f40be83531586 0x1bcc2ef8bc11382 0x203c402845d0ec2 0xfb422a8bc083c7))) (q (q (w 0x27c23142ef900a 0x79417480aa88bb 0x2f422e87f117c6 0xfd42ce8b45091e) (w 0x3c6c53f8beb135e 0x78c25e86c305de 0x35fc7e140bd900a 0x1454296867b0686)) (q (w 0x78c53f80bd0a1e 0x115205ec807082e 0x16242d4817d0d86 0x8ec22689db0b02) (w 0x2f67908805017a 0x30a4202802f1ac5 0x14b429780bd0fe2 0x78e08f899513fe)))) (q (q (q (w 0x201c0f18899082d 0x105c017852e83c7 0x30c40af87f1100e 0x1bd436289f8805f) (w 0x78c618802f034a 0xba637a87f0805f 0xbc177c1630ea5 0x11563ad8b48880b)) (q (w 0x27c3fd84a100de 0x1fdc16380790336 0x101468e81a702c6 0x2c0b18abf0f8e) (w 0x202c0f187f3005e 0x1a04404402f817a 0x16ac24a87b70bd2 0x22342af856d101e))) (q (q (w 0x1ccc60e89cb0a9e 0x1fb416b8c2b070e 0x1f1c0d384d70ffe 0x14b409a816502a2) (w 0x47c4cb858b0346 0x4401787f50fee 0x1d6a0cdc0bd1016 0x67c5a481a700de)) (q (w 0x1fcc51c84a1023e 0x27402787c70ff6 0x66c03c808b013e 0x66e3fb80bd1016) (w 0x66c618802f1e05 0x2f8c17441e3853e 0x1ccc5048b4885d3 0x75425087ed1856)))))) (q (q (q (q (q (w 0x28040cf87c70ff6 0xba40f1817f0842 0x1fd43fb80bd1016 0x78e0cd8c31005e) (w 0x2f440582d7034a 0xba60cd8c310fee 0x1fcc0ce82c703c5 0xba43e3899503b2)) (q (w 0x30c43fb80bd1016 0x3cc296419d8336 0x368c79041e38fe2 0x14b407987f102da) (w 0x66c61881a303aa 0x78a017c19d005e 0x30c40ce802f0dea 0x20140ef402f8336))) (q (q (w 0x6a43f781b70f8e 0x3e820cdc7f7005e 0x14b426b85ab0abe 0x257c3e38109097e) (w 0xbc3f787ff1c1a 0x272c4ab819b0fea 0x27ca0cecf210d12 0x2f2c1e3880f06a6)) (q (w 0x1fdc163819d0e66 0x202c790819b0fea 0x26645e4419d817a 0x19fc40741e38712) (w 0xfcc44b855f03c6 0x2f440287330f7a 0x66c79087f50fee 0x1ffc70d848e85d3)))) (q (q (q (w 0x22643f886890142 0x225c0b5855f0d86 0xbc3f7880507e6 0x5fc05e8f210fea) (w 0xbe17489cb033a 0x203c24a84c50795 0x20240bb867f0b56 0x20141f9802f0d0e)) (q (w 0x202c0cd87f50fee 0x3c843458f21017a 0x3ce205ec02d005f 0x3f520cdc07d1702) (w 0x158c4f7419d8aca 0x355469f42e98ac2 0x71c66e81a71e5a 0x71e42e88010776))) (q (q (w 0xeee0e3802d0fed 0x621e5cd290ec1 0x6ac32d44058d16 0x6ac5698eae88bb) (w 0x123a09dc07b0276 0x19fc00c41ab897a 0x5f46fb8a9088c7 0x11a6343801888cb)) (q (w 0x1fda20bc68b082d 0x32cc44f446b838e 0x20d40e4839e88e3 0x1fbc41b884f0f96) (w 0x11d64da87ca873f 0x11d40e481b70fdd 0x52c1c4836e88eb 0x127c4e38f388907))))) (q (q (q (q (w 0x12a63418f60894b 0x12c622385851de9 0x209c79581c10775 0x2504254893b0962) (w 0x13943488683115e 0x123c4aa849512fe 0x24a4679891d0d5e 0x24f4223808f0016)) (q (w 0x292c1cd41c19c66 0x250434888af127a 0x12fc54943bb8d06 0x5fc71983bb123a) (w 0x13bc00c41c18382 0xc4618880188777 0x13f2254c6530031 0x197400c44b98c76))) (q (q (w 0x13262738018898b 0x62265c4eb0031 0x18ec27d44e789da 0x13b631d84fe89d7) (w 0x62277c64f0031 0x192c00c44fb8ca2 0x13fe31d869289fb 0x62280c65f0031)) (q (w 0x18ec55a4317862e 0x145631d8b9e8a1b 0x2f32290cb590031 0x18ec5d745258c76) (w 0x151644c80188a73 0x2ca22a6cbe50031 0x1f3c00c45758c76 0x8fe31d823e8afb)))) (q (q (q (w 0x1c822bfc63b1779 0x18ec61d45878c76 0x162e31d85a08b13 0x622cdc63b1995) (w 0x18ec727459d93e6 0x16a631d8ec68b43 0x622d7c63b0e55 0x18ec7c543f387e6)) (q (w 0x16f657380188b6f 0x622e1c63b1ec5 0x18ec7be45c79f4e 0x5f60be80188bc3) (w 0x15a2f6c63b0e49 0x18ec12540578c76 0x178e31d85e28497 0x165227ac4f50031))) (q (q (w 0x2400c45958c76 0x5de0bb80188013 0x62068c0d10031 0x18ec10943b5876a) (w 0x180e56180188427 0x621dbc3b70031 0x119400c444d889a 0x4be4a8812e8033)) (q (w 0x20dc44f8af31191 0x151447c4465917e 0x18b648e86710cda 0x67c04c814f04fd) (w 0x3fa318c1a70346 0x3fe051811d1946 0x3e7c0c78d0d0bc1 0x58c20281f902ce))))))) (q (q (q (q (q (q (w 0x151a31cc0ff02be 0x272c218837d1b22 0x1ccc48789291282 0xf0c3368ddb0b52) (w 0x135c1bf86850702 0xd4c29682af0562 0x1014347822713ea 0x1c041ad831317a6)) (q (w 0x30bc0d28a01034e 0x18e407f8ca7022e 0x39ba07fc6391eee 0xabe0a0856d071e) (w 0xb7617182dd0025 0x1e22171c15113f9 0x27742d182bd0dfa 0x32944fe81f486b7))) (q (q (w 0x2c040ee85f0871f 0x231c45788470862 0xdb20eec66d121e 0x18e6323863d0f72) (w 0x1b043de8b9506d9 0x18e42f7879b0f8a 0x1a0c45789410712 0x19b401688c70d22)) (q (w 0x77408485e086db 0x2c00880551eee 0x9442d4827504e2 0x18fc34c41dd805a) (w 0xe7448e85650a8e 0x295c4a083eb08da 0x1ddc3de81dd0d0a 0x10c42f887990f8a)))) (q (q (q (w 0x19b42d0836d121e 0x17d42d4828f0b8a 0x2c6a0eec5f904a2 0x7746ed42518496) (w 0x11cc40c41dd8bea 0x148a1b6c8c91176 0x186423682310a9a 0x1014231827114ae)) (q (w 0x77614785f503ba 0x3e341f58ea70815 0x2c4c15885c507e2 0x119c247827506f2) (w 0x295c2598b3104e6 0x9c614785f503ba 0x9c400ec6a70039 0x2cc413a427183ba))) (q (q (w 0x186c30c846d0d0a 0x17d414781dd04e2 0x9c6332862683bb 0x1a0c487866d08c5) (w 0x71e0e681c684e7 0xeca13acb871e7d 0xbac011428f8522 0xa4662285ac8047)) (q (w 0xac615e85f90531 0x66e4ab8a090335 0x11341f5c58302f9 0x177c2668be888db) (w 0x93e30a824f08e7 0x38a2266c1cd08d5 0x2e1c42c452384c6 0xcc22e2cc9f1c12))))) (q (q (q (q (w 0x356c4604331839a 0x39ca198c46b0662 0x21622f7cdfd058e 0x17c600b8869039e) (w 0x17d64598bf91051 0x18660f98a95119d 0x1cf430dc7bd03c5 0x18ee09082128c73)) (q (w 0x3e344ba846301d9 0x25433684050992 0x73c3a380530a52 0x211c01688370f96) (w 0x48c694802701de 0x13b204ac0ef004e 0x48a31ec4050d22 0x22091c0ef001e))) (q (q (w 0x34a42d581c305e2 0x3bc389874702d6 0x211c3368d290246 0x18fe1a9867a8013) (w 0x78431f8a871725 0x16ac24a84bf08ea 0x14442878a7f1096 0x2601688370012)) (q (w 0x7860918cd90991 0x34a417889811f19 0x34a44bf825a85e3 0x25d4231839e84b7) (w 0x12e4424840504b6 0x2442084470892 0x1d1c0f082f1005a 0x48c29480ef0e26)))) (q (q (q (w 0x210404a849284b7 0x48c294825b0012 0x23c4bf848c8013 0x1d1c0f0825b0012) (w 0x3bc09187130a52 0x144455940099a52 0x2f2a0f0c4bb012b 0x118c1d889d7058e)) (q (w 0x101426488551f1a 0x6544ab866d0e66 0x21643f887490366 0x124c03c808f144e) (w 0x1c4c01680ef0212 0x17ec12f425b9a52 0x1ad42e686ff0c4a 0x7bc5e588ab115e))) (q (q (w 0x33242e68db684bf 0x97c2ce84df1282 0xc9401c823304f6 0x2ac4d480b306a6) (w 0x2a0c4c28dfd12c2 0x1ccc3768a43053e 0x8ce03c819512ae 0x82403283030569)) (q (w 0x3bc0508aa303ee 0x3c02032c713005a 0x227c2348e5708c6 0x8cc05988c1117e) (w 0x42424a816b1932 0x3e3403c8713005a 0x25442458d29080a 0x252a119c17f005a)))))) (q (q (q (q (q (w 0x28a41c483530b3a 0x232c7dc88b31356 0x361c03c81090466 0x10147c6802d02fe) (w 0x19438984f51a52 0x34a47c6800904b6 0x1a3412b8dda8467 0xe9412fc66d115e)) (q (w 0x87433688c71452 0x2ce01689a90166 0x34a40d388831325 0x361c11985150166) (w 0x4247c6806502fe 0x1e4004825b005a 0x18fc51440659a52 0xb446381090012))) (q (q (w 0x132403c85110cda 0x6bc40c40b380ca 0x25ea119c8bf1182 0x614351427b86a6) (w 0x3acc2d242f1834e 0x6141198c2d058a 0x2ac424581eb092a 0x2cc4ab8d870efe)) (q (w 0x11c0bf82f1032a 0xb40848c01009e 0x139403c800904b6 0x196032850f0a26) (w 0xad41a982bd1451 0x2ac23a80b39baa 0x19455181f710b2 0xb4077810900f2)))) (q (q (q (w 0x196004825b0e26 0x124a119c417113d 0x52c50f406580ca 0x1f6c3e88b2d04b7) (w 0x5c3f18447082e 0x264445742f18852 0x18a21cfcddb0cda 0x29cc2068eb50646)) (q (w 0x12541cf84c907ea 0x2192191cd2903e2 0x1124222885504a6 0x109410e81cb0646) (w 0xd4c21484d7016a 0x1c3c5218c91064a 0x1bb436680b7050a 0xb1424a807b085a))) (q (q (w 0x2d626b82f1161a 0x1ec45f82530465 0x21643e988c7088e 0x10a401684d7016a) (w 0x11d475f80bc816b 0xb405a80b79326 0x1c4c03283330922 0x2d608480ef0012)) (q (w 0x2332119c25b12bd 0xaec1a284910e5a 0x3bc3898c2700b2 0x2d603280b502fe) (w 0x7dc42c80b30155 0x2d403c80531546 0xb40778109016e 0x14e03287130012))))) (q (q (q (q (w 0x18d426484670641 0xaf416387630cda 0x1e42428a271452 0x1322055cd290e92) (w 0x1d24248897f0cda 0x2ac69480ef0e26 0x42442c87f10366 0x1c4c004802d01de)) (q (w 0x261a9805300ca 0x12444bf84c103c1 0x24029c053011e 0x34a402940099a52) (w 0x3bc38980091baa 0x14a46c740098246 0x227a004c0ef0012 0x22da029c61903e6))) (q (q (w 0x3222032c9170466 0x47c07785ab0aa6 0x13ac1d040ab8012 0x3bc31e81c48167) (w 0x13b205ac009023e 0x4da05bc4690d1a 0x12f404a41238a46 0x34a405584b702d6)) (q (w 0x48e09189ec8157 0x86a059c0b309f1 0x2cc1f683f10202 0x18f41fc81a10246) (w 0x3bc0548c2706b2 0x2408f811b0156 0x26dc022854a8203 0x11639c873b1486)))) (q (q (q (w 0x30b42b885f51225 0x233a091c3c51bfa 0x2324465889f1e56 0x2a1c02241379182) (w 0x4dc40c40458662 0x118c02980450246 0x5fc05a84d70996 0x3bc08f863d092a)) (q (w 0x3824198897f0a22 0x404004802d0156 0x2dc05a866f1a52 0x11600480ef023e) (w 0x3bc0228a490165 0x116004811f0156 0x2de27c83ed0129 0x2408d80ef017d))) (q (q (w 0x1160228123816a 0x4de2d389e70a4d 0x2da0f0c03b0fed 0x200c0f040b781de) (w 0x343c7948ed10ff2 0x17a0f0c5710a6e 0x8b40c58d871832 0x1cf43bf85a3148e)) (q (w 0x784293876b0ece 0x13428981a708c6 0x13b427c8c890342 0x10c575848f07ee) (w 0x2ac26b81090922 0x27c0bf80b5005a 0x2054077811f0c7a 0x3cec0808009008a))))))))) (q (q (q (q (q (q (q (q (w 0x11609180b50156 0x86202fc3530691 0x1b5a080c1cf092a 0x62e02184f907da) (w 0x40639d89b70202 0x6840268513195d 0x2bac24784f91912 0x9ea0d0c09f0086)) (q (w 0xe040d084b31a52 0xb1408083c7078a 0x40601680b1039e 0x3bc0c584c11d99) (w 0x48c02280b5023e 0x13b42a6418b8012 0xfb42058493088e 0x25c401e81310166))) (q (q (w 0x46c055810102fe 0x48c04f8045016a 0x62c0778009023e 0x361420340459a52) (w 0x111c27688bf08c6 0x2ce01684d70852 0x124c24a83f7026d 0x1fdc29b80b3091e)) (q (w 0x62c0588045196e 0x135c0848123013e 0x47c01680ab01de 0x2d479d80b50012) (w 0x1e1472940098156 0x12a2022c4ad151a 0x77a055c4690b6a 0x34a41fa40b39a52)))) (q (q (q (w 0x3be694899e816b 0x2a2a080cd2913b5 0x34a40b541239a52 0x5ae6948a5a826f) (w 0x4a00acd290029 0x34a45e240139a52 0x68669485848317 0x164a0e7cd2917d9)) (q (w 0x34a466f41df9a52 0x7ce6948a7283c3 0x364a10ccd2918f1 0x34a46d6425b9a52) (w 0xa166948c4a84f7 0x3712178cd291889 0x34a42e343219a52 0xcce6948e768647))) (q (q (w 0x2faa1c0cd291521 0x34a4099439f9a52 0xe966948ce88267 0x6d2098cd290261) (w 0x34a44bd41b59a52 0xdf6694837c8763 0xe721facd291d59 0x34a44bf439d9a52)) (q (w 0xc7e694831e87ef 0x12ba203cd291b29 0x34a429f440b9a52 0x10966948f1a882f) (w 0xa02179cd2905e5 0x34a444b42819a52 0xed669483b4885b 0x8ea213cd29084d))))) (q (q (q (q (w 0x34a4226423b9a52 0x666948018888b 0x12c2224cd2911f5 0x34a416e444d9a52) (w 0xa46694829085bb 0xf0a233cd2908d9 0x9ec0e5446d94d6 0xd9210ac21506ba)) (q (w 0x30213dc3db07b2 0x20e2060c3db07b2 0xf6413d854f1c7e 0xbcc46b436587b6) (w 0x6a40db81bb0faa 0x6de0d388b91072 0x23620ddc67111a5 0x78a242c8d30ce2))) (q (q (w 0x1ef420288a1038e 0x15943bc89cb0e7a 0x22e423188e10182 0x235c1d088d5005a) (w 0x272c0d3863883c7 0x5f42a389af0ef2 0xf6c1ec84450abe 0xe8446a802d1172)) (q (w 0x118c47081e3090a 0x94a0f1c4051142 0x1e404f8839036e 0x235401683db07b2) (w 0x234420288a10742 0x4d44cb8838836f 0x1e643bb854f04f6 0x95c39885f3036e)))) (q (q (q (w 0xf6423488db0a8a 0x101445083db07ba 0x3c24283a111aa 0x2e7440d41b791a2) (w 0xb8c09a81a70eee 0x47c7bb81a306ca 0x1014450802d1172 0x121446883a111aa)) (q (w 0xd9623188e084a7 0xf741ec88db15b6 0x1e5c23481e311ba 0x94c41c827b0eea) (w 0xe8446a84051142 0x1cc405081b7110e 0x3c0db88870a8a 0x16aa0dbc48511a2))) (q (q (w 0x236433888d302fa 0x254c23d88d7092a 0xf5c13d87750eae 0x22841d088d507b2) (w 0x23740db8479080a 0x1cf4615425383c6 0x206c3ea877905ae 0x4d40ea81d90a9e)) (q (w 0xf6408f89970346 0x237401688b907b6 0x235420288a103c6 0x6ec12988390742) (w 0x4d44cb88d28377 0x1d54507854f0ce2 0xf5c0dd88d712a6 0xe8446a83db07b2)))))) (q (q (q (q (q (w 0x20e40f188dd036e 0x316a0ddc8d904a6 0x4bc3ea8a39000a 0x234c6b08abf0ce2) (w 0x355408d811f0e62 0xf7c1f081d5033e 0x278c01688b907c6 0x4d450487a30eb6)) (q (w 0xf6c2a781411036 0x1d54507827b1072 0x6dc0dd80790902 0xf641eb81e311ba) (w 0x101445083a111aa 0x235c0608364825f 0x12043aa8a0f025e 0x23540db81bb00f2))) (q (q (w 0x3061ec83d70742 0x3d62097c66d11b1 0x4bc06041b7870e 0x85421c83208183) (w 0x20c0a48192825f 0x3040858da68377 0x37ec2e78d8283c7 0x10c43ba87570f2e)) (q (w 0x2ba423388c0842b 0x94e41b814b06da 0x94c13dc463119d 0x16aa129c5e704ae) (w 0x23043e98365918a 0xedc4678ae91f66 0x5f412988cb08c6 0x20dc0a5821518aa)))) (q (q (q (w 0x2f1c463854108f2 0x171210ac43104ae 0xdb47d987d303a2 0x9ec12b85e708f2) (w 0x231c1b48671038a 0x94e4658215178e 0x9ee1458e0910b1 0x1f821ebcbc708c5)) (q (w 0x23043e98565196e 0x7143a0846704f6 0x231c14f84790ce2 0x9ee363827a87b3) (w 0xf5c46783d906d9 0x179c23c836904a6 0x8542188257178e 0x94e1d28634842b))) (q (q (w 0x6921b6c9670325 0x2cc23a40918122 0x2cfa1ebcc990352 0x2b4c0c843d983a2) (w 0x1f4c0d8883687b7 0x3b20d8c4750fee 0x52c1ed40ed92ea 0x343638cb487bb)) (q (w 0x3608a814f0022 0x1b1c1458e0913ad 0x654621819087bf 0xb7c5df43e18182) (w 0xf561ea88fe87c7 0x24f221cc29f12ed 0x8dc53e446784ba 0x1cf436083c50786))))) (q (q (q (q (w 0x11ee0e88e2288eb 0x12062b289bb1791 0x12166308eef0a89 0x122e218860b1b05) (w 0x12360c881bb03c5 0x1ada248c0c114bd 0x30435c44938182 0x12c60608718895f)) (q (w 0x1d2a25bc0c113dd 0x30437b44b98182 0x132e06086ac8977 0xcb226fc0c10d61) (w 0x3043d7432d8182 0xfe060803e89d7 0x2dba276c0c117b9 0x30452e44f58182))) (q (q (w 0x80e060820289f3 0x3852287c0c10f21 0x30401d45138182 0x149e0608e5a8077) (w 0x1822294c0c11c69 0x30402845378182 0x14fe0608fac80a3 0x1db2012c0c10049)) (q (w 0x304082454b8182 0xb9e06082e6820b 0xe4a18cc0c10631 0x30417443938182) (w 0x30606080e885d3 0x712074c0a10ec5 0x63c05c436986d2 0x6e60dc84a48173)))) (q (q (q (w 0x16b213dc02d04f5 0x1c1b444498892 0xda625e8416800f 0x22c21dac4bd0769) (w 0x227c45988b716d6 0x1f9417088c8882f 0x1ac0b944a59092 0x139405a81f30b6e)) (q (w 0xe84005844d0012 0x5fa2a7c4471532 0x211c51f80a1065e 0x10e2238043091e) (w 0x16943c486f10b71 0x14b4084811f04fe 0x7cc48e84e50aee 0x209c0218495097a))) (q (q (w 0x1f8c4a083890a9e 0x71433688af118e 0x38cc1d0802d1dd2 0x97c60e40438d22) (w 0xb441b883504ff 0x153e0b281350742 0xe84170827f0fa1 0xb46c3854f026a)) (q (w 0x95c34688c884ff 0x227c3e988190276 0x10c6c3854f04fe 0x250209dc02d00a6) (w 0x19b46ed87e3184a 0x12545e38dd31dde 0x4ec0bf81731ec2 0x12401680430742))))))) (q (q (q (q (q (q (w 0x92433681c08277 0x111c4b18955016a 0x5ce02781350742 0x22bc4a082c71761) (w 0x4d43368eef04be 0x5cc0bf80430742 0xb41d08bc70276 0x4ee01681650352)) (q (w 0x5ce0d3802d0525 0x5cc047809f0d45 0x97c5324173805a 0x97c22e41c18742) (w 0x70444f87d31032 0x361c66c83a1005a 0x23c04f80a102fe 0x5cc02183a100f2))) (q (q (w 0x70601680530276 0x1f8c4238a3f05c1 0x19bc33681c5132e 0x97e0168053178e) (w 0x15e01680570605 0xc7c59e835d0cf9 0x15e13180571a2a 0x16c4be8fdd1c51)) (q (w 0xb4223895500ae 0x5fa02bc3a10d1a 0x10c1d0805704be 0x15e09d81c102e6) (w 0x5ce223800b0d5d 0xfdc2728fc50ab9 0x111c0b98955091e 0x15c09d81c10086)))) (q (q (q (w 0x5cc272858680af 0x111c0508955089a 0x10e02b80430742 0x4ee22684030a55) (w 0x2c09d80090b6d 0x3e42c4413b8742 0x4409d8173013e 0x1a4402b80430742)) (q (w 0x117c45440438d06 0x15e59b89251046 0x63c003866d02f9 0x2c0c68a6c81f3) (w 0x11a4654822b09f6 0x135c1dd81868277 0x664779887482e7 0x6361148ed8830f))) (q (q (w 0x4841a884fb0a59 0x33220c6c18d0062 0x99430886350176 0x2ee16f868d0266) (w 0x241c29784c901dd 0x19d433684a90ce2 0x16d44a086350c66 0x2ffc01483450176)) (q (w 0x220416f82b50682 0x2efa014c35d06c6 0x14b427e84c9160e 0x241c15a8029068a) (w 0xa616f89410ce2 0xa4131854513ad 0x241c0c683631102 0x1342014c9410ce2))))) (q (q (q (q (w 0x5cc0f08bbf1a46 0x1e40bb83b70c2e 0x2ffc7c08523050a 0x98c16f804107ae) (w 0x37544b88013007a 0x6342a680290b7a 0x233c3388907080a 0x2c92014c941005a)) (q (w 0x19f433d8bf31a02 0x2714314404199b6 0x54402940bb9e2a 0x1114003417382c6) (w 0x3e6427894101f2 0x6b407d827716b5 0x157c2a68881036e 0x2fbc6ba882d00a6))) (q (q (w 0x274439980b30b56 0x64c37489570dc2 0x3bcc48b88b7126e 0x203c0d984cf080a) (w 0x3ee01688cf109e 0x2d142af8d430245 0x245c42780070b56 0x9e45d641778852)) (q (w 0x5dc0d5418d846e 0x101445b80fb00f2 0x213c40781b3099e 0x3e207dc02d119e) (w 0x22dc01688cf025a 0xa207cc405109e 0x37cc3f5412d88d2 0x213c07c80fb0126)))) (q (q (q (w 0x101445b802d119e 0x5fc2348947122e 0x3d0c4d14093825a 0xb1445b882d00a6) (w 0x75422440f9919e 0x23d207cc0f901f7 0x14c39b8ee30862 0x39a41ef855f105a)) (q (w 0x3c0404980f90fd6 0x11a44a3812d02fe 0x245c20288b7005a 0x9c34782128127) (w 0x914098402788d2 0x325407cc2b9069e 0xd3c115800b1916 0x4b6115802704da))) (q (q (w 0x9b409681210529 0x9e234822b004e 0x4b61c6817b0d3d 0x3e7a0bbcaa11191) (w 0x17ec740417b9a72 0x15944e3898c835b 0xc9420c801e8367 0x1dfc1e283c71a5a)) (q (w 0x129c174401f8e66 0x7061a98984836f 0x30439781ff0731 0x4342b285630a7e) (w 0x10ac37c84b683ff 0x282423f847d0802 0xb340ff85a50efe 0x43409383c70786)))))) (q (q (q (q (q (w 0x1bc40dd898d032a 0x6bc29e853b0e7a 0x14dc57b41af893a 0x7fe16982cd0bba) (w 0x18a43138287003d 0xc39981ff078a 0x1e3c0c9840112ae 0x12ec2b285430df2)) (q (w 0x327430385a5096e 0x1e243d6847f08fa 0x14f429d81af0eb6 0x14dc3134003893a) (w 0x6be3ad87ad1936 0xd54093895f0731 0x1cf437883c5078e 0x1b9c0c84127835e))) (q (q (w 0x12bc2ee81450c52 0x49c0fe820103c6 0x1be4397878f0802 0x158c174853f0976) (w 0x14f429d85650ace 0xc0438083093a 0x16944e68432824f 0x3f407086ea835f)) (q (w 0x35345a1847e81c3 0x22fc0a5889e81fb 0x7fe26f86d483fb 0x9d2100c0bd1001) (w 0x6f440c4229993e 0x30320decfb50fa6 0x6c208ec11d034e 0xb411bc1a90166)))) (q (q (q (w 0x4740168c99023a 0xb411b8c98823b 0xaec12283f4846f 0x5642ae42458572) (w 0x69c3a9415989e2 0x1df40df802e84bf 0x97c0b28155053a 0x69c503811d005a)) (q (w 0x21a4266885882cb 0x69c503811d005a 0x32da12fc23702ca 0xb412f81a71866) (w 0xcc20b2c23702ca 0x69c114425f805a 0x71c2e2426384be 0x98c12f802d034e))) (q (q (w 0x32c1238036838f 0x71c65b40c7818e 0x14e41cf40cb805a 0x71e14885ad02fa) (w 0xb40e381bd0179 0x69c2d841c7834e 0x32c0b281c7048f 0x6fc1798824838f)) (q (w 0x2164106820b0412 0x3edc08e802d034e 0x45c51a41bf834e 0x260c2fb8dc284c7) (w 0x275c3b182c70c3e 0x2154106820b0412 0x98c42c81fb03ee 0x6fc03c809702fe))))) (q (q (q (q (w 0x47401688c5036a 0x351405e84cf092a 0x32c0b28247097e 0x4479740bd838e) (w 0x2f60e380bd034e 0x2f401680b30351 0x32e05e802d0362 0x32620b2c2b302fd)) (q (w 0x2f605e802d0196 0x1324065c5010155 0x100c004852a836b 0x26c0bf41bf9512) (w 0x71e175817e8137 0x8dc0d382ef0179 0x30bc7de885883ef 0xb40d380bd046e))) (q (q (w 0x2cc65f41fb823a 0x2f411b8c2f10b2 0x7ec08e802d034e 0x47612f80bd83ee) (w 0x32dc11481cd0b89 0x8dc05e811d08d6 0x2fda05ec1a7005a 0x4244bc411d89da)) (q (w 0x7ee130817e83ef 0xf12052c0a502fd 0x2d947aa4209870a 0x8de5ff817e8453) (w 0x2422123c23102fd 0x2ec4492425f92d2 0x7bc154426184be 0x392445d426383e2)))) (q (q (q (w 0x1a84153426d917e 0x7c31442758552 0x29c074401f893a 0x125c2b985a4814f) (w 0x9e629f82e681d3 0x9fe07483550d76 0x7a143c0c105cd 0x7e39982090f46)) (q (w 0x23d4104c38905c1 0xf9c43b42938fae 0x302c0d841ef83de 0x84c0bf42a7834e) (w 0xace2b38bb88427 0x272c3df86430905 0xe2439987350e46 0x9f42fe8622856b))) (q (q (w 0xae65c483c284fb 0x6fc1cf42bb8bf2 0xd3c188824485bf 0x486090822b1952) (w 0xb9e16380890175 0xbbe27184af0ec9 0x63203bc07702fd 0xdc45e48bcb01b2)) (q (w 0x255c4e887330906 0x6360a583890dd2 0xa92181ce2d02fd 0xc640c942a585d6) (w 0x23d404481868623 0x278c1318050830f 0x138418480e084c7 0x304265848d169e)))))))) (q (q (q (q (q (q (w 0x49c2b182e90972 0x14ec0418087035e 0x228a001c53d0006 0x26b427940e1859e) (w 0x1e7424541278b4a 0x158432287950962 0x257c56782330dd2 0x18ec20441af8862)) (q (w 0x2240bf852f0046 0x122a011c14b1dca 0x283c3ca812b0c8a 0x1ba42468806859f) (w 0x12c425c879d059e 0x6bc08480230ac2 0x376c493886f0fc6 0x52c310866d0b42))) (q (q (w 0x125424b8499093e 0x199c1d686aa8047 0x397c5fd821903ba 0x209c127817f05d6) (w 0x159c3f180790112 0x2ab45a888710abe 0x52c3368ddb0862 0x1a046e985a90046)) (q (w 0xd742c640238d2a 0x2d742c6820c835f 0x16bc31d84ff0266 0xaf41a987e302fe) (w 0x2f2c5e486df0112 0xad403c866d0b52 0x3a542b28673038a 0x374c0a58f0d0712)))) (q (q (q (w 0x153463940238046 0x381410c420d99b6 0x132c66042198462 0xffc3df87331352) (w 0x183437489570ba6 0x4245ba424f8db2 0x3b940a48145049e 0x10c410c817f1d6e)) (q (w 0x11a42a688b105ee 0x22ac24a849f0fa2 0x159445188af10a6 0x118c1de83b7116e) (w 0xffc08e4145831e 0x3adc54b80510326 0x228c42988ab031e 0xbac10c40518de2))) (q (q (w 0xbb43e883a5023b 0x5fc234854d1162 0x28243df8b7300a2 0x1e243bf87810e7a) (w 0xef41db81450b4a 0x159445188af031e 0x76a028c463116e 0x3c040c38e490b9e)) (q (w 0x23d44a3802902fe 0x51623184691282 0x47411883e31be1 0x4b413f411d8a9a) (w 0x27443df877f06ae 0x255c439892b1012 0x39245628ee50dd2 0x1b7c08e817f0112))))) (q (q (q (q (w 0x52623485650296 0x61e11883e31b8d 0x76e26b81090a59 0x5fc12b888f07ba) (w 0xe240a488ef030e 0x714234854d0aca 0x61e084878c8293 0x52424a8e570b4a)) (q (w 0x3a542b281c5076e 0x1440a581450712 0x9fc3ff40238046 0x5160118dcc80a3) (w 0x98c502875b1bb1 0x127c08e41498112 0xe9408e4219892a 0x1cca127c7db0463))) (q (q (w 0xba65e582cf8336 0x2b609a80ad0171 0x115c3998bef1d45 0x1b7c4ab83fb0a76) (w 0x64c1348ae310e2 0xb2c1688107015a 0x2c403e81eb05d2 0x63c3ff8219049e)) (q (w 0x2b62a68917114e 0x41e485886300a1 0x8840ff84f5050d 0x64c53180d9028e) (w 0x1ccc4ab896b0db2 0x3a40838bc9134a 0xb0415f84750f12 0x5fc044825714ca)))) (q (q (q (w 0x5f41db8545015a 0x242c431890f0a36 0x118c48b838911ca 0x5142348911114e) (w 0x51423183bd0046 0x10342044023831e 0x2b6060852f0a96 0x7a083c6811e19)) (q (w 0x19b4777886f058e 0x395a0a2ce4912ae 0x61e24e8cd1030e 0x41c1c485651dde) (w 0x7fe2d48dd30296 0x272c4af81db0255 0x1c5428a41db92ae 0xc2a5840d0812))) (q (q (w 0x158c0ed877f1a5a 0x12742188aad0ac2 0x3bbc6ed892710de 0xe0a5851b0cda) (w 0x127421885651559 0x3bbc6ed80031282 0x18ec2d48dd30cda 0x5fc0a285a88007)) (q (w 0x8c0ff8dd30006 0xa0a001cdcd0b42 0x1dfc50487890de2 0x3adc16380ba828b) (w 0x7fe45988a3031e 0x11a2110ce951db1 0x1724092424f8006 0x22dc2b281ad0b4a)))))) (q (q (q (q (w 0x22cc07088b108c6 0x2f42070c8af1146 0x19437684d70eae 0x424056406592be) (w 0x76c3bf8d2d00ca 0x4ec43f89370a36 0x15842b18083010e 0x252c24e8aad10e2)) (q (w 0x1960a589470332 0x250c28489391bbd 0x15940c3814b031e 0x52c23180650712) (w 0x449d406581c2 0x1d5c13a8d4d0ba6 0x392404486ed0e1e 0x6070806502fe))) (q (q (w 0x2f244af858f0905 0xb3439e86f10d82 0x2a1414c87c305a6 0x23d40f383891d3e) (w 0x118c47788f111d2 0x882000c0e10002 0x38400081c508c6 0x60018023049e)) (q (w 0x1961448e5f0261 0x38645e4832909d5 0x1efc52187330d36 0x51437486ed12ae) (w 0x1752056c389032a 0x1e8c23a878b0bd6 0x2b041118b7d0f5a 0x12dc38185d907f6)))) (q (q (q (w 0xb4c17385290926 0x50c0a387b7059a 0x43470c854a81c3 0x282405681450f46) (w 0x21c1ff80fd00e2 0x1dfc02840718a36 0x218c0c88b7b12ae 0x1ffa028c3891216)) (q (w 0x26dc0418d2d0182 0x4240e989790326 0xb3403880e100a2 0x15cc2b787b705a6) (w 0x245c1c481270bf6 0x239448988a708c6 0x243c431890b1686 0x476784691222))) (q (q (w 0x534000c0230006 0x12e424d82da8007 0x9544c486bb05b2 0xd541ab856b0ad2) (w 0xc746ef83db06a6 0xe24484891910ce 0x2d1c11887dc8047 0xa7c4008023031a)) (q (w 0x97c48489191152 0xf72011c621123e 0x5fc5b08257031a 0x118c49283890046) (w 0x2464454818f076e 0xbf448f890911ce 0x23923a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4543799555341866698364608638615583),(1,4766920919889800492339804615475231),(2,3874275668825586860071),(3,9298140915526728638496),(4,14161666199),(6,927837191421534355),(7,1695879),(9,98967590600843),(10,98967590600851),(11,657604719695413264),(12,8597196169775274377330),(14,16980517071),(15,68457533947777467473525530541443792928),(17,328071086174460942909620571096738953429023),(18,1022662088029581465168818470943),(19,15772016775),(20,9298244509314415820914),(22,193),(23,123709488103448),(25,8302030249090315984943),(26,50180425894265383641185104880162127906),(29,2535581007247792759326507889188896),(30,1085463729074856075),(31,55497419007053436558229603100800909382),(32,8892299030710069952686),(33,14698537099),(34,309519165923789312967666040849),(37,14362001441),(41,1135012671697158205),(43,7707939643711617854771332781965404),(46,8265073695707525283873),(47,11946737721),(49,12550824087),(50,1058444880223805582),(51,936862535705043083),(54,72845898136035275971076235),(55,130871754289266088239955982),(59,1053956124741525550),(70,27808651527870649867649038),(72,716157013214765191),(73,9298244504369499177074),(74,131955691249864),(77,113809185431598),(82,1085470326144426030),(83,8855369496720516964464),(85,134154512908402),(89,15100780689),(90,14228750536),(91,1080983771699372183),(92,981886983817388059),(93,34155954793723862473629710),(94,1761313),(95,80273610948695),(96,16617317561419300461217300369379508230),(97,7637740264971633303691),(99,62871522038245865408266374),(101,117112082677874),(102,97868213043343),(103,842268247806033966),(104,864753807128240192),(105,539789010548616072404778049552),(106,58654213782778251633642296189116481565),(114,66498742345067554189582476),(115,8634058125027579117706),(116,12987070831176561827872),(117,343044507239979073989135416893476788502544),(118,41875550185329618828039415127968317470),(119,1085484072456216710),(122,8043708259925788049435),(124,6641616091039369707662),(125,132506251944093),(127,118210050777247),(128,139103322218696),(130,3166841946426044148029137236295895989476368410),(131,15771598963),(136,932341340871843987),(137,7932942225991166812295),(142,8892285521009960697872),(144,968370136682651762),(145,8302003220902328230038),(148,8855085735304879136783),(149,104576031409769848825667615),(150,114859537981668596111482906),(151,102815881322631),(152,810744151738220686),(153,8892389088408227872910),(155,123709286916303),(156,1558330689396105298),(157,968376186211197042),(159,132506990543049),(164,17115838884785441999624115487615746079),(171,1139543210768990366),(172,8117553798961654112403),(173,43223045924703183296651290),(178,792727004046802990),(180,557139818393957665187208216715),(181,132506252378321),(183,121509928083591),(185,9298023791699646570557),(187,8633941019883402027051),(188,138554639982707),(189,512560072930688757814973808778),(190,995415378846400626),(191,1425454),(192,15033327712),(193,86441406191734919298015257),(197,9298244509316899528908),(198,47688589932264868859384327928994324503),(203,15237492540627860709402),(204,9298212975317508284491),(205,124829523335493560442282001),(206,309514329630111447007919161370),(208,121510733349021),(212,105563720744993),(213,1085491219147604110),(214,309519165923820841466545692704),(215,14429888659),(216,105563720646689),(217,309514329630138465305336471566),(218,118211795632242),(219,117269973917192983598030929),(220,3579082724898160951313),(221,10551947481160811274251),(222,864776900026048537),(223,14430101705),(224,11806749435231946006560),(225,1013431425616298014),(226,14362820694),(227,132503030603822),(229,12550865062),(231,123709018407069),(235,792676968012324879),(238,1941675),(239,139103053611165),(240,132506252443860),(241,15089589791725851959306),(243,9298140911124588765262),(247,11142914320168420458531),(249,132505379938511),(250,91819019944070),(251,129357461045743319318216727),(252,98416089710726),(253,102815948431406),(254,8043645209524696244251),(255,4868288392391437480103747749535775),(256,14429192216),(257,18943669410322057190275958781101072418),(259,14905419600110310195234),(260,309504657042841293923350167569),(261,95117554827398),(262,1085469776321331258),(265,837752003123634222),(266,58032387354604975325405231),(267,48060520500441234064810012),(268,72845602839461274088775759),(269,7896143326083057836171),(274,1324114368224616454),(276,309514329630174497402702463008),(278,932332544577454225),(281,27506087995559712257204246),(283,1085462629361762350),(284,20771357879775374448641879478292946970),(285,139104395993248),(286,93468018221102),(287,6862972504228286742643),(288,11678310537),(289,139103321858221),(290,833264898855452814),(291,132505111175214),(292,10469924892),(293,8043735295270669844595),(294,309519165923766788373600247825),(296,8043748806619307769971),(297,1085497266796888209),(301,102816351092904),(302,1794151),(303,8265123232001669980187),(304,343041848662213785122819237991125008777247),(305,1072086299564922611997035716622),(310,5801308950768269715189291750260767),(311,557105359801759038414996586510),(312,7464206541237453734074509424951330),(313,2072666),(314,747788327911460495553596801038),(316,8276094665860160089348510792810521),(317,87421711687744),(318,111234531356220838533414989),(319,3925101312742167678799194081404364583195639833),(320,1085466478256726191),(322,71333560143779537324466315),(325,87421711687815),(326,13825138766),(327,9298023808194401697969),(328,123708950970525),(329,41874860400153510006591727773377880090),(330,14362820723),(331,7464550728467797728579036809797680),(332,37782916774043986778521632),(333,8855365002463449587776),(334,8080538682834816122944),(336,94902890714776554564698127),(338,1085497266461335697),(339,8302025738899659407393),(342,71335294263840300300902575),(343,940939013525403961419945697309),(344,71635385522569407101362208),(345,29319808766378283138105373),(346,6510963002542203947807878729392159),(347,8634004010904221769771),(348,37783211994006760236449824),(349,71633467020638500919115808),(359,97024229484357089424039953),(362,1085496716772876457),(364,2271877479334687806636249575604240),(366,810745251450986635),(367,1013431426623332509),(368,19647258389713345988214801),(369,788217356501565579),(374,37782879903088132489469969),(375,282276323961615239049438642182),(376,1013431426086076573),(377,123705796829329),(378,37782916774041237999403034),(379,8892168412026620747834),(380,458071970269077539887304269856),(381,7084346957107501006992),(382,14362820711),(383,76170960707363512923046074),(384,67708000345700844627566736),(385,113811265740846),(387,14698135582),(389,34155069282443883503108113),(391,34156139261156903793131568),(392,136129065523966911064279942117222217105422),(394,13577312604387119996975),(395,12013690994),(397,15570804917),(398,309512515282083774287235506198),(399,8633913994994620162220),(400,98967590625448),(401,8302003222002040750194),(403,309514329630138468605683433504),(405,12987016787981905428497),(406,7707625168855826912316079257256008),(407,2398346971400487780369),(408,123158188490785),(409,1085466478256726161),(410,13577853039091116417041),(411,12765583798203610259485),(413,936862532618076299),(414,1080992018103337110),(428,1058459723630895255),(429,29079742750146929419105613692732178458),(431,279806791223248854758038175773),(432,1080969475833340048),(434,123709823811729),(435,113810125045895),(436,139103322120399),(437,111225787599529899735916561),(438,19647110820264355939172366),(446,6973711529761297465501),(448,123709890977992),(455,64986219916900675764797586),(457,1072086299564918101250582765585),(459,1134992874849968189),(461,14697709670),(462,1013428127618678984),(463,123709890822301),(464,1794162),(466,132505379938449),(467,16107659376),(468,5111721873477040855380016698351648),(469,1080984870673580113),(472,132505312788664),(474,1085491219684532338),(475,118211795861618),(476,118211594559694),(478,9298140915528608497696),(479,7362824205291480153206371719323709),(480,1008875042853593179),(484,41875550224951558102990071812973871160),(485,1013431426623324360),(486,37782879876059936313434141),(487,343044507442738779007729504566237886537760),(488,326708294806515845435940535640251162910752),(489,27808651491857247890653210),(490,123159664443481),(492,118208171581585),(493,18136064199188913963876374),(496,1002817873374779577945752330262),(498,8855419042361449373723),(499,11142342363015744405542),(500,123705729720467),(501,8302030246898272804978),(503,132506252288176),(505,16107872370),(507,116562259992721),(508,117661636976779),(510,1288112508703596558),(514,1532018),(515,98967590600871),(517,8892172915076358291622),(520,139101912785034),(523,41875550224943700084874300167228350496),(527,279807093454649707523289243680),(528,1013406134097363089),(529,6457139636504540332166),(530,123709756670152),(531,132506252435616),(534,123709823811791),(538,2535541388329872973888874172645402),(539,10551893411576533925905),(540,97866602299439),(541,14429634631),(546,1085491220020125810),(548,132506251952285),(549,8633913987295756763182),(554,130571921334488659189694543),(560,1012672734756945604285812719641),(561,2072690),(562,6369256037378551627566080588136495),(563,16107921520),(564,1925234),(565,123158187483160),(566,8296297847301297351307029624668192),(568,5111761502069282085085691826634816),(569,1085497266058666129),(570,8782565638935674197615564604915744),(573,788217356501598353),(576,309514329630138468605683499040),(577,94905288935630121780789279),(578,16107331696),(580,544759813907237043329574289551),(584,264949393471234821048244518918),(594,4746559263987459479714847820873754),(602,264946674421302465400494309390),(604,1837523629186318408),(610,16980549746),(612,118211795902578),(613,1751918947952836614),(620,34458075608697675058839570),(621,309514329630174494103362068497),(627,117112149532786),(629,4317051569790144544820),(630,14942272545964605792262),(631,134704335839346),(635,4169432591649756012561),(636,255045873156951779398740230154),(639,1135035763589070963),(640,16443416690),(641,309520072249192106574746091552),(642,968387183005393050),(643,34155991763778153507848224),(645,132503030833198),(646,138554036093043),(647,33853944816845430664527916),(649,15053106169082507141192),(650,981902930495455347),(651,56826155070416369027793036),(654,111225787599529898595065903),(656,101165741269106),(657,932341891634405515),(658,138552492499059),(659,14942074387581001416719),(664,5111746643766496111482519551737903),(665,12987070831177098764368),(668,981902930294153331),(671,15052993577442018426905),(674,14429610098),(678,1482866),(680,123709286514833),(682,15200626076826045120544),(698,981902930159935603),(701,93469629595694),(702,132505044328562),(703,837760800223543411),(707,1135039061721415795),(709,138554036166771),(714,1103501769634365555),(716,1135030266232520860),(717,9298239978227333652595),(719,97318390079534),(720,1753203),(724,13825368142),(727,837770697506103411),(729,14295695541),(731,7785363764303700738163),(732,86444025976190899132301334),(733,12322933991431280402446),(736,309517351501898090115840081937),(737,950361787097858163),(752,65894390196772981538078835),(753,981900729592725619),(754,131957033337000),(758,1135039062325395571),(759,34156139369243294849949728),(760,67706930105748257946779681),(767,9298167939323516395550),(769,120410952876146),(777,1080987069696835665),(781,124531165899514514426519584),(782,264943047090355745753244368913),(790,15033589856),(792,67707483715244299234992161),(797,968376186211197043),(825,2535585955985303143781221217329166),(843,14430150803),(852,842260551895662620),(855,963884133267914886),(861,15089887040847405711394),(862,16980516942),(863,3514655),(867,87421711704209),(868,3318029),(873,9298244509318241820880),(875,963884683359748235),(877,34155069282441684479819793),(878,95668250337427),(879,3579082724898160984081),(880,3416349),(881,3514653),(888,3547423),(889,121510465020110),(890,14429577351),(893,3186983),(898,3350823),(899,579421832738865770831304278150),(901,19647258394225192691089440),(903,3481903),(906,16980508885),(907,34458075442046894512341010),(910,2535581004225145997741678519263246),(911,526983834202693650),(913,3383611),(916,57491484122092335728539755907505143818),(923,123708950962321),(926,3547457),(927,1085496714558021771),(928,14429831315),(931,711649014735487006),(932,80273610948710),(940,3514703),(953,27808651527885493341773846),(955,3514715),(963,1053922586415644778),(969,34156139382775536758947882),(970,3416427),(976,26296350451642499535708185),(980,264946977058590268120166260767),(987,34156139261156903793066016),(989,9298212975316300472413),(991,3416445),(1008,29319845682389375690997777),(1066,837749804301860922),(1068,864771402066083904),(1069,132505983885488),(1074,981864992377716826),(1076,1008886590141939808),(1077,986405980098650317),(1078,104879849167558158858846234),(1084,579422739580835977735416905862),(1086,9298244509316563935374),(1092,932333094467453073),(1093,11142306355109513519118),(1102,87971601793171),(1122,123709286916241),(1141,41875428490876226608705872226968625199),(1194,113813011112078),(1195,3383583),(1197,4612203982417885093917),(1199,10551947470165694996502),(1205,3383599),(1207,981886980193509403),(1208,132502896582795),(1209,1080943082252017745),(1212,129360597014754399646646298),(1218,11806425149669892284448),(1220,455589439917763151975300726815),(1221,12482961466),(1222,10551947470165694996494),(1225,1008911880251637793),(1226,1013406134097330321),(1227,118208171557006),(1229,13423141001),(1230,118211527385238),(1235,34154552733070276633559054),(1237,19647258394216945615552526),(1239,132506252337312),(1240,932341340871843994),(1241,963850593868234838),(1243,3514721),(1246,29319845686888028321480733),(1249,264946674421302480245042307086),(1253,3383643),(1255,2842939),(1256,3416379),(1258,309519165923766794971609792538),(1259,1134987379708313724),(1262,29319845722916825407553568),(1268,932333094467510411),(1269,932347937941610635),(1272,788217906391629963),(1274,14698602643),(1276,82473171107974),(1277,842260551895662682),(1280,932341340804694166),(1282,19647258394225192422604814),(1284,3383631),(1287,3416411),(1297,837755299443515453),(1301,139103322202320),(1302,842269899086766219),(1303,932347939015483531),(1307,95668787273862),(1311,837756402579324955),(1313,3481969),(1315,1135030266030686301),(1316,1080987070167130256),(1317,309519165923789295375412863002),(1321,37783211921949166198521888),(1322,1085495614979235974),(1329,11142315338119445266446),(1330,19647258394225192691040270),(1342,6368958896100940945220405467365416),(1343,132506252443855),(1346,14020088508102268911676),(1363,648580475593957425),(1366,240188176272882659873069162527),(1369,16376529096),(1371,720663361889640587),(1376,13577312604388663763017),(1378,309512515282083774287235506190),(1380,4612172457219889520669),(1384,18136064199188913963876366),(1386,8855491084563197567006),(1396,12765709902292852490266),(1397,114363102093451),(1398,29319845736440270149648410),(1401,94904624852840169098043423),(1407,932332544376094859),(1409,309517654397557380915957006361),(1410,96768164479022),(1412,309514329630174497402702397472),(1420,8265123242997524987979),(1421,118211594535112),(1422,963884683359764680),(1427,1562802403186180128),(1429,15906644173),(1430,708167595791243854139286085654),(1432,114363102224523),(1434,118209446469678),(1435,9298240005718076661856),(1436,66498742218955219549765772),(1442,15101173963),(1444,100953238753930244409393231),(1447,123616834470152191827386402),(1448,24181431311140196295327761),(1449,981886983818403975),(1451,34155069322960336895287313),(1455,109412398870107956041179215),(1457,1878069771875614780),(1459,4612208486017445355549),(1461,309519165923766780676683456544),(1464,11806479192865420779552),(1466,64985297241889629805297678),(1469,19647258430245742634549270),(1471,117269494144196338226946082),(1479,34458075581661781965504552),(1485,14020088509751939129436),(1488,1558361475721682970),(1496,37781330205425513064038426),(1501,37782916796570231252451357),(1503,1085484072388919469),(1507,12885844032),(1509,11806479192865622065184),(1514,2072757),(1519,37782326473739374294351901),(1523,34155991763780352531103776),(1529,128107534762190),(1530,544757697290793402271590924428),(1534,309514329630138468605683425297),(1546,94905289007702009469853725),(1547,96768432914478),(1550,19647258443765338347929626),(1552,8633913992245169840270),(1554,309519165923712737481087778833),(1555,788210208669253766),(1559,968376734960574611),(1562,72543814313632103021019278),(1563,936862535705018507),(1567,96718677547955175890878481),(1568,87421308977238),(1572,70427825131357038657519750),(1575,14832804024),(1577,12885614656),(1579,927828394320977935),(1581,13577312602188029493265),(1584,16107880560),(1587,7600923336362504347663),(1594,788217906391597191),(1597,810742502202261534),(1598,309519165923762285324668370958),(1600,7084337941660231131200),(1601,856720401243413320762238025787),(1603,7084391984856363483200),(1605,6862977020473640075402),(1607,9298172442926029996188),(1608,2398328957001978265617),(1612,123158188507169),(1613,12322906976431257542726),(1614,12322906976431257542670),(1617,118208708395143),(1618,968370137823658119),(1619,968361340858089606),(1622,968361340858146959),(1624,968383331963191431),(1627,123158188392481),(1628,2957607),(1629,1625855543258439686),(1635,8892141388779454971934),(1636,129758144315562),(1640,12987016787981905813536),(1644,10604142622),(1645,1974441),(1650,8634058098081557733406),(1651,12765628834750780792858),(1654,9298140884736309698590),(1655,8043694749126906568850),(1660,118208708296839),(1666,1080981022584717456),(1676,37222278570141407825091914340938940556),(1680,1135039612953428137),(1686,12987016787981637378080),(1690,14362820666),(1703,12349202567),(1704,11843372707404541820988),(1705,309519165923789313519502458912),(1706,87971601817747),(1707,579421832738865784024302960774),(1711,101165808476307),(1712,788217906391654539),(1715,828758549375107210),(1716,788217356098846858),(1719,932341339932188702),(1720,842269349062525062),(1726,932346289680801930),(1731,1080969473349263407),(1732,62871780364736984255660168),(1748,842272647530389643),(1752,14027399352),(1764,80273610948723),(1769,12483190842),(1770,101164868780166),(1773,15704416362),(1778,98967590600806),(1782,34155954789203220348674062),(1783,225322920576877649162462814222),(1785,264946673867810079443064709137),(1790,11806425149670160719904),(1792,197919140020263),(1793,123708548309137),(1794,132505379643537),(1796,87421711687819),(1804,111234162421339913628229664),(1807,43221496398194944313212960),(1815,12322861933837510909966),(1819,1085497267669303441),(1821,10551893420373096783894),(1828,86441553765684210439553055),(1829,282280555386464868729791021074),(1833,106390084321065885076029457),(1836,12765583798204147130397),(1838,132506251952273),(1852,11585037196439035723823),(1853,23878683284360327426474001),(1854,7600923328665922953231),(1857,9298140877039728304144),(1858,792357796324418850233786949664),(1860,309514329630133965006056054801),(1872,15705227370),(1876,8043645193034236928064),(1882,8855491099955487432747),(1888,981883686357368922),(1889,14362591262),(1895,14631485530),(1900,16913186940),(1911,16107069552),(1913,9298140900131283918875),(1915,1085481873164558512),(1917,118209916354697),(1918,72845455256518530608226440),(1920,9298212957725321977899),(1939,14362574876),(1942,87971601719431),(1943,968361891486384273),(1944,87421308977267),(1952,113810192195719),(1954,8043618171438351753274),(1960,981870487519322139),(1961,102816350814342),(1968,9298240006266692165771),(1974,986406526565703814),(1977,14020088509750529499165),(1979,968370137823658123),(1984,1085463728873414795),(1996,11585361481450796834863),(1999,7637740263871517638790),(2000,12765561280206010277919),(2005,128106930692230),(2007,13577312604388730609711),(2008,309519165923708233881460408337),(2010,85771571175457),(2012,1080943082922844193),(2022,116562393989269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262424182d3171d 0x1ba41a9825513a2 0x257c18e83db0466 0x36c17740518712) (w 0x6ec3bb80870256 0x4240c68979131a 0xe244ea856900a2 0x24644338463124a)) (q (w 0x2c6448488e70a36 0x604011892105fa 0x247412f8003123e 0xc42000c0011152) (w 0x249c4378827147e 0x7741294003831e 0x1f8c3a48f8105d6 0x4240dc866d0047))) (q (q (w 0x157c37985530a5a 0x20e2728b1a80e3 0x6240c283391f99 0x110c0ae806b0aba) (w 0xc2bb8826810f 0x2c40f58086815b 0x1d240418023016a 0x8c03e80ac810f)) (q (w 0x20c0c78941010e 0x374c31d80710cda 0x4341817913ea 0x37941ae80408047) (w 0x1f8c15e8e051a42 0x95c1c48e7b14ca 0x1a343368ddb1282 0x5fc04481790106)))) (q (q (q (w 0x43418dd30046 0x20c2c340238b42 0x19641aa82b880e3 0x10342898b4f100e) (w 0x17ec3db8d5300e2 0x249c34189410712 0x376c777849d10de 0x16ba038c66d0d1a)) (q (w 0x1c46e9408786c6 0x16a42d080230002 0x18da011c0010742 0x6842ef813f0562) (w 0x8c0c040718abe 0x2fca000c0010742 0x2f7a011c67d0762 0x3865b3856d0c82))) (q (q (w 0x2a4088817b1841 0x394c4a040fd9362 0x13ac102850e8223 0x49e1648044824b) (w 0x13dc164807f1115 0x3d44673893a827f 0x323c0e14143921e 0x51622485ad084e)) (q (w 0x10942d585df0da5 0x89c0bf4147897a 0x576132817e829b 0x5fa0bdc22b02fd) (w 0xa7c05740a38146 0x616172817e815f 0x5fa0c3c26b02fd 0x25c0bf409d813a))))) (q (q (q (q (w 0x286050817e812f 0x5fa054c0a902fd 0x28bc0bf418d8556 0x65614f8a36831f) (w 0x8fa0d0c21b02fd 0x309c0bf41b9853e 0x74e663817e8377 0x5fa0edcc8b02fd)) (q (w 0x35bc0bf42059902 0x886500817e8437 0x5fa111cd6702fd 0x35f40bf42279ad2) (w 0x8c614f8a548457 0x5fa119cd8902fd 0x1c1c0bf423f932a 0x996624817e849f))) (q (q (w 0x16da134c2ad02fd 0xa7c36e426b853e 0xa1e7b0817e8507 0x5fa144c9f102fd) (w 0x3ddc0bf42ab8846 0xac64b8817e855b 0xbea120c29f0481 0x4cc0bf42b9853e)) (q (w 0x33614f80cc8267 0x5fa164c29f0e81 0xf40bf41318262 0xb2e1be817e807b) (w 0x5fa061c0c302fd 0xc7c0bf42cd8e7e 0xb4e205817e85a3 0x5fa16dc35902fd)))) (q (q (q (w 0xa040bf42e5945a 0xb9e6b0817e8503 0x5fa174c42102fd 0x35c40bf42eb994a) (w 0xbee1c7817e85df 0x5fa188c35b02fd 0x148c0bf42dd85ba 0xc767cf817e8633)) (q (w 0x5fa07fc0ff02fd 0xa7c00642e385c6 0xc7e23d817e801b 0x5fa014c02902fd) (w 0xa7c020413b8276 0x3e607c817e8083 0x5fa122c24502fd 0x9c0bf429f98ea))) (q (q (w 0x86610c817e804f 0x5fa053c0a702fd 0x21c0bf406580ca 0x47608e817e810f) (w 0x5fa07ec0fd02fd 0xa940bf43298c76 0x486090817e854b 0x2ea025c0bd0095)) (q (w 0x2c9c673417f80fe 0x3864ad80e08673 0x1f8a082c1050b49 0x1c5405a4359899e) (w 0xbc4153435b8aea 0x75414842a7834e 0xbc60168c988523 0x3ed2153c2a70351)))))) (q (q (q (q (q (w 0xbcc0d4437d8e6e 0x10fc1348634871f 0x186a134c60f0966 0xcb21ccc7230e66) (w 0x69c4d743ad8a1e 0x5e404180b48763 0x40608085aa8107 0x21020b0c1610441)) (q (w 0xa9a076c02d01da 0x150413943bb805a 0xf7604b8cb687af 0x9c20f7c1f103dd) (w 0xc7a0f8c5fb072a 0x6645a8415582aa 0x3bcc42788f50fd6 0x7244074271909e))) (q (q (w 0x142c5df431f8fd6 0x7cc435818a87bf 0xfd64c5804a87c7 0x7263f281c91011) (w 0xc0c0ed836101f1 0x7440a7831d02f6 0x88405481a3005a 0x57411e40f985c6)) (q (w 0xad400a80791796 0xe242b281af0ce6 0x2504423890f0e92 0xef433688af118e) (w 0x3c3408087005a 0x60434082870d1a 0xd7403281ec829f 0x68c07c82870456)))) (q (q (q (w 0x53c05482db0d02 0x167c1194065805a 0x1d407281eb07ee 0xd6c01b83f103be) (w 0x21c007802d0aea 0x1d61d7868317aa 0xc443f180d50655 0x159c00180790556)) (q (w 0x1d40f48a23104e 0x2474423896f1bca 0x22bc463886f124e 0x1a0c77785a10cda) (w 0x3c0168bd504e6 0x27d40dd4003810e 0x1d627f800f0086 0x26c3f189731849))) (q (q (w 0x231c4a0891d00ea 0x3bbc2d0866d115e 0x19401680031bb6 0xfdc03982328007) (w 0xfc401b81ed0b3e 0xd6c2ba81a301f2 0x4c4007802d023e 0x1a0c04380a917aa)) (q (w 0x5840dd4075852a 0x3560548043044e 0x3c001807509fe 0x196234800380ca) (w 0xaf416e80450fa1 0x53e18c82d080eb 0x22dc4548075114d 0x20b203ac8b11166))))) (q (q (q (q (w 0x6220aeca47137a 0x134556855f03d6 0x586016842919de 0x135423781eb01c9) (w 0x25542478c351492 0x1fac256815d02c2 0x39601688cf122e 0x23243e98045117d)) (q (w 0x24441b587da82bb 0x1164209872882c3 0xc9c2818299150a 0x15940a584351612) (w 0x272c3df8a4302c2 0xe2439987350e72 0xb4072815d1796 0x396076803908f2))) (q (q (w 0x10d45d885e90531 0x244c4a583e50aca 0xb407288cb1286 0x78c10040e581da) (w 0x116c2b484b916f6 0x1edc14c84ab06a6 0x97c3ee83891312 0x24644848b37124a)) (q (w 0x394460892110ce 0xa3c16e80ed00ea 0x6ec01c814f057a 0x1534231802d0a8a) (w 0xc032800f0742 0xc23183a1077a 0x1d62a283bc80cb 0x1c7400b40e590aa)))) (q (q (q (w 0x29c43289d710d2 0x1d4050809b00f2 0x2841d080ed01ca 0x3c23180650136) (w 0x30c0f640178006 0x265c18e81a301f2 0x2a40168545023e 0x165c5fa4065801e)) (q (w 0xd1c05581ed0a02 0xa3c16e857b0012 0x16402684410442 0x441fc8289029e) (w 0x153403286af049e 0x3c23180d508d2 0xb400180170152 0x2615a8bca8007))) (q (q (w 0x32641ee82db0345 0xc0d3802d002f 0x3f41fc8288809b 0x3264032c0bd034e) (w 0xe001802d009a 0x1362ba86970b0d 0x1a341438dc90b42 0x9e23480270d02)) (q (w 0x53a03ac0bd0b41 0x123c5a284110486 0xc5ea83690262 0xd1407b40a7804e) (w 0x2acc33e85190682 0x16ac21685250bca 0x1abc2ad85590aae 0x10c22581bb13ea))))))) (q (q (q (q (q (q (w 0x9c03b80a709fe 0x402053c003010e 0x30e2d0857506d2 0x3b600180e58d06) (w 0x168207bc0a11b91 0x13fc07b80f993ea 0x9c03b80a701da 0x2d45988168814f)) (q (w 0x6fc0dd842d026e 0x9c03b854507e6 0x39a076c003014e 0x3b41de40e79aae) (w 0x3b605383a108c6 0x7d407bc05f1589 0x21544eb885903f2 0xb42a288650436))) (q (q (w 0x1e41d0846300ee 0x3b41de80fd8142 0x29c23180270742 0xc74191833a81db) (w 0x19f2080c545023e 0x8842bd8265068a 0x1abc12783f900b2 0x3b405480d50202)) (q (w 0x9c0018077014e 0x29c03282a6814f 0xe001802d004e 0x9e0bc85b30169) (w 0x29e0bc86970169 0x1a04099835d004d 0x3dc43240ed84d2 0x21640fc81f513ae)))) (q (q (q (w 0x1e400780a70436 0xa54001802d0142 0x1a3413486811ba6 0x3de001808701da) (w 0x55a080c1cf03c9 0x4de0018133805a 0x37220aec0a70b41 0x4dc27f804300ee)) (q (w 0x6bc00a407781ee 0xfc425983e307be 0x13fc043807702ba 0x1de00180f7026e) (w 0x35407686bd09fd 0x1dc054800f010e 0x53a03bc00308f2 0xc15880130a16))) (q (q (w 0x39c2a281ba8153 0x32e27380ca81ab 0x7cc1ef82470029 0x32e2a683170196) (w 0x32c42a80fd000d 0xe842a680a901aa 0x1dc231800f08d2 0x153405440d58006)) (q (w 0x3c0658469063a 0x1de001807701aa 0x5e0d383b1002d 0x5c03282a71931) (w 0xe03b8003005a 0x46c048828b16a5 0x10e407881b8802f 0x10e2032c11f132e))))) (q (q (q (q (w 0x5da03bc115062e 0x38244114091805a 0x18c2054ccb710d2 0x69c7a08869022a) (w 0x17413d83308197 0x15941cc837080bb 0x3b60168bc681ab 0x22078c26b0a59)) (q (w 0xb1c48789410aca 0xc3468eef0cda 0x3b43408cd90302 0x30c004c4691ba6) (w 0x12fc3f140c38d1a 0x17b41c485ab05c2 0x19b42ba894112de 0x30c0768dd30b42))) (q (q (w 0x336400480030d1a 0xb464c800988d2 0x2502004c0090776 0x19b41d440c38076) (w 0x3b41eb80f79bb6 0x3f623380090006 0x132c57681b70b4d 0x2bcc08580c10c92)) (q (w 0x255c39189b712be 0x2bca060c7330e76 0x1c3429389d10612 0x26141ab8035040e) (w 0x2041c183850182 0x201c2298c1d010a 0x2474487896f1bde 0x95c1ad886f124e)))) (q (q (q (w 0x376c2d0866d058e 0x374c00180091dde 0xd666c80fd01da 0xc07680f71ddd) (w 0xe8401ac0350012 0x30601a84628103 0xa8c29382c3040d 0x119207bc4f914c6)) (q (w 0x36c06c8fa1139e 0x3f601688bf113e 0x1ba406f89d108c9 0x227c07e81910ee6) (w 0x37e01688bf03fa 0x168c560842f09b1 0x26dc3d1854915d2 0x1c34388896b141e))) (q (q (w 0xe341c580df01ee 0x233c2fd856505ea 0x151442c80390182 0x7f445f8671038a) (w 0x231c46480911182 0x227c42b88c31196 0x204001800f005a 0x1e4a07ec009006a)) (q (w 0xb1c1f385cd0ba2 0x53e19685a2826f 0x129c25189b70f7e 0x18945f387ab0f4a) (w 0xf8406d854882bb 0x13b429389571396 0x15540a74085810a 0x9d206dc77f0f7a)))))) (q (q (q (q (q (w 0x81c06d896b010a 0x5742e685db0bb2 0x159420b83950722 0xb1c23188b70bf6) (w 0x22cc45788a9114e 0xb442988ab1162 0x272c39440858006 0x1ccc28184a70946)) (q (w 0xe2419380390296 0x1e1c3dd89111796 0x3e8206dc91f128e 0x12e4507856109ba) (w 0x141c0c884a70dd2 0x1aec407853f0216 0x3dc2fe85cd043e 0x21fc01c813707ce))) (q (q (w 0x3de1638257126e 0xd3438b822f0329 0xc1408480d906a6 0x1ccc1b9895f130a) (w 0x1c444b589d10d7e 0xe0c1c280f70e1a 0x3bcc49b8917183a 0xc12b82c7001e)) (q (w 0x16fc281890a81b3 0xf3c06c803b0712 0xc163800f005a 0x249c06140d98a8a) (w 0x36c12b826101b2 0xb1c06083bd0a8a 0x214007800308f2 0x2401a808101fa)))) (q (q (q (w 0x30e1c480d48183 0x244c1f284631296 0x21406089211d6a 0x24001808101fa) (w 0x118c4274081806a 0x212c42088490076 0x20441a8843106e 0xc004802d006a)) (q (w 0x20619281f0806b 0xd2042c3cf10d1 0x3e46e440c181ca 0x250206ac00f0086) (w 0x255c399866d1796 0x14b40848b2c81b3 0x2acc2d58511097e 0xc2ba85ed0b0e))) (q (q (w 0x3b416380d90b42 0xd40018dd301aa 0xe84060ceef0182 0xb7c02982f481ab) (w 0xef41f9842d0abe 0x24446781fd0bf6 0xb444f88cb1192 0xd406084630006)) (q (w 0x3c02048c0d50012 0x37f460e873516c6 0x195402980b9082e 0x10b4559855f05be) (w 0xb1c01683f3037e 0x30423183bd0006 0x24406a8009006a 0x1ef432a8f7281b3))))) (q (q (q (q (w 0x1c8c559855f1052 0xdc40df842d0166 0x37cc1c483f30fce 0xf94489894b18c2) (w 0x3644598eb51286 0x118c00180d50122 0xd600480350182 0x32e4700409199b2)) (q (w 0x105400d85cd044a 0x1edc532870b046a 0x213c56a83890bde 0xb1c12b809108c6) (w 0x20d441b884b1092 0xc004802d006a 0x241dd82f10013 0xe641508bca8013))) (q (q (w 0x243c2b28673056a 0xe24336896f123a 0x1a346e9810701da 0x4cc004401b8006) (w 0x2b40388158806b 0x12cc21e848f00f2 0x24744638749014e 0x19b42d088af1282)) (q (w 0x24007802d0086 0x95c0614071806a 0x25044b7891d121e 0x3b43368ddb115e) (w 0xc00d803500e2 0x14b201ac4690037 0x19ec0da84c90686 0x1662038c18b0a02)))) (q (q (q (w 0x2efc036828f1a32 0x2bac2478047041a 0xfc425980670882 0xef42a2885500e2) (w 0xe842a6800f005a 0x2401a801b08c6 0x37cc03387ea80db 0x233c48b89d7128e)) (q (w 0x6cc725808c8123 0x37c3e9807b09b6 0x22fc42c856500ce 0x146c46188c103fa) (w 0x1c4259809108a6 0xe8403680070a8a 0x2400d8463006a 0x2360168003001e))) (q (q (w 0x1f6c15e807b14c9 0x3b0412b8067177e 0x12cc1f8891110ca 0x1e1c03384a4815b) (w 0xaf477b848e8183 0x95c5688bb100f2 0x30e1c484b30182 0x19c10783b31a31)) (q (w 0x2e443280ad00d6 0xe2406181350296 0x1c42598091011a 0x153403680070a8a) (w 0xb423180350742 0x6c0048003001e 0x11a401accd90037 0x123c1628e1e80d7)))))))) (q (q (q (q (q (q (q (w 0x1d1c03384410f96 0x6d42a2807103e6 0xe6473c83051d86 0x213c1d085ff0712) (w 0x212412b803508c6 0x24001800f00d6 0x6c0168837106a 0x109435e81788037)) (q (w 0x209a01ac4bd08f2 0x25040bc80e1039e 0x55c6e9866d121e 0x2400d8035097a) (w 0xcbc3e8406b805a 0x215402980b900ce 0x151403881bf039e 0x3c016889f077a))) (q (q (w 0x6c2348147097a 0x24001806b08c6 0xaf40ad80c080cf 0x216c02980b90356) (w 0x1c40df81cf168a 0x19c00385450b56 0xb42318469028e 0x6c25e8003001e)) (q (w 0x70a033c06b0012 0x19c76185ab037e 0x2600d8009097a 0x2600483bb05e2) (w 0xc2d0811f01e1 0x11a400dc00f0012 0x4d4525881880cf 0x329c3e98aff04f6)))) (q (q (q (w 0x7140938545023e 0x233c1d08671117e 0x232c46488c1118e 0x24001802d113e) (w 0x6c0338463001e 0x5cc2b2841680d7 0x10c0e28997114e 0x22dc42a8671013e)) (q (w 0xc01688af1152 0x19c231800f0012 0x4142d1406d8036 0xf1402b892f1052) (w 0x1ef40f78e851bfa 0x1c9c391870f0e66 0x291c1b786e3136e 0x5440b9830512f2))) (q (q (w 0x47c4cb8439026a 0x10c004809f00d6 0x6c231806d010a 0xb4001800f00ce) (w 0xe241e08b6a80af 0x3a8476c8ecf0ce2 0x10c02b81c518c2 0xc016806d010a)) (q (w 0x6c0338463001e 0x6c007807700d6 0x332202bc0090006 0x12cc16a86350572) (w 0x264053843f0c1e 0xb408f80650372 0x11a4340800f0006 0x15c23482950012))))) (q (q (q (q (w 0x7600e805680d7 0x227405383010911 0x3db4653826b0132 0xc016811f00ca) (w 0x16840218009001e 0x1ac00e805709fe 0x1c4259833a80cb 0x3c08f8545194e)) (q (w 0x13045fe87e280db 0x22bc3a486d7092a 0x314c3388ecf1db2 0x15f41d0800f005a) (w 0x19403681c50006 0x2402b806b003a 0x3c004800300ee 0x1b40e2401d80ca))) (q (q (w 0x2474336867108c6 0x74035800900ae 0x10e42778ab2803b 0x3c08f81bf0a5a) (w 0x116c2bc800480af 0xa643858827082a 0xa4416385ef0f6e 0x231c2fd838904ae)) (q (w 0x31843388ed9115e 0x118c02b81c51d42 0xc016801b00ce 0x29fa001c01d0012) (w 0xe842be806d10f2 0x6c007846308d2 0x740048003097a 0x222410b822c8007)))) (q (q (q (w 0x35544f485f10196 0x3d04198805d02e2 0xa441be401b834e 0xc629804a803b) (w 0x2400d801d005a 0x3362001c003005a 0x3b4001802d0002 0x22fa00dc4690013)) (q (w 0xc45d81fd096a 0x172c3d4401d805a 0xe8445f8565035a 0xa6c4638463119e) (w 0x232c45d88c11192 0x6c0168001113e 0x17fa025c0090006 0x213c1c48d530742))) (q (q (w 0x212c420884908c6 0x12c41a88371076 0x24001801b005a 0x10241f6850c8013) (w 0xcf4340811f0a5e 0x47c19480870006 0x7a00dc2950012 0x92450483d9154e)) (q (w 0x10ec1af886f1936 0xbea025c11f121e 0x15e08f89f51eda 0x19b46ed804b115d) (w 0x265c04b86130b52 0x170c02b85e101e6 0xc00d80ed0a5a 0xa54004811f0652)))))) (q (q (q (q (q (w 0x15fc02b85e08037 0x12e0018329023e 0x2400d8485052a 0xa54316804a8037) (w 0x15fa00dc0090036 0x47c16481b91946 0xc15b88a280af 0x135c64188a280bb)) (q (w 0x272c4db852d19a2 0x14c6fe87330e76 0x196001802d148e 0xa5400480570035) (w 0x32b46c3806e8037 0x329a033c11f00f2 0x1514171806b8276 0x48414e406d823e))) (q (q (w 0x6c2a28205132e 0x3962038c009005a 0x334426b877f1396 0x1c445f8ea90a5a) (w 0x2408f806d1032 0xb400188bb113e 0xb446382fd0036 0x1de051812080e3)) (q (w 0x27e426b81390559 0x1dc042c11f0a5a 0x1594668877f1396 0xc45188b7114e) (w 0x334447240778a8a 0x25e43bb89b7010a 0xb8c0b98135148e 0xc01689f9055a)))) (q (q (q (w 0x118c03b813b023e 0x6c03885450742 0xd7412240778012 0x1d24111817b0146) (w 0x24600d8468811b 0x309479381550fc5 0x23b42fd849d1776 0x19c47508ed9115e)) (q (w 0x118c0e280710006 0x244004801b00ee 0xe242b28d528133 0x3b6476788af11da) (w 0x24404c86711d42 0x118c0e280710006 0x2322038c01b00ee 0xe8445f821508d2))) (q (q (w 0xc016889f1176 0x23d203bc01b00e2 0xc45188e5064e 0x1e24088890e8133) (w 0x26403f806f0176 0x1941ec861301d6 0x1dc16383a108c6 0x6c004802d023e)) (q (w 0xa32032c00300e2 0x147c01f40998006 0x26dc69685330a6a 0x282420f873b0c02) (w 0xc9c00f83891796 0x22bc43789270076 0x127423186711db2 0x71403b82c70132))))) (q (q (q (q (w 0x7e038801b00ca 0xc45d8215113d 0x2c042403b805a 0xd4c3bf82231396) (w 0xfe2b284810b4a 0x20a409a886d066d 0x184c04b83d9132e 0x10c44a58389007e)) (q (w 0x47c1d0891308c6 0x232c63088f1090a 0x6c00488b3005a 0x7c04889430006) (w 0x184c6c38326807f 0x22cc01688cb0006 0x2e8201fc03f003e 0x5044bc852d0eee))) (q (q (w 0x159401f83d91052 0x252c1c4811f1226 0x22cc00d800908c6 0xe84016801f1196) (w 0x7e00f8c610036 0xfe00f82fd1239 0x2b2441183d907a1 0x11a448f8b371632)) (q (w 0x24844848463124a 0x2304454803f0742 0x7c0048003005a 0x3e641a440098036) (w 0x1ccc1a9821d0e46 0xb1c6fe82030e16 0x27d4025401b84ae 0x106c515850c803f)))) (q (q (q (w 0xcf429784e50812 0x2cc3f1403f8a5a 0x184081817480cb 0x191c13e840d0972) (w 0xdbc36485d70bca 0x290c10386bb0cfa 0xd5c37089d10f2a 0x1bb412a835306aa)) (q (w 0x16e41ed8b7b0dd2 0x2cc51f8a23104e 0xb446388470162 0x24493886f115e) (w 0x290c19a867c80c3 0x10dc36d86ed06a6 0x24ec01c80610fc6 0x211c46388ed0e92))) (q (q (w 0xfc084868d0cda 0x21c01689f5005e 0xfe00480030652 0x16447d08a2310d9) (w 0x106c28685ab0abe 0x14bc26b84e90496 0xc296833d0bc2 0x22bc01688c70012)) (q (w 0x192038c96f121e 0x3841c488270616 0x1845ab87e280cb 0x2504340893b0862) (w 0x1d24017803900ca 0x25bc03881090232 0x231c45788ed121e 0xca401f866d108e))))))) (q (q (q (q (q (q (w 0x240018087005a 0x7c017ceef0b42 0x7542c185ac803f 0x7e00f85a08073) (w 0x2d2201fc11b0425 0x3cc4bc84a10eb2 0x14b47a88a230fc6 0x12c08f83e9047e)) (q (w 0x231c45788ed0b42 0x24016801f0cda 0x7e777802f0006 0x5f41b2402f8742) (w 0x1f400e406187e6 0x20dc45d87d31192 0x31f200ec003005a 0x1f4445882d700fa))) (q (q (w 0xc41a88a3114e 0x1f5c61288ee80e3 0x1ddc0fb805080ef 0x1f940a5812b0862) (w 0xe243e587db0fbe 0x2f2c167884880a3 0x1dc02882d7184a 0xee426b801d00e2)) (q (w 0x118c2d583ab04e2 0x11a4001817d00c2 0x146017801f0012 0x4a4137407185fa) (w 0x318448988f100c2 0x1c4425894307ca 0x7c001800908d2 0x118c0034071805e)))) (q (q (q (w 0x24f44578051000f 0x14600f802f00e2 0x34a038c11b053d 0x266c0b240779f62) (w 0x12402a8c8f018a 0x15604e82e903b2 0x1c465382fd0e91 0x1c60ea83e905ce)) (q (w 0xb400183c908e1 0x2461758ca6810b 0x3a8479382af1db1 0x1efc04280911d9e) (w 0x1ccc39a87231396 0x5b41a982e90786 0x118c23880530446 0xc028802f00e2))) (q (q (w 0x2400f8469005a 0x71403087d0810b 0x22dc7a28671049a 0x228c45788b1102e) (w 0xb400184711166 0x15616e80548123 0x16ac297899d0811 0x318204bc17d023e)) (q (w 0x3b6433888ed00ee 0x15404b81c51d42 0xb4238854d0016 0x1c400184630122) (w 0x7c017846900a2 0x1dc47640558012 0x3a8476c823f0ce2 0x151408a8485038a))))) (q (q (q (q (w 0x11c40488055010a 0xc016807108c6 0x7c234802f00a2 0x70433e401f8012) (w 0x18a40cd85d70e66 0x98c46287ad0fc6 0x224163849509ca 0x249c01985ab0772)) (q (w 0x16842d48847118e 0x24016866d1dde 0x7fa017c01f0006 0x228c45787d10942) (w 0x7c00188b3106a 0x1561dc85aa80a3 0x20da017c02f0741 0xc016889f04da))) (q (q (w 0x18409f87d280ef 0x19c437681c50e1e 0x22ec46380770cda 0xc004802d1196) (w 0x92a042c02f003e 0x19f428a8bf3083a 0xdb44a083530e2a 0x25bc16380650112)) (q (w 0x16842d488af121e 0x7c001866d1dde 0x1840e240658012 0xc45780510ce2) (w 0x146042802f0012 0x23b408780891355 0x19c41638807070e 0x2cc0e28c611e4e)))) (q (q (q (w 0x7c004800300c2 0xbc042806500a2 0xc07a82928123 0x1f8c10489408133) (w 0x118c04c80bb12de 0x194028817d0756 0xb46c3802f010a 0xc00f809118ae)) (q (w 0x252c1c481488133 0x118c49788f1127a 0xc0be83ab0132 0xbc042806500a2) (w 0xb400f80911b0e 0xbc0328051000e 0x315c05d4007810a 0xb1c0be80610756))) (q (q (w 0x20ec4258ec30cda 0xbc0428007108e 0x1e00f80030012 0x14bc2f080310afd) (w 0xbe001811f0592 0x288c00d84691275 0x19c446388af10de 0x3cbc0e285a118c2)) (q (w 0xb40ec80b30506 0x6e0048007003e 0x231c3e98e7d1bd9 0x361c00188cb1176) (w 0x12840bf4051805a 0xc45188af0fa2 0x16b40ea8b5280c3 0x14bc0be80971962)))))) (q (q (q (q (q (w 0x19c40e2811f0c06 0x1682032c0030cda 0x270c49d8469005e 0x18403f8039121e) (w 0x128400f802d1b0e 0x194476801b0fc6 0xbe0018009000e 0x8470082351975)) (q (w 0x290c2dd8c5b081e 0x281439987391412 0x361c0178a231bfa 0x1f8c03f8051005a) (w 0x1c03288ed0036 0x24f400f80030012 0x1e003800900ca 0x26016846300a5))) (q (q (w 0x76470183810b59 0x22fc01d88c88037 0x3264003401f805a 0x1d40034021805a) (w 0xb41c78020805f 0x6c2010c007034e 0x860108007005a 0x1b1c13d81cd0151)) (q (w 0x3cb4235833102e2 0xee0168cb7034e 0x13144628c8f018d 0x2adc024867b0a02) (w 0x6c6af8dd50116 0x1542028cf2d05e6 0xd0c05540618a02 0xa0c0b64085816e)))) (q (q (q (w 0x8fc0cf81a3009e 0xbc0288061010a 0xec179801b017a 0x6e00381a70042) (w 0x375408d8d4f0345 0xe7c2378b3902a2 0x34141f48db109a6 0x3ee446540518b62)) (q (w 0xe242fd830e80c3 0x7c1fa831f0392 0xd4c2d8849508c6 0xbc0388d8700a2) (w 0xc01c81a700c2 0x6c00380210076 0x860178469005a 0xbe7da81bd0fed))) (q (q (w 0x1c016801b0042 0x6e72e81b0800f 0x6001802d0001 0xef2010c17d0889) (w 0xe9408e40398742 0x8640fe86df003a 0x11a41db83a101a2 0x231c338866d038a)) (q (w 0xc01688bb1182 0x162a00ec001000e 0xfac2c880518bbe 0x1c00185ab073a) (w 0x71c5958e3680c3 0x109c34181e50106 0x1c60038003005a 0x182010c3a10041))))) (q (q (q (q (w 0x1a0c03880830986 0x4a038c0070006 0x1d241ae893b059a 0x1f434b802304de) (w 0x1843f1816b0986 0x1c66d80030166 0x71c30a8e368047 0x8ec5ea81e51bca)) (q (w 0x8c41380e11282 0x22bc038890f12de 0xb42d4866d0652 0x1c00e8cdb0006) (w 0x7400380030042 0x16842318038803b 0x974463401d803a 0xeb2011c001005a))) (q (q (w 0x4b424b84990a76 0x27443df877f0b46 0x255c10a85650366 0x1dc0fe88bf0dd2) (w 0x19b423188cf0046 0x230c44f80070c42 0x1fdc63388c11176 0xc00e8001118e)) (q (w 0x16040284001805a 0x13940b581e1073a 0x152011c0070006 0x231c00180230066) (w 0x30fc1ac4023805a 0x1a040bc8941073a 0x9bc4ab893b0e66 0x8c487896f1c92)))) (q (q (q (w 0x19b404488c7115e 0x1c001802d0b52 0xc00e80070042 0x8e2d080218002) (w 0x118c3f18c3f1db1 0x1ccc45780230166 0x23b4403818312ae 0xc0008671118e)) (q (w 0xb401081c5003a 0x1e8412b839a8003 0x8c0008f270012 0x743388807115e) (w 0xef2000c021038a 0x84011800108c6 0x28240eb8e2e8003 0xd5c1aa82d908ea))) (q (q (w 0xc9c13b87890efe 0xb441c485a50902 0x33b410c883f03a6 0xe84672854d0052) (w 0x19b42348463076e 0x210c41788350c42 0xc41d802d106e 0x400387ef108e)) (q (w 0x118c17f84448013 0x1c00184690742 0x24420866d003b 0xc1a004c001108e) (w 0x125c09240218002 0x2c0c529853d0a76 0x8e1c482290902 0x14f429d860509d5))))))))) (q (q (q (q (q (q (q (w 0xafc4ee82990a06 0x17e412940298712 0x2f2c34f87cb057a 0x1e0439e87bf187e) (w 0xd54014827f0f12 0x18842f3802306ae 0x8e1c48843105e 0x294c019c53b0e3d)) (q (w 0x29f201cc3890452 0xe41ab83550052 0x95c73c83d301ba 0xe64011884919ca) (w 0xe24010883f19da 0x19b423183b7109e 0x20dc42188351082 0x211c001883b005a))) (q (q (w 0x1c00080090fde 0xd4c32a82ba8013 0x79433e867708e6 0x18400c8c7b0712) (w 0x15340a2884f073a 0x336423183b5088a 0x1c001800919b6 0x40168837106a)) (q (w 0x9e2000c0011d86 0x112464c400981d2 0xb400081a70352 0x39747da4001800e) (w 0xf7c077852e8033 0x14b40d784e9002a 0xfc043811f0096 0x862d08001000e)))) (q (q (q (w 0x401080570b41 0x10c42b287e08043 0x229c45888b70fa2 0x1eec30e8e828047) (w 0x1f742e0891e8053 0xaca01cc8e7124a 0x20b448b81991e02 0x86409a8338807f)) (q (w 0x47c1db8205034a 0x22fc33881c50a8a 0x22ec1d080d1118e 0x423488c90006) (w 0x12e01680070042 0x7c028c0210741 0x11a401688c10096 0x7e000803b0042))) (q (q (w 0x12e1458e09017d 0x156010806b0001 0x15e000802100d9 0xb44290803d0445) (w 0x8a030c2bd06a6 0xec234846307b2 0x22a4010800100a2 0x1ae69a80031146)) (q (w 0x2772036c02108c5 0xe241ea822900c2 0x3b3c76c891d0aca 0x118c0e28671115e) (w 0x153400f803b00ae 0x84000846900a2 0x1860358057800e 0x2c2428180dd0065))))) (q (q (q (q (w 0xe641628e7906e2 0x1740f387d70ff6 0xe2401d88e511de 0x14402b806d11d6) (w 0xc010800108d2 0x265a019c01f00c2 0x39e409a8305019a 0x1f6c2188399033a)) (q (w 0xe2408f8e7b0fca 0x244474487e480bb 0xa402ec05d04ae 0x11a447583890066) (w 0x18400f803b0042 0xf64028800300da 0xf6401c80570002 0x7c01d802108d2))) (q (q (w 0xc02b806d00c2 0x12c3f140298002 0x95c1c488ed1cf6 0x7147508ed90ce2) (w 0xec01084690052 0x340368061003e 0x36000800300ae 0xa601e82b10025)) (q (w 0xce010854500a9 0x2340a1811510d9 0x19c447688af1ea2 0xec0018033038a) (w 0x1b40298a47003e 0x1534014802d001a 0x4010846900a2 0x3bec0204033800e)))) (q (q (q (w 0x27e44cb80490192 0x5c65682f7074a 0x153401d88a30046 0x34028806d0a62) (w 0x151400183b708d2 0xcc000811f0042 0xe6460a4023800e 0x207447a88e511de)) (q (w 0x3bec120834e8073 0x265c02483330192 0x32b41d289f90872 0xe401f805d002e) (w 0x47c1db85450046 0x291c2a6801f0076 0x1b400180330a62 0x4234800d00a2))) (q (q (w 0x22ba00bc0070042 0x3c9c33888ed079a 0x7147678ea11db2 0x842348003002e) (w 0xcc028800d00da 0x5e2908222801b 0x40068065115d 0xb403288c6803f)) (q (w 0x65a011c001001a 0x1ccc4768f510ada 0x1947678ea11e4e 0xb407d80530786) (w 0x1534014801706a6 0x24c00e800308d2 0x8c00f800d08c6 0x400380210742)))))) (q (q (q (q (q (w 0x5c0d38018802f 0x1c00680fb0046 0xf3441340178002 0x194476890f1276) (w 0x11a40018093003e 0x1440368021002e 0x1c000800d01f6 0x2001c6850003)) (q (w 0x1a3c0004007861a 0x5e1bd8000801b 0x200cc1670001 0x54c000401d82c6) (w 0x860af8000803f 0x2011c37f0001 0x101400040298d22 0xe61bb80008067))) (q (q (w 0x201dc1fb0001 0xde4000403d830e 0x1061898000807f 0x2024c3750001) (w 0xe8c000404b84ce 0x14e4fd800080a3 0x202ac18f0001 0x30bc0004057990e)) (q (w 0x18612d800080bb 0x2032cda90001 0x1aa4000406b819e 0x1c6089800080db) (w 0x203bc2cb0001 0x72c000407d874e 0x18e03180008107 0x2042c2d30001)))) (q (q (q (w 0x294000408785ca 0x23617780008117 0x2048c0ff0001 0x3d4c000409393d6) (w 0x60978000812f 0x2661b1814d0105 0x27637a8cf91609 0x2cd404e818500c1)) (q (w 0xc6a005c08b0016 0xf41fc802304ca 0x1ac09880e700c2 0xf600780990136) (w 0xaf41cb8d510789 0x3754046805500ca 0x2504007835d035e 0x15601688c70006))) (q (q (w 0x112032c09b00d5 0x379403287e305ae 0x2504463856500aa 0x16843368ddb121e) (w 0xc0068099005a 0xf44c9404580fa 0x305a01ec02d017a 0x71c04d82a503ba)) (q (w 0xfc425983de80ab 0x9c2598c3680cb 0x15ec11b840706ba 0x1d2405080030132) (w 0x1946f24027811a 0x9a032c1af014e 0x16843368065001e 0xf40018099008a))))) (q (q (q (q (w 0x9e0c08029001a 0x601d80010119 0x2d7c4e586450a8d 0x354c66883bf0efe) (w 0x250446384310aca 0x19b42d48ddb121e 0xa4016807d0006 0x11da01ec00d004e)) (q (w 0x131c30b807310b6 0x1d240d780a7002a 0x1f8c0e3808708a2 0x211c487894105da) (w 0x19b42d48ddb0016 0xa401e80030b42 0x604013800d0132 0xca00ac03300ea))) (q (q (w 0xf604880278b42 0x69c00d4015802a 0x14e412583b88037 0x11629c83b9012a) (w 0xfb42c5841d0a29 0x116022839d0b56 0x21e458e816f089d 0x19625e817914fe)) (q (w 0x912035c4410245 0x14b42958345090e 0x16542d5867d0cd2 0x2acc2f685e50b0e) (w 0x264019804d0aea 0xa400a80270006 0x15d408085b0804f 0xd402a84bd005a)))) (q (q (q (w 0x192026c033002a 0xcc00a80350006 0x28443e81a0806b 0x12f4001804d006a) (w 0x9e0068015004e 0xa400180450b41 0x9c00a8033006b 0xcfc334816a808b)) (q (w 0xd2c0c680e30c6a 0xfc01c835d0106 0xec000832103ba 0x1da000c099002a) (w 0x14440f286770c5e 0x2c6c12885ad099e 0xb40bc83cb073a 0xc04c8033004e))) (q (q (w 0x401180150052 0xe601985a1008a 0x18ac05a8c4f0b55 0x19f410582850c2e) (w 0x5ec1a083ef182e 0x21414080610092 0x401c80070082 0x1e00a80450132)) (q (w 0x3cc2f183450a5d 0xe60bc8b1b0812 0xe413780790af5 0x16a40058847121e) (w 0x9c2d0866d1bb6 0xcc00080030052 0x1c09a80450036 0xf40168015001a))))))) (q (q (q (q (q (q (w 0x1e24882a88003 0xb1c5028081134d 0x195c2b786988017 0x386400584a3000a) (w 0x1eb43e18297062a 0x24742fd82630f12 0x19b443789271282 0x16a416380891bb6)) (q (w 0x34000802d178e 0x16aa002ceef0006 0x3ebc24a85d70b16 0xff4037400b8a3a) (w 0xd400240158de2 0x6e3ad8c9c800b 0x11b2002c00519b1 0x2415f82c104fe))) (q (q (w 0xf1c23083c4804f 0x1ccc3bf8026806b 0x89412c82a8804f 0xe6086870503c6) (w 0x2dfc37d8225000d 0xd545b840078582 0x243c4873d000e 0x35c08682c10072)) (q (w 0x9c4ab81931c76 0x1e013896b0112 0x2401287330069 0x201c00380150f12) (w 0x21bc4938941123a 0x340448ddb0cda 0x6a003c0ed0b52 0xa43f1890f0726)))) (q (q (q (w 0x249c1ce8495099e 0x376c336817910de 0x3404480ed0b42 0xc00385a90002) (w 0x1666c80050002 0x15945cd86551565 0x1efc521800b123a 0x25042fd87350e72)) (q (w 0x8440ca4007927a 0x26141a980830b36 0x3b4001893d000e 0x15d4487800d1bb6) (w 0x416487490086 0x1684002800f0cda 0x262608efc800f 0x145c02d806b03d5))) (q (q (w 0x10e4413804900d2 0xdb40848135027a 0x243f182c51922 0x12c021890f005a) (w 0x2e00782c90e92 0x121c28b81cf03d5 0x10e429788270092 0x32441b68109027a)) (q (w 0x11c04787e3058a 0x379401b800b009e 0xb41a9836306ba 0xb243a48043121e) (w 0x19f2005c00f0002 0x1f8a00ac0830462 0xdc03c807b0012 0xd8c1ae800b1bca))))) (q (q (q (q (w 0x10c2ba8007002a 0x3b42d082c90e92 0x1400780010cda 0x1152002c07519b2) (w 0xb2408f899700ce 0x3bbc463891d093a 0x433685a90b42 0xbe40384007800a)) (q (w 0x168477788c7123a 0x19b462089f90b52 0x7c0108a470cde 0xc003801d0032) (w 0x329a003c0050002 0x408f8aff0592 0x1c2d0800f0013 0x19bc4d9400b800a))) (q (q (w 0x74010801b994e 0x14003800f0016 0x47c2f0400780ea 0xac29785a08017) (w 0x2a012c11b034a 0xa400280010592 0x2e00280250b42 0x7b2013cf310009)) (q (w 0x1304011801300a2 0x1b5c02c835d06c6 0x18c43e86af002a 0x9c049809f0006) (w 0x1c0028001023e 0x10e2003c00b001a 0x40038aff012e 0x2c1b3800b000a)))) (q (q (q (w 0x5c1a84007800a 0x74653852f0062 0x2e002811f0042 0x243c41382391281) (w 0x4e33685a91bb6 0xb42d0800b000d 0x2e05781a4800f 0x162c2868d050b55)) (q (w 0x45c0ec800a802b 0x52005c01100ba 0x5e428240119f56 0x32b408f852f0022) (w 0x16840058003132e 0x2e0008005000e 0x2c2d080090009 0x6a004c005004a))) (q (q (w 0x7400381d91e5a 0x1e00280090042 0x275c02f856d0025 0x1b402b81f903ea) (w 0x8400e813500a6 0x7c01780030032 0x3400380050012 0x1fc2b68b748017)) (q (w 0x209c3f189410862 0x16842d48ddb121e 0xc005811b0cda 0x2400c801f000e) (w 0xb4000800d000a 0x74007801a8003 0x1400480010042 0x66)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h76 h91 h95 h97 h108 h111 h115 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3931 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z890 18),Z1770,Z2767⟩,⟨⟨Z314,Z4016,Z314,Z314⟩,(R u18 Z1087 18),(R (R Z1984 u47 47) u55 55),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z471,Z4119,Z471,Z471⟩,Z1233,Z2117,Z3500⟩,⟨Z713,Z1500,Z2358,Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3951,(R u1 Z104 1),(R u1 Z104 1)⟩,Z936,(R u98 Z1837 98),Z2859⟩,⟨⟨Z342,Z4051,Z342,Z342⟩,Z1132,Z2021,(R u125 Z3209 125)⟩,⟨⟨(R u91 Z558 91),Z4137,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u18 Z1296 18),(R u59 Z2180 59),Z3582⟩,⟨(R (R Z774 u95 95) u111 111),Z1532,(R (R Z2456 u47 47) u64 64),Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3972,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z999 82),Z1882,(R u59 Z2916 59)⟩,⟨⟨Z395,Z4070,Z395,Z395⟩,Z1187,Z2047,Z3339⟩,⟨⟨Z628,(R Z4157 u115 115),Z628,Z628⟩,(R u91 Z1369 91),Z2276,Z3632⟩,⟨Z790,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3875⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3996,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1051,(R u34 Z1922 34),(R u124 Z2995 124)⟩,⟨⟨Z429,Z4101,Z429,Z429⟩,Z1213,Z2083,Z3452⟩,⟨Z657,(R u124 (R u91 Z1427 91) 124),Z2330,Z3703⟩,⟨Z819,(R u34 Z1715 34),(R u124 Z2691 124),Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3935 u76 76),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z901 82),(R (R Z1795 u97 97) u115 115),Z2778⟩,⟨⟨Z320,Z4022,Z320,Z320⟩,(R u82 Z1103 82),Z1997,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,Z1254,(R u34 Z2131 34),Z3521⟩,⟨Z721,Z1504,Z2367,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3957,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z951 91),Z1852,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z346,Z4056,Z346,Z346⟩,(R (R Z1155 u31 31) u55 55),Z2029,Z3222⟩,⟨⟨Z581,(R Z4142 u115 115),Z581,Z581⟩,(R u18 Z1303 18),Z2211,Z3595⟩,⟨Z778,Z1540,Z2476,Z3830⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3976,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1009 82),Z1894,(R u59 Z2928 59)⟩,⟨⟨Z402,Z4074,Z402,Z402⟩,Z1192,Z2054,Z3378⟩,⟨⟨Z633,Z4162,Z633,Z633⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3639⟩,⟨Z794,(R Z1632 u64 64),(R u59 Z2596 59),Z3896⟩⟩,⟨⟨⟨Z281,Z4000,Z281,Z281⟩,Z1059,(R u98 Z1938 98),(R u124 Z3007 124)⟩,⟨⟨(R u65 Z441 65),Z4106,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1217,Z2094,Z3462⟩,⟨Z667,Z1447,Z2335,Z3719⟩,⟨(R Z826 u76 76),(R u34 (R Z1729 u2 2) 34),Z2710,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3940,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z907 82),(R u34 Z1803 34),Z2783⟩,⟨⟨Z331,Z4026,Z331,Z331⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z525,Z4128,Z525,Z525⟩,(R u91 Z1265 91),(R u98 Z2151 98),Z3542⟩,⟨(R (R Z747 u31 31) u47 47),Z1513,Z2371,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3962,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z971 18),Z1866,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z353,Z4060,Z353,Z353⟩,Z1167,Z2039,Z3319⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3613⟩,⟨Z782,Z1547,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3849⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3982,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1023,(R Z1904 u97 97),(R u125 Z2957 125)⟩,⟨⟨(R u1 Z411 1),Z4079,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1199,Z2059,Z3405⟩,⟨Z646,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2307,Z3670⟩,⟨Z805,(R (R Z1655 u95 95) u128 128),(R u59 Z2609 59),Z3902⟩⟩,⟨⟨⟨Z288,(R Z4006 u115 115),Z288,Z288⟩,Z1071,(R u98 Z1948 98),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u65 Z449 65),Z4110,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1224,Z2103,Z3467⟩,⟨Z671,(R (R Z1471 u31 31) u61 61),Z2342,Z3733⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),(R Z3921 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3946,Z88,Z88⟩,(R u82 Z914 82),(R u34 Z1813 34),Z2801⟩,⟨⟨Z335,Z4030,Z335,Z335⟩,(R u82 Z1120 82),Z2016,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u91 Z554 91),Z4133,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1286,(R u98 Z2163 98),Z3555⟩,⟨Z752,Z1525,Z2378,Z3808⟩⟩,⟨⟨⟨Z194,Z3967,Z194,Z194⟩,(R u18 Z983 18),Z1875,(R Z2911 u128 128)⟩,⟨⟨Z378,Z4065,Z378,Z378⟩,(R (R Z1180 u95 95) u119 119),Z2043,Z3327⟩,⟨⟨Z620,Z4152,Z620,Z620⟩,(R u82 Z1331 82),Z2232,Z3617⟩,⟨Z786,Z1551,(R u34 (R u18 Z2551 18) 34),Z3866⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3988,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1039,(R u34 Z1911 34),Z2972⟩,⟨⟨(R u1 Z420 1),(R Z4091 u115 115),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1205,Z2065,Z3434⟩,⟨Z651,(R (R Z1418 u27 27) u60 60),(R u125 Z2319 125),Z3686⟩,⟨Z812,(R u34 (R u1 Z1666 1) 34),Z2653,Z3907⟩⟩,⟨⟨⟨Z300,Z4010,Z300,Z300⟩,(R u18 Z1077 18),Z1958,(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨Z459,Z4115,Z459,Z459⟩,Z1228,(R Z2112 u97 97),Z3493⟩,⟨Z695,(R u125 Z1491 125),Z2348,Z3741⟩,⟨(R u82 (R u65 Z864 65) 82),Z1751,Z2753,(R Z3926 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3932 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z891 18),Z1777,Z2768⟩,⟨⟨Z315,Z4018,Z315,Z315⟩,(R u18 Z1088 18),Z1985,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z472,Z4120,Z472,Z472⟩,Z1234,(R u34 Z2119 34),Z3505⟩,⟨Z718,Z1501,Z2359,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3952,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z938 u27 27),(R u98 Z1838 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z343,Z4053,Z343,Z343⟩,(R (R Z1151 u31 31) u55 55),Z2025,(R u125 Z3210 125)⟩,⟨⟨(R Z560 u76 76),Z4138,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u18 Z1297 18),(R u59 Z2186 59),Z3589⟩,⟨(R (R Z775 u95 95) u111 111),Z1534,(R (R Z2458 u47 47) u64 64),Z3826⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3973,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1000 82),Z1887,Z2922⟩,⟨⟨Z399,Z4071,Z399,Z399⟩,Z1189,Z2051,Z3341⟩,⟨⟨Z630,Z4158,Z630,Z630⟩,(R u91 Z1370 91),Z2285,Z3633⟩,⟨Z791,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3879⟩⟩,⟨⟨⟨Z275,Z3997,Z275,Z275⟩,Z1052,(R u98 Z1932 98),Z3001⟩,⟨⟨(R u65 Z434 65),Z4103,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,Z2088,Z3456⟩,⟨Z658,(R u124 (R u91 Z1429 91) 124),Z2331,Z3704⟩,⟨Z823,(R u34 Z1716 34),(R u124 Z2693 124),(R Z3912 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3936 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z902 82),(R (R Z1796 u97 97) u115 115),Z2779⟩,⟨⟨Z328,Z4023,Z328,Z328⟩,(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z513,Z4125,Z513,Z513⟩,(R Z1259 u27 27),(R u34 Z2132 34),Z3536⟩,⟨Z722,Z1507,Z2368,Z3784⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3958,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z960 91),Z1854,Z2897⟩,⟨⟨Z347,Z4057,Z347,Z347⟩,Z1156,Z2030,(R Z3229 u128 128)⟩,⟨⟨Z585,Z4143,Z585,Z585⟩,(R u18 Z1305 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3596⟩,⟨Z779,Z1541,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3831⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3977,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1010 82),(R Z1900 u97 97),(R u125 Z2944 125)⟩,⟨⟨Z403,Z4075,Z403,Z403⟩,Z1196,Z2055,Z3380⟩,⟨⟨Z634,Z4164,Z634,Z634⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3641⟩,⟨Z795,Z1646,(R u59 Z2602 59),Z3897⟩⟩,⟨⟨⟨Z282,Z4003,Z282,Z282⟩,Z1063,(R u98 Z1942 98),Z3016⟩,⟨⟨(R u65 Z443 65),Z4107,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1218,Z2096,Z3463⟩,⟨Z668,Z1455,Z2337,Z3724⟩,⟨(R Z828 u76 76),(R u98 Z1735 98),Z2719,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3942,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z909 82),(R u34 Z1810 34),Z2793⟩,⟨⟨Z332,Z4027,Z332,Z332⟩,(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),(R u125 Z3175 125)⟩,⟨⟨(R Z536 u27 27),Z4129,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u91 Z1273 91),(R u98 Z2152 98),Z3543⟩,⟨(R (R Z748 u31 31) u47 47),Z1514,Z2374,Z3801⟩⟩,⟨⟨⟨Z141,Z3963,Z141,Z141⟩,(R u18 Z972 18),Z1867,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z357,Z4061,Z357,Z357⟩,(R Z1176 u95 95),Z2040,Z3321⟩,⟨⟨Z591,Z4147,Z591,Z591⟩,(R u82 Z1323 82),Z2224,Z3614⟩,⟨Z783,Z1548,(R (R Z2487 u108 108) u128 128),Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3985,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1027,Z1905,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z414 1),Z4081,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1200,Z2060,Z3417⟩,⟨Z647,Z1394,(R u125 Z2308 125),Z3680⟩,⟨Z806,(R (R Z1656 u95 95) u128 128),(R u59 Z2614 59),Z3903⟩⟩,⟨⟨⟨Z289,Z4007,Z289,Z289⟩,Z1072,(R u98 Z1949 98),(R (R u59 (R Z3042 u27 27) 59) u60 60)⟩,⟨⟨(R u65 Z450 65),Z4111,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1225,Z2106,Z3488⟩,⟨Z681,(R (R Z1473 u31 31) u61 61),Z2343,Z3735⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),(R Z3922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3947,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),Z2802⟩,⟨⟨Z336,Z4031,Z336,Z336⟩,(R u82 Z1121 82),Z2018,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u91 Z555 91),Z4134,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1288,Z2170,Z3559⟩,⟨Z755,Z1527,Z2379,Z3809⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3969,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z985 18),Z1877,Z2912⟩,⟨⟨Z381,Z4067,Z381,Z381⟩,(R (R Z1181 u95 95) u119 119),Z2044,Z3328⟩,⟨⟨Z621,(R Z4153 u115 115),Z621,Z621⟩,(R u82 Z1332 82),Z2236,Z3618⟩,⟨Z787,Z1606,(R u34 (R u18 Z2557 18) 34),Z3868⟩⟩,⟨⟨⟨Z244,Z3991,Z244,Z244⟩,Z1044,(R u34 Z1916 34),(R Z2989 u60 60)⟩,⟨⟨(R u1 Z421 1),Z4093,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1210,Z2070,Z3439⟩,⟨Z652,(R u91 Z1421 91),(R u125 Z2322 125),Z3688⟩,⟨Z813,(R u34 (R u1 Z1668 1) 34),Z2654,Z3908⟩⟩,⟨⟨⟨Z308,Z4011,Z308,Z308⟩,(R u18 Z1081 18),(R (R Z1979 u47 47) u55 55),(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z460,Z4116,Z460,Z460⟩,Z1229,(R Z2114 u97 97),Z3495⟩,⟨Z697,(R u125 Z1492 125),Z2354,Z3745⟩,⟨(R u82 (R u65 Z866 65) 82),Z1752,Z2755,(R Z3928 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3933 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z894 18),Z1779,Z2773⟩,⟨⟨Z317,Z4019,Z317,Z317⟩,(R u18 Z1093 18),Z1988,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R Z483 u2 2),Z4121,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1235,(R u34 Z2125 34),Z3506⟩,⟨Z719,Z1502,Z2362,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3954,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z941 u27 27),(R u98 Z1841 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z344,Z4054,Z344,Z344⟩,(R (R Z1153 u31 31) u55 55),Z2026,(R u125 Z3211 125)⟩,⟨⟨Z574,Z4140,Z574,Z574⟩,(R u18 Z1299 18),(R u59 Z2190 59),Z3591⟩,⟨(R (R Z776 u95 95) u111 111),Z1538,(R (R Z2459 u47 47) u64 64),Z3827⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3974,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1007 82),Z1892,(R u59 Z2926 59)⟩,⟨⟨Z400,Z4072,Z400,Z400⟩,Z1190,Z2052,Z3351⟩,⟨⟨Z631,Z4159,Z631,Z631⟩,(R u91 Z1375 91),Z2294,Z3635⟩,⟨Z792,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3881⟩⟩,⟨⟨⟨Z276,Z3998,Z276,Z276⟩,Z1053,(R u98 Z1936 98),(R u124 Z3003 124)⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,Z2091,Z3458⟩,⟨Z659,(R u124 Z1433 124),Z2332,Z3706⟩,⟨(R Z824 u76 76),(R u34 Z1719 34),(R Z2696 u115 115),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3937 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z903 82),Z1799,Z2781⟩,⟨⟨Z329,Z4024,Z329,Z329⟩,(R u82 Z1108 82),(R Z2006 u111 111),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z517,Z4126,Z517,Z517⟩,(R u91 Z1262 91),(R u34 Z2135 34),Z3538⟩,⟨Z723,Z1509,Z2369,Z3793⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3960,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z966 u115 115),Z1855,Z2898⟩,⟨⟨Z348,Z4058,Z348,Z348⟩,Z1158,Z2031,Z3317⟩,⟨⟨Z587,Z4144,Z587,Z587⟩,(R u18 Z1306 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3602⟩,⟨Z780,Z1545,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3832⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3978,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1011 82),(R Z1901 u97 97),(R u125 Z2945 125)⟩,⟨⟨Z404,Z4076,Z404,Z404⟩,Z1197,Z2056,Z3395⟩,⟨⟨Z643,Z4166,Z643,Z643⟩,(R (R u91 Z1391 91) u123 123),(R Z2301 u61 61),Z3642⟩,⟨Z796,Z1649,(R u59 Z2603 59),Z3899⟩⟩,⟨⟨⟨Z283,Z4004,Z283,Z283⟩,Z1064,(R u98 Z1943 98),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u65 Z446 65),(R Z4108 u115 115),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1222,Z2100,Z3464⟩,⟨Z669,(R (R Z1469 u31 31) u61 61),Z2339,Z3726⟩,⟨(R Z829 u76 76),(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),(R Z3918 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z910 82),(R u34 Z1811 34),Z2794⟩,⟨⟨Z333,(R Z4028 u115 115),Z333,Z333⟩,(R u82 Z1115 82),Z2011,Z3177⟩,⟨⟨(R u91 Z550 91),Z4130,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1274 91),(R u98 Z2160 98),Z3546⟩,⟨(R (R Z749 u31 31) u47 47),Z1515,Z2375,Z3803⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3965,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z974 18),Z1872,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z369,Z4062,Z369,Z369⟩,(R (R Z1177 u95 95) u119 119),Z2041,Z3323⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,(R u82 Z1325 82),Z2228,Z3615⟩,⟨Z784,Z1549,(R (R Z2537 u97 97) u115 115),Z3857⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3986,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1032,(R u34 Z1906 34),Z2965⟩,⟨⟨(R u1 Z415 1),Z4083,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1201,Z2063,Z3424⟩,⟨Z648,Z1406,Z2309,Z3682⟩,⟨Z807,(R (R Z1657 u95 95) u128 128),(R Z2617 u55 55),Z3904⟩⟩,⟨⟨⟨Z293,Z4008,Z293,Z293⟩,Z1074,(R u98 Z1950 98),(R u124 Z3112 124)⟩,⟨⟨(R u65 Z452 65),Z4113,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1226,Z2109,Z3489⟩,⟨Z692,(R u125 Z1480 125),Z2344,Z3738⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u125 Z2735 125),(R Z3924 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3949,(R u1 Z102 1),(R u1 Z102 1)⟩,Z917,(R u98 Z1828 98),Z2804⟩,⟨⟨Z340,Z4033,Z340,Z340⟩,Z1126,Z2019,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z556,(R Z4135 u115 115),Z556,Z556⟩,(R u18 Z1290 18),(R u59 Z2173 59),Z3560⟩,⟨(R Z772 u111 111),Z1528,Z2380,Z3813⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3970,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z997 82),Z1880,(R u59 Z2914 59)⟩,⟨⟨Z387,Z4068,Z387,Z387⟩,Z1182,Z2045,Z3335⟩,⟨⟨Z622,(R Z4154 u115 115),Z622,Z622⟩,(R u82 Z1334 82),Z2241,Z3619⟩,⟨Z788,Z1617,(R u34 (R u18 Z2560 18) 34),Z3873⟩⟩,⟨⟨⟨Z249,Z3994,Z249,Z249⟩,Z1046,(R u34 Z1917 34),(R u124 Z2992 124)⟩,⟨⟨(R u1 Z423 1),Z4095,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1211,Z2071,Z3445⟩,⟨Z653,(R u124 (R u91 Z1424 91) 124),(R Z2324 u111 111),Z3690⟩,⟨Z817,(R u34 (R u1 Z1669 1) 34),(R Z2671 u60 60),Z3909⟩⟩,⟨⟨⟨Z309,Z4012,Z309,Z309⟩,(R u18 Z1082 18),(R (R Z1982 u47 47) u55 55),(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z462,Z4117,Z462,Z462⟩,Z1231,(R Z2115 u97 97),Z3496⟩,⟨Z701,(R u125 Z1493 125),Z2356,Z3756⟩,⟨(R u18 Z886 18),Z1763,Z2756,(R Z3929 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3934 u76 76) u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 (R Z900 u2 2) 18),Z1790,Z2776⟩,⟨⟨Z318,Z4020,Z318,Z318⟩,(R u18 Z1094 18),Z1991,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4123,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1241,(R u34 Z2126 34),Z3517⟩,⟨Z720,Z1503,Z2364,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3955 u115 115),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z948 91),(R Z1850 u108 108),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z345,Z4055,Z345,Z345⟩,(R (R Z1154 u31 31) u55 55),Z2028,Z3221⟩,⟨⟨Z575,(R Z4141 u115 115),Z575,Z575⟩,(R u18 Z1302 18),(R Z2192 u47 47),Z3594⟩,⟨Z777,Z1539,(R (R Z2460 u47 47) u64 64),Z3829⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3975 u115 115),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1008 82),Z1893,(R u59 Z2927 59)⟩,⟨⟨Z401,(R Z4073 u115 115),Z401,Z401⟩,Z1191,Z2053,Z3357⟩,⟨⟨Z632,Z4161,Z632,Z632⟩,(R u91 Z1381 91),(R (R Z2297 u47 47) u61 61),Z3637⟩,⟨Z793,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z277,Z3999,Z277,Z277⟩,Z1057,(R u98 Z1937 98),(R u124 Z3004 124)⟩,⟨⟨(R u65 Z440 65),Z4105,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1216,Z2093,Z3460⟩,⟨Z660,(R u124 Z1438 124),Z2333,Z3716⟩,⟨(R Z825 u76 76),(R u34 Z1723 34),Z2700,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3939 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z906 82),(R u34 Z1802 34),Z2782⟩,⟨⟨Z330,Z4025,Z330,Z330⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z519,(R Z4127 u115 115),Z519,Z519⟩,(R u91 Z1264 91),(R u98 Z2148 98),Z3540⟩,⟨Z724,Z1510,Z2370,Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3961,(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,Z1860,Z2904⟩,⟨⟨Z349,(R Z4059 u115 115),Z349,Z349⟩,Z1161,Z2034,Z3318⟩,⟨⟨Z588,Z4145,Z588,Z588⟩,(R u82 Z1316 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3604⟩,⟨Z781,Z1546,(R (R Z2485 u111 111) u128 128),Z3848⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3980,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1012 82),(R Z1903 u97 97),Z2948⟩,⟨⟨Z406,Z4078,Z406,Z406⟩,Z1198,Z2057,Z3399⟩,⟨Z645,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3661⟩,⟨Z797,(R (R Z1654 u95 95) u128 128),(R u59 Z2608 59),Z3900⟩⟩,⟨⟨⟨Z287,(R Z4005 u115 115),Z287,Z287⟩,Z1065,(R u98 Z1944 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u65 Z447 65),Z4109,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1223,Z2102,Z3465⟩,⟨Z670,(R (R Z1470 u31 31) u61 61),Z2341,Z3729⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),(R (R Z2722 u55 55) u61 61),(R Z3919 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3945,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z912 82),(R u34 Z1812 34),Z2795⟩,⟨⟨Z334,Z4029,Z334,Z334⟩,(R u82 Z1119 82),Z2013,Z3197⟩,⟨⟨Z551,Z4132,Z551,Z551⟩,(R u91 Z1277 91),(R u98 Z2161 98),Z3553⟩,⟨Z751,Z1516,Z2376,Z3806⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3966,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u18 Z981 18),Z1874,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z377,Z4064,Z377,Z377⟩,(R (R Z1179 u95 95) u119 119),Z2042,Z3325⟩,⟨⟨Z619,Z4151,Z619,Z619⟩,(R u82 Z1329 82),Z2230,Z3616⟩,⟨Z785,Z1550,(R (R Z2538 u97 97) u115 115),Z3861⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3987,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1038,(R u34 Z1910 34),Z2971⟩,⟨⟨(R u1 Z417 1),Z4085,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,Z2064,Z3427⟩,⟨Z650,Z1411,(R u125 Z2310 125),Z3684⟩,⟨Z811,(R u34 (R u1 Z1663 1) 34),Z2647,Z3906⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4009,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1076,Z1955,(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,Z1227,(R Z2111 u97 97),Z3491⟩,⟨Z694,(R u125 Z1482 125),Z2345,Z3739⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R Z2749 u119 119),(R Z3925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3950,(R u1 Z103 1),(R u1 Z103 1)⟩,Z924,(R u98 Z1829 98),Z2805⟩,⟨⟨Z341,Z4050,Z341,Z341⟩,Z1129,Z2020,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u91 Z557 91),Z4136,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u18 Z1293 18),(R u59 Z2178 59),Z3561⟩,⟨(R (R Z773 u95 95) u111 111),Z1530,Z2446,Z3816⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3971,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z998 82),Z1881,(R u59 Z2915 59)⟩,⟨⟨Z388,Z4069,Z388,Z388⟩,Z1184,Z2046,Z3337⟩,⟨⟨Z625,(R Z4155 u115 115),Z625,Z625⟩,Z1337,(R Z2247 u60 60),Z3620⟩,⟨Z789,Z1620,(R u34 (R u18 Z2561 18) 34),Z3874⟩⟩,⟨⟨⟨Z262,Z3995,Z262,Z262⟩,Z1048,(R u34 Z1918 34),(R u124 Z2994 124)⟩,⟨⟨(R u1 Z426 1),Z4097,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1212,Z2077,Z3446⟩,⟨Z656,(R u91 Z1425 91),Z2329,Z3697⟩,⟨Z818,(R u34 Z1714 34),(R u124 Z2690 124),Z3910⟩⟩,⟨⟨⟨Z310,Z4015,Z310,Z310⟩,(R u18 Z1083 18),(R (R Z1983 u47 47) u55 55),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z463,(R Z4118 u115 115),Z463,Z463⟩,Z1232,(R Z2116 u97 97),Z3498⟩,⟨Z712,(R Z1494 u95 95),Z2357,Z3758⟩,⟨(R u18 Z887 18),Z1765,Z2757,(R Z3930 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
