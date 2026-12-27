import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119857371365406) (lf 155655) (lf 155655)) (lf 30239724216359) (lf 113813212455051) (lf 1974385)) (node (lf 43433863536647) (lf 7315365933) (lf 120410953392339) (lf 8658034801)) (node (lf 47832446984199) (lf 7852204085) (lf 12765570287955625000986) (lf 3391803)) (node (lf 120409073868939) (lf 4094124061) (lf 1892455) (lf 3482023))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 1035923583082487942) (lf 14832738507) (lf 1666395641519685682)) (node (lf 113810124955783) (lf 1360113478899417102) (lf 6241820755) (lf 3383707)) (node (lf 7896026205551489900690) (lf 1396146674501828630) (lf 6241869909) (lf 3408207)) (node (lf 8117414157133615890572) (lf 1745101) (lf 62129454243913) (lf 3416479))) (node (node (node (lf 5033287691) (lf 1835104) (lf 5033287691) (lf 5033287691)) (lf 12416524425) (lf 13893165199) (lf 8121131061)) (node (lf 5570224147) (lf 132503030849705) (lf 12617996333166656897094) (lf 3244321)) (node (lf 828746454143238280) (lf 66524279119897) (lf 1008927827197329612) (lf 3473755)) (node (lf 1318945) (lf 127007083520135) (lf 136904835670185) (lf 119856431841296))) (node (node (node (lf 86321394720907) (lf 136354072559706) (lf 86321394720907) (lf 86321394720907)) (lf 102815948431499) (lf 16174882961) (lf 16712106168)) (node (lf 117108525703317) (lf 11289920815357093109778) (lf 66526426882121) (lf 3457327)) (node (lf 85232590831888008332066826) (lf 33539064422427) (lf 53332555800609) (lf 3424615)) (node (lf 123705863954589) (lf 1908937) (lf 129758144315562) (lf 86871887822876)))) (node (node (node (node (lf 1204363) (lf 131951999451166) (lf 1204363) (lf 1204363)) (lf 56628540203047) (lf 129207314800843) (lf 1657386792527921200)) (node (lf 87420906365067) (lf 12685025453) (lf 120410819158163) (lf 3187075)) (node (lf 87421443301511) (lf 12148170901) (lf 121510733373595) (lf 3350935)) (node (lf 8043618172539877081226) (lf 1532087) (lf 1612345848116297798) (lf 3391859))) (node (node (node (lf 13356032135) (lf 1523770) (lf 13356032135) (lf 13356032135)) (lf 3825541159) (lf 1679501) (lf 134706483585203)) (node (lf 7600842271574581174410) (lf 792729753094504590) (lf 14832804051) (lf 3244303)) (node (lf 1253401) (lf 101717107957911) (lf 53332555767837) (lf 3539279)) (node (lf 18144022421519) (lf 56630151028807) (lf 66528037642281) (lf 3408255))) (node (node (node (lf 9597722763) (lf 1982578) (lf 9597722763) (lf 9597722763)) (lf 1400875) (lf 13893214353) (lf 134706483601589)) (node (lf 10403094675) (lf 1080961229026328744) (lf 118211661586583) (lf 3195173)) (node (lf 32437673631771) (lf 101717107974297) (lf 1008927826794610844) (lf 3342685)) (node (lf 18144022437905) (lf 127008023044231) (lf 59930565173323) (lf 131951059927056))) (node (node (node (lf 112710479126669) (lf 133055940280416) (lf 112710479126669) (lf 112710479126669)) (lf 129205167055019) (lf 1080977173958426768) (lf 7852630077)) (node (lf 1237015) (lf 133602810945683) (lf 53332287332377) (lf 3244337)) (node (lf 120407194837147) (lf 1414163272302936090) (lf 12987084341976450662432) (lf 3178857)) (node (lf 88521223381137) (lf 50033081294923) (lf 62129722712141) (lf 113260167282716)))) (node (node (node (node (lf 1543626759) (lf 1425454) (lf 1543626759) (lf 1543626759)) (lf 10847144912192706764806) (lf 1053962173398221003) (lf 16175177905)) (node (lf 113809185431687) (lf 15906349229) (lf 133605092909203) (lf 3285391)) (node (lf 118209782161559) (lf 16443187381) (lf 120960977617050) (lf 3260741)) (node (lf 51129237069837) (lf 1499295) (lf 128108608643271) (lf 3309941))) (node (node (node (lf 92919001391241) (lf 123157785346106) (lf 92919001391241) (lf 92919001391241)) (lf 7046832169) (lf 1695823) (lf 134156727763122)) (node (lf 10035244966473436872716) (lf 62125695688745) (lf 14832803989) (lf 3277083)) (node (lf 48932092911641) (lf 12282388631) (lf 105180088500219139439820828) (lf 3359063)) (node (lf 10551960966121102950414) (lf 56630151012359) (lf 132506789404873) (lf 3539327))) (node (node (node (lf 10403045515) (lf 131955220676686) (lf 10403045515) (lf 10403045515)) (lf 32438747488267) (lf 16175079631) (lf 2039929)) (node (lf 14161207443) (lf 63225610018867) (lf 118211594469526) (lf 3326245)) (node (lf 50031738724379) (lf 136901614297241) (lf 6510338079) (lf 3490145)) (node (lf 53328528777241) (lf 1646665) (lf 1630362445917274154) (lf 100065759117336))) (node (node (node (lf 25840603766799) (lf 136354877866086) (lf 25840603766799) (lf 25840603766799)) (lf 1053944579064430763) (lf 63227757764691) (lf 1711438234930479164)) (node (lf 47830836387863) (lf 837769598330101906) (lf 66526963769369) (lf 3408183)) (node (lf 120407060603019) (lf 12550824091) (lf 63229100089443) (lf 3391851)) (node (lf 725166411895472272) (lf 50033081278475) (lf 7584194637) (lf 128653330300956)))) (node (node (node (node (lf 4764917767) (lf 113261912113206) (lf 4764917767) (lf 4764917767)) (lf 127005875364007) (lf 1679437) (lf 64329148424243)) (node (lf 96217938911371) (lf 26941189349415) (lf 1089990970819895442) (lf 3449251)) (node (lf 118209782210711) (lf 1499191) (lf 53332555817045) (lf 3162443)) (node (lf 8117288054694580748428) (lf 696393) (lf 127558852591782) (lf 3187075))) (node (node (node (lf 1138699) (lf 136351925076026) (lf 1138699) (lf 1138699)) (lf 11342766217) (lf 1504253957890424846) (lf 66528306159669)) (node (lf 6493974569610265067656) (lf 11216124826914660876304) (lf 48934106587207) (lf 3473695)) (node (lf 101715631349909) (lf 1515577) (lf 121510733455517) (lf 3539287)) (node (lf 10671579287) (lf 118211393167559) (lf 128108608430249) (lf 100065222246416))) (node (node (node (lf 13624369291) (lf 131955757547606) (lf 13624369291) (lf 13624369291)) (lf 10994520702001000833034) (lf 15101173905) (lf 13872528070710125199416)) (node (lf 7748434236364146507923) (lf 63225610002451) (lf 66526426882133) (lf 3326247)) (node (lf 50029859659787) (lf 1116994424628740264) (lf 6376054863) (lf 3309923)) (node (lf 10625756950164884619280) (lf 5973286921) (lf 129207851638955) (lf 119856968712216))) (node (node (lf 43432789794827) (lf 4094009387) (lf 63228026183699) (lf 25636634718)) (node (lf 47832446984211) (lf 3825639475) (lf 51133398278219) (lf 3522871)) (node (lf 102815008776331) (lf 33539064504349) (lf 133606435250403) (lf 3285391)) (node (lf 1482921) (lf 12175328513094859710474) (lf 132507057873069) (lf 102265185058846))))) (node (node (node (node (node (lf 141838208024582) (lf 123155906297886) (lf 141838208024582) (lf 141838208024582)) (lf 56628003282983) (lf 129207314784459) (lf 62129722695729)) (node (lf 43433863667727) (lf 11879686315) (lf 133605092925651) (lf 8658034785)) (node (lf 87421443301523) (lf 7852236853) (lf 12765570287955624935450) (lf 3440955)) (node (lf 6862900449933387776138) (lf 103916399665309) (lf 57731273482311) (lf 3506545))) (node (node (node (lf 13355835527) (lf 128655075131446) (lf 13355835527) (lf 13355835527)) (lf 1035927981128999046) (lf 15906480331) (lf 1666395090623021106)) (node (lf 113811198697607) (lf 1360113478899384334) (lf 7852433491) (lf 3211529)) (node (lf 7896026202252887867526) (lf 1396146674501730326) (lf 6241869901) (lf 3440975)) (node (lf 1302559) (lf 14228750536) (lf 62129454243881) (lf 3506557))) (node (node (node (lf 2885902347) (lf 1884262) (lf 2885902347) (lf 2885902347)) (lf 15637881001) (lf 113813011087502) (lf 13724918087124272185396)) (node (lf 3422773267) (lf 132503030849681) (lf 12617996333166656897046) (lf 3277089)) (node (lf 828750302635278472) (lf 66524279021593) (lf 1008927827197329564) (lf 3490139)) (node (lf 18144022470681) (lf 127008023109831) (lf 1080992019110232232) (lf 123154966773776))) (node (node (node (lf 95117487743115) (lf 126458870415456) (lf 95117487743115) (lf 95117487743115)) (lf 129205167038635) (lf 16175079569) (lf 136905574121656)) (node (lf 117110136348821) (lf 133602945179827) (lf 48934106505241) (lf 3506479)) (node (lf 85232590957988797898440714) (lf 32439015923739) (lf 12987084341976450695256) (lf 3457383)) (node (lf 88521357598865) (lf 1646729) (lf 129207784521898) (lf 100066027552796)))) (node (node (node (node (lf 9799024774) (lf 133051511095326) (lf 9799024774) (lf 9799024774)) (lf 56628003266567) (lf 120410416439435) (lf 1657395039200706608)) (node (lf 96216999387275) (lf 11879686285) (lf 133604958691475) (lf 3195139)) (node (lf 118208171548823) (lf 16443154611) (lf 120410684874907) (lf 3547567)) (node (lf 1286173) (lf 1532079) (lf 1612345848116297766) (lf 3424627))) (node (node (node (lf 7305658333200028598407) (lf 113262180548666) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 2751782921) (lf 15906611405) (lf 133605898215603)) (node (lf 7600842271574581174406) (lf 1450033) (lf 16443416787) (lf 3490065)) (node (lf 31338296188951) (lf 12416639143) (lf 6510321741) (lf 3162451)) (node (lf 17044242358287) (lf 56630687899719) (lf 13282196222757367775272) (lf 3441023))) (node (node (node (lf 10403029131) (lf 2031736) (lf 10403029131) (lf 10403029131)) (lf 32438747504683) (lf 15101190345) (lf 136905641074869)) (node (lf 14161191059) (lf 1080961228892078224) (lf 14430126278) (lf 3227941)) (node (lf 50029859676187) (lf 136901614297269) (lf 6510338139) (lf 3318163)) (node (lf 53328528793625) (lf 963883583378350214) (lf 59930564976683) (lf 136349106503696))) (node (node (node (lf 918828891648401546) (lf 136354475212896) (lf 918828891648401546) (lf 918828891648401546)) (lf 129204361715851) (lf 1080987069563076752) (lf 7852499005)) (node (lf 17044108140563) (lf 133603213631667) (lf 66526426865689) (lf 3162419)) (node (lf 102814874558611) (lf 1414162721943142426) (lf 15101304993) (lf 3309929)) (node (lf 123705863938201) (lf 58829174317131) (lf 62129722712109) (lf 119857237147676)))) (node (node (node (node (lf 2617368583) (lf 123156980039726) (lf 2617368583) (lf 2617368583)) (lf 127005338443943) (lf 981897982156300426) (lf 16175145137)) (node (lf 96217938927759) (lf 15906218125) (lf 133605361344659) (lf 3293443)) (node (lf 118208171532435) (lf 12685058197) (lf 120960977551514) (lf 3293509)) (node (lf 86322065875085) (lf 1433759) (lf 127008828350631) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 126456320278586) (lf 110511187435657) (lf 110511187435657)) (lf 7046897705) (lf 43435743043599) (lf 133605831098546)) (node (lf 10035244966473436872712) (lf 62125695688721) (lf 16443416725) (lf 3359007)) (node (lf 84122774184073) (lf 100617327796375) (lf 123709890978005) (lf 3424599)) (node (lf 10551960965571011592206) (lf 56630687883271) (lf 132506789404841) (lf 83572547584016))) (node (node (node (lf 11476787339) (lf 119861129461846) (lf 11476787339) (lf 11476787339)) (lf 58827831894059) (lf 15101190289) (lf 66528306077785)) (node (lf 12013756563) (lf 63225878454323) (lf 14430027926) (lf 3162407)) (node (lf 32437673615379) (lf 136901614280857) (lf 6376087639) (lf 3514795)) (node (lf 53328528777233) (lf 5973286983) (lf 1630361895557480490) (lf 102264782405656))) (node (node (node (lf 43432789811215) (lf 131957099724906) (lf 43432789811215) (lf 43432789811215)) (lf 1053937981860438154) (lf 63228026216531) (lf 1711438234930348092)) (node (lf 47832447000599) (lf 1089971177462849682) (lf 66526426767385) (lf 3424567)) (node (lf 120409073885339) (lf 12550758555) (lf 194620672491619) (lf 3457387)) (node (lf 1008894837821505680) (lf 58829174300683) (lf 7584194605) (lf 131951865233436)))) (node (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 6241755211) (lf 63228563054643)) (node (lf 113810124955787) (lf 26941189349391) (lf 1089990970954113170) (lf 3482023)) (node (lf 118209782145159) (lf 31339772796951) (lf 53332555817037) (lf 3244363)) (node (lf 8117414157133615939732) (lf 178126521466952) (lf 127008761233574) (lf 3219847))) (node (node (node (lf 1812045835) (lf 1687630) (lf 1812045835) (lf 1812045835)) (lf 15637749927) (lf 12322848423038629232654) (lf 7852679253)) (node (lf 1204243) (lf 97318524526737) (lf 48934106587159) (lf 3490079)) (node (lf 6789122479188201341064) (lf 66524279136309) (lf 121510733389981) (lf 3178841)) (node (lf 10671579279) (lf 127007486189767) (lf 136905372803273) (lf 102264245534736))) (node (node (node (lf 13624500363) (lf 123159932829786) (lf 13624500363) (lf 13624500363)) (lf 10994736874783114616842) (lf 16174915729) (lf 13872528070710125068344)) (node (lf 86321931657363) (lf 63225878437907) (lf 53332287348809) (lf 3244331)) (node (lf 50031738740763) (lf 1531963) (lf 6376054815) (lf 3342691)) (node (lf 10625756950164750401552) (lf 1646791) (lf 129758144512202) (lf 123155503644696))) (node (node (lf 43433863536651) (lf 7315234859) (lf 12470404365078758055954) (lf 1056889)) (node (lf 30238650327047) (lf 4094074931) (lf 51133398278171) (lf 3211577)) (node (lf 120407194820747) (lf 4094124085) (lf 15705358563) (lf 3375473)) (node (lf 1482925) (lf 12175328519691929477130) (lf 130307900154029) (lf 1294366))))) (node (node (node (node (node (lf 1138823) (lf 126454441230366) (lf 1138823) (lf 1138823)) (lf 56628540153895) (lf 120410282221707) (lf 1657395039200706664)) (node (lf 81605370651179753903570950) (lf 12684992683) (lf 118211795902611) (lf 8657969249)) (node (lf 100615582834835) (lf 12416622771) (lf 12765570287405265141786) (lf 3506491)) (node (lf 8043618172539944263826) (lf 103916399599773) (lf 57731273482279) (lf 3539313))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 1810637) (lf 134706483716307)) (node (lf 6420178585566483398790) (lf 1360112928808026126) (lf 6241853525) (lf 3326221)) (node (lf 7896026205551489900678) (lf 1396146124410372118) (lf 6241869853) (lf 3457359)) (node (lf 18144022454295) (lf 1630279) (lf 66527500755017) (lf 3359103))) (node (node (node (lf 5033385995) (lf 1917034) (lf 5033385995) (lf 5033385995)) (lf 15637749897) (lf 15101190349) (lf 136905641320661)) (node (lf 5570256915) (lf 132503030833297) (lf 12617996333166656798742) (lf 3293473)) (node (lf 828750302635262088) (lf 11511025036863824265240) (lf 1008927827197264028) (lf 3539291)) (node (lf 18144022470673) (lf 118211393151111) (lf 1117024664621220008) (lf 126453501706256))) (node (node (node (lf 95118293049483) (lf 128657893703776) (lf 95118293049483) (lf 95118293049483)) (lf 129204227498123) (lf 1080987069697327304) (lf 16712007864)) (node (lf 954862087250813074) (lf 102816485367955) (lf 66526426882073) (lf 3522863)) (node (lf 87421711769747) (lf 1414163272303001642) (lf 106390194929471084095537184) (lf 3506535)) (node (lf 123705863954585) (lf 15638012041) (lf 1941613) (lf 102265050841116)))) (node (node (node (node (lf 1105927) (lf 136350046027806) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 129206509461643) (lf 1657395039200673840)) (node (lf 113809185431691) (lf 15906250925) (lf 133605361377491) (lf 3227907)) (node (lf 100615582834823) (lf 12685090997) (lf 120960977617098) (lf 3178821)) (node (lf 33537319477275) (lf 1532063) (lf 1612345848116068390) (lf 3506547))) (node (node (node (lf 9740205152083657170950) (lf 117660227125306) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046766631) (lf 14832738445) (lf 134156727894226)) (node (lf 1187857) (lf 26941189365777) (lf 14295916693) (lf 3522833)) (node (lf 48929945346057) (lf 12416639127) (lf 53332555702301) (lf 3293523)) (node (lf 10551960966121102983190) (lf 56630687948871) (lf 13282196226605859799080) (lf 3473791))) (node (node (node (lf 11476770955) (lf 126457662455886) (lf 11476770955) (lf 11476770955)) (lf 58827026571307) (lf 16174932169) (lf 134706416484532)) (node (lf 10403111059) (lf 1466419) (lf 118211594469526) (lf 3260709)) (node (lf 32437539397651) (lf 101717107875993) (lf 6510338135) (lf 3375457)) (node (lf 53328528793617) (lf 1035941177416278150) (lf 1630362445917470794) (lf 85772107743256))) (node (node (node (lf 1171471) (lf 128658296356966) (lf 1171471) (lf 1171471)) (lf 129205167022219) (lf 1728595) (lf 7315628093)) (node (lf 17044108140551) (lf 133602945163411) (lf 66526963769417) (lf 3277107)) (node (lf 120407060603027) (lf 12685107379) (lf 15101296800) (lf 3342697)) (node (lf 123705863938193) (lf 58829979623499) (lf 7315742797) (lf 123155772080156)))) (node (node (node (node (lf 4764852231) (lf 102266795671606) (lf 4764852231) (lf 4764852231)) (lf 127005875314855) (lf 1053955576194228362) (lf 132506990739632)) (node (lf 113810124972175) (lf 8707709976289488486540) (lf 981902380739747986) (lf 3326211)) (node (lf 118209782145171) (lf 16443220149) (lf 120410617757850) (lf 3342661)) (node (lf 121508719730837) (lf 102266796621982) (lf 127558852821190) (lf 3375481))) (node (node (node (lf 900812294115631238) (lf 128655343566906) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653543) (lf 1504253957890457670) (lf 2007157)) (node (lf 9731940489) (lf 62125695672337) (lf 1098999269653364884) (lf 3408159)) (node (lf 101715094462613) (lf 12282290327) (lf 123709890977997) (lf 3473751)) (node (lf 10805829787) (lf 12027664488512367419398) (lf 136904835915977) (lf 85771570872336))) (node (node (node (lf 13624270987) (lf 123159664394326) (lf 13624270987) (lf 13624270987)) (lf 58827026554891) (lf 16174932113) (lf 66528306077753)) (node (lf 14161240211) (lf 32439284424723) (lf 118211594469526) (lf 3211559)) (node (lf 50029859659795) (lf 136901614182553) (lf 6376087631) (lf 3162467)) (node (lf 53328528744465) (lf 7047028807) (lf 130307900334283) (lf 1245208))) (node (node (node (lf 43433863553039) (lf 136355548954736) (lf 43433863553039) (lf 43433863553039)) (lf 1417261) (lf 50033618214931) (lf 1711438234393477180)) (node (lf 30238650327059) (lf 1089973376486105234) (lf 103972048137830297449857048) (lf 3473719)) (node (lf 102815008776339) (lf 846779546229620890) (lf 194621209362531) (lf 3506539)) (node (lf 160532187676712) (lf 58829979607051) (lf 7315497005) (lf 136349911810076)))) (node (node (node (node (lf 13355786375) (lf 119858981978166) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 7315628109) (lf 1666395641519816786)) (node (lf 113811198697611) (lf 25841409253391) (lf 1744981) (lf 3514795)) (node (lf 6715326495144419672198) (lf 31339772698647) (lf 6510321755) (lf 3342667)) (node (lf 8117414157133615939724) (lf 1679561) (lf 1908841) (lf 3375485))) (node (node (node (lf 1812062219) (lf 1753174) (lf 1812062219) (lf 1812062219)) (lf 12416589993) (lf 13893198023) (lf 7852679221)) (node (lf 1812127763) (lf 132503030849709) (lf 48934106488855) (lf 3522847)) (node (lf 720660063086346376) (lf 66524279136297) (lf 123709890928797) (lf 3359067)) (node (lf 10671546511) (lf 127008023060679) (lf 136905372803241) (lf 1179664))) (node (node (node (lf 7453250302387237781643) (lf 126458467762266) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 10994736881380184383498) (lf 16175079625) (lf 13872528070709319761976)) (node (lf 117108257235091) (lf 11289668611578937106450) (lf 66526963769431) (lf 3309867)) (node (lf 50031738707987) (lf 33539064487979) (lf 6375989279) (lf 3359079)) (node (lf 88521357631641) (lf 15638012103) (lf 129758144512170) (lf 126454038577176))) (node (node (lf 25840603750407) (lf 4094042157) (lf 12470512451469814947858) (lf 1056881)) (node (lf 47830836371463) (lf 7852171315) (lf 51133398212635) (lf 3277113)) (node (lf 120409073901723) (lf 33539064438813) (lf 16242229475) (lf 3408241)) (node (lf 12081004712) (lf 120410416455883) (lf 130307833036972) (lf 113260301500446))))) (node (node (node (node (node (lf 1204359) (lf 128653464518686) (lf 1204359) (lf 1204359)) (lf 30239724199943) (lf 129206375243915) (lf 13577380161132188991536)) (node (lf 81605370723237347941498886) (lf 15906218155) (lf 133605361361107) (lf 3162371)) (node (lf 118207768879251) (lf 12685058227) (lf 121510733439179) (lf 3522875)) (node (lf 8043618172539944263818) (lf 103916332548268) (lf 57731273252903) (lf 3359091))) (node (node (node (lf 13355901063) (lf 136351656640566) (lf 13355901063) (lf 13355901063)) (lf 3288670247) (lf 1941709) (lf 134706483716275)) (node (lf 7600842263877932630150) (lf 11745452199) (lf 7852466261) (lf 3211535)) (node (lf 7896026205551422750854) (lf 12416639155) (lf 6510321749) (lf 3490127)) (node (lf 18144022454287) (lf 47834058006599) (lf 66527500754985) (lf 3383707))) (node (node (node (lf 5033517067) (lf 1966192) (lf 5033517067) (lf 5033517067)) (lf 8560118009301034123400) (lf 16174932173) (lf 136905641320629)) (node (lf 5570453523) (lf 132503030800529) (lf 12617996332616565440534) (lf 3178789)) (node (lf 1269787) (lf 11511308765289616048152) (lf 995415378645057692) (lf 3244381)) (node (lf 53328528793629) (lf 127007486173319) (lf 1925227) (lf 128652524994576))) (node (node (node (lf 95118293082253) (lf 131956428636256) (lf 95118293082253) (lf 95118293082253)) (lf 102816082649227) (lf 1008919579920498832) (lf 7852630109)) (node (lf 954862087519248530) (lf 133603213615283) (lf 66526963769429) (lf 3211569)) (node (lf 87421711769739) (lf 1414163272303001626) (lf 12987084341976450695200) (lf 3539303)) (node (lf 123705863954577) (lf 1663051) (lf 7584194667) (lf 1277980)))) (node (node (node (node (lf 2617319431) (lf 100067235512366) (lf 2617319431) (lf 2617319431)) (lf 10847144907794660253702) (lf 129207314768011) (lf 16175177961)) (node (lf 87420906365063) (lf 12684992653) (lf 120410953375891) (lf 3260675)) (node (lf 118207768879239) (lf 12416622741) (lf 990912328639266970) (lf 3227973)) (node (lf 51129505521691) (lf 1499311) (lf 1612345298024710182) (lf 3277173))) (node (node (node (lf 84122371432583) (lf 119859250413626) (lf 84122371432583) (lf 84122371432583)) (lf 3825606697) (lf 15906480269) (lf 134156727894194)) (node (lf 26940249612303) (lf 62125695688749) (lf 16443482325) (lf 3244315)) (node (lf 48932092846103) (lf 12282388647) (lf 6510321693) (lf 3342675)) (node (lf 10551960966121102983182) (lf 47834057990151) (lf 136905372803303) (lf 3506559))) (node (node (node (lf 13624254603) (lf 128656685744206) (lf 13624254603) (lf 13624254603)) (lf 58827831877675) (lf 13893181585) (lf 136355885252788)) (node (lf 12013723795) (lf 32439284441139) (lf 14430126230) (lf 3309861)) (node (lf 32437539397643) (lf 136901614297257) (lf 6510338127) (lf 3440993)) (node (lf 18143888220177) (lf 1035945575462789254) (lf 1630362445917470762) (lf 86871619387416))) (node (node (node (lf 17043571204103) (lf 131956831289446) (lf 17043571204103) (lf 17043571204103)) (lf 837765199746654346) (lf 50033618231379) (lf 1711438234930479196)) (node (lf 30238650343447) (lf 133603213598867) (lf 53332287234073) (lf 3309875)) (node (lf 102814874558603) (lf 12550824107) (lf 1859683) (lf 3359083)) (node (lf 123705863905425) (lf 58829979639883) (lf 7315742765) (lf 126454307012636)))) (node (node (node (node (lf 2617434119) (lf 1490998) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 1053962173263995018) (lf 1990771)) (node (lf 113811198713999) (lf 1433647) (lf 1089988771796639890) (lf 3350935)) (node (lf 118208171532423) (lf 9002857885867424759956) (lf 1810525) (lf 3342663)) (node (lf 6936696433977169445004) (lf 630857) (lf 127558852821158) (lf 3449251))) (node (node (node (lf 900812294652502150) (lf 131953878499386) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524455) (lf 1504253957890457614) (lf 8121131123)) (node (lf 11879456905) (lf 11215841098488869093392) (lf 1761367) (lf 3440927)) (node (lf 101715631349911) (lf 828762948696850582) (lf 123709890977949) (lf 3490135)) (node (lf 10805829783) (lf 12027736546106405347334) (lf 136904835915945) (lf 86871082516496))) (node (node (node (lf 11476885643) (lf 126458199326806) (lf 11476885643) (lf 11476885643)) (lf 58827831861259) (lf 16175079629) (lf 13872528070710125199448)) (node (lf 14161436819) (lf 63225878470707) (lf 53332287348821) (lf 3309863)) (node (lf 32437673615371) (lf 833265998702641304) (lf 6376087583) (lf 3260771)) (node (lf 10625473221738958618640) (lf 7047159881) (lf 130307900137643) (lf 117657945423896))) (node (node (lf 25840603750411) (lf 3288703019) (lf 63227757748243) (lf 1056863)) (node (lf 47830836371475) (lf 1482805) (lf 1794139) (lf 3506487)) (node (lf 120407194820755) (lf 1548349) (lf 194621209395299) (lf 3539307)) (node (lf 1417385) (lf 12175256455500821782538) (lf 132507057873101) (lf 100066161770526)))) (node (node (node (node (lf 10134610055) (lf 123157516910646) (lf 10134610055) (lf 10134610055)) (lf 819750800968704134) (lf 1679563) (lf 1666395641519816754)) (node (lf 96217938911367) (lf 1360113478899417126) (lf 5973385299) (lf 3547567)) (node (lf 7895918115861830975622) (lf 1396146674501828646) (lf 53332555816989) (lf 3359055)) (node (lf 8117414155484147122316) (lf 1745097) (lf 66528037642343) (lf 3391869))) (node (node (node (lf 2885804043) (lf 1785946) (lf 2885804043) (lf 2885804043)) (lf 15637815465) (lf 13893197967) (lf 8121131093)) (node (lf 3422740499) (lf 97318524493969) (lf 47834326425623) (lf 3211553)) (node (lf 828750302635278484) (lf 66524279136281) (lf 123709890863261) (lf 3391835)) (node (lf 720663361889681550) (lf 118210990497927) (lf 132506789159081) (lf 113259361976336))) (node (node (node (lf 9887797121271134789642) (lf 131956025983066) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 129204361732267) (lf 15101141137) (lf 16712106216)) (node (lf 99516339658901) (lf 11289920813158069854226) (lf 53332287348761) (lf 3359023)) (node (lf 50031738707979) (lf 33539064487963) (lf 1843297) (lf 3408231)) (node (lf 88521357631633) (lf 13490512009) (lf 1062978719843958954) (lf 136349643374616))) (node (node (lf 43432789794823) (lf 7315267629) (lf 12470512453668838203410) (lf 1056865)) (node (lf 47832447049751) (lf 4094107701) (lf 12765570287955625001034) (lf 3359035)) (node (lf 120409073868947) (lf 4094124077) (lf 16242262243) (lf 3457393)) (node (lf 1368103) (lf 129206509478091) (lf 131957301805228) (lf 117658348077086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x204a43bc48d0995 0x2042409c7c30566 0x21ee3de88798566 0x110a43ec54f0869) (w 0xe94265487f87b6 0x220e43d860c9103 0x1aca442c0710541 0x56c0d646b38f4e)) (q (w 0x22260ad8830910f 0x1d3a445c5790b29 0x167c32b488d8f2e 0x2246359874c911f) (w 0x1a74449c7af0cf1 0x6c444bc6bb112b 0x1a843d286789133 0x1e9244ec7951137))) (q (q (w 0x19e444fc74d0f4e 0x1bfa451c5691143 0x1d2c36746ff8f4e 0x22961cd81f50e26) (w 0x1d8a453c89d0cb5 0x22ae2c788a98d36 0x1432456c89d111d 0x8ec2e248af8812)) (q (w 0xe8c200800a9163 0x1dea200c3b9078a 0x18343d288b38f4e 0xe8a3d2c59f0cf2) (w 0x1af245ac449089e 0x56c0d786bd8d3e 0x1aaa45bc6790f62 0x22e63c186ab8ea6)))) (q (q (q (w 0x1ec245dc209053d 0x1ae245ec6790d3e 0x134a45fc6e10f02 0x56c0d748c1821e) (w 0x220e2cf88829187 0x2a462c2530541 0x1e6437548c785de 0x7d416f86c70dd7)) (q (w 0x19041bd86709193 0x16a430348cb8cf6 0xf6c26948cd8562 0x1d76459875c919f) (w 0xf6c1e684470745 0x234e45f81ae91a3 0x210246ac30505e1 0x1e4c38748d783d6))) (q (q (w 0x1c3e298839b0e8e 0x1d423a3c6a10f39 0x1e0439248d98ea6 0x1c9e3a9872691b7) (w 0x1a6437948dd8dc6 0x237e44885668de7 0x2a470c5531001 0x23960b688e382e2)) (q (w 0x1d3439ec7a70e79 0x23a634e870491cf 0x1ad4475c7a10e01 0x23a6474874291db) (w 0xe8a39ec73d0f39 0x23c629a88ef8896 0x1be23d5c7ab0cf1 0x102c41d48bd917a))))) (q (q (q (q (w 0x23d634d86e091e7 0x20f247bc3390645 0x61247cc8410a9a 0xe8a0c2c1870012) (w 0x20f20c3c83b088a 0x2a47dc7fb0ab6 0x23fe0bb88fd82f6 0x1bda480c2cd06cd)) (q (w 0x1e5c39946f78d3a 0x1314482c6b71207 0x1cc63d38730920f 0xc92484c6f30d6d) (w 0x1eb237bc6bb0dee 0x1b8633c86e10f02 0x1a7c372490b8546 0x206c26e88268dcb))) (q (q (w 0x1cc43a6490d903e 0x24463d0879e921f 0x1b2234ec69d0d75 0x1aee0fa86fb0f36) (w 0x1b3417086910dd9 0x244e386839a8d23 0x1a5e0fa86970da1 0x1442368c40b0a25)) (q (w 0x1324221491581a2 0x246624784ce922f 0x246e41d809b0015 0x1bc2134c2690bc1) (w 0x15e42ee491d91d6 0x1d343d3871e923f 0x24863d0873e8e3f 0x1632491c67b1095)))) (q (q (q (w 0x236c35c49258ec2 0x2492494c439124f 0x16bc42b46998d32 0x1a0c406485790b2) (w 0x65407349259006 0x1ffa0cac3130962 0x155c42948e191c2 0x1432470c8e10ab6)) (q (w 0x167c2c6492b8816 0x24be2b88806925b 0x6c2498c57110c9 0x177a45fc2a3117e) (w 0x177e1ff825f0bf6 0x1fba499c485099d 0x1fbe41988050292 0x1dfa3d7c7530f5d))) (q (q (w 0x17842bf49358d36 0x149442d493780b2 0xa442f049398fda 0x109c2ff493b850a) (w 0x1e9e3d3876e927b 0x1e2a49fc46d0a29 0x1c0e381878b8f2e 0x2e24a0c41f082d)) (q (w 0x1dba026c04d00a6 0x109c2fe476f9166 0x7ec1ac45fd8c2a 0x82442e435983ee) (w 0x1e8437848b3903a 0x1d1c3c346f18f12 0x19723c3c6730e8f 0x1dbc2e849438f2a)))))) (q (q (q (q (q (w 0x44c005476f8c16 0x1e643434945822e 0x7d400186c7128f 0x252e12682551293) (w 0x20324a6c4f10cb5 0x1e843c4494f8c6e 0x254612982a48f13 0x1a1e34486870005)) (q (w 0x1df2344c3db079d 0x18dc310477d9222 0x1a26344844292a7 0x2a4aac44d0745) (w 0x1a7c3834957819a 0x1c1e31b86728d3f 0x163a4a6c33f1299 0x145c33749598412))) (q (q (w 0x1bfe37f879c92b7 0x178a34dc69b0de9 0x110a4aec05700b2 0x1542f1495f8812) (w 0x167c4a1496180a6 0x258e159860c9287 0x25960bf848f0a29 0xd924b3c1070999)) (q (w 0x1e043b9491d923a 0x1a6e34d87628ee7 0x1dc23b1c2530ba1 0x121c28647718f42) (w 0x25ae255849692d3 0x1caa4b6c69f06c9 0x25be386872b8f32 0x1c624b8c59d0b11)))) (q (q (q (w 0x14cc47847198f32 0x25ce204851491e3 0x23f24bac5e70ce9 0x23f6286851301aa) (w 0x212c4bbc59d0cbd 0x212a441c8830c1a 0x179c3054979867e 0x25f648c800a92f7)) (q (w 0x134a4bfc3b909a5 0x123428a4981887a 0x1d863cb87609307 0x61a3cbc3c30885) (w 0xe8a0c3c83b0896 0x14d428649858a6a 0x262608a84ce930f 0x246a4c5c3810fcd))) (q (q (w 0x212a48dc83b0142 0x263631a86370cbe 0x20fa4c7c4210a21 0x23ce2a5854f11e6) (w 0x1dba165c1fb0595 0x1144423887b0bce 0x211440882530cee 0x6d42b6476f9052)) (q (w 0x135447c88fb1323 0x107c20b850b0a12 0x135441e450980b2 0x16421e84149327) (w 0x20fa284c509083e 0xffc201883b0aaa 0x265e267883c932b 0x20ec20985590a16))))) (q (q (q (q (w 0x260441e499980b2 0x10244c0c83f0aa6 0x142628489951332 0x2c4cac3c509a9) (w 0x266e1ed83a29333 0x133c24084d3083e 0x15542ac883f107a 0x123c20084d2933b)) (q (w 0x267441d84cf0902 0x10241f3876e8803 0x6fc1c6839303ce 0x23ec4ce883b11f2) (w 0x20ec4c085090802 0x20f2200c43f133a 0x267441d443f89a6 0x178c42244018802))) (q (q (w 0x1dbe12988288a13 0x246a4c0c5e11089 0x20ec22181870912 0x23ec2ac850d133b) (w 0x267e20084d3107a 0x20ec3fd891b0885 0x13542a78551091e 0x10044cf88f91082)) (q (w 0x246c2428186933f 0x20f42a588410886 0x155441d84010aa6 0x267c41f85570ff6) (w 0x20fc2a9883d09aa 0x12a41d1499f933e 0x61a4d1c8cf1343 0x154c41f89a58a66)))) (q (q (q (w 0x134c41e88f90ab2 0xc44326499f933e 0x133a4d3c65f0cca 0x14cc4c249a981aa) (w 0x26ae1c88816930b 0x220a4d6c38d1051 0x1422441c87b0cee 0x1b7c14f824904a6)) (q (w 0x205c3bd82090d42 0x220c414881110f6 0x15f41c683930722 0x133c42184830956) (w 0x267c0c384010786 0x20ec228884708a6 0x20fc4c885128a13 0x142441e85530d43))) (q (q (w 0x155435045098802 0x133a284c4010a12 0x157441f81870902 0x14243fd88fb0aae) (w 0x20fc2a989968a13 0x10941d184a90a66 0x14264cf83db0a12 0x144c21289a1099d)) (q (w 0x1fec1e288ff0772 0x152c41f84010aa2 0x267c420854f1076 0x245a200c50911f2) (w 0x1fec4a288f30136 0x21042a7883b0aa2 0x23cc0bd85150802 0x21042a887fb128a))))))) (q (q (q (q (q (q (w 0x10c40c345098802 0x1b7e47885088d43 0x220e42185711089 0xb5c1c087870c41) (w 0xf844c647878cee 0x21241c688290f0e 0x1f9c28b846d091a 0x14d429983a30a6e)) (q (w 0x1fec08c88170a12 0x100436f883b0aba 0x1e1e1ed84ca8dbf 0x14cc29a83a30dbe) (w 0x9c26546df8a12 0x100428880cd0016 0x1b7c28848f38dbe 0x245c02c850c922f))) (q (q (w 0x61a479c6df11e6 0x5ec48bc7fb0aba 0x267e0db856c9323 0x102c41d855d0ff6) (w 0x1b7c28489910a26 0x1b7e47984810802 0x120436f8945122d 0x1426200850911e6)) (q (w 0x1a6e2c6869b0645 0x170a36fc30506ad 0x23ce32f86610486 0x132c48bc4a9133d) (w 0x61c20085570ff6 0x20fc2a588410aaa 0x1d742c649918a12 0x204233bc6770c1a)))) (q (q (q (w 0x12bc4cf475d8726 0x16742cf884b0cbe 0x204443d82090cee 0xe941e188430726) (w 0x114c22888471322 0x1fec08c8817030e 0x152c2ab883b1082 0x1004284883f0aaa)) (q (w 0x14240dc88fa8a13 0x1dcc2e846778802 0x23e42ac89a49323 0x154c41f86770a22) (w 0x23e233bc509107a 0x20fc33b8507133e 0x142447d883d0aa6 0x9c4ce46778802))) (q (q (w 0x19dc41f88fd0a1a 0x23ec41e85590aa6 0x2694200850911f2 0x154c41f855911f2) (w 0x1c32200c509107a 0x14261cd8003128e 0x19de16782d51291 0x23e626784a90ad9)) (q (w 0x15b247dc45d0745 0xe842a248fd884a 0x16422145438a86 0x1e0e3a987828a8b) (w 0x18b24a3c48d099d 0x121c288899d895e 0x197c1218660933f 0x203c03887b8934b))))) (q (q (q (q (w 0x1a4634881f4901f 0x26be08a811b0015 0x15f24c7c98f0a29 0x1e8435a45938b26) (w 0x26ce31b88a69363 0x1ea24dac8a10ac9 0x19e427f89b79242 0x152c33f851d1373)) (q (w 0xfa41f885089377 0xf841ed859887d3 0x26fe2bc862c937b 0x144428680590829) (w 0xc8448481b0882b 0x15b40f684689383 0x188a4e1c3a1073e 0x17324e2c5d306c6))) (q (q (w 0x243c2b449c78bce 0x26c439f49c9898a 0x11d423785088e7f 0x1eb63d686789363) (w 0x115c47d47818f02 0xfbc0a5850291f7 0x225644a87429397 0x15a24e6c67d1371)) (q (w 0x5240d649cf9122 0xe8c240841293a3 0x27561e184d493a7 0x19e24ebc51d0a05) (w 0x90401a47a98f52 0x1a54384871c93b3 0x1d424edc00307f2 0x168430247838f06)))) (q (q (q (w 0x22f645e832093bb 0x6b2392c7810e49 0x17e40fe49df912e 0x1ccc446856493c3) (w 0x22364e781ac8e67 0x3fc483c9070359 0x278e030805c939f 0x8544f2c5b30b2d)) (q (w 0x19e43d7873693cf 0x221a4f4c4c50f5f 0x1e843d44897912e 0x19bc3cfc79f0f43) (w 0x27b628e89b493d7 0x279238ac7150735 0x27960fe85ff042e 0x197a4f7c56f0bc5))) (q (q (w 0x1e043bf49f18c1e 0x1cda3c0c6050eff 0x3fc4f447378ea6 0xbc4004826e93d3) (w 0xdac34f87b093e7 0x103400549f58cf2 0x1be638586f893ef 0x27e6079833f1179)) (q (w 0x27ee2658027099d 0x19824fec8a10ac5 0x7c22149ff86a2 0x280e4ca83c51403) (w 0x1d443a987a30ce9 0x1e8e1c083668ea3 0x132a502c6f90649 0x1992503c9fb079a)))))) (q (q (q (q (q (w 0x56c4fa434f869e 0x282e07f81ac9413 0x1c32506c4270745 0x1c361cd87550f32) (w 0x15bc507c59f0b11 0x1d3c48184c29423 0x284e1f385e28e9f 0x16dc2cb82370cc9)) (q (w 0x285e193862e942b 0x28662db82150b2d 0x286e32382e30c5d 0x287620980050795) (w 0x287e2cb80290795 0xf1c2cd4a218b2a 0x1654458859a9447 0x1c063d087009163))) (q (q (w 0x16bc32f47a186d2 0x289e255865e944b 0xdaa514c3e70bc1 0xe942684a2b82b6) (w 0x261e201898689a3 0x140a516c56f0b11 0x1c4c1cd4a2f82b6 0x28c62ab86788e27)) (q (w 0x193a519c56f0c59 0x28d631686330616 0x16242c7822d0b59 0x11d423783e8946f) (w 0x25be4b7839a9473 0x14523a1c7530e85 0x3fc19047538302 0x28f607084b49477)))) (q (q (q (w 0x104a380c70106cd 0x28fe2ee85db00b6 0x1474518889f0acd 0x22864508566913f) (w 0x26de33c89b70a01 0x21f2518c533115d 0xf0c2654a41875a 0x291603981ae9487)) (q (w 0x24a60398929035d 0x24ca447c681111d 0x1a0c4a64a47820e 0x221e2ab8886929b) (w 0x23324ebc54b13ad 0x1a142b448cd8d02 0x270e29e89c29493 0x27b24e4c54d1391))) (q (q (w 0x154444649ed8a96 0x24a62ae8928911b 0xa44fc551113d 0x1a5400146938d26) (w 0x1a2e34580028d2b 0xa346c68d0005 0x1b1c0fa40038d1e 0x1b1e36481f48d1f)) (q (w 0x7d2364c6cb03e9 0x1b3c0fa46cb8d9a 0xe6e388839a83eb 0x1ab233cc7b10cf1) (w 0x1e643aa46ad8e16 0x1b3e3cc86d28d9b 0x1b1a345c79b0d15 0x1e4c34646c78f36))))) (q (q (q (q (w 0x1b263c986c88d1b 0xa369c7790ead 0x1de436540038ef2 0xe6e3bc839a8d97) (w 0x1cb2362c74b0d89 0x1d2c349470b8e96 0x1c463a587128d27 0x1b62352c7090d49)) (q (w 0x1c2434a46d98e12 0x1c262ad8a0a8d2b 0x27b2389c057126d 0x156c4f4472d8cfe) (w 0x1d5633f889e8e97 0x1e8a3abc9210e41 0xca446a477982a2 0x125406b862e8653))) (q (q (w 0x16942d388a48f27 0x1dfe3bf860a8f33 0xd9a3cdc6930ddd 0x1be419047a38292) (w 0x227e0a587088f63 0x18ca49bc4a91339 0x1a524cec62f0956 0x140a4f4c0fd01ee)) (q (w 0x14940a886750e7a 0x1914512473d8702 0xebc1d3850893db 0x292e29289ca9417) (w 0x182a519c46d1465 0x22544e54a4d926a 0x293e34a875a9397 0x18c2528c6950e5d)))) (q (q (q (w 0x7fc2cc4a5388da 0x295e1d2859d14ab 0x1dfa52cc8950a05 0x11b4288477f8bce) (w 0x143252ec14714b7 0x297e29a848d083e 0x19ba530c79f0ce5 0x244427f861d0b92)) (q (w 0x1de430c85008b93 0x18643394a638ce6 0x299614385fe8c33 0x29a62ed8a678bc6) (w 0x130a535c0e909a5 0xe9c1f44a6d81e6 0x18d430e4a6f875e 0x1c443b54a718ade))) (q (q (w 0x29d61d2895e94e7 0x229253bc10f0015 0x181253cc5f30be2 0x1c5c1db4a7b8bce) (w 0x51c28843b78d2a 0x29fe0a3851294fb 0x2882540c40914d1 0x11b42674a838b5e)) (q (w 0x2a1e31a8660950b 0x298e292815114c5 0x2a260a585250a01 0x6840ce80c901c9) (w 0x135601184d49517 0x11f24dcc3ef1371 0x1a5438b496f92de 0x2a3e08584ce951b)))))))) (q (q (q (q (q (q (q (w 0x7f2548c46d09fd 0x1962549c2c7058a 0x2a562d4860d045e 0x126254bc5e70cdd) (w 0x2a6626984cb01a2 0x16c42ca4a9b877a 0xef42ca4a9d877a 0x2a862bc8a9c953f)) (q (w 0x2302551c10b09a5 0x15e451a4aa58792 0x2aa62bc85da954f 0x1a52555c11109a5) (w 0x10e421a80410022 0x1314060847f0e5e 0x5a42884aad8982 0x2ac60b6800a955f))) (q (q (w 0x176a559c7590ae5 0x238a55ac5f70806 0x238e2868513091e 0x10e421a804107f5) (w 0x2ae6247800a956f 0x1db255dc3a509a5 0xef42654abd8d2e 0x2a5e31b8a96957f)) (q (w 0x144a560c1711305 0xc41234ac3881e 0x144c02b85e2848f 0xf742cb4ac5881e) (w 0x1d3c2b24ac78b36 0x2aa42108a3e8e9f 0xf242694ac98af2 0x237e46f81ac9597)))) (q (q (q (w 0x2b3608781070015 0x125a567c0db01b1 0x2402568c51301aa 0x2b4e2888631028e) (w 0xfa2548c3e71521 0xeb42604ad581fa 0x2b6623684c095af 0x2a6256dc5f10c09)) (q (w 0x2a6a56ec39f07b6 0x3a45424a9b873e 0x2b86236862095bf 0xe8a571c3e70a25) (w 0x2992572c53b0a72 0x29962ed85e30856 0x1b6e36486db04b5 0x134a573c1171595))) (q (q (w 0x1c644894ae9822e 0x29cc2d54aeb956e 0xe043a8856694e7 0xa410f47518a5e) (w 0x134a576c5970b2a 0xce43304aef877a 0x289425589a695e3 0xcac5764af38b5e)) (q (w 0x2bd62cb8a150cca 0x131a57bc4030745 0x176a57cc47701ee 0x16ec1d14afb8bee) (w 0x17ec02b826e95fb 0x16522fdc5db0bc6 0x16d454f4aff8b6a 0x2c0608d8aca953f))))) (q (q (q (q (w 0x2c0e29384d70ac5 0x2894582c4af134d 0x16ec4d34b078b5e 0x26845034b09873e) (w 0x2b46568850c9617 0x4b6059812d0361 0x2bd2586c16d0a21 0xb3419b4b0f8b5e)) (q (w 0x1a4c36b4b118672 0xe7c1f089a68daf 0x2c5611b83569627 0x2c5e3d5878b0c39) (w 0x193218ac3150c99 0x17722e1c5c303f2 0x11cc56b4b198ade 0x124c31947af8f5e))) (q (q (w 0xc9c1b882f095af 0x18c458dc30501a6 0x10ac211850c963b 0x1dd646c8774963f) (w 0x18c2590c4250745 0x281a591c64705ce 0x19c05c4b2588da 0x1e4e3c9862c964f)) (q (w 0x2bd2594c579153d 0xe045314af58af2 0x29941d08ad094c7 0xf0c2ca4b2b9502) (w 0x2cbe143826e965b 0x110a373c6c70dcd 0x12ac1d14b31811a 0x2cd6046800a9667)))) (q (q (q (w 0x1c641fc4b378122 0x12ac45747199226 0x137c5364b39895e 0x2cee1f0865e94db) (w 0x502595c4091655 0x5061e78027003a 0x187a59ecae50a25 0x2a6259fc63d05a2)) (q (w 0x2bea5a0c39f0772 0x37406c4afb87fe 0x169c102858a81bb 0x2d1607f81b09687) (w 0x190a5a3c021043d 0x16623c8c7110f22 0x2a142804b498b3a 0x262624889889697))) (q (q (w 0x120c5a6c6450c59 0x2d4632288f2969f 0x133a4aac44712a9 0x16bc57a4b538922) (w 0x2d562bd893695eb 0xbc25abc0ff110d 0xf9c2214b59860e 0x2d7631a863096b7)) (q (w 0x19724d0c4211341 0x1bb416e465d913a 0x1bb6166862285bb 0x174a44ec3c70885) (w 0x8745114b5f84ae 0x2c362498b0c96c3 0x2d8e10e83c70b31 0xf0c26980d11485)))))) (q (q (q (q (q (w 0x2d9e11a859896cb 0x19923c6c7370f19 0x2dae2db8b6986aa 0x130a57fc3bb15fd) (w 0x5940df4b6d88e6 0x2dc623984c096df 0x2a5b9c59f0c19 0x226c4a14b758816)) (q (w 0x23a647483689287 0x132a5bbc57b1469 0x18fc53c4b798772 0x5442804b7b8c82) (w 0x2dfe2bc88b096fb 0x945c0c0d10015 0x2e161e284d29707 0x105a5c3c5790bc5))) (q (q (w 0x19d25c4c4430892 0x13c44da4b8b8702 0x54c0ab8694971b 0x5540ac8692971f) (w 0x14fc29e83a29723 0x2d6e0368b5a9727 0x164a5cac09d0885 0x35428645938c2e)) (q (w 0x84c2cb4b978a26 0x67406481a09733 0x2aa42bc8a669737 0xb9c323862e94cf) (w 0x194e329866e85cf 0x1aa519ca33138d 0x2e760cc819b051e 0x2e7e0a58557035d)))) (q (q (q (w 0x166a5d0c1d30fc1 0x2c1432f4ba383fe 0x269c2e188f2960b 0x274051800a8b87) (w 0x2e9e31a8662974b 0xc8a38dc6c90e35 0x18d419c861d0de2 0x134a378c65f0cca)) (q (w 0x2a5d4c4cb1706 0x107c2334bab803e 0x2ebe067800a975b 0x145428984a91641) (w 0x2ec618582f09643 0x19c25d9c6330c5a 0x12343194bb58bde 0x18b41858632976f))) (q (q (w 0x9e44a44bb9891a 0x2ee417886329777 0x8ec10f4bbd891a 0x4fa5dfc5950b36) (w 0x11543e14bc181b6 0x2f162b785d29787 0x176a5e3c42b0bfd 0x166a597c5e3165e)) (q (w 0xe942c74bc98786 0x2f361ed8b209797 0xef41d14bcf8886 0x2f4e1e18bbe97a3) (w 0x25225eac46d0c45 0x18825ebc20b0406 0x17942f047038e06 0x11aa5edc3e717b3))))) (q (q (q (q (w 0x1e243104bdd884a 0x2f86372829e97bf 0x21c25f1c2d7063d 0x2f9619c833f0cca) (w 0xe8a5f3c3c309a5 0xf74269497f92fe 0x84011859a97d3 0x2f661248bd897d7)) (q (w 0x1d4c24b84a90a25 0x14004812297db 0x2fbe25484968247 0x165a5f8c20910c5) (w 0xdec1b24bf38b5e 0x14f43504bf5859e 0x25c432f4bf78ada 0x1a2c36a821092e3))) (q (q (w 0x177421185e297f3 0x1d404187b68847 0x1ff403887be97f7 0xeb421c47bf97f6) (w 0x1b8637082a497f7 0x20fa5fec0831131 0x2fc440f4bff8e5a 0x300607f84c297e3)) (q (w 0x21043fd81cd0f79 0x1ff40a487e89807 0x5243f94c059056 0x1fb2603c8371012) (w 0x17e42ee4c098292 0x215c38488089817 0x242418f4857904a 0x181242bc82510ae)))) (q (q (q (w 0x1bd449a89098cfa 0x14944e646f5863e 0x1bd637a881d0fc6 0x166c0ff885711c2) (w 0xb34206800b078e 0x215e2c083e70b3a 0x104c00283cb177d 0x20240a587f2939b)) (q (w 0xb3442b86f510be 0x7fc47083e70b3a 0x103400583c70b36 0x2e0c00d813d0382) (w 0x103400583c70b36 0xdc41ab819f139a 0x121c256838d0716 0x23cc1d18b4f126e))) (q (q (w 0x108c605833908da 0xa4c14885e50bc6 0x7f446a82630bba 0x197c4d28661060a) (w 0xc16317862d01ae 0xc1237ac0ff1381 0x1812182c65f07c2 0x25b433c47f38d0a)) (q (w 0x20ec04187fa90af 0x96434986dc91c3 0x25b6366857684b3 0x20fa04fc09f0015) (w 0x26404f49cd87de 0x303601a813c813f 0x5d60ba81790015 0xf2a015c3c70055))))))) (q (q (q (q (q (q (w 0x15e42cd4179958e 0x210c1d6883c981f 0x304e2bc85969823 0x125260ac3a50b35) (w 0xfbc39e4c178952 0x1fd427887cc8e7b 0x218427887d88f9b 0x20c428f87e49833)) (q (w 0x30763ad85749837 0xfbc21a4c1f8d2e 0x147429787ea9843 0x15b447e85469847) (w 0x1cce3998b6c984b 0x260a613c5711041 0x18d45294c2980aa 0xe741cf854694a7))) (q (q (w 0x24e661189389857 0x472616c5e7100d 0xe8a617c4cf13f6 0x7f222cc45908be) (w 0x5c42894c31850e 0x3c0164c33881e 0xe84233400f87b2 0x30d61ed8594805b)) (q (w 0xcc09e45bf8b7e 0x30e61cf88fa986f 0x132a61dc5af0c29 0x1640c14c3d8b22) (w 0x31063c58622987f 0xe8a621c3ef0a05 0x5cc2884c4588c2 0x2a6400383cc988f)))) (q (q (q (w 0x179c3c04c498932 0x285c18247818cfa 0x94c2e74a178af2 0x313628e88009897) (w 0x2a2dbc5b70b2d 0x103c0054c4f8922 0x314e46e82a298a3 0x315631782e30609)) (q (w 0x315e2fb85b10745 0xe8a375c6eb0d1d 0xcd42694c598b6a 0x317633f884098b7) (w 0x22ae2b888ab0f59 0x171252cc15114b1 0x13943ed4c5f87c2 0x137c4354c6189ba))) (q (q (w 0xbd23efcc610fbe 0x3186185862901ae 0x318e1cf83a108d1 0x281a3a3c7470ce1) (w 0xfe2632c4cb07ba 0xf8c01a43f98e36 0x114423187be806b 0x33c1988bb08e37)) (q (w 0x267424184cf0c5a 0x17f62de85fc9763 0x15b2539c3a714e5 0x109c2f04c678a6e) (w 0x512635c41f18d3 0x20c40c4c6d81be 0xc56257831498df 0x28ba007c22b001d))))) (q (q (q (q (w 0x19f44bd422b8aae 0x1c1e33d870692f7 0x30024bac67d12e9 0x154c5b64a2f8ab6) (w 0x2a262ab8a8896db 0x292a522c55d1489 0x15345814a4b8aaa 0x230e2ab88c29607)) (q (w 0x2d1257cc55b15f1 0x1a142b34b458ab6 0x29ee3428a7a9803 0x17f23d7c5550f5d) (w 0xeb453945fd83ee 0x22b634088ac94e7 0x27f24d9c67b1365 0x1a0454a49fd8d0a))) (q (q (w 0x2a400280aa952b 0x48400381248153 0x48634289dc8157 0x2b6a092c67f1605) (w 0x153453649dd8cfa 0x154e2a98b7094db 0x3002581c54f086d 0x1a0454b4b718a9e)) (q (w 0x27f62a789fc952f 0x1d424dcc5551371 0x1d421c47518cfe 0x21a2a6c54d075a) (w 0x18ba043c68d0d52 0x1352354c99d0c9e 0x1c0c144d5803e 0x145c2884c01800a)))) (q (q (q (w 0x222c2bc8a1e98e3 0x31ce2b8858a943f 0x163263ac409179d 0x107c2094c77875a) (w 0x31ee1e684d298f3 0x1f9a63ec5e70b9d 0x2b1c2e241d183a2 0x1bec1a24c7f8b2e)) (q (w 0x16c1374c818d8e 0x16aa641c5dd0bb6 0xeac4d845ab957a 0x32161c087068757) (w 0x321e2ee84230bfd 0x1a220bcc1790b35 0x2152644c005081a 0x2156434885b16da))) (q (q (w 0x174a434c3ef0a09 0xf9401b4c8b87de 0xd0e1a188a4991b 0x2ca647c5070995) (w 0x12ac32648b99172 0x324e31b88269923 0x19622e1c4af0b85 0x28c44e4c958b3e)) (q (w 0x1b9e37382b6913b 0x27ea64bc48d0c59 0x5cc2894c99891a 0x1d4e20787529937) (w 0x25ea5e3cbc70bc1 0x2db23bec9750efa 0xf843324c9d89ca 0x1e363c68620993f)))))) (q (q (q (q (q (w 0x3286643828d0bb9 0x31c2651c2b30f6d 0x1e7c3834c7188da 0x294c339479f8cf6) (w 0x1d0c3ce8a538a02 0x1ff2652c8931136 0xeb45564ca7875a 0x32a616b8320955b)) (q (w 0x2a3a3c7470c3d 0x1c0c1b54b6596ca 0x144c286814708da 0x22de03988b68e07) (w 0x2bb2655c1490fd5 0x56c6554cad8b5e 0x3fc07787d69957 0x1a6e104869a8faf))) (q (q (w 0x32be40a82531045 0x2282658c0e9099d 0x1a0c5c64cb38d06 0x2e3620088310fa6) (w 0x1f8265ac6831145 0x1f9265bc15102b6 0x3c44164cb98296 0x206a65dc7d30ff2)) (q (w 0x1f463eb87d101e2 0x1f5e0e481cb0f85 0x10da40dc209117d 0x19e246ec2a111ba) (w 0xf7443b4be197c2 0x32f61ed887687bb 0x33c005840b18c9 0x326443b86310b22)))) (q (q (q (w 0xf741d184af126e 0x14444c789471306 0x19f43d643dd891a 0xeb4041843a9933) (w 0x330607f8322997f 0xa8c14f803f1775 0x330e5d784ce9777 0x17fa662c2d50649)) (q (w 0xc040fa442f885e 0xd2c08e4cc78452 0x3326004800506a6 0x66c0cb80690a81) (w 0x215639b88549997 0x21b2666c87b108d 0xa8c46288230412 0x334611e82c8999f))) (q (q (w 0x140a669c5e71895 0x1c40d748e991d2 0x149c3884cd582b6 0x335e13a8c868e23) (w 0x336629585270e29 0x15a266dc40f0bc5 0x14ac3884cdd89da 0x337e3ac85748e23)) (q (w 0x83a511c21b1445 0x92c34b4ce1802e 0x194e329856299c7 0x339619e833b0d2d) (w 0x8242c54ce78be6 0x33ae0b7800a99d3 0x159a676c7730b9d 0x10245cb4cef8a3a))))) (q (q (q (q (w 0x33ce5f5817899e3 0x16da67ac1570d0d 0x3262109c5790426 0x17822dbc5e719da) (w 0x116267bc5f70806 0x125267cc56d0a7a 0x140a67dc633133a 0x23ea2e5c6750b96)) (q (w 0x24845294cfd93da 0x19f46774a539222 0x33fe07d868699df 0xd9c38288d90acd) (w 0x15441c081490a5e 0x147446f4d018cfe 0x340e33f855102b6 0x2df2682c35f1179))) (q (q (w 0x1b3c347451f8a3e 0x2b8631a8ae096fb 0x1a3a683c2d70e01 0x21fc5ee4d0986fa) (w 0x342e3408c9497bb 0x16b2686c6351449 0x343e2c5858f07aa 0xc7a688c5b50cc9)) (q (w 0xc92689c33d0402 0x33d268ac2a50356 0x345e3478cf582a6 0x34541bf82070402) (w 0x1b944fa836517ea 0x346633c869f0df2 0x158a67fc0f519fd 0x94c42b4d1b89da)))) (q (q (q (w 0x34762f28c3a90af 0x347e34786cd0ae5 0x348603e80770d25 0x294a3ffc7d10ffd) (w 0x2f3a691c51d02b6 0x34962f1896100ae 0x24060ad89011a45 0xa36141828d0bc1)) (q (w 0xd92622c45b1889 0xea421a4d2384a6 0xfee38e871507f6 0x3442693c5710c45) (w 0x1dc42e94d1186a2 0x343a694c5710f52 0x20c4614d2b8eda 0x1d8e1f787629a5b))) (q (q (w 0x31b20f7c1ef0ad9 0xf8c09e4d2f8692 0x1e6e3cd82e09a63 0x58e34686af02c5) (w 0x1e6a357c46d145d 0xeb44ac479b8186 0x18a431583049a67 0xa441448c3a8c53)) (q (w 0x204447088988c57 0x14745304d358ff6 0x31be63787f694c3 0x1f3a4bcc9790fa9) (w 0x34de25b87d101e6 0x3c469cc0830361 0x34f61a986609a77 0x34fe3a184bb0a01))))))))) (q (q (q (q (q (q (q (q (w 0x277a485c2091215 0x34fe4da88931a7e 0x277c39b84fb0985 0x1ae26a0c893136a) (w 0x1d43de4a4d949a 0x14743e04d439076 0x29362f28a4c9a8b 0x14a629685290e29)) (q (w 0x34fa296c6bd173d 0x314c5fd4b9f82b6 0x30144ef4c538412 0xb343804c0597fa) (w 0x351e12987a09a7f 0x20726a4c5af0cc9 0x7f2429c85301fe 0x146c4504d4b86a6))) (q (q (w 0x24410e802a9a9b 0x7f2015c02f021a 0x1c0c44d4f8616 0x56c40a4d51800a) (w 0x355603481989aa7 0x355e29c80e10331 0x2a6acc0df0275 0xa526adc16f02d6)) (q (w 0xa5603382630bf2 0x35761a986470cc1 0x4f263bc20918ed 0x18d469e4d5f8962) (w 0x213c2f388509a7b 0x3586070813e90a3 0x358e16b84730c45 0xa3e1c3828f0331)))) (q (q (q (w 0x18b431780d711a9 0x5740af869281af 0x1aee35d83469acb 0x28226b3c4710a11) (w 0xb34175882904a6 0x130c1d584c485d7 0xeac0d4872c8757 0x240c26e807d00ee)) (q (w 0x146c2b143ab8f56 0x137444d874d0756 0x28260e387e68757 0x29ca515c2531455) (w 0xd446a44d6987d6 0x5641fa85049ad7 0xf7e1ef814287eb 0x31ca6b6c28303f9))) (q (q (w 0x14b43a24d6f8412 0x71c0e687b48a5b 0x328e65188088e8b 0x1eda296c52d1495) (w 0x1fe23a2c7451742 0x2742525c82b0106 0x7143f64ba1838e 0x35ce0e587d49ae3)) (q (w 0x350626f80f11a81 0x4b26bac4f11071 0x2aa2096c6bd0d5a 0x1f4a6bbcb87050e) (w 0x14bc3f44d759aea 0x7340ea87ce8fd3 0x1edc0e587b29af3 0x12c407247b39af2))))) (q (q (q (q (w 0x2cba6bcc197033a 0x2e843e64d7b8812 0x51c0cf47cd9aea 0x1f040ad87ba9afb) (w 0x35fe0d881ad00e2 0x143a6c0c1710a1d 0x34043fa4d83887a 0x10345984d859072)) (q (w 0x361e62f8b2c9663 0x20ba6c4c26d0bc5 0xabc0fa4c1b9836 0x258e2cf89629b17) (w 0x4826c6c0290441 0x1bf4365839b0be6 0x197431f8641068a 0x167c56d8795111e))) (q (q (w 0x351a56dc89b0ef6 0x221c3f54d478702 0x179c4f54d8f93a2 0x234e46982a09b23) (w 0xe842018a6515a1 0x365617d88c89b27 0x1f4e3e984df1059 0x20e26cbc6371159)) (q (w 0xf8c01b4b8d971a 0x91464640378172 0xa4e149842e991b 0x34da217c2971999) (w 0x15645fd4ccd8632 0x30862aa8c2097f7 0x2e8228fc54b0a3d 0x155c1fa4ba18aa2)))) (q (q (q (w 0x32fe2ac8cbe87eb 0x33ba66ec54f19b9 0x1a0c68d4cef8a96 0xa5616282949a37) (w 0x1bd24b1c68112c5 0x7a467c46f58ab6 0x34ee2ac8d3a9a6f 0x237a2adc55b139d)) (q (w 0x71c68045518aa2 0x273e33f8a6091bf 0x1cca2aec55d17f9 0x19fc4da47338a96) (w 0x4b60e4812c94c3 0x2402329c6830ca5 0x1a0c66e49018a96 0x33762a78d1a97fb))) (q (q (w 0x310a14ac3850529 0x155c66a4c438aaa 0x1dfe33e877e99ab 0x364a2a5c54b139d) (w 0x155445b49cf956a 0x22de33f89008aab 0xbaa1fdc54f07f5 0x156455642eb8aae)) (q (w 0xb61cf802c8a9f 0x155e49087890b91 0x27422accca71009 0x236c5fd45c981e2) (w 0x23344658c1e9203 0x321a556c5e719a6 0x137441842918522 0xc16e482d905a)))))) (q (q (q (q (q (w 0x1f0c6b8880285bb 0xe9453547458e8a 0x307e38b83b494d7 0x361a435cd8510d5) (w 0x2cb65968bc90476 0x1e8a653c48d0a19 0x23e422c47a38702 0x2afe55f83a291f3)) (q (w 0x842642c5251909 0x1b1c46486d50002 0x9f417d82270003 0x23145158369054a) (w 0x23ac47a86c784a6 0x23260ad86b50d72 0x21d442c84dd10cd 0x20b6416883890b3))) (q (q (w 0x20e665b8cab1001 0x2462515c1cd1491 0x35cc3fd4d01822a 0x88611c82209a37) (w 0x1ef26b8cd971091 0x238415241d583aa 0x210c6b888469b0b 0x361e27887d49ae3)) (q (w 0x18c26c9c6370a95 0x346c65a4d97895e 0x2c426c3cd870722 0x18dc310865903fe) (w 0x210c424859f125a 0x1ea43c4889b0f2a 0x11b442387ab0ec2 0x44426984cf074a)))) (q (q (q (w 0x361c6b884dd107a 0x21141248b188c43 0x17942f3829f0b16 0x22a446682030562) (w 0x326456d893511ea 0xc6409488430b3e 0x23464448cd9022 0xe3c4668d8695b7)) (q (w 0x2c460b88b3c919b 0x1a1a466c8cd108d 0x1404489820b02ba 0x22a43a189dd125a) (w 0xe428e8893126a 0x2c41f859f1932 0x139c40888431052 0xe94236898909da))) (q (q (w 0x444267848d09a6 0x188446684dd107a 0x25d20aecd870712 0xe3c0ae46218a3a) (w 0x356c3f3415d908e 0x5d60ba87fb038e 0x144c23685170e9d 0x7543ea474f8a2a)) (q (w 0x1f54088891883ab 0x233626e84f1107a 0x2c6606d81e90275 0x1fea6b8c4dd132d) (w 0x1f343e74a099412 0x30623e6c0e90222 0x4443e78d75110e 0x9ac66d4c1981d2))))) (q (q (q (q (w 0x361e0f481969aeb 0x211441f88691075 0x3666020871890d3 0x2b5a184c309033d) (w 0x1d0c5a54ad785da 0x1d5c6104d9b9126 0x5760ae884a8eaf 0x31ee24c839f18f5)) (q (w 0x32d2693c4731a4d 0x30626cec83d09ba 0x11543de4c198232 0x20a43fd8cd51b3f) (w 0x368628e8cb299ab 0xf34449869d19a9 0x134c24c8391073e 0x32d42788c191ae2))) (q (q (w 0x24449869d1b3a 0x33561c4881102ba 0x335263dcc7b099d 0xbac3fd4cd5871e) (w 0x23442694da3908a 0x134c24188d09b4b 0x13c441e8c191ae2 0x224c65a869d09ba)) (q (w 0x23461c48cd502ba 0x202c403894f0aad 0x1ea428e8d9b02b6 0x30646b8846d0722) (w 0x228c26e84f1107a 0xe24449869d1052 0x20f44c4800a8aaf 0x155c46888a309ba)))) (q (q (q (w 0x202e26e872c8aaf 0x2cbc4a7c3e71375 0x1a7460c8d7108da 0x15f4405883d1126) (w 0xe24468872d09e2 0x26246ce45578aae 0xe3c46885570016 0x23461c788108aaf)) (q (w 0x20f22abc557107d 0x2114260840f1572 0x11b458b85710b06 0x195c28b85110a26) (w 0x226c3ca8637136a 0x256a2c1c8930e6e 0x103c2ed85130bca 0x11b458b8571108a))) (q (q (w 0x1f5400581111ae2 0x137427888cd107a 0x1e7431b857d0b06 0x160e42188491136) (w 0x20f46808c510a29 0x160c2ab495b89ba 0x26261ed83cc8b07 0x13046088b751075)) (q (w 0x20f426e88930e6e 0x3146608883a9833 0x11b4249848d1831 0x155c2c185110a26) (w 0x15ec29c8a349833 0x133c4ad81190f9a 0x13c434e883d091a 0xe244da889309ba))))))) (q (q (q (q (q (q (w 0x306428b85570b06 0x1f366d0883e8b07 0x256e0bf81810015 0x26d460cc52f0fcd) (w 0x33526cdc17119ab 0x366c66ac00b02da 0x21146a387e69b37 0x5c40a388d11052)) (q (w 0x137441e8d010016 0x160c3e6895b1b36 0x15f44ae8cd492b7 0x20f4680800a99ab) (w 0x1f344ae8cd509ba 0x1f362be858312b6 0x210c42487af1075 0x164028868899ab))) (q (q (w 0x34c06a86329a03 0x366e28b850c9a8f 0x1fa42868c1115b1 0x1eac4da89030a2e) (w 0x1fa6644883d09ba 0x133c25783310c61 0x1fa4246850d0a92 0x15c0b885e10bee)) (q (w 0x157c005805900a2 0x1f344ad815d0b06 0x35c445143318aae 0x160c19880cd01aa) (w 0x115466a883e8663 0xe442af8c030aaf 0x20f426e833102ba 0x20f426e85568b07)))) (q (q (q (w 0x115463d45579806 0x346c088855f1806 0x20fa3f4c3910f9b 0x332c1bb88491b26) (w 0x28242af8c030382 0x160c3f480db148e 0x5741c88d1b1412 0x157c2ab45838662)) (q (w 0x4444d487cc8aaf 0x160c1c88d1b0aae 0x33ea2abc33102ba 0x160e41f857b1b46) (w 0x130465f85a51471 0x15dc628883b0b12 0x1d642c185c715b6 0x6cc07b80fd0d26))) (q (q (w 0x20fc3fd83ab02b6 0x1d8448186171052 0x236c33c86bd0f56 0x20f426e80390f5a) (w 0xeae421855f1806 0x56c2c1c51d1695 0x2484414883f0ff6 0x2c1d581110f52)) (q (w 0x1f3619883911a36 0x13043f4c45518a1 0x124441e84dd12b7 0x41406d80d908da) (w 0x1eac48187cd05da 0x346c6018a090712 0x5742af83911022 0x20fa3e6c5570662))))) (q (q (q (q (w 0x2c1d581110b06 0x1ea44908d1b028e 0x196a1d5c33102ea 0x4ea2c1c33916ba) (w 0x35c42c183370442 0x34c06680c901aa 0x204444d87950756 0x155c3e683911a36)) (q (w 0x2cf2064c3310382 0xdec3cf413b880a 0x8cc2d2834519b2 0x1e5431b89b30cae) (w 0x1a2c34a86fb1136 0x1fa42628af901fa 0x240c01c883d09ba 0x3f641488490f56))) (q (q (w 0x1fec07e81111b49 0x210c094815d0632 0x70468d80611aae 0x300c00583891412) (w 0xcc42af80c90722 0x2b9405a819881fb 0x26cc19c8b190066 0x300c0e08849119a)) (q (w 0x346c06d81050abe 0x32407e83911412 0x103c5bb40fd8662 0x240c4ad42218a2a) (w 0x20f426e883d0f56 0x355c110846d091a 0x300c68d81c100c2 0x2b3a110ca090abe)))) (q (q (q (w 0x2c24982ed020a 0x346c0ae80fd0442 0xcc406483911412 0x3241c88a0911ca) (w 0x24dc2a040c98662 0x1f9c0e987bc81fb 0x3261c780c883a7 0x212a110c4771acd)) (q (w 0xf1c2be43318192 0x14204895f165e 0xeae24184ce868b 0x124431945578d42) (w 0x6045f6458385da 0x1014286465b8012 0x1f36256813c8df7 0x10523f4cb1308d1))) (q (q (w 0x103c28646fb8df6 0x120435048cd882a 0xf24012859a92b7 0x3a41904acf9596) (w 0x196e205865a95b3 0x20423ffcccd0ffd 0x26845324af98716 0x23ca58cc937146a)) (q (w 0x121c20a45c38b86 0x26c0df4b4b8742 0x2dde0898b5296bb 0x2b0a5f6c3bf0999) (w 0x2f4443b4ac382f6 0x165c11a85fc97a3 0x15b211accad0b5e 0x120c50345fd83ca)))))) (q (q (q (q (q (w 0x1992656c9ed18f7 0x28542d7864b06ae 0x2e4c2b64ccd944a 0x359e20b844299ab) (w 0x2eca6c9c9851695 0x254a6ceca070af2 0xc3c0734a5b94b6 0x176a073c13d0286)) (q (w 0x100444d4da1884e 0x1d5e3ab8c429b47 0x10426d2c979102d 0x22546214da78842) (w 0x20ec33d81511b53 0x20a441f87e7108a 0x205a6d5c4011096 0x1fec47088431036))) (q (q (w 0x7c269481b8802 0x19f439e4dad8046 0x20fc422883b0bce 0x1cf620088470fce) (w 0x21d23dac0730f69 0x201a43ac67b0cfa 0x36be40087fd1372 0x36c6200815b0a01)) (q (w 0x36c26d4c15b1b51 0x23ea6d9c8870e7e 0x1f5c4014db58a7a 0x1d5a3d9c7b30fb6) (w 0x100444a475782b6 0x1f540e187fa8faf 0xe0447448958fce 0x23a61f7840102a2)))) (q (q (q (w 0x1744621836112e9 0x226c3b987430f3a 0x179c33e8c991126 0x10044da4db78802) (w 0x100469f8ca4936b 0x10ac49b8546994b 0x2eca2a3cac90af2 0x1ea42368771178a)) (q (w 0x34fe0a88ca4978b 0x281c254856b1849 0x32b447d4db98a8e 0x30ac1ad8dab1b77) (w 0x36d46158db90a2e 0xe741cf85409b57 0xd6c5e289ba9b73 0xfbc12983910802))) (q (q (w 0x204441f88451082 0x36ac62e8b770726 0x2ddc6ce4bc59076 0x36f621285409b3b) (w 0xe446ce8dbf8952 0x2f146d58db906b6 0x100410486e0978b 0x1fec6d488448dc3)) (q (w 0x2f1428b883f1076 0x36762008dab18ba 0x2b242bc842b01f9 0x24845928db081fb) (w 0x3f46dc85170f52 0x2f143fd84011b56 0x20fc6d58d9d18ba 0xd3e2de834e964b))))) (q (q (q (q (w 0x211c42283ef1b6d 0x2f1628b8b251076 0xe0469f4d9d907e 0x36a659288469a7f) (w 0x21d428b8d3f0fcd 0x25b45a14dab964a 0xf445bd891312db 0x2b2440b88431726)) (q (w 0x19cc2f285f10c7e 0x171c30b85170cea 0x1eac3b087a91222 0x2a44533463f8802) (w 0x2a8a548c401154e 0xce46d2810b07be 0x244c4b6869687bf 0x250c32c84a70e2a))) (q (q (w 0x210c2cf89dd07be 0x205c5c983d11522 0x145c31f837b06fe 0x24846ce85c70c2e) (w 0x226c3ca877b0f52 0x2c9443a87ab0ec2 0x78429f853d1b52 0xf7e1c884011b56)) (q (w 0x284231fc15b0ff5 0x11b42658a35074a 0x1fec5488db11086 0x36ac29e853f07be) (w 0x24846ce85171b52 0x21d43d587610f52 0xf7e4258401164a 0x218c4a1ccdd16f5)))) (q (q (q (w 0x207c106892c92db 0x7d466e83a91aca 0x13fc1fc896d16f6 0x57c1c88a0708da) (w 0x10042f885f30c82 0x1ff44a1880282bf 0x20420afc15b02be 0x1fec30683930562)) (q (w 0x56c423815f0b52 0x248465286750ce6 0x224c46c87a91222 0x1eac3b0889b0ef6) (w 0x19a454a415f8802 0x33743f984e714f2 0x210c420859f13fa 0x57c1bd883b108e))) (q (q (w 0x226c46c877b0f2a 0x212c43a84011126 0x145c1ef8db901fa 0x20fc6ce85c7164a) (w 0x14fc62c865e82bf 0x22400543df8a7a 0x151c5c980fc87f3 0x16a60af8bc51652)) (q (w 0x1402320cb3b11e5 0x46423688171a0a 0x19cc19c84cb01d2 0x18d464f83db119e) (w 0x1ea448889210c82 0x11b43c347fd8802 0x1ff43fd8db11137 0x145c69f87e71726)))))))) (q (q (q (q (q (q (q (w 0x1ff620087a91242 0xf9c479862514c9 0x145c503846d09fe 0x36e45e287a91242) (w 0x2c940af85a90ffa 0x33c194415f8802 0x16a633e88468653 0x22da0afcb2502be)) (q (w 0x164431647fd91d6 0x30b440448b78cbe 0x25b645b84ca9287 0x20fa508c4a9095e) (w 0x9bc2f0415f82be 0x29e64fe8846946b 0x271a3b1c5e70ec5 0xefc4604a9187de))) (q (q (w 0x369445e8816964b 0x26e44224b298802 0x282650488409677 0x133c5d980cf0c65) (w 0x36c083813c96f7 0x228620088a0978b 0x7544204c2d8a2e 0x134c0128bbe83ab)) (q (w 0x32962bc83bd158e 0x1fea53cca791075 0x20ec42287e71396 0xe3449185170802) (w 0x28ca4e5c15f1052 0x36444dc87710c6a 0x2c2a519c3ef0f52 0x57c4144b0b884a)))) (q (q (q (w 0x34162548a0699bb 0x212c4238b731085 0x151e2a38b0a96e7 0x272e41f8c2b1396) (w 0x36ea519c4011465 0x2c2e4e585431856 0x14b26cec38b1051 0x1f9c42287fb11c2)) (q (w 0x367440889ad1076 0x14b641f81c102be 0x30924d6ca1116a1 0x30ac58589ad0a5a) (w 0x30ac2a385431396 0x1f1410487b88a5b 0x151e37088168a87 0x365a4d6c8e11086))) (q (q (w 0xe2c66e49cb8952 0x134623684d09423 0x10ea585c3771995 0x26e446d846d1102) (w 0x211447083ef0f5a 0x317428b8811071a 0x57c6da88291076 0x20fc200852d1422)) (q (w 0x281c2368b3a9103 0x211451988469677 0x220428b883b1246 0x189454f8b929857) (w 0x14f429f83df157e 0x18cc4fd88c687bf 0xf2410d859a953f 0x5ac1398374957f))))) (q (q (q (q (w 0x7f45b58c2f0012 0x41c675819684e7 0x7dc1ab8137026a 0x189c2a0842d04e6) (w 0xe344b68665095e 0x27ec26583890b22 0x28444148b23099e 0x30ac0af852d07be)) (q (w 0x10e6200843884e7 0x30ac1ef8dbf04e5 0x12bc6de42738a5a 0xe141c181fd134a) (w 0x14b41ef882904e6 0x2a7a139cc2b02be 0x1c9421c4627989e 0x7f4130805d00da))) (q (q (w 0x28541d28d5b0c4e 0xb9c2168c5d177e 0x10041ef88291076 0x15044148389159e) (w 0xf7c5088273126e 0x369c296815f1856 0x30ac41f4273907e 0x145c33e8a3285cf)) (q (w 0xf7e41b882b106a 0xb3419c8ad917d1 0x1bcc31786610cbe 0x20644f587ab0c6a) (w 0x21442d483890802 0x236c21b442d8af6 0x36bc27f80830e82 0x21141f7889b0802)))) (q (q (q (w 0x10b41c58811071a 0xb9c0af83df1726 0x145c296888104e6 0x2cea0afc8810b52) (w 0x36e428b883b0b52 0x20fc440827302be 0x9ce2b78b2e82bf 0x9a6215842104d1)) (q (w 0x2c62173cdb50a59 0x10ba1efc579194a 0x205c470890b08be 0x100443a838d1086) (w 0x57c17383df19ba 0x2844408852d1726 0x36f2173ccdd0712 0xb9c07e8db91a0a))) (q (q (w 0xe141ba42e782be 0x104c2ff828702de 0x132c3128a65147e 0x14fc1f083db0cbe) (w 0x337429e8b9311f6 0x1e1a143c52d02be 0xb9c5c982870c52 0x3372143c52d02be)) (q (w 0xa1e14382e78712 0xe341248c5d1359 0x2044210842b0bc2 0x824412426984d2) (w 0x9a466e43df90de 0x36e407e8d050a82 0x3f6173815f050e 0x1eaa0afc0730f75)))))) (q (q (q (q (q (w 0x2a3c3ea42698802 0xb9e20089b6850f 0x3f45038d051891 0x321437f87788843) (w 0x10b6435880c8857 0x6c20d6c4010359 0x100426041b18802 0x14b620085688983)) (q (w 0x6ba2b2c4010ac9 0x10040d941af8802 0x140e20085028367 0x13fa280c4010a01) (w 0x10042b344ff8802 0x158e20085628acf 0x131a262c4010989 0x100426144c78802))) (q (q (w 0x141620085048987 0x10d221bc401086d 0x100421d44358802 0x15a620088988877) (w 0x2702313c401117d 0x100452446ff8802 0x1d0620089b28e4b 0x22f23c3c40113a1)) (q (w 0x10044fc47ab8802 0x214620088a69033 0x1ea233cc4010cf1 0x100444947a98802) (w 0x1eb620087ac90d7 0x27d2437c401156d 0x10044ef48758802 0x224e2008a629103)))) (q (q (q (w 0x2baa3a8c4010ea1 0x100445148998802 0x228e2008a589137 0x22aa3c0c4010f01) (w 0x100458b48a78802 0x22b620088ac9157 0x27aa45ec40111b9 0x10043cf48bf8802)) (q (w 0x1c0620087008f3f 0x32ca46ec4011969 0x100464c496d8802 0x16de20085b69367) (w 0x215a2e5c4010b95 0x10043bf48578802 0x26de2008a528eff 0x194a4e0c4011a31))) (q (q (w 0x100469446538802 0x277e2008a6093a3 0x2e7a4f5c40117c1 0x100448549f58802) (w 0x27e62008c529217 0x3532508c4011a69 0x10043d04a338802 0x4b6200812c8f43)) (q (w 0x341a524c4011a81 0x10044694a538802 0x29662008d9091a7 0x35fa530c4011b1d) (w 0x10042e44a638802 0x1976200865c8b93 0x32254fc4011809 0x100443440c98802))))) (q (q (q (q (w 0x576200815c90d3 0x241a3d2c4010f49 0x100444b49078802 0x2ade2008d38912f) (w 0x28aa3a7c4010e9d 0x10041984a2b8802 0x100639b84c48663 0x1f463e887ff0fed)) (q (w 0x7f23ffc1ad0ff5 0x1f523c9c7930c8e 0x3fc078881706a2 0x6c444f87b4959f) (w 0x11b426387390d7a 0x7040f88139096a 0x1e403f879a8273 0x6c444381ad1476))) (q (q (w 0x131c39c86bd0df2 0xbdc18784b508da 0x205c09c81eb06ae 0x1fec0e083ad0672) (w 0x6c4443815e8273 0x138c00983e882bf 0x16345fd843508ea 0x1d8446d84c7098a)) (q (w 0x57c35b86b91206 0x4e41a883890faa 0x269424e87fb159e 0x191432f859d0cc2) (w 0x4e62b681c1075a 0x205c079869b0eb9 0x4e40f287d50722 0x118c33083390b3a)))) (q (q (q (w 0x27b442183ad0cbe 0x32b4322883d1076 0x23ec2b6839f08a2 0x2c7428841399092) (w 0x198409c883f090e 0x4e642488fb0c8a 0x205a0afc1c90f79 0xb3419387670f62)) (q (w 0x18c42c48339159e 0x1914254856f0cc2 0x1b7c31844b5926e 0x138e32284a90cc2) (w 0x1f9c41483811a45 0x1d84516469b908a 0xf9c21a8723126e 0x1c0818c0c8dbf))) (q (q (w 0xdbc3fd84e311aa 0x178431884b5064e 0x19844d284b10952 0x191432f859d1086) (w 0x16741d686df16aa 0x20f432f89f11086 0x32b441d864513da 0x118c228856b11f6)) (q (w 0x40e09c884908ba 0x261209cc905098d 0x183c51f44b588ba 0x221c65c44e388ae) (w 0x1cc0d8456b835a 0x1b7e53584388c1f 0x1c523d8c0610331 0xd5a274c4e909de))))))) (q (q (q (q (q (q (w 0x2e3c27444ef8622 0x241608a89328f6b 0x2cca516c11b1709 0x16ee33286610b76) (w 0x3182535c0830871 0x2b6633083370712 0x1192575c51b0acd 0x249c21c4b17883e)) (q (w 0x2c760a481ae9633 0x47a591c0eb0d29 0x142208fc0050012 0xa7a284c4a1018a) (w 0x123c4ea4b338452 0x16cc1a682469677 0x1c7c2b34247842a 0x1c7e2fc8c3a869b))) (q (q (w 0x158c5aacda30e99 0x19e25cfc68309ba 0x2fa60d98be18d7a 0x662602c9110f51) (w 0x21d2606c06102ce 0x13c42b24c2b84a6 0x1adc3798cc0985f 0x313e3428a489893)) (q (w 0x144a442c2b31109 0x2db441f417d82fa 0x31860e487d498a7 0xb9a4a0c9410885) (w 0x4e40d94c8588e6 0x329603984369933 0x1412656c4730a09 0x350c3ae473f8e7e)))) (q (q (q (w 0x317422885a89967 0x1f540f287fa996b 0x32e662e80f301fe 0x6ba665c2a31021) (w 0x28fa66ec7290d7a 0x2614257857d13e2 0x248c0818617160e 0x23ec22e8457196a)) (q (w 0x2ada675cc5d0b52 0x1fec65c8a6b124e 0xe2c1c688171022 0x32d441d883d0712) (w 0x3174675856d0382 0x51c0da87fe924f 0x11b4239883f0a22 0x248c2d48103098e))) (q (q (w 0x1af462e856d0382 0x1ffe39189030e52 0x6bc41f85bb14f9 0x1fec6a188c3159e) (w 0x205c1c783911022 0x1ca435e87ff1972 0x118c65a883d1246 0x15b40e085a908ae)) (q (w 0x10e4493882918ba 0x16ee6758cb51076 0xcac3078c49102d 0x166419c8acf03fe) (w 0x20f449185af1a92 0xe94675856d0382 0x118c3de80730b76 0x32d441d8c5d0b52))))) (q (q (q (q (w 0x1cc2dd83ad1086 0x1ef465a883b107a 0xcae62e85a908c6 0x35242cc864b1629) (w 0xeb442185af144a 0x20ec41e8923074a 0x31742d488fb196a 0x1ffc65985ba8fff)) (q (w 0xcac3fd81e50722 0x15b42d48463196a 0x205a195cc5d19d6 0xe44414862305ae) (w 0x10543fd817d08da 0x20fc03983e7130a 0x1e246108439086a 0x16243b2875f0e4e))) (q (q (w 0x16bc42183ad0ae2 0x20f449181030b3a 0x117422b8cb51076 0x31742d484630f7a) (w 0x10520bec32b108a 0x32d44918985144e 0x16a447d845d08ae 0x10560be832b18ba)) (q (w 0xe443328acf0ff5 0x145c2b68cb9102e 0x248448184ff098e 0xfbc61087210e46) (w 0x40c20a883f08e6 0x20f462e89230b52 0xcac4228cb51076 0x2884421441582fa)))) (q (q (q (w 0x15fc0be8415075a 0x40c30b845d0656 0x20f462e89230b52 0x32ca0beccb51076) (w 0x16a462e845108c6 0xec45eb82588657 0x10c13d80c305fa 0x188c2c4858b138a)) (q (w 0x141464585cd0c3a 0x24843b887890ec2 0xfbc2b887210e46 0x1cc19587fa882b) (w 0x1ef41f78415086e 0x11b4421883b08c6 0x197c2ce8481107e 0x185c5848a070956))) (q (q (w 0x16a447d84510206 0xcae491817d18ba 0x27c41958a3f1089 0x15f450384810956) (w 0x5f408186171612 0x23ec22884571246 0x183a195cc5d0b52 0x1fea20ac0731632)) (q (w 0x3a41d28415036e 0xcac57984cf0996 0x5f408186170382 0x20ec23187bd1246) (w 0xcae62e85a908a2 0xcac2b68b071a09 0x5f4584845111f6 0x248c62e81030c2e)))))) (q (q (q (q (q (w 0xa140fe41038b52 0x5f6330830d134a 0x20a2186c3551a95 0x11b4286432b8712) (w 0x1f540798816882b 0xa0413d83688b53 0x16ee16b88288503 0x29a304c5850c11)) (q (w 0x7842b640a78726 0x1d96632865e8ebf 0x10da3ffc03d0d0d 0x1ef2491c845139a) (w 0x337421b492788c6 0x18b63168848938b 0x21024e6c147035d 0x16f45b44a279a36))) (q (q (w 0x2b3e48086b894fb 0x6ba58ac14b0fcd 0x242c40a4b1980e2 0x15a25b4cccf1066) (w 0x11cc2634c5d8206 0x32ce0368c5c9917 0x32d608188a11081 0x20ba65cc1031b45)) (q (w 0x22822b5ca610ad6 0x146b34a618206 0x337626f889a999f 0x33ae2ed841f147d) (w 0x341630f878b04d1 0x1dea683c5170acd 0x288268cc60d1b46 0x149469f4a21986a)))) (q (q (q (w 0x34a60818874986b 0x248469ac1030f51 0x34fe081886a9a73 0xb5c3d5c1030f55) (w 0x353639b84c69a83 0x22aa602cc050ce1 0x1cdc69f4d5b8206 0x6cc25f843a9acf)) (q (w 0x2f7c3d44d7f8e4e 0x363e04181b297bf 0x14140d98433098d 0x365e46d87ac9b23) (w 0x33524c8c9910f59 0xfbc21b445d88ba 0x369e34e8d3e9b3b 0x164432f4da9835a))) (q (q (w 0x7e40fd82c89b57 0x197c27786648593 0x36be3b987ac89df 0x30162f3867d1809) (w 0x267a6dac1031215 0x186c2824db7828e 0x36ee0f5845c9b73 0x6ba4c8c3ef1321)) (q (w 0x40c33c4dbf97c2 0x370e1f384369b83 0x210a6e2c9850ad9 0x2f641b44dc7941e) (w 0x1c525ecc3811716 0x22826e4c4d709b6 0x226a33fc67f0a5e 0x10044354dcb8206))))) (q (q (q (q (w 0x40c1344401875a 0x373e31b88be9b9b 0x30fe2868c3f0a21 0x20026d7cdaf0ba5) (w 0x154e2a984c510a6 0x21026e8c0ff102d 0x281433c4dd39ae6 0x37560818dae940b)) (q (w 0x21d242bc10310ad 0x23b43d1487585ae 0x375e33e886a91db 0x11fa4f5c10313d5) (w 0x376626284c7093e 0x178a461cbe11185 0x34925f0c40d04d6 0x33448a4d258812))) (q (q (w 0x376e0778896922b 0x119261bc1e9186d 0x102443f49c39386 0x377e0b581969bbb) (w 0x189a6f0c0830875 0x4e45a24de380e2 0x15c46824de581fe 0x1e363c684c29a0b)) (q (w 0x15726f3c1030801 0x24c4431455d8206 0x26d463884c29263 0x37224dac2691206) (w 0xeb46454c718d2a 0x314e629883c9917 0x12626f4ca7b1081 0x17826f5c6610956)))) (q (q (q (w 0x31344014ded880e 0x300c0b787b09bdf 0x2c5a6f8c1c11412 0x37bc4504b1787c2) (w 0x1b42b487fa9be7 0x1e5c206857e9beb 0x22044014df79792 0x1403180369bf3)) (q (w 0x204c3d98de280c7 0x27d26fdc1a30f86 0x23240d749f58a3a 0x27b462248c982b6) (w 0x37fe1f389c69bfb 0x1812700c3510cc9 0x3cc262460587aa 0x3402702c4df1c07))) (q (q (w 0x107c2214d01800a 0x204c31388029c0f 0x23b43c3462790ce 0x23b622987bc9027) (w 0x20f44248d27107d 0x2122704c8451086 0x40c42288431a0a 0x223e26e888e9a0b)) (q (w 0x1592705c21b158d 0x7143de4e0d89ba 0x374a0e2c7e70ff6 0x70c2e44e0f8252) (w 0x91e16382468387 0x159a2e4c1df1819 0x1a0c0644c0d8d0a 0x1bee49586fa8193)))))))))) (q (q (q (q (q (q (w 0x23a2466c92b1199 0x7dc03148e98a4a 0xcc6081833080c7 0x2962495c1cb1491) (w 0x1a043d24a498cfa 0x154e25b85528d03 0x2ca23d2c39f1385 0x40c6fa49c38206)) (q (w 0x32632880c894b3 0x226a33dc67b1b9d 0x114427146858d0a 0x72e0e58c4e89c7) (w 0x28423d2c3a10f49 0x40c4d64a118206 0xbae08182ea935b 0x1b1a594c09b14b1))) (q (q (w 0x2b8c21b46c782b6 0x373e43f8a0c989f 0x2ed26fac6250995 0xf9c21a4bb586fe) (w 0x1b2437482b89c23 0x384e2f387508573 0x1042480c9010f59 0x1545904411883e)) (q (w 0xca43184e1580a2 0x22de32288b68653 0x200c4928c2f1019 0x30be2ff8a3e924b) (w 0x6822fbc5f719d5 0x12e0c481850096 0x14120c2c28f0335 0x376c41841a18fae)))) (q (q (q (w 0x200c42d881f0fb6 0x12441778632851f 0xc8c17c879a8faf 0x1474524479b864a) (w 0x7040ce8a088fb7 0x37ce6f988029c2f 0x20ec3de85551051 0x15563fd8103107e)) (q (w 0x2d5270cc24911a5 0x41c06c4b558206 0x12e025819a81b3 0x145270dc3ad0981) (w 0x25a25f7c51317de 0x25a620486a111e2 0x21e40d88a4d0bc1 0x1ef46018b9500a6))) (q (q (w 0x1a8445a800b0ff6 0x110c0368dad1236 0x124424188470206 0x20ec26980e90996) (w 0x176c61885e290f3 0x13cc1a08342949b 0x102c588434189d6 0x13ae08188748687)) (q (w 0x2102279c3911805 0x103c56041d383a6 0x15e450a8a4c9583 0x191e3238c549623) (w 0x103c26789570a21 0x255e653848d13f6 0x78e01781e30279 0x315621a841b1131))))) (q (q (q (q (w 0x7f270ec6471499 0x130215dc2bb057e 0x107438742bf874a 0x1c3e06d8dde8983) (w 0x34d25b6cd6716d9 0xb5c2154ddf9222 0x1d415989f88857 0x27e60818b7280eb)) (q (w 0x32124dcc1031371 0x40c3d64b738206 0x1eb446d843a9c3f 0x50c187813c9c43) (w 0x388e0748be8861f 0x20bc0a58cb70fc9 0x1a746bf4cab9956 0x35fe12987a0996f))) (q (q (w 0x1f5240ecd531039 0x314269dc83b1a76 0x2be26a9c3a516fe 0x1dcc2e64e2591c2) (w 0x20fc42283ef0f5a 0x16e44454e278206 0x25ea2dcc3a518a2 0x3f2714c847085e)) (q (w 0x185c5844e2b9306 0x94403d86e09613 0x331607c8cc49c5b 0x38be11982290b15) (w 0x1982718c4271875 0x191424386311636 0x102422689551642 0xf6445c860c9637)))) (q (q (q (w 0x15e46a343d987ae 0xef45d48ac69173 0x330c4ce4ba98af2 0x2ad42fb4cc38906) (w 0x35e06b86608bef 0x7463ea81d11081 0x351e41a85711065 0x226a613cc271045)) (q (w 0x94c45d4e3389ba 0x38de081852c9c6b 0x2d542af8e0f09e2 0x2a71cc84b0faa) (w 0x40c6cb4e3b948e 0x38f61d684391b2f 0x246c249817712e5 0x25144a341779076))) (q (q (w 0x40c6088e209c7f 0xe8c2dc8e209c83 0x5e44cf8ad7168e 0xf9c71f8e410af2) (w 0x23fc249898f0a2a 0x23c04480930016 0x24e218806d0206 0x24c7208beb014d)) (q (w 0xf9c0bb843100da 0x9241c485468127 0x1b408185e3165e 0x166c421809f1022) (w 0x124c00580210046 0x15e44b080930a2a 0x21ac39384388127 0x1b40dd80931822)))))) (q (q (q (q (q (w 0x38fa049c1770206 0x123426a88ff1852 0x38f441e40938126 0x1b448d8dad013f) (w 0x8c6078843000e 0x1b7412e40a78042 0x5645c8815b02ef 0x1b844858be904ee)) (q (w 0x205c0ad832a8377 0x19e435e81bb0366 0x114421741bb8206 0x163c62880910657) (w 0x151e421806d0546 0xcdc64a83511095 0xd9c16682fd05f2 0x7146dd837b108e))) (q (q (w 0x8400f81030122 0x2b461a81da85fb 0x151c5eb82fd0152 0x1a54360875b0aee) (w 0x185c128824b0d1a 0x1a7c3728da30f2a 0x3dc13487610cf2 0x230c0ad80f10faa)) (q (w 0x3fc40b83891052 0x1b42e3800d0376 0x204441e80a70ff6 0x840118c0f1086) (w 0x3652054c8410206 0xa841b5820304fa 0x20ea0edc369054a 0x157c601809117f6)))) (q (q (q (w 0x56c46181db0152 0x3dc40b83891052 0x1a7c39381bb01fe 0x204433c886b0dca) (w 0x40c2e3861700da 0x20fc05387fb001a 0x8c6078843107a 0x240441d40a98042)) (q (w 0x20f405480a30377 0x303c421810300da 0x7c26980210046 0x30b428940a38046) (w 0x40c4b488410812 0x76e6d381ae8153 0x1fec03680a9028e 0x1352101c0a3014e))) (q (q (w 0x1b471e4269891a 0x9a441d8843107a 0x840118c0f0146 0xf9c72042038406) (w 0x19e435e8b1c85fb 0x14dc073889486d7 0x20ea26ac1c10a66 0x210c41e89691c7a)) (q (w 0x27c4214547981e 0x151c60180911076 0x8c60780a304d2 0x80c053806d0042) (w 0x8e0288ab08043 0x25cc41d806d1c81 0x84011851507ce 0x40c03681ba813f))))) (q (q (q (q (w 0x23460180a88147 0x2c61985370146 0x84011809f0926 0x8e2c084b70126) (w 0x24c04681c50151 0x2b3c58e409f8046 0x13540198984814f 0x1f5405381c51412)) (q (w 0x52464c80e901e2 0x2612053c7e70ff6 0x71450480a988be 0x20a41c488171bca) (w 0x27c41d8c51014e 0x15428a851308da 0x24c3fd806d0012 0x27e0118581096e))) (q (q (w 0x25cc28a82fd1075 0x1b404f800b0926 0x27e2c084b70042 0x2822053c10306d5) (w 0x20a4051836b12d2 0x27c028800b02fe 0x40c03680230fce 0x8e04987fb0042)) (q (w 0xb3407f81ff1409 0x25cc319881702f2 0x2c24988b915ae 0x8c421857912c2) (w 0x1fec0108103096e 0x14dc44a40238126 0x1545668569144e 0x251c4c1851101d2)))) (q (q (w 0x24c3fd810300da 0x24e011883d091a 0x14400580cd128d 0x8c41e80210126) (w 0x289c67c88948047 0x2942b480938382 0x1fec081806d0716 0x840058113159a)) (w 0x9f81d2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(7,1188999232510689289),(16,133606434529415),(17,133606435152015),(21,8523328107792261324935),(22,123159598186640),(26,92368641532038),(27,435805674616520401644369838214),(37,4462669911486872350414054800654482),(38,6494024117452704669832),(49,53199119357152700186869899),(58,34155954825249060334985233),(67,23575750664013640577925126),(73,86871620329505),(79,73450914479680100209123466),(83,265729972281516046),(84,123709890977937),(85,963870386419859607),(100,1035928528602734689),(107,9187577560622266007734),(108,64987511238522682488291475),(110,64383048328715367900954771),(115,64078972100324597892792456),(126,1094496220117393614),(129,129),(143,963857191877664907),(144,13577312604388663763017),(145,963870386017198219),(146,193520556761173),(150,130869503709918554684006414),(156,1292580927314640918),(157,8080597252170094690443),(160,69521130735134064464044180),(174,74962256289190918019350625),(175,79167052046361),(177,27202970889757340920266758),(186,842258351462817825),(187,14905446625006609326090),(188,8523413693231168536710),(190,136905573769387),(194,66497783078335928956305556),(195,15101231182),(202,121508719665298),(208,576510785586020378),(214,1288047087694594070),(215,1288047087694594062),(216,1288047087694561294),(217,1288046537603203086),(225,10551929455767118389273),(226,86871888756769),(229,4169401059855831392281),(232,123155772538913),(233,123155772473377),(234,123155504037921),(237,17594266632206),(241,5866753748655930482823),(247,123709823328401),(250,222104838832168),(265,9187573052624927580329),(272,34759827421229969580310534),(277,12765561280205473407007),(282,75264524655623515695136942),(291,8892371075658583056529),(300,17531121683048928624328710),(313,8670879544034477555811),(320,1414190210337841178),(323,118211594149912),(326,129206173704365),(327,4543799549296868539339439805825056),(328,8855504637700055998634),(329,16108069005),(330,8892389092256384262289),(348,4132304886632550826000),(349,98967926202513),(351,1540340479873966162),(356,131953543487662),(357,1080963428250878096),(366,17531416866987303042629638),(371,576511335945879578),(373,73448995856122863337988127),(386,9187577560622870315190),(388,66497856869826268782346380),(390,136901614207129),(391,815239503753166984),(394,134706416558269),(404,9003105598140916899991),(405,1013423725275914287),(408,1117019163707097185),(416,4464512927989814886425),(417,986402131270672523),(418,599234011486632664189098901639),(422,1508776250423607328),(423,136905372393641),(428,136351858475181),(461,220457719136328),(469,133605092925590),(475,30830486416546749686562822),(492,316946805495310697931886174222),(494,1094502817254269082),(495,8855473083357954695207),(500,27506161805062804009533446),(506,12765628834200420605963),(508,716152614832693382),(509,67797402372312750923445173886997069834),(512,4722830402015615115286),(520,128657491869899),(522,120960977551443),(528,8486497689285240144072),(529,129207784546474),(533,4464630029826598035485),(534,614085966194347485514787340320),(535,131951059410991),(538,183623744045126),(539,183623744045070),(540,183623744012302),(541,1504245711217672206),(543,13288783958),(556,15101231249),(558,132506251952285),(602,132506252452059),(608,32946770778245046251094044),(609,1540279456911474710),(610,1540279456911376406),(611,1540278906820018198),(616,118207566995527),(625,8892389117548709028058),(628,1837521980254421017),(629,517946396431958042),(631,1121523862779265176),(633,123157584412705),(639,1558296054712647754),(640,1558296054712647706),(641,1558296054712582170),(642,1558295504352788506),(644,28110587807869520008265734),(655,12765583798204147130397),(660,1837521980522823709),(662,1585337444088872992),(673,8486322008206566809616),(674,932353984919879819),(677,63778184716348),(678,100949106403997718168330257),(679,6937411062853300212682059015684175),(680,38689205310367193228328982),(681,846816880043695580120248672326),(682,8043708259925788590112),(683,1094498418939256982),(684,8486430102296889712670),(685,26599578080272879938953242),(686,355810211233259542),(689,1585337444088905816),(690,12987084341976316444704),(691,1585337444088905760),(692,576478346570022926),(693,86446239720617418101612566),(705,1094498968694874259),(713,124807925784691),(724,100065759387671),(725,36271648864101102147436584),(731,62129588420650),(733,102262299353139),(735,1085494518957547689),(737,9187568551774012547272),(740,8117283551094550700171),(741,7708172342584394489531290641326106),(751,8670987641972487217325),(763,1085496717980844237),(765,71032730754029767500349595),(766,123709823377561),(770,13577380161132188737607),(772,111225344855151933680648231),(775,10551893412126692392977),(780,114852675747837181495312435),(784,14020034461607534485564),(787,326708294157513406181957256344753058005006),(788,9187573052623585460403),(789,1121528813870096557),(790,134155586912370),(799,86867525984283),(800,136905574187238),(803,1121529913650462901),(809,114860939916212598708379740),(813,8929210537655454359691),(814,576527279736946744),(827,17833685210871661313736710),(828,3539072),(829,66528171884636),(831,6509821981),(832,66528037625904),(834,62128917250080),(835,213856219643910),(836,8486466158039661658246),(837,216055242899462),(839,213308745809960),(840,34456525915544702910005266),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,1896072624640409638),(845,11585609222867453886511),(846,3514655),(847,3547451),(848,15101231311),(850,3350797),(852,1117026313418735794),(853,3514641),(854,3547409),(855,12618523254323059023903),(857,3383583),(861,4427475311459307946008),(862,3547423),(866,3318049),(867,427444833521999235499864098696168592367630),(868,218256548134952),(869,220455571390504),(870,3187043),(871,3186983),(872,990912328437547147),(873,3285347),(875,162179173138438),(876,3350823),(877,32038452888361113923944458),(879,1504320478343520270),(880,4722830383870988599310),(882,3547439),(883,1918682085339255078928),(885,168778524885032),(886,1666430276136091730),(888,616564261504849560192244039702),(889,3449143),(890,26296202859679909463449614),(891,1292563332980850710),(892,3547447),(893,1053963273782313099),(895,16926990841650492131688462),(896,576493741612089370),(897,544759813427198308464242081834),(899,1711434386572542012),(900,10551929453568162258970),(901,3318099),(902,195168951697480),(903,56826413324833400894414988),(904,222657614946376),(905,1090000867430719627),(906,224306009833544),(908,32039633624114613744893962),(909,1085491215857999887),(911,9187564045425672847533),(914,1585329197751664672),(915,3514703),(917,3187027),(918,53332421574688),(920,3383639),(921,2596433184796295188168745448374294),(923,3514711),(926,8855491117553982603323),(927,1292583126337929242),(928,66528171720760),(929,3514715),(930,1008893188419747873),(931,38689906390266571559239730),(933,4722762847470307696671),(935,4442347877523953975019148354519062),(936,486442090029645853),(937,1058466323049701515),(938,53332421115935),(939,32342160285471894479003679),(942,1302574),(943,123709823377565),(944,3449191),(945,109411956121219791879364655),(946,9187577553474702426318),(951,102261762416683),(952,3416427),(953,3481963),(954,2974049),(956,1414180314733232157),(958,508965587939459120),(959,7584178224),(960,7584178280),(961,3023201),(963,10551803340134145040406),(964,3416435),(965,3449203),(966,35063091916325800731099158),(968,36272091640008665385730100),(969,616567590146571189319584022696),(971,1040449725315760270),(972,36573880323514957748928556),(973,6287829244992428595538186706436102),(975,66528171753532),(976,576493741612023834),(977,1414162721943052317),(978,131955691208861),(979,3383659),(980,3408000),(981,30790016974870),(982,3473536),(983,38689869442725882091987023),(984,66496823744058005491163275),(985,1008893188151312417),(986,240187269025021027455676391430),(991,927828394320977935),(998,7859263322892843270280),(1000,963870386419859479),(1001,7896044216647773003834),(1003,1094498968694907027),(1005,522479686363390043),(1007,1117015863091470423),(1012,9187568551772401795216),(1015,8486340030308973068315),(1017,1657386792527921249),(1022,126039482249344109966221343),(1023,1751915099662180358),(1029,544988887333396512),(1031,6715398548333900587023),(1033,2176940998273362272278),(1036,4722911466257004249113),(1037,569514684466311517818929283094),(1038,8043618185727237677083),(1046,9150593984536695742522),(1052,981871590654828571),(1064,576527280542253112),(1065,8043744286519219970071),(1066,1062225701984066208323351543830),(1067,481918149437308975),(1068,9150666047630171045977),(1076,12766200861180406939674),(1077,3506304),(1079,100957481266341228218777670),(1082,4722884429266077171738),(1083,133605361377478),(1084,73451099037208226437840974),(1085,95667176218673),(1086,1504255607157899334),(1087,113813011112078),(1088,576478346570055702),(1089,128658296430691),(1090,11142342353119804121105),(1091,10551947470165694996502),(1092,8264979067335235330075),(1093,1094503917638443206),(1094,38689205292352794718846998),(1095,113643491678320666228826199),(1096,2892063),(1097,940939013525417476616874319901),(1098,86871888822305),(1099,4722776342873476685846),(1100,826975986097646090377973268550),(1101,70375254458400),(1102,1040445326933483655),(1103,86441553801710807428620317),(1104,70375254491168),(1105,4722780864068108902429),(1106,3099395317540793450536),(1107,4722884455657577693222),(1108,3481959),(1109,576524531696156754),(1110,544999334170386520),(1111,1058466873409683663),(1112,9150666051479267770566),(1113,8486484158686758821927),(1114,14228775057),(1115,9187573050424696651975),(1116,1094503917570711699),(1117,11142297321521979711530),(1118,2914918856409968099342),(1119,70376529690716),(1120,118210788794503),(1121,4722776342873476685838),(1122,11142315338119512449038),(1123,1094477525801844870),(1124,18943669410329915171187442776304508942),(1125,1711434386102509621),(1126,990912328639283339),(1127,14430052502),(1128,1499182),(1129,14508844018487257410519054),(1130,837771247731761298),(1131,88521223381088),(1132,3514721),(1133,3481935),(1134,66526963761184),(1135,436881602803654685),(1136,113260301246479),(1137,8117553798961654112390),(1138,120407060603014),(1139,2892123),(1140,3948013102774603825181),(1141,3416379),(1142,15101190160),(1143,123709286899916),(1144,123709890977999),(1145,1121530463741853896),(1146,3481903),(1147,1396217593001721878),(1148,1013428124396994705),(1149,16175079636),(1150,15101173920),(1151,120407194820742),(1153,3449175),(1154,118211795673235),(1155,26599578080260235488083990),(1156,202317723697256),(1158,9150593984536427307062),(1159,2892119),(1160,3416445),(1161,213310893555784),(1162,120960977133715),(1163,1013427028307992727),(1164,120410952876179),(1166,1400652473420890154),(1167,1094504467595583658),(1168,3416411),(1169,1504330933032574990),(1170,871584749322576784880501506073),(1171,16175079440),(1172,2914900833214291722257),(1173,4722803382067117940761),(1174,13208413754460270542886),(1175,8633787858466026315806),(1176,8634112177563386011744),(1177,118211795402899),(1178,3481969),(1179,133605831188693),(1180,123159933321309),(1181,129206173802669),(1182,16108069036),(1183,120410080493651),(1184,8634058125027579117706),(1185,1080992564033462302),(1186,118208171532426),(1187,133605361377430),(1188,1918659564040838266886),(1189,32340684347767820887670790),(1190,13872496542762679066649),(1191,111606940524626),(1192,11142315338119445266446),(1193,1666398390298755122),(1194,16174973135),(1195,1094503916833038551),(1196,13208332681418425950255),(1197,1013430327111737551),(1198,129207784136843),(1199,1058466322848465038),(1201,13577348635934461386769),(1202,986406529451647123),(1203,968389381894381715),(1205,1103514963975757970),(1206,66526963793952),(1207,34457559077345613054541842),(1208,13208990287230585815110),(1209,1058466323049865370),(1210,1711429987989159996),(1211,16712106089),(1212,136349642858551),(1213,202317723689008),(1214,986406525961584774),(1215,968390482010407062),(1216,129755929460842),(1218,123709890977992),(1219,1058469622188753101),(1220,126457663250566),(1221,10469482555),(1222,15570215027),(1223,120410617782426),(1224,4722852930459380867114),(1225,115462009700438),(1226,968389382498336903),(1227,14094090326),(1228,7933045821426375999626),(1229,14228750535),(1230,133605831123122),(1231,1094498968963555482),(1232,121510196502728),(1233,995413729310507158),(1234,16712106153),(1235,136905439903956),(1236,118207903088787),(1237,1302582),(1238,8486430115495793778730),(1239,118209782145162),(1240,27506272503542194532073478),(1241,3473521),(1242,542264285573855104046893105174),(1243,1032515441575166139564779077658),(1244,481935743771099215),(1245,53332421525578),(1246,15503794342),(1247,1099011915513651410),(1248,38687803191194301768220703),(1249,1116992773346967574),(1250,2914918847612801204238),(1251,1630365194696540234),(1252,38689205292383033905905686),(1253,133605495578802),(1254,1288114707726852110),(1255,8929282601847367581901),(1256,4722884455657577725994),(1257,64987548258139110620332170),(1258,1040449725517127830),(1259,1558298803491651610),(1260,900821639964467334),(1261,32039412254177976394006534),(1262,202317723664461),(1263,53332488683552),(1264,1085497818096238760),(1265,61057026490673648194666635),(1266,71637378225854510466957447),(1267,1085494518957400233),(1268,1842020078430904330),(1269,26391433527334),(1270,1121529914053157077),(1271,129206173646947),(1272,136905574195437),(1273,56221766037669437796352171),(1274,38689205305893832049819679),(1275,1058459725509836934),(1276,1657461018422198320),(1277,14430126215),(1278,508960090381549647),(1279,136905573720217),(1280,932356186828890247),(1281,968389382498762887),(1282,576490992228941846),(1283,1035946125889749192),(1284,123155906789409),(1285,26297235985448724523532298),(1286,15906537672),(1287,13208413754460270772294),(1288,927837191353401366),(1289,129207784259659),(1290,136904701657257),(1291,9187577560622870356153),(1292,1121523315976364201),(1293,1121529913046130869),(1294,65894353303314524758671559),(1295,73450914556265487358607560),(1296,1044962122311319758),(1297,1040455772629491847),(1298,136905574195431),(1299,123155906756641),(1300,129758144053323),(1301,12987016787981636984849),(1302,118211393020039),(1303,12617969311018801094687),(1304,8670983144970466771151),(1305,576514084724908064),(1306,71335294236807155785498762),(1307,891425031574052344718489616454),(1308,27506272503543844001349638),(1309,11437373169657520209951),(1310,9003002017000365203609),(1311,8707921672962785788108),(1312,12322888965331752706122),(1313,127008023134415),(1314,10551893412126692425745),(1315,118211795427475),(1316,63779258589276),(1317,7600896314764337471503),(1318,1058470170803470504),(1319,195164521971718),(1320,186368428949510),(1321,4722884429816101527578),(1322,127558852591655),(1323,127000640020519),(1324,86871015424022),(1325,111833755868118619773624370),(1326,120960976576539),(1327,1094498419207758029),(1328,6510313504),(1329,708167595791243854139286085654),(1330,1080993118353596618),(1331,8966198612941531087050),(1332,1080993118353457354),(1333,1504245710949048351),(1334,12618009843415447429145),(1335,27506272508047443628711954),(1336,1666466567536140370),(1337,297137346941367964621597106216),(1338,1058466322848006215),(1339,968358042658816138),(1340,1080977166776893528),(1341,1657386792460812385),(1342,136905372278937),(1343,120960977551387),(1344,8855495625552529318092),(1345,75264524642109967228846280),(1346,14429634643),(1347,16711614581),(1348,1558295504352436253),(1349,544757697290793403921059741836),(1350,179771359182854),(1351,118211594150041),(1352,13355951674954057736271),(1353,132503232192657),(1354,13873608934620694192169),(1355,14020070494803673833564),(1356,1089990971021230278),(1357,1089998118048161993),(1358,1085494518957662409),(1359,4178636939805184104210838994542614),(1360,8966203116541158547657),(1361,118210788843673),(1362,127008022667399),(1363,9150679564477508780242),(1364,1094504467595583690),(1365,118210789040281),(1366,517290349550164463064450039035320150122540),(1367,990912328638914717),(1369,222108463186019),(1370,1085496717980950733),(1371,10551893420373096783894),(1372,986406530055225478),(1373,14429634631),(1374,198465338834984),(1375,1040455773166362759),(1376,8966176086146227085451),(1377,1058466873409265803),(1378,1058470172011749515),(1379,127008761258150),(1380,73450951463264434129682638),(1381,127008022642823),(1382,118207768879242),(1384,8929215044004330766538),(1385,777500098112323837167787278395),(1386,1845914700889494800027447644577810),(1387,1094498968963309715),(1388,9187428909396083916950),(1389,8671005660219421368459),(1390,133055538454729),(1391,14429085719),(1392,1666466566462398514),(1393,120960977158219),(1394,121510733349021),(1395,127008022716551),(1396,118210788843655),(1397,12987084341976249245728),(1398,8560329705972183711912),(1399,127008023060630),(1400,16712106041),(1401,1121529364297343187),(1402,9187573055923731357870),(1403,1058466323184050376),(1404,1531950),(1405,1085496717980852429),(1406,1121528814004502732),(1407,1121523315976560841),(1408,127008022913159),(1409,1504255607157899278),(1410,136905439903965),(1411,1121529364297343197),(1412,136905372541043),(1413,4543799557154074705592787447980093),(1414,1094495670428213395),(1415,1121528813870399662),(1416,9187573052624927801524),(1417,16712089801),(1418,85768014127131),(1419,1080992018707628235),(1420,10551749296938616569873),(1421,9187573055923731259599),(1422,10551803340134145040398),(1423,130306826453197),(1424,120410080870554),(1425,15089576277628300640262),(1426,118210990121095),(1427,53199119357155448965939336),(1428,932323747275472918),(1429,73148867582310617599099087),(1430,9150666051479267893455),(1431,8670987639222433071242),(1432,1058459725174284427),(1433,11142090152090762821673),(1434,932325396946477190),(1435,113809252556943),(1436,1103511116020621519),(1437,8523382168583599734931),(1438,986399382491603098),(1439,1666395090622799925),(1440,1089990971021189321),(1441,13208413748962376736809),(1442,10551929453568162258958),(1444,127006881923177),(1445,8966171583096624423118),(1446,1121529913046376658),(1447,1121529913046393045),(1448,9187573055373639852232),(1449,133605092409491),(1450,353),(1451,86441553801713007995387935),(1452,851282596369686674),(1453,113812741644303),(1454,7637672709877644050571),(1455,13355924648406880313355),(1456,1040455772629557383),(1457,1044962121035997319),(1458,1040449725315235974),(1459,1044962120431968425),(1460,6125867125761287662362824324538382),(1461,136904701190297),(1462,517963990832963606),(1463,5903674262249538740366),(1464,12987016787981905813536),(1465,517964540790104090),(1466,986402131471908998),(1467,133605092483219),(1468,118211594543305),(1469,8966135551550222188726),(1470,162181455118376),(1471,74962367014719950362837190),(1472,116008611299462),(1473,116009685147786),(1474,118211392749703),(1475,1094503917571096746),(1476,70730204160225928333607050),(1477,14020102016151365050397),(1478,74961665795205130460020768),(1479,1842004685268148230),(1480,1824007878944710662),(1481,123709890822301),(1482,932356186829086859),(1483,120960977551507),(1484,1044962122311000233),(1485,8117414157133615882380),(1486,544755278406032920444406988938),(1487,66526963794007),(1488,10551974491763392094230),(1489,127008761233447),(1490,113811198722191),(1491,136904768422005),(1492,8966176092743297212554),(1493,83022926962826),(1494,1008919579853389968),(1495,98416425255046),(1496,1094498968695120058),(1497,8966135548799832473746),(1498,14020102020550418194477),(1499,1094498968963571890),(1500,1094498968963571893),(1501,6125438744705404038538038238920710),(1502,73450582456316567458594962),(1503,8523413684433464967302),(1504,6789122481387425939603),(1505,1085490669390921744),(1506,7932820613957418115208),(1507,8855495622802609111210),(1508,1040455773166624934),(1509,1612398074918617126),(1510,120410080862362),(1511,986402131404865678),(1512,8966158071747718054092),(1513,69823804979453883109982342),(1514,1666447868322136114),(1516,7708093146764150943389168609501210),(1517,129204025663563),(1518,72543814313632103021019278),(1519,576524531696025650),(1520,1058470171138973835),(1521,11437499272096421175334),(1522,8560325134194445836313),(1523,127008023109782),(1524,576477796478664718),(1526,968389382095683719),(1527,8929210537655118545042),(1528,8486511180284925698087),(1529,1121528813870399654),(1530,1414162722278776874),(1531,123708950970525),(1532,30829600828698431366184966),(1533,1504258906229694478),(1534,12987052816778052313120),(1535,119853277708320),(1536,837756402579759239),(1537,123155906691105),(1538,63779258589244),(1539,8855274911783164182555),(1540,8264843959344266731547),(1541,1085496717980573866),(1542,1585329197751697440),(1543,1094503917571063974),(1545,1094503917638443174),(1546,127008760971335),(1547,995415378779332754),(1548,10469777501),(1549,8265123232005697019962),(1550,224308023312483),(1551,15052930516600733884422),(1552,1504261105521385542),(1553,119857237205085),(1554,1013429777154179228),(1555,8634112154473641828406),(1557,4722848400468722704410),(1559,72544220164525770350887084),(1560,130304208887976),(1561,1058466873409249419),(1562,1094445084302598173),(1563,7416298266895443984529),(1564,16175079625),(1565,1121528814205984944),(1566,1049465722005807314),(1567,66499000698567076326113426),(1568,1896078671618916402),(1569,12765628834750780792858),(1570,16174973073),(1571,990912328639144093),(1572,10588822942266880737311),(1573,13355929156955920621615),(1574,981871586695684126),(1575,12323415953562860642318),(1576,126458200178759),(1577,12618554848791562485782),(1578,826975986208353579166975197254),(1579,8892398125847945208020),(1580,1121524415823773900),(1581,118210789040295),(1582,17594266599438),(1583,136355549880488),(1584,83565098557457),(1585,131955691208848),(1586,1049465171444646094),(1587,123709756276893),(1588,129206375235754),(1589,15772262570),(1590,6789217058629136621704),(1591,7600878300365559554063),(1592,29319735037954828017942534),(1593,13208386729564038815782),(1594,1058466322848104590),(1595,108202698242195238399959087),(1596,119860593516682),(1597,8966153565948933161160),(1598,1630365194696540202),(1599,9150666051479267508390),(1600,2103172047373022330904),(1601,8707921672960638042284),(1602,4722884447410435317786),(1603,1080993118353195178),(1604,8671005660219421343883),(1605,103367400792108542871592982),(1606,128103306305670),(1607,995415928602190022),(1608,134706416476340),(1609,1116992770998689846),(1611,1099011914909573335),(1613,990912328102273181),(1614,103367622207080622914215958),(1615,16711753912),(1616,1080993118353236138),(1617,8855148803289835233310),(1618,1504245711217352721),(1619,1094495670428688586),(1620,11437499272096421175318),(1621,8043618172539943247899),(1622,12765664862997775466522),(1623,8633913996085943459883),(1624,14430126103),(1625,78617229123606),(1626,15033139232),(1627,1062178850905948235338357096462),(1628,413),(1629,7896044219949998620695),(1630,133605361377481),(1631,100949106358957323512569887),(1632,11437373169657520111647),(1633,8966135551550423122054),(1634,11437373171306787553299),(1635,1819518574713471015),(1636,9187311814154826997899),(1637,1360182748199043086),(1638,75264524642109967161540760),(1639,70730204160229230425260167),(1640,1080965627274182828),(1641,13355951674954057474095),(1642,123708481208477),(1643,1080993118353178669),(1644,224306882388040),(1645,1058470171944239243),(1646,576514084456103961),(1647,222109000056931),(1648,10847144907794660253719),(1649,15089702393262884872232),(1650,1842038771873669164),(1651,15089981649979047354423),(1652,13208337187768711438383),(1653,1062978719844090062),(1654,1914089222441812010),(1655,1585329197751689248),(1656,1058466873409659027),(1657,8523413693231168536719),(1658,1751932692720738310),(1659,1085496717511073962),(1660,123705796829329),(1661,8966135553199758000274),(1662,1121529914053157089),(1663,1751930493697449994),(1664,1035945575932190859),(1665,3579078210303484485654),(1666,1089999768120098866),(1667,1585388573460013088),(1668,14314948153214964662301),(1669,13872496542763753201720),(1670,136905372786805),(1671,891425031574052344718489354278),(1672,1121523314298642585),(1673,11437526291494759424041),(1674,6288294709540321106910483858055195),(1675,17833574498879822037737478),(1676,70376328331312),(1677,86871619936289),(1678,1121528813869989997),(1679,3911169165217732329512),(1680,1823983689688825871),(1681,11585037196439035723823),(1682,1058470171944542347),(1683,111829881547431942942285874),(1684,32438948806682),(1685,1010267275345448851108805279782),(1686,86441553765684210439553055),(1687,6752323570481717518472),(1688,905311496300576916),(1689,108202661326189092844003375),(1690,416),(1691,123705595469969),(1692,347),(1693,86445796845599329597259807),(1694,136901345615989),(1695,428),(1696,517946396499173398),(1697,113259361722383),(1698,981863890114289680),(1699,8634112156672665083962),(1700,136905372786872),(1701,1121498023584923801),(1702,1932092074401251350),(1703,134702188298408),(1704,981886983952621703),(1705,614091710584585824026916094023),(1706,66498483964537087903039633),(1707,66196547657538609962229900),(1708,55617266144289887205113992),(1709,63779392733266),(1710,136905506594969),(1711,8154420235271450837128),(1712,7859141725703172726934),(1713,111829881506892948957519927),(1714,1824007880823758854),(1715,343),(1716,2434154103344120398951144307089448),(1717,1121528813870047385),(1718,98967926169768),(1719,108203104088588605979025455),(1720,945838393240854617),(1721,83569393541151),(1722,1058470171944280203),(1723,1094503917571096749),(1724,465519862336850895076083253388),(1725,71032730817082911062605962),(1726,8117414155483744403483),(1727,4722848401019082498074),(1728,8117553796212875042955),(1729,8117553796213210931354),(1730,11142761248908380553254),(1731,56825306493165181198278796),(1732,1058470170803527819),(1733,14905478146905801613352),(1734,1035937327380496551),(1735,10551893420373029634070),(1736,57496048109911269118111202800784588822),(1737,73450877631245545411035336),(1739,335),(1740,32039633624114613744893967),(1741,120410617757789),(1742,1504261105521385486),(1743,16174931984),(1744,129207784546506),(1745,3383424),(1746,136351656902713),(1747,287),(1748,17594266632214),(1749,1121530463137849543),(1750,14429577351),(1751,576519582752784426),(1752,12765561280206010277919),(1753,27808651527885493341773846),(1754,463901001410535438),(1755,1094498968963555355),(1756,104576326593708772664172570),(1757,132506251927705),(1758,123160135155924),(1759,576478346570055694),(1760,432),(1761,183632065585166),(1762,123709756604576),(1763,13208904651218371756102),(1764,1837521980254511180),(1765,6510280736),(1766,420),(1767,1067469673812541582),(1768,100061396852759),(1769,123155503128607),(1770,58830449360938),(1771,3506289),(1772,846853145309220564801958363154),(1773,38688983800832165461352473),(1774,1058466322848489614),(1775,381),(1776,12322780866295170981919),(1777,14508844000472858901004305),(1778,26297162157928485549760526),(1779,463919145969901590),(1780,1657447815758831720),(1781,9187568539678109270162),(1782,1062978718434410635),(1783,1008926173902381086),(1784,67707963308071667656384545),(1785,8265123216610654683166),(1786,1103515514604019910),(1787,73148535450834849361936523),(1788,67705675646060057011109910),(1789,37221913397625977273618626792856477718),(1790,1121529914053157009),(1791,1630414673122517090),(1792,136904768413849),(1793,12617969311017995788313),(1794,12618009843414642122777),(1795,113813212414094),(1796,111834567592453645356679218),(1797,1040455772226838663),(1798,106390195037559124419862560),(1799,123147517157401),(1800,183632065585222),(1801,4169446099148760940573),(1802,120409946185867),(1803,67707963312575267686416417),(1804,51683349887643250088689678),(1805,12618036865563303231567),(1806,9187573052624592257192),(1807,424),(1809,680113914557710350),(1810,113262248312847),(1811,1053962166820683855),(1812,1657456613932228655),(1813,8966113033551817031834),(1814,38689426612764127604891659),(1815,1612345298024603689),(1816,1121528813870227632),(1817,576527279267176480),(1818,91277847448039477437923375),(1819,193520556769312),(1820,136349643186207),(1821,968391028141801606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c414815b17d1 0x1b407481130ff6 0x2c011883f0206 0x369c0d9409f8042) (w 0x124404f84ce8147 0x388a04fc0210016 0x20a40ad817f8206 0x6ec4c484d28377)) (q (w 0x27404c87fb0716 0x8c41f802100da 0x110443c4099813e 0x22820ddc43108a2) (w 0x6ec4208c030a3a 0x8408180a500aa 0x26604c8023107e 0x26604c808d013d))) (q (q (w 0x339432e84bd0645 0x22a42c585770eb6 0x27e33c86f90f5a 0x35ba0ddc4530655) (w 0x167468c42038b3e 0x9a6423842f0206 0xbf63de8dbb18c1 0x10dc42283e714cd)) (q (w 0x1cc3d688db1b3a 0xcae3de81870206 0x1cc07e8c510871 0x1eb446d81870862) (w 0xbf408187bd0656 0x14dc41f853d0a7e 0x2e52195c1c51806 0x2d941e1836b881a)))) (q (q (q (w 0x51c63a883e8883 0x6b444384d580da 0x2e7a29fc0ff168a 0x14fc41445478a3a) (w 0x16e60818e328a7f 0x336440b8b8f0e11 0x1a36322866106a2 0x18407283130339)) (q (w 0x1dd429640e58012 0x210451385d309be 0x204422983e704a6 0xe241c784431052) (w 0x8742cd856f0206 0xac3ea8091078e 0x40c7078cdc8057 0x1b0657288ae8627))) (q (q (w 0xbac6158db7107d 0xac2bd899d059a 0xe443fd8103108a 0xe3c40883891052) (w 0x121c3608c008eeb 0x2232360c39f18ea 0x1f5468d84df01e2 0x4f243cc7fb0206)) (q (w 0xbc0f4890181c2 0x114c4208879021a 0x1fec414883f02b6 0x110c0a087d490f3) (w 0x228c34e83e70386 0x15e4318832710d6 0x24dc25884a9095e 0x1fec41e81030a2e))))) (q (q (q (q (w 0xe7c1c488290722 0x282461188a08283 0x70e08181ef1082 0x1f5444a80f1112d) (w 0x1f9c0a081c3064f 0x1dd4360883f10f2 0x24441e8103116a 0xe2441483910ff6)) (q (w 0x1fec08183268283 0x70c28b8c84864f 0x524081883f064e 0x210a0e1c7fb0fce) (w 0xf9c015825313a2 0x70c63a8bef108a 0x24441e81031802 0xe3c40888290722))) (q (q (w 0x70e1c481411092 0x23cc45586371095 0x143422a846d0956 0x210c2b889d107ce) (w 0x2b94422802b04a6 0x40c1cf8879068a 0x20a41c88091107a 0x504424838f1022)) (q (w 0x2c45a81c30712 0x11cc0ad85048057 0x2cbc204883f07ce 0x12f42b441419052) (w 0x210427985891136 0x179430a84510b3a 0x231462582ab085e 0x1dcc0a088450ae2)))) (q (q (q (w 0x1eb43a188f51152 0x40c424857d10d6 0x1c41c48829107a 0x16041c887fb0f7a) (w 0x212a0a0c38f1022 0x136c26e87d50d1a 0x13cc44d83131142 0x3422889551082)) (q (w 0xe2441483910ff6 0x10bc081886b0d3a 0x21143d688f5118a 0x1c41c488290206) (w 0x1fec3de838f1022 0x3845ce41c38722 0x7143ea86a10a7a 0x230c0e081c909e6))) (q (q (w 0xffc204883f1aa2 0x1c41c488290206 0x70c1c887fb0f7a 0x50441e838f1022) (w 0x1a045a8884a8627 0x1a8422881bb108e 0x38642f043278b02 0x25546e78147085e)) (q (w 0x230c41f86c1179e 0xc4c43f832709e6 0x40c0a081c30042 0x1c41c48829107a) (w 0x1fec3de838f1022 0x51c5f740218722 0x40c46181af107e 0x13cc22882688283)))))) (q (q (q (q (q (w 0x40c435869d0282 0x1fec3de881100e2 0x2d8c1c788290722 0xf1c10e859b0af2) (w 0x2c01580211086 0x56c0d041418712 0xf9c204883f08e6 0x40c2bc88490282)) (q (w 0x1fec1c48829107a 0xf1c10e859b0722 0x2c01580211086 0x2c8427989cc8283) (w 0x1b1c41f83e10376 0x23d447583e7118a 0x1eb43d48daf0d3a 0x15fc129861710d6))) (q (q (w 0x166c2b78141108a 0x210c10e83c716c6 0x20a440880710042 0xe441c4838f0ff6) (w 0x1ef400581030632 0x24c44e340218056 0x2022015c86710ca 0x21520a0c7c900e2)) (q (w 0x2cba0d0c86b1136 0x1c01041c387fe 0x12cc1d14269800a 0x289a189cc9f0cc2) (w 0x28b413443278722 0xffe1e288c084d3 0x22d21a4c3491ab1 0xbc1c88a091202)))) (q (q (q (w 0x14f608681c109e6 0x15a64208725108d 0x265230ac93b1469 0x14f4193411b8236) (w 0x3440668972864f 0x14f6250847c819b 0x23e2346cd8d09a5 0x1dd650481c50382)) (q (w 0x215650484530389 0xb2a43cc45f1b89 0x9142e242cb83f2 0xa442ee424587ca) (w 0x22ec6908cde8523 0x15d21f2c253118a 0x7d43668d210dc2 0xf9415782b10d1e))) (q (q (w 0x6fa1f2c25319a6 0x2eca366c1670112 0x2a7244dcbbf0992 0x28941d183db1bea) (w 0x2e12450ce3113da 0x228e5e48bd3004a 0x1982455ce070745 0x120c32284cf0652)) (q (w 0x23061cf8c7a8653 0xc22480c0ef110d 0x1b32184c2f116b2 0xf0c45546cd83be) (w 0x239e47384fe9157 0x22ae52184831155 0x132a485cdab0995 0x2dea48dc3a3116e))))) (q (q (q (q (w 0x1f5a498c4cb0b22 0x24c626589310b22 0x33d2171c2e319f5 0x1be0d881ad00de) (w 0x15b249dc1ed19f1 0x1a2c35144b5896a 0x25866928d7a8d47 0x55444080c10a09)) (q (w 0x1312440c86b0e86 0x10da4b4c3ad09ba 0x14441f38517069a 0x341c286434d8a2a) (w 0x271435983e70e9a 0xd361a68147035e 0x380a4c1c33f0645 0xd4c18b498989ca))) (q (q (w 0xd4e08187a0862f 0x1e8623a80f71b21 0x265634284bd0871 0x2d9a274cb2309d1) (w 0x365c610423f847e 0x27363978dd8938b 0x6ca32ec1030cb9 0x18ac1c349d182b6)) (q (w 0x28d60a887e68c57 0x2a760c7818d0e0d 0x2ac6424848d15a5 0x3012567c3810f3d) (w 0x230447d4ad38c6e 0x24540054b2188a2 0x32f44c24b23919a 0x2d462b88a90968f)))) (q (q (q (w 0x183a5accb4701f9 0x1fa236fc0730dbe 0xe0438047e9884a 0x34e4621467d8cfa) (w 0x294c27d8bde96c7 0x13ee31b82d70f3e 0x10d25b2cc0f1091 0x100426384db1472)) (q (w 0x21ac39b8727075a 0x146428d89128803 0x39607285c8886b 0x2702435c51b0ac5) (w 0xb541f24b6784a6 0x1b943b982d7059e 0xf9633c87ad16ce 0x19e629d853917a1))) (q (q (w 0x2f7a3d6cbb71091 0x2ede16b887514ba 0x14b23fec7fd1091 0x1d34492452d8d06) (w 0x13142ad87310f9e 0x3fc03886268ab7 0x189e40f8bf10f86 0x804660822f0545)) (q (w 0x1ae447a86b70de6 0x1f3e07787d48d07 0x2122319c6331091 0x19dc1b249259b26) (w 0x15bc30d863297af 0xb4c1b3461b88da 0x2b244244beb86f2 0x274604189d09593))))))) (q (q (q (q (q (q (w 0x183a600c07317f5 0x2d4c424460f8dee 0x2114569884696a7 0x21e407e81ee981f) (w 0x70443c4c1188a6 0x308e5048c21838a 0x1f9c6118c35107d 0x1e7430c4c298206)) (q (w 0x40c6d1870105ce 0x224c43c883e8c33 0x1ea43ce88eb1242 0x7140e088491b46) (w 0x30a408187e71412 0x3fc7128be88f53 0x20fc0a58389102e 0x1f9c3d488791052))) (q (q (w 0x70450481c508a6 0x1fec6088103107a 0x282444a81c50382 0x1714121814497d3) (w 0x20c6df4243848a 0x1ea44144c118206 0x1cf639e88288f53 0x2a2a614c1031a31)) (q (w 0x287a145c28b0512 0x22fa616c57909c6 0x22fe08185230be2 0x211a3d0c1550f41) (w 0x29bc21b4c619b8e 0x31ee0418a6b14df 0x19265538649137d 0x384a4dfc08b13c5)))) (q (q (q (w 0x2b946c049e3838e 0xa745024c858816 0x21d6081887505ae 0x191a48fc91f1091) (w 0x12344244a058af2 0xbd630b82f4891b 0x2122174c2e91091 0x18c4424462f8c5e)) (q (w 0x15e62bc88488c63 0x2122326c6170c99 0x185c2bf48c7918e 0x189631288488aff) (w 0x1262179c61705e5 0x40c2b244998c2e 0x195e08186568acb 0x212232cc1030cb1))) (q (q (w 0x121c42444838906 0x122e2458848890f 0x126a24bc617092d 0x124c424449b8c2e) (w 0x124624888488927 0x19ba305c1030c15 0x40c33a466f8206 0x181e08186068ceb)) (q (w 0x159a338c1030ce1 0x40c2b145678206 0x19ce08186728ac7 0x2122322c6451091) (w 0xbb442442ef85de 0x1836081860c85db 0x25aa389c6170e25 0x185c2be496b8c2e))))) (q (q (q (q (w 0x272608189c88afb 0x21224d3c617134d 0x40c40c499f933e 0x2236081888c9033) (w 0x21223a5c1030e95 0x2a9c4244a5f94be 0x2a6630b8a98954f 0x21224f6c9ed1091)) (q (w 0x222c4244aa19542 0x214608188509117 0x212249bc9371091 0x40c449499d933a) (w 0x2d3e5a788489127 0x2122583c617160d 0x2aa44244af595ea 0x2a6e30b8a9a9553))) (q (q (w 0x2b4243bc8771091 0x185c5894ad18c2e 0x2b7630b8adc9627 0x21223d7c1030f5d) (w 0x185c5a04b7f96fe 0x2cae30b8b2a9683 0x2122586cb0d1091 0x2ee44244bbd977a)) (q (w 0xc1618288489773 0x2c12533ca671091 0x185c18a4b058c2e 0x229e08188a6862b) (w 0x212250bca171091 0x287c42446a98d52 0x325664b8848943f 0x21222a8c1030aa1)))) (q (q (q (w 0x40c3a34bb19762 0x2ece5d988488e8f 0x2122380c1030e01 0x32f442443dd87ba) (w 0x251e4a38848992f 0x21222e5c1030b95 0x33ec4244a1b9436 0x40c4db88489933)) (q (w 0x270608189c0936f 0x21225c3cb871091 0x40c51942138426 0x1cce08187329467) (w 0x2122495c1031255 0x35dc42442eb85d6 0x294e0818a52997b 0x2a7a5c5c1031715))) (q (q (w 0x185c4e74a9f8206 0x576081815c939f 0x21222c1c5831091 0x40c44b4ad795ae) (w 0x1d3e081874e912f 0xd122abc5571091 0x185c32d43458c2e 0x3f607e88488cb7)) (q (w 0x2122370c1030dc1 0x2d2c4244b7b96f6 0x329e65388489697 0xb9a5e8cbd11091) (w 0x2ddc42442e78206 0x21240818c3496ef 0x170e30b85c2986b 0x2bca314c6291091)))))) (q (q (q (q (q (w 0x40c5754af38c2e 0x2da60818b6895d7 0x32423c9c7931091 0x40c6ed4c918c2e) (w 0x304e609884899bb 0x26425ecc10317b1 0x40c70649918206 0x26d608189b499bf)) (q (w 0x27d267dc1031bf1 0x37f442449f58206 0x346630b8e089a0f 0x341268dc6171bd5) (w 0x33f44244d058c2e 0x1816081860499fb 0x37da5efc10317bd 0x40c5da4d518c2e))) (q (q (w 0x22de45b8848976b 0x2fba5a6cb4d1091 0x255c4244bef8c2e 0x3566715884892af) (w 0x2122588cb111091 0x40c61546478c8e 0x230e08188c29857 0x21226bbc1031be5)) (q (w 0x40c1474ac19582 0x2c6e58d8848851f 0xf623ebc7d71091 0x354c42443d98206) (w 0x35ee70e88489aa7 0x21226c6c1031c59 0xb8c4244ba99752 0x35fe0818d7e85c7)))) (q (q (q (w 0x212245cc8b91091 0x246c42440238046 0x226e44d88489237 0x2122455c8ab1091) (w 0x330c42443298652 0xeae1d588489987 0x2122450c8a11091 0xcac42440d781ae)) (q (w 0x230646088488657 0x682360c6c11091 0x21220d0c1030c2e 0x26442449319262) (w 0xd36081834c8133 0x27a440c1031101 0x2c84424409f8206 0x272e4e588489643))) (q (q (w 0x21225a3cb471091 0x185c3f44b5996b2 0x13ee08184fa8c2f 0x21aa200c1030801) (w 0x40c5b347e98206 0xf9608183e490d7 0x2eda33cc6791091 0x357442441038206)) (q (w 0x2ede5f4884896cf 0x21225f4cc2d1091 0x281442446498c92 0x21ee43d8cca9093) (w 0x2d8a054c0a903dd 0x172c1b44a058a4a 0x5460a885250702 0x33b21b4c6350ce5))))) (q (q (q (q (w 0x21822e5ce1f0ae2 0x1f9a430c85b09ba 0x23a6422883b11d2 0xb4c691830317bd) (w 0x6725b1cdc10d3e 0x6ca616cb9b0312 0x167c6394ccb8dee 0x20cc6b7881498e7)) (q (w 0x145c4ef4ced906a 0x205c16b8d049abb 0x21146b788169b23 0xb5c6154d939086) (w 0x368e03f81b29b2b 0x19c26d5c52f159d 0x130631b87070982 0x319a6d7c0cb092d))) (q (q (w 0x1046564db783c2 0x37163a68e369b7f 0xe1a6e3c4b1027d 0x33426edc289071a) (w 0x18c2668c0b9188a 0xa241c340d381a6 0x37ae07084588513 0x36a26f9c2cd0c61)) (q (w 0x14dc5714df5828e 0x37de0f58bf695c7 0x2bb26fcc3e714cd 0x14745304dfd8716) (w 0x38263338a609c07 0x383616b88571089 0x2f7a707c517173d 0x1c46da4e1388e6)))) (q (q (q (w 0x1d8467488429c33 0x36a2674c59d1b9a 0x28d441f4e1d81fe 0x388628b8a60946b) (w 0x357a711c74d0acd 0x12c6258813f13b2 0xc7a2fac5f50ce9 0x300a190c32119c2)) (q (w 0x21d40514ce1988a 0x1fac0e3885a9abf 0x80415882a28fd7 0x38960d48cff0d1e) (w 0x38ae2b98cc70c3d 0x10e42c385991085 0x1b94393859d10f6 0x10bc6e08d3f1852))) (q (q (w 0x251a2c3c8110c02 0x33e5de87ad019e 0x7f243dc6351be5 0x15bc4b84237846e) (w 0x10d6343843492e3 0x10e25dec2c31c61 0x243c2964df3874a 0x289418881fc921f)) (q (w 0xaf616082bd1a92 0x212a160cd4d1a7d 0x2c245414311981e 0x2dcc3358bde9507) (w 0x303e16b847314a6 0x172a4bacddf12e9 0xacc70c4d4d8bce 0x38b659a8c029c33)))))))) (q (q (q (q (q (q (q (w 0x110a473c8e70acd 0x2cd651680d1166a 0x3a43508a271965 0x3172718c7fb0222) (w 0x38ce03687fb01d2 0x38f60e081990389 0x2cd402880491c66 0x38c671884a9095a)) (q (w 0x28b4718838f0149 0x1c462e4b35966a 0x2cd659a84429c63 0x298c39fc15b0e7d) (w 0x102c1c487c10f76 0x11b471883e70016 0x57e0af87d49c67 0x22ae6a889bd1155))) (q (q (w 0x44459a815f1c65 0x3a406887fb145a 0x1cfe39f888682bf 0x20a20afc15f11a1) (w 0x2102443c83f0e7e 0xcd468d88ab0662 0x34422988b50906 0x57c046832d145a)) (q (w 0x36a20afcb350816 0x57c005432d9956 0xe8a0afc0d1145a 0x381c2bf89bd090e) (w 0xcd600f859b12be 0x2cd60af80d10041 0x21546338e2d0885 0x38ce0e080050816)))) (q (q (q (w 0x300c03085450331 0x2edc0e080051c5a 0x1440248e3c9c7f 0x13c02c81989c7b) (w 0x7042b68e3e809f 0x305c24a849b095a 0x1cfc41840599c66 0x7ac027473f90b6)) (q (w 0x38fe1f388869c67 0x1fec02c846d01d2 0x3440af8b350712 0x20446d38a629c83) (w 0x37d40cc4e43972a 0x390e72181e900c2 0xcb2659ccb30885 0x12b41c48e411c86))) (q (q (w 0x1640748c17092a 0x1fec0af8b35023e 0x3a4659411f81a2 0x3443fd8059065b) (w 0x2cd408f840b02be 0x47e53f8da880b3 0x20f41d2846d0581 0x1640afc4c901d2)) (q (w 0x1ec60f487b080b3 0x1dec15482ab13f1 0x6ec4fc4a7f9972 0x27e665c877b08a2) (w 0x1e1c1248d4d1069 0x1f9c53f87ef180e 0x6b44fc88110716 0x1a7422881c103d6))))) (q (q (q (q (w 0x1a84243856d1a7e 0x9405580e911e2 0x49c00f802712be 0xcd43fd805901a2) (w 0x3440938027004a 0x4dc33047ef80b2 0x23c4350856d0956 0x1fbe02c80ab0fde)) (q (w 0x1ee43e28d6f0f8d 0x25de4bb8d9294ff 0x159a59acdcd0ec2 0x4dc0c288411832) (w 0x5f433088d5062e 0x197c30982a90716 0x2ac6018b351022 0x2364093801f004a))) (q (q (w 0x110c283850b1a7e 0x11ac256895f12d6 0x381c3f78497073e 0x3440938027003e) (w 0x1154479417d80b2 0x125c4b5839f02fa 0x1dfc0a0417d81a2 0x21ca18bcda70362)) (q (w 0x208c3e3886d1c32 0x10bc3fd8317862e 0x211a24bcc031022 0x2e74603486d8efe) (w 0x174409b81350bce 0x36a41c58249193e 0x21b415587fb0552 0x2ac0748d350ee2)))) (q (q (q (w 0x300c00f8025000a 0x22d44aa8497108a 0x3a40be84870746 0xf9c70387ef12be) (w 0x9c22185070a16 0x1640688127003e 0x21042dc884a826b 0x300c24bc83d02fb)) (q (w 0x20a2285c7ef026a 0x243c261496b9316 0x1374015490f89ba 0x1dc4261883d1096) (w 0x121c69f8d350e6e 0x4d42858455116a 0x257c41e846d01d2 0x9c22183e70fde))) (q (q (w 0x1640688127003e 0x49c0138025066a 0x378a015c05901a2 0x2c540d641358566) (w 0x3a42b681c103d6 0x1fec6e0883f0d7a 0x2ac01580d1182e 0xe841cf846b00b2)) (q (w 0x2ae068802b092a 0xaa219ac90f1095 0x197c06b86130bb2 0x300c1f3873f066a) (w 0x94074838b0886 0x159a06bc01f004e 0x1c43a687c31a8a 0x20446018c5d1972)))))) (q (q (q (q (q (w 0x20f423680e901ae 0x125425580ab08a2 0x344093802b0936 0x9c66740d780b2) (w 0x253c2214335803e 0x110c1f388e688d7 0x200224dc01f004e 0xcd406b880308d6)) (q (w 0x9c23680ab08a2 0xe8402c8127003e 0x2ae068802b092a 0x35e40189bb1001) (w 0x146c0ac815518e1 0x1d0c26184ff0a0a 0x340748d3f0e6e 0x9c22183e701ae))) (q (q (w 0x20f40558453003e 0xac2368059024e 0x114c41f884101a2 0x22d2013c02b0156) (w 0x4d2015c0270906 0x1f0442f88b3039a 0x15e45df40ab9002 0x3445d240d78882)) (q (w 0x16406b8098826b 0x266013810f0992 0x43c04c89f70885 0x26601384c901a2) (w 0x35e4338bf11bf5 0x2ac19ac51d0935 0x1ecc0748d7701ae 0x2d94015846d1022)))) (q (q (q (w 0x120c2648955004a 0x34402c8099023a 0x1bc48940ab804e 0x1a7428e852b105e) (w 0x34fc6e584a51a8a 0x3a41478d7714c2 0xe8c1e8802b0f66 0x120c264801f1c0e)) (q (w 0x474055838b004e 0xae06880590132 0x200c4008c4d0935 0x20fc19a884080df) (w 0x164236811d0f66 0x1034659409981a2 0x43c6018d770016 0x132406880e90132))) (q (q (w 0x34453b4099804e 0x67c65540ab804e 0xbcc6d4814706ea 0x321c148829303f6) (w 0x20ba06bc57d0bba 0xcd429587d90f6a 0x3a46d48a611b96 0xa3e074873f001a)) (q (w 0xac415782d103e9 0x2fc445d8b911a2a 0x20fc3aa881f10ce 0x37046d486e50df2) (w 0x3a4147838b1022 0xcd4431428f801a 0x35c124828f10ba 0x2a6425484ad01d2))))) (q (q (q (q (w 0x110c1f3809908aa 0x47403784c9003e 0xac06880590156 0x210206bc46d004e) (w 0x3824484428f8eaa 0x32e46ad877b0527 0x1674147885f10b6 0x35c5e485990ade)) (q (w 0x2e0c015846d00de 0x2ac08e809908aa 0x9c26480d100b2 0x1be71c87fa8057) (w 0x289a06bca77144d 0x264598802b0156 0x24f2015c0270992 0x17844de821f03ee))) (q (q (w 0xdac0298e150afa 0x2c4af84091a4a 0x12044af801f12aa 0x164068802b091a) (w 0x2eaa015c0270992 0x1324221809981a2 0x167437840ab804e 0x30a42b88209101a)) (q (w 0x2024651880512c6 0xa3e3fb88070f6e 0x16746ad8ba70f95 0x1f1c53f857118e6) (w 0x8246e687611c32 0x5040e681b0866b 0xcd20a0c7c910ce 0x370437c820911ee)))) (q (q (q (w 0x218c0e68e30866b 0x203c62e436b8f8a 0xdac19a88168883 0x1dec34e828f0282) (w 0x20445e98cb91a7e 0x2ac00288b5172a 0x16423680e912aa 0x12342bf84810992)) (q (w 0x1102055c02b004e 0x50408783350f66 0x3a4408800b06d6 0x34fc34e80d108da) (w 0x173413d82588283 0x303212cc2970ba6 0x21940b186950a52 0xb6416b825910e6))) (q (q (w 0x1e2c65c874d0c46 0x96669a87711b9a 0xe2c6a38be51951 0x96442285710fba) (w 0x1ecc62e8da9007a 0x1be4074800d021e 0x2c2bf8bc91b82 0x11b40a083e1102e)) (q (w 0xf441f384f701a2 0x2f2424083fd0746 0x15fc055840b1706 0x9c24680590056) (w 0x22d4013848112aa 0x17320a0c0270902 0x24bc3b8844d1286 0x50440388051a6a))))))) (q (q (q (q (q (q (w 0x102c1d18b831792 0x15fc05583e707fa 0xac013848d0902 0x7040278a088157) (w 0x5065ca83e7110e 0x96653187b10ad5 0x66402780490885 0x140443a8c1a8093)) (q (w 0x12465587eb0366 0x12612c81c1102e 0x1d0c02480510a89 0x5044088d3f0d3a) (w 0x11b40748005023a 0x12a425680d10ff6 0x9c05584c91532 0x2804005404980b2))) (q (q (w 0xe840688049082e 0x9c05584c91532 0xcb43fd40498056 0x132454c83a1082e) (w 0x35c01580ab004e 0x20fa06bc02701a2 0x34fc3a1893909fe 0x1b422183e70283)) (q (w 0x1ec43de425998ba 0x31740a3807104b2 0x4744088df11b52 0x12406b80050716) (w 0x3a454c84ad0952 0x132402c80d108da 0x1263fd80270156 0x10bc0ff8de30f79)))) (q (q (q (w 0x2ca445540d79022 0x120c4aa838b01ae 0x2044217831681af 0x120c4aa80d70716) (w 0x1fec01580e9116a 0x16401380490906 0x204471f8b9481af 0x11b469f869d14c6)) (q (w 0x3a406b8483116a 0x132402487fb0156 0x22d460140d7804e 0x12424180d704b3) (w 0x43c3d940d7804e 0x1b44a0427b8016 0x344074827b18ba 0x1fec01580ab0992))) (q (q (w 0x120c45a802701ae 0x2502015c0270092 0x132409a804992b6 0x292055c02b004e) (w 0x2ac024801f08a6 0x7e01580270992 0x1262be8ca10551 0x20a416b891d1951)) (q (w 0x369440b819f06ee 0x97c035856d03e2 0x114c47980490492 0x12b422589a108a2) (w 0xe2c35084830956 0xd5c3308c5e8093 0x176415482cb047e 0x62402485991792))))) (q (q (q (q (w 0x381c221895f0716 0x1a84255845108a6 0x6ec61488468093 0x1ae2cc859d08a2) (w 0x204403588f313f1 0x12ac5c0810f0092 0x26422586a108a2 0x3440748b83003e)) (q (w 0xac01384c900b2 0x15fc5e989f8803f 0x296422140499022 0x15b40e08049081a) (w 0x1435084830952 0x16400f84c901d2 0x15b2024c0270056 0x120c2548d1b026e))) (q (q (w 0x9c02486a10902 0x7c002811d0056 0x110a024c0d100b2 0x1ae71e81c51c66) (w 0x1ac3fd838b110d 0x114c35089a1095a 0x2e544ad83e70896 0x7c002811d0092)) (q (w 0x16401384c90056 0x7e068846d01d2 0x1a82013c3a50581 0x3712015c01f122e) (w 0xe4400f40498e62 0x1ae2838c1680b3 0x20fa04cc02b1081 0x11b44a2840b1376)))) (q (q (q (w 0x2ae00f809907ce 0x20f426f804914d9 0x11b43ea88170156 0x1252024c09900b2) (w 0x27da04cc3a107fa 0x7c024810901a2 0x13c49c8cb48157 0x125420b84ad036e)) (q (w 0x42c04c806b0056 0x2ac068801f0092 0x344024810916ea 0x6f45e74049803e) (w 0x110a04cc01f0372 0x7c024815f037a 0x1cdc53688408093 0x42441e87d51a7e))) (q (q (w 0x7c2368b81022e 0x2ae02c88170056 0x22d44d084ad009d 0x110c0ea81d1089e) (w 0x16401581230992 0x2ac04d80490382 0x13c0a04059803e 0x26c0e0844307ce)) (q (w 0x125460b84ad004e 0xac068846d01d2 0x164085883d0156 0x26200fc049003e) (w 0x7e055801f0816 0x1992013c49901f9 0x2bec2fb402b8b7a 0x1a1c1bc8d088093)))))) (q (q (q (q (q (w 0xb5c0a7814d10ae 0x16610082071b2a 0x11fa04cc0f31305 0xb0424f80c514a2) (w 0xf403f83ad1bce 0x20f2055cc5d1b52 0x29bc21c40d1891a 0x6bc0c8805e81af)) (q (w 0x34fc355869d0162 0x17ac2f487150d4a 0xacc1ec84a50c16 0x2f4351800e80bf) (w 0x6c40d780b3002e 0x1af4356812d0546 0x159c02f87850dca 0x3e5aa82b30e4a))) (q (q (w 0xec37186ab0161 0xacc12a88d3110a 0x2f9a01dc06d001e 0x28ea02fca43003e) (w 0x3fc16040b186be 0xe8c25789568167 0x15e45508ab5192a 0x4766cb843a817b)) (q (w 0x48e26780e90aa1 0x4b62bc838b019d 0x317a091c5170245 0x17e420986a10c8a) (w 0x7f4526891f0846 0x18cc5d9830b06de 0x14445823b0c5a 0x2d9410e8579000e)))) (q (q (q (w 0x18a42718b7e826b 0x222c2bc839f133a 0xe8c22b8b7e826f 0x4d409b84951752) (w 0x2d9410e8005000e 0x50620f83a2826b 0xc142da8d7b0c8a 0x222c11d8579026a)) (q (w 0xe8a09acb65043a 0xa9c5d8842307c2 0x2efc4458b650716 0x2d320a7c1350af2) (w 0x138c62f815f8916 0x8ec00584130d42 0x2ecc09b84948313 0x2e1c21181890012))) (q (q (w 0x222c5b2838b054e 0x53c09a8579177e 0x15e41978632826f 0xcbc4ce414f96ca) (w 0x64609b8b650af2 0x53c0c88c5b0929 0x53e004813716ca 0xe741c48189165d)) (q (w 0x222c11d85790b8a 0x2d9409b8219026a 0x5046bd4189829e 0x50611d85790b6a) (w 0x15e40a084e30311 0x2a0a0c88b16ca 0x5040c4c99d05da 0x15e409a8137029e))))) (q (q (q (q (w 0x15e4211899a826b 0x285c3304137826a 0x287a0a0c1370c8a 0x1714014800b081a) (w 0x15e42ff81f718fe 0x53c2288a1c829f 0x2e1c48f848b0906 0x4dc1cf81350846)) (q (w 0x20ea0c8c1410af2 0x6c435c88db1bc2 0x3a40e087fb0e36 0x2044267856d071a) (w 0x16cc5cc83cb1766 0x11446a789e513ce 0xf9c48f83a51816 0xe7c09a8423170e))) (q (q (w 0x18b409b899d126e 0x5040c886490af2 0xccc6fe8bb2833f 0x7dc2678c7f0b8a) (w 0x247c0cf85ff029e 0xe7c09a8423170e 0x5042bc8137133a 0x10f420941378322)) (q (w 0x108c5c381370012 0x33aa09bc579026a 0x28fa0a0c5790d42 0x2aa40a083a1087a) (w 0x2ec209ac1350af2 0x299c2288be906de 0x15e41cf83a1133a 0x50609b81350bae)))) (q (q (q (w 0x6460a08a0d0269 0x175c1ce88fb14cd 0x6440a08137026a 0x1e40ac81ae826b) (w 0x1eac31a8af0826f 0xbac319414197be 0x171c4418dd48323 0x21a42368190833f)) (q (w 0x1fec4d6815b1a72 0x171c2bd84f70862 0xe441f78253033e 0x6de5d88c448323) (w 0x33140dcc2311291 0x211c0db883d18ee 0x15ec1ad876317ea 0xfbc6c6819f0b8e))) (q (q (w 0x1b8404084311a86 0x1dc46e0869f0df2 0x9fc6e687611a6a 0x94c10489eb1322) (w 0x6464218191102e 0x10c42e3825311d1 0x16242688622836f 0x274c2d885988377)) (q (w 0x27ec1e48acb1706 0x2a042048da0837b 0x144c5cb81828433 0x8ee59283a28307) (w 0x133a06ec48501b9 0x1fea11fc5410952 0x7263ea87bd0392 0x20fc42286370fb5))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c41e425f9096 0x2cea13dc3a50786 0x15e43544115822a 0xa3e57783a284ff) (w 0x242488cc3154d 0xeac14742cb8af2 0x16c2138aa8851f 0x108c56582cb0016)) (q (w 0x2c4202dc579051e 0x15e414784070c8e 0x7dc4f9405b80b6 0x304c17482a7043e) (w 0x1f5c2c189310c66 0x2b2c02d800b0922 0x16e2bc828f0846 0xeda10fc1df16dd))) (q (q (w 0x136c01e8155002a 0x2db462e8da90582 0xf4c32b428f88e6 0x18ba165c5a50b12) (w 0x1cea174c2cd0c6a 0x13d421d85050ffe 0x137429642eb87d2 0xb601689a68617)) (q (w 0x2d9218bc4df1c6d 0xcb656580250792 0x29aa197cb490cb9 0x90409f43359b2e) (w 0x7ae06d81eb178a 0xb3448883690c61 0x3fc3c388130d6a 0x83434943578702)))) (q (q (q (w 0x3fc51d8325198e 0xdae07f8c5c86d3 0x35e69f872701ad 0xe8a1b7c11300b5) (w 0x7ac01a4379986e 0x124406c4035978a 0x214443d87aa83d7 0xf260d188548787)) (q (w 0xa2a013c027182d 0x68c195428b83f6 0xf660d18a9e8657 0x1fec4208071001d) (w 0x22d435087bd108a 0x15c2058039170e 0x121c0b88bb7108e 0x34041c788110722))) (q (q (w 0x3e2438955091a 0x29e41480a70fcd 0x121c4aa443b8ff6 0x144a21ec40b0a2a) (w 0x210420584419c42 0x1e745ec88448897 0x370465c89750d3e 0x14dc3f3896b0292)) (q (w 0x1fec20585130a2e 0x211c1c488290722 0x964225443d887a 0x14542438391087a) (w 0x102c5e742598816 0x144205887e887b 0x159c420444b84b2 0x20a41b3870511b2))))) (q (q (q (q (w 0x261428b8bb7028e 0x12bc31882cd12d6 0x30fc22584250746 0xe441c4800902e2) (w 0x3602007c259001e 0x29845838c1915e6 0x20f4279884102fa 0x3c20584510f2e)) (q (w 0x2f245f7425988aa 0x1b4028895103fe 0x2044007800904b2 0x102c1c78dc10dca) (w 0x20a4007857f108a 0x966007805f0cb6 0x2425b8d0117dd 0x712225c00f0816))) (q (q (w 0x20c217ecc0305fa 0x115e4018cfb1812 0x115a235cd9b14c1 0x133c074846b0232) (w 0x120464281d30902 0x113422a845112aa 0x102c12c844b107a 0x1d443f341198712)) (q (w 0x11442f288411052 0x2fbc0b88713038a 0xe442be805f0cb6 0x2422a81191a4a) (w 0x182a08cc00f0816 0x178458e85e50536 0x34fc49a88450d3a 0x1f9c4d983531afe)))) (q (q (q (w 0x204442388290ff6 0x25ac08c840b071e 0x21540bd8057028e 0xe44611411982f6) (w 0x1b404d843a84b3 0x46608c843d04b2 0xd0a12ccb791909 0x2fbc12c801f119e)) (q (w 0x5c4007840b0012 0x205a007c3890232 0x51c08cc82914a6 0x3c1c5825992d6) (w 0x1844154434382e2 0x7e40fd82230bfe 0x15242f089cb05e2 0x33c4c284250af6))) (q (q (w 0x15c0b88343194e 0xe2c43f8009000a 0x3c04e840b0f2e 0xd0e04e840b179e) (w 0x46221dc7df120d 0x1a84286848712d6 0x274007887f130a 0x5c40c081470816)) (q (w 0x6040b882588897 0x115e24388b684b3 0x4e4384425984b2 0x11ae40b813981fe) (w 0x1094286846d0ff6 0xe9443f82590746 0x1a24007883d172a 0x102c002809d0686)))))) (q (q (q (q (q (w 0x5c40bd8855028e 0x10ee3e8843a84b3 0x4fa23fc9071005 0x10ec25687cd13b2) (w 0x10ee0f9883d0ff6 0x1f7c4e4855b103d 0x1bec28b84b10fa2 0x11544aa81f30876)) (q (w 0x2745ca83a510fe 0x2409381470816 0x112c0bd8855000a 0x3c1a1883d04b2) (w 0x272423f41f382e2 0x21644ba88448877 0x208a21dc83d0876 0x1fec42380ff12ea))) (q (q (w 0x207a21dc83d0876 0x208c40a87e313c6 0x11b43fd88470166 0x7cc21d85170a1a) (w 0xe94225825912d6 0xd0c41e840b172a 0x21540c08147001e 0x17fa0f9c17102f6)) (q (w 0x109c1548611051a 0x34942f08b870b26 0x2743448b9503e6 0xd0c00280570816) (w 0x276205809d179e 0x7ce4128c0d103d 0x96640886271005 0x26c00480051c59)))) (q (q (q (w 0x7046334343887a 0x2340e283430877 0x31721a1c43d0136 0x1b42225c83d1ba2) (w 0x233c70a447f91e2 0x102c28a843d003e 0x209401d88228937 0x1b41b5403b8f72)) (q (w 0x10f404689550076 0x12a424d883d0686 0x3c20585150a26 0x207a01dc09d1022) (w 0x10f4036803b06d6 0x126c41e847f0686 0x2984401403b801e 0xd0c21e809b0076))) (q (q (w 0x102c289851708fe 0x144c25489548077 0x388a1b5c40b0a2a 0x182a24fcb450d66) (w 0x20940f982b30f06 0x20441b5849f0f72 0x17843fd85e5107a 0x144c28b803b00a6)) (q (w 0x26c1a1847f0936 0x27421e806d011a 0x9620f9c40b001e 0xec5c381f312aa) (w 0x14542898bef0952 0xd0c23f849b107a 0x10f404680530136 0x274007840b0012))))) (q (q (q (q (w 0x2fc40388cca8077 0x200a029c1230f86 0x1d14216805312da 0x7ec49e845513e2) (w 0x133c16682f101d2 0x2ce451889cb0a2e 0x373c40b8ca7091a 0x34942f08c890afa)) (q (w 0x2044007840b0012 0x5c402b8147013a 0xec0bd818100a2 0x200c33f87e080a7) (w 0x150c45387c4811b 0x1a740468b190f8e 0x1a241d280cf1a7e 0x115422184510e8a))) (q (q (w 0x51c007840b000a 0x5ec0c0805102e2 0x2044029857b0076 0x203c0d74123813a) (w 0x34020f9c69d01fe 0x604029857b019e 0xfda159c00f0076 0x312c6ea871d0bd2)) (q (w 0x209465788150d2a 0x3fc07b8c271046 0x205a1a1cd350ee2 0x307c453436b801e) (w 0x33b410486950b42 0xfde6ca88371066 0xd0c1b580f5108a 0x1a743b081af0022)))) (q (q (q (w 0xacc69f8dcd1b52 0x51c01c84f70862 0x14c091809d1022 0xd0e007803b0302) (w 0x1cac1d980111bb1 0xac441e868f0cee 0xbec16a827d0e6e 0x34fc37089eb019e)) (q (w 0x8246ca8d291afe 0x20143fc880904a6 0x15ec27b87f7100e 0x10b60b88bb686d7) (w 0xc9221ecd010075 0x1f410483f705b2 0x357c0518833106a 0x37343b08dc10df2))) (q (q (w 0xabc5f58e2488ff 0xfdc5b488350fe2 0x11fc07a80fb0352 0x1a7c3b0843d096e) (w 0xacc6e08dcd0dca 0xdac1a18817108e 0xe421880530246 0x51c04e8811001e)) (q (w 0xec0bd818102e2 0x71c229883080a7 0x21d403887e50f76 0x11443a241238146) (w 0xec0bd817108aa 0x6040a38122838f 0x3fc04e881102e2 0x14c3cb883d102e))))))) (q (q (q (q (q (q (w 0x3c01d80510816 0xec0bd842c8247 0x1fe416b867c8567 0x211c15981230fc2) (w 0x5c40a38817038e 0x3c01d817b0302 0xec0bd87fa8247 0x34fc0f98da8838f)) (q (w 0x20f40a3809d116a 0x14420580530f2e 0x71c091800f0076 0x208c1ab87f083e7) (w 0x277c41842b39856 0x235433182b3105a 0x26142578631059a 0x2ecc37d85910a2e))) (q (q (w 0x204400481f3090e 0x6040b88147013a 0x1e5c41e844310fe 0x71c091800f00a2) (w 0xec02b840b170e 0xe041a941f380a6 0x204465787e3102a 0x5c40a3809d1c3a)) (q (w 0x20f40e381230302 0x14420580530f2e 0x204a159c00f0076 0x15443f6883105ae) (w 0x11b44578a310a2e 0x5c40a380ff0272 0x48c22183a50302 0x1e5c41e81f3038e)))) (q (q (q (w 0xacc02b85e11b9e 0x14c01d80510816 0x114c40781da8273 0x16e432f882683b7) (w 0x2ce409c81db103e 0x34942f085911b9e 0x20f409181c70566 0x14402987970886)) (q (w 0x27401d814700ae 0x2a007c40b001e 0x182a01dc00f19e2 0x123428840518bca) (w 0x2763eb80ce80a7 0xd4a091c95d037d 0x1dec30441398492 0x12d20e3ccb913d6))) (q (q (w 0x30043de41db83ca 0x20420f9c8430ff6 0xfcc5af42b39b1e 0xd9402183668687) (w 0xaec06f8d8686af 0xdfc140867486d7 0xe063b788448503 0x5121fbc5791765)) (q (w 0x3840a2440b86aa 0x10f62af8ce0885b 0xc9223fc51d0e65 0xeb408e449b81d2) (w 0x12ae0898918823b 0x2982258c5850c3d 0x34fc39384370836 0x3ae0758692896f))))) (q (q (q (q (w 0x132641f815b1051 0x33fc6e584e71225 0x4de69f869d026e 0xc3a268cc111021) (w 0x212a271c10f005e 0x3841d144f38f3e 0x2f8c095832489eb 0x18d42a5412b85ae)) (q (w 0x92c128894889ff 0x92c12886768a17 0x370434f836706a6 0x1fd40e787ca86a7) (w 0x10ae21587e68a37 0x28a294c57915d9 0x133a296cd5f1496 0x32a2073c0e70f9a))) (q (q (w 0x3a419145439962 0x344c68f861e8a8b 0x156e38881f48aa3 0x10e2069c49101a5) (w 0x1c9c26983a51a86 0x2e1441d856b9a7e 0x160e08b83931022 0xa3469f874310d1)) (q (w 0xe8c66880b9083e 0x11b43e6819302d2 0x2a3c0f1814301ce 0x2c940df8147000e) (w 0x2e141c98583005e 0x64e0e081171b5a 0x21120f1c4290171 0xe4440b88291b2a)))) (q (q (q (w 0x20440df8147071a 0x70408b8dad0726 0x10a60b48c78851b 0x73c3f34583800a) (w 0x1f542c185918f7a 0x2cbc5c281bf0326 0x2b9c2be8005051a 0x45c6d6838d0726)) (q (w 0x10a40e845938382 0xa34597859311f2 0x6fc1c9838d170a 0x140e0857d1b5a) (w 0xa365738193022e 0x23e40c9858303a1 0x45c0478b85037e 0x35fc42244298382))) (q (q (w 0x9bc54585e106ee 0x109c0f1828b0592 0x70423283a100d2 0xa2e41481d11022) (w 0xa2a2c1c48313f5 0x741df8583188a 0x5a407e842915d2 0x2e1447c814703a2)) (q (w 0x23c1c9838d037e 0x64c08b80050382 0x2d642b6428b851a 0x75414681170aae) (w 0x64e14581c10326 0x722145c34903f9 0x289c146c8951276 0x300c66a81c4877f)))))) (q (q (q (q (q (w 0xf8e1f181930382 0x64c1f1802f0125 0xf8e0c9828c8127 0x14dc5c9802717d9) (w 0x1c07086a10ada 0x7041f1810f027a 0xf8c08780e70126 0x39e04980070382)) (q (w 0x109c20f877f1301 0x50c11e8d6d0556 0x2c941d181e309c6 0x38462288471b5a) (w 0x289c049810f027a 0x39c0e08c031412 0xddc56940938326 0x30cc0b88845033a))) (q (q (w 0x300c50481c100c2 0x282404988e281cf 0xa8c52a8842821f 0x64e6e086e51b6a) (w 0x270426982990935 0x23840c941e38ff6 0x64e6e086f903c6 0x1341b2837706d5)) (q (w 0x64c40889bf0492 0x370434f83e107b6 0x18441481c105ae 0xcc50480930016) (w 0x233a0c9cc03144e 0x2b940c988170222 0x43c0078d59144e 0x2824049800b02e2)))) (q (q (q (w 0x36c61b8ae48327 0x289c0878193020e 0xa22087cc031412 0x1843d8819d01be) (w 0xcc05c83db191e 0x1542028d570746 0x282451381c100c2 0xcc5e241939806)) (q (w 0xc1c0c241e395ca 0x123c06c81e30336 0x7040c9800b01b6 0x300c5048a270126) (w 0x24c504810f11ca 0x364610843b01b3 0x43e29b851081b3 0x116430b879f0a35))) (q (q (w 0x14cc25a88f1168e 0x1f540e0856d0a2e 0x25ac267810b021e 0x43e04988ff021e) (w 0x134a0c9c09311fd 0x42c0df8055179a 0x73c22c87bc83c7 0x1f9c00581e30faa)) (q (w 0x319c0e084ab0126 0x70408784810326 0x64e049800a821f 0x37ca0e7c0d90956) (w 0x20ec69f8aa30e4e 0x78e0e081e28533 0x2f7c19c8a8712f1 0x1192183c2d71a82))))) (q (q (q (q (w 0x352423685b5131e 0x25e419c83070cca 0x4ac10488431a82 0x1b340748dc10df2) (w 0xe4c40887d503aa 0x2f442bd4307801e 0x33c56085390a76 0xe4440b830700a6)) (q (w 0x43c0e781e31052 0xfe40df41cf81b2 0x73c0e881d30216 0x43c0e084ab0126) (w 0x24c06c88ff01b2 0x1f9c542851e81b3 0x210441f8d3f0e86 0x744085882901b2))) (q (q (w 0x9c41418062821f 0x224030810b00ba 0x215a0e7c1670d9a 0x24cc00541d1859a) (w 0x1e920f1c093128a 0x270c19c88431a92 0x4ac16b8ca90412 0x12cc3184271902e)) (q (w 0x3f424185c90612 0x20a46e086f904e2 0x2044074810b0faa 0xe4c0b386cd00c2) (w 0xe4406c81e30012 0x13c41e141e3821e 0x9c61948da51096 0x7fc1048d511085)))) (q (q (q (w 0x370437c82710256 0x1f5441483931022 0x3a4085801f128a 0x2544208391102e) (w 0x87c005427183c6 0x78c04a82710d9a 0x3920f1c10f0126 0x25146de80e582ce)) (q (w 0x2042138c1c10216 0xe4c1bb86151c1a 0x24c00581c11736 0xa0e3668391102e) (w 0xa0c5bb86cd0325 0x109420f84271052 0x3640f1827100d2 0x15bc6204193821e))) (q (q (w 0xddc7068b2f1b9a 0x124406582d70336 0xe4c267881108da 0xe4440b81c102ca) (w 0x2c36680d90826 0x20a436688b50126 0x43c06c81e304e2 0x3640c985410326)) (q (w 0x59c5ae419383c6 0x36d402f88428337 0x255421741e39022 0x6fc523806d03c6) (w 0xe4440b800b02ca 0x7041c988110336 0x5960ea810b0126 0x20ec1c9856b1021)))))))) (q (q (q (q (q (q (w 0x64c0ea810b02ca 0x2aec21c410f821e 0x43c0e088fc82cb 0x3f456e8b928327) (w 0x2a3a0cdcbf70ada 0x1f520eac10b1346 0x15b40cd81d50b22 0x43c06c81930382)) (q (w 0x1f9c567884a8327 0x4d450341d59052 0x20a451a81190906 0x117c23180d90e7a) (w 0xe4467c896b08b2 0x114c08781930382 0x294a087c10f0326 0x24ec3d441939072))) (q (q (w 0x41c01a41e3821e 0x133201ac0930382 0x11a401383db02fe 0x1cc63188fd0ada) (w 0x7043fd84c90f7a 0x71401a8dbb01b2 0x43c0f1883b0392 0x5fe4e28844806b)) (q (w 0xaec05b8cc918d9 0x88c48f8844816f 0x15c28282a907de 0x11940cc8427028e) (w 0x2e401880330266 0x289c0e0808b016e 0x300c50480611076 0x10944d4819880af)))) (q (q (q (w 0x2f1461b80b50746 0x289c06d81070382 0x43c01a8c031412 0x2d6554817e8117) (w 0x1be436d82290649 0x9e46e089c505fe 0xb5c29684eb1a82 0x3a408888170232)) (q (w 0x3642648499099e 0x109c05a810f0ff6 0xf6c1e683a3083e 0x20fc4148a27074a) (w 0x2c01c80d91076 0x24c08780350116 0x15e41358a12816b 0x238443485051022))) (q (q (w 0x20fc69f80a30e86 0x2c3fd80d90992 0x3a408780930116 0x2d4265846d09a6) (w 0x212c2b78c60816f 0xf9c21980570bc6 0x21a4282881104d6 0x28c3a1876111c2)) (q (w 0x11b405b8d3f1b9a 0x3f426984cb01d2 0x1fec06c84c9107e 0x2c41d8c03188a) (w 0x2d455580930116 0x2a640878035144e 0x12a02bc0d9016a 0x28240e080090842))))) (q (q (q (q (w 0x259a045c10f01b2 0xddc045800b090a 0x24c1e68aab0232 0xe7c3fd80d90992) (w 0x43c5048a2701c2 0x13b46d183e88117 0x158c42580e908f2 0x2c1c11f8db10a06)) (q (w 0x236434e883f0a2e 0x133c0888118816b 0x20a45138db108da 0x12c1bb851d0ff6) (w 0x1324420883f0382 0x43c50487fb01b2 0x2dc05a8d3e816f 0x36426488411052))) (q (q (w 0x291c69c810f0ff6 0x12741d0883b0116 0x43c5048a2701c2 0x28f41bb84fe8117) (w 0x3f42418a470096 0xe8407084650116 0x20fc4208057073e 0x70401a8a271412)) (q (w 0x1c6201ac10f01b2 0x167c276878113ba 0x22e11486ba80af 0xbc43d5832505ee) (w 0x212c3228631059a 0x275c2b1828100ae 0x23ac488877b0df2 0x32e46e0874311b2)))) (q (q (q (w 0xe440b8d3f1a6a 0x3a456681110a3a 0x10c424183ab148e 0x1274094883f1052) (w 0x13244208843116a 0x17c42387fb01b2 0x43c6018455144e 0x170c0254039806a)) (q (w 0x291c28e861906ee 0x38441f88290382 0x13244208a09144e 0x15e08787fb01b2) (w 0x20fc12f8a2913ad 0x13ac2f282491082 0x5742cf88171212 0x1dec3a180571096))) (q (q (w 0x211c01c8cb91a7e 0x24c3fd88410992 0x113c22a882901b2 0x300c02f8843116a) (w 0x18c201cc10f006a 0x37dc0e240578c8a 0xe405ac4530392 0x132a01ac10f006a)) (q (w 0x25c4084039803e 0x2de0a384ea812f 0x355206cc10716a5 0x291c26783a301aa) (w 0x2042087c10701b6 0x325c57241118586 0xd4504817300a6 0x18407e819c8267)))))) (q (q (q (q (q (w 0xd40e0816f116a 0x5ac06d81ea82bb 0xd4049800b118e 0x210a0bfca09144e) (w 0x212c13f88470d02 0x2e41898c450556 0x66660181c119a2 0x1542f08c450bfd)) (q (w 0x3f46f880610332 0xe0c0fe8031116a 0x289c099815d070a 0x9b4504838b1806) (w 0x31a20ccc03502fe 0x5fc1368199080e 0x4cc0ae836d006a 0xd4504817f1806))) (q (q (w 0x103422a8bc682bb 0x37c40cb80fd070a 0x704136815d01c2 0xd40b78133144e) (w 0x300c504817f00c2 0x2444310884082bb 0x20fc4238d9d0e42 0x20ec036815d108a)) (q (w 0x38b407e8e1706ee 0x4cc004809300ba 0x300c0bf806102de 0x3846228a09006a) (w 0x17471680fd1be2 0x240998a270126 0x5fc030803502de 0x65a02ecc031412)))) (q (q (q (w 0x1df206fc0df0706 0x385c04183771bde 0x20ec07e83ef117a 0x211c0a280e1116a) (w 0x13415582c7047a 0x99c40881fd0062 0x4cc41f824904c2 0x18406f815d108a)) (q (w 0x28240bf816f1806 0x5160e08035144e 0x104411e842d1169 0x22d20ccc0310172) (w 0x6740cb80fd01c2 0x1540cc81fd070a 0x57406f814500ba 0x4cc0bf816f00c2))) (q (q (w 0x282451380350382 0xbcc1ba40559806 0x5bc130805d8712 0x19c1c2870f0016) (w 0xd404981c103f6 0x1546018a09144e 0xd406f805c80cf 0x377c338405d8382)) (q (w 0x2b4c4228ded0bca 0x269442541338c6e 0x116c42380550266 0x1934601806703fa) (w 0x37c2099c0550742 0x289c18a864d01c2 0x145c27941459412 0xc40e08df10816))))) (q (q (q (q (w 0x21020aecc03144e 0x1e7c41f817f8a3a 0x39e423805501ce 0x212c1aa85c10cc5) (w 0x6541d1846101ce 0x4cc0a2815d01c2 0x154601805d06ee 0x5bc06f81fd0012)) (q (w 0x70401a8a271412 0xb1c436405580ce 0x9b402688450556 0x37c0fe803100aa) (w 0x289c01a81c102de 0x1360338c031412 0x37c0fe80310279 0x2c0b5810701b6))) (q (q (w 0xd404981c1009a 0x19c6018a09144e 0x7f417280dc809b 0x36c61b80310746) (w 0x2c5e2816b020e 0x19c026806100d2 0x7045138a091806 0x1162018c0350126)) (q (w 0x145c3cf404d9b8e 0xc4094828c80ab 0x19e49d803080bb 0x1dd4074838b0565) (w 0x20fc69f814b0d3a 0x114c22f883b130a 0x19c3fd87e7006a 0x1743ea81ef0062)))) (w 0x5d8062 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(7,14698537099),(15,14161666199),(16,963884131992879242),(17,129207314276466),(19,8154442781860782784658),(21,136905372401833),(22,9187523506980034576499),(24,123159732011041),(26,14429929505),(27,435805674616520401644369838214),(28,118211393142935),(29,1058466873409659014),(36,132506923581645),(37,4462669911486872350414054800654482),(38,68010231642953773334315153),(39,8117481711128026448011),(40,202326045237296),(41,990912328974418034),(42,121504155983932),(43,1121513419297931378),(44,34760565182894980355907613),(45,1058472920454709362),(46,118208104374305),(47,15503909071),(49,53199119357152700186869899),(53,995413179554685074),(55,136350046290017),(58,34155954825249060334985233),(67,23575750664013640577925126),(69,4427475311459307937816),(70,1008893188418830366),(75,113809185431598),(76,11437526309087280939033),(78,8338914727844826472562),(79,20106885893416393068330141798646513702),(81,17044175241230),(83,837755294745616398),(84,123709756219537),(85,282281462117727569246406565910),(88,767549120744280908782603853851),(89,391858252256043039),(90,123708950954017),(91,698121168120897578),(94,8892389116448727556210),(100,1035928528602734689),(102,1058466322848080019),(103,8338914727845095194738),(104,120410684145750),(105,1098996516981465202),(107,3357699280767509741582),(108,118207768846450),(114,544757696257681158551547027595),(117,14942002325038624227334),(126,995415378846400626),(129,66499000275189672045895722),(135,544758604427789899019886682257),(136,132503030603822),(138,8523382168583600005267),(140,837769593967050778),(141,968389382498607239),(142,463918595677175822),(143,8117553791803418992662),(144,13577312604388663763017),(145,71032730551344142352498827),(146,193520556761173),(149,93695994037013331371630617),(150,71032915284528045936205938),(154,1058472921126355058),(155,20106541055307373028807192243696033815),(156,94012271190042),(157,8080597252170094690443),(160,9186996507748172447766),(167,2765619115073187683853327991137435515696070770),(168,114860719424477891580616733),(175,1121520566324584562),(177,27202970889757340920266758),(178,1504320483108708366),(186,842258351462817825),(187,14905446625006609326090),(188,8523413693231168536710),(190,136354474942496),(191,15033147483),(193,66499000662538279307149450),(194,66497783078335928956305556),(195,15101231182),(196,8338887688651923308658),(200,8485984209099603533871),(201,65892287042749350055206967),(205,1013429777355505821),(207,1035891143395065898),(208,67707889642668919229775894),(214,1288047087694594070),(215,1288047087694594062),(216,1288047087694561294),(217,1288046537603203086),(219,5755866086190589894703),(220,31736221446968253834412038),(221,7505377983404543734616880419979314),(222,596756922334663842718372937863),(225,71032730763038616022532234),(226,86871888756769),(227,34156139364758386114945066),(228,86871620321313),(229,4169401059855831392281),(231,38884280094957571733670817501111525515),(232,806203161198420015),(233,123155772473377),(234,1116994972639191132),(237,1085491219952558233),(247,123709823328401),(249,12323460956023358677071),(250,222104838832168),(257,886401642377635721902182293551),(265,9187537021625127215218),(268,1080993118353580239),(271,5866771763054372855950),(272,34759827421229969580310534),(277,12765561280205473407007),(282,75264524655623515695136942),(283,101716906573991),(285,968390481808662663),(289,74962256302711064495333524),(290,136355549880457),(291,8892371075658583056529),(300,39881505382408466216133134021791768608),(308,13893034119),(313,8670879544034477555811),(317,8523328116583991533599),(319,9150643533478043730034),(320,14020939676883748233242),(323,118211594149912),(324,103916332548273),(325,453138044387519280696312119432),(327,2332729673507765141262236626706454),(328,1080993118353334442),(329,13577330621536019423264),(330,8892389092256384262289),(332,968387180253880334),(348,4132304886632550826000),(350,1121528813869998255),(351,1540340479873966162),(352,47834259308566),(356,131953543487662),(357,113652235457531251960594505),(366,17531416866987303042629638),(369,68312352552513623454531698),(371,50583642456090),(372,124252666609715),(373,258938448241298791826545500775206501218662569782427654),(374,100617327632498),(375,102816350888050),(378,837768498751094899),(382,1085454381278830623),(386,9187577556224219463794),(389,1585333595798167584),(390,136901614207129),(391,815239503753166984),(392,1117024664687632444),(395,1585320400987095065),(400,767611684168065468537604784168),(403,1008920128266493985),(405,995374690136760351),(406,1058472920454586482),(407,8523287566047618203704),(408,1117019163707097185),(410,43435407302687),(416,4464512927989814886425),(417,13355924648407215857675),(418,581898014790542441863391010931),(420,55315034689386229911437448),(422,66196436693304502038814734),(423,136905372393641),(425,18136064257743956060880902),(427,1414163272303001611),(428,136351858475181),(436,51509958133631061579194132508788801546),(439,8671010164365583343730),(444,64080595418306683960721553),(448,128655343083563),(461,220457719136328),(469,118211795402866),(475,30830486416546749686562822),(479,10604445729),(481,63473070155292609173970966),(484,113809922727967),(492,62266542601536204991356950),(494,1049459124130234482),(495,8855473083357954695207),(498,4169446078257771700255),(506,12765628834200420605963),(507,71032915243979706371031154),(509,67797402372312750923445173886997069834),(511,118211392774279),(512,31133418933302401050001414),(520,128657491869899),(522,120960977551443),(529,129207784546474),(533,5755929149780317921335),(535,131951059410991),(538,29319882629919617180581894),(539,183623744045070),(540,183623744012302),(541,123709756252193),(542,1085484069032828961),(543,13288783958),(544,986399379404103712),(549,963870377963151374),(555,9187519000632098349170),(556,15101231249),(558,132506251952285),(565,55009334895268107410202650),(575,34760196392146838866886678),(579,120410819158130),(581,117112149532786),(582,120410953375858),(585,120410684416114),(587,136354475982880),(588,981901281160478835),(591,29319845718407726342856718),(597,120410952949907),(600,111829918476949987696984103),(602,132506252435616),(603,436892599731879950),(608,7707615265637301317279372867502108),(609,1540279456911474710),(610,1540279456911376406),(611,1540278906820018198),(612,119859249930267),(616,783669768019501082),(618,1058459717925560335),(628,240187269024894923367306575878),(629,517946396431958042),(631,1121523862779265176),(634,918844285683703957),(637,4464630029826665177143),(640,1558296054712647706),(641,1558296054712582170),(642,1558295504352788506),(644,28110587807869520008265734),(645,17833574512392270791196678),(660,71032952232041246404968562),(670,12470512455318239862802),(671,708172734500929640585205383199),(673,93699684065904603773206583),(674,1396198901371297830),(675,66526963785815),(677,63778184716348),(678,100949106403997718168330257),(679,6937411062853300212682059015684175),(680,4126059831970073725397927969633190445918314540),(681,846816880043695580120248672326),(682,8043708259925788590112),(683,1013428127551111282),(684,8486430102296889712670),(685,3579087224650907090984),(686,355810211233259542),(689,193520556802136),(690,1585320401323098144),(691,193520556802080),(692,1585399025262854176),(700,129208120270962),(702,15436898419),(703,15705333875),(707,59848248285538505636569102),(724,100065759387671),(725,36271648864101102147436584),(731,62129588420650),(732,66526963752992),(733,102262299353139),(735,1085494518957547689),(740,8117283551094550700171),(741,517973337956999210),(751,8670987641972487217325),(762,1711418441103540269),(765,71032730754029767500349595),(766,123709823377561),(770,1657386792527667271),(771,1657386792527921200),(773,202317723697200),(774,202317723664432),(775,195611150781955346336275677201),(781,97863179329587),(786,134705409843314),(789,9187564043223831101620),(791,134155586650226),(792,134154512908402),(793,124258908258418),(799,86867525984283),(800,136905574187238),(802,136905641074802),(809,114860939916212598708379740),(811,1693419988130267224),(812,1693419988130267192),(814,66527433523256),(823,208914994790492),(824,208914994790460),(825,208914994659388),(826,208914457788476),(828,8523391177982414659698),(829,66528171884636),(830,508939196841566234),(831,6509821981),(833,86743637538542289527496718),(834,62128917250080),(836,8486466158039661658246),(837,216055242899462),(838,8486470643495065673878),(839,213308745809960),(840,34456525915544702910005266),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,1896072624640409638),(845,11585609222867453886511),(846,3514655),(847,3547451),(848,15101231311),(855,12618523254323059023903),(857,3383583),(861,4427475311459307946008),(862,3547423),(864,4766908538978287230469930816168050),(866,3318049),(867,427444833521999235499864098696168592367630),(868,218256548134952),(869,220455571390504),(870,716158662482206859),(871,3186983),(873,3285347),(875,162179173138438),(876,3350823),(879,100955858443749050693181457),(880,463901001343385614),(882,3547439),(883,1918682085339255078928),(885,168778524885032),(886,1666430276136091730),(889,3449143),(890,26296202859679909463449614),(891,1292563332980850710),(892,3547447),(893,1053963273782313099),(895,16926990841650492131688462),(896,32989308665882),(897,544759813427198308464242081834),(899,1711434386572542012),(900,10551929453568162258970),(901,3318099),(902,195168951697480),(904,222657614946376),(906,224306009833544),(909,1085491215857999887),(911,9187564045425672847533),(914,1585329197751664672),(915,3514703),(918,53332421574688),(923,3514711),(928,66528171720760),(929,3514715),(931,4280162598437968642098),(933,396364600662482975),(935,542278793642921171429886263318),(937,1058466323049701515),(939,32342160285471894479003679),(942,1302574),(943,123709823377565),(944,3449191),(945,109411956121219791879364655),(946,9187577553474702426318),(952,3416427),(953,3481963),(956,1414180314733232157),(959,7584178224),(960,7584178280),(963,10551803340134145040406),(964,3416435),(965,3449203),(966,35063091916325800731099158),(968,36272091640008665385730100),(969,616562451916671906465533198450),(972,36573880323514957748928556),(973,6287829244992428595538186706436102),(975,66528171753532),(976,856757880895007686586643243027),(977,1414162721943052317),(979,3383659),(980,102265185861665),(981,30790016974870),(982,1017933926738837618),(983,4243215057748501389391),(985,1008893188151312417),(991,927828394320977935),(998,7859263322892843270280),(999,83566574952471),(1000,963870386419859479),(1001,7896044216647773003834),(1003,1017931725836279922),(1012,1585320401255989325),(1017,1657386792527921249),(1022,126034722989373092901904415),(1029,544988887333396512),(1036,544983387359035417),(1037,569514684466311517818929283094),(1038,8043618185727237677083),(1060,1121525515335147634),(1064,66528238829624),(1065,8043744286519219970071),(1067,481918149437308975),(1072,9150593986729276547159),(1076,12766200861180406939674),(1077,3947868974391784497183),(1079,100957481266341228218777670),(1083,120410953269362),(1084,123709756276881),(1086,1504255607157899334),(1088,409868250168680467),(1089,128658296430691),(1090,11142342353119804121105),(1092,8264979067335235330075),(1093,1058473471284658290),(1094,3579064684661128249366),(1095,113643491678320666228826199),(1096,2892063),(1097,114860719424482289627127837),(1098,86871888822305),(1099,409860003831472150),(1100,826975986097646090377973268550),(1101,38386042735230309766337391595998986354),(1102,1040445326933483655),(1103,86441553801710807428620317),(1104,9187564043225575850098),(1105,8523413693780991590574),(1106,3099395317540793450536),(1107,517972787932479526),(1108,3481959),(1110,544999334170386520),(1111,1058466873409683663),(1112,9150666051479267770566),(1114,14228775057),(1116,1058472916428152946),(1117,11142297321521979711530),(1119,63779258458189),(1120,1035946126091075698),(1121,409860003831472142),(1122,11142315338119512449038),(1123,842271545871089778),(1124,18943669410329915171187442776304508942),(1125,1711434386102509621),(1126,990912328639283339),(1128,1499182),(1131,88521223381088),(1132,3514721),(1133,3481935),(1134,66526963761184),(1135,436881602803654685),(1136,113260301246479),(1142,15101190160),(1143,123709286899916),(1144,123709890977999),(1145,1121530463741853896),(1146,3481903),(1149,16175079636),(1151,120407194820742),(1152,86441553675610017862246425),(1153,3449175),(1154,118211795673235),(1156,202317723697256),(1157,9187577554025263587538),(1158,9150593984536427307062),(1160,3416445),(1161,213310893555784),(1162,120960977133715),(1165,75264155635162102235725938),(1168,3416411),(1169,1504330933032574990),(1170,70730462468694406227099762),(1171,16175079440),(1172,2914900833214291722257),(1173,436899197472727065),(1174,13208413754460270542886),(1175,8633787858466026315806),(1178,3481969),(1179,124259646742642),(1181,15100780689),(1183,120410080493651),(1187,120410952876146),(1188,1918659564040838266886),(1189,32340684347767820887670790),(1190,13872496542762679066649),(1192,11142315338119445266446),(1193,1666398390298755122),(1194,16174973135),(1195,1058466873409724530),(1196,13208332681418425950255),(1198,129207784136843),(1199,1058466322848465038),(1200,8670987648569691291822),(1201,13577348635934461386769),(1202,986406529451647123),(1204,103367622153040725921095702),(1205,12483526717),(1206,66526963793952),(1207,34457559077345613054541842),(1208,13208990287238907355206),(1209,1058466323049865370),(1210,62129588371516),(1211,886440332763668364233016238127),(1213,202317723689008),(1214,986406525961584774),(1215,968390482010407062),(1218,123709890977992),(1219,1058469622188753101),(1220,12618117929805699014681),(1222,15570215027),(1225,115462009700438),(1226,826978101976098343806891646990),(1227,14094090326),(1228,7933045821426375999626),(1229,14228750535),(1230,124259109585010),(1231,1017933926604423282),(1235,136904768651379),(1237,1302582),(1238,8486430115495793778730),(1239,118209782145162),(1240,27506272503542194532073478),(1241,3473521),(1242,66194370657973198062354454),(1243,126037084249176273226006554),(1244,481935743771099215),(1245,53332421525578),(1248,2176963526168177623071),(1249,1116992773346967574),(1251,1630365194696540234),(1254,1010262439420710375717817466898),(1255,8670987648570161209459),(1256,86441553765684210439544854),(1258,1040449725517127830),(1259,1558298803491651610),(1261,32039412254177976394006534),(1262,202317723664461),(1263,53332488683552),(1264,1085497818096238760),(1267,1085494518957400233),(1268,1842020078430904330),(1269,26391433527334),(1270,1121528813870293106),(1271,129206173646947),(1274,3579078225698459222047),(1275,1058459725509836934),(1277,14430126215),(1278,508960090381549647),(1279,136905573720217),(1281,968389382498762887),(1282,481935193209544730),(1283,1035946125889749192),(1284,123155906789409),(1285,26297235985448724523532298),(1287,13208413754460270772294),(1288,927837191353401366),(1290,136904701657257),(1292,1121523315976364201),(1293,1121520564311597170),(1296,1044962122311319758),(1297,1040455772629491847),(1298,136905574195431),(1299,123155906756641),(1301,12987016787981636984849),(1302,118211393020039),(1303,12617969311018801094687),(1304,8670983144970466771151),(1305,53332421484576),(1306,119857236893723),(1307,891425031574052344718489616454),(1308,27506272503543844001349638),(1309,11437373169657520209951),(1310,9003002017000365203609),(1311,8707921672962785788108),(1312,12322888965331752706122),(1314,10551893412126692425745),(1316,63779258589276),(1318,1058470170803470504),(1319,195164521971718),(1321,517946946456313882),(1323,127000640020519),(1325,111833755868118619773624370),(1326,120960976576539),(1327,1013430327111688306),(1328,6510313504),(1330,1080993118353596618),(1331,8855495628300301713522),(1332,1080993118353457354),(1336,1666466567536140370),(1337,297137346941367964621597106216),(1338,1058466322848006215),(1340,1080977166776893528),(1341,1657386792460812385),(1342,136905372278937),(1344,8855495625552529318092),(1345,75264524642109967228846195),(1348,1558295504352436253),(1350,179771359182854),(1352,13355951674954057736271),(1353,132503232192657),(1354,13873608934620694192169),(1355,14020070494803673833564),(1357,1040451375120064627),(1358,14020070494798304485403),(1361,118210788843673),(1362,127008022667399),(1363,9150643533480191475826),(1364,1062978720179503218),(1365,118210789040281),(1366,517290349550164463064450039035320150122540),(1367,990912328638914717),(1368,777500097263769103972054827067),(1369,222108463186019),(1370,1085496717980950733),(1371,10551893420373096783894),(1372,986406530055225478),(1374,198465338834984),(1375,1040455773166362759),(1377,1058466873409265803),(1378,1058470172011749515),(1379,127008761258150),(1380,71335294367430789385797746),(1381,127008022642823),(1382,118207768879242),(1384,8117553798412569755763),(1386,1845914700889494800027447644577810),(1387,1017933924591100018),(1388,9187428909396083916950),(1389,8671005660219421368459),(1391,14429085719),(1392,1666466566462398514),(1393,1013430323218956363),(1394,121510733349021),(1395,127008022716551),(1397,1585320401255899168),(1398,8560329705972183711912),(1401,1121528813870276723),(1402,9187564045425672831090),(1403,1058466323184050376),(1404,1531950),(1405,1085496717980852429),(1406,1121528814004502732),(1407,1121523315976560841),(1408,127008022913159),(1409,1504255607157899278),(1410,136904768725107),(1411,1121528813870358643),(1412,136905372541043),(1413,4543799557154074705592787447980093),(1414,990912325082046578),(1415,1121528813870399662),(1417,16711753843),(1419,1080992018707628235),(1420,10551749296938616569873),(1421,9187564045424867795058),(1422,10551803340134145040398),(1423,130306826453197),(1424,1085493969134739570),(1425,8117553796213009211526),(1427,53199119357155448965939336),(1429,72544220164526320643596403),(1430,9150666051479267893455),(1431,8670987639222433071242),(1433,11142090152090762821673),(1435,113809252556943),(1436,1103511116020621519),(1438,986399382491603098),(1439,1666395090622799925),(1440,981902930159935603),(1441,13208413748962376736809),(1442,10551929453568162258958),(1445,8634067138824910782578),(1446,1121520566325100658),(1447,1121520566459342962),(1448,109412029935226482185691215),(1451,86441553801713007995387935),(1453,113812741644303),(1456,1040455772629557383),(1457,4243233067197262110767),(1458,1058472919313989746),(1459,136901345615986),(1461,136904701190297),(1462,517963990832963606),(1464,12987016787981905813536),(1465,517964540790104090),(1469,8338896710697806643314),(1470,162181455118376),(1473,116009685147786),(1474,118211392749703),(1476,70730204160225928333607050),(1477,1711427238203187229),(1478,74961665795205130460020768),(1479,1842004685268148230),(1481,123709890822301),(1483,120960977551507),(1487,66526963794007),(1488,10551974491763392094230),(1489,127008761233447),(1491,136904768422005),(1494,1008919579853389968),(1495,98416425255046),(1497,8338874179505261527154),(1498,1711431637256331309),(1499,86871888511009),(1500,1017933926738862194),(1501,6125438744705404038538038238920710),(1502,9187564043224904753297),(1503,8523413684433464967302),(1504,6789122481387425939603),(1505,1085490669390921744),(1509,1612398074918617126),(1511,986402131404865678),(1512,8523382168583935721586),(1514,1666447868322136114),(1515,6368825186185023938097789209231366),(1517,129204025663563),(1518,72543814313632103021019278),(1519,63779392602162),(1520,1058470171138973835),(1521,11437499272096421175334),(1523,127008023109782),(1525,11585073224685896048666),(1527,8080637785666051260531),(1529,1121528813870399654),(1530,1414162722278776874),(1531,123708950970525),(1532,30829600828698431366184966),(1533,1504258906229694478),(1534,12987052816778052313120),(1535,119853277708320),(1537,123155906691105),(1538,63779258589244),(1542,1585329197751697440),(1543,4243161012352003268634),(1544,355810211233259546),(1545,1058473471284396146),(1546,127008760971335),(1548,10469777501),(1550,224308023312483),(1552,1013430323286081569),(1554,1013429777154179228),(1555,8634112154473641828406),(1556,7584153648),(1557,481917599077490714),(1558,4462669911486872350414054800588938),(1559,72544220164525770350887084),(1560,130304208887976),(1561,1058466873409249419),(1562,62678270173213),(1564,16175079625),(1565,1121528814205984944),(1566,1049465722005807314),(1569,12765628834750780792858),(1570,16174973073),(1571,990912328639144093),(1572,10588822942266880737311),(1573,13355929156955920621615),(1575,12323415953562860642318),(1576,126458200178759),(1577,12618554848791562485782),(1578,826975986208353579166975197254),(1579,8892398125847945208020),(1580,1121524415823773900),(1582,17594266599438),(1583,136355549880488),(1585,131955691208848),(1586,1049465171444646094),(1587,123709756276893),(1589,15772262570),(1591,7600878300365559554063),(1594,1058466322848104590),(1595,108202698242195238399959087),(1597,826971452515142071074364317714),(1598,1630365194696540202),(1599,9150666051479267508390),(1600,2103172047373022330904),(1601,8707921672960638042284),(1603,1080993118353195178),(1604,8671005660219421343883),(1605,103367400792108542871592982),(1606,128103306305670),(1608,134704335847539),(1609,1116992770998689846),(1610,1099002568590942322),(1612,8338910223695174844530),(1613,990912328102273181),(1614,103367622207080622914215958),(1618,1504245711217352721),(1619,990912328974811250),(1620,11437499272096421175318),(1622,12765664862997775466522),(1624,14430126103),(1626,15033139232),(1627,1062178850905948235338357096462),(1628,413),(1629,7896044219949998620695),(1630,1058472919582482546),(1631,100949106358957323512569887),(1632,11437373169657520111647),(1634,11437373171306787553299),(1638,75264524642109967161540760),(1641,13355951674954057474095),(1643,1080993118353178669),(1644,224306882388040),(1645,1058470171944239243),(1646,3357573164031870754841),(1647,12987052816778924843040),(1649,15089702393262884872232),(1650,1842038771873669164),(1651,15089981649979047354423),(1652,1049465163591639087),(1655,1585329197751689248),(1656,1058466873409659027),(1657,8523413693231168536719),(1658,1751932692720738310),(1659,1085496717511073962),(1660,123705796829329),(1662,1121528813870391410),(1663,1751930493697449994),(1665,3579078210303484485654),(1666,1053968764427460658),(1667,1121528813869736050),(1669,13872496542763753201720),(1670,136905372786805),(1671,891425031574052344718489354278),(1672,1121523314298642585),(1673,11437526291494759424041),(1674,6288294709540321106910483858055195),(1675,17833574498879822037737478),(1676,111834272426527470155358258),(1678,1121528813869989997),(1680,1823983689688825871),(1681,11585037196439035723823),(1683,111829881547431942942285874),(1684,32438948806682),(1685,1010267275345448851108805279782),(1686,86441553765684210439553055),(1687,6752323570481717518472),(1688,905311496300576916),(1689,108202661326189092844003375),(1690,416),(1691,123705595469969),(1693,86445796845599329597259807),(1694,136901345615989),(1695,428),(1696,517946396499173398),(1697,113259361722383),(1700,136905372786872),(1701,1121498023584923801),(1702,517976086736068650),(1705,614090803705659092327314899015),(1709,63779392733266),(1710,121502545149984),(1712,7859141725703172726934),(1713,111829881506892948957519927),(1714,1824007880823758854),(1715,343),(1716,2434154103344120398951144307089448),(1717,1121528813870047385),(1719,108203104088588605979025455),(1720,945838393240854617),(1721,83569393541151),(1722,1058470171944280203),(1723,1008926173901881374),(1724,465519862336850895076083253388),(1725,9187537018878160076914),(1726,8117414155483744403483),(1727,481918149437284378),(1729,8117553796213210931354),(1730,11142761248908380553254),(1732,1058470170803527819),(1733,14905478146905801613352),(1734,3800385095994014294027),(1735,10551893420373029634070),(1736,8634112154473709068347),(1737,108207494967663784778072111),(1738,4243233054552609906714),(1740,32039633624114613744893967),(1742,1504261105521385486),(1743,16174931984),(1745,10551893411576601034759),(1746,136351656902713),(1748,17594266632214),(1749,544998783340470301),(1751,963886882651021427),(1752,12765561280206010277919),(1753,27808651527885493341773846),(1754,463901001410535438),(1755,123709756268701),(1756,104576326593708772664172570),(1757,132506251927705),(1759,104576326557677773400432651),(1760,432),(1761,183632065585166),(1764,1837521980254511180),(1765,6510280736),(1766,420),(1768,100061396852759),(1769,123155503128607),(1770,58830449360938),(1771,3506289),(1773,103915929870495),(1774,1058466322848489614),(1777,14508844000472858901004305),(1778,26297162157928485549760526),(1779,463919145969901590),(1780,1657447815758831720),(1781,1013396238090018961),(1785,183631797149710),(1786,85214298890262),(1787,123708950945945),(1788,8855495628300300992587),(1791,1630414673122517090),(1792,136904768413849),(1793,6510305312),(1794,12618009843414642122777),(1795,113813212414094),(1796,64328745885728),(1797,1040455772226838663),(1799,121504155836503),(1800,183632065585222),(1801,522480784801194034),(1804,4169428061659701960721),(1805,12618036865563303231567),(1807,424),(1808,14831853600),(1811,1053962166820683855),(1812,1657456613932228655),(1813,67133519155187911042231414372339908647),(1815,1612345298024603689),(1816,211686776753012753),(1818,91277847448039477437923375),(1819,193520556769312),(1821,968391028141801606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1740e28c670335 0xd41c681c10062 0x163c1f382728063 0x134c23683a50a0a) (w 0x34fc3a1811713f6 0x6444228dcd0ec2 0x205c41d883f0412 0x20441c683910b02)) (q (w 0x5a40a38b850726 0x23c0ef8117037e 0x2b2c42140358016 0x20a40058035022e) (w 0x59441d4035871a 0x2540368d3f0e4e 0xd601a8113043e 0x3234332824109dd))) (q (q (w 0xb1c30984ee80bb 0x2e3202ec05d0172 0x3a401885171a82 0x1b341c8810b1b4a) (w 0x19e1c689ab006a 0x77c2e484ad01c9 0x19c2468026811f 0x2400f808f0952)) (q (w 0x9e01a86cd0216 0x73c2088ae500a5 0x59c004839107ee 0x18c1c3408f83be) (w 0x2240ef8ddb00c7 0x19c2e4819d01c6 0x311422a8a07011e 0xe340ef802708c2)))) (q (q (q (w 0x42c03081670726 0x77c02e80350d9a 0x18404480050722 0x9e01a86cd0216) (w 0x240b382891af1 0x1840ef86cd0216 0x59c0308d7900c6 0x42c0ef80090112)) (q (w 0xb2401b405d8d9a 0x42c013805d03f2 0x1404486cd00c2 0x77c1c68393006a) (w 0x27c34c8dcc804f 0x2e7c3338908806b 0x32e43bd87950cae 0xf1c5c4403789ba))) (q (q (w 0x2b7c1734005800a 0x344c12d405d9b52 0x33fc349868f0dba 0x294c5f5803f06fa) (w 0x52407d80f509d6 0xfe16b8ba1163a 0x1d3444b8aeb026d 0x17d41cd40619972)) (q (w 0xd1c35d86fd06fe 0xbfc180867280c7 0x135c3c6406380c6 0xc92033c4710c76) (w 0x1fc5c740898026 0x24e1cf8bd0811f 0x5546d4409f9236 0x4c00a88a68173))))) (q (q (q (q (w 0x10c0228dd481bb 0x38e16b832481bf 0x20fa072c22f1665 0x186a073c4c916e6) (w 0x8246998325059a 0x1be0378840820f 0x20ba089c4871699 0x14746d9411788fe)) (q (w 0x1b5c107413388e6 0x516444885a827b 0x1a2c03c81570145 0xc9419e820f0daa) (w 0x370437c82d71952 0x5964818c5282bb 0x3722071c0ff01c5 0x372c1478a3313d2))) (q (q (w 0x211c6f9858682cf 0xa8c0ff8d3f0e4e 0x37043728811085e 0x59c6df88c282d7) (w 0x1d0c40f8815103a 0xa3c0a2416f9a7e 0x1a740b780ff0e12 0xda0a2c83d1a7e)) (q (w 0x646423816f8b3e 0x2d120cac39d0795 0x293c2bb41979892 0x20fc696883a8333) (w 0x73e1c784d0833b 0x210209bcbfd026d 0x78e41f81df9c06 0x20f442585471081)))) (q (q (q (w 0x77e41f81df0062 0x7ae0d184630aa9 0xbf210fc1df0862 0x68c10f822388c6) (w 0xa1461641df83be 0x8fe6dd87e6843f 0x16c41e42418faa 0x20ea12dc0e901fe)) (q (w 0x59c5e1425f83be 0x1dc0388be7107a 0x160444b88c301d2 0x20440ef882904c3) (w 0x97c228825f071e 0x17c228814484cf 0x99c0ef85811076 0x160402f814484cf))) (q (q (w 0x9ae02f883c828b 0x9b616f8d210ddd 0x1d34228830b1081 0x205c4258b570d66) (w 0xb8c65e81fc84e3 0x9ce2bc8009081a 0xe8c1dd85b11115 0x9cc00582ed133a)) (q (w 0x279c5b08afb00be 0x17c12f42838af2 0x27d42298840850b 0x211446480710f7a) (w 0xa1441e838f1022 0xa0c18c85811052 0x20a2133c26704be 0x97c142883d04e2)))))) (q (q (q (q (q (w 0x20ea12fc83f04ce 0x97c17e826788aa 0x1a3a0efc1a303be 0x13b46e5425f99fe) (w 0x12a030c06104e3 0x2a6c0878499095a 0x20f2025c1e9099e 0x3a403b8be702ce)) (q (w 0x230c44b838f1022 0x9aa087c4310b02 0x2e4c025416789ba 0x20f44208a9b12d6) (w 0x3fc03083770faa 0x3a440b81191202 0x225c0e785550d7a 0x20fc0d1883b1b82))) (q (q (w 0x512025c8290992 0x20fc420810f0862 0x23b2030c04b1052 0x7a6461814580e2) (w 0x9aa141c82911a2 0x205c44b828581fe 0x12c03082830513 0x5fa025c829107e)) (q (w 0x70407385170ada 0x20fc0258031107a 0x1a5c6e4404b9096 0x5fe26481ce80c3) (w 0x21a4621872f0a79 0x3d407f88450d2a 0x1d0c03f807904b6 0x205c69f88c3112e)))) (q (q (q (w 0x20fc025883b02fe 0x21120bfc8290992 0x15d40be813519a6 0x1dc407b8d210eb2) (w 0x20f469a88c3112e 0x12c2c088d100be 0x77c4238829107e 0x20a40bf828902fe)) (q (w 0x13d412140f7907e 0x5fe2bc8c13158e 0x1312121cdf70391 0x35c0d480791416) (w 0x13743f485630a32 0x1d0c3d08cb90e9a 0x370435e8d3f0e6e 0x2a42141c031107a))) (q (q (w 0x1e434a875b0aea 0x21a41f78cb700fe 0xa0c4208135108a 0x1cdc3a187710f42) (w 0x370469f8d350d7a 0x20fc02585811076 0x212c0ef88470992 0xa0e07b8031107a)) (q (w 0x62408280db06f1 0x5fc10a82730016 0xc40e083270892 0x300c5138579176e) (w 0x113c458417f826a 0x13740bf881704f6 0x4d42bc8c031082 0x212c0ef804b0346))))) (q (q (q (q (w 0xa0c07b8031107a 0x130c23a826c82ff 0x30ac6bf81a905f6 0x160418c88d10d8e) (w 0x1a7c3728031107a 0x62669f87371b82 0x158c0708517009d 0x110c70388b5082e)) (q (w 0x3fc051827b00da 0x210426e8189102e 0x2edc0e08a271806 0x32e43a68845107e) (w 0x13e018883d0346 0xc6446881450d8d 0x370434f86e50b02 0x1ef4057877e81c3))) (q (q (w 0x205c07f80a308a6 0x5fc422804f01c2 0x20a442588470506 0xc441e883f0992) (w 0x12e0ef804b01ee 0x1b7a027c52b0acd 0x370469f86bd0e4e 0x2e3c0278dc881c3)) (q (w 0x32e46d4807f0e9a 0xf7207bcc5d1b96 0xccc5d78c1312ba 0x15e402d832d0f5a) (w 0x144c28b896c82ff 0x20ec4258c11028e 0x132c2368bde8313 0x237c3f38ae5077a)))) (q (q (q (w 0x20a440b82d70c6e 0x33dc11d800a83bf 0x1c0c3f382491866 0x1434240863711be) (w 0x212c02581df172e 0x77e414881705ae 0x77c10ac5b91079 0x68c0c488d100de)) (q (w 0x626420884b0096 0x85456681bd12f9 0x624201840f00de 0x2104425804b0346) (w 0x1bc05e821480df 0x1be420884b0096 0x2aac05ec3a50669 0x2b2c55c418991a2))) (q (q (w 0x1f9c6198acd099e 0x1f540c48817007e 0x1a74379883d0d3e 0x5f46e084f10a2e) (w 0x1a144b68d3f1b9a 0x212c41485c70096 0x20ec03788471082 0x1be0ff8d84807f)) (q (w 0xfc025817f092d 0x6f606784968313 0x12c01f85790312 0x13746ae8cf0807f) (w 0x212c02f883d0042 0x12c01f800f1082 0x1d3c0a3888c8313 0x17c41e84dd01fe))))))) (q (q (q (q (q (q (w 0x21044258189102e 0xfe025803f0812 0x14cc532806b154d 0x7dc641406b8af2) (w 0x2d945638c7f029e 0x2cbc0058403043a 0xe3c2bc8ad702fe 0x6260358ac5029f)) (q (w 0x267c24388b907ed 0x8ee47d81df8af2 0x51c29b8727189d 0x238460880a71a7e) (w 0x20ec01f804b0346 0x14dc4b58706814f 0x2afc00542838a2e 0x261c28888cd02da))) (q (q (w 0x187c23687e70ade 0xa0c31b89530f46 0x37043ce878b0d3e 0x12c01f8cb91b9a) (w 0x20a440b82d71096 0x54c03f815c8513 0x20f407f8da918ba 0x204446888170512)) (q (w 0x212c4148581014e 0x52412040a79076 0x20a42ae81cf01e2 0x6240bf883d11a2) (w 0x12c01f817f15ae 0x5fe05385791076 0x354c6ba8e0b0015 0x11b424982c11422)))) (q (q (q (w 0x8ec12d883d154e 0x5fc40b80cf03be 0x12c01f80a70af2 0x3fc08f40a78346) (w 0x2e5c41e8021102e 0x1024007805f11e2 0xfe025803f014e 0x1a746c78147189d)) (q (w 0x1f32053cd3f0e4e 0x2b4400f811f805e 0x113c57288af0076 0x2b9401d417f8812) (w 0x88e0d182228313 0x2b944fe8461108d 0x13740d18c030a2e 0x20ec018883d1082))) (q (q (w 0x47e08f800a8477 0xf9c5688b970a1a 0x2384053843701d2 0x68c6018a270382) (w 0xc441d8d3f0e4e 0xebc23b815c814f 0x205c07f874b145e 0x34fc39b80a711a2)) (q (w 0x160441d823b1866 0x13743d488290096 0x212c018883d1082 0x12c0bf803f0346) (w 0x289c3d480310382 0x29e0d1803f1806 0x315c39b82bf1115 0x141c5548a671a7e))))) (q (q (q (q (w 0x14e429d8aa708da 0x212c018883d09ba 0x2a4c59381fc82ff 0xfda11dc2471a5e) (w 0x1cdc11d88170d5e 0x20f426e81c11a7e 0xbc011884b0062 0x5fc5868c330016)) (q (w 0x12c05387a91082 0x68c01f8a271806 0x11b46b38a2e8477 0x8ec0a7881707ee) (w 0x12c0bf8c33161a 0x210426e81a30f52 0x212c01f8031107a 0x10ec3d440a7814e))) (q (q (w 0x29c025803f0346 0x29e07f80f6807f 0x5e113801717f1 0x25420a7cdc91c6d) (w 0x55c0a988c5002e 0x23440e788e10aba 0x20ec2c081a30632 0x38da00bcdc10dca)) (q (w 0x13c5fe871509ce 0x2f8c116832082ff 0x5fc36c8ce50cb2 0xb5c31b8bb510d6) (w 0x20a42c08017102e 0x20ec42088451096 0x32e43ce87950e9a 0x8ee01f8dcd0de6)))) (q (q (q (w 0x43400e8b270515 0x7fc2cd817919e6 0x238446289510556 0x20a42bf88d113ce) (w 0x766e086e5108a 0x11dc1d7886b02b9 0xb5c07f8a2f0e96 0xc441e8d3f0e6e)) (q (w 0x8445b18b7c82bb 0xfcc1d383af0442 0xcd415882af07d6 0x211c4628b0312a2) (w 0x205c468801d11c2 0x282460184dd02ba 0x704018883d144e 0x370439386e50476))) (q (q (w 0x2114420883b1a7e 0x16040d188291096 0x454005401d807e 0x125a08acb61001e) (w 0x300a0aec01d00be 0x68c0ae821188aa 0x12246c1415d803a 0x113c45a88b115ca)) (q (w 0x840be8a0902da 0x15fc596800f0346 0x212c26e8a2b0f7a 0x21044238cb90e9a) (w 0x9ec5d180e28443 0x137437c8221102e 0x574596883d1b82 0x74414884b1082)))))) (q (q (q (q (q (w 0x7601f804b0afe 0x3c24689af13a9 0x88607d81b082bb 0x18d42e7856f0c5d) (w 0x8ee1278bb50bde 0x9066d481471369 0xa2607f824789ba 0x740be80d10699)) (q (w 0x238441d88410096 0x2fe2068c8d10346 0x13140ab8153075e 0xbec000417d9b1e) (w 0x6946bf8c2b04fa 0xa84152822702fa 0x370434e87370dca 0xc441e84dd1a7e))) (q (q (w 0x68c41d88e101a2 0x2104425801d0b02 0x20a446882530632 0x337a000c03f108a) (w 0x145428b816d1412 0x375446c83e7172e 0x124c56b856f1a7e 0x3c0ae8021107a)) (q (w 0x7446882530002 0x212c41481a30096 0x6420803f108a 0x23e62e808f1b51) (w 0x23c07d80f50d29 0x15bc1a1817f01a3 0x205c4228829019e 0x1d3441d8d350ee2)))) (q (q (q (w 0xc920aec2151972 0x145c2b1417d86c6 0x10f20d2ccb90e9a 0x20f426e81a51696) (w 0x68c000815d0062 0x2104025803f003a 0x15bc4e341a59096 0x2c342868bb307ce)) (q (w 0x69442389fd0a2e 0x282426e8a2f08da 0x1dc40ae8031107a 0x20ec69f8d350e6e) (w 0x212c0d1804b003a 0x205c420803f108a 0xa2441e415d8002 0x205c420884b00be))) (q (q (w 0x696025815d0002 0x19545da855b0cdd 0x211c2f380370c0a 0xf0c19e833b08aa) (w 0x1e7439b8a2f08da 0x32e469f874b0ef6 0xfc4228829003a 0x13740d18c0302ba)) (q (w 0x20f407f884b1082 0x440b81a50062 0xf6449d87be8003 0x34fc34e81a30362) (w 0x20a400b8844803b 0x14d45e84017807e 0x319c3d440378a66 0x704000804b0346))))) (q (q (q (q (w 0x11440004017802e 0x2214476415d802e 0x1b94414884504a6 0x57442381a59b82) (w 0xfc000838f1022 0x1f3c4e14017802e 0x1e8c3f38dbb02bb 0x205c414800105ae)) (q (w 0x89e00b8dc10d3e 0x30e413ec92511f5 0xfc000804b044e 0x5760ae8816844f) (w 0x182c20d8ca5056d 0x1b243a486e90a62 0x265a144c33d19ca 0x32a451d828b81d2))) (q (q (w 0x12842368289051b 0x1e8c4a9837b06fe 0xc441f285e7152e 0x157c02584f705ae) (w 0x211442588290002 0x1e743bd88171076 0x1bcc69f87271972 0x370434f8dcd0f16)) (q (w 0x89c4238017007e 0x18d4558883c8513 0x2e2c60287090a2e 0x20a43f3896b0292) (w 0x15d46ff42a18bce 0x23c0a3875b0a26 0x251c41e408f9b52 0xace07480ff0553)))) (q (q (q (w 0xa241508537011e 0x1a7c3b88227108e 0x370469a879d0d3a 0x20ec40b8cb91a7e) (w 0x12c2c08829108a 0x89e00b8001007e 0x1f9a144c00108a2 0x3fc34e8df70f0e)) (q (w 0x2cb441e8d3f02ba 0x15fc11380010512 0x205c41482d7007e 0x15bc511415d802e) (w 0x2c341f3800b138e 0x51c1508bcf0a6e 0x1a743ce869f00da 0x31746d488110ee6))) (q (q (w 0x26cc69f8cb91b82 0x3fc228884707ca 0x205c0ae805f107a 0x89c0078829108a) (w 0x5c000803f0096 0x4c1b080a282bb 0x1b3c20d820f0ba2 0x1d24071868f0a62)) (q (w 0x3394379833d0942 0x1eac5248bdf0ee6 0x179c1bd837f1b9a 0x62c31b83e51366) (w 0x1ea4423831105ae 0x88c414884b108a 0x12c27b85810346 0x3fc000855f007e)))))))) (q (q (q (q (q (q (q (w 0x57440b8031107a 0x114c0e44017802e 0xebc67a42279bee 0x1cc21c868f0146) (w 0x25ec3de8231056a 0x24d407f84590f02 0x2eda144c9b311b6 0x70400b82b598ce)) (q (w 0x68c025800102ba 0x5e51680c88003 0x12e12785ef0b9d 0xea0aec12119b1) (w 0x97c64042b78a6e 0x11c1b082791b52 0x1d8471785cd0b96 0x3aa12fc2ff1b9a))) (q (q (w 0x9e46d481f501da 0x172c12f804706c2 0x37343b08e2f0b9a 0x36e4694404785fe) (w 0x1024124883f0992 0x20a42ed85dd07ce 0x2422075cd3f0e86 0x210c42588470b3e)) (q (w 0x144212fccb90ef6 0x187c236835f00aa 0x37343c586371ab6 0xd7c52d4055828e) (w 0x18dc33d86710a2e 0xcc440b42bb828e 0x5fc34a80d1001a 0xaec2f280eb1076)))) (q (q (q (w 0x15f40ab815300aa 0x1e743a6884b1052 0x46e6878b1972 0x11b46b88e3680ab) (w 0x32e43a686371ab6 0xe9455542bf81d2 0x339411488170b1a 0x1c4466c87d503ea)) (q (w 0x137427684f1107a 0xdfc3cc86590cae 0x19c4465852b0a4e 0x1e5431b88290cf6) (w 0x37343b08cb90f3a 0x1e416d86948587 0x92441d8d2902fe 0xb0c2f285dd01d6))) (q (q (w 0x36a40d78011057e 0x15f4701883f00aa 0x1d3442588431052 0x469f869d1972) (w 0x1024652883a80ab 0x118c28987bd07ce 0x212c0a384c90506 0x34fc3938cb90f3a)) (q (w 0x20ec522892681d7 0x15442080eb08a2 0x20ea02acd3f0d3a 0x28b44088cf51822) (w 0x205c064838f001a 0x17cc489871519ca 0x277427384ed107a 0x1dec414888f0586))))) (q (q (q (q (w 0x32e43ca8d0b0b3e 0x44218847115a 0x3202075c84b0c6e 0x254c16b82d3152a) (w 0x17c42f9846d0682 0x132414182bb0a22 0x1dec31b8829028e 0x1e2c65c879d0f2a)) (q (w 0x155215dc8411b9a 0x235c09f8deb17ee 0x68c41f88930fce 0x1d0c65c879d1052) (w 0x34fc4208dc10d3e 0x1ef215fcda901d2 0x20ec164ca450152 0xb6c2228a8085b7))) (q (q (w 0x36a409787d5057e 0xce407588410576 0x15442388ad1a16 0x212c31b88430afa) (w 0x34fc34e8cb90f2a 0x14243cf40558002 0x1e62075c15706be 0x35c42b286570a4e)) (q (w 0x340758da901d2 0x210c16180c90bda 0x18dc5da87950e9a 0x20a41698cb90f3a) (w 0x128426040eb88da 0x56c0a4835f0f3e 0x68c47088d0825f 0x4bc4208451035e)))) (q (q (q (w 0xb2c4228d9101d6 0x210c6e687610f2a 0x15468288831ab6 0x212c65c879d0c6e) (w 0x469f869d1052 0x342c2f3804681d7 0x211407588470622 0x1e543b880551106)) (q (w 0x210c4148cb91a6a 0x11e42586370002 0x15608e81ab0155 0x111c1dc83ab0745) (w 0xc2c41e40eb89a6 0x123408d800a825f 0x25a208dcad7001e 0x374441e415b81fe))) (q (q (w 0x255a15dc0e9128e 0x1a5215fcb710a2e 0x326064817f001a 0x1c2202ec51d00b9) (w 0x1b463a40b18162 0x6b40a3874e8587 0xb7e701883e85b7 0xb7c420845103d5)) (q (w 0x13b42738d9885c7 0x147439689d716e2 0x132442588411466 0x20fc46188470b8e) (w 0x1d0c65c874d1052 0x1162171c2e31a7e 0x205c07f883d0756 0x15544708811071e)))))) (q (q (q (q (q (w 0x225c07488c30346 0x11c1718829107e 0x3c46fb87d485cb 0x30d43f38557107a) (w 0xb94074883f1052 0x20a4023889705c6 0x30421a42e3907e 0x21a4530807917fa)) (q (w 0x225c46180111076 0x1d0c65c874d107e 0xfd467f42e59a7e 0x2dec489881708da) (w 0x20f427684e7002e 0x28cc17285b911ba 0x15ec264884b008e 0x20a441f8897108a))) (q (q (w 0x41718d3f0e86 0x3c40f787d4802f 0x145c34a872f08fa 0x310c03c80c10942) (w 0x68c41d855510d2 0x230c00888450992 0x1d0c414883f112e 0x24ec3de42e59a7e)) (q (w 0xbde2cf878085e7 0x21041728451108e 0x11c1718845002e 0x5e00088431096) (w 0x5fc06480d1102d 0x1d34414815702a6 0xe3c15d40c99972 0xb8e6d48c111022)))) (q (q (q (w 0x11c000884b0192 0x20ec42080c9802e 0x1a24069800a85ff 0x102400786c11672) (w 0x11aa069c02318ea 0x22bc41e802108da 0x22d45ee8ca719e2 0x51c1d280d312aa)) (q (w 0x3c2048c7512be 0xbfc183c0230346 0xbfe00b8001008e 0x20f462880f10581) (w 0x14444ab87d508da 0x5243f385371b76 0x1f3a184c829028e 0xe3c3de88170152))) (q (q (w 0x36a46088811148a 0x34fc34e883b0612 0x20f41f380548613 0x1f9c29b89570a26) (w 0x13dc41481470292 0x11c41d82e30623 0xbfc00b80011086 0x10c4069818685c7)) (q (w 0x68c17f82e301a7 0xb8e00b80470002 0x8208dc11b019d 0x3fc17fc81715ae) (w 0x46c41e84dd0482 0x212c064883b001e 0x42bd8047002e 0x14dc3f340c985c6))))) (q (q (q (q (w 0xc4e0a381490a22 0x20a424680cf039e 0x2b8c3f341cf9076 0x13dc0a3814900aa) (w 0x2ac07887d50592 0x20a441d81cf107a 0x34fc34e84f71086 0x144c1fe88ee80ab)) (q (w 0xc4c3f384870a6e 0x3c642081470292 0x20f4078870905fd 0x210402a800f0236) (w 0x15ec69f869d0192 0x11c414801705c6 0x2f6c33a40178002 0x13844d840478a06))) (q (q (w 0x6a403f80791bce 0xc441e8505023a 0xb042708ad480ab 0x148402a84f91c36) (w 0x1a7439b87a10a46 0x20f41d68d3f0e86 0x4c49640558062 0x138425c81b31362)) (q (w 0x6a45fd40c98976 0x34fc3938de701e3 0x324018883d0237 0xc441e89dd07e2) (w 0x167c34e8cb90ef6 0x140c1738dcd0ec2 0x2732064cd3f0e86 0x131c03c80c70d2a)))) (q (q (q (w 0x1cdc34e81b31b46 0x11b4708850c823b 0xeb40788537098e 0x1cdc3938031107a) (w 0x151c41f40f19a7e 0x137408d88428293 0x20ec41e884b1082 0x46e00b80010062)) (q (w 0x300c42184550321 0x20f442588410346 0x400b811b0062 0x211c02a80c88237) (w 0x212c41f84c90446 0x5c41d811b1086 0x3c442140558002 0x1ea4000883b00aa))) (q (q (w 0x608d81a3002e 0x40d182430f51 0x422980170236 0x28544f040018236) (w 0x21242bc8049147e 0x15603f8220802f 0x1442064cad9099d 0xd32078cb0715e6)) (q (w 0x144a08dca250c4a 0xe74049419194ca 0x2b1c22b83a28127 0x103c005821d16ca) (w 0x2b5c50d8a4d0806 0x2c3a0d4c5791432 0xe3c40880830236 0x4ee0b8813a8237))))))) (q (q (q (q (q (q (w 0x31720b8c481140d 0x73e69f8727132a 0x133c4fd84af1645 0x269a110c4811216) (w 0x2eb2110c22118b2 0x10941ca8ca7177a 0x24e049848d1236 0x88e5d988b90a21)) (q (w 0x27a09ec2290279 0xc9204fc48d14be 0xb5c6548153027a 0x90e44882da827b) (w 0xcba164c6450cc1 0x11b44b942db83fe 0xc2c26e824285c7 0x16fc29442438812))) (q (q (w 0x2ebc31942ff8b62 0x55c09e430b803e 0xc863868572862b 0xc9e5838af3115d) (w 0xc044b9850b016d 0x81c100846d08ee 0x1e2c07186230c3e 0xb5c6e687ab0de6)) (q (w 0x6c0a140b781fe 0x6e2cd8bbf004a 0x25cc3d980cb1a61 0x704572816d089e) (w 0x2c5c59e4025819a 0x1422065cac70b2e 0xe9c1d78a2f0836 0x34fc39b874b13fa)))) (q (q (q (w 0x1d6c71540cd808a 0x54c5c7824b0d26 0x294c691835706ca 0x1a7c6e6878b05ae) (w 0x50a194c2071b82 0xb3419c86331706 0xcc0ff83250646 0x103c20183a3158e)) (q (w 0x15e417f40338af2 0x77c55a83a285ff 0x135c066432f8af2 0x1c9c0aa8b0318f6) (w 0x33607f8d3f0146 0x2522198c20901c5 0x6ec06083030b46 0x1d841b386230c3e))) (q (q (w 0x370434f8dcd0f16 0x128c23d41bb81d2 0x1102181c6230c3e 0x34d43b885d107ce) (w 0xda460243338bce 0xccc1b18361049e 0x54c0ab8dcd0de6 0x95c0dd424f828e)) (q (w 0xb5c275857104f2 0x6ee6d480fb14a6 0x95e34a8cd91819 0x83462e80151259) (w 0x566e6876101f6 0x1b8213cc2091795 0x3fc0d3820902fa 0x20f20bec031107a))))) (q (q (q (q (w 0xf3a0b7c03102de 0x37744af83a30d82 0xb4c1bd88568683 0xbec13681ae85a7) (w 0x35fc6d4869d017e 0x127a136cd3f1856 0x2a341da43478a2e 0xd3607f80fb01ea)) (q (w 0xd5616c82d11295 0x1bcc62e832500fa 0x1584524435f9b9a 0xd9e2368635145e) (w 0xf4104807d0f35 0x9dc15886ea86d3 0x30c3708db505c2 0x1a4c0bb42e1834e))) (q (q (w 0x1b846da804304ee 0x10e07a80fb0356 0x1e40d780451605 0xee401c897e80f3) (w 0xda40d841778746 0x6b635e86f9035a 0x20aa055c0ab1079 0x6c6419882f1916)) (q (w 0x1a9a055c0cf0155 0x33c2042c0850d16 0xda64af8b371c42 0x303c6b18d651565) (w 0x2dc41d68c5486d7 0x1a121b6c4db09ae 0x2b9c005437989ba 0x103c5f7437d8956)))) (q (q (q (w 0x150a1c1c00902f6 0x20f42b9875b19ca 0x384c30f837f08da 0x160431b84fb12a6) (w 0x1e2c6e086f905ae 0x245426743879b9a 0x41c160438b891e 0x363466281990202)) (q (w 0x171c10483ad1a66 0x37343b08dc10df2 0x179c2978b8a871f 0x2f8c25886588727) (w 0x60a1cdc2d70c6e 0x60e4788409001e 0x29210dc21b1021 0xa5c13740a5852e))) (q (q (w 0xe5614b839484df 0x2042153c2a71021 0xa5c57a439d8bbe 0xef614b8aec8777) (w 0x2c3a1e1c2970bf5 0xa5c59743c7852e 0xf3e14b8bbe879b 0x20421ecc2971905)) (q (w 0xa5c50842138426 0xf7614b896087b7 0x20421a2c2970689 0xa5c11a43e19aea) (w 0xf8e55f8810846b 0x228a1f4cbe11021 0xa5c44d43ef852e 0xfce14b868c87e3)))))) (q (q (q (q (q (w 0x20420e1c2970385 0x288c40842bd857a 0x4b6096881087eb 0x5aa12cc29704b1) (w 0xa5c294416b852e 0xbfe14b82fe87f3 0x6a202c89d1021 0xc441e401b852e)) (q (w 0x26e04d8c88852f 0xd920a0c4730281 0xcec2a8824b06fe 0x1d0437c869f0f16) (w 0x101e16b8dc11b9a 0x636615818d10ad 0x7461bf81d10475 0x654209423b955a))) (q (q (w 0x9aa0cac3cd079e 0xe9416d426b89be 0xd06224834085b7 0x1d74205c0010ff5) (w 0x92c157829e881b 0x167c6e080350dca 0xda416f40358412 0x258c2c687bd074a)) (q (w 0x24d4454875d0412 0x210442389b30b3e 0xe6a1b4c40b1086 0x336448482bf19ce) (w 0x1d343ca86f90f16 0x9c44b68935107a 0x16e465c8dc11b9a 0x167c70189b3107e)))) (q (q (q (w 0x210c42088471076 0x211a138c3691052 0x210c0b7c84102de 0x5da138c84b04e2) (w 0x111c07483698756 0x32e43ca839b0646 0x37343c58dc10df2 0x20fa1d5c2091052)) (q (w 0x15f4701841187ba 0x369408580ea8827 0x104c09783190756 0x102c65c874d0eba) (w 0x3ae420884304e2 0x163437085a719c5 0xb3c34a83b10022 0x1be418f8323017e))) (q (q (w 0x8246e687611b82 0xb5434a40119b1a 0xdfc37083650102 0x36340088ce50496) (w 0x1d3434f817f081a 0x3ac41d8cb91b82 0x4641488431082 0xd8c0df806d0dc1)) (q (w 0x19ac32940eb828e 0x40407583530cd2 0xc8c18f85a701d2 0x13740e0865d10a2) (w 0x32e43ce874d0412 0x42e14b8dc10df2 0x20a42be84fb0821 0x11540b481d2825f))))) (q (q (q (q (w 0x4bc0a4802318ea 0x1e6432b412f852e 0x2e7c092852b0cd6 0x1d3414b84dd06fe) (w 0xd920e9ccb90f2a 0x40418d89490496 0x4bc41d8de71b1a 0x42c19e833b03a6)) (q (w 0x370437c869f198a 0x20a4421875d0412 0xa5c26e82710816 0x4642588410022) (w 0x2f8c097c2e9063d 0x1be465c87951a16 0x8242c5856f1b82 0x92e6e687610b3e))) (q (q (w 0x28d42928139008d 0x1d0c65c879d107e 0x25ac023c7e71a7e 0x3a425f89928273) (w 0xb5c4a9832508da 0xe943c58dc10df2 0x9c66e68761125a 0x9c401a8aa31079)) (q (w 0x24b41d2824b1b4a 0xc6441488430412 0x37343b0840b0b8e 0x78422e4035881a) (w 0x76c2d482a88497 0x3a4125896b008e 0x1e5418c839b0646 0x1e2c6e086f91972)))) (q (q (q (w 0x9c642188291b9a 0xaa66dd81db0271 0x210c10482711b4a 0x102c00883191052) (w 0x212c2068035108e 0x19845708c648023 0x14fc3fd40358cca 0xb3e18c839484e3)) (q (w 0x20a4421838f1075 0xf321a9c83d05ab 0x1b447080e90246 0x29045fd832507ce) (w 0x210441d82d70412 0x370437c88291086 0x48e2be8d3f0e4e 0xc4a1cdc2d5052d))) (q (q (w 0x1c2416084c908da 0x20a46e086bd01fe 0xeae3ae87fa8627 0x4c68b43138626) (w 0xec65a280e30e12 0x16345ef859d174d 0x134c26783a508da 0x370437c832501d2)) (q (w 0x23ca208cdcd0ec2 0x2f7c31a84d30772 0x28ec41e84cf08da 0x370437c8ca901d2) (w 0xa4a1dcc2d70022 0x11b45ef86230b0a 0x32a441e80e9099e 0x1dec16b8a3b17c6))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c6e086f91972 0xa4e42388431b9a 0x317444b84d51b51 0x104c18e84108827) (w 0x1af416b8271107a 0x1fec42180111b82 0x3441fd431d8672 0x2dc403c8e030a4e)) (q (w 0xc7420bc83b009e 0x210442387fb0526 0x32e43a685c71086 0x34fc3938dc10d7a) (w 0x20fa149c75d1052 0x15f41ee884719de 0x20f220dccb90e9a 0xdb419c841f8822))) (q (q (w 0x8243428e0317c6 0xb5c42188471076 0x370437c8cb90e9a 0x20a420d8d3f0e4e) (w 0x442e382931082 0x20fc31f8c0e8527 0x299420a436d852e 0x21f407f83e70582)) (q (w 0x34fc39388410ff6 0x2cac41d83ad082b 0x20a414b803106da 0x106e149857d1086) (w 0xf9c1e644218eba 0x26c41f84731376 0x48c04dc57d07ba 0xa5c01881c11082)))) (q (q (q (w 0x48e20d84210526 0x1fec414831d0771 0x24ec36f87bc8527 0x20f449d81f2863b) (w 0x1f9c149883b063a 0xb5c09187fb0f46 0x375c393869d1052 0xa4e6e0869f108e)) (q (w 0x7240f98df71075 0x70414b87a919f2 0x375c393875d0526 0x7121dcc123108e) (w 0x15b429b853308b2 0x7845fb41c58382 0x20fc3bc87e70837 0x1343de442187ba))) (q (q (w 0x16a403a85fd03ca 0x108441d8035107a 0x2f8c192833901d2 0xa4c42188470412) (w 0x15f418c882905ae 0x370434f86f90246 0x441dc8dcd0f16 0x210c19887fa809b)) (q (w 0x370437c882903cb 0xa4e02682970772 0x4040ec868b0d7d 0x33141928d8d00ea) (w 0x1084104883b0256 0x157c2be8843108e 0xa5c6e0869f0df2 0xa4c41482d70346))))) (q (q (q (q (w 0x13609183b9009a 0x20f203ac2bf1079 0x9c441f84c900ba 0x1af43fd8841060e) (w 0x1af439384171b82 0x32e46e08d3f0e9a 0x210c42088470ff6 0x48e414804d0b8e)) (q (w 0x31d4289806d068d 0x134069412b8812 0xc4441d40d38246 0x34c15d8da91086) (w 0x1fec091804d0632 0x20f446b819a81a7 0x30d45ab87d50fce 0x1342af883f19ba))) (q (q (w 0x20a46e086bd0246 0x1d74069c7fb01a6 0x8c53a89588247 0x66e1ee856f1086) (w 0x7666e68761009a 0x1d441d42938246 0x2104026884705aa 0xa4c0918cb90e9a)) (q (w 0x9e203ac84105be 0x48e06788770ade 0xc6442182d5107a 0x1d741498dcd0ec2) (w 0x4e213cc04d01a6 0x1d7c3f341398836 0x20fc41e8c3501fa 0x20a413c813905aa)))) (q (q (q (w 0x13406980750eba 0x300c04b834080eb 0x1a22069c75d0062 0xf9c0208087001a) (w 0x36c411580a308ea 0x1fec28e80ff0992 0x1d0c14b80311082 0x20fc41484311a7e)) (q (w 0x34c6018097015a 0x21e3ae804d00ea 0x47410280630f55 0x69c2b084db0b1e) (w 0x4942a780ff0ade 0x21043fd841517f6 0x1c9c65c879d0e9a 0x37343b08d3f0e6e))) (q (q (w 0x20ec1d68a270252 0xc12069c4f7052e 0x194406940fd92e2 0x1fc20040d39086) (w 0x21043fd8bfb01fe 0x20fc69f8727052e 0x210c414883b01a6 0x21c0088075009a)) (q (w 0x113c0c4407f8eba 0x163c1d284430122 0x21e1ee84090ade 0xdec35d835d01c9) (w 0x1ff46608281064a 0x1fec28e817d01fe 0x1e7469a82971082 0x1a7c37c86e51972)))))) (q (q (q (q (q (w 0x289c09482091b82 0xe3c41d8087107e 0x210c4148c030412 0xa5c0268651176e) (w 0x446e6876100ea 0x76403f408780fe 0x1d414b804d05aa 0x7c07540d380fe)) (q (w 0x3ae16689b70c62 0x6641808e2f0d75 0xd5c18f80f30202 0x18d42f980eb064a) (w 0x1e7469a854b0cea 0x37343b0869f1972 0x1be41048cc50a3a 0x191445a40eb9b82))) (q (q (w 0x4c42b1411d8c82 0xc8c1ae80e50d76 0x1b9465c874d064a 0x14741048dc10df2) (w 0x1832098c37b06fe 0x4742178bbb0b46 0x3ac1bd81310202 0x211c41f8209198a)) (q (w 0x19442e388431082 0x32e43bd82970382 0x20a46e086f90dca 0x1fc0088075009a) (w 0x1fc16a80d3010e 0x1fe03a8297009a 0x11a043c227176d 0x37343b088290336)))) (q (q (q (w 0x21c20d896b0eba 0x11e026807f00ea 0x1d740f98cf9176d 0x70402682d51076) (w 0x1c9c03f8075052e 0x172023c0471a7e 0x624026c83f0992 0x2e1458488df0fce)) (q (w 0x1fec41e841301d2 0x370435e804704e2 0x1d641482d70022 0xce4208809b1079) (w 0x1d43ae820917c6 0x20a4421884105ae 0x1d60088dc10df2 0x1fe38481470255))) (q (q (w 0x21e0088b1b008d 0x21c41f851d0acd 0x1d465c874d1082 0x2104099883e80eb) (w 0x1992043c7fb01fe 0x300a069c2c915fa 0x47622a80eb8eba 0xa5a098c36d1051)) (q (w 0xf7409880310136 0x11c03a811d0afa 0x15bc674409b9082 0xe8c32283050cbe) (w 0x111c18c811d089a 0x4402380750136 0xe8a03ac04708a2 0x1fea04dcb0902e2))))) (q (q (q (q (w 0x29e420883b014e 0x15f455a809b107a 0x11c03a80111052 0x136c1148062823b) (w 0x38c51d80670ac2 0x21043fd80ff0e96 0x1e745138129052e 0xb5c6e086f91972)) (q (w 0x20a441d83ad00cf 0x194408e82971086 0x78c08ec0750022 0x4763ae811d0262) (w 0x23040708c450f79 0x20ec3fd80a7107a 0x4743ae80751052 0xc35840e1808e))) (q (q (w 0xd5c07c810102c2 0x370434f87ab0e02 0x3f43228c448263 0xeb46e687610632) (w 0xa5c4218c031076 0x11c08e875d01c2 0x53a070c0750022 0x13c66281010d2a)) (q (w 0xc945f18339083e 0x20ec16b82091b1a 0x1d3441488431082 0x1d46e086f91972) (w 0xfea07ec0e10022 0x75c1cb83990ef2 0xc3b686c30b5a 0x331411981010d2a)))) (q (q (q (w 0x68c7028be3064a 0x8246c6854d18ee 0x20ec0f28c5105ae 0x1be441488431082) (w 0x1cdc3938dc10d3e 0xc46e687611a7e 0x19442e380fd052e 0x1d407080470c02)) (q (w 0x1d8409140038022 0x20f416f83191b9a 0x1d4421884105aa 0xc1cd80e10006) (w 0x1552001c07501c2 0x23ec23181710eba 0x1d400180471612 0xc4c00140e18022))) (q (q (w 0x1d40708c51107a 0x79415485a881c3 0xc9419c8035107a 0xc64421820917c6) (w 0x370437c80470006 0x4403a8dcd0f16 0xd6070882905ae 0x1d43fd830903d5)) (q (w 0xd4023875d0006 0x384590835281c3 0xc03a8047006a 0x20fc51a8c0e806b) (w 0x3f625a845d01c3 0x20a44b5875d0325 0xc01a81c1096a 0xd40e0845d008e))))))) (q (q (q (q (q (q (w 0xbaa08ec0470006 0x3e41eb8c25093a 0x1ebc23980f30202 0x6c422e83ad18ee) (w 0x1944419882b105e 0x1d0c39b87270abe 0x3f46e687611a7e 0x12d414b8075023a)) (q (w 0x11c00180350382 0xb543ae40118022 0xa5c008845d176e 0x1d400180350382) (w 0xfc1d54003808e 0xde442340118006 0x33c201ac84b1082 0xa643ea4025804a))) (q (q (w 0x15a40b384f11a86 0x1f9a023c841004e 0xd441e80471b56 0x212c4208cb90e9a) (w 0xc01f80110ff6 0x2b0c1be40479052 0x11b429b8aae80eb 0x171c1c38953107e)) (q (w 0x212c02382d70ff6 0xfc4148dcd0f16 0x297441f40478006 0x10ac4a9867d0a2e) (w 0x1e2c42582d703aa 0x1f9c41488471b9a 0x18dc2034047808e 0xa5c2e3884109ba)))) (q (q (q (w 0x944103869281e7 0xa0c08183250eb2 0x20fc23b84bb0ae6 0xe1c4a984070c3e) (w 0x1be43c580f30c6e 0x32e46e08dcd0f3a 0x171c414884b05ae 0xa5c00180110b02)) (q (w 0x11b41434047808e 0xb5c31b8953129a 0x1e2c4148cb90f2a 0x1fec42584971b9a) (w 0x3e64208003007e 0xe1c41f828300e9 0x32e43ce80030b8e 0xe1c41f40759052))) (q (q (w 0x20f440c87d503b6 0x212c02385c700ea 0xb5c001803f0ff6 0x1d607c80479052) (w 0xd1207cc1691679 0x81c19240a18142 0x3cc42540fd8202 0x4400185811052)) (q (w 0xfc2008c04700ea 0x15e4196805b06de 0x13141d283ce808f 0x20f203ac0e90212) (w 0xc643ae8047006a 0xc01f80110ff6 0x2ffc17f832e806b 0x11c41e884109ba))))) (q (q (q (q (w 0x7e4178827e81e7 0x2a9c2d88493077a 0x1d742bc81df065e 0x1d72081c03f0ff6) (w 0xd401f87fb01e6 0xd618c80030022 0x1de43f381dd1ac1 0x212a079c99d059a)) (q (w 0x317c4454035806a 0xe8c56383c1042e 0x2b0c1e6800b0806 0x40c553849300d6) (w 0x11c01a813503be 0x15e401f87fb0eba 0xd600883190006 0x370442886f9025d))) (q (q (w 0x7fc2ce8c128213 0x4262bc81090cba 0x91460982390779 0xd6411b411d8af2) (w 0x1252091c143061e 0x3cc3f38aa701b6 0x474081883f186a 0x369403a8143027e)) (q (w 0x1a7c39b81090672 0x21046e08d3f09ba 0x7042bc88291096 0xfc3fd875d052e) (w 0xc6400180350062 0x1ac2b6403f8022 0x77c0818aa70926 0x704018803f026a)))) (q (q (q (w 0xc18c8011006a 0xd605388288023 0x864420887d1075 0x166c69f8727074a) (w 0xf642ed82a707ce 0xfe0018c870bfe 0x3c41c5895d0015 0x16545418029160e)) (q (w 0xfc2d78bf3064e 0x2a014c0030022 0x2e5c4ae83c307c6 0x100c4e7819114ca) (w 0xa60018029156a 0x13ac3118147127d 0xfe6e6878b05ae 0x18d42368c3d0cc5))) (q (q (w 0x32a430f86230672 0x370437c856f05ae 0x20a2035cdcd0f16 0x10242f08249007e) (w 0x9242ec803e80eb 0x9bc2f0403f8ade 0x1982079c00f0812 0x187c31a8b6b1a96)) (q (w 0x20a401a82d7144e 0x17fc2b780750eba 0xc0148221107a 0xd60088dcd0f16) (w 0x12e4505852b13f9 0x20ec581887d00f6 0x128c23b8841108e 0x20a416b861f0c46)))))) (q (q (q (q (q (w 0xe0c13785e107ce 0x1e2c01a839501e6 0x15bc69f8dcd0e4e 0xa4110883d0bfe) (w 0xd618c80030022 0x17545798b070a19 0x7f43258a2480eb 0x2c4c23382c70746)) (q (w 0x4401a83271876 0x4401a80750006 0x20a201ac0290006 0x100c01485e1007e) (w 0x16ec311403f806a 0x2c7c2368dcd0f16 0xd4014856f007e 0xd63ae836c8053))) (q (q (w 0x188c2368cb100d5 0x37343c582d70ade 0x1ae01481e2807f 0x1ac41480290069) (w 0x1d602f800280d7 0x1fec420851d01cd 0x78c01a882880f7 0x1fec1428412806b)) (q (w 0x20fa073c8290006 0x1e2c07e80f386d6 0xa5c6e08dcd0df2 0x426414810385ae) (w 0x16042e3812f83c6 0x4bc03541338006 0xa400185810b8e 0x35245b58d4a8053)))) (q (q (q (w 0x237c0b687e680d7 0x21041d582d70256 0x1024202800b1052 0x17c41e800f0006) (w 0x1d74043412f8006 0x4bc4148075107a 0x28447f82e280eb 0x2dc3c587fb0c46)) (q (w 0xb5c1ee856f1b9a 0x20a402f883d010f 0x1d600180750266 0x1c7438a83d310dd) (w 0x1af403c80d08143 0x2de69f87271b82 0x20f431184db0641 0x5a4288837d08da))) (q (q (w 0x30cc05080b70ff6 0x1c9c3c585170a56 0x373453087e7094a 0x20ec33f86851a7e) (w 0x16042e38841108e 0xc41482d709ee 0xb2050c1e300ea 0xb62d7871f058a)) (q (w 0xc00880750142 0x9400540758052 0x1d742028a09004b 0x1d414b8829010e) (w 0x21e0018409001e 0x83c03186d919b1 0x28ec1d783a70452 0x1fec033812901c6))))) (q (q (q (q (w 0x210414b875d144e 0x1be465c879d05ae 0xd8419440a19b82 0x27040718a3b0146) (w 0xb5c3fd88e101fe 0x30a2097cdc10df2 0x18e031822f0466 0x8042d589dd1131)) (q (w 0x1eac18f837b097a 0x136c26f80630262 0x1be43ce877b13fa 0x49469f87271b82) (w 0x36ba031ccb90e9a 0x145c2888185095a 0x171c0c5816900c6 0xa413a81fb0ca2))) (q (q (w 0x210427b80310382 0x4bc0d182d71076 0x1d414b80871052 0x18e00185810022) (w 0x53434a85f11b91 0x4641ab867514f2 0x18c4b58c190fce 0x1a7c09280a101fa)) (q (w 0x37043a6879d0df2 0x211c41d82d71972 0x160418c88291082 0x1d414b80110ca2) (w 0x21c01680870006 0xa601480030022 0x16042e38109006a 0xa601480750006)))) (q (q (q (w 0xec0da83950809 0x102447885130ada 0x39c20d80e0805b 0xb402f883d1052) (w 0xd618c80030052 0x1d72031c2270f51 0xd441480630206 0xa401685810b8e)) (q (w 0x1c22016c3190006 0x20f409780ff062a 0x1543d187e7063a 0x1af437c869f0e4e) (w 0x1fec16b8dc11a7e 0xc2c088291076 0x50201ac02d0052 0x15641f80f30202))) (q (q (w 0xfc5738cdb0015 0x16d44c2403f8956 0x187c236898d0a22 0x1a4c3ac85730c46) (w 0x92401f883d01fa 0xd941ab814d028e 0x36dc4b587e70232 0xc2c085c70632)) (q (w 0x1be441482d70052 0x37343c58dc10d3e 0x295c21c403f8022 0x10bc6a1860d0546) (w 0x1de43f381e119f2 0x1c9c3ae803f107e 0x34fc3bd86e50d3e 0x20ec16b8cb91b82)))))))) (q (q (q (q (w 0xa40018829108e 0x1bfa01ac035005a 0x1ce03986f50516 0x8f42b78d1d0e8d) (w 0x7842778ccd12d6 0xb5c03987fb0bfa 0xc64414883b0f7a 0x2bcc5128635005a)) (q (w 0x352419c856d134e 0xc2d78b0508c6 0xb601480350022 0x1fec41f84c9181d) (w 0xa5c0148829038a 0xb5c02a4029805a 0x1d7201acdcd0f16 0x16042e38035007e))) (q (q (w 0xb40148829052e 0x15b2014c0030022 0x20fa016c5af160a 0xe8a01ac8411a06) (w 0x16c0af8793073a 0xfd41f4800b0616 0x15e457f82190426 0x4b407b883c807f)) (q (w 0x210441d8d03107e 0x1fec12d80e71052 0xf6c18c80030052 0xa43fd825b01ce) (w 0x86416f40558006 0xa400188410af2 0x1ce3ae805480b7 0x7745b28b83037d)))) (q (q (q (w 0x5a41d282231866 0x136c44c85170faa 0xc5c09280230fce 0x1a140278b711c06) (w 0x211c41d81e30cfe 0x32e43a685790b8e 0x20f44208d3f0e4e 0x15402d8073008e)) (q (w 0x11e18c80030052 0x100c1d185b51441 0x27c10c8a151af6 0x15e4023813503be) (w 0xa418c80030022 0x57c0e183a2808f 0x17fc1ec40558012 0x12540fd83a100b7))) (q (q (w 0x1541fb8c9905e2 0x15e410c8aff007e 0x22e410d800a807f 0xcc1d2819116ca) (w 0x15e40ef83e1082a 0x20ec5138c030382 0x370437c87fb04b6 0xc0148031007e)) (w 0x4402382970632 0x67 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,129208052826167),(2,70730683825116388485349511),(7,14698537099),(8,136355213951031),(10,36574175471404191230189575),(11,75264524660127114785833074),(13,571996609764393329138481700911),(14,68009678249576630774390806),(15,14161666199),(16,963884131992879242),(17,129207314276466),(18,4766920920192068687593283978838049),(19,1008924524702572689),(20,129205099454519),(21,136905372401833),(22,9187564043226246807667),(24,1761313),(25,594282251514012627021051912238),(26,8265123162178386649110),(27,8523409193480704680050),(28,118211393142935),(29,1058466873409659014),(31,5050914273561038180100467171180658),(33,262474420308425731350280232983),(35,1080993115667882016),(36,132506923581645),(37,1630361895557357613),(38,8043748792318340366367),(39,193520556679200),(40,202326045237296),(41,990912328974418034),(42,5050901891439676725387322205290543),(43,1121513419297931378),(44,34760565182894980355907613),(45,72544220164518072427053103),(46,7932536850888888934426),(47,15503909071),(48,29319735037954830299922472),(49,1013423728095379489),(51,554644894597461671141515386913),(53,1121528813869957273),(55,11142761253863632003114),(60,100955857912324294663462923),(61,67707889516591770975821911),(63,5801351044659167882822575827714079),(66,23575160368203281872273414),(68,11437229051168694591495),(69,4427475311459307937816),(70,1008893188418830366),(71,4036734365806862073579492495836182953106595862),(73,338961285132419011977949706181134395883634),(75,113809185431598),(76,11437526309087280939033),(77,616566985831239838743653875827),(78,8338914727844826472562),(81,17044175241230),(82,5829819724262903169071),(83,67707446668594175959031840),(84,123709756219537),(85,307651651085891813954608257774360625143830),(88,6288255105130876414079235344564255),(89,391858252256043039),(90,123708950954017),(91,123616244079762942613258271),(92,409845160357314579),(94,109406708949023),(100,9187446923794593398934),(101,4868350301487124683407493187215514),(102,2292152473086532607195619298369550),(103,8338914727845095194738),(104,123615579906902095955222538),(105,1121528812058116210),(107,3357699280767509741582),(108,118207768846450),(110,517972787932028935),(111,58830448975883),(113,93695994163116321102151711),(114,1360118426701742121),(117,123154966364193),(120,9187564043225844105331),(124,986399382491619485),(126,11437373169107428827143),(131,7261870192064704909931283600498710),(133,3225202739603541448604307476045857),(135,4685749180932399450771056817864735),(136,132503030603822),(137,1121520566727778418),(138,8523413695980551921847),(139,4422025842050874692518251537367062),(141,41377110001514480187194548656328146975),(142,614090803705735640322612805679),(143,527426233476203905599208038538),(144,13577312604388663763017),(145,74960116183138948078551176),(146,193520556761173),(149,4766908537162942745316768503562271),(154,1058472921126355058),(155,58488486226286213858576681870402248727),(157,986401031759044747),(158,421969244703354975981790823339307602886662),(160,75259875432023017860251670),(162,1013423718766206991),(164,119854888394839),(168,114860719424477891580616733),(173,846787560677709626745616261151),(174,123324010913296564483792989),(177,27202970889757340920266758),(178,15533140412437671641110),(179,1040445321497026649),(181,1080943080708104206),(183,1080987063992246305),(186,842258351462817825),(187,118211728761036),(188,8523413693231168536710),(191,15054128497742792220704),(193,71032693923594763643371676),(195,15101231182),(198,3947868971642803986461),(200,8855495625552529277082),(202,319903810948424822068940415737287215726639),(203,26296202859673312393682958),(206,86446239810636085341716511),(207,1035891143395065898),(208,67707889642668919229775894),(210,70730462414636361049301023),(212,9187537021628080119922),(214,8782565639842110285384908540207126),(215,1288047087694594062),(217,1288046537603203086),(219,5755866086190589894703),(220,31736221446968253834412038),(221,35725335143630825470854223937457610778),(222,614086572059484578505405906976),(227,34156139364758386114945066),(228,86871620321313),(229,4169401059855831392281),(231,34155733464320174276730894),(232,114861308819568322664587309),(233,36573806509504419621928993),(239,71032915284526946693070962),(241,15034171424),(244,68009714715229411669704735),(247,123709823328401),(249,12323460956023358677071),(250,222104838832168),(257,886401642377635721902182293551),(264,1085490669391429665),(266,117655865139232),(268,1080993118353580239),(271,36558191909944769534374045653771845770),(275,1013423726216323105),(282,75264524655623515695136815),(285,63145794622822810432672123905678729263),(287,132506251894812),(288,66192267688615845080326166),(289,4766908537161725260207902129643542),(291,66193153172863779785138198),(293,132506251944093),(295,298106130938655428489103570950140201263131),(299,871543943390304453869386678278),(300,39881505382408465625774246879419555872),(301,8671010108833265868823),(303,136355549855852),(304,328070587713935261378736514046296269783071),(307,16174424142),(308,13893034119),(309,1040445319886348313),(310,282282669899700414925699801114),(313,4766938251050645703121184612245618),(317,8523328116583991533599),(318,72846414721438230353870962),(322,1040445317067300887),(324,37388837532093523933809369480591474719),(326,767586297205482418590357798943),(327,2332729673507765141262236626706454),(328,1080993118353334442),(330,8892389092256384262289),(331,704545),(336,4237569029898014253176685569937117031585546271),(345,986350994248163351),(346,8302021209459226722337),(347,8670983144970063683718),(348,4132304886632550826000),(350,1121528813869998126),(352,47834259308566),(353,1058466322848104463),(356,136903493353586),(357,113652235457531251960594505),(359,102265185034287),(361,517972784979550255),(365,8522940745992001486887),(366,17531416866987303042629638),(367,14630527008),(368,155187536750620208121331455836306624733211),(370,579423948506619551466702241823),(371,50583642456090),(372,124252666609715),(374,100617327632498),(375,102816350888050),(377,15100780560),(378,837768498751094899),(379,66528037658727),(382,1085454381278830623),(383,72846451641938078321229871),(385,916177787546131378791088799762),(386,9187577556224219463794),(390,136901614207129),(398,827030392740739663024753999903),(403,75264524660127114852950131),(405,995374690136760351),(406,1058472920454586482),(409,66194370730041238131916832),(410,43435407302687),(417,13355924648407215857675),(420,55315034689386229911437448),(422,23576710133417695275835402),(423,136905372393641),(426,284758549830683712087677796358),(431,19109822793423367188100046196108943382),(435,56829466532602900906766336955311726623),(436,968387733029568626),(448,128655343083563),(457,14020034461607534223389),(458,102266796490799),(469,376862),(472,421997657215505529257503794614824891318303),(475,30830486416546749686562822),(477,9187564045425672339503),(479,10604445729),(483,1121528813870399535),(484,113809922727967),(486,8670987639222432776239),(487,8523413684433464639535),(493,927828387811295254),(494,8670987648569691291695),(495,8855473083357954695207),(498,4169446078257771700255),(503,8523413693780991590447),(505,8486470640196463542319),(507,71032915243979706371031154),(508,71032952232041246001872943),(511,118211392774279),(517,16644522142),(518,16644522030),(520,616559126115843452928707149862),(527,616549754395036704839307771942),(529,129207784546474),(535,131951059410991),(543,13288783958),(549,963870377963151374),(556,15101231249),(558,132506251952285),(579,120410819158130),(581,117112149532786),(582,120410953375858),(585,120410684416114),(602,132506252435616),(603,436892599731879950),(610,1540279456911376406),(611,1540278906820018198),(612,119859249930267),(628,240187269024894923367306575878),(640,1558296054712647706),(641,1558296054712582170),(642,1558295504352788506),(644,28110587807869520008265734),(674,1396198901371297830),(675,66526963785815),(677,63778184716348),(681,846816880043695580120248672326),(682,8043708259925788590112),(683,1013428127551111282),(684,8486430102296889712670),(686,355810211233259542),(689,193520556802136),(700,129208120270962),(702,15436898419),(703,15705333875),(725,36271648864101102147436584),(731,62129588420650),(732,66526963752992),(741,517973337956999210),(770,1657386792527667271),(771,1657386792527921200),(775,195611150781955346336275677201),(789,9187564043223831101620),(791,134155586650226),(792,134154512908402),(793,124258908258418),(802,136905641074802),(814,66527433523256),(824,208914994790460),(826,208914457788476),(828,8523391177982414659698),(833,86743637538542289527496718),(834,62128917250080),(836,8486466158039661658246),(839,213308745809960),(840,34456525915544702910005266),(841,222652312666118),(842,224851335921670),(843,224853617901608),(845,11585609222867453886511),(846,3514655),(847,3547451),(848,15101231311),(861,4427475311459307946008),(862,3547423),(866,3318049),(869,220455571390504),(873,3285347),(880,463901001343385614),(882,3547439),(883,1918682085339255078928),(886,1666430276136091730),(889,3449143),(891,1292563332980850710),(892,3547447),(893,1053963273782313099),(900,10551929453568162258970),(901,3318099),(904,222657614946376),(906,224306009833544),(909,1085491215857999887),(914,1585329197751664672),(915,3514703),(923,3514711),(929,3514715),(933,396364600662482975),(937,1058466323049701515),(939,32342160285471894479003679),(942,1302574),(944,3449191),(945,109411956121219791879364655),(946,9187577553474702426318),(952,3416427),(953,3481963),(959,7584178224),(960,7584178280),(964,3416435),(965,3449203),(968,36272091640008665385730100),(975,66528171753532),(976,856757880895007686586643243027),(977,1414162721943052317),(979,3383659),(980,102265185861665),(982,1017933926738837618),(991,927828394320977935),(999,83566574952471),(1000,963870386419859479),(1001,7896044216647773003834),(1003,1017931725836279922),(1017,1657386792527921249),(1029,544988887333396512),(1037,569514684466311517818929283094),(1060,1121525515335147634),(1065,8043744286519219970071),(1067,481918149437308975),(1072,9150593986729276547159),(1084,123709756276881),(1088,409868250168680467),(1089,128658296430691),(1090,11142342353119804121105),(1093,1058473471284658290),(1098,86871888822305),(1103,86441553801710807428620317),(1104,9187564043225575850098),(1106,3099395317540793450536),(1107,517972787932479526),(1108,3481959),(1110,544999334170386520),(1114,14228775057),(1117,11142297321521979711530),(1119,63779258458189),(1122,11142315338119512449038),(1123,842271545871089778),(1124,18943669410329915171187442776304508942),(1128,1499182),(1131,88521223381088),(1133,3481935),(1134,66526963761184),(1135,436881602803654685),(1136,113260301246479),(1142,15101190160),(1145,1121530463741853896),(1146,3481903),(1149,16175079636),(1153,3449175),(1154,118211795673235),(1158,9150593984536427307062),(1160,3416445),(1161,213310893555784),(1168,3416411),(1169,1504330933032574990),(1172,2914900833214291722257),(1173,436899197472727065),(1174,13208413754460270542886),(1175,8633787858466026315806),(1178,3481969),(1179,124259646742642),(1181,15100780689),(1187,120410952876146),(1188,1918659564040838266886),(1189,32340684347767820887670790),(1192,11142315338119445266446),(1193,1666398390298755122),(1194,16174973135),(1196,13208332681418425950255),(1198,129207784136843),(1202,986406529451647123),(1204,103367622153040725921095702),(1205,12483526717),(1207,34457559077345613054541842),(1209,1058466323049865370),(1210,62129588371516),(1211,886440332763668364233016238127),(1218,123709890977992),(1220,12618117929805699014681),(1228,7933045821426375999626),(1229,14228750535),(1230,124259109585010),(1231,1017933926604423282),(1237,1302582),(1238,8486430115495793778730),(1244,481935743771099215),(1251,1630365194696540234),(1256,86441553765684210439544854),(1259,1558298803491651610),(1261,32039412254177976394006534),(1262,202317723664461),(1263,53332488683552),(1269,26391433527334),(1270,1121528813870293106),(1271,129206173646947),(1274,3579078225698459222047),(1275,1058459725509836934),(1277,14430126215),(1278,508960090381549647),(1279,136905573720217),(1281,968389382498762887),(1282,481935193209544730),(1284,123155906789409),(1287,13208413754460270772294),(1290,136904701657257),(1292,1121523315976364201),(1293,1121520564311597170),(1296,1044962122311319758),(1298,136905574195431),(1299,123155906756641),(1303,12617969311018801094687),(1304,8670983144970466771151),(1306,119857236893723),(1307,891425031574052344718489616454),(1308,27506272503543844001349638),(1309,11437373169657520209951),(1310,9003002017000365203609),(1316,63779258589276),(1318,1058470170803470504),(1328,6510313504),(1332,1080993118353457354),(1336,1666466567536140370),(1337,297137346941367964621597106216),(1341,1657386792460812385),(1342,136905372278937),(1345,75264524642109967228846195),(1348,1558295504352436253),(1355,14020070494803673833564),(1358,14020070494798304485403),(1362,127008022667399),(1363,9150643533480191475826),(1370,1085496717980950733),(1371,10551893420373096783894),(1372,986406530055225478),(1374,198465338834984),(1380,71335294367430789385797746),(1382,118207768879242),(1387,1017933924591100018),(1389,8671005660219421368459),(1394,121510733349021),(1401,1121528813870276723),(1403,1058466323184050376),(1404,1531950),(1407,1121523315976560841),(1408,127008022913159),(1409,1504255607157899278),(1411,1121528813870358643),(1412,136905372541043),(1413,4543799557154074705592787447980093),(1417,16711753843),(1420,10551749296938616569873),(1421,9187564045424867795058),(1422,10551803340134145040398),(1438,986399382491603098),(1439,1666395090622799925),(1440,981902930159935603),(1441,13208413748962376736809),(1442,10551929453568162258958),(1446,1121520566325100658),(1447,1121520566459342962),(1448,109412029935226482185691215),(1453,113812741644303),(1458,1058472919313989746),(1459,136901345615986),(1461,136904701190297),(1462,517963990832963606),(1464,12987016787981905813536),(1473,116009685147786),(1474,118211392749703),(1483,120960977551507),(1487,66526963794007),(1498,1711431637256331309),(1499,86871888511009),(1500,1017933926738862194),(1504,6789122481387425939603),(1511,986402131404865678),(1514,1666447868322136114),(1515,6368825186185023938097789209231366),(1521,11437499272096421175334),(1523,127008023109782),(1527,8080637785666051260531),(1529,1121528813870399654),(1530,1414162722278776874),(1531,123708950970525),(1533,1504258906229694478),(1534,12987052816778052313120),(1535,119853277708320),(1537,123155906691105),(1538,63779258589244),(1544,355810211233259546),(1545,1058473471284396146),(1546,127008760971335),(1548,10469777501),(1550,224308023312483),(1552,1013430323286081569),(1555,8634112154473641828406),(1559,72544220164525770350887084),(1560,130304208887976),(1564,16175079625),(1565,1121528814205984944),(1569,12765628834750780792858),(1570,16174973073),(1571,990912328639144093),(1573,13355929156955920621615),(1576,126458200178759),(1582,17594266599438),(1585,131955691208848),(1587,123709756276893),(1589,15772262570),(1591,7600878300365559554063),(1594,1058466322848104590),(1595,108202698242195238399959087),(1598,1630365194696540202),(1603,1080993118353195178),(1608,134704335847539),(1609,1116992770998689846),(1610,1099002568590942322),(1612,8338910223695174844530),(1613,990912328102273181),(1614,103367622207080622914215958),(1622,12765664862997775466522),(1624,14430126103),(1626,15033139232),(1628,413),(1629,7896044219949998620695),(1631,100949106358957323512569887),(1632,11437373169657520111647),(1634,11437373171306787553299),(1641,13355951674954057474095),(1643,1080993118353178669),(1644,224306882388040),(1646,3357573164031870754841),(1650,1842038771873669164),(1658,1751932692720738310),(1660,123705796829329),(1662,1121528813870391410),(1663,1751930493697449994),(1666,1053968764427460658),(1667,1121528813869736050),(1669,13872496542763753201720),(1670,136905372786805),(1671,891425031574052344718489354278),(1672,1121523314298642585),(1673,11437526291494759424041),(1674,6288294709540321106910483858055195),(1676,111834272426527470155358258),(1680,1823983689688825871),(1683,111829881547431942942285874),(1685,1010267275345448851108805279782),(1689,108202661326189092844003375),(1690,416),(1691,123705595469969),(1693,86445796845599329597259807),(1694,136901345615989),(1695,428),(1697,113259361722383),(1700,136905372786872),(1702,517976086736068650),(1709,63779392733266),(1712,7859141725703172726934),(1716,2434154103344120398951144307089448),(1717,1121528813870047385),(1719,108203104088588605979025455),(1721,83569393541151),(1723,1008926173901881374),(1725,9187537018878160076914),(1726,8117414155483744403483),(1727,481918149437284378),(1730,11142761248908380553254),(1732,1058470170803527819),(1733,14905478146905801613352),(1734,3800385095994014294027),(1735,10551893420373029634070),(1736,8634112154473709068347),(1737,108207494967663784778072111),(1738,4243233054552609906714),(1742,1504261105521385486),(1743,16174931984),(1745,10551893411576601034759),(1746,136351656902713),(1748,17594266632214),(1752,12765561280206010277919),(1754,463901001410535438),(1757,132506251927705),(1760,432),(1761,183632065585166),(1764,1837521980254511180),(1765,6510280736),(1766,420),(1768,100061396852759),(1769,123155503128607),(1770,58830449360938),(1771,3506289),(1777,14508844000472858901004305),(1778,26297162157928485549760526),(1779,463919145969901590),(1780,1657447815758831720),(1786,85214298890262),(1787,123708950945945),(1788,8855495628300300992587),(1792,136904768413849),(1794,12618009843414642122777),(1796,64328745885728),(1799,121504155836503),(1804,4169428061659701960721),(1807,424),(1811,1053962166820683855),(1812,1657456613932228655),(1815,1612345298024603689),(1816,211686776753012753),(1818,91277847448039477437923375),(1821,968391028141801606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275c4fe84db1471 0x132428e8db11b46 0x1af43a18033107e 0x21044238dc11a7e) (w 0xfc41d8829052e 0xc6400880470062 0xa400187fb04b6 0x1d7415a40338eba)) (q (w 0x11c0e08033026a 0x642019c0030052 0x16a039c40f02f6 0xe8c2da83f903ee) (w 0x77c03983cd0806 0x7ec617405b8af2 0x326424a82f10742 0x652039c57907ee))) (q (q (w 0x15e403980070012 0x2402d83948013 0x11c018803f0066 0xa418c80030022) (w 0x124322899a8013 0x242d783051116 0xc00880290af2 0xf1401c40038632)) (q (w 0x5b428a4009970a 0x237c4e387e707ce 0x21041d588451106 0x2ae400588470023) (w 0x1dc4004882905ae 0x2600780031a6a 0x211c4418bd50021 0x3c69a87710016)))) (q (q (q (w 0x466e6878b05ae 0x33d431e82290d1d 0x12c38480e31476 0xeac42288831b22) (w 0x370437c86bd0632 0xa616b8d350ee2 0x20a4014800d0021 0x260018009107a)) (q (w 0x179c05b815d16e1 0x211c41d87fb108a 0x1dec3a688431082 0xc00488291972) (w 0x21140dd8d188013 0x1e2c42188470992 0x2416b80031b9a 0x28ea004c7fb1052))) (q (q (w 0x370437c80e30116 0x18f43fd82d7052e 0x34d43b886370096 0x37343c585710c3e) (w 0x20a4513812905ae 0xc00488451086 0x1f3c6fa40098eba 0x11b46fb85370a1e)) (q (w 0x1e8c31183e70fce 0xeac4228883138e 0x1e2c6e0869f108e 0xc69a87711b9a) (w 0x3641482d70012 0x34438a85a10f01 0x271c1a1863b07d6 0x1fec42288831b22))))) (q (q (q (q (w 0xc6442188471076 0x20a40018d350ee2 0x23ca006c75d001a 0x349c31a883d1682) (w 0x211444180010c3e 0x1e2c42187fb107e 0x343ae80031b9a 0x2292008c82905ae)) (q (w 0x283c5a186390752 0x11b425187651096 0x188c31a85eb0bd2 0x220c6c88e271a32) (w 0x210c423883b108a 0x1e2c16b87610632 0x20a400680031b9a 0x1d7405a400d8022))) (q (q (w 0x8b410689488023 0x18f4453858908ee 0x314402583430c46 0x20ec42288831b22) (w 0x1dc43b083191086 0x37343c582d71a6a 0x20a400480110053 0xc0068031052e)) (q (w 0x38d43018c4a8013 0x211c42288831b26 0x1b9441483191086 0x1dc46e687611b82) (w 0x2600480031a6a 0x1c240ab80130279 0x3607180ff168a 0x3362009c0e90281)))) (q (q (q (w 0x2dc403c80d107ae 0x17c41d87f30e4a 0x32e43bd874d1082 0x34fc3938dc10d7a) (w 0xc7441d4033908e 0x1f9c41e803300be 0x1fec2f387a3001a 0x242c08847108a)) (q (w 0x370434f86f90d7a 0x20a416b8d3f0e4e 0x19a006c75d0006 0x38c32881ff182a) (w 0xa5c2bf87fb0002 0xce0018dc10df2 0xe600688290012 0x89c510859d0f01))) (q (q (w 0xc442388450f52 0x34004857f0072 0x1fea004c75d0006 0x20a4423884507ca) (w 0x2372006c0030012 0xac4030403982ce 0x20f43bf804f0e4a 0x1d344208e29004e)) (q (w 0x1a6c0068cb90ef6 0xdfc1698dc10d3e 0x211442382d710ae 0x9e00480031052) (w 0x13f4236850f107d 0x51c54b89530a2e 0x33e4714403f87ce 0x1a6c01381e1008f)))))) (q (q (q (q (q (w 0x1a7c65c877b108a 0x3400180091b82 0x2f3a013c82905ae 0x1b140eb4049812a) (w 0x29cc0fa805b9c0a 0x1dfc1f581250462 0x179c14b883b0fe6 0x18671480ad108e)) (q (w 0x1240df8013107d 0x1d347148061012a 0x34fc39b8cb90ef6 0xf9c0d182970382) (w 0x11c42040139096 0xdfc2e8803f0026 0xb4c2f3869b028e 0x94c6ca8857031a))) (q (q (w 0x211c422800d05ae 0x32e43ce877b1052 0x37343c58dc10d3e 0xc0048d350ee2) (w 0x190a004c0270382 0x3652489df094e 0x211c42182f71095 0x212a009c003108a)) (q (w 0x211400985810476 0x1dec3ce8771108e 0x242068cb91a6a 0x132009c0031052) (w 0x93c01a4027819e 0x9c41e80ff0e12 0x211c00488290632 0x210c2bd8841108a)))) (q (q (q (w 0xeac0018dc10d7a 0x20a41428034807f 0xd8c0444035807e 0xf426d833304ae) (w 0x2d146e5814702a6 0x17c41e80ff0e12 0x21144238829006a 0x32e43a6803f1082)) (q (w 0xc6e086f90d7a 0x149c1eb8714806b 0x2dc453d804f016e 0x20a401a883b0d0a) (w 0x1d344208845108e 0xeac0018cb90ef6 0xdec1bf86e6806b 0x1e043bf89750b46))) (q (q (w 0x2d3445a403f8ac2 0x314460180030af6 0xfc3a58a2f08da 0x20a400481a3039a) (w 0x210442288470026 0xc469f8737052e 0xeac4218003006a 0x14e42438a3c807f)) (q (w 0x9ea024c8b50c8a 0xdec221879109b6 0x292423783e707da 0x14746d889d712ea) (w 0x25c024883f0992 0xa5c00986510012 0xe4c3f38d3f0e86 0x21144148cb90f3a))))) (q (q (q (q (w 0x35cc01f88470006 0xd40d18c031082 0xdec1bf85aa809b 0xa5c2b084db12ea) (w 0x158c2958a7280c3 0x49411880610e96 0x13441d877f14f6 0x211c00986511052)) (q (w 0x1d3414b8841108a 0xc01a8cb90ef6 0xd61d5803f0b02 0x1b2c388878f0019) (w 0x2fd415882af03ea 0x1dec34f81c70242 0x210c65c8dc10b6e 0x210400986510012))) (q (q (w 0xd412988470bce 0xfe00188451052 0x1c4441f83d101f1 0xf9c3c7800d0a3a) (w 0x17443ac86d30fce 0x1fec2ba839317ea 0x16dc3ce869f0ee2 0x32e46e08d3507ca)) (q (w 0xfc2c082530bce 0x4c32888290012 0x21040018845108e 0xecc02d400d806a) (w 0xac4157894903ea 0x1b840e38cc50082 0x370437c82970412 0x158a009cd3f0e6e)))) (q (q (q (w 0x137c70286050e22 0x15d43ac86c503ae 0x2fd42e880ad0026 0x1cdc3b88e290726) (w 0x1d343bd879d0d3e 0x34fc69a83e50b6e 0x3414b8cb91b82 0x21042f3803504a6)) (q (w 0x20a40048847108a 0xb6c4c4400d8006 0xa840a8883e8027 0x211c41480090fce) (w 0x1af465c879d108a 0x34fc3a18dc10d3e 0x319c2aa40358006 0xd449d88d71bee))) (q (q (w 0x342af875d0756 0x7b40f98186807f 0x33c633899f107a 0x33746d4883f028e) (w 0xc643fd80350f9e 0x1c9c00688290012 0x1f54001857b1a7e 0x1a82026c03f0eba)) (q (w 0x23c288883b090e 0x36a441f81470a6e 0x20a401a87cf19ba 0x340048845108e) (w 0x1f540018d350ee2 0x1342c0803f0756 0x301201fc2cf006b 0x33e44b5869b05d2))))))) (q (q (q (q (q (q (w 0x334c2b78e2903ce 0x344148847108a 0x32e43bd8009007e 0x34d43b88dc10d3e) (w 0x19d201ac003006a 0xa242b6837b0a2e 0x20ec67c85e718c6 0xa5c0e088450ff6)) (q (w 0x34d448880b5108e 0x344148009176e 0x263ae8003006a 0x1f9c6bf818f12e9) (w 0x32e43bd804712d6 0x344148847108a 0xc00480350382 0x92c02c87e68013))) (q (q (w 0x366e086f917c6 0x341201acabd0b59 0xb5c01fc84b0c6e 0xa32023c0031052) (w 0x54c23d404d85ae 0x3bc66e870b1b52 0x38bc35d83b103ea 0x12c311846d009a)) (q (w 0x220c3fd863b0c7a 0x1af44228d051086 0x1dc43b08dc10df2 0x1e2c16b86511a6a) (w 0x20a4026c75d1b9a 0x312a023c0470006 0x341444188570cd2 0xb5c69a8771108a)))) (q (q (q (w 0x11c02dc82900b3 0x115401440478006 0xc4004875d1806 0x20a40018047052e) (w 0x11e001882900b2 0x18d43b280291079 0x132014c3191b22 0xfc23680290022)) (q (w 0x20a444182d70c46 0xc6e6878b008e 0x44001805a8023 0x51c4cf89548023) (w 0x29c4fa8709107e 0x21043fd8027107a 0x442bd80090632 0x20a40018dc10d7a))) (q (q (w 0xa62288008804f 0xb9427b82b30155 0x210c3fd80291076 0x44001857b0632) (w 0x6f2013c75d004e 0xc008857b0632 0x6e201fc84105be 0x20ec6c68c770102)) (q (w 0x20f4662811312aa 0x15ec18c80cf03a2 0x1d8437c8cb90f3a 0x38d469a87711b9a) (w 0x1a7c5fa82090dca 0x211412986e11b82 0x9c00188431052 0xfc16f80110012))))) (q (q (q (q (w 0x118c6a1403f9082 0x25ac51a8d7e808f 0xfc2288046809b 0x211442182530dc2) (w 0x9c41480030012 0x13141d98084804f 0x215c01e831b12d2 0x33140e980af1afe)) (q (w 0x42c26e8bf50dc2 0x1fec1298e350412 0x1b94000840d1096 0x1cdc6e0869f0df2) (w 0xc42282971a7e 0x21044218829004e 0x20fc0898c44807b 0x31446f385610eae))) (q (q (w 0x1fec22a80ff1076 0xa5c018857b1806 0x1d744208843108a 0x2441480270006) (w 0x252201ec011007a 0x31dc040823103a2 0x1ef422a883b1b1a 0x2fd43708cc5015e)) (q (w 0xf41298e350412 0x4400488291086 0x1be43728cb90f3a 0x37343b08dc10d3e) (w 0x211414b8d350ee2 0x2eda01ec0270006 0x44004875d08ba 0x4601e80270382)))) (q (q (q (w 0x211422e84b50099 0x4400180091052 0x4601381c1007a 0x20ea013c11312a9) (w 0x2ed434b817f0072 0x4416b86371a26 0x1be465c879d0e9a 0x370434f825317ea)) (q (w 0xe4008403d9052 0x251c10085448073 0x74441e869719ca 0x1dc437c879d0b72) (w 0x1a7c1298bf51a6a 0x32e43a6817f1b82 0x25bc0628c42807f 0x147427384dd1372))) (q (q (w 0x2ff401f883f17fe 0xf401c883b009e 0x34fc3a18cb90e9a 0x36ec34d40399052) (w 0xc6400682d71b4a 0x1fec41480090006 0x92c0db400d8002 0xa441d827d107e)) (q (w 0xe44208c39001a 0x441487fb1096 0x244228dc10d3e 0x2e7a01cc40d0006) (w 0x252402285d10cda 0x215c68980fd176a 0xb5c31b8953018a 0x1be465c879d1b2a)))))) (q (q (q (q (q (w 0x34d43b88dcd0f16 0x1034422825317ea 0x20a40018dc10d3e 0xe414b884b1082) (w 0x197411889ea807b 0x2e7a01fc33d0402 0x4c04c40478a5e 0x1cdc6e086f9067e)) (q (w 0x30746ea40139a7e 0x144c0e883e70d2e 0x2e7c41f851702d2 0xfc02387e70a8e) (w 0x160442084dd007a 0x1dc465c879d0022 0x1fec01c82971a6a 0x94c5fa884b0002))) (q (q (w 0x370434f840d108a 0x4a000c8290006 0x6dc6dd87d509ca 0xa441d827d107e) (w 0x212c0008c39001a 0x1a7c0088829108a 0xa5c00180091b82 0x3522000c40d0072)) (q (w 0x7fc5f1800d8672 0x1be4009c57f17e6 0x343433840299b82 0x32e43ce8c3b0bca) (w 0x4442aa4039857a 0x17c450875d0126 0x441480290632 0xa600180090022)))) (q (q (q (w 0x1d743fd800d0161 0x401c8029107a 0x370437c86bd0022 0xca006c0091052) (w 0x3441480110eba 0xa468380ea8053 0x40088009001a 0x340098cfc801b)) (q (w 0x370437c80110002 0x3600180091052 0x29842b18dc9052d 0x81c34b8bd70cda) (w 0x231414f80410402 0x30ec67e82ab1082 0x312c6ea85e50bda 0x15bc2bf8bf50096))) (q (q (w 0x1dc4006823504a6 0x34d43a686e50d3e 0x20a44228cb91b82 0x4400180090632) (w 0x27d441e40018002 0x20a441f84c900ba 0x2600088168007 0x22006c0031081)) (q (w 0x24141d1401191a2 0x122c02b40139612 0x241c8840a8053 0xe600089aa8067) (w 0x1fea01ec3950021 0x15f41ee803f801a 0x10942a440478022 0x124c014897302da))))) (q (q (q (q (w 0x3c01d800b05da 0x11c01f803304d2 0x43c41f4029807a 0xf441487fb1082) (w 0xec28b8cb4808f 0xa201dc03d04d2 0x293201dc03b008e 0x2bfc50d805513ee)) (q (w 0xa401d85791432 0xcc01e82690022 0x1fec0f4883e8053 0x60a01dc8290022) (w 0xf4134803b056e 0x358445a40298052 0x2b6c01dc00b020a 0x282401881c104d2))) (q (q (w 0x12e51383511806 0x2824134800f0049 0x1ec14b4025807a 0xa4012804d907e) (w 0x154139800a809f 0x13c2bc8a1915fe 0x9a4008804b004a 0xa40188033007a)) (q (w 0x3532012c02900c6 0x9442188450702 0x2a014c8470022 0x15ec134800f15ae) (w 0x2114264826c8097 0x13e00880011052 0xa4012803d0096 0x2b945cb40298ff6)))) (q (q (q (w 0xe4c2e887e707ce 0x45400780210bce 0xf42bf804715fe 0x211442388290052) (w 0x24443b888410702 0xcc00880251a6a 0x2b5c2b785b68043 0x84027800f0016)) (q (w 0x2114423803d04d2 0x1fec00880250702 0x211c0d280108043 0x863fd8021004a) (w 0x704134800f0075 0x9651383511806 0xcc012804d0041 0x96010803d0792))) (q (q (w 0xd4460182c91169 0xf40198021144e 0x841e48227004a 0xf7400640218ff6) (w 0x1a22012c57d0022 0x115422380a50026 0x67c00583e704d2 0x2114129800f04d2)) (q (w 0xcc010803d1052 0x360068011004a 0x2544009c0711b3d 0x37043728011108a) (w 0x20a42bf8bf303fe 0x8400683270066 0x1f4c08b40258066 0xa641e88311976)))))))) (q (q (q (q (q (q (q (w 0xa42188261107d 0xf400880251ad6 0xcc010800d00be 0x8458d8032801b) (w 0x9a012c00d007e 0x34012804f0af6 0x2552012c0330042 0xbb424986310c8a)) (q (w 0x13c134800f0016 0x8401283bb007a 0x1fec00680110066 0x82006c02108a2) (w 0x34031800d0422 0xe9421f400d8072 0xf6c19a81cf01d2 0x34470883b0ff6))) (q (q (w 0xe400888471082 0x1efc0b5883a8043 0x24ec012c00d0022 0x2c743f340218042) (w 0x3441487fb11c2 0x4469f869d0042 0x20a40ce87fa8043 0x4469f869d001a)) (q (w 0x241c88020804f 0x20fc46488448043 0x441487fb11c2 0xcd43fd4029801a) (w 0xeb4008800d1076 0x8414b883b1086 0x12bc22c403b801a 0x33e444a89ff03de)))) (q (q (q (w 0x51c1f38bee807b 0x27446c78b03107e 0xc43fd884111c2 0xfe414800d1076) (w 0x5e419b856f0dd9 0x36141248c6a808f 0x20fc239804703fe 0x7046b083a30276)) (q (w 0x23d400883510062 0xa5c6e6878b1c3e 0x440b8d11001a 0x282451380330076) (w 0x3a401f40478042 0x236c008800b008e 0x8469f869d1c3e 0xfc0828bc0807f))) (q (q (w 0x205c1a88a090382 0x8451380330002 0xcdc1a482f4807f 0x1c10e810d005e) (w 0x1e00088170382 0x15fc129806f0b35 0x1c1e5803f108a 0xc470f88f51a22)) (q (w 0x20a450480250076 0x205c5138351001a 0x4401980010042 0x2b24132821e800f) (w 0x108c50c8c3103fa 0x340d485791092 0xfe00088170382 0x7fc2cc859d1bd1))))) (q (q (q (q (w 0x1e9c372877b1b0a 0x2114129800d0eee 0x4ec00540479052 0x1d8c2b7883f15ae) (w 0xc41e5804719a6 0x3441d8001102e 0x8442288291412 0x4340178142808f)) (q (w 0xe8c034803f008e 0x440038d110592 0x7045138a0906a2 0x211c01d8001102e) (w 0xf401280210066 0x205c01981c1004a 0x1e01c80010042 0xd4401583f30191))) (q (q (w 0x845fd883c8043 0x157470f80e911b6 0x205c4708843000e 0x4400680011076) (w 0x13a46e540218816 0x304425b80ed02ae 0x210441d882907b6 0x843ea800d11c2)) (q (w 0x120447d40258022 0x3a42678027000e 0x940068011003a 0x1a740068d3a803b) (w 0x74012c83d1a7e 0x763fd80210022 0x3044001814701e1 0x2104006883b000e)))) (q (q (q (w 0xe205801d0022 0x1c00680170051 0x205c420811b0b02 0x400180111076) (w 0x742058007001a 0x1946be89288007 0x7c4005862b074a 0xd2c0fe84cb0f7a)) (q (w 0x2bcc23189050966 0x23ec6a48a25069e 0x38045838b010ada 0x1c00180090b5e) (w 0x102c00e800d1076 0x247008011004a 0x102c003801d0b5e 0x74205800319fa))) (q (q (w 0x210a001c7fb000e 0xa5c69f872717f6 0x44001883b0106 0x289a004c7fb001a) (w 0x400188171ad6 0xb420580070012 0x2420580030382 0xbf43fd4009800e)) (q (w 0x116c069400d800e 0x2edc22e8a2706a2 0x2400088170382 0x102c001800d000e) (w 0x32743ea40018072 0xd6c0004003907e 0x261318000800f 0x2006c8c70001)))))) (q (q (q (q (q (w 0x5cc00040118302 0x761ba8000802f 0x2010c00704b9 0x2be400040258712) (w 0xa61c68000804f 0x2015c3710001 0xbbc000402d86e6 0xce1c28000805f)) (q (w 0x201ccc470001 0x1c0b1403b8ea6 0xfe14a8000807b 0x2023c1750001) (w 0x3624000404b9936 0x13e0038690809b 0xb7202ac7d70001 0x25940004057800e))) (q (q (w 0x10e00380428003 0xb8202cc0070359 0x309c3114007800e 0x16e07a80bf0182) (w 0x123404e89fb0015 0x193c49b86fa80c3 0x2ee464a848d00c2 0x309c649861c80c3)) (q (w 0x1d0c656885280c7 0x19641e8d3f1b52 0x33fc1a68769146d 0x20ec0ad884280cf) (w 0x15b2034c84b102e 0x2edc0e0893b0656 0x1ce32288f280df 0x20ec41f8a050fcd)))) (q (q (q (w 0x440054075908a 0x243423980b28023 0x1cdc41e855310c2 0x227c41f40799a7e) (w 0x31f4422407b902e 0x1d40a5883e8103 0x1b8203ac7fb0fce 0x210c40b89ad0586)) (q (w 0x379440b4085804e 0x20f44708c510ff6 0x137407f8164810f 0x22641e884b102e) (w 0x9c2be82191359 0xd3405c89488117 0x22b468583d30676 0x5403b892d055e))) (q (q (w 0x1b8410488bb0c6e 0x210c4258817107e 0x22a447a8cb90f2a 0x26b421888471c3e) (w 0x23b442040158ff6 0x37343fd8089110a 0xc40138e1f11ea 0x544238027135a)) (q (w 0x240fe82250116 0x210a045c249004e 0x22c42288471a9a 0x10c0d7408b8492) (w 0x17742f2825e8087 0x10e0218c5c811f 0x22e045857d011d 0x212c40b82031089))))) (q (q (q (q (w 0x211c70f88a91086 0x72045c0270116 0x1044032408f8522 0xb4418f8d150672) (w 0x27ac15882af03ea 0x37343798e1f11ea 0x335c01040658412 0x348436e80650492)) (q (w 0x20fc53483e71102 0x238403b82190892 0x210c70c80430f7a 0x34fc34e85c70afa) (w 0x1963fd88170043 0x2d44168872f0605 0x3fc1a6894b0d2a 0x9541af805b01f6))) (q (q (w 0x353445385a10b46 0x21146c988830412 0x24e70f88a91086 0x34d43c48771102e) (w 0x9c42380650ff6 0x34846c540658116 0x23d437089eb01ca 0x23a045c2091c3e)) (q (w 0xb64168808b0492 0x8246608325059a 0x3734379857d1086 0x9c40b829701fe) (w 0xd52045c8470ff6 0x229c2d183250766 0x21146c982091a9a 0x9c047c0ff1086)))) (q (q (q (w 0x387c4548817052e 0x22c3fd8dcd0de6 0x10a032c065108e 0x4c021cd3f0d3a) (w 0x19447080270b8e 0x210c01385c70086 0x25640b80138ff6 0x25e168833b063d)) (q (w 0x15c43498b4303e9 0x16c07d8255049a 0x22a462e86e10086 0x82404b878b1c3e) (w 0x34aa04bcdcd0de6 0x3ec11882550d2a 0x31746da86e100b6 0x8242c58dcd0f16))) (q (q (w 0x238202dce1f1152 0x27603880999b3e 0x9c421884b012e 0x17bc0208948812f) (w 0x1b842e58dd501ba 0x25e04b87fa8083 0x1e7c338841d0a11 0x27e063805705f6)) (q (w 0x27c1058019114d 0x1a7462e81af01be 0x1e2c30f879d1a7e 0x387c45482cb1b9a) (w 0x1e7a00cccb90f2a 0x1a5440f82fb19b2 0x1dc637845100ae 0xb2c063801900fa))))))) (q (q (q (q (q (q (w 0x209c64988230c3e 0x20843fb8063184e 0x1e54454878b012e 0x25465c8e1f1b9a) (w 0x107a00cc065004e 0xc7c192833901fe 0x9c6e686f30412 0xed41198cc080af)) (q (w 0x25642c58d0f07aa 0x11543e240638412 0x2560418071109a 0x16e021857100b5) (w 0x18c2b884550f8d 0x348434a876b0e2e 0x1944300805705b2 0x37343798e1f1152))) (q (q (w 0x1c403b808300fa 0x252c0204057804e 0xc9406182f91c5e 0xf540338da90646) (w 0x213c2b88d6f114e 0x1f4041807700ae 0x1944300820900b6 0x37343798e1f1152)) (q (w 0x32444bb4041804e 0x2d14074883d099e 0x22a469f869d18ba 0x10404a80271c3e) (w 0x93401a4041804e 0xd66da86e10462 0x3824288846d1ab5 0x200c04685cd0a72)))) (q (q (q (w 0x110c38d83e71aee 0x9c70f877312aa 0x1b4402892f100e 0x1c6c04d8d7680af) (w 0x1efc2ac883d08b6 0xf5459f803500ae 0x24bc6b78959074a 0x1e2c0208805100e)) (q (w 0x4c70f8dcd1152 0x643288601004e 0xae2009c81700ca 0x36d4370822f04ee) (w 0x6404182668033 0xc8c30082fd015a 0x3734379832505a2 0x9c104829701fe))) (q (q (w 0x1940098019902e 0x6442140139086 0x4e00987fa8033 0x211a01ac1fb190d) (w 0x10610089eb0562 0x92401380850029 0x562be8013006a 0x10400a8021108d)) (q (w 0x4c2be80350492 0x4e40b87fb004e 0x24a00ac3d50699 0x387c6e6878b0ee6) (w 0x4c40b87fb108e 0x2640134013804e 0x210c02180710026 0x205c3fd80270b8e))))) (q (q (q (q (w 0x180404e805a8043 0x4c04b86510ff6 0x205c01388430042 0x663fd80190027) (w 0x8600c808b0025 0x1bcc70f88a9011d 0x4c40b82971b9a 0x211c3fd80270042)) (q (w 0x41c26340138032 0xffc71d81768033 0x25743de87d50892 0x20f46d480ef1632) (w 0x51c69f869d0e12 0x15f40d788e1004e 0x34fc34e8013028e 0x8640b87fb004e))) (q (q (w 0x21146b78015114d 0x210c1048e1f1152 0x36a460881af00ee 0x9c6e086bd028e) (w 0x205c01080130ff6 0x20f45f3883a802b 0x20c6d4870901d2 0x9a010cdc10d7a)) (q (w 0xfc03540358aba 0x9c05e84d28083 0x34fc34e8b45107a 0x238441d8c5d01d2) (w 0x317202bc7fb004e 0x17c02b405b850a 0x24ec4204063802a 0x20fc03d828f0fce)))) (q (q (q (w 0x34fc34e80710f7a 0x20f42188065804e 0x51c0d58c7500c6 0x1b42c080270042) (w 0x18e00a805700b6 0xd7c19182330c0d 0x179c2e8829d0536 0x1945e7884507ce)) (q (w 0x370437c806d0862 0x34d43b88cb90ef6 0x51c0d58847004e 0x18c02f8021107a) (w 0x15c2c0802700b6 0x2e41db4021802a 0x68403c886107a6 0x29c4512405b907a))) (q (q (w 0x212a032c473078e 0x19e41f88411016 0x3fc42582471081 0x9c2bf83ef107a) (w 0x1144013857f046a 0x3fc218805a80d7 0x114403e8077107a 0x8d42c08c5d00d6)) (q (w 0xfbc41e80ff0042 0x5402b80630afe 0x5640b87fb004e 0x238442081cf1079) (w 0x52010c8471076 0x2ec01e4015804a 0xf9c02283af17de 0x21040c58b03066a)))))) (q (q (q (q (q (w 0x13dc14b80311412 0x2c4c4c2403d828e 0x34fc393803d0ada 0x3fc0e080270146) (w 0x35a022c015052e 0x1d642b9861d094e 0x1e2c16083af0d26 0x11cc5b6815502b2)) (q (w 0x11441f80a31b9a 0x3fc013883b11c2 0x205c2e38015052e 0xf46c740458b02) (w 0x1c9c34e883b11c2 0x205c07f803d9a7e 0x15e0138015052e 0x1f9c29b8dc30095))) (q (q (w 0x23844258d8f153a 0x1a7407f80271076 0x32e43ce8d3f0e4e 0x205c02b8015052e) (w 0x224420404b808a 0x1e8406b40578062 0x212c0b2883f09b2 0x1a7407f883b11c2)) (q (w 0x373469f87430e6e 0xa5c40b80310096 0x1160228027002a 0x211401e88791c51) (w 0x5465c877b0382 0xa5c40b80ff004e 0x248a01ec045002a 0x34fc393883b11c2)))) (q (q (q (w 0xf601e8027008a 0x28246e980410afd 0xc40e084b51506 0x1442020c01505fa) (w 0x1374517846d1c1e 0x10442584b51082 0x34fc0518737028e 0x3fc0e0802711c2)) (q (w 0x192020c015052e 0x11614b8dcd0f16 0x212c02b8d370005 0x52c39b87e7008a) (w 0x20fc0518d3f1b9a 0x3fc01382fd11c2 0x205c01e8041052e 0x23840514003802a))) (q (q (w 0x5414b881701fe 0xc0098147004e 0x113c59e4003804a 0x7c08f403d802e) (w 0x2b941d180390912 0x2824601800f0382 0xf41fe844f144e 0x545048c030006)) (q (w 0x319c00a8c21003f 0x7e00f80150382 0x2600480330039 0x15bc0fe8d3d0c39) (w 0xcc186801a8067 0x2dac0a082cd0012 0x205c6e6878b0382 0xa5c23982c1074a))))) (q (q (q (q (w 0x28c5ad85048013 0x1200dcd3f0e86 0x15fc1e780058122 0xe9400d81470012) (w 0xc40b80ff0582 0x11cc5138a091806 0x5414b8027107e 0x3732004c025003e)) (q (w 0x54004802500ae 0x14941734009803e 0x20fc3f384730296 0xce00a801f052e) (w 0x5400181c117ed 0x6a004c0090066 0x3fc0a382c1074a 0x2400188170026))) (q (q (w 0xa5c00f883f08e6 0xe3fd8025002a 0xa004c3ad0031 0x102400040038052) (w 0x4e1ed80268003 0xfe46bd85b515ed 0x1646e04015942a 0xd200fc0ef0037)) (q (w 0x20ec40b87fb01de 0xd2019ca270faa 0xd640b883b0f9e 0x7045db8cf90391) (w 0x1fec0198003006a 0x41a019c029004a 0xd616086f90ec2 0xde001803700a5)))) (q (q (q (w 0x210a01ec05f0065 0x1fec3ea8817003e 0x7e0018025004e 0x902020c5790431) (w 0x1fec3ea884104d6 0x9401e87d1107a 0x51462e40458066 0x1f4401380450ff6)) (q (w 0x1160198025007a 0x1c43f382f31081 0x20fc62e807b0396 0x9c3fd87d5108e) (w 0x1146e086bd004a 0x9401e883d0fa2 0x317438d8840807b 0x1fec3ea883f1256))) (q (q (w 0x17c41e87d1008a 0xcc0128027007a 0xf62468a028067 0x2c6a00fc033003d) (w 0xf400540338006 0xa41df801e8017 0x157402c884c803f 0xf601380031b82)) (q (w 0x4da004c009004d 0x40054045896e 0x6001800f0812 0x2e001801b004d) (w 0x9401381130029 0x3200ac0030af2 0x12343d6832d0076 0x2672006c0030af2))))))))) (q (q (q (q (q (q (w 0x4a00dc99f0056 0x1fec02080139ba2 0xae006883d0006 0x9c55a82ff0745) (w 0x12e00185790036 0x2b32015c0250056 0x7c24689470076 0xe7c039403b8006)) (q (w 0x16e07f87fa80af 0x16c3fd802b0079 0xf640b803b107a 0x1ae42f0893500a1) (w 0x1024095807f005a 0x22d421782590ff6 0xec41e802700ae 0xb601e80030056))) (q (q (w 0xf7c3e480ff1bc5 0xec41e802d1012 0xac02b88b5085e 0x205c013803d0006) (w 0x1d9c3798018805b 0x2d1402c86b70e72 0x238441d884318a2 0xcc07f8003004e)) (q (w 0xb43fd803b107a 0x9440b802b004a 0x3fc121884a8033 0x205c000883d1082) (w 0x9400c803d0ff6 0x6600588628003 0x2a015c40f0099 0xb640b884301fe)))) (q (q (q (w 0x10a000c00103c5 0xeec013403391c2 0xcc421403d8006 0x5409a4033902e) (w 0x3a42ab40438006 0xb4019800b107a 0x171c01388171086 0x402180030067)) (q (w 0x34009883c8087 0x36001804b0082 0xcec15680c7009d 0x65c40d860f0d06) (w 0x21c3de80ff168a 0x238401d80a9107a 0x400f80031076 0x210c10480431096))) (q (q (w 0x360138817001a 0x3435084871461 0xca006c0010006 0x4001800d026a) (w 0xc06c801e8003 0x9400087fa801b 0x20ec47080cc8003 0x3722009c841052e)) (q (w 0x1a542ce827b13ba 0x7fc1038c1316ca 0x9c65c877b0006 0xbe4157804e8067) (w 0x330419282a3045e 0x28c0ac81550066 0x373437980ff0006 0xce0138e1f11ea))))) (q (q (q (q (w 0x69c2248df90a05 0x34d449080130066 0x211c00a883f0a3a 0x205c6018003004e) (w 0xf44208001052e 0x2a9c5c181228027 0xac10c801b0196 0x4742bc801f002e)) (q (w 0x7040a48003004e 0x4c4258003176e 0x564208001052e 0x12c41f8547052d) (w 0x4009884b002a 0xd439140139082 0x23846288bfb0e52 0xa5c01880271076))) (q (q (w 0x5c63a40159086 0x22fa00dc0030046 0x11d44ed86310c6a 0x140c03e807708da) (w 0xbe400381b30a02 0x1bcc6608325059a 0x375c6e6869d0e86 0x10c400d883f0a3a)) (q (w 0x3fc5db85c7002a 0x210c1048841052e 0x9c00088170026 0x2d9c0fe40078006) (w 0xfc00f800314fa 0xc5db8007108e 0x2003c0011806 0xf9c4f7401582de)))) (q (q (q (w 0xa9465f8d330492 0x1cd437288db1152 0x20ec03488e10e72 0x440b8209052e) (w 0x212c00a8455004e 0x21040098843000e 0x1bc3fd80011806 0x1fec0008003004a)) (q (w 0x1e60c8a608003 0x5c001867900a5 0x1dec0248e288027 0x7c0018cb90042) (w 0x4c0138001108a 0x111c4f683a2802b 0x3fc00a83db089a 0xc0038013107a))) (q (q (w 0x2a003c0271082 0x1c42180030566 0x4e0018d06800f 0x1fec0f18007102d) (w 0x17c65883da800f 0x560138003091a 0x238441d804507b5 0x17c00bccb90e9a)) (q (w 0x8540138015107e 0x205c00388411096 0x212c00b883e802b 0x2ffc42040179082) (w 0xacc37b8ab68037 0x861668003004e 0x20ec0078acd1331 0x9c42182090042)))))) (q (q (q (q (q (w 0x1eb4001848d003e 0x42bd800300aa 0x2c438400f802a 0x3fc00c80ff048e) (w 0x1c00a800f107a 0x33fc489400f902e 0xda402e841902b2 0x139c276883d01d2)) (q (w 0x6c03380170016 0x21044258843107e 0x1c00a80270006 0x943fd8817001e) (w 0x4941188d68800f 0x1fcc3bf8b03066a 0x210414b883b11c2 0x179c65c877b0e9a))) (q (q (w 0x4c024800f908e 0x19446018845003e 0xc5db8e1f11b6 0x560008027000e) (w 0x18bc3198367108d 0xc9441d82cd12aa 0x210c08982090012 0x3fc42280150af6)) (q (w 0x1d8448186f31082 0x401380031b9a 0x260038297102e 0x742b782490101) (w 0xce46b040158c5e 0xbc51d8127116a 0x18d40238015059a 0x25d4524800506ee)))) (q (q (q (w 0x7c0098847001e 0x300c42280310382 0x1bcc69a87710ca2 0xa5c70f88db1b9a) (w 0x2441f851d004e 0x40018bb7102e 0x152a002c841000e 0x18d406a80db1616)) (q (w 0x18bc319899d1932 0x210c1048325059a 0x2441f80050af6 0x7c4208dcd0de6) (w 0x300c5db80310382 0x3fc0018001004e 0x1fec0038817052e 0x11b47078038800b))) (q (q (w 0x212c42084dd145e 0x205c6e68903000a 0x1c0018bb7052e 0x1442588410292) (w 0x943fd8007052e 0x1ef407f8e30800b 0x9c003c83d102e 0x24ec22980748013)) (q (w 0xda007c0050002 0x7c552800d0022 0x14054801e801b 0x1400680098012) (w 0x20ec4708d9c801b 0x387c46d883f00be 0x460138001108a 0x1c225845311c1))))) (q (q (q (w 0x3400280270022 0x7c054800e801b 0x23ec423400f800a 0x1c3de8e19169e) (w 0x342bd88171086 0xc0028001004e 0x1840044007801e 0x1c000857b0006)) (q (w 0x8fc4234009801a 0xe94236892d1512 0x20f407484d3099e 0xb441f82090016) (w 0x9c40b88431096 0x24843b08009003e 0x340038d351b9a 0x38a2003c7fb000a))) (q (w 0x32e43bd88451276 0x1c5db8dbb0002 0x9c002801f0006 0x29004a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h104 h108 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3971,(R u1 Z9 1),(R u1 Z9 1)⟩,Z922,Z1882,Z2859⟩,⟨Z319,(R u18 Z1094 18),Z2091,(R u63 Z3269 63)⟩,⟨Z532,(R u18 Z1303 18),(R Z2299 u61 61),Z3591⟩,⟨Z664,(R u62 Z1510 62),Z2594,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z966 u81 81),(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61)⟩,⟨Z344,(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3341⟩,⟨Z561,(R (R Z1364 u31 31) u59 59),(R u62 Z2335 62),Z3682⟩,⟨Z723,(R u98 Z1739 98),Z2653,Z3875⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4070 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1010 82),(R u104 Z1991 104),(R u62 Z2978 62)⟩,⟨(R u1 Z421 1),Z1215,(R Z2191 u59 59),Z3471⟩,⟨(R Z615 u108 108),Z1410,(R Z2376 u126 126),Z3738⟩,⟨Z777,Z1782,Z2693,Z3908⟩⟩,⟨⟨⟨Z275,Z4131,Z275,Z275⟩,Z1057,(R u104 Z2056 104),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z498,(R Z1260 u17 17),Z2231,Z3540⟩,⟨Z640,Z1455,Z2448,Z3787⟩,⟨Z807,(R u104 (R u98 Z1837 98) 104),(R (R Z2750 u119 119) u125 125),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3977,(R u65 Z28 65),(R u65 Z28 65)⟩,Z935,Z1892,(R (R Z2882 u40 40) u55 55)⟩,⟨Z328,(R u82 Z1113 82),Z2097,Z3318⟩,⟨Z543,(R u82 Z1322 82),Z2311,Z3613⟩,⟨Z670,(R u127 (R u95 Z1592 95) 127),(R (R Z2615 u55 55) u59 59),Z3835⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4050 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z972 18),(R u104 (R u98 Z1944 98) 104),Z2948⟩,⟨Z350,(R Z1178 u119 119),(R u98 Z2148 98),Z3385⟩,⟨Z565,Z1370,Z2342,Z3688⟩,⟨Z729,Z1752,Z2665,Z3882⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4076 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1023,(R u104 Z2041 104),Z3001⟩,⟨(R u65 Z437 65),(R Z1230 u96 96),Z2211,Z3489⟩,⟨Z621,Z1423,(R Z2381 u126 126),Z3749⟩,⟨Z782,Z1792,Z2706,Z3914⟩⟩,⟨⟨⟨Z288,Z4138,Z288,Z288⟩,Z1064,(R u104 Z2060 104),(R u62 Z3195 62)⟩,⟨Z512,Z1271,Z2236,Z3547⟩,⟨Z648,(R (R Z1471 u31 31) u61 61),(R Z2460 u40 40),Z3793⟩,⟨Z814,Z1854,Z2756,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4019 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z941 u17 17),(R Z1899 u97 97),(R u104 Z2901 104)⟩,⟨Z333,(R u82 Z1120 82),Z2106,Z3324⟩,⟨Z548,(R u82 Z1329 82),(R (R Z2325 u111 111) u125 125),Z3637⟩,⟨Z680,(R u127 (R u95 Z1598 95) 127),Z2623,Z3848⟩⟩,⟨⟨⟨Z184,Z4056,Z184,Z184⟩,(R u18 Z983 18),Z1958,(R (R Z2961 u123 123) u125 125)⟩,⟨(R Z377 u40 40),Z1189,(R u98 Z2161 98),Z3446⟩,⟨Z584,(R u95 Z1379 95),Z2351,Z3716⟩,⟨(R Z749 u31 31),Z1765,Z2679,Z3886⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4110,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1037,(R u104 Z2045 104),Z3071⟩,⟨(R u65 Z447 65),Z1239,(R (R Z2220 u108 108) u123 123),Z3496⟩,⟨Z628,Z1430,(R u63 Z2392 63),Z3762⟩,⟨Z790,Z1799,(R (R Z2724 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨Z308,Z4156,Z308,Z308⟩,(R Z1071 u81 81),Z2067,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z519,(R Z1282 u81 81),Z2242,Z3574⟩,⟨Z653,(R u95 Z1485 95),Z2499,Z3803⟩,⟨(R Z824 u96 96),Z1867,(R u62 Z2767 62),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4038,(R u1 Z103 1),(R u1 Z103 1)⟩,Z961,Z1905,Z2922⟩,⟨Z340,Z1130,(R Z2115 u97 97),Z3333⟩,⟨Z557,Z1341,Z2330,Z3661⟩,⟨Z719,(R u34 Z1720 34),(R (R Z2645 u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨Z194,Z4063,Z194,Z194⟩,(R u82 Z999 82),(R (R Z1983 u40 40) u55 55),Z2969⟩,⟨Z400,(R Z1208 u32 32),Z2172,Z3464⟩,⟨Z603,Z1394,Z2362,Z3724⟩,⟨(R u95 Z762 95),Z1777,Z2683,Z3901⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4120,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1044 u17 17),(R u104 Z2052 104),(R Z3093 u59 59)⟩,⟨Z455,Z1251,Z2226,Z3506⟩,⟨Z633,(R Z1442 u96 96),(R u63 Z2399 63),Z3773⟩,⟨(R Z802 u32 32),(R u34 Z1814 34),Z2745,Z3930⟩⟩,⟨⟨Z315,(R u18 Z1081 18),Z2083,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z528,(R u18 Z1290 18),Z2281,Z3579⟩,⟨Z658,Z1506,Z2525,Z3823⟩,⟨(R u82 Z907 82),(R Z1875 u33 33),Z2783,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3972,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z924,Z1886,Z2872⟩,⟨Z320,(R u82 Z1103 82),Z2093,(R u63 Z3270 63)⟩,⟨Z539,(R u18 Z1306 18),(R Z2300 u61 61),Z3593⟩,⟨Z665,Z1532,Z2597,Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z967 u81 81),(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61)⟩,⟨Z345,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3352⟩,⟨Z562,(R (R Z1366 u31 31) u59 59),(R u62 Z2337 62),Z3683⟩,⟨Z724,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2654,Z3878⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4073 u32 32) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),(R Z2989 u50 50)⟩,⟨(R u1 Z423 1),Z1218,(R Z2193 u59 59),Z3472⟩,⟨(R Z616 u108 108),Z1414,(R Z2378 u126 126),Z3739⟩,⟨Z778,Z1789,(R Z2696 u114 114),Z3909⟩⟩,⟨⟨⟨Z276,Z4135,Z276,Z276⟩,Z1058,(R u104 Z2057 104),(R (R Z3121 u108 108) u123 123)⟩,⟨Z504,Z1265,Z2232,Z3542⟩,⟨Z643,Z1464,(R Z2456 u40 40),Z3789⟩,⟨Z808,(R u104 (R u98 Z1838 98) 104),(R (R Z2752 u119 119) u125 125),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3978,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z936,Z1893,(R (R Z2883 u40 40) u55 55)⟩,⟨Z329,(R u82 Z1114 82),Z2100,Z3319⟩,⟨Z545,(R u82 Z1323 82),Z2320,Z3620⟩,⟨Z671,(R u127 (R u95 Z1594 95) 127),(R (R Z2616 u55 55) u59 59),Z3837⟩⟩,⟨⟨⟨Z139,Z4053,Z139,Z139⟩,(R u18 Z973 18),(R u98 Z1948 98),Z2958⟩,⟨Z351,Z1182,(R u98 Z2151 98),Z3397⟩,⟨Z571,(R u95 Z1372 95),(R u62 Z2343 62),Z3697⟩,⟨Z735,Z1754,(R Z2671 u50 50),Z3883⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4077 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1025,(R u104 Z2042 104),Z3007⟩,⟨(R u65 Z441 65),(R Z1234 u96 96),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3491⟩,⟨Z622,Z1424,(R u63 Z2385 63),Z3756⟩,⟨Z784,(R Z1794 u97 97),Z2710,Z3916⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4139,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1065,(R u104 Z2063 104),(R u62 Z3196 62)⟩,⟨Z513,Z1274,Z2239,Z3553⟩,⟨Z650,(R (R Z1473 u31 31) u61 61),(R u104 Z2476 104),Z3799⟩,⟨Z816,Z1855,Z2757,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4025,(R u1 Z100 1),(R u1 Z100 1)⟩,Z950,(R Z1900 u97 97),(R u104 Z2904 104)⟩,⟨Z334,(R u82 Z1121 82),Z2109,Z3325⟩,⟨Z551,(R u82 Z1331 82),(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨Z702,(R u127 (R u95 Z1599 95) 127),Z2636,Z3854⟩⟩,⟨⟨⟨Z185,Z4059,Z185,Z185⟩,(R u18 Z985 18),Z1971,(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z378 u40 40),Z1192,(R u98 Z2163 98),Z3460⟩,⟨Z593,Z1381,Z2356,Z3719⟩,⟨(R Z750 u31 31),Z1766,Z2680,Z3895⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4114,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1038,(R u104 Z2046 104),Z3085⟩,⟨(R u65 Z449 65),Z1242,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3498⟩,⟨Z630,Z1436,(R u63 Z2394 63),Z3763⟩,⟨Z792,(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z3924⟩⟩,⟨⟨⟨Z309,Z4158,Z309,Z309⟩,(R Z1072 u81 81),Z2076,(R u62 (R Z3200 u61 61) 62)⟩,⟨Z522,(R Z1285 u81 81),Z2243,Z3575⟩,⟨Z654,(R u95 Z1487 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3806⟩,⟨(R Z827 u96 96),Z1868,(R u62 Z2768 62),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,Z962,(R u34 Z1910 34),Z2932⟩,⟨Z341,Z1132,(R Z2116 u97 97),Z3335⟩,⟨Z558,Z1344,Z2331,Z3665⟩,⟨Z720,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2646 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4067 u32 32) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1000 82),(R Z1984 u55 55),(R u62 Z2971 62)⟩,⟨Z406,Z1211,Z2174,Z3465⟩,⟨Z612,Z1398,Z2364,Z3725⟩,⟨(R u95 Z764 95),Z1778,Z2690,Z3902⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4124,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1046 u17 17),(R u104 Z2053 104),(R Z3094 u59 59)⟩,⟨Z486,Z1254,Z2228,Z3521⟩,⟨Z634,Z1447,(R u63 Z2401 63),Z3774⟩,⟨(R Z803 u32 32),(R u104 (R u98 Z1826 98) 104),(R (R Z2747 u119 119) u125 125),Z3931⟩⟩,⟨⟨Z316,(R u18 Z1083 18),(R Z2086 u33 33),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z529,(R u18 Z1293 18),Z2283,Z3582⟩,⟨Z659,(R u62 Z1507 62),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3826⟩,⟨(R u82 Z910 82),(R Z1877 u33 33),Z2789,(R (R Z3966 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3975,(R u65 Z24 65),(R u65 Z24 65)⟩,Z926,Z1887,(R (R Z2880 u40 40) u55 55)⟩,⟨Z322,(R u82 Z1107 82),Z2094,(R u63 Z3272 63)⟩,⟨Z541,(R u82 Z1316 82),(R Z2302 u61 61),Z3595⟩,⟨Z667,Z1534,Z2598,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,(R u104 (R u98 Z1942 98) 104),Z2946⟩,⟨Z347,(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),Z3380⟩,⟨Z563,(R (R Z1367 u31 31) u59 59),(R u62 Z2339 62),Z3684⟩,⟨Z725,Z1746,Z2655,Z3880⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4074 u32 32) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1012 82),(R u104 Z2039 104),Z2994⟩,⟨(R u1 Z424 1),Z1224,(R Z2195 u59 59),Z3473⟩,⟨(R Z617 u108 108),(R Z1415 u32 32),(R Z2379 u126 126),Z3741⟩,⟨Z779,Z1790,(R Z2699 u114 114),Z3912⟩⟩,⟨⟨⟨Z281,Z4136,Z281,Z281⟩,Z1059,(R u104 Z2058 104),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R Z509 u66 66),Z1267,Z2233,Z3543⟩,⟨Z645,(R (R Z1469 u31 31) u61 61),Z2458,Z3791⟩,⟨Z810,(R u98 Z1841 98),Z2753,Z3945⟩⟩⟩,⟨⟨⟨⟨Z88,Z3979,Z88,Z88⟩,Z937,Z1894,(R (R Z2884 u40 40) u55 55)⟩,⟨Z330,(R u82 Z1115 82),Z2102,Z3321⟩,⟨Z546,(R u82 Z1325 82),(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨Z674,(R u127 (R u95 Z1595 95) 127),(R (R Z2619 u55 55) u59 59),Z3840⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4054,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z974 18),(R u98 Z1949 98),(R (R Z2959 u123 123) u125 125)⟩,⟨Z353,Z1185,(R u98 Z2152 98),Z3399⟩,⟨Z574,(R u95 Z1373 95),Z2344,Z3704⟩,⟨(R Z747 u31 31),Z1763,(R Z2673 u50 50),Z3884⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4108,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1027,(R u104 Z2043 104),(R (R Z3016 u114 114) u126 126)⟩,⟨(R u65 Z443 65),Z1235,(R (R Z2218 u108 108) u111 111),Z3493⟩,⟨Z624,Z1428,(R u63 Z2388 63),Z3758⟩,⟨Z786,(R Z1795 u97 97),(R (R Z2721 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨Z300,Z4153,Z300,Z300⟩,Z1069,Z2064,(R u62 Z3197 62)⟩,⟨Z517,Z1277,Z2240,Z3559⟩,⟨Z651,(R u95 Z1474 95),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3800⟩,⟨Z818,Z1860,(R u62 Z2761 62),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4034,(R u1 Z101 1),(R u1 Z101 1)⟩,Z952,(R Z1901 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨Z335,Z1126,(R Z2112 u97 97),Z3327⟩,⟨Z554,(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨Z716,(R (R u95 Z1600 95) u96 96),(R (R Z2641 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4060,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z997 82),(R (R Z1979 u40 40) u55 55),Z2965⟩,⟨(R u104 Z392 104),Z1198,(R Z2166 u108 108),Z3462⟩,⟨Z594,(R u95 Z1384 95),Z2357,Z3721⟩,⟨(R u95 Z753 95),(R Z1768 u33 33),Z2681,Z3896⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4115,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1039,(R u104 Z2047 104),Z3086⟩,⟨(R u65 Z450 65),Z1247,(R (R Z2222 u111 111) u123 123),Z3500⟩,⟨Z631,Z1440,(R u63 Z2396 63),Z3765⟩,⟨Z795,(R u34 Z1802 34),Z2732,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨Z310,Z4163,Z310,Z310⟩,Z1076,Z2077,(R u62 (R Z3201 u61 61) 62)⟩,⟨Z524,(R Z1286 u81 81),Z2249,Z3577⟩,⟨Z656,(R Z1498 u125 125),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3808⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1872,(R u62 Z2773 62),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,Z963,(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61)⟩,⟨Z342,Z1141,Z2117,Z3337⟩,⟨Z559,Z1349,(R u62 Z2332 62),Z3670⟩,⟨Z721,(R u98 Z1735 98),Z2647,Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4068 u32 32) u96 96),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1007 82),(R u104 Z1985 104),(R u62 Z2972 62)⟩,⟨(R u1 Z417 1),Z1212,Z2179,Z3467⟩,⟨(R Z613 u108 108),Z1403,Z2368,Z3733⟩,⟨(R u95 Z767 95),Z1780,Z2691,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨Z244,Z4127,Z244,Z244⟩,(R Z1048 u17 17),(R u104 Z2054 104),(R Z3096 u59 59)⟩,⟨Z489,(R Z1256 u17 17),Z2229,Z3524⟩,⟨Z637,Z1452,(R u63 Z2402 63),Z3784⟩,⟨Z804,(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125),Z3934⟩⟩,⟨⟨Z317,(R u18 Z1087 18),(R Z2088 u33 33),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z530,(R u18 Z1297 18),Z2285,Z3585⟩,⟨Z660,Z1508,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3827⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1880,(R (R Z2804 u114 114) u126 126),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3976,(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,Z1888,(R Z2881 u55 55)⟩,⟨Z323,(R u82 Z1109 82),Z2096,Z3317⟩,⟨Z542,(R u82 Z1319 82),Z2307,Z3596⟩,⟨Z668,(R (R Z1548 u96 96) u126 126),Z2604,Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z971 18),(R u104 (R u98 Z1943 98) 104),Z2947⟩,⟨Z349,(R u95 Z1166 95),(R u34 Z2131 34),Z3384⟩,⟨Z564,(R u95 Z1368 95),(R u62 Z2341 62),Z3686⟩,⟨Z726,Z1751,Z2656,Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4075 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1021,(R u104 Z2040 104),Z2995⟩,⟨(R u1 Z426 1),Z1227,(R Z2196 u59 59),Z3488⟩,⟨Z618,(R Z1420 u32 32),(R Z2380 u126 126),Z3745⟩,⟨Z781,Z1791,Z2700,Z3913⟩⟩,⟨⟨⟨Z287,Z4137,Z287,Z287⟩,Z1063,(R u104 Z2059 104),(R u62 Z3194 62)⟩,⟨(R Z510 u66 66),Z1268,Z2235,Z3546⟩,⟨Z646,(R (R Z1470 u31 31) u61 61),(R Z2459 u40 40),Z3792⟩,⟨Z812,Z1852,(R u62 Z2755 62),(R (R Z3946 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4017,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z940 u17 17),Z1898,(R u104 Z2897 104)⟩,⟨Z331,(R u82 Z1119 82),Z2103,Z3323⟩,⟨Z547,(R u82 Z1328 82),(R Z2324 u111 111),Z3635⟩,⟨Z675,(R u127 (R u95 Z1597 95) 127),(R (R Z2620 u55 55) u59 59),Z3847⟩⟩,⟨⟨⟨Z172,Z4055,Z172,Z172⟩,(R u18 Z981 18),(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125)⟩,⟨Z361,Z1186,(R u98 Z2160 98),Z3445⟩,⟨Z575,(R u95 Z1378 95),(R u62 Z2345 62),Z3706⟩,⟨(R Z748 u31 31),Z1764,Z2678,Z3885⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4109,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1032,(R u104 Z2044 104),(R (R Z3017 u114 114) u126 126)⟩,⟨(R u65 Z446 65),Z1236,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3495⟩,⟨Z626,Z1429,(R u63 Z2390 63),Z3760⟩,⟨Z788,(R Z1796 u97 97),(R (R Z2722 u55 55) u61 61),Z3919⟩⟩,⟨⟨⟨Z305,Z4154,Z305,Z305⟩,(R Z1070 u81 81),Z2065,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z518,Z1280,Z2241,Z3560⟩,⟨Z652,(R u95 Z1484 95),Z2488,Z3801⟩,⟨Z821,Z1866,(R u62 Z2762 62),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4035 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z953,(R Z1903 u97 97),Z2912⟩,⟨Z336,Z1129,(R Z2114 u97 97),Z3328⟩,⟨Z556,Z1337,Z2329,Z3651⟩,⟨Z718,(R u34 Z1719 34),(R (R Z2642 u119 119) u123 123),Z3861⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4061,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z998 82),(R (R Z1982 u40 40) u55 55),(R u62 Z2966 62)⟩,⟨(R u104 Z398 104),(R Z1203 u32 32),Z2170,Z3463⟩,⟨Z597,(R Z1391 u123 123),Z2359,Z3722⟩,⟨(R u95 Z756 95),(R Z1769 u33 33),Z2682,Z3897⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4118,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1043,(R u104 Z2051 104),(R Z3092 u59 59)⟩,⟨(R u65 Z452 65),Z1248,Z2224,Z3505⟩,⟨Z632,(R Z1441 u96 96),(R u63 Z2398 63),Z3771⟩,⟨(R Z798 u32 32),(R u34 Z1813 34),Z2736,Z3929⟩⟩,⟨⟨Z314,(R u18 Z1077 18),Z2080,(R u63 Z3235 63)⟩,⟨Z525,Z1288,Z2276,Z3578⟩,⟨Z657,Z1500,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3809⟩,⟨(R u82 Z906 82),(R Z1874 u33 33),Z2782,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4041,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z964 u81 81),(R u104 (R u98 Z1932 98) 104),(R (R Z2934 u59 59) u61 61)⟩,⟨Z343,(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3339⟩,⟨Z560,(R (R Z1363 u31 31) u59 59),Z2333,Z3680⟩,⟨Z722,(R u98 Z1736 98),Z2652,Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4069 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1009 82),(R u104 Z1988 104),(R u62 Z2977 62)⟩,⟨(R u1 Z420 1),Z1214,Z2185,Z3470⟩,⟨(R Z614 u108 108),Z1404,Z2370,Z3735⟩,⟨(R Z772 u111 111),Z1781,Z2692,Z3906⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4129,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1053,(R u104 Z2055 104),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z497,(R Z1259 u17 17),Z2230,Z3536⟩,⟨Z638,Z1453,Z2435,Z3786⟩,⟨Z805,(R u98 Z1829 98),(R Z2749 u119 119),Z3938⟩⟩,⟨⟨Z318,(R u18 Z1089 18),(R Z2089 u33 33),(R u63 (R u62 Z3267 62) 63)⟩,⟨Z531,(R u18 Z1299 18),(R Z2297 u61 61),Z3589⟩,⟨Z663,(R u62 Z1509 62),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3829⟩,⟨Z917,Z1881,(R (R Z2805 u114 114) u126 126),Z3970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
