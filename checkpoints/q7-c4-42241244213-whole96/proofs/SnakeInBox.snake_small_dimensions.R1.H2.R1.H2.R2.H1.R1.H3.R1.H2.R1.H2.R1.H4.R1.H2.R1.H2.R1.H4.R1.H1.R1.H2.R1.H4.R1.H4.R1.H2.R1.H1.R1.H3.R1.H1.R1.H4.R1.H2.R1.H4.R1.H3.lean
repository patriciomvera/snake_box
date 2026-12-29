import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 11879653521) (lf 1892455) (lf 102265185058846)) (node (lf 47830836371475) (lf 11584834534455803985946) (lf 7852597337) (lf 14631485526)) (node (lf 87971601793174) (lf 14027399367) (lf 3309881) (lf 87971601793174)) (node (lf 15637815465) (lf 16443449557) (lf 3449251) (lf 15637815465))) (node (node (lf 1400973) (lf 133053390684339) (lf 860201) (lf 1876003)) (node (lf 84628054252200188107210772) (lf 851282596235411612) (lf 3227907) (lf 16242221170)) (node (lf 10805813401) (lf 13893214411) (lf 3162443) (lf 10805813401)) (node (lf 15772000427) (lf 118211594469526) (lf 83572547584016) (lf 15772000427))) (node (node (lf 5301854225) (lf 1499191) (lf 7315742765) (lf 12214362166)) (node (lf 7969822190145161576584) (lf 614467) (lf 3522841) (lf 7969822190145161576584)) (node (lf 125356406571176) (lf 114912858300615) (lf 3473761) (lf 125356406571176)) (node (lf 15906218155) (lf 14698496154) (lf 10470227992) (lf 15906218155))) (node (node (lf 3422740499) (lf 3825655833) (lf 1666395641519816786) (lf 128655343566906)) (node (lf 103914386186389) (lf 56630687883271) (lf 3309867) (lf 103914386186389)) (node (lf 126455515512999) (lf 114912791199888) (lf 3375473) (lf 126455515512999)) (node (lf 96768768688294) (lf 106993846205060452603936802) (lf 1277987) (lf 96768768688294)))) (node (node (node (lf 581639) (lf 63225610018867) (lf 1612345298024710182) (lf 14631026718)) (node (lf 47832447049751) (lf 103366643826842) (lf 206715971502136) (lf 128657222615126)) (node (lf 10671571094) (lf 14564335817) (lf 3244349) (lf 10671571094)) (node (lf 1400875) (lf 12617996333166656897094) (lf 3219847) (lf 1400875))) (node (node (lf 1663147) (lf 4094107701) (lf 1925227) (lf 100067235512366)) (node (lf 119307280507029) (lf 4228309039) (lf 3350935) (lf 119307280507029)) (node (lf 319523) (lf 129207314800843) (lf 3490127) (lf 319523)) (node (lf 15772115115) (lf 5973401625) (lf 95667175669776) (lf 15772115115))) (node (node (lf 5301985311) (lf 11437260579116744491030) (lf 130307833233580) (lf 12214640694)) (node (lf 10671595675) (lf 1679561) (lf 3522847) (lf 10671595675)) (node (lf 56628540153895) (lf 13960339654) (lf 3162467) (lf 56628540153895)) (node (lf 12684992653) (lf 778319) (lf 100065759117336) (lf 12684992653))) (node (node (lf 151736094466066) (lf 12416639157) (lf 133605898215603) (lf 1785923)) (node (lf 6936696433977169445004) (lf 118211393167559) (lf 3457327) (lf 6936696433977169445004)) (node (lf 3288670247) (lf 1522263958621798418) (lf 3482023) (lf 3288670247)) (node (lf 1450033) (lf 128658297356515) (lf 1278019) (lf 1450033)))) (node (node (node (lf 9740205143287027277830) (lf 63225610002451) (lf 127558852821158) (lf 128653464518686)) (node (lf 118209782161559) (lf 4094124085) (lf 7852630077) (lf 15436824678)) (node (lf 2214797329) (lf 14564270217) (lf 3195205) (lf 2214797329)) (node (lf 10994520702001000833058) (lf 12617996332616565440534) (lf 3441021) (lf 10994520702001000833058))) (node (node (lf 11611021453) (lf 12685058227) (lf 1630361895557480490) (lf 117659421818926)) (node (lf 119307817394325) (lf 12685025441) (lf 3547567) (lf 119307817394325)) (node (lf 434221) (lf 14027432139) (lf 3359063) (lf 434221)) (node (lf 4094009387) (lf 5973286937) (lf 113259361976336) (lf 4094009387))) (node (node (lf 114910844690577) (lf 100617327796375) (lf 7047094321) (lf 133053121708086)) (node (lf 14698127515) (lf 1876173) (lf 3309861) (lf 14698127515)) (node (lf 56628540137479) (lf 663631) (lf 3408231) (lf 56628540137479)) (node (lf 1433647) (lf 6375989279) (lf 117657945423896) (lf 1433647))) (node (node (lf 116560313417877) (lf 12416622745) (lf 1099011914909499570) (lf 16241279043)) (node (lf 846763051944411276) (lf 117661570236615) (lf 3326257) (lf 846763051944411276)) (node (lf 7046832169) (lf 133605361361107) (lf 3424627) (lf 7046832169)) (node (lf 3288702993) (lf 827491) (lf 1278053) (lf 3288702993)))) (node (node (node (lf 109961364504713) (lf 133603213615283) (lf 860263) (lf 12482723875)) (node (lf 117659959230615) (lf 12685107373) (lf 778303) (lf 15436914790)) (node (lf 88521357598865) (lf 181424653688898) (lf 3342661) (lf 88521357598865)) (node (lf 11745468587) (lf 118211661586583) (lf 3441023) (lf 11745468587))) (node (node (lf 112710479126669) (lf 12416622741) (lf 129207784521898) (lf 126455514972206)) (node (lf 6789122479188201341064) (lf 1515681) (lf 3326221) (lf 6789122479188201341064)) (node (lf 1876137) (lf 1062963875027697804) (lf 3318163) (lf 1876137)) (node (lf 90673421238059478307651596) (lf 119311240331416) (lf 15369109520) (lf 90673421238059478307651596))) (node (node (lf 936845490254913676) (lf 100617260679318) (lf 202317119488048) (lf 14631256122)) (node (lf 120409073901723) (lf 56630151028807) (lf 3326247) (lf 120409073901723)) (node (lf 127005338443943) (lf 663569) (lf 3391851) (lf 127005338443943)) (node (lf 3154468903) (lf 5973352481) (lf 126454038577176) (lf 3154468903))) (node (node (lf 30238650343447) (lf 33539064487963) (lf 7852679221) (lf 15369617486)) (node (lf 2214846487) (lf 5436416071) (lf 3424567) (lf 2214846487)) (node (lf 12416524455) (lf 133055538430163) (lf 3252619) (lf 12416524455)) (node (lf 97318524526737) (lf 1876195) (lf 16241623154) (lf 97318524526737))))) (node (node (node (node (lf 73735) (lf 797232803100295312) (lf 1612345848116297798) (lf 10603749406)) (node (lf 47832446984211) (lf 11584834533905444192282) (lf 7852597305) (lf 14362124374)) (node (lf 87971601793174) (lf 14564270279) (lf 3326265) (lf 87971601793174)) (node (lf 12416524425) (lf 14564368533) (lf 3473785) (lf 12416524425))) (node (node (lf 1663117) (lf 1482805) (lf 128108541542600) (lf 15435874339)) (node (lf 84628054252200188107210760) (lf 4228341815) (lf 3260675) (lf 128658296356966)) (node (lf 10805813393) (lf 129207314784459) (lf 3244363) (lf 10805813393)) (node (lf 12550791339) (lf 1777753) (lf 10470162448) (lf 12550791339))) (node (node (lf 5301985297) (lf 11437260579666835947558) (lf 892973) (lf 113261912113206)) (node (lf 7969822190145161560200) (lf 680003) (lf 3359007) (lf 7969822190145161560200)) (node (lf 1368103) (lf 114363102478534) (lf 3490145) (lf 1368103)) (node (lf 12685025453) (lf 120410617757850) (lf 86871619387416) (lf 12685025453))) (node (node (lf 3422773267) (lf 3825639449) (lf 1666395641519816754) (lf 133053390143546)) (node (lf 103914386186381) (lf 98530627489893313900199942) (lf 3326251) (lf 103914386186381)) (node (lf 126456052383911) (lf 114912791167120) (lf 3408241) (lf 126456052383911)) (node (lf 11812593834) (lf 106994141352965631956762658) (lf 11678220334) (lf 11812593834)))) (node (node (node (lf 2617434119) (lf 63225878454323) (lf 128108608413863) (lf 10604027934)) (node (lf 84023517546404981246148614) (lf 103366643761306) (lf 206715971371064) (lf 133055269191766)) (node (lf 1318945) (lf 15638077641) (lf 3350935) (lf 1318945)) (node (lf 32438747504683) (lf 103366625961301253300994070) (lf 3375485) (lf 32438747504683))) (node (node (lf 111062084173964) (lf 3825639445) (lf 1630362445917470794) (lf 102266258800686)) (node (lf 101715094462601) (lf 4228309023) (lf 3449251) (lf 101715094462601)) (node (lf 352291) (lf 14698537163) (lf 3162451) (lf 352291)) (node (lf 1053944579064430763) (lf 5973401625) (lf 100065222246416) (lf 1053944579064430763))) (node (node (lf 97316510998665) (lf 101717107957927) (lf 130307430383788) (lf 15369420854)) (node (lf 102815008792731) (lf 1745097) (lf 3178789) (lf 102815008792731)) (node (lf 30239724199943) (lf 13893189830) (lf 3309923) (lf 30239724199943)) (node (lf 15906349229) (lf 778271) (lf 102264782405656) (lf 15906349229))) (node (node (lf 99516339658901) (lf 101717107974297) (lf 134156727894226) (lf 1876035)) (node (lf 720662262378037388) (lf 127007486189767) (lf 3522863) (lf 720662262378037388)) (node (lf 3825541159) (lf 1522279351784587282) (lf 3506545) (lf 3825541159)) (node (lf 3288719405) (lf 133056343867619) (lf 13825704014) (lf 3288719405)))) (node (node (node (lf 92919001391241) (lf 92487031319405306755432466) (lf 127558852591782) (lf 133051511095326)) (node (lf 118209782210711) (lf 4094124077) (lf 958525) (lf 15705260138)) (node (lf 88521357631641) (lf 15638012041) (lf 3227973) (lf 88521357631641)) (node (lf 10994736874783114616866) (lf 119311441748167) (lf 3359103) (lf 10994736874783114616866))) (node (node (lf 11611119757) (lf 12148170901) (lf 129758144512202) (lf 14631157806)) (node (lf 101715094446217) (lf 1548465) (lf 3383707) (lf 101715094446217)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 3424599) (lf 10773348927599370633250)) (node (lf 7315234859) (lf 119311441764505) (lf 117657408552976) (lf 7315234859))) (node (node (lf 792721505079361672) (lf 101167352135846) (lf 202317388120144) (lf 12482797626)) (node (lf 120409073885339) (lf 125358554317000) (lf 3326245) (lf 120409073885339)) (node (lf 88859811084653856798556166) (lf 5436465169) (lf 3424615) (lf 88859811084653856798556166)) (node (lf 26941189349415) (lf 729169) (lf 14630977560) (lf 26941189349415))) (node (node (lf 1237015) (lf 12416524441) (lf 133605831098546) (lf 117661569302606)) (node (lf 846764701413179532) (lf 126457663258823) (lf 3309875) (lf 846764701413179532)) (node (lf 7046897705) (lf 133605361377491) (lf 3473779) (lf 7046897705)) (node (lf 3288670225) (lf 860261) (lf 1876124) (lf 3288670225)))) (node (node (node (lf 109962438246537) (lf 133603213631667) (lf 7047274569) (lf 13825064995)) (node (lf 117659959279767) (lf 12685107357) (lf 25636356158) (lf 15704342629)) (node (lf 10805829785) (lf 181426532737090) (lf 3162439) (lf 10805829785)) (node (lf 129204361732267) (lf 118761685926086) (lf 3473791) (lf 129204361732267))) (node (node (lf 112711552966797) (lf 16443187381) (lf 1941613) (lf 128654538260526)) (node (lf 7969714099905612644488) (lf 1450145) (lf 3277077) (lf 7969714099905612644488)) (node (lf 1482925) (lf 1695823) (lf 3375457) (lf 1482925)) (node (lf 11879686315) (lf 14698561738) (lf 126453501706256) (lf 11879686315))) (node (node (lf 936845490254913672) (lf 1515577) (lf 1657384043480219696) (lf 12483076154)) (node (lf 14698373275) (lf 56630687899719) (lf 3424553) (lf 14698373275)) (node (lf 127005875314855) (lf 114912858316945) (lf 3457387) (lf 127005875314855)) (node (lf 11142112670088899674150) (lf 1585318751787155488) (lf 128653061865496) (lf 11142112670088899674150))) (node (node (lf 47830836387863) (lf 32439015923739) (lf 958517) (lf 126457662455886)) (node (lf 2080595991) (lf 5973352521) (lf 3473719) (lf 2080595991)) (node (lf 11342766217) (lf 14564368595) (lf 3375481) (lf 11342766217)) (node (lf 11879702697) (lf 1908965) (lf 10603487262) (lf 11879702697))))) (node (node (node (node (lf 188423) (lf 1466419) (lf 1612345848116297766) (lf 113260301500446)) (node (lf 30238650327047) (lf 103916399648939) (lf 7047159865) (lf 15369683030)) (node (lf 10738720922) (lf 15638012103) (lf 3391803) (lf 10738720922)) (node (lf 15637749897) (lf 1761367) (lf 3506553) (lf 15637749897))) (node (node (lf 1400987) (lf 3825639475) (lf 1049465172316979368) (lf 15704342563)) (node (lf 84122774184073) (lf 4228341807) (lf 3293443) (lf 133056342933606)) (node (lf 10805780625) (lf 14698520779) (lf 3342667) (lf 10805780625)) (node (lf 129205167055019) (lf 5973401673) (lf 86871082516496) (lf 129205167055019))) (node (node (lf 3154370567) (lf 11437260579666835947542) (lf 130307900154029) (lf 117659958689846)) (node (lf 1269787) (lf 811075) (lf 3440927) (lf 1269787)) (node (lf 30239724216359) (lf 114363102478534) (lf 3514795) (lf 30239724216359)) (node (lf 11879686285) (lf 120410617757850) (lf 10200834072) (lf 11879686285))) (node (node (lf 5570256915) (lf 3825541145) (lf 1666395641519685682) (lf 13825065027)) (node (lf 103914654638221) (lf 98531217785703672605851654) (lf 3375405) (lf 103914654638221)) (node (lf 126456052433063) (lf 114912656949392) (lf 3441009) (lf 126456052433063)) (node (lf 11812593830) (lf 106994141370980030466244642) (lf 12215091254) (lf 11812593830)))) (node (node (node (lf 4765048839) (lf 32439284424723) (lf 127008828350631) (lf 15369224222)) (node (lf 100615985504407) (lf 102816283967642) (lf 206715166064696) (lf 1785957)) (node (lf 2214846489) (lf 14027399305) (lf 3547567) (lf 2214846489)) (node (lf 58827831877675) (lf 12617996333166656897046) (lf 3391869) (lf 58827831877675))) (node (node (lf 17985306637) (lf 7852204085) (lf 1630362445917470762) (lf 11677491246)) (node (lf 119307280507017) (lf 4228243487) (lf 3482023) (lf 119307280507017)) (node (lf 417827) (lf 15772278987) (lf 3277139) (lf 417827)) (node (lf 1417261) (lf 729161) (lf 102264245534736) (lf 1417261))) (node (node (lf 114910844559501) (lf 101717107957911) (lf 7315726417) (lf 126456051843126)) (node (lf 120407194837147) (lf 1876169) (lf 3227941) (lf 120407194837147)) (node (lf 56628540203047) (lf 1712209) (lf 3342691) (lf 56628540203047)) (node (lf 15906218125) (lf 6376054863) (lf 10201096216) (lf 15906218125))) (node (node (lf 117108525703317) (lf 12416639145) (lf 134156727894194) (lf 15435874371)) (node (lf 846764701413228692) (lf 127008023060679) (lf 3178801) (lf 846764701413228692)) (node (lf 7046766631) (lf 120410953392339) (lf 3359091) (lf 7046766631)) (node (lf 3288719401) (lf 133056612303075) (lf 14362574934) (lf 3288719401)))) (node (node (node (lf 110511187435657) (lf 102816619602099) (lf 127008761233574) (lf 11677319203)) (node (lf 100066162573463) (lf 1423171021246464044) (lf 892989) (lf 16242131058)) (node (lf 88521357631633) (lf 8560262142083443769480) (lf 3260741) (lf 88521357631633)) (node (lf 10994736881380184383522) (lf 119311441748119) (lf 3383707) (lf 10994736881380184383522))) (node (node (lf 13758603405) (lf 16443154611) (lf 129758144512170) (lf 11677769774)) (node (lf 119307280490633) (lf 1548449) (lf 3211529) (lf 119307280490633)) (node (lf 1417385) (lf 15906513101) (lf 3473751) (lf 1417385)) (node (lf 4094042157) (lf 119311441666201) (lf 14630912016) (lf 4094042157))) (node (node (lf 936836693155217544) (lf 101167352135830) (lf 202317388120112) (lf 113262180548666)) (node (lf 12550660251) (lf 1630279) (lf 3162407) (lf 12550660251)) (node (lf 88859811120682653817520134) (lf 5436465169) (lf 3457383) (lf 88859811120682653817520134)) (node (lf 3288719403) (lf 729121) (lf 10201374744) (lf 3288719403))) (node (node (lf 17044108140563) (lf 833265998702641304) (lf 2007157) (lf 14631419982)) (node (lf 1302559) (lf 126458200129735) (lf 3359031) (lf 1302559)) (node (lf 89464347826477860678582280) (lf 119861130461395) (lf 3506547) (lf 89464347826477860678582280)) (node (lf 11215841098488869093392) (lf 893029) (lf 15436316774) (lf 11215841098488869093392)))) (node (node (node (lf 109962438312073) (lf 102266796671155) (lf 7047274537) (lf 14362001443)) (node (lf 1253401) (lf 12685058205) (lf 3162371) (lf 15705350250)) (node (lf 10805829777) (lf 120410416455883) (lf 3211591) (lf 10805829777)) (node (lf 12550774955) (lf 118761685926038) (lf 3506559) (lf 12550774955))) (node (node (lf 2080514055) (lf 16443220149) (lf 893035) (lf 133052584837166)) (node (lf 7969822190145161576596) (lf 103366442483872) (lf 3211543) (lf 7969822190145161576596)) (node (lf 1876141) (lf 5436465223) (lf 3408225) (lf 1876141)) (node (lf 12684992683) (lf 120410617757850) (lf 128652524994576) (lf 12684992683))) (node (node (lf 7674638256168252833928) (lf 3825655861) (lf 1990771) (lf 15369453626)) (node (lf 981886983952629915) (lf 56630687948871) (lf 3162411) (lf 981886983952629915)) (node (lf 127005875364007) (lf 114912858284177) (lf 3539307) (lf 127005875364007)) (node (lf 97318524510375) (lf 1859683) (lf 133051108442136) (lf 97318524510375))) (node (node (lf 47832447000599) (lf 11584834534455804051498) (lf 134706416615604) (lf 128656685744206)) (node (lf 86441664369572614550798358) (lf 7047094345) (lf 3522871) (lf 86441664369572614550798358)) (node (lf 15637749927) (lf 16443416787) (lf 3408249) (lf 15637749927)) (node (lf 11879702673) (lf 1941733) (lf 95668115193886) (lf 11879702673))))) (node (node (node (node (lf 319495) (lf 32439284441139) (lf 1612345848116068390) (lf 117658348077086)) (node (lf 47830836371463) (lf 103366643826858) (lf 206715971502168) (lf 126458199326806)) (node (lf 10738720918) (lf 13490512009) (lf 3522875) (lf 10738720918)) (node (lf 8560118009301034123400) (lf 48934106488855) (lf 3187075) (lf 8560118009301034123400))) (node (node (lf 1663131) (lf 4094074931) (lf 128108407095464) (lf 16241279011)) (node (lf 101715094462613) (lf 4228341791) (lf 3326211) (lf 133056611369066)) (node (lf 725166411895472272) (lf 15772262603) (lf 3457359) (lf 725166411895472272)) (node (lf 15772016811) (lf 729175) (lf 9663963152) (lf 15772016811))) (node (node (lf 5301854215) (lf 11437260579666835849238) (lf 130307833233612) (lf 14631223350)) (node (lf 32437673615379) (lf 178127595176002) (lf 3490079) (lf 32437673615379)) (node (lf 56628003282983) (lf 13960339658) (lf 3539297) (lf 56628003282983)) (node (lf 15906250925) (lf 778327) (lf 95667712540696) (lf 15906250925))) (node (node (lf 5570453523) (lf 11511025036863824265240) (lf 1666395090623021106) (lf 14362001475)) (node (lf 103914386137229) (lf 98531217821732469624815622) (lf 3457325) (lf 103914386137229)) (node (lf 1384489) (lf 1728595) (lf 3457393) (lf 1384489)) (node (lf 11745444006) (lf 133606435250403) (lf 12483526714) (lf 11745444006)))) (node (node (node (lf 1122313) (lf 63225878470707) (lf 127558852821190) (lf 126454441230366)) (node (lf 118208171548823) (lf 1548349) (lf 958573) (lf 1876186)) (node (lf 2214846481) (lf 15638143177) (lf 3178821) (lf 2214846481)) (node (lf 58827831894059) (lf 12617996333166656798742) (lf 3416479) (lf 58827831894059))) (node (node (lf 10537279629) (lf 12416622771) (lf 1630362445917274154) (lf 113261375242286)) (node (lf 119309428007063) (lf 1548473) (lf 3514795) (lf 119309428007063)) (node (lf 811043) (lf 15772377291) (lf 3342675) (lf 811043)) (node (lf 3288703019) (lf 729113) (lf 9664225296) (lf 3288703019))) (node (node (lf 114910844559497) (lf 101717107859607) (lf 7315726385) (lf 128655075131446)) (node (lf 12550643867) (lf 1745101) (lf 3260709) (lf 12550643867)) (node (lf 56628003266567) (lf 5436465225) (lf 3359079) (lf 56628003266567)) (node (lf 8707709976289488486540) (lf 6376054815) (lf 113259898847256) (lf 8707709976289488486540))) (node (node (lf 116560313385109) (lf 12416639129) (lf 134156727763122) (lf 15704342595)) (node (lf 846764701413228684) (lf 127008023109831) (lf 3244337) (lf 846764701413228684)) (node (lf 3825606697) (lf 133605092925651) (lf 3391859) (lf 3825606697)) (node (lf 3288719377) (lf 1876069) (lf 1786012) (lf 3288719377)))) (node (node (node (lf 110512261177481) (lf 133602945179827) (lf 1908841) (lf 12214255651)) (node (lf 117658348617879) (lf 12685107381) (lf 208914994790460) (lf 15435874405)) (node (lf 10805829789) (lf 1663051) (lf 3293509) (lf 10805829789)) (node (lf 102816082665643) (lf 119311441649815) (lf 3408255) (lf 102816082665643))) (node (node (lf 95118293082253) (lf 12685090997) (lf 129758144315562) (lf 15369355310)) (node (lf 119309428007061) (lf 1515697) (lf 3260685) (lf 119309428007061)) (node (lf 1482921) (lf 14027432077) (lf 3490135) (lf 1482921)) (node (lf 7315267629) (lf 119311374647496) (lf 9664503824) (lf 7315267629))) (node (node (lf 936845489248239752) (lf 101167352037526) (lf 202317387923504) (lf 117660227125306)) (node (lf 14698143899) (lf 47834058006599) (lf 3309863) (lf 14698143899)) (node (lf 100617059377319) (lf 663625) (lf 3359083) (lf 100617059377319)) (node (lf 3288719399) (lf 663585) (lf 15369175064) (lf 3288719399))) (node (node (lf 17044108140551) (lf 1531963) (lf 958579) (lf 13825253454)) (node (lf 2214846491) (lf 1646665) (lf 3408183) (lf 2214846491)) (node (lf 11879653543) (lf 133055269994707) (lf 3539315) (lf 11879653543)) (node (lf 11879702701) (lf 958565) (lf 15704752234) (lf 11879702701)))) (node (node (node (lf 1269901) (lf 133053122248883) (lf 860233) (lf 1785891)) (node (lf 84628054144109948558278664) (lf 12684992669) (lf 3187075) (lf 16241279077)) (node (lf 88521223381137) (lf 129206509478091) (lf 3342663) (lf 88521223381137)) (node (lf 129205167038635) (lf 118761685827734) (lf 3539327) (lf 129205167038635))) (node (node (lf 3154370577) (lf 16443154581) (lf 7315742765) (lf 102266795671606)) (node (lf 7969822186296669536392) (lf 581699) (lf 3490073) (lf 7969822186296669536392)) (node (lf 1876149) (lf 12322848423588720623686) (lf 3440993) (lf 1876149)) (node (lf 11611234445) (lf 14698561690) (lf 133050571571216) (lf 11611234445))) (node (node (lf 1812111379) (lf 3825655849) (lf 64329148555347) (lf 126456320278586)) (node (lf 86322065875085) (lf 47834057990151) (lf 3244331) (lf 86322065875085)) (node (lf 100067236446375) (lf 114912791199944) (lf 3285391) (lf 100067236446375)) (node (lf 96768768688294) (lf 63229100089443) (lf 10604478494) (lf 96768768688294))) (node (node (lf 30238650327059) (lf 11584834534455804051482) (lf 134705476960436) (lf 133054732320846)) (node (lf 88521357615255) (lf 5436416009) (lf 3277113) (lf 88521357615255)) (node (lf 11879653513) (lf 14295916693) (lf 3424633) (lf 11879653513)) (node (lf 11879686289) (lf 2007269) (lf 100066161770526) (lf 11879686289))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd44354c3c9067d 0xafc16284028d57 0x4a409784048d5b 0x1ac618482d28d5f) (w 0xd1a359c34d068d 0xe6a35ac34b0602 0xfc2dd46b785aa 0x1aee2ca854e8d73)) (q (w 0x1762261c5950985 0x1afe20c86bd875e 0x15fa360c35b068d 0x16042b246c38b02) (w 0x1b1e22c86c58afe 0x103a364c3090771 0xed416946cb87ce 0x15fc2c0853e876b))) (q (q (w 0x122c366c3db0aff 0x1b4620c84868d9f 0x126a369c4c30a75 0x15ea36ac4b30b26) (w 0x16542c946d78b2a 0xf6c36cc49b0a76 0x1b7635d857a8db7 0x169236fc3590b75)) (q (w 0x14e426846e186b2 0x1b8e16381330a2e 0x122c372c6d50af5 0x1ba625685548dcf) (w 0x1b9436846eb8812 0x13d636b84f48dcb 0xd2a36bc3290775 0x5f421346ed8732)))) (q (q (q (w 0x1bc61b983ba8ddf 0xd24358c3310d61 0x1bd619883488de7 0x164c37bc5950ac1) (w 0xd6c1ae82d28b27 0x1bee19c82d28df3 0x1bf61a586b505e9 0x79a264c4b10991)) (q (w 0x5340ed46ff834a 0x1b1e36386d08e03 0xd22381c21b04a9 0x86c1434705869a) (w 0x1c262ce849a8e0f 0xd22385c2d50691 0x4441ed470d86ba 0x1be41a1470f86b2))) (q (q (w 0x1c4e1e386808e23 0x1822379c6f30695 0xbbc34847158796 0x24c08447178d02) (w 0xe741c0846a8e33 0x102c212471b86de 0x8ec23f440b860a 0x11ec14884968477)) (q (w 0x7b42108454884b 0xc04184839e8e3b 0x153e37b854e8e3f 0x10f420c840708a6) (w 0x123436284548def 0x872390c43d0832 0xca42fb4723845e 0x1042392c5ef0bd6))))) (q (q (q (q (w 0x9c40a0472782ba 0x1cae04781068e53 0x150a396c4b30b15 0x15a4293472f8a8a) (w 0x14a62a285288a4f 0x1802255c4ab09f1 0x163c28244f98546 0x33c06886588e63)) (q (w 0x1cd617783428e67 0x1ca22ccc5990935 0xecc1da472984e6 0x1cde25684e8876b) (w 0x19ca39cc11b0209 0x181a39dc605079e 0xf3639d83d1079a 0x9fa39dc4f5048d))) (q (q (w 0x1604299473d840a 0x14c62ca85308a67 0x126c27485690b35 0x13ae25884ea89d3) (w 0x191239fc19903c5 0x14c429d4741874e 0x1d162c7858c8e87 0x412257c4af098d)) (q (w 0x1a140a044c781aa 0x1d2628782c68e8f 0x12a609984a909a5 0x134e1fc83ff08d9) (w 0x1d2e1448025050d 0x10da3a6c0d50211 0x24c083474f834a 0x1d4e0ae81e48ea3)))) (q (q (q (w 0xd223aac2ef0691 0x1ba429a475785d2 0x18aa3acc38f080e 0x18023adc5fd054e) (w 0x1d6e3ad82ad054a 0xf4631783d10bf9 0x104a3aec32b0775 0x1064203475f82ba)) (q (w 0x11623b1c60f0ec3 0x183c20c87630a9e 0xf1c1e586068a9f 0x184c1ef86108ec7) (w 0x1c23b3c3cb0ecb 0xf2c30647698466 0xfe41ff846a8ed7 0x1dbe0d181e28edb))) (q (q (w 0xa1a2cec5450b39 0x159a3b8c297042a 0x10dc1f64567895a 0xe9c3184773804e) (w 0x6f40e584368eeb 0xff419a844a8eef 0xb2c16783648ef3 0x1df62ca85568ef7)) (q (w 0x1dfe09a813b04e9 0x14a2b8c5810ae1 0x16542b647818042 0x23c08981028b2b) (w 0x15de25885768f07 0x1e16323814d0d21 0x15b23c3c5950ac1 0x15ec246456d8e5a)))))) (q (q (q (q (q (w 0x8bc11b82888e5b 0x1e263a2857c846f 0x12723c5c19703c5 0x4265878d8b0e) (w 0xebc245478f8266 0x15be2c7856e8f23 0x1e4e23185950af5 0x1c23cac28f092d)) (q (w 0xc4400d40718706 0x1e6608d85ce8f2f 0x127624f849d0001 0x10b224fc1170209) (w 0x1192259c4b30aae 0xf2433f455788ee 0x1e761e486428f37 0x19d23cfc0d9077d))) (q (q (w 0x12c428347a18792 0x141e13087908963 0xfaa3c8c14d0811 0x12b427d43eb87f2) (w 0x13ee196834a895b 0x1e8e01280270871 0x12323d2c3290695 0xf2c30247a78832)) (q (w 0x1c5419487a98792 0x1eb60d281e28f57 0x119a3d7c35908b1 0x9408247b1841e) (w 0x14ac2c384ca8f67 0xf2c30847b58266 0x156e2b4855a8f6f 0x6f60de81c303c5)))) (q (q (q (w 0x15520e1c17703c5 0x163c2ac44ad895a 0x98408d85d08aab 0x1ee610080528ab3) (w 0x19523ddc4b104f9 0xf2433d47bd8792 0x9841e487988f7f 0x14ae2c3852a8f33)) (q (w 0x143c290c5870a41 0x115a3e0c2c70632 0x14c42b047c383d2 0x1f1e1b983c48f8b) (w 0x154a3e4c43d08ad 0xbbc1a545538b02 0x1ece3d981e28f97 0xf7c27e857708cd))) (q (q (w 0x940f145778492 0x1f3e01383468f9b 0x143a3e8c1a703cd 0x1e3616380010f1a) (w 0x1f4e103820d0f1d 0x1f56019829f01d1 0x11b23ebc0d70209 0x86c14647d987ba)) (q (w 0x1f7614c828a8fb7 0xb4a1f4c3f907d1 0x19f200bc139002e 0xf2431747df8792) (w 0x1f8e1ac83da8fc3 0x15aa3f2c0270695 0xdcc1ce47e78a8a 0x1fae19483428fd3))))) (q (q (q (q (w 0x1fb6314803f0b55 0x3f23f7c1fd03c5 0xfaa3f8c3cf00f6 0x11dc37347f3881a) (w 0xefc01383ba8feb 0x105c23a84868fef 0x10aa3fcc40f08d6 0xc1c00e47fb887a)) (q (w 0xf6a0c1c1830ffb 0xa1a3ffc38f0e86 0xf6a400c235047a 0x1b3424646d38da6) (w 0xe82366c419075e 0x70c0f3480385de 0x20162cb849a8387 0x150a08cc119020d))) (q (q (w 0x9c37e45438fce 0x201e18e86c08fcf 0x114a404c21b08d9 0x412405c41b06ae) (w 0x334082480d8196 0x1b4e36980fc901f 0x1f6a408c35108a5 0xd3c1ed47db8352)) (q (w 0x204e08e8100869f 0x14da080c0730201 0x16761c7849b0b3a 0x16362c6858f0b2d) (w 0x125a28cc519058d 0xaac31445978b16 0x166e2cd849a902b 0x167229bc5450a6d)))) (q (q (q (w 0x167a2cec0890556 0xa0e24d82830962 0x18ca40bc3bb0c65 0x41240bc817065e) (w 0x143427e48198216 0x126c122859f09fb 0xb541a683429037 0x126c2c68496903b)) (q (w 0x207e1a3862e8b1b 0x922410c11d020d 0x8d423f482389fa 0x94a412c46b08e6) (w 0xf9c412482782c2 0x114c3e283889053 0x3f23e2c35105ba 0x1f1440f482b8112))) (q (q (w 0xccc19a87750832 0xdc431882d3078e 0x10ec31b863306e6 0x1f1631c881706ce) (w 0x143a2c9c5930935 0x143e16385490b0e 0x94a40fc4190805 0x941e0482d84da)) (q (w 0xdc416983330872 0x144c163482f87ce 0x20c6178840e8a27 0x1bbc20a4833882e) (w 0x20bc31946ef881e 0x1f1631b87c5102e 0x1416282858f1009 0xcb41a3458f8502))))))) (q (q (q (q (q (q (w 0x20d618f8346905f 0xeea28bc517058d 0x15fc24348378646 0x20e606d83c48aff) (w 0x18aa41dc0890489 0xa4219483d8546 0x234083483f886a 0x1416282827e9083)) (q (w 0xeea40ac8150bf9 0xa6c1444843865e 0x211e177839a908b 0x102a424c1430809) (w 0xffc23e440b87f6 0x8ee1ff823a88fb 0x108a23fc3ff08fd 0xfec213442387f6))) (q (q (w 0x112e1fe844a884f 0x1122223c3fd088d 0x4ac0c9444987fa 0xb9e15f82e68327) (w 0xc6218dc2c10635 0x4ac0ca43198582 0x84e0968212832b 0xda21b5c2c306d5)) (q (w 0x4ac0c843698586 0x55609481548323 0xb920a9c12902a5 0xafc17142e5857e) (w 0xf8e09783e285c7 0xf921f0c12f07c1 0x1e643d443e5825e 0x20ae155882a8f33)))) (q (q (q (w 0x1b4a3ffc3c70ffd 0x129400046d38796 0x129e2538000894b 0x2250c4a10001) (w 0x132c09940018946 0x132e26681328947 0x4ca266c4cf0265 0x136c0ba413389a2)) (q (w 0x133e27381b882eb 0xb1a0dcc4e50371 0x145416344d18a22 0x126e2cf849a858f) (w 0x133a0bac58102e9 0x151425f44cf8ad2 0x130628684c0897f 0x146a26dc5870a91))) (q (q (w 0x161c26a44e58b0e 0x13762c384dc89ab 0x1282268c58909a1 0x15e426544a18af2) (w 0x139e2bc85128997 0x225bc55f096d 0x157c26640018abe 0xb1e2af82c6899b)) (q (w 0x145a252c5390949 0x142c25c450d8a72 0x136628584d88973 0x13c2271c50b09c5) (w 0x142c28144f18a16 0x129e28584a68a07 0xf821f1c2c507c5 0xb141f243e1858a))))) (q (q (q (q (w 0xf8e1f883e287cb 0xf921f0c3f107c1 0xfe41f643e587e2 0x102e0be840a87db) (w 0x1dca285c3cf1055 0xf3c2ce4511804a 0x145624784528a27 0x18ba28bc321068d)) (q (w 0xbec371451b8082 0x14e62c9845685f7 0x11ca279c4a509e5 0x166a1bec46d06fa) (w 0x151631d87fb0ab6 0x21e0438081094d 0xb5e16f82d70f19 0x11ba16fc0c90209))) (q (q (w 0x129c297454988fe 0x157e0a184128a5f 0x151229cc43d0a71 0xd9c1df456987ba) (w 0xe342c0c0c50af3 0x1c2425780fc8b0f 0x15463a285508b13 0x167621c81c10895)) (q (w 0x6d4371459f8866 0x125c212841f0842 0x15842c5845308ae 0x20ae19483c08ee7) (w 0x212e299870b071d 0x1fda426c027077d 0x10f42c6484f86da 0x214622186e28b1b)))) (q (q (q (w 0x114a2c9c59308a5 0xca42cf4853887a 0x215631b81408b3f 0x1042173c00905cd) (w 0x216620b88578286 0x134419f851d05cd 0x122242dc3ad07a6 0x2176210845902de)) (q (w 0xebc2f181210b8d 0x21861bc839a90bf 0xcfa431c3e108c5 0xf9c21942e785ce) (w 0x219e176841290cb 0xf02434c80f0bf9 0x205a435c0d1065e 0x205a436c38906ce))) (q (q (w 0x205e31b82d306e2 0x21be22b81b5092d 0x118c11281330886 0x107c286854b07c2) (w 0x11dc3fa885d090e 0x1d142cc86c30ae2 0x21c62cd8567100a 0x21ce229848f090d)) (q (w 0x18f443682d50d95 0x18b431a842910e2 0x18e42cc85330c2a 0x8a40da829490db) (w 0x11dc3fa84970ee6 0x1dce2128190852b 0xf8c21681af0266 0x18ec21e8457052a)))))) (q (q (q (q (q (w 0x1854316863510da 0x20143a285550daa 0x10642a5859b0ace 0x139c28684df0a12) (w 0x21cc20b8421083e 0x1664361862d0c6a 0x1dd41a8859b0ace 0x19c1b4486d8c62)) (q (w 0xf82439c46308c2 0x3441e048758a96 0x21e614e814090ef 0x1fda19fc31b067d) (w 0xa5422b487b86e6 0x21c4273843d0a12 0x121c1a886d1083e 0x18d443d863d08ee))) (q (q (w 0x21b431986150c5a 0x1d142cc86c30daa 0xa562cd8567100a 0x18d442d831710ed) (w 0x18ea284c3850c5a 0x18cc28483df10d6 0x15c429488730bc6 0x1d2429585990e12)) (q (w 0xe14316863508ee 0xb541cf4509875a 0xa54284886c90b7 0x18cc436887b0c7a) (w 0x142606887c6852b 0x2fa435c013030d 0xb24225486d8ed2 0x219421c87c50382)))) (q (q (q (w 0x11d4236487187ce 0x1054182841090e7 0x8f611e847e90fb 0xa2c43fc231043d) (w 0x33c1454881851a 0x1cf2442c1a91107 0x1cf61df846f018a 0x221e14c819f0515)) (q (w 0x222616582ed10c1 0x222e102836708c9 0x94a446c3170781 0xf74439488f8436) (w 0xcfc290874890e7 0x22460af8410867f 0x96412b822f0441 0x224e1bd86b084b3))) (q (q (w 0xeea44ac3670775 0xc9443b489786ee 0x43403d87fe9133 0x128c26e81909137) (w 0x16642b88460913b 0x86c0cf8286913f 0x228e28783e29143 0xf92452c35110a5)) (q (w 0xdc029450f8a1e 0x22a610d8826914f 0xf94455c4db0945 0x167c1678896915b) (w 0x22be1948346912f 0x100a458c2ef081d 0x225a459c2d507be 0x150c22b48978652))))) (q (q (q (q (w 0x22de19687ca916b 0x22ba45cc82f0c5d 0x10cc21c81c10ef2 0x22f618586ee9177) (w 0x14721a1c32b0685 0xca435948bf89a2 0xb9600482e48d67 0x104a438c32910e1)) (q (w 0xd3441748c1882e 0x23161ae882e9187 0x23141a3835b102d 0xc7c36048178652) (w 0x231601381048d83 0x8c410e48c78696 0x232e3e781049193 0x2336229854307b5))) (q (q (w 0x15142b3880b0f81 0x18b431a83df0b36 0x151631d843d052a 0x166429982e5071d) (w 0x14643a484e5010e 0xf6a043c3d306ae 0xca443b42e5874e 0xc2c44c82d28f83)) (q (w 0x18e4458884f0eaa 0x18dc3e083ed0a8a 0xa5431786330bc6 0x21c1ed47558c7a) (w 0xa5430a862d0c6a 0x15143ba86d50a76 0x18bc3aa86310f82 0x18f42f18633052a)))) (q (q (q (w 0x18561b3875c810f 0x1b5429d83a70fc5 0x454080838c909f 0x213c38485a90a6e) (w 0x1d543188633019a 0x18cc06683bf06ce 0x1dd42f180870bfa 0xdcc3ae40878eaa)) (q (w 0x18cc04382950c5e 0x1cbc38283da810f 0x45619583468203 0x14ec1ed8755869a) (w 0x18cc14a862f0daa 0xde2043c0870eea 0xc3c377484f86f6 0x15fc1ed4877881e))) (q (q (w 0x1f8c2a184588aff 0xcac35a454386b2 0x18dc1b8880705a6 0xd0e1778342900f) (w 0xe22434c10f10d1 0x105c20782d50c2a 0x1b5429b856108a6 0xd0c318843d0e12)) (q (w 0x18ec04383d707aa 0xa543178633115e 0x15162a286388c2b 0x18cc45783ed0c2a) (w 0x185631e82950c5e 0xd0431888950711 0x105c20788b105aa 0x1b5429b856108a6)))))))) (q (q (q (q (q (q (q (w 0x18ec1f6843d0e12 0x178c1eb83d50f82 0xa543178633010e 0x18bc3e085450c2a) (w 0x18f42f18633052a 0x1b0c2b487f88a8b 0xeec2cc83170682 0x17f408785a9100e)) (q (w 0xf540858871101e 0x178c2a28087022a 0x15a614a862f0c66 0xa5431781150c65) (w 0x6bc27881f4822b 0x202c217841d0a32 0x15842aa845308ae 0xeec18b86d5100a))) (q (q (w 0x18ec169843d06e2 0x16a440b835b06ba 0xf5c31686350c6e 0xa543178545010e) (w 0x42c43441af8c66 0xa540d78114852b 0x18e431985e3010e 0x81412940878ad2)) (q (w 0xd6445a87e2822b 0xa5620c86c6835f 0x34c1df888b0511 0x13c623d8850883b) (w 0x214426d822510c5 0x125c20f843d0e92 0x11dc24584870da2 0x14f43a2853b0b2a)))) (q (q (q (w 0x123229ec53f0d86 0x11622a2c42104ca 0x4ca2b4c357083e 0x69414646158452) (w 0x1b1e06b86468c5f 0x21423e0c3e70871 0x1f223fcc41f0842 0x45c2f2480783de)) (q (w 0x190a363c6c7020a 0x31c25348178092 0xa2c118828c90c7 0x21c6325814090d3) (w 0x222e1c0837b08d5 0x22560e1816303cd 0x1b1c2ff48b5834e 0x121a468c10f119f))) (q (q (w 0x5fc3fe48d38d86 0x21c246ac05500b2 0x101a46bc29f053a 0x167236ec48d0dba) (w 0x7822cec86507ce 0x34c2f248d982b2 0x9cc43848db8c8e 0xbac16948dd84e2)) (q (w 0x237e1a387a885d7 0xeea470c14303cd 0x1d8c38a82d306da 0x1c543d4832b0ed6) (w 0x237c3d4835b06ba 0x238e0a1841491bf 0x1c5239dc73b0f4d 0x237c3d3c7a90656))))) (q (q (q (q (w 0x23962a9840491bf 0x239e38a875d0f51 0x114a474c20f08c5 0x11dc20c84610f0e) (w 0xe4e1c986f288c3 0x1d9c1ac843d08c1 0x239c1b383730c26 0x169438a87630f6e)) (q (w 0xcd4417446191be 0x1dac17482d30ecf 0x1eac3d484330ec6 0x1dac3bc87ea8ed7) (w 0xfac21984390382 0x1ea43b1837306da 0x1ea23b5c7ab0e2a 0x11843b587150dae))) (q (q (w 0x1f2c30744618802 0x1d8c3d387a908c2 0x12b6256840888c3 0x78a1e5c3cb08c1) (w 0x213c1cf44618576 0x11ac11a821c8e2b 0x9444a476388e6 0x41c01284608ed7)) (q (w 0xd24449839e8f4f 0x1eae22084968f53 0x22523dbc0c9093d 0x941a5884f85de) (w 0x237e08280271127 0x1e84473c7d70795 0xe7418182f291d7 0xdcc23942f38742)))) (q (q (q (w 0x11ac11a847291db 0x6c43c7423586e6 0x8d410e847291df 0x68c440423586e6) (w 0x1e8406b83ca91e3 0x23d608b85ea91e7 0x23ae1e588eb0792 0x95a47bc2b50515)) (q (w 0xcac1e048f982ba 0xf2c06b88eb11f7 0xf2c3d3810891fb 0xf7c256824891ff) (w 0x8742398695041e 0xe640b183e9026e 0xd2c16a871705de 0x50c0d380290d26))) (q (q (w 0x1dbc0f281e30cb2 0x191c03984990576 0xf1c34088ff0126 0x237c1e588eb11fa) (w 0x23f434088ff0126 0x12b61e583c711d6 0x1e8417788c70795 0x5f40af47178e26)) (q (w 0xf2a463c40f082a 0x14a46fc7130ea2 0xebc39d48eb856e 0x174c39dc49904c2) (w 0x5340838073011e 0x1c5c34888df0c8e 0x1c4c25683cb0c66 0x1c5e17784148e27)))))) (q (q (q (q (q (w 0x17b246fc2d50811 0x239c38948fd901e 0x239e17788c68e27 0x4dc0bc822104a9) (w 0x17ba12cc25902c2 0xf2c064c0d70192 0x174c0a6873a91ff 0x23c03984ad0c66)) (q (w 0x1cee1e588ff0212 0x22fe15f88bf05c5 0x1cec480c8ff11f5 0xf2c47f87190d8e) (w 0x240e2b784648e77 0x90a482c4eb03b5 0x22c434c4907841e 0x16d2484c3f907f6))) (q (q (w 0x1c4c1e5811d100e 0x63c218877d0ac2 0xd3418b88f70cb2 0xf7401487130692) (w 0x1c64463832d0d26 0x12b417783cb11fe 0x1cec48086910f96 0x1cec25686328e77)) (q (w 0x1ea4401473b9202 0xe4a3d4c2ef0f96 0xfc43c7439386f6 0xbbc209478f858a) (w 0xc3c182839e900f 0xf2c4798108860b 0xefc3d048f38e76 0xf2c47980ff0e76)))) (q (q (q (w 0x5342bb48f78e26 0x231c3df45778932 0x6a43ef83ed0aee 0x81410f82310516) (w 0x3fc03984ad0fc2 0xf2c049879d0e26 0x1e6c479839906ce 0x1cec3d088f706e6)) (q (w 0xa3401483c0895b 0xf2c38980ff095a 0x3fe39d87a111e6 0x13dc256c56f0aad) (w 0x1c4c24c8799048a 0x1ef4107836700e6 0x1e741b9879b01fe 0x23dc1e588f30126))) (q (q (w 0x9f207fc73b0f42 0xc8c1e044f78922 0x15de0e5844a8647 0x122239dc3a310b5) (w 0xc14211479988ee 0x1e761dc839c8f37 0x17b238fc71f0ead 0xf1c38987a1822e)) (q (w 0x125a07fc3cb01fe 0x50c0ed43c78f12 0x81c148827c8797 0x10f424b47138546) (w 0x1ef611882208f13 0x10e23dfc3df08c5 0x1692199c4350666 0x16c23efc0430092))))) (q (q (q (q (w 0x1f863ef8605007e 0xf44043485b80ae 0xd561aa845887a3 0x17fa466c3511199) (w 0xe32479c2ad0552 0x1f841e848f78112 0x10d42bb828a87a3 0x1eec24d45778666)) (q (w 0x64425284e08f77 0x23fe0fe85be8323 0x502480c6a10281 0x502485c1fb03ee) (w 0xa8c323490d8cba 0x13e42ff490f8cb2 0x20f6154883c89f3 0x244615582a70c7d))) (q (q (w 0xa2a40ac8f31029 0xa2a479c0d50346 0x23cc42a819d01aa 0x23ce39f890c90ab) (w 0xaa41518855107a 0x244427c48558d8e 0x18343c581409223 0xaac3c588dc9227)) (q (w 0x215440a89111226 0x9c413982b7055e 0x18340a0478b84de 0x1e4e3c9848890ab) (w 0x10f420c83c70911 0x11b41be823a878f 0x5e60bc81e48477 0xbc20dec1bd0515)))) (q (q (q (w 0x65c0de491590fa 0x245e1d785c0837b 0x21c248cc3af0ba5 0xf8a48dc90d0546) (w 0x247e254891d8a9a 0x1e72490c21f0511 0xde616482cf06f2 0x19d211bc2371241)) (q (w 0x19fa3cec5b50086 0x11dc353492188ee 0x249623b85be9247 0x18c2493c21f0519) (w 0x1932494c6450552 0x41440a492b87be 0x16a415485aa925b 0x205406a892c925f))) (q (q (w 0x24c621e81ae925b 0x1792499c76f1259 0x131c49ac5df0556 0xaac40685c2926f) (w 0x21c249cc9370b92 0x24da49dc8550556 0x864478893d819e 0xaf40fb81fb1276)) (q (w 0x24e4496878b0536 0x24f41444939926e 0x203449b829b1272 0x236c145480d926e) (w 0x6bc21e864f034a 0x7f42d5810d075e 0x24b424c82bd03d2 0x1d2a46dc2ab101a))))))) (q (q (q (q (q (q (w 0x236e14b88db045e 0x24b404e817904e9 0x17920bcc8db101a 0xaac0bc82bd0536) (w 0x7dc0fd893a82f3 0x131c49688db02f2 0xebc08881ae82f3 0x24de04a839c91b7)) (q (w 0x15a4245854509e1 0x150429f85670d86 0x9841d788db0e1e 0x12640f481fd0b4a) (w 0x17ec2ff880d125a 0x131c0bc860b0c06 0x4ec48941799266 0xbea2a2c1c7026a))) (q (q (w 0x114c0da816f0452 0xd8a17dc455092e 0x17f21b0c3610592 0x106422a43638fc2) (w 0x20142aa842c8ad3 0x244e06983be901b 0x109a2c9c43d0b25 0x63c216430f861e)) (q (w 0xc7c3b38864925b 0xc7c196859c863f 0x1d9e02b87de863f 0x16723efc32f0c11) (w 0x8ec12a42cf859e 0x109c44882171267 0x6143b34891826e 0x8740ad84110302)))) (q (q (q (w 0x224423f885508da 0xb4c19a88250732 0x8417885fd059e 0x181430681a70352) (w 0x10e443281c1063e 0x15a0c2c3e70fbe 0x13a40ed87e103d2 0x6a401085fd0eb6)) (q (w 0x1f7c21c8189034e 0xc7c1e683070602 0x61443e814305da 0xb242ce418587ce) (w 0x10540be8029084e 0xb3e0c286cb07ce 0x11fa18fc3a7090d 0x87219ac46d06fa))) (q (q (w 0xf3609d815d0a8a 0xb3c21c832d10b5 0x11b41e685fd07ce 0xb2c185831308fe) (w 0x1b2c20a817d084e 0x7340e3813b030a 0xb3c21a83330896 0x1bac2cd418587ce)) (q (w 0x7dc0f142cb87be 0xf363c580bc859f 0x24422a2c30b084d 0x1b2e15182770d8e) (w 0x1bae1d383af0ba1 0x1d9e2e783a90ce5 0x125a3efc56108a5 0x1ba4202456d8ada))))) (q (q (q (q (w 0x154420248258ae6 0x216e11082528aa3 0x1c62448c3af0b85 0x224437580930f4e) (w 0x171a3d3c6cb054e 0x1e9e15287a7075e 0x1b1c420c11b1081 0x78a151c2a30f4e)) (q (w 0x4842ef49398336 0x242c14f82bc927b 0xdfc119876910aa 0x95c0ab893d079a) (w 0x181c048839d04aa 0x13e43ad860d074e 0xa9c3d3878b0546 0x2152151c2770746))) (q (q (w 0x78a27cc29f053a 0x35438c47a7834e 0x25061df85ee927f 0xe7c06083070035) (w 0x7fc10088709287 0x251603580c290e3 0x23da46ec26f11b9 0xfe428843cf879e)) (q (w 0x23361e488cc8a23 0x226a3c7c12f0f1d 0x4ac0c8489b8752 0x21461fa88508323) (w 0x13c23fcc3f30ff1 0x46c49e44f187ea 0x24f61ef840491ef 0x251e2d183530bd5)))) (q (q (q (w 0x252613682690281 0x20fa4a5c14303c9 0x9524a6c3f907fa 0xf74238494f8462) (w 0x12643ac495186ce 0x104443e84268eb3 0x10f40cd861090fb 0x159c22982a703c6)) (q (w 0x55c13488550b06 0x5743078419091a 0xa9c15186cb03ca 0x78c0df80588337) (w 0x66c1a6870f0b4a 0x1e2c13485c310aa 0x161439781570932 0x183c20c82a3091a))) (q (q (w 0xa9c36581e502ba 0xaf427c85de8337 0x7940ab819b037f 0xd1a0cdc2a70d96) (w 0x96c0df478b8052 0x7940ab82a70336 0x8b4456419b8d96 0x14fc36186d10a7a)) (q (w 0x66e3d9819a837f 0xd1c29ec02903c5 0x254e1a883590b62 0x25561a6819b023a) (w 0xd2c35a871905e9 0x5740f18029004a 0x13c217ac6cb03ca 0xb64278471982de)))))) (q (q (q (q (q (w 0x99429d86bb0ec2 0x1b341ed857f119a 0x17042fa85eb0832 0x255417a85e90bc2) (w 0xa8c24c81170236 0x1b2c0f2815d0286 0x1c6217ac19b0216 0x1d8422c848d05b2)) (q (w 0x14fc35d85670d86 0x15fc466853b0a82 0x50c151849907b6 0x10642fd86030216) (w 0x1b2c0f2815d0c1e 0xa9c17a819b06a2 0x14fe15382f50c0a 0x1b742c282d50201))) (q (q (w 0x42c1518499091a 0xb6c27841018832 0x12440df42db88a6 0x116422981f1087a) (w 0x150435d8567080a 0x1c3c132857f0a76 0x4842d285c306b2 0xa8c24c85df0246)) (q (w 0x182c2fd86030216 0x66c0a18419054e 0x1b2c0f2815d0c1e 0x14fc08082a705ea) (w 0x5740cd82f50c1e 0x1b2c15381e50286 0xd341a888b88203 0x6fe08b880e8337)))) (q (q (q (w 0x1d6c17ac5e30c66 0x40429fc2770923 0xa9429f4101854a 0x169446585b0854b) (w 0x40415381fd0576 0xd341ac8351054a 0xa4470854e8a7f 0x14fc0f482a705de)) (q (w 0x1b3616a82a50202 0x13e436ec06b01e5 0x42c08885df0b86 0x8c36686070ffe) (w 0x1cc1a4834705aa 0x7f42d2853f0546 0x4040fd81f710aa 0x153a366c2a5054e))) (q (q (w 0x7a412b814302ba 0x7dc42a82690a7e 0xa9c08082a503f6 0xd2416a87198d96) (w 0x1d7c30746cd8d9a 0x1c623adc2d505ba 0x9a447c860f05ba 0xa940fd81f710aa)) (q (w 0x1c6636582a70202 0x13e403580d101d9 0x42c08885df0b86 0x7f42d282a30ffe) (w 0xa940fd81f710aa 0x1ffe03982a70202 0x184c45cc47708c5 0x158410282170b2a))))) (q (q (q (q (w 0x105422c825307ba 0x1d6c307841702ba 0x1c643ff82d505ba 0x9a429f81e90c12) (w 0xa940fd81f710aa 0x1c6636582a70202 0x105c3af84190c1d 0x1c3c2a0856708b2)) (q (w 0xa8c24c80910b86 0x7f42d2853f03d2 0x1b2c1538101054a 0xed406883228eb7) (w 0x170c30485df079a 0xf6c38787650216 0x15ac35d872f080a 0x50c20c84590ac2))) (q (q (w 0x95c30782170466 0xa8c24c88f904aa 0x1694306853f03d2 0x7dc42a826903fa) (w 0xa9c08082a503f6 0x85c1f643238d96 0x104412983cd8fa2 0x105c20c860f02ba)) (q (w 0x1c3c2a0856708b2 0x181c19180910b86 0x7a415184990e32 0x9a40fe85a50a7e) (w 0xa940fd81f710aa 0x181436582a70202 0x1012366c2a70d9a 0x254420247198fb2)))) (q (q (q (w 0x158429886bb071a 0x10643ad84590c0e 0x5742a7860f05aa 0x95412980730286) (w 0x7a41518499042e 0x7dc42a82690a7e 0x1b2c08082a503f6 0x117c243475f854e)) (q (w 0x1aec361838d080a 0x181c2b085650a62 0xb5420c875b08b2 0x50c0ae854f0c1e) (w 0x7a436582a30932 0xa9c29f82a50202 0xddc3ae454f80e6 0x1c3c2e186090122))) (q (q (w 0x1b2c2d282a30932 0x1b343bd8361054e 0x1d6e152810103fa 0x183c43e87d107d9) (w 0x15042b384590832 0x14fc0f4854f0eb6 0x184c152810103f6 0x1b5c304454f854e)) (q (w 0x158435d84050eca 0x50c1bb841908b2 0x23e412b83230c1e 0x9a429f81e90a9e) (w 0x1b2c0fd81f710aa 0x1b343bd8361054e 0xc8e152810103fa 0x11d40ae82950c1d))))))))) (q (q (q (q (q (q (q (q (w 0xc8c10b875f04a6 0x9a429f81e90546 0xa940fd81f710aa 0xa5636582a70202) (w 0x112a153c8d30ac9 0x1a92191c4350666 0xa9c22c43338832 0x14fc08081e90546)) (q (w 0xdde48a8414854f 0x4122a7c32d0df9 0xaec08346cd8576 0x16fa3adc2950202) (w 0x117c23885dd0e1e 0xa54046840507ba 0xa94080814303fa 0x1cbc35d86cb04a2))) (q (q (w 0x14c41c683670ad6 0x12643ad80730ac2 0xa9e15384750546 0x117e2dd870f0bb1) (w 0x7f414a808d054e 0x1b2c152810102ba 0x12643ad856b0e5e 0x106422f42a78546)) (q (w 0x12642b5872f054e 0x7f414a808d0546 0x1d6c152810102ba 0x19b43fc42a78d96) (w 0x242c11184190c46 0x116422b84190d32 0x57429f81e9054e 0xa9e36582a50202)))) (q (q (q (w 0x11642b5872f0e1d 0x16cc2e886870832 0xa8c24c815d054e 0x24c046853f03d2) (w 0x7f414a86cb0eb6 0x1a2a151c101054a 0x9436642a788ee 0xa54152810103ce)) (q (w 0xa5c0a041018546 0xa5c3a542958532 0xa9613286e28547 0x8ea22fc09104a9) (w 0x56c1f444718436 0x86c447853f866a 0xf7c2a884968ad7 0x5dc4474551887a))) (q (q (w 0xfe44a446cb9152 0x1d6e23b86a08d9b 0xfe40a0475d8282 0x1d9610a81408ebf) (w 0x1064231878708a9 0x6c444e478787be 0x10f4446842e8fb3 0xa2c0c481a50c9e)) (q (w 0xaac32347ff81a6 0x9c145488d8c12 0x233620c84889197 0x234e30882ab0c9d) (w 0x6940bc82b103c5 0x1d3c46588151222 0x10ec21e88d3034a 0x5e2158c911102a))))) (q (q (q (q (w 0x20523a7c9110576 0x11aa3a7c74f03c6 0x1df43ff446b86e6 0xd641d783db0a76) (w 0x48c09085ab0b92 0x126449a888d0536 0x205448881790216 0x223406983c08fff)) (q (w 0x23dc0bc488d926a 0x232e3ff82ab1222 0x48c2d288910fc5 0x24440bc810b0932) (w 0x24d404e87ff0556 0x10bc18b888c91c3 0xac4470853b0efa 0x1d3c0d288d30312))) (q (q (w 0x170a158c8151222 0x1ffc15582b11196 0x1d3e3bc882e8563 0x1ffe0ff82010ec9) (w 0x162441c29b1105 0xd64367488d869a 0x177a465c499075e 0x220e08086011106)) (q (w 0x1e1a469c2990645 0x10642a848e1887a 0x71c21a455188ee 0x7bc2d248f98646) (w 0x24d60c0887c922b 0x95412b815b0ec9 0x941e086089293 0xdda441c8830052)))) (q (q (q (w 0x1064202437782b6 0x255614d85de92a3 0x184246cc1fb11b1 0x23624abc613030a) (w 0x83c12248d9834a 0x15b62b6846292b3 0x1f1e01280290f8d 0x256e08081790b95)) (q (w 0x5023abc75705a5 0x1a740a045d78bae 0x257e3af833492bb 0x19e40a0496184da) (w 0x19ec0a6864292c7 0x1246248808692cb 0x17420b1c16303c9 0x193a4b3c08900f2))) (q (q (w 0x241a4b4c63f031e 0x1ec32249078202 0x5024b3c9670b92 0xc5c217496b8d32) (w 0x2416482849a92db 0x25be2df803f0c25 0x166a4b8c373077d 0x23bc0ed49738202)) (q (w 0x25d612d82bc91df 0x78a282c1010a09 0x25de0d282870566 0x78a4bcc20d0491) (w 0x110c24b497b91f2 0x11b42a684750952 0x9f24bec3dd07ca 0x4ca4bfc1010326)))))) (q (q (q (q (q (w 0x8b61fb816b045a 0x24b24c0c2ad1105 0x92c0f04983887a 0x6743834985850e) (w 0x5e432a49878532 0x50c43e49898202 0xa8c2b588a89317 0x24a432b84710436)) (q (w 0x1b524c6c1d10202 0xd1c339498f81fe 0x10642298811069a 0x10a44c6898f0ac2) (w 0x1a2c20083dd062e 0x20d42cf499187be 0x20d61a683510ce6 0x22b623b847b1159))) (q (q (w 0x1a024c9c1a512f5 0x1a241ee8459106a 0x3fc2cd85670832 0xeb423b850e932b) (w 0x195a287c48d0912 0xaf4112829b04fa 0x1bac1d6812110a2 0x123c21a86e50312)) (q (w 0x17b441a84530876 0x1a241ee861d0d02 0x96c0f4849b0962 0x166c2b3850f02de) (w 0x106407f85990d86 0x20d64ca86670d06 0x22b437283ad0a19 0x20d411481b50266)))) (q (q (q (w 0x1b0c4ca850f02de 0x187434186670b32 0x20fa41ac0ff0832 0x265622a88ad8876) (w 0x265e23a8809054d 0x266636888410dd5 0x16cc08e88fd0d01 0x26544cdc1ef11fb)) (q (w 0x265c4cc85830ace 0x264c31889291302 0x20d408086570832 0x191241ac3dd0d12) (w 0xf4c24649998486 0x25b24cec0ff0b26 0x78c1a3896d8312 0x74c3858406933f))) (q (q (w 0x267c3188991085e 0x156c339845503d2 0xd341a885670dd2 0x10f407f85930b36) (w 0x19ca385c419106a 0x46c0bc4991933e 0x26864cb86eb0562 0x40432b84890e42)) (q (w 0x106422a85650d86 0x68c4004721887a 0x268e404821b066a 0x1914158855902f1) (w 0x268e08086571346 0x195c24489a10919 0xd344c8448d8202 0x1df42b384531022))))) (q (q (q (q (w 0x7a4246857b0b06 0x18c420c89a30e42 0x1a2c385898d087a 0xf7441a842907be) (w 0x6540ed470b8802 0x6b40c48322832b 0x20d64bf827d0e43 0x20024c6c32f0871)) (q (w 0x202410d83350352 0xd3e1d6834e9003 0x202638587530d0d 0x228a4d0c54b07c5) (w 0x125c22a82fd08ee 0x247a4d1c43d0f92 0x24d248fc47708f6 0x1c9e3a9872702ba))) (q (q (w 0x5560ed800702a9 0xa2a49ac3571145 0x25b606983c112da 0x76a005c00b02a5) (w 0x7ec404485990b2 0x1a1c1ee815d10fa 0xa4c25448098e16 0x814103868b12fa)) (q (w 0x10440a18243120e 0x143c2a684170842 0x1a1c1ee861d07c2 0x15ec2c5849b09fa) (w 0x199c341870b131e 0x7f44cf49a581fe 0xd6433985b3133f 0x1f241a68351134f)))) (q (q (q (w 0x202432289a5087a 0x263c2b089730ab6 0x107c28649a581fe 0x143c4d5c54b1353) (w 0x1c2c4c7857b07c2 0x1152287c6670d06 0x143c21e818f10b2 0x25cc39b89a50c62)) (q (w 0x3fc385868707ba 0x116a42cc98f0ac2 0x125c286848306ae 0x12a222dc2930886) (w 0x26524d2c25f04ba 0x12a24d6c411082e 0x10d421d84250e3a 0x26b40a181db0312))) (q (q (w 0x25cc39b87270c62 0x153422d89a50c8a 0x199c34483e10a96 0x1a1c1ee861d0d06) (w 0x162c2b080ff0e16 0x1b8a22dc859131e 0x11541ab82930842 0x10f43e489a3084a)) (q (w 0x263c2b0858b08b6 0x1c2c30e86830cce 0x1cde0c4890488b7 0x76c0c487cf0515) (w 0x10440a1899f0c62 0xa3c20b86730b66 0x11541a6835106b2 0x13ac2ad87c91346))))))) (q (q (q (q (q (q (w 0x126c2cd85610b16 0x1a0c333843d0daa 0x3fc385868707ba 0x26b242cc45b0cae) (w 0x268e385868707ba 0x13a40ed87210329 0x263c2b089a30286 0x264c2a6863109c6)) (q (w 0x195c42c868907c2 0x3fc38583dd08b6 0xf8c4d5899c832b 0x195c0f28143120e) (w 0x7a438586830cce 0x143c24d84fd032a 0x15ec404864501fe 0x8143a5445b931e))) (q (q (w 0x116c0ac8243052a 0x50c34288090c8a 0x13f44ce84170822 0x15ec28780ff0936) (w 0x1c2c34383dd131e 0x89c1378998852b 0xa3c0928133057a 0x1b9c24b86eb0a1a)) (q (w 0x7ac0f7891f0b66 0x10440a182950c62 0x267420b841f0842 0x143c21e849b09fa) (w 0xf7430e86830cce 0x7a407f870b0d0e 0x263c2c5857b032a 0x83c4be82a6852b)))) (q (q (q (w 0x110c41a8497040a 0x12c412e89a5036a 0x1c9c32b849b0c8a 0x187434181d11326) (w 0x162c07f868707ba 0x65414a816f131e 0xf842a684e30d12 0xeb4243445b8e16)) (q (w 0x10ec24b44e38a1a 0x247c2548229107e 0x153422d863103d6 0x1874341868907c2) (w 0x263c2c5870b07ba 0x116e0ca829502de 0x164c452834d134d 0x3fc2cd855b087a))) (q (q (w 0x14340da861489d3 0x5bc20f8483092e 0x247c1e984868a1f 0x164c274863103d6) (w 0x199c22d843d0a1e 0x3fc385861d0d06 0x263c2c5857b0ac2 0x6560ca829502de)) (q (w 0xf7424686c51329 0x1a0c33389a9032a 0x1c2c1f0854b0d12 0x264c31889811336) (w 0x65408086570d12 0x1b0c271429587ba 0x1a0c33389950aca 0x265c38583e10a96))))) (q (q (q (q (w 0x195c34489931252 0x116e1ee81950202 0xd341a8882f0ce5 0x199c4d4845a891b) (w 0x1c2c1f0854b0d06 0x23414c894888b7 0x98c08e85d1057a 0x7ac0f784a90b66)) (q (w 0x96c22d81e903da 0x18c44948981052a 0x1a241f089930a9a 0xf7430e86850d06) (w 0x40432b870b0d0e 0x236c2d94295832a 0x5e408d811d0ba2 0x40432b84990562))) (q (q (w 0x174446d88fc88b7 0x1c9c31889811082 0x1c2c34383dd08b6 0xa5421e81950932) (w 0x7cc0f8891e852b 0x4742e885b31196 0x5e408585590236 0x187434186450562)) (q (w 0x26020f8c1010cae 0x7c439386311336 0x1c2c34383dd052a 0x34c4154195832a) (w 0x128c26a815483e3 0x1a040f885ec852b 0x1a2c15388e883e3 0x135606985ec88b7)))) (q (q (q (w 0x15ea271c7530c89 0xa3c15e44b38966 0xd444cf867289d3 0x159c2ad87c9069a) (w 0x1e9c344843d12e6 0x156c216450f81fe 0x10f40c4880c8ab3 0x1b1634481e30c2b)) (q (w 0x65428786571326 0x1c14339450f81fe 0x116440f835105aa 0x10640ca85670dd2) (w 0x1a22382c0ff0b36 0x16cc1ac85390f4e 0x1a22287c0ff0a1e 0x7741ac88f90a72))) (q (q (w 0x7ec0fe887d0b66 0x3fc38286870a1e 0x15bc22d84e28a1f 0xf9c0ca80ff100a) (w 0x138e3d686570a1e 0xd341a8855b1321 0x1a2421e85390b36 0x115a271c0ff09c6)) (q (w 0x159c287c4590ff2 0x3fc30e86670b36 0x88c0fe85b306b2 0x138c0fd81f70e8e) (w 0x138c382868689c7 0x138c0f487a689c7 0x7a407f81950d8a 0x4943fe44e389c6)))))) (q (q (q (q (q (w 0x16cc207805700b2 0x11541a68359082e 0x10ec09a81cd08ae 0x76c0c484350646) (w 0x126c27589ad0286 0x138c318859b0ace 0x1bac24541cd81fe 0x1b16129825b04de)) (q (w 0x15bc22d81f10cad 0x116e0ca80ff100a 0x116c33983510a1d 0x159c30e86670412) (w 0x15bc34584630b36 0x65415380ff100a 0x10343d286808413 0x81410486450d8a))) (q (q (w 0x20142b7868b08c6 0x1b0c1f382a7032a 0x10da22dc0ff0b32 0x474382c105004e) (w 0x115c2d986070876 0x19cc1a880430092 0x50c0ed818908b6 0x81410486450d8a)) (q (w 0xf9c34582a708c6 0x126c2758195039a 0x20142b7859b0ace 0x138c31885990d86) (w 0xca434041cd81fe 0x109425447218866 0x107c0f885190cae 0x199c390843b08a6)))) (q (q (q (w 0x166c2b3861d0d06 0x230c07f88050e8a 0x138c31881eb03da 0x22f4189805a83e3) (w 0x181c20786ef023a 0x1a14355804905aa 0x114c16488328627 0x10cc0e0843b0896)) (q (w 0xd4418983170872 0x149c2b381f10ce6 0x7bc2d980ff0b36 0x7c62718631039a) (w 0x121c11283ad10a1 0xda2189c44f0912 0xc4c24b82270f6a 0xa9c44f846300ce))) (q (q (w 0x7ac0f883e70d16 0x1d1436181cd03da 0x199c40285990ade 0x3fc0ca861d0d06) (w 0x22ea033c4e30c62 0xd5c45f41cd8652 0x10ce20c845903e3 0x202a390c3ad117d)) (q (w 0x22fc32b820509ee 0x11d4153899708da 0x10cc0e987210dca 0x19140a780ff0d06) (w 0x11b62718631029a 0x11b41a881d708b1 0x159c374881f080a 0x65424d859b0962))))) (q (q (q (q (w 0x1064271863101fe 0xd4421941d78d0e 0x202a219c41908b2 0x1c8437288bf091e) (w 0x195c114827c88db 0x1b14189821b10a2 0x204416c84f10912 0x191421981d308da)) (q (w 0x50c0a6814f028e 0x1ba4361881f080a 0x166c2cc84b10ace 0x187434186670936) (w 0x138c31880ff032a 0x1a1c0eb83eb0832 0x17b2033c067029f 0x135434041d38536))) (q (q (w 0x6240e9828b03af 0x156c4c1842d0cae 0x3fc0ca843d0b36 0x1a2216cc4e30c62) (w 0xf2a189c2d9091a 0x7a447c89ad0312 0x13ac16c868900ce 0x18c42cd85670936)) (q (w 0x181a1e5c0ff09c6 0x76c02481890e0a 0x191410286c50286 0x1a2c104867308c6) (w 0x13c41e583e708b6 0x115c210841f0876 0x1874333831308b2 0x19c15d81e9032a)))) (q (q (q (w 0x126c27582d90d12 0x20142b7859b0ace 0x138c31885990d86 0x20c2033c14f01fe) (w 0xd5c286414f884e 0x8264d4856108a6 0x82416cc4250265 0x10f44c1877d0b16)) (q (w 0x86c4bb420983d6 0x23640fb875e8627 0x1dc418983eb0f5a 0x6944c9846102f2) (w 0x32e065849e8627 0xf2e31889810bda 0x19c08086570626 0xac43d08178884f))) (q (q (w 0xa22219c1010cae 0x195c10d81d303ae 0x74e03384330202 0x154436181430d89) (w 0x15b43438591040a 0xfb41538727092e 0x10f40ca81d30d16 0x19c21386890866)) (q (w 0x19c08086570796 0x75e219806683a7 0x19c080874b0cad 0x15621e5c1d3051e) (w 0x118c0f185730312 0x85434582a71216 0x10f41e582050436 0x65434283130d12)))))))) (q (q (q (q (q (q (q (w 0x75c03381010cae 0x1ffc08e82bc8627 0x1c3c24585b304b6 0x15d42ca872f0af6) (w 0x86c34582a708c6 0x174437583cb040a 0xc4c31889811082 0x195c0e9828f03ae)) (q (w 0x65403381010932 0x15644b941958d0a 0x159c4b941d3887a 0xa9e042849c83af) (w 0x16ca189c113101d 0x51412143cb807e 0x3ec124442784be 0x24b443984968867))) (q (q (w 0x11b6063849c88b7 0xa4c0a581450946 0xa0c13e87130866 0x40424d84b109fa) (w 0x52e03f82a6828b 0xa9e080818f0f75 0x123625184db07c1 0x118a24cc205054d)) (q (w 0x152c09983e108f2 0x127e02284a488f3 0x181a26ac1250579 0x127c09944e392ce) (w 0x15ce02185b289ef 0x15d60dd81c7086d 0x10c22c8c3df03a5 0x17461ef88050aaa)))) (q (q (q (w 0x17e230ec1010da9 0x13cc109463188ee 0x13ce1b383ce8427 0xe4225dc0010975) (w 0x84a322c2bf0586 0x10da031c12d00c6 0xb743c84213888a 0x1a0e02485de8ce7)) (q (w 0x16c2172c94705c9 0x19d2342c35906a2 0x17fa343c3db06a6 0x1f42e146c5902e) (w 0x184a382c38512ce 0xfc2df47138092 0x1dc602489628e43 0x18023d0c03f0b69))) (q (q (w 0x216a3dac6550092 0xfcc24347bb82b6 0x2214351480987ee 0x1a040448646901b) (w 0x20c600980528d03 0x95a419c01500a9 0xbc029483582f6 0x22e25e808a90b3)) (q (w 0x9ae135821708bd 0x2e225ec20f0a09 0xb7420445058026 0x22ee10c828890e7) (w 0x19f245ec165030d 0x75421848cb887a 0x20d641a80c091b7 0x197a474c14d1279))))) (q (q (q (q (w 0x43c2d148fd919a 0x244436845e923f 0x4dc09d820290db 0x25de48f85de9253) (w 0x16e24bec3fd0281 0xf7c4964991821e 0x265e01f85a0932b 0x4342d081ff0bad)) (q (w 0x4342e04999821e 0x1a3c0a0499b8bbe 0x170408885a2933b 0x1f040e08864933f) (w 0x1f061d785ca8383 0x19d2432c03f0b71 0x4442e149a38092 0x4342d049a7821e))) (q (q (w 0x21f24d4c9a70b4a 0x1fd448049ab8496 0x26be04b8254935b 0xd5c02280c70f19) (w 0x199430d86770b12 0x14ec4c086d49363 0x26d60ff82bc9367 0xa7448049b78246)) (q (w 0x162429985869373 0x16622c3c07b0b32 0x26ee03d884b9096 0x212e36d834d1095) (w 0x26f614f829d1339 0x16d434981ef1261 0x26fe02485ea9263 0x161e1d4810d0b0d)))) (q (q (q (w 0x2282400c3e71001 0x26042c349c18532 0x161c42589a28b0f 0x1ec1d4810d1302) (w 0x270e3ff88268b0f 0x27160ad809704ad 0x20a438d825111d9 0xdcc3b683e710fa)) (q (w 0x210e1b988429053 0x161c4c0887b00cd 0x27261a886da938f 0x1a1a4e5c779086d) (w 0x268a343c5b51232 0xa7c4db49cd938e 0x95c20683a0936f 0x11a41cc8414939f))) (q (q (w 0x27461d78930882b 0x15141a449d3821a 0x20ba4eac2ef0826 0x271c3d049d786ca) (w 0x11bc1c0884693b3 0xcc41ae82d306de 0x242417787cb0692 0xc3c42349db8802)) (q (w 0x276c12884150826 0xad4029430f85de 0x111c00e81ff039e 0xa4011835d133a) (w 0xd2c1a4832d0662 0x5044db85ee8663 0x85c19883990eda 0x7444ec830f104e)))))) (q (q (q (q (q (w 0x271c4e68195013a 0x21dc1cf435d8b0e 0x200c177890908d2 0x1b241a4476d8802) (w 0x95c3b681608d93 0x7440ca835d04aa 0x274a1aec9cd0b0e 0xc441cf49d9938e)) (q (w 0x15a0c1c01d0306 0xd92188c1830062 0x684109882f0d6a 0x27564ea83e9065a) (w 0xcc401887fd00a5 0x93c11d896113aa 0xae4134809d049a 0xba44eb424f856e))) (q (q (w 0xcb40d084fb0426 0x19c13489d9133a 0x271c4e6835d0b0e 0xc402942139302) (w 0x84c04e899d0306 0x19c15c82b7049e 0x161c4c0835d04d2 0x15220c1c9cd138e)) (q (w 0x20bc1a5877b0732 0x17ba109c137065a 0xd94037833701e6 0xaec159882f0ef6) (w 0xbbc00c8423030e 0x84c12884fb05d2 0x4dc4e689c7013a 0x2604033818304da)))) (q (q (q (w 0x194c25d40198b0e 0x17c11580690c32 0x28c04f827d008a 0x1b4c2a384c10962) (w 0x20b4102891907b6 0x14c147800f02f6 0x842f78123057a 0xd343bc84370312)) (q (w 0xcb400c8201105e 0x271c086809d00e6 0x60c1368135139a 0x11a41ce400f9302) (w 0x1dec3bc83b9107e 0x6627d82e9105e 0x10dc3c081230bdd 0xcb400c882f0ef2))) (q (q (w 0x95412b817b02ee 0x27344e3809d001e 0x19c0c1826d026a 0x20b2007c5871302) (w 0x116200cc1370a7e 0x15043be856711b6 0xd341ed86930a76 0xf7418b84170746)) (q (w 0x1f2c209839b0692 0x43417784150e2e 0x3141a0802a80d3 0xdbc44586d30736) (w 0xd341ad80171232 0x48c017805900a6 0x80403483e90bde 0x274039825113a6))))) (q (q (q (q (w 0x19c4e689c7021a 0x4d40d585871302 0x60c007801903a2 0xb4c1ad8516802f) (w 0x1c7c1f489d90e36 0x3c00c80170eda 0x27340c1813900ce 0x2582007c5871302)) (q (w 0x36c2f7401784d2 0x1d2c3ed829b0057 0x261c3af40698436 0x27e10d82a3066a) (w 0xa8c04f826d0ad5 0x3c10d8069013f 0x1a614f8878801f 0x26b20c1c0d10779))) (q (q (w 0xd442f541ab875e 0x1fd433f421387b6 0x18c436885f48457 0xd444d88654849f) (w 0xba64c089b307b6 0x1bbc2a283431111 0xbbc48488b110ee 0x230c36d43318802)) (q (w 0x4344c083af05d2 0xd0e01780548683 0x25041df89d10246 0x3141a483990ffa) (w 0xba436d8589069a 0x2740398341075e 0x161c4c08067021a 0x186c332878c86b7)))) (q (q (q (w 0xf6c1a883570cee 0xba403a80770db2 0x26041d78075821a 0xe7c1bd86c880ef) (w 0x27403b880305de 0xd6c2c3898100ce 0x1d64c0807480ef 0xd6c00781d104b1)) (q (w 0x4dc3dd407780ee 0x16b421e899485d3 0xd6e01f85bd0b7e 0x8c4e8812311a9) (w 0xd1c1cc83bf1282 0x3f41a080c50692 0x43404e898100e6 0x1c241a684af04b2))) (q (q (w 0x260403380750db6 0x9b41748587021a 0xebc0e8800f00ee 0x1de10a82a280eb) (w 0x8ae12d80490455 0x1d7c4db802b110d 0x1d2c0d488d28547 0x1dc151887d04a2)) (q (w 0x1dc414c874a8547 0xfb403b887d04a2 0x1d2a151c7e10546 0x93615182af049a) (w 0xa8e443875f0aed 0x10e43f98715139d 0x6a415180db004e 0xa8e12a8257042a))))))) (q (q (q (q (q (q (w 0x258a1a0c3fb081d 0xde4223435d9392 0xc43ee81cf01b6 0xd7414c81ff033a) (w 0x95410a82a30fc2 0x19c126822b1302 0x161c00780751302 0xfb2115c09d021a)) (q (w 0x8ac0338331116e 0x8ae00785871302 0x1a62126c0c50b11 0x8543b2875d0da2) (w 0x1b7c49286d086cb 0x1d74372869886f3 0xa2a1dec2150eca 0x1cc2c480c5033a))) (q (q (w 0x58412b44138532 0x209c1de8413082b 0x15ec18883788847 0x1b6c36a834d06b2) (w 0x9a415b81ab0826 0x8ac033842304b6 0x43404e898103a2 0x6ae03a800f0b0e)) (q (w 0x8ae14d81230579 0x80411586d90425 0x1cd2188c9810fc2 0xfb419681a91396) (w 0x4d40ad83110e2e 0x9b4188441384da 0x108e08680750356 0xe64100822b1281)))) (q (q (q (w 0x31401f834906f2 0x1b542c4834d0af6 0x111e13680730db6 0xd1c1bc802300ad) (w 0x1b542bd834d007e 0x95c0bd81770db6 0x19c2098423088e 0x4344c081ab04da)) (q (w 0x3e03a800f0b0e 0xc8a03ac2ef073d 0xebc00741ab8352 0x104e36a872c801f) (w 0xe741d083030771 0xee620c84128607 0x1bca211c1e908b1 0x48c076444785de))) (q (q (w 0x130610089c28977 0x145e1f181eb1155 0x3c30289811391 0x74c20f88a28a7f) (w 0x18440c783510b26 0x180c4c08401030a 0x1f7a2a2c45d0c16 0x106437286d5091e)) (q (w 0x1514307454786a2 0x3c4c086010a8e 0x15264d5823a8a8b 0x13e43fc87c30579) (w 0x15842bd82e9090e 0x1fd436a825b04c6 0x183c2a2861308ee 0x42c4cd83510a8e))))) (q (q (q (q (w 0x180c04e89810a7e 0xebc00786050bf6 0x1b6c49a81d28a7f 0x11740c28611031e) (w 0x100430586031302 0x125c14981328a8b 0x162c2b5c50d10a2 0x1b54132826306ae)) (q (w 0x180c23b87f50db6 0x15de1d7860b0bf6 0x15a428681eb0265 0x123c1ab856104ca) (w 0x1b6c36a841308f6 0x151430784190dca 0x180c4c085770c26 0x15161d7860b0bf6))) (q (q (w 0xc3e187876d04a9 0x136425481eb02a9 0xf8c38e84250a9a 0x74c27585610b16) (w 0x10f40c7849b0daa 0x90422e81850c22 0x100430585fb1302 0xf5c4288456830b)) (q (w 0x13e420f82bd03d2 0x15842bd82e9090e 0x1b5412d826504c6 0x61430984770fea) (w 0xebc2fd86031302 0x18042a2810b1336 0x21522bbc09d001e 0x18222c3c827042e)))) (q (q (q (w 0xf7440f82d50f4a 0x1b26360844b107e 0x1b2430884990031 0x161c10082bd051e) (w 0x154c12d8613136e 0x1b942cc841308ee 0x16942bb860f0832 0x1514085899b134e)) (q (w 0x26040e8853f075e 0x14fe0078601013a 0x151610d89550e95 0x135c0f581b102a9) (w 0x14344288133092e 0x98c275858b06ae 0x126c36a86db04ca 0x90444884770fea))) (q (q (w 0x17ec301809d1302 0x14fc2a286130c16 0x1d2a0aac401001e 0x1694132c2bd0ffe) (w 0x42c4cd89a70536 0x3c306809d02aa 0x11dc37241558a7e 0x184c0aa860f075e)) (q (w 0x3c29f89810a8a 0xf7430a861082ab 0x184c23888010e0e 0xa6412d89810fea) (w 0x14fc136826910aa 0x15de0078155075e 0x11c645083e908e1 0xebc2bb87f50c26)))))) (q (q (w 0x9a413688550532 0x3c4c0815504b6 0xa744cd400f8a7e 0x21ec4d741558bae) (w 0x26dc2e985d7042e 0x3c01f85a10b82 0x1c5c42189a28a7f 0x15de0ad83e7138a)) (q (w 0x48c15e828f054d 0x176c01f85a10402 0x94c10285c10aee 0x3c2e5853f02b6) (w 0xa7f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(5,10847144907794660253719),(7,824245599536013337),(11,1094476426558980268),(12,1094503364593860777),(21,12550635675),(49,34456821090472030252523526),(51,14362001470),(52,125357010518173),(56,119309092487317),(58,1040450275608486038),(59,12550856885),(67,95663820357678),(69,118477903405421912725274630),(79,1094503364862337202),(100,1302683),(101,12550660253),(127,95),(128,516155),(138,101167352037427),(140,87421443293329),(153,14905419600110310195234),(162,16617256657240110539194005292897812511),(165,14351864157160289329175),(167,8523413693231168815272),(169,10847144907794660253702),(170,57128091413444193608278040),(177,1035927981665935528),(186,127243279689435022388150280),(188,102816552321087),(193,120410617757853),(194,601708681310997509835640397854),(200,19949416053143706691321862),(201,1342130966160048171),(202,1753174),(205,129204293869614),(213,129207784399020),(215,3984920106667969085457),(220,124523344187269095199424524),(222,102816082665626),(223,14698143901),(224,1094503917571096749),(225,11745444009),(230,129207784661199),(233,481939042507120682),(235,24763940923),(248,3689736168845320183814),(260,2170465445219703627932799357747234),(265,12987435655182978580512),(277,842274297200484497),(278,14905496164052754554914),(282,8966135553749580988598),(283,8929070911222122463386),(285,133605830893746),(286,16443408573),(294,5718914035301942026262),(295,1693486516234584152),(300,8929260061856581927062),(306,68915708536079875419930769),(309,1094492919233421465),(321,3468267141473241481242),(330,3367551376800435427685103380448792050972033058),(337,4908925025725567396295265016414358),(338,247609770957056069803645878297),(339,3948026603128125538351),(344,12215107647),(355,220458792845378),(357,34760565381074805980643366),(359,11745468586),(363,30226355579657962484154386),(364,1000370403680397764212635795490),(365,61146861105552418620322696314306756642),(367,10738720925),(369,12027664488512367419398),(370,106393072887286448725352480),(371,6775131975356348764950071230414920),(372,8929264565456276480169),(373,8523422699330979070151),(377,1035946125889749142),(378,11678244910),(381,63145794013752381726357842943124381730),(385,968390482211307670),(386,128107534688406),(391,601708682491809856421138595985),(392,4178639423543760252946225979318304),(393,120407194837145),(396,22146564171),(397,22146793547),(399,206715971502167),(401,129207784276138),(408,8929264587448589607080),(409,133056342933609),(410,133605830852786),(415,6774587281134600260799653038571586),(416,127008962789574),(417,936836693960564872),(423,1585318751183118368),(426,1657381842778980369),(429,896341737088615979290546528287),(430,510085704193895949347737550880),(432,14027440272),(433,927837191354318878),(434,7626785243472176737839112221163608),(436,185823237136402),(437,185825116184594),(443,8523413693231168676009),(444,113647956303813902884020240),(446,133605831123122),(457,1026940026482221263),(474,1026940026482163865),(476,463922444571754552),(478,40213812289747434693226353427504365630),(483,522476387559768120),(485,963849490866233375),(486,8375646067713761468582),(487,12617969311018801094687),(488,927837191354318910),(496,194620672491619),(497,194621209362531),(498,194621209395299),(500,15705358563),(501,16242229475),(502,16242262243),(517,15637995687),(521,468426044199125048),(522,8486331036854822174870),(526,111833718835037028263821427),(529,202322018631760),(530,208914457518133),(531,11437260579116744564777),(537,93694038664124370870591515),(547,8523422702080295076047),(548,15906717868),(549,15906472108),(557,7708211991424888445345533073514543),(559,968375087236792473),(560,11745444001),(565,1099011914909573335),(566,117570471193471488694116358),(568,73450729890642175456633005),(572,67133518563449852033142546417290903586),(574,16443654324),(575,16443408564),(582,262474119626695491017844785186),(584,102266259095598),(588,6604416315229221642287),(589,28991799358),(590,1751936541212688390),(591,14942159963120948469778),(592,1787965338231652358),(593,14315123789751604543522),(594,1823994135250616326),(595,1842008533760098310),(596,15089887040847405711394),(597,3449143),(598,229255892582450),(599,3514655),(600,3547451),(601,1697916440328028202),(603,3285261),(604,3350797),(605,846763051944411281),(606,4243174508307478405146),(607,3514649),(608,569521333742904006832557506705),(609,3383583),(611,12550668447),(612,3547423),(613,14647165183078376472610),(614,14794739135668052885538),(615,128452353101016640017219596),(616,216060746334274),(617,16309330098),(618,846777896827822225),(620,3350823),(621,3187043),(622,3186987),(625,7896026205551489368087),(626,3187015),(627,218259769589826),(628,101166882226237),(629,3547439),(632,4317029045194266574882),(633,12618523254323059023903),(634,3088695),(635,2028404384168122559704495900844050),(636,851272699154243614),(637,15772278982),(638,3547447),(641,3350841),(642,55616823422429918951276689),(643,206715971100697),(644,1094495120404332701),(645,10551929453568162258970),(646,222657816100930),(647,13577163962507793399842),(648,133056746512539),(649,396364600662482975),(650,202317992099920),(651,2312447264811102825812511739412514),(652,224307083542594),(653,927837183837200401),(656,3187019),(659,3481935),(660,3514703),(661,3187027),(663,1526756559844163590),(664,3383639),(665,3449175),(667,3514711),(668,481936842544365616),(670,13624541359),(671,40379986069154575129404789763585990687),(673,3837346154078292672529),(674,1094477526070444062),(675,463922444571893822),(676,8966158075593995247784),(679,129208053055695),(680,517972787932397606),(681,3449191),(682,3416427),(683,203417369329714),(684,1914089222441812010),(685,3481963),(687,127558852591655),(691,3481969),(692,202317388111920),(693,7707602881702551088106090118053922),(694,4280162598437968642098),(695,3416435),(696,3449203),(697,963849490866495535),(698,129206173704365),(699,40380067310207593271820253191840587807),(700,14698102867),(703,4280113051144815247392),(704,14697521179),(707,4929195041722767182270459830059038),(708,3468267126628559306774),(710,522476386955804732),(711,3468267142023601274906),(712,4243233078744483061802),(713,481942341042176062),(714,3383667),(715,226507180834876),(716,28186492990),(717,28454928446),(718,1094503917571113162),(719,1058470171944542412),(744,34760565381074806249078826),(747,810742502202212376),(782,27716730939),(791,1058448728716075162),(792,16241623157),(802,1540282755446235158),(825,108202661326189092844003375),(832,981902378725007383),(833,86871888224303),(834,13825605713),(835,106393515834328600525127712),(852,1504246261309063238),(853,183623744045126),(854,196819561537603),(855,196819561537571),(856,1026940026280878283),(857,129207314800721),(858,13893189833),(859,118761685925959),(860,1035907085977903135),(861,3383655),(862,126454038577241),(863,126454038601817),(864,129206509478033),(865,3449209),(866,927841589400092719),(867,12215115830),(869,73450729886136926427553966),(870,124806986391724),(871,4280068011849469591584),(872,206715971493976),(874,27716730942),(875,129207314825423),(877,423386748853665824),(878,6936791011218813034636),(879,126453501706321),(880,86871082934302),(881,30225802118778509204979746),(882,522474187932762174),(883,522469239727571000),(884,3481959),(885,14362542169),(886,968389932254576791),(887,1040456873416392902),(888,133605361377482),(889,1026940026280861894),(890,113813212455110),(891,481941790346756134),(892,1026937277300465809),(893,71335036027438216632664204),(894,126458200187082),(895,129205167055014),(896,91277699689437103546294314),(897,1094477526137757846),(898,6715326495140123959319),(900,28723363902),(901,117654657196118),(902,113812943978641),(903,1585318751786704913),(904,8412670174545569169553),(905,1089957978893312047),(907,1040455773166624934),(908,108207863961089854363459622),(910,202317387653161),(912,1089950282311655455),(913,102266998014131),(914,111610900070478),(915,127008761110703),(916,125356742115481),(917,118208238706841),(919,3514721),(920,3416379),(921,10537361466),(923,6309209845661721550886),(924,10671571097),(925,118207567044679),(926,777500098112319328610425471035),(927,11812593837),(928,117659958714422),(929,2892119),(930,3416445),(931,963869287847886934),(932,213311967264834),(933,12617998514),(934,12550660246),(935,130307900170412),(936,118209782218911),(937,127005875372207),(938,14698537041),(939,8412683688093633077452),(940,257522661258232982507863982102),(941,16242221173),(942,1089970077414260853),(943,124806650757288),(944,196819494158374),(945,1094498968359354550),(946,8412557571359201657000),(947,963883580156223566),(948,116560246309013),(949,126456052441243),(951,12550799535),(952,7600869300870536618015),(953,114858947609275602391367723),(954,117659421843502),(955,129206173802669),(956,15906513068),(957,14295900304),(958,3383659),(959,101717040799896),(960,792727553399988360),(961,968361341596418201),(962,1035947773276839975),(963,35063092006408789804073008),(964,208914994782268),(965,13960339627),(966,3689673110201246564358),(967,3652689537967054798854),(968,13208332681418425950255),(969,4280162596238945353778),(970,208919893803116),(971,119308287082633),(972,206715904393272),(973,128108541436054),(974,119860593033263),(975,120410617634975),(976,119856431489055),(977,15772434587),(978,129207314800838),(979,15772025007),(980,1040456872678252694),(981,1711431637256339501),(982,129205167063215),(983,202317119225873),(984,13651108582383788974135),(985,96768768606367),(986,927843788423381039),(987,1302685),(988,761196307687768200),(990,133053592060083),(991,13651113095330943262770),(992,102264782659642),(994,8966185102140568354862),(995,133605361377451),(996,202317320814640),(997,127008023109834),(998,11812593819),(999,13960339611),(1000,15772016806),(1001,2028404386284037923462673126932486),(1002,779210707002671252),(1003,14698152095),(1004,247606446115881703097323814946),(1005,1094503914618151066),(1006,102815948423322),(1008,113260302041135),(1009,1585318751786762257),(1010,13893157019),(1011,126458200187035),(1012,1094495120471548054),(1013,1058466322915647686),(1014,819750799357165599),(1015,11745443985),(1016,86441406115155582617075737),(1017,133056142303399),(1018,517965640100200504),(1019,1794258),(1020,490950088173453346),(1021,199018786078794),(1023,8412557571359201697937),(1024,1094503917570973879),(1025,1040449725517127830),(1026,27918057534),(1027,1044962121573064870),(1028,25233760344),(1029,202317388111945),(1030,8486349053451213553766),(1031,120407261962397),(1032,202317388120143),(1033,87421510402193),(1034,100067236364351),(1035,927841582420713503),(1036,10671570977),(1037,3468267139824309649430),(1038,113813010128967),(1039,196819494387782),(1040,10671538321),(1041,15975159621249294188566),(1042,1670892643272114214),(1043,8486331036855090659496),(1044,73450914551755290728390824),(1045,129207314800794),(1047,15772287183),(1048,6494015110253986848908),(1049,7674750846159474008204),(1050,65288783485260751829147798),(1051,129207314825421),(1052,120410617757883),(1053,93694961032856553415655455),(1054,102266258841655),(1055,15839617250),(1056,12282224793),(1057,133606435152087),(1058,102816283861146),(1059,1040450275608510671),(1060,1612380482799722594),(1061,62565379549307517312172054),(1062,14698561739),(1063,7933032306231595098282),(1064,4021714503529226633250),(1065,202317321011280),(1066,810742502202261534),(1067,127558852821031),(1068,792721505884709000),(1069,8929061902373466046630),(1070,1693555777816100905),(1071,95668316872750),(1072,8929206035155875692742),(1073,123615100291544634567647238),(1074,125903745441823),(1075,1044962121573015718),(1076,102816485294234),(1077,70124486732194071539032209),(1078,534855084556336815274632355976),(1079,14021182884461054394413),(1080,819754100107386934),(1081,13208332681419566997542),(1082,222108463186019),(1083,1040456873416532166),(1084,1026924630433398941),(1086,127008760987814),(1087,133053592027315),(1088,1089973926376063130),(1089,10603716638),(1090,129205234262173),(1094,792721505079361617),(1095,1094477526137757862),(1096,86871619870750),(1097,7933032307880862539931),(1098,126456052441258),(1099,8929282601847367581903),(1100,14698520733),(1101,391857152744218649),(1102,247605539200129040543652315170),(1103,4280162592940142247998),(1106,202317321011279),(1107,6494033124652764766344),(1108,73450729886136926427529384),(1109,13097638680886774136866),(1110,15772434541),(1111,129207314809039),(1112,1044962122311327951),(1113,13208765036330985783399),(1114,129208052793519),(1116,203417369460786),(1117,1094478076094881946),(1118,574473698252265859756737241224),(1119,3689736167195650088966),(1120,127006881923177),(1122,13624410271),(1123,1040455772025569454),(1124,103916332564659),(1125,128656685768782),(1126,206715971493944),(1127,12214255646),(1128,100059182276625),(1131,851280396406726710),(1132,1058472918575866025),(1134,101716369547318),(1135,1612398074918617126),(1136,4280162597888548290608),(1137,127008761233447),(1138,1896072624640639014),(1139,8523413693780991590574),(1140,108203104088588605979025455),(1141,833253901725696136),(1142,1094498968963571890),(1143,27586958531725566733702461551460960173513735553030),(1144,1089973926376104090),(1145,6862999540121648562234),(1146,113260503490638),(1147,10805780510),(1148,129207784317098),(1149,14698537114),(1150,13872987473606244515896),(1151,1089968428347703312),(1152,1089970077414260850),(1153,1878064824006098994),(1154,3468267135425726201894),(1155,11437499272096421175334),(1156,125908511481958),(1157,125356406612143),(1158,837768498281513018),(1159,119859251167295),(1160,102266796490815),(1161,120410617634973),(1162,711647909250457630),(1163,10470228057),(1164,14630977625),(1165,6863008549519725232191),(1166,224308023312483),(1167,85771570913311),(1168,133054732345422),(1169,133056611393642),(1171,8929066404873380380826),(1172,99517682008208),(1173,8486321992267675230262),(1174,13355929156955920621615),(1175,819750799357239312),(1176,70730203876441973378637856),(1177,1094498966547349654),(1179,7969961829223346978968),(1180,129204428857517),(1181,6715425585332479049791),(1182,13208386729564038815782),(1183,118210050842783),(1184,14094139546),(1185,534855083523247076908274466960),(1186,65288783476248604570755208),(1187,113260167823441),(1188,69823878640316744065187990),(1189,11812593703),(1190,1925349),(1191,851281496925184150),(1192,196819494387750),(1193,936845491261538385),(1194,103916399476766),(1195,1040418382992457758),(1196,93695994050526330485137430),(1197,819743103312715800),(1198,1053941280395296874),(1199,1094473677444317352),(1202,8486430115490425069607),(1203,963870386016215063),(1204,8633913996085943459883),(1205,1035926881885814886),(1206,109415867195807769914343531),(1207,1089957980906864687),(1208,133605361377434),(1209,28454928443),(1210,103365905481785),(1211,86871888756769),(1212,93694038682141518159069203),(1213,129207784300714),(1214,130304208896168),(1215,777516413555760094553181634604),(1216,10603716655),(1217,1630361895557357615),(1218,56826413437437686773571754),(1220,927841589534507071),(1221,127008760987687),(1222,129207784661162),(1223,3383358),(1224,125903745327135),(1225,129207784399023),(1227,684626311351885848),(1228,6641625096038660710431),(1229,86871888822305),(1230,119858848432296),(1231,85772108693537),(1232,222109000056931),(1233,119860592238623),(1234,15089887043596923011106),(1236,86871620321313),(1242,846777896626552977),(1243,101166680875153),(1244,8929075406574271570034),(1245,515045621722267501875347841049),(1246,119859452379293),(1247,113260167028767),(1248,1094503914618151085),(1252,423386748786556960),(1253,1058460824954568874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180e09080690579 0x20bc164826b029d 0xf9c3bc844b0282 0x7fc26a414f87fa) (w 0x72c0e0832d0fc2 0x7061f3883f029e 0x1f821fec8650281 0x95403984d59096)) (q (w 0x26041358217032a 0x24c406880ee8c1b 0x1856090829f0066 0x1854364c03f0b45) (w 0x14fc0e0860d07fa 0x185601780f28c1b 0x1b4e092806b053a 0x11ac1e0832b05e1))) (q (q (w 0xfec207868f01a2 0x1d7c0a082cd07fe 0x212c4df42cd8da6 0x95403982f19302) (w 0xffe1358217032a 0xffc235c5f30281 0xb36306853f059a 0x26041ffc88d0db5)) (q (w 0x49416681ff0062 0xaf2018c53f0c1a 0x20fc0a781cb038e 0xf744c5414f87ce) (w 0xb360c781d3120a 0x16b42dc860303d2 0x43c4c0891f0b7a 0x2572306c10b029e)))) (q (q (q (w 0xacc16686d38dba 0x126419a46d983d2 0x4fc1fc869d051e 0x53c36c8603057a) (w 0x9ac18787708933 0xbc24c430f832a 0xa740794499936e 0x1264486806b0db3)) (q (w 0x145a24cc02f136e 0x88c16681d303da 0x145e0c7845d0802 0x162c2aa820508b5) (w 0xa3c36a8805054e 0x5040ff845b857a 0x17c42f9843d0a2e 0x12642fb85e70bc2))) (q (q (w 0xc4085814f0c1a 0xdda018c53f1302 0x4d41f3883f0e9e 0x12664c084d486ef) (w 0xaf226ac12110b1 0x135409285178542 0x4dc24c80130402 0x2440ca8073026a)) (q (w 0xa4c14888aa8933 0x63c0e982a707c6 0x16f42d685b70b4e 0x14c01782a089ab) (w 0x13540098201057a 0xddc24c810b021e 0x95c1298091040a 0x4dc09a816702b6))))) (q (q (q (q (w 0x100422e853f0062 0x82c21e84788063 0x14041338131084a 0x107c21081318a1a) (w 0x15ec2c5856f090e 0x11dc3fa86d5100a 0x17142e685cb0bba 0x1fac3d044998baa)) (q (w 0x1fcc36d834d0d0a 0x24a40dd885b11f2 0x162226ac1d10406 0x12c06280b900e6) (w 0xd72280c0f301da 0xd34280806b105e 0xaf426a89b70db6 0x20fa1aec12105d2))) (q (q (w 0xa7c26ac75f12fa 0xba41ae860d853a 0x3c20080310932 0x1f821aec2411302) (w 0x80c2ba85b50652 0x1ac30a46dd83a2 0xd7408786dd0c2b 0x1264090860d057a)) (q (w 0x9044c0800f0802 0x23e2383c03105d2 0x216c3af81430e6e 0x7a436e89b70e0e) (w 0x484174860d057a 0x3c20080310932 0xd7408782411302 0x14ec457821286bb)))) (q (q (q (w 0x1b6c1a685ef0daa 0x143a109c35d1302 0x88c36a83d70ac2 0x17cc2f085e90282) (w 0xaf40f481ff0426 0xd74364812505d2 0x3c20080310932 0x652109c2411302)) (q (w 0x253c22f807305e2 0x7241ff42318462 0x4944c082310542 0x11e20e4c2b30d92) (w 0x1fe4286820b8416 0x217424b841f0886 0x15ec2c5856f090e 0xf5c36a88050ac2))) (q (q (w 0x17842f885e90c62 0xa3c0e485f90bce 0x100401884990426 0x10a41208981001e) (w 0x1f3c07741c986ba 0x1b6c0e2834d0d0a 0x7160e889810406 0x1ac4ae818f1219)) (q (w 0x7144db89050a02 0x21f40a182bd03d2 0x48417481c907da 0x3c20080310932) (w 0x16320e2c2411302 0xa7414f895d0eba 0xba40e28213851e 0x7164c080310392)))))) (q (q (q (q (q (w 0x8c62d682cd0b79 0x18544ae82cd1219 0xaf40f48231136e 0x84c087812105d2) (w 0xc424c82e9038a 0x9044c0800f0802 0x1e5415e41c58392 0xb3436a81e90b16)) (q (w 0x17dc2f38631087a 0x7240e286c9024a 0x90401882e90932 0xc6200800f1302) (w 0x174a0e2c0911285 0x1bac00785771052 0xf4c28741c98062 0x88c14e82bd03d2))) (q (q (w 0x16844db81230bae 0xba436a8561007e 0x171401889810392 0x3c2e0800f0b9a) (w 0xddc04882568393 0x53e0a7821382b6 0x882118c3a70329 0x24422f80bd00d6)) (q (w 0x4840a782a18462 0x84c0e0414f8746 0x8cc05f41c18392 0xe7c17682210036) (w 0x19c109c09108be 0xc40e483a3074e 0x7060e082e91302 0xe7405e837f0ed1)))) (q (q (q (w 0x8c4178c09108be 0x53c0e0812506bb 0x53e01883a30392 0xbb4090801b10d9) (w 0xe7c1b7815b038a 0xf2c048839d04ae 0x7061d183a7132e 0x7264db83a7061d)) (q (w 0x724187c0130f71 0x17b20e4c125005e 0x7241ae4377874e 0x3c0e0853f024a) (w 0xf2a0e0c0310746 0xe8c4cb83a70426 0x143416c41c985d2 0x1b540f681eb0b16))) (q (q (w 0x176c21e83ad059a 0x17542e285cd0b96 0x7a415e42139302 0x4941d182a085b3) (w 0x724109812506ba 0xe8c0a781c105d2 0x265a018c00f0062 0x7bc22c414f801e)) (q (w 0x9620e0c41906b2 0x24420a41c98122 0x1a1419487a083df 0xf043d042138db6) (w 0x1b6c1a686850f9e 0xca42da42138426 0xaf42ba814084b3 0xa86413860d042e))))) (q (q (q (q (w 0xa4c0f584430371 0x12dc266802d0316 0xa840b3826709fe 0x151c23d85b104b2) (w 0x106420986d50dca 0x16dc2d385b90b5a 0x904109810f0b76 0x4840e8800f1302)) (q (w 0x8c20dcc031029e 0x8c2109c1d103de 0xe8c10988350122 0xc40a781210372) (w 0x7bc03341b98d92 0x6ec47c4213874e 0x96630682bd0406 0xfc41780490b61))) (q (q (w 0x96409a883f0ef2 0xfac0a786c90242 0x6e60e880310372 0x175a0e4c1c90461) (w 0x202a118c827042e 0x13fc26682c70886 0x1b44209847b04ce 0x1b542b084190af6)) (q (w 0x1bac197850884b3 0x8c40b382590ba6 0x17142ea8241136e 0xbea150c5d90b9a) (w 0x11dc3728489115a 0xa841f585dd0832 0x15842bd858b0b82 0x17142e685d90daa)))) (q (q (q (w 0x3c4c081d10baa 0x1352150c1b90062 0x2162163c827042e 0xb1c17dc0130402) (w 0xd760e889b7024a 0x1ddc2fa85470e49 0x10a416381ff057a 0x6e4092898106ba)) (q (w 0xb1e15081d10062 0x4dc09a82010a2d 0x6541d382c68797 0x7441ae83cb03de) (w 0x6e415081250062 0x5860b0885a858f 0xc8c010802501d1 0xc8a1e9c29d00d6))) (q (q (w 0x58400982010f02 0xfac09289b707a6 0x1de441789be87a7 0xf2c0b0813b107e) (w 0x49416383eb07a6 0x6e401881d10542 0x10f4100845a8373 0x26dc09182310543)) (q (w 0x172c4c081d1029e 0xc400781b90bb6 0x53c2c885dc829f 0x176c2ec818f0b82) (w 0xc40dc800f0b96 0x8c621e8568829f 0xf4e01f82c78b7a 0x7a435c86d50ac2))))))) (q (q (q (q (q (q (w 0x85c1fe829f057a 0xff609081d1104e 0xfc2d682a70b79 0x15840f483d287ff) (w 0xa3c1ff44158daa 0x641028415057a 0xff609083fd0d72 0x158414782d90ad1)) (q (w 0x1a6421e86d5054e 0x85c0a0895d121a 0xbec0e88827040a 0x260409083fd136e) (w 0xa9e0a781b90062 0x123c38e42fb8d92 0x202435786ad04b2 0x90410984190da2))) (q (q (w 0x15ec2b081d1001e 0x17d42cc85530daa 0x53c17d81250796 0xa9e0188981054e) (w 0x1a8c3e483d70a01 0xbee0f486d50ac2 0x15a4368843d1245 0x7a410182fb0392)) (q (w 0x4ec14e806b057a 0x158409081d102c2 0x1ae209dc6d50af6 0x11dc3c4416186b6) (w 0x96217dc6a50d46 0x16642a984190d5e 0x191436a857b1012 0x95422f8073032a)))) (q (q (q (w 0x88438485370482 0xaf414781c905f6 0x4dc0b3885b02ee 0x48436a858b0276) (w 0x6e4007898103a2 0x4ee153814f0062 0x2604402855502c1 0x58615380310372)) (q (w 0x1b542bd8213049d 0x4ec0b081250796 0x26040e8814f054e 0xf4c35c40318062) (w 0xc40c286008277 0x15d41948608829f 0x18440e8820306c6 0xaf40f48601059a))) (q (q (w 0x170c17484f90242 0xc44c0814f001e 0x26dc30a885482c3 0x170c09084f902c2) (w 0x53c1748031001e 0x18420a7c0310bbe 0x26dc1ae85870542 0x1b542b081c10b4a)) (q (w 0x170c4c081d10242 0x53c3078601001e 0x58601885df0062 0x74423b81c90dc9) (w 0x584309800f0b86 0xc40a7860f1302 0x109410482948063 0x13ac2b0858b0e3a))))) (q (q (q (q (w 0x10f44c1855d0efa 0xf741f385db031e 0x260412084010a92 0x6b42e685c50baa) (w 0x172c13682690bae 0x53e007803104de 0x7b40ba80030021 0x11ec25a8133028e)) (q (w 0x70424484d10a1a 0x104c2b0857b075a 0x176420c86d50b32 0x175412d8981029e) (w 0x175c0d685cd0b8a 0xc4137826d04d2 0x82c4284011801e 0x162c23b84970a1a))) (q (q (w 0x10f4402856f0daa 0x10843718291084a 0x15ec2c584890832 0x11dc3fa86d5075a) (w 0x96c4c080110bba 0x6b42e685c50baa 0x172c13682690bae 0x46007803104de)) (q (w 0x174a018c21b0e95 0x81423283671226 0x11dc402856f0e96 0x260414d80310bba) (w 0x27a0a3c00f0022 0x53e10d809f9002 0x51e00781470b81 0x92c0b0c7330511)))) (q (q (q (w 0xa6c132416790fa 0x61606787dc82eb 0xbc07741b9833a 0x10420e4c203019e) (w 0x612104c15b0302 0xa6c15e81c90376 0x22141f6820903a2 0x9bc14d8121057a)) (q (w 0x67401587dc830b 0x53c0c2807708d6 0xc42015c011028e 0x2440ca83a71096) (w 0x4d409c894900e6 0x9bc00889810056 0x7a409d402b828e 0x14ec17285ec8277))) (q (q (w 0xd641bc41bb8daa 0x72636a857b0db6 0x9343ed420986ee 0x22a4381801900e6) (w 0x80a00cc26f0436 0xaf20cfc8f9033e 0x822101c29b0242 0x67c10181ef83de)) (q (w 0x6aa105c3eb04de 0xfac10581ab826a 0x9bc09d82028417 0x1b542b0826f03de) (w 0x51c01580190416 0x4ee0e889810022 0x20340f7c6df0f91 0xa6c10181e9082a)))))) (q (q (q (q (q (w 0x82c36a856104de 0x2604008802b0032 0x2fa105c14703a2 0xe740bd886d06fe) (w 0x72404883a304ae 0x9bc09d820b0412 0x440a3802b0032 0x221205fc1d11302)) (q (w 0xbc4385413b8536 0x1a6423183a3074e 0x1ffc480875d06ca 0x814092826f03fe) (w 0xa141914209842a 0x4ec10482bd0532 0x4ee09283eb04de 0x1d744ae87bf0d31))) (q (q (w 0x8ac4db87ff1202 0xaf2105c215040a 0x82c23582090532 0x9bc41382150276) (w 0xd3402d413b824a 0xbc403342098db6 0x80c10483a3074e 0x49409d82010026)) (q (w 0x20142bd856f017e 0x51c00c826f0daa 0xac0e889810022 0xae14c89b48033) (w 0x1f6c48f801f00a5 0x1b2c1f4817b0406 0x1dc0a783351152 0x42c137821b111e)))) (q (q (q (w 0xb1c0d5819e80cf 0x15840c283eb0b76 0x25dc10181e90daa 0x19c087826f1302) (w 0x74400881470032 0x65420b831e817f 0x8040098091030e 0x15ec0a0894902b6)) (q (w 0x17cc31886d500ee 0x7440338981030a 0x6408580bf0056 0x4ee008814704de) (w 0x106411585610845 0x1a642f983d90daa 0x26044138765077a 0x744008810b0056))) (q (q (w 0x18c4147858c829f 0x6ac10182bd0bee 0x4ec1f5814f0402 0x640858067017e) (w 0x26040e8814704de 0x144414540198022 0x115c21d883f0352 0x1b5429c85610c22)) (q (w 0x16944aa891506b2 0x6400885451302 0x80403b885480cf 0x4940158955057a) (w 0x642e1806704de 0x168a007c00f0022 0xd24342401186b2 0x4436d4019869a))))) (q (q (q (q (w 0x17041d485ec8023 0x19e4cf80108057 0x19c05fc7b7001d 0x179a033c0bf122e) (w 0x3c03381010f6e 0x2fe08e82de80cf 0x2fc09dc7d70bdd 0x19c0078147823a)) (q (w 0x53e08085e680cf 0x19e007884100cd 0x14c02c830d0039 0x14c41c68572803b) (w 0x251c1b383db0a76 0x8b20c2c9410bd6 0x7e439f41878252 0x6ae1208704833f))) (q (q (w 0xa020fcc10104fd 0x40413e42098202 0x84e34c890a8417 0x2272110c3c9069d) (w 0x4ac3ec422d8256 0x93e0808282849b 0x163a12cc12d0fa5 0x4d40b142658202)) (q (w 0x58e080873c826b 0x1caa13ec2ad0865 0x4044ac427f8236 0xa0e15484268503) (w 0x612142c2ab1075 0x45c08e811b0dd6 0x23ec00780730216 0x42400781170bde)))) (q (q (q (w 0x3c03380d5001e 0x19c263800e830b 0x24fc0074185830a 0x150a007c18500ce) (w 0x4442e540678832 0x7042da41858b5a 0x10fc09942958d22 0xa6414b89008543)) (q (w 0xab614e82bc854f 0x15b20e5c1cb0645 0x10f41ef8143022a 0x1a6208ac55108ee) (w 0x1d943ad86a111c2 0xb363b2869d040a 0x40432f80670b59 0xba61d3865685cb))) (q (q (w 0x1baa172c10105ca 0x1a140dd86db0242 0xf7c25941bb8216 0x1fd41994311887a) (w 0x694191431f8826 0x212c0dd434f8532 0xb1c20c87ae8377 0x1b7c09185f486b7)) (q (w 0x1f8c2d6435d8db6 0xd76085835c86c7 0x81435d884904a5 0x8a412643658ac2) (w 0x10b424b848902d6 0x1df43a286c3080a 0x15842b185650d76 0x10f41ef847708aa)))))))) (q (q (q (q (q (q (q (w 0x18e431e863b0832 0x3445f43778c6a 0x1dc19a4379880a 0x257203bc21b07d2) (w 0x7ec0f482130462 0x10644b543bd83ee 0xef21e4c75d0912 0x7dc0fd890d03ae)) (q (w 0x1e1c1b2856883af 0x11dc1ef8419087a 0x40433186610cbe 0xd7635e835c86cb) (w 0x232a171c51f05c5 0x15a41aa84590eaa 0x45432f43558832 0x45608086630cc2))) (q (q (w 0xef64ae829f0bed 0x242c9833d03e1 0xef414e85f683e3 0x101420383f103e2) (w 0x1ef4129814302ae 0x16642a983850832 0x162c17d828f022a 0x45614781150daa)) (q (w 0x10b42b481690459 0x1aec3be8567080a 0x1e4c2bd8583044e 0xf7c1e381ad11fa) (w 0x243423b8419087a 0x198c32d86610cbe 0xd642da41f18202 0xbee0fb8938845b)))) (q (q (q (w 0x10641d783590afd 0x197c2e585ad08ee 0x5f419843bd8cc6 0x184a198c8b10e2e) (w 0x19c32f43c78082 0xa3c0c4820a80cf 0x16944dd85a08797 0x1f8c1a686850b66)) (q (w 0xf4e384872f0db6 0x119a1ecc3a70e8d 0x8141b38143104a 0x9bc22f839d04ae) (w 0x172c1ef84190122 0xff6331865f0cc2 0xe7c2ee88b30bb5 0x1d82049c0930236))) (q (q (w 0xe7c12b82d50286 0x22fa1ffc09104de 0x10142d0800d0082 0x245c1ef81230806) (w 0x170c2ee85db0baa 0xe1420c809307fe 0x154c1d683af0746 0x15fa006c1010b32)) (q (w 0x178a049c10b10be 0xd642d483ff8246 0x18f420c84770126 0x226a049c00f0c72) (w 0x48420785c705aa 0xd642bf85e3082e 0x582203c4770216 0xf742ca8463040a))))) (q (q (q (q (w 0x16a43f184070a76 0xbd42fe85e30246 0x3c3ba863d08ee 0xad40858277032a) (w 0xcc428d41618126 0x56c151440787da 0x2214093415b84ae 0x16a4203815b0122)) (q (w 0xffc2fe82b9056a 0x24c0b0800f127e 0x1f8a018c2b50062 0x5a41264093821e) (w 0x118c202842d044e 0x18ec21e83df092e 0x1aec20c863506ee 0x1d142bd85950efa))) (q (q (w 0x11dc31c86d10afa 0x66c2bf41278c7a 0x9bc260820282b7 0x49c0ad810d0b8e) (w 0x17f404985a90bc6 0x1b442c2872f05ea 0x1dd413b86390832 0x3c31e84770c6e)) (q (w 0x6bc12d82d88127 0x49e08783590d9e 0x16a40ba826d02cd 0xfb431d843d024e) (w 0xa6c23b863704ee 0xa6c442863d0bc6 0x24c17a85fd0bc6 0x24e018800f0eea)))) (q (q (q (w 0x80c41a87ff1285 0x24413782f108be 0x56e1d183af0b8e 0x49c21e88850c75) (w 0x11dc31b81750b52 0xa6c3a885fd0c7a 0x165420e8632824f 0x49c12d848b0af6)) (q (w 0x18f423b85e30536 0x24c007863702b6 0x3c3e240318062 0x9c21b844b0592) (w 0x1dc4e081a90fb6 0xc410d809f0062 0x1de10082bc8063 0x3e018800f0921))) (q (q (w 0x131c018c1a308c1 0x69447c82bc8127 0xacc3b7409f869e 0x94c0ee8286824f) (w 0x25ac18883c882b7 0x6240cb890112ba 0x9b415787ad130a 0x58612d8269056e)) (q (w 0x1d2c14b829912bd 0x59e10d888f02ae 0x59c1578471002d 0x27c16640178436) (w 0xaec0fb81fb02b6 0xaf400b83eb03d2 0xc60078031024e 0x3c018801702c1)))))) (q (q (q (q (q (w 0x1d4c10a890a802f 0x2612018c15d04a6 0xadc15786cd032e 0x5c39383f90062) (w 0x69c47c4017801e 0xd6c0f786a28063 0xc41b2859b0ace 0x7f400b83eb03d2)) (q (w 0xd542d64031801e 0x159c38481010cbe 0xe9c1c685350a6e 0x11cc039836706ea) (w 0x75c10b893306fa 0x7f40f48017032a 0x27e1f48031001e 0x16b43e0818500cd))) (q (q (w 0x1f241ad86a280cf 0x7f40f4859b0ace 0xe6400c80670202 0x85c135825508e6) (w 0x5c1f4809f03ae 0xc400781fd03d2 0x16e42b387ae813f 0x84c0a0841912e6)) (q (w 0x7dc0f48217121a 0x220a093c1fb03fa 0x16b4033810f011a 0x267a0adc10105ca) (w 0x3ca046c08d05be 0x25dc0768161803e 0x6411f86db011a 0xe3c1b382d508de)))) (q (q (q (w 0x1cc3848537071a 0x7f415d81e902b6 0x774191875f04aa 0x5c018812704a6) (w 0x3c0fd81f7013e 0x1a1200cc195074e 0x1012046c34d105e 0x1b6c2a986bd0d7e)) (q (w 0x19c080815b8b32 0xcb44e5882e80cf 0x2344d4806682cf 0x50c0ee832307ba) (w 0x1d44093845f04a6 0x7f4018809f0032 0x3c0f482bb03ee 0x4840a74019802e))) (q (q (w 0xc60858101077a 0xc408583a70391 0x1e9c1fe4031832a 0x11dc04e857f0746) (w 0x198c1de841906b2 0x1762033c65f0b5a 0xebc00685f50242 0x404018810b0392)) (q (w 0xc403387a7002e 0x3c00c82bd0216 0x42c0dd400d802e 0xf042f74031874e) (w 0x78c012802900cf 0xaf4007800d0246 0x4841e9400d8032 0x23cc0808011022e))))) (q (q (q (q (w 0x460ca83a70216 0x85c0f2815711e5 0x3c00b8019001a 0x2761a68952811b) (w 0x4841ae86f70d25 0x1fa416a85ef0f4e 0x42c36d83a3073e 0x9440a1808d0202)) (q (w 0x85c0f281570022 0x3404e8017057a 0xb6a008c00f0032 0x15043ac857f0ace) (w 0xd8c0f9841906b2 0x194c30c865f0b5a 0xc41d3810105ca 0x6415e810b002e))) (q (q (w 0x94c0a1825500e6 0x1c62018c1950022 0x15fc29d84750d76 0x172c3e084190e1e) (w 0x236080865f0b5a 0x56c1ee88ed1231 0x117c04e808d0db6 0x4412981430062)) (q (w 0xaf4085800f002e 0x11aa008c00d0032 0x25a018c217033e 0x55c0188255024a) (w 0x44091811d03ca 0x3c00c82bd001a 0x78c3e385ee8063 0x3400881230062)))) (q (q (q (w 0x360078019057a 0x114c21e87a70cc1 0x10641ac85410ace 0x40432f85ad06c6) (w 0x4404e86da8023 0xacc0ca83a7002e 0x50200cc00f001a 0xc60ab84f91322)) (q (w 0x25dc14f829d03ca 0xacc15a87b30032 0x45200cc00f001a 0x3400c82b30f4e) (w 0x250a046c00f002e 0xe8c3e08091106a 0x5c00781010022 0x6400682b50566))) (q (q (w 0x25e3e381e28023 0xe8c1d781c50ba5 0x27415a80110db6 0x23404b81e502ae) (w 0x3c00682b30032 0x24401882568023 0x25dc4d4829f053a 0x3c00c87510022)) (q (w 0x2232008c00d056a 0x660f186db0042 0x67c0a0829d029d 0x7940ab81010cba) (w 0xad41d380190566 0x341598011032a 0x3a00cc00f002e 0x643d38017022a))))))) (q (q (q (q (q (q (w 0xc6007800d0566 0x8400e826b1339 0x2360cf809703c6 0x640f281570062) (w 0x3c00682b3056a 0x180c03340198022 0x1bf402c835f05a2 0x940148021002a)) (q (w 0x67c0aa81e30f02 0x5608682b50566 0xa42a386fd0c09 0x540f188830c1e) (w 0x55c0ca83a70566 0xacc15a87b303ca 0x64008800f001a 0x743de845e802b))) (q (q (w 0x55c15a81e30042 0x55c04682b303ca 0xad4008801503ca 0x5c007800d0566) (w 0xfe41e6890a801b 0x57439382530ea6 0x7c2006c00d001e 0x1e9c1f440118f4e)) (q (w 0x560f2824b0476 0x1e62008c1d10021 0x1af42bd85dd0832 0x4418f86d5075e) (w 0x9a412d8017001e 0x34136826f056e 0xadc00a800e8023 0x3c3a98011001a)))) (q (q (q (w 0x15a006c00d056e 0x1de2007c05b01ca 0x78c21b8347038e 0x2632008c1a7065a) (w 0x1e5c05c4015834e 0x14f41e04017817a 0x760d3897a8033 0x155a018c34110ed)) (q (w 0x6ac271405786ce 0x19e27a828080b3 0x2252046c3710fed 0xd4433a40918346) (w 0x2761a88604812f 0x27e2dd814d0b55 0xe2205ec0ff01f9 0x3fc1ed40e581fe))) (q (q (w 0x45607f870e81fb 0xe42093c0ff071d 0x3fc1c6414f81fe 0x55e07f838a82ab) (w 0x1fd20adc0ff0fc5 0x3fc40d415d81fe 0x5d607f86e682d3 0x16620c2c0ff0935)) (q (w 0x3fc402419b81fe 0x6ae07f8708833f 0xb9a0d7c0ff0b35 0x3fc12741bb81fe) (w 0x72607f8588838b 0x18720ebc0ff067d 0x3fc04341dd81fe 0x7be07f86da810f))))) (q (q (q (q (w 0xb2a0f8c0ff0b25 0x3fc44f41f381fe 0x85607f86e48427 0x25ca10bc0ff0921) (w 0x3fc0e9421b81fe 0x8ee07f853883a7 0x17420a2c0ff0289 0x3fc482424b81fe)) (q (w 0x93e07f8264849b 0xee2128c0ff0979 0x3fc343425381fe 0x95e07f841284ab) (w 0x2722006c0ff0019 0x14dc09340ff81fe 0x259c02c85fe84cb 0x9a60f2808680b3))) (q (q (w 0x3aa135c0b300a5 0xd1433f426d805e 0xa1e032878c84df 0xb7a02fc05f0f19) (w 0x240214cc5f90216 0x1ac02989b70402 0x1a52151c0a5014e 0x9c448042b981a2)) (q (w 0xae42fc42c984e6 0xb2e01785f88573 0xa7c14e830f1201 0x17e416582a301d2) (w 0x43c2ee85bf0572 0x42c14c8613021a 0xdc14f80ee8533 0x1ac41e086948547)))) (q (q (q (w 0x80400980c100ba 0x1a84036806b1202 0x26e202ec2a30592 0x17405c80e90026) (w 0x240202ec2a30592 0x1ac073807780ee 0xab448040e98592 0x3a405c80130096)) (q (w 0x17e415182c900ba 0x40c309810f0b7e 0x2e202ec2990216 0x38c06f82bd0096) (w 0x4c36c890081bf 0x1da074c2c90172 0x37c07480e100d6 0x9ac07940778592))) (q (q (w 0x7fc01b829f136e 0x43c2df85f900ee 0x17602e82990216 0x17403bc1070c25) (w 0x1da02ec2990216 0xa6402e85dd021a 0x134079405d8216 0x8cc058806e80ef)) (q (w 0x8407880ef0706 0x1be067828b0512 0x502058c18f0389 0x37e0d181c3037a) (w 0x249a074c20f0491 0x15c40cd40f18052 0x9ae2b381ae8207 0x1ee1d5807b02a9)))))) (q (q (q (q (q (w 0x10c214cc903033d 0xa2a151c12b025e 0x65c16742ad8536 0xae62ad81ae832f) (w 0xb2621e898f0b2d 0xd1c1a4831d05d5 0xd4407e42cb8df2 0xb3e29481aa859b)) (q (w 0xb6608081790c7d 0xd2a16dc3a50a31 0x9940d542e58052 0xb9e08081ee84cb) (w 0x394175c5370355 0xae615c843081cb 0xbc609386810c11 0x71217ac8230309))) (q (q (w 0x10ac3374311841e 0x53a18ec2c1058a 0x69c21c431f86d6 0xaac441432d865a) (w 0xcfe1e3867e8557 0x66a028c05100ed 0xd4411d407791ca 0x184445286048683)) (q (w 0xd3e1d485a0868b 0x66c299857902a9 0x196406b83c086ab 0x1f4093435b8202) (w 0xd6c441435d8752 0x68c427809886b7 0x220c12081790236 0xd6c441834b0e9a)))) (q (q (q (w 0x14f415d88c486b7 0x26221adc88306b6 0x220c1ad824111ea 0x5e408b85e286b7) (w 0xaa412081010c56 0x1b1a120c88306b6 0x9061208883001a 0x3d41adc00d0561)) (q (w 0x1bd41a542418482 0x1be41a4435f85a6 0xd961d380fc86c7 0x462038c0710181) (w 0x9cc15e411980e6 0x1c021bac1250402 0x9c07843778552 0xa1e161828681e3))) (q (q (w 0xbc206fc0d501bd 0xa4c3d542f1870a 0x85e3f0821686fb 0x7ba015c02b03dd) (w 0x1e43234383928e 0x58406e43898ba6 0x58618a86fa81bb 0x924123822500c5)) (q (w 0xe2e0fd83d0862b 0x3b21c6c00d1221 0x98c15240dd81ba 0x15a432642a58762) (w 0x30411c80ba871f 0x8e60c7824e8177 0x25e21bcc3790805 0x5ac20240838106))))) (q (q (q (q (w 0xecc1ce416b82e6 0xf7c32f439186de 0x24ac32743a98cc2 0xec61d381ee8757) (w 0x17a1dcc18f06ed 0xa5c45d405f85fe 0x1a9411886a685ff 0xef63d283ec8463)) (q (w 0x53a01dc03b01dd 0x21a406f414f85d6 0x17da06fc1a301aa 0x116442981e90f4e) (w 0x7a43e642eb86a2 0xc5c18d83c10476 0xd4417584190376 0x12413f85de8377))) (q (q (w 0x139429081bb010e 0xe9c48b8749032a 0x17c40f782210bde 0x149c2b383510bd2) (w 0x9fe0d5872f035e 0x1a0c13f810b0275 0x13c44d281748277 0x13cc2ef431b8886)) (q (w 0x7a43e687b31282 0x148c0dd831b08ae 0xf5426884e70a3a 0x107c21085ef0a32) (w 0x42c09d85e305d6 0x159c293853304fe 0x17842f881af0336 0xd4400685e50bd2)))) (q (q (q (w 0x179c06f85e28277 0x17cc080835b0552 0x37e09d800d0bca 0x146425481eb010d) (w 0x5c420f842503c6 0x8ec0f8858b03d2 0x36c1a685e7131e 0x17c41e08347004a)) (q (w 0x17ac12085e90bc2 0x1b8a09dc43d01be 0x1c742298425083e 0x21c4c785610b16) (w 0x10ec0d681c703c6 0xd3421b81670bce 0xf041a3802501b6 0x9042f485e10be2))) (q (q (w 0x4ec2fb80df0bd6 0xcac2f7413b8bde 0x37c2f5813b8276 0x10641d3825681bf) (w 0x6ac29481d682cf 0x1fe443789a4835b 0x158412e83510a32 0x15ec243841f0b16)) (q (w 0x72c21a41bb931e 0xddc24f89a0838f 0x7b427b41cb831e 0x72e4c181cb03d6) (w 0x75e177890906bd 0xb6213fc84706de 0x22d20bcc179107a 0xf423642eb801a))))))))) (q (q (q (q (q (q (q (q (w 0x132a01ec101017a 0xf8c216812b0ee6 0x13b427784db09ba 0x5c41f9841903ea) (w 0x7c42ad8745036a 0x10f40d7819f0476 0x7bc1ab851883eb 0x9ae135850e8477)) (q (w 0x1de43f9804104dd 0x9c28887d10c26 0x1eb414588ff01aa 0x6940cb88d9054e) (w 0x18f20cbc99307d6 0x3432882a911e2 0x1a520d2c1010cc6 0x3432882ab01b2))) (q (q (w 0x6960808663034a 0x5a2065c0cb0bf1 0x19441308079034a 0x8140658613001a) (w 0xc6e092896e84df 0x1a9443e81a907d9 0x6241268143029a 0xc6c15e81e91102)) (q (w 0x18f40d2826f0bba 0x4dc43f80cb0ca2 0x9be006821f045e 0x2e433f804f0f9d) (w 0x17740928049057a 0x6940e4807300f2 0x174062800d0ca2 0x32c309863d0e42)))) (q (q (q (w 0x87c119822f10fe 0x612117c26f001a 0x21aa137c4c9034a 0x1d2c15382af0566) (w 0x19fc3d4879b02ca 0x2f4024868b00e6 0xfc2df805d0a16 0x194431e81a50d42)) (q (w 0x9be137822f001a 0xfc2df80130f01 0xa3415382b50566 0x18f413780c50512) (w 0x35439c426f845e 0x72206ac26f0c26 0xf02137c1a5018a 0x9bc144829701e2))) (q (q (w 0x194403c822f0d2a 0x32c309805d001a 0x2112065c0d50bba 0xb542af40d581a6) (w 0x1f4130835d048e 0x8be19e81ee81e3 0x9be34a83130bf1 0x7bc13783af0bb9)) (q (w 0x1c4c1a881a500ba 0x3343c1426f8c7a 0xe9c2fc86130d16 0xef2066c15b007e) (w 0xe9c345833105de 0x56c3aa81ee82b7 0x9620adc05d034a 0x7ac0f68145008a))))) (q (q (q (q (w 0x7343538231031e 0x1f5c309815b07d6 0x189c06685bf024a 0x34328869f0ce2) (w 0x1a54137867f00ba 0x1cbc331821b0ace 0x694065863d0356 0x62c01684ce819b)) (q (w 0x1c7425c84510952 0x4540f7823b04ae 0x98423d848f0926 0x3342ee8507075e) (w 0x66c2b3872f0d86 0x198c02e821b0356 0x189c00686510196 0x18f40d2869f0ce2))) (q (q (w 0xb741d38126805b 0x33608982de8197 0x23fa089c261048d 0x7d208ac02d06b2) (w 0xb2445880cd067e 0xebc240868b0bba 0x17e420b8333074e 0x7441f686a703e2)) (q (w 0x1740d281ef005a 0x4cc1488662819b 0x113c24b81b50f5a 0xb434f862702e2) (w 0x25fc10387f882b7 0x340cb86510cc6 0x189c22b84950886 0x158401681d10ce2)))) (q (q (q (w 0x6940cf8731131e 0x12040ad41f18852 0x7bc4c7858b03e2 0x19c428684e1019a) (w 0x56e34f805d034a 0x1944331820712fd 0xb40e8800d032e 0x6940cf87310852)) (q (w 0x65c42e84a8832f 0x116424a81b7091e 0x1464270815b08a6 0x1a7c33886270a1a) (w 0x263c2b0819b0d86 0x7bc1d680cd034a 0x1fe202ec05d034a 0x240422c84570446))) (q (q (w 0x19c431381f703f6 0x263c2b081e9005a 0x19fa02ec1a500ba 0x184a066c05d06a2) (w 0x144c13285dd0232 0xbbc34583a701e2 0xb5420587610d4a 0xb40f283490286)) (q (w 0x66c2a985330956 0x194408a834d034a 0xb6066805d001a 0x17401683590b7d) (w 0x1761b98162805b 0x1d5a066c4770591 0x63c0a240f18df2 0x81c10681ca822b)))))) (q (q (q (q (q (w 0x454275855b041e 0xaf208cc185035e 0x34085899904ea 0x8fc06884ba828b) (w 0xdcc1c0893682b7 0x56c23e847f02c7 0x11f20adc0bf001a 0x56c14e823d02c6)) (q (w 0x5720adc0bf001a 0xf5c135416387aa 0x58c12d82bd03d2 0x42c4ad85cd0b8a) (w 0xefa0cbc02d001a 0x65c1b981a581a2 0x244c39141978446 0xb20dbc37308de))) (q (q (w 0xaf412d81b702c6 0x256c0cb81450402 0x42c05f85c3001a 0xa3c02e414582b6) (w 0x9442c0846480bb 0x1740168477041e 0x6140cd84b10ae2 0x514147829b0b96)) (q (w 0x344ad85c902b6 0x6fc4d4405d8216 0x1f5c4cd405d80ba 0xb202ec10b00ba) (w 0xc3400d414588e6 0x84a0adc137128a 0xcac0c1416388ee 0x83c0ec82f48307)))) (q (q (q (w 0xb20cbc2a90622 0x86401641b786e6 0x7c6237802c8397 0xfb20fac3e70059) (w 0x11a4016421388ba 0x87e22e821e8433 0xb2118c36f0059 0x11741f5423f86e2)) (q (w 0x9be22e886084d7 0xb213ac45d112d 0x16740164235846a 0xa9e22e8880852f) (w 0xb211bc45d046d 0x11743ad42b5866a 0xbd622e875c85bf 0xb2186c7630059))) (q (q (w 0x1fa401643138f8e 0xcce4b8802c8637 0xb2198c45d0661 0x1bc4016408d811a) (w 0xcfe22e8920866b 0xb21afc4d30059 0xbfc016436f9086 0x9fe13f802c85ff)) (q (w 0x1562016c3910059 0x19f41b8c1af07be 0x197a1b9c2410cf6 0x24f21c0c66103e6) (w 0x23a431f43918832 0x19521dec6610cbe 0x83c05843c781fe 0xac636382b08793))))) (q (q (q (q (w 0x8142ab83671225 0x66c2b885e501aa 0x15aa1e6c64705b2 0x43413181ef05fa) (w 0x162c32086170c92 0x263c2bd848702e6 0x107c09842638746 0x121c0b98263042a)) (q (w 0x185c324847702ba 0x162c2bd83a30c82 0xb640cd8571131e 0x4c61e6863f0bfe) (w 0x14a0b9c10d119d 0x2cc453426381ce 0xbf6035887085b3 0xd0e2f2810b0685))) (q (q (w 0x179408580e70579 0xaf407183be879b 0xc24169837b0c8e 0x42c32583cd0186) (w 0x13602685e5066e 0x1794028829d10e1 0xd0c026805305fa 0x18a2026c5e50216)) (q (w 0xdc46e40518d8a 0x14a17ec04d0bca 0x134085827110e2 0x235c2f2404d85fa) (w 0xaf217ec04d0026 0x42c03580b310e2 0x237415e43378bca 0xcdc07980370096)))) (q (q (q (w 0x1794085804d05fa 0xdc46885aa806f 0x12e10281f0806f 0xde01b81730b91) (w 0x136039807500b1 0x90a0b9c0c504a1 0x65a005c2450016 0xcd2121c0f901ee)) (q (w 0x12a122c1b7109a 0xe940d6404b88ea 0xdc320864905ce 0x18fc0808245032a) (w 0x3fa0d6c42906a2 0xe1c31f8101006e 0x6b60d68245032a 0x4c409183590b55))) (q (q (w 0xdc1d181ef0bca 0xac432385e5037e 0x3b4119821e8263 0x3fc32142338512) (w 0x1ac07542b1806e 0xb9e01081990282 0xbf608081bf0bcd 0xd7a19bc43d06e1)) (q (w 0x25b21a1c13f043a 0x67c2aa85f30536 0x1a721acc68f087a 0x18da1acc359129a) (w 0x192c49d82a90126 0x4fc09e8139001a 0xbd4231435986b2 0xd0c107890907be))))))) (q (q (q (q (q (q (w 0x66c2b8865d0c96 0x3409e83591236 0x14621afc139027e 0xdf424389a5083e) (w 0xfbc1ec82df02ba 0x246c325866b0c42 0x15ec09c813f027a 0xd0c32e81dd0b16)) (q (w 0x1b8a1c3c00d06b2 0xb7c212841f06fa 0x162c335862107de 0x204448d834102e2) (w 0x15841c3835f0cf2 0xd641a1865d03ba 0x4f409c843d001a 0x167c3474171827e))) (q (q (w 0x5c434e82d107f2 0xfbc0dd815c82e3 0x246c325866b0c42 0xb7c09c813f027a) (w 0x19e400683590686 0x214440842d182e2 0x19ac310825d090a 0x15842bd885d0c96)) (q (w 0xd0c16f865d03ba 0x19e41a8800d06b2 0x5c616883ad02e2 0x233448388570d31) (w 0x6142bd84fd02e2 0x246c1a182df03ba 0xfe409f83590cba 0x192c1fd813d0272)))) (q (q (q (w 0x4f61b18139801a 0x4fe011802701d5 0x9b20b8c1390e21 0x3404d411f823e) (w 0xb4608785b484db 0x1a3432c803d0e91 0x16d425786690c3e 0x484075403d8356)) (q (w 0x9b41cc84fa81d7 0xd06376826c85bf 0xd021a1c3af0bb5 0xb940f343418656) (w 0xd661a0860886a3 0x5921afc2e51129 0xd2c01487ef11ce 0x84c00683490ef6))) (q (q (w 0xe541cc826f05be 0x17ba0b2c34104da 0x21c3f287a1023e 0xcec120809506a2) (w 0xe64137837f06b2 0x9b40b28341072a 0x27c18a411f801a 0x1fb401f80450b5e)) (q (w 0xcec1208091010e 0x6140e484fd04ee 0xa3204fc33b0482 0xa418588b10432) (w 0xd24200834b04fe 0x1cc09e809f0fca 0x47c1188359072a 0x27e006826d0732))))) (q (q (q (q (w 0x9043d0835f010d 0xbdc01e413d8676 0x100419d824103ae 0x4e411886f9027a) (w 0xd04039809f0692 0x9b41cc811f06b2 0x4642de403d801a 0x16b42d785b70b4e)) (q (w 0x242a09ec03f013f 0xb9409f81e300d6 0x21a09fc1390696 0x1be44bb813f027a) (w 0xd6416f833b0482 0x9b41cc811f0462 0xf401b810b012a 0xb4a09ec139001a))) (q (q (w 0x5c419080231066 0xe6409e8348827f 0xb94156413d84da 0x4fa0b2c977019e) (w 0x4f209fc1390df2 0xf4085813f02ca 0x8c41cc800d012a 0x55a01ec26d023e)) (q (w 0x17ba08fc0fd0e86 0xcac0138105022e 0x65201ec34b007a 0xf416a8399029e) (w 0xd9c039833b0482 0x76c0748968807b 0x183c2ff814d0702 0x66c25587a1122a)))) (q (q (q (w 0x1e2a074c18509d6 0xa2c11b821f02b6 0x33c04a81210e96 0x1adc074413d8536) (w 0xf44238073027a 0x3a63db833b0482 0xe04105820f0c8d 0xa3c0fd81e50286)) (q (w 0xb9416a80ef05ce 0x1dac09081890042 0x1edc09e8095112a 0x61425880e9010e) (w 0xf4423833b0482 0x5ec30140e98272 0x4840fe81e500a6 0x4e40cc87290042))) (q (q (w 0x84074830c8043 0x24444a81a707d2 0x8601e800d108e 0x4e41cb83b30de5) (w 0x2440c180208123 0xf41cd4021807a 0x191c0a6876081d3 0x340cd85530d22)) (q (w 0xb5419d8241010e 0xf40c188470042 0x3a4006809b012a 0x26c048800d0136) (w 0x7c2010c00d012a 0x3406e88c9047a 0x80443c80dc8123 0x34401a89b700a6)))))) (q (q (q (q (q (w 0x1122029c139019e 0x3a606e8339053e 0x4f61b0826b0872 0x1f8404381590fa1) (w 0xa7414f81c70ebe 0x24409e80dd01d2 0x940688027006a 0x14c1b080cf071a)) (q (w 0x4e41da83b30242 0xed401a80ea804f 0x2bc05680270272 0x25404d83950152) (w 0x9a2013c021001a 0x80c010838d0fc2 0x2ac009817b02fe 0x1a201ac00d012a))) (q (q (w 0x48407640538272 0x3404a803500a6 0x30c3ea8728806b 0x3404a8121006a) (w 0xf4201ac139004e 0x7dc4db806982f2 0x24609082bd001a 0x5041ba81fb00d1)) (q (w 0x8409082bd0122 0x25401a806b014e 0x85a034c139001a 0xb541c040918536) (w 0x112415a8161041e 0x4e40d3802907d2 0x1cc323824903c6 0x5f40a18361053e)))) (q (q (q (w 0x7940ac819b0956 0x1b4073809103f6 0x8401380a500d6 0x232401a809500a6) (w 0x1a414d838d001a 0x8404881fb0032 0x39c3dc806900a6 0xd4052806900a6)) (q (w 0x6600680950242 0x5ec0bf81df042d 0x38439480c30026 0x94090829f00a6) (w 0xaf2014c139019e 0x48413983750716 0x1ac06e4035871a 0x4840f181f70282))) (q (q (w 0xa401a82170272 0x34406780250042 0x3404a80270032 0x15405280dc80a7) (w 0x33c014801f0242 0x84013801901a2 0x50202ac00d012a 0xaf44db804f128a)) (q (w 0x23aa027c1390242 0x48402a804f0156 0x33c0148035003e 0x25401080270032) (w 0xb4a00cc053001a 0x4e41da401f8272 0x9e09c86ee8043 0x1ea2014c1390281))))) (q (q (q (q (w 0x4e448540358272 0x14e09c8392809f 0x1be202ac139088d 0x4e416540698272) (w 0x25609c87288123 0x44a052c13901e1 0xd40ca407d80fa 0x194297836a8153)) (q (w 0x72402382dd029e 0x28402f80a280cb 0x211c01e807480bf 0xb0c16287b080eb) (w 0xb0c16281628143 0x2b61d380e48157 0x1e42057c0930555 0x7d2072c2c5057e))) (q (q (w 0x1d417780310156 0x3943fd866d0cde 0x66c0d785530ab6 0xc615482c50582) (w 0xaa416182bf0159 0xc631680310cce 0xb0415f82cf0d55 0x18b401886650552)) (q (w 0x28608180a08063 0xafc0cd8553103d 0x90433680ab858a 0x40405040ad8676) (w 0x19b408080aa8143 0x1bfc18e40ab8ca6 0x10243548143089a 0x154c293855b0806)))) (q (q (q (w 0xb0415f819b035e 0x19943368031058a 0xc2056c0ab015a 0x2ac05680af815e) (w 0x40405786528157 0x19a2057c1ab015b 0x1fea072c62f01b6 0x3a633781af0ab6)) (q (w 0x2b416282c101ca 0x40c23340e58062 0xb0c16280e5040a 0x28432940e5815a) (w 0x1aac33240a181ca 0x7d4196803081cb 0xafc07280ab0142 0x3a405785290582))) (q (q (w 0xc605682c50582 0xc6018800d0c81 0x652050c28702a9 0x2ae16a82ef0a26) (w 0xd60ca80730069 0x45c2f180430481 0x20540bc811d125e 0x24c1ad4043801a)) (q (w 0xbf448740438086 0x1ce2049c00d06b6 0x10c04940ad81ae 0x4bc43986228087) (w 0x10c03b40938252 0xe0c1a9834e80ef 0xec2015c0430056 0x10c0f740af8086)))))))) (q (q (q (q (q (q (w 0x3a601882d681cb 0x992076c30510cd 0x1292078c043045e 0xa14124818702a2) (w 0x40602180310112 0xaf2081c1891129 0x1f2089c1e10796 0x5d208ec043029a)) (q (w 0x10c05e41398086 0x4f60218246817b 0x1fc209fc0430491 0x10c0ae41418086) (w 0x566021816882af 0x6120adc043131d 0x10c0cd415d8086 0x58e021819e82c3))) (q (q (w 0x6ba0b2c0430355 0xc425041698086 0x6018800082e3 0x129a0bac0310949) (w 0xc428641798062 0x5f6018874882f7 0x13420c1c0310a31 0xc424e41858062)) (q (w 0x66602181c8830f 0x13c2043c043010d 0xc4431419b8062 0x6460188190833f) (w 0x8520d3c04303e5 0xc447741ab8086 0xc424f41af8086 0x52e018814a838f)))) (q (q (q (w 0x92a0e4c03104b1 0x10c12641d78086 0x18e018806283b7 0x95a0efc04304a5) (w 0x10c07f41e18086 0x7be02182c881ff 0xae20f9c03105b5 0x10c1aa420b8086)) (q (w 0x85e0218264842b 0xa6210cc0430705 0xc4152422f8086 0x20e02180828463) (w 0x6ee02180310375 0x8de01880430475 0x46601880430231 0x452066c0430199))) (q (q (w 0x10c0b341158062 0x8ee021833682cf 0xf1a0a7c043029d 0x10c1b8423d8086) (w 0x91e02183808483 0xac2005c0430015 0x10c04f42498086 0x1f6021807c813f)) (q (w 0x10e018804300c9 0x562018c03100bd 0x5e2025c1390096 0x1bf202fc0050102) (w 0xcac44940658656 0x92e19583c1001a 0x2ec02c83a7023d 0x65415d804f076e))))) (q (q (q (q (w 0x25dc00d83bb06ce 0xd3416a86b500d2 0x35c04d80d1068e 0x943e681c3001a) (w 0x96195824b0696 0xd1c01281fd0ef5 0xcac1e0832b0f9a 0x1a604f85a4804b)) (q (w 0x27e2d281c10c1d 0x184448a86e10f91 0x9ac19a40bb821e 0x47e19581cd0a9e) (w 0x47c1f482350fcd 0x92e00688fb01b6 0x5e410585250631 0x185c1d5864f12d2))) (q (q (w 0x1792040c0890102 0x93600688fb01a2 0x5e420d82e3034d 0x197c30c83bd029a) (w 0x1fc2fb82538792 0x154c0028081049a 0xcec12581610332 0x9404380d1018a)) (q (w 0x3447d80db023e 0xb84002831e8103 0x65425181c90a56 0x8340da853703da) (w 0x5940ed8235044e 0x5341e481c50472 0x18443078601031e 0xfa42ff860b0bf6)))) (q (q (q (w 0x94c108813e83b7 0x197c3308045029a 0x154c0ae84fd032e 0x1941c280f902c2) (w 0x76c04080370496 0x21c006833b023e 0x35c06d80c5004a 0x65c2f3406591f6)) (q (w 0x21c06880db018a 0x65401b8089004a 0x23ec19580650f96 0x2340484025801a) (w 0x23ec06b80d112ee 0x942ef408180ca 0x23ec06b80d10102 0x35c06885de804b))) (q (q (w 0x2240cc408191f6 0x9406880c50bca 0x1943e581950102 0x9600688fb0656) (w 0x1d82032c18702f9 0x642040c1df0e76 0xbe414340d78366 0x3f40018030823f)) (q (w 0x12bc39780a3017a 0xe03c810d097e 0x572018c2610b9d 0x9840ab40a389fa) (w 0x6ce00680370323 0x12c039808d0605 0x22443048037036e 0x6cc086803704c2)))))) (q (q (q (q (q (w 0x236006810d1122 0x6ce2f780bf0b69 0x1f5a088c08d0222 0x23408881db8216) (w 0x341218036811b 0x343bf89b68223 0x23402e85d283bf 0x61c1fb84a280bb)) (q (w 0x4ac107818b08c6 0x62c0e4408d8f1e 0x57425881f9049e 0x89e0cb87b483f3) (w 0x9cc00c82630171 0x17410083750026 0x229c04a40b98216 0x26f415e80dd0166))) (q (q (w 0x37605c810b00ba 0x372125c111010d 0xc0402d424d81a2 0x2cc053801f073e) (w 0x12ec01c806d016e 0x17415e824d01de 0xbd4117405b8216 0xefa053c367041e)) (q (w 0x243411a80a702e6 0xa3c14e829f0ebe 0x3401b80dd00b6 0x6e4014405b8172) (w 0x17402d820304e2 0x90c11a405b8172 0x1d7c486800d006e 0x17430a8028814f)))) (q (q (q (w 0x16c0ff80b90216 0x3761b381448167 0xa7427c80a71339 0x7fc04380b30536) (w 0x16e05c805b03fa 0x53404080730279 0x29e3cd88bc8103 0x2ce141848d08c5)) (q (w 0x5a02dc05b01bd 0x1ac13881370032 0x16c4bb805d0216 0x16c00c8976802f) (w 0x2e6168860880d7 0x3444bb40ef80b6 0x3ac01183c081a3 0x16c4bb805d01a2))) (q (q (w 0xbb400f40d181de 0x2e419283c081d7 0x5fc15e80e101df 0xe7c183801f0036) (w 0x42c03580c100da 0x16c4bb805d01a2 0x30619385748037 0x304034c0bb00d1)) (q (w 0x25dc0dc815b0ac2 0x7dc043800d006e 0x42c014829f057a 0x6c0108977002e) (w 0x16b205dc05b00ba 0x3e407b81f1032e 0x201c04f8053021e 0x5dc0ad85610fc2))))) (q (q (q (w 0x15405340c18302 0x87406081d10fc2 0x11fc035800d006e 0x16c00b897700da) (w 0x34402e801b016a 0x43c04f40558176 0x1bc4bb409f8b76 0x6c4bb80550536)) (q (w 0x16c077405580b6 0x21c0fd82bd01c2 0x6c01080bb00aa 0x25dc02e80d10216) (w 0x3b404f401b80b6 0x6840e78445003e 0x13f42a980690102 0x56c0ae81610ac2))) (q (w 0x79404380330372 0x1ac006803700da 0x9cc01482af04b6 0x5c4bb805d01a2) (w 0xce00d82b700b6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220454363217926),(1,1062182780099225830383681789977),(5,767611684168065468537604784168),(6,183),(7,7674696811760307019912),(8,15772278959),(10,129207784661167),(11,118209647984673),(12,10604486807),(13,118209849311265),(14,15772434607),(15,14228750536),(16,119311441690777),(18,1794255),(19,127008761249990),(20,12081004712),(21,529900602249921688370739273760),(22,968391028141899890),(24,927825091356991543),(25,118208641351713),(26,127007485247511),(27,12214255649),(29,7564011842069356322970),(30,14161666199),(33,282281462007011051268118667286),(37,7748145969697802084374),(38,69823436008529866393845783),(39,12081045679),(40,927841590474686518),(41,119311441748175),(43,203423812050994),(44,963870386419859479),(45,118208104374305),(46,14429650977),(47,1842020078632296471),(49,4206118886174890352646),(50,450399547437498374),(51,13909362977973501091862),(53,118208104423457),(56,455616342022563348727372882056),(58,127008090284239),(59,57181517660198),(61,1540278906819698713),(62,1396163716931960857),(64,108210298805165559550238767),(65,11437373171306787553299),(67,1425454),(69,118477903405421912725274630),(70,503637011892226689829007205183768970280966),(72,1040451924674601105),(73,1612415116274950179),(74,12416549017),(75,14631419985),(78,113260301525022),(80,6936831699056306450313473750646790),(81,311),(82,968390482010407057),(84,127007485771862),(85,8523328116583991533599),(86,14698143897),(87,5839126560),(88,481917599077490714),(89,33800682136693030283989992985841264343405891518498),(92,119857371807777),(94,1288047087694594070),(95,10671595665),(100,1302683),(101,1540287703248658454),(102,7718395964),(104,118208104398881),(106,120409074057373),(107,4021651442138723008518),(110,124256760250451),(111,156),(114,5906235424),(116,3689740671344965861394),(117,1040449725651321031),(120,396364601266274326),(126,193519952724000),(127,5906227232),(128,51509958133631061579194132508990234642),(129,126456052441131),(136,517946395895013407),(137,777481961752963220729441509426),(138,264949393729525270725957795871),(140,32342455289248690072731679),(142,11437445244293988343833),(143,30226208014712569914941446),(147,1540279456911376406),(152,119309226369078),(153,14905419600110310195234),(154,1035927981665935533),(156,7785349176),(157,1695900),(158,1396146674501730326),(159,1396146124410372118),(160,10551929440923711389721),(163,1302673),(165,1751930493898842135),(167,47834259308566),(169,10847144907794660253702),(170,1540279456911474710),(171,7718240312),(172,30790016974870),(173,413),(174,432),(176,420),(177,416),(178,428),(179,6912925752),(180,424),(181,1612345298024603689),(184,218255339962374),(186,222653386473478),(188,224852409729030),(189,27179909192),(190,26039058504),(193,27381235784),(194,26374602824),(195,213857293451270),(200,63227824627737),(201,1342130966160048171),(202,1753174),(204,17594266632214),(205,526981084618227746),(207,15089702383366206349318),(210,14698561693),(211,517972787932479526),(213,7785472088),(214,581898014015761143379503005719),(215,411077715827796721407849408258558233034758),(217,14631034896),(219,120410953375858),(221,35062538513999189720358946),(222,102816082665626),(223,14698143901),(224,202317052108817),(225,11745444009),(226,32438948806682),(227,1823983689890258962),(228,30225322453892447099748358),(229,102816485367922),(230,129207784661199),(233,58830449238058),(235,517972787932512298),(237,14698143777),(238,3383355),(239,95118293139601),(240,6980042808),(247,7785504828),(249,224307083681879),(250,129208120270962),(252,247606143921333798935885725702),(260,1414163272302936090),(261,58830449360938),(265,15705333875),(266,986372986695770134),(267,48384350666774),(268,927827294809686048),(269,3473467),(271,100067639189619),(272,193519348686880),(275,510087517065877825004153028630),(277,842274297200484497),(278,14630912081),(280,3689749666447780757529),(281,56826413423914242232500339),(282,8338914727845095194738),(283,224307083673632),(284,481918149437284378),(285,63229100089386),(286,927843783725760544),(287,120410819158130),(288,517973337956999210),(290,14698602610),(291,70730646787462470421659686),(292,113261912195126),(293,783689561040756767),(295,32989308600346),(296,517946946456313882),(298,12987489725870190493728),(309,15436898419),(314,8670987648570161225843),(318,93693780387187691532574747),(320,11437499272096421175318),(321,1396146124410445865),(323,3689722653095682596870),(330,1657451121340448815),(331,1058472919716937842),(336,122105529653225754527596578),(337,199018785882147),(339,842273197286178931),(342,102815746990234),(355,13577857559734784491536),(358,193519952715808),(360,119856431374367),(364,458091013654947857162178830481),(370,13893157035),(372,117660227149882),(373,15772467375),(376,103371201177208931308200006),(377,1035946125889749142),(381,15772016813),(383,102816485163122),(390,1017928976990388338),(391,761196308224680076),(392,517946396431958042),(393,120410953048178),(396,22146564171),(397,986407080079573106),(401,129207784276138),(408,1040455773166624883),(409,120410952908914),(415,113257550340174),(417,128653061865561),(418,13577857593823336398878),(430,1540278906014588953),(434,193519885615136),(436,185823237136402),(439,129207314866290),(441,70730646877534465519370282),(442,103365435662481),(443,11142297321521979711530),(444,886396504000121950215061749832),(446,1711431637256331309),(452,981884784525697047),(455,13577839566227331530800),(456,1612351895698726950),(468,8634112156672665083962),(469,8634112154473641828406),(476,91277847448039477437923375),(484,4243233054552609906714),(487,12617969311018801094687),(496,194620672491619),(497,194621209362531),(498,194621209395299),(500,15705358563),(530,208914457518133),(593,14315123789751604543522),(597,3449143),(598,229255892582450),(599,3514655),(600,3547451),(609,3383583),(611,12550668447),(612,3547423),(620,3350823),(628,101166882226237),(629,3547439),(638,3547447),(641,3350841),(642,55616823422429918951276689),(643,206715971100697),(645,10551929453568162258970),(649,396364600662482975),(650,202317992099920),(665,3449175),(667,3514711),(679,129208053055695),(681,3449191),(682,3416427),(683,203417369329714),(685,3481963),(691,3481969),(695,3416435),(696,3449203),(825,108202661326189092844003375),(834,13825605713),(857,129207314800721),(862,126454038577241),(864,129206509478033),(866,927841589400092719),(873,4746549364699271252287102104207466),(875,129207314825423),(884,3481959),(885,14362542169),(894,126458200187082),(902,113812943978641),(917,118208238706841),(919,3514721),(921,10537361466),(928,117659958714422),(933,12617998514),(944,196819494158374),(947,963883580156223566),(949,126456052441243),(962,1035947773276839975),(974,119860593033263),(975,120410617634975),(976,119856431489055),(977,15772434587),(979,15772025007),(986,927843788423381039),(987,1302685),(992,102264782659642),(996,202317320814640),(998,11812593819),(1003,14698152095),(1006,102815948423322),(1008,113260302041135),(1019,1794258),(1021,199018786078794),(1025,1040449725517127830),(1029,202317388111945),(1031,120407261962397),(1033,87421510402193),(1035,927841582420713503),(1036,10671570977),(1038,113813010128967),(1040,10671538321),(1045,129207314800794),(1048,6494015110253986848908),(1051,129207314825421),(1052,120410617757883),(1058,102816283861146),(1076,102816485294234),(1082,222108463186019),(1086,127008760987814),(1090,129205234262173),(1096,86871619870750),(1100,14698520733),(1114,129208052793519),(1116,203417369460786),(1120,127006881923177),(1123,1040455772025569454),(1125,128656685768782),(1126,206715971493944),(1127,12214255646),(1135,1612398074918617126),(1137,127008761233447),(1147,10805780510),(1155,11437499272096421175334),(1166,224308023312483),(1174,13355929156955920621615),(1184,14094139546),(1189,11812593703),(1192,196819494387750),(1194,103916399476766),(1195,1040418382992457758),(1198,1053941280395296874),(1202,8486430115490425069607),(1204,8633913996085943459883),(1210,103365905481785),(1211,86871888756769),(1229,86871888822305),(1233,119860592238623),(1234,15089887043596923011106),(1236,86871620321313),(1243,101166680875153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1f34176803b003d 0xe7c019815f026a 0x1b4006810b056e 0xa405b82af00d6) (w 0x174068801b04e6 0x1cac02d801712ee 0xe8200bc10b00ba 0x114a00dc39f00a6)) (q (w 0x1452019c19b07ae 0x97c243803306ae 0x56c0f085610af6 0xc3c4ae4033874e) (w 0xee085829f053a 0x7c1bd83bf0d25 0x2574100800f0612 0xe4061829f053a))) (q (q (w 0x4c01d80e701c6 0xa7414f895d04e6 0xd2433e400f8216 0x42c4db86d2803f) (w 0xe6017800f06ea 0x3c017810b01e5 0x9c44ae81ff05b2 0x3c1ba810b0072)) (q (w 0x184404c8820801f 0x3400785db021a 0x6fc349400f802e 0x3c2de810f0c22) (w 0x1f5c349400f8bee 0xe9c344402f8236 0xee00c839c8073 0x83c0b1856f00ae)))) (q (q (q (w 0x17dc006864f0cc2 0x12b40b14053805e 0x354349405586ce 0xbc01d8055040a) (w 0x97c244403b80a6 0xee01d85f680a7 0xcc402ac0ff0cf9 0xec1d18213001e)) (q (w 0x1a8c23b81aa80b7 0xee01d83a300b6 0x17dc11a80d30665 0xec00683e90d26) (w 0xbc00c85f680b7 0x200c1d180548033 0x3c0db80190636 0x66349805b0076))) (q (q (w 0x3f417c8009050d 0xe600c80388077 0xb5419e834d003d 0x14cc29d812701fa) (w 0x7e00784c50986 0x1cbc1e7803b024d 0x7c28581650a6e 0x1a24044800f0072)) (q (w 0x189401786110032 0x66006864f0d36 0x67a00fc0c50429 0x641a1402f808e) (w 0x6400780fe8033 0x6634980250cfa 0x1e0038009034d 0x21a01cc20f027d))))) (q (q (q (q (w 0x6ec0ab403b837a 0xbe400480a080ab 0x59410b81990a6e 0x16e30f868d01ca) (w 0x39433b861b023d 0x5540cc800901e2 0x14dc09381650a6e 0x5d426b405d82ca)) (q (w 0xa0409f825f02a6 0x1a60ae84fd041e 0x7ca01cc0890071 0xd5c072405f80be) (w 0x1b63a0824880d7 0xca037c2e90479 0x6b432140998832 0xe9c02e409f8112))) (q (q (w 0x53c10280dc80bb 0xf940bc854c8143 0x1cc04480a8814f 0x2ac38680268153) (w 0x64c0ba84e0804f 0x152c0238174816b 0xefc1b3846707c2 0x67c0f940b78852)) (q (w 0x2ee0788199008e 0x3061b383a7079d 0x2a061c2210305 0x2694244890702da) (w 0xdf408a80c309b2 0xe2005c20f08ee 0x31419940d191c6 0xccc0ca40e18332)))) (q (q (q (w 0xe9c00f819881c7 0x662073c089003f 0x1fc0bc402f805e 0x652076c02f010a) (w 0x110421640e781ce 0x15c1df40ef831a 0x31423b849704f2 0xd9c03d819481e3)) (q (w 0x3ce04480e280f7 0x1b042ec802d0149 0x1cc32685bb00f2 0x2963598364805b) (w 0x3e61fb83f5092d 0x197c021805f01fd 0x5842a980930cb6 0x4bc0e986248087))) (q (q (w 0x17c05d40938256 0x192431f86170492 0x25c07e405f8c86 0x1a3407680c2812f) (w 0x2ee0ad853b0c3e 0x3432386590cea 0x3f6006864681db 0x7f40c985b70015)) (q (w 0x6c40b881e309be 0xc44128812b0312 0x15ec29d808500fe 0x58425581dd0b16) (w 0x10420080fb010e 0x5e4061400b8092 0x14ec30c865b021b 0x2c042807f02b6)))))) (q (q (q (q (q (w 0xe7c1b680ea8017 0x4a403440eb873a 0x12ac02380c7027e 0x83c0b081990092) (w 0x84408640698802 0x7940a1813f021b 0x11c04385ad03fa 0x12429d84ab0082)) (q (w 0x186432d815b02c2 0x692005c00b00d2 0x83c2f5855706ce 0x3b40b085710caa) (w 0x914076400b8016 0x1a604481950016 0x1a400f80e10329 0xf02005c0ed0016))) (q (q (w 0x14419281fd0f9a 0x3d402080eb0b56 0x1cc00681310c86 0x2c00680ed00da) (w 0x14401780c280a3 0x1924321815b0a76 0x3400586170c7e 0xbc122806c805f)) (q (w 0x2e00680ed0016 0xd34072402f8152 0xbbc1d180518692 0xe9c02d406980ea) (w 0x2c034805b832a 0x2ac028402f805e 0xbc012800a80a3 0x2c01280fc805f)))) (q (q (q (w 0x7c323400b805e 0x23040f0402f832a 0x5e448e40698286 0x15540c782a30416) (w 0x21403240a982c6 0x30e30d867700fe 0x11dc13080670a0d 0xe9c05540678ba6)) (q (w 0x58425580d081c3 0x2c01b8017032a 0xf7445c40d1801a 0x196410780d101d7) (w 0xdc0b080e10ae2 0x2c00b8195001a 0x3dc11340d1804a 0x3401b808901ea))) (q (q (w 0x3440058017032a 0x7ec075887c81c3 0x96c01c81430226 0x56425585710962) (w 0x42c107816102ba 0x65400680370112 0x11dc02a40eb802e 0x196c30c865505d2)) (q (w 0x2c01b801701d6 0x38404380d1001a 0xefc11f809080ab 0x2ac1fa81f28123) (w 0xc5c1f1834b125a 0x71c0bc80a90a96 0x1004058812d041a 0x3dc02281630aaa))))) (q (q (q (q (w 0xdc00b8195001e 0x7d41d380268157 0xdc04380ab0f42 0x2c00b8195001a) (w 0x282013c02500aa 0xb9409f82d5081a 0x7f40f281e30286 0x43c2da81610956)) (q (w 0x65400680370112 0x154013800b002e 0x7d400e4027804a 0x24c33b81188143) (w 0x21c013800f0092 0x2ae006800b006e 0x17ac1978899052d 0x2ac01380870092))) (q (q (w 0x9c4d140ab80aa 0x44a055c0ab010e 0x56409f825b0286 0x57425881610956) (w 0x7f434287c881a3 0x96c27440e183d2 0x62409e820901d7 0x42c0f281e30286)) (q (w 0x12c40b084ab0112 0xdc00b819502ba 0x38407b80ed801a 0x2c007815b0ac2) (w 0x2ac05080ab004e 0x1ccc048400f80aa 0x3d42f380550f6a 0x21c007810f0b5a)))) (q (q (q (w 0xd9c02540278016 0xba401983cf0906 0x59429b86190112 0x1962025c017032a) (w 0x562013c00f004e 0x3ac09c409184b6 0x42c330804b03de 0x1540fe800d006e)) (q (w 0x43c2d6802705d2 0x1e9c0058017001e 0x43c2d6802703fa 0x74a005c00b001e) (w 0x3e1d5864f12d2 0x4a40a686970229 0x3c10783c904fa 0x3400581610956))) (q (q (w 0x1244b2400f8032 0x1e1413e402784fa 0x654012805e8097 0xfa4043800f046a) (w 0x46202ac00d0016 0x3e40e440a18d2e 0x7b40f5813f04f2 0x24c05083b9029a)) (q (w 0x12ac0ad858b0032 0x2240ae84eb02c2 0x59425780450a16 0x7ac0e440a1810e) (w 0x28402a40ab83da 0x21c0078235032a 0x156005800d07d2 0x5340f489750279))))))) (q (q (q (q (q (q (w 0xc6405440a18772 0xa3c0b880a10a46 0x8e4022812d041a 0x22407b80490162) (w 0x13ac02a810b006e 0x6540b0815d0956 0x2c1f4800d046a 0x3e043800f0032)) (q (w 0x46202ac00d0c8e 0x6402a861f0d1a 0xf0a007c00f010e 0x9ec18b846706ce) (w 0x19341d5823b0ff6 0x3ec0174055818a 0x15c400c8055046a 0xfa40b1855502c2))) (q (q (w 0x8ea017c00d0016 0x193400780190206 0x99a02ac00b001a 0x109411b816f0a06) (w 0x5043a0838f02ce 0xbc02a8235032a 0x19243268019087a 0x12bc0ad858b0ac2)) (q (w 0x2c00683e902ca 0x3c2017c00d0c8e 0x15c40ad858b087a 0xda4233405582c2) (w 0x15411a80e68153 0xbc00c83e9001a 0x1a340c140558016 0x54400487608163)))) (q (q (q (w 0x202c058819f0013 0x154348861f087a 0x154c0ad85610032 0x156005802f02c2) (w 0x128c23b842100a5 0x2a41ef86970522 0x4ac0c380010a5a 0x94410783110362)) (q (w 0x56c2bd800d046a 0x60ca81610ae2 0x10f4405868d00c9 0x24c029c15b0ac2) (w 0x664042807f0032 0x1fc04280010d22 0xfa402a850b0332 0xbc0b284af0032))) (q (q (w 0x3741e740018016 0x3441d380f1040a 0x1a442dd843d03fa 0x43c085801907d2) (w 0xdc0ca8089001e 0x59429b815b0b16 0x400b81610ae2 0x75a017c00b001a)) (q (w 0x4041e2818d062e 0x119c231812906ce 0x65410783df0072 0x3140068037002e) (w 0x3041864039818e 0x3400b8037032a 0x15c401c81650a6e 0x641f481610956))))) (q (q (q (q (w 0xe6017800b0002 0xbc01c861f0131 0x400b8037032a 0x7f4076402f801a) (w 0x7f416340398b76 0x56c2b080ed03d2 0x4017810f0072 0x19ea000c00b001e)) (q (w 0x83c1e08329016e 0x15c431180c7018a 0xdbc073400f82c2 0x3c005800d0c9a) (w 0x2c348800d0c9a 0x74000400f8002 0x17200ec00b04d6 0xccc0ca80891056))) (q (q (w 0xf941d68378805f 0x2ec0cf854d046e 0x1a3430f81610aa6 0x154c00440398832) (w 0x7cc11b400982c2 0x1a34004819f0072 0x314214802f0c3e 0x26000801d001e)) (q (w 0x9140ca80a500d9 0x56c29d80090c8e 0x26000800d003a 0x1fc09581b10169) (w 0x3e00282510622 0x8c41d681850115 0x11dc20c8487119a 0x7600686170c92)))) (q (q (q (w 0x741c2827500bd 0x71412780610526 0x9ac17d83230312 0x193400281dd0af6) (w 0x240058199001e 0x34000842903a2 0x6dc36b82f2800b 0x654052809e801f)) (q (w 0x66429d8073001e 0x2c006800502b6 0x19d2002c0010012 0x400280bb0022) (w 0x16002800d0c8e 0x260248965027d 0x413581cd004d 0x21c0b084ab041e))) (q (q (w 0x3e006800b000a 0x241c11482830945 0x19dc4b2818b0296 0x12412883110c36) (w 0x340e68009001e 0x58425580870002 0x83c005826b000a 0x21c006804a801f)) (q (w 0x83c00581610956 0x8a4141808c8023 0x2140c581d9120e 0x664128831100fe) (w 0x21c107800f0022 0x140b085710956 0x9ec0558376801f 0x2433d86770023)))))) (q (q (q (q (q (w 0x3cc02480451056 0x13ac0b084ab018a 0x842e7400982ba 0xc6c0db86d7106e) (w 0x142c0398079032a 0x12bc00480490332 0x114008400982ca 0x1e1434680fb027e)) (q (w 0x584255800d0d22 0x46005815d09d6 0x254200ec12f014d 0x5842a9867b12ca) (w 0x53446f40218092 0x74010802d0036 0x1cc03f8085032a 0x4401f81990a16))) (q (q (w 0x10a4006800f0012 0x59425780870002 0x2c00281610aa6 0x3e1d6806a8013) (w 0x463238025102d 0x860ad853b0149 0x21c00680090021 0x9ac00a4005800a)) (q (w 0x83407440098496 0xe9c0fe851301a2 0x1a5c311867b0b76 0xdc0ca80890216) (w 0x460068017021e 0xdc00ac0990329 0x32c30d800d002e 0x2240b285370022)))) (q (q (q (w 0x3401b8017032a 0x9e19486fc8023 0x2c00280170022 0x3dc00240118002) (w 0x20c00e8950805b 0x12ac006867b12ca 0x11402481610aa6 0x240088087004e)) (q (w 0x65400580010852 0x340028037002e 0x3440fe82d08013 0x42c1078111010e) (w 0x2401b81950112 0x460068005002e 0x50c12780eb0279 0x12ac0f181e50312))) (q (q (w 0x5c00a402782c2 0x9c0fe85a7002b 0x224087810b0d22 0x3401b8017032a) (w 0x7240da81ae804f 0x1dc0b583f303f2 0x20c0968207003a 0x1a440a6813f027a)) (q (w 0xb40138087008a 0x12ac2a984eb0022 0x4214816102ba 0x5c0ca80890016) (w 0x14004800d006e 0x12ac4a5813e8003 0x84406b400582c2 0xc5c233820b0856))))) (q (q (q (q (w 0x19641df83c106ce 0x15540b085710c7e 0x3400383a902c6 0x2c000865f0cc2) (w 0x1962003c0c503a2 0x4006863f01e6 0x38a004c007018a 0x31432a86590086)) (q (w 0x8d400f81948023 0x196400583e9001a 0x1e00080070012 0x19540a5822102f9) (w 0x56c29d86190cb6 0x3431f80070332 0xb5400d40098002 0x5d4150401b848e))) (q (q (w 0x13c0c482230482 0x50c0a481e503ce 0x186432d80090036 0x21403986610cbe) (w 0x142c0ca819900fe 0x59425780070c7e 0x26005800d0002 0x654004823500a5)) (q (w 0x664285808500fe 0x18fc32f8619000e 0x594257866107d2 0x1e000800b001a) (w 0x5842a983910cc1 0x197c006863f029a 0x8d432c40098016 0x2c1f48089032a)))) (q (q (q (w 0x21c004800d0c7e 0x18a00dc001000e 0x4fc09e8045044a 0x2400d8199003b) (w 0x197c0038087029a 0x340b084ab0c7e 0x52003c0010016 0x18fc004c65f0c32)) (q (w 0x1c00dc00b001a 0x3c03240078002 0x196c042802780fe 0x34000863f0c32) (w 0x760a6801c805b 0x44017c82b0cb1 0x2c0168199018a 0x400d80070002))) (q (q (w 0x1c062802e8017 0x1e01680010332 0x16b40fe810d0009 0x1ed40208047010e) (w 0x3d401680070caa 0x2c31f86190cb6 0x34000815b0a76 0x2f2000c0010036)) (q (w 0x1626484fd003a 0x1e01280010c11 0x2e30487b70bdd 0x2a008c76b0209) (w 0x412005c0250002 0x1f0411e401b8f46 0x5ec43a8462803b 0x274057402d88ee)))))))) (q (q (q (q (q (q (w 0x1cc0478066805f 0xe9c04b4039820e 0x182c110802c807f 0x59439781610ae2) (w 0x76395801c805b 0x1ba020c3a701fd 0x760008601003a 0x15c430480570fed)) (q (w 0xe2021c20f02c2 0x7400080430fae 0x203c2f5401d8016 0x654017803f0082) (w 0x5943978001003a 0xdbc304401d8016 0x404e80af032a 0x6ca017c01d0016))) (q (q (w 0x21c3eb86910382 0x56c2b0802f05d6 0xe40fa801a8073 0x4ca00ec02f003a) (w 0x12040bd842506fa 0x3fc110843d0842 0x17ec3008605068a 0x15840b2872f0c16)) (q (w 0x1f5c017c15b0b16 0x7400580190002 0x2fc39582548073 0x6540b2872f0bde) (w 0x594017872f007e 0x2c01c80190002 0x400688cf003a 0xe8c03a86bc8017)))) (q (q (q (w 0x1c08b813a803b 0x23dc44840078016 0x430280ff0016 0x45c06f4007800e) (w 0x642003c00b000e 0x1d9a005c5c31122 0x1baa015c2190056 0x68c043401d803a)) (q (w 0xe60e18086805f 0x21a01fc1d1118d 0x440434041916a 0x10e00b81948023) (w 0x430785fb0029 0x5c2a74047800e 0x186c00a404b800e 0x11c0ed8006809f))) (q (q (w 0x106006804080a7 0x10433983dd0035 0x5842a980470216 0x1c025804f0086) (w 0x4200dc0530d22 0x11c003810b001a 0x8e414780a08023 0x41408380c500e6)) (q (w 0x1060ae84fd09d6 0x10406f880f0d21 0x6c00c80110012 0x26003810b008e) (w 0x255c1f0820f1171 0x11dc1f140118802 0x109409980ef06fa 0x5ec2a58011087a))))) (q (q (q (q (w 0x107c210858b0ae2 0xcc0ad81610ab6 0x182c2fd84010436 0x1c00086010086) (w 0x1e06f87b70012 0x1c0068001119d 0x1e16a80688003 0x261fb83f108c5)) (q (w 0x98403e800706b9 0x59429b815d09fa 0x461d180e4800f 0x200dc2770001) (w 0x6a400040338396 0x10e06d80008083 0x2023c0d30001 0x33c000404b81b2))) (q (q (w 0x14e14d8000809f 0x202ac28b0001 0xbc00040578512 0x1760ce8000805f) (w 0x202fc74b0001 0x20e40004061910a 0x1963ee800080c7 0x201dc03b0001)) (q (w 0x8ac000406792aa 0x1ae3cf800080d3 0x2036c2ad0001 0xa9c000406f908a) (w 0x1e617f800080ef 0x203ec0d50001 0x8cc000407f90d2 0x626380008107)))) (q (q (q (w 0xa2002c01b0009 0x6e03f803b0072 0x6a01cc23b0c99 0x232c1b9401b805e) (w 0x183c11d8610805f 0x1a4411d86928077 0xe601c864e810b 0xbc2043c0cd0c9d)) (q (w 0x59429b8195074e 0x22e11680ae8113 0x6e00d804f01bd 0x4ea01ec03d0211) (w 0x15e10f805700a6 0x10401d8049005d 0xbe02b81890036 0xee13981250a09))) (q (q (w 0x5ea017c02f00ed 0xf8422a854b083e 0x2cc23181eb0886 0x12ac0ad856108ee) (w 0x260b085710012 0x106017804100fd 0x6202bc18900fd 0x21203bc0570476)) (q (w 0x156c21783170782 0x15c351843d02d2 0xbe017804100ee 0x106017826b0f45) (w 0x6202bc0430d21 0x5340b486e90722 0x6c017804100ae 0xc5c40e84088033)))))) (q (q (q (q (q (w 0x1fec0ec81d508ae 0x56c2b08039087a 0x58c2aa81610aa6 0x190c327864d0756) (w 0x10400c85ff0092 0x142c01a40198036 0xbe0ae84c90332 0x1f201ac6c50035)) (q (w 0x182401685df040a 0x1bc2f5402d8c0a 0x56412e80088073 0x2f40628039040a) (w 0x594257861b0852 0x124200800f0186 0xb2004c01b0032 0x2400c84290802))) (q (q (w 0x17ac09180828013 0xa3c00d87e1018a 0x3c0138198801f 0x125c30d8677008a) (w 0x232c0ad858b067e 0x2600d80090092 0x48c007c0470105 0x1f8430485df00a6)) (q (w 0x142004c01b0012 0x20ac02d80750746 0x2401780c501f6 0x9402d40278032) (w 0x84c198802f01f6 0x2600c8009004e 0x2c47b800f0bbd 0x26004860900ce)))) (q (q (q (w 0x84323400b806a 0x640058075032a 0x20a007c0090262 0x7c023804d0242) (w 0x17fc04385e5051e 0x191c0988075032a 0x2400c800b001e 0x2e024801a8013)) (q (w 0x20a004c00d0011 0x37c085804700a6 0x84c01f400f8012 0x3e006800e8033) (w 0xb5400c805300c1 0x5c2f7800d0112 0x6600d8009001e 0xdc30f80150d21))) (q (q (w 0x240078019001a 0x243db80de8013 0x3e02383328013 0xa00ac0a30239) (w 0x173c0188165075e 0x1b1400586770c36 0xb32001c01b001a 0x18140ad853b1122)) (q (w 0x7402840038006 0x177a005c0030802 0x18240038607001e 0x100400e800b0b86) (w 0x852003c0090006 0x914023819500b2 0x7400386470bca 0xc00680090802))))) (q (q (q (q (w 0x1a441c48004800f 0x2400d802502ba 0xe00680070006 0x12ac2a980810c0d) (w 0x183c0b0801504c2 0x1c00d80030b86 0x694122807a8007 0x58429985e50c8e)) (q (w 0x2400185ff0b92 0x1cc4094003801a 0x6543db802b042a 0x192002c0030096) (w 0x6dc4a0400780ba 0xc3db85ef0096 0xf4002400b8012 0x1bac2f7806b0096))) (q (q (w 0xe00187b70016 0xa4100809100d1 0x2402f82050066 0x3400b8059006e) (w 0x266c4d481df00a6 0x32440c40058006 0x20c2001c0050006 0x19401180290566)) (q (w 0xc4c031807900aa 0x49400481b70086 0x1e401440058006 0x1c2005c0090086) (w 0xdd4009803b00a6 0x1e4003800b012a 0x34004809b0086 0x1f840028003024a)))) (q (q (w 0x268c00d40058036 0xa002c0050c12 0x12003c005015a 0x6c003879d028e) (w 0xa2003c025000b 0x13c03c806d00ba 0x37c02983750012 0x22c0ca40098006)) (q (w 0x1d411680108017 0x1c004800b000a 0x159c0038294800b 0x24002801b02d2) (w 0x1400480b8800b 0x46c0004005800e 0x3000a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h7 h46 h48 h55 h56 h59 h60 h61 h62 h67 h69 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u48 (R u46 Z2332 46) 48) 62)
  have u42 := (R u62 (R u48 (R u46 Z2341 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2343 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2345 46) 48) 62)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u96 Z1225 96),Z2594,Z3965⟩,⟨Z525,(R Z1471 u61 61),(R u60 Z3085 60),(R Z4114 u45 45)⟩,⟨(R (R Z771 u71 71) u95 95),(R u98 Z1826 98),Z3586,(R (R Z771 u71 71) u95 95)⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3861,(R u82 Z1009 82)⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1286 u73 73) u81 81),(R u60 (R u56 Z2665 56) 60),Z4002⟩,⟨Z588,(R Z1551 u126 126),Z3321,Z4148⟩,⟨(R u96 Z815 96),(R u69 Z1882 69),Z3661,(R u96 Z815 96)⟩,⟨(R u69 Z1059 69),(R (R Z2222 u111 111) u123 123),Z3895,(R u69 Z1059 69)⟩⟩,⟨⟨(R u7 Z309 7),Z1341,(R u62 Z2762 62),Z4036⟩,⟨Z616,(R u34 (R u1 Z1666 1) 34),Z3439,Z616⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1985,Z3761,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u82 Z1109 82),(R (R (R Z2326 u110 110) u111 111) u125 125),(R Z3918 u14 14),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u60 Z1404 60),(R (R Z2933 u59 59) u61 61),Z4060⟩,⟨Z703,Z1766,Z3524,Z703⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2061 u112 112) u120 120),Z3826,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2511,(R Z3941 u14 14),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1239,(R (R Z2620 u55 55) u59 59),(R Z3971 u45 45)⟩,⟨Z531,(R (R Z1496 u95 95) u125 125),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4119⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1836 98),Z3601,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨Z1023,(R Z2191 u59 59),Z3868,Z1023⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u18 Z1299 18),Z2700,Z4017⟩,⟨Z595,(R u63 Z1571 63),Z3328,Z595⟩,⟨(R u18 (R u1 Z833 1) 18),Z1892,Z3686,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u69 Z1069 69),(R u48 Z2230 48),Z3900,(R u69 Z1069 69)⟩⟩,⟨⟨(R u7 Z320 7),(R Z1367 u59 59),(R (R Z2801 u120 120) u126 126),Z4042⟩,⟨(R u69 Z646 69),(R u98 Z1735 98),Z3467,(R u69 Z646 69)⟩,⟨Z926,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3765,Z926⟩,⟨(R u82 Z1119 82),(R u63 (R u48 Z2390 48) 63),Z3923,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u14 14) u42 42),(R u96 Z1421 96),Z2958,(R Z4083 u45 45)⟩,⟨Z718,Z1777,Z3540,Z718⟩,⟨(R u18 Z971 18),(R (R Z2086 u42 42) u45 45),Z3830,(R u18 Z971 18)⟩,⟨Z1182,(R (R Z2537 u81 81) u97 97),(R Z3947 u14 14),Z1182⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z1251,(R (R Z2642 u119 119) u123 123),Z3976⟩,⟨Z548,(R u62 Z1507 62),(R u62 Z3195 62),(R Z4127 u45 45)⟩,⟨(R u48 Z795 48),(R u98 Z1840 98),Z3633,(R u48 Z795 48)⟩,⟨(R Z1044 u5 5),(R Z2196 u59 59),Z3876,(R Z1044 u5 5)⟩⟩,⟨⟨(R u69 Z276 69),(R u82 Z1319 82),(R (R Z2726 u55 55) u61 61),Z4023⟩,⟨Z604,(R u96 Z1646 96),Z3339,Z604⟩,⟨(R u18 Z894 18),(R u98 Z1932 98),Z3716,(R u18 Z894 18)⟩,⟨(R u18 Z1081 18),(R u60 Z2243 60),Z3906,(R u18 Z1081 18)⟩⟩,⟨⟨Z399,Z1381,(R u56 Z2878 56),Z4047⟩,⟨(R u69 Z653 69),(R u98 Z1740 98),Z3495,(R u69 Z653 69)⟩,⟨Z937,(R u56 (R u48 Z2019 48) 56),Z3786,Z937⟩,⟨Z1129,(R u63 Z2402 63),Z3929,Z1129⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u96 Z1432 96),(R Z2962 u123 123),Z4097⟩,⟨(R Z722 u110 110),(R (R Z1794 u67 67) u97 97),Z3551,(R Z722 u110 110)⟩,⟨(R u18 Z983 18),Z2096,Z3837,(R u18 Z983 18)⟩,⟨(R u56 Z1198 56),(R u34 (R u18 Z2551 18) 34),(R Z3953 u14 14),(R u56 Z1198 56)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1268,(R u60 (R u56 Z2652 56) 60),Z3985⟩,⟨(R (R Z562 u67 67) u73 73),(R u96 Z1528 96),(R u63 Z3246 63),Z4142⟩,⟨Z808,(R (R (R Z1874 u5 5) u38 38) u45 45),Z3641,Z808⟩,⟨(R u69 Z1052 69),Z2211,Z3883,(R u69 Z1052 69)⟩⟩,⟨⟨Z288,(R u82 Z1328 82),(R (R Z2752 u119 119) u125 125),Z4028⟩,⟨Z612,(R u128 (R u96 Z1651 96) 128),Z3380,Z612⟩,⟨(R u82 Z909 82),(R Z1955 u110 110),Z3756,(R u82 Z909 82)⟩,⟨Z1100,(R (R Z2275 u112 112) u124 124),Z3911,Z1100⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1393 u95 95) u123 123),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z4055 u45 45)⟩,⟨Z660,Z1752,Z3506,Z660⟩,⟨Z950,(R u56 (R u48 Z2031 48) 56),Z3803,Z950⟩,⟨(R u7 Z1141 7),(R u48 Z2453 48),Z3934,(R u7 Z1141 7)⟩⟩,⟨⟨Z518,Z1453,(R u60 Z2969 60),Z4107⟩,⟨(R u7 Z729 7),(R u34 Z1800 34),Z3575,(R u7 Z729 7)⟩,⟨(R u82 Z998 82),(R (R Z2115 u73 73) u97 97),Z3854,(R u82 Z998 82)⟩,⟨Z1211,(R u98 (R u82 Z2577 82) 98),(R Z3958 u14 14),Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1231 u120 120),(R (R Z2615 u55 55) u59 59),Z3967⟩,⟨Z528,(R Z1473 u61 61),(R u60 Z3086 60),Z4116⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1827 98),Z3587,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1010 82),(R u98 Z2158 98),Z3862,(R u82 Z1010 82)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1288,(R (R Z2694 u120 120) u124 124),Z4005⟩,⟨Z590,(R u63 Z1566 63),Z3323,Z4153⟩,⟨(R u96 Z817 96),Z1886,Z3665,(R u96 Z817 96)⟩,⟨(R u69 Z1063 69),Z2223,(R Z3896 u14 14),(R u69 Z1063 69)⟩⟩,⟨⟨(R u7 Z310 7),(R Z1363 u59 59),(R u62 (R u56 Z2768 56) 62),Z4038⟩,⟨Z617,(R u34 (R u1 Z1668 1) 34),Z3460,Z617⟩,⟨Z917,(R (R Z2005 u111 111) u119 119),Z3762,Z917⟩,⟨(R u82 Z1113 82),(R (R Z2327 u110 110) u125 125),Z3919,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u60 Z1410 60),(R (R Z2934 u59 59) u61 61),Z4062⟩,⟨Z705,Z1768,Z3525,Z705⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2062 u112 112) u120 120),Z3827,(R (R Z967 u67 67) u81 81)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2512,(R Z3943 u14 14),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1242,Z2630,Z3973⟩,⟨Z536,(R (R Z1497 u95 95) u125 125),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4121⟩,⟨Z777,(R u98 Z1837 98),Z3613,Z777⟩,⟨Z1025,Z2192,Z3873,Z1025⟩⟩,⟨⟨(R (R u69 Z244 69) u71 71),(R u18 Z1302 18),(R (R Z2721 u55 55) u61 61),Z4018⟩,⟨Z599,(R u63 Z1572 63),Z3333,Z599⟩,⟨(R u18 (R u1 Z836 1) 18),(R u69 Z1893 69),Z3697,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1071 u81 81),(R u60 Z2233 60),Z3901,(R Z1071 u81 81)⟩⟩,⟨⟨Z391,Z1369,(R (R Z2805 u120 120) u126 126),Z4043⟩,⟨Z647,(R u98 Z1736 98),Z3488,Z647⟩,⟨Z934,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3773,Z934⟩,⟨(R u82 Z1120 82),(R u63 (R u48 Z2392 48) 63),Z3924,(R u82 Z1120 82)⟩⟩,⟨⟨Z497,Z1423,(R (R Z2959 u123 123) u125 125),Z4088⟩,⟨(R Z719 u110 110),Z1778,Z3543,(R Z719 u110 110)⟩,⟨(R u18 Z972 18),(R (R Z2089 u42 42) u45 45),Z3831,(R u18 Z972 18)⟩,⟨(R u56 Z1186 56),(R (R Z2538 u81 81) u97 97),(R Z3949 u14 14),(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨Z184,Z1260,(R (R Z2645 u119 119) u123 123),Z3978⟩,⟨Z557,(R u62 Z1509 62),(R u62 (R u46 Z3196 46) 62),(R Z4128 u45 45)⟩,⟨Z804,(R u98 Z1841 98),Z3635,Z804⟩,⟨(R Z1046 u5 5),Z2198,Z3880,(R Z1046 u5 5)⟩⟩,⟨⟨(R u69 Z281 69),(R u82 Z1322 82),(R (R Z2747 u119 119) u125 125),(R Z4024 u45 45)⟩,⟨Z605,(R u128 (R u96 Z1647 96) 128),Z3341,Z605⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),Z3719,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1083 18),Z2253,Z3907,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1389 u95 95) u123 123),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4051⟩,⟨Z654,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3496,Z654⟩,⟨Z940,(R u48 Z2020 48),Z3787,Z940⟩,⟨Z1130,(R u48 (R u46 Z2446 46) 48),(R Z3930 u45 45),Z1130⟩⟩,⟨⟨Z512,(R u96 Z1437 96),(R (R Z2964 u123 123) u125 125),Z4103⟩,⟨(R Z723 u110 110),(R (R Z1795 u67 67) u97 97),Z3560,(R Z723 u110 110)⟩,⟨(R u18 Z985 18),Z2102,Z3839,(R u18 Z985 18)⟩,⟨(R u56 Z1201 56),(R u34 (R u18 Z2557 18) 34),(R Z3954 u14 14),(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1274,(R u56 Z2653 56),Z3993⟩,⟨(R (R Z564 u67 67) u73 73),(R u96 Z1529 96),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4143⟩,⟨(R u96 Z809 96),(R (R (R Z1877 u5 5) u38 38) u45 45),Z3642,(R u96 Z809 96)⟩,⟨Z1053,(R (R Z2217 u111 111) u123 123),Z3884,Z1053⟩⟩,⟨⟨Z293,(R u82 Z1329 82),Z2753,Z4029⟩,⟨Z613,(R u128 (R u96 Z1652 96) 128),Z3417,Z613⟩,⟨(R u82 Z910 82),Z1958,Z3758,(R u82 Z910 82)⟩,⟨(R u82 Z1103 82),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3912,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z404 u71 71),Z1394,(R (R u56 Z2885 56) u64 64),Z4057⟩,⟨(R u69 Z664 69),Z1754,Z3510,(R u69 Z664 69)⟩,⟨Z952,Z2041,Z3806,Z952⟩,⟨(R Z1151 u55 55),(R (R u48 Z2460 48) u64 64),Z3935,(R Z1151 u55 55)⟩⟩,⟨⟨Z519,Z1464,(R u62 (R u60 Z2978 60) 62),Z4108⟩,⟨(R u7 Z735 7),(R u34 Z1810 34),Z3577,(R u7 Z735 7)⟩,⟨(R u82 Z999 82),(R u98 Z2145 98),Z3858,(R u82 Z999 82)⟩,⟨(R u96 Z1213 96),(R u98 (R u82 Z2583 82) 98),Z3961,(R u96 Z1213 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1235,(R (R Z2616 u55 55) u59 59),Z3969⟩,⟨Z529,Z1478,(R u60 Z3091 60),Z4117⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 Z1828 98),Z3591,(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1012 82),Z2170,Z3863,(R u82 Z1012 82)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u18 Z1290 18),(R Z2697 u124 124),Z4007⟩,⟨Z593,(R u63 Z1568 63),Z3325,Z4155⟩,⟨(R u96 Z820 96),(R u69 Z1887 69),Z3670,(R u96 Z820 96)⟩,⟨Z1064,(R u48 Z2228 48),Z3897,Z1064⟩⟩,⟨⟨(R u7 Z317 7),(R Z1364 u59 59),Z2789,Z4039⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),Z3463,Z618⟩,⟨Z922,(R (R Z2006 u71 71) u111 111),Z3763,Z922⟩,⟨(R u82 Z1114 82),(R (R Z2328 u111 111) u125 125),Z3920,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u60 Z1414 60),(R (R Z2935 u59 59) u61 61),Z4079⟩,⟨Z711,Z1769,Z3527,Z711⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2063 u112 112) u120 120),Z3828,(R (R Z969 u67 67) u81 81)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2513,(R Z3944 u14 14),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1247,Z2636,Z3974⟩,⟨Z544,(R (R Z1499 u95 95) u125 125),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R Z4125 u45 45)⟩,⟨(R u48 Z784 48),(R u98 Z1838 98),Z3620,(R u48 Z784 48)⟩,⟨Z1032,(R Z2193 u59 59),Z3874,Z1032⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u14 14) u38 38),(R u18 Z1303 18),(R (R Z2722 u55 55) u61 61),Z4020⟩,⟨Z600,(R u63 Z1573 63),Z3335,Z600⟩,⟨(R u18 (R u1 Z838 1) 18),(R u69 Z1894 69),Z3703,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1076,(R u60 (R u48 Z2240 48) 60),Z3902,Z1076⟩⟩,⟨⟨Z395,Z1370,(R u56 Z2871 56),Z4044⟩,⟨Z648,(R u98 Z1737 98),Z3491,Z648⟩,⟨Z935,Z2011,Z3774,Z935⟩,⟨(R u82 Z1121 82),(R u63 Z2399 63),Z3926,(R u82 Z1121 82)⟩⟩,⟨⟨Z498,(R u96 Z1425 96),(R (R Z2960 u123 123) u125 125),Z4091⟩,⟨(R Z720 u110 110),Z1780,Z3545,(R Z720 u110 110)⟩,⟨(R u18 Z974 18),Z2091,Z3833,(R u18 Z974 18)⟩,⟨(R u56 Z1189 56),(R (R Z2539 u81 81) u97 97),(R Z3950 u14 14),(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨Z185,Z1262,(R (R Z2646 u119 119) u123 123),Z3981⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1521 u14 14) u32 32),(R u62 (R u46 Z3197 46) 62),(R Z4130 u45 45)⟩,⟨Z805,Z1850,Z3637,Z805⟩,⟨(R Z1048 u5 5),Z2200,Z3881,(R Z1048 u5 5)⟩⟩,⟨⟨(R u69 Z282 69),(R u82 Z1323 82),(R (R Z2748 u119 119) u125 125),Z4026⟩,⟨Z606,(R u128 (R u96 Z1648 96) 128),Z3352,Z606⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),Z3721,(R u82 Z906 82)⟩,⟨(R u18 Z1087 18),Z2258,(R Z3908 u45 45),(R u18 Z1087 18)⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1390 u95 95) u123 123),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4053⟩,⟨(R u69 Z658 69),Z1746,Z3498,(R u69 Z658 69)⟩,⟨Z941,(R u56 Z2021 56),Z3789,Z941⟩,⟨(R u7 Z1132 7),(R u48 (R u46 Z2448 46) 48),Z3932,(R u7 Z1132 7)⟩⟩,⟨⟨Z513,(R Z1444 u124 124),Z2965,(R Z4104 u45 45)⟩,⟨Z724,(R (R Z1796 u67 67) u97 97),Z3572,Z724⟩,⟨Z995,(R (R Z2112 u73 73) u97 97),Z3840,Z995⟩,⟨(R Z1203 u32 32),(R u34 (R u18 Z2560 18) 34),(R Z3955 u14 14),(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1282 u73 73) u81 81),(R u56 Z2654 56),Z3995⟩,⟨Z565,(R u96 Z1538 96),Z3317,Z4144⟩,⟨(R u96 Z811 96),Z1880,Z3644,(R u96 Z811 96)⟩,⟨(R u69 Z1057 69),(R (R Z2219 u111 111) u123 123),Z3885,(R u69 Z1057 69)⟩⟩,⟨⟨(R u7 Z305 7),(R u82 Z1332 82),(R u62 (R u56 Z2755 56) 62),Z4031⟩,⟨Z614,(R u96 (R Z1653 u95 95) 96),Z3424,Z614⟩,⟨(R u82 Z912 82),(R u7 Z1965 7),Z3759,(R u82 Z912 82)⟩,⟨(R u82 Z1107 82),(R (R Z2324 u110 110) u111 111),Z3913,(R u82 Z1107 82)⟩⟩,⟨⟨Z405,(R u60 Z1398 60),Z2912,Z4058⟩,⟨(R Z667 u73 73),Z1763,Z3517,(R Z667 u73 73)⟩,⟨Z961,Z2044,Z3809,Z961⟩,⟨Z1156,Z2488,Z3937,Z1156⟩⟩,⟨⟨Z522,(R Z1469 u61 61),(R (R Z3013 u124 124) u126 126),Z4109⟩,⟨Z747,(R u34 Z1811 34),Z3579,Z747⟩,⟨(R u82 Z1000 82),(R u98 Z2151 98),Z3859,(R u82 Z1000 82)⟩,⟨(R u96 Z1216 96),(R u98 (R u82 Z2586 82) 98),Z3963,(R u96 Z1216 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1236,(R (R Z2619 u55 55) u59 59),Z3970⟩,⟨Z530,(R (R Z1495 u95 95) u125 125),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4118⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1829 98),Z3596,(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨Z1021,Z2179,Z3866,Z1021⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u18 Z1293 18),(R (R Z2699 u120 120) u124 124),Z4011⟩,⟨Z594,(R u63 Z1569 63),Z3327,Z4159⟩,⟨(R Z825 u112 112),(R u69 Z1888 69),Z3684,(R Z825 u112 112)⟩,⟨(R u69 Z1065 69),(R u60 (R u48 Z2229 48) 60),Z3898,(R u69 Z1065 69)⟩⟩,⟨⟨(R u7 Z318 7),(R Z1366 u59 59),(R (R Z2800 u120 120) u126 126),(R Z4040 u45 45)⟩,⟨Z630,(R (R (R u34 (R Z1729 u2 2) 34) u38 38) u42 42),Z3465,Z630⟩,⟨Z924,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3764,Z924⟩,⟨(R u82 Z1115 82),(R u63 (R u48 Z2388 48) 63),Z3922,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1415 u32 32),(R (R Z2938 u59 59) u61 61),Z4081⟩,⟨Z714,Z1770,Z3531,Z714⟩,⟨Z970,Z2064,Z3829,Z970⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2525,(R Z3945 u14 14),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z141,Z1248,(R (R Z2641 u119 119) u123 123),Z3975⟩,⟨Z545,Z1500,(R u62 (R u46 Z3194 46) 62),(R Z4126 u45 45)⟩,⟨(R u48 Z786 48),(R u98 Z1839 98),Z3632,(R u48 Z786 48)⟩,⟨Z1038,(R Z2195 u59 59),Z3875,Z1038⟩⟩,⟨⟨(R u69 Z275 69),(R u82 Z1316 82),(R (R Z2724 u55 55) u61 61),Z4022⟩,⟨Z601,(R u128 (R u96 Z1645 96) 128),Z3337,Z601⟩,⟨(R u18 (R u1 Z840 1) 18),(R u69 Z1898 69),Z3706,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1077 18),(R u60 (R u48 Z2242 48) 60),Z3904,(R u18 Z1077 18)⟩⟩,⟨⟨Z398,Z1375,(R u56 Z2872 56),Z4045⟩,⟨(R u69 Z652 69),(R u98 Z1739 98),Z3493,(R u69 Z652 69)⟩,⟨Z936,(R u48 Z2016 48),Z3784,Z936⟩,⟨Z1126,(R u63 Z2401 63),Z3928,Z1126⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u96 Z1426 96),(R (R Z2961 u123 123) u125 125),Z4093⟩,⟨(R Z721 u110 110),Z1789,Z3547,(R Z721 u110 110)⟩,⟨(R u18 Z981 18),Z2093,Z3835,(R u18 Z981 18)⟩,⟨(R u56 Z1192 56),Z2541,(R (R Z3951 u14 14) u45 45),(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨Z186,Z1265,Z2647,Z3983⟩,⟨(R (R Z560 u67 67) u73 73),(R u96 Z1527 96),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4141⟩,⟨(R u96 Z806 96),Z1852,Z3639,(R u96 Z806 96)⟩,⟨Z1051,Z2205,Z3882,Z1051⟩⟩,⟨⟨Z287,(R u82 Z1325 82),(R (R Z2750 u119 119) u125 125),Z4027⟩,⟨Z607,(R u128 (R u96 Z1650 96) 128),Z3376,Z607⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z3722,(R u82 Z907 82)⟩,⟨(R u18 Z1089 18),(R (R Z2270 u112 112) u124 124),Z3910,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1392 u95 95) u123 123),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4054⟩,⟨(R u69 Z659 69),Z1751,Z3505,(R u69 Z659 69)⟩,⟨Z948,(R u56 (R u48 Z2028 48) 56),Z3801,Z948⟩,⟨(R u7 Z1135 7),(R u48 (R u46 Z2450 46) 48),Z3933,(R u7 Z1135 7)⟩⟩,⟨⟨Z517,Z1447,(R u62 (R u60 Z2966 60) 62),Z4106⟩,⟨(R u7 Z726 7),Z1799,Z3574,(R u7 Z726 7)⟩,⟨(R u82 Z997 82),(R (R Z2114 u73 73) u97 97),Z3841,(R u82 Z997 82)⟩,⟨(R u96 Z1210 96),(R u34 (R u18 Z2561 18) 34),(R Z3956 u14 14),(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z1285 u73 73) u81 81),(R u60 (R u56 Z2664 56) 60),(R Z3997 u45 45)⟩,⟨Z587,(R u96 Z1540 96),Z3318,Z4147⟩,⟨Z814,Z1881,Z3651,Z814⟩,⟨Z1058,(R (R Z2221 u111 111) u123 123),Z3886,Z1058⟩⟩,⟨⟨(R u7 Z308 7),(R u82 Z1334 82),(R u56 Z2757 56),Z4034⟩,⟨Z615,(R u34 (R u1 Z1663 1) 34),Z3437,Z615⟩,⟨(R u82 Z914 82),(R Z1979 u55 55),Z3760,(R u82 Z914 82)⟩,⟨(R u82 Z1108 82),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3915,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z411 1),(R u60 Z1403 60),Z2920,Z4059⟩,⟨Z702,Z1764,Z3521,Z702⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2058 u112 112) u120 120),Z3823,(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2499,(R Z3940 u14 14),(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨Z524,(R Z1470 u61 61),(R (R Z3017 u124 124) u126 126),Z4111⟩,⟨Z751,(R u34 Z1812 34),Z3585,Z751⟩,⟨(R u82 Z1008 82),(R u98 Z2152 98),Z3860,(R u82 Z1008 82)⟩,⟨(R u96 Z1222 96),(R u98 (R u82 Z2587 82) 98),Z3964,(R u96 Z1222 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
