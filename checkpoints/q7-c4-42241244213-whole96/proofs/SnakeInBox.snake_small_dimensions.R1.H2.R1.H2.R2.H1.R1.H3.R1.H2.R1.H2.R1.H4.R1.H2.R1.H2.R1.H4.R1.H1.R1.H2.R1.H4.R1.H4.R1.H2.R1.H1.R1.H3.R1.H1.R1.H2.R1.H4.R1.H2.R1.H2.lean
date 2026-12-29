import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2577099 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128653061865496) (lf 90119) (lf 90119)) (lf 11342766217) (lf 1663051) (lf 15906726093)) (node (node (lf 114910844559501) (lf 15369355310) (lf 114910844559501) (lf 114910844559501)) (lf 3288719401) (lf 663625) (lf 3318163)) (node (node (lf 32437673615379) (lf 128658296356966) (lf 32437673615379) (lf 32437673615379)) (lf 101717107957927) (lf 1777753) (lf 3375425)) (node (lf 2214797329) (lf 3825606689) (lf 6241787937) (lf 3342701))) (node (node (node (lf 2617434119) (lf 128653330300956) (lf 2617434119) (lf 2617434119)) (lf 90067113590792198824411146) (lf 129206375243915) (lf 63228563054643)) (node (node (lf 5570453523) (lf 13087752250) (lf 5570453523) (lf 5570453523)) (lf 63225610018867) (lf 63228026183699) (lf 3162391)) (node (lf 102815008776339) (lf 101717107974297) (lf 119311374647496) (lf 3195211)) (node (lf 1400995) (lf 11953940565911115726914) (lf 827491) (lf 3424633))) (node (node (node (lf 352267) (lf 133051511095326) (lf 352267) (lf 352267)) (lf 8633913991695749628042) (lf 5436448781) (lf 7852679221)) (node (node (lf 954862087519248530) (lf 1597541) (lf 954862087519248530) (lf 954862087519248530)) (lf 102816619585683) (lf 1744981) (lf 3162407)) (node (lf 121506840682651) (lf 103366643826842) (lf 120960977617098) (lf 3490135)) (node (lf 30239724216359) (lf 98531217785703672605851654) (lf 127558852821190) (lf 85771570872336))) (node (node (node (lf 3154370577) (lf 1876003) (lf 3154370577) (lf 3154370577)) (lf 12684992653) (lf 114912858300615) (lf 2007229)) (node (node (lf 48932092846101) (lf 14362124374) (lf 48932092846101) (lf 48932092846101)) (lf 12416622771) (lf 16443416725) (lf 3391797)) (node (lf 10738720922) (lf 12684992669) (lf 14832853149) (lf 3162467)) (node (lf 100617059360903) (lf 5436416071) (lf 58830516477995) (lf 133050571571216)))) (node (node (node (node (lf 1335431) (lf 10940022812) (lf 1335431) (lf 1335431)) (lf 15637815465) (lf 58829979639883) (lf 7315726417)) (node (node (lf 792721505079361672) (lf 102266795671606) (lf 792721505079361672) (lf 792721505079361672)) (lf 3288719377) (lf 114912858284177) (lf 3449251)) (node (lf 50031738740763) (lf 12349530278) (lf 5973401625) (lf 3522881)) (node (lf 88521357631633) (lf 1441185969377509408) (lf 1585318752055590944) (lf 3457393))) (node (node (node (lf 13355786375) (lf 95668115193886) (lf 13355786375) (lf 13355786375)) (lf 129204361732267) (lf 129207314768011) (lf 1666395090623021106)) (node (node (lf 12013756563) (lf 12483076154) (lf 12013756563) (lf 12013756563)) (lf 63225878470707) (lf 120410953392339) (lf 3490077)) (node (lf 120409073901723) (lf 1531963) (lf 1794139) (lf 3359055)) (node (lf 10773348927599370633250) (lf 1876169) (lf 1876195) (lf 3539321))) (node (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (lf 7315234859) (lf 15906480331) (lf 16443662517)) (node (node (lf 30238650343447) (lf 15704342595) (lf 30238650343447) (lf 30238650343447)) (lf 6863008549520194945170) (lf 6241853525) (lf 3195179)) (node (lf 6936696433977169445004) (lf 4094124085) (lf 120410617757850) (lf 3440987)) (node (lf 56628540203047) (lf 113812943986823) (lf 1908841) (lf 95667175669776))) (node (node (node (lf 5301854219) (lf 15704342563) (lf 5301854219) (lf 5301854219)) (lf 3288719399) (lf 13960339654) (lf 16443613405)) (node (node (lf 119309428072601) (lf 133055269191766) (lf 119309428072601) (lf 119309428072601)) (lf 12685090997) (lf 48934106488855) (lf 3473719)) (node (lf 1318945) (lf 516127) (lf 778331) (lf 3359079)) (node (lf 6715398561535624495238) (lf 7047159881) (lf 1630361895557480490) (lf 10939990040)))) (node (node (node (node (lf 1597579) (lf 10469531676) (lf 1597579) (lf 1597579)) (lf 1400875) (lf 99739700883462732043010058) (lf 202317388120144)) (node (node (lf 936845490254913672) (lf 117659958689846) (lf 936845490254913672) (lf 936845490254913672)) (lf 97318524526737) (lf 114912656949392) (lf 3383707)) (node (lf 87421711769739) (lf 3825655849) (lf 5973385241) (lf 3227973)) (node (lf 88521290514576) (lf 614467) (lf 106993846205060452603936802) (lf 3391859))) (node (node (node (lf 92919001325703) (lf 13087522846) (lf 92919001325703) (lf 92919001325703)) (lf 102816082649227) (lf 8634058124478159274122) (lf 133605898215603)) (node (node (lf 46732801122323) (lf 133053390143546) (lf 46732801122323) (lf 46732801122323)) (lf 92487031301390908245950482) (lf 133604958691475) (lf 3490079)) (node (lf 8043492070650799079562) (lf 11584834534455804051482) (lf 12765570287955625001034) (lf 3490127)) (node (lf 1417385) (lf 1026937276964864194) (lf 1892455) (lf 3359103))) (node (node (node (lf 13624500363) (lf 1335363) (lf 13624500363) (lf 13624500363)) (lf 7315365933) (lf 14027432077) (lf 7852466233)) (node (node (lf 47830836371475) (lf 117661569302606) (lf 47830836371475) (lf 47830836371475)) (lf 3825639475) (lf 14564368595) (lf 3440943)) (node (lf 8117414155484147122316) (lf 4094009373) (lf 6241869853) (lf 3342685)) (node (lf 88859811084653856798556166) (lf 127008023109831) (lf 7047274569) (lf 13087408144))) (node (node (node (lf 5301985287) (lf 100067235512366) (lf 5301985287) (lf 5301985287)) (lf 96768768688294) (lf 5436465229) (lf 3162371)) (node (node (lf 972878684850651272) (lf 128657491050586) (lf 972878684850651272) (lf 972878684850651272)) (lf 1499191) (lf 12617996333166656798742) (lf 3391803)) (node (lf 2214846489) (lf 4228309039) (lf 6376087639) (lf 3539303)) (node (lf 3288670247) (lf 13490512009) (lf 129758144512202) (lf 10201096216)))) (node (node (node (node (lf 1105927) (lf 119857237147676) (lf 1105927) (lf 1105927)) (lf 32438747488267) (lf 129206509478091) (lf 1990771)) (node (node (lf 1812127763) (lf 126456051843126) (lf 1812127763) (lf 1812127763)) (lf 97318457376912) (lf 63228026200147) (lf 3293455)) (node (lf 120407060603027) (lf 466997) (lf 729113) (lf 3211591)) (node (lf 352291) (lf 1663171) (lf 8634112179769926238370) (lf 3309941))) (node (node (node (lf 900812294115631238) (lf 10604027934) (lf 900812294115631238) (lf 900812294115631238)) (lf 6862972516324592599178) (lf 7315497035) (lf 1099011914909499570)) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (lf 133602945179827) (lf 133605361344659) (lf 3227941)) (node (lf 8043618172539877081226) (lf 103916399648923) (lf 121510733439179) (lf 3359063)) (node (lf 1876141) (lf 56630687948871) (lf 1612345848116297766) (lf 3473791))) (node (node (node (lf 95118293082253) (lf 14362001443) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 1695823) (lf 206715971371064)) (node (node (lf 47832447049751) (lf 126457662455886) (lf 47832447049751) (lf 47832447049751)) (lf 3825639445) (lf 14832836821) (lf 3162419)) (node (lf 2214846491) (lf 103916399599773) (lf 14832853205) (lf 3473761)) (node (lf 127005338443943) (lf 7896134315035445444742) (lf 128108407095464) (lf 9664503824))) (node (node (node (lf 9961593105863934033926) (lf 113261375242286) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 11745444006) (lf 5436465169) (lf 3227907)) (node (node (lf 17044376608787) (lf 15704342629) (lf 17044376608787) (lf 17044376608787)) (lf 11437260579666835947558) (lf 118761685926086) (lf 3522875)) (node (lf 2214830105) (lf 4228325409) (lf 6376054815) (lf 3457387)) (node (lf 3825541129) (lf 15638143177) (lf 1941613) (lf 119856968712216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133051108442136) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 50033081294923) (lf 15906726061)) (node (node (lf 114909770817673) (lf 126455514972206) (lf 114909770817673) (lf 114909770817673)) (lf 3288719401) (lf 5436416017) (lf 3326211)) (node (node (lf 50029859659795) (lf 133056342933606) (lf 50029859659795) (lf 50029859659795)) (lf 101167352135846) (lf 5973401685) (lf 3440961)) (node (lf 270361) (lf 1441185969646010416) (lf 5973352481) (lf 3285391))) (node (node (node (lf 4764917767) (lf 133051376877596) (lf 4764917767) (lf 4764917767)) (lf 90068884478223274941366282) (lf 129207314800843) (lf 1666395641519816786)) (node (node (lf 10403094675) (lf 113262180548666) (lf 10403094675) (lf 10403094675)) (lf 32439150206995) (lf 102157552558725185994768402) (lf 3211543)) (node (lf 120407194820755) (lf 101717107875993) (lf 119311374647448) (lf 3244363)) (node (lf 1466531) (lf 1646787) (lf 860261) (lf 3449251))) (node (node (node (lf 614411) (lf 11677319203) (lf 614411) (lf 614411)) (lf 1417261) (lf 7315628109) (lf 7852433461)) (node (node (lf 17044108140563) (lf 1876163) (lf 17044108140563) (lf 17044108140563)) (lf 133603213631667) (lf 5973385299) (lf 3211559)) (node (lf 103914386186389) (lf 103366643761306) (lf 120960977617050) (lf 3539287)) (node (lf 56628003282983) (lf 98531217821732469624815622) (lf 127558852821158) (lf 86871082516496))) (node (node (node (lf 5301854225) (lf 1335397) (lf 5301854225) (lf 5301854225)) (lf 15906349229) (lf 114363102478534) (lf 1941725)) (node (node (lf 119307280490633) (lf 15369683030) (lf 119307280490633) (lf 119307280490633)) (lf 12685058227) (lf 9003002018649834406036) (lf 3359031)) (node (lf 10738720922) (lf 516155) (lf 14832803997) (lf 3195235)) (node (lf 127005875364007) (lf 5973286983) (lf 1630362445917470794) (lf 85772107743256)))) (node (node (node (node (lf 1597575) (lf 95667980976156) (lf 1597575) (lf 1597575)) (lf 12416524425) (lf 50033081278475) (lf 7315726385)) (node (node (lf 936836693155217544) (lf 12214362166) (lf 936836693155217544) (lf 936836693155217544)) (lf 401453) (lf 114912791199944) (lf 3482023)) (node (lf 50031738707987) (lf 12282380454) (lf 5973401673) (lf 3547567)) (node (lf 88521357598865) (lf 1441184869865881632) (lf 1585318751787155488) (lf 3482023))) (node (node (node (lf 13356032135) (lf 100066161770526) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 8043708269824413548682) (lf 134706483716307)) (node (node (lf 14161240211) (lf 15369453626) (lf 14161240211) (lf 14161240211)) (lf 63225610002451) (lf 133605092925651) (lf 3522845)) (node (lf 120409073868947) (lf 33539064487979) (lf 51133398278219) (lf 3408207)) (node (lf 1384611) (lf 1745101) (lf 1908965) (lf 3187075))) (node (node (node (lf 13624254603) (lf 12482723875) (lf 13624254603) (lf 13624254603)) (lf 4094042157) (lf 13758980237) (lf 1103514964915290292)) (node (node (lf 47830836387863) (lf 15705071722) (lf 47830836387863) (lf 47830836387863)) (lf 8929043885775664726162) (lf 7852466261) (lf 3244331)) (node (lf 8117288054694580748428) (lf 4094124077) (lf 1810525) (lf 3473755)) (node (lf 56628003266567) (lf 127008023060679) (lf 860263) (lf 100065222246416))) (node (node (node (lf 5301985291) (lf 15704809578) (lf 5301985291) (lf 5301985291)) (lf 3154468903) (lf 13893189830) (lf 134156258083004)) (node (node (lf 828750302635262088) (lf 14630559834) (lf 828750302635262088) (lf 828750302635262088)) (lf 12416622741) (lf 47834326425623) (lf 3506487)) (node (lf 2214846493) (lf 4228341815) (lf 778327) (lf 3408231)) (node (lf 8486285992611741450374) (lf 14027399367) (lf 130307900334283) (lf 95667712540696)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 99740291179273090748661770) (lf 202317388120112)) (node (node (lf 7674638256168252833928) (lf 119858981978166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 1728595) (lf 3162383)) (node (lf 102815008792731) (lf 3825655833) (lf 5973385241) (lf 3293509)) (node (lf 88521156264080) (lf 680003) (lf 106994141352965631956762658) (lf 3424627))) (node (node (node (lf 110511187370119) (lf 113260301500446) (lf 110511187370119) (lf 110511187370119)) (lf 129205167055019) (lf 1679437) (lf 134156727894226)) (node (node (lf 10182981059645284720658) (lf 13825065027) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 92487031319405306755432466) (lf 133605361377491) (lf 3522847)) (node (lf 8043618172539944263826) (lf 11584834534455803985946) (lf 12765570287955625000986) (lf 3162451)) (node (lf 1482921) (lf 1630279) (lf 57731273482311) (lf 3383707))) (node (node (node (lf 909820593553113227) (lf 1597603) (lf 909820593553113227) (lf 909820593553113227)) (lf 11879686315) (lf 15906611405) (lf 7047159865)) (node (node (lf 47832446984211) (lf 119860592590926) (lf 47832446984211) (lf 47832446984211)) (lf 4094074931) (lf 14832804051) (lf 3457327)) (node (lf 8117414157133615890572) (lf 11658617006051033448476) (lf 6241820701) (lf 3318163)) (node (lf 88859811120682653817520134) (lf 118211393151111) (lf 7047274537) (lf 113259361976336))) (node (node (node (lf 5301985311) (lf 102266258800686) (lf 5301985311) (lf 5301985311)) (lf 96768768688294) (lf 5436465225) (lf 3187075)) (node (node (lf 972878685320454280) (lf 133055537627226) (lf 972878685320454280) (lf 972878685320454280)) (lf 31339772796951) (lf 12617996332616565440534) (lf 3440955)) (node (lf 2214846481) (lf 4228309023) (lf 6376087631) (lf 3359083)) (node (lf 3825541159) (lf 14564335817) (lf 129758144512170) (lf 13087473688)))) (node (node (node (node (lf 188423) (lf 10469810204) (lf 188423) (lf 188423)) (lf 58827831894059) (lf 113813212455051) (lf 64329148555347)) (node (node (lf 3422740499) (lf 128655075131446) (lf 3422740499) (lf 3422740499)) (lf 97318323159184) (lf 63228026216531) (lf 3326223)) (node (lf 102814874558603) (lf 466985) (lf 5973286937) (lf 3293511)) (node (lf 417827) (lf 1728707) (lf 8929260084949279064226) (lf 3342709))) (node (node (node (lf 900812294652502150) (lf 15369224222) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913991695816810658) (lf 5167996941) (lf 133605831098546)) (node (node (lf 99516339658901) (lf 14630469699) (lf 99516339658901) (lf 99516339658901)) (lf 102816485367955) (lf 8043744303020015894674) (lf 3260709)) (node (lf 1286173) (lf 103916399583387) (lf 121510733439131) (lf 3408215)) (node (lf 1876149) (lf 56630151012359) (lf 1612345848116068390) (lf 3506559))) (node (node (node (lf 112710479126669) (lf 14362632278) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 5436465223) (lf 206715166064696)) (node (node (lf 47832446984199) (lf 128656685744206) (lf 47832446984199) (lf 47832446984199)) (lf 7852204085) (lf 16443449557) (lf 3277107)) (node (lf 2214846487) (lf 12685107373) (lf 121510733455517) (lf 3490145)) (node (lf 100616656707719) (lf 8486430125394151096454) (lf 1925227) (lf 15369109520))) (node (node (node (lf 1187857) (lf 117659421818926) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 5436465169) (lf 3260675)) (node (node (lf 32437673631771) (lf 15705350250) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579666835947542) (lf 14497276114) (lf 3277117)) (node (lf 2214830105) (lf 4094107697) (lf 6375989279) (lf 3178861)) (node (lf 7046897705) (lf 14564270217) (lf 7315742797) (lf 10201374744))))) (node (node (node (node (node (lf 1138823) (lf 86871887822876) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 58829174317131) (lf 130307900154029)) (node (node (lf 114910844559497) (lf 128654538260526) (lf 114910844559497) (lf 114910844559497)) (lf 3288719377) (lf 663569) (lf 3350935)) (node (node (lf 32437673615371) (lf 133056611369066) (lf 32437673615371) (lf 32437673615371)) (lf 101167352135846) (lf 5973401673) (lf 3473729)) (node (lf 270353) (lf 1441185969646010400) (lf 1585318752055656528) (lf 3375473))) (node (node (node (lf 4765048839) (lf 10603487262) (lf 4765048839) (lf 4765048839)) (lf 90068884532266470469812234) (lf 120410416439435) (lf 1666395641519816754)) (node (node (lf 12013707411) (lf 117660227125306) (lf 12013707411) (lf 12013707411)) (lf 63225878454323) (lf 102158438002440724053245970) (lf 3277079)) (node (lf 102815008776331) (lf 101717040857256) (lf 119311374549144) (lf 3293515)) (node (lf 1859747) (lf 1679561) (lf 893029) (lf 3473785))) (node (node (node (lf 2885902347) (lf 11678277678) (lf 2885902347) (lf 2885902347)) (lf 3288703019) (lf 14027432139) (lf 13724904574675183108148)) (node (node (lf 47830433718291) (lf 15435874371) (lf 47830433718291) (lf 47830433718291)) (lf 133602945163411) (lf 6241820755) (lf 3309863)) (node (lf 121506572230797) (lf 102816283967642) (lf 120960977551514) (lf 3359067)) (node (lf 56628540153895) (lf 118211393167559) (lf 127558852591782) (lf 9663963152))) (node (node (node (lf 5301985297) (lf 15435874339) (lf 5301985297) (lf 5301985297)) (lf 1433647) (lf 114363102478534) (lf 1941693)) (node (node (lf 119309428007061) (lf 126458199326806) (lf 119309428007061) (lf 119309428007061)) (lf 12148170901) (lf 1761367) (lf 3408183)) (node (lf 1310879) (lf 516151) (lf 14832738461) (lf 3309923)) (node (lf 127005338427527) (lf 5973352521) (lf 1630362445917470762) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 58829174300683) (lf 7315529777)) (node (node (lf 936845489248239752) (lf 13087719478) (lf 936845489248239752) (lf 936845489248239752)) (lf 401449) (lf 114912791199888) (lf 3514795)) (node (lf 50031738707979) (lf 1515577) (lf 5973401625) (lf 3178821)) (node (lf 88521223381137) (lf 1597507) (lf 1859683) (lf 3506545))) (node (node (node (lf 108862792335495) (lf 102265185058846) (lf 108862792335495) (lf 108862792335495)) (lf 129205167038635) (lf 8634004080183119200394) (lf 134706483716275)) (node (node (lf 14161436819) (lf 126456320278586) (lf 14161436819) (lf 14161436819)) (lf 63225878437907) (lf 118211795902611) (lf 3359007)) (node (lf 120409073868939) (lf 33539064487963) (lf 51133398212635) (lf 3440975)) (node (lf 1417379) (lf 1876173) (lf 1941733) (lf 3219847))) (node (node (node (lf 11476885643) (lf 12483584058) (lf 11476885643) (lf 11476885643)) (lf 3288702989) (lf 14832771277) (lf 7852597337)) (node (node (lf 47832447000599) (lf 16241279043) (lf 47832447000599) (lf 47832447000599)) (lf 8929061900174174208146) (lf 5973385237) (lf 3309867)) (node (lf 8117414157133615939732) (lf 4094124061) (lf 6241869909) (lf 3490139)) (node (lf 56628540137479) (lf 118210990497927) (lf 7047274569) (lf 102264245534736))) (node (node (node (lf 3154370567) (lf 16241279011) (lf 3154370567) (lf 3154370567)) (lf 11142112670088899674150) (lf 1712209) (lf 778303)) (node (node (lf 972865490711117960) (lf 15369715802) (lf 972865490711117960) (lf 972865490711117960)) (lf 16443187381) (lf 12617996333166656897094) (lf 3522871)) (node (lf 2214846493) (lf 4228341807) (lf 778319) (lf 3424615)) (node (lf 8486322021408760414342) (lf 14564270279) (lf 130307900137643) (lf 100065759117336)))) (node (node (node (node (lf 1597587) (lf 113260167282716) (lf 1597587) (lf 1597587)) (lf 58827026571307) (lf 99740291233316286277107722) (lf 202317387923504)) (node (node (lf 1204243) (lf 12214640694) (lf 1204243) (lf 1204243)) (lf 97318457409704) (lf 50033618231379) (lf 3211535)) (node (lf 120407194837147) (lf 466999) (lf 729161) (lf 3342661)) (node (lf 1335331) (lf 811075) (lf 106994141370980030466244642) (lf 3178869))) (node (node (node (lf 92919001391241) (lf 117658348077086) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 5436448843) (lf 134156727894194)) (node (node (lf 86321931657363) (lf 13826023502) (lf 86321931657363) (lf 86321931657363)) (lf 102816619602099) (lf 120410953375891) (lf 3178789)) (node (lf 8043618172539944263818) (lf 11584834533905444192282) (lf 12765570287955624935450) (lf 3293523)) (node (lf 1876137) (lf 47834058006599) (lf 57731273482279) (lf 3408255))) (node (node (node (lf 86321394720907) (lf 13825064995) (lf 86321394720907) (lf 86321394720907)) (lf 12684992683) (lf 15906480269) (lf 206715971502168)) (node (node (lf 30238650327047) (lf 13825253454) (lf 30238650327047) (lf 30238650327047)) (lf 7852171315) (lf 16443416787) (lf 3506479)) (node (lf 1302559) (lf 103916399665309) (lf 6241755165) (lf 3375457)) (node (lf 100617059377319) (lf 127007486173319) (lf 860233) (lf 117657408552976))) (node (node (node (lf 9961448981879765155846) (lf 11677491246) (lf 9961448981879765155846) (lf 9961448981879765155846)) (lf 11812593834) (lf 5436465225) (lf 3195139)) (node (node (lf 7969822190145161560200) (lf 15435874405) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772698647) (lf 119311441748167) (lf 3473723)) (node (lf 2214846481) (lf 4228243487) (lf 6376087583) (lf 3391851)) (node (lf 3825606697) (lf 15638077641) (lf 129758144315562) (lf 113259898847256)))) (node (node (node (node (lf 319495) (lf 15369207836) (lf 319495) (lf 319495)) (lf 58827026554891) (lf 129207314784459) (lf 64329148555315)) (node (node (lf 5570224147) (lf 133053121708086) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 50033618214931) (lf 3490065)) (node (lf 120407060603019) (lf 466969) (lf 119311441764505) (lf 3342663)) (node (lf 811043) (lf 1859779) (lf 8929278099347788546210) (lf 3252619))) (node (node (node (lf 1138699) (lf 126454441230366) (lf 1138699) (lf 1138699)) (lf 8633859947400709554314) (lf 6241787981) (lf 2007157)) (node (node (lf 117108525703317) (lf 14631329882) (lf 117108525703317) (lf 117108525703317)) (lf 133603213615283) (lf 8929188018558074372242) (lf 3309861)) (node (lf 85837127663781805736280084) (lf 102816351084699) (lf 121510733373595) (lf 3424599)) (node (lf 1026919682631073954) (lf 56630687883271) (lf 1612345298024710182) (lf 3539327))) (node (node (node (lf 918828892453707914) (lf 14630469667) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686285) (lf 5302214727) (lf 2007277)) (node (node (lf 84023517546404981246148614) (lf 133054732320846) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7852236853) (lf 14564368533) (lf 3309875)) (node (lf 2080595991) (lf 12685107357) (lf 14832853197) (lf 3514795)) (node (lf 127005875314855) (lf 8486466154191170060422) (lf 59930565173323) (lf 126453501706256))) (node (node (node (lf 82209907429036952849055752) (lf 119858445107246) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288719405) (lf 663629) (lf 3285391)) (node (node (lf 50029859676187) (lf 16241279077) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579666835849238) (lf 14497276102) (lf 3309885)) (node (lf 2214830097) (lf 4094107681) (lf 6241853521) (lf 3244397)) (node (lf 11879653543) (lf 15638012041) (lf 7315742765) (lf 15369175064))))) (node (node (node (node (node (lf 1204359) (lf 10469269532) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 58829979623499) (lf 1067481769849749676)) (node (node (lf 114910844690577) (lf 133052584837166) (lf 114910844690577) (lf 114910844690577)) (lf 401455) (lf 114912858316945) (lf 3416479)) (node (lf 50029859659787) (lf 12349530290) (lf 729175) (lf 3506497)) (node (lf 88521357631641) (lf 1441185969645944864) (lf 1585318752055656480) (lf 3441009))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (lf 102816082665643) (lf 129206509461643) (lf 1666395641519685682)) (node (node (lf 14161191059) (lf 119859250413626) (lf 14161191059) (lf 14161191059)) (lf 32439284424723) (lf 102158438020455122562727954) (lf 3375389)) (node (lf 120407194820747) (lf 101716906541208) (lf 119311240331416) (lf 3342667)) (node (lf 368681) (lf 1745097) (lf 958565) (lf 3506553))) (node (node (node (lf 10403029131) (lf 12214255651) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 14832738507) (lf 16443662549)) (node (node (lf 17044108140551) (lf 15436636262) (lf 17044108140551) (lf 17044108140551)) (lf 133603213598867) (lf 7852433491) (lf 3326247)) (node (lf 121506572181645) (lf 1548349) (lf 990912328639266970) (lf 3391835)) (node (lf 30239724199943) (lf 127007486189767) (lf 127008761233574) (lf 10939924496))) (node (node (node (lf 3154370571) (lf 15436374118) (lf 3154370571) (lf 3154370571)) (lf 3288719403) (lf 13960339658) (lf 1810621)) (node (node (lf 119307817394313) (lf 128657222615126) (lf 119307817394313) (lf 119307817394313)) (lf 16443154611) (lf 48934106587159) (lf 3424567)) (node (lf 1302682) (lf 516143) (lf 995415378645057692) (lf 3342691)) (node (lf 127005875298439) (lf 7047094345) (lf 1630362445917274154) (lf 10200834072)))) (node (node (node (node (lf 1335435) (lf 102265050841116) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 58829979607051) (lf 7047094321)) (node (node (lf 936845490254913676) (lf 113261912113206) (lf 936845490254913676) (lf 936845490254913676)) (lf 401425) (lf 114912791167120) (lf 3547567)) (node (lf 87421711769747) (lf 3825655861) (lf 729173) (lf 3195205)) (node (lf 88521290514584) (lf 581699) (lf 63229100089443) (lf 3539313))) (node (node (node (lf 84122371432583) (lf 10603749406) (lf 84122371432583) (lf 84122371432583)) (lf 129204227498123) (lf 8634058123378647646346) (lf 134706483585203)) (node (node (lf 945853788618653843) (lf 128655343566906) (lf 945853788618653843) (lf 945853788618653843)) (lf 92484965266054652776169490) (lf 133605361361107) (lf 3440927)) (node (lf 6862900449933387776138) (lf 11584834534455804051498) (lf 50033349713947) (lf 3457359)) (node (lf 1482915) (lf 1876181) (lf 2007269) (lf 3416479))) (node (node (node (lf 13624369291) (lf 1597475) (lf 13624369291) (lf 13624369291)) (lf 7315267629) (lf 15906513101) (lf 7852597305)) (node (node (lf 30238650327059) (lf 16241942642) (lf 30238650327059) (lf 30238650327059)) (lf 1482805) (lf 7852499029) (lf 3359023)) (node (lf 8117414157133615939724) (lf 4094074909) (lf 6241869901) (lf 3244381)) (node (lf 88858040197222780681601030) (lf 127007083520135) (lf 7047274537) (lf 9664225296))) (node (node (node (lf 5301854215) (lf 16241680498) (lf 5301854215) (lf 5301854215)) (lf 97318524510375) (lf 5436465229) (lf 25636356158)) (node (node (lf 972878685320454292) (lf 126458467762266) (lf 972878685320454292) (lf 972878685320454292)) (lf 16443154581) (lf 12617996333166656897046) (lf 3359035)) (node (lf 2214846489) (lf 4228341791) (lf 778271) (lf 3457383)) (node (lf 1384489) (lf 15638012103) (lf 129207851638955) (lf 102264782405656)))) (node (node (node (node (lf 873787397950750854) (lf 117658213859356) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827831877675) (lf 120410416455883) (lf 202317119488048)) (node (node (lf 5570207763) (lf 15369420854) (lf 5570207763) (lf 5570207763)) (lf 97318457409680) (lf 63227757764691) (lf 3244303)) (node (lf 102814874558611) (lf 3825655833) (lf 5973286937) (lf 3162439)) (node (lf 319523) (lf 1630403) (lf 133606435250403) (lf 3277173))) (node (node (node (lf 110511187435657) (lf 119857371365406) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 6241755211) (lf 134156727763122)) (node (node (lf 117108257235091) (lf 14362001475) (lf 117108257235091) (lf 117108257235091)) (lf 100617462112403) (lf 133605092909203) (lf 3195173)) (node (lf 8043618171440365453450) (lf 103916399648939) (lf 12765570287405265141786) (lf 3342675)) (node (lf 1482925) (lf 56630687899719) (lf 1612345848116297798) (lf 3441023))) (node (node (node (lf 112709673787531) (lf 13825761358) (lf 112709673787531) (lf 112709673787531)) (lf 11611234445) (lf 8707854109071898132620) (lf 206715971502136)) (node (node (lf 47830836371463) (lf 15369617486) (lf 47830836371463) (lf 47830836371463)) (lf 4094107701) (lf 14295916693) (lf 3522863)) (node (lf 18144022454295) (lf 12685107381) (lf 12839352759550854397980) (lf 3440993)) (node (lf 96218610196615) (lf 127008023044231) (lf 860201) (lf 119856431841296))) (node (node (node (lf 9961593097067841011718) (lf 13087653934) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 11812593830) (lf 663631) (lf 3219847)) (node (node (lf 1269787) (lf 15436914790) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 118761685926086) (lf 3506491)) (node (lf 270367) (lf 4228325425) (lf 6376054863) (lf 3441003)) (node (lf 7046832169) (lf 14027399305) (lf 129207784521898) (lf 117657945423896)))) (node (node (node (node (lf 581639) (lf 126454307012636) (lf 581639) (lf 581639)) (lf 58827831861259) (lf 120410282221707) (lf 64329148424243)) (node (node (lf 3422773267) (lf 12482797626) (lf 3422773267) (lf 3422773267)) (lf 32439284441139) (lf 63227757748243) (lf 3277077)) (node (lf 120409073885339) (lf 3825541145) (lf 119311441666201) (lf 3162443)) (node (lf 1368227) (lf 630857) (lf 1876069) (lf 3375481))) (node (node (node (lf 221195) (lf 128653464518686) (lf 221195) (lf 221195)) (lf 8633913990596238000266) (lf 7315529805) (lf 7852679253)) (node (node (lf 954862087250813074) (lf 1876035) (lf 954862087250813074) (lf 954862087250813074)) (lf 133602810945683) (lf 8929206032956583854226) (lf 3326245)) (node (lf 85837127663781805736280076) (lf 103366643826858) (lf 120410684874907) (lf 3473751)) (node (lf 1368103) (lf 98530627489893313900199942) (lf 127008828350631) (lf 83572547584016))) (node (node (node (lf 2080514059) (lf 14631067738) (lf 2080514059) (lf 2080514059)) (lf 15906250925) (lf 12322848423588720623686) (lf 2007261)) (node (node (lf 31338296188951) (lf 119861129461846) (lf 31338296188951) (lf 31338296188951)) (lf 93091568025198314593337364) (lf 16443482325) (lf 3326259)) (node (lf 86441664369572614550798358) (lf 12685058205) (lf 121510733389981) (lf 3539297)) (node (lf 127004935774343) (lf 1646665) (lf 59930564976683) (lf 128652524994576))) (node (node (node (lf 97316510998665) (lf 11677769774) (lf 97316510998665) (lf 97316510998665)) (lf 3288719405) (lf 5436448785) (lf 3293443)) (node (node (lf 50031738724379) (lf 16242221170) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579116744491030) (lf 14430126278) (lf 3350935)) (node (lf 270365) (lf 4094042145) (lf 6241853473) (lf 3309933)) (node (lf 12416524455) (lf 8560262142083443769480) (lf 13429720636300764741676) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fa483c4b309ed 0x184c21f89098b4a 0xa1c3e4490b8c2e 0x93c2ff490d851e) (w 0x117a487c6110c2e 0x244e23b89118ada 0x243e30885a5121d 0x24561c783950b6d)) (q (w 0x245e0cb819d0b71 0x69e0d381f11215 0x1064485c3f30761 0x119a48cc46b08d2) (w 0x243e487891b88da 0x247623583eb08cd 0x185a48fc3c509f9 0x1ecc3b44921921a))) (q (q (w 0x1ab63d986ac9247 0x1b463b687a30da1 0x1c02492c5190ffd 0x4240af49278f66) (w 0x121c233492986d2 0x1c2634787089257 0x18ac27d492d8712 0xf141d884190be2)) (q (w 0x1404323865d0b5e 0x24c63d187a0925f 0x1e8c3c349338e06 0x24de30b89358f42) (w 0x24be280892f09f9 0x170249cc28f0711 0xfd4234493b8b2e 0x24fe28f83b0927b)))) (q (q (q (w 0x21c2367c7b30d9d 0x24624a0c36706ca 0x1e8c3ab49198b5e 0x25162c589438f42) (w 0x15bc2c549478cb2 0xa3c30b494982ee 0x252441e87c30b96 0x19524a5c7570f0e)) (q (w 0x246427e494d8b96 0x1ab43aa49198c8e 0x253e3d8866e8d5b 0x1ecc3cf49518d22) (w 0x255629384fa92a7 0xc5434487a10cb1 0x25324abc8991296 0x1d524a5c94b1262))) (q (q (w 0x1ab44a449598f66 0x252e4a5895692b7 0x19bc3aa87b30f61 0x1e7a4aec58b12af) (w 0x25342db895f9246 0x1ecc37749618b96 0x162c19987550ddf 0x207c2b48365069a)) (q (w 0x25844778899115a 0x59c0b4818701ee 0x11b4243894b02ca 0x12143ee494b88ce) (w 0x259624287c292c7 0x8441e883b31295 0x1c4c3a986bc9297 0x25a61d089678352))))) (q (q (q (q (w 0x19644b5c9510f3d 0x25524b7c31512db 0x16342fa863d1296 0x197c2a0865d0be2) (w 0x16bc1e283b10832 0x196449983889297 0x20f418a828702ee 0x25c64a088991106)) (q (w 0x16f44b9c68b0edd 0x4844b0897092eb 0xd041198237002e 0xecc330863d1296) (w 0x16342fa83d307a2 0xf141d884190be2 0x7aa4a5c65d0b5e 0xc1c0ff81bd0452))) (q (q (w 0x256c0af49718616 0xf444b8894a92b7 0x106432e85f507a6 0x18b42d783c50762) (w 0xec420c85f10c56 0x16bc4978919078a 0x246632486470cba 0x24be0d081a50be5)) (q (w 0x22444a5c3650cdd 0x8cc43d4977858a 0x25e644882c90392 0xbc40e783670cdd) (w 0x1b0c0d3c1a712f2 0x1d8c33986770ef6 0x25842dd85950ec2 0x238445b88590c32)))) (q (q (q (w 0x1a243c387690b96 0x1a443d889770f42 0x16e24bdc94d0f3e 0x1d8c3628595034e) (w 0x19cc33b86810ef6 0xefc38b87190e36 0x25dc00b801912f6 0x1a243b487b10f0e)) (q (w 0x25343cf87a10d22 0x22dc42c86190b96 0x24f42e041a791c2 0x1d8e4728677878e) (w 0x192422c863d034e 0x237c2b484270be6 0xf7c49789190846 0x19742f884190762))) (q (q (w 0x25320d3c5af0c8e 0x19dc47283df92d6 0x2ac1a088a506c6 0x18f40d3863b0976) (w 0x191c20c83b10cc2 0x108c46f85690b5e 0x197449789190be2 0x1a443cf8656834f)) (q (w 0x24f644887b1062a 0x16c42e589710cde 0xd8c3b1863d0b5e 0x2ac0038341114a) (w 0x192433084bb0c5e 0x191c20c83b10be6 0x108c46f85690b5e 0x197449789190be2)))))) (q (q (q (q (q (w 0xb1449e89768ec7 0x254e4a986e2927b 0xd9418a82f90cae 0x25de14e889112f2) (w 0x3cc40b81871069 0xcd4186834d0212 0x1e7c3788657065e 0x1ec43da86910d0e)) (q (w 0xb0c45283630cde 0x24f400b803312ee 0xa7433b88e50b96 0x14643fb87630c76) (w 0xec42b481a70a02 0x108c20c821111be 0x16bc2f885f3084e 0x246432486470c7a))) (q (q (w 0xc1a0d3c65d125e 0x1d8e32b8687861a 0x17bc235493d8b96 0x22941b1866e92ef) (w 0x16dc1d98977067e 0x1e7c34887690f62 0x24f62e5858d127a 0x195a4bcc4230a81)) (q (w 0x25ee1b2831512d6 0x15a44bd893d1121 0x23942e5897911be 0x69c2cb862b0c5a) (w 0x198432f863d1232 0x17c20d3c65d125e 0x69c48cc399073a 0xecc23541a78cba)))) (q (q (q (w 0xc2c0df85bb127b 0x1d8a4bec7690b96 0x172c4be86910f3e 0x7741fa85d88ec7) (w 0xf442e385c108c6 0x18f42d787631202 0x25f610185d88ec7 0x171c2e0846307ea)) (q (w 0xf4c235497f87a2 0x1d8c4bd889a9303 0x25fc48085cb0c7a 0x69c2b485af11ce) (w 0x25ee28084fa8ec7 0x1dec4874983929a 0x16dc2ca87610ce6 0x1a4434487690f0e))) (q (q (w 0x10cc4c1879f0f42 0x11ac1d983c50762 0x186431e87630c5e 0x232c46488690c8e) (w 0x25fc48085cb11f2 0x1d8e0d385af11ce 0x23c4487c4b30a81 0x69c473865f0ec6)) (q (w 0x13dc1f984688ec7 0x105c1d8897f878a 0x261e222890a930b 0x262e27b898988d2) (w 0x1ec44a5c94b1135 0x1e7c00b8691058a 0x24041d889830836 0x262c1e883c507a6))))) (q (q (q (q (w 0x18ec4c288f10ad2 0x21ac323863d0b5e 0x1d8c0d388e71196 0xec420d80169307) (w 0x26361e283d3130b 0x1e124c7c44508d1 0x185c3d889918f66 0x24044c9c5cb0cde)) (q (w 0x1f7c2e08363051e 0x11b424483f5115e 0xec402784690682 0x15a44c6898f085e) (w 0x12cc25b862f11e2 0x19842d787631306 0x239c465886b0c8e 0x262c2354763834e))) (q (q (w 0x1d8c2cc862b07a2 0x69c43588cb11ce 0xec20d3c6470b5e 0x260e24387638912) (w 0x1af40de82430351 0x1c4c184868103ba 0xc642ea83a11136 0x24040fd830d062a)) (q (w 0x253432c8655092a 0x1a2439c87a109da 0x162c3aa87570d22 0x10cc24387df030a) (w 0x16bc23683eb0762 0x232443588690c7a 0x15ac28388f91196 0xb1418346818766)))) (q (q (q (w 0x11ac34084669317 0x191c32f854111e2 0x54a340c1a70c92 0x106c2258017016a) (w 0xf54400818d0762 0xc743ef8821078e 0x196424285511202 0x1e7c2c58587129a)) (q (w 0x21ac31e85af0eaa 0x262c44d498d9196 0xc2a4cac30d062a 0x265e162863b0b7e) (w 0xec420d80171296 0x258448083c707aa 0x1c3433987610b2a 0x16bc240847d0742))) (q (q (w 0x21ac43486190c7a 0xecc47c88cb1192 0xf1c1ea89849297 0x253432c8901132a) (w 0x162c3ab86890f42 0x1ec427684951296 0x16bc4c686910e72 0x191c330865f0c7a)) (q (w 0x15ac28388cb10d6 0x252e1d98681034e 0x166400b80a90c75 0x105c1d883c70792) (w 0x20fa4c2c543084a 0x26360b4817702ca 0x16bc4c288f11296 0x232c43586470cbe))))))) (q (q (q (q (q (q (w 0x79c44d494b8d02 0x196448083150b8a 0x1d5c34487a1129a 0xfd43ef81850b16) (w 0x11b422283b10912 0x232c31e85af08d2 0xd8c0c2895c930b 0x11b424488af0fbe)) (q (w 0x14423483b10686 0x232c2d7841b009e 0x25244a186589333 0x150c091883f132a) (w 0x232c2368445085e 0x26144cc801708d2 0x197c31e86811296 0x232c43586470cc2))) (q (q (w 0x1a060d3856b0a0e 0x252e3488363129d 0x19641a0879f115e 0x198431e89950156) (w 0x18bc0d3856b0a0e 0x2614235494f8d02 0x253434687a6930b 0xf5427689010e82)) (q (w 0x141c31e89850766 0x1d542c547a78ad6 0x1ce40bb846d0d22 0x49c276883f08ce) (w 0x109423585450766 0x253c25d87a7002e 0x141c2b586810926 0x191c32f886b1196)))) (q (q (q (w 0xf72340c1a709ca 0x17c42cb846b123a 0x251a3d3c005084e 0x1f7444c8185062a) (w 0x141c2b58961128f 0x18b423684870616 0x10642f884670b1a 0xf541e4802b0762)) (q (w 0x191c31e85af0766 0x24bc27287a7002e 0x1a3c359494f8cba 0x11a420c87628d67) (w 0x1e743be476388d6 0x6a42ff86b9130b 0x17fc4c28710932b 0x1d7434e49858742))) (q (q (w 0x266611982788d3b 0x724136499b83c2 0x24de49b894c933b 0x267e2e5828f090a) (w 0xc224d0c2c3060d 0x11b44ae49a383c2 0x141c2b58469134b 0x266c45649a7830a)) (q (w 0x12144cf89471106 0x141c4d3836706c6 0x253c3b1863d0ad6 0x24bc27287a7002e) (w 0x1e9e2d786470cba 0xcfa4a3c46d08d1 0x1f2c11989a78586 0xd8c1b287c90f9a))))) (q (q (q (q (w 0x1a443d8866f06ce 0x141c2e586550f3e 0x18f43d387dd0ad6 0x69c4a787630cc2) (w 0x1d8e2d786470d02 0x171c10186770bb1 0x253c3b185970b82 0x1d8e0d386810b5e)) (q (w 0xec23d3c2870711 0x165c2f884190cee 0x19de32e86470b5e 0x16bc4a7c2c512e1) (w 0x25bc44c4971800e 0x18f4441836712e2 0x25be32e892f0c92 0x25b418a894f1131))) (q (q (w 0x25bc11988ad06c6 0x18f42d7856b0a0e 0x1c32e892f0c92 0x18f41ef496f8cee) (w 0x25be2b5896f0a0e 0x1a344b8c7bb0cdd 0x19ba4d5c6b11353 0xecc23449ad8ad6)) (q (w 0x20624d8c4ed135f 0x26b24d9c385069a 0x19643cf86910f62 0x4841a046918a0e) (w 0x8cc41649ad858e 0x253c44449b59052 0xd8c1b289b5135a 0x19dc4b7836706d2)))) (q (q (q (w 0x24bc32486610b5e 0x11a233bc0070cba 0x267c1d987cd0912 0x24be456850712c2) (w 0x22624a7c36307bd 0x25b41868315060e 0x15ac1b18507129e 0x163431e892f0c7a)) (q (w 0x198419f865d0be6 0x16f40df830a925f 0x106449783b0929f 0x17cc2fa85970c5a) (w 0x191c2d787630cee 0x2464340865d034e 0x22220d3c65d0d02 0x237a316c36306ca))) (q (q (w 0x150a33bc5690ad6 0x262423546818246 0x171410683048ec7 0x172c490491983ba) (w 0x15a42b788369243 0xd9c1b18872925f 0x2294283895c92df 0x267e32986169313)) (q (w 0x1d543c283890b16 0x7942e249b78e02 0x68c16380169373 0x237c1e888ee9377) (w 0x1ad43d586d8937b 0xbe236cc1a90562 0x175c30949bf862a 0xfcc27e49c18506)))))) (q (q (q (q (q (w 0x26443b449c387d6 0x1c024e2c6111323 0x78c2e149c78dde 0x272e1ae83409393) (w 0x5a4e6c1611051 0x3b24e7c8b910b6 0xc8c07549d18a3e 0x27561b1838693a7)) (q (w 0x1c1c4ebc75d0eb5 0x276e3c5872e93b3 0x1b54398c75d0e61 0x1a2634486e68dab) (w 0x20b2373c571106d 0x47400b436b86d6 0x1ecc3a249dd8232 0x1bda4efc7550e8b))) (q (q (w 0x1ebc37849e18d1a 0x27864f0874c93c7 0x228442689dd114d 0x22f442f801693bb) (w 0x47c08b811b10bf 0x213400b49dd93ba 0x1e0c35d484d9142 0x2ce05981a90d3e)) (q (w 0x19ba34fc3d108c5 0x105c2a249e58f6e 0x147449f49e78aba 0x27a634586d2927f) (w 0x4ca4f5c56b10f5 0x2342099c135001a 0x4ba09ac8330af2 0x20d24f6c011002a)))) (q (q (q (w 0x4d609a857b0aee 0x27be0918127002d 0x27c61cc839b0a81 0x1b8a4f9c56911d9) (w 0x16942f146e38f66 0x1a3437549f58b42 0x1cf24fbc6b105fa 0x27ee35789f98f46)) (q (w 0x1ecc39c49fd89e2 0x1aba500c79f13ff 0x212400b4a038d12 0x1e2c3dc4849911a) (w 0x1b4e33786d3140b 0x1cb236bc68f0dad 0xc544484a0793f2 0x282e0f1830a9413))) (q (q (w 0x2242506c55d0761 0x27fc3aa4a0f8a0e 0x1a3634686b09423 0x1b6a358c12502c5) (w 0x19f635d82b30cfa 0x216e471885b0379 0x1afa509c70d0741 0x259a342c1a90d0a)) (q (w 0x9e235fc3a105b2 0x259e113833f0602 0x58250ac3651055 0x16bc31a4a178242) (w 0xcfa50dc5a91433 0x217a50ec341009a 0x27641c34a1f8ad2 0x288e09481669443))))) (q (q (q (q (w 0x13ea512c56b1149 0x68c1854a27896a 0x48442f4a29833e 0x9ca515c129024a) (w 0x4940b34a2d8466 0xe5c1cd84fe945f 0x4841b288489463 0x8cc2fa4a33824a)) (q (w 0x28de2cb85f2946b 0x9da51cc12302c1 0x1ecc3944a3b83c6 0x1d1a51fc755147b) (w 0x1cee39d87478f5e 0x11a2520c3d108d1 0xe5c1ee4a43878a 0x20a41b78872948b))) (q (q (w 0xdd41b6882c948f 0x1e8c396436d948e 0x21e42bd8828948f 0x1b9e37388349493) (w 0x1b9c2bc857511bd 0x292e21285408dcf 0x9e2526c1e30b89 0xf740288a4f83c6)) (q (w 0x23ba528c46908ce 0x249c3d84a538936 0x207a493c66f070e 0x22c252ac8ad069a) (w 0x20a252bc823069a 0x16ea52cc36906ce 0x297641e8a5b8b96 0x172c52e89910c2d)))) (q (q (q (w 0x21dc00b4a5d907a 0x28a400b4a5f908a 0x5a530ca311453 0x20d242bc8b510ae) (w 0x20f2531c56b0ade 0x163c41f4a658ade 0x15bc534c84114cf 0x29b617280c094d7)) (q (w 0x209a537c56f1075 0x16bc3194a718ade 0x8c413a4a738b52 0x147425684fa94eb) (w 0x7ae0cf81ea94ef 0x14823ddc75d0f75 0xc1a53cc3a9075e 0x11142484a7b8582))) (q (q (w 0x29f6234846b07e6 0x185c53fc68b0f11 0x2a0e283887a9503 0x2a161d383ab0921) (w 0x11a23b9c7b30ee5 0xa141c44a8787aa 0x2a2e13d82769513 0x2223c9c7a30f25)) (q (w 0xf4c2344a8d8092 0x2a460c38160951f 0x2a4e0d881b70649 0x13e254ac3d30059) (w 0x23ba54bc3970736 0x1b9254cc8930392 0xffa54dc7910f5e 0x1e7c32d4a9d841a)))))))) (q (q (q (q (q (q (q (w 0x2a86377879e953f 0x2a8e17082e90681 0xcc2552c22704e9 0x2aa61c28aa7938e) (w 0x1ad4555c7ab0ce1 0x874556c1a90006 0x18fc32c4aaf842a 0x2ace3d787909563)) (q (w 0x16f43c887af0ed5 0x137406047918c52 0x2ade1fd8038956b 0x19c633986710005) (w 0x1daa339c3eb1489 0x254c32d4ab993c6 0x19cc2334abb85fa 0x94c11f467388d6))) (q (q (w 0x2afe4e38332957b 0x2372560c31510e1 0x15b44474ac38ada 0x15a42b688d2958b) (w 0x2b2620b846a958f 0x2b2e33682a90669 0x16f2347c68f0df1 0x16a42cd46f98392)) (q (w 0x1a2c374459b834a 0x13402785f6959b 0x2b46211846a959f 0x108c569c56b11a1) (w 0xe2256ac56d0cee 0x172c32d4ad7862a 0x1a2e345870495b3 0x2b6e2b6856f1065)))) (q (q (q (w 0x2aa256ec92f0846 0x9d2554c66d069a 0x1a2c3c44adf8466 0x185a570c3890d17) (w 0xaa45544ae3890a 0x2b9e2b787e495cb 0x18a2574c56f1055 0x15645064aeb8552)) (q (w 0x1522576c541141b 0x15b45694aef93de 0x5c2b7883095a7 0x136c3254a7194e2) (w 0x2bce2b7882895e3 0x20fa57ac12b0a85 0x1e2c3bc4af78ade 0x2b2c2f486f50ef3))) (q (q (w 0x2bee12d827495f3 0x7f413a4afd84aa 0xbe4566876e95ff 0x2b2a566c66d0b7a) (w 0xcc255cc5bd1572 0x1ebc3ba4b018552 0x2c0e2b688568eeb 0xcba582c4d50979)) (q (w 0x15a44534b078d1e 0x23ba584c1230242 0xe6c2a44b0b8ad2 0x15b446c4b0d8732) (w 0x1cce3d58732961f 0x18f432c4b118e1a 0x1c7e3d5871e9627 0x24e258ac4230a91))))) (q (q (q (q (w 0x27fc3c24b178cda 0x2c6e1e384689633 0x1db258ec4b30a91 0xf442354b1f8f46) (w 0x2c8e01584fe9643 0x13ec592c4d90761 0x9d2593c44d1386 0xac27e4b29809a)) (q (w 0x2cb609181669657 0x2be2597c1b70535 0xf4c27f4af98b1e 0x2cce0d883269663) (w 0xa5a59aca8b0c2d 0x119a14bc2990362 0x26442dd4299809e 0x18f432b4b378c2e))) (q (q (w 0x2cee3bc85e69673 0x7aa59ec39708d5 0x2d061838b3f83fe 0x1fa400b4b438616) (w 0xe6459e47e98fe6 0x1e1e3c38616967b 0xe840018aab0e19 0xa7c1538aac8e1b)) (q (w 0x6ae0d580169557 0xc2a5a2c58d0c69 0xb0c1a24b478586 0x2a865508ad89693) (w 0x2d2e43d857110f9 0x236a2ccc5a90b31 0x15b443c4b4d8ada 0x28865108586969f)))) (q (q (q (w 0x1e325a8c4850b15 0x12cc27d478d8eba 0x2d5649f84fc96a7 0x150c5abc4df0c65) (w 0x2a9c4ea4b59895e 0x108c2314aa7869a 0x13fc1f684fa96b7 0x19f633e81a896bb)) (q (w 0x1ab60af86ad0b0d 0x2d7e2a484470a85 0x166a5b0c2c30c75 0xadc1834b638b7e) (w 0x2d9e4ab858696cb 0x14c45b4c7470f69 0x102c3864b6b8cde 0x13c21644038806))) (q (q (w 0x192a5b6c5430a82 0x19525b7c2e70c5e 0x170431985c90c7a 0xa41f8803a96e3) (w 0x1c325b9c20b0077 0x14d25bac49d092a 0x57a5bbc40901fa 0x196a1b7c36f01f6)) (q (w 0x25162e58519128a 0x119c026844d0a89 0x5925bcc42504ea 0x12a42154b7b8312) (w 0x13fa5bec3990762 0x69c31b4b7f87a2 0x2bfe57f82789703 0x119a3dac7b50cdd)))))) (q (q (q (q (q (w 0x277c2c34b838802 0x26a43a64b858a66 0x1a0c37f87269353 0x1e6a5c3c0030826) (w 0x73c32286c70dfe 0x253432d831b0632 0x21fc42184950a0e 0x13fc43d44958b96)) (q (w 0x16e41d98025092a 0x1e8c3cf876d0b6e 0x19bc3d887b70f66 0x165c4b788830b96) (w 0x2e0431982c30b1a 0x22142498619034e 0x17c224ac2f10ad2 0x2e2620c86c78c02))) (q (q (w 0x11b43d987391361 0x60c32d89450f3e 0x5924d8c5cb063a 0x1e343ad4b8b8316) (w 0x6145a889210eb7 0x24aa3c6c7c9090a 0xb0c31a4b8d882e 0x2e460898162971f)) (q (w 0x4540b14b938312 0x162c51f845e972b 0x2e5e2a8880a947f 0x18425ccca0305f5) (w 0x15445b34b9b88ee 0x27f64fe815e973b 0x1f225cfc4730b15 0x1eec3a04ba188f2)))) (q (q (q (w 0x2e8e27887bb8cde 0xdb44d5c9ab1251 0x202a5d2c82910e6 0x2ea62a88ba786ba) (w 0x2eae0ed83230611 0xe825d6c75b0c21 0x3bc3f547158e2a 0x18ca5d7c0df02d2)) (q (w 0x2ece2cb8bb18c8e 0x20a42ba81711749 0x2e1c4d48536974b 0x1cdc2528b850a9e) (w 0x30c00186830dfe 0x1fac5d28171018e 0x210c43a84fb0a3a 0x15a427284c10bb6))) (q (q (w 0x21cc414810906da 0x1fac18e89449353 0x13ec0b4846d0a3a 0x15a44d4816508ce) (w 0x26a601e888308b2 0x16dc3378a050edd 0x25ec4d44a058b96 0x18dc16282c3002e)) (q (w 0x186443b88450c8e 0x16dc4af865a9353 0xecc5d2c8830b96 0x14743f5831709fe) (w 0x18cc2c688710a02 0x1ee43374bb58c8e 0x28165028882976f 0x1ecc3c2891b0c21))))) (q (q (q (q (w 0x17e42e585b70ed2 0x2ed427b83b31106 0x26a432386330b1a 0x27142db49a990fa) (w 0x26a41ee846a938b 0x5a40b043dd90ee 0x1ec44ac85849353 0x26464c885b692b3)) (q (w 0x2ed62e584771389 0x2e8a3a0c75d0e81 0x2ed25d1c0d906e6 0xee432386330b1a) (w 0x8dc4dd4bb98bf2 0x13fc5dc887a9777 0xf7443c887707b6 0x1a3c3de43dd9106))) (q (q (w 0x15025dec66f066a 0x19ba1eec3dd0ab2 0x17ac5d84bbf92de 0x18421eec3dd1783) (w 0x220c2e5894d126a 0x1bb638586ec926b 0x2f0e33782fb0f7a 0x13fa5e2c18316cd)) (q (w 0x21e45da8bc78766 0xecc4e24bb59302 0x172c233846d08d6 0x2f245dc88789793) (w 0x18cc2c68bb510f6 0x17e444183dd0c8e 0x119c43c43dd9782 0x24d623b8934976b)))) (q (q (q (w 0x2ee6308875b0b09 0x8e25e0c93d0b6d 0x1bb417f4bc9867a 0xf765d983dc9797) (w 0x18525e6c02b0611 0x1345e44bcf88ee 0x2f4630083b09793 0xf7643b888107ba)) (q (w 0xee43088b1909d9 0xc345d74b1988ee 0x1d6432d84ef0b16 0x1e243c587a50e7e) (w 0x119c2368baf8c22 0x21ec5418b1910f2 0xec425584d709a2 0x21dc44085cb0c02))) (q (q (w 0x220c1ee84930bf2 0xb0c4b74bd38ad2 0x2e9416d864497ab 0x1e641d9859512c2) (w 0x1c4c3a984690eca 0x11b4240847d0742 0x220c43f884310ea 0x172c58c8879175e)) (q (w 0x17e42ed86191506 0x135c26085690926 0xec4255887b09a2 0xf7444088770892) (w 0x57a4b0cbd31106 0x2c645da4baf81b2 0x11242278a830b96 0x12bc43d83b10ad6))))))) (q (q (q (q (q (q (w 0x22044b0887d0966 0xf7424985f910ee 0x172c2db49619106 0x2ed610283089633) (w 0x5dc5e9c1651051 0x7742e14bd782d2 0x17dc5e4854497b3 0xec422484530c0a)) (q (w 0xe82302c597095e 0x2eec16447118e22 0x22045e84bc983ba 0x109c1ec4bdb90ee) (w 0x17042e1802b002e 0x6c412c85d90bee 0xae41ea81e897bb 0x17640de85c10b86))) (q (q (w 0x170c1ea8bc897bf 0x2f260d985970b82 0x1ecc23687550b09 0xecc276873908ce) (w 0x2f7c5e482030b8e 0x15a443b8881108a 0xf625f0c5970bee 0x2f8e2e085c30056)) (q (w 0x11dc5dc8be58b92 0x171a5dcc87710f2 0x5c0ef8be787aa 0x2f7c5f08be9884e) (w 0x15a424985f91772 0x135431a8a8310f6 0x2f6c25884ab17ba 0x21dc4b0859707ba)))) (q (q (q (w 0x162a5dcc8451102 0x11b40a5875502d2 0x119c02680490f66 0xf5427680170e72) (w 0x2f2410185c70766 0x2f7c5f485970bee 0x1cfc2764bc98b2e 0x171c3c483b30f16)) (q (w 0x17242ec82030c22 0x2f2443c847717c6 0x2f745dc85511016 0x134c43d8a830c6a) (w 0x12c425584d709aa 0x21dc440884517b6 0x165c1ee84930bf2 0x171a3c4c56912c2))) (q (q (w 0x2f924bec5c112fa 0x18d431e865508ce 0x112422784b30c0a 0x1e7c2cb84af0762) (w 0x15ac27687390f66 0x21f4259887b1506 0x124c43b88450f12 0x165c4be83b307ba)) (q (w 0x1ed21eec88112c2 0xccc302c6f10f5e 0x1ce621384668de3 0x119a3c4c1850f91) (w 0x42419a49618832 0x2964094896e9773 0x2f6e08485349793 0x18ca389c7130741))))) (q (q (q (q (w 0x25342db863d0b1a 0x1ecc3d1879f0eda 0x1ec62e587b10f6e 0x2e025eec30910e1) (w 0x2efc2ed88771776 0x2f043b7878b0f72 0x26042fa85f10b1a 0x21dc1d883dd0832)) (q (w 0x1e1a5dfc5691102 0x1e842ff87a3049e 0x1eac32a89350ef6 0x165431987610c7a) (w 0x21fc42188750b1a 0x220c2e585db0c32 0xde42c545ff88ee 0x1da43d9866f0eaa))) (q (q (w 0x172c3d885b7174a 0xde623b85691106 0x13ec28085ff178e 0xec42198bbf10f2) (w 0x220c2e5888110ee 0x1e8620e8aec8f0f 0x106423384870f19 0x17fc1bc47b19106)) (q (w 0x2a0c3d888790772 0x21ec43e84331106 0x220443b87a11696 0xec43d0887d0f0e) (w 0x26122ffc88110ee 0x250c32a4787849e 0x1ec64ac866e8f43 0x42407e8ba710e5)))) (q (q (q (w 0x256658883a0926b 0x1d743a64b11894e 0x2d2e5ea89408e9b 0x21ca5d3c12d0a91) (w 0x84407b833d177a 0x2efe14e85f50a92 0x220a5e0c0d905f5 0x2e2c3f54bd587be)) (q (w 0x13c424280df0f92 0x1d5439f85850b0e 0x1da43b787b30f16 0x220c2e58ba50b6e) (w 0x220c1dc83788ed3 0x1dbe0bb8b6686f3 0x11b418e81831289 0x2e2c1d984690fd6))) (q (q (w 0x21ec3b788290ed2 0x26c23b4c8830f1a 0x2f416487eb092a 0x202c05282e51752) (w 0x152c2a884e30cd6 0x2d2c1bc88790ed2 0x18cc31b858d1506 0x220c1ee85db108a)) (q (w 0x10aa24ac87b0bfe 0x1dbe2f985f100a2 0x12562ff86470929 0xcc24d8c0f702cd) (w 0x21cc49a86058c0a 0x1da45c58ba91052 0x1e341bc8b4b10f2 0xa743358525068e)))))) (q (q (q (q (q (w 0x136431986370b1a 0x21ec24a850109b6 0xde644185ff07ba 0xde224acb191105) (w 0x24cc1c2476989f6 0xd1c18e81830cb6 0x136449f866b0fd6 0x172c5a587690a02)) (q (w 0x22041bc86470c6e 0x17fc1d583dd10ee 0x5fc51f43799106 0x50c1dc84771016) (w 0x25e4335840110f2 0x156427185410a86 0x21ec541888307ba 0x50e2ff837910fa))) (q (q (w 0x2742e8846f1621 0x13c427685b708be 0x1e2c39e876d0e5e 0xee43db87b90f46) (w 0x21d45df84010cde 0x21f4260861910fe 0x17fc32381428e5f 0x244c523876c8287)) (q (w 0x1cba24ac4950e7b 0x25e42c688791792 0x136431986370a86 0x21ec0a1850109b6) (w 0x21f42ff888307ba 0x2f1c24a414386f2 0x13ec26c85410802 0xde443e814310f2)))) (q (q (q (w 0x1256319858d0bfe 0xcf44f7836d177d 0x108c2fa89810a92 0xf7443b8845092a) (w 0x18dc0a1837910fa 0xde426d84fa86f3 0x2bba0a1c5ff0286 0x15a443e84231302)) (q (w 0x27ac43b884515e6 0x14ca0a1c143169e 0x117a1bcc66f16d2 0xee448944958772) (w 0xcdc12a82388bff 0x1da62e486548e5f 0x1db643b8be31506 0x50a3c5c3d109ed))) (q (q (w 0x5445cb478d9766 0x25ec05480a50b0a 0x1e7c3b683d7002e 0x244c39487b30eaa) (w 0x2204422897d0766 0x18f443c847710ee 0x211431d872f0c66 0x1064225887d169e)) (q (w 0x1e341d8841d088e 0x14420088771102 0x50c51b85970be2 0xe742cd414387ba) (w 0x1ca60528a6c8b37 0x1662397c39716c5 0x68c1664599834a 0x7a60cf81e8859b))))) (q (q (q (q (w 0x192a25dc39b0975 0x6942ce464b8b5e 0xf661cb83d88b3b 0x12fa165c1a30595) (w 0x68411c44bf8736 0x8ee0d0823a8473 0x8f211fc1a1047d 0xe64215423d8342)) (q (w 0x12f61cd84bc8857 0xf6a0f6c19f03d9 0x68c16443db872e 0x9060d082408593) (w 0x181a217c399085d 0xe6421646078b5a 0x10c61cc8430885b 0x17623b6c399130d))) (q (q (w 0xe6c58245d98b56 0x1e8e2d78af08f1b 0x2dba3d9c1a11579 0x66411147b78b5e) (w 0x19162d386448447 0x10521e1c38f0785 0xe4420944158722 0x10461c884108827)) (q (w 0xaca112c1990449 0x66c15842b38336 0xabe0cd82ae8563 0x129a0e7c197039d) (w 0xe4c25144a78726 0x12961c984a48947 0x74a110c1990441 0x65c0e841d3832e)))) (q (q (q (w 0xf061c783c083a3 0x164a1dfc38f077d 0x6742c84593833a 0x16560ce85948b23) (w 0x26fa3dcc5751251 0xdcc5d7484586ca 0x1b660cd86d89253 0x2e1a49aca31164d)) (q (w 0x44528497b8722 0x27be0cc8aae930f 0x28fa201c3910805 0xe4c5ba4a3f8ada) (w 0x256e2b7895a948f 0xa528c5691709 0x1a0c001467f8cfe 0x19d633a80028d07))) (q (q (w 0xa33cc6790005 0x1ad40d440038cf6 0x1ad635b81a88cf7 0x6a235bc6b90351) (w 0x1af40d446b98d76 0xb7e37082de8353 0x19ba1d0c70f0741 0x1ebc16f466f8f7a)) (q (w 0x1aa63ae86a885bf 0x1d82355c70b0d55 0x1eac38b46bb8f56 0x1a4e3d586928d7b) (w 0x1b02350c7ab0d41 0x1eb436446c18f56 0x1b863d687208d93 0x1ad233ac7ad0ce9))))))))) (q (q (q (q (q (q (q (q (w 0x1eb41d046b58f5a 0x19e63ce86788743 0x1c4235bc79d0d6d 0x1e0c001470b8f3a) (w 0x1ae63c186b88007 0x1c6a34cc7530d31 0x1d4c392470f8ea6 0x1c5e3a987348e23)) (q (w 0x1c4a33fc7530cfd 0x1bfc34d47138ea6 0x1b7e37f86de8d37 0x5a341c6ff0d05) (w 0x6bc00b419f833e 0x6960d28016835f 0x5a0cac195002d 0x68c00b41a18342))) (q (q (w 0x6b60d680168347 0x5a37fc851002d 0x209c00b471b90c6 0x1c9643380168e43) (w 0x5a39ac86f002d 0x21ac00b47539012 0x5e3e380168ebb 0x6f2004c0090379)) (q (w 0x4c0de400f801e 0x6f642981bc8027 0x16422c9c3950b25 0xe542ca4591872a) (w 0x164e2d085928b2b 0x16522c8c5a10b21 0xe742cc45958b42 0x16762d4859c8ec3)))) (q (q (q (w 0x6923c1c4d50f6d 0x213c0ca41a5873a 0x1bfe1c686fe832b 0x6f238dc8c10e35) (w 0x20c439041bd9186 0x1c9646387248e43 0x1d4a39ac8cf0e69 0x232c3ae47539026)) (q (w 0x5e3e880168ebb 0x261a3cec5791251 0x15e45d147ab800a 0x1ebe51289888f5b) (w 0x27e429b815d09e5 0x1ede3da89e50e8e 0x68a24ac4090929 0xe123dec00f0012))) (q (q (w 0x1c5a147c7869a 0xd0412a823c8fa3 0x340558809868a 0x21464a88700904f) (w 0xc2236ec67f0db9 0x28042774853837e 0x105c23348638cb2 0x21ae07b816290cf)) (q (w 0x18ea437c4d316ad 0x58a494c63509aa 0x21441c449878222 0x280605684ba9313) (w 0x1762536c1e70611 0x7dc3424aaf841a 0x2bbe5208878957b 0x24ce1c489330cb5))))) (q (q (q (q (w 0x3c009800914bd 0x2c16003813695e3 0x23a588c29d1689 0x124c2a14b2784f6) (w 0xf5c27f4b4581ee 0x25c4346815e96af 0x2da61d9845e96c7 0x218a5b7c7090709)) (q (w 0x21441c24863819a 0x14ac5b484f696eb 0x25f44414b698926 0x218e18b8862970b) (w 0x2e1249ec93d09d9 0x2e1644083b30772 0x119a5c3c4a909f5 0x2a1c52f4b978a7e))) (q (q (w 0x49c0918a5e9747 0x1a0c38e83c0974b 0x2ebe24984fa9753 0x1a2e1c4868b0c2d) (w 0x2bc23e8c0ad0fa1 0x5fc5104af19102 0x25664ac84a49767 0xee444185971709)) (q (w 0x2e160a1849309da 0xf0a5b5c40916d5 0x2f1e4898bbf803e 0xec25efc4770f61) (w 0x18a25f0c5630aca 0x16cc3084be58b1a 0x1e142f18bc71226 0x25c44a887750e62)))) (q (q (q (w 0xf7444284090f6a 0x16ce28385150bf2 0xe8422f8719177d 0xe125e3c5150afa) (w 0x2f5c2c44be98306 0x2f4a5f6c47717d7 0xb4c1c24bd39292 0x6a432083190c4e)) (q (w 0x1c4c4db828b051a 0x2a0c28a857f16d2 0x153c2a68bd30a02 0x1cc44a8847717da) (w 0x19bc384897113ae 0x21d442189e50f26 0x24344db4b6990fe 0x146440587eb031a))) (q (q (w 0x5a42c4858b0aa2 0xecc24984f697a7 0x275c5e98b6897db 0x2da623b895112e2) (w 0x2faa5f7c1f10351 0x2fce23b8bf192ae 0x164c25287170ec9 0x2fd61908306894b)) (q (w 0x13f25dfcbbf08bd 0x2f5c5b34bf787ae 0x102449d888497f3 0x172c4418bc70796) (w 0x1cc453f86110b92 0x141c2d98971176e 0x14541d087190afa 0x15342a7887510fe)))))) (q (q (q (q (q (w 0x165c2f845b38bf2 0x1004204888517f7 0x21d443f8883178e 0x2ff6283854d0a9e) (w 0xfc34181031399 0xeec5d7853701ee 0x93c48484091226 0x2ff42e586110c2e)) (q (w 0x1cc44eb8a7f17a6 0x25c45db89510e8e 0x15f428088430f6a 0x1454385877d0e2a) (w 0x15342a7887510fe 0x2da454188870b66 0xf2c27e45b397e6 0x196c16d864496d3))) (q (q (w 0x275c5eb858a97a7 0x16cc5f9c47712e2 0x191c25586328b67 0x2f4e5e9865497fb) (w 0x18d25ffc3cb0b89 0x300e15c8c018c92 0xc34602c1dd0611 0xd841af838515e2)) (q (w 0x18ac27f4c07868e 0x10f421b845e9813 0x10c00d86829817 0xc6c0d44c0d88be) (w 0x13c424f8c0c981f 0x1d4438583b509da 0x2f4a3a8c5570e9e 0x1aec2e087950b92)))) (q (q (q (w 0x30462c688830b26 0x2e560ad8b951051 0x2742538c0d0e6d 0x10b239bc4ed09e2) (w 0xed439b4c138892 0x5a45ca43b588e6 0x151260ac4ef172b 0x306608e8c178852)) (q (w 0x1d4422183810c29 0x210c43a887f02fe 0x5fc3a84c1b88ee 0x1d46421887510fe) (w 0x150c214811914bd 0x21c42e281e70a82 0x13bc249861f05f6 0x302c40583b3172a))) (q (q (w 0x17243a8854b0aaa 0x21f460d896d0cb6 0x24c44fc866f0dda 0x2edc53f873113ca) (w 0x11dc4b889d70b16 0xc3407987ea983b 0xfe4277865b01be 0x170424985c907fa)) (q (w 0x165c1d98b8516e2 0x21d460e88870e6e 0x279449889f91086 0x275c2c581690e62) (w 0x21ec541847712e2 0x186c27740df8b66 0x10dc40585e3172a 0x25b43a885550886))))) (q (q (q (q (w 0x27944fc887d1836 0x29fc39887b50eea 0x25c44eb858b176e 0x1d3c2ab475188ee) (w 0x30442f145578e16 0x5fc2ab8443086e 0x1cdc1d9887510fe 0x37c4428751076a)) (q (w 0x27e442188751106 0x1ed43ba89e51262 0x25c44eb858b0e62 0x16cc43d8a8308ee) (w 0x13b430d873681bf 0x16c41dc894d140a 0x16cc421887501be 0x27e423b8a8310f6))) (q (q (w 0x25c439889e51262 0x131460a880a81bf 0x275c2c580df0aa6 0x11dc4f2897113f2) (w 0x16cc43e887b1506 0x188c05084a281bf 0x24fc27d40a18c4a 0x117c0218414876b)) (q (w 0x1d3e225808a8e6f 0x105439b80010785 0x1c2c5e387190e46 0x15f428785150742) (w 0x302c1d98b54882b 0x21dc2ed84150866 0x139443a887f1102 0x2ef220ac5190fd6)))) (q (q (q (w 0x303415686290bc2 0x4b4414887316c6 0xecc1eb8a5f174a 0x124c25a80f709fa) (w 0x2f1c20085410a8a 0x210c43a887f0e2a 0x145428084e50a96 0x1e4c2be857f0a1e)) (q (w 0x220c4b8873113ca 0x6a415282208ea3 0x10412286270d92 0x19342eb87190e1e) (w 0x18545df85e70926 0x110c21b8b6d0c22 0x105444287510866 0x1164421887f10ee))) (q (q (w 0x1e4c2be851509ca 0x1cc43da877513ca 0x2fcc5db8a7f12e2 0x16cc43e854b01be) (w 0x185c2218786854b 0x176c20ac5cb0c22 0x13f2364c87510fe 0x10dc2f1470f8766)) (q (w 0x17f45f747518886 0x19342dc86110c2e 0x284c39980a10c82 0x22142c787510e26) (w 0x1dd453f82a50d92 0x1ed45db8b1f0f26 0x210c43a887f13ca 0x14542d980df09ca))))))) (q (q (q (q (q (q (w 0x221c5f9857d0a1e 0x37c5f9850116a6 0x13da06fc5b310fa 0x37c5f842a58796) (w 0x4b460b40df88ee 0x16ce173864a89ef 0x171a364c72901e1 0x2aba5b8c1e7079e)) (q (w 0x171c2e18309079e 0xfbc2e14aaf83ce 0x199c1a04b858b8e 0x2f1e08f8340972b) (w 0x1dba5d9c34d1765 0x2fbe2cb8bfb088e 0xd141a182e30595 0x30361e684fc97e7))) (q (q (w 0x304632482bd0c69 0x8dc60ac11b0685 0x306e05a80ae982f 0x30762a280ab0979) (w 0x12ea60fc0a9060d 0x13b2610c42b001a 0x2b44134c238772 0x30961618a1c904f)) (q (w 0xc12613c4010a89 0xd6c5784c298586 0x157c2ad83b09857 0x1adc3658222985b) (w 0x30be4ab85888447 0x1c7c5094c3188ee 0xab431347378e6e 0x30d60c481629867)))) (q (q (q (w 0x170c2e0802b03d1 0xc2417082cc986f 0x30ee0f38c398616 0x242a3b6c4d10ed9) (w 0x1502485c4d9089a 0x4642a14c1d983a 0x1b1e20e86c6987b 0xb2a61fc05d0119)) (q (w 0x310619f83430152 0x310e4f287930c45 0xc2a622c5c90b81 0x5a40b24c478582) (w 0x312e01a80f29893 0x2bc24f0c9e10a65 0x14d2626c35f06c2 0x308a4efc58713be))) (q (q (w 0xcfa3ddc7bb0936 0x18ea611c2c3045a 0x1d6c2c44c4f8972 0x314e22683b098a3) (w 0x22262ac2c30681 0x47c0b14c5780b2 0x30ae1748c2a98b3 0x28063198a010c69)) (q (w 0x273262dc42308cd 0x13bc299815701ee 0x55e0b487410e9a 0x25e24e6c3d10b81) (w 0x55c5b34c5d89a2 0x105c60e415792e2 0x55e24d8156983b 0x8e262fc4190761))))) (q (q (q (q (w 0x29dc52f4c6184b2 0x10042354c638762 0x284c38f841298cb 0x63402c814898cf) (w 0x30761d58c1c98d3 0x31ae43d870f0b6d 0x3c2636c4231641 0x1852637ca450052)) (q (w 0x30b42a24c718eb6 0x2bbe06f8aee98e7 0x13bc27680230781 0xf0626c8c5c8047) (w 0x24f64bc84931279 0x13f262ec7830cd5 0x11b43d88c758a02 0x37c43c83d115de))) (q (q (w 0x2a3c63187ea95df 0x161c2808519123e 0x21dc39c8b8917ae 0x166c06f88791102) (w 0x2faa5ebc97113ae 0x25c44eb8bd708da 0x2a3c52f4aef95de 0x2e5c2a24bd78e72)) (q (w 0x21f25f5c42312f2 0x21e4443815718b6 0x24f20abc87b01be 0x11b43d8493d8846) (w 0x55e5778a8302ae 0x15023d8c0b7015d 0xfd44be4aef88c2 0x22041e889cd1482)))) (q (q (q (w 0x31de4a1858698c7 0x21e46318a8317f1 0x55c43b859d01be 0x9438c83be98c7) (w 0x11f431f85b90742 0x28145ea85cb0902 0x220c06f887510fe 0x13fa63cc9e5163e)) (q (w 0x9142f24c7b8926 0x7cc0d485fd0c26 0x190432d85b90e26 0x172c240847d0c7e) (w 0x210c43a887f17aa 0x25443cf87850b1e 0x1ed43ba89e5163e 0x31e42c24c7d9106))) (q (q (w 0x1c6263cc9510eaa 0x172c6354c7f8742 0x14044f28b1f1106 0x1612635c4e518f2) (w 0x1d546358a8318fa 0x318c441858f12a2 0x55e4438157110a 0x1a12631c3a70acd)) (q (w 0x16e2635c28b051a 0x246a2e9c5d3038a 0x12c41d8491b8846 0xf541e38a5f0286) (w 0x29020a1c88110ee 0x111c5924c7988da 0xeac0a1897c9903 0x50e2cb8881074e)))))) (q (q (q (q (q (w 0x24aa641c4b709f5 0x2e0c2984c858832 0x2fc423684fb0926 0x140454189710e9a) (w 0x2d4c43e80df10f2 0x55c5fc85011506 0x1e2c31589cc82af 0x2fc6496875e8f17)) (q (w 0x2fe61d283ab0a41 0x2e8a643c0d90f71 0xb8c1644ba38152 0x322e16383449913) (w 0x18a2646c6db055d 0x1c4c3cc4c8f853a 0x324e3ad858a9923 0xf9c2db4c958c22))) (q (q (w 0x32661d98946992f 0x24f264dc3d508d5 0x11b42c5875513fe 0x21e40ab854b17d6) (w 0x87c2f4493d81be 0x327e0f38be6993b 0x171261ec4b91879 0x2432650c1e707aa)) (q (w 0x134425f4ca38912 0x329e1e884fc994b 0x25443aa8c790b15 0x31e643d80df10f2) (w 0x2f72654c0ab16fd 0xc3449f87eb062e 0x16ec32d84e3037e 0x2e45ea85cb0c7a)))) (q (q (q (w 0xecc1e283b1095a 0x2f5c23384690832 0x202c2a5888110ee 0x37c43c81570aa2) (w 0x279458f879f1106 0x25443aa858b08da 0x1d542c58c7d110a 0x221c63c887b12a2)) (q (w 0xf4463a40b990fa 0x15f428a841489c7 0x138c44189510f0a 0x153443a887f0bb6) (w 0x37c43c815710fa 0xf445b4897c97ab 0x28125ebc5011102 0x16e25eec8830b1e))) (q (q (w 0x1af41df80250b96 0x21fc5ee83e31426 0x55c2a6854f10ea 0x279458f858f01be) (w 0x22142ce8bd71106 0x21dc43d80b917aa 0x21f444380df10f2 0x17041fc897c8173)) (q (w 0x1e863d0858a97ab 0x2f5e50986bd0045 0x1d042c58c9909d9 0x21e44a889710eaa) (w 0x221c05c849b01be 0x12045eb4bdd90fa 0x25c43aa87410b16 0x37c43a887f12a2))))) (q (q (q (q (w 0x13945418bdc97af 0x31b443c40b98172 0x2b241d84bdd81be 0x220443b8b7f0952) (w 0x273452083f507a2 0x2e443b8bdd0b3a 0x24f2564c0df10f2 0x2b2443d80b91506)) (q (w 0x31b61a6833297bb 0x35c4398079043e 0x2e9452f88290256 0xecc1ea869b09e2) (w 0x120423487150aae 0x162c5a8846d087a 0x1ed43aa874113c6 0x150c07b895112e2))) (q (q (w 0x21fc24984971496 0x14a40ab854b10ea 0x21ec06f88790172 0x221c5ee88851592) (w 0x170431f87688d37 0x13b421e83b317ae 0x1d543cf87410b16 0x55c34d895112e2)) (q (w 0x1674564887b0b62 0x2a0c4438bdd10ee 0x17e45d6469b9592 0x108c23685f10b16) (w 0x31f44ae476997d6 0x21e42e58769110a 0x2e40ab854b01be 0x221c34d88830b36)))) (q (q (q (w 0x2b2622783b08ed3 0x2fac36389c30761 0x21e42a5888110ee 0xecc63a4bad81be) (w 0x22142c78a0517bb 0x221c5418b87175a 0x1a6c2cd88830172 0x2e60ab87690a02)) (q (w 0x1a7a34dc3190d09 0x3134335844f0892 0x25f427f86311232 0x1da61e88881074a) (w 0x17e41d88ca30c29 0x301c5bf866b0956 0x1d7c3ac870914fe 0x1da4520846d0b16))) (q (q (w 0x202c2a5888110ee 0x2e40ab887d0aa2 0x25f23b4c0df10f2 0xfd43c54a059812) (w 0x1da45028a4107e6 0x21e405c83d11102 0x183c1c4476981be 0x24c4380858b0cb6)) (q (w 0x25c44f2895113ae 0x31d43b48ac10f17 0x1da606f887907a2 0x50c1ee842717f5) (w 0x165c0d38a01074e 0x18242f141438bb6 0x1aec3cc859317a6 0x162c2408a130e26)))))))) (q (q (q (q (q (q (q (w 0x14ac4eb89310eea 0x2f5c4b889e50f6a 0x21ec5418143110a 0x21d443f85b10ed2) (w 0x2e430c80df10f2 0x55c43e854d0a9e 0x1e644b58bd28287 0x255c2c584810e26)) (q (w 0x1da616e865687bb 0xa343428319070a 0x24c438089b70516 0x145438a89e512a2) (w 0x172c2a6854f0afa 0x50c44185cb07ba 0x21fc43e854f0a9a 0x18640ab884310ea))) (q (q (w 0x25fc29341438172 0x24fc5bf859917fa 0x12cc2a08979082e 0x152c440887716a6) (w 0x21e40a180b902ae 0x2e5c2a043dd81be 0xec23ccc41713ce 0x220443b87991636)) (q (w 0x21e40a181570a96 0x2e8c31b479981be 0x1e642578a4b0a86 0x50c05c81570a96) (w 0x21fe4d280df10f2 0x21fc32389a50f31 0x1e661ee8a830172 0x297c43fc3c908d1)))) (q (q (q (w 0x1d6c30b4957884a 0x25ae2428b510eb7 0x24724bfc7c9121a 0x2e341d8848912ae) (w 0x220443b84af0972 0x297c244887e92af 0x105c32380a90762 0x292c2a186330c76)) (q (w 0x172c4bf89570a82 0x220443b893d0b32 0x50c05c81570a96 0x1e6444180df10f2) (w 0xf7454183dd10f6 0x37e24d84ee8173 0x5dc3f58b8b1051 0x2e43c480b90306))) (q (q (w 0x50e24d84ec8173 0xd020abc5cb0c2d 0xf1448343dd9376 0x1b7e36f87148f13) (w 0x1e662428c7116a1 0x16e243fc5cb126d 0x176249bc1bf0b1a 0x196a49ec3f90412)) (q (w 0x185a18fc5d7063e 0x14ca4abc4810baa 0x142443d49a581fe 0x2b0626b80c0940b) (w 0x166258dc59712f9 0x2e1e119827703ca 0x20aa5c6c4231935 0x5a40b58b9782ca))))) (q (q (q (q (w 0x55e0ab88989747 0x162c2808a0f17ee 0x29fc4478ac508f2 0x2eb638389d70e0a) (w 0x2244507856b16a1 0x22641ea8a7d17ee 0x13f253ec7cb0b96 0x29f430b4bd787a6)) (q (w 0x275c3828a7f090a 0x62c3e58bad0e0e 0x18cc44e4a7d870e 0x18f4249858d0c36) (w 0x172c4a684ed0b6e 0x2264448856b141e 0x11a41d983d507a6 0x24c4380892313fe))) (q (q (w 0x25044a8461b8e06 0x172c44c83d51372 0x25425d6c6170b92 0x22642e5865b06ee) (w 0xa1c438827703ca 0x29fc4988bad04f6 0x162c3aa87590eae 0x9dc43843779746)) (q (w 0x64a5d6c27b050e 0x2e744494beb810e 0x494093880d0c5a 0x7f40074b9d8222) (w 0x9e413a8afd05c6 0x18b41188343068a 0x11dc4ae4c079282 0x1094603888f1813)))) (q (q (q (w 0x2e7444b854b0a8a 0x225c6038b66989b 0x31364248c4d173a 0x31c62a8835d1019) (w 0x301e4248897180d 0x2d4440681890f95 0x25445b387550aa2 0x31344498c0702c6)) (q (w 0x59a5cec849173a 0x15a44498c07824e 0x2e764248b9d189b 0x31e618e8bf10b15) (w 0x133416c80970165 0x14cc0fa824d01c2 0xe144ea813f027a 0x1d5438486ab0e8a))) (q (q (w 0x14ca04bc34d0ebe 0x11dc44740b3975e 0x1624236829901c3 0x224c2a88b9d012e) (w 0x49c40688890c5a 0x211c07b8111024a 0xb664248c4d112a 0x14cc24984fb141d)) (q (w 0x1afa355c5010e8a 0x7d41268441099a 0x275409ec13f027a 0x1aac38086a7070a) (w 0x2254423888b01fe 0x5dc5cb413f87ca 0x283c5ce41f582d2 0x6a2126c1f509ca)))))) (q (q (q (q (q (w 0x1106128831b05ae 0x2752266c2330689 0x1d7c384828f069a 0x222427d85010b16) (w 0x43c09080ab101a 0x2a02353c16502d2 0x162c44c87590b96 0x13ec27f850107ae)) (q (w 0x79453f81568d57 0x39c2c5802d0eb2 0x55e0b4850109ea 0x6cc1028ac101e1) (w 0x9e413b82530536 0x55c27e802b0052 0x55e0b281690d56 0xb640ab806510e1))) (q (q (w 0x5940b48193051e 0x31e20abc6a700f6 0x1fb4316828f0a32 0x5a40ab8113030e) (w 0x18b44a8415782ca 0x48400c824c8d4f 0x29442058439148e 0x203444985510a6a)) (q (w 0x175435381130252 0x1d643a28a7f0c2e 0x283c2c587990eaa 0x224407b8895108e) (w 0x9360ab816502d2 0x223a353c5970bed 0x1aae200840908d6 0x11a42358487085d)))) (q (q (q (w 0x1e6610882748d7f 0xe12540c8710666 0x1fb40b48709063a 0x22241a6862d0316) (w 0x1f2c0b28189101a 0x2e5e28c858a9583 0x186e23b861b111d 0x2e5c236831d070a)) (q (w 0x48c16c818b0fda 0x22241a6862d02d2 0x1f2c0b28189101a 0x2e760948ac10ebe) (w 0xf4c626c53f08d5 0x15ac4488c799662 0x48c16c8b9d158a 0x1d8a5cec16502d2))) (q (q (w 0x2cc41e984fd09a2 0xa1c56f887098fb 0x2eb235fc27b0d7e 0x1afe00286bf0056) (w 0x1d1444d86ab0a69 0x2e5c13a87550466 0xac143847710e2 0x1c09b86bf111e)) (q (w 0x1fb40b480f7000a 0x20342a8827b0316 0x224c2b48bad0312 0x1aae3e58165173a) (w 0x2b043af85190b0d 0x154435582d90242 0x5a45ce88930ad2 0x624406818b0fda))))) (q (q (q (q (w 0x2242355c7cb02ca 0x2ecc280850909f6 0x222431685690aa2 0x48c09080ab1126) (w 0x624406818b0fda 0x1afe35587cb02ca 0x5940c585190fd9 0x10e430a4ac18f96)) (q (w 0xc7c0d48713086a 0xd4432c84c712ae 0x222c18e838b069e 0x294429a8895108e) (w 0x1c243a28a7f1262 0x1d7c3aa87590eae 0x3dc2a88ac10b0e 0x624406818b0fda))) (q (q (w 0x5940b487cb0d56 0x2e5c236861a863f 0xd344ea870713ae 0xc7c44981291112) (w 0x624406818b0fda 0x1f2c35f82d90d56 0x224218fc16502d2 0xc7c562856b18fa)) (q (w 0x5940b486bf05b2 0xb6218fc897111a 0x224c448812318fa 0x223456285690ad6) (w 0x1a3c540438b912e 0x2ecc3af827b050a 0x162230dc34d0b0e 0xd3430d813f012e)))) (q (q (q (w 0x224c444862d0aa2 0x43c0918121101a 0xc7c07b8895108e 0x55c447413f8716) (w 0xc7c44b888d18fa 0xe2c18f8485141e 0x24e20abc13f05b2 0x61c31687ed063a)) (q (w 0x1d7c384831f0226 0x186e1c581570b0e 0x12141bb824d111d 0x186c406831f051e) (w 0x55c09f82d90716 0xa3c5f88b5082af 0x18b43f68519063a 0x15444068113030e))) (q (q (w 0x55e1c5831f02ae 0x64c1a6828f14f9 0x454444862d101a 0xb640ab88930252) (w 0x59418f807b027e 0x55e0b3813f9892 0x1a0a126c073111d 0x19ea16cc101020a)) (q (w 0x19fa1bbc27d0502 0x2eca1c5c103020e 0xa040d4461b8aa2 0x4a42a4427d84fa) (w 0xd0c17183448503 0x4c00788488d57 0xc6c34246bf912e 0x24e608f83428eb3))))))) (q (q (q (q (q (w 0x1afa4abc55114a1 0x134431946bf8012 0x18c4474a7d89b6 0x29f62cb8a7c9503) (w 0x9e25cbc4d10975 0x8d45cecaff03da 0x2ece0ab882a975b 0x1cba64cc04312f5)) (q (w 0x1ecc13c472f8c32 0x2ac2a047b384ee 0x7642e14ca38a8a 0x32b6222842e9957) (w 0x1cee29b873b09d9 0x32be09281211091 0x17dc2f984490855 0x148c1d385249963))) (q (q (w 0x14966488bd28a47 0xd0235fc8970d7d 0x45c0a64c91858e 0xda44b84cb386ba) (w 0xa1c2e58932996b 0x196c4af85ba9267 0x32de18e85cb12bf 0x28e0a780a302a5)) (q (w 0xcfa65cc1d904e5 0xec265dc3430152 0x119c56d4cbd878e 0x7243d98af2997f) (w 0x13fc1d98acd037e 0x14fc56d842514c6 0x2b7457b858f125e 0x2bca660c2a90652)))) (q (q (q (w 0x2cc45384cc384f2 0x2b9c18b8cc0998b 0x24bc56d8417127e 0x15bc4188a6f14c6) (w 0x24cc19d8cc29983 0x19b43b184db0cd6 0x14044188adb14de 0x1ddc4988ad89987)) (q (w 0xf4c66185f90bc6 0x2014538817b1646 0x3304416811f15ea 0x109420085010b1e) (w 0x2b7457b853f0a7a 0x105c49f8ae7062e 0x29bc531892f15b6 0x33120bdc56f1062))) (q (q (w 0x5ec420863b0152 0x109456e85b10b32 0x298c4978adb0a7e 0x20f20bdc56f1062) (w 0x14fc0bd853d96fe 0x15bc4978adb14c6 0x2b6c5908a6282f7 0x5f60be88048eef)) (q (w 0x260656d898114c5 0xecc2e589911241 0x1ec1328adb08d6 0x24d42334921890a) (w 0x113c24849918a82 0x29ac39c85f11386 0x12cc538859b1242 0x1ddc5328991096a))))) (q (q (q (q (w 0x2b6c5318a6f00f6 0x2bba490c981125e 0x12a456d84ff126a 0x298c4188a6f0762) (w 0x2b6c2438489125e 0x11924c8ccbf1303 0x28342a14a6587a6 0x2b6c4c0846895cf)) (q (w 0x26065318adb078a 0x2b62577c4ff14c5 0x16dc491879f0d0e 0x16645fe8a6b0b96) (w 0x12a427d85010b62 0x20f2535c92f14c6 0x5ec5748a6b07a2 0xf4c53880a909f6))) (q (q (w 0x12a42a18aef0766 0x29bc4c083b1141a 0x105c56e883114c6 0x2b6c4978991084a) (w 0x260627a876282f7 0x118a4c8c46b15b5 0xb9c1654a6b8802 0x1ade35b872295df)) (q (w 0x1c8e0bd89210f85 0x9e413d81bf14b9 0x2bcc14c846d16f2 0xec42a2804d0e46) (w 0xf4c1e28a71141a 0x2b6c53789910766 0x12a425a85b11062 0x11a2391c92f14c6)))) (q (q (q (w 0xec4490c3c51386 0x105c4188a6f0952 0x298c4978adb0e46 0x6fc1d98b368e47) (w 0xc54574830909fe 0x1e3c3848b17061a 0x172c0c2828f0c2e 0x5ec3e18a63090a)) (q (w 0x2b6c29e817b8e46 0x16745ea453d94c6 0xf444188a6f15ba 0x12cc56d817b107a) (w 0x20f43bb892f14c6 0xf4427e853d02f6 0x298c56d817b107a 0x14f626c854282f7))) (q (w 0xec20bdc56f02f5 0x2afc4ea453d8a7a 0x9ec108834d0e47 0x5a4336827704f2) (w 0x19b413d8aa68eef 0x78f82d2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(17,6937391252185562137352696987500616),(29,109412682498185),(75,3936217656107718517354725122351776361124962330),(80,916177787583101432530488442964),(81,8117414157133615882380),(89,104580053358430869244305434),(92,95663820357678),(111,103367400751576146292432918),(112,113261912137782),(153,981886983952629915),(154,117661569892447),(158,212523165492200682788326650029407069528578917757329434),(159,100066229706806),(161,103367400751576146292432966),(171,12215115830),(189,1294431),(190,711654505246343185),(202,80273610948643),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(211,134706483552362),(212,14905419600110310195234),(213,873791246241448070),(214,873793445264703622),(215,873797843311214726),(222,107214464712872),(231,10846928735012546469894),(232,10847144907794660253702),(233,10847144912192706764806),(244,819750800968704134),(245,1035923583082487942),(246,1035927981128999046),(250,12214255649),(272,10994520702001000833034),(273,2150183021712667094620374800023562),(274,10994736881380184383498),(284,837765199746654346),(285,1053944579064430763),(286,1053937981860438154),(287,1053944578930204810),(288,1053944579064422538),(294,927841582420713503),(318,14905419600110645796898),(320,986403780672577695),(331,11879694480),(332,114363102093451),(338,1040450275608510665),(343,11289668611578937106450),(344,11289920813158069854226),(345,11289920815357093109778),(356,837769598330101906),(357,1089971177462849682),(358,1089973376486105234),(364,123615100291544634567647238),(367,126034796609696959604080660),(399,819742553758154768),(437,837756396337815582),(438,102266259619903),(439,86441664356061815668711446),(443,14315123789751940145186),(444,3468402267056396288026),(453,122407096840658888262115334),(464,14499591248083033849922),(474,8412683686993852907673),(479,12027664488512367419398),(480,1058466323519676623),(481,12027736550504451858438),(492,963883583378350214),(493,1035941177416278150),(494,73449401725068866288173190),(495,522474187932762174),(513,2028466290842674116885172300431366),(520,12175256455500821782538),(521,12175328513094859710474),(522,7464189208565672839403260449718338),(533,981897982156300426),(534,1053955576194228362),(535,1053962173263995018),(536,1053962173398212746),(544,14905460158896376586274),(586,826976288808761382545797021775),(593,12470404365078758055954),(594,34458149440711615975153682),(595,12470512453668838203410),(605,981902380739747986),(606,1089988771796639890),(607,1089990970819895442),(614,1058448728716075162),(625,127008023109721),(635,1058466873409495179),(657,14564376728),(658,7626468292737746201264895734382658),(670,564566854609590102376618410138),(683,247616118703174372530829410332),(712,194620672491619),(713,194621209362531),(714,194621209395299),(716,128658297348290),(717,16242229475),(718,133056612294850),(729,134706416484531),(745,1612345298024587305),(748,15638003880),(767,1504258906229694538),(770,3468267142023601340442),(771,130307833036972),(781,28413114464716056772870173),(790,12483739711),(802,1675403390463148084),(805,134706416484532),(823,28991799358),(824,14351864145614343323654),(825,1035945575932575878),(826,14499438098204019736582),(827,14631485535),(828,14647012050793696149510),(829,14315123789751604543522),(830,2312442300355490579888528234397714),(831,14942159955973048975366),(832,990912328638914707),(833,15089733908562725388294),(834,15089887040847405711394),(835,12282380345),(836,3449143),(837,3837283089390395326496),(838,3514655),(839,3547451),(840,63777513390136),(841,3186959),(844,3318031),(845,15089887043596184780834),(846,3514641),(847,1040449725382910154),(848,3186967),(851,1094503917571096746),(852,3514653),(853,102816485294234),(854,232760535926408825896098283542),(856,102815075917963),(857,3547423),(858,14499591230488700059682),(859,12212194965348715659298),(860,14794739135668052885538),(861,3187043),(862,3187015),(863,819754099772031030),(864,3186983),(867,129207784661197),(868,65289816507437976481112200),(871,3383599),(872,2941231),(873,20334755902),(874,2744623),(875,3547439),(876,282280554095039643588122443794),(878,11326598117525976858630),(879,11326751267404990971970),(880,3219787),(881,3383607),(883,119861130018911),(886,3547447),(887,3383611),(888,3468267142023601274906),(892,13208332681418425950255),(895,80273610948675),(900,3547457),(901,14647165200672710262850),(902,2028448957264014187361744988487686),(903,14497275975),(904,3318091),(905,14942313105852063088706),(906,15052993570294320398402),(907,3318099),(909,80273610948709),(911,3187019),(912,711649014735487006),(913,18740564079054366466899994),(914,1035908187906162790),(916,116560246309013),(919,124807925784691),(920,3514703),(921,3187027),(922,1089951383434608754),(923,3724368744495445259213762556098501381221564482),(924,129206576603275),(925,232760233695066539720165605402),(926,197367639392326),(928,3514711),(930,3383643),(931,3416411),(934,3514715),(935,7674768884197953249416),(936,1630361895557636173),(937,702641815480746012),(940,15089887043596721684514),(941,194070782279728),(942,1053922586415644778),(944,15705358563),(945,8412692695292820635842),(948,1693410638590050357),(950,1026940026213769419),(951,71335294344911141176180930),(953,3383659),(954,3416427),(955,52896629652304268733161498),(956,3481963),(961,16443400371),(963,269902968788159846498022473777),(964,8966104026902922125513),(965,423386747645657120),(966,1103514963975757970),(967,53500907797413479005265946),(968,34760417784597621097512998),(969,3449203),(972,11812593707),(974,10551929453568162258970),(976,4280113051144815247392),(977,134706416525492),(979,1441185969377501216),(981,64685206127272410331078795),(982,396364600662482975),(983,7896044177063005339680),(984,7859258829188887683219),(985,1053944579131490442),(986,27918057534),(987,232760233658150529176294637599),(988,10551947470165694996502),(989,284757342343890301735884415038),(990,68915929865480813025755282),(995,11806195462790361382941),(1000,1035943925054292115),(1012,684627416971264024),(1028,8633918497494601515146),(1043,1053958323832209555),(1058,170427993702438),(1060,819735405792378934),(1062,837749804301860922),(1064,21542715454),(1065,12349530151),(1067,927821796849270862),(1069,963869287847886934),(1071,981864992377716826),(1073,35062317153074704929972249),(1075,120410483581133),(1077,10738720795),(1079,133605831188693),(1087,522474187530043440),(1155,1094495120471548102),(1156,1639370194860736556),(1157,1026942225639678146),(1158,11678122033),(1159,1094495670428688586),(1160,1504246261309063238),(1161,183623744045126),(1162,196819561537603),(1163,196819561537571),(1164,1040440377856114857),(1165,129207314800721),(1166,13893189833),(1167,118761685901513),(1168,14430101705),(1169,3383655),(1170,126454038577241),(1171,423372453860212768),(1172,133605831123122),(1173,113813212446865),(1174,1950092727270375456),(1176,3449209),(1177,3800425630039995179040),(1178,1026942225505468625),(1179,1612413472376422503),(1180,986391685037899933),(1181,1094503917638443206),(1182,15638143153),(1183,8412692696941886718105),(1184,12215238719),(1185,3088737),(1186,3800452661533363929113),(1187,13893156945),(1188,193519952723999),(1189,27716730939),(1190,206715971493976),(1191,13208693013371295645766),(1192,27716730942),(1193,3088695),(1194,968390482211700888),(1195,3357703783264471457818),(1196,2312442308819152052944432278290450),(1197,26599319789814406535397398),(1198,423386748853665824),(1199,3837386686476415598630),(1200,129206576603341),(1201,126453501706321),(1202,86871082934302),(1203,6936818046562217615533),(1204,2028448957264014187371642338213922),(1205,3837346154078292672529),(1206,522469239727571000),(1207,12483674175),(1208,28723363902),(1209,3481959),(1210,1914086473058533414),(1211,1058470720894976171),(1212,1058466873409683663),(1213,262466865186225991416331452422),(1214,1040456873416392902),(1215,52593586283955641649578016),(1216,68916778573352335182520514),(1217,8412670175645416308881),(1218,269902968788159846498022473772),(1219,87971601817739),(1220,423372453591777312),(1221,133603012305043),(1222,15704342561),(1223,113813212455110),(1225,463922444034883632),(1226,269902968788123804504984715298),(1227,8966158066798841749651),(1228,129205167055014),(1229,1058448729051619463),(1230,91277699689437103546294314),(1231,1657373596508954672),(1232,133603213639863),(1233,101167352111239),(1234,104575551798932480008347677),(1235,1094478076094898346),(1236,10671570977),(1237,28413114347620815381717014),(1238,1094478076094701715),(1239,13960339527),(1240,1302555),(1241,792347517355601882278124781600),(1242,8670739917045080899614),(1243,15200540499086269612064),(1244,1044962120431952007),(1245,8965991420966902775942),(1246,8043712770668483002454),(1247,1396149973036711974),(1248,202317387653161),(1249,14430118089),(1250,3984965150913935835206),(1251,2629947),(1252,1044962122311065775),(1253,102816283861146),(1254,1044962122311327951),(1255,963850593868234838),(1256,7933005263191407755400),(1257,6752269527285920596104),(1258,1441184870067208224),(1259,3514721),(1260,2892097),(1261,3481935),(1262,707150362641645626),(1263,28413151371729297731747866),(1264,11621872155385632800794),(1265,3416379),(1266,28186492990),(1267,120410416455834),(1268,3481903),(1269,117659421892654),(1270,878304192523108507),(1271,2170465435547780508135207559380998),(1272,14765744323),(1273,15369715807),(1274,199018786103370),(1275,10588710352276196474902),(1276,3449175),(1277,2810143),(1278,1906764406486890646808698917437462),(1279,3383639),(1280,9003105606939157643476),(1281,2547999),(1282,963865983741968409),(1283,2810191),(1284,117659958689849),(1285,127005875388591),(1286,1026942225773822146),(1287,117659958714422),(1288,2892119),(1289,14315123807345938333762),(1290,100066161844254),(1291,102815075917971),(1292,133606032556210),(1293,16309330098),(1294,103366643826827),(1295,981864992377716831),(1296,28413151358204204259082272),(1297,14698373279),(1298,117660227199034),(1299,120411020517523),(1300,873798942822842502),(1301,842260551895662682),(1302,1058448728581857446),(1303,12550660235),(1304,1761475),(1305,6899902026121131114559),(1306,1062978718233223343),(1307,1094504467595583658),(1308,120407261962387),(1309,127005875372207),(1310,3383631),(1311,3246987288378746650656),(1312,127008023118031),(1313,118211460325577),(1314,1035945575462789254),(1315,2028466291749516060052333485178886),(1316,927837191353917486),(1317,990912328639307915),(1318,1044962120432017583),(1319,127005875364010),(1320,3394610785512663023642),(1321,8486484121853924925523),(1322,1035930179346415677),(1323,1089973374874959933),(1324,11678236735),(1325,196819494158374),(1327,783706608773414958),(1328,968374534997622918),(1330,968388282987135111),(1331,8633787858466026315806),(1332,8929278060856559296542),(1333,114363102445643),(1334,127005942538375),(1337,16309330130),(1338,102816149790859),(1339,118211795427475),(1340,15369707734),(1341,102816686727315),(1342,1094503917571219669),(1343,3481969),(1344,927841582420582417),(1345,117659421843502),(1346,14295900304),(1347,127007553347719),(1348,11806195461140489961489),(1349,11745411121),(1350,6494024117452704669832),(1351,118211460325511),(1352,87421711761561),(1353,12416630957),(1354,968387730479317127),(1355,14497276099),(1356,8486484158686758821927),(1357,3039543),(1358,65289669010057027776749704),(1359,226506375364664),(1360,173179994308664),(1361,102816753819802),(1362,102816149790893),(1364,28714165183877209697525786),(1365,16616688732438838669006218255830958086),(1366,2028404384168011861222355525255174),(1367,127008761110663),(1368,1693416687716180024),(1369,3416435),(1370,977380085656101010),(1371,977373487780929670),(1372,19109741770262304066006187318280765466),(1373,31435318216191298337292310),(1374,123616539322239865447612450),(1376,819742549328969744),(1377,133054732320863),(1378,113261912252470),(1379,14631419999),(1380,8744783628215627874498),(1381,94904920018759747295854618),(1382,255045270280565551812747608102),(1383,129207784136843),(1384,129207314800838),(1385,14362984543),(1386,129206979223647),(1387,1441185969310400544),(1388,206715098955832),(1391,129205167063215),(1392,1661862351118663712),(1393,202317119225873),(1394,284754923200821343185275166746),(1395,8412701701392093954202),(1397,13651108582383788974135),(1398,8412701701392228221122),(1399,1103514961828012178),(1400,810743601982406702),(1402,990912328639144083),(1404,2332742054721694239882280083734554),(1405,103915594293418),(1406,12685009069),(1407,11745444009),(1408,94904919870141509616984090),(1409,927821796849270879),(1410,8043618171440365387911),(1411,15975159623998677336106),(1412,716157562768842810),(1413,126458467762271),(1414,14698438810),(1415,126457662455903),(1416,134156726853683),(1417,206724628414520),(1418,1058466323049865370),(1420,196819494387782),(1421,8966176092744169619654),(1422,1094495120404332698),(1423,3449191),(1424,127008023109834),(1425,118211594215559),(1426,8412710712439907877058),(1427,936836693155217457),(1428,96768768565387),(1429,118761685573767),(1430,14698143891),(1431,99517681959056),(1432,118211594543239),(1433,101716906582168),(1434,1657420881280696400),(1436,206724628545592),(1437,1914089222441615402),(1438,1695939),(1439,1035929630799093894),(1440,8486326530506415726726),(1441,1035928531555958918),(1442,120960976576539),(1443,133603213631654),(1444,1094477526070542490),(1445,133602676686911),(1446,128656685744223),(1447,113261375381550),(1448,1585318751786762257),(1449,133605361385687),(1450,8412683683694915371161),(1451,127008023134343),(1452,1094498968963555482),(1453,1058466322915647686),(1454,14430126281),(1455,120410617782426),(1456,1094498968359362743),(1457,3468267126628559306774),(1458,101167352160403),(1459,423388948413792288),(1460,127008090284233),(1461,32342234076958386819817534),(1462,70730278001252019864174786),(1463,1950092727538876448),(1464,1040455772226904199),(1465,109413823348873),(1466,423372453860278304),(1467,856686849419560108616812060701),(1469,10671595665),(1470,564565645462391544464620978314),(1471,127008023134415),(1472,1094490172064940138),(1473,13960339531),(1474,127008761258150),(1475,68613698442100704057581703),(1476,129207784562893),(1477,10671562897),(1478,1058472920723611783),(1479,1099011914909311159),(1480,102815075917981),(1481,102815008792721),(1482,121508585685146),(1483,981904030141407378),(1484,10588710352276196573206),(1485,202317388120143),(1486,1035927981598785670),(1487,12986931214640310984736),(1488,783705505436131374),(1489,100059182276637),(1490,8080457618041523453998),(1491,986403780672577675),(1492,2068998919981883390543564107759622),(1493,100616656593031),(1494,8671005642625087791238),(1495,14497275987),(1496,133605831123154),(1497,12214255646),(1498,100617193595046),(1499,28454928446),(1500,94904034426425421198606367),(1501,73450914385104509913620614),(1502,3468267141473241481242),(1503,6775131975356348764950071230414920),(1504,93694961032856553415655455),(1505,3468267139824309649430),(1506,423388948413792281),(1507,986391685037965469),(1508,120408201453631),(1509,15975159621249294188566),(1510,109413756493959),(1511,202317387915312),(1512,8744815162209313816770),(1513,13873626945170107465812),(1514,1040456873416532166),(1515,118761685901447),(1516,1044962122311065769),(1517,104575551798932479471476767),(1518,14429134919),(1519,423388948413931582),(1520,1026942224498704541),(1521,70126220951341723301773506),(1522,1666456664415027250),(1523,1040455772629418119),(1524,1441185969646010393),(1525,941349639705297048),(1526,118761684885575),(1527,601710194387062244390360170690),(1528,1589804757080735776),(1529,8929066404872709161106),(1530,100617462104217),(1531,127008090284167),(1532,14564376781),(1533,1094504467595583690),(1534,133605831139541),(1535,1044962121573015718),(1536,133605830860978),(1537,133605830877365),(1538,127005942538409),(1539,14698143883),(1540,423386748786556960),(1541,12322848430735546228806),(1542,118761685852295),(1543,14905419602859626168354),(1544,133605830910133),(1545,1067481768373346442),(1546,846779545692643467),(1547,1058449279075721355),(1548,1058466873409249419),(1549,7748434238013682426003),(1550,8929215044004330725581),(1551,101167351947411),(1552,65894353330339971014951115),(1553,8966176069101918019757),(1554,1094478076094898315),(1555,120960977158219),(1556,1094477526137757862),(1557,6973711534709032681518),(1558,8412710713539151020189),(1559,423388947876921376),(1560,423388947809812512),(1561,13651113095329265180691),(1562,87421711761553),(1563,8560329705972183711912),(1564,1089973376687325330),(1565,8929264565456209068167),(1566,1094495670428213395),(1567,515044718053547159299254468744),(1568,8929070911221921120426),(1569,4280162592940142247998),(1570,127008761233513),(1571,102816619479187),(1572,1302561),(1573,7969822195093433688209),(1574,986404330764026011),(1575,1094498968963268755),(1576,1661879945720889376),(1577,8412710709691464351938),(1578,1094478076094898330),(1579,6494033124652764766344),(1580,986391133470056605),(1581,129207314809039),(1582,1062970472500002995),(1583,71032804572534009650282690),(1584,1067455377946534026),(1585,995415378108162204),(1586,13893156939),(1587,2150183031385254387290908018622474),(1588,56825896802486888877424785),(1589,1842027226665984034),(1590,11584834533904907214874),(1591,569517707961641409315949715604),(1592,6973711533054328791094),(1593,68916852301775236653883546),(1594,14430027865),(1595,1697908742739918880),(1596,986406529786929287),(1597,14430027859),(1598,1026938926433583239),(1599,12064621030353373036610),(1600,8412710712439840768194),(1601,133605160050835),(1602,129206509478033),(1603,86441553801713007995387935),(1604,851282596369686674),(1605,1094477525197996179),(1606,14757656497436332810258),(1607,1666430276136091730),(1608,1094478076094660755),(1609,1661879945452453920),(1610,3984965145965462421536),(1611,13208332681419164295238),(1612,32039412254177977467813894),(1613,127007486197895),(1614,13355924648406880313355),(1615,1040455772629557383),(1616,1044962121035997319),(1617,120960977551507),(1618,1089990971155439762),(1619,127008090284239),(1620,1040449725315375251),(1621,1044962122311000233),(1622,1053962173599539338),(1623,6899902026121131114550),(1624,8670987648019868237962),(1625,8117409653533988520083),(1626,28723363871),(1627,463919144828715033),(1628,1040428282691272873),(1629,103366643761299),(1630,69823878752919380542677186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b2c3798689137d 0xaa43c782750422 0x24be2548ae68de7 0x314a4c8cca509f9) (w 0xfac2a4854509a6 0x8fa4dfc46b08ce 0x1ecc5ce81ed0362 0x18cc17382c894bb)) (q (w 0x13452e4a638c76 0x32b42344a5d973a 0x1db427e4a6f88d6 0x2cc423584690edb) (w 0x5940bd4a7187a6 0x13ec1f683da954f 0x12cc31d4abf89fe 0x18cc173863a95b7))) (q (q (w 0x91c55642e78966 0xb9c164863a95bb 0x1bcc56142e78966 0x1ddc0df8b230966) (w 0x228c07b8aa70cda 0x59c08a88150252 0x5ec563856b11a2 0x8c45f946f38ada)) (q (w 0x49c0918b0295d3 0x14f2579cac702f6 0x9ec13a453d96be 0x59a581c38915ef) (w 0x1bce0bd86f315e6 0x228c40a81e10eed 0x3dc094811515e6 0x2a9c563856d02f6)))) (q (q (q (w 0x5ec0b386f3158a 0x2c5e0f087b28de7 0x9e259bc1e30611 0x5ea5bcc1a1033e) (w 0x2be44744c5382ce 0x8fc0db82c90c76 0x2be647388910422 0xa74154863b11d1)) (q (w 0x166457c82750f1e 0x239420084230a7e 0xac0f2889108d6 0x289440b877703c2) (w 0x59408a80f70ad6 0x49c59e812316f2 0x5ec3798c530252 0x49c0918b7918f2))) (q (q (w 0x5ec3798b3d18a6 0x3a465b87f895f3 0x2c2c0548b9d060e 0x140427f83b31952) (w 0x1ddc0df80ab09f6 0x206451588a702ca 0x237c538885f021e 0x15a457c88ed0ad6)) (q (w 0x5ec379816701ee 0xeac0db8c3e995b 0x2dcc29383270326 0x2dce18381d501d2) (w 0x23cc18b8aa11595 0x17bc49f863b0ff2 0x2dcc4498a5d0832 0x1ddc656821104de))))) (q (q (q (q (w 0x229c07b8165167a 0x32a458580a91456 0xf14230810f1032 0x2ac27d850109fe) (w 0x23b4538804f10be 0x237c0bd86f302ce 0x2a862b5856915f2 0x11ac4de83b3196d)) (q (w 0x2ac27d85011542 0x237c0bd86f302ce 0x2be42b487f90ad6 0x30fe2e5861096e7) (w 0x17c437a85f914fe 0x3dc479859b1596 0x2e042368a2b114e 0x28ac4498a5d0bb6))) (q (q (w 0x2a423583d108ce 0x23b4538885f0156 0xc1c0748b7294bb 0x32b40df821114ba) (w 0x2ac40c84fb0eee 0x59442f810f0152 0x59c51588a701ee 0x26f447688df14e2)) (q (w 0x15ac0bd8aa108d6 0x1dde379856915f2 0x229c07b829d0f1d 0x9d408888191456) (w 0x1344768a7102ca 0x5ec37981670eee 0x15ac2b48af911be 0x1c044918a5a8f1f)))) (q (q (q (w 0x1e3c183830d0712 0x2e7413a81bf04f6 0xf443bb804d04f2 0x2a8423583b3137a) (w 0x19b40b2816702d2 0x23b42b588df14e2 0x5ec379856915f2 0xf440288b9c8de7)) (q (w 0x23ca3bbc46908ce 0x80c0f4478f8c76 0x13f20f4c5c10b8e 0x29761e98b3109a2) (w 0xccc13e82190cfd 0xa7c384868f0706 0x16f45668771054e 0x17c214fc1c90cda))) (q (q (w 0x2c3a3b8c5f718c2 0x16341d983d7053e 0x2b0c25982e709fe 0xd34562801915ca) (w 0x1d7421185f6853f 0x1bd44b985bd0b1e 0x694336834d0662 0x86c2c78ab89543)) (q (w 0x7241548aa09573 0x2b0e24986289543 0x1c92565cc4d09fd 0x2b2c1d983d11542) (w 0x298442482e70e6a 0x1d4c0d2884d0342 0x4540938123174a 0x2a8651880f70252)))))) (q (q (q (q (q (w 0xc1a55cc1c91571 0x7ac0d981ff059a 0xa1c1364acb9872 0x19b437a89e9159b) (w 0x31b42b486f310fa 0x3dc33688f10436 0x1bd6379856910fa 0x16342fc85cb1389)) (q (w 0x1bd44e2c5f70bea 0x11b41d989bd0392 0x134272829908d6 0x44440c887d009e) (w 0x1bcc5508569114e 0x271257cc17b024a 0xc3455449c588da 0x2aa61858309053a))) (q (q (w 0x26f44e286f5037e 0x5a414c846b0766 0x13c02680f709ca 0x49445381111032) (w 0x2a9c5508af91126 0x287c2b4817b0de6 0x1bd60bd86f31542 0x26f60e581c31559)) (q (w 0x2e04479831515c9 0x15a455380f702d2 0x2ae42cc878e938b 0x206444989c50bb6) (w 0x13fc1d9856910fa 0x2a40558b0b1686 0x1bd46548b09021e 0x28c407b86f31542)))) (q (q (q (w 0x27cc63e459982f6 0x166463c85991462 0xe3c63f83be8b33 0x1e3e55986268deb) (w 0xbe24e2c6d704d9 0x166462949f38552 0x16ac4e688f68b33 0x1db45bf4a1f8b52)) (q (w 0x1db61e88b2108d2 0x13f24c0c4d11301 0xa7a550c3f907de 0x1dd43b5429f862a) (w 0x2aa255cc5bd0bd2 0x1c8a554caa702d2 0x2d3410d834d050e 0x2d3c55381690cda))) (q (q (w 0x166c37987710de6 0x2aa40f38b230966 0x14fc563856d1146 0x2bcc07b8aa91646) (w 0x205409488a3024e 0x2b1c0b381150ada 0xa7a554c17b0b32 0x1bcc5a78aa702d2)) (q (w 0x205442a88b311aa 0x15b445180f7022a 0x2aa45628ac70252 0x16640bd816715e6) (w 0x1664563817b165a 0x13ec1e5853c853f 0x27aa29eca3109fe 0x25a22ccc29f0de6))))) (q (q (q (q (w 0x15842a246f385a6 0x17e4236861493d7 0x12f426985449553 0x288c0bd4ac5974e) (w 0x119a563c29f0cee 0x239c56a85f51552 0x29fc19982110436 0x275438087050dde)) (q (w 0x3dc08a8817069a 0x19dc56981690cda 0x15ac1438ac7144a 0xa7c0bd8aa70b32) (w 0x12f20bdc17b02ce 0x2a40b3429f89a6 0x163c479456b860e 0x19de19e830a8b33))) (q (q (w 0x11242fb470584f2 0x1cc3e14a258be6 0x1843e94aa780ca 0x2e2553caa71066) (w 0x11ec30b4a499492 0x2b1e23b8c949553 0x19ba569c0d909dd 0x19fc3664ad5960e)) (q (w 0x2439a4ae58442 0x2132579c8ff001e 0x2be6455800f0012 0x9ca1b5c36b1055) (w 0x3c00481a1033e 0x141c5284b07837a 0x2c2e24d8a509613 0x20ec5528013160d)))) (q (q (q (w 0x28561b48a14960f 0xc8c1908b0714b1 0x2c3e50a8363105a 0x2d36009825b12cd) (w 0x14ee29d84d3097d 0x20b25a7c1e104f1 0x296450a836312ce 0x24007872092cf)) (q (w 0x96c4b34b739076 0x29645878b4d16e6 0x20b450a83230642 0x2dca4b3c83b06c6) (w 0xc2a587c83b0026 0xda44b34b4d83c2 0x2dce090816692cf 0x5925d2c0a90615))) (q (q (w 0x313627d8ba781d2 0xc92629cafd0685 0x31860ff82e10602 0xb2636c0ad0a91) (w 0x2e141ec4c7987aa 0xff41f885c498fb 0x32562cb85c698ff 0x259a656c5970b85)) (q (w 0xba419f4cbf82ce 0x330e2a88c509983 0x2c22662c9311625 0x25d43a54b098936) (w 0x33261ad8c40998f 0x332e13c82290f65 0x8a4666c6030be5 0x314e1138c52999f))))))) (q (q (q (q (q (q (w 0x259a660c2e11981 0x4fe65f8365027e 0x314430b4cd1969e 0x172c24281850aa2) (w 0x22b43e6880f114e 0x19b4090810f0246 0x330c4534c5186c6 0x4440938617101e)) (q (w 0x21342e58485030a 0xd8c33688ad0f9a 0x78c19f8c5198a2 0x2bf413d82910602) (w 0x32fc668827504f2 0x1622661c967027e 0x1d143aa8b8b1742 0x18da5d0c66d0a66))) (q (q (w 0x221c3ab82c3198a 0x21ec541849b0b0e 0xc343368493189a 0x5fc5e4887d0aa2) (w 0x25bc089880b027e 0x33161b38cbf12ce 0x14045418bd710f1 0x5fc6628a511742)) (q (w 0x44c52f880b0aa2 0x25bc43e81250242 0x3dc1b38cc31792 0x29825d0c967197e) (w 0x2ac57c8125169e 0x2d3e1918321189a 0x330e09088ab0025 0x33462a8817f1611)))) (q (q (q (w 0x2d1c40e88ed11fe 0xd9c57881e10012 0x2d3c42d8a2919a7 0x2be409281290226) (w 0x2e840de8af11986 0x32fc07b836706c6 0x259c09f83230642 0x4a40898cd2969f)) (q (w 0x330c42d81a115f2 0x13407b8363037a 0x5fc5418a5095f3 0x21f407b8cc50aa2) (w 0xd9c089880b0252 0xc8c5a78af9044e 0x259c65f813f0642 0x2e860f0827694a3))) (q (q (w 0x2be41298a5112de 0x32fc09f83210646 0x18e2528cb4f12ce 0x1d5c45889311626) (w 0x78c2c38b090ec2 0x332c283855102fe 0x229407b830d0cda 0xc8c57c896f0452)) (q (w 0x2ac054813f0642 0x48c453810f101e 0x2d3c0268a51109a 0x18e61b18cbf12ce) (w 0x18e4090822714bd 0xd9c4b38af914a2 0x13409f83230642 0x13f231cccbf169e))))) (q (q (q (q (w 0x684185802b174e 0x28c40268121067a 0x3134259813694a3 0x2d340b282cd030e) (w 0x313257cc321000e 0x25bc57c8a610156 0x2d3c026863914a2 0x4fe4b38cbf027e)) (q (w 0x1fbc0f18cb71159 0x6fc09f836312de 0x13ec28080a90616 0x298405584ff0766) (w 0x259e28c89568c73 0x203c09f87ef02d2 0x124c0b2811101ee 0x229c4b781e3157e))) (q (q (w 0x294631c812706c6 0x294414c8beb04e9 0x444026813f12de 0x1f8a528c63902ca) (w 0x14643fc4af98a32 0x202c4b387ea9613 0x9e44b7496790fa 0x18e631c804d14a2)) (q (w 0x59a528c4851289 0xb8418546398c72 0x4fc4b7832703c2 0x9dc4b746398c72) (w 0x18e631c820503fe 0x203a528c18114a1 0x1d9c2c94b138aa2 0x2e9e204845e969f)))) (q (q (q (w 0x18b25f5c4b7157d 0xac4c846398c72 0xd9418f49919646 0x784382431f82ce) (w 0x49418f8a61197f 0x10b218fc63902ce 0xc7a661c54916be 0x28ca18fc63916e6)) (q (w 0x64a519c12114c2 0xc7e18f807b027e 0xc7c662c11302cd 0x2bc218fc1650c72) (w 0x33041934cd386ce 0x335609f863903fe 0x102c33c869700e9 0x161c3aa87450a6a))) (q (q (w 0x202c4ab85510942 0x210c43e888710f2 0x14041b3866d10ea 0x1d600c84fb1662) (w 0x18a42c785f71109 0x154429987490f26 0x220c43e88871016 0x2df45fb859b06ce)) (q (w 0xebc1d584d114ba 0x1d424984bf074e 0x44c530819300f6 0x5a407b81250252) (w 0x554336816502ce 0xa7431c8c47168e 0x250409f8cd50616 0x2c8c1854075863e)))))) (q (q (q (q (q (w 0x59c092833d14c2 0xd9c4b3440b96e6 0x44c0b28169027e 0x124c0b380f70252) (w 0x18e44a080750816 0x12fc4aa4075863e 0x226218fc3a50756 0x114402e440b8b1e)) (q (w 0x3aa31cc0890122 0xcfa421c0f3156a 0x75c13b495586ae 0x2ad60f2827892cf) (w 0x32c266ac967161d 0xd9435f4cb18466 0x33661b2880c99af 0x17da66dc36502ad))) (q (q (w 0x336c50a4cdd8466 0x337e0f2827699b7 0x89c1188cd50341 0x2c1a66ac2751062) (w 0x2c1e12f81b1036e 0xb0c57dcafb067d 0x17cc02885f099c3 0x33962dc883c99c7)) (q (w 0x123624683a5091d 0x184a247c4770b11 0x33a61438ce78b96 0x117a675c03701d9) (w 0x24e222fc4ed140e 0x1af433d493986ba 0x33b6027812e940f 0x33be0bd83651789)))) (q (q (q (w 0x14d2678c409106d 0x9ec4964cf38812 0x33d608f8542925b 0x33de10683f90bb1) (w 0x24ea67cc21b0bc9 0x244a67dc3f907da 0xdac5db8cfd93b6 0x10842b98721058a)) (q (w 0x1b1c5fd88370802 0x289431d8bbb0c02 0x2fea67fc8310b2e 0x542680c4190c02) (w 0x3fc1978805068e 0xdb43da8bbd13c6 0x8d40268049105a 0x109c2fb82111776))) (q (q (w 0x12c441b86e70e42 0x21bc41884af09ae 0x1b9e2cb8929053a 0x6c411485d9186d) (w 0xec43738bb090df 0xf441ea83c71a02 0x1b9e2cb883b1062 0xecc2948cff0855)) (q (w 0x20da5ddc6e71066 0x2e141ec8bbb0a7a 0x20ec587823903b2 0x14f602886e70b2e) (w 0x8a461b83ef10dd 0xb14054853d0362 0x165c00380ad057e 0x1764106830887df))))) (q (q (q (q (w 0xeac50086490592 0xf5c5f1802b0856 0x1441f78721079e 0x14f62cb88310dce) (w 0xec45d8c4af1761 0xf3c29e841d1777 0x20ec41883ef0e42 0xec21f7c0510b2e)) (q (w 0x20ec418841d16b2 0x141c51f453d8b2e 0x2343e18185090a 0x14f421584450896) (w 0x2c3c41a8be30412 0x8b41eb83cf0052 0xfbc15e89bb067a 0x20cc1d985971062))) (q (q (w 0xfbe02884010dce 0x14f61ec80070975 0x2d661eb84b70e41 0x14f61d8841d0a79) (w 0xf3c3b784b90e41 0x24a45ac853d074a 0x17b402883ef0c76 0x1b9c2cb883b1062)) (q (w 0x12e4214872087df 0x18ca3b7cc210a7b 0xf2c1e7876f0cba 0x28942f986e7074e) (w 0x2eec32ec59707de 0x20c441d83ef144a 0x2ff41ec476f8b2e 0xec43b7842b000a)))) (q (q (q (w 0x20c41f78a250cba 0xfbe37385971076 0x20c45e8859717f9 0x19761f78bfb1076) (w 0x184423a84710a49 0x1cfc4ff8a7f0f3e 0x3c43f2850d09da 0x18cc106849309ae)) (q (w 0x130453e86470bb2 0xf642e4802917a2 0x15cc32e883517c6 0x20bc41d8831106e) (w 0xecc2cb86191072 0x2fec2fc86e71066 0x2ec45e8447187de 0xfbc5fd883b1062))) (q (q (w 0x232238c4710b2e 0x1b4c1368aa704f6 0x8dc024882906da 0xfbc2fb8211046a) (w 0x1b9c09a83f107d6 0x11c45c281bf0796 0x19a42a3465d8b2e 0x12e4319863b0152)) (q (w 0x1f9428688628a8f 0x18ec24980a701e2 0x7644158771058e 0x192458781ff03ba) (w 0x165c2fb8bfb04b2 0x1c842a38a010c7a 0x2e1441a81350cba 0xfb41e583cf07e2)))))))) (q (q (q (q (q (q (q (w 0xfbc5fd8471074e 0x2c3a09ac6e70b2e 0x8d411781e91806 0x165c2e38203000a) (w 0x8e2117c1351276 0x2b415e872103ca 0x6dc32486330c6a 0x8bc09a85970b8e)) (q (w 0xf3e3c28ae2845f 0x1f0c144826d0d9e 0x17641fa83fd011a 0x8a4116882906da) (w 0x8bc587825304ae 0x80c0df85c90422 0x4d449d85970b8e 0x144c3cd8644845f))) (q (q (w 0x196c32b827f0d0a 0x29fc3cf86131382 0xc5c17c86e90dc6 0x20e441280f10fca) (w 0x9fe41585c7037e 0x9ec23d808d0f85 0x25443c286130c22 0x12c41b88330ae6)) (q (w 0x794390853d084e 0xb941b5827f1052 0xa7415c82bd05c2 0xb3c32486330c6a) (w 0x2f5458783f507fa 0x186441d86030bb2 0x24ec2e382030b92 0x17cc2fc85f7026a)))) (q (q (q (w 0x2c3a13fc597045e 0x80c15f82898c06 0x17cc09a893b0b8e 0x9fe13f8597045e) (w 0x9fc31a86490511 0x171c101822f0be6 0x4d62cb81351276 0x2eda117c04f0271)) (q (w 0x176213fc58f12ea 0x784016428987ea 0xdb628c87f686d7 0x5821f7c5190fc9) (w 0x49c0cf43f5974a 0x141c1b644718246 0x11ee53089ce86db 0x18ea289c0ab09f5))) (q (q (w 0x844138453d8ec2 0x197611a82748a8f 0x9da334c1351081 0x11ea101c2090406) (w 0x1b3e0b381250242 0x1b4e1d2842f1239 0x10242c78cc70a6d 0x32c446546e78cda)) (q (w 0x1c9424d83b90dce 0x32bc5b081e3119e 0xd941cd8b3d116a 0x28cc0cf81a5139e) (w 0x4a40928a2b0242 0x59c373c1bf01ee 0x1cfe1b288908dd3 0x1dbe0bb81850f85))))) (q (q (q (q (w 0x1a0a414c04b00b9 0x1f2a431c71500ce 0xe742ce49759502 0x14ee055853a8b3b) (w 0x2f6a4e0c3991901 0x4c3de4a338aea 0x15e62bc8ad28f7b 0x2dda06fc57101bd)) (q (w 0x15cc24a4a818ae6 0x2b4e2b78cb4892b 0x2d52563c56d158d 0x27c45b64ae38016) (w 0x25661c9895896b3 0x319a5b6c0071875 0x15cc3dd4b778722 0x186e1b1861a8f77))) (q (q (w 0x2b923bbc0050eed 0xe6c4c04ae58332 0x1cee2b8873a9303 0x117a4dec1971379) (w 0xd9c499445f8aee 0x15ee2bd87b68aef 0x10aa04bc363012d 0x1ede2f885f300a2)) (q (w 0x50a3dec1bd0f79 0x15b424741438ae2 0x15c62b4861a891f 0x2f7a30dc00d15d1) (w 0x15cc5b549338ada 0x2dae0058b8695d3 0x249a04bc0ff012d 0x9643034b87869a)))) (q (q (q (w 0x19e434b807884b3 0x1a5e0f08c388cf3 0x150a4abc49b12ad 0x9444b44bb18a96) (w 0x1e663cc85e49777 0x2c125e8c58f0b71 0x108c4df4b05800a 0x1f0423c881497b7)) (q (w 0x2f8e0df827697bf 0x1eda610c0ab02cd 0xf6c27e4c3b8b5a 0x3206162830a98cf) (w 0x32be53786d31489 0x1cea65ac0510ce5 0x1cee23383b30802 0x331e2e18b850bb1))) (q (q (w 0x8e267fcc1f02c1 0x8e62f985f100a2 0x340618481e1033d 0x20f24efc55113bd) (w 0x340e1d983b9149a 0x240a682c4231239 0x4c5bc4d078b96 0x7841814d09801e)) (q (w 0x31f663e85c69a17 0x343600284270ce5 0x15ae59e856b1a01 0x343e0058a31139d) (w 0x277a688c4090bd1 0x1d4183466d8cda 0x2bc26880f093bf 0x31dc32d40af816e)))))) (q (q (q (q (q (w 0x31de26a84fa816f 0x188a689c1d50605 0x4c0d24d158936 0x345e2d48009001e) (w 0x67a68cc2b50f79 0x6f40078d1b8026 0x1bee35c86fa9a3b 0x32ec1a1804f0261)) (q (w 0x34862e586569a3f 0x31b60958c6d0681 0x1512691c4b30c65 0xa445874d25823e) (w 0xc2415a81d519aa 0x268c3904d27860e 0x75413c49a394f6 0x166a695cd191a53))) (q (q (w 0x34641834d2d949e 0x34b2698c1db1a5f 0x8cc58385f319c2 0x1c52583c363105a) (w 0x89c13c4ce198d6 0x20b45a38a149a5b 0x9dc52c4d3386c6 0x8c45d087209a6b)) (q (w 0x285452c8363105a 0x102463688369a6f 0x34e61b1882d0802 0x1b7a56cc30d15b1) (w 0x18a431182af0c7e 0x11ac41942af86c6 0xecc2008d390dbf 0x248c3b985bd0bd2)))) (q (q (q (w 0x2c3c1748ad90f3e 0x34dc69a81bf03aa 0x8cc41f82270422 0x285452c8363105a) (w 0x34dc4e4883c9a6f 0x8cc30c859d142a 0x34de52c8363105a 0x6fc0f1892319c9)) (q (w 0x172432d8d350f3e 0x33961868a59142a 0x2c3c3b082ed0c69 0xb0c69981d503c6) (w 0x29641138233142a 0x34da699c363105a 0x78c41e8a6919ca 0xd8c4168233142a))) (q (q (w 0xaba69bc61914b2 0x20dc3b584071566 0x124c25a85bd1572 0x146c27e84fb0766) (w 0xb3c5348d370a02 0x1c84587883d012a 0x6fc0f081d503c6 0x8441b28839105e)) (q (w 0x8cc41f8231044e 0x1f9452c8363105a 0x9dc50a8619027e 0x100436f42af94b2) (w 0x16f42f483b31a06 0x2b643cf89230ee6 0x20f4534850d19ca 0x285469a81bf03c6))))) (q (q (q (q (w 0x20b4119883f0422 0x4fc3f28a5906c6 0xabe15788350c32 0x13fc51883ed1649) (w 0xabc420440789f6 0xc2c13782af9a66 0xd8c4168a59067e 0x20ec6968d188a37)) (q (w 0x1b7e1b1882d14b2 0xba43b5c35b161d 0x146c18086de8ee7 0xc061b1882d0ee6) (w 0x8140ff82af04e5 0x9ce50a830114b2 0xc1a157c3570ed5 0x20b450a82c104e6))) (q (q (w 0x17e4309430186c6 0x29640ea82ae8a37 0x9cc1b1882d060a 0xd6c69542af942a) (w 0x20b41578a151076 0x34aa157ca5906c6 0x20b450a883b160e 0x285236fca5906c6)) (q (w 0x824663476b949e 0x248c1e787c28ee7 0x9e40df85b91a4e 0x1b7c534827504f6) (w 0x29643b5883d0b96 0x269c19f830104e6 0xd8c4168a15055e 0x285413989a2855f)))) (q (q (q (w 0xd8c4168a590462 0x75413b4273855e 0xc062008548855f 0x2ec21e7c1e30609) (w 0x14423346df8926 0xc240ee8d188ed7 0x4d441f49a3860e 0x2aea55cc841026b)) (q (w 0x2aee18b850d019a 0xd0256cc2a905f5 0x14458e4b0786ae 0x290c1d84b25809a) (w 0x2ec641386369487 0x682672c2271975 0x215a681c0130012 0x235c009800f0012))) (q (q (w 0x23640e4888e9a4f 0x19603288569a57 0x2e2368c6d10b71 0x3ec40c4d2d92de) (w 0x34d62c788ee9a67 0x1fda699c1091a65 0x226a69bc0d90192 0x2d9a69cc8890436)) (q (w 0x34ee0bd87ef0a32 0x34f63a9855110bd 0x20124f9c36313e5 0x203a69fc0ff0212) (w 0x32c4484d4181fa 0x1c9269bcd370fda 0x23dc00780130012 0x2bce0098af29a87))))))) (q (q (q (q (q (q (w 0x179a6a2c061107d 0x35143ef4d478802 0x35264e2866e9a8b 0x352e3f080611081) (w 0x12cc5af84070a85 0x353e06c82fc9a9b 0x2b76136804115b9 0x33a2302c3630c09)) (q (w 0x2bfa570c28715c2 0x18f45884d518466 0x2c7c32b88450b72 0x146a588c9310d12) (w 0x8cc13a85f304f6 0x33361168ccc8a37 0xe1a6a9c3b30059 0x34c41844d55850e))) (q (q (w 0x7cc16d81a89aaf 0xda413942db8b4e 0x356e10282949ab3 0x23c04582070529) (w 0x1ffc0b7883c9abb 0x262618a898882df 0x13ea6afc2c30c6d 0x6dc5994d61815a)) (q (w 0x358e2a5814e9667 0x1f563ea80611069 0x239a6b2c17b12a1 0x16342fc85dd0be2) (w 0x59441a4d678802 0x35ae56f88a49ad3 0x35a25f4c31d17d1 0xe1c6b4c16902ee)))) (q (q (q (w 0x5ec6b6c66f0e12 0x14c424c85949adf 0x237c35d870b0a9a 0x2424211877b0efa) (w 0x359c12888d10be2 0x120423e84770bf2 0x29fc3a686170c26 0x238445b8bb712e2)) (q (w 0x12660bd88e70b1a 0x185c309847d1775 0x172c24c8d6e8ef7 0x359e6b287008efb) (w 0x34be4e78bab1a5d 0x238c2f98ce3045a 0x35a45b74d7194f6 0x16226b9c17b0cde))) (q (q (w 0x145438a847d082a 0x11f438a4d758a1e 0x25344ae863f0902 0x29fc4eb89311aea) (w 0x5ec5db897113ca 0xe0463587670b2a 0x238445b8d730632 0x1a126b9c77d10b2)) (q (w 0x196c32b8d7505ba 0x279453f89d71262 0xdec0bd8bb712e2 0x238445b8d7306fe) (w 0xa3414585cb10b2 0x1454389477d8efa 0x1041124d738a1e 0x4941028d009aeb))))) (q (q (q (q (w 0xcfc65d83431a32 0x2b7c2f9825f0cca 0xd9c6ac887b0466 0x1df41b188a50e7e) (w 0x163445c88e311ce 0x119c1088d468efb 0x133c5b34d4784ea 0xc6c3bd850f129a)) (q (w 0x35a46b6838905ae 0x1c2442c88e1116e 0x12044f289310cde 0x2edc53f85cb0c2e) (w 0xe242c1865a9adb 0x35b60bd8d6c9aef 0x19146bccc6b0f35 0x195c6bdc50f05ba))) (q (q (w 0x35ca6bec3850cb6 0x29fc308895d0bf6 0x351c4684d73976e 0x11b430684771a8f) (w 0x35f418c81a91ae6 0xa2c146887b1ad2 0x24c46b6827b050e 0x19bc4f287790e12)) (q (w 0x216447088b7176e 0x5ec2e5877d0b1e 0x20d45c888169ae7 0x35fe0b4817702fe) (w 0x26845044d818712 0x35fc1c24d83861a 0xd0409484ba9b0b 0x2d844948661135a)))) (q (q (q (w 0x1cfc6c3cb8f0586 0x36261b188a51ab2 0x35ca6a3c46d1a8d 0x1df42c788e91b12) (w 0x35d4136477d8b1a 0x35d621485f69ae7 0x21125cfc515173d 0x28ec5044d898382)) (q (w 0x2f9e0f28be69b17 0x351e2478d470b11 0x28ec4e481e30ee5 0x9b400e81d28ee7) (w 0x45c15d83409b1b 0x23942c687729b1f 0x359c1c44d918efa 0x35a46c88a091acf))) (q (q (w 0x365601081d09b27 0x6fc63589f3169d 0x9ec1c282770692 0x25444c486890e02) (w 0x36444488a0913ca 0x1df442c88e11ad2 0x35ba5a7c8a502f6 0x35be5a7887b050e)) (q (w 0xd2434285d70931 0x16443b38d6f0696 0x22943be885911c2 0x12665a7887b050e) (w 0x185c6bb83091411 0x170c66385c9041a 0x1e7c36b826d037e 0x254433787010f0a)))))) (q (q (q (q (q (w 0x21ec14384990436 0x23942c688a5169e 0x273a24cc17b0efa 0x1ce453d83b116e2) (w 0x1c4c46884c11712 0x120423b830d1412 0x26dc6c0846d08fa 0x238445b8d650e02)) (q (w 0x23942c688b911c6 0x239c24c8d7f02f6 0x2d3e3be85910eca 0x9ec1438adf10f5) (w 0x2d3e24c88e7169e 0x1dec287863f0ca9 0x84414c83428ef7 0x6fc0f3826d139e))) (q (q (w 0x1b5c3bd85c90b86 0x23444748a7b0cde 0x282418c831b068e 0x120423b830d1b06) (w 0x26dc6c0838708da 0x359438087850f3e 0x238445b8d9310f6 0x1df4472858d10b2)) (q (w 0x2dc624c8d7f02f6 0x211417d86c11b29 0x195c16e861d0cf6 0xa34143828b1afa) (w 0x143c37988448c3b 0x179c4ae81bf086e 0x182c30785c31a8e 0x1de430e85c90baa)))) (q (q (q (w 0x22dc3378bb70dda 0x35fc0bd885911c2 0x2244146828b169e 0x9d4108879f0eaa) (w 0x28246b287011b0a 0x16343be88e50ee6 0xa1c43d849904f6 0xd243ac449996e2)) (q (w 0xe1c3d3861d8696 0x80c66346f3850e 0x8446a442038b86 0x2d3e28787128eb3) (w 0x1cfc1b3877310f5 0x12643be88e50b1a 0x1df61188afa8933 0x239257dc54111bd))) (q (q (w 0x26225b8c7731ada 0x2dc44488d6902f6 0x35b602a814896e3 0x237c287854d16cd) (w 0x1dc437984230e2a 0x216447088b7114a 0x180c6974d6f90f6 0x1ce46b78d7114f6)) (q (w 0xc3418e88d10fee 0x11b423e848108ee 0x238c6b489b70712 0x1e9a3fbc70102f6) (w 0x1c043fb8a091ad2 0x239c5b8887b1aca 0x19ec3608d8c8fef 0x3634267894c9a5f))))) (q (q (q (q (w 0x1b5c28786c116ce 0xd2c33787150cf6 0xc641c3821b0de6 0x2bea379c7a70636) (w 0x152c249852b0802 0x2acc5b386230bc6 0x194c32786090ef2 0x23a43bd8bb70f6a)) (q (w 0x22dc37988a51b06 0x5ec24c885911c2 0x1e9c18d8319070e 0x26dc240847d1ad2) (w 0x1e14380817b1ad2 0x35a41c4452b8f3e 0x3594380852b062a 0x14ae5b8887b0fee))) (q (q (w 0x26823fbc5011291 0x247257dc389061a 0x12e457a4b71884a 0xf1c3d587b29adf) (w 0x234423681e3128e 0x2bec50447ab88ee 0x13145b34afb8712 0x193c32987131886)) (q (w 0xd2c18d877b0352 0xe2423e848105ae 0x22dc6b489b7070e 0x1c0424c885911c2) (w 0x26523bdc79f0f0a 0xc6c6b483870696 0x184c23e8d770632 0x165c47285cb0c2e)))) (q (q (q (w 0x2164470877b11d2 0x1e7c3c287010a56 0x1dee473817b1aca 0x29b453d87390349) (w 0x11b423b859b11a2 0x26dc57d830d1412 0x1dec4528d7f1b02 0x3594380852b02f6)) (q (w 0x1eac43d477b91ce 0x11f42408a090de6 0x35a44db83891312 0x216447088b7114a) (w 0x1d846b2879f0e02 0x5ec3bd852b0bb6 0x1bcc6c18d808de7 0x176c2ce8d650e02))) (q (q (w 0x16e2295c52b0ef6 0x172c24c86f397c6 0x19ec36081d08ef7 0xe144f983490042) (w 0x19bc5e187090dda 0x69c46847ab8552 0x1c5414e8c0b0c6a 0xecc0df850f108a)) (q (w 0x17042e1895d185e 0x172430785d518d6 0x24c41c28d7d0692 0x279438486ed13b6) (w 0x23a445b866f176e 0x1dcc4488a090f56 0x5ec43d8d690b62 0x14ac1458287051a))))))))) (q (q (q (q (q (q (q (q (w 0x261257dc8e110b2 0x25cc37949858886 0x1bce13d8499176e 0x14ac143887b02f6) (w 0x1bcc43d4d718b96 0x23942e5852b050e 0x2242379c17b15f6 0x216447087ab1476)) (q (w 0x35a4146828b04f6 0x16c4295828710f6 0x9ec6c5859711d2 0x2bee295828710f6) (w 0x1bcc57d8d7111c9 0x9ec6b588e702f6 0x239c295828710f6 0x2edc4b9877a8de7))) (q (q (w 0x9ec57dc17b0ef7 0xa1c43d877311ca 0x182c2f24d6b8a56 0xe144228d7d0656) (w 0x1bb43bc89310f56 0x2edc4f28d690e12 0x9dc0df817b0cde 0x9ec24c885911c2)) (q (w 0xa1c43d828d0516 0x35ac50488910a56 0x21ec13d8afb0de6 0x30ba3d5c52b050e) (w 0x237c3068afb8aa2 0x45c09585e5102e 0x28741a08211139e 0x21141a3829d04ea)))) (q (q (q (w 0x1c2437687791b0a 0x1bcc24c866f176e 0x22946b58a091122 0x9dc0f281bf0f56) (w 0x21ec6b4817b04f6 0x1dea3d5c52b050e 0x5ec3d588e504f6 0x1dee295828710f6)) (q (w 0x351c4ae8751169d 0x182c30785d50352 0x22dc1c28d7d0692 0x9ec24c885911c2) (w 0x167430c828d0516 0x21ec6b485db0ef6 0x19bc384852b050e 0x27944988bb70ef2))) (q (q (w 0x1bcc0bd897113ae 0xa1c43d827b1b16 0x176c3bd87610a56 0x182c3cc47ab8de6) (w 0x126442c88e11afa 0x1dec2ce861904f6 0xa1c43d8d690bb6 0x1de433787090a56)) (q (w 0x1bcc4f28931176e 0x78c614449982f6 0x229424c830d1412 0x1dec2ce87610f56) (w 0x176c295828710f6 0x1de42f244998de6 0x1bce2118ca28a57 0x1ba23bdc1e30f65))))) (q (q (q (q (w 0x2294185879983c2 0x21ec6ac873f06c6 0x59a3d5c49906ce 0x22943d58d59067a) (w 0x2cca448c49906c6 0xd0c0928d01027e 0x22446948d1906b6 0x356443d87ab0582)) (q (w 0x22e4471873f06ce 0x126624c8363114a 0x2dd2082c1050ce1 0x29ba2b7c56f02ee) (w 0x2e74002873f8056 0xa3c55447ab84f2 0x18ec49484ba9123 0x28260df82708977))) (q (q (w 0x14ca554c0d50ce1 0x11f46704b4f92b2 0x351e2a889a49a53 0x2c026b4c6c10cf5) (w 0xd8c57d4b0186c6 0x406080810495f7 0x1612082c0cf1551 0x86c56a4aa98a2a)) (q (w 0x1c5c2514ad586c6 0x35ae38083828947 0x6a42c886410c49 0x19c33f4d718eca) (w 0x2b41644d7780da 0x35f669b88348593 0x31f26bfcd770351 0x1344df4d818b2e)))) (q (q (q (w 0x163c3144d838bee 0x362e18d89949b0b 0x300a5ecc20d17b1 0x132c3224d8d8b2e) (w 0x17a26c8c6570cb6 0x364e2c787b50eea 0x313a13ecd7704f9 0x152c6134c4f858a)) (q (w 0x51e0a3808a984f 0xfdc0764d9781ea 0x366618a880c87ef 0x3052159c6dd0565) (w 0xa4455246dd8462 0x366e1a38926982b 0x13ca6cec0731029 0x2e26cfc38f0726))) (q (q (w 0x9ec0df826904ee 0x66c04f82b29b43 0x3645cc879c813f 0x1bee37d83528567) (w 0xa4413a4b9985a6 0x369601a80f09b47 0x1f4a187c30f0cf5 0x1ab26d3c48508ee)) (q (w 0x81413b46ad81fa 0x936126882a9b53 0x36ae18a831d0fd9 0x139469b80cd0fc9) (w 0x36be1b387ea9b5b 0x249a157c293055d 0x3c6814db1850e 0x1843f04d03837a)))))) (q (q (q (q (q (w 0x1d3427385329b67 0x4c007813089cf 0x17c41cc8c5e9b6b 0x25ee21b897a98bf) (w 0x130c21a806d10c5 0xf9429985350942 0x1ed46178b670e8e 0x1a12431c0fd0aa2)) (q (w 0x139c5b14db786a2 0x1ab2273cb6712e2 0x29cc47f46ad8aa2 0x2bce47f8af29b73) (w 0x304a6ddc3150f95 0x2f3a2f6c0510bda 0x67c1824bcf850e 0x304e1b38a5e860b))) (q (q (w 0x36f627283671505 0x1d6e23b875b091d 0x36fe24789d90f4d 0x37063de8d030689) (w 0x1c526e1c8eb0aad 0xe122aac5550aa6 0xd3c3424dc5869e 0x139a6e3c3850e2a)) (q (w 0x1cc41644e78212 0x1cc4514dc99146 0x234c07f88149b97 0x169c2d186549b9b) (w 0x155434d83849b9f 0x374e18683089ba3 0x1bdc4ea82670665 0xc545ba42678e0e)))) (q (q (q (w 0x15f429946f79056 0x237c06c889293ab 0x3756081870c96eb 0x375e1ce83970b81) (w 0x14d26ecc05b0115 0x1ed46178747086a 0x8ac1a14ddb8a9e 0xbc0f38c789bbb)) (q (w 0x377e42887a698f3 0x4c26f0c059029d 0x23a26f1c005000e 0x216446f881710c6) (w 0x271242cc8b711c2 0x346458349c5850e 0x4ac42b4de5801e 0x4244444de7825a))) (q (q (w 0x37ae02d814a9bd3 0x8ba6f0c3611bc1 0x52a117c4570146 0x2ec0754ded817a) (w 0x47408c88569bdf 0xc160d183049be3 0xf6a6f9c2010611 0xd6c6114df5800a)) (q (w 0x312e1918c4a9bef 0xc1a6fcc6a301b9 0x2226fdc3210572 0xa1c4c44dfd84f6) (w 0xddc36081d29bff 0x3ac1fd8be086ef 0x15404543fb81de 0x8be117814e9c03))))) (q (q (q (q (w 0x1f02701c2a90c09 0x692702c17f030a 0x2aa2703c76103ce 0x141c32d4aa988e6) (w 0x10433f4e09862a 0xd641aa8b0e9c17 0x383e18a888e9c1b 0x205a35fc3150d7d)) (q (w 0x4c3a94e118a0e 0x3ba709c00f0012 0x5fc40a4e15817a 0x38660bf8b869c2f) (w 0x23ac42e88bb12d1 0x38762a687149c37 0x1e4270fc10d0cfd 0x3ca3c8c3b90b1e))) (q (q (w 0x42c70f4df39be6 0xecc6228b9a8217 0xec43008c5e988b 0x387e24b870c98bf) (w 0x5743418ddb0e29 0x3886033806d02b6 0x2ee25e9c5d117a5 0x15445404bb98436)) (q (w 0x41c20785369c47 0x389e1298d029c4b 0x38a64578e23101d 0x18a2715c1c917a1) (w 0x3484456452f8a5e 0x5b40ba87c09c5b 0x38c63de84ba9c5f 0x1f0a364c6c9060d)))) (q (q (q (w 0x1f920bece2f02fa 0x38c2717c1770306 0x217a718c0131a2e 0x38ce009800f0012) (w 0x1cc71ac5190fe9 0x38ce4768e329c6f 0x38d271cc5190fdd 0x38ee2c3858908ee)) (q (w 0x6060ba81810fc9 0x6043e181710f7d 0x38f628487fe8303 0x236271fc1130685) (w 0x133c2924e4180e6 0x13fc0158abe9c87 0x16fc27f4e458612 0x392614484689c8f))) (q (q (w 0x1242725cbd509f9 0xeac2934e4d923a 0xf4450f8e4a9c9f 0xac5654e4b8b62) (w 0x31ea3e8c7d11872 0x16ac2e04c7b8766 0x394e11b85f69ca3 0x3c0de80091a35)) (q (w 0x2a7e4a88a9e9a37 0x395646985511029 0x1f3272bc5cb153d 0x1d8a72cc8ad14a2) (w 0x2c4c45347638732 0x1e8c63b864a9627 0x11f42408e428f47 0x25745b383df0f3e))))))) (q (q (q (q (q (q (w 0x11aa63bc5cb12a2 0x1d0406f47638ec6 0x396e01581ea9c87 0x206272ec4230ee1) (w 0x170a1b7c36f0f72 0x17da72fc1dd0412 0x20747094e618342 0xe6421283049c27)) (q (w 0x1fbc28488a49cc7 0x399e53683049ccb 0x19ca72cce590fdd 0x65c16d4e69809e) (w 0x363e1aa8d8e85b7 0xcc26d6c2f11b59 0xd8c199433186c6 0xcd61b183348667))) (q (q (w 0x343a197c363065d 0x13943674d0f8022 0x2e9e2b98ba68d9f 0x38926a3c5691a8d) (w 0x6244c345758aea 0x2e7e2b68b9e930f 0x2ec2544c3671511 0x16944c24bb1858e)) (q (w 0xace1b982b2930b 0x37fa6e1c8bb1b85 0x2c346394dff86e2 0x2ef61b18bbc98e7) (w 0x2aaa4c4c3651311 0x15a43564aab8336 0x1bc61b186f08d5b 0x99a5c3c363170d)))) (q (q (q (w 0x9cc37b426786c6 0x14966e785248def 0x18ca2b4c56910c5 0x5468748638b2e) (w 0x353e1b98d4e9a1f 0x1e9a56cc36315b1 0x15b455447a786ce 0x2aa61b98bc08adb)) (q (w 0x2ee22b9c57319e5 0xd9c5704bb986c6 0x15be1b4856e95c3 0x1ab25e0c3671b7d) (w 0x5b42b446ad82da 0x4a44c886ce8ad3 0x1f5c2a887c09323 0x273c585873499e7))) (q (q (w 0x49407b8a2b1a7a 0x36fe2e5896a9617 0x1512712c1bf0605 0x18441e4e639cc6) (w 0x390e72189709cd7 0x28b26cfcd9f116d 0xb040d14a2d83aa 0x22b46df87cc9cdb)) (q (w 0x141c4524dbf86c6 0x32360018c8c914b 0x39be2dc80250de9 0x1d418481e10d9d) (w 0x1c7638e83be9ce3 0xec2739c0fb0661 0x14045d742a5854a 0x39de67388ee9ceb))))) (q (q (q (q (w 0x39e641e827307bd 0x316a73dc50710b5 0x296a726c4231c9a 0x39fe1d98e7d837e) (w 0x340a0bac17516a1 0xc742bb4e81844e 0x3a1639287e91d07 0x2c2a743c31d0fd1)) (q (w 0x60c3f74e898226 0xb0c5a08b469d17 0x33fc59f83f49683 0x33fe1608b4287eb) (w 0x30e250bc18b142d 0x36fa746c30b015a 0x1c926dfc7cd051e 0x1f7441e83f5130e))) (q (q (w 0x2e2c6d343f5903e 0x5dc4c983f4930f 0x5a42c1817f030a 0x48474443f5850e) (w 0x60c36781671792 0x304a5e4ca591b5e 0x296450b818b0d62 0x1f240c2897e8d63)) (q (w 0x220c2e58bc90d62 0x1b3c54146b186ce 0x2d0452c83670d62 0xd0c1ad8de48d63) (w 0x25fe59e8b788f93 0x1c944a2847710ae 0x28bc5b987e91d0e 0x172c147896a942f)))) (q (q (q (w 0x28bc5c58725002e 0x9cc50b813f14f6 0x28bc4e7496b86d2 0x141c1b6813f14f6) (w 0x31244b54a179ce2 0x1ac41b48273142e 0x316c0878b128d63 0x1440d0823f02ce)) (q (w 0x6fc13b82790522 0x11a423383b3196e 0x251423684771146 0x1fbc18e8e59016e) (w 0xd8c45685cb1142 0x36fa4b5c36904e6 0x9cc4b7896b1716 0x25ae1b186b106d2))) (q (q (w 0x2e2c3e6828f18a1 0x9cc1b18e3902ce 0x31244b54a1786d2 0x1ac41b48273142e) (w 0x1196244846486d3 0x153c240806d1ba9 0x2d9c4ae8b630c7e 0xc8c6d246b187be)) (q (w 0x1f241158de492d7 0x1f2621288d88457 0x1f9c3fd86b11005 0x19aa358c7f90fe2) (w 0x2a0e6748a178bf2 0x1e1431e854b068e 0x25441ef8b67124e 0xd0a628c2871793)))))) (q (q (q (q (q (w 0x6fc6d883470eb2 0x15dc18687598612 0xc746ef4da5850e 0xda405c8da50ffe) (w 0x1fe42b488029b7f 0x1f9c3f887e50fc6 0x15a44814dd58ff6 0x23d441e881f11de)) (q (w 0x15dc6f2c865118a 0x4b45a08dd5063a 0x396605c81250236 0x36fc72c8cff1d09) (w 0x36c26dfc3690172 0x9643354e59868e 0xd7460b84d30686 0xc7e18f8dd5097e))) (q (q (w 0x3a161e289e70761 0x1f9418f84a91c6e 0x14643fe87f302ce 0x14041b684fd09f6) (w 0x46c0968dd4863f 0x2d0c3c1831f024a 0x33fc3f48b4109f6 0x36fc280851906da)) (q (w 0x1f8a18fc3690172 0x5fc0c18e2f1722 0x33a218fc31f02d2 0x1e142a886fb04a2) (w 0x20dc4a88b67124e 0xc6c1438839104a 0x35223f9c5770632 0x36fe1a1821110a6)))) (q (q (q (w 0x23dc11583230eb1 0xc7c05c82871b4a 0x390c467475986d2 0xd0c1a081a10586) (w 0x1ab6356875306ba 0x34426784811c41 0x1ab41ef8b6712ba 0x1c6c0ca86ff10be)) (q (w 0x1ab61a082c108f6 0xd745108cff1a79 0xca43f986ad068e 0xd02356c0b9050e) (w 0x1ab439282c11b36 0x682356c0b9050e 0x1fce1a183410582 0x15dc1868cff0609))) (q (q (w 0x209c21188d89b37 0x366c2c5872508ee 0x152c4eb85430a8a 0xd1c1c38a210e0e) (w 0x1d643568b0d0fe6 0xda405c828702ce 0x18f42a58a828d5b 0x25441ef8b670f0a)) (q (w 0xce418347598172 0x37942bb8759061a 0x49408d812d1682 0x2a0e35683690172) (w 0x4840898a611615 0x1c9408b8de49617 0x4c400a8d9a9b4b 0x2c2c6d2875906ba))))) (q (q (q (q (w 0x1c92098c0b91682 0x2a0c098812b1792 0xda405c82870d5a 0x36fc1868dde8263) (w 0xda405c8e59050e 0x37cc4b581908d5b 0x216441a47598646 0x7ac6e98ae090b3)) (q (w 0x135c33587590bf2 0xce425f853b0f06 0x379442c8b4309f6 0x49408d812d1682) (w 0x11ea0f5c0b9001a 0x141c35681eb19fe 0xc7c1b481310a02 0xfd449988328263))) (q (q (w 0x53c2a58be1123a 0xd0c3f980510092 0x201441d883106ba 0x5a41b480b902c2) (w 0x126098817702fe 0x7ae092811b1009 0xc7e09081130ea5 0xc7c40281170e41)) (q (w 0x5fc0bb804903d6 0x1fc463b40498262 0x4c62bb831d0ff6 0x1f920f5ca551b61) (w 0x4c418e86190d62 0x26ac47741318aee 0x1f9229dc8ad107a 0x146471c8b091356)))) (q (q (q (w 0x3872098c53b0262 0x161c34185778902 0x1ab628c80c30b16 0x63402a8de11ab9) (w 0x1d6662880b88d63 0x124c4db874d13a9 0x13ec084895112e2 0x38e41b68b090fca)) (q (w 0xa1c3ac85010a32 0x11f435647598172 0x1e9c38389d71292 0x20f4477831d018e) (w 0x231447a89250ffe 0x2e4098875910ca 0x324c30b40c7807a 0xc642d28bba8263))) (q (q (w 0x11f448a89170636 0x26dc58f87a719d2 0x27946d887010f0a 0x14542e5828712a2) (w 0x1ac2383cc510a1e 0x25743ee854b08da 0x1ac605c806116ce 0xdc3accbe11bc1)) (q (w 0x15442cc08b1aba 0x442368963031a 0x1ac440f496b91ee 0x15c605c82870ae2) (w 0x14cc52a874d04cd 0x99e456857d12d6 0xa1c358c951136d 0x13ec249826712d7)))))))) (q (q (q (q (q (q (q (w 0x15c428085070932 0x22b441e88ef0212 0x59c05c80c70e0e 0x1f42063c04906d2) (w 0x126427d84fd0966 0x2e462885010a0e 0x158452a8a2084cf 0x109472045718a96)) (q (w 0x1f4614385710a8a 0x3a1446c847712d5 0x126427d84fd0952 0x20f43e885010a0e) (w 0x59c063826711ee 0x4402483690172 0x2f846f683b0818f 0x4442c8489090e))) (q (q (w 0x264c41e426780aa 0x20ec133883308ee 0x58c717876f100a 0x2e4143817f02ee) (w 0x31e1b480c702d2 0x141c27385770b15 0x1a0c00186a501ba 0x1d5403680670d5a)) (q (w 0x4244d589511bb6 0x2d40c680ea84cf 0x1a9638380b88aef 0xa1c61a89630d61) (w 0x1ab4133883c8d5b 0x23d4462886505e2 0x7ac4778095115a 0xc740c687fe84cf)))) (q (q (q (w 0x29544b187a7029a 0x36c44ae8701068e 0x15c42a180a712a2 0x289c24c4571850e) (w 0x99c2b885010a0e 0x31c02486a50e4a 0x5a133c3690172 0x15c63908753186a)) (q (w 0x37840a6835f0025 0xd401b86a597c2 0x20142bb86ad816a 0x584717876f1076) (w 0x2a7c1868571002a 0x264c2c185cb02d2 0x1ac60b087208ae3 0x5dc0b085711079))) (q (q (w 0x99c0b4817f030a 0xda405c80c7050e 0x18442ee8414818f 0x172c29b85330afa) (w 0x1262133c5150a1e 0x15c6280850709f6 0x96c01b8be10cd5 0x17e4047808b1aba)) (q (w 0x1e144c98ce708da 0x303c3d347d192a2 0xd242a684810e26 0x25746ed87010696) (w 0x23bc4a88db116ce 0x23d4462886501ee 0x2e40638707115a 0x7aa42cc04906d2))))) (q (q (q (q (w 0x31c3838859023a 0x7ae1b480b90092 0x348c19a89e111dd 0x2b2c10d829d0f06) (w 0x1ce43b089011686 0x15f427d88d90926 0x25ac24c846d08ee 0x22b40f585010a0e)) (q (w 0x31c07b80b90e0e 0x7ae00683690092 0x1c1c39280a91685 0x7ac1b480b9018e) (w 0x1c1e0918a6083d7 0x20ec73c863d0fa1 0x38bc3b78133107a 0x5a405c828702ca))) (q (q (w 0xda402481eb02ee 0x1f4606380470022 0x20121fac3f50171 0x5a43e88165023a) (w 0x7ac1fa817702fe 0x2dda3e8c369018e 0x216629a8533098e 0x1c844028119106d)) (q (w 0x1bc410c821b10b2 0x11dc23e84810e9a 0x264c4b8837d0b02 0x20b441c8e791cae) (w 0xfd43e88c49107a 0x5fc05c828701ee 0x12406381eb02ee 0x124c2b8404986d2)))) (q (q (q (w 0x302472a8b66818f 0x205c2a8848e83d7 0x29d210cc8d111be 0xd0c1a3892704f6) (w 0x1a4c50943f58462 0x2d4403c84810a9a 0x1d54604895d16ce 0x386440f469392a2)) (q (w 0x9d40df827b14b6 0x11a402883b304f2 0x2c7c0f58b1308ce 0x25742368b6713ca) (w 0x249c1288ce683d7 0x133c38a8c6b0d0a 0x395c1ef831b0632 0x1e142e58915122e))) (q (q (w 0x1e7c6e789e5163e 0x6c29d47d192a2 0x1f4446288ef0d26 0x2d9c6e7847d0902) (w 0x1a4e4a8879f12ba 0xb7442ccd791b21 0xc3432b83850712 0x168461c83090c32)) (q (w 0x245c52d8b19037e 0xd24198496b8b96 0x19c44db809b18d6 0x14cc50987150afa) (w 0x14ec084801b1bb6 0x23d4456883d11de 0xecc4b58865118a 0x12642b884fd0926)))))) (q (q (q (q (q (w 0x1404283850f0a2a 0x1c0401e800d0d26 0x25c43a689510f3e 0x279458f866f0d1e) (w 0x1f443e4854493ab 0x2d9c23e84810a96 0x25aa3e4cc0912ba 0x1c0400684fd0766)) (q (w 0x279458f89510f3e 0x278628384990a02 0x23642478c271225 0x13f425483b31d0a) (w 0x12644f088f70ae2 0x27543e485010a0e 0x25444b887550e62 0xfd61fa82650022))) (q (q (w 0xfd2254c2351ae9 0xfd6024836902ce 0x1c043cf8b1f12d5 0x16223e4c95113ca) (w 0x62c2a88963012e 0x22b4492881f11de 0xecc3e4886511ea 0x141c24c816509fa)) (q (w 0x44409381eb0a02 0x1f4204bc00d024a 0x25745b3847d0902 0x866339821883d7) (w 0x26645a3859911e1 0x2c640df85a104ce 0x13f424983b314b6 0x1404283821909f6)))) (q (q (q (w 0x1d3458f891503d6 0x25c44f287550f0a 0x236210cc5cb12a2 0x99e23684770532) (w 0x207c4778551185e 0x3dc08d812d0432 0xecc3e44219809e 0x1404283849909fa)) (q (w 0x1a6c2b7459983d6 0xa2c40f8a550aaa 0x30bc4db811d051a 0x2314432895113aa) (w 0x342cc883d11ea 0x1664133895d0a2a 0x9941b480970432 0x25e1fa800d0092))) (q (q (w 0xe14009830d1a25 0x1fcc583834706b6 0x273c45c88e30582 0xc3453d83048433) (w 0x28c43f98347070a 0x1c040f585070432 0x12046e8421992a2 0x25745b387010516)) (q (w 0xc1a133c951124e 0x7bc13389250646 0xd741ad8d03103e 0x1fcc1a28b07068e) (w 0x23dc39280150582 0x86443288c511ea 0x13f473f8e8c83df 0x126423d8c830ae2))))) (q (q (q (q (w 0x2c7c0f585010a0e 0x306c52a421993ca 0x1045de8333053a 0x35c3ff81010d06) (w 0x284c38a883d0196 0x13b424984c502ce 0x236423483b309e2 0x1a3c236847d0902)) (q (w 0x25745b38c090e82 0x219424c89710cde 0x25445688f5118a 0x187c18e896c8197) (w 0x25643508bbd01ba 0x153429b8a130082 0x23bc29d8001021a 0x22b447a88c50d26))) (q (q (w 0x11f44b8874d16ce 0x2b9a000c95d0902 0x10041e28001096a 0x23640b3846708d2) (w 0x9944ae8c0908da 0x139404a801511ee 0x1f72000c2f10196 0x207c147834718d2)) (q (w 0x351c1c483851a86 0x1c043a6830d0642 0x25c40ea830711de 0x29c05684b512a2) (w 0x320c2b88e8d0926 0x140428389250932 0x86439288ad0002 0x25c024836903de)))) (q (q (q (w 0x8cc16083448003 0x7ac283847a8197 0xc343c5410d8e4a 0x2a40558571060e) (w 0x404b8369021a 0x5fc0bb88048003 0x4360bb86b0812f 0x312404b835d0dba)) (q (w 0x35b404b41eb82d2 0xb8c172816902c6 0x5dc41941ef859a 0x99e2b085428433) (w 0xfd63b781ef060d 0x18cc5008b971c29 0x37842128d268a77 0x14ec60185610a8a))) (q (q (w 0x16ec2dc83b90b1a 0xfd418481bf03aa 0x58c04b876f1c5e 0x172c4f28b1f02d2) (w 0xf7c31e8e57061a 0x395a1fac4990a0e 0x6fc18685bb17ba 0x172c0f78c39060e)) (q (w 0x2c3a0f7c9e5163e 0x147c0bb883b0eb2 0x7542dd83b309fa 0x25c3b78169037e) (w 0x160c59a45999c5e 0x1664184830d1cae 0x2c7c1fa81ef1bf6 0x172c4a889e50f0a))))))) (q (w 0x1dbc717801103d6 0x20f20f5c16902c6 0x58c0f581ef82ee 0x4360b4810d02d2) (w 0x1a920f5c35d0fe5 0x3bc01a803714f2 0x141c72b830d0aee 0xfd605a80150932)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1035928528602513440),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(17,6937391252185562137352696987500616),(29,109412682498185),(36,1035928531287195742),(50,7600716159789226647569),(58,118209916428351),(75,10604478497),(79,282270278373146871828672757766),(80,916177787583101432530488442964),(81,8117414157133615882380),(87,64382089098023535004246152),(89,104580053358430869244305434),(91,3837346156280000479264),(92,95663820357678),(99,729171),(101,8670811988390866796691),(111,12618090910408166268950),(112,113261912137782),(128,117570471193471488694116358),(130,117570471175457090184601610),(133,122407096840672632358789126),(134,4665407347790449509602428994437153),(152,3837346154080440287264),(153,981886983952629915),(154,1094501713648107550),(158,212523165492200682788326650029407069528578917757329434),(159,12416393279),(161,12618090910408166268998),(163,66800826099905187118456968),(171,12215115830),(183,1035914785915191329),(186,1585318751786754065),(189,95),(190,86871888756769),(192,86871620321313),(202,80273610948643),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(211,134706483552362),(212,14905419600110310195234),(213,873791246241448070),(214,873793445264703622),(215,873797843311214726),(222,107214464712872),(231,10846928735012546469894),(232,10847144907794660253702),(233,10847144912192706764806),(244,8523413684433464967302),(245,58639802157838136153030790),(246,1035927981128999046),(247,126454441230369),(250,12214255649),(257,127008761045158),(268,113260301500449),(272,10994520702001000833034),(273,2150183021712667094620374800023562),(274,10994736881380184383498),(277,8412557571358463312011),(279,321263112565330333312722423503567937839244),(284,8707921672960638042284),(285,1053944579064430763),(286,1053937981860438154),(287,1053944578930204810),(288,1053944579064422538),(294,927841589400092719),(300,130307833036971),(307,120410617389210),(313,10603716638),(318,247607957051781782249547227154),(319,34760565381074805980643366),(320,986403780672577695),(324,15638077608),(331,11879694480),(332,114363102093451),(335,1089992620221554834),(338,571997214891525551191091675330),(343,100617059377297),(344,11289920813158069854226),(345,26296202859679909463449626),(356,950361788171845811),(357,1089971177462849682),(358,1089973376486105234),(364,123615100291544634567647238),(365,1819518574713471015),(367,126034796609696959604080660),(371,73450582456316567458594962),(384,120410617364555),(386,7158165463545855164550),(391,117269494108169190139822114),(399,6899798441129537486876),(407,1414163272303001642),(408,1414163272303001626),(409,1414163272302936090),(410,1414162721943142426),(436,1035928528602513471),(437,891813343278465159),(438,14362542169),(439,708167594684214036332414230550),(443,16949685320931284633034605010952142854),(444,3468402267056396288026),(453,122407096840658888262115334),(464,14499591248083033849922),(474,8412683686993852907673),(479,12027664488512367419398),(480,1058466323519676623),(481,12027736550504451858438),(487,1040432681274720431),(492,963883583378350214),(493,1035941177416278150),(494,73449401725068866288173190),(495,522474187932762174),(503,86871619870750),(506,35560094461542805492475035386108428350),(507,7969934802676303995028),(509,564567458223832564518112927892),(513,2028466290842674116885172300431366),(515,1026942225505468620),(517,8486321992267675230262),(520,12175256455500821782538),(521,12175328513094859710474),(522,7464189208565672839403260449718338),(533,981897982156300426),(534,1053955576194228362),(535,1053962173263995018),(536,1053962173398212746),(544,14905460158896376586274),(559,26599578134329822517215302),(562,932356187030601873),(568,8080547694432385982598),(573,824239005419749462),(582,14027440272),(583,193520221151264),(586,100949254004974105169363023),(588,1753174),(593,14942268070955837972498),(594,34458149440711615975153682),(595,12470512453668838203410),(596,1058470171944280203),(605,8966135553199758000274),(606,1089988771796639890),(607,1089990970819895442),(614,1058448728716075162),(625,127008023109721),(627,232760536037201896823593369631),(635,1058466873409495179),(649,118761685475475),(653,13577862108420026785896),(657,14564376728),(658,930965367765784113939005112386),(661,1914089222441812010),(663,111829881506892948152139803),(669,40546383056588413589675229915630477458),(670,1094503367748239538),(675,96768768655403),(682,15052993575241854238749),(683,247616118703174372530829410332),(692,2332724719933296820508474810294301),(693,7637780809464249835658),(694,193520221151305),(695,4026990623),(696,1720409),(697,12765628834750780792858),(698,12765628834200420605963),(699,6789108968389117878408),(700,12617969311018801094687),(701,225331384312137681361747558431),(712,194620672491619),(713,194621209362531),(714,194621209395299),(716,3992126065610024573866461055840564608584441889),(717,16242229475),(718,16242262243),(729,134706416484531),(745,1612345298024587305),(748,15638003880),(758,130305953980587),(767,1504258906229694538),(770,423371354281492506),(771,130307833036972),(781,8929066404873044705419),(782,15089887045796214808610),(790,12483739711),(796,53199082463666751790989448),(802,1675403390463148084),(805,134706416484532),(814,129204428857483),(820,1058472916629209118),(822,27506309356490795795062810),(823,28991799358),(824,14351864145614343323654),(825,1035945575932575878),(826,14499438098204019736582),(827,842273747109200027),(828,193138595101796551330933850118),(829,14315123789751604543522),(830,2312442300355490579888528234397714),(831,14942159955973048975366),(832,990912328638914707),(833,15089733908562725388294),(834,15089887040847405711394),(835,12282380345),(836,3449143),(837,3837283089390395326496),(838,3514655),(839,3547451),(840,63777513390136),(843,8929061901823173083271),(844,3318031),(846,3514641),(847,1040449725382910154),(851,1094503917571096746),(852,3514653),(853,102816485294234),(854,4624869758730649340069411061637257),(857,3547423),(858,14499591230488700059682),(859,12212194965348715659298),(860,14794739135668052885538),(861,3187043),(862,3187015),(863,819754099772031033),(864,3186983),(867,129207784661197),(868,65289816507440175504367752),(871,968376736504078470),(872,1364647868610920486),(873,1053962173465305226),(874,2744623),(875,3547439),(876,282280554095039643588122443794),(878,846779546028187787),(879,120406858768467),(880,3219787),(881,3383607),(883,56523739179598271608832063),(884,6899870505322054467647),(886,3547447),(887,3383611),(888,423371354281426970),(889,1058466873409659027),(890,247614002861602096447494873094),(891,6715326463252474626078),(892,13208332681418425950255),(893,247606446115881701997610811420),(895,80273610948675),(898,842273747377635483),(899,66196621548098795808571526),(900,3547457),(901,14647165200672710262850),(902,2028448957264014187361744988487686),(903,14497275975),(904,3318091),(905,14942313105852063088706),(906,15052993570294320398402),(907,3318099),(909,80273610948709),(910,15052930516600733884422),(911,3187019),(912,711649014735487006),(913,18740564079054366466899994),(914,1035908187906162790),(916,116560246309013),(919,124807925784691),(920,3514703),(921,3187027),(922,1089951383434608754),(923,3724368744495445259213762556098501381221564482),(924,129206576603275),(925,515045625596097268704669745178),(926,197367639392326),(927,8634058125025498710151),(928,3514711),(930,3383643),(931,3416411),(934,3514715),(935,7674768884197953249416),(936,1630361895557636173),(937,702641815480746012),(941,468424944083402784),(942,1053922586415644778),(944,15705358563),(945,1026940026280861894),(948,1693410638590050357),(949,114363102224523),(950,127008895590607),(951,10604380193),(952,8670987639222433071242),(953,127008761110703),(954,3416427),(955,7933036814229268979851),(956,3481963),(957,8634116660276856479882),(958,842270998598623371),(961,16443400371),(963,269902968788159846498022473777),(964,8966104026902922125513),(965,423386747645657120),(966,1103514963975757970),(967,1878064824006098994),(968,284758551601733291994249576486),(969,3449203),(972,6899906538517657018431),(974,10551929453568162258970),(976,4280113051144815247392),(977,134706416509108),(979,175925618925600),(981,70730646931628243549544618),(982,396364600662482975),(983,7896044177063005339680),(984,7859258829188887683219),(985,1053944579131490442),(986,27918057534),(987,8707921672962785788108),(988,10551947470165694996502),(989,34760417753075723381891134),(990,1026919683100868776),(995,11806195462790361382941),(1002,963857191340261423),(1012,684627416971264024),(1017,58639839069354975732777094),(1019,193528609767455),(1028,8633918497494601515146),(1043,1053958323832209555),(1044,918845935957803149),(1057,55617229250801190030164104),(1058,170427993702438),(1060,819735405792378934),(1062,837749804301860922),(1064,21542715454),(1065,12349530151),(1067,927821796849270862),(1068,930965367765838141739759968290),(1069,963869287847886934),(1071,981864992377716826),(1073,1099011915513651410),(1075,120410483581133),(1077,10738720795),(1079,71032915316044996990574763),(1087,522474187530043440),(1096,202317119479825),(1106,117660227149882),(1155,1094495120471548102),(1156,1639370194860736556),(1157,1026942225639678146),(1158,11678122033),(1159,1094495670428688586),(1160,1504246261309063238),(1161,183623744045126),(1163,196819561537571),(1164,1040440377856114857),(1165,129207314800721),(1166,13893189833),(1167,118761685901513),(1168,14430101705),(1169,3383655),(1170,126454038577241),(1171,423372453860212768),(1172,133605831123122),(1173,113813212446865),(1174,1950155949591691296),(1175,68916852360329179038236826),(1176,3449209),(1177,50583441104958),(1178,1026942225505468625),(1179,1612413472376422503),(1180,120409073991837),(1181,1094503917638443206),(1182,15638143153),(1183,8412692696941886718105),(1184,12215238719),(1185,3088737),(1186,3800452661533363929113),(1187,13893156945),(1188,193519952723999),(1189,27716730939),(1190,206715971493976),(1191,13208693013371295645766),(1192,27716730942),(1193,3088695),(1194,102816485359786),(1195,34759975017706602023329818),(1196,282280555275775397087943393298),(1197,26599319789814406535397398),(1198,423386748853665824),(1199,3837386686476415598630),(1200,129206576603341),(1202,86871082934302),(1203,96768768680071),(1204,2028448957264014187371642338213922),(1206,522469239727571000),(1207,12483674175),(1208,28723363902),(1209,3481959),(1210,927841588460568607),(1211,1058470720894976171),(1212,1058466873409683663),(1213,262471398731836522570574807046),(1214,1040456873416392902),(1215,932341339932147846),(1216,1026940026482221263),(1217,8412670175645416308881),(1218,32947139713123221101887532),(1219,113260369223761),(1220,51680737886240),(1221,133603012305043),(1222,15704342561),(1223,113813212455110),(1224,599227965676834873488390185106),(1225,463922444034883632),(1226,269902968788123804504984715298),(1227,8966158066798841749651),(1228,129205167055014),(1229,1058448729051619463),(1230,91277699689437103546294314),(1231,1657373596508954672),(1232,133603213639863),(1233,8523422685585540047020),(1234,104575551798932480008347677),(1235,1094478076094898346),(1236,10671570977),(1237,28413114347620815381717014),(1238,1094478076094701715),(1239,13960339527),(1240,1302555),(1241,792347517355601882278124781600),(1242,8670739917045080899614),(1243,15200540499086269612064),(1244,1044962120431952007),(1245,8965991420966902775942),(1246,2089335797133173826439968242941962),(1247,8412701699742960730266),(1248,1026942225639629000),(1249,14430118089),(1250,1950092726666346534),(1251,2629947),(1252,1044962122311065775),(1253,102816283861146),(1254,1044962122311327951),(1255,963850593868234838),(1256,7933005263191407755400),(1257,6752269527285920596104),(1259,3514721),(1260,2892097),(1261,3481935),(1262,707150362641645626),(1263,968374537145278527),(1265,3416379),(1266,28186492990),(1267,120410416455834),(1268,3481903),(1269,120410080518298),(1270,878304192523108507),(1271,2170465435547780508135207559380998),(1272,14765744323),(1273,11437499272096421175334),(1274,199018786103370),(1275,10588710352276196474902),(1276,3449175),(1277,2810143),(1278,1906764406486890646808698917437462),(1279,3383639),(1280,9003105606939157643476),(1281,2547999),(1282,963865983741968409),(1283,12064621012759039246370),(1284,96768768688167),(1285,127005875388591),(1286,1026942225773822146),(1287,117659958714422),(1288,2892119),(1289,14315123807345938333762),(1290,12215107647),(1291,134155184078957),(1292,133606032556210),(1293,16309330098),(1294,103366643826827),(1295,125908511481958),(1297,14698373279),(1298,129207784546474),(1300,873798942822842502),(1301,842260551895662682),(1302,8670811988390934077609),(1303,12550660235),(1304,1761475),(1305,12765561280205473407007),(1306,1062978718233223343),(1307,1094504467595583658),(1308,120407261962387),(1309,127005875372207),(1310,3383631),(1311,3246987288378746650656),(1312,127008023118031),(1313,68916704772863042170486978),(1314,1035945575462789254),(1315,2028466291749516060052333485178886),(1316,927837191353647150),(1317,990912328639307915),(1318,1044962120432017583),(1319,127005875364010),(1320,463922442423967761),(1321,8486484121853924925523),(1323,1089973374874959933),(1324,11678236735),(1325,196819494158374),(1326,118211795869831),(1327,783706608773414958),(1328,968374534997622918),(1329,8966135548799832473746),(1330,968388282987135111),(1331,8633787858466026315806),(1332,8929278060856559296542),(1333,114363102445643),(1334,127005942538375),(1335,1053962173465280650),(1336,125358755668103),(1337,16309330130),(1338,102816149790859),(1339,118211795427475),(1341,102816686727315),(1342,1094503917571219669),(1343,3481969),(1344,104576031414278396255133725),(1346,14295900304),(1347,127007553347719),(1348,1441182670238515217),(1349,11745411121),(1350,6494024117452704669832),(1351,118211460325511),(1352,87421711761561),(1353,12416630957),(1354,968387730479317127),(1355,14497276099),(1356,8486484158686758821927),(1357,3039543),(1358,65289669010057027776749704),(1359,468426044199125048),(1360,15638126793),(1361,102816753819802),(1362,102816149790893),(1363,113260302041135),(1364,11437373169657520209951),(1365,2028404386284037923462673126735878),(1366,2028404384168011861222355525255174),(1367,127008761110663),(1368,1693416687716180024),(1369,3416435),(1370,127005338452103),(1371,977373487780929670),(1372,1040418382992457758),(1373,3837314614587719729177),(1374,123616539322239865447612450),(1375,1035946125889749126),(1376,819742549328969744),(1377,1666447868322136114),(1378,599229175598864247485581377675),(1379,486445940266885152),(1380,8744783628215627874498),(1381,73148498426729119146459270),(1382,1360121175480811558),(1383,129207784136843),(1384,129207314800838),(1385,3506207),(1386,3948026603128125538351),(1387,1441185969310400544),(1388,11437499272096421175318),(1389,1094498968963571890),(1390,27586958531725566733702461551460960173513735553030),(1391,129205167063215),(1393,8412683683694915035271),(1394,163425616307353245215308726278),(1395,8412701701392093954202),(1396,3948017612972844769342),(1397,13651108582383788974135),(1398,8412701701392228221122),(1399,1103514961828012178),(1400,810743601982406702),(1401,1089970077414260850),(1402,990912328639144083),(1403,11745443889),(1404,85772108242972),(1405,3468397757407911215133),(1406,12685009069),(1407,11745444009),(1408,11585073225236054728730),(1409,11806704430571552440352),(1410,981886983818403975),(1411,102816485359770),(1412,119856968712281),(1414,14698438810),(1415,810742502202261534),(1416,127248408100490533333819430),(1417,981886983817895994),(1418,1058466323049865370),(1419,8633913996643820191879),(1420,196819494387782),(1421,8966176092744169619654),(1422,1094495120404332698),(1423,3449191),(1424,127008023109834),(1425,118211594215559),(1426,1094495120404078731),(1427,936836693155217457),(1428,96768768565387),(1429,118761685573767),(1430,14698143891),(1431,99517681959056),(1432,118211594543239),(1433,12416557208),(1435,127005942538415),(1436,206724628545592),(1437,1914089222441615402),(1438,1695939),(1439,1035929630799093894),(1440,8966153550553756844166),(1441,1035928531555958918),(1442,120960976576539),(1443,133603213631654),(1444,1094477526070542490),(1445,133602676686911),(1446,100617260753031),(1447,3858184104722370473047683692431122950143557650),(1448,1585318751786762257),(1449,133605361385687),(1450,8412683683694915371161),(1451,127008023134343),(1452,8634067138824709456076),(1453,1058466322915647686),(1454,14430126281),(1455,120410617782426),(1456,1094498968359362743),(1457,3468267126628559306774),(1458,101167352160403),(1459,423388948413792288),(1460,127008090284233),(1461,8375664079363223412871),(1462,1089998115900416135),(1463,1950092727538876448),(1464,120410416423051),(1465,12550660243),(1466,8043744286519219970071),(1467,262473514573395310948597170186),(1468,873794544776331398),(1469,10671595665),(1470,564565645462391544464620978314),(1471,127008023134415),(1472,1094490172064940138),(1473,13960339531),(1474,127008761258150),(1475,423370803787333661),(1476,129207784562893),(1477,10671562897),(1478,1058472920723611783),(1479,1099011914909311159),(1480,102815075917981),(1481,102815008792721),(1482,121508585685146),(1484,247606446115877198397983440924),(1485,202317388120143),(1486,1035927981598785670),(1487,193519348686880),(1488,100617126535303),(1489,100059182276637),(1490,100616455282835),(1491,12322906976431257542726),(1492,2068998919981883390543564107759622),(1493,100616656593031),(1494,8671005642625087791238),(1495,14497275987),(1496,9003105611335123452051),(1497,12214255646),(1498,100617193595046),(1499,28454928446),(1500,94904624852840169098043423),(1502,423370803921633306),(1503,6775131975356348764950071230414920),(1504,414374600185864224),(1505,3468267139824309649430),(1506,423388948413792281),(1507,986391685037965469),(1509,15975159621249294188566),(1510,109413756493959),(1511,202317387915311),(1512,13208386729564038815782),(1513,113652751934832970604118089),(1514,1040456873416532166),(1515,118761685901447),(1516,1040455771153162409),(1517,8670996655768946098330),(1518,14429134919),(1519,927827294809628700),(1520,1026942224498704541),(1521,11812593703),(1522,1666456664415027250),(1523,1040455772629491847),(1524,175926021685273),(1525,8966153565948462915718),(1526,118761684885575),(1527,601710194387062244390360170690),(1528,1589804757080735776),(1529,8929066404872709161106),(1530,100617462104217),(1531,127008090284167),(1532,14564376781),(1533,1094504467595583690),(1534,133605831139541),(1535,1044962121573015718),(1536,133605830860978),(1537,133605830877365),(1538,127005942538409),(1539,14698143883),(1540,423386748786556960),(1541,12322848430735546228806),(1542,118761685852295),(1544,133605830910133),(1545,783706608773414975),(1546,102816082665617),(1547,1058449279075721355),(1548,1058466873409249419),(1549,7748434238013682426003),(1550,8929215044004330725581),(1551,101167351947411),(1552,14161272979),(1553,8966176069101918019757),(1554,1094478076094898315),(1556,1094477526137757862),(1557,6973711534709032681518),(1558,8412710713539151020189),(1559,423388947876921376),(1560,423388947809812512),(1561,13651113095329265180691),(1562,87421711761553),(1563,8560329705972183711912),(1564,1089973376687325330),(1565,8671001163217602461900),(1566,1094495670428213395),(1567,202317388111952),(1568,8929070911221921120426),(1569,4280162592940142247998),(1570,13577844094016214917191),(1571,102816619479187),(1572,1302561),(1573,7969817691493806317713),(1574,968389381022015641),(1575,1094498968963309715),(1577,102816082665626),(1578,1094478076094898330),(1579,6494033124652764766344),(1580,986391133470056605),(1581,129207314809039),(1582,1062970472500002995),(1583,71032804635587153480974530),(1584,12416606375),(1585,995415378108162204),(1586,13893156939),(1587,8486475169637231820934),(1589,1842027226665984034),(1590,986399381686542483),(1591,569517707961641409315949715604),(1592,6973711533054328791094),(1593,8412701696994047139994),(1594,14430027865),(1595,282281462486693980868073472032),(1596,8523328107792261324935),(1597,14429085767),(1598,8523413693231168536710),(1599,127007083249801),(1600,133602945056915),(1601,133605160050835),(1602,129206509478033),(1603,86441553801713007995387935),(1604,851282596369686674),(1605,1094477525197996179),(1606,1338782651207984607975840436797446),(1607,1666430276136091730),(1608,1094478076094660755),(1610,1094503917571063974),(1611,13208332681419164295238),(1612,32039412254177977467813894),(1613,127007486197895),(1614,13355924648406880313355),(1615,1040455772629557383),(1616,1044962121035997319),(1617,120960977551507),(1618,1089990971155439762),(1619,127008090284239),(1620,1040449725315375251),(1621,1044962122311000233),(1622,1094503917638443174),(1623,70730646931632093517660294),(1624,71032730812578761746538634),(1625,8117409653533988520083),(1626,8486466158037581258886),(1627,463919144828715033),(1628,1040428282691272873),(1629,103366643761299),(1630,69823878752919380542677186),(1631,842273747377545351),(1632,102816753819818),(1633,8634062630277010899082),(1634,12550660253),(1635,127008760987814),(1636,8929066404873380405418),(1637,837765749569536138),(1638,129207784399021),(1639,129207784300717),(1640,517963990765379610),(1641,810743601982406719),(1642,56523923687580201645129758),(1643,819754099772031039),(1644,100066027626524),(1645,1491007),(1646,1058470170803527855),(1647,127005405601927),(1648,247613398103517356856889974818),(1649,129758144512139),(1650,846779546028318867),(1651,202317388111920),(1652,202317388111919),(1653,7969898751338826858641),(1654,7490215850328657715346),(1655,50583440908313),(1656,8043492043707663343646),(1657,981870490338172944),(1658,990912328639144093),(1659,15638143161),(1660,13355929156955920621615),(1661,1094503917571219657),(1662,233651523108934),(1663,8486344547653704114310),(1664,7158165463547801387146),(1665,1026919682631098536),(1666,129207314800841),(1667,133056342933609),(1668,68915929865478614002499718),(1669,828762948696924295),(1670,1058472370632253579),(1671,1597526),(1672,13355924648408021327914),(1674,13651113095330339184727),(1675,124806650757288),(1676,8412557571359201657000),(1677,1026919682631073959),(1678,8412526040113757872262),(1679,65893947393870761792094364),(1680,206715971493944),(1681,1099011914909573335),(1682,990912328102273181),(1683,927840490828922958),(1684,247613398287984797593985490978),(1685,8486430115490425069607),(1686,102266259095598),(1687,3367551376800435427685103380448792050972033058),(1688,68915671629080378624761991),(1689,981870484633411611),(1690,8486484121854260568154),(1691,963870386016215063),(1692,8633913996085943459883),(1693,6862873393145009618976),(1694,8043483057952845250653),(1695,711654509138894875),(1696,6862891406993494630427),(1697,1035926881885814886),(1698,1053929183887835183),(1699,1558295504352665629),(1700,3468267135425726201894),(1701,1089957980906864687),(1702,1094500068475199642),(1703,11437373169657520111647),(1704,129205167055017),(1705,91268593016903),(1706,1441185969645936672),(1707,8412557571909225906311),(1708,1294399),(1709,101716705263788),(1710,7674629255567074533516),(1711,1099011913835569335),(1712,118761685672083),(1713,6936696433977169379421),(1714,3383358),(1715,34088618950688),(1716,10884029392041627942946),(1717,1855517135364096048),(1719,1094495670428459155),(1720,67133518563449852033142546417290903586),(1721,6126025544605040431963892701560870),(1723,14942159963120948469778),(1725,35365286531785604236451874),(1726,7896026205551489368087),(1727,2028404384168122559704495900844050),(1728,73450914551752541345202310),(1729,581900735574761486513669161099),(1730,13651108587333000773682),(1731,8966135550998922846367),(1732,1396146124410445865),(1733,269902968788123807254300688418),(1734,1094503917570941109),(1735,102816485187731),(1736,13873626945170107203636),(1737,34760565381074806249078826),(1738,10847144907794660253719),(1739,4482947375374922190413203466494088),(1740,100066027577372),(1742,927827288299659292),(1743,1540348726613663766),(1744,51681207656487),(1745,96218878656657),(1747,13825605713),(1748,101716571005094),(1749,12215058489),(1750,711652309847171095),(1751,95667712679960),(1752,423372453860204576),(1753,1089950282311655455),(1754,564566551012904980684949651611),(1755,123616354679158742280585245),(1756,15369650290),(1757,100065222270992),(1758,95663485018175),(1760,8412557569709464420506),(1761,65889888668765151050661916),(1762,11806195461140892614685),(1763,29231147898225489307122972153248125339213305741341),(1764,927843788423381039),(1765,927843781712404511),(1766,8043708243427744768027),(1767,25233760344),(1769,12282282041),(1771,15571148995),(1772,7674768860558251925640),(1773,3468397755758845100058),(1774,846779545893945483),(1776,8117346603139205382289),(1777,981871590655615111),(1779,8080601748622762098766),(1780,6863008500583537827867),(1781,66498483964537087903039633),(1783,6789217058629136621704),(1784,8080601732130087682126),(1786,1035941177416278155),(1787,1094503914618151085),(1788,118477903405421912725274630),(1789,133602945179801),(1790,720655664368648241),(1791,51680737878048),(1792,7674566196924947456136),(1793,4243174508307478405146),(1794,10470162465),(1795,8634098644228005576842),(1796,206715166056503),(1797,14942159960921925107718),(1798,6973711525362110013470),(1799,113261912113209),(1800,117658213883932),(1801,810742502202245148),(1803,113260167282721),(1804,423372453793103901),(1805,539769061058762446553242501160),(1807,156546505898354161178027518096747805097990),(1809,12765628834200219279389),(1810,101167352135719),(1811,1026919682966642856),(1812,856725236208822013031818412063),(1813,108203104088588605979025455),(1814,13872987473606244515896),(1815,10604445729),(1816,73450656238788712510881960),(1817,981883686357368922),(1818,113259898937422),(1820,102264782659642),(1821,12987435652983955357728),(1822,1035911484024758359),(1823,846779545692659869),(1826,8486470663288825249975),(1827,1040456322922463399),(1828,128106997792936),(1829,127008761372879),(1830,1058466322848514192),(1831,119310770569368),(1832,127008962789574),(1833,1058470170803527819),(1835,463922444571754552),(1837,1035937327380496551),(1838,71032730817082911062605962),(1839,1040455771018895529),(1840,71032730740514567887077510),(1841,544759813611972031365770264710),(1842,963872585039945786),(1843,8523269561548874596490),(1844,8486466158036507517062),(1845,1035914782559297553),(1846,7158178974346951868550),(1847,487301631484064890391735115939970007236679),(1848,7932942225442484772927),(1849,11584825526706189361181),(1850,14429134931),(1851,13577839586018541125680),(1853,963869287847886937),(1854,196823789396038),(1856,8412557569709665771688),(1857,463919143285162009),(1858,564566854535812134930235277466),(1861,102264782405665),(1862,1089987120784138406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x545b285990611 0x3a32349c16902c2 0x166428085711906 0x1a4c18683211cae) (w 0x172c4f28b1f07ea 0x38bc04b876f002a 0x7ac0f7816902c2 0x540068161012e)) (q (w 0x5a40248369021a 0x46c04b410d8002 0x60c3f141619892 0xfec0a943f582fe) (w 0xb340dd82e305ca 0x340088169060e 0x14ea171c0971c5e 0x18f41718309126e))) (q (q (w 0x141c72b83df061a 0x38bc00681690932 0x279458f85cb012e 0xdf4302882c85c7) (w 0xc34183829d02ee 0x9ec50485ba87f7 0x160c27e86170766 0xb8c1fd8e570a02)) (q (w 0x25444f28785163e 0x25c08e81ef0b96 0x11c02681611892 0x2adc075416181ee) (w 0x312400042e381de 0x14ee0bb872087f7 0x395a2ccc097022e 0x2ac2b881ef0d0e)))) (q (q (q (w 0x5841fd853b0152 0x40248369021a 0x43604d86708093 0x9140d4801b1c15) (w 0x15bc37883190636 0x5861a68b631c32 0x120426182d119c1 0xe145b38ddb0c0a)) (q (w 0x386407f8afb1a8e 0x2544380834d0aa2 0x3fe1b189710e9a 0x1a12168c09d12b1) (w 0x39d429943698696 0xfee4b8874d16ce 0x2a222ddc9af0285 0x319a349c36710a2))) (q (q (w 0x1a6e25f83a709a2 0x1a860cd819d0c51 0x68a352c49b1b09 0x8cc1a285f70732) (w 0x1a6c55f40cb8196 0x1ac605683068d37 0x15c23acc34d0665 0x27c473047c98156)) (q (w 0x1c1e09387068fa3 0x214605480ab0c75 0x166604b811b0b31 0x344248ac17f0ea5) (w 0x5dc41d49378b1e 0x25ae1868e2492c7 0x3a024eac49f1c3d 0x278613b8279040a))))) (q (q (q (q (w 0x1c52e84bf1661 0xb1425b863a9413 0x4ac16088089443 0x340968ac4944f) (w 0x29e620f854094ab 0x118e1cb839908c5 0x2f52541cb2d1451 0x29e45ac4a899ca2)) (q (w 0x2ade143861294f3 0x2952562cbd91809 0x36b46be4ae1884a 0x25a62fe896895f7) (w 0x331a00bc065002d 0x2a1c032c19f0356 0x1a02585ca87034a 0x8c45ce46818972))) (q (q (w 0xe6c00a8a62965b 0x5ec37b4b35873a 0x20cc574883e8def 0x4242994b59906e) (w 0x4241fd4b9782f6 0x2eee0c287d687f7 0x20da5e4c09b0db1 0x5dc41f4bd582ee)) (q (w 0x20dc0b5881897b3 0x309e5c587cc981f 0x30ea628ce8b030a 0x61c0b24c3b8b52) (w 0x31a62498ae898cf 0xa962498a730549 0x324e0b3814102c9 0x234a5cbcb9716b1)))) (q (q (q (w 0x26944104d1388ee 0x1d1c0bd836315d2 0x2ebc0bd83630f6a 0x35d61e68ae29adb) (w 0x59c09b8df509f9 0x35f65e287f49af3 0x5ec3fc8b091789 0x20540bf80fe978b)) (q (w 0x2354459885511a6 0x275c71d40ff82f6 0xd8c6184d8592e2 0x20626cdc17b01fe) (w 0x366c6b68da582fe 0x351c40a40ff81fe 0x152c07f4d4791a6 0x5ec5488e3a81ff))) (q (q (w 0x275c29980f71352 0x152c3da89710e8e 0x124c07f817b06c6 0x51c5dd4d6d89f6) (w 0x270c1f88c2f13a2 0x2f845aa8477030e 0x35b447688d3178a 0xd8c2a580ff0aca)) (q (w 0xd8c5cb40ff82f6 0xd8c3da8747175e 0x51e07f854b02f6 0x51c4698bd51861) (w 0x5ec1b1854b01fe 0x5ec4fb815e81ff 0x270e05a80ec828f 0x5845b1809b0c09)))))) (q (q (q (q (q (w 0x5860bd834d06c6 0x2ca4e8c66317dd 0x34fc1b187b50e8e 0x2ff42b340b382f6) (w 0x27de5f7859708a6 0x35e25aac3a518c5 0x27dc5aa83291906 0x34cc0b04b9781fe)) (q (w 0x23ac42e8819106e 0x152c5cb80b31176 0xd8c1fd40b39926 0x11dc419416182f6) (w 0xd8c617816107f7 0x152c618416182f6 0x584469817b06c6 0x185a059c0b30a96))) (q (q (w 0x172c2878b9b0f0e 0x207c2b684771266 0x26946a3881b1022 0x25c43aa87850e9a) (w 0x36940bd836312a2 0x124c26985670866 0x176c2a589d109f6 0x258a0b0c0ff0166)) (q (w 0xe0a2b6cbe11926 0x31240594787850e 0x1974571853a972f 0xa1c58c8d2d0766) (w 0x2c7c30b858d04f6 0x27942e587b70f0a 0x5dc1fd866312a2 0x38bc0f780371386)))) (q (q (q (w 0x5a41b18b970ede 0x15b44e883a90aca 0x3fc05981610652 0x6fc01640b382f6) (w 0x223c67787f481ff 0x29cc63488fa82c3 0x24cc70b456d91ae 0xd8c2a5817b16ce)) (q (w 0x35f24a8c0b30a02 0x29ce0bd85011266 0x29cc49f893311ad 0x2cc1b1854b0a02) (w 0x34b2059c9510aca 0x36ac1c44951949a 0xe6c32f8632949b 0x2ce0598a73873a))) (q (q (w 0x2cae5a38b2b1681 0x1f2a5cbc3671aa9 0x1ef25ddc7dd0392 0xf725e2c2bd044e) (w 0x38d40b043dd8dba 0xd0c5e2834082c3 0x2d9c73a8ae8978b 0x5ec45188af18c7)) (q (w 0x324e4dd880898d3 0x33be02a80590479 0x6826a3c1e7168d 0x269c62a804d022e) (w 0x5dc628882c9aab 0x34260048d0898a3 0x26e26b6c1131521 0x7942e34d7987ae))))) (q (q (q (q (w 0x68419f4d7d87ae 0x1b741ee89bb022e 0x46c08b885687bb 0x36b6143875a9b37) (w 0x34ea6dfc2310341 0x2bdc4c44d3b9d16 0x111c51a4af782f6 0x136427d4dd188a6)) (q (w 0xc545884dd589a6 0x1b462c686d09623 0x134e26984df1abd 0x137e0c183131781) (w 0x31a6316817f18d1 0x31a440785650769 0x152c5748d3b0926 0x18b445188af1156))) (q (q (w 0x371a1dac0b3114e 0xa3428785150e12 0x1d6c05b875f0516 0x152c21985cb091e) (w 0x227c45488a31096 0x27dc456880f02fe 0x159a634c17b0166 0xed46348d3b9baa)) (q (w 0x2cc44483150c5a 0x371e16e86fa98d3 0x1c2449883851c5a 0x1d7c3ab828b051a) (w 0x31442e5848f0eb6 0x212c2a589d1115a 0x18b41da88a91146 0x4ec0598889062a)))) (q (q (q (w 0x15b447643b598d2 0x1d1c0678b4e8adb 0x2d8c6ed83e50a1e 0x5ec6178b670f6a) (w 0x385c4c38c2e8c5b 0x2f025a7c17b02c2 0x8446884c69862a 0x18cc3bc858d15ee)) (q (w 0x5ec5748493176e 0x29d466f875c95ef 0x1d7c384838904f6 0x197c4d68af7091e) (w 0x152c63480b90cce 0x15ca57bc17b062a 0x152c3da874710d6 0x5fc410486b82f6))) (q (q (w 0x2bdc435c16910d6 0x11dc0bf8c2e95ef 0x29d466f8b789bbf 0xe2433389ad04f6) (w 0x2f043af887d0e12 0x206423b817f0b12 0x5ec2a5831515ee 0x26b61da854b169e)) (q (w 0x205441980fd0c59 0x30c2316c8d511a6 0x18b457bc09702f6 0x152c27289ad012e) (w 0x2a045d949ad8c32 0x5fc24787550e8a 0x224c447880d1136 0x318a4d6c54b135a))))))) (q (q (q (q (q (q (w 0x2d3c3164a8182f6 0x18b6272888f1c2e 0xa3c4008b8b0fbd 0xc5423b875b128a) (w 0x2bdc54089010b96 0x143c70d47df82f6 0xe1432d834f0a2a 0xa2c14687091262)) (q (w 0x123c3ad875f0eae 0x206447785cb062a 0x21ac04b475f8fbe 0x159c219875f1b4a) (w 0x26b4316876117fa 0x20323afc54b0c32 0x152c316875f1bbe 0x14c2316c17b0c32))) (q (q (w 0x28f43a28ba718f6 0x102423b848f0eaa 0x336c316474582f6 0x1e9c58887028c5b) (w 0x23642e5888f1a56 0x152c634475f9c1e 0x36b2400c75f0fbf 0x1d7c40088990b96)) (q (w 0x1f8a435c54b1003 0x137c0bf8e051716 0x21ac04b8e1702ae 0x159c6e880b90a96) (w 0xed431689f71baa 0x374469d44df82f6 0xed431684df1282 0x21e46ba83dc89bf)))) (q (q (q (w 0x36120b0c75f02c2 0xa92316c17b0a96 0x5dc7178b590a3e 0xfe45fb42a58a96) (w 0x37fa3afc3dd1af2 0x1d7c05c886b82f6 0xd742a5856d17c2 0x1d7e0bd866317de)) (q (w 0x152c3af8c31111d 0x1d7e0bd84df076a 0x35d41ee87df0171 0x15b45f081610c5a) (w 0x137c2b2835d0ebe 0x18b60bd854b076a 0x18b44498ae91135 0x18cc5f0849302c2))) (q (q (w 0x15942a587610ada 0x197c26f83b506ba 0x200405c41618ebe 0x58460b842b146a) (w 0xd742b2854b0ebe 0x5ec33184df076a 0x15b41528be082c3 0x158c2b2854b17de)) (q (w 0xed40b48b910cc6 0x2d62152c4df02c2 0x1d84319849302ee 0x270c29d456d8a96) (w 0x38bc28f8d75006e 0x15b460b8c3b17c2 0x5a45c8876f054a 0xd742b2865f02c2))))) (q (q (q (q (w 0x28d20b0c4df076a 0x159436e86630856 0x331450a42a586ba 0x5861da84df02c2) (w 0x20fa1bcc17b06f1 0x114c2f843b599e2 0x10ae5fe8567088e 0x152c407817f0e89)) (q (w 0x2cc45788a71146 0x30345b4804888a7 0x254445644df82f6 0x1fbc18e89451782) (w 0x137c28f83f907da 0x114c5f08c5108ee 0x2cc2a588ab1146 0x11ea1fcc17b02c2))) (q (q (w 0x357c3b084b71a8e 0x199c32f8a1d171e 0x5841fc82c309ca 0x16e45f18d2c87f3) (w 0x1d6c491827b050e 0x22b424785cb0eaa 0x10ac4fb858d02fe 0x228c1fc854b101e)) (q (w 0x2da215c17b0166 0x1fbc745831d0b96 0x22b46068d750a02 0x15945f089d10092) (w 0xfe40b0854b0856 0x2ce0bd80b31156 0x2d0205bc5271655 0x37ec18383230012)))) (q (q (q (w 0x159c1d68dd1016e 0x134c1618b5513ee 0x58405983f91bee 0x9c0448aa6816f) (w 0x29645248b471ab6 0x44c0a081451342 0xd741528c551aaa 0xfe40598df7016e)) (q (w 0x57a059ca7302c2 0x5ec27640b782f6 0x5160bd858a8283 0x14d20afc17b0b0d) (w 0x5ec299416182f6 0xfe60bd8530854b 0x1612215c17b0b11 0x5ec278445382f6))) (q (q (w 0x134e0bd84f288f7 0x14da26fc17b09dd 0x5ec4db44ed82f6 0x13c60bd8b6689df) (w 0x2f0a279c17b16a1 0x5ec4b6452782f6 0x14ce0bd866e8a63 0x1ed229ac17b13c9)) (q (w 0x5ec4b8453782f6 0x15b60bd8bb68acb 0x2ef22c2c17b177d 0x5ec5b1458782f6) (w 0x162e0bd8c0a8b13 0x252a316c17b0e6d 0x5ec05c466782f6 0x8e0bd80228173)))))) (q (q (q (q (q (w 0x2692337c17b12b9 0x5ec13f473782f6 0x1d160bd8c4284ff 0x29423adc17b0f41) (w 0x5ec5c3475f82f6 0x1ed60bd8c2e8f43 0x34b21efc17b07bd 0x5ec30247df82f6)) (q (w 0x20060bd89888c0b 0x249a4a2c17b15a9 0x5ec6c9492782f6 0x25460bd8d489297) (w 0x3682273c17b09cd 0x5ec6ed495d82f6 0x1bc60bd86f092db 0x38624b8c17b1c75))) (q (q (w 0x5ec6d8498982f6 0x26b60bd8e02934b 0x395a4dbc17b18ed 0x5ec1b749d182f6) (w 0x27960bd8a9e86df 0x4c24fbc17b1b3d 0x5ec024413182f6 0x1a4e0bd86928093)) (q (w 0x3022000c17b0001 0x5ec3c54a1582f6 0x264e0bd89928f17 0x26aa4fec17b13f9) (w 0x5ec0ba49ab82f6 0x5ee3a6856482eb 0x11ea51ac2750171 0x2bec4154a498e82)))) (q (q (q (w 0x9dc05c4a519a6e 0x29ce03980b894b3 0x20c24fdc9fb09a5 0x27b45864a8180e6) (w 0x2a0654088b493db 0x1ee605b87b91a81 0x17da54fcdb51b81 0x52a56ac2331a3e)) (q (w 0x145c38a4ae980aa 0x27640a245118a22 0x9ec51d80b88a2f 0x185257bc387172e) (w 0x1d543c2842b0886 0x153c2154afb88fa 0x2f840a94b2b88de 0x30e0618682969f))) (q (q (w 0x24225a8c1f304d9 0x2d446974b558436 0x6145c587e096a3 0x5dc42081831006) (w 0x15944eb845296b3 0x242c07a44538a0e 0x242c0494b638296 0x2040a94b6781da)) (q (w 0x2e1e22785f48103 0x2ede0a980e30115 0x24a5dec3151139 0x38e02d814b01c6) (w 0x2bca5dfcd651ad5 0x16cc3354af38642 0x145e23b85168b67 0x161a4d2c3671349))))) (q (q (q (q (w 0xd1c50b4bc18436 0xfcc1f68b5a942f 0x29ec5178d009787 0xb040cf4bef827e) (w 0x3026184830703c2 0x8c457f8c53001d 0x26844c883089817 0x126c1bc4c0d8242)) (q (w 0x30be3a0814286f3 0x32d2618c49b09d9 0x14a61dc23f000a 0x109414c80538ed6) (w 0x8f40288a549887 0x318e54b88b894ab 0x8aa11dca550475 0x126c1524a55824a))) (q (q (w 0xdbc3dc88a6854b 0x1ee64a080b886df 0x1eda4a0c0071871 0x14d2634c5f1088a) (w 0x41405b4c778f26 0x1fd263dc16b00ce 0xa1c3454cb5863a 0x33c61198b02998b)) (q (w 0x267a695ca7f0ad9 0x267e2b68d6714fe 0x170a114c2291b45 0x14da696c1bf0b1a) (w 0x6742f4478f8f1e 0x11742694d3b8332 0x2dbc2994d4189da 0x2cee59d856c96df)))) (q (q (q (w 0x52a018c03113a5 0x1de42b649d3816a 0x11a420b8cbc9a8f 0xb2a65ec98308ce) (w 0x12142154d49815a 0xb4c04d867c9ad7 0x1bb41c282f905fa 0x14cc146828b0e12)) (q (w 0x11dc0a2467d9ace 0x364e39885649b0b 0x2cea6cfc02f0059 0x10242764b3b8812) (w 0x226c6d1c49b1b43 0x21026d2c893111e 0x20cc41b883f1b46 0x130c021870c9b47))) (q (q (w 0x25b439b8a33013a 0x16242b2801b0e9a 0x1ed427883e501f6 0x10d621a84108e1b) (w 0x10400d82171559 0x14dc4f185890666 0x141438a421786c6 0x364c24a43338a06)) (q (w 0x1cde5248564892b 0xd8c3374a498772 0xdc03f8b4e955b 0x2d3e523814080ff) (w 0x11fe23f84831425 0x119c23483ed1381 0x150467685428907 0x35640b587c69383)))))))) (q (q (q (q (q (q (q (w 0x7840244ced82aa 0x2cdc6d8c3091b5b 0x36b60f18dac9b83 0x14da6e8c1671ab1) (w 0x1d042b24dd59ab2 0x17a26efc1411bb7 0x2dd441b45e99a8e 0x359a6a3c14308f6)) (q (w 0x6ac14a4de59ab2 0x303c4d94ded835a 0x14ca4d9cd59114e 0xaa42c34bcb9796) (w 0xe542f188c8981f 0xd246354df38722 0x134c26184a69beb 0x86c4a844a788f6))) (q (q (w 0x19ea261c8b1120a 0x57408283310692 0x149c080830e9bf7 0x1a3c5558dfb0b12) (w 0x8d42fb430f8a66 0x1bc1874235884e 0xe241a5831100d2 0x37ee6b28701070e)) (q (w 0x1d3a6c1c4231b05 0x1584692474f888a 0x33ae0c68cea9bff 0x36124ecc9d91291) (w 0x13543354e039c72 0xd742b08cf50b66 0x382e1ae8e3e89ab 0x20270ac1170291)))) (q (q (q (w 0xad41834081810e 0xa1c52c4e178642 0x16b43354a5984f6 0x10242f44e198b5e) (w 0x13c436f84de9c3b 0x20a236fc53513f2 0x11145c348298896 0x36bc1b38a04888b)) (q (w 0x2e1e1b38564940b 0x387e002812d1cc5 0x340a710c2330be5 0x202a712c1ff1546) (w 0x21cc07b811312ae 0x4a443e8e3786c6 0x281443d818302ce 0x21cc09f80750fd6))) (q (q (w 0x36f471b47eb86c6 0x202c0bf8c0d10f6 0x21cc094811310fa 0x221c3f5816706c6) (w 0x30ac4bb89a68fd7 0x79c01581db0ec2 0x12ec52f8b47060e 0x59c09481250242)) (q (w 0x21cc3f582c313be 0x9cc438887906c6 0x21ce1b387eb86ca 0x21e61b2815704e5) (w 0x1223ccc7991331 0xb847184977949e 0x2504665830b040a 0x15ac5bc81e104ee))))) (q (q (q (q (w 0x2cf4088810f022a 0x14734494182ce 0x4fc2b58b3714bf 0x5940b389410326) (w 0x37022b5c3631156 0x342a2b5c56b00ea 0x78413c813f067a 0x4840898b790326)) (q (w 0x59c0b2856b145e 0x21cc1398b3d10f2 0x2ca404382988327 0x19b44ef8e648ad7) (w 0x11c440788a70152 0xd8c0f086e9033e 0x2e945bc447181ee 0x30ec21181368dd3))) (q (q (w 0x1ba400382790cee 0x5940b4840108e2 0x1ba41e98b3d02ce 0x5940b4840108e2) (w 0x2de2374cb3d02ce 0x1ba45438a0b0152 0xa44043846708d2 0x5942b581891716)) (q (w 0x19ca374cb3d02ce 0x11c4054840113be 0x9dc0f181e1033e 0x5a40c4856b0dd2) (w 0x64c0b38b8b02ca 0x21e44398273167a 0x48465f8b788313 0x21e41b188a3116a)))) (q (q (q (w 0x59c0c4827310e6 0x228c1398a2f04e6 0x35620c4c3630312 0x11aa0c4c18902aa) (w 0x396c2344193931e 0x1ba6249814088e3 0x21ce1e884b709fd 0xb0c4c58e250615)) (q (w 0x2ac62a8b4904aa 0xac5a348799abe 0x14fc3308c549283 0x10bc3b08b610c6a) (w 0x345a29fc0050586 0x26842f78cc11bee 0x17be161830b03b6 0x176c2f781a70c69))) (q (q (w 0x79c0c9846b0a7e 0x14fe4a082c30616 0x8445c786d11599 0x349a2f7ccc105da) (w 0x6242e585ef1bee 0x76c0df89a111b2 0x2d1c0f381e10172 0x1ea22f7c1890a7e)) (q (w 0x172c32b8211138a 0x18d431e8661134e 0x2e446c85ef0ec2 0x2d1c0df81e103ce) (w 0x6244d0830d0a7e 0x25cc2b6453f8586 0x1b4629f80488bdf 0x215c6128347177d)))))) (q (q (q (q (q (w 0x2e3c6af8597104e 0x282c05c8287061a 0x3092413c1890586 0x5ac6b3498f8cc2) (w 0x366c09088151066 0x2e414388b51926 0x215c0c482c31416 0x98c51b49c58a7e)) (q (w 0x263c4e2822d1846 0x1b4441382ed1a3a 0x235c29f830d03fe 0x1b465a382c3060e) (w 0x209e186834716dd 0x38944c7cd171431 0x7fc1618b4904aa 0x198431a425585d2))) (q (q (w 0x1df459f49c58586 0x11ac4e285bf1a2e 0x7fc1748255009e 0xb0c612830b060e) (w 0x69433088789433 0x29ba59fca190b52 0x308c0958b410b7e 0x345c59f8c5519ca)) (q (w 0x16a40d2887905da 0xc2c18381ff1432 0x21440cf42ed8586 0x2d844e2839b18aa) (w 0x2864161830b05da 0x6941cd8b6085db 0xbb436848798342 0x95462a42ed8a7e)))) (q (q (q (w 0x95616183070616 0x332229fc55d1839 0x96430381b7836e 0x181e4988e088abb) (w 0x57a368c2431afd 0x141c0a249c58a0e 0xc1670f83049433 0x24ba513c00d144d)) (q (w 0xee4374492f874e 0x234017818e967f 0x263c681418f811e 0x12cc7238760931f) (w 0x99c04b4b4195b6 0x30763d380b8974b 0x2f1a615c1db08e1 0x1fac05c4bc786ba))) (q (q (w 0xc7e092831e8fd7 0x26725b2c32116c9 0x1c67f499d86e2 0x292e5258a789877) (w 0x1f1a53cc3a51ae9 0xd9c56647c786c6 0x24be1d7892e98ab 0x2622373c6e71ab1)) (q (w 0xd8c4d5498986c6 0x324e1cb8e849357 0x34220a3c373028d 0x66411141bd837a) (w 0xdce1b184e68447 0x38a273c1251815 0x13946a340e3831a 0x27561c989d49817))))) (q (q (q (q (w 0x31ea124c24916a9 0xdd42b44b5586ce 0x15a61b1870c86eb 0x360a386c3a914f1) (w 0x4844c84a798022 0x31ee1b38cc49323 0x345a65fc3c90761 0x3922662c35b06ae)) (q (w 0xf544dc8cdf0412 0x332618a882a9373 0xd3c01f801d013d 0xe143ce8d4f1552) (w 0x27e38486b30dda 0x119a665c95d1a9d 0x358a564c91d1592 0x33fe27683f901ee))) (q (q (w 0x54a684c0730431 0x4ce09c8133008e 0xf72685c31d0fdd 0x82465c4d1786ba) (w 0x4244514cab9956 0x368265cc83311a6 0xb1c31d4d1d8212 0x7f45da4d47896e)) (q (w 0x5a40a78096976b 0x358e147899e9abf 0x15a26bac3151111 0x275c2b245698aa2) (w 0x1f0a4b8c9711aff 0x24fc4e147c3851e 0x28b41028c289b07 0x38d47414a2d83aa)))) (q (q (q (w 0x210a614c8d90fea 0x387409a48438322 0x53209ac833106e 0xee40a041338266) (w 0x151414f85489b7b 0x37de3aa842a853f 0x387644c80d91079 0x244421b83910c59)) (q (w 0x36145088dbc886f 0x36f648689269423 0x4f270fc31d0fc9 0x2d4c24c413d87ca) (w 0x2c3a1f2c5010a0e 0x242718c2910526 0x2d465980ed1216 0x25c66a88311076))) (q (q (w 0x5a471780351c62 0x2f9c41e4cd58366 0x1dd441985e514d2 0x9cc2ce85371676) (w 0x2d470a4e35907e 0x1bec53485d29c2b 0x38d466385fd107a 0x20fc41c88250b3a)) (q (w 0x1d844dc813494d3 0xe0c5348c110b1a 0x15b46b289730e02 0x3ac18683211056) (w 0x9cc19f821104de 0x20dc13d82cf0652 0x4d417080ea826b 0x4ec08f81170e42))))))) (q (q (q (q (q (q (w 0x4d670680bb0dba 0x2ec09a8aa301d5 0x26d466080ea826b 0x1fc09a832904ca) (w 0x2ec70688311076 0xc3428089e480ff 0x20f407580ed0b96 0x363c390802f19be)) (q (w 0x1fc05d86dd04e6 0xbc62b407f9c1a 0x2c3c6728721026b 0x383436e807f1c62) (w 0x5a47178cd5012e 0x12dc439853c80ff 0x2b5c44d4273858a 0x14f603a8d58859f))) (q (q (w 0x21ce1dc858f1631 0xbae07982eb01d9 0x26d607e8d3f101d 0x2052534cd33114e) (w 0x86c46d4ad7869a 0x335610d86f09983 0xb3405480a50295 0x34ce6f4889299cb)) (q (w 0x23ba69fc2870c29 0x37a647888df10e6 0xa5e12e808b052d 0x203a706ce6f0b6d) (w 0x38d61b1853d1342 0x2faa71bc34d0de1 0x3345244beb800e 0x38fe18e87e29c77)))) (q (q (q (w 0x17ec720c3e30e29 0x163c30884cb1632 0x7444e885cb1a42 0x84635867b0d82) (w 0x1bb44f98ad90692 0x14d458f89310a66 0xa2c1b28d650f0a 0x7cc2dc44cb851a)) (q (w 0x165c4284e4383f6 0x12ac28e84fa9c8f 0xf2c67d84fc8957 0x39460bf87e29c93) (w 0x3956457858f1159 0x19ba205c40b1135 0x86c4ce4e578a0e 0xf045e183b09cb3))) (q (q (w 0xd141168e248783 0x29f467d83b09cc3 0x5a40b28e2e94fb 0x30ae0f08c2a99f7) (w 0x126c731c10909d9 0x34ae69586169ccb 0x359a734c45905d9 0x2784551811f02fa)) (q (w 0x39be13b827b061a 0xbb414f833d0605 0x39d60f0827908b2 0x288c0c48e6f1aad) (w 0x11640f08279044e 0x359c1868e749cdf 0x20ec4a581730802 0x1f6c47f88f711f6))))) (q (q (q (q (w 0x9e41088a230312 0x327c0f0827704f6 0x1164176899b0b3a 0x1adc208499b9cde) (w 0x1ade2d2843904a2 0x163c5a88351103d 0x7cc35b85e50b42 0x1b5c4a88043032e)) (q (w 0x6242b687790a66 0x10ec03e4e6f85ae 0x7e421a84110fba 0x1a0c4f787271c86) (w 0x189431485a7093e 0x178410e833f053a 0x25cc73781990422 0xb5c29b8ab30ada))) (q (q (w 0x62449383471ace 0x1f60be8d4b0722 0x27bc19f849f191d 0x163c4a58e430422) (w 0x14dc559856d12e6 0x359c16b8e6b03f3 0x20ba10ec927068e 0x1f7210ec21d00c2)) (q (w 0x352c10e87cf03f2 0xd1c6b382d70faa 0x5f403e89f5124e 0x14a408f81290faa) (w 0x1f60c4856d0ef2 0xe545a881f91a95 0x17a412187d50b4a 0xd0c108823d0bce)))) (q (q (q (w 0x359c49382d7068e 0x14cc36b80b905e2 0x1dbc2b687791a76 0x1f414f81670802) (w 0x2e1c34e801905e2 0x266c05c859d193e 0xa1c22c82ed0312 0x11640c4899b0172)) (q (w 0x266c05c8a231a8a 0x124203ec4590312 0x2e342cd86c71a0a 0xbb403e842308ce) (w 0x19dc2fb407d88b2 0x2b4414f859b0056 0x11641768423171a 0xc344f08c1c83f3))) (q (q (w 0x25c1858309056a 0x288c2358d250056 0x11640c485330e12 0xc9a10ec00b141a) (w 0xc24017820b056a 0x395a14fc02d0616 0x10d622c818919f6 0x2e433585f91a7d)) (q (w 0xa7c00481e106b6 0x126421a8bab1c2e 0x6246b2878508da 0x78460e429f88b2) (w 0xbc078802d061a 0x33d404b866f06da 0xa7c3c684db09c2 0x14cc384846d1446)))))) (q (q (q (q (q (w 0x260c22c818905da 0xa7e0058489141a 0x122414f84610439 0x5dc73d866e843b) (w 0x6ec0da81b91076 0x11b45118189043a 0x1344076421d88b2 0x11a41868bcc853f)) (q (w 0x14003807d043a 0x95c13c8c1c886b 0x359c13d818f00ba 0x87421a8a23012e) (w 0x14cc384853f000a 0x116417680070312 0x24e412c84d4831f 0x1c0fc818f178e))) (q (q (w 0x30ac22c82ed0a7e 0x7e42ce8c9f043a 0x1f422c82ed000e 0x268a03ec007000a) (w 0x16ac14481b1041a 0x23820c7cca1150e 0x168447588fd1a2a 0x141c0a041f98b4e)) (q (w 0x12441d48d18843b 0x63c2cd8307199a 0x10bc234845905da 0x2f34235807d0326) (w 0x6d46ab418f800a 0xc2a0c7c18f0362 0x64e0f089e1056a 0xa260b481650edd)))) (q (q (q (w 0x11640c482871ace 0x89c0da829a856b 0x78413c819304ee 0x64c15a80b88327) (w 0x11640c4818f061a 0x20dc352883e831f 0x28644724193907a 0xad64868d668537)) (q (w 0x1e2c24087130881 0x1fc42a689a519d2 0x10f474187f90fce 0x35943c2866f09e2) (w 0x62429b8ab303f2 0xdb467d807d08b2 0x1ffc18e878a8753 0x62467d836d0752))) (q (q (w 0x11640c480b908b2 0x137465f43a99cd2 0xc4625802d17f2 0xa5c14a81b503fa) (w 0xa5e005802f0122 0x9ec1c4830d1aad 0x11640c485330e12 0xea40c7829702d2)) (q (w 0x94e1298d1e885f 0x94c14a81b5085d 0x9ec493834708ce 0x2e2c22c818900fa) (w 0x63c14b818d02d2 0x20a423342538752 0x98412b8342852b 0x378c129808d052a))))) (q (q (q (q (w 0x2e2c03e8297031a 0x94e1d4818f005e 0xa6c130c2871325 0x7ba14acb8713ae) (w 0x34fa14bc2871326 0xa5c14a429b84a2 0xea45c5825308da 0x11640c480b9031e)) (q (w 0x33ec1b6866e84a7 0x31e422c818908da 0x94c543818f04a6 0x359c1868d0084a7) (w 0x14003800b19f6 0x94c0f0827704f6 0xc0a14ac4590312 0xc0e7138d190642))) (q (q (w 0x23fc4768e7b0285 0xecc18181bb11c6 0xa540178b47005a 0x9dc60a85650e82) (w 0x94c0f08279055e 0x63c03e84590312 0x94e0038696831f 0x2b8c4c1874f14c9)) (q (w 0x258c01783d30016 0xa5652e816902ca 0x202181c3211bdd 0x260c05e80ed09b2) (w 0x315c02c825b0116 0xea61e485208643 0xc4625802d017a 0xc0c190800903b6)))) (q (q (q (w 0xa540b2809712c6 0x2c0b48289005e 0x76e26b829e8063 0xffa14ac005162d) (w 0x4c2019c3c90066 0xc467d4131850e 0xa7e49682768063 0x2d8425d80ab04a9)) (q (w 0x1459643218586 0x10be0b5875287ff 0xa6420d805700a5 0x5a40b1809680a7) (w 0x106e234881480af 0x10d60b48165012d 0x205221dc2871acd 0x11062368477151e))) (q (q (w 0x11860c18b8b1ca1 0x28d2248cddb09a5 0x1d4a24fc27b050e 0x35455544d597ee) (w 0x20140df884505fa 0x29d40b18277101e 0xa3414580b91652 0x5a41c1827b050e)) (q (w 0x14cc5b787090dda 0x204440d880d1b32 0x6cc5974383807a 0x139c0d98a5489b3) (w 0x356466c880f1016 0x137640e836306ce 0x137400289770705 0x78c52c892689c3))))))))) (q (q (q (q (q (q (q (q (w 0x1341c1804900ae 0x7b21c1c4dd000a 0xe0c27044e78092 0x199402783428707) (w 0x2692270ca370d4e 0x13741c180b9086a 0x14864cf866e8707 0x10d429fc28706ce)) (q (w 0x10d440045e188ee 0x153c40c4665901a 0x152c38a8499121e 0x208c28785070a2a) (w 0x132c33787b518d6 0x203c41080510692 0xdfc53a865d093e 0x366423b866504f6))) (q (q (w 0x201c40d880d19b2 0x178440583831022 0x9dc13d85208707 0x10d423b804903c6) (w 0x1784405800509ba 0x39f452c43838706 0x10d42b68d6712e6 0x1440f80491b32)) (q (w 0x205423583b30312 0x10d433744cb8706 0x132c59088170a0e 0x20540c4846708da) (w 0x127c30b44cb8706 0x724024880c89bb 0x296c0df82790172 0x137423684690766)))) (q (q (q (w 0x35942b6878512e6 0x201226ec81f0b96 0x11ec5a780d702ce 0x206c23e84810a0e) (w 0x2064027803d100e 0x11a41d9853513f2 0x10942368a41102e 0x140c4805109ba)) (q (w 0x11ee1c188150996 0x11ec24f805709dd 0x14402781891aca 0x12621c1c3830996) (w 0x14c428085071ac2 0x11ee319863b0c7a 0x18d440b863d0d21 0x366423d80ad096e))) (q (q (w 0x3744298447b99b2 0x1ac46cc44cb8a0e 0x214426544dd861a 0x18d431e84b7102e) (w 0x11ea265c4dd015a 0x11ee265863b058a 0x203a265ce3519b1 0x356466c8e351b0e)) (q (w 0x1d7c3f1452186c6 0xa4c5d587c11c7e 0x207413b82791c4e 0x1dcc40f8c0303c2) (w 0x17861c1847b0ea6 0x11043818607102d 0x3664406868b0712 0x14d2303c5cb086a))))) (q (q (q (q (w 0x181c52c81bf1622 0x14842f0880d0b96 0x17861c1847b0ea6 0x207c332c1e50405) (w 0xe0c23d87530bc2 0x26dc2208e108bc3 0x204440d84350a7e 0xe0c23d87530c32)) (q (w 0x19de29085e10172 0x1a462e1820d198d 0x77c6308c010649 0xbbc31a46978d22) (w 0x1f8c07880c10e52 0x2fdc2e488171576 0x25f454485c1074e 0x20740df80270056))) (q (q (w 0x2abc34b880d0a42 0x11ec3a98677103e 0x18e43e040c18706 0x29fc3d3889102d2) (w 0x38243d487a50e12 0x6c41048815102e 0xa41ea83d70b92 0x3042e385c3198e)) (q (w 0x207c557880d1b32 0x14842f080b90cee 0x3061c1847b0ea6 0x3c623684770835) (w 0x8261fe820f0bb1 0x201404b89d90711 0x132c6cc816514b2 0x13ec4cb850101ce)))) (q (q (q (w 0xa43a984b70076 0xf4440a84770706 0x2bb201dc2090b8a 0x2e9c48888190802) (w 0x204c40e856d13b6 0x262c406836508ee 0x205425b803b0416 0xa41f883d10ea6)) (q (w 0x165c2e288210766 0xee10480c10706 0x3664641850113a1 0x1c024880d06ca) (w 0x374c30340e7903e 0x110421a8a590d16 0x172c07384cb0ea6 0xee1c1803b103e))) (q (q (w 0x12dc27f85bf09cd 0xec01382010ea6 0x139a01dc0c10706 0x2962073c0270402) (w 0x2c6430b83b90312 0x1e7c3d2892314fe 0x3662105c5cb102e 0x196c107c30d0612)) (q (w 0x171440f85cb0416 0x9c01480f10412 0x3042c688170a0e 0x2145c140278076) (w 0x81c10880390bd2 0x32ea014c27704f2 0x86c4078bb10cc2 0xe0c01387530422)))))) (q (q (q (q (q (w 0x395a105c80b1042 0x11b40418165012e 0xbbc702843a85df 0x82c2f4840108ce) (w 0xfc41ec80291016 0x205c2c682090b8a 0x3042cb88210076 0x2d1c4064029804e)) (q (w 0xbbe1b18365101e 0x1f8c57c8e3b1029 0x20e041818b08d2 0x1a4c10382771015) (w 0x5a404187c10072 0x291440f881702ca 0x203401d82ef0052 0xe0c01387531902))) (q (q (w 0x1bb466583888107 0x34843d4818b8e12 0x81e4028817012e 0x62e40280970315) (w 0x62c3a185070af1 0x205c40286370926 0xec40f82070c7a 0x15c573836e8317)) (q (w 0x2b455486eb0d1a 0x62c14e80a9058e 0x2014640880d01b2 0x205c409881d0106) (w 0x1d4c17780290076 0x2792014c383004e 0x207c02bc5cb0a0e 0x205c177802918fe)))) (q (q (q (w 0x308431b40298076 0xbe46a7829d100a 0x14d429886890c7a 0xec40b8507037e) (w 0x39c0f1880d06ca 0xe0c01387530052 0x27a41058acc8077 0xec40583670ada)) (q (w 0xa40df80e70b2e 0x262c6cc40298182 0x9c3a98029061a 0x262c3a940278706) (w 0xe0c1868d9914da 0x141c64184988053 0xac52c403b8a02 0x110421a868b09fa))) (q (q (w 0x141c01d84990ea6 0x185a041c3830a02 0xecc0df80f114b2 0x248c53f8b190b72) (w 0x20c32d879f0f4a 0x20e060858d0b96 0x1262060c4350f15 0x1404283803b09aa)) (q (w 0x207a01dc3830182 0x202a01dc03b0106 0x3c410781e104c2 0xa40248bcd103e) (w 0xa601d830d1b32 0x95201dc94106d5 0x3564405803b063e 0xd8c4078cd906ce))))) (q (q (q (q (w 0x265c27f4027804e 0x9c014403b896e 0x35644ef8cd8804f 0xd244b68ce08053) (w 0xd1c1a0880f136a 0x59c4028b6f1ace 0x201c40d84dd0052 0x12d440c80ab1022)) (q (w 0xa61c187531ac2 0x33646ac8e71101d 0x9dc13d868b06c6 0x11dc1078c7b1016) (w 0xf4c40f88150b96 0x13f40148bf70056 0x143c28a84990ae2 0xa621a85010a0e))) (q (q (w 0x20e0f0870502cd 0xb046238e250689 0x2ccc0418753063e 0x3564060c80b1812) (w 0x204c40e8cd906ce 0x39e1b1880f0706 0x4fc4058c0919b1 0xd8c40780e706ce)) (q (w 0xd12073c3831026 0xc7c70982c1044e 0x302404183230ea6 0x62e1c18e171026) (w 0x29ec6238e611011 0x359a103c1210582 0x1f0414280e702d2 0x202c5c58165061a)))) (q (q (q (w 0x1eec40a420b8316 0x399c40b818f103e 0x4a440c820b181a 0x62c103875302ce) (w 0x9c4118813103a 0x62e1c180e70052 0x10d4103c5170f4d 0x288c504420b8052)) (q (w 0x9c1058815031e 0xc9a105c18b1c7e 0x1fcc18381dd06ae 0xc7c1608c471876) (w 0x204c132820b0ea6 0x62c060818b0706 0x3061c18813103a 0x1d4c0548a0b0091))) (q (q (w 0x30412981670706 0x39c21d418b804e 0x38145ef866e8417 0x2e2c5e6882115a2) (w 0xa743a981371782 0xc3471f8307183e 0x203c1c180e70052 0x62c405816701ee)) (q (w 0x312410540c18182 0x3060c5880b0182 0x39c0148c490f15 0x1e2a060c0c11b32) (w 0x30220c5c0e70052 0x122107c3831026 0x83c130c253166e 0x9c0c5830d1b32))))))) (q (q (q (q (q (q (w 0x30143688e128317 0x1d4c04a8b650092 0xe0c40888071036 0x38fc18680c1100a) (w 0x83e6cc831b0632 0x19bc23684711b39 0x1c5368bab1872 0x39c0148027041e)) (q (w 0xc3440580c1100a 0x19ba013cd991c7e 0x2f34073802901e2 0x9c1c18a7b0ea6) (w 0x82c6cc830d0316 0x30404b818b1016 0x31f40418b6c804f 0x55c6ac402983c6))) (q (q (w 0x39e29e8b368183 0xa2078c2e11c4d 0x16740c4845901ce 0xc2c5da80f08053) (w 0x78437340e79a02 0x9bc07340f18616 0x674688886881cf 0xd744d3418b8332)) (q (w 0x6640ce85e48417 0x22740418734833b 0xd9c1b28125110e 0xd8c45880a91ab2) (w 0x3c444e420f9ba2 0x22c41b38365110e 0x83e1078dd106c6 0x19ba07fc3b301fd)))) (q (q (q (w 0x29e472e42ef88b6 0x15342398714863f 0x2cac28884f10cde 0x10ea1b5c56513ae) (w 0xc745ac8887041e 0x33bc1a1436f9006 0xe0e0c6811f029e 0x260c01b85011b2d)) (q (w 0x152c2ad8c2d09e2 0x47c0c68bdb0706 0x2d5407c86708707 0x1b2207cc3110cf6) (w 0x156427880370a02 0xd1c1c1854b141a 0x83c1b7843b061a 0x2d644d288ff119e))) (q (q (w 0x2a3c03e43a7910e 0x233c62d8a27060a 0xc16236853e80fb 0x3e444e83a700fa) (w 0x23fc1c1882306a2 0x1594346836f119e 0x269416b8347061a 0x237403680670876)) (q (w 0x2d64466820f00e6 0x1f644388fd10da 0x3e64438b590609 0x4042c4810d1781) (w 0x241426181f30cf6 0x22c41a580f918b6 0x10ec4d282d700fa 0x1cc46e806d00ce))))) (q (q (q (q (w 0x2d6414388cd041e 0x1f644388fd10da 0x2ee40f982f51791 0x83c47e89050986) (w 0x2d6445889ab110e 0x24242408d3e81f3 0x35dc338877f1426 0x28cc276854d013a)) (q (w 0x3e42ed84670802 0x22c41a589ab0212 0x15b453f85650e9a 0x359457d853713c6) (w 0x19c21d89a505ae 0x83c03988dd00da 0x21b45ac8287119a 0x35ca07cc88711fa))) (q (q (w 0x43636681a903e6 0xc162c4809d09d9 0x1004086838b0cfe 0x15943a685db08ce) (w 0x122086c56d13d2 0x22744748a090eda 0x40c2c480cf01a2 0x23cc5ac820f11fe)) (q (w 0x184c2ef81608707 0x7ec2a880fd04da 0x24140d4835303e6 0x29fc2b2874d021a) (w 0x269416b856d13d2 0x237403680670876 0xa1c466820f00e6 0x221c47e886d16b2)))) (q (q (q (w 0x3e607c83290dfa 0x24401980b51bd9 0x13c401b850101ea 0x154260854d0762) (w 0x17246ae871500b6 0x34fc309818d0902 0x90c1a882511046 0x233c47f88fd119a)) (q (w 0x15b453f89a506de 0xc341438d6515f6 0x2d6410788870876 0x19c34188f301f2) (w 0x1f41c18d7700da 0x221c466807311ba 0xfa4509403390da 0x260c695866f0982))) (q (q (w 0xe0c338803308da 0x19c03688dd00fa 0xa1c6b28afb00e6 0x23fc47e88cd10da) (w 0x2d64443820f119e 0x1d3408183048067 0x209c0a6407d8aca 0xcc6d940f981de)) (q (w 0x26944434033910e 0x7ec4b4410d96b2 0x29fc6958d3f07d2 0x2e2c1b741fb8ada) (w 0x2612019c0331082 0x43446682510a2a 0x13240fd426d8992 0x121457d8d6b09e6)))))) (q (q (q (q (q (w 0x35943aa8693050a 0x21b4482869305ae 0x221c10788fd119a 0xcc3f0810d16b2) (w 0x1e141368d3e821b 0x12146b287b50cde 0xcc3f0810d0bb6 0xce107888716b2)) (q (w 0x12141078d630cdd 0x7ee3f08b59021b 0x14643c5426d9716 0x2d64107831d050b) (w 0x9b613683059006 0x14042838ca711d1 0x2d64107866e86a7 0x11a41d987ac86df))) (q (q (w 0xd4e1a9836f08da 0x237410785071429 0x1e2a1a9cb5906a6 0x22742838b37061a) (w 0x21045ac820f06a6 0x1f82136c03304da 0x329c49f8c85021a 0x23a45ac88cf11fe)) (q (w 0x144c07c435384da 0x295c39a818d016a 0x9ec56f865d19be 0x1f84280899f0a96) (w 0x11dc0868a150f6a 0x9b4474835311ba 0xc140198b59041e 0x21b41bd885881f3)))) (q (q (q (w 0x10fc4ca410d91fa 0x184c30b831b04db 0xd2c1a4810d0712 0xc1610788fd10da) (w 0x172c182851b1161 0x1e143cf85db0066 0x2d641078d650e02 0xc1607c859b1206)) (q (w 0xd2433d81f71b21 0x20045b789310496 0x83c47e886d0a6a 0x341c30b43538f2a) (w 0x12740688d4086df 0xe2e1918af28707 0x1a0a1d3c2e11415 0x1024034806f00fa))) (q (q (w 0x15b44ed8ba71c82 0x11ac0288a6e87b3 0xf4452d890280a3 0x237429a8b1f11d2) (w 0x1ed4264854f07b2 0x23f41078b590cde 0x141c1d9886d119a 0x14a413b81bf00a2)) (q (w 0x210448283d911ba 0x153c2a8882316f6 0x2d6433787b50992 0x21b446688fd041e) (w 0xf6601982750066 0x22c408483050de1 0x9d401982110466 0xcc5bd884107b2))))) (q (q (q (q (w 0x83c3da85511046 0x14420fdc1fb16b2 0x11742db40c38186 0x1c3c48943058bba) (w 0x240c6838b9b060a 0x35943c28535163e 0x23a4280856d13b6 0x2d64107866f0a0e)) (q (w 0x25741a9867c860b 0x23f443685850d7a 0x1454283856d13b6 0x35945ac84ef0cde) (w 0x1cd21a9c315041e 0x100465185451652 0x2fdc3b9889d06a6 0x140401983050b62))) (q (q (w 0x24142ce87b50a96 0x141c47481fb11e6 0xc165ac820f0cde 0x155c0d483191b89) (w 0xa2c14685fb0e26 0x392c1b78d070c22 0x1454474830511ba 0x23f4466886d0a0e)) (q (w 0x13246b287850e02 0x2d64107866f0f6a 0x7ee482859d03f6 0x3e45b78af71779) (w 0x23f446684151206 0x35943c2870116b2 0x7ec28a85db041e 0x83c33787b50992)))) (q (q (q (w 0xac02440f996b2 0x13f459b81fb8612 0x20046b3889d061a 0x3e413d85010066) (w 0x83c337850711d2 0x302444e40f996b2 0xcc46786dd1002 0x359c1868927068e)) (q (w 0x240a182cb59041e 0x2cdc389879b17a6 0xc6c44e81a90d0a 0x23f4466886d1002) (w 0xb5c29a89310066 0x83c6b3830d124e 0x208c2a9835116b2 0x13c421e8927060a))) (q (q (w 0xc1607c820f16b2 0xc1440082611139 0x83c6b3830d0066 0x200444e426196b2) (w 0x2f3427e430596b2 0x2cdc283804911d2 0xc341308501060a 0x2d64019820f1ace)) (q (w 0x7ee51d81fa84c3 0x2a941c582851005 0x83c27e81fb061a 0x98413d8b590066) (w 0xa16283878a83f7 0x36c2182c20f16b2 0x14043c543539476 0xc3418288e903f6)))))))) (q (q (q (q (q (q (q (w 0x2d64019820f06a6 0x1e2a0fdc26104f6 0x1240f18e8d0ae2 0x83c5ac803304a6) (w 0xc141868352860b 0x98413d803303f6 0x1da4307810c8067 0x227418a83850c1e)) (q (w 0x14d44988b590066 0x3e41078d650e02 0xcb4293403384c2 0x19aa07cc58916de) (w 0x193c5b7410d868e 0x2f44305895083f7 0x2e9a107c56d12e6 0x325401942619b26))) (q (q (w 0x24442c08160860b 0x15342a78a1286a7 0xe2e4c18a4286df 0x1e3a1eccadb0065) (w 0xfa61548c0f168a 0xff61ce839919b9 0x106e2798cf302bd 0x11066938d111c65)) (q (w 0x231a22dc63b0065 0x325c13044719bae 0x2b9436583bb0e16 0x2c7c20485e90442) (w 0x322c01942218a6a 0x12765f5803288f7 0x214431a86611921 0x1f0c6f244c3858e)))) (q (q (q (w 0x83407a44cb9992 0x279207ac2090bb2 0x175423a86170702 0x38c21c0cd650f0a) (w 0x5cc3ee447582ee 0xe0e081838289ab 0x2f2a26ecb191159 0xdc460782a904d6)) (q (w 0x139e30c8c4086e3 0xca279ca370065 0x186416644b38966 0xae615c8032859b) (w 0xca15ec2bd0065 0x192401942bf857e 0x144e31a80328a23 0xca28bc6330065))) (q (q (w 0x165c019451b8c6e 0x14f630c864a8a43 0x16722adc9bb0065 0x18c401945978c32) (w 0x171e31580328b3b 0x12fa165c6190595 0x191c01944bf8c32 0x69e0d380328bbb)) (q (w 0xca257c4af0065 0x186425e44b18962 0x12e625c8032897b 0xca25bc4b70065) (w 0xb0c01945df8c5e 0xb1e16380328587 0xca162c2c50065 0x18642cd45e1963a))))) (q (q (q (q (w 0x181e5a580328b37 0xca315cb470065 0x2ff4019462f9702 0x18ce49d80328c63) (w 0xca31ac9290065 0x241c019463797f6 0x18ee30c8b6c8c73 0xca323ca010065)) (q (w 0x2c6c01946499906 0x19763c480328c97 0xca33bcc3d0065 0x186456542e785ce) (w 0x1a4e30c8c388cfb 0xca30dc6190c35 0x2d4c01946979922 0x1ac669180328d3b))) (q (q (w 0xca364c9a10065 0x269c01946cb971e 0x1b7660080328da3 0xca375ca630065) (w 0x308c01946fd964a 0x1c166a680328e07 0xca385cc110065 0x300c01947359b1a)) (q (w 0x12ee25d80328e87 0xca353c6a70065 0x18643d1474f9ade 0x1da643180328ebf) (w 0xca3bfc6191321 0x313c01947899442 0x1e3e30c8e8c8f1b 0x1a6a3cac6191411)))) (q (q (q (w 0x1864570469b8c32 0x1e9642880328f47 0xca059c0b30065 0x243c01943dd87ba) (w 0x1f0e61280328f83 0xca3eacd550065 0x2cd401947e1978a 0x1a0634080328fc7)) (q (w 0x8ea3fccb490065 0x18642d9423b8c32 0x200e30c8aee8b67 0x368a403ccad0065) (w 0x18642ae48138c32 0xbb617680328abb 0xca411c98f0065 0x954019482790f2))) (q (q (w 0x20a630c8bf284ab 0xca41dc6191949 0x286c01948419682 0x21664a0803290a3) (w 0xca0dbc619036d 0xf9401948639a2e 0x21b630c8ce487cb 0xca139c2730065)) (q (w 0x28b401948799a8e 0x13862708032910f 0xca105c20b0065 0x391c01948919c92) (w 0xee01d8032913b 0xa2458ca7d0065 0x18640fc40298c32 0x94e30c825283f3)))))) (q (q (q (q (q (w 0x3522255c4ab0065 0xc8401946198c32 0x23366c080328643 0x3152019c4c30065) (w 0x130e45388f10436 0x89c19e870b1045 0x208e56f82750ec2 0x233e66286610a25)) (q (w 0xd9427848dd867e 0x1404041815702d2 0x238601584fd02ca 0x38643de825f0cd5) (w 0x237419c82bd0f06 0x23842a5882304de 0x75c27e8b231076 0x4a400381e50056))) (q (q (w 0x9ec400426f82ce 0x5a40ab826f04ee 0xd0a137c08302ca 0x13b219cc6971b7e) (w 0x116c66b849302f6 0x215c20480f70d9e 0x25fc658875d1456 0x6bc0d181a50252)) (q (w 0x49413781ad0356 0x25fc34d417b8242 0x484092817b0252 0x6ac0d28cc704de) (w 0x484092826f033e 0x12cc661417b9462 0x5ee0bd81668357 0x3a137ca611091)))) (q (q (q (w 0x2eb234bc2930522 0x36ac6b346cf800a 0x15b42c7852a9047 0x62446c88db0a57) (w 0x2cec69a85e491bb 0x2dd2470c56d0ef2 0x9fc45648e59416 0x4e40a748e9915e)) (q (w 0x172c5e840a38146 0x78c26187de8273 0x38ac44444c3837e 0x34a23efc8af115a) (w 0xd242a688f38902 0x359c5b7866f09e2 0x23fe23b8a3e91fb 0x2f02481ca151145))) (q (q (w 0x152c27849058552 0x2854520888e920f 0xe94727490988da 0x1a141a88926921b) (w 0x1e2c18d831911e6 0x22540a284810aaa 0x304280888b108e 0x3046bf880d0aa6)) (q (w 0x13c20a2c80d1746 0x3040a2880d02fe 0x376c06f41458a02 0x2fc1728340921f) (w 0x51408f814d014e 0x51467a835d09a2 0x14043f68171120e 0xd740a740bf99b6))))) (q (q (q (q (w 0x147c2af8c730896 0x47c4468897127e 0x32ca483c0bf028a 0x33d426884bd016a) (w 0x336c28084f10a96 0x2fc0bb84d1828a 0x10c61840bf920e 0xdbc3388107120f)) (q (w 0x35c33784f107c2 0x15943a6890f01a2 0x1d046058177020f 0x211c44a84990aca) (w 0x224c41585011116 0x1f2c02d8bb69247 0x11b42a58c7102ea 0x275c0bb866f09e2))) (q (q (w 0x225c491893f0aca 0x336c0a28501111a 0x1e2a491c8931056 0x1fb40b885011b56) (w 0x20ac05f892319b6 0x16347258498817f 0x1c5426287450046 0xd2c35a86850e32)) (q (w 0x183c44c888f070e 0x211c44a83df1b0a 0x1d5438088891116 0x10f42b287411aca) (w 0xc641f3850109e2 0xe1a0b8c64f0636 0x1204479871506d2 0xc6c0b886550c7e)))) (q (q (q (w 0x211c44a878b0632 0x1e7c38088891116 0x1404278843d1aca 0xd2c55e8d669247) (w 0x19040fd864f0e2a 0x248c4a441fb8c7e 0x14046b2875502ee 0x248e05f882b19b6)) (q (w 0x3232494c2e90649 0x5fc407492d85aa 0x353c4f9882c9277 0xbec6ca82f89283) (w 0x2c008853a9293 0x25de00a8d8292d3 0xb9e17387a50e09 0x2cc41d988ff111d))) (q (q (w 0x100425981f509fe 0x262e34e85010f82 0x210412687b310e1 0x136c1d88417083a) (w 0x13fc34e851b07da 0x21243a781230152 0x1f042a1804f1316 0xfb62598897111a)) (q (w 0x105e4468897141a 0xfb420b83a5080d 0x18b21f6c8970966 0x15943da87310b16) (w 0x225455685030a0a 0x126429481f51116 0x11dc444836307da 0x322433544178bb6))))))) (q (q (q (q (w 0x1da428985390972 0x1d6c2fc863d0c6e 0x13a40fa8477158e 0x226431985c90a42) (w 0xecc1f684990772 0x133c3a24417882e 0xedc2db44e9892e 0x13a42ab83b787ce)) (q (w 0x222c44a88990816 0x13c421e81450276 0x2c7c28081f50cde 0x126c011462d8a6a) (w 0x14040fa8a148c67 0x133c0b886548eb7 0x2254449855709a2 0x14d4498813b1116))) (q (q (w 0x6343c58481087a 0x19bc24287cb0a46 0x7d40c484f1028a 0x1af431941718a02) (w 0x12640b8836f09a3 0x27e4278888b112a 0x7d433784810a6a 0x19bc48481890a02)) (q (w 0x6240fa85b10a02 0x2106060875b02e3 0x371a438c1071815 0x7dc12583e703f6) (w 0x29345f489e50a62 0x126449f87ed1b56 0x1c040ab882b10e2 0x3594337854f13f2)))) (w 0x224c06084f10a6a 0x222c42388950a02 0x4ec44b888d03ea 0x1fb828a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,126456119214112),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,7600716163088030679087),(17,846849518089030855946956030024),(19,1277980),(20,70730683667472810280640575),(24,113811735502881),(25,124257364500594),(29,1040449723704696946),(36,15436537990),(40,1053962173465280683),(41,936862535705043083),(43,56630687809592),(50,8523413682232025497734),(58,118209916428351),(62,3357640721874572009491),(63,6899870500373311791134),(64,66498631664601462463430801),(65,842273747377578119),(75,10604478497),(79,589388002770738416113124974973249449615389),(80,916177787583101432530488442964),(81,4462669911486872350414054800588938),(87,64382089098023535004246152),(89,995415378846400626),(91,10551816850933027127318),(92,11677450286),(95,65591125616120303815909430),(96,12214329398),(97,16617155269953007911884985071055224838),(99,729171),(101,581900129672843494267743715462),(111,12618090910408166268950),(112,113261912137782),(113,4462667441652123926058495919726737),(115,564559297568690279199458607242),(120,6899906540167461298239),(122,8597155625830064529556),(124,18740527172059267785285654),(127,74775850967079),(128,117570471193471488694116358),(130,117570471175457090184601610),(131,156546505979496182317536164062762849533983),(133,122407096840672632358789126),(134,134156258082877),(152,468422745127247904),(153,4462669911486872350414054800654482),(154,53199119357155449502834823),(156,1612351895698726950),(158,25942769225122153660669548427196984680334556897306),(159,12416393279),(160,1540279456911474758),(161,12618090910408166268998),(162,119309226704950),(163,16926990787607296603275286),(171,12215115830),(175,193520221224992),(176,1558296054712582170),(183,1035914785915191329),(184,8523373143236228530230),(186,193519952322577),(189,118210050777247),(190,86871888756769),(192,86871620321313),(196,639039),(197,1630431714076123171),(199,963884132261617799),(201,7505070978810781734718419558088734),(202,80273610948643),(206,199018853261347),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(211,134704066871402),(212,14905419600110310195234),(213,70730241089747271422132338),(214,873793445264703622),(215,873797843311214726),(219,842273197487636595),(222,1026919682832433320),(231,10846928735012546469894),(232,10847144907794660253702),(233,10847144912192706764806),(237,959382729845317768),(244,8523413684433464967302),(245,58639802157838136153030790),(246,1035927981128999046),(247,126454441230369),(250,12214255649),(252,1666451723256750181),(253,8043757809418904690742),(257,127008761045158),(259,396360201676382240),(260,1908873),(261,842273747042017394),(263,284759156212289098495287443494),(267,1193225992035504769351963476334033625973735442),(268,113260301500449),(270,188022327492678),(272,655985174376424807583278212126523752513143075622105530378),(273,262473513392659557448776220682),(274,10994736881380184383498),(276,129204361732241),(277,8412557571358463312011),(279,321263112565330333312722423503567937839244),(282,1058470171138973835),(284,8707921672960638042284),(285,70730241085226080816947315),(286,1053937981860438154),(287,1053944578930204810),(288,1053944579064422538),(292,13429720619805338624043),(294,927841589400092719),(297,837770147750010995),(298,102816619380850),(300,130307833036971),(304,3948013103325702045758),(307,120410617389210),(310,269902968788146322503121567778),(311,968354193495605302),(313,8634044614227690414194),(318,247607957051781782249547227154),(319,4243233078742872473638),(320,986403780672577695),(322,47832917016608),(324,1179681),(330,1053944579668435079),(331,8486213886632144527393),(332,114363102093451),(333,1657368647431479341),(335,15975668589030887850016),(338,12765664863547799822362),(343,100617059377297),(344,11289920813158069854226),(345,26296202859679909463449626),(346,783705504160874528),(348,100617462112370),(350,102816485367922),(351,99517816004722),(353,102816619585650),(354,100617327632498),(355,102816350888050),(356,950361788171845811),(357,819754100241612915),(358,837768498751094899),(359,96722699465110240505495584),(360,282280555275775397087943393303),(364,123615100291544634567647238),(365,1819518574713471015),(367,126034796609696959604080660),(369,55616786528941771397922950),(371,68917110632761708053446770),(373,972877036053012616),(374,102816619053134),(375,396360202683138080),(384,120410617364555),(385,6752323570481717518472),(386,1058472919313989746),(391,1115127104774112050517557689388554705292050438),(399,71032804635591001771557038),(400,8338910223695779127410),(407,1414163272303001642),(408,1414163272303001626),(409,15052993573043837698114),(410,1414162721943142426),(412,58639839069350577686233202),(425,856755455849084218238610710554),(436,123616354679162591376637986),(437,1010189298560023912120798412825),(438,14362542169),(439,14315123812294747291714),(440,4243016879570935824406),(441,3394610784961363705887),(442,284756435538732513787516280861),(443,16949685320931284633034605010952142854),(444,4243165518152533000218),(448,396360202817355809),(449,104584701379487241093767187),(453,68916704772862492213264529),(464,14499591248083033849922),(467,1040433231030558895),(468,8006850814872328396935),(474,8634058098081557733406),(475,13208332681419567013961),(479,12027664488512367419398),(480,71032804604064704868483266),(481,12027736550504451858438),(487,1040432681274720431),(492,1017933926738837618),(493,1035941177416278150),(494,58639839069350577887559794),(495,63778587344958),(498,14697775193),(500,544759810254353795049513738282),(502,986406528108871734),(503,86871619870750),(506,10470228001),(507,7969934802676303995028),(508,1558296054712647754),(509,113260301525022),(510,129205704024239),(511,1035930730847658123),(513,2028466290842674116885172300431366),(515,1026942225505468620),(517,8634112154473641828406),(520,12175256455500821782538),(521,12175328513094859710474),(522,7464189208565672839403260449718338),(523,581898014015761143379503005719),(525,12987489698381862469664),(533,193520221159456),(534,1053955576194228362),(535,5756041752418271371295),(536,1053962173398212746),(538,1277985),(539,55497419007054343473973257905663180870),(541,34088618942496),(544,7342772080645354432000200985559082),(546,129206643695786),(553,50583374004286),(557,124258908258418),(559,26599578134329822517215302),(560,87421644578849),(561,13960339651),(562,932356187030601873),(568,15570853990),(570,6641625099887354978337),(573,842266599142613106),(575,14315123807346273828881),(577,1026942225639669967),(582,14027440272),(583,193520221151264),(584,391858252256100374),(586,32342566113845914806902846),(588,1753174),(590,1035946125620830322),(591,11409014833),(593,14942268070955837972498),(594,34458149440711615975153682),(595,846853145309220564801958363154),(596,1058470171944280203),(597,118211795427442),(599,120410819158130),(600,117112149532786),(601,120410953375858),(603,118211661160562),(604,120410684416114),(605,8338910223695174844530),(606,963886882650996851),(607,981901281160478835),(609,747786514412194790885234630746),(613,819742003263963166),(614,1058448728716075162),(616,7890704121567751854611087714009160),(617,1540278906820018198),(618,1035907085977788447),(620,12148154512),(622,13208904686951492796474),(623,1540279456911474710),(624,8671010148973158686834),(625,127008023109721),(627,6936818044912748806259),(628,4243192540849809039422),(630,1558295504352788506),(631,1855527031102898208),(632,50583440965664),(633,1062978720179241074),(635,1058466873409495179),(648,16443154546),(649,134155586650226),(651,134155586912370),(653,134154512908402),(656,129208120270962),(657,14564376728),(658,930965367765784113939005112386),(659,279253966913945622),(661,4243237584543737692202),(663,111829881506892948152139803),(664,63777580499000),(665,3539006),(666,3440702),(667,3407934),(669,711649014735487009),(670,134704402956403),(671,5369094176),(675,96768768655403),(682,15052993575241854238749),(683,247616118703174372530829410332),(685,7158178972145177116786),(686,8744810645413869043827),(690,3506238),(692,247615513354708236595070492701),(693,7637740264971633303691),(694,3473470),(695,4026990623),(696,1720409),(697,12765628834750780792858),(698,12765628834200420605963),(699,6789108968389117878408),(700,12617969311018801094687),(701,225331384312137681361747558431),(706,827042477460455760500823244872),(707,32438948806682),(708,279240771163602966),(709,1504253408134668358),(712,194620672491619),(713,194621209362531),(714,194621209395299),(715,15705333875),(716,842260002139848737),(717,15436898419),(718,124808731189362),(729,8707854111269780349043),(733,103370832354893808502767703),(739,134705409843314),(745,1612345298024587305),(748,15638003880),(750,16443416690),(751,134704335839346),(752,986406529451376754),(756,481939041164967978),(758,130305953980587),(759,2940990),(767,1504258906229694538),(770,32989308665882),(771,98417968562239),(780,950359589014364275),(781,6899902034917157068915),(782,15089887045796214808610),(789,102816619479154),(790,4746653365263503001030014412505142),(791,945869733147590762),(792,124259244089458),(793,6937391256114866212516770131591240),(794,124259109585010),(795,1062978720179503218),(796,986407080079966322),(797,1040433780785995891),(802,1675403390463148084),(803,9003029041347177382002),(804,118761685409906),(805,8671010171515160805490),(814,8080646800015688802418),(818,127008761045127),(819,3383355),(820,1058472916629209118),(822,27506309356490795795062810),(823,48383880839200),(824,14351864145614343323654),(825,1035945575932575878),(826,14499438098204019736582),(827,990912325082046578),(828,193138595101796551330933850118),(829,14315123789751604543522),(830,69520097640890996618215539),(831,14942159955973048975366),(832,990912325216264306),(833,15089733908562725388294),(834,15089887040847405711394),(835,12282380345),(836,3449143),(837,3837283089390395326496),(838,3514655),(839,3547451),(840,127008761127078),(841,837770147146121331),(843,8412526042863006523531),(844,3318031),(845,69521278376644494291419251),(846,120411020517490),(847,1040449725382910154),(848,203417369329699),(850,111829881547431942942285874),(851,1058472919582457970),(852,3514653),(853,102816485294234),(854,4624869758730649340069411061637257),(856,1099002568590942322),(857,3547423),(858,14499591230488700059682),(859,2211005499581924213504224828604426),(860,14794739135668052885538),(861,3187043),(862,3187015),(863,819754099772031033),(864,3186983),(867,129207784661197),(868,102816686727282),(869,1099002566443196530),(871,1058472368484507787),(872,846779546565165170),(873,1053962173465305226),(874,2744623),(875,3547439),(876,282280554095039643588122443794),(878,124256962101362),(879,66194370617440249982484502),(880,3219787),(881,3383607),(883,6899870505321786032191),(884,1540347076943732806),(885,8338874179505261527154),(886,3547447),(887,3383611),(888,32989308600346),(889,1058466873409659027),(890,247614002861602096447494873094),(891,819741997626818590),(892,13208332681418425950255),(893,247606446115881701997610811420),(894,986406527370879090),(895,80273610948675),(897,8670816494190054449266),(898,1026941125993382002),(899,8080642278820653785222),(900,3547457),(901,124257364779122),(902,118210990121095),(903,14497275975),(904,3318091),(905,14942313105852063088706),(906,15052993570294320398402),(907,3318099),(909,80273610948709),(910,15052930516600733884422),(911,3187019),(912,711649014735487006),(913,18740564079054366466899994),(914,1035908187906162790),(916,116560246309013),(919,124807925784691),(920,3514703),(921,3187027),(922,1058472918307479666),(923,396364600662540310),(924,129206576603275),(925,515045625596097268704669745178),(926,197367639392326),(927,8634058125025498710151),(928,3514711),(929,124257096343666),(930,522480785270915134),(931,3416411),(934,3514715),(935,990912327095312498),(936,1630361895557636173),(937,702641815480746012),(940,1414162721406165018),(941,977381179999633462),(942,1053922586415644778),(943,134704604282995),(944,15705358563),(945,1026940026280861894),(948,1099007517198532722),(949,114363102224523),(950,127008895590607),(951,10604380193),(952,8670987639222433071242),(953,127008761110703),(954,3416427),(955,7933036814229268979851),(956,3481963),(957,8634116660276856479882),(958,842270998598623371),(959,64986662710820437214060659),(961,16443400371),(963,1441185969646010415),(964,1017931725567844466),(965,48382672830496),(966,1017933924591100018),(967,950361788238839923),(968,284758551601733291994249576486),(969,3449203),(970,981902930159394931),(972,8670811988390866837567),(974,10551929453568162258970),(976,32438814507037),(977,8080637788417044865139),(978,124255217016946),(979,175925618925600),(981,70730646931628243549544618),(982,396364600662482975),(983,7896044177063005339680),(984,7859258829188887683219),(985,1053944579131490442),(986,50582904094752),(987,8707921672962785788108),(988,12215238702),(989,34760417753075723381891134),(990,1026919683100868776),(992,990912328974811250),(993,846779546564911218),(995,1441184320109936669),(996,10403078233),(1000,581900130890490747562029564038),(1002,58639839069354975934070898),(1007,7261682063565781206096727329161263),(1008,68915708536074926610923634),(1009,107214867447922),(1012,684627416971264024),(1013,95662746484766),(1017,58639839069354975732777094),(1019,193528609767455),(1020,842273747041992818),(1024,3691380768),(1025,1103481976277581939),(1027,1058473471284396146),(1028,8633918497494601515146),(1033,7018293144695921463842028973703194),(1041,819738699226284064),(1043,56524034345510701504708722),(1044,6899902032168378056819),(1053,981904029939548275),(1056,1040450823148953654),(1057,455616341948776372432266199176),(1058,170427993702438),(1060,819735405792378934),(1062,837749804301860922),(1064,15369388146),(1065,12349530151),(1067,927821796849270862),(1068,896319142465953906),(1069,963869287847886934),(1071,981864992377716826),(1073,7158178969947428929650),(1075,120410483581133),(1077,3691372576),(1078,544749838977813500052443857011),(1079,71032915316044996990574763),(1081,13208386729563971575887),(1084,1017931725836279922),(1087,522474187530043440),(1091,8670811988390866919538),(1096,1058472920455127154),(1102,1058472916428152946),(1106,117660227149882),(1112,71032915325061543570718834),(1126,71032915262005098922950770),(1127,851283145856974962),(1134,70730646877534465519370282),(1136,569518308771681508285745709098),(1138,571994192503022884788084400151),(1140,579425458482892557694504747046),(1145,30226244908197969763115042),(1150,2028466292051120262599944521924640),(1151,396360202884530208),(1153,7600896276281699024928),(1154,4243233054552609906714),(1155,12765664862997775073291),(1157,1026942225639678146),(1158,14564303000),(1159,4243161012903638188054),(1160,1504246261309063238),(1161,183623744045126),(1162,702641815480746017),(1163,196819561537571),(1164,1040440377856114857),(1165,129207314800721),(1166,13893189833),(1167,118761685901513),(1168,14430101705),(1169,8006706671093661196342),(1170,126454038577241),(1171,34088887386144),(1172,103916265455784),(1173,113813212446865),(1174,2373205349243847972272472651284486),(1175,986406530189901978),(1176,3449209),(1177,50583441104958),(1178,1026942225505468625),(1179,109412029908202684592807978),(1180,120409073991837),(1181,102265050841121),(1182,15638143153),(1183,8412692696941886718105),(1184,767579045237236939775961128998),(1185,3088737),(1186,481918149437308975),(1187,13893156945),(1188,6288274916705013683695291581448232),(1189,4243233078743140909098),(1190,206715971493976),(1191,13208693013371295645766),(1192,279249568330498086),(1193,3088695),(1194,102816485359786),(1195,34759975017706602023329818),(1196,282280555275775397087943393298),(1197,26599319789814406535397398),(1198,4161151015),(1199,3837386686476415598630),(1200,129206576603341),(1201,15369224225),(1202,86871082934302),(1203,96768768680071),(1204,107212988104737),(1205,100617259786279),(1206,409869901449396250),(1207,12483674175),(1208,927825092296556576),(1209,3481959),(1210,927841588460568607),(1211,564565645203929936007949082760),(1212,1058466873409683663),(1213,262471398731836522570574807046),(1214,1040456873416392902),(1215,932341339932147846),(1216,1026940026482221263),(1217,8412670175645416308881),(1218,32947139713123221101887532),(1219,113260369223761),(1220,3959816221),(1222,15704342561),(1225,56630218047536),(1228,129205167055014),(1230,11142297321521979711530),(1231,400864351462228000),(1233,8523422685585540047020),(1234,4026916896),(1236,10671570977),(1237,409860003831472150),(1238,517946946456313882),(1239,13960339527),(1240,1302555),(1241,96722109187342873920225336),(1243,34458186338704461325123616),(1244,127007485976711),(1246,2089335797133173826439968242941962),(1247,8412701699742960730266),(1248,66499000698567076326113426),(1249,7969714102104837218440),(1250,193520221216800),(1251,2629947),(1252,1044962122311065775),(1253,102816283861146),(1254,1044962122311327951),(1255,963850593868234838),(1256,56630754918456),(1257,66496823744058005826723980),(1258,2332724718724998253256490438705158),(1259,3514721),(1261,3481935),(1262,707150362641645626),(1263,968374537145278527),(1265,3416379),(1266,57180510732344),(1267,120410416455834),(1268,3481903),(1269,120410080518298),(1270,986395533261389980),(1271,2170465435547780508135207559380998),(1272,14765744323),(1273,11437499272096421175334),(1275,188030850195478),(1276,3449175),(1277,1292580927314640918),(1278,217903743633626957657296551958),(1279,3383639),(1281,2547999),(1282,963865987970179135),(1283,12064621012759039246370),(1285,127005875388591),(1286,1026942225773822146),(1287,117659958714422),(1288,3800425643785635618848),(1289,14315123807345938333762),(1290,48383813730336),(1291,134155183431741),(1292,193519885615136),(1294,103366643826827),(1295,125908511481958),(1297,14698373279),(1298,129207784546474),(1300,873798942822842502),(1301,842260551895662682),(1303,12550660235),(1304,1761475),(1305,12765561280205473407007),(1308,120407261962387),(1310,3383631),(1315,2028466291749516060052333485178886),(1316,3800425643785434152982),(1317,1053963273782313099),(1318,11806735945873339318304),(1319,127005875364010),(1320,963870386419859479),(1321,8486484121853924925523),(1322,8412557571358463352971),(1324,11140579377),(1325,196819494158374),(1327,1035945575932190859),(1328,968374534997622918),(1331,8633787858466026315806),(1332,8043618172539943247899),(1333,114363102445643),(1334,127005942538375),(1335,1053962173465280650),(1336,125358755668103),(1337,95662813724703),(1339,118211795427475),(1340,8670996659618042208395),(1341,102816686727315),(1343,3481969),(1344,113262785183791),(1345,8080547703228478865542),(1346,14295900304),(1347,127007553347719),(1348,127008761389254),(1349,11745411121),(1350,6494024117452704669832),(1351,118211460325511),(1352,87421711761561),(1353,12416630957),(1354,968387730479317127),(1355,14497276099),(1356,8486484158686758821927),(1357,3039543),(1358,65289669010057027776749704),(1359,564566551271195428713596698780),(1360,15638126793),(1361,102816753819802),(1363,113260302041135),(1365,2028404386284037923462673126735878),(1366,48383880814624),(1367,127008761110663),(1368,1693416687716180024),(1369,3416435),(1370,127005338452103),(1371,202317388120111),(1372,1040418382992457758),(1375,1035946125889749126),(1376,819742549328969744),(1377,1666447868322136114),(1378,127008761110697),(1380,8744783628215493673154),(1383,129207784136843),(1384,129207314800838),(1385,3506207),(1386,581900130816564151434351984796),(1387,927827290380279867),(1388,11437499272096421175318),(1390,27586958531725566733702461551460960173513735553030),(1391,129205167063215),(1394,163425616307353245215308726278),(1395,8412701701392093954202),(1396,66496823744058005491163275),(1397,13651108582383788974135),(1398,8412701701392228221122),(1400,810743601982406702),(1402,990912328639144083),(1403,11806956639297510801440),(1404,85772108242972),(1405,226504563097632),(1406,12685009069),(1407,11745444009),(1408,11585073225236054728730),(1409,11806704430571552440352),(1410,981886983818403975),(1411,102816485359770),(1412,119856968712281),(1413,8523332624588779700362),(1414,14698438810),(1415,810742502202261534),(1417,981886983817895994),(1418,1058466323049865370),(1420,196819494387782),(1423,3449191),(1424,127008023109834),(1425,118211594215559),(1427,936836693155217457),(1428,96768768565387),(1429,1585317101915709472),(1432,118211594543239),(1435,127005942538415),(1436,206724628545592),(1438,1695939),(1439,12618523262569463603279),(1441,1035928531555958918),(1446,100617260753031),(1447,465522895143708307142464802077541291606022),(1448,3367551376800435435113348226649338853659590690),(1451,127008023134343),(1453,1058466322915647686),(1454,14430126281),(1455,120410617782426),(1457,310372248648528833011484091986929035346056),(1459,37887480772766443279360019608707891336),(1460,127008090284233),(1461,8375664079363223412871),(1463,34088887451680),(1464,120410416423051),(1465,12550660243),(1466,8043744286519219970071),(1467,262473514573395310948597170186),(1468,873794544776331398),(1469,10671595665),(1470,564565645462391544464620978314),(1471,127008023134415),(1474,127008761258150),(1475,3506223),(1476,129207784562893),(1477,10671562897),(1480,102815075917981),(1481,102815008792721),(1482,121508585685146),(1483,175925887361056),(1484,247606446115877198397983440924),(1485,202317388120143),(1486,1035927981598785670),(1487,193519348686880),(1488,100617126535303),(1490,986403777719517217),(1491,12322906976431257542726),(1492,2068998919981883390543564107759622),(1495,14497275987),(1497,12214255646),(1499,4462667441651496664702395689869452),(1500,94904624852840169098043423),(1501,8486322008206566809616),(1503,34088887451696),(1504,481917599077490714),(1505,1058466323519627465),(1507,120409074057373),(1508,282280554095039643588122443799),(1510,109413756493959),(1511,202317387915311),(1514,119857371365409),(1515,118761685901447),(1516,128653464518689),(1517,8670996655768946098330),(1518,14429134919),(1520,1026942224498704541),(1521,11812593703),(1522,1666456664415027250),(1523,1040455772629491847),(1526,118761684885575),(1527,58639802157848032093347903),(1528,1589804757080735776),(1530,100617462104217),(1531,127008090284167),(1532,14564376781),(1535,1044962121573015718),(1539,14698143883),(1540,7158178974896976421002),(1541,846816880043695580120248672326),(1542,7932942225992777457819),(1543,517946396431958042),(1545,783706608773414975),(1546,102816082665617),(1547,1058449279075721355),(1548,1058466873409249419),(1549,7748434238013682426003),(1551,101167351947411),(1555,837756952133451792),(1556,8486430098997750652960),(1558,8412710713539151020189),(1559,15827824379233628250182),(1560,12765664862997775466522),(1561,13651113095329265180691),(1562,87421711761553),(1563,8560329705972183711912),(1565,1035930730914758803),(1567,202317388111952),(1569,986402681496109195),(1570,13577844094016214917191),(1572,1302561),(1573,7969817691493806317713),(1574,968389381022015641),(1576,12482723873),(1577,102816082665626),(1578,166029410254886),(1580,986391133470056605),(1581,129207314809039),(1582,1062970472500002995),(1583,71032804635587153480974530),(1585,14497112150),(1586,13893156939),(1587,10671595673),(1588,8707921672962785812686),(1589,1842027226665984034),(1590,986399381686542483),(1591,569517707961641409315949715604),(1592,6973711533054328791094),(1593,8412701696994047139994),(1594,14430027865),(1595,3039294),(1602,129206509478033),(1603,86441553801713007995387935),(1609,68916852360328629752225946),(1612,32039412254177977467813894),(1613,127007486197895),(1614,13355924648406880313355),(1615,1040455772629557383),(1617,120960977551507),(1619,127008090284239),(1620,1040449725315375251),(1621,1040455770481967273),(1623,70730646931632093517660294),(1624,71032730812578761746538634),(1626,113259898847289),(1627,463919144828715033),(1628,8043708259925788049435),(1629,103366643761299),(1630,69823878784447326914625681),(1632,8634004010904221769771),(1633,8634062630277010899082),(1634,124807254859944),(1635,127008760987814),(1636,100066161795102),(1638,129207784399021),(1639,129207784300717),(1640,517963990765379610),(1641,810743601982406719),(1642,481918149437284378),(1643,819754099772031039),(1645,1491007),(1646,1058470170803527855),(1649,129758144512139),(1651,202317388111920),(1652,202317388111919),(1653,7969898749689559416977),(1654,1441184320109928477),(1655,8633859946850014077069),(1656,96722736381154319212675104),(1659,15638143161),(1660,13355929156955920621615),(1661,1245217),(1662,233651523108934),(1663,856711332602670283501880361034),(1665,1026919682631098536),(1666,129207314800841),(1668,927828387811303455),(1669,102264782405689),(1670,1058472370632253579),(1671,1597526),(1672,13355924648408021327914),(1673,119860592590929),(1676,8412557571359201657000),(1677,1026919682631073959),(1678,104576031409769848825667615),(1679,65893947393870761792094364),(1680,206715971493944),(1685,57179973861424),(1686,127558851780647),(1687,3367551376800435427685103380448792050972033058),(1688,68915671629080378624761991),(1689,8043618185727237677083),(1691,963870386016215063),(1692,8633913996085943459883),(1694,8043483057952845250653),(1695,202317387923503),(1697,1035926881885814886),(1704,129205167055017),(1705,91268593016903),(1708,1294399),(1709,101716705263788),(1710,7674629255567074533516),(1711,8117414156033902870561),(1712,118761685672083),(1713,400864351462096913),(1714,3383358),(1715,34088618950688),(1716,10884029392041627942946),(1717,193520220766225),(1718,102815008792729),(1720,67133518563449852033142546417290903586),(1722,102266795671609),(1723,14942159963120948469778),(1724,1044962121572802695),(1725,35365286531785604236451874),(1726,1040455773166362759),(1730,193519952715808),(1732,1396146124410445865),(1733,269902968788123807254300688418),(1735,102816485187731),(1736,13873626945170107203636),(1740,100066027577372),(1741,7600900817820719300686),(1743,891803995953307783),(1744,12765628834200420999194),(1746,7018293144695921571928420030791706),(1747,13825605713),(1748,101716571005094),(1749,12215058489),(1750,12282355879),(1751,95667712679960),(1754,564566551012904980684949651611),(1755,123616354679158742280585245),(1756,15369650290),(1757,100065222270992),(1758,783705504160907296),(1759,7158178969948368552070),(1760,12349530287),(1761,65889888668765151050661916),(1764,927843788423381039),(1765,927843781712404511),(1766,8043708243427744768027),(1767,25233760344),(1768,1261631),(1769,12282282041),(1770,3408030),(1772,7674768860558251925640),(1774,846779545893945483),(1775,396364601467912254),(1776,8117346603139205382289),(1779,8080601748622762098766),(1780,886435798775263908915116195919),(1781,66498483964537087903039633),(1784,8080601732130087682126),(1785,199027308986435),(1786,15089887045796214743074),(1787,226505569992736),(1788,118477903405421912725274630),(1789,16616952421096962606098828193041743903),(1790,720655664368648241),(1791,120410080764061),(1792,7674566196924947456136),(1793,12987345580990401036320),(1794,10470162465),(1795,8634098644228005576842),(1796,206715166056503),(1797,102815747006621),(1798,59485062437019639940397353020015870024),(1799,113261912113209),(1802,56826413324833400894414988),(1804,15369732284),(1805,539769061058762446553242501160),(1806,8486322015906839584791),(1807,86871619608606),(1808,1062978719843836079),(1809,12765628834200219279389),(1811,1026919682966642856),(1812,856725236208822013031818412063),(1814,13872987473606244515896),(1815,10604445729),(1816,6641625099887354978334),(1819,32438411829274),(1820,102264782659642),(1822,1035911484024758359),(1825,1612345298024603689),(1826,8486470663288825249975),(1829,127008761372879),(1830,1058466322848514192),(1833,1058470170803527819),(1834,8634112156672665083962),(1835,47834125025312),(1836,91277847448039477437923375),(1837,1035937327380496551),(1839,1040455771018895529),(1841,12765556771658043711519),(1842,104576326557677776622018591),(1843,8523269561548874596490),(1846,7158178974346951868550),(1848,7932942225442484772927),(1849,11584825526706189361181),(1851,13577839586018541125680),(1853,963869287847886937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577099 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac44f283e70aad 0x4ec44588951b56 0x10f429a8931028a 0x7d428084f10cde) (w 0x225c446893f07cf 0x18b23f6c1fb0a52 0x223c0b8c1710782 0x248c0c687cb08f2)) (q (w 0x22343f684990a46 0x7ec2948145112e 0x148e28081f50cde 0x225c446845902e1) (w 0x150a0b8c1fb0a52 0x223c4208899167e 0x223449f849902e2 0x1404278854b112e))) (q (q (w 0x45429a89f903ea 0xf9c0fd8523028a 0x30606081fb0a52 0x5140c681651245) (w 0x3020b8c0c1121a 0x121433741fb921a 0x1f2c66d81f50a02 0x2fc0a281fb031a)) (q (w 0x1d6c433888e817f 0x18842f4889a828b 0x223c19a84ed190a 0x1a402080430f96) (w 0x1d1c4f1810900be 0x51406041fb8a6e 0x336c0fa866f08da 0x119c4ba41458a02)))) (q (q (q (w 0x20ac337846d02e2 0xf9e0fa850119b6 0x100423f807d0ce1 0x6c0b883e70f96) (w 0x224c4d581fb0a9a 0x2224278866f028a 0x2254280882b017e 0x3040fa888b108e)) (q (w 0xb2a05fc15719b6 0xd040a682e5014a 0x7d450a888e8183 0xe8c2ec8470828b) (w 0x282c19e8a4e82e3 0xf9e092861a83f7 0x21f2238c9990b2d 0x27fc0b381430252))) (q (q (w 0x1fac0c18d850eaa 0x171428683b302aa 0x1ee443d81dd041a 0x83605c813f1b5e) (w 0x48418581e71825 0x2bc468c8a551546 0x1ee444080b9041a 0x8363dc88811346)) (q (w 0x11fe0f184710ee5 0x11c610684710405 0x7945b98171033d 0xf9c2d8847103b2) (w 0x215a0b8c20d08fe 0x28ac618875d0812 0xe12106c0f70242 0x142450843e7862a))))) (q (q (q (q (w 0x230c5f787fd19f6 0x16ac4e48d430312 0x16a42d786cb0936 0xd8c4558e7110b6) (w 0x23b40da81bb0372 0x35641b188ab1446 0x6ec0da8cd719a6 0x6fc4a844718372)) (q (w 0x148e2a5866a88ff 0x1222ecc47116dd 0xb246dc462d852a 0x1ff2164c1bb10a2) (w 0x3dc0c189631522 0x262466a8927103a 0x170a0c1c4710172 0x11c42d585a908fe))) (q (q (w 0x42c476447f850e 0x72c33585610352 0xd241a5881d0386 0x26245e08951068e) (w 0x86c23f8d43128a 0x16bc2d4823911f6 0x22fc43085ad0b3e 0xa1c428829d1156)) (q (w 0x6ec0da84710172 0x1edc3d9410b8372 0xc344e8850117ae 0x1246d680050612) (w 0xebc1d685af0c8e 0x27246a184710b5a 0x6e416485a90b56 0x258a23fc1bb036a)))) (q (q (q (w 0x26dc365c16902ca 0x350c23f86b11cf6 0x6ec164810b1392 0x6e42d781b50b52) (w 0x11c445f85ab0b3e 0xa1618a82848217 0x2724129c2530091 0x1ed2164c5ab0b52)) (q (w 0x152c400847f91e6 0x143c1a383490cd6 0x167c2d7878b0bb2 0x11c445f88610b5a) (w 0xbc40da81bb0d7e 0xb2444b459f8372 0x42c45586cb0b3e 0x1a9419683788593))) (q (q (w 0x152c2b08d4311da 0x1e4c0df866b0b86 0x14d44a8881d068e 0x16bc2d489890306) (w 0x6d414385ad0b56 0x2e410d81b90376 0x1e54024459f88e2 0x1dd40e48441112e)) (q (w 0x16c42c7853712a2 0x6e40dd81b5050e 0x238c23880b90436 0x315436a8ba68883) (w 0x235c0df83b308ee 0x23dc50f85c30b82 0x16ac2d488ed0882 0x238c23880b90436)))))) (q (q (q (q (q (w 0x158433544418b3e 0x26240c1881d068e 0x8e414388fb0882 0x16bc2d482c90172) (w 0x22ac23881b90b5a 0x2964400410b8216 0x2a3c00081ed112e 0x10ac46b846d139a)) (q (w 0x275c23885ab091e 0x6d40bd8b0f15a6 0x42c2d481b90376 0x272400041838d96) (w 0x2dbc13d86bf1742 0x152c70c8347070e 0x6d436585ab0306 0x359438081b90376))) (q (q (w 0x20c1c4710b52 0x235c4e686bf17ae 0x16a4278848f0a02 0x6ec0da843b0b56) (w 0x35943aa86cb0372 0x148c23881830172 0x60c05c89a5068e 0x11c42d685af0d96)) (q (w 0x27240c780008307 0x269444b88d70172 0x39ec0bf8285142a 0x19ac1a3835d103a) (w 0x16b42d585af0b52 0x60c42d810b08e2 0x60da81bb0372 0x6ec73d42c98a96)))) (q (q (q (w 0x13c40c181b9036a 0x6d616484710307 0x5fc4b18c591039 0x6d608581b502d2) (w 0xebc1d685670001 0x258c0c14001836a 0x1ed20c1c2c908e2 0x2e4c3ed8185090a)) (q (w 0x42c16480010306 0x13c0a5400188e2 0x634574404b8096 0x60e0e481388217) (w 0x12e0b4804b012d 0x2ca0daccc90875 0x6e61d5855f097e 0x24fa0ddc0010761))) (q (q (w 0x449a42c98002 0xebe0008a0c875b 0x25f21d8c00116f9 0x43b144418002) (w 0x4e000801288e3 0x22007c001001d 0x448540098002 0x159e0008c2c8abf)) (q (w 0x29c22cfc0010c95 0x45f045a98002 0x16b6000876c8b57 0x1ef22d7c001137d) (w 0x457645d98002 0x1afe0008ae68c97 0x3462365c0011301 0x469846d58002))))) (q (q (q (q (w 0x101e00084068eb7 0x1c123b1c0011345 0x46da47058002 0x1ee60008d028edb) (w 0x8aa3dec00118e5 0x4649422b8002 0x1f8600087e08fb7 0x6f23f5c00116cd)) (q (w 0x454f41bd8002 0x1ff60008b628fdb 0x120a40ec00114a9 0x471344838002) (w 0x214600089829083 0x317a42dc00114f1 0x468d48618002 0x21c60008ac890cf))) (q (q (w 0x2f6a440c0011979 0x445848978002 0x39e00080e69157 0xf0218fc001063d) (w 0x434b43c18002 0x1ab600086ac8d2f 0xe2a458c00112ed 0x4173438b8002)) (q (w 0xb9e2d684988003 0x27da17ac2f51acd 0x2baa45fc8b701b2 0x22ca461c393072a) (w 0xe4473148d780e6 0x26c441748e38726 0xe4c1c888e309da 0x23de2e48b3891db)))) (q (q (q (w 0x5a40bb8165105d 0xc1247dc87510d6 0x31dc461430583be 0xe4c1c7821c9187) (w 0xc7a485c8b71213 0x3414325490d8a42 0x11c2491c4b30846 0x1d34476447187a6)) (q (w 0x24d622c81890aca 0xe3c29a8b1f1631 0x11640c4893f872a 0xd8c4614963918a) (w 0x23141b1893e9187 0x26646f9493f913e 0x16f448881bf0c12 0x2c7c4ed87790b6e))) (q (q (w 0xe441c785350ada 0x22cc46288fb072a 0x37da49fc93f12c6 0x244c23b817f147a) (w 0xe3c2a585611022 0xd9449f49638722 0x32ac4338cc6927f 0x1484119870b199a)) (q (w 0x227425c8b1492eb 0xc540bf8b0292ef 0x1c2410889391022 0xe441b285330bd2) (w 0x22ca4bec8fb072a 0xe441c7891316fe 0x1d0448584b3127e 0x227c1b185650e62))))))) (q (q (q (q (q (q (w 0x1592485c8c912fa 0x4b445d497d86ca 0x2ad407b86ff09da 0xe4c1c88233099a) (w 0x6dc4aa800e899b 0x84455a86ff15fe 0xe4426688c90bd2 0x24fc1b282f1072a)) (q (w 0x133647d897d0e9a 0xa744aacc770c51 0xd941c98395099a 0x1334461889e899b) (w 0x48c27688ba899b 0x22fc417816701ee 0x1d343a083930722 0x48e49f85ad12fa))) (q (q (w 0x244c45944cd899a 0xe441c784cd117f 0x1bfa266c97d0e62 0x23ec091823517ce) (w 0x22fc49f84cd0a42 0x25f43988391071e 0x218c476889e8247 0xfe42a88811156a)) (q (w 0x17a4108890b1176 0x1d3426681231192 0xe341c8893f12fa 0xd9447d8393072a) (w 0xe4c1c78dde8247 0x11dc283845e87f3 0x22dc1c98391071e 0x48c44582ed099b)))) (q (q (q (w 0x14d44fc8908917f 0x22fc44f83631187 0x1fdc32448bf916e 0x292c38386ff105e) (w 0x1d5423b89630a86 0x2c644628b57147a 0xe44489872d163e 0x48c4458395071e)) (q (w 0x1a9a383c8bf0966 0x1e3437f86fd0852 0x23145ab87070a42 0x244c3968b1f1632) (w 0x222c1ca8391071e 0x1bf645f84b30246 0x12cc4bc83ad18b5 0x1c1e37e88b3117e))) (q (q (w 0x178402383ad1885 0x2cc437f84251496 0x1bf4459870704e6 0x48c44588bf0966) (w 0x1f0c01d8e06808f 0xc1c0ff8521198a 0x1f0a01dc62b0586 0x1d0c37f886706b6)) (q (w 0x7fc0f3803b10f2 0x222c31582c3060e 0x1cf458c403b8246 0xe441c7803b118a) (w 0x222c17684cd072a 0x14843b9403b8246 0xec49a889e84e7 0x133645980471176))))) (q (q (q (q (w 0xe3c4718cfd0e95 0x227c02388bb0722 0x13b201dc4cd0076 0x244c39587471362) (w 0x22ec1c98391071e 0xec41784cd008e 0xac41d84fc8077 0x1a4c37f80479646)) (q (w 0x4540898111021e 0x59c091888b0076 0x1d042848140821f 0x6240c385650fe2) (w 0xe4c1c7845902ca 0x22da266c10f116e 0x22dc283810f07f2 0x2fbc3f843f9821e))) (q (q (w 0xd8c44f838d0a12 0x48c445836710ea 0x11e461a87ce871b 0x227c089838d08be) (w 0x133445983f906c6 0xe441c7810f116e 0xe3447f410f8726 0x227c43a8e71116e)) (q (w 0xe3c1b1818906ce 0xe36091888b0722 0xec1c9839512a9 0xe341c8c29d0077) (w 0xe4e087881102fe 0xe541c785ef0b79 0x282c21d887487f3 0xc340df83f9118a)))) (q (q (q (w 0xe341c983070616 0x222c087881102fe 0xd34739410f8246 0xa7458f894e871b) (w 0xe3c462803b0a6a 0x222c0878d59072a 0xec42a1403b8246 0x157c34f438f883a)) (q (w 0x305c3f94393994e 0xec62d6803a872b 0x35641d888c3116d 0x43c41788d7021e) (w 0x35641c88a0a8763 0xec1d88875021e 0x67a01dc1231116 0x12a41fe80cb0256))) (q (q (w 0x10640dd40cb83c2 0x48e1cb83c7021f 0x67e26d85630cd5 0x5ce14781731acd) (w 0xe462db8bed0c51 0x4ba1d8c46f0855 0x101a097c5451946 0x2de453943f98a72)) (q (w 0x6f2203c8570e42 0x8cc6a88c530d56 0x10ae31881ba8833 0x25a222fc4ad0f61) (w 0x112c046446f802a 0x6145f88d6a88f3 0xec1bf847e8953 0xa3437d855108ff)))))) (q (q (q (q (q (w 0x23dc28944ad8516 0x6ec4558b68899b 0x22442cf44db9462 0x7643dc450987ae) (w 0x344a29cc86f0472 0x167e278866f0aa2 0x8e22f0c3a510dd 0xafc29c85e10406)) (q (w 0x12dc43c878908b6 0x180431b84210342 0x18c426d83a5144a 0x8e628485211462) (w 0xf5c544859d09fd 0x383c21d42bf97ee 0x136e435815688b7 0x116c21d80731992))) (q (q (w 0x1c403586708a13 0x7c5d445398076 0x1244282803f0206 0xec24d890f0b12) (w 0x16dc1f186548bc3 0xb8419345d18ba2 0x25ba170c30b027e 0xd8c1b288891b5a)) (q (w 0xc9c1708308864f 0xb861b283631112 0x222417081d50611 0xc9e1b1896f06ca) (w 0x25bc17081d51b51 0xc9c1b283631112 0xb0440e8e6683ab 0x7546ac81710362)))) (q (q (q (w 0xb06183836710ee 0xb040f189990051 0x75436481d51ab2 0xb063bf81668053) (w 0x277c0bd83090c0e 0xa60ea8d590052 0x356418482c10d91 0x288c6ac42c183aa)) (q (w 0x28bc0ea42e183aa 0x333444243279ab2 0xb8443e849b0f22 0x304c183875b053a) (w 0x7540c481bf064e 0xd9c44182c110f6 0xb8618480290b36 0x30ec17086c903a9))) (q (q (w 0x22f2170c02903aa 0x1b9c66187910936 0x6fc14e82c30eba 0xe6c45c88c707fa) (w 0x302418483070016 0xa40c48459145e 0x7541708a7b0582 0x31449640299ab2)) (q (w 0x1a94311801b0082 0x27e43c98d1109a6 0x163c3a587490ef2 0x1fa43ae820d0936) (w 0x11641b18a2b032a 0x754090812506ca 0xec0c483b91ab2 0x7540418d58818b))))) (q (q (q (q (w 0x11642cd8cb1018a 0x4a40928029027e 0x6242d88d5903aa 0x20c16180f08107) (w 0x143465b408383aa 0x6241dc862b037e 0x754014813f1b5e 0x8360bc8956818b)) (q (w 0xb06014813f1b5e 0x4fc6ac80751409 0x31416082e18052 0xd9c041887d1016) (w 0x754089812901ee 0xb8410640839ab2 0xd9c6d7887d1016 0x4a407b8029027e))) (q (q (w 0x3166ac81d50226 0x207c20481790cd9 0x7ec48087ff11de 0xa409f81890f32) (w 0x754089812901ee 0x7ec71e41799ab2 0x4fc0ea80c502f2 0x220a062c0830052)) (q (w 0x69431580f103ce 0x20c06282c30642 0x494014807506ce 0x35640ea81210252) (w 0xa46ac80750932 0x35641b281571ba2 0x1d628887688053 0x20e14e863d0a25)))) (q (q (q (w 0x395a062c4330375 0xa433740f18052 0x1a4082836e827f 0xec33784f108e6) (w 0xf8c13041798052 0xec014857d06de 0x1e7407b84188313 0xbec50180b683ab)) (q (w 0x2a845ff41fb8052 0xb061328b42841b 0xf044bc844d18b5 0xf6434e849d0ec2) (w 0xb8605580a9002a 0xbbe01482ef0e6d 0xa401d827d12a1 0xc9e0148a7284fb))) (q (q (w 0x2f921b1c02909e1 0xa429843658926 0x1c08b81ea86cf 0x1eba0f5c00d002a) (w 0xa41c443c18052 0xe1e01483868713 0xbea05bc029016d 0xa417e42fb8052)) (q (w 0xe16014838485fb 0xbe2239c02909dd 0xa417f42f98052 0x134e01d89ee85ff) (w 0x256a277c0290a4d 0xa42bd44f18052 0x14460148d648a1b 0x14ca289c0291265)))))))) (q (q (q (q (q (q (q (w 0xa429a45278052 0x14ce01485368a63 0x15b229ac0290ac9 0xec00145378052) (w 0x159601d867e8007 0x10522b6c03b0d05 0xec2ab44158076 0x15ee01d87128aaf)) (q (w 0x1c522f7c03b1425 0xec1d046078076 0x188e01d86708743 0x162231bc03b0ce9) (w 0xa43dd45898052 0x2e601480b88cab 0x2b9216cc03b05b1 0xec292466d8076))) (q (q (w 0x19be01d89bc8a4b 0x1d1213fc02904fd 0xa43da46718052 0xf7e01483de8ceb) (w 0x19fe014803b15b9 0x35da341c029124d 0xec082469f8076 0x1a9601d8aaa820b)) (q (w 0x252a080c03b0201 0xec4c246e78052 0x1bfe01489508dfb 0x25722aac03b0aa9) (w 0xa44b647078052 0xdd601d83748e27 0x1c5601d8029136d 0x34ba396c02913a1)))) (q (q (q (w 0xa44f2473d8052 0x1a2e014868a8e87 0x1e2a3a2c0291429 0xa44c947498052) (w 0x1d6e01489fc8e97 0x2c0a3bfc0291499 0xa41bc47898052 0x1e2e0148b5086f3)) (q (w 0x114a3c8c02915ed 0xa46b344538052 0x85e01d82168f33 0xc3e014803b061d) (w 0x29223d7c029133d 0xa46fd47b18052 0xec19947b58076 0x17a601485e88667))) (q (q (w 0x15a23ddc02919e1 0xa424a45698076 0x1b7e01486de892b 0x19e239bc0290e6d) (w 0xa404f46798076 0xa44b8409f8076 0x1fa60148dbc8f9f 0x358a3f8c02916dd)) (q (w 0xec47947f78052 0x4f601d813c9017 0xa5a167c029059d 0xa421d42978052) (w 0xad601482b48877 0xdae01d802906d5 0x127a408c0291a55 0xa452c449f8052))))) (q (q (q (q (w 0x1f6014807c903b 0x83a391c0290e45 0xa4110420f8052 0xec1b742218076) (w 0x30e01d80c286df 0xfa207cc02901f1 0xa413043e98052 0x1e1e014878684c3)) (q (w 0x6d21c0c0290701 0xa441141b58052 0xa1601482849047 0x15a1f3c02907cd) (w 0xa424840578052 0x20be01489028923 0x2382295c0290a55 0xa4474486f8052))) (q (q (w 0x21de0148bbe90eb 0x51243dc0291291 0xa408341458052 0xa427441078076) (w 0xec01488fc89d3 0xbd601482f48077 0x5ca14fc029053d 0xa420341738052)) (q (w 0x12a601484a8880f 0x12b223fc02908fd 0xa448744ad8052 0x167e014859e90fb) (w 0x142222dc02908b5 0xa42f045098052 0x178654580b88053 0x1382441c15514d1)))) (q (q (q (w 0x5b42b444e1846e 0x11ac1d9821c82db 0x27e424c8493084a 0x16ba2b4c4b30a62) (w 0x15b2442c4250022 0x22a445c01b01a2 0x2dc432543f187e2 0x15a621280110ad2)) (q (w 0x19ca248c4930921 0x122339c425000a 0x1e8c09685450726 0x15a42128011000a) (w 0x14590867c8f47 0x1e8c2b48425001a 0x204432981408cfb 0x14d424f87410876))) (q (q (w 0x2e4603846d012e 0x124c24c811d009a 0x19f42a0846b0766 0x221414c8885084a) (w 0x150448e83ae8a83 0x9a2a0c4250022 0x6fc42d88750f42 0x293c13c827b0b36)) (q (w 0x13408e8b29012e 0x150423585af0766 0x442b48c070f46 0x6c40f64541884a) (w 0x140268b9c83db 0x15a62a084251642 0x1a0c1c2828f1b75 0x1e8e29387090cfb)))))) (q (q (q (q (q (w 0x109400885690b5d 0x34dc283875a8ad3 0x136419284cb1086 0x44428817d0072) (w 0x126423383b3123a 0x34093811d01ee 0x1345948aff0a82 0x1094002856908d6)) (q (w 0x294428387368073 0x21424c864b03b6 0x4401c8a850ad6 0x49c23383b3123a) (w 0x15a42358b290a82 0x27ec3ce4039884a 0xe42d7408581b2 0x50201cc4250022))) (q (q (w 0x1b5c293417d941e 0x21c42ac87c083b7 0x216c2fa8d0d0b36 0x221402684250022) (w 0x1d840008a5e8ab3 0x1504442812d0ab2 0x1c9c2fd84108ad3 0x22242b68cf90bd2)) (q (w 0x211c205889b1a72 0x14cc3ba80d901a2 0x20343ac88888823 0x1a3c08e80f71a72) (w 0x1504442812d0a4e 0x15ae01c80b90ab2 0x15b42e6871d04fd 0x22b442587df0392)))) (q (q (q (w 0xd344d645af920a 0x33c2d788af1042 0x2c7c00d84110ad6 0x11642b485310b12) (w 0x47407b803d0a52 0x4b42ac80390172 0x129a208c541110a 0x1a9439983bd0036)) (q (w 0x1d0414184990cf6 0x416982a70496 0x161c66a85350dfe 0x20b410d81c9120a) (w 0x20e4412883f107a 0xa0e3b085291056 0x7242d782ab05fd 0xdc445688af00da))) (q (q (w 0x14c458f85270dda 0x15a433984e502b6 0x1564141841103ea 0x2e42a0803d08b2) (w 0x49c09680f70072 0x47404b415b910a 0x192a141c885024e 0x1e4c42d858d1586)) (q (w 0x24141548531107e 0x3dc01c80b90022 0x10942a0882b123a 0x22140968127105a) (w 0x2ae41a68cd4854f 0x2e4402882d054e 0x4b408e80f70072 0xe6442815b024e))))) (q (q (q (q (w 0x5f2153c4af0c95 0x124c04285350e82 0x247407b80110c96 0xe4141846b0766) (w 0x10940ad8b210932 0x162201cc8850a82 0x1bcc3e8408581b2 0x328c01c81a50072)) (q (w 0x5f60f1829e82b7 0x52a141c4b30a85 0x2f7452d43718156 0xd1c3f844118e5a) (w 0x196430f82fa884b 0x2e8405c44a7862a 0x10362068c9c895f 0x190c05882a305bd))) (q (q (w 0xe8435a83490632 0x2c60e786c30c6e 0x11619780450661 0x73e30282f30b11) (w 0x1102151c6230cf5 0x20b216fc3a3072e 0xd840a942f382ee 0xdf4197433180b2)) (q (w 0x149c344868f15b2 0x902197c2a90a62 0xa1c37f42418ee2 0x11022a0c21106fb) (w 0x6841d18397034a 0x83e107852a8747 0x2e40e4837d0171 0xe8c39282111092)))) (q (q (q (w 0x3dc69e837886fb 0x217c4e781671726 0x2a0400b828104de 0x9041be82f1167a) (w 0x6841cc839b034a 0x7242a040178172 0xe6412088271092 0x1c9400b81a50342)) (q (w 0x22d200bc0b90746 0x100a120c1a1167a 0xe0c28685050a06 0x1d041dc86550936) (w 0x372137c5350e9a 0x15b4351826f06d6 0x303c2c382ad0c6e 0x8cc42681091356))) (q (q (w 0x14dc3bc89371196 0x68438d81950422 0xe8c3928241002e 0xe6c55f40dd90be) (w 0x36419987b084df 0x1f42b6826f139e 0xff4424875d0812 0x116438d8195104e)) (q (w 0x5c29a89d71656 0x9041d187250342 0x140454b426f90be 0xac46438179139e) (w 0x26c16980030db6 0x4244d585870de2 0x14d4346826f109a 0x90438d81950422))))))) (q (q (q (q (q (q (w 0x1a406e81a110be 0x1eca001c24100de 0x1baa06ec23f03da 0x6841cd81a505e2) (w 0x654024888c832b 0x17fa0cac1a10746 0x7b629a84090e62 0xff40bd875d139e)) (q (w 0xe8c3928241032a 0x684001883110be 0x141c32a4195802e 0x303a137ca61139e) (w 0x9bc42482b19362 0x24dc4658233109a 0x20c40ca85370ef2 0x1c9412082110006))) (q (q (w 0x68400b885f0746 0x68200bcc490007 0xe001801712d2 0x275c4f8854b091d) (w 0x90400189690a6a 0x15844f640178342 0x38dc3a9419593e2 0x84458680f7022a)) (q (w 0xe6c00b8281109a 0xe0d080030732 0x5e18b80c903f5 0x5a0d0c3a7166d) (w 0x271c1f340178552 0x4141b7426f9602 0xdf656f80b886d7 0x15bc34186a90279)))) (q (q (q (w 0x4f656983630cea 0xbd21c1c0430cf1 0x8a405c42f58e0e 0xf8c311836e8747) (w 0x40c2968911003e 0x18dc6fc410380d2 0x5e428785ee874f 0x1dba1f1c069020a)) (q (w 0xbc17544418522 0x14ae05e81ba8a1b 0x6a2296c9b90171 0x72420845418d3e) (w 0x15662a380b88823 0x15a627e883b09fd 0x15ae04884510111 0x2c0b48dd90591))) (q (q (w 0x38bc3b7802f012e 0xf3454e456d9892 0x16c02c81bb0012 0x3cc05e808b0016) (w 0xbc2b6850d01da 0x5a471780970ede 0xbc71743cd9892 0x2102144cc490512)) (q (w 0x15b613b8279040a 0x14f42ef830b0649 0x8146ad825b0cd6 0xac227856b0ada) (w 0x13ec27e81bb0372 0x3b405e88510e1a 0x1c0b4850d01e6 0x25c14483cd0016))))) (q (q (q (q (w 0x6e66248e2f0ede 0x171412dc2970171 0x2410281ff12ce 0x33dc198815305d2) (w 0x25c236816901ca 0x1dbc16484510abe 0x38bc0dc83cd0016 0x5a42b540e59892)) (q (w 0x7f401643318ede 0x2ec1b080090662 0x38bc04b816901d6 0x2a241ef81ee83fb) (w 0x19ac31e853d0b8e 0x39407580bb03fa 0x25c144816909ea 0xb24227855f0a02))) (q (q (w 0x6e41e6800b0a3a 0x21fa072cc491c5e 0x1404236866b0c7a 0x15ac13d855f089e) (w 0x7bc0b482c90512 0x6e407284ff07ae 0x2c624876f1c5e 0xa4c12d41fd879a)) (q (w 0x5a407580bb0012 0x3ae3b780971c5e 0x3ac17482050011 0x15ac1eb81fd06c2) (w 0x11b40b480e509fe 0xb243b780970512 0x2c6248e2f0372 0x4645d240e5879a)))) (q (q (q (w 0x27aa075c097096a 0x394075853b023a 0x81407941b9812e 0x3c01b808903fb) (w 0x2f46f082c90376 0x12c08e841f0176 0x3ac29d856100aa 0x25c71780e502d2)) (q (w 0x12e0dc83990ede 0x45448a40899352 0x12c51c8089024e 0x119a025c0e502d2) (w 0x2d740dd408990a2 0xd449440eb9462 0x12fa076c0ef01da 0xeac226845113a6))) (q (q (w 0x12fc1d5848a81df 0x270c05586ac823b 0x47608e8238824f 0x6e61b0835f001d) (w 0x1024395874719fe 0x15408e8bd9174e 0x13d462581270a76 0x25c23681690926)) (q (w 0x8640258bd50ede 0x3941ed83970766 0x4766248e2f07d6 0x12c5ea846d04c1) (w 0x96e62483b30432 0xc2c34982b710d9 0x2f6411c8c690b7e 0xb24228844f04b6)))))) (q (q (q (q (q (w 0x5a408e84fb075a 0x312402580971c5e 0xfac07283db072e 0x42e05e810a823b) (w 0x96e07780ab097d 0x303c07b80ef09f5 0x148424584450422 0x2f64179816918d2)) (q (w 0x11b41d981f504c2 0x3941ed8bd50432 0x3124717809707d6 0x113c24540ef8096) (w 0xfac08e80ef0513 0x1e4c297891081df 0x14d42988c0f0e62 0x3bc16484450422))) (q (q (w 0x31a42c685210552 0x7d41308bd90512 0xe5c1f583db023a 0x38bc23680e50766) (w 0x8640258bd505e6 0x1a5c13b40ef9892 0x37f208ec1a103c6 0xd1c0dc8877006a)) (q (w 0xc541b3863d0cd6 0x1dbc04b8e2f02d2 0x24640dc866a8513 0xade544859d0b8e) (w 0xadc174c0e50091 0x12dc29d828903ea 0x3940b484ff04b6 0x14742af8501012e)))) (q (q (q (w 0x38bc164844f08a2 0x96e62480ef0096 0x13f2138c2710171 0x3bc624846f04b6) (w 0x16ac076866a81df 0x184469085f90c7a 0x172c28887850f3e 0x1dbc0b480491992)) (q (w 0x25c71780bd08de 0x394076c1ef02ee 0x122442882c9194e 0x38bc3b7846f090e) (w 0x3be077846d1892 0x3b4233810f01b9 0x2e42c18777173a 0x7d466484110e5a))) (q (q (w 0x14c458f81770092 0x31240f780ef01ca 0x3804458853a81bb 0x25c06e83a5006e) (w 0x3bc3b780e502d2 0x37607784631892 0x32145ec8b271cb1 0x149c36b82e903ea)) (q (w 0x7bc17981690172 0x147c28e81bb00b6 0x25c077876f08de 0x4a076cc4901ba) (w 0xd422080a306be 0x3b4045808f0906 0x3940b480530a76 0x14740dd805b0096))))) (q (q (q (q (w 0x3bc3b7846f0a3e 0x38bc62480dd012e 0x1a1430340a39892 0x163c3878b1881bb) (w 0x13e2076c531163e 0xe9429d83db024e 0x5a42f887b70842 0x11bc3b7809701ca)) (q (w 0x43c2fc8b9a821f 0x166c2e580ed17b2 0x8640f785110f0a 0x12c62480a319f6) (w 0x10c434b808e81db 0x2e4117845706be 0x24dc2f1821b0bf2 0x5a45ec858f0812))) (q (q (w 0x16c10c8bd505e6 0x2afa087c0970ede 0x338c29d80b506e2 0x16ac02d810f0c02) (w 0x1dd4076851f0592 0x1dbc23781ef1baa 0x3940b4859b012e 0x28c0778c490096)) (q (w 0x180422b40ed99f6 0x9ec43b410f8842 0x3dc02480e31992 0x347467f84ed068e) (w 0xb240878bd90812 0x1d3423780e502d2 0x38e3b780550a6a 0x38c27e83f107b5)))) (q (q (q (w 0x3bc0b48abf0926 0x12c5ea82f30166 0x127429d80550432 0x25c07280a319f6) (w 0x28e624876f01da 0x38e04580350371 0x13ec0dd80ab1bd5 0x16aa076c0b514ee)) (q (w 0x147c675410f802a 0x178c26284a4824f 0x1d343ba816109da 0x115c2fc85351baa) (w 0x22745ec84310812 0x3dc04a800d0b62 0x357212dc21917aa 0x98c4d681f51416))) (q (q (w 0xd4a131c34702d2 0x100429a87310e9a 0xecc12d826308ae 0xbcc5ea84ff0432) (w 0x3dc05580a91952 0x43c02d814b02a6 0x5a427281270376 0x540778c490096)) (q (w 0x1dbc05a80a314ee 0x43e62480971892 0x13946318b690b55 0x28e62480970146) (w 0x4ca093c4750171 0x12c077816901c6 0x394087853b00aa 0x28c624876f012e))))))))) (q (q (q (q (q (q (q (q (w 0xd40fe809282a7 0x15407781690372 0x1dbc072810f0a76 0x8ba049cc49012e) (w 0xdc00781bb04be 0x24c045808f006a 0x28c0a980bb017a 0x25c3b7853b00aa)) (q (w 0x3940b484e518c6 0x43c0778c490096 0x25c0b48bb6806f 0x147c2d5404b8ede) (w 0x3bc025809708de 0x394087853b00aa 0x312401b876f012e 0x1dbc29d805501c6))) (q (q (w 0x3940b4810f012e 0x312471780ef1892 0x2ec1aa8148806f 0x23e1ae8d5e8097) (w 0x385429d811b1bb9 0x3940b4805906b2 0x1dbc04b8e2f006e 0x24e1a1803680b3)) (q (w 0x24c04b835d006d 0x24e01b80970236 0x1bfc0e48b6903dd 0x5a41f98c4b03ea) (w 0x23a051c76f1c5e 0x2f405181bb089a 0x22c13d82050ffa 0x8441188a8d0172)))) (q (q (q (w 0x12c00780350126 0x38bc01b81690236 0x164237876f012e 0x15dc10287ea801f) (w 0x12c0a58013006a 0x3c29d8117016a 0x38bc01b80e502d2 0x164237876f012e)) (q (w 0x4c15d845e801f 0x2d467580350376 0x14ec16488b1022e 0x164007805500b6) (w 0x38bc04b876f08de 0x3e01b80e502d2 0x3c21a8d6d19f5 0x1b2c27f400f806e))) (q (q (w 0x2cac1f1401389fa 0xde28887551356 0x153c08183e30b11 0x14d428a86750e62) (w 0x21a446d874508ee 0x19d202cc98d11f2 0x3dc36f405b88ee 0x23e03782d88117)) (q (w 0x2e2049c2130df9 0x1bf430840a384ee 0x145428887850c9a 0x164205dc57d0a1e) (w 0x1bec05089f30b6a 0x15ec3b385550a9e 0x2860d486850e2e 0x2841508baf0c4d))))) (q (q (q (q (w 0x21a405d865703ee 0x2acc288879f11f2 0x140429386ed0a66 0x141c473850f0a2a) (w 0x183c32b40bb8496 0x2f4320847e817b 0xb3c3f880bb0cea 0xbc447c88690a1e)) (q (w 0x2ee288879f0e02 0x7e00e801f04fd 0x2e205ecd510171 0x4b411540e3844e) (w 0x3be62980b881cb 0x2e2087c34b0f15 0x75405c414b8cca 0x6e63c480b882a7))) (q (q (w 0x137a0eac4190171 0x24c434489f9094e 0x7f64ba80b883ef 0x41e5698107185d) (w 0xdba102c7bb0171 0x50c1f086330d7a 0x14d41b1813f0e82 0x8ae66e80b8844f)) (q (w 0x78c59b81a10ad9 0x1c4c64c8c308343 0x1d2212dc5350e9a 0x222c19942639992) (w 0x9fe11380290e26 0x14d413f874d0ae9 0xade3a288d88513 0x240445681090511)))) (q (q (q (w 0x20f443288ef14a6 0xb6628384988513 0xba64788869020d 0x15c1ef82db0271) (w 0x163c27483b70af6 0x10f42988b1f05d2 0x23ba16dc363027e 0x120409f4331844e)) (q (w 0x34cc483827e8667 0x2acc35085350e9a 0xa21a9c49b0a66 0x7e4350835301b2) (w 0x126424d85331566 0xd66507814486a7 0xe1a1afc79d1b49 0x141c38a436184f6))) (q (q (w 0x226444a871486e3 0xb1408c8c1a870f 0x105c44742c58972 0x35a443d439781b2) (w 0x9d613a80b8874b 0x2224406816d1125 0xf8a0b6c895108e 0x2cac4548889173e)) (q (w 0x188a1d5c53513ae 0x17bc20483ad80fa 0xede03488951136 0x12621e6c78f0ae1) (w 0x25ea1ebc0d90472 0xde40688c310d42 0x1b42d684990936 0x26ac3a68ab300ce)))))) (q (q (q (q (q (w 0x4240aa85351baa 0x1264452810687b7 0x7c410f830e87bf 0x303c4f980d50696) (w 0x383c4d5826f1002 0x228c65c88db111e 0x1bb40aa88d510aa 0x138c24c43e18a4e)) (q (w 0xfae39d846887c7 0x14fc1f8c1a10171 0xc9a1f9c8a308ee 0x104c03e43278342) (w 0xe9c38f84118436 0x1b5c13f867b0f16 0xc7418c831b0696 0x149c389806700da))) (q (q (w 0xa1c21d89a51356 0x235442a81a10172 0x42417885b1064e 0x43e18c810e882f) (w 0x14fc05c81e30799 0x105c46984770e8a 0xa84256441787e6 0x20041d587f109de)) (q (w 0x228c4448d750a1e 0x1066454884b105e 0xde01b851502f1 0x3b425f84d70265) (w 0x3b60c684fb16d2 0x168c3268c330805 0x244c35086fd1736 0x13ec1d9849304c2)))) (q (q (q (w 0x1bc24c828b09fa 0x1ebc39887851566 0x3c428085150a1e 0x14d42888dd50cea) (w 0x4ce0aa84770e8a 0xa3c254805f06d5 0x2da42d580ed0fa6 0x2b5c24c85010a2a)) (q (w 0x1d240fd87f5068e 0xaa400b826f050a 0x235442a888f1c1e 0x4240aa8133116a) (w 0x3b200bc4170832 0x12643eb854b068e 0x140458487f11366 0xa14384828f0cea))) (q (q (w 0x200423b8745062a 0x22f446988930a4e 0x5e0aa8417002e 0x17e147848508e5) (w 0x11642d8802905cd 0x1262014c15d1096 0x2e403385ad04fe 0x11642d880290342)) (q (w 0x2292014c84b1152 0x2cda076c501194e 0x5cc099c0b9061a 0x229a0bcc7cd00c2) (w 0x1e2a014c0170052 0x7e45e0821b0336 0xa1c1ed83190696 0x2e43d38b970b5a))))) (q (q (q (q (w 0x68438486d71566 0x16c40aa85271baa 0x66e08482f108b2 0x14042838ca70931) (w 0x5a130c74903f7 0x48a0cdc0290336 0x386c47881238982 0x120410d846908ce)) (q (w 0xc6c3c58afb08da 0x2e421d82870a7e 0x1e441a583490342 0x149c28887090dae) (w 0xa417880170b62 0xa60cd88eb10ba 0xd4a0cdcd750e91 0x5c22c85b10b5a))) (q (q (w 0x3b40cd426f8052 0xc541f1874885cf 0x5c1378893050a 0x26aa00bc1770052) (w 0x15342bd4029806e 0x37d430340378352 0xd4e13980b884df 0x1cf438884110d3d)) (q (w 0xc6418d834b0352 0x10ec4d2828700ce 0x149c38980b90dae 0x21544518cb90342) (w 0x16c40aa832711aa 0x47442f436b85e2 0x2e45fb86490fae 0x14fc28087f70932)))) (q (q (q (w 0x344c469874501e2 0xd4e0398352823b 0x12b208ec36b0239 0x1fc4277850f05a6) (w 0x22a43a283ab1002 0xdae6ba88891096 0x124c1db8d1d00b1 0x126411c84fb0316)) (q (w 0x14042648b9f01e2 0x11dc3a28713091e 0x14443aa806f0212 0x37543ba85350e9a) (w 0x5c08e815506d6 0x236c2ba867880b3 0xf5c06789590e9a 0x1c4c29a81730036))) (q (q (w 0x228c42a88d51356 0xa143a485150a1e 0x32e4447845b1c1e 0x5c08e815500b2) (w 0x370c1d9858a80b3 0x143c24c834d09fa 0x1fc439885010a2a 0x14d43a282850cea)) (q (w 0x344c0b9c315114e 0x47402c88d31126 0x251c29f4059802e 0xdbc5bb83ac823b) (w 0x19c23e84810a9a 0x2e429f836300da 0x22a442580ed04e6 0xcd21b5c5db08b2))))))) (q (q (q (q (q (q (w 0xfac36c8a470332 0x141c23684811b9e 0x149c34787131432 0xcd6288879f0eaa) (w 0x8e424c80d10636 0xb5c1a5806d00ce 0x2e421d89a51356 0xbc41b5810904e6)) (q (w 0x164c12385e486d7 0x1e4435d86850c12 0x1dd42f786070a4a 0x12042a687090f3e) (w 0x375418c831b08fa 0x4fc1b185270a22 0x212c07688af0e92 0xcd21d6c5b11152))) (q (q (w 0x16b424c833581a2 0x26ac18c831b0696 0x10ec4d2806d00ce 0xeb408481a10172) (w 0xbc400b815506d6 0x21a42a0436b80b2 0x184a1d6c6d91782 0x386a1dbc5a30b4a)) (q (w 0x120423484670246 0xc6c1a5846d08fa 0x10ec4d2853f0632 0xf3a091c2730172) (w 0x1ecc18686970572 0x1e2a0bec17d04ee 0x10ec14382778436 0xd2c1a4817d0172)))) (q (q (q (w 0x17c3c884c30fae 0x149c28887090dae 0x5c2d8812311e2 0x23ac42e805905e2) (w 0x162091c36b114e 0x1ab20bec12305ce 0x17c6dd8577031a 0xc54186851102da)) (q (w 0xc54424889d1b56 0x8d45f381230fc6 0x5b600b852100b2 0x133211aca0f0e91) (w 0x1abc14e88071262 0x51c64382b3037e 0x424290823507ae 0xd2c19a41478932))) (q (q (w 0x269403680671356 0xc6418d816d0172 0x392c24c8147062a 0x5c290817d0212) (w 0x85a00bc12300b2 0x1204068860706d2 0x3c44d587130a9a 0x2254423889b06e6)) (q (w 0x42418a83190636 0x8d406c89aa828f 0x1642d68499028e 0x5e0be80170246) (w 0x2dd20b6c2850931 0x224c18a80f90b5a 0x1640918017114e 0x14ac07a401782ee))))) (q (q (q (q (w 0x22ac2908807170a 0x84430184f280b3 0x6fc0ee8c5510ce 0x16602c80f58e6a) (w 0x21ea091c5650d99 0x5f63628d711536 0x77660c838f0f79 0xbec0be809d0945)) (q (w 0x193405082d30c4e 0xa2c14686fd1736 0x143c3c286ed1566 0x3c440087f10a2a) (w 0x14442938dd50cea 0x212c454886b0336 0xfcc6ba888908ee 0x5c29485b102aa))) (q (q (w 0x1ad2050c8a30bb6 0x88c38c83e9108e 0x162c034806f0786 0x1fc467683490aae) (w 0x2e6c2d186530c9a 0x1cc4145828d0dfa 0x1ebc2a587010f0a 0x14d407885150a1e)) (q (w 0x1d1429f86750cce 0x14a42d8832708ee 0x5f605080170bb6 0x78c1e68dd30e91) (w 0x27431f8c32842f 0x40431186070b12 0xd2c559867b0d0a 0x11f4240806d00ce)))) (q (q (q (w 0x26946ea83190636 0x88e0aa843b0a7e 0x8342b08df103b9 0xe340df881517ee) (w 0xaa437186ef13e6 0x2acc063862883bb 0x1b042c8887b0dca 0xa341a4867b0d76)) (q (w 0x1c041c483e70516 0x1d2424c850103ba 0x223c70782a9050a 0x215411180b9042e) (w 0x176c2d8817d11aa 0x2e2050c0a1002e 0xa341d240c78ee6 0xbba0bec34b0692))) (q (q (w 0x2841a941dd8a0e 0x1a4037830e841b 0x85e3da828b051a 0x424c839703b9) (w 0x2842908017041a 0x83607b872283bb 0x1b1c3fa818d00b1 0x149c18e8ad70dae)) (q (w 0x14fc6d387990d06 0x9cc05c82870a42 0x7744518017116a 0x40b640598142) (w 0x14840ee8059111e 0x225a02cc0170142 0x2a458a40a181ee 0x78c505878f0d26)))))) (q (q (q (q (q (w 0x2e448d853e8153 0x2a600b80590152 0x776725839d0725 0x2222139c0d903ed) (w 0x1d543ab82730cce 0x77424c8507138a 0x56a0eec4230a96 0x2a421181dd1936)) (q (w 0x902054c01700b2 0x1a9c18f8be712ee 0x108c01c80a90a42 0x16600b805908b2) (w 0x3e2054c30d0f31 0x158404b41dd862a 0x1660bb80588483 0x56a159c3c708c9))) (q (q (w 0x16c45142d38ace 0x199c3aa89c480b7 0xf2c1d742ef8932 0x1d540af850109fa) (w 0x27b402d866705de 0x15842a5801702aa 0x5c0aa8241002e 0xcd623b853e85df)) (q (w 0x215411143539146 0xd4c111c07311aa 0x165c3b983698172 0xd3c635436b80b2) (w 0x15421643738aaa 0x2774219814f0a8a 0xdcc4078557031a 0x2e43e683471afa)))) (q (q (q (w 0x20041f388a50992 0xd4c5cf8e0300be 0x228c444882f00b6 0x165c29488a91096) (w 0x15628887550e02 0x4bc2a2804d093d 0x13f41d989130802 0x140429a873102aa)) (q (w 0x31142c5404d8e8a 0x16945cd412f8886 0x4ec2ab414f8b46 0x123c2648529009a) (w 0x1e140a787450eaa 0x11cc24c812f0a22 0x123c3a284770a0e 0x1d542cb8017173e))) (q (q (w 0x14d439885110f0a 0xaa40be404d80b2 0x223c22d856f0712 0x13446a88551c1e) (w 0x14c434485110e02 0x5f41f3404d8b62 0xdac0268054825f 0x5dc1778059002e)) (q (w 0x1a0c1a88540809b 0x19fc36281d280ab 0x5f6341806d0d3e 0x9f20e9c0390ef5) (w 0xc6c18c817d06ee 0x13042ab42ef8436 0x120404a80551102 0xf044e2884d15f6))))) (q (q (q (q (w 0x2284454884b02f2 0x14443aa84990a52 0xa1c4d2831b05ae 0x5c01c8c9f0876) (w 0x1dcc05c804d1c96 0x5020bcc0590b2e 0x11a42ab83b3092e 0x2bec23684811b9e)) (q (w 0x1d5407889c50a0e 0x14d43a085110f3e 0x26940bc834d06d7 0x14a43b980b9050e) (w 0x1347258499002e 0xdaa0bcc0590b2e 0x2204260880b1312 0x1e7c2838dcf0a52))) (q (q (w 0x3c423684630a22 0x8d402f83190f96 0x14c42838273108e 0x12640bc82e70a22) (w 0x1642cb80171c96 0x2dfa026c177009a 0x73c67641798966 0x144438080fb069a)) (q (w 0x9ce19388a2839f 0xa1c4d2810f0875 0x215446d86d70436 0x2e4039852711aa) (w 0xbc402c85b10342 0x7720d0c17704e6 0x140434e41dd81b2 0x11dc1e0819b04e7)))) (q (q (q (w 0x68402680171146 0x1a742808748864f 0xd621bbc3ed062a 0xc9c1bb849903ba) (w 0x5dc0d0804d002e 0x22e04585888343 0x213402a8677101d 0xdec59b8a870172)) (q (w 0x1e44186831b0632 0x11b401c884b0e92 0x152c288870101e2 0x141c04580d106c6) (w 0x5f202ac1790932 0x1d24143831b0632 0x5f629386d710d2 0x149c36b82ef0e91))) (q (q (w 0xbbe0cb8c5483bb 0x2e40be821b03ba 0x35c6e7805503a6 0x22c3cf86d701a2) (w 0x126428385110a4e 0x5c02c85b102f2 0x15602681a105e2 0x25c01882c50a75)) (q (w 0x1340aa80551c5e 0x15600b81a10072 0x2034260880b1311 0x2a1c42486771102) (w 0xc64236854b0f96 0x8d409f836300be 0x222444a88470a22 0x141c01c8155032a)))))))) (q (q (q (q (q (q (w 0x68402a81790932 0x22a02ac017009a 0x154045c0d90a0e 0x1340d081790932) (w 0x162200bc177002e 0x80c05c404d811e 0x229c71488a280ab 0x35e43788dc811f)) (q (w 0x66440c881b0051 0x2c0460781cf15ae 0x14d43a68883011e 0x2e62047c5270d1e) (w 0x24dc2e984ef048a 0x39541d5880107ce 0x228c4578d75115a 0xbc445388a91096))) (q (q (w 0x14c458f85110e02 0x5c0aa8dd50eea 0x234a047c08f0276 0x15541d8417987c2) (w 0xd3c0d486850af6 0x74e2d480488343 0x1bf20eec2ad074d 0x11dc2a687af049e)) (q (w 0x16c6c28b9b173e 0x14443c287551146 0x212c45483de8407 0x143c32084ac846b) (w 0x66c40083e71c5a 0x74c127c8891aea 0x1c043cf8203046a 0x22b445385cb0a22)))) (q (q (q (w 0x176c00b88a91096 0xb1612980b88407 0x2e7c28784770829 0x223c44a8145091e) (w 0x88c05c82531132 0x5c28887850eaa 0x4040a7867a864f 0x303a1bbc1551972)) (q (w 0x840f883770a8e 0xd241a581bf032e 0xf9c422827b01f2 0x142405c8801062a) (w 0x1c0419382f10552 0x14c434485110f0a 0x96e068825a864f 0x202c73289890aad))) (q (q (w 0xc6431f8401122e 0x253423384810b96 0x11b421e83310e92 0x7e40788507138a) (w 0x1d5402487950932 0x14d43a685110f3e 0x11642988793163e 0x187c2e88e0c8663)) (q (w 0x13b42c3854d0c42 0x1e7c02180411466 0x2c7c29a874d0a22 0x1b8420943778a62) (w 0x19e403c807d0d2a 0xd241a58d8a871b 0xe344d2843b19d2 0x17c00d825b06ee))))) (q (q (q (q (w 0x34cc2e589ab0e26 0x226444a88471126 0x96e00b85110f0a 0x42408088eb0cf5) (w 0x303c134855886ef 0x65c01081f106ee 0x3e41a4834b037e 0xc541f3884504f6)) (q (w 0xcc412d82a91002 0x14c434485110e02 0x176c1938459002e 0x145420a40218406) (w 0x1d14101c7850a1e 0x11dc454851100b6 0x5c45685db1146 0x9a648d861084b7))) (q (q (w 0x17c42fc85110f0a 0x22b42e5825b0846 0x96e00b80210b36 0x23d443282171131) (w 0x143c20a421791b2 0x11dc3a2848f173e 0x202c20a4331829e 0xd24287851508fe)) (q (w 0x383c40083e70e92 0x245c19888d5111e 0x2e412982170b96 0x1d5438085db0446) (w 0x14c458f86670f0a 0xc7a111c01704b6 0x303a1c6c59b04a6 0x9a2050c8990142)))) (q (q (q (w 0x8441c680a10b96 0x108c2f885f70bf2 0x96c33387850446 0x840aa81950b36) (w 0x94c1b44021802e 0x23c44440a1802e 0x414026408f8042 0xeec2f786070162)) (q (w 0xa3420685b70ea2 0x172c2c781970516 0x85c09c87af0a1e 0x53c23b8745091e) (w 0x5e45cf808f064e 0x1e143aa80a10a12 0x1dd42988b1f0a22 0x5c01081551baa))) (q (q (w 0x23e11a88a6809b 0x23c67c85fd05b5 0xa2416c82e90b1e 0x1e5405c849903f2) (w 0x14c43c98049052a 0x840aa8dd50eea 0x23e0268459002e 0x22a4425824f114d)) (q (w 0x5e6288879f0e02 0xf4200807d0cf1 0x11641328a6f08d6 0x51c18e81dc8447) (w 0x2e421d8bb900ce 0x2c6400f83b30446 0x211c449840b1356 0x14c458f889b1132)))))) (q (q (q (w 0x5e402f85270d1e 0x84288804d011e 0x87c33c4147802e 0x33c05d8377181e) (w 0x1d241a4819701aa 0x211417d828b051a 0x200418a886b07ce 0x5e402f81470552)) (q (w 0x1c040268459011e 0x8429886890a22 0x6842ab404d802e 0xf9c2e9850f0516) (w 0x20bc5cf87511002 0x3954451805b1112 0x22a442588af115a 0x2c7c28887550e02))) (q (q (w 0x94058405b8a62 0x10343a8828b051a 0x11dc24788111632 0x22542058139173e) (w 0x14443aa889b111e 0x2c7c2e589170eea 0x163c1c8408f8a62 0x1d2424c85010176)) (q (w 0x2c61548315050a 0x16c10b85cb011e 0x1e4c58f80a10a12 0x5546ea87750a62) (w 0x13429480170042 0xb7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8338914727845095194738),(1,94018043199622),(4,98967590600839),(7,1761313),(9,14430101702),(11,15503671327),(15,63229100089351),(16,1058448174731231263),(17,846849518089030855946956030024),(19,1277980),(20,247615513834323594056525152287),(24,113811735502881),(25,124257364500594),(27,2028471244718340748745637368234018),(28,14698537099),(29,30226503194136351066046496),(34,1414163272303001611),(35,8043748781876269080691),(36,15436537990),(37,56523960509000859153277068),(38,981886981065932831),(40,1053962173465280683),(41,936862535705043083),(42,127008760971310),(43,6912925752),(44,129208119935007),(45,927843785537486879),(47,27649114129),(50,8523413682232025497734),(58,1058472920119418994),(62,409868250168680467),(63,6899870500373311791134),(64,66498631664601462463430801),(65,124252666609715),(66,391843406298734618),(68,954876934013599889),(69,986336150841196575),(73,269902968529905427266192924715),(75,10604478497),(79,8782565635006407011434389515264029),(81,11812519982),(84,12415533088),(87,64382089098023535004246152),(88,7505377989145650056161060721188896),(89,995415378846400626),(91,1288047087694594070),(92,1425454),(94,129205167005742),(95,119309226369078),(96,544750443698991235197847158899),(97,2028461336663004930983957629059078),(98,116561655906381),(99,127008761110574),(101,71032730817071915745009831),(107,579425459663894030720105799722),(110,247613398103517349159771635746),(111,12618090910408166268950),(112,113261912137782),(113,102815948431406),(114,986391135013634187),(115,58639654556873845457961098),(117,118211728785612),(118,1040445325859037242),(119,102815948292142),(120,5839126560),(122,91282570391051276624216111),(124,2176968032515577339926),(127,74775850967079),(128,14351832620417824284678),(129,55497297295264956514134079960275738651),(130,14351814606019314769930),(131,284756435538831614969550995487),(133,66498779098929819039178891),(134,134156258082877),(135,411078048925831928424854919466811922923554),(142,113812741414944),(145,1346594981489491974),(147,6641625090540632916001),(151,3568541198849566999652303681219420254325981216),(152,468422745127247904),(153,127005874397230),(154,53199119357155449502834823),(156,1612351895698726950),(158,247615815364689620277586534426),(159,5906235424),(160,1540279456911474758),(161,12618090910408166268998),(162,113261912195126),(165,127008760717358),(167,24696889423),(169,708172733762614003680923615263),(171,12215115830),(173,8670960626971927199878),(175,193520221224992),(176,1558296054712582170),(182,14361747488),(183,1035914785915191329),(184,69823362131476081516896302),(185,65893319763160662205194272),(186,193519952322577),(188,69521278246026908877144096),(189,118210050777247),(190,38882069064696770766079413924055474194),(192,86871620321313),(193,13208386729563971313711),(196,117269752556261899925921871),(197,1630431714076123171),(199,963884132261617799),(201,7505070978810781734718419558088734),(202,120409610993822),(205,837769592155095072),(206,199018853261347),(207,1062968823366779037),(209,873796743799586950),(210,124804368777350),(211,134704066871402),(212,14905419600110310195234),(213,70730241089747271422132338),(214,873793445264703622),(215,873797843311214726),(218,819741996754403358),(219,842273197487636595),(220,1441245343005392928),(221,116561924391106),(222,98967791960232),(231,265742616732360733),(232,10847144907794660253702),(233,126458267295927),(234,129205166882862),(237,303),(244,8523413684433464967302),(245,102816619405459),(246,481941791085092943),(247,126454441230369),(250,12214255649),(251,15532676472404940611606),(252,1666451723256750181),(253,15503843417),(254,1058472918575366190),(257,124523270593976174862082128),(258,11806974655894640771104),(259,396360201676382240),(260,1908873),(261,842273747042017394),(262,5718760911266417819680),(263,4243233078741328805926),(268,113260301500449),(270,188022327492678),(272,9774940824157369249809953751065154881345405730826),(273,318540521099832605864570118345891883646982),(274,10994736881380184383498),(275,284757040333796326963105349664),(276,129204361732241),(277,1058470170803527726),(279,321263112565330333312722423503567937839244),(284,129208120172658),(285,70730241085226080816947315),(286,1053937981860438154),(287,1053944578930204810),(288,121510733004833),(292,13429720619805338624043),(294,927841589400092719),(298,102816619380850),(300,130307833036971),(304,127007485001760),(305,819741999505866782),(307,120410617389210),(310,269902968788146322503121567778),(311,247613398103517354108580667426),(312,96768433111086),(313,120410952581209),(314,11812552750),(315,3367558182780851589346452151154772564425146402),(318,247603725626914160165146320914),(319,156546838469044242619863246397053558013962),(320,986403780672577695),(321,990912328974418034),(322,5838921760),(330,1053944579668435079),(331,1035914781082902561),(332,114363102093451),(333,1657368647431479341),(335,1950154857059385376),(337,247603725516224686323537100806),(338,12765664863547799822362),(339,8080633282069511290994),(343,100617059377297),(344,716135566630379562),(345,1040445326933696657),(346,95667175751712),(347,1035941170838700064),(348,100617462112370),(350,102816485367922),(351,1040449723436163186),(352,1035928531555631151),(353,102816619585650),(354,1035930181158461486),(355,102816350888050),(356,977399330331181209),(357,819754100241612915),(358,837768498751094899),(359,11806970149549589790752),(360,282280555275775397087943393303),(361,581898014790614513754569941126),(367,15503999171),(368,8486488680432690946162),(369,55616786528941771397922950),(371,8523328109443474210848),(373,972877036053012616),(374,102816619053134),(375,166029410254883),(377,102265185058849),(378,30239187271703),(380,1396146674501828646),(382,1396146674501730326),(383,1396146124410372118),(384,120410617364555),(385,6752323570481717518472),(386,8671010155020405497970),(391,16616546745664767841152858179516841990),(399,8670987648569691291822),(400,8338910223695779127410),(407,4243016879570600337430),(408,13578388963600093536288),(409,5906178080),(410,5301985312),(412,58639839069350577686233202),(425,927843781712404512),(428,117661570089014),(431,470998320466051795553780915749505871372314),(432,175933739204640),(433,6174736416),(434,1666456670857748530),(435,7785349176),(437,62566154321565811428556828),(438,14362542169),(439,1747451637243011144),(440,513466989080666144),(441,30226576909056150908190749),(442,34760307072588737579048989),(443,4421711386238358975924283461820422),(444,517964540790104090),(446,129205167063086),(448,48383813820449),(449,23576820701280601104318470),(450,175925887434784),(451,8486321991716643979296),(452,175925618933792),(453,7933054828629255012497),(456,7505377983709173266250119955365938),(458,581890458303198084178522620038),(464,1769969634775760968),(465,129204227285038),(466,421967084667289578646179748031015021772834),(467,212942008510136900825406062598),(468,8006850814872328396935),(470,2609342373603945598690324209241631496826208274),(471,121510733349058),(474,8634058098081557733406),(475,24696889392),(479,12027664488512367419398),(492,1017933926738837618),(494,58639839069350577887559794),(497,127007485272150),(498,14697775193),(499,175925887426592),(502,986406528108871734),(503,86871619870750),(504,15503646766),(506,10470228001),(507,7969934802676303995028),(508,995415928602198219),(509,113260301525022),(510,129205704024239),(511,1035930730847658123),(515,7600932343567262761094),(517,8634112154473641828406),(518,13355924648407215857675),(522,911155909248739360278718316616),(525,12987489698381862469664),(530,12684034080),(533,8338896707400211382386),(535,5756041752418271371295),(539,55497419007054343473973257905663180870),(541,3758481440),(553,6174728272),(557,927841584031326240),(560,87421644578849),(561,13960339651),(568,977399330868158599),(569,226504764424224),(572,7674768884199026991240),(573,842266599142613106),(575,30226540069611199218982946),(582,14027440272),(583,193520221151264),(584,116004315774998),(586,3948067152569081397327),(588,1753174),(590,1035946125620830322),(591,1392689),(597,118211795427442),(598,247615514018800043643350949922),(599,100617126207534),(600,117112149532786),(601,120410953375858),(603,118211661160562),(605,8338910223695174844530),(606,963886882650996851),(609,747786514412194790885234630746),(613,819742003263963166),(616,7890704121567751854611087714009160),(617,264949393471234821048244518918),(618,1035907085977788447),(620,12148154512),(621,100066228822048),(622,13208904686951492796474),(624,1058472918575571058),(627,6936818044912748806259),(628,517967839459205205),(630,1558295504352788506),(631,30790016974870),(632,3246987262537337356310),(635,1058466873409495179),(644,113261911859232),(648,413),(649,6174736463),(651,134155586912370),(653,134154512908402),(656,129208120270962),(657,134156257820765),(659,432),(662,127007485648942),(664,420),(665,416),(666,428),(667,424),(668,1751943688910815250),(669,711649014735487009),(671,5369094176),(682,1837523629790265373),(685,7158178972145177116786),(686,8744810645413869043827),(690,1823976541990764550),(691,995415927595483293),(692,981902929555505267),(694,101716906598566),(697,12765628834750780792858),(698,12765628834200420605963),(700,12617969311018801094687),(701,1824012830304206920),(706,827042477460455760500823244872),(707,32438948806682),(708,17594266632214),(712,194620672491619),(714,194621209395299),(715,15705333875),(716,842260002139848737),(717,15436898419),(719,981897974370271261),(724,14430101639),(725,121509458231453),(726,15503909071),(729,8707854111269780349043),(733,103370832354893808502767703),(745,1612345298024587305),(748,98968060395688),(750,16443416690),(751,134704335839346),(752,11140472878),(756,58830449360938),(758,130305953980587),(759,1747451636638908488),(770,32989308665882),(771,1837523629186318408),(780,950359589014364275),(781,6899902034917157068915),(782,15089887045796214808610),(785,1751918947952836614),(789,102816619479154),(790,1053968769125638319),(791,945869733147590762),(792,124259244089458),(793,6937391256114866212516770131591240),(794,124259109585010),(795,1769933346462318598),(796,986407080079966322),(797,1040433780785995891),(802,1675403390463148084),(803,9003029041347177382002),(804,118761685409906),(805,986403780672684226),(814,8080646800015688802418),(819,3383355),(820,1058472916629209118),(822,17531121683048928624328710),(823,255045873156951779398740230154),(824,63779392733266),(826,6174670880),(828,23575750736072334194589702),(829,14315123789751604543522),(830,1441251945980854304),(831,411077715827796721407849408258558233034758),(832,990912325216264306),(833,4026925088),(834,15089887040847405711394),(835,12282380345),(836,3449143),(837,468418345470132256),(838,3514655),(839,3547451),(840,127008761127078),(844,3318031),(845,69521278376644494291419251),(846,120411020517490),(848,203417369329699),(853,102816485294234),(856,1099002568590942322),(857,3547423),(858,14499591230488700059682),(859,2211005499581924213504224828604426),(860,14794739135668052885538),(862,3187015),(863,986403780538417306),(868,102816686727282),(871,1058472368484507787),(872,846779546565165170),(873,1053962173465305226),(874,842273747646120104),(875,3547439),(878,124256962101362),(879,8080367507011749019670),(883,517972787932512298),(884,1540347076943732806),(885,8338874179505261527154),(886,3547447),(889,1058466873409659027),(890,247614002861602096447494873094),(891,819741997626818590),(892,13208332681418425950255),(893,247606446115881701997610811420),(894,4021867640762111950892),(895,26391433527334),(897,8670816494190054449266),(898,120410952908914),(900,3547457),(901,124257364779122),(902,118210990121095),(905,50032946708506),(906,513466989080674336),(912,711649014735487006),(913,2213875027614258954266),(916,116560246309013),(918,6912933944),(919,124807925784691),(920,3514703),(924,129206576603275),(926,411078048925814595148352666896638757109794),(927,8634058125025498710151),(928,3514711),(929,6980042808),(930,5906227232),(932,5906038816),(933,6912868400),(934,3514715),(935,990912327095312498),(936,1630361895557636173),(943,134704604282995),(944,15705358563),(945,1040434330609311916),(948,1099007517198532722),(949,114363102224523),(950,65893098771575330949005467),(951,10604380193),(954,3416427),(956,3481963),(958,842270998598623371),(959,1441251946517626912),(961,16443400371),(963,175925887434799),(965,411078048925822023393198867443441444667426),(966,1017933924591100018),(969,3449203),(970,981902930159394931),(972,3758489632),(974,10551929453568162258970),(976,32438814507037),(977,100065222295584),(978,124255217016946),(979,175925618925600),(981,70730646931628243549544618),(982,396364600662482975),(983,48933636538400),(988,98967590625448),(993,846779546564911218),(995,1441184320109936669),(996,10403078233),(999,113259898961952),(1002,58639839069354975934070898),(1005,8080642294766793973914),(1007,7261682063565781206096727329161263),(1008,6936818041063652671602),(1009,107214867447922),(1012,95667175784480),(1014,65893357062023359596052636),(1016,4026990624),(1017,58639839069354975732777094),(1019,48933636407313),(1020,842273747041992818),(1024,3691380768),(1025,1103481976277581939),(1027,1058473471284396146),(1028,8633918497494601515146),(1032,6979977264),(1033,7018293144695921463842028973703194),(1038,1359921),(1041,100065759068192),(1044,6899902032168378056819),(1047,927843783725760544),(1056,98967926169768),(1058,170427993702438),(1060,819735405792378934),(1062,837749804301860922),(1064,954878033860771985),(1065,12349530151),(1067,927821796849270862),(1068,896319142465953906),(1071,981864992377716826),(1072,8670987644721400709314),(1073,7158178969947428929650),(1075,98967590600871),(1077,3691372576),(1081,13208386729563971575887),(1082,70730646787462470421659686),(1083,4026990640),(1084,1017931725836279922),(1086,517963990832963606),(1091,8670811988390866919538),(1106,117660227149882),(1109,8671010165468115255410),(1126,71032915262005098922950770),(1127,851283145856974962),(1138,571994192503022884788084400151),(1154,4243233054552609906714),(1158,71032915284523648158122098),(1163,196819561537571),(1165,129207314800721),(1167,118761685901513),(1168,14430101705),(1169,8670956121173276508274),(1170,126454038577241),(1173,113813212446865),(1175,986406530189901978),(1179,109412029908202684592807978),(1180,120409073991837),(1181,102265050841121),(1182,15638143153),(1184,767579045237236939775961128998),(1185,3088737),(1186,481918149437308975),(1193,3088695),(1199,3837386686476415598630),(1200,129206576603341),(1202,86871082934302),(1203,96768768680071),(1205,100617259786279),(1209,3481959),(1212,1058466873409683663),(1215,932341339932147846),(1219,113260369223761),(1222,15704342561),(1228,129205167055014),(1230,11142297321521979711530),(1234,4026916896),(1236,10671570977),(1238,517946946456313882),(1239,13960339527),(1248,66499000698567076326113426),(1250,193520221216800),(1253,102816283861146),(1258,2332724718724998253256490438705158),(1259,3514721),(1261,3481935),(1265,3416379),(1267,120410416455834),(1268,3481903),(1272,14765744323),(1273,11437499272096421175334),(1276,3449175),(1279,3383639),(1283,12064621012759039246370),(1287,117659958714422),(1291,134155183431741),(1292,193519885615136),(1294,103366643826827),(1297,14698373279),(1300,873798942822842502),(1304,1761475),(1320,963870386419859479),(1331,8633787858466026315806),(1333,114363102445643),(1334,127005942538375),(1335,1053962173465280650),(1341,102816686727315),(1343,3481969),(1344,113262785183791),(1345,8080547703228478865542),(1346,14295900304),(1347,127007553347719),(1353,12416630957),(1354,968387730479317127),(1356,8486484158686758821927),(1363,113260302041135),(1366,48383880814624),(1367,127008761110663),(1368,1693416687716180024),(1369,3416435),(1370,127005338452103),(1371,202317388120111),(1372,1040418382992457758),(1375,1035946125889749126),(1376,819742549328969744),(1377,1666447868322136114),(1378,127008761110697),(1383,129207784136843),(1384,129207314800838),(1386,581900130816564151434351984796),(1387,927827290380279867),(1388,11437499272096421175318),(1402,990912328639144083),(1404,85772108242972),(1405,226504563097632),(1406,12685009069),(1407,11745444009),(1408,11585073225236054728730),(1410,981886983818403975),(1411,102816485359770),(1412,119856968712281),(1413,8523332624588779700362),(1414,14698438810),(1417,981886983817895994),(1418,1058466323049865370),(1420,196819494387782),(1423,3449191),(1424,127008023109834),(1429,1585317101915709472),(1432,118211594543239),(1438,1695939),(1446,100617260753031),(1447,465522895143708307142464802077541291606022),(1453,1058466322915647686),(1454,14430126281),(1455,120410617782426),(1461,8375664079363223412871),(1468,873794544776331398),(1469,10671595665),(1474,127008761258150),(1475,3506223),(1476,129207784562893),(1477,10671562897),(1480,102815075917981),(1482,121508585685146),(1483,175925887361056),(1485,202317388120143),(1487,193519348686880),(1491,12322906976431257542726),(1497,12214255646),(1501,8486322008206566809616),(1504,481917599077490714),(1505,1058466323519627465),(1507,120409074057373),(1508,282280554095039643588122443799),(1510,109413756493959),(1511,202317387915311),(1514,119857371365409),(1515,118761685901447),(1516,128653464518689),(1521,11812593703),(1523,1040455772629491847),(1530,100617462104217),(1531,127008090284167),(1532,14564376781),(1541,846816880043695580120248672326),(1542,7932942225992777457819),(1543,517946396431958042),(1546,102816082665617),(1551,101167351947411),(1555,837756952133451792),(1556,8486430098997750652960),(1560,12765664862997775466522),(1563,8560329705972183711912),(1567,202317388111952),(1572,1302561),(1574,968389381022015641),(1576,12482723873),(1578,166029410254886),(1582,1062970472500002995),(1586,13893156939),(1587,10671595673),(1589,1842027226665984034),(1590,986399381686542483),(1591,569517707961641409315949715604),(1592,6973711533054328791094),(1594,14430027865),(1602,129206509478033),(1615,1040455772629557383),(1619,127008090284239),(1620,1040449725315375251),(1621,1040455770481967273),(1623,70730646931632093517660294),(1624,71032730812578761746538634),(1626,113259898847289),(1629,103366643761299),(1632,8634004010904221769771),(1633,8634062630277010899082),(1634,124807254859944),(1635,127008760987814),(1636,100066161795102),(1638,129207784399021),(1639,129207784300717),(1640,517963990765379610),(1642,481918149437284378),(1651,202317388111920),(1652,202317388111919),(1655,8633859946850014077069),(1660,13355929156955920621615),(1661,1245217),(1666,129207314800841),(1668,927828387811303455),(1669,102264782405689),(1671,1597526),(1672,13355924648408021327914),(1673,119860592590929),(1678,104576031409769848825667615),(1679,65893947393870761792094364),(1680,206715971493944),(1686,127558851780647),(1689,8043618185727237677083),(1692,8633913996085943459883),(1694,8043483057952845250653),(1695,202317387923503),(1705,91268593016903),(1711,8117414156033902870561),(1712,118761685672083),(1722,102266795671609),(1724,1044962121572802695),(1725,35365286531785604236451874),(1726,1040455773166362759),(1730,193519952715808),(1732,1396146124410445865),(1735,102816485187731),(1736,13873626945170107203636),(1740,100066027577372),(1741,7600900817820719300686),(1743,891803995953307783),(1744,12765628834200420999194),(1747,13825605713),(1749,12215058489),(1750,12282355879),(1755,123616354679158742280585245),(1757,100065222270992),(1759,7158178969948368552070),(1760,12349530287),(1764,927843788423381039),(1765,927843781712404511),(1766,8043708243427744768027),(1767,25233760344),(1770,3408030),(1776,8117346603139205382289),(1779,8080601748622762098766),(1780,886435798775263908915116195919),(1791,120410080764061),(1793,12987345580990401036320),(1794,10470162465),(1795,8634098644228005576842),(1796,206715166056503),(1797,102815747006621),(1798,59485062437019639940397353020015870024),(1799,113261912113209),(1805,539769061058762446553242501160),(1806,8486322015906839584791),(1807,86871619608606),(1808,1062978719843836079),(1809,12765628834200219279389),(1814,13872987473606244515896),(1815,10604445729),(1816,6641625099887354978334),(1820,102264782659642),(1825,1612345298024603689),(1826,8486470663288825249975),(1829,127008761372879),(1830,1058466322848514192),(1833,1058470170803527819),(1834,8634112156672665083962),(1836,91277847448039477437923375),(1837,1035937327380496551),(1839,1040455771018895529),(1843,8523269561548874596490),(1846,7158178974346951868550),(1851,13577839586018541125680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577099 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c13586b70bd1 0x4e44d283190636 0x22b472a843b19d2 0x14443c2884b115e) (w 0x23e00b8531163e 0x240447a886504ed 0x92415685868143 0x19ec3c081010c46)) (q (w 0x33a448b85a50d0a 0xc6c03380a10b96 0x10ec1a4834b15f6 0x2e404789a5050e) (w 0xbc40248019052a 0x14c458f85110f0a 0x14a400b85270dae 0x281c1df408f88b2))) (q (q (w 0x9414582dd0177 0xf9c1428e2d0a2a 0x137409c85d31002 0x39544448d750336) (w 0x22a442588af115a 0x2c7c288879f0e02 0x21ac09741478a62 0x22641548801062a)) (q (w 0x144438088f510ca 0x1bd2097c5310d12 0x19d426085150ea2 0x11b4428813f01e2) (w 0xecc012846908b2 0x1f2c20581391632 0x37543ba889b112a 0x4bc288805f02aa)))) (q (q (q (w 0x2c400b8531163e 0x23c0a3812f0b96 0x1e4c58f805b08b2 0x65400b80210a62) (w 0x9f2010c155009a 0x18b405c40258cde 0x185c128826c809b 0xc6418d837b19ce)) (q (w 0x1f9c3ff805b8b96 0x123a047c31d0ff6 0x122058c4770206 0xb74256414797ae) (w 0x35d440083e71c5a 0x2c445181471112 0x1c5428088a50a1e 0x229c456884b1152))) (q (q (w 0x14443cf87550e02 0x5c01085350e62 0xddc0e288448163 0x92c1a4832d01aa) (w 0x200418a83e701f2 0x1444380810910ba 0x31206ac5310d12 0x12642f784ab0e1a)) (q (w 0x141c28785151612 0x12400c81010e2a 0x34cc475885d117a 0x31608488ef01aa) (w 0x3564d2805b0875 0x8400b80c50161 0x1f6c24788a28163 0xa0c31c892f0a96))))) (q (q (q (q (w 0x2c3438a8501114a 0x22b428887551152 0x1b7a062c021002e 0x197440a40f982ba) (w 0x152c1b1848f0a02 0x12cc14182670d7e 0x4062888755161a 0x40424c850701f1)) (q (w 0x2c407b80c501f6 0xae42b640b18042 0x2e9a07ccb4d0612 0xcc46d6802f1aa6) (w 0x22b402484771c06 0x372c03180b90f9a 0x14443c287551146 0x18e45385350e62))) (q (q (w 0x18c38a8501028d 0x1262031c8ad1152 0x22a403180fb86e2 0x35ec7164063915a) (w 0x35d440087f10e5a 0x14443cf80631112 0x22b442588a90042 0xa3c3454063802e)) (q (w 0x1e6c6c84101890a 0x78407c41098d0a 0x920a3c0b901f3 0x19c1a4834b0136) (w 0x215410d8cd51782 0x1cc46c88db11aa 0x368444740258b12 0x1220aec8931136)))) (q (q (q (w 0x215402d41a181f2 0x2e5c3d388d911aa 0x14443c2870100e6 0x6860d080b8838b) (w 0x7766e08dad0ad9 0x36b40ee82b90615 0x176c0e281dd8172 0x85c01281dc842f)) (q (w 0x2c40318021002e 0x226401488ee804b 0x1d54198814f10ca 0x9ba014c5110f0a) (w 0x1fc43cc850f0a2a 0x235442a87150e26 0xa446c88d31c1e 0x347423b81728053))) (q (q (w 0xc3a0b9c5350e9a 0x235442a828d0aea 0xf9c125817311a6 0x1bac249815d1002) (w 0x1d342888701093a 0x1d842c485350036 0x1e741ac41738bb6 0x1a3401481730932)) (q (w 0x8400b80250a6a 0x1812012c0b100c6 0x145c14e85eb021a 0x6ec24985dd0a36) (w 0x11a41d983c90282 0x152c236896108ce 0x126428389c51432 0x1d04288875503a6)))))) (q (q (q (q (q (w 0xa6024800b0a6a 0x373c5e0871502f9 0x12ec0688507053a 0x18b405c81d30932) (w 0x12400380290ec2 0x14443cf858905e2 0x5c0108063004a 0xc6c5e440298162)) (q (w 0x5ce15c8bf4821b 0x2841d685a519d1 0xa1c1a4834b0636 0xe2a050c9a50876) (w 0x32464287ff0956 0x5f651888990fba 0x2c642c68b890855 0xecc1e2805f02fa))) (q (q (w 0x14c458f85110026 0x8ba0bec5891462 0x11242258447031a 0x22440f87ff068e) (w 0x73c06483e710a2 0x1c040aa88990fba 0x15d442f40c98a22 0x1a542ca8079007a)) (q (w 0xe8424984b70eca 0x143c28a84fb0af6 0x2c642d087150a02 0x6ec1d984330192) (w 0x9942d489210026 0x2c7c29a874d08b2 0x17c518801b0a62 0x4342c340138a22)))) (q (q (q (w 0x10ec44a83490696 0x2e443589a51a72 0x5f43b086310026 0x162401280630042) (w 0x4e05880170052 0x1e74012c507070d 0x84009803d8932 0xa429a868d0162)) (q (w 0x37240ee4013802e 0x2cc4426402982aa 0x3ec01c84b305c2 0x22a445680c50052) (w 0xa60108013002e 0x12cc59881a307b1 0x2e2031c78d0072 0x2afc2ed80f9038a))) (q (q (w 0xc341b340798966 0x1d84358863d1c8a 0x12cc34e850100f2 0x2cc40d2806280f3) (w 0xb84325804f00f2 0x18e259870516ba 0xf9415b8dcf0e29 0x87203cc5110f3e)) (q (w 0x2b4432583b30926 0x5540ca84231a0a 0x31624c85350e82 0x12414a80a10171) (w 0x12640688079018a 0x16243c286d700c6 0x65417885110a4e 0x8400b802902aa))))) (q (q (q (q (w 0x3aa014c0130162 0x270420e85eb033e 0x1d841d7864b068e 0x1a745ae82e107ce) (w 0x12cc1f680010e0a 0x22541b84001832a 0x424c879d1c3a 0x1c04010801302aa)) (q (w 0x162429a868d0a22 0x605880170052 0x2862009c2731b09 0x21424c40219236) (w 0xb2448f81ba8053 0x1d14101867480c7 0x10f420a40798a22 0x5dc00040a1873e))) (q (q (w 0x126428583808003 0xa341c440b1801e 0x32623b88a2818b 0x6f2062c3110189) (w 0x1d1207cc229055e 0x77c433410d84e6 0x6565fc88aa82fb 0xfda0cfc39d05bd)) (q (w 0x2c545ad8181014e 0x4641e38bc30566 0x29e21181690ace 0x28623e80a10ce9) (w 0xcca08cca0f070d 0x122415341818a2a 0x73e211846710a2 0xe9a0efcbe305fd)))) (q (q (q (w 0x1a240ef40c38186 0xef426941df8a62 0x173c15582a1041e 0x7243ef82ff10ea) (w 0x22bc44488ad1152 0x80e2988b1f0d12 0x28628887850141 0x1a52107c3170cb5)) (q (w 0x6c10bc0770c6e 0x87e01f8099043b 0x275c1b189c507c5 0x1a0458542298a6a) (w 0x19d2117c46d0a96 0x10da11ac7cf130e 0x11dc24783b9029e 0x20ba125c5050a06))) (q (q (w 0x604706424f9c72 0x163c2e5854f0a9a 0x2c7c46c88d511a6 0x1af42c242538a62) (w 0x20dc1da825b8312 0x9a641c85350e62 0x2ae441e883900f1 0x92c24c426d8bb6)) (q (w 0xf943a240138026 0xe641ce85f68497 0x5400580110006 0x83e10787ee84df) (w 0x18a424983010bd1 0xe42139c5310f26 0x1e4c58f8a670552 0x69403242778a62))))))) (q (q (q (q (q (q (w 0x8ce11980b880cb 0x2e20f0c1e10171 0x75c05c41e583ca 0x8f6132823c83af) (w 0x2e213cc2790171 0x78c05c42318462 0x7660ec80b883c7 0x2e213ec2930171)) (q (w 0x2bf405c42898522 0xa4e57f80b88523 0x2e214ac265186d 0x2de405c42a196d6) (w 0xaae30d80b8854f 0x7a2156c2651011 0x32c405c41e984ca 0xae65a680b8855f))) (q (q (w 0x2e2164c9990171 0x1df405c42d992ce 0xb7e60a80b885b7 0x2e2170c265063d) (w 0x1f8405c42e987ba 0xc066be80b885f7 0x2e2187c26519dd 0x99472d43119af2)) (q (w 0x8ee132823a862f 0x2e20dec1bd0171 0x333c05c431d95aa 0xc9e71080b8863f) (w 0x2e2196cab50171 0x9943f4407f80fe 0xda671880b88667 0x2e21bbccab0171)))) (q (q (q (w 0x99415a4381910e 0xe363d580b8856b 0x2e2073c0e70171 0xff405c438f87fe) (w 0xe5e43180b88727 0x2e21cecdad0171 0x239405c439f9b7e 0xeae5f380b8874f)) (q (w 0x2e219cc3390171 0x25fc05c43ad8d9e 0x5ee0bd80b8875f 0x2e214fc29f0171) (w 0x99448640cb8196 0x77e0ef80b884cb 0x2e207cc0f90171 0x3c24c40b98446))) (q (q (w 0xb841b289788447 0x108c159856686cb 0x10c10e42b386ca 0xa2c16e81a8843b) (w 0x195c1f380a10af6 0x143c28a8389018a 0x1cb4380879f0446 0x2094416866700ae)) (q (w 0xbc466485cb1072 0x2862ed8001107a 0x1e602b822300f1 0x28a1b2c0210931) (w 0x5940ad80870056 0x119c2f8846b0cc6 0x2e2421182e11c9a 0x72405140878b36))))) (q (q (q (q (w 0x1bb413d8845037e 0xbc42938801025e 0x56e17881790552 0x39da0bcc0571159) (w 0x17dc2fc84011862 0x2c04108837f0be6 0x1a3c4d480f7181e 0x14d429387850e9a)) (q (w 0x5e4111859b0cce 0x21c18a815b0446 0x6fc2f040878142 0x149c37689f30f32) (w 0x228a170c31502b7 0x22a445680c900f2 0x14240ad4079862a 0x1e4624831505e2))) (q (q (w 0x1e604380a10bb6 0x21e02f8c271c71 0x5e4288872d0446 0x56e1788d75115a) (w 0x38e4107894302bd 0x73c5bd8b8b1626 0x2cf403c81010f9a 0x22b42e582f11aea)) (q (w 0x4060508c490142 0x12643248bd7075d 0xc543a482850a02 0xecc4ff86e882bf) (w 0x341456887550c96 0x8628384230042 0xbc41d6807902bd 0xa2c1a4810882bf)))) (q (q (q (w 0x20043f8879f051a 0x57a084c3150a22 0x21ac0afc0a11892 0x1914263802282f3) (w 0x1ae435a87970e32 0x2194011c34b0692 0x15c2ea85d70f0e 0x1c040e7c5a30a0e)) (q (w 0x14443a183670e82 0x88c2838459170e 0x1e40af8179062a 0xac15341018202) (w 0x140432484fd103a 0xa1440087490932 0xd34013415f862a 0xeb4137815e82f3))) (q (q (w 0x284624807905e2 0x404178850882bf 0x133c37e410182be 0x73c1a58bcf0a26) (w 0x1e1428385d50f0e 0x1d0c1b387410e02 0xc540ad8b870a22 0x40411180a10a0e)) (q (w 0x1e62ed807902be 0x9e2050c3470d05 0x20c17c4101837e 0x3345c587ee8107) (w 0x28c3e681bf05fa 0x1bb43cc827b051e 0x168431240cd8a4e 0x26c091415f8b4e)))))) (q (q (q (q (q (w 0x6c0cc8247044a 0x27cc17c82fd0082 0xa1c3c381c9133a 0x48e21182d28137) (w 0x98a0e7c1c905fd 0x141c113420f8a0e 0x1e417082e6844b 0x1fdc613428d85e2)) (q (w 0x326064819b049e 0x28a127c059105a 0xa9e0f28311127a 0xb8412742d397ee) (w 0x93e03c828d05e2 0xd240f881970749 0x1fc43cc89f30696 0x1e4c0af85270dda))) (q (q (w 0x1120f8c2a90a62 0x1b0c31b86b50696 0x175c320894103a2 0x278c37680db01a6) (w 0x149c277874306ce 0x1bca022c2a91baa 0x141c02240a7814e 0x93c11185b1008b)) (q (w 0x209441682f11992 0x312403c80591072 0xfc60741d1849e 0x36240d4826b0aca) (w 0x34c1a5834913e6 0x88c43b86ed01b6 0xa1c154852709de 0x20b441288390876)))) (q (q (q (w 0x742127c2f11992 0xde4453428d90d6 0x228c2c0821f0566 0x94417b8bcf1a7e) (w 0x36c06986fb0cfe 0x1e4c0fb82dd0bae 0xd9c3a187850dae 0x149c29888770f9a)) (q (w 0xa1c0c2817f0a22 0x212c45488a51276 0x3c0e8807900b2 0x87e18a828d0446) (w 0x26a407b826b181d 0x87c29386ed13e6 0x1e402c81d1049e 0xbfa0e8c315051a))) (q (q (w 0x7420e3c0db038e 0x2b3c0b341d184de 0x1b7405681a3043f 0x1540ec886700ea) (w 0x19a4290814b063e 0xbc403c87e300b2 0x1d6435805983a2 0x149c1b386ed0105)) (q (w 0x201c10082948107 0x219a100c5210412 0xbac54981ff83fe 0x80403a816901e6) (w 0xbc403c81d100b2 0x82434880f28413 0x1484100807502d2 0xbc403c81d100b2))))) (q (q (q (q (w 0x3c3f1819519f6 0xbc403c81d100ea 0x14042e5827680b3 0x20b410782630932) (w 0x1641788001107a 0x15e664805680eb 0x1d411181ef0002 0x1e60ad807585e2)) (q (w 0x3dc08a81791359 0xac20adc167022b 0xbc40ad838d0422 0xcc4480415b80b2) (w 0x14443c2875511b6 0x124c08a854282f3 0xaa429887930c52 0x4542a58234822b))) (q (q (w 0xbc40bc812f0b1e 0x16403a807902b6 0xa2c1a482a2822b 0x1fc40cb81cd013a) (w 0x1bb44f98ad90f32 0x1e4c154815f0a4e 0x144438080c50a62 0x94c6c2840d0ca2)) (q (w 0x189431485110eaa 0x1dd415485310f26 0xbc4097858f0a66 0x4540bc8235050a) (w 0x1e403a805902b6 0x88203ac0751892 0x189426384a10082 0x24dc29887930c52)))) (q (q (q (w 0x10242f185fb0bfa 0x215203cc5330eea 0x2760cc885d126e 0x27ca062c86b00e9) (w 0x25140e48e5906f6 0xb5433841158552 0x315427584d30c52 0x1be42e780db01a6)) (q (w 0x1f7c45782030392 0xbc445488ad1caa 0x1e4c58f85270dae 0x4be03a80590a62) (w 0x1c0448083150135 0x149c37686d70a22 0x38720adc07500b2 0x45419780f71352))) (q (q (w 0x4bc0ad821b120a 0x1b5c17880c50446 0x1d603a85270dda 0x33424c8e4b0191) (w 0xbc400b8d75105a 0x31603a80590b2e 0x3142d8831503e1 0x209402240c580ea)) (q (w 0x16c417880171992 0xaa40af822300ea 0x14c43c980c518a2 0xbba00bc0c51892) (w 0x21ac00b40458332 0x135c05a84bc80eb 0x2d62b08267029a 0x17f42f38bcf0439)))))))) (q (q (q (q (q (q (q (w 0x36c06986fb09a6 0x19640fb85d70c82 0x35d44528e090f0e 0x1e14380853105e2) (w 0x14cc3ba85110f3e 0x61402c88af1152 0x3c179815502fe 0x1b5c02280750446)) (q (w 0xa8a062c0170a4e 0xd241a580d30382 0x251401f832f18aa 0x1b5c4c6821b120a) (w 0x71c298879302be 0x16429386ed0552 0x1b5c02280c50446 0x5e03a80170a4e))) (q (q (w 0x40cd80871059 0xfe62882f10a22 0x17f462a8d2d0bc9 0x42203ac6fb042a) (w 0x209441c80878b96 0x1f1404340c5907a 0x200414787dd0fb2 0x2be440d8714810f)) (q (w 0x21c5c58b7b103e 0x144438083150f8e 0x5c01f8001018a 0x88c02b883c810f) (w 0xbc40008c4900af 0x92c1344087810e 0x1e6441983fb08fe 0x6040fd850f0692)))) (q (q (q (w 0x1bdc66488251072 0x164107883f04c6 0x21c2d88001007e 0x1d22062c01705e2) (w 0x319c5bd87bf0a32 0x20043e3828f004e 0xfc2888701062a 0x163404140c5818a)) (q (w 0x207410881bf0bca 0x14cc3ba860b093e 0x20c01188768107 0x14d43a085b108b2) (w 0x8e1b385d70baa 0x20c43b8a170c29 0x8641fd85130a96 0x141c1b3863d0046))) (q (q (w 0x332441288391c12 0x1e7c3c2822305e2 0xfc0b2898d0a22 0x3140b48017010e) (w 0x5d200bc00100b2 0xf1c0dd40238a02 0x5c162882a807f 0xb140ab40598002)) (q (w 0x20aa02cc01700b2 0x20e0008017009a 0x20f441c81d301f5 0x16400080171056) (w 0x12bc073827880b3 0x124002800703c2 0x5c137805902ae 0x21e00b815680b3))))) (q (q (q (q (w 0x13602c8083009a 0x5c415813304c1 0x21a02cc04d0002 0x136026805907e2) (w 0x7d402cc0310091 0x7d2041c04d002e 0x20c043c01707e2 0x1e1402d404d809a)) (q (w 0x20e4d2843b0a22 0x31600080171765 0x209441c80831079 0x12406240c98002) (w 0x12641378020819b 0xcca010c0cd0b52 0x2dec0c382b5011e 0x140038021026e))) (q (q (w 0x14443c2816702ca 0x1342ed80c9019a 0xe1a010c0c500b2 0x1dc28780430dce) (w 0x1a640c0805f0c0e 0x2adc34281a90bf6 0x70c1a4834b0f0a 0x1bfc28885cb0396)) (q (w 0x226444d89a5050e 0x211c44a81f51a72 0x422c80171112 0xea2047c021009a) (w 0x181c01680f30982 0x6040178a95031a 0x6fc2fd804912ca 0x1e1455b88050d0a)))) (q (q (q (w 0xc3470f831b0dfe 0x1d2c3d083490696 0x10ec10d85110b96 0x20fc41e8287134a) (w 0x441688251072 0xb60478021009a 0x1e1447c80d51201 0x149c36b80450a22)) (q (w 0x10ec4b58c54818b 0x86c5e0829d0193 0x17c6138d0a819b 0x1b5c06685110876) (w 0x59c07b80c50a4e 0x23c010804d005a 0x922010c08f00b2 0x193c55b8811087e))) (q (q (w 0x1d9c3c085910c4a 0x1e4c39e86850656 0xd2c18d87850dae 0x144429385310692) (w 0xb614389a50876 0x16c402685db0cd2 0x20e4412882d0042 0x43a047c001002e)) (q (w 0x149c4d2843b0dae 0xf4408e40c5850e 0x20942d880c4819b 0x23c41f821b1072) (w 0x20b400b8021009a 0x13442f7408f8002 0x130422185d5106e 0x34fc22988110246)))))) (q (q (q (q (q (w 0x1164236848910a2 0x1d0414388311072 0x35628887850a6a 0x1c8405385bb106d) (w 0x1dbc0fd80d50e72 0x20c42d880970062 0x1d0401086690446 0x20ac047804d0a6a)) (q (w 0x2042053c001002e 0xd42e4809108da 0x24666385c31cbe 0x1a5440885d50741) (w 0x22403b846d0982 0x1004021843908ce 0x2442c685e919f2 0x1164717876f00f6))) (q (q (w 0x1dd40b488311072 0x740df82870a66 0x149c36b821b18aa 0x29c41f882d0042) (w 0x5c415808f009a 0xb4444401d8002 0x1de00b8895108e 0xd2418d843d006d)) (q (w 0x60429f82290426 0x224c06289a50876 0x176c2d8807704ca 0x5c44a88471112) (w 0x309a01bc021009a 0x10ec09f8d0b090a 0x74010804d01da 0x373c022802c80ef)))) (q (q (q (w 0x1444293879f0dae 0x13400b81fb0bb6 0x23e03b80210b62 0x191c258821f1451) (w 0x327c72581a70ed2 0x176c026852104ca 0x23c00e8021167a 0x55c00e4037806e)) (q (w 0x118c541408f802e 0x18ec0fd813f08da 0xe4047801d0042 0x130c6e782268123) (w 0x144424c86d70f3e 0x11647258cc70a4e 0xdc2cb8ac50b62 0x840fd8091011e))) (q (q (w 0x8a4117813e811f 0x740478039033e 0x181a047c02103f6 0xec4d2854d0c3a) (w 0x4fc21e88f10302 0xee29386d7008a 0x11401d821b0189 0x8a43cf86d71b9e)) (q (w 0x5c03b85110a4e 0x23c01b85b1009a 0x74624802103f6 0x11a4029803e803b) (w 0xb12010c01110a2 0x4415803787e2 0x11dc136403b802e 0xec00e80011066))))) (q (q (q (q (w 0x5c000882a8077 0x13619a8832807f 0xee00e803b0002 0x165c01f80c70589) (w 0x20cc23b853f0076 0x20da01fc01d0002 0x13f434e83b3174e 0x14d43a287310a02)) (q (w 0x11dc078849908ee 0xec01f8833107e 0x2b0201dc001003a 0x5c288814500be) (w 0xdc01fc03b003a 0xadc09c805a806f 0x269418b84fd0a02 0x1e141db8531163e))) (q (q (w 0x1b5c02282870a22 0xc3418481bf0a4e 0x11dc56b40538876 0x399c088853f06a6) (w 0x307c16681b300a6 0x2694186868702ce 0x1394687801d0876 0x14e01b803b007e)) (q (w 0x16e00e8cc11145 0x373402d8ad70e45 0x30a203bc01d1146 0xdc047c0f1130e) (w 0x14c24c803b003a 0xb2029c037066a 0x215446a80c50436 0xcd400e80171146)))) (q (q (q (w 0xb601b80530b62 0xde01681dd007d 0x14e3cc87451969 0x30a2048c01d0a11) (w 0x3134280830d040e 0x29e259869d1c8a 0x13f40c3850100a5 0x59c0b28bcd160a)) (q (w 0xec00e843b061a 0x1240538037050e 0xdc01d802d0122 0x172c0984053803a) (w 0x2ab2048c8a5115a 0x11dc04884770a0e 0x126400e8037011e 0x1c12029c03b00a6))) (q (q (w 0x2dec03b8ad7041a 0x228c02d853f1b4e 0xdc11c8287003a 0xcd4029802d0076) (w 0x16c062403b806e 0x235442a88a3002e 0x76c07a405b803a 0x1484557801d119a)) (q (w 0xb62d8802d00b6 0x11ca02dc47701e1 0x16c24c407788ee 0x14c01d803f005a) (w 0x8fc138402d806e 0xda41ce813501f2 0x7d40178303000a 0x12414b8169002e))))))) (q (q (q (q (q (q (w 0x38bc04b876f07f6 0x74016801703ea 0x21c01640378002 0x1bfc27480928077) (w 0x17142e081bf0b1a 0x1c44ea81410766 0x204422185c900d6 0x1d0401d8287179e)) (q (w 0x14d405884530f0a 0x20b42ed86690cce 0xfec4198839104a 0xb41118507003a) (w 0xc641a48876807f 0x20442fe85d70e7a 0xec1438bcf0436 0x2f6429b8a7f13d2))) (q (q (w 0xb400b83fb007e 0x20cc41c8825105a 0xdc2d8801d0002 0x17e42368d3e8003) (w 0xb46248000802f 0x1d1200ec3290003 0x8147078b9b0ca6 0x428887010f0a)) (q (w 0x17e449c8423012e 0x8cc2cd83270bee 0x248c1b2402d8002 0x383c0098744806f) (w 0x24e404b8205006e 0x1c0411985db0a52 0x276c28887850eaa 0x812009c0010a6e)))) (q (q (q (w 0x4c04b8899062a 0x1c0401682331272 0xb22009c0010a22 0x4009859b0196) (w 0xe0416188ce805b 0x8cc009802d0da2 0x75400040138002 0x1e0c2ae866a805b)) (q (w 0x2f1c2b0826713ce 0xde000811f06ba 0x16cc2a58c7506c5 0x36ac3f883470682) (w 0x279c49787db00c6 0x2144046403b8002 0xb6401a839f015e 0x1ee413d830d1b56))) (q (q (w 0xcdc34187f10f46 0x4071834706ae 0x14e2a589c4807f 0x16e00080ad15ea) (w 0x16c40180530cd5 0xfc00083410932 0x279c2ae805d0076 0x8c407185110eaa)) (q (w 0x1b9a01dc001006e 0x226c068805f0706 0x1e742c488471132 0x642d48499041e) (w 0xec07b812b0006 0x84422c82310a22 0x400985270d66 0x2e7c1b9848e8077))))) (q (q (q (q (w 0xfe46c880107ce 0x158413385ed18b9 0x47c1ae8dff178e 0x2e542a240538002) (w 0x17a41398401053a 0x163c01f405b8002 0x1a8402d85a10816 0x1d543808cc30926)) (q (w 0x16e29887930a22 0x223c41982f50b11 0x11dc40e881080bb 0x172c09c81bf00ba) (w 0xfa02ec53712e6 0x17444c886511ea 0x1d54380805b01ee 0x14c01382110a22))) (q (q (w 0x8c4009803b02f2 0xdc029403b8002 0xde009803b012e 0x226444d81010271) (w 0x144438081b9062a 0xee04b853712e6 0x11cc2aa884718d5 0x14440c083150632)) (q (w 0x383c247814f08ee 0xdc49c803a807f 0x201bc0010026 0xaf400040538576) (w 0x1761ab800080b7 0x2035c3550001 0x8dc0004071845a 0x2361198000810f)))) (q (q (q (w 0x2047c55b0001 0x4ac0004091825a 0x29e08f80008127 0x2062c1290001) (w 0xcf400040cb824a 0x35608d800081a3 0x2073c1130001 0x45c00040ed8242)) (q (w 0x3d619f800081e7 0x207cc3430001 0xd7400040fb8682 0x4261a280008203) (w 0x2087c2c30001 0x8c400040e381c6 0x44e16380008223 0x208ac3370001))) (q (q (w 0xcec000411786b6 0x47653d80008237 0x208fca1d0001 0x13dc00041218c56) (w 0x49615080008247 0x2094cc710001 0x11ec000412b95ea 0x4be65d8000825b)) (q (w 0x2098c2ab0001 0x743364133855a 0x4de1578000826b 0x20a0c2c90001) (w 0x24e400040ef81de 0x55636a8000829b 0x20adcd1f0001 0x31b400041878da2)))))) (q (q (q (q (q (w 0x65616d8000831b 0x20cbc7630001 0x1c0c0004199960e 0x69e38580008337) (w 0x20d4cd8f0001 0x7437d41b38e9e 0x6fe6f380008377 0x20e0c2df0001)) (q (w 0x1fcc00041c38b32 0x72e6cd8000838f 0x20e6c2e90001 0x1f5400041d18f86) (w 0x75617d800083a7 0x20edcb910001 0x1fe400041dd9ca6 0x7de3f6800083e3))) (q (q (w 0x20fdc4e70001 0x30340004201863a 0x82670580008407 0x2106c37d0001) (w 0x81400040bd817a 0x84e2ae8000840b 0x210dc2810001 0x2f1c000421d85da)) (q (w 0x8866628000843f 0x2114cccd0001 0x7404f422d9446 0x8be12a8000813f) (w 0x2118c8290001 0x2164000422b8456 0x6de0db80008467 0x203fc07f0001)))) (q (q (q (w 0xe04000423590f2 0x8e62708000846f 0x211fc38f0001 0x63c00042498642) (w 0xce0198000831f 0x2125c6ab0001 0xe5c000424f8726 0x956364800084a7)) (q (w 0x2130c39f0001 0xce400040c18182 0x5ee0bd800084cb 0x20b8c1710001) (w 0x39b400041fd83fa 0x82e105800084d3 0x2136c3950001 0x7ac000415382a6))) (q (q (w 0x9be4e5800083d7 0x2025c04b0001 0x7403c400181ca 0x7600e807480f3) (w 0x1a0a03ac2930379 0x39609a8245048e 0x3be12580ef00e9 0x4d20dec79d01ee)) (q (w 0x177c33541358082 0x15844f3826704b2 0x9160538101043e 0x91e358865f0505) (w 0x91c24c808b0231 0x3441ec803c8233 0x1acc3b0811901ee 0xdcc23f403d8a4e))))) (q (q (q (q (w 0x604400850f069e 0x20e413186f7100a 0x91401e882b104a 0x6aa01ec013006e) (w 0x83a08cc3d901a2 0x22e24c83590116 0x22a0d5c27d05b1 0xdc088803d0232)) (q (w 0x1a7201ec0130ec2 0xf64318808f08e2 0x6f401241198072 0x126429386b3041e) (w 0xdc00987610232 0x383c6904025807a 0x14443cf810d11b2 0x22c3b086b10c7a))) (q (q (w 0x9601280370026 0xdc04b82450299 0x124201bc013004a 0x1fc1dc8cc301b2) (w 0x1dbc0f78219014e 0x7d41118111012e 0xde01b80250026 0x36414e831509dd)) (q (w 0x1dbc053807f0212 0x7d41118037012e 0x16a40c74025804a 0xada01ec049006f) (w 0x18a4191858f124a 0x124c184829d02aa 0x4440718cc30572 0x14c43c9804903c2)))) (q (q (q (w 0x22c068830a8117 0x51c02481e102f2 0x94009803d0092 0x1240f082788117) (w 0x25a045c0250116 0xf410c410d843e 0x2634086810f10e6 0x7bc111853712e6)) (q (w 0x4e00980250116 0x4ac2a5850706c5 0x77a012c499015a 0x214423c408b81b2) (w 0xd405780890716 0xe1433e830d1b56 0x9bc0cc834703ee 0x38c293870901f6))) (q (q (w 0x24ac0a8841a806b 0x19ac109844908aa 0x14443aa83630a96 0x2946b0875f0a02) (w 0xb401a811500a6 0x4c465782610026 0x28a01ac013005a 0x3c65740898e7e)) (q (w 0xb40988089006a 0x8c6dd40358026 0x14c420827d1ac2 0x14443aa8261195e) (w 0x302c2808c6e8047 0xf4c165849905ca 0xd1c07d8023000e 0xe24341830d1992))))))))) (q (q (q (q (q (q (q (q (w 0x14d43a087091046 0xecc369827b0a4e 0x4c016803514de 0x16ac06040238262) (w 0x8c0b480970202 0x4c01681310da6 0x3e4080803a8047 0x3662011c02d0046)) (q (w 0xd1c0808385007e 0x1e143aa85270e12 0x22c107402d8a22 0x2afc01ac49906b2) (w 0x3ec14e8261015a 0x28a01dc023005a 0xec01a8007008e 0x8c01680fb053a))) (q (q (w 0x1dc70740358026 0x1c2401a827b0712 0xd601185270a22 0x8640f7893717a9) (w 0x1de41088035131a 0x166c01181370a6e 0xb201ac0130262 0xd407c8101012e)) (q (w 0xd1c07c40238046 0x4a407e813c805b 0x211c44a8893101a 0xd1c08083e70dee) (w 0xe1a01ac5270e12 0xf4c24c85070f5a 0x6ac53784cb0766 0x8fc01a826503aa)))) (q (q (q (w 0x6ac0ea403b811a 0x25c3b782530202 0xfc009803a807f 0x75c433403b8046) (w 0x4240d18279022e 0xec096824b01f2 0xa7a01dc023047e 0x75c29381ab1b76)) (q (w 0xd413281d500be 0x8e01180130a22 0x8640f781ed17a9 0x4c0118223131a) (w 0xd2011c08d0076 0x3e40098101012e 0x53c46a40238046 0x2243e482608077))) (q (q (w 0xc54400874904f6 0x2e201fc08d047e 0x162458c801b0766 0x20ac44c88930816) (w 0xfc29b8973108e 0x23428880f700be 0x98201fc0230026 0xe1a03bc2350b52)) (q (w 0x1dc24c850701b2 0x22e04687610b12 0x22c10780770931 0x234011876101ee) (w 0xecc028403f807e 0x15c283808d0f5a 0x4c01f822303ea 0x11a42a58080807f))))) (q (q (q (q (w 0xb9473b802b02c2 0x9ec13c81af09b2 0x80407a812f03f6 0xd43c2874d041a) (w 0x17e411f85110a6a 0x166c2fb84010be6 0x1cfc0d7405181ee 0xd409781fb04f2)) (q (w 0x8c0098051047e 0x1ebc09f4051807e 0x9e4015846908da 0x83407a827b011e) (w 0x144009823f006a 0x1cfc13c402b807e 0xd403bc0f5011e 0x8fc00980510056))) (q (q (w 0x16c03a402b807e 0x15c06c887c80a3 0x141c0fa822317aa 0x14407a40818446) (w 0x25c3b781010746 0x1ac093808880a3 0x1dc04b876f0386 0xac04080510026)) (q (w 0x8c009823f007e 0x224c49b888e8057 0x18f4291403f9132 0x182c30686570cea) (w 0xc542fc85110f3e 0x35c01f80519002 0x844046811b02f2 0x4c29b87790046)))) (q (q (q (w 0x2b3c09b403f8056 0x1a6c023827880d7 0x149c359835f0932 0x20aa023c5350e9a) (w 0x9ec02380819002 0x3dc01a812f04ea 0xac2cd806b007e 0x226201fc0130046)) (q (w 0x81470783150662 0x1d5429387090bb6 0x11e01585110f0a 0x41433c84050bdd) (w 0x179c3a480430a1e 0x14418a80cf033a 0x17c0c085370ef2 0x4d2021c01b0a22))) (q (q (w 0x200406780430516 0x1c4c16840438036 0x224c0ae83710a1e 0x16240218899028a) (w 0x1e1401d85350e9a 0x30fa021c1810a22 0x20ac41e83fb00a2 0x1e140bc80350086)) (q (w 0x11c01f802b0a22 0x8e009802301ee 0x141c1dc87ad00fd 0x88c0f782190ede) (w 0x8e015802303ea 0x1d14247818b0205 0x1cc4288875508ee 0xec29b87790a6a)))))) (q (q (q (q (q (w 0x2052015c5110f0a 0x1d201ac59f0e8a 0x14024403f80ba 0x4c2cd803d026e) (w 0x88403540058046 0x7c411b818708b2 0x4c0468005043a 0xf401140058046)) (q (w 0x140414e83908087 0x1d142c785cb0572 0x25cc46988ef1bd2 0x12429887930a6e) (w 0x1462838106808f 0x1f4072405f91a2 0x17c204893700d2 0x27458c83b30ad2))) (q (q (w 0x14dc3bc89730b1e 0x1c28887850076 0x96a02fc0490032 0x102424784770a0e) (w 0x60402f88d9056e 0xec29a87310eaa 0x17e02385110f0a 0x299c03c829d0571)) (q (w 0x11c02f883d1066 0x1e1401d804902f2 0x21cc10c403b8a22 0xec111898d03de) (w 0x8c009853712e6 0x8c0d08043000a 0x55a009c22d000b 0x3124002817b02da)))) (q (q (q (w 0x15442b94023800a 0x239c46f88d1102e 0x234c66888148077 0x1d3401d80f108ee) (w 0x78409081410a6a 0x59c07b80e70092 0x14009803d02f6 0x160028c490046)) (q (w 0x1ee2009c0a7012d 0x8e07182610356 0xee0498091080d 0x28a00dc01b0b11) (w 0x1ee201ec1d906c2 0x149c384803d0332 0x3ec1a3800501c6 0x12642838c0a807b))) (q (q (w 0x152021c5350e82 0x982023c7b903b2 0x165c00280558296 0xf4137809680bf) (w 0x23402f403d8212 0x17c029804680bf 0x2342cb80e3000a 0x3c424c4047807a)) (q (w 0xafc3b780539b4e 0x16c089852d0046 0x140888047011e 0x89a01ec0ef007a) (w 0x21444a8893141e 0x11642d880478932 0x3dc10785971c96 0x9840498e4b0932))))) (q (q (q (q (w 0xf404685970756 0x11c107405f800a 0x152023c4990b62 0xf42cb80050126) (w 0x14042cf4055811a 0x1e6055802709f6 0x14180826101e6 0x23402f8597007a)) (q (w 0xd7c409407f80aa 0x1d3402a807f0932 0x3dc02f85350d1a 0x25a02ac08d007a) (w 0x141d5826101e6 0x204a02fc08d0b2e 0x88c07b801302ee 0x15402f85350e9a))) (q (q (w 0x19e202ac08d007a 0x103c4238a0f02ea 0x17a44eb80d9074e 0x83c29a801b0b12) (w 0x163424c84590c5e 0x24c65487a50156 0x3dc2968261012a 0x15401e80d10422)) (q (w 0xa9c34e401b800a 0x83c18a809e80bf 0x17c24c83590a4e 0x29c049802704c2) (w 0x154002801b007a 0x9840e6807880bf 0x6c01e811b05a6 0x17e02f8055000a)))) (q (q (q (w 0x12641ac8085041d 0x6c01e80f700be 0x14b40e680968037 0x163425d405f800a) (w 0x2f5410c80f31a22 0x1de40078097131a 0x46c108805f0a6e 0x6c01e801301a2)) (q (w 0x8aa009c08d00aa 0x108c0498091034a 0x6bc08081fa8037 0x11aa02ac0f301aa) (w 0x8040ad82790e5e 0x17c0db803e80bf 0x14196801b00aa 0xf200dc013007a))) (q (q (w 0x4c002832d0076 0x2b0c27f403b8036 0xd6201fcdd51566 0x20401f849902a6) (w 0x50439785350d1a 0x83407a827b053a 0xec035858d0442 0xf4009801b017a)) (q (w 0x212401487208037 0xa62cb832d1c96 0x244014832d080d 0xf407b80050126) (w 0x11a014c01b0026 0xa42cb8e4b08b2 0x1401e80f70036 0x167c68987ae8077))))))) (q (q (q (q (q (q (w 0x14d43a68e0f1c46 0x68c06a80270372 0x17416780f5025e 0x9d41bb886704f6) (w 0xd7c24c830104f2 0x1d34346859701ee 0x1429387090a6a 0x33240dc403f836e)) (q (w 0xa4009803d007e 0x6c01d85270e12 0x3cc06a80648037 0x4c13a4029800a) (w 0xcb401480968077 0x4c01e8005007f 0x17407a401b8036 0x11e0e0807500b6))) (q (q (w 0x14049809100c9 0x141c52884f080ab 0x12640ca872905c6 0x1d4192846d150a) (w 0x13c14982991642 0x644265832d01ee 0x2ac330851a809f 0x13c047806500ee)) (q (w 0x11c014827509b2 0x7f4009832d00aa 0x11e01e80050036 0x1db402d80a101e9) (w 0x9ec014827d0512 0xf402a80130076 0x1774075404f8036 0x2cc22b866b0f06)))) (q (q (q (w 0x97c12e8053091a 0x219c148815b01ea 0xec26c827903b2 0x1540148047009e) (w 0x4c00d803d000a 0xfc0028013065a 0x4e0098005007a 0x31c0f181410b2d)) (q (w 0x78c09080050026 0x9e2009c0050026 0x1400381e50046 0x6e0b38012800f) (w 0x6b2011c29101f1 0x32c00280e3065a 0x3c2014c01301da 0x1c0b281691b4e))) (q (q (w 0x3b4032852d0932 0x5ec002801b0196 0x31243bf40078026 0x2e2c288870104f6) (w 0xcb40a5812509b2 0x3b40028065000e 0x1e009801b0196 0x5c407180290045)) (q (w 0x484002801302f6 0x16002800703c6 0xd1c0808097134a 0xc540418898800f) (w 0xa1c022843b076e 0x14dc4f485110f0a 0x73a009c0050bb6 0x15c0f7829d01b2))))) (q (q (q (q (w 0x1c298868901f6 0x4c0fa8223000a 0x8e1a389a48037 0x4ac5af83f90049) (w 0x3ec1658619031a 0x378404b40238046 0x5a400782410476 0xdd40dd40238046)) (q (w 0x10ec0f98a9905ae 0x6d44d28c55008a 0x25a012c53713d2 0x95c01281690292) (w 0x57c006823d0486 0x3ec14e82cb014a 0x37545598023000e 0x1e10880050036))) (q (q (w 0x2eec030876f0369 0x1c00282870dfe 0xb44d240078422 0x26a003c007000a) (w 0x1a240bb883d1992 0x14dc298870113d2 0x360fa80050a22 0x340bb81831079)) (q (w 0x1c0fa853712e6 0x40405a4007800a 0x8e108824a8037 0x17a2012c86b0009) (w 0x9ac1d9846d14d6 0x25cc09c8b190e96 0x226c143824d0a6e 0x4c43588990816)))) (q (q (q (w 0x72437f4029800a 0x32011c023005b 0x8c2006c0290bb6 0x9c0d4804b061e) (w 0x20f426a816b02de 0x1c0148169001a 0x8c0fa400d800a 0x3400280070052)) (q (w 0x1552003c005050e 0x1204028836b1b6e 0x211c18d853f138a 0x269416b8287112a) (w 0x17d2006c0050876 0x12011c429010e 0x32013c025049a 0x329c24c853513ae))) (q (q (w 0x9405f882b004e 0x198c011400d8052 0x1cc00240238246 0xa61868a6c804f) (w 0xcd401481bf038d 0x1421d89a5068e 0x9b2011c00d0046 0xa41a388150396)) (q (w 0x234c21d89a506ea 0x1403988d510aa 0x140268023001a 0x176c0e280048047) (w 0x1d2c41e40298046 0xfec00282870046 0xdd446940238052 0x6c412180010376)))))) (q (q (q (q (q (w 0x215c0cb885511aa 0xc641868a6d023a 0x1cc21d89a50636 0xbc07f85b68003) (w 0x2a9c2c781390b96 0x12403988d91852 0x40bc8531163e 0x1340118005001a)) (q (w 0x154c70d4001800a 0x60457d89c506a2 0x275c288836b0636 0xc1a011c2d70a6a) (w 0x5c2fa402984d2 0xa421380870e72 0x1e14002843b061a 0x342d6818f0a22))) (q (q (w 0x9a409940178002 0x192017c0050072 0xee01c802f0126 0x1dac3c5846d0535) (w 0xf616b82870422 0xf407c80f704fd 0xc341a380230052 0x126421d89a5050e)) (q (w 0x14443c2845905e2 0x19c29386d7008a 0xec298879303f2 0x165c7258c9f000a) (w 0x3400080170b62 0xa621381dc8047 0xd1c07a82110191 0xee1348005134a)))) (q (q (q (w 0x9a4160403d8072 0x8c024403f800a 0x340008037001a 0x1406680008047) (w 0x1b5c01b803a808b 0x5c2cd80290a4e 0x20da00bc00d0002 0x149c36b803d044a)) (q (w 0x20e422c8045106a 0x464f85b10046 0xde00680170b2e 0xe401780930e41) (w 0x85400f80ba805f 0x16e42de8c550b9a 0x20e441284e510a6 0xfa00fce43061a))) (q (q (w 0xbc0c9829d023e 0xd1c00f8835031e 0x116421d89a505ae 0x2c7c29386d714ce) (w 0xdc41e85310f26 0x140118017107e 0x6a000c00d0002 0x5a404b8e2f014e)) (q (w 0x12006c001001e 0x13b200bc0011a12 0x56429a874d18ca 0x126c00780430766) (w 0x42a00dc22317aa 0x14ec01080d50ac6 0x38bc04b876f03d6 0x400d801f8062))))) (q (q (q (q (w 0xa9200dc017001a 0x1c2bc80f70afe 0x14d43a6874103ea 0x4111849b0036) (w 0x2f5400d801700b2 0x30c200bc001001a 0x50c29c845d0132 0x114c3a0874d06de)) (q (w 0x20dc29a887d0162 0x41118507001a 0x20cc0028839104a 0xe8200dc01707f6) (w 0x94438c861508fa 0x345ea81bb0c66 0x2ac42eb85d505ba 0x332470487870cb2))) (q (q (w 0x5fc41c882503ea 0x1c2429a8741050e 0x14443cf87850a4e 0x88c2838459000a) (w 0x6c00f80170002 0x37a006c0010b62 0xa9410b857f01a6 0x70c02088370032)) (q (w 0x1c01680f7014e 0x61404b882503ea 0x14d43a68741050e 0x20f40008223000a) (w 0x6c22c8017001a 0x4006801b00b2 0x39c2308e048003 0x360b38000800f)))) (q (q (q (w 0x1200bc4851b75 0x80a00cc00109b6 0x369c29f401b8152 0x6c01a836d1716) (w 0x39c00c8005050e 0x6e000800d018a 0x28a400d8795031d 0x3406580c501da)) (q (w 0x58a006c0010032 0x340b48001000e 0xcc55780648003 0x1e00085210472) (w 0x87403983ef040d 0x387a006c0050002 0x874002800d00e6 0x872006ce2f0002))) (q (q (w 0x223a00cc001004e 0x116a00dc7f50626 0x43348005004e 0x8621d8004803f) (w 0x14013801b0875 0xc4c21d401b9c5e 0x38bc00d87e51056 0xfd2006c00d000a)) (q (w 0x10ec00dc16903b6 0x8e00680051b56 0x9e21d830d04a9 0x6c0008023000a) (w 0x5f40f4400d801a 0x8a443083c7170a 0x1429086dd0c6a 0x8e0008459043a)))))))) (q (q (q (q (q (w 0x23c2ec83d50609 0x8c0d380290452 0x82011c0010a42 0x3422c821d1b56) (w 0x86717800d8002 0x36010801b0019 0x7a00dc4250335 0x1a2a009c0130046)) (q (w 0xa1c2e58255061a 0x1c00c883d07f6 0x4009821d08b2 0x254c17e4007800a) (w 0x5dc00340138cb6 0x267402082168033 0x36c06983b90dae 0x3824009895f0f52))) (q (q (w 0xa1c28381c90b96 0x2094334883d1992 0x1ec00080050032 0x1c11181f50ede) (w 0xc1c0b981fe8027 0x43c10580710242 0x25c009800d0002 0x6cc4244007800e)) (q (w 0xd8c236854b150e 0x283c12680390a7e 0x94002800107da 0x19c4d78b4e8027) (w 0x283c29889f900da 0x120423e85ad0932 0x224c29f846d01c2 0x9442388950026)))) (q (q (q (w 0x283c38a4013800a 0x143c2fe80dc8033 0xc640c0838719d2 0x18c21d84330636) (w 0x340008631049a 0x226c44a88470ec2 0x1428887851132 0x9444a88990032)) (q (w 0x6d400980070002 0x40134013800a 0x532009c013000a 0x4042b08d5f061e) (w 0x29c3b78007000a 0x4a00cc013012e 0xb7400e401f82ee 0x4ec5ec87870bae))) (q (q (w 0x1dd441c8825012e 0x27a428887011baa 0x1d0c2e483670a6e 0x141c00380051992) (w 0x15c0098223003e 0x367a00ec013003e 0x74c25d8e070466 0x4040f5801903a2)) (q (w 0x1dbc0078007001a 0x4c04b801d021e 0x2e2c00640078002 0x76c702400f800e) (w 0xad400b853e8027 0x4a002c005001e 0x1c0028169001e 0x92400d8760800b))))) (q (q (q (q (w 0x59470280e909fa 0x241198b8b03ce 0x3b418683231452 0x5cc06580c501ce) (w 0x43c090822f060e 0x340008007000a 0x2002c00b0003 0x4400040078736)) (q (w 0x2e00a80008013 0x2006c3990001 0x2304000400f909e 0x1400580028023) (w 0x2a0400040038012 0x560cf80008027 0x5e33a82091a79 0x29c2a5842f0ce9))) (q (q (w 0x2c002854913e2 0x1c00680010012 0x62408280c28033 0x2cac01580b700fa) (w 0x125411187450cea 0x1bc00c88bd0812 0x14d434689d700d2 0x5446388b508ee)) (q (w 0x4c12788cb1062 0x3e0008011001e 0x3c23b821b002d 0x140048003116a) (w 0x3400380010016 0x2001c00f1892 0x3167a 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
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
  intro h7 h32 h48 h55 h56 h59 h60 h61 h75 h95 h96 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3935,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z999 82),Z1852,(R u126 Z2787 126)⟩,⟨⟨Z395,Z4027,Z395,Z395⟩,(R u32 Z1187 32),(R u56 (R u48 Z2028 48) 56),Z3326⟩,⟨⟨Z630,Z4153,Z630,Z630⟩,Z1369,Z2223,Z3614⟩,⟨(R u48 Z795 48),(R u32 Z1623 32),(R u48 Z2450 48),Z3817⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3956,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1044,Z1888,Z2932⟩,⟨⟨(R u1 Z426 1),Z4052,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1239,Z2083,Z3422⟩,⟨Z656,Z1423,(R (R Z2270 u112 112) u124 124),Z3663⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3978,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1075,(R u34 Z1918 34),(R u60 Z2969 60)⟩,⟨⟨(R Z510 u66 66),Z4089,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1273,Z2117,Z3498⟩,⟨Z701,(R (R Z1496 u95 95) u125 125),(R (R Z2323 u111 111) u125 125),Z3722⟩,⟨Z922,Z1769,(R (R Z2641 u119 119) u123 123),Z3896⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4002,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1119 82),Z1985,(R u128 (R u126 Z3216 126) 128)⟩,⟨⟨Z581,Z4116,Z581,Z581⟩,(R u82 Z1316 82),(R u98 Z2163 98),Z3564⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u126 Z1546 126),(R u126 Z2365 126),Z3765⟩,⟨Z960,(R u34 Z1800 34),Z2719,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3942,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1009 82),Z1866,(R u56 Z2871 56)⟩,⟨⟨(R Z400 u71 71),Z4034,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u56 Z1192 56),Z2044,Z3333⟩,⟨Z634,(R (R (R Z1392 u75 75) u95 95) u123 123),(R u48 Z2230 48),Z3619⟩,⟨Z805,(R (R u32 Z1631 32) u64 64),(R (R u48 Z2459 48) u64 64),Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3963,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1053,Z1898,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4057,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1248,Z2091,Z3456⟩,⟨Z660,Z1447,Z2276,Z3680⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),(R u98 (R u82 Z2577 82) 98),Z3864⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3984,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1083 18),(R u98 Z1937 98),(R u126 Z2998 126)⟩,⟨⟨Z518,Z4093,Z518,Z518⟩,Z1282,(R u34 Z2128 34),Z3519⟩,⟨Z718,(R u32 Z1501 32),(R (R Z2328 u111 111) u125 125),Z3737⟩,⟨Z935,Z1779,Z2647,Z3900⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4007,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1135 7),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u126 Z3220 126)⟩,⟨⟨Z610,Z4121,Z610,Z610⟩,(R u82 Z1325 82),Z2179,Z3577⟩,⟨Z777,(R u63 (R u32 Z1563 32) 63),(R u63 (R u48 Z2385 48) 63),Z3784⟩,⟨Z964,(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3947,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1023,Z1874,(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨(R Z404 u71 71),Z4039,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1211,(R (R Z2063 u112 112) u120 120),Z3341⟩,⟨Z646,(R u32 Z1399 32),(R u48 Z2236 48),Z3635⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 (R u1 Z1666 1) 34),Z2511,Z3835⟩⟩,⟨⟨⟨Z175,Z3968,Z175,Z175⟩,Z1063,Z1904,Z2958⟩,⟨⟨Z469,Z4062,Z469,Z469⟩,Z1259,Z2100,Z3465⟩,⟨Z666,(R Z1470 u61 61),(R Z2297 u61 61),Z3686⟩,⟨(R u82 Z906 82),(R u98 (R Z1745 u66 66) 98),Z2594,Z3880⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3991,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1094 18),(R u98 Z1944 98),(R u60 Z3087 60)⟩,⟨⟨Z525,Z4103,Z525,Z525⟩,(R u18 Z1290 18),(R u98 Z2145 98),Z3539⟩,⟨Z722,(R u32 Z1514 32),(R u48 Z2333 48),Z3749⟩,⟨Z940,Z1789,(R u60 Z2655 60),Z3905⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4017,(R u7 Z319 7),(R u7 Z319 7)⟩,(R (R Z1176 u71 71) u95 95),(R u56 Z2014 56),Z3317⟩,⟨⟨(R Z615 u75 75),Z4128,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1341,(R Z2195 u59 59),Z3591⟩,⟨(R u48 Z784 48),(R u63 Z1571 63),(R u63 Z2394 63),Z3792⟩,⟨(R u18 Z971 18),(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125),Z3926⟩⟩⟩,⟨⟨⟨⟨Z88,Z3951,Z88,Z88⟩,Z1037,Z1881,Z2912⟩,⟨⟨(R u1 Z417 1),Z4044,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1233 u96 96) u120 120),Z2070,Z3388⟩,⟨Z651,(R u60 (R u32 Z1407 32) 60),(R u60 (R u48 Z2242 48) 60),Z3644⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1692 65) 98),Z2537,Z3848⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3973,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1070,(R u34 Z1911 34),(R Z2962 u123 123)⟩,⟨⟨Z492,Z4082,Z492,Z492⟩,Z1265,Z2109,Z3491⟩,⟨Z670,Z1479,Z2307,Z3716⟩,⟨(R u82 Z912 82),Z1763,(R (R Z2616 u55 55) u59 59),Z3884⟩⟩,⟨⟨⟨Z287,Z3995,Z287,Z287⟩,(R u82 Z1109 82),Z1958,(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨Z531,Z4108,Z531,Z531⟩,(R u18 Z1302 18),(R u98 Z2154 98),Z3553⟩,⟨(R u7 Z726 7),Z1534,(R u126 Z2361 126),Z3761⟩,⟨Z950,Z1794,(R (R Z2699 u120 120) u124 124),Z3910⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4022,(R u7 Z323 7),(R u7 Z323 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u48 Z2020 48),Z3321⟩,⟨⟨Z619,Z4143,Z619,Z619⟩,(R Z1363 u59 59),(R (R Z2218 u75 75) u111 111),Z3596⟩,⟨(R u32 Z789 32),(R u32 Z1612 32),(R u63 Z2401 63),Z3806⟩,⟨(R u18 Z984 18),(R u98 Z1839 98),Z2753,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3937,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),Z1854,(R u126 Z2788 126)⟩,⟨⟨Z397,Z4028,Z397,Z397⟩,(R u56 Z1189 56),(R u48 Z2029 48),Z3327⟩,⟨⟨Z631,Z4155,Z631,Z631⟩,(R (R Z1388 u75 75) u95 95),(R u48 Z2224 48),Z3616⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R u32 Z1628 32) u64 64),(R u48 Z2453 48),Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3958,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1046,Z1892,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4053,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1241,Z2086,Z3424⟩,⟨Z657,Z1428,(R (R Z2272 u112 112) u124 124),Z3665⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1730 98),(R u34 (R u18 Z2557 18) 34),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3981,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1076,(R u34 Z1922 34),(R u60 Z2981 60)⟩,⟨⟨Z513,Z4090,Z513,Z513⟩,Z1274,(R u34 Z2119 34),Z3500⟩,⟨Z703,(R (R Z1497 u95 95) u125 125),(R (R Z2325 u111 111) u125 125),Z3724⟩,⟨Z924,Z1770,(R (R Z2642 u119 119) u123 123),Z3897⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4003,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),(R u128 (R u126 Z3217 126) 128)⟩,⟨⟨Z606,Z4117,Z606,Z606⟩,(R u82 Z1319 82),Z2166,Z3572⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u63 (R u32 Z1557 32) 63),(R u126 Z2374 126),Z3767⟩,⟨Z961,(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3943,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1010 82),Z1867,(R u56 Z2872 56)⟩,⟨⟨(R Z401 u71 71),Z4036,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u56 (R u32 Z1197 32) 56),(R (R Z2058 u112 112) u120 120),Z3335⟩,⟨Z637,(R (R (R Z1393 u75 75) u95 95) u123 123),(R u60 Z2231 60),Z3620⟩,⟨Z808,(R (R u32 Z1632 32) u64 64),(R (R u48 Z2460 48) u64 64),Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3964,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,Z1900,Z2946⟩,⟨⟨(R u65 Z450 65),Z4058,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1251,Z2093,Z3458⟩,⟨Z663,Z1452,Z2281,Z3682⟩,⟨(R u82 Z901 82),(R u98 Z1739 98),(R u98 (R u82 Z2583 82) 98),Z3866⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3985,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1087 18),(R u98 Z1938 98),(R Z3015 u124 124)⟩,⟨⟨Z519,Z4094,Z519,Z519⟩,Z1285,(R u34 Z2131 34),Z3521⟩,⟨Z719,(R u32 Z1502 32),Z2329,Z3738⟩,⟨Z936,Z1780,(R u60 (R u56 Z2652 56) 60),Z3901⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4008,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1141 7),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨(R Z612 u75 75),Z4125,(R Z612 u75 75),(R Z612 u75 75)⟩,(R u82 Z1328 82),Z2185,Z3578⟩,⟨(R u32 Z780 32),(R u63 Z1566 63),(R u63 (R u48 Z2388 48) 63),Z3786⟩,⟨Z966,(R u98 Z1826 98),Z2732,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,Z1875,(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨Z405,Z4040,Z405,Z405⟩,Z1214,Z2064,Z3382⟩,⟨Z647,(R u32 Z1400 32),(R u60 Z2239 60),Z3639⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 (R u1 Z1668 1) 34),Z2512,Z3837⟩⟩,⟨⟨⟨Z176,Z3969,Z176,Z176⟩,Z1064,Z1905,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z483 u2 2),Z4079,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1260,Z2102,Z3467⟩,⟨Z667,(R Z1471 u61 61),(R Z2299 u61 61),Z3697⟩,⟨(R u82 Z907 82),Z1746,Z2597,Z3881⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3992,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1103 82),(R u98 Z1948 98),(R u60 Z3091 60)⟩,⟨⟨Z528,Z4104,Z528,Z528⟩,(R u18 Z1293 18),(R u98 Z2148 98),Z3540⟩,⟨Z723,(R Z1525 u62 62),(R u48 Z2342 48),Z3756⟩,⟨Z941,Z1790,(R u60 Z2656 60),Z3906⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4018,(R u7 Z320 7),(R u7 Z320 7)⟩,(R (R Z1177 u95 95) u119 119),(R u48 Z2016 48),Z3318⟩,⟨⟨(R Z616 u75 75),Z4130,(R Z616 u75 75),(R Z616 u75 75)⟩,Z1344,(R Z2196 u59 59),Z3593⟩,⟨(R u32 Z785 32),(R u63 Z1572 63),(R u63 Z2396 63),Z3801⟩,⟨(R u18 Z972 18),(R u98 Z1836 98),(R (R Z2748 u119 119) u125 125),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3953,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1038,Z1882,Z2920⟩,⟨⟨(R u1 Z420 1),Z4045,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1234 u96 96) u120 120),Z2076,Z3390⟩,⟨Z652,(R u60 (R u32 Z1412 32) 60),(R u60 Z2243 60),Z3649⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1694 65) 98),Z2538,Z3849⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3974,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1071,(R u34 Z1912 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z497,Z4083,Z497,Z497⟩,Z1267,Z2112,Z3493⟩,⟨Z671,Z1481,Z2309,Z3718⟩,⟨(R u82 Z914 82),Z1765,(R (R Z2619 u55 55) u59 59),Z3885⟩⟩,⟨⟨⟨Z288,Z3996,Z288,Z288⟩,(R u82 Z1113 82),(R u7 Z1965 7),(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨Z532,Z4109,Z532,Z532⟩,(R u18 Z1303 18),(R u98 Z2157 98),Z3559⟩,⟨(R u7 Z729 7),(R u126 Z1535 126),Z2362,Z3762⟩,⟨Z951,Z1795,Z2700,Z3911⟩⟩,⟨⟨⟨Z353,Z4023,Z353,Z353⟩,Z1182,(R u56 Z2021 56),Z3323⟩,⟨⟨Z621,Z4144,Z621,Z621⟩,(R Z1364 u59 59),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3602⟩,⟨(R u48 Z790 48),(R u32 Z1617 32),(R u63 Z2402 63),Z3810⟩,⟨(R u18 Z985 18),(R u98 Z1840 98),(R u56 Z2756 56),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3940,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),Z1855,Z2789⟩,⟨⟨Z398,Z4029,Z398,Z398⟩,(R u32 Z1190 32),(R u56 (R u48 Z2031 48) 56),Z3328⟩,⟨⟨Z632,Z4159,Z632,Z632⟩,(R (R Z1389 u95 95) u123 123),(R u48 Z2228 48),Z3617⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R u32 Z1629 32) u64 64),(R (R u48 Z2456 48) u64 64),Z3826⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3961,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1048,Z1893,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4054,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1242,Z2088,Z3427⟩,⟨Z658,(R (R Z1442 u96 96) u124 124),(R (R Z2274 u112 112) u124 124),Z3668⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),Z3862⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3982,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1077 18),(R u98 Z1932 98),(R Z2990 u62 62)⟩,⟨⟨Z516,Z4091,Z516,Z516⟩,Z1277,(R u34 Z2122 34),Z3505⟩,⟨Z706,(R (R Z1499 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3733⟩,⟨Z926,Z1777,(R (R Z2645 u119 119) u123 123),Z3898⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4005,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1129,(R (R Z2006 u71 71) u111 111),(R u128 (R u126 Z3218 126) 128)⟩,⟨⟨Z607,Z4118,Z607,Z607⟩,(R u82 Z1322 82),Z2170,Z3574⟩,⟨(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111),(R u63 (R u32 Z1560 32) 63),(R u126 Z2375 126),Z3773⟩,⟨Z962,(R u34 Z1810 34),(R (R Z2722 u55 55) u61 61),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3944,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),Z1868,(R u56 Z2875 56)⟩,⟨⟨(R Z402 u71 71),Z4037,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u56 (R u32 Z1200 32) 56),(R (R Z2061 u112 112) u120 120),Z3337⟩,⟨Z638,Z1394,(R u60 Z2233 60),Z3632⟩,⟨Z814,Z1659,Z2488,Z3831⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),Z3965,(R (R Z139 u71 71) u75 75),(R (R Z139 u71 71) u75 75)⟩,Z1058,Z1901,Z2947⟩,⟨⟨(R u65 Z452 65),Z4059,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1254,Z2094,Z3460⟩,⟨Z664,Z1453,Z2285,Z3683⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),(R u98 (R u82 Z2586 82) 98),Z3868⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3986,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1088 18),(R u98 Z1942 98),(R u60 Z3085 60)⟩,⟨⟨Z522,Z4097,Z522,Z522⟩,Z1286,(R u34 Z2132 34),Z3524⟩,⟨Z720,(R u32 Z1503 32),(R u48 Z2330 48),Z3739⟩,⟨Z937,Z1781,(R u56 Z2653 56),Z3902⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4011,(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1151 u55 55),Z2011,(R u63 Z3246 63)⟩,⟨⟨(R Z613 u75 75),Z4126,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u82 Z1329 82),(R Z2191 u59 59),Z3579⟩,⟨(R u48 Z781 48),(R u63 Z1568 63),(R u63 (R u48 Z2390 48) 63),Z3787⟩,⟨Z967,(R u98 Z1827 98),Z2736,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3949,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1027,Z1877,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z406,Z4042,Z406,Z406⟩,(R (R Z1230 u96 96) u120 120),Z2065,Z3384⟩,⟨Z648,(R u60 (R u32 Z1401 32) 60),(R u60 (R u48 Z2240 48) 60),Z3641⟩,⟨Z830,(R u34 (R u1 Z1669 1) 34),Z2513,Z3842⟩⟩,⟨⟨⟨Z184,Z3970,Z184,Z184⟩,Z1065,(R u34 Z1906 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z486,Z4080,Z486,Z486⟩,Z1262,Z2103,Z3488⟩,⟨Z668,(R Z1473 u61 61),(R Z2300 u61 61),Z3704⟩,⟨(R u82 Z909 82),Z1751,Z2598,Z3882⟩⟩,⟨⟨⟨Z275,Z3993,Z275,Z275⟩,(R u82 Z1107 82),(R u98 Z1950 98),(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨Z529,Z4106,Z529,Z529⟩,(R u18 Z1297 18),(R u98 Z2151 98),Z3542⟩,⟨Z724,Z1532,(R u48 Z2344 48),Z3758⟩,⟨Z948,Z1791,(R u60 (R u56 Z2664 56) 60),Z3907⟩⟩,⟨⟨⟨(R u7 Z321 7),Z4020,(R u7 Z321 7),(R u7 Z321 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u56 Z2017 56),Z3319⟩,⟨⟨Z617,Z4141,Z617,Z617⟩,Z1349,Z2198,Z3594⟩,⟨(R u48 Z786 48),(R u63 Z1573 63),(R u63 Z2398 63),Z3803⟩,⟨(R u18 Z981 18),(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3954,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1039,Z1886,Z2921⟩,⟨⟨(R u1 Z421 1),Z4047,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,Z2077,Z3397⟩,⟨Z653,(R u60 (R u32 Z1413 32) 60),Z2253,Z3651⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1695 65) 98),Z2539,Z3854⟩⟩,⟨⟨⟨Z194,Z3975,Z194,Z194⟩,Z1072,(R u34 Z1916 34),Z2965⟩,⟨⟨Z498,Z4084,Z498,Z498⟩,Z1268,Z2114,Z3495⟩,⟨Z694,Z1490,Z2311,Z3719⟩,⟨(R u82 (R Z916 u66 66) 82),Z1766,(R (R Z2620 u55 55) u59 59),Z3886⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3997,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1114 82),(R u7 Z1971 7),(R u128 (R u126 Z3214 126) 128)⟩,⟨⟨Z536,Z4111,Z536,Z536⟩,(R u18 Z1306 18),(R u98 Z2158 98),Z3560⟩,⟨(R u7 Z735 7),(R u126 Z1536 126),(R u126 Z2363 126),Z3763⟩,⟨Z952,Z1796,Z2706,Z3912⟩⟩,⟨⟨⟨Z379,Z4024,Z379,Z379⟩,(R u32 Z1184 32),(R u56 (R u48 Z2025 48) 56),Z3324⟩,⟨⟨Z622,Z4147,Z622,Z622⟩,(R Z1366 u59 59),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3603⟩,⟨(R u48 Z792 48),(R u32 Z1618 32),(R u48 Z2446 48),Z3813⟩,⟨(R u82 Z997 82),(R u98 Z1841 98),(R u56 Z2757 56),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3941,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),Z1860,(R Z2802 u120 120)⟩,⟨⟨Z399,Z4031,Z399,Z399⟩,(R u56 (R u32 Z1191 32) 56),Z2041,Z3331⟩,⟨Z633,(R (R (R Z1390 u75 75) u95 95) u123 123),(R u60 (R u48 Z2229 48) 60),Z3618⟩,⟨Z804,(R (R u32 Z1630 32) u64 64),(R (R u48 Z2458 48) u64 64),Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3962,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1051,Z1894,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4055,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1247,Z2089,Z3451⟩,⟨Z659,(R (R Z1446 u96 96) u124 124),(R (R Z2275 u112 112) u124 124),Z3670⟩,⟨(R u18 Z890 18),(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z3863⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3983,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),(R u98 Z1936 98),(R u126 Z2997 126)⟩,⟨⟨Z517,Z4092,Z517,Z517⟩,Z1280,(R u34 Z2125 34),Z3506⟩,⟨Z715,Z1500,(R Z2327 u125 125),Z3735⟩,⟨Z934,Z1778,(R (R Z2646 u119 119) u123 123),Z3899⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4006,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1132 7),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u128 (R u126 Z3219 126) 128)⟩,⟨⟨Z609,Z4119,Z609,Z609⟩,(R u82 Z1323 82),Z2174,Z3575⟩,⟨(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111),(R u63 (R u32 Z1562 32) 63),(R Z2377 u112 112),Z3774⟩,⟨Z963,(R u34 Z1811 34),(R (R Z2724 u55 55) u61 61),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3945,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),Z1872,(R u56 Z2878 56)⟩,⟨⟨(R Z403 u71 71),Z4038,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u56 (R u32 Z1202 32) 56),(R (R Z2062 u112 112) u120 120),Z3339⟩,⟨Z645,(R u32 Z1395 32),(R u60 (R u48 Z2235 48) 60),Z3633⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 (R u1 Z1663 1) 34),Z2499,Z3832⟩⟩,⟨⟨⟨Z172,Z3967,Z172,Z172⟩,Z1059,Z1903,Z2948⟩,⟨⟨(R Z455 u75 75),Z4060,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1256,Z2096,Z3463⟩,⟨Z665,(R Z1469 u61 61),Z2294,Z3684⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),(R u98 (R u82 Z2587 82) 98),Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3990,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1089 18),(R u98 Z1943 98),(R u60 Z3086 60)⟩,⟨⟨Z524,Z4098,Z524,Z524⟩,Z1288,(R u34 Z2134 34),Z3536⟩,⟨Z721,(R u32 Z1512 32),(R u48 Z2331 48),Z3745⟩,⟨Z938,Z1782,(R u56 Z2654 56),Z3904⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4012,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1156,(R u48 Z2013 48),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z614 u75 75),Z4127,(R Z614 u75 75),(R Z614 u75 75)⟩,(R u82 Z1334 82),(R Z2193 u59 59),Z3589⟩,⟨(R u32 Z783 32),(R u63 Z1569 63),(R u63 (R u48 Z2392 48) 63),Z3789⟩,⟨Z970,(R u98 Z1828 98),Z2745,Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3950,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1032,Z1880,(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4043,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1232 u96 96) u120 120),Z2067,Z3385⟩,⟨Z650,(R u60 Z1404 60),(R u48 Z2241 48),Z3642⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1689 65) 98),Z2525,Z3847⟩⟩,⟨⟨⟨Z185,Z3971,Z185,Z185⟩,Z1069,(R u34 Z1910 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z489,Z4081,Z489,Z489⟩,Z1264,Z2106,Z3489⟩,⟨Z669,Z1478,(R Z2302 u61 61),Z3706⟩,⟨(R u82 Z910 82),Z1754,(R (R Z2615 u55 55) u59 59),Z3883⟩⟩,⟨⟨⟨Z277,Z3994,Z277,Z277⟩,(R u82 Z1108 82),Z1955,(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨Z530,Z4107,Z530,Z530⟩,(R u18 Z1299 18),(R u98 Z2152 98),Z3543⟩,⟨Z725,(R u126 Z1533 126),(R Z2354 u62 62),Z3760⟩,⟨Z949,Z1792,(R u60 (R u56 Z2665 56) 60),Z3908⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4021,(R u7 Z322 7),(R u7 Z322 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u56 (R u48 Z2019 48) 56),Z3320⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,Z1355,(R (R Z2217 u111 111) u123 123),Z3595⟩,⟨(R u48 (R u32 Z787 32) 48),(R u32 Z1611 32),(R u63 Z2399 63),Z3805⟩,⟨(R u18 Z983 18),(R u98 Z1838 98),(R (R Z2752 u119 119) u125 125),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1043,Z1887,Z2922⟩,⟨⟨(R u1 Z423 1),Z4051,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1236,Z2080,Z3417⟩,⟨Z654,(R u60 Z1414 60),Z2258,Z3661⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1719 34),Z2541,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3976,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1074,(R u34 Z1917 34),(R u60 Z2968 60)⟩,⟨⟨(R Z509 u66 66),Z4088,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1271,Z2115,Z3496⟩,⟨Z695,(R (R Z1495 u95 95) u125 125),Z2320,Z3721⟩,⟨Z917,Z1768,Z2636,Z3895⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3998,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u82 Z1115 82),(R Z1979 u55 55),(R u128 (R u126 Z3215 126) 128)⟩,⟨⟨Z571,Z4114,Z571,Z571⟩,Z1311,(R u98 Z2160 98),Z3561⟩,⟨Z747,(R u126 Z1545 126),Z2364,Z3764⟩,⟨Z953,Z1799,Z2710,Z3913⟩⟩,⟨⟨⟨Z391,Z4026,Z391,Z391⟩,(R u56 Z1186 56),(R u48 Z2026 48),Z3325⟩,⟨⟨Z628,Z4148,Z628,Z628⟩,(R Z1367 u59 59),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3613⟩,⟨(R u48 (R u32 Z793 32) 48),(R u32 Z1620 32),(R u48 Z2448 48),Z3816⟩,⟨(R u82 Z998 82),Z1850,(R Z2778 u62 62),Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
