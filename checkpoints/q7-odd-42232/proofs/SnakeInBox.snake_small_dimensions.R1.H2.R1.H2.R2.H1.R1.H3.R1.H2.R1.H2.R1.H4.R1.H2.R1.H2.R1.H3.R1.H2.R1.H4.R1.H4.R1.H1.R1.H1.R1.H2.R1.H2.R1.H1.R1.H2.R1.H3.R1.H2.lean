import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2105252 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457383) (lf 286725) (lf 286725)) (lf 8486322024707362447494) (lf 127008023044291) (lf 130307900334283)) (node (node (lf 1433735) (lf 17046683653) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 14027448519) (lf 1657386792662171728)) (node (node (lf 118208171548823) (lf 17046839422) (lf 118208171548823) (lf 118208171548823)) (lf 855784546461073558) (lf 136904298930391) (lf 17248952545)) (node (node (lf 10805829783) (lf 139651399532616) (lf 10805829783) (lf 10805829783)) (lf 140200551866543) (lf 140202699579599) (lf 3178801))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (lf 128105521160329) (lf 128107668906183) (lf 13429734148749316948012)) (node (node (lf 1543675923) (lf 13422878792) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 132506252353743) (lf 1728691)) (node (node (lf 1261021641035644936) (lf 116559507521576) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1531963) (lf 9150593986187843240088) (lf 3211529)) (node (node (lf 1008894837821505680) (lf 15034171482) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1441185969645944864) (lf 17248821409) (lf 3277117))) (node (node (node (lf 79790579942186610048679940) (lf 139269) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167022243) (lf 129207314784459) (lf 69826572574799)) (node (node (lf 46730922074131) (lf 16644104312) (lf 46730922074131) (lf 46730922074131)) (lf 6863008549520194945170) (lf 1744981) (lf 136904768684216)) (node (node (lf 102814874558611) (lf 126455917625396) (lf 102814874558611) (lf 102814874558611)) (lf 846779546229620890) (lf 1794253) (lf 3227925)) (node (node (lf 29140078370853) (lf 136355146301546) (lf 29140078370853) (lf 29140078370853)) (lf 46734143692867) (lf 196819964190790) (lf 3490121))) (node (node (node (lf 1679505) (lf 14227767301) (lf 1679505) (lf 1679505)) (lf 15906218155) (lf 1679563) (lf 140203773485287)) (node (node (lf 7822230220957683957892) (lf 14228267092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638307581975) (lf 122610110881991) (lf 141304358887615)) (node (node (lf 1286299) (lf 109963645616186) (lf 1286299) (lf 1286299)) (lf 12685058205) (lf 12913148743045081579550) (lf 3178789)) (node (lf 56628540137507) (lf 1630279) (lf 136904835915977) (lf 3539287)))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (lf 26940786663433) (lf 8486466157489704943750) (lf 131407411765419)) (node (node (lf 1695919) (lf 1187975) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 14966972619) (lf 1657386792527724592)) (node (node (lf 118209782145171) (lf 116558433779736) (lf 118209782145171) (lf 118209782145171)) (lf 101717107875993) (lf 136903762043033) (lf 3195139)) (node (node (lf 12819095707) (lf 126458065109076) (lf 12819095707) (lf 12819095707)) (lf 860289795624386718) (lf 9371954918371161194654) (lf 3473717))) (node (node (node (lf 1613957) (lf 3162491) (lf 1613957) (lf 1613957)) (lf 8560118009301034123400) (lf 128107668906181) (lf 15906726093)) (node (node (lf 10134659219) (lf 14362402902) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 8855378520966094717072) (lf 3080313)) (node (node (lf 101715631349911) (lf 126455112319016) (lf 101715631349911) (lf 101715631349911)) (lf 11584834534455803985946) (lf 1558297154224209946) (lf 3244301)) (node (node (lf 1306066984232058915) (lf 136354072559706) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 4765294659) (lf 15504007363) (lf 3408193))) (node (node (node (lf 6198790635083801870468) (lf 10200743941) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 129207314768067) (lf 69826438291535)) (node (node (lf 46731190542357) (lf 10201735192) (lf 46731190542357) (lf 46731190542357)) (lf 169328817643540) (lf 186922681532436) (lf 1040443)) (node (node (lf 120409073901723) (lf 139650057355316) (lf 120409073901723) (lf 120409073901723)) (lf 4094124077) (lf 15101239453) (lf 3408153)) (node (node (lf 88253503491431971867082756) (lf 139654620758136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5704818755) (lf 1612349146650951718) (lf 3178833))) (node (node (node (lf 1417373) (lf 14630469637) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 1679557) (lf 140203773485231)) (node (node (lf 30238650343447) (lf 14630920282) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973036613654) (lf 122609976533143) (lf 140754603065534)) (node (node (lf 1286293) (lf 15033909306) (lf 1286293) (lf 1286293)) (lf 4228341791) (lf 140202833862875) (lf 3211559)) (node (lf 88859811120685952352403462) (lf 56630151028807) (lf 136905372803241) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (lf 1333091880732508168) (lf 44535120437257) (lf 1071986469458493610)) (node (node (lf 270353) (lf 11275395112) (lf 270353) (lf 270353)) (lf 16040583343) (lf 16040845519) (lf 141303419314353)) (node (node (lf 7896026205551489900678) (lf 126454038577176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614280873) (lf 136903762026697) (lf 3350935)) (node (node (lf 14966841503) (lf 139652204838996) (lf 14966841503) (lf 14966841503)) (lf 1144019320927797406) (lf 15101321433) (lf 3408183))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (lf 96218878664867) (lf 8560262138234951729288) (lf 1080994218401956012)) (node (node (lf 10403111059) (lf 1835143) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 14295916739) (lf 3080313)) (node (node (lf 7969822186296669536392) (lf 139649252048936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399583387) (lf 14698569931) (lf 3162383)) (node (node (lf 15235080355) (lf 16107962480) (lf 15235080355) (lf 15235080355)) (lf 13624713411) (lf 1053968771877191842) (lf 3359043))) (node (node (node (lf 368657) (lf 12080021509) (lf 368657) (lf 368657)) (lf 7315267629) (lf 1679437) (lf 140203907735787)) (node (node (lf 99516071190675) (lf 12080783412) (lf 99516071190675) (lf 99516071190675)) (lf 103915996995733) (lf 52232641372183) (lf 1702429935492874298)) (node (node (lf 1286173) (lf 117659958689846) (lf 1286173) (lf 1286173)) (lf 4094074909) (lf 1745053) (lf 3522841)) (node (lf 810740302977712260) (lf 5704884293) (lf 1071984270166999238) (lf 3391829))) (node (node (node (lf 253969) (lf 15435874309) (lf 253969) (lf 253969)) (lf 3288719403) (lf 5436465223) (lf 9372026984762366017710)) (node (node (lf 47830836371475) (lf 15436226662) (lf 47830836371475) (lf 47830836371475)) (lf 105015777091751) (lf 972895731106496662) (lf 17249067257)) (node (node (lf 2214846487) (lf 136351925076026) (lf 2214846487) (lf 2214846487)) (lf 8523341879) (lf 123710025162911) (lf 3424553)) (node (lf 100617059377319) (lf 56630687948871) (lf 1117024664621465768) (lf 3391845)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 128105521160359) (lf 1477224663142137864) (lf 7584194667)) (node (node (lf 1319057) (lf 12214919222) (lf 1319057) (lf 1319057)) (lf 7583703087) (lf 62127843418185) (lf 9445818464106941382832)) (node (node (lf 13745439023113) (lf 98967321215016) (lf 13745439023113) (lf 13745439023113)) (lf 1116994424628740264) (lf 123709622395033) (lf 3514795)) (node (node (lf 10625473221738958618640) (lf 128657222615126) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4094042145) (lf 123710025179297) (lf 3522871))) (node (node (node (lf 1368199) (lf 57349) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 12175256455500821782594) (lf 62129856929871)) (node (node (lf 14161240211) (lf 15704580202) (lf 14161240211) (lf 14161240211)) (lf 12282388643) (lf 14430134419) (lf 136904835801273)) (node (node (lf 50029725442067) (lf 116560312827956) (lf 50029725442067) (lf 50029725442067)) (lf 102816351084699) (lf 999919527894007962) (lf 3293455)) (node (node (lf 29139809902627) (lf 131956831289446) (lf 29139809902627) (lf 29139809902627)) (lf 15235342531) (lf 23891312676) (lf 3211591))) (node (node (node (lf 630829) (lf 12482723845) (lf 630829) (lf 630829)) (lf 90673421238059478307651620) (lf 5436448837) (lf 132507192058063)) (node (node (lf 117110136316053) (lf 12483436602) (lf 117110136316053) (lf 117110136316053)) (lf 828761849185206420) (lf 1540282755446259734) (lf 17181802684)) (node (node (lf 4093878293) (lf 128655075131446) (lf 4093878293) (lf 4093878293)) (lf 12685107381) (lf 69825364451415) (lf 3178785)) (node (lf 56627600613411) (lf 117111747322053) (lf 1071983720075411622) (lf 3359063))) (node (node (node (lf 1302673) (lf 16107044869) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 6375989319) (lf 1974385)) (node (node (lf 84023517438318590189256710) (lf 16107315312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 855785096552530086) (lf 119311441764553) (lf 141304358969569)) (node (node (lf 4228112407) (lf 119860189937736) (lf 4228112407) (lf 4228112407)) (lf 96114251522628260181950494) (lf 140202699612375) (lf 3162411)) (node (lf 127005338427555) (lf 118211393167559) (lf 61030211084363) (lf 3539301))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 127008023109831) (lf 130307900334251)) (node (node (lf 1695879) (lf 17046741118) (lf 1695879) (lf 1695879)) (lf 12819243183) (lf 14966989007) (lf 1657386792662171696)) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974313) (lf 123709622509721) (lf 141303956250849)) (node (node (lf 12819112095) (lf 117661971955796) (lf 12819112095) (lf 12819112095)) (lf 140200551866527) (lf 140202699579551) (lf 3211569))) (node (node (node (lf 1122437) (lf 3473785) (lf 1122437) (lf 1122437)) (lf 6789194545579406164104) (lf 119310502125705) (lf 16175177963)) (node (node (lf 1812111379) (lf 14227767303) (lf 1812111379) (lf 1812111379)) (lf 97318524526761) (lf 123709085556937) (lf 15168323762)) (node (node (lf 1261025489527685128) (lf 117659019165736) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228358203) (lf 9150562459341049888920) (lf 3227913)) (node (node (lf 1335331) (lf 126458467762266) (lf 1335331) (lf 1335331)) (lf 175926021586976) (lf 141302345441489) (lf 3309887))) (node (node (node (lf 79791760533807327459983364) (lf 1187845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 837765199746654370) (lf 120410416439491) (lf 69826572574767)) (node (node (lf 46731190509587) (lf 17046683655) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 22817710148) (lf 1153058409375531192)) (node (node (lf 120409073885339) (lf 128654940913716) (lf 120409073885339) (lf 120409073885339)) (lf 855786745484361882) (lf 1794205) (lf 3211543)) (node (node (lf 3020234789) (lf 139653681234026) (lf 3020234789) (lf 3020234789)) (lf 4899512387) (lf 196819964190758) (lf 3539273))) (node (node (node (lf 1286277) (lf 14228168788) (lf 1286277) (lf 1286277)) (lf 11879686309) (lf 15906480331) (lf 131407411994831)) (node (node (lf 1237015) (lf 14362001425) (lf 1237015) (lf 1237015)) (lf 170428463505446) (lf 122610110881943) (lf 141304358756543)) (node (node (lf 10805813397) (lf 116560715481146) (lf 10805813397) (lf 10805813397)) (lf 851282596235411612) (lf 12913288357382577569822) (lf 3195173)) (node (lf 56628540203047) (lf 47833655337027) (lf 136904835915945) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 1646665) (lf 129207851638955)) (node (node (lf 927837191354318982) (lf 10200743943) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 16040714443) (lf 132507192107241)) (node (node (lf 118209782210711) (lf 117657945423896) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 123709622493385) (lf 3219847)) (node (node (lf 14966579355) (lf 128657088397396) (lf 14966579355) (lf 14966579355)) (lf 1144019321196298414) (lf 9371954918371161129118) (lf 3506485))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 128106595131529) (lf 15906726061)) (node (node (lf 10403094675) (lf 14630469639) (lf 10403094675) (lf 10403094675)) (lf 797232803100295312) (lf 8855446076609906966672) (lf 3080313)) (node (node (lf 119309428007061) (lf 128654135607336) (lf 119309428007061) (lf 119309428007061)) (lf 105016045559987) (lf 14967070931) (lf 3260685)) (node (node (lf 11208532131) (lf 139652607492186) (lf 11208532131) (lf 11208532131)) (lf 5033730115) (lf 15504007331) (lf 3440961))) (node (node (node (lf 7379382255801213173892) (lf 10201636888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3020251173) (lf 981897982156300482) (lf 69826438291503)) (node (node (lf 46732801155093) (lf 11274616849) (lf 46732801155093) (lf 46732801155093)) (lf 169328347742228) (lf 14564368533) (lf 876635)) (node (node (lf 120409073868947) (lf 102266795671606) (lf 120409073868947) (lf 120409073868947)) (lf 4094124061) (lf 1843405) (lf 3424537)) (node (lf 99517145063587) (lf 46734412161093) (lf 128108608643271) (lf 3211601))) (node (node (node (lf 1679517) (lf 14630821978) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 15906480325) (lf 140203773452495)) (node (node (lf 47830836387863) (lf 1835025) (lf 47830836387863) (lf 47830836387863)) (lf 105015777091763) (lf 999917878962176198) (lf 140754602934462)) (node (node (lf 1548445) (lf 126456320278586) (lf 1548445) (lf 1548445)) (lf 8523341883) (lf 123710025195679) (lf 3227943)) (node (lf 96218610196643) (lf 56630687899719) (lf 132506789159081) (lf 3342687)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (lf 1333091880732491784) (lf 1477224663142154308) (lf 1062978719843958954)) (node (node (lf 401425) (lf 12080021511) (lf 401425) (lf 401425)) (lf 8781505959783715651750) (lf 8781650092566125297862) (lf 9445818464107210014928)) (node (node (lf 7896026205551422750854) (lf 128653061865496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614280857) (lf 119311307448473) (lf 3416479)) (node (node (lf 1318945) (lf 119861129461846) (lf 1318945) (lf 1318945)) (lf 4228358193) (lf 15101321425) (lf 3424567))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 8560262142083443769480) (lf 1957999)) (node (node (lf 12013723795) (lf 15435874311) (lf 12013723795) (lf 12013723795)) (lf 12148170915) (lf 14295916691) (lf 141303956185305)) (node (node (lf 7969822190145161576584) (lf 100067638165556) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911276715) (lf 14698569883) (lf 3211535)) (node (node (lf 12013887651) (lf 16644833400) (lf 12013887651) (lf 12013887651)) (lf 15235326147) (lf 7315431461) (lf 3490115))) (node (node (node (lf 630801) (lf 12080685108) (lf 630801) (lf 630801)) (lf 4094009381) (lf 5436448843) (lf 132507192090831)) (node (node (lf 117108257235091) (lf 12214255633) (lf 117108257235091) (lf 117108257235091)) (lf 6936804533563976614036) (lf 188022797295686) (lf 2105581)) (node (node (lf 2214830107) (lf 119858981978166) (lf 2214830107) (lf 2214830107)) (lf 11658617006051033448476) (lf 1008926177527169180) (lf 3162395)) (node (lf 810742502000967812) (lf 97926090784102505085681668) (lf 1071984270166999206) (lf 3473749))) (node (node (node (lf 385041) (lf 15436128358) (lf 385041) (lf 385041)) (lf 3288719399) (lf 6376005711) (lf 8855513644349823500462)) (node (node (lf 47832446984211) (lf 15704342545) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091735) (lf 999917878962077846) (lf 17249067249)) (node (node (lf 4228128799) (lf 139650460008506) (lf 4228128799) (lf 4228128799)) (lf 8523341871) (lf 140202833862863) (lf 3457321)) (node (lf 127005338443943) (lf 98530627489893313900199942) (lf 1080992019110232232) (lf 3424613)))) (node (node (node (node (lf 73733) (lf 3375481) (lf 73733) (lf 73733)) (lf 128104447402121) (lf 128106595147973) (lf 7315742797)) (node (node (lf 1450129) (lf 12482723847) (lf 1450129) (lf 1450129)) (lf 3288703017) (lf 12396576851988690042896) (lf 9445818463007429755056)) (node (node (lf 18143619768329) (lf 100066832859176) (lf 18143619768329) (lf 18143619768329)) (lf 1116994424628740248) (lf 136904298930329) (lf 3547567)) (node (node (lf 123705863954585) (lf 131955757547606) (lf 123705863954585) (lf 123705863954585)) (lf 1441185969645944864) (lf 141302345490593) (lf 3359035))) (node (node (node (lf 1630343) (lf 1105925) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 12175328519692063703115) (lf 69826572574823)) (node (node (lf 7748434236364146507923) (lf 16107044871) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 14698569923) (lf 140754200363224)) (node (node (lf 10404224882845128286226) (lf 117659824472116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844221098) (lf 15101288661) (lf 3326223)) (node (node (lf 2751766563) (lf 136354877866086) (lf 2751766563) (lf 2751766563)) (lf 15235375299) (lf 195720318058532) (lf 3375433))) (node (node (node (lf 9887797121271134814212) (lf 12483338298) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686315) (lf 7315529805) (lf 132507192058031)) (node (node (lf 117110136348821) (lf 13422362641) (lf 117110136348821) (lf 117110136348821)) (lf 846776247694688404) (lf 122610110882003) (lf 2089087)) (node (node (lf 10805813403) (lf 131953610063926) (lf 10805813403) (lf 10805813403)) (lf 12685107373) (lf 52232909938719) (lf 3211553)) (node (lf 30239724216359) (lf 918844288368394372) (lf 136905372803303) (lf 3408215))) (node (node (node (lf 1433745) (lf 16107217008) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 7449731143) (lf 62129856946257)) (node (node (lf 100615582834835) (lf 16643981329) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552530070) (lf 136903762043093) (lf 141304358904033)) (node (node (lf 6375596055) (lf 15034024008) (lf 6375596055) (lf 6375596055)) (lf 105015911309487) (lf 122610245099679) (lf 3244331)) (node (lf 127005875298467) (lf 127007486189767) (lf 13355938164705535279146) (lf 3359079))))) (node (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 7896134315035445444742) (lf 131407411962059)) (node (node (lf 1433759) (lf 1187847) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 16040730831) (lf 13577312605488510795824)) (node (node (lf 100615985488019) (lf 102264782405656) (lf 100615985488019) (lf 100615985488019)) (lf 101717107974297) (lf 136903762043081) (lf 3162371)) (node (node (lf 14966595743) (lf 119860995244116) (lf 14966595743) (lf 14966595743)) (lf 140200551833775) (lf 9371954918371161194702) (lf 3375413))) (node (node (node (lf 1220741) (lf 3506553) (lf 1220741) (lf 1220741)) (lf 8560081976655523119240) (lf 128106595147913) (lf 132507057873101)) (node (node (lf 1812127763) (lf 14228185172) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 132506252353737) (lf 2039929)) (node (node (lf 1261025489527668744) (lf 119858042454056) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4228341803) (lf 9150593986187708924056) (lf 3178765)) (node (node (lf 2617548835) (lf 128657491050586) (lf 2617548835) (lf 2617548835)) (lf 175925887369248) (lf 9445746397715736690848) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 1089553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053937981860438178) (lf 129206509461699) (lf 69826438324327)) (node (node (lf 46732801122323) (lf 17046757502) (lf 46732801122323) (lf 46732801122323)) (lf 33538661720085) (lf 22817710100) (lf 1040491)) (node (node (lf 102815008776339) (lf 131953475846196) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 15101239501) (lf 3277079)) (node (node (lf 3557105701) (lf 136355548954736) (lf 3557105701) (lf 3557105701)) (lf 46734412128323) (lf 1612349146650951718) (lf 3162443))) (node (node (node (lf 1417349) (lf 14362001413) (lf 1417349) (lf 1417349)) (lf 12685025453) (lf 14027432133) (lf 131407411994799)) (node (node (lf 30238247673875) (lf 14362484822) (lf 30238247673875) (lf 30238247673875)) (lf 170428463505430) (lf 122609976631447) (lf 140203773386943)) (node (node (lf 1319069) (lf 117660227125306) (lf 1319069) (lf 1319069)) (lf 1564735) (lf 123710025195735) (lf 3227941)) (node (lf 88858040197222780681601030) (lf 56629748359235) (lf 128108608430249) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 1333091880732508196) (lf 44535120453701) (lf 1071986469458690250)) (node (node (lf 1187857) (lf 10201653272) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 14966972615) (lf 141303419363561)) (node (node (lf 6715326495144419672198) (lf 119856968712216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297241) (lf 136904298930389) (lf 3227907)) (node (node (lf 12819095703) (lf 131955623329876) (lf 12819095703) (lf 12819095703)) (lf 1144019321196298398) (lf 9371954918370892693662) (lf 3522869))) (node (node (node (lf 73735) (lf 3195259) (lf 73735) (lf 73735)) (lf 1400875) (lf 7969930299079227113608) (lf 16175177933)) (node (node (lf 12013707411) (lf 14630838362) (lf 12013707411) (lf 12013707411)) (lf 1080961229026328720) (lf 14430150867) (lf 3080313)) (node (node (lf 6789122479188201341064) (lf 131952670539816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105016045559979) (lf 14967070923) (lf 3293453)) (node (node (lf 11476967587) (lf 15436873830) (lf 11476967587) (lf 11476967587)) (lf 1450199766641705027) (lf 15772442819) (lf 3522881))) (node (node (node (lf 7379454313395251101828) (lf 11274616837) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703013) (lf 1053955576194228418) (lf 110621361574202983892762670)) (node (node (lf 46732801187861) (lf 11275477032) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136010772) (lf 972894631594852500) (lf 876603)) (node (node (lf 837756402579759250) (lf 109963377180726) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504349) (lf 1843357) (lf 3473689)) (node (lf 99517413531813) (lf 5167980613) (lf 131407277777095) (lf 3342673))) (node (node (node (lf 1679533) (lf 1835013) (lf 1679533) (lf 1679533)) (lf 8707709976289488486564) (lf 1941709) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 1835153) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957927) (lf 8191327264458147414166) (lf 1153061708313116862)) (node (node (lf 1302559) (lf 128655343566906) (lf 1302559) (lf 1302559)) (lf 4228309039) (lf 123710025162959) (lf 3375401)) (node (lf 100616656707747) (lf 56630151012419) (lf 136904835670185) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 1477220814650114056) (lf 1071985919098699946)) (node (node (lf 663569) (lf 12080701492) (lf 663569) (lf 663569)) (lf 1450033) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 1253401) (lf 136349643374616) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 136903762026649) (lf 3449251)) (node (node (lf 2214846489) (lf 15034138710) (lf 2214846489) (lf 2214846489)) (lf 4228358177) (lf 17248821471) (lf 3473719))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 8560262142083443753096) (lf 62129856929895)) (node (node (lf 14161207443) (lf 15436144742) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 14698602707) (lf 141303956185273)) (node (node (lf 7969822190145161560200) (lf 102266661453876) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911276699) (lf 14698504347) (lf 3244303)) (node (node (lf 8338730055520019054755) (lf 17047486590) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13624729795) (lf 23891640388) (lf 3195205))) (node (node (node (lf 368645) (lf 12214255621) (lf 368645) (lf 368645)) (lf 7315234853) (lf 5167996997) (lf 132507192090799)) (node (node (lf 117110136283283) (lf 12215001142) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571364) (lf 188022797295638) (lf 2105533)) (node (node (lf 2214830101) (lf 15033876534) (lf 2214830101) (lf 2214830101)) (lf 103916399665325) (lf 1826911) (lf 3244315)) (node (lf 1368103) (lf 112713432342723) (lf 1044962122311188646) (lf 3490133))) (node (node (node (lf 647185) (lf 15704342533) (lf 647185) (lf 647185)) (lf 4228259887) (lf 7449747535) (lf 9372026984762365821102)) (node (node (lf 47832447049751) (lf 15704662122) (lf 47832447049751) (lf 47832447049751)) (lf 105015642841239) (lf 999917328870719638) (lf 17249067233)) (node (node (lf 6375612447) (lf 116561655005256) (lf 6375612447) (lf 6375612447)) (lf 8523341855) (lf 140202833862815) (lf 3506473)) (node (lf 127005875314855) (lf 118210990497987) (lf 1117024664621220008) (lf 3457381)))) (node (node (node (node (lf 172037) (lf 3408249) (lf 172037) (lf 172037)) (lf 128105521160357) (lf 119311039013063) (lf 7584194637)) (node (node (lf 1712273) (lf 12483354682) (lf 1712273) (lf 1712273)) (lf 7583703085) (lf 123709085573321) (lf 1859795)) (node (node (lf 18143619751945) (lf 102265856147496) (lf 18143619751945) (lf 18143619751945)) (lf 1116994424628641944) (lf 136903761928345) (lf 3383707)) (node (node (lf 123705863938201) (lf 136353804124246) (lf 123705863938201) (lf 123705863938201)) (lf 175926021685296) (lf 15101272273) (lf 3391803))) (node (node (node (lf 1122313) (lf 1089543) (lf 1122313) (lf 1122313)) (lf 129204361715875) (lf 129206509478091) (lf 62129856897103)) (node (node (lf 1220629) (lf 16107233392) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 14698569875) (lf 140754200363192)) (node (node (lf 10404368998033204142098) (lf 119858847760436) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844221082) (lf 1843419) (lf 3358995)) (node (node (lf 29140078338083) (lf 139653412798566) (lf 29140078338083) (lf 29140078338083)) (lf 8338874188302428700867) (lf 1892455) (lf 3408201))) (node (node (node (lf 1286289) (lf 13422362629) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 7315497029) (lf 140203907735759)) (node (node (lf 6641530511650192507012) (lf 13422960712) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846777897163456660) (lf 119311441748167) (lf 1720444884026638398)) (node (node (lf 10537361557) (lf 136351656640566) (lf 10537361557) (lf 10537361557)) (lf 12685107357) (lf 69825364418639) (lf 3244321)) (node (lf 56628003282983) (lf 954875284410613892) (lf 132506789404873) (lf 3473751))) (node (node (node (lf 1695889) (lf 16643981317) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 7449862223) (lf 62129856946225)) (node (node (lf 118207768879251) (lf 16644186232) (lf 118207768879251) (lf 118207768879251)) (lf 828762948696850582) (lf 119311441764505) (lf 17249018097)) (node (node (lf 6375858207) (lf 126457259802696) (lf 6375858207) (lf 6375858207)) (lf 105015911309471) (lf 140202699612367) (lf 3309867)) (node (lf 127005875364007) (lf 127008023060679) (lf 131407546245323) (lf 3408231))))) (node (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 8486430125394151096454) (lf 131407411962027)) (node (node (lf 1695903) (lf 1105937) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 13893198023) (lf 1657386792661942320)) (node (node (lf 118208171532435) (lf 109961363914776) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297269) (lf 119311441666201) (lf 3187075)) (node (node (lf 10671579287) (lf 15034122324) (lf 10671579287) (lf 10671579287)) (lf 140200551833759) (lf 8265145767599913156766) (lf 3391797))) (node (node (node (lf 1351813) (lf 3539321) (lf 1351813) (lf 1351813)) (lf 8560118005452542083208) (lf 128107132035269) (lf 132507057873069)) (node (node (lf 1234000593027235859) (lf 14362001415) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132503030849705) (lf 8265082710607389065360) (lf 3080313)) (node (node (lf 101715094462613) (lf 15033761832) (lf 101715094462613) (lf 101715094462613)) (lf 4228341787) (lf 1794139) (lf 3195149)) (node (node (lf 2885984291) (lf 131956025983066) (lf 2885984291) (lf 2885984291)) (lf 1597507) (lf 15772475619) (lf 3375425))) (node (node (node (lf 110512261243017) (lf 1187973) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064430763) (lf 129207314800843) (lf 61030076833871)) (node (node (lf 29139004497941) (lf 10200743953) (lf 29139004497941) (lf 29139004497941)) (lf 169328817643556) (lf 186922681532436) (lf 1040475)) (node (node (lf 120407194820755) (lf 136351522422836) (lf 120407194820755) (lf 120407194820755)) (lf 4094124085) (lf 1843413) (lf 3375385)) (node (node (lf 3557138469) (lf 139654083887216) (lf 3557138469) (lf 3557138469)) (lf 5167947843) (lf 196819494158374) (lf 3195211))) (node (node (node (lf 1679493) (lf 14362386518) (lf 1679493) (lf 1679493)) (lf 12684992677) (lf 1712333) (lf 140203773485263)) (node (node (lf 47830433718291) (lf 14630469649) (lf 47830433718291) (lf 47830433718291)) (lf 170427993604118) (lf 118211661586583) (lf 140754603065566)) (node (node (lf 12684861589) (lf 119859250413626) (lf 12684861589) (lf 12684861589)) (lf 4228341815) (lf 123710025195727) (lf 3162407)) (node (lf 88859811084653856798556166) (lf 47834058006599) (lf 136905372803273) (lf 3211615)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (lf 1333088032240467976) (lf 40136939708425) (lf 1071986469458690218)) (node (node (lf 139273) (lf 11274616839) (lf 139273) (lf 139273)) (lf 16040452263) (lf 16040714439) (lf 141303419347177)) (node (node (lf 7895918115861830975622) (lf 15033630744) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101716973658265) (lf 123709622493337) (lf 3293443)) (node (node (lf 14966579351) (lf 136353669906516) (lf 14966579351) (lf 14966579351)) (lf 1144019321196232862) (lf 9371950412022486253726) (lf 3359031))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 8560226109437932765320) (lf 16175177901)) (node (node (lf 14161191059) (lf 1835015) (lf 14161191059) (lf 14161191059)) (lf 12282405043) (lf 14698586323) (lf 3080313)) (node (node (lf 7969714099905612644488) (lf 136350717116456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399648939) (lf 14967070875) (lf 3326221)) (node (node (lf 15235063971) (lf 15705309290) (lf 15235063971) (lf 15235063971)) (lf 13356277955) (lf 15772442787) (lf 3547567))) (node (node (node (lf 237585) (lf 11275378728) (lf 237585) (lf 237585)) (lf 4094042157) (lf 1053962173398221003) (lf 132507192090855)) (node (node (lf 83417800140907063963435012) (lf 12080021521) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103916265447603) (lf 1761367) (lf 745531)) (node (node (lf 981871590655615122) (lf 116560447045686) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094074925) (lf 1745101) (lf 3490073)) (node (lf 774711505958748292) (lf 5704851525) (lf 131407143297191) (lf 3375445))) (node (node (node (lf 918828892453732484) (lf 1835141) (lf 918828892453732484) (lf 918828892453732484)) (lf 1433647) (lf 1695823) (lf 9372026984762366017742)) (node (node (lf 30238650327059) (lf 15435874321) (lf 30238650327059) (lf 30238650327059)) (lf 101717107957911) (lf 999917878962176150) (lf 140203706269886)) (node (node (lf 2214846491) (lf 131953878499386) (lf 2214846491) (lf 2214846491)) (lf 4228309023) (lf 140202833862871) (lf 3408169)) (node (lf 127004935774371) (lf 56630687883331) (lf 1117024664621465800) (lf 3375461)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335497) (lf 1477224663142154248) (lf 1941613)) (node (node (lf 1187977) (lf 12214255623) (lf 1187977) (lf 1187977)) (lf 3288719401) (lf 62127843434569) (lf 9445818464107209818288)) (node (node (lf 18143619768341) (lf 139648178307096) (lf 18143619768341) (lf 18143619768341)) (lf 833265998702641304) (lf 136904298930377) (lf 3482023)) (node (node (lf 2214830105) (lf 126458199326806) (lf 2214830105) (lf 2214830105)) (lf 4228259873) (lf 15101321377) (lf 3506487))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 1663051) (lf 69826572574827)) (node (node (lf 12013756563) (lf 15704342535) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 14430134467) (lf 141303956054201)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 122610245001371) (lf 3260687)) (node (node (lf 1351717) (lf 128658296356966) (lf 1351717) (lf 1351717)) (lf 14161600707) (lf 23891640356) (lf 3342661))) (node (node (node (lf 368669) (lf 12214902838) (lf 368669) (lf 368669)) (lf 7315365933) (lf 7315497035) (lf 140203907735783)) (node (node (lf 99516339658901) (lf 12482723857) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163571348) (lf 188022327394326) (lf 1941693)) (node (node (lf 4093911069) (lf 126456051843126) (lf 4093911069) (lf 4093911069)) (lf 103916399665309) (lf 52232909938767) (lf 3277083)) (node (lf 30239321546787) (lf 117111478853827) (lf 1071984270166769830) (lf 3539285))) (node (node (node (lf 9961593105864873607174) (lf 15704563818) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 5302214727) (lf 9372026984762097385646)) (node (node (lf 84022336846697872777953286) (lf 16107044881) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015642742935) (lf 123709622509781) (lf 141304358969585)) (node (node (lf 2080595991) (lf 117661166649416) (lf 2080595991) (lf 2080595991)) (lf 69823216705591) (lf 122610245099727) (lf 3522857)) (node (lf 100617059360931) (lf 127007083520195) (lf 1925227) (lf 3506533)))) (node (node (node (node (lf 303109) (lf 3424633) (lf 303109) (lf 303109)) (lf 128105521225897) (lf 128107132035271) (lf 7584194605)) (node (node (lf 1204243) (lf 13422362631) (lf 1204243) (lf 1204243)) (lf 7583703081) (lf 132505178595529) (lf 1859763)) (node (node (lf 1261025489527685140) (lf 109962437656616) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1116994424494424216) (lf 8265118743802991411352) (lf 3178761)) (node (node (lf 725166411895472272) (lf 139652339056726) (lf 725166411895472272) (lf 725166411895472272)) (lf 175926021685280) (lf 17248821465) (lf 3440955))) (node (node (node (lf 40134926082057) (lf 1106053) (lf 40134926082057) (lf 40134926082057)) (lf 129205167055019) (lf 129206375243971) (lf 62129856897071)) (node (node (lf 29138736029715) (lf 16643981319) (lf 29138736029715) (lf 29138736029715)) (lf 12550824083) (lf 8043744303020015894674) (lf 140754200232120)) (node (node (lf 102815008792731) (lf 15033860148) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844155546) (lf 1794261) (lf 3391763)) (node (node (lf 3557072931) (lf 131957099724906) (lf 3557072931) (lf 3557072931)) (lf 1613893) (lf 61029808136231) (lf 3457353))) (node (node (node (lf 1417361) (lf 13422862408) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 13758980293) (lf 140203907735727)) (node (node (lf 7822122132367603810436) (lf 14227767313) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1499191) (lf 119311441748119) (lf 141304358887647)) (node (node (lf 12684861595) (lf 139650191573046) (lf 12684861595) (lf 12684861595)) (lf 12685058221) (lf 69825364418591) (lf 3359011)) (node (lf 56628540153895) (lf 954875284611965060) (lf 132506789404841) (lf 3490135))) (node (node (node (lf 1302663) (lf 16644087928) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 14027448523) (lf 62129722499121)) (node (node (lf 100615985504407) (lf 17046683665) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552431766) (lf 123709622509769) (lf 17249018081)) (node (node (lf 10805829787) (lf 128656283091016) (lf 10805829787) (lf 10805829787)) (lf 140200551866551) (lf 140202699612319) (lf 3391789)) (node (lf 8486285992611741450374) (lf 118211393151171) (lf 131407546245291) (lf 3424615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c24e5c1f50ba9 0x7bc2ea49cd8206 0x12dc25c8016939f 0xecc1d8860c93a3) (w 0x2756367896893a7 0xb6a4ebc73300ed 0x6fc49f835901a2 0x1c2400181a9036e)) (q (w 0x9f403b87330e16 0x22bc43682e30b86 0x1cca0d4c09f11d6 0xc03b8709105e) (w 0x276e0f081e313b3 0x243c36789690352 0x134c07680f507de 0x1e3c3ec87fb09aa))) (q (q (w 0x1a9c40d871d0ebe 0x27c47588af10da 0x16042be89951342 0x1844116869f0aaa) (w 0x16bc00b85a7135a 0x18342d688b110de 0xff427541a988de 0x277635489b28ebf)) (q (w 0x1ba4e5c69f1395 0x17024efc62b0c52 0x20ac3e449e18ff6 0x1a9a3e2c49b0f8a) (w 0x279638e89e39036 0x27a626989e78fb2 0x1e3a4f5c6f10dcd 0x27be40d89ed906a)))) (q (q (q (w 0x1c924f8c6ad05c6 0x16c38289f39056 0x5a4fbc00313eb 0x184a4fcc5ad0b5e) (w 0xa4fdc5ad0892 0x18d42e149fd8e0a 0x16c385872693ff 0x22a501c7331403)) (q (w 0x26d4502c6690cce 0x52c0a289a10d8e 0x18442d685af002e 0x23b4458886f0c26) (w 0xd6c220806e940f 0x23b443786c71342 0x282e37886ea9413 0xd6c506c46100dd))) (q (q (w 0x281c476886f02be 0x26840a189de941f 0x122c4da8a070d8e 0x21bc148808b0cce) (w 0x28460c488ed1162 0x22c36383811369 0x22c422484451342 0x5840a74a1391da)) (q (w 0x9a414681b4942b 0x50c223806f0116 0x118c5098017142a 0x624508860f0c2a) (w 0x22c44fc88ed0676 0x277c4fd4a1790de 0x2866476886f0286 0x1b1c0c58a0b1369))))) (q (q (q (q (w 0x5c50c89a1142a 0x22c450b82bd066a 0x144c2664a1790de 0x2fc05e890f1437) (w 0x1c2c3848003014e 0xfac03b897b0e66 0x155c26881e103c6 0x1fec29485c30b82)) (q (w 0x206c38e873d0fc6 0x154c27a86a9132a 0x11841d383b1076a 0x255400b893f135a) (w 0xac421b86330cc2 0x183c35082b7057a 0x61c4ef833b140e 0x5b409f83830316))) (q (q (w 0x23b447588af10da 0x21bc45889f9026e 0x1b1c4da8a171366 0x183a39eca151342) (w 0xaf419d8a1113be 0x1cf40a18a19002e 0x23b4458886f13f2 0xefc50d897a8e7b)) (q (w 0x1c2400183ad0786 0x1dc48787330e16 0x78c07a80ed09a2 0xb8c172852903c2) (w 0x1c743c787b10fc6 0x1bc44d986a71036 0x1b644d689950aa6 0x122421b85a709ea)))) (q (q (q (w 0x183c237843d090e 0x277c4aa808b140e 0x28444da837f0702 0x268419d86c706ca) (w 0x2e40a080ab028a 0x27c0a580b1057e 0x23ac457886d0e7a 0x4dc47688b110de)) (q (w 0x21bc4ef8a0e8283 0x5060a0815f11da 0x1854135846300dd 0x150c4ef473d8c1e) (w 0xd7450447b18c26 0xaf415f8016940f 0x1ec42248a070682 0x22c443786c71342))) (q (q (w 0x1ba3d8c14111da 0x10fc504c35d06b6 0x277a21fc8ed10de 0x10fc3098a0f86ba) (w 0xd0c15e82bf002e 0x22c44378383067e 0x1ec44da814111da 0x183c4378a0e887f)) (q (w 0x1ec44da843f140a 0x5a508c8b111da 0xcfc15e82bf1426 0x281430a8a110682) (w 0x21bc3d889b5087e 0x10fe0a088ed1162 0xe04045843d1411 0x21bc50389b50706)))))) (q (q (q (q (q (w 0xd041a188ed1162 0x10f60a0843f0d3e 0xe0c5028a0f0c21 0xd0c47688b110de) (w 0x50421f869f0682 0x1504037443d887a 0x26841ae835b0f63 0xd0421e89b50d8e)) (q (w 0x21bc0a0843f0d3e 0x12ec00b414191da 0xd743d8443d897a 0x23b443786c71342) (w 0x27d221fc1410476 0x3144fac003038e 0x21b42588987019a 0x275a503c8eb115e))) (q (q (w 0x2554504c70b03c6 0x284600183010e12 0x281c00b809f016a 0x7541f883ef034a) (w 0x170c2e082c70592 0x1c7438987fb0f0e 0x26cc353881b103a 0x23ac457886d0de2)) (q (w 0x21bc45889d1132a 0x7540d28a10940f 0x170c16383f107de 0x1f643fd878709a6) (w 0x206c40e871d0e26 0x23ac457886d0d56 0x1e141644a11932a 0x16c3fd80cd0e3a)))) (q (q (q (w 0x23ac43681c70b82 0x286638e89e0942f 0xfc450b82c70f0a 0x1c2c392873300ee) (w 0x22bc38287090e0e 0xc544934a1791d6 0x243c28e81c50d7e 0x286e16382c90196)) (q (w 0x130c50ec71d0f9d 0x287e1f583cf13c2 0xc510c0c50989 0x25540f081e3142e) (w 0x170c1f781d50602 0x1c643fd89e10faa 0x286c3c2878b0e3a 0x22bc4368a1f12f6))) (q (q (w 0x1f4426249e1927e 0x20740628a178e26 0x27844d986ab1422 0x153c2aa818f130e) (w 0x5b44d68a070dd6 0x26543198a050cc2 0x21bc34e89d10c1a 0x114449f88ed1162)) (q (w 0x160426a899493c3 0x1554071818f0116 0x181c4fc86ef0176 0x23b4458886f0d46) (w 0x1f643c382c9017a 0x206c40e871d0e26 0x281e4d983450d52 0x1ba2508c5a70d45))))) (q (q (q (q (w 0x281c37886a30c0e 0x1c4c3c382c8940f 0x288e40e80c51437 0x1bc49f89e1140d) (w 0x21bc1ae8359141e 0x8fc120823b11da 0xcb4198832f068a 0xcc621f89b50282)) (q (w 0x10fe2bf857d0115 0x15044f0c54300dd 0x283e476886f140f 0x1b4c37483330d45) (w 0x1b8c19e43338c1a 0x180e34f86030db2 0x28962ff86df0db1 0xcca513c4d31329))) (q (q (w 0x1b1c4da8603144a 0x50411d8a0f1342 0x130c4c343338662 0xefc234806f0aa2) (w 0x1f442e083e1077a 0x207438e87130ff6 0x1bc44d986a91036 0xcf415f86d9002e)) (q (w 0x28143308383135a 0x21bc31986070bfe 0x1b1c4da82410476 0xcc419985391342) (w 0x180e45888ed0282 0x1bc2a784c5130d 0x38c05d80bd02d2 0x1c4c3c787d105ca)))) (q (q (q (w 0x1aa440d881d0e3a 0x26cc1b2837f12aa 0x1a7c4fc86f10dde 0x8ec437860d0db2) (w 0x14e44d086c7136a 0x23b40a083310666 0x1b9a507c6031162 0x1b1c4da8a0f0da6)) (q (w 0x180c19985391342 0x10bc1f5897a8667 0x86410b87fb0b8e 0xbec38e81d503fe) (w 0x27744aa881b0602 0x12342c081a9132a 0x514378808b1366 0x1b6437789ad0162))) (q (q (w 0x22c430685a713f2 0xce4198823f0482 0xcdc4ef846908ce 0x23b4437816100de) (w 0x1a8a0a2c1410476 0xccc19c81450c0e 0x50c3d841458282 0x5144da86c71342)) (q (w 0x8ec476886f0666 0x187c02d41438282 0x126c00186810186 0x1c2c39287c90e12) (w 0x1dc39887330e0e 0xc044aa81e103c6 0x17040ea83eb07e2 0x1f4440984c50b86))))))) (q (q (q (q (q (q (w 0x1c4c38a89870ff6 0xe9c25884510e3a 0x1bc40d881d103e 0x4fc0c386a7002e) (w 0x1bc419e89b30172 0x5b41c189b1135a 0x281432886610db2 0x22bc43686330bfe)) (q (w 0xcc411d88ed11d6 0x26d44e889950d42 0x50c21e89a10d8e 0x21bc45881410482) (w 0x2e409f8a14828b 0x51430688ed13be 0x9040a1843d0d3a 0x4fe43788b10282))) (q (q (w 0x6941e8829d13ed 0x16d42db868901e6 0x1fc440982e505c6 0x1c7438987150f1e) (w 0x1a9c40d881d103e 0x1bc424989b3092a 0x23ac457886d0dc6 0x28244d641a986ca)) (q (w 0x69400185d90e12 0x16dc07980f503aa 0x1e3c3f882e505c6 0x206c40e871d0e26) (w 0x22bc43689b30d5a 0x1f62199c99511d6 0x13542628451943a 0x3b4301c0cb0bff)))) (q (q (q (w 0xb6c28e893f121e 0x16dc1e781b712f6 0x14744bd46078b6a 0x134c07683eb121e) (w 0x1c743c787d905ca 0x1aec4d686070fde 0x77c17146078ba2 0x17b44d689270f63)) (q (w 0xf3c26149f98bc2 0x282607682e4940b 0x1f4c50289f912f5 0x1fd438e87170f1e) (w 0x71449349f98fde 0x25ec16d85ed127e 0x16d42db83cf036e 0x1554199860713f2))) (q (q (w 0x261c0d486e702d2 0x1a741d384b1076e 0xd940a889950d42 0xb6c49f41a988de) (w 0x16dc49381cf038a 0x21bc30389f90bda 0x181e38b87f4876f 0x1ab41e488230b6a)) (q (w 0x12341db89b30666 0x11bc4ca86e70aaa 0x26d430b86d3130e 0x28121dbc3650d8e) (w 0x16d43fa87170fa6 0xedc4bd89f9879e 0x5c05784b3130e 0xdfc04589550352))))) (q (q (q (q (w 0x26c409f833d0706 0x183430b89df0c46 0x268436389b5028a 0x1a7435089d1087a) (w 0x22c443783310286 0x8fc120823b11da 0x122404540af8282 0x1a9c37889b2827f)) (q (w 0x50e3e88713103a 0x1ba43738383027d 0x268436389b50286 0x21bc230806f0a86) (w 0x8fc11d88ed1162 0x4fe0a080af0c12 0xd3c0e3829d04b1 0x1c1c392805b0c3e))) (q (q (w 0x1dfc294813b0ea6 0x207438e87130fc6 0x5b406283d11036 0x22c26284c30d4e) (w 0x12244d989b1127e 0x1bc437982b10aaa 0x21b4374833d0dde 0x8b419088b111d6)) (q (w 0x4fc3048437047e 0x5842a189a102a2 0x23b4437846100de 0x5160a080af0476) (w 0x1c144d681e10005 0x1c940ea87070bb2 0x187c3c7805b05c6 0xf4440d83330e3a)))) (q (q (q (w 0x26c426186a70792 0x27c37886f31366 0x121c24480170dce 0x22c509895508de) (w 0x5141b2838306fe 0x118409f806f02a2 0x21bc47588af10da 0x90411d88ed1162)) (q (w 0x2bc304860b047e 0x283209fc4cf0282 0x8ec437813f06ba 0x4fe4768141015e) (w 0x1b1c4d0844113c1 0x50411d88ed10de 0x15440374145815e 0x8ec476886f08c2))) (q (q (w 0x1bba0d4c0af0282 0x1a8a12cc3830b06 0x122427a80170166 0x9640458487088a) (w 0x23b4458886f13a2 0x1824305823f0482 0x96409f899484b3 0x5144da8141015e)) (q (w 0x1312057c1a9130e 0x38c05d813f817a 0x206c38e878f05ca 0x1bc40a189b30d52) (w 0x122c22186e7002e 0xe0c1bf808b12aa 0xcf4119823706ca 0x14c429685350682)))))) (q (q (q (q (q (w 0x261c36289b51162 0x150c037835b0a7e 0x26842a088ed10de 0x50605789af0d96) (w 0x8dc19b843d0a71 0x1c544098680828b 0x207c24a86190c6a 0x16a43548493135a)) (q (w 0x26cc4d886a30772 0x6a637086f10de6 0x1c1c07a873100ed 0x126c27a87c9132a) (w 0x22bc172868101c6 0x78c1e783d111d6 0x1fc440985c30b6a 0x1c4c38a878f0ff6))) (q (q (w 0x206c40e881f0e3a 0xcc640b880084b3 0xb8c2e183338f2a 0x243c065893e876f) (w 0x1af428e8311098a 0xf3c4bd85ed0d76 0x10f63e787ef0b6a 0x110607a80f313b5)) (q (w 0xb9407184f5132a 0x249c21e871d0f1e 0x22bc43683b703be 0x185c12c89dd11d6) (w 0x20c440e42598db2 0x26b412c89b0887b 0x18cc335848f0cba 0x26d41d381a90dce)))) (q (q (q (w 0x268429f89870d8a 0x6a623783650d96 0x38c1f784f51329 0x1e3c3fd82e50b82) (w 0xf242da87ef0e3a 0x123c32e89b104b2 0x1b144da86e70c66 0x1b2c4d0853f130e)) (q (w 0x204c341425988de 0x207c1368715052a 0x1a8c3548635035e 0x1bc437989b31362) (w 0x1b144da82590da6 0x23b4437854300de 0x96636589a10a82 0x111632e86f30dcd))) (q (q (w 0x11144d8861904b1 0x1a8a12cc6c5136a 0x9644d6877f8b56 0x22c443781a9002e) (w 0xd04299814b06ca 0x22c4aa843f028a 0x22c41c1837f0702 0x1bc1ad86c5136a)) (q (w 0x1504476886f0a86 0x2bc4d786cb1342 0xf3c3e241418282 0x16d434084530872) (w 0x201c3f888130bf6 0x207c38e87130e2a 0x1a9c30c881b103a 0x26cc4d886ef0c66))))) (q (q (q (q (w 0x11bc36c86f10de6 0x14bc00b808b074e 0x8cc11b81490296 0xcec19e822d04c2) (w 0x26d445888eb0282 0xd6c29f89870d8a 0x23b4437854300de 0x26bc36589a10a82)) (q (w 0xefc2614141815e 0x1bac2478143077a 0x110c29c83350dde 0x261c36289b50afa) (w 0x26bc36589a10a7e 0x5c350869f015e 0xafc458886f057a 0xefc2dc41438282))) (q (q (w 0x6dc2e083e1077a 0xa14336826d135a 0xce429a81490116 0x23b42a1806f06b6) (w 0xaf400b869f0a82 0x50c15f88b110de 0x206c38e87fb0da6 0x1aa440e87130fe2)) (q (w 0x26d435086f11366 0x1b2c4d081410d8a 0x51631980af135e 0x10dc0d4c6190bf5) (w 0x51419f8539045a 0xd6c31986e10dbe 0x1504476854300de 0x201c37989b110de)))) (q (q (q (w 0x26cc354881b0e3a 0x1b144da86a10de2 0x26bc36589a10282 0xe040454141815e) (w 0x8cc19f41458706 0x10fe21f852f04b3 0x10fc37581410ddd 0x1bc1ad8143028a)) (q (w 0x22c443785410a86 0x1b2c4d0814191da 0x2bc4d786c5136a 0x50e41a876c815f) (w 0x170c21fc20d0ff6 0x114e14f81df038a 0x22a299c6f70dcd 0x178c2ea45358522))) (q (q (w 0x123c04547c583de 0x123c29a47e38cda 0x12b427d84ee8a6b 0x1be428d86be900f) (w 0x27761e785b893b7 0x1fea4f0c46900dd 0x283e3c28a0d906a 0x284e20a84710831)) (q (w 0x2876157830705f9 0x284e010801b1425 0x1ab421ec43d0f0d 0x28a632b8698944b) (w 0x28ae25684f909e1 0x28b62ab83f109a5 0x1702517c3fd0ba9 0x28c61f884d308fa)))))))) (q (q (q (q (q (q (q (w 0x28ce38b88230d61 0x16e251ac7190f81 0x28cc3b94a378fe2 0x28e61fe8a2a9467) (w 0x28ee00f801d0595 0x21423cdc71d0f35 0x20643b54a3b9476 0x1dc0f487350ed7)) (q (w 0x642080011072 0x28da0f4c8171045 0x1ab440e88398e26 0x28de010801f1083) (w 0x13d21f4c3e90b81 0x20844094a3d8af2 0x206a520c81f147f 0x20ca521c5c1141a))) (q (q (w 0x291640d8833906a 0x1b02523c6070f11 0x20c43e84a498622 0x1e2a526c7bd1497) (w 0xb2c527c7d50fda 0x1fd440b87d294a3 0x13c252ac4c714a7 0x1c643ea4a5787c2)) (q (w 0xabc18182fc94b3 0x20c43c382ca94b7 0x160c32f808a94bb 0x298640e86aa94bf) (w 0x29963e88a638e26 0xb1a3c6c71b0f19 0x18cc2e94a25944a 0x29a62bd84f494cf)))) (q (q (q (w 0x1e120f4c1e90ee5 0x12b42784a6b93da 0x1db41074a6d89f6 0x1dba537c78f0e3a) (w 0x7426348399072 0x107c2034a718042 0x13cc25b84810d76 0x1be42b785a509de)) (q (w 0x13ec35f441f8a02 0x29d632b86e894e7 0x29de2bb84470a71 0xbea53cc7170ee5) (w 0x218253dc2af060e 0xcc42e14a7d898e 0x7d44384a7f9046 0x83c20a884d07d6))) (q (q (w 0x1f44389876f0f7a 0x145c430885d098e 0x287418386bf0a1a 0x8400f801d0036) (w 0xd6419e4a818dfe 0xa7c2ed88789507 0x6c0ef821310e2 0x207c3544a85803e)) (q (w 0x1eaa543c7ab0e2a 0x1d4a544c81f1042 0x1c5440f47539056 0x1e3c41a87a69517) (w 0x2a361fe84f28f4f 0x1d3a547c5e70d75 0x18bc0374a918fda 0x2a5641887f09527))))) (q (q (q (q (w 0x15942774a978f7a 0x2a6e41887869533 0xc1c35f4a9d8f52 0x2a862ed86ba953f) (w 0x1baa551c28d0115 0x1b9a52fc6e914be 0x2a9e2c08aa58cd6 0x21e414f88390425)) (q (w 0x1aec18585e7109a 0x8400f801b0d7e 0x21e60fa85d29073 0x1702554c63b0b85) (w 0x18b45494aab8c76 0x8400f85b89527 0x1dc64108770955b 0x171a3bbc71b0eed))) (q (q (w 0x278e4f1871d0ff6 0x107a557c3af080d 0x1b9c29a85cd0306 0x15bc27986bb0dd6) (w 0x21b2558c8431076 0x12d454c4ab38dfe 0x220436388691533 0x2acc43685011562)) (q (w 0x2432c0e310ca 0x83c109829707d6 0x21744268a13082a 0x7c35f88390616) (w 0x1efc3b988550042 0x74092874d0e2e 0x1fd455640018036 0xb343c4874d8e2e)))) (q (q (q (w 0xe6600f801d0732 0x1c4c3e8854714f9 0x21341cc82130ede 0x7400d86bf0616) (w 0x2a7c4288021003e 0x642a800110da 0x28740ea8a8110d9 0x2184286886c8733)) (q (w 0x1e2c38c87d514e2 0x7c00e82cb0002 0x21541cc88511566 0x38c43280ed01d6) (w 0x1dc388873a8003 0x1702388c7eb0733 0x7542e4473b87d6 0x451b887c8ee7))) (q (q (w 0x20e650687ee8003 0x83a42ec29f0425 0x20d43ec4865950a 0x29c43a687d290db) (w 0x284e41a87ee8e9b 0x219600f801b10c9 0x1b02540c6510a65 0x1f642694a858a12)) (q (w 0x1d344304ab18e3a 0x75417e474d8a2a 0x2ade2d385d0956b 0x16e253ec51514f9) (w 0x2ae63e987170fea 0x1af2559cab310f9 0x1f5453e4abb8626 0xb2c3c587190d76)))))) (q (q (q (q (q (w 0x7c00e8abb10a2 0xc4c35f4a7d8042 0x2154432884c957b 0x1afc3b7830d062a) (w 0x214416587870e26 0x7453e874d157a 0x44248ab3003e 0x754171400190fa)) (q (w 0x21260fd82fc8e9b 0x13ca426c2b11421 0x1efa428c56d07f2 0x7b417e4855902e) (w 0x651b800083db 0x2642432c3fb0ba1 0x22a251bc99f09f6 0x29f601b803b09ea))) (q (q (w 0x239447685010b49 0x1a62559c099013a 0x11a41ee4abf8cb6 0x141428b89949583) (w 0x25ec28089769587 0x15340374ac39586 0x112a563c46d158b 0x7d41144ac988c2)) (q (w 0x2b36059810c9597 0x2b3e36c85511525 0x2b461d8845f07b9 0x29da569ca470b6d) (w 0x294c2614a77896a 0xb2256ac5b514a7 0x1a6c47c4ad78196 0x2b6e1f584d295b3)))) (q (q (q (w 0x16d24fec70713f9 0xf3c2da4add94aa 0x2b8606584c495bf 0x2772571c6c51201) (w 0x1c9402d4ae5838a 0x2ba636688d895cf 0x2b7a575c1f50601 0x1bcc5144aed8c32)) (q (w 0x23e2514c09d0136 0x18cc31a86e90de6 0x2bc61a382c695df 0x2bce10180150811) (w 0x1ab447e830b0a0a 0x17143fd871d1036 0x8ac31981d507c2 0x17ac34c8225085e))) (q (q (w 0x25c03e807b1112 0x2bd62de809d0136 0x3b438b879505cd 0xc2c2e288d51002) (w 0x8ac1f5863303aa 0x23944648699044a 0x25c27d85150bd2 0x23b22e2c09d0136)) (q (w 0x2be64728af789ee 0x2bf62e08afb87d6 0x2bfe374837f15d1 0xb9427e844111c9) (w 0x210c04682c30636 0xb6a580c8d5110a 0x23441ac82b10996 0x1e41b283891602))))) (q (q (q (q (w 0x2bbc4804b0180f6 0x6dc57f8b010c8a 0x191448086470c66 0x2bbe1a3839e8c8f) (w 0x191c57dcafb0b8d 0x1fec3c783c315fa 0x23f4356881b0e3a 0x23741e788e10b8a)) (q (w 0x23d40db83bf15ea 0x88c0ea8afa8c8f 0x206c38e87fb0c8e 0x23f404d80970d5a) (w 0x23741e788e10b8a 0x17160db83bf15ea 0x16d2323c9e50ff5 0x131a2e2c7f10b8a))) (q (q (w 0x130c47049e58196 0x2bee36588e895eb 0x16cc3e88af50a7e 0x24022e2c8f50b8a) (w 0x23d42e286c50de6 0xdbc07a82e48b8b 0x1dc0f283f315eb 0x23439987690f72)) (q (w 0x1312399c273110a 0xc02d83d30186 0x1c2c38487270f6a 0x116420684710e66) (w 0x170434086830752 0x1e3c3fd88130b86 0x206c40f871d0e2a 0x2214421808d0d4e)))) (q (q (q (w 0x2bca1d4c2050fa2 0x894115842f0616 0x1ec44485050bda 0x27404d809700fa) (w 0x238428688ec8e17 0x1c2c46e8727879e 0x482385c3bf0b7a 0x9341d447338182)) (q (w 0x204c2e18683034a 0x207c38e87150ff6 0x1c2c47e86a71036 0x18d43f881b70b6a) (w 0x23d42e288f90c32 0x239407682e68753 0x238428784f71192 0x1c2e5148ae28b8b))) (q (q (w 0x3b426b47b591ea 0x232447283e11453 0x237428c84ff085e 0x1ed22e2c5c5079e) (w 0x2b8e1d488f10bbe 0x25c11281d50b89 0xefc0db809d0136 0x16c4f987668b8b)) (q (w 0x93413b815503ce 0x1a2434081210246 0x69426b840d081e 0x3b44428843011a) (w 0x232447280ed05ce 0xf34470850f09ee 0x17142f288dd15be 0x16cc47882050fe2))))))) (q (q (q (q (q (q (w 0x206c38e87d90f1e 0x1d3c40f87151026 0x103635388250e32 0x1c222e2ca0300ed) (w 0x10344764709905e 0x31c1a882c8881b 0x1c14383872500b6 0x210c04680e70006)) (q (w 0x31c08f4767910a 0x103c09040c7832e 0x1c1400180bf09ae 0x31c02d87250e0e) (w 0x1d3c57b88e50ece 0x238438e87190fb2 0x206c41281bf038e 0x232456f83cd0786))) (q (q (w 0xc2446e86b111a2 0x89411185e50606 0x23e420688d503ea 0x25c04685b315c6) (w 0x6dc44288430136 0xea447887f10f0e 0x16d430c88f8818f 0x18642da440d8bbe)) (q (w 0x1d9c38588f88ecf 0x31c47a87f1081a 0x16d2063c3a911e2 0x10bc28f440d8fe2) (w 0x135c29e853f07c2 0x1b2c38c88e90fbe 0x133c07682e70f2e 0x1c2e464809d012e)))) (q (q (q (w 0x13ec46e83cf11c1 0x1c2c47247878a0a 0x186420683bf0f0e 0xc5446a87b511f2) (w 0x89411581d503ea 0x23c406388fd0bc6 0x23d404d80970752 0x28fc3a540c7836e)) (q (w 0x10361588ae88753 0xb54385c35915d1 0x103426582d88f0f 0x1e1e20687868997) (w 0x23406080c913ed 0xb6a3dac8851086 0x145c47649f38e16 0x1c9e3938a0391ba))) (q (q (w 0x26c30b861915b1 0x1adc35c85b5013a 0x2f416c4a3f91ea 0x23d256cc40d098e) (w 0x20d43a344cb8996 0x132c47047478f1e 0x1c9c51f88f515b2 0x23443f887d1036e)) (q (w 0x132e06388cd038a 0x16d2393c3cf098d 0x2b6630d8a3f87a2 0x2b8e35689ef05c9) (w 0xb6a574c1df0b8d 0x281446e4af3881a 0x1f4447684ff15ef 0x2be64728af911c2))))) (q (q (q (q (w 0x2342095c12b13e5 0x1ed2385c1c50e16 0x2b6426184c50792 0x10340db812b1192) (w 0x71446887f111c2 0x31c46681c30376 0xb62095c8f50fa2 0x2384206812b027e)) (q (w 0x23443e881b711ea 0x4ae06388cd038a 0x3b4206c36705c9 0x237428588ec8f6b) (w 0x2bf609089f3807e 0x31c46689f30255 0xf0c1f1841493e7 0x2c061e685b495ff))) (q (q (w 0x1c1c392805b0c36 0x237457f80030e0a 0x4940cb88ed0a16 0x2f457e80e713e6) (w 0x23d44428843011a 0x4ac0dd81c30fe2 0x1d3c41187170f7e 0x233435688250e32)) (q (w 0x132c47e8af9018e 0x23440db88f515e6 0x23606388cd038a 0x23446480d915e5) (w 0x71446881b711ea 0x23606388cd0256 0x232095c2070739 0x23d406388cd0e16)))) (q (q (q (w 0xb52063ca63011b 0x23c2265c307055e 0x17a42f188f913fe 0x25c111822b03aa) (w 0x15e457d450b8136 0xdc447289010dd6 0xb9c17180ed06ca 0x89446a88c903aa)) (q (w 0x714466830b062a 0x1adc0db809b012e 0xd6416d461b8d72 0x23b2383c0bd0e0b) (w 0x31c47e870b8a02 0x48401f8a028e4b 0x1c9447280ed0e0e 0x23343a481b70562))) (q (q (w 0x232418388d50622 0x1e4430d88d10626 0x23f447a808d0e26 0x1c2c4724707818e) (w 0x23641b382e501da 0xc4c46a88c90e0e 0x23d430d88d1060e 0x23f404687130f22)) (q (w 0x1e1c468461b818e 0x186c28588cd038a 0x1c4c3fe80c711fa 0x23647a81b7011a) (w 0x31e38a87f30b6d 0x1b62285c71b0f59 0x113429c461b8de6 0x1c4c3f885b68e0f)))))) (q (q (q (q (q (w 0x1c56355881d0e17 0x23c238dc1fb0bb1 0xc4435e47258e76 0x1e1e43687848e9f) (w 0xb223d6c29f0d05 0x3b406584d50f0e 0x1c743ec84d48f0f 0x1fce4f384d48f7f)) (q (w 0x3b426a484391fa 0x279e52782c8910b 0x280e06589f3898a 0x2342527c6cf11b1) (w 0x298e05e80cb05ae 0x206a579ca650989 0x2f42ff4af990da 0x23722ffc0e311ca))) (q (q (w 0x1fcc4724afb879e 0xc4c09a4afd81c6 0x2bf447e8a9f0222 0x25c03c88890bfe) (w 0x198412241118132 0x240446c86e90686 0xd941b8836711e2 0x17c17382e503be)) (q (w 0x1f7c26a405f80f6 0x233402f87970e32 0x2c40598135062a 0x235408980110152) (w 0x26404b80791112 0x4d202fc0e311ca 0x17c07d830d01c2 0x26404b805d108e)))) (q (q (q (w 0x17c30188c880bf 0x44446880e311ca 0x210c47085550b2a 0x23b407188e50aaa) (w 0x1e2c0e282ca80bf 0x1ee26287d50e32 0x171c1df83e10859 0x178447881df0986)) (q (w 0x842088c09d012e 0x44457b45ff853e 0x1c5c3e788010d76 0x13543ec87dd0e3a) (w 0x235446488cd01da 0x44654f83130622 0xefc301c1c50b71 0x25c1f588dd085a))) (q (q (w 0x217238cc3e1013a 0x23e43eac03f038a 0x23c42f085db11ba 0x233435d84d30e32) (w 0x1fd444288d50616 0x1c4c38b87d90ede 0x1f3c3e887d30e3a 0x44446880cb098a)) (q (w 0x233403d88e08e33 0x23240978315017a 0x165408888d10e32 0x155404c809711da) (w 0x1afc02f88e511c2 0x1654378858c80bf 0x17e03e807900be 0x2bea03dc0bd15e5))))) (q (q (q (q (w 0x130c1f083bf085a 0x1c4c3ec87d109a6 0x1aac40d881d0e3a 0x25c2c8805f11fa) (w 0x23844728555013a 0x134c22884c280bf 0x16c2088c3eb079e 0x23b2228c0110026)) (q (w 0x7842e1405f80be 0x1c760658af28e33 0x7141638a4713b9 0x1ffe41087fe9087) (w 0x23a23c9c8210f25 0x240402f85650d8e 0x23c60ef85c291b3 0x281257bc0cb0595))) (q (q (w 0x2af2389c7130fa2 0x23644764afd8a12 0x15bc2bc855291b3 0x18402e805f11b2) (w 0x16dc509878e80bf 0x23660ef81c505c6 0x200438b879505c5 0x284e0e285b68e2f)) (q (w 0xb6257fc4510d45 0x18cc3744b03863a 0xb8c2e18b0586ca 0x1ba2583c78f0ff6) (w 0x185c36c4b0986ca 0x50c5834b0b868a 0x38c52b4143841a 0x2c3631a85c094af)))) (q (q (q (w 0xb1a587c56f11d9 0x151c2c54b11838a 0x17c03e80790a7e 0x2c5618681329627) (w 0x4d2587cb0f1625 0xac419e4b1381b2 0x14fc2a38586962f 0x2c3c02f807d00f2)) (q (w 0x27ec19c853880bf 0x16da03cc6a10892 0x52c383407d8c32 0x12b43af43398026) (w 0x2c3e31986968e0f 0x170258cc6c71201 0x134c3ee88171002 0x233258ec3eb1637))) (q (q (w 0x1a2c10e88f9053e 0xd1436c82db14c6 0x1bac1b2839f0746 0x235446882af0dce) (w 0x221408b80cb085e 0x27404b88c90a46 0x20843d586a5099e 0x135426983e1103e)) (q (w 0x238440d88350fb2 0x146457d4523817a 0x130c1df85230fb3 0x1f442a388e1098a) (w 0x17c355881d1062 0x23a458c88ed0b3e 0x207e52186a68a47 0x1da466c54711d9))))))))) (q (q (q (q (q (q (q (q (w 0x110417147358e6a 0x1f644644a4385ca 0x1bac1b282e501da 0x20d43e8878f0986) (w 0x1aac40e881b1062 0x1e3e47485591202 0x20723e8c3450db1 0x293a389c6a70e26)) (q (w 0x1e3c46a86eb06fe 0x156448088cd11c2 0x23b42cf805f0a46 0x23403e452391d2) (w 0x195c33088f911ea 0x2c6437386330e4a 0x20d440b87fb0fea 0xf3c26187cf0fa6))) (q (q (w 0x143428b88e111ba 0x23a402f852311fa 0x130a046c8ed0b3e 0x1c4c46e452394ca) (w 0x13dc27f88fd11c2 0x167c04688e51566 0x13aa046c05f11da 0x1bd42d24725895a)) (q (w 0x1f6637f85a48f1f 0xe223fdc8171029 0xb04351481586b2 0x4c00a83b911bb) (w 0xcc43ee48e1880e 0x1bcc32b86e691cb 0x154c3c78b1891eb 0x184474808d119a)))) (q (q (q (w 0x17c04e809900ba 0x17429e88ec80bb 0x17e058833c80bb 0x1b9a030c3cf0825) (w 0x182c1a1408d8cc2 0x1e663d787988f1f 0x14e2383c4f90e0d 0x1e9c172460b8c16)) (q (w 0x20843a548cd873e 0x208615b86a28e97 0x1a2247cc5310d45 0x187c2db48fd853e) (w 0x293e47284d29203 0x130a531c37f0601 0x20343a24a659572 0x1cde03b80f70e6e))) (q (q (w 0x704559c34f058d 0x170441c85b48383 0x2ae61d8844c9073 0xb1a41cc3eb1071) (w 0x1b2c4bf4a47948e 0x1cc6415873095f7 0x13d2470c8e109e9 0x23040454b19831a)) (q (w 0x7145238a12963f 0x5142c186ea9643 0x119c2534b238116 0x2c9e365892a964b) (w 0x2c865908b29924a 0xa0c34b86170c46 0x2292595c3450712 0x2284448884314da))))) (q (q (q (q (w 0x22c536c0370076 0x17a45928b2b070a 0x15bc2bc83450bce 0x1ba437385810b06) (w 0x22a595c6f700ba 0xb0c18b83851162 0x1a6431684a6965b 0xe241418b2f8d2a)) (q (w 0x14242828b2d0616 0x160c59586bd0d76 0x1b9c374856f0b02 0xd8a595c05d0dee) (w 0x2cb634d816b04ca 0x2cb24f3c9e70985 0x14142808b250dae 0x197416185e90d76))) (q (q (w 0x2cb637b805d1656 0xd8a598c3cf14c9 0x154a599c16b0586 0x60c0c6841f100e) (w 0x29b404585830dd6 0x195c1a28b3300da 0x174595865d0cbe 0x2cb60b58b2d0dee)) (q (w 0x13d4599c3b50899 0x22c0c4818d0a72 0x12d42a086eb14fa 0x1bdc2678b2d0af2) (w 0x197c32e865100ba 0x14145474b2d9656 0x258c5028960951f 0x205c3e98347166b)))) (q (q (q (w 0x2c840e285b70fea 0xa426647f59652 0x12b45678b21804a 0x1b9c2bc87f5166f) (w 0x17435d85e90d16 0x2cb430d86230c2e 0x22e23fac6f7151e 0x1a6259cc8ad0d96)) (q (w 0x25e2153c2a70cbe 0x1a6656a83cf15f6 0x258c56ac6cf1309 0x111234cc69915f7) (w 0x2a3c34c4b3b8b02 0x2ce459146998dee 0x197c1c086e8967b 0x1a6459ecb3d167f))) (q (q (w 0x1a6659d86f700ba 0x185c30d8b3d1659 0x1bdc547805d0d32 0x29b459146999676) (w 0x1fd42f48345167e 0x1a6427d86bb166e 0x2cec37b8a8f00ba 0x18440078ac88d33)) (q (w 0x1ba4595832d028a 0x1bdc31186510c36 0x2a8a196cb3b00ba 0x13842eb87f58072) (w 0x2a842ed86e90b06 0x17437b865711ea 0xcb434c44e19676 0xe1c0c688e0865b)))))) (q (q (q (q (q (w 0x29f40a2865f0116 0x15e425a86eb0dce 0x17426782c3065a 0x138459d86f7151e) (w 0x13d42a08b32865b 0x22c0c4818d0a72 0x1b9c5408a7d0cbe 0x133c2bc84b50dd6)) (q (w 0x1a6659d805d0dee 0x1c5e0ef87170b81 0xfc2da8a970829 0x253448188f5879e) (w 0x23d44884a6d929e 0x29b438b898912fa 0x1a2c35e83111652 0x105247ac6330c2e))) (q (q (w 0xf3c01f84c3149a 0x26244be89111252 0x1fb440185c0949b 0x1c5c48147c18f82) (w 0xfc3e0841494db 0x1c5c4a647c1879e 0x1f0438b894e94fb 0x29345948a6d14fa)) (q (w 0x186c16786bd0bd2 0x101c1dc86a311ea 0x13bc27a850907c2 0x1a642708a8f11c2) (w 0x17459d814506ca 0x6344038a81070e 0x1bdc2c186e70c66 0x25fc36689608f83)))) (q (q (q (w 0x23860db8a65079e 0x18b42a9816905b6 0xd7c15548f58dae 0x23d4526c61b0d36) (w 0x23d637b86bd062e 0x274412388e10369 0x5ac2a9806700da 0x2c9447a868b0c36)) (q (w 0x2a0410086a10d3a 0x2cec04585830dce 0x1bdc54784e10d32 0x77c1db420180ba) (w 0x26244a78921048f 0xe1c0a283650402 0x18cc4038183083e 0x101c27985090dce))) (q (q (w 0x1bdc54787c1096e 0x22c2c184e1031a 0x24d2100cb3b00ba 0x1af418889430d9a) (w 0x51419682010bd2 0x22c2c186f71502 0x25e2100cb3b00ba 0xede36585b5079e)) (q (w 0x2a4c0b58acf130d 0x1f0627d8b36883f 0x1b5c3e08863083d 0x2c1c41a87ef076e) (w 0x2c9434b86170d32 0x1b9c2b78b3b151e 0xa0c32f86f700ba 0x2ca220fc1df0402))))) (q (q (q (q (w 0x1b3c4d247c18c46 0x188c3e0841f106b 0x1b9c2b78b250d2e 0x1a64100865f0506) (w 0x1bdc02e8a8f1676 0x25b420f891c8f83 0x2c9434b86230f82 0x197c14186e70ade)) (q (w 0x2a3c59d81450402 0x254a0a2c6f700ba 0x188c0a289590d96 0x1b9c2b78b250d2e) (w 0x80432f8283070a 0x1745478b3b0d32 0x27e44c441458dee 0x25f45498361159e))) (q (q (w 0x13840a288731282 0x2c9434b8617065a 0x1b9c2b78b3b151e 0xa0c32f86f700ba) (w 0x15bc59785e90402 0x80432f82830dce 0x2cec37b8a8f00ba 0x2cec02e86f714be)) (q (w 0x8062f4874e828b 0x29344528617076d 0x20434c86bb09f6 0x2cec375856f164a) (w 0x1ff441887f100ba 0x194445c81df0b86 0x226454782011122 0xe41968895143a)))) (q (q (q (w 0x13840a288b5006e 0xede37b86e90c66 0x227420fc36705c5 0xedc345861b06b2) (w 0x170c40088170f2a 0x22440ef86e90c66 0x287444c86f70402 0xdc01c832d112a)) (q (w 0xede2708145116a 0x205430d86231671 0x20444a8a1d076e 0x51401b803900fe) (w 0x37a0a2c32d0d32 0xcb616c82d502ce 0xe3a1dbc6f70d75 0x1b41b144e18322))) (q (q (w 0x11c4269469980d6 0x1fc62a58ac48f83 0x20062a8854f00dd 0xe2e1c680850715) (w 0xe360c68191100d 0x1ae03580690c61 0xbe240ac1fb0601 0x81c2db481783ea)) (q (w 0x23d605c8afe91c3 0xd0c19d815f0e79 0x1efe3df881a93a3 0x26124fcc55509a9) (w 0x12d43514a4d8d8e 0x29b62bc86ee94bf 0x17a53ec6cb1315 0x17b4360405f857e))))))) (q (q (q (q (q (q (w 0x2a8e158833a952f 0x1b0a562c2410675 0xd0a564c5ed0a0a 0x18cc3774aff850e) (w 0x2c8e0768908960f 0x74a592c0470259 0x14743614b29835a 0x8fc19d4b2b8bda)) (q (w 0x9d413982e2965b 0x1c26384800284eb 0x1cb602d87e90e59 0x2cbe13e827b05c5) (w 0x912599c56f0dd5 0x1cc403b4b3784c2 0x2ce611d833a8e63 0x1ba59dc9df0db1))) (q (q (w 0xcf2312c6250c4e 0x20c440446278316 0x2cf602381349013 0x17625a0c4b509d5) (w 0x198c3064b438b4e 0x1a6a5a2c4470b4e 0x1b625a3c695090a 0x100c2ec4b498c46)) (q (w 0x2d3622386129697 0x205a5a7c0ed15c5 0x96c1564b51856e 0x2b460148ad096a7) (w 0x74222fc45f1571 0x9c0e741d1804e 0x74e01381d2839f 0xf6a1efc02907bd)))) (q (q (q (w 0xa41ee43db8052 0x7fe01c81fe87bb 0x682101c0390405 0x26c15641a18132) (w 0x44e01b8112855b 0x432087c037021d 0xec29a410d806e 0x12e01a804a8a6b)) (q (w 0x67a024c0350091 0x26c15540998132 0x38601280e0833f 0x37206fc02501bd) (w 0x27425440dd804a 0x12a604e84aa8557 0x13204ec09d094d 0xec203404d806a))) (q (q (w 0x101601d8404880f 0x2b32204c03b0811 0xa456044a7806e 0x2abe01d8aae8957) (w 0x2ca204dc09b16a5 0x740674ab984ba 0x11600d8044819f 0x10a020c01b0081)) (q (w 0x16ac3e240438036 0x126e04a849a8f8b 0xfca1e9c02107a5 0xc40f243f38066) (w 0x79e01881e683cb 0x72207bc02f01ed 0x2440cc41c9803e 0xa8604982a08333))))) (q (q (q (q (w 0x1f8a07cc02f01f1 0xac454147e38076 0x205615c88149507 0xce2560c3151655) (w 0x2dc47a4339897a 0x11060178440816f 0xa386c70d0005 0x1cac02d40038e1e)) (q (w 0x1ca6394805a8e1f 0x1da02dc72f00b5 0x1cfc05340778e72 0xeb63d983ac814f) (w 0x1b42395c8290da1 0x1fb43ef46d1905a 0xeb63f683ac8e5f 0x1e7239cc7af0ea1))) (q (q (w 0x20c43f2473f9062 0x29e41880a68ea3 0x1caa3bcc82b0ef1 0x20bc3b1472b9056) (w 0x1e7641787c68ec7 0x1c8a368c82f0da1 0x20643a047239032 0x1d9640c87648e83)) (q (w 0x1c3a386c8190e19 0x1fa4001470f901a 0x1de3f480768007 0x5a02dc7a500b5) (w 0x20c00b4037806e 0x1e9641d80168107 0x5a015c02b002d 0xe400b4035806a)))) (q (q (q (w 0xee01d80168073 0x5a03fc07f002d 0x221c00b40818102 0x1ece44480168f5f) (w 0x5a3e3c8ad002d 0x224400b47df913a 0x1fa645a80168fcb 0x5a3f6c88d002d)) (q (w 0x228400b480d912a 0x20a645c80169033 0x5a415c8c5002d 0x22c400b482d9182) (w 0x20c644c8016905f 0x5a41dc8a5002d 0x22f400b48879152 0x2e005808a802f))) (q (q (w 0x22a006c00d0115 0x20fc045400f801e 0x11601680448117 0x10a020c02d0081) (w 0x23c0224043805a 0x1060478040808b 0x12a021c08f0085 0x8c024404b8046)) (q (w 0x136011804c8093 0x2ae204dc27f0135 0x643d2427f804e 0xae41e802a8f4b) (w 0x1eba01ac0230069 0x211c3d947af908a 0x22e423808a8f67 0x1f7a3e3c86b0f8d)))))) (q (q (q (q (q (w 0x213c3f247df90b6 0x1fa643987e88fcb 0x20323f6c84b0fd9 0x217c40c480d90a6) (w 0x20a643b88289033 0x20b2415c8831055 0x21bc417482d90fe 0x20c642b8830905f)) (q (w 0x221a41dc8631075 0x21ec00b483f90ce 0x1e9e3d3839c802f 0x21ae1b381df05c6) (w 0x221e30682610c29 0xe72444c4490779 0x99c0e7488d86ce 0x354448c2d905ae))) (q (q (w 0xec01c85d881ab 0x9c01282dc912b 0x4415a80d49133 0x227608482fa81ab) (w 0x5a450c1690999 0x254a452c5ad0b5e 0xb02454c90d01da 0x132456c005000e)) (q (w 0x6bc16a404d812e 0x44a04bc2b30d46 0x63c08748b1831e 0x12c42d686a2916b) (w 0x1a34347860c8963 0x162404385849173 0x16bc15986a28b0b 0x9c01282d88b13)))) (q (q (q (w 0x2306042858c917b 0x63c33b85cd09e1 0x1614248858b010a 0x123408684f08b0b) (w 0x123420445cd810e 0xec01b84f0918b 0x1854443824291eb 0x176255cc0890912)) (q (w 0xa3c0da41f983f2 0xfc1094acd8516 0x2cae0c5814e9653 0x10ca4e8c24113a1) (w 0x3a5a9c483091a 0x18425aac5810b06 0x15644ca4235846a 0x259a5abc9b51342))) (q (q (w 0x2c425acc6c90d8e 0x11a41de4b5b868e 0x1b3c4d54b5d88c2 0x1af25b0c6c916bf) (w 0xa7c4354b63861a 0x2c00687c690d7 0x1aea474c8e9001e 0xc3435f4b658bc2)) (q (w 0xe725b4c51516cf 0x5ac2a94b6b853e 0x2dbe14f868696db 0x1a5a5b8c10305f5) (w 0xd1c1644b73892a 0x7740ec89d896eb 0x2de608184ee96ef 0x17125bdc4ad09fa))))) (q (q (q (q (w 0x1aea5bec8ef1166 0x16c4054b7f89f6 0x29ac5ad46218c42 0x2e0632785d09017) (w 0x28925c1c1c50b75 0xfc20c4b85838a 0x3c0058038970f 0x2e2e06682c89713)) (q (w 0x8e4307434d869a 0x14145b24b8d8b5e 0x16ee1e785ba971f 0x2bca1e2c3c50985) (w 0x9ec1064b91818a 0x24c109427784ee 0x14245b34b93811e 0x2e5e1b3895e972b))) (q (q (w 0x1aac40e8a9b16b5 0x764021820e9733 0x2b9c39489fd0e46 0x26d25cdc0cd018a) (w 0xf143844b9d8d92 0xf3c20a4b9f95ce 0x2e8e1e885c49743 0x2e7e3988b9f13ad)) (q (w 0x174a5d2c47b09a5 0x40c0984ba78b4e 0x2eae05084d49753 0x1f925d6c00d1059) (w 0x3c0058baf801a 0x5dc052813c9763 0x3c006880c814b 0x10620bbc8d10016)))) (q (q (q (w 0x77c4f848d18796 0x2ed620b88da9767 0x2ac06e4bb787c2 0x7141074bb982ba) (w 0x2ef601680311777 0x10525dfc1fd0bb1 0x38c5714bc1807e 0x2f0e06684c495c7)) (q (w 0x2f161d7841b07b5 0x2c525e3c34716d5 0x1eea58ac1030a12 0xf8c2694bc990da) (w 0x2f2e09b853887c7 0x1ca25e4cbc90825 0xfac2094bcd8e46 0x1d7e27f875e979f))) (q (q (w 0x2f461e8861d1705 0x2f4e019802f09ad 0x2e4a5eac54710c5 0x24c3434bd7838a) (w 0x12542d24bd9812a 0x15c42b68b8897b7 0x1f60e2807c97bb 0x1c9a388c7110ac1)) (q (w 0x1d4c0524bdf8196 0x2f860658120814b 0x92e0d3824b045d 0x10f6355843d0591) (w 0x106446d4be38196 0x2aba5f2c095011e 0x174a5f3c4f1091a 0x3c01b4be98c9e)))))))) (q (q (q (q (q (q (q (w 0xc2c1134beb801a 0x9e41734bed83ea 0x16ac4144bef85ca 0x61c0864bf18b52) (w 0x160433586ee97e7 0x2fde18382f897eb 0x43a5c0c5a71701 0x75417c82fd070e)) (q (w 0x27d25fcc4cf0b8e 0x2c41749f5837e 0x25a2476c8ed001a 0x2bc4ea4bfb815e) (w 0x2ff61bf833a93ab 0x2ffe3d68a951021 0x2cda600c6370b6a 0x2cde58b83410512))) (q (q (w 0x300e3408a410d51 0x301619e825f0685 0xb9450dca1b0f21 0x30262528432980f) (w 0x270a605c0cb13cd 0xe5408f4c0d8d96 0x1f5c4f6873905ca 0xd844f043958f9e)) (q (w 0x1ba4f0c6d906be 0x2762607c35f06c2 0x10d24ecc3ef07e2 0xe5c1744c118bce) (w 0x1ce43cc82110246 0x28a43ee87e114f2 0x77c07683eb007e 0x239647285c6872f)))) (q (q (q (w 0xd1416d4c1389ae 0x305e0e385b6982b 0xe240c681830259 0x30664f586eb0522) (w 0x4b40c2c1850341 0x276c60c85091162 0x1afc0128023000a 0x60c3754c198de2)) (q (w 0x307636688769837 0x28a41f588730cc2 0x3b417287970e5e 0x140428b886710be) (w 0x1bc435f89eb10de 0x307e42b885b06ce 0xb943cb872f1109 0x15bc4374c2181da))) (q (q (w 0x3084612c83f1847 0x141b38c1f0aaa 0x216c42b8009000e 0x1a8427d8b20983f) (w 0x214c15887de984f 0x306460f87ec9853 0x1c00288ad059e 0xd8a60cc0630012)) (q (w 0x1b2442d4c2b856e 0x30b2617c2b7185b 0xf244fb4c318562 0x6fc0668c3387a2) (w 0x220a61aca21038e 0x199c3184c378d92 0xcac04586d90cba 0xa4403280670706))))) (q (q (q (q (w 0x18c637886eb13d6 0x175261cc6cf0f8d 0x30ee34f82ed0d72 0xd9461ec6610dd1) (w 0x18ec2294c3f9052 0x21cc1f08c3a9883 0x221456d84d31062 0x30ee0048007000a)) (q (w 0x14fc621c6c70f8d 0x311e311860c988b 0x7145c1867f0425 0x5c406803f170e) (w 0x178c2ed82af0fca 0x44444288731062 0x21b40048007000a 0x215453c86070f9e))) (q (q (w 0x2e0e1e784c30fa6 0x20345c3c3471815 0x18c442d8c1f055e 0xf3c5c185591106) (w 0x1af40048007000a 0x145c2c887ed10be 0x1f1c37f86bf0a36 0x1400480070a7a)) (q (w 0x219c437854710c6 0x18cc3738882983f 0xfac08885c10ab2 0xf3c26187cf141a) (w 0x1b6416788529893 0x16d45328617038a 0x1f9426187d30c0e 0xf3c62488730bc6)))) (q (q (q (w 0x24003853d0f8e 0x151c43186ff000a 0x312660f886710de 0x212c18688b1025d) (w 0x31242aa85971706 0x307c01280230d72 0x21bc2a38863000a 0x282442b459790ce)) (q (w 0x220c375836505d6 0x16443f68c3b0ab2 0x21b42cb86bb0a36 0xf3c26187cf13da) (w 0x1c29e87c7183e 0x219c37f80050012 0x165e437854710c6 0x18c45c1c6cf10b5))) (q (q (w 0x212a61dc5591106 0xd944568c210626 0x18c642b86eb0c62 0x18c4610c6c71105) (w 0x312615b8b828c63 0x10b2318cc3b0c62 0x8c0048593118a 0x145c5b286310052)) (q (w 0x1f1c60f85971032 0x2400380050a7a 0x164e43786ff10ce 0xb3c03280631855) (w 0x31c3d5839c8b2f 0x2232063c1c5053e 0x8c5d44631853e 0x129c278488d804a)))))) (q (q (q (q (q (w 0x142e68571080e 0x101a2e6c6a10012 0x13bc27584a7010e 0x77c10645cd8b9a) (w 0x212c1868857053e 0x1ddc3c682cb0196 0x2ea62c98c2710c6 0x29e460fc29f0419)) (q (w 0xb1c42b878903be 0x185c36c83450b2e 0x7145d487f91426 0x1afc3f287e9002e) (w 0x14142f685e10bce 0x1400380090b26 0x1f945298ae48b2f 0xf3c00280070012))) (q (q (w 0x217c2c98c2710c6 0xc5435f4a538b2e 0x279a615c5091753 0x16d430b86d9068a) (w 0x1fb406589e794aa 0x1c0048a531856 0x309c43183cf000a 0x165e2cb885f0b26)) (q (w 0x142f486030fc9 0x21ba529c009000e 0x165c35d8c3b8a02 0xa0415645978b26) (w 0x8c01382270456 0x1bfc4374c4b80ca 0x6822cbc597189b 0x313e09a81310202)))) (q (q (q (w 0x1732626cc4d0d75 0x1a840048a8f0bb6 0x165c42982af0b26 0x18cc61186e68b9b) (w 0xcc455485c31106 0x164c0ef82e30f2a 0x215c158885b06ce 0x1f9462686b5055e)) (q (w 0x2400380050622 0x1052628c59710a6 0x27b442a82e514ae 0xf3c26187cf0fa6) (w 0x21cc2f0885f007e 0x1a842e6801718a2 0x1fb42c98c2710c6 0x1418887e50626))) (q (q (w 0x216c1b38009000e 0x214c15788570562 0x21bc62686b50b2e 0xa5424a8b0e8b9b) (w 0x84420c85c30c2e 0x29e442a83310b6a 0xb8c3c88795152a 0x30ec2e64a5783be)) (q (w 0x30b444145938b26 0x164c44c82b11832 0x164e2cb8853055e 0x1ba42cbc6511839) (w 0x216c1b283771106 0x173615788570562 0x142c98b4f1059 0x22a44cc009000e))))) (q (q (q (q (w 0x612587c65f0cba 0x4c409685998b32 0x1445888991096 0x215c03180250046) (w 0x226643385cd055e 0x216c44c85970dcd 0x1c5c3f245978562 0xf842038421044e)) (q (w 0x22c0c684ef09ea 0x197c32e87e90406 0x1bac37386330cae 0x143508023004e) (w 0xabc42b8009000e 0x165c61185970b9a 0x173626a88668b2f 0x165e2cb8c311105))) (q (q (w 0x4c40c980e31199 0x1c5e0128023026a 0x38c44cc1930259 0x27b428582e5073e) (w 0xdc4355881b104e 0x164c41680250046 0x22c60048007000a 0x22c4466cc2f1061)) (q (w 0x164c4168be31096 0x22c60048007000a 0x22341b2871710ad 0x21b44fc47179666) (w 0x1aac17a881b0dd6 0x68438b88670226 0x4d4098818101c6 0x20b403180250046)))) (q (q (q (w 0x2400380050b26 0xd942cc86ea8e2f 0x215a2ccc193073e 0x1bac1b282f505ca) (w 0x4b407184d50aaa 0x27b4436850b0b32 0x8c355881b104e 0x164c4168063004a)) (q (w 0x1c5c0048007000a 0x40458786e685eb 0x306c0d044e389c6 0x140c271812d030a) (w 0x8c38b82f5107e 0x22c44418063004a 0x140048597101a 0x2f8c3f641a1800e))) (q (q (w 0x20342c9882d0342 0x1c00280090b2e 0xe0c1c388ac8343 0x138e2b9844485eb) (w 0x22c59f83851159 0x138c2be85528b33 0x154e0318067088a 0xe0c375818b067d)) (q (w 0x2cfc12285530116 0x1b643118065000e 0x1c5e0e287148aa7 0x220a446c3fd10e5) (w 0x188c43b85530d8a 0xd141a387df0db2 0x142cb880d0342 0x6862608009000e))))))) (q (q (q (w 0x164c2a9c6a71059 0x22c60048007000a 0x2c423e8c7d1058d 0x1b2c3e349f9868a) (w 0x22c43b8b4f8afe 0x1bac32f865d0ca2 0x1400480070dd2 0x1b9c2c8886e9833)) (q (w 0x68441d8b210cba 0x1a840028009000e 0x165c60c82f50b32 0x1c0028c4485eb) (w 0x311444145918012 0x140d0883b05ea 0x2d3a0d0c0070012 0xbd60048007000a))) (q (q (w 0xb9443380f313b1 0x215c27a871903c6 0x1bac1b282eb031a 0x170c2e083e105ea) (w 0x208c40d833113da 0x22c43b816d0d52 0x197c32e86510fd2 0x211441e80190cae)) (w 0x142c9882d0d42 0x18cc0d08009000e 0x5eb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,188421),(1,14942159955973048942596),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,1080970574069645424),(21,106663500726279),(26,106663500726409),(27,873787398286360708),(28,873790147803627652),(29,896322989347455108),(32,145138219417609),(33,145140366901257),(34,145140367032329),(36,92369178460297),(37,109961364504713),(38,13423149193),(45,15089778950057228369924),(46,145),(47,855787295843999891),(48,1477227412391010374),(53,131957302050973),(59,14942214005766452543494),(60,71335294326897291684176051),(61,10000212053),(62,1603343596931948585),(63,873787398823231620),(64,873794545850138756),(65,932351786366419076),(69,113261375897733),(70,1153061708111864030),(75,945859288190328995),(76,88521290514584),(77,16107577515),(78,1008921229322191048),(82,1751949734949642263),(83,1878015339741216787),(87,1835195),(91,128658296758419),(99,4169450583507002105897),(103,10182836931263069331474),(106,959367887847751827),(110,810733705035423890),(111,954848893111279762),(112,954862087519248530),(123,10256632915856673923090),(124,10256777031044749778962),(134,819742003801809042),(135,963857191877664914),(136,463922444504834121),(137,963870386419851410),(149,11806195463339110621221),(159,22818234453),(160,140202766721211),(161,633902372935392136912942972964),(162,140204444623063),(187,927840490963058740),(194,123160268906652),(204,1297054836638056472),(207,97318457409704),(208,1153054008107491461),(212,13355951676603929018410),(224,169328347815977),(228,10773132750418941878306),(231,94569275629730),(232,98967322140834),(233,98967590576290),(242,10846928735012546469922),(243,10847144907794660253730),(244,3088681),(246,6789226075724801400982),(252,8781690634857772081315),(255,1035923583082487970),(256,1153058409979224233),(257,1035927981531652258),(282,8781713157803979694253),(291,495452588020785193),(293,1342130966160039973),(300,7010609527555657932954),(314,170427993694255),(315,1333126515751460900),(319,12080996517),(336,11216124826914795126824),(339,77380661380308926557708457),(341,1080978823360118984),(342,131953275027628),(378,9445881516151461535877),(406,524942193923226595085950009476),(408,3481959),(409,2941239),(412,70730351788226115544768659),(422,1387155418434150429),(453,139650796044470),(454,1121514519010992287),(458,12580954208085431468052),(459,3800421132487614603289),(460,15089787958356128956422),(468,3023129),(470,1932084926770348099),(475,1148554810352271576),(482,186922681606211),(489,11953868503918762827842),(493,112163609419970),(494,116561924366530),(495,116561924391109),(497,1540282755446284355),(500,1612349146651025481),(505,12027664488512367419458),(514,963883583378350274),(515,1035941177416278210),(516,1035945575865442498),(518,170428262178838),(527,170428262178854),(542,66524480446484),(543,1616818657256849444),(544,2089303614319446410256819423412228),(546,140203907596495),(552,128658297348243),(553,4169459613245909671977),(559,128656686538949),(589,1513254010252525640),(595,819753549076562071),(596,1080987069898670284),(597,14228693186),(600,129206912049330),(613,1121499673590669476),(624,1144036913717919918),(625,140203907621071),(645,3547457),(657,8120868932),(665,1148554810352320734),(666,1076469725167599760),(681,1693489812353597586),(706,5152326322788296183855921955012818),(708,129206710608035),(712,14295277695),(713,16711573637),(733,1603340846676647972),(738,1582216129875072045039775274549252),(742,1540348729231130646),(767,1333127614860410888),(769,195717633581097),(771,3481957),(773,71032767724088456044175514),(781,140203907711164),(784,277331515939561721611654660100),(786,8892398125842777112708),(787,8228103644170304241823),(792,11806425146921314607145),(803,2941049),(844,112712626946228),(872,1769983929903431738),(898,842272648067317908),(899,1040453574143418569),(900,14499438098204019703812),(901,27985281060),(902,14647012050793696116740),(903,14794631044877875544068),(904,235235811468354868127023104006),(905,8120868937),(906,8121057316),(907,66527701671977),(908,1612349146650828835),(909,8781690634857772146851),(910,66526158168089),(913,3252489),(914,999917878962200774),(915,186922681573396),(916,14610163604140780027908),(917,1751969531393949754),(918,14942204997467551956996),(919,3514711),(920,14351918195407746891782),(921,10330559500991047294984),(922,14610172612439680614406),(923,1582161660512826952449269436645382),(924,3547417),(925,1612349146651091017),(926,589330491430522965431245996164),(927,3416379),(928,3252501),(931,2547993),(933,3449113),(934,170435509993527),(935,1153058409375244457),(936,3416411),(937,3186971),(943,8523409194030192017609),(945,3219749),(946,3252517),(947,195720653922372),(949,3252519),(952,3449129),(953,1612380483202375750),(955,3547433),(956,3186987),(959,127007687327907),(963,28412966877251568434323481),(966,3547445),(967,71032767638504118662086810),(969,3449143),(972,3547447),(973,3383611),(974,3219787),(978,106663500726277),(979,170978219360304),(982,1657386792662171689),(983,106663500726289),(984,1396172513494884393),(985,106663500726417),(986,1396163717200535577),(991,207264250781718),(992,1540282755446349903),(994,1121523314097201315),(995,981891382267494490),(1000,1387249438556594212),(1002,10920981438529678942233),(1004,9187491980683802968224),(1007,873800593164091450),(1009,9408915964909761839248),(1010,873790697559441448),(1012,1035934577795940454),(1014,873787398353469464),(1016,123706602029188),(1017,66526762426390),(1018,927846537807249552),(1021,3481969),(1023,3449191),(1024,117109532262532),(1027,1121518367436087446),(1028,3416427),(1029,170978017976361),(1030,873797294629208116),(1034,1040435979809480854),(1035,8523251547150365376681),(1036,900826588974825544),(1039,66527836299334),(1040,124258908332215),(1044,1053948976305422442),(1045,1144020968852832382),(1046,1116999371088609400),(1047,123158322757778),(1048,873798394140835894),(1049,3383679),(1050,128657491050555),(1052,4058770141606545268804),(1053,954869784503271508),(1055,963876983758012502),(1056,8120729636),(1057,382846104527872041),(1060,8523224525002509672598),(1062,1058472920119468213),(1064,8302007728900203421846),(1066,3481929),(1070,1333127614860394504),(1074,8781695141208057831625),(1077,4169428064409286533161),(1078,3383639),(1084,8781695141208057634985),(1090,1540282755446136857),(1091,1071985919098699949),(1092,71032730817084561135534275),(1094,968384434159001702),(1096,6789217068525479542932),(1098,71939609680752668994322564),(1100,6789090952341407989793),(1102,7932955736791659724947),(1104,972894631594852509),(1106,1080993118420090992),(1108,8043600154838470156311),(1110,837769598330101893),(1112,25234399365),(1114,1004420374849577106),(1116,9482711950605160300746),(1118,101167217918085),(1120,9371954918370892693679),(1122,1035950524204638402),(1126,58639506915351315902095414),(1128,12101446962307425443848),(1132,3984960624771434192937),(1134,68312057278507104712540306),(1136,1603340844260466727),(1138,188573156950054),(1140,981897980142665818),(1142,1008919579249197214),(1144,1612349146650828841),(1146,65289927305004255789858948),(1148,124259512443058),(1150,1657386792527724585),(1152,195720653414436),(1253,8560329690579088072873),(1254,7969961829224420925593),(1255,8560329705973257412771),(1256,4827795385798881102874204188049540),(1257,1071986469458452675),(1258,1835099),(1259,14462598659850004201478),(1260,17115575191167699038926681480905146372),(1261,1148554809278136473),(1262,195718774595620),(1263,1067482314773233796),(1264,9445795923565393084548),(1265,66527366266918),(1266,1531270607113986073),(1267,1152968238414864404),(1268,66526762426438),(1269,140204444598494),(1270,3383607),(1271,3088695),(1272,66524614680614),(1273,46733271146516),(1274,1541626553982344917482255098626052),(1275,1541626551262151142884897198227460),(1276,169337474687017),(1277,1062978719374139562),(1278,14351864145614343290884),(1279,1612350796187099174),(1280,14499483139698522718212),(1281,46733271146521),(1282,22817710153),(1283,120408067145860),(1284,1396163717401862169),(1285,140204444467390),(1286,3383655),(1287,2941237),(1288,129208120131762),(1289,195720317935657),(1290,119857371898002),(1291,27985092628),(1292,227056533954630),(1293,170978085085204),(1294,1121496924677259414),(1295,495452589698752585),(1296,186922681409555),(1297,1697903792789823507),(1298,66524480446500),(1299,1540354232225087558),(1300,1540278906014588953),(1301,968391031363518614),(1302,1540287703517159503),(1303,8560329705974398525606),(1304,1612476689999913039),(1305,2433145),(1306,3514697),(1307,9372067505057135509588),(1308,1040449725718405270),(1309,20671004677),(1310,9408825884121859932310),(1311,195720318197837),(1312,3088753),(1313,51509674140279809521464314398301536260),(1314,3137913),(1315,196266852524068),(1316,1121523865061073065),(1317,3416405),(1318,119860995547220),(1319,197368646131782),(1320,187470289600532),(1321,107603585509746316132515893),(1322,196268530368532),(1323,5192893576766296567813323763294216),(1324,3514709),(1325,824258248953872534),(1326,229251731456020),(1327,124259512541362),(1328,3407993),(1329,9408681751339450286230),(1330,5704810532),(1331,1044962122310926447),(1332,8080642293666678038678),(1333,2548021),(1334,1148548761561784510),(1335,1400642026651025416),(1336,22817710085),(1337,1153058408234655928),(1338,1153061708514517182),(1339,1058466323385409690),(1340,3481897),(1341,1121500773102297238),(1342,128657088274516),(1343,207265324654630),(1344,1148554810352296158),(1345,104466155479194),(1346,1121523864993988761),(1347,2629753),(1348,3088705),(1349,3449209),(1350,8523395679932774949014),(1351,1153058409979502793),(1352,3514649),(1353,1085497812794343556),(1354,3416421),(1355,1121515067961442473),(1356,1013430327178879126),(1357,3416373),(1358,2629941),(1359,1153058408301519029),(1360,1153058409979633880),(1361,855787295844245674),(1362,1153061707843354831),(1363,1153061707843297487),(1364,1612358493171146790),(1365,1612358493171146822),(1366,2916357),(1367,1035941177416278213),(1368,227055460081734),(1369,169328347815972),(1370,828762948696719399),(1371,1071985919501590726),(1372,71939757254721204609564834),(1373,1153058409375244441),(1374,1153058408301502617),(1375,77380144830941916288123055),(1376,1153058407294771353),(1377,136903760986184),(1378,8670825501939333480611),(1379,1067476818288836740),(1380,9445854480257496055977),(1381,70126220762173494508462216),(1382,8818561578617231671459),(1383,9445818450360092721284),(1384,14228742341),(1385,20737523748),(1386,119860995194939),(1387,1387155418501259289),(1388,195720251088973),(1389,1540287703718486089),(1390,59379332710420),(1391,195720318197833),(1392,186922681409561),(1393,83021248577591),(1394,1603328201487458345),(1395,14315015698961427202052),(1396,1612345296145539113),(1397,8523251546600273944726),(1398,1603343596932210761),(1399,1441185969578876960),(1400,169328750534692),(1401,8120868884),(1402,170430141227039),(1403,1387155418031357977),(1404,3088727),(1405,119860996030548),(1406,1153058408234393753),(1407,7010605019008228188314),(1408,195720318132297),(1409,614073272288864169763928211604),(1410,140754602025023),(1411,140202632265839),(1412,140754603065407),(1413,17180762173),(1414,1612350796187099206),(1415,1148550412170936453),(1416,169328817643561),(1417,65289853400927223680278664),(1418,9187446923243293974664),(1419,855787295844245658),(1420,8191322758108935610527),(1421,495452590168531014),(1422,495452590168531017),(1423,9150512897751291920504),(1424,118761551708293),(1425,7822104082230603603991),(1426,60755311598650549368701076),(1427,128654135484456),(1428,10920801280799883427865),(1429,1004422574141300882),(1430,8670825501939333480623),(1431,170431751839791),(1432,5704851492),(1433,1153061707440644286),(1434,1531340434961809466),(1435,586854307718535750471763902618),(1436,8670825501939333480621),(1437,9445791415016285667460),(1438,65289410679062857581273236),(1439,1153061708514156719),(1440,999919528296767686),(1441,1071985919434211494),(1442,1062978720179642575),(1443,9445818463007429746864),(1444,140753663516860),(1445,8781690634858913194150),(1446,8707921672962852905130),(1448,8523251548799699968169),(1449,8560293671679284551816),(1450,9408843898519362584720),(1451,1144037465285902431),(1452,14631256191),(1453,169328750534697),(1454,1017928978265587907),(1455,139652607492155),(1456,17047437371),(1457,1153058409375260825),(1458,1153058409308422345),(1459,1153058408301519001),(1460,1153058408100192409),(1461,1441214007326769193),(1462,1008926177527169213),(1463,1657386792661942313),(1464,7932955736791659724953),(1465,9445818464107209556049),(1466,169328750534676),(1467,17115392637100354808231985657279463428),(1468,8191327264458147291289),(1469,999917329071923353),(1470,4665206772184756009858194104090628),(1471,1153058409375523029),(1472,1085496718383702214),(1473,12483338331),(1474,66524480446505),(1475,382843355681693721),(1476,62266099929281262238433412),(1477,1387155418501259293),(1478,1071986469458256035),(1479,1153058409308414153),(1480,66526158168083),(1481,162730472669201),(1482,1153058408234410137),(1483,1144014369366466619),(1484,66524413337641),(1485,1814551801900633665442832065577921373622439878768470310916),(1486,17047486523),(1487,3791242392715865111832347824879312316426928132),(1488,1477227411921223688),(1489,14124629654013445671652665942165471236),(1490,1540292101764997199),(1491,1071985919501590694),(1492,1153058408301404313),(1493,1540282755445858323),(1494,614080526323379183558149144696),(1495,510089935508051612032952303656),(1496,7600842277073078845480),(1497,544992183921860649),(1498,12101964876264102830088),(1499,12101964941685715771400),(1500,98966449619093),(1501,1333094629511577608),(1502,162731278016519),(1503,8781690634857772146863),(1504,12101392913613734617113),(1505,186922681409565),(1506,128106796474565),(1507,11806425148020826218537),(1508,1544778657552711748),(1509,999919527894007835),(1510,9777116656828877504516),(1511,12101528030949210136644),(1512,13134590733973505613865),(1513,22951944199),(1514,15100584020),(1515,162731278016529),(1516,202317723713553),(1517,9445746397715736297553),(1518,557140423225748309131459166340),(1519,1531270607449530393),(1520,10330559516384411435016),(1521,544982288182976537),(1522,180333329285137),(1523,569519823655680271254642270358),(1524,8892389116999288766630),(1525,62266099888742817472839812),(1526,75264192600692997936677000),(1527,170427993677846),(1528,1053969321632612458),(1529,819740354534367378),(1530,1148544913002586302),(1531,9187334333254019203238),(1532,59488125281441165869396300599466319942),(1533,1835066),(1534,9408686257138436554922),(1535,1607847196761096233),(1536,4685981960860928081961),(1537,544997684701659216),(1538,855786745484386458),(1539,2287666511357753344020),(1540,72846340934460285912662152),(1541,382843355748802585),(1542,139653681234011),(1543,918838239980290180),(1544,75264524574546076341141640),(1545,463918595072901142),(1546,815249400095998013),(1547,195720317935661),(1551,1333127614860410916),(1552,17046741083),(1553,140202699579525),(1554,77077249122076882298249302),(1556,58639506915351315901530164),(1557,1153058408234295449),(1558,12483338367),(1560,99517815890047),(1561,1724175665335251888982071854546948),(1562,6896229735904172368657696923107332),(1563,17046741051),(1564,981891382267494459),(1565,136903762043013),(1566,1153061708111863998),(1567,633902377658384682810002456639),(1568,4685981958108659228713),(1569,981891382267494527),(1571,1085498367852429514),(1572,100617327517787),(1573,1080991466267156613),(1575,554662427527038252928960987272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2105252,get4 s2105252 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2105252 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155426884f5107d 0xdc417286dd01c6 0x2400380050d42 0x165e1f089ed1066) (w 0x1432785c10fd1 0x16663198009000e 0x166443bc6c510ed 0x1f7c15b88570b2e)) (q (w 0x208c40d83310d92 0x1417a88830c66 0x20b43548009000e 0x2400380050b26) (w 0x16661b882e285eb 0xbb60ea82ed10ae 0xa541ce83451691 0x20a40ef884f044a))) (q (q (w 0x9c1b886c505c6 0x1fa4413850b0046 0x206c4f682ed0ba6 0xbd434f81a11162) (w 0x23340048005000e 0xbb60048007000a 0x213c5f183091095 0x16441a38b5b10c6)) (q (w 0xabc15b880d10b6 0x1c0028593105a 0x16fc2cb48cd8012 0x185c34b84950826) (w 0x217c3f483cf0b6a 0x87c2f585df10c6 0x142c983190b22 0xbd40d08009000e)))) (q (q (q (w 0xdc41718c3110ae 0x2a5417688cd10ae 0x208c42a881d1536 0x684458881b13da) (w 0x78c0f089d8843f 0x134c1f085d90fd2 0x6443380f301ea 0x1434f8845107a)) (q (w 0x1b9c2aa8009000e 0xb8c0ea82e510da 0xbac42b836513da 0xbd410f88830dd2) (w 0x220c3738c230342 0x22c440d82f5043e 0x87e11f860e8343 0x21ba175c1c71565))) (q (q (w 0x13ba0d0c1a10e02 0x20fc42582ed8a06 0x164641388b085eb 0x166c09745978f32) (w 0x20fc425850309de 0x1407180f301ca 0x940118009000e 0x165c172459b8d42)) (q (w 0x165e43783710b36 0x165e2cb86f51105 0x1bac59985550b99 0xac4510880c8b37) (w 0x166c44183770fbe 0x292c437854710c6 0xb941b2886d103a 0x1c002881b13da))))) (q (q (q (q (w 0x21bc2cb88b10012 0x15bc61087c686ef 0x21bc28184ef1532 0x2400380050d42) (w 0x1c079883f01c6 0x39442580050012 0x288c431437786ee 0x164c416850f0d62)) (q (w 0x203415b885b068e 0x241bb8831055e 0x16422cbc007000a 0x218c06282c90f1a) (w 0x941a38597099a 0xadc42d86a10052 0xddc41882af101a 0x16460048007000a))) (q (q (w 0xadc42d8a9b16e9 0x20c4157880d017e 0x1c2c887ed06ee 0x20b45308009000a) (w 0x2400380050b26 0x2cbc341437790de 0xd3c61445918532 0x2400380050692)) (q (w 0x166e37a886e8b2f 0x1fa407a871913b1 0x219c33684d509a6 0x642ba856f0116) (w 0x141bb8845107a 0x18cc2aa8009000e 0x1a0c13a886f0922 0x68400b86e90c66)))) (q (q (q (w 0x27b441183310ff6 0x14458881b10da 0x23362cd8009000e 0x1c00280ed1849) (w 0x15cc4374a238012 0xc3c45683810116 0x64416f8a231096 0xa7c427822305ca)) (q (w 0x75414a81a1002e 0x206c4f6836505c6 0x2400380051162 0x662456c023004e) (w 0x55c39887591446 0xe8c1ce847502e2 0x22b42c886830d12 0x142c466836505ca))) (q (q (w 0x206c41387fb13da 0x211441e88b11046 0x1c00281a1002e 0x14b422544758012) (w 0x1b7c30685918912 0x1a7c00480670db2 0x240338590915b 0x19a419782428b23)) (q (w 0x22b42c8860d0c26 0x11d430b86191052 0x68400b869f00ca 0xcbe0048007000a) (w 0x1b1c3e3853d10dd 0x1c002832f1106 0x166c375432f8012 0xd941b8888308eb)))))) (q (q (q (q (q (w 0x165c1ce4591865e 0x142c0d08017053a 0x1c00288b1104e 0x8922cbc5910012) (w 0xab442788730bca 0x9c13781db03c6 0x166e0ea80650046 0xbd2456c50709dd)) (q (w 0x1c00280f501d2 0xbd607186a10012 0x1312176c6a105d9 0x55426248cd82b2) (w 0x130a466c8cd073e 0x11cc3e04a2388b2 0x23345118ae70e62 0x292c422883d0032))) (q (q (w 0x209c285886d103a 0xbd42a388630b2e 0x27b42c882e510de 0x298619788b11036) (w 0x32409284110991 0x125c4eb8a01032e 0x13fc3f6885f0932 0x298441f84ef05da)) (q (w 0x1a84422883d0032 0x207452581a1002e 0x165c07188251522 0x21bc17a854710c6) (w 0x206c4f6859105ca 0x2400380051162 0x281442f42ed865e 0x292c0d082ed0b36)))) (q (q (q (w 0x27b42c882e3103a 0x151c43188b11036 0x2cbc34342ed90de 0x1bd436c44118532) (w 0x190430b83451106 0x5c3438689073a 0x142c41187fb0342 0x1c00288b1104e)) (q (w 0xbb443785910012 0x126637a86e6892f 0x5c31986411106 0x2400380050342) (w 0xac438e880c8993 0x1b242ae87df01f2 0x218c41983770dba 0x164417282f50a8e))) (q (q (w 0x20b4458881b13da 0x2400380050b26 0x3e6197886f0992 0x1b6419582cf0581) (w 0x3e444186f50dd6 0x88c2648c030c2e 0x125c14a829f109e 0x1c3c57387450e62)) (q (w 0x20f40118019004e 0xb8c0ea82df108a 0xb9443782f50b2e 0xbb4208832f0b22) (w 0x208c3fd881b13da 0x5c2c9882d1162 0x2400380050342 0x68430e801681f3))))) (q (q (q (q (w 0x28fc0048007000a 0x151c431881d152a 0xe720d0c8b110de 0x3e20abc3a302ae) (w 0x151c43181a1119a 0x142c40e8a4b10de 0x3e64588591104e 0x686320855d0db9)) (q (w 0x20c429e8c490f8d 0x14004800701f2 0xb3e0658b7481f3 0xbb607181030b99) (w 0x1aa207cc0f910dd 0x11409042f594fe 0xcbe07a84d48657 0x10e21bbc3f10b81))) (q (q (w 0x12b459043ab8756 0x10e622084d48823 0x310a24bc70f0f41 0x13260048007000a) (w 0x8c25284ff0869 0x2be426b455d8052 0x1d1c17345918d56 0xf3c4f345938242)) (q (w 0x32c18b85ed10be 0x1bfc5ea86bf0d76 0x165e28081150586 0x13122cdc5e70ab9) (w 0x32c42b80ed072a 0x280c2cb886717aa 0x13ec208439597aa 0x22c14583428b2f)))) (q (q (q (w 0xe5443745cd9656 0x1d165258ae0872b 0x21ba3a3c4850115 0x1c7443147a18a8e) (w 0xe5441688b18f42 0xe5600280070012 0x13fc1f08ba110bd 0x279e2b28a9909ea)) (q (w 0x4d4530c1810225 0x9401180050262 0x2ace2608bd494ff 0x6341b3833d0fbd) (w 0x38c089818705ca 0x3e40048007000a 0x53a590c857099e 0x2d3e19e8b498a7a))) (q (q (w 0x3e4031800506ca 0x2e7c0f087e896eb 0x22c122846f1422 0x53c19e83410702) (w 0x1c00c80050a7a 0x20f403280630012 0xd02508c0f9108a 0x141c882891692)) (q (w 0x28445a780f900c6 0xd3c07980f504ea 0xb9417188cd0746 0x18c0028b75073e) (w 0x2acc431885701f2 0xe54425819b0326 0x22c14586e89423 0x199c1224b498ae6))))))) (q (q (q (q (q (q (w 0x2d24376828b0116 0x1bd429e814f0686 0xe7c1b283711106 0x1c0028a11068a) (w 0x215c07c806500c6 0xe54425819b0326 0x1bb61b38aee848b 0x64c37682450fbd)) (q (w 0x215c0048007000a 0x1dac4ec81e6848b 0xb1c39a80c5034a 0x5b41a284790592) (w 0x2fbc17384d509ae 0x4bc07181131642 0x27b4436850b048a 0x206c4138a4b1536))) (q (q (w 0x6400286ab103a 0x211441e80250046 0x215c26783951096 0x20b41028ab310c6) (w 0xc640048007000a 0xe5442584cf14fe 0x14f425f41138586 0x2400284cf0226)) (q (w 0x288c46841139566 0xf9c26941e79402 0xc661e084c2848b 0x6e40de804103cd) (w 0x20f400c83190e12 0xb2416380c5108a 0x20744118a9b10aa 0x1bec37341e78d5a)))) (q (q (q (w 0x131c16285b88633 0x79c1a78a010796 0x292c54a88450032 0x2e2a0f3c6ad103a) (w 0x6f416344bf86a2 0xf043948709069e 0x11cc07984130796 0x1cc41f384d309ae)) (q (w 0x640f3871f0e46 0x215442f8845107a 0x12fc40d886d1046 0x1464356881d1536) (w 0x20b41ca884b0226 0x218c0048007000a 0x1820dec8571566 0x275c1f384d308e6))) (q (q (w 0x217c422883d037a 0x206c436882310aa 0x212c08985190d5a 0x1c002882d072a) (w 0x18655988630012 0x1d6c3ae872303cd 0xdb413a83a30332 0x142c25f8af500c2)) (q (w 0x206c4138a9b13da 0x146442f86ad103a 0x1c002882d0226 0x215c1ca884b0012) (w 0x310a030cab310c6 0x1c00281138a7a 0x66c3ec41bd8012 0x19ac5b2808b0556))))) (q (q (q (q (w 0xa4412388731542 0x19c37386eb0c66 0xd0a0f3c51b0df2 0x1f7c123c23f0702) (w 0x1f1c36586cf1052 0x15d42b48b2b0116 0x2400380050ae6 0x79a1e0c0f900c6)) (q (w 0x1be41e086eb06ca 0x15d42b485cc8783 0x1bac37487df0ae6 0x1c002836506ce) (w 0x215c07c80630012 0x6f41e088828797 0x146c53f83150fca 0x240038005099e))) (q (q (w 0x215c1ca884b00c2 0xc540f387e480c3 0x24003800513b6 0x8c5718130837b) (w 0x18441f8503004a 0x212c0028009000e 0x14d20f3c857072a 0x8c09784f30336)) (q (w 0x66e2818847004a 0x4a408087470b49 0x6f441681e70336 0x1b9c37583cb0522) (w 0x140c42b856f0dea 0x240038061107e 0x4a61ca884b000a 0x220a0cdc2910721)))) (q (q (q (w 0x140c54c81290992 0x240038061107e 0x6f61ca884b000a 0x20fc0f3c4b51885) (w 0x14004800700c2 0x1a8a1e0c1291106 0x1aac43f86bb0b96 0x2ba43f243cb81f2)) (q (w 0x1c00286bf062a 0xf2c3f485530012 0x209c1e084eb07c2 0xb943ca87990662) (w 0x20fc28181bd01c6 0x14004800700c2 0x220c1b883951096 0x13ba0dec8570252))) (q (q (w 0x27b417280e303ce 0x1bfc41686a91036 0x18441f8503037a 0x212c0028009000e) (w 0x4a44418371072a 0x159462141bd90ae 0x20fc0948883037a 0x14004800700c2)) (q (w 0x8fc1a1406190de 0x6f61a782c88253 0xcf20f3c8430fc9 0x7cc2eb4395868a) (w 0xf2e126839c8783 0x2a821a7c34f058e 0x21cc43d83e78e06 0x1f941ce81df053e)))))) (q (q (q (q (q (w 0xb6416d8311068a 0x240038005004e 0x214c42b80f9004a 0x2a6461c44c980c2) (w 0x216c0048007000a 0x3b441f886f06b2 0xe7c0c9812f0fda 0x1401382db068a)) (q (w 0x940118009000e 0x38c030885301f2 0x2e0a2e6c85705ca 0x9401382db06b2) (w 0x184376c85301f2 0x20fc4378a990f8e 0xb6418987ed01da 0x240038005004e))) (q (q (w 0x18442980f9004a 0x154c42b82e501c6 0x142e687ab1516 0x20622e6c009000e) (w 0x219c1f586bb0bce 0x1c55087e90b2e 0x130a3a3c009000a 0x275c500875d87a2)) (q (w 0x642e385c308f6 0x20ea23dc845107a 0x1fa42e3847b0e8e 0x21bc26487031542) (w 0xa6c0ca819710f6 0xe7c1ce8297053e 0xc4c1a287e50fda 0x21fc16c82db0622)))) (q (q (q (w 0xcc43d588270d52 0x1e543c987991496 0x1401385cd0f22 0x3e40128009000e) (w 0x1f7a264c06110a6 0x9c26483670e0a 0x940048007000a 0x184429885701f2)) (q (w 0x1fb407682e88993 0x9401387048b9b 0xd9453a474781f2 0x1e4452584c28fb3) (w 0x218c42f83cf05ca 0x1f64437850d0a2e 0x215c0a2886701da 0xc4c3f684c90d6e))) (q (q (w 0x3e4012802705b2 0x14003806110a6 0xe5c42f47d98012 0x132442b886f0a2e) (w 0xc4c3f683110fca 0x3e4012802705b2 0x1f643f4806110a6 0x1f660048005000e)) (q (w 0x1c3ec8145107d 0x30b23ecc009000a 0x9401382db06b2 0x184423c85301f2) (w 0xb923ecc7d91106 0xd1442b80ed0f4e 0xa7c18987ed05b6 0xc443f287d9002e))))) (q (q (q (q (w 0x3e4012802705b2 0x1c002806110a6 0x30ec41f47a78012 0x1c00284c90f4e) (w 0x1d1c3ef47a78012 0x143d387d986ce 0x214c42b8009000e 0x1f6442947a780c2)) (q (w 0x1c002885700c2 0x19fc20c47d98012 0x218c42f83cf15be 0x46c41f84f709fe) (w 0x213c18787ed01da 0xb941ce839f053e 0x2a5442a89ed0a16 0x2074411881b104e))) (q (q (w 0xb6416d86b1068a 0x214c07c8025004e 0x1f6442b84c900c2 0x1c00287a7105a) (w 0x305233fc86f0012 0x214c07c8025004e 0x20b2508c06111a3 0x1c00287a70e26)) (q (w 0x143c4254a7f8012 0x2a86264819710de 0x81418e850f10dd 0x1e9c26482730542) (w 0x18442982d90cfe 0x1e0c07c8025004e 0x211400c8aa11402 0x27b43ec82e2863b)))) (q (q (q (w 0x1e9c41686ab1036 0x215c0048007000a 0x29fc18e883a8a1f 0x209c285839f073a) (w 0x284428787d90d56 0x1c00287a7105a 0x46c172431d8012 0x213c16c830f0fda)) (q (w 0xf3422d84190412 0x94013850f063a 0x2154030885301f2 0xe7c40d89ed1046) (w 0x142c508839d04a2 0x1e9c41686ab104e 0x215c0048007000a 0x9342db411b8fb2))) (q (q (w 0x142c1ce881d152a 0x46c3ec86ab104e 0x143d3882d1422 0xc723c1c009000e) (w 0x2a5408d87831602 0x1e9c41686ab103a 0x46e0048007000a 0x8c01385eb0449)) (q (w 0x9c2898b02863b 0x18442980f9004a 0x1f923c1c7a70992 0x143c0ea831d11c2) (w 0x207454a867f10f6 0x142c508839d052a 0x1e9c41686ab104e 0x1c08d88190fb2)))))))) (q (q (q (q (q (q (q (w 0x2332287c009000a 0x142c40e8a4b0fb2 0x1e9c41686ab104e 0x23860048007000a) (w 0x3cc4258507107d 0x1426482e501ca 0x1f6442b8009000e 0x29fe27f886e81cb)) (q (w 0x75c5cf4aa18992 0x221417484d708f2 0x20f400c80ed032a 0x2ace3ec8857108a) (w 0x2acc425851910dd 0x1e0c14b886311c2 0x21b440e8a4b0fca 0x3941ce850f04a2))) (q (q (w 0x2a84433881b13da 0x28441cf811b1032 0x132435588270a16 0x1c00287a7105a) (w 0x1732072c7d90012 0xc7411581d5061e 0x2a8443380e50bd6 0xe7414a811b1032)) (q (w 0x209c4f6850b1422 0x8c01386ab1036 0x1f6442b806110a6 0x1e9c416867f10f6) (w 0x1860048007000a 0x39613c82730739 0x216c1a3812b15e1 0x40c18f411b86fe)))) (q (q (q (w 0x18407c82f90602 0x4ac1b2811a8257 0x1f94352806103aa 0x2a6c0048007000a) (w 0xb0c413850b103a 0x9ce0ff83008237 0xe1c04584e310dd 0x219a13cc061070a)) (q (w 0xa340ff431d89ae 0xe7428587d68993 0x173604c85a48a1f 0x19fe1c283870115) (w 0x2a623c1c37f0ddd 0x1baa3d3c1030a06 0xab23ebc6ef0d1a 0x124430647d98506))) (q (q (w 0x238616c885290af 0x7d440b87d90445 0xf84201831c9423 0x3e417e85d901c6) (w 0x22641d0431d80c2 0x94011836505ee 0x140c27843a180c2 0x3e417d48998206)) (q (w 0x178c5f64a9980c2 0x18401180271543 0x22f607c88bc9567 0x75443383eb1825) (w 0xbec17c80e30206 0x1baa571c06101f2 0xdfc3ef4aef8de6 0x2fe455588829603))))) (q (q (q (q (w 0x213c55987e907d6 0x29e452980170faa 0x1f3c3e98a0d0c0e 0x219c06583cf098e) (w 0x145c28087ed10be 0x1bfc35f86bd0a36 0x1445e880d10de 0x18407c8009000e)) (q (w 0x28423eac7a110c6 0x3e40328023004e 0x64c5924a0d80c2 0xd1c5f1839f1096) (w 0x2aa4441837f10b6 0x1f6411181d505ee 0x94011802706ca 0x208c198806100ca))) (q (q (w 0x28343f488270a16 0x2400280070cf2 0x22c2c088b48fb3 0x1bbc2aa818f05da) (w 0x170c55486331106 0x18400281d503e2 0x17bc3ec8a9905f2 0x18407c8a0d0fd2)) (q (w 0x208c19887a110c6 0x20b4358881b10da 0x2400380050faa 0x198c18e42ed8cf2) (w 0xbe41be837b0116 0x20a43ef81d50b4e 0xa7c03e8b5b041a 0xbb43f285f1038a)))) (q (q (q (w 0x2a5403080f90cf2 0x208c53c881d1536 0x20b4358881b10da 0x2400380050faa) (w 0x7040658b9a85db 0x211441e80190596 0xf440e0c3c9038a 0x20642ee87e90b72)) (q (w 0x1c00281c515ca 0x292c263431d8012 0x1041f284148fb3 0x2804573872113fa) (w 0xf96422883d0032 0x10644fe871f0081 0x3341f2845b078a 0x6fc3ec80c50196))) (q (q (w 0xf3c2da89dd04aa 0x17ac2ef885f0fd2 0xbb443d831d109e 0x1e84431883d0032) (w 0x207454d8a4b152a 0x1ac4411885514f2 0x1c00287d5105a 0x3e401288e10012)) (q (w 0x3fc0454041804e 0x217c5ef87ec84ab 0x1c002855d0206 0x1352176c0610012) (w 0x38c17688670ab2 0xbb429e87c685db 0xbb60048007000a 0xe740458295168d)))))) (q (q (q (q (q (w 0xbec1b2837d06f6 0x10403080f905da 0x206c436881d1496 0x20b435588270a16) (w 0x1c043d088630faa 0x243a3880d10de 0x278a176c007000a 0x10bc0ea87e907c2)) (q (w 0x213c252822703ea 0x185c56f87171032 0xa4011802705da 0x207454a804100c2) (w 0x218c3ea882d0d56 0x1d1c406886f0f42 0xbb600380050012 0x1ba4375818f161d))) (q (q (w 0x220c1bf86f305f6 0xd1403080f905da 0x217c1e78bce85db 0x2ad218ec495094a) (w 0x3e426b89e301c6 0x129443743c580c2 0xf960148023085e 0x7f41fd837d0115)) (q (w 0x38c43982fb05fa 0xf941f084d7078a 0x21b4020806101f2 0x1f5441686ab1036) (w 0xf960048007000a 0x7d43f483eb0789 0x217c572884f044e 0x206c54a886d07ca)))) (q (q (q (w 0x18401186ab103a 0x1f5441687a110c6 0x94169880d0082 0x14004802701f2) (w 0x2b8a1f2c2ed000e 0x32c162884b0742 0x1fa414a89dd0fb2 0x213c11381f50456)) (q (w 0x209c54a850b15ca 0x9c1e786b1103a 0x1e8443180610046 0x1c00287d5105a) (w 0x22a1d0c0410012 0x1066030837d06f6 0xe8440c855d10dd 0xb4c40683e5107e))) (q (q (w 0x1c002802705da 0x10407c80250012 0x1aac57c83c485a7 0xfe41fd88670fd2) (w 0x8c24f842f07c2 0x143ea882d0052 0xbb60208009000e 0xe721f2c67f00c1)) (q (w 0x213c285822b052a 0xd943558b85104e 0x1f544168023004e 0x22f440683470082) (w 0x216c00380050012 0x7c412a884a893f 0x2d6c164884f0196 0xbec17c881d1536))))) (q (q (q (q (w 0x2064176849f0d62 0x218c03080f90742 0xd1c3ea882d0f42 0x1400488bd101a) (w 0x956169885b000e 0xfec17d8419093d 0x2aac26b887301c6 0x21b403080f907c2)) (q (w 0x1ac441183311036 0x1f544168255002e 0xb4e0048007000a 0x18ec4148ab710e5) (w 0x1a245b786190c66 0x1c002842f092a 0xa7c01480230012 0x2aac446883e85db))) (q (q (w 0xcc417683e105a6 0x1f9435888230ff6 0x10412a80171896 0x1c00287d5105a) (w 0x7544f142d38012 0xff41f287e905f2 0x1c00283e107f2 0xbb603080f90012)) (q (w 0xbb424fca7f0861 0x90a176c0290046 0x11fc377861106fe 0x19400380890906) (w 0x168c374406580c2 0x20a403283e50952 0x2dbc30b86190c66 0x10bc21884950d12)))) (q (q (q (w 0xa7c014802300ce 0x240038005002e 0xbec1fd83e480cb 0x135c1e280e310e6) (w 0xbb4433806507c2 0x18407c82d31106 0x208c3fd881b10da 0x95462587e50d62)) (q (w 0x143ea882d0082 0x2382020c009000e 0x9c020885f0742 0x16e2012c0f9004a) (w 0x39c4ec40278786 0x42c180404181d6 0x214085827280cb 0x95603080f9000e))) (q (q (w 0x1c0958aff03fd 0xb32095c5bd01f2 0x1fb443180cb072a 0x714095830d0b2e) (w 0x9403080f90586 0x2400380050fca 0x1fb457088628257 0x1ac443f830d0b2e)) (q (w 0x1e2c54d8a59103a 0x1843a3880d0256 0x53c0048007004a 0x1403185bd04aa) (w 0x4ac1bf8c208257 0x2400387c700c2 0x13dc437412b800a 0x4ac5c141ff8822))))))) (q (q (q (q (q (q (w 0x2400380050f8e 0x9561a388d08257 0xf841798b070b81 0x1842bc84eb09de) (w 0xcc461b8273896a 0x206428280250f12 0x9542cb88631086 0x21fc0048005000e)) (q (w 0x2d6c54d881d0d62 0x167c37542cd90b6 0x217c01f89e705e6 0x15e4139886f09fe) (w 0x208c1988855096a 0x1fb435381ff10c6 0x214c183882d060a 0x1843f2812b059a))) (q (q (w 0x240038005004a 0x7fe42d86c91106 0x1841bf857908e9 0x2972139c12b03fe) (w 0x11740e042cd838a 0xb4e2dc8ae50383 0xfc43d859b1031 0x1d243fe81211556)) (q (w 0x32c07183e1059a 0x140443184ef09d6 0x1f94406831f0b2e 0x2400280070fda) (w 0xbb43a381fe85db 0x220c43785650f4e 0x18409584b504e6 0xc74608412b804a)))) (q (q (q (w 0x17320ffc0290046 0x1ad420488c5010e 0x8c0048435085a 0x27aa139c0630052) (w 0x18cc31d88830ad2 0xa7c13984950d0e 0x219c2de81ff002e 0x1ef4012831f0256)) (q (w 0x1fb406582cd1022 0x1c00287e5101a 0xf3c5e041ff8012 0x145c0ff42ed87d6) (w 0xb343de82ed1032 0x94406831f0196 0x1fb409588670fca 0x7fe0048005000e))) (q (q (w 0x16d422b85f90875 0x275c1e483ad0f3a 0x3ac07381dd16ee 0x6426b89e30b82) (w 0x2a544128845107a 0x206c4368a31103a 0x1f9435388230662 0x219c0048007000a)) (q (w 0x6402042ed8256 0x1312020c845107a 0x644ec83958182 0x7740ec8845107a) (w 0x48c10483a28743 0x13541d0819502fa 0x292c0ee81d90082 0x142c4128a91103a))))) (q (q (q (q (w 0x1a9c40d886d104e 0x2400380050fca 0x766176812b10ce 0xe7c37782551601) (w 0x6542af817d1106 0x1840048007000a 0x2e8c2dc42098aaa 0x6414d82970416)) (q (w 0x2762105c845107a 0xe8c106827d0376 0x48c06480c10416 0x211441e8019023e) (w 0x2400380050fca 0x83214bc12b10ce 0x21ea14dc29b0386 0x192c31f88830632))) (q (q (w 0x82414b819708f6 0x292c54a84d50aaa 0x142c4128a91103a 0x206c4368a31104e) (w 0xcc42e1863305da 0x76414d812b10ce 0x208c53c85270fda 0x7fc183882d0d4e)) (q (w 0x143f2802500c2 0xc620cbc009000e 0x18fc441887b0ad2 0x1a5a104c6330c96) (w 0xa7c43d831d0e02 0x16dc1068617052a 0x65c10480410376 0xbb40ec85c30c66)))) (q (q (q (w 0x2a5453c88550662 0x20b4353881d1046 0x1843f681ff060e 0x1c00287e5004a) (w 0x4ac43385270012 0x2a6c53c82d28083 0x71440e8823152a 0x20b440686a70e2e)) (q (w 0x218c020830d060a 0x1f9401280610a76 0x1060048007000a 0x16e44ee8a9b0381) (w 0x1a9c38b81c5103a 0xc34182882d101a 0x143f2802500c2 0x13520cbc009000e))) (q (q (w 0x46410581c18ab6 0x326064820f041a 0x2dda075c0eb0381 0x211441e8019072a) (w 0xcc4518881d1496 0x1c00287e51046 0x206c43680eb0012 0x46609588670d4e)) (q (w 0x28c408c80c90989 0x206c525833110da 0x219c353881d1046 0xf240cb87ed0256) (w 0x1c00287e50b72 0x39c26b40c98012 0x8343438b770b7e 0x204414f8a3101d6)))))) (q (q (q (q (q (w 0xb3400b87db0ffa 0x9cc0658495094a 0x21fc1838517101a 0x27741e488190192) (w 0x211441e80190b72 0x1f942de802500c2 0x65c3f6812b10ce 0x3260048005000e)) (q (w 0x1f9406481c50dd9 0x3260048007000a 0x20343f680cb0599 0x1ac443f8307061a) (w 0x143b78a791046 0x940308009000e 0x203457087ec8233 0x1ac443f8307061a))) (q (q (w 0x1fdc3038a591046 0x9403081190192 0x2400380050fca 0x3242a3883a8193) (w 0x1c00280410f8e 0x13d2020c86f0012 0x39c19540c9880e 0x2b9c50089fd0e42)) (q (w 0x66422883d0032 0x20b418488b10fd9 0x104181880d0616 0x240038061004a) (w 0xff424f4041800a 0x206400c85e5107e 0x1f641e883cf0792 0x2a6c16584bf037e)))) (q (q (q (w 0x8c0048007000a 0x6642780cb0052 0x184012830b0aa5 0x39e0048007000a) (w 0x20744128a910031 0x104439884f01ce 0x18cc0ea8ba68033 0x1f4343820d1052)) (q (w 0x240038005053e 0x4660e2804110e6 0x4ae1e78a5515c9 0x640e28a5115c1) (w 0x46400b40198196 0x178421a8495094a 0x4ac43788190a2e 0x207407387e5063e))) (q (q (w 0x2a6c30387fb14f2 0x1400c81bd0f12 0xa40118009000e 0x4540208873004a) (w 0x20ea00cc0cb0586 0x2400380190f42 0x193c3064019800a 0x1ba2011c87b0c46)) (q (w 0x1bcc37440298dea 0x21cc32b827901cf 0x2c141ce41198082 0x1bd400b829f0f5a) (w 0x142c41187fb0232 0xc0c3f286b1104e 0x1c0028307105a 0x1d1c42d82550012))))) (q (q (q (q (w 0x18400c885310de 0x1d1c42d8c37004a 0x211a0cbc01910a6 0x30fc1ce41bd8032) (w 0x1bd400b829f0c32 0x65c0de88830232 0x1d1c42d825510de 0x1f9435888270a16)) (q (w 0x214c1838303105a 0x2400380050032 0x1840208873004a 0x38c2aa84d88033) (w 0xc0443386ef07c2 0x46c2d386610bb2 0x1f4106882903aa 0x10443980f9053e))) (q (q (w 0x21b44118a79152a 0x2bc43ef837f1036 0x20b4358881d1536 0xc243f281c5061a) (w 0x644258305101a 0x240038061004a 0x1bcc53a4119800a 0x21cc1bf811910f6)) (q (w 0x2a6c57887df0082 0xc3441686b1103a 0x203418487e5038a 0x9400c884b060a) (w 0x14004800700c2 0xc144fc880c8233 0x1f94358881d1536 0x212c186882d0612)))) (q (q (q (w 0x1c03080250032 0x8a08dc0050012 0xc040ea820d053e 0x53c04380ff0896) (w 0x18c033811b067a 0x169c4118a7901f2 0x2bc43ef804110e6 0x20b4358881d1536)) (q (w 0xc243f281c5061a 0x644258305101a 0x240038061004a 0xd145124023800a) (w 0x1f7c07c8149067a 0xc1440681c515e2 0x1f94358881d1536 0x94186882d0612))) (q (q (w 0x212c0048005000e 0x87a031c0610032 0x22a033c5a70cca 0x185c5a2806700c6) (w 0x10443980231426 0x2a6c57887df152a 0xc3441686b1103a 0x203418487e5038a)) (q (w 0x9400c884b060a 0x14004800700c2 0x121c62385f48047 0x198c2ec85d307f6) (w 0x169c01182f10832 0x2bc43ef804110e6 0x20b4358881d1536 0xc243f281c5061a))))))))) (q (q (q (q (q (q (q (q (w 0x644258305101a 0x240038061004a 0x4644418877000a 0x1e065812a800b) (w 0x1aea004c51716c9 0xb2a00cc5e70a2e 0x6ec4fb4023837e 0x11e426a40258386)) (q (w 0xf244fa404189ae 0xdd436e406187a2 0x1b243ef40638abe 0xb6c18881ce8117) (w 0x1b3c3ef40f985ae 0x1f1c07c82b10233 0xd843158a0702d2 0x46e00287b313be))) (q (q (w 0x1ecc3158a071871 0x1fa2095c0050fbe 0x65e319863b112a 0x2062095c2b10255) (w 0x874261842f079e 0x12a416b82db039e 0x1fc40b4883b07ba 0x20c40e8a4b0aa2)) (q (w 0x18ac311803b006a 0x1ecc4ef83610c52 0x4ae35880050256 0x6ee2d386610bb1) (w 0x46e08d812b1059 0x90a095c005032d 0x151c417419784ba 0x70661a84c4837b)))) (q (q (q (w 0x70e0b58161067d 0x1cf20ecc00513bd 0x1403741ff800a 0x8260028a0680df) (w 0x2b1a105c0051525 0x14567421f800a 0x9ce002832c84ab 0x1fc213cc0050c49)) (q (w 0x144004297800a 0xbb6002889485a7 0x23d201dc0050075 0x1401c42f1800a) (w 0x20e00280828073 0x1fa01bc005006d 0x14040407f800a 0xc6600289d08103))) (q (q (w 0x2cea18ec0051711 0x145f5431f800a 0xcb60028bdc8657 0x27821cac005181d) (w 0xa742e24005800a 0x25144358934853b 0xe8648c89411266 0xbe417e818d021d)) (q (w 0x2c3f6410f8d42 0xeb6464800d001e 0x43205ac0b51169 0xf0e3838a39031e) (w 0x34005800f1061 0x7cc2e943c591aa 0x82c1ad86d887cb 0x1ba1fdc54d052e))))) (q (q (q (q (w 0x1a0a208c46d02d6 0x106614f86a91482 0x10d615e82bf1061 0x1ba21dc399101d) (w 0xbea1abc35506ae 0x2a8a22bc2fd0992 0x2b4c5ad447586b2 0xed4306447b838a)) (q (w 0x23a2204c4090772 0x1d342e9447f8d8e 0x12561d983da8907 0xf7224fc86d15b5) (w 0x52c1a044c98766 0xc0410c82fa89b3 0x13de128839c8433 0x9ca2a9c3b9080d))) (q (q (w 0x1c522aec2d90152 0x27b450445978c32 0x168e1b88a088b37 0x16fe239847d0d01) (w 0x21722e6c05b0fd5 0x11f45d245f9807e 0xe643f585628c4b 0x19fe25d86a28c53)) (q (w 0x2eaa376ca1d0721 0x33e067819902ea 0x1a8a14ec2990539 0xed4203471f8972) (w 0x20143cc85988e43 0x2b9a39ec1df0b86 0xadc52f47478c3e 0x1d361578bf68e93)))) (q (q (q (w 0x148a3d0c1c51081 0x29bc17347a787a2 0x10ee21d864c8f67 0xb9a326c1a50b6d) (w 0xac435147978f2e 0x1f5625a8a3c8f8f 0xd4a3ecc2410c1d 0x6b40e74353892e)) (q (w 0x1fae0ea8a66892f 0x1fb6129824f0419 0x1fc606c830f05b1 0x9cc2ae801108ad) (w 0xc1417e4801855e 0x1aea407c2af0206 0x3418e44dd89ba 0x1fd602e87f4863b))) (q (q (w 0x2c007800d05d9 0x20f6432881180ba 0x34005800f0fd1 0x169c5f8484580ba) (w 0x212e0588bf2908f 0x1c820cbc1ad032d 0xadc5fe4721890e 0x7e62d581f8909f)) (q (w 0x2df2429c4911571 0xc45bb485b90e2 0x217e01989d890bb 0x92030c01f00c1) (w 0x2243384025803e 0xaec44e466f8cde 0x218e30c8c008ce3 0xf1401c80370601)))))) (q (q (q (q (q (w 0x160c5aa800d0016 0x17418e486580ba 0x14d2433c28f063b 0x11941ee486f831a) (w 0x2822218c4310866 0x285c3c848719436 0x19ca439c0cb1412 0x19a437448778522)) (q (w 0x21fe33386e690f7 0xe1443d48838b02 0x2d6c54e8bc690f7 0x22560238130911b) (w 0xcaa44ec1f105f1 0x532458c05d0016 0x6341c448b58162 0x23160e2891c917b))) (q (q (w 0x101241cc3cf1071 0x191439e48c98892 0xa96152869691a3 0x72246ac65d0dcd) (w 0x5da470c1df03c2 0x290a47ac387070a 0x1b3c49a49d19462 0x277e365894293b3)) (q (w 0x25224f0c3f909d5 0x61c45a49e78d8e 0x27d633686ee916b 0x27de15f82bd1019) (w 0x28ba4fcc1090601 0xed42254a078bca 0x5a416b4487890e 0x283602e8359063e)))) (q (q (q (w 0x15042a18395063d 0x1b3c4d34a1180ba 0x15344d04a1792de 0x1743678a11063e) (w 0x16bc14482429437 0x28be1b38a428487 0x90c3084a3d9462 0xa5c4d042438c1a)) (q (w 0x28443678a1b06be 0x3c3ef4a1b80ba 0x294602e800d0016 0xd641af829712d1) (w 0x294e02e8a1b0db2 0x294c0ec854d12d1 0x245250dc05d1436 0x1ab44ae899d1412))) (q (q (w 0x181c41187ef13da 0x2c007811a94ab 0x29542db411b80ba 0x185c1c1811b1106) (w 0x1b1c4e44a5586ca 0xc3c52a87151352 0x6dc0e780f90606 0xd0416d82890482)) (q (w 0x286c1588a0d162e 0x764315816102d2 0x284452986170dae 0xdc436e4a0d80ba) (w 0x15142a4806e9437 0x2f2426b454580ba 0x8341c982c68a93 0x27b43bb878d05c6))))) (q (q (q (q (w 0x7142dc87ef0ff2 0x6443134a5383be 0x29560b088b48c4f 0x297625a85390faa) (w 0x21bc2e94a678916 0x21be02e82fd0baa 0x29be02e800f175d 0x13ac27a85070219)) (q (w 0x1740ec860e94ff 0x6441c28bb09527 0x17437486e7154e 0xd5e02e83569533) (w 0x13ac27984b90219 0x2ccc37383830a6a 0xb92551c05d0ade 0xaaa559cb0d0666))) (q (q (w 0xb4a155c5a508ce 0x219c18042d380ba 0x15fc58f4ab58dd2 0x2eb255bc05d0afa) (w 0xb6a55cc05d001e 0xe5436c8ac784d2 0xc245b84acf80ba 0x2b8e0af814e95a7)) (q (w 0x2b9625684fd0999 0x175a57cc6230c21 0x2c007800d0076 0x285257fc05d063a) (w 0x2c061a0833b0312 0x7fa0ecc05d03b1 0x17403741ff80ba 0x14d602e853480df)))) (q (q (q (w 0x122025c05d0095 0x1743f1404980ba 0x82602e82088fc7 0x87a105c05d0415) (w 0x17412a421f80ba 0x9e602e827884ab 0x2d5214bc05d052d 0x1740074b0380ba)) (q (w 0x2e02e800a801f 0xc62006c05d0019 0x17418f431980ba 0xcae02e832a863f) (w 0xe52196c05d0659 0x174002439580ba 0xfee02e83fa800b 0x29ba02ec05d0821))) (q (q (w 0x1834309828b0ca6 0x16b42d787e48823 0x94c1e544118822 0x95e12b84f684a7) (w 0xb4a1e5c70107f5 0x13de12a83fb86b6 0x194e1ae835b00dd 0x2c1e1a08189029d)) (q (w 0xe7a586c66d0dd1 0x8f40064b0f8326 0x18b63168394847b 0xe5258fc38513e9) (w 0x18b4590c6d90a9e 0x1b2c4b3462d84aa 0x1bd45994b258d9a 0x2ce61ad8b389677))))))) (q (q (q (q (q (q (w 0x1225a2c4fb0e49 0xb1a5a4c30d0616 0x17ca54ec39d153a 0x2aee55d8abd0a3a) (w 0x98458080b90681 0x2e61ad86a10db2 0x1a3e348868f04d9 0x82a348c1f505f9)) (q (w 0x1b5e36b82d701ae 0x2cfc374865d1161 0x2c0c25b84f4969f 0x19ac33688b096ab) (w 0x175e2f285d696eb 0x9cc06f8069039d 0x16ac2d48036839f 0xabc181889c84e7))) (q (q (w 0x89c13182ac913b 0x1a7427a42ad8452 0x2dde57f88110b96 0x1a4615783030d21) (w 0x3c005800d107d 0x343358b4a907f 0xea5bec1fb0b56 0x2e0e20084030016)) (q (w 0x2e161578303102d 0x22c23b2c7650e51 0x13d25c4c6650cc6 0x325c5c1090972) (w 0x2e6e24881910522 0x2e8e005800f1055 0x17625d2c10904e5 0xe1c0324bad8802)))) (q (q (q (w 0x9cc5d6803680cb 0x19418089f916ea 0x2e2c2c0800a80cb 0x2dd60858b74975f) (w 0xc025d8c4010075 0x2d52082c387020a 0x2eba1ffc00f07fe 0x12625d7cb8b0b06)) (q (w 0xfdc4e54bc18ae6 0x7c417f49cb8bca 0x133445080dc9793 0xe141c3800e81bb) (w 0x2f560f88300979f 0x39a27cc4f913c1 0xae403f40e78cbe 0x5c5438bc693c3))) (q (q (w 0x29445be800b0fca 0xdfc1c2838711ea 0x2a9c3758bcf06ca 0xcae1958b76950f) (w 0x16a41ff82f70bb1 0x2df45c1832b0106 0xcae1c283870dc2 0x2d5435080390601)) (q (w 0x2dd440a8bb109ea 0xcae19586ef13ea 0xaec37785cf13f1 0xe1c5c143ff9716) (w 0x445c583ff070a 0x1b9c32b8a8687ff 0x1f2195c3ff0656 0x20a4358881d152a))))) (q (q (q (q (w 0x2df40bb8a6f002e 0x19b432b86611606 0xffe19585810b06 0xe1447a8b9914a1) (w 0xffc3748a9906fe 0xffe19585810b06 0xaec00583851569 0x16042c183ff0212)) (q (w 0x7f44fc43ff8656 0x7e22e7c2bb0016 0x7f4180806509d2 0xae45d885d880cb) (w 0x173c0fe80650d3e 0x2042032c5830b02 0x1b7c03288650d3e 0x160c2c083ff0dc6))) (q (q (w 0x18645ff40658656 0x9cc3ea407d80fa 0xff42eb432b8bb2 0x173e06c8ae487ff) (w 0x22c21bcc7a306f1 0x13ac27784030202 0xb760e682dc8baf 0x36423482d3072a)) (q (w 0x198437745cf8b9e 0x1c1615887048f47 0x21961af862f0db1 0x15b44fcc00d1745) (w 0xa341c84a878ae2 0x20ec5f183ac9533 0x18dc42387e895cb 0x37a095c12b0c76)))) (q (q (q (w 0x211e16a82db061e 0x26da581c6451635 0x24c25aac9bd0d8a 0x1e864a489c90f42) (w 0x2dde4a181c51255 0x2e0e214841b09d5 0x4c4099816301c1 0x58e0ae814c8267)) (q (w 0x2e2e1c383850019 0x2e6614882890c1d 0x262449086370e79 0x2e8e4c5894f131a) (w 0x2f761c083830019 0x2f7e213846507bd 0x2fae25d84bd0101 0x270a0b1c0ab02c5))) (q (q (w 0x25b24e1c9730d9a 0x270e4e186c90d8a 0x109e21384650139 0x24d2232c30f05ad) (w 0xabc16c48c5918a 0x2fc6044838897db 0x2fce4b886c91391 0x13d427585091095)) (q (w 0xa4411a824297ef 0x2fe61ab82da8487 0x2ff60b081890299 0x208c35384c3131d) (w 0x1fde3fb860714b2 0x2f3c36c839511b9 0x5400986e30afa 0x2ff429c89c30976)))))) (q (q (q (q (q (w 0x12ac26480130976 0x14e246ec46915a2 0x117e043818908be 0x20a5ffcbfd0a71) (w 0xc5a600c2b90576 0x14fc46e4c0f825e 0x304645a853891bb 0x12ac00984bb17fd)) (q (w 0x2ec03f4c1595a2 0x305629f8c148177 0x8e400685af1699 0x54429800e969b) (w 0x14fc23484ab0992 0x305429682430322 0x1244007485391ba 0x2fb61828bec91bb))) (q (q (w 0x2e7460ac52312c5 0xa443734c1997e6 0x5a40b582da9837 0x30865ce8972983b) (w 0x2ffe009844917fd 0x1a8c2c482b500fd 0x2ffe25d8bfe9847 0x14b430684910ced)) (q (w 0x309e0c688b0984b 0x2fe2614c5231075 0x15e45a04bf98562 0x30b629f84aa9683) (w 0x2ee34f85af0175 0xbc20e8c2bd03a1 0x30be35182bf057a 0x124a22fc19108bd)))) (q (q (q (w 0xe0c007857d0cba 0x124c0074c318702 0x26ec468895c986b 0x21044e489c1125e) (w 0xa0c1bd826d036e 0x20841c848d18512 0xd6c61884bb11a2 0xec425d83bf08be)) (q (w 0x2f7c61683b3075e 0x11a41ef85eb0bba 0x184a1d7c8530412 0x8241d788d18476) (w 0x30b41d983b110a6 0xcd435143af8a7e 0x15f400743358a72 0x1d9c4e24c318702))) (q (q (w 0x30de3fb85231382 0x30dc4c687671315 0x30de1df87678fee 0x64446e43af875e) (w 0x2e644e983370a72 0xecc1d884bb0c26 0xcdc29f83ae866f 0x9b21d7c853185a)) (q (w 0x74246ec2890506 0x30c419a41d18562 0x74435143358976 0x20841ad839111ba) (w 0x17b425d83350412 0xec41d7846907be 0xcdc25d845f0766 0xcd629f8853185a))))) (q (q (q (q (w 0xcde4dc8645137d 0xcdc31d8637136d 0xebe005814c866f 0x4c21d8c8c50b71) (w 0x35609a80d514c2 0x1a8c08485af006d 0x1cf41e2445f89e2 0x16bc11c86128c8b)) (q (w 0x13c405482f08473 0x29861b8894a90a7 0xb52618c6c912d1 0x7cc2ec4c39839a) (w 0xaec4f041f38cda 0x51e0a3807e93c3 0x25aa61dc6690469 0x1b244b74c3f8d92))) (q (q (w 0x184a61fcc3f0c76 0x2702621c60d0516 0x1b344894c458d9a 0x31261b38328988f) (w 0xbb2625c0a9006d 0x25c2176c81103f2 0xd9c4a74c4d988a 0x314e1b3895a98a3)) (q (w 0x187c3b2c7650391 0x314262ac8410b6a 0x207439f83290a46 0x1e7a62bc9690d4e) (w 0xd9c1948a090f26 0x25c44ce891512ba 0x2b6c4ba479f98ae 0xc0262bc9891306)))) (q (q (q (w 0x255a0fbc6a103ee 0x243a62cc94d15b6 0x27964c3893f13ca 0x94634382510d01) (w 0x31264b48c4912a9 0x25a462dc6cd135d 0xc740fb803898bb 0x24420fbc6a10602)) (q (w 0xb5262fc997110a 0x215a630c2af0606 0x12d45344857888e 0x2e5e5cb897294d3) (w 0x101a631c0b1006d 0x22c417f4c65891a 0x77c20f4c67863a 0x31ae20384f298d3))) (q (q (w 0xb6c16a831301bd 0x31be0e28a6498db 0x25644db886b1255 0x31ce31d873c98e3) (w 0x25a2460c0891181 0x18dc4b64c75973a 0x1834621867698ef 0x31ee31a87ac98f3)) (q (w 0x254263ec2410685 0x8541494c7f98b2 0x2524529895e842b 0xafc35142939262) (w 0x320e1b889589903 0x1b144a186031255 0x180e354881d152a 0x2b1263ec2bd18f9)))))))) (q (q (q (q (q (q (w 0x14dc3c74ac5857a 0x1bfc05745378d3e 0x8cc10a826c8f1f 0x7460e8833a842b) (w 0x1a3a1abc3570675 0x71449041d183a2 0x15ac007468f9272 0x8ec10445678ace)) (q (w 0x22e645c86d88ad7 0x30622cdc59b0f9d 0x14fc2b58c19877e 0x310c2b3800f0afe) (w 0xecc29689fb10ae 0x294c4ae4567985a 0x180c4dd892f128e 0x301458b82b70f42))) (q (q (w 0x17742f589c306b6 0xa922b5c3bf07be 0x1bcc213800f0cbe 0x824616857d0afe) (w 0xcd42b542a58a7a 0x14fc2b3852f08d2 0x962152c2a50412 0x159c61b425986b6)) (q (w 0x295a152c53f054a 0x14fc1ef4427807e 0x159e15284690bce 0x1b142b5cb7714c9) (w 0x180e5aa82931746 0x270c6028a83056e 0xf7c2f685e1184a 0x14fc61688c10766)))) (q (q (q (w 0xcd41df82090a7a 0x159c152852f08d2 0x263463789448767 0x1f449c47a1925a) (w 0x15aa42bc9211316 0x1f4c30383b10d9a 0x17b43d088570986 0x18cc61689fb07be)) (q (w 0x1b64374835b04be 0x82429f86f1000a 0x11a419a83bf0766 0xf7a002c567054a) (w 0x8221d8c53f08d2 0x22c463c89c304b2 0x106c2f084f10992 0x15ec29f83b10852))) (q (q (w 0x159c00285790aee 0x14b42958469066a 0xf7a002c2a50a5e 0x17841ef42598bce) (w 0x8ce1198c34854b 0x2fe4158825d06ad 0x24840ef894e86af 0x2ae40068c288763)) (q (w 0x2714291898c8767 0x14ae1b58b968837 0x60604381810555 0x5340438c791385) (w 0x1a3411981d08acf 0x2f1419a85eb0db2 0x8241ad83df17be 0x12ec00285390292))))) (q (q (q (q (w 0x14fc568846907ba 0x3c151821483a3 0x7442f8866f0926 0xcd41ad88d10292) (w 0x8245ef84c9178a 0xf7425d80050a72 0x74629f8ad108d2 0x270c4fd825f1171)) (q (w 0xf740e882090992 0x85629f8ad108d2 0x21c10a8c790ecd 0x13241df81d1029a) (w 0x1429c85430026 0x2b4423483dd0976 0x1f5c3b341d18a7e 0x148c4c4421591a2))) (q (q (w 0x207452589e48467 0x2e1c4b8456b8d4e 0x15ac4c78947122a 0x1e7a2b5c0e1025e) (w 0x6945ec8c550696 0xbd43fd85b90c3a 0x8cc4118aad0b6a 0x1fdc3198c150d52)) (q (w 0x166c26142338836 0x267448a897106ce 0xc3c119898f12ba 0xb0c63082030446) (w 0x96c12e82050ad6 0x274c4fd822d04be 0x5fc3eb85f10ece 0x85445a814d010a)))) (q (q (q (w 0xcd41df81d11682 0x10ac21484c9178a 0x150c00a801307be 0x14e409b82090a7a) (w 0x11a41ee84bb000a 0x180a0e8c53f15a2 0x234441086a30562 0x2b4410484c9077e)) (q (w 0x12ec0e882590bda 0x14fc23483df07ba 0x150c00984c90ace 0x12ec12c8ad10a72) (w 0x1429f846907ba 0xcd40e88a0b03a2 0x17743b341d1800a 0x2b4426483df11a2))) (q (q (w 0x8240e88469077e 0x14fc29e8c190a7e 0x1f5c29f8766842b 0xcd41df82150f46) (w 0xa92002c1d1000a 0x11a40e880050a7e 0x20b45d987e4800b 0x3220e8c8310fd2)) (q (w 0x13d2064c00f1162 0x2e6459642158e42 0x96615b84348467 0xef212dc00b1571) (w 0xa3c33b42a587ea 0xf7615f84d8866b 0x3220dc6c5135d 0x2352214c37d06f6)))))) (q (q (q (q (w 0x2ecc537442b8afa 0x10d61e288451572 0x11a627a842109dd 0x13b207dc0fb006d) (w 0x132625a856509fe 0x125a26cc0e309e5 0xc42e3425d84ba 0x16b444444978066)) (q (w 0x15963648bfa89db 0x11c42e045678a7a 0x166e0058a6e8ad7 0x171e04880930745) (w 0xa92021c0430425 0xdda152c5ad0892 0xaf418c43778c92 0x8fc00543198b5e))) (q (q (w 0xac416a46038af6 0xe721aac355039a 0x1a7c1a0466f868e 0x1a361ad823b11a2) (w 0x14be104852d0a5e 0x8d23b3c4511901 0x23b211ac2790caa 0xa2419e4279801e)) (q (w 0x1e7e52385b88cab 0x159e2b3853d1369 0x2cf23d0c2410369 0x146418780d7033a) (w 0x184c245867681af 0x18ac04d82a31526 0xa8e3238aa8833b 0x88a323c37105c9)))) (q (q (q (w 0x762133c26704ca 0x194c36c47d38a86 0x8ec1ee48898a82 0x14fc38e89889173) (w 0x288403048c19222 0x292c54a87150b6a 0x16d2497c6a9103a 0x6624c6c5b700c2)) (q (w 0x31403049e582e2 0x131e2d984c6948f 0xda52bc5210859 0x1bcc5084a6f81fa) (w 0xf244e84aa98ace 0xcc44f6886d13a3 0x13b625d84ec9573 0x1f5a58bc5790dcd))) (q (q (w 0x2c0e845378a6e 0xd941c0837f0706 0x183c30884470a6e 0x19445c6823b13f6) (w 0x2d6c20841d18ace 0x90c0bb800b14a2 0x1b9c374857f0a5a 0x19440e886f30856)) (q (w 0x6cc47c41d18ace 0x6ce2d7860f0c1a 0x207454d81d10411 0xf720e8caa90d52) (w 0x90e34e814b0c16 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,188421),(1,14942159955973048942596),(2,129758010237125),(3,382846104058011673),(4,1153058409308496073),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,1153058409979584713),(17,169328347734036),(18,188186834760201105790816354310),(19,195717969240100),(20,140203706294462),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,188022327468054),(33,89470250856639041773010968),(34,145140367032329),(36,11275534473),(37,13423018121),(38,13423149193),(45,15089778950057228369924),(46,15906349228),(47,855787295843999891),(48,210470662604424519479910858758),(49,1720444884026581023),(50,631419243434550894427630411830),(51,1062978720179380399),(53,131957302050973),(55,13691617436),(59,14942214005766452543494),(60,71335294326897291684176051),(61,10000212053),(62,508967238213476393),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,873800593164091519),(70,1153061708111864030),(75,945859288190328995),(76,88521290514584),(77,16107577515),(78,1008921229322191048),(82,1751949734949642263),(83,1878015339741216787),(87,1835195),(90,1004420378809008279),(91,128658296758419),(92,1153041365535776941),(93,581900432752898156115484917908),(99,4169450583507002105897),(100,569519521387309359252769194142),(103,6937297221330591185111864796446741),(106,35893496849265984064577872120484364424),(107,8301940156211544694937),(110,65289853518029061671288978),(111,954848893111279762),(112,954862087519248530),(114,175925887361063),(115,140203907334319),(117,1540281106178498585),(123,10256632915856673923090),(124,75262569062031781549850772),(125,873798943896707223),(130,9408663734191356371091),(134,819742003801809042),(135,64685316704144714168991890),(136,463922444504834121),(137,1013416579659087999),(140,873800593164091483),(141,71637525709722462809505950),(148,8670825501388973662362),(149,7158066364011812626543),(153,534854176828936405283429826696),(159,22818234453),(160,140202766721211),(161,633902372935392136912942972964),(162,140204444623063),(163,986394981894971547),(171,175926021586973),(177,102265185853589),(187,927840490963058740),(192,633897843965326329546087325847),(194,123160268906652),(203,102266259726501),(204,1297054836638056472),(205,1144045709810909342),(206,5152326321579259692758757990015132),(207,97318457409704),(208,14093884491595019575358),(212,13355951676603929018410),(217,1071986469458632867),(221,1148547113099509926),(222,117111008805010),(224,841824918933614791095574642692),(225,104466155389085),(228,10773132750418941878306),(231,4300326452619072284963998948040850),(232,5030634340139844194874356206469241),(233,98967590576290),(236,15906726044),(242,10846928735012546469922),(243,480371516104554013247832293429),(244,3088681),(246,6789226075724801400982),(249,9408879933363896836265),(251,522472963416333114554352582802),(252,1071983718196175011),(255,8781708649255677542556),(256,1153058409979224233),(257,1035927981531652258),(260,1794220),(261,16175177884),(266,69521425950599286816833686),(268,8597038522895112151190),(271,15906644140),(281,71335294344894647226482863),(282,8892389100502855819420),(284,1062978718233108643),(286,1058459173606678686),(289,71032767724088454567911571),(290,1540282755446333513),(291,9408897926320587399322),(293,1342130966160039973),(296,1657386792661942317),(297,175926021562405),(298,140753663336636),(299,175929175818285),(300,106665178718262),(301,1117005968963780728),(302,11476992165),(307,6973698017312745242760),(313,127008827957394),(314,170427993694255),(315,1333126515751460900),(316,123159128162462),(319,12080996517),(329,76773504971112083230613572),(331,1843372),(333,162730741145638),(334,2292105426830165765949484571869188),(336,11216124826914795126824),(337,572023680713678886),(338,71032472544653130893656259),(339,77380661380308926557708457),(341,633897843965326329546490314912),(342,72544109294885952004866184),(358,229251731496980),(359,1387155418434150425),(361,1745068),(366,6936804533563641110676),(373,20669964333),(374,589329282504779927391449628818),(376,7969961829224152318098),(378,66527836299302),(396,1071985916682657955),(398,113261375971486),(399,140753260478620),(405,631421359645193179217444257938),(406,8302039254095380144290),(407,1540282755446136863),(408,3481959),(409,2941239),(410,9372026984762097385639),(411,1080992568865448047),(412,70730351788226115544768659),(422,1387155418434150429),(423,1441321209710420013),(425,188185324230183448801647394820),(426,842274297536159913),(427,7527127368819182772372),(443,1612358492499927119),(444,122106156644342787438133278),(453,139650796044470),(454,1121514519010992287),(458,13691756725),(459,3800421132487614603289),(460,15089787958356128956422),(464,594280738954618922648581144628),(468,3023129),(469,12175256455500821782597),(470,927837191354384408),(471,7600896323567142273179),(472,7822239234750920949799),(473,614082340154920544060386197572),(475,1148554810352271576),(480,8781695141206178521257),(481,69823399142073763710042258),(482,927841590474686518),(485,16175079611),(489,11953868503918762827842),(493,112163609419970),(494,986391685037899923),(495,116561924391109),(497,1540282755446284355),(498,8781695141208057569449),(499,1121528813870391512),(500,1612349146651025481),(505,12027664488512367419458),(509,14295736507),(511,8781690628810659405990),(514,963883583378350274),(515,1035941177416278210),(516,71939794188745597435625671),(518,170428262178838),(524,544997684701659177),(525,15705309311),(527,170428262178854),(531,5192893576766296567813323763294233),(532,927846539149631651),(533,1153061708514418895),(536,70125667485961969869537416),(538,5030607096390080648780309433827390),(540,56826586140753354088908871572736049156),(541,2555858464789129534723152861593606),(542,66524480446484),(543,1616818657256849444),(544,2089303614319446410256819423412228),(546,140203907596495),(552,128658297348243),(553,4169459613245909671977),(555,69520023853916902279889046),(559,581897108391433735659549286578),(562,6936791021115222990996),(564,8597182655677521797270),(570,104466155479210),(573,59377587757097),(575,981897980142665855),(577,93700532715274969096372279),(579,119860459299015),(586,124808261599429),(587,24025817095),(588,140203706294494),(589,1513254010252525640),(591,1860043277261791305),(595,819753549076562071),(596,1080987069898670284),(597,14228693186),(600,129206912049330),(607,169330495365149),(611,1531283802394238996),(612,8302021239698682855574),(613,1121499673590669476),(620,999917878962077719),(622,9445854489604284637383),(624,1144036913717919918),(625,140203907621071),(630,1058466322244468931),(635,140753663336635),(636,8191322759759008489673),(645,3547457),(647,187470893776944),(657,8120868932),(661,1144016572147818555),(663,1062978719642771643),(665,1148554810352320734),(666,131404995747998),(674,15101239468),(676,3210093796932524212246),(681,1035952722691031239),(686,64079857656643871470452887),(690,1835135),(691,2080987),(693,1612349146651041871),(706,5152326322788296183855921955012818),(708,129206710608035),(712,66526292525078),(713,2029312998639262662664),(715,66528037658660),(716,170432825581606),(717,927837192025522216),(721,1396185709312139289),(733,1603340846676647972),(735,1657386792527847503),(738,1582216129875072045039775274549252),(739,21475344401),(742,12949956637506920382468),(743,7933059319582954954905),(747,69823657410009292986499225),(764,10920981438528873594905),(767,1333127614860410888),(769,581899224159214536245994938515),(771,3481957),(781,140203907711164),(784,277331515939561721611654660100),(786,188023938146383),(787,1004406083547447455),(788,311989605208896916046913601542),(790,140753663336629),(792,11806425146921314607145),(802,510086308730547715104307994665),(803,170432825581590),(806,195720317820963),(809,13691756731),(810,6936818042713390014618),(823,1441185969578876976),(824,968378385838825619),(831,124259512377522),(838,8707921659766565609626),(839,954862088324022309),(840,1040432131384615062),(844,112712626946228),(872,1769983929903431738),(875,8892398097806908604569),(886,628948802636715673673136324758),(898,102816485245076),(899,1040453574143418569),(900,14499438098204019703812),(901,27985281060),(902,14647012050793696116740),(903,14794631044877875544068),(904,235235811468354868127023104006),(905,8120868937),(906,8121057316),(907,66527701671977),(908,1612349146650828835),(909,8781690634857772146851),(910,66526158168089),(911,124259243802771),(912,126457461932231),(913,3252489),(914,999917878962200774),(915,186922681573396),(916,14610163604140780027908),(917,1751969531393949754),(918,14942204997467551956996),(919,3514711),(920,14351918195407746891782),(921,10330559500991047294984),(922,14610172612439680614406),(923,1582161660512826952449269436645382),(924,3547417),(925,1612349146651091017),(926,572017632728244265),(927,3416379),(928,3252501),(930,229253879078937),(931,117269973957713831009583108),(932,1017933926738911415),(933,3449113),(934,1121500773102297254),(935,1153058409375244457),(936,3416411),(937,3186971),(942,22817710157),(943,8523409194030192017609),(945,3219749),(946,1541591888941272553707278082113540),(947,1053968770736283795),(949,3252519),(952,3449129),(953,1612380483202375750),(955,3547433),(956,3186987),(959,127007687327907),(961,1148548761762881719),(963,28412966877251568434323481),(966,3547445),(967,17249018043),(969,3449143),(971,235299179642902),(972,3547447),(973,3383611),(974,3219787),(975,37387422310436),(976,71032730672951778725888163),(977,1148547113099706558),(978,106663500726277),(979,8120868941),(982,1657386792662171689),(983,106663500726289),(984,1396172513494884393),(985,2029326516585909895176),(986,1396163717200535577),(991,207264250781718),(992,1540282755446349903),(994,1121523314097201315),(995,124258908332213),(1000,1387249438556594212),(1001,15906726107),(1002,1148538315932745878),(1003,1148550411768807614),(1004,8781713157805590405283),(1007,873800593164091450),(1009,1148549312122773662),(1010,873790697559441448),(1012,1035934577795940454),(1013,1044962122310475815),(1014,1333099027826548774),(1016,7859128224800700661913),(1017,66526762426390),(1018,113262516822174),(1019,196279470293060),(1021,3481969),(1023,3449191),(1024,569516497928940579173858312344),(1027,1121518367436087446),(1028,3416427),(1029,170978017976361),(1030,873797294629208116),(1031,968374537346662553),(1032,8781690634858308944030),(1034,1040435979809480854),(1035,8523251547150365376681),(1036,900826588974825544),(1039,66527836299334),(1040,124258908332215),(1044,1053948976305422442),(1045,1144020968852832382),(1046,1116999371088609400),(1047,123158322757778),(1048,873798394140835894),(1049,3383679),(1050,128657491050555),(1052,4058770141606545367113),(1053,954869784503271508),(1054,71939646596776409353797790),(1055,963883581633183830),(1056,8120729636),(1057,382846104527872041),(1058,1035941175671111782),(1059,524943402849046212464709173394),(1060,8523224525002509672598),(1061,100065961246871),(1062,1058472920119468213),(1063,1148521271623344298),(1064,8302007728900203421846),(1065,65289927305006456960729237),(1066,3481929),(1067,70729982677683359057821780),(1069,569483248557709473859642834972),(1070,2089281327771039405301756061679620),(1071,2089303612203088261587729672962052),(1073,572019282264227881),(1074,140753663074477),(1075,131405465313438),(1077,4169428064409286533161),(1078,3383639),(1079,574474002033287802400930152614),(1080,26296424243129542303227924),(1081,3210116308882340356121),(1083,8855513644349823500479),(1084,8781695141208057634985),(1085,1153061708111470767),(1087,1153061708111790287),(1089,1153061708111732943),(1090,1540282755446136857),(1091,1071985919098699949),(1092,140753327841467),(1094,508940846713184297),(1096,6789217068525479542932),(1098,65289410679062857111486612),(1100,8302003222551192854681),(1102,855784546662473897),(1104,972894631594852509),(1106,1080993118420090992),(1108,8043600154838470156311),(1110,8191322758109136625814),(1112,113261375897751),(1114,102265051635863),(1116,8670956106328527184019),(1118,860289795624386711),(1120,8486488645795792601141),(1122,837768498012176421),(1124,71032472540147332377280711),(1126,1531399800871174173),(1128,8707921672961711890605),(1130,1153061708514443471),(1132,3984960624771434192937),(1134,8707723493685574607012),(1136,88255385108873683681992741),(1138,188573156950054),(1140,981897980142665818),(1142,1008919579249197214),(1144,1612349146650828841),(1146,9408767324130752495668),(1150,1657386792527724585),(1152,195720653414436),(1175,36573990922897561061818374),(1222,881445952104505549421138804742),(1249,17047568570),(1253,8523301092793580413097),(1254,7969961829224420925593),(1255,8560329705973257412771),(1256,3992298948324603526434836719596127810098348036),(1257,1071986469458452675),(1258,1835099),(1259,14462598659850004201478),(1260,102266661724212),(1261,1148554809278136473),(1262,195718774595620),(1263,128654940790836),(1264,106664910282911),(1265,66527366266918),(1266,1297054836503805975),(1267,139650057068596),(1268,66526762426438),(1269,140204444598494),(1270,3383607),(1271,3088695),(1272,66524614680614),(1273,46733271146516),(1274,1148544913472209071),(1275,873801144128135220),(1276,1144027566728003710),(1277,1062978719374139562),(1278,14351864145614343290884),(1279,1612350796187099174),(1280,14499483139698522718212),(1281,46733271146521),(1282,22817710153),(1283,8523413693780588830886),(1284,1396163717401862169),(1285,140204444467390),(1286,17181794485),(1287,2941237),(1288,140753260732597),(1289,195720317935657),(1290,119857371898002),(1291,131956026589296),(1292,227056533954630),(1293,1720444884026638391),(1294,1121496924677259414),(1295,495452589698752585),(1296,186922681409555),(1297,186922681638989),(1298,66524480446500),(1299,1540354232225087558),(1300,1540278906014588953),(1301,968391031363518614),(1302,1540287703517159503),(1303,51509674140279809521450803599419424772),(1304,1612476689999913039),(1305,2433145),(1306,3514697),(1307,9372067505057135509588),(1308,1040449725718405270),(1309,20671004677),(1310,487341180215405703909801507932926050877444),(1311,195720318197837),(1312,3088753),(1313,51509674140279809521464314398301536260),(1314,3137913),(1315,210470662604424519480112185350),(1316,1121523865061073065),(1317,3416405),(1318,119860995547220),(1319,197368646131782),(1320,927843789497942074),(1321,463908148705927209),(1322,12483518615),(1323,41210611658986027591526183109144019080),(1324,3514709),(1325,824258248953872534),(1326,77077212341207866380173498),(1327,124259512541362),(1328,837769594772381754),(1329,9408681751339450286230),(1330,5704810532),(1331,631421661544606689548570247354),(1332,986406529182982294),(1333,2548021),(1334,1148548761561784510),(1335,968380583385440407),(1336,22817710085),(1337,1153058408234655928),(1338,1153061708514517182),(1339,1058466323385409690),(1340,3481897),(1341,1121500773102297238),(1342,128657088274516),(1343,549710364954050971720331018386),(1344,1148554810352296158),(1345,104466155479194),(1346,1121523864993988761),(1347,9371959421970586910846),(1348,3088705),(1349,3449209),(1350,8523395679932774949014),(1351,1153058409979502793),(1352,3514649),(1353,1071985919098437788),(1354,3416421),(1355,1121515067961442473),(1356,1144019320927740062),(1357,3416373),(1358,279256165802967076),(1359,1153058408301519029),(1360,9187518980837935972488),(1361,633902377437122862257100210328),(1362,1153061707843354831),(1363,1153061707843297487),(1365,1612358493171146822),(1366,2916357),(1367,1035941177416278213),(1368,227055460081734),(1369,34156102471254296716828694),(1370,633902376736029476273035395222),(1371,9408956492909703970936),(1372,578548647250181400604852798254348683493380),(1373,77380440014875341092094105),(1374,1153058408301502617),(1375,77380144830941916288123055),(1376,1153058407294771353),(1377,136903760986184),(1378,1058450378654703779),(1379,8744603467186022228116),(1380,9445854480257496055977),(1381,70126220762173494508462216),(1382,8818561578617231671459),(1383,9445651799581023117460),(1384,14228742341),(1385,7932955736241568293017),(1386,119860995194939),(1387,1387155418501259289),(1388,195720251088973),(1389,1540287703718486089),(1390,59379332710420),(1391,195720318197833),(1392,186922681409561),(1393,981888633220063378),(1394,288593678705065593810089864862562930622517),(1395,14315015698961427202052),(1396,1612345296145539113),(1397,8523251546600273944726),(1398,1603343596932210761),(1399,140203907596478),(1400,169328750534692),(1401,8120868884),(1402,170430141227039),(1403,1387155418031357977),(1404,1085498367852232874),(1405,119860996030548),(1406,1153058408234393753),(1407,8781695141206715383966),(1408,8043627195683594125458),(1409,4685954936513512529990),(1410,140754602025023),(1411,539799590273130441112164728978),(1412,140754603065407),(1413,17180762173),(1414,1153061707843092655),(1415,175932665479228),(1416,169328817643561),(1417,65289853400927223680278664),(1418,9187446923243293974664),(1419,1153061708313092311),(1420,8191322758108935610527),(1421,495452590168531014),(1422,495452590168531017),(1423,1148544913472151727),(1424,140753327792309),(1425,7822104082230603603991),(1426,14631256171),(1427,128654135484456),(1428,10920801280799883427865),(1429,1004422574141300882),(1431,170431751839791),(1432,5704851492),(1433,1153061707440644286),(1434,1531340434961809466),(1435,586854307718535750471763902618),(1436,1058450378587521197),(1437,140202833797310),(1438,65289410679062857581273236),(1439,1153061708514156719),(1440,1148538315999994054),(1441,1071985919434211494),(1442,1121518367436087494),(1443,9445818463007429746864),(1444,136901614297225),(1445,8781690634858913194150),(1446,71335294313361752313847966),(1447,77380661380285835404099735),(1448,8523251548799699968169),(1449,8560293671679284551816),(1451,1144037465285902431),(1452,14631256191),(1453,169328750534697),(1454,1017928978265587907),(1455,139652607492155),(1456,17047437371),(1457,1153058409375260825),(1458,1153058409308422345),(1459,1153058408301519001),(1460,1153058408100192409),(1461,1441214007326769193),(1462,1008926177527169213),(1463,1657386792661942313),(1464,7932955736791659724953),(1465,9445818464107209556049),(1466,9408915964910835785879),(1468,8191327264458147291289),(1469,999917329071923353),(1470,77077544364569200577241246),(1471,1153058409375523029),(1472,1085496718383702214),(1473,8597182655677521797317),(1474,1040435979809628329),(1476,1076489519061254295),(1477,1148531167496429731),(1478,1071986469458256035),(1479,1153058409308414153),(1480,66526158168083),(1481,162730472669201),(1482,1153058408234410137),(1483,1144016572148334655),(1484,1062978719843868847),(1485,131406606360739),(1486,17047486523),(1487,3791242392715865111832347824879312316426928132),(1488,1477227411921223688),(1490,1040456322922242199),(1491,1071985919501590694),(1492,1153058408301404313),(1493,1540282755445858323),(1494,8781690634858913095846),(1495,9408807860375689478291),(1496,1040449724778561682),(1497,544992183921860649),(1498,12101964876264102830088),(1499,12101964941685715771400),(1500,98966449619093),(1501,1333094629511577608),(1502,162731278016519),(1503,8781690634857772146863),(1504,140203706294479),(1505,186922681409565),(1506,128106796474565),(1507,11806425148020826218537),(1508,7010591510958125162646),(1509,999919527894007835),(1510,9777116656828877504516),(1511,1148531167764930743),(1512,13134590733973505613865),(1513,22951944199),(1514,7010587004609718722710),(1515,162731278016529),(1516,202317723713553),(1517,9445746397715736297553),(1518,1148531167496462499),(1520,10330559516384411435016),(1521,544982288182976537),(1522,180333329285137),(1523,569519823655680271254642270358),(1524,8892389116999288766630),(1525,120410684645538),(1526,824258248618221716),(1527,170427993677846),(1528,932350138709885086),(1529,139654621249656),(1530,1148544913002586302),(1531,75263823593768775060996251),(1532,918837140468826260),(1534,105015843971218),(1535,8670969634170376544442),(1536,113812474093747),(1537,544997684701659216),(1538,855786745484386458),(1539,2287666511357753344020),(1540,72846340934460285912662152),(1541,382843355748802585),(1542,139653681234011),(1543,4381458567216062779299190237462664),(1544,67103463608383188885536919),(1545,463918595072901142),(1547,195720317935661),(1549,1153061707239121071),(1550,99517749035165),(1551,1333127614860410916),(1552,139653010636926),(1553,8670987643621016510623),(1555,113262516879511),(1557,1153058408234295449),(1558,14698455234),(1559,8338901217047823794363),(1560,15033909375),(1561,1724175665335251888982071854546948),(1564,6936804533563976687785),(1565,9408902456310104449197),(1566,1153061708111863998),(1567,1080990366889402479),(1568,4685981958108659228713),(1570,136355146301499),(1571,128653061480472),(1572,94908941818863002369474586),(1573,106663500767381),(1574,136355146842232),(1575,554662427527038252928960987272),(1576,954863182198333499),(1577,1080963973643755579),(1579,103371644043211582743494740),(1580,103371643980144688172294198),(1581,15705309243),(1582,15705309370),(1583,103371644043178590817992759),(1584,846777347407683748),(1585,106663500800151),(1586,1035950523265114306),(1587,7600914343464887763102),(1588,1396172513293557801),(1589,569519521424225365398325313686),(1590,616558219569349973360910762130),(1591,46733808017449),(1592,579425458335557319527531774011),(1593,572019281995685929),(1594,17047486650),(1595,8633913965853333643322),(1597,13577312604388932247593),(1598,1058450378587398298),(1599,103371644043204984465768502),(1601,1053942376886517823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2105252 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9a208c6f30acd 0x27434b45378ca2 0x10ac10485410552 0x159c32884110a7a) (w 0x2020e8c1d10bd6 0x742154c3810632 0x11a410a41d18c46 0x15e40c681890a72)) (q (w 0x23e61c286e88c17 0x1f5c32f860b0191 0x12d42bc8b170856 0x262c502897e9553) (w 0x292c0e88b350d9a 0x2cb629f86a7103a 0x3c41f873b1031 0x197c422800d0016))) (q (q (w 0x197c6134b358c66 0x2c5c234842b0fae 0x2d6c4954b55896a 0x21944b486cd1286) (w 0x1a9c40e8a9b0412 0x10440e88b2d0bd6 0x2d5455441d18a7a 0x2cd43734aa98af2)) (q (w 0xcc43eb83830856 0x2aa40e886a71046 0x10d2596c5670822 0xdfc1c1842b0016) (w 0x159c3eb83650702 0x7442088b2d0bd6 0x10442b480ae8823 0x2ad20e8c56703a2)))) (q (q (q (w 0x104615b837f169e 0x14da21ac42b04b5 0x159c62685378de6 0xa242968af8965b) (w 0x2adc3728c4515f3 0x7442b38971165a 0x2cb629b8c448dcb 0x1b9459680e7156d)) (q (w 0x1b960e8856712e2 0x1bac1c083830869 0xe0407344358de6 0x7443728435156e) (w 0x118429c41d18ace 0x1b960c18388886b 0xeba55bc17b0c51 0x2ba20adc17f02b6))) (q (q (w 0x290a199cc690666 0xf240e08a250646 0x14d453388b0875f 0xa4425a860b08d2) (w 0x221a596c6eb1487 0xfe45a04b55888e 0x299e2478a669683 0x51e29c8239028d)) (q (w 0x2dde04380850ce5 0x8b41948347127d 0x111c29c8611026e 0x20ea09bc81d0e7e) (w 0xac3d28b878382 0x2e8e57883b30f5e 0x2ffc09b88f50016 0x2a6c52586d30366))))) (q (q (q (q (w 0xe141b286e7103a 0x4de4b486ef070e 0x82436a81cd18c1 0x14fc373813717bf) (w 0xb944aa41378ace 0x29b4071836517f7 0x27444204c1588d2 0x224c49c893b1266)) (q (w 0x21062e38af11282 0x21021d7ca31075d 0x1b4c36a88dd036e 0x253a4e8c3650412) (w 0x26244518983147a 0x18742da83d1078e 0x1de439687810542 0x5540d3822f0efa))) (q (q (w 0xd1c1cf843d0652 0x24fc12985c70cde 0x27420d3ca3b1082 0x1e9c4c342a19476) (w 0x1e0609e87570e1e 0x9b40aa822d0652 0xd1c14a839f087a 0x92440e873f0cde)) (q (w 0x24fc413850b0b8e 0x208c1988841036e 0x142c40d886d13da 0x207454d8a3b104e) (w 0x1b5403f809f13a3 0x82436981b317fe 0xd94150838902da 0x208c19886e70dde)))) (q (q (q (w 0x142c40d886d13da 0x2a6c2938969104e 0xebc1d9409f903a 0xf143d7802b1076) (w 0x2c4228177107e 0x225c46980608367 0x31441b384bf0a46 0x207454d89d115e2)) (q (w 0x24cc1b389d08543 0x9c419442a18542 0x69e1a3866f034e 0x7442f78c15013d) (w 0x206c4f685670a7e 0x1b540e688dc813f 0x297c29c86010412 0x22f401b82b50162))) (q (q (w 0xa942348a6d0b12 0xe22138ca111706 0xebe0e686ef11ba 0xb54068822114ad) (w 0x13b403f82b505b6 0xebc04384a90812 0x1b540e68005171a 0x159c10485410da6)) (q (w 0x4dc04f82711422 0x159c29f81d10bde 0x3461b383c4813f 0x221a04fc09f0d4d) (w 0x4de34e82090a62 0x171c21e80a30f01 0x1a9c413850b04a6 0x208c1988841127e)))))) (q (q (q (q (q (w 0x142c40d886d13da 0x207454d8a3b104e 0x4dc04f42218d4e 0x24cc5708902813f) (w 0xc946244137929e 0x4dc1728323064e 0x292c39f896913da 0x404354881d1036)) (q (w 0x11a407188b10216 0x19a433381d10bde 0x4de04f85670a7e 0x1a7c3028c110431) (w 0x18245e583288433 0xa540db826d045a 0x9b6337834715e2 0x20342e083e109d9))) (q (q (w 0xac5c342719282 0x292c00783b30f5e 0x2302191c6a7103a 0x61c0bf85c1025e) (w 0x14e41f08421084a 0x144f0844909da 0xc8a0bfc2090c56 0x9c4578817f003e)) (q (w 0x1a8c15c82bb01c2 0x18cc0e885ef0432 0x142a186690cce 0x159c37082090c56) (w 0x208c198881d1536 0x24fa00fc53f0d4e 0x209c285873f04da 0x5fe353881d1536)))) (q (q (q (w 0xda44998a210541 0x7c0bf8c5106ce 0x1a9c40e8a4b12d2 0x14fc04f8527026e) (w 0x7e36a82090c56 0x4de152803708d1 0x2e2c0058ba314a1 0x292c375838711ea)) (q (w 0x5fe353881d1536 0x6ca110c1550441 0xcc440e8a4b169a 0x206c43689ed1046) (w 0x8840d341b38d4e 0x1cfc54d8a95073e 0x27b44118331103a 0x209c285881b10da))) (q (q (w 0x7020d3c43d0d4e 0xd9c2918bd9112e 0x2bc40d38c5118a6 0x28ec41187fb1496) (w 0x24fc353881d1536 0x17dc29381b302da 0x1a9c40e8a9b1476 0x97c4fd817f12d2)) (q (w 0x7c596831f068a 0x18cc0e885ef040a 0x159c04f86690cce 0x82431585430a7e) (w 0x4dc08388b0803f 0x28c4220413788d2 0x1e942e182e50792 0x20fc1e2883b0f5e))))) (q (q (q (q (w 0x3c42280d10766 0x18140a3417f8016 0x1ed448841479846 0x88c4cb8957061e) (w 0xf84212809b0b82 0x5fc0a384ed13f6 0x4dc10181cd0c66 0x199c33480050b12)) (q (w 0xcc40e885ef0ace 0x206c43689ed1046 0x28445ef89690d4e 0x14fc104862b003e) (w 0xc8c578401f813e 0x1fc3d2884702ee 0x8e40cb825f0fbe 0x150c298862b0c26))) (q (q (w 0x12ec350869d0412 0x1a9c40e8a9b097a 0x19a4333801f095e 0x17c429e8567013e) (w 0x53429c401f83a2 0x27e04380130886 0x2fc209bc3850ddd 0x1b344b44147810e)) (q (w 0x7e00f8c5c829b 0x5fe4ad8c691259 0x7a0d3c48b0899 0x2ae43c2401f8a7a) (w 0x6ce1638a650f12 0x3344c687f700c2 0x12644d941c193e6 0xca2110c01f0ace)))) (q (q (q (w 0x1e6c573840d014a 0x16d43e7861d13da 0xd1c1b387f70986 0x2943bc824a814b) (w 0x6cc066806115ce 0x702030c36713e6 0x301a052c9f3018a 0x291a0e0c0f3018a)) (q (w 0x9c6262826d819a 0x159c5218b3b1365 0x8840e885ef003e 0x1ff43a289148543) (w 0x22d40ad85c1025e 0x14e41f08421084a 0x2784070844909da 0xe1c10c86a30576))) (q (q (w 0x19a4333825b0c66 0x14fc4c78543128e 0xa6428784c282b7 0x7040d980610b66) (w 0x263c0ad895d06ce 0x22fc43e85270a7e 0x187430f85f711f6 0x251c1a38617000a)) (q (w 0x2714150899d12e2 0x26ec0e885ef0be2 0x18600f82210ace 0x159c50886f51365) (w 0x18600f80610367 0x56c4ae83670149 0x8244c7862b000a 0x23ec45f887d0a7e))))))) (q (q (q (q (q (q (w 0x26744b88947068e 0x7442f885ef0542 0x7c11085671376 0x1600f81b300c2) (w 0x824298862b0471 0x1425d84bd105a 0x1600f8c4d003e 0x21da00fca550a71)) (q (w 0x18637386eb14ce 0x7e2758721003d 0x13ba052c3471085 0x2d9a00fc4b5003e) (w 0x210c49d415b8a36 0x145406a41b39246 0x287206ac0d90626 0x7061c388671162))) (q (q (w 0x7464c883cf1301 0x182c44182910191 0x1acc37580610dce 0x51c43b401f803e) (w 0x99a10cc6eb0dce 0xacc04b86a30362 0x12d400f8004812f 0x1bf44328208803f)) (q (w 0x249c63989548363 0x18643d64221936a 0xa8628e8b6684cf 0xa964bd8a1f1329) (w 0x14f463a4323930e 0xc9e0848456864b 0x8241ca82690db1 0xc1c40043698a82)))) (q (q (q (w 0x28441b48abb0432 0x1419286f10362 0xebc6308218875f 0x28442a08369072a) (w 0xc9400286f10362 0x20ec0f388188363 0xe1c5e78b8b0016 0x69c29c41e791ea)) (q (w 0x147a0d3c013097a 0x303a1b4c6bf025a 0x69c07083690d72 0xe2445e81830312) (w 0x15042a1834503ce 0x1a2c222804d0c36 0xa442f381450a6e 0xc944f586f10dd6))) (q (q (w 0x27a070c1b1000a 0x23b204fc4ab0976 0xe1c1488667179e 0x1eb448c41e78dd6) (w 0x13140658c4686d3 0x292c4098369075f 0x7542e187fd0ffe 0x215c5fe8539021e)) (q (w 0x2de05b81a686d3 0x292c1d786191285 0x7541b485c30ffa 0x215c5fe8539021e) (w 0x150405b8b2d135a 0x1bac4d888770916 0x3842f982a103ce 0x27ac31986f10362))))) (q (q (q (q (w 0x25b2087c005064a 0x1f648e893500fa 0x79c31989b1021e 0x1bc407089eb0362) (w 0x10b2087c325000a 0x12ec616810f0d72 0x150405b8bfd0a72 0x79c43b848b090a)) (q (w 0xe1c15085350092 0x1bc407085f30dd6 0x2de192800513d6 0x26e44a2880b02fd) (w 0x2a72087c92d12de 0xb1a0bfc29f038a 0x5fc49341a7941e 0xd141b4c3a1021e))) (q (q (w 0x8641b28543063e 0x6c407080b70dd6 0x2de00283250de2 0x26b2070ca03121d) (w 0x17b42f4801f0646 0xc944f58633016e 0x1629f853d000a 0x37a00fc3150d81)) (q (w 0x14e205bc0ab02ba 0x3240c4818d042a 0x25f2064c4b50a0a 0x25044948911000e) (w 0x6c637c86ba81bf 0x1af20f3c1e70dcd 0xc543614215862a 0xc9606588708647)))) (q (q (q (w 0x1bac215865f0191 0x19a406443a18dce 0x1b9c03086eb1106 0x326591898280c3) (w 0xebe29e853718b9 0x243a1d9c6f10432 0x261c4aa893f064a 0xc541b44325932a)) (q (w 0x14f418f8345064a 0x1bac1b283b30a86 0x1aec1d780610d7a 0x27a192c0050de2) (w 0x147c242842f0a86 0xebc030853d10ee 0x1af45a48b630d76 0xc941c38535000a))) (q (q (w 0x18637886eb13d6 0xc94030853d03cd 0xc1c10c40618de2 0x1af41d780611422) (w 0x272030c0050de2 0x99404fc69b168e 0x150c104820b0db2 0x317c4ab41e78a82)) (q (w 0x30c403089b48433 0x78c2e140618a7a 0xdcc32586dc864b 0x18fc07285c286d3) (w 0xece03089b2875f 0xe9604880930749 0x2d202ec26b00b9 0xac44fb40b589ca)))))) (q (q (q (q (q (w 0xeae22a83aa84d7 0x14aa204c56f150d 0x12b427c442b8642 0x110e2d5871a8883) (w 0x8d2154c6690551 0x15e452e423580d2 0x46e006811a889b 0xd5a05dc69d0175)) (q (w 0xa440e0435780da 0x11561588b368383 0xc9a22bc06d159d 0x14f40f343278576) (w 0x2e64231848683cf 0x176440882890c2a 0x1ba40c884698fea 0x1b9c2b485a70ae6))) (q (q (w 0x12ae33086f90953 0x12be3808865052d 0x2a9c373858308d1 0x198458b85a7187a) (w 0x41615d810488d3 0x2ea25dc30f0b9d 0x18ac34640bb8b5a 0xc9e0088326897b)) (q (w 0xeca272c61f182d 0x28844c643b38a7a 0x179c28e83b689f3 0x1bf42f48214876f) (w 0xa5614a8b72842b 0x2cd2070c34701c1 0x9943c486970662 0x82c48f861b16b6)))) (q (q (q (w 0x150c1048111013a 0x15f42bf86f70a82 0x6ca287c555130e 0x143c0d9c977068e) (w 0xb0c07083b7042a 0x25a45ce83b3130e 0xede006883a81c3 0x243c1a3878712a9)) (q (w 0x26bc43d82788a1f 0x2654378850f0d9a 0x15fc2be89870aaa 0x1b344bf450f8766) (w 0x2b04088897a8a57 0x1ba43348c708a63 0x223423d83650c32 0x11ee1a383c51236))) (q (q (w 0x14c423d886b124d 0x11ee1a386f11362 0x2c007800d1031 0x14c443d852a8a63) (w 0x1ba41c282788a57 0x14ac1f58b1b0c66 0x265423d86f10542 0x15542be857f0a1e)) (q (w 0x2e741d980e1130e 0x2d6c5358c6881c3 0x3d436889d68543 0x386070896888f7) (w 0xede005800f076d 0x1aea070c0e11359 0x14f4070450f8bda 0x14ae57c80e681c3))))) (q (q (q (q (w 0x2f2229bc0e11365 0x15a45f945678612 0x38607083b30a6e 0x1bc449f8a1118b5) (w 0x3864b480e1173a 0x14b410486d31875 0x38607089b28767 0x8ac11382810405)) (q (w 0x8ae13682c6844f 0x1b62136c5ad0cfd 0x15042a186530416 0x112430a42818dfa) (w 0x19a411f82a90b5a 0x14742f6801e8553 0xafc0a58246803f 0xc460942478552))) (q (q (w 0x382154c033005e 0x232a28ec6a5015e 0xec42cc453797ae 0xe0c3754569929e) (w 0x17022f7c57f0b9f 0xa641d1460187de 0xa7c498460586da 0xf1412c8a628c13)) (q (w 0x96618e800f1162 0x20403f80370dd9 0x82445c8b390072 0x1b72305c2b106b2) (w 0x8844d84337866e 0x106c4da4221935a 0x1b4c29780788837 0x12d415e82bf05e2)))) (q (q (q (w 0x13c453b840680f3 0x16bc17880fd0296 0x17b403c8a5f04da 0x142425a8ba90d82) (w 0xe417e452f862a 0x1fd417e461b806e 0x4241be8a770c97 0x16bc30d86710296)) (q (w 0xadc3a4830b04da 0x111c19a82288cdf 0x18ac468819d1526 0x89c13f81d300d2) (w 0x1acc35b85050096 0x12d435182bd00f2 0x1acc15640798cde 0x89e17880390102))) (q (q (w 0x26c2bd8a990445 0xf74121833d04fe 0x12d4113814b0daa 0x16bc2d6869f0cde) (w 0x63c11f88b08137 0x1b5427884eb07ba 0xbc40a58a770aa6 0x12d4025809b0d6e)) (q (w 0x147403c85af0b5a 0x8fc2bd83908137 0x1b541ee8243067a 0x26c28282f10296) (w 0x1e434f85ad0b5e 0x1e628e866f096a 0x1e404dc7d31111 0x89e282850e80f3)))))))) (q (q (q (q (q (q (q (w 0x1e628e852f00f1 0x88625a88210441 0x4ac35b82fd0c89 0x20c01b808100fe) (w 0xe43f2882b0fd2 0x16b434f88a505e2 0x180c12140398b5e 0x52c36a8a770682)) (q (w 0x26c25a869f0072 0xe628e80790442 0x7b203cc46b07bd 0x9b4305412b8206) (w 0x12d401c82b10b12 0x212c29c40398a3a 0xcdc3628c8283db 0x90e06585928443))) (q (q (w 0x20dc3c9864712a9 0x106a110c22104db 0x15944da40398072 0xe601c8c7484ff) (w 0xab650e87f514f5 0x26c44bd8aed135d 0xcde18a8a84866b 0x30fc3648a610db9)) (q (w 0x243c167893e87bf 0x252a167c969130e 0x7b220dc91d0e7a 0x12d427584ef0e42) (w 0x11ae065812483db 0x14be25a8bf70a71 0x1a6c3498285033d 0xa061408038850b)))) (q (q (q (w 0xc022a9c6550681 0xe3c18e88b10d3e 0x14b412f82350c26 0x1bf431186d90412) (w 0x1842bd85770072 0x270a11ac51d0502 0xcda11ac2350502 0x106c4b5452d8bd2)) (q (w 0x1a5c3198c21173a 0x82c2f486d904ca 0x150c10481e7013a 0x8d437e8a8f0a82) (w 0xa0403085770072 0x31a449340398a3a 0x319a04ec96912aa 0x192c5b841e7871e))) (q (q (w 0x2a5a11ac103061a 0xdc27a42818a0a 0x23cc2e240378076 0x14ba20dc875116e) (w 0xdfc43b85350916 0x27ac04d86eb0bde 0x15e403085790de2 0x1aea030c51d0072)) (q (w 0x18437b8aa90742 0x18628e80390af2 0x37a04dc6ff0135 0x17cc35d43a1963a) (w 0x14be28d8ba90a3b 0x5da030c53d00c1 0x166c29883b7000e 0x1bfc0ad43b7875a))))) (q (q (q (q (w 0x150e18989da8a83 0x15962ea88670ba1 0x25244988007122d 0xda2bdc9911302) (w 0x19d22c4c00f001a 0x14d42e945938522 0xce22e2c5650fea 0x8dc1a04339886a)) (q (w 0x52e0a58338886b 0x266a19cc53d015d 0x12442e845d389a6 0x9741a045d5891a) (w 0x180e37f86ba8bdf 0xe044fa460b8a2e 0x191e32b8afe8c8b 0x2242325c2e312b5))) (q (q (w 0x21bc40b41cf839e 0xf9232ac1f50616 0x176c32343e58cca 0x195e288850e8c8f) (w 0x2ea21aac31106a9 0x34c266466f8a2a 0x5416084b081a7 0x34452840158026)) (q (w 0x12c615c877e8583 0x19d62bf857d04f1 0x300a33fc2bd0379 0x107c4aa468b8c32) (w 0x192e629864a8d1b 0x10ba349c30505f5 0xeaa217c5f10092 0x17456343ab88ee)))) (q (q (q (w 0x14de29b88ce8d6f 0x261a35cc123118d 0xeac2da4335866a 0x17941e043ab8bf6) (w 0x17ee0578c5c8783 0x25a2361c53f130d 0x6cc49d468d8d1a 0x24744628c1e8367)) (q (w 0x24cc5ad891a8da3 0x207454d86d1083e 0x206c4f6882314f2 0x112435182ed056a) (w 0x2fac0ea82870c2a 0x7e40dd8bbf03e6 0x15f42aa84d307c2 0x169c33482470afe))) (q (q (w 0x26542fd881b10da 0x75432541f38af2 0x174c1f081bb177e 0x27b443681f312de) (w 0x19a412385551036 0x1a9c2fd85a70af2 0x19a429541f39366 0x21ea0f9c5fb03e6)) (q (w 0xfc423d41f98766 0x25944a584d309aa 0x289a143c89b12d6 0x384353881b10da) (w 0x15542bc85fb048e 0xfbc51742ed8a7e 0xcc4d6895507e2 0x20745258a710767)))))) (q (q (q (q (q (w 0x21b4475828713da 0x91c07086a71036 0x15e413785fb0bee 0x149c36d853f0aaa) (w 0x7e41768579132a 0x7ce36181f30bf6 0x6ec30a85e11191 0x15e414682890b8a)) (q (w 0x169c334857f0afa 0x30f20fcc53f00c2 0x14fc03081f90de2 0x1cda0f9c5fb03e6) (w 0x7cc33a41f9805e 0x5dc52d859a83e7 0x10e14f8042848f 0x26bc2d386d30c1d))) (q (q (w 0x19b43738645029a 0x5360f989f50512 0x10e2143c3491401 0x28ba176c3ef07e2) (w 0x206c19889ed0c02 0x1bba1a4c6b11046 0x28c455b441f83e6 0x25a41d984d30b22)) (q (w 0x208c19889ad11d6 0x20745258a7113da 0x1a9c40d886d17a6 0x17ec33481370767) (w 0x9bc0f986db0a4e 0x133c29f80af01c2 0x722070c6c3029a 0xfd453f41c98ec6)))) (q (q (q (w 0x25a41b3895487eb 0x38607089948873 0x89418d81cd0411 0x101c28384230452) (w 0xb9407187d509de 0x12d40028955013a 0x1a9c40d89ed135a 0xa341418bff03e6)) (q (w 0x5340708a6d06ca 0x2bc2fd8669026e 0x3864d981f30112 0x27aa09bc01307e9) (w 0x14fc07080610cda 0x2f438240e183e6 0x8961298714829b 0xcc0178591114d))) (q (q (w 0x27f407980408453 0x3dc02042538e62 0xbc26b88a681ef 0x3fc349431b8066) (w 0x288c14e43f5855e 0x2f6453886830d02 0x78c1b682e28847 0x25a4578893e8893)) (q (w 0x94c0798bee88f7 0x94e3948ae70e1a 0x824369823b0c21 0x14ae33386e7088e) (w 0x10e41d981e305c5 0x109409f812e8767 0x243c2ec84050842 0x25a434687b503aa))))) (q (q (q (q (w 0x2074525881b13da 0x27b424185a70d56 0x25542d386ab1036 0x60c45e8bff06ca) (w 0x107c07081410712 0x10162fd86c303e6 0x206c4f683b31359 0x1b6c0a083b38d4e)) (q (w 0x1b0c20289550a4e 0x17041f88348880b 0x228c4b1894f1312 0x1984319886111be) (w 0x14fc35388230662 0x13b41df85228693 0x149c1d98954883f 0x19840a083490db6))) (q (q (w 0x20421a4c5fb080a 0x1e8c33085a7070e 0x10161c382788767 0x10860f980e10dde) (w 0x7cc07083b31359 0xf43998708884b 0x243c2b184310fce 0x38c07f84d50a42)) (q (w 0x20bc4f081a30602 0x7541f08105083e 0x170c0b685c11462 0x1b6c2938279054a) (w 0x2a4440d886d000a 0x29c42128601104a 0x207452586c30452 0xcc40a084210c66)))) (q (q (q (w 0xd241d986a71046 0x14fc2fd81f301c2 0x26541a480e1080a 0xf61a38328800b) (w 0x3fe3338b550411 0x1b540b1819705b5 0x1a7436985390c22 0x2ffc600808701fe)) (q (w 0x111c37781470dce 0x16cc29140ff8cce 0x11ec49f834d125e 0x7cc07080ff11d6) (w 0x25a4353881d1536 0x1429f89870452 0xc92002c5fb0282 0x8ac26140ff8c7e))) (q (q (w 0x26ca082ca4b1536 0x1f8c3ea4005800a 0x6a44d841419162 0x1aa440e8809135e) (w 0xcfc11684370c66 0x1bac25a85390daa 0x2bbc33981410292 0x7cc070800514da)) (q (w 0x2f7400780368283 0x52c0a081498706 0x1425a80e103e6 0x52456280368283) (w 0x8ec1ad83dd13f6 0xde25a82090c56 0xb920a4c00b0b11 0x31720a5c9550872))))))) (q (q (q (q (q (q (w 0x28144bd41418282 0x1aac40e8a4b130e 0x6343ea83fd02c7 0x12d40a4853f0f46) (w 0x7cc07080050282 0x27604e89ac832f 0x22b20d1c81f1359 0xf840d141a98202)) (q (w 0x1453686330347 0x27b40a5422b832e 0x29a407186a91036 0x38401b81490456) (w 0x5040f98005096a 0x42c0d187d48297 0x18cc25a81490296 0x384002819714da))) (q (q (w 0x2a6c167414b83e6 0x2ea0d1c6a9103a 0x14fc0d18c2300f6 0x1f5420381a90312) (w 0x1b0c01b8bff031a 0x5240a581970282 0x7cc0708005096a 0x206c4f68bfa806f)) (q (w 0x38c5fa83650d52 0x1401b84030faa 0x2ebc17b832a80f7 0x100c33587d500f6) (w 0xdc00280e117ea 0x7cc222833480f7 0x1a9c40e8a950a7e 0x141c5a040bb806e)))) (q (q (q (w 0x2ee01b80050176 0x50629f852503d9 0x5041fc876714fd 0x1425a81f30176) (w 0x2ee03d8037010e 0x2ec533838914d9 0x140f9808701c2 0x18641d540bb806e)) (q (w 0x207c1f987b90f3a 0xe9c4d789b1135a 0x20742d88a951012 0x1a9c205822d046e) (w 0x40c292884f0e92 0x1f5427582090daa 0x1e0c3758633091e 0x12d4267852706fe))) (q (q (w 0x14222853f08de 0x7cc05d807b006e 0xfe40b1407b98ba 0x1ec223852b089a) (w 0xdc00281f30a7e 0x198462e40059366 0xce40f9806113d6 0x31b2002c53f000a)) (q (w 0x178c3a74037983a 0x2ee32f88f880f7 0x1b9a002c53d0009 0x306c59940e18cda) (w 0x2c00688288283 0xdfc3754149801e 0x22c418e82468297 0x1abc5228a1a82c7))))) (q (q (q (q (w 0x68e00289c2832f 0x5ce0b9817105c9 0xe520f6c4fd1399 0x8ae36c81f38a96) (w 0x10fc478422d8dfe 0x59409a423783be 0x36e06d83130a2a 0x4d624284910b49)) (q (w 0x91e2c380050b19 0x2c82152c6c7138d 0xd6c14b42cf80ba 0xcae37f83258db2) (w 0x1d9219ac9d51341 0x1a0c326824d040e 0xafc33f42078b6e 0xd260818132849b))) (q (q (w 0x24c21adc62b052d 0xe2637f8ba91622 0x34a1cac61d0e8d 0xffa069c5150966) (w 0x162c5a98491042e 0x28e438381070a7e 0x319427842178786 0x3740548013100e)) (q (w 0x2dfa1d3c4ad099a 0xf6a1d5c5e90dfa 0xece08680130a9e 0x21c0c78aaf1689) (w 0x2f9c40343b38766 0xc2c1d383b30787 0x1afc33785e30622 0x13ec256865716fe)))) (q (q (q (w 0x13ec25683c287bb 0x274c41089c28787 0x153c36983db092a 0x1bfc37883ab0b0a) (w 0x178c1e183b307ba 0x12b427d85ed0a7e 0x10162a78bc487e7 0x270a1f9c3f3168a)) (q (w 0x2141018223033a 0x228437883ab094e 0x12b4025809706aa 0x30e434f81cd18c2) (w 0xe9c1ee86b50daa 0xb4c2f184fb0bda 0x18344e1409787e6 0x201c27885850e42))) (q (q (w 0xd5461c869f012e 0x14fc16986d50da6 0x13ec25683f3074e 0x17b437f86f10756) (w 0x25e2f183dd0d6a 0xbc20cecb5f12e5 0x5625680150472 0x1bc4101cb590339)) (q (w 0xaf421a42238a7e 0x1b1436389a486ab 0x23441dc82f087e7 0xfcc4da43b98472) (w 0x14fc36982230772 0x12b43908bc501a6 0x1b437886ff09f6 0x122425e801481a7)))))) (q (q (q (q (q (w 0x1a40ec8b2b0b16 0x8844da40158a7e 0x3f40808555002a 0x34c27884eb01c6) (w 0x1bc437f84fb095a 0x86c17f401585a6 0x6142c58b15071a 0xf0c24688a10a7e)) (q (w 0x540818b7b03da 0x1ad42f180970976 0xeac27d84ad0bda 0x561ee86ff0de2) (w 0x13ec1d383b30785 0x26d413683de812f 0x22436a839100be 0x15540c7810d0b16))) (q (q (w 0x17e07186f10dfe 0x2cc6028b591369 0x270a069c6f10dfe 0x1b54369823906aa) (w 0x1bc427d84ad05e2 0x154c1c541859096 0x2cc00580d30daa 0x1bc40378185020e)) (q (w 0x121c220884b07ae 0x25c1ec805f168a 0xc2c1ee83ab0aa2 0xcdc27d8a490d82) (w 0x25aa02fc53f002a 0x1ffc364896f1556 0x34e4da83df106e 0x155404b8a2b07c2)))) (q (q (q (w 0x93419e4107900e 0xf641eb81070ca6 0x14fc2c5818b071a 0xfe437888070dfe) (w 0xeac02f80971456 0x2924360830b07ba 0x17e00a833709f6 0x15542d884bd01a5)) (q (w 0x201c35183e1090e 0x4c05480ad10a6 0x153c1698bb90022 0x17c266853f01ba) (w 0x1bfc37883ab095a 0xc2c524833707ba 0x17e27d80150d82 0x100405983db01b9))) (q (q (w 0x13ec2568b45100e 0x133405680dc8153 0x63c278840107b6 0x1a8c05485d50b16) (w 0x270a054c4fb095a 0x201c201858b0c4e 0x12542668c4b10a6 0x1a7c2d385a90b56)) (q (w 0x153c29f86d50152 0x2924185805f042e 0x1bfc00a86c1066e 0x13ec25683dd0de2) (w 0x17e1b88952802b 0x252a054c8a91325 0x2982056c95f0d92 0x270a059cb970856))))) (q (q (q (q (w 0x6240cd40d39702 0x17ba06ec3410676 0x1b641058c1d02c2 0x41e15886fd06b2) (w 0x26420b0c6c912cd 0xd2c1434185949a 0x82e363895e83db 0x85e473800511fd)) (q (w 0x169410dc1650131 0x1a445d286548443 0x313a111c5e3055e 0x13ec18980db01b2) (w 0x8e6363898081b7 0x936274818f0ac9 0x13ca136c4ff1519 0x38c2aa881f07c2))) (q (q (w 0xa1e1b882e50dba 0xcf6034823b1525 0xbc21a5c6c70811 0xd2c4744355895a) (w 0xe3636389f88697 0x77c14f81c50285 0xeae2f38c088287 0x5221c6c38d11d1)) (q (w 0xadc0f343b38d96 0x3c006800b0c36 0x79c4ed827883cf 0x46447443b9861a) (w 0x2c00286f70822 0xeaa1ebc00f001a 0x14c41d5c2790a2e 0xd41d583b687b3)))) (q (q (q (w 0x22c418e8a1d0076 0xf5c0f3830b0772 0x79e006800f0016 0x11fa1aac4fb06a9) (w 0x2c0de43ab8a7e 0x79e0f3800f001a 0x20ea1dbc145107d 0x3c006800b014a)) (q (w 0xee425781768773 0x2c2cd83cb0fbe 0xee613c800d001e 0x14030833901a5) (w 0x34007800b0076 0x1aea1ebc47f01a7 0x1f7c1e582150a3e 0xedc20584cf0d9e))) (q (q (w 0x34c47483d713f2 0x34007800b0772 0x1841c640d38dfa 0x5da10ac0d30bb6) (w 0xccc3ef8a53020e 0xf140a2883f07d6 0x166c41d83cf03ce 0x34c2ed88450bd2)) (q (w 0x854007800d0016 0x2cd458482e481a7 0x1f743f083310f32 0x8562058a2901da) (w 0x166c57481c5034d 0x5dc10a83ad0cde 0xfac12a862d068a 0x1bdc1aa8845107e))))))))) (q (q (q (q (q (q (q (q (w 0x3c006800b0c8e 0x69e06981e7078a 0x69c4fc83ab01a5 0x2c01d803507b2) (w 0xe32069c00d001e 0x2c00682f1096a 0x15bc13c41a7801e 0xec45884f3034e)) (q (w 0x69e006800f0016 0x69e0d3850104f1 0x140dd83b311d1 0x34005803b063a) (w 0x6ec1d941e7801e 0x1e5a178c31d042b 0x64c5ed435583be 0xd9431983a30d0e))) (q (q (w 0x1fec3d586eb0dce 0x155417387950f26 0x1be41aa872f09aa 0x69c41f829f04f2) (w 0x2c00780d3002e 0x79c42281df001a 0x29e40e2820c86ab 0x17221c6c1df0f2a)) (q (w 0x6e411b43ab949e 0x18cc2aa83ab10be 0xd941b686e90dd6 0x2af40bb838d05c6) (w 0x3b407980f5075a 0x1ebc3d281df06aa 0x20fc14f82790df2 0x5c0f38845034e)))) (q (q (q (w 0x34005800f01a6 0x6e412c81188373 0x23a4006800b001e 0x2c1417241b9800a) (w 0x1f8419887990e76 0x3b41f584d70fba 0x178c1e28531108a 0x1afc35d830b0bda)) (q (w 0x2aca0f3c1a7107e 0x19bc099423787d6 0xb0c0f383ad062a 0x3400580351162) (w 0xc4435f4133801e 0x6e43f2813302ee 0x1be4007800d0016 0x19ec39d413384f2))) (q (q (w 0x1f7454a83310b6a 0xf3c51485490fb6 0x5c03d884507d6 0x34005800f01a6) (w 0x22c415683c501da 0x211200bc1a7107e 0x5c2cd8397042a 0xc740bb82ad078a)) (q (w 0x23a437c803b1162 0x20ec0d3883f000a 0x34007800b0a1a 0x145c298851b075a) (w 0x2b7200bc2790266 0x14c41e78c0b1616 0x3c005883b0196 0x145c1d68017001a))))) (q (q (q (q (w 0x1be4099850d0a36 0xce4045401784f2 0x34007801713f2 0x5c4fc847f0016) (w 0x2c0078112802f 0x13ca045c279001a 0x22c427f84c90696 0x34007800b0076)) (q (w 0xc240de8ae481a7 0xc74068834705fe 0x5c12d83651162 0x346007800d0016) (w 0x9e4099c35b0649 0x69c37a8278834f 0x3443ef86cb0292 0x3c005800511d2))) (q (q (w 0x34604589f9001a 0x5dc0058a151505 0x69c0b182c0834f 0x27e4002820501a2) (w 0x9e2068c3650116 0x9e20d3c249052e 0x207a069c83f01a6 0x6e65cf847908fa)) (q (w 0x6ec42281e303c2 0xb940a4817b0142 0x5640d386cb05c6 0x1ebc3d2802b063a) (w 0x3c00580d10076 0x144748af3001a 0x2074525808b13f2 0x96c355881b13da)))) (q (q (q (w 0xd3c0dc4159802e 0x4b40f0830f02ee 0x45c0dd83ad108a 0xb9413a81490142) (w 0x22c418e86cb05c6 0x1ebc01a87a50056 0x34007800b0076 0x207454d8a4b017a)) (q (w 0x5540c9881b13da 0x27e400288e915e6 0xe741cf81750116 0x1aac413850b01a2) (w 0x45e0ac801704b6 0xc242858b0f0259 0x1aac1d680bd104e 0x58c1a38be315e6))) (q (q (w 0x45c41882590fbe 0x3400580351162 0x96c0688205001e 0xd604589f9002e) (w 0xb8c1a781e11865 0x33454d89ed0a16 0x207440d88270a46 0x21143558af31722)) (q (w 0xc7436581490376 0xec3d787a50056 0x344006800f0016 0x22c4fc800511d2) (w 0x34a068c01704b6 0xd6423283ad110a 0x21b426183cf0a62 0x2f440e881b1496)))))) (q (q (q (q (q (w 0x96c01a8af30d56 0x3441358177002e 0x1b3c4744035801e 0x1f7c04589f9000a) (w 0x3c005800d006a 0x1aac082881c806b 0x1f7c0b1834715e6 0xac01a883104b2)) (q (w 0x3c006800b0f5e 0x27e400b825b040a 0x12f41d9402b8116 0x15440a782d311d2) (w 0xac41d854f0896 0x3c006800b000a 0x23a408c808b13f2 0x2c04589f9000a))) (q (q (w 0x8aa015c00d001e 0x34613c80358dea 0x23a4068811b0765 0xe4c10640d1800a) (w 0x1f7c12c81df05c6 0x206c3678a7913da 0x1ab40e282c71046 0xac2cd80d102ee)) (q (w 0x5c12d800511d2 0x2a6c007800d0016 0x5c12d86ad103a 0x3c08989f8802f) (w 0x9e400b800b001a 0x5c1788844802f 0x34007800b0076 0x22c4fc800511d2)))) (q (q (q (w 0x362b781408017 0x3e48686cf1209 0x11d200bc25d05a9 0xae1588359160e) (w 0xdc0b481ad01f1 0x2c0413082d300de 0xd6436c846d0562 0x1a40b480f8806f)) (q (w 0x115405584568077 0x4401d831f00de 0xd6436c846d0562 0xec19c80368077) (w 0x1b1c31d89a6806f 0x1b1c4d1403b8dba 0xde3c7803680d3 0x1baa068c0890721))) (q (q (w 0x34e0a386e90922 0x18442a585ad0895 0x128422540f98c1e 0x18440ff86970776) (w 0x44e5ad8924820b 0x2a08bc54d063d 0xc5c35f4119870e 0x145c28781150586)) (q (w 0x1b3c4bc411b8dfe 0xc5c2f18061025b 0x25343da8ac30d7e 0x27b408a84c10e4e) (w 0x52609689608283 0x180a0acc5010c05 0x25340a087b51586 0x32c161872712c2))))) (q (q (q (q (w 0x1e2c52c878513da 0x45c1a2813315ae 0x2c0a08dc11b0dfe 0x1b9415541418ab2) (w 0x2c2b9887e82c7 0xc4173889682d3 0xc145b84177805e 0x25dc0038982834f)) (q (w 0x264a0d6c90b1246 0x1b24367899f000a 0x6f62d38be88373 0x79e32d86590015) (w 0x1fc04180810015 0x26942cb89a680ff 0x1fd40c88b188103 0x2a041cbb10bb2))) (q (q (w 0x17542b241ff8cca 0x13c412684ea842b 0x16a420084eb0ada 0x24c463489728457) (w 0x26f2126c9bd12be 0x2b6c49d42598d8e 0x1b144d2425b926e 0x269c36589be84d7)) (q (w 0x9e62c1800a84eb 0xab655386eb161a 0xb061c183810015 0x1b62156caa7055a) (w 0x292c27c42c780d6 0x118424342d3952a 0xcec0c4839085e3 0x8e44bc41898682)))) (q (q (q (w 0xa9615289a68473 0x1c7a18ec9e71279 0x7cc08b434b857e 0x139430f820686ab) (w 0x17b430589b4840f 0x21c044838e86b7 0x4a61bd812886db 0x1fa1c6c1910015)) (q (w 0x112a1c7c4b9096e 0xeae307861508c6 0xeb634e84b7096a 0x184a1d9c6631695) (w 0xede34e860f0916 0x28021dcc2b10681 0x3421ddc709078e 0x15ac34040d1810e))) (q (q (w 0x15044da43c58c7a 0x181c41186ad1392 0x63c00543d78b72 0xafe15f807e87b3) (w 0xcda1edc5750015 0x14d427943378bc6 0xe1c35f849905e6 0x1be459985010ade)) (q (w 0x2ddc248824687bf 0x102637886eb0dd2 0xab455383df02c5 0x2cec280856f001a) (w 0x15cc1ed41638012 0xacc15a807e87b7 0xad65b686d88567 0x8b218cc319071d))))))) (q (q (q (q (q (q (w 0xb1a1efc11700ba 0x1b1c49842c786c2 0x2472208c92506c3 0x594155441f8d9e) (w 0x2ac0ae802a8843 0xac41ac87050682 0x2bc10083628057 0x1b42a58467050a)) (q (w 0x68a036c6fd02d6 0xad400280391702 0x167404f8511083a 0x1bc32982650d36) (w 0x1b640b586bb00da 0x2c4448d40398dfa 0x15644d1406d9266 0x20d44b6409f932e))) (q (q (w 0x5ae311815d964a 0x2c123865f0a65 0x1ba40c886e68347 0x91e057815c8403) (w 0x18bc1048623043e 0x30344d540398072 0xf6c577421f87e6 0x140ae40e781ce)) (q (w 0xd061b58966850b 0x24ea142c2851385 0x1c4c241ad835a 0x25e4492893d121a) (w 0x109637e84f6883b 0x68c100865102b9 0x1072218c0d30857 0x14fc030441d8d8e)))) (q (q (q (w 0x10de01c85db086b 0x6ca21cc6cf1345 0x2b5409684390222 0x2584088896a825b) (w 0x17a4096896312ca 0x10dc01c85db0bce 0x25046378928825b 0xe41e785db0bd2)) (q (w 0x96c52989228367 0x21b463f81b315b6 0x17a41e784c30f9e 0x25ec01c85e70bb6) (w 0x4b401c85e70796 0x77c1f588e4825b 0x24844c4894f18ae 0x17a4096898312ea))) (q (q (w 0x4b601c85db0bce 0x6ce401872f15b5 0x2ba412dc41f1249 0x4b421281b307d6) (w 0x6ce01c85e9086e 0x107e4a586cf12a5 0x4b421284370366 0x6cc21c896a8367)) (q (w 0x109401c85db086e 0xa844cb41b3825a 0x259449d89511246 0xe42ed85e90366) (w 0x10940a4812d084a 0x10dc01c85e7025a 0x185c54d87d0825b 0xdc42cc88d90f22))))) (q (q (q (q (w 0x25f44c081c503be 0x6ce49b891f129a 0x7145dd840f0b71 0x1e4454a81df15d2) (w 0xa863ca833114f2 0x10dc01c85e90822 0x2c2c509440f828a 0x6cc207891b00da)) (q (w 0x176c2f3812d028a 0x2a5437e80390bd2 0x10dc18e87911536 0xc72036c12d028a) (w 0x1b1c492431d886e 0xe42f483710f62 0x744149440f886e 0x179c207824d084a))) (q (q (w 0x17a42ed812d028a 0x2cc42b4424d8072 0x17a448d81c5084a 0x9344af80ad0072) (w 0x17a42ed85e70366 0x1b418e86fd0072 0x1a2036c12d028a 0x26f401c85db086e)) (q (w 0x176c096814500da 0x99408240698072 0x18b449d406d84be 0x265c4b28c690542) (w 0x2b64bb89511246 0x1c9409384050999 0x1afc0348555100e 0x145401c86fd15fa)))) (q (q (q (w 0x1a8c34c8494820b 0xa842cc412784aa 0x268c4d5893d03be 0xa4a096c92512a6) (w 0xd840ef82a10b32 0x279c01c85e9079e 0x176c21b812d0416 0x4b412c80390bd2)) (q (w 0xe42f485db086e 0x37e08880de8367 0x56c3f78b57093d 0x1c0e2890d0b72) (w 0x24944d1893d079e 0x7141eb420b9326 0x2524498857b03a2 0x17a437e820b0d8e))) (q (q (w 0x10dc01c85e70bb6 0x15ea105c1b30982 0x82c5ca824d8d8e 0x17a426086fd0366) (w 0x243212ac0390bce 0x954492893d000e 0x2e5421b80390bd2 0x1e37e81b30416)) (q (w 0x2d5c4d681111329 0x1bf457e8111895e 0x1c21b80390bb6 0xe42ed81108367) (w 0x2d62088c007086e 0x82e0038037086e 0x26f448b842712bd 0x17a437e820b1262)))))) (q (q (q (q (q (w 0x6cc1e780390bb6 0x82e00380370166 0x6ac50e84df0d45 0x200419381cf035e) (w 0x82c1838a9f055e 0x17a437e81b30222 0x130400380390bb6 0xe42f384370472)) (q (w 0x179c21b8148800f 0xf2c4bd41118072 0x6ae01c85e70222 0xdfc17d818f169d) (w 0x63e0a5830d056e 0x19740d181c107e9 0x67c15a84670d2e 0x17a415780bb0dae))) (q (q (w 0x150c0a284370072 0x10c437e88650626 0x130421b86fd0a86 0x5720cfc007028a) (w 0x10dc03485551502 0x1b6434c82b4835f 0x56c0b584370dfa 0x10dc37e819f035e)) (q (w 0x68a0b5c0070982 0x15543eb84450706 0xf2c083818f00d2 0xe42f486fd02d6) (w 0xe820b5c007028a 0xdfc2aa86e90c66 0x6b435f83170296 0x1bf41e581070a3e)))) (q (q (q (w 0xe42f385db0bd2 0x6ac00381450982 0x37c0d6410782d6 0x15541ed851f153e) (w 0xe42f385db0bd2 0x5ac0d581450982 0x37e00386fd0176 0x37c3eb84450231)) (q (w 0x1c01c86fd0176 0x6bc257842a81bf 0x51408380df01a6 0x1e21b86fd000e) (w 0x3c1cb81b912c9 0x176c2f38097086e 0x179c21b81490072 0x10dc2f4825b0072))) (q (q (w 0x2bec21b841f0072 0x26f2007c007086e 0x1a404f80df835e 0x176c0078989012e) (w 0x1c21b80390bce 0x3240a2824c801f 0x1a3c1d8803f0f66 0x24844c4894f1212)) (q (w 0x3c2128975130a 0xe42f385db0bd2 0x2bea007c007086e 0x3c01b8007086e) (w 0x32637e862c812f 0x3c37e862d012d 0x35404f8068801f 0x10dc2f385e9009a))))) (q (q (q (q (w 0xe42ed8989001e 0x12b40824097800e 0x25c06f409f801e 0x17a4026809f01aa) (w 0x262421285e7001e 0x25e00380390bb6 0xccc4b183cb130d 0xa842b440df87d6)) (q (w 0x51457e89911272 0x24844a780df1306 0x179c2f486fd12ea 0x25c00780070072) (w 0x10942a3809c81bf 0x37c01c85e90bb6 0x4b204ec8050f32 0x18cc4f5819d0ab2))) (q (q (w 0x1bf4056809d0e76 0x176c2128097086e 0x27c06a80690aaa 0x17a42f3804d001e) (w 0x10940a480df0072 0x10dc01c85e701be 0x138c08c80e6801f 0x2b6c2aa8a8080d3)) (q (w 0x1e144368b6102ba 0x268c49e89930226 0x176c2f480c90d9e 0x2b5408884370072) (w 0x258a04bc007086e 0x27637e80070c5a 0x188c5948295082d 0x25b4319876d0f76)))) (q (q (q (w 0x15640a08b1d1562 0x25a201fc03f07d6 0xfc0ce80bb00d2 0x2da4482809d118a) (w 0x259c4b5896312ca 0x1bf40888097123a 0x10dc01c85db0bd2 0x261a01fc00f000e)) (q (w 0x1c01f83cb084a 0x10dc2128184807f 0x1a601f8145000e 0xe9c1e182ef024d) (w 0x2bec27d84ad0d7e 0x10dc01c85e70bb6 0x3c01f8b95000e 0x28da01cc0690dfa))) (q (q (w 0xe454f84fb149a 0x1bf401f84cf028a 0x1e0078007086e 0xcd2007c1ef140d) (w 0x2bb44bc4039896a 0x1a625a815c807f 0xe3c2f184dd0f89 0x11a41568068812f)) (q (w 0x2d40fb40698de2 0x12dc50585830b02 0x8f41d6409d8972 0x87418b409f871e) (w 0x1ba435d86bf159a 0x136c2c1800b0de2 0x2741c786a10d3a 0x1604505409d9416)))))))) (q (q (q (q (q (q (w 0x160446a409d813a 0x13cc17986be815b 0x22f40a38c6a816b 0x2d205dc56f1546) (w 0x1b9c05d8b8b091e 0xe4280856f001a 0xe3c034809d0de2 0x21c110400d896e)) (q (w 0x17ca034c4070902 0x59404ec5a50942 0x2ec04c809c8177 0x26204ec5010d76) (w 0x1c05dc2ab0842 0x1a4279810b013a 0x140425b86bf0616 0x60c155409d8dfe))) (q (q (w 0x2a06fc0bb0193 0x139c08584430522 0xdb406f86b505fa 0xe3c0fd85010d42) (w 0x86c09a40e78bb6 0x1ad422180bb020b 0x205417c84e70216 0xe3c0fd85010d42)) (q (w 0x1bfc05a40bb8bb6 0x2ec07384290806 0x341c7809d02b2 0x12d420e409d8a02) (w 0x2d600684ad0af6 0x12d42f1841d0af5 0x2ee0ac800d095a 0x1a427981810219)))) (q (q (q (w 0x12e425b85e90dfe 0x56405d809d0a02 0x1afc38185f280d3 0x2ec0ac8069062e) (w 0x2b12034c501013a 0x27c5cd8c7d15c6 0x27625a84b9071e 0x8740da8231052d)) (q (w 0x2d40f586ff0d7e 0x14041c786a10d3a 0x1a42b685710016 0x3413f406982b2) (w 0xc341a4400d80d2 0x1a628484ad0972 0x279a04fc56f0dcd 0x12d449e894102c6))) (q (q (w 0x1f205ac6ff000e 0x45c14b80b918ee 0xdc4364817f068a 0x25cc05c829680fb) (w 0x7440e2879f068e 0x12b425a86ff00fa 0x58c2f9407d816a 0x2d637f8159000e)) (q (w 0x4cc593407d80fa 0x249449886c9123a 0x2d437f84b500fa 0x2cc1a28a9c80fb) (w 0x218c4ac8133022e 0x257c14f83cf038a 0x253c4a689331236 0x13403484ad00fa))))) (q (q (q (q (w 0xa9405a800d0dfe 0x12d401c8007016a 0xcdc37f89ac8073 0x3428480391752) (w 0xcd437f852e8073 0xe42de800d096a 0x1bfc28e40698cf2 0x3428480071362)) (q (w 0xe603480390b7a 0x14b45d486ff1361 0x3428480690072 0xdc229893c801b) (w 0xe636589250c6a 0xd0c1ae80b1029d 0x19cc55a828b109e 0x52c374849116ee))) (q (q (w 0x2ba034c2b706fe 0x20e44bc85ed0c16 0x11441a586191326 0x57436589a304ea) (w 0x25e41b2823680fb 0x195c05489930812 0x19bc1ee85470153 0x1a413a807d130a)) (q (w 0x1b2c4d1821f0de2 0x114c492407d82ba 0x268c49e807d0163 0x57401b82750d96) (w 0x2d6259876680fb 0x87c37881431255 0xdc4a1800704ea 0xf6c05740b982ba)))) (q (q (q (w 0x1ba4073c3810177 0x57410f86f113d6 0x7e00f852e820f 0x20e44bf85ed0c15) (w 0x18cc123832b0c2e 0x11441a58999020e 0x26dc4ac898b0172 0x2d400380690d96)) (q (w 0x2d60ae821f0de2 0x268c4a9863500f9 0x1bc40348275134a 0x2d4003815d043e) (w 0x70c0a7833e80fb 0x2ddc005828b00ba 0x1f437586e90922 0x574003821f0de2))) (q (q (w 0x21cc2808992816b 0x2640058bc1026a 0x1bc41b283830702 0x2e64868037127a) (w 0xa2c3c38345067d 0x15541ed8b2b1326 0x2e437586e91676 0xcac00f806b121a)) (q (w 0x1a44a98037127a 0xe405780070de2 0x268c13a807d130a 0x1c378806912a6) (w 0xe60ae821f0d96 0x1c33783dd0151 0x2c44a989a30de2 0x254c13a89a30c6a)))))) (q (q (q (q (w 0x87c00386f100d2 0x57401b86cb127a 0xe601c85470072 0x1f60ae8547015d) (w 0x2662054c039135d 0x2f0409a850110e6 0xe0c1c080990016 0x1ac05a891306ca)) (q (w 0x24ac054832b003e 0xdc4a182750286 0x1a44ac807d1316 0x26dc003815d0de2) (w 0x2a01cc039043e 0x2a94070806b8706 0xe4073807d8dd6 0x2660ae821f0de2))) (q (q (w 0x1f404c8b0d0175 0x57410f86f10072 0x1419c89c28073 0x16ac03f40398072) (w 0x98c0e9407d8b52 0x12c40258aa11596 0x12e2f1830b0502 0x2665d884e91029)) (q (w 0x14d415c82bb0105 0x100c5bc8191046a 0x262041c509139a 0x1a7c11a40998ce2) (w 0x100c04c81910106 0xc342848b79139a 0x1a84424838e8107 0x20e18681030106)))) (q (q (w 0x1f42e580fd09e1 0x36c2d08b1280fb 0x9ca04cc3130a12 0x154418f40a981fa) (w 0x2bf205ac3fb0163 0x26602680d50132 0x20f205cc4ff10a1 0xafa05dc00b0cc6)) (q (w 0xf9405d40d5857a 0x1ba433483da8177 0x5a206dc6f90dd6 0x1be406d83830702) (w 0x21ec1c3816881c3 0x2b6c076890681cf 0x3b610c8c5909aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,188421),(1,14942159955973048942596),(2,2089179),(3,2040049),(4,1153058409308496073),(5,13825851550),(6,1121514518876848308),(7,8523413693780588830883),(10,136903627808937),(11,6936804533563976671400),(12,1153058409979584713),(15,77380440014875344044892313),(17,169328347734036),(18,188186834760201105790816354310),(19,195717969240100),(20,140203706294462),(21,981887535252062372),(26,140203572076725),(27,16711639221),(28,2040042),(29,115461271192207011437330494),(30,11584834533905645518874),(31,107602441626900188975808597),(32,188022327468054),(33,89470251041299820634734616),(34,145140367032329),(36,11275534473),(37,616563962963247929968853065880),(38,13423149193),(45,15089778950057228369924),(46,1941693),(47,981884782848458815),(48,136904634491092),(49,1720444884026581023),(50,631419243434550894427630411830),(51,1062978720179380399),(52,633902377990606257510097051831),(53,1148531167496462510),(54,348489191548211871577501004676534736625820),(55,13691617436),(59,14942214005766452543494),(60,130306356609221),(61,1153058409308135593),(62,70428452410750080338509977),(63,13020446866),(64,8855491117548277809188),(65,1121523315238166681),(69,113261375897727),(70,1153061708111864030),(75,9445854489054528823465),(76,75263491484806059574755481),(77,1121525514932805819),(78,71032620118606270661353630),(79,1153061708313141463),(82,382846104460763177),(83,1878015339741216787),(84,1040456322921996439),(86,1153061708514386127),(87,1835195),(88,140753260683452),(89,139650460467263),(90,140753260683451),(91,116558635663509),(92,1013428127551529110),(93,71032952232065437472727198),(99,4169450583507002105897),(100,5192891137763953291644848660013215),(103,6937297221330591185111864796446741),(104,139651869827254),(105,1153061706232447158),(106,13020651699),(107,8301940156211544694937),(109,1148554809949561022),(110,76775607935975732257636522),(111,5192891137763953291644848660013208),(112,1148554809949561019),(114,175925887361063),(115,9445881512851987226807),(117,1540281106178498585),(118,846820508001935232747468210263),(123,846835010425752607643494711314),(124,71939794188742848924991658),(125,873798943896707223),(127,1612350795918270511),(130,77380071012432177653858456),(135,72544035516921255206125680),(139,140753260781756),(140,1148531167496429742),(141,75264303254135287035895833),(148,8670811988391068295322),(149,64986552030362042941857945),(153,140753260781755),(155,67103316034430050057502878),(159,22818234453),(161,77380660803777245485637673),(163,113812272791734),(166,102816485244949),(171,175926021586973),(172,136904768757975),(173,1153058408905498777),(174,15705260218),(176,119859250716762),(185,170427993563167),(187,20805238791),(196,76773726363573865208463530),(203,572023680512278583),(204,1297054836638056472),(205,1144045709810909342),(206,139652607983742),(208,14093884491595019575358),(211,7932955736241769693337),(212,8191322758109136674969),(216,1148554809748234456),(220,14362001467),(221,1148547113099509926),(222,1085496718383702182),(228,14499375053308271304738),(232,1144030867007455301),(236,15906726044),(242,10846928735012546469922),(243,132507192058014),(244,3088681),(246,14499483149046451929092),(249,15101042869),(252,193134968324319696343904960528),(255,1076489519061647518),(256,140754603065503),(257,17047437498),(259,61151708623732727290889177053299605508),(260,1794220),(266,8560329705974935371934),(267,8456454161),(271,17047568602),(273,9187518998431061680297),(274,1441218408460304429),(275,1153058408234557609),(276,14362288135),(277,70126220946839223790092483),(278,136905037193397),(281,71335294344894647226482863),(289,25691703047370650662649864),(290,1540282755446333513),(293,1342130966160039973),(296,1657386792661942317),(297,31243054231884714816412463866459928886580703444996),(299,175929175818285),(302,11476992165),(307,1657386792662163497),(309,128657491222618),(310,8523409194030191943830),(312,102761830924513524303659014),(315,1333126515751460900),(316,1148540514956066990),(319,2080992),(322,1917114),(323,7748648056709221968883638501957687),(331,1843372),(333,162730741145638),(334,2292105426830165765949484571869188),(337,572023680713678886),(339,77380661380308926557708457),(340,6912925703),(345,13020602547),(352,140201558532283),(355,1153053461707137181),(358,229251731496980),(359,140751784091829),(361,126034501574380119990075398),(366,6936804533563641110676),(373,20669964333),(374,6936839128509930887525012957429764),(376,14631395527),(378,66527836299302),(396,8781708643209840148667),(397,22952984583),(399,140753260478620),(401,9445854489604351402137),(402,140753327890619),(405,136905037193403),(406,8302039254095380144290),(407,1540282755446136863),(408,3481959),(410,1835226),(414,1071985919098577069),(416,981886981871714367),(422,1387155418434150429),(423,1441321209710420013),(425,188185324230183448801647394820),(426,140753260781749),(427,855786745685713044),(429,1144051208040030334),(436,1720444883556876335),(443,1612358492499927119),(444,122106156644342787438133278),(452,6247611106728605742460878182645813),(453,139650796044470),(454,122609372487854),(455,14430134434),(458,14315182367881767813124),(460,15089787958356128956422),(466,21475328017),(468,3023129),(469,71939757254718455763452074),(470,8781708643209840279722),(471,13209309970786117189679),(473,8671010170416655884454),(475,1062978718837366954),(476,846779546430947482),(477,7971157823259966379557825250639876),(480,8781690621113876734121),(482,13578415989046484197455),(485,16175079611),(489,11953868503918762827842),(492,122609372348567),(493,140202833862830),(495,1153058409576931509),(497,1540282755446284355),(499,1121528813870391512),(500,1612349146651025481),(505,15705260159),(511,8781690628810659405990),(518,170428262178838),(524,544997684701659177),(525,579387977797812130688010534940),(529,61151384105179070044934180040396210182),(532,927846539149631651),(535,5030631862445380626379100524970136),(538,16711991515),(540,126458467762235),(541,2555858464789129534723152861593606),(542,66524480446484),(545,1071983718196240547),(548,170431214968879),(553,4169459613245909671977),(559,581897108391433735659549286578),(565,10330559516384881221640),(570,104466155479210),(587,24025817095),(588,140203706294494),(589,1513254010252525640),(596,9445881514501926084833),(597,1148554809949610209),(599,16175079605),(607,169330495365149),(611,1531283802394238996),(613,1121499673590669476),(620,999917878962077719),(624,1144036913717919918),(626,195720653479981),(645,3547457),(657,8120868932),(663,77380440014875344045146265),(666,131404995747998),(667,162739801882641),(672,136904298651801),(673,1148554809278111897),(674,15101239468),(686,64079857656643871470452887),(691,7010587002960048496790),(712,66526292525078),(713,9372026984762365821119),(715,66528037658660),(716,170432825581606),(721,1396185709312139289),(733,1603340846676647972),(735,1657386792527847503),(739,21475344401),(742,12949956637506920382468),(743,1153061707239088287),(747,69823657410009292986499225),(764,10920981438528873594905),(767,1333127614860410888),(768,1612349146651091011),(770,1441214006856900640),(771,3481957),(772,1144006672785481777),(773,136904768757961),(784,277331515939561721611654660100),(786,188023938146383),(787,1004406083547447455),(788,311989605208896916046913601542),(792,11806425146921314607145),(802,1148544913472184495),(806,195720317820963),(837,544997684701651024),(840,1040432131384615062),(859,1067452629435916436),(860,10330861246014371799048),(898,102816485245076),(901,27985281060),(902,14647012050793696116740),(903,14794631044877875544068),(904,235235811468354868127023104006),(905,8120868937),(906,8121057316),(907,66527701671977),(908,1612349146650828835),(910,66526158168089),(913,3252489),(915,186922681573396),(916,14610163604140780027908),(917,1751969531393949754),(918,14942204997467551956996),(920,14351918195407746891782),(922,14610172612439680614406),(924,3547417),(925,1612349146651091017),(927,3416379),(928,3252501),(933,3449113),(934,1121500773102297254),(936,3416411),(937,3186971),(942,22817710157),(943,8523409194030192017609),(949,3252519),(952,3449129),(953,1612380483202375750),(955,3547433),(956,3186987),(961,1148548761762881719),(966,3547445),(969,3449143),(972,3547447),(973,3383611),(976,71032730672951778725888163),(979,8120868941),(982,1657386792662171689),(984,1396172513494884393),(985,2029326516585909895176),(986,1396163717200535577),(991,207264250781718),(992,1540282755446349903),(995,124258908332213),(1004,8781713157805590405283),(1013,1044962122310475815),(1014,1333099027826548774),(1016,7859128224800700661913),(1017,66526762426390),(1021,3481969),(1024,569516497928940579173858312344),(1031,968374537346662553),(1039,66527836299334),(1049,3383679),(1061,100065961246871),(1062,1058472920119468213),(1066,3481929),(1069,569483248557709473859642834972),(1070,2089281327771039405301756061679620),(1071,2089303612203088261587729672962052),(1078,3383639),(1083,8855513644349823500479),(1084,8781695141208057634985),(1085,1153061708111470767),(1098,65289410679062857111486612),(1100,8302003222551192854681),(1102,855784546662473897),(1108,8043600154838470156311),(1126,1531399800871174173),(1136,88255385108873683681992741),(1140,981897980142665818),(1144,1612349146650828841),(1148,1153061708312797359),(1150,1657386792527724585),(1152,195720653414436),(1222,881445952104505549421138804742),(1253,8523301092793580413097),(1255,8560329705973257412771),(1258,1835099),(1259,14462598659850004201478),(1260,102266661724212),(1262,195718774595620),(1263,128654940790836),(1265,66527366266918),(1266,1297054836503805975),(1268,66526762426438),(1270,3383607),(1271,3088695),(1272,66524614680614),(1278,14351864145614343290884),(1279,1612350796187099174),(1280,14499483139698522718212),(1284,1396163717401862169),(1286,17181794485),(1291,131956026589296),(1292,227056533954630),(1293,1720444884026638391),(1294,1121496924677259414),(1295,495452589698752585),(1298,66524480446500),(1302,1540287703517159503),(1303,51509674140279809521450803599419424772),(1304,1612476689999913039),(1305,2433145),(1306,3514697),(1311,195720318197837),(1312,3088753),(1317,3416405),(1320,927843789497942074),(1335,968380583385440407),(1337,1153058408234655928),(1338,1153061708514517182),(1340,3481897),(1342,128657088274516),(1344,1148554810352296158),(1345,104466155479194),(1348,3088705),(1349,3449209),(1352,3514649),(1354,3416421),(1357,3416373),(1359,1153058408301519029),(1361,633902377437122862257100210328),(1362,1153061707843354831),(1365,1612358493171146822),(1366,2916357),(1374,1153058408301502617),(1375,77380144830941916288123055),(1378,1058450378654703779),(1380,9445854480257496055977),(1384,14228742341),(1385,7932955736241568293017),(1388,195720251088973),(1389,1540287703718486089),(1391,195720318197833),(1392,186922681409561),(1395,14315015698961427202052),(1397,8523251546600273944726),(1398,1603343596932210761),(1400,169328750534692),(1401,8120868884),(1402,170430141227039),(1403,1387155418031357977),(1406,1153058408234393753),(1416,169328817643561),(1423,1148544913472151727),(1424,140753327792309),(1431,170431751839791),(1436,1058450378587521197),(1437,140202833797310),(1438,65289410679062857581273236),(1439,1153061708514156719),(1441,1071985919434211494),(1448,8523251548799699968169),(1452,14631256191),(1453,169328750534697),(1454,1017928978265587907),(1456,17047437371),(1458,1153058409308422345),(1461,1441214007326769193),(1463,1657386792661942313),(1466,9408915964910835785879),(1467,1080995317913796767),(1468,8191327264458147291289),(1470,77077544364569200577241246),(1471,1153058409375523029),(1474,1040435979809628329),(1476,1076489519061254295),(1479,1153058409308414153),(1480,66526158168083),(1481,162730472669201),(1488,1477227411921223688),(1491,1071985919501590694),(1492,1153058408301404313),(1493,1540282755445858323),(1494,8781690634858913095846),(1497,544992183921860649),(1498,12101964876264102830088),(1499,12101964941685715771400),(1501,1333094629511577608),(1502,162731278016519),(1504,140203706294479),(1505,186922681409565),(1507,11806425148020826218537),(1510,9777116656828877504516),(1512,13134590733973505613865),(1513,22951944199),(1514,7010587004609718722710),(1515,162731278016529),(1516,202317723713553),(1518,1148531167496462499),(1520,10330559516384411435016),(1522,180333329285137),(1526,824258248618221716),(1532,918837140468826260),(1537,544997684701659216),(1541,382843355748802585),(1542,139653681234011),(1551,1333127614860410916),(1557,1153058408234295449),(1559,8338901217047823794363),(1561,1724175665335251888982071854546948),(1568,4685981958108659228713),(1584,846777347407683748),(1585,106663500800151),(1597,13577312604388932247593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2105252 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126207ec55b065d 0x53a082c6f5020a 0x4c0a740118022 0x41e15d807e8027) (w 0x1fa055c0ab00fd 0xae4083407f8212 0x69a084c9cb020f 0xadc094410d855e)) (q (w 0x26e04d80388223 0x4aa089c4b70455 0x12dc09b41278572 0x19616f80648253) (w 0x3b2095c10708bd 0x1403440ed899e 0x4b602c820680d3 0xeea09ac50316f1))) (q (q (w 0x4de2db85b5037e 0x39c43d83db0dd5 0x40413641418dea 0x7c419641458ae2) (w 0x5261c7880f026a 0x4260fa81090601 0x45a0a5c63b050d 0x153414b854b00da)) (q (w 0x1b600286230ca2 0xa5c12f8bc101f1 0x1d6a07cc117000a 0xe7c0798199026e) (w 0x142c57a8a0905ca 0x209c0e38a9513da 0x1aa438a881d1036 0x4de42c88d71136)))) (q (q (q (w 0x24142a3811b12c5 0x4dc4b884ab003e 0x283449a80c7123a 0x252c08b834512de) (w 0x15bc1b289650282 0x7640a886e70dd2 0x7e03680f90c2e 0x27f2063c53d16b1)) (q (w 0x5b41ca873107da 0x3142e0898d075e 0x10f44b58a51037e 0x19843348667144a) (w 0x45c00f83450c66 0x2a6c198850b097e 0x20744118827152a 0x216446b889b0d52))) (q (q (w 0x1b44b78a0d126a 0x258c06389730dea 0x146c5d441378a8e 0x46c2298905123a) (w 0x151c4b5863312c6 0x4dc4b884ab003e 0x28344b7894b126a 0x25cc37a806d0282)) (q (w 0xa9a00fc285018e 0x7c4b4411b8bd6 0x2c616780b0826f 0x12a06dc0e701b5) (w 0x1bfc004404b8446 0x39e32483e88013 0x53e63181870025 0x53e0a781870021))))) (q (q (q (q (w 0x58e34e89cf071d 0x13ac08080a90429 0x13c2054c16309e2 0x15c4005410182c6) (w 0x16a42ec41658ada 0x5a6221807f05ee 0x5ec00085cd0ac1 0x2cfc1ed86e68003)) (q (w 0x160413c416b8df6 0x6060e287b282ff 0x4da0c1c06b0dd5 0x17b40d841858d92) (w 0x32c4c241878a2e 0x38401c418f921a 0x1b3c3da890c81c3 0x38409b851b000a))) (q (q (w 0x16d20cfc7e10f32 0xfac39d84130cf6 0x253c4a681a3879e 0x2a5442a8331033e) (w 0x143428b87db0fba 0x26143198a1e833f 0x155436786e712f2 0x285c37c819f01da)) (q (w 0x145c28680e1026e 0x1421c80050a36 0x3b600380e1026e 0x1be407680db0071) (w 0x38409b85010372 0x3b4255803881db 0x24315867281db 0xf6c37380df052e)))) (q (q (q (w 0x34c11680070a86 0xdc37c80ed153e 0x80447c800a81a7 0xe041ed40df9782) (w 0x3e20cfc6e90dce 0xe437c811700ba 0x3e637c86ea80bb 0x2ddc0a3815b0209)) (q (w 0x41607686f910ee 0x254c49281431279 0x36c08786cf1346 0x34c0708137020a) (w 0x1400c8b65030e 0x3e414880ed0df2 0x19a401c401980ba 0x17400c80d387b6))) (q (q (w 0x36e54080388033 0xe2064c0870191 0x36c064800b0cce 0x3b437c86eb0522) (w 0x174069801900ba 0xcac05281368033 0x15b4227405d8c2e 0x11b427580a5877a)) (q (w 0xc9403c8c2f0802 0xd144b981170a7a 0x1fe43c6838916b6 0x7144c8805d0b76) (w 0x644c089491262 0x140437f8c2b001a 0x13ac5ae80a480bb 0x1e40998c2f0802)))))) (q (q (q (q (q (w 0x1bfc28083250136 0x1f42a3805d030a 0x340ac86ff0a5e 0x49c0a4400d8a02) (w 0x140437f8abc80bb 0xf6c0c1400d801a 0x67c335866d00f3 0x179443c407d8dea)) (q (w 0x29637f81328137 0x3264d386371349 0xcec1be837b0015 0x36e052803881a7) (w 0x38609b801916c1 0x2d8400f86ff0169 0x67205ac0390032 0x2401c80a5086a))) (q (q (w 0x54c117803c8013 0x1df41b189e50492 0x27f400181670eb2 0x38c0798193025e) (w 0x10340eb81db0736 0x344af80b3133e 0x83448b85410a36 0x1e6c3d480270bf2)) (q (w 0x2a6c3038a7913da 0x7145ad87890f0a 0x4dc1a28949053e 0x1bfc052811707be) (w 0x24c402688811186 0xe42fb80091302 0x1c4e340038cf2 0x10a001c9b50006)))) (q (q (q (w 0x71448087290e46 0x1a9c52086888013 0x208c42a8be4801b 0x2d429d89b4804f) (w 0x2940ce403d936a 0xf403089b50072 0x13637f86bc8087 0xc02185e3136a)) (q (w 0xd1c06d89728087 0xc544a489171816 0xc0e880430622 0xd6c01e8991136a) (w 0x2e2417e40038006 0x23da01ec5a70bb2 0x2b7c46d85dd001a 0x237c2638093012a))) (q (q (w 0x2a4409288c701b2 0x20744128a951496 0x81429b80910d5a 0x3605e8b93011e) (w 0x10e3548a890749 0x193c2ee8bb70bb1 0x2ce2d3808f012a 0xfdc0dd86c911fd)) (q (w 0x2d615882b311ae 0xb6c06dc3450085 0x2cc2fa80b501db 0x34356882310aa) (w 0x8445c981d5036e 0x814049808f0a6e 0x1aa44118a790d4a 0x1f0c285839a801b))))) (q (q (q (q (w 0x63401e83e1082e 0xc1c50e834506ca 0x25415784cb0e9a 0x2ce049808f0122) (w 0x231c06c872711bd 0x1f0c5258739024a 0x2f404780910f7a 0x1a141d48124816b)) (q (w 0x176404c8633118e 0xf3c2d983e111be 0x2f405a8be5082e 0x24c0478091012a) (w 0x236c0db80b30b4e 0xf3c05888de8133 0xe6a05ac8db17ca 0x1ce4285812305c2))) (q (q (w 0x1ad446380b50f86 0x24404c82d90626 0x176c47b8093011e 0x236c0db80b311a6) (w 0xd9c1cd40998bc2 0x1f0c28580930122 0x1acc59040b5868a 0x17641de84cd0bfa)) (q (w 0xefc1e783e111be 0x235c05a8be5082e 0x1a8415882b305a2 0x23c04a83450132) (w 0x6dc05988d30b4e 0xa04cc5e111b6 0x1bfc08b40b38d92 0x8445c9809911d6)))) (q (q (q (w 0x23ec1028093011e 0x18cc5ec4099801a 0x204c20b83e10bb2 0x2643ba8771146a) (w 0x23dc2d3808f012a 0x23ec2f088db0bb6 0x1bfc4754099801a 0x2f941e788df0162)) (q (w 0x7541088775146a 0x236c049808f0132 0x26600688fb0bc2 0x2d6c46b80a511d5) (w 0x233c29b876f1536 0x3447d82050132 0x26637f83de801b 0x2c647d8a3317ad))) (q (q (w 0x29e410881d50379 0x24c04786a91046 0x2d600388fb001a 0x29e45ec87eb0421) (w 0x23c35488230ff6 0x23dc00685a70126 0x82417840d9816a 0x18cc19e85d10c1a)) (q (w 0x1a245ec88d70c2e 0x1dc454d881316b6 0x25446785370ede 0x23dc2d382050126) (w 0x23aa006c00d016a 0x36447d800d0132 0x1aa40f48b92801b 0x2d61a283a48133))))))) (q (q (q (q (q (q (w 0x171c1b886cb042d 0x2d416a830511a6 0x2a442858125118e 0x2443538825104e) (w 0x1c4006841b011e 0x1d40298073009e 0x2d607680bd00a2 0x3405a803911f5)) (q (w 0x3660068038816b 0x2d4076c8cf0162 0x2d40db8098816b 0xa1204cc0d911f6) (w 0x3b404c800d0562 0x26636388fe801b 0x38205ac1df11a5 0x235a06cc039014a))) (q (q (w 0x81429b80370d92 0x18ec5ec88130ee2 0x3442d800711ee 0x14403a804f00a6) (w 0x6447f807100e6 0x64475400791d6 0x1c058403791fe 0xc1409288c68163)) (q (w 0x2a4416d82d5017a 0x1aa40218825068a 0x1c47d808f0122 0x233c5c981b7055e) (w 0x1c51988fa8087 0x84402180b4800f 0x24c04780b1000e 0x13c029800d10b6)))) (q (q (q (w 0x1c4039805100ea 0x3607186b8800f 0x10e3f881cd0a89 0xf5421683e10b21) (w 0x1bc07180fb0946 0x146402380d70262 0x9a037c1cd0396 0x237c46d86a7079e)) (q (w 0x9c0378bec804f 0x1c465805d11c6 0x23fc0a088f2804f 0x2f457988de80bb) (w 0x232c1578043004e 0x17945da4027800e 0x169c2ec887907c2 0x18ec47988ef03ea))) (q (q (w 0x232c04780950c6e 0x21545ec8633000e 0x36c16b40438ff6 0x20945488125017a) (w 0xc0c04780910d62 0x231c15780071196 0x13ac0e5838e80df 0x23aa058c3f90aba)) (q (w 0x232c181806f004e 0x1b3420d4027800e 0x10c4ff805c80df 0x1aac411833111d6) (w 0x232c0fa885b03aa 0x1d40278053000e 0x10e038807300a2 0xd1c46b83cb11d5))))) (q (q (q (q (w 0x1aac413850b074a 0x23da02ec027119e 0x32021c05d0086 0x24417c83010612) (w 0x10c00388cb011e 0xd1c1b288d7056e 0x2a4428583a50746 0x233c3558825104e)) (q (w 0x360498091004e 0x9e3578a890b8d 0x1bd43438633033d 0x208c46b88ff0ff6) (w 0x9c354836706e2 0x344698093012a 0x1e2021c8f711d6 0x1bec0b58b3f0cba))) (q (q (w 0x235c036806e80bb 0x14c027805100ba 0x1c0403a807300e2 0xdc401340438086) (w 0x34469804311fe 0xdc47d400d91d6 0x11ac46f4027801a 0x1e4c2d188e3002a)) (q (w 0xdc41d187ab0e96 0xc2c46788c711a6 0x23c0488311062a 0x232c00688fb0126) (w 0x23aa00ac027000e 0x23ec00a85e3009a 0x1e00388cb001a 0x18447380190131)))) (q (q (q (w 0x23ac00688fb000e 0x23ec3638036800f 0x14fc003400d801a 0x112003c00d11ce) (w 0x36003801b179a 0x62200ac17f0bad 0x6e042808701a6 0x177455f828314e9)) (q (w 0xde5dd888e804f 0x22fc018803313c5 0x6600c88ae8087 0x22ba022c6c91135) (w 0x1a9c45f404d8dfe 0x1460268042809f 0xb9a029c309024d 0x29cc4004061805e))) (q (q (w 0x182037cafd060e 0x227a038c7990062 0x14140db88a313ba 0xc1c54f806f14e6) (w 0x229c2de8071112e 0x2a5440280510552 0x10c44984970ffa 0x29cc5d088a280df)) (q (w 0x89c188889f00e3 0xb4019889300de 0xaa4453804300a2 0x1be24b8803146a) (w 0x144016803300e1 0x1c615488a70086 0x227a039c30b02ed 0x229c0398ac900e2)))))) (q (q (q (q (q (w 0x28d402180510552 0x125c40287991006 0x20143bb806f006e 0xde018802d092e) (w 0x223a021c5e30645 0x225c44980430302 0xbc041850915fa 0x22cc0268031005a)) (q (w 0x90c4514043806e 0x12c4498b7f112e 0xbc03d85e3012e 0x22cc0268031005a) (w 0x10e021888b006e 0xf9a025c547115d 0x17fc45788bb0a02 0xf3c20a87c30eee))) (q (q (w 0x10c447804b1146 0xcc0268b8f113e 0xdc4598031005a 0x1eec4368bd28087) (w 0xb401983cf082a 0x10e02188a71146 0x14fc026c6c71155 0x6600c88c30086)) (q (w 0x227c2f0860b115d 0x6601b88b30032 0x133c00c8229117d 0xff428380a88087) (w 0x58c3af40518bca 0x5da037c3fd0bca 0x22fa038c6ad13de 0x1ce45180190e26)))) (q (q (q (w 0x2c7c1c7810b16f9 0x22bc2b7875f04da 0x1cc44f80371166 0x22fc0388043114e) (w 0xcc5d040438032 0x27b40304033805a 0x132030c0311036 0x5a41c784f50aee)) (q (w 0x100c45d81e70886 0xdec1be800b0bfe 0xdc4598031005a 0x222c0a68120809b) (w 0x230c017804d021a 0x6dc4128a910086 0xc44118a79041e 0x1140308897005a))) (q (q (w 0x2f82022c0431186 0x224a016c02d005e 0x208c53c8045177a 0x8a400c88bf0d52) (w 0x13a022c019117e 0xdc4174404d8032 0x144019889e809f 0x206c42a886d0636)) (q (w 0x228c01b88b31046 0x1360268045111e 0x27b4018802f009d 0x10c46186ab1036) (w 0x164a017c019117e 0xffc01e856d03ce 0xcc44f83fd00de 0xabc3488b850216))))) (q (q (q (q (w 0xbc44b81f50606 0x2a4418d802d1126 0x206c412885510da 0x222c35588af1046) (w 0x10c022888f009a 0x22fc01b88b31146 0xfca00cc04b0032 0xecc0ff402d941a)) (q (w 0x17942d380ba805f 0xce18c87c68063 0x2b9a01bc00710b9 0x1c500403d800e) (w 0x11600387288087 0x1cb2025c00700b5 0x1c387404d800e 0x640038076809f))) (q (q (w 0x64003839880a3 0x1c00c873080b7 0x64003873480c3 0x6400389d680e3) (w 0x1d600c89fc80e7 0x217a03bc0190e19 0x641384079800e 0x1c012407b800e)) (q (w 0x1c1a940258032 0x1c00c87108107 0x1c00c8a2e810b 0x1c00c898c810f) (w 0x64003829c811f 0x24e00386208123 0x108a04ac00703f1 0x1c31440978032)))) (q (q (q (w 0x1c12940998032 0x1c17640a98032 0x640038c32816b 0x1c00c843a8177) (w 0x6400382d281b7 0x38600383948033 0x4b2076c00703d9 0x1c00040f9800e)) (q (w 0x1e00380088003 0xf2004c8e10b71 0x2b6c4bc407580ea 0x1e42e040fb9346) (w 0x199c03541058e32 0x1ae24c8b3b0cd2 0x42e4e482f51379 0x43e49e847512cd))) (q (q (w 0xb7208cc3850231 0x1dac0f24121861e 0x7cc18f412380e2 0x36606c89a0824f) (w 0xabc1828359002d 0x17c1a0836b021e 0x45a00bc2c306ca 0x1b141ce89a5068a)) (q (w 0x5e492829f002e 0x1f2c076863112a5 0x18cc24d896701be 0x2bb456c86390056) (w 0x9a413087ad11fa 0x45c14b8617134a 0x37e4d088690db2 0x268400b89ab03e6)))))))) (q (q (q (q (q (q (q (w 0x209c54a87fb0a16 0x2614354881d1046 0x269c49280d91352 0x116c2398000802f) (w 0x1eb45b782e504ae 0x614f837102ae 0x432186410109 0x27b428583a302ea)) (q (w 0x208c40d88270ff6 0x1c044d3829f0d52 0x26ac1b880d91352 0x3b61848b3c8003) (w 0x1d2087c0050669 0x53a03ac0c5019a 0x3441d540c582be 0x126c02587cc822f))) (q (q (w 0x4b612b82248097 0x27b41b78173073d 0x4be413850b1036 0x173a08cc1190dd5) (w 0x2b459f800b02fe 0x1460288378815b 0x1fca0a1c2bd0f41 0x51e07a82e502fa)) (q (w 0x52606c86a71351 0x18942df87c11805 0x206c43688230ff6 0x1c040368284829b) (w 0x259c36489a11356 0x54e0a0828480db 0x1b64d3832100d9 0x24344a9851301d9)))) (q (q (q (w 0x25e405080bf081a 0xf1c1e6898500ee 0x13407085b507a2 0x21a43be877b0ef2) (w 0xf1c2da404d817a 0x1d4c03b804f01c2 0x28c09e87550eae 0x134125832902de)) (q (w 0x5541a38869037e 0x249414c86cd0326 0xd3c1cf839d178e 0x27b439f8a9500da) (w 0xb24413850b1036 0x207454d8af1068e 0x5044d0404d8292 0x26ac1b38953050a))) (q (q (w 0x136190804d0682 0xf6a027c1a50245 0x67c03486eb0cda 0xc02034c6f50282) (w 0x12440fa866507b2 0x2f54062833a80db 0x1b433b828b0222 0x19e415b8491043e)) (q (w 0xcec062830080db 0xadc145828f0222 0xd0c1ae814e8143 0xddc02740a38676) (w 0x264c4d1863b0b86 0x63c1848ad316a2 0x13e15b82df124a 0x1e205fc64d05c5))))) (q (q (q (q (w 0xa441c640c581e6 0xd14588893c8223 0x24940c586271506 0xadc050806d0116) (w 0x2a6c4198a1b12a6 0x15540a4881d1036 0xfcc10184910c66 0x1b7c38089a71356)) (q (w 0x20dc545814880db 0x1b6c1e582028117 0x80c09983f28143 0x21a036c06d0db6) (w 0x206c23883ef13da 0x254c357881f0d16 0x21a4026893d113a 0x26a430c8419124a))) (q (q (w 0x21b405a412381b2 0x254c40d82f5103e 0x48c4b380690292 0x3644d4899310d2) (w 0x19a44d189a5134e 0x15bc1ed865f0cda 0x18cc2aa806d1356 0x20a036c4910222)) (q (w 0x1fb42da871708b2 0x76447e8b6b02a2 0x7d430689250c2e 0x268c5a185a703aa) (w 0x142c362803b134a 0x2a543fd8a791066 0x2074411881b104e 0x26a44d588690d52)))) (q (q (q (w 0x1b42aa867901b2 0xf2c4d341118642 0xe44244848d0222 0xd941ed88e909c2) (w 0xdec0b041118322 0x48c1e5838a8247 0x1c209ec1111356 0x185c05f8077048a)) (q (w 0x24f2038c3e30d2a 0x2a6c5ad8077895e 0x3ea0a7c967103a 0x1c40a789250bbe) (w 0x21b420680f501e6 0x207440d8a9513da 0x1554434840b0d5a 0x254c141826f06ca))) (q (q (w 0x264c1c08967070a 0x44409e86e30ade 0x1c606c89a900da 0x9c4928bb31345) (w 0x1c44bc84a50236 0x4f4371838512a6 0x4441b280d91352 0x24342a38016804f)) (q (w 0x1aa440d89ed0f6a 0x26a4026893d040a 0x49c142401781b2 0x27b43da890d01ae) (w 0x24f44c986a91036 0x3644d48967009a 0x1cec31e808680e3 0x206c4f688230662)))))) (q (q (q (q (q (w 0x6ec14240878d52 0x21c4d184d307c2 0x206c4bc886d07c6 0x5c49286a900e2) (w 0xe044c9895312ce 0x21a42b786e3070a 0x269c088828d0aaa 0x5e06c89a9004e)) (q (w 0x268c2d38bad0755 0x1c650d803b0192 0x163c09189530116 0xa2401380171356) (w 0x6440888089051a 0x5e036855506ca 0x286c038823f0191 0x15540a4881b1066))) (q (q (w 0xdc42b6816500da 0x522013c56f1356 0x7541718799104e 0x15bc4d58371004e) (w 0x7f415189a2804f 0x1c606c89a903aa 0xc04051823f04d5 0x9c4a982b700e2)) (q (w 0x15bc4d58165002e 0x15bc4d58161134e 0x15bc01689aa804f 0x259a016c0270e02) (w 0x24f4038c04d0796 0xa5a013c027005a 0x259c03685a7067a 0xb636289a50d92)))) (q (q (q (w 0x249457b83031279 0x25403c8037034a 0xfc41f782df10d2 0xdc5d58af2806f) (w 0xda403181d505fe 0x20cc43680e30b86 0x28643df8a9b0662 0x1a9c40e88231036)) (q (w 0x18ec00b8547130a 0x9c4c98555134e 0x3644d4802d1346 0x268c31d819712a6) (w 0x155406c89a9005a 0x1b40144027934e 0x9c4d58017802e 0x5e00b89ab0142))) (q (q (w 0x462013c5471309 0x322014c6f5154a 0x264a016c633174e 0x207c172814b09a2) (w 0x20cc02f863b032e 0x254c354881b13da 0x269a01bc0d91352 0x18e4d3807700e2)) (q (w 0xd0415b8b39043d 0x1bac1b289ab00be 0x1b61b28017052e 0x1c2c0e2804f0989) (w 0x208c1988a4b0982 0x9c03186ab103a 0xb2a027c0d91352 0x1c629180cd0b66))))) (q (q (q (q (w 0xa5c26280bd06ad 0x1aac40e8a4b06ca 0xd0401380d91352 0x1de03686f51356) (w 0xdcc02f8365009d 0x1bd44d5834106ea 0x13e03b893d00da 0x1cc5708b9101ed)) (q (w 0x187403880430e86 0x2a54434804f09ca 0x21b440e8a9b1496 0x18c4c986ab1036) (w 0xdc401380d91352 0x1bd44d5837506e6 0x13e03b893d00da 0x1b60bc817d09a9))) (q (q (w 0x204082808d1345 0x68431289ab0dea 0xe7c3028091058a 0x1d6c26281990746) (w 0x19e400b88690086 0x21b441988230662 0x282457a8a4b119a 0x206c4f682e501e6)) (q (w 0x209c285804f069e 0x264c355881d1536 0x9c06c89a900c6 0x2a5430e808e80e3) (w 0x3cc413850b119a 0x206c4f6804f05ca 0x1aac40e8a4b00e2 0x3644d480631326)))) (q (q (q (w 0x1e9c0134071804e 0x24203bc0d91352 0x38c1d184d50abe 0x3b402381310326) (w 0x146449281a10612 0x165c4bc80070e56 0x1ec1e780bd031e 0xf429184c515c2)) (q (w 0x134260886909ca 0x20cc4118a79152a 0x142c466881b10da 0x1aac40e8a4b104e) (w 0x9c02780631326 0x1c44a980d91352 0x2f4090404780ee 0x1c614b84c506be))) (q (q (w 0x254c454840d12cd 0x1c40e68c6117f2 0xd7c2a5881b13da 0x2f4023893d052e) (w 0x292c0138993098a 0x941094071903a 0xe8c06780c1023a 0x1d040388925053e)) (q (w 0xf2402180450eb6 0xa5c29184c50492 0x11c0278869119a 0x208c53c881d1496) (w 0x209c285881b10da 0x9c4c980630d4e 0x9603b80d91352 0x1bc022c71312f1))))))) (q (q (q (q (q (q (w 0x26a40138025002e 0x3a408f404781b2 0x73414b404f832a 0x1de11d829680e3) (w 0x1e60318619134a 0xf1405f81c900e5 0xd9409680790b6e 0x243405b804f1506)) (q (w 0x2f44a9830f01fe 0x1c140158c6105aa 0x27b4548850b00e2 0x209c54a87fb0662) (w 0x2074411881b104a 0x130415883590292 0x3644d48063004e 0x11c4d182050586))) (q (q (w 0x1bd4506815c8057 0x13e4b386c91356 0x186463d402b8056 0x50401489a51346) (w 0x1aa441187fb002e 0x26a4015892500c6 0x4c095402981b2 0xedc00d854d0b3e)) (q (w 0xc944d280d30772 0xf8430b861900f2 0x9431d8aab0f5a 0x1aa441183310ff6) (w 0xabc06c89a900c6 0xa410183591356 0x34a00dc02b124a 0xe3c0fd82410766)))) (q (q (q (w 0x1e615785a7109a 0x1e44d280c904cd 0x9433c801b1346 0x18c35488230ff6) (w 0xd644d580d91352 0xac49280290406 0x2b1431981168037 0xe3c25b81970482)) (q (w 0x4cc42689ab0002 0x5c2d3835900d6 0x249426780d91352 0x9400d89530056) (w 0xd6437a80de8053 0x208c3fd881d152a 0x18c35488270a16 0x26a4013802b124a))) (q (q (w 0x9ac4d5807b81b2 0x1ec02740298052 0x26ac02f87b080f7 0x13c01489a300f6) (w 0x206c4f6801b12a6 0x26a401589250d52 0x17d4016401b81b2 0x19e40998001032e)) (q (w 0x8140268967099e 0x9b4135859903aa 0xb940718c411346 0x18c354881b13da) (w 0x6c49e89ab06e2 0x5c01280d91352 0x25e407380848003 0x112401d84ff02f6))))) (q (q (q (q (w 0x249402389a3006e 0xb7c1b882e50002 0xcc401284cf0cf2 0x206c4f688331046) (w 0x3644d480630d52 0x1144d440019356 0xc02014c02701b2 0x13cc21483e10ee6)) (q (w 0x4d4081838f0172 0x2432015c4ff056e 0x18ec015802d8e3a 0xcc40268967002e) (w 0x6c49e86a91046 0x3644d48063004e 0xa44d5800112a6 0x40c016402b804a))) (q (q (w 0x24f4012801704da 0x3644d480270036 0x6014800112a6 0x6000802b1345) (w 0x259c33c837f00d1 0x18c00d893d009a 0x13fc01f40298002 0x1ac37a89a51546)) (q (w 0x207454a8017022a 0x401280270d52 0x26a4031804d12ce 0x9e00d893d01b2) (w 0xd9429a84d905c9 0x1ac59d849916ee 0x254c013890d0a06 0x27b433c80170052)))) (q (q (q (w 0x401286a91036 0x6c49e804d12ce 0xa606c89a900c6 0x1bd459d8aa517b9) (w 0x24342818015071e 0xa43228025004e 0x1344b38001002e 0x2baa00ac01b127a)) (q (w 0x1e0c1bf806516ea 0x40148015056e 0x6c49e804d12ce 0x3644d48017004a) (w 0x4a453740019342 0x5e2d787d8802b 0x183c0c4848b01a5 0x272200dc2330c26))) (q (q (w 0x16bc0a140038006 0xe405280ae804b 0x9c3678136804f 0x4dc05980050002) (w 0x140004027804e 0xae07f81048053 0x4e41e980c3014d 0x1a0412880e10012)) (q (w 0x1edc3e687610936 0xfc41f7805b00c2 0x78c0f0802b018a 0x9c2f84009952a) (w 0xb601389c08057 0x42a01bc027085d 0xc2417e4027804e 0xed430a40398206)))))) (q (q (q (q (q (w 0xa24148869f020e 0x5940f885670072 0x14c1c781351132 0x1b2c00040398206) (w 0x16ac0074005800a 0xbe2d3802e801f 0x2ea01dc05d00d1 0x7403a40218042)) (q (w 0xfe02a80f8803b 0x2022c53d0001 0x149c00940018a7e 0x4629380108027) (w 0xfa01dc37f0075 0x2c4005403f80ae 0x1a1a023c4ff02ca 0xa2026c68308b6))) (q (q (w 0x276437a813313be 0x1bd4254404f8052 0x13c49f40538cc2 0x16002802c809f) (w 0xb606584c715ed 0xb5c16d830304b9 0xd6423a8a83016e 0x13bc0d4801480ab)) (q (w 0x2aa00ac38f16f2 0x1b1c60640138026 0x151c4ea800080af 0x7e367801e8003) (w 0x1fca02ac10d00a9 0x11202dc55b02e2 0x244344405f8d8e 0xeb2031c0e10936)))) (q (q (q (w 0xcc1c780d10482 0x12c34340338f8e 0x25c048861f0097 0x1a659c829680cb) (w 0x11407e8b2f01b5 0x2642035c5f70b7a 0x1d64c080010e26 0x1d203cc35900f1)) (q (w 0x17c001407580be 0x37203ac07500f7 0x1f1c019838f0482 0x169c158835900f2) (w 0xd6403b801a8067 0x1f24031401b8562 0x15e02b804480c7 0x15203bc06d1199))) (q (q (w 0x66c1a140558562 0x354631807f0516 0x59408981010782 0x1bc00785e50ae2) (w 0x130a007c3fd09fe 0x38451f406f88ba 0x1ce03980610086 0x1a2025c04d0095)) (q (w 0x23344a483650562 0x51c03080631786 0x1ac4de863f0f4e 0x27b452580031102) (w 0x16c1d1404d90da 0x714041405b80da 0x9dc4668b6b0536 0x16c06d827d04f6))))) (q (q (q (q (w 0x26c3ae8931053e 0x17dc2de85a7008a 0x18cc19080031102 0xd640388c6080d3) (w 0x19f4078808e80d7 0x1cac2ad805b0fe6 0x2f0c3d38073007a 0x292c54a888109ca)) (q (w 0x1894413850b103a 0x2644353881b10da 0x1b631f8003133e 0x18402888cd00c5) (w 0x1d74498829f00b6 0x1b44a4804500d6 0x257c03489bd0c7e 0x17dc2058625009a))) (q (q (w 0x1fec40e8a4b1102 0x206c436882314f2 0x264435388270a16 0x1361908003133e) (w 0x131400d80cd1291 0x44c8815103b2 0x4ec294401b8b4e 0x38407984770ea6)) (q (w 0x155c0a6804113d2 0x3f43ae801b00ca 0x220403a840b008a 0x1fec40e87511496) (w 0x1a9c40d886d1046 0xc00089c71322 0x2f0c00440698642 0x1e9c0a380a90132)))) (q (q (q (w 0x1c6451880b5007e 0x9c2e0860101fe 0x22042058069137a 0x1fec40e8a4b152a) (w 0x21b44f688230662 0x267c4c886a71036 0x17c4e3804d0006 0x26000807500ae)) (q (w 0x5b402d80310c11 0xdf408440318006 0x19c5b7800b1262 0x27a430b80e308e2) (w 0x11bc2ab814d0082 0x6c3ae803100ca 0x220403a840b008a 0x208c3fd881d1496))) (q (q (w 0x209c285881b10da 0x44e389910d4e 0x2334039401b8006 0xd44025403180a2) (w 0x2252020c29901ca 0x2f407185190612 0x3ac01187f3122e 0x1da439581e50ab6)) (q (w 0x1e9c5e18043007a 0x1ac4a480410062 0x292c440840b040a 0xc84413850b1536) (w 0x21b41988a3112be 0x207454a803f1036 0x264435388230ff6 0xc2011c003133e))))))))) (q (q (q (q (q (w 0xa7c0ee804b00ee 0x28c401f80231262 0x257c00d89bd004e 0x1d4205804d0012) (w 0x2a5444080570bee 0xcc43fd881d1496 0x142c40d886d1046 0x267c4c886a7104e)) (q (w 0x17c0018001138e 0x1b3c02240038642 0x164031400992e6 0x2200dc06100e6) (w 0x271a001c05f0006 0x2b4401b402380be 0x40c1798493008e 0x2c05c849d07f2))) (q (q (w 0xadc02a837d06f6 0x51401689168017 0x1764319802f0f5a 0x24c40e28c1f03aa) (w 0x169c019800f1292 0x2a6c525802307fa 0x208c53c87fb103a 0x1d402b80030d52)) (q (w 0x3e02f80011322 0x8ec00a884b0771 0xe3c14b859509de 0x252400b8359141a) (w 0x13fc0a884bf03b2 0x16d200ac0011322 0x784077867d0042 0x27c417283a3049e)))) (q (q (q (w 0x6c1b78173025e 0x102c319863d002a 0x1fec40e8a9b152a 0x209c285881b13da) (w 0x257c07f89911102 0xcc4011800f137a 0xc00086a91046 0x5602f807500ae)) (q (w 0x292c038813f0e09 0x13c200bc0011322 0x94172838f01c6 0xb2c16481b70726) (w 0xfb4343861d003a 0x207454d8471078a 0x1c6440d89ed0ff6 0x208c19885c107c2))) (q (q (w 0x274278401d8d52 0xb9407180b909e6 0x7400d816d06de 0x24c400b8949097e) (w 0x23c40ea803f07c2 0x3fc00a80270b82 0x8c27f840b12be 0x1fec40e8a9b152a)) (q (w 0x206c4f688230662 0x264444080750d52 0x26f402b80030002 0x59200ac05f001e) (w 0x2e02a800b06f6 0x32c092875d0019 0x81401c8917032a 0x2f440658006801b))))) (q (q (q (q (w 0x6c0068931059a 0x2c4a484e5097e 0x102c319863d0c7e 0x207454d8a4b152a) (w 0x2a444118a790ff6 0x264444086a9104a 0x12742194007937a 0xdec01580490cee)) (q (w 0x154035800b101e 0x10a41c7400b89fe 0x40c44c80b90602 0x1c7448b400d856e) (w 0xf840058949001a 0x1c01385c103aa 0x264400789bd002a 0x208c198802300be))) (q (q (w 0x15c00180010d52 0x24063800380ea 0xf2c001c07b0006 0x24a004c0c7000f) (w 0xd34175801900de 0x292c54d800712e6 0x17dc33c86ad103a 0x252400089911102)) (q (w 0x15c0048003095e 0x4a001c27f00f6 0x11d41dc83830022 0xac414b82610d6e) (w 0xa1401a802906b2 0xc25786f5058e 0x1e00186f506aa 0x1c004c10f0005)))) (q (q (q (w 0x2e37980ac800f 0xc029807d0509 0x3fc516801a801b 0x26644db81a301fa) (w 0x2f0c36589bf12b2 0xcc44368aad14fa 0x2a5452587fb10aa 0x1ab440e88231036)) (q (w 0x3c02e8284801f 0xc02780290002 0x244a007c00d000e 0x38c07484f30a06) (w 0x139417280ff00e6 0x1b2c4df8959136e 0x27b45568a7d1786 0x206c54a8a4b0662))) (q (q (w 0x123c356881d1046 0x400582c108de 0x34003804f0052 0xd9437a809f0ade) (w 0xa14001800f1676 0x7c37a81328003 0xc0148001000f 0x401d81528003)) (w 0x1c00180050006 0x480030052 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h48 h50 h52 h58 h59 h61 h64 h110 h114 h122 h123 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2105252 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R u1 Z6 1),(R u1 Z6 1)⟩,Z949,Z1786,Z2732⟩,⟨⟨(R u71 Z309 71),Z3937,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),(R u71 Z1991 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z507,Z4014,Z507,Z507⟩,(R Z1374 u123 123),Z2255,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z717 71),Z4112,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1575,Z2425,Z3545⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3861,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z997,Z1833,(R Z2777 u62 62)⟩,⟨⟨(R u1 Z370 1),Z3956,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1186,Z2045,(R u121 Z2944 121)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4037,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1428,Z2272,Z3352⟩,⟨⟨(R Z789 u96 96),(R Z4132 u48 48),(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R u32 Z1611 32) u64 64),(R u110 Z2477 110),Z3602⟩⟩,⟨⟨⟨Z162,Z3899,Z162,Z162⟩,Z1048,Z1886,Z2814⟩,⟨⟨Z425,Z3974,Z425,Z425⟩,Z1263,Z2117,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z612,Z4057,Z612,Z612⟩,(R Z1479 u125 125),(R u126 (R u110 Z2363 110) 126),Z3415⟩,⟨⟨Z856,Z4159,Z856,Z856⟩,Z1695,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3658⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3917,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1093 70),(R u110 (R u70 Z1940 70) 110),Z2843⟩,⟨⟨Z472,Z3994,Z472,Z472⟩,Z1339,Z2201,Z3246⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4078,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R u126 Z1526 126),(R Z2404 u48 48),Z3488⟩,⟨Z913,Z1746,Z2681,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,Z957,Z1798,Z2742⟩,⟨⟨(R u71 Z313 71),Z3942,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),(R u71 Z1999 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z516,Z4021,Z516,Z516⟩,Z1409,Z2259,Z3319⟩,⟨⟨(R u71 Z726 71),Z4117,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1581 u96 96),Z2431,Z3568⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3865,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1002,Z1839,(R u126 Z2787 126)⟩,⟨⟨(R u65 Z396 65),Z3960,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1202,Z2060,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z559,Z4042,Z559,Z559⟩,(R Z1449 u25 25),(R (R Z2298 u41 41) u46 46),Z3375⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4137,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u1 Z1644 1),(R u121 Z2528 121),Z3615⟩⟩,⟨⟨⟨Z188,Z3903,Z188,Z188⟩,Z1057,Z1895,Z2823⟩,⟨⟨Z434,Z3980,Z434,Z434⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z622,Z4062,Z622,Z622⟩,(R u32 Z1483 32),(R u110 Z2368 110),Z3433⟩,⟨⟨Z866,Z4166,Z866,Z866⟩,(R u50 Z1701 50),(R (R Z2619 u52 52) u59 59),Z3689⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3921,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),(R u110 (R u70 Z1949 70) 110),Z2847⟩,⟨⟨Z480,Z3998,Z480,Z480⟩,(R (R Z1347 u28 28) u59 59),Z2214,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),(R Z4082 u48 48),(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u32 Z1537 32),Z2411,Z3500⟩,⟨Z924,Z1752,Z2691,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z976 u28 28) u52 52),Z1812,(R Z2750 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3946,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1156 71),(R u71 Z2004 71),Z2903⟩,⟨⟨Z525,Z4026,Z525,Z525⟩,Z1416,Z2263,Z3328⟩,⟨⟨(R u71 Z732 71),Z4122,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1585 u96 96),(R u110 Z2462 110),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1031,Z1849,(R Z2802 u114 114)⟩,⟨⟨(R u65 Z405 65),(R Z3964 u48 48),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1249 121),(R u121 Z2098 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z577,Z4047,Z577,Z577⟩,Z1462,(R u110 Z2307 110),Z3382⟩,⟨⟨(R u65 Z834 65),(R Z4143 u48 48),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1673 65),(R Z2537 u114 114),Z3621⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3907,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1073 6),Z1905,Z2834⟩,⟨⟨Z450,Z3984,Z450,Z450⟩,Z1301,Z2188,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z633,Z4067,Z633,Z633⟩,(R u32 Z1493 32),(R u126 (R u110 Z2374 110) 126),Z3439⟩,⟨(R Z895 u114 114),(R u50 Z1710 50),(R Z2641 u123 123),Z3708⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3927,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1113 7),(R u7 Z1965 7),Z2854⟩,⟨⟨Z487,Z4004,Z487,Z487⟩,Z1353,(R Z2220 u123 123),(R u126 Z3291 126)⟩,⟨⟨(R u7 Z691 7),Z4087,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1541 32),Z2415,Z3510⟩,⟨Z929,Z1763,(R Z2695 u114 114),Z3776⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,Z986,(R (R Z1825 u44 44) u52 52),(R u50 Z2754 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3950,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1172 32),Z2023,Z2910⟩,⟨⟨Z529,Z4032,Z529,Z529⟩,(R Z1423 u96 96),Z2267,Z3337⟩,⟨⟨(R Z761 u48 48),Z4127,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1601 32),Z2468,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1037,(R Z1874 u5 5),Z2809⟩,⟨⟨(R u65 Z412 65),Z3970,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1257 121),(R u121 Z2106 121),Z3098⟩,⟨⟨Z587,Z4052,Z587,Z587⟩,Z1471,(R Z2328 u125 125),Z3388⟩,⟨⟨Z847,Z4154,Z847,Z847⟩,(R u65 Z1682 65),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3644⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3911,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1079,(R u6 Z1918 6),Z2838⟩,⟨⟨Z463,Z3988,Z463,Z463⟩,(R Z1319 u122 122),(R (R Z2195 u44 44) u59 59),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u6 Z650 6),Z4072,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u126 Z1514 126),Z2394,Z3469⟩,⟨Z902,Z1730,(R Z2646 u123 123),Z3716⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3931,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1127 7),(R u7 Z1976 7),Z2859⟩,⟨⟨Z496,Z4008,Z496,Z496⟩,(R Z1370 u123 123),Z2251,Z3296⟩,⟨⟨(R u7 Z703 7),Z4104,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1560,Z2420,Z3517⟩,⟨Z937,Z1777,Z2703,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3791,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z950,Z1789,Z2733⟩,⟨⟨(R u71 Z310 71),Z3938,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1144 71),(R u71 Z1993 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z510,Z4017,Z510,Z510⟩,Z1403,Z2256,Z3307⟩,⟨⟨(R u71 Z720 71),Z4113,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1576,Z2427,Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3862,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z998,Z1834,(R u126 Z2781 126)⟩,⟨⟨(R u1 Z373 1),Z3957,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1190,Z2048,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4038,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u61 Z1432 61),Z2273,Z3353⟩,⟨⟨Z792,Z4134,Z792,Z792⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2478,Z3611⟩⟩,⟨⟨⟨Z163,Z3900,Z163,Z163⟩,(R Z1051 u69 69),Z1889,Z2815⟩,⟨⟨Z428,Z3977,Z428,Z428⟩,Z1269,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R Z3103 u123 123)⟩,⟨⟨Z616,Z4058,Z616,Z616⟩,(R Z1480 u125 125),(R u126 (R u110 Z2365 110) 126),Z3424⟩,⟨⟨(R u50 Z858 50),Z4161,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u50 Z1696 50),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3660⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3918,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1095 70),(R u70 Z1941 70),Z2844⟩,⟨⟨Z474,Z3995,Z474,Z474⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2203,Z3247⟩,⟨⟨(R u70 Z670 70),Z4079,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1528 u96 96),(R Z2406 u48 48),Z3489⟩,⟨Z916,Z1748,Z2682,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z963,Z1799,Z2745⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3943,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),(R u71 Z2000 71),Z2886⟩,⟨⟨Z519,Z4022,Z519,Z519⟩,Z1410,Z2260,Z3320⟩,⟨⟨(R u71 Z727 71),Z4118,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1582 u96 96),Z2432,Z3569⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,Z1003,Z1841,(R u126 Z2788 126)⟩,⟨⟨(R u65 Z399 65),Z3961,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1210 u96 96),Z2061,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z569,Z4043,Z569,Z569⟩,Z1455,(R u110 Z2303 110),Z3376⟩,⟨⟨(R u65 Z821 65),Z4139,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1647 1),(R u121 Z2529 121),Z3616⟩⟩,⟨⟨⟨Z189,Z3904,Z189,Z189⟩,(R u6 Z1063 6),(R Z1900 u69 69),Z2824⟩,⟨⟨Z437,Z3981,Z437,Z437⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),(R u110 Z2156 110),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z625,Z4063,Z625,Z625⟩,(R u32 Z1484 32),(R u126 (R u110 Z2369 110) 126),Z3434⟩,⟨Z873,Z1704,Z2623,Z3690⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3922,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),(R u70 Z1950 70),Z2849⟩,⟨⟨Z481,(R Z3999 u48 48),Z481,Z481⟩,Z1349,(R Z2217 u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4084,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u32 Z1538 32),Z2412,Z3501⟩,⟨Z925,Z1754,Z2692,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z977 u28 28) u52 52),(R (R Z1820 u44 44) u52 52),(R Z2751 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3947,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1158,Z2005,Z2906⟩,⟨⟨Z526,Z4027,Z526,Z526⟩,Z1417,Z2264,Z3331⟩,⟨⟨Z739,Z4123,Z739,Z739⟩,(R u32 Z1589 32),(R u110 Z2463 110),Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,Z1850,Z2806⟩,⟨⟨(R u65 Z408 65),Z3967,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1251 121),(R u121 Z2100 121),Z3095⟩,⟨⟨Z578,Z4048,Z578,Z578⟩,Z1465,(R u110 Z2309 110),Z3384⟩,⟨⟨(R u65 Z835 65),(R Z4144 u48 48),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1676 65),(R u50 Z2560 50),Z3629⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3908,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1074 6),(R u6 Z1909 6),Z2835⟩,⟨⟨Z451,Z3985,Z451,Z451⟩,Z1316,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u126 (R u110 Z3198 110) 126)⟩,⟨⟨(R u6 Z635 6),Z4068,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1506 u62 62),(R u110 Z2377 110),Z3441⟩,⟨(R Z896 u114 114),Z1715,(R Z2642 u123 123),Z3712⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3928,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1116 7),(R u7 Z1967 7),Z2855⟩,⟨⟨Z490,Z4005,Z490,Z490⟩,Z1354,(R Z2221 u123 123),(R u126 Z3292 126)⟩,⟨⟨(R u7 Z694 7),Z4089,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1543 32),Z2416,Z3512⟩,⟨Z931,Z1768,(R Z2696 u114 114),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3858,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z987,Z1828,(R u50 Z2759 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3951,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1174 32),(R Z2033 u48 48),Z2911⟩,⟨⟨Z532,Z4033,Z532,Z532⟩,(R Z1424 u96 96),Z2268,Z3339⟩,⟨⟨Z772,Z4128,Z772,Z772⟩,(R u32 (R Z1608 u28 28) 32),Z2471,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1039,(R Z1876 u5 5),Z2811⟩,⟨⟨Z417,Z3971,Z417,Z417⟩,(R u121 Z1258 121),(R u121 Z2107 121),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z601 u5 5),Z4053,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1476 u125 125),(R u110 Z2356 110),Z3390⟩,⟨⟨(R u50 Z849 50),Z4155,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u65 Z1685 65),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3652⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3912,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1086 70),(R u6 Z1921 6),Z2839⟩,⟨⟨Z466,Z3991,Z466,Z466⟩,(R Z1320 u122 122),Z2197,Z3211⟩,⟨⟨(R u70 Z661 70),Z4073,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u126 Z1516 126),Z2395,Z3470⟩,⟨Z903,(R Z1742 u114 114),Z2678,Z3718⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3932,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1129 7),(R u7 Z1977 7),Z2862⟩,⟨⟨Z503,Z4009,Z503,Z503⟩,(R Z1371 u123 123),Z2252,Z3298⟩,⟨⟨(R u7 Z704 7),(R Z4105 u48 48),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1571,Z2421,Z3521⟩,⟨Z939,Z1778,(R Z2723 u49 49),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,Z951,Z1794,Z2738⟩,⟨⟨(R u71 Z311 71),Z3940,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),(R u71 Z1994 71),(R Z2882 u52 52)⟩,⟨⟨Z512,Z4018,Z512,Z512⟩,Z1404,Z2257,Z3317⟩,⟨⟨(R u71 Z721 71),Z4114,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1578,Z2429,Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3863,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1000,Z1835,Z2782⟩,⟨⟨(R u1 Z379 1),Z3958,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1193,Z2054,Z3052⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4039,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u61 Z1443 61),Z2275,Z3372⟩,⟨⟨(R u1 Z795 1),Z4135,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2486,Z3613⟩⟩,⟨⟨⟨Z164,Z3901,Z164,Z164⟩,(R Z1053 u69 69),Z1890,Z2817⟩,⟨⟨Z431,Z3978,Z431,Z431⟩,Z1286,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z618,Z4059,Z618,Z618⟩,Z1481,(R u110 Z2366 110),Z3427⟩,⟨⟨(R u50 Z860 50),Z4162,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1698,(R (R Z2617 u49 49) u52 52),Z3661⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3919,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1097 70),(R u70 Z1944 70),Z2845⟩,⟨⟨Z477,Z3996,Z477,Z477⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),Z2209,Z3257⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4080,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1534,Z2409,Z3491⟩,⟨Z919,Z1749,Z2683,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z973 u28 28) u52 52),Z1800,(R Z2747 u125 125)⟩,⟨⟨Z315,Z3944,Z315,Z315⟩,(R u71 Z1153 71),(R u71 Z2002 71),Z2890⟩,⟨⟨Z521,Z4023,Z521,Z521⟩,Z1411,Z2261,Z3321⟩,⟨⟨(R u71 Z729 71),Z4119,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1583 u96 96),Z2433,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3867,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,Z1847,(R u126 Z2793 126)⟩,⟨⟨(R u65 Z402 65),Z3962,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1213 u96 96),(R u121 Z2093 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z574,Z4044,Z574,Z574⟩,Z1456,(R u110 Z2304 110),Z3378⟩,⟨⟨(R u65 Z824 65),(R Z4141 u48 48),(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1661 u41 41) u49 49),(R u121 Z2531 121),Z3619⟩⟩,⟨⟨⟨Z190,Z3905,Z190,Z190⟩,(R u6 Z1069 6),(R Z1901 u69 69),Z2832⟩,⟨⟨Z440,Z3982,Z440,Z440⟩,(R (R Z1295 u28 28) u58 58),(R Z2167 u122 122),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R Z627 u69 69),Z4065,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1487,(R u126 (R u110 Z2371 110) 126),Z3436⟩,⟨Z882,(R u50 Z1705 50),Z2626,Z3696⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3923 u48 48),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,(R u110 (R u70 Z1951 70) 110),Z2850⟩,⟨⟨Z484,(R Z4000 u48 48),Z484,Z484⟩,Z1350,Z2218,(R Z3261 u125 125)⟩,⟨⟨Z686,Z4085,Z686,Z686⟩,(R u32 Z1539 32),Z2413,Z3508⟩,⟨Z926,Z1758,Z2693,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,Z981,(R (R Z1823 u44 44) u52 52),(R Z2752 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3948,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1163,Z2011,Z2907⟩,⟨⟨Z527,Z4029,Z527,Z527⟩,Z1421,Z2265,Z3333⟩,⟨⟨(R u32 Z745 32),(R Z4124 u48 48),(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1590 32),(R u110 Z2464 110),Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1034,Z1851,Z2807⟩,⟨⟨(R u65 Z409 65),Z3968,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1252 121),(R u121 Z2102 121),Z3096⟩,⟨⟨Z579,Z4049,Z579,Z579⟩,Z1466,(R u110 Z2311 110),Z3385⟩,⟨⟨Z840,(R Z4146 u48 48),Z840,Z840⟩,(R u65 Z1679 65),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3633⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3909,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1076 6),(R u6 Z1912 6),Z2836⟩,⟨⟨Z457,Z3986,Z457,Z457⟩,(R Z1317 u122 122),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u126 (R u110 Z3200 110) 126)⟩,⟨⟨(R u6 Z644 6),(R Z4069 u48 48),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1512,Z2382,Z3445⟩,⟨Z898,Z1720,(R Z2644 u123 123),Z3713⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3929,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1118 7),(R u7 Z1968 7),Z2856⟩,⟨⟨Z493,Z4006,Z493,Z493⟩,Z1360,(R Z2222 u123 123),(R u126 Z3293 126)⟩,⟨⟨(R u7 Z695 7),Z4102,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1544 32),Z2418,Z3514⟩,⟨Z933,Z1774,(R Z2699 u114 114),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3859,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z992,Z1830,(R u50 Z2765 50)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3952,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1178 32),Z2042,(R u121 Z2942 121)⟩,⟨⟨Z538,Z4034,Z538,Z538⟩,(R Z1426 u96 96),Z2269,Z3341⟩,⟨⟨Z778,Z4129,Z778,Z778⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u110 Z2472 110),Z3591⟩⟩,⟨⟨⟨Z141,Z3897,Z141,Z141⟩,Z1043,Z1881,Z2812⟩,⟨⟨Z421,Z3972,Z421,Z421⟩,(R u121 Z1260 121),(R u121 Z2109 121),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z602 u5 5),Z4054,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1477 u125 125),(R u126 (R u110 Z2358 110) 126),Z3401⟩,⟨⟨Z850,Z4157,Z850,Z850⟩,Z1687,Z2594,Z3653⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3915,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),(R u6 Z1924 6),Z2840⟩,⟨⟨Z468,Z3992,Z468,Z468⟩,(R Z1321 u122 122),Z2198,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4074,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u126 Z1517 126),Z2399,Z3471⟩,⟨Z905,(R Z1744 u114 114),Z2679,Z3721⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3933,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),(R u7 Z1978 7),Z2863⟩,⟨⟨Z504,Z4010,Z504,Z504⟩,(R Z1372 u123 123),Z2253,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z706 7),Z4107,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1572,Z2422,Z3524⟩,⟨Z942,Z1780,Z2729,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,Z1795,Z2739⟩,⟨⟨(R u71 Z312 71),Z3941,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),(R u71 Z1997 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z513,Z4020,Z513,Z513⟩,Z1405,Z2258,Z3318⟩,⟨⟨(R u71 Z723 71),(R Z4115 u48 48),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1579,Z2430,Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3864,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1001,Z1837,Z2783⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3959,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1196,Z2059,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z556,(R Z4040 u48 48),Z556,Z556⟩,(R u61 Z1444 61),Z2276,Z3373⟩,⟨⟨(R u1 Z798 1),Z4136,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1640,(R u121 Z2525 121),Z3614⟩⟩,⟨⟨⟨Z187,Z3902,Z187,Z187⟩,(R Z1054 u69 69),Z1892,Z2818⟩,⟨⟨Z433,Z3979,Z433,Z433⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z619,Z4060,Z619,Z619⟩,(R u32 Z1482 32),(R u126 (R u110 Z2367 110) 126),Z3432⟩,⟨⟨(R u50 Z863 50),Z4164,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u50 Z1699 50),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3663⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3920,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1100 70),(R u110 (R u70 Z1946 70) 110),Z2846⟩,⟨⟨Z478,Z3997,Z478,Z478⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2211,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4081,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1535 32),Z2410,Z3498⟩,⟨Z921,Z1751,Z2690,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z975 u28 28) u52 52),Z1803,(R Z2748 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3945,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1155 71),(R u71 Z2003 71),Z2896⟩,⟨⟨Z522,(R Z4024 u48 48),Z522,Z522⟩,Z1415,Z2262,Z3325⟩,⟨⟨(R u71 Z730 71),Z4120,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1584 u96 96),Z2434,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1027 u5 5),Z1848,(R u126 Z2794 126)⟩,⟨⟨(R u65 Z403 65),(R Z3963 u48 48),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1246 121),(R u121 Z2096 121),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z575,Z4045,Z575,Z575⟩,Z1459,(R u110 Z2306 110),Z3380⟩,⟨⟨(R u65 Z828 65),(R Z4142 u48 48),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1670 65),(R u121 Z2532 121),Z3620⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3906,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1071 6),(R Z1902 u69 69),Z2833⟩,⟨⟨Z442,Z3983,Z442,Z442⟩,Z1296,Z2170,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R Z628 u69 69),Z4066,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1492 32),(R u126 (R u110 Z2372 110) 126),Z3437⟩,⟨(R Z894 u114 114),(R u50 Z1707 50),Z2639,Z3707⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3924 u48 48),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1110,Z1958,Z2853⟩,⟨⟨Z486,Z4003,Z486,Z486⟩,Z1351,(R Z2219 u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4086,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1540 32),Z2414,Z3509⟩,⟨Z928,Z1760,(R Z2694 u114 114),Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z985,(R (R Z1824 u44 44) u52 52),Z2753⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3949,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1168 32),Z2017,Z2909⟩,⟨⟨Z528,Z4031,Z528,Z528⟩,(R Z1422 u96 96),Z2266,Z3335⟩,⟨⟨(R u32 Z751 32),Z4126,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1595 32),(R u110 Z2465 110),Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1035,Z1852,Z2808⟩,⟨⟨(R u65 Z411 65),Z3969,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1255 121),(R u121 Z2104 121),Z3097⟩,⟨⟨Z580,Z4051,Z580,Z580⟩,Z1468,Z2317,Z3386⟩,⟨⟨Z845,Z4153,Z845,Z845⟩,(R u65 Z1681 65),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3641⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3910,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1077 6),(R u6 Z1915 6),Z2837⟩,⟨⟨Z459,Z3987,Z459,Z459⟩,(R Z1318 u122 122),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨(R u6 Z647 6),Z4071,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1513,Z2393,Z3446⟩,⟨Z900,Z1721,(R Z2645 u123 123),Z3715⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3930,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1120 7),(R u7 Z1971 7),Z2857⟩,⟨⟨Z495,Z4007,Z495,Z495⟩,Z1365,Z2250,Z3295⟩,⟨⟨(R u7 Z697 7),Z4103,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1547,Z2419,Z3515⟩,⟨Z935,Z1775,Z2700,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3860,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z995,Z1831,(R u50 Z2766 50)⟩,⟨⟨Z368,Z3955,Z368,Z368⟩,(R u32 Z1181 32),Z2043,(R u121 Z2943 121)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4036,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1427 u96 96),Z2271,Z3351⟩,⟨⟨(R Z786 u96 96),Z4131,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u110 Z2473 110),Z3593⟩⟩,⟨⟨⟨Z161,Z3898,Z161,Z161⟩,Z1045,Z1884,Z2813⟩,⟨⟨Z424,Z3973,Z424,Z424⟩,(R u121 Z1261 121),Z2112,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z609,(R Z4055 u48 48),Z609,Z609⟩,(R Z1478 u125 125),(R u126 (R u110 Z2361 110) 126),Z3403⟩,⟨⟨(R u50 Z854 50),Z4158,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1693,Z2613,Z3656⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3916,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R u70 Z1938 70),Z2841⟩,⟨⟨Z469,Z3993,Z469,Z469⟩,Z1322,Z2200,Z3245⟩,⟨⟨(R u70 Z667 70),Z4076,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u126 Z1525 126),Z2401,Z3477⟩,⟨Z907,(R Z1745 u114 114),Z2680,Z3722⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3934,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),(R u71 Z1988 71),Z2875⟩,⟨⟨Z506,Z4013,Z506,Z506⟩,(R Z1373 u123 123),Z2254,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z714 71),Z4108,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1573,Z2424,Z3528⟩,⟨Z947,Z1783,Z2730,Z3787⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
