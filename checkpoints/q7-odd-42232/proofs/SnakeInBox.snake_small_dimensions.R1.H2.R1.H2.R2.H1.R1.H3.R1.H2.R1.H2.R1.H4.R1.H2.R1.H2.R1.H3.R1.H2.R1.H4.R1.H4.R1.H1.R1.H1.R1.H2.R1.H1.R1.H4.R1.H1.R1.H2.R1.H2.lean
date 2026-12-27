import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2419981 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1736721) (lf 286725) (lf 286725)) (lf 837765199746654370) (lf 50033081278531) (lf 2089191)) (node (node (lf 927837191354318982) (lf 16912924796) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187603) (lf 680003) (lf 3260685)) (node (lf 1286173) (lf 33539064504349) (lf 7315677221) (lf 3391835)) (node (lf 88253503491431971867082756) (lf 11806208975238779568160) (lf 1135039063399415980) (lf 1736709))) (node (node (node (lf 565253) (lf 11275534376) (lf 565253) (lf 565253)) (lf 15906250925) (lf 6241755211) (lf 2089087)) (node (node (lf 84672462880915) (lf 126456722931776) (lf 84672462880915) (lf 84672462880915)) (lf 103366442524836) (lf 52233044189211) (lf 3178789)) (node (lf 4228128799) (lf 103916399665325) (lf 1071984270166769830) (lf 3342701)) (node (lf 96218610196643) (lf 7121298999747529801888) (lf 110620845065368920025317422) (lf 139271))) (node (node (node (lf 7379382255801213173892) (lf 102265856147496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040468655) (lf 7449747535) (lf 141304359002337)) (node (node (lf 1237015) (lf 15705210986) (lf 1237015) (lf 1237015)) (lf 101717107974313) (lf 69825364451407) (lf 3195187)) (node (lf 8191210140627843104918) (lf 9298010295745849426076) (lf 131407546245323) (lf 3449251)) (node (lf 31338833174565) (lf 1613893) (lf 9372026984762366017710) (lf 1638407))) (node (node (node (lf 918828892453732484) (lf 119858847760436) (lf 918828892453732484) (lf 918828892453732484)) (lf 106114751783085) (lf 8781650092566125297862) (lf 3195139)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 34638576115755) (lf 141302345490593) (lf 3522881)) (node (lf 1335331) (lf 140200686117039) (lf 8389533805) (lf 139269)) (node (lf 8560081976655523119240) (lf 127007083520195) (lf 132507057856689) (lf 17046683655)))) (node (node (node (node (lf 548899) (lf 1835025) (lf 548899) (lf 548899)) (lf 3288703013) (lf 129206509478091) (lf 3080248)) (node (node (lf 401425) (lf 14228602938) (lf 401425) (lf 401425)) (lf 1482805) (lf 1745092) (lf 3211535)) (node (lf 6241394717) (lf 35738221977645) (lf 195719646969892) (lf 3514795)) (node (lf 99517413531813) (lf 106115691421857) (lf 1957999) (lf 1835013))) (node (node (node (lf 1613957) (lf 12886147136) (lf 1613957) (lf 1613957)) (lf 8707709976289488486564) (lf 6241755205) (lf 210015244501054)) (node (node (lf 99516071190675) (lf 139650862661696) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163456660) (lf 122610245001371) (lf 3211559)) (node (lf 4228112407) (lf 139100906021021) (lf 132506789159081) (lf 3408241)) (node (lf 127005338443943) (lf 9445602264933327044768) (lf 132507192090799) (lf 1245191))) (node (node (node (lf 630801) (lf 119858042454056) (lf 630801) (lf 630801)) (lf 16040452263) (lf 6375989319) (lf 141304358772929)) (node (node (lf 711652314142883974) (lf 15034171482) (lf 711652314142883974) (lf 711652314142883974)) (lf 101717107875993) (lf 123710025195727) (lf 3391797)) (node (lf 123705863954589) (lf 69823350956079) (lf 130857723322538) (lf 3219847)) (node (lf 10920724719606218129416) (lf 117111478853827) (lf 1657386792662171728) (lf 14630469639))) (node (node (node (lf 385055) (lf 131953475846196) (lf 385055) (lf 385055)) (lf 132504104607919) (lf 123709085573325) (lf 3326211)) (node (node (lf 10404368998033204142098) (lf 138554169589866) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834533905444192282) (lf 1153045214564843680) (lf 3227973)) (node (lf 3422871587) (lf 140200551866551) (lf 68727060930605) (lf 1245189)) (node (lf 1400875) (lf 128106595147973) (lf 132506789224625) (lf 11274616849)))) (node (node (node (node (lf 1597575) (lf 15704342545) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 120410416439491) (lf 208915598639164)) (node (node (lf 1450129) (lf 128655343566906) (lf 1450129) (lf 1450129)) (lf 33538930286629) (lf 14295793812) (lf 3326223)) (node (lf 10805813403) (lf 68723839311901) (lf 1612349146651181126) (lf 3457381)) (node (lf 810742502000967812) (lf 141300197744825) (lf 62129856897103) (lf 15704342533))) (node (node (node (lf 581639) (lf 1835160) (lf 581639) (lf 581639)) (lf 3154468903) (lf 13758980293) (lf 141304358887647)) (node (node (lf 117110136283283) (lf 15436677222) (lf 117110136283283) (lf 117110136283283)) (lf 12282290327) (lf 122060489179290) (lf 3457321)) (node (lf 12819112095) (lf 139101174472877) (lf 131957033337000) (lf 3359091)) (node (lf 127005875298467) (lf 5033730115) (lf 140203907735759) (lf 12080021511))) (node (node (node (lf 630829) (lf 131952670539816) (lf 630829) (lf 630829)) (lf 62126769446959) (lf 14966989007) (lf 141303419248833)) (node (node (lf 88520954929301) (lf 138553095848026) (lf 88520954929301) (lf 88520954929301)) (lf 106115288604825) (lf 140202833862815) (lf 3391803)) (node (lf 106113677893785) (lf 11732417495893935505438) (lf 1941613) (lf 3441021)) (node (lf 128104984289447) (lf 954873085387358340) (lf 132507192107217) (lf 15435874311))) (node (node (node (lf 1433745) (lf 12886392896) (lf 1433745) (lf 1433745)) (lf 132504104607913) (lf 123709085556937) (lf 3482023)) (node (node (lf 120407060603027) (lf 139654889193596) (lf 120407060603027) (lf 120407060603027)) (lf 104466222637226) (lf 876643) (lf 3195211)) (node (lf 11476983971) (lf 140200551833759) (lf 139104396091627) (lf 12080021509)) (node (lf 129204361732267) (lf 128106595131529) (lf 8892402629997261095088) (lf 1490961)))) (node (node (node (node (lf 873787397950718084) (lf 16912449553) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992683) (lf 981897982156300482) (lf 140754468831420)) (node (node (lf 5570256915) (lf 13423345728) (lf 5570256915) (lf 5570256915)) (lf 11363464594523139899412) (lf 778311) (lf 3162395)) (node (lf 12684894365) (lf 106115557187765) (lf 16040927463) (lf 3457383)) (node (lf 56628003282983) (lf 141300197728441) (lf 69826438324327) (lf 16912449541))) (node (node (node (lf 1630343) (lf 16912679036) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 15906480325) (lf 17114587327)) (node (node (lf 117110136348821) (lf 17047289982) (lf 117110136348821) (lf 117110136348821)) (lf 4362543157) (lf 68725718605853) (lf 3309867)) (node (lf 14966579355) (lf 7084401006900703232156) (lf 13355938164705535475754) (lf 3252619)) (node (lf 8486322024707362447494) (lf 13356277955) (lf 140203773485263) (lf 12482723847))) (node (node (node (lf 1679505) (lf 102266661453876) (lf 1679505) (lf 1679505)) (lf 91882494582086001678942224) (lf 16040714443) (lf 1157564758318907584)) (node (node (lf 720660063086346376) (lf 16107962480) (lf 720660063086346376) (lf 720660063086346376)) (lf 864792845495894168) (lf 1144037465621381278) (lf 3277119)) (node (lf 7084274890716363292816) (lf 140200686117051) (lf 7315742797) (lf 3408255)) (node (lf 128105521225897) (lf 6912794691) (lf 132507192074417) (lf 16107044871))) (node (node (node (lf 1695879) (lf 1835190) (lf 1695879) (lf 1695879)) (lf 8855301943827497287824) (lf 8265082710607389065360) (lf 3227913)) (node (lf 120409073901723) (lf 1548349) (lf 6913024067) (lf 3342673)) (node (lf 29140078370853) (lf 9371810785588751483038) (lf 139104127639725) (lf 12885426181)) (node (lf 102816082649251) (lf 1044945627757707400) (lf 811091) (lf 12885426193))))) (node (node (node (node (node (lf 286727) (lf 1736849) (lf 286727) (lf 286727)) (lf 1053937981860438178) (lf 12175256455500821782594) (lf 2089143)) (node (node (lf 1187857) (lf 17047142526) (lf 1187857) (lf 1187857)) (lf 3959840803) (lf 679955) (lf 3293453)) (node (lf 1946378261) (lf 68723570860085) (lf 7315431461) (lf 3277149)) (node (lf 95119098552483) (lf 11806208975238511067168) (lf 1080994218401956012) (lf 1736837))) (node (node (node (lf 1122437) (lf 12080840756) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 7315497035) (lf 69826438225983)) (node (node (lf 1220629) (lf 128655746220096) (lf 1220629) (lf 1220629)) (lf 103366442524820) (lf 51133398278171) (lf 3227941)) (node (lf 6375612447) (lf 103916399665309) (lf 132506789404873) (lf 3285391)) (node (lf 100616656707747) (lf 9445602264933595545776) (lf 132507192090855) (lf 1187847))) (node (node (node (lf 7379454313395251101828) (lf 105564391079976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226795) (lf 5302214727) (lf 141304359002305)) (node (node (lf 87421443301523) (lf 16107864176) (lf 87421443301523) (lf 87421443301523)) (lf 101717107974297) (lf 69825364451359) (lf 3227955)) (node (lf 1318945) (lf 9298023808193998979228) (lf 130307900137643) (lf 3473785)) (node (lf 10920724719606218145828) (lf 5167947843) (lf 8855513644349823500462) (lf 1638535))) (node (node (node (lf 253969) (lf 15033860148) (lf 253969) (lf 253969)) (lf 132503030849709) (lf 1712209) (lf 3219847)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455804051498) (lf 140752589668560) (lf 3547567)) (node (lf 2617548835) (lf 140200686117023) (lf 7584194637) (lf 1187845)) (node (lf 8560118005452542083208) (lf 127007486189767) (lf 141303419347121) (lf 17046757502)))) (node (node (node (node (lf 9518817198302440767492) (lf 1835153) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 120410282221763) (lf 2072701)) (node (node (lf 663569) (lf 119859250413626) (lf 663569) (lf 663569)) (lf 33538930286643) (lf 14295793812) (lf 3244303)) (node (lf 4093878293) (lf 35738221977629) (lf 1603340847549022244) (lf 3375461)) (node (lf 6641602578041397330052) (lf 141300197744829) (lf 62129856929895) (lf 1835141))) (node (node (node (lf 73735) (lf 1638552) (lf 73735) (lf 73735)) (lf 3288719399) (lf 7315497029) (lf 1720444884026638398)) (node (node (lf 117108257235091) (lf 1736904) (lf 117108257235091) (lf 117108257235091)) (lf 12819308727) (lf 14899962058) (lf 3227943)) (node (lf 6375858207) (lf 106115557138605) (lf 131957033582792) (lf 3441009)) (node (lf 127005875314855) (lf 9445602263833815416992) (lf 140203907735783) (lf 1245319))) (node (node (node (lf 368645) (lf 15033761832) (lf 368645) (lf 368645)) (lf 16040583343) (lf 7449862223) (lf 141304224686305)) (node (node (lf 819738705199775878) (lf 126458467762266) (lf 819738705199775878) (lf 819738705199775878)) (lf 106115288703145) (lf 140202833862875) (lf 3424565)) (node (lf 106113677910169) (lf 69823350956063) (lf 1071986469458493610) (lf 3375485)) (node (lf 97318121824421) (lf 117111747289283) (lf 1657386792662171696) (lf 14630838362))) (node (node (node (lf 647199) (lf 138550545711156) (lf 647199) (lf 647199)) (lf 106114751766697) (lf 123709085573321) (lf 3350935)) (node (node (lf 102815008792731) (lf 139653681234026) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 1153045214564843680) (lf 3342661)) (node (lf 6644097059) (lf 140200551866543) (lf 8389501005) (lf 1245317)) (node (lf 10994520702001000833058) (lf 110514274869385) (lf 141303419117745) (lf 11275477032)))) (node (node (node (node (lf 1335443) (lf 15704662122) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 129206509461699) (lf 1711436585126035516)) (node (node (lf 1712273) (lf 131953878499386) (lf 1712273) (lf 1712273)) (lf 11363464596172608782372) (lf 14295793812) (lf 3195157)) (node (lf 10537361557) (lf 68723570810925) (lf 1612349146651181094) (lf 3359079)) (node (lf 810742502202318980) (lf 106115691323553) (lf 62129856897071) (lf 15704563818))) (node (node (node (lf 1122439) (lf 15436284006) (lf 1122439) (lf 1122439)) (lf 4228243499) (lf 15906480331) (lf 141304358756543)) (node (node (lf 99516339658901) (lf 15705112682) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552431766) (lf 14698496154) (lf 3162411)) (node (lf 14966595743) (lf 139101174472861) (lf 1925227) (lf 3391859)) (node (lf 127005875364007) (lf 5570601027) (lf 140203907735727) (lf 12080701492))) (node (node (node (lf 9887797121271134814212) (lf 138549740404776) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 35737416605737) (lf 16040730831) (lf 1157564759124345056)) (node (node (lf 88520954929289) (lf 139652607492186) (lf 88520954929289) (lf 88520954929289)) (lf 864792845495992488) (lf 140202699612367) (lf 3440955)) (node (lf 123705863938201) (lf 106115691405495) (lf 7584194667) (lf 3473789)) (node (lf 128105521160359) (lf 954875284410613892) (lf 132507192107185) (lf 15436144742))) (node (node (node (lf 1695889) (lf 1638582) (lf 1695889) (lf 1695889)) (lf 7084346957107568115856) (lf 132505178579145) (lf 3547567)) (node (lf 120409073885339) (lf 104466222637210) (lf 811075) (lf 3293515)) (node (lf 93469629776035) (lf 7084410014100092207262) (lf 132507057873101) (lf 12080685108)) (node (lf 102815948431523) (lf 1044949476249747652) (lf 9445818464107209818288) (lf 1491089)))) (node (node (node (node (lf 73733) (lf 16912621692) (lf 73733) (lf 73733)) (lf 15906218155) (lf 1053955576194228418) (lf 17181941948)) (node (node (lf 10134659219) (lf 14228652096) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608667668) (lf 6376022087) (lf 3195163)) (node (lf 12684861589) (lf 106115557187757) (lf 15638257831) (lf 3506535)) (node (lf 56628003266595) (lf 106115557105825) (lf 61030076833839) (lf 16912523388))) (node (node (node (lf 1188959098322862084) (lf 17046896766) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879702699) (lf 1062963875027697860) (lf 140203773386943)) (node (node (lf 6641530511650192507012) (lf 14631469146) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3825639465) (lf 1567303803656044572) (lf 3178801)) (node (lf 12819095703) (lf 9298023808194401697964) (lf 13355938164705535279146) (lf 3375481)) (node (lf 8486322024707295297670) (lf 13624713411) (lf 140203773485231) (lf 12483354682))) (node (node (node (lf 1417373) (lf 105565196386356) (lf 1417373) (lf 1417373)) (lf 91882494649641645491191824) (lf 14966972615) (lf 1157563658807279808)) (node (node (lf 828746454143238280) (lf 16913268860) (lf 828746454143238280) (lf 828746454143238280)) (lf 1531963) (lf 1144036915530023070) (lf 3309887)) (node (lf 8264866511433774596240) (lf 106115691372719) (lf 7315742765) (lf 3441023)) (node (lf 128105521160329) (lf 6912860231) (lf 141303419363537) (lf 16107233392))) (node (node (node (lf 1433759) (lf 15436529766) (lf 1433759) (lf 1433759)) (lf 8855301943827363070096) (lf 8855378520966094717072) (lf 3178765)) (node (lf 120409073868947) (lf 35738222026805) (lf 6913024035) (lf 3359063)) (node (lf 3020234789) (lf 9371810785588483047582) (lf 139104396091597) (lf 12885991488)) (node (lf 129204361715875) (lf 1044949476249747592) (lf 811059) (lf 12886089792))))) (node (node (node (node (node (lf 286739) (lf 14630469649) (lf 286739) (lf 286739)) (lf 1417261) (lf 12175328513094859710530) (lf 1892535)) (node (node (lf 139273) (lf 105565599039546) (lf 139273) (lf 139273)) (lf 3959840787) (lf 6107586627) (lf 3326221)) (node (lf 6241361947) (lf 68723570860077) (lf 195720318304324) (lf 3342685)) (node (lf 99517145063587) (lf 11806208974138999439392) (lf 1135037413930401964) (lf 14630469637))) (node (node (node (lf 1220741) (lf 1491096) (lf 1220741) (lf 1220741)) (lf 15906218149) (lf 5436448837) (lf 210015244632158)) (node (node (lf 1243008891726479364) (lf 131954281152576) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 101167217803412) (lf 12765570287955625001034) (lf 3309861)) (node (lf 4228112411) (lf 139100906021045) (lf 132506789404841) (lf 3309935)) (node (lf 127004935774371) (lf 9445602264933595545760) (lf 140203907735787) (lf 1105937))) (node (node (node (lf 237585) (lf 13423149096) (lf 237585) (lf 237585)) (lf 16040452267) (lf 6375989323) (lf 141304358904033)) (node (node (lf 100615582834835) (lf 16913170556) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719529) (lf 8523604047) (lf 3309875)) (node (lf 1297054836638056464) (lf 1564735) (lf 131407411765419) (lf 3539321)) (node (lf 10920724715757726105608) (lf 1459208065340948484) (lf 9372026984762097385646) (lf 1736711))) (node (node (node (lf 385041) (lf 126455917625396) (lf 385041) (lf 385041)) (lf 106114751783081) (lf 1513254010252525584) (lf 3227907)) (node (node (lf 50031738707987) (lf 139653412798566) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455804051482) (lf 123709957996704) (lf 3178821)) (node (lf 2885984291) (lf 105015911309487) (lf 7584194605) (lf 1089553)) (node (lf 8560118009301034123400) (lf 1035941177416278150) (lf 132507057660081) (lf 1245201)))) (node (node (node (node (lf 1204359) (lf 15435874321) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 129206375243971) (lf 208915598770268)) (node (node (lf 1187977) (lf 15033909306) (lf 1187977) (lf 1187977)) (lf 31339638579237) (lf 1745044) (lf 3260687)) (node (lf 6241361941) (lf 68723839311925) (lf 195720318058532) (lf 3391845)) (node (lf 774711505958748292) (lf 106115691389105) (lf 69826572574827) (lf 15435874309))) (node (node (node (lf 188423) (lf 1736856) (lf 188423) (lf 188423)) (lf 4228259887) (lf 7315628109) (lf 17249067247)) (node (node (lf 99516339626131) (lf 14631370842) (lf 99516339626131) (lf 99516339626131)) (lf 105015642742935) (lf 122060489179290) (lf 3309863)) (node (lf 10805829787) (lf 106115557138589) (lf 131957033582760) (lf 3457393)) (node (lf 100617059360931) (lf 1597507) (lf 132507192058063) (lf 11274616839))) (node (node (node (lf 368669) (lf 126455112319016) (lf 368669) (lf 368669)) (lf 8781505959783715651750) (lf 14027448523) (lf 141304224686273)) (node (node (lf 819742003801809030) (lf 128657491050586) (lf 819742003801809030) (lf 819742003801809030)) (lf 106115288703129) (lf 123710025195679) (lf 3473717)) (node (lf 123705863954585) (lf 69823216705583) (lf 129758144315562) (lf 3391869)) (node (lf 128104447402149) (lf 117111747322053) (lf 1657386792661942320) (lf 1835015))) (node (node (node (lf 9961593105864873607174) (lf 139650057355316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 132505178595529) (lf 3416479)) (node (node (lf 120407194837147) (lf 138554572243056) (lf 120407194837147) (lf 120407194837147)) (lf 103916399583387) (lf 140752589553824) (lf 3227975)) (node (lf 11208532131) (lf 140200551866527) (lf 8389500973) (lf 11274616837)) (node (lf 10994736874783114616866) (lf 128107132035269) (lf 9445818464107210014928) (lf 12080021521)))) (node (node (node (node (lf 1597587) (lf 16107044881) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 129207314800843) (lf 141304224653501)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 11363464596172608782356) (lf 778323) (lf 3227925)) (node (lf 12684861595) (lf 68723570810909) (lf 1612345298024710182) (lf 3408231)) (node (lf 1368103) (lf 141300197744817) (lf 69826572574799) (lf 16107044869))) (node (node (node (lf 1237127) (lf 15704719466) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 14027432133) (lf 17114718431)) (node (node (lf 117108525703317) (lf 16107765872) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 122060489179290) (lf 3195179)) (node (lf 10671579287) (lf 139100905971885) (lf 59930565173291) (lf 3424627)) (node (lf 8486285992611741450374) (lf 6644342851) (lf 131407411994831) (lf 1490951))) (node (node (node (lf 1286289) (lf 139649252048936) (lf 1286289) (lf 1286289)) (lf 62126769446953) (lf 13893198023) (lf 1157564759124345024)) (node (node (lf 88520954912905) (lf 15436873830) (lf 88520954912905) (lf 88520954912905)) (lf 864792845495992472) (lf 140202699612319) (lf 3522875)) (node (lf 123708011454621) (lf 106115691405487) (lf 68727060930667) (lf 3359103)) (node (lf 128104447402121) (lf 954875284611965060) (lf 141303419363561) (lf 15704342535))) (node (node (node (lf 1302663) (lf 1736886) (lf 1302663) (lf 1302663)) (lf 8855234388183685070992) (lf 132506252353741) (lf 3383707)) (node (lf 102815008776339) (lf 103366643761306) (lf 811043) (lf 3178833)) (node (lf 1351717) (lf 9371810785588751548590) (lf 132507057873069) (lf 1491077)) (node (lf 129204227498147) (lf 936859236700815496) (lf 9445818464106941382832) (lf 12482723857)))) (node (node (node (node (lf 172037) (lf 17046683665) (lf 172037) (lf 172037)) (lf 11879686309) (lf 1679437) (lf 16980476092)) (node (node (lf 10403094675) (lf 119859653066816) (lf 10403094675) (lf 10403094675)) (lf 103916265447573) (lf 1540282755110715414) (lf 3277083)) (node (lf 846764701413228692) (lf 106115557187741) (lf 131407143297191) (lf 3391851)) (node (lf 10846892702916925472774) (lf 141300197728433) (lf 69826438291535) (lf 17046683653))) (node (node (node (lf 110512261243017) (lf 98967321215016) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 5436465223) (lf 1153061708313116862)) (node (node (lf 7822122132367603810436) (lf 1835220) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362543145) (lf 1826911) (lf 3211569)) (node (lf 14966579351) (lf 9298023808194401697948) (lf 13355929156955920744490) (lf 3408249)) (node (lf 1384489) (lf 13624729795) (lf 140203773452463) (lf 12885426183))) (node (node (node (lf 1679517) (lf 13423247412) (lf 1679517) (lf 1679517)) (lf 91882494649641645356941328) (lf 16040714439) (lf 3162371)) (node (node (lf 828750302635278472) (lf 17047486590) (lf 828750302635278472) (lf 828750302635278472)) (lf 34638710399027) (lf 141302345490641) (lf 3350935)) (node (lf 8265006124671624773776) (lf 106115691372703) (lf 68726792478797) (lf 3473791)) (node (lf 6789194545579406164104) (lf 12027736546106338197510) (lf 141303419347177) (lf 16912449543))) (node (node (node (lf 1695903) (lf 15704965226) (lf 1695903) (lf 1695903)) (lf 3959857203) (lf 8855446076609906966672) (lf 3195149)) (node (lf 837756402579759250) (lf 68723839311931) (lf 7181459523) (lf 3408215)) (node (lf 3557105701) (lf 1581121) (lf 139104396091565) (lf 1638405)) (node (lf 129205167055019) (lf 1044949476249731208) (lf 679987) (lf 1638417))))) (node (node (node (node (node (lf 548883) (lf 14630920282) (lf 548883) (lf 548883)) (lf 3020251173) (lf 120410416455883) (lf 17047535798)) (node (node (lf 270353) (lf 13423296570) (lf 270353) (lf 270353)) (lf 11289668610479358230546) (lf 6107586579) (lf 3162383)) (node (lf 2214830101) (lf 68723570860061) (lf 195720318304292) (lf 3318163)) (node (lf 99517413499043) (lf 106115691421873) (lf 1135039063399170220) (lf 14630821978))) (node (node (node (lf 1351813) (lf 12483493946) (lf 1351813) (lf 1351813)) (lf 15906349229) (lf 6241787981) (lf 210015244632126)) (node (node (lf 86321931657363) (lf 138551351017536) (lf 86321931657363) (lf 86321931657363)) (lf 103366241058964) (lf 12765570287405265141786) (lf 3162407)) (node (lf 6375596059) (lf 139100906021037) (lf 128108608430249) (lf 3375473)) (node (lf 100617059377319) (lf 9445602264933595480224) (lf 132507192090831) (lf 1187975))) (node (node (node (lf 368657) (lf 14228455464) (lf 368657) (lf 368657)) (lf 12819226791) (lf 7449731147) (lf 141304358904001)) (node (node (lf 100615985504407) (lf 17047388286) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719513) (lf 8523603999) (lf 3375413)) (node (lf 106113677910173) (lf 69823350956091) (lf 130857723322570) (lf 3187075)) (node (lf 10920724719606218145800) (lf 112713432342723) (lf 1974385) (lf 1736839))) (node (node (node (lf 647185) (lf 128654940913716) (lf 647185) (lf 647185)) (lf 132503030849705) (lf 114912858317001) (lf 3293443)) (node (node (lf 10404224882845128286226) (lf 131957099724906) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584825526706189451290) (lf 140752589668512) (lf 3195205)) (node (lf 2886000675) (lf 105015911309471) (lf 68727060930637) (lf 1187973)) (node (lf 8560118009301034107016) (lf 1035941177349128326) (lf 141303419314353) (lf 1245329)))) (node (node (node (node (lf 1335431) (lf 15436226662) (lf 1335431) (lf 1335431)) (lf 4094009381) (lf 129207314784459) (lf 208915598770236)) (node (node (lf 1319057) (lf 126456320278586) (lf 1319057) (lf 1319057)) (lf 33538661834789) (lf 14295793812) (lf 3293455)) (node (lf 6241624093) (lf 68723839311917) (lf 1892455) (lf 3424613)) (node (lf 810740302977712260) (lf 106115691389089) (lf 69826572574823) (lf 15436128358))) (node (node (node (lf 319495) (lf 14630977626) (lf 319495) (lf 319495)) (lf 7449485359) (lf 14027432139) (lf 17249067231)) (node (node (lf 117108525670547) (lf 1835208) (lf 117108525670547) (lf 117108525670547)) (lf 12819292311) (lf 14899962010) (lf 3424553)) (node (lf 10805829783) (lf 139101174472885) (lf 128108541313192) (lf 3482023)) (node (lf 127005338427555) (lf 4765294659) (lf 132507192058031) (lf 11275395112))) (node (node (node (lf 630813) (lf 128654135607336) (lf 630813) (lf 630813)) (lf 1450033) (lf 14027448519) (lf 141304224555201)) (node (node (lf 819742003734659206) (lf 131956025983066) (lf 819742003734659206) (lf 819742003734659206)) (lf 101716973658265) (lf 140202833862863) (lf 3359035)) (node (lf 123708011454623) (lf 69823216705567) (lf 130857655943338) (lf 3416479)) (node (lf 97318121824393) (lf 918844288368394372) (lf 1657386792527724592) (lf 1835143))) (node (node (node (lf 1302673) (lf 12483739706) (lf 1302673) (lf 1302673)) (lf 132504104607917) (lf 132506252353743) (lf 3449251)) (node (node (lf 102814874558611) (lf 139654083887216) (lf 102814874558611) (lf 102814874558611)) (lf 105015911211163) (lf 843875) (lf 3162443)) (node (lf 11476967587) (lf 140200551833775) (lf 110016824881924623630434348) (lf 11275378728)) (node (lf 102816082665643) (lf 114912455598217) (lf 9445818464107210014896) (lf 12080783412)))) (node (node (node (node (lf 1597603) (lf 16107315312) (lf 1597603) (lf 1597603)) (lf 11611234469) (lf 129207314768067) (lf 17181941996)) (node (node (lf 1812111379) (lf 139650460008506) (lf 1812111379) (lf 1812111379)) (lf 11363446580124630417428) (lf 680007) (lf 3277077)) (node (lf 10805813397) (lf 95507501207548606221221916) (lf 1612349146650951718) (lf 3424615)) (node (lf 56627600613411) (lf 141300197744801) (lf 69826572574767) (lf 16107217008))) (node (node (node (lf 1368199) (lf 16107372656) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 15906513101) (lf 17114718399)) (node (node (lf 117110136316053) (lf 16913072252) (lf 117110136316053) (lf 117110136316053)) (lf 35737953542185) (lf 68725718605901) (lf 3244331)) (node (lf 12819095707) (lf 139100905971869) (lf 13355938164705535475786) (lf 3473779)) (node (lf 8486322021408760414342) (lf 5033746499) (lf 131407411994799) (lf 1491079))) (node (node (node (lf 1417361) (lf 12215287860) (lf 1417361) (lf 1417361)) (lf 91880723694654925561987088) (lf 14966972619) (lf 1157564759124213952)) (node (node (lf 101715631349909) (lf 15705309290) (lf 101715631349909) (lf 101715631349909)) (lf 833265998702641304) (lf 1008928926708908190) (lf 3277117)) (node (lf 123708011454617) (lf 106115691405471) (lf 8389501035) (lf 3383707)) (node (lf 128104984289445) (lf 1630279) (lf 132507192074449) (lf 15704580202))) (node (node (node (lf 1433735) (lf 14631223386) (lf 1433735) (lf 1433735)) (lf 8855301943827497320592) (lf 132506252353737) (lf 3211529)) (node (lf 120407194820755) (lf 104466155389082) (lf 7181492323) (lf 3211601)) (node (lf 3557072931) (lf 9371810785588751548574) (lf 139104127639757) (lf 12483338298)) (node (lf 129205167038635) (lf 8560226109437932765320) (lf 9445818463007429755056) (lf 12483436602)))) (node (node (node (node (lf 303109) (lf 17046839422) (lf 303109) (lf 303109)) (lf 12685025453) (lf 5167996997) (lf 140754468831420)) (node (node (lf 10403111059) (lf 15033958464) (lf 10403111059) (lf 10403111059)) (lf 103915996881045) (lf 1794139) (lf 3211553)) (node (lf 1302559) (lf 139101174472891) (lf 15503777959) (lf 3441003)) (node (lf 10847144907794593103878) (lf 141300197728417) (lf 69826438291503) (lf 17046741118))) (node (node (node (lf 6198790635083801870468) (lf 12215189544) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 6376005711) (lf 141304359002353)) (node (node (lf 7822230220957683957892) (lf 15436775526) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288719541) (lf 8523604059) (lf 3309873)) (node (lf 14966841503) (lf 9298023808194401632412) (lf 13355938164155175485482) (lf 3424633)) (node (lf 26940786663461) (lf 111063963566275) (lf 9372026984762366017742) (lf 12886007872))) (node (node (node (lf 1679533) (lf 14228553780) (lf 1679533) (lf 1679533)) (lf 97318524526761) (lf 16040845519) (lf 3187075)) (node (node (lf 828750302635262088) (lf 128658296356966) (lf 828750302635262088) (lf 828750302635262088)) (lf 34638710399019) (lf 123710025113761) (lf 3440961)) (node (lf 8265006124671624741008) (lf 140200686117047) (lf 68726792478765) (lf 3539327)) (node (lf 8560118009301034123428) (lf 113812943986883) (lf 132507057856721) (lf 16912539772))) (node (node (node (lf 1695919) (lf 16107618416) (lf 1695919) (lf 1695919)) (lf 3557187619) (lf 745555) (lf 3244301)) (node (lf 981871590655615122) (lf 33539064504365) (lf 7181459491) (lf 3490135)) (node (lf 3557138469) (lf 11806208975238779568176) (lf 1135039063399416012) (lf 1638533)) (node (lf 129205167022243) (lf 1663051) (lf 203416228479026) (lf 1638545))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ce43882b910ad 0x23d643882bd107d 0x123a47bc2b910e1 0xb2406e48f9816e) (w 0x23f61dd854691f7 0x183447fc66f0ea1 0x240e344806c9203 0x1b433087490d11)) (q (w 0xc3430749058016 0xbca484c561120f 0x134c255490b8632 0x182487c415121b) (w 0x19ea488c5790aee 0x2c029865d0e8e 0x245620b854c9227 0x144a32ec65d0015))) (q (q (w 0x198c33e49178b16 0x1a26344867d80a6 0x153c113843300c1 0xca448849198a92) (w 0x1c4633887109237 0x12ba48ec7430a0a 0x1cbc38c491f81f6 0x248e3a7873c9243)) (q (w 0xf0428449258e1a 0x24a62198616924f 0x14fa495c58b11a9 0x155c29b492d89e2) (w 0x154c29c492f89e2 0x13cc005493189e2 0x141a331c6630cc2 0x1d5c389493389de)))) (q (q (q (w 0x9f41818292926b 0x248e49186c8926f 0x1d6a376c7390dd9 0x7414b49398e82) (w 0x190c30b493b803e 0x1b3e33a86ce927b 0x1d0a355c7390d55 0x13bc284493f8e5e)) (q (w 0x1cf4336870d1283 0x1cfc3a0872a9287 0x251e49a873a928b 0x1cec4a4c7570ea9) (w 0xa5a4a6c6271297 0x253e39e874f0d92 0xeaa4a8c33100c1 0x24fc358495384e2))) (q (q (w 0x255623b84ea927f 0x1d32485c3591215 0xf2c24449578e9e 0x256e33886b092b3) (w 0xea24aec32505e5 0x1d54314495f84e2 0x165431249618cea 0x252e4a5862892c7)) (q (w 0x24ca363c9610d8d 0x1d2434d49618ac2 0x18a422586268d37 0x19bc39f860892cb) (w 0x1cfc3a086de92cf 0x25ae39d860892d3 0x1a624b6c7550cea 0x25b431446998e8e))))) (q (q (q (q (w 0x25c6337873e92df 0x189a4b9c3cd0911 0x163c4a649759272 0x15f4030494d8c12) (w 0x25e63a7870c92ef 0x12f44bdc96d0c49 0x25fe3a786c892fb 0x18924a7c94f0c11)) (q (w 0xf5c28844418882 0x260e12380809303 0x2616277858f0a25 0x14424c3c4ef0a29) (w 0x262e2c7898989de 0x25024bbc57b12ed 0x14224c6c021003e 0x1d563aa86750e16))) (q (q (w 0x1aba4c7c9490e15 0x167431246af8e82 0x264e197861a9323 0x25ac33a8713130d) (w 0x26564c6878c92d7 0x1a424cbc30305c9 0xa82335c06d0cd6 0xb2c4a946918632)) (q (w 0x2666165895e92a7 0x183a220c43f0881 0x267617e899b8ac2 0xd4434687230db1) (w 0x24d4385468d80da 0x267e05b848c8db3 0x1d2a37dc7570df5 0x1cf430449a19292)))) (q (q (q (w 0x1e424d2c66d1347 0x269436449a78aae 0x26962c4897a8d93 0x18224d4c5890c49) (w 0x1ac433889ab8e86 0x1ac619782a28ce3 0xb444d6c15701b9 0x16c423685f4935f)) (q (w 0x184199861a9363 0x26ce30b857d0af6 0x25424dac15509cd 0x6ac0f249518666) (w 0x19344d949b7858a 0xcf402d833a9367 0xeec21883d28677 0x1bbe3a386ee867b))) (q (q (w 0x26e628289010e1d 0xea24ddc30d0c21 0x155c30649bd86be 0xd1417c83a6937f) (w 0x197632f865c9383 0x1cfa32fc34505e1 0x19ec029473f9202 0x240625e84ae8cf7)) (q (w 0xae413e82fb0525 0x27162ab89069387 0x14fc29c84230805 0x1a26344806c8847) (w 0x1412330c7490cc1 0x272627889c78aa6 0x18724e5c5570c1d 0x120432e49cd8aa2)))))) (q (q (q (q (q (w 0x27462cc8512939f 0x172a47fc8ff0e1d 0x23fc4e549d3837e 0x275e2cc851093ab) (w 0x1b824ecc70b0a0d 0x18fc30b46738ce6 0x276e31f86188dc3 0x141a4eec4f10a0d)) (q (w 0x277e39e866d0e1a 0x18924f0c2f90c39 0x9542e549e38b1a 0x33c16180de93cb) (w 0x23403787a70192 0xf5c1fa49e7811e 0x5f44a049e98782 0x5f414d49eb8782))) (q (q (w 0xad406e87e693db 0x17fa4f7c08f011a 0xb92398c6750e62 0x1d0438b49f185f6) (w 0x14124fac75b13e7 0x1d6c31249f78aa2 0x1fda337c7170cde 0x5f449947f785e6)) (q (w 0xb4c05b82d893f3 0x27f605882a693f7 0x27fe2c584f70a21 0x1d42500c17d0525) (w 0x28163088a0392ce 0x1892503c73f0c11 0x2dc06f4a099342 0x18242b0873e9417)))) (q (q (q (w 0x19b43a6860c8e7f 0x19d43a5860c8cdb 0x18d42a346758e26 0x31405b89e6941b) (w 0x279e4f787f30fce 0x18424f7c2b90c11 0xb3406f4a0f8606 0x23c04687e7016e)) (q (w 0x284e2b085049423 0x123a50ac3f50ffd 0x15543064a178146 0x1cbc38c85109433) (w 0x1a2e345806c8e33 0x189a50dc55313b9 0x279c3f74a1d868e 0x287e397872c93cf))) (q (q (w 0x1fde1a283470fed 0x1fec4f3c2b913cd 0x19bc4c54a218ca2 0x189449c87349447) (w 0x24e6277858f0bfe 0x189a512c5890a91 0x15842e449c19382 0x158433a898a944f)) (q (w 0x1c6638c875c8ceb 0x1ca2514c7410e1d 0x284a336c5c90cda 0xf5c50a4a2b89de) (w 0x173a50ac093011a 0x9f41494a2d84aa 0x940148490945f 0x9408d89769463))))) (q (q (q (q (w 0x144436c85049467 0x28d61dd841a8db3 0x237a343c7470d0d 0x21ba51bc4ef09e2) (w 0x16cc2fa4a3984fa 0xdc4c14a3b84ce 0x1cce39985fe9307 0xa94150811b0179)) (q (w 0x1c5e4ba8716947b 0x1c662fd87190c4d 0xdd24bac4c70c51 0x1821bac37700f6) (w 0x12ac11381151252 0x28fe30d8377895e 0x290602e805b0b05 0x189c521c34710e1))) (q (q (w 0x143427983c4948b 0x17c2c04a478a0e 0x45448c457f8afe 0x1ca22c0c2f705e2) (w 0x172c524c60f12ae 0x293627785129497 0x293e32884770be9 0x2fe18c831d017d)) (q (w 0x172c0ba824f03b9 0x1d5c38687270a0e 0x1c3638a87130e9e 0x1c4e1e0846307e9) (w 0x1c3c39685050b92 0x1d6c3ae87410e5e 0x262c1eb84990c4a 0x231401e85610e1a)))) (q (q (q (w 0x22f432788ab105a 0x22fc16284ef0b1e 0xac430188c70c0a 0x230c32888bc8e1b) (w 0x2fc06f470d8e1a 0xf445e8157074a 0x1c341628783018a 0x26ba05fc82d1156)) (q (w 0x22f4416870d807a 0xe8a05fc8ab017e 0x7fc178470f85f2 0x1cb62cc86248e4f) (w 0x21d2397c47109c9 0x268430740bf817e 0x268601e80dc8eaf 0x6420b8c17105e1))) (q (q (w 0x154c4604a5182de 0x29560ab88bc94a7 0xbc2373c7490dcd 0x1ce43744a5783fa) (w 0x1986330800a8dd3 0x172252cc155074d 0xc7c30d4a499492 0x17bc21b85f494b7)) (q (w 0x297e2aa860e94bb 0x1d363a7874d1335 0x1a0e02987070d05 0x1842530c10d0529) (w 0x86c1014a63862a 0x1a1e343806c94cb 0x182533c1f705e1 0xbca534c5730aea))))))) (q (q (q (q (q (q (w 0x4441d24a6b8272 0x1c763a7871c94db 0x12ca365c7410d95 0xf406f4a6f8a86) (w 0x29ce20a846094e3 0x151a53ac03d07f5 0x172253bc4150b6a 0x10542a34a79884e)) (q (w 0x29f60ab84ec94f7 0x2fe05f835310e9 0x12aa53fc3530c0d 0x17c1a14a81882a) (w 0x9de10a82769507 0x28d219ec0290679 0x9c0c54a358862 0x63e013818e8317))) (q (q (w 0x6420c6c0270319 0xa41ea4191804e 0xf3e01483ce87ab 0x6d21e9c02907a5) (w 0xdc0dd41b5806e 0x6de01b81b68377 0x64a0aec08f02b9 0xd40674193804e)) (q (w 0x6e601b81b8819f 0x332065c0350195 0xd406440cd806a 0x56e047815a8193) (w 0xfa020c0330081 0x23c0af403f8066 0x566047815882bf 0x9e213dc09104f5)))) (q (q (q (w 0x24413942798122 0x9d6048827484e7 0x2ea05ec0250179 0x24c23d40bb804a) (w 0x11f6049847c88f7 0x10a23cc09308f1 0xa41e840438066 0xf9601c83e487a3)) (q (w 0x9da1f3c03907cd 0x85c52842778122 0x6e00d803a94a3 0xf1201dc08b08c9) (w 0xc41ee43c58042 0x67e017819e87bb 0x6020cec02f0339 0x22412b4181803e))) (q (q (w 0x29600e80a484af 0x9720a2c0870289 0x22412c425d8112 0x96e044825a84b3) (w 0x2a232c4ef0db1 0x199c00546658cca 0x2e334800a8ccf 0x14a334c68100a5)) (q (w 0x1a14029467f8cfe 0x1b6347806c80a7 0xa1a340c6c5050d 0x1b0414346858d86) (w 0x1a3e39b85fe850f 0x1bfa2ffc7350bfd 0x1b8c36a46c18e12 0x1b163a786d08d87))))) (q (q (q (q (w 0x1cca368c74f0e01 0x1d042ff46d58e9e 0x1a9e3a386a68bff 0x1a4a359c7470d65) (w 0x1d2435a46938e92 0x1b663a486f08d6b 0x19e2143c749050d 0x1ce434a46798e72)) (q (w 0x1a8e39c86a28d2b 0x1a12332c7390cc9 0x1c8c33446858e72 0x1b8e38386f28cd3) (w 0x1b2333c7070ccd 0x1b74005406d8e0e 0x14e36e80528017 0x6201ac0350031))) (q (q (w 0xcc00c407980f2 0xde01b80188067 0x6201cc0390031 0x1dc00c407580ea) (w 0x1b763d2801880ef 0x62378c7a70031 0x1eec00c46f38f96 0x1c063d780188dff)) (q (w 0x62383c7d30031 0x1ecc00c47098f56 0x1cce3e180188e47 0x6239ac7d70031) (w 0x1f3c00c47378fc6 0x1d063ef80188e73 0x623a3c7b70031 0x1f1c00c47498f7e)))) (q (q (q (w 0x663ed80188e9f 0x202006c00d0101 0x44040400f801e 0x214015801a8023) (w 0xae01180408037 0x10a01fc023007d 0x8ec13b40418046 0x9e0138a508087)) (q (w 0x1b72011c0230065 0x1d9c37840338eca 0x9de3c386f28103 0x1c0236ec7770dfd) (w 0x1e3c38346f18ede 0x1bfe3b587088de7 0x1cca380c7730e45 0x1e4c39a47078efe))) (q (q (w 0x1c8e3cf87368e13 0x1d02399c78b0e71 0x1dd43a347358f36 0x1ce63bd87488e6f) (w 0x623a0c7830e9d 0x5ec49940198f2e 0x62e10b818a82f7 0x1d1e2a3821b0a9d)) (q (w 0x1d2613e82b71401 0xa9415182230319 0x24da3b2c0b10e9f 0x5bc0c5476782fa) (w 0x151c3a385868317 0x1dce02e80fc8ed7 0x15223b2c0130ec9 0x2340204775842a)))))) (q (q (q (q (q (w 0x1dde49588d68083 0xfd23bdc13d019d 0xf341fa477f8792 0x1e3e09e80c88f0f) (w 0x1e4e03c807509b1 0x117c2e2807b09b1 0x15842ab88e68f37 0x1e9627885048f3f)) (q (w 0x1e9e51b85570a09 0x3f23d5c7a511d5 0x278c43e47af8272 0x155c47547b390fe) (w 0x18a23d5c7ab0f6f 0x27423ddc86f1486 0x116c1f347bf89ee 0x1f1e09e80cc8f87))) (q (q (w 0x115c2a787470401 0x29a42a347cb80fe 0x7fc53485488f9f 0x91412481728fa7) (w 0x1f6e099815a8faf 0xa8a3efc55710f9 0x16023f1c0b9065a 0x116c1fd492b83fe)) (q (w 0x7c42a549d188a2 0x237425f88c89403 0x1d2617d874894a3 0x2a1641f82bb10ad) (w 0x1d6c4b88a878c12 0x210c15d885a9513 0xaf415c883c9517 0x1a6c4814a8b9516)))) (q (q (q (w 0xd1c3638748951b 0x2a3e27788be8d8f 0x2442548c6d50eb1 0x2a4e30b861b0666) (w 0x1b52546ca8d01cd 0x3c13b4a9584fa 0x201e4038011001a 0x244a34ac6950cfd)) (q (w 0x13c436a40e581ca 0x1824549873d11ae 0x1b1c23f82bb113e 0x1e2c405884b1192) (w 0x1b1e13e8a5111ba 0x1a223c5c2bb0c11 0x218a489c34f069a 0x1892363c8db0d8e))) (q (q (w 0x1bbc33d4a978eb2 0x71c0b1819e9533 0x5e414941c78392 0xdfa17fc2ff1537) (w 0x16644bd4a9d84aa 0x6640cb8904953f 0x13f424286d49543 0x20343e886889547)) (q (w 0x2a9e1a78628954b 0x1c82554ca8b0c11 0x1232555c56f00a6 0xaf44b74aad8146) (w 0x121c3324aaf868e 0x2ac61eb898a890f 0xbfe15d827d05fd 0x12cc559c09d0f5d))))) (q (q (q (q (w 0x123408d80611252 0x185c1138a31147e 0x115c51a4a3f8c36 0x18664888618956b) (w 0xdde30d83770c2d 0x10e42598ab30921 0x24a619989511252 0x25e4559c17d0a19)) (q (w 0x1b245174ab78e7a 0x156429c4ab982fa 0xbe455c4abb89e2 0x2afe15d861b157b) (w 0x2b06008800d006d 0x2282561c1f50a91 0x3841724ac58b1e 0xed61da86d4958f))) (q (q (w 0x2b2611782370385 0x21604280890391 0xea24ecc73113b1 0x166446b4acb849e) (w 0x202c51f88bc959b 0x1b1e36382db11b6 0x198a51fc4f5033d 0x24a41bb466389ea)) (q (w 0x2ae2494c6170c36 0x2b461818acf8576 0x23fc3074ad39096 0x2b5e2c7887e95ab) (w 0x1bc234ac6950149 0x19a43814ad9801e 0x1a6c07447038976 0x1b1e56986c68d37)))) (q (q (q (w 0x34008800f0e01 0x15b43074adb8fde 0x218a56fc30515bb 0x15b40bd46c78d8e) (w 0xd3c1a6890295c3 0x2b960f4854895c7 0x2b9e0f681670389 0x2ba648186b503d9)) (q (w 0x2982575c42d0cf9 0x181446a4a618602 0x193446c858f10f2 0x18a43128347113e) (w 0x298613e8a6095db 0xbe420d89110c39 0x10c414a807d00de 0x44c04e80fd0776))) (q (q (w 0x123425784ab0146 0x1b24518ca310912 0x2ea577c27d05b6 0x12ca578c113013a) (w 0xf7424e4af38272 0x1b1e57686c687bb 0x236a576caf10919 0x12f442582bb15de)) (q (w 0x22f446d86c714a2 0x27ae4f584888d8f 0x1d6c4b8878b1095 0x12aa363cad30d8e) (w 0x115420d4ad395e6 0x2406070890095df 0x18a2579c44f08f9 0x13bc2ff4af5868e)))))))) (q (q (q (q (q (q (q (w 0x2be62a988a295ef 0x1b5257dc1951309 0x2bfe2778afd88fe 0x266a580c56b0789) (w 0x1d343ac4b038606 0x13bc472474d8606 0x2c1e17d8ab8960b 0x2c2643186c711b9)) (q (w 0x2c2e1dd8431079d 0x65c2894b0d8912 0x274c49944fb89f6 0x183a4e9c9850ac2) (w 0xc1618285698ad2 0x71c1278abd0741 0x20e400d8157058e 0x1d0c33c86ab12b6))) (q (q (w 0x163c2ca86090d16 0x206447688810576 0xd3c1a2864f0fba 0x71255ec625069a) (w 0x158c00d8507147e 0x5f455c83011226 0x25e44bf895b05fe 0x1cf43a186790d56)) (q (w 0x163c2ca86090d16 0x22943bc87f90f7a 0xd3c3128abd1516 0x1e2a180c347069a) (w 0xc0451fc75b12e2 0x28fe51f86288603 0x181444043018602 0xbe412783a0957b)))) (q (q (q (w 0x13942318ab90b9a 0x188c1a282bb097a 0x220441c82c702ae 0x2b9c1744b0f943e) (w 0x6c25780e102fa 0x240c46886790d6a 0x9f426384bf0d16 0xaec40c87dd097a)) (q (w 0x189c2c6859705fe 0x2524070cb0f12ca 0x1cec4bf86c512b6 0x23b43c5873d0e86) (w 0x2c1c45242e98c9e 0x28c444d42ff8576 0x2c1e3a4889c95cf 0x227254ec2fb1539))) (q (q (w 0x9f416d84bf15ce 0x1cf44bf8347097a 0x226a573c2bb0c12 0x18243a28673153a) (w 0x9f416d8b071462 0x12fc17f8ae7097a 0xba432a82bb0d92 0x13b2174cb090602)) (q (w 0xb1c1d2895108e2 0xd1443f883702ae 0xaec4b78797102e 0x14c37c42ff91da) (w 0x2b2c0e343018076 0x20e400d8157058e 0x165434586790d56 0xd3c1a688810b1e))))) (q (q (q (q (w 0x25243148625068a 0xaec3a1873b12b6 0x2afc3ee88190f16 0x71e1748b0905fe) (w 0x12fc46789291185 0xbfe3cb881705b6 0x96a33cc4f70da9 0x7160e481c50456)) (q (w 0x189a0e4c2ff11d9 0x2afc07042ff8b1a 0x25fc362895b1292 0x182439e87430e76) (w 0x71c0e48b090576 0x25a454e40e185d2 0x23b4453878b068e 0xba407082bb157e))) (q (q (w 0x23c04984ec81c3 0xa42498782838f 0xb1c1d24025804a 0x5f4042402982ae) (w 0x1e5e2cb86268393 0x2242e64969869a 0x1c443474a318116 0xba455f88b68d1f)) (q (w 0x13c42ff40e181c2 0x213c23f89e30eb6 0x1fac4948a931092 0xb6c423864f0ede) (w 0x263c4f142e984fa 0x18144264a9d9392 0x21441748b08957f 0x2124494884685d3)))) (q (q (q (w 0x1fac42982db097e 0x2c2432782e90ede 0x2ba2174c0e110a6 0xb940bb817f024e) (w 0x25fc36289c305c6 0xbec13e86090e7a 0x25a431389650b1a 0x2a2c1a3896d0c52)) (q (w 0x1eb442882e91086 0x237a070c0e10fd2 0x49e31289e30b1e 0x139a174c17d1435) (w 0x12e4489476f82ae 0x2b440704a1b896e 0x240c3af89689597 0x12e4172867d0d86))) (q (q (w 0x283c18284a1096e 0x130c260830304fa 0x1b0e10f82748943 0xb942b381050e05) (w 0x283c30783050942 0xc0c13e89570d8a 0x1d7e58188508943 0x2144312858f157d)) (q (w 0x20fc3af874b1292 0x29242b088508ebf 0x55c42884e508c6 0xd1c42183031042) (w 0x1d7e3af8623097a 0x213430486051509 0x189c250858f0e7a 0x1db43f4874d0c52)))))) (q (q (q (q (q (w 0x81c0f644a18f5a 0x248c14a420782ca 0x21443af84a08e9b 0x38658480e11596) (w 0x186a250c9270915 0x28c250475f8c96 0x248e13785f28943 0x229c41c86510051)) (q (w 0xd1417c875f1102 0xa615d8ab9068e 0x226c3c188031365 0x3840148b088f07) (w 0x249e23a84ec8053 0x1222507c4c10c49 0x2b440144a498782 0x2ae626089908053))) (q (q (w 0x2afe00780110069 0xfe248bc4f7122d 0x4ac4814ae7807a 0x1a42583c44915d3) (w 0x19f45834691859a 0x95c4838180961f 0x19f434186bd0d4a 0x58c214822b021e)) (q (w 0x183c51885cb041e 0x26344c289d30c1a 0x255c50f89330a0a 0x1d643ae8a2913e6) (w 0x163c27785610eb6 0x274e0188b0e8d4b 0x1a94587c4990c49 0x1be401d4b118b1e)))) (q (q (q (w 0x43c10780530882 0x24cc3078a310b92 0x10a44bc89570e56 0x19d438a89f30042) (w 0x1a94588851108ca 0x11062b084ef0b1e 0x19d627a827f0da9 0x1cca352c31315b9)) (q (w 0x1be6405800f001a 0xf12347c68f0a09 0xda41784add883e 0x2c4e09981589623) (w 0x141c58ac5fb0525 0x2c6651486cb162f 0x279458dc9790e51 0x2796278858d0a0a))) (q (q (w 0xc3415b817d1631 0x8c40b381ea963b 0x2c7e09684e48463 0x1724590c9450c11) (w 0xbcc10c82f69647 0x2c9e10d82f4964b 0xf9a594c47f0bfd 0x10e40304b2b8772)) (q (w 0x2cb630b83270652 0xcd619a833700c1 0x24161ec83db1209 0x2772597c0b70545) (w 0x4cc0ae49dd82fe 0x2cce22b84b29663 0xff259ac5610031 0x183a579c3f915e6))))) (q (q (q (q (w 0x9540e14b378ea2 0x13cc27a865c9673 0x1a8635081809677 0x5f44efc9df0c11) (w 0x2cfe0ab83a8967b 0xa4a5a0c1fd0a91 0x1cca5a1c17f0612 0xd6c1594b4582ae)) (q (w 0x193c30d4b47834e 0x2d2e12082749693 0x12aa5a6c31905e1 0x1b5c18b4b4f89aa) (w 0xec420143178cd2 0xc4e18985688daf 0x2acc2b4c4290c19 0xc341bf4b518ad6))) (q (q (w 0x7f41b582f696a7 0x2d5e224851096ab 0x2a6a5acc1fd05ed 0xc941534a9b8612) (w 0x2d76115837e96b7 0x2d7e0b481630525 0x6725aec23516b9 0x55c1d046a98d52)) (q (w 0x48c3144b61858e 0x117c2a341218242 0x12fc31441238956 0x2d9623785ec96c7) (w 0x189a5b3c24f0be1 0x179c3294b698b32 0x625b5c3a50742 0x13144c84b6d8882)))) (q (q (q (w 0x2dc6261862896df 0x2dce18884b90c21 0x183a5bac4bf13c5 0x2d02187c56d061e) (w 0x9fc14b4b418b6e 0x193c5494b7782ee 0x664564851296f3 0x2df62d1852096f7)) (q (w 0x18aa5bfc6410c2d 0x189a5c0c4c70696 0x9403b8a650cbe 0xa9c160818c8cbf) (w 0x257439b81130566 0xc9401b8035068a 0x150c258495d804a 0x12f413b80f305ea))) (q (q (w 0x24444ae862b16c6 0x1b74192865f0af2 0x9de0128081143a 0x1ccc258c02516f1) (w 0x252413b465f8102 0x1c8c32f87390e76 0xa8c05986fe84ef 0x1814379465f856a)) (q (w 0x1cdc30482770b1e 0x15c400c865f0e46 0x940408911066e 0x9dc301873684ef) (w 0x197e21f8ae884ef 0x8024aec117074d 0x193c3994a65842e 0x192c30b49939326))))))) (q (q (q (q (q (q (w 0x2de608a80fc95d3 0x18925c1c4310831 0x9448d4b85897e 0x244601289109237) (w 0x18248cc0251231 0x944d94061804a 0x254601289509367 0x28f24bbc02512ed)) (q (w 0x945344a3d804a 0x1606012858094d3 0xda01cc0250071 0x9403c4037804a) (w 0xd6012803480f3 0x1f3a03ac02500e9 0x943c947cf804a 0x1de01280768f27))) (q (q (w 0x1f4a495c0251255 0x9454947d3804a 0x24a601289289527 0xdda560c0251581) (w 0x9430c4377804a 0x2afe0128abe8c33 0x2cb219ac0250669 0x3437f4025804a)) (q (w 0x2cb63f3800f0022 0x2722599cb33095d 0x2c525c3c609124a 0x7c2864b898a02) (w 0x19442764b8b8042 0x8bc4814b8d88ee 0x8be31389650242 0x3c00680110e6d)))) (q (q (q (w 0x11dc27147f38fe6 0x244419b861a971f 0x185c1948976866f 0x4145464b918c36) (w 0x129625384a5024a 0x172a242c485090d 0x121e12a8609128a 0x19ea4a2c5010da9)) (q (w 0x18343088567060e 0x1e5e11687968acf 0x2a360fe85bb0a91 0x1825c9c22700c1) (w 0xa845cac3210646 0xa8408d8b92972f 0x7fc2a64b93854a 0x2e6e2a985369733))) (q (q (w 0x24425cec32505e1 0x9c42f743338666 0x2e8615f82a2973f 0x1fec05b82b915b5) (w 0x206c3f3864f01be 0x71c51088170882 0x1cc30482b51016 0x23c046807100de)) (q (w 0x2e8e356819c9443 0x2e041ed834900da 0x26144c581bd0c56 0x205c29684bd0b1e) (w 0x23c041864b09ca 0x248428787a30126 0x18ae39d89490e86 0x194440d8441102d))))) (q (q (q (q (w 0x12a42a347a38c9e 0x189431485890fee 0x204c27284bd09b6 0x241c4e583430aa2) (w 0x154039860b061a 0x24c047806f00ae 0x1cf44ab87fb0c42 0x156144873b1292)) (q (w 0xfec28481770c55 0xf5c50a87ff0782 0x206c32588171316 0x13bc049808d00aa) (w 0x1cf44bc87a30ff6 0x18aa02ac7431242 0xf041fd850902c6 0x262c1eb8a150ffe))) (q (q (w 0x2343258817130a 0x1e8c3fd84ef0126 0x1d0c490873d12f2 0xf9c1de854680af) (w 0x123405b87e68c57 0x18ac1fa88fd07a6 0x23403980590bba 0xff2315c50f0126)) (q (w 0x18ac3fbc3fb1656 0x143c049808d00e6 0x16242cc88130ffe 0x23c27284bd0c4a) (w 0x195402a87ef0126 0x252402b87a30c42 0x288440140558e76 0x149c4db405580aa)))) (q (q (q (w 0xae415d87fb0fd6 0x2dc0558adb019e 0x1f9c3ff80df01ba 0x1cc30482b51006) (w 0x23c046807100de 0x2d443f540578122 0xc541d0870305a2 0x183c306834505f2)) (q (w 0x205c2b086a50c52 0x193c3288adb1036 0x1bc3b180731422 0x244047808300e2) (w 0xa5a041c7e71006 0x782315c5090bf6 0x5f43f58527034a 0xf24040862b02ea))) (q (q (w 0x122405180ab0782 0x24404682b9091a 0x1fec39e897f12f2 0x2044cf87ee8103) (w 0x200c3f387ff0106 0x252439e895712f2 0x127c25e80570e76 0x23c04984e509b6)) (q (w 0x15e310807300de 0x1564058055038d 0x37c06e809b019d 0x6ac16481e48103) (w 0x202c02b81c68107 0x2d8a02ac055101e 0x12ca02bc47f1522 0x1d4c484409181f6)))))) (q (q (q (q (q (w 0xbe414d47638e22 0x1fae2b089b88f47 0x14223f7c5570a0d 0x154c232480f924a) (w 0x26de320861a88cb 0x207a4dcc3251399 0x9541c2405580aa 0x273620b84aa903f)) (q (w 0x28460e3864100a9 0x112e21f844b0b91 0x183a50ac0bd054d 0x167c3134a2185fa) (w 0x2c743a84a918692 0x242456d4b1d920e 0x12e425b867c974b 0x279e4f38802974f))) (q (q (w 0x204a5d4c1090701 0xf0420c876b170e 0x1cc02c83f50efe 0x132c3188a11011a) (w 0x24c40187ff09ca 0x279c3228817011e 0x1660e386490ff6 0x1f9c06c80b71749)) (q (w 0x255c37d849d0182 0xf5c304873d0e76 0x201c4f3847f00b2 0x192426588170ff6) (w 0x1c403780730c8a 0x139425e81c7011a 0x206c04780931006 0x185a02ac0551422)))) (q (q (q (w 0x5b40c840598ae2 0x19ea037c1e703ca 0xaf430440718aca 0xbe40ba82a080e7) (w 0x155c27889cb0a0e 0x15602a880a811b 0x962047c34b0c51 0x8d452640938416)) (q (w 0x141a0e3c59f0c4e 0x12220b1c4f502c6 0x2924282420b8792 0x9623bfc4ef09eb) (w 0x1f9e1c08385045a 0x1fee4bc897f162d 0x1ffe16780b714e1 0x1522401c7111355))) (q (q (w 0x26041fa480783fe 0x204e192861c9017 0x183a40bc16f0319 0xb3c152481b8606) (w 0x2ea4f3c0b71303 0x3c5604a118026 0x260e02a89829583 0x3c00680110e71)) (q (w 0x443794ba580aa 0x2eae02a800f001a 0x113e1fc844f07f9 0x2b72532c16f14c9) (w 0xb145a343b18762 0x2c1e0188b0695bb 0x275a045c08b0cbd 0x117c3e5465f89ee))))) (q (q (q (q (w 0x275e15b8a9a8f97 0x2a9254dc4f11735 0xaec59e4aa58f1a 0x2a860178aa0967b) (w 0x382363c6210d8d 0xc448240e18512 0x2b2e3108aca920b 0x1702014c1bd0051)) (q (w 0x1822dfc5bf00fe 0x27722e0c0550226 0x14cc3d349dd8ab6 0x1b1e14486c68f4f) (w 0x2792070c62101c1 0x6f456549e58aa6 0xa614480289597 0x924560c0551581))) (q (q (w 0x2e6e01e81e4968f 0x1e7a5d6c03d03cd 0xf4a5d7c5510a8e 0xf9c1fc83fb086a) (w 0x4400687349763 0x12aa5d9c055001e 0x10bc23e4bb5867a 0x13bc2824bb7889a)) (q (w 0x1540068abe9773 0x2eee04f80fc957f 0x22925dec5611125 0x5f44204bbf8ac2) (w 0x18a4094849c9783 0x1acc0f54129898e 0x88c17846b38cf6 0x2f1622d89829787)))) (q (q (q (w 0x26fa5e3c3ff125d 0x6940f14a099412 0x55453485f29793 0x9ca5e5c05509be) (w 0x11044344bcd842a 0x2f460a784e6979f 0x187a5e9c0c300e9 0x1542f6847512a2)) (q (w 0x2f5e01e83f497ab 0x13aa2fbc5290bed 0x255c4ce4bd982ae 0x2f6e5018a20933b) (w 0x2025cfc651173d 0x14a45cd4bdd807a 0x2f7e2cc88669737 0x12ba5f0c0f305e9))) (q (q (w 0x2f9609f8be3826e 0x2eea5f3c1750451 0x3b42574bbb826a 0x2fa602a840f00c2) (w 0x104e00b84130405 0x2fae22a83bd0831 0xcde02a83370c2d 0x151a5f6c2430401)) (q (w 0x4436e4bef8c6e 0x2fc602a800f001a 0x15342a382450401 0x29ae09f8a6a97e7) (w 0x2b6602a801115b1 0x2fd602a89110a91 0xaa2349c6930d3d 0x2e525fbc227044a))))))))) (q (q (q (q (q (q (q (q (w 0x88c0c84b9580aa 0x1fbe27887ee97f3 0x244248dc0551235 0x15448c491180aa) (w 0x18602a80609233 0xfa015c0550055 0x1544d9403f80aa 0x254602a89509367)) (q (w 0x28ca4bbc05512ed 0x1545344a3380aa 0x160602a858094d3 0x32008c0550021) (w 0x154007400d80aa 0x1f3e02a87ce801f 0x1f4a495c0551255 0x15454947d380aa))) (q (q (w 0x24a602a89289527 0x18621bbc05506ed 0x15419a461980aa 0x9602a8024866b) (w 0x2e42258c0550961 0x1545cb4b9180aa 0x2e4e02a8b92972f 0x123202ac0550665)) (q (w 0x169c56c43338156 0x2fee2a3854d048a 0x2ff62d385a90019 0x2ffe15a82a51509) (w 0xa9a600c64b1721 0x182601c2a113f6 0x301e1948c05864e 0x302618e831b00c1)))) (q (q (q (w 0x302e17a813701fd 0x183a606c1fb001d 0x2e9c2b34c0f9406 0x259426186871206) (w 0x1cf44ab83050c52 0x2e9e39d894912d2 0xc1450d86870acd 0x16545074305869e)) (q (w 0x25244b48ba7060a 0xc1639e873b12ae 0xcd22b3c46f14f9 0x19bc3df4a0f8af6) (w 0x31c0a0466f8b32 0x138a1b8c14d06e2 0x299a50dc4ed1626 0x4245754b13864e))) (q (q (w 0x241c4dd820d045e 0x1d443ad8b530702 0x182106c30d0dbe 0x12bc25580f3081e) (w 0x2d4e21c806095d7 0xcae196832b00c1 0x2e9e2f385dd0451 0x9e4608c57f0451)) (q (w 0x18407f8415174e 0xbc2609c07f00fa 0x99c2f84c158436 0x13345f44c178b52) (w 0x306602080dc97d3 0x22ca60dc21d04e9 0x18f260ec8b71396 0x19fa60fc5ab0c8e))))) (q (q (q (q (w 0x4439146a38d46 0x283c3af4c21801a 0x8fc2f9475f8c2e 0x11ee23d84ec941f) (w 0xe02611c35305e5 0x31c1594c25861a 0x30a60d382b2984f 0x1f7a615c6bf0fcd)) (q (w 0x392616c5510a92 0x62415440e381c6 0xae4501890881cb 0x2f260c28bc89407) (w 0x30be2d385a9157d 0x30c65998a350965 0x994619c35b0751 0x30de21a84ec986b))) (q (q (w 0x3082493c651124d 0x251c3044c21801e 0x19445ec4947949a 0x17402f83409873) (w 0x4d404f80ce9877 0x2f865ca8be0987b 0x30fe030840f0f9d 0x1724620c4270e05)) (q (w 0xca40304c438c1a 0xbac30e8654988b 0x7440b94c47895e 0x1840e8c1830452) (w 0x2ccc1e682ef01e6 0x1804296852b176a 0xbac5994c4989a6 0x301c30e4c499892)))) (q (q (q (w 0x31365c388d69897 0x231c4608a9d1185 0x23c454e88e8989f 0x132445e4c5191da) (w 0x196262ac4ab18a7 0x315e30e8617063e 0x141262cc33d18a9 0x5ca4c7c629131e)) (q (w 0x37262dc1870a36 0x9e41c683930ef6 0x4c0b982290362 0x1d6c514850c8363) (w 0x5d446e862904f3 0xd1429388310362 0x14b20d8c79f097a 0x22bc0d881d183a2))) (q (q (w 0xfc41e6806118a2 0x12ac25e84c9115e 0x312403f83c11732 0xbac30e80f305de) (w 0x2cf20d8cc591666 0x2144434877b89e2 0x2a146264c5d91ce 0x31363cf8c5d0c0a)) (q (w 0x21ac42985530ef5 0x316c62688ed11d2 0x18741e081d10a4e 0xf3c0798061082a) (w 0xbac0d88017080e 0x311a0e8cb3305de 0x74427184e5072e 0x2ccc0d884a9089a)))))) (q (q (q (q (q (w 0x19bc47141b19892 0x21b20e8c8f111d2 0x1dee42a87b7167a 0x9ce13986570be5) (w 0x2e5a3bdc77b11e1 0x27ec0408af1030e 0x1841ac815d091a 0x1914271415d86d2)) (q (w 0xfc4294815d172f 0x2434203844d079e 0x3cc03e801709a6 0x203c304415d9666) (w 0x311e49287aa901f 0x214a624c0b71061 0x1eb43f48843041a 0x25e4284801f02fa))) (q (q (w 0x218c304873d12e2 0x237451b8c491516 0x18741a2848d14fe 0x2cf2624c3c114ff) (w 0x28dc4074c4d8aae 0x5d40c38c5d9516 0x312427186511826 0xf3c03085230a52)) (q (w 0x12ac2038415089a 0xbbc00b80130782 0xbac30e815d01e6 0x304e0d88c591666) (w 0x29fa624c2cd165d 0x9cc02f83cf0a46 0x187403f80170782 0xe441c685f294ff)))) (q (q (q (w 0x20c45978a86871b 0xe34314875b12e2 0x12f41a28a7f06a6 0x132446e845108be) (w 0x115c5cc81b102ba 0x316459982eb1826 0x29fe29488ae82bb 0x6c460984c902ba)) (q (w 0x219c0be884e82bb 0x28dc0d8c5090f4e 0x316607e84b29827 0x4c1e9833d00ba) (w 0x317e0ae807d002e 0xcac630c2bf0541 0x31964a8861c98c7 0x6e2633c4f70a25))) (q (q (w 0x23a20dcc1730c06 0x9f44cb49c99392 0x31a64bc8c12932f 0x23b2635c79f0a09) (w 0x12324e4cc6b1392 0x2ccc635c0fd0226 0x317c0ae807d0026 0x317e08980fc82bb)) (q (w 0x318c05c818700c1 0x31be3288b8e98db 0x2242638c4411125 0x1b1c44a8841189a) (w 0x31660098c588d8f 0x31ce09f81370959 0x1cc4544c5998b2 0x1d0c3148c7590aa))))) (q (q (q (q (w 0x142438587111292 0x231a63bca37097a 0x142438589490c52 0x19442f94c79897a) (w 0x31f651b8c7898f7 0x31623aac7550c51 0x5c1e9833d00ba 0x92c121854898b3)) (q (w 0x12f42918c4e98ff 0x23c46238c749903 0x31dc0ba8172988f 0x31e2641c3451732) (w 0xad40ee8c7982ea 0x18a43ad89710c12 0x12f41a28c831106 0x7e44c18b99146e))) (q (q (w 0xd9411f836b06aa 0x23b2641c13f001e 0x32163cf88e90aa6 0x18a43ad8a291391) (w 0x320a4e4ca371106 0x4fc007836b1902 0xf445cc83f10956 0x57400b83c1067a)) (q (w 0xdb40074c5998b2 0x7e40b94c8186d6 0x30c2643c2471907 0x1ec62c801318d6) (w 0x2a744764c6b98fe 0x1d5445c4c8991d2 0x15545254755946e 0x2f94635800e9497)))) (q (q (q (w 0x2dc4124c6b82ba 0x14940c98c8b891a 0x18a45d78278991b 0x32340ba88831912) (w 0xd141e083cf00be 0x12f41b2824b002e 0xbac30e8a350956 0x3c643836b1862)) (q (w 0x31ac0ae8c5917ca 0x2a26544862884f3 0x149c030888318b6 0x90c1a28279079a) (w 0x12ac25e80f306ca 0x3c1b58c31146a 0x31ac0ae8c5917ca 0x1845f38c5c84f3))) (q (q (w 0x21cc1e083cd0a52 0x9e4412899f1392 0x8fc12183450782 0x3c1b2836b06aa) (w 0x12ac25e80f317ca 0xbac30e815d146a 0x9e66358c591862 0x1eaa4e4c1870451)) (q (w 0x21b447788a90ec6 0x3c63f82788ec7 0xf420aec15d17ca 0xcfa13cc3e90772) (w 0x17ca19fc05d00be 0x31e41504baf886a 0xf0429783ed071a 0xf521c6ca37068a))))))) (q (q (q (q (q (q (w 0x1dca5f3c3ed086a 0x31661e883d5002a 0x21ac453874910a5 0x25e44bf8c13112a) (w 0x1d2654586090e7a 0x183a609c7ab11e1 0x271c4764c5b8f3e 0xe3c27649c791d2)) (q (w 0x32462f80de871f 0x27451e4c5d813e 0xad462e80dd0e9e 0x5d43ad89710c12) (w 0x195c63b862909c2 0x18cc25e8749188e 0x1b1c42c4749868a 0xe3451ec77b1612))) (q (q (w 0x28dc3a48c7b0716 0x17cc31985230a52 0x8fc1258be70782 0xe2e03d8c5907e2) (w 0x2eec04e82ab01b5 0x13b4088815901fa 0x12ac5f3865509b2 0xcf42598c5907e2)) (q (w 0x18e403d807f06ea 0x317a1c6c33d0956 0xe441c74749813a 0x1d3c5448882871f) (w 0x149c1ad8749068a 0x772544c07b18b2 0x2a242968c7d02ea 0xd141e084d9071e)))) (q (q (q (w 0x8fc123807f17ce 0x1ec62c83f1097a 0x12ac1c58639071a 0x91e19e815d0966) (w 0x13621c5c6330c2d 0xf0462785f30c96 0x8fc125807f17ce 0x91c255838b097a)) (q (w 0x13b2123c07b067a 0x1dcc1e9438b8712 0x12cc1c6c011001a 0x1dce19e84b28c67) (w 0x31cc3b98c550719 0x304a123c247067a 0x313a3b9c80312de 0xd9443a496f897a))) (q (q (w 0x24343f94a89848e 0x315619e8c7306d2 0x14a43b982bd15b1 0x440068ba507a2) (w 0xf045da84bd18a6 0x1c2454e801898b3 0x314c6108011001a 0xd4c62c84ab097a)) (q (w 0xcf463983450782 0x314c3f94c5598aa 0xcf46398c55176a 0x2a26544824702ba) (w 0x2a2430e82eb0965 0x1232123c33d048e 0x30c409b8a898e92 0x10d423c4c55848e))))) (q (q (q (q (w 0xb3c151447987da 0x31762cc88e298b3 0x2a246184c5f91d2 0x31de58584aa98d7) (w 0x1c242788557131d 0x2f7c432498f9766 0x2f065e0885897bf 0x31e651a83bb00f1)) (q (w 0x1e4c63ec3c9115d 0x3084008898e990f 0xda44c7cc870992 0x12f41a283c106ca) (w 0x322631c84aa990f 0x32362928c8b031d 0x62442b88f70ee5 0x12f43aa8c8d0a62))) (q (q (w 0xf2c030822902ea 0xdec11f80770792 0xd141e08c871912 0x187407982ef17ca) (w 0x3ec63c84ab05d6 0x91c62a815d1862 0x12f41e0898e8eab 0x12ac3aa835506b2)) (q (w 0x3ec175861d18f2 0x91c5f28c551862 0x2282123c15d068a 0x27c23aac8a316d2) (w 0x27d432f498f84fa 0x214c565886a93e3 0x224a62ac89511e2 0x1d02643c88f0b1e)))) (q (q (q (w 0x22f42648011001a 0x3422b80909913 0x247c63c84aa991b 0x323e4fa8b6898f3) (w 0x18ca648c24b0a8d 0x1f2c2554633867a 0xcf46398c910c66 0x182413e874c8f97)) (q (w 0x91a648c89710da 0x2a242574c9398fe 0x1f2c5f28639192b 0x2fca64bc15d048e) (w 0x2c2c25980fd00b6 0xe3c4d686fe9933 0xfb41e480350f26 0x325c1bc8c9907e2))) (q (q (w 0x57412387cb17ca 0x2a2459943799926 0x2f9464a8379001a 0x324c0ae82470f96) (w 0x92c47e807686f3 0x117c0088740871f 0x244255838f0a8e 0x91c0ae833d18e6)) (q (w 0x18dc2a4438f86f2 0x91c1bc8aeb03ee 0xe5c2ea86548c6f 0x152439984e509c6) (w 0x2c2c30e83ed0c6e 0x12bc25581f705d6 0x5744e6891f15d6 0x1fca175c379048e)))))) (q (q (q (q (q (w 0xbac649836909a6 0x15321b4cbe506f2 0x18de58584b305de 0x2b6c0ab82b91749) (w 0xad437f899f01ba 0x18a43ad89710c12 0x1c8c01a8079097a 0xfc41e4807909b2)) (q (w 0x91c0ae83450c6e 0xde41758c93191a 0x5761b4838f17ca 0x28da123c5571181) (w 0x4437c42eb8c02 0xde619582a286d3 0x216a1c7c24b141d 0xa9231bc30305fa))) (q (q (w 0x19245ec47cb8586 0x26b616182a091fb 0xa92507c17300ed 0x2da445f4b338582) (w 0xa8416180bc97b3 0x2f6446340bd854e 0x38442f4bd99182 0x1cf25f2c889118e)) (q (w 0x24743044c6998d2 0x16e45394c73990a 0x18142964a7389a6 0x325e29483ce9927) (w 0x284e4778a1311e1 0x3266121823f0451 0x239a230c4c908c1 0x237a64dc8e10b32)))) (q (q (q (w 0x326e64d858f0b1a 0x2c2c25584cb115d 0x327e26588bc993b 0x28d2650c33d0956) (w 0x328e2558c9500fa 0x31ac45e4ca5976a 0x2e5a653cca509aa 0x3407e4b978996)) (q (w 0x134c26a83689953 0x32b613485f29957 0x32741f68b97194d 0x32be0be886a994f) (w 0x32c644883471145 0x229a659c99f1061 0x218a65ac895068e 0x1f7c3d24cb78d8e))) (q (q (w 0xfb42714cb990fa 0x32f658488869977 0x1cf44bc8cb91101 0x16643d388e2997f) (w 0x267c4634cc19962 0xacc15f8a3c9987 0x1fc22f81b504e6 0x2eec09c801309b2)) (q (w 0x12cc02e805f0f5e 0x28f651b83d3067a 0x18945ef82bf1981 0x1cf439d89791292) (w 0x330615a87730c12 0xa9405c87af1861 0x1e4c3c782b302da 0x1d9646e8cb70eca))))) (q (q (q (q (w 0x1b1e51b86c71981 0x1b1c3b2899f196d 0x12f41e08a3d11ba 0xad406d46c7946e) (w 0x1ebc5dd8609013a 0xcf402e84b3197e 0x1d961e0882507a6 0x1d9465f899f150d)) (q (w 0x148c29486c7104a 0xf0445783f107da 0x1b1e6528ca702ba 0x28d42668a890965) (w 0x32fc30447658992 0x1b1c3b283d08f1f 0x9a43874765994a 0x311c4e582bf0ca2))) (q (q (w 0x1d4c47888eb0ef6 0x28dc6108c130e22 0x1e9c62e86248e1f 0x1cf439d89791292) (w 0x1dce3b986091962 0x1dee3ad82b512cd 0x1dcc15a82a91515 0xaca19fc33f0ee7)) (q (w 0x16245a386250ef6 0xcfc32882690be6 0x1d246548013031a 0x17425e87af1776) (w 0x55c5c6433f80be 0xf4c19f84b28ef7 0x1334264870f146a 0xcfe2668c6b0782)))) (q (q (q (w 0x22043ad8a291971 0xad404081570f76 0xcfc441878f104a 0xfc41f685230a52) (w 0x12f436384cd0eca 0x329c0ae83c1194a 0x1b1e04e848c867f 0x1234387c1390e91)) (q (w 0x329445e87659862 0xcfe19f8ae9147b 0xa9a51cca3910ad 0x2b0c03a4c138e92) (w 0x32542e0809d18d7 0x8ec5e64ca7895e 0x1234653862f0be6 0x151c2a4840f067a))) (q (q (w 0x14a41f6833f0b4a 0x3c1004bcd993a 0x17cc26a82690a92 0x2f34323863d1246) (w 0x5744878c9d07da 0x2b3a5e6c33f0b4a 0x2b645f88adb0c6e 0x4c5f94c9d801a)) (q (w 0x32e625987af196f 0xcf402e805f0956 0x168c2a34cbf87a6 0x12ca660cb0b0a5e) (w 0x1b72662c4ab0e1e 0x1c8c39c86f1155e 0x2e405880611586 0x80405780768dbb)))))))) (q (q (q (q (q (q (q (w 0x32745d9420180c2 0x1b74606820103e2 0x2abc5d24cc78a92 0x2ff46108ad917e2) (w 0x325425e8cc70b52 0x12346628415079a 0xcfc6608bcd197e 0x331e4a1860897fb)) (q (w 0x2c245e0888f1516 0x329c25e84cd0dba 0x2c2444646dd8782 0x25ea664ccbb1966) (w 0x2c2444b8ccb9516 0x332425e84cd1966 0x2ff436e85890baa 0x148c65f83cd091a))) (q (q (w 0x1b765e6833f1982 0x1825fec33d0a8d 0x3b407b8cc998d6 0x2846358272999b) (w 0x3334257813d099a 0x9ce569840f00f6 0x17c2188cb918ed 0x1b7464b852900ba)) (q (w 0x1dd42f946dd867e 0x31ae0fa854c8eeb 0x1522667c13d0141 0x318c39b4cd1981a) (w 0x345f88c7b1612 0x8040f88215042e 0x1234662841519a2 0x2f345fe83cd0a92)))) (q (q (q (w 0xcfc66083ed0dba 0xad415987f299a7 0x18cc64a84bd12f6 0x169c5a38c2f1842) (w 0x57466985890b52 0xb9a319cbcd067e 0x33142464c2f8606 0x14a421883d119a7)) (q (w 0x18ce3198cd5992e 0x216444782bb198d 0x335e58488411782 0x335c05c80b11991) (w 0x3334257848d099a 0x325c19e8bcd0782 0x2b4c5858523081e 0x1d2664c33f0c66))) (q (q (w 0x2c419580611392 0x53c5c649c98172 0x335c4e4848c99b3 0x33242ec854519b2) (w 0xcf45858c970a46 0xf043198ad3081e 0x176636e8bcd067e 0x2fd2319c0ab1061)) (q (w 0xcd408d83390432 0x17545fe83cd091a 0x176402c89b30c3a 0xcfe66a833f1982) (w 0x30c424684d50e91 0x2ffc3c745d99946 0x1ebc0098605031a 0x17c25584b3198a))))) (q (q (q (q (w 0xf041e9833d00ba 0x116451a46dd8a5a 0x2f363b28ca29393 0x328236ec33f0dba) (w 0xb2415945d98bb2 0x2b740d386551436 0x22f42648ca90c0e 0x12ac2598ad31776)) (q (w 0x2f9c19e805d0a4e 0x17662ec83d307a2 0x21fa56ec4411149 0x6241504bfd8882) (w 0x1b745e685d897ff 0x2fca2ecc33f02ba 0x17c2a68ad3181a 0x1b7653b83d3067a))) (q (q (w 0xf342468519194d 0xcfc298852d0dba 0xaec4014bf38bb2 0x2f0442c8bbd0a1a) (w 0x315662a8b091082 0x14643c98ac300c1 0x315424680b10172 0xf341e08bf30c02)) (q (w 0xcfc298852d0dba 0x4e46544bf38bb2 0x151c259805d0b6e 0x29dc58583cf18ee) (w 0x37441841398a4e 0x1d40c1817303a6 0x27409681350a8a 0x123464a8ca70b82)))) (q (q (q (w 0x14ac5da83cd07e2 0x12ac5f98139067e 0x21925dac5d9095e 0x315644788e11606) (w 0x1522651c0f700e9 0x1712654c5bb03e2 0x60c0b94cc980f6 0x3c515801899ab)) (q (w 0x1da515cbb31756 0x2d44184cdb99a2 0x28ae0068a2a99bb 0x60c00781a102e5) (w 0x20c41998733181a 0xf342468cdd00c2 0x29cc5da84d5117a 0x4e429583e907da))) (q (q (w 0xfa619f85d917e6 0x32e2539c00f0e65 0xf4c19e805d00be 0x3c5b68c209973) (w 0x284a5b6cbb31756 0x345b64a13960a 0x2db60c181dc960b 0x25e44a486251425)) (q (w 0x21ea66fc73d0e76 0x29ec26c4ad795ae 0x4e45da83e90f36 0x1e6e19f85d917e6) (w 0x2b0c0308cdd0919 0x18cc2464cdd879a 0x1ec2e28cdd0f26 0xfa465c879b00fa)))))) (q (q (q (q (q (w 0x2fcc09c852b176a 0x32521f4c5d9067e 0xfb419e84e5025a 0x132c63b84ab095e) (w 0x12ac64a833c8c67 0x7c4100848c8f27 0x1e6e2db8cd10a92 0x3400786050e6d)) (q (w 0x4e429883cd0f36 0x1e4c264833f0dba 0x15325dac5d907d2 0x8025f9c547048a) (w 0x103c668854903e2 0xe8432a420197e6 0x32e608b811b09da 0x1dc04d82b30c0d))) (q (q (w 0x77465c80610306 0x90466f8609056a 0x123410085890492 0xcf45828bf3081e) (w 0xfb458283c117e6 0x2ed4295852d07e2 0x5743c984bd0992 0xcfc2ec83e90c66)) (q (w 0x12bc1f68b1e8403 0xfa410084cd18ee 0x36416c874e8403 0x181432784e10672) (w 0x2eec00986170c3a 0x17c1f8852701fa 0xfa61e983d100ba 0x181c19c82c11851)))) (q (q (q (w 0x2eec30b861d0c9e 0xfa402e805f0a5a 0x33143b283d3071a 0x132c2648a350966) (w 0xcfc0ae8ca5147a 0x180426c438d8402 0xe3453b86dd192a 0x26e04d803487d3)) (q (w 0x3254632862f0cb1 0x14ac65f83cd0c2e 0xe34100833f07d2 0x12cc65b80fc87d3) (w 0xf4c19e805d00be 0x2b3c56c45d9871a 0x1e6c0068bf115b6 0xcd426482f90272))) (q (q (w 0x32542468cc5081e 0x176430e838d07d2 0x25ec64841398402 0x16245a381dd056a) (w 0x86409c852d17ea 0xcd41f8821f0446 0x46c2078b0b00c2 0x132424680a3198a)) (q (w 0x187464a82f9097a 0xe341f486330bb2 0x182209cc201067e 0x18b4653438d8e9a) (w 0x1f451a840f09aa 0x2b4c19e848d0c2e 0x12ba1f4c2010272 0xfa432c84cd163e))))) (q (q (q (q (w 0x18744a883ed0c2e 0x2b4c51a840f1616 0x80419f813900fa 0x60635181808273) (w 0x2572100ca0d0955 0x245c46a433f8236 0x45453643e991ae 0x18ce2d2863c8bb3)) (q (w 0x182351c30d1109 0x1b7600680f11952 0x10c451a85a51999 0x135403e8b4f095e) (w 0x1e4e07680608e9b 0xb9c172823303d9 0x228440f884c83db 0x12cc2698a348f37))) (q (q (w 0x283c2e2481f895e 0x12aa48bc549168e 0xd024aec4150992 0xb041504a0d843e) (w 0x28f656288a4941f 0x29b643682b91151 0x1232091c4150245 0x7641d34ac5816a)) (q (w 0x2b5c31241d996d6 0x4f409a84ac959f 0x223c1a388a095af 0x27e04f8034963f) (w 0x2ed644980e110d1 0x2fc64bd82b91135 0x329e19582cb0541 0xe1265bc5550b95)))) (q (q (q (w 0xd1c44c4cb98212 0x28f43124cbf910e 0x1a8c42c4cdd95ea 0x26ec44246a38c6e) (w 0x337e308863710b2 0x1824670c2bd108d 0x339603e874899c7 0x339e6628c31146a)) (q (w 0x1dc03c80751609 0x32656b80c899d3 0x2b5e2a38bf30b89 0x2852675c5a5187d) (w 0x25ea348c3190d22 0x320c0074a15857a 0x33b626584aa9907 0x2c1664181a11609))) (q (q (w 0x12b607c84cd0959 0x6142df84611609 0x14b46768ce91732 0x204c13c8be70122) (w 0x9e609c833d095a 0x1a22230cb990e81 0x6b443a4b05838e 0x13243a0800f1906)) (q (w 0xcf425680910956 0x1cc4274ced8272 0x272c4714cef9146 0x12f43128cef0b32) (w 0x25243a187530956 0x311c284870b0e22 0x5bc17882f90632 0x33b451b8175031a))))))) (q (q (q (q (q (q (w 0x9e42948b9708c2 0x57419e80910782 0x4e44098be707a2 0x9e645e83d300be) (w 0x2f9e00781ad1905 0x320c3eb823d0be5 0x166450a4ced801e 0x285642988e3114e)) (q (w 0x11824eac9d50f4d 0x118609c833d0122 0x7e4678c5190499 0x1ce2679c00f035e) (w 0x1bc4384801913ca 0x311c65d84c919e6 0x148c1e0827b0caa 0x5bc348427b8a4e))) (q (q (w 0x1a4618c82f10122 0xbc434880770405 0x1184650827b0632 0x57419e8091095a) (w 0x17c02e81391026 0x9e61e8827907a6 0x22f213dc1750a19 0x132c63c427984f2)) (q (w 0xbc40fb81f319d2 0x14ac1e68b9500c2 0x1bfa230c0b10172 0x2e5403082f103e6) (w 0x2c405c899f079a 0xa740ee44ad891a 0x7e40d0826705e2 0x13243838185001e)))) (q (q (q (w 0x14bc0158c7715a6 0x267c23084ad1616 0x320a14ec48d0162 0x13243838185034a) (w 0x2c2c2988c7715a6 0xa7424680b1095a 0x57409c82791026 0x1184291882a88c3)) (q (w 0x4e4409815d053a 0x1cca14ec279133e 0x2e5403082f103e6 0x11841e688ae88c3) (w 0x123405c80b1053a 0x9e609c827902ba 0x1c8a14ec5571145 0xc64624446192f6))) (q (q (w 0x1a460ff82f6895b 0x93237fc561156d 0x32bc429473983ae 0x7360e6824c93cb) (w 0x1c8a55bc1f302e5 0x311e00c8709153a 0x32be64181af001d 0x12f43008c4718a6)) (q (w 0x24456984ab0326 0xf4419e805f0a4e 0x4e413c83c107a6 0x132c03b8caa87a3) (w 0x31e425e8c4687a7 0x146c55b4c478782 0x1840f982f10446 0x30c40798531079a))))) (q (q (q (q (w 0x7e40eb8cf0956f 0x694264800f195e 0x2adc2938c77115e 0x3e407d8601188e) (w 0x4e40ae83d11862 0x5f415d880e87a3 0x1c0438486f109e2 0x155c4f2480f8782)) (q (w 0x33a626488ae956f 0xf3c02f8193195e 0x9e42928091101e 0x148c63b8b0b15a6) (w 0x25ea1e8c13907a2 0x151c3918589150a 0x1bfc304480f8122 0x6437887350576))) (q (q (w 0x25ea37fc91f0e02 0x46c1794cf18576 0x12a40fb8061091a 0x203c2a48431067a) (w 0x1bfc25e86050a32 0x4e413c815d0782 0x151a19ec3d10c02 0xcf42938b0b0a32)) (q (w 0xc9c30e433d87a2 0x203e09c8aeb0dff 0x151c194843100c1 0xcf428c861d1626) (w 0xcf61e8813902ba 0x146629185251981 0x7fc00780f905ed 0x29dc5a08519067a)))) (q (q (q (w 0xcf609c815d07a2 0xdc15a82b30e6d 0x3cc0304037806a 0xf4625584af0862) (w 0x28d40f9807f0371 0x33b228cc4ab07a2 0x134c265862f08f2 0x11e609c874d0a32)) (q (w 0x31e455a809107a5 0x2a7c39145198272 0x1bcc38480370a32 0x31e425e8ab50122) (w 0x146619e813902ba 0xc6c384c8f318e5 0x180c0f982f1064e 0x1cde51b83c107a2))) (q (q (w 0x97c0ee82b518e5 0x32841e680610306 0x6840798a370782 0x3e439b84d3001e) (w 0xf3445e425f903e 0xbc412f832700c2 0x134c265800f03f2 0x14b429583f10e6e)) (q (w 0x146419e827902ba 0x4e440f80f301f2 0x7cc5e1847884bf 0x11e609c815d07a2) (w 0x1cde2d986471959 0x6b444089d510f9 0x1cdc1a18263049a 0x16cc0fc82f105f2)))))) (q (q (q (q (q (w 0x207c07983c11956 0xfb423c86e1172e 0xcf413c815d0a5e 0x11e612f81390a32) (w 0x7e40d082670499 0x2c2c486800f0b66 0x3e412f84790a52 0x146409c815d103e)) (q (w 0x33540d1870884bf 0x7cc17883270636 0x14b451b83c107a2 0x1c2664d862488f3) (w 0x1d2c51489490f56 0xf34629474d8ea2 0x7e4030800f0f57 0x316c17c82f103e6))) (q (q (w 0x12f41e08c510e9a 0x68439c8be68e9b 0x315c264800f0c0e 0x1d342df852d05da) (w 0x2ad456984b301e6 0x146412f852b08f2 0x57409c8279067a 0x2b4c079874d0c3a)) (q (w 0x57423c8ab50966 0x97c09c851904f2 0x142223cc33d0a56 0x25e451b81b113ca) (w 0xc6c39ccaa90e7a 0x14a40f982f1064e 0x5741e08c7707a2 0xcf409c851904f2)))) (q (q (q (w 0x13245f3474d88f2 0x1841e68607117a 0x3cc569831b0326 0xf0439c8ab50966) (w 0x320c3d58060903f 0xbc40b8818b03e6 0x14640ae852f103e 0x12cc0798ad3067a)) (q (w 0x9e409c874d156a 0x2754478417184be 0x55c415418b91d6 0x16244bd82b50752) (w 0x22bc3d5c65118f6 0xbe41a182710316 0x12f419e815d0782 0x1d3455a84b301e6))) (q (q (w 0x14a412f82790272 0x5c464b843500be 0x33a4007481f88f2 0x14a440f82f103f2) (w 0x11e428c815d02e2 0x4e43a68ab515a6 0x21342cc884e82e3 0x332c5ef850902fa)) (q (w 0x2aa439e8979146e 0xc7c03083cd118e 0x187425e83c1064e 0xcf412f82790a5e) (w 0x1d3455a84b301e6 0x22ba12fc1710272 0x5c412f85291802 0x250a0b8c4790272))))) (q (q (q (q (w 0x1bcc3788aa902fa 0x1f5c007425f8e02 0xc6c111825f1256 0x5741e082f1123e) (w 0x3e42558415067a 0x4e457581f7095e 0x28aa23cc27902e2 0x2b6c30188f71006)) (q (w 0x88c48b80f9151a 0x7dc07c891f0636 0x7dc23c8c9705e2 0x2bac4078431082a) (w 0x5741e084ab095e 0x5c419e813904f2 0x3ec5aa8c8c88f3 0xbb42a6451989aa))) (q (q (w 0x1624678474d8966 0x151c5fd87010e46 0x25ea380c09115a6 0x6439180370b1e) (w 0x333c64646f38de6 0x7f4030811b0de6 0x1a4425e82f703ee 0xbca379c74d0952)) (q (w 0x12f438087238952 0x169439185468e03 0x4e413c815d0e02 0x3082380c47902e2) (w 0x25246758c3f1352 0x1e401b86090e76 0x10c40488ad300ee 0x1c0464b805d00be)))) (q (q (q (w 0x5c409c815d0e4e 0x3232380c479097a 0xc7408d825f04e6 0x7dc0fe854500c2) (w 0x9ce3a684a905ee 0x97c0fb831d00c1 0x9cc2d285190a92 0xf043a68431180e)) (q (w 0x2e64254869084bf 0x14bc1f6825e84e7 0x11e4139833d04f2 0x1c040ae813902e2) (w 0x16242d2846084bf 0x12cc17680370a96 0x97c64b84310122 0x11e413984bd0e02))) (q (q (w 0xde0ae813902e2 0x57409c872308f1 0x2441e98ad684bf 0x11e4139812304be) (w 0xdc0ae813902e2 0x1464399425f867a 0x10c413986f30996 0x11e401b825f0e9a)) (q (w 0x5c419e813902ba 0x4e62cc887c806f 0x28a44ab8c5b138d 0x326c312875b0eb2) (w 0x420b8ca370316 0x48e569812317e6 0x7bc1228baf00c1 0x25ec09c887a84bf)))))))))) (q (q (w 0x13b209cc18b11e6 0xacc0ee80c901a6 0x16242eb897b056a 0x32613381a7049a) (w 0x4e43d584351811 0xbe45fc818b0192 0x14bc133825f05e2 0x5c00a815d0782)) (w 0xeec09184b301e6 0xc9806e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,15089733908562725355524),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,2162697),(17,106663500726409),(18,1153060606049755323),(19,12080996517),(20,9371517981235704406057),(21,13423018121),(25,106663500726289),(26,106663500767378),(27,1062977619862528194),(28,109414427410578),(29,184723389923404),(31,11275534473),(32,13423149193),(33,131954281685163),(41,15089778950057228369924),(42,1139541013624791229),(43,572011034853228594),(44,140754468872427),(48,13691617436),(54,14942214005766452543494),(55,70124486750212318741995656),(56,117269973957713831009583108),(57,25233465385),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,6789221562228831101064),(65,70126220757666046120501384),(66,1333096278779002897),(69,14462675240287337824262),(70,14021128878653820608619),(71,1720444882952658975),(72,120410080764051),(73,11216124833512066236456),(77,106663500767381),(79,106663500800151),(82,151734483853330),(93,810733705035423890),(94,64080005239605309669081234),(95,116561186087081),(100,1569465522232940149245070614658126098387821033140170121310),(101,100065759912082),(102,100066162573463),(103,100066162565266),(112,1080956278068961333),(113,15121510078609214046209153087049875460),(114,6936804533563641110676),(144,210015244001311),(145,1062978719374196931),(147,14094366441079263076446),(148,14094852773211150008351),(156,42208100612816657890197997100565299260),(162,158331889238044),(172,864779649745649816),(173,1008894837821505688),(174,1062977619862528191),(175,1008911880453079192),(177,195720317820963),(184,628949711139100025430297051196),(189,1603340847884378153),(192,1541591888941272553707278082113540),(197,76776087758510867306020924),(198,94569275629730),(199,98967322140834),(200,98967590576290),(201,98967590600869),(206,1324083581899038754),(207,1324114368627269666),(216,881484038617951225741583335492),(218,1035923583082487970),(219,1035927981128999074),(220,77077507286426321207722147),(221,1035927981531652258),(226,6166585413865649138679527527186440),(227,1720571878760570927),(228,1333096279584350225),(230,589329885639389040764133908645),(232,76776087758510867172016166),(236,42540448221148843451044363445567037600),(246,6369414459848786694579663816376346),(256,1148547663123931338),(259,1342130966160039973),(261,14295834819),(262,69787045954232404243156014271750520836),(279,970660447901263577446470516742),(280,1342104577746755623),(291,128657088553069),(299,11215908654132681343016),(300,11216124826914795126824),(301,11216124835161333678124),(302,11216124835161333661736),(303,5192893616967655398521059665076380),(314,1080961229026328744),(315,76473302905768810835624082),(317,195724143591492),(323,14499402079304820211730),(334,1053947874310463552),(372,1603343596931948585),(373,17114677347),(383,1720444884228071486),(384,24483625881569502293000196),(386,7646782895129759473395760938139652),(391,208915598417965),(393,1711436585461260333),(395,1541621604640814286542195166150660),(405,112163139592373),(409,14295441555),(410,139101912670389),(411,140754468823221),(413,1135012671898730676),(415,9445602264932790018197),(436,123159128162462),(440,77077323035165512447508633),(442,1144019871287689398),(443,140754468716763),(444,918840439205175444),(453,9445746390017611653309),(454,270246767524986900),(455,9445818463005819003055),(472,21743886405),(474,1878046129221296178),(482,178125984538690),(487,112163609419970),(488,999919527021469868),(490,116561924391109),(494,846849518089057874795672649750),(498,126457663258823),(499,126457663250626),(500,13208922725547714158630),(521,7637866384454172639403),(529,7343049350197241128486661276581930),(544,69827377897575),(549,1657386792527847503),(551,1044948926493917320),(562,4169459615448154292292),(573,77380107905914827313840288),(574,1080987069898670284),(578,14647124667723489001476),(579,4169459615995359854633),(592,1603398571909218325),(594,3858156880637391879129872562009310750438457350),(598,959372836052836505),(600,139103993340097),(634,195727364816994),(637,1612349146650714147),(652,9408897946114548261011),(691,9445818456958437957785),(692,1711436585125912645),(703,138554573168874),(704,1071985916682657962),(735,1144046262788374758),(736,112161730027669),(748,9445602264933326889115),(763,77380144848943669944123561),(767,231453774987314),(780,1153060608599883932),(789,107605761446326966176481300),(793,9445881516151193452734),(795,864790092890742843),(814,14351864145614343290884),(815,1612358492768493638),(816,14499438098204019703812),(817,1769969080590188548),(818,14647012050793696116740),(819,14942159955973048942596),(820,14794631044877875544068),(821,15089787958356128956422),(822,4612194985665668808784),(823,572015983461122086),(824,2433080),(825,3547457),(826,229253677752355),(828,1878059875398467634),(829,14315015698961427202052),(830,14499483139698522718212),(831,14610163604140780027908),(832,14905230448926430347282),(833,14942204997467551956996),(834,14646976031894496624658),(835,14351918195407746891782),(836,1582216129875072045039775274549252),(837,14610172612439680614406),(838,193137991266184144307630505990),(839,486442641329258546),(840,1058450378587398298),(841,2367765),(842,22971214012268776406515716),(844,3186971),(845,14499546182396724600850),(848,14314907612571175788578),(849,864793395117137981),(850,208915598319661),(851,3186983),(852,1765436345381347362),(853,3252519),(855,3449129),(856,1139516820946329748),(857,1541606744826354489052078899593220),(858,3219755),(864,3514711),(865,1080967826297438376),(866,3416379),(867,14295457939),(868,2531384),(869,3449141),(871,3383611),(872,3416411),(874,229254751731762),(875,12175256455500821782597),(876,3219787),(878,5172598827662191161713734290989203),(880,140204713058540),(881,3318091),(883,3219781),(884,3252549),(886,3252551),(887,3187019),(888,873790697559441448),(892,1008919579249197214),(893,3383639),(895,139104060137645),(897,28110846062271158846357508),(899,109964183224466),(900,14094393464882962882654),(902,8301940162808614428822),(903,122608030015637),(904,3481957),(905,905332385880088645),(907,197370860912702),(908,4685968447310783823923),(910,3416427),(915,1058450378654703779),(918,1720444883825385566),(919,1013431975708008608),(920,227055728476210),(921,123158322757778),(922,1135013769598091388),(923,9408924974858399916207),(924,76170960747881613569097796),(927,68727060791352),(928,116561252991122),(931,130857655943341),(932,102265185853589),(935,828761848514101396),(938,115461049885357058189426750),(939,210564866211900),(943,1153060609002840245),(945,628946084140091073988266008644),(946,8634080649623792820410),(947,11363757331797856657449),(949,9298240007917838893258),(951,1153045214564720793),(953,23204148705065613322564713930079444781674412097604),(954,77380144857966264643616941),(955,1053968771675201647),(957,1085491218744877209),(959,195727364816999),(961,139104395886656),(963,7859249836836194402440),(965,25233367081),(967,1135035761172185144),(969,986400480124199067),(971,1720444884227596335),(973,6490940583621243767063377816780832),(975,131957099831405),(977,11364045560524539461652),(978,195720318378052),(979,1603407919570575428),(983,1004404981955256466),(985,14094393464879741657182),(987,1144042956669296749),(989,14094177265709348806750),(991,1612358492768493606),(993,126458804101314),(995,122607761555607),(997,824258248618221716),(999,1085498367852232860),(1001,8892402629444485013660),(1005,1008928922883293336),(1007,128655075287149),(1009,959372835851509917),(1011,6491123774564741343056225133461536),(1013,563012082405703748),(1015,195721459228708),(1017,113261912899742),(1019,8560325192478562525320),(1021,15385070979222629425188),(1023,7859218298442515480729),(1027,1071986469458370723),(1029,886427939687426135477235540066),(1033,139104060137653),(1035,94569476980901),(1037,1711436585125765173),(1145,105565331554361),(1146,105565331456057),(1148,117111143178393),(1149,6752269527285920612488),(1150,9408852909567780593817),(1151,3121509),(1152,14697619483),(1153,14462598659850004201478),(1154,255037108223340089959562477572),(1155,1711436585125814325),(1156,1711436585461358645),(1157,1148524020402397338),(1159,140203504918735),(1160,139104127639708),(1161,21103076649220553042591711637287256068),(1162,1062978719374139562),(1164,1071985916615409820),(1165,1139541013624758459),(1166,207265190395972),(1167,122060489056403),(1168,3481959),(1169,77380144857966262831554733),(1170,3088741),(1171,1085491219013312672),(1172,9445872496855834173626),(1173,1071985916682657955),(1174,1630363545428901930),(1175,1630371791967707210),(1176,1630365194897940522),(1177,195720318345252),(1178,3383655),(1179,11363757331797856657444),(1180,4685981958111276711986),(1181,1387139475112869893),(1182,140204713017537),(1183,3088681),(1184,195719982514212),(1186,1878060973500547109),(1187,60480052199462),(1188,3383679),(1189,207266465431614),(1190,572019281995743288),(1191,252230719546621972),(1192,139101912703165),(1193,77380144655277889508679840),(1194,9445818456959444656288),(1195,3416445),(1196,14295867587),(1197,3481897),(1198,129207717552335),(1199,77380144655278989221634208),(1200,1603350194404778020),(1201,1720444884227965007),(1202,210015244378174),(1203,3448888),(1204,1720444884227678255),(1205,56629546909734),(1206,3137592),(1207,9372026982012848603204),(1208,3449209),(1209,14295867593),(1210,210015244238879),(1211,139104396091548),(1212,3416421),(1213,69826371108920),(1214,122604070223928),(1215,3416373),(1216,815244452293714068),(1217,113262516822174),(1218,1612358493171146790),(1219,196819494158374),(1220,196819964190790),(1221,1612358493171146822),(1222,23891599365),(1223,11584848046354197815322),(1224,1720444883556876367),(1225,9334926305739763105938),(1226,23892639749),(1227,11585118262331840045082),(1228,77380144655278989020307616),(1229,208915598811196),(1230,1878069771674067003),(1231,14295670937),(1232,7416419872882147139734),(1233,3407928),(1234,131400163115064),(1235,128651249950725),(1237,3473464),(1238,846777347407642777),(1239,8301904120816382165128),(1240,77380661380308926490812592),(1241,16980517057),(1242,1153045214564720797),(1243,140204712927420),(1244,139100771754093),(1245,1711436584052072501),(1246,77380661164109754487144608),(1247,208915598762076),(1248,945863568387721800245870182461),(1249,1387144423317872676),(1250,1711436585058705461),(1252,131407344656581),(1253,208915598762044),(1254,129207516225731),(1255,14351940706808008589316),(1256,1044957722989633672),(1257,1927017100693637863179502787624964),(1258,1035896640953155644),(1259,11363487112521276825641),(1260,486442641329111076),(1261,1148557009375559868),(1262,195720250826797),(1263,59380205027364),(1264,16980475965),(1265,1720444884228071518),(1266,1135006073419169829),(1267,959366237774971033),(1268,936859232539041861),(1269,1603398572244901929),(1270,11363464596172608708628),(1271,25233465397),(1272,1724948483452756038),(1273,3449191),(1274,3137895),(1275,195728975347780),(1276,1603340847884443689),(1277,7859177768245764882581),(1278,959370086870974611),(1279,1612350796187099206),(1280,8781713157803979694253),(1281,68727060570165),(1282,68725651243064),(1283,68726725247032),(1284,4686036005155968368732),(1285,7859141737248246145160),(1286,9298010295745849467036),(1287,846777347407683748),(1288,810737553594581141),(1289,107603770026730503929839684),(1290,623991300118765898595881017438),(1291,14295793685),(1292,1711436585461702748),(1293,9445746390017544257688),(1294,1720444884026400827),(1295,3481969),(1296,1711436585125814331),(1297,4685981961960171487302),(1298,129758144053359),(1299,1657393389933281360),(1300,3449189),(1301,7221161813223830109583615036997700),(1302,13577312604387119996969),(1303,11363464597822077575204),(1304,202317723713553),(1305,1139543212782231701),(1306,128656686538949),(1307,15705358435),(1308,102266796671027),(1309,77380661380308926557708457),(1310,8855473088856519991360),(1311,572008833883742249),(1312,131957302050973),(1313,864791192536604731),(1314,14094177263506634424379),(1315,13135541006139197259780),(1316,1744965),(1317,4612194985665601437744),(1318,196819964190758),(1319,72846562326919315621159088),(1320,139653010899039),(1321,128657088454765),(1322,116561185874073),(1323,1058450378654703791),(1324,77379554359468630784475293),(1325,140754468479163),(1326,9445818464106941358256),(1327,1711436585461702716),(1328,11363613216609780801565),(1329,1711436584051974173),(1330,102266259726501),(1331,1058450378654703789),(1332,132507057873052),(1333,122608164495519),(1334,1144019870549000249),(1335,1067482319001313434),(1336,7416419872882147139732),(1337,8265069193209423577234),(1338,8560226109437932544153),(1339,1062978720179642575),(1340,13577312605488510902349),(1341,1071986469458632911),(1342,1153045213625196697),(1343,132506789347497),(1344,129207516225743),(1345,9298082356639026282652),(1346,100067639099449),(1347,206720401309864),(1348,117110471901339),(1349,105565197238329),(1351,15436775523),(1352,1720444883556638767),(1353,140754468823233),(1354,1878054926186668085),(1355,228706942304350),(1356,12212086874558538317828),(1357,1630365194897940554),(1358,572019282264440900),(1360,2089281327771039405301756061679620),(1361,1878059874593038386),(1362,569483248557709473859642834972),(1363,1720444882952609823),(1364,206721072398504),(1365,2515296122368746694291070814126084),(1366,1744917),(1367,572008834085117993),(1368,1612398076529352807),(1369,1603340845535633449),(1370,128657827389637),(1371,9297969753448833179685),(1372,1720444883556851791),(1373,1630363545428926506),(1374,16913326204),(1375,113261375897751),(1376,113261375971486),(1377,1071986469458256035),(1378,14295474329),(1379,11585253370320728318002),(1380,10920972421984172711972),(1381,8855247873136459685929),(1382,1053965466630742119),(1383,14094393462680718401630),(1384,68723436593193),(1385,14698496159),(1386,196271215050812),(1387,76775645045663053291045066),(1388,7600842277073078861864),(1389,927840490963058740),(1390,8855301916336417726528),(1391,208915598368813),(1392,1603350193733214249),(1393,118479416146543790858043398),(1394,130857723322411),(1395,8560194582591139291289),(1396,139104396083425),(1397,1058467972921122988),(1398,117110069223576),(1399,1053954476615459010),(1400,98966449619093),(1401,72544109475046431921832072),(1402,1720444882952659003),(1403,231454110531634),(1404,1053947873505157184),(1405,1612380484343308391),(1406,229254751805490),(1407,229255087349810),(1408,1459235006060208194),(1409,1711436585461309493),(1410,4259929638372363518329334689455885696635027460),(1411,14462675234789779685392),(1412,1144037462735388731),(1413,13624737989),(1414,14295851208),(1415,210015244632135),(1416,1148521271623344298),(1417,1139539911093215405),(1418,11363640238757300838436),(1419,107605761626473150496022564),(1420,15532644931812305838116),(1421,3023205),(1422,563009331411722281),(1423,8486367067297953923135),(1424,3022904),(1425,508967238280806456),(1426,104466155413658),(1427,1067456478330593434),(1428,231453775061042),(1429,126457663250629),(1430,113261375897752),(1431,959370087072440473),(1432,1008928924963709084),(1433,824258248953856148),(1434,8855310942778535420013),(1435,230905831325756),(1436,89464679908407982143356964),(1437,1751954682080706564),(1438,59380205002793),(1439,77379554359468630516039833),(1440,1062978720179380399),(1441,11363487114170745634861),(1442,7158205984398636163218),(1443,131405465313438),(1444,139103321989308),(1445,1080995314088116392),(1446,869299194237984938),(1447,140202431037599),(1448,14021128846211247677481),(1449,130305349746844),(1450,1148547110146531482),(1451,13208364209366475989071),(1452,1058450378587496602),(1453,1139513522209980564),(1454,11806208974138999431207),(1455,11363464596172608692259),(1456,68009198652322638539915417),(1457,210015244476478),(1458,77380144857966264442429647),(1459,8892402629997261094961),(1460,1720444883825385534),(1461,5152356031535518122537516596134048),(1462,55617081735402543207702664),(1463,210015244574799),(1464,1720444882751307807),(1465,1711436583984963613),(1466,1720444884228071515),(1467,1387139475112747028),(1468,851282594758877330),(1469,886454532439454422123831173156),(1470,8892389116999288537254),(1471,140204713017569),(1472,1720444884026400799),(1473,981897982089142466),(1474,210015244632155),(1475,62129588174904),(1476,11363685296194319745077),(1477,23891640325),(1478,1085491218744877216),(1479,1153054010859307209),(1480,140754468872379),(1481,1067465274222354596),(1482,112162871140533),(1483,1148550411231912144),(1484,1062978718233223331),(1485,72845197051658138817970329),(1486,1139515171880214698),(1487,72846562344937564031951017),(1488,869298094457921684),(1489,1819479540909793314),(1490,927847088032825408),(1491,77682376290325531360313508),(1492,96717496956336108619628573),(1493,1035941175671111782),(1494,70125113957525223174865049),(1496,70126183994798782717378696),(1497,1135020367473262716),(1498,8855274923878597517424),(1499,131956429430987),(1500,195720318345284),(1501,102265051635863),(1502,1080966173539803194),(1503,1080969472074686528),(1504,837768498012176421),(1506,1004412131129745566),(1507,1630414673927848043),(1508,70126220762172394527023240),(1509,5192893617573520432040601749684385),(1510,1053962723623739578),(1511,8855247873140889280564),(1512,1153045214564720799),(1513,873787398823288983),(1514,633901773564607956040913002689),(1515,7674750867053080813721),(1516,14094456515277746765886),(1517,563009331411771448),(1518,60755311657202292796670105),(1519,8634112153374935605300),(1520,8080592741425252483229),(1521,122060489089183),(1522,9372026969915737407656),(1524,8670983144969795371167),(1525,119860459299015),(1526,860289794953273506),(1527,1148547663123792063),(1528,7822284248207676129333),(1529,129758144315567),(1530,1139541563380416668),(1531,1067454278904684692),(1532,103915929772194),(1534,1080963974650896487),(1535,846777897163530409),(1536,139104395993275),(1537,64382384290980105672786084),(1538,1139522868595875996),(1539,139101912670395),(1540,112163139592379),(1541,65893504672012992762839186),(1542,1058459173606678686),(1543,68726724984888),(1544,623994323982931536294291259556),(1545,6936813540762291781787),(1546,1067457577909444781),(1547,72846488553457668425375913),(1548,7379526384184972222614),(1549,1080961229026295973),(1550,1711506412571000892),(1551,9408924972110560370878),(1553,869298094726373530),(1554,96718677547956825762471968),(1555,7010591510957521100953),(1556,7010591510958125162646),(1557,8194885795352738790836591013462048),(1558,1071956778281836653),(1559,94905288791508336031121434),(1560,128657558904986),(1561,77378373727311667630825632),(1562,77378373727311667563667616),(1563,1153045213423902880),(1564,8892344075503913148569),(1565,1135019818724311220),(1566,12215083159),(1568,28110846084789156983209988),(1569,517290344743213578749265218826975355994116),(1570,1139522868595876012),(1571,5152326321276622278890436680761490),(1572,959372836119945369),(1573,139104060276923),(1574,563008783870500905),(1575,9372026982012109439044),(1576,76776087785534663959494724),(1577,122610245075151),(1578,114856808336475333139079270),(1580,846776247090618516),(1581,1711499815500619836),(1582,9298194910891220000875),(1583,9298212981914779746415),(1584,869298094457921700),(1585,918840439138066596),(1586,139104060276929),(1587,1612349146919657510),(1588,113949892610832177403240516),(1589,1062978718233108643),(1590,64382827035356422594650261),(1591,1085491220154228929),(1592,8855274894738653503546),(1594,1693493110754312318),(1595,122060489162949),(1596,8634076146023091626146),(1597,72846562344933714600403120),(1598,123159598112963),(1599,129758144225455),(1600,1148531167496462499),(1602,138554573144173),(1603,8855473085557985108026),(1604,8228234261752764973214),(1605,14295679157),(1606,8228234248008869593235),(1607,1616862092395864126),(1608,76773652545041578733273108),(1609,131957033197736),(1610,999919528095203486),(1612,8707723493685574607012),(1613,1080992568865448047),(1614,510089331487917714480492167293),(1615,140202699612372),(1617,986394981894971547),(1618,1053964373293834426),(1619,918840439003750564),(1620,1148547663123570861),(1622,77380144857966262831554735),(1623,8523323606392395554974),(1624,8633941019887630368831),(1625,15034130613),(1626,9298023806541174374463),(1627,13577366650333441122352),(1628,96717496956335008839499805),(1629,9445782428162425692357),(1630,9371954905724629713064),(1631,900825491073654847),(1633,139650124685438),(1634,120410080755861),(1635,56629412692004),(1636,9372026984762097385631),(1637,7084360464604894969950),(1638,589330793994154389098380648603),(1640,8781713157804248031390),(1641,120410819084474),(1642,779216205366214819),(1643,76775276056711442180931652),(1644,1085491218744877215),(1645,589330793994095836804391616658),(1646,115461271246285942704291899),(1647,14020390289414376366172),(1648,116559507365945),(1649,206722414477377),(1650,113811936993429),(1651,1053962722549907605),(1652,122610245034184),(1653,9408924974309382127772),(1655,1693482115638034538)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2419981,get4 s2419981 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2419981 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a4069cc090e71 0x1840c781ef04c6 0x4406483c70a52 0x12f400b83c10992) (w 0x12cc569812301e6 0x17ca064c0370776 0xbc2139c45108be 0x22ba13cc01103de)) (q (w 0x85417840c98192 0x8a21e9c273067b 0xf4c00881ef04c6 0x1840698017031e) (w 0xf0406483c70a52 0x2b4c09180f302ba 0x32601b83bb0966 0x1d64069c9571839))) (q (q (w 0x10d42f985890c4a 0xbc417c8b950316 0x33a4008826704be 0x12f40ae83c10a5e) (w 0x854139801088c3 0x1845ca82f103de 0x5740648461078e 0x12cc569812301e6)) (q (w 0x42064c0370776 0x97c11443d387a6 0xbc2230c3d304c6 0xbc223cc0170406) (w 0x16bc2f986f38476 0x1184030843508f2 0x932230c017031e 0x18410f84798a36)))) (q (q (q (w 0x33a400885af05da 0x148c292815d08c2 0x2b4c25980f30246 0x146e06480370776) (w 0x17c21a8cad0685 0x33a400885af0a36 0x48c079815d08c2 0xdc1dd84b315a6)) (q (w 0x118606485250a46 0xf4e00b83d30405 0xbc41e9823b04bd 0x1824069873c84bf) (w 0xc6430280d391ea 0x1494230825f05f2 0x2b4c0ae80c90a46 0xeec09184b301e6))) (q (q (w 0x314c00840c9806e 0x1845d3825f83de 0x14bc0c783c70792 0x73411443d3802e) (w 0x275443341cd83de 0x194426c446190d6 0x2fc44ea8c5c8a37 0xc34450446188c2)) (q (w 0x1c065ef859911c6 0x1d6c4358a290f4d 0x1184380862517e2 0x118625e851b1166) (w 0x73403083cb118e 0xf4c2948ce90022 0x179c2ea815d0782 0xf4e653852e839b))))) (q (q (q (q (w 0x195c1e983c91911 0x7bc10b80110992 0x22aa1e9c01700c2 0xbc41e983c70796) (w 0x9320e6c15d039a 0x132400883d3834e 0x12f432b87390272 0xf2c67484608273)) (q (w 0x57409c8c09078e 0xbe40c585e70baa 0x27540e841398782 0x44459824d032a) (w 0x4e45ca83c719d2 0xf040e682f905da 0x175407984bd02ba 0x2adc28441398bce))) (q (q (w 0x25e445984f10f4a 0xf043028a870e7a 0x7bc6748010839b 0x155c45b41d180c2) (w 0x1cf44bc887d0f4a 0x181415082b50c12 0xbc40e8805f031a 0x5c0ae83c1039a)) (q (w 0x4e4292852301e6 0x132423c8010839b 0xbb45698c090cae 0x22ba0e8c3bb0966) (w 0x74402f83430ca2 0x148c2f385d501e6 0x34a0e8c3bb0966 0x1324008824d0366)))) (q (q (q (w 0xbb40e883190cae 0x148c29281cd05f2 0x3242ea85e70272 0x48c56984b302ba) (w 0xbc2064c0370776 0x5c403082f904be 0xf0429583c70792 0x3cc56984bd02ba)) (q (w 0xdc1dd81230966 0x33a413c40d38192 0xf2c03083c902ba 0x18143d9413981e6) (w 0x183c3b1874b1292 0x4e417c8b951812 0xf0425e8c51190a 0x34c1e0896f0796))) (q (q (w 0x48c2598ad30192 0x22f2064c0370776 0x32426580d398fa 0x1bfc03040c9806e) (w 0xeec25980f30192 0x300426c4139806e 0x2b4c09c83cb18a6 0x4e601b83bb0192)) (q (w 0x5c630e83cb1809 0x6ce42f817d108d 0xf0425e8171189d 0x48c25980f30272) (w 0x327c06480370776 0x12cc07980c902e2 0x1e3a064c0370776 0x4e61d082b5058a)))))) (q (q (q (q (q (w 0x420e6c52f04e2 0x194426483a704d2 0x1e3c15f8cbc83a3 0x2dac0e68525056a) (w 0xafc1668824839b 0x734291852919ae 0x22a20e6c1d116d6 0x225c478818b05fa)) (q (w 0x1745e683d48317 0x48c25980150f5e 0x74601b80c90776 0x14a40c5818d0ee5) (w 0xf040e681d10a46 0x2de466284bd002e 0x1ebc088805b15a6 0xeec09184b3002a))) (q (q (w 0x62e0ae80370192 0x132400882650271 0x4e432981d88273 0x14c41e48c4e8273) (w 0x2de425e83c10272 0x4e600a87af0222 0x195445784c908f5 0xf2427688bc831b)) (q (w 0x4e432a818d07da 0x48c569815d0316 0x543d7811100ba 0xdc1dd84b30192) (w 0x132c06980368273 0x2de430e40d38272 0x32406984b315a6 0x32601b83bb002a)))) (q (q (q (w 0x8a45d385e909d1 0x4e65bc8c1281a7 0xdc1dd80c90955 0x1e94559884e806f) (w 0x5765fe88808193 0x32606487a510cd 0x62e26484cd0021 0x33520c6c2b912f5)) (q (w 0x184446241cd8342 0x766521888283a3 0x12d212fc8fd1059 0x23a213cc01101f2) (w 0x20443ea8791041a 0x1e3410688e285db 0xbb45b4880d0fa2 0xbb63aa862717be))) (q (q (w 0xbb2230c92300c1 0x2aa439d89711292 0x169c2a342ed9516 0x343834479882a) (w 0x12aa23dc00f0022 0x3a25ac53707fe 0x146e17b824d01f2 0x14c61b38365001d)) (q (w 0x195e2d982690499 0x3052380c0f30685 0x326c31347078636 0x12cc2a182f48e47) (w 0x308a3a6cc090e73 0xaec41147559812 0xc0c13e82e28ec7 0x189c0f48a248ee7))))) (q (q (q (q (w 0x1b4e369875b05c6 0x14423c7c0b90921 0x23e441844f989f2 0x31401a47ab917a) (w 0x222450e889a806b 0x1f5e15e88208f5f 0x200e47087bf11cd 0x12f4407cbc70955)) (q (w 0x1cf438e85991996 0x2714450481f9552 0x255c40f88f590ca 0x230440fcaa90e7a) (w 0x203e38e880e91ef 0x5f41e08a170535 0x219c42781b1061a 0x28dc47b881f1146))) (q (q (w 0x1cf44bf89791516 0x100c496481f9552 0x1ad436c83af0462 0x156658385090ab2) (w 0xd244ee8b3d0892 0x1efc32f89e505b6 0x214c50a8c5f10d6 0x238c4748cb5114e)) (q (w 0x1c74490881f1032 0x2aa439e874312f2 0xbb651b849f05da 0xbc240fc17d0fdd) (w 0x6cc3f748f786a6 0x11dc61c48fd92f2 0x22f441684bd121b 0x166447e87590c4a)))) (q (q (q (w 0x2134626886491fb 0x230451b88fd122f 0x4ac014868c91fb 0x1c0a4a1cb690892) (w 0x272c4b7c429021e 0x27740d889a9937e 0x1b5a4e2c97912ae 0x1bac377805300ce)) (q (w 0x83c08783b10dca 0x26fc4e5892f0852 0x1c740d887ef131a 0x197a1d8c97912ae) (w 0xec438a8759161e 0x245c51b849f0b32 0x1b9c1e243b1946e 0x14443138b07075e))) (q (q (w 0x25243a1892112f6 0x2ea372c6090e76 0x5540ab8269191a 0x2e3463d8b8f0916) (w 0x2ee328847719b2 0x235a48bc6eb0789 0x224437285890176 0x24840d8876716f6)) (q (w 0x1d0c4bc897f12b6 0x15ac30480370e7a 0x2cf40be82bb0aa2 0x204446f8867109e) (w 0x28dc29788fd0762 0x250c32f40bb85da 0x1cec0cc89211292 0x18244bd89470e86))))))) (q (q (q (q (q (q (w 0x214c62f886b0576 0x1f7440c88e311d2 0x2ee176837d0176 0xa459e817d0ab1) (w 0x277411a84490392 0x156c1184029908e 0x1c20185370a7e 0xa442f4231850e)) (q (w 0x25e45458a37093e 0x197c4ad873d0e3a 0x25245b485991996 0x1d0c49087bf0e76) (w 0xdc24440299552 0xddc176c5dd050f 0x2ec66584bd0052 0xa605d89b30b32))) (q (q (w 0x5621d8c64b171d 0x1e8a29fc12d0222 0x1566248861d0146 0xdc39e897f117e) (w 0x5f415d85510c12 0xa44268865167a 0x2302014c0bb146e 0xdc39e897f0ab2)) (q (w 0x5f415d85510c12 0xa4433884f167a 0x2552014ca370176 0x10e401b40bb82ae) (w 0x8c22adc32b0ab3 0x32d2118c6d90d6a 0xb7616d82dd1396 0xb8455083b71259)))) (q (q (q (w 0xafc04642e1850a 0x2aea372c7f11032 0x8c6118805103d6 0x1ad424d86d505ba) (w 0x112438e8957160e 0xb74407881885bb 0x1b5216ec4bd093e 0x1b6c1a8849b05c2)) (q (w 0x1c740cc802f00da 0x1b94170c12b0892 0x25ec14482dd06fa 0x16644a381970332) (w 0x1cf44bc898d12ae 0x2da43a189210cbe 0xb76304873b1292 0x287424d82310da9))) (q (q (w 0x166458382e10d6a 0x112438e81970332 0x3004404423196d2 0x8c43fc8a1d0fea) (w 0x263432f82dd1366 0x1cec4bc89211292 0x251c4bd873d0e86 0x1664144849f0c12)) (q (w 0x25e44ab808c8463 0xb7624c865e811b 0xb863d38ae11351 0xb8441c899f1189) (w 0x127c4bc8957131a 0xb7638a82dc85c3 0x23e446242e185c2 0x1fbc28488390782))))) (q (q (q (q (w 0x19bc3ad81c11452 0xb72337c5990c4a 0xb8440c82dd811a 0xb8615a8a370cde) (w 0x26cc414899f1135 0x28dc11882bd05c2 0x10a408789d28463 0x197c0e38b69041e)) (q (w 0x1fbc3d389bf1396 0x25e44ab89211292 0xb8639e87430e76 0xb8430482b505b9) (w 0xb763f4876d10a6 0x67424d81690da9 0xd24095806d0d5a 0x252432f8b690892))) (q (q (w 0x1cf43a1873b1242 0x5a62cc8609128e 0x28744208c011095 0xb862cc873b1292) (w 0xb84337c99f19c5 0xb744d988431042 0x110c54c86d685bb 0x24bc214820f021e)) (q (w 0x28243f787a71396 0x1c744ab875b1452 0x2082170c6250eb2 0x214c4d988430cde) (w 0x27cc4b8865f05c2 0x1fa416e86250eb6 0x127c2cc82310eda 0x111436b42318052)))) (q (q (q (w 0x20cc4cf88be85bb 0x19be325875e8887 0x8c601482310885 0x1b960f983650a35) (w 0xda3afc217102d 0x12243d1c3c113ee 0x23f639e8979102f 0x20d447c855b165d)) (q (w 0x23f46778609056a 0x28dc01482311182 0x8c6207843a8053 0xaec0e4455b80c2) (w 0xbc28a492d8fda 0x6fc65c49438062 0xf14188894103a2 0x1d14339895713a6))) (q (q (w 0x1cf44bc8ae1131a 0x15a45dc41d19002 0x15a64ab89790ad6 0xa140e081d106a1) (w 0x1b6c1e286d51282 0x1b9c1ec89050936 0x14442248b0700da 0x188c0958a4d09f6)) (q (w 0x250c39e8979131a 0x200427787431242 0xc445d486108383 0x1d14339873d12ae) (w 0x1944491855a83a3 0x40453481d11136 0x11dc26389030cfa 0x20043a189211286)))))) (q (q (q (q (q (w 0x2524313858912ca 0x30e441643518e76 0xd4415e84499136 0x11dc27784bd0382) (w 0x71c4bc8ae1131a 0x1cec4a487431242 0xca0e0c73d0ad2 0x1c9c17980fb139a)) (q (w 0xd1c1c287f505f2 0xd460448087068a 0x1822adc5730461 0x26d403046db83ee) (w 0x1b9c2ba89228dcf 0xe0a373c4770ca2 0xd46044808706a2 0x1fc41a88c630ff1))) (q (q (w 0x14121a8c08502ea 0x167c5264955885a 0x70446249658332 0xa439e89790f46) (w 0x11220e0c52f09de 0x14bc23b81c100e6 0x70642388bd097a 0x11262b980370ab5)) (q (w 0x189c11682350385 0x70445f42359592 0x12f41d888bc8383 0x1d020e0c52f0382) (w 0x2c940fb80fb122a 0x40453480611586 0xd141a589030cfa 0x25ec4c886290b12)))) (q (q (q (w 0x2314444856915c2 0x25e44c684770892 0x259427789430e7a 0x252457a87431242) (w 0x24b22adc6090e76 0xd4623b844906a2 0xbcc17880f30db5 0x1b9a48acb950db7)) (q (w 0xd442ad889b134a 0x14bc23b84490382 0x19cc3a1895b0052 0x152a1a8c6090e8a) (w 0x1840fb8b250952 0x240c33e810114d2 0x18a42c483450696 0x15a45708b6f12f6))) (q (q (w 0x25e44c688c51112 0x259427789430e7a 0x252457a87431242 0x11822a5c6090e76) (w 0x1d5443a446194d2 0x404489888901e6 0x15a4570865108c2 0x18a42c488c51136)) (q (w 0x20042a5897b1322 0x25244c6894306a2 0x1d0c39d89791242 0x13bc0e086090e7a) (w 0xa429784770892 0x226c3bd882c86a3 0xd462978351057a 0x22f22a5cc0914ad))))) (q (q (q (q (w 0x18721a8c84706a2 0x2c4c622455b866a 0x11cc21d49a98db6 0x271e2b889b5881e) (w 0x252431483451351 0x1cc557873b1112 0x14423c1c9c70f06 0xdc3c149a9887a)) (q (w 0x3456c47838ae2 0xd443c18846938f 0x22fc0e080290a5e 0xd460fb85488383) (w 0x1e0e01b84890381 0x15d425785c10919 0x10ea4e9c4bd0f06 0x15cc2078473079a))) (q (q (w 0xa40e089d313ef 0x2abc44649d38a5e 0x18a41a28915113e 0x227a504c73b1292) (w 0xa6a504ca0900e6 0x218c308817d021a 0x15a4570867d0622 0x236c4bf895712f2)) (q (w 0x227c314834b1206 0x25244c6892d1286 0x167c4bc895b1242 0x1cf43a1873b0b3a) (w 0x28245548a8b1996 0x1b6a496c84b09de 0x45c2464a099812 0x2e42464a1589da)))) (q (q (q (w 0x1d36079874c944b 0x290e42c8b3d1081 0x13bc521874d1259 0x24b65128b090aa2) (w 0x223c58e874d1141 0x24b442688e310ca 0x29a450a8a251612 0x1e0c2a885dd0bbe)) (q (w 0xa40e089f713a6 0x15c4143474d8a5e 0xa601481c10e9a 0x70657088ff061d) (w 0xf6e2ce83db0a21 0x1ce23a6c14f09d5 0x6241144739972a 0xc86190826d03ee))) (q (q (w 0xbda3c1cbe100c1 0x53c4a948ff868a 0x14a4455492d8ca2 0xeaa4fbc02913a7) (w 0x8a250ac2d102ae 0x254a114c18303ea 0x16a466849538ca2 0x122252bc479001e)) (q (w 0xa42948a8d98ee 0x2a7e4fb84bd1533 0x138a190c5750641 0x11d42244aaf8bbe) (w 0x194419583a28893 0x2ade22482710596 0x1c0c03681091855 0x2b0255dc9bb0696)))))))) (q (q (q (q (q (q (q (w 0x88c23781dd034e 0x55c03084610056 0xea41d18155029e 0x9c429484490ca2) (w 0x1ce401b4461858a 0x1e0c03082ef0f1e 0x15cc1434739922a 0x2aea190c3210e72)) (q (w 0xd4c5044739861a 0x217415c88731132 0x1e3c47e86088f1f 0x14a445884ef0892) (w 0x14a44fb8321115e 0x28a440b43218052 0x32fc23088728f1f 0x18943148589068a))) (q (q (w 0x1e3c3ad44618a52 0x22c427784610f1f 0x14a419088af0a52 0xc864fb8a9f0052) (w 0x118642c8af510b5 0x166431282e113e1 0xb863be87fd1166 0x22c23bec1090fcd)) (q (w 0x2a7c19088b705c2 0xa624f80290a52 0x27da170c2ed1721 0x1d9424442ed9532) (w 0xc844fb82ed05c2 0x6240ee40298052 0xd541d342e18596 0xcc430f42ed9812)))) (q (q (q (w 0x30c424843218afa 0x185c4bb8a33022a 0x18240bc61b00b2 0x24b44c1815505c2) (w 0x9c42248ab712a6 0x9a42d48bca85c3 0x24b613e8730922b 0x295a121c24305e5)) (q (w 0x59435949f194d2 0x2a660ca894693ef 0x1e8c54fc489118d 0x31d455bc73d12f2) (w 0x2aee01488e509de 0x14bc5c681571075 0xa446e8abb0052 0x2aec29488b89577))) (q (q (w 0x28cc30b40298052 0x230c22088c49467 0x2c2623884e29577 0x2dae45f80291575) (w 0x238c4328a031141 0x32ec2444b6f91c2 0x2e41f68a1a96f3 0x2dee4cf848d0912)) (q (w 0x19cc106830f0e71 0x16742cf89570ad2 0x25ec39e874512e2 0x229443482b90c12) (w 0x110440a87950fb2 0x21ac2c7818c8e73 0x127c39c88ed114e 0x12f45bd8b6f037a))))) (q (q (q (q (w 0x14ac2968b6b16f2 0x23620c6c0290caa 0x235446d87398882 0x636014818d16d7) (w 0x230a5b7c1ff02e5 0x23f25bcc0290882 0x68437248fd89de 0x26c5dd8c3d04d6)) (q (w 0x44c2e08135157e 0x55c01e80df01ba 0x12bc255840f106e 0x162464d895d139a) (w 0xd1450446e5856a 0xa2c38c889318b6 0x255c36a886904fa 0x144441b8715133e))) (q (q (w 0x1b944b98499092a 0x13bc25e88fd0c12 0x9c0ee4b918882 0xd6c0d38265049a) (w 0x3740408abf175f 0x20dc4cf8157007a 0x326c372895d099a 0x1892372c2b50b12)) (q (w 0x1824372878f8f1e 0x11045bc8b9111fa 0x634014852b0a5a 0x23f646286e589de) (w 0xfb627283ed0911 0x23f441c8b7982ae 0x1b940c6852b097a 0x1e3c46248fd8052)))) (q (q (q (w 0x1b94476858f11fa 0x20ca372c02909de 0x1e3e25e88bf16f2 0x2732221c6e50885) (w 0xe8404d82650316 0x55c01e80df01ba 0xd14495883305a2 0x18a417c888f0b12)) (q (w 0x183c40d8625024e 0x1cf439d89571292 0x219447188e10ac2 0x25745d78baa824f) (w 0x310a0c5c5891936 0x183430786a5021e 0x1d643ae8957143e 0x374063818b0c4a))) (q (q (w 0x20cc43d8157007a 0x21940938609056a 0x238c2b0878f0886 0x1b94406878d11c2) (w 0xa4295852d093e 0xa45b54127831a 0x10a43814127824e 0x255c307860d062a)) (q (w 0x2dec463418b82fe 0x110e107896e831b 0x127c4ab860f0c1a 0x284c2b0879d103a) (w 0x23bc39e897912c2 0x49c47888e50052 0x19540c68a6c8dcb 0x49c661418d8c12)))))) (q (q (q (q (q (w 0x258232ac1271076 0x127c4bc8a130316 0x1584472879d103a 0x62e43688ef11e2) (w 0xbc41d082150b81 0x1c0c1a98c23083a 0x183444b82f9062a 0x207440d86a50c1e)) (q (w 0x164c354478f8f3a 0x12044c385110cc2 0xa342ff84970906 0x1d44514896102ee) (w 0x13bc3f0879d0f1e 0x62c38a82b50ac2 0x20ec0ab803d01be 0x63432a886d1106))) (q (q (w 0x127c3728609056a 0x239429681bd0a56 0x49c478802911de 0x25ea093c12711ba) (w 0x11c4118416982d2 0xcdc19a86150317 0x2cc0a98a70831b 0x63430e4231859e)) (q (w 0x22fa0c6c911006e 0x24d41fa88c31562 0x141c030870b08e2 0x2d4c32ac1750312) (w 0x18742a882a10312 0x101c20583e68d53 0x19546628980880f 0xfd4203843b0aa2)))) (q (q (q (w 0x11c41928231007a 0x1aa419a8559066a 0xf4118818d146e 0x14ac296882d059e) (w 0x2092118c1270052 0x18542c18189141e 0x2e401b83cd031a 0x267c5bd848d0912)) (q (w 0xa4295852d0462 0x10e43d5418d824e 0x185c30d83350463 0x49c014818d0cb2) (w 0x3cc5378782831b 0x331420b8992880f 0x24442bc8407015a 0x1ac4197861d0aee))) (q (q (w 0xa82056c2cb030a 0x14b416580ad065e 0x2b6093818d0052 0xa840c4823100c1) (w 0x2d24165861d1482 0x14b40c680ad065e 0x1b4a056c1270052 0x6361a382fb04fa)) (q (w 0x8c645082b910c9 0x230a203c9110c39 0x54c079811d016a 0x337448082e48817) (w 0x224c1a382fb04fa 0x1b144a484070816 0xae4304873d0e76 0x21ba205c8a510d2))))) (q (q (q (q (w 0xd9436d4559948a 0x195606e8081157e 0x13bc2c787a31015 0x1cec4a48ace8d53) (w 0x195415a82c90c12 0x2bac25e84c9099a 0x54c02d805d007a 0x172423186a88cab)) (q (w 0x1d0c4bc8a1f1242 0x226a358c58f0e7a 0x1ac4369c85f13de 0x14ac296803d015a) (w 0x2b1c08e46e58052 0xe3439e80a30d8a 0xae417d827d0c12 0x22844328b1f111e))) (q (q (w 0x1e0c56286e48f07 0x54c30e85510caa 0x14ac296840b080e 0x102e05681270052) (w 0xa420586590c35 0x634449440b824e 0x636452818b180e 0x224c27384bd19b9)) (q (w 0x1854488891b02a6 0x25243d188d9031a 0x1cf439d897112f2 0x21a427782b90c12) (w 0xa429588e1114a 0x63620580ad024e 0x6540ee82c90ab1 0x1cec4908949130a)))) (q (q (q (w 0x163c10f82230e86 0x25242ac46558da6 0xad416486090e76 0xce40a9811b01be) (w 0x122445f858f0caa 0x49c01b818b180e 0x102c296803d015a 0x62e014852b031a)) (q (w 0x244456286e5117d 0x49c0c5840b8aa2 0x87c0ee418b831a 0x185c09346558446) (w 0xa40c587838cb2 0x62e093818d0816 0x5a20c6c61d024d 0x229443488e70572))) (q (q (w 0x326c40a87d911c2 0x102e0d181dc82d3 0x160c62382250442 0xf2467382b511e6) (w 0xccc2448609079a 0xf437286b1091a 0x2b40c58a3702d2 0xa4295852d037a)) (q (w 0x1bbc36b478f8aa2 0x1c7401d85370dea 0x25ec39e8425087e 0x202e5c386091646) (w 0x228443288df0572 0x127c0c685510f1e 0x62c51b81691936 0xa429681bd015a))))))) (q (q (q (q (q (q (w 0x226c35889ee901b 0x11c460388908d63 0x24844a486a9143a 0x1cf43a1873b12f2) (w 0x154c451886713de 0x1e3c01b84890dca 0x5a464d803d024e 0x6f4056818b146e)) (q (w 0xa4295880d0a5a 0xae42a9880a8d53 0x1aa4450886511be 0x28dc0b48c9b093e) (w 0x14b40de80ad0316 0x122442f46a98052 0xa435487828dcb 0x1b9424486b08f07))) (q (q (w 0x89c52080610872 0x5a401e87830aa2 0x14ac056818b146e 0xa4406852d037a) (w 0x2afa0b4c6a911aa 0x13242668081186a 0x193c0ab89af09ce 0x23640c5c2d1007a)) (q (w 0x10ec2338ad68d53 0x254402a840f006e 0x49c354816880ab 0x10ee014852d0a56) (w 0x54406f80b51179 0xb4401e818d1222 0x14ac09381690316 0x5a402a80290a5a)))) (q (q (q (w 0x156014852b024e 0xdc0c584891179 0x14b4295812702d2 0x2bec0ee418d8052) (w 0x1c2c1358225126a 0x12241e687a30b06 0x62c168803d117a 0x10ec02a818d09de)) (q (w 0x14b4295812702d2 0x5a40c588d50052 0xa4296852b024e 0x5a654a8a9680ab) (w 0x20b20c6c6590c2d 0x10ee02a80370912 0x5fc212843d0601 0x2ee451885c91316))) (q (q (w 0x287c490898d1266 0x163c39e874312f2 0x27bc25888288603 0x40441188370602) (w 0x15421d85511222 0x20c40148127015a 0x2bc4618430180aa 0x67221dc48d0912)) (q (w 0x10f401d86f50d4e 0xc0421d882c887b 0x15441980ad00aa 0x2b637186be80ab) (w 0x2a7a180ca5b1251 0xbec648443b806e 0x28944634659912e 0x49c02a843b1222))))) (q (q (q (q (w 0x21b455b89ee8877 0x22a447284ef0876 0x267c41d443b80aa 0x10f2354c8c70d4f) (w 0x24842e589ff04a2 0x1d0c0bb8425143e 0x277c5c389471646 0x1aa44368a6d13de)) (q (w 0x10ec47585530b16 0x23bc29681bd1152 0x15447284ef0052 0x9440c5883a84a3) (w 0xa4093852b0a5a 0x8ac2e5402980aa 0x248450f8593149a 0x15401488dc824f))) (q (q (w 0x333417783728053 0x152420b8055895e 0x180c31e8bef18fe 0x62e32285a50996) (w 0xb82128c111095d 0x299429782a103b6 0x62c1ac832b0dce 0x2abc23c8c7f0a92)) (q (w 0x132c32284490c7a 0x1520c5c0290b4a 0x22f202ac6390c06 0x135431e418b8316) (w 0x195a170c36303b7 0x2894030443b86c2 0xdc244818a887b 0x11245128a688893)))) (q (q (q (w 0x16941a8418b8316 0x11dc3ba43518052 0x3272224c5a50c8a 0x22044e684af199a) (w 0x1694301862f08f2 0x63c02f8ba703e2 0xd4419d85a51586 0x76c64e418f8052)) (q (w 0x32a4440841700aa 0x180c10084790a92 0xd440c785a500be 0x8644ed40558052) (w 0x15402d85a517ea 0x180c43c40558052 0x11dc12884e8831f 0x1840c784cb0c8a))) (q (q (w 0x14bc01b8029136a 0x1b6a02ac18b00aa 0x151c675840f063a 0xa42d2835906a2) (w 0x32a420b86f883b7 0x248c224846d0402 0x8062d2864705c2 0x15245f68c9f0c79)) (q (w 0x191c2d282e114ae 0x14bc02a81db0402 0x48a02ac9d30052 0x1d242484123882e) (w 0xa432288ae83b7 0x76e0ed84ae8403 0x325202ac28700a9 0x183a128c4af01da)))))) (q (q (q (q (q (w 0x13bc521431d8c6e 0x180c4404351911e 0x255c1a8831d0893 0x22bc2948aa90e7a) (w 0x15440c582510996 0x15453480290ae2 0x132c5574351917a 0x1542ee802906a2)) (q (w 0xdac495807686a3 0x14a458e8ad88b27 0x2e945d98adb115e 0x135428c84170b26) (w 0x62c575890f0966 0x16942ba85710aa2 0x29a41a880f30052 0x132c575418b80aa))) (q (q (w 0x15d401483510316 0x94445e418b80aa 0xd4619f848c84a3 0x134c1b48361117a) (w 0x94601482e104a2 0x132c28cc15509d1 0x9441ac8a088caf 0x29a42b9818b0cae)) (q (w 0x1542ee85e10bbe 0x2aa202ac0290b4a 0x155c46b418b94fe 0x2314446831d04a3) (w 0x62c39e89570912 0x177401b864500aa 0x1eaa0c5c0290c7e 0x17762ee80370c8a)))) (q (q (q (w 0x22420c5c0290316 0x8442c87f5138a 0x219a2f0c9790362 0x18dc2ab8503145e) (w 0x25e40d885e1063a 0x2aa4545873d12fe 0xc7651b88af0a52 0x22bc29488f91551)) (q (w 0x2fdc2c245039062 0xad401b8439016e 0x32cc18e45e19062 0x15424f873d12ae) (w 0x140c2f08aa8863b 0x22bc294831d0c12 0xc7645e88db00aa 0x62c281cb8f1519))) (q (q (w 0x22ac014831d0996 0x18de23b8b968bc3 0xc76014831d0bc2 0x62c18e88171179) (w 0x178426583768bc3 0x62e014818b063a 0x166c0bb87f90d65 0x10a418a830d0a7a)) (q (w 0x155c49787ef131a 0x277447a87a71396 0x255c4df8880863b 0x27da2f0caa90e7a) (w 0x14f4107859b0fda 0xc740108429021e 0x272c2ab87ef101e 0x25e451b81b111ea))))) (q (q (q (q (w 0x2aa439e871d12ae 0x178444084ab07fe 0x6c6301887d05b6 0x62c31f82010a52) (w 0xa42ee802900aa 0x27140be87e88403 0x23d43f7898d10c6 0x22044ab8979146e)) (q (w 0x18bc100431d91ae 0x132c54642018052 0x14f601483ff915e 0x205c0c580550361) (w 0x14f429480290402 0x127c301831c8363 0x1cf4100881700aa 0xa429e85291552))) (q (q (w 0x6c601481b10996 0x6c445e431d9156 0x6c6014831d0c6e 0x624069431d9966) (w 0x18f45ca806105de 0x13a42ef85d7085e 0x3e4079852f02b2 0x12bc5c7899f0956)) (q (w 0x62c014831d0996 0x22f4069c1b10402 0x34e06989d28317 0x62c06986370a5d) (w 0xaec3b340d38052 0x6c602a88d68317 0x6c42658b8f1165 0xa4069864700aa)))) (q (q (q (w 0x162417081da8363 0x35c2484201901e 0xd441d183a70fb6 0xa4323836104d2) (w 0x134c26a836905df 0x6c44e5820105f2 0x28dc4bc87a312ae 0xa4069864700aa)) (q (w 0x34c323881711b6 0x180c54342018052 0xc7639e8831133e 0x80653f80290402) (w 0xd4640785890c79 0x2b64019817d062d 0xbbc6468011001e 0x83c1a884d309aa))) (q (q (w 0x2e2c214810f05f2 0x1fbc3d389bf1396 0xb6c323837d0aae 0x255c4bc802906b2) (w 0x28dc4bc87a311b6 0x6c4323881700aa 0x34c014820114fe 0xce0148a7f063a)) (q (w 0x191c01984cb0a05 0x18f2019c02901a6 0xcc45e4055868a 0x22ac23b825e8363) (w 0x34c0d884cb0066 0x29a423c40338052 0x6c621c848881a7 0x20c2100c91f00e9))))))))) (q (q (q (q (q (q (q (q (w 0x1f40ed42ef97ba 0xcc540857f006e 0x20b218ec8bd062f 0x12ac22a835197ae) (w 0x2a042bf80370a5a 0x14ac18e846b062e 0xe5c17743178066 0x196c1b186030722)) (q (w 0x7560ea83f485df 0x9ac11381d30741 0x18466681f519aa 0x3dc076840f00ea) (w 0x27342578ad3025a 0x75466a41d3992a 0x151403a8061006e 0x3b45db840f0a82))) (q (q (w 0x12bc5a783e701ee 0x74c2dd8369139a 0x75613583a083a7 0xc5c32d82ef03a5) (w 0xa4019852d0a56 0x325409683ec83a7 0x1d0c4f742ef895e 0xbbc0e943178e22)) (q (w 0xa1a0e9c0330a56 0x74e01981d30afe 0x2cd2177c2cb06f1 0x95a18ec00d001e) (w 0xbf445240ad815a 0x18343088bbd0ac2 0x183c2218bb886f3 0x224c3fa8bbd12c2)))) (q (q (q (w 0x255c1bc895712f2 0xe46510889a86f3 0xde61bc887f0ac2 0x4c6098813b01b9) (w 0x374040836f157d 0x26341bc43978262 0xde639e895712f2 0x74c1f6c60310e9)) (q (w 0x1f464a41d38052 0x18f45f18c948887 0xa1a23cc02903a6 0xa1e23c84ab0a82) (w 0xa1c2e1807b1929 0x22f4019844308f2 0x139c09681da850f 0xdca0edc4af1976))) (q (q (w 0x1f403f846b04be 0xcc295828703b6 0xa40e986030c7a 0xb841b087f284bf) (w 0xa82170c49f06f2 0x18436981890caa 0x4c40a981571306 0xad4584803d072e)) (q (w 0x22fc1708609105a 0x14b431e860304be 0x14ac0e9828703b6 0xd42098c0290066) (w 0x114c22e857f006e 0x22fa12fc1db0b72 0x2302170c49f06f2 0xdce51b8c85096a))))) (q (q (q (q (w 0xdcc2dd8bd10fe5 0x1cf438e860305c2 0x3042170c58903b6 0x91412086550312) (w 0x1b4c3f980610b76 0x2d1c040815702a6 0x139a122c609056a 0xf43018245029a)) (q (w 0x97c170882d1612 0xa1c0ed852d0262 0xa4019852b03a6 0x74c14381db118a) (w 0x1392098c0330a56 0x2fa425541d382a6 0x9162dc8a7a83b7 0x3b420789111999))) (q (q (w 0x12bc64a89cd0956 0x219212fc131117a 0x10a44aa428789de 0xdce3218a9285c3) (w 0x97c098862d06ed 0x19041bb425f8052 0x4c4014825f06f3 0x329424483ec8263)) (q (w 0x12ba098c1310052 0x225a12fc9cd1946 0x162c475439798e2 0x1f466444439936) (w 0x23b42c788f088f3 0x140e5da88ee896b 0x237229ec55310cd 0x151646d88d50e72)))) (q (q (q (w 0x15322cdcabb118d 0x273a2e1cbf314ca 0x11541fd45dd8906 0x178621985828bbf) (w 0x7b2320ca370da9 0x2241c24657812e 0xb445d6465b810e 0xeee1dd8b828d53)) (q (w 0x104a358c41f0dad 0x107c16e441380fe 0xc86326832085bb 0xdc220fc2c51869) (w 0x9f4617437189a2 0x110e28784428c9b 0x2f522c9c5bb0b25 0x138448a46b38ca2))) (q (q (w 0xc76008831c8da7 0x2f2a36bc2891595 0x91436e44e189c2 0x1b6e5c58a46848b) (w 0x28aa117c089045d 0x2f3424446dd8022 0x110e2e384428dcb 0x912243c2bd090d)) (q (w 0x5fc49940f781ee 0x11dc53a42458aca 0x1ce61cb88948dcf 0x30a23a4c0f10239) (w 0x8f40dd47678592 0x24aa3bac1e703c6 0x18a431283450b12 0x164c20b854e8f07)))))) (q (q (q (q (q (w 0x9e22c9c5bb03fa 0x1ec26a8201082e 0x2d52100c0f90d22 0x80213cc59301f6) (w 0xf6427c436d86da 0x164e2cd88be89f3 0x9e40078c810401 0xf5621c83d48403)) (q (w 0x21a22cdc2270685 0x323c32f453d8a7a 0xfe421a847c8cbf 0x155c433447d87f6) (w 0x90e12182f48f1f 0x99c3d1c1a703c9 0x1f5440886888f4f 0x16c2c346898f22))) (q (q (w 0x2f3c43547db80ba 0x21ea405c86510da 0xe020aec88302ba 0x2b74450480d8242) (w 0x20cc2208836901f 0x1ce639c888e9123 0x160247ac46f09c5 0x1d5c314458183fa)) (q (w 0x23f627b85388eaf 0x1c02480c8911071 0x146c17882f7043e 0x1c062c688c08a37) (w 0x2a0a48ac1f305e9 0x15d42a4491b80ba 0x1c04461491f83ee 0x123e055848e8e03)))) (q (q (q (w 0x42494caed095d 0x2ee249ac4d309aa 0x2cac23e49558aa2 0x14860d4852092df) (w 0xe824c0cc310911 0x205a130c31b04c2 0x2a2c1c6431b8c7e 0x21ac59e88528c7f)) (q (w 0x96012861a931b 0x264e432830311c5 0x3c0fc8c8105e1 0x27163218376936b) (w 0x273e44c82b910b9 0x333237fc5790dfd 0x12bc20780ed14d2 0x1da4e9c9cd0956))) (q (q (w 0x106c6038091136a 0x134c1ff820b12e6 0x301a4edc57f09aa 0xffc4fbc61d12e6) (w 0x28dc27a49db93b6 0x23cc304873d12f2 0x18044ed8c850c06 0x26d4105807693b7)) (q (w 0xffc26984d51812 0x284e4b983fe9413 0x302450480fb05e5 0x32cc1b589db1426) (w 0x276c49a86f893b7 0x1b9637284d509a6 0x142a49acc5511c5 0x142e39e817512f2))))) (q (q (q (q (w 0x223a4edcb951369 0xc0c44949939326 0x2472504c8ed10d2 0x23cc30e86090aa2) (w 0xf044b989c5180e 0xffc24482eb0c06 0x2a1c28581b8923b 0x20c2175cc8505d6)) (q (w 0x15fc01b82eb14ea 0x11543018601123a 0xf4451a81f300fe 0xffc24483c118f2) (w 0x32cc37284ab176e 0xf4616889a085d7 0xbae24482eb1799 0x4440ac80d50919))) (q (q (w 0x138c27283fb0c92 0xdc03e846b08aa 0x12ac2bf8489146a 0xbac26584af06f2) (w 0x105c66d411187fe 0x17402d876b0b0e 0x1dc0f881cc82b3 0x1ec13c80fc839b)) (q (w 0x123e247883085d7 0x8a285c98911c5 0xdc318896f19a2 0x134c56289110c2e) (w 0x4441e4860109aa 0x1b96244883107fe 0x80626982010e65 0x77438882b51355)))) (q (q (q (w 0x235400781a11772 0x154411282210e66 0x134c01b83f10a5a 0xf041e4860109aa) (w 0x12241e68ac500c2 0x2ee449a43f187fe 0x154439e897912ae 0x3c3018ca9150e)) (q (w 0x24764b78023007a 0xf34562806107e2 0x1b9410084d509a6 0xf041ff83c90c02) (w 0x80641881110912 0x3f603086ff01f9 0x44407e8ac51251 0x12bc24483ff079a))) (q (q (w 0x18b466640fd8402 0x12bc07e80ed1222 0xf341e4811106ee 0x3f61ff84890402) (w 0x24721bbc2790df1 0xf0408883770262 0x3f410086010792 0x12241e68ac500c2)) (q (w 0x2b0a1bbc83107fe 0xc0c4f243f192aa 0x215c284838d1782 0x25e45428a3909de) (w 0x24d45568a870e7a 0xf4543873d12ae 0x4c609883c112de 0x4c2316c793095d))))))) (q (q (q (q (q (q (w 0x3f41b682010c02 0xffc24483770c06 0x80454088310222 0x3f641883330222) (w 0x12ba098c03d0fed 0x18bc19b40f781ee 0x56c1d389fa8403 0x2e4c4cf81cd054e)) (q (w 0x8940ac862f0c72 0x180c2c38221044e 0x134c2dd807719a2 0xf3407e820109aa) (w 0x4441ff84890792 0xffc24483c914e6 0x24420adc4d509a6 0xcd4199815f0e92))) (q (q (w 0x57e05883730ab6 0x736113822513f9 0x12a407880611402 0x180c19987c70142) (w 0x56c058800d0b76 0xf3408884d309aa 0x3c607e83ff0912 0xa9c151818505b1)) (q (w 0x244413b80b90c06 0x27142ad8335133e 0x89409c84ae82b7 0x16ec03b8cd10b0e) (w 0x56c540807b04f2 0x4441ff83c9079a 0xf245408a728273 0x3c409c83ff0222)))) (q (q (q (w 0x20c20adc48901fa 0x7d40c381b913ce 0x4e40ad80750c5a 0x3f41e683c90222) (w 0xffc24480f10c02 0x4c12f815e8273 0x3dc0e6858682b7 0x4e408880f102b6)) (q (w 0xffc24483cd01fa 0x16ec0ac82ea81e3 0x26bc5d240f780f6 0x2cb43a186f113de) (w 0x1b742778711167a 0xc7401186011756 0x2b6c55f8bb3001e 0x93c2e6887e81fb))) (q (q (w 0xfc42c485410452 0x25e44ab8a1f126a 0x1824169873d0e86 0x180c57888f301ba) (w 0x4d40ed84ab091a 0x192419d84e508c6 0xdb4257812d09ce 0x132c1bc8111121e)) (q (w 0x180427283ef01e2 0xf0407e8075025a 0x243c4e680f70912 0x132c25783ff06f2) (w 0x209207bc11101e2 0x3dc4cf80fd8c06 0x3c426584af0d8e 0x3de13383d281e3))))) (q (q (q (q (w 0x202088c73d1551 0x6842f882d307de 0x146c01b8263035a 0x7e42cd83431662) (w 0xc6c1b589b501e6 0x3c42d984d509a6 0x1dc55a8cd307fe 0x122461883ff0792)) (q (w 0x1c1c66940379062 0xd8401985ef0b0a 0xdc300864704d2 0x2ad41ff83cd0636) (w 0xda407885b30912 0x1eac01bc4d509a6 0x1dc4ed8764825b 0x13541ff83cd0792))) (q (q (w 0xda4096803709a6 0x246a01bc4d509a6 0x106c23984330e6e 0x3ec048836b05e6) (w 0x54078831b07fe 0x4b624780368123 0x3409680910ec9 0xde26984d5006e)) (q (w 0x782019c5230065 0xda048c1a9007a 0x182201bc831133e 0xf444088f318d2) (w 0x1804236883107f6 0xcc2558a3508aa 0x12241e080f10636 0x4b601b860307fe)))) (q (q (q (w 0x26c42f6826f0b09 0x191c4e48a3508da 0x12241e6812d0956 0xffc07880330636) (w 0xe8a019ccb3006e 0x1da01bc3a701ae 0x20c41998ac513e2 0x12241e484d50066)) (q (w 0x1be2096c0f107fe 0x12241e484d509a6 0x2a22096c12d07fe 0x12bc019827900f6) (w 0x274c1b44139825a 0x4e409680f10b4a 0x3c431b8033121e 0x149c290403387fe))) (q (q (w 0x89c08c834081e3 0xe8c1d48c090656 0x4e610b8202825b 0xb9a0acc6470c65) (w 0x21d20adc0e902ca 0x19fa019c6030066 0x2e1a0afc55d0abe 0x193c18041879492)) (q (w 0x6e62c68a9a8343 0x736437881b10ad 0x76e445881b10c1 0x1b5433f84850e05) (w 0x272c170828f062a 0x27744ab84f1137e 0x7e64bc87ef02ee 0x11f41f38015019d)))))) (q (q (q (q (q (w 0x6ec03f824914ba 0x119c1fd42018562 0x8040d4851f1582 0x52c1cf80db007a) (w 0xa8c177803d02ae 0xb4415281cb030a 0x29c20e5c2d114e2 0xa8c0e581e50736)) (q (w 0x78a0e5c2d1007a 0x33c100c1850346 0xcac07280608407 0xfec1fc8151086a) (w 0x396168803d14e2 0x9940f289830741 0x6ea10bc07f00f6 0x85c0f283a1055a))) (q (q (w 0x6a413281e4842f 0xcac0ea80608493 0xfec1fc843504bf 0x1d453883e10166) (w 0x2f24061813b0296 0x30e29382d1007a 0x3940548605019d 0x9240618abf07c6)) (q (w 0x30e168803d0a4e 0xcac030826b042d 0x1e8a072c09b078e 0xf7c55f80cf04ca) (w 0x80c04d80e507f2 0xf405480b301a2 0x3960e580c305a2 0x62403084711179)))) (q (q (q (w 0xf403e87f70eea 0x2cc3ff80c3018e 0xb44072814b14e2 0x72c00b8bb08397) (w 0x39403e814b0ffe 0x22f2072c0c3007a 0x4ec12f813d0e5e 0xb440a58a710166)) (q (w 0xa601980288397 0xf40e58a550101 0x29c20e5c99f05a2 0x80e4cf82d114aa) (w 0x2f40eb82af0741 0x180c2c940bd865e 0x34405e85290186 0x3144cf82030166))) (q (q (w 0x2f616880e50396 0x22f2061c15114e1 0x2f406d80b7135e 0x136205ec03d05a2) (w 0x124a062c4d70066 0x6fc0c040d1879a 0x24cc2e581630412 0x5f42b08b1881cb)) (q (w 0x1c62b1807082a3 0x23e20c0cbff00c1 0x155c46641cb879a 0x1edc47841d791a2) (w 0x8263ef88808407 0x2cda0ecc1d910dd 0x10e44a842179632 0x9c02181dc8493))))) (q (q (q (q (w 0x16c0fb8bf4804f 0x11dc29183fa8087 0xe4011847b0e66 0x97e0078011001a) (w 0x8c1fd84770e65 0x3c008800d0072 0x5f4663426388f6 0x11ec29489c70576)) (q (w 0x2eac1e0899f15b6 0x11dc1fa4277965a 0xe4011827708f6 0x1ccc0078011001a) (w 0x98c008800f001a 0x44006874104be 0x2d1406e425f801e 0x340118abf165a))) (q (q (w 0x98e15a800f0022 0x2cb406d80b70e81 0x98c5d282b915b6 0x340118abf056a) (w 0x160a131c00f0022 0x7741e68911044a 0x95437884890c3a 0xe0c17c8735049e)) (q (w 0x1d143398381184a 0x2dc1a28adb0c12 0x36c159814302a6 0x8c55f8ac101ba) (w 0x11ec131825f0032 0x4400687410e66 0x2eaa00ccb2d001e 0xfe41e089410c0a)))) (q (q (q (w 0x1cf44bc817d1926 0xb0c4e38adb0c12 0xe401180190592 0x3423d826304be) (w 0x2e94596800f0022 0xb1c3f940198fe6 0x2cb400c815701ba 0x440118abf0e66)) (q (w 0x1e1a006c00f001a 0x89c5bf400f88e2 0x54c06c4011936e 0x5f410b4019816a) (w 0x19b438987ea8047 0x85e2928b7c8073 0x97e1388529149d 0x98e23b852907f5))) (q (q (w 0x1b5213bc2b90419 0x144a13cc177090a 0x1994550868b0b3e 0xa9e2fd827f0502) (w 0x2e72156c5531165 0x32157c3251816 0x1d603c807700ea 0x122424684390b81)) (q (w 0x1e6168895e80ef 0x8e631282390c51 0x2ddc149810b0d29 0x1d6a158c177000a) (w 0xf413142d395ee 0x85610a827484c7 0xe941d485d91419 0x193c4a883a485b3)))))))) (q (q (q (q (q (q (w 0x16bc2d6800c85d7 0xc065f48bea85df 0xc6e6048357074d 0x17d418ec4771171) (w 0x13b2199c5250b46 0x52653485e50292 0x168c0a4831d0bd9 0x17b20a4c3330a4a)) (q (w 0x20ea19bc57308ea 0x11bc276834382a6 0xcdc0308149001a 0x168c199826d04ce) (w 0x115c27241498a4a 0x99c00685a30a8e 0x85e18082168667 0x2fa41dd83f71171))) (q (q (w 0x151c10b81cf0a3e 0x168c02e833300fa 0x2a7a0e7c26d0a4a 0x18410bc5470862) (w 0x73e13685a3039e 0x18210bc5a3042d 0x9b40e782170686 0x20ea0e7c5eb0bc6)) (q (w 0x17c453488c7158a 0x5240e785250b46 0x3b42594149863a 0x73e217854681db) (w 0x12420a4c14911b9 0xcac0c042178872 0xc060d882cb0fc6 0xbc218ec3570019)))) (q (q (q (w 0x154c591433386ae 0x4be09784e4866f 0x6bc60685b70499 0xf241f941af801a) (w 0x194428c424d87c2 0x346068832a8687 0x22f41b4cc49016e 0xd34313436b915e)) (q (w 0x7fc17a434d8b3e 0x2be057807486db 0xdea1b9c58f1709 0x4de17a82f1026e) (w 0x22d445b84411161 0x9142b280e486ef 0xde61b28b5881cb 0x10621bdc13f0019))) (q (q (w 0xe7e2a4854f0866 0xf0e33083c30cf9 0xf4e2c889a90b91 0xfbe2d385a90019) (w 0x1754276813309c5 0x1aec3f341338bae 0xffe1648c2687e3 0x10be22d813d0019)) (q (w 0x9d2219c4d10019 0x10d61d283ab047e 0xa8a219c4cf0865 0x187a22bc0b30586) (w 0x9a4619447b8c9e 0x55c5c68c18891f 0x123c2b3800d018e 0x2102249c82102ae))))) (q (q (q (q (w 0xd7c1a9885501c2 0x163c525884e8953 0x1814429884d0b02 0x21440708841063e) (w 0x215218fc2f90952 0x9d45a5831f0c06 0xea41d2824f043e 0x55c41e84930952)) (q (w 0x1bcc13a421f9042 0x213213ac3a1067a 0x214442a86050882 0x193c328864910a6) (w 0x2a2c54282b5043e 0x155c427421f9096 0x9a41b083a8863f 0x1b426182dc867b))) (q (q (w 0x11140f586b90dc6 0x27408982ae8927 0x2761928b5b05ea 0xabe44b827d10d9) (w 0x222a050c0a100e9 0x1232254c89d068e 0x20ea265c61b1466 0x5443a844d39202)) (q (w 0x54615b8909061a 0x46c111829f0671 0x135656a850c853f 0x28d4226803d0bbd) (w 0x2b3446e44d79616 0x1ac2d044d991aa 0x2dc3e5406b80d2 0x146e56280608a33)))) (q (q (q (w 0xb4e23f82d316c5 0xeac1d2823f1835 0xf9e00b83e68a3f 0x321a290c45109cd) (w 0x23ea2a0c62519ba 0x4c067455d807a 0x32e00980ca819f 0x3fa009c01301fd)) (q (w 0x25403a4015802a 0x3ee07d8074812b 0x1d2054c0a900e9 0x29c03a40ab8156) (w 0x3d607a8074814f 0x1d2077c0ef00e9 0xa2431f40758162 0x3fe27783d28163))) (q (q (w 0x29f2028c05101c9 0x162c47e40e58c92 0x14140bb83c287a7 0x189a1e1c6630a0e) (w 0x25d22b3c5970692 0x5fc58b45858696 0x2c122c8c5650612 0x4241f8459b8ad2)) (q (w 0x16a625e8b8e87e3 0x28ea0c6cc650319 0xb1c1d445ad8a52 0x92430b45af82ae) (w 0x258a124c4890c36 0x194403c44c5898a 0xa3c30745c982ae 0x255c36a8961051f)))))) (q (q (q (q (q (w 0x23a2eac4ef12f2 0x149c014408f8986 0x26442ce8b568baf 0x177e39b84328bb3) (w 0x522f1c6491379 0x4a04fc09f026a 0x18f204fc09f026a 0x9bc03041358866)) (q (w 0xcac1d283a302aa 0x155c41a45eb8ca2 0x228a317c8390c5b 0x18ce18f8557057a) (w 0x18cc42982bd114d 0x18cc53e836a8c67 0x321445b846d0c5e 0xd6c1ae800c86d7))) (q (q (w 0x17cc239832a8c6f 0x6b411e874f006e 0x18dc1598b471766 0x5b428c88c4806f) (w 0xacc01b807b036a 0x236a01bc6370c0a 0x31c5d9848f02ae 0x154445b836b006e)) (q (w 0x321415a862f0c66 0xdc32888da806f 0xde1048633190a 0x214c01b82bb10d5) (w 0x5b62ab88b2806f 0xdc18f82bb0f1d 0x20442cd88de835b 0x91a0dac5570ada)))) (q (q (q (w 0x6b401b862f133e 0x155c2b68688806f 0x3413485ee835b 0xd8c60f423d85de) (w 0xbbc5b2823c863f 0x155c46f423d8ca2 0x11b623683fa86d7 0xbca18fc4d1063d)) (q (w 0xdc304447381d6 0x182c3028208891f 0x11dc29785ee8aaf 0x822317c7370b66) (w 0x9c403c82730c6e 0x15443cf865102ae 0x4f400c42738c16 0x9bc1348061001a))) (q (q (w 0x11bc29780410bde 0x13b4328847508ee 0x9cc01b897b0b12 0x12f4123860b0406) (w 0x1e7c2ab865102ae 0x1e4317426f8aa2 0x9bc219826906c2 0x1e7c32885570aa2)) (q (w 0x1e7c328876f02ae 0x9ce2ab836a84df 0x17da1b5c4b914c5 0x269c0da45f788ee) (w 0x155c51b82731286 0x1e7c637816c836b 0x194413885f68c67 0x18e63a6800c8bef))))) (q (q (q (w 0x34030845b0f0d 0x91c2768cd902aa 0x162463d892304d2 0x18cc25e82030c4a) (w 0x1cec4a4826f007e 0x182c2fb80370c12 0x1e7c328816d08ee 0x5b423b85df0aa2)) (q (w 0x9443cf85510c66 0x116e05580da84df 0x20322efc2c3165d 0x8dc28846338696) (w 0x267c3c742378a2a 0xa7430482b90c5a 0xd406d451584de 0x1b9c1fe83b90152))) (q (q (w 0x36e01e820108ee 0xad415c82090f1e 0x9bc14e879f0c16 0x145412343b982da) (w 0x182c16482088a2b 0x1a1c02683f08413 0x196c13b834b035a 0x1e7c2e3830d1376)) (q (w 0x255c4b889a70ad6 0x2a443a286730e7a 0x28dc13985d91286 0xa743a189210aae) (w 0x145439d894904de 0x35b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,15089733908562725355524),(6,13825851550),(7,8301994212603360493704),(8,140204712927405),(9,981874339568910491),(10,981891931754954907),(12,8301994186211859808392),(13,2162697),(17,4612172440176251281449),(18,140754468511931),(19,594269254085536595229594140808),(20,15638249691),(21,13423018121),(25,2089179),(26,873798943896707223),(27,1135035760232996921),(28,4077254595697632827685315170549852),(29,184723389923404),(31,11275534473),(32,13423149193),(33,1139541563380555949),(40,61151708623732728287013357033615392772),(41,15089778950057228369924),(42,1153061708313116735),(43,572011034853228594),(44,140754468872427),(48,13691617436),(53,13503521126143666995231),(54,14942214005766452543494),(55,70124486750212318741995656),(56,14315182367881767813124),(57,25233465385),(58,959373385405841557),(59,130306423488667),(60,77380144655278988214927513),(64,6789221562228831101064),(65,70126220757666046120501384),(66,1333096278779002897),(69,14462675240287337824262),(70,1878102211830980715),(71,1720444882751332383),(72,574474001110883039772300050585),(73,11216124833512066236456),(74,13020446739),(77,106663500767381),(78,9335034388832285180068),(79,119857237680279),(80,873787398487720084),(82,151734483853330),(83,873787398689071253),(84,873797844385079445),(85,959373384130699413),(86,12212032834112997130280),(87,959373384130732181),(88,7084306362030772076564),(93,77380144799411770624581785),(94,905329640121639065),(95,116561186087081),(97,60755643707602818621972628),(98,123160269275294),(100,13135135721761327120452),(101,100066498117783),(102,100066162573463),(103,100066498166935),(104,7859218305040927596692),(105,1085496717511090332),(109,4888635186667774761822311968743577),(112,1080956278068961333),(113,15121510078609214046209153087049875460),(114,1148541613997826201),(118,120410080534685),(119,873801142919995547),(120,8781690621113876734121),(122,873801142920011931),(123,72846562137745039782396073),(125,986394983572717723),(126,2089112),(127,13578415989046484197455),(136,228711304954024),(144,210015244001311),(145,129758144454851),(147,1914091971288031279),(148,14094852773211150008351),(150,633901471185425953764293410992),(151,1013431975908991127),(152,70126183976784384207691929),(153,1085498917474017439),(154,9445881514501254660270),(155,76773873942032803559751850),(156,1053937981793280162),(162,158331889238044),(164,9372031486162768306302),(168,563012080190791721),(172,9408924974309583626430),(173,427441509965115563361383630296997228150802),(174,1144052859925217462),(175,119688268318817900818464772),(177,195720317820963),(180,38387453497865138430500917),(182,128656283246701),(184,76473265913203121821540508),(189,1603340847884378153),(192,7527118359970660556956),(195,117105572536376),(197,1387177408666705961),(198,9372085532107411816652),(199,2089184),(200,98967590576290),(201,98967590600869),(206,1324083581899038754),(207,1324114368627269666),(208,1139534415481446593),(214,70726846483460409509978152),(215,71032915225967506482290846),(216,15906545869),(217,116560313516069),(218,69293758047193129788028628105863348252),(219,1035927981128999074),(220,1630372891680661578),(221,1035927981531652258),(224,563006582632587305),(226,6166585413865649138679527527186440),(227,1720571878760570927),(228,1333096279584350225),(229,959379434062127257),(230,14020363265617588887660),(231,1071986469458550989),(232,13909408017268712341533),(233,1013431975908974745),(234,58337681405931763935813792),(235,1135035763588440154),(236,1144019870952112191),(237,114855996481574404088496218),(246,6369414459848786694579663816376346),(252,126035128862757817111592964),(256,70124486763725866201800840),(257,1144052859521712237),(259,1342130966160039973),(260,8633909485346134925421),(261,14295834819),(262,69787045954232404243156014271750520836),(266,1080961229026320552),(267,130306423758996),(271,98967321255976),(276,71335294173751263377039523),(279,118488824206697214043758598),(280,1035933479491911737),(282,115463336817676664395079716),(283,1612345298024710191),(284,210015244501039),(286,72846488539946320928448670),(289,103366643802266),(290,1603343596663513133),(291,128657088553069),(292,140754468643009),(294,8560329698827103183043),(296,128657893859437),(299,11215908654132681343016),(300,11216124826914795126824),(301,11216124835161333678124),(302,11216124835161333661736),(303,8892402623947866644649),(304,58337681401428164442693792),(305,8892344063958369771673),(311,128655813484653),(313,128651249950822),(314,594269556538388465365521072288),(315,8518926508085010283586728897855492),(316,8458747758735979285422374134005764),(317,195724143591492),(323,126455917600820),(327,14020088505349865627685),(334,1053947874310463552),(335,864795044787560597),(339,3992006271094770016178314993566865554625576964),(342,128656283148397),(343,1144016572014116915),(344,6247170341737602923058332694609924),(361,572013783632298034),(364,5192920838652308857113610638590107),(366,1486240109874995269),(368,195719647174733),(372,1603343596931948585),(373,76472860044298904206246048),(374,77378779596215884910551200),(375,132507192058014),(383,1720444884228071486),(384,1067470222628659369),(386,7646782895129759473395760938139652),(391,208915598417965),(393,1711436585461260333),(395,23958396981),(397,77378779596215884910428319),(398,927847638929727662),(399,9408924972110761697439),(400,139104395731117),(405,112163139592373),(409,869298094726267039),(410,139101912670389),(411,508967238213697592),(413,1135012671898730676),(414,77380661380287484470354080),(415,9445602264932790018197),(417,8892344075503913148573),(422,1720444883556589615),(424,7822356346489550700713),(436,959377234502000793),(437,1711436583984865309),(438,1058449279075770522),(440,9408852888124015198361),(441,1720444884228038747),(442,1144019871287689398),(443,1135039062929375359),(444,1058448729051619482),(445,122609372487854),(453,9445746390017611653309),(454,270246767524986900),(455,9445818463005819003055),(456,14020480364701767532603),(459,9372026955617991974970),(463,8781708644858772078762),(472,1139543211977195721),(474,1878046129221296178),(476,579426064384891642772275961913),(477,119860593516741),(481,65305546098163960627262069445190795268),(482,178125984538690),(487,112163609419970),(488,7416460405278793474198),(489,13355951675504417628202),(490,130306356609221),(493,1612358492500017231),(494,846849518089057874795672649750),(498,126457663258823),(499,126457663250595),(500,13208922725547714158630),(502,2089172),(503,132507192090782),(511,7010586999661312336025),(515,139103993036956),(517,55617340003330373889319048),(521,932356736383549611),(527,9445602261084432310432),(529,7343049350197241128486661276581930),(535,122608902586519),(537,140202833862830),(538,633897842784581568847280406688),(541,9408924951216685138086),(542,117111680049324),(544,69827377897575),(545,1144042955796766823),(548,17114824828),(549,1657386792527847503),(551,1044948926493917320),(555,846777347407585433),(557,64382458059931005006037128),(560,115459500160689885913268276),(562,4169459615448154292292),(566,8892375592454497812616),(569,855787295844065437),(572,1144046262788341919),(573,1139540463197888700),(574,72544109475047531433476232),(578,14647124667723489001476),(579,508967238280683561),(583,1693492014061256813),(585,172879228499638258845803380607088704225286),(592,1603398571909218325),(594,3858156880637391879129872562009310750438457350),(596,8043645209528924586047),(598,959372836052836505),(600,139103993340097),(602,9372081028500267327591),(610,210015244656719),(613,140754468872405),(617,1144052859925217432),(618,563009331613106212),(619,8634121173223272161433),(620,1144042963649429615),(624,596759038692803510105420464289),(634,195727364816994),(636,196819964190787),(637,1612349146650714147),(641,9372026955621683495024),(645,13209003790334295916614),(650,206723890520173),(652,959367338091905177),(653,117111679975577),(655,633897842784581568847011946656),(656,1153045213692420256),(664,927846539149631651),(670,1080992565509857332),(671,105563922063512),(672,115461271246285946663985246),(674,1144052859925217504),(677,8670888555083097137327),(683,128658363621485),(684,14094177265709348806766),(685,139104060276917),(686,7416415369282519769238),(691,1720444884227727407),(692,229256563843149),(703,138554573168874),(704,1071985916682657967),(706,210015244263455),(712,107605761648993897411944493),(713,1144052859925217492),(717,38094646352575030115476774174121510233378448785412),(724,1153054010859135071),(726,77380661380295731948413097),(727,77379554359468630448930969),(735,1144046262788374758),(736,112161730027669),(737,1062978718233215141),(740,8892344059559786389657),(746,126035128889809657284673589),(747,128107803123881),(748,14094924830806597451855),(750,1751945887061426180),(751,959370087005331609),(752,1080994218401947820),(753,77077322904561674620371104),(757,72846082585455016682127541),(763,8892393616748611903657),(767,231453774987314),(780,1153060608599883932),(789,107605761446326966176481300),(790,128653062021229),(791,42540468476324673154306178037971280040),(793,115464222261397151128420383),(795,113262651236535),(796,77379554490082916790968494),(800,1878129702909657138),(806,11585118260682169860122),(810,6973698017312745242760),(811,52178243255081260601996605983754985491),(812,628929761648980615731752640532),(813,1441187618913452049),(814,14351864145614343290884),(815,572015983460925502),(818,14647012050793696116740),(819,14942159955973048942596),(820,14794631044877875544068),(821,15089787958356128956422),(823,139104395993269),(824,2433080),(825,3547457),(826,229253677752355),(828,1878059875398467634),(829,14315015698961427202052),(830,14499483139698522718212),(831,14610163604140780027908),(832,14905230448926430347282),(833,14942204997467551956996),(834,14646976031894496624658),(835,14351918195407746891782),(837,14610172612439680614406),(838,193137991266184144307630505990),(839,486442641329258546),(840,1058450378587398298),(841,2367765),(844,3186971),(845,14499546182396724600850),(848,14314907612571175788578),(849,864793395117137981),(850,208915598319661),(851,139652272398462),(852,70125113998057619821199513),(853,3252519),(855,3449129),(856,1486237360290619461),(857,76473450493255292561400001),(858,3219755),(864,3514711),(865,1080967826297438376),(866,3416379),(868,2531384),(869,3449141),(871,3383611),(872,3416411),(873,72846451614928575923609761),(874,229254751731762),(875,1080933733517140009),(876,3219787),(877,1603459595475976228),(880,140204713058540),(884,3252549),(886,3252551),(887,3187019),(893,3383639),(896,1080992567657488495),(897,28110846062271158846357508),(899,1067459227311104173),(900,14094393464882962882654),(902,8301940162808614428822),(903,122608030015637),(904,3481957),(907,197370860912702),(908,4685968447310783823923),(910,3416427),(913,14094393464882962882622),(915,1058450378654703779),(918,1720444883825385566),(919,1013431975708008608),(920,227055728476210),(923,9408924974858399916207),(924,9372081028507381481530),(927,68727060791352),(931,130857655943341),(938,918840439406518426),(939,4686036004055584063548),(943,11476992165),(945,98966247514153),(947,7010587002960048496790),(949,9298240007917838893258),(951,1153045214564720793),(953,11585118262331840045098),(955,1053968771675201647),(957,1085491218744877209),(958,53175285961242823747539360430483111965),(959,195727364816999),(961,14094370921041806483550),(965,25233367081),(967,1053941277240696884),(971,1720444884227596335),(973,6490940583621243767063377816780832),(975,131957099831405),(978,195720318378052),(979,72846340749794557503545480),(983,14094267341000699535470),(985,14094393464879741657182),(989,14094177265709348806750),(991,1612358492768493606),(993,126458804101314),(999,1085498367852232860),(1001,8892402629444485013660),(1003,92369177813049),(1005,138554573168797),(1007,128655075287149),(1009,959372835851509917),(1011,6491123774564741343056225133461536),(1015,195721459228708),(1019,8560325192478562525320),(1021,15385070979222629425188),(1025,108207716346633456886612006),(1027,1071986469458370723),(1029,9372081028507381432372),(1031,8855473088856520106048),(1033,139104060137653),(1035,1153060609002791125),(1037,1711436585125765173),(1039,1603350194001715241),(1096,1080990364607701117),(1145,105565331554361),(1146,1153054010859307215),(1147,869298094726373546),(1151,102815746965567),(1153,14462598659850004201478),(1154,255037108223340089959562477572),(1155,1711436585125814325),(1157,1148524020402397338),(1158,8892344075503443386521),(1160,139104127639708),(1161,21103076649220553042591711637287256068),(1162,846779545894019226),(1163,224305472905282),(1164,1071985916615409820),(1167,1085498367852109997),(1168,3481959),(1170,3088741),(1171,1085491219013312672),(1173,1071985916682657955),(1174,1860040527677186101),(1175,1630371791967707210),(1176,1630365194897940522),(1177,195720318345252),(1179,11363757331797856657444),(1180,4685981958111276711986),(1181,1387139475112869893),(1182,140204713017537),(1183,3088681),(1184,195719982514212),(1186,1878060973500547109),(1187,60480052199462),(1188,3383679),(1189,207266465431614),(1190,572019281995743288),(1191,252230719546621972),(1192,139101912703165),(1193,72846082535912671397879968),(1195,3416445),(1196,14295867587),(1197,3481897),(1198,129207717552335),(1200,1603350194404778020),(1202,1612358492499599401),(1203,3448888),(1204,1720444884227678255),(1205,56629546909734),(1206,3137592),(1207,594281345041031373929825476744),(1208,3449209),(1209,14295867593),(1211,139104396091548),(1212,3416421),(1213,69826371108920),(1214,122604070223928),(1215,3416373),(1216,128657559036058),(1218,1612358493171146790),(1219,196819494158374),(1220,196819964190790),(1221,1612358493171146822),(1222,9297969753449839820898),(1223,11584848046354197815322),(1224,1720444883556876367),(1225,9298194943330571042877),(1226,23892639749),(1227,11585118262331840045082),(1228,77380144655278989020307616),(1229,208915598811196),(1230,1878069771674067003),(1231,14295670937),(1233,3407928),(1234,131400163115064),(1238,846777347407642777),(1239,8301904120816382165128),(1241,16980517057),(1243,140204712927420),(1244,139100771754093),(1245,1711436584052072501),(1248,945863568387721800245870182461),(1249,1387144423317872676),(1252,131407344656581),(1253,208915598762044),(1255,109964049154105),(1256,1044957722989633672),(1258,1035896640953155644),(1259,11363487112521276825641),(1260,486442641329111076),(1263,59380205027364),(1264,16980475965),(1265,1720444884228071518),(1266,1135006073419169829),(1268,936859232539041861),(1269,1603398572244901929),(1270,11363464596172608708628),(1271,25233465397),(1273,3449191),(1274,3137895),(1275,1139540462392647867),(1276,1603340847884443689),(1279,1612350796187099206),(1281,68727060570165),(1282,68725651243064),(1283,68726725247032),(1284,9298239979326844829757),(1285,7859141737248246145160),(1287,846777347407683748),(1288,810737553594581141),(1290,77379554359467530467483801),(1291,14295793685),(1292,1711436585461702748),(1293,9445746390017544257688),(1294,1720444884026400827),(1295,3481969),(1296,1711436585125814331),(1297,4685981961960171487302),(1298,14295670941),(1299,1657393389933281360),(1300,3449189),(1302,13577312604387119996969),(1304,202317723713553),(1306,128656686538949),(1307,15705358435),(1308,102266796671027),(1309,77380661380308926557708457),(1310,8855473088856519991360),(1311,572008833883742249),(1312,131957302050973),(1316,1744965),(1318,196819964190758),(1319,72846562326919315621159088),(1320,139653010899039),(1321,128657088454765),(1323,8892393622247377756318),(1324,77379554359468630784475293),(1325,140754468479163),(1327,1711436585461702716),(1328,11363613216609780801565),(1331,1058450378654703789),(1332,132507057873052),(1333,122608164495519),(1334,1144019870549000249),(1336,7416419872882147139732),(1339,1062978720179642575),(1340,13577312605488510902349),(1342,1153045213625196697),(1344,129207516225743),(1346,100067639099449),(1349,105565197238329),(1351,15436775523),(1354,1878054926186668085),(1356,91816603738168),(1358,572019282264440900),(1361,1878059874593038386),(1362,569483248557709473859642834972),(1363,1720444882952609823),(1365,2515296122368746694291070814126084),(1369,1603340845535633449),(1370,128657827389637),(1372,1720444883556851791),(1374,16913326204),(1377,1071986469458256035),(1378,14295474329),(1380,10920972421984172711972),(1384,68723436593193),(1385,14698496159),(1391,208915598368813),(1392,1603350193733214249),(1393,118479416146543790858043398),(1394,130857723322411),(1395,8560194582591139291289),(1396,139104396083425),(1399,1053954476615459010),(1400,98966449619093),(1401,72544109475046431921832072),(1402,1720444882952659003),(1404,1053947873505157184),(1406,229254751805490),(1407,229255087349810),(1408,1459235006060208194),(1409,1711436585461309493),(1411,14462675234789779685392),(1413,13624737989),(1414,14295851208),(1415,210015244632135),(1416,1148521271623344298),(1417,1139539911093215405),(1418,11363640238757300838436),(1421,3023205),(1422,563009331411722281),(1423,8486367067297953923135),(1424,3022904),(1425,508967238280806456),(1426,104466155413658),(1427,1067456478330593434),(1428,231453775061042),(1431,959370087072440473),(1433,824258248953856148),(1436,89464679908407982143356964),(1437,1751954682080706564),(1438,59380205002793),(1439,77379554359468630516039833),(1440,1062978720179380399),(1441,11363487114170745634861),(1443,131405465313438),(1444,139103321989308),(1446,869299194237984938),(1448,14021128846211247677481),(1454,11806208974138999431207),(1455,11363464596172608692259),(1456,68009198652322638539915417),(1457,210015244476478),(1459,8892402629997261094961),(1460,1720444883825385534),(1462,55617081735402543207702664),(1463,1058448727910678691),(1464,1720444882751307807),(1465,1711436583984963613),(1466,1720444884228071515),(1467,1387139475112747028),(1471,140204713017569),(1472,1720444884026400799),(1474,210015244632155),(1475,62129588174904),(1476,11363685296194319745077),(1477,23891640325),(1478,1085491218744877216),(1479,1153054010859307209),(1482,112162871140533),(1484,1062978718233223331),(1485,72845197051658138817970329),(1486,1139515171880214698),(1487,72846562344937564031951017),(1488,869298094457921684),(1489,1819479540909793314),(1492,96717496956336108619628573),(1500,195720318345284),(1503,1080969472074686528),(1506,1004412131129745566),(1508,70126220762172394527023240),(1513,873787398823288983),(1516,14094456515277746765886),(1517,563009331411771448),(1519,8634112153374935605300),(1522,9372026969915737407656),(1525,119860459299015),(1529,129758144315567),(1532,103915929772194),(1536,139104395993275),(1537,64382384290980105672786084),(1539,139101912670395),(1540,112163139592379),(1542,1058459173606678686),(1543,68726724984888),(1547,72846488553457668425375913),(1553,869298094726373530),(1558,1071956778281836653),(1563,1153045213423902880),(1564,8892344075503913148569),(1565,1135019818724311220),(1568,28110846084789156983209988),(1572,959372836119945369),(1573,139104060276923),(1580,846776247090618516),(1581,1711499815500619836),(1583,9298212981914779746415),(1584,869298094457921700),(1587,1612349146919657510),(1589,1062978718233108643),(1590,64382827035356422594650261),(1592,8855274894738653503546),(1597,72846562344933714600403120),(1602,138554573144173),(1605,14295679157),(1612,8707723493685574607012),(1613,1080992568865448047),(1623,8523323606392395554974),(1624,8633941019887630368831),(1625,15034130613),(1626,9298023806541174374463),(1627,13577366650333441122352),(1628,96717496956335008839499805),(1642,779216205366214819),(1644,1085491218744877215),(1647,14020390289414376366172),(1648,116559507365945),(1650,113811936993429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2419981 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7c3ef80db04a1 0x6f40d6878f02da 0x18b20d6c62d0412 0x6b612881ad0772) (w 0xf5c25589c907e5 0x16244bd8511097a 0x75c1c2824f0be2 0xc4430884b90212)) (q (w 0xa741398a370aa2 0x248439e895704de 0x14543a286730e86 0x5b43cf825108ee) (w 0x155c0d6860b006e 0xe0c2c48b668413 0x6d41a581210c4e 0x6b401b82090bb2))) (q (q (w 0x155c51b85510c16 0x1cf4137829d04e6 0x1cec4a487431242 0x11dc28a87450ce6) (w 0x6b60b6879f04a2 0x75c0478b730369 0x25240d680290bb2 0x1d0c39d89571242)) (q (w 0x28dc30585150e7a 0x9bc14e82730aae 0x6d62198b8e835b 0x80c23b86451476) (w 0x5b4294860b035a 0x17ca0ebc2510f3e 0x50c2d98385049e 0xc3427184ed0866)))) (q (q (q (w 0x11dc322899f0f1e 0x5b43cf855104a2 0x19cc01b81ad0406 0xa740eb848f0e8a) (w 0x18b4123860b04de 0x50e4bc84f4806f 0x5b62ca84c112f5 0x6b605280050cad)) (q (w 0x75e197851f0541 0x340ea81a70ca9 0x168c2a442098c6e 0x94625a88e2848f) (w 0x2332139c44311c9 0x136a14ec8cf0b1a 0x321dcc07f00f6 0xd9e178836706ca))) (q (q (w 0x15242a684590831 0xc6e0a7831a87e3 0x5c21f9c4751435 0x123424480b51222) (w 0x123e22088ca82e3 0x25942cf83490e2d 0xfc600b83f0896b 0x46c07684170141)) (q (w 0x2b4c06284aa81db 0x13d62928028818b 0x3228acb410019 0xbf450242ed85da) (w 0x2861df80a085fb 0xed21dfc4b91409 0x18143f843b38766 0x155e2468800876b))))) (q (q (q (q (w 0x13d405581a303bd 0x1adc0f641238246 0x48c40284a3090a 0x140440a86d504e2) (w 0x272c2a880370ac2 0x1b144ab881b0c22 0x1fa440087a10ec2 0x5dc0ba82b50316)) (q (w 0x1fe43f880470532 0x28c14a87e50572 0x25fc181827d0aae 0x167e4ab8b028247) (w 0x1222316c533006d 0x2e2413c463d8776 0xc0c13e82b91386 0x38c173427992fe))) (q (q (w 0xd14572877281c7 0x12140b2864c85cf 0x14d4071463f8946 0x1e2071c6c51546) (w 0x87c43e883506be 0x20d203cc2890576 0x1e6322807902ae 0x56409a86d30679)) (q (w 0x20aa29ac5a50c8a 0x11dc317865585a2 0x4d429a873704d2 0x1b142d282e70c02) (w 0x8f2173c18f0c8a 0x18fc3208525063e 0x12dc25c817f0cfe 0x62c3098937109e)))) (q (q (q (w 0x23343ea879100f2 0xc0c13e82e7006e 0x48c362897f12ae 0x4b203cc18f0066) (w 0x1c0a096c3a31876 0x24ec530821108fe 0x25fc13e82b91386 0x184440d842d0246)) (q (w 0x227211ec9570606 0x8f6019823d08fe 0x16ac45186791141 0x157c07142e78b4a) (w 0x133c31e40e389fe 0x38c45185471136 0x1ef4019889d0daa 0x48c308842d0ef2))) (q (q (w 0x206c2a8823d05ce 0x9f4181818f12ae 0xc7c02a82e2863f 0x38c451854903d2) (w 0x1ef444e86d505ce 0x48c362827d0ef2 0x15440c786450066 0xc0c308881b085a)) (q (w 0x1b5202ac23d12ae 0x25fc13e82b91712 0x8f44ab83031036 0xcf4219405580aa) (w 0x38c31f86d4847b 0x48c362830304fa 0x18b440d40e3885a 0x18b403c42e392ae)))))) (q (q (q (q (q (w 0x255c40d855100aa 0x12e4071815e80ab 0x255c181881b0c22 0x1e544bf89370246) (w 0x255c52f88cf0fb2 0x1e601980550606 0x3409a845309d1 0xb6420f83710866)) (q (w 0x21fc41b835f02ae 0x1e415a82bb10a2 0x182c14482db14be 0x192402a89570606) (w 0x1dbc4124079831e 0x3f2071c6490c06 0xd8413283a902ae 0xaec10f80e30866))) (q (q (w 0x38e3248289056a 0x1a5c14a86c50359 0x298434186b90cd2 0x48c4bf827d1276) (w 0xc0c308881b085a 0x238207ec9570626 0x180407e88cf15fe 0xcc13e807901c6)) (q (w 0x2efa03cc18f00aa 0x2292071c81b0572 0x1c0c2cf87d904f2 0x10b449b82110cfe) (w 0x184453081231036 0x1e4071893b0606 0x25fc13e895700aa 0x3f6103877281c7)))) (q (q (q (w 0x1b1413e863f1289 0x255c18186111036 0x1a5c35c81ac82bf 0x9f435286690d06) (w 0x10b400e81230d8a 0xc0c308810d1036 0x25fc181829912ae 0x255c40d80370a66)) (q (w 0x19442d741ad84fa 0x209213cc27104cb 0x87c43c88710b92 0x1e9a16cc2890576) (w 0x53c2fb800d0056 0x9c431b83a9025a 0x17b42d38036825b 0x19444ab881b0aa2))) (q (q (w 0x29dc01b42e788de 0x19fa18fc5510052 0x20bc0afc4b902be 0x10b4108831f0f52) (w 0x255c181881b0c22 0xb9c0d6801f0246 0x7c091815e85cf 0x8441818611085a)) (q (w 0x57e0d689571036 0x20840af84f5105d 0xc7e4bf818b0f52 0x7b21afc97f0315) (w 0x57c251800305c6 0x1a0c35c86c50e06 0x10b428086d50422 0x255c18186111036))))) (q (q (q (q (w 0x9f409181ad003e 0x2094096821e8007 0x4b63288289056a 0xd7c0968a610005) (w 0xc0c30582db0c22 0xc7c173897f12ae 0x4b62cf88371062 0x1ae424184810ccd)) (q (w 0x272c28081ed0daa 0x84400f86c512ae 0x414326816505c7 0x48c362827d0e06) (w 0x10b40d68211003e 0x255c40d83030c22 0x1f640af859f0fb2 0x49407e42e78b3e))) (q (q (w 0x7b404c80e900d2 0x1a74362827d1396 0x7c34186b90cd2 0xc0c308842d0246) (w 0x6b44ab881b0422 0x9943e682e280d3 0xd140b2827105b2 0xd7c172864d043e)) (q (w 0xb9c001810514c2 0x9f4144881b0c22 0x1b144bf89570606 0x3a6096837d035a) (w 0x265c0b284a300d1 0x18440d686c50ee6 0x56a07ec9570606 0x1ef40af8069000a)))) (q (q (q (w 0x1b5407e834f068e 0x9f433485010d3a 0x84400f81230d8a 0xc0c308842d035a) (w 0x164ab80e91036 0xae40b287bd05c5 0x140828a610c9a 0x6b4362897f04fa)) (q (w 0xc0c07486111036 0x9e441d400592ae 0xb945368883068a 0x18440828a6111ba) (w 0x255c181827d0512 0x1447786c512fe 0xe00180e30b3e 0x2152034c44d0775))) (q (q (w 0x38c00280030316 0x25cc030400392fe 0x38e1358060800b 0x1834188856b0d05) (w 0x12dc34140e98c22 0x1232074c0e90972 0x317c28540fd80ea 0x1e5c12b410591e2)) (q (w 0x200405b87e48247 0x4b633881c8824b 0x216304893f0109 0x1fc20adc30d0cb5) (w 0x20220afc81d0c06 0x4b609687ed0cde 0x20542c78b211461 0x11402483b5154a))))))) (q (q (q (q (q (q (w 0x18c032804700ce 0x26b43f6404582be 0x11e32d815b05f2 0x1fe43fe877b1011) (w 0x19cc0428175008e 0x206430487f10e8a 0x1163f28045025a 0x20043fe80d10bbd)) (q (w 0x1fc43fc87e5024a 0x11415d82bd0fda 0x9ac0d18b6c808b 0xf341e480610136) (w 0x55c06f80b50912 0x1143f4803d0e1a 0x20043fe87f1008f 0x155a024c2b50fca))) (q (q (w 0xae43f68063824a 0x183a024c0490ff2 0x53c17c83ef04de 0x189c1a289990746) (w 0x1cf439d89571292 0x2022032c65104e2 0x11c3fe40498092 0xb1440487e51002)) (q (w 0x1822022c0450fd2 0x86c03b40478092 0x187417882f300cf 0xbec1a288190fea) (w 0x196c1c1815b05f2 0x21c02387450ce6 0x18c3f680490112 0x11640080450ff2)))) (q (q (q (w 0x26da023c0ef00c1 0x1143f84049980e 0x18e1688b9a808b 0x1dba042c58904bd) (w 0x55c3868081027a 0x18a043c03d05a2 0x16c431c406384e2 0x11dc51d843304be)) (q (w 0x270430740898a52 0x1cf439d89571292 0x3be2c58b2281a3 0x7940f381a517f1) (w 0x2f4c1e84125873a 0xd9c09b412d8296 0x18203ec07b00fa 0x7dc07a80eb081a))) (q (q (w 0x267c3d440eb83fe 0x19243b741378f8a 0x12fc3f089ef0f7a 0x1b043a1849d097a) (w 0x1ea44c3871b1242 0x11fc09b87b10f9a 0xb401880290f92 0x1f8209bc50f005e)) (q (w 0x1ec20adc0330882 0x30e44cf87bd0572 0x1d7431284bd0f52 0x11dc4c4896b1242) (w 0x1f8401780310f82 0x57e0ad87d90066 0xf43d8878b0f59 0x24843a187a9133e))))) (q (q (q (q (w 0xc423b87f7130e 0x1f6409b850f005e 0x16643ea895d02b6 0x1f1401987e102be) (w 0x205c3e2415b8f82 0x57e0ad87dd0c96 0x15443d888130f71 0x1ef45dc89ef143a)) (q (w 0x1d7424481a10782 0x24843e289790e86 0x1f642c785170e2a 0x1f84017803102be) (w 0x1f340ad87dd0066 0xbc018898682b7 0x11dc32285ec805f 0x158401b87d90b4a))) (q (q (w 0x2dfc3ee415f8aa2 0x1f843bf855102be 0x25e4360849d097e 0x1f3401787150e36) (w 0xb401887c50f82 0x56c3e4847f026e 0xb430287d0805b 0x4fc26d402d8f6a)) (q (w 0xeac1108434805f 0x55c11e80ba8063 0x267c43a40bb8c92 0x326421984e6826f) (w 0x10d428f8031074a 0xcac23880e48063 0x55c32480bb0062 0x852018c0bd059a)))) (q (q (q (w 0xc445e40bb8476 0x191c19e403186d2 0x56e22f84da81cb 0x19f20afc0450cf5) (w 0x11433f4165808a 0x14e02280528317 0x19a20d0c0450d05 0x11403641ad808a)) (q (w 0x114335406d805a 0xb434341c9805a 0x1143454211808a 0x1144814215805a) (w 0xb432e423b805a 0x9960168664847b 0x199a005c02d0015 0x114381426f805a))) (q (q (w 0x114016891284f3 0xb40228ae285b3 0xb96022890485c7 0x22a173c045160d) (w 0xb4117408b805a 0xc0e0168484845f 0xc7e01680450949 0xc16022802d0609)) (q (w 0x83219ec02d1675 0x2aaa106c045005a 0xb42ee434f808a 0x11401681f886bf) (w 0x114016827683f3 0x11401682a684ef 0xac602282b0854f 0x142038c04500e1)))))) (q (q (q (q (q (w 0x1142494051808a 0xb42cd4369805a 0x1143464371808a 0xb41e1439d805a) (w 0x114620402d808a 0x11602280e88757 0x182074c1b100c1 0x2c94207869101da)) (q (w 0x2602076c0f905e6 0x3b456943b581f2 0x12bc1da813f027a 0xdc30640ed81f2) (w 0xeee0878278876b 0x1e5c2e543c3841e 0x1036230886c87a3 0x2442197c32f1691))) (q (q (w 0x16d42a74435958a 0x11860c28b3288a7 0x2f12242c6ef02bd 0x254423d4493827e) (w 0x5345e980d88947 0x854355819c81b3 0x28b458d8ab2894b 0x11d418d800c89cf)) (q (w 0x4d218dcc7b08de 0x180c43b44f58b02 0x36e29480da89ff 0xff2280c2c914e1) (w 0x792233c3cd08ce 0x116a0f1c1e3043a 0xf240f181a3006a 0xb242338061089e)))) (q (q (q (w 0x31c2ae421d807a 0xa6c58a84a08593 0x1422233c30d08b7 0x5f44a744a19492) (w 0x11b61f1846c8a3f 0x143229ac1a10d7d 0x22f22abc609124a 0x6541f4455f9966)) (q (w 0x89435481dd0a4e 0x2dd43ad89f30c3a 0x235c30d864311ba 0x9ac19888d9080e) (w 0x22bc01e82d10642 0xc86464805b1062 0x29446038af51119 0x15f4370861d11ba))) (q (q (w 0x61c46c433180be 0x22f44b3875b0662 0x61e2af88630572 0x122424683c90155) (w 0x101c488821907e2 0x235a198c05b00be 0x22f44188331030e 0x61e190889f115e)) (q (w 0x34c12385db0fed 0x7d45618617031a 0xcc02d805f1222 0x3144e884aa81a7) (w 0xf2405580d309ae 0x61c2eb8489091a 0x22bc45e8831007a 0x274426b84aa81a7))))) (q (q (q (q (w 0x2b9a0c3c03d089e 0x31420d8a35077a 0x181443c4187830e 0x1aa4076833a831b) (w 0x2ac0c1822914ae 0x15141368575091a 0x157c0628417031a 0x175c0c380d30066)) (q (w 0x22bc45e883100be 0x3144e88a80818b 0x22bc01e85d7030e 0x1512062c05f1062) (w 0x1d1c2298a690b72 0x3b602d81f518d6 0xf2407680ab0919 0x22f2076c03d089e))) (q (q (w 0x14740f04187891a 0x884579847d12de 0x60c635874714d2 0x61a0c6c05b00be) (w 0x34c076818d0156 0x22bc418803d117a 0x3b645788bd0416 0x2fac573806907f5)) (q (w 0x20c4457803d01da 0x1512034c0c500be 0x1a42948527031e 0x592034c0d3115e) (w 0xe435e84b70972 0x27bc1eb822b04ae 0x1cf44ff8c67196e 0x1ddc0fc87150e52)))) (q (q (q (w 0x14a429388d911aa 0x235c278884b0f12 0x2e1c14589d48073 0x236457983c10d1e) (w 0x180c26c40ed89e2 0x2e6c43c8195149a 0x1c5439e8609056a 0x235446b878903f2)) (q (w 0x17c01e80ed04da 0x21e2076c03711ae 0x20e01e826d0106 0x2e1c146828b09a9) (w 0x236457983c10d1e 0x13c401c80ed0106 0x11fc03488d7006e 0x157c43180c51192))) (q (q (w 0x8144578831007a 0x212c06988db00be 0x22bc1e6851a8073 0x122441888bd0072) (w 0xb440614039917a 0x20e4bc89ea80d3 0x181446a86090e7a 0x218c01c82bb117a)) (q (w 0xaec28f40398abe 0xe601c88788187 0xa04284800b122d 0x20d2005c5fb04fe) (w 0x28da062c837170e 0x5cc28280c9034a 0x86c304873d12f2 0x160c4cf80ab044a)))))))) (q (q (q (q (q (q (q (w 0x186c3258551018a 0xf2421c83c10072 0x11ac606839e81a7 0x162427284af0282) (w 0x220c3dd8559097a 0x20cc30283750196 0x1cec4bc89491772 0x45c1b686090e7a)) (q (w 0x244405a80af0226 0x26dc1e083c901a6 0xe430d864f0aa2 0x2e1c47740cb8912) (w 0x2e1c45a40d391d6 0x101c4bb8a491166 0x1874065882b016a 0x46c11380e88197))) (q (q (w 0x1a605a806881db 0x8ea04fc115013d 0x1b0c1d241138d6a 0x5060d18b6e822f) (w 0x61e04782390475 0x39a07ac0f505e5 0x372081c0970206 0x23fa063c14d018e)) (q (w 0x2ae410840dd83fa 0x9c450a414d811e 0x11bc31b85ea831b 0x6d20c7c2bf08ea) (w 0x320cac4770e6e 0xd841b1843311ea 0xadc4b386de836b 0x67c355818a840b)))) (q (q (q (w 0x1e6c14d8b5f020e 0x2b244f082298f1a 0x18243a1895b1672 0x28b42a8842d0aca) (w 0xadc0de837d0b9a 0x8a2115c25502fa 0x187417c822996ba 0x8ac39586af1672)) (q (w 0x1584216856511c6 0xadc0de837d0aa2 0x285c45f422b82fa 0x28a428385fb052e) (w 0x173c273872b0782 0x9540be82b70456 0xadc364820511c2 0x15444f088e2840b))) (q (q (w 0x8a61be82288457 0x2ce411481510455 0x25e42c8874312b6 0x1cf44bf87450ce6) (w 0xadc0be84270c12 0x13cc1e24151837a 0x1bac0a88b3d1566 0x2ce4114810f00a6)) (q (w 0x25fc4ad86730b22 0x1cf43a1874512f2 0x238410284270c12 0x5f415b81bd0f1a) (w 0x28dc2b8861c80a7 0xbe418688e3167a 0xadc58a8b3c82a3 0x25fc088420582fa))))) (q (q (q (q (w 0xdf40a882050223 0x14e02981bd0512 0x28c1e0848b117d 0xc3458a829b0a12) (w 0x1cf44bf897902fa 0x116a0a8c2b70c12 0x25e445f861d05f2 0x18240a8873d11c6)) (q (w 0x14c2a8817d056e 0x6f4144837d0222 0x167c182886080a7 0x194413a41118e7a) (w 0xb0c18c8353074a 0xc4465c415182ae 0x8a63eb8828840b 0x13bc4c382370949))) (q (q (w 0x3405580d88457 0xf40f08091034a 0xf34057806083c3 0x4ba057c489091a) (w 0x11645a3412f827a 0x91e2a6854908f2 0x956417899f1175 0x182415c827590c2)) (q (w 0xcc4ce873d052f 0xc8627f88d2856f 0x222c39d894915ea 0x8bc04b869a8663) (w 0xdfc1c0898f020e 0xdf446984a9098e 0x19cc39d89490d8a 0x1cf44bf82950e8a)))) (q (q (q (w 0xae4445827d05f6 0x8be35d8258820f 0x27bc19884ff020d 0x232a14ac2db020f) (w 0x233c2c782fb8c0a 0x189431483450b92 0xcc625e843311a6 0x1a439781e300c1)) (q (w 0x78e0ab803d0a4e 0x234a19dc1ab115a 0x184220826b0bc6 0x2434034872f119e) (w 0x55c19d88cb115a 0xee4324841e8677 0x55c3ac833b0662 0x141c148860e8663))) (q (q (w 0x25e427785610677 0x232c2e488cf12ae 0xc44583530c0a 0x212441788bb0662) (w 0x227443b82b50576 0x52c16443318572 0x110430188d28593 0x218419888c886eb)) (q (w 0x13bc2ec83708663 0x1962c4806486ff 0x31221cfc99f105d 0xfa60ab89270656) (w 0xcc21f8c95901f9 0xf34020425584aa 0x55c05b8a0b0916 0x10615f882f0656)))))) (q (q (q (q (q (w 0x3a424484310a99 0x2cbc41740b780be 0x22ec01c82bf0082 0x106e19788d08083) (w 0x183c1e1c2e10785 0x25e42b087850e7e 0x954304873d12ae 0x1804465896109de)) (q (w 0x954304873d12f2 0x1104469442d8836 0x21dc17d841b085a 0x10b62b5816485f7) (w 0x183c23a855118f5 0x192218c2f90656 0xb2c1d140658596 0x10443b42cb84e2))) (q (q (w 0x2da453488cc8083 0x254c465834502aa 0x17d421885250596 0x104138806518f6) (w 0x1cf439d89571292 0x95443b818f0c12 0xbec46786510836 0xe5427540418642)) (q (w 0x28fc43040658726 0x12f421988d30082 0xd14138884900ca 0xd4c43b4065847e) (w 0x1cf44ab81db0597 0x23442b082fb8c12 0x10403288cf0c36 0x2342032c387072a)))) (q (q (q (w 0x173c2a885610c3e 0x233c3048743143e 0x2b444454393849e 0x34359835711a2) (w 0x11bc2f485e51092 0x104430839304e2 0x118c1c3823f072a 0x1e44d1406580ca)) (q (w 0xd5e020886111a2 0x192427483890c35 0x26da1c3c3610866 0xd5c1c3846912a2) (w 0xd8c1b0888b001a 0x12c4466435786b2 0x182439d894905fe 0xc721b0c46f119e))) (q (q (w 0x18dc43b431d86aa 0xd5c469834506c2 0x2d24327838a86c3 0x554276436186c2) (w 0x154417d436392ee 0x2344032804118f6 0xb2c445406586c2 0x234402087850222)) (q (w 0x234c03288cf0c12 0x1daa032c35706c2 0xc7414e844d08d2 0x4444a4888b0c4e) (w 0x1e142e386090e76 0xd8446883450082 0xb2e032835711a6 0xb2c46784771159))))) (q (q (q (q (w 0x148453e406580ca 0x20bc327863702ae 0x19419888d110ee 0x11c445640658082) (w 0x194163815705d6 0xe8c0aa80e28597 0x38e327895105d6 0xcda165c2cb105d)) (q (w 0x21da175c8cd053a 0x95430442cb8596 0x23342aa80ee85f7 0x222c30085811196) (w 0x4d417d873d00f2 0x19402088610c92 0xb2c468825508c6 0xcc624788d281df))) (q (q (w 0x11cc00687db1681 0xcdc226876a866f 0x183c17c85c700ba 0xcc42b0873d12ae) (w 0x1943c281111116 0x234407788d305f6 0x73a198c0410596 0x299c03041cf886e)) (q (w 0x183c17c8331039e 0x1cf44ab80650ac2 0x1e1417d81111116 0xb2c46880ef11a6) (w 0x3bc46982eb0082 0x118c16588d104aa 0x7a41e940ef8b8e 0xbe430082f11196)))) (q (q (q (w 0x255c38e8a5f03b6 0x10446982fb0e7a 0x446466855500ca 0x108422284850805) (w 0x73e29c853b09fa 0x22e0b2808b1645 0xc540e7823314f2 0x297c50c82ff13c6)) (q (w 0x1c7450f89490626 0x1cf43a1873b12ae 0x155408882fb053a 0x1044308785119a) (w 0x22a088c2550b8e 0x18943138a7907a2 0x21da045c2550f0a 0x76e46581cf8c0a))) (q (q (w 0x1834045829d8b1e 0x104c02342cb92ae 0x7dc075800d0812 0x1584165404783fa) (w 0x1d0c39d8a1f1292 0x222a075c2fb0e7a 0xbec2c0873d00f2 0x1044308649026a)) (q (w 0x266a03cc11100ca 0xc4c0754111862a 0xbec39e89570222 0x104430807911a6) (w 0xea40ab882e80f3 0x3bc53e882e81d7 0x1e603c88d10c9e 0x194430f834312ed))))))) (q (q (q (q (q (q (w 0x44623a84a281df 0x4444bb85e514b1 0x17ca077c65101de 0x11d42bd84e90736) (w 0x3be32880ef12a2 0x7de2f9839b09d9 0x19444a884750af6 0x187a165c079119e)) (q (w 0x1e4467865106c6 0x17941d342eb8596 0xb2c175811109be 0x1e446780ef0ca2) (w 0x19440fb40ef80ca 0x2182088c079119e 0x234412a80410046 0x1724417402381de))) (q (q (w 0x233c03280231092 0xbe4088855100f2 0xc39e82fa8047 0x8c23a8c091116) (w 0x1e4467804110c2 0x2182011c0ef11a2 0x151a088c0410f16 0xbc443b8c23008e)) (q (w 0xeec30640478e4e 0x1a9402385510ff6 0x207c44588cd16a2 0x1cf44bc89570006) (w 0x97c424817d0222 0x19402088610f0a 0x233c07788d104aa 0x8e456802300f2)))) (q (q (q (w 0x2e345c7814f02b5 0x22b43288023032a 0x4fc22f800c808f 0xe9c27480658496) (w 0x15ec4bb895102aa 0x1e62e885d30ca2 0x1e446882551349 0x10ca03cc023008e)) (q (w 0x12f403c88d30b66 0x11c2e884e30046 0x22a023c0230ca2 0x2524189860f062a) (w 0x1d0c39d8957143e 0x95450386090e7a 0x8c2c4804110c2 0x20ba03cc047119e))) (q (q (w 0x1e4468864f0ede 0x6ac1ff408b8aa2 0x193c045861681df 0x23442b080788117) (w 0x1e602388cf0116 0x3fc09380ad0d61 0x154c5c385370b96 0x248450f871d05d2)) (q (w 0x1cf44bc82450e86 0x120c36a408b8c12 0x1e603c8320815b 0x18ec32482b501d5) (w 0x8c03c84330482 0x232c46684f70116 0xdf421985bd0b76 0x8c2c4804110c2))))) (q (q (q (q (w 0x22e03c8047119e 0x21dc42480ef105d 0x25c430482bb01d7 0x56c2e286250eb6) (w 0x162402088610772 0x8c03c845f097a 0x106023808b11a6 0x25ea023c24b06f5)) (q (w 0x102045c8d104aa 0x8e011807900ca 0x17144bd82bd01d5 0x8c44e83b902b6) (w 0x18c446984bd08be 0xbec46840418b12 0x1d6c4b880410c96 0x234c2c484bd0c4a))) (q (q (w 0x18642df40418c62 0x20bc337832508ae 0x227415c860510c2 0x16244be40658046) (w 0x22c020862100ca 0x10643b8589097a 0x104445829504e9 0x2182020c023113a)) (q (w 0x18d44694065820e 0x10622f80470082 0x234c25e894b052d 0xd142198023113a) (w 0x11c03f802e808f 0xbc1b78876805f 0x27c17b402f808e 0x13742f8404786ce)))) (q (q (q (w 0x1e613385510bde 0x1cec4a4829d0c49 0x95430488cf097a 0x22e0b880aa80ff) (w 0x27e4958b13015d 0x3ae14a839f10c1 0x233404f80ef9116 0x12241e083c9153a)) (q (w 0x22740178041097a 0x1fc45d88d10046 0x123203fc8cf115a 0x27e4db8b7f01da) (w 0x3fe01182b71139 0x3ba03fc07f0641 0x227403f88bb1802 0x812083c8d10046))) (q (q (w 0x19cc18784bb04b2 0x1cf43a289570ad2 0x171c1868609140a 0x41c12a8023113a) (w 0x36c417411180fe 0x22b403f88490582 0x1b435f811110c2 0x3f203fc1c90e0a)) (q (w 0x5f423340fd8416 0x95445d80fd10c2 0x1cf44bf8979115a 0xbc39688cd1256) (w 0x1fc57a888b0082 0x26442c288770472 0x234c17d873b1292 0x41c011889d09fe)))))) (q (q (q (q (q (w 0x272a017c1db097a 0x23341da87ef0786 0x1cf44ab89790f0a 0x20ba020c2550c12) (w 0xbe418688610bbe 0x22ec1d888d1113a 0xeca03fc023005e 0xf1400380090d02)) (q (w 0x25fc4bc84670a12 0x3f43118782820f 0x5f40df8861149a 0x1ba435f87e7020e) (w 0x12a41a3821500da 0x8b446985d90696 0x74408482050c8a 0x15b42b58279171e))) (q (q (w 0x10403f860f140a 0x255c49089490ce6 0x1cf43a1873b0e8a 0x22743c284ef0c12) (w 0x8c2e381cf1196 0x22ec1d888d104aa 0x2c44445402f805e 0x253203fc8d301fe)) (q (w 0x2741a288610572 0x4446980ef05e2 0x2274113821b044a 0x15fc52080e90046) (w 0xdb40324011919e 0x2762e0811b0172 0xf0443083171771 0x27604e848b08c2)))) (q (q (q (w 0x2122057c20b015d 0x163c057809d090e 0x15dc488860311a6 0x2762a88023113a) (w 0x274074c37511a1 0x1fa04ec011119e 0x89c10d88d10882 0x233c008809d0af2)) (q (w 0x156c19380648023 0x16c1ba88d1080e 0x17e011889d00be 0x8e01180eb1139) (w 0x28440c980470ecd 0x122c0b985310b8a 0xf3448c824708b2 0x301c19481ff1732))) (q (q (w 0x1874011888b1026 0x4402f8b7f015e 0x233c07488cb119e 0x10446840479196) (w 0x8c4fb888a8083 0x13bc00880470082 0x73c46588bb005e 0x5c41e7401190ee)) (q (w 0x8e02e80b50916 0x2a62008c0111159 0x26e4283402f8b12 0x4401c404182ea) (w 0x11e14082648023 0x17619a84570301 0x6740b380090845 0x196215834e80bf))))) (q (q (q (q (w 0x1fe17282810159 0x30c149810b00e1 0x2d0a04ec17d167a 0x22c24640ad8572) (w 0x3a63c187088117 0x4e2075c11303d5 0xcc00840ef82de 0x41e15688b481ff)) (q (w 0x3182084c1170751 0x3da088c2f902ea 0x13d207bc1fd06ca 0x11c41fb41138c8a) (w 0x213c59e8866822f 0x182439e871d0a72 0x19542974139946e 0x191439b85ef08ee))) (q (q (w 0x224415413f84d2 0x5c0db82d102ab 0x15cc2a184190876 0x18043018033027e) (w 0x56436980e5099e 0xce32285a5026a 0x22406683e50141 0x22aa044c64505a2)) (q (w 0x124404482d70ef6 0x1dec24683d48113 0x2840aa82d68143 0xcb419f81150112) (w 0x153c2a387cf03f6 0x9a407283a70066 0x4d436984cf09a2 0x1694300860302b2)))) (q (q (q (w 0xce32281b50c8a 0xe3a044c5290261 0x138c0a9843314d2 0x209423b864509da) (w 0x162050c60310e6 0xfcc03040598c8a 0x30b44cf8a2503e2 0x154510885710ea)) (q (w 0x191409a803312ae 0x1694050811310de 0x267c47940558c06 0x1cf4304882510ea) (w 0x2204301803300aa 0xcc438860300b2 0x229a019c0390c06 0x23ca02ac86b0572))) (q (q (w 0x9bc5d140598c0a 0xa416980108143 0xd1411f871903ca 0x1466a80348053) (w 0x123424480b50792 0xa4159889b004e 0xad43018a6d147a 0x69c01e80590462)) (q (w 0x9e4798a8b1052 0x982014c0330291 0xb0410040cd86aa 0x44e291846c81cb) (w 0x24202ec2c300b9 0xb0c06d40918a4e 0x1f6199807c81b7 0x82208ac64b0995))))))))) (q (q (q (q (q (q (q (q (w 0x2e2c0164131858a 0x4961cc8124805b 0xac2076c0ed136d 0x12c02840018002) (w 0x14620780108097 0x4209ac4170021 0x1324008413f882a 0x55626680108293)) (q (w 0x4207cc0f90021 0x104400840f381e6 0x3ee07d801082b3 0x420adc4af0021) (w 0x12cc00841678956 0x5624f80148023 0x136a009c49f0025 0x3b45bf416f893e))) (q (q (w 0x613f800081db 0x972025c04d0095 0x5a444241238246 0x18744548c07147a) (w 0x15442b0805516fe 0x228427788a510b6 0x278c21a88a280ab 0x12460388a90c3a)) (q (w 0x1cc4145860e8093 0x24b44428049114e 0x1c2c38889490ea6 0x229424c80551772) (w 0xf401c83d7001e 0xf0442d88291516 0x164450889b09de 0x12644d84970912)))) (q (q (q (w 0x24843ae837302cd 0x15645088a51316 0x1540c0c6031151 0xf7c22a87c30327) (w 0x228a0cac46b07ea 0x3fc09f844308ca 0x262c4fa8372834f 0x6060d381810357)) (q (w 0x22940c084330325 0x6ac0a441939142 0x6040c988a900aa 0x6541e088a1114a) (w 0x9c01e80c7001a 0x16401c82b50092 0x22644148a8b11e6 0x226c0e9821c804f))) (q (q (w 0x11dc3fb83df0f86 0x2264294803d04c6 0x2a2c02c8829004e 0xbba013c03911e6) (w 0x60c2f880ab01b2 0x93413681e1044a 0x98c1f1803d08ee 0x99c0c880908093)) (q (w 0x139409e842f019e 0x54c00c80b50a02 0xff41e6804900c2 0x66131803d133e) (w 0x226c01c84771052 0x209c00188388093 0xad459f882480ab 0x2463bd882280b3))))) (q (q (q (q (w 0x31e41285c91509 0x2292067c60310ad 0xc0c0c540d995f2 0x28d4672815a8303) (w 0x1c3c0084183956a 0x60c244419182ce 0x3ba0c1c48d0322 0x2a2077c2f50486)) (q (w 0x3aa0c9c0150026 0x66c02f40eb8466 0x17e27b87bf07b6 0xbba0cac3bd15dd) (w 0x11743fb419b829e 0x3ec0ad41a787f6 0x6de13988ee836b 0x6fe14482bb043d))) (q (q (w 0x2434131849300c5 0x209454288f3018e 0x26bc09d8080818f 0x2a1401e88f302ae) (w 0x193c27641cf856a 0x26bc097808083b7 0x202097c03d02ae 0xf40d283e1025a)) (q (w 0xad409741e182ae 0x4be4128a8511e6 0x5720f5c1a902b9 0x31c0e7847101c6) (w 0x2a14479812f056a 0x4b41e4887483e3 0x7c429381a507f2 0x11c407181eb001a)))) (q (q (q (w 0x11ac15a80c7039e 0x2a1401e88f3025e 0x7841f381ba825b 0x38c23581eb025a) (w 0x31c0e7812f08e2 0x4b654288f3056a 0x20409e81e310e9 0x57401e89af02ae)) (q (w 0x73c097847101c6 0x31c54288f3056a 0xd02063c621025a 0xe94135811b1812) (w 0x31c441864900b2 0x37c0e7847101c6 0x23cc15a8157025e 0x209401c8a85007a))) (q (q (w 0x193c61b405990e6 0x1eca063c48902ae 0x5240b340df897a 0x151a096c13f01c7) (w 0x89c50a412f827e 0x4d400841a584d6 0x3cc1b6811d014e 0x160c21b81da814f)) (q (w 0xcea08ec64f034a 0x15fa0d2c97912ae 0x95a08ec157023a 0x8940f341bb8b2e) (w 0x1be01e852900de 0x73e2448c370945 0x184043812503a9 0x20409e813b0e5e)))))) (q (q (q (q (q (w 0x14403040818e1a 0x4962a3891f010f 0x4ba043c0870a8d 0x302407a412f8b6a) (w 0x4d4028831d001a 0x2d044038547027e 0x340aa816681eb 0x18209ecbf30277)) (q (w 0x4f40288c09014e 0x11c44a840a782ae 0x76e327847b14fa 0x149c01e81570101) (w 0x4d42a3408180d2 0x7843e980fa83c3 0x14a401540fb81e6 0x59a0efc1dd03be))) (q (q (w 0x2c340b341e3827e 0x7ae0ab892683cf 0x184246811b0c39 0x36428241f18b06) (w 0x22c40838bb883ef 0x80c48388f0820f 0x141c146860883f7 0x7f651489710bfe)) (q (w 0x8a2100c3f100c1 0xa8405c80610312 0xad419a85df0546 0x179c30b40b99916) (w 0x3940ee86050a56 0xfc40d881a3030a 0x8a405c89730056 0xae15a8c8b133e)))) (q (q (q (w 0x1eca05cc1430e79 0x56407140e5897e 0x32c45ba889281c7 0x50e25f8b6315ea) (w 0x50c4518b751149 0xae01580ca8287 0x7cc48a807d0025 0xae015848c80fb)) (q (w 0x20aa0acc80311dd 0x267c015833512e6 0x3ae07589308057 0x101c1b6805b015d) (w 0xc9c50880ae80b7 0x16e578805b0236 0x301c0f88b270c39 0x2c2c06f8166815f))) (q (q (w 0x252444180e50912 0xac02c86090e76 0x3965cc80aa81bf 0x2da08dc051091a) (w 0x101c603808b03fe 0x2d8c0f340238046 0x8c0ec87bb097a 0x1cec4a480df104a)) (q (w 0x220c01580590c12 0x864585854c8047 0x22e20389110672 0x8a05bc2f90719) (w 0x301c0654023822a 0x8c02c848d12e6 0x25b40a140cb8056 0xac02c80cb0306))))) (q (q (q (q (w 0x37e01588568197 0x6c64b984351895 0x28c05a80b7080d 0x37c0d88a39091a) (w 0x209401580590196 0x2ba205bc8830046 0x11dc276815312ee 0x209401180b70c96)) (q (w 0xae40134023813e 0x22a45368658813f 0x19c1b340b790da 0x273c4bd40678c3a) (w 0x181408d88b91936 0x19c60386150796 0x79c00884bd0292 0x940118b0b0056))) (q (q (w 0x41a012c82b0912 0x326c5c2875b1452 0x5c407240cb9172 0x9430280cb086a) (w 0x2c2c1e0848d0046 0x1822012c82b0912 0x34a065c971139e 0x32c3ad814314da)) (q (w 0x2c2c01281910116 0x123424480b50782 0x2ba012c82b0056 0x12241e6805b15e2) (w 0xfec205852c80b7 0x13940ca80d701aa 0x884235814902ce 0x7c4033807d044a)))) (q (q (q (w 0x2d40558605015e 0x301c30e805b0362 0x12241e483cd091a 0x9c4f7882280b7) (w 0x15043ad89710c12 0x56c30284bd00cf 0x12340158af10046 0x219c29e87a480fb)) (q (w 0x181425f80668117 0x19e015802300fa 0x28dc30482b903ed 0x28a44b8808b0c0a) (w 0x2dc0c181430eb6 0xac02d80a30782 0x94244848d0046 0xa7c123817280fb))) (q (q (w 0x1814203891103ea 0x2d4055800500fa 0x123405180b700ce 0x9402d84890792) (w 0x1032012c02b0046 0x454012402b897e 0xfba011c0230c06 0x44012c0fb01f2)) (q (w 0x8c01c405b80a2 0x19e33a807e8047 0x1c203ec0a30185 0x9fc02340718616) (w 0x112c09580ea808f 0x25244f182ff0b1a 0x5fc0bb871d143e 0x277c39e87430e76))))))) (q (q (q (q (q (q (w 0x217c278809f0c12 0x3cc1b6408b94a6 0x4d46038061036a 0x21a057c16700a2) (w 0x8c45540879222 0x3407c815a816b 0x2ba05bc5b70b6a 0x32065c0b70086)) (q (w 0xde400640d382aa 0x16d406980b681ab 0x18206bc5b7016f 0x3cc12140df81e6) (w 0x10c043800d0652 0x32c06b81550292 0x21e01188c28087 0x17041f083c7022d))) (q (q (w 0x2f2407782250152 0xb3c62c803d0542 0xc9430288250a4e 0x1c0424388468153) (w 0x8c04380a90197 0x8c44d8551016a 0x2a64098023118e 0x1d6c06bca290081)) (q (w 0x21d40658bd9141e 0x1c7a072ca37064a 0x32c4988a0f01ae 0x7a419288c110ea) (w 0x28dc0728345173a 0x226c4618c9b0aa2 0x8c46380a90046 0x22c46040a99026)))) (q (q (q (w 0x8c16d88c71186 0x9fc252408b8152 0x50c37782dc8153 0x1c744a486f50372) (w 0x1cec21f84250076 0x25ec5c38b230e7a 0x21d2065c58d0c12 0x39601180d78c0a)) (q (w 0x197c23889e91771 0xd1c01e805d1452 0x21d4423882d0eb6 0x8c3d78889117e) (w 0x32c15e85531936 0x230401188c30aa6 0x394011889b0046 0x8c463808b016a))) (q (q (w 0x32c15c885e81cb 0x3ae46088c30aa6 0x228c06c80270195 0x39446388c301d6) (w 0x32013c08b0046 0x2bc1218a6b0292 0x204c203857901e6 0x35c45f408b864a)) (q (w 0x21c2c780af8046 0xad402082a08197 0x13bc3ad897b1452 0x22c0578b85097e) (w 0x1060658027064a 0x159c033c49b00cd 0x1c45af408b8c4a 0x84404e84a502c6))))) (q (q (q (q (w 0x182439e897f12f2 0x22fc045851080e3 0x2e145c08043151e 0x1d0c39d89211292) (w 0x217c04f86090e7a 0x9c01187810082 0x8c44d80cb010e 0x8f43508508804f)) (q (w 0xd4414182850782 0x126424b84711272 0x13e402e804b07ae 0x20b442f85130a22) (w 0x2a3c45f8875108e 0x1cc30482b91112 0x28a44f98971143e 0x1e043d7875b0eba))) (q (q (w 0x8c06b88c30046 0x2d401180cb1136 0x9e01188c7004e 0x1061c180930701) (w 0x56a009c0130d21 0x13b2021c0f902aa 0x186c30b89770232 0x56a025c4770c96)) (q (w 0x13c4460405d8a7e 0x2d4025802680e7 0x12e06d88aa804f 0x9e01380231179) (w 0x7400f862b0ee1 0x180c013401f8042 0x8401188748043 0x8e07384a68043)))) (q (q (q (w 0x17844a88191042d 0x12c430b861b044e 0x9e010864f14b6 0x82043c32f0041) (w 0x4740ed408b8962 0x8432782488127 0x22ac049882c813b 0x27443a40938042)) (q (w 0x55c08e81ce815f 0x31205ac0210c9e 0x15443bf40c59492 0x12241e684a28197) (w 0xdcc3ad8a290196 0x9c41b882b1066 0x2bc05a86050042 0x3143b1821e816b))) (q (q (w 0x1ec0844087810e 0x13b4228863702de 0x21c0ab82c70ede 0x843278027016a) (w 0x296c5f24027815e 0x20b40ab82c703ae 0x9c04980210c9e 0x9e01084b1015e)) (q (w 0xe4013809d118d 0x10e4076848a804f 0x24f401c861b12a2 0x1ee01380210c86) (w 0x1ec01c808b0125 0xfc1fe887280f7 0x25440638439086e 0x14b4321893d0c36)))))) (q (q (q (q (q (w 0x9c01c860100f6 0x9c30188750042 0x53c1ae83a8804f 0x864d9802080f7) (w 0x9a043ca7d1059 0x4dc41640218042 0x22e3bd885c804f 0x342049c60500b1)) (q (w 0x29a42c483ef028e 0x17dc138825f0aa2 0x84462409d8ca2 0x18c24985c8815f) (w 0x27c0df890d04c6 0x3cc534802480c7 0x2814086838c816b 0x18c41640c5862a))) (q (q (w 0xedc094406390be 0x57c1b8831f047a 0x1b4425f836b16c6 0x255c35285690006) (w 0x8aa063c675038e 0x27b444d858505ca 0x9e41dd810d0ef6 0x9461140cb8f02)) (q (w 0x281444d855105f2 0x31c06589bb140e 0x1bec2b4897f105a 0x25240e389570d4a) (w 0x23043a189210e76 0xc444878103f2 0x2314304873d0cea 0x1b54140802110ea)))) (q (q (q (w 0x1d0c49085d90e7a 0x32e304873b1292 0x57c068c00106bd 0x1a9406585fd018a) (w 0x1cf44ab897f0ad2 0x8446287810c12 0x2c742d688468197 0x1dec271889b0866)) (q (w 0xdc3228477105a 0x32c46388c50066 0x35c5478063117e 0x18e455802110be) (w 0x17dc13882d100dd 0x18e03188bc80df 0x101404b84c3094d 0x5b411d86ef0186))) (q (q (w 0x17e42fd84f3067a 0x8d413c816502be 0x6cc4638b51167a 0xc5405f8601108e) (w 0x2524352860f1112 0x1b4400181f912b6 0x1d0c39d897912ae 0x1e0439f86090e7a)) (q (w 0x217c501889b0ac2 0x230c0498021118a 0x2ca43a8409780c6 0x2fc444827d1036) (w 0x164c59e80ff108e 0x158444d8097151e 0x217c46288c31406 0x32031c02100c6))))) (q (q (q (q (w 0x44c527809784d2 0x1dec66c803f05de 0x83c13c40bf8a46 0x32e087850705c2) (w 0x35e5c6819b04bd 0x6623b85250031 0xa6a06cc60510ad 0x67a072c10d021e)) (q (w 0x8d412d81c30002 0x2fc45b400182fa 0x3b6010888081d7 0x1d0c4ad897f0001) (w 0x1ab4077c73b1292 0xdac2b581a10d7e 0x15b4304873d12ae 0x214405f884481e7))) (q (q (w 0x3b4079883e81f3 0x1cf44bc897f003e 0x143c1be86090c0a 0x8455e40ed81b2) (w 0x25fc000884281f7 0x1cec4a4874312b6 0xdac0d086bf0d5a 0x15ac304873d12ae)) (q (w 0x17f425340018ada 0x5f44f682930206 0x40c0a287e68207 0x8ec260897b088e) (w 0xc34106808f0692 0x1afc34f86990002 0x7c0d0816502be 0xc4a4867306d6)))) (q (q (q (w 0x25e44ab897f0da2 0x1cf439d874512e2 0x15ac2b6850f0c12 0x606c80ed01f6) (w 0x30c051848b00c5 0x26342ab85fb0782 0x406c885313ca 0x241c07740c38042)) (q (w 0x1a940d086bf0d5a 0x25e45c584b712ae 0x281c25c86090e7a 0x212c07c884281db) (w 0x1cf44ab890701da 0x4061850f0c12 0x2fc46e400181b2 0x22a2061c8ef1172))) (q (q (w 0x5f406180ef88ce 0x182439e897912fe 0x401088f110aa 0x292000c0d900c6) (w 0xe1414081450d26 0x5e412989d70536 0x35c45b404d809a 0x2e7a052c02111da)) (q (w 0x14942a880370b46 0x35c50a882a8187 0x1944061860f05f2 0xb4404040f984e2) (w 0x181403188b5106e 0xe439e895701f2 0x8a040c0fb0002 0x168423f8095088e)))))))) (q (q (q (q (q (q (w 0x8e43dd878300d6 0x1c9434e84bf0c4a 0x15ac30281a1035a 0x122011c50f006e) (w 0x11dc1268023120e 0x1494352836b1292 0x12630288728047 0x18c00f81f90046)) (q (w 0x1b444bf895712f2 0x181443f40238006 0x3e4011803881f3 0x36439e873b0102) (w 0x20aa011c0fb0002 0x183c17c80d7031a 0x8c30440818ca2 0x18240fc873c8047))) (q (q (w 0x23ac3ce88f101af 0x23bc01080d90052 0x3aa000c0010046 0x28e403e40238042) (w 0x2c2c42086050922 0xdc2d1854701ea 0x211203ec0630aa2 0x183430783bb16a2)) (q (w 0x8c00186a500fa 0x25e44ab897f003e 0x7e05f86090e7a 0x8e07a8b41016d) (w 0x154430680e504f1 0x1a945a888e70046 0x25e44ab897f03f2 0x2144304817d0e7a)))) (q (q (q (w 0x36447687950a06 0x36400f80210002 0x20200fc0390002 0x30c304873d12ae) (w 0x7c01c80f9014a 0x201c06981b4803f 0x168c09781e11682 0x31400e827880fb)) (q (w 0x181451c8a050162 0x15b42b5807d0d46 0xeea00ec551006e 0x183c421808196a2) (w 0x255c5c589070d4a 0x1824503873d12f2 0x36407d801d014b 0x76000801f0072))) (q (q (w 0x1cf44bc897f08cd 0x2144452860902fa 0x364031801d11da 0x139200ec021003e) (w 0x305c01b405d80ba 0x5243ab800d0aa2 0x76402e84bd02aa 0x149400c84770c0a)) (q (w 0x2de01b8c0e8163 0x5243ab80790019 0x7640f384bd02aa 0x2c405b86050b46) (w 0x1e629280630d46 0xb540f283eb0911 0x6a413380f10c0a 0x11dc02e8149001a))))) (q (q (q (q (w 0x10c17785250032 0xe403c804900c6 0x7400f800101f6 0x10c09785148033) (w 0x183c62d88930aa2 0x182439e89570006 0x7c452830d0002 0xe401088ed01b2)) (q (w 0x20450340198032 0xa42a888550c1e 0x1a9444b88eb00fa 0x25e44ab800303f2) (w 0x406c86090e7a 0x643ce88ef11e2 0x6ea000c0390042 0x1b6c51385cf02fa))) (q (q (w 0x1afc37b86e90076 0x12dc0d081650316 0x280c2b0873f1716 0x1d0c50f897902da) (w 0x1cf44ab831306d6 0x36407d80198c12 0x181443e401d8002 0xeec21480c8803f)) (q (w 0x321462d83b51716 0x255c18989790b8e 0xa601086090e7a 0x161c09f831d0e0d) (w 0x21042c480230ed6 0x10742138b511646 0x2e2c052860f0776 0x171c07085610e7e)))) (q (q (q (w 0x1cf44ab831312f2 0x36401480210c12 0xe407d801d0002 0x2e2c0fc801e8047) (w 0x3214304873d12f2 0x406c80210b8e 0xd6c0e6401f81f6 0x3465781af0d46)) (q (w 0x84419e811f012a 0x1dac35d8135027e 0x1654127812302ea 0x173c28685890b2e) (w 0xeac20e8429144e 0x183c06583150776 0x287c4a48b8b0626 0x1d0c39d897912ae))) (q (q (w 0x158439f86090e7a 0x42e380d91406 0x7c01181bd01f6 0x220a000c021003a) (w 0x630080010c0a 0x1fa00ec0210891 0x25ec31384fb0256 0x71c3cc8c5f020a)) (q (w 0x8447184ef11e2 0x843bd8838803f 0x132011c021116e 0x724390856f0612) (w 0x171c01188a70b0a 0x13bc2ec81c710d6 0x214c4f289410856 0x8e010853311c6)))))) (q (q (q (w 0x4ac15380710739 0x25344c2897b075e 0x23b436b82511312 0x71c2ec801f0046) (w 0x24844a486731282 0x1cec3a2897912fe 0x18244c6873d0e86 0x2794429886b0f32)) (q (w 0x447184ef11e2 0xb7c1b4401f8042 0x5ec307892f0c4e 0x255c38e89491772) (w 0x1cec0cc819712f2 0x251c4bd81390e7a 0x219c41e8bdf0c12 0xdc000886d10ca))) (q (q (w 0x1db40fc884e8047 0x28dc3048b3d0e7a 0x7c0008023006e 0xa6048885c8047) (w 0xac1a38ba904f1 0xa442d8cdf0d46 0x15a44ab87711016 0x1d14339873b1292)) (w 0x182439e897915c2 0x4432883d10da 0xae01082db003e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15503622200),(1,229256563482677),(2,117111478648988),(5,107597202148067916288131076),(6,13825851550),(7,8301994212603360493704),(8,13557252186),(9,71031402507370224764026971),(10,878288799226093659),(12,4686036006804161757237),(13,2162697),(14,2089084),(15,9371959398327932387384),(16,253),(17,9371999955464396013624),(18,8892393622245230207066),(19,14228570293),(20,1085491218207899700),(21,76775091391102417755373620),(22,118790096345335697382801426),(23,131402847543352),(24,1148528418851561625),(25,17114734827),(26,873798943896707223),(27,15704498285),(28,224),(29,184723389923404),(31,11275534473),(32,6491123774564741352063424522420256),(33,123707608784986),(34,122417759324477208761040900),(35,1787965339506991108),(37,72846082621478315538849945),(40,129206375243866),(41,8485961692200038735913),(42,1878139595562090549),(43,572011034853228594),(44,12215287865),(45,8892393622246438428762),(47,492788356948253386415883458833864940912675),(48,13691617436),(49,1736884),(50,307042983687591145357162283012),(51,8458019849993027136839766289661956),(52,7859218305039585222809),(53,13503521126143666995231),(54,222656339492894),(55,72846082571944217128804505),(56,153823914473401448921742841381164564070404),(57,15705210979),(58,959373385405841557),(59,130306423488667),(61,77379554359465331914047647),(63,8458019849992141612055585842511876),(65,1878118149514502185),(66,8892344063958034227311),(67,1153045213893755073),(68,72846267070917299850780825),(69,8892344059559115169844),(70,1878102211830980715),(71,1720444882751332383),(73,15503622201),(74,13020446739),(75,1085480772847411358),(77,106663500767381),(78,7647065178708309145642887740907645),(79,105565196329013),(80,19948973304261590514810884),(83,4787230566289936629959557268054106),(84,23576009067065954567249950),(85,959373384130699413),(86,1387144422915194925),(87,1736828),(90,1085496715363180634),(92,207272236908642),(93,131953275003048),(94,905329640121639065),(99,38094646352610753158482789914758298377145483935748),(101,107598382883825814625296388),(102,7121285486749020430496),(103,17114234932),(104,963210440914638000915319455748),(106,8670897558983346995354),(107,563008781051928580),(109,72846082571938719637774489),(110,1058448728514576447),(111,918837139864772698),(113,123708951257178),(114,11363613214960311894045),(116,115461271246283196341411934),(118,2576175538527491394256757378687017),(119,59156893423524603399694895168931405860),(121,172884213855170656118425718798300412715012),(123,72846562340409222574235817),(126,117111478722722),(127,2089050),(130,108208232936534519982293062),(136,869295345543651365),(144,210015244001311),(145,115463631965586241928658984),(146,72846562344939210748952666),(147,1914091971288031279),(148,14094852773211150008351),(150,129207717453914),(152,510089633608660625748821000328),(153,1085498917474017439),(154,129206240960602),(155,12215296153),(157,1013423179413438554),(158,8707921672412224634970),(159,129206509461594),(160,8670811988390464225443),(164,123710025097306),(166,117582129842008784969932846),(168,68009198638809090744451225),(172,108208232882491324453748774),(173,14899429466),(174,1144052859925217462),(175,1747438439814627332),(178,1769956437951479812),(179,14899822682),(180,38387453497865138430500917),(192,27506124898046812728033284),(195,118488824206714809048744001),(197,1783467236833591300),(198,77380144799395826833367193),(199,8892344068356080853173),(200,111063157874778),(201,54709723211336026663592027),(206,1324083581899038754),(210,15385147566807392395317),(211,8818588628804513112200),(213,572019281995980870),(214,1805985234970443780),(219,9372026982013317660783),(223,11274756149),(224,563006582632587305),(226,6166585413865649138679527527186440),(227,1720571878760570927),(229,959379434062127257),(232,13909408017268712341533),(233,1013431975908974745),(234,58337681405931763935813792),(239,72844569826326987182211224),(241,129207516127322),(245,1085491219013312665),(246,6369414459848786694579663816376346),(252,1878069771271315460),(253,114857324944414973463371829),(254,1896074823328219189),(256,959366237976281244),(258,96718677674059264596246557),(259,1342130966160039973),(264,213860246470686),(266,217708537167902),(270,574468561166168297214259200153),(276,105564391800889),(277,108202661236107751830339614),(279,14315177831297999798312),(283,1612345298024710191),(285,215509513912350),(296,9372081028507380973679),(303,8892402623947866644649),(315,126941897095516477280657412),(316,3431499763460834820100),(317,195724143591492),(323,126455917600820),(327,14020088505349865627685),(343,1144016572014116915),(356,7416460412975978897561),(364,314460346836157933512206548996),(368,195719647174733),(369,1765480878152605755),(371,1765463285496799278),(374,633887567320965733768578203806),(382,563000535318749240),(384,1067470222628659369),(385,1787979085415464964),(386,113945944534685603877838852),(397,5192893617573557325512256091717806),(398,113262651236539),(405,112163139592373),(414,213861655527428),(422,1720444883556589615),(435,927844889882189994),(437,1711436583984865309),(440,567654465922341199449848743887566182514692),(443,1135039062929375359),(444,1058448729051619482),(447,69293758047160790948467845551450456068),(456,14020480364701767532603),(459,9372026955617991974970),(462,2877980340513350729758),(469,3431499766209613889540),(474,208922913775708),(477,3431499763461975801860),(479,562999985227366429),(482,178125984538690),(493,1612358492500017231),(494,846849518089057874795672649750),(500,8892344070555104092313),(502,2089172),(503,132507192090782),(527,9445602261084432310432),(534,14499703851815465615364),(537,140202833862830),(542,117111680049324),(544,69827377897575),(563,881506403118177043266205556772),(592,195727364735012),(594,2877899263074399174686),(598,959372836052836505),(602,572013781887344681),(610,210015244656719),(617,1144052859925217432),(624,596759038692803510105420464289),(640,7416415369282519769236),(645,13209003790334295916614),(652,959367338091905177),(666,1373639670742876164),(677,8670888555083097137327),(686,7416415369282519769238),(692,229256563843149),(704,1071985916682657967),(706,210015244263455),(713,1144052859925217492),(724,1153054010859135071),(737,1062978718233215141),(740,8892344059559786389657),(746,126035128889809657284673589),(748,14094924830806597451855),(751,959370087005331609),(757,72846082585455016682127541),(763,8892393616748611903657),(767,231453774987314),(793,115464222261397151128420383),(795,113262651236535),(825,3547457),(826,229253677752355),(834,14646976031894496624658),(850,208915598319661),(851,139652272398462),(853,3252519),(869,3449141),(871,3383611),(872,3416411),(873,72846451614928575923609761),(874,229254751731762),(876,3219787),(884,3252549),(886,3252551),(893,3383639),(900,14094393464882962882654),(902,8301940162808614428822),(904,3481957),(910,3416427),(913,14094393464882962882622),(915,1058450378654703779),(919,1013431975708008608),(924,9372081028507381481530),(927,68727060791352),(938,918840439406518426),(943,11476992165),(949,9298240007917838893258),(951,1153045214564720793),(953,11585118262331840045098),(957,1085491218744877209),(958,53175285961242823747539360430483111965),(959,195727364816999),(971,1720444884227596335),(993,126458804101314),(1009,959372835851509917),(1027,1071986469458370723),(1029,9372081028507381432372),(1031,8855473088856520106048),(1037,1711436585125765173),(1096,1080990364607701117),(1147,869298094726373546),(1155,1711436585125814325),(1157,1148524020402397338),(1168,3481959),(1173,1071985916682657955),(1177,195720318345252),(1180,4685981958111276711986),(1188,3383679),(1190,572019281995743288),(1195,3416445),(1197,3481897),(1200,1603350194404778020),(1204,1720444884227678255),(1205,56629546909734),(1208,3449209),(1209,14295867593),(1212,3416421),(1213,69826371108920),(1215,3416373),(1218,1612358493171146790),(1219,196819494158374),(1220,196819964190790),(1221,1612358493171146822),(1225,9298194943330571042877),(1226,23892639749),(1231,14295670937),(1233,3407928),(1245,1711436584052072501),(1253,208915598762044),(1256,1044957722989633672),(1260,486442641329111076),(1273,3449191),(1276,1603340847884443689),(1281,68727060570165),(1282,68725651243064),(1283,68726725247032),(1284,9298239979326844829757),(1294,1720444884026400827),(1295,3481969),(1296,1711436585125814331),(1297,4685981961960171487302),(1298,14295670941),(1299,1657393389933281360),(1300,3449189),(1307,15705358435),(1332,132507057873052),(1349,105565197238329),(1354,1878054926186668085),(1362,569483248557709473859642834972),(1363,1720444882952609823),(1377,1071986469458256035),(1391,208915598368813),(1392,1603350193733214249),(1402,1720444882952659003),(1406,229254751805490),(1408,1459235006060208194),(1409,1711436585461309493),(1415,210015244632135),(1423,8486367067297953923135),(1426,104466155413658),(1446,869299194237984938),(1448,14021128846211247677481),(1456,68009198652322638539915417),(1457,210015244476478),(1463,1058448727910678691),(1464,1720444882751307807),(1467,1387139475112747028),(1474,210015244632155),(1476,11363685296194319745077),(1477,23891640325),(1478,1085491218744877216),(1479,1153054010859307209),(1482,112162871140533),(1488,869298094457921684),(1500,195720318345284),(1517,563009331411771448),(1537,64382384290980105672786084),(1540,112163139592379),(1553,869298094726373530),(1581,1711499815500619836),(1583,9298212981914779746415),(1584,869298094457921700),(1590,64382827035356422594650261),(1592,8855274894738653503546),(1597,72846562344933714600403120),(1602,138554573144173),(1605,14295679157),(1613,1080992568865448047),(1626,9298023806541174374463),(1644,1085491218744877215),(1648,116559507365945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2419981 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2e340a486d30019 0x1263288043171e 0x9402d8b2500c1 0x29a450283450972) (w 0xdc4080831103a2 0x1dc4014885b0b0a 0x20f439e897915c2 0x248439d89490bb2)) (q (w 0x216443686090e86 0x57c18883be804b 0x182439d8949029a 0x219401580248053) (w 0x7c000880b050e 0x3b2012c0210046 0x124458402b81e6 0xc426888f0056))) (q (q (w 0x31a015c37d0b8e 0x13bc23f86d50502 0x2654041802a809b 0x176304873d12f2) (w 0x210402680491089 0xac27785d900ba 0x25243a189210006 0x25e44ca873b0df6)) (q (w 0x25a015c6090e7a 0xfbc2f685ef08de 0x14c4dd405d8ca2 0x812029c8a1109a) (w 0x26ec1b88211045e 0x255c35288430b0a 0x17640e385c70106 0x18c015805309de)))) (q (q (q (w 0x1cec4a487431242 0x25e44ca87450ce6 0x4304873d12ae 0x39400c82788057) (w 0x213439f817d16a2 0x2142029c6a511c2 0xac02984410106 0x25e44ab897f132a)) (q (w 0x8c01286090e7a 0xae0318001003e 0x19dc35e801b0389 0x2d44352836b02ca) (w 0x25e40be896112ae 0x10c297805c8037 0x256c1be801b0092 0xc44b89950e86))) (q (q (w 0x258447789f90aa2 0x25e4472885502fa 0x5f407786090e7a 0x25e44bf802b10aa) (w 0x403186090e7a 0x6e0128023003e 0x1c745c2805f00fd 0x1b642ec82150d56)) (q (w 0x25ec313812b05ce 0x1e6462f88e9020a 0x25243a189210e7a 0x238c47886090e76) (w 0x33641f7401f8042 0x8e01088b704be 0x25344bd812b00cd 0x8c47682511316))))) (q (q (q (q (w 0x71c00f873d0f32 0x252447887431242 0x238c27786090e76 0x8aa011c021037a) (w 0x248439e84ef00fe 0x192012c6090e86 0xa4c49985090216 0x9fc0bb8b77015a)) (q (w 0xae01084ef0f32 0x17640e385850049 0x1cec4a487431242 0x171c01584ef0c12) (w 0x25fc4bc886b0f32 0x229c29986090e7a 0x2a403840258042 0x25344c2897b0256))) (q (q (w 0x229c01288ed04a2 0x71c2ec801f0046 0x1d0c39d89211292 0x1e6400d81bd0c12) (w 0x238c27788f110d6 0x237a00fc0210002 0x43c6886501ae 0x25e43bf4023803e)) (q (w 0x8c012c6090e7a 0x8e00f803700c6 0xae0c681eb1811 0x12641d806f1171) (w 0x223c41986510055 0x4432801b0006 0x144176402b803e 0x56c00884e10292)))) (q (q (q (w 0x4602180b507de 0xae304802b0e79 0x15a41b882d916e1 0x255c56f84ef0bb2) (w 0x14c18383be80a7 0x25243a189210e7a 0x141a029c6090e76 0x1762b6860f041e)) (q (w 0x17e304809d10b9 0x31ec18d84750a95 0x1bec026805e80cb 0x25243a189210bb2) (w 0x13bc304873d0e76 0xc008888680cf 0x25e44ca806700be 0x4304873d013a))) (q (q (w 0x6c1388651003e 0x6a008c02b0046 0x129a008c0110092 0x252407381870802) (w 0x18244bd873b00d6 0x2a9414080470982 0xc0c31983490daa 0x5dc4a4867304ee)) (q (w 0x119c39d874512e2 0xc36889790c12 0x25fc1868b891396 0x114392818b02ca) (w 0x15ac1b581ad0d3a 0x255c352878d120e 0x219445085c700c6 0xfbc09240238002)))))) (q (q (q (q (q (w 0x8c13c80430202 0x223c46f85510ad6 0x272c35289071376 0xc343c689570006) (w 0x268c00088651142 0x4400f800111ca 0xa4026885a8047 0x25e44ab805d0df6)) (q (w 0x17640e3873d0ad2 0x25243a1892109de 0x2812015c6090e76 0x1b418886bf0efa) (w 0x13bc2ec81c706fe 0x74429a80408093 0x19cc02481210696 0x25e44ab805d0e8a))) (q (q (w 0x71c39e856909de 0x1cec4a487431242 0x37400640418c12 0x56c25e81490c52) (w 0x22144518043016a 0x10442d800303f2 0x1cf42e381bd0056 0xae304873b1292)) (q (w 0xf644b582370339 0x11fc33a86d5008e 0x1d0c490873d09de 0x1140c586ad0c12) (w 0x25e402e81bd06d6 0x255c483856b09de 0x32022c6090e7a 0xfbc0a4888301ee)))) (q (q (q (w 0x11405a804302b6 0x22a400181fb112e 0x255c4ca802b10da 0x8c304873d12f2) (w 0x7c00d80010022 0x6447240118042 0x24ac04a401991c2 0x4d409f833d063a)) (q (w 0x1624091876b0d76 0xeac20e8a270b9e 0x43c00c82790196 0x158439f880f0c1e) (w 0x238447288df1406 0x25243a18a1f037a 0x1ce44ab86a50e76 0x25e44ca81f90006))) (q (q (w 0x6601086090e7a 0x17644bc89950099 0xf64023402389de 0x62c06886d50252) (w 0x24844bf837f02be 0x1cec37d89490e86 0x15a427789570d4a 0x4f2015c6090e7a)) (q (w 0x157401a813501c6 0x20dc0a0815706ee 0x574072855102ea 0xac18a8a050c1e) (w 0x1104473897f12ae 0x1ce44bc899503f2 0x84304873d0006 0x25243a189210046))))) (q (q (q (q (w 0x182439e873b0df6 0x6041dd40238032 0x183c1708177021e 0x158439f85d512c2) (w 0x1cf44ab86a512f2 0x203a015c4ef0c12 0xac47780410046 0x1cf44bc89950032)) (q (w 0x7c008880b0c12 0x84000801b037a 0x66301887a8023 0x2bf200dc01d0021) (w 0x25e44ab8933051e 0x33c07f89a309de 0x64019801b006e 0x175200ec0010022))) (q (q (w 0x11fc301887f0ac2 0x4067801901fe 0x268c00d8011003a 0x15cc02d40018072) (w 0x6632880648023 0x225200dc56d0859 0x8445b401d8042 0x8e01088f0803f)) (q (w 0x23b2015c02111c5 0x8441c40418042 0x11e010886a808b 0x194a024c021114d) (w 0x843cc404d8042 0x17e0108cb480b7 0x317a032c0211909 0x842c940678042)))) (q (q (q (w 0x1be010880a80d7 0x2822038c0210a15 0x844c940798042 0x1fe01084d280fb) (w 0x1ce2040c02104a1 0x8402a40838042 0x1bec26283dc8043 0x4b406a40559292)) (q (w 0x74a048c043016a 0xf4044821d13a2 0xd9a044c4770a52 0x256604806103de) (w 0x13b204bc05f16c5 0x17240ab863708de 0x276328800100b2 0x1d6441580850c49))) (q (q (w 0x15441f78018810b 0x7e40d28353106a 0x6fc138807b0042 0x1da402282b50ca2) (w 0x2142d4882a8033 0x194402c84ef0032 0x40df809f013a 0x27c04e88331076)) (q (w 0x6601c8001037e 0x8600c808b0071 0x164031808910b9 0x8454580190072) (w 0x6441140218002 0x402c86030042 0x1d5200cc0010126 0x6fc000402181be))))))) (q (q (q (q (q (q (w 0x2262638aa6810b 0x3c096813100c1 0x8ac25283d702b2 0x1422045c1bd11c2) (w 0x1b3438885071602 0x22c00481770532 0x71c04482150dd2 0xc38a875907b6)) (q (w 0xe4041807904fa 0x2384277806310d2 0x2600c88ef116a 0xa3403189790941) (w 0x3c098802080f3 0x127438483d7025a 0x17f403c86fd0eb2 0xf40ab80590032))) (q (q (w 0x18c01c870d0182 0x342c4858080f3 0x125c09689890117 0x21a40fc86d511ce) (w 0x24e00c84ef0f2a 0x1c24312812d0115 0x1d644f980928117 0x13bc03c808b0eb6)) (q (w 0xe445a82c911c2 0xd4c00c8869106e 0x8203cc00100b2 0x12f43978c0903aa) (w 0xad4004835300f2 0x28c03482c9007a 0x16403188b50a02 0xe4000883702ae)))) (q (q (q (w 0x6a004c01911de 0xb8c3a8881b06d6 0x5a402b85ff0b3a 0x11fc25f84ef04fa) (w 0xeb400980348037 0x255c2b48c5b0016 0x1d52009c01912f2 0xf5c04d800f002a)) (q (w 0x1bf43ac849d01d2 0x8623f84bf0182 0x1b54146828b0025 0x6c63883530042) (w 0x1e54477800908fe 0x1c3401e88e109de 0x1a40ab85010592 0x21a441b8063116a))) (q (q (w 0x6401c800100b2 0x21400080590c06 0x1dba004c01910d2 0x4b400640138866) (w 0x5ac252400d8086 0x131424c85170a22 0x1d64312834d0112 0x163c1cb80030e2a)) (q (w 0x415d80090032 0x2844c3401b81fe 0x125c240848302ee 0x28a42ff812712c2) (w 0x158440d87510ea6 0x1e74001871509de 0x2400d8897055e 0x6e07f80010576))))) (q (q (q (q (w 0x25201ac4410011 0x15e006812d12e6 0x93c4b98c0916c1 0x1a402b81b70b96) (w 0x15840d287291172 0x2400c806309de 0x6c0df883b06a6 0xd401c800100b2)) (q (w 0xa444ec401b81fe 0x7f43a8860f0516 0x6c23f84ef0ac2 0x1ba00dc0090002) (w 0x6e00c801b019e 0x1dcc003862300a9 0x7b4103802d0132 0x172c01d858d009e))) (q (q (w 0x5fc0bb81230b9e 0x1bb406080a30532 0x140435d86f50d72 0x1b410a823b0e1a) (w 0x1b2c36788b10422 0x13144b480891452 0x1ca43ac87510e96 0x1f413e80031606)) (q (w 0x55c15d837d111e 0x21944198059037e 0x6c2b080390002 0x131c1ce40038012) (w 0x131404587230f2e 0x7e439487590b96 0x15843c688df1936 0x29a016c04305b6)))) (q (q (q (w 0x4b41bc80cd00ee 0x55c1be802d001a 0x54055400d86a6 0x237c17c87271846) (w 0x844ab81f90c1e 0xf428080690592 0x21943c680190e1a 0x34458835302ae)) (q (w 0x6403185610006 0x6fc41982b50012 0xe4000805910ca 0x180c47240038036) (w 0x402c801b0006 0x125c24a8a228007 0x1c544c540098056 0x2449c8a950932))) (q (q (w 0x6402080810046 0xac277804704fa 0x192420f8012801b 0x55c0008059001a) (w 0xc00e80030072 0x2c1ec81aa801b 0x141c032856300ae 0x644bc86d5051a)) (q (w 0x2e277805900c6 0x1c543ac8b0f00e1 0xac02d80690016 0x180c04080230012) (w 0x11c000800d00b2 0x6402080630072 0x214001801f0006 0xc0228003008e)))))) (q (q (q (q (q (w 0xe00080590c0a 0xe001809f0001 0x33a004c01900de 0x16430280090006) (w 0xe14480018002 0x1dfa004c99f0001 0x614100400b8ac2 0x183a006c0010312)) (q (w 0x255c02e8a070776 0x182439e897909de 0xdc1f785f28027 0x194415f807b0aa2) (w 0x209a00ac001031e 0xe4444800107d2 0x12f40f140198106 0x6e1a286370c52))) (q (q (w 0x17ac13480510275 0xdc09682bf002a 0x267c00d88370002 0x4c01b84410072) (w 0x14c2b4873b1292 0x182439e8979132a 0x63c04340138002 0x230c00088bd0ca2)) (q (w 0x4e00c84410026 0x1440c885c30549 0x1f8c53485eb0002 0x40968637057e) (w 0x41f4883a802b 0x2584088860e8037 0x237400d88ef0ac2 0x182439e897912ae)))) (q (q (q (w 0x4c46380010026 0x3184214827a8027 0x158430782f90776 0xe400a88e10e7e) (w 0x255c0468adf11be 0xafc304873d12f2 0xe200ac0010f1a 0x22c4419801b8ef6)) (q (w 0x1e34304830511c2 0x4c47288bf002a 0x3f400040138032 0x4e0098606802b) (w 0x4009899f0089 0x209a009c013015e 0x74200cc001133e 0x267c414801f868e))) (q (q (w 0x265400c808906fe 0x1cf44bc895700ba 0x252427787431242 0x400986090e76) (w 0xdfc00f889a8033 0x17400c88890112 0x255c4908949132a 0x1cf43a1873b12f2)) (q (w 0x6600984ef0c12 0x28845b1856b04f1 0x7c4ab894915be 0x182417e873d0e76) (w 0x1e3444788a1163e 0x200cc0130032 0x6446380190d4e 0x15d456180748033))))) (q (q (q (q (w 0x4d4028843d091a 0x19c057800102ce 0x287404b84bd0b12 0x10439d894915ea) (w 0x12402f894d0c12 0x64015801d0046 0xdc01240138026 0x20ca00cc0130066)) (q (w 0x400c88d507d2 0x22ac018882c803b 0x76000801d0026 0xdc4ab83911111) (w 0x640098033003a 0x2f6c45040199346 0xcc01b8019111e 0x2ba00cc01d0026))) (q (q (w 0x11400c801d8012 0x409b88370032 0x1cf44bc800a8033 0x4c30186090032) (w 0x2e009860310f6 0x2e00583ed0025 0x2e0058045003a 0x182009c3010bed)) (q (w 0x209200cc0010396 0x2c302801f826e 0x24415400b8002 0x8e51280008043) (w 0xe405e83e91155 0x4c00040258002 0xae012882a8027 0x9401580131059)))) (q (q (q (w 0x6c45540138072 0x6e000803907d2 0x3c1958c6d1741 0x2e3c00a80170f86) (w 0xe441680010ca2 0x20ac009801b007e 0x3e000801f0036 0x340d1826d03bd)) (q (w 0x20ac01180fd000a 0xad4002c001133e 0x12c01c400d8016 0x344168001001a) (w 0x4e670889a801b 0x2c00682290012 0x322c000400b801e 0x2c007c875001b))) (q (q (w 0x2e000801f0c0a 0x22aa00bc00910e9 0x405e801f933e 0x181444880448047) (w 0x24412883b0016 0x94005806a804b 0x20b400081370c0a 0x34301800b804a)) (q (w 0x241f6400d905a 0x2e006800b004b 0xd4c1d180bb11ed 0x9c00082cd0632) (w 0x8c00584ad009a 0x4da006c0010036 0x4005802302a2 0x52c0c9400d801a)))))))) (q (q (q (q (q (w 0x2ec15483a10166 0x242c1ac8b4d0ebe 0x4166831901fe 0x2c00d8023001a) (w 0x44cf88bc801b 0x2e2c03980ca8037 0x406d81368047 0x7c000401b8036)) (q (w 0x8c307401b8036 0x7e0058091006e 0x255c00f80910769 0x2c304873d12f2) (w 0xe400d800d0026 0x6200fc0170012 0x14642ef82230646 0x12d401440198002))) (q (q (w 0x211c00988bf0382 0x8e44d84b70f02 0x24844a4808f06fd 0x1cf43a1873b0426) (w 0x18245038a050622 0x4c44d88bf0f02 0x64463800d0046 0x7c00d800b0c0a)) (q (w 0x84455400d802e 0x9400e800d0027 0x661608000801b 0x200dc3190001) (w 0xc342401d8542 0x7e5ca80008007 0x2010cc030001 0x34035400198c2)))) (q (q (q (w 0x2443a86030012 0x20cc004c0170c0a 0x5e05c8608801b 0x2441280190009) (w 0x3a002c00900fe 0x16002800f8c06 0x1400cc0091059 0x23dc3af8000800b)) (q (w 0x2c30380018036 0xaac00e401b800a 0xbd4179875f0042 0x4600880b5003e) (w 0x5d4403802f16dd 0xf145dc85090aa2 0xc0c36a8003000e 0x58402e818b0dd2))) (q (q (w 0xb6c415801509de 0x255c4bc80090016 0x69a001c4b9096e 0x5440383ef0266) (w 0x2654001400788ee 0x1824006873d12f2 0x1400880090452 0x4a001c00b0036)) (q (w 0xc5038551000e 0x241148039007e 0x20b4005801b000a 0xe004807f0012) (w 0x1400480011049 0x8a400b40018016 0xdc00280090002 0x3c00c8003146e))))) (w 0x2430288248003 0x480450002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h43 h44 h50 h52 h58 h59 h60 h61 h64 h107 h110 h114 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u42 := (R u60 (R u44 (R u43 Z2226 43) 44) 60)
  have u48 := (R u60 (R u44 (R u43 Z2229 43) 44) 60)
  have u36 := (R u60 (R u44 (R u43 Z2231 43) 44) 60)
  have u12 := (R u60 (R u44 (R u43 Z2233 43) 44) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2419981 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3993 u42 42),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1051 u69 69),Z1863,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4075 u27 27),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1226 57),(R u57 (R u43 Z2078 43) 57),Z3376⟩,⟨Z633,Z1487,(R u50 Z2548 50),Z3735⟩,⟨Z866,(R Z1610 u64 64),(R Z2801 u114 114),(R Z3917 u42 42)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4015 u12 12),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1099 70),(R u6 Z1914 6),Z3211⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4096,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1317 u89 89) u122 122),Z2280,Z3488⟩,⟨(R u7 Z694 7),Z1512,(R Z2643 u113 113),Z3817⟩,⟨Z925,Z1634,Z2829,Z3939⟩⟩,⟨⟨⟨Z189,Z4034,Z189,Z189⟩,(R u71 Z1146 71),(R u7 Z1968 7),Z3293⟩,⟨⟨Z474,(R Z4118 u42 42),Z474,Z474⟩,Z1403,Z2396,Z3555⟩,⟨Z735,Z1532,Z2729,Z3861⟩,⟨Z953,Z1693,Z2854,(R Z3955 u36 36)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4054,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1191,Z2005,Z3319⟩,⟨⟨Z580,Z4154,Z580,Z580⟩,Z1439,Z2471,Z3619⟩,⟨Z792,Z1569,(R u50 Z2764 50),Z3899⟩,⟨Z1000,Z1775,Z2898,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3999 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1069 6),Z1881,(R (R u60 (R (R (R Z3074 u52 52) u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4079 u42 42),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1269,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z3384⟩,⟨(R u6 Z648 6),Z1492,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3763⟩,⟨Z882,Z1616,Z2806,(R Z3923 u48 48)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4019 u12 12),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1105,(R u6 Z1923 6),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z450,Z4101,Z450,Z450⟩,(R Z1321 u122 122),Z2317,Z3500⟩,⟨(R u7 Z703 7),Z1517,Z2692,Z3827⟩,⟨Z931,Z1638,Z2836,(R Z3943 u12 12)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4039,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1155 71),(R u7 Z1976 7),Z3300⟩,⟨⟨(R Z522 u107 107),(R Z4132 u48 48),(R Z522 u107 107),(R Z522 u107 107)⟩,Z1409,Z2410,Z3564⟩,⟨Z769,Z1543,(R (R Z2748 u113 113) u125 125),Z3868⟩,⟨(R Z977 u52 52),Z1721,(R (R Z2880 u52 52) u64 64),Z3961⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4059,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1198,Z2039,Z3327⟩,⟨⟨(R Z602 u5 5),Z4160,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1454 u61 61),(R Z2485 u110 110),Z3635⟩,⟨(R u1 Z806 1),Z1573,Z2768,(R Z3903 u12 12)⟩,⟨Z1004,Z1828,Z2904,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4005,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1076 6),Z1889,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4085,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1280,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3390⟩,⟨(R u70 Z661 70),Z1497,(R (R Z2615 u52 52) u59 59),Z3780⟩,⟨(R Z896 u114 114),Z1620,Z2812,Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4024 u12 12) u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1122 7),(R u70 Z1938 70),Z3245⟩,⟨⟨Z457,(R Z4107 u36 36),Z457,Z457⟩,(R u123 Z1368 123),(R (R Z2326 u110 110) u125 125),Z3512⟩,⟨(R u71 Z720 71),Z1522,(R (R Z2699 u114 114) u124 124),Z3833⟩,⟨Z939,(R u1 Z1647 1),Z2840,Z3947⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4044,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1172,(R u71 Z1993 71),Z3310⟩,⟨⟨Z554,Z4138,Z554,Z554⟩,Z1418,Z2418,Z3591⟩,⟨Z777,(R Z1555 u27 27),Z2753,Z3876⟩,⟨Z984,(R Z1743 u114 114),Z2888,Z3967⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4064 u27 27),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1207,Z2048,Z3335⟩,⟨⟨Z613,Z4167,Z613,Z613⟩,(R (R Z1476 u89 89) u125 125),(R u57 (R u50 Z2493 50) 57),Z3663⟩,⟨(R u65 Z830 65),Z1579,Z2781,Z3907⟩,⟨Z1034,Z1841,Z2908,(R Z3985 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1091 70),(R Z1900 u69 69),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z386 1),(R Z4090 u36 36),(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1294 u58 58),(R u44 (R u43 Z2175 43) 44),Z3441⟩,⟨(R u70 Z673 70),Z1508,(R u123 Z2625 123),Z3789⟩,⟨Z905,Z1626,Z2817,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4030 u12 12),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1130 7),(R u70 Z1950 70),(R u123 Z3256 123)⟩,⟨⟨Z466,(R Z4112 u36 36),Z466,Z466⟩,(R u60 Z1388 60),Z2339,Z3524⟩,⟨(R u71 Z727 71),Z1528,(R Z2722 u61 61),Z3854⟩,⟨Z949,(R u65 Z1670 65),Z2846,Z3951⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4049,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1186,(R u71 Z2000 71),(R Z3315 u124 124)⟩,⟨⟨(R Z575 u108 108),(R Z4143 u48 48),(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1426 u124 124),(R Z2433 u107 107),Z3610⟩,⟨Z786,Z1564,(R u50 Z2759 50),Z3882⟩,⟨Z995,(R u43 Z1760 43),Z2892,Z3971⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z4069 u27 27) u48 48),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1214,Z2059,Z3353⟩,⟨Z622,Z1481,(R u57 Z2502 57),Z3696⟩,⟨Z856,Z1584,Z2788,Z3913⟩,⟨Z1041,(R Z1849 u108 108),(R u57 Z2926 57),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3994 u42 42),(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1053 u69 69),(R Z1874 u5 5),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z315,(R Z4076 u27 27),Z315,Z315⟩,(R u57 Z1234 57),(R u57 (R u43 Z2080 43) 57),Z3378⟩,⟨(R u6 Z638 6),Z1488,(R u50 Z2560 50),Z3746⟩,⟨Z872,(R Z1612 u64 64),(R Z2802 u114 114),(R Z3918 u42 42)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4016 u12 12),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1100 70),(R u6 Z1915 6),Z3231⟩,⟨⟨Z421,Z4097,Z421,Z421⟩,(R (R Z1318 u89 89) u122 122),Z2283,Z3491⟩,⟨(R u7 Z695 7),Z1513,Z2679,Z3823⟩,⟨Z926,Z1635,Z2833,Z3940⟩⟩,⟨⟨⟨Z190,Z4035,Z190,Z190⟩,(R u71 Z1150 71),(R u7 Z1971 7),Z3294⟩,⟨⟨Z501,(R Z4119 u42 42),Z501,Z501⟩,Z1404,Z2398,Z3557⟩,⟨Z739,Z1533,Z2736,Z3862⟩,⟨(R Z973 u52 52),(R u50 Z1699 50),Z2855,(R Z3956 u36 36)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4055 u48 48),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1193,Z2011,Z3320⟩,⟨⟨Z590,Z4156,Z590,Z590⟩,(R Z1450 u61 61),(R (R Z2482 u108 108) u110 110),Z3620⟩,⟨(R u1 Z795 1),Z1570,(R u50 Z2765 50),Z3900⟩,⟨Z1001,Z1778,Z2900,Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4000 u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1071 6),Z1883,Z3158⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4081,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1270,(R (R (R Z2165 u105 105) u108 108) u110 110),Z3385⟩,⟨(R u6 Z650 6),Z1493,(R (R u50 Z2566 50) u58 58),Z3775⟩,⟨Z892,Z1617,Z2807,(R Z3924 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4020 u12 12) u36 36),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1116 7),(R u6 Z1924 6),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z451,(R (R Z4102 u36 36) u42 42),Z451,Z451⟩,(R u123 Z1355 123),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3501⟩,⟨(R u7 Z706 7),Z1518,(R (R Z2694 u114 114) u124 124),Z3828⟩,⟨Z933,Z1639,Z2837,(R Z3944 u12 12)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4040 u48 48),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1156 71),(R u7 Z1978 7),Z3304⟩,⟨⟨(R Z524 u107 107),Z4134,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1412,Z2411,Z3566⟩,⟨Z771,Z1544,(R Z2750 u125 125),Z3873⟩,⟨Z978,Z1724,(R (R Z2881 u52 52) u64 64),Z3962⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4061,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1200,Z2042,Z3328⟩,⟨⟨Z609,Z4161,Z609,Z609⟩,Z1457,(R Z2486 u108 108),Z3641⟩,⟨(R u1 Z808 1),Z1575,(R u50 Z2770 50),(R Z3904 u12 12)⟩,⟨(R Z1025 u5 5),Z1829,Z2905,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1077 6),Z1890,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4086,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1291 u58 58),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3413⟩,⟨(R u70 Z664 70),Z1499,(R (R Z2616 u52 52) u59 59),Z3784⟩,⟨(R Z897 u114 114),Z1621,Z2813,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4026 u12 12),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1124 7),(R u70 Z1941 70),Z3247⟩,⟨⟨Z459,(R Z4108 u36 36),Z459,Z459⟩,(R Z1369 u89 89),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3517⟩,⟨(R u71 Z721 71),Z1523,Z2700,Z3835⟩,⟨Z942,(R u1 Z1649 1),Z2841,Z3948⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4046,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1174,(R u71 Z1994 71),(R Z3311 u124 124)⟩,⟨⟨Z558,Z4139,Z558,Z558⟩,(R Z1423 u124 124),Z2422,Z3593⟩,⟨Z778,Z1561,(R u50 Z2754 50),Z3877⟩,⟨Z986,(R Z1744 u114 114),Z2889,Z3968⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z4065 u27 27) u36 36),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1210,Z2049,Z3339⟩,⟨Z616,(R (R Z1477 u89 89) u125 125),(R u57 (R u50 Z2496 50) 57),Z3668⟩,⟨(R (R Z840 u89 89) u113 113),Z1581,Z2782,Z3908⟩,⟨Z1035,(R Z1846 u108 108),Z2909,(R Z3986 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4012,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1093 70),(R Z1901 u69 69),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z396 65),(R Z4091 u42 42),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1295 u58 58),(R u43 Z2181 43),Z3443⟩,⟨(R u70 Z676 70),Z1509,(R u123 Z2629 123),Z3791⟩,⟨Z911,Z1627,Z2819,Z3936⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4031 u12 12),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u71 Z1139 71),(R Z1952 u110 110),Z3257⟩,⟨⟨Z468,(R Z4114 u42 42),Z468,Z468⟩,(R u60 Z1390 60),(R (R Z2351 u42 42) u48 48),Z3545⟩,⟨(R u71 Z729 71),Z1529,(R Z2724 u61 61),Z3858⟩,⟨Z950,(R u65 Z1673 65),Z2847,Z3952⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4050,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1187,(R u71 Z2002 71),(R Z3316 u124 124)⟩,⟨⟨(R Z577 u108 108),(R Z4145 u48 48),(R Z577 u108 108),(R Z577 u108 108)⟩,Z1428,(R Z2434 u107 107),Z3611⟩,⟨Z787,Z1565,(R u50 Z2760 50),Z3883⟩,⟨Z997,(R u43 Z1763 43),Z2893,Z3972⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4071 u27 27),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1215,Z2060,Z3372⟩,⟨Z625,Z1482,(R u57 Z2503 57),Z3716⟩,⟨(R u50 Z858 50),Z1585,Z2793,Z3914⟩,⟨Z1043,(R Z1850 u108 108),(R u57 Z2927 57),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3997,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1057,(R Z1875 u5 5),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4077,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1235 57),(R u57 Z2081 57),Z3380⟩,⟨(R u6 Z642 6),Z1490,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3749⟩,⟨Z873,(R Z1613 u64 64),(R Z2804 u114 114),Z3921⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4017 u12 12) u27 27),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1102 70),(R u6 Z1918 6),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z443 u12 12) u42 42),Z4098,(R (R Z443 u12 12) u42 42),(R (R Z443 u12 12) u42 42)⟩,(R (R Z1319 u89 89) u122 122),(R Z2297 u61 61),Z3495⟩,⟨(R u7 Z700 7),Z1514,Z2680,Z3824⟩,⟨Z928,Z1636,Z2834,Z3941⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4036 u36 36),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1152 71),(R u7 Z1973 7),Z3298⟩,⟨⟨Z503,(R Z4121 u42 42),Z503,Z503⟩,Z1406,(R u43 Z2399 43),Z3560⟩,⟨(R (R Z761 u12 12) u48 48),Z1534,Z2742,Z3864⟩,⟨(R Z975 u52 52),(R (R Z1715 u36 36) u42 42),Z2857,(R Z3957 u42 42)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4057,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1194,(R (R Z2033 u36 36) u48 48),Z3321⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,(R Z1451 u61 61),(R (R Z2483 u108 108) u110 110),Z3632⟩,⟨(R u1 Z798 1),Z1571,(R u50 Z2766 50),Z3901⟩,⟨Z1002,(R Z1797 u107 107),Z2901,(R Z3979 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1073 6),Z1884,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4082 u48 48),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1271,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),Z3386⟩,⟨(R u6 Z651 6),Z1494,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3776⟩,⟨(R Z894 u114 114),Z1618,Z2808,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4021 u12 12) u42 42),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1118 7),(R u6 Z1925 6),(R u123 Z3242 123)⟩,⟨⟨Z453,(R Z4104 u36 36),Z453,Z453⟩,Z1365,(R (R Z2324 u105 105) u110 110),Z3505⟩,⟨(R u71 Z714 71),Z1519,(R (R Z2695 u114 114) u124 124),Z3829⟩,⟨Z935,Z1640,Z2838,Z3945⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4042,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1158,(R u71 Z1988 71),Z3305⟩,⟨⟨(R Z525 u107 107),Z4135,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1413,Z2412,Z3568⟩,⟨Z772,Z1549,(R (R Z2751 u113 113) u125 125),Z3874⟩,⟨Z981,Z1730,(R (R Z2884 u52 52) u64 64),(R Z3963 u48 48)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4062,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1202,Z2043,Z3331⟩,⟨⟨Z610,Z4163,Z610,Z610⟩,Z1462,(R (R Z2487 u108 108) u110 110),Z3645⟩,⟨(R u65 Z821 65),Z1576,(R u50 Z2771 50),Z3905⟩,⟨(R Z1027 u5 5),Z1837,Z2906,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1086 70),Z1892,Z3199⟩,⟨⟨Z368,Z4088,Z368,Z368⟩,(R Z1292 u58 58),(R u44 (R u43 Z2171 43) 44),Z3415⟩,⟨(R u70 Z667 70),Z1500,(R (R Z2618 u52 52) u59 59),Z3786⟩,⟨Z898,Z1622,Z2814,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4027 u12 12),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1127 7),(R u70 Z1944 70),(R u123 Z3254 123)⟩,⟨⟨Z460,(R Z4109 u36 36),Z460,Z460⟩,Z1375,(R (R Z2328 u105 105) u125 125),Z3519⟩,⟨(R u71 Z723 71),Z1525,Z2707,Z3837⟩,⟨Z947,(R u1 Z1650 1),Z2844,(R Z3949 u27 27)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4047,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1181,(R u71 Z1997 71),(R Z3312 u124 124)⟩,⟨⟨Z564,(R Z4141 u48 48),Z564,Z564⟩,(R Z1424 u124 124),Z2424,Z3596⟩,⟨Z781,Z1562,Z2755,Z3880⟩,⟨Z987,(R Z1745 u114 114),Z2890,Z3969⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z4066 u27 27) u42 42),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1212,Z2051,Z3341⟩,⟨Z618,(R (R Z1479 u89 89) u125 125),(R u57 (R u50 Z2497 50) 57),Z3689⟩,⟨Z845,Z1582,Z2783,(R Z3910 u27 27)⟩,⟨Z1037,(R Z1847 u108 108),Z2910,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4013,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1095 70),Z1905,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z399 65),Z4093,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1307,(R (R u43 Z2196 43) u59 59),Z3446⟩,⟨(R Z682 u110 110),Z1510,Z2639,Z3803⟩,⟨(R Z919 u27 27),Z1628,Z2823,Z3937⟩⟩,⟨⟨⟨Z187,Z4032,Z187,Z187⟩,(R u71 Z1142 71),(R u7 Z1965 7),(R Z3261 u125 125)⟩,⟨⟨Z469,(R (R Z4115 u42 42) u48 48),Z469,Z469⟩,(R u60 Z1393 60),Z2382,Z3546⟩,⟨(R u71 Z730 71),Z1530,(R Z2725 u61 61),Z3859⟩,⟨Z951,(R u65 Z1679 65),Z2850,Z3953⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4051 u36 36),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1189,(R u71 Z2003 71),Z3317⟩,⟨⟨(R Z578 u108 108),(R Z4146 u48 48),(R Z578 u108 108),(R Z578 u108 108)⟩,Z1429,Z2469,Z3613⟩,⟨Z789,Z1566,Z2761,Z3884⟩,⟨Z998,(R Z1769 u36 36),Z2896,Z3975⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4072 u27 27),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1223 57),Z2061,Z3373⟩,⟨(R Z627 u69 69),Z1485,(R u57 Z2505 57),Z3718⟩,⟨(R u50 Z860 50),Z1587,Z2794,(R Z3915 u36 36)⟩,⟨Z1045,(R Z1851 u108 108),(R u57 Z2928 57),(R Z3991 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3998,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1063 6),Z1880,(R (R u123 (R Z3050 u107 107) 123) u124 124)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4078 u36 36),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1237 u27 27),(R u57 Z2083 57),Z3382⟩,⟨(R u6 Z644 6),Z1491,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3756⟩,⟨Z876,Z1615,(R Z2805 u114 114),Z3922⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4018 u12 12),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1103 70),(R u6 Z1920 6),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z448,Z4100,Z448,Z448⟩,(R (R Z1320 u89 89) u122 122),(R Z2302 u61 61),Z3498⟩,⟨(R u7 Z701 7),Z1516,Z2683,Z3826⟩,⟨Z929,Z1637,Z2835,Z3942⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4037 u42 42),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1153 71),(R u7 Z1974 7),Z3299⟩,⟨⟨Z506,(R Z4122 u42 42),Z506,Z506⟩,Z1407,(R u43 Z2401 43),Z3563⟩,⟨Z768,Z1538,(R (R Z2747 u113 113) u125 125),Z3866⟩,⟨(R Z976 u52 52),Z1720,Z2859,(R Z3958 u42 42)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4058,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1196,Z2038,Z3325⟩,⟨⟨(R Z601 u5 5),Z4158,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1453 u61 61),(R (R Z2484 u108 108) u110 110),Z3633⟩,⟨(R u1 Z804 1),Z1572,Z2767,Z3902⟩,⟨Z1003,(R Z1798 u107 107),Z2903,(R Z3980 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1074 6),Z1886,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4084,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1274,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3388⟩,⟨(R u6 Z653 6),Z1496,Z2594,Z3778⟩,⟨(R Z895 u114 114),Z1619,Z2811,Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4023 u12 12),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1120 7),(R u70 Z1935 70),(R u123 Z3243 123)⟩,⟨⟨Z454,(R (R Z4105 u36 36) u48 48),Z454,Z454⟩,(R u123 Z1367 123),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3510⟩,⟨(R u71 Z717 71),Z1520,(R (R Z2697 u114 114) u124 124),Z3830⟩,⟨Z937,(R u1 Z1644 1),Z2839,Z3946⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4043,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1163,(R u71 Z1991 71),Z3306⟩,⟨⟨(R Z526 u107 107),Z4136,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1415,Z2416,Z3589⟩,⟨Z775,Z1550,(R (R Z2752 u113 113) u125 125),Z3875⟩,⟨Z983,(R Z1742 u114 114),(R (R Z2885 u52 52) u64 64),(R Z3964 u48 48)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4063 u27 27),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1204,Z2045,Z3333⟩,⟨⟨Z612,Z4164,Z612,Z612⟩,Z1468,(R u57 (R u50 Z2490 50) 57),Z3661⟩,⟨(R u65 Z824 65),Z1578,Z2777,Z3906⟩,⟨Z1032,Z1838,Z2907,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4008,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1089 70),Z1895,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z373 1),Z4089,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1293 u58 58),(R u44 (R u43 Z2172 43) 44),Z3417⟩,⟨(R u70 Z670 70),Z1502,(R (R Z2619 u52 52) u59 59),Z3787⟩,⟨Z902,Z1623,Z2815,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4028 u12 12),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1129 7),(R u70 Z1947 70),(R u123 Z3255 123)⟩,⟨⟨Z463,(R Z4111 u36 36),Z463,Z463⟩,Z1386,Z2337,Z3521⟩,⟨(R u71 Z726 71),Z1526,(R Z2721 u61 61),Z3839⟩,⟨Z948,(R u1 Z1653 1),Z2845,(R Z3950 u27 27)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4048 u27 27),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1184,(R u71 Z1999 71),(R Z3313 u124 124)⟩,⟨⟨Z565,(R Z4142 u48 48),Z565,Z565⟩,(R Z1425 u124 124),(R Z2430 u107 107),Z3602⟩,⟨Z784,Z1563,(R u50 Z2758 50),Z3881⟩,⟨Z990,Z1746,Z2891,Z3970⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4068 u27 27),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1213,Z2054,Z3352⟩,⟨Z619,(R (R Z1480 u89 89) u125 125),(R u57 Z2499 57),Z3690⟩,⟨(R u50 Z854 50),Z1583,Z2787,Z3912⟩,⟨Z1039,Z1848,Z2911,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4014,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1097 70),(R u6 Z1912 6),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u65 Z405 65),(R Z4094 u48 48),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1312,Z2276,Z3470⟩,⟨Z686,Z1511,(R u123 Z2640 123),Z3805⟩,⟨(R Z924 u27 27),Z1629,Z2824,Z3938⟩⟩,⟨⟨⟨Z188,(R Z4033 u27 27),Z188,Z188⟩,(R u71 Z1144 71),(R u7 Z1967 7),Z3292⟩,⟨⟨Z472,(R Z4117 u42 42),Z472,Z472⟩,Z1402,(R u43 Z2394 43),Z3550⟩,⟨(R u71 Z732 71),Z1531,(R Z2726 u61 61),Z3860⟩,⟨Z952,(R (R Z1687 u105 105) u113 113),Z2853,Z3954⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4052 u42 42),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1190,(R u71 Z2004 71),Z3318⟩,⟨⟨(R Z579 u108 108),Z4153,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1430,Z2470,Z3616⟩,⟨Z790,Z1567,Z2762,Z3886⟩,⟨Z999,Z1773,Z2897,Z3976⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4073 u27 27),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1225 57),(R u57 (R u43 Z2076 43) 57),Z3375⟩,⟨(R Z628 u69 69),Z1486,(R u57 Z2506 57),Z3722⟩,⟨(R u50 Z863 50),(R Z1609 u64 64),(R Z2800 u114 114),(R Z3916 u36 36)⟩,⟨Z1048,Z1852,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z3992 u36 36)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
