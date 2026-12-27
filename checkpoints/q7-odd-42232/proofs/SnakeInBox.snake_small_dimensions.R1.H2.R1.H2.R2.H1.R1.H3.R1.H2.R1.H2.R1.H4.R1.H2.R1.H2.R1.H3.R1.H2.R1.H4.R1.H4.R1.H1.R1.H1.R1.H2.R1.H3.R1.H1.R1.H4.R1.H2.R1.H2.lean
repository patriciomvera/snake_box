import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2454613 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12214255633) (lf 286725) (lf 286725)) (lf 1417261) (lf 120410282221763) (lf 69826438324271)) (node (node (lf 1187977) (lf 136351656640566) (lf 1187977) (lf 1187977)) (lf 12550824083) (lf 14698586323) (lf 141304358887647)) (node (lf 120407194820755) (lf 105016045559979) (lf 999919527894007962) (lf 3359031)) (node (lf 3557072931) (lf 1144019321196232862) (lf 7315677221) (lf 3383707))) (node (node (node (lf 565253) (lf 16644186232) (lf 565253) (lf 565253)) (lf 12684992677) (lf 100344827939109294114947140) (lf 140203773485231)) (node (node (lf 12013723795) (lf 128656283091016) (lf 12013723795) (lf 12013723795)) (lf 846777897163456660) (lf 120960574963860) (lf 3219847)) (node (lf 10537361557) (lf 8389107771) (lf 139103053766861) (lf 3162439)) (node (lf 127004935774371) (lf 14161600707) (lf 843817) (lf 14228168788))) (node (node (node (lf 630801) (lf 16912449560) (lf 630801) (lf 630801)) (lf 11745452199) (lf 7449731147) (lf 811059)) (node (node (lf 810733704834072708) (lf 139652339056726) (lf 810733704834072708) (lf 810733704834072708)) (lf 855784546461073558) (lf 991319) (lf 3260687)) (node (lf 86441664369572614550798358) (lf 139100906021037) (lf 8523603999) (lf 3490139)) (node (lf 89462576903014139050622984) (lf 118210990497987) (lf 131407546245291) (lf 196615))) (node (node (node (lf 647215) (lf 109963242962996) (lf 647215) (lf 647215)) (lf 3691421747) (lf 12396576851988690042896) (lf 208915598639164)) (node (lf 18143619768341) (lf 101717107974313) (lf 52232909905947) (lf 3227941)) (node (lf 2617548835) (lf 8523341855) (lf 778273) (lf 3359091)) (node (lf 58827831861283) (lf 110514274869385) (lf 68726792478797) (lf 15435874311)))) (node (node (node (node (lf 1204357) (lf 13422960712) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 129206509461699) (lf 16040943847)) (node (node (lf 1543675923) (lf 116560715481146) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608782356) (lf 14430134467) (lf 140754603065566)) (node (lf 981871590655615122) (lf 105015911276715) (lf 8389369947) (lf 3391803)) (node (lf 88253503491431971867082756) (lf 1441185969645944864) (lf 7449927751) (lf 3506559))) (node (node (node (lf 1613957) (lf 17046839422) (lf 1613957) (lf 1613957)) (lf 1433647) (lf 15906480331) (lf 17248936173)) (node (node (lf 7748434236364146507923) (lf 117661971955796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437233557518980268054) (lf 1761367) (lf 3449251)) (node (lf 14832378013) (lf 68723570860077) (lf 1135028616763703500) (lf 3408207)) (node (lf 100617059360931) (lf 8338874188302428700867) (lf 1621361843396739112) (lf 14630821978))) (node (node (node (lf 1286289) (lf 102265856147496) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 14027448519) (lf 1859763)) (node (node (lf 30238650343447) (lf 138553095848026) (lf 30238650343447) (lf 30238650343447)) (lf 3825655849) (lf 991317) (lf 3227925)) (node (lf 12819095707) (lf 851282596235411612) (lf 140202699612375) (lf 3408225)) (node (lf 97318121824393) (lf 127008023060679) (lf 131407411962027) (lf 12080701492))) (node (node (node (lf 1695889) (lf 126455917625396) (lf 1695889) (lf 1695889)) (lf 3959873587) (lf 1728595) (lf 141304224522429)) (node (lf 50031738724379) (lf 101717040857256) (lf 12765570287955624935450) (lf 3260715)) (node (lf 11208532131) (lf 69823216672799) (lf 876643) (lf 3252619)) (node (lf 129204361732267) (lf 110514207752328) (lf 15906726093) (lf 16643981319)))) (node (node (node (node (lf 1335431) (lf 14362484822) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 1053955576194228418) (lf 17114718439)) (node (node (lf 1812127763) (lf 128655343566906) (lf 1812127763) (lf 1812127763)) (lf 101716973740181) (lf 8043744303020015894674) (lf 141304359002361)) (node (lf 2214830107) (lf 855787295844221098) (lf 8389369941) (lf 3375425)) (node (lf 99517413531813) (lf 4765294659) (lf 131407143297191) (lf 11274616837))) (node (node (node (lf 1122439) (lf 12482723864) (lf 1122439) (lf 1122439)) (lf 7449485359) (lf 14832738501) (lf 17248919761)) (node (node (lf 29139004497941) (lf 136353669906516) (lf 29139004497941) (lf 29139004497941)) (lf 105015777091751) (lf 122609976533143) (lf 3178765)) (node (lf 8117414157133615939732) (lf 8389107765) (lf 1135028616360984732) (lf 3342673)) (node (lf 6715398561535624495238) (lf 117111478853827) (lf 59930565173291) (lf 15704563818))) (node (node (node (lf 1679517) (lf 119858042454056) (lf 1679517) (lf 1679517)) (lf 3288719401) (lf 16040714443) (lf 2097401)) (node (node (lf 100615985488019) (lf 138553901154406) (lf 100615985488019) (lf 100615985488019)) (lf 3825639449) (lf 598041) (lf 3277079)) (node (lf 14966841503) (lf 4228341815) (lf 140202699579599) (lf 3424615)) (node (lf 792726454291169416) (lf 127008023109831) (lf 1071986469458690218) (lf 13422362631))) (node (node (node (lf 1433759) (lf 139650057355316) (lf 1433759) (lf 1433759)) (lf 12282405043) (lf 5704933395) (lf 139104060407996)) (node (lf 10404368998033204142098) (lf 1531963) (lf 122610379350171) (lf 3244337)) (node (lf 11476983971) (lf 140200551866551) (lf 6913024067) (lf 3375485)) (node (lf 102816082649251) (lf 50033081294923) (lf 16980484301) (lf 17046683655)))) (node (node (node (node (lf 1597603) (lf 15436226662) (lf 1597603) (lf 1597603)) (lf 15906218155) (lf 5167996997) (lf 17114718383)) (node (node (lf 10134659219) (lf 116561655005256) (lf 10134659219) (lf 10134659219)) (lf 846777897163571364) (lf 12544200348022960848916) (lf 141304291885304)) (node (lf 6241394717) (lf 855786745484361882) (lf 68725718556701) (lf 3522881)) (node (lf 56628540153895) (lf 13624713411) (lf 130857387475110) (lf 12214902838))) (node (node (node (lf 756683911430455428) (lf 14630469656) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449600047) (lf 1695823) (lf 130857723101360)) (node (node (lf 99516339626131) (lf 126458199326806) (lf 99516339626131) (lf 99516339626131)) (lf 105015642742935) (lf 122060220711062) (lf 3293453)) (node (lf 6375612447) (lf 68723570810909) (lf 8523604059) (lf 3227993)) (node (lf 1384489) (lf 954875284410613892) (lf 13355938164705535475754) (lf 16912523388))) (node (node (node (lf 385041) (lf 138549740404776) (lf 385041) (lf 385041)) (lf 11879702697) (lf 8781650092566125297862) (lf 17181909176)) (node (node (lf 819742003734659206) (lf 139653681234026) (lf 819742003734659206) (lf 819742003734659206)) (lf 66524279119897) (lf 51133398278219) (lf 3277083)) (node (lf 270361) (lf 4228309039) (lf 1144036915530088606) (lf 3457387)) (node (lf 1400875) (lf 8486466157489704943750) (lf 1941613) (lf 14362001415))) (node (node (node (lf 139273) (lf 117659958689846) (lf 139273) (lf 139273)) (lf 12550856883) (lf 6107586627) (lf 210015244632126)) (node (lf 102814874558611) (lf 11584834534455804051482) (lf 999920078253867210) (lf 3391797)) (node (lf 15235113123) (lf 140200551833759) (lf 15504007331) (lf 3473789)) (node (lf 837765199746654370) (lf 12175256455500821782594) (lf 69826438324327) (lf 11274616849))))) (node (node (node (node (node (lf 548871) (lf 12215001142) (lf 548871) (lf 548871)) (lf 3288703019) (lf 129206375243971) (lf 69826438291535)) (node (node (lf 1319057) (lf 138550679928886) (lf 1319057) (lf 1319057)) (lf 6863008549520194945170) (lf 14295916739) (lf 141304358887615)) (node (lf 120409073901723) (lf 105016045559963) (lf 1810525) (lf 3408183)) (node (lf 29140078370853) (lf 1144019320927797406) (lf 892965) (lf 3408255))) (node (node (node (lf 1122437) (lf 16912449553) (lf 1122437) (lf 1122437)) (lf 15906218149) (lf 14027432139) (lf 140203773452495)) (node (node (lf 14161207443) (lf 136352864600136) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 117112082825364) (lf 3227907)) (node (lf 12684861595) (lf 33539064504365) (lf 139103053766813) (lf 3162443)) (node (lf 100617059377319) (lf 15235342531) (lf 991305) (lf 14362001413))) (node (node (node (lf 368669) (lf 17046683672) (lf 368669) (lf 368669)) (lf 12819226795) (lf 7449862223) (lf 679987)) (node (node (lf 954848892909928580) (lf 126458467762266) (lf 954848892909928580) (lf 954848892909928580)) (lf 1515577) (lf 712729) (lf 3293455)) (node (lf 10805829783) (lf 139100906021021) (lf 69825364451415) (lf 3539291)) (node (lf 97318121824421) (lf 127007083520195) (lf 130307900334251) (lf 1105944))) (node (node (node (lf 9961593105864873607174) (lf 116560312827956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959857203) (lf 14027448521) (lf 1711436585126035516)) (node (lf 1677910037) (lf 136901614297269) (lf 50033349713947) (lf 3457321)) (node (lf 2885984291) (lf 69823216705591) (lf 1585318752055590944) (lf 3391859)) (node (lf 10994520702001000833058) (lf 114912455614601) (lf 8389501005) (lf 15436144742)))) (node (node (node (node (lf 1335429) (lf 14227767313) (lf 1335429) (lf 1335429)) (lf 4094042157) (lf 129207314800843) (lf 17114718443)) (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (lf 11363446580124630417428) (lf 14430134419) (lf 140754603065534)) (node (lf 981886983952629915) (lf 105015911276699) (lf 6241869853) (lf 3440955)) (node (lf 95119098552483) (lf 1441185969377509408) (lf 61029808365607) (lf 3539327))) (node (node (node (lf 188423) (lf 11274616856) (lf 188423) (lf 188423)) (lf 3288719403) (lf 14027432133) (lf 16040960177)) (node (node (lf 1220629) (lf 119860995244116) (lf 1220629) (lf 1220629)) (lf 11437260579666835849238) (lf 52232641470487) (lf 3482023)) (node (lf 12684861589) (lf 68723570860061) (lf 995415378645057692) (lf 3178833)) (node (lf 127005338427555) (lf 1613893) (lf 1925227) (lf 15435874309))) (node (node (node (lf 1417361) (lf 109962437656616) (lf 1417361) (lf 1417361)) (lf 16040583343) (lf 14966989007) (lf 1728691)) (node (node (lf 47832447000599) (lf 139652607492186) (lf 47832447000599) (lf 47832447000599)) (lf 3825655833) (lf 696345) (lf 3277077)) (node (lf 14966579355) (lf 1135011022429847708) (lf 122610245099679) (lf 3490145)) (node (lf 101716168335497) (lf 118211393151171) (lf 131407411765419) (lf 12214255623))) (node (node (node (lf 1302663) (lf 128654940913716) (lf 1302663) (lf 1302663)) (lf 3691405347) (lf 5839167571) (lf 140754468831452)) (node (lf 50031738740763) (lf 136351858475188) (lf 12765561280206010400794) (lf 3309867)) (node (lf 11476967587) (lf 96114251522628260181950494) (lf 811075) (lf 3449251)) (node (lf 102815948431523) (lf 114362699792520) (lf 15906726061) (lf 16644104312)))) (node (node (node (node (lf 1597575) (lf 14630469649) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 1053962173398221003) (lf 16040911055)) (node (node (lf 5570224147) (lf 136351925076026) (lf 5570224147) (lf 5570224147)) (lf 99517816152213) (lf 1744981) (lf 17249067261)) (node (lf 1946378261) (lf 855787295844221082) (lf 6241820701) (lf 3408193)) (node (lf 774711505958748292) (lf 5033730115) (lf 130857387704518) (lf 11275378728))) (node (node (node (lf 1237127) (lf 13422362648) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 15906480325) (lf 17248919729)) (node (node (lf 46732801155093) (lf 138552693194836) (lf 46732801155093) (lf 46732801155093)) (lf 105015777091735) (lf 122060220809414) (lf 3195149)) (node (lf 1302559) (lf 8389107757) (lf 1826911) (lf 3227987)) (node (lf 8486285992611741450374) (lf 117111747289283) (lf 59930564976683) (lf 16643981317))) (node (node (node (lf 1679533) (lf 126455112319016) (lf 1679533) (lf 1679533)) (lf 3288703017) (lf 14966972615) (lf 17181909176)) (node (node (lf 118208171532435) (lf 139653412798566) (lf 118208171532435) (lf 118208171532435)) (lf 8120639541) (lf 991257) (lf 3162395)) (node (lf 8191210140627843104918) (lf 4228341807) (lf 140202699579551) (lf 3178857)) (node (lf 828755251310133384) (lf 7896134315035445444742) (lf 1071986469458493610) (lf 13422878792))) (node (node (node (lf 1695903) (lf 102266795671606) (lf 1695903) (lf 1695903)) (lf 12550840499) (lf 6107619411) (lf 2089087)) (node (lf 87421711769747) (lf 33539064422427) (lf 121510733439179) (lf 3260721)) (node (lf 12013854883) (lf 140200551866543) (lf 7181459523) (lf 3391869)) (node (lf 129204361715875) (lf 58829979623499) (lf 16980484269) (lf 17046757502)))) (node (node (node (node (lf 873787397950718084) (lf 15704342545) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 6241755211) (lf 140203773485287)) (node (node (lf 10403094675) (lf 117661166649416) (lf 10403094675) (lf 10403094675)) (lf 846777897163571348) (lf 121510330785941) (lf 3162371)) (node (lf 4093878293) (lf 1548349) (lf 121510733455565) (lf 3547567)) (node (lf 56628540137507) (lf 14161584323) (lf 1071983720075411622) (lf 12482723845))) (node (node (node (lf 900799099506311300) (lf 15435874328) (lf 900799099506311300) (lf 900799099506311300)) (lf 11879702699) (lf 5436465227) (lf 1153052362329948336)) (node (node (lf 117108525670547) (lf 128657222615126) (lf 117108525670547) (lf 117108525670547)) (lf 855785096552530086) (lf 999917328870719638) (lf 3162383)) (node (lf 4228112411) (lf 103916399665325) (lf 6376087583) (lf 3359067)) (node (lf 26940786663461) (lf 1630279) (lf 13355929156955920744490) (lf 17046683653))) (node (node (node (lf 647185) (lf 139649252048936) (lf 647185) (lf 647185)) (lf 11879686313) (lf 1712209) (lf 2072701)) (node (node (lf 963857191810515078) (lf 138555109113976) (lf 963857191810515078) (lf 963857191810515078)) (lf 3825541145) (lf 51133398278171) (lf 3359007)) (node (lf 10805821584) (lf 4228309023) (lf 1144036915530023070) (lf 3285391)) (node (lf 58827831877675) (lf 1646665) (lf 8389501035) (lf 14362402902))) (node (node (node (lf 270353) (lf 119858981978166) (lf 270353) (lf 270353)) (lf 12282388643) (lf 6107586579) (lf 210015244501054)) (node (lf 120407060603027) (lf 11584834534455803985946) (lf 999920078253867162) (lf 3424565)) (node (lf 8338730055520019054755) (lf 860289795624386718) (lf 15772442819) (lf 3506557)) (node (lf 1053937981860438178) (lf 12175328513094859710530) (lf 61030076833871) (lf 11275477032))))) (node (node (node (node (node (lf 286739) (lf 12482723857) (lf 286739) (lf 286739)) (lf 3020251173) (lf 129207314784459) (lf 69826438291503)) (node (node (lf 1450129) (lf 139650191573046) (lf 1450129) (lf 1450129)) (lf 1482805) (lf 14295916691) (lf 141304358756543)) (node (lf 120409073868947) (lf 103916399648939) (lf 6241869909) (lf 3424567)) (node (lf 3557105701) (lf 1441185969646010416) (lf 1603340847549022244) (lf 3441023))) (node (node (node (lf 1220741) (lf 16912621692) (lf 1220741) (lf 1220741)) (lf 15906349229) (lf 13758980293) (lf 140203773452463)) (node (node (lf 12013756563) (lf 138551887888456) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835947558) (lf 990909030104334484) (lf 3260675)) (node (lf 14832345243) (lf 33539064504349) (lf 139103053717709) (lf 3195211)) (node (lf 127005338443943) (lf 14161633475) (lf 991273) (lf 14362386518))) (node (node (node (lf 630829) (lf 98967321215016) (lf 630829) (lf 630829)) (lf 16040452267) (lf 100949364644900102929465414) (lf 203416228479026)) (node (node (lf 954862087519248516) (lf 128657491050586) (lf 954862087519248516) (lf 954862087519248516)) (lf 3825655861) (lf 8120885273) (lf 3326223)) (node (lf 12819112095) (lf 139100905971885) (lf 69825364451359) (lf 3318163)) (node (lf 92919941079177) (lf 118211393167559) (lf 130307900137643) (lf 11274616839))) (node (node (node (lf 1302673) (lf 117659824472116) (lf 1302673) (lf 1302673)) (lf 3557187619) (lf 14027432137) (lf 141304224653533)) (node (lf 1269787) (lf 136901614297257) (lf 12765570287955625001034) (lf 3162411)) (node (lf 3422871587) (lf 69823216705583) (lf 1859683) (lf 3424627)) (node (lf 10994736874783114616866) (lf 114912455598217) (lf 8389500973) (lf 15704342535)))) (node (node (node (node (lf 1597573) (lf 14228267092) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 129207314768067) (lf 16040943823)) (node (node (lf 3422724115) (lf 119859250413626) (lf 3422724115) (lf 3422724115)) (lf 11363464594523139899412) (lf 14698569923) (lf 140754602934462)) (node (lf 981886983818403986) (lf 105015911211163) (lf 68725718605909) (lf 3522875)) (node (lf 99517145063587) (lf 1441184869865881632) (lf 13208364209366475784230) (lf 1187973))) (node (node (node (lf 319495) (lf 12080021528) (lf 319495) (lf 319495)) (lf 3288719399) (lf 14832771277) (lf 17248936145)) (node (node (lf 29138736029715) (lf 126458065109076) (lf 29138736029715) (lf 29138736029715)) (lf 105015777091763) (lf 12617996332616565440534) (lf 3547567)) (node (lf 14832345237) (lf 4094074925) (lf 1135028616763703452) (lf 3211601)) (node (lf 127005875298467) (lf 4899512387) (lf 61030211084363) (lf 15436128358))) (node (node (node (lf 1679505) (lf 116559507521576) (lf 1679505) (lf 1679505)) (lf 8781505959783715651750) (lf 13893198023) (lf 15168323762)) (node (node (lf 84022336846697872777953286) (lf 128658296356966) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8120639543) (lf 5704851481) (lf 3293461)) (node (lf 12819095703) (lf 1135011022027194524) (lf 140202699612367) (lf 3514795)) (node (lf 6789194545579406164104) (lf 127007486173379) (lf 129207851638955) (lf 12214919222))) (node (node (node (lf 1433735) (lf 136351522422836) (lf 1433735) (lf 1433735)) (lf 3691405331) (lf 6107603027) (lf 140754468831420)) (node (lf 50031738707987) (lf 136351858475176) (lf 12765570287405265141786) (lf 3178801)) (node (lf 12013838499) (lf 105015911309487) (lf 811043) (lf 3187075)) (node (lf 129204227498147) (lf 114362699776136) (lf 139104127639757) (lf 16912449543)))) (node (node (node (node (lf 1335443) (lf 14630920282) (lf 1335443) (lf 1335443)) (lf 11611234469) (lf 1053962173398212802) (lf 16040911023)) (node (node (lf 3422773267) (lf 138550948364346) (lf 3422773267) (lf 3422773267)) (lf 103916265447573) (lf 5704933397) (lf 17249067257)) (node (lf 4093878299) (lf 855787295844155546) (lf 8389369933) (lf 3440961)) (node (lf 810742502000967812) (lf 97322144410151951708749891) (lf 130857387704486) (lf 12080685108))) (node (node (node (lf 1368199) (lf 14227767320) (lf 1368199) (lf 1368199)) (lf 7449468971) (lf 15906611405) (lf 140753462198480)) (node (node (lf 46732801187861) (lf 139652204838996) (lf 46732801187861) (lf 46732801187861)) (lf 101717107859607) (lf 122060220809366) (lf 3244301)) (node (lf 2214846491) (lf 8389107741) (lf 6376087639) (lf 3424597)) (node (lf 8486322021408760414342) (lf 117111747322053) (lf 61030076801067) (lf 16644087928))) (node (node (node (lf 918828892453732484) (lf 128654135607336) (lf 918828892453732484) (lf 918828892453732484)) (lf 11215841098488869093392) (lf 16040714439) (lf 17181909176)) (node (node (lf 118209782145171) (lf 136355146301546) (lf 118209782145171) (lf 118209782145171)) (lf 31339638497305) (lf 12691900401952093700120) (lf 3195163)) (node (lf 270367) (lf 4228341791) (lf 1144036915530088654) (lf 3359083)) (node (lf 828759099802173576) (lf 8486430125394151096454) (lf 1062978719843958954) (lf 14227767303))) (node (node (node (lf 1695919) (lf 109963377180726) (lf 1695919) (lf 1695919)) (lf 12148170915) (lf 5839151171) (lf 69826438225983)) (node (lf 102815008792731) (lf 32439015923739) (lf 121510733373595) (lf 3309873)) (node (lf 15235080355) (lf 140200551866527) (lf 15772475619) (lf 3416479)) (node (lf 129205167055019) (lf 58829979639883) (lf 1135037413930401964) (lf 196625)))) (node (node (node (node (lf 172037) (lf 15704662122) (lf 172037) (lf 172037)) (lf 12685025453) (lf 7315529805) (lf 131407411994799)) (node (node (lf 12013707411) (lf 119860189937736) (lf 12013707411) (lf 12013707411)) (lf 828761849185206420) (lf 121510330671253) (lf 3187075)) (node (lf 6241361941) (lf 4094124085) (lf 139103053766869) (lf 3424579)) (node (lf 56628540203047) (lf 15235326147) (lf 991335) (lf 13422862408))) (node (node (node (lf 237585) (lf 15704342552) (lf 237585) (lf 237585)) (lf 11879702695) (lf 6376005711) (lf 140753461969072)) (node (node (lf 117110136283283) (lf 136353804124246) (lf 117110136283283) (lf 117110136283283)) (lf 855785096552530070) (lf 712789) (lf 3211535)) (node (lf 6375596059) (lf 103916399665309) (lf 8523604055) (lf 3391835)) (node (lf 3288670247) (lf 43435608825923) (lf 13355938164155175485482) (lf 17046741118))) (node (node (node (lf 385055) (lf 100067638165556) (lf 385055) (lf 385055)) (lf 797232803100295312) (lf 5436465229) (lf 208915598770268)) (node (node (lf 963870385950048390) (lf 139654620758136) (lf 963870385950048390) (lf 963870385950048390)) (lf 8120639529) (lf 51133398212635) (lf 3490079)) (node (lf 10805805200) (lf 8523341879) (lf 1144036915261587614) (lf 3309935)) (node (lf 58827026554915) (lf 663625) (lf 7315742797) (lf 14630469639))) (node (node (node (lf 401425) (lf 126456051843126) (lf 401425) (lf 401425)) (lf 12282388627) (lf 102157552558725185994768402) (lf 1720444884026638398)) (node (lf 120409073885339) (lf 11584825526706189451290) (lf 999920078253801626) (lf 3473717)) (node (lf 1351717) (lf 1144019321196298414) (lf 15772442787) (lf 3539325)) (node (lf 1053944579064430763) (lf 120410416455883) (lf 61030076833839) (lf 12080021521))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12483436602) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234859) (lf 120410416439491) (lf 13503516619794991923246)) (node (node (lf 1712273) (lf 109963645616186) (lf 1712273) (lf 1712273)) (lf 11363464596172608782372) (lf 14698602707) (lf 140203773386943)) (node (lf 837756402579759250) (lf 103916399648923) (lf 6241869901) (lf 3359035)) (node (lf 3557138469) (lf 1441185969646010400) (lf 1892455) (lf 3473791))) (node (node (node (lf 1351813) (lf 17046683665) (lf 1351813) (lf 1351813)) (lf 8707709976289488486564) (lf 14832738507) (lf 9372022478413690945710)) (node (node (lf 14161240211) (lf 139651399532616) (lf 14161240211) (lf 14161240211)) (lf 11437260579666835947542) (lf 120960574849172) (lf 3350935)) (node (lf 10805813397) (lf 68723570860085) (lf 139103053717661) (lf 3490125)) (node (lf 127005875314855) (lf 15235375299) (lf 598057) (lf 14630469637))) (node (node (node (lf 9887797121271134814212) (lf 100066832859176) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 14027448523) (lf 1859795)) (node (node (lf 1237015) (lf 136354072559706) (lf 1237015) (lf 1237015)) (lf 31339772813337) (lf 696393) (lf 3178773)) (node (lf 10671579287) (lf 139100905971869) (lf 122610245099727) (lf 3375457)) (node (lf 101716705222823) (lf 127007486189767) (lf 131407411962059) (lf 12080021511))) (node (node (node (lf 1433745) (lf 119858847760436) (lf 1433745) (lf 1433745)) (lf 3557187603) (lf 941365585509941392) (lf 141304224653501)) (node (lf 50029859676187) (lf 136901614280873) (lf 12765570287955625000986) (lf 3195179)) (node (lf 6644129827) (lf 69823216705567) (lf 843875) (lf 3506547)) (node (lf 102816082665643) (lf 114362699792580) (lf 16980484331) (lf 15704580202)))) (node (node (node (node (lf 1204359) (lf 14362001425) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 981897982156300482) (lf 16040943791)) (node (node (lf 5570207763) (lf 126456320278586) (lf 5570207763) (lf 5570207763)) (lf 11363464596172608667668) (lf 14698569875) (lf 140203706269886)) (node (lf 1286173) (lf 102816351084699) (lf 6241820749) (lf 3309887)) (node (lf 99517413499043) (lf 1597507) (lf 131407143526567) (lf 1089560))) (node (node (node (lf 581639) (lf 12214255640) (lf 581639) (lf 581639)) (lf 4228259887) (lf 15906513101) (lf 17248936113)) (node (node (lf 46732801122323) (lf 128657088397396) (lf 46732801122323) (lf 46732801122323)) (lf 101717107957927) (lf 122609976631447) (lf 3383707)) (node (lf 14832607389) (lf 4094074909) (lf 1135028616763637916) (lf 3244369)) (node (lf 127005875364007) (lf 97926090784102505085681668) (lf 61030211084331) (lf 15704342533))) (node (node (node (lf 1417373) (lf 117659019165736) (lf 1417373) (lf 1417373)) (lf 1450033) (lf 14966972619) (lf 2039929)) (node (node (lf 84023517438318590189256710) (lf 136354877866086) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3825639465) (lf 991305) (lf 3227927)) (node (lf 14966579351) (lf 1564735) (lf 140202699612319) (lf 3424613)) (node (lf 828759099802173604) (lf 127008023044291) (lf 1071986469458690250) (lf 12482723847))) (node (node (node (lf 1695879) (lf 138550545711156) (lf 1695879) (lf 1695879)) (lf 3959840803) (lf 5704933443) (lf 140754468700348)) (node (lf 10404224882845128286226) (lf 136351858458792) (lf 122610379350219) (lf 3211569)) (node (lf 15235063971) (lf 105015911309471) (lf 7181492323) (lf 3219847)) (node (lf 129205167038635) (lf 1663051) (lf 139104127639725) (lf 16912539772)))) (node (node (node (node (lf 1597587) (lf 15435874321) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 5436448843) (lf 17114718415)) (node (node (lf 5570256915) (lf 139650460008506) (lf 5570256915) (lf 5570256915)) (lf 103915996881045) (lf 51132995624981) (lf 17249050873)) (node (lf 6241361947) (lf 846779546229620890) (lf 8389369885) (lf 3473729)) (node (lf 1368103) (lf 13356277955) (lf 127008761233574) (lf 12214255621))) (node (node (node (lf 1630343) (lf 14362001432) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 8707854109071898132676) (lf 140753462198448)) (node (node (lf 83418980732527781374738436) (lf 119861129461846) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105015642841239) (lf 118211594469526) (lf 3260685)) (node (lf 4228128799) (lf 68723570810925) (lf 6376087631) (lf 3424599)) (node (lf 8486322024707295297670) (lf 918844288368394372) (lf 13355938164705535475786) (lf 16912449541))) (node (node (node (lf 253969) (lf 136350717116456) (lf 253969) (lf 253969)) (lf 11879702701) (lf 16040845519) (lf 2039992)) (node (node (lf 118209782210711) (lf 138554169589866) (lf 118209782210711) (lf 118209782210711)) (lf 66524279119913) (lf 1794139) (lf 3244315)) (node (lf 270365) (lf 8523341883) (lf 1004422578034032798) (lf 3391851)) (node (lf 828759099802157192) (lf 8486466154191170060422) (lf 1071985919098699946) (lf 14228185172))) (node (node (node (lf 927837191354318982) (lf 116560447045686) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170899) (lf 5839151123) (lf 210015244632158)) (node (lf 120407194837147) (lf 11584834534455804051498) (lf 122610245001371) (lf 3375413)) (node (lf 12013887651) (lf 140200551833775) (lf 15504007363) (lf 3441021)) (node (lf 129205167022243) (lf 58829979607107) (lf 1957999) (lf 1187864)))) (node (node (node (node (lf 303109) (lf 16643981329) (lf 303109) (lf 303109)) (lf 15906250925) (lf 7315628109) (lf 140203773485263)) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (lf 846776247694688404) (lf 120960574963908) (lf 3195139)) (node (lf 6241624093) (lf 4094124077) (lf 121510733455517) (lf 3178821)) (node (lf 100616656707747) (lf 13624729795) (lf 843849) (lf 14227767301))) (node (node (node (lf 368657) (lf 16643981336) (lf 368657) (lf 368657)) (lf 12819243183) (lf 7449747535) (lf 140753327751344)) (node (node (lf 117110136348821) (lf 138552827412566) (lf 117110136348821) (lf 117110136348821)) (lf 828762948696850582) (lf 712777) (lf 3244303)) (node (lf 6375596055) (lf 139100906021045) (lf 8523604047) (lf 3440987)) (node (lf 3288670245) (lf 98530627489893313900199942) (lf 131407546245323) (lf 1187975))) (node (node (node (lf 647199) (lf 102266661453876) (lf 647199) (lf 647199)) (lf 1466419) (lf 5436465225) (lf 208915598770236)) (node (node (lf 963870386419851398) (lf 139654889193596) (lf 963870386419851398) (lf 963870386419851398)) (lf 8120639513) (lf 52232909905995) (lf 3522847)) (node (lf 1335331) (lf 8523341871) (lf 778333) (lf 3482023)) (node (lf 58827831894059) (lf 114912455614661) (lf 7315742765) (lf 14630838362))) (node (node (node (lf 663569) (lf 128655075131446) (lf 663569) (lf 663569)) (lf 12550824099) (lf 14430150867) (lf 1720444884026638398)) (node (lf 102815008776339) (lf 11584834533905444192282) (lf 990912328639266970) (lf 3522869)) (node (lf 29139809902627) (lf 1144019321196298398) (lf 1053968771877191842) (lf 3359103)) (node (lf 1053944579064422562) (lf 129206509478091) (lf 69826438324303) (lf 12080783412))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x238645884bd1179 0x238426484c11151 0x1304267889a91c3 0x23960d3859691c7) (w 0x173a473c1a10b2d 0x1dda474c39d0732 0x1af403148eb8d52 0x1a7c3b786bc91db)) (q (w 0xea2477c00700c6 0xf2425948f1880e 0x23d6198865e91e7 0x239247bc3630cf1) (w 0x153427c48e58c92 0x17b402a48f98816 0x1db439545ed8bde 0x23f6348868a91f7))) (q (q (w 0x15247dc8fb0d75 0x1e0438048ff8be6 0x1a6c3b686b09203 0x1752481c007008e) (w 0x1a482c57b081a 0x1a84359469b8d36 0x1af4359c0470d43 0x2426349866a920f)) (q (w 0x152485c6930cd9 0x17442eb82250852 0x243e1a185ec921b 0x1a2a488c52100a9) (w 0x15d432649138c16 0x245e25988e0922b 0xa9a48cc1990549 0x41427d491b8196)))) (q (q (q (w 0xc4c0a884fa923b 0x24860978312923f 0xa2a491c6930d11 0x121432649258156) (w 0xdd42a9868e924f 0x24ae30b86889253 0x1a4c346492d8d26 0x24c6214866a925f)) (q (w 0x1a22499c5790035 0x92c03b49358d2a 0x1d563c08754926f 0x23d42db89398ee2) (w 0x16da49dc5690bb6 0x175a49ec5690bb6 0x7dc2eb493f8c12 0x24de22a89369283))) (q (q (w 0x1c8e391876d0e3d 0xa9a4a1c22b03c5 0x1c14144838701c2 0x1abc35486f70e22) (w 0x386130877f0f0a 0x24c2354c47f0969 0xc9c1434931884e 0x1d6c374494584c6)) (q (w 0x12da4a3c6d90dd3 0x25261e485970c8e 0x12da4a5c6110c79 0xf242cb494d88fe) (w 0x25461e4894c929f 0x254e00f801d0515 0x1abc383495584c6 0x6a4abc2f70e0f))))) (q (q (q (q (w 0x19824acc27d04f6 0x152425d495b8a12 0x257e3c0877e92bb 0xafa4b0c2e70cad) (w 0x1bfa4b1c27105c2 0x103428046ff8d5a 0x1abc3bf867892cb 0x25a62fb859492cf)) (q (w 0x12d24b5c54b0975 0x240437b496d8a66 0x25c6171865692df 0x1a2a3b9c7750ee5) (w 0x102c28049738c22 0x1aac37149758a8e 0x1b8e19086608d57 0x19ea4bbc33f0625))) (q (q (w 0x1bdc4bcc6af0efe 0x1b563b786d492f7 0x1af603180f10d7a 0x19e24bec2730625) (w 0x1eca221c67b0886 0x1db4369497f89a6 0x1c043c087108da7 0x26062fc858c8e03)) (q (w 0x19da37cc7750df1 0x1be4389443f887e 0x261616186529307 0x1d1a4c3c24700ed) (w 0x262e33b898992be 0x164a4b1c1a712c5 0x188c344498d8792 0x25324c8c551131f)))) (q (q (q (w 0x14f433d4993878a 0x9e41b88312932b 0x26660d38594932f 0x1bea4cdc2790625) (w 0x17c447f499d91d6 0x267e4ce866091ff 0x19da4d0c2e50cad 0x41418c49a38c06)) (q (w 0x269e1cb83d4934b 0x139a4d4c6490ba1 0xbe24d5c4730a6a 0x1a9c36249ad864e) (w 0x10f421f46a780c6 0x10fe3b58736887b 0x256a362c35d0cf5 0x14f436247378662))) (q (q (w 0x26c63058934935f 0x19744d9c95f0ee1 0x26de2ba8592936b 0x24524dcc6110b29) (w 0x184c2c949bb84e6 0x26fe1e284b6937b 0x24424e0c3c70b25 0x168442549118a46)) (q (w 0x214a4e2c59f1387 0x271e4e2889f0b4e 0x18fa4e4c5a7114d 0x12c02680870bea) (w 0x273630a863c9397 0x6c24e7c4310771 0xf3c2c985970c2a 0xf444de49d18032)))))) (q (q (q (q (q (w 0x274e498840e937b 0x275630a81ab0b29 0x3624ebc1a703a9 0x1dfc47b49d98142) (w 0x23de33087710d5e 0x19bc336852711fd 0x277624084fa93b7 0x277e1cc84250771)) (q (w 0x3b41fb83f31205 0x78427384e501d2 0x1d143ae49e183b6 0x181e03186070d86) (w 0xa223aec48712e9 0xcc433049758166 0x272e04289ca93c7 0x1a6a4f2c5db0cb9))) (q (q (w 0x13e440a469b8d3a 0x11a34ec5330a72 0x1a4c4a546b18d62 0xa1a4f3c087010a) (w 0xb4c4f4c263063a 0x27b62ce881893d7 0xa224f7c31d070d 0x98415349f18162)) (q (w 0x83c104838c93e7 0x241e4838062841f 0x1a7a4fac1590719 0x1a5c31f469f8ede) (w 0x27de2ed865e8c7f 0x27e613a82770035 0xa9a4fdc5a51041 0x1a6a4fec0cb06a2)))) (q (q (q (w 0x23ac3a7447588ea 0x27fe06587f691d7 0xe1c356c6ad0e31 0x15fc32647198f16) (w 0x176c31f88249403 0x18fe04380850bb2 0x165a501c4110a01 0x6b42cd4a05835a)) (q (w 0x28261738652940f 0x13e2505c31b0ce1 0x17dc31c4a0d8a3a 0x28461f68808941f) (w 0xa3a509c1850515 0x18444f64a15830a 0x1e342bb8932942f 0x5c2bf49338f7e))) (q (q (w 0x1242984a19802a 0x1dfc3624a1b809a 0x15d42e74a1d8d5e 0x1d463b58750943f) (w 0x1e14382c76b0e09 0x288e059828a9443 0x1942512c3c907d5 0x13244108a278d2e)) (q (w 0x201c4cd88029453 0x28ae2ce88209337 0x2032516c5c90631 0x194250dca1b1452) (w 0x15242978a298d26 0x27b2517c049009a 0x14bc517882113ce 0x279e024804d0a92))))) (q (q (q (q (w 0xa1a517c0bd053d 0x6141434a3184c2 0x19428e855a9467 0x1d2251aca1b00d2) (w 0x13c41894a378ee6 0xd5c40382790ab6 0x1abc3bf867b069e 0x1ffc19886610ee2)) (q (w 0x12c02482e3069a 0x14cc281806900ca 0x279c4148a35104a 0x168c5084a398cae) (w 0x1fda508c0870102 0x28f64108a3b89a6 0x26cc33b4a399472 0x17dc520c65d147f))) (q (q (w 0x29164d986609487 0xc843ff897d100d 0x1dc4330831b0662 0xe0c362877f0d5e) (w 0x200c414806700ca 0x1942ad84f1104a 0x28d4299850300d2 0xa1a357ca3913ce)) (q (w 0x6143bfc77d0dfe 0x1942ae49e78cc2 0x155a51ac6af00d2 0x286c03480650a3a) (w 0x182c4e546af8d5e 0x1abc04380850c7a 0x1a5451e46af946a 0x1982357ca350d5e)))) (q (q (q (w 0x27fc15349cb864e 0x286e26187f693ff 0x20843578a170d1d 0xc3c2804a178d2a) (w 0x28d6325840d120a 0x280a49cc9390b71 0x27b251cc017020a 0x20242598a3d8792)) (q (w 0x208426084cf1022 0x285c34186af126a 0x12402685310902 0x291e23f88f2942f) (w 0x1340248a170a5d 0x1d2e3a6874a942f 0x18a524c59f1031 0x98c14446bf8d7e))) (q (q (w 0x642484a4b863a 0xd5c33c4491802a 0x293e23f84b2949b 0xd3c1ae83571335) (w 0x29460d085949337 0x176c31c86091039 0x294e04380850bb2 0x1a5c024804d0a5d)) (q (w 0xa0c3264a558ca2 0xfb41d883d88507 0x2043df806907d6 0x27b44104a57810e) (w 0x130441049ed94aa 0x1a2252dca5514b3 0x297e3498a5d8c22 0xf3c1e483b71421))))))) (q (q (q (q (q (q (w 0x27b452d8811149e 0x2084357878d009a 0x124026852b14aa 0xf3c06c84ba93db) (w 0x1efc4ac4a55802e 0x29408349598f1a 0x296e0328049014b 0x280a530c5cd0631)) (q (w 0x1932531c017013e 0x24cc1e7895992b2 0x1c141534a65890e 0x16843fd4a678eee) (w 0x299432b881905ca 0x14c435484b301aa 0x121c3578049009a 0x204451d882113da))) (q (q (w 0x278c1628a6694cb 0x17342804a6784c2 0x28e418c864d14d3 0xe1c38082a694d7) (w 0x29ac403832104d2 0x1341c181590596 0x19cc033806500d2 0x27c06388251006)) (q (w 0x201a536c487096a 0x29b41a7836314d6 0x27c4018069009a 0x1a22535c487096a) (w 0x298c28085c7142e 0x27c53588290c9a 0x1343fb80d913b2 0x299403287bf00d2)))) (q (q (q (w 0x1abc4088487096a 0xd7453349ed93da 0x28ec3288820942f 0x28ec41089ed0d2e) (w 0x1d3e3b5874e93db 0x27b251dc2790c99 0x1dac39a49ed9436 0x298e30485928e6b)) (q (w 0x27e63c687bf13f1 0x189e2fa86270c71 0xa1a532c3710581 0x1d6c3684a6b84c6) (w 0x1b4603180cd0d82 0x29b601280290949 0x29be012812b11fd 0x1aea538c3990821))) (q (q (w 0x15a446646bb8eda 0xe942084a738ace 0xa0a1d2c4fb09fa 0x1a32141c0170032) (w 0x194253ac3790aa6 0x11fc2504a778d2a 0x98c130887294f3 0x9401484a294f7)) (q (w 0x18641b9868a94fb 0x261e01a898694ff 0x1912540c2e7138d 0xd4415247638ec6) (w 0x119a541c2c904d2 0xc84448442f885e 0x1440298348950b 0x149c2928054950f))))) (q (q (q (q (w 0x2a2e1b789369513 0xf4c22484550c71 0x28162bc8a04951b 0xdf61bf807106f9) (w 0xdfe0a681510d51 0x894091893100a9 0x19bc4ee893189f2 0xb02547c4810a3a)) (q (w 0x69c15d4a91835a 0x1c863b687209527 0xc6418881231219 0x2a5e2ce88ac952b) (w 0xc6254cc4731155 0x15243474a9b83b2 0x2a7e1e084b2953b 0xc42550c3c1096d))) (q (q (w 0x23ec0314aa383ee 0x2a962fc867691f7 0x1972553c3c30b25 0x5c41884aa98a12) (w 0x5ac0ca4aab82e6 0x2abe0558288955b 0xa92558c1f50621 0x26da116c22f045a)) (q (w 0x26a418849b78792 0x11c35086ee9353 0x1a7e34f80068d43 0x1ae2559c5091155) (w 0xa2235cc0470e8a 0xce41444ab5823a 0x150433d4ab78162 0xa921b4c3691573)))) (q (q (q (w 0x198211bc239046e 0x7ea55dc5170672 0x1aec0314abd8432 0x2afe0f783108d77) (w 0x2b062f485eb00a9 0x2262561c14b0625 0x1dd43ab4ac58b46 0x2b1e2a188aa8eaf)) (q (w 0xa1c37dc76b0df5 0x1d663af87589593 0x12ca3afc2c71235 0x14c1a64acb890e) (w 0x2b3e0978531159b 0x2b460ac82d1070d 0x29c24efc02913bd 0x9c0c94a71884a))) (q (q (w 0x65601381948327 0xee21dbc029076d 0xd40d943b98052 0x6de01a81b68367) (w 0x3120dac0350369 0xd40d840c5804a 0x37601980dc8363 0x36a06fc03301bd)) (q (w 0xcc06c40db8066 0x24de01b893681b3 0xea101c2031285 0x20c0ae403b8062) (w 0xe6018803882bb 0x972041c08302b5 0x94061415b810a 0x9601280c08187)))))) (q (q (q (q (q (w 0xf52060c08708cd 0xdc1eb425d806e 0xf4e01b83d287ab 0x27621ebc03707b1) (w 0xa44e743d98066 0x119e01b89a68053 0x2ab2217c087085d 0x1fc2304943842a)) (q (w 0x8601083ae88c3 0x332017c02f077d 0x7c0c440cd8056 0x2de00e80b68313) (w 0x24fa12ac07d04a9 0xac06743af8aea 0xefe2bc89d4819f 0x2a4249fc27312ed))) (q (q (w 0xdc545497784f6 0x26062b78980934f 0x29524e7c48f1471 0xdc54649d58026) (w 0x274600989d093b3 0x2502070c2c701c1 0x1a8c00349418afa 0x1e35280068d47)) (q (w 0x11a352c6b7008d 0x1b0403140478d6a 0x18e36180628d6b 0x50235bc6db0281) (w 0x1b7c0a046c18dba 0xe5638e83948283 0x1112210c7270841 0x1ccc23e44458e52)))) (q (q (q (w 0x1b0e3b0864488fb 0x191236dc7650c89 0x1d343a046458ece 0x1b063a686c08dbb) (w 0x1c32210c74d0841 0x1c6c0a046df8e36 0x1c363c0873a8283 0x1b0a35bc7810d6d)) (q (w 0x1dd438446c38f02 0x1c6e3ba873c8e13 0xe5238ec7750ec5 0x1dac36d43958ed6) (w 0x1b963b686e48db7 0x1c92373c76f0dcd 0x1da436447258ede 0x1b3e3b486ce8d93))) (q (q (w 0x1ce2370c7690dc1 0x1da435147278ed2 0x11f63b4847c8d47 0x1a379c75b0de5) (w 0x1d6c35240078eb6 0x1ad63ad86b48d4b 0x18a366c7450d99 0xcc00d40638e8a)) (q (w 0x1be037801a8067 0x6a018c0310035 0xdc00d4035806a 0x1ae035801a806f) (w 0x6a036c06d0035 0x1f7c00d47298f7e 0x1ce63f1801a8e67 0x6a39dc7c30035))))) (q (q (q (q (w 0x1f4c00d473d8f92 0x1d163f3801a8e83 0x6a3a6c7f30035 0x1fbc00d475b8fd6) (w 0x1d8e3e6801a8ec3 0x6a3b2c7d70035 0x3c03b401b8fb6 0x460088076801f)) (q (w 0xea009c01300ed 0x8c01c403b8046 0x9e01389428073 0x1ca2011c0230061) (w 0x1ea439940318f1a 0x1ca63d6873880ef 0x1cf2399c78f0e75 0x1e743a047398f2a))) (q (q (w 0x1cf63d887448e77 0x1d6a3a0c7bd0e99 0x1ee43b047458f6a 0x1d6e3cc87628e9b) (w 0x6a3b0c7a10ec9 0x12244ea401b8f4a 0x1d962bb89d08ec7 0x1d9e0ac82db0719)) (q (w 0x1da62e782190bad 0x1dae13182cf1465 0xa7414d82210325 0x147c3b480548edb) (w 0x6144a2476f89de 0xdc01a859a8eeb 0x22f4261883e8f03 0x1e66260801a8f1b)))) (q (q (q (w 0x1e7626084d3106d 0xaf23d0c2130ba1 0x146c3b747a981aa 0x9dc49346af8d5e) (w 0x128c096849e8edf 0x1eb4297849e8f5b 0xb6c164882e8f63 0x211c165882a8f6b)) (q (w 0x5bc14c47b98f6a 0x164a3dec2750c9a 0x1e743c647bf8aee 0x20fc26888a28f87) (w 0x133c26988328f93 0x36a3e4c7c9099f 0x15ec32647cd829e 0x1ac2ae47d38906))) (q (q (w 0x1cc2aa47d780de 0x9d432645558ab2 0x1c42ae45598afa 0x1f7e1b1867a8fb7) (w 0x27da3f1c6c510e5 0x1fae46c87e78642 0x23623f7c14b020d 0xd5c33d47f38bb6)) (q (w 0x158a4a1c7e3124f 0x53c06f49d182b2 0xdc01984b693ab 0x175c3b481f89473) (w 0x2a2e56085ce94ab 0x2a360fb8ac10ba1 0x166a548c9f711a9 0x169442d4aad8356)))))))) (q (q (q (q (q (q (q (w 0x2b5628488ca95a7 0x213a56bc5db10fd 0x2a5256cc5a50982 0xe8c25b4a9583ee) (w 0x114c1f54adb9472 0x154c0094add8896 0x14244634adf8aa2 0x128c1cb84b695c3)) (q (w 0x2b960f485d295c7 0x232a573c2690549 0x22da574c8c10a6a 0x2ba657485390a7a) (w 0x21123b5c31d0ed5 0x23b2575c2dd05a6 0x25ec3b54aed8daa 0x2b4c46e497b86ae))) (q (q (w 0x284e0598a1295df 0x2bc6433853510c9 0x233a579c5a5109d 0x1c743c14af58b42) (w 0x20da57cc7df15ef 0x1b3c35f4afb8996 0x2bfe261883495fb 0x1c343aa89e10b71)) (q (w 0x2bce57988bc8eab 0x2134580c5a51161 0x2c162d288529607 0x2114583c5a510d9) (w 0x3c00880769613 0x11a40ac8150026 0x179c3354b0b8d92 0x1ab4568882a961b)))) (q (q (q (w 0x3b44814b0f8f16 0x2c4e2d088d29623 0x1e05b80070d95 0x2b664bd8ad910ad) (w 0x2ba456c84c111b9 0xd9c1b2890695b3 0x2bcc56c8b08962b 0x11541e94ad98ca2)) (q (w 0x2c5e1b182a695e7 0x3c405b86c90dad 0x44404581351633 0xa2417c8ad1070e) (w 0x4d6356878a8223 0x226258dc99515a2 0xbda58ec4bd097e 0x2c7e385873f13c2))) (q (q (w 0x11ec23c80eb11dd 0xc8c0c182869643 0x115c0a7855a8647 0x2c8e5238951131a) (w 0x1c72592c31d0511 0x15ce2b98b2788f2 0x2ca6569865111b9 0x241a595c03915b9)) (q (w 0x231a596c8170fc2 0x2cbe4bd85390ca2 0x156a598cb290b4a 0x291c4a8814f1656) (w 0x168c2ce884b10a6 0x2cc43fd865110ae 0x11ec351484b95b2 0x21143288b0695b3))))) (q (q (q (q (w 0x1aa2425c84b160f 0x19ea595c533018e 0x2c3e1ab831d161e 0x2cc642684cb1055) (w 0x1daa599c5a71139 0x16945984b3592de 0xc8e1318322966f 0x143e289850f0d65)) (q (w 0x212c5988b37165d 0x2cbe26588428a27 0x212c2898b31916a 0x2ce636f878a9097) (w 0x2c1a59dc72b08c1 0x113c538484b9096 0x2cfe2f6866c967b 0x13ea58cc08b1631))) (q (q (w 0x24c6337866b1262 0x1af25a0c2d51069 0xc7408846bd846a 0x1e1437d826306ae) (w 0x1e2c35687830e12 0xa2405584a08223 0x14cc4934b438df6 0x120453687fb1262)) (q (w 0x2bac5a14b458a3a 0x98c42b8b450f0a 0x1474337831b0902 0x1bec0c28a6a968b) (w 0x1474337831b0f0a 0x14cc4fd8a8e968f 0x12045368b47124e 0xb3c5a2851d0cd6)))) (q (q (q (w 0x29b65778b03168a 0x2a3e42c85a511b5 0x2c0e144811305f1 0x2d16009800f0069) (w 0x212c3288a6d151d 0x3c41158aec94db 0xbdc14483850116 0x98c1ab831d05f2)) (q (w 0x1e0c38487850df6 0xa22576c78b0d5a 0x2d1e1318325016a 0x3c436c86f304a9) (w 0xbe414480610116 0xd5c18e8aed070a 0x1ab43c1870904c6 0x1e1437d8b470f16))) (q (q (w 0x2bb6065882a8de7 0x135c1ab86f30cf1 0x8042a087c50ff2 0x213c24389311222) (w 0x1e4c58785330a7a 0x7b42e846f38ff6 0x260c14447938afa 0x260e0598ad11263)) (q (w 0x1bcc33a831d1056 0x1bce4c28b0f04c6 0x1bec4f44b49830a 0x22ea5a5c78513d3) (w 0x2d2c5264b4d8ad2 0xd243374b499692 0x2d2e024804b13da 0x6144f48785124d)))))) (q (q (q (q (q (w 0x18da5a8c6f3169f 0x19ac2918349043a 0x2d4e17885f70cda 0xc74568878f11fd) (w 0x15841c34b558a46 0x2d54337831b0ac3 0x19d45a989e90e2a 0x6141788b4b16a2)) (q (w 0x19d64c286f31692 0x33a379c4c910ad 0x33e153823715fa 0x246067809105f1) (w 0x8de33a81850de5 0x29ac37c87130ac1 0x19d43798b4f046e 0x20fa11bc357063a))) (q (q (w 0x39427d45618b4a 0x27a6265883e8de7 0x2d1257ec56911a9 0x20fa5a4c1ad07a2) (w 0x19d416b8b4b85aa 0xb644154b4f846e 0x19d411b8b4f10ae 0x9ec13e8740846f)) (q (w 0x2d3e1a888848ceb 0x260a5a8c46b1181 0x8dc5974983863a 0x25b211bca6d1096) (w 0x1e0c153867b018e 0x5c40fc484b8e06 0x11bc238869e92db 0xb541ab898288df)))) (q (q (q (w 0x8dc42c88df1082 0x21aa11bc26314da 0x8dc5834a6d8ad2 0x2c1e264883e846f) (w 0x1ddc5a9c6fb0ee9 0x14445abc9cb16ab 0xa2405780f096b3 0x27a25adc263168e)) (q (w 0x2d41464b5d8992 0x1ba42da81e4816b 0x5fc24a86d90db6 0x29ac191828916b6) (w 0x261411a86fb04c6 0x12563bb84d7064e 0x1ad436c898516b5 0x2d7424a87f90f8a))) (q (q (w 0x19ec11a85410a7e 0x257c17c82f70cf2 0x1ddc3b886fb0e0e 0x98c19385111396) (w 0x255c37b449589ae 0xa324abc323040e 0x10c0c180f1015e 0xbdc0b385b503ca)) (q (w 0x1bec36d870705f2 0x10e13187770ee2 0x8d417b8b530e15 0x1e120c1c263064e) (w 0x2d6e33d898596a6 0x125611b83570929 0x2d645afc2d51085 0x125611b849510b6))))) (q (q (q (q (w 0x1a9404586d901e1 0x2d6613183230512 0x23b44d189b7119d 0x17dc54885e50d66) (w 0x157c3e187c90cee 0xd9c28a865f09a6 0xc9c4e58abb06ca 0x1fa21b2c5610f0a)) (q (w 0x15841b289b789a6 0x207a1b2c56112fe 0x2d4c1b245618b4a 0x7921b2cb550ac2) (w 0x17e446745b18b62 0x2a4658580b692ff 0xbe24abc26312ad 0x1e0c37d870916b2))) (q (q (w 0x23b40c186790f0a 0x197c28a89570d66 0x150413183271396 0x2b435e41838a7e) (w 0xbe417b867912af 0x1bec383895f0512 0xc9c0c187770ee2 0x60e29f854104c6)) (q (w 0x2ade55d899d156d 0x261433d88350306 0x202c3cf84d704c6 0x1c1c58149858faa) (w 0x2aec3bb87710df6 0x26165a089849607 0x2d6c585c55f1395 0x60c269881e9683)))) (q (q (q (w 0x16d436d847d0006 0x1b2437480b703ca 0x150407886d70db2 0x19ec0bf808b046a) (w 0xbe417b89950cf2 0x254c53583230512 0x1dc437d870712be 0x98c1938b410eee)) (q (w 0xc9c581400389ae 0x2d0c3c2447d84c6 0x272c2818b0b0cf6 0x2d542dac263064e) (w 0x20fa364c9850902 0x443a246558caa 0xb5c16a86548dd3 0x1af216bc6c90586))) (q (q (w 0xbe417b86790116 0x1bec383895f0512 0x14fc58587770ee2 0x1fe413183270a82) (w 0x79232ac47d0f8a 0x1b6407889f700ba 0x145435c86a50dd6 0xbdc10281630116)) (q (w 0x29ac14489cb05f2 0x1e0c37d87730e12 0x11f432a867b0f0a 0x1e443fc8263064e) (w 0x1af6168882a8cab 0x8dc1ab82d70caa 0xb5e594849509ae 0x272c24ac9b30cf5))))))) (q (q (q (q (q (q (w 0x2aca32ac5090a72 0x1dcc4e546c98a22 0x144e16b8512930b 0x2d5a559c4c11181) (w 0x216c5af885b15aa 0x8de11b82d70a26 0x1ce216bcae710b9 0x1ffc00780130022)) (q (w 0x1ce60ac83868a27 0x108c0604b038642 0x2ca62f2865e9617 0x2c0a11bc2371611) (w 0x9a458b4b4186ae 0x8de3288236962f 0xca432f820705ed 0x2c065838b008653))) (q (q (w 0x20aa583c1d90ba1 0x98c4c14b019602 0x2d0e16a83571307 0x27c6131832513e1) (w 0x2d0e5a184d31161 0x2d0c42b84c91099 0x107c3594b019602 0x143e28788ec9687)) (q (w 0x20aa192c3251569 0x98c1924ab58b4a 0x2d4e18e82f8864b 0x1c4a55ac4d31569) (w 0xc7456882f90e12 0x4842524b5584c6 0xd5c5aa883e96b3 0x231c28e89dd01ca)))) (q (q (q (w 0x14cc29c8ab511b6 0x26c0124b019602 0xfbc2e74b5b8242 0x2d860d7859496bf) (w 0x249a5b1c14b09fd 0x52c0544b019602 0x2d9e1e787be96cb 0x12b25b4c71b09d9)) (q (w 0x3a427340cd819a 0x2db62be864c96d7 0xb3c0884b6f84f6 0x135c5b9c85716e3) (w 0x2dd65808ab50926 0x95405b86cd0de9 0x82407480ed0456 0xbe417b83850512))) (q (q (w 0x2bac1ab831d13d6 0x1c243c286fb04c6 0x21443c586ad0f06 0x2dd426984930b4a) (w 0xc7456845a59602 0x2daa575c3570d9b 0x25ec42b4b6b8a16 0x16945b9497b8b4a)) (q (w 0x2c04249897b0a72 0x123c13e864c8b4b 0x1e1437d8a1292f7 0x215c4588263107e) (w 0x2d2c58085a5166e 0x16962d28b3710ae 0x11f424983650005 0x2b845ab400386ca))))) (q (q (q (q (w 0x22c2001c8570006 0x2d2c001836596ba 0xe55a88570b4a 0x27722d2cb6309f1) (w 0x29e2509ca7916b6 0x1a5c0014b0196b6 0x2d6c2504b37846e 0x255c17b4b4b93ba)) (q (w 0x1bec38489f10512 0x2bac5aa87150e26 0x135c13182d5063a 0x110c33c88230fda) (w 0x2dc4420867b0a82 0x124c26b8357166e 0x1f4c242803492af 0x165415781ad0c9a))) (q (q (w 0x15cc0f242af8aea 0x2dc36386e50d36 0x5fc07480ed04a2 0xbdc17c8aeb070a) (w 0x1ab453582890646 0x1e0c3c586fb0e12 0xc74167867b0f0a 0x1edc464853906ae)) (q (w 0x124c4ab8b370fda 0x260c420432384c6 0x1a5c4598357059e 0xe00182370646) (w 0x14745a54323961e 0x14cc29c88510902 0xc8e00188590646 0x20ac4abc2d11305)))) (q (q (q (w 0xd5c191884d1307 0x14244e540038006 0x7400f828c8647 0x2cde3b9884a961f) (w 0xd5c32a8b710cf5 0x1ab45814b4b8926 0x2d5e16a8b558efa 0x2d7623f848115d1)) (q (w 0x2d5e16a8b570b69 0x1c1c1448b1905f1 0x16d43bb87710df6 0x2d745ab82cf08fa) (w 0x2d2c29c854106ae 0xc19382630926 0x16d6265880a88fb 0x25d258cc99d0511))) (q (q (w 0x1f540c14b4b85aa 0x98c55b86550f3e 0x272a0c1c2d50b6a 0x14445a585b5933a) (w 0x3c40bf80b4956f 0x1b64021847108de 0x18c35a88ed0dd6 0xbe43bb86fb161e)) (q (w 0x1dc438382f7046a 0x10e3e087f504c6 0x19540c181110cf5 0xc9c1318ab705aa) (w 0x10a0bfc835016b 0x19ec2218679027a 0x1dc4383895f05f2 0x2d40bf85111396)))))) (q (q (q (q (q (w 0x98c23e83570caa 0x1c0a021c003064e 0x1af408840b58ee6 0x140c4c241118926) (w 0xb445818a130e26 0x2654299884f1056 0x195442881110cf6 0xe021800306ae)) (q (w 0xc42683571305 0x1bec14440038086 0x4460b385b08087 0x127a09ec17d1249) (w 0xc577416788fe 0x60e0ac80b682ff 0x8dc46f869702fd 0x2454469417f8006))) (q (q (w 0x229c1d885a10cea 0xd442688885093e 0x22d424088431606 0x1fac2818ad50a22) (w 0x1be43be87131396 0x8d642d87750dfe 0x8d2237ca370ac5 0xc42d817f059e)) (q (w 0x8d61ab873882ff 0xeda23ec17f1611 0x2b9a2d8c399084a 0x5641c546558332) (w 0x282a35ec2db0d6b 0x1a5c23e47398a06 0x8de0bf823710de 0xcae28b832b0cc1)))) (q (q (q (w 0xb0c157819705ad 0x1e5432b85750b2a 0xb5e2d08868855f 0x21ac16b8609055d) (w 0x1e14382835713ee 0x1b8c28888630642 0x2d02157c7830ee6 0xabc33d42d785b6)) (q (w 0x218a157c357108a 0x1e5628185111426 0x1df435682d71059 0x219c43287950dc6) (w 0xabc29985390a7a 0x21c4422823708fa 0x15a4361417f82fe 0xabe1688974846f))) (q (q (w 0x11f607680e9016d 0x13923cac6df0ef9 0x1dc23f5c7710e1a 0x8140f2492592ce) (w 0x114c233420582c6 0x18242ca4967896e 0x44009803292eb 0x26161da81669307)) (q (w 0xa22505c64914a9 0x1cf251bc0ad04ce 0x36239ec5770af2 0x188c3474a55828e) (w 0xb8c15d4ab78aa2 0x15b4132871c95df 0xcde19b8b289613 0x1b6a531c57514c5))))) (q (q (q (q (w 0x82587c56d04ca 0xdc418840218832 0x2d2e17187c29653 0x2af2320c641050d) (w 0x2d5e4be83170486 0x2d8e18982170631 0x2dc646985a110b5 0x13fa5b9c71d0e05)) (q (w 0xd1c02a4b7581fa 0x11241eb4b77868a 0x13c2fa43a18742 0x113c27f4b7980a2) (w 0x2df6361877096f7 0x1a6a5bfc3310511 0x6c22b5c56b0ada 0x2e062c985970c2a))) (q (q (w 0x2e0e0a8814b0629 0xa925c2c6091319 0x7d42e84b8786ba 0xd9e1b38ab89713) (w 0x29f21fcc39307f1 0x3941894a7d88fe 0x14e433d84e7069e 0x2e3624084a49717)) (q (w 0x197a5c7c5ff0d75 0x132c3994b919632 0x34004800b1727 0x2e5e06c84ba972b) (w 0xa2437d877713c5 0xcc405985111733 0xb141a889ee9737 0x2e760fd831693df)))) (q (q (q (w 0x6ec5cfc3310709 0x7d41b983188377 0x2e8e12583829743 0x2e96389877313c5) (w 0x272a5d3c1f50631 0x6942cc4ba98a22 0xa1c10483849757 0x14343304209865a)) (q (w 0x240e0448902975b 0x5860b28161050d 0x1c4a0b2c1970581 0x2ec632f8baf8ee6) (w 0x19ea5d9c2470365 0x1a3a09bc1370272 0x173a09cc61f0a9a 0x1a325dac4f908ae))) (q (q (w 0x18342e74bb78a66 0x93c31c4bb98816 0x17e433c4bbb88b6 0xce4058828e977b) (w 0x2f0606b82c0977f 0x36a5e1c77711e9 0xd3c5684bc5828e 0x15d430e8b88978f)) (q (w 0x1e3e261878e9713 0x1e922dac5b51289 0x243b08a7d0f1e 0x265ca800d0016) (w 0xaf2005c2e50cb1 0x994145400d81ae 0xcc433146598302 0x1e3e3258a388cc7))))))))) (q (q (q (q (q (q (q (q (w 0xa6c14f82e70325 0x29f609281088f4b 0x1e3a5cac425081d 0x10cc1db478f8012) (w 0x4bc09283149793 0x243e004890e9797 0x24322f6c0090bd9 0x2402a490d8012)) (q (w 0x2446004891080ab 0x276a47fc00911fd 0x2456049db8012 0x2a260048a889583) (w 0x1e0256dc00915b5 0x2401b47818012 0x28e60048a38806f 0x1ba01ac0090069))) (q (q (w 0x24019406f8012 0x1ae004806a8067 0x2a2a357c0090d5d 0x243eb4a8b8012) (w 0x1b6004806c8faf 0x2a3254ac0091529 0x245a24a8d8012 0x2d260048b48968b)) (q (w 0x260a59fc009167d 0x245bb49838012 0x22e432a888a8013 0x664065883a8cab) (w 0x2dde32a82a5054e 0xe861f683a107d1 0x9845e6c2c50549 0x4c0078732979f)))) (q (q (q (w 0x1f32399c7f70022 0x2dec4ee47cd8146 0x16043204b7b8902 0xf0c0d680368c83) (w 0x164a5e8c5950b26 0x1e041398a0b073e 0x282e13b857504ea 0x110c09b823111d9)) (q (w 0x9dc3c741378cf2 0x53c06c423184ea 0x1d6a3c7ca4712a2 0x200c008800f0026) (w 0x2f560d2859497a7 0x2f5e2f683470cdd 0x19bc335834311fd 0x2b6623c8ad897b3))) (q (q (w 0x2f6e21a812f00a9 0xe25eec6dd0f11 0xa043ad4bdf85ce 0xcf402a4be184fe) (w 0x7dc2ea4be38676 0xafc5d982bc97cb 0x2f9e13983109767 0x2843264be9867e)) (q (w 0xe745e440a38146 0x2fb61ce83b697d7 0x1a725f7c10509fd 0x27c018469d8c8e) (w 0x205420884fb0afa 0x12d429c869d0746 0x14cc29e88110966 0x19c0328069009a))))) (q (q (q (q (w 0xe741dc469d8c8e 0x18fc521863897e3 0x1342ba881d0bea 0x209404380850096) (w 0x2024288869d1492 0x1a541f688251052 0x1342498bf10d2e 0x19444f680870102)) (q (w 0x13fc2ad84b48c7f 0x15f4018809b0132 0x176c31c881d0b8e 0x21403280690bb2) (w 0xe1a34ec647010e 0x23d44cd8a43975e 0x144c1a681590662 0x1a404d80bd0fee))) (q (q (w 0x19c032804b0092 0x15f43134513904a 0x295c34e85130062 0x214033804b00d2) (w 0x1a5c41284a1010e 0xb0c32886951052 0x127c1ce83b70cae 0x191c4f6863f101a)) (q (w 0x294c2894627809a 0x195c16186271266 0x27b431f880d0942 0x20a434b88250c8e) (w 0x1182289c6510d2a 0x41418b46278e5a 0x27b4323849e8c7f 0x24ce2898a588d3b)))) (q (q (q (w 0x24cc4088a3d07d5 0x144c41080870102 0x1a76026869d17da 0x9721ebc3a307ad) (w 0x2fc450849338746 0x1a742898821009a 0x1a7620684f88a27 0xa7a48dc35d1235)) (q (w 0xc8432f499b8186 0x19341398a5a9423 0x247251ec51309f6 0x1234326491d891e) (w 0x294e0b883189493 0x252e04380851295 0xa2228cc5190cc1 0x29661988a5784c2))) (q (q (w 0x1fda52dc09d0c99 0x65c0e8817d1446 0x2041628261179e 0x288e38286fb010a) (w 0x27fe162826113fd 0x20440e8813d14f1 0x288c4ff8197101a 0x2041628261179e)) (q (w 0x1c1437d89ed010a 0x4f44b087fe827b 0x19e4401835d0f0a 0x20424ffc80306ba) (w 0x206440483eb0792 0x20842ce85a30982 0x27fe043808113fe 0x2064404898d1021)))))) (q (q (q (q (q (w 0x144c2ce85a30982 0x2fc61cf825c9447 0x288a5f9c5390d89 0x752511c9ff0bee) (w 0x21404081d702d2 0xd7409e8bc297eb 0x14244da8bf2827b 0x123c24680309787)) (q (w 0x2f0c40a864d0063 0x7545fa81b71416 0x209409e87ff05ce 0x18e434b85d90bea) (w 0x17dc51188210c7a 0x12c034804d13fe 0x214040806700ca 0x2064018513010e))) (q (q (w 0x4f628989f90c99 0x13fc3f7830f0c99 0x5c20684f90bae 0x4f44f685130092) (w 0x2062018c0310c52 0x201a024c6090b42 0x4f618d83211546 0x204429984871479)) (q (w 0x1dc44af89af0d8a 0xc413a813d0cbe 0x1a42ec8bc3102a 0xc64f6806500ce) (w 0x984198877f11e9 0x18f2034c2c9030a 0xe0c04380850062 0x12403280670ce6)))) (q (q (q (w 0x1fec2ec80690ffe 0x1342fa88030102 0x18e2018c8250096 0x21c04280498092) (w 0x12e04087fb0062 0x1360438085141d 0xc840ec8be7100d 0x1d5c32f85b90636)) (q (w 0x13433c87830ee6 0x1ffc025881d0ad2 0x19cc032838300d2 0x1fec401835d00ce) (w 0x12e01888250102 0x12c2ed80491039 0x21c04288250062 0x27ec51380810ff6))) (q (q (w 0x64a018c0810ff6 0x121c51d404982d2 0x1361388aee8097 0x2562032c20b04a9) (w 0x202423f81670762 0x1fdc26584d1101a 0x286c4f685131022 0x291433c40318062)) (q (w 0x1a600b802480cf 0x252a040c2610ebd 0x21601888290d2a 0x2082043c2610551) (w 0x20a2042c08509a6 0x2064515803114ee 0x8bc12a4031810a 0xaea042c387071a))))) (q (q (q (q (w 0x121c4ae413d833e 0xc601887f68417 0x19c2117c1f70ba1 0x5ac0c942a9867e) (w 0x1d7e1ae8bce8a27 0x239a3bfc3270cbd 0x14fc4d147ef87a6 0xd7407086c48fef)) (q (w 0x2cc16382888ff7 0x200e00a80248fff 0x28c2403c47f0c99 0x20361988809858a) (w 0x204645984bd117d 0x261a40ac0111689 0x69c46748198062 0x443c0481d90ae))) (q (q (w 0x2086018800f0026 0x2082412c09f1789 0x4c39448299382 0x1ca60188011001e) (w 0x239e1f4844907d9 0x295239ec5750e79 0x11345f8494b813e 0x2576120896c92b3)) (q (w 0x2ca2088c2070221 0xe4c010420784f2 0x25b62be8be48043 0x2f524c3c5791559) (w 0x191c56d49a38c2a 0x27e61688b9a93db 0x2cb24fdc2f11285 0x120c57149ff8f56)))) (q (q (q (w 0xe33980029417 0x14a629480510a59 0x14b6018812100a9 0x246a3d4c27d0f51) (w 0xa14001491b8596 0x283e2d088508007 0x12d240ac0311029 0x92440a4a1b81ae)) (q (w 0x288e2d0884e8493 0x752515c14d126d 0x10ac1dc4a31847e 0x216251ec3e907d6) (w 0x3c3a64a558b42 0x2ab601880110026 0x1a2256dc6210d15 0x2b6a571c5510c3e))) (q (q (w 0x5c40d94adb86ee 0xd32577c2e50632 0x68c15d4b298256 0x4942188530965b) (w 0x277e4ef850109f2 0x20ea507ca0f1185 0x3c4c14b458996 0xd4458149838062)) (q (w 0x20b442f8b9b8596 0x27c0834bc590ba 0x2f9e027853097cb 0x140427c8125020d) (w 0x2fd60a6837a97e3 0x19725fbc1851091 0x2fe62358b7d96fa 0x21725fdc4270821))))))) (q (q (q (q (q (q (w 0x181a5fec85f04d2 0x19dc27282390882 0x181e4af870d0cf6 0x249a5ffc7731421) (w 0x300e5088c019366 0x2792602c3ef1279 0x1e0c33f4a3f947e 0x17dc51f4c078e3a)) (q (w 0x302e4d98a109813 0x28743b84c0d949a 0x2c2a607c65d143b 0x5340544b0b888e) (w 0x304e069806a9823 0x217260ac4d31059 0x20b260bc86d059a 0x17e44354c1985be))) (q (q (w 0x30761e284b29837 0x19e260fc0fd062d 0x11342c94c218bee 0x2f960a38be49847) (w 0x36a612c6250d1d 0x1d4613c3d3002e 0x3541604c2980e2 0x6420481fa9857)) (q (w 0x11341cf840e985b 0x191c0a78b64985f 0x2f5c3354b658c92 0x90c0fc4bd78062) (w 0x7e62e785d30afa 0x13fa618c4cb1061 0x5445614c338a36 0x30d604c80d89587)))) (q (q (q (w 0x12d423f848b0185 0x4945f24c37986a 0x140410584f91873 0x30f62288c3b890e) (w 0xafc2cb8a2b0b29 0x17b42e84a2b8062 0x14444f24c3f8062 0x2d045d78a109883)) (q (w 0x89411182a09887 0x3116097834a8543 0x27525f1c03117c5 0x10d42524c478962) (w 0xb02624c6470866 0x1d12625c68b0492 0x154c2a8801115be 0x15440074c4d8062))) (q (q (w 0x31360188c4d0aa6 0x1ba601880130dd1 0x19b4627c223053d 0x28da628c0310012) (w 0x8840ca4a3785a2 0x147c28d805498a7 0x179c2e94c558062 0x4401b859898af)) (q (w 0xc440a800f0026 0x316e1e3859898b3 0x52453e4c5d8c26 0x243a53ec3170622) (w 0xc42f6490f8062 0x2436018890c8bdb 0x24da02ac03100a9 0xc401d49378062))))) (q (q (q (q (w 0xe601880388077 0x23fa488c0311221 0xc44ed48ff8062 0x29be0188a6e93b7) (w 0x269a560c0311581 0xc454449a78062 0x2b7e0188ade9513 0x3a009c0310025)) (q (w 0xc4008400f8062 0x2a2e0188a8a8023 0x2a3254ac0311529 0xc45a44a8d8062) (w 0x2cfe0188b3e9693 0x2f62004c0310011 0xc45ef4bd98062 0xc60188bda97bf))) (q (q (w 0xc42582c59d1609 0x1540a4834103d6 0x11fc3e14bdb8212 0x2a241544c5f8c9e) (w 0x27dc2ed893898c3 0xbb414c49398ad2 0x31963498bd898c7 0x276c633c3411511)) (q (w 0x241a634c69318ca 0xd0402a4c6b87e6 0x2fc14f43438686 0x5240844c6d8c96) (w 0xd1414f4c6f862e 0x42638c64b031e 0x2bcc2cb41f383e6 0x17c40044af38b2a)))) (q (q (q (w 0x31d6337866b18e7 0x256a63bc18d0531 0x107c4814c798ee6 0x8241448161023a) (w 0xa9415389e311ea 0x1bec38287730d5a 0x19e43c287830f16 0x58619882c504c2)) (q (w 0x19b433585250011 0x31ee4ed8c731207 0xb3616f82cd105d 0xe255fc341157d) (w 0x4645a14c7d85ca 0x23d44f1820d026e 0x1ddc3c28b9f070e 0x58208cc3310e2a))) (q (q (w 0x4de1ae858b0ae2 0x13e407e840500a9 0x1520b0c48113ba 0x29e40b3812b0866) (w 0x162e0d382be841b 0x29fc34586171305 0x2e3e3008b8e9687 0x5b60b9816d03a1)) (q (w 0x1a3a4c5c98b0ac5 0x122425d4c7f86e2 0x18944c14adf95be 0x11241e94c818c46) (w 0x32163b98aa89907 0x321e2bc85770065 0x322613882e11659 0xc845818c790e25)))))) (q (q (q (q (q (w 0xbe428186f298f3 0x2d2425d46f38dc6 0x4400d4b49835e 0xda645c013001e) (w 0x32361e783d1001e 0x323e13882e11525 0x2b7c25d848b00d5 0xde403889770b22)) (q (w 0x11a56fc55301ae 0x87c0ad46e18dc2 0x260a10fc63d0c6a 0x12ea648c6130c2a) (w 0x42649c0d50916 0x325622b81510496 0x92c00780130e81 0x18ea64bc15108ae))) (q (q (w 0x3546434c99847e 0xf3c2cd4c9b92a2 0x327e1248596993b 0xe1a64acc95192d) (w 0xde45e04c978662 0x321c64e80329783 0x2f041608c2b1902 0x320606b8c809943)) (q (w 0x316a651c3cf006d 0xf0c4724c5b8c46 0x128c3d6802491cb 0x329e0d182c0994b) (w 0x32a60ac83310109 0xbe2655c27b00d5 0xc9c3bf87958f2a 0x3c0d78c2a995b)))) (q (q (q (w 0x12c44c34c2b84fa 0x32be0d782c11942 0x192413d8ca30b35 0x154461581af195e) (w 0x85c0fd4caf8aa6 0x52c13c83191586 0x32ce3498c7a9963 0x32d62bc85770eb5)) (q (w 0x25442a985511305 0x48c0854cb7948e 0x32e61e485988217 0xdaa588c0e91621) (w 0x192414e436b8e1e 0x32ee30d868e8e1f 0x12045bd8a7109fd 0xd142f9866c997b))) (q (q (w 0x1a76246869c997f 0xe0a660c51f14f1 0x51c18c4cc3848e 0x2f8c60f4cc5829a) (w 0x9cc2e885e91582 0x1542028a8a983f 0x2bee57d88a8998f 0x2bee57d84bd15fd)) (q (w 0x1932664c53d1179 0x14f445c4ccb8af2 0x333e52a88d0999b 0x20ea4bfc97f11a9) (w 0x334644788690d9a 0x22f2669c2631359 0x238e47188a3097e 0x4266ac121020d))))) (q (q (q (q (w 0x13f266bc37906ee 0x174227ec1510292 0x213266cc24b0486 0x4266dc8ad0b42) (w 0x5ea66ec37306ea 0x4d416b4cdf83e2 0x338e269884299c3 0x339602880530695)) (q (w 0x339e453859f11a5 0x33a6246848f00d9 0x222266ac09b19a9 0xb144404ceb82fe) (w 0x1e0c33d4ced85a6 0x235c2fc88d099df 0x33ce1cb83d299e3 0x28e2670cce1124d))) (q (q (w 0x33d62a38013001e 0x13e260dcc1b10d1 0x2fdc42f4cf78902 0x33e6138829c97ef) (w 0x33ee538839900dd 0x1e6a67ec07506f5 0x98c5a9495592aa 0x21e432a884e96a7)) (q (w 0x28be13b8a2e8cab 0x33fe53c8099096d 0x113c5f7c48f17dd 0x33ec27c4d01801e) (w 0x2b940fc4d03923a 0x123c27d4d058496 0x33d2683c14900d6 0x2f8c14f4cf5890e)))) (q (q (q (w 0x4940a481069a13 0x52453885009a17 0x342c2804d0d80e6 0x32661258c989a17) (w 0x2a2687c0a900d5 0x5340a4806b04fa 0x222c06588309a23 0x34561708cf89a27)) (q (w 0x345e096812f053d 0x346613a82771471 0x342a68dc17f112d 0x342e2468017081a) (w 0x342268ec14d1305 0x15245654d0984e6 0x19242be8d0e9597 0x34360a88d0c9a1f))) (q (q (w 0x175268fc53d1175 0x9e45ce4d2183de 0x8fc1134b9d86da 0x1b344204d238486) (w 0x2a12692c89510de 0x41a542c66113ca 0xd5c4484107801e 0x34a61ab88949a4f)) (q (w 0x16c41db843109f1 0x34b60a58cd49a57 0x21da697c1350469 0x349c4ca436386c6) (w 0x29ec5fe4d279176 0x2ff61a8888294f7 0x13fa698c79300d5 0xca699c4f91a5a)))))))) (q (q (q (q (q (q (q (w 0x12dc32680d50afa 0x40469880549a6b 0x7b42ea4d3181ee 0x7cc2e84d378afa) (w 0x26451c4d398afa 0xd744394d3b896e 0x34fe2288a709a7b 0x5ea655c27d1955)) (q (w 0x16743944d418316 0x173c12285d49a87 0x351e176876c9a8b 0x1e026a4c0990065) (w 0x22024c3c821130e 0xd4443b4d4b84d2 0x62637081889a9b 0x222c43c83510ca9))) (q (q (w 0xbe411981e48cab 0xb8414c41e585fa 0x102c5da46e184e2 0x2d465a888b4976b) (w 0x223a664ccc911b9 0x14444444d4f86ae 0x121c4b54d51912a 0x2d3e5a7889692d7)) (q (w 0x97204fc09f0065 0xcc442f4d5388a6 0x278c42f4d558642 0x2a0a6abc6610642) (w 0x30043714a838332 0x13fc2d280a49803 0x14444684d598c96 0x131c4544d5b915a)))) (q (q (q (w 0x21f258ecb1d1136 0x5bc3b64d5d86a2 0x9c41718cf90c9a 0x2a0c05a86e29abf) (w 0x214c3b58868816b 0x358e0398cd49ac3 0x12046998cbd14e2 0x359e6a48bb29acb)) (q (w 0x423edc0750fb5 0x14444574cdf99be 0x35ae0fb83189ad3 0xc626b6c35d10f9) (w 0xd7443f4d6f8206 0x214c2fc88549ae3 0x35ae13f8d6a9ae7 0x2982551c27f1545))) (q (q (w 0x175227bc64909ee 0x28e43eb4a61861e 0x35de34a8a7e9aeb 0x16945da8d450025) (w 0x1b1443f4bb5891a 0x112c22b863a9a8b 0x35ee2cf88ce9af3 0x68c1264d7d9146)) (q (w 0x36061ae88809aff 0x360e43181851099 0x361633b85f91a89 0x19326c3c51110ed) (w 0x7ac18c4d8984e6 0x9c43264d8b84fe 0xdc01984b89b1b 0x2ff65fe88949b1f))))) (q (q (q (q (w 0x21da6c8c9e310d5 0x2d3a6c9c84d0332 0xcc44364d9586ae 0x4c08185009b2f) (w 0x90c0fd4d99891a 0x2f8c6cdc97d062e 0x2b126cec501084e 0x14c5f34ac58992)) (q (w 0x101e203801297cf 0x34226cfcb6318a9 0x181435d4da18a36 0x2f8613c8be09b47) (w 0x14c2374c00f0dd1 0x140462a812f084e 0x41448e8b630626 0x369e6a484a29b4b))) (q (q (w 0x9cc0828d9d1239 0x26d64da86789b3b 0x4231fc2810c7d 0x9fc18c824d0206) (w 0x33345de8d1e9b53 0x424bcc95f12f2 0x24aa68fc36f06da 0x144444c4dab8a9a)) (q (w 0x36be2088bee9b5b 0x27726d6cdad1149 0x360446e4db198aa 0xc9c13182f69b03) (w 0x36d609285009b67 0x2e323c3c7590f0d 0xb7c4154db7817a 0xf0401b42dd85ba)))) (q (q (q (w 0x301427c4db981aa 0x1d5c3b989e50a06 0x36ee5ad8b8c980b 0x1462289c2150a25) (w 0xccc32f43398672 0xcac58a45198bca 0x36f60048670962b 0x1fd221bc465086d)) (q (w 0x31540b04dbf89a6 0x11840aa856282c3 0xdb43744dc191da 0x4d44934dc386de) (w 0x371e1408da49b8b 0x2a562be827f1529 0xc642a581f5001d 0x4141408da50eba))) (q (q (w 0x2d8c6d84dc9890e 0x1cb46e04dcb8206 0x373616d82349b83 0x96c0f78191044d) (w 0x30440074dcf8676 0x25b2608c2811b4a 0x1b8c4474da5880a 0x15ec20687689ba3)) (q (w 0x443078d389ba7 0x1ac26eac57d1772 0x1bc2084dd7866e 0x64413982989bb3) (w 0x368c33c4ddb8676 0x15041958b150d62 0x17ac6e7432b8a7e 0x368e130884a962b)))))) (q (q (q (q (q (w 0x373e28a85e30cb9 0x226a09ec27b0279 0xb4c1c2489b8a7a 0x192418b4385863a) (w 0x37761a081ef1a42 0x19326efc481093d 0x2e326f0ca190502 0x79c1884de3997a)) (q (w 0x379e13186c29bcb 0xc5a6f4c2430625 0xd540784deb84fe 0x17a46d242fd85fa) (w 0x20c4371884086ab 0x2a7e54f8d189b4b 0x20ea68cc57d02f5 0x134c4204ded89a6))) (q (q (w 0x37c63b481609bdf 0x1ba6f9c4050685 0x5c40db4df5820a 0x2d6c65e4df78482) (w 0x37ee38c8bbc9bf3 0x18fa6fecd331719 0x29a6323810514d2 0x2ed26ffc9451789)) (q (w 0x1b25dac57b081a 0x35a2700c373152a 0x1f9e5428d510fce 0x280a701c3770d15) (w 0x235a501c1070026 0x63c62a4d699ad2 0x38165c6876d053a 0x312a278c4f11b3d)))) (q (q (q (w 0x2d0e13c83711686 0x284417b85d9160d 0x2c1e19087730e12 0x2ee2625ca831101) (w 0x102c6f84d9f9582 0x367c6da88f89be3 0x52466a4d9f8816 0x21da6dac9dd171a)) (q (w 0x364e4448d9315ce 0x371a703c4270a01 0xdd40358dc7891e 0x312e62588ce9c13) (w 0x30f2705c40b0ed1 0x6443704c3d88aa 0x383e2b388689c1b 0x21dc708c4cb105d))) (q (q (w 0x251e4a380f09c27 0x1e5267ec07319f9 0x9a41908a1106a2 0x2fe62888bf88f2b) (w 0x244427985ef1a6d 0x13e461c850089e7 0x22bc2fc88b49873 0x385e60d88709c2b)) (q (w 0x386625989591871 0x3621b1c3631111 0x15ec6a44e1b802e 0x9c46af864d1766) (w 0x12d25d9c2e30ab2 0xd26afc4871c32 0x87414f416982d2 0x35243b6421b8436))))) (q (q (q (q (w 0x1bc0368a029c33 0x34a44ab4e1d80d6 0x22cc46f884110de 0x91c0db4e1f912a) (w 0x31ce639866e848f 0x1a5c65f891118e9 0x388e2d088489c43 0x216a712c13515d5)) (q (w 0x2c0a713c8a70b4e 0x1c0416b4e298596 0x353442688351b26 0x2baa16bc8b3116a) (w 0x20d44318d57175e 0x251a6c9c8b3116a 0x37fc3028205168e 0x19e417b82f9178a))) (q (q (w 0x1ab42388bbd06ce 0x1bec36d895f0e0e 0xc843bb87710efa 0xd9e1ab8a7b1aae) (w 0x11c6420895710dd 0x37421b3c35706ce 0x234c6a7883b16aa 0x22224a3c88f11a2)) (q (w 0x2d3c53349579b26 0x159c1b388df110a 0x255c161817f05ca 0x299e26b89571862) (w 0x19324fcc9f91085 0x4b468b87a502de 0xa41f6842d0a62 0x2f7c4e28a9f0782)))) (q (q (q (w 0x12cc5f38c4505ce 0xa657d8657090e 0xb944388e0f06cd 0xa40bf895714ce) (w 0x12d4063850309ae 0x2bec32b82c3090e 0xd9e1738e228053 0xa41b38a6710bd)) (q (w 0x140c25a8657018e 0x22b2014cafb090e 0x30a014c029168a 0x952061c09b0242) (w 0x249a1b3c46100c2 0x17943c1877d0656 0x32b438486df0bc6 0xd5c27d80e5135a))) (q (q (w 0x202c3ea886304c6 0x27e2195c8890f3e 0x27e443846df84c6 0x10e02181188fab) (w 0x22224abc6db0231 0x2a0c41549ad85ae 0x1c143568b41105e 0x144437187770efa)) (q (w 0x221405a885a938b 0x388c05ac511138a 0xb0c17182e7135a 0xcae19588b4938b) (w 0x299c42f8b411059 0x121c16184b5018e 0x14446ab877d0d5a 0xa44e2832b165e))))))) (q (q (q (q (q (q (w 0xa657d84870cae 0x34a423882e714a9 0xa444a88b311be 0x356c4a340298cae) (w 0xa632b80290586 0xb5a195c26317f1 0xb0c17182e7016a 0xb5e49e88ae816b)) (q (w 0x11c61348b03105d 0x27161348b731505 0x21da014ca770051 0x2e6a4fccd4d1c52) (w 0x221a533c77d0d5a 0x27f2597c8490b4e 0x27f638082690596 0x1a3a5a3c351105d))) (q (q (w 0x4d44ca4b5599fa 0x20d41ab8aeb026b 0x2fe645488b510c6 0x32b616282cb1059) (w 0x225a23ac47708e9 0x22d443888df0dbe 0x1b8c5d78b4088ef 0x2194261882c8dbf)) (q (w 0xa651380289683 0x2ebe25a8db90965 0xd5c5268b3916a5 0x2ce604581e4949b) (w 0x234a6a7c53d1549 0x181433e4d938b3a 0x1f41c64db986be 0x8940184dd180f6)))) (q (q (q (w 0x2e561cc8b948063 0x3252257c4af0f99 0x10641fc46878d0e 0x1f3603a8c2c87f3) (w 0x2a32616c2f11b29 0x12046194a8d8afa 0x325623f8c1c9867 0x832503c579140d)) (q (w 0x342c34e420d844a 0x3406680891c9a17 0x380267fc48519fd 0x192c54f4d958c42) (w 0x30ee2a48c3a953f 0x343a66fc27f19bd 0x5446834d0f8c8e 0x359624e8d649a0f))) (q (q (w 0x2d5a2a6c54d1b3d 0x14c6284b5784e6 0x32c60388cb098a3 0x366a657c625195d) (w 0x2f6c0864d9b84e6 0x4de016813697b7 0x32a2608c1051821 0xc41064ca985a2)) (q (w 0x343e2bd8d0e841b 0x32c26cfc5ef1bb9 0xddc6574cb182a2 0x33d62a58cf4995f) (w 0x1a5edc01517b5 0xb1440482890302 0xb14168882e800f 0x4c008873a9bbb))))) (q (q (q (q (w 0x125c144473b801e 0x1a5430c868a9bff 0x18f421786369c03 0x383e1578842885f) (w 0x380209bc137170d 0x2e6c41b4e0186ee 0x31ce63989089c53 0x159c57cc26915f1)) (q (w 0x10340fb806a9c57 0x104400c81fa9c5b 0xc5c0968c111c5a 0x109c5678be70a62) (w 0x1c408184fb0a02 0x301660287829823 0x1444716c26116f9 0x2d4446f88850fe6))) (q (q (w 0x15ec5244b51916a 0xd7416289569493 0x17dc54a495784c2 0x38be33d8677069e) (w 0xaf416082e50365 0xaf457782c09c63 0x2ca40544aef84f2 0x38ce1408ac316c6)) (q (w 0x148c1a188ff0cd9 0x148634b8bd90a42 0x15ec291c40d0bad 0x2f6631081f51b2a) (w 0x2e826cac40d1b31 0x2f665ec8281020a 0x1a3250cca1912f5 0x38de2a78e3586ea)))) (q (q (q (w 0x984162813712ad 0x255e5b181fa826f 0x260c5e98be114c9 0x2a2532c8150026) (w 0x4144ea8d9b052a 0x38224eac2731b3a 0x10145f14bd38a9e 0x64c110863e97c3)) (q (w 0x7d460f4d9b8a26 0xc45dc4e098c1e 0xe0c0078d010626 0x2f842804bb9820a) (w 0x2f86082864714d2 0x2f8a71cc15b0c71 0x44081831706aa 0x7dc7048c1f0c1a))) (q (q (w 0x1a8a1aac2730afa 0x176c607426d84da 0x282634a8a08983f 0xafa704c17d0b09) (w 0xafa71dc033006a 0x3541b7875d1032 0x15f471d87a9020a 0x9e402582e51492)) (q (w 0x38ee112834c8f53 0xe7c71ec94b0a01 0x38fe24384b3096a 0x2a4189812b0189) (w 0x41424380d506da 0x27ce16289f2818b 0x390646685a110a9 0x2cb613c836d1659)))))) (q (q (q (q (q (w 0x151c2a5801119e9 0xfa41ce8a3c99eb 0x390e0ba82c087d3 0x9843ea4e4593da) (w 0x14045fd84fa8fab 0xf141e0894b17f7 0x391e24384b3096a 0x21da724c1fb0629)) (q (w 0x2222725c8350596 0xd8c41a88630d9a 0x39361ae82a686c7 0x393e44189e310b9) (w 0x12cc25a89591c79 0x134441a4e3d890e 0x132c4194e51898e 0x226672888991ca7))) (q (q (w 0x22cc431833101c1 0x35b433d4e51906a 0x1f544384e559b0a 0x23ae47585848fab) (w 0x36425b6c27f16d9 0xd746fd4c419882 0x1c746ff86609caf 0xb1442587730df2)) (q (w 0x37fe130833106ba 0x235c0ac82cb1cad 0x395e46888411106 0x198432f85db1ad1) (w 0x1dc44af8e549ad3 0x1f544424e599ad2 0x2ee4121863e8fab 0x34c6e4828114d2)))) (q (q (q (w 0x121c25a8e3f1b1e 0x2ee6265884094d3 0x2b3c5344e5b9166 0x29a671f8d8f123a) (w 0x2a8651c80d91541 0x19842888e511b0d 0x19ec18d87830ee6 0x3c1a78243062e)) (q (w 0x2a846e48281020a 0x29a429985470a96 0x2db432886971cb6 0x22644b084870f52) (w 0x176c43547a995f6 0x38446ff8c0f14d3 0x39426ffca730a22 0x22b443b8d8506ba))) (q (q (w 0x391c2998e5b1bfe 0x121c32889a10d2e 0x1ea457d889912c2 0x1a5c3ea88de8f53) (w 0x22d44b086511342 0x1f564e387a98f52 0x227a6c2c5a71149 0x31467a49c39386)) (q (w 0x2db45248baf1aea 0x31613c8afb090e 0x277c208842307d9 0x391456784b109f2) (w 0xdc68f81790622 0xfa46f083c50782 0x12c1718c7d018a 0x195c290848704f2))))) (q (q (q (q (w 0xc5a025cafb0faa 0x144462040c59bd2 0x195c3d482e89883 0xa540624de98096) (w 0x152c623800f0152 0x2db401b810517c2 0x2f8624382730c9a 0x9cc4cd80fd0189)) (q (w 0xc6c72c8b70988f 0x152c008816f188e 0x3784667857f0a66 0xf141e08be11c8e) (w 0x9cc5ef864d07d2 0x148432b804b1bd2 0x1f5457d87a9090e 0x33ac0bf8c308097))) (q (q (w 0xd8a3d4c04b1342 0x1dcc3568d570a22 0x387c4a187830f16 0x14cc3d48a2708ee) (w 0x251a014c04b0052 0x214c41d8d5b05b6 0x1ea64b8802886c7 0x30c23eac9610051)) (q (w 0xb0c4d68bb9016a 0x250a05ac65706c6 0x1f5405a43639442 0x12c0148e210f52) (w 0x9640d181d48053 0xdc01984ba8097 0x1f9440d8906816b 0x385445647a98f5e)))) (q (q (q (w 0xa653b80288f5f 0x1f5603880731b29 0x40c6e38d6b00d5 0xb145cc49078faa) (w 0x2094160494784c2 0x1ffe13087fe935b 0x6525dcc3ab0b09 0x8741884c478446)) (q (w 0x35c2675c15b0426 0x26cc32f4d5b8bb6 0xa044d24d718cf6 0x2bde1308af6934b) (w 0x31431f827f00d9 0x37a62b785b89b2b 0xc426ffc2190c7d 0x11341f34e159c76))) (q (q (w 0x1ca62cf87289c43 0x165a1dcc3b907cd 0x308a22ac59508aa 0x9242c94c2388a2) (w 0x35bc62c4e3f8b2e 0x6ae2ca81ab02e2 0x4401b8c9f130d 0x371c4838b890026)) (q (w 0x9041228594930f 0x15dc2bc80b4993f 0x4c00880b49adf 0xd401b85969c8b) (w 0x23c61e688f09ca3 0x40c6c48acf0629 0x1854124848d03f6 0xa42cb8593006a)))))))))) (q (q (q (q (q (q (w 0x2592124c52117ce 0x20843c080fd19d2 0x241c4c386091582 0xe7c01b48219b8e) (w 0x13ec0818e3f12cb 0x10b431c498789f2 0x1654298823d086a 0x3664280861501fa)) (q (w 0x12344c38249073e 0x371c01488211ca2 0x5740a9423d8a42 0xd34026c04d01ba) (w 0x14409783a49043 0xc4c18c81711042 0x44304810316c6 0x8f413f83bf0356))) (q (q (w 0x20862908dc70052 0x144429e8c090b31 0xd400d80370e9a 0x15e439e87410ec2) (w 0x20a458e40358aee 0x208403980750c26 0x14846e38029006a 0x20a613f8cca9043)) (q (w 0x121c6b789bd047a 0xa42908dc71042 0x16dc3c38678847b 0x206449b85948f0f) (w 0x123c72848219c7e 0x36246084937891a 0x220c6c38e4e930f 0x273e70389ce9813)))) (q (q (q (w 0x281a0f5c1eb062d 0x18fa608c451089a 0x14c629881fb025e 0x21c446c856916a1) (w 0xe7c4b58afa96a3 0x261c280828100d6 0xa4410814d0206 0x37d24b5c521047a)) (q (w 0x308c2c98501079a 0xa449b896b0c26 0x2b360288acc92d7 0x2bea1d2cacf074a) (w 0xa44108987090e 0x25ac11e852104fe 0x1dcc6b48810930f 0x6b41c148118f06))) (q (q (w 0xefc4c3807308aa 0x8f6014823d12d6 0x25ae08289cf1239 0xd63238d6f0069) (w 0x2f9c03a83fd0a61 0x41448e896b0a02 0x191c2bc8575006a 0xd60148521047a)) (q (w 0x8f60f785eb0ba1 0x21c444280811085 0x115c2c940819182 0x103401b453188a6) (w 0x18740fa85d7134a 0x255e4ab8318930f 0x273e0a781511c65 0x5c2ae8ca31c7d))))) (q (q (q (q (w 0x327c4d24ca38a62 0x20846518e51001e 0x1d7c4374c9f8a62 0x328c62082d69947) (w 0x1c143b987571812 0x2d4433b87850f06 0x17dc0cb84ff07de 0x14cc2c985970492)) (q (w 0x24dc6c489cf0a62 0x5442a58cb10a42 0xa401a8c9f0206 0x2b3c0fd8b828493) (w 0x9241cf85a517ce 0x1c408189cf1ca2 0x36242908035193e 0x3162124c029126e))) (q (q (w 0x2c7216bc821130e 0x152c4e78e510786 0x8f466380fd05ae 0x3624124860914c6) (w 0xd42988521126e 0x204433b42498052 0x236449c88de85af 0xc6c0ec85f705ae)) (q (w 0x2b0c18c8d6b0356 0x442a5810302a2 0x14c4124827f077e 0xd429980290a42) (w 0x92652286768357 0x255a16bc3bf0021 0x2046038806b0502 0x255a49bc2411349)))) (q (q (q (w 0x244456749878706 0x269638289f29223 0x1d843a68511183d 0x15dc39e8cb50e82) (w 0xe41f449cf8af2 0x2b3c6d743e98792 0xa5432b4a45959a 0x2b3e25880a9052b)) (q (w 0x2b3c2cc8819126d 0x18543ed80c5148a 0x273c082898700ea 0x192432380350a66) (w 0x6ac2ba85790aee 0x18e249bc5210052 0x69c0ad8b9d0062 0x34042cc895717ce))) (q (q (w 0x114c2258457020a 0x1f5e2ae87db0fae 0x15e42bb8b930ec1 0x3c1b68c2a8ec3) (w 0xd43eb85470ec2 0x15d42bc85770c92 0x24dc29080290356 0x40c0a888108a43)) (q (w 0x15dc2bc85750a42 0xd601480350356 0x31620d5c3731849 0x1a546bb8dab0c22) (w 0x3922290c0350052 0x9cc27d83a517ce 0x1cc5e98957091a 0x40c1ba854f00e2)))))) (q (q (q (q (q (w 0x5c419e804c8ec3 0xc4c18c8487074a 0x371c3b0827f1996 0x40c71b8cbb0d22) (w 0x1484039854f06ea 0x175a026c029006a 0x18745ea43a58c3a 0x153e13b864c8a43)) (q (w 0x223a30ec331050d 0x1c0464b47d79ac2 0x2fac2eb4701854e 0x24de2d885d30b62) (w 0x2f124e7cb7f1789 0x1df437d86ad0c3a 0x2e6a30eca7b0eee 0x34cc25049fd93fa))) (q (q (w 0xb1458c4a458902 0x198e198866304c2 0x20aa4a3c331128d 0xddc3474acf859e) (w 0x2c7613c84f09633 0x2fc42038c111bb1 0x2d4634a8652880f 0xf4a5bfc6111269)) (q (w 0x188c5aa4b938aee 0x14041cf87be96ab 0x2e76347814917f6 0x342419d8215062d) (w 0x55c1c34bd384e6 0x2fec0288be497ab 0x127a208cc390822 0x2d1c4184be5997a)))) (q (q (q (w 0x23542ed88da968f 0x188c6e58a6497d7 0xa8c63f837104f2 0x8946ff4c098356) (w 0x16640d8825b0c72 0x4142808447089a 0x23c4009444780de 0x2e4c2cc48f18aee)) (q (w 0x22425c9c1a50b2a 0x15e40354c1f93ee 0x1fbc0354c2b8aee 0x1cc5ce47ef9856) (w 0x238e53b88e2973b 0x111a620c10117f5 0x252c06c8db1002a 0x31641e884bb0ec6))) (q (q (w 0x12040d58c091252 0x111e47186110a92 0x120427c85b11b69 0x238c3088a9d0a92) (w 0x2944034763888e 0x12042cd83cf17f6 0x2a7440c851f0a92 0x2d546498406814b)) (q (w 0x101e2a4807507a2 0x2942bb84110969 0x1d8c28d8481080e 0x238c2a484470c22) (w 0x15242408611173a 0x24a462c40a591c6 0x15d42a481ab1be2 0x36d465d44478c36))))) (q (q (q (q (w 0x2d5610986388ec7 0x146c56080c10ba2 0x34ac3b1851f18aa 0x32ec2238d0b0c36) (w 0x15d4240854d0a92 0x18e2052c8e3014a 0x75e12d81d70446 0x2942ce85a3113d)) (q (w 0x2960528a771afa 0x186430b810314c9 0xa8c13c8c7f16c6 0x167c451444786e2) (w 0x1d8e5aa85d28a9b 0x13ea23ac4750e39 0x34c244fc4811b76 0x13ec20280f71582))) (q (q (w 0x1b2471c69d09f2 0xea2532c5770af2 0x9cc2784b558786 0x8439183f8973b) (w 0x3664008879887f3 0x2fea391c4f50206 0x305a3ccc44d073e 0xbac0e74c0999da)) (q (w 0x1cc2058bf0982f 0x313e0188c4e9927 0x35fa4fac9f51061 0x15243e14c9784b2) (w 0x2bd442b454994ee 0x9ec1604af5960a 0x16620d4c3770352 0x2fbc5224c9f8c22)))) (w 0x148b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,92367500042293),(3,3434429106416349445111423792840035259767635972),(4,139101912670389),(5,140754199961769),(6,7932955736791659724959),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,963876983758012502),(16,1459212463790161989),(17,106663500726409),(18,98966516703378),(19,12080996517),(20,136904634491092),(23,12027664488512367419458),(24,15906611389),(25,106663500767378),(26,1144051209248342203),(27,109414427410578),(28,1376393),(29,1638537),(33,172884212840928843907943289145971823394820),(35,14610163604140780027908),(36,94569275646117),(37,828762948495548552),(38,136903896236219),(42,13691617436),(49,14942214005766452543494),(50,1369127825113989160),(51,4686036005154961473596),(52,107214464581781),(53,106663500832914),(54,106664373272722),(55,113812473921682),(59,981891382267494490),(64,93701122929993593387991102),(65,1319070),(66,96725281459813916304801824),(67,11437233557519181594646),(72,15769979936829933274843858372045950117769850368637283774627846),(79,106663500800151),(81,15167840403),(82,140202431127752),(90,8191322758108666937490),(91,10182981046451145187346),(96,114912791199944),(97,14228349077),(98,846779546229661850),(102,56830135562433993278825028779537268754),(103,28317832031714857941190544562782150670487830790150),(108,100066162565266),(109,117658348609682),(110,117659959222418),(111,117659959279767),(112,14130485216627453763609),(131,7600896323567142273179),(133,981888635099136155),(136,1342132618984276011),(140,8518926508084899576100688876322820),(154,176480139796542),(155,51510161012201296523880265518810185732),(156,1148547112294277310),(158,855785096552456355),(160,130869688240410236721250326),(173,97318457409704),(174,1319068),(176,8670969634171584471212),(178,855784546460942375),(179,120960709206212),(180,106663836426386),(182,806241101665296520),(191,139650057699387),(193,10182981049200192692242),(196,1541591888941272553707278082113540),(201,94569275629730),(202,98967590576290),(212,1148518522038804630),(213,1148544913472184495),(216,819750800968704162),(217,1035923583082487970),(218,1035927981128999074),(219,1035927981531652258),(221,792319406362154828956076138533),(235,8781587028974920605832),(242,6369414459848786694579663816376346),(245,6936818042713255731354),(249,1058459173606678686),(252,71939794188730202729169068),(257,1342104578082299938),(258,1342130966160039973),(259,1148521271623344298),(260,96725429042773705840017453),(261,1148538315932745878),(262,130306558042301),(263,1441182670104338464),(269,815249400968618132),(271,1153052360450621608),(278,11437233557518980358191),(279,8781713157805590405283),(280,118210520588467),(282,11806488197316097802265),(283,227056332455986),(286,1071985919098577069),(291,1035932929870848162),(292,4686036005155095937084),(298,1369121227842879528),(302,1035941177416278210),(310,119988322814695694584037380),(321,8338874184453332582580),(330,136901882716309),(336,1067454278904684692),(340,1139540462862295221),(343,11363577188362316300313),(358,12214804537),(363,127007418769566),(366,11275280441),(382,52177918696914427649436388845980712978),(401,1711436583984914485),(402,11363613216609780801565),(404,114859537981652103437107245),(405,37782916801077680915570741),(411,208915598319661),(412,1711436583582212125),(417,139101912670395),(426,1058466321506148515),(433,1400721750908461150),(434,16644735096),(435,831987587750781109647823962152),(436,210015244181535),(437,122106156644342787438133278),(446,139650796044470),(447,118211795738783),(450,11806461176817845182512),(458,127243058445614023782727747),(464,8486466160238618247304),(466,8671010170415783207082),(471,129208120066218),(475,112163609419970),(476,7822356348139019485378),(479,15503581347),(489,963883583378350274),(490,1035945575462789314),(491,1035952723227951303),(492,100067571908759),(500,8523418197380954661032),(508,3320792278522405650501),(515,42373889021485942711203463083947671710),(520,579423041849166354041236045975),(528,129661279064764051601571908),(535,1153052360316616880),(539,8707854107422429356228),(542,210015244394575),(543,3449175),(545,210015244378174),(546,125732343947000001010942022),(547,9408839397118221672621),(554,127008761307302),(560,1513254010252525640),(563,1035941177416278213),(567,1715923141249335328),(568,96720780746997206494937139),(570,1032559564415918351057835573252),(571,9372081013111265853566),(574,83419239239165634297397269),(584,981902380739748003),(586,209465488687166),(599,14967005335),(615,1638521),(632,67405768890801585246396594),(633,9335110968720198623395),(635,71032767728592055201939643),(638,990912328102305951),(647,1886474566522034645188754758746116),(649,11476992165),(652,25502392365),(656,1058472921193111721),(657,8781708649257691013290),(660,138553297944788),(662,112161730027669),(664,127008761438415),(676,17114587355),(678,136352864600167),(679,124258908283027),(682,139652943790294),(684,129206710608035),(688,16643334161),(693,1751954682080706564),(697,1878059874593038386),(709,8523224525002509721750),(722,990912328639266975),(728,13624737989),(730,4612100382032457539620),(758,139104127639708),(771,562167573798011413349219853654847337398278),(782,115157047326842945460961316),(787,1765455589385273416),(799,986391685037899923),(800,11363685296194319745077),(802,235302065684530),(810,767592345487607844760214749240),(812,1387139475112747028),(817,4612172457768370216980),(826,1144020970262388862),(835,131406606360702),(845,14351864145614343290884),(846,1058467972988494019),(847,14499438098204019703812),(848,11252856182725641633796),(849,14647012050793696116740),(850,14794631044877875544068),(851,15089787958356128956422),(852,122060220833942),(853,3481897),(854,3547457),(855,71939757254721205549359317),(856,14315015698961427202052),(857,14499483139698522718212),(858,1441185969377509401),(859,124825059142337090847719446),(860,14942204997467551956996),(861,14351918195407746891782),(862,1441185968840581145),(863,14610172612439680614406),(864,129660762420795607546544150),(865,227055728476210),(866,210015244501047),(868,119860995530845),(870,1441185969578876953),(871,3252503),(872,1582161660512826952449269436645382),(873,3186971),(874,3219739),(877,231453774987314),(878,3514715),(879,4686035995257142181913),(880,846777347407683748),(881,208915598639163),(882,3186987),(883,3219755),(884,1117005968963780728),(889,63144699026110624466972192803066961970),(892,3416373),(893,3449141),(895,3547445),(896,309503750237832158852378001430),(898,3449143),(899,3383611),(900,3416379),(902,3383643),(903,1022418282630906004),(908,1724912746170351648),(909,3416411),(910,229254751731762),(912,3187015),(913,36890559837836244831491108498545197177),(914,3219787),(915,3252569),(916,1035941175671111753),(921,113261375897624),(922,3449173),(923,208915598630965),(924,139104059367485),(925,927851486079336520),(926,127008827916394),(928,1144020968852832382),(930,1116999371088609400),(933,3514721),(934,1135013769598091388),(935,3449189),(936,3449191),(938,37726237701609613682603340368872850858710633857028),(939,3416427),(940,3481963),(941,873798394140835894),(942,1058466323385409690),(943,1396185707164639270),(944,631425590996242293211807367327),(945,8781713157804382568621),(946,1040449724510290088),(947,1441184869328953369),(948,1071985919098699949),(949,169328750534697),(950,6789217068525479542932),(951,124259109609619),(953,3416445),(954,11363757331797856657449),(959,1711436585125765173),(960,8781690634857503539346),(963,38387453542908282603651134),(966,16644751480),(967,8523364153085176234130),(969,1071986469458256035),(970,563009331009085466),(972,70730351788228314501013658),(974,1753209),(976,8781713157805590323373),(978,75262569062031781549850772),(980,579387977797812130688010534940),(982,117112082825373),(983,9371999958215322099796),(984,9298140914980463673540),(986,12214280233),(988,12215189561),(990,945859288190328995),(991,130857387475139),(993,2031830),(996,2031816),(998,932356736383549611),(1001,129206912049330),(1002,8670969634170376511647),(1003,11364230279586041364582),(1005,139652943757487),(1007,1720444882952609847),(1009,14094150241908870070330),(1011,14020660531782445645949),(1013,14056842373115293614154),(1015,571992983282154454622022131858),(1017,1144042956669296749),(1019,210015244574799),(1021,4685896366076239192089),(1023,11363577188362450542617),(1025,98966986522773),(1027,124259244089522),(1028,1387141674270367780),(1030,1387177408398270500),(1032,70729318639943150436868250),(1034,113261375971486),(1036,113262516822174),(1038,9150409311109021220904),(1040,1040455772562514078),(1042,14362566807),(1044,127007687401635),(1061,1030031100196445177233518551090),(1100,1736904),(1101,963880279943667784),(1103,8191345281055881461940),(1136,16644751572),(1137,71939757236705157638144159),(1138,8523301092793580413097),(1139,113812943962248),(1140,1071986469458452675),(1141,1715930838233284644),(1142,14462598659850004201478),(1143,1582191371073917402547305542893572),(1144,69823546702512806597869726),(1145,1040453574143393993),(1146,208915598770229),(1147,38388006954229444257472567),(1148,9408897944465281007823),(1149,12433456811741953523718),(1150,1148557009912447166),(1151,16980484252),(1152,3383607),(1153,1153060608667197621),(1154,1062978719374139562),(1155,76170997605355808047456415),(1156,140204713017564),(1157,140204713017532),(1158,8781708649255677542556),(1159,1139541013624758459),(1160,8154447285458933547180),(1161,140754603040958),(1162,129208120131762),(1163,1117014767607365830),(1164,93695551328666912121307177),(1165,11437553330685045260313),(1166,999920078253678739),(1167,544759813722670512407171031194),(1168,8154316667325106069658),(1169,140204713033950),(1170,209465488818238),(1171,210015244501051),(1172,1148548761293119647),(1173,140754602934479),(1174,140204712902863),(1175,140204712902846),(1176,11843079942089057124372),(1177,1035952722691031239),(1178,140204444598494),(1179,1071985917353828522),(1180,563010433741979690),(1181,563010433742094389),(1182,1630371791967707210),(1183,1139515171880214682),(1184,1071985917487964323),(1185,1720477324451766366),(1186,11363757331797856657444),(1187,563000534647611412),(1188,1040449724912812182),(1189,12215083159),(1190,118211795796118),(1191,1040455773166575782),(1192,1040449725718405270),(1193,1387139475112869893),(1194,1387210943570026501),(1195,70729171052474814881349786),(1196,126457461932231),(1197,208915598630972),(1198,102266125508775),(1199,3383679),(1200,16711590057),(1201,1040432131384615062),(1202,111613786210450),(1203,69521462844087434034585750),(1204,127008760971375),(1205,70730351788228314702241939),(1206,1062978718233223331),(1207,2548021),(1208,16711606453),(1209,140754603008190),(1210,129208120262822),(1211,1040435979809480854),(1212,15238064573655093862462),(1213,124259512279187),(1214,855787295844245658),(1215,9150639029325103300719),(1216,13208440772759499882534),(1217,113261375897751),(1218,990910129817362633),(1219,5152311451789907329214400867582106),(1220,3137889),(1221,4685968442364458041376),(1222,1071983720075550921),(1223,1153061707843354831),(1224,1153061707843297487),(1225,968391031766196374),(1226,210015244443710),(1227,1148521271623344282),(1228,1071983720075288745),(1229,64080005230596461146898578),(1230,3121461),(1231,169882935853116),(1232,16711606441),(1233,127008761045161),(1234,1896049531674861590),(1235,1076469725167837367),(1236,71939794188723605458084010),(1237,1558296054712688666),(1238,7896062248094149165211),(1239,210015244443703),(1240,140204444573918),(1241,3137917),(1242,4686036005156035461182),(1243,16643203079),(1244,140203236540582),(1245,1058472920119468213),(1246,127008761372879),(1247,968389382498754710),(1248,1071983720075485385),(1249,126457260343368),(1250,3800470677031586553897),(1251,15436677288),(1252,139651399532585),(1253,1711436584052023349),(1254,1153048512159940783),(1255,6491133700454500367552201334603796),(1256,1585318752055590937),(1257,9445872496305608679618),(1258,318540687395338660395804886760415607144595),(1259,8523224525002375504008),(1260,8707827083075684679856),(1261,140754468643004),(1262,999920078253891738),(1263,9298158932677642305733),(1264,470968576149796767899684002923542193684484),(1265,208915598639157),(1266,208915598762076),(1267,37782326334113491792052265),(1268,16643981397),(1269,1387175209643450404),(1270,1022435323785953426),(1271,1441184320042999840),(1272,11363460092572981239833),(1273,1396149973036736534),(1274,11806753909694045552688),(1275,208915598762044),(1276,96721887808381444122173465),(1277,1720475121737252923),(1278,562997786136993817),(1279,569483248557709473859642834972),(1280,8634112169872106864802),(1281,38884422113922013366774196199052525724),(1282,127006882062499),(1283,1071983718196240547),(1284,140204444131497),(1285,968391030960472212),(1286,9335052420825128517834),(1287,126458468302938),(1288,208915598770235),(1289,8191345281056015818932),(1290,11363464596172608708628),(1291,4686035995256873721878),(1292,1053968771340230803),(1293,999917328870596767),(1294,209465488687159),(1295,1071986469458731210),(1296,3137847),(1297,117659019305046),(1298,1040449725382860936),(1299,2072825),(1300,17114833145),(1301,69823804871354847736512678),(1302,72241988714110318246510746),(1303,959370086870974611),(1304,7047484994707095077000),(1305,11363464596172608782377),(1306,71335294326897291684176051),(1307,1387141674135920659),(1308,968389381626019986),(1309,124258908332215),(1310,954873635210281096),(1311,4686036005155968368732),(1312,4686036005156035477596),(1313,1715905546915610656),(1314,990912328840593555),(1315,1040453574143418569),(1316,129207314702514),(1317,1387141124581662740),(1318,572017629775437850),(1319,122060220833990),(1320,1071983720075174051),(1321,7010605019007691284634),(1322,138549740404839),(1323,11363464596172743024660),(1324,11363757330148522106900),(1325,124258908020883),(1326,140754603008222),(1327,140204712976606),(1328,71335294344902343807885467),(1329,15772475590),(1330,127008828154002),(1331,1715940181464768537),(1332,1053941277240696884),(1333,11363464597822077575204),(1334,128654940856372),(1335,139104127262869),(1336,128656686538949),(1337,15705358435),(1338,1153061706769293471),(1339,2089209),(1340,120960709206164),(1341,102266796671027),(1342,66801195160903945496641682),(1343,140754602647727),(1344,1121522764475736245),(1345,1396172513293557801),(1346,1711496513744511068),(1347,112712626946228),(1348,139103053717676),(1349,1071985919098699932),(1350,1071985916481134748),(1351,138555109474428),(1352,1703910586891928834940339568640004),(1353,8523251547150365376681),(1354,1071985916682657955),(1355,126458065264724),(1356,981901272838471763),(1357,855786745484230699),(1358,1148548761561784510),(1359,999917328266600627),(1360,64987511342120867684663442),(1361,1058450378654703779),(1362,1720444883825385566),(1363,1071983720075436227),(1364,208915598770267),(1365,855787295844130979),(1366,1135020367473262716),(1367,11363865418738669363250),(1368,8670825501939333480623),(1369,139652339056761),(1370,1376377),(1371,1148544913002586302),(1372,210015244238879),(1373,208915598319645),(1374,1067481766225600674),(1375,9335110951675620638893),(1376,15906726044),(1377,1004406083547447455),(1378,14228717689),(1379,8043735249083731468372),(1380,15532428756830967447588),(1381,140202431144134),(1382,138552223965364),(1383,92362802372632),(1384,1441185969645985817),(1385,139649252049017),(1386,1144034160576274525),(1387,1053942376752324662),(1388,14647124667723489001476),(1389,1153061708111470767),(1390,122609439678600),(1391,77077839584549566758051999),(1392,1117012562744901725),(1393,1153061708111732943),(1394,8781713157803979694253),(1395,11437260581316170539046),(1396,139652608213087),(1397,1441221703706779673),(1398,756652569845366807),(1399,616563659809352239834249511062),(1400,981902378591313972),(1401,8523413693230766112934),(1402,16644882600),(1403,1724932538856038453),(1404,4685914399168258334775),(1405,1753300),(1406,136355146301539),(1407,14227791956),(1408,990910129817157787),(1409,11806479191216354689049),(1410,15436415097),(1411,1032513932521261816584677580850),(1412,229253677752355),(1413,14027415752),(1414,140754468823260),(1415,231452701007907),(1416,15121510078609214046209153087049875460),(1417,139653412798505),(1418,1058448728917385385),(1419,11437553315291949621270),(1420,1148548761762848943),(1421,4685864841978694770713),(1422,67405768890801585246396599),(1423,38365611197765780921311502653806152128594427559940),(1424,15121652085187000624538223610226065412),(1425,76775312959224383389999305),(1426,11363460092572981411860),(1427,1878054926790713394),(1428,1135011022027194517),(1429,118211794952215),(1430,842274297670394025),(1431,109963646402618),(1432,17047388286),(1433,119860189937705),(1434,170978017976361),(1435,943375297446468557990579855410),(1436,52178243255081260601996605983754985491),(1437,1747441190875791432),(1438,128657827389637),(1439,1153060608599883932),(1440,14362771508),(1441,9445881496906518421662),(1442,15435874389),(1443,102266795712536),(1444,571995401465880107155968999574),(1445,117660160811189),(1446,128657222557782),(1447,1144016572148334655),(1448,17114800312),(1449,1414164371814653978),(1450,69823804956933137469309123),(1451,71637488735172821102379162),(1452,8117526774614708166811),(1453,12080865429),(1454,139652272644191),(1455,1071986469458690123),(1456,1071983720075288751),(1457,855786745484386458),(1458,1022439721631121555),(1459,130857387614403),(1460,15385007945872021471258),(1461,12765570287405265018909),(1462,129206710657187),(1463,129206710624419),(1464,139653413142654),(1465,170980635459634),(1466,8117553796212875288733),(1467,6288116494234482923782149209735209),(1468,138554371817629),(1469,990912328840634522),(1470,4612172461069388365874),(1471,140204444541150),(1472,8523413684433464918178),(1473,1004406083547381919),(1474,1058472921193439433),(1475,11437553313642615029798),(1476,1062978720179380399),(1477,7748737179928536990979777603788882),(1478,990912328840544404),(1479,117572721930475793989894150),(1480,37782916629923850497703956),(1481,71939609626716073086017705),(1482,119860593516741),(1483,67103316034428399917449362),(1484,37782326334113491792052244),(1485,1441220604195168281),(1486,67405768890801585246396597),(1487,11806479191216153337904),(1488,9408897926320587399322),(1489,1144045709810909342),(1490,176480005619765),(1491,8670825501388973662362),(1492,1711436583582261301),(1493,1071983718196175017),(1494,1711436583985127484),(1495,8191322758109136871586),(1496,176480005750844),(1497,75264303276668684913254568),(1498,1062978719441445059),(1499,140754602672223),(1500,1603389776487792676),(1501,130857722060849),(1502,1720444883825385534),(1503,93091900048575592447320089),(1504,9408807852129016660127),(1505,572025879401291831),(1506,11806753976772442693684),(1507,1441256888145977369),(1508,130305551278274),(1509,995399983804268701),(1510,11437260579116945915942),(1511,1396149973036736550),(1512,8781690634857973473426),(1513,7527113854721228750996),(1514,1441185969646010397),(1515,1153060608600146101),(1516,1148547112294113455),(1517,76472601789873624123146395),(1518,3137883),(1519,136901614280841),(1520,39050514756261587397473790933752791221),(1521,112162871140533),(1522,8634067138824910815386),(1523,138553297895597),(1524,1139515171880214698),(1525,1135043461243666541),(1526,124808261599429),(1527,990912328102273171),(1528,67103463608383188885553298),(1529,210015244476471),(1530,860289795624386711),(1531,837768498012176421),(1532,9371909876325022335035),(1533,70730351788228314702299290),(1534,1135009372893577279),(1535,229256563884091),(1536,572025878461775931),(1537,572025879401316411),(1538,115762838568873246023598187),(1539,38387453497865138430525490),(1540,136351657132089),(1541,210564866211899),(1542,572025879535648827),(1543,4686036004055584309303),(1544,1040445327000658083),(1545,968380583385489559),(1546,12080586804),(1547,74960116241694540401262756),(1548,98964167139380),(1549,8634112153374935605300),(1550,999917328870793417),(1551,14020579440595034406970),(1552,210022760964158),(1553,127008761307339),(1554,1148544913472209071),(1555,7896134315035445149847),(1556,963880284776161431),(1557,127008828022930),(1558,139650191056955),(1559,119860459299015),(1560,12482945082),(1561,986405430141468826),(1562,100066162565269),(1563,8191322742713088180373),(1564,8191340772507713486999),(1565,9408825884121323061434),(1566,77077839544019371282784442),(1567,9335124487216131555484),(1568,579423041849166354041235824787),(1569,4686036004053235204121),(1570,1135028614817333420),(1571,130304208838818),(1572,1067477920552427668),(1573,93700901641122298884218921),(1574,9408956492909435535480),(1575,8744752085973725454484),(1576,9445872475962764271764),(1577,103915929772194),(1578,121510733455532),(1579,1139541563380678826),(1580,1071983718733037726),(1581,1148544912465666214),(1582,127007486189734),(1583,14295916665),(1584,9335115467919631753388),(1585,74960337611633373553688740),(1586,140204712886459),(1587,1139532216055341243),(1588,140204712829115),(1589,145655974592827369775372087065332959723524),(1590,7859263338287885222045),(1591,539799590273130441112164728978),(1592,9335002860335821774996),(1593,1153061709319733429),(1594,140754468700341),(1595,6936804533563976655011),(1596,4612095880082298961945),(1597,140754468642997),(1598,136901614297225),(1599,1148548761762881719),(1600,9408915964910835785879),(1601,963885232645791938),(1602,229256563884123),(1603,127008827957394),(1604,855784546662473897),(1605,963883581633183830),(1606,8523364145386782736542),(1607,1040435979809628329),(1608,131407142961303),(1609,71032583243131972063019154),(1610,999917329072120009),(1611,8781505963632006348969),(1612,1153051260939133103),(1613,8523418197381021769911),(1614,8781690634858913095846),(1615,140203236311206),(1616,631419243434582421274960904354),(1617,93701048989864670890745894),(1618,959382182505644178),(1619,7010587004609718722710),(1620,96725281752546242816442393),(1621,106664910282911),(1622,12080062519),(1623,9408879931715770310831),(1624,8634080632029593223327),(1625,140204712829109),(1626,1040456320707346486),(1627,9408879927317589729454),(1628,1071983719337238694),(1629,1148547113099706558),(1630,8634067138824910708890),(1631,140754468380845),(1632,986406530189598868),(1633,1144019320927740062),(1634,842270998262964375),(1636,1144050659156230239),(1637,127007687327907),(1638,1035945570563047519),(1639,138553901514876),(1640,11806952137355070062654),(1641,11585118262331840045082),(1642,102265185853589),(1643,1148531167496429731),(1644,1062978719843868847),(1645,126458065649748),(1646,1148531167496462499),(1647,68311909709049317496742046),(1648,4686035996356653686809),(1649,17046683769),(1650,138552223965370),(1651,139653413404798),(1653,7010605019008362463400),(1655,228706942173246),(1656,9298212981914779746415),(1657,963883583378350277),(1658,122610245099694),(1659,999920078253891786),(1660,828762948898160788),(1661,1053953926456688786),(1662,113812272791734),(1663,990910129817305235),(1665,579423041886100376784526074018),(1666,8707921659766834151599),(1667,8117553787416043864223),(1668,918837140468826260),(1670,8634062630276407222431),(1671,8670992119180412764308),(1672,63475763726756775992746132),(1673,963872578731434007),(1674,824258248953856148),(1675,995395035397914781),(1676,8670771448846790983843),(1677,1144016572014461054),(1678,113262516879511),(1679,927846539149631651),(1680,8707921672961711890605),(1681,8707723493685574607012),(1682,11807051216546872393790),(1683,14094366432287129591914),(1684,1135009369202589759),(1685,8191340772507579359426),(1686,122608030015637),(1687,14130777950603501305881),(1690,71032324948175945540755634),(1691,1062978718233108643),(1692,8781713157804248031390),(1693,7933045816481526595733),(1694,837769594772381754),(1695,131407344656581),(1696,68310876628332994337489059),(1697,1035941175671111801),(1698,14094366414690983952478),(1699,74960116246199239473119380),(1700,106663500767381),(1701,1116992771199557683),(1702,954863182198333499),(1703,1720444883825385559),(1704,1135023666812919866),(1705,1035950523265114306),(1706,102266662002749),(1707,1711470125062791260),(1708,8117553791813754970268),(1709,8633895951455629451327),(1710,1035927976698961979),(1711,8486502193434623279290),(1713,113811936993429),(1714,8634062631925674623125),(1715,569511057762752311693304676501),(1716,14020660531782445146172),(1717,1058450378587398298),(1718,1035927978377003071),(1720,4686036004055584063548),(1721,8634112146777865838632),(1722,9371950407623097204882),(1723,140204444180655),(1724,1153051261945897136),(1725,136354877866057),(1728,1144050657008746559),(1729,954862088324022309),(1730,138551887888425),(1731,954863184950042678),(1732,124258908332213),(1733,855786745148760218),(1734,124258908299445),(1735,999917327796682898),(1736,14020579437296499900508),(1737,139653412798585),(1738,66195846807381092649484442),(1739,1116991672023973949),(1741,8080516169785152913555),(1742,4746633558828370686730265003573395),(1743,9335110958272690364570),(1744,66801232166982083801284756),(1745,1030031100196445177233518551093),(1746,1711506409348890648),(1747,7859258839087176761495),(1748,4827755765672994872631162500858019),(1750,1135023667752443976),(1752,999919528095088794),(1753,11585118262331840045098),(1755,8117553797861740028051),(1756,1720444883556876335),(1758,1139540462862434485),(1759,991249),(1760,65139311434401898717812792194119106566),(1761,9150512907099087233144),(1762,176480139853883),(1763,9298158932676165722259),(1764,76170997591842810142089363),(1766,11806488197316097679385),(1767,25502392397),(1768,175925887434769),(1769,1071985918628880557),(1770,1062978719373877406),(1771,960756323050346804231322861572),(1773,842274297536159913),(1774,12214280245),(1775,120960977641668),(1776,1053968770736283795),(1777,8634067138824910356628),(1778,7010609527555859275949),(1779,1860040527677186101),(1780,13355938164705535516714),(1781,846779545692692634),(1782,15436030054),(1783,16912449657),(1785,9335110967619613073595),(1787,126456052408487),(1788,70730278001253668527440021),(1789,38387342839901100647579680),(1790,66499000712091072300875962),(1792,140204444147887),(1793,1153061708312797359),(1794,542282119738843478152698986644),(1796,1603372184301748292),(1797,8781708649257691111597),(1798,846777347407716521),(1799,93096659623816177224425522),(1800,12214509622),(1801,14228570166),(1802,623993415665248845435701117084),(1803,9371999958213174616116),(1804,58639691468378040452792471),(1805,107214598815895),(1806,38884422113922013292942183907135291538),(1807,9372081013111265853564),(1808,936862535571284164),(1809,102265856516154),(1810,1724948480231120921),(1811,139651399876734),(1812,11806880046219618902071),(1813,4685936917166395187255),(1814,37782916801080429493280821),(1815,14094370921041806483550),(1816,616563659809334222686961025174),(1818,1153061707239088287),(1820,8781713142958693646504),(1821,1135037410910306460),(1822,8486502193434623279286),(1823,1040455772562571422),(1824,128658296864874),(1825,8375677594010597482646),(1826,67103316034432797427089554),(1827,8634076146024299700406),(1829,116560447045689),(1830,11437553313642615029782),(1832,1040455771756970130),(1833,13422469192),(1834,14094366441082954178654),(1835,76170960747876112453828668),(1837,16913170556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2454613,get4 s2454613 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2454613 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29244fc549113d 0x2c64663c7c31c8e 0x33a653b85490c32 0x1c8a676c4631c41) (w 0x1ba40088bfb1b1e 0x111c66347238026 0x29dc44f8c551a03 0x1e642804d0b8a92)) (q (w 0x29dc2a48cc68f33 0x34ce0d38c5a9a63 0x280c60ecc1d0f85 0x29424083791ac3) (w 0x147c6748a770a92 0x342c44f8d310a36 0x280c50d87c29adf 0x34c46b7868f0c2e))) (q (q (w 0x33a42a48a770902 0x227c28d851f1a16 0x33a66208a02913f 0x13e460ecc1d14e1) (w 0x29444f8a770902 0x31fc6634d0b8a92 0x1c8a663ca770a92 0x13e4280896b0206)) (q (w 0x331c69f86190c2e 0x227c2a48a770902 0x1a3c6868d608e47 0x342c28f8d311632) (w 0xed453b85490902 0x331e39180a5113e 0x34c4655819f0581 0x2bd46748d0d1c3a)))) (q (q (q (w 0x140461c851f020e 0x34fc30c861709f2 0x12043918cc70c22 0xed41d8854914ee) (w 0x1ba2083c0a5113e 0x377a391cc591a86 0x2942a484f9183a 0x340244fca770902)) (q (w 0x227c62a854914ee 0x12046768bf0983b 0x34cc1588e0497e3 0x2fc450c80bd18b6) (w 0x2c6434783791406 0x146c28f80a50902 0x286c1eb4a1984e2 0xde4346862d07ce))) (q (q (w 0x184430c86171406 0x12046988d8d1432 0x227c28d851f0a92 0xf5e60e80a5020e) (w 0x342414d819105d9 0x29dc1398be3088e 0x34342318a02888f 0x120458c868f0c72)) (q (w 0x335c7214a03814a 0x34fc30b857f1872 0x313c10d8a030c22 0x111c69882711b1a) (w 0x146c1eb83b1093a 0x120444f851f18aa 0x41e0838549014a 0x1d465d85751041))))) (q (q (q (q (w 0x1204250421b80e2 0x41c5ec807119aa 0xf5e240854909f6 0x12cc25a83df1b4d) (w 0x95c6ea86390f86 0x147c62a8ac11ba6 0x182c240807107ae 0x152453b80a5020e)) (q (w 0x23e453b872287af 0x152430588e307ae 0x322a223c481020e 0x102c3b144c18982) (w 0x2d4260472388c6 0x374c24086e9001e 0x147c56087230f26 0xf5c223860b18aa))) (q (q (w 0x41c53b80a50a92 0x1f0c06984b4814b 0x29dc24080a500d6 0x2b043c98dd30a92) (w 0x3154083860b0a3e 0x34e57d80a5888e 0x1482083c59d1bd9 0xac36843d78aea)) (q (w 0x152430c8922888f 0x29425488e08da3 0x1c8e1e08b968dd3 0x1ba445c86191539) (w 0x16741b985490356 0x12d41e084108dd3 0x121c0528ac51596 0x1ad612a86b48823)))) (q (q (q (w 0x1d8e2a480750821 0x2382379c3210de5 0x1ba605286e90ec6 0x1ba410d84c9152d) (w 0x1c8a10dc549014a 0x186434746e9802e 0x22045cd883e8e47 0x1b8c3be86ad0ec7)) (q (w 0x152439183731126 0x1b4445888db0a22 0x1c8c1bb821b014a 0x152449a421b8a92) (w 0x29410d80290c4a 0x1b4610a81fa8437 0x20fa391c5790ed9 0x11a438e476d8596))) (q (q (w 0x248e0f785d2913f 0x20d2501c60b0d1d 0x7e250cc8630d9a 0x14045f380fb1582) (w 0x187c0528c9311f2 0x152449740fb8816 0x337400980b491f3 0x645fd40b586ea)) (q (w 0x23e472281030ec2 0x1524052896b016a 0x2d606984870436 0x10423b0c00f1c89) (w 0x2d62a480d3016a 0x12d2208cd5d19a1 0x1d8405a8a03029a 0x34c24385490436)))))) (q (q (q (q (q (w 0x134c2648834816b 0x2d42a4892c8993 0x3674488863e8ec3 0x1bc48e8be703f6) (w 0x23e610d8549014a 0x23c447c85790b25 0x1cc10d83d10c46 0x1d842a489df016a)) (q (w 0x86e05280d3090e 0x2d406983c51589 0x378406c48f1814a 0x82c05a80730436) (w 0x82e069848711e2 0x241210dc01501b1 0x414186806f1582 0x1d7409c894101fa))) (q (q (w 0x34c105861f0816 0x185c63f4139816a 0x4e605a85490272 0xf4420383fd1875) (w 0x357a105c073090e 0x121c07d820b078a 0x121c2598c3d153a 0x152406980b50ec2)) (q (w 0x40c5fd40b58272 0x3ee56f8bc081a7 0xd9209cca670dc5 0x1a5405ac0b5014a) (w 0xff61cf83d28417 0x2972203cd171335 0x29401485490416 0x186470140a5816a)))) (q (q (q (w 0x82e3128688816b 0x18da2a4c3710d19 0x54a3aec5eb0f42 0x2172340c6810d06) (w 0x462341c8730efe 0xd7448d87618e0a 0xa146ab47a185a2 0xa1c0dd8b8691e3)) (q (w 0x1df437d87050d5a 0xcc41ae89e30232 0x250c4d98d568377 0x1c1438a8ad091f3) (w 0x244643880811086 0x246e4ed86290ce1 0x1d023ffc7ff1085 0x1af23a0c483090a))) (q (q (w 0x236a4cdc25106a6 0x277e46889b38b3a 0x11ae236846b116d 0x155e2ab80a50ab9) (w 0x1576324864b0751 0x240a501c14f0aad 0xcc402149038062 0x232428288b28087)) (q (w 0x2f441d045058d92 0x191c23f84850c5a 0x23721d0c4a307da 0x354c25b4a1b8b46) (w 0x329404c80170d52 0x293a52ec47f0946 0x119e039814f08ce 0x259e23f89670d51))))) (q (q (q (q (w 0x7aa533c2d11649 0x2bac43941eb84fe 0x393454bc85d105e 0x24c44f74a9d94f6) (w 0x3144c34931863a 0x119e2338c3493df 0x2b2e38286ad1539 0x1c144a18b2b1c99)) (q (w 0x2b7e388895f0e2a 0x34924e7ca7b139d 0x1e1437d89cf1a52 0x2c944394b199286) (w 0x1c5456f86fb10ba 0x237a58cca7b1632 0x2c96438888514b2 0x2cae19886c51105))) (q (q (w 0x2c94388895f0512 0x2e5e05587150df6 0x2f0643a84d1105d 0x2e5e5cb8bd184c2) (w 0x2c945cb86c510b9 0x1c5438886fb12be 0x13444164b978156 0x2f44144486190c2)) (q (w 0x1c143c28b2a97a3 0x93c0e88197170e 0xd74145838b02fa 0x2104441815904c2) (w 0x218401d8bd10662 0xb0c0558b97164a 0x32a2145ca270cae 0x20bc2f185170d42)))) (q (q (q (w 0x23d44f187971002 0x6e443083370d8a 0x229c26888428d43 0x195c1618b970d42) (w 0x1ddc37b895f144e 0xe1a350c28b0df6 0x21bc0ac835d1656 0x1a8446f88411106)) (q (w 0x2e5c14586f712be 0xa2e32b82c3144e 0x941cb8051076d 0x293c3548099194a) (w 0x9623f828b0a66 0x282c06c814f0965 0x10c41db8017072e 0x11fc01284a10946))) (q (q (w 0x225456f8aea804b 0x237c420888310de 0x128428188f88517 0x1a8623f8b190156) (w 0x1e5e3bb8acb0ef9 0x218654e896f139d 0x2b7c4b7c53910f5 0x29e450980ab10c2)) (q (w 0x31c3cb8d570a06 0x29ec35085330d52 0xd744d287848d43 0x2ca418947978d8a) (w 0xcc45c8486196c6 0x24c61308930934b 0x220c41786df10e5 0x373444a49cf910a))))))) (q (q (q (q (q (q (w 0x2b9a505c84110b2 0x11ac54c4a9d985a 0x2b2e1ae887a9533 0x231256fcb3310a1) (w 0x237a58cc8c90bb6 0x344c15547f38fe6 0x2b5c44142ab95ce 0x2cae60f889495af)) (q (w 0x2cce5a78c2d1a79 0x11ae54c846b1151 0xc5c18881491745 0x2d3e2ec865e9533) (w 0x13942ba860916bd 0x14444fc883496bf 0xc7c221850e93f3 0x1edc4118a0b06d2))) (q (q (w 0x210442c899b0fda 0x27e444188b311be 0xc7e59987150f0a 0x65c4a485a71b59) (w 0x1ed458b8ae7018e 0x2bec42c888311be 0x15d43048b0686d3 0x1c4c19087731ad2)) (q (w 0xda46c389f904d2 0x2ccc6a8831f0e0a 0x1b7c444431f809a 0xda641a88b51c96) (w 0x300409f84430121 0x1f043fa895f0e0e 0x23dc3b88269162e 0xc8437189cf0dbe)))) (q (q (q (w 0x1c142548b330f72 0x221409c88428123 0x153c01b40918122 0x4e653185750ab2) (w 0x2461b480911861 0x31c0cb89491b09 0x22541658b17153a 0x210442c888311be)) (q (w 0x22ca048c7050122 0x1ddc6d28a850996 0x13418f81390122 0x24657d8765090e) (w 0x22bc53183c91131 0x132c4558bc30bb6 0x4fc2658876827f 0x1c6c5af883c827f))) (q (q (w 0x2f0c3c185d90bb6 0x20e429c8bf308da 0x141409f882f106a 0x2bec0488e5b1662) (w 0x141209fca270123 0x140c052869518e6 0xda634b8c74863f 0xc7e281831f0122)) (q (w 0x28e2287c3971701 0x29e423f80bd1996 0xc7c118c7650462 0x130c41c454f8a06) (w 0x9d466547b5916e 0x143a47bc4811133 0x340c6b2450f8aee 0x2f428781391aea))))) (q (q (q (q (w 0x1204250849f11ee 0x18b41f5450f8f6a 0x153c28747b58b26 0x143e281831f0a12) (w 0x2fca2a7c4c3117d 0x8c42a748f792be 0xc7c1b4850f1082 0x2fba118ca770a06)) (q (w 0x193465a8db70b62 0x2bca18fc48104e6 0x12342478e510342 0x258411843698c8e) (w 0x142445b423192e2 0x2b5446f450f917e 0x29940378c589293 0x1b124cdc5791856))) (q (q (w 0x259454549899312 0x25965318609151a 0x273e46f85391191 0x27e626886df110d) (w 0x20e441885391801 0x195c161823113f2 0x19cc5998b0293f3 0x20dc425882e9417)) (q (w 0x1ab44ca84711416 0x1dc43be877312be 0x173a238c6731666 0x15d43048139073e) (w 0x197454285d914c6 0x134444341398462 0x120409c84711062 0x19cc04882c313f2)))) (q (q (q (w 0x195c17382e30cb6 0x366c6d08db6910f 0x17dc695899b017a 0x120433d86790a66) (w 0x9cc665835d0aee 0x36824cdc4811b12 0x1d6c18f80bd1b36 0x36242bb82731996)) (q (w 0x366c517431f8902 0x1d6c4f2873c8eb7 0x1e0c3b986610636 0x3624665831f1336) (w 0x2f0a18fc2730902 0x32d403b899b8bb6 0x20f203bc5770e7a 0x36224fcc8bb0986))) (q (q (w 0x244443831f00ee 0xb9c171865b0ce6 0x394424182310cae 0x244443831f00ee) (w 0xb8c173865b0ce6 0x228203bc2310cae 0x1e0c3b989e509a2 0x134444e4a0b97e6)) (q (w 0x134443a4a0b9416 0x20f2505ca0b145f 0x282c41c882f1336 0x4224cdc4851376) (w 0xe0c5558319067a 0x922505c17104e6 0x164c2fb8a990636 0x5c4505807307a6)))))) (q (q (q (q (q (w 0x362423f8b5d15e6 0x15e400c82730ce6 0xc7c4cd8077077e 0x196c3398091110e) (w 0x8c432b82e305ce 0x11c44af87e280ef 0x156c5ce81390ee2 0x16640a78cff1032)) (q (w 0x25443c784630c5a 0x11fc5128a470792 0x1dc3288bdf0586 0xb8c32d86730122) (w 0x1e0209cc65705ce 0x15d454a87d30ede 0x35141a785f704e6 0xc7e33d86771286))) (q (q (w 0xa7c05f896513f1 0x16543da83c302d2 0x14ba0b4c2730e7a 0x1e9421883bf809e) (w 0x12143ad84a30942 0x5a41398015017a 0x194432b8bdf05ce 0x5a459982aa82d3)) (q (w 0x15d43048595032e 0xc7c3c2870513f2 0x287433089e50636 0x24403b82c30462) (w 0xb8c09c82e70cb6 0x21e20b4c6730cae 0x11c6417831f8986 0x195c171813902d2)))) (q (q (q (w 0x1d6c19d89d48273 0x332c2ba85770036 0x1b7c44582731b12 0x14f452388b7106e) (w 0xb0c2998b5d0a72 0x4e433982e705c6 0x8c4339809100ee 0x196c32b82e705c6)) (q (w 0x1de53b88428037 0x130c03b41398036 0x289445340778036 0x5a62b184d108b6) (w 0x279444b89bb11b1 0x5a43a487730dc6 0x244460847f02b2 0x8c403b813914ee))) (q (q (w 0x195c5ef82e705c6 0x272203bc01b0cb6 0x24442d88c1148e 0x196c32b82e705c6) (w 0x130c03b85330036 0x1dc2998b7f1086 0x29443d401b8036 0x1de29e8535110a)) (q (w 0x24640980a5104d 0x4e61fa85fb0b6d 0x26520b4cc5f0941 0x222c15587050f0a) (w 0x345c24e852a8bf7 0x5ea295c431053e 0x7640558d110af2 0x98c0be82f70512))))) (q (q (q (q (w 0x1be41a789eb063a 0xab615882ad0e12 0x1cf632b82e3027d 0x38fa3adc31b1759) (w 0x21023c0c4b1029e 0x201c3dac8bf0986 0x1d323f1c2e90522 0x1f8e3f185770af2)) (q (w 0x1f8e3f180bd05d1 0x1ed44a88a770049 0xb9c2bb85791a92 0x98414548878fc6) (w 0x92145c88310de 0x11fc326809d0f1e 0x1f8c173888714ee 0x31c2998796813b))) (q (q (w 0x237c0128951148e 0xb9c43787b514ee 0x26244e8478f9106 0x291c512853308b6) (w 0x1d942518431076e 0x220c3c7809d0072 0x11fc420850311be 0x29e204ec7b50cae)) (q (w 0x3123b2c4a30862 0x151c4a5898307b2 0x221e25984b70a96 0x37240fa837f0705) (w 0x221c1e0874d0c7e 0x232446b8b6d004a 0x2b445f98bbd0636 0x328c38287150f0a)))) (q (q (q (w 0x11fc42088df06ba 0x21bc16287b50516 0xf1471e49659106 0x3644b3498988a6) (w 0x7d431f8ca51542 0x221c4c48b6d155a 0x152c48340d988fe 0x8740e8490786fe)) (q (w 0x12dc4b383e100aa 0x2ac06384a31982 0x1bec382828913e6 0x2b3462983870e2a) (w 0xd7448380d90636 0x220c4378261058a 0x36623f8b6d0b0e 0x3bc28383f109d1))) (q (q (w 0xcbc36b86bf008e 0x24c56c80c9065a 0x1c743cb80e10e36 0x23244e78bf31096) (w 0xd7441187ed0f6e 0x24e13082c511be 0x93c326816f03a1 0x9741c5827f07c2)) (q (w 0xe5c35689890e9a 0xc6c652878b110e 0x235c72b8de1177a 0x66c0ce809301b2) (w 0xa2c1788965032e 0x21043da815908fe 0x21bc16288df06ba 0x24e2b385871106)))))))) (q (q (q (q (q (q (q (w 0x24c468878f0cad 0x1f8c250409392c2 0x24c6678657013a 0x24e72d87b508fe) (w 0x130404ec9ed0b2d 0x444c18013006e 0x1cea06cc00f102a 0x194431683eb097e)) (q (w 0x27464580d90e8a 0x8c4c188150b32 0x44009800f006e 0x130c399409d8e52) (w 0x1cec51e894d1916 0xdc0118983013a 0x3e0088013001e 0xd7416282610085))) (q (q (w 0x4e13087a08023 0x742011c5ed0ce1 0x14e449340378426 0xcfc6378be88087) (w 0x5ac3d2409d84e6 0x2a2402a8407025a 0x10d41398a7d0432 0x36619f866d0cde)) (q (w 0x866027812d0f49 0x1545ab809b18a1 0x9cc00a8219167e 0xcfc336866f086a) (w 0x29428e80348433 0xcfc337821901b2 0x1284219852c81b3 0x1d41c14219893e)))) (q (q (q (w 0x36634b80d884bb 0x31c2145c433093d 0x1a32196ca890936 0xfc667e868b08ae) (w 0x3a203c76b10a1 0x8e433d437986f2 0x21c3e542398cee 0x37f2016c02b005a)) (q (w 0x1544007443398aa 0x1c343b8449b8aa6 0xb846ed8c608983 0xa1c08d8a908d2f) (w 0x46e0c080050cb2 0x10c432cc12f0a5d 0x1ca600b8ca48daf 0x24043ef84ab162d))) (q (q (w 0x18444c644ab92be 0xf245d5800e8e67 0x2a2a39dc5510aa6 0x15d44ba47458aea) (w 0x29ec25586c28e9b 0x3a255c85d10be 0x1d323b5c6150c26 0x9c0e8478f834e)) (q (w 0x168e2d188a6804f 0x1d123d0c0f709fd 0x1442f486390846 0x168c46e47458c12) (w 0x1ede6178a628b47 0x3a3f1c5bf0b25 0x1ae035806f00da 0x1f8a036c48f091a))))) (q (q (q (q (w 0x1be2ba8429185e 0x20fc45884cd1145 0x23841e4848d958a 0x1f8e2988e3e899b) (w 0x1c3a111c2230325 0x166401c81cb038a 0x2643b587e3147a 0x12cc25b814f002e)) (q (w 0x26626688e1091a 0x1f8a1b2c4c906c9 0x12cc0a78099190e 0x26647084cd096e) (w 0x28f42cb81a10071 0x122c244806b0c8e 0x2384266848d0132 0x12dc3c084b28133))) (q (q (w 0x13361d883e6891b 0xdc6a0470f8786 0x15c459340378316 0x15c63f58aa88317) (w 0x7dc6f547818a12 0x1a7448e806a8fd7 0x2ee05d806a8d3b 0x290240ac51f0051)) (q (w 0xdcc007486f8a72 0x5241c1488786ea 0x20b246bc3170622 0x1d41c049018996) (w 0xdb45d3490780e6 0x29fc0a8800e923b 0x1aa4b2c6890d16 0x1b12245c48b0912)))) (q (q (q (w 0x2ecc61b497595ee 0x30c084847f0a8e 0x175a090c09b0242 0x12d425c8647089a) (w 0x252c00785510c3e 0xc4418b88d70292 0xe0c2a884b49307 0x54425a498980e6)) (q (w 0x26c1898989001e 0x19342bd806b1a92 0x144c0fb829f0916 0x262613982e31306) (w 0xc5c0a48121001d 0xa6414d85130622 0x35d2090c2731312 0x11fc3e986a916da))) (q (q (w 0x252c1b9809b0186 0x3140fa831106da 0x103c572451384e6 0x88c2bd8be100a6) (w 0x2db432684b70326 0x103a0c9c07504e6 0x10a62e885d70852 0x26263238489090e)) (q (w 0x144c14f829b0326 0xc441b6824b1296 0x9cc03a81f5018a 0xa6c17189828327) (w 0x122c3f581f70186 0x4842ba864d08fe 0x1752061c2730326 0x48632385d108a2)))))) (q (q (q (q (q (w 0x257c33c8d9311b9 0xd3c4ef865f0ee2 0x19fc04041938636 0x1ddc3b8870512be) (w 0x176432881928a27 0x21620c9c6290bee 0x23444d985a10016 0x13f405f86c88cff)) (q (w 0xd3c4da85030262 0x5140a485f70bb2 0xd3c605867889fb 0x2372364c5f70bb2) (w 0x168442d800b0b3a 0x260e314867f0d92 0x266e3c1877311e9 0x225c27e867910be))) (q (q (w 0xdbc2fb85d9069e 0x1b244c188d289fb 0x13f6314867f09fa 0x9cc33c899b10d1) (w 0x17641a7837d062e 0x2b9a33fc1490bee 0xbaa364c26916e6 0x167457042eb8ca2)) (q (w 0x14041758653136a 0xdf418b864b04e6 0x17dc2ec834f0cfe 0x5440a486290b82) (w 0x1834007819309fa 0x179c56085bf0c1e 0x2b4a33fc60b0c12 0x194c62388dd039e)))) (q (q (q (w 0x1fac18b81b704e6 0x9cc175465386fa 0x64c27e8653062e 0x3c0a48ac10b7e) (w 0x18a4315860b0c1a 0x179c30785c10c12 0x64c27e867f06fa 0x16fc307860d001e)) (q (w 0x182c30485e71582 0xbae13983168327 0x64c46886511365 0x64e2f386090c52) (w 0xb0212ec07304b9 0x3a0a1c1450286 0x275a0a2c60d0c1e 0x2c172862f0076))) (q (q (w 0x15dc2ca85970786 0xf0c4538a1b034e 0x2e0d385770b2e 0x237464380d51565) (w 0x258c64786571456 0x2c33a81a705c2 0xf8c623863889fb 0x3c12c804b039e)) (q (w 0x16fe0d3859918ba 0xec0eb819503a5 0x166406a85bf1906 0x28ac6488c870af2) (w 0x69c549858b029a 0x75c17285a283af 0x168e005867509fa 0x379c23988f31181))))) (q (q (q (q (w 0xc7446582890dee 0x2ac44b8bfb04c6 0x34441b7814902a2 0x1dac65c8ab28b7f) (w 0x15e42d18c5d0b7e 0x23642b481a70c8e 0x237416188710f1e 0x19d427e81d705ca)) (q (w 0x227c15645a38016 0x1d02156c2630586 0x7640be88b502f6 0x1bdc17b89eb1c1e) (w 0x11a436d86c30e16 0x34422dfc31d04c6 0x7640be80ab02f6 0x1bdc17b89eb0512))) (q (q (w 0xd3c36d86c30e16 0x16da306c31d04c6 0x138c2228b11083a 0x1076590847909c2) (w 0x77c20e87991195 0xbe417b81e103b6 0x1bf437b87590e0e 0x15a441387f10f76)) (q (w 0x329220ec3bb11b2 0x7f401b803b07c2 0x22d468880a902f6 0xa24707817d0156) (w 0x16fc306841d13d6 0x225c131831d055a 0x17dc4d386870292 0x165422a89a31042)))) (q (q (q (w 0xd3c15985a30b2e 0x1e3c46c8569034e 0xb9446e82c310e2 0x2c33a84fd03ae) (w 0x5ee26288c0806f 0x23742ca876b01ae 0x5ea0fec6750582 0xb040fe8c8701aa)) (q (w 0xb9446e8843006e 0x2c33a84fd03ae 0x12a4488400b834e 0x30b44b08871063a) (w 0x5ee140806a806f 0x5de6ca80c502ee 0x1aa0fec4570aad 0x9dc03540b98172))) (q (q (w 0x5442ab427584ea 0x14f4052887084ef 0x3a140c86515e2 0xab65718adb14ea) (w 0x123220ec5db10a9 0x11161e488f308ae 0x211a155c2ab152d 0xca22ac85d1466)) (q (w 0x98c438403381a2 0x54434440d1912e 0x2d94615448d8d16 0x2a6054806a898b) (w 0x29b42b480031121 0x230423988ca89c3 0x168e29c88aa89fb 0x19122dbc3510d91))))))) (q (q (q (q (q (q (w 0xfd463545bf84c6 0x183e0d0894e8c1b 0x2a82315c5391549 0xb9425984b7029e) (w 0x6400b86570782 0xf4450346458912 0x1884007465399ae 0x7cc4c446218c3e)) (q (w 0x154449541f38916 0xb4416d88448ceb 0x19fc567882c8cff 0x98416781ba8cff) (w 0x82c1ba800e8377 0x1f8a105c68d131e 0xa5c1a44687872e 0x1aa14bc12b0442))) (q (q (w 0x3102344c5770af2 0x123e247801700e6 0xd423b468d8a96 0xcac41b46f7814a) (w 0xcae41a8831105a 0xcac2658bf91111 0x257c69385690bb6 0xd470f87e70ee2)) (q (w 0x289c4b086f7014a 0x387c49287e68657 0x15e42ca85f708ee 0x2ccc51381950386) (w 0xd401489611342 0x2f120cac25b014a 0x1c143568a97179a 0x387c3f387770efa)))) (q (q (q (w 0x74c0e1c19708ee 0x2ccc53d8a27032a 0x29401a89611342 0x29ec51381c2832b) (w 0xd44b089a11666 0x18743f341c3814a 0x744161817d1c3e 0x25844d08a2703aa)) (q (w 0xec0e180a5006a 0x1ab45cf8bc482fb 0xb0c70f87e70efa 0xec0be824f032a) (w 0x25844d08b33144e 0x1daa01ac0a5006a 0xd44798cb90a96 0xa419584870386))) (q (q (w 0x5f6222898c806b 0x123c34482830fdd 0x21920cac36900e6 0x1dc44388a6d0956) (w 0x140c0558d57134a 0x2f2453d8cf70946 0x1ac4ec8dc70bb2 0x330c2988c23079a)) (q (w 0x70e0528481001e 0xf4c0e9ccf30e51 0x6840e381c300e6 0xb0c24085950b26) (w 0x225c01b88c08387 0x359424f850311f2 0x14cc0a884c512ae 0x25842408101091e))))) (q (q (q (q (w 0x29432b82e50126 0x1a242bc8649144e 0x2f142ed89a4806f 0x257c3568b251a4e) (w 0x1ddc3b8877d0df6 0x2d6c4308d5714f6 0x127c25185030156 0xedc28d8a448203)) (q (w 0xdc1c181010b62 0x70c32485770d12 0x258424080a50126 0x195c17282c3144e) (w 0x29401241c3806a 0x75632b82e512c2 0x7540e180751725 0xf8401341c3806a))) (q (q (w 0x25ac1be8101049a 0x1a2404987db04b2 0x2eac65c85950c92 0x289c0528075034a) (w 0xb9416189610902 0x9e0e180350cae 0x1a24007868d006d 0x40623183ea806f)) (q (w 0xa0e1e385990396 0x128a195c37d02a5 0xda6035848114b6 0x1c1435682ab0101) (w 0xaae59987770efa 0x284434185fb112d 0x2af431f8b330556 0x18e42ec8b791c76)))) (q (q (q (w 0x289c049836907be 0x71c1e1806b014a 0x16542c981970342 0x9c141803702fa) (w 0xb0c4b084810386 0x9e01a865705ca 0x355a0e1c48117c9 0x2042141cb330a26)) (q (w 0x70c28182831052 0x120429981510296 0xb9404985f712c2 0x195c316870f0ed6) (w 0x9c3288a27014a 0xf840b641c3806a 0x1934247806b194a 0x25842cb81c30902))) (q (q (w 0x1204222862f0ed6 0x9c328862d0e1e 0x16441f5416d806a 0x195c316816d0396) (w 0x6520b6c0270ca2 0x33ec65241958206 0x654240848f0a02 0x28fc3f941958342)) (q (w 0x23020d0c65d1b22 0x257c33b88430986 0x1fcc47a41c38ee2 0x140c5f241cb90e2) (w 0x14cc0a581c30342 0x6560528481032a 0x6542cb81d315e5 0x184c3b5816d03aa)))))) (q (q (q (q (q (w 0x120451380a50126 0xd432b82e512c2 0xda0b6c0270bee 0x9c0b686150c26) (w 0x1dc43c4027806a 0x1de1ae8870806f 0x32b441782d110b9 0x6563b5859882db)) (q (w 0x17e40d0c4c31075 0x1dcc6d141c3804e 0xb9447a887d1ada 0x258432b8c1b0586) (w 0xd424081c31172 0x289c67885db0bf2 0x2946734035804e 0x32f41da852c8387))) (q (q (w 0x120462a849f0942 0x4641988ac883a7 0xa0e4cf828683ab 0xaae198826113cd) (w 0x2cfa0eac18503a9 0x24621b4c66f0a4e 0x9840ea43cd9442 0x1d845e741d58592)) (q (w 0xaae16482aa87a7 0x21ba222c6f10109 0x48420744778a12 0x2a242f78d3703da) (w 0x272247c4830a4a 0x2a2428e80bd042a 0x9fc0bd409d825a 0x25ec5b7806a82f7)))) (q (q (q (w 0x150c1ae8878842b 0x1dbc3e9806a8957 0x222463c8834898b 0x31e2289c8b31156) (w 0x28c06e453186a2 0x126c71a800e8147 0x20e45d688408a87 0x5406d4591906a)) (q (w 0x5600a810881b7 0x42206ec01701b9 0x5c0864109802e 0x43613e806a802f) (w 0x1aa04dc09b00d5 0x284035427d890a 0x29e053806a8143 0x1aa082c10500d5))) (q (q (w 0x3fc03540d581aa 0x3ce079806a81ff 0x1aa07cc0f900d5 0x9ec086406b817a) (w 0x436241827c817b 0x1b213ec8e50179 0x186c50f448589e6 0x17be13c891c89e7)) (q (w 0x2eba2fdca3502f5 0x258439e46158916 0x1216242848e8c37 0x34ea247c06d1a05) (w 0x3fc408461d8916 0x122624486e88c5f 0x386209cc56f0271 0x258409f463f84ea))))) (q (q (q (q (w 0x1a0e1628930827f 0x34d2219c4810865 0x9843804689817a 0x1046208888e8d1b) (w 0xf4a374c26314cd 0x43432643d3858a 0xcc07980a88def 0x15dc2bc8d488067)) (q (w 0x1bf62ce888e81e7 0x2222380c0ab0151 0x1c3e418870b8996 0x289c4b0816d0d41) (w 0x1c3c4478e230d43 0x1c3e5138895112e 0x1c3c2d089a11091 0x130c418470f911e))) (q (q (w 0x2f5a387c70f1116 0x1c3a394c3691206 0x3544b3470f94ee 0x1d06243817c8e7b) (w 0x1d862498a271aa1 0x1694219868709f1 0x1a45c644338902 0x127a343cd590732)) (q (w 0x1a1c02784330732 0x10ce240864d017a 0x1ddc3a78bb9093d 0x22442ed8bf711ea) (w 0x140c2b28575004e 0x1204387823110be 0x142444687611112 0x23aa343ca27112a)))) (q (q (q (w 0x13845958bf70bb6 0x224444a8d55112e 0x140c343843289c3 0x2254284888d0462) (w 0x1d84444870f144e 0x128405580108867 0x140c3cd88050f9e 0x1204387823110be)) (q (w 0x29444b87611112 0x289c44a8509111a 0x1aa118c43310e6 0x53406d44338ab2) (w 0x289c00d889481b7 0x23c444a46878e1e 0x1d86343885f0462 0x181a3b7c77d144e))) (q (q (w 0x14e41b084e50c1a 0x225c128825315a2 0x20143e7869513ea 0x8c438785870f36) (w 0x20c4343885f05a2 0xa1c32186510e1a 0x1d846aa8bbf0ee2 0x1bfc3568a27112a)) (q (w 0x217c41882d10ede 0x9463438bf71092 0x138410ac5750429 0x19441d083ab0762) (w 0x355414780ab165e 0x1c3c37f8a27112a 0xe4418885f05a2 0x1204052868717ee))))))))) (q (q (q (q (q (q (q (q (w 0x9463b78251111a 0x944129c2e90cad 0x29dc59942518d0e 0x1df43568ad11342) (w 0x217c418823111e2 0x289c44a8d5504a2 0x8c6418870b0d0e 0x9462a283610cf5)) (q (w 0xeda270ca2b0575 0x23c0c145458862 0x27c0a381088d0f 0x1bfc0a380148dff) (w 0x1c2e23186348dff 0x2282387c5db1079 0x176c45747618bb6 0x1e6e2ed88ba8edf))) (q (q (w 0x1f3e2ed85e50f51 0x1f6e3b58b6701a9 0x1a823f3c4d10e1d 0x176c46647ef9342) (w 0x2eac1f18638900b 0x3c3b5823f0096 0x9f4549858b029a 0x12da025c1a718ba)) (q (w 0x9f61e48a050916 0x281413e80d70fb5 0x130c3cd427d8792 0x9f63b0827d0e1e) (w 0x1f6e3b588190b31 0x166a408c1a70b31 0x281c06a82b90aee 0x208632384b48b37)))) (q (q (q (w 0x13e213ec7e704f9 0x1c3a416c453089a 0x2aec534484589a6 0x9f42988ad69093) (w 0x259242ac2c30cb6 0x82e34a820b0896 0x8c45a888550e1d 0x1a5458c86350416)) (q (w 0x21145f585d9014a 0x6c53448558cb6 0x21be47b877090bf 0x195c013801b05d1) (w 0x196c4228beb04fa 0x1dcc4f1885e90e7 0x2c642848bf30f06 0x2b5c42a87f310e6))) (q (q (w 0x196c4228beb04fa 0x211400d8bea90ab 0x384387485f8cb6 0x19e442f8a690662) (w 0x18443f985f706ba 0x196c13e8ad710aa 0x176c2d088cc84fb 0x18da42ac41d04fa)) (q (w 0x9f4402485f8c32 0x964b08024900b 0x35dc2a1c6750a85 0x290c33046758d2a) (w 0x356c59b866090e7 0x2fb2444c65b15ae 0xf04266488b8862 0x22361b08ab8899b))))) (q (q (q (q (w 0x18ee1c6824f0c75 0x1fdc3e789711091 0x257c11c8e55111a 0x178c3a487470ee6) (w 0x196c4228beb04fa 0x6f42c64747900a 0x1d4435685f7071a 0xf7c3bb877d0c72)) (q (w 0x3c25189e304ae 0xeec06b88030a06 0x1aa464a86151426 0x11fc1988971149e) (w 0x2c7458041bd809e 0x33d41b681e70632 0x9e44b881d3037a 0x118444688fa837b))) (q (q (w 0x27444af87e51036 0x1dc42fc86050c06 0x14e44f182490e8e 0x1e6c0de8b190a12) (w 0x5fc0ac84c30462 0x178c2ec89a1083a 0x2014339827d14e6 0x25c453482d10662)) (q (w 0x1d8432d884517d6 0x132c3b741bd8fce 0x157c72a41bd837a 0xcc413080e11112) (w 0x2b5c1658d5b04fa 0x130c3cd847f037a 0x386265876f0cb6 0x384534896110a9)))) (q (q (q (w 0x38632d884517d6 0x2fac0708a770fe5 0x386387865b108a 0x21f20dec5a110f9) (w 0xba442385a10036 0x1aec1fa893a83cf 0x9c3a9887b171e 0x21fc327887d0b52)) (q (w 0xd840dc87cb1002 0x391c4b7425786be 0x353c55288790a66 0x20bc43f8ad104ae) (w 0x1dc44af83db0662 0x217447a877d0d5a 0x29dc44280e105ce 0x195c4178a2f03ce))) (q (q (w 0x95e2bb80d483cf 0x347c0078cc512ed 0x4344b681f71822 0x15d413c8a3b1712) (w 0xf7e0538a0084fb 0xc52125c24b1a39 0x2cdc47a441d8256 0x128a2afc26106ba)) (q (w 0x163661a8e1b076e 0xfac15a862d0b31 0x2ce215ac9510792 0x2182301c0b7000a) (w 0x192c24f460596b6 0x1c3e081891e8c5b 0x13ec27f844f001d 0x2a2387c70f018a)))))) (q (q (q (q (q (w 0x18242e840b98172 0x33d4471800e8e8f 0x15d41eb8609137a 0x341c27b43d7890e) (w 0x17bc27f8b7b001e 0x28ec5b7869d020a 0x35b40ea47618902 0x1f8440b87ab10fa)) (q (w 0x9e452487608edf 0x15dc2bc806a8ec3 0x1eae71280428f37 0x128a3e7c73b148d) (w 0x1f9623f8a791116 0x15e42bb806b0e45 0x1ac14d47238c92 0x201626188428fcf))) (q (q (w 0x1d403885570355 0x205e13086c28357 0xc441b7836d001d 0x103a422cacd1037) (w 0x11462e885d508a2 0x13140fb890d0fd5 0x85c2e9484984e6 0x1144090884490ab)) (q (w 0x9e43e9810d03ee 0x17dc3df41219476 0x205e40b88848f7f 0x293c25b814f0b19) (w 0xc9c5cc458d88fe 0x6c46f48458462 0x5f243ecb71144e 0x5ec326417d88fe)))) (q (q (q (w 0x15d443e8d1b10ff 0x22267138a630786 0x25240d682ab1109 0x1d344448481021a) (w 0x237c43e887110b6 0x31f41d04889944e 0xa3c1d588850156 0x1d3c37d8585101a)) (q (w 0x1fcc0e585690eee 0x195c328888911b2 0x216c1678e27030a 0x21c451388df0662) (w 0x3a0e5cb3110fa 0x118c43085ef06de 0x9e41d083ed16b6 0x216c0e58b128fe7))) (q (q (w 0x216e56388a88397 0x19dc33c84ab1595 0x13fc6f9870e8957 0x114243ec06d020a) (w 0x2a2228c0190afa 0x4bc09587a1081a 0x198446f47a180da 0x243c33748899292)) (q (w 0x319c1b4466b8cd6 0x9bc36143698cd6 0x140c253456d8ada 0x25440a7821a8cd7) (w 0x190c273421b948e 0x222e1d880d48cdf 0x1b42478b3d09fd 0x223e0828316891f))))) (q (q (q (q (w 0xa74448c7d300d5 0x72a14ec19104e2 0x128a44ac0a51342 0x201244fc3b100d2) (w 0x252c3544805814a 0x1aa662a84f116c6 0x5ec354834f10e5 0x21ca450c3310a06)) (q (w 0x201446088a11666 0x21c40ac8331113e 0x195c16182e71086 0x22540e585030386) (w 0x147c2408a2711be 0x28419541c3814a 0x193411e84f5001e 0x1abc6e9815d0a42))) (q (q (w 0x1e4c2ba87691c16 0x70c01386090bd6 0x22542408c550a3e 0x2112050c0a50396) (w 0x22d442180b3058e 0x289c46f804d01a2 0xa409f80a510e2 0x225444285030142)) (q (w 0x1dcc5d440a1814a 0x34626d871c8167 0x160c4f5413f8ace 0x265440741c38efe) (w 0xb443fa42c794f2 0x257c16380ab0512 0x278c1c485030e22 0x1dcc193826306ae)))) (q (q (q (w 0x202c03e807b0df2 0xc8c04840b38166 0x1642059c7730166 0xb1e3b983270cb6) (w 0xa4195c5750e8d 0x98c24982af058e 0x11d2157c6f9064e 0x190401686b102c6)) (q (w 0x195c1618953128a 0xca405986f9064e 0x23d420f8db304c6 0x1c241ab8cd3022e) (w 0x1e14382877313c6 0x2ba428789a1124e 0x1dcc4f186730cb6 0x1f5a016c2f10fde))) (q (q (w 0xa141788407027e 0x334c01686f904c6 0x36cc0ec80e10656 0x23d42ec870906ae) (w 0x2aba016c77313c6 0x4fe32b84a10586 0x278c28186f9064e 0x1dcc01682630902)) (q (w 0x159c06888aa805b 0xcac01688ad0052 0x334c0ec80e1055e 0xd5c4f185d91b66) (w 0x1c243b9826311ea 0x34628289ca805b 0x4fa157c05d01e1 0x98c01482c78902))))))) (q (q (q (q (q (q (w 0xb405086f9064e 0xc9c13182c68653 0xb1e01680a10df2 0x72c00587ff1109) (w 0xca416388b5014a 0xb437c8327014a 0x1dcc32d80d08017 0x196c44440d18016)) (q (w 0x2c0168773064e 0x1dcc191400b94ee 0xb40e188c6805b 0x29400586f90ee6) (w 0x1fa43d988ee805b 0xb1e1028db28387 0x36cc66982af0221 0x2bc38e80f10276))) (q (q (w 0x1dfc3848263092e 0x1dcc19c83270cc2 0x1bac30181e50a1a 0x1a9435c86d90d96) (w 0x1c2413183371612 0x1dfc20f801d0166 0x1dcc1938661023a 0x16ac37c8327051a)) (q (w 0x98c3b9877f01c2 0x1fa42b58dd6815f 0x1c7405782d9015a 0x74535800b0166) (w 0x198408e877f083e 0x98c193828d0ee6 0xcdc35240af8df2 0x1dfc20f80b30d96)))) (q (q (q (w 0x4463b983270cc2 0x44405bc2d1016d 0x29ac0578497011e 0x1dcc330811d003a) (w 0x1be41318327051a 0x17409d82c6811f 0x27dc0f2809701e2 0x1a9436c870904c6)) (q (w 0x2cc00f86b90dd6 0x8441938661083e 0x25e04787730efe 0x160438e80af89b6) (w 0x36cc6698163022e 0x23c384826306ae 0x1dcc3bf83270cc2 0x334c0b180ae81e3))) (q (q (w 0x198404787091b66 0x210a057c773064e 0xc9c330832505b2 0x2c46e86f90ee6) (w 0xbf2016c02d01e2 0x2bc04b800502c6 0x1a942c086d90e3a 0x1dfc3308211083e)) (q (w 0x1dcc193826312b6 0x23c00f80b30e12 0x10340bd402d805a 0x1c4c5e384f6811f) (w 0x2c9420686f910fe 0x2d6c34e833109fe 0x237c4b08b6d10e2 0xb2c05580a1144e))))) (q (q (q (q (w 0x120425088850396 0x25e42180a10ec2 0x72c4d086831109 0x2bc4b08870815f) (w 0x25c44b884302b2 0x28424084a10156 0x25840e540978396 0x26844a38884815f)) (q (w 0x72c46f80af10e2 0x2ac059ca271292 0x15ac56c881681e3 0x95437686f10302) (w 0x1ab4141838d041e 0x1dc43be835904c2 0xcc44f18873110a 0x21c405682d11342))) (q (q (w 0x210c05780b302b2 0x1fc404b88cb1292 0x289c46f81b90f76 0x178421040978396) (w 0x1bbc35d86b308ba 0x95430683ab0dda 0x11fc1c6820f0946 0x23041ac835b0d5a)) (q (w 0xa0c058877b0efa 0x2cc44484c310e6 0x209c465894901e2 0x23640dc87bb0fe2) (w 0xcc41688159012e 0x22141308a2711be 0x2b60e588431342 0x120424f8df90941)))) (q (q (q (w 0x25c43880ad0142 0x25e59881cb12c2 0x56a050c5751709 0x174431b875d0476) (w 0x2be5138560815b 0x1e40e082d50fe9 0x374203cc18500fa 0xcc43558717059e)) (q (w 0x208c3a6819700f2 0x208c00d87fd015e 0x374203cc561015e 0x1ff419882cf1762) (w 0x176c51388230036 0xf43d48a271046 0x10402b805900b6 0x1e62b08079007e))) (q (q (w 0x27fa03ec3b1093d 0xf402080790b42 0x15c02c803f00b6 0xfe1988dd0807b) (w 0x10605e83b10c59 0x14e4284846f0cc1 0x15202bc07b00fe 0x2e9401f405981f2)) (q (w 0x1fe416182e70ffa 0x2d446df881f007a 0x36fc40f80910a12 0x28a4411405b904e) (w 0x36fc40f882700b6 0x36fc513881e80b7 0x121c09f880a80f3 0x1bec40985030a22)))))) (q (q (q (q (q (w 0xcc438a805710e6 0x9841ae82c5007e 0x26844b088010ffa 0x1fe46df881f00f6) (w 0x16c03c8823007a 0x15e162868c807f 0xd7402b80cb0fe9 0x203c03c882300f6)) (q (w 0x200201fc05b007e 0xf43fc803f1342 0x1ff201fcdbf103e 0x36fc40f803f12c2) (w 0x219a01ec03d0ff2 0x289c463403f92c2 0x1cc40d88d680b7 0x100c02a407980e2))) (q (q (w 0x7dc0f780ff01ea 0x28ac079829a80f7 0x69c64782e112c6 0x8fc4b9407f84e2) (w 0x9ac1364091939a 0x2c626187c0815f 0x1f12059c59d0fd1 0x32e3e385a112c2)) (q (w 0x1f2c0ac835d00ad 0x1f1432b82e50f82 0x1fb43f8802b0b42 0x2cc0658695144e) (w 0x1f4202bc0b30ca2 0x274422d85a7144a 0x26843e080390f8a 0x1e5c3bd87cb0e96)))) (q (q (q (w 0xac284853913c6 0xba2059c0570fc2 0x12dc2bb857901aa 0x1f441e486570e82) (w 0x1f7424381b90b4e 0x1f8400d87c70166 0x32e34a87f100ae 0x1f2c1eb8503142d)) (q (w 0x32c3e289a1004e 0x1fc43e380b30fba 0x1f8401586950036 0x194451387ed00ae) (w 0xac05887d88057 0x12da015c7c1136e 0x15e460940578dfe 0x113c21440b18aee))) (q (q (w 0x38ac44040b38bae 0x32e46e8893119e 0x2202078cd4b1125 0x4464498857138a) (w 0x36e15f80db0575 0x1142088c111119d 0x234208bc96d084e 0x47643488530ede)) (q (w 0x213c45f81bb10f1 0xf401587a310ca 0xac01e89e0827f 0x70601e86b08377) (w 0x11a0e5c03d0d65 0xf435c4047807a 0x84601e86a483cb 0x18e015803d00c5))))) (q (q (q (q (w 0x8ee015803d0d4d 0x9ae01e802b0d75 0x9b6015803d0d7d 0xabe015803d11d9) (w 0x1a8a163c02b0d35 0xf459042d58056 0xac58f42d98056 0xac34f42e5807a)) (q (w 0xac01e80ce85cf 0xba60158ad8819f 0xbf6015803d0ea9 0xc8e015803d0c0d) (w 0xc96015803d171d 0x46601e802b0231 0xc9e015803d1621 0xca6015803d1b81))) (q (q (w 0x4de015803d026d 0x111a003c02b000d 0xf40c4432b807a 0xf401580128313) (w 0xac01e80108027 0x46e01e811a8023 0xce6015803d07a5 0x75601e802b03a9)) (q (w 0xf4e01e802b0c19 0x2ba01ec03d0385 0x44432402b8056 0x702057c7a3117e) (w 0xb1c0e041c384d6 0x464382813687af 0xcbc5ea4119858a 0x101e240870e826f)))) (q (q (q (w 0x13a4174850b008d 0x294463442189da 0x111e45e8cc90a6a 0xbaa22ec0f10d85) (w 0xd545f181ef020a 0x1b408284fe86ab 0x11d60fb8d1880db 0x2e0c20083431651)) (q (w 0x31540fd85a5094a 0x125e00c80710902 0x10146b587a100a9 0x13d6081831316c6) (w 0x193227bc9f711b5 0xc64317850d82f2 0x1cc06981510206 0x1692069c48102f6))) (q (q (w 0x5440a784f109ea 0x13d6069817b0902 0x19ec01b89af015d 0x24c330877112be) (w 0xdfc5b680a90156 0xd3c2818481012e 0xcec18d836f029a 0x2d8c06981ef00f2)) (q (w 0x14746d880a502f6 0x2be08184f513ba 0x140432685c70c6d 0x1e410e80310902) (w 0x2bc34c80d303de 0x14740bd8db1014a 0x2be08184f513ba 0x1ed4069c0e10cb9)))))))) (q (q (q (q (q (q (w 0x14861b7895689eb 0x7bc69082251705 0x10342bd85a518aa 0x158605784810faa) (w 0x1e640388cf5149d 0x1c424087c319ea 0x293a2b5c5610206 0x16062408cf50f32)) (q (w 0xd3c4da87bf12f1 0x34c3b8815d02a6 0x28ec06e87b501c2 0x1e64281851f074e) (w 0x2bc24089dd0a02 0x15ac2c080a5012e 0x164603881030ac2 0x19dc01a81b112d1))) (q (q (w 0x29404b8d451caa 0x6c628184f4806b 0x1dcc0d8848f093d 0x255c32480350f06) (w 0x164429981511962 0x1c4240856b0b02 0x158405780190206 0xd0c2f98670806b)) (q (w 0x27742478401092e 0x120401a851d0b4a 0x158405780190206 0x14041d3864c806b) (w 0xd4139895702a2 0x40c05780190ac2 0x3a01ac48100e2 0x123a057c2790a42)))) (q (q (q (w 0x53c1ec41b1820a 0xde61bb837887b3 0x2e1a049ca770125 0xca2247cbf31442) (w 0x105c21d84d10396 0x2834463441793a2 0x10da21dc5330a72 0x10de29285f1076a)) (q (w 0x379224bc57716a9 0x89c54444f59a46 0x1ac25045218ce2 0x15ae0c68d148ac3) (w 0x38e21dfc053077d 0x123a2c8c0750c2e 0x154464a41998332 0xcb6196810c8b4b))) (q (q (w 0xf4a2e3c8071179 0x2e0c2ad43d386a6 0x180e42a81f88bc3 0x259a06dc27b01b5) (w 0x12fc419427b88ce 0x338442944678986 0x155a303c8d11076 0x2bba306c07500e2)) (q (w 0x2d0c0a7862d8296 0xdc434584571c02 0x1906265883888af 0x11fc0b387ad0a5d) (w 0x2b444d08aca8d07 0x278c3be86ad1072 0x1a5446480970662 0x19444b08867144e))))) (q (q (q (q (w 0x2684008887a8d1b 0x23240558695012e 0x140c3d38a2714f2 0x268443d469b8d1a) (w 0x1a5446480970026 0x1a6c45b87a7144e 0x9ec53c4013807e 0x4c328403f82ce)) (q (w 0x141434640139072 0x4e327805b0026 0x16c464801b141e 0x4c56f427b8c9e) (w 0x1c41b7862c8d1b 0xf1430a80d50ab6 0x11fc050868916de 0x1bda30ac2790fa6))) (q (q (w 0x230c3048575152a 0x22dc58d834f0b42 0x9e434688390c2a 0x1904455801310a2) (w 0x9ec4338331012e 0x18b6327805b1192 0x1e9c43d8acb03a9 0xe82346c01310a2)) (q (w 0xa3c32883ab0156 0x1d3c37d889d0b0a 0x27dc01c87770b4e 0x18b44628b190ad2) (w 0x61416783310d1a 0x4c428827b10ce 0x16c46486411156 0x5fa02dc0970c9e)))) (q (q (q (w 0x4c02d823104f6 0x16e09185ee8027 0x87a009ca770025 0x402048c6110122) (w 0x11941f64101878e 0xe8632384a084f7 0x2a2428e81ed08a1 0x2f6c0f543c78a4a)) (q (w 0x1494544851d0686 0xfb629388fe83d7 0x291c1e4854b0fc5 0x2dd404784068c5b) (w 0x120428e802301fa 0x25c0528012811f 0x22ec203c53d0a6a 0x14f6203884e8a6b))) (q (q (w 0x29404b85a71135 0x251c06387008d1b 0x17bc382803713e6 0x278c007834f0eee) (w 0x140c205828116c6 0x17ec2e98355020a 0x17ac0f78dd30d3a 0x5840a28b6d00a6)) (q (w 0xd5624080350a66 0x14cc2fc8c051779 0x1341aa85350902 0x29404b803706ba) (w 0x75400e8b908a6b 0x984198835d01c2 0xa0404b853d058a 0x14d4666801b004e)))))) (q (q (q (q (q (w 0x25c0268355006e 0x1a3429e41d5814a 0x14d62d08ccc858b 0x20a4080810517f5) (w 0x74c027889f0a6a 0xe432b82e3058a 0x268429e84810a66 0x25c026835503aa)) (q (w 0x1e3c0134101814a 0xc14041d58052 0x25c080823112e2 0x1bca001c9a1014a) (w 0x1c2424083570a66 0x333454187030ee6 0x14f40bf801b0052 0xdc13480a5012e))) (q (q (w 0x258408082310006 0x1c4c2038e28858b 0x8c416282810016 0xe00180370202) (w 0x1944001869515d1 0xde09186fe8007 0x406038837512ad 0x1aa140c69512e5)) (q (w 0x9ac59d42c59132 0x26840494355887a 0x24c15a854e880f 0x169c45286570ca2) (w 0x210420388590072 0x23444d08a548073 0x102c00740398072 0x7bc08285d30bde)))) (q (q (q (w 0xe404942b59582 0x67c23a40399cb6 0x94411c82ae8127 0x10f607f8312880f) (w 0x384223aca270071 0x14d628889e310de 0x384a29ec9611201 0x3443c180030fbe)) (q (w 0x153e29e80970926 0x1d022f7c943012d 0x190401480270aea 0x1e0c2a785ef0a72) (w 0x25c249823101a2 0x14d404b40d18a7a 0x34402680130a7a 0x12f409f40d18926))) (q (q (w 0x196c24985110c36 0x11da09fc0d1012e 0x298c00985f701c2 0xfa41e48741131a) (w 0x34404b8493027e 0x4c29a8900827f 0x4fc04b84930052 0x1dcc3ad80c287d3)) (q (w 0x2fcc5e1878301c2 0xfa47088af90462 0x4c29c846d0ace 0x4fc04b84930052) (w 0x2bec09f8b4501a2 0x131c72940d18926 0x44c07740d181a2 0x8dc1fd408b8116))))) (q (q (q (q (w 0x3bc1c9841904ce 0x154045810f0932 0xabc5b186d50e4a 0xd3c22080e5159a) (w 0x94427284e71716 0x257c386867b0472 0x1ddc3b882490e6a 0x144432d89e30662)) (q (w 0x5fa09fc53908da 0x13430d823103aa 0x75606884930052 0x8c413c813f1201) (w 0x75400985391802 0x25c40688511012e 0x115c2a440d181a2 0x29dc068413f8d2a))) (q (q (w 0x122c2cd84ba81a3 0x126a0eac65307a2 0x29fc2a14237995e 0xfa6298882a8727) (w 0xff2044c089054d 0xac39742a79846 0xce61ae83388057 0x46405584690941)) (q (w 0x1142008c35d0022 0x4660fb8aa3159a 0x1f4c40a82b518a9 0x12045b681450ec2) (w 0x250a15ac279006a 0x5fc00589a10f06 0x2e04b828505e2 0x10c429781251241)))) (w 0x128425186a907f7 0x1fec47f0c0a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136903559979103),(3,419241834279339531873953099711918366670852),(4,139101912670389),(5,9372067454477452927029),(6,7932955736791659724959),(7,13825851550),(8,544757997271497801263355437060),(9,16711893082),(10,981874339568910491),(11,981891933634003099),(13,136904701288573),(16,1459212463790161989),(17,1139539913106489500),(18,76775976992468691246825641),(19,1121524965579645097),(20,136904634491092),(21,1517749361998979076),(22,229256563482677),(23,12027664488512367419458),(24,15906611389),(25,519993456154421085755086708884),(26,120410818961567),(27,119859452272791),(28,16913473660),(29,1638537),(30,614054530138126393590352691218),(31,8486493184036211065014),(32,990909029500248243),(33,210015244476475),(35,1783467236833591300),(36,94569275646117),(37,8707903644818099069097),(38,136903896236219),(42,13691617436),(43,8043748805519258910875),(44,7527145383217088184475),(45,8670820997789681836189),(49,222656339492894),(50,1369127825113989160),(51,4686036005154961473596),(52,107214464581781),(53,959373385405841557),(54,8117553791814291906722),(55,1067482319807004875),(59,1144013265626914868),(60,9371792768990681841823),(61,8670884048183659585691),(62,990909030104375491),(63,1040434880298000553),(64,93701122929993593387991102),(65,1319070),(66,96725281459813916304801824),(67,11437233557519181594646),(68,93694038668630720082255891),(69,1270046982769172501),(71,9335110967620284154043),(72,1153061707843240104),(73,71031291808899631072706723),(75,17047691390),(76,136354945728693),(77,106663500800149),(78,76472712510875412037148821),(79,106663500800151),(80,129208120172745),(81,124259176726679),(82,2089179),(83,116011497177243),(84,63475763668198435427893396),(86,9445804952208749117608),(87,70729761348287922366070938),(88,1040456322922045591),(89,71939757254721205347827882),(90,140754602614959),(91,83418980863148113956872210),(92,519993456080634109460114260118),(93,959373384130732181),(94,13020618931),(96,114912791199944),(97,75264303209102596143227048),(98,846779546229661850),(101,628948501844129330158283505746),(102,56830135562433993278825028779537268754),(103,421968579764885573702909716409178833223698),(104,16711131221),(105,208922913775708),(106,968380584794800279),(108,139104932552885),(109,963871487609323683),(110,117660831891607),(111,117659959279767),(112,15704498285),(120,1116994974384062515),(121,127008827957397),(124,873801142919995547),(125,77077839584549566758142111),(127,873801142920011931),(128,77077654918930103683768474),(130,986394983572717723),(131,1884281),(132,981891931754954907),(133,981888635099136155),(134,14295916706),(136,614087779583185000446676451410),(139,71335294322393141763981475),(140,623993115094140525498877771939),(141,51176981748309780735544665969199874052),(142,76170812957749643903492198),(144,5111751598851494458907069748011188),(154,176480139796542),(155,1441185969377550365),(156,13355929156956256428111),(158,855785096552456355),(159,1148554809613705399),(160,130869688240410236721250326),(161,824256599485063327),(162,16040943774),(173,97318457409704),(174,1319068),(176,8670969634171584471212),(178,855784546460942375),(179,120960709206212),(180,120960574455929),(182,12215287865),(187,8080547705979137286298),(189,13020651699),(190,1040455773166674121),(191,139650057699387),(193,10182981049200192692242),(196,188182603630526434778720468996),(197,1878057675569782834),(201,131407546245311),(202,127006881923230),(204,38387195211902016572244009),(208,15435874391),(212,1148518522038804630),(213,1148544912935313583),(216,70730278001244872233148578),(217,1035923583082487970),(218,1035927981128999074),(219,1035927981531652258),(221,7017978670445036409790575547867140),(222,126456051449897),(224,1747438439814627332),(225,23576857594774246886965252),(229,1769956437951479812),(233,1053962723623772332),(234,631421359645206690016930554039),(235,69822624248208382976475305),(242,1823999633479925764),(243,1121524962290540598),(245,76472712510875411835805852),(249,8781708643209840279710),(252,71939794188730202729169068),(254,131406606549150),(257,1342104578082299938),(258,1342130966160039973),(259,1148521271623344298),(260,96725429042773705840017453),(261,9408961004756474142907),(262,130306558042301),(263,1441182670104338464),(264,1805985234970443780),(266,8671010166568029536439),(268,8744747599968431603867),(269,8523364153085176234147),(271,1153052360450621608),(273,130303403532450),(278,11437233557518980358191),(279,8781713157805590405283),(280,16711630906),(282,11806488197316097802265),(283,1148544913539522743),(284,210015244501039),(285,224855362748446),(286,1071985919098577069),(291,1035932929870848162),(292,4686036005155095937084),(293,131405465510039),(296,210015244476447),(297,136901412946088),(298,1369121227842879528),(299,8523418197379008184471),(302,139651869827254),(309,213860246470686),(310,217708537167902),(314,13020602547),(315,122609909481663),(317,112713432334472),(318,8707921675711229157559),(320,140204444541118),(321,37782326334113491792052260),(325,1067474072261771469),(330,136901882716309),(331,103916332425365),(334,581896200553249285580478816418),(336,1067454278904684692),(339,8523413693230967488711),(340,1139540462862295221),(341,563000534647611433),(342,1153061708111732919),(343,215509513912350),(346,75264303276673634728894647),(354,8523355144236184281237),(355,1751936541212688388),(358,12214804537),(362,1787965338231652356),(363,127007418769566),(364,225330175238654026754770034692),(366,11275280441),(370,571692156758394553084842900243493201264644),(371,1769950939722170372),(372,1787979085415464964),(373,846779546430947482),(382,562164749229097570219685738814962668101636),(399,117659958427673),(401,8376949635118416150647697652203550),(402,1751970081485447198),(403,225328059175747842285173432324),(404,970651379740266482797455671342),(405,23576045938027306682605586),(406,1139532216055521461),(411,208915598319661),(412,4686035974915774267396),(417,139101912670395),(426,115457101611025164501631006),(433,1400721750908461150),(434,2031828),(435,831987587750781109647823962152),(436,1153060608600088763),(437,122106156644342787438133278),(444,140201558532279),(446,139650796044470),(447,118211795738783),(450,11806461176817845182512),(457,140754602877115),(458,127243058445614023782727747),(464,124809335447700),(466,8671010170415783207082),(471,129208120066218),(475,112163609419970),(476,7822356348139019485378),(479,138553297944749),(483,9335115480016541622435),(486,115758447536633894559694889),(489,2170443155347562347836541241622532),(490,1035945575462789314),(491,22972025741072761161400324),(492,122607761776791),(495,8634112161074939969691),(500,50779496519692858167844904),(502,139104127525077),(504,1153061706232447158),(508,3320792278522405650501),(509,76170481078495251042623666),(510,623986767421804707013320933554),(515,14463967798671241338958),(520,11806952137355204919398),(523,7139640941020834710658414933123076),(526,7010605014608973611157),(528,7017946483096730252800011519868932),(532,71939757254718455763452074),(535,1153052360316616880),(537,8670929096825860694165),(539,1139527817472065737),(541,626472621138477368489003647071),(542,58639912860837070832418975),(543,3449175),(545,210015244378174),(546,119695462328302229329870880),(547,136353804124255),(552,8707921668563799457955),(554,762626076966171219227253850162),(558,124830741298040616528920658),(560,1513254010252525640),(563,1638487),(565,119861130461267),(567,1715923141249335328),(568,14362787894),(570,2039932),(571,572025879535648859),(574,83419239239165634297397269),(578,9335110968719795970211),(580,8191322753160931885214),(581,14430134434),(582,140754603065503),(583,4685882853078333800486),(584,981902380739748003),(586,209465488687166),(587,8523341629039725543619),(589,140202699579566),(597,14094294374692823228526),(599,14967005335),(608,3121499),(610,8670987645269411512482),(612,1736825),(614,968391031833305283),(615,1638521),(624,8523413676736950714534),(632,67405768890801585246396594),(633,1148547663124029642),(634,71333560175305834697695396),(635,14020660539472852377660),(638,1144034166481862739),(642,138553096568925),(646,115460667695267),(647,1135026967226851414),(649,76170370371003156592574520),(652,25502392365),(656,76473265913198172744007844),(657,8781708649257691013290),(660,138553297944788),(661,66801195201436892100182180),(662,112161730027669),(664,4612095878432830185497),(674,121509458256066),(676,1153061707239088311),(678,136352864600167),(682,139652943790294),(683,122609909481630),(684,129206710608035),(686,909835989534924979),(687,532377690184279290291329359925),(688,8117526774614574145698),(693,824258248953847956),(694,227054654545955),(696,37782916783066031587999818),(697,1878059874593038386),(704,8634062633026259894426),(709,8523224525002509721750),(710,7933059330579346538678),(712,9408902441467032993960),(721,981901275522916436),(722,1148536116775346377),(728,13624737989),(730,4612100382032457539620),(731,3615931166055868063782),(735,1927594522087743541),(739,9150602991185658052694),(752,76775017775283808136290474),(758,139104127639708),(769,71939794188730202729193658),(770,9298014799895232659605),(771,76170812894670107632713787),(774,14967029935),(775,8523413693780588830883),(778,5152348604499524058226134332432567),(782,968382784556253333),(784,140203773485214),(787,1765455589385273416),(789,1720444883825385563),(790,8523413695980551971017),(791,8633950029289935356063),(797,792359005176811855153662984224),(799,7158165462447820128407),(802,1121514518205718697),(810,767592345487607844760214749240),(812,1135028616763637949),(817,4612172457768370216980),(821,117111142907997),(823,12765570287955624747034),(826,140204444410043),(831,12080971833),(832,77682892826165798889537686),(833,9298140916080176627908),(835,10182981076688318988309),(836,8670938104025383977143),(843,76473265913197623458046121),(848,616559127186074408215764787325),(854,3547457),(858,792373505792582579763554877465),(859,124825059142337090847719446),(862,1441185968840581145),(864,129660762420795607546544150),(866,210015244501047),(868,29621708125842119395303462),(870,1441185969578876953),(871,3252503),(872,1053937981793280162),(873,3186971),(874,3219739),(875,1135028616763580605),(877,231453774987314),(878,3514715),(879,4686035995257142181913),(880,846777347407683748),(881,208915598639163),(882,3186987),(883,3219755),(884,1387141124380106772),(891,124259109585058),(893,3449141),(894,126456320434234),(895,119857237680279),(898,3449143),(899,3383611),(900,3416379),(901,1153052362329940169),(902,3383643),(908,1724912746170351648),(909,3416411),(912,3187015),(913,8523418196279563821224),(915,3252569),(916,1153060608600088757),(921,1148544913740849353),(923,208915598630965),(924,139104059367485),(925,77077802691065819533222057),(926,569517405693293016412396642466),(930,129208120090800),(933,3514721),(934,15772475558),(935,3449189),(936,3449191),(939,3416427),(940,3481963),(943,1396185707164639270),(945,11807033199945648635963),(946,968391031967555732),(947,1441184869328953369),(949,16040911006),(950,136347495374903),(953,3416445),(954,11363757331797856657449),(960,4612172458870298001482),(963,38387453542908282603651134),(966,16644751480),(967,129208119910569),(970,563009331009085466),(971,572008833413980182),(973,1040456322788008085),(974,1753209),(978,75262569062031781549850772),(981,572007184414973977),(982,117112082825373),(983,9371999958215322099796),(984,9298140914980463673540),(987,1058472920656478411),(988,12215189561),(990,945859288190328995),(993,2031830),(996,2031816),(998,932356736383549611),(999,77077802691061421352493225),(1001,129206912049330),(1005,1040444776909365406),(1010,1022435327208915092),(1011,64382458077957500022702242),(1013,1058449279075770522),(1017,42706561113706743818478770699795595400),(1019,210015244574799),(1021,4685896366076239192089),(1025,98966986522773),(1027,124259244089522),(1028,1387141674270367780),(1030,1387177408398270500),(1032,1071983718196240553),(1036,113262516822174),(1037,7600905337914900496554),(1038,9150409311109021220904),(1040,124809469681814),(1042,14362566807),(1044,127007687401635),(1046,990912328639307975),(1060,589330491430631061169829544090),(1061,1030031100196445177233518551090),(1069,8043744303014377939028),(1071,1153061708178522287),(1072,76169337240741745947525269),(1081,4612100383681993441312),(1086,626468692387858565978746405026),(1087,124258908389563),(1091,140201558532283),(1093,64987622022593557688500375),(1094,25636626463),(1095,66195846807381092850811042),(1096,8670929080881868193941),(1100,127007687352483),(1103,7859258841836023087260),(1136,16644751572),(1139,113812943962248),(1140,1071986469458452675),(1146,208915598770229),(1150,1148557009912447166),(1151,16980484252),(1154,1062978719374139562),(1155,139651869827258),(1156,140204713017564),(1157,140204713017532),(1159,1139541013624758459),(1161,140754603040958),(1162,129208120131762),(1163,1117014767607365830),(1165,1139542112129949884),(1169,8781713157803979792557),(1171,210015244501051),(1172,1148548761293119647),(1174,140204712902863),(1175,140204712902846),(1177,1035952722691031239),(1178,140204444598494),(1179,1071985917353828522),(1180,563010433741979690),(1181,563010433742094389),(1182,1630371791967707210),(1183,1139515171880214682),(1184,1071985917487964323),(1185,1720477324451766366),(1189,12215083159),(1190,118211795796118),(1192,1040449725718405270),(1194,1387210943570026501),(1195,70729171052474814881349786),(1196,126457461932231),(1198,102266125508775),(1199,3383679),(1200,16711590057),(1201,1040432131384615062),(1202,1153061708312985787),(1206,1062978718233223331),(1208,16711606453),(1209,140754603008190),(1210,4685914399168258302005),(1211,1040435979809480854),(1214,855787295844245658),(1215,9150639029325103300719),(1216,13208440772759499882534),(1218,990910129817362633),(1219,5152311451789907329214400867582106),(1221,4685968442364458041376),(1224,1153061707843297487),(1225,968391031766196374),(1226,210015244443710),(1227,1148521271623344282),(1228,1071983720075288745),(1230,3121461),(1232,16711606441),(1236,71939794188723605458084010),(1237,1558296054712688666),(1238,7896062248094149165211),(1239,210015244443703),(1240,140204444573918),(1241,138555109113959),(1242,4686036005156035461182),(1244,140203236540582),(1246,127008761372879),(1247,968389382498754710),(1248,1071983720075485385),(1249,126457260343368),(1251,15436677288),(1256,1585318752055590937),(1257,9445872496305608679618),(1261,140754468643004),(1262,999920078253891738),(1263,138555109982332),(1265,208915598639157),(1268,16643981397),(1269,1387175209643450404),(1271,5152311452092323269575392789512346),(1272,11363460092572981239833),(1274,11806753909694045552688),(1277,1720475121737252923),(1278,562997786136993817),(1279,569483248557709473859642834972),(1281,122609909481623),(1282,127006882062499),(1284,140204444131497),(1290,11363464596172608708628),(1292,11806871069256799731771),(1297,117659019305046),(1299,2072825),(1301,69823804871354847736512678),(1302,72241988714110318246510746),(1304,7047484994707095077000),(1307,1387141674135920659),(1309,124258908332215),(1311,4686036005155968368732),(1315,1040453574143418569),(1316,129207314702514),(1317,1387141124581662740),(1318,572017629775437850),(1319,122060220833990),(1320,1071983720075174051),(1321,7010605019007691284634),(1323,11363464596172743024660),(1324,11363757330148522106900),(1326,8486470664937690136756),(1327,140204712976606),(1328,71335294344902343807885467),(1335,139104127262869),(1336,128656686538949),(1337,15705358435),(1339,2089209),(1340,120960709206164),(1344,1121522764475736245),(1347,112712626946228),(1348,139103053717676),(1349,1071985919098699932),(1350,1071985916481134748),(1351,138555109474428),(1353,8523251547150365376681),(1354,1071985916682657955),(1357,855786745484230699),(1359,999917328266600627),(1361,1058450378654703779),(1362,1720444883825385566),(1363,1071983720075436227),(1364,208915598770267),(1365,855787295844130979),(1368,8670825501939333480623),(1370,1376377),(1371,1148544913002586302),(1373,208915598319645),(1374,1067481766225600674),(1375,9335110951675620638893),(1376,15906726044),(1377,1004406083547447455),(1378,14228717689),(1382,138552223965364),(1384,1441185969645985817),(1390,122609439678600),(1392,1117012562744901725),(1394,8781713157803979694253),(1396,139652608213087),(1397,1441221703706779673),(1398,756652569845366807),(1402,16644882600),(1406,136355146301539),(1407,14227791956),(1408,990910129817157787),(1410,15436415097),(1413,14027415752),(1414,140754468823260),(1415,231452701007907),(1418,1058448728917385385),(1419,11437553315291949621270),(1421,4685864841978694770713),(1425,76775312959224383389999305),(1428,1135011022027194517),(1430,842274297670394025),(1433,139650460467263),(1434,170978017976361),(1438,128657827389637),(1440,14362771508),(1443,102266795712536),(1444,571995401465880107155968999574),(1445,117660160811189),(1446,128657222557782),(1447,208923115102268),(1448,17114800312),(1449,1414164371814653978),(1451,71637488735172821102379162),(1452,8117526774614708166811),(1453,12080865429),(1454,139652272644191),(1456,1071983720075288751),(1457,855786745484386458),(1459,130857387614403),(1460,15385007945872021471258),(1461,12765570287405265018909),(1462,129206710657187),(1463,129206710624419),(1467,6288116494234482923782149209735209),(1468,138554371817629),(1469,990912328840634522),(1470,4612172461069388365874),(1471,140204444541150),(1476,1062978720179380399),(1477,7748737179928536990979777603788882),(1480,37782916629923850497703956),(1482,119860593516741),(1484,37782326334113491792052244),(1485,1441220604195168281),(1488,9408897926320587399322),(1489,1144045709810909342),(1498,1062978719441445059),(1499,140754602672223),(1501,130857722060849),(1502,1720444883825385534),(1504,13423263798),(1505,572025879401291831),(1508,130305551278274),(1509,995399983804268701),(1513,7527113854721228750996),(1515,1153060608600146101),(1518,3137883),(1521,112162871140533),(1525,1135043461243666541),(1526,124808261599429),(1529,210015244476471),(1530,860289795624386711),(1534,1135009372893577279),(1535,229256563884091),(1537,572025879401316411),(1539,38387453497865138430525490),(1540,136351657132089),(1542,572025879535648827),(1543,4686036004055584309303),(1545,968380583385489559),(1546,12080586804),(1547,74960116241694540401262756),(1548,98964167139380),(1549,8634112153374935605300),(1552,210022760964158),(1554,1148544913472209071),(1555,7896134315035445149847),(1556,963880284776161431),(1559,119860459299015),(1561,986405430141468826),(1562,100066162565269),(1567,9335124487216131555484),(1569,4686036004053235204121),(1570,1135028614817333420),(1572,1067477920552427668),(1573,93700901641122298884218921),(1574,9408956492909435535480),(1577,103915929772194),(1578,121510733455532),(1579,1139541563380678826),(1580,1071983718733037726),(1582,127007486189734),(1583,14295916665),(1585,74960337611633373553688740),(1586,140204712886459),(1587,1139532216055341243),(1588,140204712829115),(1590,7859263338287885222045),(1595,6936804533563976655011),(1596,4612095880082298961945),(1597,140754468642997),(1598,136901614297225),(1599,1148548761762881719),(1600,9408915964910835785879),(1602,229256563884123),(1604,855784546662473897),(1606,8523364145386782736542),(1607,1040435979809628329),(1610,999917329072120009),(1611,8781505963632006348969),(1612,1153051260939133103),(1613,8523418197381021769911),(1614,8781690634858913095846),(1615,140203236311206),(1616,631419243434582421274960904354),(1619,7010587004609718722710),(1624,8634080632029593223327),(1625,140204712829109),(1627,9408879927317589729454),(1631,140754468380845),(1634,842270998262964375),(1642,102265185853589),(1644,1062978719843868847),(1645,126458065649748),(1646,1148531167496462499),(1647,68311909709049317496742046),(1649,17046683769),(1650,138552223965370),(1653,7010605019008362463400),(1655,228706942173246),(1658,122610245099694),(1660,828762948898160788),(1662,113812272791734),(1666,8707921659766834151599),(1671,8670992119180412764308),(1679,927846539149631651),(1680,8707921672961711890605),(1686,122608030015637),(1687,14130777950603501305881),(1692,8781713157804248031390),(1699,74960116246199239473119380),(1700,106663500767381),(1702,954863182198333499),(1703,1720444883825385559),(1713,113811936993429),(1715,569511057762752311693304676501),(1717,1058450378587398298),(1718,1035927978377003071),(1720,4686036004055584063548),(1721,8634112146777865838632),(1723,140204444180655),(1724,1153051261945897136),(1725,136354877866057),(1728,1144050657008746559),(1729,954862088324022309),(1732,124258908332213),(1733,855786745148760218),(1739,1116991672023973949),(1743,9335110958272690364570),(1748,4827755765672994872631162500858019),(1756,1720444883556876335),(1758,1139540462862434485),(1761,9150512907099087233144),(1762,176480139853883),(1767,25502392397),(1769,1071985918628880557),(1774,12214280245),(1777,8634067138824910356628),(1780,13355938164705535516714),(1783,16912449657),(1787,126456052408487),(1789,38387342839901100647579680),(1796,1603372184301748292),(1798,846777347407716521),(1802,623993415665248845435701117084),(1803,9371999958213174616116),(1814,37782916801080429493280821),(1815,14094370921041806483550),(1816,616563659809334222686961025174),(1820,8781713142958693646504),(1821,1135037410910306460),(1824,128658296864874),(1827,8634076146024299700406),(1829,116560447045689),(1834,14094366441082954178654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2454613 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3142f0809f0969 0x18742514419911e 0x74431c83e307ca 0x7d420c8c53041a) (w 0xdfc007814504b2 0x2db41fe824704ba 0x91e322817b1342 0x128425186d70189)) (q (w 0x156c25a8c351296 0x157c0f343e3801e 0xa14350824701c2 0x268432b82c3012e) (w 0x2c6c43c43e58cb6 0x1e1437d8a59105e 0x5ec302834f0cf6 0x128424f80ab0762))) (q (q (w 0xff619882850cb6 0x1dc44af86c508e1 0x8c41fe850313c6 0x25c1f280030016) (w 0xf964d086570586 0x20d443b85a30ff5 0x1b145e043fd8052 0x12fc43c4419812e)) (q (w 0x12840558a5910ea 0x1dcc4f18503007e 0x10643c287830df6 0x344198809707fa) (w 0xfc1cb85448833 0x14cc0018a4f14ba 0xb0c1fe83e50832 0xa1406886571342)))) (q (q (q (w 0x39521f2c0970662 0x1dcc39b44199c5e 0x8c420c84578f06 0x12045ae80130016) (w 0x191c32583fd0dee 0xcc406889a107ca 0x115c009400b812e 0x99c07743e58902)) (q (w 0x43c20ccb9907fb 0x362c36a834d0116 0x139c22080e5080e 0x1dc438684e51716) (w 0x9441a7850913c6 0x8c41f2867b0cee 0x1204086801302fe 0x196c19884690c96))) (q (q (w 0x946142867f012e 0x181425083fb0945 0x139c0458418869b 0x101c13686d505d2) (w 0x19ec1b082390662 0x22e4f187710e1a 0xd3412f827908a9 0xcc433d834f0cfe)) (q (w 0x2c0bf823104a2 0x1bec32d86c5050a 0x94604b89e30eee 0x6760ce83590549) (w 0xde2142c3c9193d 0x18444b9881108a6 0x131c45142a594be 0x32c452982c087cb))))) (q (q (q (q (w 0x174c180866c87f7 0x185c2f3892d089e 0x101e1ba8373001e 0x22f220ccc6718c9) (w 0x231c2348473096a 0x65c60b4455814a 0x220444986c90222 0x1154467856f1812)) (q (w 0x3c5fa815114be 0xd3c1f68cfd10be 0x35e4496411191aa 0x274a22ac37902a3) (w 0x182c3018c3f074e 0x29422a8cfd0222 0xfb42938c7b0832 0x2a241108217043a))) (q (q (w 0xe9e59a8c4a8223 0x16dc0b984730b8d 0x305c0cb81b702ea 0x231c43683a710ae) (w 0x18646048881014a 0x5ce63d89730c6e 0xb945b583d309c9 0x1ecc2df86db0dba)) (q (w 0x22f4239886d04c6 0x24bc0078c4d0266 0x15bc0a88173016a 0x2edc467891311aa) (w 0x874110811112e6 0x140c1f68a890402 0x224c05288c70636 0x245205acc7b0832)))) (q (q (q (w 0x1104045411184e2 0x139c27282490226 0x16d4147864304ca 0x278c4ce83310506) (w 0x220c53b800a8117 0x5ce4b0885d144e 0x5cc01280a103cd 0x289c44180d110ee)) (q (w 0x29dc44241738ce6 0x199c5da417382e6 0xc7a047c51d011e 0x94a0b9c82f02e6) (w 0x5cc51388830036 0x120421984a0836f 0x79e28185090026 0x5cc42381b70379))) (q (q (w 0x6de13a84c482e7 0x21f2031c06306d5 0xda428e808f02f6 0x2dec0fa800e811f) (w 0x2ed40bd81050632 0x4342b041bd806a 0xed405d805485cb 0xc7e086849f0942)) (q (w 0x20215cc2b91455 0x1dc4382895f0cf6 0x52c1fd40818eee 0x9e430b81fd1406) (w 0x24b41bc41fd86e2 0x134c41c436b925e 0xc421d3c013118e 0xeac33543d3806e)))))) (q (q (q (q (q (w 0xd6e1ad82ae87f7 0x3c1ff87cd00b1 0x1660fa81ef00f6 0x206c01bc0370631) (w 0x1f4172407b84f2 0x1ac1774419821a 0x43403e831e85df 0xc7e3088c7e80fb)) (q (w 0x52080c14b0201 0x149c0f544418246 0x4c62f88c683d7 0x31fc0fa849a8027) (w 0xf440ca4207840e 0x115e13382d488ab 0x182c34984070d15 0x26a40f78a88880f))) (q (q (w 0x11c224cc67108e3 0x222238c3690cca 0x2d241604089811a 0x15e42bb862f01aa) (w 0x23613c8a3b122a 0x189a117c57d045d 0x96c11344bd8396 0xfdc1f983d6844f)) (q (w 0x144604b88dc87af 0x129229ac2311125 0x1bdc1ce853d80d2 0xa3a241c0190906) (w 0xe1a00ec01d003e 0x11d22a1c15506c2 0x3e418b454581a2 0x4fa2a7c57b0b86)))) (q (q (q (w 0x22a09fc3710502 0x1dc44af870d1b06 0x25c443182cf13c6 0x1341d385050b46) (w 0x2684068884d0f3e 0x289c01c813f012e 0x176413e80e08503 0x1154007427d8502)) (q (w 0x195c1b7836d0562 0xa0413c847f069a 0x20ac261884e8563 0xcc400e808b030a) (w 0x257c33f8b410a12 0x268415880030e1a 0x2aa43b887770df6 0x25c13e89710cb6))) (q (q (w 0xc0c054401d874e 0xd3c2e183188117 0x38bc33d86f701f2 0x9e43e980970006) (w 0x2f24341427d8502 0x1dc44af827d0c2a 0x17642f48ac11552 0x9e43e9865b074e)) (q (w 0x248c0ad427d8502 0x118c1f58639185e 0xdbc1b68145001e 0x195c4d08c7d069a) (w 0x191c13c87d3076e 0x25c432d827d0242 0x1fcc328415b8502 0xac6140865718fa))))) (q (q (q (q (w 0x484323815b0f61 0xa044b8865b04fa 0x51422c800e82b7 0xdb42aa83d50607) (w 0x2974216842706de 0x74158849f069a 0x48432382790fa6 0xa044b8865b04fa)) (q (w 0xdb418142b182b6 0x27c718430386de 0xc0c188831303ea 0x10ac39e855507aa) (w 0x2b3415883b50b62 0x9f4090857d02b6 0xa0413c87d312e2 0x306a090c01d0cb6))) (q (q (w 0x142433b825112e2 0x25c0708c850f06 0xa040908539074e 0x7604b801d074e) (w 0x9e43e98b6d01a9 0x1b4c0e0412188fe 0x7600e847482b7 0xde0b880371555)) (q (w 0x46200ec13f0039 0x125406941199c76 0x239a128c503027f 0x3c0548b7b093a) (w 0x4145b1836d0566 0x227c63e8279006a 0x7424081d3009e 0x9f632b82e30502)))) (q (q (q (w 0x2b7425a80030cf5 0x25c1a78d1f0566 0x34c3b8895f18fa 0x120432683a10a06) (w 0x13c13e880304f2 0x195c14082e303a6 0x745138039014a 0x78c2dc8e408563)) (q (w 0x150429f82af0dce 0x3c2fb82290492 0xc6c10e8c951b52 0x13c41608311104a) (w 0x25c01a82f10632 0x38410089a10aca 0x5e40ba882902be 0x140c06987790eb2))) (q (q (w 0x9e4240864d0742 0x74c027827d1006 0x29432b828105c6 0xac400e8a270072) (w 0x140c001813e8493 0x29404b858116f6 0x271a09fca270072 0x120c4168105140a)) (q (w 0x2d6c3f2800304a2 0xdb4007813f01fa 0x29404b8035069e 0x9e414084810c9a) (w 0x289c01c82491342 0x4fe32b82e3003a 0x5d40828577138d 0x1f944d088250582))))))) (q (q (q (q (q (q (w 0x195c171813f0c0a 0xa04240864d0492 0x92600e8a2704f2 0x9245b18c551bc5) (w 0x195c171813f0c0a 0x741408279144e 0x1f4c10a82b4827f 0xa0400e8481027e)) (q (w 0x91c129401d84f2 0xc2598959027f 0x1dc4277895f0cf6 0xc6c018866115ca) (w 0x374c43f81770aea 0xe400e850318aa 0x25c2408b6d011e 0x4fc01f4177814a))) (q (q (w 0xd4052801d0aae 0x15d42408b6d011e 0x277427f840d10fe 0x9741c18ba302ee) (w 0xd4052834f003a 0x1014619408f8902 0x23c12182eb17c6 0x7405280350706)) (q (w 0x109c21284a4811f 0x4fe2e682eb17c6 0x2f8a0bbc6211745 0x85617585d31892) (w 0x8540f783010f49 0x2a40a6813f02ee 0x745b68d890866 0xe209fc2730fa6)))) (q (q (q (w 0x14242724215969e 0x8544b683ef0006 0x19e43c187730e36 0x17dc0bb8375012e) (w 0x1fac18d833d1092 0x191c234810d08fe 0xe41a7801d027e 0x4fe04783a701b2)) (q (w 0x37e086876501bd 0xe41d3850900cd 0xdd418d8097144e 0x17dc2e48177062e) (w 0x5ec047834f003a 0x2d02033c10d10fe 0xc040850913c6 0xdfc1f14081874e))) (q (q (w 0x23c1a780390102 0x974086817b027e 0x243c2e94081803a 0x174a10ac243018a) (w 0x2ec2f680230602 0x854007814d1a1e 0x9740408d9f1512 0x43443f817b003a)) (q (w 0x1a441b4406780ce 0x19e53b8066842b 0x2b34207844f1361 0x173418b8a270102) (w 0x23c0bd887f00ce 0x1ec2033c10d027e 0x43404784030732 0x64c2ea408180ce))))) (q (q (q (q (w 0xc242bd80810bae 0x19e51380670fa6 0x2060fb8031022d 0xe40018d71012d) (w 0x187c05989b0822f 0x23c1a7811719ba 0x11fc0fb857d0032 0x243c2ec831b16da)) (q (w 0x2b3208bc0670fd6 0x1fac08b8451144e 0x23c09f806703ee 0x2cc4d8825c80cf) (w 0x52400e81770852 0x120418587d30afa 0x23e033830d16da 0x45e12e844f1269))) (q (q (w 0x103c5ca84270949 0x2b042e98117027f 0x26c07c814902ee 0x1f4c047810d020a) (w 0x74033830d0616 0x2afc29783a080cf 0x8f403380550c92 0x434250408f80aa)) (q (w 0x23a08bc067152a 0x23e03381171796 0x23c21a84270ba5 0x2d6c20e408f822e) (w 0x19c139817b00d2 0x26c18c4117811e 0x23c08b81778fa6 0xc62047c067152a)))) (q (q (q (w 0x5ea08bc7d3020a 0x23c08b86490a46 0x2922047c067152a 0x113c5bd806d061e) (w 0xd40b08c55001e 0x1a2a01ac1f503de 0x26c1d0406d8d2a 0x19c54a86f70fa6)) (q (w 0x58421884a282c3 0x7bc07c809b00aa 0x19c54a810d0fa6 0x10cc4304161811e) (w 0x2a240b0810d0fa6 0x23c0338a9503de 0x4bc02a84310946 0x2a54086808f03de))) (q (q (w 0x64e03381610626 0x57422c8153001d 0xd40fa88fd0aaa 0x2fb421581610b9a) (w 0x12846a480bb093e 0x1f401f83d5021a 0x64c3e9808f03de 0x2a5437b8575003a)) (q (w 0x1f45f68acd00ce 0xc4c0c982e5093e 0x4343e986f702c2 0x19c54a808f03de) (w 0x10d421385ce807f 0x127a0b0c49f0f62 0x155422c4193872e 0x64c32886950c62)))))) (q (q (q (q (q (w 0x4343248a8b025a 0x5ec0338a95006a 0x64e04785c5007e 0x155422c86310ca1) (w 0x19c54a803500da 0x303a121c08f0b8a 0x2a2404b80390006 0x114c252868f0a06)) (q (w 0x740b98243072e 0x7bc0338a95021a 0x176401f817b011e 0x15540a941938326) (w 0x19442508695024e 0x1a542aa42438146 0x4a4051865102a6 0x15741d980550486))) (q (q (w 0xd40f7810d003a 0x5ec3248067152a 0x3c2e2803f061e 0x90e04781f50326) (w 0x2a5401a810d02c1 0xe5c047864900ce 0x91e01f817b0486 0x129409380a302a5)) (q (w 0x23f423885ed0aaa 0x3c1218397048e 0x7d4086801d0326 0x19240338a95006a) (w 0xfc187830502f6 0x49c2524193811e 0x1b42aa81530252 0x102402a800f0146)))) (q (q (q (w 0x64c2e788e90806 0x7d40f7810d003a 0x19240338a95006a 0x23c01f830f02f6) (w 0x100c3d6805480db 0xa2a0c9c5cf11d2 0xe5c2c64243886a 0x1543d682478762)) (q (w 0x5ec03681930486 0x23c0f7803f0c92 0x19c00e8a95021a 0x13c5e58218807f) (w 0x170410683151582 0x1b623f803f00ce 0x3484482839f00ad 0xc4418a864902f6))) (q (q (w 0x45c297405783de 0x7bc0298b6d060e 0x11fc03680570682 0x2414297408f80ce) (w 0x14c0478b6302f6 0x1b402b834103de 0x348202bc06708fe 0x23e324817b0732)) (q (w 0x15c24f8a7902ee 0x11fc5b6806703de 0x100c530405780da 0x45e04d87d30af6) (w 0x5de3e9827300d1 0x11fc02b80550eca 0x5ec516887e8327 0x1d9408b8193041b))))) (q (q (q (q (w 0xfc033805700aa 0x15e036847f16da 0x11fc3d68051048d 0x14407c820c80a3) (w 0x7423f8b6d00ae 0x372028c03f00ce 0x194202bc051003a 0x512036c6210d02)) (q (w 0x1b6036855502a6 0x144250812900ae 0x8342bd85d5006a 0x15e5b68067007e) (w 0xe642e58bcb0949 0x19c01f820d00ae 0x6f4051806c80af 0x7402b812d024e))) (q (q (w 0x8342bd8b6d00a2 0x241202bc067007e 0x15c0bb4035806a 0x1b6033803f041a) (w 0x128c1d9808f00a9 0x8343e9805700da 0x1a202bc067007e 0x1282034c4a50256)) (q (w 0x1a41d980550256 0x170418a82250062 0x8343e9827300ae 0x51202bc03f00ce) (w 0x2b0401f805701ea 0x13a45ee867680d3 0x14bc10a809715d2 0x14401f85f70a06)))) (q (q (q (w 0x9cc072853d074e 0x100c1f78b6d006a 0x15ec03485d50732 0xd602b87d3061e) (w 0xe6401a8bcb16b1 0x15ec18780690baa 0xd602b80670fa6 0x15c01a80ff0289)) (q (w 0x46201ac03f16da 0x15e6b58aa30246 0x2e540408295094d 0x2a8c091801500e6) (w 0x4346b5848112da 0x48c5608067006a 0xd40868aa31ad6 0x434240805700ce))) (q (q (w 0x1e0a00ac067006a 0x25b425583ef16d2 0x8542f6809716ba 0x35ac09180e5002a) (w 0x1204009810d1546 0x17dc028803508d2 0x4e00e8067007e 0x30a00ac6490a9d)) (q (w 0x218c330831b12c2 0x1b143c1877313c6 0x740b980970b46 0x344009804d0a0a) (w 0x22a201aca270072 0x4c01a803f95fe 0xd6513803901a2 0x289c01c80d1007d)))))))) (q (q (q (q (q (q (q (w 0x4e01a86750026 0x7d45c4806f0749 0xfbc2b840358aea 0x19d401f40518bb2) (w 0xfc5e18096807f 0xe9c00e81730bb6 0xfe00988af009a 0x18f422981c70b31)) (q (w 0x2594105821f16a2 0x18445bf86951aee 0x151401f847480af 0x1b6c2b4883c807f) (w 0x198a033c4730986 0x1424033883701c6 0x19e13080e1074e 0x5b45a08705010e))) (q (q (w 0xe9c0708aa90eee 0x4c00e81730072 0x2f0c53b84fc80d3 0x9842878b4d16fa) (w 0x289c01c83a701c2 0x1b6009801d02e6 0x165c1dd80670959 0x1b423986db0aca)) (q (w 0x1ddc21f800304c2 0x3845548069032e 0x289c01c8013074e 0x9c5a0801d02e6) (w 0x7401240678026 0x19640624025807e 0x27c06f898714f2 0x1924058802701e6)))) (q (q (q (w 0x5f410d89510c8a 0x289c0338057004a 0x258401f8013003a 0x6e00d8038804b) (w 0x74129402781b2 0x11da012c027004a 0x4c0b9855f1c2e 0x9400e809708fe)) (q (w 0x25c0708bc2804f 0x5cc51386750072 0x1341d38013003a 0x9433a800a807f) (w 0x13fa005ca270072 0xe9c28183ef1602 0x1dc01389b50f0e 0x5b44358e17012e))) (q (q (w 0x740b989610cea 0xe4070847f14e6 0x9401f8013144e 0x6fc35e400b8016) (w 0x1ab41d5883b0b0a 0x1e143c581670e9e 0x35b44da86790a06 0x25c0058a7310a6)) (q (w 0x384012801d0cea 0x289c01c803f0026 0x47c0b18188804f 0x197c28c85b90b0a) (w 0x1d3c3b987570756 0x1e0c20d81670022 0x1e1c3c885030f0a 0x168472089b50cf2))))) (q (q (q (q (w 0x2c539817306ba 0x9400e8675012e 0xe401f801301c2 0x35ca008c027144e) (w 0x25c01280110b42 0x9e00580130cea 0x3944ff80c90d81 0x3143c485170a2a)) (q (w 0x14cc67a86c5181e 0x74c72382010676 0x20ec5e18159074e 0x18042ff8273138e) (w 0x9c466811d1ada 0x9400e81730022 0x38433a80970016 0xfc0098a270072))) (q (q (w 0x940d088b88017 0x9e2cf80118016 0x57c00f85a10311 0xeac1d881b10b0a) (w 0xccc3a78481093e 0x145428b83a70662 0x2f0c6b887850a06 0xd744d789c3181e)) (q (w 0x5cc0138a77012e 0x440128a73003a 0xe4001801301c2 0x2d0200fc00b144e) (w 0xd746b889610662 0x4c070801d02e6 0x2c51380390006 0x9c53b8510804f)))) (q (q (q (w 0x7e00f80278c9e 0x4400f80271445 0x151466d40118016 0x218a00fc011004a) (w 0x5cc50485051c5a 0x2c026846b003a 0x141451f401d8072 0x7404b87af10b6)) (q (w 0x7c026800b14e6 0x3840088025115e 0x151451380130072 0x460b586d08017) (w 0x2ddc58b8aed0ca9 0x2c118817304d2 0x7601687828027 0x144a00dca270035))) (q (q (w 0x34400582311a9a 0x141c274401f8072 0xa4c44840258842 0x4e1b18012804f) (w 0x4a01fc01b1501 0x25c0058b330f72 0xfe01f86568027 0x2a7c1e083d91299)) (q (w 0xf341f4404d84ea 0xe9c29c86071286 0x8c40b982690f72 0x2c59980970072) (w 0x29240f386e280af 0x2ccc425877300ae 0x289c53b8039012e 0x5cc3dc804d04d2)))))) (q (q (q (q (q (w 0x2c118847f12e2 0xfe01f89610036 0xe453b80030025 0x258401f8a270027) (w 0x392a01fc9710036 0x289c01c801f01a2 0x6c01f802912e2 0x289c53b8056803f)) (q (w 0x25c44b084d70036 0x9a45ff884a807f 0xb8c0b98b330026 0xe432b80e10586) (w 0x289c240809712c2 0x2c11880a50052 0xe9a009c01f0036 0xe9a009c013007e))) (q (q (w 0x744fd401b814a 0x2c11880031682 0x289c01c86a10026 0xe4d080970016) (w 0xb41ab87131431 0x8c4009800310c6 0x289c01c80d10016 0x8c4009817f012e)) (q (w 0x92001ca770016 0x338c288400b864e 0x236c1688c788027 0x76001883f10da) (w 0xbb200fc2d31831 0xe740b7819101aa 0x11fc251829b053e 0x3a41eb40298006)))) (q (q (q (w 0x1ecc44988d501da 0xc4d940398006 0xdb464b403f91a2 0x1642e7405783ea) (w 0x5ec21e40598ba2 0x1a613383d680cf 0x1b618884410631 0x13c37f4073998a)) (q (w 0x18e203bc95703f6 0x40418f40818896 0x29402780878212 0x13e1b8897704f2) (w 0x7ec1888123010d 0x25dc4ab80a7009e 0x2bd413c8371014a 0x33ac31c404f8006))) (q (q (w 0x31fc62c844b010f 0x6cc2bb858f0c5e 0xb04027864d02ea 0x2d2a027c27906e2) (w 0xc4463f8e3b0936 0xb040d98abd0c22 0x2de413c8371057a 0x18a42a4408f809e)) (q (w 0x1b418c814b18fe 0x294027808f02e2 0x13e13c83710582 0x1d64119813900c5) (w 0x24e40ac877910e6 0x233c570883f0cbe 0x19cc46d88d517d6 0x365c00180a5074e))))) (q (q (q (q (w 0x3c099803f020e 0xa8c63f85f70c2e 0xb040d382c305e2 0x9e41b882bd05c2) (w 0x2af470a403f8006 0x2042ab406396f2 0xfc658849b03fa 0xb040cf8063038e)) (q (w 0x9e41b882bd05c2 0x1dc1e9403f809e 0x185c66f404f92ae 0x5e40b5814700c7) (w 0x9e4052803700e6 0x1b61b884af18fe 0xc46d893911a9 0x18c06b849118be))) (q (q (w 0x5e40ec816b0636 0x9e4052803700e6 0xdc42578c7f0bee 0xdc0368996806f) (w 0x13c03981790c9a 0x9e40528371007e 0x9143068c7e806f 0x29403a837100f6)) (q (w 0x13343e4403f806e 0x132c4e888b108b6 0x20fc5708c850e92 0x14cc1d388db17d6) (w 0xfc06a824518fe 0x1d41b8807b03e2 0x41c0018037014a 0x9040f8803f1942)))) (q (q (q (w 0xdc413c80a500f6 0x42201fc03700ea 0xc4418c83df0246 0xb040d48241035e) (w 0x29401b8071007e 0xea201bc37104f2 0x74449403f8762 0xe9c3478c7f069e)) (q (w 0x1982027c003014a 0xc052877315c2 0x95416a86f080c7 0x11e43ba818100db) (w 0xe34107841709ca 0x27c429983530506 0x741688159146e 0x1ecc1d3883f009e))) (q (q (w 0x1bec03187490e26 0x19843b8870d0eee 0x236c6cb80a515c2 0x21b413186930c16) (w 0x2b84272401d8006 0x22f4239844711b6 0x13e00180a5074e 0x2202039c0030a99)) (q (w 0x1de00182cd0eda 0x1464a08051045d 0x19c0bd8b290151 0xf0c34780ff029e) (w 0x164c0d5888718b2 0x19e086817d1382 0x24345842703f1 0x182c65f866d17ae))))))) (q (q (q (q (q (q (w 0x1ee2f38693080e 0x30fc2bd89d318ad 0xd2410e821702a2 0x101c30580a5025e) (w 0x1a4c586807b0bce 0x1e3203dc5e71216 0x19c47040818006 0xc45e84bf1146)) (q (w 0x23e00187c280cf 0x31fc103805b0935 0x126c3428ab080b7 0x250400a85d6812f) (w 0xc5c07284eb07de 0x22c41e283e48147 0x170c2e284c508b2 0x1a3c44380a303ee))) (q (q (w 0x9844368be3012e 0xe4c318805b1102 0x182c5be825f0102 0x1c3457085e91582) (w 0xe9c2ec8aa90ee2 0xc03d88db014a 0x56417484448147 0x20340038181030e)) (q (w 0x1e4368c090556 0x190c3d9831b17c6 0x220423c847b08da 0x365c00340a78006) (w 0x11ec23686430f66 0x1e001888108f2 0x9cc2ac80150c99 0x22f402d80a7000e)))) (q (q (q (w 0x2941d3846908e6 0x3a00ac003021e 0x24a401ac035137a 0x28c2b388cf0aca) (w 0x1bec3be86ad002a 0xe9c2ec8aa90eee 0x17a446d80a515c2 0xc305807b1582)) (q (w 0x9cc26288e0814f 0x2b84223805100ce 0xe9c305807b11b6 0x233c0538003014a) (w 0x5405185650ace 0x1ddc3be86fb0d5a 0xe9c46d8aa915c2 0x176403d860b014a))) (q (q (w 0xc56085eb0bd2 0xd2028c79d002b 0x58456240358aea 0x175c1cf839907ce) (w 0x7cc34781f50166 0x1ec0528887001e 0xee2033c60b1252 0x28e56283c50912)) (q (w 0x15440518c950f91 0xc62051c0031252 0x7d4324857b01f2 0x221c0078067152a) (w 0xe4c02d86310146 0x182c00a80511252 0x104200ac5e91582 0x1df42ce852b0d5a))))) (q (q (q (q (w 0xc41f5865d038a 0x2a41d084b10a06 0x17643d880bb126e 0x170c2bd86490c8e) (w 0xd92018c57d036a 0x4941d040518006 0x93402880bb0062 0x15ec2be80a50d1e)) (q (w 0x1d3c70440318b86 0x1974582877703a2 0x128c28183ab07c2 0x30d449983650742) (w 0x206434284b50966 0x191c2b285d90062 0x224a018c003001e 0x1df435680310ec6))) (q (q (w 0x2941d385d91552 0x325c57a40318006 0x1ec305803106ee 0x170c00a85e91582) (w 0xc00786310c66 0xc6001807b13be 0x16e60985530969 0x1a3c67e80d50969)) (q (w 0x15ec02d80310aa2 0x182c00a86470afa 0x224c63c883e8063 0x41c02dc00311b6) (w 0x2941d3806780ee 0xd3c156807b002a 0xc630580310d16 0x1c4c4498b9b1101)))) (q (q (q (w 0x2d1c5fe8c8509a6 0xc05283a700ce 0x28e2ce883a80cf 0x74138880706c9) (w 0xab401881071126 0x1ec2ec801500ce 0xeba018c08f0006 0xc4037874d12ba)) (q (w 0x5605285eb002a 0x1d344ae80530f6d 0x182c2ba85d1014a 0x164a018c01509e6) (w 0x72413d4067854e 0x5ec3a28423010e 0xf0c4438b95185e 0x2944e089b90b26))) (q (q (w 0x2e2430584f30aea 0x3ba037c0150062 0x1bc033408782b6 0x54305857509e6) (w 0x19c494803480cf 0xc630580a50062 0x215c41f82db00b5 0xe9c1a78b050006)) (q (w 0x1a3c018807b014a 0x12ca01ac49b0c16 0x5401a822f0916 0x164201ac60b0936) (w 0x11242e986390426 0x16e00a860b089a 0x182c00a88210b9d 0x14c2118e3880cf)))))) (q (q (q (q (q (w 0x540528067185e 0xd402d800f029a 0xd6305849b0d1e 0x15ec20784230c71) (w 0xdcc66c823f1a0a 0x1d400a860b014a 0x1424547405b806a 0xc05283a700f6)) (q (w 0x27445dd876680cf 0x1dec3be874b0d5a 0x215c41f86e30642 0x5458288db1126) (w 0xc4347853300ce 0xc02d860b00f6 0x2c1433088da80cf 0x141427486dd0ef6))) (q (q (w 0x2e84072809b027e 0xc6c324857b07de 0x7d44d485d10ba6 0x16c347853300ce) (w 0x1d403881f31a72 0x182c05283a7006a 0xc018801500f6 0xfbc26084e8806b)) (q (w 0xc6c2e980e50cc2 0x126c04b81f51742 0x1f2202dc0a5074e 0x245a033c0030b4a) (w 0xc2cf88a3078a 0x221c24588cf00ce 0x16c018822f0d1e 0x294570839304e6)))) (q (q (q (w 0x182c03d801511b6 0xc46bd405b8006 0x2f8c09840678006 0x352404f83ff00aa) (w 0x12ec29484590106 0xf1464a84630912 0x31fc44380671146 0x122c02d85330d1e)) (q (w 0x2941178929162a 0xd400a807b0c16 0x9c14d40158006 0x220417082710dc2) (w 0x10645cd83bf188a 0x14423f8559107e 0x224c371877d0d5a 0x9e00188db15c2))) (q (q (w 0xaf414d81490215 0x1f4c06a84330152 0x156405282e104e2 0x131c458876308fe) (w 0x1df435680271146 0xd400a88930dc6 0x29403d88db15c2 0x15c24d40158006)) (q (w 0x9e01a860b18fe 0x1c17481570889 0x202436d8181030e 0x1ecc4408c0904c2) (w 0x1bec43688cf0ace 0xc6cb86610eee 0x9c00e8892800f 0x18c3898007055a))))) (q (q (q (q (w 0x236c57080151b2e 0xc403d80a5074e 0x41c00180350372 0x27a2003c08f0062) (w 0x8e413540158006 0xc467401d911a 0xc6001883e804f 0x22c201ac00310d9)) (q (w 0xc45e405b8006 0x19e00188a280c7 0x1a62037c00311b5 0xc440407b8006) (w 0x25e00188d48107 0x215a04fc0030f65 0xc17640a58006 0x2ce00187c8814f))) (q (q (w 0x318a061c0031039 0xc6cb40d18006 0x37e0018d8081b3 0x2faa071c0031b85) (w 0xc04c40ef8006 0x3d60018afc8133 0xf2065c0030195 0xc078403d8006)) (q (w 0x3e60018d4681e3 0x13da07fc00308b9 0xc21d41018006 0x43e00184468217) (w 0xbba05ac0030169 0xc4bf41178006 0x46605f84a08007 0x6bc2bb80d50581)))) (q (q (q (w 0x75a08ec6490af2 0x20444cc83a30c92 0x4a628083a6824f 0x183a096cc150069) (w 0x121408641318af2 0x51e13f81ea827f 0x1ba0a4c5251309 0x184c38541519bde)) (q (w 0x58613c881a82b7 0x24a0b5c5771939 0x14c5e9409384fe 0xce05e803280a7) (w 0x6620b8c2b70571 0x18b459141738592 0x5de165853082eb 0xe9a000c0010235))) (q (q (w 0x121c1d3411b8902 0x62620283a682ff 0xe9a0c9c40d074d 0x102c1d341998a8e) (w 0x6a62a583a68343 0xe9a0d5c401074d 0x40c1d341af8a3a 0x3f607e83a68207)) (q (w 0xe9a07bc0f7074d 0x146c1d341b18a3e 0x41608283a68367 0xe9a0dac4fb074d) (w 0x13fc1d341bd89f2 0x71626b8554837f 0x104a0e3c4d70829 0x135c08441c989ae))))))))) (q (q (q (q (q (q (q (q (w 0x5e26b80168213 0x14ba0e8c4d70ab5 0xacc0b841d389ae 0x75e34982a482e3) (w 0x202cc22f00b1 0xb8414e400184ca 0x7ae0d3845483cf 0x1fa0cac1a50329)) (q (w 0xa8402a85f5068e 0x1fe170878f0096 0x6962bc81ad09c1 0x12c03f85f119c9) (w 0x3c31f829b06da 0x5c40a6857701e6 0x69415f82bb18ba 0xf2c007404b84e2))) (q (q (w 0x126c06b80d50966 0x309407d800e80ff 0x3ee11b8ab70d1e 0xde4311823703a9) (w 0x14d41378038834b 0x6b62d080a48073 0x24220eac49300a1 0x75402d89db016a)) (q (w 0x75607785d90d26 0x6ec0f08479064d 0x1c2438d82f716a6 0x1e0c02141bb84c6) (w 0x6ee1ab81bb03e3 0x14d20f9c3d103a1 0x301a0fac51103e2 0xbdc5a985af09b6)))) (q (q (q (w 0x98c0dd81f50e12 0x17742b4809f006a 0x144429a83570bbe 0xeb41de83948377) (w 0x3ac19382e9055e 0xbe42d981df03c2 0x11c0e5856905ee 0x70a0fac5dd0bbe)) (q (w 0x16b427480eb01d2 0x2a0fbc5ff0c02 0x16f427281e108f2 0x190c27182fe83f3) (w 0x139c01c8c0683f7 0x13b432182fe8073 0x142c0e582af01d6 0x18042d785ad03ee))) (q (q (w 0x1c6c38485390bfe 0x19c0e3843683ef 0x6ec0fa84390012 0x3ac17a82f3055e) (w 0x9433881cb071e 0x784281850b0016 0x17642de81f903be 0x1c2417880ef0ad2)) (q (w 0x19f43c287570e36 0x25c2ee85df03ee 0x14441ab8539013e 0xc6c17d400b83aa) (w 0xe428184dd0ce2 0x7dc00585b303f6 0x27c2ec87090e36 0x25c2ef85dd0ad2))))) (q (q (q (q (w 0xd5c178853901de 0x14440f881d50a22 0x1ce4272400b83aa 0x11c15782e90a86) (w 0x14e400081370396 0xb3c09380a48003 0xe601a82c31bba 0x19c426885030651)) (q (w 0x40e58ad10636 0x27c01a8039026e 0x5f405940018a72 0x14c239879b00c6) (w 0xaa42818a8909ca 0x1c6c3a586ad0002 0x1e0c3c4878b0df6 0x16c2ec867b0f0a))) (q (q (w 0x607285110a72 0x18c0af811d12ad 0x11a423982e91476 0x212093c279013e) (w 0x1d0c37d86ad142a 0x44c09384e50e7e 0x7042858157065e 0x9b401a80390dda)) (q (w 0xd8406f893f064a 0x27c0728001069e 0x14d429c85df0bba 0x17dc077805b0016) (w 0x144430080030bfe 0x604b85ad03aa 0x158c1aa83db0165 0x13a438d87490f06)))) (q (q (q (w 0xc940e0850b02ae 0x180429c809f06c2 0x33ba089c5ad0a22 0x150a093c5390e36) (w 0xc6c01c82af0d5a 0x19c415481cb0f16 0x13a4281850b0cf6 0x16b40008113024e)) (q (w 0x17dc2ff80030c02 0x177c2ee809f0bb2 0x7542888539012e 0x3bc02d800b0a6a) (w 0x19f401c87188003 0x4cc1b081550ed6 0xaa40e5831b055e 0x27c281850b0ce2))) (q (q (w 0xf742b140398a72 0x19f43c4874b0652 0x72c157836102aa 0x176401c8539013e) (w 0x12d40f984b68227 0x31c234847300c6 0x4cc073814109ce 0x1182093c5110a72)) (q (w 0x49c11d873107ba 0x1e2c38d874b0ac6 0x14e433e87830f12 0x262a093c1570a22) (w 0x144403184bf08c2 0x28ec64d80b28267 0x8ec398813308fe 0x55c093836101be)))))) (q (q (q (q (q (w 0x17742ec80390226 0x144429c80970bbe 0x3bc005853503aa 0xe2416782548073) (w 0xabc1b081550a86 0x72c18d80350dea 0x142c33882a903ca 0x2602089c09f0a06)) (q (w 0xfdc239802f02ca 0x50427484e7018e 0x1c84135836101ce 0x167c25e84610e56) (w 0x1d443c5809f1316 0x2a943c1871b0f0a 0x5540e1402f8a72 0x31c4df412782ae))) (q (q (w 0xbc1a780e30282 0x11a4033878b04f2 0x39c273847300c6 0x12f4230872b04d6) (w 0x27c093898b0b3e 0x14e455287830e36 0x5040648082805f 0x11cc26a802f06c2)) (q (w 0x9ac39380e709ce 0x12f4230872b0e5e 0x44c093898b0b3e 0x1e0c3c5871b0d5a) (w 0x176401c8027154a 0x25c2ef85dd013e 0x754288853901de 0x402d800b0a6a)))) (q (q (q (w 0x5ec1e0803e805f 0xd0c0e483170c92 0x3940ec80630292 0x13a42de846908e6) (w 0x1c6c3ab806709ca 0x19dc4c5878308be 0x25c1fa84390a72 0x11ec0ab80868073)) (q (w 0x27c27284e90072 0x1c6c1fa805f0a6a 0x25c29c86770f06 0xa1c05b828c8073) (w 0x78c002826502c6 0xc6c01a86cb0dd6 0x19c4154821103ca 0x16f401c85030a16))) (q (q (w 0x1e143c186fb0eae 0x176401783f50cee 0x177c2ee8569013e 0x7542888539012e) (w 0x3bc02d800b0a6a 0xff436d40058002 0x16f40ee82e9004a 0x1a436d402f80ba)) (q (w 0x15a401784d9161e 0x11c01a86d90a16 0x140c28582a90422 0x1e1429a8097013e) (w 0x19f43c187570e36 0xbe288853906be 0x12dc06a839d07cd 0x8b201cc47f1476))))) (q (q (q (q (w 0xe1c1c581150cde 0xe401fc08300ee 0xf141a18671028e 0x13440478149097a) (w 0x5644e8845b0166 0x16c0188061013e 0x1d2c3c287050a6a 0x1c6c3c586ad0f12)) (q (w 0x14e41af867d0f06 0x32c425a40398a22 0x19c40a3803f01ae 0x12f423f81490686) (w 0x274405984d1011e 0xe4007803102b2 0x1c6c3a586ad005e 0x1e0c3c4878b0e0a))) (q (q (w 0x1841af867d0f0a 0x14d400080050452 0x27c2ec85390016 0x75428885df0bba) (w 0x6077805b012e 0x6d42128b5b094d 0x257c33d85330216 0x46c2888ad10e22)) (q (w 0x2ba002c035035e 0x4742bb8199020a 0x2e51d808d0af2 0x2c017c59f004d) (w 0x2e08d814900ce 0x12942de8b5b1535 0x1d5c21b83b507de 0x353c2cf878300ce)))) (q (q (q (w 0x25c2b480270006 0x255c30681b48073 0x28ec2bc8577020a 0x46c00580630072) (w 0xd3c06f8279035e 0x295a002c511000a 0x2e01a808302da 0xaa41a180050061)) (q (w 0x160d786710636 0xe60d7811b0941 0x2cf45388d630369 0x6f469681be807f) (w 0x2d6c1e782c4808f 0xfc24f405d8976 0x46c01c803f808e 0x46c01f4039835e))) (q (q (w 0x6bc002803f8942 0x7542ec80010236 0x600a80ef00b6 0x3a002c5a700cd) (w 0x35202fc1a90332 0x35c12582d702d6 0x323c4b181a7120e 0x1a62d0802680c3)) (q (w 0x46038801100f1 0x1e64468443055d 0x20a043c1ad004d 0x2361308535006e) (w 0x359a057c1a501f5 0x30fa05bc0bd022e 0x62402a40e78bee 0x11ba077c5cf047a))))))) (q (q (q (q (q (q (w 0x294207dcabb0a2e 0x15ec2e741138af2 0x2a3408241158326 0x1f9a08ac0fd022a) (w 0x45e324857d0af6 0x4ce13a8c7700d5 0x125a0a0c1a10379 0x4ac33841558762)) (q (w 0x4ae02a8a890942 0x291c65b86250e75 0x6661ac835a82cb 0x12820ddc53b055d) (w 0x33e414d82211512 0x70e23f82710586 0x7340a6823f0701 0x71e0cf813d057e))) (q (q (w 0xba0e4c59f0185 0x28c41c0402f92c6 0xbc06b81c90576 0xb6c05282710586) (w 0x3832017c0770062 0x4408441c9868a 0xa64011813316ae 0xbc19f86970f7a)) (q (w 0xb6c05281c91512 0x70c05f80310076 0x1dc03382710586 0x2fc47f401188fe) (w 0xb0c14d80238ce2 0x1aa017c07704e2 0xa5c02381c70356 0x68c02f404784e2)))) (q (q (q (w 0xecc06a81bd057e 0x11c252856b0b62 0xec017833f0012 0x11fc03b82710586) (w 0xb6c018402f835e 0x44017803b814a 0x36a008c46700c6 0xbe23f810d033e)) (q (w 0x22008ccb30021 0x11e14d84a5076a 0x15406dc149011d 0x9c40178047017e) (w 0x1dc00881c91512 0xb72008c03b0586 0xa6405f80550322 0x9c416180090536))) (q (q (w 0x28a01dc01100ee 0x1e6c0b8404785be 0x11c1388a930b16 0xec292802f0942) (w 0xb0c03b801105ba 0x19c408c88fe8023 0xc40ac83870636 0xee3c586ad08fe)) (q (w 0x14cc33d80110102 0x1292023c08306ba 0x252c4a885b100ba 0x2ef408581b5004e) (w 0x25c01d867b17e6 0x4423f808306ba 0x148201dc081008e 0x16840ec80a50322))))) (q (q (q (q (w 0x401380031bd2 0xa2023c345012e 0x5f402680298f36 0x93c059804712a2) (w 0x4401881590716 0x2a241a283ed06ba 0x1e2c35687830eae 0x20c01d81af17e6)) (q (w 0xa44a8403b8102 0xec65985108053 0x3940c481be8077 0x1c244af82f917e6) (w 0xc6c11a87130e22 0x36f433880f10a6a 0x130c031847f0552 0x27407c40478106))) (q (q (w 0x2a241398b1501a2 0x179c1e387290cd2 0x11ec0cd806c80bb 0x123c0c5822d02e6) (w 0x9c02e80f10196 0x1ab41c580b30142 0x1e143c1878b0e0a 0x2a245f985390402)) (q (w 0x5640318047035e 0x27c00880310986 0x144401d85e70106 0x29a01dccb301be) (w 0x2f22023c29b031a 0x2fc25384a10736 0xe2036c67111fe 0x8d4388895f0086)))) (q (q (q (w 0x1b418d833f0a6a 0x32cc28880310022 0x10e53c808e8073 0x1b633888ff017e) (w 0xd5c11a813500c5 0xcfc00485350292 0x144401c806d0636 0xe601880111966)) (q (w 0x14034802902f9 0x2a241a28e0d014a 0x23c01d82710072 0x38340888086800b) (w 0x179c3388a89027e 0x3712014c03b000a 0xc42d882350216 0x11fc3e98433094a))) (q (q (w 0xc201cc51104e2 0x26543c586ad046a 0x14441ab803900c6 0x265201cccb30a6a) (w 0xc6c28883571a5e 0x524031833f0a6a 0xe465980090062 0xa418d833f0cd2)) (q (w 0x4401d80050e52 0xa7c0c880f8800b 0x3a008c29f031e 0x2a2c61f840903d2) (w 0x54a014c57b028a 0x17406e837d002e 0x2a24293802902ba 0x19c200bc1af038a)))))) (q (q (q (q (q (w 0x2b0c527402991fe 0xf042668463001e 0x51c04e84f500d6 0x2fc0a4805504e6) (w 0x1e6c0be403987da 0x30d40e884b88077 0x7fc1e0807500e2 0x73c148850d00d6)) (q (w 0x64412d82271bee 0x2fc02a847f160a 0x52400280390076 0x23c01181af07da) (w 0xec58240238166 0x52402a80231c1a 0x1405980bf011e 0x6fc59e81b48047))) (q (q (w 0x4340238c6c8073 0x2c12023c4a10c96 0x88c024816f0b2a 0x9c414f829b05c2) (w 0xa448d85f3008e 0xa601180050ce2 0x2a41e2814b03a1 0x63c06a894d096a)) (q (w 0xec413a829f0022 0x2a24196808f0946 0x2cc0118029035e 0xec08340239966) (w 0x1ac0598005002e 0x1b43948665078e 0x5a014ccb30046 0x4413a804d1966)))) (q (q (q (w 0x1b454480b30052 0x383458240118046 0x9c419689151512 0x1403680230022) (w 0x4608d803e800b 0x2ca00bc79b0c99 0x16002800901b6 0xe2004cb5b0369)) (q (w 0x16c40df402396b6 0x40c0a24029894a 0x6240df8039822a 0xd43d580308077) (w 0xb44018403f8a6a 0x19c401d8342808f 0x1282024c1af0bce 0x2542011c1670046))) (q (q (w 0x252c4f7404d84ae 0x291c2bc8649029e 0x1342ba817512a2 0xd0c08381750af2) (w 0x136059879d0292 0x8e00281af0045 0x20c0138c9b1475 0x1e1a02ec6c5154a)) (q (w 0x9c001819b07ae 0x824063847b12a2 0x9843cb875f12ea 0x5b406f8083026e) (w 0x25c0008035013e 0x51c44540698a72 0xf1425084a3129a 0x76418b816116b6))))) (q (q (q (q (w 0x28ec64d80030b72 0x1d5c356806904f2 0x1e0c3c586fb0e0a 0x8c29c805d0f0a) (w 0x14000809701ea 0x23c0a48343009a 0x17dc24c40238166 0x17633d8677069e)) (q (w 0xba437886b50061 0x25d40ce85a10336 0x37c04182610ebe 0x14e401a809f02da) (w 0x264a034c2010ace 0x1ab403481610242 0x1743c2878b0e0a 0x179c013812b03de))) (q (q (w 0x8c02485390142 0x13404781490686 0x8e00980b3000a 0x8c23f8c5f0101) (w 0x1260c981548047 0x22026c915017a 0x260d784a1000a 0x2dbc2588ca7016d)) (q (w 0xd3c3448041009a 0x1284008867b1286 0x14cc0d781670762 0x284434404180be) (w 0x292c418404d8b3a 0x8c00884d3009a 0x7c05580b3035e 0x1043c286fb000a)))) (q (q (q (w 0x1e740d784a10046 0x164a004c0090166 0x17dc37e83c91936 0x14e433b8943124e) (w 0x2cc011879d0012 0xb1c2b982048083 0x8ac23e86c70dca 0xa2417b816301da)) (q (w 0xc744f58b53070a 0x134c418826306ae 0x1bec38486ad12aa 0x1043c287830f16) (w 0x24096801f0926 0xc2004c0050046 0xc741ab80631636 0x2401a80230a6a))) (q (q (w 0x7b40734041800a 0x14b407b8a4d0afa 0x6d40728cd50136 0xec425080110292) (w 0xc2008c1af02ce 0x19ec3c286fb0dd2 0x128405580110a66 0x8c29a8357035e)) (q (w 0x1040028009006a 0x2bac01840118166 0x14e433d878b0d5a 0xd429a83570022) (w 0x2601180050012 0x2408d8c5f007d 0x260098023000a 0xfc413b401198d2)))))))) (q (q (q (q (q (w 0x44349897314be 0x112c04840138012 0xdac0eb897306f2 0x4e00980090d26) (w 0x1a3c1e78c810975 0x2bc11b81a5017a 0x127c1f68c988047 0xa140b583b70182)) (q (w 0x12341bd8a871032 0x25cc30889db1322 0x2423f80230d26 0x160098011000a) (w 0x41a008c1570d0d 0x9642174005800a 0x242453780428027 0x2434989db016a))) (q (q (w 0x99422b4005800a 0xe2c03283868013 0xfe06f86788047 0x6ea019c0330aad) (w 0x1402840418a6e 0x10e553817a800b 0x3a024c11b0091 0x1360a081b50206)) (q (w 0x13200bc47f002d 0x9202ec17f00be 0xb9c16c83d70082 0x19a012c47908f6) (w 0x16842d3802702fa 0x3f456080388083 0x14131808c8073 0x11e023803480cb)))) (q (q (q (w 0x54200ac01500b5 0x140c0b4405b800a 0x5f44a880d301e6 0x2c2c2e740698142) (w 0x74c5bc863880db 0x1dac0e8843108c6 0x2c407983a10946 0x2840ba8a4712a2)) (q (w 0x27d2038c00508fe 0x96460189870d5a 0x14cc4a5877d049e 0x3843248c9b0162) (w 0x254403480710662 0x2840ba8131148e 0x14402d80b30f3a 0x1d66718ab5182a))) (q (q (w 0x17a046c62f1919 0xf244a880b1032a 0x2b2048c17d148e 0x176407085750c12) (w 0x27661489568137 0x6a41b7814302a5 0x28e13c810301ae 0x6d405d8a030151)) (q (w 0x3bc02c822f0362 0x18242ba811b02b6 0x2443ce40498092 0x3a02cc0510166) (w 0x28c3b581eb0026 0x1b431a4013834e 0x2ad403a805880db 0x1e743e780b280b3))))) (q (q (q (w 0x2ad402c80510c22 0x1d62fb893c80b3 0xee0d985e90075 0xd2a02cc059020d) (w 0x1403740a3800a 0x1ee002807a80df 0x402055c00510c1 0x1430240af800a)) (q (w 0xde00280368163 0x139a002c005009d 0x13e38683230276 0x13a038c0710121) (w 0x72a027c50908e6 0x2d619b8dcf1576 0x1df422d86ad0c75 0x17dc0e080b501f6))) (w 0x19dc00e8127055e 0x176444687f71b72 0x5bc5e30bca 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704457325),(1,1053968765165699183),(2,1558385673165013066),(3,2089195),(4,1787965339506991108),(5,11364014103501365280788),(6,7932955736791659724959),(7,13825851550),(8,1243039682212929557),(9,633895123513198220020391682138),(10,1736824),(11,8523364153083834024085),(13,2089050),(14,1752110270291624014),(15,12080586809),(16,1459212463790161989),(17,96725281468821115693760544),(18,470968576088927252238164332285572606558212),(19,15436021862),(20,66498779337645888124387418),(21,1517749361998979076),(22,229256563482677),(23,959382731456176297),(24,983064),(25,4523507243427343109423237766029460),(26,12080578612),(27,140203437547703),(28,129205166891098),(29,8670929096826598940762),(30,36270652577777240387076114),(31,14094456486683531477102),(32,1017931727580889129),(33,8781690634857973506227),(35,12080578617),(36,42540083095685411553519192299489607770),(37,8523301086746266476710),(38,71032583247635570348114010),(39,8376949640860961403799672439103551),(40,212),(41,842272647731691668),(42,13691617436),(43,8781708627814798188713),(44,12080586808),(45,124),(46,8670960624771561537626),(47,122609976328282),(48,76775312909667193155133609),(49,14362280022),(50,1148546555893424179),(51,13422755912),(52,114856476227542856772853881),(53,959373385405841557),(54,9445804952208749117640),(55,1015928),(56,76775312909682037770027177),(57,13422755943),(58,1630434465137123402),(59,1491001),(60,1765621069173473326),(61,2105598),(62,990909029500158114),(63,77076954046240843734728855),(64,1753208),(65,12214796342),(66,96725281459813916304801824),(67,15436415096),(68,11437260579666835709971),(69,4259786395235275114704986659012756),(70,4746655840539746207121108603617442),(71,214),(72,8523364153085176127578),(73,8670811988390464225443),(75,15704457322),(76,15503884469),(77,1153048509475168365),(78,38884259807600137524190037993422274711),(79,983045),(80,129208120172745),(81,103916332482716),(82,11275272232),(83,12416630952),(84,63475763668198435427893396),(85,7010605020107941036181),(86,9445804952208749117608),(87,208915263217724),(88,855786745618645141),(89,200),(90,1770123569154924548),(91,519993994527234627100581848040879751077892),(92,519993456080634109460114260118),(97,824250549083619368),(98,846779546229661850),(102,56830135562433993278825028779537268754),(103,421968579764885573702909716409178833223698),(105,208922913775708),(106,968380584794800279),(108,98964436090941),(111,139650191523903),(113,927846539149631608),(120,102266796179507),(122,15704457315),(124,6715430092230641336468),(127,15237848374478392541266),(130,873801142919979098),(131,1884281),(134,14295916706),(135,14362280031),(137,130857387237539),(139,8670992148869508694197),(141,14295916634),(142,8523418197379478118575),(144,8670938105673913131159),(148,999914579554418778),(156,13355929156956256428111),(158,855785096552456355),(178,9408879927317589729449),(187,562999985160249369),(189,13020651699),(190,1040455773166674121),(191,14430134362),(193,10182981049200192692242),(201,129206240960602),(204,215509514051639),(206,11437445227251558137903),(208,129206509461594),(214,11275272295),(216,121510330343514),(217,121510330736730),(218,999920077649428570),(219,8670987645270283952290),(223,990907380299677786),(229,1769956437951479812),(242,1823999633479925764),(243,71032251039593113505308834),(257,1342104578082299938),(264,1805985234970443780),(269,8523364153085176234147),(284,210015244501039),(310,217708537167902),(314,13020602547),(321,37782326334113491792052260),(343,215509513912350),(355,1751936541212688388),(371,1769950939722170372),(372,1787979085415464964),(373,846779546430947482),(382,562164749229097570219685738814962668101636),(402,1751970081485447198),(405,23576045938027306682605586),(411,208915598319661),(412,4686035974915774267396),(426,115457101611025164501631006),(435,831987587750781109647823962152),(444,140201558532279),(508,3320792278522405650501),(509,117107921231941),(537,8670929096825860694165),(543,3449175),(560,1513254010252525640),(612,1736825),(614,968391031833305283),(615,1638521),(648,17046683768),(666,12483231802),(684,129206710608035),(694,227054654545955),(722,1148536116775346377),(789,1720444883825385563),(854,3547457),(859,124825059142337090847719446),(866,210015244501047),(870,1441185969578876953),(871,3252503),(877,231453774987314),(879,4686035995257142181913),(883,3219755),(893,3449141),(898,3449143),(899,3383611),(902,3383643),(913,8523418196279563821224),(921,1148544913740849353),(933,3514721),(934,15772475558),(935,3449189),(939,3416427),(940,3481963),(947,1441184869328953369),(953,3416445),(960,4612172458870298001482),(967,129208119910569),(970,563009331009085466),(974,1753209),(982,117112082825373),(1001,129206912049330),(1005,1040444776909365406),(1019,210015244574799),(1027,124259244089522),(1032,1071983718196240553),(1081,4612100383681993441312),(1091,140201558532283),(1094,25636626463),(1100,127007687352483),(1146,208915598770229),(1155,139651869827258),(1171,210015244501051),(1180,563010433741979690),(1181,563010433742094389),(1185,1720477324451766366),(1189,12215083159),(1199,3383679),(1201,1040432131384615062),(1214,855787295844245658),(1228,1071983720075288745),(1237,1558296054712688666),(1238,7896062248094149165211),(1242,4686036005156035461182),(1256,1585318752055590937),(1265,208915598639157),(1278,562997786136993817),(1309,124258908332215),(1311,4686036005155968368732),(1315,1040453574143418569),(1354,1071985916682657955),(1370,1376377),(1373,208915598319645),(1376,15906726044),(1384,1441185969645985817),(1430,842274297670394025),(1456,1071983720075288751),(1457,855786745484386458),(1459,130857387614403),(1463,129206710624419),(1470,4612172461069388365874),(1480,37782916629923850497703956),(1485,1441220604195168281),(1502,1720444883825385534),(1505,572025879401291831),(1521,112162871140533),(1529,210015244476471),(1542,572025879535648827),(1552,210022760964158),(1555,7896134315035445149847),(1569,4686036004053235204121),(1604,855784546662473897),(1607,1040435979809628329),(1610,999917329072120009),(1613,8523418197381021769911),(1649,17046683769),(1767,25502392397),(1789,38387342839901100647579680),(1815,14094370921041806483550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2454613 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xd5c38986cd0061 0x1b205dc06f005a 0x232036c6090aea 0x20440898b67023a) (w 0x20c1a785f71332 0x236362867b0cee 0x42ba878f0159 0x10c02440ad8bb2)) (q (w 0x10e2ba860900da 0x9845b180e30105 0x684141805502f6 0x4a428181b10326) (w 0x14e401d8039036a 0x42c180b70a66 0x14d423f806f013e 0xfec2b140498176))) (q (q (w 0x1140c383550b0a 0xc40588159010a 0x20c1a786ed04f2 0x1b1433d8239003a) (w 0x2ec29a888d01b2 0x1dec3a587770e9e 0x1bc47a877d0d5a 0x308431b401d806a)) (q (w 0x5ec5b1825b069e 0x6c40c98ac100aa 0xec01c81b50252 0x29400e85330a72) (w 0xd405d853508fe 0x61c0c081e2803b 0xfe415785850dce 0x2ef449d893906be)))) (q (q (q (w 0x7404b80030c56 0x12447a87770e9e 0x36401a84930176 0x16842cf856700de) (w 0x7644680270fee 0x6fc0c981a10065 0xc4c02a812f009a 0xec01c80ab16c6)) (q (w 0xcaa019c10d04f2 0x1b6c25680950986 0xcc28484731356 0x1ddc3b8843f0e1a) (w 0x162447a8a9500ae 0x14d41a785f70006 0x8e433b80b70106 0x18c36289270cf6))) (q (q (w 0x1fdc446801d021e 0x1bc06c8035013e 0x9c2d080a50ace 0x2141338182803b) (w 0x1bbc3658287051e 0x197c05a82110b06 0x1ab419b8dcf1576 0x1e0c3c586fb0ee6)) (q (w 0x9c2d0801d0f0a 0x36401a809f0926 0x284036401d80de 0x20a022c5d90002) (w 0x1040cb80c30672 0x1bc04f85750e9a 0x326c03340498b0e 0x20c05285a70082))))) (q (q (q (q (w 0x33a020c6c5011a 0xfc130808915a2 0x4c04180df0016 0x291c03385a7014a) (w 0x10429985390a7e 0x1bec38286ad0092 0x11447a87770efa 0xd425480bb0a6a)) (q (w 0x223403d806f01b2 0x13c019400b8a22 0x16ac2ba8e2f16c2 0x17dc33d834f0b0e) (w 0xf6c04e40138cee 0x44c2d489ad0582 0x161c0dc81a71022 0x1d9c066403384f2))) (q (q (w 0x242dd82030722 0x84321826504ce 0x6142d38585050e 0x1b9c3678033014a) (w 0xabc136871f0ea6 0x25c07a85ff064a 0x10fc3ac86ad0026 0x1dc43be874f0df6)) (q (w 0x2b447a87770ef2 0x20c29a834f0bee 0x249c33d82390cee 0x2c08780630d8a) (w 0xd404f8493111a 0x1ec00e806f01b2 0x2602880590a22 0x176428480450085)))) (q (q (q (w 0x197c4f18535012e 0x1e0c3b9802d015e 0xd4028801d0012 0x16403780d90a22) (w 0x44042400980f6 0xba416386f10d8e 0xa0c0c281870302 0x11e435680d91722)) (q (w 0x34c5be877d08f6 0x1c00080f500ca 0xd404f80510926 0x1bc004801b0a12) (w 0x6cc02a400980b2 0x6c402a400b8362 0x361b7800c8023 0x26004801f008d))) (q (q (w 0x79c05481230145 0x2dbc219811701aa 0x9c423f87d30c9a 0x5f2009c00905c2) (w 0x41c3ce801d9936 0x7c04c8106803f 0x250c671401f8012 0x1a4299877112be)) (q (w 0x1e74083801f148e 0x29c39140218992 0x1e743998165005b 0x2400f8021020e) (w 0x8604c8008803f 0x12a00fc107003e 0xce00481a705c2 0x15d42ac8b67036d)))))) (q (q (q (q (q (w 0xd6004817f0c12 0xb200fc01f0165 0xb6004817d0122 0x2200fc01f00b5) (w 0x309c3ed403f80c2 0x323c4b18907029a 0x22020c0090066 0x1fc15e40438172)) (q (w 0x16941bc813d1912 0xbe004802f04e2 0x11e004818d0125 0x22024c2e10011) (w 0x25f4004404b84e6 0x13e5f18008809b 0x22029c0530011 0x9d4004405785d6))) (q (q (w 0x186035800880b3 0x22032c0f90011 0x10cc00440679132 0x1ae08b800880d3) (w 0x1932004c0170011 0xa200bc04b0236 0x2e029800b0236 0x1ac15e80690115)) (q (w 0x11c51d81210af6 0xa623f804b0092 0x15c02e81ef0021 0xec01c804f018a) (w 0x2a008c47f0096 0x240338577020a 0x2e23f804b002e 0x119425184cd00c1)))) (q (q (q (w 0x10a00bc47f076a 0x1341d88383029a 0x15409287ad018a 0x12c03e8017009e) (w 0x86c12d847f003e 0x41c019879d00e2 0x5e0838021099e 0x41c00b81650f39)) (q (w 0x5e55a84c90166 0xc51f401f813e 0x5c02d8511012e 0x72c0ce80788043) (w 0x179428b870512be 0x1b7c38a8711083e 0x3c403b8b9b1886 0xc429a83570106))) (q (q (w 0xce00b805b003e 0x14440198013011d 0xc6064013802e 0x5c02d85110002) (w 0x14400981ac8067 0x5c29a8033004e 0x9c64a80728027 0x3c02f8051002e)) (q (w 0x12c024800d165a 0x8ac011400d8026 0x1ab437a85b90716 0x1e2c28a81e50eae) (w 0x26d408f83330f06 0x40018dfb177a 0x7c2888027012e 0x142001c01700b6))))) (q (q (q (q (w 0x1dc06f80030022 0x4c0138567001a 0x5c0dc803102b2 0x1cb426883668007) (w 0x72c4e8838b0dde 0x178c19a874b0d5a 0x21cc3c4878b0bca 0x1dc06f8bf31786)) (q (w 0x8402880290106 0x6e400185090a72 0xc40ac80130a22 0x21c00b805b003e) (w 0x16e2001c08f002e 0x124017400d83b2 0x5c001802700e6 0x3e00b8027035a))) (q (q (w 0x3ac07685fd0079 0x26ac17e83f70ada 0x18c087800508e6 0x15bc01b8535001e) (w 0x1d6409c87710e1a 0x25c284865d0ef2 0x1c000801b004e 0x16c00f80170006)) (q (w 0x7840ef8024800b 0x1e5417b80e903b6 0x3c407f832106a2 0x1c34383856f0a6a) (w 0x1de43ac81390ee2 0x20c01385090cba 0x3e00b805b003e 0xfcc1fb802b08c1)))) (q (q (q (w 0x1dec3a5878113a2 0x16c00f85090cba 0x17dc00683188023 0x14cc25a868f1296) (w 0xf6c2d288870022 0x142432e87790eb2 0x11fc02580830036 0x1cc02d80170062)) (q (w 0x4e43bb856f0db6 0x142432e87790eb2 0x5c00d800f004e 0x39435b400d80b6) (w 0xf418c81990192 0x15fc0af817905ce 0x1dc44e8845b099a 0x1d6409c877b0e96))) (q (q (w 0x25c284865d0ef2 0x201c000801b004e 0x169444381590096 0x4602d801f002e) (w 0x14cc26f80750d1d 0x1d642d288870022 0x11e423d80310ef2 0x9c0068643033a)) (q (w 0x142432e87770e0a 0x400780770106 0xc00d8007012e 0x1cc00b805b000a) (w 0x5c0408017004e 0xfc020400380a2 0xd400040058006 0x27f40bb8c4300c6))))))) (q (q (q (w 0xc002808300ee 0x5c29a85110062 0x26c621400180b6 0x4052807b05b6) (w 0x14d428880310006 0x2ca000c01700b6 0x160478003003a 0x1145e1802d0015)) (q (w 0x20c03d84c300c6 0x14440188003000a 0x600b805b0002 0x2403281650165) (w 0x130c29a80630096 0xc00d803102ee 0x5c00280830002 0x201c031400180b6))) (w 0x15e402c80170986 0xc01880010032 0xb8015002e 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h50 h52 h58 h59 h61 h64 h76 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454613 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3985,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1057,Z1883,Z2821⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4074,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1261 121),(R u121 Z2096 121),Z3245⟩,⟨Z619,Z1456,(R Z2328 u125 125),Z3572⟩,⟨(R u50 Z854 50),(R Z1584 u96 96),(R u50 Z2548 50),Z3881⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4010,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1100 70),Z1926,Z2847⟩,⟨⟨(R u65 Z408 65),Z4108,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1321 u122 122),(R (R Z2166 u108 108) u122 122),Z3320⟩,⟨(R u70 Z664 70),(R u32 Z1485 32),Z2363,Z3642⟩,⟨Z928,(R u65 Z1681 65),(R u52 (R u50 Z2651 50) 52),Z3918⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4030 u76 76),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1148 71),(R u7 Z1974 7),(R u57 Z2927 57)⟩,⟨⟨(R Z468 u76 76),Z4131,(R Z468 u76 76),(R Z468 u76 76)⟩,(R Z1374 u123 123),(R u48 (R u44 Z2229 44) 48),Z3386⟩,⟨Z709,Z1516,(R u48 Z2392 48),Z3739⟩,⟨Z972,Z1774,Z2730,(R Z3943 u76 76)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4051,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 Z1220 57),(R Z2034 u56 56),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z528,Z1403,Z2289,Z3491⟩,⟨(R u1 Z795 1),(R u32 Z1544 32),(R u48 (R u44 Z2442 44) 48),Z3833⟩,⟨Z1022,Z1829,Z2761,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1069 6),Z1890,(R u120 Z2833 120)⟩,⟨⟨(R u1 Z370 1),Z4079,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1292 u58 58),(R u121 Z2104 121),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z628 u69 69),Z1465,(R u48 Z2332 48),Z3591⟩,⟨Z866,(R (R u32 Z1611 32) u64 64),(R u52 Z2600 52),Z3885⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4014,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1110,(R u70 Z1941 70),(R u120 Z2887 120)⟩,⟨⟨Z417,Z4113,Z417,Z417⟩,(R Z1346 u59 59),Z2170,Z3333⟩,⟨(R u70 Z674 70),Z1490,(R Z2376 u112 112),Z3682⟩,⟨Z935,Z1687,(R (R u52 Z2672 52) u56 56),Z3922⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4034,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),(R u71 Z1991 71),(R u121 Z2943 121)⟩,⟨⟨Z480,Z4138,Z480,Z480⟩,(R u32 Z1380 32),(R u48 (R u44 Z2235 44) 48),Z3415⟩,⟨(R u71 Z726 71),(R Z1528 u96 96),Z2420,Z3759⟩,⟨Z983,Z1780,Z2739,Z3948⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4057,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1229 57),Z2064,Z3200⟩,⟨Z590,(R (R Z1422 u76 76) u96 96),(R Z2300 u61 61),Z3522⟩,⟨(R u65 Z821 65),Z1553,(R u57 (R u50 Z2493 50) 57),Z3854⟩,⟨Z1034,(R (R Z1849 u108 108) u116 116),(R u120 Z2782 120),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1076 6),(R Z1901 u69 69),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z379 1),Z4085,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1298,Z2112,Z3291⟩,⟨(R u6 Z635 6),(R Z1476 u125 125),(R u48 Z2341 48),Z3614⟩,⟨Z882,(R u1 Z1644 1),Z2639,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1120 7),(R u70 Z1949 70),(R u120 Z2899 120)⟩,⟨⟨Z433,Z4120,Z433,Z433⟩,Z1353,Z2214,Z3372⟩,⟨Z682,(R u32 Z1494 32),(R Z2381 u112 112),Z3696⟩,⟨Z945,Z1721,Z2707,Z3930⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4039,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1168 32),(R u71 Z2000 71),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,(R u32 Z1387 32),(R u48 (R u44 Z2241 44) 48),Z3427⟩,⟨(R u71 Z732 71),(R u32 Z1535 32),Z2425,Z3787⟩,⟨(R Z1000 u116 116),Z1789,(R Z2748 u125 125),Z3955⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4062,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1246 121),(R u57 Z2074 57),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z602 u5 5),Z1428,Z2306,Z3547⟩,⟨(R u65 Z830 65),Z1573,(R u57 Z2502 57),Z3873⟩,⟨Z1041,Z1854,(R u120 Z2793 120),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4004,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1093 70),(R u6 Z1912 6),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z396 65),Z4102,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1317 u122 122),(R Z2142 u58 58),(R (R Z3313 u96 96) u112 112)⟩,⟨(R u6 Z648 6),(R Z1480 u125 125),Z2348,Z3619⟩,⟨Z907,(R u65 Z1673 65),(R (R Z2645 u116 116) u123 123),Z3910⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4023 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u7 Z1130 7),Z1958,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z453,Z4126,Z453,Z453⟩,Z1365,(R (R Z2221 u108 108) u123 123),Z3378⟩,⟨(R u7 Z695 7),Z1500,(R u48 Z2385 48),Z3727⟩,⟨Z951,(R Z1744 u114 114),(R Z2722 u61 61),Z3936⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4046,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u120 Z1196 120),Z2005,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨(R Z521 u76 76),Z4161,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1391,Z2281,Z3446⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1539 32),(R Z2431 u112 112),Z3806⟩,⟨Z1004,Z1798,Z2753,Z3959⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4067,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1255 121),(R u57 Z2081 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z612,(R Z1451 u61 61),(R Z2323 u125 125),Z3564⟩,⟨(R u65 Z837 65),Z1579,(R u121 Z2529 121),Z3877⟩,⟨(R Z1051 u69 69),(R Z1874 u5 5),Z2817,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3986,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u6 Z1060 6),Z1884,Z2823⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4075,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1263,(R u121 Z2098 121),Z3246⟩,⟨Z622,Z1457,Z2329,Z3574⟩,⟨Z856,(R Z1585 u96 96),(R u52 (R u50 Z2554 50) 52),Z3882⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4011,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1102 70),(R u70 Z1935 70),Z2849⟩,⟨⟨(R u65 Z409 65),Z4110,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1322,(R (R Z2167 u108 108) u122 122),Z3321⟩,⟨(R u70 Z667 70),Z1486,Z2365,Z3661⟩,⟨Z929,(R u65 Z1682 65),(R u52 (R u50 Z2661 50) 52),Z3919⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4031 u76 76),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1150 71),(R u7 Z1978 7),(R u57 Z2928 57)⟩,⟨⟨(R Z469 u76 76),Z4134,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1375,(R u48 (R u44 Z2230 44) 48),Z3388⟩,⟨(R u71 Z717 71),Z1517,Z2394,Z3741⟩,⟨Z978,Z1775,Z2733,(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4052,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1223 57),(R u120 Z2043 120),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u44 Z531 44),Z1405,Z2294,Z3512⟩,⟨(R u1 Z798 1),Z1547,(R (R u48 Z2459 48) u64 64),Z3835⟩,⟨(R Z1025 u5 5),Z1832,(R u50 Z2770 50),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3993,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1071 6),Z1892,(R u120 Z2834 120)⟩,⟨⟨(R u1 Z373 1),Z4080,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1293 u58 58),(R u121 Z2106 121),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z630 u69 69),Z1466,(R u48 Z2333 48),Z3593⟩,⟨Z872,(R (R u32 Z1612 32) u64 64),Z2607,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4015 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1113 7),(R u70 Z1944 70),(R u120 Z2889 120)⟩,⟨⟨Z421,Z4114,Z421,Z421⟩,(R Z1347 u59 59),Z2183,Z3335⟩,⟨(R u70 Z676 70),Z1491,(R Z2377 u112 112),Z3689⟩,⟨Z937,Z1693,Z2700,Z3927⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4036,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1156 71),(R u71 Z1993 71),(R u121 Z2944 121)⟩,⟨⟨Z484,Z4139,Z484,Z484⟩,(R u32 Z1381 32),(R u48 (R u44 Z2236 44) 48),Z3417⟩,⟨(R u71 Z727 71),(R Z1531 u96 96),Z2421,Z3762⟩,⟨Z985,Z1783,Z2742,Z3949⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4058,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1231 57),(R u57 Z2067 57),(R (R Z3205 u122 122) u125 125)⟩,⟨Z596,(R (R Z1424 u76 76) u96 96),(R Z2301 u61 61),Z3524⟩,⟨(R u65 Z824 65),Z1560,(R u57 (R u50 Z2496 50) 57),Z3861⟩,⟨Z1035,(R (R Z1850 u108 108) u116 116),(R u120 Z2783 120),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3997,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1086 70),(R Z1902 u69 69),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z383 1),Z4087,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1303,Z2117,(R u120 Z3292 120)⟩,⟨(R u6 Z638 6),(R Z1477 u125 125),(R u48 Z2342 48),Z3615⟩,⟨(R Z894 u114 114),(R u1 Z1647 1),(R (R Z2641 u116 116) u123 123),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4020 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1124 7),(R u70 Z1950 70),(R u120 Z2900 120)⟩,⟨⟨Z437,Z4121,Z437,Z437⟩,Z1354,(R (R Z2217 u108 108) u123 123),Z3373⟩,⟨Z686,(R u32 Z1496 32),Z2382,Z3701⟩,⟨Z947,Z1724,Z2710,Z3933⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4042,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1174 32),(R u71 Z2002 71),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z513,Z4157,Z513,Z513⟩,(R u32 Z1388 32),(R u48 (R u44 Z2242 44) 48),Z3441⟩,⟨Z735,(R u32 Z1536 32),Z2427,Z3793⟩,⟨(R Z1001 u116 116),Z1794,(R Z2750 u125 125),Z3956⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4063,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1249 121),(R u57 Z2076 57),Z3211⟩,⟨Z607,Z1436,Z2307,Z3548⟩,⟨(R u65 Z832 65),Z1575,(R u57 Z2505 57),Z3874⟩,⟨Z1043,Z1860,(R u120 Z2794 120),Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4005,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1095 70),(R u6 Z1914 6),Z2843⟩,⟨⟨(R u65 Z399 65),Z4103,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1318 u122 122),Z2150,Z3317⟩,⟨(R u6 Z650 6),Z1481,Z2360,Z3620⟩,⟨Z913,(R u65 Z1675 65),(R Z2646 u123 123),Z3911⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4026 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u71 Z1139 71),(R u7 Z1962 7),(R u120 Z2909 120)⟩,⟨⟨Z454,Z4127,Z454,Z454⟩,(R Z1370 u123 123),(R Z2222 u123 123),Z3382⟩,⟨(R u7 Z700 7),Z1512,(R u48 Z2386 48),Z3733⟩,⟨Z952,Z1746,(R Z2725 u61 61),Z3937⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4047,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u120 Z1202 120),Z2011,Z3158⟩,⟨⟨(R Z522 u76 76),Z4165,(R Z522 u76 76),(R Z522 u76 76)⟩,(R u32 Z1392 32),Z2283,Z3460⟩,⟨(R (R (R Z790 u76 76) u96 96) u112 112),(R u32 Z1540 32),(R Z2432 u112 112),Z3823⟩,⟨Z1013,Z1799,(R u50 Z2758 50),Z3960⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4068,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1257 121),(R u57 Z2083 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z613,(R Z1452 u61 61),(R Z2325 u125 125),Z3566⟩,⟨Z840,(R Z1581 u96 96),(R u121 Z2531 121),Z3878⟩,⟨(R Z1053 u69 69),(R Z1875 u5 5),Z2818,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3987,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1063 6),Z1886,Z2824⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4076,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1269,(R u121 Z2100 121),Z3247⟩,⟨Z625,Z1459,(R u48 Z2330 48),Z3575⟩,⟨(R u50 Z860 50),(R (R u32 Z1609 32) u64 64),(R (R u50 Z2566 50) u58 58),Z3883⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4012,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1103 70),(R u70 Z1938 70),Z2850⟩,⟨⟨(R u65 Z411 65),Z4111,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1344 u59 59),(R Z2168 u122 122),Z3323⟩,⟨(R u70 Z668 70),Z1487,Z2372,Z3663⟩,⟨Z931,(R u65 Z1684 65),(R u52 (R u50 Z2662 50) 52),Z3920⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4032,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1152 71),Z1979,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z473 u76 76),Z4135,(R Z473 u76 76),(R Z473 u76 76)⟩,(R u32 Z1376 32),(R u44 Z2233 44),Z3390⟩,⟨(R u71 Z720 71),Z1525,Z2398,Z3756⟩,⟨Z980,Z1777,Z2736,Z3945⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4053,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1225 57),(R u120 Z2049 120),Z3198⟩,⟨Z580,Z1410,(R Z2297 u61 61),Z3517⟩,⟨(R u1 Z806 1),Z1549,Z2488,Z3837⟩,⟨(R Z1027 u5 5),Z1838,(R u50 Z2771 50),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1073 6),Z1895,(R u120 Z2835 120)⟩,⟨⟨(R u1 Z376 1),Z4081,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1294 u58 58),(R u121 Z2107 121),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z631 u69 69),Z1468,Z2335,Z3596⟩,⟨Z873,(R (R u32 Z1613 32) u64 64),(R Z2620 u59 59),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4016 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1116 7),(R u70 Z1946 70),(R u120 Z2893 120)⟩,⟨⟨Z424,Z4117,Z424,Z424⟩,Z1349,(R Z2196 u59 59),Z3339⟩,⟨(R u70 Z677 70),(R u32 Z1492 32),(R Z2378 u112 112),Z3690⟩,⟨Z939,(R u50 Z1696 50),Z2703,Z3928⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4037,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1158,(R u71 Z1997 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z495,Z4153,Z495,Z495⟩,(R u32 Z1382 32),(R u44 Z2238 44),Z3418⟩,⟨(R u71 Z729 71),(R Z1533 u96 96),Z2422,Z3763⟩,⟨Z998,Z1784,Z2745,Z3950⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4060,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1232 57),(R u57 Z2070 57),(R (R Z3206 u122 122) u125 125)⟩,⟨Z599,(R (R Z1426 u76 76) u96 96),(R Z2302 u61 61),Z3545⟩,⟨(R u65 Z826 65),Z1571,(R u57 (R u50 Z2497 50) 57),Z3866⟩,⟨Z1037,(R (R Z1851 u108 108) u116 116),Z2787,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1089 70),(R Z1904 u69 69),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z385 1),Z4088,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1307,(R u44 Z2121 44),(R u120 Z3295 120)⟩,⟨(R u6 Z641 6),(R Z1478 u125 125),(R u48 Z2343 48),Z3616⟩,⟨(R Z896 u114 114),Z1661,(R (R Z2642 u116 116) u123 123),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4021 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1126 7),(R u70 Z1951 70),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z440,Z4122,Z440,Z440⟩,Z1356,(R (R Z2219 u108 108) u123 123),Z3375⟩,⟨(R u7 Z688 7),(R u32 Z1497 32),(R u48 Z2383 48),Z3710⟩,⟨Z948,Z1730,Z2713,Z3934⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4043,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1186 u56 56),(R u71 Z2003 71),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z516,Z4159,Z516,Z516⟩,Z1389,(R u44 Z2247 44),Z3443⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 Z1537 32),(R Z2429 u112 112),Z3801⟩,⟨(R Z1002 u116 116),Z1795,(R Z2751 u125 125),Z3957⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4065,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1251 121),(R u57 Z2078 57),Z3231⟩,⟨Z609,Z1445,Z2311,Z3550⟩,⟨(R u65 Z834 65),Z1576,(R u121 Z2525 121),Z3875⟩,⟨Z1045,Z1866,(R Z2804 u114 114),(R Z3979 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4006,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1097 70),(R u6 Z1921 6),Z2845⟩,⟨⟨(R u65 Z402 65),Z4104,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1319 u122 122),Z2161,Z3318⟩,⟨(R u6 Z651 6),(R u32 Z1482 32),Z2361,Z3625⟩,⟨Z916,(R u65 Z1676 65),(R u52 (R u50 Z2649 50) 52),Z3916⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4027 u76 76),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1142 71),(R u7 Z1967 7),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z457,Z4129,Z457,Z457⟩,(R Z1371 u123 123),(R u48 (R u44 Z2224 44) 48),Z3384⟩,⟨(R u7 Z701 7),Z1513,(R u48 Z2388 48),Z3735⟩,⟨(R u52 Z958 52),Z1747,(R Z2726 u61 61),Z3938⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4048,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1210 u96 96),(R u48 Z2013 48),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z524 u76 76),Z4166,(R Z524 u76 76),(R Z524 u76 76)⟩,(R u32 Z1393 32),Z2285,Z3465⟩,⟨(R (R (R Z791 u76 76) u96 96) u112 112),(R u32 Z1541 32),(R Z2433 u112 112),Z3824⟩,⟨Z1017,(R u52 (R u44 Z1816 44) 52),(R u50 Z2759 50),Z3961⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4071,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1258 121),Z2086,(R (R Z3236 u59 59) u64 64)⟩,⟨Z616,(R Z1453 u61 61),(R Z2326 u125 125),Z3568⟩,⟨Z845,(R Z1582 u96 96),(R u121 Z2532 121),Z3879⟩,⟨(R Z1054 u69 69),Z1880,Z2819,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3988,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1067 6),Z1889,(R Z2829 u56 56)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4078,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1291 u58 58),(R u121 Z2102 121),Z3257⟩,⟨(R Z627 u69 69),Z1460,(R u48 Z2331 48),Z3589⟩,⟨(R u50 Z863 50),(R (R u32 Z1610 32) u64 64),Z2594,Z3884⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4013,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1105,(R u70 Z1940 70),Z2858⟩,⟨⟨(R u65 Z412 65),Z4112,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1345 u59 59),(R (R Z2169 u108 108) u122 122),Z3328⟩,⟨(R u70 Z670 70),Z1488,Z2374,Z3677⟩,⟨Z933,(R u65 Z1685 65),(R u52 (R u50 Z2663 50) 52),Z3921⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4033,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),(R u71 Z1988 71),(R u121 Z2942 121)⟩,⟨⟨Z474,Z4137,Z474,Z474⟩,Z1378,(R u48 (R u44 Z2234 44) 48),Z3412⟩,⟨(R u71 Z723 71),Z1526,Z2419,Z3758⟩,⟨Z982,Z1778,Z2738,Z3947⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4054,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1226 57),(R Z2059 u112 112),Z3199⟩,⟨Z584,Z1416,(R Z2299 u61 61),Z3519⟩,⟨(R u1 Z811 1),Z1550,(R u57 (R u50 Z2490 50) 57),Z3840⟩,⟨Z1032,(R (R Z1846 u108 108) u116 116),(R u120 Z2781 120),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1074 6),(R Z1900 u69 69),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z377 1),Z4084,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1295 u58 58),(R u121 Z2109 121),(R (R Z3263 u123 123) u125 125)⟩,⟨Z633,Z1471,(R u48 Z2340 48),Z3611⟩,⟨Z876,Z1640,Z2633,(R Z3904 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4017 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1118 7),(R u70 Z1947 70),(R u120 Z2894 120)⟩,⟨⟨Z431,Z4118,Z431,Z431⟩,Z1350,Z2209,Z3341⟩,⟨(R u70 Z679 70),(R u32 Z1493 32),(R Z2379 u112 112),Z3691⟩,⟨Z942,Z1715,Z2704,Z3929⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4038,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1163,(R u71 Z1999 71),Z3052⟩,⟨⟨Z496,Z4155,Z496,Z496⟩,(R u32 Z1386 32),(R u48 (R u44 Z2240 44) 48),Z3425⟩,⟨(R u71 Z730 71),Z1534,Z2424,Z3778⟩,⟨(R Z999 u116 116),Z1786,(R Z2747 u125 125),Z3951⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4061,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1234 57),(R u57 Z2072 57),(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z601 u5 5),(R (R Z1427 u76 76) u96 96),Z2304,Z3546⟩,⟨(R u65 Z828 65),Z1572,(R u57 Z2499 57),Z3868⟩,⟨Z1039,Z1852,Z2788,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1091 70),(R u6 Z1909 6),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z386 1),Z4089,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1312,Z2124,(R u120 Z3301 120)⟩,⟨(R u6 Z642 6),(R Z1479 u125 125),(R u48 Z2345 48),Z3617⟩,⟨Z898,(R u65 Z1670 65),(R (R Z2644 u116 116) u123 123),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4022 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1129 7),Z1952,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z443,Z4123,Z443,Z443⟩,Z1360,(R (R Z2220 u108 108) u123 123),Z3376⟩,⟨(R u7 Z694 7),Z1499,(R u48 Z2384 48),Z3719⟩,⟨Z950,(R Z1742 u114 114),(R Z2721 u61 61),Z3935⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4045,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u120 Z1193 120),(R u71 Z2004 71),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z519,Z4160,Z519,Z519⟩,Z1390,Z2276,Z3445⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 Z1538 32),(R Z2430 u112 112),Z3803⟩,⟨(R Z1003 u116 116),Z1796,(R Z2752 u125 125),Z3958⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4066,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1252 121),(R u57 Z2080 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z610,(R Z1450 u61 61),Z2317,Z3563⟩,⟨(R u65 Z835 65),Z1578,(R u121 Z2528 121),Z3876⟩,⟨Z1048,Z1869,Z2806,(R Z3980 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4009,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1099 70),(R u6 Z1925 6),Z2846⟩,⟨⟨(R u65 Z405 65),Z4107,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1320 u122 122),(R (R Z2164 u108 108) u122 122),Z3319⟩,⟨(R u6 Z653 6),(R u32 Z1483 32),Z2362,Z3632⟩,⟨Z926,(R u65 Z1679 65),(R u52 (R u50 Z2650 50) 52),Z3917⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4029 u76 76),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1144 71),(R u7 Z1968 7),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z466,Z4130,Z466,Z466⟩,(R Z1372 u123 123),(R u48 (R u44 Z2228 44) 48),Z3385⟩,⟨(R u7 Z704 7),Z1514,(R u48 Z2390 48),Z3737⟩,⟨(R u52 Z964 52),Z1768,Z2729,Z3942⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4049,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1216,(R u48 Z2016 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z525 u76 76),Z4167,(R Z525 u76 76),(R Z525 u76 76)⟩,(R u32 Z1394 32),Z2287,Z3467⟩,⟨Z792,(R u32 Z1543 32),(R u48 (R u44 Z2436 44) 48),Z3830⟩,⟨Z1019,Z1826,(R u50 Z2760 50),Z3962⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4072,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1260 121),(R u121 Z2093 121),(R (R Z3237 u59 59) u61 61)⟩,⟨Z618,(R Z1454 u61 61),(R Z2327 u125 125),Z3570⟩,⟨Z847,(R Z1583 u96 96),(R Z2537 u114 114),Z3880⟩,⟨(R Z1056 u69 69),Z1881,Z2820,Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
