import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2473737 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13422805064) (lf 155653) (lf 155653)) (lf 129205167055019) (lf 1695823) (lf 3424553)) (node (lf 927837191354318982) (lf 12550824083) (lf 8120770585) (lf 3457381)) (node (lf 828750302635278472) (lf 11584834533905444192282) (lf 195720318058532) (lf 14630821978)) (node (lf 29140078370853) (lf 13758963909) (lf 1657386792661942320) (lf 1032209))) (node (node (node (lf 1089541) (lf 15436021862) (lf 1089541) (lf 1089541)) (lf 15906218155) (lf 8781650092566125297862) (lf 3359031)) (node (lf 10134659219) (lf 846777897163571364) (lf 999919527894007962) (lf 3482023)) (node (lf 981871590655615122) (lf 12685107381) (lf 128108608430249) (lf 11274616839)) (node (lf 56628003282983) (lf 127008023044291) (lf 210015244632158) (lf 100066832859176))) (node (node (lf 1630343) (lf 11879702695) (lf 1794259) (lf 3547567)) (node (lf 10537345173) (lf 828762948696850582) (lf 69825364451359) (lf 3416479)) (node (lf 6375596055) (lf 12819325111) (lf 1941613) (lf 1106032)) (node (lf 6715398561535624495238) (lf 1663051) (lf 3547567) (lf 126455917625396))) (node (node (lf 1417373) (lf 11879686313) (lf 5839151175) (lf 3408215)) (node (lf 118208171548823) (lf 101717107974313) (lf 1859683) (lf 1187973)) (node (lf 2617548835) (lf 5570601027) (lf 1957999) (lf 12483436602)) (node (lf 6789194545579406164104) (lf 6241755211) (lf 3473683) (lf 109963645616186)))) (node (node (node (node (lf 548899) (lf 14362214486) (lf 548899) (lf 548899)) (lf 1417261) (lf 6375989323) (lf 3195179)) (node (lf 663569) (lf 31339638579237) (lf 1794139) (lf 3424615)) (node (lf 50031738724379) (lf 846779546229620890) (lf 1612345298024710182) (lf 15704563818)) (node (lf 88253503491431971867082756) (lf 56630687883331) (lf 679987) (lf 100065759117336))) (node (node (node (lf 565253) (lf 15704457322) (lf 565253) (lf 565253)) (lf 15906218149) (lf 12396576851988690042896) (lf 3359035)) (node (lf 14161207443) (lf 846777897163456660) (lf 1567303803656044572) (lf 3473779)) (node (lf 4093878293) (lf 103916399665309) (lf 59930565173323) (lf 12214255623)) (node (lf 88858040197222780681601030) (lf 8486466157489704943750) (lf 3162371) (lf 119858042454056))) (node (node (lf 6198790635083801870468) (lf 12819226791) (lf 14430134467) (lf 3342661)) (node (lf 30238247673875) (lf 31339772813353) (lf 14967070935) (lf 3539325)) (node (lf 10671579287) (lf 12819292319) (lf 8389501035) (lf 1106044)) (node (lf 1384489) (lf 113813212455107) (lf 3195149) (lf 12080611380))) (node (node (lf 253969) (lf 3557187619) (lf 47834326425623) (lf 3359067)) (node (lf 118209782145171) (lf 101717107875993) (lf 811043) (lf 11275378728)) (node (lf 87650737709102135901454371) (lf 6644392003) (lf 62129856897071) (lf 14362484822)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 3277077) (lf 128655343566906)))) (node (node (node (node (lf 1597573) (lf 126458467762266) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 7449862223) (lf 3244337)) (node (lf 1712273) (lf 31339638464533) (lf 52232909905947) (lf 3457387)) (node (lf 10404368998033204142098) (lf 33539064504349) (lf 131407277777063) (lf 1089656)) (node (lf 99517413531813) (lf 113812943986883) (lf 1728691) (lf 119856968712216))) (node (node (node (lf 1613957) (lf 1015920) (lf 1613957) (lf 1613957)) (lf 3288719399) (lf 14027432137) (lf 3178813)) (node (lf 29138736029715) (lf 11437260579666835947558) (lf 14832853149) (lf 3424633)) (node (lf 10537361557) (lf 34638576148511) (lf 131407546245323) (lf 14362001415)) (node (lf 127004935774371) (lf 5436416071) (lf 3227907) (lf 11275272232))) (node (node (lf 368657) (lf 1450033) (lf 14832672917) (lf 3162443)) (node (lf 47832446984211) (lf 66524279136297) (lf 14967038111) (lf 3441023)) (node (lf 14966579351) (lf 1564857) (lf 7584194605) (lf 10201735192)) (node (lf 10920724719606218145828) (lf 129207314784459) (lf 3326221) (lf 117659958689846))) (node (node (lf 1302673) (lf 12282405043) (lf 122060220809414) (lf 3277149)) (node (lf 7896026205551422750854) (lf 12416524441) (lf 15504007363) (lf 12214902838)) (node (lf 11476983971) (lf 8338874188302428700867) (lf 69826438291535) (lf 15704342545)) (node (lf 10994736881380318609451) (lf 14832738507) (lf 3277083) (lf 12483280954)))) (node (node (node (node (lf 1335443) (lf 14630748250) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 16040714443) (lf 3424565)) (node (lf 1812127763) (lf 11363464594523139899412) (lf 12765570287405265141786) (lf 3375473)) (node (lf 102815008776339) (lf 68723570810925) (lf 1071984270166999206) (lf 1089662)) (node (lf 1368103) (lf 127007486189767) (lf 208915598770268) (lf 10201530392))) (node (node (node (lf 581639) (lf 1032316) (lf 581639) (lf 581639)) (lf 4228243495) (lf 5839151123) (lf 3162431)) (node (lf 10268876947) (lf 101717107859607) (lf 1810589) (lf 3187075)) (node (lf 2080595991) (lf 69823216672815) (lf 1071986469458690218) (lf 15436144742)) (node (lf 100617059360931) (lf 936859236700815496) (lf 3350935) (lf 102266661453876))) (node (node (lf 630829) (lf 11216124826914795126800) (lf 120960373522580) (lf 3178833)) (node (lf 87421443301523) (lf 66524279119897) (lf 1827037) (lf 1105925)) (node (lf 10805829785) (lf 855787295642878112) (lf 8389500973) (lf 12080783412)) (node (lf 10920724719606218129416) (lf 129207314768067) (lf 3260687) (lf 12214730806))) (node (node (lf 1433735) (lf 12550856883) (lf 999917328870719638) (lf 3514795)) (node (lf 101715094462613) (lf 34638576115739) (lf 7315677221) (lf 13422862408)) (node (lf 1351717) (lf 5167980613) (lf 131407411994831) (lf 983057)) (node (lf 129204227498147) (lf 14832738501) (lf 3227941) (lf 128656283091016))))) (node (node (node (node (node (lf 286725) (lf 119861129461846) (lf 286725) (lf 286725)) (lf 129205167022243) (lf 5436465227) (lf 3457321)) (node (lf 1187857) (lf 6863008549520194945170) (lf 189121771929624) (lf 3539301)) (node (lf 828750302635262088) (lf 855787295844221098) (lf 1892455) (lf 15435874309)) (node (lf 3020234789) (lf 918844288368394372) (lf 1657386792527724592) (lf 1187966))) (node (node (node (lf 73733) (lf 15436054630) (lf 73733) (lf 73733)) (lf 11879686309) (lf 1712209) (lf 3408183)) (node (lf 10403094675) (lf 846777897163571348) (lf 1810525) (lf 3359091)) (node (lf 981886983952629915) (lf 12685107373) (lf 15638249672) (lf 11275395112)) (node (lf 56628540153895) (lf 127008023109831) (lf 210015244632126) (lf 102265856147496))) (node (node (lf 40134926082057) (lf 11745452199) (lf 1728707) (lf 3178821)) (node (lf 12147957909) (lf 855785096552431766) (lf 69825364418639) (lf 3441021)) (node (lf 6375858207) (lf 12819325103) (lf 7584194667) (lf 983047)) (node (lf 8486285992611741450374) (lf 50033081294923) (lf 3383707) (lf 128654940913716))) (node (node (lf 1679517) (lf 797232803100295312) (lf 6376054855) (lf 3424599)) (node (lf 118209782161559) (lf 101717107974297) (lf 843875) (lf 10200743941)) (node (lf 2885984291) (lf 5033746499) (lf 62129856929895) (lf 13422362641)) (node (lf 8560118009301034123428) (lf 7315497035) (lf 3490067) (lf 117660227125306)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362280022) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703019) (lf 7449731147) (lf 3309867)) (node (lf 1187977) (lf 33538661834789) (lf 52233044189211) (lf 3457383)) (node (lf 50031738740763) (lf 855786745484361882) (lf 1612349146650951718) (lf 917509)) (node (lf 95119098552483) (lf 56630687948871) (lf 203416228479026) (lf 102264782405656))) (node (node (node (lf 1122437) (lf 15704490090) (lf 1122437) (lf 1122437)) (lf 15906349229) (lf 114912858317001) (lf 3391803)) (node (lf 12013756563) (lf 1499191) (lf 1567320846287601692) (lf 3252619)) (node (lf 6241361941) (lf 12685058221) (lf 61030076801067) (lf 12214919222)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 3187075) (lf 126455112319016))) (node (node (lf 7379382255801213173892) (lf 16040452263) (lf 14430134419) (lf 3211591)) (node (lf 47830433718291) (lf 31339772813337) (lf 14967070927) (lf 3359103)) (node (lf 12819095707) (lf 105015911309487) (lf 7315742765) (lf 1032199)) (node (lf 26940786663461) (lf 129206509478091) (lf 3244301) (lf 12080627764))) (node (node (lf 385041) (lf 3557187603) (lf 12617996332616565440534) (lf 3391835)) (node (lf 118209782210711) (lf 12416622761) (lf 7181492323) (lf 12080021509)) (node (lf 11208532131) (lf 13624713411) (lf 69826572574799) (lf 14630920282)) (node (lf 1400875) (lf 7315628109) (lf 3227927) (lf 12483166266)))) (node (node (node (node (lf 1204359) (lf 128657491050586) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 14027448519) (lf 3309873)) (node (lf 1204243) (lf 11363464596172608782372) (lf 12765570287955625001034) (lf 3285391)) (node (lf 102815008792731) (lf 68723570860085) (lf 128108608413863) (lf 1015813)) (node (lf 774711505958748292) (lf 118210990497987) (lf 15168323762) (lf 126454038577176))) (node (node (node (lf 73735) (lf 1032304) (lf 73735) (lf 73735)) (lf 4228259887) (lf 941365585509941392) (lf 3195197)) (node (lf 29139004465171) (lf 11437260579666835947542) (lf 14832853197) (lf 3449251)) (node (lf 12684861595) (lf 69823216705591) (lf 131407546245291) (lf 14362402902)) (node (lf 100617059377319) (lf 5436416069) (lf 3252619) (lf 11275305000))) (node (node (lf 630801) (lf 62125695688745) (lf 14765670596) (lf 3195211)) (node (lf 84023517438318590189256710) (lf 66524279136281) (lf 122610245099727) (lf 3473791)) (node (lf 14966841503) (lf 1548473) (lf 68727060930637) (lf 11274616849)) (node (lf 10920688686960707141640) (lf 120410416439491) (lf 3162383) (lf 119858981978166))) (node (node (lf 1433745) (lf 12550840499) (lf 122060220809366) (lf 3342685)) (node (lf 1253401) (lf 1531963) (lf 15504007331) (lf 12482723845)) (node (lf 12013854883) (lf 1613893) (lf 69826438291503) (lf 15704662122)) (node (lf 102816082665643) (lf 15906480331) (lf 3522851) (lf 117661166649416)))) (node (node (node (node (lf 1597587) (lf 14630764634) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 14966972615) (lf 3473717)) (node (lf 5570224147) (lf 11363464596172608667668) (lf 999920078253867210) (lf 3408241)) (node (lf 120409073901723) (lf 68723570810909) (lf 1044962122311188646) (lf 1187975)) (node (lf 30239321546787) (lf 127008023060679) (lf 208915598770236) (lf 10201563160))) (node (node (lf 1122439) (lf 7449468967) (lf 6107586627) (lf 3244351)) (node (lf 10537312403) (lf 105015642742935) (lf 1826911) (lf 3219847)) (node (lf 4228112411) (lf 69823216672799) (lf 1071986469458493610) (lf 15704342535)) (node (lf 127005338427555) (lf 1044945627757707400) (lf 3416479) (lf 109963242962996))) (node (node (lf 9887797121271134814212) (lf 11216124826914660876304) (lf 14765555860) (lf 3211601)) (node (lf 100615582834835) (lf 66524279021593) (lf 1826977) (lf 1089543)) (node (lf 1319071) (lf 1597507) (lf 15906717900) (lf 12214255633)) (node (lf 97318121824421) (lf 981897982156300482) (lf 3293455) (lf 12214796342))) (node (node (lf 1695879) (lf 12282388643) (lf 8120885321) (lf 3375461)) (node (lf 720660063086346376) (lf 11584834534455804051498) (lf 195720318304324) (lf 14362001413)) (node (lf 29139809902627) (lf 11953832472922519257092) (lf 131407411994799) (lf 1187960)) (node (lf 129205167038635) (lf 15906480325) (lf 3211559) (lf 13422690376))))) (node (node (node (node (node (lf 286739) (lf 126458199326806) (lf 286739) (lf 286739)) (lf 837765199746654370) (lf 6376005711) (lf 3522857)) (node (lf 139273) (lf 1482805) (lf 189124053745688) (lf 3359079)) (node (lf 1269787) (lf 855787295844221082) (lf 1612349146651181126) (lf 15436128358)) (node (lf 3557105701) (lf 1630279) (lf 811091) (lf 92369177608216))) (node (node (node (lf 172037) (lf 15436071014) (lf 172037) (lf 172037)) (lf 12685025453) (lf 62127843434569) (lf 3424567)) (node (lf 10403111059) (lf 828761849185206420) (lf 68725718605901) (lf 3391859)) (node (lf 4093878299) (lf 12685107357) (lf 15638003880) (lf 12080021511)) (node (lf 56628540137507) (lf 7896134315035445444742) (lf 210015244501054) (lf 109962437656616))) (node (node (lf 79791760533807327459983364) (lf 12819226795) (lf 1728659) (lf 3195205)) (node (lf 12147990677) (lf 855784546461073558) (lf 69825364418591) (lf 3473789)) (node (lf 10805829783) (lf 12819325087) (lf 68727060930667) (lf 1106040)) (node (lf 8486322024707362447494) (lf 12175256455500821782594) (lf 3227913) (lf 12080513076))) (node (node (lf 1679533) (lf 3691421747) (lf 6376054807) (lf 3227993)) (node (lf 100615985488019) (lf 12416639145) (lf 876643) (lf 10201636888)) (node (lf 2886000675) (lf 5570617411) (lf 69826572574827) (lf 13422960712)) (node (lf 8560118005452542083208) (lf 5436448837) (lf 3522835) (lf 119859250413626)))) (node (node (node (node (lf 1204357) (lf 14362312790) (lf 1204357) (lf 1204357)) (lf 3020251173) (lf 6375989319) (lf 3178801)) (node (lf 1319057) (lf 33538930286629) (lf 51133398278219) (lf 3359083)) (node (lf 50031738707987) (lf 1548349) (lf 128108608643271) (lf 1089648)) (node (lf 99517145063587) (lf 98530627489893313900199942) (lf 1859795) (lf 109961363914776))) (node (node (node (lf 1220741) (lf 15704506474) (lf 1220741) (lf 1220741)) (lf 8707709976289488486564) (lf 14027448525) (lf 3440955)) (node (lf 7748434236364146507923) (lf 34638441930775) (lf 1810651) (lf 3375481)) (node (lf 6241624093) (lf 12685058205) (lf 13355938164705535475786) (lf 12482723847)) (node (lf 88859811120685952352403462) (lf 44535120453701) (lf 3195139) (lf 128654135607336))) (node (node (lf 7379454313395251101828) (lf 16040583343) (lf 14698569923) (lf 3227975)) (node (lf 30238650343447) (lf 66524279136309) (lf 14967070879) (lf 3383707)) (node (lf 14966579355) (lf 105015911309471) (lf 8389533805) (lf 1106046)) (node (lf 31339370061861) (lf 120410282221763) (lf 3260685) (lf 102266795671606))) (node (node (lf 647185) (lf 3959873587) (lf 118211661586583) (lf 3178845)) (node (lf 6715326495144419672198) (lf 12416622745) (lf 7181459523) (lf 12080685108)) (node (lf 11476967587) (lf 15235326147) (lf 69826572574767) (lf 15435874321)) (node (lf 10994520702001000833058) (lf 14027432139) (lf 3162395) (lf 12483231802)))) (node (node (node (node (lf 1335431) (lf 14630649946) (lf 1335431) (lf 1335431)) (lf 4094009381) (lf 13893198023) (lf 3326257)) (node (lf 1812111379) (lf 11363464596172608782356) (lf 12765570287955625000986) (lf 3309935)) (node (lf 102814874558611) (lf 68723570860077) (lf 131407143297191) (lf 1089660)) (node (lf 810740302977712260) (lf 127007083520195) (lf 25233924152) (lf 128653061865496))) (node (node (node (lf 188423) (lf 1015928) (lf 188423) (lf 188423)) (lf 7449485359) (lf 6107619411) (lf 3277117)) (node (lf 29139004497941) (lf 11437233557518980268054) (lf 14832853149) (lf 3473785)) (node (lf 14832607389) (lf 69823216705583) (lf 131407411765419) (lf 14630838362)) (node (lf 127005338443943) (lf 44535120437257) (lf 3293443) (lf 11275321384))) (node (node (lf 368669) (lf 62125695672361) (lf 14765670548) (lf 3293515)) (node (lf 84023517546408279848181766) (lf 31339638497305) (lf 122610245099679) (lf 3539327)) (node (lf 8191210140627843104918) (lf 1548465) (lf 68727060930605) (lf 11275477032)) (node (lf 10920724715757726105608) (lf 129206509461699) (lf 3211535) (lf 126456051843126))) (node (node (lf 1695889) (lf 12148170915) (lf 118211594469526) (lf 3318163)) (node (lf 3825410071) (lf 34638710399019) (lf 15772442819) (lf 12483338298)) (node (lf 12013887651) (lf 4899512387) (lf 110620845065368920025317422) (lf 917521)) (node (lf 129204361732267) (lf 14027432133) (lf 3178789) (lf 119860189937736)))) (node (node (node (node (lf 1597603) (lf 128658296356966) (lf 1597603) (lf 1597603)) (lf 11611234469) (lf 16040714439) (lf 3506485)) (node (lf 5570256915) (lf 99517816152213) (lf 999920078253867162) (lf 3441009)) (node (lf 120409073868947) (lf 11658617006051033448476) (lf 1071984270166769830) (lf 10200743943)) (node (lf 56627600613411) (lf 118211393151171) (lf 208915598639164) (lf 10201579544))) (node (node (lf 1237127) (lf 7449600047) (lf 6107586579) (lf 3277119)) (node (lf 12147925139) (lf 855785096552530086) (lf 69825364451415) (lf 3375485)) (node (lf 6375596059) (lf 11732412989545260630046) (lf 1062978719843958954) (lf 15704580202)) (node (lf 127005875298467) (lf 1044949476249747592) (lf 3449251) (lf 117659824472116))) (node (node (lf 1417361) (lf 11879702701) (lf 1761367) (lf 3342673)) (node (lf 118207768879251) (lf 11511308765289750265880) (lf 1810641) (lf 1187845)) (node (lf 10805813401) (lf 4765294659) (lf 15906717868) (lf 12215001142)) (node (lf 128104984289447) (lf 1679437) (lf 3326223) (lf 12214829110))) (node (node (lf 1433759) (lf 12282388627) (lf 5839069209) (lf 3391845)) (node (lf 828750302635278484) (lf 11584834534455804051482) (lf 195720318304292) (lf 14362386518)) (node (lf 2751766563) (lf 13490495683) (lf 1657386792662171728) (lf 1015825)) (node (lf 102816082649251) (lf 15906611405) (lf 3227943) (lf 13422755912))))) (node (node (node (node (node (lf 548883) (lf 128657222615126) (lf 548883) (lf 548883)) (lf 1053937981860438178) (lf 7449747535) (lf 3162411)) (node (lf 401425) (lf 33538930286643) (lf 189124053631000) (lf 3408231)) (node (lf 50029725442067) (lf 855787295844155546) (lf 1612349146651181094) (lf 15704342533)) (node (lf 3557138469) (lf 56630687899719) (lf 811059) (lf 98966247473176))) (node (node (node (lf 303109) (lf 15704391786) (lf 303109) (lf 303109)) (lf 12684992677) (lf 62127843418185) (lf 3178809)) (node (lf 12013723795) (lf 846776247694688404) (lf 68725718605853) (lf 3424627)) (node (lf 6241361947) (lf 103916399665325) (lf 1925227) (lf 12080701492)) (node (lf 56628540203047) (lf 8486430125394151096454) (lf 1720444884026638398) (lf 117659019165736))) (node (node (lf 110512261243017) (lf 16040452267) (lf 14698602707) (lf 3227973)) (node (lf 1237015) (lf 1515577) (lf 12913148743045081579550) (lf 3506557)) (node (lf 12819112095) (lf 12819292335) (lf 62129722712141) (lf 1015815)) (node (lf 8486322024707295297670) (lf 12175328513094859710530) (lf 3178765) (lf 12080578612))) (node (node (lf 918828892453732484) (lf 3959857203) (lf 52232641470535) (lf 3342681)) (node (lf 118208171532435) (lf 12416639129) (lf 811075) (lf 11274616837)) (node (lf 6644097059) (lf 5570650179) (lf 69826572574823) (lf 14362001425)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 3227925) (lf 126456320278586)))) (node (node (node (node (lf 1335429) (lf 14362329174) (lf 1335429) (lf 1335429)) (lf 4094009387) (lf 7449731143) (lf 3211569)) (node (lf 1450129) (lf 33538930286613) (lf 51133398278171) (lf 3391851)) (node (lf 10404224882845128286226) (lf 33539064504365) (lf 131407277777095) (lf 983045)) (node (lf 99517413499043) (lf 98531217785703672605851654) (lf 1859763) (lf 117657945423896))) (node (node (node (lf 1351813) (lf 983152) (lf 1351813) (lf 1351813)) (lf 1433647) (lf 14027448521) (lf 3522875)) (node (lf 1220629) (lf 34638307581975) (lf 14832853197) (lf 3408249)) (node (lf 10805813403) (lf 1564735) (lf 13355938164705535475754) (lf 13422362631)) (node (lf 100616656707747) (lf 4899528773) (lf 3219847) (lf 11275206696))) (node (node (lf 237585) (lf 8781505959783715651750) (lf 14698569875) (lf 3457353)) (node (lf 47832447000599) (lf 31339772715033) (lf 14967038159) (lf 3408255)) (node (lf 12819095703) (lf 1564861) (lf 7584194637) (lf 10200743953)) (node (lf 26940786647049) (lf 129206375243971) (lf 3293453) (lf 109963377180726))) (node (node (lf 9961593105864873607174) (lf 3691405347) (lf 122609976533143) (lf 3195229)) (node (lf 7895918115861830975622) (lf 101716973658265) (lf 15772475619) (lf 12214255621)) (node (lf 12013838499) (lf 13624729795) (lf 69826438324327) (lf 15436226662)) (node (lf 10994736874783114616866) (lf 13758980293) (lf 3195163) (lf 12483264570)))) (node (node (node (node (lf 1597575) (lf 14630715482) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 14966972619) (lf 3391797)) (node (lf 5570207763) (lf 11363446580124630417428) (lf 12765561280206010400794) (lf 3342703)) (node (lf 120409073885339) (lf 68723570860061) (lf 1071984270166999238) (lf 1032197)) (node (lf 810742502000967812) (lf 118211393167559) (lf 68726792364093) (lf 10201464856))) (node (node (node (lf 319495) (lf 1032312) (lf 319495) (lf 319495)) (lf 4228243499) (lf 5839151171) (lf 3309885)) (node (lf 10182728842672787832836) (lf 11437260579116744491030) (lf 1810637) (lf 3539321)) (node (lf 1302559) (lf 69823216705567) (lf 1071986469458690250) (lf 15435874311)) (node (lf 127005875314855) (lf 12101424440460528091144) (lf 3326211) (lf 100067638165556))) (node (node (lf 630813) (lf 11215841098488869093392) (lf 14094467220) (lf 3342667)) (node (lf 84023517546408279781031942) (lf 66524279119913) (lf 1004422578034032798) (lf 57349)) (node (lf 10805829785) (lf 1548449) (lf 8389501005) (lf 12080021521)) (node (lf 10920724719606218145800) (lf 129207314800843) (lf 3244303) (lf 128655075131446))) (node (node (lf 1302663) (lf 12148170899) (lf 122060220711062) (lf 3342687)) (node (lf 3825410069) (lf 33539064487979) (lf 15772442787) (lf 13422362629)) (node (lf 8338730055520019054755) (lf 5167947843) (lf 110621361574202983892762670) (lf 1187952)) (node (lf 102815948431523) (lf 15906513101) (lf 3195173) (lf 126457259802696)))) (node (node (node (node (lf 873787397950718084) (lf 15435956326) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992683) (lf 16040845519) (lf 3522869)) (node (lf 82814444134824463330082835) (lf 103916265447589) (lf 990912328639266970) (lf 3457393)) (node (lf 837756402579759250) (lf 11658900734477227884572) (lf 1071983720075411622) (lf 10201653272)) (node (lf 30239724216359) (lf 127007486173379) (lf 69826438225983) (lf 98967321215016))) (node (node (lf 1368199) (lf 11879702699) (lf 1761491) (lf 3350935)) (node (lf 99516339658901) (lf 855785096552530070) (lf 69825364451407) (lf 3391869)) (node (lf 4228112407) (lf 11732696719070832476190) (lf 1071985919098699946) (lf 917511)) (node (lf 127005875364007) (lf 1044949476249731208) (lf 3482023) (lf 119858847760436))) (node (node (lf 1679505) (lf 11879702697) (lf 6376054867) (lf 3359063)) (node (lf 100615985504407) (lf 12416639157) (lf 122060556337312) (lf 1089553)) (node (lf 1319065) (lf 5033730115) (lf 15906472108) (lf 12482723857)) (node (lf 128104447385737) (lf 5167996997) (lf 3391763) (lf 12214845494))) (node (node (lf 1695919) (lf 12550824099) (lf 8120885273) (lf 3424613)) (node (lf 828746454143238280) (lf 11584825526706189451290) (lf 195719646969892) (lf 14630469637)) (node (lf 3557072931) (lf 13758931139) (lf 1657386792662171696) (lf 1187964)) (node (lf 129204361715875) (lf 8707854109071898132676) (lf 3309863) (lf 13422788680))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ee3e7847b0fa1 0x146a41ec18d0549 0x38c23a483f836e 0x210e0d8851a9083) (w 0x1b0a422c2e90201 0x21262cc88478b7a 0x1752425c5d500dd 0x2c03785ad0d76)) (q (w 0x213e1cd8470909b 0x20fa428c3330b45 0xc84182483f8b1e 0x1b34310485384e6) (w 0x16a435c85c68c43 0x2a42ac00b00b6 0x158c28345a98b52 0x17262d785c88ac7))) (q (q (w 0x17562ea885780b6 0x14fc11583f300cd 0x13bc2c948598a72 0x21760d182b090b7) (w 0x1a0242fc0cf0565 0x1a8434546818b7e 0x218636086ae8d17 0x88403348638cfa)) (q (w 0x934040486587e6 0x1a36366868c90cf 0x152429648698d7a 0x150c297486b89ca) (w 0x1074433486d89ca 0x194435c864290cf 0x21be21f84728c87 0x16bc2d684e70015)))) (q (q (q (w 0x21c627184fc8b5f 0xa4a439c6cd0d09 0x185a43ac2670626 0x10fc23a486190c2) (w 0x1936355864c90ef 0x1b4243cc39b0a35 0xe6c43b487b8d66 0x9c012829690fb)) (q (w 0x170c314487f84ce 0x17f635585fc8c53 0x1a72440c4e309fd 0x1ab2441c6b10d66) (w 0x1b34365488590e6 0x22262d186ad110f 0x1abc3608617052d 0x187e2e0861e9117))) (q (q (w 0x223622084ad0939 0x223e13882df057d 0x1afa448c4bb08e5 0xdfc22948938d82) (w 0x225e2df8602912b 0x226635a868b0a0d 0x1b2c2e186990afd 0x227613c82be9137)) (q (w 0x227e2e186cb0b49 0x21c2450c56b0b41 0x1aec2f748a38a9a 0x169420885a28bdf) (w 0x16f43588594914b 0x22a63568594914f 0x17b2455c6cb0b86 0x22ac2d245ed8d72))))) (q (q (q (q (w 0x22b621f84730976 0x114a457c5bd0d61 0x22ce25b88b18702 0x168a45ac39b08ed) (w 0x159c44448b790f6 0x1b0433e48898b2a 0x22ae45585a09173 0x165245dc6c10c2d)) (q (w 0x101c2d0488b9116 0x9261248080917b 0x227245fc47f0e1d 0x159c283489d8682) (w 0x138c28448c189c6 0x231627185049187 0x211c30c48c78ace 0xa401388809193))) (q (q (w 0x2336443867a9197 0x1682300c6b30c01 0x170430248cf8ae2 0x1c5c07a88ac8b83) (w 0x1a144614605818e 0xabc456c8a90b86 0x1654430887e855f 0x1bac2d9863b067a)) (q (w 0x1bbc06b888f0bd6 0xcbc00086d7055e 0xe6c3818385027e 0x106c2688081045e) (w 0x1bec21f847310ee 0x181436e86d9018e 0x3d438784810dee 0xa5a000c8bf0df6)))) (q (q (q (w 0x15342cc40d784ca 0x8be465870281eb 0xabe03785b90bb9 0xc8415045b38cee) (w 0x97c1ac45b984e6 0x181620288bc8bbb 0x18ca31dc54d0b35 0x1a4c31e46338d76)) (q (w 0xcf6037833d0bb2 0x197a31ec8730cf5 0x221c35e465f8d9a 0x165236bc5990cef) (w 0x146236cc5bb0d5e 0xb0237bc4e10332 0x1b6430b4873837a 0x133c1cb84768c2f))) (q (q (w 0x193e350864e8db3 0xb0243fc591057d 0x9840f448bd835e 0x234606180fc917f) (w 0x180c2df86b50b29 0x145a301c1d50b7f 0x57c08048d38732 0xaf246bc2f111ab)) (q (w 0x6dc0f348d985ca 0x29c07648db85ca 0x170c3658850814f 0x127246ec59d0d7a) (w 0xae415248df8882 0x1ae432842b982d6 0x176c33a86948ca3 0x19fa470c06f0aea)))))) (q (q (q (q (q (w 0x1662471c4fb1092 0x16ac2d448e58a92 0x148416d87548b53 0x79c0db875c8b57) (w 0x1ac642486b091cf 0x1d922e3c5c700b5 0x2d414a48498a42 0x17562ea806e91d3)) (q (w 0x13ea2d6c6bb0b59 0x1892475c4e50a86 0x166a45bc2b1116e 0x68c28448ed8a92) (w 0xa9c18688ec91df 0x23ce21b85a891e3 0x141a47ac37909f5 0x211c33f48f78ade))) (q (q (w 0x23e60e5857e908f 0x170c47dc67b09f9 0x139427e48fd8d96 0x16ec33e84fc91ff) (w 0x6f428d467d8d5e 0x240e0de851e9203 0x22c16382d311cd 0x15942d048e7811e)) (q (w 0x241e0c28296920b 0x24261b981851101 0x1a8e2e186a30b15 0x14da485c0e30201) (w 0x15943b7877309de 0xb9c080490d8ace 0x234045890f81c6 0x244e35986889223)))) (q (q (q (w 0x1acc31249158da2 0x245e0d185068c4b 0x1a242de86d10b41 0x246613c83028b7b) (w 0x1674453c8a70d85 0x247635885949237 0x247e2cc86770b41 0x40a490c6770b39)) (q (w 0x1d643a889238186 0x22c16382cd05a6 0x9cc1824925811a 0x24a63668698924f) (w 0x24ae2be86cb8d96 0x1ac2477c4e311dd 0x1662358c5950a9a 0x16622ddc5bb0d7e))) (q (q (w 0x170e34285c30d7a 0x40a496c3130b39 0x11fc3a880c305da 0x1ac2497c08d0116) (w 0x10fc42749318946 0xb6c47387549267 0x175e2eb806e91cf 0x11c249ac54311fd)) (q (w 0x1a8434f4937887e 0x24e61d084708d3f 0x1dda49dc5610a6d 0x24f63bf84a30d62) (w 0x1dea49fc1b10a31 0x12f43c1493d927a 0x11441dc838508d6 0x1d440808103018e))))) (q (q (q (q (w 0x10d423d847f0eca 0x1acc33182c70116 0x1dac2a685990d86 0x24f43bb877f0946) (w 0x236a331c091011a 0x1d54240876f1092 0x1d441c282db118e 0x1d74488878308e2)) (q (w 0x198c3b4843f124a 0x1acc344808f0116 0x1ddc2a685990d86 0x1dfc26c84a3127a) (w 0x16f446346638ef6 0x1a262b0890c8b7b 0x162c2d0887b0d4d 0x241a424c4e30ace))) (q (q (w 0xe1449b487b84ca 0x198e2568662920f 0x15f2055c0ab023d 0x2f4151490d8a9a) (w 0x15342e188c69223 0x19fe359867e8b87 0x16ee2be85bb0d35 0x13ea49ec2670525)) (q (w 0x174a31ec5050c7a 0x139440e45d38d72 0x10fc22a494189c6 0x99c13287cc9287) (w 0xb40188456928b 0x92601f8248928f 0xafa352c6a50b15 0xaf24a4c34901be)))) (q (q (q (w 0xa4a4a5c353069e 0x13cc480486190c2 0x253649588509203 0x253e19d84c50b49) (w 0x2546136833305f9 0xdea4a9c1b70579 0x255627e850109ce 0x156e2ad80650ab9)) (q (w 0xc2c181813310b1 0x166c449869a8267 0x141a42cc57f0abb 0x24a4342450789c6) (w 0x24a602388d68d0b 0x16824abc39308e1 0x80c18149598976 0x257621884de92b7))) (q (q (w 0x4024afc6770b35 0xe1428b4961808e 0x5cc0b8830292c7 0x101e203858282e7) (w 0x19124b2c16d032d 0x8c415846458d76 0x1aac32349678466 0x16c2e4860e8c8f)) (q (w 0x16b400545c984ae 0x15762ae857c8b5b 0x166a4b4c3b30af9 0x1afc31d496b8a8a) (w 0x19d42e746bf8d82 0x4ac14a45cf80b6 0x2d418d829492db 0x8f411d82b092df))))))) (q (q (q (q (q (q (w 0x25ce18d859c92e3 0xc0a2e9c5d300dd 0x1b04347497583f6 0x186635986188d1f) (w 0x1a424bbc0470205 0xb2c42f46918d42 0x25e61f3857c8d43 0x147a1d6c3ad0af9)) (q (w 0x9e44a9497b8746 0x656017819492fb 0x65a0c9c02f0325 0xc41c14197805e) (w 0x70e01f81c28707 0x3c20e3c03f038d 0xfc0e040f1807a 0x71601f81c48383))) (q (q (w 0x3b2077c03d01dd 0x10443340ed807a 0x12e01d804a90cf 0x98a024c03b0091) (w 0x2442194263811e 0x13601d804c8867 0xe921d3c041074d 0x1041d443a58082)) (q (w 0x29e01e80a68753 0x1124b2c21d12c9 0x22421440238046 0xdee014837a808b) (w 0xe321c7c039071d 0xdc0d6438d8072 0x6a601b81a8835b 0x3520d5c0370355)))) (q (q (q (w 0x9c0c440d5806a 0x95e04382568313 0x96a05bc025016d 0x21c12c425b810e) (w 0x34e01a80d284b3 0xae2214c2e71291 0x138c31e42b984f6 0x16c62d8800a8c7b)) (q (w 0x2a2dac5b50015 0x173402d400b8b6e 0x172e2e5805a8b6f 0x1ba02dc5d100b5) (w 0x176c03745cd8bb2 0x17462f0809e80df 0x27a2ecc5e3013d 0x177c04f45db8bca))) (q (q (w 0x5a62f98168813f 0x162a2efc6a90b15 0x19e42ec458b8d4e 0x1786320862e8bb3) (w 0x5a22edc6410bb5 0x1b3433441698c82 0x1796360862a8bc7 0x27a2f9c6c10cd5)) (q (w 0x1b04352409f8d82 0x162e359858a8c57 0x18e2303c6b90c0d 0x1aec2fb462f8d72) (w 0x182635d86088bef 0x19ba31cc6bb0ca5 0x1aac2e246418d76 0x179e35585e68b8b))))) (q (q (q (q (w 0x17e22f5c6ab0bd5 0x1aac33245f98d56 0x16c635585b08ca7 0x17322dbc6930b6d) (w 0x19d432a45cd8d26 0x16d633a85b48cab 0x1852037c67500dd 0x18fc00546158c7e)) (q (w 0x16e31f805a8017 0x7a01ec03d003d 0xec00f407b80f6 0xfe01f801e8077) (w 0x7a020c041003d 0x1e400f407780ee 0x18fe38d801e80f3 0x7a332c735003d))) (q (q (w 0x1ce400f46698e46 0x19be38f801e8cd7 0x7a33ac727003d 0x1d3400f46798e7a) (w 0x1a963a2801e8d27 0x7a353c749003d 0x1ccc00f46a98e56 0x7e3a0801e8d57)) (q (w 0x202009c0130101 0x5c0404015802a 0x2140198022802f 0x12e015804a8047) (w 0x132024c02b0091 0xbc4b2404d8056 0xee015803a8103 0x199231fc6e10c7d)))) (q (q (q (w 0x1ba433446658e02 0x19ae382866a8cd3 0x19d2337c6e50cdd 0x1c2433c46758dda) (w 0x1a4e38c86928cf3 0x1a9a352c7110d49 0x1bc435446a78e2a 0x1aae37e86aa8d53)) (q (w 0x21c200fc70d003d 0x88429f46b38306 0xf641b846b98a6e 0xa8c11381928d77) (w 0x61443a46c1854a 0x14dc35c855e8d9b 0x11a623482b48dc3 0x1c06020803f0a3d))) (q (q (w 0x127c3708063023d 0xf401f82c28e0b 0x23242cd42838506 0x1b36189854d0d9a) (w 0x1c261b5837f0dc1 0x164a38ac0e9057d 0x14fa38dc277088a 0x5d600e817507b6)) (q (w 0x1ec43f686cd0f8d 0x1c8e045804c8e3f 0xa8c15482750325 0x1cae27885168e4f) (w 0xee2399c37d0771 0x13d42c947358702 0x9d42c947398886 0xb4152473d89ee)))))) (q (q (q (q (q (w 0x23bc3ef4741805e 0x16923a2c7b5104a 0x152441347498666 0x139427d474d8a9a) (w 0x23de27588f691df 0x11d24a4c41b0751 0xdc24b2c041007a 0x81220bc41b082e)) (q (w 0x76235cc53f0d72 0x1f5a021c2db0086 0xb443c2497f8a92 0xb6c3c4498185a6) (w 0xa8a4c0c9810f42 0x4ca4c1c0c5065a 0x7d429d49858406 0x261e13682b083eb))) (q (q (w 0x26263cf82cd0f41 0x262416882d70f6d 0x21324c5c5951313 0x17bc425498d89d2) (w 0x2636273898c931f 0x175a4c8c62b0d9d 0x263c08749938bd6 0x2656133862a931f)) (q (w 0x5c00980150cc9 0x26424c476b8ed6 0x26662f385ca932f 0x165242ac10d10a9) (w 0xcd42ea499b85ae 0x10741d2499d866e 0x268636785a0933f 0x171a4d1c3330565)))) (q (q (q (w 0x6b24d2c3c70ca2 0x269e0ec81d702c2 0x60618781810525 0x18aa187c0e3057d) (w 0x11ca276c4ed0876 0x26ae21f89a981c6 0x26b63b687370ba9 0x16c24d7c3370b49)) (q (w 0x38c07e443d887a 0x60613381809363 0x159442849b385ae 0x26de0c28500936b) (w 0x185e0c286171279 0x4c01f49b9861a 0x13bc29c49bb802e 0x25c44c980d2937b))) (q (q (w 0x8ec0e840d38566 0x13944144993846a 0x21404381d8937f 0x6f41d189ba9383) (w 0x27161cd84749387 0x1a8c47d49c781c6 0x2246063889091f7 0x1f122d7c4e90b5d)) (q (w 0x1f024e4c7c30aca 0x1f0a4e5c7c50ace 0x7bc17f49cd89ca 0x14ae29581ee939f) (w 0x4424e8c2d70c2d 0xa542db80950be2 0x3fa4e9c2670302 0x61414c49d581c6))))) (q (q (q (q (w 0x211e423859a93af 0x1a924ccc999016d 0x1f40e249d9802a 0x5433441c582ee) (w 0x12a42db867093b7 0x274e09d89d28ce3 0x44609c80990221 0x19d209cc43f08ad)) (q (w 0x1d640098017002a 0x102c4c6858a8ceb 0x1254249810d05f2 0x1d6636186bd0bc6) (w 0xc544c6c5590b35 0x268e13689a293bb 0x212a4efc5590d65 0x25424f0c337066a))) (q (q (w 0xc4447449e38222 0x5940ea48e984ce 0x7bc18049e583de 0xc46188896c93cf) (w 0x21fe071887f1351 0x752188c2670621 0x27a60198037030a 0x127a4f5c1bf0a3d)) (q (w 0xe3c23549ed829a 0x12541f08498871f 0x27c6084849493df 0x27ce13d84f70b25) (w 0x151e21385470af9 0x114a4fac33310bd 0x266c41a49099212 0x1d6621a87589337)))) (q (q (q (w 0xf6438289ed0935 0x23a40c088568e0b 0x111c42749ed85aa 0x27e62ab837a93ef) (w 0x7ba4fdc3130c75 0x1db24fec2ff02f6 0x182c2e78771137a 0x7ac2b0856d03de)) (q (w 0x9401382988edb 0x9542aa857e937b 0x21d44e989fc93ff 0x9ec382828290eb) (w 0x1eac277859304fa 0x24142b085670f5a 0x11043d786e90b42 0x1afe35f86ce8507))) (q (q (w 0x1afa382c2570b05 0x99c43a49d38626 0x21d62e7860b0626 0x114a4fec6bf0b49) (w 0xc4c4e84a01887e 0x215c0c1895493a3 0xfbc1c14a038c8a 0x281622983ef86d6)) (q (w 0x23042a688f910e1 0x281e2aa859a91f3 0x2c42d74a09862a 0x6142a7829709fa) (w 0x99c4f6c9ed1417 0xb5c389877d0e8e 0xd62506c8bb1172 0xb9c4d382511372)))))))) (q (q (q (q (q (q (q (w 0x28343cd802302be 0x1ad42e285fd112e 0x16544f085d70d5e 0x1f7416b85670ad6) (w 0x1d1c3be88351062 0xccc19b832f0756 0x266a4d3c5a1066a 0x269c4dcc6d1115e)) (q (w 0x269c4dc85a4934f 0x20644fb880c934f 0x26e625d84bf0986 0x27de4f08a0b1339) (w 0x1df43a382671372 0xb5c47489b30e26 0x27dc20688c69373 0x99c47489b91046))) (q (q (w 0xb5c389877d0e8e 0x22ec4d9868b1172 0x27de12883589373 0x185c505c581061a) (w 0x206425684df0846 0xcbc16b84bb097a 0x1e6c173815f0b3e 0x203230bc3330fba)) (q (w 0x1e6c173861710fe 0xcbc19987dd1372 0x212a30bc69f0976 0x1d1c13384c513da) (w 0x26e616b87130efa 0x26e44f6c9331019 0x279418049b98976 0x12b446f8105030a)))) (q (q (q (w 0x20642e286090046 0x131425e85d71096 0x1d1c25d83ab04ce 0x8e4d982d70efa) (w 0x66407189870fb9 0x20341cd851f08ee 0x13bc4dc879b0046 0x159c2b6882b1046)) (q (w 0x22942d185610aca 0x225c31088870c2e 0x1ab445c88bb0bca 0x266c16b86af0d6a) (w 0x269c25d88351062 0x1ffc23d88348047 0x1714485880c8b8b 0x12043cd815f05ce))) (q (q (w 0x20d439187490fba 0x266c35688870ffe 0x108c50582948b8b 0x12b408184df015e) (w 0xccc2cf87dd05ce 0x12ec45d8267065e 0x12f440c879b02be 0xf5c1e884328c2f)) (q (w 0x1104256849b09be 0x185c2d185651056 0xb5c41884bd1032 0x185e3cd815f0976) (w 0x34c305809913cd 0x50411d856500de 0x261c428819b114a 0x243c3ee83330566))))) (q (q (q (q (w 0x1e6c0af8617101a 0x221c0c085c50902 0x22ec2f2869f0c42 0xb5c35786b50d5a) (w 0x20d4418899b0ffe 0x1c8c13387470efa 0x15942d140238046 0x17160af890e8303)) (q (w 0xb5416487990fb6 0x242e0c289c08c2f 0xcd4487c56d0b45 0x22404385809337) (w 0x177e34085de8b03 0x233647588cd1209 0x269e26884cf1375 0x24d2011c0230f65))) (q (q (w 0x12dc1c14935830a 0xdbc20a83a49367 0x131e2d984c69373 0x20ba2d9c2e71361) (w 0x178436449b193a2 0x1af42f1849293a3 0x1294253899c93cb 0xc4c13389d69417)) (q (w 0x1341d5848693af 0x194c4eb80af0206 0xcdc2d0856b0bae 0xb1c18986bf066a) (w 0x1e643bc87430ef6 0x121e36682d705aa 0x121c30f86c90c75 0x1e640af89fd0626)))) (q (q (q (w 0xc4c36682d705aa 0x16ca243c0231362 0x122c4e745b382be 0x16042e388750c0e) (w 0x99c18989bd0b3e 0x159c3b6461f8622 0x5ec30f82fb0b46 0xc442a085530a8a)) (q (w 0x28244de82931336 0x1a7c443892d0b36 0x1ab444988bb0bca 0xb5c2ca86af0d6a) (w 0x1c7a0bdc31304ce 0xc464d8817b05e6 0x12b426f84231219 0x57c2cf84bb102e))) (q (q (w 0x1e644fd86c50d3e 0x12f44d8817b05aa 0xb543cc887f1016 0xccc3ed8311058e) (w 0x26c40bd84bb065e 0x212c36a899a8c3f 0x129c17e88570bc2 0x24b4504848b094a)) (q (w 0x130425f831304ce 0xbf4082888c8ca7 0x205c4fd86bd0c52 0x5ec25d831304ce) (w 0xe5c00a46bf9362 0x112c22484770d4a 0x38c0268349068e 0x202c30b887f1352)))))) (q (q (q (q (q (w 0x1e643ed86bf097a 0xc4416382d50592 0x5ec3bd84bb0c3e 0x13601184871362) (w 0xbf42a981270ce1 0x24b42cd8a090ca6 0xc4c13388930bca 0xc4645389fa82f7)) (q (w 0x1e9a243c9fb0f5d 0x1c8c3d285c508f6 0x12940c389548c2f 0x128c14187a91416) (w 0x1e8419786e705e6 0x15ac4f086450666 0x153439087530b42 0x12b4141461f8f5e))) (q (q (w 0xa0c3ac87a88507 0x185c1d584830c3e 0x16842b582af0cce 0x1b0c35e867f110e) (w 0x1b9c3a982f3090e 0xcd419b832f0e42 0x1e1416383330f42 0x1ec43d7831105b2)) (q (w 0x15742a687ae8507 0x1ebc25684df0846 0x1e9c25e87a902be 0xb1c16c878510fe) (w 0xcbc3d783130622 0x167c25d83330f42 0x1ea2141c7b10506 0x26ac3d384bd111a)))) (q (q (q (w 0x16544c482d90f0a 0x1af431482fd020a 0x12ec0bd86af13f6 0xc4c13389d30b4a) (w 0x5ee39086e70ea6 0x8360b1820d03dd 0x1ebc141817b0f61 0x1ffa011c023009a)) (q (w 0x12fc2d0404d8902 0xa0e1b9845282f7 0xc46240847d1015 0x120e016803108b5) (w 0xf2243c15f0205 0x280230bc015002e 0x163c35c461f8702 0x13ae27585628ca7))) (q (q (w 0x10342b1c1431095 0x13c427986788d73 0x1afe0a480ec8cf3 0x8cc46086850afd) (w 0x1a162b3854d0472 0x16641b984a31401 0x1a6c33f889309f6 0x15342c087670d3a)) (q (w 0x215c35c46cd89c6 0x8541bc812d0d0a 0x232c2cc859b0b46 0x224c443887109f6) (w 0x1a7434d86990cfe 0xe42b384e30a9a 0x1ae41d8857c8d73 0x159c36685670a9a))))) (q (q (q (q (w 0xeb427d4387870e 0x1b44369867f0d3e 0x138c2a683870b42 0x4b42e443878ace) (w 0x15fc10a83e90462 0x23e42cc859b0b02 0x21c427d88cb1182 0x19fc48988930d3e)) (q (w 0x153436886cf0da6 0x1121d6c56709c6 0x1121f2c40d07ca 0x1a04362859907ce) (w 0x174c32c83e509f6 0x138c2a685810afa 0xe42d186850286 0xeb42d0840d070e))) (q (q (w 0x19141bd43e58ace 0x118c1c6468587d2 0x16641ae86850c96 0x1a6c33f889309f6) (w 0xe1c20683e50d3a 0xeb42d084e30a9a 0xecc022435d8ace 0x85402d86050cba)) (q (w 0x166c2c0857d025a 0x22e4449869d10e2 0x1a1c489802907d2 0xd74282863d0b86) (w 0x15342718567075a 0x13a4134862a86bb 0xe3618c898c870f 0xeb627482690b15)))) (q (q (q (w 0x14a425f83e31349 0x18ac24a849706d2 0x177c27d43698be6 0xf961ef837a87c7) (w 0x14a627e85870525 0x196a2e1c67f0c32 0x1a6a2efc0451406 0xa0c27d463d9172)) (q (w 0x1652141c4e10b1a 0x19762be864b9106 0x1a16182821f0615 0x213235cc0cf0f39) (w 0xa8a366c3890716 0x61c47f46d58186 0x1d662c889468e3f 0x19aa3b6c6a30d79))) (q (q (w 0x1b0c2cd47a586ba 0x139c27485a890e3 0x19f633e859490eb 0x121c372487f830a) (w 0x229e1008538911b 0x230619c89710b45 0xac16382d31119 0xac243488d805a)) (q (w 0xd1c1614487805a 0x97c12748cb8366 0xc0a47fc1b511f3 0x22642ca498d8642) (w 0xc7244cc1a305a2 0xf124d2c5b70c6a 0x128c24149b186be 0x31c43786aa937b))))))) (q (q (q (q (q (q (w 0x1d2415984bb08ca 0x3c00688870c42 0x22a4199826d0022 0x1c443788719111a) (w 0x10fc4a346f58dea 0x3c00686a690df 0xbc4243488d8022 0xc7c2db8634890f)) (q (w 0x22a622084588c6b 0x11fc355839b0f49 0x44007800d0776 0x1e924a3c0310056) (w 0x121c33789470a42 0x44007800d003e 0xcec06682b28f4b 0x251e18c8a06819b))) (q (q (w 0x3424384810cdd 0x1e9437c8011001e 0x176a37cc719111a 0x139c2d480c90162) (w 0x1b6c010862b070e 0x12b445445db84ca 0x2dc04b83690cca 0x440078021001a)) (q (w 0xa5c36f8031005a 0x16642ab85cb0bce 0x22ec149831b0dbe 0x224c1c6802104ca) (w 0xc616685950d5e 0xc41b4c095021d 0xa5c17985ed137a 0x1abc45d82930636)))) (q (q (q (w 0xb340c282650b2a 0x179e1f485988063 0x1692332c557136e 0x50619d82b30282) (w 0xdec021896704b1 0x21fc27f854d06c2 0x2c408785db0b0a 0x17b432381410062)) (q (w 0x215c2e385cb0c1e 0xa5c149831b0cca 0x225c4438621071a 0x1adc45c88931176) (w 0x165435786b50d5a 0x99417986df0042 0x1262010c185059a 0x8444640318816))) (q (q (w 0x3c00686f90cd2 0x1bd437887190022 0x43e2b2886c8043 0x843768321054d) (w 0x1bd43ac802d005e 0x229426340218e22 0x17f40d5402f8b4a 0x1036206850486c3)) (q (w 0x1aaa2edc2010615 0x17f430846b790de 0x11fc24386e48c23 0x56c26f44878dfa) (w 0x1b7e25185988db7 0x1bc6173815f06b1 0x1bd617380e31139 0x169237cc7590e81))))) (q (q (q (q (w 0x139c27f46fd897a 0x13042d2471986ea 0x1d6625e89048e83 0x229a3d2c14901dd) (w 0x1c32437c4ef0af6 0x3c00886a70a9a 0x120c251891d001a 0x3400780110d4e)) (q (w 0x275424344838e22 0xb5c16c86e90dca 0xb1c010802d0056 0x1bb2015c4830e22) (w 0x1ada016c02b0df2 0xb8c352866f08fe 0x3401586ed005a 0x360108011001e))) (q (q (w 0xa5a007c2e50585 0x25f2008c17f04d2 0x147a010c2e50682 0x1c04335402b89de) (w 0x158a016c5610ace 0x21842ca4483880a 0xb2243c2cd04ca 0x874102402d801a)) (q (w 0x1a962b0851e8ac7 0xe0a35bc4bd0b41 0x3403346e587f6 0x1ba6006886480cf) (w 0x1c02099c00d0265 0x3402046ed801a 0x1be600689648083 0x1ea01fc00d007d)))) (q (q (q (w 0x3401e407b801a 0x1de0068076807b 0x261203cc00d00f1 0x344dd4701801a) (w 0x1c4600689c28e1b 0x269a30bc00d0c2d 0x53c077400d801a 0x21862c882bd0582)) (q (w 0x5400b80130cdd 0x218c475466f8ea2 0x9c28048658b2a 0xfcc2af488d8052) (w 0x229e13a82730ca6 0x5400980170d51 0x155c47a48a98eba 0x25960da851891eb))) (q (q (w 0x124c09d8127131d 0x9cc36a413b8932 0x10ee21d843c930b 0x10f61fe813500cd) (w 0x15ec3ea835d0fbd 0x269e27c862a931f 0x16742a983170b8d 0x8cc48749bb8b32)) (q (w 0xc9c1948066921f 0x270e101853c937b 0x14b2234c58908d1 0x76c1ac49cf8a86) (w 0xc140b8812f0326 0xb7c15482bd0606 0x214a097c0610682 0x4be1a0812f0262)))))) (q (q (q (q (q (w 0x76e3bb835d0efd 0x236a4e9c5ff0351 0x3c416b87550a42 0x40406180b90cea) (w 0x11ec3a887650206 0x1d42ca82c708fe 0x234045807300e2 0x1d5246dc45d011e)) (q (w 0xd6433882f10cca 0x1664197830d0636 0x15341c685a50b36 0x24bc33a877f0eee) (w 0x1cc03886dd00ea 0x1d44047808d0106 0x161c14b407388fe 0x30c22a408389fe))) (q (q (w 0x224c45c8072811f 0x236c35688870d5e 0x137c26b84890976 0x1d4038808d0122) (w 0x284078407388ba 0x169a36ec1030202 0x1ca2d3c3390ada 0x1ce0ed876f0cc6)) (q (w 0x1d5621a89910df9 0x236e315862310bd 0x1dda471c54d11c5 0x1e0c277876f06ba) (w 0xdcc4668776925f 0x1e0c25d858d08a6 0x13f2466c92f0ee6 0x233426f492f8a92)))) (q (q (q (w 0x1dfc3318091011a 0x13240398768919b 0x1ce048808d09be 0x264620284110af9) (w 0x15fa4eac2e512a5 0x15562aa859b0426 0x275e2b683390b45 0x18fa4fec44d0b25)) (q (w 0x5d414084530e12 0x198c466807500be 0x129c252885682eb 0x1d840ba85928c7f) (w 0x24143a485610ee6 0x165435688870b42 0x171421f875d124a 0x1cc3a887690976))) (q (q (w 0x1ddc240847b09be 0x23404587830ef6 0x5d633188cd0122 0x1a223b0c2730b25) (w 0x221c39985a107b6 0x157c3b786ad0736 0x17402f835d0b2a 0x135c3bf84bb0116)) (q (w 0x1d4038878300e6 0x198c046809109be 0x1763bb81750eca 0x1dbc3a885ab11cd) (w 0x24943ae81db0b8a 0x1e0c03984d700ba 0x137c045807100ea 0x198c04881750eca))))) (q (q (q (q (w 0xe9a02ec77b011a 0x15442e3405f86de 0x1ce0b5819280e3 0x13f418681790541) (w 0x1d62a484e511da 0x1a82045c9210b45 0x8e4283408d84ca 0x13f2048c5730b46)) (q (w 0xad20bac4e902c2 0xdf422941db84ca 0x22e445d8528874f 0x16ae0d782bc8a53) (w 0x14e2331c0c31285 0x5b40c946898406 0x194e1b786528d43 0xa923a8c3130b35))) (q (q (w 0x47a3aec0c305de 0xb8c16047658036 0x164a3b4c27101c6 0xccc4c3476f887e) (w 0x1dde13682b48ee7 0x922386c0150e19 0x54376424980ba 0x1dee02e8013002e)) (q (w 0x1dea3bfc0a50f49 0x104c1df477b91a6 0x13bc33c47838776 0x1afe05286be8cf3) (w 0x17a0b6c16d0ac5 0xd7c1f2405f882a 0x158e17288ca87cb 0x120a3d2c4f71385)))) (q (q (q (w 0x13944e744838112 0x233638189ac9197 0x21fa1b6c36d0e11 0xa14011470985ae) (w 0xe601c86cc90ff 0x177a011c1c90045 0x9f438a45df8112 0x1c562a5871e8d9b)) (q (w 0x1c3238fc2850045 0x3ac239470d80ba 0x239e125870c91a7 0x1a9a433c14f10cd) (w 0x17400a80170026 0x24860d982bc8d4f 0x185a492c4e309f5 0x47a4c3c05d0026))) (q (q (w 0x1db42cc49ad814a 0x1ee413687b68edb 0x8f420588e09387 0x178c2d285a10926) (w 0x4fc235440b910e 0x23624e7c4c50b4a 0xd743e248d98366 0x36606c80769407)) (q (w 0xda2073c0e700ed 0xda624b8493027a 0x62224bc47b0f79 0x1eda503c1a3034a) (w 0x15bc3e14a0d85a6 0x133c1cb8936941f 0x26b60a489ac9423 0x21e2509c01b01dd))))))))) (q (q (q (q (q (q (q (q (w 0xf5410348798a42 0x9141024a15803a 0x14dc1238204942f 0x12e40334a198a7a) (w 0x70250dc05d096e 0x146c39581c18496 0x284076424b8b1e 0x146c4338518943b)) (q (w 0x276a433c05d0582 0x1c9a4edc05d002e 0xaa205fc0bf05da 0x26f2393c22b0452) (w 0xff422c49bd80ba 0x5c4ec4a1f87f6 0x21e402549d980ba 0x65a510c05d03c2))) (q (q (w 0x13944974197844e 0xa940c6803c925f 0x288e2c88443088a 0x17425a84b300cd) (w 0x19e02e80668967 0x122025c05d0095 0x174374404980ba 0x4ce02e8132896b)) (q (w 0x4a00bc05d002d 0x17400a401380ba 0x1ba602e8700802b 0x185a380c05d0e21) (w 0x174006461780ba 0x17602e843c801b 0x10f62d188a511c1 0xb4c3c783211309)))) (q (q (q (w 0x5ac2dc4711858e 0xd0415e48e1858e 0x1aac2c888e1130b 0xb1c21f84450886) (w 0x1e9c0d7898491c3 0x164447087bd05ae 0x10fc22284430d56 0x1c443de48e1858e)) (q (w 0x10fc47087d1059a 0x21b440447118b2a 0x1aac101880703d6 0x238621f84450886) (w 0x1a3c47085651011 0x80c40387110d5e 0x10fc22284430d56 0x14e2470c43f101e))) (q (q (w 0x15842b288070abe 0x4842d1806300c2 0xc24181814b065e 0x203c22285910b1a) (w 0x289621f88090882 0x2894186863b1019 0x224c21f88e11012 0x1c4435688870d5e)) (q (w 0xc9419180668e23 0xa94061878e91c3 0x7fe0ff8014944b 0x1e3c3d380c31079) (w 0xb3416982d10f7a 0x111422186ab0b22 0x1ef241ec2c7087e 0x1e9c43f82db144a))))) (q (q (q (q (w 0x1aac2c8816b035e 0x1c443f184450886 0x20f43e882c7101e 0x1a942d14a25887e) (w 0x1af429288870732 0x1534402859b10ce 0x30c1868a2306ba 0x203c406858d0daa)) (q (w 0xb0421f844510c2 0x288e2c882bd065e 0x77c433835d1009 0x129425385d483bf) (w 0x1694504859d0982 0x178436786c91336 0x232414c45e18bca 0x40c2a680af0b36))) (q (q (w 0x7ac0bb817903be 0x21fc0af85e105f6 0x288c3de831304ce 0xd241a380150802) (w 0x289415e8861065e 0x1634163883d0fa2 0x1d9c39886fb0b22 0x1f8c22284430d56)) (q (w 0x203422088030e22 0x26ea0efc43f101e 0x13042e9884b0c7e 0x224c50485a5114a) (w 0x1ab4443899b0d5e 0x282c2e989ba8bc3 0x5ea31fc3371412 0x266c2f0863f0ad6)))) (q (q (q (w 0x1abc3568893110e 0x5ec0ef859482f7 0x200c3b387310df6 0x203438887e30882) (w 0x10fc404843f101e 0x162c17b852e83bf 0xbde36886cf0d1e 0x178628c899f0a35)) (q (w 0x19a31fc18d0541 0x237c24d811707a2 0xcac03346c98882 0x1b641244711865a) (w 0x1da4071830f0852 0x6dc160476984e2 0x2186173889c907b 0x3f2120c24104c5))) (q (q (w 0x115207ec2f102be 0x13c401e48c99436 0xb8449048df89e6 0x1c0423c499f84e2) (w 0xb8441e49bb837e 0x543554a0984e2 0x102355c0170026 0x282e1d083a30026)) (q (w 0x288e13882e112a5 0x261a2fcc5f90b95 0x282a512c57b0af2 0x261c1604a27802a) (w 0x92413882df068e 0x5c34942498692 0x219c4ea46938026 0x21f407488de9453)))))) (q (q (q (q (q (w 0x28b61a083049457 0x147a517c2e51079 0xd1c5134a318742 0x102513c3a30692) (w 0x97c0f04a338742 0x28de26c8452946b 0x28e62908395107d 0xc4c3a889d105f9)) (q (w 0x215608488549477 0x261a09cc0c30271 0x11cc1d18a3d81c2 0x6441544a3f88e2) (w 0x1e2423f87d09483 0x29161fc87109487 0x1652349c0150d25 0x3c2442c507110a))) (q (q (w 0xc2a523c149014a 0x19c2524c14f0292 0xb044544a4b87ce 0x19aa526c2c7059a) (w 0xb42b385650cf2 0x19ae23d87ba805b 0x19e640488eb100d 0x1b52527c4f30b25)) (q (w 0xb7c1504a5185da 0x20aa52ac71114a7 0x47a475c83111d6 0x63c033411f8262) (w 0x4c613d8a55018a 0x1f1a52bc35d0fd5 0x150c4184a598046 0x5da52dc74d1056)))) (q (q (q (w 0x11f43cc41fd83fa 0x203223ec7fd1016 0x20ba52ec7ff08f6 0x1d342cd4a5f86ba) (w 0x28e051811e94c3 0x3ba08fc2df0d81 0xe740204a63814a 0x11cc49b898701d2)) (q (w 0x1f7c16687ca94cb 0x283e50787c094cf 0x1e2a534c2710549 0xa9a535c7e308fe) (w 0x8c3e44a6d8e22 0x27243e540238f66 0x8e01187ee9393 0x1fb441b8a590f61))) (q (q (w 0x28ee1338a3a94b3 0x20dc41a8a5f1041 0x203c23f879c94bf 0x26f64de82a694df) (w 0xa8a538c1b70a3d 0x9f40564a7385be 0x52e0a7814b00ee 0x29a208fc271023d)) (q (w 0x9c452a4a7585c6 0x29a61708a6894ab 0x29de13a82770df1 0x164c39e827700ed) (w 0x26f613989bc8e7b 0x1f243ee808d0f35 0x9fc37c408d901a 0x209a53cc5930502))))) (q (q (q (q (w 0x20722b7c81f0ade 0x15be2b785670aca 0x23ba53dc1850f91 0x1f724bfc7d712fe) (w 0xb1253ec7ef0666 0x185e00986170e1a 0x1e363c7847b0f19 0x261a53fc14d0145)) (q (w 0xafc15e803d0372 0x25164a289c28373 0x270e27b81ff0a71 0x1f62540c31305fd) (w 0x11ec4004a8386ba 0x2a1e2648936950b 0x298a544c1910541 0x6cc15e82c505d2))) (q (q (w 0x24b43e246178c2e 0xb3414a492d8fd6 0x78214ac7d90f8a 0x1d243ea418b8316) (w 0xb643c44a638fce 0x91c29e4789859a 0x11fc3c342478a6e 0x2a3617582a49517)) (q (w 0x1f6a050c0a10079 0x17e40c44a8f84da 0xbf411b81ee8bf3 0xfc00742fd85fe) (w 0x97411642ff807a 0x296052803c9523 0x2a4e3f5887f0f89 0x2a5638882eb0541)))) (q (q (q (w 0x1fca54bc5450afd 0xc463c6831108fe 0x3e615e80f90589 0xaf2162c0df130d) (w 0x20ec3ed478d837e 0x1fdc23d88049077 0x7f60fe80149533 0x140254dc0910ba9)) (q (w 0x224c5304a9d82f2 0x9cc1908a50953f 0x2a8e101830a9543 0x5da53dca7b0f65) (w 0x6ec00a41f783ee 0x7f613f84f303fa 0x2a9620d841f0a3d 0xb1c16682c30d51))) (q (q (w 0x1682354c03d007e 0x9fc5514aa78ade 0x256e13f895a9547 0x7ce19181f31521) (w 0x2a4647789b70f59 0x23be54888ef0f85 0x14f2548c94109f5 0xf423b4aa9843e)) (q (w 0x91410344778082 0x962122c9270612 0x2762493c5d30c1a 0xd5c26f49d98026) (w 0xc8c0b981f686af 0x7de449896a82e7 0x126c08b83cd00cd 0x137a1e6c44d093a))))))) (q (q (q (q (q (q (w 0x1b5c2d14aab82be 0x28b613c8a2c8daf 0x2ab619182210605 0x28b2557c56f0b45) (w 0xb6c3c34ab191c2 0x99c17d4ab385ae 0xb343e74ab58626 0x36c01e47cf8f76)) (q (w 0x2ae634886d2956f 0x2aee3f588510fb1 0x209a55ec249057d 0x7da47bc81f11ee) (w 0xdea0fbc6cf05ee 0xb7c15e42f78c92 0x224c03a4abf84e2 0x10244d840759172))) (q (q (w 0x1a8610e86a09583 0x22e42ab85e71249 0xfac27d45e79126 0x1aee27a86ba9587) (w 0x168c119823903a1 0x4c4ed42399326 0x1b2625986c89327 0xe2e2b8838b0a09)) (q (w 0x1ba627b827f0dd1 0x11de23b80dd08e5 0x2a524edc38d0b8d 0x2a5613980650322) (w 0x1ef22d5c27b0b55 0xbfa562c7e304ce 0xb9417fc5ab0d9a 0xbac0c881e08d9b)))) (q (q (q (w 0x2b26346867a958f 0x2b2e404835d1019 0x5da4abc95714ed 0x80c0bb4acd89ee) (w 0x23c5228a50959f 0xdf453b4a458272 0x23a09cc139148a 0x8940f04a458946)) (q (w 0x26544d041e1844e 0x1ee416c878a844b 0x141c118857e9343 0x141e345869f0ad2) (w 0x1aea2b4c0dd0079 0x3d449646bb889a 0x29de1308358925b 0x2b46175818d0551))) (q (q (w 0x40251eca3d08e5 0xc020a3c147029e 0x14d40bb4ad3820a 0x2b0e1f48ac295ab) (w 0x1f1a569c1eb15a5 0x6c0764ad78592 0x2b6e52b87f095b3 0x157a2ddc54d0b75)) (q (w 0x159c41c4add87fa 0x2a4c4194adf9062 0x91c0b6853c9527 0x2b8636785a28a7b) (w 0xbf2479c43911e5 0x8ac02e4ae3812a 0x26c61ef89b080bb 0x2b0250ac07f1429))))) (q (q (q (q (w 0x6fc3804ac187be 0x4be138812e8e03 0x2a02481c4f31205 0x9845634a8184ce) (w 0x4e621f8138958f 0x92a4abc59112ad 0xb8c3b4424b803a 0x2fe03080be8ed3)) (q (w 0x5ca532c43f14c9 0x9cc122417384fe 0x249e0438926848b 0x2552386c70d1499) (w 0x22342ef4955911a 0x4be194812e8bbf 0x24e205fc32d017d 0x261c38643298892))) (q (q (w 0x7de2a281f68e1b 0x1fba33bc6770e91 0x2a0c3ee493995b6 0x27f627a89fc949b) (w 0x168419785610dd1 0x9e415e4a838b4a 0x81e342820695cb 0x2482342c0e31179)) (q (w 0x261a45ec2790696 0x37423a492181d6 0x1cec3b885d495cf 0x1842af45d58e0e) (w 0x280c3e4406180c6 0x1f52383c7c10f96 0x280e3ef8771949a 0x2ba63c9835d0f2d)))) (q (q (q (w 0x1f9a575cacb1009 0x12cc1e649399272 0x4ce1008132879b 0x1e6a259c95f0b49) (w 0x107428d495f95d2 0x105428b441d8a32 0x239c28b4aed8832 0xe541254aef8a36)) (q (w 0x2bc61d184708497 0x2bce01f80410a35 0x13942968ab90b45 0xdc255cc5650a86) (w 0x10544814af5873e 0x81c18544158832 0x106c20f8516840f 0x107e2bd853e8833))) (q (q (w 0x15724b2c57b12c9 0x128c4724af78a9a 0xa0e45c88930506 0x26f4193821d0611) (w 0x6d428e421d84e6 0x14764708302864f 0x26f641485491069 0x976191825d06b1)) (q (w 0x2be63e487090f65 0x2bee3e083131045 0xdc257ec0c30551 0x190c4d84aff872a) (w 0x2bec3f343e587ca 0x1f1418987ea8c87 0x21a453049b19062 0xbc44b0452d8a5a)))))) (q (q (q (q (q (w 0x1e24506878690d3 0x1e2646288228f0f 0x25863ab890b0ea5 0x147a193c521064d) (w 0x17dc0c44a0d874a 0x17de27986c08313 0x2bee3ec82cd0f89 0x2c063e882cd0f79)) (q (w 0x1aba1b7c36f0749 0xac254fc595153e 0x232a37bc62b0dee 0x1d443db48cb8aca) (w 0x163c5384b038f9a 0x6ac308825694e3 0x5860b082310422 0x18ac2e5843b0ce1))) (q (q (w 0x23b4561828b0636 0x1c5444984e511ca 0x8c645c892f02fe 0x792308c01b01e1) (w 0x203a38ac18d035e 0x29040334aeb95d6 0x97c0f34b058e22 0x57c4bb4b07836a)) (q (w 0xee2584c2f10186 0x5744bb43918722 0x163c2c8837082bb 0x2c361c0845a9617) (w 0x21e2587c1df08a5 0x153c0384879836e 0x2c46544806680e3 0x21c2589c1511439)))) (q (q (q (w 0x2aa403345c38b86 0x4d427a83f906d6 0x77c22a413580ba 0x7060e0851a86d7) (w 0x1064577815108e9 0x11bc0a88aee87f3 0x257625b895c90e3 0x19ba554c47b161d)) (q (w 0xec4c382db11aa 0xb1c00a80170026 0x11fc46b866e91ab 0x4c01d89870d56) (w 0x11d4587c017002a 0x1044c388d50cd2 0x10600a80170026 0x23c25186b10d4d))) (q (q (w 0x2bc43d88a88cd3 0x40407d88bb05ce 0x2c3c0af86af1326 0x19bc33486750b2a) (w 0xec4c386ab08fe 0x540098017003e 0x5c37c89d90082 0x1cd2020c0150026)) (q (w 0x30c33a40fb8862 0x1654163870d01fe 0xb42d086d1115e 0x11043b58693097a) (w 0x261c355847f0cde 0x5c00f89d90076 0x1042c880150026 0x1872009c041087e))))) (q (q (q (q (w 0x86431a40158bb2 0x5e14b82930252 0x1ec03c80770025 0xb608682fc803f) (w 0xee2d0823d0b49 0xd401b81db0e51 0xa4c0948998806b 0x1060bf80050022)) (q (w 0x18843a488911345 0x3140334079910e 0x40610d826280f7 0x1bb2006c00d08f1) (w 0x11640c684450886 0x157c45383fb151a 0xbac39384ef15ba 0x110c21f8a0c8433))) (q (q (w 0x2b742af83fb08b2 0x13bc03f857b036a 0x8f629082eb0e4e 0x110c546818d00ed) (w 0x1164009871b0b22 0x157c10c83fb0af2 0xbac39384ef15ba 0x1c9c2af4077847a)) (q (w 0x634579421985d6 0x16442228443151a 0x8f450f8218847b 0x79203bc4ef00ee) (w 0xdc457f85150096 0x164403283f3114e 0x22fa10cc4ef12ca 0xfec1be80670096)))) (q (q (q (w 0x2bfc2988516847b 0x9840f4804b072a 0x2bcc11e821900ce 0x30c05e84ef05d6) (w 0xa7413a8591018a 0x12f433b421980ee 0x1fb440588370b32 0xc4441a88170fb6)) (q (w 0x56c1ac8153126e 0x164422941538946 0xf54009815302b7 0x144c01f86bb1616) (w 0x12c1308ac7036a 0x1dc06280c300ce 0x9cc13a82eb0a82 0x1c44290827704e2))) (q (q (w 0xff40ad403f8ab6 0x12c563403f807e 0xdb403b85110186 0xfec1c1855b0abe) (w 0x156a01fc03f0a42 0x2c4201fc03f0432 0x1de17589830e22 0xfec1fe844308a5)) (q (w 0x54e00f803f00ee 0xa8c15080bd031a 0x288a10cc03f05d6 0x111422c423d8492) (w 0x2a941ab4249817a 0x146428f8521074a 0x156c2998453087e 0x6c40c684f302ee)))))))) (q (q (q (q (q (q (q (w 0xfdc10c8153003a 0x1dc1fd83fd0492 0x1594417403f807e 0x866169879682a7) (w 0x113400f42498fb2 0xb4c3ef4263889e 0x12f440642938f3a 0xff61a2801287ab)) (q (w 0x15e4226c57b0025 0x11e655d8832889f 0x64a20cc41915dd 0xf2c00941938452) (w 0x8a6512853710de 0x1e52289c5430cb9 0x115228ac79d0aca 0x137a25cc0c50972))) (q (q (w 0xc4423e4145828a 0x11d4438847088fb 0xfe61fc84708a63 0x1b6a299c4f10742) (w 0x15ec127454389a2 0x6ee00981bb03fe 0x93e3cb847f1011 0xcd62b983350b45)) (q (w 0x1ada05dc0bb003d 0xd743fb45738ace 0x20f230ec7fb0ffe 0xd2c2ed4635907e) (w 0x112c224801e8bb7 0x19a6277876e8897 0x215a337c57912f5 0x6aa1bbc5ad06ee)))) (q (q (q (w 0x166233ac4e309d2 0x13cc2f0467793ca 0x54400945e1803a 0xa0400f441b8836) (w 0x9d413b801e8503 0x7060e085168d27 0xd043da887f0f45 0x9e412082bc8d4f)) (q (w 0x90410d83028483 0x105a10dc27906b2 0x8a421083fb0886 0x28941cf83cb085a) (w 0x81c354801309de 0xc2c0b882430386 0x70e26586c882e3 0x70c13c89fd0371))) (q (q (w 0x6f427587aa8373 0x241425d83cd003e 0x1b0c35e8913110e 0x4840dc87ad12d6) (w 0xaf406d819902e2 0x2384192842910c2 0x57c10d830d0646 0x1e8c353878504f2)) (q (w 0x1ecc3d787b510fe 0x1e7c163898905b2 0x1bc2608ac081b7 0x10240f6860b0caa) (w 0xf6072803c82e3 0x3963f882670f95 0x702056c0ad003d 0x6e613882771466))))) (q (q (q (q (w 0x1caa0e0c95f0f39 0x13cc00f41c38742 0x9d40dc422989e2 0x244411441b98b1e) (w 0x211c28042418b1e 0x9de25d89068487 0x146c20c82bb1375 0x2b9a185ca270692)) (q (w 0x237a114c2290a1a 0x61447d40dd81ba 0x30c53a432584ca 0xdb43728536873f) (w 0x15e43bd436d87de 0x9fc14043cd8026 0x266c129889a8503 0xf364b283cc84a7))) (q (q (w 0x105e38d8739003d 0x21121d4c01d0751 0x1343cd4421808e 0x3c600c80f0809b) (w 0x3b2077c01901dd 0x6409040ed8032 0x6e00d81208033 0x7a049c093003d)) (q (w 0x9f400f40a98152 0x9f6222801e8243 0x7a08ec11d003d 0x3a400f40b98172) (w 0x46608c801e81d3 0x7a08ac115003d 0x9ec090401f817a 0x486221827c817b)))) (q (q (q (w 0x176a13eca390179 0x1124299444584f2 0x143613d868489d7 0x3228dc26d13e9) (w 0x149c296400d8896 0x104c26789368a5b 0x54451244138866 0x1d444e88ab48a67)) (q (w 0x195650d84528bb7 0x1a1627884f30141 0x13f427d817f06ed 0x1a942d043778b5e) (w 0x2a6a237c4bb08de 0x31c23546a58bce 0x1aa61cd8a868d4f 0x104a261c4c31141))) (q (q (w 0x53c07743f587ea 0x228c145859a8827 0x138c45c88930c56 0x1aae057845a8517) (w 0x25b448d46bb86e6 0x1b2613282cd0636 0x1b6e16682650281 0x1032376c8670579)) (q (w 0x1402206c8cf0ae2 0x1be62e38071030e 0x29605281490035 0x214c05281490031) (w 0x4bc16f8341113a 0x4be1388abc814b 0x1c361a383490025 0xe0438dca1b08b5)))))) (q (q (q (q (q (w 0x112a393c32b0e22 0x106239ac58d1086 0x11d423880e101ba 0x134400940dd8e6a) (w 0x13c428f476b899e 0xaee48180e90576 0x2bc23bdc1850471 0x129c4b9478583be)) (q (w 0x20fe17288bc907b 0x1b5207fc0b901fd 0x8ec28242e385c6 0x1344469423b8a12) (w 0x210e27880e88a13 0x1b642c8870d061d 0x38c2e28723138a 0x16544c582c71566))) (q (q (w 0x22bc3cf87070f8e 0x73c1db430f8d86 0x109c1c285010b06 0x1efc3388a8707d2) (w 0x5ec45c869f0c9e 0x1c9437586af0d6a 0x2aca422c54d0eae 0x21142ca898b0b8a)) (q (w 0x21163cf87230f76 0x16544c589c71565 0x211435487bf02f6 0x1c9437587c7087e) (w 0x2774383879f0eae 0x15342cd831701ea 0x236a187c7c5061e 0x13bc53c46a9886a)))) (q (q (q (w 0x8a2423c4eb108b 0x1a4c2c942298b1a 0x20c4087882a90a7 0x15ac25f88aa821f) (w 0x2dc0028ae290c3 0x21c617688d0800b 0x26ac2b184cf0025 0x21ee07185638a12)) (q (w 0x4c53b81b303c1 0x77c43d41e18e1a 0x208a448c82f1012 0x1594409489b95be) (w 0x13cc00f48a1902a 0x26cc22b48a789e2 0x13c400f85f69153 0x135a2fbc58f09e6))) (q (q (w 0x4a03ec07f00fa 0xd2e181834d0696 0x1a4a26bc0b908a9 0x164a125c2710496) (w 0xf0c42548bf8502 0x139c08688550b5e 0x1e3416282be8787 0x220e4418582858b)) (q (w 0x3b2467c27114a5 0x3b6499887d02a2 0x2472469c86f0025 0x129c48d48d58946) (w 0x237e2a6877491b7 0x27ea483c8930ea2 0x58c54049119126 0x2132247c48f0876))))) (q (q (q (q (w 0x269a426c7430e1e 0x1d442f28267091e 0x123e44983130b3a 0x173c2f4860b0009) (w 0x1794133838d0b6e 0x1d441f58025120e 0x224c189859d0256 0x149c45d83130532)) (q (w 0x99c44987510e9a 0x1d0c43a89da800b 0x18ac00282d90162 0xfac012893d120e) (w 0x224c2ce812b0ea2 0x22ec13383130532 0x17a41c685b6800b 0x16743a883eb120e))) (q (q (w 0x2da2dbc8930626 0x1404b85b701ee 0x16740958025127a 0x99c18982991126) (w 0x123c2e540059176 0xfac0138907094e 0x1d4410b83130b3a 0x19c204bc0051126)) (q (w 0x22ec13382d912de 0x1410b8027120e 0x1d44189859d07d6 0x1cfc3cb80971126) (w 0x16d205bc911105e 0x18ac3058439086e 0x224c47684f905fa 0x58c10b80270bca)))) (q (q (q (w 0x49c14a8a811122 0x22ec13386710256 0x85c01389070bca 0xc4c2ce83eb000a) (w 0xa1454988930ea2 0x25c488873f05e6 0x1605b89110e7e 0x160028911105d)) (q (w 0x22c204bc7010a31 0x16e205bc0671436 0x1a4c03b40f785d6 0x85e1388a72824f) (w 0x95a14ac01f08a9 0x11ec0ef448f921e 0x147c51282c08b3b 0x30c3a745b789de))) (q (q (w 0x24ca380c47f0bd3 0x12043b1887d1626 0x1c043b380c30e9e 0x224615581c912c2) (w 0x147c238853308e9 0x115a299c4ef0742 0x11ec3b188b186fa 0x164434985330ece)) (q (w 0x244e23f81de91db 0xa9442d82ed0e9e 0x6640bc889111da 0x2144b081d71382) (w 0x2892448c1c9010e 0x147c43b88ed81d6 0x1d3a49ec4ef0736 0x1d9c23f870114ea))))))) (q (q (q (q (q (q (w 0x5e43ad8525127a 0x75c4e088910332 0x165435a889712c2 0x1de40e48087010a) (w 0x166c18682e283af 0x160c3ba489184e2 0x22444886c50d3e 0x1d6c3ab88df010e)) (q (w 0xb6c16882d70e9e 0x75e3be81d70ef2 0x1de416b85bf1215 0x224644185948b7f) (w 0x1d6c20e870d15c9 0x1d7c16382c90332 0x1804483890b03a6 0x21c042869d0d36))) (q (q (w 0x1d5c0c281d709de 0x1dd42a685830efa 0xb263be80870112 0x10fc499873d0831) (w 0x106627784eb0736 0x1d3c17687270da9 0x10643b3870108fe 0x248a125c7790496)) (q (w 0x1d3c176841d82be 0x92c3b187230902 0x7240eb82c90ef2 0x1abc44988f083af) (w 0x13c03485d50b2a 0x144036805300d6 0x17a2125c1d70efa 0x295450e42c98902)))) (q (q (q (w 0x24cc43e80fb09a2 0xe6c0e480c30092 0x1c043b382c90ec6 0x1da43b1424b8496) (w 0x17a638082c90ece 0xb6c3ad874f054a 0x1de412582c705a2 0x92c2df87568497)) (q (w 0x2242a288908497 0x6043ba45bf810e 0x1d6c15e832f0f02 0x74c16382d10332) (w 0x1a0c44385c11382 0x21c042892f0cf6 0x92c0bc81d70baa 0x1ac036804f0ef2))) (q (q (w 0x1df4028805300d2 0x1d5c138875a810b 0x1de40e9c2d705a2 0x16fc3ba4085810a) (w 0x1a40eb85d50ef2 0x1b4029806b009e 0x2163be808500a2 0x1dd42b3864b0b01)) (q (w 0x14c04288cd0ef2 0x1ac028806d009e 0x2612027c78100d2 0x17a42d9405184f2) (w 0xb443ad82d70eae 0x1de402782db0e9e 0x1a639382e280a7 0x1d9c23d87010ec6))))) (q (q (q (q (w 0x1d5c3ad874f00a6 0x74c16b82d105b6 0x56a027c779009e 0x62a029c0bd06fa) (w 0x19c0508261035e 0x62a035c38106fa 0x14844a4406d84c2 0x257421880fb077e)) (q (w 0x2840d7806d00ce 0x1ac229406d80d6 0x24a40af81030182 0x2160278753008e) (w 0x286c0f0842f0721 0x1ac0368443010a 0xb34060875b01be 0x57c49487570206))) (q (q (w 0x1d3c3b18b09008e 0x1d4c22e847f08f6 0x1d5a035c2c7009e 0xb64009870d133e) (w 0x2104238874f099e 0x1d4c22483930a12 0x1b60358767009e 0x1d5c09381df1165)) (q (w 0x1ac027875305b2 0x1d3c02385c4810b 0x13c3a9806d010a 0x1d3a036c06b0ece) (w 0xb3416987571612 0x13c3a9806d0eb6 0x12e425b8b0480db 0xb343ab82c9011e)))) (q (q (q (w 0x12043a7887b0eb6 0x1d9c03687630b3a 0xb1c027875300d6 0x1d740c888c8809f) (w 0x634090406b8186 0x194c05e406d8eba 0x147c01089d50b56 0x1aa042c4ef036e)) (q (w 0x1534441406b80da 0x13c04380890b2a 0x19a027c7750efa 0x13c3bc4087822a) (w 0x7a40d88196809f 0x21a2044c35503ce 0x19a08ac15701b2 0x7ec08c8113079e))) (q (q (w 0xd743a5418b8406 0x75e240871c83a7 0x74e39f81d30e8d 0x372125c2e90a19) (w 0x213a06ec5210736 0xb261cd85210e6a 0x21e431a89011085 0xe461cd852105ca)) (q (w 0x1d0a1e7c1d30e6e 0x11ec398444388fe 0x1606138806a8a1b 0x180a2cec9130e85) (w 0x1d0c01b803305ae 0x21ec38e45b3830a 0x1d0c16682d90e52 0x8401a45bf887e)))))) (q (q (q (q (q (w 0x1ab400286210e5a 0x16fc01ac5950d5e 0x74c39b85b30e42 0x1c822d9c7430e8e) (w 0x16fe3a182d70b7e 0x75e3a1808f03ad 0x10fc2d987251262 0x1c8a2e0c7430e8e)) (q (w 0x57c0618923160a 0x12e425b84810e3a 0x1d0c21f85b30e4a 0x1cbc39f85c1058e) (w 0x10fc2d9872503ae 0x1cbc3a1850d0e5e 0x74c01a873683af 0x1d0a01ac7430e8e))) (q (q (w 0xa0c39d450d8b2a 0x1cdc1cd841907f2 0xa0e0eb874703a6 0x1674141847f0e61) (w 0xd43928b090e3a 0x1cdc290873f0a9a 0x1abc3a3874303a6 0xa9a01ac1d70a1a)) (q (w 0x1c4452a8a1d014e 0x21f449980fb09a2 0x12422187310736 0x75c0e9873701e6) (w 0x7540bc89e90e4a 0x1ad444b8033006e 0xa0e01a87210a1a 0xa0c38e86df011d)))) (q (q (q (w 0x1c9435788930e8e 0x225c01a872113d2 0x1cfa1fcc50d0d6a 0xa9220cc7470a9a) (w 0x164438e80c305da 0x5e420c83f90506 0xcc4f4872503aa 0x143435a8897006e)) (q (w 0x1ca2019c0350e42 0xb6c1698721079e 0x16fc39281390e3a 0xd601981d70e86) (w 0xb44394827100d1 0x75c0618b090e42 0x1cc423f871d0066 0x3e201bc743006a))) (q (q (w 0x9f40db868510ce 0x1ca4290892912ee 0x1c9416b82cd0e42 0x11fc38e815f006e) (w 0x74c39b80350e62 0xcc16381d70e86 0x164406188b08067 0x3c405440358d26)) (q (w 0xcac0a886111192 0x4e40618a5110e2 0x1c4201bc03502be 0x57c01b8a5112ba) (w 0xd45284037806a 0xc04092811080d3 0x8fc08040a985f6 0xc04107852a81e3))))) (q (q (q (q (w 0x264305862b12a2 0x1044069806f0136 0xccc4d188c10282 0x179413688510e92) (w 0x11e204cc04f0066 0x1132069c5990a9a 0x13bc1e640f98cde 0x298c41241018a42)) (q (w 0x49654787ec8223 0x1ee50d807b08a9 0x4e616084130579 0x74e3d5835d0f5d) (w 0x215a0eac04f0b8d 0x13c2e541d7809e 0x16e027805a847f 0x1ba141c04f0b9d))) (q (q (w 0x1732037c033009e 0xaba152c033009e 0x174a157c033009e 0x175a15ec04f0066) (w 0x212a17dc033009e 0x16a21e6c033009e 0xcc2d843cf8066 0x104601985ac87f3)) (q (w 0x16d2005c0330015 0x13c33844138066 0x13c019899c8833 0xcc02789e08887) (w 0x143601985ae889b 0x120a01cc04f0071 0xcc21d44838066 0xcc027813a8877)))) (q (q (q (w 0xcc027840a8277 0x13c019817a8817 0x14ae019887482f7 0x1676019804f10a9) (w 0x10f602780330879 0x131e0278033098d 0x26922d4c033124d 0x13c2e445ad809e)) (q (w 0x16c601988f28b5f 0x5a2d9c04f0bf1 0xcc1184017809e 0x13c0204231809e) (w 0x1c602780708083 0x5c6019804f02e1 0x16d602780330d49 0xcf6019804f0679))) (q (q (w 0xdde027803306ed 0xbe019804f005d 0x292a2dfc04f0df1 0x13c1e145c1809e) (w 0x13c42640338066 0xf0e0fc8066809f 0x26243d88ad70fb5 0x171e1018acc8b8b)) (q (w 0x20920a9c1531051 0x16622e4c837110a 0xb343eb45cb8e9a 0x10622e6c8290f86) (w 0x63407b45cf825a 0xb9438685dc8ba7 0x1d443f0407f80fe 0x243c2bf45d78f76)))))))))) (q (q (q (q (q (w 0x9cc1388a7c8bbb 0x29e0a880a68bd3 0x178609081b10bc1 0x1b22fcc6390799) (w 0x13c457f406d8b22 0x13bc2bc853e8c03 0xbbe1778a408c07 0x29a2171c27105c5)) (q (w 0x9d45274611831a 0x18d62fc83c684eb 0x6a209cc27b0271 0x26320d4c2fb0bfa) (w 0x259c2d7464b84e6 0x19c62b583cc8ca7 0x25da129c56d04a5 0x10ac1df46a585d2))) (q (q (w 0x88c0f343bf8702 0x2adc07f41e783ca 0x1e0c1be81e7035e 0x11c17483bf00ce) (w 0x88e06f842081ff 0x18aa1dfc1851115 0x218c280442b8876 0x2adc16046df8b2a)) (q (w 0xbc40ae42c185d2 0xba62c6845482bb 0xbda1dfc2d7077d 0x9a413584ff0016) (w 0x11fc3ca400b8b0e 0xbde1278865100e 0x163613e81b71451 0x3040ae46f985ca)))) (q (q (q (w 0x5761768afc8183 0xf32380c4a503a9 0xdec27f471d8c12 0x15b40cf88b686f7) (w 0x171e0d785c6833f 0x110a390c1190609 0x2bb41b74725862e 0x1dcc0cd809886df)) (q (w 0x1ab431088870d5e 0x1c9e03786128133 0x12ae02d86730955 0xccc13680cd005d) (w 0x1e443f282d30a36 0x24440bd87be819b 0x1dfc183451b8d5e 0x1ca627787608ce7))) (q (q (w 0x164a396c27110b5 0x8ec0d4472f914e 0xa5211dc4e31186 0x2ec03342958242) (w 0x48422984550702 0x5160a881448177 0x6aa398c27f159d 0x9bc158473582ea)) (q (w 0xd8417d417582ea 0x38c225856284df 0x21440840e38496 0xcbc40a88a10ace) (w 0x206c2d085a50ac2 0x79c03340858976 0x11c29080c112ba 0x11ec3fa41e782be))))) (q (q (q (q (w 0x200c40b81b703ce 0xd7440d424b81c6 0x92c408881506c3 0x92c03e80848497) (w 0x166a03ec0e30d9e 0x92e27e8085851a 0x224c45c84e30a9a 0xd044be8811102a)) (q (w 0x1e4403e80050fca 0xb1c16b87a905b2 0x1f640b82cd0fa6 0x1efa0abc1570445) (w 0x10342da407d80fa 0x225414a422389c6 0x28443fa45638242 0x11fc240823d1006))) (q (q (w 0x1e4440a835d1022 0x9c440b881b00d6 0xcac177473780fa 0x30c03585911192) (w 0x1f4c16987910e77 0x1cde03e88170e6e 0x85c11380731295 0x1f4c061839f04e2)) (q (w 0x1ea416d82d10f22 0x1f640b807d0e6e 0x248c22d83810e45 0x286c388815f0186) (w 0x11fc40142d18656 0x1fd239bc791102e 0x10fc22983810902 0xb443c887370e7b)))) (q (q (w 0x205c19587111436 0x1cf409c42d185be 0xb7c40b856302d6 0x205a0b5c4b70f22) (w 0x1ac440a47378902 0x1fd41be84530946 0x4c4090801f0e6e 0x85c150879102d6)) (w 0x1f440b82d10daa 0xb5c2df04e2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(2,229256563482677),(5,881436280218391847012558733316),(6,7932991760090046677142),(7,855784545857093782),(8,1387139475112747028),(9,13825851550),(10,93392545056452468608761875),(11,51177793126404014208789262432135839748),(12,981874339568910491),(13,981891931754954907),(15,106664775925909),(16,127006143865001),(17,837768498012741756),(21,1071985919434211494),(22,52178243255090629814032643203130474515),(23,115457101651563058035015710),(24,104576178997238185388007450),(25,16451042332821105475138180444626051076),(26,110513066762393),(27,110513133887641),(28,255041944849009797557095907332),(29,210015244501039),(30,873798943896756375),(31,130307631521961),(32,6247170341737602923058332694675460),(33,89464975092337560468619289),(34,1513254010252525640),(36,11275534473),(37,13423018121),(38,109961364340857),(39,36270652577777240387076114),(40,102816686727334),(41,120959769436339),(45,1842014031989407748),(46,15906611389),(47,126457461932231),(48,1941661),(51,13691617436),(52,110513536540825),(53,99517749076121),(54,116010624819353),(55,222656339492894),(56,1747458785141817348),(57,94569275646117),(58,15385413319322950934635),(59,112162334195881),(60,124829523920987902091657271),(61,115462412607660),(62,119855156772921),(63,846777347005030560),(64,12080996517),(65,107605761446326966176481300),(66,14020088505350134079525),(67,7527145383217088184475),(68,70126220784692042669564040),(69,4686036005154961473596),(70,93699647046351407157313598),(71,120960373399705),(72,1720571878760570927),(73,13020446739),(75,589329584920792353124570816670),(76,933445176189055215596311224344),(79,126033542186047456325828627),(80,106663500767381),(81,102265185853589),(82,119859318284469),(83,1004402784475480215),(84,777511577262194832877031866391),(85,837767947586076827),(86,63475763668198435427893396),(91,115462211207324),(92,106663500783765),(93,990902431960629410),(94,13020618931),(95,99517077889177),(96,110512261275801),(102,63476924885504942736408312975800590382),(105,115466436136462700082217052),(106,10256777044239291973655),(107,11363446581224343371796),(108,873787398823288983),(109,810740300024061992),(110,1040449724912836761),(113,118209782292633),(114,102266662010931),(115,968380583385489559),(116,968380584794800279),(118,8523364146486831243416),(119,963859941059395735),(120,11879669928),(122,208915598811228),(123,102816485286052),(124,72241988732144509844242590),(125,112713432350856),(126,92919001432212),(127,70125335395019149645414553),(128,1058472919515340958),(135,1630431716492410922),(136,14094348402495188680798),(138,7416464908878555111577),(140,873801142920011931),(142,986394983572717723),(143,824258248886730900),(144,1728674),(146,102266796179507),(147,112163206635689),(151,927842690590482582),(152,918834941445562517),(153,71939757254703061325463727),(154,1058467421688979645),(156,7896035226495579611288),(157,57491017589530227767376192838092308498),(160,115463853326510728799469599),(162,120960239001751),(163,860288694569083016),(165,63475763726756775992746132),(169,128651384258671),(171,905324141758111897),(173,14765555891),(174,103366241058969),(176,459394102711345189),(180,130869835760325128897200163),(181,8043604674386250932314),(182,102266259726501),(184,2576101250941131395784070798860322),(185,8338784108061866098851),(186,107605835413450544845873187),(189,113945944534685603877838852),(192,1720444884228071486),(196,14499375053308271304738),(197,8670884048183659585691),(201,130303403532450),(202,98967322140834),(203,103915929772194),(207,314470924420539200057605742633),(212,23576045938032805247467550),(213,10847144907794660253730),(214,10847144912193109418018),(220,8560329699924802691240),(221,71032915225967506482290846),(224,15436283928),(225,1071984270166909123),(226,4665513812750333788452296886345887),(227,1035927981531652258),(233,1035920281795797032),(234,1747438439814627332),(235,1769956437951479812),(237,11437233557519181594646),(239,14160961622),(240,510086913525566492833177911432),(243,69823657342438253394182297),(249,1062952328142102692),(250,8781713157803979694253),(251,948299853193923863182257569851),(254,8523323606392395554974),(255,1058459173606678686),(259,70729171052474814881349786),(262,1342130966160039973),(268,684613671330455607),(269,57430913249740898260287648),(270,7527113854721228750996),(273,69293758047160790948467845551450456068),(274,38387453497865138430500917),(276,1049465722005807257),(279,23892639749),(280,1878069771271315460),(284,115463336817676664395079716),(285,886396200846194710691126198302),(286,1040444775902650537),(287,1783467236833591300),(288,1040456321110311093),(289,563009331613106212),(290,70729097265500169176367258),(291,1062978719843958959),(292,819738703186231353),(293,114861087508179586424184885),(295,117657945710704),(297,4685981960857706684457),(299,1369121227842879528),(300,1369155862660497452),(301,1369155862660481064),(302,7010605022306763120800),(305,14698569890),(311,30830486299436118354182174),(314,127007687352483),(315,14429184071),(318,1040442027123564713),(320,13020651699),(321,1823999633479925764),(325,126035128889809657284673589),(329,819738703521849401),(330,120959299657890),(338,220457316237342),(343,224855362748446),(348,6752323574330410852500),(349,71939609631215274062962839),(350,213860246470686),(352,58639654561374146215035033),(354,69823066997088299727077529),(356,1040453574143320233),(369,103366375415961),(372,15235514516),(375,6936791018366443921556),(379,8634040080387331883064),(381,217708537167902),(382,6369414459848786694579663816376346),(383,7932973754488771240105),(389,70126220951342273325949111),(391,64986404388827418354737204),(392,117661167190137),(402,3984938117768413618217),(403,8781690621113876734121),(404,127008492937411),(410,1720444883556589615),(414,2877975834164675854366),(421,7600905337914900496554),(427,122060556337341),(430,69827377897575),(432,981853445827649626),(436,7018411948854286449054533474811925),(437,120956212158550),(438,1071985919098683589),(439,70126220951341723100446919),(443,973128469260990032959909281796),(445,107606351877256310094839844),(449,112163609419970),(451,229253677752355),(453,13208440770560141221967),(454,208915598319661),(455,56831109137904124992277285376623132694),(456,1040449724912951465),(463,100617461989529),(466,963883583378350274),(467,120960373563587),(468,1035945575865442467),(470,231452701007907),(479,544964695325745172),(481,1058458074095050908),(486,215509513912350),(487,1751936541212688388),(490,963840147567927387),(497,486442641329258546),(498,405366852450582597),(503,13624737989),(506,118211527377093),(508,1787965338231652356),(510,113262516986030),(515,13577312606038266601520),(517,68623971425746554798507030023783464990),(518,14094924830806597451855),(520,1769950939722170372),(521,1823994135250616324),(522,1040445327000658083),(523,1058470169394167970),(524,3431499763460834820100),(525,122608902586519),(526,101167217713288),(527,8671010170415783207082),(528,7416415369282519769238),(532,100617260621977),(533,126045163851022411464196100),(537,114912791199944),(541,1787979085415464964),(542,945824577541351404649922805790),(545,314460346836157933512206548996),(546,1058448729051619482),(549,14430134434),(550,1765480878152605755),(551,131407411994782),(564,93694961127440391994794022),(567,945856013819046017100032434303),(571,8191322758108666937497),(572,1720477324451643502),(574,14362935448),(577,1765463286167887918),(579,544968543952085028),(583,115463631965613179963539496),(587,963869284424556596),(597,4575211406829709131780),(601,4686036004055584063548),(602,130305752391836),(604,14094344349),(609,1720444884227907663),(611,3505286745255513014302),(619,990907379762872473),(629,127558852731075),(630,1878059874593038386),(643,1914091971288031279),(644,118211594346655),(646,216060678782980),(649,4464621033075925188664),(650,1053925883272618008),(653,933472682719745616979136307204),(654,918838790139035818),(660,15385070979222629425188),(661,213861655527428),(662,37782990633100968016298044),(664,70126220951342273326072006),(665,8671010164369006289062),(670,8707921672961711882405),(673,120960709165215),(675,13577312605488443662409),(682,14021182889409192509485),(685,1941738),(686,4612194985665668710460),(689,120960037855394),(692,968380583385440407),(695,128658296529007),(697,14093884491596093415511),(704,100617462030489),(709,231453774987314),(710,70126220951334574999658665),(718,225328059175747842285173432324),(723,14093884491595489140783),(724,4132421980222996709406),(725,855785096552456355),(726,22971841336692315527544836),(727,22971398560786952654913540),(728,1751948089373245444),(729,188182603630526434778720468996),(730,567654465922341199449848743887566182514692),(731,581901641235950890175106957470),(732,102816686710948),(733,563012083211010128),(734,4685981961960171487302),(735,960749069052707266935260413956),(736,3431499766209613889540),(737,4612172440176251281444),(738,100067639099449),(739,71031291808899631072706723),(740,1035897190910197798),(741,208922913775708),(742,1053942380443287609),(743,3431499763461975801860),(744,128149162370373057381564435),(745,102816485286051),(746,579387977797812130688010534940),(747,114855332398787750544638024),(748,129660319644891343849947155),(749,4612172441275964235818),(750,115465993148854618880311343),(751,881445951957044213214049804316),(752,8560329699377060315305),(753,3383643),(754,3416379),(755,229256563843149),(756,815249947368587327),(757,3252503),(758,3186971),(759,3219739),(761,3416411),(763,1040456320841851048),(764,181974409265182),(766,3252519),(768,8523341629039725543619),(769,1058472919918264490),(770,210015244394575),(771,3186987),(772,3219755),(776,824258248953847956),(778,3350833),(779,529900603504439915668638515355),(780,3449141),(782,126457260007496),(783,120960709140681),(784,3383607),(786,3449143),(788,3383611),(789,229254751731762),(791,3187007),(793,3219773),(794,32039412254177979615526942),(796,3219787),(797,208915598811196),(798,3023205),(799,6936804533563976655011),(800,3219805),(801,1035930180957028413),(802,3219781),(803,3252549),(805,104466155479210),(806,3252551),(807,3481929),(808,3187019),(809,51509126438461276576852143461451923460),(810,14094467244),(814,4464621033075992297528),(815,3383639),(817,120960708944025),(818,14021128846211247677481),(820,129208120172722),(821,900818889641484340),(823,8671010170416655884454),(824,14462819373070820950046),(825,64684541958910216168997015),(826,1324112719359836199),(827,37782916783066031587999818),(828,1603410124566347844),(830,544994935116857380),(831,3449189),(832,3481957),(834,127008827957397),(836,8781713157805590405283),(837,3481959),(838,3383659),(839,3416427),(840,3481963),(841,13020602547),(847,3481969),(848,11476992165),(849,227055728476210),(850,7416415369282519769236),(851,12618253041643951898694),(852,242663753972343489486328840217),(853,14765555733),(856,563016481458847800),(857,1603340847884378153),(859,1720444884026613847),(860,684616418431787031),(861,14764515349),(863,100065961246871),(864,6789217068525479542932),(868,11363757365882650009629),(869,3137905),(870,968380585264734377),(875,4686036005156035461182),(876,118211393167510),(877,115463853326546462927396895),(878,64684320570944889677881480),(879,544994933103591460),(880,1071985919098716362),(882,130305551278274),(884,1071985916682657955),(886,70126220951325229083672742),(888,855787295575769241),(890,118210050842777),(891,69292297416595456813086117321003950130),(892,8560329705973458854057),(894,1720444882751512638),(896,117270416607522253411942404),(898,911215751445781187544700256296),(899,15436513332),(900,544994935116832809),(902,13825990839),(904,13691756725),(906,70124486763725866201800840),(908,195717969240100),(909,13154746516),(910,164382223220766),(911,69822948220969),(912,58639912860837070832418975),(913,13423149193),(914,2576175528250441160254814041767940),(915,167680758104094),(916,1058472920119468213),(917,1071984270166769859),(918,1058472920119435445),(919,1040446974791663765),(920,8670987630974753603747),(921,936859236700807304),(922,107605245117662175701565479),(924,15772180658),(925,12148088985),(928,1720444882751307807),(930,13208904684757167620166),(932,1720444882952609847),(934,15704498285),(936,1711436585125765173),(938,4685914397519326462002),(940,14093884491596361850967),(946,878304192523108507),(949,14967038126),(950,4612172461069388365874),(951,15168364722),(952,126456052047926),(953,11437553315291949621286),(955,11437247068867953737750),(957,115463336817676664797782057),(959,117658147291287),(962,8523395679382481608790),(963,819754098429468729),(964,1612415118758232134),(966,8523251547150365376687),(978,1062978718233223331),(999,7379517383580169338937),(1053,117661167435830),(1054,1711436583984865309),(1055,102816619552937),(1058,8671010164369006280891),(1059,8671014676765062348987),(1060,4685981958111276711986),(1063,1040453574143393993),(1064,1720444884026351671),(1065,124258908389557),(1068,4612194985665668546608),(1069,129208120131762),(1070,93695551328666912121307177),(1071,93694961032856553415655449),(1072,4686017992405652463672),(1077,1630371791967707210),(1078,1630365194897940522),(1079,1062978720179380399),(1081,8523224525002509672598),(1083,14430027926),(1086,127008023060630),(1087,92367500042293),(1088,195719982514212),(1090,544996034964029478),(1091,3383679),(1092,4686017992406457630776),(1094,23891640325),(1095,104465887043734),(1097,3416445),(1099,3481897),(1100,4464607518428148195369),(1101,15436054639),(1102,102816686727318),(1103,227057674731582),(1104,1053962168095858778),(1105,1603350194404778020),(1106,210015244378174),(1107,127008828203157),(1108,995410979793158292),(1109,572023680512278584),(1110,544992184458739750),(1111,3449209),(1114,1040453574143320214),(1116,3416421),(1117,3416373),(1118,842274297670394025),(1119,124258908389563),(1120,115463853326510728799469615),(1121,196819494158374),(1122,196819964190790),(1123,1612358493171146822),(1124,14094270612),(1125,1630372891680661578),(1127,103366375415972),(1128,828761847977156758),(1129,8707921675710759395486),(1130,995364245246672952),(1131,92919001432200),(1132,855784546461147305),(1133,4612231004014105788445),(1134,38388006954229444257472567),(1136,13691756731),(1137,563012082405703748),(1138,208915598762076),(1139,131405465313438),(1140,11363460092572981239833),(1141,195728774234180),(1142,8818602140153620652183),(1143,13135135721761327120452),(1146,1603350193397932105),(1147,13208922725541204590630),(1148,8781505959233624285350),(1149,486442641329111076),(1150,210563725279268),(1151,8781690615065019236521),(1153,1071983718196240547),(1154,1720444884228071518),(1156,13135072687854855823401),(1158,1657393389933281360),(1159,1720444884227596335),(1162,3137895),(1163,13208364209366475661353),(1164,855787295844262058),(1165,563016480049299512),(1166,563016481123303480),(1167,4686036005156035477596),(1168,968387181864665239),(1170,195720318345284),(1172,110512261243030),(1173,1724940787072729168),(1174,1711470125062791260),(1175,195721459228708),(1176,995364245246713912),(1177,127008492937417),(1178,1603343596931948585),(1179,14899929286),(1180,15436562490),(1181,1062978719843958895),(1183,8781695141208057520291),(1184,15705358435),(1185,14765711508),(1186,102266796671027),(1187,1711436585461260333),(1190,38387564232380472663433271),(1191,1720444882482815007),(1192,11585127268431583174682),(1193,8523251547150365376681),(1194,13135541006139197554724),(1195,999917328266600627),(1196,210021687222382),(1197,1058450378654703779),(1198,122059549647008),(1201,1071984270166999111),(1202,8671014676765800259753),(1203,11437233557518980358191),(1204,13577312605488510738501),(1208,11437481256048577101871),(1210,8670825501939333480621),(1212,13577312605488510902349),(1215,13135135722857952739382),(1216,819747501359702073),(1217,101167217918109),(1223,72241988511440084516347958),(1224,1657386792527847503),(1226,1878054926186668085),(1227,104575551794423932041486355),(1229,1720444884227678255),(1232,6862999526923884249145),(1233,11437553315291949621270),(1236,999917328870596761),(1238,102265051635863),(1239,1720444882952609823),(1240,102266661896253),(1242,14093884491596361588791),(1243,1603340845535633449),(1244,117661368910023),(1246,15704457325),(1247,15704457315),(1249,8781713157804248031390),(1252,128654940954676),(1253,1035926878865449012),(1254,128654940856372),(1255,115465033918148490453106719),(1257,14905212431228647825442),(1258,1040435979809603753),(1259,1720444884227645487),(1262,208915598368813),(1263,1603350193733214249),(1265,6369374852115496924540640952549399),(1267,52178243255081865064906414398525161498),(1269,8781690634857772146863),(1270,1040453573203165270),(1271,12765570287405265166362),(1272,104575551798932480008347677),(1273,129206710624419),(1275,855787295642746929),(1276,11954053169645426876482),(1277,1711436585461309493),(1279,13577366650333440614441),(1280,14765711556),(1281,15436529718),(1282,120960373579976),(1283,88255385108873683681992741),(1284,1040432131384615062),(1285,8523364145386782736542),(1287,8634112153374935605300),(1288,14430101705),(1289,963877533245440151),(1290,932356736383549611),(1291,860289794953273506),(1292,71335294344902343740719266),(1293,1810604),(1294,819742003801809045),(1296,4685796232327844858647966997840024),(1297,1040435979809628329),(1298,1076489519061254295),(1299,1040449724778799287),(1301,1040456322922389687),(1302,103366643867802),(1303,1040432131183288470),(1304,8781690634858913095846),(1306,6789190041979778793608),(1307,14966997188),(1309,4612172441275964235802),(1310,8191322758109472342169),(1311,8523395679382683369625),(1313,963870386016952374),(1314,115460868874333),(1315,117659959255191),(1316,842270998262964375),(1318,100064081797174),(1320,103366241173657),(1322,112162468438180),(1323,837739358068727866),(1324,102266662355064),(1325,1917037),(1326,117661166960761),(1327,1884280),(1328,208922913775676),(1330,8191322743263917785246),(1331,819754096684638265),(1333,963872585040207930),(1334,918833841732616340),(1335,117657945751673),(1336,8781690619463602692265),(1339,7010609525906256240800),(1340,1017931727380168891),(1341,98967321804837),(1342,837769594772881471),(1343,122608030015637),(1345,14094370921041806483550),(1346,109959619485783),(1348,6936804533563976687785),(1349,810731503931285556),(1352,1603410125640269892),(1353,102266662355056),(1354,102816485318825),(1355,13577366650333441122352),(1356,1035945575462150246),(1358,195724143591492),(1359,1053911040402096184),(1360,12550840473),(1361,1058450378587398298),(1363,1720503715952058462),(1364,120959433384009),(1365,122060556337305),(1366,1067457577842262189),(1367,1720503715952058430),(1368,112162736890010),(1369,810731503931039785),(1370,11585118262331840045098),(1371,873798943896707223),(1372,572019282264277054),(1375,104465887043750),(1376,1486240109874995269),(1377,195719647174733),(1378,963872586918969395),(1379,815246651652620424),(1380,2974053),(1381,117656267841622),(1383,71032730672951778725888163),(1384,846776247090700436),(1385,11585325479042191155250),(1386,591806371509156780774545195171),(1388,878301993499820183),(1389,102262970835002),(1390,15906611372),(1392,228706942304318),(1396,1035911485702774808),(1397,15436791894),(1400,1040453574143393999),(1402,69823804956935886315487427),(1403,563012083210911804),(1404,6641584539450678804578),(1405,819754096349020217),(1408,7896026217644036898873),(1409,114854815871939288167710774),(1410,7527100343922078220436),(1411,8560329682881969725576),(1412,110513066680473),(1414,120960038019220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473737,get4 s2473737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205c066826d1181 0x3363f28621110e 0x287210bc595102d 0x24cc43e894309a2) (w 0xcec4c884c685a3 0x204c2a28181120a 0x85456184188a8b 0xd861b088188dab)) (q (w 0xcbc39bca2302d5 0x19450b853a8e7b 0x1ac1a483cb01de 0x8f401f8a0900ee) (w 0xbc22e816b1446 0x15844cd82f304e2 0x1ab444385a31142 0x204439e807d0b2a))) (q (q (w 0x206c40c881706c2 0x240c15d800c81df 0xd1c3868a270cde 0x1314401873709de) (w 0x16942b088a101de 0x1ab4443873d0b46 0x1f41b088110b2a 0x3640b88191036)) (q (w 0x3600680a50fc9 0x256c277844b0b25 0x1a7c401854504e6 0x343e989d70d6a) (w 0x20442ca86ad110e 0x205c40c807d06c2 0x12a2052c3211036 0x166c096831d00b2)))) (q (q (q (w 0x16543578893123a 0x1534142881700fa 0x253c15e86310cda 0x1f4c4eb80a50986) (w 0x16543568887001a 0x206440d881700fa 0x57c46840a58fca 0x268c06680c705da)) (q (w 0x1654356862105e6 0x205c40c881b00fa 0xba066c00d0fa6 0x1ab444389d708fe) (w 0x3be40b807d0b2a 0x3bc4a787851005 0x343e98aa10f22 0x1f941a183450026))) (q (q (w 0x29419785a50976 0x16543568887019a 0x206403e83611022 0x75a006c8171036) (w 0x3440a40a58aae 0x3361a183fc801b 0x1972077c07d042d 0x25e42ee81d70906)) (q (w 0x1f437f85a10b46 0x1bfc2e7407d902e 0x8433287a882d7 0x184c3328704842f) (w 0x85c3e986db00de 0x15b4408816b07ce 0x166403e85670ad6 0x205c00687bf0b36))))) (q (q (q (q (w 0x21a03ec8931172 0x62c00983cb142a 0x1f2043c20103f6 0x221c31087e50a9a) (w 0x1ad4356851b0d3e 0x3437f80ef0d5e 0x5ae18d863a80fb 0x224c0b5894700f9)) (q (w 0x1efc40d80ef0d5e 0x3640a8819001a 0x230203ec1430679 0x9e416240ef84ca) (w 0x10e4315416b85ce 0x4841d382948317 0x4841d380ba842f 0x289451840bb9436))) (q (q (w 0x275400780bd01d6 0x13bc0db866f0e1a 0xd1613583f88577 0xd8622983731249) (w 0xe601c826b0315 0x11aa0c5c4f70d11 0x9e442d43b18762 0x146e5418aa687fb)) (q (w 0x7b22a2c4f70e61 0x29c23a41ed8e3a 0x29c43b447588e2 0x29e34989570726) (w 0x582019c4e90065 0x5e446741618396 0xabc34b41cb861a 0x17761408720855f)))) (q (q (q (w 0x14bc3d687090f85 0x25042ca86af0d1e 0xdbe1b785168a5f 0x48400f88a90529) (w 0x3ae07588728a2f 0x274a250c4a10019 0x36c3d844138826 0x1a2654c882081b7)) (q (w 0x1ff234bca67106d 0x26843f646ff8f9e 0x1c86580880a8e0b 0x107a043c203010d) (w 0x13bc4b2441f89de 0x9761a1825c8e63 0x19ba39bc2eb1609 0xb8438a466f89de))) (q (q (w 0x4be16f812e8e2b 0xd2a39ec43f15e1 0x13bc07c434b84f2 0x1cfe2788a3081f3) (w 0x178237cc5210df1 0x1c340b545e1887e 0x9fe13f85c682d7 0x2362075c27b01d5)) (q (w 0x1dac532427b868e 0x876032821c8b8f 0x14ca2d9c0270b65 0x2f416044498892) (w 0x14ce57c88348583 0x782026c04d1069 0xbcc49641e185ca 0x1c9618a87248e87)))))) (q (q (q (q (q (w 0x86a01ac035014d 0x22341bb40a785ce 0x2261a980888437 0x3ba0cfc339033d) (w 0xc02040ef859a 0x106220800c8007 0x32173c4470019 0xf44006426384c6)) (q (w 0xdde1ec800c86a7 0x321e8c4d30019 0x12b400643d787ae 0x1106257800c87b3) (w 0x32223c4b10019 0x132c00644ad8992 0x12c6266800c895f 0x32264c4d50019))) (q (q (w 0x45c006411b8236 0xf4e1e9800c822f 0x3208ec11d0019 0x126c006449d893a) (w 0x3624f800c8937 0xf6a091c4890245 0x122400d43db8912 0x6624480188037)) (q (w 0x29a244c4cf0e79 0x9a400140a78682 0xce08580328007 0x126a085c48f04b5) (w 0x1d4212dc04107b2 0x24542b9448f8d7a 0x6f4376449f918e 0x143cd44cb89e6)))) (q (q (q (w 0x133614282d90e0a 0x8fa269c3b30a25 0x13cc53c44d58876 0x126c53f800c8a27) (w 0xb5616a87988ae7 0xf4626483d10025 0x7b2264c3c10935 0x7ac32541ed846e)) (q (w 0xb2e16587988c97 0x12c418285910939 0x6dc00746ed8236 0x11042238066801f) (w 0xe8422583708e0b 0x11f239ec01d09e2 0x248415f44d789ae 0xb5c06d42bf8f1a))) (q (q (w 0x11441dc4747850a 0x79a3a5c0471556 0x148458383bd0836 0x11c46b8a4d0faa) (w 0xe5408a86dc877b 0x57c02380dd0362 0x40c3a58a030837 0x1b72081c04702be)) (q (w 0x57c08181510ed6 0x1dc2081c04711ae 0x1a5c1de8103036a 0x40e3c385c5058e) (w 0x4521dec1b51405 0x14840d883bb06fa 0x10bc1de80131406 0x171402387db0206))))) (q (q (q (q (w 0x106c1d481c6822b 0xef400980e1022a 0x40c217804711ae 0x40e2e282c70fb6) (w 0x57c36e815103cd 0xb1c501804711ae 0x1dc2081c1030b8a 0x1f7c2e2810301ba)) (q (w 0x1f72081c7db0f0e 0x178451e41158c76 0x11ec390876b0912 0x1bfc3ed87870b8a) (w 0xecc2ae41c78206 0x23fc2a685610486 0x40c37f834f0fba 0x20457d85c5061a))) (q (q (w 0x97c0da81e302f2 0x1f6c2e282c7038e 0x143c29c41c79406 0x286c10f84d908e2) (w 0x1f6c3c3822900ba 0x11bc05c80fc83c7 0x6d44c781bb0e7e 0x150c3b58355069e)) (q (w 0x24ea07ec48906ae 0x10cc48683ed07ee 0x17140f180fd0846 0x221c362869f0fba) (w 0x1a5c24482290d7a 0x11ec390878703be 0x1f6c37f830d022a 0xecc48640fd8206)))) (q (q (q (w 0x17344bf856503c7 0x19fc34f869701fa 0x1f7408a86c30d8a 0x40c291830d0dfe) (w 0x126a07ec7d9038e 0x41c2ec41c786a6 0x16142c3850d0522 0x3541d984fb0486)) (q (w 0x1b1c33f847b005e 0x75c18d859b0d86 0xb640858583084e 0xaf430683cd0a9a) (w 0x15b445282fb0bd6 0x1aac14c40d58b46 0x13f42c38a1b020f 0x90c33f861906e6))) (q (q (w 0xe3418c81870d86 0xc6c380421f8412 0x11ec08a8599005e 0xaf406a869b1126) (w 0x87c37785c50392 0x40c37f87dd0a9a 0x168c2b688a50f6e 0x3563ed8afb0d2e)) (q (w 0x15a41d180cd12b5 0xca43e6847108e6 0x13043908a3b05ce 0x173406a84c5027a) (w 0x3f43c387b70302 0x1f742a68a030d2e 0x35625d87db15f6 0xe84066895b0ad1))))))) (q (q (q (q (q (q (w 0x11c424485cd08e6 0x2c0c3908231087e 0x354367889308f6 0x1edc3c386ef0976) (w 0x280c07e81030dfe 0x1f6c57d87dd0a9a 0x3344fb858281ab 0x14043e684890766)) (q (w 0xa34189867f0d3e 0x12cc41d86d10da6 0x280c2a680d50b4a 0x1bfc3db82c70fba) (w 0x2bec34b80fd0206 0x3563ed878702be 0x10fc08ac76b147d 0xd6412f8a031076))) (q (q (w 0x3f40af80d5065e 0x1f6c3c385c5058e 0x12bc24d40d58206 0x14da081c3d701fb) (w 0x23843f6421f87ae 0x8a6197833306b2 0x1402148c3f70865 0xde430784e90312)) (q (w 0x84c2d7810b11ea 0x1cfc3728a008313 0x128c2a18013036a 0xca624485410b32) (w 0x1d2439f88450f71 0x137c00984bb036a 0x1b821aac7cb0a86 0x136423883a107b6)))) (q (q (q (w 0x221c1aa83d9096e 0x122414883290d7a 0x158423d8721087e 0x57c383855b09de) (w 0xb342e286ff0f92 0xcbc53b435581aa 0x128c02e8add0dae 0x239c07c43a98a82)) (q (w 0x108c24483290a86 0x1a7c23d857d0e42 0x1f2436786d31126 0xb342e285410dfe) (w 0x238453b40f981aa 0x1ee426f83f70abe 0x168c42884bb065e 0x1c1c2ad80f90b42))) (q (q (w 0x1f240af83550752 0x2bec06a82cd0f96 0x3207cc2c70b8a 0x29dc2af432986ee) (w 0x148426f80890862 0x17453b8adc86ab 0x1b740a3815106aa 0x374023815f1252)) (q (w 0xb3407c870700bb 0x3e606a85c5058e 0x92e45c88930495 0x297a04fc105013d) (w 0x171407c82c700ba 0x253c1ee863480bb 0x139c1e088870dc2 0x1af42b0856d0ad6))))) (q (q (q (q (w 0x166448f876d0cee 0x10d42938835105e 0x61c1214355897a 0x11ac0ea83af0632) (w 0x130c2d382ad057a 0x221c32f86fd129e 0x160a1d4c4bd086a 0x78c2b685af0766)) (q (w 0xe342cd828d0a02 0xea433d86bd0d32 0x1c3c1aa84a5094e 0x78e41a8265105e) (w 0x173a1d4c56d04ad 0x166c146850106f2 0x19ec35e838d0b32 0xc6456e8106875f))) (q (q (w 0x166436186190412 0x752083c541106a 0x1c3c15e804f0166 0x13f414c84e90167) (w 0x166c361867f0c32 0xaf438781d50636 0x1542548106877b 0xdcc1bc8375077a)) (q (w 0x19b441a87fd0a82 0x109c2c14107857a 0x22e408581d70d36 0x90c28083190636) (w 0x1ff43878541020e 0xaf430683cd106a 0xec2083c82f0986 0x143406882b70b3e)))) (q (q (q (w 0x10e402742438b0a 0x160c121858b086e 0x1b0c36288590d3e 0x61c2cd81ab0216) (w 0x17f4083828d02fe 0xaf417d83cd0c1a 0x197c4a784c313ae 0x78c1d788870c42)) (q (w 0x156c52f835d09de 0x20bc3878541106a 0x17440587fd04ca 0x17140e480d50f8e) (w 0x130a027c0f90d2e 0x41e212856b1256 0x4f41d6871d03dd 0x12cc36189d7114a))) (q (q (w 0x27ec51d85db0d9e 0x3343f680050626 0x98411583590452 0x8ae2a0820900ca) (w 0x2e40ffc1ff083d 0xfec009873d08b6 0x2b742af854307e6 0x8ae24482910456)) (q (w 0xd620ffc1ff0025 0x1fb4186825f019a 0x150c4fd859b0026 0x238c34084a30d8a) (w 0x2e2121c58509f6 0x1694224832f0376 0x4c25d825f036a 0x57c2a184df08b6)))))) (q (q (q (q (q (w 0xa4412143ad8912 0x20d452f83e30912 0x15042e282c702be 0x3543e38265105e) (w 0x90e027805d01f2 0x57c293822b105d 0x6c4225422b906a 0x133c1d1866f08e2)) (q (w 0x1714163822a8747 0x17407c87c701aa 0x14021d7c04f0d2e 0x19fc042c893010a) (w 0x2121d8c6d10d9e 0xebc41040859172 0x3e4121858509c6 0x42c1048adc8487))) (q (q (w 0x1a6c3678583075a 0xa44333824b0c2a 0x8ac1d184850b0a 0x3cc2a081c9058e) (w 0x297c41a845d105e 0x35412183730766 0x1a5c07c87fd0f8e 0x156c2e2805d009e)) (q (w 0x1e1c16587c6809f 0x13e027805d81aa 0x140427482150b65 0x256426f40f989f6) (w 0x1af4211822b910e 0x2bec2a6859b0aba 0x1f2c3e4805d02be 0x1ee2121c0d5059a)))) (q (q (q (w 0x128c50d88dd04ba 0x1f2c3e482c70486 0x1740af80d5059a 0xcbc19183588487) (w 0x286c46e808b0f72 0x108c57b408b8946 0x97602e815f09be 0x1f2c50d82610115)) (q (w 0x974121876a8117 0x22c57d847b0e42 0xb343e4805d02be 0x90e16385c501aa) (w 0x157436e84230289 0x24a4383854d01ba 0x22c12186ff008e 0x1f2402e82c702be))) (q (q (w 0x2bec2e280d5059a 0x5163b58a3c8117 0x434248850d0b15 0xbe09e83cd005e) (w 0x1ee419989510e92 0x12240a2886f128a 0x18a423d872103be 0x166c36186bd110e)) (q (w 0x148437f87c90a9a 0x27244e5856d0ad6 0x1f2c027805d15f6 0x35416686eb0b8a) (w 0x1cc40a2410d8116 0x178423d87210912 0x27244e5805d0dfe 0xb343e5808b021a))))) (q (q (q (q (w 0x29da09ec5c501aa 0x53c4ae80670112 0x374044c6dd02a2 0x4f402380c11252) (w 0x174163815f1396 0x171406a82cd0f96 0x1c1a045c10d0116 0x79a086c0d5059a)) (q (w 0x31c0a882b70332 0x1bfc02389290dba 0x43416387bd08f6 0x9b42e287cb0666) (w 0x17406a82cd02be 0xf7407c413d8c4a 0x128c55483730706 0x93439f80f50a9a))) (q (q (w 0x51412f81b506b2 0x10fc06e84890dfe 0x1b3c33f8893027a 0xc340e482c70da2) (w 0x1f2418b85c5021a 0xb340af8afb0116 0x15a207ac05d01aa 0x11cc1d080e11386)) (q (w 0x38621f848908e2 0xf6424e8ad30a71 0x4f437e862d0082 0x12ec27780e10f7a) (w 0x168c3a485611392 0x434027805d01ea 0x9b416687cb0666 0x51c36e40e181aa)))) (q (q (q (w 0xeea07ac04701ba 0x6c420d80d906fa 0x291c183808103ca 0x57c49480f50dba) (w 0xb1c023852101ba 0x434045830d00ba 0xb3407087b90b8a 0x122424b408181aa)) (q (w 0x11ec37f40d9819a 0x77c08a40f58102 0xd6412f80f50e42 0x174163815f01b2) (w 0x434045830d0b8a 0x35416680e10f72 0x87a040c0810dfe 0x19c2045c4ef0af2))) (q (q (w 0x23842ee40d98ada 0xddc1a980cd0026 0x13bc0c5853707ae 0x12c424d40e190de) (w 0x91c3d2801304c6 0x112c275847681eb 0x16ec41740f98ed6 0x1c6a086c081106a)) (q (w 0x16fc14c8373015e 0x15410483190422 0xaf42bf861304ae 0x19fc30c869f00de) (w 0x1b0c36283390676 0x109c2a685990dae 0x17140e4810d084a 0x3543e382650e1e)))))))) (q (q (q (q (q (q (q (w 0x20441a87fd105e 0x8ac35e410d8d2e 0x1c9a08ac835128e 0x275c2d1810b0676) (w 0x166c42c86bd110e 0x168424185a2827b 0xecc1d8414793ae 0x4f418d81d7028e)) (q (w 0x108c2128427022a 0x153425187fd0e1e 0x17441fc4115906a 0x173c11f848b055a) (w 0x161427485a10b46 0x92c443871906f2 0x1a6434f867f010a 0xc6418d869d0d36))) (q (q (w 0x15742be828f051a 0x17140e4854d022a 0x3543e382650e1e 0x20441a87fd105e) (w 0x43402e815f0d2e 0x14640d880f8810b 0x14dc277873106de 0x7ac2ed40f989de)) (q (w 0x77429c87ed0452 0x78c28f80e106a6 0x14dc163880b1372 0x20d4277882f0a9a) (w 0x512086c1c90ffa 0x4560c5886f0896 0x1b3c259802f0d85 0x1418989fb1476)))) (q (q (q (w 0xe8c08a87ed0666 0x153407c810d08ba 0x159c2b6856b1042 0x57c042856102a6) (w 0x13c02e85c50d2e 0x3543e382650e1e 0xbe0408835105e 0x3424d814d03fd)) (q (w 0x13e04583531432 0x11c0af80891251 0x21606080dd0a42 0x1742e282c714be) (w 0x24fa017c081005e 0x13d429b405d89e6 0x534055408186ee 0x482044c00d0936))) (q (q (w 0x23a055c5910c7e 0xaa206aca510b22 0x7a06ec53d0ae6 0x126a07cc6930c7e) (w 0x12d4183410d87ae 0xdf43004115801a 0x162417c8494827b 0x51e0de8138828b)) (q (w 0x162c27e82890b29 0x19a0a6c67f115e 0x6bc09c414f8ac6 0x10fc090806d0273) (w 0x2b40a581228317 0x11641bf80e905fe 0x62c03182710c22 0x2b60618b0c80c7))))) (q (q (q (q (w 0x180a07ec3d301f9 0x13943544123882a 0x1e5c3ec880904da 0x1e720a5c7eb104e) (w 0x20ca0eec78f0dfa 0x60c4aa41e391ee 0x79e0f6886c83cb 0x1040f5ca050935)) (q (w 0x5561a6815483ff 0x84622c83ef0019 0x11cc1d085130ad1 0xd8c09d421f88e2) (w 0xe1c01c4229800e 0x8ae1bb813c8073 0x79a121c2690689 0x6042b289910286))) (q (q (w 0xabc2ba41e7920a 0x19d40e48524848f 0x92e158862b0dee 0x160a08bc11700cd) (w 0x2f2126c42707d6 0xb2212ec5910652 0x9a61cd83270ed6 0xe2147c2e7109d)) (q (w 0x14842c6403988ce 0x1dac427429189de 0xe6c48189eb0896 0x23b445a42a989de) (w 0xe6c01542ad8552 0xab42bd876a8057 0x12b423842a98552 0x6455142ad85ce)))) (q (q (q (w 0x46c258849c8033 0xade460843c855f 0x9401380830dd5 0x282429240258052) (w 0x240c015851908da 0x9e277844b037a 0x13942a5818309f9 0x28410e82448107)) (q (w 0xccc0a541838d7e 0x86441987d90fd6 0x1a14174414b8fb2 0x86602986f9145e) (w 0x241446584bb0991 0xb2623d87fa848b 0x8aa165cab301b5 0xe8423a422b8082))) (q (q (w 0x13bc422859305f3 0x127408d8012860f 0xddc250410d821a 0x79e0be81e68237) (w 0x21b2193c43f0e5d 0x6042b2832f0c96 0x164c17c86928653 0x43219cc2e709de)) (q (w 0x113a1a2c2e707a2 0x9e225802701d6 0x131a075c70d0589 0xafa162c2fb0876) (w 0x5bc0c9434d8e1a 0x1fda0aec15d14a2 0x13a427e416f88f6 0x13f456483288327)))))) (q (q (q (q (q (w 0x5f40e8432991fa 0xa3e256828e82fb 0x2f4481826310b5 0xd660458081074a) (w 0xdbe077877b0f41 0x4ec1e78363139d 0x20f437e81d50b6a 0x179c00285f3097a)) (q (w 0xe1c0488893071a 0x11fc00185b08277 0xc640c385c286c7 0x1e5c28a8ae08633) (w 0xb04197879d099a 0xa4427984f113aa 0x8437c827d036e 0xb1c017874705b2))) (q (q (w 0x25426084988583 0xdf61df83c706f3 0xf3406c86051219 0x4b436a84fc8707) (w 0x7641da85de870f 0x85412a85010b06 0x225c34f86af1172 0x16b40ecc5950d6a)) (q (w 0x4b4430817b094a 0x165435788930b36 0x216a12ac6b10a9a 0x1ac402084a300a6) (w 0xe8e3e486eb04aa 0x73c2b08963076d 0xfa4126890d0dbe 0x1a7c2a685cf0b82)))) (q (q (q (w 0x4b42ca86b50c9e 0x15ac0ec41cf8d62 0x14940e7805913fe 0x13844e683a30f76) (w 0x1ad434f88b9070e 0x1abc449859b025a 0x954358854d0b2a 0x1f143e486eb0f3e)) (q (w 0x843dc41cf8f96 0x76637587c902f6 0x160c37c81890f75 0x1bac1c385c109c2) (w 0xc540e4812d0a9a 0x843dc899b0f92 0x7643e4854d0b36 0x224c34f8887039e))) (q (q (w 0x1abc35a86ad1172 0x1f243e286b10b2a 0x50415b41898f96 0x2a44d141cf8666) (w 0x1640f7831d0666 0x182431986410952 0x13a40a083830bde 0x15341c3858709ca)) (q (w 0x1a7c2f288b9025a 0x221c4eb86210d6a 0x1f2c12a81d98d5a 0x224c2a6859b0dd6) (w 0x1ac43cf85950d5e 0x6243db87c50f92 0x23040ba81aa849b 0x17ec13683330ee6))))) (q (q (q (q (w 0x1abc45c81d70b5a 0x16543568621110e 0xad42cf89968357 0x17f41e386750562) (w 0xe0c17d86390a1a 0x16142c384e70282 0x84c497867d0afe 0x17cc45c854d042a)) (q (w 0x188435a869f0d5e 0x1654356888713ae 0x12940d586b1094a 0x224c2cd812d10c2) (w 0x1ac42a685950d5e 0x224c0ec859a8357 0x1ac42a685950d5e 0x9340e487c50356))) (q (q (w 0x1bac3e581890f6e 0xa6a0c4c5030f92 0xdea095c12b025a 0x2400184e90086) (w 0x8e412c81d1035a 0x191c3d78003830a 0xa0c11f85ff0c26 0x20c441e85590aae)) (q (w 0x22ec44b8887004a 0x1ad435688b91126 0x62428185950d5e 0x12fc20540438556) (w 0x66c2cb83cd0876 0xc0e884870db6 0x225c45d88b9030a 0x1ab431088870d6a)))) (q (q (q (w 0x191c2ff81d70a92 0xa0c3098259047e 0x1abc449883d0aae 0xdbc3d785590b2a) (w 0x221c31080251062 0x1ab445c88bb112e 0x165402186af0d6a 0x12aa021c1890a06)) (q (w 0xc7a0d6c7130256 0x1c4c14186370e3e 0xc445541d18252 0x35c1e68095097e) (w 0x8e42c2852b0db6 0x22ec0c287090006 0x221c35a88970be6 0x7540eb86ad0c42))) (q (q (w 0x191c14186130bfe 0x1294449838d047e 0x165435788b9111a 0x140c3d7891d094e) (w 0xe0c480431062 0xc61b986ab077d 0x1a9a001c0031065 0xbc40424043870a)) (q (w 0x202423d87fb049e 0xe8454180e6812b 0xf342388473097e 0x21bc0eb80130ed6) (w 0x114a06bc5410aae 0x22ac2b0826906da 0x12940eb83cd097e 0x122406b85990946))))))) (q (q (q (q (q (q (w 0x3bc36d8095087e 0x209c01084ef0fb2 0x22e401282310fd6 0x188444380051176) (w 0x224c1c6883d0d5a 0x20c40c480030d5e 0x37c07f80128007 0x24a40238085160e)) (q (w 0x1652012c2f10182 0x432001c8330006 0x384437844f0962 0x16640958418810b) (w 0x199441380850a82 0x224c45d8231071a 0x16540c286af1172 0x20c43858a930f5e))) (q (q (w 0xc1ec80410312 0x1504042874c812b 0x4741bb853e81af 0x256c08a8221089e) (w 0xcbc030855f0dda 0x209c21e84e1010a 0x22e42818231070e 0x166c2e783dd061a)) (q (w 0x143f580d70b32 0x1b6c449838d0e16 0x843ec82651182 0x1444386210fd6) (w 0x1042ca86af0d5a 0x9ba06bc83107b2 0xccc3b988a502ea 0xc06b818881c3)))) (q (q (q (w 0x161c0184003812a 0x12b41ec81fe8063 0x22c4694095851e 0xe001883281af) (w 0xd7c15483d50925 0x99400584ff0fba 0x5c0d685870b12 0x1c4c1d5854f0aa2)) (q (w 0xf7c2f68368802f 0x82418f81d10c62 0x4a422d84a31436 0x161c1b983bf015e) (w 0x14cc4db85290b0a 0x17cc45d887f002e 0x1ecc49a882b14f6 0x165435788b90312))) (q (q (w 0x6141d440ef8006 0x1144aa890d0b06 0x8fc309865b0c8e 0x2234252828303ae) (w 0x22e4430854d0d62 0x251c41e86b50d3e 0x3fe2ca86af1126 0xeac001818901de)) (q (w 0x1d6425d89ec81df 0x13e4215410d920a 0x23a405a80170022 0x22ec45c871300e2) (w 0x77c42340118be6 0x3843f7847f101a 0x1b6c17d82bd0022 0x1be43ee826513ae))))) (q (q (q (q (w 0x62428180250f36 0x218407785210392 0x13bc31086af1172 0x1ab4443810d1056) (w 0x14c2008c0030b2a 0x5e21f84890736 0x6241d580ff0021 0x113c04b40118006)) (q (w 0x282a038c4ef0a12 0xc0c4ad81190402 0x1f74243830d060a 0x14c4066828100e2) (w 0x20340ef848909d6 0x24d441584ef08f6 0x14943d98a7b0046 0x165435788b90312))) (q (q (w 0x25e00887ff0006 0x20ac475856509a5 0x292205ac6af1172 0x4c23980e70406) (w 0x13ac39882810ed6 0xc1c51b821e81cf 0x3be15d84ef06da 0x15ec287876b126d)) (q (w 0x1e43f780e701de 0x77c24482bb0fba 0x25c356847b101a 0x442ca87ff016a) (w 0xde41df40978006 0x161c29583c70baa 0x1c241ba82390b0a 0x17cc3d688ef030a)))) (q (q (q (w 0x1ab444386b5112e 0x22e444681d50ca2 0x16543578893107a 0x14ac1be82bc822b) (w 0x8e438c85850b0e 0x225c2f981850e12 0x223435688870d6a 0x19442ca86af1172)) (q (w 0x1c436d87a08233 0x15fc244853101b2 0x77c08c810b0f4e 0x183c08a84ef08f6) (w 0x129411881d703aa 0x153435880ff111a 0x1ad434f88b910c2 0x20f43568621110e))) (q (q (w 0x16543578893128e 0x154c252891c80e3 0x6242928070822b 0x1c604b80030022) (w 0x4a63f480210fad 0x5d63f180210fa1 0x5d415d80ef0f99 0x158406c86db0252)) (q (w 0x77c307810b0afe 0x2234118847b03ae 0x1a7c45c854d01fe 0x1ab431088870d6a) (w 0x224c4a3883d000a 0x4540c485950d5e 0x7240018011012e 0xc44db401180e2)))))) (q (q (q (q (q (w 0x35c2a087b30a66 0x8c49a82af1056 0x22e402081890f66 0xf6400185950d5e) (w 0xf9446540238022 0x402038c82b11d6 0x940468a7d055e 0xa3c1ec80410df2)) (q (w 0x130c03884ef0a42 0x22e43ff828f101a 0x188444386af0d1e 0x4400185950d5a) (w 0x50c2fc40238046 0x60411b84091582 0x23ac08788cb120a 0x52422740719056))) (q (q (w 0x2754007825d06b2 0x7aa046c08b0e1a 0xf64020880d095a 0x4401183ab08f6) (w 0x173c1f488ee8047 0x296c53085cb111a 0x1abc44989471172 0x33455640978b2a)) (q (w 0xa04370855f07ae 0x19743d18561010a 0x173c1ee83e70cca 0x1534358888d0b36) (w 0x224c4a388b910fe 0x21627785950d5e 0x14fc03082010ec9 0x12c422780130a6e)))) (q (q (q (w 0xddc07e849b001a 0xf6404b84ef010a 0x4402080030312 0x504393400d8046) (w 0x4a42b6856b0216 0x161c1f3890d0b06 0x29841c385cf0462 0x221c310888d128e)) (q (w 0x22e444980050d3e 0x165435786b50d5a 0x62452d81c90d62 0x3401180110006) (w 0x6ec1a38b02810b 0x1b6c049801303fa 0xf5c15e852b026e 0x5e4370860d06ee))) (q (q (w 0x15b42b582510216 0x24342c185010ac2 0x173c2e083dd07d2 0x251c2cd83870636) (w 0x1a7c4438621111a 0x1ad435688b91126 0x153435885950d5e 0x72401180030312)) (q (w 0x4404284ef001a 0x26dc0188708801b 0x16bc20385768023 0x8e141869512e2) (w 0x99401186530afd 0x443da80210fbe 0x1ac4251854d0a06 0x1a7c45c87170462))))) (q (q (q (q (w 0x251c35686210d6a 0x1abc00287f11126 0xcfa008c8390b2a 0xac40ed862f027e) (w 0x8412b87df0c1a 0x1ed42c3823502c2 0x2b0c48685830a02 0x441f383e90cca)) (q (w 0x251c2cd87f10636 0x224c002869f0c42 0x1abc35a86ad1172 0x20e42a686b10b2a) (w 0x140c0c48003001a 0x226403e88aa8007 0x20c438f889b1112 0x1a2c4438091081a))) (q (q (w 0x1f242ca86b50d5a 0x208c27188390f66 0xbd40b8400d8006 0x1acc2cd886b0b46) (w 0x224c3478887124a 0x1ab40d0819d1172 0x2214455852f0d5e 0x1f0c3cf8a0f0b2a)) (q (w 0x1d3400187cb0f82 0x1b9c11887ac8023 0x25042ca87090d5e 0x3400180110e9a) (w 0x8e00187068023 0x10d4315826b0275 0x46407f403189c6 0x4ac20c81d510c2)))) (q (q (q (w 0x153435881850cca 0x1f61c6881f0f56 0xc402083d91211 0x138c20688b9045e) (w 0x171c0f98654810b 0x1304501851b032a 0x20f411181370db6 0x24e4449838d045e)) (q (w 0x138c3848541000a 0x22e40c2888106e6 0x147204bc35d0f5e 0x126c100834306a6) (w 0xf64256834502b6 0x21457581df012e 0x188444386b50d16 0x1449c86ad0cbe))) (q (q (w 0x1ebc0c2888106e6 0x22ec117807d06ba 0x165435788b91126 0x3400885270046) (w 0x228c41940118006 0x20943da818500fb 0x442ca86af1172 0x36011800d0006)) (q (w 0x222445581430071 0x2034418889b118e 0x1a2c04886af0e26 0x1ab444388390d6a) (w 0x4641184e30b2a 0x226c46382771155 0x1ad434580111062 0x1f2441185951072))))))))) (q (q (q (q (q (q (q (q (w 0x110c3a040118006 0x138c20685e70b6a 0x236a011c89313ba 0x1a2c3578023062e) (w 0x165435688870d6a 0x166c10a84fc8047 0x20fc2e340398ab2 0x130436d851b1406)) (q (w 0x15fc06c8085826e 0x75c40286130216 0x3fc08a847b0506 0x221c35a869f0392) (w 0x22e411786ad0c42 0x20940028939071a 0x224c2a6859b025a 0x207c35885950d5e))) (q (q (w 0x3343748092812f 0x18341bb83d70a56 0x160c2b0810b0dc2 0x17041ee84e1121a) (w 0x4b404b8419070e 0x20742a686b10b36 0x1a7c0e4881f104a 0xe3435688870d6a)) (q (w 0x8c400289391126 0x165435788b9045e 0x2b2c0428222812f 0x22e41178031107a) (w 0x1449c8893071a 0x90a018c4e3081a 0xd8c31589cf0712 0x22ec11181d5047e)))) (q (q (q (w 0x197c44386b50d16 0x138c449838d0d5a 0x2162ca86af0bce 0xddc27a80fd01e9) (w 0x57c30e8421156e 0x5e4127847b04fe 0x166c501812b0a82 0x21418d86c91236)) (q (w 0x209c45d889315d6 0x22e4117823106ba 0x165435780051272 0xd4c140851c810b) (w 0x126c100834306ee 0xf6404284ad068a 0xd7441380310082 0x188444386b50d16))) (q (q (w 0x1449c86ad0cbe 0x1abc45c822f0462 0x173a018c0970b2a 0x2b0c0bf812d09aa) (w 0x1ac414588a30b36 0x224c1c688b90a9a 0x21627185950d5e 0x25c04280311065)) (q (w 0x165435788b9045e 0xc00680110e0e 0x3623488ac8007 0x1722008c6f50f39) (w 0xba2018c971034e 0x156405240858172 0x10ec121858a812f 0x13ec11f817f06ea))))) (q (q (q (q (w 0x29633f88f509fa 0x15ec1a1820111f1 0xddc45f40d7836a 0xac207ac201083e) (w 0x15b406c87350676 0x15fc4b3825681ff 0x20ba07fc60f01fe 0x40600188350a9a)) (q (w 0xaec35e80790fb5 0x20d43f68a5913f6 0x43e41788370f8e 0x1484238850f01dd) (w 0x10fc06b80e70ed6 0x10fc1fe40d78912 0x10ec0cd816881cf 0x61427e83250d06))) (q (q (w 0xe9c29240ef84ca 0x3bc295809309d6 0x75411f860b03e2 0x128c25284a70506) (w 0xbcc04a8527087e 0x75c1ef83688127 0x5042c283830bde 0x178c27e89b7052e)) (q (w 0x1864312869f110e 0x1b0c36286bd0cfe 0x67c049831b0b32 0x256c07387db04ca) (w 0x1ec40c285c3061a 0x43c17980cd01ae 0x20bc52f8489012a 0x20d438781010632)))) (q (q (q (w 0x10fc00188370f8e 0x61418d85c28127 0x18342a3810b03ae 0x120c49982bd0ffa) (w 0x12ec20281430466 0x24140c0857f121a 0x1b3c4178a5f02a6 0x20a418c82310d36)) (q (w 0x20d43878093137a 0x24e00188370f8e 0x275400789ad04b9 0x1be4386808d00c2) (w 0x504070408d89de 0xf64081808c812b 0x1824016408d8082 0x1bf42c5844d0a1a))) (q (q (w 0x2543ed808d086a 0x18a4261899b02fe 0x188c36785c30cfe 0xc4c38f86c30d7a) (w 0x296413389fb000a 0x149c405870f0fda 0x153418c835d14be 0x1f1c41b8093105e)) (q (w 0x4a04ac003106a 0xf64157810301ea 0xe3a06bc4ef0082 0x386443865f0986) (w 0x39e35b894f01b1 0x19fc312869f01fd 0x17ec07386d10da6 0xd5425284a703ae)))))) (q (q (q (q (q (w 0x72401087db04ca 0xc64277835d0e1e 0x3be41a882f0a9a 0xec1c18229139d) (w 0x178c34d84c30dfa 0x19ec45c88870cbe 0x15342c3824309fa 0xa5a01dc435097a)) (q (w 0x14ac06580b1002a 0x75411f803b11f6 0xc6c21a831903ae 0x113a00ac54d0b86) (w 0xf7437080670226 0x21c3788799002a 0xc0c08281fb01e2 0x1c3c1a08279145a))) (q (q (w 0x170c18682f309de 0x153407787b1030a 0x2ca00ac835105e 0xa5c15981070676) (w 0x19fc30c862512aa 0x14ac32486d101a2 0x75c0ea805b01ce 0xd5427484e7094a)) (q (w 0x1f6c132819f064a 0x6142e1831b002a 0x35c21a80ef0f62 0x15342778319012a) (w 0x20d4387882f14be 0x24c40588370f8e 0xd0448c40158006 0x19ec34682448077)))) (q (q (q (w 0xaf4306810b126a 0x1041ec84c5121e 0x1d6448284c30afe 0x1a6c367882f02a6) (w 0x26f441483190462 0x1c3c049880b002a 0xc41b87c7106a 0x81c07e811c802b)) (q (w 0xabc0d981af0026 0x13d4042408784f2 0x99c1978754810b 0x254c40584e107b2) (w 0x1be413e82190fda 0x24e01082e50722 0x552000c0010dc5 0x4c258815901be))) (q (q (w 0x11ec3ff4095888a 0xe5c38686cc8163 0x38c3a340b38726 0xb543e340cb805e) (w 0x45c55840d19566 0x39e017800281bf 0x71a077c7470005 0xb6400140f185ce)) (q (w 0x13144d740f58f36 0x40c0f0806681fb 0x6a41c281e301f6 0x1040e4881f0476) (w 0x27e427f40ff87b2 0xa6430d868109fa 0x191c07f800902fe 0xe2c04880fd05f6))))) (q (q (q (q (w 0x99c00286870d9e 0x138c3e289391362 0x2641987fb103e 0x209c08186170129) (w 0x24638587c50462 0x2142b081330025 0x2a9c28d85a10206 0x1b3a042c3d90082)) (q (w 0x1040ab80850122 0x11ec3fd83d900a6 0xb643cb80cb1012 0xc01783410f8a) (w 0x238453b80de8123 0xd0404884bb12ba 0x11c16682c70012 0x1a9405780c102ae))) (q (q (w 0x32c404847b0ff6 0xb643cb815f005e 0x2641987c50006 0x1b0c3a8883d012d) (w 0x1d542c58571089a 0x12f42718267044a 0x6455b4091886a 0x179c530800b06b6)) (q (w 0x2ac200cc8b91126 0xe1405080fb0036 0x1984367846b0a36 0x25621a84bd018e) (w 0x18ac14482870031 0x24452b8341012a 0x1c2c4198009086a 0x24a4023881f09c6)))) (q (q (q (w 0x3040af86a502ae 0x32c404847b0ff6 0xbc3e282d90f2e 0x263e280ef0006) (w 0x6615781030025 0xab4059805f04b5 0x17e3a3802f095a 0x142c28281670351)) (q (w 0xcd407e84c308c6 0x1434386cf0b42 0x17c2b38adb15d6 0xb5c004802f0556) (w 0x12b44d4405f8006 0x104c461409185ce 0x118421b843902fe 0x19fc2c585071146))) (q (q (w 0x15343a886c30d8a 0x1a1c048880f09c6 0x39438b879d000a 0xbc155805f0fe2) (w 0xc16c82d70012 0x2461ae800880bf 0x10400cc8bd0031 0x21c028409787b2)) (q (w 0xb1c02083d9012e 0xbc02f87470682 0xb643ce405f8006 0x123a043c74701c6) (w 0x394271854d0d46 0x17c57584350fe2 0xc0178091010e 0xa3447d40878012))))))) (q (q (q (q (q (q (w 0x534361859b050e 0x203c21a84e30a9a 0x17c04380910022 0x24001802f05b2) (w 0x167c07040118e0e 0x86c04e8ab5000e 0x159402b82fd041a 0x42c2c1857f008a)) (q (w 0x2bc14c818702fe 0x1964305864d018e 0xf3449486a50c1a 0x1a2415e806f05f6) (w 0x3f433f86190c52 0x1af423d84c31336 0x27ec34d86cf0d86 0x1f9c3218267000a))) (q (q (w 0x38c402815f05ae 0xb643c9802f0e8e 0x442a680030f82 0x131419e40078012) (w 0x130c0428aaf121e 0x8c434d86cf0afe 0x2014381881d0ade 0xf6415782f30a9a)) (q (w 0x1041ec80190082 0xd0413c80e30556 0x28b400d80b88033 0x166c40e830d12b6) (w 0x55c04a88930462 0x24a402386a50182 0x20140af87c10e06 0x640b7834101c6)))) (q (q (q (w 0xb1c004854d000e 0xb643c980e3100a 0xc01787c10e8e 0x1e00888250022) (w 0x16f2004c0e301cd 0x46411846108be 0x26542318687118d 0x226c41c80111092)) (q (w 0x138c3e482671062 0x1c004880d1046 0x127a004c0070fde 0x153c04b800b0712) (w 0x18ac14484fd14b6 0xeac271802f1172 0x1e2423185a08017 0x1c4c00586870d9e))) (q (q (w 0x20e400882f11046 0x32c40680091136 0x1c41887c90006 0xc065880d0162) (w 0x1f2407780070f92 0x1c3e480f5000e 0x2623f879a800f 0x24dc0cb84db00fd)) (q (w 0x163c12f83a11442 0xafc00982ff0b56 0x122421f85090e1a 0x2e00380e3036e) (w 0x1f2c37a830f0f71 0xbc00587470596 0x2022008c003058e 0x15944b440198592))))) (q (q (q (q (w 0x1d0200dc8070cf2 0x13a40164047866e 0x19fc18980a50436 0x1aec280402d8c12) (w 0x8240c38a1b0532 0xbf40bf819280af 0x182402b802d0212 0x149c04680470706)) (q (w 0x19fc30c86290036 0x1b3c36186bd1336 0xc4c2a689fb0d36 0x5d456287f3000a) (w 0x8400c82ab0df6 0x117c482401b800e 0x1af427286cf0d46 0x175c3fc800504ce))) (q (q (w 0xb623d8a5b0fc2 0x3c2b0804314e1 0x1b3c19785a113aa 0x1418984b30cc2) (w 0x11ec01087e10a9a 0xb40468435097a 0x1d1c01080190036 0xbc00880070582)) (q (w 0x94545400f8006 0x1ef433580070a42 0x12bc2178aaa8033 0x6e1ec805301d6) (w 0x73437e86cb0b05 0x100402289550886 0x16c075865b0c92 0x129c252805303ae)))) (q (q (q (w 0x224c4ee87430946 0x6c1d5854d1172 0x9600382c7005e 0x1d0c2cd84a50e49) (w 0x1db40198492805b 0x75c25289ef028a 0x10e02c81e48067 0x10c01984a713e1)) (q (w 0x1b0c35e867f0bc6 0x1bf41c18645005a 0x1a6c36784c301fa 0xeac2a68253004a) (w 0xbc00d84bd086a 0x180200dc007058e 0x48455b83810792 0x5ac05381bd11c2))) (q (q (w 0x6c3dc889d00a2 0x1bac003802f058e 0xb2c0af80db0f8a 0x3c3de80190cd6) (w 0x2a12007c0030022 0x3c3e5880f0582 0x3e00380110006 0xb043a3800b14b9)) (q (w 0x1f2400182c7005e 0x25d2001c007001e 0xc52f40078646 0x11c4367846e8017) (w 0x1fb41d082c3000a 0x163c13c80bd037e 0x142438682bf0026 0x1f1c41a843f0912)))))) (q (q (q (q (q (w 0x54017800b058e 0xaf2007c003106e 0x41c367899b01fa 0x1fb43fe8627000a) (w 0x724010809305ba 0x5401782ab0f8e 0x3c40588370016 0xc41a882f0a9a)) (q (w 0x4842788af4800b 0x6f455b837f0792 0x5ac028889d11c2 0x57c0028a59014e) (w 0x2c163800301e6 0x11f2002c015005e 0x1406887b10126 0x2c00a802f0f8e))) (q (q (w 0xe001800f106e 0x7c08f4005850a 0xc13889f30e72 0x11041e880f08017) (w 0x111c2208736801f 0x4600180c30cc6 0x127200ac4410c3d 0x6625685090146)) (q (w 0x96c0788377024d 0x6e00183d9095a 0x6c012c74d1521 0x10fc1ec845306e6) (w 0x6e2ca86af1172 0x10b41ce835701f1 0x4c25b8063126e 0x9c413d80770ed6)))) (q (q (q (w 0xc170843f0a12 0x1f52017c01b005b 0x6c011843f00f2 0x8bc356802f1272) (w 0x6e2ca86af1172 0x1ac42a684a306c1 0xce4128833005f 0x165435788b90036)) (q (w 0x286c0a7401b887e 0x10e0018191031a 0x2954418800f00e1 0x12e4021827b005a) (w 0x22e40018271087e 0x1ab444386af0d1e 0x694162400f8b2a 0x1d243b981410c56))) (q (q (w 0x103400787dd04da 0x1a2c4438621066a 0x165435786b50d5a 0x138c3f7871308ba) (w 0x3e00d88231072 0x11741ec801906d5 0x8bc0114019887e 0x207c2ca86af1172)) (q (w 0x22e4117893902f6 0xcc00c85950d5e 0x165435788b9087e 0x7e427b81c48037) (w 0x85c4ab80a3031e 0x3c41f7849d00f6 0x114c1b9802504b6 0x11741ec84ad06d6))))) (q (q (q (q (w 0xc35788b9087e 0xf342768410804b 0x2304123819b0192 0x21443b989a3097e) (w 0x1f54088809904da 0x5ec02380230f56 0x221c22e80251272 0x22e411786ad0c42)) (q (w 0x6c00785950d5e 0xbec0be83f8804b 0x103c1b2809b0b52 0xad448b862b0662) (w 0x68c4ef885d0062 0x1d14017826d09c6 0x20943ef87f10f6a 0x1884117801b004a))) (q (q (w 0x1ab445c88970d16 0x10fc2ca86af0d6a 0x9dc2d0400f801e 0x20e4411889b118a) (w 0x1ab444386b50d16 0x93a007c00f0b2a 0xd7402083d9011e 0x1abc45c822f0046)) (q (w 0x24e400780030b2a 0x228c0e5859a8037 0x22e444988330a9a 0xc00d85950d5e) (w 0x233c1f48a9c8047 0x15342cd830d0b9e 0x224c4ee881f0d62 0x1c0c2ca86af1172)))) (q (q (q (w 0x5ec40f40258006 0x209401287030b2a 0xa011c9390046 0xdc3444025842e) (w 0x6c402847f0f26 0x6e0018023001e 0x16c42fa8a0700f9 0x188401c800d034a)) (q (w 0x1ab445c88930c56 0x138c13685950d5e 0x1c5c40787f10fbe 0x8c007801b104a) (w 0x23c004400d800a 0x34406804107b2 0x1ada00dc003001e 0x1ab4443801b1136))) (q (q (w 0x3c40688390b2a 0x5ec3ec400d801a 0xddc06e400f8dde 0xae408f401b8006) (w 0x4e2011c0030186 0x19a016c00305c2 0xbe0018a1b015a 0xcac03985b7153d)) (q (w 0x2c24034839f061a 0x9c407583990852 0xdc018c00305da 0x2a019c003001a) (w 0x13741dc400b8082 0x47c00f8451072a 0xb7c1548147004a 0x3427786f90092)))))))) (q (q (q (q (w 0x54408d40458006 0x6f40098263007a 0x2afc3c682bf0efe 0x9c4045870d025e) (w 0x11201ec00305be 0x110402740478066 0x13e02084ef00ca 0x13bc020822b10a5)) (q (w 0x172028c003001a 0x10c1ff81b115aa 0x12dc1c084310ac6 0xbac27780771306) (w 0x8b2029c0030a42 0x10c19582610a6a 0x2dc1ca813d0e56 0x14c2c886930972))) (q (q (w 0x14e001800d0a42 0x2b641ed857b03e9 0x1dac26884b9016e 0x10fc43e8a1101f6) (w 0x15e001839b1266 0x3c0bd80011345 0x15c537824f14d6 0x1242ca86ad0c42)) (q (w 0x11c019800d00a6 0x5ec535400180a2 0x24742518024808f 0xcc16f8019028e) (w 0xc000800d0e9a 0x3b446a82168033 0xdcc17b40518006 0x6402883d908a6)))) (q (q (w 0x343a680330082 0x28ac3b740198002 0x2752028c00304e2 0x164c2fb8241069e) (w 0xb7c02881470242 0xdaa029c00304e2 0x117401a832711aa 0xa40d540578006)) (q (w 0x342818a4305ee 0x95202cc0050296 0x29bc02c82f70052 0x6402980570296) (w 0x4019800d0e9a 0x1800a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8707768528578980814904),(1,180),(2,53),(3,1058450378587521197),(4,83571206201431),(5,129204898562138),(6,126456320434232),(7,113947973685547508253024310),(8,118208842637402),(9,13825851550),(10,118211258949722),(11,1044962122311327945),(13,39216992801527272818793440993261060186),(15,106664775925909),(16,127006143865001),(17,824251101993967767),(18,14765596834),(19,71032915266511448537751733),(21,8781708652006201696422),(22,963870936913961112),(23,110512462594201),(24,69822882498105318916956216),(26,968384433018544307),(27,110513133887641),(28,1711563579859943469),(29,103366643867818),(30,8707921675709215604826),(31,130307631521961),(32,1728602),(33,11342749852),(34,71031808331247241460129848),(35,62644210197578980449405461802284441604),(36,11275534473),(37,13423018121),(38,13423018108),(39,8707921675710692278362),(40,127008023060663),(45,1842014031989407748),(48,1941661),(51,13691617436),(52,110513536540825),(53,99517749076121),(54,116010624819353),(55,222656339492894),(56,945895610935841346584558051418),(58,15385413319322950934635),(59,112162334195881),(64,1071986469458436186),(65,195720250761257),(68,66498668621144953944506458),(69,1062978720179544154),(71,120960373399705),(79,126036235554810600135753747),(84,777511577262194832877031866391),(85,950362887817699497),(90,933477516467655690684717408312),(91,115462211207324),(93,13490290850),(95,99517077889177),(102,13825990843),(105,115466436136462700082217052),(106,120958897004697),(107,129208119943258),(108,1765480880501809182),(116,968380584794800279),(117,8523323604744403304601),(123,102816485286052),(124,7158183478496469524629),(131,4685981960859585994825),(134,945856012896276417818991091803),(142,873801142919979098),(143,824258248886730900),(145,8671010159969147633827),(146,102266796179507),(147,112163206635689),(152,918834941445562517),(154,1058467421688979645),(156,7896035226495780937880),(160,115463853326510728799469599),(163,8523359633541422145688),(169,128651384258671),(174,1067456477927899289),(182,102266259726501),(185,8338784108061866098851),(189,113945944534685603877838852),(192,1720444884228071486),(193,4746564224816147030676105101246615),(197,950360688727335081),(213,172884214037722246071604999626678025388036),(220,8560329699924802691240),(224,15436283928),(225,1071984270166909123),(231,63476924660177488761593153445322743858),(233,1035920281795797032),(234,1747438439814627332),(238,14094276326203345846296),(239,14160961622),(243,520012608485546825750212538089488433618981),(246,23576378033471526839533598),(251,948299853193923863182257569851),(264,8117513258315449270362),(270,842272647731691668),(277,1058472919515553882),(279,23892639749),(286,1040444775902650537),(288,1040456321110311093),(292,819738703186231353),(293,4650127372882573519274966737507908195098968110),(295,117657945710704),(297,4685981960857706684457),(298,2576175541247758906271572494196740),(305,14161297498),(314,127007687352483),(317,100617260753065),(328,8671010156670679965865),(329,819738703521849401),(330,120959299657890),(338,220457316237342),(340,1058472920455127223),(349,1058472920454979753),(351,69823399110542519138967730),(360,8523386672182824714392),(369,103366375415961),(371,14430134362),(375,6936791018366443921556),(380,69823399128559666293268632),(381,217708537167902),(387,71032915266510898983256216),(389,70126220951342273325949111),(392,117661167190137),(403,1040449723570733205),(404,463044283272051745643356241956),(412,71032915266495505417568346),(421,927844889882189994),(422,8523364149235744694450),(426,39050656515225370782051274294743719986),(443,129206240960602),(451,107598382883825814625296388),(463,100617461989529),(481,1058458074095050908),(492,1810522),(506,118211527377093),(523,1058470169394167970),(526,101167217713288),(541,1787979085415464964),(544,14832738394),(547,14832345178),(550,1765480878152605755),(570,7933045816480721428632),(572,1720477324451643502),(574,14362935448),(580,15503909071),(590,999920077649428570),(601,4686036004055584063548),(604,14094344349),(613,8560329682882506670243),(619,8117531278214604275874),(646,216060678782980),(650,1053925883272618008),(651,109964183380130),(662,37782990633100968016298044),(673,120960709165215),(674,1058448727910678691),(675,13577312605488443662409),(682,14021182889409192509485),(685,1941738),(689,120960037855394),(704,100617462030489),(718,225328059175747842285173432324),(726,22971841336692315527544836),(732,102816686710948),(743,3431499763461975801860),(745,102816485286051),(754,3416379),(756,815249947368587327),(771,3186987),(782,126457260007496),(784,3383607),(786,3449143),(796,3219787),(798,3023205),(817,120960708944025),(820,129208120172722),(825,64684541958910216168997015),(831,3449189),(839,3416427),(840,3481963),(841,13020602547),(847,3481969),(848,11476992165),(856,563016481458847800),(860,684616418431787031),(863,100065961246871),(864,6789217068525479542932),(875,4686036005156035461182),(876,118211393167510),(894,1720444882751512638),(898,14832468058),(904,13691756725),(906,8560113508450185797768),(913,13423149193),(914,314474551788383930695167729668),(916,1058472920119468213),(918,1058472920119435445),(921,936859236700807304),(923,918833841128571028),(925,12148088985),(932,1720444882952609847),(934,15704498285),(938,4685914397519326462002),(940,14093884491596361850967),(953,11437553315291949621286),(955,11437247068867953737750),(1064,1720444884026351671),(1071,93694961032856553415655449),(1078,1630365194897940522),(1086,127008023060630),(1091,3383679),(1094,23891640325),(1095,104465887043734),(1097,3416445),(1100,4464607518428148195369),(1101,15436054639),(1102,102816686727318),(1103,227057674731582),(1106,210015244378174),(1107,127008828203157),(1116,3416421),(1124,14094270612),(1127,103366375415972),(1136,13691756731),(1138,208915598762076),(1150,210563725279268),(1158,1657393389933281360),(1166,563016481123303480),(1175,195721459228708),(1176,995364245246713912),(1184,15705358435),(1185,14765711508),(1190,38387564232380472663433271),(1191,1720444882482815007),(1197,1058450378654703779),(1216,819747501359702073),(1217,101167217918109),(1229,1720444884227678255),(1233,11437553315291949621270),(1242,14093884491596361588791),(1247,15704457315),(1258,1040435979809603753),(1262,208915598368813),(1265,6369374852115496924540640952549399),(1267,52178243255081865064906414398525161498),(1281,15436529718),(1289,963877533245440151),(1293,1810604),(1297,1040435979809628329),(1303,1040432131183288470),(1306,6789190041979778793608),(1313,963870386016952374),(1314,115460868874333),(1327,1884280),(1328,208922913775676),(1333,963872585040207930),(1334,918833841732616340),(1335,117657945751673),(1342,837769594772881471),(1348,6936804533563976687785),(1354,102816485318825),(1355,13577366650333441122352),(1359,1053911040402096184),(1360,12550840473),(1372,572019282264277054),(1375,104465887043750),(1377,195719647174733),(1379,815246651652620424),(1383,71032730672951778725888163),(1384,846776247090700436),(1396,1035911485702774808),(1397,15436791894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473737 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1dcc3bb86b9101d 0x5dc0cc8a6b1486 0x9405b81f9031e 0x128c01b83390c42) (w 0x247439686930d5a 0x156c277822b0b2a 0x1504006804100c2 0x11200cc0030002)) (q (w 0x34000855b0062 0x29bc023824e8053 0x128c45c82d1111a 0x342ca891d0d5e) (w 0xdc00c80010a82 0xa000c0030052 0xb8414840198e5a 0x22c07540298006))) (q (q (w 0xc16f8271007a 0xce13681ce8063 0x29b406283c3003d 0x14e404086a10d26) (w 0xde00184ef009e 0x164c01ec2f9024d 0xb9c2778011009e 0x4600680030062)) (q (w 0x4429281b90b25 0xb9c006800109de 0x198c19c40118006 0x128c001803f0016) (w 0x3400885410b32 0x2e2ca86af1126 0x6c2b084a301a5 0x13bc17581270102)))) (q (q (q (w 0x1ab444386af1126 0x1c4402080310b2a 0x46001800d009e 0x22342cd83e70b9d) (w 0x1ac42a6890d0aaa 0x4401b856108f2 0x1a7c35788931172 0x165435688870d6a)) (q (w 0x222008c00d0062 0x1a4c1bb801b065a 0xcc3ec401b8006 0x4401f800c8063) (w 0x57423e40338006 0x2c019859b061a 0x1abc44980110a82 0x2e00180010b2a))) (q (q (w 0x140c41980310fd5 0x6d451a4011801a 0x12c1fa85430026 0x1224175866308a6) (w 0xc21f84b90086 0x149c00889310027 0x1884443800d0576 0xc600085950d5a)) (q (w 0x19a2019c5790385 0xc400085250372 0x3a2018c003001a 0xc2c44782bf0066) (w 0x13bc16f84cb004e 0xe7c01640278006 0xf2c29d816d040a 0x9ec03b857900ca))))) (q (q (q (q (w 0xc01f8271047a 0x1bcc0d587cc805b 0xce002800d0a06 0x5ec19986fd0df5) (w 0x1ab44438033001e 0x1b4522400f8b2a 0x440078a6f0d62 0x1884443800b0a4e)) (q (w 0xb40e485950d5a 0x3e001800d0062 0x132c08f80c308f9 0xc4006827105be) (w 0xc000800f0a4a 0xce2a6888c801f 0x247425180d5008d 0xcc2a6859b061a))) (q (q (w 0x165435788931172 0x35453740378006 0x166c251830d006e 0x3c008854d123a) (w 0x1abc449800b0a4e 0x16543568621110e 0x23a005c0030062 0xc020847d07b2)) (q (w 0xe841388474801f 0x11540478517064e 0x1d34000891d0946 0x3421f82750016) (w 0x423e40118006 0x2a7c186801101aa 0x2c3a6891d0946 0x12e400140018006)))) (q (q (q (w 0x223c011804c8017 0x29f42f489d5157e 0x62008c003065e 0x22e403880198082) (w 0x1a3c41c86ad110e 0x3441885950d5e 0x119440640318002 0x268c2b081990056)) (q (w 0x1f743a488510ee6 0x1fbc00680710062 0x1abc34788b91072 0x16543568621110e) (w 0x2201bc0011062 0xcbc4478abf0046 0xaa4014880d0dfa 0x221c41c810d1056))) (q (q (w 0x441885950d5a 0x26001800d006e 0x15840cc802b1019 0x21443b986fd1056) (w 0x243ee8a7d136a 0x1ab44438621006e 0x20e43f7800d0b2a 0x1492004c0011062)) (q (w 0xc13880270576 0x203400886fc8047 0xc405a800d0046 0x1ffc2ca86ad110e) (w 0x441c88310012 0x83c02a89e28023 0x9b4054816503de 0x10ec0b28300804f)))))) (q (q (q (q (q (w 0x182c013824b0922 0x1bc17d85f10bfe 0x5044528561054a 0x1d2442887731346) (w 0x1f7453e826d136a 0x221c310899b0022 0x165435786ad0bca 0x20e43f78713001a)) (q (w 0x600088310012 0x1f32004c0350005 0x1e72006c78b05a6 0x4c2008c7b505b6) (w 0x9422984550702 0x9e00183d90082 0xae3d982db0f35 0xc600182710699))) (q (q (w 0xd63ee82d30f35 0xde50182d30381 0xfc115804f024d 0x111c00d40458006) (w 0x13bc02780770e6e 0x1b400dc003007e 0xa023c0030186 0x1c542b1404d8b02)) (q (w 0x12dc05b85230096 0x62c4c1807700ca 0x40268271058e 0x1cec001404d8006) (w 0x134000803700a7 0x13630e8800806f 0x135a006c00d0001 0x284c03284b7016e)))) (q (q (q (w 0x14c4c180770272 0x416384890316 0xd2411e8271145e 0x15600180371446) (w 0x2416884b700ed 0x145202bc00300a6 0x9242d181dd008a 0xccc169803700ae)) (q (w 0x1540298293001a 0x7407c400d8002 0x128c186802515a2 0x7600185990b36) (w 0x1af4443800d1485 0x15341638057003a 0x14c01a8249006e 0x2a22006c00100aa))) (q (q (w 0x286c25b832b007a 0xc029843f0026 0x14c00683110027 0x15401b8001058e) (w 0x2fc195802e801b 0xa01ac00300d2 0xd43918037883a 0xd60068001058e)) (q (w 0xac57482db03a5 0xc62448030807b 0x941ca84dd0e65 0x47c00f831100a7) (w 0xb1c01e8031028e 0xd44c080490022 0x6001800d0002 0x2006c0330e15))))) (q (q (q (q (w 0x23a019c0031542 0xd600183d90082 0xa02ac2eb0005 0x63c0014057831a) (w 0x17614f800280b3 0xa02fc3210005 0xa8c001406184e6 0x196153800280c7)) (q (w 0xa034c2a10005 0xa74001406f84e2 0x1e6061800280e7 0xa03dc0c50005) (w 0x16e4001407d85be 0x216360800280ff 0xa043c9830005 0x2a840014089811e))) (q (q (w 0x1d603a80028117 0x16b2046cac70005 0x874001408f800a 0x24e54a80028123) (w 0xa03bc0770005 0x904001403f807e 0x25e3498002812b 0xa04cc39f0005)) (q (w 0x6e4001401f803e 0x27617180028137 0xa036c06d0005 0x3dc00140a1919e) (w 0x1ae03580028147 0xa052c1270005 0x9d400140a785de 0x2b645380028153)))) (q (q (q (w 0xa058c5d30005 0x158c00140b3852a 0x2f639480028173 0xa05fc4170005) (w 0x2ac00140c181aa 0x30e19380028157 0xa062c3290005 0x140d540038306)) (q (w 0x160028254818f 0x32603080410b25 0x24438280410421 0x130419d85a48123) (w 0x28c04380428197 0x4021c06100aa 0x34622080b88147 0x2baa069c0b70621))) (q (q (w 0x1a8405040d588fe 0x11f201dc05f0076 0x1afc36c40db8066 0x1c0fd80cd0612) (w 0x1204026800b016e 0x17c01981c100c2 0x401d843f0002 0xcc0e080d50146)) (q (w 0xcc01e8010809b 0xe4561808e8023 0x1abc45c8893045e 0x2a7c48e8595025a) (w 0x1343a689410022 0x46051800105e6 0x2a4278811d0121 0x10fc03080c90186))))))) (q (q (q (q (q (q (w 0x406b8010807b 0x1406387a0809b 0x3412780331302 0x26042ca86af1172) (w 0x1600885030066 0x48c2a2805d0695 0x2fc10181bd028e 0x18433484ef0066)) (q (w 0x14537400d8002 0x19a402680a3001a 0x44019800100c2 0x13c44708002801b) (w 0x324028887d002a 0x4019803d0152 0x34403b40158082 0x4026c0610162))) (q (q (w 0x17601d800080a3 0x1640b9835100fd 0x9400584f3016e 0x54020800101b6) (w 0x1d3448e80110946 0xcc028805d1302 0xfc405c400b801a 0x7c1bf83a106e2)) (q (w 0x2c403b809500c6 0x10fc030805f00aa 0x34a00ac0110002 0x15404980870156) (w 0xcc000806100be 0x30c4a14015802a 0xec4c0891d0946 0x44019800100c2)))) (q (q (q (w 0x4600a800d0e9a 0xd0444e86a10ce5 0x402f807d0142 0x224c01c40518066) (w 0x1294272808f1172 0x1c5c41686af094e 0x142ca891d153e 0x5400880511302)) (q (w 0xbcc006874d0016 0x2b3a002c0330002 0x13bc03080570362 0xec44c87dc8017) (w 0x138c026800d8f66 0x4600088231136 0x22e4347888700e1 0xac2ca86af0d5a))) (q (q (w 0x20e400880d7009a 0x1441880330002 0x226c021800c8023 0x1441184e30002) (w 0x2d408687fe801b 0x20340ef83071056 0x1654356888708fe 0x20e4051802b00ba)) (q (w 0x20c4019879b0002 0x60068011000a 0x43874005906a 0x115c09a80a6801b) (w 0x1ac04488c9012e 0xa008c07900da 0x324054887d09e2 0xe21f80bd007a))))) (q (q (q (q (w 0x20ba00ac58709f5 0x452f402b8002 0xac2a680048067 0x35c0228032807b) (w 0x14440f440458066 0x1cc0408261011a 0x1ec03b80a500ce 0xfc00d804b009e)) (q (w 0xcc0208055008e 0x98c05e401b808a 0x2e019801b0016 0xcc01480230059) (w 0x1b3c449801c8037 0x1402a803d0dfa 0x7400b880a803b 0x1484005883709de))) (q (q (w 0x11f2005c0010066 0x15400580110026 0x20dc00d87db0666 0x10c01980010fda) (w 0x143404f849c8017 0x36425d80af0b0a 0x1d244a78455070e 0xf642cc859b10a2)) (q (w 0x189445c88930da2 0x33c16789a30c46 0x1f6c2a6800b0f62 0x19a440580410032) (w 0xac006822b012e 0x460198001000a 0x49400880350f31 0x43f688370032)))) (q (q (q (w 0x89c01740118066 0x7a009c099013a 0x51c024808500a6 0xaa403e80870026) (w 0x4e019800b00de 0x13bc21f80090b25 0x181c4f340098066 0xc540ea85e50b3a)) (q (w 0x129436784e709d2 0x1bf43aa84b3094e 0x2440584bd06aa 0x1f6c092833304a6) (w 0x1ec427785270026 0x1fb441b854d0016 0x4002800d0022 0x19a2004c0330056))) (q (q (w 0x46019800b0136 0x240058525001e 0x242928010801f 0xdc23e40118016) (w 0x30423e401380fa 0xd5425984a3061a 0x4c3ed81250666 0x13bc008880b097a)) (q (w 0x1c8c3f688370a9a 0x4007800b0012 0x26019802b000a 0x2ea007c03301ae) (w 0x17c030800712b6 0xdcc00a885e800f 0x1b4433d83b90c4a 0x1bf444f8399085e)))))) (q (q (q (q (q (w 0xb3c003832f019a 0xec3cc80490fb6 0x153400587b10116 0x184334880b097a) (w 0xcc41b800f0012 0x1e002802b0002 0x19a4003808b08f9 0x1e019800900c2)) (q (w 0x2600380011051 0x2e019807d0061 0x14b4059835b0789 0x60422687250c72) (w 0x1a6c36781470a8e 0x41c03a83d9006a 0x2c40580270ffa 0x1bc41b815300fa))) (q (q (w 0x14004803d137e 0x4015800d0066 0x3e00087ed000e 0x202c3ac843503ed) (w 0xac4df883702a6 0x1c00080050012 0x43f6800f0016 0xcc010803a8017)) (q (w 0x100c4a6400b8016 0xc5c02d8657078a 0xd9c1f08a6113ba 0x7dc36b8ab91126) (w 0x54c4da83330d9e 0x26fc00587db106e 0xf401580010012 0x3e0038005001a)))) (q (q (q (w 0x2dc012835102e5 0x19403d80ad00d2 0x1041ec806100be 0x3140bc847d0066) (w 0x2c41b808b0006 0x3c3f6805f137e 0x401e80070012 0x2ae2001c0330056)) (q (w 0xccc0fb86d7091a 0x1f6c41b8153136a 0xac4df80030016 0x1c01e80050012) (w 0x23f43ac400f8002 0xb44047880b042a 0x298425184a7094a 0xc04589bf11ca))) (q (q (w 0x3c3f6800b106e 0x4015803d0012 0x1c0028033001a 0x20c0f3892e8023) (w 0x19fc34f8691110e 0x4436186c50d7a 0x1fb441b80430f62 0xf40158009001e)) (q (w 0xe2008c001000a 0x129404785550c7a 0x54c4728a61094e 0x3c4df8003106e) (w 0x1c006802b000a 0x7b2006c0010012 0x168c0b184250416 0x243454b886d0196))))) (q (q (w 0x1a7c3488887125e 0x1b0c36286bd0cfe 0x54c00887fd001a 0xc00587db106e) (w 0x14004802b001e 0x70002 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h64 h96 h106 h112 h114 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u124 := (R u128 (R u112 (R u96 Z3309 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473737 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4112 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1045,Z1958,Z3510⟩,⟨(R u71 (R Z314 u69 69) 71),(R u121 Z1261 121),(R u44 Z2243 44),Z3780⟩,⟨(R Z578 u108 108),(R Z1454 u61 61),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3922⟩,⟨Z856,(R u106 Z1730 106),(R (R Z2884 u52 52) u64 64),(R Z4013 u127 127)⟩⟩,⟨⟨⟨Z35,(R Z4155 u124 124),Z35,Z35⟩,(R u70 Z1093 70),Z2005,Z3572⟩,⟨(R u65 Z396 65),(R Z1317 u122 122),(R Z2328 u125 125),Z3830⟩,⟨(R Z628 u69 69),(R u96 Z1508 96),Z2683,Z3945⟩,⟨Z905,Z1786,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4033⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1142 71),(R u121 (R u106 Z2096 106) 121),Z3620⟩,⟨(R u106 Z460 106),(R Z1372 u123 123),Z2398,Z3875⟩,⟨(R u7 Z704 7),(R u96 Z1561 96),Z2753,(R Z3972 u120 120)⟩,⟨Z945,Z1852,Z3339,Z4057⟩⟩,⟨⟨(R u70 Z277 70),(R u96 Z1200 96),(R u44 Z2172 44),Z3718⟩,⟨Z507,Z1403,Z2488,Z3902⟩,⟨(R u1 Z795 1),(R u1 Z1649 1),Z2806,Z3988⟩,⟨Z998,(R u6 Z1914 6),Z3407,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4128 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1057,(R u7 Z1973 7),Z3519⟩,⟨(R u7 (R u6 Z319 6) 7),Z1271,Z2276,Z3787⟩,⟨Z590,(R Z1479 u125 125),(R (R Z2618 u52 52) u59 59),Z3930⟩,⟨Z866,Z1760,(R u57 Z2928 57),Z4017⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4159 u124 124),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1102 70),(R Z2033 u48 48),Z3589⟩,⟨(R u65 Z409 65),(R Z1321 u122 122),(R (R Z2351 u42 42) u48 48),Z3839⟩,⟨(R u6 Z650 6),Z1513,Z2706,Z3949⟩,⟨Z919,Z1798,Z3317,Z4039⟩⟩,⟨⟨Z188,(R u71 Z1153 71),(R u121 Z2104 121),Z3641⟩,⟨Z477,Z1377,(R u112 Z2409 112),Z3879⟩,⟨(R u71 Z723 71),(R u96 Z1566 96),(R u50 Z2758 50),(R Z3976 u126 126)⟩,⟨Z951,Z1879,Z3373,(R Z4061 u126 126)⟩⟩,⟨⟨(R u7 Z285 7),(R u57 Z1225 57),Z2185,Z3733⟩,⟨Z516,Z1409,(R u57 (R u50 Z2497 50) 57),Z3906⟩,⟨Z814,(R u1 Z1659 1),Z2813,Z3996⟩,⟨Z1003,(R u6 Z1923 6),Z3417,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1069 6),(R u7 Z1978 7),Z3547⟩,⟨(R u71 (R u70 Z345 70) 71),Z1283,Z2289,Z3806⟩,⟨(R Z602 u5 5),Z1487,Z2627,(R Z3934 u124 124)⟩,⟨Z882,Z1773,(R u121 Z2944 121),Z4023⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4163 u120 120) u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1116 7),(R u112 Z2048 112),Z3598⟩,⟨Z424,(R Z1344 u59 59),(R u112 Z2359 112),Z3860⟩,⟨(R u70 Z664 70),Z1546,Z2729,Z3959⟩,⟨Z928,(R u44 Z1804 44),Z3321,(R Z4045 u124 124)⟩⟩,⟨⟨(R u6 Z256 6),Z1163,(R u106 Z2161 106),Z3661⟩,⟨Z490,Z1384,(R u112 Z2415 112),Z3883⟩,⟨(R u71 Z730 71),(R u128 (R u96 Z1620 96) 128),(R u50 Z2766 50),Z3980⟩,⟨(R Z973 u52 52),Z1886,Z3380,Z4067⟩⟩,⟨⟨(R u71 Z301 71),(R u121 Z1246 121),(R (R Z2217 u108 108) u123 123),Z3746⟩,⟨Z526,(R u96 Z1418 96),(R u121 Z2528 121),Z3910⟩,⟨(R u65 Z830 65),Z1687,Z2823,Z4005⟩,⟨(R Z1028 u5 5),(R u70 Z1940 70),Z3446,(R Z4089 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4138 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1077 6),(R u71 Z2000 71),Z3566⟩,⟨(R u1 Z379 1),(R Z1294 u58 58),(R Z2302 u61 61),Z3826⟩,⟨Z618,Z1499,(R Z2642 u123 123),(R Z3938 u127 127)⟩,⟨Z898,Z1778,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4029 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4167 u126 126) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1127 7),(R u57 Z2080 57),Z3606⟩,⟨(R u106 Z451 106),Z1356,(R u112 (R u106 Z2368 106) 112),Z3866⟩,⟨(R u7 Z697 7),Z1552,(R Z2748 u125 125),Z3968⟩,⟨Z935,(R Z1847 u108 108),Z3328,Z4049⟩⟩,⟨⟨(R u6 Z263 6),(R Z1187 u32 32),(R (R u106 Z2168 106) u122 122),Z3689⟩,⟨Z501,Z1391,(R u128 (R u112 Z2464 112) 128),Z3896⟩,⟨(R u112 Z772 112),(R u96 Z1634 96),(R u50 Z2771 50),Z3984⟩,⟨(R Z977 u52 52),Z1895,Z3386,(R Z4073 u120 120)⟩⟩,⟨⟨(R u71 Z309 71),(R u121 Z1255 121),(R Z2222 u123 123),Z3763⟩,⟨Z556,Z1440,(R u50 Z2548 50),Z3916⟩,⟨Z845,(R u50 Z1705 50),Z2844,(R Z4009 u124 124)⟩,⟨Z1037,(R u70 Z1949 70),Z3491,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4123,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1048,(R u7 Z1962 7),Z3512⟩,⟨Z315,Z1263,(R (R u44 (R Z2245 u42 42) 44) u48 48),Z3783⟩,⟨(R Z579 u108 108),(R Z1476 u125 125),Z2594,Z3927⟩,⟨(R u50 Z858 50),(R Z1742 u114 114),(R (R Z2885 u52 52) u64 64),(R Z4014 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4156 u126 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1095 70),Z2011,Z3574⟩,⟨(R u65 Z399 65),(R Z1318 u122 122),Z2329,Z3833⟩,⟨(R Z630 u69 69),(R u96 Z1509 96),(R (R (R Z2694 u114 114) u120 120) u124 124),Z3946⟩,⟨Z907,Z1789,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4034⟩⟩,⟨⟨Z161,(R u71 Z1148 71),(R u121 (R u106 Z2098 106) 121),Z3632⟩,⟨(R u106 Z463 106),(R Z1373 u123 123),Z2399,Z3876⟩,⟨(R u7 Z706 7),(R u96 Z1562 96),(R u50 Z2754 50),(R Z3973 u124 124)⟩,⟨Z947,Z1854,Z3341,Z4058⟩⟩,⟨⟨(R u70 Z278 70),(R Z1212 u120 120),(R u44 Z2175 44),Z3719⟩,⟨Z510,Z1404,(R u57 (R u50 Z2490 50) 57),Z3903⟩,⟨(R u1 Z798 1),(R u1 Z1653 1),Z2807,Z3991⟩,⟨Z999,(R u6 Z1915 6),Z3408,Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4129 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1060 6),(R u7 Z1974 7),Z3524⟩,⟨(R u71 (R u70 Z342 70) 71),Z1274,Z2280,Z3789⟩,⟨Z596,(R Z1480 u125 125),(R (R Z2619 u52 52) u59 59),(R Z3931 u120 120)⟩,⟨Z872,Z1763,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4018⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4160 u126 126),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1103 70),Z2038,Z3591⟩,⟨(R u65 Z411 65),Z1322,(R (R Z2355 u42 42) u48 48),Z3854⟩,⟨(R u6 Z651 6),(R u96 Z1518 96),Z2713,Z3950⟩,⟨Z921,Z1799,Z3318,Z4042⟩⟩,⟨⟨Z189,(R u71 Z1155 71),(R u121 Z2106 121),Z3644⟩,⟨Z478,Z1378,(R u112 Z2410 112),Z3880⟩,⟨(R u71 Z726 71),Z1571,(R u50 Z2760 50),(R Z3977 u127 127)⟩,⟨Z952,Z1881,Z3375,(R Z4062 u127 127)⟩⟩,⟨⟨(R u7 Z286 7),(R u57 Z1226 57),(R Z2196 u59 59),Z3735⟩,⟨Z519,(R u96 Z1412 96),(R u57 Z2499 57),Z3907⟩,⟨(R u65 Z821 65),(R u65 Z1673 65),Z2814,Z3998⟩,⟨Z1004,(R u6 Z1925 6),Z3425,(R Z4086 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1071 6),(R u71 Z1991 71),Z3550⟩,⟨Z368,(R Z1291 u58 58),(R Z2297 u61 61),Z3823⟩,⟨Z609,Z1488,Z2630,(R Z3935 u126 126)⟩,⟨(R Z894 u114 114),Z1774,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4164 u120 120) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1118 7),(R Z2060 u120 120),Z3599⟩,⟨Z427,(R Z1345 u59 59),(R u106 Z2360 106),Z3861⟩,⟨(R u70 Z667 70),Z1547,Z2730,Z3960⟩,⟨Z929,(R u44 Z1810 44),Z3322,(R Z4046 u126 126)⟩⟩,⟨⟨(R u6 Z257 6),Z1170,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3663⟩,⟨Z496,Z1385,Z2419,Z3884⟩,⟨(R u71 Z732 71),(R u128 (R u96 Z1626 96) 128),Z2767,Z3981⟩,⟨(R Z974 u52 52),Z1889,Z3382,Z4068⟩⟩,⟨⟨(R u71 Z302 71),(R u121 Z1249 121),(R (R Z2219 u108 108) u123 123),Z3749⟩,⟨Z527,Z1428,(R u121 Z2529 121),Z3911⟩,⟨(R u65 Z832 65),Z1693,Z2824,Z4006⟩,⟨Z1032,(R u70 Z1941 70),Z3486,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4139 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1086 70),(R u71 Z2002 71),Z3568⟩,⟨(R u1 Z383 1),(R Z1295 u58 58),(R Z2323 u125 125),Z3827⟩,⟨Z622,Z1500,(R Z2644 u123 123),Z3942⟩,⟨Z900,Z1780,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4030 u126 126)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1129 7),(R u57 Z2081 57),Z3609⟩,⟨(R u106 Z454 106),Z1365,Z2382,Z3868⟩,⟨(R u7 Z700 7),Z1553,(R Z2750 u125 125),Z3969⟩,⟨Z937,(R Z1849 u108 108),Z3331,Z4051⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1189 u32 32),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3690⟩,⟨Z503,Z1395,(R u128 (R u112 Z2471 112) 128),Z3897⟩,⟨(R u112 (R u96 Z775 96) 112),Z1640,(R (R (R Z2800 u114 114) u120 120) u126 126),Z3985⟩,⟨Z978,(R Z1900 u69 69),Z3388,(R Z4074 u124 124)⟩⟩,⟨⟨(R u71 Z310 71),(R u121 Z1257 121),(R u44 Z2231 44),Z3775⟩,⟨(R Z575 u108 108),(R Z1450 u61 61),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3919⟩,⟨Z847,(R Z1715 u42 42),Z2845,(R Z4010 u124 124)⟩,⟨Z1039,(R u70 Z1950 70),Z3500,(R Z4109 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4126,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1051 u69 69),(R u7 Z1967 7),Z3515⟩,⟨(R u7 (R u6 Z316 6) 7),Z1269,(R (R u44 (R Z2246 u42 42) 44) u48 48),Z3784⟩,⟨Z580,(R Z1477 u125 125),(R (R Z2615 u52 52) u59 59),Z3928⟩,⟨(R u50 Z860 50),Z1746,(R u57 Z2926 57),Z4015⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4157 u127 127),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1097 70),Z2017,Z3575⟩,⟨(R u65 Z405 65),(R Z1319 u122 122),Z2337,Z3835⟩,⟨(R u6 Z641 6),(R u96 Z1510 96),(R (R (R Z2699 u114 114) u120 120) u124 124),Z3947⟩,⟨Z913,Z1794,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4036⟩⟩,⟨⟨Z163,(R u71 Z1150 71),(R u121 (R u106 Z2100 106) 121),Z3633⟩,⟨(R u106 Z466 106),(R Z1374 u123 123),Z2401,Z3877⟩,⟨(R u71 Z717 71),(R u96 Z1563 96),Z2755,(R Z3974 u124 124)⟩,⟨Z949,(R Z1874 u5 5),Z3353,(R Z4059 u120 120)⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1220 57),(R u44 Z2177 44),Z3727⟩,⟨Z512,(R u96 Z1406 96),(R u57 (R u50 Z2493 50) 57),Z3904⟩,⟨(R u1 Z804 1),(R u1 Z1655 1),Z2808,Z3992⟩,⟨Z1001,(R u6 Z1918 6),Z3410,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4130 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1063 6),(R u7 Z1976 7),Z3545⟩,⟨(R u71 (R u70 Z343 70) 71),Z1280,Z2281,Z3801⟩,⟨Z599,Z1481,Z2623,(R Z3932 u120 120)⟩,⟨Z873,Z1768,(R u121 Z2942 121),Z4020⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4161 u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1105,(R u112 Z2039 112),Z3593⟩,⟨Z417,Z1328,(R u112 (R u106 Z2356 106) 112),Z3858⟩,⟨(R u6 Z653 6),(R u96 Z1519 96),(R Z2721 u61 61),Z3951⟩,⟨Z924,Z1800,Z3319,Z4043⟩⟩,⟨⟨Z190,(R u71 Z1156 71),(R u121 Z2107 121),Z3645⟩,⟨Z480,Z1379,(R u112 Z2412 112),Z3881⟩,⟨(R u71 Z727 71),Z1572,(R u50 Z2764 50),(R Z3978 u127 127)⟩,⟨Z962,Z1883,Z3376,Z4063⟩⟩,⟨⟨(R u7 Z287 7),(R u57 Z1229 57),Z2211,Z3742⟩,⟨Z521,(R u96 Z1413 96),(R u57 Z2505 57),Z3908⟩,⟨(R u65 Z824 65),(R u65 Z1676 65),Z2815,Z4003⟩,⟨(R Z1025 u5 5),(R u70 Z1935 70),Z3441,(R Z4087 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4136 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1074 6),(R u71 Z1997 71),Z3551⟩,⟨(R u1 Z373 1),(R Z1292 u58 58),(R Z2299 u61 61),Z3824⟩,⟨Z612,Z1490,Z2639,(R Z3936 u126 126)⟩,⟨(R Z895 u114 114),Z1775,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4027⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4165 u124 124) u126 126),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1120 7),(R u57 Z2076 57),Z3602⟩,⟨Z433,(R Z1346 u59 59),(R u106 Z2362 106),Z3862⟩,⟨(R u70 Z679 70),Z1549,Z2742,Z3962⟩,⟨Z931,Z1812,Z3325,(R Z4047 u127 127)⟩⟩,⟨⟨(R u6 Z261 6),Z1176,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3668⟩,⟨Z499,Z1389,Z2421,Z3886⟩,⟨Z735,(R u128 (R u96 Z1628 96) 128),Z2768,Z3982⟩,⟨(R Z975 u52 52),Z1890,Z3384,Z4071⟩⟩,⟨⟨(R u71 Z303 71),(R u121 Z1251 121),(R (R Z2220 u108 108) u123 123),Z3756⟩,⟨(R u44 Z537 44),Z1430,(R u121 Z2531 121),Z3912⟩,⟨(R u65 Z835 65),(R u50 Z1696 50),Z2829,(R Z4007 u120 120)⟩,⟨Z1034,(R u70 Z1944 70),Z3488,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4153,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1089 70),(R u71 Z2003 71),Z3569⟩,⟨(R u1 Z386 1),Z1303,(R Z2325 u125 125),Z3828⟩,⟨Z625,(R Z1502 u32 32),(R Z2645 u123 123),Z3943⟩,⟨Z902,Z1783,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4031 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1130 7),(R u57 Z2083 57),Z3610⟩,⟨(R u106 Z457 106),(R Z1370 u123 123),Z2394,Z3873⟩,⟨(R u7 Z701 7),(R Z1555 u32 32),(R Z2751 u125 125),Z3970⟩,⟨Z939,(R Z1850 u108 108),Z3333,Z4053⟩⟩,⟨⟨(R u70 Z272 70),(R u96 Z1191 96),Z2170,Z3696⟩,⟨Z504,(R Z1400 u32 32),(R u128 (R u112 Z2475 112) 128),Z3900⟩,⟨(R u96 Z777 96),(R u1 Z1644 1),(R (R (R Z2801 u114 114) u120 120) u126 126),Z3986⟩,⟨Z984,Z1905,Z3390,(R Z4075 u126 126)⟩⟩,⟨⟨(R u71 Z311 71),(R u121 Z1258 121),(R u44 Z2232 44),Z3776⟩,⟨(R Z576 u108 108),(R Z1451 u61 61),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3920⟩,⟨(R u50 Z849 50),(R u106 Z1721 106),(R (R Z2880 u52 52) u64 64),(R Z4011 u126 126)⟩,⟨Z1041,(R u70 Z1951 70),Z3501,(R Z4110 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4127,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1053 u69 69),(R u7 Z1968 7),Z3517⟩,⟨(R u7 (R u6 Z318 6) 7),Z1270,(R (R u44 (R Z2249 u42 42) 44) u48 48),Z3786⟩,⟨Z587,(R Z1478 u125 125),(R (R Z2616 u52 52) u59 59),Z3929⟩,⟨(R u50 Z863 50),Z1754,(R u57 Z2927 57),Z4016⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4158 u120 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1100 70),Z2023,Z3581⟩,⟨(R u65 Z408 65),(R Z1320 u122 122),Z2339,Z3837⟩,⟨(R u6 Z642 6),Z1512,Z2700,Z3948⟩,⟨Z916,Z1795,(R (R Z3236 u59 59) u64 64),Z4038⟩⟩,⟨⟨Z187,(R u71 Z1152 71),(R u121 Z2102 121),Z3635⟩,⟨Z474,Z1375,(R Z2404 u48 48),Z3878⟩,⟨(R u71 Z720 71),(R u96 Z1565 96),Z2756,(R Z3975 u126 126)⟩,⟨Z950,(R Z1875 u5 5),Z3372,(R Z4060 u124 124)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1223 57),Z2181,Z3732⟩,⟨Z513,(R u96 Z1407 96),(R u57 (R u50 Z2496 50) 57),Z3905⟩,⟨(R u1 Z808 1),(R u1 Z1658 1),Z2811,Z3995⟩,⟨Z1002,(R u6 Z1920 6),Z3415,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4131 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1065 6),(R u7 Z1977 7),Z3546⟩,⟨(R u71 (R u70 Z344 70) 71),Z1281,Z2283,Z3803⟩,⟨(R Z601 u5 5),Z1486,Z2626,(R Z3933 u124 124)⟩,⟨Z876,Z1769,(R u121 Z2943 121),Z4022⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4162 u120 120) u124 124),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1110,(R u112 Z2042 112),Z3596⟩,⟨Z421,Z1339,(R u112 Z2357 112),Z3859⟩,⟨(R u70 Z661 70),Z1534,(R Z2722 u61 61),Z3955⟩,⟨Z926,(R u44 Z1801 44),Z3320,(R Z4044 u120 120)⟩⟩,⟨⟨(R u6 Z255 6),Z1158,(R u121 Z2109 121),Z3656⟩,⟨Z484,Z1383,(R u112 Z2413 112),Z3882⟩,⟨(R u71 Z729 71),(R u128 (R u96 Z1617 96) 128),(R u50 Z2765 50),Z3979⟩,⟨Z963,Z1884,Z3378,Z4065⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z1231 57),Z2214,Z3743⟩,⟨Z522,Z1415,(R u121 Z2525 121),Z3909⟩,⟨(R u65 Z826 65),(R u65 Z1679 65),Z2817,Z4004⟩,⟨(R Z1027 u5 5),(R u70 Z1938 70),Z3443,(R Z4088 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4137 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1076 6),(R u71 Z1999 71),Z3564⟩,⟨(R u1 Z377 1),(R Z1293 u58 58),(R Z2301 u61 61),Z3825⟩,⟨Z616,Z1491,(R Z2641 u123 123),(R Z3937 u127 127)⟩,⟨(R Z896 u114 114),Z1777,Z3178,(R Z4028 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4166 u124 124) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1124 7),(R u57 Z2078 57),Z3603⟩,⟨(R Z443 u42 42),(R Z1348 u59 59),(R u112 (R u106 Z2366 106) 112),Z3864⟩,⟨Z686,Z1550,(R Z2747 u125 125),Z3967⟩,⟨Z933,(R Z1822 u52 52),Z3327,Z4048⟩⟩,⟨⟨(R u6 Z262 6),(R Z1184 u32 32),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3670⟩,⟨Z500,Z1390,(R Z2434 u127 127),Z3895⟩,⟨(R u96 Z771 96),(R u128 (R u96 Z1629 96) 128),(R u50 Z2770 50),Z3983⟩,⟨(R Z976 u52 52),Z1892,Z3385,Z4072⟩⟩,⟨⟨(R u71 Z308 71),(R u121 Z1252 121),(R (R Z2221 u108 108) u123 123),Z3757⟩,⟨(R u44 Z543 44),Z1433,(R u121 Z2532 121),Z3915⟩,⟨Z840,(R u50 Z1699 50),Z2832,(R Z4008 u120 120)⟩,⟨Z1035,(R u70 Z1947 70),Z3489,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4154 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1091 70),(R u71 Z2004 71),Z3570⟩,⟨Z391,Z1306,(R Z2327 u125 125),Z3829⟩,⟨(R Z627 u69 69),(R Z1505 u32 32),(R Z2646 u123 123),Z3944⟩,⟨Z903,Z1784,Z3231,Z4032⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1139 71),(R u121 (R u106 Z2093 106) 121),Z3613⟩,⟨Z459,(R Z1371 u123 123),Z2396,Z3874⟩,⟨(R u7 Z703 7),(R Z1558 u32 32),(R Z2752 u125 125),(R Z3971 u120 120)⟩,⟨Z942,(R Z1851 u108 108),Z3335,Z4054⟩⟩,⟨⟨(R u70 Z273 70),(R u96 Z1194 96),(R u44 Z2171 44),Z3716⟩,⟨Z506,(R u96 Z1402 96),(R u112 (R Z2483 u108 108) 112),Z3901⟩,⟨(R u112 (R u96 Z784 96) 112),(R u1 Z1647 1),(R (R (R Z2805 u114 114) u120 120) u126 126),Z3987⟩,⟨Z993,(R u6 Z1912 6),Z3403,(R Z4076 u127 127)⟩⟩,⟨⟨(R u71 Z313 71),(R u121 Z1260 121),(R u44 Z2233 44),Z3778⟩,⟨(R Z577 u108 108),(R Z1453 u61 61),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3921⟩,⟨(R u50 Z854 50),(R u106 Z1724 106),(R (R Z2881 u52 52) u64 64),(R Z4012 u126 126)⟩,⟨Z1043,Z1952,Z3505,(R Z4111 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
