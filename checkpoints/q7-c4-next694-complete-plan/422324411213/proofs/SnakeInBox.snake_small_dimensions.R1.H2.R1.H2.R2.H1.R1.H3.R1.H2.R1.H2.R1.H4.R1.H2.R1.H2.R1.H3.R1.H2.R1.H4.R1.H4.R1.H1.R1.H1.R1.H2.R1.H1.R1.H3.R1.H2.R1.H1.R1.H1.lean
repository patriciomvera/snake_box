import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2439571 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375401) (lf 286739) (lf 286739)) (lf 10994520702001000833058) (lf 35738356211759) (lf 1802400)) (node (node (lf 118207768879251) (lf 3342685) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446953) (lf 5167980613) (lf 13355938164155175485482)) (node (node (lf 14832378013) (lf 139648178307096) (lf 14832378013) (lf 14832378013)) (lf 11437233557518980268054) (lf 129207314800843) (lf 140203773485287)) (node (node (lf 94569275629730) (lf 131954818023496) (lf 94569275629730) (lf 94569275629730)) (lf 34638576115739) (lf 14698569923) (lf 139104664395965))) (node (node (node (lf 147339658756124) (lf 3391797) (lf 147339658756124) (lf 147339658756124)) (lf 3020251173) (lf 106115691372719) (lf 15772442819)) (node (node (lf 3825410069) (lf 3457387) (lf 3825410069) (lf 3825410069)) (lf 1080969475564880044) (lf 118210990497987) (lf 7315742765)) (node (node (lf 10805829783) (lf 102266661453876) (lf 10805829783) (lf 10805829783)) (lf 66524279136309) (lf 15906480331) (lf 1657386792662171696)) (node (node (lf 127004935774371) (lf 138552827412566) (lf 127004935774371) (lf 127004935774371)) (lf 855787295844155546) (lf 118211594469526) (lf 2089150))) (node (node (node (lf 5570224147) (lf 3195197) (lf 5570224147) (lf 5570224147)) (lf 12684992677) (lf 1581121) (lf 1612349146650951718)) (node (node (lf 50031738724379) (lf 3408249) (lf 50031738724379) (lf 50031738724379)) (lf 12148170899) (lf 40136939708425) (lf 139104396091597)) (node (node (lf 12953329817) (lf 117659958689846) (lf 12953329817) (lf 12953329817)) (lf 66524279021593) (lf 7449731143) (lf 1085497268139327664)) (node (node (lf 10920724719606218145828) (lf 138554572243056) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 68723839311917) (lf 12765570287405265141786) (lf 3211529))) (node (node (node (lf 1243008891927830546) (lf 3342663) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 11879702695) (lf 869298094524989600) (lf 128108608430249)) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (lf 99517816152213) (lf 1044949476249747592) (lf 61030076833871)) (node (node (lf 12013854883) (lf 138550948364346) (lf 12013854883) (lf 12013854883)) (lf 101716973658265) (lf 132505178595529) (lf 2039929)) (node (lf 128104984289445) (lf 106115557138589) (lf 16980353243) (lf 3277077)))) (node (node (node (node (lf 1597587) (lf 3522857) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 69823350956063) (lf 1859683)) (node (node (lf 100615985488019) (lf 3391845) (lf 100615985488019) (lf 100615985488019)) (lf 97318524526761) (lf 13423386818) (lf 129207851638955)) (node (node (lf 8117414157133615939732) (lf 105564391079976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015777091751) (lf 1053962173263995074) (lf 140203773485231)) (node (node (lf 1368103) (lf 1785946) (lf 1368103) (lf 1368103)) (lf 11584825526706189451290) (lf 6376054867) (lf 139104597278908))) (node (node (node (lf 13691617436) (lf 3359031) (lf 13691617436) (lf 13691617436)) (lf 4094042157) (lf 140200686117023) (lf 195720318304324)) (node (node (lf 88520954929289) (lf 3342703) (lf 88520954929289) (lf 88520954929289)) (lf 3959857203) (lf 127008023060679) (lf 7584194637)) (node (node (lf 12819095703) (lf 117659824472116) (lf 12819095703) (lf 12819095703)) (lf 31339772715033) (lf 14832738501) (lf 132507192107241)) (node (node (lf 100617059360931) (lf 136354072559706) (lf 100617059360931) (lf 100617059360931)) (lf 35738222026805) (lf 8120770585) (lf 3187075))) (node (node (node (lf 12013707411) (lf 3309887) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 11806208975238779502624) (lf 128108608413863)) (node (node (lf 10404368998033204142098) (lf 3539321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824099) (lf 4899512329) (lf 1080994218401956012)) (node (node (lf 3422855203) (lf 131953610063926) (lf 3422855203) (lf 3422855203)) (lf 101717107974313) (lf 16040730831) (lf 203416228479026)) (node (node (lf 10920724719606218129416) (lf 139654889193596) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 95507501207548606221221916) (lf 120410684874907) (lf 3244301))) (node (node (node (lf 99516339658901) (lf 3342667) (lf 99516339658901) (lf 99516339658901)) (lf 12819226795) (lf 5570617411) (lf 136904835670185)) (node (node (lf 6241361947) (lf 98966247473176) (lf 6241361947) (lf 6241361947)) (lf 134702322458773) (lf 58829979623499) (lf 69826438291535)) (node (node (lf 29139809902627) (lf 117660629778496) (lf 29139809902627) (lf 29139809902627)) (lf 136902151184553) (lf 16174948557) (lf 136905574121656)) (node (lf 101716705222793) (lf 139100905971885) (lf 16980353229) (lf 3178785)))) (node (node (node (node (lf 145138219417609) (lf 3260715) (lf 145138219417609) (lf 145138219417609)) (lf 102816082649251) (lf 69823216672815) (lf 811043)) (node (node (lf 819742003801809042) (lf 3359079) (lf 819742003801809042) (lf 819742003801809042)) (lf 132503030849705) (lf 56629748359235) (lf 1062978719843958954)) (node (node (lf 6375612447) (lf 119858042454056) (lf 6375612447) (lf 6375612447)) (lf 855785096552530070) (lf 5436448837) (lf 9372026984762366017710)) (node (node (lf 56628540153895) (lf 2031736) (lf 56628540153895) (lf 56628540153895)) (lf 103916399648939) (lf 52232641470535) (lf 69826438225983))) (node (node (node (lf 1695903) (lf 3522871) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 140200551866543) (lf 195720318058532)) (node (node (lf 6789122479188201341064) (lf 3457393) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405347) (lf 127008023109831) (lf 8389501005)) (node (node (lf 35736342732825) (lf 131953475846196) (lf 35736342732825) (lf 35736342732825)) (lf 35737953542169) (lf 1695823) (lf 132507057856721)) (node (node (lf 819750800968704162) (lf 136354877866086) (lf 819750800968704162) (lf 819750800968704162)) (lf 33539064504365) (lf 52233044189259) (lf 3293443))) (node (node (node (lf 14161207443) (lf 3440961) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 106115691323553) (lf 1044962122311188646)) (node (node (lf 120407060603027) (lf 3391869) (lf 120407060603027) (lf 120407060603027)) (lf 31339638579237) (lf 114912455614601) (lf 62129856929895)) (node (node (lf 3422904355) (lf 105565599039546) (lf 3422904355) (lf 3422904355)) (lf 106115288719513) (lf 1071971074416656582) (lf 1859795)) (node (lf 128104447402149) (lf 106115557187741) (lf 990912328639266970) (lf 3162383))) (node (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 13624729795) (lf 1117020816129196200)) (node (node (lf 6241361941) (lf 1245208) (lf 6241361941) (lf 6241361941)) (lf 9002839869819446395028) (lf 12175328513094859710530) (lf 140203907735787)) (node (node (lf 3020234789) (lf 131954281152576) (lf 3020234789) (lf 3020234789)) (lf 9150418326558640242840) (lf 6107619411) (lf 2072701)) (node (lf 8560118009301034123428) (lf 9298023808194401697948) (lf 69825364451407) (lf 3522851)))) (node (node (node (node (lf 13423018121) (lf 3244337) (lf 13423018121) (lf 13423018121)) (lf 837765199746654370) (lf 106115691405495) (lf 7181459523)) (node (node (lf 1253401) (lf 3539303) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 56630687948871) (lf 68727060930667)) (node (node (lf 4228112407) (lf 136350717116456) (lf 4228112407) (lf 4228112407)) (lf 1515577) (lf 7315628109) (lf 9372022478413690945710)) (node (node (lf 10847144907794660253730) (lf 126458199326806) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 105015911211163) (lf 14430126278) (lf 1720444884026638398))) (node (node (node (lf 1543675923) (lf 3391803) (lf 1543675923) (lf 1543675923)) (lf 15906218155) (lf 7084410014100092207262) (lf 61029808136231)) (node (node (lf 828750302635278472) (lf 3424627) (lf 828750302635278472) (lf 828750302635278472)) (lf 92484965266054652776169490) (lf 1035945575865450695) (lf 132507057873101)) (node (node (lf 12953329823) (lf 102266795671606) (lf 12953329823) (lf 12953329823)) (lf 66524279119897) (lf 5302214727) (lf 1085498367919587504)) (node (node (lf 1384489) (lf 136355146301546) (lf 1384489) (lf 1384489)) (lf 68723570860061) (lf 52232909905947) (lf 3449251))) (node (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 869299194305118384) (lf 132506789404873)) (node (node (lf 120409073901723) (lf 3539325) (lf 120409073901723) (lf 120409073901723)) (lf 11363464596172608782356) (lf 1044949476249747652) (lf 62129856897071)) (node (node (lf 11476967587) (lf 126456320278586) (lf 11476967587) (lf 11476967587)) (lf 136901614297241) (lf 1513254010252525640) (lf 16980582645)) (node (lf 101716168335497) (lf 139100906021045) (lf 68725718605853) (lf 3293455))) (node (node (node (lf 47832447049751) (lf 3391835) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446959) (lf 15235375299) (lf 61030076801067)) (node (node (lf 12684861595) (lf 128653061865496) (lf 12684861595) (lf 12684861595)) (lf 34638441930791) (lf 129206375243971) (lf 132507192058063)) (node (node (lf 95119098552483) (lf 1638472) (lf 95119098552483) (lf 95119098552483)) (lf 34638710399019) (lf 6107586579) (lf 208915598639164)) (node (lf 8560118009301034107016) (lf 35738356244535) (lf 12913148743045081579550) (lf 3309861))))) (node (node (node (node (node (lf 548883) (lf 3408169) (lf 548883) (lf 548883)) (lf 10994736874783114616866) (lf 35738356211743) (lf 14765654176)) (node (node (lf 100615985504407) (lf 3318163) (lf 100615985504407) (lf 100615985504407)) (lf 11215908654132681343016) (lf 1459208065542299714) (lf 131407546245323)) (node (node (lf 12684861589) (lf 98967321215016) (lf 12684861589) (lf 12684861589)) (lf 11437260579666835849238) (lf 129207314768067) (lf 131407411994831)) (node (node (lf 98967322140834) (lf 136352864600136) (lf 98967322140834) (lf 98967322140834)) (lf 11584834534455804051498) (lf 14698569875) (lf 139104127525053))) (node (node (node (lf 1417373) (lf 3424565) (lf 1417373) (lf 1417373)) (lf 4094009387) (lf 106115691372703) (lf 15772442787)) (node (node (lf 88520954929301) (lf 3342701) (lf 88520954929301) (lf 88520954929301)) (lf 1080969475564880040) (lf 127007083520195) (lf 68726792478797)) (node (node (lf 12819112095) (lf 105565196386356) (lf 12819112095) (lf 12819112095)) (lf 35737953558569) (lf 14027432133) (lf 13577312605488510795824)) (node (node (lf 100617059377319) (lf 139652339056726) (lf 100617059377319) (lf 100617059377319)) (lf 846779546229620890) (lf 8120885321) (lf 17114710206))) (node (node (node (lf 5570256915) (lf 3277117) (lf 5570256915) (lf 5570256915)) (lf 15906218149) (lf 35738356260913) (lf 128108608643271)) (node (node (lf 50031738740763) (lf 3424633) (lf 50031738740763) (lf 50031738740763)) (lf 12550856883) (lf 5436416071) (lf 139104396091565)) (node (node (lf 864779649745649816) (lf 119858981978166) (lf 864779649745649816) (lf 864779649745649816)) (lf 94298575369917379513745432) (lf 7449862223) (lf 811091)) (node (node (lf 10920688686960707141640) (lf 139654083887216) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 68723839311901) (lf 121510733439179) (lf 3227913))) (node (node (node (lf 86321931657363) (lf 3457353) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 4765294659) (lf 136905372803273)) (node (node (lf 2214830107) (lf 3473791) (lf 2214830107) (lf 2214830107)) (lf 103916265447589) (lf 1044949476249731208) (lf 61030076833839)) (node (node (lf 15235080355) (lf 139650460008506) (lf 15235080355) (lf 15235080355)) (lf 136901614280873) (lf 16174948559) (lf 25233924152)) (node (lf 101716168319113) (lf 139101174472885) (lf 14832853149) (lf 3227927)))) (node (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 69823216705591) (lf 843875)) (node (node (lf 118208171532435) (lf 3424613) (lf 118208171532435) (lf 118208171532435)) (lf 106114751783085) (lf 13691822274) (lf 1071986469458690250)) (node (node (lf 1302559) (lf 109962437656616) (lf 1302559) (lf 1302559)) (lf 105015777091735) (lf 5167996997) (lf 140203773452495)) (node (node (lf 30239321546787) (lf 1884262) (lf 30239321546787) (lf 30239321546787)) (lf 11584834533905444192282) (lf 5839151175) (lf 139104060407996))) (node (node (node (lf 385055) (lf 3408183) (lf 385055) (lf 385055)) (lf 7315267629) (lf 105015911309487) (lf 195720318304292)) (node (node (lf 101715631349911) (lf 3375473) (lf 101715631349911) (lf 101715631349911)) (lf 3557187619) (lf 118211393151171) (lf 7584194605)) (node (node (lf 855771900802187414) (lf 119858847760436) (lf 855771900802187414) (lf 855771900802187414)) (lf 66524279136297) (lf 15906480325) (lf 132507192107217)) (node (node (lf 127005338427555) (lf 138553095848026) (lf 127005338427555) (lf 127005338427555)) (lf 35738222026797) (lf 189121771929624) (lf 3195139))) (node (node (node (lf 14161191059) (lf 3350935) (lf 14161191059) (lf 14161191059)) (lf 3288719403) (lf 11806208975238511067168) (lf 131407143526599)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (lf 12550824083) (lf 12101424440460528091144) (lf 1135037413930401964)) (node (node (lf 2886000675) (lf 136351656640566) (lf 2886000675) (lf 2886000675)) (lf 101717107974297) (lf 13893198023) (lf 2007267)) (node (lf 97318121824421) (lf 95509714830349899919622172) (lf 120960977617098) (lf 3260685))) (node (node (node (lf 85772108734610) (lf 3178833) (lf 85772108734610) (lf 85772108734610)) (lf 16040452267) (lf 13356277955) (lf 1117024664621465800)) (node (node (lf 4093911069) (lf 100065759117336) (lf 4093911069) (lf 4093911069)) (lf 6936804533563976614036) (lf 58829979639883) (lf 69826438291503)) (node (node (lf 2751766563) (lf 119859653066816) (lf 2751766563) (lf 2751766563)) (lf 136902151184537) (lf 16174948553) (lf 16712106168)) (node (lf 128105521225897) (lf 139100905971869) (lf 16980353181) (lf 3277089)))) (node (node (node (node (lf 145140366901257) (lf 3309867) (lf 145140366901257) (lf 145140366901257)) (lf 129204361715875) (lf 69823216672799) (lf 7181492323)) (node (node (lf 963857191877664914) (lf 3408231) (lf 963857191877664914) (lf 963857191877664914)) (lf 132504104607919) (lf 56630151028807) (lf 1071985919098699946)) (node (node (lf 2080595991) (lf 126455112319016) (lf 2080595991) (lf 2080595991)) (lf 828762948696850582) (lf 6241787981) (lf 8855513644349823500462)) (node (node (lf 56628540137507) (lf 2064508) (lf 56628540137507) (lf 56628540137507)) (lf 103916399648923) (lf 52232641470487) (lf 210015244632158))) (node (node (node (lf 1695919) (lf 3178809) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 140200551866527) (lf 1892455)) (node (node (lf 720660063086346376) (lf 3482023) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691405331) (lf 963883583378350274) (lf 8389500973)) (node (node (lf 1297054836638056472) (lf 136351522422836) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 66524816023605) (lf 5436465223) (lf 132507057856689)) (node (node (lf 1035923583082487970) (lf 138553901154406) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 33539064504349) (lf 52233044189211) (lf 3326211))) (node (node (node (lf 12013756563) (lf 3522881) (lf 12013756563) (lf 12013756563)) (lf 3154468903) (lf 106115557171361) (lf 1071984270166769830)) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (lf 33538661834789) (lf 128107132035269) (lf 69826572574827)) (node (node (lf 6644129827) (lf 109963645616186) (lf 6644129827) (lf 6644129827)) (lf 136902151184567) (lf 1712209) (lf 1859763)) (node (lf 101716705222823) (lf 139101174472891) (lf 120410617757850) (lf 3211535))) (node (node (node (lf 30238650343447) (lf 3424599) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 14161600707) (lf 1117024664621220008)) (node (node (lf 6241624093) (lf 117657945423896) (lf 6241624093) (lf 6241624093)) (lf 9002857884217955877012) (lf 120410416455883) (lf 132507192090831)) (node (node (lf 3557105701) (lf 136352327729216) (lf 3557105701) (lf 3557105701)) (lf 9150449853405433495704) (lf 5839151171) (lf 68726792364093)) (node (lf 8560081976655523119240) (lf 9298010295745849426076) (lf 69825364451359) (lf 3178789)))) (node (node (node (node (lf 13423149193) (lf 3309873) (lf 13423149193) (lf 13423149193)) (lf 1053937981860438178) (lf 106115691405487) (lf 15772475619)) (node (node (lf 18143619768341) (lf 3359083) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607913) (lf 12027664488512367419458) (lf 62129722712109)) (node (node (lf 6375596055) (lf 138549740404776) (lf 6375596055) (lf 6375596055)) (lf 35737953558581) (lf 14027432139) (lf 1974385)) (node (node (lf 10847144912193109418018) (lf 128657222615126) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 102816351084699) (lf 14430126230) (lf 1720444884026638398))) (node (node (node (lf 1812111379) (lf 3440955) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 9371810785588751483038) (lf 1612349146651181126)) (node (node (lf 828750302635262088) (lf 3473779) (lf 828750302635262088) (lf 828750302635262088)) (lf 12282405043) (lf 1035945575865442498) (lf 132507057873069)) (node (node (lf 106113677893785) (lf 105565330604086) (lf 106113677893785) (lf 106113677893785)) (lf 35737953443865) (lf 6375989323) (lf 8892402629997261095088)) (node (node (lf 26940786663461) (lf 138554169589866) (lf 26940786663461) (lf 26940786663461)) (lf 35738221977645) (lf 12765570287955625001034) (lf 3482023))) (node (node (node (lf 29138736029715) (lf 3227973) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 869299194305118368) (lf 132506789404841)) (node (node (lf 120409073868947) (lf 3359103) (lf 120409073868947) (lf 120409073868947)) (lf 11363446580124630417428) (lf 936859236700815496) (lf 69826572574799)) (node (node (lf 12013838499) (lf 128655343566906) (lf 12013838499) (lf 12013838499)) (lf 106115288703145) (lf 114912858317001) (lf 16712114357)) (node (lf 128105521160359) (lf 139100906021037) (lf 1567303803656044572) (lf 3326223))) (node (node (node (lf 10256777031044749778962) (lf 3440987) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35737416605737) (lf 8338874188302428700867) (lf 13355938164705535475786)) (node (node (lf 14832345243) (lf 131951596797976) (lf 14832345243) (lf 14832345243)) (lf 30239992635415) (lf 129207314784459) (lf 132507192058031)) (node (node (lf 99517145063587) (lf 117661166649416) (lf 99517145063587) (lf 99517145063587)) (lf 34638710399003) (lf 14698602707) (lf 1711436585126035516)) (node (lf 1400875) (lf 35738356244527) (lf 14832771233) (lf 3211559))))) (node (node (node (node (node (lf 141841429446674) (lf 3424553) (lf 141841429446674) (lf 141841429446674)) (lf 96218878664867) (lf 69823350956087) (lf 1704096)) (node (node (lf 118208171548823) (lf 3342687) (lf 118208171548823) (lf 118208171548823)) (lf 11216124826914795126824) (lf 112713432342723) (lf 131407546245291)) (node (node (lf 14832345237) (lf 100066832859176) (lf 14832345237) (lf 14832345237)) (lf 11437260579116744491030) (lf 981897982156300482) (lf 131407411994799)) (node (node (lf 98967590576290) (lf 138551887888456) (lf 98967590576290) (lf 98967590576290)) (lf 11584834534455804051482) (lf 981902380672499858) (lf 139104597410012))) (node (node (node (lf 1679517) (lf 3473717) (lf 1679517) (lf 1679517)) (lf 7315234859) (lf 140200686117047) (lf 1053968771877191842)) (node (node (lf 84122774184073) (lf 3285391) (lf 84122774184073) (lf 84122774184073)) (lf 1466419) (lf 118211393167559) (lf 68726792478765)) (node (node (lf 10671579287) (lf 109963242962996) (lf 10671579287) (lf 10671579287)) (lf 35737953558553) (lf 14832771277) (lf 1657386792661942320)) (node (node (lf 127005338443943) (lf 128657491050586) (lf 127005338443943) (lf 127005338443943)) (lf 855786745484361882) (lf 5839069209) (lf 17114710206))) (node (node (node (lf 10134659219) (lf 3162431) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 11806208975238779568176) (lf 131407277777095)) (node (node (lf 50031738707987) (lf 3449251) (lf 50031738707987) (lf 50031738707987)) (lf 12282388643) (lf 5436416069) (lf 1135039063399416012)) (node (node (lf 2617548835) (lf 126456051843126) (lf 2617548835) (lf 2617548835)) (lf 94300641436780481776779288) (lf 14027448523) (lf 811059)) (node (node (lf 10920724715757726105608) (lf 138555109113976) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 68723570810925) (lf 121510733439131) (lf 3178765))) (node (node (node (lf 99516071190675) (lf 3162443) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 5033730115) (lf 136905372803241)) (node (node (lf 1946378261) (lf 3539327) (lf 1946378261) (lf 1946378261)) (lf 103915996881045) (lf 1663051) (lf 69826438324303)) (node (node (lf 8338730055520019054755) (lf 109964048269376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 136901614280857) (lf 14027432137) (lf 136905641238713)) (node (lf 128105521160357) (lf 139101174472877) (lf 139103053766861) (lf 3195163)))) (node (node (node (node (lf 13020446866) (lf 3195179) (lf 13020446866) (lf 13020446866)) (lf 129204227498147) (lf 69823216705583) (lf 876643)) (node (node (lf 118209782145171) (lf 3457381) (lf 118209782145171) (lf 118209782145171)) (lf 132503030849709) (lf 13691846853) (lf 1071986469458690218)) (node (node (lf 2214846491) (lf 1376296) (lf 2214846491) (lf 2214846491)) (lf 105015642742935) (lf 6241755211) (lf 140203773452463)) (node (node (lf 56627600613411) (lf 1917034) (lf 56627600613411) (lf 56627600613411)) (lf 105016045559979) (lf 6376054855) (lf 1139544861982818492))) (node (node (node (lf 148439304618014) (lf 3424567) (lf 148439304618014) (lf 148439304618014)) (lf 4094009381) (lf 105015911309471) (lf 195719646969892)) (node (node (lf 88520954912905) (lf 3408241) (lf 88520954912905) (lf 88520954912905)) (lf 3557187603) (lf 127007486173379) (lf 68727060930637)) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (lf 66524279136281) (lf 15906611405) (lf 132507192074449)) (node (node (lf 127005875298467) (lf 128658296356966) (lf 127005875298467) (lf 127005875298467)) (lf 35738222026781) (lf 1794139) (lf 3219847))) (node (node (node (lf 10403111059) (lf 3375425) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 11806208974138999439392) (lf 1071984270166999238)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (lf 6863008549520194945170) (lf 128106595147973) (lf 1135039063399170220)) (node (node (lf 3422871587) (lf 138550679928886) (lf 3422871587) (lf 3422871587)) (lf 136901614297269) (lf 16040714443) (lf 2007251)) (node (lf 101716168335525) (lf 106115557187765) (lf 120960977617050) (lf 3293453))) (node (node (node (lf 98966516703378) (lf 3211601) (lf 98966516703378) (lf 98966516703378)) (lf 12819226791) (lf 13624713411) (lf 1117024664621465768)) (node (node (lf 6241394717) (lf 105563317338136) (lf 6241394717) (lf 6241394717)) (lf 9002857885867424759972) (lf 58829979607107) (lf 110620845065368920025317422)) (node (node (lf 3557072931) (lf 126456722931776) (lf 3557072931) (lf 3557072931)) (lf 136901614182553) (lf 1080978823360118984) (lf 136905574121656)) (node (lf 128104984289417) (lf 7084401006900703232156) (lf 1135028616763637916) (lf 3359011)))) (node (node (node (node (lf 110512261243017) (lf 3178801) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 96111964126363120197550110) (lf 6913024067)) (node (node (lf 963870386419859607) (lf 3424615) (lf 963870386419859607) (lf 963870386419859607)) (lf 106114751766697) (lf 56630687899719) (lf 1941613)) (node (node (lf 4228112411) (lf 128654135607336) (lf 4228112411) (lf 4228112411)) (lf 855785096552431766) (lf 6241755205) (lf 9372026984762365821102)) (node (node (lf 56628540203047) (lf 2080894) (lf 56628540203047) (lf 56628540203047)) (lf 103916399583387) (lf 12617996332616565440534) (lf 210015244632126))) (node (node (node (lf 13825851550) (lf 3277113) (lf 13825851550) (lf 13825851550)) (lf 11611234469) (lf 140200551833775) (lf 61029808365607)) (node (node (lf 828750302635278484) (lf 3359091) (lf 828750302635278484) (lf 828750302635278484)) (lf 3959840803) (lf 1035941177416278210) (lf 110016824881924623630434348)) (node (node (lf 106113677910169) (lf 138550545711156) (lf 106113677910169) (lf 106113677910169)) (lf 31339638497305) (lf 6376005711) (lf 132506789224625)) (node (node (lf 1035927981128999074) (lf 139653412798566) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 68723570860085) (lf 51133398278171) (lf 3350935))) (node (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (lf 4228243499) (lf 106115288670369) (lf 1071983720075411622)) (node (node (lf 102815008776339) (lf 3441021) (lf 102815008776339) (lf 102815008776339)) (lf 33538930286629) (lf 128106595131529) (lf 69826572574823)) (node (node (lf 87650737709102135901454371) (lf 1523770) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 101717107875993) (lf 62127843434569) (lf 1728691)) (node (lf 97318121824393) (lf 103916399665325) (lf 1810525) (lf 3244303))) (node (node (node (lf 47832447000599) (lf 3342681) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 15235342531) (lf 1925227)) (node (node (lf 10805813403) (lf 119856968712216) (lf 10805813403) (lf 10805813403)) (lf 9002857885867424645268) (lf 129206509478091) (lf 132507192090799)) (node (node (lf 3557138469) (lf 138551351017536) (lf 3557138469) (lf 3557138469)) (lf 9150449853405299277976) (lf 5839151123) (lf 208915598770268)) (node (lf 8560118005452542083208) (lf 9298023808193998979228) (lf 69825364418639) (lf 3195173)))) (node (node (node (node (lf 368669) (lf 3195187) (lf 368669) (lf 368669)) (lf 1417261) (lf 106115691405471) (lf 15504007363)) (node (node (lf 13745439023113) (lf 3391851) (lf 13745439023113) (lf 13745439023113)) (lf 864788446912544936) (lf 12027736550504854511682) (lf 8389501035)) (node (node (lf 6375858207) (lf 139649252048936) (lf 6375858207) (lf 6375858207)) (lf 31339772813353) (lf 13758980293) (lf 62129856946225)) (node (node (lf 96218610196643) (lf 131955757547606) (lf 96218610196643) (lf 96218610196643)) (lf 855787295844221098) (lf 118211594469526) (lf 2089198))) (node (node (node (lf 5570207763) (lf 3522875) (lf 5570207763) (lf 5570207763)) (lf 12685025453) (lf 9371810785588483047582) (lf 1612349146651181094)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (lf 12550840499) (lf 1646665) (lf 139104127639757)) (node (node (lf 10805813401) (lf 109963377180726) (lf 10805813401) (lf 10805813401)) (lf 66524816023593) (lf 7449731147) (lf 1085498367919390896)) (node (node (lf 31338833174565) (lf 139653681234026) (lf 31338833174565) (lf 31338833174565)) (lf 35738221977629) (lf 12765570287955625000986) (lf 3547567))) (node (node (node (lf 29139004465171) (lf 3211591) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 869299194305052832) (lf 136904835915977)) (node (node (lf 837756402579759250) (lf 3383707) (lf 837756402579759250) (lf 837756402579759250)) (lf 11363464594523139899412) (lf 8560226109437932765320) (lf 69826572574767)) (node (node (lf 15235063971) (lf 131953878499386) (lf 15235063971) (lf 15235063971)) (lf 106115288703129) (lf 14027448525) (lf 16980549813)) (node (lf 128104447402121) (lf 139100906021021) (lf 12839492372788972978204) (lf 3195157))) (node (node (node (lf 87421443301523) (lf 3195229) (lf 87421443301523) (lf 87421443301523)) (lf 62125695672361) (lf 1613893) (lf 13355938164705535475754)) (node (node (lf 10805813397) (lf 136349643374616) (lf 10805813397) (lf 10805813397)) (lf 11437260579666835947558) (lf 120410416439491) (lf 140203907735759)) (node (node (lf 99517413499043) (lf 126457259802696) (lf 99517413499043) (lf 99517413499043)) (lf 33539064487979) (lf 14430134467) (lf 1711436585126035516)) (node (lf 58827831894059) (lf 35738356244511) (lf 1802448) (lf 3227943))))) (node (node (node (node (node (lf 1335443) (lf 3457321) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 69823350956079) (lf 14765654176)) (node (node (lf 118209782161559) (lf 3375461) (lf 118209782161559) (lf 118209782161559)) (lf 11216124835161333678124) (lf 112163609419970) (lf 130307900137643)) (node (node (lf 14832607389) (lf 102265856147496) (lf 14832607389) (lf 14832607389)) (lf 101717107957911) (lf 1053955576194228418) (lf 140203773485263)) (node (node (lf 98967590600869) (lf 1753174) (lf 98967590600869) (lf 98967590600869)) (lf 11584834534455803985946) (lf 1761367) (lf 139104597409980))) (node (node (node (lf 1679533) (lf 3522869) (lf 1679533) (lf 1679533)) (lf 3288703013) (lf 140200686117039) (lf 7315677221)) (node (node (lf 101715094462613) (lf 3309935) (lf 101715094462613) (lf 101715094462613)) (lf 3691421747) (lf 127007486189767) (lf 8389533805)) (node (node (lf 12819095707) (lf 1474612) (lf 12819095707) (lf 12819095707)) (lf 66524816023607) (lf 15906513101) (lf 1657386792527724592)) (node (node (lf 127005875314855) (lf 131956025983066) (lf 127005875314855) (lf 127005875314855)) (lf 1548349) (lf 8120885273) (lf 3162371))) (node (node (node (lf 10403094675) (lf 3277119) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 11806208975238779568160) (lf 131407277777063)) (node (node (lf 10404224882845128286226) (lf 3473785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12282388627) (lf 44535120437257) (lf 1135039063399415980)) (node (node (lf 2885984291) (lf 128655075131446) (lf 2885984291) (lf 2885984291)) (lf 106115288719541) (lf 14027448519) (lf 679987)) (node (node (lf 10920724719606218145800) (lf 139654620758136) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 68723570810909) (lf 121510733373595) (lf 3195149))) (node (node (node (lf 99516339626131) (lf 3195211) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 5033746499) (lf 132506789159081)) (node (node (lf 4093878299) (lf 92369177608216) (lf 4093878299) (lf 4093878299)) (lf 134702859460773) (lf 50033081294923) (lf 69826438324271)) (node (node (lf 1351717) (lf 1572928) (lf 1351717) (lf 1351717)) (lf 106115288604825) (lf 132505178579145) (lf 16712106216)) (node (lf 128104447385737) (lf 139101174472861) (lf 139103053766813) (lf 3277083)))) (node (node (node (node (lf 40134926082057) (lf 3244331) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 69823216705567) (lf 811075)) (node (node (lf 118209782210711) (lf 3539301) (lf 118209782210711) (lf 118209782210711)) (lf 106114751783081) (lf 1630279) (lf 1071986469458493610)) (node (node (lf 4228128799) (lf 117659019165736) (lf 4228128799) (lf 4228128799)) (lf 855785096552530086) (lf 7315497035) (lf 9372026984762366017742)) (node (node (lf 56628003282983) (lf 1966192) (lf 56628003282983) (lf 56628003282983)) (lf 105016045559963) (lf 6376054807) (lf 2089087))) (node (node (node (lf 1433759) (lf 3473719) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 140200551866551) (lf 1603340847549022244)) (node (node (lf 101715631349897) (lf 3441009) (lf 101715631349897) (lf 101715631349897)) (lf 3959873587) (lf 127008023044291) (lf 68727060930605)) (node (node (lf 35736342749209) (lf 128654940913716) (lf 35736342749209) (lf 35736342749209)) (lf 35737953542185) (lf 8707854109071898132676) (lf 132507192074417)) (node (node (lf 127005875364007) (lf 131956831289446) (lf 127005875364007) (lf 127005875364007)) (lf 68723839311931) (lf 52233044189267) (lf 3227907))) (node (node (node (lf 12013723795) (lf 3408193) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 106115691389089) (lf 1071984270166999206)) (node (node (lf 102814874558611) (lf 3375485) (lf 102814874558611) (lf 102814874558611)) (lf 1482805) (lf 128107132035271) (lf 1957999)) (node (node (lf 6644097059) (lf 139650191573046) (lf 6644097059) (lf 6644097059)) (lf 106115288719529) (lf 16040714439) (lf 2007219)) (node (lf 92919941079177) (lf 106115557187757) (lf 120960977551514) (lf 3326221))) (node (node (node (lf 98966516727957) (lf 3342673) (lf 98966516727957) (lf 98966516727957)) (lf 16040452263) (lf 15235326147) (lf 1080992019110232232)) (node (node (lf 4093878293) (lf 109961363914776) (lf 4093878293) (lf 4093878293)) (lf 9002857885867424759956) (lf 12175256455500821782594) (lf 132507192090855)) (node (node (lf 29140078370853) (lf 128655746220096) (lf 29140078370853) (lf 29140078370853)) (lf 7084382990303170461848) (lf 1728595) (lf 16712007864)) (node (lf 6789194545579406164104) (lf 9298023808194401697964) (lf 69825364451415) (lf 3391779)))) (node (node (node (node (lf 11275534473) (lf 3211569) (lf 11275534473) (lf 11275534473)) (lf 129205167022243) (lf 96114251527134608856825886) (lf 6913024035)) (node (node (lf 963870386419851410) (lf 3457383) (lf 963870386419851410) (lf 963870386419851410)) (lf 132503030833321) (lf 56630687883331) (lf 7584194667)) (node (node (lf 6375596059) (lf 131952670539816) (lf 6375596059) (lf 6375596059)) (lf 855784546461073558) (lf 7315497029) (lf 9372026984762097385646)) (node (node (lf 10846928735012546469922) (lf 119861129461846) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 105015911276699) (lf 118211661586583) (lf 210015244501054))) (node (node (node (lf 1204243) (lf 3359035) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 140200551833759) (lf 56631493189671)) (node (node (lf 828746454143238280) (lf 3391859) (lf 828746454143238280) (lf 828746454143238280)) (lf 3959840787) (lf 1035945575462789314) (lf 139104396091627)) (node (node (lf 10805829785) (lf 139650057355316) (lf 10805829785) (lf 10805829785)) (lf 66524279119913) (lf 7449747535) (lf 1085498367919587536)) (node (node (lf 1035927981531652258) (lf 131957099724906) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 68723570860077) (lf 52232909905995) (lf 3416479))) (node (node (node (lf 7748434236364146507923) (lf 3178821) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468971) (lf 7121298999747529801888) (lf 136905372803303)) (node (node (lf 120407194820755) (lf 3473789) (lf 120407194820755) (lf 120407194820755)) (lf 11363464596172608782372) (lf 128107132035209) (lf 62129856897103)) (node (node (lf 11208532131) (lf 117660227125306) (lf 11208532131) (lf 11208532131)) (lf 136901614297257) (lf 62127843418185) (lf 134155586912434)) (node (lf 128104984289447) (lf 103916399665309) (lf 68725718605901) (lf 3260687))) (node (node (node (lf 47832446984211) (lf 3359067) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622121) (lf 14161633475) (lf 61030211084363)) (node (node (lf 10537361557) (lf 126454038577176) (lf 10537361557) (lf 10537361557)) (lf 1499191) (lf 120410282221763) (lf 140203907735783)) (node (node (lf 10773132750418941878306) (lf 139650862661696) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1531963) (lf 6107586627) (lf 208915598770236)) (node (lf 8560118009301034123400) (lf 1564735) (lf 69825364418591) (lf 3227941)))) (node (node (node (node (lf 630829) (lf 3375413) (lf 630829) (lf 630829)) (lf 3288703019) (lf 140200686117051) (lf 15504007331)) (node (node (lf 1677893641) (lf 3441003) (lf 1677893641) (lf 1677893641)) (lf 1080961229026328744) (lf 113812943986883) (lf 7315742797)) (node (node (lf 10805829787) (lf 100067638165556) (lf 10805829787) (lf 10805829787)) (lf 31339772813337) (lf 14832738507) (lf 1657386792662171728)) (node (node (lf 100616656707747) (lf 136353804124246) (lf 100616656707747) (lf 100616656707747)) (lf 855787295844221082) (lf 14430027926) (lf 17114710206))) (node (node (node (lf 1812127763) (lf 3178813) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 9371806279240076607646) (lf 1612345298024710182)) (node (node (lf 50029725442067) (lf 3375481) (lf 50029725442067) (lf 50029725442067)) (lf 12148170915) (lf 44535120453701) (lf 139104127639725)) (node (node (lf 12953329821) (lf 1490998) (lf 12953329821) (lf 12953329821)) (lf 66524816023577) (lf 6375989319) (lf 1085498367650955440)) (node (node (lf 31339370061861) (lf 136355548954736) (lf 31339370061861) (lf 31339370061861)) (lf 68723839311925) (lf 12765570287955624935450) (lf 3383707))) (node (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 869299194036617376) (lf 136904835915945)) (node (node (lf 981871590655615122) (lf 3408255) (lf 981871590655615122) (lf 981871590655615122)) (lf 11363464596172608667668) (lf 1044945627757707400) (lf 69826438324327)) (node (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (lf 136902151184565) (lf 14027448521) (lf 138555110105268)) (node (lf 97318121808009) (lf 106115557138605) (lf 14832853197) (lf 3227925))) (node (node (node (lf 100615582834835) (lf 3277149) (lf 100615582834835) (lf 100615582834835)) (lf 62126769446957) (lf 4899512387) (lf 13355929156955920744490)) (node (node (lf 12684894365) (lf 138548666662936) (lf 12684894365) (lf 12684894365)) (lf 11437260579666835947542) (lf 129206509461699) (lf 140203907735727)) (node (node (lf 99517413531813) (lf 128656283091016) (lf 99517413531813) (lf 99517413531813)) (lf 34638576115755) (lf 14430134419) (lf 139104664527069)) (node (lf 58827831861283) (lf 69823350956091) (lf 14765654176) (lf 3309863))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x272e19083271245 0x272c49d8333123d 0x24124e6c31905da 0xccc49d49cf867a) (w 0x274e0d3865093a3 0x324eac1a10ca1 0x22fa4ebc57d0afe 0x1d243b188b511ba)) (q (w 0x276e3dc88d493b3 0x1f4c01649dd8eea 0x1eac46687d293bf 0x6544f0c005005a) (w 0x13f423d49e38326 0x279e254859893cb 0x1a9c4f4c3bf0eed 0x27b6205879493d7))) (q (q (w 0xe7a4e9c75313a5 0xa24f7c2bd079a 0x18aa4f8c6bf0d7a 0x237441449f382ce) (w 0x1f124fbc8bf13eb 0x27e601087a71196 0x140c34849fb800a 0x1e9c00249fd8c42)) (q (w 0x27fe368863c8f4f 0x84500c7ad0f8d 0xa2502c7d31407 0x1a3434982450a42) (w 0x28261ee89f0940f 0x32505c5e50051 0x27e2506c5830b02 0x1d5a4fcc00502ea)))) (q (q (q (w 0x64417e4a0f8c36 0x284e03a82fe9423 0x18a4446c7bb1119 0x10741cf4a15918e) (w 0x286606d85cc942f 0x225a50dc4330f49 0x287e4178a1d9166 0x278e03c807713c5)) (q (w 0x2224510c8d31181 0x289637e879c9447 0x289e21984310069 0x28a63aa83930b99) (w 0x2002515c5210f09 0x8e40144a2d91ba 0x18343404a2f8a42 0x28ce13880349463))) (q (q (w 0x233c51ac8dd1135 0x1a744f4867b146f 0x1a7433d4a398c1a 0x1d6c3ab4a3b8c1a) (w 0x28fe37c8034947b 0x29060d0865f0ca1 0x290e30686970cf9 0x28ca522c2170d25)) (q (w 0x92c1004a338a9e 0x111c04d82fe948f 0x207c426882d05b2 0x236c47087bf0f72) (w 0x183c0024a49854e 0x28aa3d6c7ad0f56 0x1abc0104a2b8a3e 0x182c3154a4b8d5a))))) (q (q (q (q (w 0x293e46e8890949b 0x294615483b505ad 0x20463f388a51021 0x294e3ae83e30f0d) (w 0x295615d834d0625 0x217a510ca211041 0x12a4328485f917a 0x29661af876894af)) (q (w 0x1daa52dc8c511c1 0x1efc41b4a5d86a6 0x1ff645e87fc906f 0x18ea52fc60b0c59) (w 0x23144574a618926 0x293c45f4a639186 0x299e46e88da94cb 0x29ae3ca8a69917e))) (q (q (w 0x1db2536c88d1049 0x29c63ad8a6f86c6 0x2304469882105b5 0x29d61f2802894e7) (w 0xe0a413c7bd104d 0x236c3ca4a778752 0xa6c2304a798f7e 0x29f62b5860494f7)) (q (w 0x29fe15d83470621 0x27ba540c7b71125 0x20040e24a83883e 0x1de2542c8290f7e) (w 0x2342543c7b711a2 0x12bc2d04a8991a6 0x2a3637b879e9517 0x2a3e32f83690ed1)))) (q (q (q (w 0x1d2440f88dd1169 0x1eee3dd88069523 0xc42403c3af0ef1 0x18f2549c2bb069a) (w 0x1c8254ac8c7143a 0x2a5e46d87bf1156 0xe7a54cc2c30621 0xa6c22f4a9b87b2)) (q (w 0x1efc46d8796953b 0x1a9c5264a9f903e 0xb0c1e9839e9543 0x1f9646687e49547) (w 0x2a963cb85430f29 0x2a9e3dc88c30ec5 0x1efc554c8bf0ec5 0x2ab63ca8aab91b6))) (q (q (w 0x230a557caab0f2d 0x1d343b34ab18f72 0x20a446e884c9567 0x2ade254859e956b) (w 0x1e5255cc6630ecd 0x296c3ca4abb8daa 0x1d8c36a8a6a957b 0x2b063618028957f)) (q (w 0x1e4a561c8d31111 0x234c4104ac59556 0x29ce5398762958f 0x2b263ad835f0ed5) (w 0x1e4a41fc83f0795 0x2b1c4274acb8a6e 0x2b3e3ad876a959b 0x123c31d4ad1869a)))))) (q (q (q (q (q (w 0x2b5632b876695a7 0x193256bc26d0069 0x1c2c3ce4ad98952 0x2b760d3864e95b7) (w 0x18f254cc4191531 0x18fa56fc60b0daa 0x182c31d4ae18c16 0x208a572c6d515c7)) (q (w 0x1b045604ae793b6 0x2ba657387789583 0x2012575ca67110d 0x1ba43c94805918a) (w 0x20263de880895db 0x2b82577c3e30f11 0x2bc655487bf1122 0x166a579c2a705b5))) (q (q (w 0x1d4c3464af58af6 0x2be61da838495ef 0x1ed601687b50fb5 0xf3417647db910a) (w 0x275c3ab4885857a 0xd6c53d4afb842e 0x2b2e29a8aca95fb 0xebc57fc6a70eed)) (q (w 0x2c0e24a863a9603 0x14ba420c8cd1081 0x22944234b058aba 0xb420a88478fae) (w 0x2b3e1b28ace960f 0x722584ca4f110d 0x23744384b0b8502 0x21ce462887290e3)))) (q (q (q (w 0x221a586c4050f2d 0x1bc43ce4b0f91ba 0x2c4e53388ce9623 0x186c3264b158eea) (w 0xbbc08289f0962f 0x1d8a58cc7890f0e 0x2c763db8b1b9182 0x182458fc1890c9d)) (q (w 0x2c8e20287949643 0x1952592c1ad0625 0x2c744104b278312 0x2ca63678ac4963b) (w 0x167a595c6f90c99 0x22cc4314b2d894a 0x2cbe0cf831290c7 0x29ea598c19d03e9))) (q (q (w 0x1bec51f4a7b8282 0x2cce253864c947f 0x2e259ac3e305dd 0x2ce61b38b378282) (w 0x1d2259dc4250f41 0x226c45a867b0b6e 0x151439f489b8f7e 0x179c5054b3d8a9a)) (q (w 0x484094845c9417 0x1e1c1f28a0a967f 0xf9c3c44b418f0a 0x1b0450580291687) (w 0x1cfa5a2cb410d86 0x14a42454b478df6 0x194437d81b09693 0x2d2e00584af0c9a))))) (q (q (q (q (w 0x14b401485eb0d95 0x2cae2588b2a969b 0x1e743d084291465 0x4fc2f58600969f) (w 0x2d4e1a7830e96a3 0x2d5637d81ab0c9d 0x7da53ac3e714e9 0x13c0484b57834e)) (q (w 0x1efc46d89ec809f 0xfba5acc779119e 0x122a1f7c3f10046 0x21921f8c46d0a3a) (w 0x29b431548659196 0x1f6444188a696b7 0x222a453c02d0dda 0x1de25aec62913ba))) (q (q (w 0x1a743ba4b5f877e 0x1e9e3d487a696c3 0x823d4c9dd1185 0x69c18b47c58f8a) (w 0xaa41d482d693bb 0xea42234b638666 0x2d9e02f82d896cb 0x13ba591c6df1645)) (q (w 0x143e340867d0a1e 0xb25b4c2a705fd 0x23343d54a05940a 0x2dae34b86288f57) (w 0x2af44164b6d8c1a 0x1a743bb4b6f85fa 0x2dce0c8863e96e3 0x1d45bac3f905fd)))) (q (q (q (w 0x2de634e877a96ef 0x18a25bdc5730f4d 0xd1c2304b7d8902 0x2e0636f863c96ff) (w 0x1c824edc9db1115 0xabc17f4b838376 0x2e1e4ed8b70970b 0x23543dc888b0c55)) (q (w 0x2e2e36f863a9713 0x214a5c6c8870c55 0x141c2e947bd8f7a 0x2e3e306862a90a7) (w 0x23043db88890c55 0x2e4e2f087889723 0x19525cac1ad0ca1 0xd5c1894b97835a))) (q (q (w 0x2e6e2c180dc9733 0xb5a5cec6d30f25 0xa043904b9f874e 0x11f424784da9743) (w 0x2e960b982de9747 0x2e9e00380090c49 0x2ea63df88b50e91 0x18f25d5c3a90709)) (q (w 0x2e25d6c60b0326 0x22525d7c08706a2 0x2ece4708bb1918a 0x23845dac8c51059) (w 0x2c345dcc2fd176f 0x2a0445b4bbb880a 0x2a060c887490c7a 0x18a25dec1910c79))))))) (q (q (q (q (q (q (w 0x23843c94bbf8d2a 0x18b23dcc8950f72 0x2c3c4144bc182e6 0x2f0e0b98a4c961f) (w 0x29125e2c2a705ad 0x184c31d4bc78c46 0x5cc16b4bc98da2 0x2f3655388d49797)) (q (w 0x1ea43b14bcf8ef2 0x2f4e589879297a3 0xe7a5eacb130ef1 0x1c5c3454bd7857a) (w 0x2f6e46e88aa97b3 0x293c4674bdd91b6 0x2f863058b7297bf 0x1ea63b186a70f51))) (q (q (w 0x1d240e28a2d1169 0x1edc4688774916b 0x28b60af821a8f6f 0x22443df88cf0ee9) (w 0x2f8e33287668f7f 0x1de25f2c3330ec5 0x23543bc4be7876a 0x2ba657482d697d3)) (q (w 0x214a51bca370cf9 0x1dd2429c00901b6 0x1f540164beb8d32 0x1c00585848fab) (w 0x2fb634b8b8e8b0b 0x1e525f7c49515c5 0x22cc4584bf187fe 0x2fd60d0864e97e7)))) (q (q (q (w 0x1d243c98a5b1171 0x1d5a52dc60b0daa 0x1bdc3ce42cd859a 0x2fe6026839e97ef) (w 0x115a5fdc3f70f29 0x1b3c3464bfd86ce 0x14e02980dc97ff 0x20c2600c6a70e3d)) (q (w 0x2ed417f483190aa 0x1efc5724c0391aa 0xc6c60147bf8d4e 0x174a601c2a716be) (w 0x101460146898d12 0x301e21c87a4980b 0x1d5a604c8c51115 0x1edc4564c0b8586))) (q (q (w 0x1c043ce47b78e3e 0x303e1408726981b 0xbf2608c8d50ef5 0xaa416b4c13943e) (w 0x18ec5848628982b 0x305e23685069613 0x1f4260cca6d05ad 0x18344d647d19196)) (q (w 0x11dc2834c1b8c16 0x2f0a60ec5cd0b9e 0x24e260cc1731832 0x1cfa60fc2a9054e) (w 0x2b52610c2910dfe 0x4a42cd4c238eb2 0x309e25a859e984b 0x2ae46118c250afa))))) (q (q (q (q (w 0x289401a81290eb2 0x30a618c876a9847 0x1e72615c8b70e91 0x308e3d08c230dfe) (w 0x1d9a537c66514dd 0xfe417e4c2d8eb2 0x25ba617c323055e 0xc42618c95b075e)) (q (w 0x1aa619c4230106 0x30d617882ed0206 0x30de012802707d9 0x30e62f485eb0051) (w 0x86a61dca2105ad 0x2af444a4c3d84d6 0x2e5630f8b94957b 0x104c61fc5f70f2d))) (q (q (w 0x3e451580289883 0x31162e582451887 0x311e01280230d91 0x24ea624c1ad062d) (w 0x27b43ca8c4b87fe 0xabc2058384989b 0x231444a863c989f 0x314e0d3830e98a3)) (q (w 0x18ac318860f0905 0x259c20c893e98ab 0x1b1a62bc3330642 0x281a362c6c5004e) (w 0x1b1e1d2839d01f2 0x31663bb8a891159 0x182c31e4c5b8e42 0x317e2b5873e98bb)))) (q (q (q (w 0x263a630c5711311 0x12ac2cc4c638d4e 0x23c0468035001a 0xf440364c6593ae) (w 0x75c22b8c67879a 0xd424f855f09c2 0x30cc0a0800d0176 0x25e4478807f002a)) (q (w 0x31944c385a30b4e 0xc3c0cf81a31532 0x1dba634c34f0586 0x31b64bc8c6b8cd2) (w 0x75c22f4c6f8b4a 0x31bc47881410ede 0x67c0d18c65130e 0x2242632c34f061e))) (q (q (w 0x1a9c62d4bdb97b6 0x31a4632899098e3 0x3196161834f1532 0x7ba634c3a70eed) (w 0x18ac390816704ea 0x234c46e88891156 0x136a639c8931122 0x169c4784c758aa6)) (q (w 0x168c4bc4c77930e 0x2ce600a8b3898f3 0x26444c385a711e2 0x2cde00a8b3698f7) (w 0x4ae09c80d90255 0x1d5a63ac48f18e9 0x6240f74c7d8af6 0x1c8431e816704ea)))))) (q (q (q (q (q (w 0x222445888970c56 0x230446388d31166 0x12842cc48898c16 0x1d242b7859898ff) (w 0x2fe61658bf89903 0x116a641c48f1901 0xc840a08927079a 0x24fc35388890ec6)) (q (w 0x1e2a444c6d518ca 0x136c2428b490a56 0xd401484a50ab6 0x116c14782950276) (w 0x321600a83d308b2 0xf341e781570309 0x199c22c81f903ee 0x264c444898f0536))) (q (q (w 0x261c0428015190a 0x1e844ca8c6b1322 0x9d41d384589113 0x321635387210eee) (w 0x116c5fc81210121 0x1b546424bf987a6 0x1a542b58740990f 0x199c22c83a70eee)) (q (w 0x264c643898f0536 0x22cc46888b117f2 0x1d8c46088c711a6 0x265444488f1065a) (w 0x24fc63589910f42 0x1a644c6488998ca 0x32260b382d697f3 0x2cda645c2bd0739)))) (q (q (q (w 0x85c1ce48899112 0x323636f8792966f 0x1a54647cc390f15 0x116413a82950e42) (w 0x22c4642899307a6 0x231c46988b311a2 0xcb436a87631182 0x32464788c65127e)) (q (w 0x159c3bb86950e81 0xf441e789930052 0x116446883a707a6 0x230414d866711a6) (w 0x26546488763131e 0x31ac4c8832d0f42 0x319449f888911e2 0xb442384168acf))) (q (q (w 0x166220bc6d70db2 0x15f42cc484793ae 0x32460c483009113 0x27563a889d513ad) (w 0x1662649cb171319 0x12a433089d593aa 0x1b3c3698c92992b 0x325e64a898a9927)) (q (w 0x264a2b3c9870ace 0x1146334c998d4e 0x234c468877698cf 0x327658987769937) (w 0x23c264fc6d51315 0x5405c4ca180ea 0x32963ad88849947 0x5860b0815f0739))))) (q (q (q (q (w 0x1b2653c1590309 0x116a654c04701ee 0x540a080bb18ce 0x32ae34b898c98cf) (w 0x161c6358c6718f5 0x169c4c84c678ace 0x31be637856698f7 0x31ea647c3d3191d)) (q (w 0x159c63388f118de 0x319e1e987868acf 0x31be34a86a71326 0x322242cc8cd10b1) (w 0x31ee22c81f9074e 0xbf2644c2150739 0x2c5a656c24f049a 0x1b4c4c5898d0952))) (q (q (w 0x216a657c6cf0daa 0x2bdc1ce4cb1917a 0x84500881695ef 0x167a659c2831403) (w 0x190465ac071091e 0x231c45988970602 0x32de45f88dd1052 0x317a3d5c7ab0009)) (q (w 0x263c65cc29b0cce 0x263a65dc6cf0daa 0x194c65781d318be 0x32ec4c584a90cc2) (w 0x159c3d089950d9e 0x317e6418ae483a7 0x2b8c24786371901 0x234c45988b7112e)))) (q (q (q (w 0x1d8c65b88c1118e 0x26441ad8927054e 0x24fc2b3831906d2 0x325c4c381d318ca) (w 0x264447885a7130e 0x74e2b3836906ce 0x262c2b3c65f0edd 0x1e7c4ca83690daa)) (q (w 0x149c01446378d9e 0x116439f83d1079e 0x263c332829b0e72 0x18de1b486cf0c6e) (w 0x231444a88b918bd 0x1a9c305871f115e 0x316662c871e916f 0x116c13a83a718b5))) (q (q (w 0x264c353814108be 0x317e1b4876b0eb2 0xf3444281e108b1 0xa2640c3690eb6) (w 0x8fc2968c838202 0x1e1c3c4845908b6 0x32be3ac8c9787a6 0x31cc572848f0b31)) (q (w 0x31ce305845903ae 0x225431484bf15c9 0x1ddc46a88c51116 0x22dc3a68c73074e) (w 0x249c30582a70ed6 0x1a9c32f8c811316 0x32bc4c98c5f0032 0x18dc3d0899506d2)))))))) (q (q (q (q (q (q (q (w 0x74c632893f12f2 0x1dba31bc3690ede 0x18dc4c788b78cca 0x131438f463786d2) (w 0x18ec44888dd1156 0x1a9c3cf86cf1612 0x12543058caf1326 0x23444558c8698bf)) (q (w 0x224c44888d311ba 0x125462f899515ca 0x197c332898b131e 0x18dc4c381d312f2) (w 0x1dbc1b48caf1326 0x149c39f463786d2 0xda43b748918e72 0x31ce34c877698bf))) (q (q (w 0x1d7c503839115f5 0xe7a1c8c3cd07a2 0x234457f4afb8eaa 0x16a44784c8191a6) (w 0xa0a657c141190f 0x32de3bb87210452 0x1f3265dc5a3130d 0xd23e6c0211106)) (q (w 0x166c2588cbd810a 0xbe456f4cbf8b32 0x230c46d87630f2a 0x22ac46288dd112a) (w 0x3c416c42f9915e 0x33061e3877911b7 0x330e02f83c705b1 0xbf2643c367190d)))) (q (q (q (w 0x1de2662c25d04b6 0x32bc22d4cc7878e 0x26440e98979079a 0x32440f74caf8c6e) (w 0x23c400c816700ea 0x117c1d3814105ae 0x2652648c2a708b2 0x8e410d4cc98f42)) (q (w 0x1f463e8802c9997 0x13d44c384b10aa1 0x1b3c369898d0b46 0x1e1a2aec98b0aba) (w 0xe444c34ccd8eba 0x74c22c8c9107a6 0x20a446088d31042 0xc843b188bf11ba))) (q (q (w 0x319449f86371322 0x1b4c4c6861b0d9e 0xe4666486d51316 0x4e4014855d0069) (w 0x1ddc1d3845b027e 0x74c4bc86a70daa 0x1d8c46088d311a2 0x24fc31b89910642)) (q (w 0xa541478cc918ca 0x157665789270722 0x116c3c5813f13e1 0x15744c983d31872) (w 0x1b4c4c68391052a 0xe4665789271992 0x11641e98c851325 0x22c446088d311a2))))) (q (q (q (q (w 0xc843b188c71166 0x18dc4c88caf124e 0x15761c88c65127e 0x23343e38cc11495) (w 0x1044209802d0fa6 0x1f4e19082a70f2a 0x1a543e98c8f1325 0xa5439287210aaa)) (q (w 0x23841c8855d04ea 0x231446888211162 0x231c46188d31166 0x249c19087631182) (w 0x24fc0e98979195e 0x18dc4c88cc918ca 0x624313863c8723 0x1cf40f7898b0d9e))) (q (q (w 0x31ec34a81670cb6 0x208444b877705ae 0x231c46988b311a2 0xc843b185691182) (w 0x264c0148019054e 0xf441e78141124e 0x117c1d383cd07a6 0xe444c7829b08b2)) (q (w 0x24fc31b899103a6 0x83c1ce439198ca 0x1ae435d80288aab 0x25e464383908abb) (w 0x74e31b899103a6 0x116a1c8c571130d 0x234c44e463781ea 0x20862f789888fa7)))) (q (q (q (w 0xb5c411c8c51045 0x227600a80ba912f 0x2282525c4a909b1 0xc7c50948a19166) (w 0x31ee2bd859898cb 0x32b2642c01509c1 0x32dc62a82a705aa 0x210c40b885b0792)) (q (w 0x1f2445288cd117a 0x8a401087cb0f8e 0x1dd43bb80f30e42 0x28342e542d58d4e) (w 0x186c381868a8f8f 0x144c38f485b8a02 0x2344458877505aa 0x234c459888b105a))) (q (q (w 0x238446f88e3118a 0x129c3308c930f2a 0xb5635381b9097a 0x17bc4c485010f8d) (w 0x19540d08847130e 0x6844eb482d8c36 0x12c465f8655108f 0xcb42d188f1130e)) (q (w 0x32ec4bc4c878ec6 0x324c25384b1191f 0x319e3ac8c669923 0x1c7a649c6951932) (w 0x18a457284bf897e 0x22cc44588951162 0x1e5447088e3118a 0x107c4ca86d507ee)))))) (q (q (q (q (q (w 0x31b4649860b03a6 0x9d4390489586d2 0xf340a086a708c2 0x315c196892711e2) (w 0x238446288c30ec6 0x24fc1fb879505f2 0x107c4ca86d50832 0x27cc44242f983a6)) (q (w 0x315c493875d18de 0x231444588c30ec6 0x264c305879511c2 0x263c36a83f705f2) (w 0x262c0e9841f132a 0xbe418c8aac85f3 0x1b541fb88951322 0x74c20f8995131e))) (q (q (w 0x4ec23042f99316 0x22561b488b69117 0x27ce1e8813f08c1 0x1b7c39e855d1319) (w 0x50457e4c6d8d9e 0x249c4788c6f879a 0x106449f8c57065a 0x31b45564c5783a6)) (q (w 0x107c4ca83f713e6 0x107401a85630536 0x27ce62b81d30836 0x27cc62bc44f0c09) (w 0xd42b188951322 0x262c0e9841b083a 0x2f743ca42f985f2 0x159e2b382f893e7)))) (q (q (q (w 0xe6450685e70ba1 0x1a2c3498a4513e2 0x1d7458c4a458a02 0x5fc0144b19857a) (w 0x2214623852d18db 0x1d7458c87870f12 0x151c2fe488587a6 0x1e5c2ea882d1633)) (q (w 0x231446888e10eea 0x321c46088c311a6 0xddc35382d512f2 0x107401a83f70882) (w 0x264420c893f0836 0x263430d86cf1326 0x74c20f89950da6 0x50430342d585f2))) (q (q (w 0x17542a988f1105b 0x1d8c3ba871f065a 0x230c46888b10d4e 0x238c46288d31166) (w 0xb543ca88e111be 0x107c4ca83f71326 0x26440e98419127e 0x22c6258865485ab)) (q (w 0xbf42f78189130e 0x237447088290f2e 0x1d8c46188bf118a 0x263430d8a451312) (w 0x2ab41fb86cf0da6 0x221449382a70642 0xfdc2b3899105aa 0x265420d841d006a))))) (q (q (q (q (w 0x74c20c893f083e 0x181216ac98f05f2 0x76c32a85678a8e 0x1b4c4c6861b1922) (w 0x264455689910d9e 0xb5418c8369089e 0x106c20e803507ee 0xbe40e9841f132a)) (q (w 0x158c39f41db931e 0x76c14d8a3f0cb6 0x106c20e803505f2 0x140434841d383a6) (w 0xb5601383f483b7 0xa8217cc2c318a5 0x5dc315444f8466 0x305a414c7450562))) (q (q (w 0x87c52348858a3a 0x22ce1af8ca4843f 0x2902461c235194d 0x187c5aa48d18c3e) (w 0x29163ad8a6e9483 0x30ca523c2bd1535 0xdb46514a6f86a2 0x2d561628c489537)) (q (w 0x31aa60bc75d15dd 0x160c4294c3386da 0x2c263058b0890a7 0x292220bc6d5082d) (w 0x1ebc0024a49863e 0x1ec63d880048f5f 0x82002c7b30009 0x1f2401047b38f96)))) (q (q (q (w 0x863e780208f93 0xb23e5c7d70059 0x1fb40aa402d8fb2 0x1f5e3f881548f9f) (w 0xae20aac7ef02a9 0x22ec3a442b9903a 0x1d2645c87488fb3 0x1f5a3f6c8551079)) (q (w 0x237443b47d790aa 0x1f3e46e87ce8fdf 0x21e23f8c8d31071 0x234c0aa481d91a6) (w 0x20e64698c2a82ab 0x202a3a4c8c50e91 0x232c422480b9196 0x1f7646687dc907b))) (q (q (w 0x20323fac8cd0fe9 0x2334433480d919a 0x2156466887c908b 0x1f0a15cc8cd0571) (w 0x22f43ef47c3917a 0x1f8e45e87e28fbf 0x1eba3fbc8bd0fed 0x22943d947af917a)) (q (w 0x1f2e45287ca8f67 0xb23d8c8830f61 0x212c002402d9106 0x864258020800b) (w 0x2a8a227c25f089d 0x18745a5484b8832 0x20a6153882890cf 0x111243bc1711499))))))) (q (q (q (q (q (q (w 0x64417e8879956a 0x21f615783f90646 0x220e34582390d25 0x1112452c50308f5) (w 0x2f2a45cc3f90646 0x1db245dc2a9065e 0x9040c048bd8cba 0x2942462c2f105de)) (q (w 0x220c36648cb82e6 0x2b9c3bb48cd8d16 0xed435388cb11a7 0x2a8e046831091bb) (w 0xbbc17a82bf0301 0x2d2e30e864c956b 0x30ae31182bf0ead 0x24744da8be1129d))) (q (q (w 0x3126205879697c3 0x321e353869d136d 0x24e2648c60d0c51 0x18a2649c951161a) (w 0x26f2651cc1b0d3a 0x1b4433d4ca59922 0x25245ce8946994f 0x1a744de4cad9892)) (q (w 0x312a652cca5195f 0x24ea625c7971892 0x324a65bc3ff0816 0x184c5c04c4b9896) (w 0x324e32c864c9703 0x32ee34988830431 0x1a32660c55d0d15 0x1952664c2170aba)))) (q (q (q (w 0x9bc0b24ccf8356 0x1a744a34cd184d6 0xcb419588e699a7 0x24141a088ea99ab) (w 0x85c3634cd599aa 0xfe41d7844499af 0x336e104868e99b3 0x22ea66ec2af05f9)) (q (w 0xc8448248bb8752 0xcdc48f4cdf9206 0x337e3b18cdf0656 0x338648483371245) (w 0x338419e83331205 0x338e30889e099c3 0x22ea672c7e513bd 0x338a54fc3ff153e))) (q (q (w 0x182c4c54ce38c1e 0x237a674c83919cf 0x33b66248ceb9072 0x1f52677c36b0ed5) (w 0xf9c4f847e38fc6 0x21da678c7850f12 0x33940634cf38d42 0x33961548838818f)) (q (w 0x1d9a43ec28110f9 0xfc2e04cf58cba 0x33e63ef87c899ef 0x1daa67dc0c513f5) (w 0x195c3b44cfd86b2 0x934500828699ff 0x1d8a680c1c50392 0x10345024d03866e))))) (q (q (q (q (w 0x1a7c5014d05881e 0xbfa683c62b13be 0xcbc2224d098816 0x2edc66e4d0b8502) (w 0x3124205831d0322 0x34363de88e4976f 0x1c92687c8650f89 0x30c4f04d118502)) (q (w 0x2e02689c5790aee 0x5bc16b4d158322 0x21c188416f8762 0x346614084449a2f) (w 0x342e48c8d0b137d 0x346e0c7818d13c1 0x186468ec5771071 0x347e043859a8c33))) (q (q (w 0x1e5a690c5d50b7d 0x7fc0aa4d23881e 0x3386670876282ab 0x1ad635a80211145) (w 0x18b44ef85171405 0x34862728d209147 0x2abe1ff833d155d 0x3402692c5790f5d)) (q (w 0x201460a83b30762 0x123c5724d019046 0x34a636a89ec9a4f 0x34863458d210f15) (w 0xcdc0b7c2a902dd 0x34b636989ec9a57 0x1e1a697c6ef0c99 0x2e3c4c64d3193e2)))) (q (q (q (w 0x1e1462285cc9a67 0x5cc3184c458f12 0x5cc58e8c149a6b 0xd459f8056963b) (w 0x8cc104820d001a 0x1a342e385010a06 0x1d2c3bf8a0b0d16 0x341a69bc74f0e9a)) (q (w 0x228a683c60d0dce 0x5cc3058bc30dd6 0x34e60d580349147 0x140c0c3800d02ca) (w 0x33406885010d0e 0x17342e586bf13e2 0x228c4c58d370f16 0x1d2c3678d07131a))) (q (q (w 0x24340b9874f0e9a 0x34de34f867c9a0f 0xec0644d3b8c1a 0x1f9440682030712) (w 0x34fe038859a9a7b 0x3506311820d0d19 0x266a5a1c5e71685 0x20441014d438c1a)) (q (w 0x1b544b648118192 0x33143f1807a9a8b 0x2f41c2407b85fe 0x7026a3c3a70fc7) (w 0x17326a4c25104b6 0x12c401a4d4b817a 0x353e254859c9a9b 0x2ea45c64d51810e)))))) (q (q (q (q (q (w 0x25dc1fc894e971b 0x35563ac8cee9aa7 0x20ac6abcd3f05fd 0x356e0af82189ab3) (w 0x2b623d6c6110f59 0x1b4c4984d5d8cb2 0x1b544964d5f925e 0x208c4654d619262)) (q (w 0x347a6b1cbe711aa 0x19e41014d658af6 0x35a619b8b1c9acf 0xec3a486790711) (w 0x1f8469e8061007a 0x1dba69ec7cb13be 0xa643a04d6b8cae 0x1f8400080609adb))) (q (q (w 0x18269ec7cb1a7a 0x1ecc43f4d6f99f2 0xfc064487f8bb6 0x2c744c841138226) (w 0x262c36a898e9ae3 0xe142d987969ae7 0x230445f87f114ce 0x14f467187489aeb)) (q (w 0x16f42dd80c50702 0x14f646a88cf0fde 0xedc6bbc6b30eed 0x35ee21080349af3) (w 0x21da684c2af1a11 0x10344ef48778d66 0x8941c14d7d881e 0x2d9a112c3b70eee)))) (q (q (q (w 0x80a5b3c2a90766 0x14645014d7f901a 0xaa41d988da9b03 0x1d8c4fb8cdc9b07) (w 0x5cc0e249f78322 0x361e0d786549b0b 0x17026c4c7cb0fd5 0x14342e04d8b89e2)) (q (w 0x3042de450d8b7a 0x363e31187569b1b 0x202c1014d91858a 0x364e2a585069017) (w 0x121e23584cd090d 0x1d226cac3ff0f2d 0xb140064d978c16 0x217424d4d99858e))) (q (q (w 0x2bfe1da8afe9b37 0xb626ceca891ab1 0x320446f4ae795ce 0x367e544882a9903) (w 0x95c4ef86d31afd 0x2a943ca8169022e 0x320664087969b43 0x4ca6d1c82305b1)) (q (w 0xea458e4d899b12 0xfec1fe89e09b4b 0x369e1da8d6887f7 0x280c6d4c17118a9) (w 0x63431e4dab90b2 0x64466e4dad8c2e 0x35ee2118d7a9b5f 0x36c6128825b038d))))) (q (q (q (q (w 0x2b7c3538b831499 0xedc35787769707 0x18ac02d87ac876f 0x1abe0b986a905b6) (w 0x342e4b983a91a15 0x1abe6be86af1a09 0x26fc19b8da512e1 0x36ce34a878c9b4b)) (q (w 0x259a6dac3ff12cd 0xea468c4db79176 0x23045638db69b73 0xe146d083829b77) (w 0x1fc4533816f182a 0x2144427884d1046 0x25cc68583a91b43 0x36ee6da8dbb0ec6))) (q (q (w 0x1ef46decdb912cd 0x22ec4b94dbf9192 0x36946da8dbf0ec6 0x342e3b18d0a9b4b) (w 0x36fe19b832f12e5 0x2b1c464884f1a15 0x19cc3264d0b904e 0x26fc55789709b83)) (q (w 0x2abc2d489649b87 0x36e468687969b8b 0x186c6e04d0d87fe 0x342bf859a9b83) (w 0x25a404384af16aa 0x25bc4b68dc10b46 0x312c1fb86cf0daa 0x299c3cb8793173a)))) (q (q (q (w 0x1d8c6e288bf11da 0x370c686897312ca 0x3226e0cdbf06ee 0x204c3f382030c32) (w 0xb43e589df0f56 0x45c01d80e504ae 0xe0c552879502d2 0x5bc5b182d9070a)) (q (w 0x22fc56387f114ce 0xffc1d487631182 0x36fc15489bf12e2 0x36f66da8dbc8c33) (w 0x18666e08dbb0c31 0x1aba6ddc13908b9 0xcd45b382a902de 0x1e5c3c986db02df))) (q (q (w 0x22fc5618ac714ce 0x264419a87631182 0x2c741d3845a8d5f 0x23c449f814106a2) (w 0x1e5c62483f7066e 0xcdc3b188bf14ce 0x1564010886e96cf 0x2d9e5b389909b83)) (q (w 0x2d9a6e1c5e10c01 0xa1a357c98f0d5e 0x2d9e0e481c5049a 0x14446824dc58026) (w 0x1a543ca8d350e3e 0x1643c4878b1a0e 0x2c7416d83a70766 0x2b0c4c485e102e6))))))))) (q (q (q (q (q (q (q (q (w 0x22fc53388c717e6 0x23045638d2b0552 0x1e52683c3370ec6 0x17bc6834dc78da6) (w 0x262a2fac5f70bea 0x341e24784a915ca 0x26326e4c74d0b31 0x341c6e48d3117da)) (q (w 0x2c741d3898716a2 0x28744608ac302e6 0x341e19b8763118e 0x4e406e804d15e9) (w 0x37361f28c389b97 0x341a6e7ccf11a62 0x17322fac9930bea 0x17842bd8dc31b96))) (q (q (w 0x17d44c84d0796a2 0x342a2fac6af131e 0x17d46df8da51b6a 0x1abe0a08bae8beb) (w 0x261c49f816f11e2 0x1b6c63c801b02df 0x299c3cb8c490f26 0x230445f8ac3158e)) (q (w 0x2ebe4c883370ec6 0x116a685c6950f15 0x1e526d2c14106a2 0x26226dac40d0dba) (w 0xddc683c9871a0e 0x1aa42408d349b87 0x2c744ef83b31406 0x23045638d2b1586)))) (q (q (q (w 0x370c2f983370ec6 0x22fc5338db50a86 0x1c7a6e1c3370ec6 0x2b2c2f083a71a16) (w 0x2b0c0b78989163a 0x230456388c717e6 0x22fc53389ed0f2a 0x5bc2f883370ec6)) (q (w 0x25e46e1879513da 0x299c4608ac71586 0x31e419b8763117e 0x22343ec416f8036) (w 0x2ebc0b7899098f3 0x5be2fa898f1326 0x18625d7cda11b71 0x17d40b78dbf0552))) (q (q (w 0x17d65758b9c82df 0x186667885eb1b9d 0x25220b7c16f1219 0x33d44d78bb714ba) (w 0x33c652e8cac976f 0x183468084810c59 0x32b44708c0902e6 0x1dac19a800f06a6)) (q (w 0x18644db8cef11f6 0x27043ac8bb71302 0x1d6430c4bb78882 0x2fb60b98bec995b) (w 0x23846048cad131a 0x1d646568cf11a03 0x2ede0b78bb71326 0x343254fca9f12e1))))) (q (q (q (q (w 0x2a7e54f8967065e 0x32b669885eb0f11 0x29d254fcbb7153d 0x2d043c485fd0a4e) (w 0x221a5dbc9430bc2 0x183434b8bed1136 0x2edc30c89470da6 0x17e63ed85f89137)) (q (w 0x1b4c3ac86191319 0x1d6452e889b13da 0x290a3edcd010552 0x226e4438379146a) (w 0x2ede4708c0917d9 0x1f6e4c987db131d 0x3fc678c24507d9 0x178430087850f12))) (q (q (w 0x19e40a98d7e9a03 0x95c13d8ba913be 0xe143ca84450b72 0x20dc533884f0706) (w 0x17cc45d881f158e 0xddc68089a70be2 0xea41ff87590552 0x36f212bc971065e)) (q (w 0x30a46db8ac7109e 0x2eba12bc2570eb2 0x25d41ff83a9065e 0x2a7c3ed82571382) (w 0x18020b7c16f0552 0x5bc48642578282 0x314060806082df 0x19e63f688d884f7)))) (q (q (q (w 0x1f6e2eb85d91a09 0x36d254fc4a10019 0x280c3f689df11ca 0x16cc2eb85d9070a) (w 0xed41548be7076e 0xa7a2d9c5f30be2 0x1fb622d8261047a 0x120c39384c70385)) (q (w 0x66c69e801f04fa 0x21643d687fd00ba 0xb7440289df0faa 0x184469a88230552) (w 0x30240b9862b0c1e 0x9ec28a8d8a8387 0x70c3ee88450a7a 0x20dc46b8bf313be))) (q (q (w 0xaa416e88cf0fde 0x183c3a18d351046 0x235460481730c56 0x102c20783b50d4e) (w 0x2e7446e8335081a 0x299c3c986db0daa 0x32044c78aff119e 0x24fa0e1c3b5131e)) (q (w 0x1eb213dc96714ba 0x14446be8a0300ba 0x34d416e871f1596 0x208c5f98a670c56) (w 0x235c467827d1812 0x1a9c3bb8c5b11aa 0x1e441da82a902e6 0x21fa02ec98f0386)))))) (q (q (q (q (q (w 0xe14356853d81d2 0x2f9c3bb83b70b66 0xed41548a890fe2 0x45c01d89e08b67) (w 0xe0c1c281530c1e 0x208c41b862b05ba 0x1ddc46a88cf1812 0x36d455281730d4e)) (q (w 0xed415485b311be 0x16ce53c88ce82a7 0x70c4c7805d02a5 0x884101405d82de) (w 0x288416c4153828e 0x70e02e890c82df 0x169c4c98d0712cd 0x34823eec3ff06ee))) (q (q (w 0x262c4c686b70c36 0xe9c37486e51326 0x1e4c367887b06f6 0x14642df4a2191c2) (w 0x346c37684e90cfe 0x15dc3d581690f9e 0x22a428687430af2 0x28846be8d050f6a)) (q (w 0x1c6c15488bf0fba 0xec41d9840d081e 0x227c43d837906f6 0xcdc3b188e10f26) (w 0x24fc6d2896686f3 0xe9c1bc837b91e2 0x2a9c1fb840b07fe 0xa6439e4379866e)))) (q (q (q (w 0x70c1bc8b1c881b 0x145c3164379866e 0x35f468287ad0c56 0x1e2c2f089890be2) (w 0x2b0c56382db00b6 0xdec0b987631182 0xaa41d383b30762 0xcdc1ff840b07ee)) (q (w 0x2d445608b1d1326 0xcdc1bc899312ce 0xde64c883ff0386 0x6a1bdc5690c0d) (w 0x40c30380bb0ad6 0x117c11e83f3020e 0x34ca1d8c14106a2 0x1e4a28bc6950d6e))) (q (q (w 0x1d6413d45bf8be2 0x1daa13dc3ff0816 0x264a376c60708a6 0x267a13dc37904f6) (w 0x23f21bcc5a90b4a 0xc6419b845b0282 0x252c6d288fc8fbb 0xed419a8d7090f7)) (q (w 0x2c7443d48a984f6 0x102c1fb88a90fba 0x25ca3eec27b076a 0xffc3ee8dbf163a) (w 0x193a3eec27b076a 0x35a447e487b8dde 0x28862f88aec91fb 0x23f253cc1410175))))) (q (q (q (q (w 0x35a44a588a90762 0xfbc1da840b07ee 0xddc13d87710fba 0x1d4c65d427b8386) (w 0xfbe30989fe8763 0x1ac4359847f13f5 0x1d14155862b0c5a 0xb7c16b805f00b6)) (q (w 0xefc19888231812 0x16c15682d88fbb 0x14fc08e89de9153 0x187430f800c91fb) (w 0x2a9e092809093ff 0x93c56f8bdb0e41 0x2c7636a86a704b2 0x2c745d7ca0311f9))) (q (q (w 0x1e54116848101e6 0x293431487750eee 0x22ac6048a8914ce 0x182c35388af115a) (w 0x130c38f4bdb8daa 0x2f6e36a86a717b6 0x30245f984bf0c51 0x2f6c3c988e111c6)) (q (w 0x12fe36a860b0d4e 0x1fe414189e902ed 0x3cc50187cd102e 0x8b40a28515049a) (w 0x2e0c3ba87770e42 0x2fcc526862915be 0x238c6048bb11512 0x182c35388e111be)))) (q (q (q (w 0x14442ac42838daa 0x144c2ac47f98a7e 0x18a444688d70eea 0x1c7c3e8886b0ff2) (w 0x2c7408e860b0d4e 0x1e4c29f84bf0f2a 0xc3a3fcc6d50506 0x21642414817869a)) (q (w 0x163424d4b1d8a2a 0x1dd42318b1d10ba 0x22b46048a890c52 0x12fc29f87f9115e) (w 0xa0c3c9860b0d4e 0x13142ac44bf8daa 0x8b40108acb10de 0x29343bb871f01e6))) (q (q (w 0x14545618a89115e 0x2c243df88931762 0x1b5414184bf0c76 0x20e2141c6a70c16) (w 0x35da25fc6110556 0x186c69747bf878a 0x21be0b689f88ff3 0x174c083851f0051)) (q (w 0x18a24fcc74d0b9a 0x1d1416b4b0998f2 0x208c5c1c62b163b 0x144c6e04bdb9812) (w 0x1ddc3ba83c30782 0x15646d5886c9853 0x183463c8bec9903 0x2e8456188ac98f3))))))) (q (q (q (q (q (q (w 0x183436986291977 0xcbc0b98bda9a03 0x9a46654d07877e 0x802685cbd70746) (w 0x17fa129c2530296 0x298c3b14d0d823e 0xebc43e4d218e3e 0xbf408c841690fb)) (q (w 0x293c4fa863d0602 0x30640c88887077e 0x105e153860b1786 0x34be1cf82370749) (w 0x20aa699c0fb0745 0x15ac3034d3d9072 0x35de23584ba9ae3 0xa26bec56b09c1))) (q (q (w 0x27826bfc3e907d6 0x138a6c5c4970932 0x8c3654da18cc6 0x5d45c74da5804a) (w 0x36de09384389b57 0x233a1d8c7030761 0x107c3d04db99752 0x36fe32e84b29b7b)) (q (w 0xa045ed88510889 0xa0445c4dc182e6 0x372e46a87769b87 0x17fa469c8d305b1) (w 0x1d3c3b34dcf825a 0x374e14081c09ba3 0x1e9a6eac36d0ed5 0x5da6ebc60f0c22)))) (q (q (q (w 0x4a405847f38fe6 0x2e465c887628163 0x5042304dd982e6 0x377620282fc9bb7) (w 0x1e526efc2150d19 0x1c826f0c411198a 0x2a02662c279198a 0xe72540c6d10c26)) (q (w 0xf4c1ce4de3879a 0xcac54a87629bcb 0x2ea445f4a958322 0x37a621487a09bcf) (w 0x37ae3d988430791 0x13ba418c8310601 0x1d24608446588ca 0xf2c3d988429bdb))) (q (q (w 0x132c2d480108797 0x104c03982fe8023 0x210e28a87748997 0x1e5a6f7c6b11a6a) (w 0x46e20982ff0236 0x1952209c6e50fa1 0x198c3b74df18362 0x37d646a8b5e9be7)) (q (w 0x37de3cb8aa50bf1 0x2d926fcc65f0ed9 0xbfa5b2c31b07f2 0xa9c18d840300f2) (w 0x37f61df84449bf7 0x37f25ddc5ef1775 0x1ef416b82fd0376 0x23844728823176a))))) (q (q (q (q (w 0xefc20282a70636 0x38062ea86009bff 0x380e10a84310749 0x2ca702c2710879) (w 0x14fc31d4e0780e2 0x382e10a83a49c13 0xb5c706c2270889 0xf641794e0f8776)) (q (w 0xe601c89fa9c23 0xb5a4fdc24d0889 0x27ea709c14d028a 0x2a2442749fb84b2) (w 0x385e22287771c2b 0x386614083bf18b5 0x24a70dc26d0365 0x50c3024e1d805e))) (q (q (w 0xd440438a989c3f 0xa8613182a09c43 0x43e08781110f2d 0x1e7a088c5ef0f2d) (w 0x183c3164e23885e 0x1b7c3ca4e2588fe 0x38a604783169c4f 0x1de2715c5f30f2d)) (q (w 0xaa460c4e2d8bb2 0x196c56e4e2f8752 0x38ce2f78b9c9c63 0x1dda71ac1250125) (w 0x2aba71bc6b30782 0x1c146ef4aaf8bde 0xd5c45b4ddf8c36 0x38e60478310916f)))) (q (q (q (w 0xb6a71dc34f0629 0xbe271ec16d0556 0x18f217cc34f0832 0x1df271fc18f1a92) (w 0x10243cc4e41877e 0x186c32a4e438bee 0xbcc1b181809c8b 0x30ec3b14e4785de)) (q (w 0x37a61dc321054e 0x3f422e4e4981f6 0x393611a82189c97 0x1e4a727c0f901b9) (w 0xc7420b4e518bde 0x41c07d83a0882f 0x395613f8a049ca7 0x395e178804b1869))) (q (q (w 0x36be4cc8daf12ad 0xbf272cc6d1125d 0x2c9a72dc2a70636 0x102c4f682fd0d9e) (w 0x1d8c5118b6c964f 0x2c763138b1c96db 0x193425181ad0019 0x1d3c1754e5d8c9e)) (q (w 0x9444ef42eb85ea 0xbd63ca8aa5021e 0xafc72fc2c10019 0x398e213879e9cc3) (w 0xf1420a883d0f89 0x1ac45be483d876a 0x399e0d2864e9ccb 0x15ac2fe4e698cb6)))))) (q (q (q (q (q (w 0x27c41f587889cd7 0x1e141ee8ac09cdb 0x3a40634e6f8f12 0x31e2e085bb022a) (w 0x2b04738c3db0f0d 0x39be73785eb1872 0x15ac52588891691 0x1cea739c6590952)) (q (w 0x39d637d865304c2 0x167a73bc6f90aa1 0x39dc01a85ff0242 0x122c1f8852b1cea) (w 0x12a45258e731112 0x37a444c56b0cb2 0x15dc6924e7381ea 0x14b408380289a4b))) (q (q (w 0x1d8c53187209ceb 0x189c41c4a638502 0xd8c1b280169cef 0x1ab41dc87c49cf3) (w 0x29c273dc7750ef2 0xb2c0064e7d8cbe 0x9140144e7f8592 0xf541eb80289d03)) (q (w 0x3a1615e82ed1d07 0xbc417681031d01 0x3a1e10b86909d03 0xc42744c00900d5) (w 0x111270dc3131c36 0x19ea745c8e50f7a 0xf646454e8d8d2e 0x1da61ab87689d1f)))) (q (q (q (w 0x2d6c45d4e918cca 0xebc49c4b5b82e6 0x6040e584569d27 0xe741cf815f01ea) (w 0x10641a382eb061e 0x3dc4f74e958046 0x138a74ac4191d2a 0x25a74bc4e11aee)) (q (w 0x3a6605d80b9008a 0x33ae2b88ceb0221 0x3a6e41c882b1425 0x122a74ec31d1831) (w 0x2f7c3be4e9f88de 0x3a8e3538b5c9d43 0x3a962dd86770f25 0x18aa753c5d70ee9))) (q (q (w 0x36c1d14ea98d3a 0x1e341d384449d57 0x12d2756c6950e3a 0x11461a4eaf88ea) (w 0x1d746d94eb185e2 0x140c2e54db387b2 0x3ad63698bf09d67 0x3ade29a85430e3d)) (q (w 0x1d542bf806b05e5 0x3aee1d787769d73 0x2c2e007833b1615 0x3af620386eb0f29) (w 0x314a50cc5831431 0x10443ca4ebf869e 0x341c46a44118dba 0x1647034d0793d2))))) (q (q (q (q (w 0x395613c8e549c0f 0x280a760c3270605 0x3b162ec8ec38bae 0x111a763c2bd0ead) (w 0xc9c5564ec981da 0x1adc3c24ecb880a 0x3b3e23884b49d9b 0x2e82628c19118a1)) (q (w 0x18f24f9c6d313e6 0x10143058191157a 0x3b4e35587c49da3 0xbb276ac33d0ec5) (w 0x2dc431583a702ce 0x302a76bc69d0c1a 0xaec40b4ed98af6 0x3b6e2048796902f))) (q (q (w 0x138276ec2290509 0x122a6bbcda11aee 0x2f543ca4edf88d6 0x2974677809097ab) (w 0x31961538c649dc3 0x1fe2542ca850601 0x3172771c4a90cb2 0x3b96375879504b2)) (q (w 0x18aa773c7590f09 0xc020a2c611028a 0x2c2454ee9854e 0x3bb61b1876a9dd7) (w 0x111c226824f0509 0x3bbe1b4876a850b 0x2e1220bc6a7082d 0x1c0364b8587f2)))) (q (q (q (w 0x3bce0cf830e9de3 0xc0277ac57b0b41 0x85c3464ef780ee 0x2b4e56984da9df3) (w 0x3bee3ae83d90f19 0x370a77ec1590301 0x370e1d78ebb1c2a 0x396a418c8311131)) (q (w 0xed43bb4eff880a 0x3c0e5248b0c9e03 0xc4a469c3b511a5 0x3c1615d80870696) (w 0xb5c16f82ad00c1 0xefc18d8bc485bf 0x3c1e2058cdc978b 0x252a784c3d30f11))) (q (q (w 0x38d2785c94d0eb2 0x2ccc01a4e35809a 0x2a9e0268aa69667 0x3b3a726c1591c99) (w 0x99c6ad4ecf8a96 0x3a1e3118e869ab7 0x39a2667c61f199d 0x1d6c52c4e698df6)) (q (w 0x2e2e3098b8a94b3 0x3a32717c32f1c5d 0xcdc6ec4e8d8c1a 0x391e3ad8e469bb3) (w 0x70a75cc74d1d71 0xcbc6e041c3859e 0x9ee0dc827a9b83 0x1c4241ec3c71079)))))))) (q (q (q (q (q (q (q (w 0xa2387c70f0066 0xb1c551471181ee 0x2a8e3508daa858f 0x3402651c6751945) (w 0x6e402e4d018d2e 0x9ee167827a80bb 0x2c9a41ec3bf1079 0x23c2cd4b27855e)) (q (w 0x3c3613780349b57 0x28ca787c01503f1 0x1e746e48f118252 0x3c4e3d0874d0b36) (w 0x137c27085230915 0x264a78bc4bb1e2b 0x12946e44f198eb2 0x3c7613887129e37))) (q (q (w 0x1e7278fc7090f3d 0x10d478f4f218e0e 0xe940af81b29e47 0x1b1a793c3571e4b) (w 0x3ca63a7874b042a 0x166a795c1a3061d 0x39644964f2d810a 0x182c3144e599262)) (q (w 0x1e84788879c9e5f 0x3cce02680dc9e63 0x25c279ac6a712b9 0x1a9c4984f378d4e) (w 0x3cee09484389e73 0x3cf618d832f1209 0x241c4ac84171271 0x36e43ba4f3f92ba)))) (q (q (q (w 0x2dd618d8b749e83 0x141a7a1c4a91b91 0xabc48f4f458a3e 0x11ac5a44f479242) (w 0x5c7a4cda109c2 0x37cc2fe836b06d2 0x193a7a5c6630ad6 0x1b7c7684dbf9b7e)) (q (w 0x3aec5898d949e9b 0x3d463ad89269e9f 0x17dc3cb81190b29 0x5460a882029ea7) (w 0x2d827aac4e51475 0x237c3cd4bd397a6 0x6bc3274f579072 0x37242478b8a9eb3))) (q (q (w 0x3d760d081f49eb7 0x2c4e5f88b131d75 0xa725a9c1a316a5 0x2fcc3904f5f8466) (w 0x3d8e2b685fc9ec3 0xc127b2c07d0019 0x17327b3c40b055e 0x7a400b4f698bc6)) (q (w 0x15a6bbcd7703d3 0x3347b44f6b8252 0x22e045800c9edb 0x11827b7ca750f15) (w 0x109c01a4f718532 0x5426d4f738852 0x3dde33387409eeb 0x1f144fd814b1015))))) (q (q (q (q (w 0xe0c28c80e90d32 0x3aec1db8cdd070a 0x2a241d782af100e 0x22fc4fa88c10fe2) (w 0x1812405c8c90f7a 0x20a466249fb8282 0x1f143e487d10fee 0x23045448b009ef3)) (q (w 0x3df621a80349ef7 0x18346f34f7f886e 0x2f3475d4de78ec6 0x3e0e36f892e9f03) (w 0x1d3c7c2c0d30745 0x19642b587369f0f 0x3e2e09385cc9f13 0x3cca7c6c4b11b91))) (q (q (w 0x1c343d24f33824a 0x3e4600480929f1f 0x193a52bc66114ad 0x3db40144f938cbe) (w 0x13fc10d4f6d89f6 0x1d347b44f958016 0x152c23885049ed3 0x39b673687849f2f)) (q (w 0x17942f38d7f1a61 0x3e6e13482189f33 0x1a44345826b0431 0x1e645d98c5c9f3b) (w 0x3e7e13781b08f33 0x110c07787d1107d 0xb6c2a081190452 0xc0471f81c105ae)))) (q (q (q (w 0x209c62e863f05fa 0x223c52789f51012 0x182c0b9862d110e 0x242221c31d0322) (w 0x3ec7994541808a 0x15ec2e98ef50b96 0x3c44327483f8a9a 0x1a32788c3130ca2)) (q (w 0x197426c4fa193e2 0x385670a8eba9f47 0x3e96122824305d5 0x16642cf857f0121) (w 0x1e843ce84331466 0x167c26786049f4f 0x9c421c8f3b0246 0x1d8a7d4c7a10f3a))) (q (q (w 0x14942b6480b9016 0x202a7d5c6010c0a 0x10144b8480b864e 0x90c1794fad9386) (w 0x3ec66bf87871f5f 0x37a454c3311151 0x295c00c4fb381f2 0x18347544fb583de)) (q (w 0xaa419989d89d53 0x3ee625386529f6f 0xa27ddc6590df2 0xe741cf820f01a6) (w 0xe740938e489f7b 0x1bd401a4e498746 0x8b47064fbf8de6 0x1e5455288a69c1b)))))) (q (q (q (q (q (w 0x3f0e20c830e9f83 0x18345b8869d146d 0x91429086cc946f 0x1d445e3868d1412) (w 0xf741ed80289f8b 0xf441e7802887bb 0x3f2630989d89f8f 0x1e127e5cab117c9)) (q (w 0xfa41794fcd8e9a 0x3f3e3aa874d02fa 0xd27e5cfcb11c1 0x15242fe4fd18426) (w 0x202e1fc880a9fa7 0x39ea7eac01709b5 0x17cc3e889df1d8a 0x2a241db8797154a))) (q (q (w 0x22fc5338db51182 0x1f6c3e88e7a9d8b 0x16fa3edc40f076e 0x36d476287db0db6) (w 0x230445f8a8914ce 0x22ec3058a908fb7 0x1e143608d7e9cf7 0x1a5c4cd4ec58f12)) (q (w 0x1b7c3dc8b809faf 0x2fb453688ca8f73 0x3f663ac875694db 0x384c07885190071) (w 0x2d7c4f48e0f05b2 0x2a243de82fd05fe 0x237c4728823176a 0xc6c153879511c2)))) (q (q (q (w 0xcb449d4039877e 0xc9c4754fdb867e 0x1da27edcfdb11da 0xf6c2aa47698cd2) (w 0x111456682d68aab 0x392402a83a2959b 0x1d343aa87870472 0x4b47004fdd87b6)) (q (w 0x214446a844716be 0x3b46c04e01877e 0x27a45af822b05ea 0x23544708dfd088e) (w 0xe2115c3bf10a2 0xe620286350c2a 0x172c06984fb0051 0x14ac01442f58b9a))) (q (q (w 0xf841ef80289b03 0x29bc5968ad687bf 0xaec78280871a2e 0x3f7e0d3831287c3) (w 0x104a7f0c06905dd 0xa5464144138dce 0x320e1b4845908b6 0xb2414f86b70435)) (q (w 0x3ec729839f04be 0x394e296823f0052 0x47c16585e101bd 0xa411c83a1073a) (w 0x14b4729845d0202 0x3f8e148873a9ca7 0x157c2a883f109b5 0x2cd63ae8b349fcb))))) (q (q (q (q (w 0x3f9e385870d0069 0x2cca7f4c5470965 0x6027f5c64f035e 0x30d40358fed8046) (w 0x3fc62b685fe9fdf 0x16827f9c10500d5 0x3d827fac1af1a9a 0xd247ef4f618d32)) (q (w 0xa0462d4ff78576 0xaec1a48c529ff3 0x3ff63fb87c89ff7 0x1cfc39b823f0539) (w 0x1c1438180349fff 0x1a5c65d862aa003 0x4016131873ca007 0x196c803cf111d7d))) (q (q (w 0xe7a804c1a7069e 0x12bc32a500b8832 0x108c2108d4ca01b 0x10ac2168034a01f) (w 0x111a809c4b12023 0x12bc0065015877e 0x40660418314a02f 0x7ba7dcc70b1f71)) (q (w 0x128c4e9501b851e 0x10dc01a501d8cc2 0x1e7e37f879ea03f 0xc5604383510629) (w 0x1e843ce84371465 0xe12810c0870b3e 0x28cc2cf46798cf2 0x2fb434b8cbaa047)))) (q (q (q (w 0x409e03f8374a04b 0x33ea814c33d1a31 0x5fc1754cfb8182 0xccc5e689eaa057) (w 0x3d760bd8f5ca05b 0x3f8601483df1fc1 0x38463ae82bd1c21 0x40be1f486c31999)) (q (w 0x40c614d865b03ed 0x40ce0c786e30c79 0xe92759c5811d65 0x29943b150358596) (w 0xcbc0e24a6598ba 0x9c1f9503782e6 0x13404b5039804a 0x9b421e503b824a))) (q (q (w 0x4a409283a4a07b 0x3e167418f84a07f 0xaf434686b90aba 0x34c08183a2a083) (w 0x24bc4e58b6ca087 0x4116499891f1262 0x1aa823cbed1219 0x412617682f306c2)) (q (w 0x2c24585230bf9 0x23846048630a097 0x413e30f8756a09b 0x253449a82a70885) (w 0x18b2221c9b31236 0x288c65250519812 0x389c5758ca29447 0x2bae4dc89b1138a))))))) (q (q (q (q (q (q (w 0x328c49781731229 0xbb2829cc1b0c5a 0x184c54a5055868e 0x184c31e50578da2) (w 0x2e407e806ca0b3 0xaa457c505b816e 0x414e561905295f3 0x257282ec0f701b9)) (q (w 0x49c2e7505f8506 0x9c4134868ca0c3 0x247476a8976a0c7 0x243c76a8968a0cb) (w 0x221c52783eea0cf 0x270c4a78ca50322 0x24744e489b5137a 0x26b4680896ca0d3))) (q (q (w 0x4192680c913135e 0xbb2511c9c91446 0x3f6c3b150658632 0x26ec34b89c09fb7) (w 0x8440b2506b990e 0x41be0a08e98a0db 0x26164c285a31341 0x91a838c3271555)) (q (w 0x5f4123507382f2 0xc741df8c18a0eb 0x26d44bb8caf054e 0x32be49b894f123a) (w 0x1336266846b0911 0x134e26985230919 0x26fa652cca51391 0x321c3bb50778506)))) (q (q (q (w 0x26ec5b589c0990f 0x2a9c82e80ba96d7 0x235c75d505d809a 0x41e6314888d12aa) (w 0x1f1e1f8904b0f8d 0x2cd2825c0f91e65 0x272c4e8507b8576 0x252c18d897293a3)) (q (w 0x6441f749d193a2 0x41fe06d800ca0fb 0xbba6f8c65f1be1 0xefc6e0508186c2) (w 0x25a42d18964a107 0x421e1ab876aa10b 0xbc27c1cf831259 0x405c2ce42f18576))) (q (q (w 0x422e0198438a113 0x42364b78e2712d9 0x23c25d5c2a91755 0x42464bc908f8b4a) (w 0x2ecc5c55093930e 0x25046d7890ea12b 0x246c02e89349b5f 0x24da02ec9611392)) (q (w 0x345448d4d5f9abe 0x425e4dd894d1366 0x26c284ccbb31c4d 0x41de4e389c520ee) (w 0x426e3b182a902dd 0x49c00685830b99 0x427e1938762a13b 0x42864d185a71201))))) (q (q (q (q (w 0x245c4b88dff1261 0x2a243bb86a71292 0x3a0c1794dff91be 0x3ec09380dca147) (w 0x2a243ba8b6aa14b 0x16042e94b6b9586 0x1f1c5a48009214a 0x306c5ae50a587e2)) (q (w 0x1e046bf82cc96bb 0x271475189be8f03 0x49c44285d2a14f 0x41ac5b550a98062) (w 0x10fe019843e96d7 0x246a802c2712009 0x25344d989c513ee 0x15c00649f792c2))) (q (q (w 0xed41d78922a157 0xd431181daa15b 0xd2c17641db841a 0x42c60b2800ca15f) (w 0xbc2859c2710f39 0xc421f42f18692 0x41408382f2887f 0x2654713898aa16b)) (q (w 0x70c49350b7931a 0x42ee4aa89952173 0x397a85ec5e30051 0xd2615c7571856) (w 0x140438b4e5f8252 0x43065a487c6a17f 0x2302851c2bd2145 0x28543b15053a0a6)))) (q (q (q (w 0x1e72861d06b142b 0x42aa862cc7b1466 0x60a863c7530c46 0x414c66f50c98592) (w 0x432e73f875699bf 0x10cc01a86fd0aa1 0x154401a50cd8862 0x91c802872f219f)) (q (w 0x414447090b68e5f 0x27f439781671836 0x3641cc838f0052 0xfdc23e85d30bc6) (w 0x11ac26990cd0b02 0x196485290c108da 0x1cbe3e38529091a 0x26da828c20f0d21))) (q (q (w 0x22b439089c116c2 0x18a44468ac311ae 0x91c13a906b219b 0x19b460d875f02fe) (w 0x1544367870b0eae 0xe3c1cc8431006a 0x43462c085d3072e 0x4136511904d0f29)) (q (w 0x24644df89f312e5 0x59c82689c71372 0xa8c7f282470d9e 0xfdc2158419006a) (w 0x1dd44c94fe5a0d6 0x41ac318888d11ae 0x26e430690a6a09b 0x91c0b3904ca14f)))))) (q (q (q (q (q (w 0x2e2826c43d04c6 0xbac123806b08a2 0x1d8c53590a0a1a7 0x434c17480b719aa) (w 0x154436787570ebe 0x413420d8c57006a 0x19847f28599012e 0xe3c1cc800907ee)) (q (w 0x429c2c085d3072e 0x237c55d4a6ba1a2 0x2dac4d989c11392 0x43445358c1b16ba) (w 0x11f483585e30052 0x11ac23685d507ee 0x1354269872f08de 0x42a43e38529091a))) (q (q (w 0x178485290c10b02 0xe642e9472f8f8e 0x11bc23685810d22 0x4294860872f14d7) (w 0x9a413182468e5f 0x3f9615e90c89577 0x91c3ab875b0305 0xe641c783970052)) (q (w 0x107c15185d301f6 0xe5e2c0800b0862 0xa4826c0d30ba5 0x2dac4499096a143) (w 0x41a48358c1b16ba 0x17546058e7120d3 0x39c62c083972142 0x1d64867842b20d1)))) (q (q (q (w 0x19741cb870f1ce2 0x123426986630cd2 0x1f1c29485d508fa 0x11bc235846d0e5e) (w 0x430453585812152 0x1b7c4db4397a14a 0x1b4c4d6446d935e 0x30c2236c46d0daa)) (q (w 0x27da397c77916c2 0x25344ba832b07f2 0x1f1e4b089c51236 0x1cf24fbcb490bf9) (w 0x5cc49a4a6b8526 0x256c1ff896e9ce3 0x251c6698c90a0d3 0x32944ed8b6099a7))) (q (q (w 0x2532652c9bd1392 0x247a84bc9610816 0x29aa4e5c9cb13a2 0x168c4774a6b8df6) (w 0x5046b848ef91e6 0x4296205893ea143 0x372854c35d0171 0xd2860c5cf1a1a)) (q (w 0x4326187800d0352 0x3260fcc1f1e8d 0x409c0064f479a82 0xa2813c317061e) (w 0x3d1e06680d71e8e 0x433e311820d0d21 0x43463118fd10d19 0x35c2869c3b50711))))) (q (q (q (q (w 0x101449c50d58272 0xa0c4c550d792a2 0x274482250d9931e 0x25d4141897093a3) (w 0x35c006504592da 0xbc38b8f4681af 0x340ce81649e8f 0xce447550db8412)) (q (w 0x9ac34850dd8642 0x43644c950df8d16 0xdcc46250d9932a 0x438e1fc8966a1c3) (w 0x1d8a872c0450019 0x333c006416f82de 0x438c49f4ccf806a 0x25c41fc8948a1c7))) (q (q (w 0x3ff67fe8176a1cf 0x2832725c1031c95 0xc5a874c75519a2 0x18da875c7550352) (w 0xefc4a8463781f2 0xe1412a8202a1db 0x31dc4c850ef8712 0x16962d288faa1e3)) (q (w 0x43ae01a90eb0019 0x42c63468f0d2161 0x1732879c5010b95 0x167a7a3d0f31e8e) (w 0x412e2bd85cd2096 0xfca029c0f900a5 0xd2417650f5847a 0x35144b850f78576)))) (q (q (q (w 0xa2e14582469a8b 0x173a686cd0d0b9d 0x10144a850f9824a 0x43f632485a0a1f7) (w 0x43fe4ac83ff12d9 0x326a9cd5312c5 0x70c4975101809a 0x70c498510392b6)) (q (w 0x160c875510592ba 0x441e34c8720a1d7 0x25ea226c0ed0899 0xde647783790b4e) (w 0x172a477c73508bd 0xcf449d497b8af6 0x1d8c884c90d0656 0x25744038970a217))) (q (q (w 0x1de43ba8c310d32 0x443e0418034a21b 0x43b685690ed1241 0x2432617c191185d) (w 0x444e3b19111867a 0x1aa88ac7550b95 0x445e17982ed06ca 0x38ba88cc28118e1)) (q (w 0x24344b389270d4e 0x370e3538dc2a237 0x244c4b688bb1259 0x3cfe79f8920a23b) (w 0x2f6686f90f317b1 0x16964c085a51339 0xca42058bb913d9 0x23a448f81910daa)))))))))) (q (q (q (q (q (q (w 0x70c498892d1206 0x27b418e8bb89303 0x253484b81910daa 0x26cc4e0891b126a) (w 0x3cfa5dccc1f12c2 0x260660f8bb91302 0x32425dcc1af061d 0x43e40494f3f9812)) (q (w 0x43e6369895aa12f 0x447e34590df0e2d 0x44864be85a31331 0x2522836d06d0069) (w 0x3642e751238da6 0x449e26985fca24b 0x252a511ca23138d 0x2bae4b98aeb080a))) (q (q (w 0x259c4c68f4d127d 0x28127a6c98b121a 0x6a483651299dca 0x2e1c651512b806a) (w 0x44b60af8654970f 0x2e82897ca89190d 0x85c1d251318da2 0x44d61df8c72a267)) (q (w 0x44de4b684051289 0x31e27d6cfad1291 0x39c448d5139854e 0x44ee0e882729ce3) (w 0x59289ec65d0911 0x34e4836513f8416 0x2a5a836c2c90c3e 0x2a1254bcb9d0da6)))) (q (q (q (w 0x450618e800f00ea 0xd48a1c0d90749 0x251c202896ea28b 0x26e45c389c4a28f) (w 0x27464e890c2970f 0x1cf2861c46d0f25 0xb248995149853a 0x2cde1648b36a267)) (q (w 0x452e4b78b0d128d 0x24628a6c2610ca9 0x44ec123514f82e6 0x10144b9513b840e) (w 0x81c145494b9296 0x452c5ce8fac8517 0xf3c14551518f2e 0x4556741839ca2a7))) (q (q (w 0x44da8abc261048d 0x299c56287970dbe 0x24328acc763117e 0x4576493915b82e6) (w 0x24fa8afc405123d 0x18344dd51618656 0x1e4c36f914aa2c7 0xe4c7f28246a297)) (q (w 0x4596149845c9fcb 0xa2e7e3828b0051 0x459e1ce825f08b1 0x34d66488d351229) (w 0x24ba8a6c2652299 0x34d66048d351922 0xaf41e6835f22cd 0x34d669a88d4a2d3))))) (q (q (q (q (w 0x60c33784850515 0xd6484b428b8016 0x455e1339156a2d7 0x2d028b6c6630919) (w 0x4094493516f8eb2 0x45c6486898d12ce 0x1e8a8b9ca1f185d 0x8d48aa51758dfa)) (q (w 0x1542851d0a3057a 0x64449f51558ac6 0xccc5e65177921a 0x3a0c15e9116a2f3) (w 0x1d542e28d2ea2f7 0x45fe3bc8992a2fb 0x266c4a0819120b1 0x24e28c0c90f1332))) (q (q (w 0x258c4ac89511646 0x32dc6a9518392b6 0x455e8ab81b2996f 0xc48c2c1211f55) (w 0x428c66f8442a30f 0x288c5758a7d0146 0x2a9c1bb89fb0cce 0x272a575c5810ba6)) (q (w 0xa2489d83d51f8e 0x154446080350ec6 0x41dc336870f16d6 0x372476c859f15d6) (w 0x121c2ea839708fa 0x174c06c848d09a6 0x178c01490511836 0x3a7c1f8848b0b02)))) (q (q (q (w 0x3382575d1270a52 0xefc4994cdfa0a6 0x264c66f8b8712e6 0x3d341a5830e970f) (w 0x8d48ab86050286 0x2e1c74182bd073a 0x134c1cb847d1446 0x41442e980d90016)) (q (w 0x122c2c085e30052 0x12343338e9f07e2 0x43c2511d1270a52 0x134c5118b8793f6) (w 0x2d744c94a2395d6 0x11f48288a2320d6 0xa41f88e9f0baa 0x288e89385290bc6))) (q (q (w 0x37606e811f0c09 0x174c00484d31446 0x122c2c085e307e2 0xd2511d1270a52) (w 0x429a3cfd1750f3e 0x27463af8c0b13a2 0x235c62e8b611359 0x18a4443888d149e)) (q (w 0x1e940f786cf0312 0xaf41b0839d0466 0x43c44e88e8302fe 0x41ac60d80291326) (w 0x41443cf866d170e 0x3a7c2ea847d01b2 0x174c24684d509a6 0x31ec2f1802907e2)))))) (q (q (q (w 0x122c2c084871446 0x3741cb91270a52 0x134c1f885d30bc6 0x14a424585810012) (w 0x9d486644d5a24e 0x224c31e818904e6 0x32945b5846d1a02 0x1e7e387906b1836)) (q (w 0x81c3cf91690515 0x41443878551006a 0x174c2f180d90052 0x121c2ea839708fa) (w 0x16042698e9f07e2 0x1354334916d0916 0xa2e8938529091a 0xfc42e985e301b9))) (q (q (w 0x122c2c0800909a6 0xa2c89380dd8a52 0x449c2f083970f42 0x1dd479f88d48517) (w 0xa4828898d20d6 0x123432c89930bc6 0x175423e83f11d3e 0x37489385290516)) (w 0x37689385e1224e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(8,812168459339776419804129820712),(16,224855228514332),(22,222656339492894),(28,314474552710824718271183757351),(39,819753549076562071),(41,851282596168188059),(46,76776087785508279439130748),(61,421968579764885573702909716409178833223698),(69,968380583385489559),(88,57732997009081030029770888),(99,57491017589530227767376192838092308498),(107,986394981894971547),(110,129758010237125),(135,210015244001311),(136,1720444882751512638),(137,1270064574820999191),(141,115463853326510728799469599),(149,8080543203479021412502),(162,195720317820963),(168,10994736877532027912235),(169,1342130966160039973),(170,1032474335145509418911721095203),(176,855787295844130979),(183,4464382312605236477972),(225,1080956278068961333),(233,12953542825),(237,71335294313361752313847966),(244,101716705083529),(271,1342104578082299938),(274,114859537981652103437107245),(277,126941897095516477280682037),(297,1342104577746755623),(299,14765531289),(317,9150157052351189786665),(321,69827377897575),(322,6491123774564741343056225133461536),(325,1062977620600905925),(336,1080969476504428716),(348,118779101842672837326028818),(355,968378385838825619),(358,604183051228544081255485161618),(362,9298082356639026282652),(367,762654482295209178314668474392),(373,846777897163456660),(376,9002835366219215044756),(378,8670960626972128403628),(380,1040437629345521833),(394,7932969250889076621465),(444,1117010368755073145),(445,132505916776608),(456,14362042451),(472,581901641568073349944506171554),(475,1711436585461309485),(485,37479504601416623416770588),(494,139101912670395),(495,112163139592373),(496,64987179264699844814872729),(503,1612350796187099174),(504,1663173),(509,23576488745471612922642450),(518,8892402629995650359469),(520,1720444884227645487),(521,1751970081485447198),(523,37783101291020471216021545),(543,1144028117624897718),(545,623991299749885082857206480954),(550,96717496956335008839499805),(551,131954281685163),(562,12175256455500821782597),(566,1080992568865448047),(607,229253677752355),(613,93696436745360302324047897),(614,15637995717),(617,15638077637),(646,12765570287405265166362),(647,7343049350197241128486661276581930),(651,1603420571739988004),(670,418884248469340187),(672,819742003801809045),(682,9335110951675620638893),(686,132507057873052),(691,13893165216),(706,119861130453155),(722,1080981571736109168),(729,209465488818238),(735,1720444884026613839),(762,1607854893543809118),(764,3505286745255513014302),(780,139104597401793),(795,869299194036461723),(828,14056698240332883968026),(836,8670992152169519866010),(855,968380035038912648),(858,37480832969676653955743772),(866,138554573168874),(867,71939757254703061325463722),(886,9187577547976674386109),(903,1144046262788374758),(904,112161730027669),(919,14020579443897663463516),(932,231453774987314),(948,1121530461124223145),(960,42041419738501363254889424567108124818),(972,4685968447312394436646),(979,213859441066002),(980,563016481458847800),(981,216058464321554),(982,26374594578),(983,218257487577106),(984,222655534088210),(985,220457182003228),(986,224855362748446),(987,4612194985665668808784),(988,572015983461122086),(989,3481897),(990,3547457),(991,208915598319661),(993,3252489),(994,213310356422684),(995,623996741687014832859635843196),(996,217708402933788),(997,220457316237342),(998,222656205258780),(999,124825206662251983023669283),(1000,213860246470686),(1001,3416427),(1002,217708537167902),(1003,130869835760325128897200163),(1004,233103042428978),(1005,13909417057456738754619),(1006,127244054529256658508742681),(1007,3252501),(1009,11585253370320728318002),(1010,3219739),(1014,594269556538370445468379701408),(1015,3383643),(1016,3416379),(1017,14314907612571175788578),(1018,3219749),(1019,3252517),(1020,1085496718383702214),(1022,3252519),(1026,3449129),(1027,1711436584052072507),(1028,3547433),(1029,4612231016109069262903),(1030,3219755),(1032,17614096474918247351157474233877225490),(1035,1121500773102297254),(1038,3416411),(1040,119855291031639),(1041,3449141),(1043,3547445),(1044,107605171330660042675683368),(1046,120960239280281),(1048,13245014476742516326422),(1051,3383611),(1052,229254751731762),(1054,309507981736482249234144673822),(1055,8818530073762952954042),(1056,3219773),(1057,1711436585125912645),(1058,3219787),(1059,1040449725583925415),(1061,1139516821147672730),(1065,8634062628077853696147),(1066,3219805),(1068,3219781),(1069,1062978720179642575),(1071,3252551),(1073,3481929),(1074,3187019),(1075,72846340961481333518287016),(1079,2804202365918799691794),(1080,3383639),(1081,3449175),(1083,1603350193733214249),(1084,11474167581912007639088),(1085,8892389116999288766630),(1086,37783101291024319775170601),(1087,418884248469340188),(1089,1071985919098699949),(1090,128656686538949),(1092,132506655056073),(1093,7121289990348714778777),(1094,3481957),(1096,1085498367650930864),(1098,136905372475561),(1099,15532428756830967447588),(1101,107900798860221099312390203),(1102,7416419872882147139732),(1104,3481963),(1105,59153221953302241545503543683191128092),(1106,71032730817084561135534275),(1107,33854018603831621241389086),(1108,11363487116369768685587),(1112,8781690634858913194150),(1113,1121502422638174372),(1114,242661032745497172557686931464),(1115,136905372393641),(1116,96716463916148333144834089),(1117,1387144423317872681),(1118,1121530463137636536),(1121,12080996517),(1122,73751264213560905136619668),(1125,11363757331797856657449),(1126,76171182144862937689981130),(1128,1121523314097201315),(1129,37782916625420250870333460),(1133,93090719474970923953963037),(1134,4612194957624632320041),(1143,72846377755878194171805856),(1150,1765463285496799278),(1189,9150449851752474673215),(1213,120960977658058),(1216,5111761500859175565757355905974399),(1218,1135024767264325753),(1253,9150449851756031451193),(1254,604172774547402601065673072697),(1255,6715371514092491055158),(1257,8560329690579088072873),(1258,1044962121572991145),(1259,14430134434),(1260,544989436484976690),(1261,3121509),(1262,8523251546600273944726),(1263,215509513912350),(1264,2877989338365145890834),(1265,31133049939862585220587543),(1266,68312389428000567644946627),(1267,127008023134409),(1268,1711436585125814325),(1269,1711436585461358645),(1270,1720444884026351671),(1271,869299194237984922),(1272,139104127639708),(1273,38387564223372722646269993),(1274,3383607),(1275,13960257730),(1276,1103502317913997466),(1277,13960224921),(1278,1062978719374139562),(1279,15504007314),(1280,167680623869980),(1281,216059135492124),(1282,2878034374362090684444),(1283,8781708649255677542556),(1284,1139541013624758459),(1285,139103053766828),(1286,14698569890),(1287,1099007517198532786),(1288,93695551328666912121307177),(1289,93694961032856553415655449),(1290,544994935116955704),(1291,7121289991998116454554),(1292,120960977428627),(1293,140203705983135),(1294,3481959),(1295,2941239),(1296,1720444883556851791),(1298,17114734799),(1299,140201558532283),(1300,990912327229857971),(1301,139104597156043),(1302,1053937981860438183),(1303,130305752391836),(1304,1630363545428901930),(1305,131404995747998),(1306,3383659),(1307,563010433741979690),(1308,4612181473215237333045),(1309,1630371791967707210),(1310,1121520566123536562),(1311,132507192058014),(1312,1085495069048692899),(1313,1630365194897940522),(1314,136905372377257),(1315,1139515171880214682),(1316,115757045584086491657052185),(1317,8560329699926614810820),(1318,195720318345252),(1319,3383655),(1320,11363757331797856657444),(1321,139104060186805),(1322,1121496924677259414),(1323,8523413693780588830886),(1324,136904768495797),(1325,4685981958111276711986),(1326,136905573802167),(1327,195719982514212),(1328,13208364209366475857993),(1329,36574175502958527894716457),(1330,544996034964029478),(1331,3383679),(1332,3137913),(1333,8892393620047616549039),(1334,37783101309035419548426281),(1335,869295345343127705),(1336,136904768397481),(1337,4464364296557258113044),(1338,139101912703165),(1339,94903075195733588503314474),(1340,869295893421129864),(1341,8892199941622528811161),(1342,16174882976),(1343,869299193969549462),(1344,34156102471260893316792361),(1345,1148524020402397338),(1346,138665908974841367788668502024),(1347,229256563753020),(1348,3416445),(1349,1040449725517029526),(1350,140203907670206),(1351,1121530463137570985),(1352,169881123831858),(1353,1121500773102297238),(1354,4464607518428148195369),(1355,4685981960860928294960),(1356,869297544769233046),(1357,9187383865151929393302),(1358,8892199942722040438944),(1359,968384434159239314),(1360,1603350194404778020),(1361,195720250826797),(1362,210015244378174),(1363,100065961246871),(1364,27649843256),(1365,25703686200),(1366,572023680512016440),(1367,38387859294705713217495081),(1368,3449209),(1369,16712007891),(1370,73751411801025943231070356),(1371,127008023060630),(1372,136905574195401),(1373,8707723493685574607012),(1374,197370860912702),(1375,4686017992406457630776),(1376,139104396091548),(1377,3416421),(1378,572023680512278584),(1379,3416373),(1380,16711688373),(1381,210015244394575),(1382,160950945671164982053787009060),(1383,16711590041),(1384,16711606453),(1385,886427939687426135477235540066),(1386,136905574195431),(1387,113262516822174),(1388,8781695141208057897161),(1389,17114652879),(1390,8781695141208057634985),(1391,1612358493171146790),(1392,196819494158374),(1393,196819964190790),(1394,1612358493171146822),(1395,14056689230934203318292),(1396,37782326334113491792052260),(1398,1720444883556876367),(1399,1139544860908855477),(1400,544992184458739750),(1401,11363446581224343371796),(1402,14698602646),(1403,71939794188723605458084010),(1404,11585118262331840045082),(1405,950363987597811866),(1406,8892199941622327484576),(1407,1711436585461309493),(1408,1711436585461358651),(1409,13208364209366475923529),(1410,8707854108522142318788),(1411,23576414949485369715179550),(1412,486442641329258546),(1413,89464679944441726964629529),(1414,1720444882952658999),(1415,2924855),(1416,17114734827),(1417,4686036005156035239995),(1418,210564866211932),(1419,1071985919501590726),(1420,14765646023),(1421,27918278712),(1422,11363685296194319745077),(1423,1071984270166999079),(1424,1071984270165958695),(1425,14093884488297558319159),(1426,8523224525002509672598),(1427,7748648061243099940566988172492855),(1428,1076430138050854968),(1429,8892375605650315206863),(1430,118211393167510),(1431,6789226075724801400982),(1432,70124486727690471777525896),(1433,71939646596776409353797790),(1434,9334921797192333541524),(1435,1058450378654703779),(1436,905329639316201622),(1437,17114341559),(1438,1085495067438309552),(1439,869298093987979415),(1440,1139544861982810305),(1441,1139544860841746589),(1442,1139544862318354625),(1443,8892375605649106927791),(1444,14832672962),(1445,1071984270166769859),(1446,130307833176236),(1447,17114390721),(1448,16980123805),(1449,7121298996998348071081),(1450,1040435979809480854),(1451,70126220762173494508462216),(1452,38388006954229444257472567),(1453,3984938108422833217577),(1455,1711436584052072501),(1456,208915598762076),(1457,11363739320698083385380),(1458,11806208973589176557600),(1459,6166585413865649138679527527186440),(1460,11437260579666835972118),(1462,544997684500004920),(1463,38387453335714659312222246),(1464,208915598762044),(1465,13208332681418425950249),(1466,93694149362605961423241238),(1467,767549120891854861372280422425),(1468,1711436585058926652),(1469,1751948089373245458),(1470,1603340847549096009),(1471,7121289989799294664864),(1472,1612358492768493606),(1473,107605761626473150496022564),(1474,11437274092115052650518),(1475,136353804845249),(1476,209464213651492),(1477,1612358492768493638),(1478,486442641329111076),(1479,195720318378020),(1480,544994935116857380),(1481,139104597270716),(1482,1044962120432017571),(1483,8781690634857772146851),(1484,9187302805307043135638),(1485,8080624266071344644251),(1486,1720444884228071518),(1487,11364045560524539576356),(1488,13577312605488510672937),(1489,936859232539041861),(1490,11363464596172608708628),(1491,128658297348243),(1492,227055728476210),(1493,11584848046354197815322),(1494,1612349146650828835),(1495,28714792440736857998065692),(1496,3449191),(1497,3137895),(1498,3449143),(1499,1724940786870951977),(1500,8523251547150365376687),(1501,314464276250909056229360156710),(1502,13208364209366475661353),(1503,195728975347780),(1504,1603335347977494569),(1505,1603340847884443689),(1506,11363757335096324431908),(1507,1071985917487964323),(1508,1612350796187099206),(1509,11363464596172608782377),(1510,25569468472),(1511,563016480049299512),(1512,563016481123303480),(1513,4686036005155968368732),(1514,4686036005154961473596),(1515,855787295844245658),(1516,42207857228854686786719679103767298250),(1517,15532644931812305838116),(1518,3137905),(1519,3121511),(1520,108208232837426736717086790),(1521,136905574195369),(1522,206716306726965),(1523,1711436584052023349),(1524,230905831194684),(1525,1711436585461702748),(1526,1603343596931948585),(1527,1612349146651091017),(1528,1720444884026400827),(1529,3481969),(1530,8781695141208057520291),(1531,17114734823),(1532,128651249983597),(1533,210019539738734),(1534,58337681405927365620793497),(1535,1062978719843696751),(1536,1657393389933281360),(1537,37782326356634788598030358),(1538,38388006873149807222235158),(1539,77077802515405090885845150),(1540,3449189),(1541,1099002567986733239),(1542,17114685671),(1543,13577312604387119996969),(1544,1891580570220855356),(1545,13245041498890372005926),(1546,11363464597822077575204),(1547,139102986444981),(1548,32644797429120939409686569),(1549,15705358435),(1550,8634067138824441004186),(1551,102266796671027),(1552,9408924972659376513193),(1553,1148557009912471767),(1554,118211594412191),(1555,8486470661089399423126),(1556,114852565035841494197010497),(1557,9003069578141601644725),(1558,16980582632),(1559,11437445232199628939305),(1560,8633941019887496151101),(1561,136902687924377),(1562,73751264213560904868102290),(1563,923343489412317364),(1564,16980353196),(1565,544968543952085028),(1566,1076488965346123938),(1567,1720444882482872351),(1568,1720444882482815007),(1569,9335151491219226722459),(1570,1139544860909068498),(1571,131957302050973),(1572,1720444882952609847),(1573,14094177265709348806750),(1574,14094177263506634424379),(1575,11585127268431583174682),(1576,15532653962653879164969),(1577,8523251547150365376681),(1578,13135541006139197554724),(1579,114362162864313),(1580,4612194985665668710460),(1581,4612194985665668546608),(1582,196819964190758),(1583,136904768495785),(1584,14630445139),(1585,16107151469),(1586,11437373172956055117849),(1587,1139547610761666747),(1588,208919893876844),(1589,136902688047273),(1590,918833841128644764),(1591,8892199941072571670681),(1592,563012083210747952),(1593,1711436585461702716),(1594,905331286368460871),(1595,14362542201),(1596,4169446090902021226537),(1597,14698602694),(1598,1099002568590942386),(1599,118211594494147),(1600,881445951957044213214049804316),(1601,75263786650731685355159721),(1602,8560226109437932544153),(1603,1711499815500619836),(1604,8670825501939333480623),(1605,855787295844245674),(1606,1720444883825385566),(1607,14362935417),(1608,195720318378052),(1609,8892402627248079315142),(1610,127008023060649),(1611,9335151485721735815352),(1612,16912359533),(1613,229256563884092),(1614,210564866211900),(1615,126452360945775),(1616,83568722632727),(1617,1603407919570575428),(1619,109411956125732189210689610),(1620,12080865429),(1621,15704399981),(1622,139104597401788),(1623,5152311464786228842970836133462141),(1624,3252549),(1625,22971951976621062603735068),(1626,14428987415),(1627,9371810782839703068731),(1628,1085498365570457769),(1629,13171484235866900537385),(1630,968387181260513431),(1631,1040449725516857497),(1632,8892402629447102578844),(1633,93091900048575593386844185),(1634,7464694291124310845380987174928431),(1635,1711436584051974173),(1636,72846562340430663319314588),(1637,1067481766225600674),(1638,139104060145845),(1639,71939609590682877617750162),(1640,8818561578617231671459),(1641,13135135722857952739382),(1642,819747501359702073),(1643,71939757254703061325463715),(1644,96718677547955176495046704),(1645,8781713157803979694253),(1646,11437260581316170539046),(1649,445899247150415890),(1650,1878054926186668085),(1651,1884259),(1652,229263610101810),(1653,4685914397519326462002),(1654,38387010757986372278476850),(1655,136905573802137),(1656,8744621485983115149468),(1657,1603340298128564265),(1658,136905574113481),(1659,104575551794423932041486355),(1660,152287461081116),(1661,27505866598602031528951835),(1662,136905573720217),(1663,1121530463808970936),(1665,206716306628649),(1666,38386272807148185243189276),(1667,563009331411722281),(1668,11437553315291949621270),(1669,586854307718535750471763902618),(1670,990912328505049247),(1671,181974275031068),(1672,13577312605486631624745),(1673,27506124907062259125338139),(1674,13208440772759499759657),(1675,7932955736791659724953),(1676,96718234826099057001693225),(1677,31132717844412317951049746),(1678,1878054926790713394),(1679,118211594346649),(1680,4464621033075992297528),(1681,1720444882952609823),(1682,218259165700130),(1683,1612398076529352807),(1684,14093884491596093153335),(1685,11363739317399145783337),(1686,14093884491596361588791),(1687,855786745484386458),(1688,1139544861915447452),(1689,8154307660125851435165),(1690,14057472925446804701252),(1691,13355938164155175510058),(1692,1040444774828761246),(1693,1630363545428926506),(1694,170980635459634),(1695,14430126103),(1696,1071986469458256035),(1697,128657222557782),(1698,8855473088856519991360),(1699,11585406543835483824178),(1700,10920972421984172711972),(1701,120960977616923),(1702,1040449724778659998),(1703,1040449725517078678),(1704,8523364151435908800665),(1705,9371810782839703584831),(1706,139104932602009),(1707,93699684065875466513735730),(1708,125736218285663139643449394),(1709,102266125508775),(1710,8892402627248079429833),(1711,9372026982009962094644),(1712,8855473082259450224692),(1713,4612100382032457539625),(1714,120410953146521),(1715,90069069184355891866329122),(1716,544968544220520489),(1717,136905372786872),(1718,8892393620597372362925),(1719,2804103272982229721106),(1720,132505916743840),(1721,131956831412335),(1722,933445176447453751115191377970),(1723,338961285152716275350657272241308573245592),(1724,208915598368813),(1725,113262651236535),(1726,1085495067035615368),(1727,139101912670389),(1728,130305349746844),(1729,11363613216609780801565),(1730,10920724722354997215240),(1731,8781690634857772146863),(1732,2877899259225504448536),(1733,31133049908326391303356434),(1734,104575551798932480008347677),(1735,1099007515788984483),(1736,1099007515789025443),(1737,1053954476615459010),(1738,1720444882952659003),(1739,231454110531634),(1740,13020618931),(1741,14462634706242028232770),(1742,115158117364035134364770354),(1743,3121463),(1744,9187564030580252770440),(1745,15532428756830967447572),(1746,138554371817629),(1747,563016477834649641),(1748,107606351922292306368372777),(1749,118211594346655),(1750,1612349146650714147),(1751,6288116494234483464275679225823288),(1752,10920972421984172711944),(1753,1139531664554631277),(1754,1720444884227678255),(1755,7084410014100092207259),(1756,209463542431794),(1757,869299194305052831),(1758,17114341563),(1759,5050909320591770751523452421161126),(1760,34156139193601260115107881),(1761,4612194960923368546345),(1762,413832544966538669154628069132443368849432),(1763,1720444884228071486),(1764,16443433158),(1765,230905831325756),(1766,139103053553853),(1767,14765654049),(1768,16712007859),(1769,89464679908407982143356964),(1770,136905573605529),(1771,26106159122),(1772,544994935116832809),(1773,869298094524989593),(1774,93696436785893249061896230),(1775,1062978720179380399),(1776,115463853326510728799469615),(1777,7121298999197572677802),(1778,9334921800491271078058),(1779,544994384287301682),(1780,17114341535),(1781,22971952030670855738851356),(1782,37782916801080429493321778),(1783,14021128846211247677481),(1784,5050909321196418182810300444950690),(1785,136905372541112),(1786,1891580569146892341),(1787,115457101651563058035015710),(1788,1121530463137497257),(1789,11437373174605322559519),(1790,96718677547956825762471984),(1791,7768757147452601521989079912128572),(1792,15495828007607733780533),(1793,9408897926320587399322),(1794,9372022455321329320094),(1795,720660062145798165),(1796,13208364209366475989071),(1797,8670825501388973662362),(1798,11806208975238511042597),(1799,792374714829109685930913316909),(1800,1139513522209980564),(1801,11363464596172608692259),(1802,1445724207110955067),(1803,37782916652445147639250992),(1804,37783101322573157069398057),(1805,69520023853916902279889046),(1806,963866537726501010),(1807,936854286213808280),(1808,968380035307593881),(1809,140203705983159),(1810,195717969240100),(1811,1720444883825385534),(1812,7932955736241568268447),(1813,1720444882751307807),(1814,1711436583984922653),(1815,3984960626420970070057),(1816,8892402627248079167657),(1817,14093884491596361850967),(1818,117658147291287),(1819,208915598417965),(1820,7932955736791659724959),(1821,7121298996997744017558),(1822,1387139475112747028),(1823,886454532439454422123831173156),(1824,14020088505352482988085),(1825,14093884489945752018975),(1826,1071985919434211494),(1827,75262569062031781549850772),(1828,66801195160903945496641682),(1829,869299193499590805),(1830,102266259726501),(1831,851282594758877330),(1832,1720444884026613847),(1833,626469296887544765651485155496),(1834,34155032438498081972142108),(1835,73752260351253334273065112),(1836,8855491124149307170868),(1837,11437274093764252966950),(1838,71939646596776409353871506),(1839,113262516879511),(1840,13020602547),(1841,140203706032303),(1842,1603350193397932105),(1843,8781695141208057569449),(1844,1085494518957334697),(1845,16175038665),(1846,1139544861915709621),(1847,139104597450939),(1848,1135006073419169829),(1849,981873240057274514),(1850,130306960498860),(1851,1878060973500547109),(1852,136901614280841),(1853,31132865413871204544430121),(1854,136904701288617),(1855,13020651699),(1856,73753219672018809186042020),(1857,112162871140533),(1858,9002929945110931480740),(1859,1062978718233223331),(1860,107212853936277),(1861,14130498728526183071792),(1862,1630365194897940554),(1863,1139515171880214698),(1864,1121530463808577705),(1865,6863008519275973943350),(1866,58337607614451320251367581),(1867,70126184003807081819349128),(1868,64684320570944889677881480),(1869,242662544862056434120058617881),(1870,32644797429120389653872681),(1871,15235383493),(1872,1616860992951255100),(1873,563012082405703748),(1874,7748737161489540230007468514304082),(1875,1711436585126027341),(1876,195721459228708),(1877,8080520683831013228691),(1878,53174251885207593049578039965913694264),(1879,1035952722691031239),(1880,73751264213560904868102295),(1881,129207382008003),(1882,14093884491596361637947),(1883,1657386792527847503),(1884,64987548177061670326337688),(1885,1711436585125814331),(1886,1720444883556638767),(1887,8523265061247782371497),(1888,93696215424967663082061846),(1889,14499703843022526840860),(1890,1139544862318362805),(1891,1099002567986733237),(1892,96717496956336108619628573),(1893,572023680512041015),(1894,1139544862318485724),(1895,126457461932231),(1896,4685968447310448222249),(1897,1747458785142210588),(1898,206716306726953),(1899,940942033257674580739329335403),(1900,9003029041897000100023),(1901,1720444882952658975),(1902,11216124833512066236456),(1903,13691838661),(1904,9187577533129911623826),(1905,1085496718316462281),(1906,1720571878760570927),(1907,139104932954332),(1908,11437233557519181594646),(1909,13691822243),(1910,136905573703849),(1911,136905573802153),(1912,98966986522773),(1913,7010591510958326489251),(1914,120410953269398),(1915,93694961005834405559975955),(1916,8781713157805590405283),(1917,1139540462862295221),(1918,94569476980901),(1919,11437553318590417379366),(1920,1711436585125765173),(1921,314465182133603519358162083865),(1922,968374537346662553),(1923,11437553315291949621286),(1924,1139544860908855483),(1925,1103481972586381366),(1926,131405465313438),(1927,70125113957525223174865049),(1928,574474002033287802400930152614),(1929,17114767575),(1930,1044945627757691016),(1931,70126184003805981972119688),(1932,16712114300),(1933,134704604504265),(1934,8855513644349823500479),(1935,140203504681135),(1936,17114685647),(1937,140203504623791),(1938,569509848947590641309227212954),(1939,41376886793488085464959554867162308762),(1940,9039976582034362949807),(1941,7010591510958326538409),(1942,118211594150041),(1943,195720318345284),(1944,17114390679),(1945,102265051635863),(1946,1080966173539803194),(1947,1080969472074686528),(1948,1080962875004919860),(1949,7084410014100092207255),(1950,819747495520706613),(1952,4612172461069388365874),(1953,134705678311625),(1954,1053963822665654466),(1955,345766766418777594156586245780629360230559),(1956,75264524646610817674453128),(1957,136905372541121),(1958,8634112159975696826495),(1959,4686036004055584088123),(1960,16712114228),(1961,115465033918148490453106719),(1962,1630414673927848043),(1963,38387453497865138430525490),(1964,8781695141208057634991),(1965,13208972256890768416871),(1966,70126220762172394527023240),(1967,864788446912536744),(1968,15680295474736330006576),(1969,1080984870674071752),(1970,873787398823288983),(1971,11437553315291882373142),(1972,134704872530074),(1973,63475652987732343903125651),(1974,8670956118424228823199),(1975,1139540462862434497),(1976,8892199941622528843936),(1977,140201558548671),(1978,7674750867053080813721),(1979,8892393607402762928297),(1980,275402814367539348174450523784103093035795858231377948),(1981,1697925786579247163),(1982,1148531167496429726),(1983,140201558532279),(1984,4612231013360290193464),(1985,8634112153374935605300),(1986,66196215737755668879589533),(1987,9039890987802718191773),(1988,1085498367919579337),(1989,990912328639176863),(1990,134705678311631),(1991,140203236245679),(1992,963877533245440151),(1993,9187550532427431878822),(1994,7637866384454172639403),(1995,119860459299015),(1996,9335151508813560635573),(1997,860289794953273506),(1998,71335294344902343740719266),(1999,1076460377775333538),(2000,9335124487216131555484),(2001,9187518994583979081924),(2002,1067454278904684692),(2003,1148536115030311064),(2004,77077618151555392228245686),(2005,131955221397664),(2006,9372026958920352137279),(2007,73753219599959565679304852),(2008,76473561020567107294044308),(2009,981888633220063378),(2010,4685796232327844858647966997840024),(2011,4464553463685533098037),(2012,9408884439712907468966),(2013,1085494517682479270),(2014,71032472495102539003814066),(2015,132507192090782),(2016,945824577541351404649922805790),(2017,7121285486749557342374),(2018,594283158614169680468738654371),(2019,112163139592379),(2020,4464594007628192350258),(2021,210564597424181),(2022,139104060408019),(2023,9335002860335821774996),(2024,1058459173606678686),(2025,16040820943),(2026,7674750867053080805528),(2027,1053959968133062742),(2028,1139547610090717362),(2029,1693459025222631545),(2030,9335047916675610927277),(2031,8523224525002509721750),(2032,604176401509337894539754832025),(2033,72846562344937562890952873),(2034,584364222429493580707906519195),(2035,140203773452446),(2036,963885232645791938),(2037,71939646596776409353871518),(2038,92370051023005),(2039,4949363559935925738530310989193362),(2040,8855428060561995792544),(2041,121506236637330),(2042,69823399128553068216696982),(2043,1040432131384615062),(2044,37783101322573157069455401),(2045,1040435979809628329),(2046,22971509232241996432949276),(2047,72846562326909969168187560),(2048,131407411994782),(2049,34156213169748530847621156),(2050,1085497266528575663),(2051,4706091024656767464244714648445094),(2052,72846304045463092529086633),(2053,7121289991998452154522),(2054,8781690634858913095846),(2055,8523364145388058042551),(2056,113262516986039),(2057,8523364145387923792055),(2058,96718677547956825762471968),(2059,1040449724778561682),(2060,7010591510957521100953),(2061,58337459986447837458366600),(2062,8523301092793580413097),(2063,1148531167496429742),(2064,140202162446489),(2065,1076478521260621974),(2066,4169459615445604016169),(2067,41210003132221906298417061860935516322),(2068,96718530190178667869995049),(2069,6936804533563641110676),(2070,563016481458626613),(2071,139104395632813),(2072,72846303896839356083912840),(2073,13208350698567593484329),(2074,855786744947359891),(2075,10920765254751643549704),(2076,1135019818724311220),(2077,117659959255191),(2078,9371810785588482990238),(2079,842270998262964375),(2080,596759038692808011505621967018),(2081,8080516175283046555797),(2082,9298240003516906070080),(2083,1603373833904807989),(2084,604171565363310550058253123730),(2085,8117553798961385939130),(2086,986403780672577693),(2087,1099005316765728931),(2088,8707921672961711890605),(2090,73751596286482178951757988),(2091,4464621031426389106729),(2092,1612349146919657510),(2093,6789212551180748734600),(2094,460569311917199240846988468360),(2095,8855274894738653503546),(2096,990912328102305951),(2097,1062978719843868847),(2098,9002857884217955876921),(2099,13872915419314231648342),(2100,8633941019887630368831),(2101,138554573144173),(2102,8523323606392395554974),(2103,64684652621357510332457096),(2104,210564597424183),(2105,71333560125763489681973411),(2106,71333560148283137287602339),(2108,6862751804753579638849),(2109,9334921797192467783828),(2110,13208377722364716572713),(2111,986394983572717723),(2112,73751411787513494880067732),(2113,37783101313542318113333289),(2114,963880284305956928),(2115,136905573720233),(2116,8523364151433291284626),(2117,7637816842660053696670),(2118,115461049885357058189426750),(2119,10201260105),(2120,13423018071),(2121,14362935448),(2122,1724948483452756038),(2123,66499000716590270525923474),(2124,1616862092395864126),(2125,4464382314254705270804),(2126,8117553787416043864223),(2127,206716306726967),(2128,1085488469965807769),(2130,100064081469499),(2132,7121258451955640090760),(2133,63475763668198435427893396),(2134,864790092890742843),(2135,73751411796522344006320281),(2136,39216992801523040988052408341697380498),(2137,17114325167),(2138,9003006503005659103389),(2139,1720514711337615422),(2140,1080962877890748475),(2141,1144046259231162536),(2142,121510733381804),(2143,628946084324752197003370913966),(2144,66499000689568675043442834),(2145,14094393464882962882654),(2146,1148538315932688542),(2147,71032767670031512862113940),(2148,510089936098419493731738828946),(2149,1099002567986790587),(2151,1062978718233108643),(2152,8781713157804248031390),(2153,94905288791508336031121434),(2154,1085488469965807775),(2155,7084387493899240202298),(2156,139654890127590),(2157,4766925864395369621936667918368914),(2158,819738703185780789),(2159,1062978719843958959),(2160,41211017252699670956503040973096550548),(2161,105565330595899),(2162,106663500767381),(2163,8855301946572114747451),(2164,8818561601159636050084),(2165,542281515644913593256714158230),(2166,864793395117137981),(2167,6369414459848786694579663816376346),(2168,16644751512),(2169,1058466873409683663),(2170,9298010295745849467036),(2171,9002857885317668872356),(2172,8633913965853333643322),(2173,7084387463658375430199),(2174,8597223188074167853206),(2175,8486367067297953923135),(2176,106663500800151),(2177,72544183090872744565268586),(2178,8855274923878597517424),(2179,13577366650333441122352),(2180,864791195288543289),(2181,1693459025222762617),(2182,114856808354493030586097756),(2183,927842140230459543),(2184,92367097438265),(2185,206719461302337),(2186,120960977551539),(2187,616567890975906890394308411538),(2188,4612194985662782865449),(2189,58035080926042200283603003),(2190,93095774477390448622878779),(2191,628946084214071732561583390922),(2192,1035945575462150246),(2193,8855256880339204530230),(2194,990912328102273183),(2196,7748766872050261587590893558546460),(2197,559611164336608577823624683678),(2198,8781690634857772048547),(2199,1878133001713328188),(2200,111225344855154132972478505),(2201,1058450378587398298),(2202,14020088508102268690485),(2203,8486367065098930667583),(2204,4169446090902155468841),(2206,1121524415823651010),(2207,68311208692245968312369315),(2208,1764750391388116592179034406027289),(2209,8080529691030267969695),(2210,66196289538246061134823594),(2211,8633941017688607113279),(2212,596759038729620420015468937384),(2213,115461049714214774791528542),(2214,1040455772025528495),(2215,1116985074618114085),(2216,945862965659067162234245341278),(2217,8707732500335073534116),(2218,1085498365973184710),(2220,569510453225803295164570779704),(2221,11274723365),(2222,12080971813),(2223,6715425560586554433588),(2224,100063678767145),(2225,138554169589859),(2226,8892199942722308923552),(2227,58337681405933413941526703),(2228,9187347847901594689711),(2229,5050864751123136243077158024700050),(2230,1121528814004437189),(2231,1139547610761879745),(2232,8633941016591847006318),(2233,13245226151423164997673),(2235,100066833260583),(2236,209465085796405),(2237,616567891566229724000045727890),(2238,8154447284909244899501),(2239,208924121464892),(2240,886435798775245876927977603158),(2241,945862965437688218951490125882),(2242,1080977173689655447),(2243,131954818408599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2439571,get4 s2439571 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2439571 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160401a80d90ba5 0x26c45c589b8872f 0x342558396890f 0x174c06d820b040e) (w 0x9041fa44d58af6 0x13f627e80348f3f 0x5a4155818d0f9d 0x1f4440a828682d3)) (q (w 0x1f3e20d9164850f 0x274628086f30d15 0x288e83186f51e51 0x3222575c5df2179) (w 0x1d541d24b5da0c6 0x32261ae8fe096d7 0x27e63a789f9073d 0x32961e78161227d))) (q (q (w 0x27e266fcaeb0c01 0x2baa4fcc74f1a5e 0x338606d8a191a5e 0xa2680c4e50b95) (w 0x17342e580d309ee 0x128423d4f3f8b02 0x2c5658a87949fc3 0x1404346826f0e2d)) (q (w 0x414e743821702ca 0x11ec345854f223d 0x3aaa83bc5810a06 0xf6c5054eab8596) (w 0x429e23d800ca147 0x402a4a5c94b138d 0x8e41ce49c78586 0x11b43ca500b879e)))) (q (q (q (w 0x1d5434383a2a17b 0x32343c2f50b9e 0x449e1d190cd842e 0x281289dcfc7138d) (w 0xd0447451578262 0xaa41c15165866e 0x7ec5ff5175876a 0x20ec47083830f2a)) (q (w 0x249c190893e9077 0x3cca8c4c76317ff 0x3b3c2e585d30bc6 0x462e2bd8c7b0b36) (w 0x14fc4578bb11715 0x185431d518d9d6e 0x464603f800ca31f 0x238a7fcc3af1ff1))) (q (q (w 0xc460e51939142 0x460e6269182a32b 0x465e4ae89ed1291 0x46664aa8bf112cd) (w 0x466e19e833f11cd 0x4fc8cec5690051 0x467e57586010bfa 0x25e28d0cd7b0621)) (q (w 0x469647891a38b52 0x2fc41408f6111c5 0x2a7e0468a9e9ec3 0x2d842ea8f550b95) (w 0x28c27aac7d31512 0x2114231825309de 0x23f4316869f101a 0x46a60b98ea8a34f))))) (q (q (q (q (w 0x27ea8d5c6df1ea9 0x1ba445151ad8ad6 0x46be57585fc9147 0x469a8d8c56b081a) (w 0x14fc13d8dd902e6 0x94a13dcaa304b2 0x13bc33d86810d42 0x389a001c2b90006)) (q (w 0x28745338b8b04f6 0x231c45f8ac30fa6 0x1d8c5628a651182 0x16b448686df066e) (w 0x39aa13dcc1b124e 0x3d40a142b98bc2 0x1e2a8d9c11f234f 0x9ec4c551b58bc2))) (q (q (w 0x46de1e9878a84f7 0xa13dc27b1319 0x28c2001c845101a 0xadc1bf8d1b08ce) (w 0xaec1a3830ea373 0x1644234849aa377 0x80469d44698a7e 0x20e2001c003003e)) (q (w 0x217c20a84692372 0x63c01687d51092 0x47429f87d30322 0x11a400188389a77) (w 0x34ec406885f17e2 0x63c36f88fd0faa 0x14fc3e9818d0322 0x299c5c58e27023a)))) (q (q (q (w 0x230446388bf143a 0x16b43b18a65158a 0x3402001c6df059e 0x3b5c51d85d50e9a) (w 0x2b0c54487d316c2 0x34ee75489929a03 0x1a0276bcb81037a 0x126c3ec846706fe)) (q (w 0x212442f841508d2 0x14fc08e802d0faa 0x13bc422885c86ff 0x28c469b84670936) (w 0x14fc2c6837f04aa 0x13be079887e86ff 0x2d845b886818a2a 0x2a244c98ca310ee))) (q (q (w 0xdfa3ecc5ad1586 0x3b5c443888d146a 0x224c46f8b8b1c4e 0x306c25e85ad0fb2) (w 0xdfe195833d0dbe 0x23840de8c091a75 0xdfc36f87930f72 0x1d745a2896686ff)) (q (w 0x12f4001833d06fe 0x3cc5d740039836 0x3b94713822d0a2a 0x328c5b08b711716) (w 0x2a2450e8a671d52 0x230446388bf1586 0x34043aa8f5486ff 0x163463d890e8f73)))))) (q (q (q (q (q (w 0x1ee44498b8b091e 0x246c1bf87630632 0x53441c47d98dbe 0x1ffc42f819708d2) (w 0x101c08e802d0faa 0x2e2c7138b230a7e 0x231c45f8a1d14ce 0x1b7c3b18a651182)) (q (w 0x2fc4737890688d3 0x1d7436f88bf14ce 0x1d745a289092226 0x343c23247d98fb2) (w 0x145411680f30a72 0x3aa46518b711476 0x2a244708c0917a6 0x28c63c988df0fa6))) (q (q (w 0x1d745a291131211 0x2ac45c58a311236 0x1f643c988e11762 0x19c42d686df0006) (w 0x14ec232400384f6 0x1d742f08ec484f7 0xe001898a8a77 0x64431f8cb50605)) (q (w 0x22fc4fa88c7143a 0xe001898c8fb3 0xa2a591c2351df9 0x2baa145c47d177e) (w 0x15ac8d885fd0d76 0x2efe27d852e968b 0x6ec2264bd38052 0x120c1e18a5f22fe)))) (q (q (q (w 0x23243de8a89175e 0x11364608ac310ee 0x2b0c35888431e5d 0x113420a48439512) (w 0x20e452f82b7037a 0x362c2c888490906 0x17e40168859092e 0x36b431d853f11fa)) (q (w 0x1e4408e8c5d177a 0x231c50e88c11586 0x10ac59b41bd8c16 0x2554046800d006a) (w 0xebc57a84a50942 0x24fc2238c7b074e 0x1f644b3810b021e 0x16b42c38b450bf2))) (q (q (w 0x1b3c55288c90f7a 0x105645f8a670f2a 0x2a241e18ec90ef1 0x113646487bd1182) (w 0x259c2068aeb17a5 0x280c070855d089a 0x10544c385f713be 0x1e543678aa50ad6)) (q (w 0x23c220ac8bf14ce 0xcf41a0896713f6 0x12f42d681bd082a 0x2b0c43b856b0c16) (w 0x299c4638a1d1dca 0x6f64608843117e 0x1ae427d85df0a5d 0xa409f8cde882b))))) (q (q (q (q (w 0x1f6435d840c8fb3 0x146431447d98ad6 0x63c3758c5c9093 0xa2c0de8992831f) (w 0x182c00188c11586 0x4e401a41bd8ce2 0x1f6430286f30dea 0x177c2fe48598ad6)) (q (w 0x6f476a896710b2 0x6f600186710ad6 0x432242cc6211149 0x12942508d7b058e) (w 0x2432163c3470576 0x37420a41bd837a 0x9640e048a58d72 0x93e6a48795049e))) (q (q (w 0x19c415c81bd1315 0x36c4fe800c837b 0xa46a08d2f041e 0xb0c50180e10aba) (w 0xfdc204893f13be 0x2bb43cb8b0d0d9e 0x25544218877158a 0x2b0c2b588a51326)) (q (w 0x231c50e818f1182 0x1d8c45f8a671b2a 0x259c59487d8968b 0x15ac45281bd168a) (w 0x2baa0dec0030ce2 0x5046b884610532 0x259c49388f107be 0xc6419e83370682)))) (q (q (q (w 0x19c42b588a5037a 0x1e32001c90d0006 0x18ea0dec75d1afe 0xae400145338a66) (w 0x3f82001c98b0ce2 0x41d215cc6210a06 0x36401a4671841a 0x21dc4ed8e368fb3)) (q (w 0x276e755800c90ef 0x18ea001c0031321 0x8aa594c6e90932 0xb2c6704b459046) (w 0x188c1648cd6975f 0x328e10a803497a7 0x28c43c98bb3090d 0x121e4d889b90dbe))) (q (q (w 0x2ece107817f048d 0x34c7598a19224d 0x3a0c5d9802915d6 0xa5c5d94cb5857a) (w 0x7ac7424bb387aa 0x10520f5ccb503c2 0x1d340f544158ad2 0x10545d98aeb05ea)) (q (w 0x35948d241eb81ba 0x45e45af4415a312 0x414265ac967124e 0x264a2e1c7510b86) (w 0x299265ac5d5196a 0x1b3c0c4819f1396 0x5e41648d4102ca 0x32d450c800d0c46))))))) (q (q (q (q (q (q (w 0x5e610789fd03a6 0x2bac17a857b191d 0xc33381eb02f2 0x3e1401441799316) (w 0x41417541eb857a 0x7ac27d869093fb 0x33847b5803494cb 0x13ec7434cb58596)) (q (w 0x337e07f860299af 0x15740698aeb0d0e 0x5e43988ce18d76 0x34040859a82f3) (w 0x199c8c58c8e9a03 0x376a0bcc1790006 0x1d2c3464d0f86ce 0x1bd48684d378412))) (q (q (w 0x1efc3e24d49806a 0x3a1e5b0898c9bb7 0x3b3c26a4ec99512 0x323c18c8e851b92) (w 0x32742c0270ec6 0x17342e580d909fa 0x175450c90490e9a 0x81c74288c11d92)) (q (w 0xf540bf82470416 0x323a742c023057a 0x1a744c64415882a 0x1ddc34086289daf) (w 0x2b0c5448ec91dae 0x16b474284151182 0x3a164c9821d1836 0xdfe4c5837f1319)))) (q (q (q (w 0x26343dc86df1315 0x42341ef8d0e8f73 0x427c20587b911be 0x469418c8d65127e) (w 0xdfc3b18c8f12aa 0x25523dcc297004e 0x249c5448ed71e02 0x10563dc84151182)) (q (w 0x1ee614b8e851326 0x3a1649f909f12cd 0x323c8d2919f1aca 0x3bf41bf89929dfb) (w 0x5e400186670f72 0x237c1fb908c8f73 0xaf4764909f073a 0x35942ea89cb127e))) (q (q (w 0x323c8d285fd1a1e 0x91420a837f0ec6 0x264c2fe8aeb0472 0x199c3dc87330e62) (w 0x18aa1bfc1790006 0x102c12986a10442 0x1ff4287814b032e 0x4743ea880d108a)) (q (w 0x96429f88fd0922 0x299c5c08b8b1c4e 0x22fc56187d3143a 0x2eca0a5c8c1118e) (w 0xdfc4c842218d76 0xdfe2b488a484b3 0x3ef20bcc1791321 0xb1477944159f8e))))) (q (q (q (q (w 0x1e4c36f898c8f73 0x237c8d5898c914b 0x264c4c5857b114a 0x4252452c17904b2) (w 0x23f636f87931462 0x23f44cd497f92fe 0x3b6076828491fb 0x44844bf85a311f9)) (q (w 0x9640bc88a5130a 0x22962d680030cce 0x5e445284871389 0x37220bcc5ad04b2) (w 0x43cc7668eb3096a 0x3e8212cc57b0bc2 0x158c01480350412 0x4f409b874b0e5a))) (q (q (w 0xdfc3008ecd0bfa 0xd21bcc3790bc2 0xaa44944487823e 0x9641bc48a592ae) (w 0x26440bc80030cce 0xde63ae8e6c84b3 0x23f6001866712f1 0x32324bfc2591319)) (q (w 0x1b7c45f8a670296 0x14ec6b28bfe8297 0x1d8c2d191a5130e 0x23f44bf85ad0296) (w 0x199c0bc8c1b0372 0x26444c582590006 0x52e003806a8007 0xe720bcc2eb036e)))) (q (q (q (w 0x2e6c2e74259840e 0xaa45d4453b8b96 0x25fe134839e91fb 0x26163a78f8701a6) (w 0x26524e2c2c90745 0xb2489f40038006 0x5740ac8a649463 0x1ae466b4a658302)) (q (w 0x118409d8ac09737 0x1d2c5114bb38f16 0x3b2601e80609447 0x3bce4c782831325) (w 0x177c77ec5650bf9 0x3dae0018ef29eab 0x433c6a090db217d 0x340474080070c46))) (q (q (w 0x5fc2bd82b91cc2 0x3e1663f8e609a83 0x15ec2fe84cf0b31 0x3dae7b5898a9f0f) (w 0x5927f0c62302c9 0xc845b45049842e 0x8444085dca0eb 0x6760ce901a8bbb)) (q (w 0x1a02440cf6b1329 0x1c448404681845a 0x1d7427d8d7f1a82 0x3e142f085cd12f6) (w 0x45626a0c3610af6 0x25244db832708d2 0x42f27b5c9af12e2 0x25bc8a3894720e2)))))) (q (q (q (q (q (w 0x3bec0698a2ea037 0x1e548c183f71d1e 0x406c74688a111c6 0x3dac80dc46d09ca) (w 0x12f40dc8d651a82 0x15ec2f085cd12f6 0xbcc0bd800c9a83 0x1afc4f8871101a2)) (q (w 0xae427d8d7f037a 0x17842e6897b0eba 0x30d215cc57b1f0a 0x2e9c23a862502ba) (w 0x1d7463e834918f6 0x35044c782b92036 0x17842e6897b07e2 0x306a0aec57b1f0a))) (q (q (w 0x25ec1f8815d0572 0x3e64736415d8bc2 0x11a456242b98eba 0x19ac0ae866c88d3) (w 0x2efa0aec8810006 0x4f444e497b8aca 0x262a5d3c36100d2 0x293c26d898f1a4e)) (q (w 0x18ac01488870aca 0x26325dfc16702fe 0x139446f87d31d1a 0x3dac15e91152306) (w 0x11b40dc90f705da 0x5fc6c08bbe986b 0x12f43c68695186a 0x35fa5dfc5e10eba)))) (q (q (q (w 0xae460d8bbf1eaa 0x43c41b08015174e 0x574001866b0cda 0xf8c5c9415d9102) (w 0x576440875d02ba 0x264215cc5e11101 0xaa441d415d82ba 0x1c5a41dc3ff0752)) (q (w 0xa247d086910a9a 0x2552144c6bf089e 0x22fc5338bbf989a 0x418c18789cb0ec6) (w 0x3e84367871716ba 0x1d2c3a6874f21e6 0x1e3238bc9f10f1a 0x4f405d80f71ed2))) (q (q (w 0x18ec63a871e9397 0x221c5618a4f115a 0x30d630586d5149a 0x256419983a92135) (w 0x1a5461a896d125a 0x164821848b1396 0x61405d800b02b6 0x1c5c0128023027a)) (q (w 0x59c46181d103ca 0xae44c7866b002a 0xc336888102ba 0x91c104803482b7) (w 0x13ec0148f470512 0x1d3483b90f317b2 0x27c406e878d0e96 0x8264c2803483cb))))) (q (q (q (q (w 0x18c87282132161 0x84e05c80bb006a 0x2562144c6d5177d 0xa244b6892d1076) (w 0x1d8c45f8ab114ce 0x824109831906aa 0x1d3c83b90f31e8e 0x3743c6874b0e9a)) (q (w 0x79409e8025002a 0x1b541458ad28413 0x34c34342138c16 0x154c10942898046) (w 0x2fcc50e86878e3e 0x1b5446088c71586 0x249c5f289668e2f 0x540ae8717130b))) (q (q (w 0x1c5e001866b0cda 0x1643f887e30211 0xaa43b1816f1182 0x43fc4ac83330752) (w 0xa2438b896d125a 0x79409e82090d2a 0x19ac336898f02b6 0xae40ae88810006)) (q (w 0x56e20290748213 0xaa41c287511a95 0xf744ae883b07fe 0x7964b883a712f6) (w 0x8264f8813d0c01 0x2b0c3f8828b03ca 0xccc3b188c11562 0x26bc4b889310c16)))) (q (q (q (w 0x57444080030cd6 0x41d20f2c1090572 0x2ca424b840513c6 0x254449089571272) (w 0x7bc8258355189a 0x2b7c5728189091e 0x22fc50e8a6713ea 0x182c11e8241118e)) (q (w 0x24e2144c9850daa 0x31344a8892102b6 0x1d8c45f8a6713ea 0x2cc18c835500e2) (w 0xfb409e81030176 0xf744c586d50512 0x57444080dd12f6 0x42415c866d002a))) (q (q (w 0x426001866b03ca 0x42434a87171315 0x46d4440410983ca 0x2ec45f9868682b7) (w 0x79647088e31812 0x11a2084c1091321 0x25c449889b70666 0x1c5c144c46d135e)) (q (w 0x12f40ae81091836 0xc335866d0372 0x2194232428b8d2a 0x1f4c2ac867b10d6) (w 0x2b1446085110a6a 0xae65b687631a42 0x25b449689ad0666 0x16b40ad86950516)))))))) (q (q (q (q (q (q (q (w 0x42460d828908da 0x6e433584bd02ba 0x256a0adc0030cda 0x84c5f8856507ba) (w 0x22fc5618a1d14ce 0x24bc5f288c1118e 0x220438b869712de 0x306c144846d002a)) (q (w 0x6e425e815d0212 0xc335815b0cda 0xccc34b82b882b7 0x56c4b6892d135a) (w 0x306c144846d0b5a 0x19ac25e815d0212 0x56e001866d0372 0x227c0c48bb11701))) (q (q (w 0x113c4618a4303de 0x3d541ee421383f6 0xd541618213073a 0x389c4af83f71296) (w 0x57444081e517e2 0x11b4335866d002a 0x26e434b89731362 0xc0ad89bf0212)) (q (w 0x4242f082568213 0x83c75541099102 0x57619f876282b7 0x4242f08f8721e1) (w 0x2654001866b1102 0x317412687208007 0x42650e8bf30db2 0x320f2cb110005)))) (q (q (q (w 0x160442c42138102 0x1a343a983a4849b 0x36c3448eaa8513 0x42b43bb428b8ea2) (w 0x10c45e9800c8573 0x11a609f860288cb 0x309486246878bc6 0x1bfc80f46898f42)) (q (w 0x1a2238bc79d0f42 0xc64786898af6 0x2ac488989668fc7 0x1c5a397c72f11aa) (w 0x1cbc3e38717944a 0x1f8c3338e6b0baa 0x141a397c1e50006 0x30dc2e58f8b09fa))) (q (q (w 0x1e143c5874d0eba 0x1e743d087290dfe 0x1bf460347c7944a 0x25e23f1c0310066) (w 0x20ee4c5898717de 0xc39785e10f8d 0x3b3c2cc41e583ca 0x2ea2397c57b0b96)) (q (w 0xd217dc63f05f6 0x10c421987c7944a 0x220600188598f42 0x7924afc42f0f41) (w 0x1e46c541e59102 0x25ee19b88ca9103 0x1a24647856b170d 0x7964c8800303ca))))) (q (q (q (q (w 0x3a724c2c55d13a1 0xd24e5c2af076a 0x337449f49d19bd2 0x174a4f1c95522ee) (w 0x48c21c4ad38a3e 0x10cc5d7800c9653 0x30bc50f8b729703 0x398a5ecc495170f)) (q (w 0x14b429d4be58dfe 0x3aec4b84bef804a 0x3dd48784c0792ba 0x31d614a8456986b) (w 0xbaa63dc4290069 0x166a63ec35b02f6 0xebc4b84d27997a 0x1dd43bc8f350d4e))) (q (q (w 0x1ddc3408f2e9a83 0x2b0c4ae8f351542 0x1a065448d411512 0x1a9c6a5cebb12cd) (w 0x1a06340898f1b03 0x398e09181290171 0x39b67318f7d1d31 0x1a064608a890d01)) (q (w 0x3094519883f0069 0x407a612c2710af6 0x1e8274ec7a104e2 0x1e740014c25984a) (w 0x3da607a853a9e8f 0x153c36280dd1869 0x262a7b5c7070a92 0x31ea340c5ad0d02)))) (q (q (q (w 0x1a0634087a104e2 0x398c73681410871 0x5474e87a104e2 0x1a043b190f10632) (w 0x19b47a38c251ed6 0x264c00181e50cd6 0x19b628088828cd7 0x20fa340c613194d)) (q (w 0x3db42e5483f8a9e 0xbc3894c2595d6 0x15348534c7b8062 0x34444b74ca78a9e) (w 0x24b2688c9b7122a 0x14544244e6d8c16 0x92c08688109093 0x1e12125c445088e))) (q (q (w 0x173c408c74d0d06 0x1c1c38484870b9a 0xc2f086010f3a 0x12645e444878cd6) (w 0x3d1e018908a8933 0x3dae4cc86d11339 0x172c2a68f1d0f41 0x3dd62a685ce9edb)) (q (w 0x3db63ce85e11ed9 0x1e847278f751e39 0x3db43a685831726 0x393e2f0879d18f6) (w 0x25bc4a38c2f1229 0x30bc48b4f6d935a 0x26bc617c9711292 0x19ac2438e4e9eeb)))))) (q (q (q (q (q (w 0x31c20f2c1e50006 0x19e213cc2790db2 0xabc1d78ebb07f2 0x7960f28990890f) (w 0x25e449f8bd91219 0x48c302466b92ce 0x1cb437f84390cf3 0x28943d08f730e2e)) (q (w 0x13cc29d4bd98f3a 0x393e01880250bbe 0x3df64c686df1329 0x2c0c50e88e3216d) (w 0x42944aa4f859836 0x3aa4564915c9f0f 0x2c0c4498ac3131a 0x264c4bc8c1b1efa))) (q (q (w 0x198c8c589871316 0x2c0e5ec81e50cca 0x2434493869d1395 0x3e664aa898d127e) (w 0x26547be869d1625 0x264c4b38955131a 0x2c0e4c58b0317b2 0x2c4e15d8d7b2191)) (q (w 0x2e474c812908b5 0x423c4c34bd98282 0x1fc2f1806ca037 0x50405c80bb0c02) (w 0xd4c33186650036 0x23ba825d01b2087 0x2e43028e990252 0x199400d836b0282)))) (q (q (q (w 0x450447848ef8cc6 0x24fc8bb892722ba 0x23bc80d5071921a 0x462c56489792096) (w 0x19aa80dc1e50cc6 0x2b4480d89870c16 0x79433286632316 0xffc5a2466b92aa)) (q (w 0x249c4b388bb065e 0x255433288bb921a 0x19ae0f2901b0cd6 0x264a5a2d04311dd) (w 0x2c0c58889950cd6 0xa0c4ca466b9316 0x258a80dc98f1607 0x19ac80d5043a0be))) (q (q (w 0x24347fc8966a097 0x263c35387b69ff3 0x180430285d50aa6 0x1b3c38484390246) (w 0x1e845648ad10f3a 0x412e33581e52096 0x259c41d8bdf1d75 0x26525efc6a712aa)) (q (w 0x41d6335905f9de6 0x3bb43378acf1fa9 0x31ec78e8a330a92 0x7943ad87a10f3a) (w 0x412c36280dd20ea 0x45cc5de4fd58cd6 0x3f567ea8992a097 0x41de2cd8f310b31))))) (q (q (q (q (w 0x15b202bc09500ad 0x247204ac5450a36 0x26044e489631ac6 0x258e2ea8981126e) (w 0x27224c0c52d0d99 0x25526b1c9c10daa 0x263a845c98f2236 0x42364c986cf17be)) (q (w 0x3a74717870720d5 0x258448d893512ea 0x1e7484686692116 0x3f543358b3b0d12) (w 0x3a824b0d07503ca 0x1754493883b076a 0x15342a486870a76 0x1e84214842713a2))) (q (q (w 0x1e74367898f0d4e 0x25543358fd520ea 0x11fc240886e9d43 0x2f6c469803b01ca) (w 0xc6c24388d520f2 0x259c49f897913d6 0x42b43538c1f124e 0x3a844c789550c16)) (q (w 0x264c4b08fd50cd6 0x24344e5893e90df 0x263c3538955124e 0x21bc4c981e50cd2) (w 0x1a247ea89610cd6 0xc474c466ba0ea 0x21be0a0836b1f56 0x3fe243cc8791cb5)))) (q (q (q (w 0x287c6d748d397f2 0x154c6e74961a302 0x19ae335898a9397 0x3eaa5fcc04900d5) (w 0xa045664daf8246 0x27ce34b89f29b9f 0x90c7d28bf905d9 0x149c6868bee97f3)) (q (w 0x2e4c7738d7f0a42 0x7945f7c7590bc2 0x343429d4ea18cd6 0x2d0c53a8a2b0a4e) (w 0x180229dcb930bc2 0x91429d83ed01fe 0x3a842f08b931dce 0x7960f2866b0eb2))) (q (q (w 0x30742e785450c05 0x1e1a07cc0f901fe 0x40944ad466b8486 0x2546483892112a2) (w 0x2d0e14081731599 0x241260ec1e50edd 0x1aa686c91d1a12 0xa2750c04701ee)) (q (w 0xc6c6ac4fd58482 0x368e6d1822a9ff3 0x243283ac7490455 0x2376493898f11ba) (w 0x201c112853d0709 0x2b0c54487f11cca 0xabc1928a131056 0x25e44c3860b075e))))))) (q (q (q (q (q (q (w 0x259c47890e3127e 0xc7c47642259316 0x16b4112431f8636 0x284c543882a844b) (w 0x2c444ca453d91e2 0xd941b688bb1f32 0x175429e4a8792aa 0x2a1c112856b0bfa)) (q (w 0xc6449f90e3055e 0x261c4aa8967075e 0x1c5c4ca42259316 0x8941a683571176) (w 0x2dd449f422592aa 0x22ec1158357176a 0x3c4c154899507fe 0x1d9c038875b1ea2))) (q (q (w 0x259c112857b0b36 0x8964aa831903ca 0x25e4838918b130d 0xd7c1b4836b183e) (w 0x262c11283531e96 0x1cfc35d8718844b 0xbc6bb853d8e82 0x40457581430062)) (q (w 0x1c5e2b586050bfa 0x29f42fe80af1e91 0x4840a148bb8ad6 0x22ec30285fd0202) (w 0x8961128c1c950f 0x11f4247855309b1 0x2fcc314863b0e3e 0x235c5ef8c091762)))) (q (q (q (w 0x1e743bb86cf11aa 0x182c3538995075e 0x262c4c78ef312ce 0x136611281e512aa) (w 0x2dda5efc75b0ecd 0x44725bbc2af064a 0x30763b78ad106ae 0x38026bbc36d0edd)) (q (w 0x157c01a4e01976a 0x109c7cccc571e93 0x406c3b787a11bd2 0x406e26c822503ca) (w 0x109c62b854913a1 0x169458187a10f3a 0x79480d876f06d6 0x1dba26cc4d9044a))) (q (q (w 0xdac3b745a586a6 0x136626c898a9607 0x7943b38f1320bd 0x2dd280dc4d9044a) (w 0x1d6c7a88945183e 0x2ed44b68767183a 0x1a9c75d88d51046 0x79480d89af12da)) (q (w 0x15ec2cd8071044a 0x3cc48214b7589b2 0x16642cd8b7512b2 0x2dd626c82250af6) (w 0xda455389630b99 0x2b243b7831906a6 0x166c3448b751606 0x79411284d90af6))))) (q (q (q (q (w 0x1dbc45d8716844b 0x15ac543876e89b3 0x89611289928e2f 0x22ee86f8e4d0d21) (w 0x258e18f832511d1 0x2a1e30191a70b9d 0x2dea5bac8df0f29 0x287c68a4b7b8aea)) (q (w 0x32866508986983b 0xfb2632cd3d18c9 0x91429d8c3701f2 0x17845f78b931dce) (w 0x148436440f98eb2 0x23c45bb893e87db 0x8925f7c98712ce 0x43ba112c1e5185a))) (q (q (w 0x65482c4e4d8076 0x1b5c4ef46e38dc6 0x3c3e1b38f0e9e63 0x39ca73ac2451ce9) (w 0xe4c029411f823e 0x39ce0198f9480a7 0x43a27cac34720f5 0x142c13d501b8ea2)) (q (w 0x142e220896284f7 0x33224b1c377196d 0x6bc6a64cb78c46 0x3a5615d8e949993) (w 0x434a5cbc61f172d 0x1b0c20650438552 0x5a630b8168a0b3 0xf82232c70908c9)))) (q (q (q (w 0x184c81943e18696 0x40ce162912a8c2f 0x431a82fc58121d5 0x106c8b450798ea2) (w 0x342e15e8d0aa0f7 0x394a7d8c0271f61 0x85c7e247838f06 0x3f163ad91169ca7)) (q (w 0x329282ec12520b9 0x106c8b34ca58592 0x23be4778b02a117 0x21e2589c3471625) (w 0x449486048798636 0x32d606d8cb4a11b 0x1e0284ac78f22a1 0x30e4762478187ba))) (q (q (w 0x3a52762c75d205e 0x188483c4e9587ae 0x3ec63ae8fb0a05f 0x298a3c1c78318cd) (w 0x1b4c7b04a63867a 0x1aac0ba8a4c9ec3 0x426e1128990a0f3 0x1802642c56b1909)) (q (w 0x14ec5a050a5826e 0x2d062a4879c8a77 0x18a2858c6d11319 0xdac6f950bf9d5a) (w 0x3c7e2138f1ea183 0x1b414984211c95 0x2ec05c807f006a 0x4304332801b1d32)))))) (q (q (q (q (q (w 0x392e581814106d6 0x2e4c53a85270dd9 0x1bb63ac85e122de 0x377274cc6651aed) (w 0xda463540398072 0x242483e893aa18f 0x7d413081b6a1a7 0xabc67650db83f2)) (q (w 0x437e1918ddc99db 0x3e12866c5032199 0x24fc7be8979080a 0x3e164c3898b12ce) (w 0x2616280904d1309 0xa9c202831b20e9 0xc447938316a09b 0x1b5c3ea4f278586))) (q (q (w 0x15d46c587af0c76 0xa9c6fd87490ae6 0x1a4a2b9cbb1176a 0x85423286210a06) (w 0x140c1cb44658e12 0x44cc0178b811bf7 0x36c7014b8181b2 0x2e02232c4650596)) (q (w 0x428c3c34b818866 0x32ec5e14e038f0a 0x2e661618b989977 0x377283ac7bd0895) (w 0xcbc49f9177054e 0x10cc3d050a3921a 0xc6c01c904ca1c7 0x40ec05b4039854e)))) (q (q (q (w 0x125e24b918ea1d3 0xe82875c2c3061d 0x13ec74150f38b8e 0x6041208eaaa227) (w 0x2e0401a51179646 0x854820446588ca 0x444c2e94b818dea 0xa2e06d87510516)) (q (w 0x3641d18b9b1d05 0x2e0482086f3006a 0x2e6e15e8623042e 0x41064c689f31219) (w 0x444e4b3898f132a 0xe7288dc2b30f5d 0x2b9c3bc51219646 0x43ce879905095cf))) (q (q (w 0x2cba893c52b0919 0x9141fa4b2f810e 0x44fe1208186a257 0x2d76164905316ba) (w 0x11c4829caa70ba5 0x45062bd85990b36 0x45464a386971291 0x24125b4c31b16d1)) (q (w 0x251c49d8949204a 0xc8c4815159923e 0x42645c551678636 0xb0c2158f2aa133) (w 0x137c2378f149e57 0x45be8b8898ea2d3 0x246a635c35718d5 0x24d44ba89c1204a))))) (q (q (q (q (w 0x3d142e651739376 0x45e65538f458ba6 0x2da64b38b69124d 0x259c4788325127d) (w 0xbfc68490fa864b 0x3dd67ba895c85ff 0x16642cd8ecf20a5 0x12948bc50538af6)) (q (w 0x15ec2cc859b2282 0x452c89b8796a1f7 0x363e1648d8ea283 0x16728a5c08f0069) (w 0x99414e51798102 0x1f728c0c7410e6e 0x1d6c7a888f122ba 0x25fe4bf83a2a307))) (q (q (w 0x1d5c6c7828b0019 0x7da145c57b057a 0x462614881a38346 0x1e0e3ac87831e11) (w 0x43945d7841b1969 0x33428c5c57b001a 0x2d74794900b030e 0x40fc3ad80350836)) (q (w 0xb2431182171b1e 0x166c25284a12316 0x262a5aec57b0b32 0x8c3664f299efa) (w 0x300c493503f804a 0x17f2601c9671326 0x380c1ee918b8a4e 0xfd2701c5e11726)))) (q (q (q (w 0x57c8ca8817004a 0x3cfc84b800d219a 0x2ebc1cf808315d6 0x10b479383a51a5e) (w 0xfd606c802f0586 0x205e01780311bf5 0x3645d791330019 0xc6c5734dfb902e)) (q (w 0x394c1d14ae7854e 0x425e70190d89e4f 0xbd28c7c10f088d 0xa0c47d519f95d6) (w 0x19bc3b351a791ee 0x424c8d8cdd52357 0x2f661b58bd8a127 0x117a07ec0fd08c1))) (q (q (w 0x2a5a8dac66f03da 0x3cfc0064a978d32 0x46e650c8211040e 0x50c2e680ff15f5) (w 0x413257dc6032366 0x2f8c84951bd8c16 0x7cc069879e97c7 0x9ac78683a5073a)) (q (w 0x9628dfc02f0066 0x2dac2e64259a256 0x2bac79f4b6ba372 0x470e1218184a383) (w 0x47160188dfb0e31 0xa74119823d0739 0x6cc73a8160a38f 0x158c18b8afb0e7a))))))))) (q (q (q (q (q (q (q (q (w 0xfd48e380350126 0x39bc5d782c319fa 0x47261b7876a95f7 0x37ec8e5cf85195d) (w 0x424c7378afb1326 0x12dc8aa51cd97c6 0x332c517800b006a 0x47461df8966a39f)) (q (w 0x33847c251d397aa 0x158c01a51d58e7a 0x2bdc7c251d5a3aa 0xa7411f823d0466) (w 0x2bec4ca91cd23aa 0x6ca57bd09317c6 0x302c049831702c6 0x3e1257dc2c319fa))) (q (q (w 0x2bec4ca80350de6 0x47142fe8aeb22fa 0x1d9c5d78af70e5a 0x12da57bd09317c6) (w 0x17148aa8c0b08ea 0x50c1d185ff0b8e 0x36948e7912b096f 0xfd467e82c319c2)) (q (w 0x12da57dc5631cde 0xa7411e80230466 0xd42b18afb0e7a 0x39bc1618cfd07ea) (w 0x43343a8868c896f 0x286489291950b9a 0x2b9c4934afb81b2 0x1641d3893f12ce)))) (q (q (q (w 0x1a343a9902f0746 0x2bac7c28993041e 0x15a43988afb0baa 0x2bdc21e812901b2) (w 0x39bc3b384b7132a 0x48c3028be32126 0x424c5f184b7087a 0x178c70f44b795ee)) (q (w 0xd42a68a87950e 0x12dc3968cfd07ea 0x33868498e6f0ece 0x1cb467086790879) (w 0x424c3b38af7096e 0x2bac5179124896f 0x34bc1d2873d07ae 0x36415e91c717ae))) (q (q (w 0x90c8bd4a2f8cf2 0x177c2f18aeb15ef 0x2ebc8e385fd0e7a 0x28be15e8a2f087a) (w 0x2c8c10788531f89 0x2bec1d185e315d6 0xd474182bd01b2 0x28bc2b485630e62)) (q (w 0x2f8c25b8ad10ece 0x56c5754a2fa126 0x9342ff8e83001a 0x1c640918b9b06fe) (w 0x1cb401891c50972 0x45ea394c72901ba 0x177c2f18e832242 0x1ca421e8baf0bfa))))) (q (q (q (q (w 0xaf45688a2f0e5a 0x2f8c8498767096e 0x2f4c126800c896f 0xe7416181b4849b) (w 0x1cf41398e7502c2 0x17f45758207051a 0x262c7be883a836b 0x9ce3bc88d51762)) (q (w 0xe742e583a70baa 0x99c0d4862508f2 0x24c82f83171816 0xcc1618cfd1326) (w 0x39bc5d784b7005e 0x3e144ca4625a126 0x134c12686250e53 0x2f8c8498baf036a))) (q (q (w 0x1d9c25b80330972 0x249c70090a28c4b 0x1dac18c898b12ce 0xfdc2158993132a) (w 0x2f8c8498e6f0c4a 0x38d41d24625896e 0x28be1618cfd062e 0x123406990350499)) (q (w 0x93257dc6b90aba 0x2bec8b6828901b6 0x1e5a126c21506fe 0x428c4934289993a) (w 0x2bee5da898b12ce 0x9c41378a2f0e51 0x424c31286f504d6 0xa348d74625896e)))) (q (q (q (w 0x2c8c7e2428d8e7e 0x2f5c1ce80d301b6 0x15a41464a2f857a 0x1ca2146ca2f1d06) (w 0xcc25c828d049a 0x3aac0118af6849b 0x224439c8e8303d6 0x188474189da83d7)) (q (w 0xa365c08b9b06fe 0xe3c73a85210b9d 0xa34394437f9d06 0x934134826303d6) (w 0x12dc3128be315a2 0x1bd439441eba126 0x12dc3128ad103d6 0x38d479241eba126))) (q (q (w 0xd4c67e8a99061e 0x41c44bc424d8586 0x249c15389871316 0x12de477828d927e) (w 0x424c0f58895049a 0x225452e828c849b 0x934019802f1c96 0x180a126d09303d6)) (q (w 0x1cfc14c845115d6 0x225425b428d8ac6 0x7ac849824d0832 0x116c0a08ea0849b) (w 0x6a228c3cd13de 0x18965818bd90cca 0x3a841d188951645 0xbbc22884190c4a)))))) (q (q (q (q (q (w 0xaf445983cd06be 0x89484981eb049a 0x1e2477e83dc83d7 0x13f42a8424d8bc2) (w 0x4362228c55f093e 0x2dba126c1eb049a 0x459c27ec2a70322 0x253449a891b1ac6)) (q (w 0x18964d989c912ea 0x25d448d89f31375 0x19f2394c9c91382 0x2ae412648ef8c26) (w 0x469c47f41eb83d6 0x342288034849b 0x230c0148ca522a6 0x230e75083a288a3))) (q (q (w 0x8920f5c1eb0449 0x157434749dba12e 0x158c3024af79f7e 0x359475791b31703) (w 0x2ae476785d31db2 0x1d5a5cdc57b0b32 0x1cc439a8eaf1fca 0x414c05586050ac6)) (q (w 0x2bac2e984d51736 0x1dac3978ecf0cca 0x166c2cc8ab90ece 0x7ac11289db0af6) (w 0x2ae45ae90fa8e63 0x29743b390530cd2 0x7ac112873119de 0x541b6905a83d7)))) (q (q (q (w 0x9c2ef82f48e63 0x276e1ab8f2a85eb 0x7ac5aec75921b1 0x2f663678bd49737) (w 0xe8c3468995074e 0x83c35d85d51326 0x37ec61285cd07ee 0x288c4c2803501b2)) (q (w 0x1d343a5919f0d76 0x2e6c0f587590e9e 0x27e471a8310930b 0xa5c59e4be38e9e) (w 0x1d342e685d315d6 0xa5c653873e967b 0x177c575819f091a 0x46cc71a86031732))) (q (q (w 0xd42b18b3d01b6 0x19944ed8e9909b2 0xfd45cd874d0e96 0x28e259ec1eb0eb2) (w 0x262c4b3898d1efa 0x7ac3ac8f511326 0x6d4269847b09ca 0x1dbc86490eb1e1a)) (q (w 0x2e6c3a6874b06b2 0xfd401a842b175e 0x7ac3ac874f130a 0x429a0dac4b9167a) (w 0x15a42e381a9091a 0x38d43028601062e 0x1d2c25c81b52366 0x2ebc4fc8b9b0e9a))))) (q (q (q (q (w 0x1d3c1fa80350856 0x13620d4c1eb0eb2 0xefc13941b58cc6 0x17544c98f5112ce) (w 0x1d644c285630bfa 0x7ac5cd81b50352 0x224412c86ca8353 0x96614891bf0e72)) (q (w 0x46cc12c8b810069 0x1d3c4fc80d901a6 0x3a64332875b0eb2 0x17348d9860084b3) (w 0x40f2139ce990e9a 0x8e40f983a301b2 0x1b3c39c82432256 0x178c575829723a6))) (q (q (w 0xfdc4ca82730baa 0x3a6400c899304b2 0x1d6c7a8874f0cca 0x2e6c0da8759130a) (w 0x264a0f9c1a903d6 0x6d40d481f32396 0x7ac3ad8759130a 0x276c01a41a99736)) (q (w 0x2d148da80ba836b 0x2f8c6548b030282 0xd4c20c875b13f2 0x3d547e3845a83e7) (w 0x10645f181f30282 0x74c0d441f386a6 0x1d3417a841484b3 0x107401a42738e9e)))) (q (q (q (w 0x96425b8b9a87eb 0x7ac0d481f30eb6 0x1c3c362845083e7 0x9cc1ce80d901a6) (w 0x1d3c3a589f9175e 0x3d2c86c42599f8e 0x7ac0d4875903e6 0x25e48c18df48353)) (q (w 0x158c0da899312ce 0x35940a18b9b0c0a 0x178c2ea8f510eb2 0x3b3c2e980d90e5e) (w 0x7ac0d4874d0b32 0x1de457d88d4836b 0x2bdc4c991d1195e 0x6d482990d91d32))) (q (q (w 0x2bac2e984d501b2 0x1cbc76785d50bc6 0x16643ad8f510eb2 0x6d60d481eb0e9a) (w 0x7ce06c812913f1 0x6d45cd86630e2d 0x7ac0d4874d0b36 0xd40a08566836b)) (q (w 0xe7420c841b20a6 0x177c5758fc709aa 0x7cc3a7872f1d9e 0x962139c74d0b36) (w 0x3d2c7aa80350836 0x7cc0da82731e36 0x1d340d485990b36 0x426c0f5875b0eb2))))))) (q (q (q (q (q (q (w 0xd943b541a98ec2 0x24fc6508c02836b 0x15342a48a8683d7 0x7ce3ce8433144e) (w 0x41ac60d8b890ef9 0x2e845f5891484b3 0x7ca139c8af11aa 0x8943d08dbd2362)) (q (w 0x6a411288590352 0x50c05784da83e7 0x181436285e301ba 0x289c2af87070bfa) (w 0x7cc3b3876b0cc6 0x1e745198dbd1c06 0x6a411287a10866 0x3cf413a907283e7))) (q (q (w 0x23643de90150892 0xefc2468ca71c82 0x36c1cc838f025a 0x259c2ea85df15d6) (w 0x1b142e585d30c0a 0x1c1c2a6854920d6 0x10bc1fb8dbd144e 0x1d2c3ce82250f42)) (q (w 0x3c647a887590e9a 0x9621b2c1a903e6 0x105c4b84259877e 0x9644b689091276) (w 0x1cc4151824702ce 0xe6481d838f2366 0x174c2ea8aeb01b6 0x15342fe86050d8a)))) (q (q (q (w 0xd94513855f0e0e 0x10bc2188dbd0d12 0x8941bb87a10f3a 0x1d6c7a887590e9a) (w 0x7ce0d481f31e32 0x6a60d4822510b2 0x896327854f0ca1 0xa8e2a6854b0c99)) (q (w 0xd9625988d10019 0xe3e3288f0d0c99 0x179c4f8820f21e5 0xe662f283dd1416) (w 0xc3c38a83591c39 0x10560d68b9716aa 0x1954667815f2285 0x6ac0af9144882f))) (q (q (w 0x1b4c4c644518c9e 0x12e64c78995096f 0xd226ac7151be1 0x3f5226ccbd30e0a) (w 0x34c2e4839d0a5e 0x1c545b591b92036 0x342448757082e 0x1c522b3c1a91cfe)) (q (w 0x171e328864d04de 0x17966fd8ddf0069 0x2d54187854d22d5 0x21e22f3c1ad172e) (w 0x26dc8a389150502 0x1662344c92f12de 0x1e7c8364717a02e 0x1cc625885988e5f))))) (q (q (q (q (w 0x253448d91391269 0xaf451e477d9382 0x224625689e490f3 0x32468c4a71f45) (w 0x173406c838f08e2 0x464c3ca49858b96 0x1a244a349db8cf6 0x279689191588d13)) (q (w 0x193a505c2710e29 0x28e61c78ad71466 0x2a1e4bb8d191239 0x37c2429cad310a5) (w 0x82c1d14ad38a96 0x15342a58b9695ef 0x2cf63818bc695f7 0x2d1630686d313b5))) (q (q (w 0x1db259ec5011679 0xb52184c6530612 0x214c50c42d5804a 0x1d64701485381b6) (w 0x2e262168dfa96d7 0x28e42f2912b1f79 0x39025c4c2c31712 0x253c3538e5b1b3e)) (q (w 0x264c5ea89c312ee 0x373a5cccf510312 0x25d473882a70636 0x2e6e4e08f0b1236) (w 0x25dc48e86a71b81 0x2e6e5cd8bd51386 0x2e6432884b31536 0xe9c5038f510d9e)))) (q (q (q (w 0x56c2ea806f0eae 0xfdc09481230596 0x37ec006909d196a 0x83c3b0802f102e) (w 0x21e48cf80231712 0x6a45b58a0d05ea 0xd438288cc8597 0x2ebc40bc00d0a06)) (q (w 0x2bd41654a9b9472 0x2a6c6fd8129083a 0x2dac0d48a0d05ea 0x2a6e33c8dfa8597) (w 0x56c01a8e751bbd 0x15b454d88171432 0x19745b582f5233e 0x56e50681a90596))) (q (q (w 0x37ec2f2824320d9 0x5940d08b9a8597 0xe9c50382410d9e 0x3642e683a30baa) (w 0xfdc51c842d083a 0x413c0118f510596 0x6a43b0919f10f2 0x56c10b82c916d6)) (q (w 0xbd66fd84d88597 0xbd451c80d91e4d 0x1e5226cc2170592 0x264c2f2c9951bfe) (w 0xd961fb81a906ca 0xb5c15386a71291 0x208c54487771e72 0x26543ca88e111be)))))) (q (q (q (q (q (w 0x6840b2899302ce 0x39c41538dce902f 0x253448d893512ea 0x205c2f28a9b9382) (w 0x6a41fb876d0632 0xdfc66b8e82902f 0xe9c26c86cf102e 0x10b420e80d90746)) (q (w 0xb24165874d1472 0x2dac0ad82f5042e 0x90c6ef42cb8352 0x3eac091803520da) (w 0x136632e82f5233e 0x5941bf83d514c9 0x394c367864706ca 0x36420e83a3074e))) (q (q (w 0x85c164800b000e 0x197c5b582f52022 0xb2c26c857b0cba 0x333a17ac1a902b6) (w 0x12cc17a80350e0a 0xb2c32e84d90af6 0x6a40ad80070016 0x25d4202872882b7)) (q (w 0xbd64e48f0b0597 0xd964ca87912129 0x233c533837fa226 0x45bc17a877909b3) (w 0xe9c029875705eb 0x1b140c1824722a6 0x1d8413081af034a 0x205e103802f10f2)))) (q (q (q (w 0x46fc0f8836d0031 0x14c3cf916f04ca 0x193c367802f10f2 0x457c4b340538352) (w 0x2f5446a882305ae 0x1e7e4ca89930ef2 0x264c4b383bf124d 0x640fb83190f3e)) (q (w 0xb0c0b381831baa 0xe74123874f054a 0x1754506887900a6 0x1b3c57582070bc6) (w 0x1b140d4864f04ca 0x320c0c1405396d6 0x1b1402991531f8e 0x174c0178a39102e))) (q (q (w 0x17542ef8aeb072e 0x344c284710946 0x28342e3887910a6 0x14e0ad8b6b0352) (w 0x10ac3cfc1230069 0x1f665dc87d8902f 0x8dc17a8817074a 0x17f47d585d515d6)) (q (w 0x197c3b087570eca 0xb542b683a702b6 0x6a432e8b6b10f2 0x2724165894c85eb) (w 0x28ec8a389bc8597 0x2284533837f0bca 0xb2c3bc88d7119e 0x28a42e985d509ca))))) (q (q (q (q (w 0xe9c17a82c30726 0x6a443c815b0cbe 0x1f644fc42f596d6 0x25fc3cf4393902e) (w 0x43a48d9479f93f2 0x3eac1c9879f1952 0x197c00d87570eca 0xbd40d488790cba)) (q (w 0x81c55d83a08727 0x17342388aeb09aa 0x60c5b586c50ba6 0x214c006865f10f2) (w 0x91c238914c8743 0x1c8226acf3f0b96 0x299c46b8bf306fe 0x37f21bfc775119e))) (q (q (w 0x25c448b89490646 0x1ef41bf8fad1262 0x1dd412388d904ea 0xd426a85d515d6) (w 0xb2c1d080d90736 0x41ac17a83930586 0x197c43c81830d8a 0x56c429800d00a6)) (q (w 0xe8217acb6b0352 0xf3c01a80d92276 0xbd48e0802722a6 0x214c0c1800d0e2e) (w 0x14c362865f10f2 0x28345b5815b0352 0x178c06c872e80a7 0xb5428385cb0ba6)))) (q (q (q (w 0x317c0c341838016 0x28e41ce81830482 0x41b4164887916d6 0x3d1406c80350422) (w 0xfdc88941838016 0x9041ce908b05ab 0x60c32f8765030e 0x36401a906d0422)) (q (w 0x6a443c904f1e8a 0x14c164800b02b6 0x282c0f191be8307 0x3e4c38a826519a2) (w 0x25c20f1c2c90342 0x1a2436989e51cb6 0xbd454389c285eb 0x235446c8bb50f7a))) (q (q (w 0x2a6c2f287771abe 0x193c72e83f70312 0x41b4017871508a2 0xb2400381e3227e) (w 0xc6400585c70966 0x138a0f1d06b074e 0x1594836908d110a 0xf5c1718e790bbe)) (q (w 0x1c5b581e31d06 0x56c2e384b30eda 0x6a42bd80530016 0xe720f1c1830e9a) (w 0x56432782e39416 0x193a17ac2c902ae 0x36438a83a302be 0x78c17a906d005e)))))))) (q (q (q (q (q (q (w 0x14c164815b0352 0x1c7c7d6911283c7 0xb2c3bb88d717e6 0x282c2b384150aa6) (w 0x90432a8aeb0d9e 0x1d34164800702ae 0x56c362906b0cbe 0x78c32e84b316d6)) (q (w 0x15ec029800b0352 0x105a17ac3a70306 0x41b4017871505aa 0x197c164800705ea) (w 0x78c32e84b302b6 0x15ec029800b0352 0xb8c32a42f58306 0xb8e164815702b2))) (q (q (w 0x36438a912d0745 0xbd4171906d005e 0x6a40f1865d0966 0x14c164800b02b6) (w 0x105a0f1c1830af6 0x1c017841d0e2a 0xb8a17ac2c90016 0xd4836907b227e)) (q (w 0x1d9c32e84b305ea 0x1d342bd81e3151e 0x56c029800b0306 0x1aec34640538352) (w 0x2acc8cf415b841e 0x60e32b86ef02b6 0xfdc4c98bd51329 0xd43b380d913f2)))) (q (q (q (w 0x39d439c86cf0df6 0x47045b583a7047a 0x214c4c285d5001a 0x14c32b8a0d0306) (w 0x3a640f541e38352 0xe7c1fb842d0362 0x194437d80d91ba2 0x2dac43c864d071e)) (q (w 0x214c4c285d50e2e 0x14c32b8a0d0306 0xe720f5c1e30352 0xbc1038a391ba2) (w 0x11c40f542e38cae 0x47040f182e3072e 0x60c5068853001a 0x4aa0f1c1a900a6))) (q (q (w 0xb8c01a841d167e 0x177c0f18fc70532 0x214c00689852382 0x14c0c18657141a) (w 0x2acc7a2412b8352 0x2c520803501b2 0x14c32b81830256 0x2bac2e540538352)) (q (w 0x1404381866d141a 0x20344ef412b967a 0x95408e81838402 0x5b44ca8bd5212a) (w 0x26343068a370c5e 0x23544678c0914ce 0x41ac0d389930ef2 0x78c8e8899283c7))))) (q (q (q (q (w 0x1db20f1c47d1ea2 0x78c24684e103b2 0x1934367821d0baa 0x41ac69a877483b3) (w 0x1b3c2a481d922e6 0x12b423d864d08fa 0x177c57580db001a 0xa8c2e585d30baa)) (q (w 0x4ac2988377044a 0x6a40298a0d10f2 0xb545d741d996d6 0x224400681a90cbe) (w 0x2dac0ec86c501ba 0x6a40298a0d0256 0x1384863801683b3 0x152424681e39606))) (q (q (w 0x34256847b0c9a 0x172c2e985df01b6 0x7ae50681a90546 0x174c20c854d15a5) (w 0x224400680db175e 0x7640f586c501ba 0x4ac0198b6b141a 0x234206ec1a900a6)) (q (w 0x13643ba41d98abe 0x7ae835916f0596 0x6840d685cb0baa 0x4ac5b582250546) (w 0x6a402980dd10f2 0x7ae0d681ea85c7 0x59489f82d50739 0x1754575820b03d6)))) (q (q (q (w 0x37416488790256 0x6a4171865f16d6 0x15142fe41eb80a6 0x14c0f582e38b96) (w 0xbd625b898e83d7 0x264c25c8b151329 0x3f1c105839d07ee 0x41ac2ea85df15d6)) (q (w 0x4ac5b580dd0592 0xb8c0d481eb00a6 0x2bc00b41eb80a6 0x1db478a85ff05c7) (w 0x45ba1bfc4a70abe 0x1ddc4678a6706ca 0xe9c83582cb2226 0xd945828e8286cb))) (q (q (w 0x1714362837f0912 0x57c21e83a502c2 0x89415181a1035a 0x4ac019803116d6) (w 0xb2400581a900a6 0xdfe0f5874d01ba 0x10f412081ad1461 0x1714105917d0746)) (q (w 0x5821c9c2c915d6 0x2c14014416186ca 0xe7c10580d30b92 0x19521b2c2c9073a) (w 0xe542e7854b0a9a 0x5841b2913f02ca 0x44f432f82c9087a 0x4ac1bf86c50016)))))) (q (q (q (q (q (w 0x3740f5839316d6 0x6a402980310066 0x1c58c85e682c3 0x4ac0b082d50592) (w 0xe4c1bf865f0af6 0xc401980dd03d6 0x2c120b0c1a900a6 0x5f438842d589e6)) (q (w 0xd342e782ed05de 0x3a0c517843d15f6 0x1b141c9816105aa 0x2dac1bf865f227a) (w 0x14c09580330062 0x374164800b0352 0x2baa0b0c1eb0e9a 0x3f1c1b2437fa2fa))) (q (q (w 0x21fa16ac37f05aa 0x1c8407985130452 0x2a245f98c870e3e 0x2c543ca88df11c6) (w 0x264c4c78995096e 0x1b1416a83f720d6 0x7ac0b08ab3227a 0x2dac2d680dd0016)) (q (w 0x3760d480530256 0x1cfc39b823f235d 0x37432b86f90ac6 0x444a029c1a900a6) (w 0x15342a583090cbe 0x2ebc2e983f7087a 0xc4019800d01b6 0x187c30e87510e96)))) (q (q (q (w 0x3760d480530c36 0x1d4406e885313fd 0x3760d480530c36 0x6c437806f00ad) (w 0x178c5a488b303b2 0x2ebc50c91170832 0xc4398800d01b6 0x214c00640578352)) (q (w 0x1d2c06e8a8f00ae 0x187c30e87530ea2 0x2b540d480530c36 0x14e0d480530e96) (w 0x15e133826b0c9d 0x36e13282610c9d 0x3764ba84051299 0x289a095ca410069))) (q (q (w 0x6a40b0c7a115b6 0x10c47c741d980a6 0x9867f788c483d7 0x9961518471071d) (w 0x69c1ab8f1118a5 0xc263828e6685ab 0xca403a883116e5 0x1d9a03ac4950322)) (q (w 0x44744ac43658cd2 0x2c23c82cc86ff 0x49c2e98f450012 0x1a9c62c42cd8872) (w 0xebc64d882a871f 0xe5608485728727 0x239a1cbc3bf15cd 0xaa4566439b865e))))) (q (q (q (q (w 0x105621a8f8e8743 0x2ff220bc61d0ead 0x3a344dd4451826a 0x28ec61844899382) (w 0x2a243e98489190e 0x115c0e682468913 0x311c67841cd852a 0x116c87a845e848f)) (q (w 0x7e4121873a8967 0x5fc0fc44b7852e 0xd2c1884297852e 0x136633081f089ab) (w 0x3d12283c4a308f5 0x3eba2b3c54b08e2 0x5474b45739cea 0x159e2b385d28b8b))) (q (q (w 0x1e922e3c1a71f71 0x91c3c245c98252 0xa0448d42478f12 0x24341d48d688bcb) (w 0x91407f83f28bcf 0x116422f8fc707be 0x186c32f830887e7 0xeae1d58a028613)) (q (w 0x19fa317c327139d 0x20c26a466d8402 0x1a6c39044d58576 0x8d410d427f84fe) (w 0xdf481481968cff 0x1fec434850f03fa 0xadc15a87ab000a 0x2ea415b82b507f6)))) (q (w 0xdf680f87a0800b 0x187c46243fb95b6 0x57c0d8450f8e96 0x3240a383888d13) (w 0x251c74689488713 0x49c2b38ef48d37 0x37dc57b0252 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1144050660432199899),(2,20741763426724249177349645951421844884375848835289084802285607),(8,812168459339776419804129820712),(16,224855228514332),(22,222656339492894),(28,767561212363858469187100270645),(39,819753549076562071),(41,139654688628923),(43,1044962122311000235),(46,76776087785508279439130748),(58,255045269985431156882185461785),(61,421968579764885573702909716409178833223698),(69,968380583385489559),(74,131955422748872),(88,57732997009081030029770888),(99,57491017589530227767376192838092308498),(107,986394981894971547),(109,1044962122311016623),(110,9298023804342151118911),(118,53175285961242823747539360430483111965),(124,1139547610627662010),(126,7121289990348714778773),(132,1914091971288031279),(135,210015244001311),(136,1720444882751512638),(137,1270064574820999191),(141,115463853326510728799469599),(143,119857573224594),(149,8892375605648972603550),(162,195720317820963),(165,89620667891861),(168,10994736877532027912235),(169,1342130966160039973),(170,1032474335145509418911721095203),(173,8892402629447102455981),(174,206716306726937),(176,17114652859),(180,15237474504785585840163),(183,4464382312605236477972),(188,38219118427438765120341634694876725400),(193,23576193511987594215571486),(199,1612358492499599401),(206,58337459986447837324140680),(209,70124486763723117825433736),(212,16711991515),(218,136905573703833),(222,1139540462862434485),(225,1080956278068961333),(230,4787126568747871563520468321624224),(233,12953542825),(236,16711901371),(237,71335294313361752313847966),(241,9187523498183606452417),(242,128108541468858),(244,101716705083529),(245,140203236221103),(249,136905305669851),(260,1139541013625012377),(265,968380583385440407),(271,1342104578082299938),(272,8892389092256921264297),(274,1044962122311262374),(277,126941897095516477280682037),(291,626471413208890030131168886964),(293,29231214808626033813761762493379106538569716686866),(294,9298240003514221715480),(295,115463336817676664395079716),(297,1342104577746755623),(299,14765531289),(300,5111761502069724442096907336458276),(304,604170356437490934879188353170),(306,8560329705973593170078),(313,8519191440251583754826589336731713),(316,4612194981814492168239),(317,1486240109874995269),(319,13577312605488443564077),(321,69827377897575),(322,6491123774564741343056225133461536),(323,33852800929542432855785502),(324,4686036004055584063548),(325,73753145952613552061112501),(326,72846562326916017488928959),(331,72846340749793457857699976),(336,1080969476504428716),(337,1044962122311262411),(348,14020390286112150356027),(355,64987179291726390381420702),(357,628949711139100004545482522748),(358,332154474476080349412515855937327227895982),(362,75264192600716638376313001),(367,762654482295209178314668474392),(369,101716101177481),(373,846777897163456660),(376,9002835366219215044756),(378,131957099847791),(380,1040437629345521833),(381,1022646675111050293410137563159),(383,767580859659038056000489144342),(388,1121525515335098537),(394,7932969250889076621465),(399,864774695164502069),(402,105565331324985),(434,136905573867689),(444,139103993299125),(445,132505916776608),(446,140201558466734),(447,93095774477393747963609190),(452,427441509965115563361383630296997228150802),(455,563012083210911804),(456,14362042451),(457,1400688210837250107),(458,578549976681053280480128604290024540119074),(459,4612100385330925314068),(460,76473229078274965308424379),(461,6198790591647723200536),(464,160950945671178494502137888804),(469,14499483151245609754652),(472,581901641568073349944506171554),(475,1711436585461309485),(485,37479504601416623416770588),(494,139101912670395),(495,112163139592373),(496,7933005281335363149977),(502,1080994218401947820),(503,1612350796187099174),(504,1663173),(505,76171071311253015941808304),(506,927847638929727662),(509,140203236188334),(518,8892402629995650359469),(520,1720444884227645487),(521,1751970081485447198),(522,140203236188335),(523,1099005316765868210),(543,1144028117624897718),(545,623991299749885082857206480954),(550,13909408017268712341533),(551,131954281685163),(552,58337681405927365620785305),(562,1148547112294269115),(564,120960239280285),(566,1080992568865448047),(579,4612172442925231693850),(580,1032518163946133974162864980042),(587,1612349146651091011),(588,13208377722364716834895),(601,623980117481228583114309370012),(603,596759038582046463027678879880),(604,139654084771951),(607,229253677752355),(613,93696436745360302324047897),(614,15637995717),(617,15638077637),(618,855784546662342809),(620,69822882502621565881204900),(631,418884248469479468),(638,314470019238834525277763575849),(643,69823804956933137469309123),(645,810731500172943415),(646,12765570287405265166362),(647,69823841733316148160954516),(651,1603420571739988004),(665,13208364209366475874383),(669,1139544860841746618),(670,5152328796552643817759485734535341),(672,819742003801809045),(682,9335110951675620638893),(686,132507057873052),(691,1053962723422429338),(697,73753219748578353382531220),(706,119861130453155),(722,136904768495799),(729,209465488818238),(735,1720444884026613839),(737,71335294322393693130547373),(738,574473699359187614264108327065),(739,77077581330128137985908905),(740,140203705753751),(750,4575211414528438140956),(754,9297915686064317014065),(755,756671262214283317),(762,1607854893543809118),(764,3505286745255513014302),(779,1612347497383321641),(780,139104597401793),(786,42208100627671938361622560404321304638),(791,819747499278868537),(795,869299194036461723),(821,1139544858761207973),(822,60153611234756722313895573175625154594),(824,71335294173754012357468323),(828,13960208543),(831,1053937981793280162),(832,13355951675504417628234),(835,120410483466397),(836,819750801170038951),(845,109416642166221696641089590),(855,968380035038912648),(858,37480832969676653955743772),(866,138554573168874),(867,71939757254703061325463722),(881,1612347497383387183),(886,139104932815041),(893,1053962723757908127),(903,1144046262788374758),(904,112161730027669),(907,1040449725516759186),(916,628949711139100004544542638142),(932,231453774987314),(948,1121530461124223145),(958,623994322064434119430143565906),(960,5132009245422529694200368941252754),(961,9335174003719872667816),(972,4685968447312394436646),(979,213859441066002),(980,563016481458847800),(981,216058464321554),(982,26374594578),(983,218257487577106),(984,222655534088210),(985,220457182003228),(986,224855362748446),(987,4612194985665668808784),(988,855785096552456355),(989,3481897),(990,3547457),(991,208915598319661),(993,3252489),(994,213310356422684),(995,140203907203230),(996,217708402933788),(997,220457316237342),(998,222656205258780),(999,8892199941622730186912),(1000,213860246470686),(1001,3416427),(1002,217708537167902),(1003,130869835760325128897200163),(1005,13909417057456738754619),(1006,127244054529256658508742681),(1007,3252501),(1009,9408924958914407514294),(1010,3219739),(1014,594269556538370445468379701408),(1015,3383643),(1016,3416379),(1017,14314907612571175788578),(1018,3219749),(1019,3252517),(1020,1085496718383702214),(1022,3252519),(1026,3449129),(1027,1711436584052072507),(1028,3547433),(1029,4612231016109069262903),(1030,3219755),(1032,9335128990815356608715),(1038,3416411),(1040,119855291031639),(1041,3449141),(1043,3547445),(1044,107605171330660042675683368),(1046,120960239280281),(1051,3383611),(1052,229254751731762),(1053,1612415124798767214),(1054,309507981736482249234144673822),(1055,1076480721894891706),(1056,3219773),(1057,229256563843149),(1058,3219787),(1059,1040449725583925415),(1060,195719647174733),(1061,1139516821147672730),(1066,3219805),(1068,17114734779),(1069,1062978720179642575),(1071,3252551),(1073,3481929),(1074,3187019),(1075,72846340961481333518287016),(1080,3383639),(1081,3449175),(1083,563006582632587305),(1084,1121520566123585717),(1085,8892389116999288766630),(1086,37783101291024319775170601),(1087,418884248469340188),(1088,255041944849050336551080484882),(1089,1071985919098699949),(1092,132506655056073),(1093,7121289990348714778777),(1094,3481957),(1098,136905372475561),(1099,15532428756830967447588),(1101,107900798860221099312390203),(1102,7416419872882147139732),(1104,3481963),(1105,7220852289221464919815161859260444),(1106,963872586918969395),(1107,33854018603831621241389086),(1108,11363487116369768685587),(1112,8781690634858913194150),(1113,1121502422638174372),(1114,242661032745497172557686931464),(1115,136905372393641),(1116,96716463916148333144834089),(1117,8707921672961711882405),(1118,1121530463137636536),(1121,6936818042713054314645),(1122,73751264213560905136619668),(1125,11363757331797856657449),(1126,76171182144862937689981130),(1129,70729244753853575647313979),(1133,93090719474970923953963037),(1134,8855247895680877289528),(1143,13355938164705535516714),(1150,1860040527677186101),(1189,9372062987717371166783),(1192,579413973687899006572616859706),(1199,17114292407),(1200,38884584360812187746760210341031297080),(1201,1144019870682701883),(1213,11363757365882918445097),(1215,846779546229661850),(1216,1135039063399309484),(1250,846779545692692634),(1251,869298094726373530),(1253,14764613665),(1254,604172774547402601065673072697),(1256,140201558548654),(1257,8560329690579088072873),(1258,1044962121572991145),(1259,14430134434),(1260,544989436484976690),(1261,38387453542908282603651134),(1262,8523251546600273944726),(1263,215509513912350),(1264,2877989338365145890834),(1265,93698614028676679063814200),(1267,127008023134409),(1268,1711436585125814325),(1269,1711436585461358645),(1270,1720444884026351671),(1271,869299194237984922),(1272,139104127639708),(1273,4685981960308353646633),(1274,3383607),(1275,13960257730),(1277,13960224921),(1278,8154307658476785270941),(1279,15504007314),(1280,167680623869980),(1281,216059135492124),(1282,2878034374362090684444),(1283,8781708649255677542556),(1284,1139541013624758459),(1285,9372026984762365821119),(1286,14698569890),(1287,1099007517198532786),(1288,93695551328666912121307177),(1289,93694961032856553415655449),(1290,544994935116955704),(1291,7121289991998116454554),(1293,140203705983135),(1294,3481959),(1295,2941239),(1296,1720444883556851791),(1297,9039990093386020774063),(1298,17114734799),(1299,140201558532283),(1301,139104597156043),(1302,1053937981860438183),(1305,131404995747998),(1306,3383659),(1308,8560329705973794463902),(1309,1630371791967707210),(1310,1121520566123536562),(1311,132507192058014),(1313,1630365194897940522),(1314,136905372377257),(1315,1139515171880214682),(1316,115757045584086491657052185),(1317,8560329699926614810820),(1318,195720318345252),(1319,3383655),(1320,11363757331797856657444),(1321,139104060186805),(1322,1121496924677259414),(1323,8523413693780588830886),(1324,136904768495797),(1325,4685981958111276711986),(1326,136905573802167),(1327,195719982514212),(1328,13208364209366475857993),(1329,4464621033075992174633),(1331,3383679),(1332,3137913),(1333,8892393620047616549039),(1334,37783101309035419548426281),(1335,869295345343127705),(1336,136904768397481),(1337,4464364296557258113044),(1338,139101912703165),(1339,94903075195733588503314474),(1340,869295893421129864),(1341,8892199941622528811161),(1342,16174882976),(1343,869299193969549462),(1344,34156102471260893316792361),(1345,1148524020402397338),(1346,138665908974841367788668502024),(1348,3416445),(1349,1040449725517029526),(1350,140203907670206),(1352,169881123831858),(1353,1121500773102297238),(1354,4464607518428148195369),(1355,4686036006805235810352),(1356,869297544769233046),(1358,8892199942722040438944),(1359,7933005284633897877655),(1360,1603350194404778020),(1361,195720250826797),(1362,210015244378174),(1363,100065961246871),(1364,27649843256),(1365,25703686200),(1366,572023680512016440),(1367,38387859294705713217495081),(1368,3449209),(1369,16712007891),(1370,73751411801025943231070356),(1371,127008023060630),(1372,136905574195401),(1374,197370860912702),(1375,4686017992406457630776),(1376,139104396091548),(1377,3416421),(1378,572023680512278584),(1379,3416373),(1380,16711688373),(1381,210015244394575),(1382,160950945671164982053787009060),(1383,16711590041),(1384,16711606453),(1386,136905574195431),(1387,113262516822174),(1388,8781695141208057897161),(1389,17114652879),(1390,8781695141208057634985),(1391,1612358493171146790),(1392,196819494158374),(1393,196819964190790),(1394,1612358493171146822),(1396,37782326334113491792052260),(1397,14832853164),(1398,1720444883556876367),(1399,1139544860908855477),(1400,544992184458739750),(1401,11363446581224343371796),(1403,6936818042713255731354),(1404,11585118262331840045082),(1405,1040445327000658083),(1406,8892199941622327484576),(1407,1711436585461309493),(1408,1711436585461358651),(1409,136904768495769),(1411,23576414949485369715179550),(1412,486442641329258546),(1413,89464679944441726964629529),(1414,1720444882952658999),(1415,2924855),(1416,17114734827),(1417,62266837916149347347841170),(1419,1071985919501590726),(1421,27918278712),(1422,11363685296194319745077),(1423,1071984270166999079),(1424,1071984270165958695),(1425,11476992165),(1426,8523224525002509672598),(1427,7748648061243099940566988172492855),(1428,7084410014100092207265),(1429,8892375605650315206863),(1430,118211393167510),(1431,64986552030362042941857945),(1432,70124486727690471777525896),(1433,71939646596776409353797790),(1434,9334921797192333541524),(1435,1058450378654703779),(1436,905329639316201622),(1437,17114341559),(1439,869298093987979415),(1440,17114472655),(1441,279794096210731191758800437289),(1442,4685981960860928131134),(1443,8892375605649106927791),(1444,14832672962),(1445,1071984270166769859),(1446,130307833176236),(1447,17114390721),(1448,16980123805),(1449,7121298996998348071081),(1450,1040435979809480854),(1451,70126220762173494508462216),(1452,38388006954229444257472567),(1453,3984938108422833217577),(1454,1144051210993402086),(1455,1711436584052072501),(1456,208915598762076),(1457,11363739320698083385380),(1458,11806208973589176557600),(1459,6166585413865649138679527527186440),(1460,11437846115788584837142),(1462,544997684500004920),(1463,38387453335714659312222246),(1464,208915598762044),(1465,13208332681418425950249),(1466,228706942304318),(1467,11437373174605591011353),(1468,1711436585058926652),(1469,213860850753570),(1470,1603340847549096009),(1471,7121289989799294664864),(1472,16174932128),(1473,107605761626473150496022564),(1474,11437274092115052650518),(1475,31133455732202860324511785),(1477,1612358492768493638),(1478,486442641329111076),(1479,195720318378020),(1480,544994935116857380),(1481,139104597270716),(1482,1044962120432017571),(1483,1071983718196240547),(1486,1720444884228071518),(1487,11364045560524539576356),(1488,13577312605488510672937),(1489,936859232539041861),(1490,11363464596172608708628),(1491,905323042246467737),(1492,227055728476210),(1493,11584848046354197815322),(1494,1612349146650828835),(1496,3449191),(1497,626470505776470891033460605081),(1498,3449143),(1499,1724940786870951977),(1500,8523251547150365376687),(1501,314464276250909056229360156710),(1502,13208364209366475661353),(1503,14094177265709348806766),(1504,1603335347977494569),(1505,1603340847884443689),(1506,11363757335096324431908),(1507,1071985917487964323),(1508,1612350796187099206),(1509,11363464596172608782377),(1510,25569468472),(1511,563016480049299512),(1512,563016481123303480),(1513,1071985916682657955),(1515,855787295844245658),(1516,8818115693111492984892),(1517,15532644931812305838116),(1518,3137905),(1519,16712007861),(1520,108208232837426736717086790),(1522,140203907358895),(1523,1711436584052023349),(1524,230905831194684),(1526,1603343596931948585),(1527,11437945201585510613051),(1528,1720444884026400827),(1529,3481969),(1530,8781695141208057520291),(1531,17114734823),(1532,604186374962882274493014966424),(1533,210019539738734),(1535,100067638714425),(1536,1657393389933281360),(1538,38388006873149807222235158),(1539,114856808165338543607906412),(1540,3449189),(1541,1099002567986733239),(1542,17114685671),(1543,13577312604387119996969),(1544,1891580570220855356),(1545,13245041498890372005926),(1546,11363464597822077575204),(1547,139102986444981),(1548,32644797429120939409686569),(1549,15705358435),(1550,11474446829830801907753),(1551,102266796671027),(1552,9408924972659376513193),(1553,1148557009912471767),(1555,8486470661089399423126),(1556,114852565035841494197010497),(1557,9003069578141601644725),(1558,16980582632),(1559,767595366990482119991082410043),(1561,136902687924377),(1562,74961296959429793220690089),(1563,923343489412317364),(1564,16980353196),(1565,544968543952085028),(1566,1076488965346123938),(1567,1720444882482872351),(1568,1720444882482815007),(1569,9335151491219226722459),(1570,1139544860909068498),(1571,131957302050973),(1572,1720444882952609847),(1573,14094177265709348806750),(1574,14094177263506634424379),(1575,11585127268431583174682),(1576,15532653962653879164969),(1577,8523251547150365376681),(1578,13135541006139197554724),(1579,114362162864313),(1580,4612194985665668710460),(1581,4612194985665668546608),(1582,196819964190758),(1583,136904768495785),(1584,14630445139),(1585,16107151469),(1586,242662544862056433570168586265),(1587,1139547610761666747),(1588,208919893876844),(1589,136902688039081),(1590,918833841128644764),(1591,8892199941072571670681),(1592,563012083210747952),(1593,1711436585461702716),(1594,58337681405931763935813792),(1595,14362542201),(1596,4169446090902021226537),(1597,1080995317913796767),(1598,7121289988698977624212),(1599,118211594494147),(1600,881445951957044213214049804316),(1602,8892375589155761365145),(1603,1711499815500619836),(1604,73752002137368698985742489),(1605,855787295844245674),(1606,1720444883825385566),(1607,14362935417),(1608,195720318378052),(1609,8892402627248079315142),(1610,127008023060649),(1611,9335151485721735815352),(1612,16912359533),(1615,126452360945775),(1617,1058459174680486046),(1621,15704399981),(1622,139104597401788),(1623,5152311464786228842970836133462141),(1624,3252549),(1625,22971951976621062603735068),(1627,8892402629444485013660),(1628,1085498365570457769),(1629,34156213174254879254159401),(1630,968387181260513431),(1631,1040449725516857497),(1632,8892402629447102578844),(1633,93091900048575593386844185),(1634,7464694291124310845380987174928431),(1635,1711436584051974173),(1636,8523364145387386757278),(1637,1067481766225600674),(1638,139104060145845),(1640,8818561578617231671459),(1641,13135135722857952739382),(1642,819747501359702073),(1644,96718677547955176495046704),(1645,8781713157803979694253),(1646,11437260581316170539046),(1647,120960239247517),(1649,445899247150415890),(1650,1878054926186668085),(1651,1884259),(1652,229263610101810),(1653,4685914397519326462002),(1654,4685914399168258334775),(1655,136905573802137),(1657,1603340298128564265),(1658,136905574113481),(1659,104575551794423932041486355),(1660,152287461081116),(1661,27505866598602031528951835),(1662,136905573720217),(1663,1121530463808970936),(1664,968389381626019993),(1665,206716306628649),(1666,38386272807148185243189276),(1667,563009331411722281),(1668,11437553315291949621270),(1669,71637488735172821102379162),(1670,767599597861852779397077336086),(1671,869298093988061337),(1672,911196413097157770067122667600),(1673,27506124907062259125338139),(1674,13208440772759499759657),(1675,7932955736791659724953),(1676,96718234826099057001693225),(1677,31132717844412317951049746),(1678,1878054926790713394),(1679,118211594346649),(1680,4464621033075992297528),(1681,1720444882952609823),(1682,218259165700130),(1683,968389382431424665),(1684,14093884491596093153335),(1685,11363739317399145783337),(1686,14093884491596361588791),(1688,1139544861915447452),(1689,8154307660125851435165),(1691,9039976582587138564269),(1692,1040444774828761246),(1693,195729982054436),(1694,170980635459634),(1695,14430126103),(1696,14020606465495427686492),(1697,128657222557782),(1698,8855473088856519991360),(1699,11585406543835483824178),(1700,8892393622246505341086),(1701,1711473419906547771),(1702,1040449724778659998),(1703,1040449725517078678),(1704,8523364151435908800665),(1705,9371810782839703584831),(1706,139104932602009),(1707,93699684065875466513735730),(1708,125736218285663139643449394),(1709,102266125508775),(1710,8892402627248079429833),(1712,8855473082259450224692),(1715,90069069184355891866329122),(1716,544968544220520489),(1717,136905372786872),(1718,8892393620597372362925),(1719,2804103272982229721106),(1720,132505916743840),(1721,131956831412335),(1722,933445176447453751115191377970),(1723,136904768299161),(1724,208915598368813),(1725,113262651236535),(1726,1085495067035615368),(1727,139101912670389),(1728,1711473419906588731),(1729,11363613216609780801565),(1730,10920724722354997215240),(1731,8781690634857772146863),(1732,2877899259225504448536),(1733,31133049908326391303356434),(1734,104575551798932480008347677),(1735,1099007515789058211),(1736,1099007515789025443),(1737,1053954476615459010),(1738,1720444882952659003),(1739,231454110531634),(1740,13020618931),(1741,14462634706242028232770),(1742,115158117364035134364770354),(1744,9187564030580252770440),(1745,2576175524320915724159657292742676),(1747,563016477834649641),(1748,107606351922292306368372777),(1749,118211594346655),(1750,1612349146650714147),(1751,1080977173689917599),(1752,10920972421984172711944),(1753,1139531664554631277),(1754,1720444884227678255),(1755,7084410014100092207259),(1756,209463542431794),(1757,869299194305052831),(1758,17114341563),(1759,5050909320591770751523452421161126),(1761,4612194960923368546345),(1762,413832544966538669154628069132443368849432),(1763,1720444884228071486),(1764,16443433158),(1765,230905831325756),(1766,139103053553853),(1767,2292073236158309922888093182271524),(1769,89464679908407982143356964),(1770,136905573605529),(1771,26106159122),(1772,544994935116832809),(1773,14316384837781590286364),(1774,93696436785893249061896230),(1775,1062978720179380399),(1776,115463853326510728799469615),(1777,7121298999197572677802),(1778,9334921800491271078058),(1779,544994384287301682),(1780,17114341535),(1781,22971952030670855738851356),(1782,37782916801080429493321778),(1783,14021128846211247677481),(1784,5050909321196418182810300444950690),(1785,136905372541112),(1787,115457101651563058035015710),(1788,1121530463137497257),(1794,9372022455321329320094),(1795,720660062145798165),(1796,13208364209366475989071),(1797,8670825501388973662362),(1798,11806208975238511042597),(1799,792374714829109685930913316909),(1800,1139513522209980564),(1801,11363464596172608692259),(1802,1445724207110955067),(1803,37782916652445147639250992),(1804,37783101322573157069398057),(1805,69520023853916902279889046),(1808,968380035307593881),(1809,140203705983159),(1810,195717969240100),(1811,1720444883825385534),(1812,7932955736241568268447),(1813,1720444882751307807),(1814,1711436583984922653),(1815,3984960626420970070057),(1816,8892402627248079167657),(1817,14093884491596361850967),(1818,117658147291287),(1819,208915598417965),(1820,7932955736791659724959),(1821,7121298996997744017558),(1822,1387139475112747028),(1823,886454532439454422123831173156),(1825,14093884489945752018975),(1826,1071985919434211494),(1827,75262569062031781549850772),(1828,66801195160903945496641682),(1830,52178243255081260601996605983754985491),(1831,120410416455866),(1832,1720444884026613847),(1834,34155032438498081972142108),(1835,73752260351253334273065112),(1836,8855491124149307170868),(1837,11437274093764252966950),(1839,113262516879511),(1840,13020602547),(1841,860288694569083016),(1842,1603350193397932105),(1844,1085494518957334697),(1845,16175038665),(1846,126455917600820),(1847,139104597450939),(1848,1135006073419169829),(1849,932356736383549611),(1850,15906611389),(1851,1878060973500547109),(1853,31132865413871204544430121),(1854,136904701288617),(1855,13020651699),(1856,73753219672018809186042020),(1857,112162871140533),(1858,206721072414841),(1859,208922913775708),(1860,107212853936277),(1861,14130498728526183071792),(1862,1630365194897940554),(1863,1139515171880214698),(1864,1121530463808577705),(1865,6863008519275973943350),(1866,869297544702107805),(1867,70126184003807081819349128),(1868,136905372278937),(1869,242662544862056434120058617881),(1870,140203773247671),(1871,15235383493),(1872,10403119253),(1873,563012082405703748),(1874,7748737161489540230007468514304082),(1875,1711436585126027341),(1876,195721459228708),(1878,53174251885207593049578039965913694264),(1880,73751264213560904868102295),(1881,129207382008003),(1882,14093884491596361637947),(1883,1657386792527847503),(1884,64987548177061670326337688),(1885,1711436585125814331),(1886,1720444883556638767),(1887,8523265061247782371497),(1888,93696215424967663082061846),(1889,14499703843022526840860),(1890,16980517045),(1891,1099002567986733237),(1892,1243039128766054421),(1893,572023680512041015),(1894,1139544862318485724),(1895,126457461932231),(1896,4685968447310448222249),(1897,1747458785142210588),(1898,206716306726953),(1899,15704498285),(1901,1720444882952658975),(1902,11216124833512066236456),(1903,13691838661),(1904,9187577533129911623826),(1905,1085496718316462281),(1906,1720571878760570927),(1907,139104932954332),(1908,11437233557519181594646),(1909,13691822243),(1910,136905573703849),(1911,136905573802153),(1912,98966986522773),(1913,138554572267623),(1915,93694961005834405559975955),(1916,8781713157805590405283),(1917,1139540462862295221),(1919,11437553318590417379366),(1920,1711436585125765173),(1921,314465182133603519358162083865),(1922,968374537346662553),(1923,11437553315291949621286),(1924,1139544860908855483),(1925,1103481972586381366),(1927,70125113998057619821199513),(1928,574474002033287802400930152614),(1929,17114767575),(1930,1044945627757691016),(1931,70126184003805981972119688),(1932,16712114300),(1933,134704604504265),(1934,8855513644349823500479),(1935,140203504705711),(1936,17114685647),(1937,140203504623791),(1940,139653682085999),(1942,118211594150041),(1943,195720318345284),(1944,14462756321575989264414),(1945,102265051635863),(1946,1080966173539803194),(1947,1080969472074686528),(1949,7084410014100092207255),(1952,4612172461069388365874),(1953,134705678311625),(1954,8634062630277011226778),(1955,932350688801276086),(1956,114912455409822),(1957,136905372541121),(1958,8634112159975696826495),(1959,4686036004055584088123),(1960,16712114228),(1961,115465033918148490453106719),(1963,38387453497865138430525490),(1964,8781695141208057634991),(1965,13208972256890768416871),(1966,70126220762172394527023240),(1967,864788446912536744),(1968,38388006967748489812336681),(1969,1080984870674071752),(1970,873787398823288983),(1971,11437553315291882373142),(1972,66499000662538279508492443),(1973,8855473100950074122326),(1974,767593555003750291345859493947),(1975,1139540462862434497),(1976,8892199941622528843936),(1977,140201558548671),(1978,767595368392479715489584840816),(1979,8892393607402762928297),(1980,275402814367539348174450523784103093035795858231377948),(1981,1697925786579247163),(1982,139653681111143),(1983,140201558532279),(1984,4612231013360290193464),(1985,8634112153374935605300),(1987,102266796236863),(1988,1085498367919579337),(1989,990912328639176863),(1990,134705678311631),(1992,963877533245440151),(1993,9187550532427431878822),(1994,1139516820879220884),(1995,119860459299015),(1996,7416460417375099273374),(1997,860289794953273506),(1998,71335294344902343740719266),(1999,1076460377775333538),(2000,9335124487216131555484),(2002,1067454278904684692),(2003,1148536115030311064),(2004,77077618151555392228245686),(2005,131955221397664),(2008,1139510223473844372),(2009,981888633220063378),(2010,4685796232327844858647966997840024),(2011,4464553463685533098037),(2013,1085494517682479270),(2015,132507192090782),(2016,945824577541351404649922805790),(2017,7121285486749557342374),(2018,75262569062031781012930706),(2020,4464594007628192350258),(2021,210564597424181),(2022,139104060408019),(2023,9335002860335821774996),(2024,1058459173606678686),(2025,16040820943),(2027,1053959968133062742),(2028,1139547610090717362),(2029,1693459025222631545),(2030,9335047916675610927277),(2031,8523224525002509721750),(2032,8670771448846790983843),(2033,72846562344937562890952873),(2035,140203773452446),(2036,963885232645791938),(2037,71939646596776409353871518),(2038,92370051023005),(2040,8855428060561995792544),(2041,121506236637330),(2042,69823399128553068216696982),(2043,1040432131384615062),(2044,1030031100196165954056554455090),(2045,1040435979809628329),(2046,22971509232241996432949276),(2047,72846562326909969168187560),(2048,131407411994782),(2049,34156213169748530847621156),(2050,1085497266528575663),(2051,4706091024656767464244714648445094),(2052,72846304045463092529086633),(2053,8744625990132565426349),(2054,8781690634858913095846),(2055,8523364145388058042551),(2056,113262516986039),(2057,8523364145387923792055),(2058,96718677547956825762471968),(2059,1040449724778561682),(2060,7010591510957521100953),(2062,8523301092793580413097),(2064,140202162446489),(2065,1076478521260621974),(2066,4169459615445604016169),(2067,41210003132221906298417061860935516322),(2068,96718530190178667869995049),(2069,6936804533563641110676),(2070,563016481458626613),(2071,1058470717337813140),(2072,72846303896839356083912840),(2073,68311909709058663345578142),(2075,10920765254751643549704),(2076,1135019818724311220),(2077,117659959255191),(2079,138554573168797),(2080,8633832901060040597566),(2081,11585118260682169860122),(2082,9298240003516906070080),(2083,1603373833904807989),(2084,71032730672951778725888163),(2085,33249260510069988042137641),(2086,38388006900180751506399285),(2087,1099005316765728931),(2088,8707921672961711890605),(2090,73751596286482178951757988),(2091,4464621031426389106729),(2092,9335137999663073337517),(2093,6789212551180748734600),(2094,56221839833642485253595272),(2096,990912328102305951),(2097,1062978719843868847),(2098,9002857884217955876921),(2099,13872915419314231648342),(2100,8633941019887630368831),(2101,138554573144173),(2102,8523323606392395554974),(2103,64684652621357510332457096),(2106,15975173135896869732384),(2107,17114521810),(2108,1603343596663513133),(2110,13208377722364716572713),(2111,986394983572717723),(2112,73751411787513494880067732),(2113,37783101313542318113333289),(2114,963880284305956928),(2115,136905573720233),(2116,8523364151433291284626),(2117,7121289991998519263407),(2119,10201260105),(2120,13423018071),(2122,115461271264300344905031774),(2124,572015983460925502),(2127,206716306726967),(2128,1085488469965807769),(2129,93698466391651154615869493),(2130,14765252761),(2132,7121258451955640090760),(2133,63475763668198435427893396),(2134,864790092890742843),(2135,73751411796522344006320281),(2136,128650444660839),(2137,17114325167),(2138,9003006503005659103389),(2139,1720514711337615422),(2140,1080962877890748475),(2141,1144046259231162536),(2142,14094393464882962882622),(2143,3969968248809894539795619995785271166615666744),(2144,1121528811856863385),(2145,14094393464882962882654),(2146,1148538315932688542),(2147,136902688121001),(2149,1099002567986790587),(2151,1062978718233108643),(2152,8781713157804248031390),(2153,886423103283045288725422334016),(2154,1085488469965807775),(2155,7084387493899240202298),(2156,139654890127590),(2157,574473698252265855907775398024),(2158,819738703185780789),(2159,93696436785892698970464294),(2160,41211017252699670956503040973096550548),(2161,17114292383),(2162,106663500767381),(2163,8855301946572114747451),(2166,864793395117137981),(2167,6369414459848786694579663816376346),(2168,16644751512),(2171,9002857885317668872356),(2172,8633913965853333643322),(2174,8597223188074167853206),(2175,8486367067297953923135),(2176,106663500800151),(2177,72544183090872744565268586),(2178,8855274923878597517424),(2179,13577366650333441122352),(2180,864791195288543289),(2181,1693459025222762617),(2182,114856808354493030586097756),(2183,927842140230459543),(2184,92367097438265),(2186,120960977551539),(2188,4612194985662782865449),(2189,1787965339641208866),(2191,628946084214071732561583390922),(2195,15906439365),(2196,7748766872050261587590893558546460),(2199,1878133001713328188),(2200,111225344855154132972478505),(2201,1058450378587398298),(2202,14020088508102268690485),(2203,8486367065098930667583),(2207,103915929796773),(2208,115461049885357061880930398),(2212,596759038729620420015468937384),(2213,968387181864665239),(2215,1116985074618114085),(2216,1080992565644075062),(2219,193141618117375920195154198553),(2221,11274723365),(2222,12080971813),(2224,100063678767145),(2225,138554169589859),(2226,810731503931039785),(2227,810740296265965623),(2228,1044959921610211464),(2232,8633941016591847006318),(2234,11585118262331840045098),(2235,100066833260583),(2236,968389381894381715),(2239,208924121464892),(2240,72846488539933674329964712),(2242,1080977173689655447),(2243,131954818408599),(2244,72846340749794557503545480),(2245,15906603213),(2246,38387564223372725196677199),(2247,945882908765365463143800045599),(2248,873798943896707223),(2250,8634067138824306417818),(2251,115461271048122061541998702),(2252,1720480623255085166),(2253,756688308402659385),(2254,132505178308764),(2256,7600927854263769907350),(2257,13422764057),(2258,13423018105),(2259,8855473066866287550488),(2260,1603350194001715241),(2261,9187577558973267116200),(2262,132504641609881),(2264,9187577558973267116185),(2265,105563922063512),(2267,1139540462862344379),(2269,869299193969549478),(2270,38388006922698749643251765),(2273,130304208838818),(2275,58035449946521208748359848),(2276,75264635146909832480882840),(2280,105561505374261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2439571 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f12397cb69127d 0x234c4c94731a16a 0x1e7e46e89548edb 0x24fc4b3880b131d) (w 0x202c4a047a592aa 0x287424c8c288fb3 0x23044638d211512 0xc9c3b185a30da2)) (q (w 0x262c4b3898f0d32 0x12664c9898d127e 0x26744b487d91341 0x24823ecc49912ae) (w 0x202c49f4817a15a 0x2302418c9551017 0x1e72429c763225e 0x2f34780486f8e1a))) (q (q (w 0x22164aa892717fe 0xbf2448d0b30f41 0x4652468c8391642 0x49c830874d1456) (w 0x234e3d085e11f16 0xd246ecadb0069 0x234c2f0879d1fa6 0x303a469c9931122)) (q (w 0x162c00249859852 0x161f78bc9092e 0x2706484834111d9 0x261a46ed0e311b9) (w 0x36f438d87710932 0x263a24cc8dd12be 0x12648718035144a 0x1e8224cc89111a6)))) (q (q (q (w 0x12668718499218a 0x25541fd880b131d 0x234c24c879d0dee 0x1c4c3ce480b9122) (w 0x4dc53e897891bb 0x237401a8c770b46 0x202e448880b130e 0x237601a8de912cd)) (q (w 0xd2405c80b1122 0x224440587a10df6 0x1dc43f187d88df7 0x173c7b486028fb3) (w 0x1f8e2a4854d0062 0x25544b38005131d 0x2ec445087bd0c26 0x235446b88cf11b2))) (q (q (w 0x262c3f185d5221a 0xbdc3ce8a250d9e 0x14c446985ad0fb2 0x1624c86fb15b6) (w 0x5fc687817903e1 0xd6c3438029052a 0x25e41ef890d0abe 0x1b442d18885152a)) (q (w 0x393c49f898f0d32 0x184c59d8adb03ca 0x234c24c88911316 0x5e600286fb15b6) (w 0x5e437e828d0f45 0x1bec56d81e5000a 0x164c689870932 0x1bec002883f0f39))))) (q (q (q (q (w 0x3622002c9910932 0x259a071c10d01c6 0x1d8a086c9931062 0x135447841799ef6) (w 0x5e4199833f124e 0x5e67918035086e 0x1e747c5881120c1 0x22443d080350bc2)) (q (w 0x4340bc895483cb 0x79423289930882 0x7c6791837c82f3 0x7c40868f1f11b9) (w 0x1423281e502f2 0x434588898e821b 0x26440028f21000a 0x303407c8992800b))) (q (q (w 0x43600281a903b2 0x5e600281d912a9 0x2fdc32f876d131d 0x1e743678c0d01f2) (w 0x140ec81a902f2 0x1a6c18f82fc82f3 0x307c16688a11ea2 0x20ac5388d7711ae)) (q (w 0x12240c481b1221a 0x187427286510baa 0x174c2b385cd0016 0xfdc56d8bf71e8a) (w 0x36dc086879d0d9e 0x3e40bc87a110de 0x140ec81a9181a 0x3e60bc80051566)))) (q (q (q (w 0x43656d886f13a1 0x3e20bcc0050352 0x1e740d48adb1d3a 0x3a32002c179000a) (w 0x2ed411540f98da6 0x7962f48d7e82f3 0x7c63ae87871dce 0x181a146c5490c09)) (q (w 0x18b2166c7850a4e 0xdf60b388bb0c12 0x20e43e48d2510fd 0x2dc442482d3078e) (w 0x2a8c544860d16c2 0xb4e5618ea902da 0x67e0bd819f03e9 0xa2232c00d012e))) (q (q (w 0x148c244c3df2056 0x227427084df0276 0x115a24cc367002a 0xbc14781f715ae) (w 0xc340db45678066 0x6de2b381f708ae 0x7da2b3c1cb0ca1 0xa2343c1a5051e)) (q (w 0x148c34dc3df18ea 0x128c03484e109be 0x4a409a800d113a 0xd9c00a8f5d00fa) (w 0x2b6404b407d8cc2 0x1942a4916915ba 0xd4253849909c2 0x54330868700fa)))))) (q (q (q (q (q (w 0xa540db407d86ce 0x439424283df0052 0x11942528f14836f 0x2c0bd8b31006a) (w 0x25c14781a288cb 0x137c24f84a1006a 0x28c23290e5036e 0xd9c00a806500d2)) (q (w 0x50444e409780fa 0x25e1b380970347 0x436c0bf85650051 0xc40428e970106) (w 0x227400a807d00d2 0x6de04b8367026a 0x2140db800b1e2d 0x1f400a80970062))) (q (q (w 0x25e5a485fe80fb 0x2c0dbc56509b6 0x136a24cc1290d36 0x126487284850aca) (w 0x27ea24cc1290d36 0x22740348499099e 0x1f41b38015026a 0xe00280028933)) (q (w 0xd9c00a849920dd 0x68e1b381a28933 0x159401a84210d35 0x1a405189fb0abe) (w 0xd9c24c80830346 0xf7c78d82ec8147 0xd425284db0ab6 0x3984006817b033a)))) (q (q (q (w 0x26c41f789b88347 0x15f463f4499937e 0x134c4fd44cf8146 0xd9c00a84cf0346) (w 0x1f405180850102 0x28e790803480fb 0x2ce20d1c57d0b39 0x1d5423d407d80fa)) (q (w 0x6840c244cf8ea6 0xa6c1b390311e1e 0x732269c01500fa 0x90c11a82411cc6) (w 0x3c3c01a813509a6 0xd9c343829b2062 0x9dc8ab41cd802a 0x313211ac445088e))) (q (q (w 0xb52120cba117ba 0x9de3a7874b0cbe 0x30e216ac3bf1b45 0x134e3c3878507b6) (w 0x1d3468f44df8eb2 0x89c0dd8ffc8a47 0x6ee5268721028a 0xb6a113c4630935)) (q (w 0x209c77481c5013a 0x221c44789f51012 0x124c4f0409d854e 0x1a9c5ed44638922) (w 0x69c52b449182e6 0x156e043905a8927 0x1a1e3c486bf1871 0x2bda34dc6a91da5))))) (q (q (q (q (w 0x36c5a346fb8592 0x1f664b18cdc8edb 0x1f8e4a1840512d5 0x435a405c5692301) (w 0x261a408cd5312c6 0xe74408483198c2 0x49c702483f87ee 0x2532437c3a3073a)) (q (w 0x20c2442c93b1d26 0x2f7a44ec995000a 0xfc03d48d38cae 0x2314022826091bb) (w 0x9867dd8034808b 0xeaa4a1cf970d15 0x1a9c84143ab875a 0x258e5ed8dca875b))) (q (q (w 0x1b8627586e10cf5 0x50a4e7c7590ed5 0x17f430289e18202 0x3a5c4fcc03113cb) (w 0x35740428a3e9433 0x3e7c3284a299a9e 0x28be70a8cd89457 0x33d238bc2bf0e2d)) (q (w 0x32518c4a91b92 0x4ae04280810256 0x21404084650019 0x17b2040c01506c2) (w 0x83c7d04465820e 0x19642704a378046 0x15ac26d4a418ad6 0x29963318d7c94af)))) (q (q (q (w 0x101418d82a705a9 0x2a1e1548e7a85ab 0x2dbc470874518a1 0x1a1a547c1910f2a) (w 0x199c27046879412 0x27c43c64a098ad6 0xa1609882849537 0x134a55dc3330455)) (q (w 0x7943c346878d0e 0x1bac31e4ad38f0a 0xab43d78d1b0faa 0x190256cc7450556) (w 0x190657686e90a7e 0x2b9e19581911e0d 0xb5c07782310795 0xfa466643cb85b6))) (q (q (w 0x274679089d087d3 0x5647234af59e3e 0x8e40148731020a 0x1e2429682bd1c92) (w 0x1cc61ec8ccd0eb2 0x2bde01181051c8d 0xa468580471f61 0xaf40038af71a62)) (q (w 0x33343ac87890a5a 0x7643984af787b2 0x15f42cd473195ee 0x2c16019843c95ef) (w 0x1e824e7c35f139d 0x42c44c74b159e8e 0x17a431085049633 0x28943c2868d0d1e))))))) (q (q (q (q (q (q (w 0x1e1c11b85e10de2 0x1d647668c390d6e 0x11e42b185049643 0x11e63478a070e7a) (w 0x2ce63ac872d0ecd 0x4dc8d98121205d 0x2cf63ac86190c0a 0x2cf402c8a9105b1)) (q (w 0x1bd459c8035074e 0x8f411b84790de6 0x17ac2f087871872 0x1adc3ac8ecd0bd2) (w 0x20e4449883a9523 0x1e043ab83070b36 0x1414004800b08ee 0x14f43318a910d22))) (q (q (w 0x1b3c59083191672 0x11e437986f50dde 0x1e1c61c823d046e 0x3b342f485eb0bc2) (w 0x2552183c6b70eb2 0x1d6434383070552 0x2ce40908604860f 0x17842b788310b36)) (q (w 0xc1c76289268a7b 0x1bd437980350a7a 0x1e1c11e823708f2 0x17a42f58c390bc2) (w 0x8de3ac8ecd0d6e 0xb3c1d4915d05ad 0x253c7288940860f 0x14f65948faa88f3)))) (q (q (q (w 0x70a37ac3671539 0x1e5a3c0c6570cbe 0xd212ec79304ba 0x10d621a84370b8e) (w 0x38f416b80ef1add 0x2b9a2e3c16d0002 0x20241dcd15143e 0x55c0d840818942)) (q (w 0x27864f085fc9523 0x3422504c0151411 0x299c4fa8c490b26 0x230440e8ea48b27) (w 0x345a54ec8bf14ce 0xabc4a04ae78696 0x14ac7ce4b2192ae 0x11be237800b004e))) (q (q (w 0x3302594c233053d 0x2ddc47b4b398c36 0x23de4ac896d128a 0x303a43dc61b10f5) (w 0x129c64945138a26 0x2d8653a845a967b 0x21ea578c19115e1 0x1cda5b4c1a70cb6)) (q (w 0x1f625b5c6b90ad2 0x146c59c43938726 0x1bbc01286b90e76 0x2ce628d868a8fb3) (w 0x265a5b7c6830c99 0x268c4ab899d0fb6 0x35ec7fd49979342 0x296632f8a589347))))) (q (q (q (q (w 0x186c01a82650761 0xbb43aa871684cb 0x4a4090845703c2 0x1d741f1835b0122) (w 0x1d5415f90888763 0x3480b81a28e2f 0xec438b82ed02f6 0x68e3ae83e306b6)) (q (w 0x305a1d8d1a51321 0x19c12180290a5a 0xd6c1608b3505da 0x1182033c75d07c6) (w 0x405c08086510396 0xbbc63e84890ea6 0x305c2968ff305d6 0x68c3ae83e306b6))) (q (q (w 0x4024623406780ce 0x27fc03586550e06 0x3e5480789a3011a 0xaec0d38ff71ff6) (w 0x19e52c90f100ce 0x311c01482951a1d 0x19c1f18c170a5a 0x75c22880348347)) (q (w 0x2b40f741cb834a 0x4045d940ad88ae 0xd6c14d8ac115fa 0x2c413241d787c6) (w 0x116c14781e103be 0xaf4160800d08c2 0x1a464482eb18fa 0x1af44f886bf0276)))) (q (q (q (w 0x1d7403381d70346 0xfd2033c35b07c6 0x1952058cf9b04d2 0x17fa09dc64d03a2) (w 0x12242938fa51302 0x5041ad8067207e 0x74620e839c8347 0x398a0ebc1e10acd)) (q (w 0x73c73141df83ce 0x75c22b81df0ca2 0x73e09a861b06b6 0x11ec00681a102c9) (w 0x30aa0ebc2ed0e9a 0x75c3a78755099e 0x19430d835b039e 0x1a0c3828685006a))) (q (q (w 0x73e0d1807d224e 0x7740e58e630069 0x73c3268655034a 0xbb20e5c61b06b6) (w 0x13fc23d84cf0e9a 0x4ec32a81a1001a 0x186c1ad81cb0e06 0x68c032807d224e)) (q (w 0x72e81d80b88277 0x356c22b8bd703aa 0xd6c34988830162 0x11c4257800b0c36) (w 0x69401a81351346 0x2f5a0d2c13b095a 0xd410c81350396 0x2c4056828f03da)))))) (q (q (q (q (q (w 0x69432786931106 0x12bc00581a30c36 0x4ec25689a308e2 0x323c4c840ad86b6) (w 0x1f4056864514e2 0x283a056c13b095e 0x11cc05682e905c2 0x20b2056c13b0346)) (q (w 0x8e436689810a4e 0x68415f817b02ca 0x68c03280ad001a 0x2dba056c0670c36) (w 0x2c630d85211f2e 0xec209dd1971385 0x395a0d1d0f10952 0x6020d2c74d0eaa))) (q (q (w 0x68c2cc41cb8486 0x15cc61c41cfa1e2 0xf8c60b87871fe6 0x1e1429386c883ab) (w 0x75e61c85fd06f2 0x5a0eec9f709b5 0x77e78a86510342 0x6b432385c90121)) (q (w 0x79e09487a083c3 0x2adc0f086551fce 0x15f42bf800d03be 0x68c87881cf0ea2) (w 0x1c7c09d41e18762 0x22ec5f98a670d2a 0x1d8c75888c7117e 0x34820f6ccd506e6)))) (q (q (q (w 0x22fc533813b1932 0x154c0f681d50ec6 0x44cc245850509b6 0x49438a8cd5036e) (w 0xbc04781210252 0x341d890f10062 0x348209dc6cf002e 0x231c5f98d110d2e)) (q (w 0xc645dc41ed8ec6 0x15240f680351416 0x1b3c00b81dd0aa6 0x157c0ee41eda002) (w 0x4ec04881ed1626 0x15ec3aa874d0caa 0x263c0f08661002e 0x15fc00681df0cb2))) (q (q (w 0xec44c887510afa 0x4ee0e790f10346 0x77648086d311f1 0x154c83584b91a41) (w 0x122c28284db0d26 0x4841b981b703aa 0x24466a81a50062 0x6b40af81570c8e)) (q (w 0x15ec3aa874d0276 0x263c0f08661002e 0x15fc00681df0cb2 0x73c4c887510afa) (w 0x167c87881a30762 0x166209dd0f10346 0x33443274157895e 0x34720d1c61f0356))))) (q (q (q (q (w 0x85c4e241b78c2a 0x402c07d8028839f 0x197c3b341d5873e 0x786623878683bf) (w 0xe8c1ce81270879 0x41e435581ba83db 0x9964e98fde8377 0x9a601880330875)) (q (w 0xbba147c42b1c15 0xd7c170cb231186 0x1d6c15e88b3079a 0x1d442a5869285d3) (w 0xd4383859b0b3e 0xe8c0f68127154e 0x43942cd4373873a 0xbcc4eb87570c42))) (q (q (w 0xd341b98b23042e 0xba6174875b057a 0xaf417482e105d9 0x3a844bf42e18eb6) (w 0x141466d42e9857a 0x72c310828b004e 0xaf46c787570302 0x1484282428b8066)) (q (w 0x15f42bd868d0d26 0xbcc14583738ea2 0x8541ce827105d2 0xb843ad82bd0066) (w 0xb8638188b08517 0xba6346854d0d21 0x10ae1578d3d19b9 0x284221ec2bd0745)))) (q (q (q (w 0xc741538bc3161e 0x11464da894f123a 0x662239c0311609 0x1c7a256c60b0c22) (w 0x33f225cc6d70a66 0xd5480c44cf8eb2 0x13448e1873a89ff 0xd4148918909b2)) (q (w 0x69c32d86531f76 0x12dc0c281f48523 0x1fc1488fe90032 0x27fc30f8653011a) (w 0x3f7c0948f11147e 0x1fe0d3865b18a6 0x116c2308263053d 0x24fc8bb90de830b))) (q (q (w 0xc2c8114291921a 0x1e8421b876b0f3a 0x22440b08adb0a7a 0xfea25bccf50f42) (w 0xd2c17743fb882a 0x3b144c7441580d2 0x16f226cc9950daa 0x3f455a45338baa)) (q (w 0xf8c56086c30e66 0x14f65e989d681fb 0xde46568e7503e1 0x7861f581e08a97) (w 0x1e2a1f5c6cf140d 0x28ac326454d87c6 0x17262f78d948acf 0x1cf21f2c3e51ee1)))))))) (q (q (q (q (q (q (q (w 0xf9461c461597b2 0x14b473a81d487cb 0x940808f6283ab 0x19142cf46479f56) (w 0x183480146458f3a 0x1c563c780528d0b 0x1a140b8816b0401 0x3a3427589df101a)) (q (w 0x2e8445687d31486 0x27cc20384090d2e 0x5ac38a892a82d7 0x3b5481289331242) (w 0x1a5c5d088af1562 0x247c5e5890482d7 0x284416c89028d0b 0x1a1660f837f0d0a))) (q (q (w 0x307c4118d9706fd 0x226044800c86ff 0x25a238ac42908b9 0x1c5e494890f1c5e) (w 0x194c32681630361 0x6c6088892882c7 0x1c66018802f0e31 0x22c661686570351)) (q (w 0x262c4938a8712cd 0x25f2459c955121a 0x254c4858965150e 0x130452f48bb924a) (w 0x6445b98173206e 0x1eec4158ac30c16 0x1cf2260c82f143a 0x3e1c4ca48c39f7e)))) (q (q (q (w 0x34940c6815491f3 0x1d1c3a186b50f92 0x8c402f8c6712aa 0xb5c16d84810a2e) (w 0x2b0c5638bc30c5a 0x1d1c3a1871b0ee2 0x195c4c5866312f2 0x19944868173066a)) (q (w 0x17e4588989185a 0x2eaa0aac75914b9 0x33cc34f8dad19f6 0x3df44468a1d106e) (w 0x8dc412881f131a 0x1dac18383ff16b6 0x259c2bb8e6f12aa 0x26543a387431312))) (q (q (w 0x55432b898b1846 0x20c467e88f1066a 0x1994458890d0eb2 0x2b444934237985a) (w 0x294c4934237846e 0x200c561805f0a2e 0x23c4194800f038a 0x25e4486875919de)) (q (w 0x8dc8bb893f0cc6 0x30b433286571316 0x249c26c8bbc80bf 0xa4441784c1143a) (w 0x24344ca87470e86 0x3f46664291927e 0x17c8ae835f07c6 0x19943ac829112ce))))) (q (q (q (q (w 0x198c4bc88311846 0x30b432b88b11316 0xfe4215405f846e 0x3c15388b481fb) (w 0x45748bb860b066a 0x262c49f88f1124e 0x195c3328979121a 0x8de02f8c2d0cc6)) (q (w 0x10ac4c38c2311f1 0x182c19482af00ea 0x24fc478895522ee 0x198c3328979121a) (w 0x8dc398805f185a 0x30b432b898a80eb 0x355403ac075046f 0x2e1c73789548523))) (q (q (w 0x13048514307892a 0x308c5678995124e 0x259c3058307130e 0x1d644bc890d127e) (w 0x1d461686630cca 0x247203ac291046e 0x22ca11bc9110bde 0x30b432b866515a2)) (q (w 0x1d64737807500be 0x17e3ac807514ba 0xaec16090170acd 0x142c18f892280eb) (w 0x262c540893e8523 0xb064c7890d131a 0x1e843ce8ee12045 0xc1e2bf874d1bd2)))) (q (q (q (w 0x3dfc8e4874d03bd 0x77e183874d15b6 0xc7e25880910b3d 0xd20efc1df0f41) (w 0xdca1fcc7070e12 0x1daa24ac9d71fa2 0x309a185c59f0616 0x13667d38f3b1e8e)) (q (w 0x13647bf854f0615 0x77c3d088910f3a 0x77e2be874d060e 0x136625a854713f1) (w 0x1814285c5630cdd 0x145a35ac1010a2f 0x1d343b386b50286 0x145c28585fc8a2f))) (q (q (w 0x50a285c74d0ece 0x17b228bcfab0c8e 0x50c30086050ad2 0x61c81988b28287) (w 0x275c3a881430046 0x23c28585170af6 0xd5c2be84d90b3e 0x17c2b7874d0ed6)) (q (w 0x167c047850b0a2e 0x1d343b5835709b2 0xcec48141438afa 0xcc4484450b9246) (w 0x23a2285c50b066a 0xe6e28588ed0736 0x240a126c24d1201 0x191e49888172232)))))) (q (q (q (q (q (w 0x9a435acdaf0a2d 0x15244f042698cae 0x2e5c28b8709851a 0x275c5aa8597011e) (w 0x27cc49845178cae 0xc2a40bc92f1246 0x145c13490110962 0x77c3a681431566)) (q (w 0x77e018831e8287 0x50c3a6865f2391 0x242134c74d0ece 0x199426c859f230e) (w 0x9a40a1857f0afa 0x1d340a191c91566 0xe947d9839c8287 0x3eaa134c2110836))) (q (q (w 0x264a185c0310272 0x77c01a82690f3e 0x15fc2bd89d70eaa 0xc643b38a5d0cde) (w 0xc2c3a6876b06d2 0x44fc33542698286 0x1e2218fc74d030e 0x81461c8fab08a6)) (q (w 0x1d4401a81ab02ca 0xc2c4eb87550e9a 0x9a4337831f03be 0xda452e87670afe) (w 0x5960a1874d0ed6 0x4fc2f6852d0e79 0x18142fe854f08aa 0xc42b180910b3e)))) (q (q (q (w 0x2cfa0d5c57b0afe 0x18142b4873508ca 0x167c77081210c02 0x1d343b3857b0afe) (w 0x195c0d584b500be 0x29743b5816500be 0x15f43a681430ece 0x50c3a68cee8287)) (q (w 0xefc24888d482cb 0x2b320d5c32f13d6 0x3eaa0efc2a7080a 0x1dac3228adb0156) (w 0x8163a68ad50ece 0x9a62bf83590ab5 0xc7e3a68ad51315 0x8144bb81ab1391))) (q (q (w 0x21bc1b942059316 0x1ca459b821708e6 0x1740b981df074e 0x1d5414084050356) (w 0x50c00d826913ae 0x8144b3878f063a 0x77e0a1831f131e 0x77c49d81ab1299)) (q (w 0x6c134831f131e 0x594493890d0286 0x3f7487c895083bf 0xe9c65687891872) (w 0x1d3420281c31686 0x15ec02f8995054e 0x249c3a6876b0632 0x17c25b866e840b))))) (q (q (q (q (w 0x8144b3431f985a 0x24fc486874d063e 0x263c0a1801b04d2 0x37540b281df00be) (w 0x2a3a0b2c1430e9a 0x240c49b8d61080a 0x25ba0efc6331246 0x50a102c9091502)) (q (w 0x1c6c0b286332362 0x2cbc00d431f8e9a 0x275c3aa835904d2 0x114e49f82698286) (w 0xd4248c0850b3d 0x15f45128891096a 0x1c42608ee8896f 0x4522260c1910632))) (q (q (w 0x4f42f680270a5a 0xcc2a786050bfa 0x13042cf84b50a8e 0x1306319857b0afa) (w 0x20ac6ee8caf1325 0x6443198c1b1072 0x13045e988ba89b3 0xa9c26c89d708e6)) (q (w 0x15bc18c8633096e 0x12d424884948983 0xa9c26c857d0982 0x15bc18c8633096e) (w 0x125609b86048923 0x13642488fbf0e5a 0x12dc18c856f054e 0x11cc28244918c66)))) (q (q (q (w 0x32dc5e98bc7004a 0x10ac3678f831242 0x24dc73684051da2 0x15f44eb856f0922) (w 0x15ec31984b70632 0x2422248c9670322 0x2474481891b237a 0x1d9c3b584b70922)) (q (w 0x9a40a1856f0e9a 0x114c18f898f0c66 0x17c8d5426982ca 0x594319874d04d2) (w 0x33bc0a1874d1baa 0x8120b2c1430e9a 0x2d2a102c923054e 0x9143c44269895e))) (q (q (w 0x17c3ac85210d92 0x462c0f8431f9dce 0x44548278fcf0052 0x1d6402f81f3063e) (w 0x160420b406b80d6 0x1d6488a806b001a 0x1ae18f805f03e6 0x1ac0128c470379)) (q (w 0x14c3ac824700be 0x1d6429d805f000a 0x3112035c00500a6 0x1ae03585830eb2) (w 0x1dac567836b048d 0x14029875900d6 0x1d2029c5e100be 0x37e2035c753057e))))))) (q (q (q (q (q (q (w 0x24da03ac35704ee 0x24ea0dec923080a 0xa44475891f0662 0x91e51f865283e7) (w 0x2e54148c9d713cd 0xc347fa42bf8952 0xc3680784230ca2 0x347c3aa8b2513ad)) (q (w 0x225a18fc359010e 0x45e220bc22b077e 0x1d9a229c9ff0c86 0x5cc5c644919e26) (w 0x220457044b7854e 0xacc5da8bb10606 0x44467588e10562 0x5e472d42b38c16))) (q (q (w 0xc0e0618a0482f3 0x3612260cf5114b9 0xa1a26cc191063a 0x70408d818f0c82) (w 0x200c415889311be 0x59483b41c18322 0xf8c0338ccc850f 0x47c1cc8eb280cf)) (q (w 0x1ee4026800d0436 0x8cc64b874b1532 0x422c22c845b1652 0x10646f2884b07a6) (w 0x346068800c809b 0x2fcc4868ba112cd 0x262c36a879511c6 0x86e2028968823f)))) (q (q (q (w 0x28a119c5ef1282 0xe663d084330862 0x255c487887d12d1 0x26744a089a11332) (w 0x3c8c21b80a28863 0x6f60de891e8147 0x73a06ec0dd1391 0x112a07ac0ff01ea)) (q (w 0x3fe1408c0f1396 0x24a28bc7090f39 0x1c0484093800e 0x1e00380de8123) (w 0x1b206fc00901bd 0xdc00640098012 0x146028800c806f 0x32023c0470019))) (q (q (w 0x154006404b8096 0x126024800c80ab 0x32032c0650019 0x234006406380c6) (w 0x23606a800c80db 0x3662006c0cf0019 0xaec57340cfa03a 0xa3e161828e81ab)) (q (w 0x105229dc57d02ad 0xb1459744158576 0x156e30986e08a8f 0x12e22bec9d70b41) (w 0x366481344b98c16 0x276194809c8aff 0x5e2194c4410861 0x7c0dd41798636))))) (q (q (q (q (w 0x8d619d82348377 0x439212cc77104b1 0x1e82218c61d0c3e 0xd643b740a38146) (w 0x160e20387948b03 0x102461f46418dba 0xeec0ba8b828c87 0x210c89443bb8d56)) (q (w 0x1aae0428ab68cd7 0x1b0c5608b4d08d1 0x199c3a086c38d6e 0x347a370c29b0ad6) (w 0x9443e8472993ae 0x1d7430c47358a86 0x5041a8845e8eab 0x1ee60b38b0a8f3f))) (q (q (w 0x2954049c1290125 0xd3415d81ad061e 0x212e32e8c2c905f 0x15ac3b68a3f1665) (w 0x50437a487d8e96 0x22062f98eda8deb 0x2aea44bca690221 0x236c5e748b1880a)) (q (w 0x22ce1538321078e 0x46a45ac6e914c1 0xc3a45dc321054e 0x1ba470448db9e22) (w 0x4e438a48e995da 0x440409280de8e2b 0x23b4092800691db 0x106454c89ef024b)))) (q (q (q (w 0xa2476ce95068e 0x116c22c813f0532 0xaec8d0490b87be 0x12bc258812a9243) (w 0x15862b084e08257 0x194e32d81a70ca5 0x93a492c9d70b35 0x1764663492b82e6)) (q (w 0xa6c2b58f769267 0x254e29485fc92a3 0x10248c749658ad2 0x18fc12d863a92fb) (w 0x1948c880b684b7 0x15ac64284e308d6 0xd20cfc015033e 0x19409b817b1662))) (q (q (w 0x5404080b70172 0x1cf2040c4a1094a 0x7a450c40b784ea 0x198c2b587410ede) (w 0x1d0630e806c83d3 0x268e5d08bdd1ca1 0x5424e2c1c31245 0xe141c38133003a)) (q (w 0x38c7b087e9101a 0x11243e889df0a16 0xa0432186db088a 0x2714876864707fe) (w 0x20dc3de8db50982 0x240c46788d914ce 0x255488281c31252 0x38c52e82b881c7)))))) (q (q (q (q (q (w 0x17435381c31ea2 0x38e88289550f1e 0x23fa07ec19101f9 0x3a220a8d16318ca) (w 0x23140d2804b1fda 0x284a15cc75b147a 0x1afc3894387855e 0x1e7435a81d719ea)) (q (w 0x7c402f875b036a 0x1cc45648ad1162a 0x109c21487c683e3 0x269c53689a4884f) (w 0x396432344499356 0x1a7438b44c19246 0x142e4cc899b1342 0x25c448b8a87135d))) (q (q (w 0x39c44f589088c8f 0x221c467862b1786 0x29b4489469d9752 0x191c34e89ad1366) (w 0x15c422489108d3b 0x130449a44498d3a 0x41ac60d84490983 0x1a764158bee8893)) (q (w 0x239a389c9eb131d 0x11141408905070e 0x23645da87bd1eea 0x3f21c3c3af11aa) (w 0x245c4d785710c16 0xe1c58089a71292 0x10aa07ec7710652 0x25a40c885710c16)))) (q (q (q (w 0x24244b5896d1276 0xfdc3d040fd81fa 0x3f6002895501fa 0x152a194c5711d35) (w 0x48c3d043878eb6 0x1cb401a842b8c0a 0xa1a2a5c6ff0dfa 0x3c4c3b5866f06c6)) (q (w 0xa1e3ce84910a96 0x1c2c32291850069 0x12442a582870e1a 0x224401a42878f3a) (w 0x3dfc7d441e783ce 0x166c3d08307144e 0x79e143849103ce 0x1664055830713c9))) (q (q (w 0x12942af8b2d051a 0x1dac14381e70062 0x17b20f3c79d1e26 0x1dac5a484850eb2) (w 0x40405480ab09b6 0xa342a785fd13ca 0x1e7400280310abe 0x2ae1388e5e8153)) (q (w 0x142c22482a90981 0x2a405587a0850f 0x2b447a340a98f3a 0x2ae4aa8f1d050e) (w 0x26cc48d860b2095 0xe3a143c975129a 0x3f4567898f21da 0x48c3028553050e))))) (q (q (q (q (w 0x255405580a30872 0x9c40f386cf000a 0x33d455c879d0f42 0x2ae3b5831906ca) (w 0x136c23e8ea30885 0x2bc2ea8acf131e 0xa342a785fd13ca 0x289c2198c1b0abe)) (q (w 0x2ac1bb8399085e 0x2ae43b587a10f3a 0x2c22055c36519ea 0x3a7c23e8fd9054a) (w 0x30e42f484db1fba 0x157c14685fd015e 0xdbc5198695113a 0x10cc26f8f1d1836))) (q (q (w 0x143c78399085e 0x33d455c876b03ce 0x9c405581f106ca 0x145a07ec7a10f3a) (w 0x3c7463d8f4719fa 0x20ac40f8684850f 0x182460f88391752 0x3bc4024804b0eae)) (q (w 0x227405980590012 0x429430285eb09ae 0x10e41b783a70246 0x3f414380a3195a) (w 0xd9418c80ab03e2 0x1d9c3b58ab919ea 0xfdc05481e70f1e 0x1263ce87a104e2)))) (q (q (q (w 0x191c1bf86a71821 0x2ed45f7404ba1da 0x30cc5f480a983ce 0x43b430085d50096) (w 0x1bc421c8f190246 0x1e8413880a3181a 0x79c44e875b0f3a 0x1247a889550f1e)) (q (w 0x17f40918f488097 0x233c3bd85d50c02 0x306c76b90ed1752 0x1e743d082711e32) (w 0x1e3c0f3889d0eb6 0x1247a889550552 0x30cc48a40a38096 0x1d2405488cb0c1a))) (q (q (w 0x22743bd88d51046 0x2a6154878f03ce 0x26ec0a88c330ef9 0x1d6c3b08f0b1342) (w 0x2a2055cf510eb2 0x22743ad80ab21da 0x2554154878f03ce 0x17543ac906b1ea2)) (q (w 0x48c21b83190c02 0x1c2c32e80350ede 0xfdc02580a30dee 0x1243ce87a104e2) (w 0x25a470c890e8097 0x24140b683948147 0x96413988d71226 0x3b5c60d89eb1c32))))))))) (q (q (q (q (q (q (q (q (w 0x25b4102893a8153 0x30cc4c780a30152 0x1bf42fe89e50baa 0x3c6401a8ed70abe) (w 0x5841cc842f0866 0x1d6c7a8889d0096 0x1e3c3d082710092 0x1260f3879d0d9e)) (q (w 0x5c2f6852909b5 0xa342fe89fb027e 0x2d3c13880350abe 0x143ac87a11bd2) (w 0x157c78e404ba18e 0x2ae467a87a118ae 0x12457a804b0ed6 0xc438440498f3a))) (q (q (w 0x46c433783690d6a 0x1dac3b380490f3a 0x1cb433c80348097 0x1e84138804b0dfa) (w 0x37b2025c79d0ece 0x180460f90ed0baa 0x3b5c09184370866 0x2c4421380351836)) (q (w 0x28e3ce82710dfa 0x2512054c0311b5d 0x2554168842f1542 0x1ef415482a7202a) (w 0x235446c8f411812 0x37b2055c3f713d6 0x2cec4aa8c1f076a 0x263c05589671b7a)))) (q (q (q (w 0x3b5c09685fd0baa 0x1c1c14685491836 0x9c405180a9006a 0x3d44024879d0f42) (w 0x79c025889d1e32 0x2a401a404b8f1e 0x1bdc386870b0f42 0x12e024879d0096)) (q (w 0x1243ce854b0cdd 0x1d6c3b583630ece 0x1ad43d040a38096 0x6d405188d30e16) (w 0x124025875b1592 0x1b6479840498f3a 0x266c7b589608097 0x2ae06e86248147))) (q (q (w 0x24b448f916703bd 0x36744f440dd9246 0x432a07ec2a7080a 0x19bc229815182ae) (w 0x24720abc1650ece 0xeb448e41b58356 0x17485c8977126e 0x1240ab89551022)) (q (w 0x1d9c337831f131e 0xc6c35380fc80bb 0x33bc6ea805c81fb 0x55e024899480bb) (w 0x23720efc78112a9 0xbfc08d8bf1154a 0x21444268bb514ce 0x32b41d388b9070a))))) (q (q (q (q (w 0x35644f987f12206 0x248c481891f0502 0x255460f881103be 0xc64229815702a2) (w 0x133c3b591b11baa 0x1240b2876700ba 0x33bc4c780990b0e 0x253c6e1891c80bb)) (q (w 0x1ca20a8c9c912ee 0x2b3c02e41658a8e 0x5460a889c280bb 0x270a0efce830515) (w 0x6d64e48977036a 0x79e14181ab1225 0x284206ec78f01b9 0x12a452041f1943e))) (q (q (w 0x15c7af873a840b 0x1b6c2f88ac484b3 0xa1e3308adc84e7 0xa2e03080011c99) (w 0x22043e884130b7d 0xb463308b56854b 0x26b2183c6ef0d19 0xd964d7846d204a)) (q (w 0xe9c4aa90ff0741 0x5cc1b28cad0d0e 0x133c568892d0736 0x26bc3b489130502) (w 0x1d64343436592da 0x2634369815686ff 0x4bc80a438f931e 0x26c80a43958812)))) (q (q (q (w 0xe86045859a8737 0x12c469c41a18342 0x1d444eb864d0c9e 0x1d9c0da8f50875b) (w 0x10d621a8ffa884f 0x110e20285b32269 0x138c23589650915 0x15ac331801714ca)) (q (w 0x114e05786048893 0x198c3b7856b1b42 0x114c53244918892 0x11242b58b4908d6) (w 0x130624886630ede 0x35c40578edf14c9 0x1124331876f0982 0x14ac8c040af8922))) (q (q (w 0x15ac24880af004e 0x114c00b40af8cc6 0x11263b7895309c6 0x114e2718edf09c1) (w 0x542248c1c301b9 0x114a0a8c9550386 0x1dbc224860505c6 0x79e0f3904485c7)) (q (w 0x28e2071c0e3084d 0x3d0c071839d085a 0xb8c2af80af0092 0x1d643ad874f0e96) (w 0x114e808839c8893 0x8e4122844921b1 0x1d6c3ac836f0d9a 0x15943b780af0092)))))) (q (q (q (q (q (w 0x1142224c76705c6 0x9b4327411f823e 0x9b61ce886f03da 0x91441f811f02a2) (w 0x1d647a886cd0472 0x263c3b3874b0e9e 0x12434a844906b2 0xb8c2b2876f015e)) (q (w 0x1d640a88f50823f 0x19440af856682a3 0xe7c09480b309a2 0x42942f6810501f6) (w 0x9b402b8035026e 0x1d64171855f0aca 0x1dbc1ac815103b2 0x1d3c3a58049015e))) (q (q (w 0x377c852803480af 0x3b5c62c41298abe 0x1194094838f0596 0x5440ec8057074e) (w 0x47c17185650aa6 0x1dbc1ac80490eb2 0x6d202bc0af131e 0x263c02b80ab03ce)) (q (w 0x3d443ad876f06b2 0x15e05780490eb2 0x1b3c17a89430c99 0x25a41df8c708157) (w 0x6ac4b541299342 0x4a42f782371356 0x1c944558a670f26 0x1a9c8e88c588253)))) (q (q (q (w 0x5442f2897482a3 0x263c3ac8f510252 0x38c0ec84270156 0x15c1b78b5d1e86) (w 0x1243a5875b0eb2 0x15942a9876f015e 0x15e3b3811f05c6 0x240a055c4911329)) (q (w 0x259c1ff83a9102e 0x3462071c3a7195a 0x70c47289030f7a 0x1b5407183ff17e2) (w 0xc64055836512ce 0x2554024898f0eca 0x15e05780570cba 0x181c53c84d70035))) (q (q (w 0x8f401481070206 0x50422f845b2072 0x4352055cb0306d6 0x21f425184e31692) (w 0x430456a81e3002e 0x38e32e80af0ad6 0xe9c1eb83eb18e1 0x41e09380068207)) (q (w 0xd3415d882f0571 0x4a612c868c823f 0x1f8a0a8c821130d 0x101c55e415f8466) (w 0x1e520c7c18f0dd6 0x33d20afc79302be 0x277a0dad0d90eb6 0x31467d87ad09ce))))) (q (q (q (q (w 0x275c6d541e38c1e 0x2ee4887831083cf 0x6bc0f380348467 0x6be043831716aa) (w 0x79e30882b51751 0x126c29c853f0b75 0x96632d8002846f 0x247215cc0d9142d)) (q (w 0xc42165c94f0656 0x1bc00491911b32 0x1be1d78bce8013 0xb8e01380230bd9) (w 0x5a21b2c5d9179d 0x3efc3ce416983fe 0x16d441c44279bd2 0x11465448afe8893))) (q (q (w 0xc1a232ca890e25 0x11244c443078c36 0xc1c4c581a90c16 0x2be40fd84651dae) (w 0xffc5af869522ea 0x1fc454482a913d2 0x305419a88f0860f 0xfdc8ae890d0156)) (q (w 0xddc2da8385112a 0xed43b882a9059e 0x263c5f387f1158e 0x20e44b389891512) (w 0xc1c15482830c16 0x35ac4c740ab9316 0x2ae54480ab15fe 0xda4224d15b14a1)))) (q (q (q (w 0x259c56380ab0632 0xc1c4b340ab860e 0x112419a890c860f 0x2c0c44a844991e2) (w 0x2a2457f898f0cae 0xc1c05581a9158e 0x410a0abc1570157 0xc1e2da8d25028e)) (q (w 0x2be40fe80c10605 0xfca060c7f122ea 0x3b5a0fec4592072 0xc0e5448f011622) (w 0x321a1f9c5490c05 0xed454483031e3e 0x2a241818c8688cb 0x119623289d1076a))) (q (q (w 0x55c78086a7137d 0x3cda248ca890606 0x54a260cf010666 0xaa41c2904304aa) (w 0x54c8ba44d1876a 0xff601583fd02a7 0xff406485b51ced 0x263c63984d10076)) (q (w 0x1f343f3881312ce 0xb646c1822f0f66 0x146424884c114a2 0xc0c2328f010ef2) (w 0x2b1c54483b50552 0xc1c73b43038fe2 0x1de478087f10552 0xa2a183ca89076a))))))) (q (q (q (q (q (q (w 0x1ecc3e687e11026 0x14643f882a90f7e 0xed43bc80f11e02 0x2b1c1da82dd1512) (w 0x2a247808ed70cea 0x375c6ed428b8552 0x146441c828b00b6 0x2a243bc80f11e02)) (q (w 0x2b1c15483b505ba 0x1f843df87b28517 0xed43bc8f010a32 0x28403043fd9512) (w 0x3054145803d07fa 0xb74544877901e2 0x28656382a9076a 0xc8449d86f521b9))) (q (q (w 0x4622145c337121a 0x4e44a880350032 0xa6c6bd845f03fa 0x1cdc3798ed683fb) (w 0x158c5448f010d2a 0xc42d8ed685bb 0x34146ba40038d2a 0xce466187631312)) (q (w 0x146456382a911e2 0x3c0411783b50ef2 0x1f221fec0a11512 0x12462ec8465860e) (w 0x2a24780800307f9 0x24621fec53102ae 0x3efc0b9873d0536 0x176468280c11372)))) (q (q (q (w 0x146411780031352 0xed478087790d2a 0x14c401880a11512 0x158c16e83fd02ae) (w 0x30612c914e8007 0x2de216ec1730141 0x203c3e490ef0bb2 0x20e47328d2519f6)) (q (w 0x5d40b681b70c16 0x199c32d89831362 0x3044d482dd1232 0x2a2456183b50552) (w 0x30605081570fe2 0xce4661846510fd 0x1de428c8ac70552 0x2a24780822f076a))) (q (q (w 0x146424841b78142 0x3c0411783b50ef2 0x23d216ec0a11512 0x6dc47382dd04b2) (w 0x2b1c060897b02ae 0x966563897a8183 0x146411782dd10fd 0x2a241da87791e02)) (q (w 0x7f448643fd8142 0x7f6167831921ba 0x9640fe8d8307f9 0xed43b883770ef2) (w 0x3040018ac71512 0x23ea001c1571322 0x55c00189bf036e 0x11444c7400388a2))))) (q (q (q (q (w 0xac08a81528183 0x2dc487780430192 0x1ecc3f387f10552 0x1de428c87cd1026) (w 0x2a24780822f076a 0x1e7c145402b8142 0xe1448683f70536 0xff40748d8304b2)) (q (w 0xed415487790182 0x11043f88ac71512 0xfdc25940438006 0x360c1c283190282) (w 0xb3c1bb80e101d2 0x2b1c1da87710552 0x3b2441c40c18fe2 0x5cc313834505b2))) (q (q (w 0x110456382a90816 0x1ecc41a87e10132 0x8bc00180430182 0x3c041da87790a32) (w 0x20e2021c0a11512 0xaa431383070056 0x1464050822f0f92 0x2a2478083b50ef2)) (q (w 0x3040219175028e 0x1fc454483b50ef2 0xaa001c0030142 0x189c41c80438b6a) (w 0x45d457c814701d2 0x1fc4154897307fe 0x3c041da87790142 0x30654481570006)))) (q (q (q (w 0x45d457c81470085 0xed43bc80a10fe2 0x41c440439512 0x10c20782dd0056) (w 0x1ecc31387e71072 0x28411787f10552 0x3c041da87790a32 0xccc4b3402b9512)) (q (w 0x2b1c0158d830087 0x2a241da80030ef2 0xe18189950182 0xa2015c7a91385) (w 0x414457540a1852a 0x30631085031d66 0x32609c85fb1185 0x4920a3c08f2001))) (q (q (w 0x3b5c5e841538c6e 0x1d741f19054836f 0xb0c7e141fd8576 0x17542968614845f) (w 0x5961a4816484b3 0x3ac42cc817b13ad 0x3600680288517 0x4e438a8e750c05)) (q (w 0x254414d86fd006a 0x199c2b58c211972 0xc0e3688d2085bb 0x2efa183c74d1e59) (w 0x259a0afc15f03b2 0x2a244c9834593d6 0xc1c1c4c15f11be 0x1bbc381898f006a)))))) (q (q (q (q (q (w 0x1d647a889950d9e 0xc1e1838d4c87fb 0x2684153831b1775 0xd144d58975129a) (w 0x255457f899288a3 0x1d647a8845103b2 0x24fc77f896688cb 0x1194248c8d5176a)) (q (w 0x3d444ca898f060e 0xff432781891d32 0x12430d83090cbe 0x68443d430784ee) (w 0xc2401a874d0cbe 0x6848c2859a8343 0x12bc25889e7006a 0xd120d0c74d0612))) (q (q (w 0x263a184c8df1512 0x55c34e43458712 0x11420abc9551326 0x6240ab81d90922) (w 0x263c1a286cf0c9e 0x2c743bb4345932a 0x20ac5448ac71072 0xa9c0f983bf1dfe)) (q (w 0x264c418893f12ce 0x21ec0c4815703b2 0x197c18381a1068a 0x1d6c7a889950c36) (w 0x55e3ac804904ee 0x57c46f8a8908c9 0x1243fc898f132a 0x1b3c328818904ee)))) (q (q (q (w 0x186c32f81570c9a 0x317c3a681570b32 0x3e5c46641578cbe 0xc1e02f89908343) (w 0xbc018845303d9 0x32c27c802883db 0x23610b820f011a 0x1b7c84c846713b5)) (q (w 0x3c4421882ee868b 0x69c7fd83491fee 0x11470d43898576 0x2d1c1318a8c87fb) (w 0xac488d42638cb2 0x11461aa85468863 0x317a232cdab0069 0x28fc7f544918cbe))) (q (q (w 0x1d02260ca6f0967 0xd3c2498265172a 0xd2132c4a90cc2 0x13c179449397ca) (w 0x1f4486404f8a82 0x135e171818489a3 0x136e230823f0309 0x139e0a08ec50f0e)) (q (w 0x17fa268d16109a1 0x2e4a285c5650bbe 0xd7427345178eba 0x139e1f1875d00fa) (w 0x115a28cc7a91291 0x14b620d8c8b04be 0xe0c1c580e70225 0x53c10e8d6701cf))))) (q (q (q (q (w 0x1f9c4098ba90052 0x1f2c016859300d2 0x1c45528df7016a 0x102c4f6811b0227) (w 0x25541578d091e0e 0x299c46087f10b5a 0x9243b188bf13ea 0x26541ae83df0a5a)) (q (w 0x24fc26881410a16 0x3c1c08989ec829f 0x26546848de10816 0x1fc42d6835d055e) (w 0x23044aa89f514ce 0xae2089c763117e 0xf7c0858113057a 0x170c83f85d28a5b))) (q (q (w 0x3b5c28081db0182 0x175401a87750d2a 0x2304544899315d6 0xd42af85ff0ec6) (w 0x142c1ef85170a5a 0x5040a784d1127e 0x3104590811a8183 0x27d40608113132a)) (q (w 0x13443b188bf14ce 0x3060a0850b127e 0x265447c81111311 0x44e45f8a67132e) (w 0x1b1c22b82151651 0x263436783f70c36 0x436471987930f2e 0x299c4c781511312)))) (q (q (q (w 0x26544c38763117e 0xd743b18113057a 0x134403e91ad07be 0x27ea060c0c10282) (w 0x139c06081138aca 0x61417186008183 0x17548bf414f800a 0xf7c5448565105a)) (q (w 0x1d8c0a788c1074e 0x1f41ae8141235a 0x76e12f8b28829f 0x139c268814f0181) (w 0x61426d83e88183 0x84483f414f87c6 0xd420d897f1916 0xaf41e684a1094a))) (q (q (w 0xe2c1118d66830b 0xfc4098839189e 0x150c03d802d0082 0x102c6848de10236) (w 0x1fc415789ed1892 0x25645788906807f 0x6000807a8083 0x102c01f811b0a86)) (q (w 0x10415789ed1892 0x287453389f517c2 0x1d8c46088c7117e 0x167430f82128083) (w 0x88e51484a910ce 0x97e03282130169 0x398402082b90309 0x26424784a90942)))))))) (q (q (q (q (q (q (w 0x161c49f84d100fa 0x602020c0050182 0x289424941859dd6 0xd7426b82568573) (w 0xf7c273814100fa 0x1662089d1ad0226 0x15ec28583df0082 0x10606081410226)) (q (w 0xc3a060c53d1d8d 0xa72049c3130126 0x1ba089c73d200a 0x430405743e98c5e) (w 0xa0c48b44939d32 0x16c3d744a19226 0x2b1c6f782db0f92 0x16e0b98ac31512))) (q (q (w 0xd7e1af8df30369 0xdac0a08d0f09b5 0x1a9435187c489a3 0x136e741897e89af) (w 0x1f4c31d85390d01 0x1e4c47088df1762 0x139e30986d5231a 0xd2285c6230d21)) (q (w 0x145e5958a3f1eb2 0x1a4a283c61d0a0d 0x41aa296c61b0e06 0x41f229cc6950a16) (w 0x1b470d41f183e2 0xb14049453d9b32 0x14fe360878a8127 0x150609b8f650165)))) (q (q (q (w 0x151e3ea87fd032d 0x7961bc81e51a61 0x447a2a5c2bd1bc5 0x277a255c4710956) (w 0x184402d45678db6 0x19202dc3350e8a 0x3a8407b800701be 0xbb4591843d03da)) (q (w 0x316a07bc2bd05de 0xf5e1d383d707d6 0xfae35382811c2d 0x2a6420c8153138d) (w 0x1bbc39c415386a6 0x1acc0e045b38cae 0xc7416b8c19158e 0x53a0e0c173054e))) (q (q (w 0x3ffa2dac35d0282 0x16fe32c86f704c6 0x112a0cfc667033d 0x8ec0fb45c38e6a) (w 0x5cc53941f783ea 0x129e25385608477 0x15861aa91910625 0x371211dc3370475)) (q (w 0x1f34501881b0f82 0x17ee2f78ac48bcb 0xd3c06781a7200d 0x185613386888c13) (w 0x2412312c7ab1b35 0x1a5c869824119da 0x2ec447b8f751eda 0x17bc3cd88e1176a))))) (q (q (q (q (w 0x7c2120cc1b0ae2 0x24ec4b68909055e 0x3432313c96f12e2 0x123c4f9859f00e2) (w 0x2ed45d88ae51eda 0x18be4088bf111c2 0x30bc48b8c1d1291 0x2044313862f136e)) (q (w 0x26bc4f989ac8c5f 0x28c313862f1226 0x2554408838f0482 0x17c1b78731070e) (w 0x19a40d48989132a 0x33d43b58319185a 0x3e62051c0490eb2 0x307c3c1841b083a))) (q (q (w 0xc644e7898b03e2 0x33d461686690ed6 0x218411b41f18eb2 0x1ed42db85b109da) (w 0x3e42ad85ef0be6 0x20243cd8ae31c7e 0x299c5278a350fde 0x2fb40b98887111e)) (q (w 0x265434b81f1123e 0xe3c60d8989097a 0xc644e786191316 0x33d40d480490ed6) (w 0x3e20f8c05f0eb2 0x8de51a8ba90b6e 0x8dc443915d1499 0x262c60d8989132a)))) (q (q (q (w 0x1d6467a81a90092 0x1a5c4828903054e 0x277a120cc2d0cd2 0x1f4c3d584cb0ab6) (w 0x15e40ca8193176a 0x1e6447088df0aee 0x1a5c120879b1eae 0x241448188e7054e)) (q (w 0x306c4c4899503e2 0x273c30c898b071e 0x19a43b583190146 0x33d40d48049185a) (w 0x24ba0cac05f0eb2 0x65448a894709fa 0x18644c5838f132a 0x1dac18c80a3139e))) (q (q (w 0x33d40248c2d0cd2 0x304a0cac05f0eb2 0x24c468a8191054e 0x6544db89171292) (w 0x273c30c898b132a 0x19a43b583190146 0x1d6467a8049185a 0x226c60c419580be)) (q (w 0x454448f89051786 0x307c2058949128e 0x6541fb878312aa 0x273c30c838f1316) (w 0x33d44ca805f0146 0xc6461686690092 0x1892051c7590ed6 0x28d45718dad0ab6)))))) (q (q (q (q (q (w 0x15c42bb8579149e 0x1a5c5f68c79110e 0x6a44c484bd032b 0x2654369875919ea) (w 0x40944b641f18092 0x5543ac8cf503e2 0x7c602489950da6 0x205c49183ff02d5)) (q (w 0x1c8a0b5c6d30cea 0x21b44078559043e 0x13b427487ab0f5e 0x22b407c8a4309d6) (w 0x2fb44438ac3146a 0x255426f86950da6 0x7c415582ad0552 0x12f44ca805f02d6))) (q (q (w 0x12467a81a91312 0x7c63ac815515a2 0x1244ca837f00ad 0x30b433487590ed6) (w 0x15e051815515a2 0x440c65d869509bd 0x7c44d6896f125e 0x1d6467a8049132a)) (q (w 0x5545688c2d0cd2 0x17c02b838f0146 0x24344c9805f131e 0x15e4c98c2d0cd2) (w 0xe3c4c586951975 0x70c4aa837f09be 0x556024899500be 0x25bc5638b9f1959)))) (q (q (q (w 0xa9c56f81951126 0x24ec6a2896d0322 0xc644c4817302aa 0x37448687590ed6) (w 0x17c02489950352 0x2b3c1b584cf131e 0x30b43b5866900ae 0x1d6402f84bd19ea)) (q (w 0xe9c74540579326 0xa044978cad0222 0x1e04481816b1252 0x1d6402f89551022) (w 0x3760248989132a 0x3741bf838f22e1 0x1746168dd5159e 0x1dac1b58319099e))) (q (q (w 0x17c4c787592362 0x14c1048ee681bb 0x1dc67140538bc2 0xbfc36e86db00f2) (w 0x299c4fa8ba90f36 0x25544088c15103e 0x25bc656837f074e 0x5cc2b885ef18f2)) (q (w 0x24244918969054e 0x14c4c480dd1276 0x37543b5831906d6 0x2b3c02e84cf131e) (w 0x1244ca875900be 0x31e4777890c80a7 0x18644c6805f131e 0x8dc3cd40798eb2))))) (q (q (w 0x4574315888714ce 0x29743b58f8706d2 0x263465582a90c1a 0x26544aa898f124e) (w 0x17c3ac8619071e 0x2b2402486ed1312 0x166206ec99312ce 0xc2c20d81559a9a)) (w 0x19bc3b5836f0f06 0x14c3ac8c2d0286 0xb5c05f0e62 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,421968579764885573702909716409179168817176),(1,229256563482677),(2,2089179),(3,981874339568910491),(4,57430765657771709641752725),(6,7527145383217088184475),(8,812168459339776419804129820712),(16,224855228514332),(21,76775644550206613824962616),(22,222656339492894),(27,13020446739),(28,767561212363858469187100270645),(31,69293757928318545738027149626932740120),(32,7416460412427028340857),(33,105561236906037),(34,604170356437490934879188353175),(35,106663500800149),(36,2089209),(37,1765473183786131486),(38,76473413397078220654174386),(39,604171565400217546255372583063),(40,116011497177239),(41,139104932659353),(42,116011497177243),(43,16711753852),(45,8458074319655917156249502560256025),(46,9187577558972260483225),(47,16980582641),(49,873787398689071253),(50,873797844385079445),(51,1139537712271237289),(53,8560329699924802691240),(54,968380584794800279),(55,4612231004564197171256),(58,136904701305001),(60,9335174003712623812658),(61,421968579764885573702909716409178833223698),(62,905329640121639065),(63,596756921559801500884354351273),(64,574469165407708168995638419609),(68,873798943896756375),(69,968380583385489559),(70,8670884048183659585691),(72,819744752983539863),(73,7896035226495579611288),(74,131955422748872),(75,114362431324320),(78,107898658781167084682641433),(80,918840438735315100),(81,1139547608412766360),(84,131954818670751),(85,15385706023608358756405),(86,4868365159487937339417254643966105),(87,1121528811856855208),(88,8744815164409612288203),(91,1085498367919390769),(96,604186678928520290956194832565),(99,57491017589530227767376192838092308498),(100,72846488553451620104798369),(103,1040442027123564713),(104,986394981894955163),(106,968378385771700377),(107,986394981894971547),(109,1044962122311016623),(110,136901680922688),(111,981891931754954907),(113,1121528813870194856),(115,777511577262194832877031866391),(118,53175285961242823747539360430483111965),(122,1058448727709327517),(123,5152336219960237118757893720940712),(124,1630372891680661578),(126,532377690184279293040712409141),(127,7464719082264046888778284925386793),(129,4766925862884544415831653765488688),(131,981889733067243675),(132,1914091971288031279),(134,17114652865),(135,210015244001311),(136,1720444882751512638),(137,596759038729620420016609788072),(141,115463853326510728799469599),(143,616563963369094313989039784088),(146,119857237680279),(148,40047821170884991263719642327080763560),(149,72846340961481333786484887),(157,136354945474712),(161,9187446938639141339288),(162,195720317820963),(163,8818602140153620652183),(165,89620667891861),(167,76473413397076571185283232),(168,119861129764959),(169,9187460439541613551799),(170,1040449725516857502),(171,1121531013162131625),(173,8892402629447102455981),(174,206716306726937),(175,115461603215621679129550958),(176,17114652859),(177,71939646596761014915940520),(178,968374537346687129),(180,124825538942345436901744675),(181,76473745537557886255153320),(183,4464382312605236477972),(188,38388006751550968015790118),(193,23576193511987594215571486),(194,918842637423018149),(199,572013781887344681),(206,58337459986447837324140680),(207,72845197051661987913998489),(208,623994324130717185557264957639),(209,8560329679583434801315),(210,950360688592978072),(212,16711991515),(213,563012080190791721),(215,69823399110542519071817881),(216,115460311790378391894999092),(218,9372081033455855018165),(219,1053911040402358328),(221,911231467481445197567542747164),(222,9371810780640545595444),(224,2576175538527306755662191945752617),(225,1080956278068961333),(229,130303403532450),(230,596757225156414555084433989785),(231,1058449279075770522),(232,7121289991998116544671),(233,12953542825),(234,8744752092571600642226),(235,1139544862250934444),(236,16711901371),(237,131953275003048),(238,9371999915327724838936),(239,616565171889040525199353905304),(240,9335151511563211808925),(241,2008183878518201351945578667556891),(242,1139544861915390108),(243,227054654545955),(244,616566986052650306673978114200),(245,140203236221103),(246,76773873942032803291283615),(249,864791196094103609),(251,8560118007651766681736),(254,1139516820879220900),(258,1085494518219350152),(265,968380583385440407),(269,7896071224500903469111),(272,8892389092256921264297),(273,4888635188481680117181805581631641),(274,1044962122311262374),(275,12027664488512367419461),(277,126941897095516477280682037),(279,869297544769233062),(281,69823066997088299727077529),(282,53170702047532253050058395115204100121),(283,1022576860013942971243906687026),(285,544964695325745172),(291,8892375605648435757214),(293,29231214808626033813761762493379106538569716686866),(294,9372081028507381202968),(295,115463336817676664395079716),(297,1342104577746755623),(299,14765531289),(300,4888607946849123287987092768407612),(301,1612345298024710191),(302,210015244501039),(303,64986920969748765557915801),(304,8892371085554523357342),(305,9408924972109620912303),(306,8523364146487569604777),(308,1071984270166909123),(310,42207694957195735695284647328931528874),(313,4686017992405652463672),(315,1121531012893302953),(316,4612194981814492168239),(317,1486240109874995269),(319,13577312605488443564077),(321,69827377897575),(322,53175285961234361082316596293316878361),(323,8781690634857973473449),(324,4686036004055584063548),(325,4949440317356517584954005631729815),(326,16040714400),(327,1058448729051619482),(328,127008023060642),(331,72846340749793457857699976),(336,1080969476504428716),(337,1044962122311262411),(338,117582129842010983993188398),(345,2576121062818127341133536233373734),(348,140203907358878),(351,1044962121573015735),(352,72544183289032227680829490),(355,64987179291726390381420702),(357,9371765736944067092537),(358,1139544860908953760),(360,69822882502625414641688712),(361,229256563875893),(362,4686035980413466746900),(366,1148550409621086377),(367,762654482295209178314668474392),(368,8671010170416655884454),(369,138553297944749),(372,1062978719843999914),(373,846777897163456660),(376,9002835366219215044756),(378,131957099847791),(380,1040437629345521833),(381,1022646675111050293410137563159),(383,767580859659038056000489144342),(385,36574175493950781434495032),(387,16980516984),(388,1724984218788700213),(390,574474002033395903086309400759),(394,7932969250889076621465),(399,1121523315238166681),(402,105565331324985),(404,242663753972343489486328840217),(418,38387379751426189114761278),(431,9372081033453237706933),(434,4612231004014105788445),(441,8781708643209840279722),(444,139103993299125),(445,132505916776608),(446,107603105867361763047284804),(447,139104932946107),(451,139104932946101),(452,73753035326177461187027113),(455,136905305702511),(456,14362042451),(457,42206883539462937301948135597532438566),(458,792320013149394923604786012185),(459,4612100385330925314068),(460,17114685627),(461,6490680577825688097965427134750741),(464,968389381626019999),(469,1769956439361036347),(470,8781695141207319666846),(472,16644636824),(475,1711436585461309485),(477,107605761648993897411944493),(485,51177793126404014430159200165374083108),(491,39050656668750187854492907646883823664),(494,139101912670395),(495,112163139592373),(496,7933005281335363149977),(498,9335137990316217794720),(500,55012323461490873907814459),(501,37783101119885884734767145),(502,1080994218401947820),(503,1612350796187099174),(504,1663173),(505,131406405165216),(506,927847638929727662),(508,140203773485214),(509,17114652855),(510,4949477451326418884222903007854744),(518,8892402629995650359469),(520,1720444884227645487),(521,1751970081485447198),(522,9002857885317668774041),(523,314474551308705530535108558884),(531,140203907702977),(533,17114464415),(536,218257487749171),(538,77077581330124838243049641),(542,846779546430947482),(543,1144028117624897718),(545,314474553079809162431691153461),(548,11363951037713754841141),(550,13909408017268712341533),(551,131954281685163),(552,968374536541331609),(553,7600905337914900496554),(561,31132533399492327435911186),(562,968389382431498414),(564,120960239280285),(566,1080992568865448047),(567,8670893063630996660410),(569,1144028117692047542),(572,115461787683056913834795062),(579,4612172442925231693850),(580,61662338072320388378099860),(584,136904701386921),(585,136905372541081),(586,13959946393),(587,1612349146651091011),(588,108208011521562439939194918),(592,8855473075662380572712),(595,8892375605649040023688),(597,5152326321881675633144491742388419),(598,1324112719359836199),(601,72846340961487381234901150),(603,3984938117768413618217),(604,13578415989046484197455),(607,229253677752355),(608,4888635188482085905014632566112409),(613,93696436745360302324047897),(614,15637995717),(616,75264487775625273887031449),(617,139104597409979),(618,855784546662342809),(619,1747465382212231196),(620,10920936392637800587272),(621,7527113854721564467354),(623,139104932954299),(627,4685981960860928368719),(631,418884248469479468),(639,7010586999661312336025),(643,8523341629039725543619),(645,1062978718233084067),(646,12765570287405265166362),(647,69823841733316148160954516),(649,111225344855146434646253609),(651,72846340961487382174425246),(652,72542264354737060808425526),(657,134704604307609),(662,1058472919918264490),(665,12766142246207812681754),(668,9298239988122267181165),(669,15503909059),(670,69521167601592367714730146),(671,1139543211641512124),(672,7158066371160383324296),(675,23576045938032805247467550),(677,869299194237984938),(678,1139540462862344373),(682,9335110951675620638893),(686,132507057873052),(688,58639654561374146215035033),(691,14462819373070820950046),(697,73753219748578353382531220),(702,118210788868246),(703,5030517960476306921193488325591202),(704,136904768413849),(705,1720444884026400815),(706,119861130453155),(713,124826276740063985788190775),(722,136904768495799),(729,9187564045975697547440),(730,9335133471322622197913),(735,77077913371522014513725608),(737,7890649650996839106739445000568862),(738,574473699359187614264108327065),(739,762594035856640981818644127768),(740,14093884479500391555131),(750,4575211414528438140956),(754,402912933167973542150919582828882332712984),(755,756671262214283317),(762,1607854893543809118),(764,3505286745255513014302),(765,4686017990756385087544),(772,70126220951334575603638441),(778,100067035119783),(779,1612347497383321641),(780,139104597401793),(800,1720444884227727407),(801,1720444882482896927),(809,8892402627246200119465),(821,69293758047160790948467864244087668764),(822,60153611234756722313895573175625154594),(824,71335294173754012357468323),(831,1053937981793280162),(832,13355951675504417628234),(835,139104597401787),(845,213312839983132),(853,1040449724912754841),(855,968380035038912648),(865,1139543212782387393),(866,138554573168874),(880,1139543210366345385),(881,1612347497383387183),(890,1085473625820438681),(893,846779545894019226),(903,1144046262788374758),(904,112161730027669),(906,1148524020469465247),(908,1144045712696983711),(916,118209782235289),(919,11437846116896015368214),(920,139104932552885),(932,231453774987314),(938,139103993077941),(950,8892375605650315149487),(975,869299193969508505),(978,8855301948775836131449),(979,213859441066002),(980,563016481458847800),(982,26374594578),(983,218257487577106),(984,222655534088210),(985,220457182003228),(987,4612194985665668808784),(988,89466598585973777509982233),(989,3481897),(990,3547457),(991,208915598319661),(993,3252489),(994,213310356422684),(996,217708402933788),(998,222656205258780),(999,8892199941622730186912),(1000,213860246470686),(1001,3416427),(1002,217708537167902),(1003,130869835760325128897200163),(1004,8892389116999288594608),(1005,13909417057456738754619),(1006,127244054529256658508742681),(1007,3252501),(1010,3219739),(1014,594269556538370445468379701408),(1015,3383643),(1016,3416379),(1017,14314907612571175788578),(1018,3219749),(1019,3252517),(1020,1085496718383702214),(1022,3252519),(1026,3449129),(1027,1711436584052072507),(1028,3547433),(1029,72846488539932025062523048),(1030,3219755),(1032,1144019870952112191),(1038,3416411),(1041,3449141),(1043,3547445),(1044,107605171330660042675683368),(1046,120960239280281),(1048,14631485523),(1051,3383611),(1052,229254751731762),(1053,38387859366772102945759273),(1054,309507981736482249234144673822),(1056,3219773),(1057,229256563843149),(1058,3219787),(1059,1040449725583925415),(1060,195719647174733),(1061,139104932913353),(1065,8855491066420986871864),(1066,3219805),(1068,17114734779),(1071,3252551),(1073,3481929),(1074,3187019),(1079,628945780359091657592909742250),(1080,3383639),(1081,3449175),(1083,563006582632587305),(1084,1121520566123585717),(1085,1085496718383702182),(1087,418884248469340188),(1088,1720444882751332383),(1089,1071985919098699949),(1090,9298023806544864845878),(1092,132506655056073),(1093,7121289990348714778777),(1094,3481957),(1096,2089135),(1098,136905372475561),(1099,1697926884614660158),(1102,14362329171),(1104,3481963),(1105,7220852289221464919815161859260444),(1106,963872586918969395),(1107,33854018603831621241389086),(1108,11363487116369768685587),(1112,126941897095547263807578165),(1113,11363757365882650009629),(1114,13208440770560141156425),(1115,136905372393641),(1117,115463853326546462927396895),(1118,1121530463137636536),(1121,8892393622246639665310),(1128,69292297416595456813086117321003950130),(1129,136905372786869),(1133,70126220951325229083672742),(1140,14094924830806597451855),(1142,981890834189705397),(1143,13355938164705535516714),(1148,139650460467263),(1150,1860040527677186101),(1157,8892249483967611732149),(1168,7600927854263769931926),(1170,14429733014),(1173,115463336817676664797782057),(1177,1711436583984865309),(1189,9372062987717371166783),(1199,17114292407),(1201,4612172440176251281444),(1214,115464222261397151128420383),(1215,846779546229661850),(1216,1135039063399309484),(1218,7708226811039650114531746854215721),(1233,314470926191660838108038438953),(1248,7084306412612870471737),(1251,869298094726373530),(1254,604172774547402601065673072697),(1258,1044962121572991145),(1259,14430134434),(1260,544989436484976690),(1262,8523251546600273944726),(1263,215509513912350),(1265,93698614028676679063814200),(1266,114362095485080),(1267,127008023134409),(1272,139104127639708),(1273,4685981960308353646633),(1274,3383607),(1277,13960224921),(1278,8154307658476785270941),(1280,167680623869980),(1281,216059135492124),(1283,8781708649255677542556),(1284,1085478024403820697),(1286,14698569890),(1287,1099007517198532786),(1290,544994935116955704),(1293,140203705983135),(1294,3481959),(1296,1720444883556851791),(1297,9039990093386020774063),(1299,140201558532283),(1302,1053937981860438183),(1303,37782916652443498103365680),(1304,136904701567177),(1307,9335124487216131694765),(1308,8560329705973794463902),(1309,1630371791967707210),(1311,132507192058014),(1313,1630365194897940522),(1314,136905372377257),(1315,1139515171880214682),(1316,115757045584086491657052185),(1317,8560329699926614810820),(1318,195720318345252),(1319,3383655),(1321,139104060186805),(1323,1085478024404041864),(1325,4685981958111276711986),(1326,136905573802167),(1329,4464621033075992174633),(1331,3383679),(1333,8892393620047616549039),(1335,869295345343127705),(1338,139101912703165),(1339,94903075195733588503314474),(1340,869295893421129864),(1341,8892199941622528811161),(1342,16174882976),(1343,869299193969549462),(1345,1148524020402397338),(1346,138665908974841367788668502024),(1348,3416445),(1349,1040449725517029526),(1352,819750800968704165),(1353,1121500773102297238),(1354,4464607518428148195369),(1355,4686036006805235810352),(1356,869297544769233046),(1357,9335151508813493272732),(1358,933445177037821636662268747858),(1359,7933005284633897877655),(1360,1603350194404778020),(1361,195720250826797),(1362,210015244378174),(1364,27649843256),(1365,25703686200),(1366,572023680512016440),(1367,38387859294705713217495081),(1368,3449209),(1371,127008023060630),(1372,136905574195401),(1375,4686017992406457630776),(1376,139104396091548),(1377,3416421),(1378,572023680512278584),(1379,3416373),(1380,16711688373),(1381,210015244394575),(1383,16711590041),(1384,16711606453),(1385,139104597409973),(1386,136905574195431),(1387,113262516822174),(1388,7261417106009994342781856164159518),(1390,8781695141208057634985),(1391,1612358493171146790),(1392,196819494158374),(1393,196819964190790),(1394,1612358493171146822),(1396,37782326334113491792052260),(1399,1139544860908855477),(1401,11363446581224343371796),(1402,17114685633),(1403,14430003350),(1405,1040445327000658083),(1408,1711436585461358651),(1409,136904768495769),(1411,23576414949485369715179550),(1414,1720444882952658999),(1416,17114734827),(1418,1148531717319377078),(1419,1071985919501590726),(1420,131957099716711),(1421,27918278712),(1423,1071984270166999079),(1425,11476992165),(1426,8523224525002509672598),(1427,7748648061243099940566988172492855),(1430,118211393167510),(1436,8781713157805590585549),(1437,17114341559),(1438,8892402627248079364297),(1440,17114472655),(1442,4685981960860928131134),(1444,14832672962),(1446,130307833176236),(1447,17114390721),(1448,16980123805),(1449,7121298996998348071081),(1450,1040435979809480854),(1452,38388006954229444257472567),(1455,1711436584052072501),(1456,9334971341736640970912),(1457,11363739320698083385380),(1458,11806208973589176557600),(1459,6166585413865649138679527527186440),(1460,1085496718316200105),(1461,1085498367852478669),(1462,544997684500004920),(1466,228706942304318),(1469,213860850753570),(1470,1603340847549096009),(1471,7121289989799294664864),(1472,16174932128),(1474,11437274092115052650518),(1477,1612358492768493638),(1479,195720318378020),(1480,544994935116857380),(1482,1044962120432017571),(1483,1071983718196240547),(1486,1720444884228071518),(1488,13577312605488510672937),(1489,936859232539041861),(1490,11363464596172608708628),(1491,905323042246467737),(1492,227055728476210),(1493,11584848046354197815322),(1494,1612349146650828835),(1496,3449191),(1498,3449143),(1499,1724940786870951977),(1500,8523251547150365376687),(1502,13208364209366475661353),(1503,14094177265709348806766),(1504,1603335347977494569),(1505,1603340847884443689),(1506,11363757335096324431908),(1507,1071985917487964323),(1511,563016480049299512),(1512,563016481123303480),(1513,1071985916682657955),(1515,855787295844245658),(1526,1603343596931948585),(1528,1720444884026400827),(1529,3481969),(1530,8781695141208057520291),(1531,17114734823),(1532,604186374962882274493014966424),(1533,210019539738734),(1535,100067638714425),(1536,1657393389933281360),(1538,38388006873149807222235158),(1539,114856808165338543607906412),(1540,3449189),(1541,1099002567986733239),(1542,17114685671),(1543,13577312604387119996969),(1546,11363464597822077575204),(1547,139102986444981),(1548,32644797429120939409686569),(1549,15705358435),(1551,102266796671027),(1555,8486470661089399423126),(1556,114852565035841494197010497),(1558,16980582632),(1562,74961296959429793220690089),(1563,923343489412317364),(1564,16980353196),(1565,544968543952085028),(1566,1076488965346123938),(1569,9335151491219226722459),(1571,131957302050973),(1572,1720444882952609847),(1573,14094177265709348806750),(1575,11585127268431583174682),(1577,8523251547150365376681),(1578,13135541006139197554724),(1581,4612194985665668546608),(1582,196819964190758),(1585,16107151469),(1588,208919893876844),(1589,136902688039081),(1590,918833841128644764),(1591,8892199941072571670681),(1596,4169446090902021226537),(1597,1080995317913796767),(1598,7121289988698977624212),(1600,881445951957044213214049804316),(1603,1711499815500619836),(1606,1720444883825385566),(1607,14362935417),(1608,195720318378052),(1609,8892402627248079315142),(1610,127008023060649),(1615,126452360945775),(1617,1058459174680486046),(1621,15704399981),(1622,139104597401788),(1624,3252549),(1625,22971951976621062603735068),(1627,8892402629444485013660),(1628,1085498365570457769),(1630,968387181260513431),(1631,1040449725516857497),(1634,7464694291124310845380987174928431),(1636,8523364145387386757278),(1637,1067481766225600674),(1641,13135135722857952739382),(1642,819747501359702073),(1647,120960239247517),(1650,1878054926186668085),(1651,1884259),(1652,229263610101810),(1653,4685914397519326462002),(1658,136905574113481),(1659,104575551794423932041486355),(1660,152287461081116),(1662,136905573720217),(1663,1121530463808970936),(1664,968389381626019993),(1665,206716306628649),(1666,38386272807148185243189276),(1667,563009331411722281),(1668,11437553315291949621270),(1669,71637488735172821102379162),(1671,869298093988061337),(1673,27506124907062259125338139),(1674,13208440772759499759657),(1675,7932955736791659724953),(1679,118211594346649),(1680,4464621033075992297528),(1681,1720444882952609823),(1682,218259165700130),(1683,968389382431424665),(1684,14093884491596093153335),(1685,11363739317399145783337),(1686,14093884491596361588791),(1689,8154307660125851435165),(1691,9039976582587138564269),(1693,195729982054436),(1695,14430126103),(1696,14020606465495427686492),(1697,128657222557782),(1699,11585406543835483824178),(1700,8892393622246505341086),(1701,1711473419906547771),(1702,1040449724778659998),(1703,1040449725517078678),(1704,8523364151435908800665),(1706,139104932602009),(1707,93699684065875466513735730),(1716,544968544220520489),(1718,8892393620597372362925),(1720,132505916743840),(1721,131956831412335),(1724,208915598368813),(1725,113262651236535),(1727,139101912670389),(1728,1711473419906588731),(1731,8781690634857772146863),(1733,31133049908326391303356434),(1734,104575551798932480008347677),(1735,1099007515789058211),(1736,1099007515789025443),(1737,1053954476615459010),(1738,1720444882952659003),(1740,13020618931),(1747,563016477834649641),(1748,107606351922292306368372777),(1749,118211594346655),(1752,10920972421984172711944),(1753,1139531664554631277),(1754,1720444884227678255),(1756,209463542431794),(1757,869299194305052831),(1758,17114341563),(1759,5050909320591770751523452421161126),(1763,1720444884228071486),(1766,139103053553853),(1767,2292073236158309922888093182271524),(1769,89464679908407982143356964),(1771,26106159122),(1772,544994935116832809),(1775,1062978720179380399),(1776,115463853326510728799469615),(1778,9334921800491271078058),(1779,544994384287301682),(1780,17114341535),(1781,22971952030670855738851356),(1783,14021128846211247677481),(1784,5050909321196418182810300444950690),(1787,115457101651563058035015710),(1788,1121530463137497257),(1794,9372022455321329320094),(1795,720660062145798165),(1798,11806208975238511042597),(1799,792374714829109685930913316909),(1800,1139513522209980564),(1801,11363464596172608692259),(1804,37783101322573157069398057),(1805,69520023853916902279889046),(1808,968380035307593881),(1809,140203705983159),(1810,195717969240100),(1811,1720444883825385534),(1812,7932955736241568268447),(1813,1720444882751307807),(1814,1711436583984922653),(1816,8892402627248079167657),(1817,14093884491596361850967),(1818,117658147291287),(1819,208915598417965),(1820,7932955736791659724959),(1821,7121298996997744017558),(1825,14093884489945752018975),(1826,1071985919434211494),(1832,1720444884026613847),(1834,34155032438498081972142108),(1840,13020602547),(1842,1603350193397932105),(1844,1085494518957334697),(1845,16175038665),(1847,139104597450939),(1849,932356736383549611),(1850,15906611389),(1854,136904701288617),(1855,13020651699),(1856,73753219672018809186042020),(1857,112162871140533),(1858,206721072414841),(1859,208922913775708),(1860,107212853936277),(1863,1139515171880214698),(1864,1121530463808577705),(1867,70126184003807081819349128),(1868,136905372278937),(1872,10403119253),(1875,1711436585126027341),(1876,195721459228708),(1878,53174251885207593049578039965913694264),(1882,14093884491596361637947),(1883,1657386792527847503),(1884,64987548177061670326337688),(1885,1711436585125814331),(1886,1720444883556638767),(1887,8523265061247782371497),(1888,93696215424967663082061846),(1889,14499703843022526840860),(1890,16980517045),(1891,1099002567986733237),(1892,1243039128766054421),(1893,572023680512041015),(1895,126457461932231),(1896,4685968447310448222249),(1898,206716306726953),(1899,15704498285),(1902,11216124833512066236456),(1905,1085496718316462281),(1906,1720571878760570927),(1910,136905573703849),(1913,138554572267623),(1915,93694961005834405559975955),(1916,8781713157805590405283),(1917,1139540462862295221),(1921,314465182133603519358162083865),(1922,968374537346662553),(1923,11437553315291949621286),(1924,1139544860908855483),(1933,134704604504265),(1934,8855513644349823500479),(1936,17114685647),(1937,140203504623791),(1940,139653682085999),(1942,118211594150041),(1943,195720318345284),(1945,102265051635863),(1946,1080966173539803194),(1949,7084410014100092207255),(1952,4612172461069388365874),(1953,134705678311625),(1957,136905372541121),(1958,8634112159975696826495),(1959,4686036004055584088123),(1960,16712114228),(1961,115465033918148490453106719),(1964,8781695141208057634991),(1965,13208972256890768416871),(1966,70126220762172394527023240),(1967,864788446912536744),(1971,11437553315291882373142),(1975,1139540462862434497),(1977,140201558548671),(1980,275402814367539348174450523784103093035795858231377948),(1983,140201558532279),(1984,4612231013360290193464),(1988,1085498367919579337),(1990,134705678311631),(1992,963877533245440151),(1993,9187550532427431878822),(1994,1139516820879220884),(1995,119860459299015),(2003,1148536115030311064),(2005,131955221397664),(2010,4685796232327844858647966997840024),(2011,4464553463685533098037),(2015,132507192090782),(2016,945824577541351404649922805790),(2020,4464594007628192350258),(2021,210564597424181),(2022,139104060408019),(2027,1053959968133062742),(2029,1693459025222631545),(2031,8523224525002509721750),(2032,8670771448846790983843),(2033,72846562344937562890952873),(2040,8855428060561995792544),(2043,1040432131384615062),(2044,1030031100196165954056554455090),(2045,1040435979809628329),(2046,22971509232241996432949276),(2048,131407411994782),(2054,8781690634858913095846),(2057,8523364145387923792055),(2064,140202162446489),(2068,96718530190178667869995049),(2070,563016481458626613),(2073,68311909709058663345578142),(2079,138554573168797),(2080,8633832901060040597566),(2082,9298240003516906070080),(2083,1603373833904807989),(2084,71032730672951778725888163),(2086,38388006900180751506399285),(2091,4464621031426389106729),(2092,9335137999663073337517),(2094,56221839833642485253595272),(2097,1062978719843868847),(2098,9002857884217955876921),(2099,13872915419314231648342),(2100,8633941019887630368831),(2101,138554573144173),(2102,8523323606392395554974),(2106,15975173135896869732384),(2107,17114521810),(2111,986394983572717723),(2112,73751411787513494880067732),(2114,963880284305956928),(2115,136905573720233),(2117,7121289991998519263407),(2119,10201260105),(2120,13423018071),(2122,115461271264300344905031774),(2124,572015983460925502),(2127,206716306726967),(2128,1085488469965807769),(2129,93698466391651154615869493),(2130,14765252761),(2132,7121258451955640090760),(2133,63475763668198435427893396),(2135,73751411796522344006320281),(2139,1720514711337615422),(2141,1144046259231162536),(2142,14094393464882962882622),(2143,3969968248809894539795619995785271166615666744),(2145,14094393464882962882654),(2147,136902688121001),(2149,1099002567986790587),(2151,1062978718233108643),(2152,8781713157804248031390),(2156,139654890127590),(2160,41211017252699670956503040973096550548),(2162,106663500767381),(2163,8855301946572114747451),(2168,16644751512),(2171,9002857885317668872356),(2174,8597223188074167853206),(2175,8486367067297953923135),(2177,72544183090872744565268586),(2179,13577366650333441122352),(2180,864791195288543289),(2181,1693459025222762617),(2184,92367097438265),(2200,111225344855154132972478505),(2201,1058450378587398298),(2203,8486367065098930667583),(2207,103915929796773),(2208,115461049885357061880930398),(2213,968387181864665239),(2222,12080971813),(2224,100063678767145),(2226,810731503931039785),(2232,8633941016591847006318),(2235,100066833260583),(2244,72846340749794557503545480),(2248,873798943896707223),(2252,1720480623255085166),(2253,756688308402659385),(2254,132505178308764),(2257,13422764057),(2259,8855473066866287550488),(2260,1603350194001715241),(2262,132504641609881),(2265,105563922063512),(2267,1139540462862344379),(2269,869299193969549478),(2275,58035449946521208748359848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2439571 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc44b38079124d 0x20c40e9816a80f3 0x1e60ec807912ce 0x24fc03c82a7124d) (w 0xf4c0a940798e62 0x37403c896703b2 0x45c203cc99300ae 0x11043ac898f210e)) (q (w 0x17c1bf838f0e62 0x3de206ec99300f2 0x132c27584e9077a 0x23c44f98b451492) (w 0x383c4718bf31812 0xa9c47287bd1046 0x263420288e1176a 0x249c4c784050f2a))) (q (q (w 0x262406e893f03e6 0x137c0ec838f0d2a 0x265402f873106fe 0x264c02b80530092) (w 0x263a06ec0790882 0x2fc20b5c99300be 0xdbc524865f193e 0xb3c1ff8441127e)) (q (w 0x24320cac8f10752 0x6541ab915d1b9e 0x1d64616876b0632 0xaa416783ff00a6) (w 0x255402489950752 0x3744c9805702d6 0xffc820405380f2 0x1241c3899512aa)))) (q (q (q (w 0x249c3ac876b06c6 0x1e406e805302d6 0x41c1d140539326 0x1d6c55c81b480af) (w 0x99c51640798092 0xf3c1e88125074a 0x10640a98311061e 0x6ca06ec74f06a6)) (q (w 0xf440929133051e 0x10640a98311061e 0x10147fc410786a6 0xd4c0574125854e) (w 0x5ae331876f18d6 0x1d40ab838f02bd 0x19740834157932a 0x297416185a501ba))) (q (q (w 0x158c4fd415fa18e 0x2e20dac035032b 0x46720f8c1370106 0x180430282e3020a) (w 0x3d7c39e41f38176 0x2bdc61342098d1a 0x279401886050242 0x87e013880a8063)) (q (w 0x187c30e80650a1d 0xdac0a081f28483 0x1f120f9c1a90036 0x5b43d38815050a) (w 0x1f74732847f02ea 0x182c46c87bd0c52 0x22a41988c091786 0x99e1df88d51046))))) (q (q (q (q (w 0x24fc01c81251061 0x2ae43b7874d06ae 0x1994478826712f2 0x2f0c86c890d1d32) (w 0x262c0d487710506 0x30245448049132a 0x24fa01cc8d5176a 0xe45af4267880a)) (q (w 0x5ac092893e8073 0x124c55c81e90e9a 0x5ae4b38049132a 0xc6c74c839b11e1) (w 0x428c6028397080a 0x1ef446a8bb5127e 0x1244ca8b5f11b2 0x2ba47128ad883d3))) (q (q (w 0x22dc486915d065e 0x43640b5897903d2 0x220451080390d2a 0x2a246048bb114ce) (w 0x1dc45af88d5119e 0x26244b383bf059e 0x1244ca898b0352 0x220451087d08073)) (q (w 0x208c3ee82de82d7 0x1f143f0816b11c2 0x63c43b89790f66 0x24348ae80af065e) (w 0x262c4b383bf059e 0xe42eb85d9132a 0x12486c81a91312 0x16bc78141e98ee2)))) (q (q (q (w 0x22dc49f904d080a 0x182c0f48e9911e2 0x259c1df877121b2 0x26544c581a91312) (w 0x5e201cc0390092 0x416461c41e9880a 0xb7e2b58d71050b 0x15a42b18d7b1215)) (q (w 0xd9c445430b868e 0xc6e01c8052861f 0x14ec4eb806d0b39 0xd5e2548659172a) (w 0xd2c1e6841908b5 0x1ab428943638282 0xdae8cd89c086d3 0x283a1b7c61b1d8d))) (q (q (w 0x96c2a343878576 0x412212dc60b15c2 0xc58d42c98592 0xe6e0a28198872f) (w 0xac60a282b105f9 0x1ca21d1c40313bd 0x23a433543cf88a2 0x90c5a644038c16)) (q (w 0x1d543ae8a5315de 0x124e3588a0288b7 0x2821fac41b07e9 0x29d45b08459027e) (w 0x11662938b388143 0xd427a8e730019 0x3610a820f011a 0xa143c584691581)))))) (q (q (q (q (q (w 0x323408e8b06811b 0x184c4748d151c4e 0xa9c6f042858c2e 0x132e1bd8f6e88d3) (w 0x371a267c72b0d85 0x15d441c44df87ee 0x291c7508e1089d3 0x15ac2df44eb8696)) (q (w 0xe261ec838889fb 0x36ca287c56b13c9 0x59c0bf862b1872 0x85c17084528a27) (w 0x186c1b789d7035a 0x1d7434344538576 0x1904231863a8ab7 0x1b543a282ab055a))) (q (q (w 0xae66f482b888c7 0x366404790012019 0xb846bd8ebf1c76 0x1eba2bac61b034e) (w 0x401f459d855a 0xbb2000caa5055e 0x1d746bf841518da 0x404c5cb403f8576)) (q (w 0x21c68f89d716aa 0x362c15684e88b5f 0x16c63118ef889d3 0x8ec16b80ef0d35) (w 0x14a077c1731bb2 0x15c1ce45b78ee2 0xafe32e82be80af 0x16fe024807521b1)))) (q (q (q (w 0x3a4449382770635 0x74c2df8277948a 0x188429e45bf8b6e 0x16146c846139b1e) (w 0x33f455c90908b0b 0x263c5db8e328c2f 0x261c4c6890d0c2e 0x7644c485bf132a)) (q (w 0x263c1408a968c4b 0x249c476861712ce 0x5444c6890d0c4a 0x16dc4c98987132a) (w 0x436230bc1d90b7e 0x259a312c2bf1572 0x1ee4176462794ba 0x249c1d38805069a))) (q (q (w 0x2e8470c8c5b115e 0x17434c828111e2 0x25e44c6898f05ea 0x2b4401c89268c5f) (w 0xafc86c463795aa 0x189c22086370c5e 0x243416189950c2e 0x1242df85b71326)) (q (w 0x189e0d589268c2f 0xc7c15f8143141d 0xafe22089270636 0x114c0d28b230205) (w 0xd341408a0f0c36 0x1744c785bf121a 0xb0c30b82bf00f2 0x16dc4c984410c6e))))) (q (q (q (q (w 0x264c220863721b2 0x184a02ec0490b6e 0x23b40a18c0b141e 0x259c1a98e210c4a) (w 0x16fc0ec82c300ba 0x17602486170b6e 0x76c7c8812108bd 0x6cc5078cff00a2)) (q (w 0xb0c71a828f074a 0x185c02e85850b7e 0x2a64117841903b2 0x29e2028c96706a6) (w 0x6c345903f0012 0x16fc67f88bd2002 0x11dc537841911da 0x464416186210eae))) (q (q (w 0x259c1a98a9900a2 0x185c02e85850b6e 0xb0c4b3810703b2 0x1460ec86170b7e) (w 0x1ae46838e81124d 0x56c34581810d2a 0x1d5c23b90d91f7e 0x386c04191910c42)) (q (w 0x16142df890d0586 0x1440ec861700ba 0xd6402485b71326 0x40e313890c80f3) (w 0x1c42ca84c3181d 0x235c549887317e6 0xf5c3bb838d11aa 0x40c07b86a7074e)))) (q (q (q (w 0x25e467f898f0502 0xd6403c861b117a 0x54441885bf121a 0x76430b805d130e) (w 0x16dc4c980510882 0x40a03cc049132a 0x3de4c9898f023e 0x3e5c34586951a0d)) (q (w 0x3d64326829d0fb2 0x1bbc0ad8657124e 0x243430d80f711a6 0x76430b805d0b7e) (w 0x16dc4c980510882 0x110401c40f780f2 0xd341fe41039326 0x1742c285bf0586))) (q (q (w 0x3dc03c81d90c2e 0x174081892680bb 0x1462db805101ee 0x764161810701b9) (w 0x3d4401c80510b7e 0x17602887591326 0x1e64c786570b01 0xfdc6ef91c70b65)) (q (w 0x258c11586951dae 0x110405789790fba 0x6ac4c7832f077e 0x23c44c98995121a) (w 0xb0c0d5895f00f2 0x264c8ae890d1ea2 0x1443ad85bf0eb2 0x23c0aa407980ba))))))) (q (q (q (q (q (q (w 0x2453c908e81bb 0x6c4bc815307a2 0x6b406e898702be 0x10641178a991772) (w 0x17403c896706a6 0x16fc028874d0eb6 0x46a2004c2c303b2 0xb0c50740518bea)) (q (w 0x1e631182c880bb 0x193206ec3f91c09 0x1dc3d640f79be2 0x40e6df84ba80ef) (w 0x41e30a8f970d25 0x1cc52788a318b9 0x27426c8a851002 0x23c41e383c5001e))) (q (q (w 0x25e4153831d0382 0x3d2c49381f322ba 0x18cc49f84411592 0xa0c486800922ee) (w 0xdfc02489951de6 0x15a4018411f80a6 0x2b3c159898703be 0x249c202818f0646)) (q (w 0x47c01c8967015e 0x262431991771de6 0x1244ca81d906fe 0x14c4868009127e) (w 0x1934083864e8063 0x186c377865716d6 0x15c23b8054815f 0x3d4415e836f087a)))) (q (q (q (w 0x200a02ac1d9124e 0x714712862b00b6 0xf1c478800f013a 0x5cc4b3896309a2) (w 0x62402a831d0356 0x195410e823f12f2 0x3e5c50386cd0cba 0x1a4c81f85210162)) (q (w 0x186c49f837f0d1a 0x262c057898f0d4e 0x243400481d90062 0x22c492405580a6) (w 0x13d427c80350206 0x1a2c4c085fc80af 0x3dc0d0845900ae 0x85c10782150c2a))) (q (q (w 0x2bc30d837f00aa 0x240ec80311316 0x2a24634845c80ab 0x259c46f83f50272) (w 0x275c4c389a31ca2 0x1a9c02489951312 0xd4367890d131e 0x85c02a87050e06)) (q (w 0xc44c580af03b6 0x15e00481d900a6 0x259c1d383f51b75 0x457418e81ab12c6) (w 0x76c02b8879124e 0x263c353861b127e 0x243400481d9015e 0x1543828703006a))))) (q (q (q (q (w 0x15e02980311316 0x33d401382e31fe1 0x74422e874f053e 0x259c1d383f50272) (w 0x457418e81ab12c6 0x1a9c1bf893f124e 0x240ec80af131e 0x16e01a8053121a)) (q (w 0x259c0f6828107ad 0x15c02d82bd1592 0x1543818705006a 0x263c353861b0092) (w 0x764018898b015e 0xc6029890d0012 0x21ec3ca8309131d 0x5e40c48f930d9e))) (q (q (w 0x186c32f8e7d124e 0xc40e98967080a 0x24fc024899500a6 0x291449340558012) (w 0x74c02a90d90072 0x14c1bf80490062 0x3b5c02f89928063 0x183463c84b7131e)) (q (w 0xc44c68927054e 0x76441881d3121a 0x1565648009127e 0x1443068237110d) (w 0x2b2449382a717da 0x7644c4898f00a6 0x74c4868031131a 0x2449f8dbd132a)))) (q (q (q (w 0x15e40c8b6680a3 0x62c16b8d25078a 0x223c04e8809104e 0x18348ae84b72352) (w 0x26340ec89891dae 0x264c38d84410062 0x249c18e82a700be 0x23c4007893f11a6)) (q (w 0x243402886571606 0x154518897903a6 0x2e8448640518012 0x238c4938bf31cfa) (w 0x263c3ca86990886 0x1014018898d071e 0x2449f805112ce 0x1d34169812480ab))) (q (q (w 0x16e004893f0ece 0xefc02d81510511 0x234c32b89271dae 0xc44c681d900aa) (w 0x1444b38995080a 0x14c0248009127e 0x249c52290d880a3 0x12402980390ee2)) (q (w 0x436201cc05103a6 0x1562db80510092 0x224c56482d3124d 0x262c4868bbd1e9a) (w 0x306c49f8f29131a 0x2442c89950072 0x15402f899300a2 0x56433f40098062)))))) (q (q (q (q (q (w 0xe61f5898e8063 0x238435888810469 0x2ed4374839310a2 0x278c768819110ee) (w 0x6a44c5893f1312 0x26541ff88d30c6e 0x244aa83af0092 0x2b3c478833b0eb6)) (q (w 0xe4029890d12ce 0xffc56788f10676 0x259c1d78049132a 0x14c486800912aa) (w 0xcbc8ae84168073 0x243401c89270552 0x2654029896707fe 0xe600489550092))) (q (q (w 0x342416a809b16c9 0x3a6449f832511e2 0x20ac01c896704ee 0x1244ca80ab109e) (w 0x146029800912aa 0xcc4684809b05a9 0x15403a893e80ab 0xebc1ff8331088e)) (q (w 0x2654055884f1056 0x14c00489550092 0x1d3407e815680ab 0xdb403a8df9127e) (w 0x1444c7805511e2 0x265418d80ab11be 0x259c00489550092 0x249a028c03900a6)))) (q (q (q (w 0xe40288f511dda 0x182c6dc8b008073 0x1563a9824080a3 0x78a02dc0051311) (w 0x355405140758c22 0x3d2c01c408ba1b2 0x42ea045c0390116 0x212c86380e306be)) (q (w 0x22e01c80090116 0x197404dc5a50071 0x198c2db90d8813b 0x124045809b013a) (w 0x349402b408b92f2 0x30645d4818d0d66 0x3c19a881f038a 0x339c486844922ba))) (q (q (w 0x22c220898f112a 0xed415480391312 0x14c49380031006 0x15e478800912aa) (w 0x1dc4024871b21b1 0x7cc02b409b80a6 0x12f404d898f112a 0x14c3b880390116)) (q (w 0xe2029c1a91316 0x34ec4c64057912a 0x20940c4888d10f6 0x200c8ae8449038a) (w 0xcd400489550006 0x15c486800f124e 0x195c58188f10116 0x17c4c9803900a6))))) (q (q (q (q (w 0x14c24890ba801f 0x24024800f0072 0x17b2004c0391592 0x17f427181010a52) (w 0x199c002856b0c0a 0xcfc4804005802a 0xe603190aa801f 0x36346800d0d15)) (q (w 0x2642024c56509b9 0x199c2e240538012 0x17e0478b2480af 0x26c2031c0090ce5) (w 0x244cf408b8012 0x276004875e8137 0xdc2051c009137d 0x244dc40ab8012))) (q (q (w 0x2c60048972815f 0xdd2071c0091231 0x242bf40f78012 0x40600490f081fb) (w 0x30d2081c0091295 0x2424c41078012 0x48600483b0823f 0x4382092c0090275)) (q (w 0x84c01c40098012 0x11d43a9807e8073 0x1fe32d865315ba 0xb440fb82a118a5) (w 0x262209dc1a7019e 0x2a2c6cc41438ba6 0x462413041519fbe 0x26220a9c6610276)))) (q (q (q (w 0x198409d41558b9e 0x275c0a8413b802a 0x54a0a8c08708a2 0x1fa0a9c1a7002a) (w 0x7c40a9407f947e 0x2ffc0294153802a 0x5461aa815082af 0x11ba0acc35b0911)) (q (w 0x186c170415f8a3a 0x64637c8b3c82f3 0x18220d0c3471241 0x198421a41a98cc2) (w 0x6ce3ae81e48357 0xfa0e0c659094d 0xb1402f403f8696 0x7162108b5280bf))) (q (q (w 0x73204dd0670135 0xb0c02641cd8cc2 0x67e1a5819e809b 0x15820e8c1d103d9) (w 0x275c01c41d99b32 0x77e74280528073 0xb320f1c24517f1 0x1d740f041e58bd2)) (q (w 0x7b619983ba83c3 0x13020f9c3310729 0x325411141f78cb2 0x88e31084aa843b) (w 0xbea115c32108d1 0x1d740eb422f949e 0x2061b0808083af 0x262211bc52504b1)))))))) (q (q (q (q (q (q (q (w 0x28344c442418af6 0x98627d898884b3 0x262213bc5031311 0x14044c4429f89e6) (w 0xace2ef89888543 0x262215fc5e11311 0x13dc4c442c58bc6 0x36606c89888593)) (q (w 0x2622069c0d31311 0x3444c440cd819a 0xb3683f898881a3 0x262206bc0d71311) (w 0x172c4c442d18b9a 0xb862e8898885ab 0x1422171c5ad0a09 0x16b406f42fb8b5a))) (q (q (w 0x1e2d6800681bf 0x32184c5ad0bd9 0x8c0f1400d8b62 0x8766a8821c83c7) (w 0x75a111c4af0445 0xaac2e341d79d8a 0x1d606180748637 0x17fa00ec01d0375)) (q (w 0xa2a061c13d058a 0x6ee01a84a51e36 0xa2e30f81ad11b5 0xce44aa800311fd) (w 0x46447ef8054863b 0x187c30e82bb0696 0xc86655898e863f 0x41ac191c75d15a5)))) (q (q (q (w 0x432a197c695124e 0x196410e43318c3e 0xbcc1a48b22843b 0x3a3c5238ea105de) (w 0x742177c75d07b2 0xc219ac02f0062 0x192018c43d12fe 0xb5219dc0df000e)) (q (w 0xf743c6434989ca 0x60e12a8182869b 0xb4212ac25905a9 0x11c46c943539a8e) (w 0xf7c2b489fa86b3 0xdb6796812086bf 0x180a1b7c2bf1df5 0x37c02343718ac6))) (q (q (w 0xa4c135873c808f 0xa4c137873c84d7 0xdd61f284ca84df 0xdfe270854f1d2d) (w 0xe3615982c50051 0x11ea1c7cb811af5 0x2c30e84af13ae 0xe5668f81208727)) (q (w 0xc2212ec25d0549 0xa72011c0270046 0x1cf439b823d0cb6 0xe9601985630df2) (w 0xec601a8a3f1b0d 0x1cdc11e86670539 0xb4211ec56b0e7a 0x3dfc3d0429d859a))))) (q (q (q (q (w 0x2ee48a583108777 0x95615f82548623 0x181a19bc3371219 0x98416a43c59872) (w 0x15141f9868e87af 0xb521f5c5ff0ada 0x34c16843fd8542 0x1a2a210c029082f)) (q (w 0xf9c18744358542 0xa541228d0e861f 0x110e12c82d087cf 0xf9c36485270789) (w 0x27c21f3c1410d8a 0x211c2cc444996a2 0x2b020bcc4b102f2 0x166a187c29b061e))) (q (q (w 0x3ff2095c9d50256 0x18a43188611045a 0x16e43d6874888a3 0x45c4ef8df7018a) (w 0x1e2c14a8c38818b 0x1c0c21a44599a1e 0x1b742b344358c36 0x275c29d8d0088d3)) (q (w 0x377c4eb8d2688df 0x159453a44718b62 0x11d622c8dcd105a 0x1a2a244c61f17e9) (w 0xb32248c2770c42 0x12660698491196e 0x1a42253c1ff0715 0x32423044ab84c2)))) (q (q (q (w 0xe341ef82990d76 0x9417144bb8566 0x13060058cb7178e 0x3d41e88d330c05) (w 0x2c73f8cb7042e 0x147c17d40f58ac6 0xb5462182d085f7 0xf463c28789048a)) (q (w 0xe16452838512ad 0xe063a383810b79 0x39521d1c4010745 0x6b404941318262) (w 0x10063d887fe8127 0x7d40f78667089d 0x26742028dc683df 0x42520fac99b1282))) (q (q (w 0x332c0e8444f8bde 0x2c68580df005e 0x41a4719895c805f 0x37e2f781111b2a) (w 0x266c4ce8eb512ad 0x38cc4b840df81be 0x37e06f896f12d2 0x5f4179817f0011)) (q (w 0x744003400985e6 0x14b20bec20b0df6 0x4bc09841d195f6 0x2572097c445088e) (w 0x290a098c9c307fe 0x6f40d841838306 0x4ee1aa813a8363 0xffc47e85b90709)))))) (q (q (q (q (q (w 0x25a44ab8d430752 0x3647df41bd8bde 0x984170820b8932 0x12bc198821285e7) (w 0x13a2198c5990b36 0x1aa45be4385897e 0x130e1de869a8933 0x24e2155c2ab0b39)) (q (w 0x25644ad890720ae 0xa7612c829c8997 0x13460a58ea11a15 0x1b4c75b811d0305) (w 0x14a0c1cb9d1b8e 0x137c27544d9991e 0x22fc0b38a6705da 0xf643ae87631722))) (q (q (w 0x23c226ec60d057a 0xcf419f890d02ca 0x259c765893f09ba 0xbba26fc6d31956) (w 0x137c26c40d581aa 0x60a26cc995131e 0x5b43e98bf314ce 0x230446388bf02ea)) (q (w 0x183402187631722 0xddc0baccab124e 0x26344ca84d9131e 0xafc12082d48307) (w 0x60e0c1805289b3 0x22fc53386d32331 0x59449344df932a 0xccc486893f09c3)))) (q (q (q (w 0x1d8c4b38ed51d96 0x323c09086d309cb 0x263c02984df132a 0x138448641838306) (w 0x1d8c090833d0666 0x24fc4708ab109bf 0x60c4c644e1a332 0x2a6c69b80288307)) (q (w 0x34c01a83dd13e2 0x136416883fd04c2 0x42c44082bf0482 0x9565e3825489d3) (w 0xa414e80d3039d 0x954130827707ba 0x6e40314255857e 0xbf441c88d1095a))) (q (q (w 0x11fc3ae90be853b 0x1d141538431124e 0x1a6c075844a8863 0x1ec158812f0e3a) (w 0x1d0c2bc8d250932 0x1ff412a8431053a 0x13a461c87d50fa2 0x1b7436d86cf146e)) (q (w 0x161c561861b12f2 0x203dc6d51316 0x2554157811b0b52 0x1ef4647858700f6) (w 0x22fc4648a6713ea 0x25e4193909f1182 0x24fc2d781208003 0x1ee36786d51316))))) (q (q (q (q (w 0x3ae48683cf11e1 0x4be1d59029025e 0x303c307849d0021 0x155c35484990902) (w 0x1f543e1885f025e 0x1b7436d86d508d2 0x1d741c340118b0e 0x45c1208bab124e)) (q (w 0x3aa08bcd951102 0x45c008833d067e 0x299c3de807b12aa 0x2b0c3f88bf310c6) (w 0x230446388bf1192 0x449f8c8f09be 0x636a89791316 0x275c239821706e5))) (q (q (w 0x463ae8ec70182 0x64c780010305 0x984341874d0699 0xd406c815505a2) (w 0x95203dc7050e06 0xafc30d807b146e 0x427c26f893e80f7 0x323c3ca88e11562)) (q (w 0xa3c01a40018002 0xbbc20a8a9a8183 0x45e161875d07b2 0x4be5e989d70729) (w 0x323c3678955127e 0x41fb83ff080a 0x23c4ee428f8306 0xc4401a81af01ee)))) (q (q (q (w 0x384a07bc7050e06 0x3bc5018547077a 0x118c24c89df0fa2 0x262c67388b518ba) (w 0x4ba0d7c1ed12f2 0x249c02181af01ee 0x28745338c39022e 0x22fc2aa8ac3158e)) (q (w 0x137c16188c1118e 0x34c0144117927e 0x90426c82d104c2 0xfdc08b412f9872) (w 0x323c20284070812 0x263c0c1828f12aa 0x64b3800107fe 0x45e3ae83d908a5))) (q (q (w 0x21ba000c0011329 0x3b1c00889d7042e 0x1d7415e83d9022e 0x9c486840118c36) (w 0xd41668e7f073a 0x9dc1ed820f01b2 0x136409782d107fa 0x14a08bc2bf0482)) (q (w 0x3b2c49f40018002 0x1214024418385ea 0x90c03287110946 0x541768f5d0062) (w 0x198415e83612102 0x14ac12c85068093 0xfb40fa844f059a 0x299c018817b0052))))))) (q (q (q (q (q (q (w 0x134445f8e110012 0x19841c480491fb6 0x311c1ec82bd0eba 0xbd4531890c8013) (w 0x44c78009035f 0x19426840098d2a 0xafc2b9817d005e 0xf6415e875d1872)) (q (w 0x26540048966805f 0x38c02481008013 0x2bc1ec875d13e6 0xbbc59190ae8093) (w 0xfdc0818e8f1ff6 0x2c44ca80a30092 0xaf43ae80010012 0xd84080400987b2))) (q (q (w 0xaf43ae817f05da 0x32ac0d7404987b2 0x259c024898f0147 0x3bec61c8053132a) (w 0x302428940098012 0x42dc87b88e10093 0xf643ae8183035e 0x12444f40e39836)) (q (w 0x60c0d78a4321ee 0x7ec1ec875d131a 0x306c07183f71d1e 0x259c4c7846d0d2a) (w 0x28a024c9950012 0x2b1418c82ed02fe 0x5fc48740a38bde 0x137418c833d05da)))) (q (q (q (w 0x266c7eb8ecb1282 0xf6415e875d0146 0x26542368967131e 0x12477d836f1872) (w 0x2632004c0530012 0x26544c7804982ea 0x972051c37700a6 0x38e3e285dd0bde)) (q (w 0x134a004c0090145 0xaf406a40a38eba 0x5d634a84d281ab 0x292c00386610301) (w 0xfb42b2852b09b2 0xc412183350052 0x28c62383d9057a 0x353c83689d68063))) (q (q (w 0x134405386ab165a 0x311c0188e1105da 0xf6415e875d0146 0x1d8c0b389cc8063) (w 0x227c6048ab1149a 0x3540fd913711de 0xaf43ae83f71d1e 0x59c83240a787b2)) (q (w 0x3024558862b0ec6 0x1d740538dc711c2 0x306c4c683d9057a 0xfdc06a8102814f) (w 0x9fc40682528207 0x2fcc42e811f0cfa 0x238c24d8bb10fa6 0x42641a288e111be))))) (q (q (q (q (w 0x22c27381031b8e 0x12f405380b1015e 0x306c4c7858706ee 0x4004803108da) (w 0x14a004c75d02ea 0x241bb898f0092 0x219413d4009932a 0x299c43580f901be)) (q (w 0x14d428885590fa6 0x2db469088c1117e 0xc63698763158a 0x24340c1813b11e1) (w 0xc44b3833d067e 0x44c7898d097a 0x12602983210012 0x42642b28ba31e5d))) (q (q (w 0xffc00a803f1812 0x60c48688f111c2 0x11b48cc89551316 0xc419e833f0d2e) (w 0x26344c784bd0d2e 0x4024805312ce 0x249a024c9950012 0x12f434b80310666)) (q (w 0x14c4b3898d131e 0x240008049132a 0x12619f88f08063 0x2384558876309ca) (w 0x26544b382f52332 0x29e12089e68117 0x24018808b00a5 0x374a018c55b0013)))) (q (q (q (w 0xa1c057c90d22ba 0xb449f87ff0336 0x1eec5338881161a 0x230446388bf097e) (w 0x1ec3b185ef0ae2 0x249c4c580430c36 0x1b6c36e8031130e 0x2400086cf0daa)) (q (w 0x16441c240b1931e 0x384a06fc7930c82 0x3bc2a381450986 0x23045638ac30fa2) (w 0x37c31d40ef8ec6 0x390c03d8ce71316 0x22fc50e8a671ca2 0x10c3b188c1118e))) (q (q (w 0x244c38031124e 0x65a018c0b1131e 0xc44b3407b829a 0x1dc41c403180a6) (w 0x27d41578593170a 0xa1c07f890c80ef 0x1ef47568077127e 0x231c45f88c917e6)) (q (w 0x186c36787631182 0x2c63ae83ff057e 0x2434478813b127d 0xcf419f832701bf) (w 0x11a44aa89270162 0x4004898f0c86 0x1dc143893e8163 0x230445f89552176)))))) (q (q (q (q (q (w 0x2c416780430ec6 0x1b3c000898f08d2 0x1de32180090c36 0x1dc2f78d9512a9) (w 0x169c84f80de80ef 0x2c64708ab11daa 0xc44c3800100ee 0x466203bc9671ae6)) (q (w 0x18b2058c9870162 0xadc23e87a70fe6 0x159452d8107056a 0x74247858d0b16) (w 0x18f431d8497007e 0x77c4868101124e 0xccc4aa8ce71316 0x2ac45f98ed50ec6))) (q (q (w 0x23844718c091762 0x142c032401da332 0x57c1be82f103de 0x1af4083847d07e2) (w 0xfc24781890aca 0x2b8c56f875d002a 0x24a448788f31282 0xcfc1938c091762)) (q (w 0x238418c8333067a 0x26641ff8bf1157e 0x2c44c7801d12ae 0x24000807712ce) (w 0x33c46d401d8062 0xc630d8661034e 0x764ca801d00a5 0x1de2258edd088d)))) (q (q (q (w 0x2c609786bf022d 0x186c32a8189015d 0x37e1338794815f 0x231c3dd80af0d9e) (w 0x263c3b188bf14ce 0x7464a80110952 0xa42057c0010012 0x3da07cc4a9172e)) (q (w 0xb0c07c86cf17f6 0x22fc5338011015e 0x2400e80010ec6 0x299c6b980de8023) (w 0x1ea057c763117e 0x2b9407782271782 0x339c4c589270c7a 0x217c3fe88c7143a))) (q (q (w 0x1d8c4608ac30faa 0x35cc3ca83f701aa 0x9cc4408587097a 0x1d8c45f8a670c82) (w 0x263c00880af05ee 0x2400e80b10002 0x3b0449f4011932a 0x2adc32a80710312)) (q (w 0x35cc36784a90c36 0x2efc3b188bf13ea 0x1d8c45f8a671022 0x1b3c07c8d72815f) (w 0x3e40a38ab68163 0x299c058919881ab 0x740578763117e 0x600880010012))))) (q (q (q (q (w 0x1662004c4a91c89 0x44ca40118482 0xc9c49f400192ce 0xcfc0758001015f) (w 0x259c000801d067a 0x11b4556400180a6 0x11142b480b6803b 0x2c63c583a707ba)) (q (w 0xafc1e8848904b1 0x299c0de81b0816f 0x3ae762800081bf 0xafc06cc0d905a1) (w 0x138c251809681df 0x40400a8a09026e 0x40204bc6590ad6 0x6443b68035092a))) (q (q (w 0x19642b58e6f0e96 0x312a07bcc8f0002 0x22fc3f88a6701be 0x1b0424540df9182) (w 0x28fc27184a30e6e 0x40404b80151412 0x404bc6590ad6 0x337c56040f9991e)) (q (w 0xafc2b587890f0a 0x180c8d982d081ff 0x6443b68035214a 0xafc07f874b0e9a) (w 0x263207fc6590ad6 0x26c67581038c1a 0x307c07c80ff01be 0x323c00080f71022)))) (q (q (q (w 0x17bc4c340df81d6 0x3de45f8a672282 0xafc0008e6b191d 0x37c0ab876301ee) (w 0x82206fc99501d6 0xf742b48b6b0cb6 0x377c0ad8c390f16 0x3de30d86ef0d6e)) (q (w 0x307c4aa8a77124d 0x1d8c46087f112ce 0x1a340fd80f71022 0x55c35b86ef0c36) (w 0x4444c340f99d8a 0x1b3c0ad825501ff 0x37c737874b0f2a 0x101484241178002))) (q (q (w 0x394410d411f927e 0x47c11e86cf08f2 0x30e43c583dd05e6 0x299c08b83f70aaa) (w 0x3b140ab8763117e 0x39bc511874f0e9a 0x265400080df0d6e 0x1e2c1a98954822f)) (q (w 0x3fc35b82bf1f9a 0x204445f8a670fe2 0x476288c1183e 0x55c3b18117132a) (w 0x37e00080df1d8a 0x22fc4fa8d3f0e5d 0x37843068fc081ff 0x259c20280fe822f))))))))) (q (q (q (q (q (q (q (q (w 0x55c3a68763127e 0x47628e6f01be 0x39ac767801081ff 0x42da08fc2bf09b2) (w 0x2652097c8bf14ce 0x30dc29f40ff81fe 0x5141ac8598828b 0x3b1415f824109b2)) (q (w 0x34942dc84a6828b 0x1b9c15787d51072 0x51e3f8898d12aa 0x22040a38745022d) (w 0x27d45df8c4b154a 0x18cc46088bf14ce 0x1d8c38d8967064e 0x514762893f02ae))) (q (q (w 0x204406f8001132a 0x2044097411781fe 0x3fc07581570ec6 0x37847e040ff822e) (w 0x299c4fa8881022f 0x407c80fe825f 0x56c61c80b081f3 0x299c3de87950d9e)) (q (w 0x1d2c35b88bf1192 0x10143b180b19cde 0x51649f8ec502ae 0x18e431a8d25045d) (w 0xbfc17e87d50326 0x2efc55288811d7a 0x4be53389f5025e 0x24fa0a3c1571551)))) (q (q (q (w 0x204460f8147025e 0x55c33a871b028a 0x3e408f80ff1d8a 0x26544b3800101be) (w 0x105c56040df80a6 0x3e6737874d057e 0x133407e82c90a5d 0x40cc1d881130c92)) (q (w 0xe9489f8569043e 0x3e43c583db07ba 0xafc0778a3f1c62 0x39bc3a6874b1d8a) (w 0x243404b8c8e81df 0x4444708ab11daa 0xd5c1ca4097930e 0x40207ec74d012e))) (q (q (w 0x38c40d38a3f09fe 0x31c05f85c081ff 0x1b9440e8a6701c6 0x1a8434f8a9d0cee) (w 0x376456288c1117e 0x17bc07f890d0ec6 0xfdc30689870ae2 0x38a428b40bf880e)) (q (w 0x2a72071c65b034e 0xaac07887d50be2 0xef416b8ba50e8e 0x3764712869f0f8a) (w 0xa94071890d22ba 0x2b0c5638a671546 0x1d8c4bc88c1117e 0x102420380bf06ae))))) (q (q (q (q (w 0x183402180fd07ee 0x1dc44c68967124e 0x1d2c76282c306ee 0x2da05fc0ef1cde) (w 0x1b3c32d8e310e96 0x3f2c6b49199121a 0x3b144aa89270752 0x243205bc967017e)) (q (w 0x38e4aa8987155e 0x2fc4aa83ff012d 0x406f8967016e 0x2eac0b68d12812f) (w 0x2b1c3f88ce516c6 0x138446086e50dce 0x18341ff80430ec6 0xbdc4c68955124e))) (q (q (w 0x25c075896706ae 0x37c00080bf016e 0x2de2b485fc812f 0x3e405fc78b07ba) (w 0x4662077c001057e 0x25c4938f291f96 0x259c07780011d8a 0x261c02185fa81df)) (q (w 0x3bc04b89271e52 0x3d6a077c0011d8a 0x10c3b188c7143a 0x25c4c6898b124e) (w 0x3bc0008e6f1d8a 0x3e60cf8c8e81df 0x3ca40218aab2331 0x3bc04b80eb124e)))) (q (q (q (w 0x3941254097932a 0xb640b6803d0b72 0x179c4aa403d8706 0x249c4b380f716d2) (w 0x30e405f40e59d8a 0xb0c05883f70aaa 0x249c02187630d6e 0xf2058c9671d8a)) (q (w 0x33946ca8bab1c1a 0xffc15483a916c6 0x299c3de80b112aa 0x22fc4648ac70fe2) (w 0x39467387631182 0x19d44b389270086 0x404b80df1d8a 0x18a000c053132a))) (q (q (w 0x2432785971fee 0x186c4eb81ad172e 0x1a840b8862a8013 0x46c6fb403d8c1a) (w 0x10cc0038046812f 0x8e42b98e8f087a 0xf6415e87891872 0x11e191875d00b6)) (q (w 0x2c60d985eb06f1 0xabc05fcde71319 0xc9c0f0804712aa 0x24fc4b3889d1d8a) (w 0x2a206fc0010f1e 0x10e475c8f1d0d56 0x11c1228243162a 0x22440f081d720ee)))))) (q (q (q (q (q (w 0x3b1419187a10f3a 0x2a52023c0df0002 0x262c4868c1b1632 0x11e05880468153) (w 0x9e01f802703ad 0xfe4868a63131d 0x1e7419786cf004e 0x259c0808ec50162)) (q (w 0x9e02382cf0002 0x10dc090855f13c9 0x43d090210776 0x9e023802701bf) (w 0x14a023cc7b1435 0x227405f4027804e 0x9c49380430f1e 0x2fa072c001181a))) (q (q (w 0x10c07290770ade 0x46068027124e 0x9c0008161183e 0x262c1538fc8817f) (w 0x39644e898d127e 0x30e473a80070df5 0xa3426985fd027a 0x289c3a689d70a92)) (q (w 0x1e740238fa720ee 0x1e3c42c80e50f42 0x4493804300b6 0x1e3c0724007804e) (w 0x9c00089270086 0x15ac25a4047817e 0x48c2cf800b0c0a 0x3c7421c8f3b13ae)))) (q (q (q (w 0x1e744488b1520ee 0x400380470f42 0x3edc4aa4007817e 0x11e4b3889d19ce) (w 0xb8c61c8e75219d 0x794656800b0c02 0x3743a689d70246 0x1e843ce8f2120ee)) (q (w 0x2fc0038399008e 0x9c493805b0f1e 0x37c02340078002 0x1e3c003895f07f6) (w 0x60008027124e 0x14a003c56b00ad 0xbc05140018002 0x2e2f580010eaa))) (q (q (w 0x1e2c1cf80cb13e1 0x9e00083d3083a 0x3c22017c3e708e9 0x2e3ae80010016) (w 0x11e4c688f91b8d 0x263449381d3208d 0x24340e9895480af 0x262c6b98bbd1a52)) (q (w 0x28e4c78ce7127e 0x2572013c0271945 0x20ec48b40bf8996 0x32e4a489b7135e) (w 0x402033c0670001 0xbe0008c8f005e 0x37600083e708b1 0xd6206fc1d30001))))) (q (q (q (q (w 0x136400885fd0a36 0x2aac02340e5857e 0x55c06fc0df01d7 0x11d2077c98f00ce) (w 0x464781010892 0x379461c802681ef 0x18643a783f50aaa 0x355c49f40278002)) (q (w 0x27d40138c1f11f2 0x3dc0bc8763117e 0x55c07786190e9a 0x492033c00100ce) (w 0x2077c0010b6a 0x1d8c4608ac300ae 0x34b448f40f782ae 0x3dc4aa91030386))) (q (q (w 0x263c3b188bf14ce 0x3be03380ef02ae 0x1c0c2af8a370789 0x50485d861b004e) (w 0x43aa8c8f0202 0x3f601390ba81ef 0x1d5430c80f71f1a 0x19e000806701de)) (q (w 0x22fc50e8a670145 0x2051c763118e 0x78c52940ef982e 0xd6c06e80ef1872) (w 0x376000875d07c6 0x3740ab80df131d 0x16d466a80ea81bb 0x400580bf0196)))) (q (q (q (w 0x3aa005c0dd00ce 0x1d8c4608ac300ae 0x4005898f02ae 0x55c03380a28017) (w 0x2e000800b0eaa 0x243202bcd7b0141 0x159402b4067a2ca 0x15e000834f0abe)) (q (w 0x15442cc847705f5 0x17a40508d7b094a 0x99438780570bfa 0x15e0728001069e) (w 0xbc02b83cf0241 0x53c02690ba80af 0x4080814106a2 0x42ec7a18f08809b))) (q (q (w 0x15c0268001024a 0x52a050c1210016 0x53c2a681cb027e 0x47ca81fd068e) (w 0x3c6c12484648147 0x3c2408e8b070e9a 0x741398ac506ee 0x11b405180672176)) (q (w 0xbdc00084410142 0x2c02b804d01ca 0x14f200ec98f0242 0xd1c0928e890296) (w 0xd2050c0011f2a 0x81c051cdab1e36 0x7546f289d70f0e 0x42ec20c82c302fa))))))) (q (q (q (q (q (q (w 0x37342f58c390142 0x3940008121003a 0x760058057009a 0x35ec3cf87ed0629) (w 0x1abc043801b165a 0x13400e814106a2 0x76005800100ae 0x1d3408080a30241)) (q (w 0x11d43bf860080af 0x15c0a08523191e 0x430c874f038a 0x48478d80fc8143) (w 0x1864050804d0a46 0x2c000801d0eaa 0x88c23d400b932a 0x50a00ec24104ee))) (q (q (w 0x1754168404d84ee 0x23c419c89268143 0x420c8de48147 0x2402f9000817f) (w 0x7440e5400993ae 0x32e30d8b2305d2 0x32c06ecd7b0465 0x2a6054893e8197)) (q (w 0x37e005810d0001 0x242075caf50001 0x3c7414689d70282 0x10a45a790770b3e) (w 0xbc048c7a10f3a 0x400580df01d6 0xbe000800b1676 0x3ac000810d0121)))) (q (q (q (w 0xa9c16040918016 0x1e3c048889d127e 0x434075802f124e 0x459d80010016) (w 0x13c2d040918016 0x3c742a489fb1d72 0x1d743d0879d169e 0x7f42f580b1021a)) (q (w 0x30e411f871508b6 0xf8c0058a53182e 0x402005c0010122 0x244017800b0b6a) (w 0xbe029800b8002 0x13e00086e10241 0x24609c842308bd 0xba058c2b90001))) (q (q (w 0xd9c1ba404f809e 0x13c0008141061e 0x20b4080404f805e 0x9ac09f8ac081bf) (w 0x4842b580570f9e 0x1d3c05f800107a6 0x295a02bc93f1cde 0x2e2c316848f08fa)) (q (w 0x33a45d48893110e 0x2554154898b0c1a 0x7fc0c687d6817f 0x215c5c587a71132) (w 0x1a7c52b8483091e 0x1834316862b08fa 0x2d9a075c2a9097a 0x34ac16d8819013e))))) (q (q (q (q (w 0x5a440488271a4a 0x15dc0758887111e 0x262c15480bf0af2 0x2224493895522ba) (w 0x422081210202 0x13c03380170e36 0x24344c688f100ae 0xf943004057809e)) (q (w 0x40a0893f06a2 0x8144c3405780ae 0x20ec19481211316 0x18344aa88f911e2) (w 0x13c00b81570f1e 0x1c62033c2f7183e 0x3c6c01a808d1e86 0x422c090856b0202))) (q (q (w 0x19c1e98e6f0e9e 0x402780ab131a 0x35b2033c2f70f1e 0x196416f8c39099e) (w 0x40a090a10ad6 0x342470382da813f 0x20e45d4882b103e 0xecc67c8ec8817f)) (q (w 0x18b460a82db0902 0x18345618ac7007a 0x13245b340eb82e6 0x2094446803d0c5a) (w 0x2cc40c805915e6 0x34240c580711a4a 0x3ac401882b1e0e 0x27c00d8979017e)))) (q (q (q (w 0x5cc4aa883b1316 0x13c220860d124e 0x50404c81570e36 0xbdc60f800100ce) (w 0x23201ec057131a 0x5046938563051a 0x207c1e5408d8002 0x183425b8ba90d3e)) (q (w 0x5cc00084410ee2 0x2341c8898d054e 0x39bc3e7874d124e 0x50401e837707a6) (w 0xbdc0ab800100ce 0xf6027890d00ae 0xf601e80b11329 0x39408090a1191d))) (q (q (w 0x14c01e82bf0002 0x405b8f6e807b 0xe3c00040578d6e 0x2368d68c8e80cf) (w 0x19c21f80ab1a4e 0x324230845d20c6 0x15c6e68c390532 0x30e43798a3680af)) (q (w 0x1d2c35b91b7004e 0x15a013c0010c32 0x1d2c35b8427009e 0xc1c30c80270e9a) (w 0x6017803d0002 0x14c0008ec50015 0x24432582468003 0x69c0d4834f1972)))))) (q (q (q (q (q (w 0x1fa005c6590536 0x9e14d834f0122 0x275c0c381ad00f1 0x186c5b4805d02b6) (w 0x9dc1c9402f8dde 0x13e7718120807b 0x37644868c950241 0x44c981031dae)) (q (w 0x14c0808927009e 0x2e0058152809f 0x196410e8a3f0759 0xd5400540578d56) (w 0x55c01383368017 0x9042cd40278086 0x366412c8a0e80bb 0x324c43d84a3035a))) (q (q (w 0x19e377861b0cb2 0x1e6115892b1209 0x1bbc32d848908dd 0x2cc3e78cbc80ff) (w 0xa2204fc1410a62 0xefc202904d0b12 0x24fc0e081cd12ce 0x3764486800b002a)) (q (w 0x323c4c981031dae 0x2e92005c001130e 0x20f401b87df00c2 0x128c2ca87c90232) (w 0x24cc08884c1091e 0x64464983910bde 0x186c4c382f700ce 0x44c987bf0dde)))) (q (q (q (w 0x22cc45885e4806f 0x37bc1278037127e 0x1eec53388710f7e 0x25545618a89158e) (w 0x230446388bf1562 0x24348ae8d031b4e 0x12f44c989270e36 0x2c7c0f440378002)) (q (w 0x2da465c893f12ce 0x2c30d86ef006e 0x26404e8c8f0cb2 0x9c4c98995009e) (w 0x1f42005c001124e 0x259c1d387c5013e 0x30ec45988bb00b2 0x1e46f78af3178a))) (q (q (w 0x24348ae801b127e 0x26344aa807f005e 0x1eec53389f50f7e 0x2a2456382d30006) (w 0x230446388bf1586 0x9c00580570ec6 0x27449389951326 0x14c5fb8001009e)) (q (w 0x9e00089928017 0x172017d1ad0085 0xf3c19b40379102 0x1574105404f82ae) (w 0x3c40b7405981a6 0x28a030c3c7179e 0x14ca017c927005e 0x2a7a033ce6b022a))))) (q (q (q (q (w 0x904008805d1b1e 0x1e9c2338f5280f3 0x4443e2866b018e 0xc40e85ef1266) (w 0x3b9454487bf1086 0x362c12d409f897e 0x42845d289670c86 0x175443f84ef01e2)) (q (w 0xe9c10589c68157 0x2f445e789670d2a 0x40404f80ab16be 0x21c44218ac7130e) (w 0x299c7728a890f7e 0x26344638a1d117e 0x12fc001895505a6 0x24fc4c987631182))) (q (q (w 0x19c3cb409f8002 0x2074499866b0be6 0x44c98a890f7e 0xab449f809f00f2) (w 0xc4aa8839054e 0x23a446082d3131a 0x22fc53388c7143a 0x19e00089930ec6)) (q (w 0x1e62d3831b16f5 0xc5c0ea826f0069 0x1b47358419165a 0x7cc6c7862112ce) (w 0x1e44c385ab1816 0x42c45d893f0586 0x843e2866b10ea 0x19c2b7874700c2)))) (q (q (q (w 0x1efc4aa898d11d2 0x287453389f50f7a 0x2b1c00182d31086 0x231c45f88c91512) (w 0x12f44c987631182 0x259a030c0010ad6 0x1bc60c890d05ba 0x25542ea82a9076a)) (q (w 0x2c4476b88590bfa 0x15ac0178061132a 0x339c4c98927013a 0xbe000800b1316) (w 0x9045e7820b0141 0x38449983c70aba 0x21c01b896680c3 0x19ac45d893f1c42))) (q (q (w 0x25544c688e900c2 0x287453389f50f7e 0x22fc544800305a6 0x264c3b188c1118e) (w 0x484647804f0002 0x1bd201bc98b124e 0x55c19b80a3084a 0x2552021c9270086)) (q (w 0x26540218859072e 0x264c673802f006e 0x2e000800b124e 0xbe35783cf0035) (w 0x2dd2005c00b00a5 0x240418e88fb03ba 0x187475f81d907ee 0x33c0d380310c3e)))))))) (q (q (q (q (q (q (w 0xcdc19c82f90352 0xc6000831902ae 0x13c401d85f30b81 0x9cc4ef88650476) (w 0x1d0c3a2860f1bae 0x93c43f8a030f8a 0x45744ca8def1bb2 0xf1c0e98c0d121a)) (q (w 0x1efc3bb8955131a 0xc16987bb14ce 0x22fc5618a89103a 0x1ea43b188c1118e) (w 0x249c81689670d4e 0xc201bc0011326 0x261c2d18979021a 0x55c051833702a2))) (q (q (w 0x263c8168967006e 0x44c989270016 0x1d8c59d81568063 0x74c4aa80031182) (w 0x339c86c8dd9121a 0x40b435389670062 0x2c4938993131e 0x2b2c60040038002)) (q (w 0x14a005c9df08d2 0x8b443f40038006 0xc6079862b1092 0x186c2b586590251) (w 0x131c64040378dde 0x9f431887270392 0x2fcc4608ac3045a 0xee3b188c70f76)))) (q (q (q (w 0x1f1432088810fa1 0x1f6c2eb803b1bd6 0x3cc45f8a6704e6 0x1d8c4608a890eee) (w 0x45a01dc7a90d4e 0x3422021c40b0236 0x80c1e4840b01ce 0x210442a85db003e)) (q (w 0x46c00587e5101a 0xc43a2860d0c22 0x662027c0f30d4e 0x102c7838de10562) (w 0x280c6f587fb055e 0x27d453388c11586 0x33da030c763117e 0x12b417e83010f22))) (q (q (w 0x21143d687fd09e2 0x183c08d800b0faa 0x2e4439087430e8a 0x1a9c11682291d52) (w 0x2fcc460881d1586 0x299c20889f5118e 0x1ea42eb8763117e 0x184440800a80cf)) (q (w 0x9cc2eb80671406 0x299c20888c717e6 0x2a243bb80f3117e 0x1ea435387631182) (w 0x104c2c182a480c3 0x175c5e840679102 0xf0c1b240798d5a 0x22fc533816b0f8a))))) (q (q (q (q (w 0x3414715409d8ec6 0x182c47488430cd6 0xd9204fca891af2 0x2874460809f0772) (w 0x1d8c45f8a67118e 0x1ddc116862a813f 0x3b45e740a18d66 0x100c01683c31036)) (q (w 0x28e30588e91dca 0x10242268a0100ed 0x23243de80a3021e 0x182c5618a890142) (w 0x287477288c11086 0x1d8c45f8a67118e 0x1bd40ca8f7280ef 0xfd415081428147))) (q (q (w 0x124a055c059073e 0x448d40b18d66 0x2de00086c48167 0x23fa05fc0010d95) (w 0x44a640c78002 0x33e00090d88193 0x4112069c0011109 0x412640e18002)) (q (w 0x39e000853881cb 0xc22075c001207d 0x400240ed8002 0x60008022800b) (w 0x36402c83fd0181 0x287453382848047 0x1f12060c8c7117e 0x1b2077c4d71d4e)))) (q (q (q (w 0x9dc2d0808f1a92 0x9041fe82d51d9e 0x26340608762811f 0x17541a440c1921a) (w 0x2a243e987750cf6 0x3de09c8a7c81e3 0x143a07ec42d1c71 0x38b207fc56b0856)) (q (w 0x9041eb410f8772 0xc04039804a8227 0x348a025c193175a 0xff401a40738bee) (w 0x83c1c640d981b2 0x347a08bc0d9022b 0x103c71541198482 0x47e2af882c823b))) (q (q (w 0xe047a080750b75 0x1d650185d70a1a 0x363200fc01f1b51 0x108203ac0750bb2) (w 0x4a6120838d0226 0x23bc3718bad0401 0xa097c6d10d32 0x3a46274139859e)) (q (w 0x3b5c25d808e81d3 0x23e00183470d2a 0x2845e884ef0eed 0x2304561860b1512) (w 0x12ec735413d8ec6 0xc76b8347011e 0x36ac1638010811f 0x263a0a1c0030482)))))) (q (q (q (w 0x255404f813d011e 0x1d8c46082831086 0x1a544618ed6811f 0x262c0478994828b) (w 0x1dc4be8234811f 0x259c47883af07fe 0x23243de88430506 0x23045618a890142)) (q (w 0x287445f8a6711d2 0x4643058763118e 0x262c0478955013e 0x17e2047c027132a) (w 0x12ec300411b8236 0x51e001814106ba 0x24fc47c82af012d 0x27d47728955013e))) (w 0x231c45f8a1d14ce 0x23e04785870ec6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14832476251),(1,180),(2,1148550409620889753),(3,72846267097938897615003801),(4,594282251772249043400117379253),(5,970660456792886996737064288286),(6,8781713157805590405275),(7,9371630605865165791289),(8,14430027866),(14,5152326321881675615124044643852378),(15,13135541006138928898089),(16,224855228514332),(17,72846451592403430558589018),(19,124),(21,76775644550206613824962616),(22,222656339492894),(23,968383884000944281),(24,13134568223123268386877),(27,72846488553457118199939240),(28,64986920942716722097635481),(29,314474553374970569613229064233),(30,8671010164368066764890),(31,8855193826645819359297),(32,7416460412427028340857),(33,63476924660177488761593153445322743858),(34,604170356437490934879188353175),(35,115461787773131110237593713),(36,83571004416057),(37,65139433663655965381919713784565620761),(38,1058461374240473178),(39,19185079003197362868681021626860383352480859556271645614571566),(40,37783101291033666026692658),(41,120),(42,8523418180336443785369),(43,1085494518219350169),(44,1085496715363180634),(45,2089050),(46,14429634650),(47,8523364137141049516191),(48,21104030033901641366162719680990969896),(49,131957033337000),(50,873797844385079445),(51,14353287334229856444481),(53,8560329699924802691240),(54,968380584794800279),(55,4612231004564197171256),(57,1720444882482847775),(58,534981372446101586093986855365890139340844),(59,314474553374966072611275472936),(60,4612231016110814240824),(61,10846928737761728200743),(62,905329640121639065),(63,8892389116448458743961),(64,70125630542933125896675481),(68,873798943896756375),(69,76775645036644856369725561),(70,1085485170893725817),(71,5152301556732221127716673791254584),(72,869295895434625183),(73,8523359633541422145688),(74,131955422748872),(77,1693471120521756758),(78,21104030033898618645717764439902896172),(79,38388007003775089552875576),(80,1711563579859943469),(81,1148550409084018841),(83,127008023060570),(84,8855491124149441855609),(85,596758131075957461018129875034),(86,4868365159487937339417254643966105),(87,100063678832697),(88,216062424358940),(89,11275305000),(91,16108069098),(95,130307833036972),(96,579406717955999769984410009656),(97,114359746633818),(98,573098979107760356471263454841399593517083),(99,10201563160),(100,12214829110),(101,4766938243493752417796189861486745),(102,87421711769690),(103,17047617766),(104,873787398689087578),(105,864793395250831414),(106,1058472920455127223),(107,873787398823305306),(108,8670960622022782468186),(109,1044962122311016623),(110,69823067010599098609189017),(111,120960642056385),(112,1080990367292055616),(113,64684394294852645307506753),(114,1144046262183723032),(115,1080974972653166701),(116,94905362731610867094708253),(117,16108069021),(118,121509726355547),(119,117279824591123832606392348),(120,1032505465981718391064749686874),(122,72846562340420218361700515),(123,132504641609887),(124,72845676662503204417904761),(126,7932942225992777613471),(127,1148550409621078168),(128,1753240),(129,1917027),(131,7896143322784388907177),(132,1914091971288031279),(134,17114652865),(135,1711436583984914461),(136,1720444882751512638),(137,1058466873141207130),(138,1058467421017694298),(139,8670915573381252603994),(140,118209782161498),(141,520002966816131893137341921394254863024174),(142,1720444882751283231),(143,990905730965446809),(144,1638552),(146,15503630488),(148,1058464122482819162),(149,72846340961481334524813465),(151,60154828649755597062304746042462494764),(152,9372026955617119248447),(156,53),(157,72544072477968894795260057),(158,37783396461468390066323512),(161,968384433756758106),(162,8892267489018124410989),(163,1085496715765817434),(168,1040449723704877209),(169,69822882538654761886228633),(170,120959836307546),(172,7527140876318724554900),(174,206716306726937),(175,1058458625595957434),(177,71939646596761014915940520),(178,968374537346687129),(188,1058472920455176361),(194,918842637423018149),(199,572013781887344681),(206,58337459986447837324140680),(207,8892235967670567379097),(208,927847638392807574),(209,8560329679583434801315),(210,950360688592978072),(212,8523413686083470680233),(213,9408879919618994905257),(218,1085473624746606745),(219,1053911040402358328),(221,35727079606666592988227140770675753111),(224,1085494517682479240),(226,869295345343258793),(229,130303403532450),(231,1058449279075770522),(233,12953542825),(236,7158160952250988773529),(237,131953275003048),(239,25234505910),(243,227054654545955),(245,140203236221103),(247,497709931021236400291103146120),(248,828762947421675656),(251,596756922740469688293190418585),(265,968380583385440407),(272,8892389092256921264297),(274,1044962122311262374),(281,69823066997088299727077529),(283,596753899651044774345991241788),(288,14430134362),(299,14765531289),(300,14161297498),(303,64986920969748765557915801),(304,129206375243866),(305,9408924972109620912303),(307,100064081485887),(308,1071984270166909123),(310,42207694957195735695284647328931528874),(316,4612194981814492168239),(317,1486240109874995269),(321,69827377897575),(325,8560329682882506670243),(331,72846340749793457857699976),(335,113813212455002),(336,129206509461594),(337,1044962122311262411),(344,107605835413450544845873187),(345,14832738394),(348,17114734785),(354,14832345178),(355,64987179291726390381420702),(357,9371765736944067092537),(360,120960373178458),(362,120960373571674),(368,990907380299677786),(373,846777897163456660),(378,131957099847791),(385,36574175493950781434495032),(389,1085482422114902197),(390,574474002033395903086309400759),(392,69823399110542519138967730),(399,1040456320774742169),(400,16108044397),(402,105565331324985),(408,9003051557695778152601),(413,54709723211336026663592027),(431,1085473625753428121),(433,869297544702107801),(436,111225787599522201812344873),(437,864783497633407033),(438,118211594485919),(440,132505916792992),(441,8781708643209840279722),(445,132505916776608),(447,72241878047169870420320392),(454,14832468058),(456,14362042451),(461,107605245117662175701565479),(464,968389381626019999),(465,1765453939245310007),(470,8781695141207319666846),(475,1711436585461309485),(495,112163139592373),(496,7933005281335363149977),(500,55012323461490873907814459),(501,594282554151300413798007259296),(503,1612350796187099174),(505,131406405165216),(508,140203773485214),(509,17114652855),(510,1058466872805679194),(512,162182394560530),(513,8458710699116307488826641302667292),(518,8892402629995650359469),(520,1720444884227645487),(538,1062978720179544154),(542,846779546430947482),(545,120957151952986),(550,13909408017268712341533),(552,881445951772531728233001189404),(564,1765480880501809182),(566,1080992568865448047),(568,589330793994208438342028583065),(569,1144028117692047542),(579,4612172442925231693850),(580,1071984270166532259),(584,1071986469458436186),(592,8855473075662380572712),(597,8707921672961913077850),(598,1324112719359836199),(601,72846340961487381234901150),(604,13578415989046484197455),(605,72846451596897684135780442),(618,855784546662342809),(621,7527113854721564467354),(631,418884248469479468),(638,9408924972109151076520),(651,72846340961487382174425246),(652,72542264354737060808425526),(669,15503909059),(672,7158066371160383324296),(677,869299194237984938),(686,132507057873052),(698,8671010164367865340073),(702,118210788868246),(737,7890649650996839106739445000568862),(740,14093884479500391555131),(778,100067035119783),(801,1720444882482896927),(821,69293758047160790948467864244087668764),(822,60153611234756722313895573175625154594),(824,71335294173754012357468323),(832,13355951675504417628234),(978,8855301948775836131449),(980,563016481458847800),(985,220457182003228),(987,4612194985665668808784),(989,3481897),(990,3547457),(994,213310356422684),(996,217708402933788),(998,222656205258780),(999,8892199941622730186912),(1000,213860246470686),(1001,3416427),(1005,13909417057456738754619),(1015,3383643),(1016,3416379),(1018,3219749),(1019,3252517),(1020,1085496718383702214),(1022,3252519),(1027,1711436584052072507),(1044,107605171330660042675683368),(1051,3383611),(1057,229256563843149),(1060,195719647174733),(1065,8855491066420986871864),(1068,17114734779),(1074,3187019),(1083,563006582632587305),(1087,418884248469340188),(1088,1720444882751332383),(1089,1071985919098699949),(1099,1697926884614660158),(1104,3481963),(1107,33854018603831621241389086),(1140,14094924830806597451855),(1148,139650460467263),(1157,8892249483967611732149),(1199,17114292407),(1214,115464222261397151128420383),(1215,846779546229661850),(1218,7708226811039650114531746854215721),(1259,14430134434),(1260,544989436484976690),(1263,215509513912350),(1267,127008023134409),(1274,3383607),(1277,13960224921),(1278,8154307658476785270941),(1281,216059135492124),(1284,1085478024403820697),(1290,544994935116955704),(1293,140203705983135),(1294,3481959),(1303,37782916652443498103365680),(1308,8560329705973794463902),(1309,1630371791967707210),(1311,132507192058014),(1323,1085478024404041864),(1331,3383679),(1333,8892393620047616549039),(1341,8892199941622528811161),(1343,869299193969549462),(1345,1148524020402397338),(1348,3416445),(1352,819750800968704165),(1360,1603350194404778020),(1362,210015244378174),(1368,3449209),(1377,3416421),(1387,113262516822174),(1402,17114685633),(1405,1040445327000658083),(1408,1711436585461358651),(1414,1720444882952658999),(1416,17114734827),(1419,1071985919501590726),(1421,27918278712),(1425,11476992165),(1427,7748648061243099940566988172492855),(1430,118211393167510),(1437,17114341559),(1440,17114472655),(1444,14832672962),(1446,130307833176236),(1452,38388006954229444257472567),(1471,7121289989799294664864),(1474,11437274092115052650518),(1479,195720318378020),(1480,544994935116857380),(1488,13577312605488510672937),(1491,905323042246467737),(1496,3449191),(1498,3449143),(1500,8523251547150365376687),(1511,563016480049299512),(1512,563016481123303480),(1515,855787295844245658),(1529,3481969),(1539,114856808165338543607906412),(1540,3449189),(1542,17114685671),(1543,13577312604387119996969),(1549,15705358435),(1556,114852565035841494197010497),(1566,1076488965346123938),(1572,1720444882952609847),(1578,13135541006139197554724),(1585,16107151469),(1591,8892199941072571670681),(1598,7121289988698977624212),(1600,881445951957044213214049804316),(1603,1711499815500619836),(1607,14362935417),(1608,195720318378052),(1624,3252549),(1625,22971951976621062603735068),(1631,1040449725516857497),(1634,7464694291124310845380987174928431),(1636,8523364145387386757278),(1641,13135135722857952739382),(1642,819747501359702073),(1651,1884259),(1675,7932955736791659724953),(1683,968389382431424665),(1691,9039976582587138564269),(1696,14020606465495427686492),(1701,1711473419906547771),(1702,1040449724778659998),(1724,208915598368813),(1725,113262651236535),(1728,1711473419906588731),(1738,1720444882952659003),(1752,10920972421984172711944),(1754,1720444884227678255),(1771,26106159122),(1776,115463853326510728799469615),(1781,22971952030670855738851356),(1787,115457101651563058035015710),(1809,140203705983159),(1818,117658147291287),(1819,208915598417965),(1840,13020602547),(1844,1085494518957334697),(1845,16175038665),(1857,112162871140533),(1859,208922913775708),(1860,107212853936277),(1872,10403119253),(1885,1711436585125814331),(1889,14499703843022526840860),(1893,572023680512041015),(1899,15704498285),(1906,1720571878760570927),(1915,93694961005834405559975955),(1922,968374537346662553),(1933,134704604504265),(1937,140203504623791),(1943,195720318345284),(1945,102265051635863),(1946,1080966173539803194),(1958,8634112159975696826495),(1959,4686036004055584088123),(1966,70126220762172394527023240),(1971,11437553315291882373142),(1984,4612231013360290193464),(1988,1085498367919579337),(1990,134705678311631),(2005,131955221397664),(2010,4685796232327844858647966997840024),(2015,132507192090782),(2016,945824577541351404649922805790),(2029,1693459025222631545),(2032,8670771448846790983843),(2033,72846562344937562890952873),(2046,22971509232241996432949276),(2048,131407411994782),(2094,56221839833642485253595272),(2097,1062978719843868847),(2102,8523323606392395554974),(2106,15975173135896869732384),(2127,206716306726967),(2132,7121258451955640090760),(2142,14094393464882962882622),(2145,14094393464882962882654),(2152,8781713157804248031390),(2162,106663500767381),(2163,8855301946572114747451),(2174,8597223188074167853206),(2175,8486367067297953923135),(2179,13577366650333441122352),(2180,864791195288543289),(2181,1693459025222762617),(2184,92367097438265),(2200,111225344855154132972478505),(2203,8486367065098930667583),(2213,968387181864665239),(2224,100063678767145),(2235,100066833260583),(2252,1720480623255085166),(2257,13422764057),(2259,8855473066866287550488),(2269,869299193969549478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2439571 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x25e6f08aa50235 0x23e4ca808f1315 0x299c4fa80971891 0x9a04bc40b055e) (w 0x12ec06f408f811e 0x4f476b83470616 0x1d8c4608843013e 0x23c141898f0006)) (q (w 0x37e4c5899512aa 0x24f208dc0971281 0x24fa09ec8eb0b52 0x19ac1dc877901d2) (w 0x23a44aa811b00e6 0x1fc450e8a670142 0x231c45f8ac31512 0x23c30587631182))) (q (q (w 0x255206fc98b01be 0x26544c580df013e 0x25f46fb40df804e 0x3a64b483af07fe) (w 0x259c08dc3ff0899 0x27c07480730806 0x1ef40508ee512aa 0x2b0c5448a1d14ce)) (q (w 0x230446388bf1192 0x37c047860b0ec6 0x444358887e80e7 0x2a245338d791d76) (w 0x1bc46088bf0236 0x43fc4cc809f8ec6 0x23c039895912da 0x1ce013899501be)))) (q (q (q (w 0xbe00183e1005d 0x35ea047c7db1291 0x4fc162890b06e2 0x960018347004a) (w 0x37e00181412151 0x2552074c2b900e5 0x3a45448ed71a96 0x3a658d80731622)) (q (w 0x9a07fc0ff0241 0x46e4c780e981d2 0x262c4c685530605 0xc8474385d50bfa) (w 0x1d8c4608a8915ea 0x1ce07480730236 0x259c4aa8b01131d 0x1cc3b188c11512))) (q (q (w 0x2d047d5407381d2 0x9a074c14113f6 0xc7c0fb407380e6 0xc09280030576) (w 0x104092411b80e6 0xc039811b0297 0x128c3fc81b68237 0x2d42ff80650baa)) (q (w 0x12cc14581370106 0x15ac32c831f0696 0x2d600180730576 0x38e4b380e31329) (w 0xc03980b50249 0x25542e48986816b 0xd20a6c967132a 0x15020a7ca3f1fc6))))) (q (q (q (q (w 0x704251814f00ca 0xd8400a8a091eba 0x53e001856b0cb2 0x55e0018073024a) (w 0x1cc2ae8ba70249 0x2fa0adc00302ae 0x5414b84e30a56 0x2fe001856b06c2)) (q (w 0x19640ab815b024a 0x25520abc00300e6 0x28fc39d8275145e 0x259c49f85ff026e) (w 0x1754037413780e6 0x3b5c4b3813712aa 0xdc05a856b0cb2 0x494039811b02ae))) (q (q (w 0x2652037c00300e6 0x4de4b389551e9e 0x2ac45c2858f0135 0x4dc75d88d5176a) (w 0x1a544b3893f12aa 0x55c039806f00ae 0x2552037c11b016a 0x49204dc9671f02)) (q (w 0x1be001807300de 0x10e40918b4d0c01 0x1cfc0d587a3047e 0x1bdc27e82631f12) (w 0x15ac08d806f1622 0x1be00180730cb2 0x263c4ca87db12a9 0x1bc3b18435016b)))) (q (q (q (w 0x175408f411b80e6 0xaec06e8ed717a2 0xc020807306ba 0x2d605a8762823f) (w 0xaec06e811b023d 0xc039804106ba 0x96402680888237 0xc4471a81ad006a)) (q (w 0x35ec0d091bb1772 0xc1a382bb086a 0x9640bd81a4809b 0x9840ac40898006) (w 0xb4416a8ea1019a 0x226001835b0112 0x1cc4aa8b27011d 0x265445f89f514ce))) (q (q (w 0x1cc08d8124811f 0x1044027411b8006 0xa843a682d4809f 0xaec06580dd05da) (w 0x682065c003068e 0x3a2416a90e50542 0x24c0e5825905d6 0x1ddc1d380cb014e)) (q (w 0x2f4446085d51512 0x1a541a381a90ec6 0x46c07580730c36 0x1cc0a5800300de) (w 0x46c03780b70006 0x1cc086806f016a 0x29e05380728127 0xc4c2ea81ad0885)))))) (q (q (q (q (q (w 0x2a2404181271a82 0x1d8c83188c10876 0x1bc049834b0466 0x1cc21a861b0576) (w 0x4c404f40838006 0x24c4e18971133a 0x20c092409f80de 0x20e00180730d2a)) (q (w 0x27e037809f12b9 0x20c05bc0930135 0x25541d788528107 0x1bc049808312ce) (w 0x299c06a814c8107 0x24c0398763117e 0x4ec09240cb8106 0x32c04580e30006))) (q (q (w 0x1bc04980730106 0x29c04787628107 0x186c041806f0952 0x1a9c04f408380e6) (w 0x26a041c083016e 0x24c041808b9dae 0xe0a041c07307f6 0x439c4a481fb055e)) (q (w 0x3cd43b986a70d1a 0x20c3d2408f8d2a 0x372037c09300de 0xd1c15d804d086a) (w 0x942ae404d8006 0xabc0214025809a 0x299c38d813d0087 0x26543b188bf13ea)))) (q (q (q (w 0x18cc012814712aa 0x1bc039805b0cea 0x12241d08d4c804b 0x90458b82691cd2) (w 0x323c32d86ef0c36 0x342041c07300de 0x24e24880cd21a2 0x34dc10680d70069)) (q (w 0x24e24880930052 0xc03981190249 0x27e02189768137 0x17543bc83e901a6) (w 0x1d5c4aa809305a2 0x1a3424882611cc2 0x19d431984350d16 0x2a2402d80730c36))) (q (q (w 0x22fc4fa8a671182 0x27a053c0030ec6 0xb4405e8955090e 0x15743bb82c501a6) (w 0x90404d80a70d2a 0x1c6c02d86750c66 0x22fc4fa8a670dde 0x20c3b188c11512)) (q (w 0x1bc6478073004a 0x740af848c804b 0x19c4032401d80b6 0xf7c0148159052a) (w 0x24c1f540658006 0x50416881130e0a 0x39843ab84351a4e 0x20e00182410c36))))) (q (q (q (q (w 0x44c80080930d19 0x10d4041808905a2 0x90430d8e610eae 0x43f40fc40898006) (w 0x19c487280191f6a 0x564032829502fe 0xe9c15982c5071a 0x7404485d50ef2)) (q (w 0x2304544861b06b6 0x904012806f0ec6 0x37a00cc00300e6 0xc1ae814120ba) (w 0xc00d8073024a 0x146404b802a803b 0x255400e82d10baa 0x1d8c45f804d0032))) (q (q (w 0x161c02d802500de 0x56200cc24100e6 0x2b416881131d42 0x1ddc1d380eb0482) (w 0xc34a87750baa 0x7479981a08057 0x175401583fd05a2 0x6434a80eb0eea)) (q (w 0x230454480730482 0xc012806f0ec6 0x7602189488033 0x660378019191d) (w 0x90416a80950bf9 0x646a08c8f0baa 0x1bc3b188c11512 0x2bec8684019804a)))) (q (q (q (w 0x1a2c346821900be 0xc2c2068a6b0c36 0xc03986ef068e 0x2554021893e804b) (w 0x27d40398633132a 0xae3b188bf14ce 0x1c6c58880250cea 0x108c3998516804b)) (q (w 0xd1c09f890b16fe 0xf7c2ae80730c36 0xac00180250d72 0x96588871b0cea) (w 0x94015c06f191d 0x270c00e895c804b 0x265200ec0730c66 0x6433a801d0fb6))) (q (q (w 0x1d8c45f89f514ce 0x15d44aa8c0d003b 0x9a2021c073004a 0x29fc188806d0e06) (w 0xd1c1458009061a 0x2552004c0030c36 0x18c0358009003a 0x1cc012806f0086)) (q (w 0xac0398c0d0006 0x150c12888a68013 0x46641ff8d95088a 0x7608e89670ee6) (w 0x18cc00e880712cd 0x299c38d867500e6 0x352c46487bd117e 0x1d8c4608a8912aa))))))) (q (q (q (q (q (q (w 0x2c444ca80190012 0x7405a8018803b 0x301c1fd808e8033 0x963808d410c36) (w 0x640128d8112a9 0x1d8c4608a890fe2 0x260398009003a 0x90432d812b0241)) (q (w 0x6dc2ea82568033 0xc0048073024a 0x482004c0090116 0x24013401d81d2) (w 0x9609280028013 0xae001914b0341 0x48400181bb1659 0xbc04881c50056))) (q (q (w 0xa6c00483190576 0xd7c53d402b8006 0xcb447840438006 0xac021805f927e) (w 0x482015c0090632 0x2402021c02f0286 0x27f2036c91d0682 0x14a41ef80ed030a)) (q (w 0xb1c52b8e6b0002 0xc017801701ee 0xbc02180018242 0x5e01580090632) (w 0xf7c1fb823706f5 0xa4c230845f074e 0x6c05c8085036a 0x335416580410282)))) (q (q (q (w 0x2418c802b002e 0xae08080178006 0x9c01580170119 0x3e0078976802f) (w 0x24015c04912cd 0x10e001801702ca 0x10c080800301f2 0x1260b28c8e8087)) (q (w 0x10c037d11112cd 0x202021c0170012 0x1ce0018a090cce 0x24040c0af12cd) (w 0x31a00bc0170086 0x334a021c0b30682 0x23546048bb51ece 0xcac06440899d0e))) (q (q (w 0x157405f408b8166 0xc32d8ba7029e 0x3ec63e8038811b 0x39840418065020a) (w 0xf7c24680ad007a 0xbc64740398006 0x33a01ec00300fa 0xf40924065802e)) (q (w 0x44a01ec00300ca 0xc03e80390566 0x1dd40878ec28073 0xdcc2cd40839af2) (w 0xc141c5807103f6 0x2ed406288370736 0x20c46a88cf1812 0x474234802d0ffe))))) (q (q (q (q (w 0xabc35386cf0072 0x24fc3cb8795154a 0x161c31981b911f2 0x263c01e89551b6a) (w 0x11c0328179002e 0xb600b898f007a 0x1c7c39386dd1965 0xee42eb8451098a)) (q (w 0x25e435387750eee 0x31f201ec139076e 0xe9c0bd819d014a 0x12c464380350426) (w 0x17401c836d095e 0x2fcc01e82410022 0x237c4718c091512 0x25544c7802d11c2))) (q (q (w 0x6e422080090632 0xc00b807d00ca 0x1f46478027132a 0xc03281250006) (w 0x469c1a084a08023 0x1a54026402d8086 0x17fc2ea8e870eea 0x277c05880828073)) (q (w 0xf60878db5023a 0x32c439381bf18a9 0x1dd42eb87c91902 0x30245f9890d0d4e) (w 0x43c01e88e111c6 0x50400883b70072 0x255400b898f0a62 0xbc647855f097a)))) (q (q (q (w 0x2418c82bb01ba 0x220a01cc00300ca 0x2e3a01ec7030542 0x263417a9107037e) (w 0xe3401e890d0d4e 0x323c2af898f0bfe 0x17bc03a8110807b 0x36d44c386a7003e)) (q (w 0x20cc42b83430722 0xf408e87d113be 0x2fcc53387ef1b6a 0x235446b88cf1812) (w 0x263c4aa84bd0072 0x26400b8441191e 0xbdc00880550282 0xaec06e8531005e))) (q (q (w 0x4e403280090632 0x7e4ca80270006 0x2245ac84c51279 0x39c2ea83a70f6e) (w 0x1b3c80083f305da 0x58c54881890c2a 0x12c411282a31f1a 0xc031806b0066)) (q (w 0x68c1728456805f 0xc01a8a3901b6 0xcc017898e8067 0x2ec12f8071010a) (w 0x504035853b01be 0x255418c806500aa 0x6c004808b0596 0x4400f804100c6)))))) (q (q (q (q (q (w 0x1046478003002e 0xb200fc003003e 0x2400f806d024a 0x460018011002e) (w 0x7e159829f02a9 0x23c2017d1611219 0x323a019c90d0682 0x5c03281510276)) (q (w 0x2400880810022 0x38419f80e48073 0xe400b8125001e 0x1bc00180090022) (w 0x2cec007c0090022 0x5e051800e8023 0x1f400b801d001d 0x24008805f0006))) (q (q (w 0x2459d802e8023 0x3f82008c011001e 0x18fc0c481d903de 0x157c083848f093e) (w 0x59415d8f23006a 0x5e001801503e2 0x1a0403d84ed0801 0x11f400b898d07de)) (q (w 0x3cbc13c82b702ce 0x144353860b1542 0x6e4004831903ce 0x263c02d839105ee) (w 0x3c0d5898b000a 0x25540088967075e 0x2ec4450800302ca 0x235446b88cf1812)))) (q (q (q (w 0x259c4c789551602 0x9c00780050022 0x2040018165191e 0x2403780090022) (w 0x24008802b0022 0xf3415e80aa800b 0x12004c0030482 0x102007c00318de)) (q (w 0x46001800506c6 0x37c3e780850369 0x141e68c8f0282 0x3c008801b0006) (w 0x460e98004801f 0x27d43bb8139009d 0x2a243f88bf314ce 0x230446388bf1586))) (q (q (w 0x24fc3b187a90d4e 0x11044ca802f131e 0x3c008800506c6 0xbc01d40178006) (w 0x7609c890d132a 0x141b18017131e 0x5e001800f0022 0x115c03481350675)) (q (w 0x152c59181db05d6 0xf3402d8a83083e 0x9a015c00306ba 0x3c008802b002e) (w 0x1ae4255400f800a 0x85c0e786231d06 0x3e200bc00300b2 0x1a015c0030232))))) (q (q (q (q (w 0x2340948059003e 0x5414b8ba70052 0x1e001866706c2 0x11f400780811429) (w 0x199c00a856b09c6 0x1c76b808d1836 0x136a003c02b000a 0x96417080d904c2)) (q (w 0x16400b838d003f 0xbe00182bd0442 0x1d8c36f80f11181 0x904040898b131a) (w 0x3b5c0078c1b191e 0x323a017c005005e 0x40c01840198032 0x265400c802e8063))) (q (q (w 0x1e013802b000e 0x2324096827520e9 0x1d8c2ff84050e76 0x2044b3893f06fe) (w 0x2340cf800f00e6 0xa42b584e30a56 0xd8400a8297174e 0x11ac5a480030cce)) (q (w 0x15ac00a84e31412 0xa00ac9950cce 0x1dc4c540198092 0x176403380ee8053) (w 0xa403f8e87131a 0x22fc5448a671c6e 0x2044b387631182 0x6e438d800f191e)))) (q (q (q (w 0x1c00a89950032 0x10b426a4007804e 0x1b9c33640158966 0x2c34765827b0562) (w 0x37ac4348813080a 0x212405080210f9a 0x3cc00283771922 0x6609c860d0eea)) (q (w 0x5632c831f0029 0x8a010c3c30805 0x1dda011c01704b2 0x8c76b80298062) (w 0x10f2015c0050baa 0x164011802f822a 0xac3bc8e87074e 0x1d8c4608ac31512))) (q (q (w 0xa011c003000a 0x1bc0114015802a 0x7a011c007001e 0x3d3400fc059002e) (w 0xae00182bd0baa 0x25fc21e8259022d 0x3a1c1d38059002e 0x2304544802b0ef2)) (q (w 0x442400282bd0ec6 0x644c640178006 0x1dcc13a873b0aba 0x30c09684470896) (w 0x1ef43ca86cf0bfe 0x2a243e98a6713ea 0x230445f88c91586 0x259c202856b0ec6)))))))) (q (q (q (q (q (q (w 0x3b5a00cc5d5001e 0x645e88695006e 0x442400b8659127e 0x1c0118995001e) (w 0xc15e801e802f 0xe9c02c802f0033 0x63c04e401f9d0e 0x2434037898b10ee)) (q (w 0x100a015c9670bae 0x2874533802f9102 0x230446388bf0462 0x1d8c5e88bcf0786) (w 0xac03789671316 0x544ca8031801e 0x5600b8007000a 0x3f040098db10f29))) (q (q (w 0x100c3e091371226 0x259c44083c30162 0x44245e782310132 0x299c76b8675001e) (w 0x22fc5e887bb143a 0x1d8c01588c1118e 0x225a009c00f2212 0x24fc4c38763080a)) (q (w 0x4c02b910912ce 0x265400784bd0e36 0x4e0038017002a 0x21c0d68cc90af9) (w 0xd2c64781f11e0a 0x265400d80310006 0x5600980070046 0x6476b8a890051)))) (q (q (q (w 0x230456180050baa 0x5e00791090ec6 0x1400b801f179d 0x44243b188c11512) (w 0x170a00bc003001e 0x2c343f587950266 0x22043d987c5080a 0x259c2eb893f1c6e)) (q (w 0x6600780990bb2 0x259c4c588810041 0x11c4647401b801e 0x1bbc0068bd708e6) (w 0x1a54118801b0c36 0x2f3c5e88e87074e 0x2a2400280170032 0x299c4638a1d1182))) (q (q (w 0x1d8c46487bd117e 0x1c00980152212 0x9c4ca8003001e 0x361338966800f) (w 0x1c009c8590009 0x561b08002800f 0xa00bc34b0005 0xb9c001401986b6)) (q (w 0x7e0bd80028037 0xa010c17f0005 0xf540014023879a 0xc615e80028053) (w 0x5da01bc2eb0005 0xbb400140398272 0x1067828002807b 0xa021c1391bd5))))) (q (q (q (q (w 0x4e47fe404798fa 0x11602280028093 0xa026c43d0005 0x152c001404f9506) (w 0x14609c80608007 0x2f4201dc1390075 0x33a02ac00f2212 0x9b202bc00700b6)) (q (w 0x84400d801f00c6 0x21401a821320da 0x1743a58f8d095e 0x15c4f383310b32) (w 0xc402d81190482 0x6e003800f000a 0x2b5c2cf84b1019d 0x345c04380fd085e))) (q (q (w 0x1401880170082 0x1c6314017800e 0x1241d182b08083 0x27d405084b91406) (w 0x2b0c5448bf3143a 0x230446388bf1722 0x77c673898b064e 0x17644b3898f127e)) (q (w 0x176003800f0bae 0x1dd446a8ab103bd 0x3c0dc805f80ba 0x18602080170036) (w 0x12e40e384c71851 0x2874607862922ee 0x2b0c5448bf30f76 0x263c673898b0502)))) (q (q (q (w 0x259c02e88c1118e 0x18488480550ec6 0x6c00780070082 0x7c01e4061802e) (w 0xe9c65f874d13ae 0x2654544877703d6 0xc9c84f80511182 0x140188967127e)) (q (w 0x6e40208633002e 0x184007898f002a 0xeb200fc01b000e 0x12f465f8a1b00c6) (w 0x14dc61481eb0d9e 0x2a245f98c0f1742 0x231c4c7801d121a 0x44243b189671182))) (q (q (w 0x5c0308041003e 0x3c00380050036 0x6e003898e802f 0x257c00ec007019d) (w 0x17c02b401f800a 0x10400781b9003e 0xf62d18c80803f 0x2b0c5f987270dae)) (q (w 0xa0401f89871316 0x17644b388c1118e 0x154885805d0bae 0x15c00d801d12be) (w 0x5c0078007000a 0x323a003c01f0082 0x5400b800f02a6 0xe43184007800e)))))) (q (q (q (q (q (w 0x13bc23485150fea 0x1ddc71b87950c86 0x2a2453389f50562 0x2f4446088bf1586) (w 0x24fc0068327213e 0x3c4b38987132a 0x1c0dc805b002e 0x13ba006c01b0082)) (q (w 0x2fcc3bb8e3706d2 0x2f4446088c71512 0x259c037890d0ec6 0x1a9c00d800d001e) (w 0x5c4c3400d8036 0x1bc01d890c802b 0x3400d800f000e 0x1e002895f132a))) (q (q (w 0x33146eb84ad1ded 0x2b0c193882913b2 0x22fc4fa88c717e6 0x230454487770782) (w 0x14dc01e401da13e 0xe4400e8ba1181e 0x231c5f98ac3002e 0x1f243fe87f70f8a)) (q (w 0x230454487770782 0x176400d8079213e 0x1c49f832717a2 0x3c020801512ce) (w 0x1da003c027001a 0x854001400d867e 0x344c5400f8836 0x1c4788967132a)))) (q (q (q (w 0x33c00881b90e36 0x2bd461e879c801b 0xc02380370042 0x64027841f1d42) (w 0xe00280070046 0x12c1fc8e23127d 0x1243e881490216 0x28425c87c51406)) (q (w 0x2fcc50e810913ea 0x22fc2ec8ac31512 0x1ea45c888c1118e 0x262c0ae833f00f2) (w 0x23c44c78c6319ce 0x6e4003800512ce 0x340018b1100b6 0xc00380fe8023))) (q (q (w 0x204c0974015801a 0x263449f83c10f9a 0x1f4c50e898f1316 0x230446389670bae) (w 0x214c7ed8bd101e6 0x3b5c4af8325002a 0x3402d80030022 0xe003800506ee)) (q (w 0x17544788e6b2345 0x1c090400d800e 0x2cb422a80448023 0x51430280f51e36) (w 0x3dc2b58fbf006a 0x230454487750022 0x3400780070062 0x3352006c0050006))))) (q (q (q (q (w 0x1c3b183190002 0x140048003001a 0xa4107804c8003 0x2600280590252) (w 0x2652006c02b1329 0x259c1e1898b005e 0x22fc53388c7143a 0x2f4411887631182)) (q (w 0x1c1b5800d179e 0x4004800d8006 0x606780070202 0x2f441b5814319a9) (w 0x4840808e6b0baa 0x3044c54009800e 0x141bb8033132a 0xc004400f800e))) (q (q (w 0x26b2004c0011dae 0x3a008c02f00ce 0x4001800d0882 0xb403640098012) (w 0x44c44de400d800e 0x3e48e89b51386 0x101c51d800b136d 0x42f4008827b0812)) (q (w 0x2194007846d2186 0x212450180430f8a 0x287453380a10c52 0x2b0c54487d317e6) (w 0x3cc46088c7117e 0x344298bd10ec6 0x476b8c1b0012 0x6001800506ee)))) (q (q (w 0x16a44c240098026 0x23c44c5890d0972 0x28746318967131e 0x23044638a8917e6) (w 0x1c57a836b0ec6 0x2e00480010006 0x44af80090151 0x94001800b000a)) (w 0x298027000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h42 h44 h50 h52 h58 h59 h61 h64 h106 h111 h112 h114 h123 h125 h128
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have good : Claims4 f s2439571 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3508,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1025 u5 5),Z1539,(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128)⟩,⟨⟨Z504,Z3749,Z504,Z504⟩,Z1181,(R u50 Z1705 50),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z674 70),Z4031,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1346 u59 59),Z1892,Z2843⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4109,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1440,(R u121 Z2107 121),Z3203⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3564,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1063 6),Z1565,(R u121 Z2531 121)⟩,⟨⟨(R u44 Z543 44),Z3806,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1213 u72 72),Z1774,(R u50 Z2760 50)⟩,⟨⟨(R u71 Z717 71),Z4049,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1379,(R u70 Z1941 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z928,Z4130,Z928,Z928⟩,(R Z1478 u125 125),(R (R Z2222 u111 111) u123 123),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3599,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1100 70),Z1587,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z590,Z3859,Z590,Z590⟩,(R u121 Z1252 121),Z1803,Z2793⟩,⟨⟨(R u112 Z784 112),Z4067,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1395,(R u7 Z1977 7),(R Z2911 u128 128)⟩,⟨⟨(R Z973 u52 52),Z4163,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1496,(R Z2302 u61 61),Z3352⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3651,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u71 Z1142 71),(R Z1639 u128 128),Z2683⟩,⟨⟨Z633,Z3883,Z633,Z633⟩,Z1303,(R Z1850 u108 108),Z2818⟩,⟨⟨(R u65 Z832 65),Z4088,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1415,Z2043,Z3052⟩,⟨Z990,Z1519,(R u112 Z2358 112),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3515,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,Z1544,Z2488⟩,⟨⟨Z512,Z3776,Z512,Z512⟩,Z1190,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2745⟩,⟨⟨Z682,Z4035,Z682,Z682⟩,Z1353,(R Z1903 u69 69),Z2847⟩,⟨⟨Z898,(R (R Z4114 u42 42) u106 106),Z898,Z898⟩,(R Z1453 u61 61),(R u44 Z2171 44),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3572,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1071 6),Z1570,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z558,Z3825,Z558,Z558⟩,(R u57 Z1223 57),Z1780,(R u50 Z2765 50)⟩,⟨⟨(R u71 Z729 71),Z4053,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1383,(R u70 Z1949 70),Z2886⟩,⟨⟨Z935,Z4137,Z935,Z935⟩,Z1482,(R u44 Z2243 44),Z3318⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3611,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1110,(R Z1611 u64 64),Z2630⟩,⟨⟨(R Z602 u5 5),Z3864,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1260 121),(R u44 Z1814 44),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z800 1),Z4073,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1403,(R u71 Z1994 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z977 u52 52),Z4167,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1502,Z2320,Z3375⟩⟩,⟨⟨⟨Z459,Z3670,Z459,Z459⟩,(R u71 Z1150 71),(R u1 Z1655 1),Z2693⟩,⟨⟨(R u6 Z642 6),Z4016,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1315,Z1860,Z2823⟩,⟨⟨Z847,Z4092,Z847,Z847⟩,Z1419,(R u112 Z2051 112),(R (R Z3100 u123 123) u128 128)⟩,⟨Z994,Z1525,(R u112 Z2369 112),Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3522,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1041,Z1552,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R Z521 u67 67),Z3784,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1196,Z1749,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z695 7),Z4039,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1371 u123 123),(R u6 Z1918 6),Z2854⟩,⟨⟨Z907,(R (R Z4120 u42 42) u106 106),Z907,Z907⟩,Z1459,Z2181,Z3231⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3579,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),Z1575,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z574,Z3829,Z574,Z574⟩,(R u57 Z1231 57),Z1789,(R u50 Z2770 50)⟩,⟨⟨Z751,Z4059,Z751,Z751⟩,Z1387,Z1958,Z2897⟩,⟨⟨(R Z945 u67 67),Z4155,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1486,Z2278,Z3325⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3616,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1120 7),Z1621,(R Z2644 u123 123)⟩,⟨⟨Z613,Z3874,Z613,Z613⟩,Z1271,Z1832,Z2807⟩,⟨⟨(R u1 Z809 1),Z4077,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1407,(R Z2005 u111 111),(R u121 Z2942 121)⟩,⟨Z981,Z1510,(R Z2327 u125 125),Z3382⟩⟩,⟨⟨⟨Z474,Z3716,Z474,Z474⟩,(R u71 Z1156 71),(R u65 Z1679 65),(R Z2697 u114 114)⟩,⟨⟨(R u6 Z651 6),(R (R Z4021 u42 42) u106 106),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1319,(R Z1875 u5 5),Z2834⟩,⟨⟨(R u50 Z858 50),Z4098,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1425,(R u57 Z2076 57),Z3158⟩,⟨Z999,Z1530,Z2396,Z3486⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3547,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1051 u69 69),Z1561,(R u57 Z2505 57)⟩,⟨⟨Z527,Z3792,Z527,Z527⟩,Z1204,Z1763,Z2755⟩,⟨⟨(R u7 Z703 7),Z4045,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1375,(R u6 Z1925 6),Z2858⟩,⟨⟨(R Z921 u3 3),Z4126,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1468,(R (R (R Z2217 u108 108) u111 111) u123 123),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3591,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1093 70),Z1581,Z2613⟩,⟨⟨(R Z578 u108 108),Z3837,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1237,(R Z1797 u67 67),Z2782⟩,⟨⟨(R u112 Z775 112),Z4063,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1391,(R u7 Z1971 7),(R Z2907 u128 128)⟩,⟨⟨Z951,Z4159,Z951,Z951⟩,Z1491,Z2289,Z3333⟩⟩,⟨⟨⟨Z421,Z3633,Z421,Z421⟩,(R u7 Z1127 7),(R Z1635 u128 128),Z2679⟩,⟨⟨Z622,Z3879,Z622,Z622⟩,(R Z1292 u58 58),(R Z1846 u108 108),Z2813⟩,⟨⟨(R u65 Z824 65),Z4084,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1411,(R (R Z2033 u8 8) u48 48),(R u121 Z2973 121)⟩,⟨Z985,Z1514,Z2339,Z3388⟩⟩,⟨⟨⟨Z493,Z3735,Z493,Z493⟩,Z1172,(R u65 Z1685 65),Z2713⟩,⟨⟨(R u70 Z667 70),Z4027,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1327,Z1884,Z2838⟩,⟨⟨Z872,(R (R Z4102 u42 42) u106 106),Z872,Z872⟩,Z1430,(R u57 Z2083 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z1003,Z1535,(R Z2404 u48 48),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3509,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1027 u5 5),Z1540,(R (R u112 (R Z2485 u111 111) 112) u128 128)⟩,⟨⟨Z506,Z3756,Z506,Z506⟩,(R Z1184 u8 8),(R (R Z1715 u2 2) u42 42),Z2729⟩,⟨⟨(R u70 Z676 70),Z4032,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1347 u59 59),Z1895,Z2844⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4110,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,(R Z1450 u61 61),(R u121 Z2109 121),Z3204⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3566,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1065 6),Z1566,(R u121 Z2532 121)⟩,⟨⟨Z554,Z3817,Z554,Z554⟩,(R Z1214 u72 72),Z1775,Z2761⟩,⟨⟨(R u71 Z720 71),Z4050,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1380,(R u70 Z1944 70),(R Z2882 u52 52)⟩,⟨⟨Z929,Z4131,Z929,Z929⟩,(R Z1479 u125 125),(R u44 Z2231 44),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3602,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1102 70),Z1589,Z2623⟩,⟨⟨Z596,Z3860,Z596,Z596⟩,(R u121 Z1255 121),(R u44 Z1804 44),Z2794⟩,⟨⟨(R Z786 u72 72),Z4068,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1396,(R u7 Z1978 7),(R u57 Z2926 57)⟩,⟨⟨(R Z974 u52 52),Z4164,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1497,Z2307,Z3353⟩⟩,⟨⟨⟨Z448,Z3656,Z448,Z448⟩,(R u71 Z1144 71),(R u1 Z1644 1),Z2690⟩,⟨⟨(R u6 Z635 6),Z3884,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1306,(R Z1851 u108 108),Z2819⟩,⟨⟨(R u65 Z834 65),Z4089,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1416,(R u112 Z2045 112),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z991,Z1520,(R u112 Z2359 112),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1035,Z1547,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z513,Z3778,Z513,Z513⟩,Z1191,(R (R (R Z1744 u66 66) u106 106) u114 114),(R Z2747 u125 125)⟩,⟨⟨Z686,Z4036,Z686,Z686⟩,Z1354,(R u6 Z1912 6),Z2849⟩,⟨⟨Z900,(R (R Z4117 u42 42) u106 106),Z900,Z900⟩,(R Z1454 u61 61),(R u44 Z2172 44),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3574,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1073 6),Z1571,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z559,Z3826,Z559,Z559⟩,(R u57 Z1225 57),Z1783,(R u50 Z2766 50)⟩,⟨⟨(R Z735 u111 111),Z4054,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1384,(R u70 Z1950 70),Z2888⟩,⟨⟨Z937,Z4138,Z937,Z937⟩,Z1483,(R (R u44 (R Z2245 u42 42) 44) u48 48),Z3319⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3613,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1113 7),(R Z1612 u64 64),Z2632⟩,⟨⟨Z609,Z3866,Z609,Z609⟩,(R u121 Z1261 121),(R Z1822 u52 52),(R Z2804 u114 114)⟩,⟨⟨(R u1 Z804 1),Z4074,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1404,(R u71 Z1997 71),(R u121 Z2932 121)⟩,⟨Z978,Z1505,(R (R Z2323 u111 111) u125 125),Z3376⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3689,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u71 Z1152 71),(R u65 Z1670 65),(R Z2694 u114 114)⟩,⟨⟨(R u6 Z647 6),Z4017,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1316,Z1866,Z2824⟩,⟨⟨(R u50 Z849 50),Z4093,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1420,(R u112 Z2054 112),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨Z995,Z1526,(R u112 Z2371 112),Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3524,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1043,Z1553,(R u57 Z2499 57)⟩,⟨⟨(R Z522 u67 67),Z3786,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1198,Z1752,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z697 7),Z4042,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1372 u123 123),(R u6 Z1920 6),Z2855⟩,⟨⟨Z913,(R (R Z4121 u42 42) u106 106),Z913,Z913⟩,Z1460,Z2183,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3581,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),Z1576,Z2594⟩,⟨⟨(R Z575 u108 108),Z3830,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u57 Z1232 57),(R Z1794 u67 67),(R u50 Z2771 50)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4060,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1388,(R u7 Z1965 7),Z2898⟩,⟨⟨(R Z947 u67 67),Z4156,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1487,Z2280,Z3327⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3619,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1122 7),Z1625,(R Z2645 u123 123)⟩,⟨⟨Z616,Z3875,Z616,Z616⟩,Z1274,Z1837,Z2808⟩,⟨⟨(R u1 Z811 1),Z4078,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1408,Z2011,(R u121 Z2943 121)⟩,⟨Z982,Z1511,(R (R Z2328 u111 111) u125 125),Z3384⟩⟩,⟨⟨⟨Z480,Z3719,Z480,Z480⟩,Z1158,(R u65 Z1681 65),(R Z2699 u114 114)⟩,⟨⟨(R u6 Z653 6),Z4022,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1320,Z1880,Z2835⟩,⟨⟨(R u50 Z860 50),Z4099,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1426,(R u57 Z2078 57),Z3178⟩,⟨Z1000,Z1532,Z2398,Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3550,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1053 u69 69),Z1562,(R u121 Z2525 121)⟩,⟨⟨Z528,Z3801,Z528,Z528⟩,Z1207,(R Z1768 u3 3),Z2757⟩,⟨⟨(R u7 Z704 7),Z4046,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1376,(R u70 Z1935 70),Z2859⟩,⟨⟨(R Z924 u3 3),Z4127,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1471,(R (R (R Z2219 u108 108) u111 111) u123 123),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3593,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1095 70),Z1584,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z579 u108 108),Z3839,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u121 Z1246 121),(R Z1798 u67 67),Z2783⟩,⟨⟨Z777,Z4064,Z777,Z777⟩,Z1392,(R u7 Z1973 7),Z2908⟩,⟨⟨Z952,Z4160,Z952,Z952⟩,Z1492,(R Z2297 u61 61),Z3335⟩⟩,⟨⟨⟨Z424,Z3635,Z424,Z424⟩,(R u7 Z1129 7),(R Z1636 u128 128),Z2680⟩,⟨⟨Z625,Z3880,Z625,Z625⟩,(R Z1293 u58 58),(R Z1847 u108 108),Z2814⟩,⟨⟨(R u65 Z826 65),Z4085,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1412,Z2038,(R u121 Z2976 121)⟩,⟨Z986,Z1516,(R (R Z2351 u42 42) u48 48),Z3390⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3737,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1174,Z1687,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z668 70),Z4028,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1336,Z1886,Z2839⟩,⟨⟨Z873,Z4103,Z873,Z873⟩,Z1431,(R u121 Z2102 121),(R (R Z3183 u58 58) u61 61)⟩,⟨Z1004,Z1536,(R u112 Z2476 112),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3510,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1031,Z1541,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128)⟩,⟨⟨Z507,Z3757,Z507,Z507⟩,(R Z1186 u8 8),Z1720,Z2730⟩,⟨⟨(R u70 Z677 70),Z4033,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1348 u59 59),(R Z1900 u69 69),Z2845⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4111,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,(R Z1451 u61 61),(R Z2112 u106 106),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3568,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1067 6),Z1567,(R Z2537 u114 114)⟩,⟨⟨Z555,Z3823,Z555,Z555⟩,Z1216,Z1777,Z2762⟩,⟨⟨(R u71 Z723 71),Z4051,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1381,(R u70 Z1946 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z931,Z4135,Z931,Z931⟩,(R Z1480 u125 125),(R u44 Z2232 44),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3606,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1103 70),(R Z1609 u64 64),Z2626⟩,⟨⟨Z599,Z3861,Z599,Z599⟩,(R u121 Z1257 121),(R u44 Z1810 44),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z795 1),Z4071,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1400,(R u71 Z1988 71),(R u57 Z2927 57)⟩,⟨⟨(R Z975 u52 52),Z4165,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1499,Z2309,Z3372⟩⟩,⟨⟨⟨Z450,Z3661,Z450,Z450⟩,(R u71 Z1146 71),(R u1 Z1647 1),Z2691⟩,⟨⟨(R u6 Z638 6),Z3886,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1312,Z1852,Z2820⟩,⟨⟨Z840,Z4090,Z840,Z840⟩,Z1417,(R u112 Z2048 112),Z3093⟩,⟨Z992,Z1522,Z2363,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3519,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1037,Z1549,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z516,Z3780,Z516,Z516⟩,Z1193,(R (R (R Z1745 u66 66) u106 106) u114 114),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z688 7),(R (R Z4037 u42 42) u106 106),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1365,(R u6 Z1914 6),Z2850⟩,⟨⟨Z902,(R (R Z4118 u42 42) u106 106),Z902,Z902⟩,Z1456,(R u44 Z2175 44),(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3575,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1074 6),Z1572,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z564,Z3827,Z564,Z564⟩,(R u57 Z1226 57),Z1784,Z2767⟩,⟨⟨Z739,Z4057,Z739,Z739⟩,Z1385,(R u70 Z1951 70),Z2891⟩,⟨⟨Z939,Z4153,Z939,Z939⟩,Z1484,Z2276,Z3320⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3614,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),(R Z1613 u64 64),(R Z2641 u123 123)⟩,⟨⟨Z610,Z3868,Z610,Z610⟩,Z1263,Z1828,(R Z2805 u114 114)⟩,⟨⟨(R u1 Z806 1),Z4075,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1405,(R u71 Z2000 71),(R u121 Z2933 121)⟩,⟨Z979,Z1508,(R (R Z2325 u111 111) u125 125),Z3378⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3690,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u71 Z1153 71),(R u65 Z1673 65),(R Z2695 u114 114)⟩,⟨⟨(R u6 Z648 6),Z4019,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1317,Z1869,Z2829⟩,⟨⟨(R u50 Z854 50),Z4096,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1421,(R Z2060 u72 72),(R (R Z3102 u108 108) u123 123)⟩,⟨Z996,Z1528,(R Z2380 u106 106),Z3477⟩⟩⟩,⟨⟨⟨⟨Z187,Z3545,Z187,Z187⟩,Z1045,Z1555,(R u57 Z2502 57)⟩,⟨⟨(R Z525 u67 67),Z3787,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1200,Z1754,Z2753⟩,⟨⟨(R u7 Z700 7),Z4043,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1373 u123 123),(R u6 Z1923 6),Z2856⟩,⟨⟨Z916,(R (R Z4122 u42 42) u106 106),Z916,Z916⟩,Z1462,(R Z2196 u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3585,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1089 70),Z1578,Z2607⟩,⟨⟨(R Z576 u108 108),Z3833,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u57 Z1234 57),(R Z1795 u67 67),Z2777⟩,⟨⟨Z771,Z4061,Z771,Z771⟩,Z1389,(R u7 Z1967 7),Z2904⟩,⟨⟨(R Z948 u67 67),Z4157,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1488,Z2283,Z3328⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3620,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1124 7),Z1630,(R Z2646 u123 123)⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,Z1280,Z1841,Z2811⟩,⟨⟨Z814,(R (R Z4079 u42 42) u106 106),Z814,Z814⟩,Z1409,Z2017,(R u121 Z2944 121)⟩,⟨Z983,Z1512,Z2329,Z3385⟩⟩,⟨⟨⟨Z484,Z3732,Z484,Z484⟩,Z1163,(R u65 Z1682 65),Z2700⟩,⟨⟨(R u70 Z661 70),Z4023,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1321,Z1881,Z2836⟩,⟨⟨(R u50 Z863 50),Z4100,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1427,(R u57 Z2080 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z1001,Z1533,Z2399,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3555,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1057,Z1563,(R u121 Z2528 121)⟩,⟨⟨Z529,Z3803,Z529,Z529⟩,(R Z1210 u72 72),(R Z1772 u3 3),(R u50 Z2758 50)⟩,⟨⟨(R u7 Z706 7),Z4047,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1377,(R u70 Z1938 70),Z2863⟩,⟨⟨Z925,Z4128,Z925,Z925⟩,(R Z1476 u125 125),(R (R Z2220 u108 108) u123 123),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3596,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1097 70),Z1585,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z580,Z3854,Z580,Z580⟩,(R u121 Z1249 121),Z1799,Z2787⟩,⟨⟨(R u112 Z778 112),Z4065,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1393,(R u7 Z1974 7),(R Z2909 u128 128)⟩,⟨⟨Z953,Z4161,Z953,Z953⟩,Z1493,(R Z2299 u61 61),Z3339⟩⟩,⟨⟨⟨Z427,Z3644,Z427,Z427⟩,(R u7 Z1130 7),(R Z1637 u128 128),Z2681⟩,⟨⟨(R Z627 u69 69),Z3881,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1294 u58 58),Z1848,Z2815⟩,⟨⟨(R u65 Z828 65),Z4086,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1413,(R u112 Z2039 112),(R u121 Z2979 121)⟩,⟨Z987,Z1517,(R Z2353 u48 48),Z3413⟩⟩,⟨⟨⟨Z501,Z3743,Z501,Z501⟩,Z1176,Z1693,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z670 70),Z4029,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1344 u59 59),Z1889,Z2840⟩,⟨⟨Z876,Z4107,Z876,Z876⟩,Z1433,(R u121 Z2104 121),(R (R Z3184 u58 58) u64 64)⟩,⟨Z1019,Z1537,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3512,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,Z1543,(R (R u112 (R Z2487 u108 108) 112) u128 128)⟩,⟨⟨Z510,Z3775,Z510,Z510⟩,(R Z1187 u8 8),(R (R Z1742 u66 66) u114 114),Z2736⟩,⟨⟨(R u70 Z679 70),Z4034,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1351,(R Z1901 u69 69),Z2846⟩,⟨⟨(R (R Z897 u66 66) u114 114),(R (R Z4113 u42 42) u106 106),(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,(R Z1452 u61 61),Z2170,(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3570,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1069 6),Z1569,(R u50 Z2548 50)⟩,⟨⟨Z556,Z3824,Z556,Z556⟩,(R u57 Z1220 57),Z1778,(R u50 Z2764 50)⟩,⟨⟨(R u71 Z726 71),(R (R Z4052 u42 42) u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1382,(R u70 Z1947 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z933,Z4136,Z933,Z933⟩,Z1481,(R u44 Z2233 44),Z3317⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3610,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1105,(R Z1610 u64 64),Z2627⟩,⟨⟨(R Z601 u5 5),Z3862,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1258 121),Z1812,(R Z2801 u114 114)⟩,⟨⟨(R u1 Z798 1),Z4072,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1402,(R u71 Z1991 71),(R u57 Z2928 57)⟩,⟨⟨(R Z976 u52 52),Z4166,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1500,Z2311,Z3373⟩⟩,⟨⟨⟨Z453,Z3663,Z453,Z453⟩,(R u71 Z1148 71),(R u1 Z1653 1),Z2692⟩,⟨⟨(R u6 Z641 6),Z4015,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1313,Z1854,Z2821⟩,⟨⟨Z845,(R (R Z4091 u42 42) u106 106),Z845,Z845⟩,Z1418,Z2049,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨Z993,Z1523,Z2365,Z3446⟩⟩⟩,⟨⟨⟨⟨Z161,Z3521,Z161,Z161⟩,Z1039,Z1550,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z519,Z3783,Z519,Z519⟩,Z1194,Z1746,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z694 7),Z4038,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1370 u123 123),(R u6 Z1915 6),Z2853⟩,⟨⟨Z905,(R (R Z4119 u42 42) u106 106),Z905,Z905⟩,Z1457,(R u44 Z2177 44),Z3211⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3577,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),Z1573,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z570,Z3828,Z570,Z570⟩,(R u57 Z1229 57),Z1786,Z2768⟩,⟨⟨Z745,Z4058,Z745,Z745⟩,Z1386,Z1952,Z2892⟩,⟨⟨Z942,Z4154,Z942,Z942⟩,Z1485,Z2277,Z3321⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3615,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1118 7),Z1619,(R Z2642 u123 123)⟩,⟨⟨Z612,Z3873,Z612,Z612⟩,Z1269,Z1831,Z2806⟩,⟨⟨(R u1 Z808 1),Z4076,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1406,(R u71 Z2003 71),(R u121 Z2934 121)⟩,⟨Z980,Z1509,(R (R Z2326 u111 111) u125 125),Z3380⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3696,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R u71 Z1155 71),(R u65 Z1676 65),(R Z2696 u114 114)⟩,⟨⟨(R u6 Z650 6),Z4020,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1318,(R Z1874 u5 5),Z2833⟩,⟨⟨Z856,Z4097,Z856,Z856⟩,Z1422,Z2064,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨Z998,Z1529,Z2394,Z3479⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3546,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1048,Z1558,(R u57 Z2503 57)⟩,⟨⟨(R Z526 u67 67),Z3789,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1202,Z1760,(R u50 Z2754 50)⟩,⟨⟨(R u7 Z701 7),Z4044,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1374 u123 123),(R u6 Z1924 6),Z2857⟩,⟨⟨(R Z919 u3 3),Z4123,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1466,Z2211,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z368,Z3589,Z368,Z368⟩,(R u70 Z1091 70),Z1579,Z2610⟩,⟨⟨(R Z577 u108 108),Z3835,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u57 Z1235 57),(R Z1796 u67 67),Z2781⟩,⟨⟨(R u112 Z772 112),Z4062,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1390,(R u7 Z1968 7),(R Z2906 u128 128)⟩,⟨⟨(R Z950 u67 67),Z4158,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1490,Z2287,Z3331⟩⟩,⟨⟨⟨Z417,Z3632,Z417,Z417⟩,(R u7 Z1126 7),Z1634,Z2678⟩,⟨⟨Z619,Z3877,Z619,Z619⟩,(R Z1291 u58 58),Z1844,Z2812⟩,⟨⟨(R u65 Z821 65),Z4080,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1410,Z2023,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨Z984,Z1513,Z2337,Z3386⟩⟩,⟨⟨⟨Z490,Z3733,Z490,Z490⟩,Z1168,(R u65 Z1684 65),Z2703⟩,⟨⟨(R u70 Z664 70),Z4026,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1322,Z1883,Z2837⟩,⟨⟨(R Z866 u2 2),Z4101,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1428,(R u57 Z2081 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z1002,Z1534,Z2401,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3563,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1060 6),Z1564,(R u121 Z2529 121)⟩,⟨⟨(R u44 Z542 44),Z3805,(R u44 Z542 44),(R u44 Z542 44)⟩,(R Z1212 u72 72),Z1773,(R u50 Z2759 50)⟩,⟨⟨(R u71 Z714 71),Z4048,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1378,(R u70 Z1940 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z926,Z4129,Z926,Z926⟩,(R Z1477 u125 125),(R (R (R Z2221 u108 108) u111 111) u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3598,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),Z1586,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z587,Z3858,Z587,Z587⟩,(R u121 Z1251 121),Z1800,Z2788⟩,⟨⟨(R u112 Z781 112),(R (R Z4066 u42 42) u106 106),(R u112 Z781 112),(R u112 Z781 112)⟩,Z1394,(R u7 Z1976 7),(R Z2910 u128 128)⟩,⟨⟨Z962,Z4162,Z962,Z962⟩,Z1494,(R Z2300 u61 61),Z3341⟩⟩,⟨⟨⟨Z433,Z3645,Z433,Z433⟩,(R u71 Z1139 71),(R Z1638 u128 128),Z2682⟩,⟨⟨(R Z628 u69 69),Z3882,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1295 u58 58),(R Z1849 u108 108),Z2817⟩,⟨⟨(R u65 Z830 65),Z4087,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1414,(R u112 Z2042 112),(R (R Z2998 u106 106) u114 114)⟩,⟨Z989,Z1518,(R u112 Z2357 112),Z3415⟩⟩,⟨⟨⟨Z503,Z3746,Z503,Z503⟩,Z1178,(R u50 Z1696 50),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z673 70),Z4030,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1345 u59 59),Z1890,Z2841⟩,⟨⟨Z882,Z4108,Z882,Z882⟩,Z1439,(R u121 Z2106 121),Z3201⟩,⟨Z1022,Z1538,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3505⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
