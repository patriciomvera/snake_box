import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2193799 : Store4 := (node (node (node (node (node (lf 141841429217284) (lf 12416524441) (lf 7584194637) (lf 139653412798566)) (node (lf 10403094675) (lf 129206509478091) (lf 1859795) (lf 10403094675)) (node (lf 4228112407) (lf 15101272217) (lf 3162443) (lf 4228112407)) (node (lf 129205167055019) (lf 1144037465621479582) (lf 1491089) (lf 129205167055019))) (node (node (lf 1122437) (lf 16980091053) (lf 69826572574827) (lf 1122437)) (node (lf 100615985488019) (lf 13758980293) (lf 1139544861982818492) (lf 100615985488019)) (node (lf 15100813465) (lf 999919527894007962) (lf 1106053) (lf 15100813465)) (node (lf 12684992677) (lf 15772475619) (lf 92369177608216) (lf 12684992677))) (node (node (lf 6198790635083801870468) (lf 13624713411) (lf 132507192058063) (lf 6198790635083801870468)) (node (lf 102815008792731) (lf 14966989007) (lf 3178761) (lf 102815008792731)) (node (lf 94569275629700) (lf 123709890977997) (lf 15704563818) (lf 94569275629700)) (node (lf 16040452267) (lf 6912786470) (lf 131952670539816) (lf 16040452267))) (node (node (lf 1433735) (lf 15503843527) (lf 62129789599792) (lf 1433735)) (node (lf 4093878293) (lf 15101206733) (lf 3195163) (lf 4093878293)) (node (lf 252224121671548936) (lf 69825498701903) (lf 15033491552) (lf 252224121671548936)) (node (lf 303125) (lf 60480320782378) (lf 16912957564) (lf 303125)))) (node (node (node (lf 1204359) (lf 103366643761306) (lf 8389500973) (lf 138554572243056)) (node (lf 945840594210685075) (lf 129206509461699) (lf 68726792364093) (lf 945840594210685075)) (node (lf 10671579287) (lf 51683221266458) (lf 3178833) (lf 10671579287)) (node (lf 1417261) (lf 53332622934048) (lf 15033171985) (lf 1417261))) (node (node (lf 73735) (lf 1432213954964602910) (lf 69826572574799) (lf 73735)) (node (lf 18143619768341) (lf 14832738501) (lf 8523726910) (lf 18143619768341)) (node (lf 11476983971) (lf 6241869901) (lf 10201636888) (lf 11476983971)) (node (lf 3288719399) (lf 15772442787) (lf 123155503644696) (lf 3288719399))) (node (node (lf 1286289) (lf 8338874188302428700867) (lf 140203773485287) (lf 1286289)) (node (lf 120407194820755) (lf 14966972615) (lf 3244301) (lf 120407194820755)) (node (lf 96218610196643) (lf 139103053766813) (lf 16912523388) (lf 96218610196643)) (node (lf 11216124826914795126800) (lf 1044962122311188646) (lf 14631223386) (lf 11216124826914795126800))) (node (node (lf 1695919) (lf 15637995657) (lf 132507192074417) (lf 1695919)) (node (lf 10537361557) (lf 8855446076609906966672) (lf 3309863) (lf 10537361557)) (node (lf 8560081976655523119240) (lf 69825364451359) (lf 15704580202) (lf 8560081976655523119240)) (node (lf 12349530278) (lf 1071986469458690250) (lf 128657491050586) (lf 12349530278)))) (node (node (node (lf 1597587) (lf 8389107757) (lf 132507057873069) (lf 1597587)) (node (lf 237589) (lf 1053955576194228418) (lf 68726725247036) (lf 237589)) (node (lf 1318945) (lf 122610379350171) (lf 3318163) (lf 1318945)) (node (lf 4094009381) (lf 123710025113761) (lf 15704342545) (lf 4094009381))) (node (node (lf 1122439) (lf 103366442483872) (lf 69826438291535) (lf 1122439)) (node (lf 7969714099905612644488) (lf 6376005711) (lf 2089182) (lf 7969714099905612644488)) (node (lf 3020234789) (lf 6510321741) (lf 1523717) (lf 3020234789)) (node (lf 4228243499) (lf 884772) (lf 138548666662936) (lf 4228243499))) (node (node (lf 1679517) (lf 13758931139) (lf 140203773485231) (lf 1679517)) (node (lf 981871590655615122) (lf 62128917192781) (lf 3162383) (lf 981871590655615122)) (node (lf 127005875314855) (lf 1135028616763637916) (lf 1187975) (lf 127005875314855)) (node (lf 11879686313) (lf 132506789404841) (lf 16107618416) (lf 11879686313))) (node (node (lf 270353) (lf 1044953874766020804) (lf 1085498367919587536) (lf 270353)) (node (lf 12684861589) (lf 753732) (lf 3211569) (lf 12684861589)) (node (lf 1400875) (lf 140202833862875) (lf 16912539772) (lf 1400875)) (node (lf 12282282134) (lf 1071985919098699946) (lf 126458870415456) (lf 12282282134)))) (node (node (node (lf 73733) (lf 12685107357) (lf 139104396091565) (lf 73733)) (node (lf 2080579607) (lf 6241755205) (lf 139104597410012) (lf 2080579607)) (node (lf 10805829785) (lf 999920078253867210) (lf 3252619) (lf 10805829785)) (node (lf 12684992683) (lf 1013431976714764448) (lf 16912449553) (lf 12684992683))) (node (node (lf 1122313) (lf 12349472928) (lf 140203907735787) (lf 1122313)) (node (lf 7969822190145161560200) (lf 6375989319) (lf 3187075) (lf 7969822190145161560200)) (node (lf 95119098552483) (lf 68725987057693) (lf 15033475168) (lf 95119098552483)) (node (lf 11879702699) (lf 61029808136231) (lf 119858042454056) (lf 11879702699))) (node (node (lf 1302673) (lf 6912860231) (lf 9372022478413690945710) (lf 1302673)) (node (lf 6241361947) (lf 123709085573325) (lf 3293455) (lf 6241361947)) (node (lf 127005875364007) (lf 69825498701915) (lf 1491079) (lf 127005875364007)) (node (lf 466981) (lf 1925227) (lf 15033909344) (lf 466981))) (node (node (lf 1319057) (lf 1044953874766004360) (lf 1085498367650955440) (lf 1319057)) (node (lf 2214846487) (lf 770118) (lf 3277119) (lf 2214846487)) (node (lf 129204227498147) (lf 140202699612367) (lf 10201735192) (lf 129204227498147)) (node (lf 3825541145) (lf 8389501035) (lf 139653010145376) (lf 3825541145))))) (node (node (node (node (lf 1204357) (lf 103916399583387) (lf 7584194605) (lf 131957099724906)) (node (lf 14161191059) (lf 129206375243971) (lf 16376414418) (lf 14161191059)) (node (lf 6375858207) (lf 15034163352) (lf 3195211) (lf 6375858207)) (node (lf 129205167022243) (lf 1144037465621381278) (lf 1523729) (lf 129205167022243))) (node (node (lf 1220741) (lf 16980091037) (lf 69826572574823) (lf 1220741)) (node (lf 711652314142883974) (lf 15906480331) (lf 2089087) (lf 711652314142883974)) (node (lf 8264866511433774596240) (lf 1810525) (lf 1187845) (lf 8264866511433774596240)) (node (lf 15906349229) (lf 15504007363) (lf 12215058456) (lf 15906349229))) (node (node (lf 368669) (lf 15235326147) (lf 132507192058031) (lf 368669)) (node (lf 102814874558611) (lf 16040730831) (lf 3211529) (lf 102814874558611)) (node (lf 1368103) (lf 139103322218715) (lf 16107044869) (lf 1368103)) (node (lf 16040452263) (lf 131407143297191) (lf 138549740404776) (lf 16040452263))) (node (node (lf 1695879) (lf 127007486173379) (lf 62129655382064) (lf 1695879)) (node (lf 6241361941) (lf 16174948557) (lf 3244321) (lf 6241361941)) (node (lf 252227970163589128) (lf 69825498701855) (lf 15435874311) (lf 252227970163589128)) (node (lf 4094107669) (lf 131407546245323) (lf 17047175294) (lf 4094107669)))) (node (node (node (lf 1335431) (lf 103366643761306) (lf 110016824881924623630434348) (lf 139654083887216)) (node (lf 1220629) (lf 129207314800843) (lf 8389492828) (lf 1220629)) (node (lf 14966579355) (lf 51683154018330) (lf 3211601) (lf 14966579355)) (node (lf 3288703013) (lf 53332622835744) (lf 15033573472) (lf 3288703013))) (node (node (lf 188423) (lf 12685090977) (lf 69826572574767) (lf 188423)) (node (lf 252219172996694036) (lf 15906611405) (lf 8523595838) (lf 252219172996694036)) (node (lf 15235113123) (lf 8389369947) (lf 11274616837) (lf 15235113123)) (node (lf 4228259887) (lf 1053968771877191842) (lf 126454038577176) (lf 4228259887))) (node (node (lf 1417361) (lf 1613893) (lf 131407411994831) (lf 1417361)) (node (lf 120409073901723) (lf 16040845519) (lf 3260685) (lf 120409073901723)) (node (lf 100616656707747) (lf 139103322218701) (lf 17046683653) (lf 100616656707747)) (node (lf 132503030849709) (lf 1071984270166769830) (lf 15033876576) (lf 132503030849709))) (node (node (lf 927837191354318982) (lf 15638077637) (lf 132507057856689) (lf 927837191354318982)) (node (lf 12684861595) (lf 14698569923) (lf 3195179) (lf 12684861595)) (node (lf 8560118005452542083208) (lf 8523604047) (lf 16107044871) (lf 8560118005452542083208)) (node (lf 12349530262) (lf 1071986469458690218) (lf 131956025983066) (lf 12349530262)))) (node (node (node (lf 1597603) (lf 8389107741) (lf 139104127639757) (lf 1597603)) (node (lf 86321931657363) (lf 5167996997) (lf 139104664527069) (lf 86321931657363)) (node (lf 53328528777241) (lf 121510733373595) (lf 3178861) (lf 53328528777241)) (node (lf 7315365933) (lf 123709890896033) (lf 15704662122) (lf 7315365933))) (node (node (lf 1237127) (lf 12617973936) (lf 69826438291503) (lf 1237127)) (node (lf 7969822190145161576596) (lf 7449747535) (lf 17114710238) (lf 7969822190145161576596)) (node (lf 3020234789) (lf 8389402717) (lf 1523845) (lf 3020234789)) (node (lf 4228243495) (lf 557092) (lf 139648178307096) (lf 4228243495))) (node (node (lf 1679533) (lf 112163408068740) (lf 140203773452463) (lf 1679533)) (node (lf 1286173) (lf 12396644407632502292496) (lf 3211535) (lf 1286173)) (node (lf 100617059360931) (lf 1135030266232406172) (lf 10201653272) (lf 100617059360931)) (node (lf 16174686381) (lf 15638257833) (lf 16912924796) (lf 16174686381))) (node (node (lf 401425) (lf 972891882010476680) (lf 1085498367919587504) (lf 401425)) (node (lf 14832607389) (lf 753684) (lf 3309873) (lf 14832607389)) (node (lf 163830319906859) (lf 123710025195679) (lf 17046683655) (lf 163830319906859)) (node (lf 1515577) (lf 1941613) (lf 128657893703776) (lf 1515577)))) (node (node (node (lf 172037) (lf 16980091067) (lf 1135037413930401964) (lf 172037)) (node (lf 1252017190694215686) (lf 7315497029) (lf 139104597409980) (lf 1252017190694215686)) (node (lf 15100813471) (lf 999920078253867162) (lf 3187075) (lf 15100813471)) (node (lf 15906218155) (lf 1013431976714698912) (lf 16912621692) (lf 15906218155))) (node (node (lf 9739988966106397196292) (lf 103366442483872) (lf 132507192090831) (lf 9739988966106397196292)) (node (lf 1269787) (lf 7449731143) (lf 3195139) (lf 1269787)) (node (lf 774711505958748292) (lf 8389369933) (lf 15435874309) (lf 774711505958748292)) (node (lf 11879702695) (lf 7382818886) (lf 123156577386536) (lf 11879702695))) (node (node (lf 1433745) (lf 12027736546106338197510) (lf 1974385) (lf 1433745)) (node (lf 2214830101) (lf 15101206735) (lf 3277079) (lf 2214830101)) (node (lf 8486285992611741450374) (lf 6510338127) (lf 1523719) (lf 8486285992611741450374)) (node (lf 466965) (lf 60480388161610) (lf 15436562534) (lf 466965))) (node (node (lf 1450129) (lf 1663051) (lf 1085497268139327664) (lf 1450129)) (node (lf 4228128799) (lf 770070) (lf 3350935) (lf 4228128799)) (node (lf 129205167038635) (lf 140202699612319) (lf 11274616849) (lf 129205167038635)) (node (lf 12416639145) (lf 7315742797) (lf 128658296356966) (lf 12416639145))))) (node (node (node (node (lf 1335429) (lf 12617998506) (lf 68727060930605) (lf 138554169589866)) (node (lf 10403111059) (lf 129207314784459) (lf 2064629) (lf 10403111059)) (node (lf 10805829787) (lf 1794139) (lf 3244363) (lf 10805829787)) (node (lf 837765199746654370) (lf 1843297) (lf 1523857) (lf 837765199746654370))) (node (node (lf 1351813) (lf 1135011022429847708) (lf 62129856897103) (lf 1351813)) (node (lf 819742003734659206) (lf 14832771277) (lf 69826438225983) (lf 819742003734659206)) (node (lf 11208532131) (lf 6510321755) (lf 1089553) (lf 11208532131)) (node (lf 8707709976289488486564) (lf 15504007331) (lf 12483493912) (lf 8707709976289488486564))) (node (node (lf 630813) (lf 13624729795) (lf 140203907735759) (lf 630813)) (node (lf 120409073885339) (lf 14966972619) (lf 3178765) (lf 120409073885339)) (node (lf 56628003282983) (lf 123709890977949) (lf 16107217008) (lf 56628003282983)) (node (lf 1450033) (lf 1071984270166999238) (lf 139649252048936) (lf 1450033))) (node (node (lf 1433759) (lf 1035941177349128326) (lf 132507192107241) (lf 1433759)) (node (lf 6241624093) (lf 132506252353741) (lf 3277089) (lf 6241624093)) (node (lf 252227970163572744) (lf 8523604059) (lf 15436144742) (lf 252227970163572744)) (node (lf 32989107224596) (lf 130307900137643) (lf 123159932829786) (lf 32989107224596)))) (node (node (node (lf 1597575) (lf 12550750362) (lf 139104396091627) (lf 139654889193596)) (node (lf 1946361877) (lf 129207314768067) (lf 8389492796) (lf 1946361877)) (node (lf 14966579351) (lf 122610379350227) (lf 3342673) (lf 14966579351)) (node (lf 4094042157) (lf 53332488618016) (lf 15435874321) (lf 4094042157))) (node (node (lf 319495) (lf 12685025441) (lf 69826438324327) (lf 319495)) (node (lf 252219172996677640) (lf 8707854109071898132676) (lf 17114710238) (lf 252219172996677640)) (node (lf 1017906985415508131) (lf 6241869853) (lf 11275378728) (lf 1017906985415508131)) (node (lf 7449485359) (lf 7315431461) (lf 128653061865496) (lf 7449485359))) (node (node (lf 1679505) (lf 565315) (lf 131407411994799) (lf 1679505)) (node (lf 120409073868947) (lf 8781650092566125297862) (lf 3293453) (lf 120409073868947)) (node (lf 100617059377319) (lf 139103322218653) (lf 17046741118) (lf 100617059377319)) (node (lf 11879702697) (lf 1071983720075411622) (lf 15436529766) (lf 11879702697))) (node (node (lf 1187857) (lf 15638143173) (lf 132507057660081) (lf 1187857)) (node (lf 14832345243) (lf 14698569875) (lf 3309867) (lf 14832345243)) (node (lf 8560118009301034123400) (lf 8523603999) (lf 16107233392) (lf 8560118009301034123400)) (node (lf 101167352037526) (lf 1071986469458493610) (lf 138553095848026) (lf 101167352037526)))) (node (node (node (lf 873787397950718084) (lf 1423205656064000028) (lf 139104127639725) (lf 873787397950718084)) (node (lf 85771907383428) (lf 5436448837) (lf 139104664527037) (lf 85771907383428)) (node (lf 10625473221738958618640) (lf 122610245066907) (lf 3285391) (lf 10625473221738958618640)) (node (lf 11879686315) (lf 1013431976714764496) (lf 16107044881) (lf 11879686315))) (node (node (lf 1368199) (lf 12617973920) (lf 110620845065368920025317422) (lf 1368199)) (node (lf 7969822186296669536392) (lf 6375989323) (lf 17114710238) (lf 7969822186296669536392)) (node (lf 335909) (lf 6510321693) (lf 14630469637) (lf 335909)) (node (lf 7449468967) (lf 7248314404) (lf 12215189544) (lf 7449468967))) (node (node (lf 918828892453732484) (lf 1630279) (lf 8855513644349823500462) (lf 918828892453732484)) (node (lf 1946378261) (lf 12396716465226540220432) (lf 3244303) (lf 1946378261)) (node (lf 127005338427555) (lf 1826911) (lf 11274616839) (lf 127005338427555)) (node (lf 16174686377) (lf 16175145129) (lf 17047142526) (lf 16174686377))) (node (node (lf 663569) (lf 1044949476048404616) (lf 8892402629997261095088) (lf 663569)) (node (lf 8117414157133615939732) (lf 557076) (lf 3326257) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 140202833862863) (lf 17046757502) (lf 102816082665643)) (node (lf 466985) (lf 7584194667) (lf 131956428636256) (lf 466985)))) (node (node (node (lf 303109) (lf 139100906021037) (lf 1957999) (lf 303109)) (node (lf 100615582834835) (lf 7315628109) (lf 139104597278908) (lf 100615582834835)) (node (lf 10805813401) (lf 999920078253801626) (lf 3219847) (lf 10805813401)) (node (lf 12685025453) (lf 1013431976446263456) (lf 17046683665) (lf 12685025453))) (node (node (lf 9740061023700435124228) (lf 4765294659) (lf 132507192090799) (lf 9740061023700435124228)) (node (lf 155033153011739) (lf 7449862223) (lf 3219847) (lf 155033153011739)) (node (lf 92370051022980) (lf 8389369885) (lf 15436128358) (lf 92370051022980)) (node (lf 16040468655) (lf 7382818854) (lf 126455112319016) (lf 16040468655))) (node (node (lf 1695889) (lf 13893165251) (lf 62129789829200) (lf 1695889)) (node (lf 4093911069) (lf 16174948559) (lf 3326231) (lf 4093911069)) (node (lf 1384489) (lf 8523620447) (lf 1523847) (lf 1384489)) (node (lf 499749) (lf 60480388161578) (lf 15704997994) (lf 499749))) (node (node (lf 1712273) (lf 12175256455500821782594) (lf 2007267) (lf 1712273)) (node (lf 6375612447) (lf 573462) (lf 3227975) (lf 6375612447)) (node (lf 102816082649251) (lf 1144037465621479630) (lf 11275477032) (lf 102816082649251)) (node (lf 12416639129) (lf 7315742765) (lf 131956831289446) (lf 12416639129))))) (node (node (node (node (lf 1597573) (lf 12617998490) (lf 8389501005) (lf 139653681234026)) (node (lf 14161240211) (lf 120410416439491) (lf 2072701) (lf 14161240211)) (node (lf 10805829783) (lf 51683221266506) (lf 3293515) (lf 10805829783)) (node (lf 1053937981860438178) (lf 53332622934096) (lf 14630920282) (lf 1053937981860438178))) (node (node (lf 1613957) (lf 174826577051678) (lf 62129856897071) (lf 1613957)) (node (lf 1253401) (lf 15906513101) (lf 8523726942) (lf 1253401)) (node (lf 11476967587) (lf 68725987057755) (lf 1187973) (lf 11476967587)) (node (lf 1433647) (lf 15772442819) (lf 119856968712216) (lf 1433647))) (node (node (lf 9887797121271134814212) (lf 15235342531) (lf 140203907735727) (lf 9887797121271134814212)) (node (lf 102815008776339) (lf 16040714443) (lf 3195149) (lf 102815008776339)) (node (lf 1324083581899038726) (lf 139103053766861) (lf 16912449541) (lf 1324083581899038726)) (node (lf 11215841098488869093392) (lf 1071984270166999206) (lf 1523894) (lf 11215841098488869093392))) (node (node (lf 1695903) (lf 15637995717) (lf 132507192107185) (lf 1695903)) (node (lf 10805813403) (lf 16175079633) (lf 3227943) (lf 10805813403)) (node (lf 6789194545579406164104) (lf 69825364451407) (lf 15704342535) (lf 6789194545579406164104)) (node (lf 101717107859607) (lf 129207851638955) (lf 126458467762266) (lf 101717107859607)))) (node (node (node (lf 1335443) (lf 1548349) (lf 132507057873101) (lf 1335443)) (node (lf 204821) (lf 981897982156300482) (lf 8389361724) (lf 204821)) (node (lf 999887088878043286) (lf 122610379350219) (lf 3342685) (lf 999887088878043286)) (node (lf 7315267629) (lf 123710025212121) (lf 15436226662) (lf 7315267629))) (node (node (lf 581639) (lf 12416589985) (lf 69826438324303) (lf 581639)) (node (lf 6789122479188201341064) (lf 5436465223) (lf 2089198) (lf 6789122479188201341064)) (node (lf 1351717) (lf 68725718605853) (lf 1491077) (lf 1351717)) (node (lf 3154468903) (lf 884804) (lf 131951596797976) (lf 3154468903))) (node (node (lf 1417373) (lf 630853) (lf 140203773485263) (lf 1417373)) (node (lf 837756402579759250) (lf 1712209) (lf 3326221) (lf 837756402579759250)) (node (lf 127005338443943) (lf 1008927827197264028) (lf 1187847) (lf 127005338443943)) (node (lf 16174686383) (lf 16175145191) (lf 15704965226) (lf 16174686383))) (node (node (lf 139273) (lf 15638143185) (lf 132506789224625) (lf 139273)) (node (lf 14832378013) (lf 6241689621) (lf 3178801) (lf 14832378013)) (node (lf 8560118009301034107016) (lf 123710025195727) (lf 16912449543) (lf 8560118009301034107016)) (node (lf 101167352037526) (lf 1062978719843958954) (lf 139652607492186) (lf 101167352037526)))) (node (node (node (lf 1089541) (lf 12685107373) (lf 139104396091597) (lf 1089541)) (node (lf 1237015) (lf 6241787981) (lf 139104664395965) (lf 1237015)) (node (lf 10625756950164884652048) (lf 122610245001371) (lf 3309935) (lf 10625756950164884652048)) (node (lf 11611234469) (lf 8302034753247350751392) (lf 16107315312) (lf 11611234469))) (node (node (lf 1630343) (lf 12617908384) (lf 132507192090855) (lf 1630343)) (node (lf 7969822190145161576584) (lf 7449731147) (lf 3162371) (lf 7969822190145161576584)) (node (lf 368677) (lf 68725987057741) (lf 14630821978) (lf 368677)) (node (lf 7449600047) (lf 1892455) (lf 12483625000) (lf 7449600047))) (node (node (lf 9961593105864873607174) (lf 6912794691) (lf 9372026984762097385646) (lf 9961593105864873607174)) (node (lf 4093878299) (lf 14027448525) (lf 3260687) (lf 4093878299)) (node (lf 127005875298467) (lf 6510338139) (lf 11275395112) (lf 127005875298467)) (node (lf 8855234388183685070992) (lf 131957033582760) (lf 14631256154) (lf 8855234388183685070992))) (node (node (lf 1187977) (lf 1044953874766020744) (lf 1085498367919390896) (lf 1187977)) (node (lf 1302559) (lf 6174572564) (lf 3277117) (lf 1302559)) (node (lf 102815948431523) (lf 140202833862815) (lf 10200743953) (lf 102815948431523)) (node (lf 466969) (lf 68727060930667) (lf 138553498501216) (lf 466969)))) (node (node (node (lf 565253) (lf 139100906021021) (lf 62129856929895) (lf 565253)) (node (lf 100615985504407) (lf 14027432139) (lf 139104060407996) (lf 100615985504407)) (node (lf 15100813469) (lf 990912328639266970) (lf 1089543) (lf 15100813469)) (node (lf 15906250925) (lf 1013430876934635680) (lf 17046839422) (lf 15906250925))) (node (node (lf 11342651529) (lf 5033730115) (lf 140203907735783) (lf 11342651529)) (node (lf 87421711769747) (lf 14027448523) (lf 3227907) (lf 87421711769747)) (node (lf 94569074278532) (lf 105181121531399715726917660) (lf 15704342533) (lf 94569074278532)) (node (lf 11745452199) (lf 60480052314150) (lf 128654135607336) (lf 11745452199))) (node (node (lf 1302663) (lf 15503777987) (lf 62129789829168) (lf 1302663)) (node (lf 6241394717) (lf 132506252353743) (lf 3162395) (lf 6241394717)) (node (lf 252227970163589156) (lf 6510338079) (lf 14630838362) (lf 252227970163589156)) (node (lf 499733) (lf 59380809154602) (lf 16107651184) (lf 499733))) (node (node (lf 10134659219) (lf 12175328513094859710530) (lf 2007251) (lf 10134659219)) (node (lf 4228112411) (lf 6308806678) (lf 3342663) (lf 4228112411)) (node (lf 129204361715875) (lf 1008928926708908190) (lf 1490961) (lf 129204361715875)) (node (lf 101717107875993) (lf 8389533805) (lf 138553901154406) (lf 101717107875993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134a307c4d300ad 0x402b84bb0a3a 0x184e14382488c23 0x97623f847d04ba) (w 0x185620a841300a9 0x185e268851b0a11 0x11c25b851b0989 0xfba30dc0010c33)) (q (w 0x230ec3a7051a 0x107c1de44b7896e 0x11c25e84c68c3f 0x152269c4d3098f) (w 0xfac1f881a30546 0x188610f86148547 0x1862311c34700a9 0x120a30cc001026e))) (q (q (w 0x33418d46258742 0x18a60be820c8c4f 0x13f2315c3f507b9 0xeea316c4d50a32) (w 0x18be12c82f9057a 0x139a318c14303e1 0x741d944e78a32 0x108c2544633803e)) (q (w 0x18de11080548c6b 0x12ba31cc3590955 0x75411c463b887e 0xbe415d84a68c7b) (w 0x190610d82068c7f 0x1382321c3ff0761 0xaf425444e18a3a 0x146c26f46458956)))) (q (q (q (w 0x191e20c805489bf 0x129a324c355094d 0x9541dd42b38566 0x19361ae84aa8c97) (w 0xef2327c151078d 0x108c1dd46518846 0x191e20b86468ca7 0x129a32ac41708f5)) (q (w 0x73411846578862 0xace15882b28cb3 0x13e232dc3ff0919 0x89c27cc4d70a2a) (w 0xfe429f422780ae 0x197e0a183cc8cbb 0x8ca330c121016d 0x1074253466383aa))) (q (q (w 0x199e13083c48ccb 0x1982334c3010739 0xd2431146618402 0x126424d82210c47) (w 0x19b6111849c8cd7 0x106420b862300aa 0x110c23c466f8cd6 0x19ce15482528ce3)) (q (w 0x18da33ac1fb03d1 0xa8412946378446 0x146c28046778482 0x136428885168a03) (w 0x186a21ac057086a 0x2341d884910322 0xbc4179824f049a 0xd4c180857907f2))))) (q (q (q (q (w 0x1b402680490646 0x164c2cd854f0a46 0x145e1fc848a8923 0x10842cb841b08ed) (w 0xdc42cf84a7083a 0x12c28b832b0b0e 0x164c2cd807b009a 0x1f403c839b06aa)) (q (w 0x83c11b441b8922 0x12de25c84b68923 0x162c25cc3330915 0x166c2c983f90836) (w 0x19e604782f28837 0x19ee03d8079046d 0x1612262c4c5008d 0x106c2c2c67b0436))) (q (q (w 0x50c12a83be8837 0x11e40b48275083a 0x1f403d807707aa 0x5a609783af0496) (w 0x11ea1dfc08f05e9 0x5a41f9867d87aa 0x71a0b4c07d00f6 0x13c60d4806d09e2)) (q (w 0x12ee25e84bb0001 0xeec22f823d09e2 0x5742a78523077a 0x107c1d7845f0316) (w 0x164c0b4859707ea 0x12f6269805682d3 0x16040a881fb02cd 0x163c097807b00ee)))) (q (q (q (w 0xfd41d7416982d2 0x13c61fc848c89a7 0x5a60b481350af9 0xef233fc3550631) (w 0xd742534681885a 0xeea342c4210d07 0x1241a74687885a 0x55c1e44689809a)) (q (w 0x1a3621084a68d17 0xe6a347c357070d 0x103423b469186e2 0x1a4e03e807b0872) (w 0x12429380830129 0x1a5e1f983b08d2b 0x19e42bc86950161 0xbea34ac07900ee))) (q (q (w 0xe3c34a8699812e 0x134024830d069e 0xbea186c3550646 0x1a6e04b869586aa) (w 0xbca34ec13503c9 0x1e403b80b10116 0x1e40f982388163 0x19e42bc469f80f6)) (q (w 0x1a6c19180b10d43 0x9d21c7c38f0163 0x134293826504a6 0x1f403b805d0aa2) (w 0x91c12182748aa3 0x1a6e03e80770aa2 0xeaa351c6250835 0x16021d5c00f0022)))))) (q (q (q (q (q (w 0x8e2352c0af03fa 0x1a4c353c3d70402 0x1ec03c83030836 0x1a8c1c7869b0162) (w 0xc3618684830162 0xf5c0b381ff0b01 0x4c09381290aa2 0xfbc2248207030a)) (q (w 0x125c349830307d2 0x12c23e841b0926 0x2c403d807700b6 0xe3c1bf8311061e) (w 0x12e186805900ba 0x12c1a9837106a1 0xe0a025c04d0092 0x17402c804b071e))) (q (q (w 0x2c631680568097 0xec2186c3f3075d 0xeac241430f826a 0xd4620f83ba8623) (w 0xfa21c7c423094d 0xffc24543ab88ae 0x164c21c84768907 0x15461ff83ae892f)) (q (w 0x122a316c3f50761 0x10b4253469b87ee 0x145427281148d47 0x1a82354c05709ae) (w 0x1a2634483230602 0x15e226ac4d500ad 0x12c42cf46a18602 0xfd40b483b08d57)))) (q (q (q (w 0x4d41da41698b26 0x11d421b85928d5b 0x1f403d83f307f2 0x1abe21f84ac8b27) (w 0x134344839d069d 0x12c03e80790092 0x13622484ac8093 0xe221a7c3e70419)) (q (w 0x954139468981ba 0xec2358c07d00ee 0x7c42c046b38806 0xf0417e8143012e) (w 0x1ac6178824b0d62 0x9d2349c6930835 0x1a4c178824b0d4e 0x1f403d807900ee))) (q (q (w 0x22c3524693876e 0xd7417d809705e6 0x1e403b86930b3e 0xc8c2c586b10606) (w 0x1a4e12a80490686 0x26c26b851509b5 0x6d41af84d780ae 0x18bc1e082fd05f2)) (q (w 0xc0c05386930776 0x153c03683230d62 0xd7e02483430b16 0x1abc2cb804d02d1) (w 0x138c08a404d8096 0x36c12d84fd0a32 0xe1c1c482af01f2 0x153c03682f905f6))))) (q (q (q (q (w 0x1342cf4169814e 0x934179816906ba 0xd0c2c5832305e2 0x1aaa026c58f0092) (w 0x9cc12a82f906ba 0xbc4026824b0606 0x162c03e80770646 0xd7c02580490686)) (q (w 0x165c1e78592809b 0x166c191848b07fe 0x904148404d809a 0xa4628d84d082d3) (w 0x12ba181c21b0939 0x27c0f5435f888e 0x136e1fb845c89a3 0x13f61a5834d00a9))) (q (q (w 0x123a28dc3a50d15 0x7a22c9c3390d12 0x21c188468982a2 0x81407582a2810f) (w 0xb9c23c42a3841a 0x4bc0e281668623 0x39c091468b88be 0x60c1024693820a)) (q (w 0xb5430b80568d4b 0x15c27c82288c2f 0x9e2114c425084e 0xc9c2454279807e) (w 0x1a9e094820489f3 0x4fa355c03f015d 0x3a404a46b1824e 0x47c11b40818102)))) (q (q (q (w 0x1ad61fb848c81d3 0x133235bc36505f1 0x123a266c0470a22 0x1aee19c86b98426) (w 0x12c235ec2cf0715 0xa4402b46bf86e2 0x38e071848e8523 0x152360c17b0409)) (q (w 0x81a361c40f0822 0x39c11a46c58216 0xb3614582cc8d8f 0xa2c1d0844b07d1) (w 0x1b2e14b845c8d93 0x1b3623982c308f5 0x12aa367c40d0935 0x9c33b46d186ca))) (q (q (w 0x5a615081688cef 0x1a4a040c0230101 0x9409d469380f2 0x4f6012813c8277) (w 0x94a09fc025027d 0xd40ad4253804e 0x506012814082b7 0x28a052c0330149)) (q (w 0x1e409140a38066 0xc601880408247 0x252020c07b03ad 0x1f417440958046) (w 0x99601b826483af 0x1ac2013c0270ce5 0x6401e42e9832e 0xb5603a82d4807b))))))) (q (q (q (q (q (q (w 0xb4a00cc0190075 0xbc12d403b80ea 0x51e016814684b7 0x71a04dc02b0135) (w 0x1c408b41c780e6 0x4560388114822f 0x13420e4c0730391 0x108c11442d383fa)) (q (w 0x625f80008453 0x11a25fc4cb008d 0x133c02344c98992 0x15e26c8056808f) (w 0x140a265c51d09d5 0x146400044cf8a3a 0x12fe28a84be8003 0x15a26cc5110a0d))) (q (q (w 0x13ec26e40578a22 0x13ae27d84f489bb 0x52023c4fb008d 0x18c00a40338066) (w 0xd601a801480c7 0x5201bc0370029 0x18400a405f80be 0x13d62af801480c3)) (q (w 0x5227dc55d0029 0x159400a45038aae 0x14462a980148a0f 0x5228ac5690029) (w 0x158400a45198aea 0x154e2b880148a3b 0x522abc5590029 0x2403540158ada)))) (q (q (q (w 0x2e005806a8013 0x1aa006c00d00d5 0xa401e406b8a42 0x660148018807b) (w 0x62014c06f0079 0x84018401980de 0xf601282e88063 0x13d2035c52700d5)) (q (w 0x14cc27d42e98a6e 0x13ee296850289eb 0x1442281c53d0a0d 0x150428a45078a52) (w 0x14562a685188a23 0x154a28cc5390a39 0x14bc2ab451d8a92 0x562a280148a43))) (q (q (w 0x4ea099c1330761 0x66c1f8413b832e 0x49c09d419787d2 0xdc01a83cc824f) (w 0x4ee0ca83ea806f 0xf120cdc041033e 0x19c1be43f18746 0x1941c1437d8702)) (q (w 0x180a1c0c2cb08ae 0xeba293c3ff07f2 0x42c067453787f2 0x15061fc86068a7b) (w 0xfa22a2c3cf0789 0x1b0c1f545498d86 0xfe42e745538306 0x17e41ab85ee8aaf))))) (q (q (q (q (w 0xd741b285e48ab3 0x7d42da45598ab2 0x157e270860e8abb 0x14122b0c32505e5) (w 0x93c17845658002 0x13922b6c3310ad3 0x15c608a84e5897e 0x126424e82230c29)) (q (w 0x157e2af80bc8aeb 0x34004800b05d1 0x1c41c542e98b0e 0x23c2b0458780ea) (w 0x1ac60a286108ce7 0x12f2369c1d308ed 0x131a36ac58d0ac6 0x17d236bc3350662))) (q (q (w 0x15a236cc5f10846 0xb140b443298652 0x1b7630a849a8db7 0xd20b0c65f02c1) (w 0xbca32fc00d0012 0x1b8619a86df8122 0x1b8e1d4817907d5 0xbda372c2b3070d)) (q (w 0x183c26286d7049e 0x6d40af46e78522 0x1cc0b246e9835a 0x71411c46eb80de) (w 0x17d421085f28ddb 0x1bc61ae82fa8ddf 0x1bd60f586f3812e 0x1b9237bc0a905f5)))) (q (q (q (w 0xdac32b46e586c2 0x18fe1b5863e8df3 0xacc19b85710715 0x131c30783610dca) (w 0x1bee00584fa8ae3 0x123237bc6f70711 0x102409946fd8812 0x1c06085831e8dff)) (q (w 0x3e408a82d109c9 0xc6208ac389070e 0xa6c22e44e58e02 0xee417c42d185a2) (w 0x1016202848c8773 0x100609a84010761 0xec380c0470a19 0x1c1621084a88e07))) (q (q (w 0xae017802b05f9 0xbf603c807d0739 0x15d436e822109f9 0x1f4025839e8dbb) (w 0x1baa025c2fd00f2 0x10ac25442fd826a 0x1d403984608dd7 0x15d41a686dc8e0f)) (q (w 0x1b7609a862c8aeb 0x45a34cc699016d 0xc8c17940df81be 0x1c262438484822f) (w 0x1c2e09081fd0171 0xe7a386c2e5073d 0x10dc1e3470f85ce 0x1c4e1b386568e23)))))) (q (q (q (q (q (w 0x2e2079c0f30449 0x3401947158242 0x40c30747178016 0x144238dc2b90e33) (w 0x194238ec3a3074a 0xd7401d471f8366 0x14241d782b9052a 0xffc383845d0522)) (q (w 0xbc254871f0206 0xeec21184a70572 0x84437e471f8846 0x2c00485188dfb) (w 0x6bc0b947218b16 0xe5e08283968e47 0x1c9610381990419 0x184612b82590c21))) (q (q (w 0x2ba393c1370761 0x8c0108119013e 0x1cae199848e8e53 0x1cb6127824d0c35) (w 0x1cc609b872f8122 0xfa2224c449095d 0x1c7c2814733881a 0x7540b74735802a)) (q (w 0x8e239bc021004a 0x44c1c647398242 0x6041f5473b85aa 0x1a5634a84b08e7b) (w 0x1cfe2148361094d 0x38607280e105e5 0x8123a0c08f022d 0xddc25847438436)))) (q (q (q (w 0x1d1e19984828e8b 0x9f23a4c20f091d 0x1d3615b874b847e 0x8e01180210e29) (w 0xa6410a84bf09ed 0x5c33c82f501ca 0x81a38ac08f0a4a 0x2ee1ac83090176)) (q (w 0x122a202c2110809 0x1d3e20386ad0532 0x1d461078323091d 0xbc2046c08d05e5) (w 0x12ec38d47538666 0x1d5e0e084ae8eab 0x8323acc1310c35 0x6fc1f5475b8302))) (q (q (w 0x1d7e19582f28ebb 0x8c23b0c32b091d 0x12aa3b1c1fd0242 0xfa207dc0fb01fa) (w 0x8a3b2c3190596 0x7dc28340238602 0x1c00280030046 0x83c395476783e6)) (q (w 0x14ce10d85328ed3 0x1400187690a3a 0x100c00a4769800e 0xcd400084c90cc6) (w 0xecc179829d049a 0x5c0ec81db0762 0x7d429685250a3e 0x7cc0028003000e))))) (q (q (q (q (w 0x7663b385390ed2 0x147e145843b07d1 0xbea035c2cb00d5 0xb7c238452d86ae) (w 0x1da61b282fa8ecf 0x1d723b5c42d0951 0x1bd42a6475d8386 0x1dbe29c876d8a5e)) (q (w 0x7a425781c300d5 0x1dba035c52f0962 0x14bc394806b0046 0x14bc05181ea8e53) (w 0x14cc11a476f8006 0x14ce394876f0236 0x1ac394c10d03d5 0x1db4297806b8962))) (q (q (w 0x140a299c5330a72 0x5440a180150ca2 0xc012816b0e6e 0x14bc0108007000a) (w 0xc299851c8043 0x12a2012c007000a 0x13cc0e481ad0356 0x1bf435d815f099a)) (q (w 0x149400b81350e9e 0x28c08d8238802f 0x5c0af8539038a 0x7ac0f48143026a) (w 0x940ec852f0006 0x8c29c416b88b6 0x5ac0f48143002e 0x116c01281d90a5e)))) (q (q (q (w 0x8e3ae815a802f 0x14001801709f5 0xffc1874017800e 0x13ec00b8015004a) (w 0x5e00380050006 0x1cd20b5c71f0029 0x5c01083d507a6 0x9400380050006)) (q (w 0x5c035854c802f 0x10e425740178a5e 0x9635e82728043 0x1c52035c35705f1) (w 0xec417981930912 0x7ec27d813503ca 0x1c0028003011e 0xe00b81d90a5e))) (q (q (w 0x1cf2002c1090145 0x14a2003c3a1089a 0x14bc00b800303fa 0x5e0fd81ee8007) (w 0xd401981f10a41 0x7ec34441ad8006 0x40c984c88393 0x9340f280e10762)) (q (w 0x2aa070c2f5026a 0x2ae04c82fb01fa 0x3f60a286e90779 0x183c0af818f098d) (w 0x4cc30d41d98d62 0xb9c1e782748267 0x4cc07e81d88913 0x6cc3aa41338eb2)))))))) (q (q (q (q (q (q (q (w 0x12a41dd83bd047a 0x93430c41d9894e 0xd741c344cd849e 0x14a600185748a4b) (w 0x107421180370a05 0x14ce15887188a5f 0x14ba29cc365094d 0x3ac067452f8006)) (q (w 0x15d639882f28a9b 0x1b429184cd03c9 0x13341d846198a9e 0x1864107849f07e6) (w 0x148c33c832d05ea 0x23c34f854f00da 0x1f403c86908c33 0x1a2430c82e88d13))) (q (q (w 0xc042bc86790646 0x12c02d805900ba 0x188600186208c33 0x15230ac0030c29) (w 0xc31140558006 0x19be001866e8c47 0x191a31bc0030c6d 0xc36146478006)) (q (w 0xa8e00182a28d13 0xda27ec00309f9 0xc01a40378006 0x18e0018062806b) (w 0x17a019c0030065 0xc2a4405f8006 0x18600180608a93 0x197a2a9c0030aa5)))) (q (q (q (w 0xc335465f8006 0xe00187168cd7 0x141a348c23d05f1 0x15e4005800d0012) (w 0x2400685208a0f 0x12ba2c0c5810016 0x53c1e3469f88a6 0x126410f8646829f)) (q (w 0x3642af449d893a 0x366185830701fe 0x13f4323821d0935 0x342185c49d069a) (w 0x6ac37540e781ce 0xbe415d825a869b 0xfba15dc35d094e 0xfd41ed449d8306))) (q (q (w 0x1af611186148abf 0x1b0e02b84e9028d 0x994123824507d1 0x91e16a838a848b) (w 0x2e405b807f0149 0xfcc1fc849680ff 0xc7a132c07d00f6 0xccc34d4497819a)) (q (w 0x1bae23e84988dd3 0xba238ac32b0915 0xccc2c583710656 0x16602d805900ba) (w 0x36c02dc70105a9 0x84c07181e480bb 0xba6203848a81c7 0x82a380c3f90761))))) (q (q (q (q (w 0x103424c4717819a 0x1261a180488e33 0x163a350c3bf0d41 0x15f425383d30846) (w 0x15e40fb808f01c2 0x92c127830104ea 0x1b429185970d42 0xbe412a854f00ee)) (q (w 0x1e4024839b06aa 0x11da03bc04b00fa 0xd5403d80770cca 0x12403e80790736) (w 0x1da024c6190b3e 0x124025841b081a 0xc62024c6190b3e 0xaf422e4077851a))) (q (q (w 0xbb431342bd8562 0x2641b682fa8837 0x18660c684628133 0x129a313c1290419) (w 0xe6c30783550856 0xc8c19e833b098e 0x1b42918679080a 0x18fc2a7807d00f2)) (q (w 0x15e4024859b0132 0x11dc20e81d88d43 0x122c02683f30b1e 0x1ec036852305e2) (w 0x166c191854f00fa 0x13635085970092 0xfcc1ea830f0af9 0x129c20e847708f2)))) (q (q (q (w 0x165c026839b06aa 0x1f403d80790d42 0x166c02c8678809b 0x1342cf85790092) (w 0x1243a0839a8093 0x1262bc807d00f2 0x12602483010095 0x12e255810105f5)) (q (w 0x1362a7806d044d 0x5bc0b68125027d 0x4040db804c80b3 0xbec32684a70c7e) (w 0x126024858b06ba 0x10cc25481b30779 0x1b627581c6809b 0x165a03cc20f0cf5))) (q (q (w 0x1242cf83ff04ca 0x1ee00780948093 0x123203ec14b03d1 0x16142cd804900f2) (w 0x1e60c183ea8093 0x195a0a5c64b04e5 0x131c29941d986c2 0xd6e1ad82f884cb)) (q (w 0xda275c00b0cbd 0x124004800d0016 0x160428004806f 0x140a01bc667006d) (w 0x1240058009001a 0x153e1d0871c8a47 0x1c6a24ec3a90939 0x1d42994579805e)))))) (q (q (q (q (q (w 0x15f629d86d48a67 0x1ac22c2c0710d51 0xbc308458b805a 0x7600e84cc8b1f) (w 0x1c9a08ac5870229 0x12427544cd87fa 0x5b20e1c1c309d7 0x2428e416d807e)) (q (w 0x165e024800b001a 0x12ba2cdc1210739 0x113c256459f88a2 0x11f40c082a2895b) (w 0xaa41a942a38092 0x19dc190831901da 0xafc14f81d68553 0xccc19585e4853f))) (q (q (w 0x124004800286a7 0x192e1ff85de8c23 0x10d232fc1350b6d 0x129c18381b7056e) (w 0x5641e344358956 0x19ee0a686748ccf 0xe4408f868908ed 0xb3c22e46a18092)) (q (w 0x13f431b849e8d53 0x11cc23881d305ca 0x1b4c27e46b18092 0x8ea249c0490926) (w 0xf540b6423b83a6 0x1b560bd83ea82db 0xa260098289030d 0x2c004800d09e9)))) (q (q (q (w 0x7040c244f58092 0x1bea38dc3ef07d2 0xfaa37dc049001a 0x161238ec0490c2a) (w 0x1b9425580fb036e 0x1a0c35d83890cf2 0x7c2398c35d0666 0x4fa39ac4af0386)) (q (w 0x31402a413f8342 0x124102820702f6 0x188602486208e6f 0x15230ac0490c29) (w 0x12401840558092 0x188e02486228063 0x18da337c0490cdd 0x12432346378092))) (q (q (w 0x1a2602486888c8f 0x3227ec04909f9 0x124004400d8092 0x2e024800a8013) (w 0x154a2a4c0490a91 0x12433545538092 0xe02480028cd7 0xc2a294c0490a51)) (q (w 0x12435e430b8092 0x70421d86fa8093 0x13ea35ec3e907de 0x1af635e83a70752) (w 0x15237dc1770409 0x1523a7c21f043a 0x2a3aec219042e 0x874360417f82fe))))) (q (q (q (q (w 0x3141428054843b 0x7b2360c31b0632 0x7f40f541ed82a2 0x1dbe0dd80408edb) (w 0x18423b8c4c10051 0x14523b9c44d0896 0x127a3bac009001a 0x7ec0f647778c6e)) (q (w 0x137e26f80bc83db 0x8343628199030d 0x36c2c241998216 0x19a617386688ef3) (w 0x8cc11b81fd0245 0xd241a186410196 0x8e23bdc6230442 0x2c3ba477d839a))) (q (q (w 0x1de17580768eeb 0x29608480850149 0x1dfe02a82850a91 0x108c210854f0a05) (w 0x87c02a452f8a5e 0x182426986048a9f 0x1e0e10d84a08f03 0x17d23c2c30f0b81)) (q (w 0x17c23c3c60b06ba 0xd742fb478986ba 0x1504187478b8c1a 0x4d41d9478d8b8a) (w 0x18323c8c5c50f1f 0x4d42df478d8f1a 0xeba3c9c3b30a6e 0x1e223c0c7810a4e)))) (q (q (q (w 0x12ac25487870846 0x18141fa86088f2b 0x5f409647978a4e 0x181c269860a8f33) (w 0xbac17680628f37 0x1e7e23f84988f3b 0x177a3d0c5370a21 0x17fa3d1c5dd09a6)) (q (w 0xc3a3d2c605085a 0x21405147a787f2 0x1ea603483828147 0x1eae0b4824100c5) (w 0xb1424bc2ed092d 0x1eac18c42c58012 0x1b4c02a47ab8836 0x2c00487a08f5b))) (q (q (w 0x1523d0c597001a 0x113c16647af868a 0x154430642cd86f2 0x5ec1f7444f8c16) (w 0xc8c12582f08f63 0x17f421686028f67 0x108c21085fa8f6b 0x9c1ca47b58f6a)) (q (w 0xdec3d047b786e2 0x73c23b47a186f2 0xeca223c4470f73 0x155c1d747bb8cbe) (w 0xc27581f08f7b 0x5640f840038012 0x1f0622187b88f7f 0x1eea3e1c6770631))))))) (q (q (q (q (q (q (w 0x18423ddc3d50496 0x7ac0f4803302a6 0x7c4094805e8f8b 0x612064c1090192) (w 0x1c3a3d4c3ed0f52 0xb1c0b447c78236 0x1f263da84a6858f 0x1f2e3cb824b075d)) (q (w 0x1f3625a82c70631 0x7a40f881ff0145 0x9c3e140a3829a 0xe0518002829b) (w 0x1c6a0ffc7bb0f95 0x14c1f784e502fe 0x1b2401382530cee 0x192c1da47cf8742))) (q (q (w 0xf5a1dac5e10cbe 0x192e0ff87bb0f9e 0x171a3e8c3bf0b61 0x9c33b831f0006) (w 0x154400a400386f6 0x154600485970016 0xaa413582cd0005 0xe0ff864b04ce)) (q (w 0x6161f680690309 0x14f400783810f51 0x144029831f09ca 0x192e01382530cee) (w 0x148c005816b0ee9 0x113a0b5c0090b2e 0x108c2e847a9894e 0x113e3d4844f0bb6)))) (q (q (q (w 0x1f3c15480030c95 0x1f0a001c1ff0f76 0x168a154c02706e2 0x1f3c0ff437183ee) (w 0xfa40e083ee8c97 0xc7c051844e8f53 0x5ac1aa824b0cee 0x5341b7864b07ae)) (q (w 0x1eec00182a9004e 0x9b413583968147 0x9c05183730636 0xb2c18e40038006) (w 0xed2051c0cf02fe 0xccc2f8414d87a6 0xc7406485c682d7 0x19c0a6845706f6))) (q (q (w 0xfbc3d4871b0146 0x19dc028805307d2 0x1204176802704a6 0x1eec12581ff0006) (w 0x1eec12587a28007 0x173c26985d08147 0x3c375871a8193 0x144029831f019e)) (q (w 0xc01382530cee 0xa1412940a38146 0x28c03384e502d2 0xc013879f004e) (w 0x8dc10086928007 0x161c2c440278466 0x17cc30f85f08147 0x5360a981f0819f))))) (q (q (q (q (w 0x54e39087530b2d 0xc720bfc0eb0d8d 0xd20ffc4b5058e 0x5360f884eb029a) (w 0xc6c18f837902d1 0xaa61ae85d882d3 0xb1e0198035002d 0xca1cbc28b0ec9)) (q (w 0x1d4c2f943b5810a 0x1d4c2f8444f8c0a 0x129c227842d0bfe 0x5ae0b585fe889f) (w 0x165e30483330be9 0xeae3d483970755 0x21a325c15903d1 0x14f41c1800f030a))) (q (q (w 0xc6418f84e50702 0xfa43d48456810f 0xe0624e8063030b 0x2a21cc4390efd) (w 0x22c17a44578f32 0x1b1e02684bc8a7b 0x18c38dc05f0aa1 0x17c0a9472180c2)) (q (w 0x7fa02fc06100c6 0x115a0a9c0cb06f6 0x8320a4c00b0292 0x85c37d41ff8306) (w 0x52624081488df7 0x1ab23a9c30f0b85 0x147400a84fb07fe 0xc1258781093a)))) (q (q (q (w 0xf4c1e7867705da 0x13ee23f80030f06 0xeca28ec2ed0359 0xde4258412f825e) (w 0x54c28e812f0292 0xb3438d412f8496 0x92c097849d0f52 0x4be33b82ed0902)) (q (w 0xf5c09783810f01 0xbb424080030496 0x13ec133867704d6 0xc5431487a0825f) (w 0x1edc258843900be 0x9ac17684810496 0x9b4129805300a2 0x54e09a85c28293))) (q (q (w 0xf5412583b30f26 0x19241ca42cd825e 0xfa402f8515083a 0x4bc0a482cd093a) (w 0xbb424080030496 0x17e136867704d6 0x4be00a84d30a21 0x11fc001878300bd)) (q (w 0x115c0aa800a80bf 0x86c3534149874a 0xe941658781079a 0xc640a0812f0292) (w 0x14c1e9849709ca 0x92c129867704ce 0x4be1e7805f0006 0x5428a852f094d)))))) (q (q (q (q (q (w 0x52433b84968293 0x55615082528293 0x522129c05f0632 0x1124001825306aa) (w 0x32c1064149825e 0xf3c0a481830016 0xc09786c9000e 0x7cc0f78520825f)) (q (w 0x15201ac033006a 0xc6418d82a1018a 0x7be10d849e8293 0x125c030824b0f42) (w 0xc02f87ab0db6 0x99c351851484cf 0x1b6c24b85030a22 0x17c00187ab06aa))) (q (q (w 0x1d0c3e54267825e 0x1f341bc800b02fa 0x17c0b480cb04ce 0x17c3e6417d8006) (w 0xc563de85d2859b 0xb341bc835f0015 0x17c0b480cb04ce 0x5220b4c17d0006)) (q (w 0x86c3e541498df6 0x19d4064417d8006 0x99c125817d0d4e 0x32609783d70006) (w 0xc133805f0291 0x8ac3e283148293 0x3c227836f0e1a 0x92c10b805506aa)))) (q (q (q (w 0xc7c3c680c509ca 0xdbc227417d8db6 0x1a9c093812b08ae 0x1e34136817d040a) (w 0x32409782670496 0x52436d84e506aa 0xf540b4800300be 0x7bc00140c98192)) (q (w 0x1d6c16240c98192 0x222093c37b019a 0x80c1f74089821a 0x199428a412b863e) (w 0x14520a4c49707d2 0x562818015071e 0x3c400a80890589 0x8340bd818100aa))) (q (q (w 0x4ac18b81ff06aa 0x52418b8206802b 0x324001802106aa 0x1e3c35e408984a6) (w 0x81c36283e7019a 0xc1258089040a 0x1a941ea82530192 0x152044c0c90006)) (q (w 0xc5c106817b0432 0x52609582a10256 0x6b20b4c317069d 0x5260a48169092e) (w 0x5f624e831703fd 0x94c0be805f0291 0x22604480030192 0x55424b849f0e41))))) (q (q (q (q (w 0x324129817d0496 0x1c820a4c0890006 0x1d3c0be8015024e 0x56125812b0542) (w 0x18403184990aa1 0x11f40b4849709ca 0x5f40448149002a 0x17c001824b04a6)) (q (w 0x32001c0c9025e 0xbac27283970f52 0x17e16586d2802b 0x340ba81cb0349) (w 0x1d74009813d00be 0x9ac12883d500aa 0xbac18f84e5018a 0x543e580030482))) (q (q (w 0x4e00182410486 0x4e009821b093e 0x90400a87cb0f76 0x127a02fc0030486) (w 0x17c18f84e50a9a 0x90417580110026 0x90417583190006 0x73c11b40038006)) (q (w 0x8140dc82328027 0x18619985f280bf 0xa044c75d0411 0xe4c11b40038f66) (w 0x3406583208193 0xa1c006412785d6 0x4be1a087ae8257 0x18a09ec43d0e79)))) (q (q (q (w 0x9bc1cc406384ba 0x55609781498736 0xf820b4c09d0065 0x133c11e872304fa) (w 0x15e41d983fb0996 0x1c040ee84f082fb 0x7fe35d861a8397 0x1e4c12680e30c35)) (q (w 0xc3c09a8409080e 0x159c29f85bf03ea 0x72e0e580e38b22 0x1dac15c8103044d) (w 0x129c1de81450d0e 0x17fc30285c30f4a 0x72e0e5856f0b32 0xbf4187813502f9))) (q (q (w 0x1dac26681b30572 0x7d425383bd0d0e 0x6cc113417d885a 0xae4340876b0206) (w 0x10b4101c4a70d0e 0xc140be857b0aaa 0x5dc031852282fb 0x32c066862302ea)) (q (w 0x86c24f8207040a 0xfcc001866f0bb6 0x72c0be85bd061e 0xae4081858a80c7) (w 0xeec1de84a70952 0x5d609a83b3049a 0x144c20580430265 0x144a099c1f50522))))))))) (q (q (q (q (q (q (q (q (w 0x17720bec40b096e 0x5f40c4862303de 0xfcc1d9829b049a 0x14fc2df830f026a) (w 0x72c24380630ace 0x484334406388b6 0x72e15a874a82fb 0x85e1278407075d)) (q (w 0x131c10cc33d0d71 0xae4115c36d0c1e 0x4042c782f88483 0xc34001424385f6) (w 0x3ec1c542538496 0x131c286860f05aa 0xcdc174425d808e 0x9ae14282ac84cf))) (q (q (w 0x18da13ec3010b35 0x127c23f8319050a 0xa8620683430e32 0xbf2162c6230d81) (w 0xb412042cd83ea 0x18cc25283bd0776 0x8aa120c217009a 0x191410b804d0c66)) (q (w 0xf02174c6ff0482 0xba4016c02f005a 0x9341b68132805f 0x3f41d984310536) (w 0x54c0fa8175061e 0xf6422d82cd005e 0xab2017c02d0c66 0x4ce20782850682)))) (q (q (q (w 0x55602a811f02a9 0xb9c0aa84110da5 0xeba17ec41d05d3 0x10cc1de429d853a) (w 0x18a0a2c145061b 0xb541c6402f805e 0x123c28480dd05ab 0xd8c19982910ae2)) (q (w 0x904254431586c2 0xba40aa841d0312 0x15ec1aa82530266 0x142439d415585ce) (w 0x183c1488315098e 0x85c25c804d0812 0x16ec1b083630666 0x15542bd85c302aa))) (q (q (w 0x18c22d802f0a56 0x103c0018132805f 0x8dc3a8839a8267 0x10ec21e85230236) (w 0xb9c09982e908d2 0x17fc3c4835502ab 0x1b52017c063005e 0x17640ba82c5083a)) (q (w 0xd74337847d08fe 0x18cc1aa82a1081a 0xd742dd4175859a 0x1e241aa82a102ea) (w 0x18c1aa802f0542 0x58c1dc84a6805f 0x12aa039c06f00e6 0x5d631981638486))))) (q (q (q (q (w 0x1a243d64145828a 0xbc03981448543 0x4cc17e84a680e7 0x73c283414585ce) (w 0x47c38782390602 0x129c20e82a1068a 0x5141b9836f05ce 0x4cc03981f303f2)) (q (w 0x1ce017806305ce 0xbc253843302e9 0x1ce01780730146 0x14ac253843302c5) (w 0x102412e40a38af6 0x85c25c804d0cae 0x1cc05141338b26 0x8742a74073805e))) (q (q (w 0xd1c15640a38e6e 0x516206828505c6 0xe241c3818900b9 0x176191862305e6) (w 0x10c40b1c2af0775 0xbc41c3829500ba 0x10743dc405d8646 0xdcc1b784a70a46)) (q (w 0x12420bac2e702aa 0x11ac232848d0d42 0x5560aa817507e6 0x101c20481b704b9) (w 0x12e425384ab0dca 0x5542f8816b0b26 0x14ec2b1858d08b6 0x28c2ed41558bfe)))) (q (q (q (w 0x103400181450147 0x18c017807302aa 0x18e18785b6805f 0x1ce31181d30ef5) (w 0xa3428f813d024d 0xa1424e4127874e 0x4e40bc81a4827b 0xbe1ea802e8273)) (q (w 0x173a0a2c1e105e9 0x1c41c64017802e 0x1c5c28a407580ea 0x49e0bd81270dc6) (w 0x10f43ba80cb0415 0x1a24093817b0876 0x122a093c345025e 0x1a9428a41558a82))) (q (q (w 0xef20bac41b00ee 0x49c0aa41798286 0x7fa093c3230c1a 0x1bf41ea8791049a) (w 0x85c2b9854b0b3a 0x183409385f902ab 0xbc3068749005e 0xf543c641278646)) (q (w 0x1454207813c834b 0x106c0ba80770eba 0x178c0178127034a 0x6543bd4077805e) (w 0x86c24f82050c46 0xc3c1f985d50bc6 0xbc03b81278b8a 0x10f423b407787aa)))))) (q (q (q (q (q (w 0x4f60e783f30a82 0x1dd409e830f0b89 0x1dc1b7837305ce 0x55203bc02f0c1a) (w 0x183403b85f9005e 0x49a03bc3d5005e 0x81a017c077005e 0xba013c21b004e)) (q (w 0x5ac241402f87aa 0x4b203bc5fd0bfe 0x1bf411541278306 0x15ac2a185950862) (w 0x1bf4120412d8e3e 0x85c026812d0952 0x4b6017871f0b2a 0x1c7c2a185950485))) (q (q (w 0xbc096804d0956 0x12a40d986c2825b 0x143c19f413d86da 0xae409e4047808e) (w 0xf5c0ae86530ca2 0x182421185990ade 0x182209ec02f025a 0xbc096813d071e)) (q (w 0xd3414b8264825b 0x117c22e84a9031a 0xec30c413d81ca 0xa4428482170456) (w 0x122c246813d0856 0x158c1b6853b07fe 0x17f41c2836b0b1a 0x1bf42be413d8bfe)))) (q (q (q (w 0x10a410b82fb0202 0x129c25580e50856 0x17f41ff848b091a 0xbc096813d0bfe) (w 0x4f638f85f4825b 0x17f42fa87870265 0x16542a1856b0c12 0x1de38f80768267)) (q (w 0x1dc2ff878b071d 0x1de017812d0266 0xffc32181dd0919 0xbc03b860b0c1a) (w 0x4b6170826a80ef 0x52a058c42b0161 0xb3c099c42304a6 0x18420a5c42308ba))) (q (q (w 0x5241b783730efa 0xd0c09083010cc2 0x185a0a4c201007e 0xe241c6824f06c6) (w 0x2dc045811105ee 0x165419186f3016a 0x91413941558ad6 0x11fc1d58397053e)) (q (w 0x5ae00184a108fa 0xebc1b1824f04b9 0x22c1d881370dce 0x1854069811d0172) (w 0xfc0aa816b07e6 0x15ac2a185950402 0x10c420e81490bea 0x9ac39b41558866))))) (q (q (q (q (w 0x5d6069801c82d7 0xfcc30a83b1075e 0x1742ef816b031b 0x554137826d0f0e) (w 0x17d42b585430b2a 0x1e1c253405d8292 0x1760a4805d02ab 0xab416b86eb0309)) (q (w 0x1241a382850006 0x1a8a02ec05d0c6e 0x17430181490f0e 0x17601783d700ee) (w 0x59c161803d07d9 0x4cc0a1829f03ae 0x188c20a81d10ca2 0x524100803f068e))) (q (q (w 0x17401783d700ee 0x9cc12a86528267 0x11f423f83ab053e 0x52401f80030942) (w 0x17401783d700ee 0xfcc0a541338266 0xbc1eb803f0266 0x1204043413380ba)) (q (w 0xab416b818508fa 0x1241a382850006 0x86c31b82210446 0xf5c03b81490266) (w 0x1c5c2ec4049805e 0x36c08a41338a32 0xd7437882f30712 0xf430e813301b7)))) (q (q (q (w 0x10540e8813902ce 0x29c19186230312 0x1a2c1d8403d8402 0xf424f41338846) (w 0xf632881430c66 0xf431b834704d5 0x19440a1813307e6 0xfc024826f04da)) (q (w 0xf5c03b81490402 0x5a01ec05d005e 0xfd42f986f1012e 0xfc32881430266) (w 0xf5c03b81490402 0x5e01e805d005e 0xc8c311818901b5 0x444012403d8a76))) (q (q (w 0x25c17c80b704aa 0x47434c402585f6 0x1e2401280030c2a 0x5242f88201007e) (w 0x12613580a2804b 0x129c15d81010161 0xbd4126873f0f2a 0x185408e86ab0116)) (q (w 0xbec01e80970092 0x94137826d0f12 0x158c2c68201014e 0x960a485f10bfa) (w 0x157c346827b0cfd 0x1263c487c8807b 0x1dc0a48017004a 0x16ba00bc02f07ae))))))) (q (q (q (q (q (q (w 0x7dc2d240258cf2 0x19e41ae85a880bb 0xd0c0128423094e 0x5c03b802f0646) (w 0x2de03b87770163 0x11f42408783010d 0x21e13582d7030a 0x1440298285025a)) (q (w 0x1dc01780b1016e 0x1d042d540b18006 0x6141428776816f 0x4b405140db872e) (w 0x14c14280868267 0x2dc09980a300a2 0x5c03b802f0162 0x80c30140878006))) (q (q (w 0x1d52051c5950ad6 0x1a8c3b5824d035e 0x19e42d684d30c56 0x1c1c01686530ca2) (w 0x2c63da80a30c66 0x1dc19183430092 0x1260178087002e 0x1772051c7b50145)) (q (w 0x86c335847f007a 0xf63da80a3093e 0x159205bc7b502a9 0xac42af874b047e) (w 0x134c22e84a7052a 0x14ec2fe85fb07ea 0x1ed4024803d0ac6 0x1dc0178305010e)))) (q (q (q (w 0xa541578702807b 0x1c1c22e8653026e 0x108c31983b1075e 0x16540ba86148093) (w 0xebc1f983b10ad6 0xbc03b803d07e6 0x132411e8000810f 0xb440168653026e)) (q (w 0x18cc1d883af0e0e 0x21c099c4230092 0xf41f9861501a6 0x1b4286408780ee) (w 0x19440d482af0076 0x11422f845d0ca6 0x28c01dc0490086 0x1ed41f9815d070a))) (q (q (w 0xbc1eb803d010e 0xec19a80b08087 0x2dc3da815d0266 0xf41f980870086) (w 0x5e01783d7002e 0xee1d8801d075d 0x176c31080c5040d 0x1dc00b803d0c2a)) (q (w 0x1d2c26785328087 0x12a414a82b3069a 0x117422f855f0d1a 0x10c3da85fb075e) (w 0xfcc00b85630bfa 0x5e0178305007a 0x1dda01ec4d909e5 0x10e1a18003025a))))) (q (q (q (q (w 0x1e0c23e847f01b5 0x10e0c68042808b 0x187c22f81a90b1d 0x181c1fa841f06a2) (w 0x7dc04780ab0086 0x1dc1eb81490b66 0x182c2b9854b0b3a 0x10e00b8601005e)) (q (w 0x186a024c11505f5 0xbcc12680910ada 0x152c2ce806d85e2 0x6242fc83230ae6) (w 0x1142f140878c46 0x5c03b802f010e 0x6a422f40438086 0x10a022c427077a))) (q (q (w 0x15cc2ce8077031a 0x12dc2774043802e 0x117c126818b038e 0x152c31680450f36) (w 0x181c20f83f50ae6 0xf5c0ae80430c16 0x5e01780170c02 0x52017c4b70ee1)) (q (w 0xe6a00ac3a7051a 0x1843024043823e 0xf743a683de80c3 0x81426281710a02) (w 0xa6410780e50322 0x13c41fc8701003e 0x8c203bc5170a6e 0xf40e3408783a2)))) (q (q (q (w 0x19c0328454807b 0x2ae14c829c8147 0x72058c62d0bbd 0x108c30640b78122) (w 0x1bc42f940db8c12 0x4b604080ae822b 0x17dc2f8813d0bf1 0x4f61ae86a28267)) (q (w 0x1d2a073c10501cd 0x1a414441498526 0x55614981ca8297 0x1df20b3c3a90aa5) (w 0x1064369416b83f6 0x616192868e82eb 0x9a0c5c0650331 0x7c2ba4027839a))) (q (q (w 0x38631980e0831b 0x1b7a0c8c4030e4d 0x15b40c884c70dae 0x69617186548333) (w 0x6a62ee859f09e9 0x44e19a81130711 0x131400c813102c9 0x95c1dd40198982)) (q (w 0x59639281868263 0x13ac30881f10b01 0x1ec41898208835f 0x5060d081408397) (w 0x6862e783f50ba1 0x14fc2b385910979 0x1e74019814c83f3 0x6e4102414d85d6)))))) (q (q (q (q (q (w 0xf240e183c483ff 0x18540bd81ca8387 0xd1c3a786230692 0x80e37785f88397) (w 0x19c175812b0631 0x98c309412b80d2 0x6f40dd83c68447 0x5960b2820c8377)) (q (w 0x5920dec195030d 0x5641e5416580ca 0x53e226814e8457 0x3211ec00503e1) (w 0x12d2111c3a30446 0xa541c342418146 0xeec2ff42438532 0x17cc36e85ba848b))) (q (q (w 0x50c0f885ca84a7 0x1612067c097019e 0x81212ec0f90152 0x1cd2132c21b0eae) (w 0x171a135c37b06f2 0xbec04b826b04ca 0x18c42e9426586aa 0x33c37485ff0c3e)) (q (w 0x1de2067c2fb012e 0xe24054825901f2 0x18417982fb05f2 0x33c2b385f30bf6) (w 0xbec12e838880c3 0x17f42c982f30c5e 0x15ac2fa85970c12 0x69c1aa826500c2)))) (q (q (q (w 0x1862cf835f0d3e 0xe1c1c482af04b9 0xbcc17c82fb0056 0x6ba054c3330b26) (w 0x12c4030837b06f2 0x33e12c835a80c3 0x9e2030c6bf00c1 0x68c11b41a785b6)) (q (w 0x4ec23941a3833e 0x7417a413b8822 0xb0c165839c84bb 0x5e030801684cb) (w 0x9ae1bf80610705 0x9aa136c4d705f5 0xc942fb4273821a 0x19c213cc3530bda))) (q (q (w 0xfe42f441bb8376 0x1504306427b8bda 0x175403085c88513 0x1d82149c35d06ae) (w 0x842f441df83be 0x4aa14ac0610bd6 0xccc306412b8582 0x13c0bd871c852f)) (q (w 0x241638580809f 0xc42004c00b001a 0x9da005c1d507aa 0x1282006c2e707aa) (w 0xc3426a42778c2a 0xbc214ec0010b16 0x14e42ea42438486 0xab61ba84ac8543))))) (q (q (q (q (w 0xac63a2859f035e 0x12aa159c2010c79 0x3215dc4a7036e 0x102006c301007e) (w 0xe842a442c3832a 0xb1e1d08710858b 0xe6a168c6370469 0x11040d742d785ce)) (q (w 0xf4416342e38886 0xb9423842e982a2 0x122c30642f7881e 0x6b214bc5f9052e) (w 0x1fa175c2ed05d6 0x60c105407f821a 0x27604e81ea85db 0x7aa17ec4230a71))) (q (q (w 0x58c22e430d83f6 0x3943964163884a 0x23c0fb83ad03ca 0xc56047840305ea) (w 0xc5e21d843d035d 0x9aa190c377035d 0x12bc05183338596 0xdd419043378962)) (q (w 0x484180839e8643 0xd3e19084b0867f 0x1c3a11dc2210475 0x13f21a8c3010242) (w 0x83c3b0423b8476 0x170c09785b9046a 0x74c11c43538476 0x1684090835106a6)))) (q (q (q (w 0x6743b781e886a7 0x4841a98239046a 0x7fc02043538b42 0x7fc0ca820483ff) (w 0x7dc1a941ff8462 0x16da118c1f30aba 0x123c088820f03fe 0x39a1a9c3270712)) (q (w 0xd6e32081ff013a 0xd6a1b5c333095d 0xd4c2e185b70436 0xd4e2dd85b906ae) (w 0x8c42dd87470b81 0x1a9400a803486b7 0x16fa1bbc61506eb 0x1842e285c10d0a))) (q (q (w 0x874311837686f3 0x190406280cd06f2 0x16dc1ad85c30436 0x16842ae81f306a6) (w 0xd4e11885bb03ee 0x17142dd85550e61 0x15741a980730b86 0x1ce11880610b6e)) (q (w 0x83c10d872b0b85 0xd6e11885bb0b6e 0x192c0f48157030d 0x170c03b85be86ef) (w 0x1de2bd86470d12 0x1842e286a30b79 0xc095847486f3 0xb8c01a814d0446)))))))) (q (q (q (q (q (q (q (w 0xddc0e98177035e 0xdd42df83790c96 0x81406280cb00ee 0xd4c039835b040e) (w 0x16dc0f9835d060a 0x16ec03085c50aba 0x15740f9809d0462 0x14b2001c1f70b42)) (q (w 0xc2dc876d012e 0x16ec2ae81f70b42 0xd7c1a740038462 0x15c1b48154806b) (w 0xad40b984ed09b2 0x160c2ad805680e7 0xce050803280ef 0x17d204ec4d1035d))) (q (q (w 0x342050c5f307ea 0x814106821f010a 0x28c22a87350382 0x28e25884af0596) (w 0xbca095c2930b95 0x3941c4414d83be 0xaec054415581ba 0x3bc0cf80548153)) (q (w 0x126c15582350466 0x52077c21b0606 0x61c07384130396 0x7ac03e8085035a) (w 0x65402a80ef08fa 0x8cc11a817f0586 0x1d0c320821b00be 0x2162ef85d1002b)))) (q (q (q (w 0x39e0d7844b006d 0x3c06840ef829e 0x34600880d0801f 0x6b2008c0110129) (w 0x3340d640838106 0x24e04981ac812b 0x6b2063c0c70359 0x30c0d640bf817e)) (q (w 0x33621b82c48187 0x9020a7c0c702c9 0x18405141658216 0x5de15681a88147) (w 0x67e33c8315061d 0xec41d984030e59 0x6a629885830ab6 0x6a42ad81e104b9))) (q (q (w 0x6a62ec85830dc2 0x6b62ec81fb0de9 0x11140f5810d035d 0xd7c25781fb0962) (w 0x6b62ef81ad0bc6 0x7943968193061d 0x12dc00c41cb83ea 0x160c2ad872d031e)) (q (w 0xec400cc24d0a62 0x156c1d981cb011e 0x1b840fa85310b06 0x6b42db865f0ada) (w 0x63e2ec85c70352 0x6a61b180fb0711 0x1b1a0d6c035031d 0x51c1e041cb842e))))) (q (q (q (q (w 0x160c03b858f09d2 0xa6407040778a62 0x78619e808c83bf 0xf5423d80e90c8d) (w 0x15a20f5c1d505ce 0x1d140bb40ab8156 0xc042d2417787b2 0x4840fe8238842f)) (q (w 0x171c33d80628447 0xd42ef83f5069e 0x5de0bb80638bba 0x23c17981df077d) (w 0x160c2ad805d03bf 0x171c0e485b70b4a 0x6ec17180368463 0x63a01bc47d05ce))) (q (q (w 0x192c073417782ee 0x11f411882d303fa 0xdc05841bb8b8e 0x6ec32f82d30bba) (w 0x63c2e381c90462 0xbcc39782f0806f 0x6ee09082b28163 0x22118c67b069d)) (q (w 0xbd40b5824b034e 0xc0416981210b6e 0x171c02e81f503b6 0xe3c2ef4009831e) (w 0x9941ce800b06aa 0xb84168405d85b6 0x17427a8729073a 0xba02ec1fb02d6)))) (q (q (q (w 0x23c1df80ad049a 0x156c08881210b4a 0x26410b402f8a62 0x16dc017807700ba) (w 0x1342e386f9031e 0x178c38485e10012 0xbe01b85db02ee 0x93c07080910031)) (q (w 0x77c18781350766 0x160c2ad8009005e 0x5741db83d68013 0x9fc06c40198012) (w 0x14141b486a30956 0x156c1268001053a 0x1c4c07e85310b06 0x5c2eb81ad0bc6))) (q (q (w 0x197c1d9829b076e 0x7d400c830f02ba 0xbf42eb40198012 0xf542ef83b7002e) (w 0x5dc2f1402f8012 0x6600c85b7005e 0xe4134877302c1 0xc04090870b0166)) (q (w 0x171c0c781fd05a6 0x3842ee85a50116 0x7d436e8401033e 0x14c42c1855b0cbe) (w 0x177c1e985b708fa 0x2400c85db079e 0x166c22383208013 0xed408480d08033)))))) (q (q (q (q (q (w 0xbc084800e805f 0xf3c16e8470805f 0xe619084b2806f 0x12a02ec3f90b59) (w 0x72c2fd404b86da 0x1de1fc84090b22 0x2ce25783330961 0xd7406cc3f90be5)) (q (w 0xfe420481f881c3 0x6bc0e7847281fb 0x586171876705c6 0x17ea0a6c32b0299) (w 0x1b3422c417787f2 0xdc0d7418f88e6 0xfcc17183cb02b2 0x3ca0cfc527079e))) (q (q (w 0xb5c23d819d0eba 0xb9c2448251046a 0x38425340f3879e 0x10fc0f3828901e6) (w 0xe8c1f883c9083a 0x41c08680330062 0xfcc28d819f013e 0x121c0e48527079e)) (q (w 0xa2407082fe813f 0x149c24382730d5e 0x1da413d40f3812e 0x1abc0e98289025e) (w 0x46c086839b08f6 0xfcc079816105ce 0x25c2438527079e 0x27e04f826104aa)))) (q (q (q (w 0x11c404f83c303e1 0x149c17383cf07e6 0xa2407082f8813f 0x364035827b00c2) (w 0x27e12a8487013e 0x149c1e7851b029d 0x3841fc85dc81c3 0xb8c11581ae81c3)) (q (w 0x149c1e7809f01c2 0x122412583be813f 0x29c018868301b2 0x10fc144841d0392) (w 0x149c12f83cf07e2 0xc8c3e340e1890e 0xc04138824b05e2 0x149c12f83cf05ce))) (q (q (w 0x38402e868301b2 0xa2420e83a30386 0x97c1e783f1087e 0x27e04f84870a4e) (w 0x27c070c441006d 0xc2204fc52707e6 0x35e197848f01ae 0x149a04fc09f0aad)) (q (w 0x199423940f382fa 0xdbc14481af039e 0x121c030801706e6 0xd54293809f07e6) (w 0xadc06b80fc820f 0xaec184830701fe 0xcac20384a70956 0xc0400c828901af))))) (q (q (q (q (w 0x121c083827b05ce 0x3cc1aa852707e6 0x3f604f817681e7 0x1da07fc2e70cf9) (w 0x27c07e802d0cba 0x107400b847080ef 0xda4254801784f6 0x5a083c3f30206)) (q (w 0x1dc08384a701ae 0x3cc02e83f303c2 0x121c14480fd0df2 0x5e29382e7013e) (w 0x19e203bc1d501fd 0x9ec079805d0656 0x5e243801700c2 0xc2407c84df0989))) (q (q (w 0xbec0aa838900ea 0xd5c193848f0326 0x101c243806104f6 0x17600b80d90cba) (w 0x16e2c9805b0715 0xa4419c850905a9 0x76402d83630396 0x374247405b809a)) (q (w 0x16c07d81cb0672 0x116c1fc84090b22 0x76432e84070a4e 0x121c02e828901fa) (w 0x3f4016801701b2 0xf040da83ba802f 0x16e34f834e805b 0x1bda02ec08f0b4d)))) (q (q (q (w 0xd9c253407586ae 0x9341d9409f8852 0x36606d85fe81af 0x36e2f584210bd1) (w 0x17ba06ec2550d6d 0x1c7c2f640f3895e 0x3f6325809c81f3 0x182c30683ff052d)) (q (w 0x16742b9801c81ff 0x17e2083c3af0762 0x6ba083c1070dc2 0x754111412f800e) (w 0x5560e88054829f 0x15ea0b0c34d038d 0x193a0bbc2cd0376 0x16442c683a107a6))) (q (q (w 0xb342bd84210846 0x5ac01c4193883a 0x1c1c20e81930b3a 0x15ec09081770b2a) (w 0x7dc2bb4039859a 0x167201cc57f0072 0x161c1aa84b106ba 0xe601c858902d7)) (q (w 0x15ea0bbc1930e0d 0x5ac2c482cd0462 0x15dc04780ac8327 0x15ec0378071029e) (w 0x5dc2ca406f859a 0x5ac2c4803900de 0x15201cc1930b3a 0x8040b6406f8186))))))) (q (q (q (q (q (q (w 0x7ac20b863680e3 0x75403840c380ee 0x5ae10d86ce80e3 0xbe201cc0390afd) (w 0xa0c02a416d8256 0x60c0bd80c70182 0x64e00b84f882ef 0x3ba0cec1b90585)) (q (w 0x8a2077c3d30742 0x162a0cfc02b0072 0xe426241a78072 0x6d601c84c6835b) (w 0x15a0dcc039097d 0x135202bc02b0072 0x183a0ddc02b0072 0x12da0e1c02b0072))) (q (q (w 0xac00041c78056 0x76e01584ba8003 0x6320efc02b0a65 0x720c6c0390056) (w 0x10d200ec02b0072 0xea0f3c02b0072 0x11a01dc0390056 0xac05b40478072)) (q (w 0xe40cc40b78072 0xac01c872c8333 0xac01c826c83d7 0xe4015829c83f3) (w 0xe401587588403 0xac01c8314842f 0xac01c80728447 0xe401581ca80e7)))) (q (q (q (w 0xac01c82268397 0xe401580b0844f 0xac01c806c8163 0xe60e381ac8057) (w 0x1962036c0170915 0xd3422f422983f6 0x9fc26781c28457 0x6ec27381468473)) (q (w 0x6ee21481c2828f 0xe2120c3ff0be9 0x3ac017424f8122 0x94626581c2805f) (w 0x2f2063c0c7040d 0x1ca41b540bd81aa 0x23c2d640d58962 0x5d60ba84fc84bb))) (q (q (w 0x13ca130c3f3061d 0x8440d6405780ae 0x7dc04781e5038e 0xcec2028038835b) (w 0x93404782f3067a 0xe6047853505ea 0x62e0c5862703e1 0xb61e0802d028d)) (q (w 0x89a0e3c181035d 0x62a132c1a90dca 0x111419982730216 0x9a625c85e48317) (w 0x9e424781e305e5 0x83c11a41e3890e 0x53c2f5865b0242 0x16e42e481f70b4e))))) (q (q (q (q (w 0x53e0f181f303ea 0x13f20f1c11f0d11 0x127c1d083eb032a 0x108c06d85ed0bce) (w 0x118c23083f307fe 0x127a0cac1c50bd6 0x1852136c34b054e 0x9c624f839b023e)) (q (w 0x9c427e804f0bad 0x12ac2f483550742 0x9c631a85e70e0a 0xb44119811f02a9) (w 0x7ec17081558c6e 0x47c10e805484f7 0x65436e82370bd2 0x17bc2eb821b04da))) (q (q (w 0x116c13d85b9095e 0x3e4136c5c9059e 0x8da07cc4af0bde 0x17bc167845b032a) (w 0x17b4257848d041e 0x344104419584da 0x65c0bd82bf051e 0xa9c097419780aa)) (q (w 0x47c08d819705b2 0xffc246820f032a 0x9b42f685d70742 0x136a07cc0f90bce) (w 0x116c07c85e901b6 0x12bc2f785ed059e 0x77c22e40f984da 0x6c4365812f836a)))) (q (q (q (w 0x1c14346821307ba 0x36c20286b50d36 0x14d42f483f701e6 0x8ac09740f388b6) (w 0x14d425384a90d96 0x1d8c01c85a6825f 0x17240e48205033a 0x108c2f3820f08b6)) (q (w 0xe6246848b025e 0x6bc140814b00dd 0x1be0c0817b02ee 0xe62eb83ff0071) (w 0x196a079c2b101e5 0x101401c414b8426 0x3cc2f780398296 0x52e0fd85c881e7))) (q (q (w 0x47c0bf82370336 0x81c27e849f0c2a 0x116c10d82a3009e 0x3cc2f6852908fa) (w 0x6c403941778bae 0x4dc138855f0c56 0x36c1d884d3094e 0x86c25785ef07ea)) (q (w 0x17b40bb85e90bae 0x1ce22d80f901e6 0x5d424f80430c8d 0x1ddc23780c881b7) (w 0x3a2064c2e50d62 0x36c064864708da 0xe6c116847681b7 0x18dc1a582e5082e)))))) (q (q (q (q (q (w 0x86c2eb40db81b6 0x75418785b881e7 0xfcc323811f046e 0x1cc2f58175093e) (w 0x11b411b40f981e6 0x3cc07c80c90722 0x32603985eb01b6 0x4d40f282ef0765)) (q (w 0x11dc0ea85b9091e 0x17ac06485ed029e 0x17b207cc20f00e6 0x3e41f980c9091a) (w 0x1d742eb40f9841e 0x1cc2f580f905ca 0x4c0f1847681f3 0x7a42e44175839e))) (q (q (w 0x11dc01b822f02b6 0x47c08d8689035e 0x1cc2f5800b05ce 0xe9c1da81f0806f) (w 0x1724103806f07d2 0x1a5c0a186a5040a 0xdc11b81c502be 0x175c2f486a502ea)) (q (w 0x2c2dc81350f4e 0x3242f6814f05ce 0x2e07c80730bd6 0x19e42d387630b91) (w 0xc8c27e822103a6 0x1ce079849e806f 0x19241cd4037806e 0x10fc17185ef0236)))) (q (q (q (w 0x326173800b083a 0xcec19e82170359 0x107429a813105e6 0x16e42d3805d0016) (w 0xcfc01b85ed00ee 0xde06485e705ce 0x17ba02ec6790b4d 0xc0400c8355094e)) (q (w 0xb9c005841d02fa 0x6601b832300ba 0x105c323863701d1 0x7741d8403788ce) (w 0xfcc01b85ed091a 0x4ba00cc00b0032 0x122c202848d0426 0x642f5800b083a))) (q (q (w 0x3260d184fc80ef 0x107406486a90735 0x17b400c85eb0016 0x582064c3f300ee) (w 0xaf408181ab00ae 0x1a3438284cd08be 0x47c30a85e90dba 0x17ac005841d0192)) (q (w 0xfcc03b85ed0032 0x52c376846080af 0x2c20e839b059e 0x8da03bc0190bd6) (w 0x1dc27e822103a2 0x1b7410e85e880ef 0x175c10d849f09fa 0x642f580770b72))))) (q (q (q (w 0xc8c02e407780ae 0x15c03980770242 0x1760fe80fc80af 0x17ac02b80390bd9) (w 0xf40a440398032 0xf6c22f8163008a 0x64436e83f509a6 0xe425885ee807b)) (q (w 0x179c01e85e88073 0x1074190845308a2 0xe400c85eb0016 0xe41aa86648033) (w 0x2e00c85ef0016 0x66102802f0419 0xbe080810305f5 0x2cc08586410bad))) (q (q (w 0x17b201cc4b10016 0x18ec2f580390906 0xe6005803904f2 0x3a01ec5590955) (w 0xffc134400f81d6 0xf640c540458016 0x172414a84af0962 0x15e02285eb0016)) (q (w 0xd8c07d850b048d 0x99c37e81cb036a 0x15c2f786bb03b2 0x2c2f28535008a) (w 0x458bae 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26642759684),(1,11274756136),(2,10403119255),(3,1062978720179380399),(4,2007226),(5,15101280346),(6,1085491218543354009),(7,981888633555632283),(8,13087506581),(9,132503769047200),(10,1139542659670933687),(11,15704498285),(12,119859318177943),(14,4630814748),(16,17114734827),(17,71335294362929935181734050),(18,131951596798044),(19,1139533863577837737),(20,17717067785),(21,53332488323076),(22,463913647270592542),(23,516127),(24,11275534473),(25,873798943896756375),(26,17114734817),(27,1139543212916842721),(28,140203236474970),(29,884764),(30,1144037465285189694),(32,1080961229026328744),(33,1013431976714698909),(34,119855156879450),(35,307038147393944822736010575876),(36,279803768798023838098937544708),(37,1040415),(38,8523669551),(39,9335124487216131694765),(42,13691617436),(44,8560118009301235474568),(45,17114652897),(46,127007418933401),(47,103366643876015),(48,2089179),(49,140203437859002),(53,6510305350),(54,15704498268),(55,8670884048183659610267),(56,132502493905049),(58,436899747496927253),(60,8781713157805590405283),(61,10940022933),(62,101167352062115),(63,552186546304760354808939077768),(64,1269909),(65,116011497177237),(66,139104328548464),(67,846777896626626720),(68,112162736783514),(70,6174253081),(73,873787398689071253),(74,986394983572717723),(76,8523079705),(77,152834129723415),(78,927842690590425241),(79,69826572410959),(80,1080992568462647392),(81,77078356133926475786576055),(82,12215083159),(84,69827377766494),(85,77),(88,6174375940),(89,17114595486),(91,4630814741),(93,6936818014670608367707),(94,155033153003541),(95,873787398823321755),(97,139104395993257),(99,873801694353571999),(102,1085496718316355740),(103,6913007695),(104,981891931754954907),(106,140202766434487),(107,548900),(108,9372081028507380973679),(109,1139543212849635550),(110,13355704411),(111,1297089475482230814),(112,132506990731471),(113,128654135763050),(115,8671014676765800251550),(116,123707676033181),(119,129208119795870),(127,1144052859925168254),(131,139653010145388),(137,53332622417945),(138,1053965466630701078),(139,1810452),(145,1008894837821505688),(147,8670987630974753603747),(149,15033876575),(150,6789122480287914311816),(152,7382818883),(153,9372081028507381792864),(156,71335294173751263377039523),(157,8892402629447505428653),(158,69826169856097),(159,12684927138),(160,12684951717),(162,557093),(163,351306062387011614),(166,1024091),(169,138549740404773),(170,1139534414474576041),(173,1035923583082487970),(178,9408920470160737034395),(179,8892402629444485013660),(180,873798943896707223),(181,1139544862318485691),(182,15033876550),(188,11208081511),(194,6510305360),(198,6174580773),(199,628946386445522133719029514414),(200,925741),(201,128651249852507),(204,216061618954244),(207,508967787700936734),(208,131957100298349),(210,1139543212446818480),(211,31132717844412317951049732),(212,69825498677279),(215,13825851550),(220,1805985234970443780),(221,14462819373070820950046),(222,1053939631262097570),(225,215509513912350),(227,1058459174680486046),(228,15503646889),(235,1080987069898670284),(237,26374324228),(240,8388845593),(243,314470623812604961912907325470),(245,37936104177668),(246,127005875314838),(247,139104060407995),(252,423381249013563416),(255,8855283934927217033376),(256,38387195153360718034878468),(257,9372026982012914884704),(268,1024029),(270,139103993028781),(273,508966687517908996),(275,42885181718558),(276,846777347005030560),(280,140202833535145),(284,32039412254177979615526942),(285,9335137992517120098464),(286,100616455282840),(288,1080987064260730976),(289,53332622934093),(290,1135033558256959558),(295,342309858516836356),(296,164382223220766),(297,1053965469382221920),(301,1468229558850871362),(302,128653061865493),(304,1941545),(306,572010485164531758),(309,123160269275294),(313,123160269275287),(315,9335151508813493272732),(318,123709957996697),(335,131956429430987),(336,139650191442011),(340,123157785600095),(344,17114685665),(349,8523595823),(350,62129655504975),(355,1085496718383702182),(361,12282224793),(363,1085491220154384544),(372,1085496718316200105),(373,14698569890),(374,1058449279075770522),(379,8892402629447505420493),(382,69826572509275),(389,1139544862318403771),(390,12282306710),(391,884777),(392,1085498367651094704),(395,132507192090782),(400,140202833862830),(404,745549),(409,131406673731742),(411,1148549862080168160),(424,132506252443801),(431,17114734767),(440,12215058489),(446,139653010940122),(455,69826572509278),(548,17114685671),(585,76473598080719780161757392),(590,1062978718233223331),(614,876589),(617,7584178244),(622,3350807),(624,3219739),(636,68726725288027),(638,139103322218668),(658,69825498677328),(660,139104597401825),(662,6510305302),(668,8523726939),(670,1220676),(674,1085498367583994054),(684,139653010899039),(686,12215189561),(688,6510305300),(719,17114685615),(778,139104127639708),(786,134156191064274),(789,62129789820970),(790,7584178212),(791,843855),(793,5),(794,69826572509246),(795,16980213949),(796,69825498669118),(797,17114734823),(799,1040463),(800,16980074650),(803,139104396091548),(806,8523620414),(808,69826572509222),(815,12483624997),(816,8302007703607811686536),(817,132503769120937),(818,16040058974),(819,8781695141208057634991),(822,139104597278877),(825,6510305305),(828,753689),(833,8523726945),(834,69826572542049),(836,132507057873052),(838,69826572542046),(840,6308798531),(841,123156108107928),(842,2088982),(843,1941540),(846,32989107265556),(847,17114652847),(850,129205234262179),(851,103366643736739),(853,6789163015433339715732),(857,7583670308),(866,122608164495519),(872,8523571262),(876,8855473106448706035808),(878,7584178217),(879,753693),(880,794653),(888,8523620374),(892,8523669583),(894,1024045),(898,69826572542014),(905,69825901322319),(906,8389492827),(921,9335137999664885547210),(922,1148531166959354006),(924,123707407597721),(927,69826572460111),(929,16980074666),(935,139101912670395),(937,138549740404844),(942,13691756731),(943,8389353492),(948,8523571222),(950,12282175638),(962,131952670539884),(965,1144052858850607199),(971,138554573144173),(984,8707921672961711890605),(986,1080992568865448047),(991,127005875363990),(992,1085497268072218799),(996,1080992568865448030),(1000,138548666662980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2193799,get4 s2193799 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2193799 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xef40cc81b30385 0x33c29a802f033e 0xcca02bc00b0bca 0x86c25884af0d8a) (w 0x1cc01e85ee80e7 0x175c02285ed00ae 0x80201ec00b0bd6 0x16e417c825704b2)) (q (w 0x14d4082823703aa 0x1cc2f785590436 0x1142f685d7007a 0x86c10380f70016) (w 0x15e02285ed0bae 0x17942f7813d0bd1 0x1bc39940778016 0x5ac352831708fa))) (q (q (w 0x15c103820500ee 0x175c01e80730436 0xf600580450bda 0x2c1aa84b10ab1) (w 0x12c31f8226808b 0x179432680578576 0x12c42f780450016 0x11401c837c808b)) (q (w 0x2e005803d0bce 0x49a01cc3a900f1 0x9440b9403d8752 0x1de030800a808b) (w 0x83203cc17903e1 0x17c2007c205001e 0x3261de85ff0326 0x12bc39a81c10031)))) (q (q (q (w 0x66032806900c2 0x640f8830d02b5 0xd420e80c88033 0x3c0858165096a) (w 0x2c00c8129041a 0x3e0f8814300c2 0x1e1412984f90ea5 0x1e5c030800b0642)) (q (w 0x3c0f8815902a2 0x3e007863b0962 0x3e00780970d29 0x2a00cc31d0015) (w 0x60c03740618632 0x1a601a807280cb 0x39a00fc01f03d5 0x6c127406f8742))) (q (q (w 0x2760fe809c8037 0x3a064c1fd03fd 0x6fc0ad86410892 0xc340f8820d0252) (w 0x33e175800a801f 0x2a073c2850015 0xa2c00540eb851a 0x3e61a0800a81e7)) (q (w 0x2a07dc3430015 0xdbc00540fd868a 0x49e1b9800a820b 0x2a097c3470015) (w 0x31400540cb8196 0x4f6189800a818b 0x2a0a4c3490015 0x254005414b850e))))) (q (q (q (q (w 0x53e18d800a812b 0x342005c31f0015 0xd7405440d1860a 0x7cc39c83708153) (w 0x13fc26e809a82a3 0x23204dc2af04b6 0x4bc31b408d866a 0x81a0acc49b0932)) (q (w 0x9c0c741618196 0x4bc02a416383aa 0x8cc35381bc82cb 0x17e10281e900be) (w 0x5920b9c74f0941 0x6c402241658292 0xb7c082839a808b 0x3e407e8054820b))) (q (q (w 0x3f608481f081f3 0xbea001c1f50005 0x4261c280970256 0x2d404081850031) (w 0xfc0e6805904de 0x6bc1358053054a 0x15741b881f303ae 0xb3c1c2829f0212)) (q (w 0x444096801880a7 0xd74292838b0646 0x7cc0c280770baa 0x15741b8803f00b3) (w 0xb3c1c2829f0212 0x62029c0530582 0x16404b80a50a5a 0x614005405986e2)))) (q (q (q (w 0x2bc03d80110106 0xfc02c810d0216 0x4640eb8051054a 0xb3c14f805300ce) (w 0x15741b8838503e6 0x146062800a8023 0x1aaa029c0ef0b99 0xe2404580970222)) (q (w 0x15740f982f305f6 0x1fc13e405986e2 0xfc18086610242 0x19e1b8855d03e6) (w 0x744078875d0449 0xb840aa8151046a 0x48418080670172 0x19e2ae803f03e6))) (q (q (w 0x172c095832500b1 0x1661b8807700ce 0x5bc092813f0cc5 0xf54038803f03aa) (w 0x1c62ae837103e6 0x1aaa03dc12b094d 0x9d404b824b0a7a 0xfc0f980110de2)) (q (w 0x1c42e585d507a6 0x1641b880670aba 0x4412a816c8023 0x1ea008c37100ce) (w 0x175400885cd0846 0x17441b8806700b2 0xe3c029401180e2 0x17542ae86850b9e)))))) (q (q (q (q (q (w 0x1c42e885cb00b2 0x19c09580110232 0x39c030401186e2 0x24c075800a807f) (w 0x31417680f5019e 0x127a029c11d0292 0x39c02a405981f6 0x10ac0dd406187d2)) (q (w 0x6bc3ae80c680cf 0xfa407980eb01ce 0xe600383a10072 0xcc410a81b909ed) (w 0x5840d74071866a 0x86c01c80070896 0x1ec409e8088800f 0x254105403982f6))) (q (q (w 0xfa201cc039074e 0x25203dc0eb074e 0x1ee062807b02ce 0x6dc03fc04b044d) (w 0x18aa040c4ab085e 0x32c18b4045808a 0x39c005807b80f6 0xb612a802c8017)) (q (w 0x108415e81030089 0xbb2022c68d0e0a 0x18540304083818a 0xf8c23f817280c3) (w 0x32c00c814f01ce 0x66226844b035e 0x64044c127035d 0x81a00cc44d0896)))) (q (q (q (w 0x18410f808b818a 0xe8407d8019009e 0x186023818c8033 0x22a049c4cd0089) (w 0x22e1858647092a 0xec41d780d30039 0x6a00ec3f30c8e 0x45c1788189049a)) (q (w 0x1b7a00dc32309fa 0xecc00f80a5865a 0xeca057c135099a 0x6a05ac01f028a) (w 0x35c100401b8652 0x11602285f28173 0xd8425481b3044d 0xfa063c65106c6))) (q (q (w 0xaec03f403f825e 0xbcc05e830880ff 0x35e26680b4817b 0x81a075c3310485) (w 0x127406740ef8e9e 0x3bc09780e70016 0x8e2005c40d00f6 0xc1c15d8713047e)) (q (w 0x6a40f380eb05e2 0x39e192807b86b2 0x61403a86910135 0xbcc1ab806b0a5a) (w 0xea035c32505e2 0x35a01dc0a50342 0x197c3164075814a 0x642e3409b8bba))))) (q (q (q (q (w 0x81c060861481d7 0x24a077c21b093e 0x1754078c5cf0342 0x10ac11340f58ba2) (w 0x27c150804b0da2 0x175407a85d101d6 0x246048801e81d7 0x86c09a8697093d)) (q (w 0x2140fd85df0b82 0x24a084c0fb01eb 0x9842df409387ea 0x177410d81c9093e) (w 0x3ec086c0eb0126 0x2207dc0eb0212 0x6607d85290032 0x9207dc1c90005))) (q (q (w 0x3d4191808503fa 0xbc40c48090804b 0x43419184fd05e6 0x1852048c0eb004a) (w 0x127c3df804101d2 0x1060f6821b043a 0x6c3b480970bbe 0xd9403f86d08037)) (q (w 0x24400d809f00ff 0x171200cc01901d6 0x182c30386dd0392 0x1040fe80048037) (w 0x87427e8641002a 0x3ac00c801b0bc6 0x6e07885d08033 0x540a181fd0479)))) (q (q (q (w 0x17ec2ee86510c82 0x6400d80250126 0x17140fd80148037 0x175430586dd0bc6) (w 0x18200dc01b0c0e 0xebc1d880d3026e 0x86c02c83f30c2a 0xe1424380ab0012)) (q (w 0xbf42e640258a52 0x962e88633004a 0x7ec0c0815b0479 0x543a186a503fa) (w 0x2400ac21b0c82 0x6c00c80250a52 0x175400a85e2804b 0x5600c801b004a))) (q (q (w 0x1d0c27e80ef038d 0xf943a14019843a 0x86c250827700a2 0x74409c80388037) (w 0x4bc30a805502f6 0x33a012c21b0292 0x86c00d82770106 0x14407981ae8037)) (q (w 0x11fc30a802701de 0x9424f80250036 0x19a012c21b0037 0x1ec05e84a709c2) (w 0x172c19283590352 0xf6400a821b0036 0x176c21180c68037 0x6c2e340278bbe))))))) (q (q (q (q (q (q (w 0x28426680448037 0x1062fa80398be6 0xd742e8868d0b9d 0x6e00d80150082) (w 0x44c1d986b3003d 0x172c2d185b5026a 0x6e2e880150036 0x6c00a835d0b95)) (q (w 0x106111830e8037 0x14b2022c3250175 0x18e415d82270202 0x86c029405186b2) (w 0x1e30a800680a7 0xe3a028c09f00a1 0x1c2e68423018e 0x542e5805100a6))) (q (q (w 0x24c2e740078036 0x1e2e385d1000e 0xe3c0d98363044d 0x1cfc0e485db0ca2) (w 0x6cc08181468037 0x18d41de838f0df2 0x5740e485f10db2 0x86c022802480a7)) (q (w 0x9c00d84aa80c3 0x1c02980610392 0x10433c401b802a 0x18cc2d485bb0083) (w 0x16dc02085a480a7 0xfa4165803e8083 0x6bc30a8055074e 0x32c0628095019e)))) (q (q (q (w 0x6040328045007f 0x1904352821d0e86 0x18cc02980410436 0x61a00dc0150036) (w 0x1d0c114808700fa 0x7ec10d86410d26 0x10401387c88083 0x6c00380390392)) (q (w 0x1acc0384027802a 0x16fc34e813505e6 0x18cc243809304ba 0x6c01c80270006) (w 0x19401f401b802a 0x1a9410e87430302 0x1fa013c21b0c82 0x542ec80270c7e))) (q (q (w 0xfe02880268073 0x12ac15d802f03f1 0xfc39f80a70552 0xbe00a801b0072) (w 0x17643a1817107b9 0x542f982030142 0x1ed43418039805e 0xfe00381c9005e)) (q (w 0x92412584d30229 0x344131814b019e 0x25c0ab81690746 0x1db40f482d3023a) (w 0x86c32080c900ba 0x1a0a020c1fd002a 0xfc04d80410f6a 0xe4017801b000e))))) (q (q (q (q (w 0xbe33980268037 0xbc301808d01ad 0x6c2d785f50bbe 0x7f4042402f802a) (w 0x1e00d8007005e 0x178a00dc6e101ad 0x16cc3398027804e 0xbe00a80070bf2)) (q (w 0xe630383f5020d 0x1c00a860b005e 0xd5c0c88048805f 0x29c2a580a5064a) (w 0x542fc802f004e 0x182c01c80070c16 0x171a003c007002a 0x1da00ac00700e6))) (q (q (w 0x1c00a82b10076 0x8c40fd80d4802b 0x94a013c007002a 0x11241db807700d6) (w 0xb2c34f81af01ee 0x9c02d84b1095e 0x42c00785df000e 0x16c34f81af04e6)) (q (w 0x5425884af0596 0x19cc2d5400f800e 0x27403c80278be2 0x1dc158859f04e6) (w 0x12c425782cb083a 0xbe0078007002a 0xbc003800f066d 0x3c01780a300c6)))) (q (q (q (w 0x19b2003c007002a 0x56420c864702ca 0x5610d805e801f 0xbe2e3801d02c5) (w 0x198a01cc0e70b95 0x7541ea81a50c6e 0x171c01dc1fb000e 0xec22d8039004a)) (q (w 0x124a012c00707b2 0x640f782df0876 0x103401285290b8e 0xba012c03b000e) (w 0xec251800707aa 0xf12012c025076e 0xd7417c82550cca 0xe601d85ca805f))) (q (q (w 0x17341e8847d005e 0x1c01d8025001e 0x1b4415d8264804b 0xe4017c365064a) (w 0x22c02c4025804a 0x30c01240398436 0x9601d85d5000e 0x9401fc0690b8d)) (q (w 0x592012c0070076 0x48c0f7823703a6 0x31406581fd0c8e 0xee10d8641002a) (w 0x1c0058009001d 0x178c01785d88083 0xc5c01180fc808b 0x11f40768733019a)))))) (q (q (q (q (q (w 0x5ac0f786a500ca 0x11410d86410e86 0x94010840d0082 0xec0044023800e) (w 0xee0118007001e 0xd5c2ee80810a71 0x69a020c5d90bc6 0x16dc09883bd0c5e)) (q (w 0x3dc04e80270c66 0x2cc31d841d088a 0x94020835f095e 0x9e01d8023000e) (w 0x8dc09481d3030d 0x1434981f10026 0x19043a1801503fa 0x1c01180270436))) (q (q (w 0x175401785cb000b 0x1c002803f000a 0x172c00d85ce802b 0x2c0044005800a) (w 0x1c00a800f000a 0x11ac1648274800b 0x92c0098237035e 0xbd406d811f0182)) (q (w 0xc8c0f780370c8e 0xb9c047821b0cf2 0x2bc2d686410017 0x1772009c0250062) (w 0x4e0028013015e 0x942d080310015 0x9400985b70c82 0x8ec1a8400b800a)))) (q (q (q (w 0x48405785cf03fa 0x7ba009c0050016 0x7f411d85b7003a 0x2c09080130b6a) (w 0x22005c005004a 0x14005800f0072 0x13f421d804e8017 0x11f420681ef0032)) (q (w 0x1429480090a52 0xb5a002c0070016 0x2bc093811b01f2 0x11ec2e181af03a6) (w 0xfcc00b80e10f82 0x1e00282e7079e 0x1684004c1e1003d 0x170c2468211075e))) (q (q (w 0x7240038005061e 0x1c0718604800f 0x57a003c0050392 0x1c5400285c3026a) (w 0xcc08d810f024e 0x7141f98689017e 0x97c0a1815700de 0xb1c333847908e2)) (q (w 0xe841e782e70a8a 0x1c1748003086e 0x1e00285d28007 0x168c047800905e9) (w 0x1c00b848d0422 0x10c08280888013 0x73c02a80f9023e 0xb9c18882f70276))))) (q (q (q (q (w 0x2e21b83a1079e 0x1c2d1808f0ebe 0xd42001c0030012 0x39434e40098646) (w 0x2c41d9804705de 0x2bc18783fb07fa 0x142a385c302a6 0x140e485d2801f)) (q (w 0x42007c385001e 0x14302800f01f6 0xc004806c801f 0x33c3124003801e) (w 0x261e782c702ae 0xe8400480dd0a89 0xc30685d3086e 0x2a004c005090a))) (q (q (w 0x18ec0048003029a 0xa406f80ac8007 0x40ed84e30986 0x1be404c824d0402) (w 0x7dc04782f30fa2 0x142a385b10bfe 0x1bf410c80b48003 0x1832000c0010013)) (q (w 0xe1400280010012 0x54c05c40018006 0x2e00285470b86 0x2c0ae802d0019) (w 0x183400086f90096 0x2400280030bfe 0xe03a80768003 0x12aa000c0350001)))) (q (q (q (w 0x24306878b00ae 0x7c178400b800a 0x181419284cd014a 0x8400480050bee) (w 0x6000800b00ee 0x55c35281410079 0x1784312807f019e 0x24c31f86050392)) (q (w 0x424286090c1a 0x1a005c009000a 0x89a003c00b0012 0x129c02681030572) (w 0x18342ff84a9048a 0x24005c00501b2 0x1812006c001000e 0x2415880050006))) (q (q (w 0x2dc3594003801a 0xc942b082f10056 0x3403b8006801b 0xc2fb86090a8e) (w 0x1e00480050002 0x151c00680770015 0x1c00285f70c12 0x3fa004c0010006)) (q (w 0x1600281330152 0x1bf4245802b0481 0x1403b832b0c66 0x400380030012) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h26 h32 h42 h43 h44 h49 h50 h52 h58 h59 h60 h61 h64 h90 h95 h96 h100 h107 h114 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1799 100)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u25 := (R (R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61) u185 185)
  have u89 := (R u25 Z1216 25)
  have u27 := (R u57 (R u26 (R u25 Z1220 25) 26) 57)
  have u29 := (R u57 (R u26 (R u25 Z1223 25) 26) 57)
  have u17 := (R u57 (R u26 (R u25 Z1225 25) 26) 57)
  have u9 := (R u57 (R u26 (R u25 Z1226 25) 26) 57)
  have good : Claims4 f s2193799 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),(R u96 Z1418 96),(R u50 Z2765 50),Z4157⟩,⟨(R u65 Z399 65),Z1881,(R u121 Z2942 121),(R u65 Z399 65)⟩,⟨(R u7 Z703 7),(R u100 Z2267 100),Z3661,(R u7 Z703 7)⟩,⟨Z1045,(R Z2431 u107 107),(R Z3986 u27 27),Z1045⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u96 Z1522 96),Z2808,(R u70 (R u65 Z62 65) 70)⟩,⟨Z512,(R u70 Z1938 70),(R Z3209 u125 125),Z512⟩,⟨(R u96 Z784 96),(R Z2328 u125 125),Z3898,(R u96 Z784 96)⟩,⟨(R u70 Z1100 70),(R u121 Z2525 121),Z4015,(R u70 Z1100 70)⟩⟩,⟨⟨Z188,(R u65 Z1673 65),Z2838,Z188⟩,⟨Z609,(R u71 Z1993 71),Z3351,Z609⟩,⟨(R (R Z897 u90 90) u114 114),Z2357,Z3930,(R (R Z897 u90 90) u114 114)⟩,⟨(R u71 Z1152 71),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4044,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z309 71),(R u100 Z1778 100),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u71 Z309 71)⟩,⟨(R u6 Z650 6),(R u100 Z2048 100),Z3443,(R u6 Z650 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z2390,Z3964,(R (R Z975 u52 52) u148 148)⟩,⟨(R u26 (R u25 Z1277 25) 26),(R (R (R Z2726 u49 49) u61 61) u181 181),(R Z4088 u29 29),(R u26 (R u25 Z1277 25) 26)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1478 u95 95) u125 125),(R u50 Z2771 50),Z4163⟩,⟨(R Z417 u89 89),Z1890,Z3178,(R Z417 u89 89)⟩,⟨(R u71 Z723 71),(R (R (R Z2299 u41 41) u61 61) u173 173),Z3689,(R u71 Z723 71)⟩,⟨Z1057,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3999,Z1057⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1558 u29 29) u32 32),Z2814,(R u7 (R u1 Z89 1) 7)⟩,⟨Z528,(R u70 Z1949 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z528⟩,⟨(R u65 Z830 65),(R u42 Z2334 42),Z3904,(R u65 Z830 65)⟩,⟨(R u7 Z1116 7),(R u121 Z2532 121),Z4024,(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 Z271 70),Z1687,Z2843,(R u70 Z271 70)⟩,⟨Z619,(R u71 Z2002 71),Z3375,Z619⟩,⟨Z925,Z2365,Z3936,Z925⟩,⟨(R Z1187 u32 32),(R Z2644 u123 123),(R Z4068 u27 27),(R Z1187 u32 32)⟩⟩,⟨⟨(R u71 Z313 71),(R u100 Z1835 100),Z2892,(R u71 Z313 71)⟩,⟨(R u70 Z664 70),Z2061,Z3505,(R u70 Z664 70)⟩,⟨Z1000,Z2398,Z3970,Z1000⟩,⟨(R (R (R Z1370 u89 89) u95 95) u123 123),(R Z2747 u125 125),Z4135,(R (R (R Z1370 u89 89) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u26 Z1499 26),Z2783,(R u65 Z32 65)⟩,⟨(R u42 (R u26 Z440 26) 42),(R Z1901 u69 69),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u42 (R u26 Z440 26) 42)⟩,⟨Z739,Z2306,Z3756,Z739⟩,⟨(R u6 Z1074 6),Z2470,Z4005,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 (R Z1634 u95 95) 96),Z2823,(R u71 (R u65 Z115 65) 71)⟩,⟨Z575,(R u7 Z1967 7),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),Z575⟩,⟨(R u26 Z856 26),(R u42 Z2340 42),(R Z3911 u29 29),(R u26 Z856 26)⟩,⟨(R u7 Z1124 7),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z4030,(R u7 Z1124 7)⟩⟩,⟨⟨(R u70 Z278 70),(R u100 Z1720 100),Z2847,(R u70 Z278 70)⟩,⟨(R Z628 u69 69),Z2025,Z3382,(R Z628 u69 69)⟩,⟨Z933,(R Z2380 u106 106),Z3942,Z933⟩,⟨(R u96 Z1200 96),Z2680,(R Z4073 u27 27),(R u96 Z1200 96)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u100 Z1846 100),(R Z2906 u128 128),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z676 70),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3546,(R u70 Z676 70)⟩,⟨Z1004,Z2411,Z3976,Z1004⟩,⟨(R (R (R Z1374 u89 89) u95 95) u123 123),(R Z2752 u125 125),Z4141,(R (R (R Z1374 u89 89) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u96 Z1510 96),Z2794,(R u6 (R u1 Z36 1) 6)⟩,⟨(R u43 Z481 43),(R u6 Z1923 6),(R (R Z3205 u125 125) u128 128),(R u43 Z481 43)⟩,⟨(R u96 Z771 96),(R Z2323 u125 125),Z3854,(R u96 Z771 96)⟩,⟨(R u70 Z1091 70),(R Z2484 u128 128),Z4011,(R u70 Z1091 70)⟩⟩,⟨⟨Z141,(R (R u96 (R Z1638 u95 95) 96) u128 128),Z2834,Z141⟩,⟨Z579,(R u7 Z1976 7),Z3318,Z579⟩,⟨Z872,Z2345,Z3924,Z872⟩,⟨(R u71 Z1139 71),Z2613,Z4039,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z301 71),(R u43 Z1763 43),Z2858,(R u71 Z301 71)⟩,⟨(R u6 Z642 6),Z2039,Z3388,(R u6 Z642 6)⟩,⟨Z942,Z2385,(R Z3950 u27 27),Z942⟩,⟨(R u26 (R u25 Z1271 25) 26),Z2700,(R Z4082 u29 29),(R u26 (R u25 Z1271 25) 26)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u100 Z1851 100),(R Z2910 u128 128),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z691 7),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z3610,(R u7 Z691 7)⟩,⟨Z1037,Z2422,Z3980,Z1037⟩,⟨(R u60 Z1395 60),(R u50 Z2758 50),Z4146,(R u60 Z1395 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1462,(R u50 Z2766 50),Z4158⟩,⟨(R u65 Z403 65),Z1884,(R (R (R u121 (R Z2945 u89 89) 121) u123 123) u125 125),(R u65 Z403 65)⟩,⟨(R u7 Z706 7),(R (R (R Z2272 u106 106) u107 107) u124 124),Z3663,(R u7 Z706 7)⟩,⟨Z1048,(R Z2433 u107 107),(R Z3987 u29 29),Z1048⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u96 Z1523 96),Z2811,(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z522 u107 107),(R u70 Z1941 70),Z3211,(R Z522 u107 107)⟩,⟨Z787,Z2329,Z3900,Z787⟩,⟨(R u70 Z1103 70),(R u121 Z2528 121),(R Z4017 u27 27),(R u70 Z1103 70)⟩⟩,⟨⟨(R u6 Z261 6),(R u65 Z1676 65),Z2839,(R u6 Z261 6)⟩,⟨Z612,(R u71 Z1994 71),Z3352,Z612⟩,⟨Z898,Z2358,Z3931,Z898⟩,⟨(R u71 Z1155 71),Z2639,Z4046,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z310 71),Z1784,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u71 Z310 71)⟩,⟨(R u6 Z651 6),(R u100 Z2049 100),Z3471,(R u6 Z651 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z2392,Z3967,(R (R Z976 u52 52) u148 148)⟩,⟨(R u26 Z1281 26),Z2729,(R Z4089 u29 29),(R u26 Z1281 26)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1479 u89 89) u125 125),Z2777,Z4164⟩,⟨Z421,Z1892,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z421⟩,⟨(R u71 Z727 71),(R (R (R Z2302 u41 41) u61 61) u173 173),Z3690,(R u71 Z727 71)⟩,⟨(R u6 Z1069 6),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4000,(R u6 Z1069 6)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1625 96),Z2815,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z550 u44 44) u140 140),(R u70 Z1951 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R Z550 u44 44) u140 140)⟩,⟨(R u65 Z837 65),(R u42 Z2335 42),Z3905,(R u65 Z837 65)⟩,⟨(R u7 Z1118 7),(R Z2537 u114 114),Z4026,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z272 70),Z1693,Z2844,(R u70 Z272 70)⟩,⟨Z622,(R u71 Z2004 71),Z3376,Z622⟩,⟨Z926,Z2369,Z3937,Z926⟩,⟨Z1193,(R Z2645 u123 123),(R Z4069 u27 27),Z1193⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u100 Z1837 100),Z2898,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z667 70),(R u121 Z2107 121),Z3519,(R u70 Z667 70)⟩,⟨Z1001,(R u43 Z2399 43),Z3971,Z1001⟩,⟨(R (R (R Z1371 u89 89) u95 95) u123 123),(R Z2748 u125 125),Z4136,(R (R (R Z1371 u89 89) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u26 Z1500 26),Z2787,(R u65 Z33 65)⟩,⟨Z448,(R u6 Z1912 6),Z3201,Z448⟩,⟨Z752,Z2311,Z3810,Z752⟩,⟨(R u6 Z1077 6),Z2476,Z4006,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u96 (R Z1635 u95 95) 96) u128 128),Z2824,(R u71 (R u65 Z125 65) 71)⟩,⟨Z576,(R u7 Z1968 7),(R (R (R Z3261 u95 95) u125 125) u128 128),Z576⟩,⟨(R u50 Z858 50),(R u42 Z2341 42),(R Z3912 u29 29),(R u50 Z858 50)⟩,⟨(R u7 Z1127 7),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z4031,(R u7 Z1127 7)⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1744 u106 106) u114 114),Z2850,(R u70 Z279 70)⟩,⟨Z633,(R Z2033 u36 36),Z3384,Z633⟩,⟨Z935,(R Z2381 u106 106),Z3944,Z935⟩,⟨(R u96 Z1204 96),(R u100 Z2683 100),(R Z4075 u27 27),(R u96 Z1204 96)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u100 Z1847 100),(R Z2907 u128 128),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z679 70),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3550,(R u70 Z679 70)⟩,⟨(R (R (R Z1025 u5 5) u17 17) u29 29),Z2412,Z3977,(R (R (R Z1025 u5 5) u17 17) u29 29)⟩,⟨Z1375,Z2753,Z4142,Z1375⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u96 Z1511 96),(R Z2804 u114 114),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z495 u9 9) u27 27),(R u6 Z1924 6),(R (R Z3206 u125 125) u128 128),(R (R Z495 u9 9) u27 27)⟩,⟨(R u96 Z775 96),(R Z2325 u125 125),Z3866,(R u96 Z775 96)⟩,⟨(R u70 Z1093 70),(R Z2485 u128 128),Z4012,(R u70 Z1093 70)⟩⟩,⟨⟨(R Z163 u36 36),(R (R u96 Z1639 96) u128 128),Z2835,(R Z163 u36 36)⟩,⟨Z580,(R u7 Z1977 7),Z3319,Z580⟩,⟨(R Z892 u90 90),(R u42 Z2346 42),Z3927,(R Z892 u90 90)⟩,⟨(R u71 Z1142 71),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4040,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z302 71),(R Z1769 u36 36),Z2859,(R u71 Z302 71)⟩,⟨(R u6 Z644 6),(R u100 Z2042 100),Z3427,(R u6 Z644 6)⟩,⟨Z947,(R u43 Z2387 43),(R Z3951 u29 29),Z947⟩,⟨(R u26 (R u25 Z1272 25) 26),(R (R (R Z2721 u49 49) u61 61) u181 181),(R Z4084 u29 29),(R u26 (R u25 Z1272 25) 26)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1852,(R Z2911 u128 128),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z694 7),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),Z3613,(R u7 Z694 7)⟩,⟨Z1039,Z2424,Z3981,Z1039⟩,⟨(R u96 Z1406 96),(R u50 Z2759 50),Z4153,(R u96 Z1406 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1476 u89 89) u95 95) u125 125),Z2768,Z4160⟩,⟨(R u65 Z405 65),Z1886,(R (R (R (R Z2998 u90 90) u106 106) u114 114) u124 124),(R u65 Z405 65)⟩,⟨(R u71 Z714 71),Z2276,Z3665,(R u71 Z714 71)⟩,⟨(R Z1051 u69 69),Z2435,(R Z3988 u29 29),(R Z1051 u69 69)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1532 u90 90),Z2812,(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z526 u107 107),(R u70 Z1946 70),Z3231,(R Z526 u107 107)⟩,⟨(R u65 Z821 65),(R u42 Z2330 42),Z3901,(R u65 Z821 65)⟩,⟨Z1105,(R u121 Z2529 121),(R Z4018 u29 29),Z1105⟩⟩,⟨⟨(R u6 Z262 6),(R u65 Z1679 65),Z2840,(R u6 Z262 6)⟩,⟨Z616,(R u71 Z1999 71),Z3372,Z616⟩,⟨Z905,Z2359,Z3932,Z905⟩,⟨Z1163,(R Z2641 u123 123),Z4047,Z1163⟩⟩,⟨⟨(R u71 Z311 71),(R Z1798 u107 107),Z2886,(R u71 Z311 71)⟩,⟨(R u6 Z653 6),Z2051,Z3472,(R u6 Z653 6)⟩,⟨(R (R Z977 u52 52) u148 148),(R u43 Z2394 43),Z3968,(R (R Z977 u52 52) u148 148)⟩,⟨(R (R (R u26 Z1295 26) u58 58) u154 154),Z2736,Z4132,(R (R (R u26 Z1295 26) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1480 u89 89) u95 95) u125 125),Z2781,Z4167⟩,⟨(R u42 Z434 42),Z1895,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u42 Z434 42)⟩,⟨(R u71 Z730 71),Z2303,Z3696,(R u71 Z730 71)⟩,⟨(R u6 Z1071 6),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4003,(R u6 Z1071 6)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z1627 96),Z2817,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z553 u44 44) u140 140),Z1952,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z553 u44 44) u140 140)⟩,⟨(R Z840 u89 89),(R u42 Z2336 42),Z3906,(R Z840 u89 89)⟩,⟨(R u7 Z1120 7),(R u50 Z2560 50),Z4027,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z273 70),(R u50 (R u42 Z1701 42) 50),Z2845,(R u70 Z273 70)⟩,⟨Z625,Z2005,Z3378,Z625⟩,⟨Z929,Z2371,Z3938,Z929⟩,⟨(R u96 Z1194 96),(R Z2646 u123 123),(R Z4071 u27 27),(R u96 Z1194 96)⟩⟩,⟨⟨Z315,(R u100 Z1839 100),Z2901,Z315⟩,⟨(R u70 Z668 70),(R u121 Z2109 121),Z3524,(R u70 Z668 70)⟩,⟨Z1002,(R u43 Z2401 43),Z3972,Z1002⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z2750 u125 125),Z4138,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1505 u29 29) u32 32),Z2788,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z472 u90 90) u106 106),(R u6 Z1918 6),Z3202,(R (R Z472 u90 90) u106 106)⟩,⟨(R Z760 u32 32),Z2315,Z3823,(R Z760 u32 32)⟩,⟨(R u70 Z1086 70),(R Z2482 u128 128),Z4007,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u96 (R Z1636 u95 95) 96) u128 128),Z2829,(R u71 (R u65 Z126 65) 71)⟩,⟨Z577,(R u7 Z1973 7),(R (R (R Z3263 u95 95) u123 123) u125 125),Z577⟩,⟨(R u50 (R u26 Z860 26) 50),(R u42 Z2342 42),Z3921,(R u50 (R u26 Z860 26) 50)⟩,⟨(R u7 Z1129 7),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z4033 u27 27),(R u7 Z1129 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1746,Z2855,(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z638 6),(R Z2034 u36 36),Z3385,(R u6 Z638 6)⟩,⟨Z937,Z2382,Z3945,Z937⟩,⟨(R u96 Z1207 96),(R u100 Z2692 100),(R Z4076 u27 27),(R u96 Z1207 96)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u100 Z1848 100),Z2908,(R u7 (R u6 Z319 6) 7)⟩,⟨Z682,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3551,Z682⟩,⟨Z1032,Z2416,Z3978,Z1032⟩,⟨(R u60 (R u26 Z1390 26) 60),(R u50 Z2754 50),Z4143,(R u60 (R u26 Z1390 26) 60)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1516,Z2806,(R u6 (R u1 Z41 1) 6)⟩,⟨Z503,(R u6 Z1925 6),(R (R Z3207 u125 125) u128 128),Z503⟩,⟨(R u96 Z777 96),(R Z2326 u125 125),Z3868,(R u96 Z777 96)⟩,⟨(R u70 Z1097 70),(R Z2486 u128 128),Z4013,(R u70 Z1097 70)⟩⟩,⟨⟨(R Z164 u36 36),(R u1 Z1644 1),Z2836,(R Z164 u36 36)⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),(R u7 Z1978 7),Z3320,(R (R (R Z601 u5 5) u9 9) u29 29)⟩,⟨(R (R Z895 u90 90) u114 114),(R u42 Z2348 42),Z3928,(R (R Z895 u90 90) u114 114)⟩,⟨(R u71 Z1146 71),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z4042,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z303 71),(R u100 Z1773 100),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u71 Z303 71)⟩,⟨(R u6 Z647 6),(R u100 Z2043 100),Z3430,(R u6 Z647 6)⟩,⟨Z951,(R u43 Z2388 43),(R Z3952 u29 29),Z951⟩,⟨(R u26 (R u25 Z1274 25) 26),(R (R (R Z2722 u49 49) u61 61) u181 181),(R Z4085 u29 29),(R u26 (R u25 Z1274 25) 26)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1874 u5 5),(R u121 Z2932 121),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z695 7),(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),Z3645,(R u7 Z695 7)⟩,⟨Z1041,(R Z2429 u107 107),Z3982,Z1041⟩,⟨(R u96 Z1407 96),(R u50 Z2760 50),Z4154,(R u96 Z1407 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z1477 u89 89) u95 95) u125 125),(R u50 Z2770 50),Z4161⟩,⟨(R u65 Z412 65),Z1889,Z3158,(R u65 Z412 65)⟩,⟨(R u71 Z717 71),(R (R (R Z2297 u41 41) u61 61) u173 173),Z3668,(R u71 Z717 71)⟩,⟨(R Z1053 u69 69),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3998,(R Z1053 u69 69)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z1555 u27 27) u29 29) u32 32),Z2813,(R u70 (R u65 Z68 65) 70)⟩,⟨Z527,(R u70 Z1947 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z527⟩,⟨(R u65 Z824 65),Z2332,Z3902,(R u65 Z824 65)⟩,⟨Z1110,(R u121 Z2531 121),Z4023,Z1110⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u65 Z1682 65),Z2841,(R u6 (R Z264 u5 5) 6)⟩,⟨Z618,(R u71 Z2000 71),Z3373,Z618⟩,⟨(R (R Z919 u17 17) u27 27),Z2363,Z3935,(R (R Z919 u17 17) u27 27)⟩,⟨(R Z1184 u32 32),(R Z2642 u123 123),(R (R Z4063 u27 27) u29 29),(R Z1184 u32 32)⟩⟩,⟨⟨(R u71 Z312 71),(R u100 Z1828 100),Z2889,(R u71 Z312 71)⟩,⟨(R u70 Z661 70),(R u100 Z2054 100),Z3501,(R u70 Z661 70)⟩,⟨Z998,Z2396,Z3969,Z998⟩,⟨Z1356,Z2745,Z4134,Z1356⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1481,Z2782,(R u65 Z31 65)⟩,⟨(R u42 (R u26 Z437 26) 42),(R Z1900 u69 69),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u42 (R u26 Z437 26) 42)⟩,⟨(R Z735 u95 95),Z2304,Z3749,(R Z735 u95 95)⟩,⟨(R u6 Z1073 6),Z2462,Z4004,(R u6 Z1073 6)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1630 96),Z2820,(R u7 (R u1 Z101 1) 7)⟩,⟨Z574,(R u7 Z1965 7),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),Z574⟩,⟨Z845,Z2339,(R Z3910 u27 27),Z845⟩,⟨(R u7 Z1122 7),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z4028,(R u7 Z1122 7)⟩⟩,⟨⟨(R u70 Z277 70),(R u50 (R u42 Z1710 42) 50),Z2846,(R u70 Z277 70)⟩,⟨(R Z627 u69 69),Z2011,Z3380,(R Z627 u69 69)⟩,⟨Z931,(R Z2377 u106 106),Z3940,Z931⟩,⟨(R u96 Z1198 96),(R u100 Z2679 100),(R Z4072 u27 27),(R u96 Z1198 96)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u100 Z1842 100),Z2904,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z674 70),(R u42 Z2135 42),Z3545,(R u70 Z674 70)⟩,⟨Z1003,Z2410,Z3975,Z1003⟩,⟨(R (R Z1373 u95 95) u123 123),(R Z2751 u125 125),Z4139,(R (R Z1373 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1509 96),Z2793,Z35⟩,⟨Z474,(R u6 Z1920 6),Z3203,Z474⟩,⟨(R Z763 u32 32),Z2317,Z3824,(R Z763 u32 32)⟩,⟨(R u70 Z1089 70),Z2483,Z4008,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u96 (R Z1637 u95 95) 96) u128 128),Z2833,(R u71 (R u65 Z127 65) 71)⟩,⟨Z578,(R u7 Z1974 7),Z3317,Z578⟩,⟨(R u50 (R u26 Z863 26) 50),Z2343,Z3922,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u7 Z1130 7),Z2594,(R Z4034 u29 29),(R u7 Z1130 7)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u43 Z1760 43),Z2857,(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z641 6),(R u100 Z2038 100),Z3386,(R u6 Z641 6)⟩,⟨Z939,(R u43 Z2383 43),Z3946,Z939⟩,⟨Z1212,(R (R Z2695 u114 114) u124 124),(R Z4081 u29 29),Z1212⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u100 Z1850 100),(R Z2909 u128 128),(R u71 (R u70 Z342 70) 71)⟩,⟨Z686,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3602,Z686⟩,⟨Z1035,Z2418,Z3979,Z1035⟩,⟨(R u60 (R u26 Z1391 26) 60),Z2755,Z4145,(R u60 (R u26 Z1391 26) 60)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1517,Z2807,(R u6 (R u1 Z42 1) 6)⟩,⟨Z506,(R u70 Z1935 70),(R (R Z3208 u125 125) u128 128),Z506⟩,⟨(R u96 Z781 96),(R Z2327 u125 125),Z3897,(R u96 Z781 96)⟩,⟨(R u70 Z1099 70),(R Z2487 u128 128),Z4014,(R u70 Z1099 70)⟩⟩,⟨⟨(R u100 Z187 100),(R u1 Z1647 1),Z2837,(R u100 Z187 100)⟩,⟨Z607,(R u71 Z1988 71),Z3321,Z607⟩,⟨(R (R Z896 u90 90) u114 114),Z2353,Z3929,(R (R Z896 u90 90) u114 114)⟩,⟨(R u71 Z1148 71),(R (R (R Z2617 u49 49) u52 52) u179 179),Z4043,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z308 71),(R u100 Z1775 100),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u71 Z308 71)⟩,⟨(R u6 Z648 6),Z2045,Z3441,(R u6 Z648 6)⟩,⟨(R (R Z973 u52 52) u148 148),(R u43 Z2389 43),Z3962,(R (R Z973 u52 52) u148 148)⟩,⟨(R u26 (R u25 Z1275 25) 26),(R (R (R Z2725 u49 49) u61 61) u181 181),(R Z4086 u29 29),(R u26 (R u25 Z1275 25) 26)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1875 u5 5),(R u121 Z2933 121),(R u65 Z396 65)⟩,⟨(R u7 Z700 7),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3651,(R u7 Z700 7)⟩,⟨Z1043,(R Z2430 u107 107),(R Z3985 u27 27),Z1043⟩,⟨Z1409,(R u50 Z2764 50),Z4156,Z1409⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
