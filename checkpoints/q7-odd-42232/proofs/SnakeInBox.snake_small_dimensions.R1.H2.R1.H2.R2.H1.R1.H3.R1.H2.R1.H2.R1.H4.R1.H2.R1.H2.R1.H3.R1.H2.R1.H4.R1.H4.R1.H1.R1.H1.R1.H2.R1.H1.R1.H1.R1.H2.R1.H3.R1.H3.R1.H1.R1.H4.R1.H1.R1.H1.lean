import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2454614 : Store4 := (node (node (node (node (node (lf 548899) (lf 8560118009301034123400) (lf 16040845519) (lf 3195173)) (node (lf 401425) (lf 3959873587) (lf 122060556427418) (lf 3408231)) (node (lf 119307280507029) (lf 103366643761306) (lf 1941613) (lf 15435874309)) (node (lf 88521290481808) (lf 116561454579844) (lf 140754200232120) (lf 116558433779736))) (node (node (lf 565253) (lf 1053937981860438178) (lf 6107586579) (lf 3473719)) (node (lf 10403094675) (lf 11437260579666835947558) (lf 140202699579551) (lf 3359091)) (node (lf 120407060603027) (lf 8523341883) (lf 69826438291503) (lf 11275395112)) (node (lf 3020234789) (lf 5436399685) (lf 140203773386943) (lf 11275305000))) (node (node (lf 684626317392527492) (lf 12685025453) (lf 1761367) (lf 3490121)) (node (lf 14295474325) (lf 31339772715033) (lf 7315431461) (lf 3391869)) (node (lf 12684861595) (lf 140200551833759) (lf 140203773452495) (lf 16644104312)) (node (lf 96218610196643) (lf 129207314768067) (lf 3482023) (lf 136351925076026))) (node (node (lf 385055) (lf 16040468655) (lf 136903762043033) (lf 3359067)) (node (lf 118209782161559) (lf 136901614182553) (lf 1071984270166769830) (lf 1089553)) (node (lf 12819112095) (lf 4765294659) (lf 1153051262549885104) (lf 14362484822)) (node (lf 10920688686960707141640) (lf 15906480325) (lf 3490067) (lf 126458467762266)))) (node (node (node (lf 1597573) (lf 58827831861283) (lf 663631) (lf 3408169)) (node (lf 1450129) (lf 3959840787) (lf 121510733455565) (lf 3539303)) (node (lf 7969822186296669536392) (lf 4094124061) (lf 8389501005) (lf 16643981317)) (node (lf 3422855203) (lf 6912794691) (lf 25502392380) (lf 128653061865496))) (node (node (lf 1613957) (lf 7315234859) (lf 186922681647124) (lf 3391803)) (node (lf 46730922074131) (lf 11437260579116744491030) (lf 1144036915530023070) (lf 3506547)) (node (lf 120409073901723) (lf 8523341871) (lf 16040943847) (lf 12483354682)) (node (lf 11611185315) (lf 180325276221448) (lf 140203706269886) (lf 117659958689846))) (node (node (lf 630801) (lf 15906349229) (lf 188022327394326) (lf 3342667)) (node (lf 47830836387863) (lf 8120639529) (lf 195720318058532) (lf 3506557)) (node (lf 14832378013) (lf 4228358201) (lf 17248936173) (lf 17046757502)) (node (lf 127005338443943) (lf 5436448843) (lf 3227913) (lf 119860995244116))) (node (node (lf 1433745) (lf 12819226791) (lf 136354006220952) (lf 3318163)) (node (lf 118209782210711) (lf 34638576115755) (lf 16712016041) (lf 11274616837)) (node (lf 14966579355) (lf 1614019) (lf 3080313) (lf 15436226662)) (node (lf 97318121824421) (lf 5436465227) (lf 3211543) (lf 139652607492186)))) (node (node (node (lf 1335443) (lf 129204361732267) (lf 5839167571) (lf 3162411)) (node (lf 1812111379) (lf 12617973908) (lf 121510666272924) (lf 3342701)) (node (lf 32437673631771) (lf 8389107757) (lf 15906726061) (lf 17046683653)) (node (lf 11208532131) (lf 56630687883331) (lf 2089087) (lf 100066832859176))) (node (node (lf 319495) (lf 4094009381) (lf 121510599237829) (lf 3408193)) (node (lf 86321931657363) (lf 104465954168982) (lf 23622975520) (lf 3424633)) (node (lf 981886983952629915) (lf 69823216705567) (lf 17114718439) (lf 14362402902)) (node (lf 30239321546787) (lf 58829979607107) (lf 3187075) (lf 136351656640566))) (node (node (lf 1679505) (lf 3288719399) (lf 119311441649815) (lf 3473749)) (node (lf 84022336846697872777953286) (lf 12416639129) (lf 196819964190758) (lf 3408255)) (node (lf 8117414157133615939732) (lf 4094107681) (lf 17248919729) (lf 11275477032)) (node (lf 127005875364007) (lf 7315497029) (lf 3260685) (lf 14228095060))) (node (node (lf 1695879) (lf 1450033) (lf 190221619183642) (lf 3490145)) (node (lf 7896026205551422750854) (lf 11584834534455803985946) (lf 1630363545496281162) (lf 12482723845)) (node (lf 1318945) (lf 1613893) (lf 25233924152) (lf 16644186232)) (node (lf 101716705222821) (lf 14027448523) (lf 3424537) (lf 139653412798566)))) (node (node (node (lf 1089541) (lf 102816082649251) (lf 6107619411) (lf 3309873)) (node (lf 5570224147) (lf 1499191) (lf 122610245099679) (lf 3285391)) (node (lf 10404368998033204142098) (lf 103916332482716) (lf 61030076833871) (lf 1187975)) (node (lf 1368227) (lf 127008023109831) (lf 210015244632126) (lf 119858042454056))) (node (node (lf 1368199) (lf 11611234469) (lf 120960776315076) (lf 3375433)) (node (lf 117108525670547) (lf 1515577) (lf 1892515) (lf 3539321)) (node (lf 2214830101) (lf 140200551866551) (lf 17114718383) (lf 15436144742)) (node (lf 56628540153895) (lf 129206509478091) (lf 3260675) (lf 117660227125306))) (node (node (lf 918828892453732484) (lf 7449600047) (lf 118761685827734) (lf 3424599)) (node (lf 100615582834835) (lf 136901614297241) (lf 15638257831) (lf 3539327)) (node (lf 4228128799) (lf 1441185969645944864) (lf 1153052362330144944) (lf 12483436602)) (node (lf 1384489) (lf 14027432133) (lf 3211535) (lf 128657222615126))) (node (node (lf 927837191354318982) (lf 11879702701) (lf 122610379350171) (lf 3424613)) (node (lf 10330428900450345598996) (lf 105015911211163) (lf 16040943819) (lf 14362001413)) (node (lf 2214830105) (lf 696389) (lf 141303956054201) (lf 17046839422)) (node (lf 128105521225897) (lf 14966972619) (lf 3162395) (lf 16644014200))))) (node (node (node (node (lf 9518817198302440767492) (lf 8560118009301034107016) (lf 8781650092566125297862) (lf 3227941)) (node (lf 663569) (lf 3691405347) (lf 999920078253801626) (lf 3424615)) (node (lf 119307280507017) (lf 104466155389082) (lf 8389501035) (lf 15436128358)) (node (lf 1335331) (lf 954875284410613892) (lf 136904768684216) (lf 117657945423896))) (node (node (lf 1122437) (lf 1053944578930204834) (lf 1744981) (lf 3506487)) (node (lf 10403111059) (lf 11437260579666835947542) (lf 1144036915530088654) (lf 3391859)) (node (lf 120409073885339) (lf 4228309039) (lf 13503516619794991923246) (lf 12214255623)) (node (lf 10773096719422698307588) (lf 180325276237892) (lf 140754603065566) (lf 139649252048936))) (node (node (lf 756683911430455428) (lf 15906250925) (lf 188022327492678) (lf 3539273)) (node (lf 7822122132367603810436) (lf 66524279136297) (lf 23891640388) (lf 3416479)) (node (lf 14832345243) (lf 860289795624386718) (lf 140203773452463) (lf 1015815)) (node (lf 100616656707747) (lf 981897982156300482) (lf 3514795) (lf 12483264570))) (node (node (lf 647199) (lf 11745452199) (lf 136903762026649) (lf 3391835)) (node (lf 100615985488019) (lf 1116994424628641944) (lf 16712016103) (lf 1187973)) (node (lf 14966595743) (lf 5033730115) (lf 679987) (lf 14630469649)) (node (lf 10920724715757726105608) (lf 15906611405) (lf 3178773) (lf 128657491050586)))) (node (node (node (lf 1204359) (lf 10994736874783114616866) (lf 663629) (lf 3424553)) (node (lf 1712273) (lf 12685090965) (lf 121510733455517) (lf 3359083)) (node (lf 7969822190145161576584) (lf 8389107771) (lf 8389500973) (lf 16644087928)) (node (lf 2886000675) (lf 5839118407) (lf 208915598770236) (lf 136349643374616))) (node (node (lf 1105927) (lf 3288703013) (lf 1531270608053633044) (lf 3522875)) (node (lf 46731190542357) (lf 105015777091735) (lf 1144036915261587614) (lf 3252619)) (node (lf 120409073868947) (lf 8523341855) (lf 17114718443) (lf 14227767303)) (node (lf 11611218085) (lf 1663051) (lf 17249067257) (lf 119858981978166))) (node (node (lf 9887797121271134814212) (lf 8707709976289488486564) (lf 1540278906820018198) (lf 3375445)) (node (lf 47832447000599) (lf 8120639513) (lf 195720318058532) (lf 3539325)) (node (lf 12684861589) (lf 4228358177) (lf 17248936169) (lf 10200743953)) (node (lf 127005875314855) (lf 7315497035) (lf 3178765) (lf 126458065109076))) (node (node (lf 1695889) (lf 16040452263) (lf 136354006204568) (lf 3375457)) (node (lf 6715326495144419672198) (lf 94902964506261946789871642) (lf 136355080093864) (lf 11275378728)) (node (lf 12819095703) (lf 13624729795) (lf 25233924152) (lf 15704342545)) (node (lf 128104447402149) (lf 7449747535) (lf 3227927) (lf 128658296356966)))) (node (node (node (lf 1597587) (lf 102815948431523) (lf 6107603027) (lf 3260715)) (node (lf 3422724115) (lf 12349374612) (lf 121510263619740) (lf 3162479)) (node (lf 50031738724379) (lf 8389107741) (lf 130307833036972) (lf 17046741118)) (node (lf 11476967587) (lf 56630687948871) (lf 25636626542) (lf 102265856147496))) (node (node (lf 581639) (lf 7315234853) (lf 121510599237781) (lf 3440961)) (node (lf 10268876947) (lf 101167352037526) (lf 23622975520) (lf 3449251)) (node (lf 1286173) (lf 69823216672799) (lf 16040911055) (lf 14630469639)) (node (lf 56627600613411) (lf 12175256455500821782594) (lf 3195139) (lf 12214829110))) (node (node (lf 1417373) (lf 7449485359) (lf 122609976533143) (lf 3490133)) (node (lf 84023517438318590189256710) (lf 16711622839) (lf 196819494158374) (lf 3441023)) (node (lf 1302559) (lf 11806195463340117327904) (lf 17248886993) (lf 12214255633)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 3293453) (lf 139652204838996))) (node (node (lf 1433759) (lf 3288719401) (lf 190221619118106) (lf 3514795)) (node (lf 1253401) (lf 105016045559979) (lf 1630363545496281130) (lf 12483338298)) (node (lf 2214846489) (lf 565315) (lf 25233924152) (lf 1015825)) (node (lf 128104984289445) (lf 14027448519) (lf 3473689) (lf 136355146301546)))) (node (node (node (lf 73733) (lf 129205167055019) (lf 5839151171) (lf 3359031)) (node (lf 3422773267) (lf 31339772698647) (lf 140202699612367) (lf 3309935)) (node (lf 87421711769747) (lf 1564735) (lf 61030076833839) (lf 10200743943)) (node (lf 1400995) (lf 963883583311200390) (lf 141304358887647) (lf 126455112319016))) (node (node (lf 1630343) (lf 12684992683) (lf 120960776315028) (lf 3408201)) (node (lf 14295408787) (lf 3825655849) (lf 1925315) (lf 3187075)) (node (lf 4093911069) (lf 140200551866543) (lf 140203773485287) (lf 15704342535)) (node (lf 56628540137507) (lf 129207314784459) (lf 3350935) (lf 119859250413626))) (node (node (lf 253969) (lf 11879702699) (lf 122060220711062) (lf 3473751)) (node (lf 118207768879251) (lf 12416524441) (lf 128108608413863) (lf 1105925)) (node (lf 2080595991) (lf 1441185969377509408) (lf 1071986469257216176) (lf 14227767313)) (node (lf 22542605918217) (lf 14832771277) (lf 3244303) (lf 136353804124246))) (node (node (lf 1187857) (lf 11879702697) (lf 121510733373595) (lf 3457381)) (node (lf 10330428896601853558792) (lf 104466222637226) (lf 16040943787) (lf 14362386518)) (node (lf 270365) (lf 5704884293) (lf 136904835801273) (lf 92369177608216)) (node (lf 6789194545579406164104) (lf 16040714443) (lf 3277083) (lf 139654620758136))))) (node (node (node (node (lf 1204357) (lf 1400875) (lf 1712209) (lf 3309861)) (node (lf 1187977) (lf 3691405331) (lf 120960977551514) (lf 3457383)) (node (lf 119309428007063) (lf 1548349) (lf 7315742797) (lf 15704342533)) (node (lf 2617548835) (lf 1630279) (lf 25502392428) (lf 119856968712216))) (node (node (lf 1220741) (lf 1417261) (lf 46734814781461) (lf 3522871)) (node (lf 84672462880915) (lf 11437233557518980268054) (lf 1004422578034032798) (lf 3424627)) (node (lf 102815008776339) (lf 4228309023) (lf 13503584176538449985582) (lf 12214919222)) (node (lf 95119098552483) (lf 180324605132808) (lf 140754603065534) (lf 102266795671606))) (node (node (lf 237585) (lf 12684992677) (lf 188022327492630) (lf 3162443)) (node (lf 1237015) (lf 66524279136281) (lf 23891640356) (lf 3441021)) (node (lf 10805813397) (lf 1144019321196232862) (lf 9372022478413690945710) (lf 1106044)) (node (lf 127004935774371) (lf 1053955576194228418) (lf 3547567) (lf 139650460008506))) (node (node (lf 9961593105864873607174) (lf 12819226795) (lf 136354006221012) (lf 3440987)) (node (lf 118208171532435) (lf 1531963) (lf 15638257833) (lf 10200743941)) (node (lf 10671579287) (lf 13356277955) (lf 24830951474) (lf 14630920282)) (node (lf 10920724719606218145800) (lf 8707854109071898132676) (lf 3227925) (lf 136354072559706)))) (node (node (node (lf 1335431) (lf 10994736881380318609451) (lf 14027448525) (lf 3457321)) (node (lf 1204243) (lf 12684927125) (lf 121510666338508) (lf 3391851)) (node (lf 7969822190145161560200) (lf 68723570860077) (lf 13429788191944845393964) (lf 1015813)) (node (lf 3422904355) (lf 6912860231) (lf 208915598770236) (lf 10201563160))) (node (node (lf 73735) (lf 4094042157) (lf 1531270608053633044) (lf 3350935)) (node (lf 10182728842672787832836) (lf 101717107859607) (lf 2883664) (lf 3375481)) (node (lf 837756402579759250) (lf 69823216705591) (lf 16040943823) (lf 14228185172)) (node (lf 774711505958748292) (lf 58829979623499) (lf 17249059064) (lf 126456051843126))) (node (node (lf 1286289) (lf 1433647) (lf 122610110881991) (lf 3391829)) (node (lf 47832446984211) (lf 66524279021593) (lf 1892455) (lf 3359103)) (node (lf 14832345237) (lf 4228325409) (lf 17248936113) (lf 10201735192)) (node (lf 100617059360931) (lf 5436448837) (lf 3195149) (lf 128657088397396))) (node (node (lf 1302663) (lf 16040583343) (lf 1794139) (lf 3408225)) (node (lf 7895918115861830975622) (lf 11584834534455804051498) (lf 1925227) (lf 12214255621)) (node (lf 14966579351) (lf 1630403) (lf 25233924152) (lf 15704662122)) (node (lf 128104984289447) (lf 5302214727) (lf 3277079) (lf 136354877866086)))) (node (node (node (lf 1597603) (lf 129204227498147) (lf 5704933443) (lf 3211569)) (node (lf 1812127763) (lf 12617810068) (lf 122610245099727) (lf 3211631)) (node (lf 50031738707987) (lf 12685107373) (lf 1957999) (lf 1187847)) (node (lf 1351843) (lf 118211393151171) (lf 210015244632126) (lf 116559507521576))) (node (node (lf 1122439) (lf 7315365933) (lf 119311307415701) (lf 3522881)) (node (lf 117108257235091) (lf 855785096552431766) (lf 1925351) (lf 3473785)) (node (lf 2214830107) (lf 105015911309487) (lf 16040911023) (lf 14630838362)) (node (lf 30239724216359) (lf 12175328513094859710530) (lf 3219847) (lf 139650191573046))) (node (node (lf 1679517) (lf 4228243495) (lf 122060287959238) (lf 3359063)) (node (lf 84023517546408279781031942) (lf 101717107875993) (lf 1612349146650951718) (lf 3473791)) (node (lf 2214846491) (lf 1441185969646010416) (lf 17248886961) (lf 12215001142)) (node (lf 8486285992611741450374) (lf 13758980293) (lf 3326221) (lf 119861129461846))) (node (node (lf 1695903) (lf 3288703017) (lf 1558295504352788506) (lf 3375461)) (node (lf 31338296188951) (lf 105016045559963) (lf 15906726059) (lf 14227767301)) (node (lf 270367) (lf 5704818755) (lf 141303956185305) (lf 1187964)) (node (lf 128105521160357) (lf 14966989007) (lf 3490073) (lf 15704490090)))) (node (node (node (lf 172037) (lf 129205167022243) (lf 5839151123) (lf 3408183)) (node (lf 82814444134824463330082835) (lf 34638307680295) (lf 140202699612319) (lf 3342703)) (node (lf 120407194837147) (lf 4228341815) (lf 69826438324303) (lf 10201653272)) (node (lf 1351717) (lf 1035941177349128326) (lf 141304358887615) (lf 128654135607336))) (node (node (lf 2751668233) (lf 15906218155) (lf 118761551593620) (lf 3424585)) (node (lf 10537345173) (lf 3825655833) (lf 1925283) (lf 3219847)) (node (lf 4093878293) (lf 140200551866527) (lf 140203773485263) (lf 15704580202)) (node (lf 56628540203047) (lf 120410416439491) (lf 3416479) (lf 126456320278586))) (node (node (lf 385041) (lf 11879702695) (lf 136903762043093) (lf 3490135)) (node (lf 100615985504407) (lf 16711622825) (lf 16040911015) (lf 1089543)) (node (lf 4228112407) (lf 1441184869865881632) (lf 1153052362329948336) (lf 14228267092)) (node (lf 26940786647049) (lf 15906513101) (lf 3260687) (lf 14362312790))) (node (node (lf 139273) (lf 11879686313) (lf 122610245001371) (lf 3506533)) (node (lf 10330428900450345598984) (lf 104466222637210) (lf 15772246187) (lf 14630469637)) (node (lf 270361) (lf 117111747289283) (lf 140754200363224) (lf 100065759117336)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 3424547) (lf 17046683772))))) (node (node (node (node (lf 1335429) (lf 32438747504683) (lf 5436465229) (lf 3211559)) (node (lf 1319057) (lf 3959840803) (lf 122060489179290) (lf 3506535)) (node (lf 6789122479188201341064) (lf 4094124077) (lf 7315742765) (lf 15704563818)) (node (lf 2885984291) (lf 5839052867) (lf 208915598770236) (lf 126454038577176))) (node (node (lf 1351813) (lf 3288703019) (lf 186922681647172) (lf 3359035)) (node (lf 1220629) (lf 11437260579666835849238) (lf 1144036915530088606) (lf 3473779)) (node (lf 120407194820755) (lf 8523341879) (lf 13503584176538181550126) (lf 12482723847)) (node (lf 11342749859) (lf 180325276237832) (lf 140754602934462) (lf 116560447045686))) (node (node (lf 368657) (lf 15906218149) (lf 1540278906820018198) (lf 3244363)) (node (lf 30238650343447) (lf 3825541145) (lf 23891312676) (lf 3473789)) (node (lf 12684894365) (lf 1144019320927797406) (lf 16040960233) (lf 17046683655)) (node (lf 100617059377319) (lf 1679437) (lf 3383707) (lf 117661971955796))) (node (node (lf 1302673) (lf 16040452267) (lf 119311374647448) (lf 3490139)) (node (lf 118209782145171) (lf 33539064487963) (lf 136904835915945) (lf 10201636888)) (node (lf 12819095707) (lf 13624713411) (lf 2039929) (lf 15435874321)) (node (lf 10920724719606218129416) (lf 1695823) (lf 3277077) (lf 14630748250)))) (node (node (node (lf 1597575) (lf 102816082665643) (lf 114912791199888) (lf 3522857)) (node (lf 1543675923) (lf 12617973924) (lf 121510666338460) (lf 3178861)) (node (lf 1269787) (lf 68723570860061) (lf 15906726093) (lf 1089660)) (node (lf 10699336765825203077155) (lf 6912925767) (lf 208915598770236) (lf 139648178307096))) (node (node (lf 188423) (lf 7315267629) (lf 186922681532436) (lf 3375425)) (node (lf 10182981046450943836164) (lf 104465954168998) (lf 2883616) (lf 3408249)) (node (lf 981871590655615122) (lf 69823216705583) (lf 16040943791) (lf 14362001415)) (node (lf 1368103) (lf 58829979639883) (lf 3162371) (lf 128655075131446))) (node (node (lf 1417361) (lf 3288719403) (lf 122610110881943) (lf 3424597)) (node (lf 47832447049751) (lf 12416639145) (lf 196819964190790) (lf 3383707)) (node (lf 14832607389) (lf 4228259873) (lf 17248919785) (lf 11274616849)) (node (lf 127005875298467) (lf 7315529805) (lf 3244301) (lf 136353669906516))) (node (node (lf 1433735) (lf 8781505959783715651750) (lf 190221619183690) (lf 3440993)) (node (lf 7896026205551489900678) (lf 11584834534455804051482) (lf 61030211084363) (lf 12214902838)) (node (lf 14966841503) (lf 1663171) (lf 25233924152) (lf 16643981329)) (node (lf 128105521160359) (lf 7449731143) (lf 3408153) (lf 15436054630)))) (node (node (node (lf 873787397950718084) (lf 129205167038635) (lf 5704933395) (lf 3244337)) (node (lf 3422740499) (lf 103366442385556) (lf 140202699612375) (lf 3244399)) (node (lf 10404224882845128286226) (lf 12685107357) (lf 69826438324327) (lf 1105937)) (node (lf 11476983971) (lf 127008023044291) (lf 25636626494) (lf 117659019165736))) (node (node (lf 1237127) (lf 11879686315) (lf 121510330671253) (lf 3547567)) (node (lf 10537312403) (lf 104465886920854) (lf 1892547) (lf 3506553)) (node (lf 1946378261) (lf 105015911309471) (lf 17114718415) (lf 15435874311)) (node (lf 56628003282983) (lf 120410416455883) (lf 3227907) (lf 116560715481146))) (node (node (lf 1679533) (lf 7449468967) (lf 122060287959190) (lf 3408215)) (node (lf 87421443301523) (lf 136901614297257) (lf 15638257863) (lf 3506559)) (node (lf 2214846487) (lf 1441185969646010400) (lf 1153052362330144976) (lf 12482723857)) (node (lf 8486322024707295297670) (lf 14832738507) (lf 3162383) (lf 126458199326806))) (node (node (lf 1695919) (lf 11215841098488869093392) (lf 122610379350219) (lf 3391845)) (node (lf 84626873552489231146975240) (lf 103916399583387) (lf 130307900137643) (lf 14228168788)) (node (lf 2214830105) (lf 630853) (lf 141303956185273) (lf 17046683665)) (node (lf 128104447385737) (lf 13893198023) (lf 3522841) (lf 139653681234026)))) (node (node (node (lf 303109) (lf 837765199746654370) (lf 6107586627) (lf 3424567)) (node (lf 10134659219) (lf 30239992635415) (lf 140202699579599) (lf 3482023)) (node (lf 102814874558611) (lf 4228341807) (lf 69826438291535) (lf 11274616839)) (node (lf 2751766563) (lf 1035945575395639430) (lf 141304358756543) (lf 136350717116456))) (node (node (lf 79790579942186610048679940) (lf 11879686309) (lf 120960574849172) (lf 3457353)) (node (lf 14295441557) (lf 8120639543) (lf 128658297077922) (lf 3375485)) (node (lf 10537361557) (lf 140200551833775) (lf 140203773485231) (lf 16643981319)) (node (lf 88858040197222780681601030) (lf 129207314800843) (lf 3449251) (lf 128655343566906))) (node (node (lf 647185) (lf 12819243183) (lf 119311441764505) (lf 3539287)) (node (lf 118208171548823) (lf 16711622809) (lf 131407143297191) (lf 1187845)) (node (lf 10805829783) (lf 1597507) (lf 1153052362061512880) (lf 14362001425)) (node (lf 10920724719606218145828) (lf 14832738501) (lf 3326223) (lf 139652339056726))) (node (node (lf 270353) (lf 797232803100295312) (lf 122060556427466) (lf 3359079)) (node (lf 10330428900450345582600) (lf 855787295844155546) (lf 1071986469458493610) (lf 14630821978)) (node (lf 88521290514576) (lf 112163408068740) (lf 140754200363192) (lf 102264782405656)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 3178789) (lf 8560118005452542083208))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15c23ffc2c90f21 0x2fc21e4571857e 0x200e07084589003 0x1ab2402c38509a5) (w 0x15942b586a10d9e 0x20262df86c4900f 0x1764032480b8b0a 0x16cc35e85d8901b)) (q (w 0x6f4407c00300ca 0xcb42ca48118376 0x205624d847e9027 0x1ab42b44817877e) (w 0x206e32a88198b8e 0x186a40ec19d0989 0x2086356881f8d9e 0x12c2d786bb0b95))) (q (q (w 0x12f400b48238006 0x16bc00148258976 0x12c2da85cc8b5f 0x192a2e6c5d90b6b) (w 0x193421445d98b8e 0x176432a48278b7a 0x20ae0dc82a09053 0x19ea416c0cb0545)) (q (w 0x20c6261882f8b82 0x16a2419c12b0901 0x10a241ac33d0942 0x1a7c3424837814e) (w 0x204241dc6211073 0x1aba41ec0cf019a 0x5a41fc6770d86 0x16ac2d148418972)))) (q (q (q (w 0x1afc367868a9087 0x211628184f08d17 0x131a423c45d08ad 0x1b3c33f484986f2) (w 0x17ec34c86129097 0x213616982b28c27 0x1064427c3930885 0x214e35986d290a3)) (q (w 0x19dc26348558cb2 0x19062e1864090af 0x1ab42b94859874a 0x189a42ec5c710b7) (w 0x1a7c35a46278b8e 0x1abc2de885690bf 0x21861c684ce90af 0x1ab2431c49708b5))) (q (q (w 0x219e26788659096 0x1ab4434c6cf0d99 0x21b61f1849090d7 0x1932437c2dd0b05) (w 0x1a7c32848718d86 0x21d621588738cf6 0xe9443bc38508b1 0x131c33b85bd0c76)) (q (w 0x18ee010801f0036 0xaca43cc5c30ca5 0x21ac2b6487b859e 0x21fe357856c90fb) (w 0x1832440c49908b5 0x11742c0485f90be 0x221622e85829107 0x221e2de86c10b11))))) (q (q (q (q (w 0x1abc444c6c30d81 0x15cc446c5891117 0x22461cb845a911f 0x121a449c5310b49) (w 0x183244ac495077e 0xc2c2c448978b82 0x226e16982b09133 0x1c0244ec4110855)) (q (w 0xe94374838f0396 0x8400e889c913f 0x171c3668596913b 0x110c1f785929143) (w 0x21ae43585969147 0x5bc1a348a58ada 0x1c040dc86e8914f 0x18ca454c4e309d2))) (q (q (w 0xd5a455c6b10d66 0x1aec2fc48ad860a 0x22be2df86b08bf3 0x186e30d86cf0c5d) (w 0x1652317c51709a9 0x19cc2fa48b190a6 0x15b407f86b71167 0x22de3618676916b)) (q (w 0x15b243ec87d0b25 0x17d62fa85c30d6e 0x213245cc3eb0b25 0xb4c2c048bb835e) (w 0x22fe271857c917b 0x1b222ecc5d90d99 0x170e32985890b86 0x1e2329c5bf0cdd)))) (q (q (q (w 0x21a433548c184d2 0x231625785931187 0x21ea463c31b1135 0x6c45a48c98396) (w 0x206436648b5803a 0x5f416588b49033 0x232e2a085a2916b 0xbf2466c8b70c11)) (q (w 0x78c44f48cf8672 0x7c00d884d035e 0x1836306863f0042 0x6c07f85f30b82) (w 0xe3c269489f803a 0x6bc0e5870111a3 0x2356404864e91a7 0x234c1c788590d0d))) (q (q (w 0x1ba442681cb0e02 0x227c010801b058e 0x32c376817d018a 0x8400f84c690b3) (w 0x1abc2de8677113f 0x21d442446778ad2 0x5bc134834491a7 0x2366434867491af)) (q (w 0x1acc30548db8b2e 0x237628f85928c17 0x134a307c5c50c1d 0x216e42d85c70cfe) (w 0x227a46fc12b0605 0x5f407f48cd919a 0x238e169858291c3 0x2396193889b0dd9)))))) (q (q (q (q (q (w 0x239e2df866f095d 0x23ae07f88e98be2 0x23b600e801b02fa 0x1ba2477c3650739) (w 0x6c45481e309d2 0x2392478c609003e 0x5bc03c48e58636 0x71c22c845707fa)) (q (w 0x1bb4374889b109a 0x1b7c36d82bd058e 0x156c0f4828e91e7 0x145420283050a02) (w 0x165425985890b0a 0x16fc366866d0d8a 0x193432785c70b7a 0x74386842f0c96))) (q (q (w 0x1b0c33648f58042 0x23d442648f78c9a 0xaf416386ed0dd2 0x16ac38885750572) (w 0x23ce479845d0dea 0xaf447988c70dd9 0x23d615c858091e7 0xb1c37484e90afd)) (q (w 0x23b407a88f30572 0xad207ac6f9018a 0x3d2476c31b035e 0x16ec2ef40f590b2) (w 0x7421745bb80ca 0x22d438445df8042 0xe3c26740f581ea 0x22d646681e290b3)))) (q (q (q (w 0x1ba400f801b1152 0x22d437448a989d2 0x22d600f801b09d2 0x22d2466c84b0ce9) (w 0x22a4376884d035e 0xb7c2308583018a 0x22a637c80f50dca 0x165a45ac5ab0e21)) (q (w 0x118c37a889d0bb2 0xb7c06288e50b06 0x176645a80f50dca 0x1b342e38675113d) (w 0x22d406288e50b2e 0x23c430686ec916b 0x193432885bd0b82 0x160423186f5113a))) (q (q (w 0xb7c06288b50afe 0x183645480f50dca 0x110a454c6cf0ca9 0x1acc32c48b59052) (w 0x23c642a844291cb 0x165a479c38f0b2e 0x183438448f9864e 0x23ee29588428c1b)) (q (w 0x19442e0867b113d 0x11842ec86f891fb 0x176607a86e50b06 0x5fa31dc0c50c75) (w 0x42c084814502c2 0x1b7c36d80190086 0x15d407a86e5018a 0x17642ba863a91ff))))) (q (q (q (q (w 0x1be4384860d0572 0x227c46684d28c77 0x1ba42738701071e 0x23fa374c29b0576) (w 0x1ba4376889b09d2 0x18ec15c85d9018a 0x160a2ecc60d0e12 0x21a435f463b88c2)) (q (w 0x227247fc5850dd3 0x118437a86f911fa 0x3d437288f508c6 0x23f60d782b291eb) (w 0x1c2430685d911e9 0x170433d84c68bb3 0xb7c2bf45c18ca2 0x19ee16f85808c1b))) (q (q (w 0x1c1247ac8710d5d 0xcb42cb49018a06 0x241635a85689207 0x15a231fc69f0c7d) (w 0x20642cb4907915e 0x242e35785689213 0x10ac326890d8b7a 0x176633b85d8921f)) (q (w 0x15a233bc1c30565 0x117c22c4911907e 0x245618282909227 0x245e3ef845d0fa5) (w 0x158248cc03d01fd 0x13c028808b0a26 0x24761ef83829237 0xab60c882ad0525)))) (q (q (q (w 0x247e1b383d50705 0x109a322c6bb0c89 0xde4490c4c310e6 0x249648686c09247) (w 0x202c33c49278b0a 0x24ae1bc84c31253 0x24b635b88790851 0x1b04497c5030b09)) (q (w 0x24ce35789318b7a 0xe3c22149358ad2 0x16be2d885ae926f 0x130a2d8c8750985) (w 0x202c358487586f2 0x24ee2e5804a9273 0x3e249ec413084d 0x6bc268493f82fa))) (q (q (w 0x250e0be80fc9283 0x11aa4a2c17d0961 0x140c3ba4947820a 0x1b0449787749293) (w 0x144c2ad494b8eda 0x1440278531129b 0x111a4a7c08b0112 0x8ac1aa49518196)) (q (w 0x173403249538462 0x16ca4aac17b0b9b 0xc30385b38d7a 0x255e18d82b68c0f) (w 0x15924acc305051d 0x140c2c3495b8502 0x257e053829292bb 0x258620a84171045))))))) (q (q (q (q (q (q (w 0x15ca4b1c1b909a5 0xdc421f49658572 0x25a60bd84ae92cf 0x25ae065831d0545) (w 0xe924b6c41b0b5d 0x130a4b7c373070e 0x2fc14a497186ee 0x25d6166857292e7)) (q (w 0x252a4bbc51709a1 0xb4c147490d921a 0x2026404867892f3 0x22404284e90405) (w 0x25f614082a292f7 0x15ec2bc80891235 0x25724bfc90d0ee2 0x260e26189819012))) (q (q (w 0x3fa4c2c19d0525 0x261e0be803d058e 0xd4a4c4c4610e9a 0x5f416380ff03ba) (w 0x16320eec2b10636 0x10441bc842b11aa 0x1d521a9c4630eba 0x24fc06280cb03ba)) (q (w 0x140c1a9874d058e 0xc144c487750ec2 0x1d44149828f014e 0x24343b8897f12f6) (w 0x252c2de85ef0c62 0x133a0eec76d033a 0x24361c783538a2e 0xd5c2e2c5c50c69)))) (q (q (q (w 0x4c25f46358db2 0xb2c2b7493f8022 0x25ee0be83569297 0xc842cb497f8642) (w 0x262e1e284869313 0x239e2b688e70d61 0x1db24c6c2cb02fa 0x24343b4498f9292)) (q (w 0x2444262490d89c6 0x145442c87689323 0x22448d855d09c6 0x14402785130116) (w 0x1dd449484c49327 0x1044214499583ba 0x266616e857e932f 0x21224cac98f1329))) (q (q (w 0xb5c159499b9222 0x267e18d8596933b 0x171c33a89490989 0x1da41c784cf0cfe) (w 0x15842ae84e30a2a 0x16ac289808b0112 0x7743b68051009e 0x268e1bc84269343)) (q (w 0x104421349a58822 0x1314466890c934f 0x1db44d08779131e 0x14542ad490d83ba) (w 0x14402785930a26 0x1b344c7c08b0112 0x252426286750b8e 0x1de43b6890d03ba))))) (q (q (q (q (w 0xc6c44d87549343 0x26ae06584449353 0x1ab24d6c0a70521 0x5f425749af9152) (w 0x12ba4d9c66d1363 0x195632a85c70cd6 0x26d6065817d088a 0x162245ac8b5132d)) (q (w 0x194c35849b7860a 0x1b8c25b88408ca7 0x20a421348418e32 0x10441c783790886) (w 0x26b618289ac9053 0x1a8a4dcc1b90ea1 0x15924ddc6570d86 0x188a4dec5c70d42))) (q (q (w 0x134232ec65d0ce6 0x13424949bf8376 0x1b3447c49c180a2 0x24b42b749c38b8e) (w 0x1b5c43c8426925b 0x271e3598682938b 0x1acc30f49c98da6 0x1d324e5c6d30c3f)) (q (w 0x6e426849cd85b2 0x27464d8874c939f 0x15a24e9c9c30cd5 0x270c35646538ca6) (w 0x275e28084c293ab 0x19362de864d1345 0x1a0c2df86d30b25 0x276e17e875893b3)))) (q (q (q (w 0x19ea4eec8190b25 0x13ec18149df88c2 0x278e1b6839c93c3 0x12ba4f2c0bf05c5) (w 0x2fc08649e78696 0x14424b849093d3 0x117c08549eb809a 0xb2c3aa874d01c2)) (q (w 0x21c04282b9057e 0x27be05d829493db 0x42a43bc0c510ed 0x21407089f185b2) (w 0x222433649f3810e 0x27de257858913eb 0x27e618d80c51135 0x1b342f8859701fa))) (q (q (w 0x19ac33785c70b7e 0xf4163817d095e 0x160c4fdc4e90ea2 0x11744f9874d05a6) (w 0x27ce4f587791382 0x15724fec9390ad5 0x145428089ff8b5a 0x1b3436085930b0a)) (q (w 0x1ab435785c70b7a 0x1de404580891403 0x280e4f5877513e6 0x1614502c6e90b25) (w 0x1ba42c44a078a2a 0x1dc450185689413 0xc2c4ed49f393e6 0x1afc4edc589060a)))))) (q (q (q (q (q (w 0xd1c47c86cd0b8e 0x1d543bc806900ce 0x12a423c87751407 0x27cc4f5806b00ce) (w 0x1ac03384aa93d7 0x1b042c249f393d6 0x14ac2ae4a0b8b7a 0x1afc2c24a0d8eda)) (q (w 0x284633f8a0f8b8e 0x1d440dc838f09a6 0x138c27485010ed2 0x22c044855f0aba) (w 0x140c5074a138eea 0x283e0dc84d10cfe 0x12bc22488a90cd5 0x1d34065817d071e))) (q (q (w 0x1d44274857d08c6 0x14ac3b4876d141e 0x1dd450985150a62 0x14ac49a876c941f) (w 0x24e250ac7751427 0x157449cc5690a02 0x283c3b88a15142f 0x27cc3ba808b0112)) (q (w 0x283e4e089eb0ec2 0x284c0458089142d 0x10cc1484a158eea 0x270418282d3117a) (w 0x13140ce8978942f 0xce428083191433 0x264c29585a50aba 0x171c2df867f0cf2)))) (q (q (q (w 0x285c2c486bf0d8a 0x283c3aa8a150ee2 0x22c044804f009a 0x1dd44f989eb0ec2) (w 0x264e4db82908b7f 0x16f43608a0f817e 0x26343a685690d5e 0x1d344e082d10eea)) (q (w 0x16fc2d58771131a 0x1b044ed4a1593e6 0xafc2b686af0b7a 0x1dc423c8a150eaa) (w 0x16fc2cf85ab094a 0x27cc4f5806b00ce 0x13424845bf8eea 0x118c4f449db80a2))) (q (q (w 0x27ae043808505be 0x25943b48941055d 0x171c2de867f0d5e 0x14c42c486bf0d82) (w 0x16a428a85ab0ee2 0x171e3ba83050b7e 0xc143b882bf111d 0x16ac2e387550eea)) (q (w 0x2506445858e8b8f 0x24ce15f89330ad9 0x1a4027819b0441 0x14ac2d4496585f6) (w 0x171c2df896513e7 0x4c095898a8b8f 0x13f44db830092cb 0x1b8c412812b090e))))) (q (q (q (q (w 0x1b043ba85bf0e32 0x1db250ac6af0b7a 0x1b0450a8a17925e 0x15ac3ba86af0b7a) (w 0x16fc4218771057e 0x171c19c87550b3a 0x16f6028804d0922 0x12ba2e3c6730ce1)) (q (w 0x14542ae48c39186 0x165c1a68572942b 0x1a14267434d895e 0x110c32d86858d3e) (w 0x15a250dc38f0d3f 0x176c032486790ce 0xa8c41e82a08bb7 0x15a432686ae943b))) (q (q (w 0xc9c32e82a28c9b 0x287e06582bd1356 0x109a510c3210b29 0x134247ac56911ea) (w 0xc6c15749b99372 0x164c42986a49447 0x13a44dc48538aca 0x19fe42e867e9373)) (q (w 0x168a42ec8390cb5 0x28c17e4a258a62 0x66c4128220944f 0x28ae27e83029453) (w 0x28b644c85bd0eb1 0x1abc36186c10b46 0x16fc3ba8a2f8ad2 0x4c051898a9463)))) (q (q (q (w 0x285e2958a169467 0x1abc36186c11462 0x1892518c7750ad2 0xafc45246258c6e) (w 0x28de2b385ac946b 0x1db251cc13b095d 0x14042ae85290a06 0xbea294c08b0112)) (q (w 0xc6c44c875909f6 0x15742a285150b2a 0x16242808529060a 0x1acc36086d30b0a) (w 0x15b435786b10d86 0x22c044806900d6 0x13ee51887790eea 0x13c37187191451))) (q (q (w 0x28dc27d452980d2 0x27b424944fb9462 0x1d8427d804d00a2 0x1516359863c89f7) (w 0x1c64035884113c5 0x1174423845501ce 0x16fc02680510926 0x18f63b084fb0ee2)) (q (w 0xc0c420c4fd090d 0x186c15149e392ca 0x1d64185828106ae 0xd1c0be82bd13c6) (w 0x1a4033806b00a2 0x3143ba87550b22 0x1d624f6c4570146 0x27b418d832d13c6)))))))) (q (q (q (q (q (q (q (w 0x28c3aa806b00a2 0x16f41a149e388ae 0x121c27c85a90b46 0x28c4f187791466) (w 0x1444f5874d01d6 0x1a4033871900d6 0x16fc3b084570c7a 0x276c4e084fb0ee2)) (q (w 0x14422e849289f3 0x13ec3b88761009a 0x1a1436a44f989f2 0x16f635985f089f7) (w 0x13e4486894f1341 0x18f635986788be3 0x19e62d5898f0ef1 0x1b3c33589eb13a1))) (q (q (w 0x15f424986790d9a 0x138c2f8804d00a2 0x17c6405864e809b 0x132327c6b30c9d) (w 0x6bc269404d896a 0x1d344fd8a028cf3 0xdfc21e80b50142 0x1c6402888250976)) (q (w 0x1db442187790dc6 0x145442187790a2e 0x5f44e682b48d0b 0x3140d787550636) (w 0x134c47c8597095e 0x1a0c366866d0892 0x1acc36786c30cb2 0x161436286bf0d82)))) (q (q (q (w 0x1a142ad8501071e 0x1de43b4808b0112 0x1612342c5151086 0x2242ae86cd8a02) (w 0x285c421480b8116 0x1b0436985930ef2 0x1a0434186c30d66 0x1da41c78685099e)) (q (w 0x13427c85bf0eea 0x14ac48d46859382 0x209604485ab1086 0x165c47c80c51351) (w 0x19cc32c86d70892 0x12bc33786710d66 0xe3c412877902fa 0x133c28a880a8cb3))) (q (q (w 0x1acc36186830d82 0x15d44d8866f0cda 0x118c3a6838f0cb2 0x1343b485bf0d0a) (w 0x1364e0877509f2 0x193227cc339056d 0x170421346598822 0x177434c85ec8b83)) (q (w 0x1a4a338c06501a2 0x148c2e586858d76 0x142445c82590096 0x165c09d82350a06) (w 0x161425684af0b26 0x1b0433786d30b12 0x1abc35886c30d66 0x1dc403d86df0ad2))))) (q (q (q (q (w 0x28ba2e5c775009a 0x1343b885bf0a62 0x1da42e587790eea 0x15944dd84428b7f) (w 0x1a4e46684c28b97 0xd9c1e246b1899e 0x175e35d85d68d83 0x1e2405c16b08b5)) (q (w 0x12842d348258e82 0x117421d490d8682 0x263e1bc85c09237 0x16924d0c4131345) (w 0x26ee29c89a98676 0x256a460c0391181 0x2662350c6cf0d42 0xe84256495b89d2))) (q (q (w 0x1a8e35185648743 0x24861bc84131241 0xa044ccc31d0541 0xf7420749c18576) (w 0x273618587be87bb 0xa4c147814b0185 0x276e2d5857c93a3 0x156a4f1c16f0689)) (q (w 0x27ae1cd83f307fe 0x1622458c8b10d05 0x27b6362866f1472 0xe3c2b489af0891) (w 0x280e0e782b693f7 0x1a0e359868309a1 0x1f2250bc1cb055d 0x125c2d44a298832)))) (q (q (q (w 0x28c628b8592945f 0xbea29dc53b0b51 0x1ba42c34a338472 0x28ee11082fa946f) (w 0xbea51ec5631355 0x16cc0014a3f8436 0x162444486568b67 0x290e20c84429483)) (q (w 0x174e02586690ba5 0x192334c23d0441 0x144402c45d78bae 0x10643e34a458a1e) (w 0x29260b482fc948f 0x1212346c6c30d19 0x25042b644f789ee 0x247e014891e9283))) (q (q (w 0x6b2360c3d50d81 0xa41bf41ad804e 0xe0e014838286ff 0x75a0eac03903a9) (w 0x21c0bf41d78072 0x3c601b80f082ff 0x3ba0e9c03903a5 0xdc07640ef806e)) (q (w 0x3ae01b80ea81db 0x602020c0350081 0x22413f4181810e 0x30e01280c284ff) (w 0x10a207c08b081d 0xa41c04043806a 0xe7601d839c8703 0xe6a1cfc03b073d)))))) (q (q (q (q (q (w 0xa448e439b8076 0x23be01d88ee8053 0x2b21eec08b07b9 0x6c01f40ad803a) (w 0x6fe01881be807f 0x352068c02f01a1 0x7c0d140d5805e 0x2be00e80ae8347)) (q (w 0x34a13bc08104ed 0xec4f540d3805e 0x20460188810923b 0xa41ec02f1079) (w 0x16e400145b78b6e 0x16e62e8804a8007 0x12a2e7c5cf0095 0x1774032404b8baa))) (q (q (w 0x2762f0809c80cb 0x15920c7c5fd031d 0x1a942b245d18d4e 0x159635485648bab) (w 0x2722eec6730ccd 0x18dc2fb409d8ce6 0x17de31b862a8bc3 0x18a22fec6cf0cc1)) (q (w 0x1b0c33146298d86 0x18de36186a28c57 0x17520c7c6b3031d 0x1aec30845d58d66) (w 0x180635e86008c23 0x17922e4c6ab0b91 0x1aac2f545e58d56 0x180e35586028bd7)))) (q (q (q (w 0xa2dbc6ab0b6d 0x1a642dc40038d32 0x19634c80648b73 0x5a025c62d0095) (w 0x1c400b4037806e 0x18b636d801680e3 0x5a015c02b002d 0xe400b4035806a)) (q (w 0xee01d80168073 0x5a036c06d002d 0x1c5c00b406f80de 0x198e38c80168cc3) (w 0x5a333c735002d 0x1c8400b46738e52 0x1a8e39c80168d33 0x5a352c71d002d))) (q (q (w 0x1d2400b46a78e7a 0x1aae3a080168d53 0x5a359c745002d 0x1cb400b46bb8e4a) (w 0x5e39880168d7b 0x1e2005c00b00f1 0x3c03c400d801a 0x1f4016803e801f)) (q (w 0x1060118040807f 0x18b2021c0230085 0x1b7401540198032 0x8e01180348057) (w 0x198a01ac6e10cc1 0x1bfc33340798dc6 0x198637986728c5b 0x1a8a331c6eb0d31))))) (q (q (q (q (w 0x1b9c35246678e06 0x1a6638386a68ce7 0x1aaa351c7130d51 0x1c3c35946a58e16) (w 0x1aa637786ba8d4f 0x5a355c6f70d79 0x68426240178df6 0xa4412281ac8d67)) (q (w 0x4405d86bb8526 0x1b0e07382b08d7b 0x1b3e21e814d0871 0x1b6e36784910871) (w 0x1b7616382bb0ef9 0x1b743c882bd0ef5 0x10e04280428dc3 0x3b2371c195051d))) (q (q (w 0x1b425546e782da 0x1d425146eb80e2 0x9414944a3894e 0x1cc25544a7804e) (w 0x1fc44b187b48ddf 0x23e43d246f38f46 0x1bee28184c28def 0x1fda37fc1690259)) (q (w 0x1c1e26187038a06 0x3ba37bc9890ded 0xdc22c470f82da 0x140c3d747138076) (w 0xb14161877a8e2f 0x1e44166877c858b 0x32c22442c5858a 0x15c4445895c8e33)))) (q (q (q (w 0x1c7635286a90d32 0x1c8618e830b06a9 0x1c9624f84a1001d 0xa82394c21109fd) (w 0x1064222472d8502 0x1cd631b86ae8e63 0x1ce61da85b70c8d 0x1b4239ec37b084d)) (q (w 0x1aca3a0c9030c6e 0x4d408b47458a0e 0x18b209ac157012a 0x1d94007800b001a) (w 0x20c03f84b08e93 0x1d9618e87b48963 0x160208ac1151045 0x15fa4f5c46305b2))) (q (q (w 0xcbc2e64a4b89c6 0x145c429432f8662 0x293619682a290a7 0x1b62527c4090b99) (w 0x23dc2134a518b8a 0x294e0dc897691ef 0x12b252ac0e10561 0x296649d8a578816)) (q (w 0x296e0db81b3101d 0x115a52ec41f0c6d 0x298622f8a5f81c2 0x17324a1c03d1285) (w 0x15f2531c7670e6e 0x12c3484a6588ba 0x10842db46918a1a 0x105420b85ae94cf))))))) (q (q (q (q (q (q (w 0xde4327842694d3 0x29b621284c694d7 0xea2537c3f90d81 0x2c01c4a71807a) (w 0x32c3bd4a73801e 0x29de208844494eb 0x82e08c86130415 0xbba309c8b90959)) (q (w 0x77a45cc305021e 0x79a53cc25304ae 0x10aa0f3c07d0102 0xe645394a7b86f2) (w 0x10443ef4a7d839e 0x2a06368859694ff 0x2a0e20a84170b65 0x3fa542c3790749))) (q (q (w 0x23c446e4a878156 0x2a261f7844291e3 0x24ea545c46114bd 0x142c49d4a8d8bf2) (w 0x2a460ac84ae951f 0x2a4e20e80950889 0x7400d80f501f5 0x3ee28b87ec81eb)) (q (w 0x2a56047841d0889 0x1124221809901a1 0x2a662e384ae952f 0x2a6e30e862905dd) (w 0x198a54ec00d0d49 0x118c2c04a9f801a 0x10241c583a69543 0x56c04a81188717)))) (q (q (q (w 0x2a8e374859682b7 0x14240cf8961084d 0x25ea4b0c84906f2 0xf4c207497b8616) (w 0x2a9e4448898954b 0x2aa6186850b0b0d 0x2932555c32112f5 0x142c3594a4d8502)) (q (w 0x161c11482ec955b 0x20843964229861a 0x1212186c1b90ad6 0x5a4052482182d2) (w 0x2ac601e83a4955f 0x27c2410c82108fd 0x110a4f8c0e108c2 0x106c2214ab38822))) (q (q (w 0xe3427d88dc956b 0x17144bd44fb8a3e 0x222430e4ab78d96 0x2aee1c38ab49573) (w 0x20322e4c5c90b9d 0x2af62da817504e6 0x2afe1b383d506fd 0xd6a560c1b90e59)) (q (w 0x1612561c2c702fa 0x29624fac4ad13ea 0x162252cc66f13da 0xb1c555430f861e) (w 0x2b1e2718582958b 0x2b26019802f088d 0x1592565c82f0ba1 0x17dc3654acd90f2))))) (q (q (q (q (w 0x1afc2fe846e8bef 0x2b4620d8636959f 0xea2569c41308e1 0x23ba56ac08300fa) (w 0xda477c45907fa 0x111a56bc00d001e 0x1a621c3c41b070e 0x3aa56cc4b70972)) (q (w 0x117422a4adb82ca 0x174c30281a295bb 0x2b7e16982ae8c0b 0xabc159834101d9) (w 0x2b8622084d3035e 0xbea565cacb0985 0xcdc0764ae38672 0xb4c42682af013e))) (q (q (w 0xbf411d830295cb 0x2ba631b861c95cf 0x203a575c1230909 0xa9a407c3910726) (w 0x18940f280fd069e 0x196c32f88970bc2 0x32c1c7803d12a2 0x2174269434f8372)) (q (w 0xa52576c44712a3 0x14c2894aef860a 0x2fc1484af180aa 0x142c188858e95e7) (w 0x58e0b1817e8b1f 0x1afa57ac3f90909 0xdd44114af7937a 0x32452d4af986f6)))) (q (q (q (w 0x171c4d84afb89a6 0xe3c2e54afd8d92 0x5fa580c41115ff 0x2c0e086810902be) (w 0x140413884051429 0x130c0f283a909a2 0x22dc44b863f1072 0x6e4396861d0c42)) (q (w 0x17fe2ff81a2942b 0xe7422d4b0594d2 0x18cc457894a960f 0x201a4a5c17d06ae) (w 0xc9c1504b098832 0x2c3649285869617 0x12ba587c30b0b0d 0x4f44cb4b1182ea))) (q (q (w 0xd5c09c89969627 0xcc42cb41399626 0x2c4e24e847e8663 0x111258ac49d0b4d) (w 0x18941524b17819e 0x2c6e49285889633 0x140c4a04b1d860a 0x2c862848584963f)) (q (w 0xa8a591c10f05f9 0x175a199c333018e 0x222c2b8451d8a3a 0x2c9e1ba85b6964b) (w 0x3c2594c4e70b05 0x884180415f82be 0x86c19d83029657 0x2cbe1368346965b)))))) (q (q (q (q (q (w 0xc0a01fc5c9007d 0x171445645c98436 0x2cc62098428915b 0x129a599c8870c61) (w 0x26c433944a78572 0x171c2b5870b05be 0x129c36286c9115e 0x1c01280270526)) (q (w 0x1a9c4db80050012 0x1c0028027052a 0x1622002c0250012 0xc6c1ab400795de) (w 0x9659983568013 0x18da013c1850541 0xd52253c285082e 0x18c2385c25504a2))) (q (q (w 0x9a40ea4aef9112 0x2cde19c85a8966b 0x2ce62d4854b0b4d 0x16a259dc1590b2d) (w 0x173259ec53d0936 0xe241d24b3f8656 0x23f606288fc9683 0x9c620282710ab5)) (q (w 0xada5a1c5170b29 0xc4c2c44b4581d2 0x2d2648486a4968f 0x164a5a0c03d1681) (w 0x6840ef4b4b90d2 0x106449b4b4d84ea 0x2d460b280ec969f 0x3e25a9c0e90561)))) (q (q (q (w 0x67c4114b558196 0x13420d0c1a116af 0x16d253cc1b714f2 0x296c40681df045e) (w 0x13143598b5683bf 0x1acc53c81de8d67 0xb740d641df8342 0x87a5abc291052a)) (q (w 0x5040964b598472 0x252e165894a96b7 0xf0a5aec45d0e25 0x145ae4b5f87aa) (w 0x1cd639a856896bb 0xdfa5b0c37f087d 0x50c17f4b6387c2 0x1402c4b65829e))) (q (q (w 0x274600289d080b3 0xea522c0051489 0x14389403b800a 0xe600280388e27) (w 0xda038c00500e1 0x140364037800a 0x1bae00286ea80db 0x29ca037c00500dd)) (q (w 0x1453e4a73800a 0x160028ad694fb 0x1ee255ac3611569 0x1e1a560c7d71582) (w 0xa8415181b90196 0x5ac0764ad79582 0x3c005867296cf 0x12025b4c74d001a))))) (q (q (q (q (w 0x3040974af595ea 0xa0c2db4b6b8176 0x7c2654b6d894e 0x26643d944cb8042) (w 0x3c35449998f86 0x2dbe3aa800d0016 0x12bc204813b0b99 0x25c25b8ca57095a)) (q (w 0x107c53349718a12 0xf8c0a7805894cf 0x2dd622e843896e7 0x2bea5bbc84b099d) (w 0x112428f841b083a 0x212c4548b770886 0xc5418b805895f7 0x2dee00980c296f3))) (q (q (w 0x2df61598b350561 0x2dfe27482d70afd 0x10ea5c0c30b0f49 0x2a442e64b83817e) (w 0x165c28585090a42 0x27b42c2859311ba 0x22bc44488690b8e 0x15a435786ad0d6e)) (q (w 0x2a4638a807b0dbe 0x27ea5c2c411126d 0x27c0784b8782ba 0x16fa078c10d0216) (w 0xda45b145bf899a 0x2e2e1b4837e9713 0x22428085031419 0x1dd44958a0d8116)))) (q (q (q (w 0x1445c584390eba 0x2d2c33a4b8d809a 0xc9c45889b89697 0x157428a82d30eaa) (w 0x1d743ba892b0a02 0x22fc3b48b8b0872 0x134045808900a2 0x2e343bc857d0b02)) (q (w 0x2e360eb81fc9373 0x25625c7c12b0909 0x281c2ad4959833a 0x138c3b685131292) (w 0x2240278051096a 0x230a503c7750116 0x2e4e47c8b9182fa 0x39c06d87550e9a))) (q (q (w 0x12ec03c839d08b2 0x1d84281876d097a 0x281c3b488291256 0x1ac2d587750ef2) (w 0x2e2c21c47559372 0x14402687550eba 0x12f405d80788eab 0x281e5c5843e9373)) (q (w 0x2ec25e84bb00f1 0x1444a64995932a 0x13e0458089009e 0x1de428a8b4b0989) (w 0x7744a7804f1292 0x1d5425a84e30eda 0x25364958774809f 0x23124a4c76d1292))))))))) (q (q (q (q (q (q (q (q (w 0x1454295877902fa 0x2536280894c918b 0x1d344a488c50ab6 0x1d54045808908c2) (w 0x156c2808922918b 0x1a7a4a7c08b0112 0x10441c7894f0a2a 0x13c3b488c50ec2)) (q (w 0x253e2088a1a918b 0x10bc4b080ab0e99 0x1b4c3b0864f08c2 0x142c2c988291696) (w 0x14ac3bc87751256 0x1c5403d86df0a2a 0x1d541bc804f0ed2 0x13e46284e90ea2))) (q (q (w 0x224027894d0ab9 0x23143aa85750116 0x1ee281892a809f 0x13e3ae804f1291) (w 0x281a36fc8a91485 0x134028804f132a 0x166c2b0404d8eaa 0x13e04580890ab6)) (q (w 0x130c28189b90ed9 0x1c5605d843e8b37 0x15723aac0bf08d1 0x1dc404580891426) (w 0x289c0834761809a 0x13ac29482db0142 0x21418282fd05f6 0x1d642c4804d010e)))) (q (q (q (w 0x1abc3a688891132 0x1dc42668569131a 0xb244fe4085809a 0x13943b687510a06) (w 0x167c0428769096a 0x1343b8804f0ec2 0x21605a8468809f 0x13c02689390ee1)) (q (w 0x2245008568809f 0x1dc402787790116 0x140c4c8404f809a 0x1343b8876d03ba) (w 0x1d745988748810f 0x29c05080bb0902 0x13c034806700d6 0x1344cd8770809f))) (q (q (w 0x19c0ce800680cf 0x1abc438804f1112 0x1d7402687710ad2 0x1e25d84bd00f2) (w 0x1e4028804f140e 0x1abc43884bb097a 0x1343b880870ad2 0x140c003876c809f)) (q (w 0x10ec44480518b0a 0x1343b8887f009e 0x1a628184c480cf 0x1b143b6806b8c7a) (w 0xc140ce8589000e 0x19c15c82910526 0x142003c04f0876 0x1dc421189070d8a))))) (q (q (q (q (w 0x166c0034051809a 0x1d7421c836906e2 0x1dc4488804f00a2 0x28b45064007809a) (w 0x4ac180404f800e 0x2224027858480a3 0x2a442b487790d5e 0x16fc3b4804d0ee2)) (q (w 0x15a2003c775000e 0x7bc158404d90ae 0x8bc1aa404f856e 0x1e61b6839c80cf) (w 0x2742043c173095d 0x1472044c293013e 0x164c49d83290656 0xf0423f408b8b2e))) (q (q (w 0x7be193882c83bb 0x165228ec31106a9 0x228a294c3290a42 0x18e22cdc8a910d2) (w 0x23d22dfc38f15f6 0xafc153474d8822 0x165c0ae84448ea3 0x20b432e87188eb3)) (q (w 0x1d761b5839c8cbb 0x29da3b0c8ff11f1 0x13423b4c6d311ca 0x1db619381b91162) (w 0x6b23b8c2c90ad5 0x256426247758322 0x165a3bcc50312ba 0xb4415848578656)))) (q (q (q (w 0x8b6116827690ff 0xd72451c3cf0965 0x175a117c22f046a 0x118c56348c590ae) (w 0x25364e386789293 0x256635788b70985 0x13424b0c19d1321 0x956290859504aa)) (q (w 0x6fa4cac31b15bd 0x61426241bf8c0e 0x440c889d08c0f 0x280618e897c9373) (w 0xaba503c9af0e61 0x64c0d64a0d8386 0x286e58c86889427 0x2fc513c2db0525))) (q (q (w 0x2240088b7c945b 0xb441594a9193a2 0x21542cb4b4b81c2 0xaba5cbc449172b) (w 0x2cec5b84b998672 0x25560ba89549737 0x182c07e88fd03c5 0x29dc3ee4b9d8b7a)) (q (w 0x345394b9f8fa2 0x230600388c094e7 0x2d425d0c0b50149 0x3c3334b518146) (w 0x2e8e003800d0016 0x2b6a56cc4b515b1 0x64c5ac4adb8146 0x1d761fb875c8327)))))) (q (q (q (q (q (w 0x296a531c70114c5 0xcc4074a5b8062 0xd3e15d834e901f 0x123a0d0c01f0341) (w 0x7ba246c48d00aa 0xdc15b41ef857a 0x340058b6f0072 0x123e00384a10e4a)) (q (w 0x2d66281852b0fb1 0x9ac539c00714e5 0x3c00586a684d7 0x16925d2c007001a) (w 0x14f42d14ba78a7e 0xcfc5d34ba9893e 0xc0c0cb81d4974f 0x71c1574bab85ae))) (q (q (w 0x1c0058004975b 0xaf418e897a975f 0x2ece051812c9763 0x4b25dac0530925) (w 0x2ede243847f0286 0x10445dccaf70b09 0x2ef61eb83c49777 0x1ac25dfc2811771)) (q (w 0x2f0e1bc8bc1871e 0x26225e2c5170ed9 0x2f265878bc78dd2 0x2f2e1c785170d61) (w 0x1454502ca05125d 0x7160e281fe979b 0x2f3e51086e9161d 0x1b24e1c9c30d7d)))) (q (q (q (w 0x14044fa4bd181ae 0x27d62af8559080a 0x2f4e28084050aad 0x269a5eacafd0b09) (w 0x1b25ebc6c50c9e 0x14dc2d140e581ca 0x2f6e55386ae97b3 0x2f760dc81bb0345)) (q (w 0x12025efc30b163d 0x48c1804be182ce 0x2f960b78be097c7 0x19325d9c1651765) (w 0x150c2d44be78826 0x2fae00980ec97d3 0x39c15b4bed8736 0x2abe0b68aae97df))) (q (q (w 0x87a42ec85d0891 0x2fce25e8bf184ca 0x2fd629584ff0b4a 0x2fde18e82bf1439) (w 0x19825f9cbf309fd 0x1c006800b001e 0x2fee244848497f3 0x2ff61c68409074d)) (q (w 0x16a2524c16f1491 0x2ffe19d82fb04ce 0x115c600c09f01d5 0x30162b487b09807) (w 0x11fc603c1431765 0xfec604c48710c6 0x1c0078a9e87f7 0x9241238296953f))))) (q (q (q (q (w 0x30360a783189817 0x2bcc1498c0f848a 0x2de60038b789823 0xafc609cbdb0ad5) (w 0x305e4258962982b 0x10fa60cc4530e1d 0xada60dc3e107c6 0x209260ec5a504d6)) (q (w 0x2096003849b093a 0x2a76003800f1539 0x1a9260fc2470529 0x176a610c4b9096e) (w 0x3042088c5cf0222 0x10ea608c2d1017e 0x10f2611c0bf0292 0x122402c4c2588be))) (q (q (w 0x1382613c0070916 0x2c007800d0076 0x1ff2614c00714e6 0x1c02c4c2b8b2e) (w 0x106003804080b3 0x1c92522c0071489 0x1c0074725800e 0x2e003800a801f)) (q (w 0x29f2006c0070019 0x1c0024a7d800e 0x1e0038b72800b 0x2dce25d84bd0cc5) (w 0x30b6296852f0015 0x2c2a617c2f917e1 0x30c615d82830362 0xa52033c23500cd)))) (q (q (q (w 0x279414a4b6b96d6 0xb5437349e5851e 0xce45cc85a9056e 0x30ce2a185a485ab) (w 0x23de1bc88f70959 0x1df261ac1c30071 0x16261bc2cb057e 0x120423f81230776)) (q (w 0x15542a7824a9873 0x21a42e3834c9877 0x1b1435f86c9115e 0xd444618596869b) (w 0x279c2cb43518692 0x1ab435b88690b8e 0xd342c483510ada 0xd460e582b2869b))) (q (q (w 0x26ec2d28537175d 0x30f620885ca93cf 0x30fe297827b0ab5 0x422392c72508b5) (w 0xaba620c04308ca 0x6b2621c1d1067e 0x31164e880c300a6 0x311e25c84b7006d)) (q (w 0x12624c2cf1759 0x25ea002c5390a6e 0x352599c30b1666 0x29f422d40d5811e) (w 0x135c22d4c4b83a2 0x3400b4c4d9852 0xea627c00f0016 0x31461cb83990016))))))) (q (q (q (q (q (q (w 0x116a629c2cf142d 0x137e25080e909be 0x157c2ab824304fd 0x3156073845a8487) (w 0x32543c177150d 0x315e200816f04da 0x3166005800f0d45 0x316e0b7840104da)) (q (w 0x157262ec98d0f1d 0x39c6234c5f84be 0x316e62b8c5a98c3 0x311a5a2c3411689) (w 0xea631c2b717de 0xe543924c65872e 0xd040074725801e 0x71c15b4c67867e))) (q (q (w 0x31ae2fc811698d3 0x2fba2fbc5f705dd 0x318a5f7c00b03a2 0x127c5394c6383a2) (w 0x12e425b86a898db 0x31b62508c6c98df 0x452098c1410261 0x36c22d41158226)) (q (w 0x309605f8c2498e3 0xfe0bd817d007d 0x432639c45f1705 0x12845b74c75814e) (w 0xa244de4c77893e 0x7160d381c498f3 0x269c21384130fa9 0x14b42978bae98f7)))) (q (q (q (w 0x2bd4360848498fb 0x31660068c5898ff 0x32060db851b09a1 0x159233fc67f09a1) (w 0xe3c20883a30c82 0x5ac0b283028acb 0x2f8e5bc8be29907 0xa3c14a82db0185)) (q (w 0x321e00a8380990b 0x1f4a644c3b706fd 0xa3a645c7df134e 0x23d43e94c8d85ba) (w 0x322440a4c8f8ff6 0x3ec3f94c89802a 0x15a441f870681f7 0x1bea648c7fb0ffa))) (q (q (w 0x1fb43fc8b4311b2 0x1bec3fc48d98fe6 0xdc425e85690fe6 0x165c369863d115e) (w 0xdc46448c910636 0x15dc1474c93897a 0x13a403b827f0aba 0x11fc2008af505ea)) (q (w 0x1bec60b8674992b 0x1f7c3f887b5071e 0x305e3d187f70ffa 0xf541ec81951929) (w 0x54649837f00ae 0x1ee420887b69927 0x1f7c46887f0992b 0x326609f812c992f))))) (q (q (q (q (w 0x326e03a80770689 0x32644cc931912 0x120a649c341067e 0x1fea64ec16f02ce) (w 0x21a435a85970ad6 0x1fea64fc675105e 0x1dc43cb4ca191b2 0x329661b856a9947)) (q (w 0x329e19d833d0019 0x32a6096805506fd 0x1cc00a801118fe 0x29445624cab897a) (w 0x32b6226839a94a3 0x32245f28cab0019 0x21ae4358ca49957 0x327c35688a10e0d))) (q (q (w 0x1ff264fcc37194a 0x13aa435cc9f10d6 0x32844358af305b6 0xcec18d83710972) (w 0x32245f2800d066a 0x32ac6438c7f05ea 0x321e2bb86e290d7 0x321c2ae83d906fd)) (q (w 0x97c136886b002a 0x2f940068c7f05ea 0x21ae25e8cab1912 0x321e02a80570631) (w 0x24aa383c7070ff9 0x32263e987fd0e06 0x3262363c6c7161d 0x24bc3fc4c9f8142)))) (q (q (q (w 0x22bc44485690fe6 0x32442cb86d30da2 0x32be1b4806e9957 0x1bea658c00f0701) (w 0xe02659c569107e 0x1c4c3754cb586d2 0x32e655f847e996f 0xa4265dc3d9081d)) (q (w 0x32fe6438cbd85b6 0x2c6544cc186fe 0x167c65d8c5f001e 0x59c65c849b0b42) (w 0x15d42d64ca998fe 0x1fba661ccbb0aba 0x11fa662c7f50a2e 0x2622663c0770d82))) (q (q (w 0x327c63f4a5194a2 0x12ac2ae85ad1236 0x97c13680771976 0x2f946548345198e) (w 0x2c3894ca9996a 0x2f2a65dc495001e 0x1fe43ed87ed0a06 0xd9c0384bcb8fe6)) (q (w 0xdc46554cc78d82 0x2d743754cab8636 0x32ae19c8cab06d2 0x12fc2b484e31049) (w 0x140c261882f0d6a 0x20540078ba50d32 0xd1a664c47f0676 0xdc46558cc9195e)))))) (q (q (q (q (q (w 0x4ac663847f17ca 0x32d4654886b18fe 0x32ae03b83429953 0x32543dc89ab0efd) (w 0x3d607a86e4998f 0x2d0c1c789c906a5 0x1fec3f987db0fda 0x2ac61c78ab09993)) (q (w 0x2b063d48ac10f2d 0x116c22a846115b5 0x1fbc52987a09997 0x1e22666c7f50f66) (w 0x1e743f587d91562 0x2c1fc8b8e9563 0x33464e48b42999f 0x2fca5a4cb490d45))) (q (q (w 0x2fca669c26d0e52 0x2afc6694cd580ae 0x33541bf4cd79952 0x3c65c85a1157e) (w 0x32a45f28cd7102e 0x335666b8be5068a 0x12125a4c00b1691 0x32c266bc4ff05f2)) (q (w 0x11fc6578cd70802 0x21ac48f8c9d171e 0x335a64eccd51952 0x32a41368caf957e) (w 0x16846574cb199aa 0x32be66a8cb91952 0x271c42c8b5d189d 0x12d45d185990da6)))) (q (q (q (w 0x100462d800f1692 0xc6c55f8cd70a2a 0x32a44358be5199e 0x327466a8cb91962) (w 0x2de414a486b995e 0x50c0b3812c9693 0x1f743a687f898b7 0x316c2434c9d8fa2)) (q (w 0x32a61408aca98b7 0x22242c4894b0f19 0x4b2657c5690d5e 0xf7c1bf4cb1927e) (w 0x336648884c299ab 0x340058cb30d31 0x90414a4cdb801e 0x9b462f4cdd847e))) (q (q (w 0x337e1ef8b8a98bf 0xc343d0486b90d6 0x1f0c3d987ef0ff2 0x3386052806c861b) (w 0xa4a671c16b02ce 0x9b42d14ce585a2 0x33a6167829299cf 0x33ae0a6814f0529)) (q (w 0x33b63e884110fb9 0x316e00983c118b5 0x1152677c74d0d55 0xefc27f4cf1892e) (w 0x338263ecbaf18fa 0x1343524ce1897a 0x33d624a8bae99e7 0x3c24d85370805))))) (q (q (q (q (w 0x92a67bc33b067a 0x126c0074cf98356 0xcd45954cfb8676 0x99412f824a9657) (w 0x33ec2ce840299fb 0x2b7467a84588b3b 0x162449789cc99eb 0x88c26c826e99ff)) (q (w 0x126c09680110016 0x15c5fd8555093a 0xe042d285a900aa 0x88e2988abf06fe) (w 0x1f741c78c3710b5 0x32c2680c7ef0ff2 0x1541ef8bfb1626 0x88c55f837f0702))) (q (q (w 0x1554137422390d6 0x340cc85390b4a 0xc32658c4bf0336 0x1e843d982c3063a) (w 0x4b2186c7c30ff2 0xcb46504d038016 0x1efa650c7c10f62 0xc843e14d058642)) (q (w 0xdfc1ef847e9a0f 0x1c5c2614d09957e 0x343637d87be9a17 0x1fd43d985171025) (w 0x24ba409c7c30fde 0x1fdc3fe87071012 0x1af40af81088e0f 0xcb4686415f821a)))) (q (q (q (w 0xcb43d94d0d9a16 0x27b41974d0f8f86 0x1cec3df87eb11ba 0x7c1198cc50df6) (w 0x165c2c9804d0986 0x22dc31f886915aa 0x1abc35a86ad115e 0x165a56acbcb0ad2)) (q (w 0x22dc43488131a1a 0x32842b486af0d5a 0x6b464382949797 0x2f2a650c01100ae) (w 0x2b5424a8d0318d2 0x5a40508ca109ca 0xf1c5fd86ff1766 0xdfc1c08c9100aa))) (q (q (w 0x88c4358371157e 0x74415b42239a12 0x343c458885895ab 0xada458c7ef0fba) (w 0x7ac15a4bcb89b2 0x2f2c27582cf19d2 0x31a60b48c9e9797 0x2eba650c32d0f4d)) (q (w 0xac41578037039a 0x343e68285969a1b 0x1fba688c31d0f65 0x11a2689c7dd126e) (w 0x125c64f843b197e 0x342427584851626 0x12d455f837f0702 0x12f40364b138446)))))))) (q (q (q (q (q (q (q (w 0x34564358b38997f 0x8e468bc23b0529 0x10dc68a847709fe 0x2c4c2958029184e) (w 0x12d42754b138446 0x11fc63484849a2b 0x346e68a82229a33 0x330a093c127197d)) (q (w 0x87c21d807704f6 0x1bfc0088c2d09fe 0x34242428d191042 0x15402b83d50702) (w 0x2c4c1118d1b06fe 0xc9c3d2422399aa 0x31fc634843a9627 0x10445654c699972))) (q (q (w 0xa440fa82949597 0x330e0d5828e997f 0x346e27f8077043d 0xda68ec2e30d75) (w 0x331c3d24d1f813e 0x10441408a1e998f 0x13c25e8d1e943f 0x348614087b0809f)) (q (w 0x1f1a691c31d0f4d 0x1eb2692c7cb126e 0xc745604d27926e 0x258a560c7b90f52) (w 0x26ac3c34d29871e 0xb3c1474d2b8fae 0x29fe53f87d29a5b 0x120e0b681650905)))) (q (q (q (w 0x1f12697c3210f79 0x28c01b47658eca 0x34ce28b8d2e9a63 0x34d65398baf0569) (w 0x34ce2cb8d331a09 0x34de3ec89a70f99 0x34e628b886510b1 0x1fd43ce8ac50f11)) (q (w 0x27244094d3b8f7e 0xffc1ce4813999a 0x2702666ccf1145e 0x2f6c2b449c18372) (w 0x22643748a2097b7 0x2f1e5e388988dd3 0x346414a819516ad 0xe0c48f8c8700ae))) (q (q (w 0x1aea014c2230052 0xe0e1698293032a 0x340a48fcab91131 0x169424e849b0a72) (w 0x2ce455f805517f6 0x88c014837f0b56 0x1d464f402990d6 0x1b0668c8c7f0d82)) (q (w 0xaba55cc6d30ded 0x346421d4d3d83a2 0x350610f84fe9a7f 0x3502377c0770ddd) (w 0x4449f80770a5a 0x121441086ff0956 0xf7c69f845d08fe 0xdfc55f805500ae))))) (q (q (q (q (w 0xa611183810052 0x1aea37fc48301d9 0x10d42bd8d418972 0xdfc1ef84e71a7e) (w 0x88c1c08029157e 0x1ec41938cc88053 0xb4c2418d0c8447 0xc9c3d844839136)) (q (w 0x1e9a46cc8d91993 0x1f2c3ca87cd178a 0x1f645e287a89a7f 0x17326a1c7d70f2e) (w 0x32cc3534d4584aa 0x1bea6a3c6a50d32 0x34e42b449819302 0x1ff43f787dd0fea))) (q (q (w 0xa2c0fd4d398ff2 0x8640e0827b05f6 0x351a0e0c1a7001a 0x16417d8213042e) (w 0x23e438b421996f2 0x1ab44a088691a8f 0xad41118ca5186e 0xc1414589ff03da)) (q (w 0x27fa0f6cd3909d6 0x1bfc0f6828f03f2 0x205424a84011922 0xf640d381c1097a) (w 0x11fc02084eb1042 0x30405d821907aa 0xdc44358b830876 0x1aa20e0c0290702)))) (q (q (q (w 0x313c4fd80cb05aa 0x1bc01c8ccd0a56 0x32dc0f6c66700e2 0x1abc45b86fb0d32) (w 0x1a9435386730ad2 0x208423f84eb0382 0x21ac1b8821907aa 0x2ec0608b830052)) (q (w 0x336a0e0c3810876 0x308403786a700e2 0x20842728d150972 0x10ec05d81c1157e) (w 0x1a8a0e0c38106e2 0x13fc431851510fa 0x289c17b82b908d2 0x1340ce82950526))) (q (q (w 0x12f4352803b006e 0x145443e88d88433 0x11a424b89ff1922 0x33a451382b903f2) (w 0x33ca0fcc4eb0526 0x8640fc819d034e 0xc1438e41f989d6 0x1a9c1108bcb05f6)) (q (w 0x12d425c803700de 0x2e3c02b83d903f2 0x2afc1bf8d0917f6 0x21ac1b881c1086a) (w 0x32c20e0c0290702 0x13a45b941f9897a 0x1c6432d883912c6 0x5c25f86a9071e)))))) (q (q (q (q (q (w 0x120c0fc86670ce6 0x2ec5c18ccd0936 0x2ac20fcc8210876 0x1c143c4879d0b7e) (w 0x8663b5873b0fd6 0x1e843f78bc50f65 0xc146a182191302 0x226c60b819b05f6)) (q (w 0x12f427480bb0dfe 0x10ec6848abf03f2 0xa41c08b8310d6 0x1162111c1c106e2) (w 0x12541ce848315b6 0xb5411186ea85ab 0xdfc6848bfb03f2 0x2e0c0e0886b157e))) (q (q (w 0x138c1c0843b0176 0x13a40d641f98382 0xdfc1498057032a 0x7040fc84350af6) (w 0x28cc5a441c18702 0x10dc61381f996f2 0x21ac1c081c107be 0x87418140298052)) (q (w 0x88e0be87868383 0x1eb216acd270f51 0xc9c3d74381864e 0x1fcc4c087f8886b) (w 0x16fe20888528907 0x12740958b2d199d 0x1c7623e8a2a8dff 0x1eba429c5ab1375)))) (q (q (q (w 0x10042ae486b91f2 0xafc3ff487d87ea 0x1fac5c287d88fff 0x27fe40d88d98f9a) (w 0x2962515c1c704dd 0xa2342c5230d0a 0x34cc2c9402986d2 0x2ac62818bc89467)) (q (w 0x21ae2c9851710d5 0x2b7a5b9c45d19e9 0x118c5c14bc583aa 0xe3c1408c3c9797) (w 0x1fbc3ee87b30fa2 0x2b9c6134c178f86 0x26343c64c2188f2 0x1abc4448cff187b))) (q (q (w 0x88c2574c918ad2 0x21641c7885c8447 0x333641d89c09963 0x33ce2c4830b0f89) (w 0x1f3267acd110f85 0x1e9a688c7f30e9a 0x313a68ac7950372 0x33be54e800d19de)) (q (w 0x1ea2688cd110fb1 0x349e3cb87d7139e 0x1d92699cceb0925 0x24bc3f54d398642) (w 0x1f2c3a687d69a87 0x3c09484869a93 0xc0413282209a97 0xf5c5bc8d4d85fa))))) (q (q (q (q (w 0x15c5da4d4f890e 0x35461de800e976b 0x1a7a6a9c3bd00e1 0x1d5421f469f8a2e) (w 0x8945cd47558872 0x9646138589095e 0x2c1a5cdc5970b26 0x116a583c00f175e)) (q (w 0x2c54e4d558eba 0x53c1eb8492953b 0x2b9c17e8487184e 0x20ca6abc12b1066) (w 0x10fa6a7c12b1a9e 0x23fc2ca4d59984e 0xcdc19a800c91ff 0x35761c787dc9ab7))) (q (q (w 0x20526afc49b17b1 0x333c41948159aa6 0x354e6138480999f 0xc02664ccc90ff5) (w 0x3046ac44f789ee 0x358606c80369ab3 0x358e16482cb0ef5 0x359645b88890ef1)) (q (w 0x359e1bd85090985 0x284a6b4cb47167d 0x275c0144a138472 0x9d428e49d786e2) (w 0x14761dd83e484eb 0x35ae019803109a5 0x2d1a6b6c8891641 0x1626b7c6af1112)))) (q (q (q (w 0x14842684d71842e 0xf3426141b7836e 0x22dc0be88a30966 0x228e35b85c70d5e) (w 0x35ce4448d6d1ad1 0xbf417d81231ae1 0x13fa6bacb791ae3 0xc3c1974d7784b6)) (q (w 0x2a7e0058a9e9af3 0x1c5421f81271931 0xd6a64cc48103ba 0x30e26bdc07f0102) (w 0x20242c74d7d984e 0x24a46b34d7f955a 0x4ac3524d818a12 0x2f1c3e04d83897a))) (q (q (w 0x361e4d8878a9b0b 0x2a6c4c3291ad1 0x225418184990436 0x1a926c5c12b1aae) (w 0x363e25e8d8d8976 0x36460948ae71aa5 0x1fb43f985171409 0x13de5bc84f69b27)) (q (w 0xc5413e821719f1 0x2f8e5f1805899f3 0x19826cac8750fa1 0x22643de4d979132) (w 0x69410a824a9b33 0x33ac0fa8290834b 0x1c41e241f5829a 0xc540d58c84842b))))))) (q (q (q (q (q (q (w 0x3652675c83300a6 0xc5466149119222 0x360e6c184869b37 0x85c02881a50d49) (w 0x33e62888cf8834b 0x35f26cec5011255 0x1ec3fc4d9f99f2 0x142c6b94da18fe6)) (q (w 0x27b42c78b3e9ae7 0x964258889f1ad6 0x171c2cb88390b26 0x22dc4448d6d10d2) (w 0x1ad435686b7115e 0x2cfe27d85690d5e 0x12ec3338d8b1a91 0x21a42cb831b097a))) (q (q (w 0x1f2c1bc85690d5a 0x2cec2574b3f967e 0x295c286868f0bae 0x13b427d85930a42) (w 0x266c11987730e86 0x1ab443489110fde 0x1f442b486b70b8e 0x35cc43a450d967e)) (q (w 0x35e2347c597116e 0x1a3c3db89119552 0x9546b585970962 0x20e443485c7113e) (w 0x1adc45b88891ada 0x15a435786b50d5a 0x165a347c50d09f6 0x15a435688691a5e)))) (q (q (q (w 0x165a347c50d0d1e 0x15a435688691a0e 0x1436286868f1553 0x164c2cb85211ad1) (w 0x1a3e3b7873f0e12 0xa5c0be82db0f15 0x12bc2178305014e 0x1a3c36b85c70b12)) (q (w 0x359c261819d0466 0x22dc43888891092 0x1f6a347c4fb06f2 0xc6c6c78b851b16) (w 0x1a3c32b86d10b2e 0x1fe43e78d850ff2 0x1436275850d0fda 0xbe46ac84f70051))) (q (q (w 0x309c6ba8be300b2 0x2bac52244f799f2 0xe9a347c029157e 0x20c03e875f071e) (w 0x21a447c8b6e95d7 0x1bc01c86ad10f6 0x125425d8569089e 0x12f45c788210872)) (q (w 0x309c1dd868f0eaa 0x13ac67c8d9f09ee 0xcac2eb4b3f8a1a 0x12c45cd4d4994b2) (w 0x13a5cdc5971a0e 0x275c5cd843f0976 0x34bc37b889f1ad6 0x222445b85970636))))) (q (q (q (q (w 0x171c35a88390d5e 0x143427585690d6e 0x10e2027c819167e 0x1a3c0b68ba108d2) (w 0x2b9c3778c27199e 0x363c0958d571b16 0x13c28685970636 0x9f418281a48d1f)) (q (w 0x69661385890a22 0x1a945c783bb09ed 0x222425d81a5097a 0x13c3fc868f0da2) (w 0x24420d2c4eb0a1a 0x13de45b888912e2 0x1fe2286c7151b1d 0x13e02781a51b0a))) (q (q (w 0x12bc54b8179065d 0x195c33685ed14ae 0xcc429084f700ca 0x13ec2c985971206) (w 0x55c5b84065871e 0x11242c484af0a42 0x271c44485c710b2 0x1b4c36886d711ca)) (q (w 0xe3c613822500ca 0x69666289dc80cb 0x142c4c882310b0d 0x22bc4448d49065f) (w 0x1cec38285690d5e 0x237428b85210ed6 0x69440c85930b2e 0x25c4197808a89ef)))) (q (q (q (w 0x22dc444886913da 0x15a435786ad115e 0x1d9c39b87010fd6 0x22e02781a509ee) (w 0x13c0458d930ff1 0x22e00880c2809f 0xbf20d2c20f05f5 0x86c028432f84ca)) (q (w 0x13de25e8c590d46 0x1ff43fd8703124d 0x1c564db87fc8d1f 0x19fa40cc3bb16f1) (w 0x6a461d4b3f835e 0x31e42d741a98426 0x1bca5cdc93b14d2 0x126427b4ba19072))) (q (q (w 0x146441e44f7892a 0x35a620b80ac98f3 0x173c647842f0bca 0x25a41bc898d0b1e) (w 0x1ff438887770fa6 0x323e44488710ff6 0x25c46478c2518b9 0x1adc2e387fd116e)) (q (w 0x35ce3fd85690d5e 0x1d546138cf90d1d 0x22dc4b88c8f1ae6 0x1abc35b85c70ffa) (w 0x13fa347c7fb0ad2 0x1a3a647c55d154a 0x15a435788b713ae 0x33cc02784eb0ff6)))))) (q (q (q (q (q (w 0x1fec2b486af1112 0x1e32027c04f0ffa 0xa42347c77f1132 0x309a0a2c145028e) (w 0x126446041479816 0x297c5a58a55092a 0x35e609580709ae7 0x10fa31ac6351685)) (q (w 0x30bc2434d859a32 0x2cc0374c2f8b3e 0x58c23280f09b27 0x30bc59c8a2f093a) (w 0x7ac0fb855d1732 0x28bc00b40f183e6 0x29c05982f3132e 0x13fc0788a27051e))) (q (q (w 0x12f425d83bb07b6 0xb6c5da852b0926 0x5340a78cbc81e3 0x364c0c940f181e2) (w 0xeec1478cbd09fe 0x14ac2498319097a 0x58e5da84bb05b6 0x11940f9c0db006d)) (q (w 0x69c0fb810d020e 0x5340a78149052e 0xb6c07884bb02c6 0x2da400581ec81e3) (w 0x12f459e8b39093a 0x26345b441498976 0xcf46178d5f02c7 0xeec27f821b0292)))) (q (q (q (w 0x2ed42958493097a 0x7b60a781f48293 0x22643ee41f58292 0x1c3c05280a7132e) (w 0x11e4624806f198e 0x13fc59c8a2f043e 0x124c25e83bb17e6 0x1abc44488710a56)) (q (w 0x12ec2b486ad1152 0x11ac0fa81ed176a 0x15a4357887101e2 0x2eba078c04f09d6) (w 0x29410d8b3d093a 0x30bc059812b1aae 0x12ec1dd86ab09fe 0x2ed42958493097a))) (q (q (w 0x3c00586aa83eb 0x1aac19e800a843f 0x12ec4dd85a51abe 0x7d629581f5097a) (w 0x87e19e8ca7043d 0x7b40fa846b0291 0x1abc44488990f6e 0x3c43e884eb0ad2)) (q (w 0x154c2d240f1809e 0x1641dd851d19ae 0x13aa0a4c0290a56 0x3c4027814919f2) (w 0x173c5b68a1c83eb 0xdec1ba858f109e 0x222440f88a90822 0x1abc356801719de))))) (q (q (q (q (w 0x1aa42b48863057e 0x6401a80370076 0x1a9c35586670056 0x87466783bf0782) (w 0x233c18d833d19ae 0x48c6ba8be3165a 0x1540998053062e 0x3c4027852b03ea)) (q (w 0xdee5ed866083eb 0x2cc333cd970d4d 0x1c3e16d84bb0526 0x32f2617c4bd0356) (w 0x16418c83bb1a32 0x15a43578889185e 0x30be0fa80f109d6 0x32ba5f0c49d17c1))) (q (q (w 0x2f840058cfd060a 0x1abc44486670636 0x16246804be18ad2 0x312412581af060a) (w 0x1274005821104de 0x11ac6788be11672 0x199c0d5827d00f2 0x12f425d84eb102e)) (q (w 0x22240fa80f10a56 0x13c61785690d5e 0x14742a98bf48497 0x13c12580590776) (w 0x92e0fa80f10052 0x31240f5870f01dd 0x9ec647859f04de 0x127424b84fd0016)))) (q (q (q (w 0x4842408485014a 0x1abc4448667016e 0x12f440b84eb0ad2 0x12ec078804f0a56) (w 0x1ee2078c1f50496 0x168a0fac7dd1132 0x2e14355424b892e 0x33ec0058c4f1746)) (q (w 0xcf412585a31abe 0x35d45f18b2d043a 0xa5a28ec52b0246 0x7b4522470f83ee) (w 0x34641e0866683db 0x29dc3e54be1816e 0x1c3c0844bf593f6 0x12ec333470f85b6))) (q (q (w 0x6040a88121185f 0x12745fa80c50e1e 0x2f8412581f50b46 0x36542c38305097a) (w 0x13ac232851d03da 0x143c2888a450a02 0x22a43578889116e 0x153c12585690d5a)) (q (w 0x3c6027852b01e2 0x12f414a80bb185d 0x25f43e141ed8356 0xc6c61b888d0f66) (w 0x27cc5138ce9018a 0x11dc23d80bb014a 0x8ec25d84ff0cce 0x1abc44481ed060a)))))))))) (q (q (q (q (q (w 0x14ac25e86ad103e 0x32620f6c1ab19f2 0x33e40f68755092e 0x5246c241ed80b2) (w 0x7b402b83bb0912 0x35620a4c029009e 0x15a40a481ed80a6 0x526078802909d6)) (q (w 0x8ee5228b8903d9 0x2ce2078c0f10292 0x210402841498e3a 0x21243e844658256) (w 0x1c3e29585a28a3b 0x199a420cc9f087d 0x1ba333c00b001e 0x59c59c488d897a))) (q (q (w 0x25f6240843f193e 0x3b25f0cc251879 0x21ec6748c11013e 0xa045688a1c97eb) (w 0x6bc5fa87b3057e 0xe3c42c84d30a32 0x1d0c38684eb0356 0x1f743e187ef0ee6)) (q (w 0xa041af8a1c95a3 0x121c3d983c5057e 0x1d40b383410a32 0x2f843ee8ad110b2) (w 0x153c0148b390636 0x1ad441c8c270912 0x1d0c38686ad103e 0x1fd43e187ef0ee6)))) (q (q (q (w 0x15a4357888919fe 0xa5a50ec0f1009e 0xc1422d8455128e 0x82426982ed070a) (w 0x29c2b18b05030a 0x141c2178427033a 0x36540ec83791092 0x1fbc3a1870d09d6)) (q (w 0x2ce418d87d10f86 0x1ad441c862910e2 0x222467f87f5116e 0x13c50e85690d5e) (w 0xde464e420981e2 0x33fc3e88209128f 0x28742b486af1112 0x5f45aa420981e2))) (q (q (w 0x2f863c487af143b 0x13c2a7802912f9 0xb6c14b497d8412 0x212422a819d08d6) (w 0x2d6c3e884eb0eba 0x35540b380a3193e 0x824240847f1672 0x1abc4448cff116e)) (q (w 0x3c4027897d0ad2 0x7d432c87d08413 0x222467f820916b7 0x3c44be85690d5e) (w 0x25f60788cfe8413 0x309c3d9831d15a1 0x1f0c27587551892 0x207c4be87f5174a))))) (q (q (w 0x1ad435688891072 0x153c01485690d5e 0x125c24e849b01e2 0x25f602782090b3e) (w 0x1abc4448cff16b5 0x82424b897d0ad2 0x121a104c0f1009e 0x25f60b581671aaa)) (q (w 0x14e45838ad1892e 0x92c6af8b39185f 0x222467f4c9d892e 0x335e2b48cc78d5e) (w 0xcef81e2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(2,1148549307223433362),(3,130306960498860),(4,1441256888146001952),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,963876983758012502),(12,106663500726277),(17,106663500726409),(18,562984042308763680),(19,93694038668630720082386979),(20,129758010237125),(21,106663500726279),(26,106663500726289),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,22971214066318568870453252),(32,1245321),(33,1376393),(37,15089778950057228369924),(38,8120729636),(39,1144050660432199899),(40,986391685037899923),(44,13691617436),(50,300846004294961933904160465660497300078596),(51,1441211808303480877),(52,195721459228708),(53,231455587131428),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,15436726471),(61,8389484629),(66,9150562459341116579987),(67,23622574105),(68,954864287079399575),(69,954852741670437013),(78,129660319644891343849947155),(86,1243008891927830546),(87,1243039678521843730),(97,954848893111279762),(104,10256632915856673923090),(105,10256777031044749778962),(106,10256777044239291965461),(114,968380583385489559),(117,819742003801809042),(118,963857191877664914),(119,963870386419859607),(120,9150643534580911136889),(122,153941828894725),(125,9150639029325103300719),(136,65798368007487139863547262943834980356),(138,15121510078609214046209153087049875460),(147,1058466321975730331),(152,981888635099136155),(154,1270046982970499095),(156,102770500975310554949681181),(162,12349350045),(163,8744752106866795282580),(164,77077692019606376702001339),(173,1270064574820999191),(175,4381530377107664070375893198078088),(177,927837191354384505),(191,10805821596),(192,10805821592),(199,15532383713137105600547),(201,102266259726501),(208,188186834760201105790816354310),(209,1315075283132653602),(210,855787295844196525),(212,9482675895966530642083),(214,94569275629730),(219,1612358492499599401),(223,1338772745269375909803418336673796),(224,1058450378587398298),(226,8560329682881567023240),(233,819750800968704162),(234,1035923583082487970),(235,1035927981531652258),(238,1058467972988494019),(239,2194800032385321308686015562851482927395126465505192361988),(243,1333096278779002897),(246,120410819035293),(247,11437553330685045260313),(249,968380583385440407),(250,208921572098134),(252,918838790138994836),(260,77682634544765656125358201),(261,17614096474918247351157474233877225490),(266,8633995072433504403602),(268,4746653364356292294138507117125700),(271,77076843347766401886961748),(273,193529482772582),(276,114859537981652103437107245),(278,1369127825113989160),(279,1441211807900737568),(285,130307900268757),(289,9445804950007913496744),(293,1153061708313092311),(298,1720571878760570927),(309,131405465313438),(312,1071986469256175665),(314,11806479191216153272361),(315,1369121227842879528),(319,97318457409704),(342,824250551969702036),(354,819747501359702073),(362,12618608891991587176502),(390,9150620990741029388412),(391,208915598368797),(407,846779546028302490),(408,210015244214303),(409,93696436745360302324047897),(422,8523849849),(423,3800421137435416928281),(424,1040432681274646678),(425,1612358492768493638),(445,7158174459200237707385),(447,13691822274),(448,1035927978377003071),(449,136901479956628),(451,188022327369750),(453,180325746073608),(461,117661570228418),(462,126457663250626),(463,126458200121538),(464,23622901829),(494,15906513102),(509,631421661544606689548570247354),(519,14027440332),(538,1053942376886517823),(562,8670969634169906749587),(577,1117021358501953596),(582,14832845012),(583,77077249216676666681966646),(593,139652943790294),(595,229253879095315),(600,2883601),(613,23891640325),(623,77077839584549566758051999),(635,5152313938551683502212250819059838),(636,1148520721598955670),(637,8523669583),(646,9150643527432944517240),(654,195727297839140),(660,210015244574767),(669,1148547113099706558),(674,3449161),(690,3800421139086362312754),(696,25233924151),(711,25502392365),(717,1860056470931521615),(718,349852646779453133459220987811490096963742),(727,14351864145614343290884),(728,486435494503677972),(729,14499438098204019703812),(730,14499483139698522718212),(731,14647012050793696116740),(732,14794631044877875544068),(733,15089787958356128956422),(734,3449113),(735,4685954936513042751538),(736,46734747664420),(737,22885146684),(738,3547457),(739,3514721),(740,1058450378587496602),(741,47834259308594),(742,1582216129875072045039775274549252),(743,14610163604140780027908),(744,28454830130),(745,14942204997467551956996),(746,28253503538),(747,14351918195407746891782),(748,188421),(749,14610172612439680614406),(750,3514715),(751,22817710085),(752,3547417),(754,3252501),(757,3252503),(760,22885146732),(762,18858582072),(763,14056698240332883968026),(764,3186971),(766,3383643),(767,1747420847360221218),(768,3219749),(769,3252517),(770,188180185631299740482142339076),(771,195720317820963),(773,3449129),(774,140754200363161),(775,3547433),(776,3186987),(777,210030344265807),(781,2629943),(783,3449143),(786,3547447),(787,3383611),(788,3416379),(789,3416411),(790,981891382267494490),(791,13208440772759499882534),(794,38387342839901100647579680),(795,27985068082),(797,1121523864993988761),(798,3449189),(799,3481929),(800,3514697),(802,3187019),(806,8120868946),(807,3449173),(809,2891897),(810,2809888),(812,8120885333),(814,26296719400042470801031193),(816,873800593164091450),(817,873790697559441448),(819,14020453339808757203102),(820,1067481766225600674),(824,1582161660512826952449269436645382),(825,873787398353469464),(827,828762948092846230),(828,196823789396038),(829,140754200232089),(831,544996034964029478),(833,231454580465702),(834,69787005354763268805314169871267921924),(837,3121515),(838,3416427),(839,208919692771352),(840,307042076882410848209233641476),(841,24092966980),(844,1053948976305422442),(847,4685954936513042726982),(848,227054654545975),(849,1144020968852832382),(850,1116999371088609400),(851,106663500726396),(852,873798394140835894),(853,954869784503271508),(856,495455339551440964),(857,59152836500852785484785768382091804676),(861,101166345371796),(862,117110337765523),(864,8634067138823836876949),(865,968378385838825619),(867,233104854581307),(870,25503309949),(871,118761551593629),(877,981903480318427332),(878,100065759141929),(879,227055258755142),(880,100066833662009),(881,12617973923),(883,1004420374849577106),(884,69827377872955),(885,9371950409822120460434),(887,139652943757487),(889,108208232837426736717086790),(891,210019204644991),(893,195721459228740),(895,77077691974570931257827475),(897,1144042956669296749),(899,139653681233988),(901,1441184869865873447),(903,140754603040990),(905,972895730032459922),(906,208924256477310),(907,1053942376752324662),(908,1540278906014588953),(910,8670974137770540777659),(912,11806479189566885912624),(914,9408807858725817925782),(916,8781713157803979694253),(918,11437260581316170539046),(920,188022595969046),(922,8120844338),(924,2150128559605563465806571963990020),(926,186922681647181),(928,572002236612665394),(930,195720250761257),(932,981897980142665818),(934,66526292648004),(936,11437526295343385591830),(938,1117013668229980356),(940,14094852773211485650975),(942,15436701895),(944,69827377856567),(946,1144016572148334655),(948,210562315886614),(950,572017632728244265),(952,25233924137),(954,94569275646117),(956,1711563583819587691),(1023,100066833408057),(1024,118761551593625),(1025,972895730301067417),(1026,196825936879654),(1027,66525956866098),(1028,3121509),(1029,999917328065355935),(1030,14462598659850004201478),(1031,2089303612203088261587729672962052),(1032,2089281327771555914135819929124868),(1033,70730646787499310638424188),(1034,9408830389920308936850),(1035,1148547112361484495),(1036,1058466322579955899),(1037,2809977),(1038,23892107372),(1039,3383607),(1040,120960977551519),(1041,1541626551262151142884897198227460),(1042,9408956492909703970936),(1043,229253879316500),(1044,6912925781),(1045,93695551328666912121307177),(1046,93694961032856553415655449),(1047,3481957),(1048,28522152004),(1049,999920078253678739),(1050,1148548761293119647),(1051,186926976639058),(1052,3481959),(1053,2941239),(1054,2089303614319446410256819423412228),(1055,3088741),(1056,8117526766917455691931),(1057,140204444598494),(1058,1630371791967707210),(1059,1121518367436087446),(1060,23891451940),(1061,3383655),(1062,136901479940246),(1063,1540287703248683087),(1064,1540287703517159503),(1065,140204444180655),(1066,3137879),(1067,25636626463),(1068,196819964190807),(1069,544992184458739750),(1070,197368176230422),(1071,3088681),(1072,196819964190799),(1073,1148538315932745878),(1074,3088743),(1075,66527836299334),(1076,3383679),(1077,1720503712730832999),(1078,130306960736412),(1079,136904768684201),(1080,3416405),(1081,2924885),(1082,23891640405),(1083,118761684787223),(1084,3514709),(1085,100616656699542),(1086,1153051261945897136),(1087,104465886814358),(1088,986406529182982294),(1089,1153058408234655928),(1090,1121523864994226360),(1091,27985420348),(1092,3416445),(1093,3121529),(1094,129205636817042),(1095,68727597400120),(1096,1040453574143271062),(1097,140754603008190),(1098,1058466323385409690),(1099,3481897),(1100,25502392379),(1101,136901949841558),(1102,186922815889413),(1103,2916357),(1104,27717001278),(1105,25300672537),(1106,69827109044280),(1107,1144036913717887150),(1108,3383639),(1109,3088705),(1110,1950162546661457952),(1111,3449209),(1112,69521130672074320006578286),(1113,3514649),(1114,391859902328913940),(1115,3416421),(1116,11585406543835483824178),(1117,136901479809063),(1118,140754200232119),(1119,140754200355032),(1120,113262516822174),(1121,3137568),(1122,117582129841995038054285318),(1123,136901479809087),(1124,127005875314838),(1125,1153061707843354831),(1126,2941285),(1127,1148521271623344282),(1128,196819494297638),(1129,382851052866928660),(1130,3121493),(1131,1144036913717919911),(1132,12618626915188338229354),(1133,23958904894),(1134,210015244574799),(1135,986392784549527699),(1136,1261038683667202056),(1137,136904768684215),(1138,3449175),(1139,8120631328),(1140,2301984),(1141,252219172996677640),(1142,828762946816958503),(1143,8486506695384983183510),(1144,4685936913318104653894),(1145,572013783364026430),(1146,66526158405700),(1147,5704925264),(1148,25636626487),(1149,140204444573918),(1150,101167350997015),(1151,572025879535648830),(1152,128651249950725),(1153,210015244214327),(1154,3473529),(1155,3448953),(1156,8523817022),(1157,3407993),(1158,1153061706769293471),(1159,544982289659494420),(1160,63140905975311754404091089074960515076),(1161,968391031161823382),(1162,12349243453),(1163,9372067505057135509588),(1164,10330428905398617710612),(1165,1121517267924459668),(1166,8707908155565558743216),(1167,20871880763),(1168,7248502869),(1169,7248453714),(1170,3121273),(1171,8389599340),(1172,23958888556),(1173,8389492821),(1174,544982289659396116),(1175,25502392427),(1176,27985420395),(1177,68727597785143),(1178,8389599339),(1179,188023401275474),(1180,15905824889),(1181,14315015698961427202052),(1182,186923084324932),(1183,15705358483),(1184,563016481123041336),(1185,1261038684740984854),(1186,23622975513),(1187,1117010369560150101),(1188,1121523315103957145),(1189,66524614721561),(1190,231458405670982),(1191,60480052453461),(1192,188573156950054),(1193,1441185969377484837),(1194,193141617416390632146481496068),(1195,100616455241791),(1196,25300926532),(1197,17181909161),(1198,208915598762044),(1199,12349374485),(1200,11073953900),(1201,1612345296145539113),(1202,70730351788226115544768659),(1203,120960574455877),(1204,2883613),(1205,93694961019345754533543961),(1206,117571246064808974679588868),(1207,180325745975304),(1208,23891779661),(1209,117110606168217),(1210,206716306530329),(1211,1612358492768493606),(1212,136901815623844),(1213,11806479191216354689049),(1214,8486502193434623205535),(1215,11806488197316097802265),(1216,68726657941564),(1217,563009334230417468),(1218,12349243429),(1219,153934379556884),(1220,25636626491),(1221,70730351788226115544826010),(1222,991257),(1223,5704925220),(1224,8121057316),(1225,208919558520957),(1226,136901479940159),(1227,186922815889428),(1228,93698614028652486653788198),(1229,8120868900),(1230,1121496923871953046),(1231,25637150847),(1232,22817759317),(1233,22817710162),(1234,22817726549),(1235,186922815889476),(1236,1153061708312830127),(1237,1540278906819895321),(1238,12348530709),(1239,3088727),(1240,2883609),(1241,3407897),(1242,47834259185689),(1243,25502916733),(1244,954864287280816280),(1245,140754602647727),(1246,27716632626),(1247,1612349146650828835),(1248,1396172513293557801),(1249,25569517623),(1250,210562181644356),(1251,3449191),(1252,3137895),(1253,3137847),(1254,1053944575775555645),(1255,1612349146650828841),(1256,954864287079399570),(1257,23690469431),(1258,25301082167),(1259,195728707903685),(1260,24093122670),(1261,140204444549336),(1262,8523817070),(1263,140754200223897),(1264,1076489516310028442),(1265,1144036913717919918),(1266,9150544430646875717796),(1267,9445881488110425194647),(1268,7969952807728964640904),(1269,1153058408100192409),(1270,28186746909),(1271,117110606168211),(1272,9187446923243293974664),(1273,140203504943294),(1274,1153052362061250685),(1275,8389099552),(1276,136901479096343),(1277,66527366406166),(1278,68727597793336),(1279,8634112172072337612906),(1280,1396148323836420118),(1281,1040435979809480854),(1282,69827377873003),(1283,207264049455126),(1284,25703718972),(1285,27985420396),(1286,855785096552456355),(1287,1711484968738431101),(1288,24093106284),(1289,11476992165),(1290,5192551894736947012324129534976008),(1291,1040435979876753577),(1292,1603418369159520364),(1293,13245014476742516326422),(1294,10330568525234946908180),(1295,4685864854623011397657),(1296,210015244632123),(1297,101167352037439),(1298,140754603008222),(1299,92919739654292),(1300,981901272838471763),(1301,71938096854073946102120617),(1302,117109331099801),(1303,1148548761561784510),(1304,210015244607591),(1305,1720503715952541823),(1306,69827109044279),(1307,210564866211900),(1308,23622819869),(1309,70729171056983362311127202),(1310,1540278905007923225),(1311,1058450378654703791),(1312,23019364412),(1313,188022595969094),(1314,15906726044),(1315,963886874597425235),(1316,122608164495519),(1317,140754200355000),(1318,11437553315291949621270),(1319,1643063358686027056311617028407300),(1320,572025876112547865),(1321,13208440772759499759657),(1322,968378385838825625),(1323,2883661),(1324,15497012487293872766980),(1325,2089281327771039405301756061679620),(1326,229254281846834),(1327,999917878961954969),(1328,999917329071923353),(1329,569483248557709473859642834972),(1330,1153058409375523029),(1331,14647124667723489001476),(1332,14351949740946371952644),(1333,28253528146),(1334,1603328202158407701),(1335,128657827389637),(1336,1477224662806372377),(1337,113261375971486),(1338,6198790603742216781847),(1339,188022327517206),(1340,108209781791902498289950756),(1341,186922681647124),(1342,69823399079013472785457310),(1343,1144031967324389459),(1344,27918327870),(1345,14499523693536048365572),(1346,180325611782152),(1347,10330559518033947336712),(1348,1540292101295194191),(1349,1121518367435841689),(1350,10441199443482421362692),(1351,117270416679571600038821892),(1352,69521056876091378421235864),(1353,188022327042067),(1354,188022326992915),(1355,103373414358607431060406296),(1356,3514400),(1357,11474154070013546741786),(1358,1117005968963780728),(1359,927837192025522216),(1360,1153058408100200601),(1361,25569517630),(1362,14027440331),(1363,27985420347),(1364,102263105224825),(1365,11806488233050225704985),(1366,195721458720809),(1367,122606218018963),(1368,69827377848379),(1369,188022327517254),(1370,188022327386179),(1371,14056981968208919986201),(1372,230909925572735),(1373,22951944259),(1374,12961514543364230834529014915990077444),(1375,1663173),(1376,767592345487607844760214749240),(1377,1441185968840581145),(1378,11806488233050225582105),(1379,136904701575352),(1380,188022327492615),(1381,486436594216632370),(1382,22884794418),(1383,209463072669770),(1384,9408875425917119750303),(1385,190221619208218),(1386,1040435979809579158),(1387,51512250320768887432064321741725777961),(1388,15503343722),(1389,100065961246871),(1390,1121518367436087494),(1391,136901949841574),(1392,7261734043144673450944648868192326),(1393,1148521271623344298),(1394,75263528319747960587092117),(1395,104466155413658),(1396,20871528498),(1397,180334269095953),(1398,3800421137436423536662),(1399,3121473),(1400,15906717853),(1401,117110606332057),(1402,120960977592474),(1403,25569148978),(1404,1724175665335251888982071854546948),(1405,68623971403457890512896667250684116996),(1406,3121177),(1407,56630687973426),(1408,56630687998002),(1409,7969822187946138304648),(1410,210474893512765293103008497668),(1411,8486502191234995830942),(1412,544985588529823794),(1413,11437553313642615029798),(1414,68727597793340),(1415,208915598770235),(1416,2883615),(1417,837769594772381754),(1418,1153061707037786271),(1419,1540278906819895327),(1420,15975132599651529965590),(1421,8389599292),(1422,12684599417),(1423,563016481055932472),(1424,25502392397),(1425,104466222637083),(1426,25569468471),(1427,119989023854011543407607812),(1428,1121523315305283753),(1429,579413671530262612657850040474),(1430,1148547110146531482),(1431,1144045709810909342),(1432,186923084324884),(1433,562984042241654809),(1434,1035932928931324066),(1435,1148548761762881719),(1436,140203370725566),(1437,210015244001311),(1438,1148547112294277310),(1439,752167665607172152),(1440,12101528020502976995353),(1441,1720444883825385534),(1442,1148536114761744543),(1443,25502392349),(1444,112162736734356),(1445,118209782268057),(1446,1333096279047479334),(1447,188023401308247),(1448,117658147291287),(1449,968378385838825631),(1450,84628017358724685541613588),(1451,1121499672852316308),(1452,9408915955558946545750),(1453,14020489382900232323193),(1454,9187446939738250166418),(1455,981897982089142466),(1456,990909029701664916),(1457,15906414786),(1458,995399983804268701),(1459,963875333819523218),(1460,927837191354384408),(1461,8043739786223094579355),(1462,1032561981787847661557481783300),(1463,927841590474686518),(1464,871528225472955466282528980996),(1465,75263712913305982071062686),(1466,1121517267924459716),(1467,227056533954630),(1468,13691756731),(1469,954870333856481429),(1470,8486331036854419472534),(1471,140754199961769),(1472,837769594638147638),(1473,120960776315033),(1474,188023401275477),(1475,544992185599647775),(1476,1941701),(1477,1671365),(1478,4706088535477877643381044008992904),(1479,990912328102273171),(1480,3137561),(1481,8523276313),(1482,23019380798),(1483,572004986129989654),(1484,1148520721666203814),(1485,562160594742472112168636382775622680756228),(1486,8539350060382232735795873960894472),(1487,1540348734532976662),(1488,128457740315971775393415238),(1489,1035941175671111782),(1490,113261375897724),(1491,1153061708111470767),(1492,1153061708111732943),(1493,5050889501158213557734320394002586),(1494,855785096552505513),(1495,113261375897751),(1496,1441220604195168281),(1497,102265051635863),(1498,14832795821),(1499,8191340768108593004690),(1500,68726725165106),(1501,563009332888379442),(1502,1053963822665654466),(1503,563009332552622135),(1504,495455339551580228),(1505,495455339551580245),(1506,75264118629069118711857314),(1507,8523849787),(1508,69827377856571),(1509,136903963353241),(1510,131400163369067),(1511,572025879535648827),(1512,873787398823288983),(1513,1153052362060701777),(1514,8389492761),(1515,209462804258884),(1516,140754602934479),(1517,8389599291),(1518,10773362440047520178213),(1519,563016481055924280),(1520,693317150875559858003822182420),(1521,986400481130938538),(1522,120960977461407),(1523,8120918101),(1524,1148544913472209071),(1525,963877533245440151),(1526,7896134314482937823383),(1527,69823399110542519071654035),(1528,860289794953273506),(1529,71939794188730202729169068),(1530,4482942425125996213976074548445342),(1531,3456780219553411529659257746040382752955613188),(1532,927843789497942074),(1533,986405430141468826),(1534,180326819815432),(1535,1148539963388158127),(1536,819742003801809045),(1537,67103352950425747769720981),(1538,206724830511158),(1539,121508518387863),(1540,77077212341207866380173498),(1541,130304477339796),(1542,121508719968428),(1543,121508719968421),(1544,995412628120985753),(1545,68727597391928),(1546,68727597391927),(1547,8486466160787367313532),(1548,1004412130525642903),(1549,130306423758996),(1550,77380661222659848177696918),(1551,130304745775252),(1552,8228243272802927886523),(1553,972894628306198681),(1554,118211795779737),(1555,121510733455532),(1556,8781695141206715383966),(1557,210023767572542),(1558,131407411396755),(1559,631421661839768107726365376703),(1560,1396185707164540963),(1561,1153061707843092655),(1562,873798944366583954),(1563,100065759666233),(1564,8670969634721742938284),(1565,9482675895965591093412),(1566,10201563257),(1567,8707921676260649328809),(1568,614082944839146240964344070292),(1569,1148544910922014895),(1570,64079857598088279416283282),(1571,15503384722),(1572,104465886994601),(1573,69823657405488098287272086),(1574,589329282357246511595123884182),(1575,963883581633183830),(1576,8523364145386782736542),(1577,127006345191593),(1578,999917328065290387),(1579,131406606360739),(1580,1144027566728003710),(1581,71032583252144118314819770),(1582,139648178307193),(1583,1153051260939133103),(1584,127008022913175),(1585,1040449724174753967),(1586,1040449724778561682),(1587,1148531167764930743),(1588,70730278001255318868762810),(1589,14351828114618972332050),(1590,1148540514955804839),(1591,127005808017462),(1592,999917328065044627),(1593,120960709206169),(1594,7969822190145161461781),(1595,9408843898518490169398),(1596,18445208914385243129858577282233401348),(1597,1531343734435389508),(1598,71335294313361752112480407),(1599,1053963273782206618),(1600,1612347497383321641),(1601,102815747006615),(1602,7822266256902535217298),(1603,13758865594),(1604,139653681938558),(1605,12544930002089819488324),(1606,136901815509156),(1607,77380034168494071429333162),(1608,128655343943801),(1609,1148531167496429731),(1610,963886880972759098),(1611,13209012797539590586406),(1612,71032583247640519895449786),(1613,139651869827258),(1614,9445881511752811372759),(1615,102265185853589),(1616,7822239212209657339963),(1617,1693471118910758998),(1618,206720401080441),(1619,1148531167496462499),(1620,486433844296638519),(1621,932350138709885086),(1622,1004422027741290690),(1623,83571004391484),(1624,60480052453398),(1625,68727597785156),(1626,1736901),(1627,9371950410921632088210),(1628,122060556427461),(1629,67405695090315589963759774),(1630,103365435662484),(1631,128105722486932),(1632,7268890965635197247636),(1633,103366442459305),(1634,1053968765165731951),(1635,207273646833789),(1636,1144050657008746559),(1637,9187478466035421986971),(1638,1616848895034712105),(1639,8117553783566612283539),(1640,1616862092395864126),(1641,8707921659766834151599),(1642,14832672962),(1643,128655343722617),(1644,8121057348),(1645,70729761289727380026236996),(1646,11879686292),(1647,1810629),(1648,8670843500392709537940),(1649,873803341943267476),(1650,100616321048724),(1651,1153061707239121071),(1652,100616656683156),(1653,67103500542409230576361641),(1654,117661972267091),(1655,74961998034793680784564345),(1657,1711507508860797053),(1658,102266796212287),(1659,631415616398923211798509772987),(1660,129205167038633),(1663,208922914275453),(1665,7600896323567142273179),(1666,1053944575909773375),(1667,102263105224767),(1668,122060489138370),(1669,13135135722857952739382),(1670,62266837902639098355761298),(1671,1720503712999268458),(1672,9150639020534714417220),(1673,1540357530760216658),(1674,7822239234750920949799),(1675,95119232762004),(1676,990912328102264981),(1677,589330793994100344802803810466),(1678,9150404808061968646292),(1679,106663500767381),(1680,1116992771199557683),(1681,954863182198333499),(1682,12618608891993600458834),(1683,108207347321653604620550230),(1684,1612345297286389801),(1685,103371644043178590817894455),(1686,103366375317668),(1687,1035930177400258623),(1688,106663500800151),(1689,121510263619748),(1690,7600914343464887763102),(1691,12544839930097271914564),(1692,1144016572147818555),(1693,96722699483158729915883626),(1694,1040435979876753583),(1695,70730646904592900950057044),(1696,127005942415508),(1697,1711496516697301094),(1698,4259929638372363518329334689455885696635027460),(1699,14094366414690984108141),(1700,69787045954236333288918209019911389188),(1701,67103463590368790980288686),(1702,8633923006041897058458),(1703,70730351788215668036616339),(1704,986399931912011934),(1705,999919528095088794),(1706,1035949974515966102),(1707,999919526551707795),(1709,927846539149631651),(1710,117656066515015),(1711,140754602909903),(1712,873798943896707223),(1713,92369178271801),(1714,229260523446379),(1715,195721459048525),(1716,10182985580287610781717),(1717,24025817095),(1718,27985420365),(1719,25301065757),(1720,8670956115124821655739),(1721,8080646800014145151129),(1722,1058466322647072955),(1723,8781713157803979710639),(1724,8080606256072827879579),(1725,175926021652497),(1726,8670969634171584471212),(1727,8388976681),(1728,8389304397),(1729,614089292068791743923109716088),(1731,193530690732152),(1732,63140905975311754404091080828623306756),(1733,8670956121172135600275),(1734,1117021911076978808),(1735,136355213623416),(1736,8191340774156175630495),(1738,195727297839212),(1739,14020399296612423319677),(1740,1711494314721255526),(1741,102816686645417),(1742,15905824853),(1744,136355146301525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2454614,get4 s2454614 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2454614 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6c05f8c0b0ab9 0x168c24d8c91081e 0x1d54613848904fa 0x1fbc27588590a2a) (w 0x22dc4eb86b51072 0x32743ee85690d5e 0x3c4677804f0412 0x14e41a08ba49817)) (q (w 0x33c62d18b3919df 0x357c29c8ad11749 0x2d6c24b824b1672 0x15a4357888919fe) (w 0x3c4104804f1816 0x2d6e14082ee8413 0x262a605cd5f19e1 0x24da4c5cd03001e))) (q (q (w 0x33c63de87b9192a 0x6ac5a484331805 0x13c41a8b37184a 0x33ee2448c2709d6) (w 0x1e3267ecbe10fb1 0x34063d987dd143a 0xb6c0538cfd125e 0x366c5a48d2d0572)) (q (w 0x222445981ab16f2 0x33ec2b486af0d6e 0x8240788c270912 0x13ac2a780290a96) (w 0x3cc56d872499f7 0x2ffc6a78d4d0d32 0x105c0c180ad166e 0xc1453485e5106a)))) (q (q (q (w 0x173c69b88f5085e 0x2d1c1bc85891276 0x1c143e6858f1ace 0x1c963fa876b0e76) (w 0x23d42b180271609 0x21241bc8507057e 0x1d0c3e88d950f66 0xa82013c92f0e1a)) (q (w 0xc6c0134bff8376 0x222445b8a2f166e 0x251c3e84027903e 0x1c940138947925e) (w 0x1ab445b88711112 0x33ec2b48bb50d5e 0x13c2a5820901e2 0x7ea013c4eb03b2))) (q (q (w 0x41408181950332 0x2c1c22a80eb102a 0x11fc19d875d1aaa 0x20cc59b8835145e) (w 0x2f8a67dc04f0eaa 0xcec17c8b07076e 0x20d4517848108fe 0x134c14f89bc99fb)) (q (w 0x33f44a38724853f 0x1abc45b88711112 0x9c67d856919d6 0xa42aa80f109d6) (w 0x13c104854b0a9e 0x20cc5da8d4e804f 0x33ae40884d28e4b 0x153c0148c210ea9))))) (q (q (q (q (w 0x33ee027859f092e 0x1abc444894713fd 0x9c24b8cfb0ad2 0x9e10480f1009e) (w 0x1f344ffc3791a21 0xb6c0538be099fb 0x366c5a48d2d0572 0x309c24481ab062a)) (q (w 0x275c3ec84eb0eaa 0x1abc35b88b71166 0x327410480f10ad2 0x34025f0c04f004e) (w 0x34b415c82db014e 0x6ac18a8d9b1692 0x1d546138489125e 0x32e43aa49d793ae))) (q (q (w 0x222445989d69973 0x15a435786b7116e 0x9c1048c9d09d6 0x3072104cbe1009e) (w 0x251a4ebc33913ce 0x15a467e86af1112 0x13c0138c9d0412 0x24bc3ee402781e2)) (q (w 0x826575876681e3 0x27ea3b3c515139d 0xa0431b841b107a 0x153c01487548837) (w 0x279e55387f8928f 0x6ac35d4be18f82 0x25ec05d82b90526 0x12ec613878b0d4a)))) (q (q (q (w 0xc6c25e850d184a 0x14ac01387c1145e 0x14363188029009e 0x289c60ec4690879) (w 0x1a9401481ab0176 0x1fcc62d8c27097a 0x14340148c9909d6 0x1fe43f9854f17c2)) (q (w 0x9c3f989f3004e 0x309c4a3450d809e 0x134c0d7826f0422 0x20943ed8555071e) (w 0x1a0428684970b3e 0x1fcc29587ed17c2 0x279a108c04f004e 0x8ac49d450d804e))) (q (q (w 0x20bc2d78721098a 0x1b1c09981bb0536 0x295c2698449083a 0x24dc55d8501148a) (w 0x19b43408c8f071e 0x1ec428686310cae 0x1c2419f825f04ca 0x1fe43f6876f0e7e)) (q (w 0x126c64e87db0a56 0x1694013804f104a 0x1fcc29582110e1e 0x84601387c1009e) (w 0x121c0fd8d511869 0xa4c64f80bb0082 0xb1c3d8879f067e 0x1e2c4bd82b9057a)))))) (q (q (q (q (q (w 0x1fe43e08ad1184a 0x13c2cf831b0aaa 0x6bc1a08bf483f7 0x2f7430181108457) (w 0x8ac3d8828105de 0x1cfc3848c27044a 0x1f043fc830b0ede 0x14643aa831b033a)) (q (w 0x21641bb84d30a36 0x1fe40348371071e 0x7ec27581118fb6 0x26041b887ed009e) (w 0x171435f8627138e 0x18f4034819d0d96 0x1f04185895d0d8a 0x7ee10880270ff2))) (q (q (w 0x1074303883d037d 0x24dc26984490a32 0x7641c7885906e6 0x1f6c3b7873f0e12) (w 0x2ce4412824d09d6 0x13c2a581fb145e 0x23944c085030fda 0x2574362863d138e)) (q (w 0x9c3fc87c10616 0x18f408841bf8422 0x357c54e4111938e 0x1e7a0fdc341067e) (w 0x7ec3d889c10222 0x1ec2088c61f0f82 0x14e42d241fb9382 0x44459c88250457)))) (q (q (q (w 0x1afc31381bf193a 0x8444c0895d0d8a 0x1fe418587ed009e 0x2e6a088c0270f82) (w 0xbbc1768137030e 0x10bc2858563082a 0xde4424892b084e 0x359c35f86270c9e)) (q (w 0x61e2c486c50c7a 0x1dbc39f87090636 0x1f3c0dfc7c10616 0x26943ed42118ff2) (w 0x152c1088a2f0537 0xc2c2c486c50c9e 0x8463fc87cf0f82 0x193c1088c9d0535))) (q (q (w 0x4443e785890d8a 0x1f043fc830b009e 0xa0457f4111804e 0xefc25d8d828423) (w 0xdbc1b68cf68537 0x6a618a81a88a1b 0x309c02c83b708fd 0x7b428684bf0352)) (q (w 0xcec19e8a9d0536 0x13c2a980270222 0x1fca0f6c54f0052 0x7b43e7829b00f6) (w 0xcec19e8a9d0ff2 0x7b602780270222 0x2fc15c8a1d0f15 0x67414a828f014e))))) (q (q (q (q (w 0x1b1431e85bd00d2 0x1f6c613892f062a 0x2a740f68d5e8a1b 0x13c088833b067a) (w 0x14343aa41ed804e 0x1fcc3d887f90222 0x7b459c450d804e 0x308437f41ed809e)) (q (w 0x152e412833b1b1e 0x14e419d814909fd 0x153c4dd41498436 0x20a43e741498292) (w 0x2de40d245558fb6 0x143401483e10a26 0x1fb42aa8cfb13ae 0xcec24b849d0936))) (q (q (w 0x4440f688250292 0x1202013c027009e 0x59c64f404f9082 0x1e9a088c481087e) (w 0x5263db8d150e5a 0x2d6a0d2c3d7090d 0x7b63de87ad0616 0x1b21f0c1410631)) (q (w 0x258a286c33d1aae 0xe3c352c9c11076 0x7ee0fd87ec8dff 0x1a82387c3e308fd) (w 0x1f443ee87b30822 0xd8426746a18f86 0x5840b5810a8e43 0x20ee1408bf68217)))) (q (q (q (w 0xfea420ccef0b4d 0xc745b743fb87fe 0x93c0aa820a934b 0x121a0aac35506ae) (w 0x1d400983bd025a 0x93e19f85a88417 0x2c124f3c0751955 0xafc3d74a1d8376)) (q (w 0x2b460be8788944f 0x1fac3d789c10f39 0x2c3c18e85f695ff 0x121a2fbc2810616) (w 0x134a5adc47f180e 0xa045654b9b907a 0x1f5c3d6850306f2 0x1e525f0c7cb1597))) (q (q (w 0x21625fac7a70dfe 0x32525fbc5d11072 0x2fde5fb841117ea 0x349c5ac83790d25) (w 0x1a4e28a87dd0f8e 0x1ef43f58be10fdd 0x1ecc38b8bc296b3 0x248a5e1cbf50502)) (q (w 0x1efc3db87c30a06 0x2d645fb85631786 0x1aaa349c5150d26 0xac01a8019030e) (w 0x319c5fc800b0616 0x1a4c60583411926 0xc6c6af8c9d09d2 0x16ac2d185390b4e))))))) (q (q (q (q (q (q (w 0x211457f4693804e 0x1a04344868d0c4a 0x1e8437f87b296b3 0x271c42c46ff8f86) (w 0x2f0c3628cfe9787 0x1a2c5874be18dfe 0x1fac3f78503108a 0x2d64693468b8f7a)) (q (w 0x1a2c5f087b90fba 0xd040b384870756 0x444244848b1316 0x14e42a380290d26) (w 0x32746af85a30a2a 0x9c27485ab0b4e 0x1f3428b87d28a8f 0x1f7c28b87d88d17))) (q (q (w 0x21163ae8b5a8d27 0x32843db498b88aa 0x2bb40d782ae96b3 0x2f8600980ea95db) (w 0x19d428b884b0de5 0x1ac628186fb0d62 0x1efc3ce86a50f5d 0x1a2c2818bce97ef)) (q (w 0x1f443db87cd0fa6 0x140c49486fa980f 0xcb41608a149253 0x6740344c0b807a) (w 0x32664a787dc986b 0x1dac4e68d05030d 0x227c6b5807b0f7e 0x33fc362863d138e)))) (q (q (q (w 0x27362a38c89180e 0x3c40ce8a8b1521 0x271c444884910b2 0xb4c36986d10c7a) (w 0x341c66288131686 0x322460389cd0fea 0x301e013854709d2 0x1fac3e5807b0fdd)) (q (w 0x28441a94c07980e 0x22f45fb4a118a06 0x117456e83851422 0x327e0d789949423) (w 0x1a0436889771686 0x2162650c9311687 0x2f3c3dc8cab93b2 0x301c50885030a2e))) (q (q (w 0x175a5e7c02709d2 0x271c22481b70192 0x165c49d86d311ca 0x1afc5568911061e) (w 0x86457d83770cea 0x1dac39d87050f12 0x2f2c3ec838f0f3a 0x1dac3ec84fb00ca)) (q (w 0x2f3c3df87050e76 0x9c2748c071422 0x211c4228adc80cb 0x107418786b2836f) (w 0xdcc2e888b71112 0xa04340883906ee 0x1e8c3da86f30d62 0xe3c3bb87470e22))))) (q (q (q (q (w 0xb1c64f897a8433 0x35943188681192e 0x8644f582d30f1e 0x6dc3ef87c50f46) (w 0x13a403287f70e06 0x1966038547004e 0x189452688bd0f65 0xe1415c83530d12)) (q (w 0x211c56e8581018a 0x166210cc7fd08ba 0x20e406286d5118e 0x1f7445888591962) (w 0x1ff43fa8cc50432 0x151c01380650f86 0x2ac43f74065980e 0x1943de87f10fd6))) (q (q (w 0x28c468740658a8e 0x86667f86bf10d2 0x16f440089870f1d 0x1e8c3fb892f0d8a) (w 0x273421e80a70432 0x9c2ba854709d2 0x866032854f0052 0x21641c284550fb9)) (q (w 0x288436989c706a6 0x1f0c3fe87f5198a 0x1942ba85470432 0x20043c34219804e) (w 0xde42e287cb158a 0xc2c58789810d96 0x1fc43f587ef0a06 0xa410c87bd0f36)))) (q (q (q (w 0x151c03285750a9e 0x347a032c02709d2 0x12f41c18b7d0976 0x124c0a782908433) (w 0x2d6c2408d1f0776 0x12f422d8ccb0976 0x8661698218861f 0xa3a2a3c98b08ad)) (q (w 0x50c5da8319035a 0xc3c3ae848708fe 0x15ec187c4bd0432 0x19427485998a8e) (w 0x27244b146b1804e 0x1eda458c903108b 0x1f1a463c7b91052 0x1be43af872f030e))) (q (q (w 0xc2c19088f31207 0x240c2088bf49223 0x864190830b1222 0x1ac4463806509d2) (w 0x67446946b1804e 0xde4148828f014e 0x240e1bc8c0a91a7 0xa9a4c3c6a50ef9)) (q (w 0x118c0af498b9396 0x261a0afc0bf05be 0x19724c3c38f14a2 0x1e443bd82810dc2) (w 0x1976190838f130e 0x2b144c3c61b1381 0x19743cb87a90f06 0x1976021821902be)))))) (q (q (q (q (q (w 0x8643d288450ded 0x19743dc8793071e 0x9c35881b709d2 0x166460b465d80ca) (w 0x9c03284e90432 0x22c43d945998cba 0x1f741c787a10432 0x19743e18599036e)) (q (w 0x1666032802709d2 0x270405383830f69 0x1e8c327861f085e 0x226232ec7d306f2) (w 0x1f14274865d0d8a 0x19447d85990ffa 0x32c58c465d804e 0x6e43c786890582))) (q (q (w 0x1ed40af86f30502 0xe3c3ef87a30432 0x1f1432e81b70fbe 0x23ec27480430b32) (w 0x1ef20dbc065004e 0x9c47d87f1178e 0x1960db87ef00ca 0x32a20dbc19d12bd)) (q (w 0x314576459986f2 0x2ebc426465d9136 0x273a135c34104d6 0xde43e946b1999a) (w 0x22c668f86ba908b 0x226a4afc0391099 0x82c1b78c6716b6 0x271c5e18d269393)))) (q (q (q (w 0x1e41ff8d1a939b 0x27ae25e8b5b08b6 0x120423f875d1995 0x294656684269423) (w 0x20a43d44ab186f2 0x2bb61858186959b 0x1c443a387770eca 0x22641408af69633)) (q (w 0x1fc257bc7b514fe 0x2f2e3de87ef178e 0x1f4a5e7c8290f71 0x61a603c7d1178e) (w 0x104437c875f0e5e 0x302e1bc8a510616 0x2b341408321182e 0x2ac260bcbcb180e))) (q (q (w 0xa0460b8c6794fe 0x2b366038bcb159a 0x1e3260bc2bd12f5 0x2f1c3d987dd143e) (w 0x2bde57b87fc943f 0x2f2c1698acd118d 0x52430d8ac4993f 0x1f4c69187950f02)) (q (w 0x35ec0c34ac58fa2 0x271c2e2889f1ad6 0x226436286cb0c7a 0x1e32654c3210616) (w 0x32a43d987a11206 0x2c6658c87fc9207 0xae416e8ac51206 0xf6c699490385a6))))) (q (q (q (q (w 0x12f428a81ad0aae 0x1e945da87930eda 0x24ac3df850105ba 0x1edc3e287c300f6) (w 0x15f423082d31206 0x3662481c57f193e 0x1fc46978787156e 0x118448187bd0fde)) (q (w 0x15fc15c8c9f0afa 0xc84605457d80ca 0x2ade41487dc9207 0x301c6338c071206) (w 0x2b1660387b69207 0xe468984bb19fd 0x193c0c888a90d8a 0x2cc214884d0c96))) (q (q (w 0xa4414780a70202 0x240c2b18bb5181a 0x119c4638ac5159a 0x1942c14acd8af2) (w 0x302e2be8acd05be 0x2f3c5628a1f15ed 0x19460588e3158a 0xd1250fc57d159a)) (q (w 0xe74426826900ea 0x4c62a80e70d86 0x2b36148814d0186 0x20de2b188370521) (w 0x2f3e39d876b030d 0xf0422d8d1f16ad 0x2f3c25e84870eba 0x177c41b82ef021e)))) (q (q (q (w 0x1afc28b864f0c4e 0xc2c44c86e90d8a 0x287c2bc8321180e 0x177e2be8bb5181a) (w 0xc3e2bc830f1025 0xc24129840b0b99 0x12cc1988a21060e 0x1b4c4bf835b0c26)) (q (w 0x5f419086330cde 0x2c2c1198a1c8643 0x18f430f84c31092 0x294418781d90642) (w 0x1ecc1bc8281057a 0x1c343a187730f1a 0x11845668c070bbe 0x2ed46068a1f0af2))) (q (q (w 0x301c5668b190afa 0x15f42bc8bb5181a 0x27aa119ca1f08c2 0x12f41488d1f1aaa) (w 0x24ac3df85010976 0x8cc3db87c300f6 0x2ed42be8c0d0af2 0x8ce50f8547143e)) (q (w 0x1184187c2e10b05 0x8ce1198bca8663 0x15f6050813f0185 0x1594261851517a5) (w 0x1744417837910b2 0x158c48845658822 0x19722efc8c71206 0xc2c1c781870636)))))))) (q (q (q (q (q (q (q (w 0x1f143ef8a7f15ee 0x177c38887470eee 0x6ac1f04187958a 0x15f414982910706) (w 0x81c2ed43e18902 0x56c183815305e2 0x9a42fd85cf068a 0x226c42680030b6e)) (q (w 0x3141c883930f66 0xa04143828912d2 0x171c39e8b9f0886 0x193c47285d50c52) (w 0x262436986d10dae 0x1ff43ee8d070822 0x1c343a187730fa2 0x56e23681870f86))) (q (q (w 0x160c23083e11421 0x2f2c119815b00ca 0x28420c3cc9f02b7 0x61c0ad823305a6) (w 0x61e4be8b0682b7 0x81e140897b0ef9 0x81c3d289cf0f25 0x2b040a48411137a)) (q (w 0x1b2c30f89c70b8a 0x81e67f86c50d7e 0x1ef43e58acb0fd5 0xb4c16e82df040e) (w 0xae418d851511f6 0x14e403281870afe 0x16ac2d38d5f1086 0x20e42b2420782b6)))) (q (q (q (w 0x1ecc20882810ba2 0x1fbc3e888410fba 0x1940c382070f86 0x169c6af88430a72) (w 0x1e9a0adc15b0b56 0x2ec20c3cd23182e 0x2122103c6cb0b8a 0xaf44b54233833a)) (q (w 0x1df2178c61b0502 0x5840c04345863a 0x279c2d443e182a2 0x17460ce82968acb) (w 0x30ba2efc41d12d9 0x186e2d185a71abe 0x1ed43d1898712f5 0x2aaa374c78f0eca))) (q (q (w 0x462409c89915de 0x34ac3d641198bf2 0x24460ca82929207 0x134231dc2df0c75) (w 0xd724b5c51b037a 0x1a1aec07f0102 0xd9c5af40078492 0x25b61fe8cac86cf)) (q (w 0x29f24bdc2e51a71 0x316c0ee497d83a2 0x261e1688d7292ff 0x1b024f5c4971811) (w 0x15c0fc4437886e 0x9ae136826a83f3 0x3132247c49f091d 0x6c01f46c1975e))))) (q (q (q (q (w 0x7e00f8b048037 0x23da01fc39311e1 0xcf42ce48f18822 0x13de24b84f68b3b) (w 0x1aca47bcc690871 0x12c45b846b38996 0x287625d8ce09423 0x6a50fc33f18c5)) (q (w 0x126465d401b80fe 0x16761de859c9443 0x1aaa53ecbc70fbd 0x16ac1154aab801a) (w 0x2c0078aaa8457 0x157c1ee85589557 0x256c19f8bf487bb 0x2b2e3e385ab0456))) (q (q (w 0x2aaa566cc490431 0x56c24e849b1596 0x1ec57f4ac5958a 0x2b2e67f86c50c3e) (w 0x97c1328d9d191d 0x2b2c29585a50686 0x1bfe37f87dc9597 0x8aa565c5ab1596)) (q (w 0x29cc4264aef867e 0x2bfe5778af7975e 0x127424d895b1596 0x1ed2565c5ab02b6) (w 0x29f45808281178e 0x2c1620888f29603 0x25ec58087dd0ffa 0x10441c7865c9603)))) (q (q (q (w 0x2e7a32ec2d314fa 0x19743fe8d07172a 0x278c580889b018a 0x19760ad8acb0dde) (w 0x203a53ecafd1131 0x178c0564acb9622 0x25a425785af02fa 0x2b2455a8289050e)) (q (w 0x171c44e89a7132e 0x1b2432788e50baa 0x178e20888990d8a 0x222431b89b7106d) (w 0x1974562483790e2 0x178c3f7465d918e 0x19743de87d70f96 0x1f042f187da8cbb))) (q (q (w 0x19743fc865d0f9e 0x7fc12e81d68cbb 0xa043a041d78406 0x2aac4148c4e8e83) (w 0x2eac15b4ac59746 0x12f40384b018562 0xcec10f4b198976 0x223625d888c843f)) (q (w 0x14345afc3c11a95 0x704286c073093a 0x4ac5964b718252 0xcf45b8488d911a) (w 0x5e60bc84ae972b 0x357c10f8b151555 0x169a58ac8530b56 0x2f2e24e8bab867a)))))) (q (q (q (q (q (w 0x214c2d58d5f16d2 0x2f4e5738220979f 0x29cc5d784f916dd 0x1640918d4c89f3) (w 0x40c0524bf596f2 0x329c5b841038166 0x2b125b8c88d001a 0x2b1658c806f00da)) (q (w 0x35c0524c078976 0x282447c40d78166 0x28263e987a70fa2 0x1ff43d0876d0f65) (w 0x104445a4c098fde 0xcdc071889a916b 0xbcc0f48ade9817 0x1c0528c7d0ab6))) (q (q (w 0x333c61684e9051a 0x4ac1df848707ea 0x2132606cc0b0016 0x13d468f855b03d2) (w 0x12ec60680510522 0xfd461684e905ba 0x2c09583bf090e 0xbcc44d4c0d9816)) (q (w 0xa4c0038d1f09fe 0x333c1df8c0d191a 0x30b416e84bb0016 0xcd45664c0b9816) (w 0x159c32e8ac51816 0x35c2334ac58976 0x4ac16e84e90b06 0x2b362b3865d180e)))) (q (q (q (w 0x20dc605c8290fdd 0x3142088a770cae 0x102606c28d014a 0x282460681d70206) (w 0x2b341a382fd060a 0x4ac16e84e90b06 0x159c32e8ac5180e 0x121c1dd8be28207)) (q (w 0x4ac08186ef0436 0x159c32e8cf9180e 0x119440c84868207 0x22a448144658256) (w 0x22d44cb838f0c96 0xc140538a090822 0x4ac06b8a49155e 0x170c4cb40d788ca))) (q (q (w 0x15dc60586bb014e 0xc142ae855b1412 0xbf41fa800704fe 0xd1c0058ccf15ce) (w 0x35c61684650256 0x19740818219180e 0x301c23286ef0ace 0x2e8a06bc5670cba)) (q (w 0x23ec6af849d1052 0x35c4468b150b56 0x35e2b3865d097a 0x16a2081c28d0601) (w 0x2b2c26940098012 0x171c14282831902 0x1b143648bbb138e 0x165a2bbc92f0372))))) (q (q (q (q (w 0x195c3688a7713f2 0x20a43f887ef106e 0xb745bf85ab0b87 0x140c3b048b58822) (w 0x1fac3d687ef13f3 0x22d406b88290fe2 0x28262d5895a916b 0x1a2c3e68a050fa1)) (q (w 0x282445a87cb0fa6 0xb4c2e148b581ae 0x331460445c38822 0x27e43d64aaf8ffa) (w 0x2abc41487f10fd6 0x170e45a80d70b86 0xd400c85030aed 0x3c27c8a9f0d32))) (q (q (w 0x2c0068ba51746 0x214c2d58d5f1796 0x35c2b3865d0b86 0x328469f4577916a) (w 0x1f343e88b150fa6 0x35c45a85770f96 0x86206bc5670cba 0x34a2bbc4bd158a)) (q (w 0x63c15e820d00c2 0x16dc0dd82a91616 0x187c1938563082a 0xdd45b640618bd6) (w 0x674030842d0baa 0x2d5c1478611014e 0x2d1c18285cf1276 0x193c44484a70b12)))) (q (q (q (w 0x142c47c86d30da2 0xa0c59340618a12 0x193c2ea8427050a 0x33e40308760831f) (w 0x1d7c37c82e505ba 0x1f5c3e384ed0e5e 0x63c2e740618f52 0x22245858b470ac6)) (q (w 0x23e436986d10c3e 0x35fc15d81b91b02 0x15dc3d480610f2e 0x159c32e87dd097a) (w 0x1f1c397875f0df2 0x18606b87df0fae 0x1843ec807b0fb9 0x313a030c0d70f8e))) (q (q (w 0x214c2d58d5f1796 0x2dc42868c4e831f 0x35c0c78060841b 0x124a030c5670cba) (w 0x1da451840d78246 0xdc01c82b28553 0x15de46082b28a1b 0x4ac0738337112a)) (q (w 0x12ec25e850d0d86 0x356c5be45c385ae 0x38416c8a55092a 0xcd451046119516) (w 0x1da62308a8b14aa 0x11fa33bc0e10ced 0x121a45ac4550eba 0x33441a94a2195b6))))))) (q (q (q (q (q (q (w 0x2b1619a8bac86a7 0xdb44ce81c300e1 0x2672565c45100f2 0x125424c844f14e6) (w 0x121c5de8480933b 0x2c56460889a959b 0x2eb62278b2790f6 0x1e9a58acb151099)) (q (w 0x28825dec781057a 0x288622a84570eba 0x2f8e43583810b2d 0x19de16b86770ed1) (w 0x26723b4c07b0f11 0x25da4cec2d7158a 0x23363fa8849119a 0x23342c486830d89))) (q (q (w 0x1f3465087d08d07 0x202426446838d06 0x1fac1bc8503125e 0x6bc34187cb0fde) (w 0x14542a683050402 0x103406184030522 0x69c5fa8055076e 0x2c1c044819d0356)) (q (w 0x2b2c4ce845b01d2 0x2dfc2e18583127e 0x10416b8ac509d2 0x18d2044c0610cee) (w 0x1c5c4954635864e 0x2e9413d82008cef 0x119444a84991182 0x1a0e3538d8b0256)))) (q (q (q (w 0x362c424831b11b5 0x1b458348098d52 0x12f42328b1900de 0x30fc5b448cd8976) (w 0x12bc280840502fa 0x22242e38585095a 0x236e47c86d10dae 0x4ac052821b0205)) (q (w 0x202646d880892ef 0x202435589771555 0x233424a8499089e 0x12ec0eb819d0d06) (w 0x18d2341c041097a 0x1ecc3fa817d057a 0x2f8a31ac7ef0f1a 0x18d42c486bf10d2))) (q (q (w 0x1540618291060a 0x27440d581a717ea 0xb741988683127e 0x13a4030808910de) (w 0x4ac14680a48113 0x10435184f703ae 0x170c46684bb089e 0x21bc16e84bd0662)) (q (w 0x13a403080891912 0x284c2be81028113 0x18441698a910706 0x1aec0598cb68187) (w 0x40e25e84bb119a 0x187c41b85631615 0x6e447c86d30da2 0x24ac281879d0576))))) (q (q (q (q (w 0x24a43f544f78cee 0x322469f837909ee 0x118416f8103155e 0x40e03080890186) (w 0x2de428783bb09fd 0x2e9428a821b00a2 0x1dea27bcc090d4e 0x13fa2e1c7911726)) (q (w 0x86c28080511032 0x2dbc308c92b185a 0xe8421346778d52 0x171c58589630ac6) (w 0x1b5c327861f138e 0x19dc47c81b90da6 0x165a33bc6e10b86 0x19dc1c087871722))) (q (q (w 0x1b6445680508703 0x5f419388f90436 0x1e9c5de8aab0d56 0x31621c0c3810f02) (w 0xe043e986a30c22 0x233424a849909ee 0x22406184bd0976 0x1df21c0c10300c2)) (q (w 0x5f4568878714a6 0x9fa27bc5c3095e 0x9862b0855704c2 0x1b5c4e385c709ed) (w 0x2240618be30da6 0x32241c0810300c2 0xcbc18040898702 0x2c052828b0187)))) (q (q (q (w 0x4ac23284991832 0xcc2081c4bd0076 0x2eb4437432f89d2 0x126410c833189d2) (w 0x184044815b092a 0x119623089868703 0x18f44448cff0a39 0x322227bc6d30da2)) (q (w 0x2a440ce84f71466 0xb4c198838108ca 0x2240ad8499092a 0x8cc0eb415b80c2) (w 0x1bdc369863d097a 0x61c3db41d78082 0x17140eb87810fa2 0x1ff20c3c6f70db2))) (q (q (w 0x1c443a3877715da 0x75e3e287650fa6 0x1d0418389bf003d 0x33143d986351092) (w 0x1f443f787c30e86 0x18f44e3888919fe 0x1bdc0c386d30da2 0x13a419782dd03ae)) (q (w 0x56c030808903b2 0x1e844e087b2830f 0x26c434742338f86 0x1b5c2e386d11112) (w 0x1ba43e243318dee 0x5c463a842e8703 0x522232c4af06f2 0x2d643ca87a70576)))))) (q (q (q (q (q (w 0x1b4c30f864f08ca 0x52637b86d70b8e 0x522232cd990fdd 0x1194198846105be) (w 0x75c37b86d11112 0x272c37b41498086 0x56c0c3814883af 0x2952044c08900c2)) (q (w 0x52607082d90aee 0x56e01d803708b5 0x1c1439d876b0b99 0xcc634587ca830f) (w 0x22424b85ab0c35 0x1d45af406180c2 0x704036408980e6 0x22604481291aae))) (q (q (w 0x1e343d0834f0f65 0xbea27bc7dd0fde 0x158613f82370482 0x165a2bbc5030869) (w 0x33144a745c3946e 0x14611e80508b9b 0x2c9a308c2d71589 0x285a30dc611175e)) (q (w 0x12e40ad463585ae 0x340ad4677896e 0x2f34270415b801e 0x1a8c01c803b0d4e) (w 0xe625b84b915b2 0x2592341c8f90f4d 0x84c18041a5834a 0x16c61bc85b08d17)))) (q (q (q (w 0x69609581a51065 0x12e425a87250071 0xc0a374c06109c6 0xc9c3d9480997a6) (w 0x22b650983009033 0x237a466c0731011 0xa2c2c148db84c6 0xd1c40448df814a)) (q (w 0x1a8c4fc86a69253 0x12e425b8ad918de 0x114c22688de929f 0x138446088da91bf) (w 0x14d437780c311be 0x253c095892900ee 0x138c25a84b90dd2 0x1c2ad48db80c2))) (q (q (w 0x72c13f8b2b11bf 0x333c2708809176a 0xff41fa84010256 0x1bae25586ef0dd6) (w 0x12e425b8c4712bd 0x2c19a8bee9253 0x1ba437584951252 0x138c25a84b9096e)) (q (w 0x2332375c8db00c2 0x12d4375812902de 0x1ba603086e90972 0x5fa375c33b17d1) (w 0xe6c2704145828a 0x24a62988c2891b7 0x138c2d588531abe 0x23324a7c6e900c2))))) (q (q (q (q (w 0x12e44afc129067a 0x253c24e833d0a76 0x82a29dc0610dd2 0x82e243847f0286) (w 0x12fa4a7cc450d75 0x138c4944965801a 0x32c50d89629253 0x25de1c781b90582)) (q (w 0x19ea465c49b1195 0x2e24014499d88c6 0x1bfe37f87ee937f 0x1bc1e28c870dc5) (w 0x10fc68c857b06de 0x2ec43d644398872 0x17142bdc7870f7a 0x1b8e36286cb139a))) (q (q (w 0x12bc2db81570bb5 0x181c20e82090892 0x2fdc26989370a32 0xdcc265838f1ad6) (w 0x2b04371857b0986 0x23944e385c70b8a 0x1b2c31e861f0a8a 0xae467f86c50d92)) (q (w 0x14040038247051e 0x309c244840f18be 0x93449f89bf0872 0x97c1ee84e90dfe) (w 0x2bbc29c824b0456 0xd0a003c99d1376 0x92e42185a5093a 0x145437f86e319fd)))) (q (q (q (w 0x10e650480070496 0x15ee4bb8563069d 0x2e8c2bd8a09153d 0x2f2c27c818f179e) (w 0x2bfa003c0070872 0x127457f44398682 0x1e00384390b4e 0x1a21ccc9d14c9)) (q (w 0x366a003c439133a 0x357c00346e385ba 0x97c11d8c8e800f 0x16946af824b04ca) (w 0x1c10c80070a56 0x57c2bd8b688477 0x13e45d18a9f0497 0x8ec42989d7031e))) (q (q (w 0x127421c8d5f0086 0x1e504800711f6 0x63e55f8b8909fd 0x160a11dc2f11761) (w 0x118c16f88010052 0x2e0c05f82df028e 0x26945fc414788c6 0x10e66b2868085e3)) (q (w 0xefc24384bb1af1 0x16ac00346ff8936 0x126c24e800e800f 0x354425c82149003) (w 0x310c5a88808934b 0x272e19c84b90562 0x273604f84d90565 0x27344e484b90a19))))))))) (q (q (q (q (q (q (q (q (w 0x1c2c186cf087a 0x169c13585a28a1b 0x9ae00385751196 0x2c522bac9a5176d) (w 0x273424d849d0dce 0x1c2c1843d0a1a 0x9ac2d5857e8a1b 0x232e19f8c3284d7)) (q (w 0x15fc2cf8d3d1a69 0x9ac24d849d09c6 0x1c0a389cb0a1a 0x15fc2cf82b084d7) (w 0x31fc23f8b5109c6 0x9ac55f8ac70862 0x2b52135c007028e 0xb4c1354431867e))) (q (q (w 0x210a135c007096a 0x2696003850d8a62 0x25b627084b712d9 0x126c24e88531251) (w 0x292a4d2c007134a 0x12dc1cd49c98b56 0x15962a085649397 0x27360b384b71599)) (q (w 0x8e418049d18b52 0x30a24fccb49062a 0x9a44b649a99352 0x168c2d2849d0686) (w 0x16ac271853113b6 0x9ae1358007134a 0x1c4a4b6c4b5000d 0x117425c896d034a)))) (q (q (q (w 0x125c56e83970732 0x1545d9496d800e 0x1565ad83c5159a 0xe641cb896d096a) (w 0x9ac24b884715ba 0xd143bf4007800e 0x103c46f82fe84d7 0x122423c820f04f2)) (q (w 0x140c3fc42ff984e 0x103c2ad43458fe6 0x167c17f875488f3 0x127429889a91852) (w 0x205246fc0070936 0x364427c496d8972 0xa6459b83390a82 0x92402849a58dd6))) (q (q (w 0x13840e9827d0ab6 0x4ac24383f107ee 0x30a461384b900e2 0x144419896c80a3) (w 0x16a419e8c29096e 0x237c37589a50a62 0x74e25b8d0880a3 0x2e2c037812b17f5)) (q (w 0x12e42988c29096e 0x2afc0e9849b093a 0x26fc3aa405180a2 0x30821f8c051000e) (w 0x24d434c48df8676 0x20944b6c00b174a 0x12e41f884b711be 0xfc6003849b093a))))) (q (q (q (q (w 0x2b6461d850312c1 0xbd417c8ba5153a 0x154c24384030256 0x2ec4fc455389ae) (w 0x12e42a9847b042a 0x251c6138489096e 0x1bac59c85a3067a 0x1c028853107e2)) (q (w 0x21421f4051896a 0x7244e584e0810b 0x2bc409641c98a86 0x4b63aa802918fe) (w 0x1c24e80510026 0x14404288f6842b 0x12e410a806f000e 0x2145b18028810b))) (q (q (w 0x2c0964085842a 0x12740288007010a 0x102c52740858936 0x12bc2568b1102f6) (w 0x33fc258870d0e86 0x1abc35b88890b8e 0x2c440bd8a4e825b 0x171c4b884af095a)) (q (w 0x33fc36286c90c7a 0x1c2439f876f0ff2 0x856126812d0ad2 0x854412880112d9) (w 0x1440428c27044a 0x1c24d849d0972 0x2d8c1ec855a810b 0x138412e875506fe)))) (q (q (q (w 0x30a400384b70736 0x127424d8531010a 0x309c112821487e3 0x1440428c2907e2) (w 0x14c4003849d0936 0xfc60038cb9010b 0x307223dc0751399 0x15d42a9cc110176)) (q (w 0x89410a847b0686 0xa40888c270912 0x14c459c85a30a9e 0x8560428051000e) (w 0x11ee25b84b900d9 0x236a2a7c07513a1 0x16a41a1856504d2 0x237e009855311b7))) (q (q (w 0x15d246dc4b711b5 0x153c46f88db067e 0x85404280510b52 0x14c41f88489000e) (w 0x14625a808503a6 0x12046a9848913f1 0x115422f8adb1802 0x20d4360839908b6)) (q (w 0x14c424b86eb134a 0x2afc088408580a2 0x14c4517849708fe 0x27aa0e9c08500a2) (w 0x122425b84d7078a 0x159462a8574842b 0xf1624b80770732 0x156c123824913dd)))))) (q (q (q (q (q (w 0x103c10a825f0cee 0x122461383c50d82 0x2142988a2f03a6 0x14c42a78051092e) (w 0x14625a8051092e 0x1c042c4970ea9 0x126c400896483a7 0x30543f74215893a)) (q (w 0x1f64694879c8493 0x31e426943f18fd6 0xe3c4fd88591576 0x1c343ee87f50f66) (w 0xfc4685454f8fde 0x1abc45b854f1262 0x82435688a91072 0x15962b486b50c7e))) (q (q (w 0x343415b82d10dcd 0xf642ad827b0aca 0x12fc0cc85390676 0x8545c58b8906d2) (w 0x9c24b849d0936 0x2e3c1b88051000e 0x1ec20e9c1d314de 0x3140d7883d056e)) (q (w 0x2aec22484d30a32 0xdc432b86811782 0x1dbc38487551262 0xd143f687db071e) (w 0x2a7419d87f90fe6 0x125c028800703a6 0x153a0e9c49d0936 0x20e4454819d19ca)))) (q (q (q (w 0x15a435a86ad009a 0x20ec68542158ee6 0xe8c55d83eb19ca 0x207c4548b77033a) (w 0x1ab402688b70c7e 0x15a41c786af0d6a 0x1cec3b587d90f7e 0x85465987eb0e0a)) (q (w 0xdc421b843b08d2 0x1c24b80510eaa 0xdc4241421583a6 0x1fe43e0830b0eaa) (w 0x74c24b8007042a 0x14e419d82fe83a7 0x2c442eb42158936 0x171c52c85190a36))) (q (q (w 0x1ab435b88af16ee 0x6401580350ad2 0x345d2838f0d32 0x20045d18c4f0016) (w 0xbfe24e849b092e 0x93410a812d0ad1 0x74c613822505fe 0x4b60288007004e)) (q (w 0x162c137894d0d89 0xc2c2cf8501047a 0xe3c1ee855b0f82 0x1fb429c8279042a) (w 0x4b454e87db0ff2 0x14424b849d004e 0x12242078c27000e 0x11e2096c49b03a6))))) (q (q (q (q (w 0x4b465c41d384f2 0x2afc0274215800e 0x59456d8005166e 0x22d422d845f0146) (w 0x11fc240875d042a 0x13e2002c12d00a2 0x2b9c29c85370252 0x2792051c299166e)) (q (w 0x8dc1098041171a 0xbec05f820f0472 0x4b40518b7903f2 0x7e60288007004e) (w 0x6ac0fe82db0081 0x7f60d7827d1986 0xafc4b1885b0f42 0x1fbc3ee87b3071e))) (q (q (w 0xfc40fe885a841f 0x1f6451387af071e 0x20e41078d43125e 0x7f635786b51112) (w 0x15b465282b915e5 0x7e419c8b7903fa 0x12246138051004e 0x24ea0fcc007000a)) (q (w 0x32bc25983090816 0x16a4347831b02fa 0x106c2eb87b31822 0x2c4428a851b0a32) (w 0x20e42e3885909a6 0x1abc35a86b71112 0x1d0c3b9870d0ad2 0x1fd43ee838f0f86)))) (q (q (q (w 0x7e409682250fde 0x7f60288005184e 0x80e13e81ab0405 0x7e60fc8cd703f9) (w 0xb8a051c3390145 0x10cc5a482910356 0x28c5c58c251442 0x309c0968051000e)) (q (w 0x16002848916f2 0x117c64841ab83f2 0x14409681ab0a8e 0x180440641ab83f2) (w 0x2c4428d851917ba 0x171c034885909a6 0x1b14364863d138e 0x1ec40fcc38f125e))) (q (q (w 0x85461382250146 0x1fcc3b7873f025a 0x1443ed87f90fda 0x22051c1ab000e) (w 0x2b8428a817d0572 0x30442a988590f16 0x1ec441c85c506e2 0x7e436386cb0906)) (q (w 0x1dbc39f834519fe 0x1fb43ed838f0fe6 0x8943fc87c10616 0x4b40518215184e) (w 0x2602880070356 0x27dc3fc4005800a 0x28e185878b02fa 0x142a387c108be))))))) (q (q (q (q (q (q (w 0x6ac3fc812d00a2 0x2042002c009000e 0xfac6754009864a 0xe8c5bb8099019e) (w 0xe3c4fd8abb126e 0x22a435a88390c7e 0x3302067c5690d5a 0x96c2ad412d817e)) (q (w 0x13fc11b855a8357 0x122423b8a45081e 0x2140fcc48b184e 0x14ac0288007004e) (w 0x13e2042c0050936 0x313c01a8019019e 0x2dc466788011746 0x127424d8497111a))) (q (q (w 0x83e25d800483fb 0x7b4114815505d9 0xc74140872d0362 0x7b63de830b0532) (w 0x84e19f80d910fd 0x1e6c16481ed0f5a 0x2ec21d8469025a 0x27b425e806f011a)) (q (w 0x2224314881f0b8a 0x1abc35686b9115e 0x2e8c10784ed08da 0x2141b881fd093a) (w 0x126c295802703f2 0x1fbc0028007092e 0xada0f6c56900a2 0x1ad419f88390cf2)))) (q (q (q (w 0x33c2b480c50f66 0x1f745d2838f13f6 0x35da10ac70d0ee6 0x1014052855b08fa) (w 0xe3c4fd83a3018a 0xb241098ac08473 0x11a409682390f2e 0x12f403780bb0876)) (q (w 0x7e40fe84c30a02 0x7b4107852b004e 0x126c028808506e2 0x18fc35788b7000a) (w 0x125c356881f0d6a 0x167c2ab412d800e 0xe8c5b78405056e 0x641c780cf0a02))) (q (q (w 0x2ebc6278209161e 0x2fe40058a73001a 0x1ad409688890c7e 0x7b410a85690d5e) (w 0xdc40fe849d041e 0x14ac01381f9010a 0x1400384970936 0x20c4363408580a2)) (q (w 0xf640d540cf8a02 0x12ec55f837f09fe 0x125c3aa8371019e 0x152c3e087f903f2) (w 0x1440138085104a 0x1c002849b0a56 0x1ef412487ac810b 0x4b625e86fe819f))))) (q (q (q (q (w 0x90411f827d13c9 0x15c288840f0ab6 0x14ac6be812d166e 0x1c0138005010a) (w 0x291423c412d80a2 0x3424088848b0912 0x13a088c97f04be 0x16a2027c1dd1a12)) (q (w 0x1429580850222 0x9c00284bd0cce 0x22240968051000e 0x1202088c5690d5e) (w 0x345a093c1dd024e 0x1c427f80bb0326 0x12f403b83bf0416 0x309c52281110327))) (q (q (w 0x14ac042804f0916 0x1b2088c12d000a 0x90411f84bb13de 0x291425e840f0ab6) (w 0x49c2458c270912 0x9c088812780ea 0x1402880070a56 0x23443ee4111810a)) (q (w 0x7b65ca8a9c8357 0x14042812d009d 0x64c0e98a9c809f 0x122c6138489148a) (w 0x4b40288065009e 0x44400280850a56 0x1440328127000e 0x14042852b025a)))) (q (q (q (w 0x12dc25c806e800b 0x13e1e684ac800f 0x1460be82bd16a9 0x2161fb836b1599) (w 0x44603a83bf176d 0x28aa093c9591949 0x73415b412d84f6 0x2142434193867e)) (q (w 0x73644480f0810b 0x2720e4c4e50391 0x177c54a80cd050a 0xbf452c81a1021e) (w 0x8c40cf89711576 0x22dc45489ed060a 0x1adc45789411322 0x15b428186af0d5a))) (q (q (w 0x1e543e887a7057e 0x1d6c39587c70f9a 0x243a04ec7cf0dea 0x29405381d386f2) (w 0x29dc06280070256 0x10442b486ad1152 0xde45eb892e83f3 0x2740fc87f903fb)) (q (w 0x125c24d81c90676 0x222c078420b800a 0x72410587db1946 0x2744ff84970936) (w 0x125c24d81c90676 0x2c7c3e8409d800a 0x1f62105c7cf0f9a 0x15b40fc86af039a)))))) (q (q (q (q (q (w 0xbf4182820b1b42 0xae421882d116a2 0xcec04e81d11732 0x2f7a04ec005092e) (w 0x1edc3ca87d10592 0x1a820fcc7cf0f9a 0x33fc53b80c50862 0x1ab444488a903ea)) (q (w 0x7e46d085690d5e 0x126c24b81c9013a 0x2acc0fa409d800a 0x1abc35688891152) (w 0x1f3449a87d08393 0x344a0fcc0050f9e 0x222445488d9125e 0x10442b486af0d5a))) (q (q (w 0x7e40028497013a 0xc440ba8a10841f 0x171c109c589095e 0x15a435786b71112) (w 0x83c37c872f0fba 0x84a107c497049a 0x195c47288890cde 0x1f6c3f687f9170a)) (q (w 0x7e410787090e7e 0x27604e8497049a 0xf720fcc92503e9 0x16ac271820f84be) (w 0x14e404e80610456 0x1a204ec49b000a 0x15a2109c3750342 0x12d404e42158392)))) (q (q (q (w 0x8e654a86708457 0x8f604684bb00dd 0x8fe41d88990f65 0x1cb40c58a9302a9) (w 0x171411482ed05de 0x2224314881f1152 0x35bc35786ad0d72 0x348c15f85710502)) (q (w 0x1f443db87a70616 0xe3c0e441558f8e 0x62e3de87a50ae2 0x171c44e84b1047d) (w 0x1adc4388889103e 0xe442b486af0d5a 0x33c10a80330726 0x2c943d4418b8316))) (q (q (w 0x5540c581f583ea 0x2f6c3e8415589da 0x1404e888d0f6e 0x125c04e888d0cba) (w 0x314620418b800a 0x29dc1688c49014e 0x193c4728787132e 0x85623286c5131a)) (q (w 0x265c53b8b110471 0x21c445485c70726 0x1abc35686b70392 0x15a44c687570e4e) (w 0x8e62db86968453 0x1cf45a686910d65 0x1e8415b82c9035e 0x226406284ed1892))))) (q (q (q (q (w 0x104419f823d12d2 0x3140c984b1113a 0x171c019839114ee 0x21c444488971152) (w 0x1ab435b81c9116e 0x85411486af0d6a 0x55414c818b067e 0x2234115865d08da)) (q (w 0x1424b824d013a 0x274446865d0ad2 0x7e400284970456 0x8ac04e888d0cba) (w 0x1820aac005092e 0x55404e8005096a 0x5560178670813b 0x12d45d2837919b5))) (q (q (w 0x1424d849d1556 0x2a7a0c5c09d104a 0x20a455541c990f6 0x313c0c58ba3000a) (w 0x127424d809d092e 0x62c49480608317 0x1424d849d013a 0x62e1b58bb6813b)) (q (w 0xbaa0fcc3070b69 0x8561838355044e 0xc2c15f84b50415 0x89e3e887b70f4e) (w 0x1ab44448cff0d41 0x10445df42298d5e 0x1f043fc87b1068a 0x12d411485690f9e)))) (q (q (q (w 0x2745f486eb067e 0x16a2114c0050882 0xcec04e822b8a72 0x8fe60a87a6847b) (w 0x1f443db8539049e 0x196404e823d000a 0x2c5c40784428483 0x1b14142828311ca)) (q (w 0x1c241a2892f1776 0x1fe43f984110ede 0x223429c824f0f62 0x9043f6865d0f9e) (w 0x27400284410452 0x4c0c54229849a 0xa8c0628863073a 0x3141ce88628317))) (q (q (w 0x93c0fa42418546 0x1ec3df42498a72 0x76c00f407b8f86 0x18dc1d28999030a) (w 0xa0415f82151336 0x33fc3a187b306f2 0x18a431f881f0b8a 0x1ad435686b91112)) (q (w 0x89c03d85690d5e 0x2b34431810f070a 0x93c03b84b700aa 0x92429c8a2f0636) (w 0x1404e8229047a 0x1565928cfe803f 0x62a03dc7c30f4a 0x33fc3d98281057e)))))))) (q (q (q (q (q (q (w 0x1abc3568889103e 0x27403b807b00e6 0x28bc18d801f0ad2 0x2741248539049e) (w 0x156a00fc23d0452 0x97c03b8cd3154a 0x12d403287c30d9a 0x222404e853f145e)) (q (w 0xafc12040658d5e 0x93c03b87b30502 0x28bc25a897f0636 0x2264356881f0a7e) (w 0x93c11481f500ca 0x27411e801f0a7e 0x7e2b486af1112 0x274115833b037d))) (q (q (w 0x7c00287cf0ff2 0x1842a18842803f 0x7e04e8005003e 0x1963df831d0f5d) (w 0x252a03dc0dd10fd 0x24bc3e8418b860a 0x222400281bf8f9a 0x143d385710d5e)) (q (w 0x33405641db8cb2 0x179c5b682a3105a 0x163c1ba85b90b9e 0x222443884110e7a) (w 0x1f62113c139042b 0x76c3ee87a91266 0x8a6202855a83b7 0x257c09480151599)))) (q (q (q (w 0x2cdc29b84f90457 0x76c14c801f013a 0x1466b87d083b7 0x1f7211ec65903b6) (w 0x76e0ed823d19ae 0x1fca11ec5310b51 0x1f6c3e787f903fa 0x27cc0edc00503b6)) (q (w 0x6410a41fd813a 0x3400780350056 0x207c208892d0016 0x1ae42e281390d5a) (w 0x21c44d382bf0636 0x1410f85710d5e 0x7c5b7833d174a 0x2c620fec1fd067a))) (q (q (w 0xefc24382158256 0x7f60ed809d03fa 0xce459e808909f1 0x12ec00b40898532) (w 0xefc25e84870256 0x27404481fd041a 0x363200bc1db003e 0xa6c0f640898256)) (q (w 0x76c00f809d002e 0x1f4411f87b6802f 0xa0439a41fd8cb2 0x5c0fe81f4841b) (w 0x2c1bd41f5800a 0x25fc6498341174a 0x76c0fa801713e6 0x2fca0fac09d003e))))) (q (q (q (q (w 0x121c5da8121148a 0x14f40028111102e 0x7d459e81fd877e 0x7d600b81db013a) (w 0x140fa84b50cb9 0x56a00bc1db002e 0x7c04e81a50456 0x2c0ad41a5802e)) (q (w 0x59c042886282b7 0x56c11e81db82d6 0x7d604e8017003e 0x14541c28867019d) (w 0x76c51781f5034a 0x27400b801f02b6 0x115406f846a819f 0x56c00280cf1102))) (q (q (w 0x33e00b809d003e 0x76c002807b08d5 0x56c06780e908ae 0x1ee00b809d003e) (w 0x5340b3816b1439 0x120424383bb0926 0x1ec4f9800502ce 0x5c04e801f02b6)) (q (w 0x14235854680f7 0x37e49f8bb6819f 0x5361fd89e7145d 0x274002872500e1) (w 0x1ec25b84b902b7 0x9fc0ca8c84834b 0x56c24983e30ab6 0x2ed4091812b05ea)))) (q (q (q (w 0x28bc23f8487004e 0xffc1fb839507e6 0x1ec00b801f013a 0x35a013c1a5000a) (w 0xef42ce8487081a 0x24440028071102a 0x4040828a2f0b46 0x1d40d2893f01d6)) (q (w 0x9c22a886300f6 0x1ec29b8017013a 0x9c10a8894804f 0x2cda013c07b002e) (w 0x1ec04e80270a6e 0x5c03d814d004f 0xedc4f540d7813a 0x41603a8399078a))) (q (q (w 0x41403a83f701bd 0x37e1fd8a2f03fa 0x37c43180e1019d 0x28bc06b81fd020a) (w 0x27400b807b07f6 0x4a45664027804e 0x146d087ce80f7 0x12f404440cf804e)) (q (w 0x7c06781ed112a 0x2d12044c027002e 0x81c44c40d789be 0x41625a80ce81bf) (w 0x41406784bb0739 0x124c3878bf2820b 0x205c0888121176a 0x2cf429e83bf112a)))))) (q (w 0x5ac4f94111800a 0x44454e810510c6 0x33c00f80270112 0x16ac00bc017013a) (w 0x7c5128060803f 0x160028017013a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372529668),(2,2089179),(3,15503581330),(4,2089281327771851134103541122203652),(5,113261375897747),(6,113261375938718),(7,113262785314974),(12,106663500726277),(13,342297763620593673),(17,106663500726409),(18,562984042308763680),(20,129758010237125),(21,106663500726279),(26,106663500726289),(27,106663500767378),(28,139653547876498),(29,109414427410578),(31,572013783364026447),(32,1245321),(33,1376393),(37,15089778950057228369924),(38,8120729636),(39,23622950981),(40,1261055728110739476),(42,1053944575775678519),(44,13691617436),(48,136904634491092),(50,1053944579600760895),(51,1441211808303480877),(52,195721459228708),(53,231455587131428),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,15436726471),(61,70730351788226114873680031),(66,1053964373293850778),(67,23622574105),(69,954852741670437013),(81,1116976278861185083),(86,1243008891927830546),(87,1243039678521843730),(97,103366643802266),(104,10256632915856673923090),(105,10256777031044749778962),(106,10256777044239291965461),(107,9408915964910835785887),(111,68723436609561),(114,968380583385489559),(117,819742003801809042),(118,963857191877664914),(119,963870386419859607),(120,208921571450966),(122,153941828894725),(125,9150639029325103300719),(129,39050514756261587397473790933752791192),(133,7969853728537095381128),(138,15121510078609214046209153087049875460),(140,14351972229807048187922),(147,819738703186198596),(150,8781505963632006348969),(152,981888635099136155),(154,1270046982970499095),(156,102770500975310554949681181),(162,12349350046),(163,136903896244377),(164,9187446935889221238937),(170,193134968324319696343904960528),(175,75263528436841001277137032),(177,927837191354384505),(188,23622557721),(191,10805821596),(192,10805821592),(195,579387977797812130688010534940),(197,103911969505305),(199,130857655902378),(201,1148518522038804630),(208,188186834760201105790816354310),(209,1315075283132653602),(212,1157553209889628323),(213,1612406322665152550),(214,94569275629730),(219,12348334101),(223,208922914488404),(224,1058450378587398298),(226,8560329682881567023240),(228,62266432002201985425260584),(230,229262536564822),(233,66526158405652),(234,1035923583082487970),(235,170986541858943),(238,1058467972988494019),(239,2194800032385321308686015562851482927395126465505192361988),(243,1333096278779002897),(247,11437553330685045260313),(249,968380583385440407),(252,118779765956988535008526340),(253,93700901641122298884218921),(257,1044936280230928520),(260,180335343747089),(261,9150639019426612478008),(262,66525956890679),(263,9445804950007779418287),(264,463918595878379575),(265,484582861853278811651903221000348882829318),(268,1121525515268055208),(273,193529482772582),(275,2556457009602818711601194888502093127517027653341629431812),(276,1071986469256953937),(278,1369127825113989160),(279,1441211807900737568),(281,11437819095297446346855),(284,13540207406371123019780),(285,562997786136993817),(289,9445804950007913496744),(293,22747005700653227370581423764514303413707520532521),(298,1720571878760570927),(304,9445795942808658739368),(309,837769596450103320),(312,1071986469256175665),(314,11806479191216153272361),(315,1369121227842879528),(319,97318457409704),(335,124834799207883084621340695),(340,4685954936513042751510),(342,824250551969702036),(354,819747501359702073),(362,12618608891991587176502),(376,7600896327966262542399),(390,9150620990741029388412),(391,1121523865060974745),(400,1039908018571460211413390245892),(407,136903627448473),(408,9371999958215322099796),(409,93696436745360302324047897),(418,136355146301549),(422,8523849849),(423,3800421137435416928281),(424,1040432681274646678),(425,572015983460925502),(430,175925887434769),(435,119860593516741),(447,13691822274),(448,5152192608034462032235679141650488),(449,136901479956628),(451,188022327369750),(453,180325746073608),(461,117661570228418),(462,126457663250626),(463,126458200121538),(464,23622901829),(494,1153052362061496496),(496,66497967581803813602001044),(519,14027440332),(538,1053942376886517823),(540,197374686240875),(562,208922645839974),(573,15503450258),(582,14832845012),(583,9408843898519027040310),(593,139652943790294),(595,229253879095315),(600,2883601),(613,23891640325),(635,69521130654052226593423442),(636,9408767321931125080118),(637,8523669583),(646,140204444541150),(654,195727297839140),(660,210015244574767),(669,136903896236219),(674,3449161),(682,1117010369560117351),(688,855786745417285800),(696,25233924151),(699,8633895951455629451327),(701,463918594066292761),(702,116558635663509),(711,25502392365),(716,486435494503604279),(717,1860056470931521615),(727,14351864145614343290884),(728,59379332825108),(729,14499438098204019703812),(730,14499483139698522718212),(731,14647012050793696116740),(732,14794631044877875544068),(733,15089787958356128956422),(734,3449113),(735,4685954936513042751538),(736,46734747664420),(737,572025879401054268),(738,3547457),(739,3514721),(740,1058450378587496602),(741,47834259308594),(742,70730646521755042423955541),(743,14610163604140780027908),(744,103366442254373),(745,14942204997467551956996),(746,28253503538),(747,14351918195407746891782),(748,188421),(749,14610172612439680614406),(750,3514715),(752,3547417),(753,68725315903547),(754,3252501),(757,3252503),(760,22885146732),(762,18858582072),(763,563009331009085466),(764,3186971),(766,3383643),(767,1747420847360221218),(769,3252517),(770,188180185631299740482142339076),(771,195720317820963),(773,3449129),(774,140754200363161),(775,3547433),(776,1121499123834806441),(777,210030344265807),(781,9187406393047214530718),(783,3449143),(786,3547447),(787,3383611),(788,3416379),(789,3416411),(790,981891382267494490),(791,13208440772759499882534),(794,1121523313560445097),(795,27985068082),(797,136904768675993),(798,3449189),(799,3481929),(800,3514697),(802,3187019),(806,8120868946),(807,3449173),(809,2891897),(810,2809888),(816,873800593164091450),(817,873790697559441448),(820,1067481766225600674),(825,873787398353469464),(827,127008492937362),(829,140754200232089),(831,544996034964029478),(833,1720491618102927444),(834,69787005354763268805314169871267921924),(837,846779545894019226),(838,3416427),(839,208919692771352),(840,307042076882410848209233641476),(841,9371999949412451016790),(844,1053948976305422442),(847,4685954936513042726982),(849,1144020968852832382),(850,463909248486006825),(851,106663500726396),(852,873798394140835894),(853,954869784503271508),(856,495452587819458601),(857,7220805236920506040623262741954566),(861,101166345371796),(862,117110337765523),(865,968378385838825619),(871,118761551593629),(877,981903480318427332),(878,100065759141929),(879,227055258755142),(880,100066833662009),(881,136901748433065),(884,1144051209248342203),(887,139652943757487),(889,108208232837426736717086790),(891,210019204644991),(893,195721459228740),(897,1144042956669296749),(899,139653681233988),(901,1441184869865873447),(905,972895730032459922),(906,208924256477310),(907,1053942376752324662),(908,1540278906014588953),(910,8670974137770540777659),(912,1612349146650943555),(916,8781713157803979694253),(918,11437260581316170539046),(920,188022595969046),(922,8120844338),(924,2150128559605563465806571963990020),(926,186922681647181),(928,69824491774007),(930,195720250761257),(932,981897980142665818),(934,66526292648004),(936,11437526295343385591830),(938,1117013668229980356),(940,14094852773211485650975),(944,69827377856567),(946,1144016572148334655),(947,1612420065150820393),(948,1053925884077711384),(950,572017632728244265),(952,25233924137),(954,94569275646117),(956,1711563583819587691),(1023,100066833408057),(1025,972895730301067417),(1026,196825936879654),(1027,66525956866098),(1028,8633932013241286017178),(1029,999917328065355935),(1030,14462598659850004201478),(1031,2089303612203088261587729672962052),(1033,572025876112670745),(1036,100064081969215),(1037,2809977),(1038,23892107372),(1039,3383607),(1040,120960977551519),(1041,1541626551262151142884897198227460),(1043,229253879316500),(1044,6912925781),(1045,93695551328666912121307177),(1046,93694961032856553415655449),(1047,3481957),(1049,999920078253678739),(1050,1148548761293119647),(1051,1878102208072556626),(1052,3481959),(1055,3088741),(1056,77380661371296229610676348),(1057,140204444598494),(1058,139652204838981),(1059,1121518367436087446),(1060,23891451940),(1061,3383655),(1062,136901479940246),(1063,1540287703248683087),(1064,1540287703517159503),(1065,140204444180655),(1066,3137879),(1067,25636626463),(1068,196819964190807),(1069,544992184458739750),(1070,197368176230422),(1071,3088681),(1072,196819964190799),(1074,3088743),(1076,3383679),(1077,1720503712730832999),(1078,130306960736412),(1079,136904768684201),(1080,3416405),(1081,2924885),(1082,23891640405),(1083,118761684787223),(1084,3514709),(1086,1153051261945897136),(1087,104465886814358),(1089,1153058408234655928),(1090,1121523864994226360),(1091,27985420348),(1092,3416445),(1095,68727597400120),(1096,1040453574143271062),(1097,140754603008190),(1099,3481897),(1100,25502392379),(1101,136901949841558),(1103,2916357),(1104,27717001278),(1105,25300672537),(1106,69827109044280),(1107,1144036913717887150),(1108,3383639),(1109,3088705),(1110,846779545558491290),(1111,3449209),(1112,873799494055248023),(1113,3514649),(1115,3416421),(1116,11585406543835483824178),(1117,136901479809063),(1118,140754200232119),(1119,140754200355032),(1120,113262516822174),(1121,3137568),(1122,117582129841995038054285318),(1123,963886880972922938),(1124,127005875314838),(1125,1153061707843035311),(1126,8633932013240480686234),(1127,1148521271623344282),(1129,103366441738322),(1130,3121493),(1131,1144036913717919911),(1134,210015244574799),(1136,1261038683667202056),(1137,136904768684215),(1138,3449175),(1139,8120631328),(1140,2301984),(1141,252219172996677640),(1142,828762946816958503),(1143,8486506695384983183510),(1144,5839167568),(1145,572013783364026430),(1146,66526158405700),(1148,25636626487),(1149,140204444573918),(1150,101167350997015),(1151,572025879535648830),(1152,128651249950725),(1153,103371644043195086847918162),(1154,3473529),(1155,3448953),(1156,8523817022),(1157,3407993),(1158,1153061706769293471),(1161,968391031161823382),(1162,12349243453),(1163,9372067505057135509588),(1164,10330428905398617710612),(1165,1121517267924459668),(1166,8707908155565558743216),(1167,20871880763),(1168,7248502869),(1169,7248453714),(1170,3121273),(1171,8389599340),(1172,9408961000906505437342),(1173,8389492821),(1175,25502392427),(1179,188023401275474),(1180,15905824889),(1181,14315015698961427202052),(1182,186923084324932),(1183,15705358483),(1184,563016481123041336),(1185,1261038684740984854),(1186,23622975513),(1188,1121523315103957145),(1189,66524614721561),(1191,7822248241954135670930),(1192,188573156950054),(1193,1441185969377484837),(1194,193141617416390632146481496068),(1195,100616455241791),(1197,17181909161),(1198,208915598762044),(1201,1612345296145539113),(1203,120960574455877),(1204,2883613),(1205,1612347497383387183),(1207,180325745975304),(1208,23891779661),(1209,117110606168217),(1210,206716306530329),(1211,3800421122591674408985),(1212,136901815623844),(1213,139650191056955),(1214,8523364145387386757278),(1216,68726657941564),(1217,563009334230417468),(1218,12349243429),(1219,986407080079843481),(1220,25636626491),(1221,14130485214428430385174),(1222,991257),(1223,5704925220),(1224,8121057316),(1225,208919558520957),(1226,136901479940159),(1228,93698614028652486653788198),(1229,8120868900),(1230,140754200207513),(1231,25637150847),(1232,22817759317),(1233,22817710162),(1235,186922815889476),(1237,1540278906819895321),(1238,12348530709),(1239,3088727),(1240,2883609),(1241,3407897),(1242,47834259185689),(1243,25502916733),(1244,954864287280816280),(1245,140754602647727),(1246,27716632626),(1247,15638159557),(1248,1396172513293557801),(1249,25569517623),(1250,210562181644356),(1251,3449191),(1252,140204444541112),(1255,1612349146650828841),(1257,23690469431),(1258,25301082167),(1259,9445881496906518421662),(1260,24093122670),(1261,140204444549336),(1262,8523817070),(1263,140754200223897),(1264,1076489516310028442),(1265,1144036913717919918),(1266,9150544430646875717796),(1267,113812272791734),(1268,7969952807728964640904),(1270,28186746909),(1272,9187446923243293974664),(1274,1153052362061250685),(1275,8389099552),(1276,918837139931873428),(1277,66527366406166),(1278,68727597793336),(1280,1396148323836420118),(1281,1040435979809480854),(1282,69827377873003),(1283,207264049455126),(1284,17114800297),(1285,27985420396),(1286,855785096552456355),(1287,1711484968738431101),(1289,11476992165),(1290,5192551894736947012324129534976008),(1291,1040435979876753577),(1292,1603418369159520364),(1295,1148544913002389679),(1297,101167352037439),(1300,981901272838471763),(1302,117109331099801),(1304,210015244607591),(1305,1720503715952541823),(1306,69827109044279),(1308,23622819869),(1309,70729171056983362311127202),(1310,1540278905007923225),(1311,1058450378654703791),(1312,23019364412),(1313,188022595969094),(1314,15906726044),(1315,963886874597425235),(1316,122608164495519),(1318,11437553315291949621270),(1320,46734747664434),(1322,968378385838825625),(1323,2883661),(1324,15497012487293872766980),(1325,2089281327771039405301756061679620),(1326,229254281846834),(1327,999917878961954969),(1328,999917329071923353),(1329,569483248557709473859642834972),(1330,1153058409375523029),(1331,14647124667723489001476),(1332,14351949740946371952644),(1333,28253528146),(1334,1603328202158407701),(1335,128657827389637),(1336,1477224662806372377),(1337,113261375971486),(1338,6198790603742216781847),(1339,188022327517206),(1340,108209781791902498289950756),(1341,186922681647124),(1342,8389091353),(1343,1144031967324389459),(1344,27918327870),(1345,14499523693536048365572),(1346,180325611782152),(1347,10330559518033947336712),(1348,1540292101295194191),(1349,1121518367435841689),(1350,10441199443482421362692),(1351,117270416679571600038821892),(1352,69521056876091378421235864),(1355,103373414358607431060406296),(1356,3514400),(1357,11474154070013546741786),(1358,1117005968963780728),(1359,927837192025522216),(1360,1153058408100200601),(1361,25569517630),(1363,27985420347),(1364,102263105224825),(1366,195721458720809),(1368,5704925234),(1369,188022327517254),(1370,188022327386179),(1371,117656066515029),(1372,230909925572735),(1373,22951944259),(1374,12961514543364230834529014915990077444),(1375,1663173),(1376,767592345487607844760214749240),(1377,1441185968840581145),(1379,136904701575352),(1380,188022327492615),(1383,209463072669770),(1384,128653061865505),(1385,190221619208218),(1386,1040435979809579158),(1387,51512250320768887432064321741725777961),(1388,15503343722),(1389,100065961246871),(1390,1121518367436087494),(1391,136901949841574),(1393,1148521271623344298),(1394,75263528319747960587092117),(1395,104466155413658),(1396,20871528498),(1397,180334269095953),(1399,140204444147887),(1400,15906717853),(1401,117110606332057),(1402,120960977592474),(1403,1121509569195262110),(1404,1724175665335251888982071854546948),(1405,68623971403457890512896667250684116996),(1406,3121177),(1408,616563659809352239834249511062),(1409,7969822187946138304648),(1410,572013783364051006),(1412,544985588529823794),(1413,11437553313642615029798),(1414,68727597793340),(1416,2883615),(1417,837769594772381754),(1419,1540278906819895327),(1421,8389599292),(1422,12684599417),(1424,25502392397),(1425,104466222637083),(1428,1121523315305283753),(1430,1148547110146531482),(1431,1144045709810909342),(1432,186923084324884),(1433,562984042241654809),(1434,1035932928931324066),(1435,1148548761762881719),(1437,210015244001311),(1439,752167665607172152),(1440,12101528020502976995353),(1441,15348812566247399841895),(1443,25502392349),(1444,112162736734356),(1445,118209782268057),(1447,188023401308247),(1448,117658147291287),(1449,968378385838825631),(1451,1121499672852316308),(1454,9187446939738250166418),(1456,990909029701664916),(1458,995399983804268701),(1459,963875333819523218),(1460,927837191354384408),(1461,8043739786223094579355),(1463,927841590474686518),(1465,75263712913305982071062686),(1466,1121517267924459716),(1467,227056533954630),(1468,13691756731),(1469,954870333856481429),(1470,8486331036854419472534),(1471,140754199961769),(1472,837769594638147638),(1473,120960776315033),(1475,544992185599647775),(1476,1941701),(1477,1671365),(1481,8523276313),(1483,572004986129989654),(1484,1148520721666203814),(1485,59485042114989304906479123748639342596),(1486,8539350060382232735795873960894472),(1487,1540348734532976662),(1488,128457740315971775393415238),(1489,1035941175671111782),(1490,113261375897724),(1491,1153061708111470767),(1492,1153061708111732943),(1493,1153061707239088287),(1495,113261375897751),(1496,1441220604195168281),(1500,68726725165106),(1503,563009332552622135),(1505,231454580465751),(1506,75264118629069118711857314),(1507,8523849787),(1508,69827377856571),(1512,873787398823288983),(1514,8389492761),(1516,140754602934479),(1520,878301993499820183),(1522,120960977461407),(1523,8120918101),(1525,963877533245440151),(1526,7896134314482937823383),(1528,860289794953273506),(1532,927843789497942074),(1534,180326819815432),(1535,93695551328666912121307171),(1536,819742003801809045),(1537,67103352950425747769720981),(1538,206724830511158),(1543,121508719968421),(1545,68727597391928),(1549,130306423758996),(1551,130304745775252),(1552,8228243272802927886523),(1553,972894628306198681),(1554,118211795779737),(1555,121510733455532),(1556,8781695141206715383966),(1557,210023767572542),(1560,1396185707164540963),(1562,195724143730795),(1563,100065759666233),(1564,8670969634721742938284),(1566,10201563257),(1571,15503384722),(1572,104465886994601),(1573,69823657405488098287272086),(1575,963883581633183830),(1576,8523364145386782736542),(1577,127006345191593),(1579,131406606360739),(1580,1144027566728003710),(1582,139648178307193),(1583,1153051260939133103),(1584,127008022913175),(1586,1040449724778561682),(1589,14351828114618972332050),(1590,1148540514955804839),(1592,999917328065044627),(1593,120960709206169),(1595,9408843898518490169398),(1597,1531343734435389508),(1601,102815747006615),(1603,13758865594),(1605,12544930002089819488324),(1606,136901815509156),(1607,77380034168494071429333162),(1610,963886880972759098),(1611,13209012797539590586406),(1612,963838497361027157),(1613,139651869827258),(1616,9187302777266543353959),(1618,206720401080441),(1621,69826371182679),(1626,1736901),(1627,9371950410921632088210),(1630,103365435662484),(1631,128105722486932),(1634,1053968765165731951),(1635,207273646833789),(1636,1144050657008746559),(1641,8707921659766834151599),(1642,14832672962),(1643,128655343722617),(1644,8121057348),(1646,11879686292),(1647,1810629),(1649,873803341943267476),(1650,100616321048724),(1651,1153061707239121071),(1652,100616656683156),(1654,117661972267091),(1656,12618608891993601294394),(1657,1711507508860797053),(1658,102266796212287),(1660,129205167038633),(1663,208922914275453),(1673,1540357530760216658),(1678,9150404808061968646292),(1679,106663500767381),(1680,1116992771199557683),(1682,12618608891993600458834),(1686,103366375317668),(1688,106663500800151),(1693,96722699483158729915883626),(1694,1040435979876753583),(1695,70730646904592900950057044),(1696,127005942415508),(1698,4259929638372363518329334689455885696635027460),(1699,14094366414690984108141),(1700,69787045954236333288918209019911389188),(1702,8633923006041897058458),(1705,999919528095088794),(1710,117656066515015),(1712,873798943896707223),(1713,92369178271801),(1714,229260523446379),(1715,195721459048525),(1716,10182985580287610781717),(1717,24025817095),(1718,27985420365),(1719,25301065757),(1720,8670956115124821655739),(1722,1058466322647072955),(1725,175926021652497),(1726,8670969634171584471212),(1727,8388976681),(1728,8389304397),(1731,193530690732152),(1732,63140905975311754404091080828623306756),(1739,14020399296612423319677),(1740,1711494314721255526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2454614 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c005800d0d31 0x7e19c85a6802f 0x9e5d78a730391 0x1f3a044c2bd0f15) (w 0x55c151409d86f2 0x10644d540cf82b2 0x111c58b880e820b 0x4462b182850506)) (q (w 0x12ca06dc0db188d 0x18fc33683a90036 0x1fa200dc65110e2 0x97c17d41218826) (w 0x432091c27f04b6 0x30416f84631846 0x24c09e8822829b 0x9cc18f8ac282b3))) (q (q (w 0x69c0e181fe82b7 0x104c20887d4832b 0x12aa0e1c429034b 0x134a0e4c4a5000a) (w 0x10aa0edc56910ca 0xde463d41ed836e 0x42e085814483eb 0x40456f82ad0d75)) (q (w 0xabc085810c8203 0x28b42c181eb03ee 0x42e16c80bf08c6 0x211a086c4e70afd) (w 0x21ba0f5c45d11de 0x25ec39641fd89d2 0x81e4d8878283ff 0x1eaa10ac1a51451)))) (q (q (q (w 0x16c43e4421f864e 0x1f8a115c7d5042a 0x1ff211ec7e70a06 0x1c5c3d9423f8e06) (w 0x1d944bd8b128483 0x9041bc89828493 0x93e3d387af0f66 0x69610a81a50f8d)) (q (w 0x2cba10ac23d0455 0x8ae18082fb02ce 0x93c12dcb810f65 0x29fc00281a4849f) (w 0x9e62cc87a884e7 0x1f1464588d51131 0x1d043e1427b908a 0x222425a824f19fe))) (q (q (w 0x93e12485970da2 0x93e127827b0ff9 0x33b464a8bc704e5 0x50c456424f849e) (w 0x163c6c4859684f7 0x1ed43d9859b0e7a 0x1c8c37687530f4e 0x2224337864f136a)) (q (w 0x12bc33588690cda 0x23e43d4427d82fa 0x19ac434827d0fbe 0x14ec0d2817d095e) (w 0x24bc3e6427d849e 0x85459881be8537 0x5c425a8107014e 0x10c22284af018a))))) (q (q (q (q (w 0x239432781a505be 0x171c36888890da6 0x89c21441078dae 0x1e043c686e1134e) (w 0x41c38d874b0dca 0x1b64327861f0b8a 0x23e419386d30da2 0x12d43834171834a)) (q (w 0x1b142c741bf908a 0x269c2eb864f14b2 0x23c412c832b07d6 0x41c2cb859306f2) (w 0x1d4c3d387b30efa 0x6fc0b887230dda 0x41e127853b04fa 0x23e40b8ca6b0da5))) (q (q (w 0x41c3e387df0f52 0x41e127853b034a 0x2f1c3da80df0f1d 0x1e944e187c481bf) (w 0x29c206fc0df19fe 0x6d440683790812 0x17540ff83331506 0x1f0c15e8c310502)) (q (w 0x1e843d987d10ffa 0x1dcc38687430f1a 0x37e30f854501be 0x1ff43e186dd0641) (w 0x1dcc38687430f42 0x37c362868f19fe 0x41c31d853b096a 0x230c47c40df89c6)))) (q (q (q (w 0x1ecc5c987fc836b 0x12d412041bf8f1a 0x12bc33688890b0a 0x1e220ffc17d1726) (w 0x1d842818215896a 0x18ec0ffc1ff0efa 0x2114213422789c6 0x93e3e986c50c9e)) (q (w 0x9f62c284b5047d 0x1f4c3f48413049e 0x18ec06f81bf044e 0x19ba06fc4e3020e) (w 0x104c0be84af14d6 0x5c62098170820f 0x28f40f7422791f2 0x7be369861f11ca))) (q (q (w 0x90c19e83f50391 0x7bc47c424f9086 0x1122175c7fd03df 0xbfe3ee8c2b10aa) (w 0x11ec00380711851 0x1e35e84b70972 0x2b643518a050d4d 0x1eca183c6bd0972)) (q (w 0x12dc18342eb85d6 0x138c4e480070a2a 0xc1e0be877c800f 0x1fa418fc4191369) (w 0x2e740db80fe8643 0xf4257866f0b7a 0xcce16381b782fa 0xda62c4834b0b2d)))))) (q (q (q (q (q (w 0xdae3c7823f17a9 0x81c3ec81cd0cd9 0xe1417f836b172e 0x804062854d09c2) (w 0x72c1a8831b096a 0x138c2bf89c918a6 0x25240208ac708ba 0x274c10341cd800e)) (q (w 0x10d2100c7df0f52 0x21a42cb892f096a 0xbfe336866b1112 0x19ca183c8f9060d) (w 0xa4456880bb0976 0x1624182817d125e 0x12bc18386d11112 0x10400381c505fe))) (q (q (w 0x1e2718949039a 0x16220e2c2eb0f19 0x222402882eb935a 0x12bc337866d0b7a) (w 0x1c3da878f02fa 0x25244e48201038a 0x1e0e68ac708ba 0x2b1c003844108cd)) (q (w 0xe6059803880a3 0xc144e480510522 0x33fa0e6c4e30b12 0xe844d34201896a) (w 0x285c08042ff9566 0xc6c17f86831136 0x239443485c70b2e 0x1b1435f86c90c9e)))) (q (q (q (w 0x2b1c0038051039a 0x193c362827c80a3 0x1443e98845134e 0x130a028c0071392) (w 0x1fd42c9846f09de 0x1f0c29d84b50fce 0x21a42fe882f1312 0xde44d3864b0ca2)) (q (w 0x1443e887fd19da 0x14600389c90882 0x104c3e1853b0fcd 0x193c43484271312) (w 0x5f4257866f0cd6 0x1f7431d878d06f2 0x12e40d641018ffa 0xa4c10f8315142e))) (q (q (w 0x73618d853b0522 0x2b7c36182ad129d 0x73437b889b142e 0x104c05385970636) (w 0x73631d8427085e 0x29c36888891325 0x4041bc842f039a 0x138c4e4800700a2)) (q (w 0xab65e387b8839b 0x734156853b03e9 0x272400380510202 0xe410341cd89c6) (w 0x2b4201cc8710cda 0xe431d84b5125e 0x1b142c483050522 0x1c02881010c9e))))) (q (q (q (q (w 0x19b425784e31392 0x1fa201cc1cd10e2 0x226420987c50a76 0x19b43278889084e) (w 0x21140be84af0cde 0xe43ef863b0f1e 0x272400380510202 0x12d414d403989c6)) (q (w 0x5f4257866d1112 0x1f443e3863b0f02 0x1c27180510072 0xe618481f8800f) (w 0x8042c882491545 0x12ba028c00705a6 0xb7c0ff410195a2 0x12420e6c00705a6))) (q (q (w 0x1411e41f580a6 0x4142c284b5047e 0x19b4444866f11ca 0x214c12785a4820b) (w 0x1ed43d285ab0a62 0x19b44448899020a 0xb4c271817d095e 0x11040e6800705ba)) (q (w 0xb7c4978214820b 0x9742af41f9800e 0xe1420284e10486 0x23942e38443095a) (w 0x10640fc86c50d92 0x142d585310f0a 0xb7427181050f1e 0x4160e6800705be)))) (q (q (q (w 0x299432789a10f01 0x142d586c50f0a 0x138c3c7878303f2 0x7e60e6800705be) (w 0x33fc18082370245 0xc14238810f096a 0x3c43ec41ff8b12 0x104c25a829b14ca)) (q (w 0x12b4336862b03fe 0x14042ac8557080a 0x14c42d582dd0b0a 0x1c08281f915fa) (w 0x24bc3f140f189c6 0x1457e80f1096a 0x9f2078c10503f2 0x5f4257866d1112))) (q (q (w 0x73408281f901e2 0x103c02b827e81e3 0x2e0c1ef8490820b 0x118c0a68147184a) (w 0x7e60488ad2839b 0x179c05680930c6d 0x8d409e83d10b72 0x104c2c48585084e)) (q (w 0x1dda049c88910e2 0x1a20ffc763000a 0x2322100c56f107e 0x5840a2421598c2) (w 0x51616f89f114aa 0x58600382d301bd 0x90a127cc710ced 0x1eca082c3dd020a))))))) (q (q (q (q (q (q (w 0x9764cc87c30502 0x9f61bc893d0fcd 0x10f20e2c1c50fb9 0xf7c48d429b99aa) (w 0xb7400342ad887a 0x98206fc0df05ff 0x273c5d1426180ae 0x212c47c8c591252)) (q (w 0x1454213864b10d2 0x2bdc5b78413020a 0x2c54f86ab06f2 0x182183c00f001a) (w 0xc1c316800502c2 0x256c007800d0016 0x104c4e288f8860f 0x184374805086d7))) (q (q (w 0x2e9462c836b0c5a 0x2bdc5b783070b56 0x3c00586ab06f2 0x1ce42374051801a) (w 0x17f44b1838d0712 0x62432582851096 0x109c55885030a12 0x104c5d289230b82)) (q (w 0x2e8c0308a9f0e92 0xde402884e309d2 0x2c00c802b0d56 0x2bdc5b7800f001a) (w 0x8c0ec824a80a3 0x2d746278af716de 0x2c006800f00a2 0x198a0c4c9291746)))) (q (q (q (w 0x3400781891412 0x8c0af41898016 0x144231871315ee 0x8e005800d001e) (w 0x118c01184e9061d 0x7bc5b7402380a2 0x2da40c48c5915ee 0x1445ae8c4f0046)) (q (w 0x8e005800d001e 0x14601185691539 0x1aa20c4c0270d51 0x29cc47c859712ae) (w 0x3c006800b175e 0x14602886ad10d2 0x92e0118b1b1539 0x43c23a83cb0b09))) (q (q (w 0xc4418982fd1276 0x21442eb824b060a 0x6401584b51746 0x34007800b006a) (w 0x222400287490832 0x1ab445486af0c56 0x2a740288c590ad2 0xc5c51d424b8046)) (q (w 0x2c404812f00a6 0xc8c192824b001a 0x3164002831b09f2 0x9c178424b80a2) (w 0x2c35381d90496 0x58a013c00f001a 0xec5d781639226 0x313c006800f0016))))) (q (q (q (q (w 0x9e0118a9d004e 0xc1417e810f15a5 0x9c35585891b2e 0x15a435788890c56) (w 0x34005831b174a 0x1d240118a9d001e 0x9e0288c59000a 0x9dc385825309a1)) (q (w 0xd8c237424b86aa 0x18dc14285af05e3 0x18ac0d18a67009a 0xa0c5ff404d8c06) (w 0xc2c33084f9009a 0x185425a8ba30496 0x173c49d85b5002e 0xac28480670a06))) (q (q (w 0x1abc0ec80350032 0x1ab440f86b51072 0x3400786b90b8a 0x143a48d6f0016) (w 0x2e942b4805118b2 0x16140138023153a 0x2a742b486af1112 0x622013cba50046)) (q (w 0x340058027057e 0x7640118a9d001e 0x340058d96804f 0x15a43578889001e) (w 0x1632026c023153a 0x109c1ba84c102b2 0x132028cb311ace 0x26dc4f2404d89f2)))) (q (q (q (w 0x144355804d0532 0x64015819d033e 0x2ab44448871006a 0x18dc45b8027153e) (w 0x8c0028749174a 0xd6007800d0016 0xfbc1b082390a49 0xa141418a7909a6)) (q (w 0x13416181b9139e 0x20e401a8069098e 0x2a7c00c802b112e 0x18dc45b8591004e) (w 0x2c0118a9d174a 0x2a74482800f001a 0xb2454e40198046 0xae0138a9f0046))) (q (q (w 0x104c355803b02c5 0x1abc00c8419189e 0x34005802b0ade 0x1d240118a9d001e) (w 0x15ca00ccbaf000a 0xb2400c8c5913aa 0x8c54e8027153e 0x644528c58806b)) (q (w 0x2a740138a9f0592 0xd435489570046 0x340058baf14e6 0x24bc00b4019801e) (w 0x15bc3578889096a 0x2a7400c8ba30056 0x3c00586a70046 0xc7c3d7400b801a)))))) (q (q (q (q (q (w 0xa42006c7890fc6 0x2544221400f85a6 0x6603b8346802f 0x169a013c37f0879) (w 0xae4f385a50802 0x1eba01dc3410015 0x165a026c79d05ae 0xd2028c59304b2)) (q (w 0xd663b84a1093e 0x1cd20acc5fd0d7d 0xb4452a41638826 0x14d4299800a8313) (w 0x47608e84848347 0x1ff211cc8451915 0xafc3da424b8b0a 0x1c4037800a8587))) (q (q (w 0x5bc405406d80da 0x1c612381ac80df 0x2f12123cacf0b09 0xb4c5be807302d6) (w 0x6940e18d24860f 0x1b20e1c8e50c9e 0x1b20eec1dd1066 0x128400540b98172)) (q (w 0xcf419d800a862f 0x4d6546813486c3 0xc0417d8167068d 0x22241758b3086eb) (w 0xbae337866d0c9e 0x10f21bdc3350b91 0xa2c21d838987be 0x5bc005438d96f2)))) (q (q (q (w 0xe4e2d185a51376 0x117424a82191805 0x28409f857d025e 0xe8e2bc8456872b) (w 0x2c1d4c49f1752 0xc041ba816715b6 0xea41a343b785f6 0x1e403743a980ea)) (q (w 0x28417e83a90016 0xa5425d806d1a3e 0xb4c1db8a13043a 0x59c1ca800a843b) (w 0xa4450982fb0602 0x32da10ec21d051e 0x117425d8847097a 0x2b6c19d80a10afa))) (q (q (w 0x30c10d82fb066a 0x15c1e18728872b 0x6b403884bb0206 0x40e03b84bd08b2) (w 0x15c394853b0785 0x6b403884bb08ba 0xa5414884bd0206 0xcd41368adb072a)) (q (w 0x1dc10d80c305f6 0x40c25a821c8207 0x1f7453287d08207 0x1cb210ec4190826) (w 0x62136c28115d2 0x235c545401980ea 0xe5616c8a551696 0xea6296852f0015))))) (q (q (q (q (w 0x3f407f808f015d 0x1e3c0c58290876f 0x1fec62380d9013e 0x232462980070636) (w 0x3145cb409f859e 0x62e20081c881b3 0xa4205bc0b700d9 0x156a05ec0bd05a2)) (q (w 0x243400543bd84fe 0x21321e2cba9174e 0x1e721f5cadf16ce 0xb7414843f18a06) (w 0x48609087d287f7 0x169201bc0e3006d 0x14e442140e382de 0x1b21ffc00b0392))) (q (q (w 0x24dc3cd40a5814a 0x10643d544058f2e 0x25dc3f0440b8f52 0x10643cc87850f56) (w 0x32452d440f8ac6 0x10ae18e826c8837 0x2a00bc38f002d 0x2f62218c53d0a7e)) (q (w 0x209c2f74433893e 0xcf40054435950e 0x436170810c886f 0x2ca223ac2ff00c1) (w 0x7f223bc46305c2 0x134476447988ba 0x134c2cb80c50f5e 0x271c43484490e32)))) (q (q (q (w 0x13636286bf11ca 0x25c4224815d030d 0x165c6a4863d11ca 0x27b4382876b0e76) (w 0x11ee41c89c70daa 0xfae0d7893f07d5 0x163c3d7847b09a6 0x51c3c4804d03de)) (q (w 0x145c662847503b2 0xbfc1c785210a3e 0xc3e231830e809b 0xa941c3841d0011) (w 0x239408885d5105a 0x146c38886c50c3e 0xaf406587f70a32 0x1ff423681ff125e))) (q (q (w 0x325a004c0050fee 0x1ed46b2868107d6 0x1ff43c782dd0012 0x118c349804d0fee) (w 0x1403081fd08ba 0x29c1c14009899a 0x35942f7803d01fe 0xb1c3fe87f705a6)) (q (w 0x136002817d0f46 0x3594065c66d095d 0x1e3c0be87fd0fee 0x4460028061028e) (w 0xe0e004843910b1 0x1b0c63284531405 0xe1c0b78148870f 0x118452f88030732)))))))) (q (q (q (q (q (q (q (w 0xd8c411414985b2 0x4de238846f026e 0xd541f7817b1579 0x2ab44e784d306ae) (w 0x1b2c31e89c70b8a 0x6e415d85890d8a 0xfae2318582870f 0x57a21cc0bf19c9)) (q (w 0x5120afc043039a 0x145442c44758086 0xacc0cc8b7c88f7 0x1edc599878088fb) (w 0xc7459944838fa2 0x125e49b89028927 0x8a24dc17d0f19 0x1ff224ec0351756))) (q (q (w 0x4407644a59032 0x3ae00880ea81db 0x4ba008c011025d 0x23403640138026) (w 0x286050806c811b 0x1b2095c12b00d9 0x2d403640b38166 0x2c6058806c816b)) (q (w 0x1b2073c0e700d9 0x46c0364125824a 0x47e08f806c8237 0x582036c0bb00d9) (w 0x49446640bb85fe 0x5860f78320825f 0x10d2190c441092d 0x7409b40ab8156)))) (q (q (q (w 0x21c40498b30826f 0x10d66b68d448127 0x125e24f84a117f1 0x7e408b80630769) (w 0x18e209847108de 0xdcc4a083130341 0x3364164820106ee 0x2343c980f10f82)) (q (w 0x1d5c39384b9096e 0x7e625a87bf0a06 0x33c41d58cd3092d 0x23ec29585a508de) (w 0x192c3df88a90bfa 0x248c21385010a06 0x1f0c2d583790826 0x125e03087bb0f6e))) (q (q (w 0x1e92255c8c70f79 0x89c2558497072a 0x125c3e287b70f76 0x41c3bf449780c2) (w 0x1edc03087bb092e 0x20e436a86f6820f 0x1bdc15d898a892f 0x1e940dc87c50492)) (q (w 0x125c26944ab8f7a 0x12ac0628459070a 0x6e4083845d0f8a 0x11e43c987bd0f4a) (w 0xccc3bf4497820e 0x1e4a199c2d3072a 0x125c22e833303fa 0x231452c4333820e))))) (q (q (q (q (w 0x1b142c783958da6 0x134c06288ba892f 0x125c47289c70892 0xe3c65584fb0a42) (w 0x1f1437887570e4e 0xccc3dc87c30f7a 0x134c04c841a892f 0x23944e384430892)) (q (w 0x1f1424b8ab88133 0x112455d8b9a8837 0x13ec20d88e5138e 0x1ef43788757071e) (w 0x1ee43e284970f4a 0x19545a743338666 0x29c0f5843c8837 0x16f407e80ff018a))) (q (q (w 0x1ee422e84af0cde 0xb1c0be803d0836 0x41c3c987bd0efe 0x267419980050f76) (w 0x41e19981070b56 0x41e0838a090665 0x18ba199c5ab16fd 0x23944e3844911fa)) (q (w 0x1b2221ca310da6 0xb4c0034497897a 0x21340b58bea8957 0x5fa26fc2d3055e) (w 0x4240a689e901ba 0x11dc23180bf0086 0x3c43e140dd85a6 0x147c4304107820e)))) (q (q (q (w 0x5fe1cb8cd48213 0x12b425783cf12a9 0x34c40b2801288ef 0x139c0b2801089cf) (w 0x139e281878882cb 0x13be3d082c70f19 0x13bc1f882c709cd 0x1f340d28a7a89df)) (q (w 0xa4c21c80a700c2 0x212457987cc89f3 0x13e40ce8775048a 0x134c34088b710e2) (w 0x6240d787d9071e 0x1f62122c7eb15be 0x1f6227cc9df1052 0x16ac11f8145160a))) (q (q (w 0x13e628187eb09f2 0x2fc231814d1605 0xc6c27c87cd029b 0x9040038043048a) (w 0x140c16482bb068a 0x9161f884ef0572 0x13e63e889df156d 0x8fc0a28cc51931)) (q (w 0x5343e884f90b56 0x90400387ef0086 0x1e8416482bb068a 0x91627782b9048a) (w 0x1f62277c5030f99 0x142c0c345198a06 0x1c14342452d8a06 0x5744fd85030a16)))))) (q (q (q (q (q (w 0x1442cb88af0a5a 0x15b435688690b26 0x12c44f68a570c26 0x1adc45788690b8e) (w 0x184a297c56d0d5a 0x36c22c45358ca6 0x14f6141863681b7 0xe5e1cb84b901cd)) (q (w 0x24a229fc0bb00c1 0x224c2ab834107ea 0x16ac46585310a1a 0x140c3f5454789c6) (w 0x153625583448a97 0x68e0d188c109c1 0x23222a7c99f0ac1 0x12e427384b71ac2))) (q (q (w 0x8f22a9c2450596 0x3146988731010a 0x72c27083fd1192 0x21625b84b90a66) (w 0x1dc042854f198d 0x15b435688a910d2 0x21611f83450aa6 0x8fc28a89dd0689)) (q (w 0x139a1fec4ab0a62 0x14ce06280e11286 0x165c19585350a59 0x171c4f6805114ae) (w 0x1ab435b88af10d2 0x138229ac2450ad6 0x123a2a7c4e50396 0x22cc299845b15aa)))) (q (q (q (w 0x14d42b5823f0d6e 0x153c12283f10532 0x16b2247c54d07fa 0xfd42ab85358956) (w 0x74426c88c118da 0x123c630845b00de 0x8fa2afc50107fa 0x1596005849f0b2e)) (q (w 0xcd411f898903f1 0x1ab44348565067e 0x138427183450ad6 0x1bc630845b0abe) (w 0x153c122848f0636 0x22942a641f987fa 0x114c247c2b30572 0xcfc11f81d10636))) (q (q (w 0x331c2b5445383f2 0x138c1a2454d848a 0x16b22afc4e50a9a 0xe5c2ac82b30746) (w 0xcd412f84530abe 0xff428081d1067e 0xc6c24743a383f2 0x2c1a0823f01d2)) (q (w 0x114e0fc83990746 0x114c0e585350209 0xe8c005834107fa 0xcdc2af81f90732) (w 0x7e41cc83a30016 0x25f41cb82b68747 0xe9a1cbc3a303f2 0xe9e01e81e504e2))))) (q (q (q (q (w 0x18fc1d3818909cd 0xd142b586b5112e 0x6bc15882b90a02 0xff425580e9056e) (w 0x72c1f884db070a 0xe8c1cb80e9056e 0x281c2b741cb83f2 0x314c1588245018a)) (q (w 0xd144c684e705a2 0x1411e81cb0a32 0x1ab20fcc5010a8e 0x154c1c2856d0dbe) (w 0x151c1a2854d0a9e 0x1411e81f90672 0x72c28c83fd0a02 0xe6c255808483f3))) (q (q (w 0x13942a784b7123a 0x72c28c83fd0a02 0x14bc1a2408583f2 0x8fc04282450956) (w 0x2160e5851903f2 0x11c419e83051645 0x8f420c8cff0b12 0x222447c823f000a)) (q (w 0x1ab443486af0c56 0x14c441a41cb8ae2 0xe5e47c823e83f3 0x15c4356886903f2) (w 0x21412081cb0a32 0x21402a82408397 0x43c1f4847280ab 0x142412680c30a5a)))) (q (q (q (w 0x15941cc824e83f3 0xd2c27381f90016 0x12b4257898d02ea 0x171c35688690c56) (w 0xc4c18281cb0d6e 0x15c435788890b12 0x1411e80850482 0x176409a41cb80aa)) (q (w 0x106439884af08e2 0x8d418981cb0a32 0x1411e85890962 0x1abc31588890a12) (w 0x1adc2e386ad1152 0xb9404282410ae2 0x1ab4434839700aa 0x15604282410ae2))) (q (q (w 0xfaa042c27706b5 0x3c41a2413585be 0x72e2a5805580aa 0x25c49d82e718d5) (w 0x12c431b847102ae 0x10642228a39095e 0x127c18b41578c56 0x162411a815683f3)) (q (w 0x1adc44488a90b8e 0x20da0abc6af0d5a 0x55c2b4424f8826 0x26401e896e85cf) (w 0x241ca83f10a8a 0x142c65584fb0a42 0x139c221873b0ed6 0x140308147047e))))))) (q (q (q (q (q (q (w 0x72c1c780551202 0x42c021431785a6 0x20dc27384ef029a 0x290c20d865702fa) (w 0xb4c18b823d0832 0x8fa085c1cb071e 0x258c47c83f11412 0x196c47288390da6)) (q (w 0x9040e5838f1486 0x141cb43178216 0xfc400488588697 0xd2c36989c712c6) (w 0x42c1208317047a 0xa9a004c1cb071e 0x9140dc896310ee 0x154030845d07e2))) (q (q (w 0x187c0e580090a32 0x8fc2bb8241138e 0x2428c8479000a 0x2462085c05500c2) (w 0x29c4c384e702fa 0x9141f885bd087a 0x1174369810b03fa 0x2428c805500c2)) (q (w 0xc5c29981ea862f 0x11740fe83f1048a 0x2428c805500c2 0x42e369810b0b7a) (w 0x1174280802911c5 0x902014c05500c2 0x8fc085802911f2 0xa60048519000a)))) (q (q (q (w 0x42c0028d47047d 0x5f401e88ea8217 0x29c085898709ce 0x11e421e83f1048a) (w 0x154030845d0052 0x139a014c0090a32 0x9140218145036e 0x146416981fd07e2)) (q (w 0xbac25740558012 0x13bc273817d05a6 0x2428c845d08c2 0x15602a8029047a) (w 0x16ac2778227047d 0x11840fe867b02be 0xa411e80090a32 0x2d02085c0550482))) (q (q (w 0xa1432885af0c7e 0x24ec0dbc4270506 0xde4558873b0ed6 0x2942113c5030a16) (w 0x2ac11341b7836e 0x240428484ef0826 0xaf40e58029047a 0xfc401e80550482)) (q (w 0x1272113c10b09ce 0xbae2d588530866 0x196083806504d9 0x61c063898b11f1) (w 0x1db42bb85210a3e 0x142c03282eb047e 0x2428c85090a06 0x6e408584e7057a))))) (q (q (q (q (w 0x15412081cb07e2 0x225c0d081e2818f 0x140c310873b0ed6 0xfc40dc85091616) (w 0x41a18bc2410396 0xc5c11f82eb0926 0x72c2b1841f0842 0xa411e80090a32)) (q (w 0xf402a8241057a 0xc5e08584e707e2 0xbac11f85770049 0x140c189817700ca) (w 0x6e427382bd018e 0x42c12081cb07e2 0x196004851900aa 0x31e2bb8aa30b11))) (q (q (w 0x270418e81131535 0x31c11f82eb020e 0x1942b183170626 0x14640e581fd07e2) (w 0x904014823d0012 0x1b4447c406580aa 0xb745048837047e 0x117427782270826)) (q (w 0x8f4004851900ca 0x2602a82410052 0x133a014c2d115e5 0xd1202ac4d304ae) (w 0x3092032c009131a 0x13bc063cc7319be 0x12c403284e70126 0x1adc0ab85c70a32)))) (q (q (q (w 0x240428485690d5e 0x1411e8009068a 0x14245a3852c80cb 0x20e408486af1112) (w 0x1ab443485290d6a 0x215c0e58065047e 0xd142b486ad10d2 0x26032823f0012)) (q (w 0x1112032c313111d 0x532064c4190192 0x42e2c184e90086 0x57a089c46305b2) (w 0x145c65587a9065e 0x1eb44ce85ab0f6a 0xb7c08987af1292 0x89e21b85a68397))) (q (q (w 0x1b44518423f8a6e 0x32e50580ca8483 0x72c3be800917a9 0xaf66b28b4284af) (w 0x1e4218bc1b90855 0xd2e08382811412 0x140c63d88730985 0x1ac43d0439586f2)) (q (w 0x9a1cbc7b30fde 0x7e2013cc0117c2 0xe6e2d185a50676 0x4aa1d1c4070959) (w 0x12241d3c4850976 0xfa66ba84bd0776 0x3a1f8c0b70149 0x2cc42c480a7060a)))))) (q (q (q (q (q (w 0x2c5f2871c87fb 0x4ac1bd848515ea 0xfa20eec4bd03ba 0x12ec0ee4407933e) (w 0x85c18a830083bb 0x53220fcc270256 0x7b4263442b85be 0x2920f6c8b710e2)) (q (w 0x337c21e4437821e 0xa42221c45d1236 0xb641f5444580da 0xcdc19a800a88a7) (w 0x59c008448f85f6 0x1f7c1a787b4893b 0xd3c2b18976869f 0x10ea1a7c7b50fbe))) (q (q (w 0x142454740b5816a 0x24bc3fb41b7836e 0x1a045bc88890206 0x3c43f886f30702) (w 0x1e8c3c787b50582 0x9a1c0c3850ffa 0x117456e845902da 0x23821c0c381004f)) (q (w 0x246c32180a70bc2 0x1e3c1b883df074a 0x3c45d044cf870a 0x1ff40be80ff0be6) (w 0xe14267843d014e 0x1ed4160845d007a 0x133e1c087a30f1e 0x11640b68c010559)))) (q (q (q (w 0x11741c084cf15ba 0x359410c87f68703 0x5f416380ff0bde 0x1e3c01e82d30ffa) (w 0x10f405383810f46 0x12ac1c044cf88ba 0x3f2267c4cf0703 0x178426dc17d058e)) (q (w 0x7ac06283a50c86 0xe1426783710702 0x7ae3d1878f007a 0x3140be88e909b5) (w 0xf422e81eb08b2 0x1fa20f5c7a30f1e 0x2264083853b07fa 0x1ff43e988711112))) (q (q (w 0x21140db892a8703 0x1f4c3bb87110e8e 0x1fc403081210156 0x1f4c01e87b50176) (w 0x1e8c3fe878f058e 0xe044d940ab83d6 0x2ae0f5878f0156 0x108c055814901bd)) (q (w 0x162418288d28293 0x268432782df0d8a 0x52403087e90242 0x52621187fd0156) (w 0x2ac0a481cd0fa5 0x10c21540ab8086 0x2d3c04986568293 0x1c443f880610fd2))))) (q (q (q (q (w 0x1ff43e987df0eee 0x3cc05584ab036f 0x2ec0db41498292 0x5240af80f30156) (w 0x1fa410c804c8293 0x1f7c3f8841b069e 0x1e8c0a4878f02fa 0x1363fe80f10156)) (q (w 0x40a055c3050205 0x6bc5724149871a 0x4ec09e80fe836f 0x4741e080a48277) (w 0x16da08ec14f0296 0xdfa09ec5cf05e2 0x26f20f5c43d0976 0x7cc0524287850e))) (q (q (w 0xd3e25d806c85e3 0x114c1c0c0410405 0x13a404f8061184e 0xe36002804d05ae) (w 0x13427483eb0701 0x13461382dd000a 0x37c0304381800a 0xe06002838d0702)) (q (w 0xe365a58b3514a9 0x1c521d2cd3108b5 0x268432788d30d8a 0xb743e987e90242) (w 0x229a090c53f009a 0x1f1461c83e90dde 0x11743da81110476 0x1fc420d87e90702)))) (q (q (q (w 0x108c48b878f02fa 0x118c02082dd0406 0x44602684e90242 0x108c48b83830fed) (w 0x80e090804d05ba 0xfec21f8c871715 0x80c0ee84bb00da 0x1042748111032a)) (q (w 0x1fa41c0804d05ba 0x5f43f887fd0836 0x108c48b84630f1e 0x7f402682ff0242) (w 0xb840854041809a 0x6741828c8c809b 0x19d435f84c50b0e 0xc4c28485d28217))) (q (q (w 0xd72088c5890b0a 0xc14090c56b1156 0x217c0f34195852a 0x3c43b942038ad6) (w 0xb8607f874a8477 0x6521c0c00913f9 0xc141ae41958592 0xc9c0b181fe8707)) (q (w 0xb443a98d7b053a 0x2fc3ad8383051e 0x17140f280ff0e96 0x1adc35c88971166) (w 0x1f403f85690d6a 0xb240ca80a70102 0x58c11d876e82c7 0x65606280a482c7))))))))) (q (q (q (q (q (q (q (q (w 0x7fe45b80690ee5 0x21343a582c10ea5 0x12dc35d88b10166 0x1f40f081af0972) (w 0x58c0ce81d90102 0x7fc30441e18572 0x12d40c381e103ff 0x17c0228163033a)) (q (w 0x11c024805b00ba 0x61c0ff81e683c3 0x12402e804500b6 0x6740f0804700be) (w 0x80a0c3c4b502c6 0x1dbc0b1819d0592 0x2d2c5754163830e 0x31405380f70e96))) (q (q (w 0x1d4c169884d0526 0x7940ce81af0372 0x20403e807f03ce 0x114024816314c6) (w 0x16c02e804700be 0x18cc2a2860b0b7a 0x1dc131848e81ef 0x25e456f819103aa)) (q (w 0x1694524818a830f 0x1ddc17585ab0b4e 0x1d5c0c38753064e 0x35ec182830b0636) (w 0x298c0ec80f706ba 0x17c022804902c6 0x3de02d805d008e 0x1d7c1c681911695)))) (q (q (q (w 0x61c19c8777160a 0xd2418589790eae 0x58c53181d9060a 0x11c02f80450092) (w 0x1d2c15c805b00ba 0x61e15d8753058e 0xd6418d818915d5 0x1b1436585450b8a)) (q (w 0x5343ad81870b12 0xaec3a587530086 0x1fc07b82b9058e 0x58c53181d90102) (w 0x11c02f80450092 0x1d4a07bc05b00ba 0x3dc3b9414d8372 0x29c16882e081ef))) (q (q (w 0xc144598295051e 0x1fc2b581210d6e 0x3dc3b782c900fa 0x1dbc16481e7033a) (w 0x1ad43b8407f81ee 0x48607b876f112e 0x4840f2807f0299 0x298c040807d0592)) (q (w 0x17c022804902c6 0x1dbc02d805d008e 0x194c258404581ee 0x1762fa80fc80b7) (w 0x1d3c02d82ff0edd 0x6c4d0405f808a 0x11c02480450106 0x1d6c030876306f2))))) (q (q (q (q (w 0x6e02f805b0ede 0x1d3c00d84e91109 0xb7402d876f008a 0x16c3b780450e9e) (w 0x19bc2a282088037 0x6e02f801b0962 0x1cc03a848f06e9 0x15bc4d78ac8808b)) (q (w 0xcc42e84d2808f 0x76a024c031005e 0x16e39f80310066 0xc401989d909a9) (w 0xc6c073889a80bf 0x12ec47c85970e46 0x1b54024872f097a 0x1cec26987471072))) (q (q (w 0xc4019805f0a2e 0x1cfa02fc5ab0e8e 0x17c02d407d8ad2 0xbc0be805c80bf) (w 0x220c548405d805a 0x1d1a03fc9df05a6 0xa04083832705d6 0xa6416082a5054e)) (q (w 0x1c6c3128031005e 0x124397805b13be 0x2124395408180be 0xb4c03f8883033a) (w 0x133438f80810e46 0x1a2402f80490e5e 0x16c6b58681116e 0x220c542872a80ff)))) (q (q (q (w 0xb4019807f05ba 0x124397805b00be 0x1266b586870c82 0x1d0c02480f10e6d) (w 0xbc019844880b7 0xb40198a8480bf 0x1f602d807c8067 0x1cac35a863f0065)) (q (w 0xb2c02e403380fa 0x17438d407d8e36 0x1ab4454805e80bb 0x1cfc070872f0ad2) (w 0x16c39f807d00b6 0x17e02487371192 0x225c0f1819d0871 0xc4016856b0d6a))) (q (q (w 0xb24019805b0e7e 0x16c39f805f0e3e 0x17c38f82c900ba 0x1cfa016c05b0e7e) (w 0x11e20c805b008e 0x1d4431286b90ae1 0x1c8c018802f064e 0xbe02d873f005a)) (q (w 0x36c612817f18e5 0x1cdc023872f08be 0x1439980330092 0x1c8c15f802f0e8e) (w 0x17402d873f005a 0x1cfc0168723057e 0x34843e0402d80b6 0xc649087aa805f)))))) (q (q (q (q (q (w 0x213456f834101d9 0xc0c0b4818a8067 0x104c4c740478b4a 0x9fa024c7e70fa2) (w 0x304a02dc55d18be 0x315c02d405d8ffe 0x1a6034851c80bf 0x296a03ecbc30da5)) (q (w 0x6c49d407f8036 0x20e00d85b48103 0x12a06dc01b0b9d 0x6c2e9404b8036) (w 0x3de00d85b881db 0x3f6016801b0b75 0x48600d802d0bad 0x536016801b0bb5))) (q (q (w 0x58e016801b1019 0x16da0bfc02d0b5d 0xb42d94187805a 0xe016800283b7) (w 0x203a0f0c02d14d1 0x6c52c41e58036 0x6c01686b283cf 0x6c01681de83ff)) (q (w 0xb400d81a083bf 0x6c0168afa8343 0x8260168a668407 0x456016801b0229) (w 0x8ee016801b1b11 0x55213fc01b0d21 0xb410941558036 0x6c30242138036)))) (q (q (q (w 0xb400d8af8853b 0xe600d8038854f 0xe1a049c01b0125 0x4da160c01b005a) (w 0x10d209bc02d0036 0x262170c01b005a 0x6c23b40998036 0x6c09e4341805a)) (q (w 0x6c088402d805a 0x44609080808037 0x1f8209ec17f0101 0xa7c2234349926e) (w 0x163c5a38080853f 0x5d408c808086b3 0x47402c411982f6 0xbf457383bb0382))) (q (q (w 0x66c097411d8252 0x1ec0b781290606 0x474410407b80ea 0x1ec0b7816d1842) (w 0x85c18a8044823b 0x4746a9800500f6 0x242c2407b8252 0x70625d807a823b)) (q (w 0x20240b7836f090d 0x4a403d80150382 0xcfc01d401580e6 0x1ee4ed81be8077) (w 0x1e1c3f0831f0f59 0xd7622880a48383 0x7240058ce70b4d 0xe0e036843a86df))))) (q (q (q (q (w 0x7d20d3c1a719d1 0x14dc1de41f580ae 0x2de45ab438780ee 0xfd4121438d897a) (w 0x4162d58843020a 0x321c0758c0116ad 0x9c175845900ae 0xc1c5f5402788ba)) (q (w 0x39c5be40eb80da 0x136c06a80fe8487 0x1a7a06ac17d058e 0x22a414f42eb871e) (w 0x1cc0e4429f9096 0x5a4580430780ee 0x100457789d702da 0x6921dec3390b4a))) (q (q (w 0x15ec00b878508c6 0x168a1e0c7d50372 0x8fe0838853047e 0x215c2ca85210241) (w 0x21a446e83590476 0x26c4336866b1112 0x1f844958d810a16 0x1bf450482ff0082)) (q (w 0x20a43ea423b8fce 0x13a411d87850c76 0x8ec17f87e08477 0x3c0db84d28477) (w 0x41c3378305138e 0x2f1c25789f70f56 0x1e140be8161071e 0x1f9c1f580410fc2)))) (q (q (q (w 0x1f5427485ab05fe 0x256c11d87c905ba 0x3e11d87c908f2 0x108c41480bb0fc1) (w 0x3c23a41b78faa 0x943ba8a228477 0x1f8c0818305062a 0x108c3f08a91057a)) (q (w 0x3c3cc8785058e 0x41c169800705a6 0x1e64163817d1026 0x8ec3c28041001e) (w 0x10b2003c1b70fce 0xa9c07980ad0ac6 0x40c2f2882b1862 0x36c327861f094e))) (q (q (w 0xc4c36986d1020e 0x1f8c47c83050616 0x1db46c085170582 0xaec06f87e11afe) (w 0x3c3cc86fd043e 0x1f9c21180070f56 0x1e12003c1b70082 0x110c3ea40df82be)) (q (w 0x12f43d5806d03de 0x1f2400784bb0432 0x1f9c02080f1000e 0x32843b687aa836f) (w 0x8ee00787990a2e 0x1f8c00781b701bd 0x1f9c07887e10476 0x86402080070f92))))))) (q (q (q (q (q (q (w 0x3c43f0823b0fc6 0x37e02087e7001e 0x4fc00880130165 0x284c18080450afa) (w 0x1f9a022c291051e 0x19ec3c2413f81e2 0x1f543d5857b0782 0x26ec11f81f9077a)) (q (w 0x16ac007879905ca 0x4fe09f87e101be 0x277c3e485e30fa9 0x37c3f385ab0856) (w 0x4fc083800f0086 0x3c53e8784801f 0x3e3f3813f020e 0x4fe188822f1281))) (q (q (w 0x18620a6c5eb0299 0x25ac0f240ed81da 0xcf429b836e836f 0x3520f2c5a70b46) (w 0x56e01e815b029a 0x592117caa70da1 0xf5c248423b8282 0xcec10d8b6509fe)) (q (w 0x16ac449423f800a 0x128422681a2851f 0x22fc14788430866 0xaf62d584e30a62) (w 0xc5c3e884251429 0x126c013803d01fe 0x1a944ef83850f1a 0x8cc15d86231166)))) (q (q (q (w 0x1ecc1ee84e90f42 0xec18d810704be 0x16941cd84a103f2 0x1fbc2d588430866) (w 0xc5c3d94027857a 0x2942160c2b905a6 0x1e8419983790696 0x8742bf87d10582)) (q (w 0x16ac002800f14ca 0x87608382bd0fde 0x41c10e84e9072d 0x7e42d38841067a) (w 0x145429b85390016 0x9e2d582bd004e 0x13e210ec03d09b5 0x31410e878d1542))) (q (q (w 0x17843d982d3109a 0x5c32f81af0372 0x138c3d087ef1a26 0x3c20c85ab09d2) (w 0xb0601387dd000a 0x14c428683070209 0xcce2d5860c862f 0x13dc577847b0209)) (q (w 0x344c32d88390666 0x3c20c83170fde 0xb0401387dd000a 0x6440ea40279412) (w 0x55604781548583 0x112a06ec0dd02bd 0x30ac36988e51aba 0x1f74062831b0832))))) (q (q (q (q (w 0x6445a5884d15be 0x2fc21c80df0d76 0x9c0af82d9028e 0xc3a06ec0dd0fde) (w 0x37606e814789d2 0x9c03d845d0389 0x1ee14c84e301ba 0x1ee03d84ab0f65)) (q (w 0x213456f831b01b1 0x6ac54c868681b3 0x1e340be80d9035e 0x1ff42208d5d01ba) (w 0x36603d87ef004e 0x1ff446189950b2d 0x6ae06e80270936 0x1ff426882191989))) (q (q (w 0x9c0fe807b0fde 0xb4c4c2407b88ba 0x183c07f81e3014e 0x1ec34386891166) (w 0xb1c0d5803d035e 0x117424d81fd0f42 0x3743c680d90fba 0x36626f88b080f7)) (q (w 0x374013807b037d 0xde41b587fc80f7 0x1ec03080df0fa2 0x2ea06ec7b3004e) (w 0x37407fc07b004e 0x1ec255806081bb 0x26843e841ab81ba 0x1a433e8879037f)))) (q (q (q (w 0x6ac3fa807b01be 0x12ac3f74069804e 0x104c06e87fd05d6 0x1f4401381ab01be) (w 0x2a420e2c7f500f6 0x7143ee80ff08ea 0x764034819d05a6 0x12fa034c0dd00f6)) (q (w 0x25e40a5808b16f6 0x674024408b99d2 0x1ec10a832f0116 0x37403487a10356) (w 0x12ac2e687ee8093 0x9c3fe80490fba 0x12606e807b0fa2 0x7b4336849b095d))) (q (q (w 0x6ac06f841306f2 0xb4c03d87d1004e 0xcbc3ee406981ba 0x1a403d87d11052) (w 0x12602484b50fde 0x2ec3f78145156d 0x1a403d87d1004e 0x9e06e80490086)) (q (w 0x12642b805102c5 0x14fa022c2df0089 0x5c400740698846 0xda4257407b80d2) (w 0x21c4327866d0d8a 0x1ee03d80411342 0x1e03d8069000d 0x1a62d583bd003d)))))) (q (q (q (q (q (w 0x1ee00385ab1179 0x1a4045c899020d 0x3c4d0864f0d8a 0x1ea05dc007000a) (w 0x116a03dc42308ce 0x37601d839918c2 0x15042a180d70015 0x35c06e85a881af)) (q (w 0x1c05d807b01af 0x37e50f81f881bb 0x2ec003807b01ba 0x1ec16c89c880f7) (w 0xc5a03dc0070176 0x1c27189db08c2 0x2ee00385ab021a 0x1dea06ec2bd000d))) (q (q (w 0x244027800d0426 0x11c410389b112d2 0x17f42e38429084e 0x1afc364863d0c9e) (w 0x104c25a811d0d8a 0x1ec0038005001e 0x3617f80bb01ba 0x26ec21981f9044d)) (q (w 0x1dea05dc5ab0123 0x5f44fb40dd8926 0x3fe03d877d04b6 0x104c0048bbf0061) (w 0x41c03d8005001e 0x9b2086c0070176 0x1e1a0a5c4130372 0x3fc06e814b1666)))) (q (q (q (w 0x14ac37085a50636 0x2ec4ef8107021a 0x3403d8005001e 0x3fe0038a090b56) (w 0x234a086c5f11341 0x12f411b8bf105e6 0x43428084ff10fa 0xb7c1d5816f07fe)) (q (w 0x14ac190846f0b4a 0x1fac45485fd11f6 0x1f5c4d083950c96 0x1ec002800f0826) (w 0x3400380ff0b56 0x21f411b805a821b 0x14ac2d28a0909fe 0x23ec1fa83f90b56))) (q (q (w 0x2dc1c689e68297 0x291428784bd0976 0x5bc1ff814b0a22 0x1ec47d852b0b4a) (w 0x52e07f80070b56 0x1b242e389b10ed1 0xa4c18282df0b1a 0x5c60d6800916ae)) (q (w 0x163400983051a99 0x29c0e186c5097e 0x108c02d8af102e2 0x24504800d000a) (w 0xe4c1fa816f0296 0x1c2d581e50b42 0x1b1408e405b81fe 0x15720b7c4230386))))) (q (q (q (q (w 0x29c5a48cdd00e2 0x1402d805702de 0xfd40a58a09001a 0x16ac0f285a10726) (w 0x1a2a02dc0ff000e 0x1c60298315093a 0x10141428aad026d 0x70c2ea85fd084e)) (q (w 0x1afc31e864f11ca 0xc04182858d0d8a 0x144c57883c7093a 0x60c0cd807100be) (w 0x16841c983f500b6 0xc4211800f0826 0x140a58009001a 0x16ac0f2807b1412))) (q (q (w 0x2022006c0ff000e 0x16940c581690336 0x7944dd800d008e 0x52c07f80070b56) (w 0x104c1088278801b 0x3408340478012 0x52c0048031008e 0x1c002800f021a)) (q (w 0xffa003c0ff00f6 0x362d5802b01c6 0x12e425b80b31a81 0xc60c386468057) (w 0x182023c17b13ed 0x254c4c8405b8396 0x26743e5405f80ce 0x6243e34071800e)))) (q (q (q (w 0xc94067835680f7 0x1ae42e286ad103e 0x6f419182a0819f 0x1e9c00387b281c7) (w 0x57c274813501ff 0x101c435410d81fe 0x96c33587b510d2 0x102c4fb84af000a)) (q (w 0x1ecc07f87ad0882 0x4d6086877d02fa 0x1ea409bc47901fd 0x23941904135826a) (w 0x4d43d484af0cde 0x4dc086877d02fa 0x4de1b984c2826b 0x1eca09ac2ff0269))) (q (q (w 0x21c090414b81e2 0x2ab44b7809903ce 0x148433a866b0c72 0xe3c655820309f6) (w 0x2ac4fb4099807a 0x4343be817d026a 0x1ea43708813020e 0x4343be86ed0132)) (q (w 0x1eb412b81350f22 0x2663d980ff0296 0x1ea40a4825b13ed 0x16ac12b841b0b02) (w 0x3fc086877d02fa 0x1ecc0a587ad026a 0x2643da80050f56 0xed404d80308157)))))))) (q (q (q (q (q (q (w 0x11bc238896f0716 0x18ac31f84ed12e2 0x196c0d98257116e 0x5c01e85cb0cae) (w 0x1ea4205838f169e 0x1eac3d980ab08ba 0x3fc04c87b5000a 0x4d43c8814b0f5a)) (q (w 0x266376810d0efa 0x12d416a409b980a 0x26c35688a90157 0x35204dc0050816) (w 0x142409d80830bd2 0x16142c480870a16 0x222445985c70f66 0xf44ba86af0d6e))) (q (q (w 0x110422f877d058a 0x1ec40ec86ed0136 0x9c41ad409b8132 0x5f44a28497197e) (w 0x1ec42d4831b0596 0x48206ac52b0132 0x79c12681730812 0x35401a84af095a)) (q (w 0x1624280850b060a 0x171c2e287b30b0a 0x1adc35c88af1112 0x11a425d85690d5e) (w 0x1bb43be84b50f5a 0x26c3c880990f62 0x1420580aa806b 0x1ec401a845f1036)))) (q (q (q (w 0x249408e40358132 0x1fc400287e08137 0x35611d82fa8157 0x3fe30382830541) (w 0xb82086c32502c5 0x283c3c2413591ba 0x15a435788890596 0x4ee00787e50572)) (q (w 0x10bc05385d114d9 0xae41828379084e 0x22dc43888890b12 0x4ec3e485690d5e) (w 0x10ea053c00f0fca 0x15ac3f2413b851a 0x14240414149801e 0x5be05381488297))) (q (q (w 0x5c6247823b0605 0x1fc15a82cf0f31 0x107406284d3035e 0xd244fd838f11ba) (w 0x1f9455d86fd0fc2 0xf41db407f801e 0x5760ae8a7682e7 0x1f8a0c5c531166d)) (q (w 0x22244ae81ab896a 0x29c18581490d5e 0x62c3dd81498fce 0x29245b588ce8317) (w 0x25741008305033a 0x29c2b686af1112 0x3c3f2818b0fce 0x6ae0d581490f76))))) (q (q (q (q (w 0x2634062887f0f09 0x1f540d587c914ee 0x29c2b686ad1152 0x1f940c580df0fce) (w 0x5243dd8339001e 0x460a080108293 0x86c11f8b6510d9 0x62e1cd859f03f2)) (q (w 0xfe41fb83a50601 0x6ae25e84bb09fa 0x292018c0310765 0x70e03682951172) (w 0x29c00789fd0fc9 0x71625e823d0fce 0x32f20f1c4b50239 0x26343c241e5817e))) (q (q (w 0x162418281e503cf 0x1f940b786af1112 0x5ca0b7c7e7001e 0x22cc45180db0bca) (w 0x17140be813f0d6e 0x1bf4189856b0d72 0x29c0b787990846 0x2c6c3f3800f0fca)) (q (w 0x3c3f287e70f0a 0x1f9c053888e827f 0x259a0b9c00f0fca 0x6740d684c703ea) (w 0x2fc0b98305052a 0x15ac35788b7027e 0x1f9c05381c502de 0x10ba09fc00f0fca)))) (q (q (q (w 0x17941bc84271ad2 0x22242c2850901b6 0xc4418986af10e2 0x1f2437e80a70ada) (w 0x5be079800f0fca 0x3dc11882350991 0x10bc20b80ad0bce 0x2b643888b7084e)) (q (w 0x5ce09f816f0fcd 0x31b40e2c80508b5 0x2d2c07081af038e 0x5243f089a3034a) (w 0xafc16487ab0f32 0x20e435788710fd2 0x1f943e485690d6a 0xd5a0e3c13f001e))) (q (q (w 0x19fa0aec17502ba 0x204090870b04a6 0x4e61aa80670272 0xc6c15880c514ed) (w 0x1bf4427815d0272 0x1f8400787e50e7a 0x94c08841398292 0x19c1f3817502f6)) (q (w 0xec33f835706aa 0x2d2c0c481af0636 0xb443f081390faa 0x1f9439e86fd0292) (w 0xa9c47a4111801e 0x52628587e68273 0xa0c0a489690271 0x18dc08887ab094e)))))) (q (q (q (q (w 0x21c40b987e90dfa 0x171c35688a90d5e 0x15a435c85c50d6e 0x4fc00787e50f92) (w 0x6144cd4111838e 0x17ac0c380d3054a 0x1eac067814901b6 0x1f9437e831b0312)) (q (w 0x1ab440f80f3001e 0x1eac19c8188819f 0x17ac3dd80d30546 0x5d408c80db05de) (w 0x1bf4067835700ce 0x1ab440f862901e6 0x105420884170ac6 0x71c08881a512d2))) (q (q (w 0x1adc2e386b90b8a 0x3c3f285690d5e 0x1fa409f87c902e6 0x33c28487e6819f) (w 0x1abc45b8874819f 0x3c3f280cf0ad2 0x1f940f3813f0f92 0x21a44c440cf801e)) (q (w 0x1622069c56d0d5a 0x1f52088c7e702de 0xc6c0c48a1700fe 0x21a445488570b2e) (w 0x15b435a86ad1072 0x3c3f287e7014e 0x1f8a03fc2d1019e 0x2fc3bc86bb097a)))) (w 0x22dc16887e70222 0x1f943b886af1112 0x1fe03f8799001e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805979736741134340),(2,2089179),(3,16711131221),(4,15704498285),(5,13825851550),(6,77078208550960638467719350),(7,16711893082),(8,981888633555632283),(9,981891931754954907),(10,120410818961567),(11,56630687973414),(12,139651869827254),(13,1824166764683296772),(15,1153061707239088311),(17,136903023509662),(18,562984042308763680),(19,2039932),(20,117110606323865),(21,127005942415513),(22,57490956720016682384322136843867013124),(23,1116994974384062515),(24,222852783929093840212819329028),(25,77078208442852253956858008),(26,9408897942815610683446),(27,873798943896756375),(28,1769956439092584452),(29,140201558532279),(31,572013783364026447),(32,17047691390),(33,1376393),(34,628948803632979472939891359897),(35,8389099549),(36,215529915670606),(37,1842014031989407748),(38,1121515068766625945),(39,23622950981),(40,25636626479),(42,196819494158383),(44,13691617436),(45,9187532517478696689718),(46,819747499547762747),(47,1441218405373247533),(48,136904634491092),(49,471005632193306940237365983933411050618901),(50,68727597367325),(51,1441211808303480877),(52,1148554809613705399),(53,231455587131428),(54,117111008805013),(55,118210789105823),(56,9445854488500611555430),(60,15436726471),(61,7822275271797632581716),(62,210563859538007),(63,119859049603162),(64,1747438439814627332),(65,1769956437951479812),(66,792373505792582579763554877472),(67,23622574105),(68,1116976278525124663),(69,208923920908413),(70,13020446739),(72,140754602877115),(73,15385147557460670873604),(76,16711598134),(77,15704498297),(78,136353669906501),(79,1144041311227420798),(80,106663500800149),(81,1116976278861185083),(82,873787398487720084),(85,126452293746778),(86,1032467685241885337651329040388),(87,1243039678521843730),(88,873787398689071253),(89,106663500783765),(90,8117540287062723543193),(91,106663500816533),(92,959373384130732181),(93,140204444410043),(94,103366375219353),(97,103366643802266),(99,14430150809),(100,1540281106178498585),(101,8389492768),(103,14630764634),(104,10256632915856673923090),(105,69827109019704),(106,8043636202882311872663),(107,1148544913472413879),(108,5050849885263420045620449863991447),(109,1783467236833591300),(110,50780492796995225814229032),(111,1148544913539522743),(113,11437445227251558137903),(114,968380583385489559),(115,968380584794800279),(117,41376886852917065294630764065137549461),(118,1373639670742876164),(119,963870386419859607),(120,16711999613),(122,153941828894725),(123,1805985234970443780),(125,9150639029325103300719),(126,224855362748446),(127,107605835413450544845873187),(128,193529751208042),(129,75264303209102596143120536),(130,9408961004756540965032),(131,16711630906),(132,196821105041487),(133,1855619947016724588),(134,1765453939111026734),(137,136903493345433),(138,225328059175747842285173432324),(141,873787398823321755),(142,25503285373),(143,873801142919995547),(144,213860246470686),(145,846779546162528424),(146,873801142920011931),(147,819738703186198596),(149,986394983572717723),(150,8781505963632006348969),(151,8633950029289935356063),(152,981888635099136155),(154,69293758047160790948467845551450456068),(155,23891640387),(157,990910679573045413),(158,22972025741072761161400324),(162,1121514516997415048),(163,136903493230745),(165,14499703851815465615364),(166,153387106943006),(170,23576045938027306682605589),(171,113945870675639620105502724),(172,3121499),(173,6491064345585317428149157447843865),(175,1121513417418801305),(176,1144034157958455321),(177,215509513912350),(178,119857237680279),(184,65894058083342404176658583),(188,23622557721),(191,1751936541212688388),(192,10805821592),(195,1787965338231652356),(196,118210252169369),(197,631421359792785149505507614907),(199,130857655902378),(201,1148518522038804630),(202,873787398487703575),(208,2804202359321729925138),(209,8560329694978141315230),(210,119861130461267),(211,100616656674964),(212,1157553209889628323),(213,8670938102376452030651),(214,94569275629730),(218,8523276320),(219,59485123284244520890231058257175265284),(223,186931204816987),(224,8486484158690920022103),(225,6369204036642313598147842804244530),(226,13208868674100882366502),(228,122609909481630),(229,1121524964371144758),(230,1121514519010680968),(233,66526158405652),(234,1035923583082487970),(235,170986541858943),(237,1769950939722170372),(238,1058466873409495223),(239,32705069070835729072779648942522450199650622390276),(240,1751946989861617668),(241,25503260797),(242,117110606209177),(245,1058464673983725716),(247,69824827285529),(249,968380583385440407),(250,14832844973),(252,140202699579566),(253,93700901641122298884218921),(255,107598382784731776127565842),(259,193528409030742),(260,1787979085415464964),(261,9150639019426612478008),(262,66525956890679),(263,9445804950007779418287),(266,127008022913193),(268,1121525515268055208),(270,153934379556886),(271,981884782848458815),(273,193529482772582),(276,1071986469256953937),(277,9372022453122037629098),(278,1369127825113989160),(279,25703718971),(281,11437819095297446346855),(284,1531363525645729918),(287,77077802713590415142379695),(288,228706942279783),(289,69521167601592367714730146),(290,128654135631929),(291,563009333156790346),(292,139650460467263),(293,208924255961196),(295,1878102208072605781),(298,1720571878760570927),(301,102266795696182),(302,11437819095294492999718),(304,9445795942808659009704),(309,837769596450103320),(313,117661972283475),(314,11806479191216153272361),(315,1369121227842879528),(317,8154307660125180305565),(318,186931607470165),(319,37480722275684917994291204),(323,227054654545955),(327,140204444541118),(333,995414279200456852),(334,22971214066320769101824004),(335,15237474523479968104503),(340,4685954936513042751510),(342,9187451444438664585364),(352,1035923583082487973),(353,1144014369366941753),(354,819747501359702073),(368,567654465922341199449848743887566182514692),(371,37783396465965392422600708),(376,7932973739093594939540),(383,16711999657),(387,14967029935),(390,9150620990741029388412),(399,50033617985561),(400,12618608874397387907154),(407,136903627448473),(408,9371999958215322099796),(416,12986998763134948573188),(418,136355146301549),(422,8523849849),(423,129206911778965),(424,1040432681274646678),(425,572015983460925502),(430,65592158710368317182525588),(432,140201558532283),(435,119860593516741),(442,9371792768990950310058),(445,1058448729051619482),(447,13691822274),(448,128651250049080),(449,990910679573086370),(451,77077728908584877448069288),(452,995414279200546964),(462,126457663250626),(463,126458200121538),(464,23622901829),(465,23622967373),(467,8670960626971591532706),(468,16040943774),(475,693329840980671586912967008264),(482,1153061708111732919),(494,1153052362061496496),(496,66497967581803813602001044),(501,1121523864859771033),(504,873787398689079446),(509,136901815509140),(519,69521278228004816269533267),(527,71032546349645473038950562),(533,136903493099656),(536,140203773485214),(539,873787398219268123),(540,117110270623897),(545,136903627808916),(546,959373385875783842),(562,208922645839974),(570,1121514516997537945),(574,1035929081647267990),(577,7822257240352062160952),(582,14832845012),(585,562982392772878361),(587,129206912041109),(589,10201563169),(593,139652943790294),(594,139650191556671),(597,16711999671),(613,23891640325),(669,136903896236219),(670,229253677768739),(674,3449161),(679,1071983718196240553),(682,1117010369560117351),(688,855786745417285800),(696,25233924151),(711,25502392365),(717,1860056470931521615),(734,3449113),(735,4685954936513042751538),(737,572025879401054268),(738,3547457),(739,3514721),(746,28253503538),(750,3514715),(754,3252501),(763,563009331009085466),(764,3186971),(766,3383643),(767,1747420847360221218),(776,1121499123834806441),(781,9187406393047214530718),(783,3449143),(787,3383611),(788,3416379),(789,3416411),(794,1121523313560445097),(795,27985068082),(797,136904768675993),(798,3449189),(802,3187019),(806,8120868946),(807,3449173),(820,1067481766225600674),(831,544996034964029478),(838,3416427),(861,101166345371796),(871,118761551593629),(877,981903480318427332),(880,100066833662009),(881,136901748433065),(893,195721459228740),(912,1612349146650943555),(920,188022595969046),(926,186922681647181),(930,195720250761257),(934,66526292648004),(936,11437526295343385591830),(938,1117013668229980356),(940,14094852773211485650975),(944,69827377856567),(947,1612420065150820393),(950,572017632728244265),(952,25233924137),(954,94569275646117),(1023,100066833408057),(1027,66525956866098),(1028,8633932013241286017178),(1033,572025876112670745),(1037,2809977),(1038,23892107372),(1039,3383607),(1044,6912925781),(1045,93695551328666912121307177),(1050,1148548761293119647),(1052,3481959),(1060,23891451940),(1062,136901479940246),(1063,1540287703248683087),(1064,1540287703517159503),(1065,140204444180655),(1067,25636626463),(1069,544992184458739750),(1076,3383679),(1080,3416405),(1082,23891640405),(1089,1153058408234655928),(1090,1121523864994226360),(1091,27985420348),(1092,3416445),(1095,68727597400120),(1096,1040453574143271062),(1099,3481897),(1100,25502392379),(1101,136901949841558),(1103,2916357),(1104,27717001278),(1105,25300672537),(1107,1144036913717887150),(1108,3383639),(1111,3449209),(1113,3514649),(1115,3416421),(1118,140754200232119),(1120,113262516822174),(1124,127005875314838),(1134,210015244574799),(1138,3449175),(1139,8120631328),(1145,572013783364026430),(1146,66526158405700),(1148,25636626487),(1149,140204444573918),(1151,572025879535648830),(1155,3448953),(1156,8523817022),(1157,3407993),(1162,12349243453),(1164,10330428905398617710612),(1167,20871880763),(1171,8389599340),(1173,8389492821),(1175,25502392427),(1180,15905824889),(1184,563016481123041336),(1189,66524614721561),(1193,1441185969377484837),(1197,17181909161),(1204,2883613),(1209,117110606168217),(1212,136901815623844),(1216,68726657941564),(1220,25636626491),(1222,991257),(1223,5704925220),(1224,8121057316),(1232,22817759317),(1240,2883609),(1242,47834259185689),(1244,954864287280816280),(1247,15638159557),(1248,1396172513293557801),(1251,3449191),(1261,140204444549336),(1264,1076489516310028442),(1265,1144036913717919918),(1266,9150544430646875717796),(1267,113812272791734),(1274,1153052362061250685),(1275,8389099552),(1276,918837139931873428),(1278,68727597793336),(1280,1396148323836420118),(1282,69827377873003),(1284,17114800297),(1285,27985420396),(1286,855785096552456355),(1289,11476992165),(1291,1040435979876753577),(1292,1603418369159520364),(1297,101167352037439),(1302,117109331099801),(1304,210015244607591),(1305,1720503715952541823),(1306,69827109044279),(1311,1058450378654703791),(1312,23019364412),(1313,188022595969094),(1314,15906726044),(1315,963886874597425235),(1318,11437553315291949621270),(1322,968378385838825625),(1323,2883661),(1326,229254281846834),(1328,999917329071923353),(1335,128657827389637),(1338,6198790603742216781847),(1344,27918327870),(1348,1540292101295194191),(1355,103373414358607431060406296),(1361,25569517630),(1363,27985420347),(1364,102263105224825),(1368,5704925234),(1369,188022327517254),(1370,188022327386179),(1373,22951944259),(1375,1663173),(1376,767592345487607844760214749240),(1384,128653061865505),(1385,190221619208218),(1387,51512250320768887432064321741725777961),(1390,1121518367436087494),(1393,1148521271623344298),(1401,117110606332057),(1402,120960977592474),(1412,544985588529823794),(1414,68727597793340),(1416,2883615),(1419,1540278906819895327),(1421,8389599292),(1422,12684599417),(1424,25502392397),(1430,1148547110146531482),(1431,1144045709810909342),(1432,186923084324884),(1433,562984042241654809),(1435,1148548761762881719),(1437,210015244001311),(1439,752167665607172152),(1443,25502392349),(1444,112162736734356),(1445,118209782268057),(1447,188023401308247),(1448,117658147291287),(1449,968378385838825631),(1451,1121499672852316308),(1456,990909029701664916),(1458,995399983804268701),(1465,75263712913305982071062686),(1466,1121517267924459716),(1467,227056533954630),(1468,13691756731),(1470,8486331036854419472534),(1475,544992185599647775),(1476,1941701),(1477,1671365),(1481,8523276313),(1484,1148520721666203814),(1487,1540348734532976662),(1492,1153061708111732943),(1496,1441220604195168281),(1500,68726725165106),(1507,8523849787),(1508,69827377856571),(1512,873787398823288983),(1514,8389492761),(1523,8120918101),(1525,963877533245440151),(1526,7896134314482937823383),(1534,180326819815432),(1543,121508719968421),(1545,68727597391928),(1549,130306423758996),(1551,130304745775252),(1552,8228243272802927886523),(1554,118211795779737),(1555,121510733455532),(1556,8781695141206715383966),(1562,195724143730795),(1563,100065759666233),(1566,10201563257),(1572,104465886994601),(1573,69823657405488098287272086),(1576,8523364145386782736542),(1577,127006345191593),(1582,139648178307193),(1593,120960709206169),(1601,102815747006615),(1603,13758865594),(1607,77380034168494071429333162),(1613,139651869827258),(1618,206720401080441),(1626,1736901),(1631,128105722486932),(1636,1144050657008746559),(1641,8707921659766834151599),(1643,128655343722617),(1644,8121057348),(1646,11879686292),(1649,873803341943267476),(1654,117661972267091),(1657,1711507508860797053),(1658,102266796212287),(1660,129205167038633),(1673,1540357530760216658),(1678,9150404808061968646292),(1679,106663500767381),(1682,12618608891993600458834),(1686,103366375317668),(1688,106663500800151),(1693,96722699483158729915883626),(1694,1040435979876753583),(1695,70730646904592900950057044),(1710,117656066515015),(1712,873798943896707223),(1713,92369178271801),(1714,229260523446379),(1718,27985420365),(1719,25301065757),(1720,8670956115124821655739),(1726,8670969634171584471212),(1727,8388976681),(1728,8389304397),(1731,193530690732152),(1740,1711494314721255526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2454614 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c3f28a35019d 0x33c03f87ab043e 0x1f9416588e680ff 0x1fc3c2817d001e) (w 0x39c62582b6801f 0x12d425c84b7025e 0x29e1e8827e80ff 0x33e15989b916f9)) (q (w 0x13c2088ca1315c5 0xe8c28283ad0a4e 0x1abc346869701b6 0x4f208cc6b70b8e) (w 0x1fea09cc3b1075a 0x41c3e0413f8082 0x57600380268293 0x1e04062873100f5))) (q (q (w 0x12bc18d817d0562 0x239443485c70b2e 0x1ee36286bf0d92 0x3492024c8dd0091) (w 0x5f43c0832f034a 0x1b5c47285c7095e 0xc4c04180490da6 0x1ec59085890b1e)) (q (w 0xb5c03487cb0082 0x1c29d86f5001e 0x90a024c4ab004e 0x47c180407b8976) (w 0x2812041c4bb09ea 0x1f34078816f8662 0x5ce01380070082 0x1a619c828f00d1)))) (q (q (q (w 0x3c410c417382e6 0x12601381730092 0x23942e38731040d 0x61636286c902e7) (w 0x5ce36981730dad 0x226c0e3c2f50149 0xee4206840283cf 0x79c01b861b0752)) (q (w 0xfec251839f16f2 0x12f424b82190886 0xde02484bb0956 0x21a42e38a310445) (w 0x10449786bf0d92 0x24505866d0202 0x12414c80370396 0x12f407340378956))) (q (q (w 0x118c05a41018976 0x1a401b8026816b 0x2dcc02d8b50806f 0xac4404812b06da) (w 0x5414c8635141a 0x184416b80370092 0x2440e8d2c80b7 0x19d40138af505ea)) (q (w 0x10400a861b1142 0xc6c0248037000a 0x1b8c613405b80b6 0x16e01b804900b6) (w 0x170c33a83051431 0x1400480411142 0x2faa034c037004e 0xabc0cc84bf0226))))) (q (q (q (q (w 0x5423e80690636 0x1a602d80370092 0x472089cd3d1011 0x4ac089831b1546) (w 0x10403484b9096e 0x1a601b8027000a 0x2dcc56e83351841 0x44e0248037002a)) (q (w 0xdb426b81a90485 0x26fc5ba8c270226 0x12403488851106 0x16e169805b006e) (w 0x12ec0ee84bd083d 0xde024803700b6 0x2de41eb83d5087d 0x2cba024c4fd0602))) (q (q (w 0x306c5bc405b8862 0x2d5a034c30109fe 0x16c034821705e6 0x125c052816b0092) (w 0x12625d8037097a 0x2d2034c45d0559 0x1a407784630712 0xd9c1eb843e8227)) (q (w 0x307c02c41a98786 0xbd40d484ff1836 0x28408f816700b6 0xbe425d84bd0256) (w 0x10fa0e5c0370092 0x306c27f41dd831e 0x4ac0e584910772 0x59c02d81dd023e)))) (q (q (q (w 0x12f425d80a1006e 0x772024c04905f2 0x1240ee8b650922 0xf8c1eb84fe80b7) (w 0x16e0ee805b0397 0x16c25d80a10605 0xc0a02dc049097a 0x12f402d84bb0256)) (q (w 0xfe41d3405b8092 0x546be8c270016 0x2d5a00ac21b042e 0x12ec10b80a105ee) (w 0x2920eec05b097a 0xdc03a84970226 0xbf40a780590976 0x12f402d821703ba))) (q (q (w 0x12f41a740758092 0x2f440c285888227 0x44c0528069018a 0x16401380750046) (w 0x3c10d8217029e 0x12f425d805b002a 0x1240ee82fd060a 0x2640b988f88047)) (q (w 0x5b42d48041006e 0x8c05a80c501de 0x5400780370976 0x117402484bd00b6) (w 0x5424b80a4802b 0xe0c25e84bb03ba 0x5625e84bb0046 0x8e00a804913c1)))))) (q (q (q (q (q (w 0x8c25d81250751 0x40a00ac015097a 0x8e00a853b008a 0xcbc022c9b10f01) (w 0xc1436b85c70046 0x23e436888890b12 0x5401b80990082 0x112a011c027000e)) (q (w 0xd7c06683b507da 0xa440a980b3022e 0xb7c1a385f90c8a 0x1e0417e80c30102) (w 0x11bc0b0810f0796 0x69425e87c708e2 0xc1418883130046 0x2394444862b0b12))) (q (q (w 0x1d8447c86d30da2 0xdc04c82e50082 0x1bd429d800f09da 0x8e0138007002a) (w 0x12f414884bb0165 0x1f1c4da878105be 0x14ec0d280370132 0x12600a8027000e)) (q (w 0x2cc35d82ff1a49 0x162436288e50976 0x12f416f8049060a 0x2643e389b50f02) (w 0x1c29d81a5006e 0x8c05d8015004e 0x8e0048a0a802b 0x1d82024c0f1004d)))) (q (q (q (w 0x2ec01380410012 0x16e00a80370132 0x1e5a034c1c10fad 0x271c50481050ece) (w 0xdc04c82070cde 0x70203ac05b10a6 0xdc00285ab00e2 0x9c02d80490fae)) (q (w 0x2d63b0804080e3 0x140c01b809900e2 0x5402487eb004e 0x33632b8b4e8177) (w 0x195c19040ef8046 0x3c20c8a0b02be 0x240248037000a 0x26405a8027002a))) (q (q (w 0x9c00a8009006e 0x161414f86be816b 0x264002800f0832 0x1e22078c027006e) (w 0x104193835303de 0x2d40a3838f01e2 0x2405d80370132 0x42a05ac015004e)) (q (w 0x1d402083271142 0x2405d80370132 0x51c2748027002a 0x19b41034075816a) (w 0x2d403a8a0b02be 0x5401b80270012 0x5743e3407580b6 0x3bc013405b80b6))))) (q (q (q (q (w 0x14ec007801500e2 0x16e03a805b00ea 0x16c020815d1a7d 0x1d40248015006e) (w 0x28240b78040806f 0x1d402487cd006e 0x560ae8015004e 0x41c4e080230c39)) (q (w 0x291201bc027002a 0x97c0c78c8f0d9e 0x169422e81f904ca 0x16ac295800d1752) (w 0xdc006c01511f6 0x28243cb40378532 0x57c06e405b806e 0x9c44184e90572))) (q (q (w 0x41c14c85ab13b6 0xdc02d845d002a 0x9c00a808a806f 0x41c1968a811112) (w 0x2b0202dc041002a 0xa0456b8a4d14ea 0x1c600a81070132 0xb4c04c803700b5)) (q (w 0x16c04c40758882 0x16e03a88830b56 0x8e01382190045 0x18c412082191a75) (w 0x16ac020805b0046 0x73400a80751106 0x204c08340238086 0x26202dc2c7002a)))) (q (q (q (w 0x4fc2d58493117a 0x1e6c3c382c700b6 0x159c22e81cd0046 0x9c0218015020e) (w 0x1e04062821c8047 0x2640a282d3019e 0x1b142de861f1382 0x8c3ca87cb1132)) (q (w 0x1c0218015020e 0x21c0ad4023804e 0x11d43c0803d17fa 0x171c2e289c10132) (w 0x1b2c2de861f0a8a 0x1e5444c86c50d92 0x1c2208015020e 0x213401980d880b7))) (q (q (w 0x1aec0758b7c8067 0x41c5e3802680eb 0x16a043c041002a 0x2d3c3e3863b09d2) (w 0x1f2c44c86c511ca 0x3c0248027000e 0x21c00a8107000a 0xa5c64381ea80b7)) (q (w 0x118c05f804303ee 0xb7c02d842b07d6 0x75c038405b802a 0xb4c011824900e3) (w 0x5402482b905ba 0x1b8403840878082 0x86402080150492 0x41a038c04900b6))))))) (q (q (q (q (q (q (w 0x10411780151312 0x5408380270b56 0x220c16e80228117 0x1c205ac08b0092) (w 0x1c605a808b12b6 0x1c450482190019 0x171c022400d8092 0x5408388990d92)) (q (w 0x16c0138045800e 0x359469d400d801a 0x28cc36886d90b8a 0x9c0208087002a) (w 0x45202dc049001a 0xf34237847106c6 0x12b420c8ad11302 0x60c0838207095e))) (q (q (w 0xa4c0608319044a 0x17f4443866d002a 0x1b1431e84cb0d7e 0x6444bc83050b1a) (w 0x11416980750066 0x124002800f0046 0x34013805b0012 0xc8455386568067)) (q (w 0x140228037081e 0x54083809900b6 0x1a402480270066 0x8c02d80050066) (w 0x1400740338092 0xce5048032806f 0x10401380091791 0x3400a81070066)))) (q (q (q (w 0x118c0268042801b 0x8a019c00d0856 0x23945a787c7065e 0x1f2c44c800f0d8a) (w 0x9c019800700c2 0x540838049001a 0x3606f80d6800f 0x7945168b79181d)) (q (w 0x279200acc2507be 0x153a011c00703ca 0x30f43fc40278a62 0xcd40964033800e) (w 0x3f434e40418436 0xadc15c8b3e8087 0x1c28a87f90562 0xbec0088302808b))) (q (q (w 0x3c56987d08023 0x320c0084049800a 0x8840298164809b 0x15842ad40539012) (w 0x4bc59b8c2907ea 0x75426c84b709ba 0x16e19c82b70332 0x193c364858704f9)) (q (w 0x82c23886650bba 0xa2c5bc8c1b04e6 0xbec59b830503f2 0x754334810f0a62) (w 0x1400785911012 0xce415882b9056e 0x186003805b0a02 0x5a459b8549003d))))) (q (q (q (q (w 0x1840cb80110606 0xce415b800500b6 0x7e02287ee8023 0x4419c82cf0561) (w 0x202402980d48023 0x1140cd804c808b 0x4619c8011000a 0x5c41338307166d)) (q (w 0x4400280770672 0xd145ea878a808b 0x1c02280e10ff2 0x1341c08c3c809b) (w 0x2e6415c804501c2 0xce4002817104c6 0x4a022c01100ee 0xbec18184bf0282))) (q (q (w 0xadc0c9826303a2 0x140088073008a 0x106423740118672 0x1c002800f0fb6) (w 0x30dc04487b08027 0x8343d94045800e 0x14e2848156809b 0x28fa02dc01518e5)) (q (w 0x20a030c1f90b3e 0x29142878b79097a 0x1f7440d8a4280d3 0x10840bf85fe80e3) (w 0x1ce31b8a5d1056 0x2dc08782f10f15 0x1f043d885f71762 0x171425d84bd1272)))) (q (q (q (w 0x1c28085850d96 0xa540a080a480eb 0x4b41378775016e 0x1d4041c33f01ce) (w 0x1a42888a450a56 0x154427a84bb097a 0x3140e140758016 0x104c500819d0fa2)) (q (w 0x18a431b881f098a 0x15c435786ad116e 0x1ecc15f831d0502 0x1d43fc87c30106) (w 0x14ac002800f0016 0x1a42888a450a02 0x154427a84bb097a 0x46c1f84075800e))) (q (q (w 0x2c4235408381ca 0x11aa043c0070172 0x5040a1843f017a 0x2e2422b8087014a) (w 0x127c2d489e701ce 0x12f425d808300ea 0x1c2958a4500d2 0xf7465f84ea80eb)) (q (w 0x7e412f8ba9000e 0x14ac03a85a50b46 0x12ec25e80a50282 0x2ccc3c54087948a) (w 0x22600387f90f82 0x22e36d8371024d 0xc144a0804d0f85 0x123424181510826)))))) (q (q (q (q (q (w 0x1140c080890116 0x21c0f9844f1a62 0x143c2808005001e 0x1a425e84bb0106) (w 0xc6c2d183c5148a 0x2dc29580750b4a 0x1d652284bd0976 0x6ec14080731321)) (q (w 0x1fbc3d9825d00be 0x17142c280f50f86 0x1ae4444881f1166 0x329435786ad0d6e) (w 0x1ec2039c0450112 0x263431887c11762 0x1cc1358cf51416 0x1ce0038005001e))) (q (q (w 0x20e6128205031d 0xbc043c4191771 0x22600387f90fb6 0x1f0c3ee84190099) (w 0x344a026c089124e 0x15a420c86ad1152 0x22e49380898fba 0x3441c880030bd9)) (q (w 0x5d41448a430e62 0x1afc2ea82870cae 0x106450589f70d8a 0x1fb43ed85850616) (w 0x22c38487f90f82 0x1d4026829901e6 0x14007850100d2 0x28c3e04003800e)))) (q (q (q (w 0x1d6003804d8ff2 0xc03a8c3d124e 0xe25a80690a02 0xd0a034c00709d5) (w 0x12f403d406f80de 0x16a425a845b0556 0x7e42d4806f0a56 0x7cc68e406f8a56)) (q (w 0x2cdc22d84bb1a3e 0x14ac0fc806f097a 0x8dc1c3406f800e 0xfcc27584ff0ab6) (w 0x12d4001852b07ee 0x12d403c4075800e 0x156a037c06f00ea 0x12ec1e183d309d6))) (q (q (w 0x1419d825f19a6 0x1dc001852b096a 0x7ea03ac00700de 0x1c3e0879f123e) (w 0x19fc1f7834080f3 0x142c0dc85c710b6 0x1ef43c987a50d6e 0x1ffc2b589fd0de2)) (q (w 0x934186807900ba 0x304c3bf405d800e 0x1e64c68d630f1a 0x1bc02e8189009a) (w 0x1360038075096a 0x1b242b585890ff1 0x11cc33285dd115e 0x2840d682930572))))) (q (q (q (q (w 0xf0c5968057021e 0x13fc18284bb0756 0x1d4026821b05f6 0x3c0378077097a) (w 0x1c001852b000a 0xeac0ac8472809b 0xc1427f810f0b12 0x7e4030821b165a)) (q (w 0x4ea02ec005001e 0x28b400a8af308be 0x5616d89a10f9e 0x193c012817d0f16) (w 0x361a030c0070d8a 0x1f3a037c00703ca 0x184182806f1342 0x1b14364864f0b8e))) (q (q (w 0x1860038005001e 0x2ac44c782830539 0x1c38487cf0826 0xbe40ca80f880eb) (w 0x13fc057817d0b7a 0x6ac046878b0cde 0x12ec24b81e500de 0x36c2f280750846)) (q (w 0x163c18283130a12 0x3c03085890b0a 0xc6c384804d03b2 0x1ec425e85a906c2) (w 0x14048805d166e 0x1c29580030ff2 0x1f3c6c0807480c3 0xc14189831115e6)))) (q (q (q (w 0x193c00a406f800e 0x11403785890d8a 0x2cdc3d880610572 0x1340ec800f00ba) (w 0xc04880050ff2 0x4c200ac0070a56 0x294158829102ce 0xb3c25d80e7092e)) (q (w 0x1e2a030c4bd000a 0xc745d882ed0106 0x1f3c030802f0f62 0x193c31385c51342) (w 0xc2c36286bf0d96 0x3c00a87c11132 0x143fc804d0a56 0x1040fc4015800e))) (q (q (w 0x106026852b166e 0x1eda037cbe70fa1 0x242c4448899049e 0x3c030806f059e) (w 0x26343bf4061800a 0x1abc4448899018e 0x1eda03ac0150ad2 0x222444c807517ce)) (q (w 0x1400785690d5e 0x19c0424075802a 0x185c06380730936 0x6ec20982090fa2) (w 0xafc150863701c6 0x1f0c3d98cf50502 0x1714356881f03b2 0x2224232889f0d72)))))))) (q (q (q (q (q (q (q (w 0x3c2b486af116e 0x13400a8061000a 0xe0a030c075096a 0x149439040678536) (w 0x6c06d869b030e 0x16242c283110a12 0x17c05389908037 0x6ec0de84c70036)) (q (w 0x67405280c50ea2 0x1645a48133023e 0x1abc44488b7011a 0x1ab440f86b51072) (w 0x6e2b586b90b8a 0x17e20182f906b9 0x6c1eb83db0396 0x16a4005831b07ce))) (q (q (w 0x1644276818b047e 0x13467c8835000a 0x15ac35788b7113e 0xd400a80c7008a) (w 0x12f425d849700ce 0x184020852b0006 0x2c02f85a88037 0x63c1ec821b03f2)) (q (w 0x6c21f837f157e 0x20d425d849700ce 0x6e030852b097a 0xd61dc8cb507c9) (w 0xa4465f81f10ab5 0x16405b8b791692 0x14ac00184bd006a 0x1234026806119f2)))) (q (q (q (w 0x7cc2354035800a 0xd41f9845508b6 0xd600384bd093e 0x17402489070cc9) (w 0x2c2d48b2d021e 0xd202ec83506c2 0x24400a805d0976 0xd6295800300c2)) (q (w 0xa5425981f10451 0xc142e38cbf0522 0x15b40be888f0d6e 0x125c02287870fde) (w 0xd4063801b0976 0x13400a80610082 0x5625a80030a56 0x1fb400dcb1d03c9))) (q (q (w 0x14c4fe4035800e 0xd43cd82c90ee2 0x1fbc3eb898d0f0e 0xd600387ed0e02) (w 0x6b41dc81f516c1 0x284c27f84bd0352 0x8e05f80290046 0xa52020c06d00cd)) (q (w 0x12f40368d1d0222 0x2c6c182802300f2 0x77a011c007000a 0x11c41c880950792) (w 0x12b4164817b08de 0x290c42787311622 0x1f743d084af0832 0x1400780350046))))) (q (q (q (q (w 0x1ad441c88970c56 0x1adc2e386ad1152 0x15a435788b7113e 0x19b41e484ac8047) (w 0x1362848a0b048e 0x5a023c313008d 0x36c20c81870366 0x11c45888116802f)) (q (w 0x2224315866f1132 0xe44521865711ca 0x11c04085f9002e 0x5e20c804d1afe) (w 0x1c2400b84bd0119 0x1fe43ed879f000e 0x1400780350046 0x29045a74017800e))) (q (q (w 0x2452011c1e5060a 0x1ec44fb806d059e 0x1e2c18f817d097a 0x1c3fc87db0046) (w 0x1abc0ab8a0a8047 0x1b9402ec569009a 0x1e0a02fc419131a 0x8c61e805f131a)) (q (w 0x5425a8035002e 0x14007852b0006 0x1866ae807080bf 0x17c0f283051636) (w 0xc29580170046 0x3c25a8015006a 0x1fb2001c4bb000a 0x1f1a00bc0070aaa)))) (q (q (q (w 0x1be2011c64d00ba 0xd601086f50e9a 0x3c01a80230111 0x5c2c88273000a) (w 0xe25a80150006 0x1642b80510241 0x1f6c25a88290fd9 0x2b200ac0070f9e)) (q (w 0x26c425683cf013a 0x22242e385850b12 0x11c38486d10dae 0x1fb200bc0070f9e) (w 0x8e00388dd096a 0x27dc0be81890f15 0x1c240408311006b 0x1ec42cb831b008e))) (q (q (w 0xd202ec00711f2 0x104c0264035800e 0xd41828d71001e 0x8c002805d078e) (w 0x23e42cb87b10636 0x4fc5e38149002e 0x1fe400387cf0006 0x1fb200ac007002a)) (q (w 0x1c3c54017800e 0xd600387ce8047 0x1fe202ec0070fb5 0x1c2d6405f800e) (w 0x1c600387b080cf 0x1c22039c0070fe5 0x1c3cf4075800e 0x1ee00382e280ef)))))) (q (q (q (q (q (w 0x1d52041c0070619 0x1c6644085800e 0x22e00383448113 0x3ea017c007005d) (w 0xfcc1ce4007800e 0x14840a6408d88b6 0x22a45bb8a970a3e 0x2462b4838f0d5a)) (q (w 0x3a04ac487001d 0x15a402f409988fe 0x15e02b89f8813b 0x17a050c2cd1231) (w 0x74016406180c2 0xb61dd800e803b 0x3a051c495001d 0x126400740a7877e))) (q (q (w 0x2be094800e815b 0x3a058c48b001d 0x4ac00740b58912 0x2e6240800e816f) (w 0x12a2007c485001d 0x11b424840bb88da 0x2d2c1348188817b 0x346001811c819f)) (q (w 0x1ffc03882bb00ed 0x1abc44480d081ab 0xd4401540d18ad6 0x12e425b82d11ac2) (w 0xac00480328057 0x3a400f40d7896a 0x7e401d800b0b52 0xee0378036803f)))) (q (q (q (w 0xcfc0c48c4900f1 0x1be001808b0022 0x9dc28d825109a1 0xd6c2f383b7007a) (w 0x22cc2e280f70c2a 0x1ae418480391072 0x15cc4a586b50d6e 0x16a4165831b0936)) (q (w 0x7c53085370f1a 0xec211806f03f2 0x1f0c3f785070a0a 0x4404587f50e1a) (w 0x7e06b80030012 0x243f78061006d 0x1c03e8a308073 0x2a01dc073002e))) (q (q (w 0x1201ec0ad0146 0x172002c8690b36 0x21c02e406f8b7e 0x12ec25e80b680f3) (w 0x12f425d844480fb 0x28e0538098810f 0x2422056c3230219 0x1e8a06cc5910492)) (q (w 0xdc426140dd8592 0x125c14a40df984a 0x3b413b40e38976 0x82407f81b10a0a) (w 0x207c35788b70232 0x2e2072c2510d5a 0x3a074c00f14de 0x3a075c43f157e))))) (q (q (q (q (w 0x116a016c02d00fa 0xcd419b80e718a2 0x1fe25c807f096e 0xd5a021c0430a45) (w 0x1312073c35b045a 0x712077c50712a6 0x3c65a580e1035e 0x1abc45b81a11091)) (q (w 0xf207ac417082a 0xc2078c0f1019e 0x13cc2788391031a 0x2394346873d1566) (w 0x25c36986d10c9e 0x1bc1548a31007e 0xd5a018c07500ba 0x1932037c17b0612))) (q (q (w 0x104c52340f984e6 0x2e4057800a81f7 0x2d2a051c03d0146 0x1aba057c0cf0582) (w 0x2422049c5690126 0x14402140b9970e 0x10642c9859b0eb2 0x22021c8a910d2)) (q (w 0x8c426240fd896a 0x4d207fc50b0b0e 0x3b4073406580ca 0x19459d832b1ade) (w 0x222407f86b90b8a 0x9543578d6d116e 0x1ab443486b51072 0x39e0ec80658ad6)))) (q (q (q (w 0x29e01e80a70129 0x27f2016c0b50059 0x142c0a540ed8a12 0x40e25a808a81ff) (w 0x41605880b500b1 0x2d4a083c0b100b1 0x2e4048410b866e 0x10e2048c7dd0fde)) (q (w 0x304c3e240af815e 0x23741a085848173 0x1ad441c810d84aa 0x1adc2e386ad10d2) (w 0x1abc44485850a16 0x222444f8d990172 0x2e62b586af116e 0x34e3e180d30ff9))) (q (q (w 0x21d43db40b98172 0x34606880b8821f 0x6fa088c0930f01 0x1abc438806100b6) (w 0x1fbc05c80370ad6 0xce068803301a2 0x2ad402780970341 0x25a466c8991100e)) (q (w 0x1f7401c84190e62 0x22a43d08003006e 0x15ac35b85c70d5a 0x13c05781be809f) (w 0x15ac04186af10e2 0xcc06880b9006e 0x23c0bc81fe80c3 0x7c10e80a1026e))))))) (q (q (q (q (q (q (w 0x1abc45b804f1146 0x1e8435b85c71166 0x274356881f0466 0xcc030878d0936) (w 0x7e06880b90fde 0x2cc6714033896a 0x6245a581cf1182 0xce0198380809f)) (q (w 0x22242c3830b021d 0x34a030c009116e 0x2a2429340838066 0x23e17484f304b2) (w 0x36c184817706ad 0x1a543c6808f12a6 0x6740ed81870872 0xddc1b987d10512))) (q (q (w 0x130c43a8b09098a 0x1c3426680030fea 0x22a434680d70b22 0x343ee8419050e) (w 0x1abc45b86b90b8a 0x362b586ad006e 0x1bc072849b06b5 0x10467a80ef08be)) (q (w 0x133425c84b704ba 0x1f743fa85910e1a 0x1714356881f116e 0x18dc20987d10d72) (w 0x1f0c3d982810d5e 0x2c242b580370006 0x343d98281006e 0xcc3e1801f0106)))) (q (q (q (w 0x33cc285810c801b 0x171c44f84650b0a 0x22dc444883910d2 0x1abc35a86ad0d6e) (w 0x2aa43fe401f8ad2 0xb243d0401f803e 0xafc12d8b1a8067 0xafc3d94041801a)) (q (w 0x106006804100df 0x278c0708891009d 0x358c52a80cf1936 0x7c00682b9042a) (w 0x68c0158bec809f 0x314c4648c9b02d6 0xd3406e408389ca 0x3400f80830066))) (q (q (w 0xf64042401f809e 0x364161404f87b6 0x24a00fc00d003e 0x2642041c8f50042) (w 0xdfc1b280270072 0x6746438c0f010a 0xc21c802900b6 0x1840df4027803e)) (q (w 0x9c2b486af10e2 0x10400f80370006 0x9144938032804f 0x34013801f0006) (w 0x7c0018cd6804f 0x34165878c803f 0x2422006c01f004e 0x3403e82fd0636))))) (q (q (q (q (w 0x3a41be80b6803f 0x2de401680b5087e 0x9e05f8029034e 0x42442b804705c1) (w 0x20e444487cb0b1e 0x227c35688690d6a 0xe62b486af116e 0x26c00fcb1d003d)) (q (w 0x8e407880aa8083 0x21c441c8041013e 0x9c2b486af0d6a 0x245864041801a) (w 0x229c27e809480c3 0x2c7418080c305fa 0x26c047c00d00fa 0x3c43f740418082))) (q (q (w 0xa6401580938122 0x1ad441c87fd01e6 0x1294484402b8ad2 0xae02087fd0056) (w 0xa2020c4130105 0x12d401c4083963a 0x3cc04d80410073 0x1f4a00dc02b0036)) (q (w 0x2c6c020830515e6 0xac16d80f30036 0x285c0c480908037 0x242418d84a5064e) (w 0x6c3fe82db01e6 0xae00f811c8037 0x4d2048c0fd13f9 0x78447a40958626)))) (q (q (q (w 0x20442484c1033e 0x1f4c125858f168e 0x18204bc0ed0e22 0xa435d8305097a) (w 0x982014c0bf05a2 0x306c0b481c907ea 0x2afc04c800f1716 0x2fc0338c73010a)) (q (w 0x1f402b400f80d2 0x2c405a811d00b2 0x184048800e80c3 0x1abc44480290ffe) (w 0x3400d80bf0ad2 0x1e8c06e8096801f 0x1abc45b88890056 0x3e00d800f0ad2))) (q (q (w 0xdd41158019041d 0xc144b98a1305f6 0x1ffc033800d111e 0x78c00d80690106) (w 0x662b486af1112 0x10400480390fa5 0x3cc0078019124e 0x1f2c42b8094801f)) (q (w 0x64451185968033 0x1ff416884390d76 0xcc2b586ad10d2 0x12942cb4029817e) (w 0x21a43fe80290057 0x6c019856b0d5a 0x3cc0494029801e 0x1fa01cc2990ffa)))))) (q (q (q (q (q (w 0x55201ec0cf007a 0x2e7c0e9859b00a2 0xe401e8ced0fba 0x22a4079800d0532) (w 0x1ff443488570fa2 0x21a43fe81bf0056 0x1ab443888390052 0xcc2b586af0d6a)) (q (w 0x26a007c01b001e 0x6fa00dc00f0006 0x15a43578871018e 0xa600d800f006e) (w 0x306c02781e90ab5 0x7942728b7909c2 0xae05f8531145a 0x1d1455d8a570279))) (q (q (w 0x10da019c70d0f42 0xac25b80490166 0x6dc3f780330972 0x2c5c4b480c5070a) (w 0x171c14287311486 0x22dc31588391152 0x1ab435b86370a7a 0x15b420c86af0d6a)) (q (w 0x1bc3d980290fba 0xdc00d870d0fea 0x3400780030022 0x15c08280ea801f) (w 0x30405883e08037 0x1f45bc805905fa 0x340078cf9005a 0x125c0e340298012)))) (q (q (q (w 0x40425d80870562 0x3172015c2cf097a 0xce0ec800f00ca 0xcc3d688f90fe1) (w 0x21a4004800d0056 0x1abc45b889f0d5a 0xe3c02a40338ad6 0x3246b780ff02c6)) (q (w 0x39c3ef878f10a2 0x1abc45b889f001e 0x20e435688a90066 0xe6014856b0d6a) (w 0xe43eb80430fe1 0x13b42b586ad0066 0x112019c0290012 0xe6007800d0056))) (q (q (w 0xb2c37282e70f05 0x3c01980390a12 0x192014c0290012 0xc01440338596) (w 0x21a014c9270012 0x29c0054039859e 0x23c167810b06f6 0x442005c00d00fa)) (q (w 0x1f2a01ec00f131a 0xf2019c7d30066 0x15a435788b7113e 0x1e02005c00b0052) (w 0x3e2019c00f0066 0x22dc44f8033003e 0xa400585690d5e 0x17ec031403d83b2))))) (q (q (q (q (w 0x12c07b80010c92 0x161405483d1003a 0x4445a38311084e 0xb9407d8b310b12) (w 0x18ac4448871001a 0x15a435788b7113e 0x764019803d001e 0x1abc45b889f09da)) (q (w 0x26c014800b0ad2 0xd8c03140018006 0x3dc32485fb08de 0x2cc42c283d10096) (w 0x8443888890c56 0x23d435783130622 0x3417285691636 0x404d400b8826))) (q (q (w 0x28c10b81068003 0x1f45bc80c30602 0xfd405d401d805a 0xea40348557011a) (w 0x29408f8125148a 0x12f408084bb00da 0x86033800d003a 0x358c4478305010d)) (q (w 0x84000800f00f6 0x284c07140218002 0xb403e8b790602 0x27f402982068053) (w 0x22dc44f86b70b8e 0x3c6b1856b0d5e 0x401080290002 0x3d43264021801a)))) (q (q (q (w 0x1e8c3c788a3168e 0x2224010801f0fa6 0x3c6b1856b0d5e 0x643e9401f8002) (w 0x27f444782350016 0x20e4434889f003e 0x1abc35a86ad116e 0x40078d630ad6)) (q (w 0x27f2005c02109da 0x24000800f1ac6 0xb144fe400b8016 0x3400180090022) (w 0x12d40058001001e 0x15a43578889023a 0x40078c3c8003 0x1d2004c05f0003))) (q (q (w 0x1c502400b8002 0x4004813f00e6 0x5245e3813e801b 0x24aa007c0010012) (w 0x6601a80150116 0x7e0008009004e 0x54045800711fd 0x4fc00f808900b6)) (q (w 0x7e0008009001e 0x7403880070ed9 0x403b8017015e 0x3c09f801f0032) (w 0x2d2200ec0090002 0xf7c5bc80bd04f6 0x2fc6398c2500b6 0x3c00e800d002a))))))))) (q (q (q (q (q (w 0x6d4038401d8002 0x4fc00680150056 0x74011817d001e 0x3374091401f8002) (w 0x1a44fb89f5060a 0x1b405281250752 0x19c08084bb097a 0x7c00e802302fa)) (q (w 0x240068015001e 0x2e4c038401f8002 0x74011813f003e 0x1f401d401d8002) (w 0x6e00080bf0036 0x340168b790071 0x6c01181ef00e2 0x4fc007801d00ba))) (q (q (w 0xa4006401b8002 0x52006c00f0036 0x1044018400f8002 0x1c000805d006a) (w 0x3400780730116 0x400b813f003a 0x204002866a800f 0x24005850b0682)) (q (w 0x1450580cc800b 0x2420c803f009a 0x1419488f2800b 0x2402e8419008e) (w 0x5c000813f0002 0x16000801d000e 0x240008bd50045 0x18f437d8371184a)))) (q (q (q (w 0x1cc04585850d8a 0x2400080050006 0x1c5a7805c800f 0x5c2c286c511ca) (w 0x14001808b006e 0xd2003c0090002 0xc04580071256 0x160008009000a)) (q (w 0x12d4362806b00e5 0x1421c819d03c6 0x1d82003c0010012 0x1400380710206) (w 0x1e0048001027e 0x360048c350871 0x3401780df00f1 0xdc2c286c50c7a))) (q (q (w 0x1c001808b00e6 0x290a006c0090002 0x67402e84c90742 0x239431e8a2d00b6) (w 0x161436485c70d8a 0x92007c0090002 0x9d409c831302f6 0xebc1d881db015a)) (q (w 0x1e400982850506 0x3c03b80d5018e 0x1afc36585fd0b8a 0x3400880710b0a) (w 0xdc00180730116 0x40058009000e 0x1408180ca8007 0x24001802302fa))))) (w 0x2400080190002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h36 h44 h46 h47 h48 h50 h52 h58 h59 h61 h64 h89 h90 h100 h105 h114 h120 h122 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2454614 := ⟨⟨⟨⟨⟨(R u1 Z17 1),Z1002,(R u71 Z2004 71),Z3489⟩,⟨(R u7 (R u6 Z318 6) 7),(R u57 Z1229 57),(R (R Z2325 u105 105) u125 125),Z3786⟩,⟨Z557,(R (R Z1479 u89 89) u125 125),Z2753,Z3927⟩,⟨(R (R Z790 u96 96) u112 112),(R (R Z1743 u100 100) u114 114),(R (R Z3101 u122 122) u123 123),Z4021⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1053 u69 69),(R u57 Z2083 57),Z3577⟩,⟨(R u65 Z399 65),(R Z1344 u59 59),Z2427,Z3833⟩,⟨Z613,(R u32 Z1538 32),Z2824,Z3946⟩,⟨(R u50 Z858 50),(R u36 Z1800 36),Z3257,(R Z4046 u126 126)⟩⟩,⟨⟨(R Z189 u100 100),(R u70 Z1097 70),Z2170,Z3658⟩,⟨(R u90 Z466 90),Z1383,(R u50 Z2560 50),Z3874⟩,⟨(R u70 Z667 70),Z1579,Z2849,Z3974⟩,⟨Z925,Z1895,Z3335,Z4087⟩⟩,⟨⟨(R u7 Z295 7),(R u71 Z1146 71),Z2259,Z3733⟩,⟨Z510,Z1421,(R Z2645 u123 123),Z3901⟩,⟨(R u71 Z720 71),(R u1 Z1644 1),(R u120 Z2911 120),Z3996⟩,⟨(R Z974 u52 52),(R u70 Z1950 70),Z3408,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1022,(R u48 (R u36 Z2016 36) 48),Z3509⟩,⟨(R u71 (R u70 Z344 70) 71),(R u57 Z1235 57),Z2360,Z3792⟩,⟨Z577,(R u32 Z1484 32),(R u50 Z2770 50),Z3933⟩,⟨(R u1 Z800 1),(R u36 Z1749 36),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4027⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u6 Z1067 6),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3591⟩,⟨Z425,(R Z1348 u59 59),(R Z2432 u112 112),Z3840⟩,⟨Z622,(R u32 Z1543 32),(R u120 Z2833 120),Z3952⟩,⟨(R u90 Z876 90),(R (R (R u36 Z1825 36) u44 44) u52 52),(R (R Z3263 u123 123) u125 125),Z4067⟩⟩,⟨⟨(R u6 Z257 6),(R u70 Z1103 70),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3670⟩,⟨Z481,(R u32 Z1393 32),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3878⟩,⟨(R u70 Z674 70),(R u32 Z1588 32),(R u120 Z2887 120),Z3978⟩,⟨Z931,(R u6 Z1909 6),Z3353,Z4114⟩⟩,⟨⟨(R u71 Z302 71),(R u71 Z1153 71),(R (R Z2274 u100 100) u112 112),Z3756⟩,⟨Z519,Z1439,(R u120 Z2691 120),Z3905⟩,⟨(R u71 Z727 71),(R u113 (R u65 Z1676 65) 113),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4004⟩,⟨Z978,(R u7 Z1962 7),Z3424,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1034,(R u57 Z2067 57),Z3517⟩,⟨(R u1 Z373 1),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R Z2379 u112 112) u126 126),Z3817⟩,⟨Z583,(R u32 Z1496 32),(R u120 Z2783 120),Z3937⟩,⟨(R u65 Z821 65),Z1760,Z3211,Z4033⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u6 Z1074 6),Z2154,Z3615⟩,⟨Z448,(R (R Z1371 u89 89) u123 123),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3860⟩,⟨(R Z630 u69 69),Z1550,(R u120 Z2837 120),Z3960⟩,⟨Z900,Z1869,Z3318,Z4074⟩⟩,⟨⟨(R u70 Z273 70),(R u7 Z1116 7),Z2205,Z3712⟩,⟨Z495,(R u90 Z1404 90),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3882⟩,⟨Z682,(R u32 Z1599 32),(R u120 Z2900 120),Z3982⟩,⟨Z942,(R u6 Z1924 6),Z3376,(R Z4121 u126 126)⟩⟩,⟨⟨(R u71 Z310 71),Z1163,(R (R (R Z2299 u46 46) u47 47) u61 61),Z3762⟩,⟨Z526,(R Z1452 u61 61),(R (R Z2721 u49 49) u61 61),Z3911⟩,⟨Z739,Z1693,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4010⟩,⟨Z988,(R u71 Z1988 71),Z3434,Z4157⟩⟩⟩,⟨⟨⟨Z35,Z1041,(R u57 Z2076 57),Z3550⟩,⟨(R u1 Z383 1),Z1322,Z2421,Z3823⟩,⟨(R Z602 u5 5),(R (R Z1531 u96 96) u126 126),Z2818,Z3942⟩,⟨(R u113 (R u65 Z834 65) 113),Z1789,(R (R (R Z3237 u47 47) u59 59) u61 61),Z4039⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u70 Z1089 70),(R (R Z2164 u105 105) u122 122),Z3652⟩,⟨Z454,Z1375,(R u121 (R u113 Z2529 113) 121),Z3864⟩,⟨(R u6 Z644 6),Z1573,(R u120 Z2841 120),Z3968⟩,⟨Z907,Z1881,Z3323,Z4080⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u7 Z1130 7),(R (R Z2220 u105 105) u123 123),Z3719⟩,⟨Z503,Z1411,(R u113 Z2624 113),Z3886⟩,⟨(R u7 Z694 7),(R (R u32 Z1611 32) u64 64),(R u120 Z2907 120),Z3988⟩,⟨Z951,(R u70 Z1944 70),Z3384,Z4127⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 Z1193 120),Z2306,Z3778⟩,⟨(R Z550 u44 44),Z1468,(R u113 Z2738 113),Z3919⟩,⟨(R u48 Z752 48),(R u50 (R u36 Z1707 36) 50),Z3097,Z4014⟩,⟨Z995,(R u71 Z1999 71),Z3441,(R Z4165 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1003,Z2005,Z3491⟩,⟨(R u7 (R u6 Z319 6) 7),(R u57 Z1231 57),(R Z2326 u125 125),Z3787⟩,⟨Z562,(R (R Z1480 u89 89) u125 125),(R u50 Z2758 50),Z3928⟩,⟨Z792,(R Z1744 u114 114),(R (R Z3102 u122 122) u123 123),Z4022⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1055 u69 69),Z2117,Z3578⟩,⟨(R u65 Z405 65),(R Z1345 u59 59),(R Z2429 u112 112),Z3835⟩,⟨Z616,(R u32 Z1539 32),(R Z2829 u56 56),Z3949⟩,⟨(R Z866 u26 26),(R (R (R u36 Z1820 36) u44 44) u52 52),(R (R Z3258 u123 123) u125 125),Z4047⟩⟩,⟨⟨(R Z190 u100 100),(R u70 Z1099 70),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3660⟩,⟨Z469,Z1384,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3875⟩,⟨(R u70 Z668 70),(R Z1581 u96 96),Z2850,(R Z3975 u126 126)⟩,⟨Z926,(R Z1900 u69 69),Z3337,(R Z4088 u126 126)⟩⟩,⟨⟨(R u7 Z296 7),(R u71 Z1148 71),Z2265,Z3735⟩,⟨Z512,(R Z1426 u96 96),(R u120 Z2678 120),Z3902⟩,⟨(R u71 Z721 71),(R u1 Z1647 1),(R u57 Z2928 57),Z3997⟩,⟨(R Z975 u52 52),(R u70 Z1951 70),Z3412,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1027 u5 5),(R u48 (R u36 Z2022 36) 48),Z3510⟩,⟨(R u71 (R u70 Z345 70) 71),(R u90 Z1307 90),Z2362,Z3801⟩,⟨Z578,(R u32 Z1485 32),(R u50 Z2771 50),Z3934⟩,⟨(R u1 Z804 1),(R u36 Z1751 36),(R (R (R Z3182 u46 46) u61 61) u64 64),Z4029⟩⟩,⟨⟨Z88,(R u6 Z1069 6),(R (R Z2141 u44 44) u58 58),Z3596⟩,⟨Z434,Z1354,(R Z2433 u112 112),Z3854⟩,⟨Z625,(R u32 Z1544 32),(R u120 Z2834 120),Z3957⟩,⟨(R u90 Z882 90),Z1852,(R u120 Z3295 120),Z4068⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1105,(R (R Z2196 u47 47) u59 59),Z3707⟩,⟨Z484,(R u32 Z1394 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3879⟩,⟨(R u70 Z676 70),(R u32 Z1590 32),(R u120 Z2890 120),Z3979⟩,⟨Z933,(R u6 Z1915 6),Z3372,Z4117⟩⟩,⟨⟨(R u71 Z303 71),(R u71 Z1155 71),(R (R Z2275 u100 100) u112 112),Z3758⟩,⟨Z521,Z1449,(R (R Z2697 u100 100) u114 114),Z3906⟩,⟨(R u71 Z729 71),(R u65 Z1679 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4005⟩,⟨Z981,(R u7 Z1968 7),Z3425,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1035,(R u57 Z2070 57),Z3522⟩,⟨(R u1 Z376 1),(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R Z2381 u112 112) u126 126),Z3818⟩,⟨Z590,(R u32 Z1497 32),(R (R Z2804 u114 114) u126 126),Z3938⟩,⟨(R u65 Z824 65),Z1763,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4034⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u6 Z1076 6),Z2156,Z3616⟩,⟨(R u90 Z450 90),(R (R Z1372 u89 89) u123 123),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3861⟩,⟨Z633,Z1553,(R u120 Z2838 120),Z3961⟩,⟨Z902,(R Z1874 u5 5),Z3319,(R Z4075 u126 126)⟩⟩,⟨⟨(R u70 Z277 70),(R u7 Z1120 7),Z2214,Z3713⟩,⟨Z496,(R u90 Z1405 90),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3883⟩,⟨Z686,(R u32 Z1608 32),(R u120 Z2902 120),Z3985⟩,⟨Z945,(R u70 Z1935 70),Z3378,Z4122⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1168 32),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3763⟩,⟨Z527,Z1456,(R (R Z2722 u49 49) u61 61),Z3912⟩,⟨(R u48 Z746 48),(R u50 (R u36 Z1696 36) 50),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z4011 u126 126)⟩,⟨Z990,(R u71 Z1991 71),Z3436,Z4159⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1045,(R u57 Z2078 57),Z3572⟩,⟨(R u1 Z385 1),Z1330,Z2422,Z3824⟩,⟨Z607,Z1534,Z2819,Z3943⟩,⟨(R u113 (R u65 Z837 65) 113),(R Z1794 u100 100),Z3245,Z4042⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u70 Z1091 70),(R (R Z2166 u105 105) u122 122),Z3653⟩,⟨(R u90 Z457 90),(R u32 Z1380 32),(R u121 (R u113 Z2531 113) 121),Z3866⟩,⟨(R u6 Z647 6),Z1575,Z2843,Z3969⟩,⟨Z913,Z1886,Z3328,Z4081⟩⟩,⟨⟨(R u7 Z285 7),(R u71 Z1139 71),(R (R Z2222 u105 105) u123 123),Z3721⟩,⟨Z504,(R u90 Z1415 90),Z2630,Z3896⟩,⟨(R u7 Z697 7),(R (R u32 Z1612 32) u64 64),(R u120 Z2908 120),Z3993⟩,⟨Z954,(R u70 Z1946 70),Z3385,Z4129⟩⟩,⟨⟨Z315,(R u120 Z1196 120),Z2311,Z3780⟩,⟨(R Z551 u44 44),(R (R Z1476 u89 89) u125 125),(R u113 Z2739 113),Z3920⟩,⟨(R u48 (R u32 Z755 32) 48),(R u50 Z1710 50),Z3098,Z4015⟩,⟨Z998,(R u71 Z2000 71),Z3446,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1004,Z2011,Z3495⟩,⟨(R u71 (R u70 Z342 70) 71),(R u57 Z1232 57),(R (R Z2327 u105 105) u125 125),Z3789⟩,⟨Z563,Z1481,(R u50 Z2759 50),Z3929⟩,⟨(R u1 Z795 1),Z1746,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4023⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1057,Z2126,Z3579⟩,⟨(R (R Z417 u89 89) u105 105),(R Z1346 u59 59),(R Z2430 u112 112),Z3837⟩,⟨Z618,(R u32 Z1540 32),(R Z2830 u56 56),Z3950⟩,⟨Z872,(R (R (R u36 Z1823 36) u44 44) u52 52),(R (R Z3259 u123 123) u125 125),Z4063⟩⟩,⟨⟨(R u6 Z255 6),(R u70 Z1100 70),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3661⟩,⟨Z474,Z1385,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3876⟩,⟨(R u70 Z670 70),(R Z1584 u96 96),Z2858,(R Z3976 u126 126)⟩,⟨Z928,(R Z1901 u69 69),Z3339,Z4089⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u71 Z1150 71),(R (R Z2270 u100 100) u112 112),Z3737⟩,⟨Z513,Z1428,(R u120 Z2680 120),Z3903⟩,⟨(R u71 Z723 71),(R u65 Z1670 65),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3998⟩,⟨(R Z976 u52 52),Z1952,Z3415,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1028 u5 5),(R u120 Z2040 120),Z3512⟩,⟨Z368,(R u90 Z1312 90),(R (R Z2376 u112 112) u126 126),Z3803⟩,⟨Z579,Z1490,(R Z2777 u56 56),(R Z3935 u126 126)⟩,⟨(R u1 Z809 1),(R u36 Z1752 36),(R (R (R Z3183 u46 46) u58 58) u61 61),(R Z4030 u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u6 Z1071 6),(R (R Z2142 u46 46) u58 58),Z3613⟩,⟨(R Z442 u26 26),Z1356,(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3858⟩,⟨(R Z627 u69 69),Z1547,(R u120 Z2835 120),Z3958⟩,⟨(R Z894 u114 114),Z1860,(R (R (R Z3313 u96 96) u112 112) u126 126),Z4071⟩⟩,⟨⟨(R u70 Z271 70),Z1110,Z2201,Z3708⟩,⟨Z490,Z1395,Z2594,Z3880⟩,⟨(R u70 Z677 70),(R u32 Z1593 32),(R u120 Z2894 120),Z3980⟩,⟨Z935,(R u6 Z1918 6),Z3373,Z4118⟩⟩,⟨⟨(R u71 Z308 71),(R u71 Z1156 71),Z2276,Z3759⟩,⟨Z522,(R Z1450 u61 61),Z2700,Z3909⟩,⟨(R u71 Z730 71),(R u113 (R u65 Z1682 65) 113),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4006⟩,⟨Z984,(R u7 Z1971 7),Z3427,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1037,(R u57 Z2072 57),Z3546⟩,⟨(R u1 Z379 1),(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2419,Z3820⟩,⟨Z599,(R u90 Z1512 90),Z2806,Z3940⟩,⟨(R u113 (R u65 Z828 65) 113),Z1783,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4037⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u6 Z1077 6),Z2158,Z3619⟩,⟨Z451,(R Z1373 u123 123),(R u121 (R u113 Z2525 113) 121),Z3862⟩,⟨(R u6 Z635 6),Z1571,(R u120 Z2839 120),Z3962⟩,⟨Z903,(R Z1875 u5 5),Z3320,Z4076⟩⟩,⟨⟨(R u70 Z278 70),(R u7 Z1127 7),(R (R Z2217 u105 105) u123 123),Z3716⟩,⟨Z500,Z1409,(R (R Z2620 u49 49) u59 59),Z3884⟩,⟨(R u7 Z688 7),(R (R u32 Z1609 32) u64 64),(R u120 Z2903 120),Z3986⟩,⟨Z947,(R u70 Z1938 70),Z3380,Z4123⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1174 32),(R (R Z2301 u46 46) u61 61),Z3775⟩,⟨Z533,Z1457,(R u113 Z2733 113),Z3917⟩,⟨(R u48 (R u32 Z749 32) 48),(R u50 Z1701 50),Z3095,(R Z4012 u126 126)⟩,⟨Z992,(R u71 Z1993 71),Z3437,(R Z4160 u126 126)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1048,(R u57 Z2080 57),Z3574⟩,⟨Z391,Z1333,Z2424,Z3825⟩,⟨Z610,(R u32 Z1535 32),Z2820,Z3944⟩,⟨Z845,(R Z1795 u100 100),Z3246,Z4043⟩⟩,⟨⟨(R u36 Z161 36),(R u70 Z1093 70),(R (R Z2167 u105 105) u122 122),Z3654⟩,⟨(R u90 Z459 90),(R u32 Z1381 32),(R u121 (R u113 Z2532 113) 121),Z3868⟩,⟨(R u6 Z650 6),Z1576,Z2846,Z3970⟩,⟨Z916,Z1889,Z3331,Z4084⟩⟩,⟨⟨(R u7 Z286 7),(R u71 Z1142 71),Z2252,Z3722⟩,⟨Z506,(R u90 Z1416 90),(R u113 Z2633 113),Z3897⟩,⟨(R u7 Z703 7),(R (R u32 Z1613 32) u64 64),(R u120 Z2909 120),Z3994⟩,⟨Z963,(R u70 Z1947 70),Z3386,(R Z4130 u126 126)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z1202 120),Z2317,Z3782⟩,⟨(R Z552 u44 44),(R (R Z1477 u89 89) u125 125),(R u113 Z2745 113),Z3921⟩,⟨(R u48 (R u32 Z758 32) 48),Z1724,(R (R Z3099 u122 122) u123 123),Z4017⟩,⟨Z1000,(R u71 Z2002 71),Z3481,(R Z4167 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1006,(R u48 Z2013 48),Z3500⟩,⟨(R u71 (R u70 Z343 70) 71),(R u57 Z1234 57),(R (R Z2328 u105 105) u125 125),Z3791⟩,⟨Z574,(R u32 Z1483 32),(R u50 Z2760 50),Z3930⟩,⟨(R u1 Z798 1),(R u36 Z1748 36),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4026⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u6 Z1060 6),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3589⟩,⟨Z421,(R Z1347 u59 59),(R Z2431 u112 112),Z3839⟩,⟨Z619,(R u32 Z1541 32),(R Z2831 u56 56),Z3951⟩,⟨(R u90 Z873 90),(R (R (R u36 Z1824 36) u44 44) u52 52),(R (R Z3260 u123 123) u125 125),Z4066⟩⟩,⟨⟨(R u6 Z256 6),(R u70 Z1102 70),(R (R Z2194 u44 44) u59 59),Z3665⟩,⟨Z480,(R u32 Z1392 32),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3877⟩,⟨(R u70 Z673 70),(R Z1585 u96 96),(R u120 Z2886 120),Z3977⟩,⟨Z929,Z1905,Z3341,Z4113⟩⟩,⟨⟨(R u71 Z301 71),(R u71 Z1152 71),(R (R Z2271 u100 100) u112 112),Z3739⟩,⟨Z516,Z1434,Z2682,Z3904⟩,⟨(R u71 Z726 71),(R u65 Z1673 65),Z3052,Z4003⟩,⟨(R Z977 u52 52),Z1958,Z3417,(R Z4138 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1032,(R (R Z2059 u100 100) u112 112),Z3515⟩,⟨(R u1 Z370 1),(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R Z2378 u112 112) u126 126),Z3810⟩,⟨Z580,Z1491,(R u120 Z2782 120),(R Z3936 u126 126)⟩,⟨(R Z814 u49 49),(R u36 Z1754 36),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4031⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u6 Z1073 6),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3614⟩,⟨(R Z446 u26 26),(R (R Z1370 u89 89) u123 123),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3859⟩,⟨(R Z628 u69 69),Z1549,(R u120 Z2836 120),Z3959⟩,⟨Z898,Z1866,Z3317,Z4072⟩⟩,⟨⟨(R u70 Z272 70),(R u7 Z1113 7),Z2203,Z3710⟩,⟨Z493,(R u90 Z1403 90),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3881⟩,⟨(R u70 Z679 70),(R u32 Z1595 32),(R u120 Z2896 120),Z3981⟩,⟨Z939,(R u6 Z1921 6),Z3375,Z4120⟩⟩,⟨⟨(R u71 Z309 71),Z1158,(R (R (R Z2297 u46 46) u47 47) u61 61),Z3760⟩,⟨Z525,(R Z1451 u61 61),Z2703,Z3910⟩,⟨(R u71 Z732 71),(R u113 (R u65 Z1685 65) 113),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4009⟩,⟨Z986,(R u7 Z1977 7),Z3433,(R Z4156 u126 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1039,(R u57 Z2074 57),Z3547⟩,⟨(R u1 Z382 1),(R (R u90 Z1321 90) u122 122),Z2420,Z3821⟩,⟨(R Z601 u5 5),(R u90 Z1513 90),Z2817,Z3941⟩,⟨(R u65 Z830 65),Z1786,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4038⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u70 Z1086 70),Z2161,Z3620⟩,⟨(R u90 Z453 90),(R (R Z1374 u89 89) u123 123),(R u121 (R u113 Z2528 113) 121),Z3863⟩,⟨(R u6 Z638 6),Z1572,(R u120 Z2840 120),Z3967⟩,⟨Z905,Z1880,Z3321,Z4079⟩⟩,⟨⟨(R u70 Z279 70),(R u7 Z1129 7),(R (R Z2219 u105 105) u123 123),Z3718⟩,⟨Z501,Z1410,(R u113 Z2623 113),Z3885⟩,⟨(R u7 Z691 7),(R (R u32 Z1610 32) u64 64),(R u120 Z2906 120),Z3987⟩,⟨Z950,(R u70 Z1940 70),Z3382,Z4126⟩⟩,⟨⟨(R u71 Z313 71),(R Z1186 u56 56),Z2304,Z3776⟩,⟨Z548,Z1462,Z2736,Z3918⟩,⟨(R u32 Z751 32),(R u50 (R u36 Z1705 36) 50),Z3096,Z4013⟩,⟨Z993,(R u71 Z1997 71),Z3439,Z4161⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1051 u69 69),(R u57 Z2081 57),Z3575⟩,⟨(R u65 Z396 65),Z1336,Z2425,Z3830⟩,⟨Z612,(R u32 Z1536 32),Z2823,Z3945⟩,⟨(R u50 Z849 50),(R Z1796 u100 100),Z3247,Z4045⟩⟩,⟨⟨Z162,(R u70 Z1095 70),(R (R Z2168 u105 105) u122 122),Z3656⟩,⟨(R u90 Z463 90),(R u32 Z1382 32),(R (R u113 Z2537 113) u114 114),Z3873⟩,⟨(R u70 Z664 70),Z1578,Z2847,Z3973⟩,⟨Z919,Z1892,Z3333,Z4085⟩⟩,⟨⟨(R u7 Z287 7),(R u71 Z1144 71),Z2253,Z3724⟩,⟨Z507,(R u90 Z1417 90),Z2639,Z3900⟩,⟨(R u71 Z717 71),Z1640,(R u120 Z2910 120),Z3995⟩,⟨(R Z973 u52 52),(R u70 Z1949 70),Z3390,Z4131⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1210 u96 96),(R (R Z2323 u105 105) u125 125),Z3784⟩,⟨(R Z553 u44 44),(R Z1478 u125 125),(R Z2750 u125 125),Z3922⟩,⟨(R (R Z789 u96 96) u112 112),(R (R Z1742 u100 100) u114 114),(R (R Z3100 u122 122) u123 123),Z4018⟩,⟨Z1001,(R u71 Z2003 71),Z3488,Z1001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
