import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (lf 286725) (lf 12684992677) (lf 999920078253867210) (lf 3416479)) (node (lf 1187857) (lf 104465887019174) (lf 132506789159081) (lf 10201735192)) (node (lf 720660063086346376) (lf 9371806279240076607646) (lf 140754603065566) (lf 139650460008506)) (node (lf 2886000675) (lf 6376005711) (lf 3211569) (lf 2886000675))) (node (node (lf 565253) (lf 12819226791) (lf 6376087583) (lf 10201636888)) (node (lf 3422773267) (lf 33539064487963) (lf 16175194319) (lf 1917073)) (node (lf 120409073901723) (lf 5570650179) (lf 3260675) (lf 1966314)) (node (lf 1368103) (lf 1712209) (lf 3277119) (lf 1368103))) (node (node (lf 7379382255801213173892) (lf 3959857203) (lf 6376104017) (lf 1966085)) (node (lf 117108257235091) (lf 33539064504349) (lf 1153054011731607728) (lf 136349643374616)) (node (lf 12684894365) (lf 1477224663142154308) (lf 3162383) (lf 12684894365)) (node (lf 89462576903014139050622984) (lf 14295916691) (lf 3440987) (lf 89462576903014139050622984))) (node (node (lf 647185) (lf 11363464596172608782356) (lf 16040927399) (lf 12214919222)) (node (lf 87421443301523) (lf 69823216705567) (lf 141303956185305) (lf 15704948788)) (node (lf 12819095707) (lf 1663051) (lf 3195163) (lf 12819095707)) (node (lf 102816082665643) (lf 136903762026697) (lf 3482023) (lf 102816082665643)))) (node (node (node (lf 548899) (lf 7449485359) (lf 999919527894007962) (lf 3359103)) (node (lf 663569) (lf 855784546461073558) (lf 130857656139978) (lf 12080783412)) (node (lf 972865490711117960) (lf 12685025441) (lf 1153061708313116862) (lf 16107765832)) (node (lf 15235063971) (lf 7449731143) (lf 3424565) (lf 15235063971))) (node (node (lf 1613957) (lf 1450033) (lf 8523604047) (lf 12080685108)) (node (lf 10403094675) (lf 11584825526706189451290) (lf 17114718443) (lf 16644186232)) (node (lf 1286173) (lf 117111747322053) (lf 3449251) (lf 17047617662)) (node (lf 10846928735012479320070) (lf 132505178595533) (lf 3342661) (lf 10846928735012479320070))) (node (node (lf 1286289) (lf 12282405043) (lf 193520355475488) (lf 17046683653)) (node (lf 117110136316053) (lf 1423171021246464028) (lf 679987) (lf 102265856147496)) (node (lf 2214846487) (lf 119310502125765) (lf 3293455) (lf 2214846487)) (node (lf 10920724719606218145800) (lf 121510330671253) (lf 3408225) (lf 10920724719606218145800))) (node (node (lf 647215) (lf 103366241173652) (lf 1071984269831225510) (lf 1736839)) (node (lf 711652314142883974) (lf 12819325111) (lf 16712007896) (lf 102266795671606)) (node (lf 14966841503) (lf 129207314784459) (lf 3277089) (lf 14966841503)) (node (lf 129205167038635) (lf 119311240331416) (lf 3252619) (lf 129205167038635)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 761885) (lf 3506559)) (node (lf 1712273) (lf 31339772715033) (lf 1071985919098699946) (lf 12483436602)) (node (lf 50031738707987) (lf 140750240579760) (lf 17249067249) (lf 1917140)) (node (lf 1351717) (lf 14966989007) (lf 3359031) (lf 1351717))) (node (node (lf 581639) (lf 16174686383) (lf 8523604047) (lf 12483338298)) (node (lf 14161207443) (lf 105015911276715) (lf 140203773485231) (lf 98966247473176)) (node (lf 4093911069) (lf 1630279) (lf 3178761) (lf 4093911069)) (node (lf 100617059377319) (lf 1080978823360118928) (lf 3342667) (lf 100617059377319))) (node (node (lf 1417349) (lf 12550856883) (lf 1859683) (lf 1187975)) (node (lf 1237015) (lf 103916399665325) (lf 1728691) (lf 16107503656)) (node (lf 4228112411) (lf 128107668906183) (lf 3277077) (lf 4228112411)) (node (lf 128104984289447) (lf 972894631594852500) (lf 3391845) (lf 128104984289447))) (node (node (lf 1695889) (lf 1499191) (lf 16712081641) (lf 1917063)) (node (lf 18143619768329) (lf 12819292335) (lf 2089087) (lf 16107618358)) (node (lf 10625473221738958618640) (lf 14027432139) (lf 3309863) (lf 10625473221738958618640)) (node (lf 129205167022243) (lf 12765570287955625000986) (lf 3449251) (lf 129205167022243)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 121510263619740) (lf 1187845)) (node (lf 5570207763) (lf 66524279119913) (lf 140203907735787) (lf 1736849)) (node (lf 102814874558611) (lf 140750106263712) (lf 3187075) (lf 15705260122)) (node (lf 99517145063587) (lf 14966972615) (lf 3391803) (lf 99517145063587))) (node (node (lf 1630343) (lf 16174686377) (lf 139652943790286) (lf 14630469637)) (node (lf 29138736029715) (lf 855787295844155546) (lf 141303419363561) (lf 14228324376)) (node (lf 10805813403) (lf 13893181639) (lf 3244301) (lf 10805813403)) (node (lf 12282290339) (lf 679955) (lf 3424599) (lf 12282290339))) (node (node (lf 1679533) (lf 12550824083) (lf 1859747) (lf 11275395112)) (node (lf 30238650327059) (lf 851282596235411612) (lf 25233924152) (lf 102266661453876)) (node (lf 6375858207) (lf 8560226109437932765320) (lf 3293463) (lf 6375858207)) (node (lf 1044931881915957384) (lf 188022797254726) (lf 3211631) (lf 1044931881915957384))) (node (node (lf 1433759) (lf 11437260579666835947542) (lf 16712016041) (lf 16644104312)) (node (lf 10330428900450345598984) (lf 17114325151) (lf 210015244501054) (lf 119859250413626)) (node (lf 1335331) (lf 14832771277) (lf 3457321) (lf 1335331)) (node (lf 11611234469) (lf 122610379350219) (lf 3187075) (lf 11611234469))))) (node (node (node (node (lf 155655) (lf 1433647) (lf 999920078253867162) (lf 3441021)) (node (lf 139273) (lf 104465887019158) (lf 136904835670185) (lf 11274616849)) (node (lf 972865490711134356) (lf 12819341489) (lf 140754603065534) (lf 14228717640)) (node (lf 11208532131) (lf 7449747535) (lf 3309873) (lf 11208532131))) (node (node (lf 1122437) (lf 16040452263) (lf 778319) (lf 11274616837)) (node (lf 5570256915) (lf 34638576115739) (lf 16175194287) (lf 1966097)) (node (lf 120409073868947) (lf 1613893) (lf 3326211) (lf 16644915320)) (node (lf 30239321546787) (lf 5436465225) (lf 3309887) (lf 30239321546787))) (node (node (lf 7379454313395251101828) (lf 3557187619) (lf 6376103969) (lf 1966213)) (node (lf 117110136283283) (lf 4094124085) (lf 9445818464106941382832) (lf 139648178307096)) (node (lf 14832345237) (lf 12101424440460528091144) (lf 3211535) (lf 14832345237)) (node (lf 10920724719606218145828) (lf 14698569875) (lf 3490139) (lf 10920724719606218145828))) (node (node (lf 253959) (lf 11363446580124630417428) (lf 16040648871) (lf 12482723847)) (node (lf 100615582834835) (lf 69823216672815) (lf 140754200363224) (lf 16107601972)) (node (lf 14966579355) (lf 181424653688898) (lf 3277083) (lf 14966579355)) (node (lf 129204361732267) (lf 119311307448473) (lf 3359091) (lf 129204361732267)))) (node (node (node (lf 9518817198302440767492) (lf 4228243499) (lf 1810525) (lf 3383707)) (node (lf 1187977) (lf 31339772813353) (lf 130857656139946) (lf 12214255633)) (node (lf 1269787) (lf 17248526513) (lf 140203706269886) (lf 136352864600136)) (node (lf 11476983971) (lf 7449862223) (lf 3473717) (lf 11476983971))) (node (node (lf 73735) (lf 167129056133136) (lf 8523603999) (lf 12214255621)) (node (lf 12013707411) (lf 11584834533905444192282) (lf 16040943823) (lf 17046683665)) (node (lf 2214830107) (lf 112163609419908) (lf 3482023) (lf 139654620758136)) (node (lf 96218610196643) (lf 132505178595529) (lf 3211591) (lf 96218610196643))) (node (node (lf 1417361) (lf 12550840499) (lf 1585318752055590944) (lf 17046741118)) (node (lf 117110136348821) (lf 12685107381) (lf 203416228479026) (lf 14228455464)) (node (lf 4228128799) (lf 128106595147973) (lf 3326223) (lf 4228128799)) (node (lf 10920724719606218129416) (lf 990910679573217476) (lf 3440993) (lf 10920724719606218129416))) (node (node (lf 9961593105864873607174) (lf 99517749035156) (lf 127558517047462) (lf 14630469639)) (node (lf 819742003734659206) (lf 12819325103) (lf 140754200363224) (lf 14228570166)) (node (lf 8191210140627843104918) (lf 129207314800843) (lf 3293473) (lf 8191210140627843104918)) (node (lf 102816082649251) (lf 1794139) (lf 3375481) (lf 102816082649251)))) (node (node (node (lf 1335431) (lf 7449600047) (lf 121510733455565) (lf 1105925)) (node (lf 1204243) (lf 66524279136297) (lf 1957999) (lf 13422362641)) (node (lf 10404224882845128286226) (lf 140750240579744) (lf 17249018097) (lf 1966292)) (node (lf 29139809902627) (lf 13893198023) (lf 3424567) (lf 29139809902627))) (node (node (lf 1122439) (lf 11879686313) (lf 8523603999) (lf 13422862408)) (node (lf 12013756563) (lf 105015911211163) (lf 17114718415) (lf 100065759117336)) (node (lf 4093878293) (lf 4899528771) (lf 3211529) (lf 4093878293)) (node (lf 11745435815) (lf 1728595) (lf 3342673) (lf 11745435815))) (node (node (lf 1679493) (lf 12282388643) (lf 811075) (lf 10200743943)) (node (lf 1677910035) (lf 103916399665309) (lf 15168323762) (lf 136350717116456)) (node (lf 6375596059) (lf 119311039013061) (lf 3162391) (lf 6375596059)) (node (lf 792726454291169416) (lf 990909030104334484) (lf 3424613) (lf 792726454291169416))) (node (node (lf 1302663) (lf 34638441930775) (lf 16175145161) (lf 1966087)) (node (lf 31338296188951) (lf 12819292319) (lf 69826438225983) (lf 136351656640566)) (node (lf 10805829785) (lf 13758980293) (lf 3375401) (lf 10805829785)) (node (lf 837765199746654370) (lf 12765570287955624935450) (lf 3473785) (lf 837765199746654370)))) (node (node (node (lf 73733) (lf 11745452199) (lf 1826911) (lf 1089553)) (node (lf 1812127763) (lf 66524279119897) (lf 132507192090831) (lf 14630469649)) (node (lf 120409073885339) (lf 4765294659) (lf 3195139) (lf 16107913306)) (node (lf 99517413531813) (lf 16040714439) (lf 3440955) (lf 99517413531813))) (node (node (lf 40134926082057) (lf 8855234388183685070992) (lf 122610177917086) (lf 14630821978)) (node (lf 29139004497941) (lf 846779546229620890) (lf 1153054011731804368) (lf 119856968712216)) (node (lf 10537361557) (lf 113263121064070) (lf 3260685) (lf 10537361557)) (node (lf 12282355879) (lf 6107586627) (lf 3490135) (lf 12282355879))) (node (node (lf 918828892453732484) (lf 6863008549520194945170) (lf 15772442787) (lf 12080021511)) (node (lf 3691175955) (lf 1564735) (lf 25233924152) (lf 109963242962996)) (node (lf 10805829783) (lf 8560262138234951729288) (lf 3424537) (lf 10805829783)) (node (lf 1044931881915941000) (lf 188022797254678) (lf 3285391) (lf 1044931881915941000))) (node (node (lf 1695903) (lf 11437233557518980268054) (lf 15638012073) (lf 17046683655)) (node (lf 10330428900450345582600) (lf 105015911309487) (lf 141304358887647) (lf 15704997946)) (node (lf 2617548835) (lf 14832738501) (lf 3162411) (lf 2617548835)) (node (lf 12684992683) (lf 122610379350171) (lf 3219847) (lf 12684992683))))) (node (node (node (node (lf 286727) (lf 3288719399) (lf 999920078253801626) (lf 3506557)) (node (lf 270353) (lf 100617260679318) (lf 1117024664621220008) (lf 11275477032)) (node (lf 972861642219094152) (lf 17248542909) (lf 140754602934462) (lf 119860189937736)) (node (lf 11476967587) (lf 7449731147) (lf 3375413) (lf 11476967587))) (node (node (lf 1220741) (lf 16040583343) (lf 1040479) (lf 11275378728)) (node (lf 82814444134824463330082835) (lf 11584834534455804051498) (lf 140203907735759) (lf 1966225)) (node (lf 837756402579759250) (lf 4899512387) (lf 3350935) (lf 17047568510)) (node (lf 30239724216359) (lf 1513254010252492816) (lf 3350935) (lf 30239724216359))) (node (node (lf 237585) (lf 3557187603) (lf 6241787937) (lf 16643981317)) (node (lf 99516339658901) (lf 4094124061) (lf 811091) (lf 98967321215016)) (node (lf 14832607389) (lf 1477224663142154248) (lf 3244303) (lf 14832607389)) (node (lf 10920688686960707141640) (lf 119860996235410) (lf 3318163) (lf 10920688686960707141640))) (node (node (lf 385055) (lf 11363464594523139899412) (lf 130857454813382) (lf 12483354682)) (node (lf 100615985504407) (lf 69823216672799) (lf 17181909224) (lf 136351522422836)) (node (lf 12819095703) (lf 120410416455883) (lf 3178785) (lf 12819095703)) (node (lf 102815948431523) (lf 136903762026649) (lf 3391859) (lf 102815948431523)))) (node (node (node (lf 1204357) (lf 7449468971) (lf 761947) (lf 3408255)) (node (lf 1319057) (lf 31339772813337) (lf 130857655943338) (lf 12215001142)) (node (lf 50031738724379) (lf 17248526497) (lf 141304358969585) (lf 139651399532616)) (node (lf 12013854883) (lf 14027448523) (lf 3506485) (lf 12013854883))) (node (node (lf 188423) (lf 11879702697) (lf 8523604059) (lf 12214902838)) (node (lf 14161191059) (lf 103916399648939) (lf 16040943791) (lf 17046839422)) (node (lf 1946378261) (lf 116561655931012) (lf 3547567) (lf 1946378261)) (node (lf 100616656707747) (lf 132505178579145) (lf 3424585) (lf 100616656707747))) (node (node (lf 1679505) (lf 12148170915) (lf 193520355377184) (lf 139271)) (node (lf 7822122132367603810436) (lf 12685107373) (lf 1859795) (lf 119858042454056)) (node (lf 6375612447) (lf 119311039013063) (lf 3358995) (lf 6375612447)) (node (lf 97318121824421) (lf 8117540287063797563540) (lf 3490145) (lf 97318121824421))) (node (node (lf 1302673) (lf 846776247694688404) (lf 130857454583974) (lf 14630838362)) (node (lf 1253401) (lf 12819325087) (lf 761917) (lf 119858981978166)) (node (lf 1318945) (lf 119860593524939) (lf 3211559) (lf 1318945)) (node (lf 129204361715875) (lf 51133398278171) (lf 3408249) (lf 129204361715875)))) (node (node (node (lf 1335443) (lf 11879702699) (lf 121510733455517) (lf 1089543)) (node (lf 1543675923) (lf 66524279136281) (lf 201218077605934) (lf 13422960712)) (node (lf 10404368998033204142098) (lf 1153025970829394080) (lf 141304291852528) (lf 16644735096)) (node (lf 3557072931) (lf 14966972619) (lf 3506487) (lf 3557072931))) (node (node (lf 1237127) (lf 132503030833321) (lf 140202699612367) (lf 1736709)) (node (lf 7748434236364146507923) (lf 855787295844221098) (lf 17114718383) (lf 102264782405656)) (node (lf 6241361941) (lf 5302198343) (lf 3178765) (lf 6241361941)) (node (lf 12282306727) (lf 745555) (lf 3359063) (lf 12282306727))) (node (node (lf 1417373) (lf 12282388627) (lf 811043) (lf 10201653272)) (node (lf 30238650343447) (lf 12685058221) (lf 2039929) (lf 139649252048936)) (node (lf 4228112407) (lf 128107132035269) (lf 3211543) (lf 4228112407)) (node (lf 1044931881915957412) (lf 990910679573102740) (lf 3457381) (lf 1044931881915957412))) (node (node (lf 1433735) (lf 34638307680279) (lf 16175145129) (lf 1966215)) (node (lf 18143619751945) (lf 17114325175) (lf 210015244632158) (lf 139650191573046)) (node (lf 10805813401) (lf 14832738507) (lf 3408169) (lf 10805813401)) (node (lf 1053937981860438178) (lf 12765561280206010400794) (lf 3506553) (lf 1053937981860438178)))) (node (node (node (lf 172037) (lf 12819226795) (lf 778331) (lf 1187973)) (node (lf 3422740499) (lf 66524279021593) (lf 132507192090799) (lf 14630920282)) (node (lf 102815008776339) (lf 5570601027) (lf 3219847) (lf 136354072559706)) (node (lf 774711505958748292) (lf 16040845519) (lf 3277117) (lf 774711505958748292))) (node (node (lf 79791760533807327459983364) (lf 1466419) (lf 139652943790238) (lf 1916933)) (node (lf 10182728842672787832836) (lf 855786745484361882) (lf 1153054011731804336) (lf 15704719384)) (node (lf 12684861595) (lf 1646665) (lf 3293453) (lf 12684861595)) (node (lf 6715398561535624495238) (lf 6107586579) (lf 3359067) (lf 6715398561535624495238))) (node (node (lf 253969) (lf 1482805) (lf 811045) (lf 12080701492)) (node (lf 3691241495) (lf 69823216705591) (lf 25233924152) (lf 14228553780)) (node (lf 12819112095) (lf 8560262142083443769480) (lf 3490073) (lf 12819112095)) (node (lf 1400875) (lf 188021991850006) (lf 3309935) (lf 1400875))) (node (node (lf 1695919) (lf 11437260579116744491030) (lf 136905372803273) (lf 17046757502)) (node (lf 119307280507029) (lf 105015911309471) (lf 141304358756543) (lf 16107651130)) (node (lf 2885984291) (lf 1695823) (lf 3309867) (lf 2885984291)) (node (lf 11879686309) (lf 121510733373595) (lf 3375485) (lf 11879686309))))) (node (node (node (node (lf 286739) (lf 4228259887) (lf 990912328639266970) (lf 3539325)) (node (lf 401425) (lf 104465886920854) (lf 131407411962027) (lf 12080021521)) (node (lf 972865490711134344) (lf 12819243169) (lf 1153061708313116862) (lf 15705112648)) (node (lf 12013838499) (lf 6375989319) (lf 3391797) (lf 12013838499))) (node (node (lf 1351813) (lf 8781505959783715651750) (lf 778271) (lf 12080021509)) (node (lf 10134659219) (lf 11584834534455804051482) (lf 140203907735727) (lf 16643981329)) (node (lf 981871590655615122) (lf 1459205866317692932) (lf 3416479) (lf 16644964472)) (node (lf 10846892702916925472774) (lf 114912858317001) (lf 3227973) (lf 10846892702916925472774))) (node (node (lf 147336437301252) (lf 3959873587) (lf 193520355475536) (lf 16644087928)) (node (lf 117108525703317) (lf 4094074909) (lf 811059) (lf 100066832859176)) (node (lf 1302559) (lf 1477224663142137864) (lf 3260687) (lf 1302559)) (node (lf 10920724715757726105608) (lf 119311307415701) (lf 3375457) (lf 10920724715757726105608))) (node (node (lf 647199) (lf 103366241173668) (lf 130857454813350) (lf 1736711)) (node (lf 100615985488019) (lf 11732412989545260630046) (lf 17181909208) (lf 139650057355316)) (node (lf 14966579351) (lf 129206509478091) (lf 3211553) (lf 14966579351)) (node (lf 129204227498147) (lf 136903761928345) (lf 3424627) (lf 129204227498147)))) (node (node (node (lf 1335429) (lf 4228243495) (lf 6241869853) (lf 3441023)) (node (lf 1450129) (lf 66524279136309) (lf 129207784521898) (lf 12482723857)) (node (lf 50031738740763) (lf 104466222547104) (lf 17249067257) (lf 14631469146)) (node (lf 12013887651) (lf 14027448519) (lf 3522869) (lf 12013887651))) (node (node (lf 319495) (lf 132503030849705) (lf 69825364451407) (lf 12482723845)) (node (lf 10403111059) (lf 103916399583387) (lf 140203773485263) (lf 92369177608216)) (node (lf 2214830101) (lf 116561924366468) (lf 3383707) (lf 2214830101)) (node (lf 11342766243) (lf 941365585509941392) (lf 3457353) (lf 11342766243))) (node (node (lf 1286277) (lf 12148170899) (lf 193520221159456) (lf 1187847)) (node (lf 7822230220957683957892) (lf 12685107357) (lf 1859763) (lf 15704850472)) (node (lf 2080595991) (lf 114912455614601) (lf 3227925) (lf 2080595991)) (node (lf 128104447402149) (lf 990910679573217428) (lf 3514795) (lf 128104447402149))) (node (node (lf 1433745) (lf 103366241058964) (lf 130857051930790) (lf 1916935)) (node (lf 18143619768341) (lf 17114325179) (lf 25502122044) (lf 15704965174)) (node (lf 2214846489) (lf 128656686547147) (lf 3227943) (lf 2214846489)) (node (lf 129205167055019) (lf 12765570287955625001034) (lf 3424633) (lf 129205167055019)))) (node (node (node (lf 89070240841860) (lf 12819243183) (lf 121510666272924) (lf 1106053)) (node (lf 1812111379) (lf 31339638497305) (lf 16175194347) (lf 1736721)) (node (lf 120407194837147) (lf 140750240481440) (lf 3162371) (lf 17047388286)) (node (lf 3557105701) (lf 16040714443) (lf 3359035) (lf 3557105701))) (node (node (lf 1368199) (lf 16174686381) (lf 140202699612319) (lf 1736837)) (node (lf 1220629) (lf 855787295844221082) (lf 9372026984762365821102) (lf 109961363914776)) (node (lf 6241624093) (lf 12027628456416746422278) (lf 3195149) (lf 6241624093)) (node (lf 11745419427) (lf 680003) (lf 3408215) (lf 11745419427))) (node (node (lf 1679517) (lf 12550824099) (lf 1925347) (lf 11274616839)) (node (lf 3691192343) (lf 12685058205) (lf 3080313) (lf 100067638165556)) (node (lf 6375596055) (lf 128107668906181) (lf 3227927) (lf 6375596055)) (node (lf 1044928033423917192) (lf 5570617367) (lf 3162479) (lf 1044928033423917192))) (node (node (lf 1695879) (lf 11437260579666835947558) (lf 16712016073) (lf 16643981319)) (node (lf 10330428896601853558792) (lf 17114325167) (lf 210015244632126) (lf 14228602938)) (node (lf 725166411895472272) (lf 14027432133) (lf 3424553) (lf 725166411895472272)) (node (lf 11879686315) (lf 12765570287405265141786) (lf 3539321) (lf 11879686315)))) (node (node (node (lf 303109) (lf 16040452267) (lf 8523604059) (lf 10200743941)) (node (lf 5570224147) (lf 1531963) (lf 17114734831) (lf 1916945)) (node (lf 120407194820755) (lf 5570617411) (lf 3227907) (lf 139652607492186)) (node (lf 810742502000967812) (lf 8781650092566125297862) (lf 3162431) (lf 810742502000967812))) (node (node (lf 110512261243017) (lf 3691421747) (lf 139652943691934) (lf 1917061)) (node (lf 99516071190675) (lf 1548349) (lf 1085498367650955440) (lf 16107372568)) (node (lf 10805813397) (lf 44535120453701) (lf 3326221) (lf 10805813397)) (node (lf 1384489) (lf 14698586323) (lf 3391835) (lf 1384489))) (node (node (lf 385041) (lf 11363464596172608782372) (lf 195719646969892) (lf 12214255623)) (node (lf 84022336846697872777953286) (lf 69823216705583) (lf 25233924152) (lf 119858847760436)) (node (lf 10671579287) (lf 8560262142083443753096) (lf 3162395) (lf 10671579287)) (node (lf 163830319898658) (lf 188022797156374) (lf 3342703) (lf 163830319898658))) (node (node (lf 927837191354318982) (lf 105015642742935) (lf 136905372803241) (lf 10200743953)) (node (lf 119307817394327) (lf 140200551866551) (lf 140203773386943) (lf 136351925076026)) (node (lf 6644080675) (lf 5436465223) (lf 3178801) (lf 6644080675)) (node (lf 12685025453) (lf 122610245001371) (lf 3391869) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11aa396c0c907a1 0x14a4301472f836a 0x1cce2a1806a8e63 0x1ac28d85fb0a85) (w 0xb7427b47358016 0x1cbe267872e8e6f 0x1ce612582cb056d 0x1cee1b584350801)) (q (w 0x1cf629785eb09ad 0x182c2c8473f8b6a 0x14d23a1c5eb0e83 0x2c02385170bf2) (w 0x145e28b800a8e8b 0x11c29bc51d0a6d 0x134a2a1c5430e8f 0x35c13c474988ae))) (q (q (w 0x175629585d48e97 0x17b23a6c1230805 0x1d462e8874f8c02 0x1fa3a9c50d0a01) (w 0x7c42484755844a 0x12d41cd807e8eaf 0x1d561cd87548eb3 0x147428d84530015)) (q (w 0x904161825e8a3b 0x1d7612482848eb7 0x1d3e26e874f0b0d 0x183a3afc51309c9) (w 0x117a3b0c5b90be2 0x17cc26f4763898a 0x98a3b2c5790a56 0x9043b3c01f003a)))) (q (q (q (w 0x165e29785968ed3 0x5a2b7c5e90add 0x184c00c825504a6 0x1dae20684ee8c27) (w 0x17ac3b6c60b0c11 0x17562ea858a8edf 0x17b4300858704c5 0x7c00e877189ba)) (q (w 0x1dd63b784da8ee7 0xa12296c52d0b1d 0x163e31581a10c26 0x163a3bbc74f04bd) (w 0x71a2c7c0d101ae 0x92414147658eca 0x1dee20f84f88ef3 0x13ba3bec2ef0e71))) (q (q (w 0x1dfe20685270bfe 0x17b43c0c6010bfd 0x140a3c1c4df09de 0x11e42724785893e) (w 0x1e260e386228f0f 0xa0a295c52b0af1 0xe2427a457984a2 0x1dbc27c478b87b2)) (q (w 0x84c173478d89b6 0x184c141478f89ea 0x10943c646138c56 0x1d740da87888f1b) (w 0x7c00d875b0c4e 0x15cc2c282e90c5e 0x109427c86090a5e 0x184c16d82f50c92))))) (q (q (q (q (w 0x3cc2c780d70c56 0x17ec2b0457381a2 0x13e41c584f68ac3 0x157e2fc855e8b1f) (w 0x138a309c5290bdd 0x173c2ae478988fa 0x3ec3c8c5f50abb 0x18042e8479389b6)) (q (w 0x1e563ba84f48ba3 0x13d22c3c6010b0d 0x10a422687978706 0x14a629485ca8f33) (w 0x171a110c22100fd 0x1d723cdc4f50eda 0x6c3c9479d836a 0x1cf43044793803a))) (q (q (w 0x14023cfc4f70e7b 0x109427c47a18966 0x94417f82b68f47 0x1e9e0da84668f4b) (w 0x19022bcc2e90af1 0x11c432047a98a26 0x16223d4c7a909ca 0xbd43bc47318e62)) (q (w 0x188c3ce86268f57 0x19143c9829d0536 0x34406b862b0f52 0x1cc427745738ae6) (w 0x15de2f885768f27 0xd1a3d4c23f04c5 0x10741f84347888a 0xb0c1534445876a)))) (q (q (q (w 0x1ebe16d87a28f5b 0x149603585250a95 0x152e12582cb04cd 0x15921c0c3810f2d) (w 0x1dc22a9c5530bf2 0x1dc600f801d047e 0xb9c2a385db0b41 0x182c2da45a180d6)) (q (w 0x16e62f885b88b6b 0x182629786090f45 0x17f23cbc4990ea5 0xb743d147b18eda) (w 0x1ed620e84488f67 0x1e523dbc475097d 0x17842d747b98926 0x178630984d68b5f))) (q (q (w 0x10943ddc73d09f1 0x1efe2f684d68f7b 0xa3c3b845278a4e 0x1f0619c84648ee3) (w 0x130a3e1c2f50a09 0x14223e2c4a50756 0x3ea284c2f7094e 0xcba3e3c2970076)) (q (w 0x6dc23347c986f6 0x7623e6c4a30f97 0xefc20147cf836a 0x1f4e0c1826a8fa3) (w 0x17723eac373065d 0x1ac24a85490b8a 0x149e29385fe8faf 0x1a3228bc5190a2d)))))) (q (q (q (q (q (w 0x1aa228cc1d9036a 0x14d402347d989ae 0x1f7617a85028fb7 0xc3a3efc0bb04c1) (w 0x150c03547e1857e 0x146e2fd851a8a87 0x5a2fdc1b503a5 0x145a3f1c24d049e)) (q (w 0xa7426f47e5876e 0x23c04585fa8fcf 0x1fa612482668bf7 0x10223f5c42509e9) (w 0x6e423547ed86de 0x1fc60dc846e8fdf 0x23c04582950a31 0x1fce0b7844c8a33))) (q (q (w 0xf6a3fac493097d 0x16d42f547f781ae 0x1fee0cb82628ff3 0x17ba3fec2bf09dd) (w 0x41c34045298a52 0x14bc2f184ca8fff 0x16ec2e785948a5f 0x178e22b84888b2b)) (q (w 0x183c2c9c5f10b25 0x200e29484d69003 0xaf2402c73d09e9 0xb6c2814807890e) (w 0x1d5e22d87569013 0x1e0a405c7810b91 0x1ec4277480d8586 0x20460648108901f)))) (q (q (q (w 0x204e038806d087d 0x23418b84ff0981 0x14444098091011e 0xb0c27748139026) (w 0x204e40986a4902b 0x1fda3c9c79304bd 0x34413c4817876a 0x206e09187ec9033)) (q (w 0x1a122e6c5cf0b99 0x5c228cc29d0a32 0x1ac2a385db0ad2 0x15162a2806a8a8f) (w 0x1a821e2c0150789 0x24404784bf092e 0x207e249848a903b 0x492410c4a90a01))) (q (q (w 0x144428040b38166 0x209606182689047 0x1122413c2bf0f05 0xb6c40c48298262) (w 0x16b62f885ac9033 0x1412415c50f0a01 0x17c42ad482d8a1e 0x173c30884f48ab7)) (q (w 0x17c42e945bb8b76 0x20be12884d28ba7 0x20aa418c4710d49 0x125c352482b8952) (w 0x1944038833b08ca 0xf84274483388ae 0x13420c8833106b 0x12641886a10092))))) (q (q (q (q (w 0x1f8e30e86510fc5 0x97a418c24904d1 0x17e42eb48338482 0x11c24a85350baf) (w 0x4c41c08213106f 0x111c22487eb0f46 0x17fc2e5860f09de 0x17b42f786010be2)) (q (w 0x1864205842509ae 0x12602486a90102 0x208a41cc4731039 0x1ab4409883b893e) (w 0x12635280490d5b 0x204e012802907a5 0x20f638e83e10e09 0x1ba241fc5f90a81))) (q (q (w 0x1392420c241047e 0xa41e8484388fe 0xbdc2814845804a 0x882424c4a7108f) (w 0x17942654221806e 0xbcc07282828bcb 0x213618282809097 0x108c226837f07b1)) (q (w 0xe3c1cd84be8847 0x11643f7484f8676 0x214621984f88fdf 0x20a4277485385ca) (w 0x20a630185cb0822 0x215626d87f907bd 0xe240b8829501ae 0x172c172806b0f32)))) (q (q (q (w 0x183c27c84f50426 0x15a429a85f90a82 0xa2229ac53b0bb6 0xb7415342898372) (w 0x6d41404541848e 0x684068828690af 0x216e128885690b3 0xad242ec3b50e1d)) (q (w 0x1094402485f83e2 0x218e254850a90c3 0x1c4a432c5130e25 0xfc08048678472) (w 0x21ae0c2819e90d3 0x11a61ef833108d1 0x21b6054813b019d 0x11a2437c33107bd))) (q (q (w 0x169a234c49309e6 0x14dc2c045a78bd2 0x146c0054537808e 0x9ec2ca83de8a37) (w 0x165611f80d7051a 0x21c623c886509c9 0x14f2439c40d0e1d 0x150a29ec0470b8a)) (q (w 0xb1c130487585c6 0x115c23748778176 0x84c108827690f3 0x21f616384ee90f7) (w 0x1e642a1487f8822 0x172c34b86350cce 0x17bc2f8860f10a6 0x164411f828f10f6))))))) (q (q (q (q (q (q (w 0x17fc43f85eb0c16 0x164626b85ed0c02 0x20a429a8635008d 0x17c434b8667084a) (w 0x21c438a84d70bde 0x144438b885b0dd6 0x219c18845358e26 0x1132433c5350596)) (q (w 0x141c260841b0742 0x8e418b816d093e 0x17c42e585350e26 0x1b7414784d90bde) (w 0x1c5442d86eb10ce 0x1aa433c71710e2 0x1e6443a483f907e 0x1644429887f09ee))) (q (q (w 0xc5c165816d0dba 0x183c38982390622 0x18042f885ff0b96 0x199c26b85ed0bde) (w 0x216c37586970c6a 0x21c438a88670a6a 0x16460b182b68a6b 0x1c3a09cc1390625)) (q (w 0x17c42c445ff885a 0x219e01f81088b13 0x1ef21cfc36b073d 0xecc1ec487185b6) (w 0xbbc3d7871690eb 0x12ac24445358a6a 0x14d2440c36b08ae 0x135c2f785f10c1e)))) (q (q (q (w 0x1e1c43285358e2a 0xdac24745358a6a 0x220e01f81068bdf 0xdba3eac0290fa9) (w 0x94436488586e6 0x676013819c90db 0xcaa0cfc027033d 0xa4197432b8052)) (q (w 0x3ae01a80ea865f 0x3a20dec0370379 0xe43aa40e9806a 0x5de04681768eab) (w 0x8ea020c0330081 0x94067423b811e 0x33601280cc819f 0xeba1d8c0910761))) (q (q (w 0xcc02143af8122 0x10e014832c8067 0x1f22196c0390675 0x7e4435433b8052) (w 0xe9604483a48f93 0xc9a01ec01b0079 0xc419b43278042 0x6a601781a8866f)) (q (w 0x37a0d3c02f034d 0x7405e40df805a 0x5c60428170817b 0x1d62115c0870455) (w 0x11643e647598072 0x142628885088f9b 0x1f4a144c2530511 0xf0c40d47d384a6))))) (q (q (q (q (w 0x213e01c884e9037 0x2a28fc51f0015 0x148c00545218a42 0x148e29d80468017) (w 0x11a29cc539008d 0x152403540478a7e 0x2962a680a480d7 0x170a265c5e70995)) (q (w 0x182c2de453b8b9e 0x29630580a48a7f 0x16fa2a4c6010b31 0x18042f2454d8c02) (w 0x132e2f884ca8b33 0x167a2bdc5f90af5 0x17a42a7459f8bf2 0x155e2f485568a9f))) (q (q (w 0x148228fc5e90a3d 0x176c29145218bb6 0x15662e285588a47 0x1aa2b5c5c50ad5) (w 0x1694005406b8b8a 0x11e2d280468017 0x5a01ac035002d 0xdc00b407780ee)) (q (w 0xe601c8016806f 0x5a039c073002d 0x194400b407580ea 0x16f633680168b4b) (w 0x5a2dfc665002d 0x195400b45c38cb2 0x173e32e80168b8b 0x5a2edc671002d)))) (q (q (q (w 0x19e400b45e58cfa 0x17a633080168bcf 0x5a2f8c669002d 0x4403f40178cea) (w 0x4e009807e8023 0xf203fc61700fd 0x10201ec0830056 0x8c01940418046)) (q (w 0x17e601387c88067 0x1fa2d2c61d0b49 0x18ec2de407f8c3a 0x16fe31885be8b7b) (w 0x17122e1c6250b85 0x18a42e745c58c42 0x176e31f85da8b9f 0x179a2f2c64b0bc9))) (q (q (w 0x18b42f445e78c8e 0x17c631b85f08bd3 0x13a200bc643002d 0x182e1f0860188ee) (w 0x67230bc32b0795 0x187613582690402 0xfe424446218186 0x19460cb875a8c77)) (q (w 0x11ba32ac3d704f5 0x9ba32cc039006e 0x49232ec027004a 0xd44242466180ae) (w 0x1882332c46708de 0x16f2310c015049e 0x3240814669881a 0x7de0fb848a8207)))))) (q (q (q (q (q (w 0x19b612783c109a5 0x19c635d80d70dd9 0x96e006800f04b5 0x3a2019c08b0065) (w 0x1cc21f467582ce 0x1ec21c467980ee 0x9342694439887a 0x94135443d88b6)) (q (w 0xb7427c467d804e 0x21ae0b181248f93 0x1192443c7c90de1 0xe54244488988e6) (w 0x22360f8848a9117 0x1c7a0dbc1b708dd 0xec0e5488f881a 0xa4c3574891853a))) (q (q (w 0xa743594893852a 0xf7a449c8930d8e 0xb5c134489581ae 0xd5c25f48978196) (w 0x103438e435386a6 0x78e0f1848c9133 0x1c7a44dc24704ed 0x1b1a44ec425083a)) (q (w 0x1b5a44fc6c5051e 0x227e44f82930532 0x1cd2450c3b507b5 0x15940b848a388aa) (w 0x228e22988a2914b 0x15a2453c41d0dbd 0x37a454c1710a46 0x43408881710aa6)))) (q (q (q (w 0x166430645538292 0x44a456c7c91157 0x22be0a4809b0256 0x1a7400880130b79) (w 0x224042844c8d3b 0x138e23b84e29163 0x139a459c54f0a71 0x11c437148b587ca)) (q (w 0x14de29b822a916f 0x148605e85210aa1 0xa0a45cc29909b1 0xb7c2a148bb899e) (w 0xcb245fc2e1117b 0xb7413c48c18736 0x17d42e684469187 0x7240bd81a8918b))) (q (q (w 0x8dc260417b8396 0x13643b787c8918f 0xef61de851e8edf 0x11922eac5d504c5) (w 0x1d3c41948c9892e 0x25c08a474f832e 0x98409682a69197 0x23360088036825b)) (q (w 0x233e22d81e70915 0x22c4468c8a90891 0x23561c0844691a7 0x70a46bc20d0a85) (w 0x70a108c2090422 0x62c0f948d98352 0xd1e1a387c691b7 0xf6228ec4550a39))))) (q (q (q (q (w 0x10a446a47c78712 0xb64094817091ab 0xc5c41f81ff0aca 0x111c0b683830626) (w 0x1942094c44909ea 0x159630181ff8b12 0x10c43c548dd902a 0x205430485fc8f17)) (q (w 0x237e14c874e8c13 0x83415281ff0b35 0x183a106c2410586 0x52c22448e183fe) (w 0x5c4226415982b2 0x172c2b387330702 0x158c08a48e38c1e 0x9041308523012e))) (q (q (w 0x1c0cb88d891cb 0x16042b181150456 0x23663a385230ada 0x239e1dc809b07b5) (w 0xb84474c74711c5 0x1d12475c42505be 0x23aa3a2c8330326 0x215433b48ed90fe)) (q (w 0x1912477c031005a 0x109447788ed0ee6 0x15f40ef47738482 0x64c476c53d0552) (w 0xb0c477c83311ca 0x21fc16f82e10482 0x10a42a148f18b36 0xaa2479c2df05c2)))) (q (q (q (w 0x115c24581dd11b2 0xb7417083eb0482 0x13d4249859b05be 0x136c47987230c1e) (w 0x162c29582c310fe 0xfac478852d0bee 0x236647288ec8bef 0x19dc26d85ed0b0e)) (q (w 0xfac12085f7000a 0xb0c43f82df05c2 0x157407b45f78b36 0x6c2b987670b1a) (w 0x9043b985f7003a 0xb0c3a786a68bef 0x26404a83da8ee7 0x1dcc0ff85f691db))) (q (q (w 0x1d9c47745f78aca 0x166c16f82e10482 0x1dce30182c310fe 0x1d1a475c63511d5) (w 0x22d430f48ef90fe 0x109447188eb11de 0x180c43f82df05c2 0x199c45a865291d7)) (q (w 0xeba475c8eb0ca7 0x12242758371069a 0x115c23884650976 0x23ce249837d0e26) (w 0xb7c17088ef0e65 0x23ce479871091df 0x70428f81810551 0x34c07883b7022a)))))))) (q (q (q (q (q (q (q (w 0x8ac0cb83df07b2 0x14f429c855f0b06 0xb8416182410fb6 0xe041c4844d05be) (w 0x16d443f83eb11de 0x15cc07b40d389ea 0x34a00dc01d0036 0xf7a069c01b084a)) (q (w 0xb401580f90886 0x157447580d30062 0x16142c6852b0b6a 0x183c40a87730b16) (w 0xfac2cd85cb0c06 0xe04454844c8057 0x7fc01540d38852 0x3e442c81c88057))) (q (q (w 0x22c42e5855b0aee 0x1a2c45a867f084a 0x21404180870d2e 0x17dc16e82db0056) (w 0xb8441488e88057 0x1a9c33b864505be 0x2541ef41c1884a 0x1ccc2a88389017a)) (q (w 0x65c13287470a46 0xb7c170824103ff 0x109435386770c8a 0x21fc0e085b90b12) (w 0xee421145738586 0x1ccc2a88171017a 0x9943a385230ace 0x1a9c33b8645032e)))) (q (q (q (w 0x11322bbc299052e 0x159c39981710746 0x1c2c42cc7470ee7 0x15cc27a470b87c6) (w 0x21fc2bb85c70eda 0xb7c17082410586 0x7042dc8589084a 0xf3a2b9c299052e)) (q (w 0x15de0cb8265016e 0x1c2c14c8715077e 0x1734094840b0822 0x15cc2fe86050eda) (w 0x90416181c10b12 0x191416f82e105b6 0x1b0421286a70cee 0xac14c8715052e))) (q (q (w 0x65c13241c1853e 0x23a647984f48e17 0xdfc1dc80df07bd 0x17341bfc44d0846) (w 0x5c42dc88e90c22 0x15542b388e30e66 0xb7c170887f0e8e 0xb7434b86350ca6)) (q (w 0x34c3994423884a 0x4a420880d38e8e 0x17f4302876d0b9a 0xb6c14f842311d3) (w 0x18d432982df05c2 0xac14b84250d2e 0x7fe21281fe8847 0x16e40ff879b0ee5))))) (q (q (q (q (w 0x21fc3a388e30b12 0xb7c17082410586 0x23a4212861f0cfe 0x19fc30f86b7084a) (w 0xa7c27383e507c2 0x194c16f82e105b6 0xac0e08423052e 0x173443f80d28057)) (q (w 0x17ac2fa87810eda 0x188c34184db0bda 0x6540ef41c18cae 0x158c2bd81150552) (w 0x98405c85230fb6 0x161c2a4887f1066 0x70426d85ed0f02 0xb7c17082410586))) (q (q (w 0x37a0e0c6230d06 0x27e1ef83d9013e 0x238c39985b90712 0x1a0c06fc7470aaa) (w 0x21fc21286570c46 0x1ccc0b8837e83ff 0x17343a385550ace 0x13d430786110b72)) (q (w 0x188c341887f03fe 0xb8429384250cae 0xa6c16e81ff85be 0x1b421bfc3eb0382) (w 0x5f40ef442388e2 0x18142e684488aab 0x1b4c21184e48af7 0xae015837f0847)))) (q (q (q (w 0xa9a1bfc8b30179 0x18342c4854911ca 0x1ccc10684f70c1e 0x10ac12082c30e8e) (w 0x1cc443b420d8852 0x23843d1477390fe 0x16242cb812c8f37 0x4b643f86030bfa)) (q (w 0xf7c1ed831f0a3d 0x454132814f0326 0x157c2a888e7017a 0xc7e3ed85230a72) (w 0x1e042a4887f054e 0x183c30685890b72 0x1e6c14b84250f46 0xb0c31a86970cce))) (q (q (w 0x77a43bc3eb0482 0x2386472857d00ca 0x4b612082c30259 0x64c458853d11c1) (w 0x1d9c41982a7054a 0x18442c485490b9a 0x109427c860f0c1a 0x238609682410586)) (q (w 0x4c2f348e387d6 0x99404b80bc91d3 0x1a9c29c854f032e 0x187c18f48eb8c8a) (w 0x194c27383e51162 0x904161887f11d6 0x1734153878107d6 0x18442c485b90a92)))))) (q (q (q (q (q (w 0x109427c860f0c1a 0x21dc4718299052e 0x13da18fc2410586 0x15243b682a511ae) (w 0x21de12085ed0bd6 0x183c30984d70845 0xac18f842509f2 0xc7e161874e8057)) (q (w 0x2392105c20b03bd 0x11041ec442382a2 0x166c2d685b90686 0xccc10584230552) (w 0x2e401d8745076e 0xf8419186c30e1a 0x15f41e783d307ca 0x9840c9853d016e))) (q (q (w 0x19ec32482411066 0xd1a1a1c40b0d56 0x2dc191870d0076 0x102c1e783cb09c6) (w 0x5540a580f8868f 0xe8c19a83448847 0x722271c7330883 0x108c271820f040e)) (q (w 0xd1c1f0870d0076 0x19243a388b50d86 0x157438b86ab0cf6 0x162c2c6852b0b5e) (w 0xb0c40a887f0686 0xefc18f872b07d6 0x1b542b287170daa 0x26c08a43438056)))) (q (q (q (w 0x5bc465414f829e 0x1c3401d80f901ee 0x22d4361834707c2 0x20542918563029e) (w 0x165c2ae8607054e 0x16142c6852d0b5e 0xc7c39586510b16 0x9041618343025a)) (q (w 0x1b54355864907d6 0x3e60158717077e 0xa5c39588b50d85 0x1c5c07c816f8532) (w 0x2a015c02b0daa 0xd8c2d880470c9a 0x3e620688dc8017 0x1ec427c43438e1e))) (q (q (w 0x103420f8347902a 0x3e418f871c86c7 0x20fc09788a481f3 0x4be45888d50892) (w 0x20f401d874709c5 0x1a6c45a86bb09ce 0x21fc20686390cd6 0x14b42d78607102a)) (q (w 0x3e426a86510b16 0x3e61a182e105be 0x16143b6820d09f1 0x18e4335869b0ca2) (w 0xac07c812d06c6 0x112407788a081f3 0x1b4c36588b50d5e 0x184c2e6826109b6))))) (q (q (q (q (w 0x180c30285890b72 0x1b34206841f102a 0xac12082c301f2 0x1a6c44e812881df) (w 0x199c09440f98cd6 0x173407c841f0d2e 0x20542fe86050eda 0xb8416d829f10e6)) (q (w 0x173409440f985be 0x20542fe86050eda 0xa7c44c86770d4e 0x109416f82e105b6) (w 0x3bc14c82970056 0xd0e45a86ba841b 0xb6c14f88b10251 0x17f43b682df05c2))) (q (q (w 0x103440a86050b9a 0x109410686530686 0x3bc14b802b01f2 0x2274439834681f3) (w 0x3e41b1871d0686 0x3bc0158299052e 0x1a0c14d812881f3 0x836366841f0cae)) (q (w 0x1abc22480f31141 0x1b2c10686d3116a 0x18142dc876d0b9a 0xb8416f86030bfa) (w 0x107c1b1881505b6 0x3bc07c86cd081a 0x2372077c02b053e 0x1c5c0b786d5111e)))) (q (q (q (w 0xae01580ef0daa 0x1a2400880130b9d 0x3ce1b883ae81df 0xa8c1c288a30995) (w 0x14fc1f883ef0222 0x34a07cc6030bfa 0xb8416f81119006 0x13bc162842509f2)) (q (w 0x1b94343865b0c4e 0xb8416f80de82df 0x10943e484f909ea 0x196c313816f0822) (w 0x5be37285270d0e 0x1a1c32d86271179 0xb8446a8542841b 0x122a151c4f905be))) (q (q (w 0xf7c068828903e6 0x115c18a8231046e 0x59c14481f2862b 0x4f43e8843f00f2) (w 0xc5424581fb05b2 0x5b437086e308ae 0xb6c1be87990712 0x1b9c27a849309f2)) (q (w 0xb7c151840b0a86 0x13e441486d705c2 0x16d42e684250f92 0x136c2f585f50c26) (w 0x189c362816f053a 0x1b9c36e86870cb6 0x5be01586e5053e 0x184c18ac4d70dc9))))))) (q (q (q (q (q (q (w 0xac0b783438c1e 0xd1e45b84e482df 0xd12211c2471185 0x5ba1c0c3810712) (w 0x1cca0b7c02b068e 0x442271c2e105be 0x1b94343865b0c4e 0x136429482a28223)) (q (w 0x13bc1628111053a 0x1034343865b0c4e 0x13e416f82e10dca 0x4a2088c6df083e) (w 0x13e416d86870cb6 0x181430985cd0fce 0xb8416f81110c06 0x107c206829f09f2))) (q (q (w 0x1b9439e86e50dbe 0x1b9c0b783470d8a 0x161c3fd402b8056 0xb043ef41118bda) (w 0xd1434941298482 0x44445c416f8662 0xb0605e82628223 0x101a1a2c03b0701)) (q (w 0x116c269434782c6 0x1d2a273c25309cb 0x954269452785ba 0x1cf438a45298786) (w 0x15962fb879a8a5b 0x136409682c310ed 0x70427c858f0856 0x195c311868307d6)))) (q (q (q (w 0x1b34206880c825b 0x4b63ba831f025a 0xa6c14781ff09f1 0x4b439e8299084a) (w 0x159444c88dc825b 0x191406f41c18da6 0xb8427a86a70cee 0x104421284f905be)) (q (w 0x1b4c0e0828b052e 0x4bc38540df825a 0xb7c17086770482 0x18142c485cd09f2) (w 0xb0c06f88150c06 0x1b4c0e08297084a 0x1e042b940df825a 0x1b4c0e080df0c1a))) (q (q (w 0x23ac153412f825a 0x1e042a4887f025e 0x37c307860d0b12 0x70414b82c30482) (w 0x3e206fc12d0da6 0xd1c20040f9876a 0x4be1a5832a825b 0x70614b81290e8d)) (q (w 0x16620ffc3e70c01 0xe04477431f876a 0x180c478858b0b5e 0xe040e084e2868f) (w 0xec1a385890b5a 0x1904351860b0e12 0xfac27a84f9052e 0x19cc06f802b0a26))))) (q (q (q (q (w 0x70606f802b0a26 0xb8416f88b111b1 0x1d6c3b388e10326 0x18442c485490b9a) (w 0x1dcc0e0860f0c1a 0xfac1618241052e 0x172c41488588327 0xf6a0e0c6a30c82)) (q (w 0xf4406883230ec6 0x65c13280b7020a 0x7042e985890b72 0x9040ff80330e12) (w 0xb7c17083bf0586 0x144c35f83e509f2 0x15da0e0c5130ce6 0x102c12086bf07ca))) (q (q (w 0x18342c48781102a 0xefc0c981c10c1e 0x37c01585130586 0x70620688148327) (w 0x17f43b680f909e9 0xd8c40a82e105be 0x1904351871b081a 0x37c0c985130ce6)) (q (w 0xf6207cc4250056 0x1cc440a4193876e 0xac07c8864868f 0x144c36840f981be) (w 0x37e07c80df0056 0x64a07cc8ed0a41 0xb0c46f41938666 0x138e2bd88148703)))) (q (q (q (w 0xe0439585130e51 0x202c22545218daa 0xac06f85208acb 0x15ce1b9832a8a43) (w 0x6841ef80f10391 0xe24370845708ce 0x22fc29b84930f32 0x17cc29582df08e6)) (q (w 0x184c41485eb0b6a 0x13642fa85cd0cb6 0x212a29bc6270d0e 0x6ec32c88cd04aa) (w 0x1b8422b84670372 0x124c344862906fa 0x8ac0bd457788e6 0x14c42bf856f007a))) (q (q (w 0x196c2bb883f0a8a 0x1b5c16f82e10d0e 0x14dc35886db05ba 0x1b9426c85f30a56) (w 0x20a406945318db6 0x135c2fa86130b9a 0x196c3138531053a 0xb7c17086e50d0e)) (q (w 0xc542f5876d09ea 0xd1410643158d8a 0x13d42f985af05c2 0x184c41485eb0eda) (w 0x173441480d309ae 0x17ac2fa86130eda 0x189c362831509ae 0xb8437286870cb6)))))) (q (q (q (q (q (w 0x13e2106c42505be 0x1454212820d0686 0x83629086e70056 0x1b8a16fc8290fb5) (w 0xb1427743158a42 0x144c18a43438822 0x1192015c02b041a 0x8aa106c331090a)) (q (w 0x72c0e3c1c7040a 0xc561c9832c8397 0xf52297c51d0a5d 0x119a298c0250052) (w 0x4c01a4537892e 0x2e412282608aef 0x16160da81d68aff 0x162e1db833307b9))) (q (q (w 0x163613c820f04f5 0x16622cbc4590bb5 0x23222cdc4550486 0x131c12f45b188ae) (w 0xadc0fd82bc8bef 0x181e06482688c03 0x8c0b980e50201 0xe54203464d804a)) (q (w 0x195e40986368ca7 0x584204465b89a2 0x129c252836f00fe 0x14c3a987970a0a) (w 0x11c400b466789a2 0x18b2349c00f001a 0x92c12885cf0b2a 0xe641c98409024a)))) (q (q (q (w 0x684198832d00f6 0x3c006846708ca 0x165626884cf009e 0x165432184970bb5) (w 0x1714349800f001a 0xf84006800f07ca 0x105c2688419108a 0x165632d804f00a6)) (q (w 0x199a321c2ef1059 0x109432580170a1a 0x3420b85950836 0x196c027800f00a6) (w 0x196e25485028b2b 0x199e22984550a2d 0x1b6e25384a500fd 0x13bc32bc40b0cad))) (q (q (w 0x76a385c4d10f02 0x1c2c3df470d8472 0x16542f3865d057e 0x1c32385c00f001a) (w 0x96a386c023004e 0x1c2c3c282ef05ea 0x70c0d2873284b7 0x170c0cb88d510a6)) (q (w 0x3418882290472 0x102c30d8615001e 0xac440f84f68e63 0x176c3a3873105b6) (w 0x16fc128862d051e 0x13bc40a82bf058e 0x1e04295876d0b9a 0x17b42f985eb0bea))))) (q (q (q (q (w 0x102c12d864b09ae 0x1c2c2e785f107a6 0x186c01480250032 0x16542f384d1099e) (w 0x150a12dc00f001a 0x144412d42b18296 0x1c2e268865684b7 0x1122398c1ef0915)) (q (w 0x13cc10988290562 0xac630d86150032 0x1d1646a84f509f2 0x1d2e171887b09ed) (w 0x1d4e3a3874f8e66 0x173c316828f10fe 0x185400c824b04a2 0x16542f3823d0c36))) (q (q (w 0x23543a0800f001a 0x17b43c087450856 0x17ac3b685f50b9a 0x96c325870b0c26) (w 0xb0c32e8628847b 0x13bc15f823d0c62 0x135c38585ed0f02 0x3c00685950bce)) (q (w 0x8f6007800d002e 0x89e0d9822d044d 0x214212dc2ad03e5 0x86411d459585c2) (w 0x197616582b48433 0x1c2e25a84b300fd 0x19f23a2c511002d 0x127c00b467d847a)))) (q (q (q (w 0xb223b1c00f001a 0x18a2164c5230b3a 0x1d0413d459d8cfa 0x343a285008ecf) (w 0xefc4094773801e 0x1dd62f8840b0cd2 0x1dca3cdc0dd07b5 0x1d8c28147738ec6)) (q (w 0x1d16006800f0e8a 0x176a3d8c7fd056d 0x340078395091a 0xbdc17c81f300fe) (w 0x1d8c3b9874505de 0x17c23a2c051001e 0x3c0068657077e 0x173c1b185bd0c12))) (q (q (w 0xb74007800d0cfa 0x1d1432586310c5a 0x4140b980ea86c7 0xb6c08582b68c13) (w 0x195e20f84f907e2 0x1d4a3b1c3bf07a5 0x173443f885311aa 0x17d43c0876d0e82)) (q (w 0x6426d85ed0bd6 0xa3c11f861b0c2a 0x1d4e3a2864b0c5a 0x11a613d81a108d1) (w 0x1dce007800d0ee9 0x1dd626d87f907b9 0x35617280d504f1 0x44a3a9c7730ea5))))))))) (q (q (q (q (q (q (q (q (w 0x55c27c4773812e 0x9b23efc2e504f2 0x1d4c31487e78596 0xd8c11e8025004e) (w 0x1c3623f870c8c53 0x105a3a9c5130f11 0x14c1e88531077e 0x105e0278029004a)) (q (w 0x3c006870d002d 0x2640d187348a63 0x163422083db0b16 0x16e407b80d504f6) (w 0x642ad85930b5a 0x109406b861b0c2a 0xac43f545ad8076 0x172c30788d50f46))) (q (q (w 0x102c29885c30b5a 0xa341f08633047e 0x173c20b83e50b8a 0x3c00680270a96) (w 0x13bc15f86568563 0x16e43c0854d0c1e 0xf6c2de86690b6e 0xac440983b3077e)) (q (w 0xf942e280d7084a 0x192c11e85f1082e 0x18a4323862d0e8a 0xac6007800d06c6) (w 0x13a21b1c41d0fed 0x114c28f45ad88f2 0x10c419a83d88c53 0x18b60d9846c8863)))) (q (q (q (w 0x142a32bc5110fb9 0x12e4282466985fe 0x53427c44b98a16 0x1e8c325414d8296) (w 0xac4386c2db05ea 0x1d1623c85848e6b 0x140c18b86db0431 0x143c02884eb01fe)) (q (w 0x193411e82f50506 0xf9420b42198562 0xa5c2988624882f 0x19f42e784170b8a) (w 0x1cd220bc00f001a 0xac411e88570e7a 0x19f42e782990c4a 0x342f884170bce))) (q (q (w 0x10741ed4417801e 0x105c26f4531876a 0x1b6e33a85048b8b 0x117a39ac42d07b5) (w 0x5a192c32508a6 0x213a3c4c00f001a 0x119c0d081c30452 0x18fc24b84570b62)) (q (w 0x137c2f9852b032e 0x8a62ce8789082e 0x9c11485850c49 0x1e22114c2b10046) (w 0x8a611486470ebe 0xa0414282f301d1 0x18fe158823d001a 0xa0a349c6930451))))) (q (q (q (q (w 0xac411e870d8e1a 0x105c26f85eb0eda 0x3c00686930bce 0x1cd61da87348f13) (w 0x194418781d10c49 0x144027863105b2 0x3433e85cf082e 0x1184285404f801e)) (q (w 0x1f4420587b080a3 0x14432587350b7a 0x9fc0af815b009e 0x1e2406880e90cea) (w 0x1e04158823d0c7e 0x17ac2da85ed0b0e 0x179c20b822909be 0x13e007800d0d26))) (q (q (w 0x145c2a881950581 0xb7c29184c90772 0x64212887f07b6 0x3b420b861b0c2a) (w 0xbd402841d18b16 0x6ec03f40518562 0x16f402882b1086a 0x192c17a82810a62)) (q (w 0x184c319823d03a2 0x16d42f685870f02 0x105c11484df0bd6 0x1a4c2f3867d0b9e) (w 0xac4326800f001a 0x344386404f809e 0x1db4158823d009e 0x1a4c2f384df0bd6)))) (q (q (q (w 0x18dc20b800f001a 0x8c0138584809f 0x19442ce40518562 0x105c26d85ed0b0e) (w 0x1d4c1f0863683a3 0x744160c6470453 0x81c27b41d1809e 0x14f42c1822b0412)) (q (w 0x640cb887f0386 0x1f9a00cc52b0c36 0x9611e8025004e 0x1db401280190b9d) (w 0x17142f685eb0f02 0xa040d082290bce 0x340e885bf05d2 0x105c158823d001e))) (q (q (w 0x17141604019809e 0x170c00c85f3009e 0x3400b800f001a 0x11ec0284019801e) (w 0x215a00cc04f0032 0xac400c864b05ea 0x86436d4025847a 0xac417a8283001a)) (q (w 0x9e23b850f047a 0x1fc21a85310b79 0x1184285805182ce 0xa0c06882810376) (w 0x17142f585b5047a 0x13c01280270bce 0x192c17a800f001a 0x14203fc2b10032)))))) (q (q (q (q (q (w 0x146068800f001a 0x118c25983b106b1 0x14c0dd80510a16 0x144415880290046) (w 0x1c2a011c2b105ea 0x8c281850502ce 0x17142f585b500fe 0xa0401280270bce)) (q (w 0x6432582f50506 0x8f4007800d009e 0x13c4015400d8562 0x660af80e8801f) (w 0x8e22b84ad0e61 0x13aa012c3470eb5 0xbd4143402788fe 0x65412182628053))) (q (q (w 0x146174885a809f 0x14e1ee838707b5 0x1fe1558181034d 0x74622b84a908dd) (w 0x866147823f0eed 0x17ac114c76d0f65 0x7e40f9423d89ae 0x96e0fd825a8563)) (q (w 0x13d2160c37306d9 0x3402d4347885a 0xe1e006865880b7 0xda01cc00d0071) (w 0x3403b4037801a 0xd6006803480ef 0x19e2039c00d00e5 0x3403a43dd801a)))) (q (q (q (w 0x105e00688cc80eb 0x1f42006c00d0aed 0x17a2230c3bf0ca6 0x15de34680130022) (w 0x211a2c2c50f0f0d 0xbe4282458b896a 0xe8c09885428b3b 0x1f6a1d1c4470892)) (q (w 0x16f616182e70b3e 0x18421ddc3bb0779 0x11742cc43bd8a76 0xf641c483368b7f) (w 0x16a19bc42509ea 0x123a168c2d105a6 0x132432a42d383e2 0x173e11c84bc8b8b))) (q (q (w 0x131e22f84c704c5 0x151230ac0c9079d 0x1464340461b82aa 0xa643424625820e) (w 0x16940dc80ef03b2 0x42405380eb0192 0x1c428c8681020e 0x234045806f00da)) (q (w 0x12fc3524519811e 0x17ac3b684f50926 0xd7c197851909b6 0x244047808b009a) (w 0x11cc3524091884a 0xa643fd40918122 0x169630b86988a33 0x17ac2da83db0766))))) (q (q (q (q (w 0x134024842509ae 0x22c31246178122 0x6842354625811a 0x124c19684648c63) (w 0x1db4038842509ea 0x34431284db0bd6 0x1692312c0910c2e 0x18942d2c4cd0092)) (q (w 0x1692312c091009a 0x1de2026c091009a 0x1de22d2c4f905b6 0x185c27c82db01a2) (w 0x135c2f5876d084a 0x36c13a852e8c67 0x98a13ac64f0c32 0xa640cb8095048a))) (q (q (w 0x6d42cd86850a3e 0x1a34319846f01de 0x1514198833304ea 0x1c421883d90e66) (w 0x204037806d0c32 0x124c0aa85870c9e 0x16d427c84f50426 0x17b402686950c2e)) (q (w 0x17ac3b684250122 0x2dc1e6404d89ae 0x117c14d8323009e 0x146c2ab8195013e) (w 0x20430c87330a8a 0x2dc28c40958c9e 0xc8c23a83cd0d0a 0x2541c183410d4a)))) (q (q (q (w 0x1c4346863301de 0x5542c3806f00da 0x1a6427c84f50426 0x1a542f985af0b6a) (w 0x109404885ed0ba2 0x135c2f5876d0092 0x132426283b30c4a 0x1341eb83b70772)) (q (w 0x35c3ff40498c2e 0x344046808b0092 0x22ac3bd40498c2e 0x48c203404d876a) (w 0x25622b86a08123 0xaea024c0490d51 0x1d4422f42758246 0x1f8c269433389ae))) (q (q (w 0xe0e1e1874c8683 0xede2da876d0f15 0xf6a1c5c38b0f8d 0x4920aac4f902aa) (w 0x32434443cd802a 0x67a130c0b704c2 0xf5e0ed81d90306 0x207228cc1830339)) (q (w 0xa0228dc6a508e2 0xa2c2ea452f8492 0x12628d80488aaf 0xc3a2eac51b0fb1) (w 0x23c04686178f5e 0xafc2ea85eb0eda 0xd02312c78109de 0x103434e83bf012a))))))) (q (q (q (q (q (q (w 0x1b403780710c4a 0x146c35487bf0d32 0xc3c40c8100812b 0x86413182bf016e) (w 0x8fc047808d0116 0x40415f82608683 0x9ec16d80d1061e 0x1a140e981a104ee)) (q (w 0x8fc1a08191032e 0x1aa4047808d0116 0x1b404a80ef0a36 0x17b42c3807100de) (w 0x9862ea85eb0e82 0x98c0bc813301f1 0x18640c8819f04be 0x1b4077864f0096))) (q (q (w 0x1f8207cc07100de 0x65c348825f05d2 0x3e42fd86850a42 0x3bc278808f011a) (w 0x1c4037806d012a 0x17ac2da85ed0b0e 0x186a046c4250baa 0xedc1ed851f0426)) (q (w 0x91412187a309ea 0x193c04086190992 0x3e621285b50eda 0x3b4130808d0d19) (w 0xf8c34a819301f2 0x17ac02484250b6a 0x1b404a80ef0baa 0xb7a046c07100de)))) (q (q (q (w 0x175430980810c32 0x64c32786190a2e 0x17ac2da83e30d2a 0x98602484250baa) (w 0x17ec1428187033d 0x239c05280d1036a 0x16d402583b911da 0x5e40cf85fa814b)) (q (w 0x1a3434280a504c2 0x3e4046828f0532 0xf8c34a84250326 0x146c354804b0092) (w 0x1bc036809501de 0x17542f585b500e2 0x3543a740498d32 0xa6c3278081047e))) (q (q (w 0x12c028868c8097 0x1db404086190e8e 0x1e0443f85eb0e82 0x12434085d50bda) (w 0x1bc036809501de 0x12e28d86a900e2 0x14f42d1889505cd 0x10a42c784f50712)) (q (w 0x21fc025806700d2 0x1e0404086190d22 0x17ac2da876d0bda 0x3bc02486810baa) (w 0x1c4037806d012a 0x1f3c23a86a48097 0x10a43e4868d00d3 0x1a2046c08f0116))))) (q (q (q (q (w 0x1fa034c08f0116 0x15142b0856f029e 0x226c20f887b0e66 0xb743e4873704f2) (w 0x193c04080690d1a 0x9040df87410a92 0x3bc14d81290b2a 0x1c4037806d012a)) (q (w 0x12434085ed0b0e 0x17ac3b6804b011a 0x12e28d86a90baa 0x98c2cc80b90c51) (w 0x166c0cb85870c9e 0x21fc02586850a72 0xa6c2ea85ed0f02 0x25407780490d02))) (q (q (w 0x1aa4038806f00da 0x1a630c80810a36 0xc9435288390d29 0x14e403482450a3e) (w 0x20430c887f0b36 0x17b43c085d10c9e 0x12c34281970baa 0x1bc036809501de)) (q (w 0x71c448406980e2 0x16a42c183270076 0xc7405d80470a7a 0x1314264833304c6) (w 0x12c342819700d2 0x186402486810536 0x3bc28d86a90102 0x1c4037806d012a)))) (q (q (q (w 0x17cc29585ed0b0e 0x92442b40498baa 0x1a617a82808097 0x12635280490d59) (w 0x140a036c23f04f5 0x1fe4298406f85de 0x6140ce407189ae 0x20628788b480ff)) (q (w 0x134a045c0c904d5 0x1d843d1408d878a 0x1034223408f87be 0x91c13d4095883e) (w 0x2ee0098416814b 0xe1a06ac0490441 0x3be02480110026 0x3ba00cc0af0031))) (q (q (w 0x115c2cb40f98f82 0x53e0c282b08253 0x236a0bcc18f04b5 0x116c16941858436) (w 0x63e22c81b6830f 0x151a0dbc39d1115 0x13c406f41c7810a 0x88616385bc81bf)) (q (w 0x3a06fc25d01bd 0x12405d400f837e 0x762111c2230177 0xfc0ed425b807e) (w 0x9de0b2875484c3 0xd6c1ae8377065d 0xac6258884684f7 0xa02169c1670445)))))) (q (q (q (q (q (w 0xdc41d8431d8362 0x440064341871a 0x15420c400d8092 0x105e0cb86c88763) (w 0x1b5a1b7c37506dd 0x1f5a28dc6d9048e 0x13d41f78213070a 0x14863b6853f09f2)) (q (w 0x44a2a3c1af03ad 0xac36c40a18142 0x165e07080728ac3 0x9f616e824704f9) (w 0x2d2079c38d01e5 0x54c3b9438d82ca 0x1b5a2cdc3f507de 0x120412d45a9852a))) (q (q (w 0x16f625a850a84b7 0x9a1b6c39306d9 0x8740f940278a26 0x1756244848d08b6) (w 0x123c244821f03e5 0x186620984068bf7 0x16ac3b685b5066d 0x131428e84530bd6)) (q (w 0x67a19bc33309ae 0x54197851d80b2 0x16460b485908b57 0xa14235827708cd) (w 0x12416842778092 0x186e02488e885a3 0x12420a841300b5 0x4c01c846c8c4b)))) (q (q (q (w 0x18a602480bb0022 0x1284319c33908d9 0x12402d463788e6 0x18fe024875480b7) (w 0x1d62020c0490081 0x12400846478092 0x4e02480128023 0x12624d849d0021)) (q (w 0x192e27b858f0fad 0xb3616782cd00b5 0x4a167c4b50a05 0x7b4009464d85ee) (w 0x119c460846a83db 0x1cbc32387a68c9f 0xa414080e5099e 0x20d2014c1b505ea))) (q (q (w 0xda402d44838906 0xefc3e884010236 0xb5c16a805a8c8f 0x194e0da828485af) (w 0x9ba32ac2f90a05 0x12d40064659833a 0xe3c19646758966 0x119c0dd80f88cf3)) (q (w 0x137c3c880f68cfb 0xd207bc29d0076 0x1444283468188b2 0x128c0064685893e) (w 0x12ac00646898942 0x34142468d895a 0xbcc06a824905e2 0x1a4e00885e48d23))))) (q (q (q (q (w 0xada34ac27710ad 0x1734226469985d2 0x4a350c16d0bea 0x116423784a10946) (w 0x18ce25986328d4b 0x44a0e9c22d03a5 0x144428146a98abe 0x1b6e3ea83588d5b)) (q (w 0x151a385c19b04dd 0x127400645478332 0x2214203470d8936 0x762397c3bf08c2) (w 0x1a4a398c23908ea 0x16416c46938026 0x57c15e42d980ae 0x61c388474d82ca))) (q (q (w 0x1164269474f8faa 0xefc3a9c2570ea3 0x1e8c38b474f8e9e 0x1c5426b85eb0eda) (w 0x1d6621287288eab 0x13e23b9c4730085 0x135c391452d8a5a 0x1e1e21a84048eef)) (q (w 0x4943c382db0ea9 0x1f5400a832f00ae 0x10c23b874f00f6 0x1e2616b82668eab) (w 0xf3a3c5c2410f59 0x494230479186ae 0x1d5400a832b00ae 0x4923d3c07b0e9e)))) (q (q (q (w 0x37c37d47ad8276 0x11843d683ce8f63 0xd5c03d83bf002a 0x1d3e3a787550f4e) (w 0x1d560b481610809 0x494202864d087d 0x1f543aa8057002a 0x122a326c74f065e)) (q (w 0x4a10ec225043a 0x101409087a785d6 0x1f040b487a68f83 0x1936326874f0faa) (w 0x15c3e0c7910655 0x1cbc09287ad0f8f 0x1e432683bf002a 0x1f5c22d821c8faf))) (q (q (w 0x5a40b087d08faf 0x1f643eb80128fb3 0x1e9a3ebc74f0c9a 0x1f5c3a7864d0fb2) (w 0x1d3e1e180748c9b 0x10fa3d6c0a90f59 0xbdc03c87d780fa 0x1f54326874f0802)) (q (w 0x1f7617b843e8e9f 0x1f8620d852d0e49 0x19860088661065d 0x1e1e3c380110be1) (w 0x10043f1c3c300ed 0x19843c347e7886a 0xf723c3c7d50fce 0x1f5420384050786)))))))) (q (q (q (q (q (q (q (w 0x100423b87e08ff3 0x1fe402186610fc6 0x1f543aa82db0f0e 0xbac3a7c64d0e9e) (w 0x1fe600885da8f0f 0x1f9e3ea87550fce 0xb6c3f083830bb5 0x11dc02147e18fce)) (q (w 0x1fee00880168fcf 0x1d3c32687e70fc1 0xdcc3e0474f8f0e 0x5843d683bf0802) (w 0x1f063a787878e5e 0xbdc00887c70249 0x5843d687c1086a 0x1f063a783bf0e5e))) (q (q (w 0x1dda3e3c02b0df5 0x1c9427c860f0c26 0xb6c3c3841b08e2 0x1b623bbc7c10e9e) (w 0x9241354417882e 0x1dde3bb87208f0f 0xf723e0c0771109 0x48c3e0840105de)) (q (w 0x1d3c1df87770e5e 0x1da4317474f8c9a 0x6e00d861e8ed3 0x1b4a3bbc2d704d9) (w 0x3e37f872b001e 0x24225bc4b701dd 0x441ca80918786 0x179c3dd85e48fc3)))) (q (q (q (w 0x8940f185d48ffb 0x133402c85fa83c7 0x1f543308407065e 0x175602c85d48cc3) (w 0x1f8c200839d065e 0x1f543aa81e30cc2 0x1eb43ee87d08eab 0x78c2b98357079e)) (q (w 0x1d543ec83bf00fa 0x1e423eec64d0e9e 0x100420185730f5a 0x175419547e3877e) (w 0xe40e845d58ae6 0x1cec00880d50fff 0x1d543ec87dd077e 0x186a405c64d0e9e))) (q (q (w 0x202c1ee480d8f76 0x1e442ea480b8c9a 0x44230839d0f5a 0x1f641df87e31016) (w 0x1f74326874f0eaa 0x1334159848e88c3 0x101a2eac401080a 0x122424684cd0566)) (q (w 0x10c23b87fc8eab 0x17543aa84ff0836 0x193416d87d50122 0x11822eac4610e9e) (w 0x1e7c30d475585de 0x1dc16d849308ee 0x122a30dc5e500ea 0x1d5430d879188ae))))) (q (q (q (q (w 0x191c20081e90ae6 0x11843a7864d0706 0x186e2ea87d9077e 0x123a323c2eb08c1) (w 0x15cc20382b308ae 0x106c40642b3877e 0xacc23b85e500ee 0x1f843a7864d05b6)) (q (w 0x1f64230861b0c8e 0x9b2159c7550baa 0xcec159426d85a2 0x584442840888c3) (w 0x95403b45d580f6 0x4c3fc461b84a6 0xcac23987208c8f 0x11ba326c2b306f6))) (q (q (w 0xdec195474f836a 0x1e7e16b82688eab 0x231a3ecc4770655 0x126419786250a22) (w 0x19343aa835506f6 0x233c3fd47dd8566 0x4c3fd47e1873e 0xbe417b87e1095e)) (q (w 0xd541bd812f0fba 0x19343aa833b0c4a 0x95405a47dd8566 0x139c0b2816100e6) (w 0x1ff6124861c8fc3 0xe7e1cf80d510f1 0x79c009845b0bdd 0x5c44080108bdf)))) (q (q (q (w 0xe7c112880b8bde 0x115c10e42258fc2 0xac37e439f8602 0x10f623d843d0fc3) (w 0x198c20b83370e01 0x11ec007802b0c5e 0x1cc04980b5049e 0xe7c0b28161087a)) (q (w 0x89423b83bf067a 0xf2431287dd08e6 0x1d541aa833b077e 0xacc1bd812f0646) (w 0x13fc463400f8c9a 0x105c19940b589fa 0x114430e802b0dfe 0x10fc18081b70c36))) (q (q (w 0x17bc23e8481016a 0x10d43fd40b582d2 0x220421f412f82d2 0xcac1aa80b5025e) (w 0x17bc1e4837b0646 0x78c0b4833b0c4a 0x1934159800f07f2 0x2d61248788801f)) (q (w 0x1c02097c0d70d69 0x92c13641b78056 0xdec239832a83c7 0x1752136c2b3044b) (w 0x202c390433382d2 0x189417682eb04da 0x3e00782b308c2 0x123a136c4810655)))))) (q (q (q (q (q (w 0x4409242b383d2 0x10d421b8646824b 0xd5611884c0866f 0x12e419b84a70d59) (w 0xdec200439f801e 0x182221ec5730656 0x10f2230c1090c42 0x18843e3447d88e6)) (q (w 0x15c30c886b08ea 0x11cc2b9832b0086 0x1eb21cfc47d073e 0x134414044b982c6) (w 0x13fe1df877289fb 0x210428d439f873e 0x175646780728a37 0xe7c24c800f0d59))) (q (q (w 0x15cc24b85e28bdf 0x100425c84068c13 0x188621287948c37 0x45c08f85d500b5) (w 0x17563eb81f2822f 0x1004244848d08b6 0x18be19787d500b2 0xf3c30d836b087d)) (q (w 0xd5c2f7862f0fc6 0x15da317c39f0c12 0x106c3ca8293050e 0x170c2f386610fc6) (w 0x88c38680130d26 0x124c24e80490936 0x17bc1cf800f0c5e 0x170e16182a88aef)))) (q (q (q (w 0x5402485d50919 0xdcc21e840710d6 0x9b4240805700b2 0x1262f7839f0aee) (w 0x12409684730ae5 0x1c84024c4ff044a 0x9b61cb8884844b 0x99a1cfc24d0ea1)) (q (w 0x6cc23744ff8336 0xefc3894577896a 0x4b40f685fa8bab 0xcbc3ea8059091e) (w 0x17be22b88810676 0x744245821b01dd 0x220432d843709f6 0x19b400b44fb88ae))) (q (q (w 0xe7e22b87e1073e 0x17bc1cf84fb10c5 0x12400784850696 0x58c092439f844a) (w 0x122430c8057095a 0x17bc2b9832b087a 0x13ee23d888108ae 0xe7a2f7c17510cd)) (q (w 0x1aca1cfc22509f6 0x123a27dc28f0536 0x13d2317c489043e 0x135c2f5876d0eb2) (w 0x1bcc16e852c8c9b 0x1c5c32686ff084a 0x124c1df84a909fa 0x122424785fb0316))))) (q (q (q (q (w 0xefc19787d500b2 0x3c112839f099a 0x29c01a40498092 0x3bc0c78386814f) (w 0x9b421a8506844b 0x4f409c439f910a 0xaa410582a68273 0x13f60a881148417)) (q (w 0xd2296c4250e55 0x37c371464d815e 0x39400646618dfa 0x101c09680b281cb) (w 0x62430e40b389a2 0x626124878709a6 0xa02331c7e70091 0x186c1e746938376))) (q (q (w 0x1d4430e461b877e 0x11e41df861b078e 0xcac02b837b0166 0x5da059c4770ae6) (w 0xc44189823b00f2 0xb6430d84e107ca 0x15c02c837b0166 0x11c423c85730656)) (q (w 0x124007866308ee 0x92c16586068093 0x8ee0f882bc8167 0xefc02184730ba9) (w 0xe641ce846e8087 0x48c3a9801685b3 0x10c02487130e5e 0x2443a985da878f)))) (q (q (q (w 0x1241e384730ae6 0x96426940918086 0x12422b8043002e 0x11cc30440438122) (w 0x4c09082bc878f 0xf1c021825703e2 0x3c04888810046 0xa1c2f440438092)) (q (w 0x24601a8037051e 0xd56253851106a9 0x122a11dc2570475 0x179c2f2889f0f72) (w 0xab612c8251055a 0x8ea1e3c25710bd 0xb621ffc18707fe 0x175c16f44e1837a))) (q (q (w 0xb4415a45d5892a 0x179e2bb848485a3 0x17a636e81970d95 0xcea304c2930dd5) (w 0xfec15e81e90c4a 0x7a431285f08c37 0x186c2678259091e 0x3c02483f907fe)) (q (w 0xcdc1ee43f98086 0x79415e433780ea 0x96419b43ff84ae 0xfec31283ff0c02) (w 0x1241fc837b065e 0x1f6219bc043001e 0x921fcc04306f6 0x1b8c35f8197052e))))))) (q (q (q (q (q (q (w 0x1792012c6d10dfa 0xae412c82ad084a 0x123c1fe83ff0c02 0x9643e042ad8c4a) (w 0xae620483ff0c02 0x78c12581f905a1 0xb4619d804283c7 0x11f2156c1e90559)) (q (w 0xfee16883bf066e 0x5a159c2b30e41 0x48c1fd82b308b2 0xcdc02186250812) (w 0xab2159c2d1077e 0x180415c847b099e 0x78c15983fd0ae6 0xb441df83c90c4a))) (q (q (w 0x10c1bd8337001e 0x48432341e38092 0xcec1df82ad8812 0x12cc2de80430092) (w 0x78c431850b04da 0x3e1fc800f066e 0x1ca021c0590761 0xdd420c40498786)) (q (w 0xadc2048625028a 0x78e09183830c02 0x4a13ac25904e9 0x1302159c2fd05f6) (w 0x94434c42b98752 0x1ba217dc2cd05a3 0x1ac217ec6c90526 0xa9219bc299053a)))) (q (q (q (w 0x1baa19dc2c30482 0x1cb21d4c6dd051e 0x38c01a43b1877e 0x1bf439b86f08793) (w 0xfee14e86bc87f3 0x1fa1fec6910505 0x7a402d407f83f2 0x81c10781c287ff)) (q (w 0xffa103c21109ee 0x83e15b82b50236 0x113a108c343117d 0x1fca1ffc089010a) (w 0x1d1c2d98733074a 0x9640f14047808e 0x11f622d888c874b 0x9640f1838d0021))) (q (q (w 0x83e166820e83c7 0x18521c6c2570575 0x50413444b387c6 0x6ac0e9413f827e) (w 0x6ae09180768283 0x74e36c829b0d69 0x1a0a2d9c1250fd9 0xa6432845e5832e)) (q (w 0x186e28888488c2b 0x194600880130be1 0x1222253c4a70a05 0x1eb43b1466386d6) (w 0xdd420446998fa2 0xe961e183a48d5b 0xc3a386c7e30d31 0x594083472d8466))))) (q (q (q (q (w 0xbd4285415d82ba 0x1cbe14586e48a17 0x11823a9c183006d 0x402230c0c907ca) (w 0x108c363475590da 0x4ec06644238daa 0x53c24740cd8152 0xee43f2462f8c5e)) (q (w 0x25e04b820a8773 0x1fc230cc3bf0c31 0x9042e1477388b2 0x78e09181e28b87) (w 0x11a1d1c8b10745 0x22c415140479162 0xbdc28684a68547 0x1e2612388ac894f))) (q (q (w 0x1e5627a849308f9 0x7d23d6c2510501 0x144c42146018c02 0x10241b784028f73) (w 0x139612b84e486df 0x6c611781b103b1 0x18f4337869f0a85 0xe9411d80728a87)) (q (w 0x1040ed47c18242 0xe0c0f5807483b7 0x119c1cd846a83d7 0xe5c1c984648737) (w 0x11ac11184648f8f 0x17c622c85f08447 0x12b432847d18706 0x4a3ebc32d044a)))) (q (q (q (w 0x1f5a3ecc47d095a 0xdc01c846b08ee 0xe943e087d90fbb 0x220438847d98e22) (w 0xe961d285f10fb2 0x1f6601b803908d5 0x119a3afc4710ebd 0x18fe11180d50c7e)) (q (w 0x1f5a3f1c3c30fb1 0x8740a181e300e6 0x102420183750832 0x1f5a0a1c477074a) (w 0x11dc0a181210246 0xf0c03987dc8287 0xbac31f84b70286 0x1e9a0a1c3a505da))) (q (q (w 0x50e1d2814305da 0x48c0f1c6ad1035 0x133422b85f10fa2 0xe4c3b941438286) (w 0x12ac3ab421d872e 0x50c4408720896f 0x12de1b584b68287 0x10640fa814504e9)) (q (w 0x11c4176863e828b 0x102213ac143074a 0x1f8c13a87c70356 0xfa20d5c14308e2) (w 0xc0c27582bb0eaa 0x152c28984c3060e 0x62c33c803301d6 0x11940d781b90306)))))) (q (q (q (q (w 0x1ec250839b01f2 0x5412b87cd04ea 0x50c23883a50356 0x48c0f1838281f3) (w 0x1f41b281448287 0xe0c0a184090086 0x116422b85f10246 0x119a021c0f9099a)) (q (w 0xaf207cc21b043e 0xe7423241438c02 0x6f20a2c43f0732 0x8c23c82d9105e) (w 0x1c440a280230ca2 0x12dc00941458086 0x5163888023028a 0xf0c1ee84b7087d))) (q (q (w 0x5160218711028a 0x1c5c0d5c80f09e9 0x4b4244840b0926 0x164410782bf06d2) (w 0x8ec20d807304b2 0x5140b481210e22 0x1c4411d80490086 0x10c0a2812102d2)) (q (w 0x12622b87208087 0x63a021c75f0086 0x516009832d096a 0x190c16784350ca1) (w 0x63e021850f05de 0x190a0f1c49f0c51 0x10e021818f086e 0x1a520c7c4ad0921)))) (q (q (w 0x10dc2ce421f836a 0x11c40f142758a1e 0x4c2ed41e3894e 0x162c13a8646857b) (w 0x10d43d042cf8a1e 0x4c3ff82ce860f 0x162c18380110176 0x123213ac50f04ea)) (q (w 0x3c27442cf8ae6 0xf42183c3e50762 0x94c3a843838182 0xe960b9830e8733) (w 0x3ba1d8c83b0e41 0x1fe21eec435086e 0x10d421b81450c36 0x1458e42))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,23576820791352594322833412),(6,113261375897751),(7,15638159557),(8,113261375897747),(9,113261375938718),(11,16107454610),(12,10403119255),(13,153941828894725),(17,15772115119),(18,8855274923878597722204),(19,136905372663977),(20,1148545460610605209),(21,139650057699387),(25,13423149193),(26,10872873106),(27,11208507538),(28,13355991186),(30,145140366901257),(32,13423018121),(33,136903896236219),(35,7139640936789483661533974269837316),(36,1966307),(37,104465887043753),(38,572011034853228594),(39,1387139475112747028),(40,12550856873),(41,188021991923734),(45,13691617436),(52,140200014921894),(53,14942214005766452543494),(54,11437233557519181594646),(55,140754603065531),(56,8120918038),(57,10872938642),(58,11745378450),(59,13892862098),(63,11476992165),(64,140204444393625),(69,959366238378950809),(70,1017933376781697187),(71,572008834420686870),(72,7010492411421733101621),(74,193522570059856),(75,777516411858655131223399243795),(79,103373414390132628451999768),(80,10404224894390134603803),(82,11437247068867953737750),(83,10872873109),(89,117110539198617),(90,112162468438180),(93,113261375971486),(94,1243008891927830546),(102,116558635663509),(103,954862087519248530),(105,63477776521360892051488933028078600196),(106,113262516822174),(111,92367500042293),(114,927842140230459543),(116,86871620378770),(117,100066162565266),(119,1071980969953968286),(121,14027415752),(123,4464440851152175808532),(124,127558516859051),(129,7969952806079697199254),(136,4464364296557258154004),(139,8781708645408393388187),(146,7600896323567142273179),(148,1859730),(150,990912328639266975),(151,837753097467387927),(156,140750240325787),(159,99517749010589),(160,788222854529573000),(161,70729171052474814881349786),(162,1148546562806997192),(166,210015244001311),(167,102266259726501),(170,14094852773211955413023),(172,193520221020191),(174,972882533544042632),(183,12101964941685715771400),(184,1297054836638056472),(187,88521290514584),(188,103915862737067),(189,732949361370965355011336642568),(194,102266125508775),(195,129206173786275),(196,945856539209826452),(199,1058470170803429546),(201,188022797180995),(206,94569275629730),(207,98967590576290),(211,1324083581899038754),(212,1324087980348203042),(213,572017632124567612),(216,8892375579258613211272),(219,1144016572014461054),(222,819750800968704162),(224,208913316667445),(227,23575750731575332442406918),(229,11216953493094186385416),(232,140203504746662),(233,6862999526923884249145),(237,8560190066895072034968),(241,1148554810352058526),(245,8191345281054136459435),(246,1058459173606678686),(251,1071985919098495149),(255,16711753881),(259,115463336817676664395079716),(261,94911671369464737698168858),(262,74962256325243358967824455),(263,8670956115124821647538),(264,940872816129637608111512535044),(268,544968543952085028),(270,113813078073507),(271,1044959370646274217),(272,155998883061194113763866968068),(273,1044959372189941918),(274,8781668105864518811794),(275,1071961176664260777),(276,227057674444855),(277,20401496110),(285,1058450378587398298),(286,69827109019703),(301,8892235963821471350937),(304,8560194570494699405465),(310,131407344656581),(314,17114800347),(315,8560307168732660514982),(317,8560262144282467025032),(318,11437553315291882373142),(324,104465886896278),(337,7748752016769458184675315857539076),(342,579423041849166354041772925102),(344,140754603040943),(345,927846539149631651),(348,9445818464105263636656),(350,1053955574180593810),(352,119860593516741),(356,2250764014360134287364),(358,13691756731),(359,1071985917353828522),(360,103366643867802),(361,1076482920313839767),(363,13691756725),(364,124259780911270),(367,1891725155059761156),(381,112162736890010),(382,6863008542919232012345),(387,1121516718034165913),(394,13624737991),(398,855784546461147305),(399,229254751805490),(402,195717969240100),(403,178125716103234),(405,13691846853),(406,13826064583),(407,14228750533),(409,8634062630276407222431),(411,810731503931039785),(413,1414164371814653994),(416,16107839691),(417,25501851677),(418,945885326617211867331729629209),(419,210015244632155),(425,8892402619549820166320),(426,140203907481775),(433,1540281105843150873),(438,119860459299015),(439,8634076146023964197018),(447,1033125766064871964676),(448,66524413337641),(449,7969952822025031721107),(451,130857051635858),(453,188023938105423),(454,846779545692692634),(460,14094360739),(461,127558517121190),(463,77380661348776582005170366),(465,7139640941020760991237214151163908),(466,855787295105867929),(468,954863188641259577),(471,114912791199944),(472,17114677470),(475,227057674633295),(476,1751945887061426180),(477,14647124667723489001476),(478,3137883),(482,119860996235427),(483,1058450378654703779),(484,100616186830999),(486,837759151493054619),(491,8560099994902725992584),(494,9408911458562966511790),(508,14094393438491462590574),(509,1053925883809046569),(510,927842140700426390),(511,23623073809),(523,837768498012176421),(529,767599597861852779397077336086),(536,1540300897052647497),(540,17047478490),(542,999919527893991621),(544,180325209153544),(546,190221686366234),(560,75263491403740715653734536),(564,465557790238759098840406249436667837825046),(574,130857655820451),(577,136903493492905),(601,8117526774615043907737),(604,122608030015637),(611,107605761446326966176481300),(613,231453774987314),(624,68312536988428612933058722),(625,423388946467561504),(626,129206710657187),(627,129206710624419),(637,819738703185780789),(638,10404369016175146000402),(639,846776247694762153),(644,140203907596463),(645,140203706269879),(651,14351864145614343290884),(652,94569275646117),(653,102266796671027),(654,112712022794402),(655,14647012050793696116740),(656,8376949631491269743406035402620934),(657,220453960548356),(658,15089787958356128956422),(659,93696436758871651297673241),(660,124259512279187),(661,3481897),(662,139654620708959),(663,104465887043750),(664,22951976982),(666,14228611241),(667,1085496718383661222),(668,217705181478916),(669,3514715),(670,222652983803908),(671,3383643),(672,11585127268431583174682),(673,1053885196845432860),(674,14610172612439680614406),(675,1044934630695002248),(676,3416379),(677,12550840484),(678,3416411),(679,3252501),(681,27505239355246035083657239),(682,163830319898661),(683,107898658781172032686293012),(684,3318039),(685,3449113),(686,3514649),(687,3186971),(688,1144016572014460980),(690,1715923141249335328),(693,3318049),(695,3252519),(697,13624737989),(699,1148542163082404009),(700,12550856854),(701,209463274078240),(703,11363464596172608577555),(706,17114800297),(707,3416373),(708,3449141),(710,11437233557518980341782),(711,210015244378174),(713,3449143),(714,210015244214303),(715,89071113412759),(716,229254751731762),(717,7018411948854286449054533474811925),(718,140754602934431),(719,3187007),(720,193137688850243785514731831302),(722,14094136730561775919198),(723,3252549),(724,6715425557287482589209),(725,954871434978828435),(726,16711876777),(727,3481929),(728,132506923630790),(729,38884422113922013366774196199052525724),(730,3383639),(732,3449175),(733,188574767890526),(734,140202632265903),(735,229253677727781),(737,1414162722144469018),(738,11437355163505415086118),(742,3514721),(743,1153054011731804329),(744,3416421),(745,3449189),(746,126941306660101675878055940),(747,3187055),(752,3448953),(753,15973834954),(754,92362533806097),(755,631424382291846665559384572079),(756,116560313516069),(759,7969898756286897660052),(763,11363640238757300838436),(764,12080996517),(765,8670987639222433054882),(767,119860995547231),(771,959370086871089305),(772,954863184681312297),(773,16711852233),(777,3449209),(778,1387175209643450409),(779,1720478423561011327),(780,986405430141468826),(781,17114734767),(782,815249400364548244),(784,69827109437496),(786,121510733455532),(788,1071984268488851614),(790,1071984267951988905),(791,1058470170803519653),(792,127558517047335),(793,1148545462221480102),(795,132505044328614),(797,8781708649257959661787),(803,128656686301342),(805,115457101525440276088356870),(806,10872905879),(807,127558517063846),(808,116562058395806),(809,100617260703894),(810,140754603065503),(811,140203907727543),(812,6936791017816621072532),(813,140754603040958),(814,855786745685754026),(816,1080966177231274111),(817,1071985919098839247),(818,74962256325243360108675238),(819,1751954682080706564),(820,1148548761762881719),(822,124259109609619),(824,981884784526180375),(826,140203772854423),(828,14027391175),(830,8781695138457600843934),(832,15234949266),(834,140203907596478),(836,132507191459991),(838,131407411396759),(840,113262516953269),(841,104465887019183),(842,8560307164334278385830),(844,67103500542409780936261790),(846,981897980142665818),(848,207268747133008),(850,1085476372988846238),(852,14351828114618972332050),(877,70125519893996081396629640),(901,846776247359185044),(902,70428120337833205308014750),(918,855787294904623264),(919,9150395774467387613225),(920,132502493905032),(921,14462598659850004201478),(922,188025011920918),(923,1720444884026351671),(924,104466155479194),(925,9408897944465281007823),(926,3137657),(927,2809977),(928,3383607),(929,3088695),(930,1121496923871936648),(931,216055914037252),(932,15772303538),(933,115463853326510728799469615),(934,842270998262964375),(935,1071980969417171113),(937,11208532114),(940,17047617631),(941,1387141124581662756),(942,100617462005910),(943,2040049),(944,3137879),(945,990912328840544404),(946,4464364289959383040008),(947,15237262836703147900950),(948,1387210943570026501),(949,25502113852),(950,3383679),(951,4686017981958144327735),(952,66524144902149),(954,544980639586648086),(955,918833841732616340),(956,104465887043734),(957,210015244476478),(958,140200283381914),(959,27985141820),(960,3416445),(961,66526627987512),(962,140754603090110),(963,100617461989524),(964,4685914399168258334775),(965,1414164371814653978),(966,69827109044280),(967,945882304302586260768028016670),(968,15973834922),(969,3394471156330082484260),(970,14094370921041806483550),(971,1148554810352296158),(972,1720568580225490976),(973,1540282755110592543),(974,100617462030486),(975,112162334195860),(977,25636626494),(978,1148521271623344282),(980,11363446581224343371796),(981,140200014946454),(982,104466155495590),(983,25637150847),(984,1053944578661408821),(985,210015244214327),(986,193520221249568),(987,1085498366040080553),(988,16712081577),(989,69827109306430),(990,8523817022),(991,3407993),(992,8670969634170040967327),(993,140754602934455),(994,77380661380308926490812592),(995,127558517121227),(996,1720444882952609847),(997,1071984269831037091),(999,1044935730676441224),(1001,824258248819630228),(1002,14228742341),(1004,127558516752530),(1005,213307134967812),(1007,115463853326510728799469599),(1008,1144046259231162536),(1012,103366375415972),(1013,25636626542),(1015,127556637876387),(1018,1085495067505197167),(1019,1540282755110592537),(1022,824258248886730900),(1023,1148547108737138834),(1024,3137847),(1025,2891897),(1026,69827109437534),(1027,72241988714110318246510746),(1028,140754603065407),(1032,7969952806079697199240),(1034,208913383776309),(1035,1540282755714572313),(1040,140754603040990),(1041,140203907727582),(1042,959370086871089299),(1043,103911969751096),(1044,28186492957),(1045,140204444573918),(1047,124258908332215),(1048,103366375415956),(1049,11363464597822077575204),(1051,4095528490425101975556),(1053,17114734814),(1055,14351918195407746891782),(1057,140754200436905),(1061,100617260621977),(1062,1157529020365422758),(1063,1085495066968514736),(1065,210015244181535),(1066,544987236656414742),(1067,104465887019177),(1070,14631469139),(1072,8523817070),(1073,140203504943294),(1075,7969898756287098986644),(1076,7416352313939464470676),(1079,188029843783702),(1080,12818833529),(1081,14631469149),(1082,188030649090118),(1086,208913383727133),(1087,25501802525),(1088,15772377295),(1089,7969898756287098986646),(1090,128656686538949),(1091,14094393436288748077115),(1092,1085498367248244934),(1093,1071985919098872015),(1096,89464975092337560468619289),(1097,819747501359702073),(1098,1540282754305286169),(1099,117110136520861),(1101,11437260581316170539046),(1102,17047437407),(1103,819754099503210553),(1104,188022797328406),(1107,119858847801396),(1108,1217620232248425054212),(1111,1270046982970499095),(1112,23623090193),(1113,152284239626244),(1114,140754200207513),(1116,206716306628649),(1117,124807321936022),(1122,207264250822736),(1128,871538200808004690260741193732),(1129,106388940528320885041594372),(1130,1720568580225597519),(1139,188022796804115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458786 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec21f4c2f70b79 0x179c1114145828a 0x12a41ee8275065a 0x10d421b814508ae) (w 0x12a422b83dd0c36 0xbe40774223828a 0x115c33183e90763 0x88c1f4c4a910c6)) (q (w 0x47c1b74145828a 0x88e11a84be823f 0x1a1211ac0c904dd 0xe843fa436f85de) (w 0x129e17c86848833 0x85425f44ad8d32 0x15cc195848d06ee 0x12d627e82a8842b))) (q (q (w 0x10042018369022d 0x12de22c8074822f 0x6cc03a845908cd 0x12dc3e544c388f6) (w 0x13ae1278268896f 0x199227ec0110ffd 0x2ac03a84c3031a 0xefc1e587630e92)) (q (w 0x12a422b814504ea 0x115c25483dd0e42 0x16a4358418d8e42 0x115c31d427589f6) (w 0x13f2261c7210962 0x63426180bb0026 0xfa43908435086e 0xd2c25b418d8e42)))) (q (q (q (w 0x12a411283dd070e 0x51421b843508ae 0x1c82112c721031a 0x896112834b87d2) (w 0xf3c1a4835708c9 0x115c3a4863b0156 0x442588145077e 0x8940c68435086e)) (q (w 0x186c055c34b0e42 0x10dc21a82bd031b 0x89430d8010844b 0x8960558435086e) (w 0x2aa15ec0ab0a12 0x16ca1a4c22506de 0x208c055411f823e 0xd5e25680aa8697))) (q (q (w 0x1054209859d0b65 0x14441a584a506ae 0x2ac1df82bd0692 0x129415642bd844a) (w 0xefc1778507073e 0xab605585110a12 0x22141a4c3ab0975 0x1412136c51104da)) (q (w 0x8dc3e281250666 0x100420484150c4a 0x142428882ad04da 0x2ac23983bf057a) (w 0xac2092c225028a 0x12f2112c0ab0a22 0x894314426d846e 0x49424c8435086e))))) (q (q (q (q (w 0x8960a280ab08e6 0xefc39d81170c51 0x2ac23981250932 0x45e0c68225028a) (w 0x45c312851104d9 0x49424c814508e6 0x11ec31640ab8156 0x4960558710822f)) (q (w 0x51630d80ab0e25 0x2ac21a84370ca2 0x6361a086da8157 0x14a112c4270f35) (w 0x14e41f851701b6 0x1632136c4590c39 0x1f6c28f805301b6 0xa3c37142ad8a72))) (q (q (w 0x62c0de42b18de2 0x12a422b83b0857b 0x4940a280ab10c6 0x1412055c1251102) (w 0x454105412585fe 0x7de0fb84bc828b 0x52e0a5814904f1 0xd8a17fc1a108d9)) (q (w 0x133c3a74333876a 0x18bc228845e8697 0x2e413143578322 0x21a21b1c29b048a) (w 0x16a070c0e102e6 0x5d41bb82d70e16 0xfc433835d06b6 0x76406a830e86b7)))) (q (q (q (w 0x35603e8079045a 0x1e041b7c87309dd 0x13ac07543778bda 0x18cc2cb800c870f) (w 0xc3c17c8386873f 0x3fc06a839f039a 0xa407e803f0a8e 0x12fc389402988f6)) (q (w 0x3560068675074e 0x16e41c3c5310e35 0x1a141b7c36f0c06 0x6cc06a82f902ce) (w 0x2ac23d80d103b2 0x8b40e6839e81ab 0xa415f82d701aa 0x11ec01f854707c6))) (q (q (w 0xafc11c836e8053 0x2ac014826f04c2 0x11ec1f180fd01a2 0x8e4203836e8053) (w 0x1a241a940d581a2 0x6cc18083170a2a 0xafc16580d503b2 0x2bc13487d508f6)) (q (w 0x93c07080e30162 0xf8c1f3837b006a 0x11ec01f854701fe 0xd62057c0fd0052) (w 0x762058c339074e 0x2c206ac1b3045a 0x2be23d803f015e 0xc641ac83ab0a29)))))) (q (q (q (q (q (w 0x3540068339065e 0x1e7a058c2d708f6 0x9bc0e6846b099e 0xce405782d70162) (w 0x3fc1f183e7001a 0x11ec06a802901fa 0x11ec2a38597007e 0x151c2cb4029807e)) (q (w 0x9ea057c47b007e 0x3419c835b0192 0xfc23d80d5015e 0x3142f7400d8052) (w 0x10ec055843e8053 0x6640a08012815f 0x66c11982608163 0xd741d3805b01fb))) (q (q (w 0xa401f847b0672 0xa405880388053 0x41405f888302e6 0x9ea014c00d007e) (w 0xfc08280c908f6 0x96a014c029001a 0x21a201bc239006e 0xe600680c502ea)) (q (w 0x5a058c47b01f9 0x31601f847b0a8e 0x13aa07ec30904d1 0x1c4207fc0c5017e) (w 0x4401483e30956 0x35406280bf01c2 0x1c82082c03f08f6 0xb2c0c28105091a)))) (q (q (q (w 0x63407e81d901fe 0x38400888690672 0x354062824f017e 0x2c4006803f08f6) (w 0x12fa014c02907c6 0xda062c3ad0942 0x2ec0b98101017e 0xa411c8731018a)) (q (w 0x3542a380b100b6 0xfc006803908f6 0x9840d7819e801b 0xfc00682390e62) (w 0x173443984468053 0x47c44e84f90c22 0xd641d085b10e2e 0x88a01bc16905b6))) (q (q (w 0x16ac01b8463069a 0xf8c08080cf015a 0x5740b282ed05f2 0xa402a82010e5a) (w 0x6bc05d81730a3a 0x3411c873104c2 0x2ba014c03f01aa 0x11e410f403782ce)) (q (w 0x187406487128073 0xfac04640558492 0x2132046c45b0492 0x22d4064826b0ea6) (w 0x15400a808d0c0e 0x213202ac7210492 0xf9404584e9039e 0x1c4c1248607116a))))) (q (q (q (q (w 0xf041c1405580aa 0x13fc02d408d87ca 0x1f640d7864e815b 0xda058c4cd0786) (w 0xdec1e740bb872a 0x2ac37640c58656 0x33e212841d0dea 0x35634d80ab0d55)) (q (w 0x38639a842d0b75 0x144423a849f0979 0x71c22440fd8472 0x4a407740ff91aa) (w 0x125c00b40ef8022 0x3bc00980110c8e 0x13d410984f88023 0xbc036865e8027))) (q (q (w 0x4cc1bf4017805a 0x654003804f04be 0x13e31284b2805f 0x3be3bd87610e69) (w 0x107c42980130745 0x41622b85368203 0x222208fc7b1036d 0x222c41041418672)) (q (w 0x57622b84a10a22 0x5d625184a10021 0x6d40c6c4750209 0x12fc1b884888337) (w 0x1d9a0d7c49708ae 0x137c3ba85eb0992 0xa4361829501ae 0x1194198838f075e)))) (q (q (q (w 0x1cac25f818d0342 0x66c37a849708ae 0x63623a8239035e 0x1d603b80750021) (w 0x1de44b82d70159 0x12a039c07300e9 0x8e40ea40758d22 0xb6c3dd40ad88ea)) (q (w 0x1bc414a86be838f 0x7561e18072839b 0x11ba0ecc2ed0021 0x1ca0e7c465039e) (w 0xfe43944201849e 0x87e27080108427 0x5da116c1f10719 0x38c141413f827e))) (q (q (w 0x122c1cb848e82ef 0xaea127c4cd0467 0x1274008425b8496 0xd3c25f42618936) (w 0x4411781b104df 0x6d423a846d0c6e 0x88c0cf81d6845f 0x38c11786790082)) (q (w 0x1a24340845908da 0x215c329816504ee 0x1ca0ebc1b508ea 0x344047422f84b2) (w 0x934100408f884a 0x109405586e68403 0x434153424d914e 0x9661e38090821b))))))) (q (q (q (q (q (q (w 0xba4128820f0d9d 0x227c055802b0d92 0x83c20986ca841f 0x20a42dc809e841f) (w 0x15ac03581710712 0x53417385a30ab2 0x10943f587a30026 0xabc24686ce80d7)) (q (w 0x101c096843f073a 0x27e1df80ab0802 0x27e04f83690d9d 0x9ee25f830b0975) (w 0x1b24166809f0d95 0x27e10780ab0056 0x1a4c14081b903e9 0x7d40f2809083eb))) (q (q (w 0x94404f82b504b2 0x1b1401586c905d2 0xba40bb80ab113e 0x2ac01586c904a2) (w 0x1b1414d86af113e 0x15e406880708123 0x27e44f80910d9a 0x14fc298855307e1)) (q (w 0x205430185fd0b72 0xed420e840d09c6 0x1b3404f86c902ef 0x1b1414d828f0122) (w 0x27e287806e8123 0x4201ac0e70069 0xe2073c4af0962 0x1c8201cc4d1099a)))) (q (q (q (w 0x1d7c38941e58ebe 0x1f3c0fe819e83eb 0xf942d6419f8e8a 0x67e23c819e841f) (w 0x96626788250251 0x1c4a15dc2ef0625 0x19c24a43098102 0x1f6c06985d70617)) (q (w 0x183c41487eb0026 0x19cc32085b90b96 0x19418543178d46 0xcfc43a83ca8617) (w 0xc8c224844d0816 0xf6c1d9882e8633 0x41c0a3814901d6 0xcbe076816d02e2))) (q (q (w 0xa2c218802f0771 0xc2c1738495047e 0x1db43f587a30026 0x159c19783190b8e) (w 0x1f6c3a3859f0bae 0x19043c0858710fe 0x97433086a30ce6 0xc8c046803301be)) (q (w 0xf943058709062e 0xc24394820f0da2 0x1f04390432f81da 0x3440758167070e) (w 0x1ac16d810704e2 0x183418c87a302da 0x23418b832f0b92 0x3b435186730646))))) (q (q (q (q (w 0x37c12e86610eb2 0x1c2401983090e52 0x1ae1f2820f0c16 0x20bc22f85570de1) (w 0xf6c1d984c50992 0x42408380b701a2 0x3ae0cb83090eb2 0x1c6c1df800f0795)) (q (w 0x882083c40b081a 0x131422a87db00a6 0x21fc27787a30026 0x1e043b6832508be) (w 0x17242e385d30b72 0x3aa029c1970b96 0x3b4224831702da 0x3ae18487590e52))) (q (q (w 0x19c43f88370fd5 0x14c3c0876d00ca 0x41c07585c90b8e 0x1a8c339864100d6) (w 0x198436884e90eb2 0xcc184872904ba 0xf94107860b0e12 0x23406080c480a7)) (q (w 0x182c02984cd0252 0x1182029c71307ca 0xc1c019871b00aa 0x1c4c37181ff041e) (w 0x3243c3405380a6 0x1ae019846080ab 0x2342046c0ab0e35 0x16d42e68829044a)))) (q (q (q (w 0xed42f585f50c26 0x1b8a062c40d083a 0x1bf402580eb82ee 0x3b4378805105ea) (w 0x1c9a083c0ab0e36 0x1c6c08380c509ae 0x3b435186410156 0x4dc224410780a6)) (q (w 0x21bc1a541098262 0x20142f584930b6a 0x4de068872709ae 0x59e2bc85a50cc1) (w 0xf7c09484930419 0x59c06880e3100a 0x135c2f5876d0b6a 0x38e21280530e4e))) (q (q (w 0x15e43d580eb0df9 0x2ac38d838701a2 0x38c2f587290b6a 0x14c39380ed09ae) (w 0x2343ac40e38de2 0x95c117408d883a 0x14a4273807281d7 0x59e33680728253)) (q (w 0x3a20bbc0530d7d 0x5409340e9802a 0x24e0498072802b 0x1ca093c25500e5) (w 0xf0403940a98152 0x48e0918072841b 0x1ca05fc0bf00e5 0x47403940c18182)))))) (q (q (q (q (q (w 0x46608c8072823b 0x49a039c0c300e5 0x12a42f140c384a6 0x13e1df804e824f) (w 0x852110c2470a4d 0x8342694215893a 0x29e22c80a6845f 0x956215814d0891)) (q (w 0xd20b8c14d02e1 0xbd418842578372 0xc263b68852860f 0x1bf2094c4570251) (w 0x59407443178ebe 0xc66140875d01d3 0xc62197c39900e5 0x204218cc2490372))) (q (q (w 0x22d43038033061a 0x182c124820f07ca 0x83c0ff806a8067 0xc361c4889480d7) (w 0x11d411c80f3097d 0x4140fb8184867f 0xa3c11f87de83ef 0xd3613b82808697)) (q (w 0x57e326815f0029 0x1be288849f00dd 0x20ea1a4c4730691 0x144424f84bb0722) (w 0xd4e0f28722869f 0xd6635e86cf053a 0x421adc24907f9 0x1c42179c2f105e6)))) (q (q (q (w 0xa643918513116a 0xd6439086cf0dc2 0x556219815486df 0xc141b8c6070e21) (w 0x1bbc1b783590492 0x1b3c0f287230526 0xdc61248370860b 0xdc416b83030571)) (q (w 0x212c0ba8691060a 0x1c8c14986ef0492 0xdbc1ac86cf03ca 0x6e41e442b98e42) (w 0xae43bc82810607 0x1c8c14986ef0492 0xd64367836f03ca 0x184c31e85d48573))) (q (q (w 0x17ac3b684f50026 0x3c40b8430589b6 0xf7c29184410ad2 0xc143cc83350c7a) (w 0x16d42f985af0822 0x173445885eb0eda 0xcd621284db0bea 0x22c419a88d50609)) (q (w 0x17ac2fa876d0b9a 0x2352182c42509b6 0x178441443359006 0xcd440181590a86) (w 0x1cf421284f90026 0xcd60ba84be82b3 0x5d400882310979 0x88440087b286b3))))) (q (q (q (q (w 0x11240a6854286df 0x1db42e688290026 0x135c2f585f50c26 0x45a0a6c40d083e) (w 0x5d410b81b104de 0x215c32981650022 0x6d431b80c308e6 0x195c08f41178e42)) (q (w 0x193413681430dc2 0x133c05381bb04fe 0x45c0ba888908da 0x47e39084730fde) (w 0x47a0a1c75f0e45 0x1c8423987ef006a 0xd6412b8280823f 0x59617980c30a26))) (q (q (w 0x1a14392842510a9 0x1c8c0688721006e 0x1c8423982f302ca 0xce419881170572) (w 0xbcc1414037823e 0x47e38380c3006e 0x128438385130691 0x22ea0b2c721023e)) (q (w 0x1c920d8c7a305b6 0x17ac3b681b10a22 0x1c8c15c872109b6 0x12841a4814102ca) (w 0x1c1c08b8037023e 0x218439140378e42 0x1c8424f87250926 0x150a08bc7210ebe)))) (q (q (q (w 0x6d4236411f8026 0x195c390416588ea 0x213c0b241b1822e 0x81a0b2c4750472) (w 0xc1439141bb832e 0x1c940b282b903ca 0xdc19e81170362 0xc1438340378e42)) (q (w 0x1c8423a82b908e6 0x6c6337864a822f 0x103410bc8c509b1 0xd5438c841b0742) (w 0x11d415c80ab0d0a 0x45c39242578e42 0x6c212bc257022f 0x10ac137c543008a))) (q (q (w 0x9ba13fc58f09f2 0x163c37d82470fbe 0x13642f5876d0e82 0xb6c17582f70e4a) (w 0xdc377820304ae 0x80e39084750572 0xfcc1f883210015 0xb140c080d902ae)) (q (w 0xaac44d827909da 0x15242a68741054e 0x19c12385ed0bd6 0x2ac38c84d9021e) (w 0xb6c37781470602 0x432005c63d0df6 0x441be8543058a 0xb6c05582f90e32)))))))) (q (q (q (q (q (q (q (w 0x19c325872480cf 0x1a7c005889b034a 0x1bbc37d82470cde 0x1db42f68549006e) (w 0x80c26c85eb0e82 0x1c8423a86cf0572 0x2cc388400b85b6 0x1b8401d86bd00cf)) (q (w 0x694104823f0392 0x1bba06cc7070e96 0x6c2086c03710a6 0xdc377869f01b2) (w 0x13dc3a085f30a56 0x1bc39282db021a 0x13642f5876d0016 0x11d436782b908e6))) (q (q (w 0x214c08f400b8e42 0x205c31e80c481b3 0x17ac2da80370dde 0x173438c840d07fe) (w 0x11d415c84d90bea 0x1a1439240c58e42 0x1c84062841b083e 0x1ce2005c7190016)) (q (w 0x2ac08b40c58242 0xde402d400b8016 0x8c40f081eb097e 0x362086c011015e) (w 0x10940ac873d0822 0x434087c37d0e4a 0xb2c39c82b50236 0x5d401b86ef0496)))) (q (q (q (w 0x43605587210016 0x150c1c4889501a5 0x20a400980171162 0x1d042da83090b9a) (w 0x17ac2fa86130eda 0x1094310877109b6 0x1b84377828f0e4a 0x2ac01b810d002f)) (q (w 0xbac0878010821b 0x2ac01b86ef021a 0x1c9411e86ee821b 0x1d043a5827e821f) (w 0x91c16e84db0bd6 0x45e01b86ef0df6 0x2ac086810f0df5 0xe8404a410d806e))) (q (q (w 0x1c8415c8239097e 0x1f2430885cd0ede 0x43438c8175083e 0xdc37787210016) (w 0x14441a78358821f 0x1af403386e08237 0x184c26d8295051e 0x12fc1d080950b96)) (q (w 0x1c6401b86ef0462 0x1c9408786fb021a 0x1c840ba800b0236 0x441be814c80cf) (w 0x1c6408d872500ce 0x19e0058721021a 0x173441488d501b1 0x17ac2fa86130eda))))) (q (q (q (q (w 0x135c04ac41f081a 0x4b206cc0370dde 0x3cc1d783790162 0x8e435e84bf0052) (w 0x1bbc39082b9052a 0x19c03d800b006e 0xbb406280168163 0x136c2f5876d022e)) (q (w 0x13c403380370162 0x85a00bc0d90e32 0x106c20682b90742 0x129c38c85cf0976) (w 0x5c39280ab0a22 0x2e033800b0e42 0x3142a1887f0dc1 0x1bec21482db05c6))) (q (q (w 0x1c6439b84f509ee 0x17ac04a87810eda 0x1bbc26b81470bda 0x1c942498067006e) (w 0x50c390800b093e 0x103c43e400b8e42 0x1f6c15086a8802f 0x16641f88149013a)) (q (w 0xf6c084844907fe 0x1734277854d076a 0x17ac2fa87810b6a 0xde20e840d0bda) (w 0x1eb2033c4110f05 0x1d34144409585d2 0x7c410e82b30022 0x20bc011820d030e)))) (q (q (q (w 0x134a04ec45704a2 0x18c413e40b18402 0x134a062c0d70662 0x25a06cc043077e) (w 0x1ca204bc0bd000e 0x215c03482db0ef6 0x4262f0860f036a 0x1ca44388137050d)) (q (w 0x1c9c0da8109020e 0x41e13880e300a6 0xa02071c27101c5 0x6d44388287026e) (w 0x1c6c055872901c6 0x38e0298727020e 0x622083c3bf0251 0x35c39a4109865e))) (q (q (w 0x43e22c8072821b 0x5208bc07304d1 0x3041e7411b82c2 0x47e1df80b08183) (w 0x134a09bc75f0e51 0x109409b414381d6 0x4c409980fa8293 0x1a4c07282828267)) (q (w 0x4b4057840081cb 0x40e1f18102829b 0x11ec0da80c30d29 0x1bd414986d482af) (w 0x586055866a82b3 0x17d42e684251161 0x4a4345418189b6 0x2c0c083bf051e)))))) (q (q (q (q (q (w 0x4a634b83eb01aa 0x9043ad845d063d 0x4a6094869b0b0e 0x1a2c34f819b0d45) (w 0x18543418129051e 0xa5c34141298b0e 0x20604087b90cfe 0x204355884301bd)) (q (w 0xf840ed40818a26 0x9c23f823907ca 0x1d6c0c885e5004f 0x1a9c2c386a30102) (w 0x122a040c6970252 0x125c289847103ee 0xa7c388871308ae 0x1554032811481bf))) (q (q (w 0xcec3ad857f0253 0x1bc42a082dd051a 0x148c083857d0ac6 0x1dac208871b0a7a) (w 0x13bc39081770c82 0x15242c387810586 0x1b1a083c0df0102 0x28c0944181804e)) (q (w 0x4a616e87890676 0x19417081df0675 0x6042738093022a 0x42c201841b0252) (w 0x148c2be85630416 0x65c0ca845d0a7a 0x15241208191003e 0xefc43f876b0102)))) (q (q (q (w 0xb0c277840b01be 0x7cc16740938f02 0x1864096839d079a 0x10f402b8059029a) (w 0xf841958573042a 0x2dc1e983cf001e 0xa7c1df809304ca 0x41c06f85870482)) (q (w 0x2c16184ef0816 0x210c366400f8f02 0x20cc1328097052e 0x15242c382c30482) (w 0x65c01386cc80af 0x15f42a880570322 0x18e429e85230a26 0x41c06f8081001e))) (q (q (w 0x1e04161887f0ed6 0x9e0e0871a801f 0x4da02bc00f026d 0x1232007c00f0156) (w 0xcec05781dd072a 0x24e28182db02d2 0x774246839503c5 0x140c16d81690676)) (q (w 0x37e28687970932 0x9a049c0930a01 0x2c007854901be 0x9a007c0570f02) (w 0x202415240278f02 0x24a02bc48d03ba 0x9c00584990a92 0x2ac01385110156))))) (q (q (q (q (w 0xeec0be85c2804f 0x155419d409387da 0x90404985be81bf 0x1e0416184ef0a92) (w 0x15442be80968127 0x4d404bc5230a7a 0x1e0439384ef0536 0x20cc00780810a92)) (q (w 0x9041618265003a 0x90404b41078b0e 0x4d400e80810a92 0x9943c082c309de) (w 0x25e12085870586 0x2e433b86670fb5 0x2042cc80970536 0x4d400e8833001e))) (q (q (w 0xb0c132878109de 0x22ca04bc5870482 0x66c36940b98102 0xa6c14682970de6) (w 0x25c04c80b9017a 0x74419800f0016 0x1e042778135020e 0x161c12082c304ca)) (q (w 0x103c0498538801f 0xb0c277801f0102 0x512049c00f0f02 0xc03180050ed6) (w 0x1940a880de8007 0x90410580a3022a 0x15f429185630a92 0xb0c040801f0a7a)))) (q (q (q (w 0xb8408a4005801e 0x1c0be82a50552 0x16640018093000a 0x14f42b1857d08ba) (w 0x2042a482410a46 0x1e04161800f003e 0x1e0416184ef0822 0x5f41f680048007)) (q (w 0x3c2a4833b0f16 0x18e3c082c309de 0x12d2032c7810685 0x18c002800702fa) (w 0x148c22e85630b32 0x1e0416182410ed6 0x3c00f80810a92 0xda403b400580ca))) (q (q (w 0x1e1df84010402 0x1da007c0050f7d 0xc8c1ab40638402 0x1a34142406587a6) (w 0x11ba049c45708de 0x22424b847302de 0x68435184570106 0x17cc29585af0392)) (q (w 0x25e043808309b2 0x26635384710d45 0x2cc3864097812e 0x102c206869b0d2e) (w 0x173445883ff0836 0x92442584d70bea 0xa6433f868b0d0e 0x25c04c829d0526))))))) (q (q (q (q (q (q (w 0x21c04181c4812f 0x125c3c84083832e 0x6f404e8696810f 0x41407c81850316) (w 0x7ec04b8457037e 0x4e40af4099810e 0x1a9c06c85130af2 0x115c17482d11172)) (q (w 0x1a3c128852b0be6 0x68404185750102 0x62c0de8097020a 0x115c0df810501f2) (w 0x2640438687012e 0x1d7c35140818d46 0x1a6c08f86968107 0x17d42e683ff081a))) (q (q (w 0x115c04186a709ae 0x18402285430102 0x1a9a022c05d00be 0x200c1ff405d8106) (w 0x186124806880bf 0x22421288030899 0x6641064069810a 0x128403a40818116)) (q (w 0x1ef416d804a8107 0x113420d8006810f 0x135c2fa85cd0d3e 0x102c206869b0d2e) (w 0x1a0c042808900be 0x15942774007808a 0x35420d82bf081a 0x13c428887c3060e)))) (q (q (q (w 0x1a0c11c80850112 0x1a43554045808a 0x1a1c147868b008a 0x1e26d86a3000e) (w 0x22c420e842501a9 0x1e00385f50b9a 0x172022c11900b5 0x33c27a4007800e)) (q (w 0x7c408e405d8e6e 0x9dc053826880bf 0x9240da804b0f3a 0x1a60b0867a8097) (w 0x1a2042c75f0ce5 0xc41ef8531084a 0x5d433e402d805a 0xb2034c84b0063))) (q (q (w 0xb604286770e7e 0x1b3a042c77f0b6d 0xf5426683750c5e 0x9ac16b832907a2) (w 0xf8c06480b30c0e 0x343654089801a 0x1824044c2010112 0x1bb404285308117)) (q (w 0xafc081804f01a2 0x216044829305aa 0x5b4205857b0ed5 0x21406783d50dda) (w 0x22c0648329009e 0xa4c15f82d705aa 0x181c37540858112 0xa4c10080850117))))) (q (q (q (q (w 0xf8c37540858112 0x2160448293010a 0x1e0c15f82010115 0xefc3764089810a) (w 0x102c20686eb0966 0x80430340898112 0xf5420587828117 0x22c15f82d70652)) (q (w 0x21404bc3e30192 0x4c41480fe8133 0x13e4172809d805a 0x17d4309876d0b9a) (w 0x227443984db0bd6 0x21404c871701da 0x109404e40998112 0xada051c76d0612))) (q (q (w 0xb6c12587950246 0x10943d984f90dee 0x29e26d85eb0eda 0xa9c20d810b0809) (w 0x1bdc12382dd0ede 0x136c2f685490816 0xb5c16583690146 0x184c2f580a7057e)) (q (w 0x1c4426d85f50b9a 0x22404280ed0e2e 0xb5404540a38132 0x13e04c80a3009e) (w 0x196204cc2cb0575 0x5cc11b8015017e 0xbbc04c81390622 0x144405582cb0efa)))) (q (q (q (w 0x141c20d84488133 0x5cc1188011094a 0x21cc189831102da 0xafc28885f50b9a) (w 0x18da051c0ab06ee 0x17ac3a0889b0342 0xbe400886f709b6 0x26405182db05ee)) (q (w 0x25c00684db0e26 0x13e0428089009e 0x21614280e90501 0x1d1a044c0070fb5) (w 0x1c29c4097800e 0x29e003853c8147 0x149205cc0070a45 0x20fa06ac02d000e))) (q (q (w 0x151206cc007005a 0x1cca06fc02d000e 0x145a074c02d000e 0xb428f40f9805a) (w 0x40e01682a281ff 0x34e016800701a5 0xe8a082c00705bd 0xb41dd4107805a)) (q (w 0xb40038520822b 0x47e00382c88233 0x192a094c02d0ccd 0x11a096c007005a) (w 0xb41084047805a 0xb41dc4135800e 0xb400382ac8273 0x4060168100828b)))))) (q (q (q (q (q (w 0x1682017c007005d 0x22a2016c02d000e 0x1fc2454007800e 0x1834199809c829b) (w 0x132c17285b70b92 0x1361da804d0b32 0x2f204ec5cb0139 0x5fc2fb8263058e)) (q (w 0x37c2c4854f01fe 0x1e8c009809d04e6 0x234a05ec0db047e 0x18443c085cd10fe) (w 0x14c411280bd0c1a 0x1341da81930862 0x13ba05ec23f081a 0x1e042e5860f0202))) (q (q (w 0x103405e85b70b72 0x36e0f3805a817b 0xf9435b861f0179 0x1cbc37940bd87c2) (w 0x1c7206fc89f0da6 0x406296841d0156 0x1c8c370828f0ddd 0x5860cc854a82bf)) (q (w 0x2020b7c3e307a9 0x120c020408189a2 0x9243034041833e 0x216129808482fb) (w 0xe54093417f8306 0x616125865c8303 0xe601c83990081 0x2ba020c75f0e35)))) (q (q (q (w 0x143c32d82f90302 0x12a404f41819056 0xce41d5835c8313 0x8ac05385828327) (w 0x67e1e482848333 0x4420d2c4cd079d 0x31c2f741118532 0x4dc0558040818f)) (q (w 0x5220d8c425083a 0xaf20a4c41b1056 0xc9c22f41bf8436 0x23e16d808e8383) (w 0xb4a0e2c11d056d 0x49404a8579073a 0xb204fc09f0a1e 0xfbc1f88151070a))) (q (q (w 0x14fc27c84f50026 0x2fc136402d8eda 0x1f1c196412588b2 0x72635084d682a3) (w 0x17342f5876d04a9 0x40c08f41db8bea 0x180c307882909de 0x1d7c37841038b96)) (q (w 0x8e40d7806283bb 0x184c0ed809c83bf 0x78624b84be813b 0x106c44e84990cd1) (w 0x3e422f831b07b2 0x1c6438d86ed0112 0x97c264823f0486 0x1be207cc6390bee))))) (q (q (q (q (w 0x1bb438e8051001e 0xa3c36686df0082 0x10438e86df0532 0x1c6c0cd8718801f) (w 0x1aec14a86ed03c7 0x3c020871d001a 0x15c07984c083cf 0x1ecc38f85110932)) (q (w 0x2cc37c824709da 0xafc100826880af 0x8e4005805709de 0x1e042a4876d0e36) (w 0x32426b85ed0bd6 0x78c37682950d76 0x104007871d03ce 0x4c06940578e1e))) (q (q (w 0x1db42e688290b2a 0x135c2f585f50c26 0x60c030871f113a 0x32402a87fd0df2) (w 0x1c7435d86390166 0x1bb438780f38082 0x15c366829d0526 0x3e00780410e3a)) (q (w 0xc3c09f815b06b5 0xa0202bc24905e6 0x60c030871f0f5e 0x17ac3b6824900e6) (w 0x10438e800f09b6 0xf4c0bf820c827f 0xb5c27783290816 0x3b409f8831057e)))) (q (q (q (w 0x3c26d85ed0f02 0x21209fc0410e3a 0x1cc076815b8372 0x4d209fc13f0f0e) (w 0x1c7c27c84f5068a 0x3ec06884430f56 0x1be405b84ef01ee 0x99c2a58787057e)) (q (w 0x17b43c082490c72 0x17ac3b685f30b5e 0x3c26d85f50aba 0x3de01d80410e3a) (w 0x17d42ae813300cd 0x18e40cc406789b6 0x17cc2958891040a 0x6443b2806709b6))) (q (q (w 0x4fc382803b01ee 0x10438e800f0d9a 0x3ce387806781e6 0x184c31c88730205) (w 0x10438e800f09b6 0x3ee064867081ef 0xbea099c2eb03b1 0x443768367008a)) (q (w 0x10438e81470696 0x11209ac1ef03d2 0x7a402f801106ce 0x8fc3a5404583de) (w 0xbd442b80f280bf 0x17b401386df0492 0x10438e800f09b6 0x1be4037871a804f))))))))) (q (q (q (q (q (q (q (q (w 0x11f2013c02700df 0x20ec38d40f38952 0x62c16c81ec827f 0x116c09f848b02d2) (w 0x3ec1ef413f8952 0x17ac08885b50dbe 0xcb423d84d70d9a 0xb6423784670662)) (q (w 0x218c20d848b0316 0x3cc37c8247027e 0x1c7401384a90dda 0x2de05b845b0082) (w 0x1d04079c74b0259 0x136c21585eb0eda 0x3c020871d0ede 0xa0207dc24705ba))) (q (q (w 0x1c6a09fc2530372 0x3ec37c847d092e 0x4fe38f813f0dda 0x17ac3b6889d09f1) (w 0x4fc16d800f09b6 0x4fe020871d0e3e 0x119c05b835107a9 0xcb416083750316)) (q (w 0x116c1c9836d0916 0x744093813f0952 0x4fc254848b0316 0x4f400a40b788b6) (w 0x561e3823b02c6 0x3c020878d0e39 0x4fe05b8718827b 0x66c033889d01ed)))) (q (q (q (w 0x9c38f871904ba 0x8043a440278e36 0x3de022848880cf 0x1e5416d81850e72) (w 0x3ec37c889d027a 0x17ac3b686ed0e3e 0x1c74007802709b6 0x1c6c24b84570082)) (q (w 0x195434e40278e32 0x9c30d851102ba 0x9e38c871b092e 0x3ee165824b04d1) (w 0x136c2f6800500dd 0x1c7401386df0872 0x218a037c041001e 0x17c376413d85de))) (q (q (w 0x7c4074804505a2 0xafc244848b012e 0x18e40ed84ef11aa 0x17342f587410eda) (w 0x21fc38f84570bea 0x4f438d84970f02 0x136c2f680050df2 0x1b7c020871d001e)) (q (w 0x4a0b4c06f004e 0x1c7c2f5876d113a 0x17b400286f9027a 0x1c74007806f09b6) (w 0x5fe01386df0082 0x65406881a700d9 0x5b407c816b032e 0x15fc16d82e70d3a))))) (q (q (q (q (w 0x34c096837d0f32 0x15bc2d1817f01d2 0x18e405180a7012e 0x17342da85870ba2) (w 0x13b43c0887f0bea 0x122c09a80450046 0x1d040b48873016e 0x125c24485eb0eda)) (q (w 0x4f438f84570e36 0x136c2f680050df2 0x10438e800f00de 0x13d2007c0270dbe) (w 0x1c62013c42b0616 0x91407f400f801e 0x11609f820c8083 0x1bfa036c1370e55))) (q (q (w 0xf14273406f862e 0xb42fe84ee816f 0x6416882bf10e6 0x21740078271053e) (w 0x10c04f81370bfe 0x2dc2bc83c90af2 0x1d2200cc0430016 0x6e4106800b04a2)) (q (w 0x22200cc019012a 0x112409588af0abe 0x183c2ad80e10036 0x184429d83f10b9a) (w 0xb620f83b5068e 0x30201cc20f0071 0x50a04fc20d07ca 0x4ca05bc20d08ae)))) (q (q (q (w 0x2dc27281f1049e 0x30622b822e816f 0x2f606b80bd0d61 0x306075847d0181) (w 0x3e607588070285 0x3e205ec0bd01c1 0x13d2070c0c1016e 0x2f409b40f9877a)) (q (w 0x3c00c849303ba 0x30408e80e7113a 0x2a40a181a50246 0x3ec272809f01c2) (w 0x27e27280e10152 0xafc09b889d0355 0x39c15a809f0816 0x50c091811d090e))) (q (q (w 0x2dc27280e101d6 0xfda04fc0c10926 0x524249836101f2 0x3044158187026e) (w 0x42c00a80450766 0x27c106823b077e 0x46c05f4015816e 0x96c15a80cd0276)) (q (w 0xb2c2a5826900fe 0x5429a80430496 0x164c2dc8144808b 0x13e4077860f01ba) (w 0x41c08c85c6813f 0x114c04f82e305ca 0x18d4381804d08aa 0xe6c2388712809b)))))) (q (q (q (q (q (w 0x8c22b8011037a 0x27e00a85350032 0xb2054c4970e25 0x11dc0ff84670926) (w 0x4dc3c982c7009a 0x115c0078873053e 0x1b74145823f0bd2 0x217436581dd008a)) (q (w 0x1e40de81490086 0x5400c8535013e 0x54054847d0312 0xcc03540158016) (w 0xb626781248033 0x2252019c0ab001d 0x16e400286b1018a 0x1f24307860d0b26))) (q (q (w 0x10e0d88015062e 0x3c029840d0049 0x54330806d0156 0x10a012c75f09aa) (w 0x1ee409b81dd0092 0x83c23c85850072 0x963af8713004a 0x9201cc29106dd)) (q (w 0x7940fa83bf00ce 0x92418c822e8087 0x79422b80250032 0xccc0bb401983ea) (w 0x183c2dc8043001e 0x5418b82dd09f2 0x640ee875f0362 0x540c0806c802b)))) (q (q (q (w 0x177a00ac4d503ca 0x3dc245401981aa 0x10e07581c4804b 0x20ec0ae8655015d) (w 0x1192022c5110932 0x54c050404982a2 0x1212026c3ef07ea 0x543604053802a)) (q (w 0x1ae00a86e480cf 0x1c9a03cc0150e29 0x54379409f802a 0x2a600a86448143) (w 0x632055c0150da5 0x5408040af802a 0x2f600a80de816f 0x183200ac01502bd))) (q (q (w 0x3a001c7c90006 0x100400740bf8812 0x24604880aa8183 0x1e2062c2fd00dd) (w 0x74c03740cd8752 0x2be02280ae81ab 0x50206ec457031d 0x11cc0c940df8942)) (q (w 0x31e1f180c681c3 0xa2073c2f10639 0x30c0cf402988f6 0x3e606181d681ef) (w 0x77a034c47300d1 0xa3c02f40ff8902 0x6000802e80bf 0x3a017c3bf001d))))) (q (q (q (q (w 0xda4007410183aa 0x42e1b2800e820f 0x3a08dc36b001d 0x104c007411d8242) (w 0x48e091800e8243 0x9b2007c407001d 0x11f40124125899e 0x136264804c804b)) (q (w 0xd32000c2430001 0x352095c4590372 0x2a06ac25d000a 0x4d6371812d808a) (w 0x49c28580bb0f55 0x1c8205dc1350952 0xb209bc0bb0a22 0x116412483c90ca6))) (q (q (w 0xbd43c28720805b 0x3a05dc0bb026e 0x40a09bc0c10972 0xa340334103883e) (w 0x4fe09982b68277 0x50612e82990121 0x120411c83ab0669 0x88c1d580288287)) (q (w 0x128401441458902 0x8e40a283d68293 0x5160a48481007e 0xac405e80a104ea) (w 0x98424641498142 0x41c007811d055e 0x1bac20682cd005e 0x1427786e90816)))) (q (q (q (w 0x135c2f680150f02 0xac415f80a10dae 0x1db430b41518142 0x2f411c84d70bd6) (w 0x1eda0a8c0a102a2 0x113c1d0800b04c2 0x102c0a8816d02e6 0x8e426b85f50b9a)) (q (w 0x54e0508275017a 0x57620d833f0181 0x57422683a10f6d 0x18ac04b856702e2) (w 0x1db414d878110fe 0x54c2fa85cd0bd6 0x8e426b85ed0dae 0x5260508149017a))) (q (q (w 0x5260a4802f0199 0x1db420f840d0139 0x5d40a4409d8bd6 0x9d426b809d02e6) (w 0x54405086d70536 0x1bd402280148293 0x52605082b10292 0x3720a8c11b0911)) (q (w 0x1aa06ec01103da 0x4ee0a482750276 0x54e17182e501a5 0x57627a8419088d) (w 0x214c20882e301a5 0x4ec07684ef09ee 0x17342f687810c4e 0x1db409a86e70bea))))))) (q (q (q (q (q (q (w 0x52414784d70bd6 0x386070802882bf 0x5a605e84750561 0xd0402d837306bd) (w 0x115c245848903d2 0x1b6407084930dc2 0x135c2f5876d0f66 0x1b9c01f80c707c6)) (q (w 0x178c00a403f826a 0x5a401f8493067e 0x2f409d80cd02be 0xfe1588149051e) (w 0xa3c09a87b30dcd 0x50a063c73d0292 0x542014c02900f6 0x1b9a03dc4570956))) (q (q (w 0xa3c1268135038e 0x72418740cd8292 0x128425f83a1019a 0xa3c126803f057e) (w 0x2f423a82390292 0x89c2fc80ac819b 0xe940ba80110366 0x4ec11c80cd0266)) (q (w 0x1b6401f82bf017a 0xac40a4828f018e 0x441668042807f 0x122408d81070266) (w 0x10e011845708fa 0x37201fc03f013d 0x17ec00780c102c6 0x178a007c07b020e)))) (q (q (q (w 0xfc05e80ad867e 0x125c00a40c1802a 0x4ec014803f0182 0x48a00ac0bd007e) (w 0x116c08b402988fa 0x6b4042403f899e 0x2f6194816e810b 0x12609384a90091)) (q (w 0xa6014811d04c1 0x1252020c2430081 0x131c31340198032 0x76010801d003e) (w 0x7e210814b0891 0x11a2010c3370121 0x16d43a0876f025e 0x1afa048c4db0bd6))) (q (q (w 0x14d2060c6f10666 0xbcc07240c78166 0x37604680e2819b 0x7e40fe823300ad) (w 0x1bbc3b786fa81c3 0x17c0dd86c681c7 0x39624b804280bf 0x6d422c80f70d7d)) (q (w 0x540a0829b02ae 0x103441382d081ef 0x115c24b8043004a 0x3e437185610016) (w 0x107c41441178dc6 0x10343c1802b023e 0x136430986e70c4e 0xb743ef80f2823b))))) (q (q (q (q (w 0x10c36c851b01e7 0x1db436b800b092e 0x1b9c091c6e30e82 0x47426c85eb022e) (w 0x112c098811e823b 0x17d43b685cd0f92 0x107c26c87830bd6 0x2c0f083a1081a)) (q (w 0x45c36b86e70c4e 0x1b8c08e823908ea 0x136409185ea823b 0x45e08b86e7023a) (w 0x422a88910381 0x8ac0e181a90012 0x1e3a004c197040e 0x177420f877b004e))) (q (q (w 0x5c00280a70b46 0x1e042c3876d003a 0x13642f685eb0ba2 0x46208ec271022e) (w 0x13b40748115085e 0x70c10c834b0346 0x161c2e881970012 0x1d043b685f30a56)) (q (w 0x169c2b880970bd6 0x29c2c1822b0146 0x13642f68781002e 0x3a420688d48233) (w 0x25c08c86c70696 0x173400e801700be 0x161c295876d0e82 0x17ac2fa85d10f02)))) (q (q (q (w 0x136408e85ed0be6 0x13b42cd405f822e 0x4088825f022a 0x65c192803b0082) (w 0x28c2a685870702 0x1e0400b80b90ac6 0x626c85ed0ba2 0xf41b18129006d)) (q (w 0x161c0cb81cb0002 0x160c04485f30a56 0x5c04b8533014e 0x12241b087810c92) (w 0x1c9422b8729092e 0x17c36a84d90bda 0x4c00c4001822e 0x10b41a383b702aa))) (q (q (w 0xee2da876d076a 0x17ac3b6840d02b9 0x1dec27985f50b9a 0x11d42f5876d068e) (w 0x2354074403d8472 0x1bc400980970696 0x1bf4028840d083e 0x14000803d0c82)) (q (w 0x17342f587410eda 0x17b43c080170bea 0x2a01ec4d9022e 0xf43948041815e) (w 0x3d43d440018002 0x125400480d30f32 0x17742d381cb004e 0x29c05185710b06)))))) (q (q (q (q (q (w 0x1da441486210026 0x10c20b84250d92 0x1744309800b092e 0x1db42f9852b0b0e) (w 0x17b42fa85cd0bd6 0xac000811709b6 0x13d424980428013 0x175c01380d90852)) (q (w 0x21fc10387210112 0x17ac3c0852b0eda 0x13640cb85ed0be6 0x2432087e10da2) (w 0x2a004c001022e 0x514048402781ca 0x1ba41d787eb0f46 0x1ec0f084250a36))) (q (q (w 0x2c0138457035e 0x1db407c823908ea 0x17b400284db0bd6 0xc3406c403d89b6) (w 0x144378830902a6 0x1bf427c80130112 0x1db42da85cd1052 0x17ac2fa8613000a)) (q (w 0x23426d86210bda 0x408b803d0c82 0x9c0db40098012 0x10400487290002) (w 0x44a000c0090e52 0xfcc0a3800991ce 0xd843d2841b043e 0x8c23e8025027a)))) (q (q (q (w 0x12a42af82bf024e 0x1c84044878308ae 0x7409686fd081a 0x153400285b5002e) (w 0x17ac2e887810b0e 0x4d401984d90bda 0x7c00440238002 0x106c37883f3009a)) (q (w 0x4f402883610abe 0x103400581270112 0x5c096801d0dfa 0x143a085b50b9a) (w 0x17443c085870a9a 0x13642f685eb0bea 0x8c00081350066 0xac07c80a08003))) (q (q (w 0xe036806b0006 0x25c2ec838b0929 0x181400984f510fe 0x153429d85b90c1a) (w 0x12241b083ef0b82 0x115c24b840d076a 0x1bc0548353004e 0x2dc036806b0006)) (q (w 0x404f80010007 0x260228352800b 0x404f8001000a 0x46c075813e800b) (w 0x6200bc029017e 0x13d400981db11aa 0x17342f5876d083e 0x1efa00cc40d0bea))))) (q (q (q (q (w 0xc0c2bc401d81aa 0x8401586d9012a 0x1400a80f90282 0x5407c8141026a) (w 0x240018005800a 0x3dc06e8003800a 0x7400080150006 0x400a814100a2)) (q (w 0x400186e28003 0x1afc08686f08003 0x4001809e800b 0x1ff2001c25d0003) (w 0x5600084e700e6 0x9aa00ec40d0205 0x484083813700ca 0x382010c001005e))) (q (q (w 0x2d402d817d007e 0x174401b802105ae 0x13642f68725112e 0x882010c0010492) (w 0x72011c4df0e86 0x96315801d8006 0x406487d30ff9 0xb4034402780c2)) (q (w 0x15a015c0010492 0x1fa406f819d03fa 0x924095804b04b2 0xae000802b08e6) (w 0xeb4005849704f5 0x4239802b05ae 0xcc417f85c48057 0x13d43fb88950926)))) (q (q (q (w 0x1c0435a84250dd2 0x1b0c3d986b2806f 0x3c40bd86c6807b 0x38c1ef822b01fe) (w 0x1e641c4856d0b02 0xd0c0098047012e 0xcf437a80cf00ba 0x17cc29585ed0f02)) (q (w 0x16d401b803d0b9a 0x11cc2f5876d0e82 0x136c2fa855d0036 0x4e000802b009e) (w 0x68c3ba81390111 0x2bc23684230662 0x1d0405281a1092e 0x17b43c083430bd6))) (q (q (w 0x35c011800b09b6 0x6c01b803d0026 0x1db43a085b50aba 0x13c26d85eb0bea) (w 0x4e00084730056 0x37c018803506b5 0x11cc124812b08ae 0x1baa015c00b0002)) (q (w 0xdc01e87170046 0x17ac3b687410b6a 0x4c015804f09b6 0x4e096800108e6) (w 0xb5428c80930e41 0x212c006808b00aa 0x412480cd0672 0xae0098712801b)))))))) (q (q (q (q (q (q (w 0x13c009800d0e25 0xbc00a400d8002 0x1ca400d801c802b 0x542fa855d0c26) (w 0x115c0ab801309b2 0x6e401a80108037 0xbcc1ad852f0d26 0x46000824900f6)) (q (w 0x6e006801b0055 0x115c02c8121001d 0xbc058400f805e 0x1ae2015c00108ae) (w 0x1bdc38b86eb0046 0x8e006802b0036 0x17ac2da80050e51 0x34009800589b2))) (q (q (w 0x3600580230036 0x302001c0030175 0x6e26c85eb0b6a 0x34001804f0066) (w 0x1ca2001c0010026 0x91c079400d8076 0x8e24b80ac8027 0x1ddc06580db00e5)) (q (w 0x3c245807f0402 0x8c015c00108ae 0xc0114031892e 0xc540df846e806b) (w 0x115c244848b0022 0xd60018035092e 0x4007c00f00c5 0xac2498212806f)))) (q (q (q (w 0x13642f5876d006e 0xde0088033006a 0x1d043b680130de1 0x4401b86f70e2e) (w 0xcc01a84d90bd6 0x111404d81288027 0x192445081050042 0x16d400c840d083a)) (q (w 0x17b42f586130a9a 0x86022801309b2 0x1124123801f000d 0x192438086f5102e) (w 0x64206841d1052 0x16d43a086130026 0x13642fa85cd0bd6 0x7e01080450033))) (q (q (w 0x862f5803b0e2d 0x114009801f09ba 0x7cc02a8084803f 0x1641b3848d029e) (w 0x1d407380770956 0x6401ac0010492 0x1d240bc82348033 0xc540408577039e)) (q (w 0x12a4093848b0036 0x4c22b80350032 0x1c4c000801f0006 0x340094019803e) (w 0x12400f84d90bd6 0xc00c805308ae 0x592001c00b003e 0x2006c0010106))))) (q (q (q (q (w 0x56c10640138212 0xa7431140138026 0x66309809d003a 0x6e37582950d71) (w 0x7e36a829d0d85 0x6400a83fb0d9d 0x18dc006401589ae 0x3600081b500ea)) (q (w 0x135c00c80110015 0xae2008c00d0006 0x53c3b5810b0922 0x5f402a82bf05ae) (w 0x334250807d005a 0x1e0438b80010492 0x4400f84d70bda 0x2a008c003001a))) (q (q (w 0x6a016c00101fe 0x13c01680030022 0x2a00dc0010022 0x2a00dc01b0046) (w 0xc26b80190062 0x17ac11486ea8033 0x31400c84d702b2 0xc449804f02b2)) (q (w 0x46000801b0022 0x400880870e51 0x6e00887208033 0x184c04e82950049) (w 0x1bdc3d986ea804b 0x135c2f5876d0e52 0x94007402d8022 0xc26b801b005a)))) (q (q (q (w 0x400c80110e52 0x34416d80ee801f 0xa1414081210e52 0xb5c16a8519017a) (w 0x13c045820100aa 0x1ff200cc0010192 0x6e00082490256 0x6c062808d110d)) (q (w 0x1db439480530192 0xc00c84d70bd6 0x660008011001e 0x644498015003d) (w 0x1c4a007c00f0006 0x1b42007c00f0022 0xca008c6bf053a 0x43d580d100e2))) (q (q (w 0x4b40074015801e 0x1ed411280068033 0x1bc42068343076a 0x1bf400780330c82) (w 0x17ac2da85ed0f02 0x3b426b85f50b9a 0x73400780fd002a 0x54007800301fa)) (q (w 0x560138000800f 0xafc029803f0091 0x1e0400584ef008a 0xcc20684d70bda) (w 0x1c0078015009e 0x64389401b8002 0x4b400840198036 0xc0038019001e)))))) (q (q (q (q (w 0x1eec20d80168007 0x8b438b82db0202 0xc16580290e72 0x31c00140078002) (w 0x7438b400f8002 0x184c00580070c6a 0x3c04c80b309ae 0x1c4a007c0010006)) (q (w 0x400780030166 0x4616a8000801f 0x200bc0c90001 0x2cc00040198ffa) (w 0x7e09280008037 0x2012c0550001 0x5f4000402780e6 0xb611a80008053))) (q (q (w 0x2018c10f0001 0x14bc000403382c2 0xde07d8000806b 0x201dc0ff0001) (w 0xbc269400182ce 0x11f4000402f81d6 0xfe22b84a9007b 0xc0198027006d)) (q (w 0x8601084d6804f 0xf2011c03b0045 0x2c0018457092e 0xcc01080068067) (w 0x115c01740078016 0x224c00240218006 0x2002c007001e 0x1422b800f02b6)))) (q (q (q (w 0x1c82000c021004e 0x1c3898001000e 0x2a002c12d0003 0x1c4c0018001007e) (w 0xe0548001800a 0x1619985b90039 0xa140368331011d 0x146400a86a5006a)) (q (w 0x3400c884b0022 0x5c0618029004a 0x8c1a940078002 0x125c015400d8002) (w 0x3400d800106a6 0x125c0a6802c801f 0x1e04277800b057e 0x103420f87c90c1a))) (q (q (w 0x1b4006801f001e 0x28400d806f002e 0x1e0968001000e 0x282005c00d0026) (w 0x1c033800b0072 0x34055806f00da 0xc401b400d8002 0x19c002800d005e)) (q (w 0x2c050806d000e 0x400480010006 0x27a001c00100f2 0x30002) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h42 h43 h44 h48 h50 h52 h54 h58 h59 h61 h62 h64 h92 h96 h97 h107 h112 h114 h115 h122 h123 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
  have u118 := (R u54 Z2753 54)
  have u53 := (R u62 (R u54 (R u50 Z2758 50) 54) 62)
  have u56 := (R u62 (R u54 (R u50 Z2764 50) 54) 62)
  have u38 := (R u62 (R u54 (R u50 Z2770 50) 54) 62)
  have u22 := (R u62 (R u54 (R u50 Z2771 50) 54) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u70 Z1100 70),(R Z2323 u125 125),Z3875⟩,⟨Z315,(R (R Z1370 u92 92) u123 123),Z2692,Z3980⟩,⟨(R Z574 u92 92),Z1586,(R (R Z3258 u123 123) u125 125),Z4089⟩,⟨(R u1 Z804 1),(R u7 Z1967 7),Z3546,(R u1 Z804 1)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u71 Z1153 71),(R u48 Z2386 48),Z3904⟩,⟨(R u1 Z385 1),Z1434,(R u115 Z2838 115),(R Z4006 u53 53)⟩,⟨Z622,(R u1 Z1658 1),Z3323,(R (R Z4158 u53 53) u56 56)⟩,⟨Z898,Z2011,Z3610,Z898⟩⟩,⟨⟨Z189,(R u57 Z1223 57),(R u48 Z2437 48),(R Z3931 u56 56)⟩,⟨Z451,Z1487,(R Z2909 u118 118),Z4029⟩,⟨(R u70 Z673 70),(R (R Z1820 u44 44) u52 52),Z3382,(R u70 Z673 70)⟩,⟨Z972,(R u121 Z2100 121),Z3737,Z972⟩⟩,⟨⟨(R u7 Z287 7),(R Z1292 u58 58),(R u115 Z2627 115),Z3950⟩,⟨Z501,Z1550,Z3095,(R Z4058 u53 53)⟩,⟨(R u71 Z726 71),Z1852,Z3443,(R u71 Z726 71)⟩,⟨Z1032,Z2263,Z3830,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u7 Z1120 7),(R Z2328 u125 125),Z3880⟩,⟨(R u7 (R u6 Z319 6) 7),(R Z1374 u123 123),(R (R Z2747 u118 118) u125 125),Z3984⟩,⟨(R Z579 u92 92),(R u96 Z1627 96),(R Z3262 u123 123),(R Z4109 u56 56)⟩,⟨(R u65 Z828 65),(R u7 Z1977 7),Z3566,(R u65 Z828 65)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1163,(R u48 Z2390 48),Z3908⟩,⟨(R u65 Z399 65),(R Z1453 u61 61),(R u115 Z2843 115),Z4010⟩,⟨Z633,Z1730,Z3333,(R Z4164 u56 56)⟩,⟨(R Z924 u51 51),Z2040,Z3641,(R Z924 u51 51)⟩⟩,⟨⟨(R u70 Z271 70),(R u121 Z1246 121),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3937⟩,⟨Z463,(R (R Z1502 u22 22) u32 32),(R u57 Z2928 57),Z4034⟩,⟨(R u7 Z691 7),Z1827,Z3388,(R u7 Z691 7)⟩,⟨(R Z976 u52 52),Z2161,Z3759,(R Z976 u52 52)⟩⟩,⟨⟨(R u7 Z297 7),(R (R Z1318 u92 92) u122 122),(R u115 Z2643 115),(R Z3958 u42 42)⟩,⟨(R Z522 u107 107),(R u96 Z1561 96),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4063⟩,⟨(R u71 Z732 71),Z1886,Z3472,(R u71 Z732 71)⟩,⟨Z1039,(R (R Z2271 u107 107) u112 112),Z3854,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1129 7),(R u62 (R u48 Z2345 48) 62),Z3885⟩,⟨(R u71 (R u70 Z345 70) 71),Z1383,(R Z2752 u125 125),Z3988⟩,⟨Z599,(R u96 (R Z1635 u92 92) 96),(R u96 Z3299 96),(R (R Z4118 u42 42) u53 53)⟩,⟨Z845,(R u71 Z1993 71),Z3572,Z845⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1198 96),(R u43 Z2399 43),Z3912⟩,⟨(R u65 Z409 65),Z1465,Z2847,Z4016⟩,⟨(R u6 Z647 6),Z1746,Z3351,(R u6 Z647 6)⟩,⟨Z929,(R Z2061 u112 112),Z3670,Z929⟩⟩,⟨⟨(R u70 Z275 70),(R u121 Z1255 121),Z2488,Z3942⟩,⟨Z474,Z1512,(R u121 Z2944 121),(R Z4044 u56 56)⟩,⟨(R u7 Z700 7),Z1833,Z3417,(R u7 Z700 7)⟩,⟨Z984,(R Z2167 u122 122),Z3776,Z984⟩⟩,⟨⟨(R u71 Z303 71),Z1322,(R u115 Z2678 115),(R Z3970 u53 53)⟩,⟨Z532,(R u96 Z1565 96),Z3211,(R Z4073 u56 56)⟩,⟨(R Z760 u32 32),(R u70 Z1935 70),Z3505,(R Z760 u32 32)⟩,⟨Z1048,(R Z2299 u61 61),Z3861,Z1048⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1146 71),(R (R Z2381 u112 112) u126 126),Z3900⟩,⟨(R u1 Z377 1),Z1390,Z2834,(R Z3994 u42 42)⟩,⟨Z612,(R u96 (R Z1639 u92 92) 96),Z3318,(R Z4135 u53 53)⟩,⟨Z873,(R u71 Z2002 71),Z3591,Z873⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1207 96),(R (R Z2429 u107 107) u112 112),Z3921⟩,⟨Z424,(R Z1478 u125 125),Z2890,(R Z4021 u42 42)⟩,⟨(R u70 Z661 70),(R u115 Z1778 115),Z3375,(R u70 Z661 70)⟩,⟨(R u115 Z939 115),(R u57 (R u43 Z2080 43) 57),Z3719,(R u115 Z939 115)⟩⟩,⟨⟨(R u70 Z279 70),(R u121 Z1261 121),(R u121 (R u115 Z2529 115) 121),Z3946⟩,⟨Z486,(R Z1532 u126 126),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4049⟩,⟨(R u7 Z706 7),Z1848,Z3428,(R u7 Z706 7)⟩,⟨(R Z1002 u92 92),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3820,(R Z1002 u92 92)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1345 u59 59),(R u115 Z2682 115),Z3974⟩,⟨(R Z552 u44 44),(R u96 Z1570 96),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4081⟩,⟨Z792,(R u70 Z1946 70),Z3512,Z792⟩,⟨(R u70 Z1089 70),Z2304,Z3866,(R u70 Z1089 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1110,(R Z2325 u125 125),Z3876⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R Z1371 u92 92) u123 123),Z2693,Z3981⟩,⟨(R Z576 u92 92),(R u96 Z1615 96),(R (R Z3259 u123 123) u125 125),(R Z4102 u42 42)⟩,⟨(R u65 Z821 65),(R u7 Z1968 7),Z3550,(R u65 Z821 65)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u71 Z1155 71),(R u48 (R u43 Z2387 43) 48),Z3905⟩,⟨(R u1 Z386 1),Z1440,(R u115 Z2839 115),(R Z4007 u56 56)⟩,⟨Z625,Z1693,Z3327,(R Z4159 u53 53)⟩,⟨Z900,(R u48 Z2016 48),Z3611,Z900⟩⟩,⟨⟨Z190,(R u57 Z1225 57),(R u48 Z2439 48),(R Z3932 u56 56)⟩,⟨Z457,(R u62 Z1488 62),Z2910,Z4031⟩,⟨(R u70 Z677 70),(R Z1821 u44 44),Z3384,(R u70 Z677 70)⟩,⟨(R Z973 u52 52),(R u121 Z2109 121),Z3739,(R Z973 u52 52)⟩⟩,⟨⟨(R u7 Z292 7),(R Z1293 u58 58),(R u115 Z2639 115),Z3951⟩,⟨Z503,Z1552,(R (R Z3099 u122 122) u123 123),(R Z4059 u56 56)⟩,⟨(R u71 Z727 71),(R (R (R Z1875 u5 5) u38 38) u53 53),Z3446,(R u71 Z727 71)⟩,⟨Z1034,Z2264,Z3833,Z1034⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1124 7),Z2329,Z3881⟩,⟨(R u71 (R u70 Z342 70) 71),Z1377,(R (R Z2748 u118 118) u125 125),Z3985⟩,⟨Z580,(R u96 Z1628 96),(R (R Z3263 u123 123) u125 125),Z4110⟩,⟨(R u65 Z830 65),(R u7 Z1978 7),Z3568,(R u65 Z830 65)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1187 u22 22) u32 32) u56 56),(R u48 Z2392 48),Z3909⟩,⟨(R u65 Z402 65),(R Z1454 u61 61),(R u115 Z2844 115),Z4013⟩,⟨(R u6 Z635 6),(R (R Z1742 u97 97) u114 114),Z3335,Z4166⟩,⟨Z925,Z2043,Z3644,Z925⟩⟩,⟨⟨(R u70 Z272 70),(R u121 Z1249 121),(R (R u48 Z2459 48) u64 64),Z3938⟩,⟨Z466,(R u96 Z1508 96),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4037 u42 42)⟩,⟨(R u7 Z694 7),Z1828,Z3390,(R u7 Z694 7)⟩,⟨(R Z977 u52 52),(R Z2164 u122 122),Z3760,(R Z977 u52 52)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1319 u92 92) u122 122),(R (R u115 Z2644 115) u123 123),Z3961⟩,⟨(R Z526 u107 107),(R u96 Z1562 96),(R (R Z3103 u92 92) u123 123),(R Z4066 u42 42)⟩,⟨Z735,Z1892,Z3473,Z735⟩,⟨Z1041,Z2276,Z3858,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1130 7),Z2360,Z3896⟩,⟨Z368,Z1384,Z2806,Z3991⟩,⟨(R Z601 u5 5),(R u96 (R Z1636 u92 92) 96),(R u96 Z3308 96),(R (R Z4119 u42 42) u56 56)⟩,⟨Z847,(R u71 Z1997 71),Z3575,Z847⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1200 96),(R u43 Z2401 43),Z3916⟩,⟨(R u65 Z411 65),Z1468,(R u115 Z2849 115),Z4017⟩,⟨(R u6 Z650 6),(R u43 Z1748 43),Z3352,(R u6 Z650 6)⟩,⟨(R u115 Z931 115),Z2064,Z3696,(R u115 Z931 115)⟩⟩,⟨⟨(R u70 Z276 70),(R u121 Z1257 121),(R u57 (R u50 Z2496 50) 57),Z3943⟩,⟨(R u43 Z478 43),Z1513,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4045⟩,⟨(R u7 Z701 7),Z1836,Z3422,(R u7 Z701 7)⟩,⟨(R Z998 u92 92),(R Z2168 u122 122),Z3778,(R Z998 u92 92)⟩⟩,⟨⟨(R u71 Z308 71),Z1328,(R u115 Z2679 115),(R Z3971 u56 56)⟩,⟨Z533,(R u96 Z1566 96),Z3231,Z4074⟩,⟨(R u96 Z771 96),(R u70 Z1938 70),Z3508,(R u96 Z771 96)⟩,⟨(R Z1051 u69 69),(R Z2300 u61 61),Z3862,(R Z1051 u69 69)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1148 71),Z2382,Z3901⟩,⟨(R u1 Z379 1),Z1391,Z2835,Z3997⟩,⟨Z616,(R u1 Z1644 1),Z3319,(R Z4136 u56 56)⟩,⟨Z882,(R u71 Z2003 71),Z3593,Z882⟩⟩,⟨⟨Z161,Z1212,(R (R Z2430 u107 107) u112 112),Z3922⟩,⟨Z433,(R Z1479 u125 125),(R Z2906 u118 118),Z4023⟩,⟨(R u70 Z664 70),(R (R Z1794 u97 97) u107 107),Z3376,(R u70 Z664 70)⟩,⟨(R u115 Z942 115),(R u57 Z2081 57),Z3722,(R u115 Z942 115)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1263,(R u121 Z2532 121),Z3947⟩,⟨(R u43 Z490 43),Z1534,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4051⟩,⟨(R u71 Z717 71),Z1849,Z3434,(R u71 Z717 71)⟩,⟨(R Z1003 u92 92),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3823,(R Z1003 u92 92)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1346 u59 59),(R u115 Z2683 115),Z3977⟩,⟨(R Z553 u44 44),Z1571,Z3245,(R Z4085 u53 53)⟩,⟨(R u1 Z795 1),(R u70 Z1949 70),Z3517,(R u1 Z795 1)⟩,⟨(R u70 Z1091 70),Z2306,Z3868,(R u70 Z1091 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u7 Z1116 7),(R Z2326 u125 125),Z3878⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R Z1372 u92 92) u123 123),(R Z2699 u114 114),Z3982⟩,⟨(R Z577 u92 92),(R u96 Z1617 96),(R (R Z3260 u123 123) u125 125),Z4104⟩,⟨(R u65 Z824 65),(R u7 Z1974 7),Z3563,(R u65 Z824 65)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u71 Z1156 71),(R u48 (R u43 Z2388 43) 48),Z3906⟩,⟨Z391,(R Z1450 u61 61),Z2840,(R Z4008 u56 56)⟩,⟨(R Z627 u69 69),(R u50 Z1696 50),Z3328,(R Z4161 u53 53)⟩,⟨Z903,(R (R Z2034 u38 38) u56 56),Z3613,Z903⟩⟩,⟨⟨(R u6 Z255 6),(R u57 Z1226 57),(R u48 Z2450 48),Z3933⟩,⟨Z459,(R u62 Z1491 62),(R u57 Z2926 57),Z4032⟩,⟨(R u70 Z679 70),(R (R Z1824 u44 44) u52 52),Z3385,(R u70 Z679 70)⟩,⟨(R Z974 u52 52),(R (R Z2112 u97 97) u107 107),Z3756,(R Z974 u52 52)⟩⟩,⟨⟨(R u7 Z295 7),(R Z1294 u58 58),(R (R u115 Z2641 115) u123 123),Z3952⟩,⟨Z506,Z1553,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4060⟩,⟨(R u71 Z729 71),Z1880,Z3469,(R u71 Z729 71)⟩,⟨Z1035,Z2265,Z3835,Z1035⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u7 Z1126 7),(R u62 (R u48 Z2332 48) 62),Z3882⟩,⟨(R u71 (R u70 Z343 70) 71),Z1378,(R (R Z2750 u118 118) u125 125),Z3986⟩,⟨Z590,(R u96 Z1629 96),Z3295,Z4112⟩,⟨(R u65 Z832 65),(R u71 Z1988 71),Z3569,(R u65 Z832 65)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1194 96),(R u43 Z2394 43),Z3910⟩,⟨(R u65 Z403 65),Z1459,(R u115 Z2845 115),Z4014⟩,⟨(R u6 Z638 6),(R (R Z1743 u97 97) u114 114),Z3339,(R u6 Z638 6)⟩,⟨Z926,Z2049,Z3654,Z926⟩⟩,⟨⟨(R u70 Z273 70),(R u121 Z1251 121),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3939⟩,⟨Z469,(R u96 Z1509 96),(R u121 Z2942 121),Z4039⟩,⟨(R u7 Z695 7),Z1830,Z3401,(R u7 Z695 7)⟩,⟨Z978,Z2165,Z3762,Z978⟩⟩,⟨⟨(R u71 Z301 71),(R Z1320 u122 122),(R (R u115 Z2645 115) u123 123),Z3962⟩,⟨Z527,(R u96 Z1563 96),(R u62 (R u54 Z3178 54) 62),Z4068⟩,⟨Z739,(R (R Z1900 u69 69) u97 97),Z3500,Z739⟩,⟨Z1043,Z2283,Z3859,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1139 71),Z2362,Z3897⟩,⟨(R u1 Z370 1),Z1385,(R (R (R Z2829 u51 51) u53 53) u56 56),Z3992⟩,⟨(R Z602 u5 5),(R u96 Z1637 96),(R (R Z3311 u112 112) u126 126),(R Z4120 u42 42)⟩,⟨(R u50 Z854 50),(R u71 Z1999 71),Z3578,(R u50 Z854 50)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1202,Z2422,(R Z3917 u42 42)⟩,⟨Z417,(R Z1476 u125 125),(R u115 Z2850 115),Z4018⟩,⟨(R u6 Z651 6),(R u43 Z1751 43),Z3372,(R u6 Z651 6)⟩,⟨(R u115 Z933 115),(R u57 (R u43 Z2076 43) 57),Z3716,(R u115 Z933 115)⟩⟩,⟨⟨(R u70 Z277 70),(R u121 Z1258 121),(R u57 (R u50 Z2497 50) 57),Z3944⟩,⟨Z480,(R u96 Z1518 96),Z3052,Z4047⟩,⟨(R u7 Z703 7),Z1837,Z3424,(R u7 Z703 7)⟩,⟨(R Z999 u92 92),(R Z2169 u122 122),Z3780,(R Z999 u92 92)⟩⟩,⟨⟨(R u71 Z309 71),Z1334,(R u115 Z2680 115),(R Z3972 u56 56)⟩,⟨Z538,(R u96 Z1567 96),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4076⟩,⟨(R u96 Z777 96),(R u70 Z1940 70),Z3509,(R u96 Z777 96)⟩,⟨(R Z1053 u69 69),(R Z2301 u61 61),Z3863,(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1150 71),(R u48 (R u43 Z2383 43) 48),Z3902⟩,⟨(R u1 Z382 1),Z1395,Z2836,Z3998⟩,⟨Z618,(R u1 Z1649 1),Z3320,Z4137⟩,⟨(R Z894 u114 114),(R u71 Z2004 71),Z3602,(R Z894 u114 114)⟩⟩,⟨⟨Z163,Z1216,(R (R Z2431 u107 107) u112 112),(R Z3929 u53 53)⟩,⟨(R Z443 u42 42),(R Z1480 u125 125),(R Z2907 u118 118),(R Z4027 u53 53)⟩,⟨(R u70 Z667 70),Z1799,Z3378,(R u70 Z667 70)⟩,⟨Z945,(R u57 Z2083 57),Z3733,Z945⟩⟩,⟨⟨(R u7 Z285 7),Z1269,(R u54 (R u50 Z2548 50) 54),Z3948⟩,⟨(R u43 Z493 43),Z1547,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z4052 u42 42)⟩,⟨(R u71 Z720 71),Z1850,Z3437,(R u71 Z720 71)⟩,⟨Z1004,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3824,Z1004⟩⟩,⟨⟨(R u71 Z313 71),(R Z1348 u59 59),Z2690,Z3978⟩,⟨Z557,Z1572,Z3247,(R Z4086 u56 56)⟩,⟨(R u1 Z798 1),Z1958,Z3524,(R u1 Z798 1)⟩,⟨(R u70 Z1095 70),Z2311,Z3873,(R u70 Z1095 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1118 7),(R Z2327 u125 125),Z3879⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R Z1373 u92 92) u123 123),Z2739,Z3983⟩,⟨(R Z578 u92 92),(R u96 Z1621 96),(R Z3261 u125 125),(R Z4108 u53 53)⟩,⟨(R u65 Z826 65),(R u7 Z1976 7),Z3564,(R u65 Z826 65)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1158,(R u48 (R u43 Z2389 43) 48),Z3907⟩,⟨(R u65 Z396 65),(R Z1451 u61 61),Z2841,Z4009⟩,⟨(R Z628 u69 69),(R (R Z1715 u38 38) u42 42),Z3331,(R Z4162 u56 56)⟩,⟨(R Z921 u51 51),Z2038,Z3635,(R Z921 u51 51)⟩⟩,⟨⟨(R (R (R u6 (R Z264 u5 5) 6) u22 22) u38 38),(R u57 Z1229 57),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3934⟩,⟨Z460,(R u62 Z1500 62),(R u57 Z2927 57),Z4033⟩,⟨Z686,(R (R Z1825 u44 44) u52 52),Z3386,Z686⟩,⟨(R Z975 u52 52),Z2158,Z3758,(R Z975 u52 52)⟩⟩,⟨⟨(R u7 Z296 7),(R (R Z1317 u92 92) u122 122),(R (R u115 Z2642 115) u123 123),(R Z3957 u42 42)⟩,⟨Z512,(R Z1555 u32 32),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4062⟩,⟨(R u71 Z730 71),Z1881,Z3470,(R u71 Z730 71)⟩,⟨Z1037,Z2269,Z3837,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1127 7),(R u62 Z2339 62),Z3883⟩,⟨(R u71 (R u70 Z344 70) 71),Z1379,(R (R Z2751 u118 118) u125 125),Z3987⟩,⟨Z596,(R u96 (R Z1634 u92 92) 96),(R u96 Z3297 96),(R Z4114 u42 42)⟩,⟨(R u65 Z835 65),(R u71 Z1991 71),Z3570,(R u65 Z835 65)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1196,Z2396,Z3911⟩,⟨(R u65 Z405 65),Z1462,Z2846,Z4015⟩,⟨(R u6 Z644 6),(R (R Z1744 u97 97) u114 114),Z3341,(R u6 Z644 6)⟩,⟨(R u115 Z928 115),(R Z2059 u112 112),Z3656,(R u115 Z928 115)⟩⟩,⟨⟨(R u70 Z274 70),(R u121 Z1252 121),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3940⟩,⟨Z472,(R u96 Z1510 96),(R u121 Z2943 121),(R Z4043 u53 53)⟩,⟨(R u7 Z697 7),Z1832,Z3415,(R u7 Z697 7)⟩,⟨Z981,(R Z2166 u122 122),Z3763,Z981⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1321 u92 92) u122 122),(R (R u115 Z2646 115) u123 123),(R Z3969 u53 53)⟩,⟨Z528,(R u96 Z1564 96),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R Z4072 u53 53)⟩,⟨(R u48 Z746 48),(R (R Z1901 u69 69) u97 97),Z3501,(R u48 Z746 48)⟩,⟨Z1045,(R Z2297 u61 61),Z3860,Z1045⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u71 Z1144 71),(R (R Z2379 u112 112) u126 126),Z3898⟩,⟨(R u1 Z373 1),Z1389,(R u115 Z2833 115),(R Z3993 u42 42)⟩,⟨Z610,(R u96 (R Z1638 u92 92) 96),Z3317,(R Z4122 u42 42)⟩,⟨(R u50 Z860 50),(R u71 Z2000 71),Z3589,(R u50 Z860 50)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1204 96),Z2424,(R Z3918 u42 42)⟩,⟨Z421,(R Z1477 u125 125),Z2856,Z4020⟩,⟨(R u6 Z653 6),(R Z1769 u51 51),Z3373,(R u6 Z653 6)⟩,⟨(R u115 Z937 115),(R u57 (R u43 Z2078 43) 57),Z3718,(R u115 Z937 115)⟩⟩,⟨⟨(R u70 Z278 70),(R u121 Z1260 121),(R u121 (R u115 Z2525 115) 121),Z3945⟩,⟨(R u43 Z484 43),(R u96 Z1519 96),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4048⟩,⟨(R u7 Z704 7),Z1839,Z3425,(R u7 Z704 7)⟩,⟨(R Z1001 u92 92),(R u43 Z2185 43),Z3818,(R Z1001 u92 92)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1344 u59 59),(R u115 Z2681 115),Z3973⟩,⟨(R Z551 u44 44),(R u96 Z1569 96),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4079 u42 42)⟩,⟨(R Z787 u112 112),(R u70 Z1944 70),Z3510,(R Z787 u112 112)⟩,⟨(R u70 Z1086 70),(R Z2302 u61 61),Z3864,(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1152 71),(R u48 Z2385 48),Z3903⟩,⟨(R u1 Z383 1),Z1428,(R u115 Z2837 115),(R Z4005 u53 53)⟩,⟨Z619,(R u1 Z1655 1),Z3321,Z4139⟩,⟨(R Z896 u114 114),Z2005,Z3606,(R Z896 u114 114)⟩⟩,⟨⟨Z187,(R u57 Z1220 57),(R (R Z2433 u107 107) u112 112),(R Z3930 u53 53)⟩,⟨Z450,Z1481,(R Z2908 u118 118),(R Z4028 u56 56)⟩,⟨(R u70 Z670 70),Z1800,Z3380,(R u70 Z670 70)⟩,⟨Z951,(R u121 Z2096 121),Z3735,Z951⟩⟩,⟨⟨(R u7 Z286 7),(R Z1291 u58 58),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3949⟩,⟨Z495,Z1549,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4054⟩,⟨(R u71 Z723 71),Z1851,Z3441,(R u71 Z723 71)⟩,⟨(R (R (R Z1027 u5 5) u22 22) u53 53),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3825,(R (R (R Z1027 u5 5) u22 22) u53 53)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1365,Z2691,Z3979⟩,⟨Z560,Z1573,Z3257,Z4087⟩,⟨(R u1 Z802 1),(R u7 Z1965 7),Z3545,(R u1 Z802 1)⟩,⟨(R u70 Z1097 70),Z2317,Z3874,(R u70 Z1097 70)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
