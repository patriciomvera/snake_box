import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2473639 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424567) (lf 286725) (lf 286725)) (node (lf 127004935774371) (lf 123159932829786) (lf 127004935774371) (lf 127004935774371)) (lf 105015844126878) (lf 140752589668512)) (node (node (lf 1433745) (lf 3375473) (lf 1433745) (lf 1433745)) (lf 15906218149) (lf 5436416071) (lf 8389501035)) (node (node (lf 101715631349909) (lf 1105937) (lf 101715631349909) (lf 101715631349909)) (lf 11363464594523139899412) (lf 8781650092566125297862) (lf 132507057856721)) (node (node (lf 14966579351) (lf 119856968712216) (lf 14966579351) (lf 14966579351)) (lf 104466222637226) (lf 991257) (lf 3227907))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 128104447402149) (lf 136355146301546) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728433) (lf 195720318058532)) (node (node (lf 1450129) (lf 3473785) (lf 1450129) (lf 1450129)) (lf 16040468655) (lf 58829979623499) (lf 139104127639757)) (node (node (lf 10404368998033204142098) (lf 14630469639) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149973103722518) (lf 132505178579145) (lf 679987)) (node (node (lf 106113677893785) (lf 131952670539816) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 12765561280206010400794) (lf 3260685))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (lf 58827831861283) (lf 111063963566275) (lf 132506789404873)) (node (node (lf 46732801122323) (lf 1187845) (lf 46732801122323) (lf 46732801122323)) (lf 91882494582086001678942224) (lf 1679437) (lf 7584210991)) (node (node (lf 2214830101) (lf 11274616849) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 5704933397) (lf 141304224653501)) (node (node (lf 11208532131) (lf 116560715481146) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 68725987057749) (lf 3195163))) (node (node (node (lf 1417361) (lf 3457381) (lf 1417361) (lf 1417361)) (lf 3020251173) (lf 954875284611965060) (lf 61030076801067)) (node (node (lf 7822230220957683957892) (lf 14228168788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8855301943827363070096) (lf 7449747535) (lf 1080995317645164718)) (node (node (lf 4228128799) (lf 15435874321) (lf 4228128799) (lf 4228128799)) (lf 136901614182553) (lf 680007) (lf 141304224686305)) (node (node (lf 99517413531813) (lf 138551351017536) (lf 99517413531813) (lf 99517413531813)) (lf 4362592315) (lf 778271) (lf 3522857)))) (node (node (node (node (lf 548883) (lf 3391803) (lf 548883) (lf 548883)) (node (lf 1035920284480454790) (lf 136354072559706) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 11806208975238779568160) (lf 843875)) (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (lf 3288719403) (lf 128106595147973) (lf 68726792478765)) (node (node (lf 720660063086346376) (lf 11274616839) (lf 720660063086346376) (lf 720660063086346376)) (lf 103366442524836) (lf 62128917192783) (lf 141303419314385)) (node (node (lf 35736342749209) (lf 131951596797976) (lf 35736342749209) (lf 35736342749209)) (lf 104466155389082) (lf 8120868937) (lf 3350935))) (node (node (node (lf 565253) (lf 3227975) (lf 565253) (lf 565253)) (node (lf 101716705222793) (lf 138555109113976) (lf 101716705222793) (lf 101716705222793)) (lf 7121298999747529801888) (lf 1612349146651181126)) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 12175328513094859710530) (lf 1135039063399416012)) (node (node (lf 120409073885339) (lf 15435874311) (lf 120409073885339) (lf 120409073885339)) (lf 3825639465) (lf 8855446076609906966672) (lf 2039929)) (node (node (lf 7084274890716363292816) (lf 105565196386356) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810925) (lf 122060489179290) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 3440987) (lf 110512261243017) (lf 110512261243017)) (lf 102816082665643) (lf 5704818755) (lf 128108608430249)) (node (node (lf 83418980732527781374738436) (lf 10201636888) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849709) (lf 6241787981) (lf 7449927759)) (node (node (lf 6241361941) (lf 12482723857) (lf 6241361941) (lf 6241361941)) (lf 66524816023593) (lf 6241820741) (lf 16980476092)) (node (node (lf 1351717) (lf 128655343566906) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 68725718556701) (lf 3211553))) (node (node (node (lf 1679517) (lf 3424615) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 6912794691) (lf 13355929156955920744490)) (node (node (lf 188435) (lf 15033475168) (lf 188435) (lf 188435)) (lf 3557187603) (lf 7449731143) (lf 1657386792662171728)) (node (node (lf 6375596059) (lf 16107044881) (lf 6375596059) (lf 6375596059)) (lf 1116994424494424216) (lf 6376022087) (lf 141303956250817)) (node (node (lf 810742502000967812) (lf 126457259802696) (lf 810742502000967812) (lf 810742502000967812)) (lf 4362592303) (lf 122610177917086) (lf 3260715)))) (node (node (node (node (lf 1597573) (lf 3195197) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 131956428636256) (lf 31338833174565) (lf 31338833174565)) (lf 106115691389105) (lf 7181492323)) (node (node (lf 927837191354318982) (lf 3473779) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243499) (lf 128107132035209) (lf 68727060930637)) (node (node (lf 828750302635262088) (lf 12482723847) (lf 828750302635262088) (lf 828750302635262088)) (lf 846777897163456660) (lf 101553310987325458780586000) (lf 9445818464107210014928)) (node (node (lf 53330676293657) (lf 102265856147496) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026781) (lf 6510157849) (lf 3547567))) (node (node (node (lf 1613957) (lf 3342667) (lf 1613957) (lf 1613957)) (lf 8560118009301034123428) (lf 9445602264933327044768) (lf 16040927463)) (node (node (lf 82814444134824463330082835) (lf 3441021) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 129206375243971) (lf 1135039063399170220)) (node (node (lf 120409073868947) (lf 16107044871) (lf 120409073868947) (lf 120409073868947)) (lf 4362543129) (lf 5704933395) (lf 16712016057)) (node (node (lf 2617548835) (lf 123157382692916) (lf 2617548835) (lf 2617548835)) (lf 106115557187765) (lf 122060489179290) (lf 3326223))) (node (node (node (lf 237585) (lf 3277149) (lf 237585) (lf 237585)) (lf 129205167038635) (lf 97926090784102505085681668) (lf 136904835670185)) (node (node (lf 117108525670547) (lf 12080685108) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766697) (lf 14027432139) (lf 132507192090831)) (node (node (lf 12684861595) (lf 13422362641) (lf 12684861595) (lf 12684861595)) (lf 106115288703129) (lf 12544200348022960848916) (lf 901182)) (node (node (lf 29140078370853) (lf 109964048269376) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 6510338139) (lf 3227941))) (node (node (node (lf 385041) (lf 3359083) (lf 385041) (lf 385041)) (lf 11879686315) (lf 127007083520195) (lf 130857723322570)) (node (node (lf 86871620378758) (lf 15704563818) (lf 86871620378758) (lf 86871620378758)) (lf 3959840803) (lf 14966989007) (lf 141303419363565)) (node (node (lf 10805829787) (lf 16912449553) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051498) (lf 696393) (lf 1157563659344281792)) (node (node (lf 56627600613411) (lf 138551887888456) (lf 56627600613411) (lf 56627600613411)) (lf 4228341791) (lf 53332555735073) (lf 3309873)))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145800) (lf 131956831289446) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744801) (lf 6644342821)) (node (node (lf 401425) (lf 3375481) (lf 401425) (lf 401425)) (lf 7449600047) (lf 1044945627757707400) (lf 110016824881924623630434348)) (node (node (lf 50031738724379) (lf 13422362631) (lf 50031738724379) (lf 50031738724379)) (lf 4228177943) (lf 123709085573321) (lf 9445818464106941382832)) (node (node (lf 123705863954589) (lf 119858042454056) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 52233044189211) (lf 3227913))) (node (node (node (lf 319495) (lf 3391829) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 6644359235) (lf 131407143297191)) (node (node (lf 84672462880915) (lf 3383707) (lf 84672462880915) (lf 84672462880915)) (lf 62125695672361) (lf 129207314800843) (lf 62129856929871)) (node (node (lf 2214830107) (lf 16912449543) (lf 2214830107) (lf 2214830107)) (lf 8120639513) (lf 6107586627) (lf 208915598770268)) (node (node (lf 3422871587) (lf 136351522422836) (lf 3422871587) (lf 3422871587)) (lf 103916399665325) (lf 68725718605909) (lf 3195157))) (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (lf 129205167022243) (lf 117111747322053) (lf 1117020816129196200)) (node (node (lf 117110136316053) (lf 12885991488) (lf 117110136316053) (lf 117110136316053)) (lf 7084346957107568115856) (lf 15906513101) (lf 131407411994831)) (node (node (lf 846764701413228692) (lf 14630469649) (lf 846764701413228692) (lf 846764701413228692)) (lf 136901614280857) (lf 14295793812) (lf 7382745150)) (node (node (lf 88253503491431971867082756) (lf 126456722931776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298010295745849426076) (lf 778331) (lf 3375401))) (node (node (node (lf 385055) (lf 3162479) (lf 385055) (lf 385055)) (lf 11879686309) (lf 1035941177416278150) (lf 1941613)) (node (node (lf 2214797335) (lf 16644087928) (lf 2214797335) (lf 2214797335)) (lf 33538930286613) (lf 16040714443) (lf 132507192074417)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 991329) (lf 3162371)) (node (node (lf 6912532515) (lf 128657088397396) (lf 6912532515) (lf 6912532515)) (lf 106115691405471) (lf 141302345490593) (lf 3473717))))) (node (node (node (node (node (lf 155655) (lf 3473719) (lf 155655) (lf 155655)) (node (lf 127005338443943) (lf 126458467762266) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 1153045214564843680)) (node (node (lf 1695889) (lf 3408241) (lf 1695889) (lf 1695889)) (lf 15906349229) (lf 5436416069) (lf 7315742797)) (node (node (lf 101715094446217) (lf 1187975) (lf 101715094446217) (lf 101715094446217)) (lf 11363464596172608667668) (lf 1712209) (lf 141303419347153)) (node (node (lf 14966841503) (lf 123155503644696) (lf 14966841503) (lf 14966841503)) (lf 104466222637210) (lf 6510256201) (lf 3260675))) (node (node (node (lf 73733) (lf 3195205) (lf 73733) (lf 73733)) (node (lf 128104984289447) (lf 138554169589866) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728417) (lf 1892455)) (node (node (lf 1712273) (lf 3506553) (lf 1712273) (lf 1712273)) (lf 11745452199) (lf 50033081278531) (lf 139104127639725)) (node (node (lf 102815008792731) (lf 14630838362) (lf 102815008792731) (lf 102815008792731)) (lf 1396149972701069334) (lf 132506252353741) (lf 203416228479026)) (node (node (lf 123705863938201) (lf 136350717116456) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311925) (lf 12765570287405265141786) (lf 3293453))) (node (node (node (lf 1630343) (lf 3539287) (lf 1630343) (lf 1630343)) (lf 10994520702001000833058) (lf 1613893) (lf 132506789404841)) (node (node (lf 29139004497941) (lf 1089553) (lf 29139004497941) (lf 29139004497941)) (lf 91882494649641645491191824) (lf 5167996997) (lf 7449960551)) (node (node (lf 4093911069) (lf 11275477032) (lf 4093911069) (lf 4093911069)) (lf 66524279119913) (lf 51132995625029) (lf 17181941996)) (node (node (lf 11476967587) (lf 119859250413626) (lf 11476967587) (lf 11476967587)) (lf 106115557138605) (lf 68725987057741) (lf 3244315))) (node (node (node (lf 1679505) (lf 3539301) (lf 1679505) (lf 1679505)) (lf 7315234859) (lf 1630279) (lf 61030076604459)) (node (node (lf 1237015) (lf 14630469637) (lf 1237015) (lf 1237015)) (lf 434227) (lf 6375989323) (lf 1076488969238724782)) (node (node (lf 6375612447) (lf 15436226662) (lf 6375612447) (lf 6375612447)) (lf 864792845361676440) (lf 778311) (lf 141304224686273)) (node (node (lf 6641602578041397330052) (lf 116561655005256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592303) (lf 123710025195727) (lf 3162411)))) (node (node (node (node (lf 9518817198302440767492) (lf 3440955) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035923583082487942) (lf 138553095848026) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 11806208975238511067168) (lf 876643)) (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 110514274869385) (lf 8389533805)) (node (node (lf 828750302635278484) (lf 11275395112) (lf 828750302635278484) (lf 828750302635278484)) (lf 103366442524820) (lf 62127843418185) (lf 141303419314353)) (node (node (lf 53330676293663) (lf 136349643374616) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 5704851481) (lf 3416479))) (node (node (node (lf 1122437) (lf 3162443) (lf 1122437) (lf 1122437)) (lf 128105521225897) (lf 9445602264933595545776) (lf 1612349146651181094)) (node (node (lf 5570207763) (lf 3375485) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 120410416455883) (lf 1135039063399415980)) (node (node (lf 102815008776339) (lf 15436144742) (lf 102815008776339) (lf 102815008776339)) (lf 3825639449) (lf 696403) (lf 25233924152)) (node (node (lf 8264866511433774596240) (lf 109963242962996) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570810909) (lf 14899962010) (lf 3244303))) (node (node (node (lf 6198790635083801870468) (lf 3490139) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204361732267) (lf 5167980613) (lf 136905372803273)) (node (node (lf 86321931657363) (lf 11274616837) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 6241755205) (lf 7449927727)) (node (node (lf 6241624093) (lf 12483436602) (lf 6241624093) (lf 6241624093)) (lf 66524816023577) (lf 6241820693) (lf 140754468831420)) (node (node (lf 29139809902627) (lf 131953878499386) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472861) (lf 105180088500219139439820828) (lf 3277089))) (node (node (node (lf 1679533) (lf 3457383) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 6912860231) (lf 131407546245323)) (node (node (lf 253975) (lf 15435874309) (lf 253975) (lf 253975)) (lf 483379) (lf 7449862223) (lf 1657386792662171696)) (node (node (lf 4228112407) (lf 16107315312) (lf 4228112407) (lf 4228112407)) (lf 1116998273120665752) (lf 6376022039) (lf 141303956119745)) (node (node (lf 810742502202318980) (lf 128656283091016) (lf 810742502202318980) (lf 810742502202318980)) (lf 4362592287) (lf 1843297) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 136354475212896) (lf 31339370061863) (lf 31339370061863)) (lf 106115691389089) (lf 6913024035)) (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 1044949476249747652) (lf 68727060930605)) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (lf 3825623063) (lf 101553901283135817486237712) (lf 9445818464107210014896)) (node (node (lf 87045020344130017658339344) (lf 105564391079976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311931) (lf 8120967193) (lf 3383707))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 9445602263833815416992) (lf 15638257831)) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 129207314784459) (lf 1957999)) (node (node (lf 837756402579759250) (lf 16107233392) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120705081) (lf 745555) (lf 140754200363192)) (node (node (lf 2885984291) (lf 126455917625396) (lf 2885984291) (lf 2885984291)) (lf 106115557187757) (lf 53332555817045) (lf 3391763))) (node (node (node (lf 368657) (lf 3342685) (lf 368657) (lf 368657)) (lf 102816082649251) (lf 112713432342723) (lf 1117024664621465800)) (node (node (lf 117110136283283) (lf 12482723845) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833321) (lf 13758980293) (lf 132507192090799)) (node (node (lf 10805813397) (lf 13422960712) (lf 10805813397) (lf 10805813397)) (lf 136902151184565) (lf 1745092) (lf 770110)) (node (node (lf 3020234789) (lf 116561118134336) (lf 3020234789) (lf 3020234789)) (lf 9298023808194401697964) (lf 794719) (lf 3211559))) (node (node (node (lf 647185) (lf 3391851) (lf 647185) (lf 647185)) (lf 11611234469) (lf 127007486189767) (lf 130857723322538)) (node (node (lf 86871553228934) (lf 16107044869) (lf 86871553228934) (lf 86871553228934)) (lf 1482805) (lf 16040730831) (lf 132507192107217)) (node (node (lf 10805829783) (lf 16912621692) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051482) (lf 991317) (lf 1157563659344150720)) (node (node (lf 3154452519) (lf 119860995244116) (lf 3154452519) (lf 3154452519)) (lf 516143) (lf 12986944728738600452128) (lf 3375413)))) (node (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218129416) (lf 136354877866086) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115557171361) (lf 195720318304324)) (node (node (lf 663569) (lf 3408249) (lf 663569) (lf 663569)) (lf 11879702699) (lf 1044949476249747592) (lf 139104396091627)) (node (node (lf 50031738740763) (lf 13422878792) (lf 50031738740763) (lf 50031738740763)) (lf 1396149973103820838) (lf 132505178595529) (lf 9445818463007429755056)) (node (node (lf 106113677910169) (lf 123156577386536) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 51133398278171) (lf 3178765))) (node (node (node (lf 581639) (lf 3424597) (lf 581639) (lf 581639)) (lf 1400875) (lf 13356277955) (lf 15503777959)) (node (node (lf 1220629) (lf 1105925) (lf 1220629) (lf 1220629)) (lf 62126769446957) (lf 129207314768067) (lf 62129856929839)) (node (node (lf 1946378261) (lf 16912539772) (lf 1946378261) (lf 1946378261)) (lf 35737953542185) (lf 6107586579) (lf 208915598770236)) (node (node (lf 6644097059) (lf 138550545711156) (lf 6644097059) (lf 6644097059)) (lf 103916399665309) (lf 51133398294557) (lf 3227925))) (node (node (node (lf 630829) (lf 3375461) (lf 630829) (lf 630829)) (lf 837765199746654370) (lf 918844288368394372) (lf 1117024664621220008)) (node (node (lf 117110136348821) (lf 13422362629) (lf 117110136348821) (lf 117110136348821)) (lf 8855234388183685070992) (lf 15906480325) (lf 131407411994799)) (node (node (lf 1302559) (lf 14630920282) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 14295793812) (lf 141304224751857)) (node (node (lf 95119098552483) (lf 128655746220096) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808193998979228) (lf 6376087631) (lf 3408169))) (node (node (node (lf 647199) (lf 3285391) (lf 647199) (lf 647199)) (lf 12685025453) (lf 1035941177349128326) (lf 7584194667)) (node (node (lf 18143619751945) (lf 16912449541) (lf 18143619751945) (lf 18143619751945)) (lf 11363464596172608782372) (lf 14966972615) (lf 141303419363537)) (node (node (lf 12819095707) (lf 105563317338136) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 794649) (lf 3187075)) (node (node (lf 6912598055) (lf 131955623329876) (lf 6912598055) (lf 6912598055)) (lf 105565935583406) (lf 141302345375905) (lf 3522869))))) (node (node (node (node (node (lf 286727) (lf 3522871) (lf 286727) (lf 286727)) (node (lf 127005338427555) (lf 128657491050586) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260913) (lf 1153045214564843680)) (node (node (lf 1302663) (lf 3441009) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 44535120437257) (lf 7315742765)) (node (node (lf 101715631349897) (lf 10200743943) (lf 101715631349897) (lf 101715631349897)) (lf 103916265447573) (lf 62127843434573) (lf 141303419347121)) (node (node (lf 8191210140627843104918) (lf 126454038577176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 8120967253) (lf 3293443))) (node (node (node (lf 172037) (lf 3227973) (lf 172037) (lf 172037)) (node (lf 128105521160359) (lf 136355548954736) (lf 128105521160359) (lf 128105521160359)) (lf 106115288670369) (lf 61029808365639)) (node (node (lf 1204243) (lf 3539321) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 58829979607107) (lf 139104396091597)) (node (node (lf 120407194837147) (lf 15033171975) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 132506252353737) (lf 2040039)) (node (node (lf 123708011454621) (lf 138549740404776) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311917) (lf 122610245001371) (lf 3326221))) (node (node (node (lf 40134926082057) (lf 3359067) (lf 40134926082057) (lf 40134926082057)) (lf 10994736874783114616866) (lf 4899512387) (lf 136904835915977)) (node (node (lf 46732801155093) (lf 1187973) (lf 46732801155093) (lf 46732801155093)) (lf 91882494649641645356941328) (lf 6241755211) (lf 7449960527)) (node (node (lf 6241394717) (lf 12080021521) (lf 6241394717) (lf 6241394717)) (lf 66524279119897) (lf 51132995624981) (lf 140754468831420)) (node (node (lf 11476983971) (lf 123157785346106) (lf 11476983971) (lf 11476983971)) (lf 106115557138589) (lf 68725987057693) (lf 3277083))) (node (node (node (lf 1286277) (lf 3359079) (lf 1286277) (lf 1286277)) (lf 3288703013) (lf 56629748359235) (lf 13355938164705535475786)) (node (node (lf 2080579607) (lf 14630821978) (lf 2080579607) (lf 2080579607)) (lf 3959857203) (lf 7449731147) (lf 1974385)) (node (node (lf 2080595991) (lf 15704342545) (lf 2080595991) (lf 2080595991)) (lf 1116998273120764072) (lf 778263) (lf 141304224555201)) (node (node (lf 774711505958748292) (lf 119860189937736) (lf 774711505958748292) (lf 774711505958748292)) (lf 4362592287) (lf 123710025195679) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 126458870415456) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 11806208974138999439392) (lf 811075)) (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 128107132035269) (lf 7584194637)) (node (node (lf 828746454143238280) (lf 12080021511) (lf 828746454143238280) (lf 828746454143238280)) (lf 101167217803412) (lf 62128917192781) (lf 132506789224625)) (node (node (lf 35736342732825) (lf 138548666662936) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 8120868889) (lf 3449251))) (node (node (node (lf 1220741) (lf 3195211) (lf 1220741) (lf 1220741)) (lf 128104984289417) (lf 9445602264933595545760) (lf 1612345298024710182)) (node (node (lf 1812127763) (lf 3391869) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 129206509478091) (lf 1080994218401956012)) (node (node (lf 120407194820755) (lf 15704342535) (lf 120407194820755) (lf 120407194820755)) (lf 8120639541) (lf 6107603027) (lf 17249018089)) (node (node (lf 8265006124671624773776) (lf 116560312827956) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 95507501207548606221221916) (lf 122060489179290) (lf 3260687))) (node (node (node (lf 7379382255801213173892) (lf 3178845) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102815948431523) (lf 5704851525) (lf 136905372803241)) (node (node (lf 99516071190675) (lf 11275378728) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849705) (lf 7315497029) (lf 110620845065368920025317422)) (node (node (lf 10805813403) (lf 12885426193) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 5704818709) (lf 7449862207)) (node (node (lf 2751766563) (lf 136351925076026) (lf 2751766563) (lf 2751766563)) (lf 139100905971885) (lf 105181121531399715324264476) (lf 3391779))) (node (node (node (lf 918828892453732484) (lf 3506535) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234853) (lf 98531217785703672605851654) (lf 130307900137643)) (node (node (lf 87421443301523) (lf 15436128358) (lf 87421443301523) (lf 87421443301523)) (lf 417827) (lf 14027448523) (lf 1657386792661942320)) (node (node (lf 6375596055) (lf 16643981329) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 1540282755110715414) (lf 141303419248833)) (node (node (lf 1368103) (lf 131954818023496) (lf 1368103) (lf 1368103)) (lf 516155) (lf 6510338141) (lf 3178801)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145828) (lf 138553498501216) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197744825) (lf 7181459523)) (node (node (lf 139273) (lf 3539315) (lf 139273) (lf 139273)) (lf 4228243495) (lf 936859236700815496) (lf 8389501005)) (node (node (lf 32437673631771) (lf 12885426183) (lf 32437673631771) (lf 32437673631771)) (lf 4228325399) (lf 114912858317001) (lf 8892402629997261095088)) (node (node (lf 87046200935750735069642768) (lf 109962437656616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504365) (lf 8120770585) (lf 3178761))) (node (node (node (lf 73735) (lf 3211601) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 5033730115) (lf 16040911047)) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 120410416439491) (lf 62129856929895)) (node (node (lf 981871590655615122) (lf 16643981319) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825541145) (lf 680003) (lf 2072701)) (node (node (lf 3422855203) (lf 128654940913716) (lf 3422855203) (lf 3422855203)) (lf 106115557187741) (lf 68725987057755) (lf 3473683))) (node (node (node (lf 630801) (lf 3318163) (lf 630801) (lf 630801)) (lf 129204361715875) (lf 117111478853827) (lf 1117024664621465768)) (node (node (lf 99516339658901) (lf 12483338298) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 15906480331) (lf 132507192058063)) (node (node (lf 12684894365) (lf 14227767313) (lf 12684894365) (lf 12684894365)) (lf 101716973658265) (lf 14295793812) (lf 7382745150)) (node (node (lf 3557105701) (lf 119859653066816) (lf 3557105701) (lf 3557105701)) (lf 9298023808194401697948) (lf 6510338127) (lf 3227943))) (node (node (node (lf 253959) (lf 3457387) (lf 253959) (lf 253959)) (lf 12684992683) (lf 927851487757353094) (lf 129758144315562)) (node (node (lf 1253401) (lf 16107217008) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 13893198023) (lf 141303419363561)) (node (node (lf 12819112095) (lf 92369177608216) (lf 12819112095) (lf 12819112095)) (lf 11584825526706189451290) (lf 696345) (lf 1157563658807279808)) (node (node (lf 56628003282983) (lf 123159530176596) (lf 56628003282983) (lf 56628003282983)) (lf 516127) (lf 141302345490641) (lf 3391797)))) (node (node (node (node (lf 1597603) (lf 3522881) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 138553901154406) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728441) (lf 195720318304292)) (node (node (lf 1187977) (lf 3424633) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 1044949476249731208) (lf 132507057873101)) (node (node (lf 50031738707987) (lf 14227767303) (lf 50031738707987) (lf 50031738707987)) (lf 1396149973103820822) (lf 132506252353743) (lf 811091)) (node (node (lf 123705863954585) (lf 126455112319016) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 12765570287955625001034) (lf 3195149))) (node (node (node (lf 1122439) (lf 3359063) (lf 1122439) (lf 1122439)) (lf 58827831877675) (lf 13624713411) (lf 1071984270166769830)) (node (node (lf 29138736029715) (lf 1089543) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446953) (lf 981897982156300482) (lf 7584211047)) (node (node (lf 4093878299) (lf 10200743953) (lf 4093878299) (lf 4093878299)) (lf 35737953542169) (lf 1744981) (lf 208915598639164)) (node (node (lf 6644129827) (lf 105565599039546) (lf 6644129827) (lf 6644129827)) (lf 139100906021045) (lf 68725718605901) (lf 3277077))) (node (node (node (lf 9887797121271134814212) (lf 3391845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053937981860438178) (lf 954873085387358340) (lf 1925227)) (node (node (lf 6641530511650192507012) (lf 13422862408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827497320592) (lf 1062963875027697860) (lf 1080995317913796814)) (node (node (lf 2214846491) (lf 15033171985) (lf 2214846491) (lf 2214846491)) (lf 136902151184553) (lf 14295793812) (lf 141304224751841)) (node (node (lf 99517145063587) (lf 131954281152576) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 6376087583) (lf 3424553))) (node (node (node (lf 9961593105864873607174) (lf 3309935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906250925) (lf 1646665) (lf 68727060930667)) (node (node (lf 2214797333) (lf 16912523388) (lf 2214797333) (lf 2214797333)) (lf 11363464596172608782356) (lf 16040714439) (lf 132507191877809)) (node (node (lf 14966579355) (lf 109961363914776) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 991305) (lf 3195139)) (node (node (lf 88859811084653856798556166) (lf 136353669906516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105565935583390) (lf 140752589668560) (lf 3359031))))) (node (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 783718705347707014) (lf 131956025983066) (lf 783718705347707014) (lf 783718705347707014)) (lf 11806208975238779568176) (lf 140752589553824)) (node (node (lf 1433735) (lf 3457393) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 4899512329) (lf 68726792478797)) (node (node (lf 6789122479188201341064) (lf 10201653272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 62127843434569) (lf 132507057660081)) (node (node (lf 1318945) (lf 128653061865496) (lf 1318945) (lf 1318945)) (lf 103366643761306) (lf 6510256153) (lf 3326211))) (node (node (node (lf 303109) (lf 3342661) (lf 303109) (lf 303109)) (node (lf 128104984289445) (lf 138554572243056) (lf 128104984289445) (lf 128104984289445)) (lf 141300197630113) (lf 61029808136231)) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 12175256455500821782594) (lf 139104396091565)) (node (node (lf 102814874558611) (lf 15033491552) (lf 102814874558611) (lf 102814874558611)) (lf 4362543157) (lf 8855378520966094717072) (lf 2031846)) (node (node (lf 123708011454617) (lf 102266661453876) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311901) (lf 14899962058) (lf 3162383))) (node (node (node (lf 79791760533807327459983364) (lf 3391835) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736881380318609451) (lf 5167947843) (lf 136904835915945)) (node (node (lf 46732801187861) (lf 10200743941) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783085) (lf 7315497035) (lf 7449960495)) (node (node (lf 4093878293) (lf 12080783412) (lf 4093878293) (lf 4093878293)) (lf 35737953443865) (lf 46734814781461) (lf 17181941948)) (node (node (lf 93469629776035) (lf 126456320278586) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472885) (lf 68725718556749) (lf 3178785))) (node (node (node (lf 1417373) (lf 3408231) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 6912811079) (lf 13355938164705535475754)) (node (node (lf 204823) (lf 15033171973) (lf 204823) (lf 204823)) (lf 3557187619) (lf 6375989319) (lf 62129856946257)) (node (node (lf 4228112411) (lf 15704662122) (lf 4228112411) (lf 4228112411)) (lf 1116998273120764056) (lf 581655) (lf 141303956250849)) (node (node (lf 810740302977712260) (lf 123158724870216) (lf 810740302977712260) (lf 810740302977712260)) (lf 532543) (lf 123160269275294) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3178813) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 128657893703776) (lf 1384489) (lf 1384489)) (lf 106115691421857) (lf 811043)) (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 128106595131529) (lf 7584194605)) (node (node (lf 828750302635278472) (lf 12080701492) (lf 828750302635278472) (lf 828750302635278472)) (lf 103366241058964) (lf 62128917192777) (lf 141303419117745)) (node (node (lf 53330676293661) (lf 98967321215016) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026797) (lf 8120967241) (lf 3482023))) (node (node (node (lf 1351813) (lf 3293515) (lf 1351813) (lf 1351813)) (lf 6789194545579406164104) (lf 9445602264933595480224) (lf 1612349146650951718)) (node (node (lf 5570256915) (lf 3416479) (lf 5570256915) (lf 5570256915)) (lf 8781505959783715651750) (lf 120410282221763) (lf 1135037413930401964)) (node (node (lf 120409073901723) (lf 15704580202) (lf 120409073901723) (lf 120409073901723)) (lf 4362543145) (lf 5704933443) (lf 17249018041)) (node (node (lf 1335331) (lf 119858847760436) (lf 1335331) (lf 1335331)) (lf 95509714830349899919622172) (lf 14698496154) (lf 3293455))) (node (node (node (lf 7379454313395251101828) (lf 3195229) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204227498147) (lf 5704884293) (lf 132506789159081)) (node (node (lf 117108257235091) (lf 12080021509) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607919) (lf 7315628109) (lf 132507192090855)) (node (node (lf 10537361557) (lf 12886089792) (lf 10537361557) (lf 10537361557)) (lf 106115288703145) (lf 51132995510293) (lf 901214)) (node (node (lf 3557072931) (lf 138550948364346) (lf 3557072931) (lf 3557072931)) (lf 139100905971869) (lf 1826911) (lf 3195173))) (node (node (node (lf 253969) (lf 3539303) (lf 253969) (lf 253969)) (lf 7315365933) (lf 113812943986883) (lf 131407411765419)) (node (node (lf 83573018345606) (lf 15704342533) (lf 83573018345606) (lf 83573018345606)) (lf 417811) (lf 14027448519) (lf 1657386792527724592)) (node (node (lf 6375858207) (lf 16644186232) (lf 6375858207) (lf 6375858207)) (lf 34638710399019) (lf 794709) (lf 1157563659344281824)) (node (node (lf 2751782947) (lf 136352864600136) (lf 2751782947) (lf 2751782947)) (lf 4228341807) (lf 53332690051153) (lf 3211569)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 10920724715757726105608) (lf 128658296356966) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691323553) (lf 7315677221)) (node (node (lf 270353) (lf 3252619) (lf 270353) (lf 270353)) (lf 7449468967) (lf 8560226109437932765320) (lf 8389500973)) (node (node (lf 32437539397651) (lf 12886007872) (lf 32437539397651) (lf 32437539397651)) (lf 3825524759) (lf 123709085573325) (lf 9445818464107209818288)) (node (node (lf 106113677910173) (lf 116559507521576) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 1794139) (lf 3211529))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 5033746499) (lf 16040911015)) (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 129206509461699) (lf 7584211051)) (node (node (lf 1286173) (lf 16644104312) (lf 1286173) (lf 1286173)) (lf 8120639529) (lf 679955) (lf 68726792364093)) (node (node (lf 2886000675) (lf 131953475846196) (lf 2886000675) (lf 2886000675)) (lf 139101174472891) (lf 51133398294605) (lf 3178773))) (node (node (node (lf 368669) (lf 3490145) (lf 368669) (lf 368669)) (lf 129205167055019) (lf 117111747289283) (lf 1080992019110232232)) (node (node (lf 117108525703317) (lf 12885426181) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607913) (lf 14027432133) (lf 132507192058031)) (node (node (lf 12684861589) (lf 14228267092) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 1745044) (lf 7382745150)) (node (node (lf 3557138469) (lf 123158187999296) (lf 3557138469) (lf 3557138469)) (lf 9298023808194401632412) (lf 6510338079) (lf 3309863))) (node (node (node (lf 385031) (lf 3342701) (lf 385031) (lf 385031)) (lf 15906218155) (lf 1035937878814244998) (lf 130857655943338)) (node (node (lf 18143619768329) (lf 16643981317) (lf 18143619768329) (lf 18143619768329)) (lf 33538930286629) (lf 14966972619) (lf 132507192074449)) (node (node (lf 14966595743) (lf 98966247473176) (lf 14966595743) (lf 14966595743)) (lf 11584834533905444192282) (lf 794697) (lf 1157561459784024256)) (node (node (lf 6912548903) (lf 126458065109076) (lf 6912548903) (lf 6912548903)) (lf 106115691405487) (lf 123710025113761) (lf 3424565)))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716168335525) (lf 131957099724906) (lf 101716168335525) (lf 101716168335525)) (lf 106115557105825) (lf 195719646969892)) (node (node (lf 1319057) (lf 3449251) (lf 1319057) (lf 1319057)) (lf 12819243183) (lf 1663051) (lf 132507057873069)) (node (node (lf 10404224882845128286226) (lf 14228185172) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396146674166186006) (lf 123709085556937) (lf 811059)) (node (node (lf 123708011454623) (lf 128654135607336) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977645) (lf 12765570287955625000986) (lf 3244301))) (node (node (node (lf 1237127) (lf 3408215) (lf 1237127) (lf 1237127)) (lf 58827831894059) (lf 13624729795) (lf 136905372803303)) (node (node (lf 29139004465171) (lf 139269) (lf 29139004465171) (lf 29139004465171)) (lf 91880723694654925561987088) (lf 1053955576194228418) (lf 7584211023)) (node (node (lf 6241361947) (lf 10201735192) (lf 6241361947) (lf 6241361947)) (lf 66524816023605) (lf 5704933445) (lf 1711436585126035516)) (node (node (lf 87650737709102135901454371) (lf 109963645616186) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021037) (lf 68725718605853) (lf 3162395))) (node (node (node (lf 1286289) (lf 3424613) (lf 1286289) (lf 1286289)) (lf 1417261) (lf 954875284410613892) (lf 59930565173291)) (node (node (lf 7822122132367603810436) (lf 14227767301) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855301943827497287824) (lf 6376005711) (lf 1080995317913796782)) (node (node (lf 2214846487) (lf 15033573472) (lf 2214846487) (lf 2214846487)) (lf 136902151184537) (lf 778323) (lf 141304224751809)) (node (node (lf 99517413499043) (lf 136352327729216) (lf 99517413499043) (lf 99517413499043)) (lf 4362592315) (lf 778319) (lf 3457321))) (node (node (node (lf 1302673) (lf 3342703) (lf 1302673) (lf 1302673)) (lf 12684992677) (lf 4899528773) (lf 62129722712141)) (node (node (lf 3825410069) (lf 139271) (lf 3825410069) (lf 3825410069)) (lf 11363446580124630417428) (lf 16040845519) (lf 141303419347177)) (node (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 598041) (lf 3219847)) (node (node (lf 96218610196643) (lf 138552693194836) (lf 96218610196643) (lf 96218610196643)) (lf 105565935485086) (lf 123709957996704) (lf 3408183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28ae4fe856f1425 0x28ac2b9857913e9 0xcb419989a89457 0x15e42be89e6945b) (w 0x28c606c8558945f 0x2262519c43d0ce1 0x1c8c395888b1172 0x28de3c688b0946b)) (q (w 0x1ea403e4a398e72 0x1df445487a89477 0x7ec51ec00b00fa 0x12d422041fb83f2) (w 0x29061d1873a947f 0xfb43a84a438d16 0x1a8c350806c948b 0x292645c87fc948f))) (q (q (w 0x229c3cd4a4b9132 0x2c526c05d0ef2 0x294625d8674949f 0x1e723bcc7790015) (w 0x295602e8a538efe 0xaa40e34a578f52 0xa0c26a806c94b3 0x291a52dc6730cee)) (q (w 0x75c5264a5d8782 0x1fd417e4a4d8016 0x39c18e4a5f8f16 0x298e3c7886094c3) (w 0xfe41c14a658c36 0x29a609885aa94cf 0x29ae1c181830b55 0x200c536c88910d5)))) (q (q (q (w 0x29c6457889a94df 0x110c30f4a7390ba 0x29de26a874294eb 0x1b253cc4d50b5d) (w 0x21c253dc4d504ee 0x1a0433248719172 0x19ec3334a7d8c16 0x96433b4a7f8c16)) (q (w 0x20ac45388209503 0x1df4306800a9043 0x14b4391477f8efe 0x2a16304861c9507) (w 0x2192543c44d0c3d 0x18b43f98a899172 0xb8c19481f705fe 0xb941cc82fa9517))) (q (q (w 0x1f1443d87e8951b 0x29c653887f48fd3 0x187a414c8971051 0x9417f4a8f8e3a) (w 0x1e4c4034a91804e 0x1f52549c371100f 0x222445047d5912e 0x2a5e304861e952b)) (q (w 0x2a6644d878b10ba 0x221254dc5b50e79 0x226254ec89d113e 0x298c3fc4a9f9512) (w 0x182417f861f1543 0x20e645788389547 0x226c45787f505fd 0x2a9e1e4806c954b))))) (q (q (q (q (w 0xbfc3fdc7910ff5 0x2a5654a87de9553 0x1d4a555c5250c09 0x1e2c4334aad8ba2) (w 0x2ac652487f2955f 0x1ff43c987d9042d 0x2ad62e787529567 0x1fe43c78861152d)) (q (w 0x22b2430c029004e 0x85c4654ab7915e 0x2aee22b85529573 0x1cf23c7c78f0fbd) (w 0x29b431547df8726 0xef41c14abd9142 0x2b0616b8430957f 0x2a12561c6bf0e9d))) (q (q (w 0x22a43e04ac58d16 0x1f409087a90f83 0x1d4c2758750958f 0x2b2e0c183fe9593) (w 0x2b363c6889d0e55 0x206a567c1f71195 0x1caa568c89d113e 0x2b563c98ad39132)) (q (w 0x22723dfc8a70f7d 0x216c54b478d8f1a 0x1ff445c881695af 0x2b6e22c855295b3) (w 0x1b256ec6bd0ea1 0x22bc42e4adf8d4e 0x2b8e45787f495c3 0x2ae2552caa50e55)))) (q (q (q (w 0x2ae601380230ca2 0x1d3a407c80f075d 0x2b8c40c4ae589c2 0x2ba6154809095cf) (w 0x1d4a575cae10fb5 0x1af43154aed8ba6 0x18b2578c60915df 0x18243144af38c12)) (q (w 0x1fda57bc6bd15eb 0x1a9456f4af9946e 0xa40138a9695bf 0x2bf657c873c95f7) (w 0x1d3a3eec89f0fb9 0x1e443f04aff8d92 0x2c061e387468fc3 0x2b4c3c9886515e5))) (q (q (w 0x2c0e098838895a7 0xbfa575caeb15f5 0x2bec4754b0585c6 0x2c261cc8372960f) (w 0x1e2603e87890f61 0x1ec61a782d70851 0x2b92585c3b10611 0x1a2c39d4ae589be)) (q (w 0x18a2587c393161b 0x2c4e3088b1188ce 0x23aa408c8a91021 0x2ae63228ab915d6) (w 0x86a575ca8910b5 0x3642ab4b15857a 0x2c661f38752962f 0x2b3c55c4b1b8aca)))))) (q (q (q (q (q (w 0x237c2b888db0ca2 0x1ccc3928b1711d6 0x2c5c46f4ab986b2 0x239c07388c70ade) (w 0x2b3e58d88d70ed6 0x2ae241ec8b91079 0x2ae607388c7159e 0xbfa567c5d31631)) (q (w 0x1c9447582e310c2 0x2ae44678027004a 0x2bac316486191ee 0x236c304846715f6) (w 0x1dac2b788e69573 0x2c5c46f8b1b11ae 0x23dc07388c7119e 0x1dac57688e695f7))) (q (q (w 0x2bec18a832711ae 0x1cca46bc86111ee 0x1af43ac4afb864a 0x236c32588f3163b) (w 0x2c5c46f85710aca 0x1c9447580e7118e 0x232c3288ab8963f 0xc5458f88cf0652)) (q (w 0x2bec39288eb062e 0xc5e47b886111ae 0x1e2c430c89b0e55 0x2ae61f3875091af) (w 0x2bb257dc68111dd 0x235c3fa4b1f87da 0x235e0ff82348feb 0x1c42590c57311bd)))) (q (q (q (w 0x2c62591c71b0542 0x1acc3a74b258b9e 0x2ca6450872a964f 0x2cae1ad81a7021d) (w 0x1a9403683cb0e8d 0x1802596c7430d4e 0xf2c5534b2f834a 0x2cb63b18b2c954f)) (q (w 0xf4e1ea806707a5 0xf5621e84d308bd 0x1d52415c8a71055 0x1284527475587c2) (w 0x167408c811d094a 0x90611e82410b3e 0x1b343d7885510f9 0x28e442f4b3180fa))) (q (q (w 0xbf259ac61b1667 0xe8c39e4b37818a 0x2cee34087389673 0x2cf61ee838b085d) (w 0xe023bcc77b0ef1 0x113430d477b87ba 0x227651c889c967f 0xbea3cdc79b00b9)) (q (w 0x28e619f82e5071a 0xbf25a0c38d0811 0xf942054b438186 0x1b0c55c418b8316) (w 0x2d1e171831c968b 0x1f25a4c0e7063d 0x22a43be4a5794ae 0x182c33d861a8efb))))) (q (q (q (q (w 0x2d3617587229697 0x18b25a7c6810e75 0x19e43a44b5183ee 0x2d56221855a96a7) (w 0xc725abc5c10e71 0x1de25acc0e707be 0x112c30d4b5b8a6a 0x2d7e361862a96bb)) (q (w 0xfb421783b71295 0x143c3774b6187ba 0x28de51b885e96c7 0x2d3a5b2c2eb0639) (w 0x174c3a74b67946e 0x18725b5c6b716d3 0x1e4440e4b6d90b6 0x207625f85b08f23))) (q (q (w 0x18725b7c60b0c39 0x2dc644d878b10ba 0xc725b9c6b70e9d 0xaf43754b759562) (w 0x2de6392896296ef 0xc0a5bdc1d505fd 0x222c3914b7d83aa 0x2e061718b7f8f26)) (q (w 0x18aa5c1c38d06e5 0x2a1a5c2c60903f2 0x2a860ea82fb1542 0x20025c3c89f10d1) (w 0x2abc4464801913e 0x7dc391862b155f 0x2e2e0fb862a9713 0x1d3a5c6c6790c35)))) (q (q (q (w 0xe0c4a54b8f8d7a 0x2e460ea8a849297 0xd961b280d906d5 0xbea5aac0bb16a9) (w 0x18443144b9385c6 0x75417d4b958d6a 0x2b3656688b0972f 0x22743954b998e7a)) (q (w 0x2e7637086709737 0x2276395868b1139 0x1e2e3c588ad0e71 0x24fa5cfc57d12a5) (w 0x22ac39c4ba18b02 0x1caa3c9c8650f26 0xe6439e4ba3867e 0x3641a88110974b))) (q (q (w 0x27c04e8581127e 0x2bf657e82fa974f 0x2ea62ac84430c35 0x1ce25d5c0bb0ab1) (w 0x216442b4bad8cfa 0x2ebe1f6875290af 0x2dba3d5c7ab00f9 0x119c57a4bb18cf6)) (q (w 0x2ed61f087509767 0x252a5dbc889110d 0x25ba4a5c3dd07c2 0x1db43b3894f0666) (w 0x28404f8b609773 0x127422a847a96c3 0x27448180830936 0xb8c5bd4bbb8146))))))) (q (q (q (q (q (q (w 0x2ef605b838296f7 0x1d425dfc6b30ce5 0x1a2c3744b3d967a 0x201640f88049783) (w 0x2f0e45888010639 0x2bd23fecad50ff9 0x1e4c57b4ad58d66 0x75454547938d16)) (q (w 0x217e44f885e978b 0x1e2e374878b1105 0x1bba41dc89f1075 0x192c5dd4bc7857a) (w 0x44405980f29777 0xb9417d4bc9821e 0x21e645388789797 0x155a5e6c57312ad))) (q (q (w 0xc42ad4bcf82ae 0x55c56f4bd1805a 0x2bac30d4bd3805a 0x10f425f4bd58c52) (w 0x2996532889097af 0x18a23d3c8a70f4d 0x2abe2338723155e 0x2f66304860b142d)) (q (w 0x29962268a651505 0x2d32541c04115d1 0x1c8a445c8b91116 0xf7c18d488d911a) (w 0x2d361978ae985d6 0x2f6e4e4839313b5 0x2f76034806b07a1 0x101a5efca7105f5)))) (q (q (q (w 0x28444e282bd07c2 0x17843a94be19336 0xfea5f2c3f517c7 0x1b21fdc3fd0116) (w 0x169c141815114ee 0x2f9e3a383fd8b56 0x2fa603480670d59 0x2fae17583ed06e5)) (q (w 0x21a644f88690c55 0x1874310860d08a1 0x1aa403586aa97db 0x26b41d884288d53) (w 0x296a355c325065a 0x2fbe1c4838102a2 0x2fc639d8ab71105 0x18243154bf38dd6))) (q (q (w 0x2fde34e867097eb 0x2fe63b685250e31 0x3825fdc53313e5 0x2fca5fec3b1076a) (w 0x1db45154bff8d16 0x29fa601c9fb1803 0x16044bf4c058476 0x30262be89e2980f)) (q (w 0x25fc605c0491655 0x30364fe8a2b0b02 0x72415881ed045d 0x21ac30e86eb0c56) (w 0x22bc444885d110e 0x2176304889b1142 0x10aa435c3b10859 0x1bac39d82b10716))))) (q (q (q (q (w 0x1d3a443c6bd0d16 0x9641c04c0f8b9e 0x304e361874e9823 0x27d260ac51f0bfd) (w 0x305e35e876b16d2 0x69c42e86ab0e55 0x27fc3458c070092 0x305c4fe8a2b0eca)) (q (w 0x1da460046ab8d7a 0x3ca355c6ab13f6 0xedc2148bbd02e6 0x2ff60598bfc90bb) (w 0x1240d381110852 0x2384372876f180e 0x300c4fe891f10ba 0x1aae35589f70e4a))) (q (q (w 0x2ef407981790705 0x1aae48f86ab0842 0x1ce242ec0e712fd 0x1240874bbd8b6a) (w 0x300e0e283809803 0x27ea60cc4630935 0x1c944fb8769182e 0x305c3558c0c982f)) (q (w 0x305e0e181e88d57 0x306e05a814f01c1 0x10b260ec6511455 0x2ff60d3811117fa) (w 0x27f260fc67b13f1 0x19443994c218b02 0x30960d38a2a9847 0x23845158bfd1819)))) (q (q (q (w 0x2ff63558c230092 0x208a355c6ab1845 0x1aac61048239152 0xe02355cbfd12fe) (w 0x95c1c04bfd8716 0x209644b8824981b 0xafc02e8a530fdd 0x1df63be800a94a7)) (q (w 0x27f2610c1a5085d 0x1aac1ae835b180e 0x2fc65f886e88d57 0x278a613c3b70e8d) (w 0x27d43558c298aee 0x22044434c2b8ed6 0x219445788b9115a 0x27ec2338af710ce))) (q (q (w 0x278c323864d13ee 0x30ac61389ff0d56 0xd74615873306ba 0x1c4c26c87188c8f) (w 0x221e2da89f290cb 0x2c32615c67d0e75 0x22b644d88af115a 0x1e8e02e88550f45)) (q (w 0x3022616c14905f9 0x191e32389fd0d56 0x1aae06183ab05f9 0xfd4617c5d70ea5) (w 0xa6414b831a9863 0xea42e1805c9867 0x30d639d87390756 0x171461bc3ab0e79)))))) (q (q (q (q (q (w 0x30ee13b825c9873 0xe023d3c7a700f9 0x1a7c0364c3d84a2 0x148c3014c3f8d3a) (w 0x310e0be83829883 0x172622c249055d 0x1e7461a86890d0e 0x1b1403e87a91152)) (q (w 0x53421646879872 0x1e7645788728d13 0x1fda3d4c5d913e5 0x21ce17d87f7913e) (w 0x44261ac66d0b5d 0x222443a4c478092 0x22261958a6090eb 0x312625c86d90ce1))) (q (q (w 0x1c6a625c4c90dd1 0x1c62626c71309e6 0x10ca627c4ff09e2 0x12e43384c518342) (w 0x31560d3860698a7 0x1d4262bc5d30ead 0x191c4fd86bd07ba 0x1cca62cc72513ee)) (q (w 0x316462dc7690c9a 0x12e42d34c5986ba 0x25fc0248bc898bb 0x247c2be858113c6) (w 0x31642bc89fc9793 0x2f240d3897e98bf 0xfe462f89f50b02 0x191e62c89fd0c8e)))) (q (q (q (w 0x27f4323835b180d 0x76430e464798b2 0xf525e4c71f05da 0x134c5eb43d58062) (w 0x306e0168c1a97af 0x79a0f1c02f03c5 0xbc0f241e7805e 0x7a601781e883cb)) (q (w 0x116a230c03108c1 0xc422f445b8062 0x836020820c88bf 0x6b2104c0410411) (w 0xbc0f541ad813e 0xb7605082dc83d7 0x81a079c03f01e5 0x10410542078082))) (q (q (w 0x3be01f80ee8417 0x6aa078c03f01e1 0xf402641ab813e 0x12e01e804a809b) (w 0xb820d4c09f0351 0x28416f42e18142 0xb6605082d885bf 0x38216dc0a105b5)) (q (w 0xb406f40e1805a 0x37601680dc81bf 0x14a2293c0a30a4d 0xf402745298146) (w 0x1176018845c809f 0x11da23cc04308f1 0x10c23a44778086 0x11ee021847a88eb))))) (q (q (q (q (w 0x305a62cc3531615 0x26c2894c1784e6 0x11e01180468a27 0x1142288c09b0a21) (w 0xec23644518052 0x7f601c81fc88db 0xafa0ecc02703b1 0x9406442bf8132)) (q (w 0x65604b81948193 0xb120c9c0970325 0x26416042c58132 0xb0e04c82c28583) (w 0x308a62fc3611801 0x1ad45894c6186c2 0x7ee01c81fa98c7 0x2a5eac60917a9))) (q (q (w 0x1e0c00547818f02 0x1e163c2800a8f07 0x172005c7870015 0x1e7c02e47878f42) (w 0x1763d2805c8f3f 0x1f23d0c7ad00f9 0x1ed4058407d8f5e 0x2c63d980b08f4b)) (q (w 0x1c8a0dfc7cd037d 0x223c39147ad9122 0x1ece44987228f5f 0x2102391c8950e45) (w 0x216442547b590b2 0x203640f880c8f9b 0x202240fc8b91089 0x22bc4234809915e)))) (q (q (q (w 0x2c645780b09083 0x22320dfc8af037d 0x227c3d74845915e 0x1f8e45387e28f5f) (w 0x1f3a3dcc8a90f71 0x22a43f247cf9152 0x20b6454882c8fcb 0x1e62423c8a9109d)) (q (w 0x225c3dd4799912e 0x1f4644b87d08f77 0x1e0a3c0c8970f01 0x21ec3c3478390f6) (w 0x1e8643d87a08f0f 0x1e12417c855105d 0x215403e478590aa 0x2e40a800a80fb))) (q (q (w 0x7a02ec81500b9 0x22400f403f807e 0x205645d801e8113 0x7a019c033003d) (w 0x10400f403d807a 0x10e021801e8083 0x7a042c085003d 0x240400f4087810e)) (q (w 0x213e481801e9097 0x7a42ac923003d 0x242c00f48599226 0x2236495801e90f7) (w 0x7a447c907003d 0x246c00f4891921e 0x2256497801e9127 0x7a44bc937003d)))))))) (q (q (q (q (q (q (q (w 0x24ec00f489f924e 0x22a648b801e914f 0x7a457c91f003d 0x4c048401f9266) (w 0x5600a80908027 0x11a00bc0170121 0x132023c095006a 0xac025404d8056)) (q (w 0x13e015804e8097 0x2052048c02f182d 0x22f401948158042 0xf6015803c8067) (w 0x213a425c8c31095 0x239442a484f918a 0x216646a885890ab 0x223243dc8cd10f5))) (q (q (w 0x2324447488d91da 0x22464688890911f 0x2252449c8dd1125 0x23e444b489591e2) (w 0x227e474889e912f 0x22a2453c8fd114d 0x238445748a991b2 0x7e47a801e915f)) (q (w 0x2a1245cc2e31791 0x9cc0f148bb83a6 0x19c413b867683c7 0x235625d8440918b) (w 0x23961ef832f080d 0x23c6172833b172d 0x12ec259845b0aa5 0xc2c13f81e491fb)))) (q (q (q (w 0x240e0698901861a 0x78a483c1d51519 0x231435841e38386 0x1a4099490b8ce2) (w 0x244e57c873a921f 0x245e1cc868b120e 0x246e4d885791371 0x247e509857b1315)) (q (w 0x242a481c0191205 0x227a491c43d08ae 0x9c433949278af2 0x24be16d827d1257) (w 0x24ce2bc85811305 0x26e249bc0e71301 0x24ee4d189cd122e 0x247a027c09d009d))) (q (q (w 0x16444f7491f9266 0x25f22c8ca131316 0x260a499c9e70b26 0x1644499858f0b2a) (w 0x22404285e68b23 0xbc016830c9267 0x1b8404585e6972f 0x1a0450f4bc989fe)) (q (w 0x182c30d4c178d16 0x26f2633c89518cb 0x1a0430d4c699632 0x4ca636cbd918d7) (w 0x2ebc6344c6f82fa 0x2d7e3088b5e98e3 0x1102639c4fb08f5 0x96a63ac4fb09ee))))) (q (q (q (q (w 0x23c27b8677118a 0x31e661f867098ef 0x31ee12c8c3f0ce5 0x71a63ecbaf1399) (w 0x6aa63fc2a70556 0xcdc4ba4c8182ee 0xf141854c838672 0x142452b4c8581b6)) (q (w 0x9645f745098a1a 0xf7c1c98406990f 0x13c427d849a9913 0x284c2da8a089917) (w 0x323e175831a991b 0x32462e985d91401 0x263a478c38d11e1 0x1cac649c337065a))) (q (q (w 0x264c1a189a8992b 0xd2419f898e992f 0x1f0451d4c97992e 0x326e1f087529933) (w 0x27da64ec6091089 0x1e1c3e54c9f8c12 0x32445d741938326 0x1d1c1e58a469943)) (q (w 0x15bc4d84ca38e86 0x47a653c9ad194b 0x15bc4e04c999932 0x15bc50a4ca9938a) (w 0xb944224cab93fe 0x4c00a8854995b 0x168a4adc95b002e 0x1eec3cf4caf815a)))) (q (q (q (w 0x32ce392899c9963 0x211208ec11d149d 0x328c5104cb58c16 0x2bb265bc8f912de) (w 0xd0c3954cb987c2 0xfc41f78a569977 0x23744a98ca2997b 0xfb418e4cbf93d6)) (q (w 0x330e1af87329983 0x331615e833b080d 0x279a614c56f1851 0x30a4663c9f50ae2) (w 0x2d7e0fb8b5e9853 0xe54664c1d105f5 0x333615e84069997 0x33164d18cc51449))) (q (q (w 0x333e0fa81f11479 0x334630a85391089 0x187c5aacb5505fd 0x754669cae115c6) (w 0x335e161821a99ab 0x33664b0892914ad 0x336e28786b70dd1 0x21da66ecc970e55)) (q (w 0x155a66fc69900ba 0x14ec3c04ce18176 0x14bc29887788a77 0x339655888f099c7) (w 0x151e38e85470c3d 0xb946654ce785fe 0x2912674c3431997 0x2d46374ceb8d6e)))))) (q (q (q (q (q (w 0x1b453b85af19db 0x2f445f3855702ae 0x2f9e3a387430506 0x1d0a677c4f717ad) (w 0xbf21fec74707fa 0x33b42ad4cf199c2 0x2a9c53b84db0b5e 0x7543104ced8796)) (q (w 0x33d644d8ae119e7 0x33de0ea87f51795 0x33da67ccb731449 0xd0c67dc7470716) (w 0x33fe022821899fb 0x340617e813b06e5 0x10600b80130081 0xb941cb80c705f9))) (q (q (w 0x341612786729a07 0x1eba683cae705f9 0x2772684c52f0c2a 0x912685c9db0d6e) (w 0x27623f4c1210fd2 0x11343104d0d8d7a 0x23b639288ec9a1f 0x852684cd090489)) (q (w 0x2882688c28f052e 0x26410d4d138c16 0x2dfc5b64d15812a 0x345e3ed821496db) (w 0x1df268cc5d3171d 0x2dfa297c52f0a62 0x182c30e885b0a56 0x1d0c6518679141e)))) (q (q (q (w 0x257c47482e503aa 0x34762ba81949a37 0x13ac09c87a70f8e 0x1d4c20481690526) (w 0x20641b983710ea2 0xb943f98ae3100e 0x347e19d838d07c2 0x23c2690c6c3141d)) (q (w 0x346c4eb8d1f9a3e 0x346e4cd895d124a 0x257c68d8be713e9 0x32841b68b1f142a) (w 0x1dfe307877e9a37 0x26da691c5851361 0x26ca692c9b50d6e 0x26d2693c9b70d7a))) (q (q (w 0x113c52b4d298c16 0x1d1c67683fc9a57 0x2f9c4d64ced8e86 0x346c4a389bb194a) (w 0x241a650c36d1942 0x346e4588ca58fee 0xc02696ca6d0f59 0x19841224d2f818e)) (q (w 0x34ce1a18cf69a63 0x332c1318a930fe5 0x48406083009527 0x1984122805703a2) (w 0x201c1b98371037a 0x22c445587f70f5e 0x1a5c3cd466185ca 0x2e9439d85c70b92))))) (q (q (q (q (w 0x1e9c3e287eb0cc2 0x1d4456487a100fa 0x2494473895d0732 0x19864cd85970a56) (w 0xa4c1b88ca51015 0x1d44652c2e50732 0x266c33083291a6b 0x32841f68aed17c6)) (q (w 0x1fbc0238cd68cc3 0x1fe452a878f0f2e 0x24ec0ea89070d2e 0xfbc1b685790aee) (w 0xe6439d8c3907c2 0x23da49dcba50b86 0x247a49dc93b0af2 0x25b249dc93b01ea))) (q (q (w 0x346c49d839919ee 0x197e32f82449277 0xc0266bc6c31435 0x28dc39d4d3799c2) (w 0x32c665880c89a73 0x28ea549c2e51525 0x170c5498a551a6a 0x175c1cc8ba50e76)) (q (w 0x201c6804d358baa 0x30e445888ab0fee 0x2a42680c2e50732 0x225a18bc31716ea) (w 0x5443d4a91802a 0x34ee195897496eb 0x34f62e5878710a1 0x34fe17e87f71015)))) (q (q (q (w 0x34f409f814906e6 0x2e9439d84cf1526 0x2b1a6a0c2e50732 0x4ec0538ca502d2) (w 0xdcc3a887531592 0x22ac3fb880705fa 0xb941cc8d411162 0x2b1e4ae88e7124a)) (q (w 0x2c7c4cd83ed0652 0x198633085971942 0x2b60b280ad0241 0x1fec45b8d350ea5) (w 0x238c4908959120e 0x32841f68d01155a 0x16645d241658cc2 0x201c45b83730ea6))) (q (q (w 0xfb448387f30ff6 0x32841cc81651402 0x2ab20b2c66105ca 0x266c4cc8aad87da) (w 0x59633081651943 0x592443c5c1110d 0x5963308ca10652 0x4c00b80151121)) (q (w 0x1a5c39d4661928e 0x26c2652c39b1943 0xbac6604d01963e 0x34d634b88ba9983) (w 0x28ea0b2c1651a01 0xdc26a1c3f107de 0x35161cd873b04c6 0x2d0e17283971685))))))) (q (q (q (q (q (q (w 0x351e12281b7042d 0x28ec6a4c7e50489 0x35362678a549a97 0x353e17283971859) (w 0xe2c25f8a470e91 0x134c17e808d00fe 0x53c05a8133087a 0x155c2d585a70176)) (q (w 0x1fd46a8cbd10aa6 0x1cac5258c8e8feb 0x1fd2525c3ed03ee 0x3723fac2e506da) (w 0x85a6a9c14f016a 0xd401c8d5583aa 0x35663d087ca9aaf 0x31f26adc17d0b5d))) (q (q (w 0x35761b685d30af2 0x19fe285867f0dd1 0x266c1a187f51429 0x284c5d78c910b9e) (w 0x28a23faca2b1aba 0x1f8c1224d5d9976 0x24ee49d8aec9abf 0xe642bc8d331335)) (q (w 0x24ec4d14d618fea 0x268c3fa83291426 0x356c2d347f59ac2 0x356e2bb89f09277) (w 0x29526b0c4ef0a51 0x2d0e1a08b431996 0x274a21cc43908d9 0x326c4c9446d8ade)))) (q (q (q (w 0x35962bb89ec9ac7 0x14226b3c3991619 0x1a4c37545098136 0x2be417e4d698572) (w 0x2be657c8ba49ad7 0x35226b6c2bf0ddd 0x5a41498a3b0d6e 0x352656487510396)) (q (w 0x2f2c1b983710ea6 0x20643fb88091996 0xe3419d8be11036 0x1d6c4eb8a1107c2) (w 0x2494172836d0ebe 0xbf25f0c99b12ba 0x2ec69f4d6f8fee 0xb942cc855706e6))) (q (q (w 0x245e19489169a7f 0x28420dec1bd0cbd 0x2f8450a899b122e 0x197e58f81650fea) (w 0x2e9445887f711e1 0x14f464d8ac71a7e 0x2b1e19d83e10732 0x347e4ae89251a3d)) (q (w 0x27d26accd590329 0x1da44eb8ac71a3e 0x266c5f08a150cbe 0x5960b287f5163e) (w 0x2fb232fc38d19ed 0x1fd64118a5503a6 0x10f4563c4d308b5 0x18aa67bc55317c3))))) (q (q (q (q (w 0x26a2309c61303e2 0xa5c10c4d1f9936 0x1a4c39d4d71851e 0x1d426bac39b1ae7) (w 0x5946804d778d82 0x187405e877e9a03 0x2d0c0ea868d05fe 0x277c1c68cc49687)) (q (w 0x17845a18a3a998b 0x23ec4b8893905ca 0x351c1bb4b438686 0x11c2d5811303aa) (w 0x28ec50587990fca 0xb942f085d90f56 0x25c449c85cf08fa 0x1b045a18ce90686))) (q (q (w 0xfb456487510d6e 0x2b8c404878f1687 0x357444d88a115c2 0x351e3b28a29144e) (w 0x28941a1865f13b9 0x35e66a889d28cbf 0x33326bdc8f113a9 0x35241b84d7d871a)) (q (w 0x20246658bcb06e6 0x352640d88190fee 0x27526bfccc5071a 0xdb42ec85731af2) (w 0x2b8c1f085cf05ca 0xd0c395889b1af3 0x274a6c0c3e113be 0x33146be8d838ae6)))) (q (q (q (w 0x277a6c2c8a50f22 0x35446c2872b11e2 0x173c172836d1af6 0x197e2ec865f1b02) (w 0x277a662c72b1989 0x33126a8c3430676 0x1fec57188a51032 0x36046a8865f198b)) (q (w 0x34045d78d470ee2 0x27c42be8a289a8f 0x31c26c2c7651af7 0x33440904d8786da) (w 0x1df43f587c5048a 0xa4c03e87a11476 0x72c0b480a70276 0xdcc1b88ac90ea2))) (q (q (w 0x20246658a3905fa 0xe34395889b15c6 0x23cc4b489dd07c2 0x35441728a251262) (w 0x36262be89d099a3 0x22943c88d791afa 0x35fa6bcc72b1136 0x24d44b689df07c2)) (q (w 0x33466c38cd11af2 0x351c6c287711aa2 0x2d2a6a3c2e51a02 0x35e62a98cb70886) (w 0x35fe227868d19e5 0x34be17283971a5d 0x3616288805d106d 0x33b46c3c57313f5)))))) (q (q (q (q (q (w 0x25ac1b685d9140e 0x18444224d8b91ea 0x85c14582c29b1b 0x289a6c7c0470436) (w 0x11a6c5ca251b16 0x1d423cac7a70f2a 0x33f45a14d918d6e 0x2b8457188090f1e)) (q (w 0xd0c395889b1142 0x140c44186e89687 0x17f435b867b15c2 0x2db26bcccb71af2) (w 0x328c510860b0cf6 0x28246bc89fd0a5a 0x25bc51481d507fa 0x173c6c58b4311f2))) (q (q (w 0x351c1728d01175e 0x33ee6a88cfa9687 0x33ee67d8c9b13bd 0x33ec32f8d811989) (w 0x2b446be465f9aa2 0x289c4f08d5d07c2 0x2d0c6a8865f198b 0x16244fd465f9a8e)) (q (w 0x75417f80bb0aae 0x226c571834305ca 0x28944f683430e56 0x27c05186069687) (w 0x2dcc2be8cbe99f7 0x345265fcb73196e 0x11345a54d5d83aa 0xfbe1f78d769af3)))) (q (q (q (w 0x1bb604d80990dd9 0x19ec3d68bb70dd1 0x328c51086b70c16 0x27f429585fd0a06) (w 0x173c2ec8a0919da 0x1eb26c0c96f11f2 0x35fc3bf8d8b94c6 0x340c17f8a550182)) (q (w 0x364e0ea82e51996 0xdb465f8cfd1b01 0x2d0c6bd82e51a02 0x35f25a1c65f1a8e) (w 0xb946684cbf9a92 0x2d0c6a88cc51aa2 0x2dcc4cf465f8cbe 0x1d9446689431946))) (q (q (w 0x33162b989969687 0x2d0e4d08b431a01 0x17644cc8ced1989 0x23344a189a506da) (w 0x34043b289a31686 0x26525a1c65f134a 0x5a46a54cd18afa 0xdc41b981cf03ae)) (q (w 0x226c57188091472 0x1adc1c682e50e56 0x1d4c1f787511592 0x2d0c4c98c9707c2) (w 0x250448489a31342 0x1af450b465f8cbe 0x2ec25a1c74f16e6 0x13c42934bb183aa))))) (q (q (q (q (w 0x11d267ec6010c0e 0x278223ac43f09ea 0x1b0c3a84d479936 0xfb43928a191a93) (w 0x23d44b58ca3143e 0x1dfc5bf48f58ed6 0x352e51d856b01d2 0x292468a8d57063a)) (q (w 0x2f2c3fc87f30f1e 0xfbc0ea87470716 0xfb42ef85e105ca 0x1ca417283ed062e) (w 0xc5e47a83290ed6 0x14ac6c98d771475 0xbfc05d855713fe 0x23ec4b8893905ca))) (q (q (w 0xfbc6a547f983aa 0x1fe43f98a49063a 0x24e417283ed0652 0x177c2f088fb12e2) (w 0x23d62b889f08ff3 0xc5e18b87f9144d 0x5543fcc28307a1 0x352e30087430e8e)) (q (w 0x35463ae85cf06da 0xf841c6833b197d 0x24e44b88a2713c2 0x34045d783171aa2) (w 0x267218bc65f05ca 0x328c4cf87251826 0x358c3ae88cd1286 0x2cde19e8b36997f)))) (q (q (q (w 0x267a6a8c1a70c01 0x23344a18ca319d6 0x1d741b68d4b0eba 0x26944d08cbf0b9e) (w 0xc5e680865f062e 0x167232fc80d116d 0x32f265fc8ab103e 0x28ea6a5c5bd0b7e)) (q (w 0x16f42df8a5507de 0x17742ed8ba51aea 0x35ee0db82149ac7 0xe645d28d3f1a81) (w 0x346c4fd896911e6 0x28ea68dc3290bd6 0x1d4456481690526 0x1fcc403837106e6))) (q (q (w 0x17245498a55120e 0xb945d2873b0b8e 0x1fac6844a938732 0xa4c3d5807d0f02) (w 0x2b240e580c102d2 0x332c1b883730ea2 0x1fdc4038a8d05fa 0xb9454988b11156)) (q (w 0x24c468d83290732 0x2ebc1f6896911e6 0xa4e09f8d3c8397 0x35d46b183730d22) (w 0x2adc4048ba50e76 0x72a549c39905ca 0x72e18b8d01122e 0x1d4c549889b1929))))))))) (q (q (q (q (q (q (q (q (w 0x242446589410bd6 0x6cc1308244922f 0x1d4435e8cb284c3 0xbf248bc9171346) (w 0x1dfc3d74a7194e2 0x34bc06081210a5a 0x1f143f582610602 0x5a43d0807d1476)) (q (w 0x1fdc403837106e6 0x1adc6b388b11156 0x1d4c1f787511592 0x25041cc82e5122e) (w 0xdc248bc9091196 0xfb448b4a9384c2 0x340418b81cb1342 0x245e53a8554862f))) (q (q (w 0x245a53ac7610e8d 0xb5438b49178176 0x3426296859e9967 0xbfa68dc5230c0d) (w 0x1d3a69fcb7f0fe6 0x110c2a94d418bb6 0x35f62ed8afe9ac7 0xfa6c0c1a70221)) (q (w 0x12626c9c015002e 0xba417e4d958092 0xa5418f4d97817a 0x5bc51d4d99863a) (w 0x36761a88b0a9b37 0x158e35e85630e9d 0x17bc41b84830a21 0x52c135805d15ca)))) (q (q (q (w 0x2a1439d86ed0dd2 0x132c5708ab7110a 0x1e4c4338b870052 0x1d3c2b1862917aa) (w 0x158e34586090d7a 0x1e4e30782e71089 0x293241bc3a91941 0x4c44f4a4d839e)) (q (w 0x186a650c95f002a 0x130c2284d9f9b16 0x368e0bb81a89b43 0x13642fe86070836) (w 0x1d1c1418bcf00da 0x23f42d74da58e86 0xbea47ec5571aa6 0x36a630e8da78e3e))) (q (q (w 0x36126d5c85f0fee 0x1ce41d383a50992 0xf943d34d858e76 0x20d26ccc31d1b32) (w 0x2ec23fac5110fea 0x220a6c5c60b1b16 0x1adc30d8b7715c2 0x2f0c5204dad8c16)) (q (w 0x36aa5e1c3e705c6 0x36be1d1833b03aa 0xe0c1c382a51875 0x36ce0b885fe9b63) (w 0x36d63748a9d0e55 0x7dc42d8a8915dd 0xe22577c6091722 0xf6a6dbc38304ea))))) (q (q (q (q (w 0x36e61c1838904ea 0x1ffa52fca5f0ffd 0x217c30d4dbb908a 0x181a6dfc8b11b7b) (w 0x10ec23d4dc18a4a 0x3716292849a9b87 0xefc1e084db00d9 0x2f9c3a38dc78e86)) (q (w 0xf7c6dd831c9b93 0xf341e7806c9b97 0x11a42358a3c879b 0x373e325849c9b9b) (w 0x374603480670d5d 0xd646e9c0d90615 0x2dbe0eb8b6e9bab 0x22aa6ebc4f70b5d))) (q (q (w 0x11245274dd996fe 0x358424e4a4f889e 0xd644644d618932 0x37762ec8b189bb7) (w 0x1cea472c2bd11c9 0x244c17e4ddf9162 0x2a8e0ea8aa29227 0x3786306860f0ef1)) (q (w 0x1caa6f1cbd1115d 0x37960ea8b7196e2 0xbfa6f3c5250939 0x1cac44b4de98a9e) (w 0x37b61f3831a9bd7 0xac07c81091191 0x3e60c380e3005a 0x378a6f7c927112d)))) (q (q (q (w 0x44007800d0b82 0x37ce12b86729be3 0x1d426fac559115d 0xbea6fbc3f31866) (w 0x249a6fcc1d7073e 0x1d943a34dfb834e 0x37fe16582ae9bfb 0x30cc3754e018406)) (q (w 0x17543a74c33856a 0x50c2034e038d7e 0x3e42044e058816 0x1afc2ef875681f3) (w 0x30be1f88c2e9c0f 0x382635a86111711 0x1caa705c3b10701 0x2af60fb8337157a))) (q (q (w 0x3c00685731be9 0x3836018802d0022 0x383e3c388130759 0xc7a708c4130c01) (w 0x10d42534e13900a 0x38562c9888e894f 0x385e016802b1b01 0x385a70cc5c70e71)) (q (w 0x1e1c4094e1786be 0x44c1c143af875e 0x17443a9859f07ba 0x37c66f888e89027) (w 0x3961fa80e50639 0x47a70dc3a91ae5 0x132c39c4e1d814e 0x388634a8cf31c3f)))))) (q (q (q (q (q (w 0xfd418e816d0ea5 0x388e27285a282db 0x1cca712c6c50f4d 0x2322713c7690c96) (w 0x15bc2ba88e91c2e 0x204a706ce0d11f2 0x378a70bc73d0716 0x3c00680111c1a)) (q (w 0xb42ba8df49c1b 0x3400780110062 0x37d60b980f28063 0xac006810d0222) (w 0xf7c5a0402b805a 0x15cc44b4b41864e 0x44007800d1c53 0x101a715cbd111c2))) (q (q (w 0x7dc4764e2d8746 0x327664e87fe91db 0x1c9444681f70636 0x238429582e3064e) (w 0xac1b0887b17a2 0x3401888c91c56 0x23641f38011001e 0xab41ff402b9c1a)) (q (w 0x23263ea81fc8063 0x101a715c5c11749 0x38be1cf82fb04ca 0x21ea664c39f1991) (w 0xbc186835711da 0xb4008800f001a 0x3e2476c02b11a2 0xb4017830f0716)))) (q (q (q (w 0xac4688e0d11b2 0x16e439e40f9863a 0xd64073888e9c63 0x3c006802f061a) (w 0xac468802d0022 0x206c3c68deb063a 0x44007800d01f2 0x14bc07e855081f3)) (q (w 0x2a5c30d81cd099e 0x13a451d8a55089e 0x22f4010862d0c56 0x22343048de31186) (w 0x6240c688ed0e4a 0x102420382b3056e 0xd641c5887b111e 0x23e4186830f06ae))) (q (q (w 0x29b440d88a50e56 0x20044028ae11072 0xbc07c87ff1006 0xb4008800f001a) (w 0xac4688e0d11b2 0x23441928b9681f3 0x3e607c80fd8056 0x3e470683e711b1)) (q (w 0x6261de830e81f3 0x295a0e6c02d005e 0x101c147816304d2 0x1d4456487530812) (w 0x229455b87910e76 0x22f4010872b1136 0x23641f380fd1186 0x23842e385c91c1a))))) (q (q (q (q (w 0x21640e688a717a2 0xac46880f905d6 0xace006800f0022 0x6a4297c12f0b55) (w 0x216470680650c02 0x44006800f05d6 0x23e41ac8767164a 0x23842dc88550566)) (q (w 0x21640e688a717a2 0x3c00880f905d6 0xc3470688d9001a 0xb4017830f0716) (w 0x2372032c02b11a2 0x1df4292862d08ca 0x23b451d8605111a 0x58c0c387670e4a))) (q (q (w 0x101c47c828f0b9e 0x2b243a887530812 0x2e1c3c687910e56 0x19439e88b1116e) (w 0x3f446188bd0042 0x229c17682ef0e3e 0x3e41758859039a 0xf9c006800f0022)) (q (w 0xc3c1c58e0d11b2 0xac468802d005e 0xaf41ab88cc8043 0x1e44395840711f2) (w 0x234445888b70f1a 0x23641f380fd0056 0x8400f8b0d1c1a 0xbc186830f0716)))) (q (q (q (w 0x21640e688a7005a 0xac46880f905d6 0x86006800f0022 0x102447c81911bb5) (w 0x22dc3c687910e56 0x37c41c5873d1162 0x84474830d061e 0x2364016802f07ce)) (q (w 0x73445380fd1c1a 0x234407c82eb10b2 0x3400780110056 0x3e1458406801b) (w 0x460dc81b105f5 0x2062007c295001d 0x101c39d8021956e 0x5840b187528057))) (q (q (w 0xbe27f8670805b 0x17643a940658b4e 0x3f61f58a5681f3 0x187a0b1c51d0e21) (w 0x1dba0c8c4450c1a 0x6e621684290e16 0x1d4a0e6c563003d 0x75c181428b8bba)) (q (w 0x1bcc30142b3873e 0x20662ec8b7288cb 0x215634b83a50e75 0x37ca45ec5d91935) (w 0x2be454648c38db6 0x73c17382fe919b 0x23663b28ca291a3 0x23760fa8d110c55))))))) (q (q (q (q (q (q (w 0x238622784491499 0x23a62f083eb0ead 0x366a46cc00d11b1 0x2f7c39548ed89be) (w 0x37ba47cc32d05c6 0x2936580875f0eca 0x4ca57cc7610e85 0x134c25e4b9782a2)) (q (w 0x2f7e2ec874e97a3 0x116a6cdc57d1125 0x3452e4ddb89b6 0x291e0068a4694bb) (w 0x1b252dc00d14b5 0x3453d406d801a 0x2cb60068b2c94f7 0x2b7a553c00d154d))) (q (q (w 0x3461f4adf801a 0x2fbe0068bee987f 0x222021c00d0085 0x3401f4089801a) (w 0x2160068084807f 0x24ca63cc00d18f1 0x340434933801a 0x321e0068c86810f)) (q (w 0x328a63dc00d18f5 0x346764ca3801a 0x106006804099db 0x36921fec00d07f9) (w 0x346c94da5801a 0xf3600683cc9b27 0x37226e3c00d1b8d 0xaec52b400d801a)))) (q (q (q (w 0xb8c193831a9b93 0x5c009888e9bc7 0x16aa6f5c93f002a 0x36c09a4dd79bae) (w 0x29cc5a54def81a6 0x185c6d34df18e56 0xa401386209be7 0x14943b686069c1b)) (q (w 0xb41478a3a9c67 0x2d7271ac7511592 0x14942fe4b5d8d2a 0x291c1e787469c6f) (w 0x1d0c1e08ade879f 0x4fc64c4e398e8e 0x32662d1859d02ce 0x1baa29dc5390a75))) (q (q (w 0x2a7615e872b153a 0x12a71dc6171089 0x1e6a71ec35706b2 0x1ce439e8691073a) (w 0x35de1468d769c7f 0x19ac1408a5917dd 0x3906141806c94b3 0x390e1dc83bb00d9)) (q (w 0x55c7204e458612 0x19d2720c30d0612 0x2d7c4e44e4784b2 0x2b1e5198ac69c93) (w 0xe02725c67b0cc9 0xb5c3894e4d877a 0x36419f86609c9f 0x24fc3b28111129e))))) (q (q (q (q (w 0x25ac2b1858112e6 0x15e44af8cfb1772 0x1fc041872b064a 0x2ee604f809d0102) (w 0x1db44b9856312d5 0x16943384e518eca 0x1d3c3a986b31296 0x259c2ff85cf0bd2)) (q (w 0x29045a783db0cf2 0x17c04187350746 0x28c04f807f00c2 0xbcc44d8ab7129e) (w 0x1861f3875680bf 0x17fc4b585cf0d7a 0x17c4b9894b8ec2 0x39444a780a3013e))) (q (q (w 0x28c04f894a80bf 0x19c24a5ce51129e 0x2e82729c47b087e 0x28cc22f855701b2) (w 0x18c37f8e53092a 0x188c051809d0106 0x126c6e1849c80c7 0x27404180631467)) (q (w 0x259c5cf86230146 0x173c3a786b30d86 0x251c051809f0bfe 0x252c728877100be) (w 0x2ee45e6405f8e52 0x33c079405f80be 0x255c49f8111021e 0x1cac19285730b02)))) (q (q (q (w 0x18e04f809d00fe 0x34f41ad8e211285 0xf741c583ab0852 0x20dc3a9873b0e72) (w 0x19844b9896b0d16 0x20c5d387650eda 0x24c040807f1182 0x255c2f580a1013e)) (q (w 0x2062c0893f0ae6 0x24e30f871f05fd 0x250c32482010465 0x213c04981c903aa) (w 0x2ec067844308aa 0x27419f85570aa6 0x226c5718ae10142 0x2c5c4a3409d929e))) (q (q (w 0x24fc4a98081013a 0x15cc2c0857d12ae 0x18c44d8ab715c2 0x17fc2f485970b9e) (w 0x20c03f809f0146 0x257c02f8cfa80c7 0x2cc079405f8af2 0x1d5a03fc111021e)) (q (w 0x33ea040c3f30d82 0x258c2bc895f00c6 0xbac696405f80be 0x20e09885ae80c7) (w 0x1ce204ec0210811 0x1a2c59a409f8b72 0x28e34a87388143 0xe1a427c6810c39)))))) (q (q (q (q (q (w 0x29cc30f48c18262 0x250e1348406927f 0x29824a3c4bb0b4d 0x17c4b7494b87ce) (w 0x2e7e67d875d12cf 0x2e8626f84eb0dd1 0xc3a5d3c3a5080d 0xe4c39d4bb981be)) (q (w 0x1141a38b14979b 0x39463658750962b 0x394e36083f30ea1 0x36be5208daf1161) (w 0xe8c1718a5f1295 0x372272ac331018a 0xe946b94dc9856a 0x395e19983209ae7))) (q (q (w 0xe9c72cc5c90e79 0x16fc2de8a549cb7 0xe8c17182fc9cbb 0x39860a284089cbf) (w 0x1d9c4b5856316f1 0x25cc67d805f12de 0x2b3c4af405f973e 0x1a6c3a1496f80be)) (q (w 0x2e7e2e88b1896f3 0x8e411b81c103d1 0x18240fb886899f7 0x398e347879a90d3) (w 0xc22732c3490e55 0x2d3c30e838b0392 0x1d4a733c6810c16 0x99c1604e6987d6)))) (q (q (q (w 0x9a4137840c9cd7 0x39be21d845e9cdb 0x39c602f856f12bd 0x2d8402f8c5712bd) (w 0x158c35e89730ebe 0x1c944b18bbb12d6 0x39c44ab896f129e 0x116c00d80dc929f)) (q (w 0x2226171888892af 0x254c02f857712bd 0x2acc18f405f929e 0x17e02f8966929f) (w 0x1b2c3a8829517e9 0x183c0d8861c92a7 0x1fcc5248c8e92bf 0x259e171831e92c7))) (q (q (w 0x186a4b5c4550aa5 0x25ce304896f9ac6 0x1024206828d0581 0x2bbe3458aee9567) (w 0x2d865708ae31b51 0x2eee1aa80d9188d 0x2ca25b2c3df16c9 0x3641874b2994c6)) (q (w 0x39c6074831e9b53 0x1d22739c2590ce5 0x70c0f24e75877a 0x2f3401088e49cef) (w 0x1da46614e798726 0x384e709886e9cf7 0x1cea73ec3e71bc5 0x175457f4e7f8732))))) (q (q (q (q (w 0x23961c988e49d03 0x3a0e062832b05f9 0x2da2742c3991225 0x6406e46258c4a) (w 0x2e4e1938b929d0f 0x27fa744c3ed191d 0x540204e8b8ade 0x2a0e02f8a828083)) (q (w 0x5400980171151 0x5c4464e8d80be 0x3a3e02f80150026 0x13be24c84ef0939) (w 0x36820dec2630379 0x26c4764263886a 0x31de27f8c7691db 0x392a664c33b1991))) (q (q (w 0x23ac66c4da18c16 0x37961a18de499b3 0x333a5e1c3271785 0xbcc18b4ccf8072) (w 0x373601d8dcc862f 0x1fd2470c02711c1 0x23c36f47f58136 0x53c03646dd8dba)) (q (w 0x1a145b746df80be 0x31b632e8c6c96df 0x5924a5c3311295 0x19ec6d6416585e6) (w 0x72e10781ca9b5b 0x102725c8870e71 0x3a46155804180be 0x8e2749c049046d)))) (q (q (q (w 0x135c22f4e958092 0x11ec74bc4990936 0x5c00988a69d33 0x263274dc05f002a) (w 0x297c5304e9d8aea 0x3a7e0ab83da94bf 0x169a5cacd2d1729 0x13442944ea187aa)) (q (w 0x16e45004ea389da 0x186a752c88713ea 0x4c6c94ea78c12 0x2dc0994d9380be) (w 0x3aae34589ca9d53 0x271a756c1d51321 0x2bbe4e5899115de 0x14ac6eccdd90e71))) (q (q (w 0x3ac617589a69d5f 0x1134759c46717a9 0x119c3408bd49d6b 0x31ae3058c6a9d6f) (w 0x167414c84e51661 0x3ae640f87530e9e 0x4c40368a59010d 0x17c25d84b30252)) (q (w 0x3af63618bd49d77 0x5ac2b64ebf88ce 0xe02760c5e10ea6 0x13ec5414ec384fe) (w 0x3b1e1f687589d8b 0x26ca764c2010469 0x30fc38b4ecb8ac6 0x3b3602f85f7034a)))))))) (q (q (q (q (q (q (q (w 0x26da767c27105b1 0x3b40424ed18ac6 0xfb417583229da7 0x3b5e28186e89dab) (w 0x12a76cc361188d 0x1c6a76dc05f0452 0x5a470e4edd8c9e 0x357a70ec5a10b3a)) (q (w 0x19f43cd800f036e 0xdcc1b884cf027e 0x1f7c5e68d75191e 0x202455b839305d6) (w 0x1e4444c8a491136 0x69c302400f914a 0xe9415d84069abf 0x3b7e2be89aa8577))) (q (q (w 0x3a4a770c76d1c9d 0x1b0c4da4ee38c9e 0x3b9e09483869dcb 0x3ba60c1817b0b55) (w 0x1c0e30087030bfd 0x972754c1791d51 0x12f225bc01d096e 0x316a775c4f5087e)) (q (w 0x1d7c6514c5b86ba 0xf3c3a14eed80be 0x5c42c43cf80be 0x3bbe02f80150026) (w 0x19d433882a704b5 0x51c3d3880e9de3 0x13a40b58267080a 0x237410a82fb05fe)))) (q (q (q (w 0x2fd4316831b063e 0x2a2452487e10ff6 0x75430f885b10c6 0x5ae19481f70c12) (w 0x2dd2407c1831885 0x119246ec05f002e 0x291c33944658de2 0x1ee43e446f180be)) (q (w 0x3541a8830a8f73 0x860108bcc96eb 0x1caa621c05f1c85 0x2832007c333001e) (w 0xf9c4ee4e4383ee 0x17c00b8a909de7 0x3bd6140830e9523 0x213a77bc27f03d1))) (q (q (w 0x4543d5484f8c16 0x3e450541158f3e 0x1b54239863c9df3 0x9bc17d4efb8c82) (w 0x3bfe1378e0e9dfb 0x291a52ec05f14b9 0x17c52d4a4780be 0x1b602f806c94b7)) (q (w 0x12a026c05f0099 0x17c53d404b80be 0x2cb602f8b2c94f7 0x2b7a553c05f154d) (w 0x17c5e94adf80be 0x30fe02f8c3e97a7 0x5a5f7c05f17dd 0x17c009401780be))))) (q (q (q (q (w 0x5602f80148027 0x321a63cc05f18f1 0x17c63d4c8780be 0x328e02f8ca298f7) (w 0x2f9a676c05f19d9 0x17c1fe4be780be 0x369602f8da487fb 0x371a1e6c05f0799)) (q (w 0x17c0064dc780be 0x236602f88d8801b 0x391271cc05f1c71 0x17c7204e4580be) (w 0x38f602f8e3c9c83 0x324a02fc05f14b1 0xe0252cc325061a 0x9bc4a14f01849a))) (q (q (w 0x1d445648b309287 0x3c0e3b08e389663 0xd961848365061d 0xf04782c3bf00d9) (w 0xed41d9806c9e0f 0xe1c0bd81349e13 0x1c2638486009e17 0x3a12ac2550029)) (q (w 0x12c24a400f87be 0x28ec72e8e3e9e1b 0x1d4c56485dd0f4e 0xfbc44d8ab71aea) (w 0x352c3d38e3e9cbb 0x35026a5c3f11aea 0x39746a58f0f8d7e 0x352e44d8ab707de)))) (q (q (q (w 0x1d0c72ec6a50799 0x7741844f118e8e 0x181c6d185fc9e27 0xce4199897a9b47) (w 0x3c5e1df8c3c9e2b 0x9a471a81451a99 0x38b42048a411672 0x9a61d1881b1162)) (q (w 0x169c09484b300d9 0x136c0364d4d8b56 0xf141e1806c9c5b 0x1c2c37f82849c6b) (w 0x3c662dc85a08dff 0xe02712c6c71c49 0x69c0854f1b84ee 0x3c7e16687149e3b))) (q (q (w 0x27aa790c27905b5 0xb72791c9f1169e 0xb7611b823504f2 0x2fca792c1550351) (w 0x1f443cf4f27857a 0x1c4413e82d89e53 0x397453a4f2b8e32 0xa7c38b4e5d8e86)) (q (w 0x149e29386069e5b 0x8ba797c3a30811 0xe646154f318596 0x3cce32f83729857) (w 0x3cd644d8ae11761 0x472666c3491999 0x78418841198232 0xcfc5668a42823b)))))) (q (q (q (q (q (w 0x3b260ee8ec8959b 0x2b1e63c8c3f158d 0x3cde6eb8bd70b5d 0x3ce616b8643046d) (w 0x181a5cac6111729 0x1db468d4f3b89ae 0x2fd454f872a9a37 0x357e3b68d5e953f)) (q (w 0x3cf6034806b07b1 0x3cfe50e85b91405 0x2de0bc80b701e5 0x3b9a7a0c2a907fd) (w 0x1a7461f8ee79886 0x12cc63c4f438ce6 0x7ec18d4f4580da 0x4a40ab83869e8f))) (q (q (w 0x3d2e2648d3c9e93 0x142c0a582671a79 0x1bac374873b0e72 0x1d2439687709e9b) (w 0x71a7a7c5ab06f6 0x88e0ed82850446 0x260a7a8cf070e91 0x27d27a9c56f0aea)) (q (w 0x3d4e7a9897f0af6 0x3d565078df11425 0x3d5e4fc8b7313f5 0x3d665138b731445) (w 0x37a7adc56f1421 0x3d76184830f06aa 0x1dda7afc5e31455 0x3d863a48743076e)))) (q (q (q (w 0x71a7b1c5791421 0x1d4a7b2c1df0c66 0x3da62e78f6787ba 0x169a111c2230ca9) (w 0x182c6f24f6b9ed2 0x268451289b71edb 0x17b444e4f6f943e 0x284a7aacc931eaa)) (q (w 0x1d4c7aa8f718ba6 0x3d561ee8c171ede 0x26ec4d2867b1ed9 0x3d545138a291446) (w 0x110c11186491eca 0x4a403684b90e92 0x3dac00e84ab08b6 0x88e6eb837f06f6))) (q (q (w 0x17f42ff84191e9d 0x3dac2d284ed0446 0x1b7428042239bae 0x3d6c4fd4f4f9c8e) (w 0x3d966098a1c9eab 0x82c0e34f6d9446 0x3d3a7b9c08f1edf 0x135c24486451ed2)) (q (w 0x7422f83d508ba 0x119c4f64f4f8446 0x304c50f4f759432 0x346450e4f779432) (w 0x1fc06e4f79942a 0xb7c208841718b2 0xb7e047808d050a 0x2832208c5d31421))))) (q (q (q (q (w 0x3dee2b184178ba6 0x3dec7bec5d31429 0x1b0c3ab4f7b8822 0x5aa7bfca19143e) (w 0x28744d289bb05c6 0x3dfa0b5c93912e2 0x35447bd8f7f9686 0x77c06e872d07fe)) (q (w 0x123c328855705be 0x12ac25c845b00da 0x7400c83dd0b4e 0x4a41bf808f011a) (w 0x1c946eb837b0e92 0x3af206ec2231e9e 0x305c50c8a1f1eea 0x3af61ab830885bf))) (q (q (w 0x289a5a1cb4305bd 0xd5c7894f4f9ef2 0x2d0e5a18f4e9e27 0x173c27b8e471efd) (w 0x88c39283dd01ba 0x88e66b8a2081bb 0x286a49fc93f0e55 0x1c9a66bca211a92)) (q (w 0x169c255845b0c82 0x374a7a7c0dd003a 0x3da47a74f7986a2 0x26d40ea899e9e9f) (w 0x2f647bdc61f18da 0x3daa7c1c85f1f03 0x3d3c325845b09a6 0x16ba06ec0dd003a)))) (q (q (q (w 0x117c1ea80690266 0x374046801d0032 0x3e1629589c09e9f 0x266a7c3caa70e91) (w 0x14ac4fd4e439c86 0x26d463189aa9f13 0x2d2c5114f8b9366 0x2c261728b089697)) (q (w 0x155a5a5cb4b144d 0x646eb8133029e 0x3767a780dd011a 0x284a6ebc1dd038d) (w 0x3d3e51789ef0aee 0x4ca7c6cd01139d 0x158c4e54f8f829e 0x34047c9c9c71f23))) (q (q (w 0x1db438b4f8d9f1a 0x3e5e0e589b89f2b 0x3e6615682a50ce5 0x1d4420886bd082d) (w 0x32544e64f9b8ea6 0x36b44ec4f9d9a02 0x287a7cfca19142e 0x26727d0c5631a92)) (q (w 0x3e867d08f9f9f3e 0x3e845118d491439 0x3e8e78a872a9f43 0x289a7d2c5751315) (w 0x3e9e60b8a230cf6 0x71a7d4c3d51ed5 0x3eb61548fab84a6 0x262a7d7c1a700fd))))))) (q (q (q (q (q (q (w 0x26327d8c9ef0afe 0x27c27d9c9f10afe 0x2f5c7b54fb58afa 0x135c22d4fb781ba) (w 0xa127dcc64b0e2e 0x3e647db4fbb83be 0x37606e8ee9002a 0x1226244843b08b9)) (q (w 0x3ede034806b07ad 0x11827dec4d70e2d 0x243a7dfc48d09ae 0x3f0622e84610036) (w 0x3f0e4f5858913f1 0x28927e2c57313fd 0x161c4bc4fc78ac6 0x3f2e60b873a9f93))) (q (q (w 0x3f36175852b1c11 0x3e3a7e7c80d0e45 0x103c3034f8f816a 0x3f4e68089c09fa3) (w 0x5c009890f08bd 0x1d7c3a1490f8b5e 0x15cc19989d29fab 0x28b419389de9faf)) (q (w 0x38a671488ae9fb3 0x3f6e44a8b73003d 0x155a7eec013003d 0x3cdc0bd8fdf9f1e) (w 0xd541854fa99f52 0x3f8e3618a1c9fc3 0x1adc5ed4fe59446 0x3fa65f085a69fcf)))) (q (q (q (w 0x286c75fc6811d7d 0x3fae5108a2913de 0x26e2772cee51365 0x28845148a251856) (w 0x3ab44d34c2b939a 0x2f5c21e80889d5b 0x24cc22a8f4e9fdb 0x4c47f68f6a9fdf)) (q (w 0x3dae7d480dd1e6e 0x27725c1c2e51705 0x318e4e889d918c6 0x25fa7d4c58112f1) (w 0x3fce4f18ff18afe 0x27344dc82e506e5 0x3fde71a830e9feb 0x273c4d281cb1375))) (q (q (w 0x384620a8e109ff3 0x3e5e4e68f971345 0x4c7fdc573115d 0x3ff651585e3002e) (w 0x39264e38e491321 0x26b44c78fcd1365 0x3f364db89a7136a 0x3ffe00984f70105)) (q (w 0x3fb65348fed0b4d 0x286a487c3d5121d 0x3f427e3ca291f8e 0x3e647b550018ed6) (w 0x40167ef85aaa007 0x400e8018ee90801 0x401e32586450dc1 0x1dc2804c3330e55))))) (q (q (q (q (w 0x17fc2fe84190dea 0x2248038a91124e 0x1d242468673010e 0x169c128837b17c2) (w 0x251c5348d4d0b56 0x3ba48018f6b01ba 0x3e9c59a40dd9ed2 0x10662b989f886f7)) (q (w 0x15e450a4b358d02 0x400e04784009ed7 0x3cb2805ce350615 0xe4c4d44f2d855a) (w 0x3e944fe500d8732 0x40461758e08a01f 0x1812809c1c7010d 0x26da209c413082a))) (q (q (w 0x39c4bc4f8b9f16 0x400e0469002a02b 0x405e4e68ba51371 0x19cc33a84b90dc1) (w 0x263280ccf9904a2 0x116a80dc9bb1112 0x2bac5af501d8c9e 0xa9414f828495d7)) (q (w 0x4086325845aa03f 0xc2a280c5e30a01 0x1b0c50f502386a6 0x1adc50b50259432) (w 0x2f5a812d0250d7a 0x409e2d39005011a 0x4c09950299d42 0x40b61678716a057)))) (q (q (q (w 0x335a817c1d51375 0x276a818c9cd07da 0x335a819c9c907c2 0x40d64e689df07c2) (w 0x278281bcb17123d 0x272281cc9cf07c2 0x1b0c5224c6b98d6 0x273c50e8a232077)) (q (w 0x40fe24685fca07b 0x432820c56b1089 0x240e08889031bea 0x273a635c3ed18d5) (w 0x31ac3a94df587da 0x410e44d8ae1207a 0x40c48218c830e55 0x2d4192810ca08b))) (q (q (w 0x410c6378ea90e56 0xf5403485af2062 0x110c2e7904508be 0x410c58b8f9ca063) (w 0x190432790452062 0x173c2218f4f091e 0x3f7c2d74f9da052 0x3f7e2f18bd70bca)) (q (w 0x37d444d8ae118d5 0x25f2818c7530e56 0x3f7c22e50438afa 0x3d927efd0291f3a) (w 0x40cc44d8ae118da 0x325a7b2c7530e56 0x3d967b283250622 0x31c2823c1a71c65)))))) (q (q (q (q (q (w 0x4114192807f034e 0x2bac6365045a062 0x28844d18a291436 0x123c320864f208a) (w 0x173c7ce85e51fbe 0x3e3a575c4432052 0x3cdc2ab8f9d82fa 0x41168148a2b1fbf)) (q (w 0x3ac2575caeb15f2 0x34140424eb185c6 0x401436f80b52093 0x4034699504b8b56) (w 0x23747778a910cc2 0x64778504d8026 0x41462d78c6f209f 0xf54034806b0b4e))) (q (q (w 0x1b3c338505388be 0x16ba82acbe10cb2 0x216282bc5a71f3a 0x1b468288a91936) (w 0x21a82cc0db01a6 0x96e036825b01a2 0x96c125904d1d35 0x4136339905904aa)) (q (w 0x416e7778c9b1d19 0x40142e7904d0da6 0x155c82b84b908b2 0x4136575905520a6) (w 0x325c54cca990e55 0x34044e68ead138e 0x412c2e785e520b2 0x2da44eb50598886)))) (q (q (q (w 0x417e5b489c4a0bb 0x303c81f90371a02 0x413482c86b30dea 0x190482984590aae) (w 0x19c2826caeb20aa 0x4124036505387aa 0x4b6092812d2093 0x1ac26990511fd1)) (q (w 0x413480e864f00d2 0x93c33a504d95d6 0x418612a8672a0b3 0x340458b8c831495) (w 0x3bbc7ca887b112e 0x92c13880131d1e 0x415c25c906104b6 0x414c22c86730aae))) (q (q (w 0x4154320848d209a 0x303c8024a4b95d6 0x1acc36986d1121e 0xdd2487caeb1496) (w 0x415c2ab4a4b8732 0x193c269845d20c7 0x243e4879065a03a 0x269c4e383431531)) (q (w 0x34044e689911d5a 0x36c06990489533 0x16ac2ab85e51532 0x40741ea8443025a) (w 0x24ec5f086410966 0x212096caeb121e 0x34c71a806d1f76 0x67c7194fbb81b6))))) (q (q (q (q (w 0x2a647dd8556a093 0x4b437c866f2092 0xf545f0901d0c82 0x110c487893b0966) (w 0x26f2096d04d15d6 0x33c48f46f987ce 0xf4413a86f0921f 0x11642ab83cd02ae)) (q (w 0x2cb43a486f520a6 0x2bac82a812d16f2 0x178c00a412da0ca 0x29648184a998bca) (w 0x31bc00c81e518fa 0x169c2d790570b9e 0x117c1ea806900d6 0x3f7c8134a598886))) (q (q (w 0x27da52cca5915d7 0x367a7ddc9fb0ac6 0x40943a7501d8a56 0x41363248726a04f) (w 0x158c4ee505388ba 0x419e4ec89e120cb 0x414a834c1e10611 0x39fa52cca5915d6)) (q (w 0x5c40995053946e 0x3bc22d6c5ad0bfe 0x1ac33a893b04aa 0x41ae624845f07aa) (w 0x11642ab86312095 0x4b432d865520d6 0xd0c594506d94b2 0x3ab44d38eab0c42)))) (q (q (q (w 0x3fe46808f971322 0x24cc682806c9653 0x155c06980db0c62 0x1164221906d1652) (w 0x4b432d865520d6 0x5f48154b2994b2 0x19c42d780690db6 0x31245f0845b1fd2)) (q (w 0x43c48f502b8c92 0x2140ed81c7044a 0x2d40b881790cde 0x155c802904b0dbe) (w 0x194c7508459091e 0x169c594902b025a 0x1b82112ca590b56 0x4014825866f8116))) (q (q (w 0x3a862d384b90aae 0xbf2825c0d7123d 0x1ac828506d865a 0x414622f83d500d2) (w 0x3a6c74780150399 0x2ebc4e341cd8026 0x41c65d789caa0df 0x179a839d06f0d7a)) (q (w 0x40ac1128bc918a6 0x314e0968a591652 0x3414036904b0aad 0x243c2ab504b88b2) (w 0x22c370904b1266 0x8948288c53011a 0x4b4594902b0ca6 0x40141ea422594b2)))))))))) (q (q (q (q (q (q (w 0x96c2ab490f8b4e 0x1b6c83086730496 0x2ca61f68ab484b7 0x196c22c825b1dde) (w 0x178c096906b2056 0x96e52c8225121e 0x243e33882a70ce9 0x1c9a52ccfbb13fd)) (q (w 0x12346d9425b84b6 0x96c2f28fe90b56 0x17942d64225844a 0x314e1b5890084b7) (w 0x1d942fc83d10212 0x3aa400c87430e92 0x1ac24786490266 0x1c9c22f845d00d2))) (q (q (w 0x2f5c2d790571fbe 0x89481490450bc6 0x3aa61ef89d2891f 0x1dda01fc0b3007d) (w 0x4ca059c7431f0e 0x1a403585af209e 0x4ce247845f07aa 0x1b413a8b270de1)) (q (w 0x155c82b81570966 0x4cc3a490050b9e 0x1caa099c225091e 0x36cc2d5448f94e2) (w 0x12343a187770bca 0x12cc5f08749154e 0x4cc046893b17ae 0x2112096c225025a)))) (q (q (q (w 0xf7c4ee413385d6 0x29c679481d8844b 0x1a226d9c46716a1 0xe8c4de468982a2) (w 0xdcc14882449e53 0x15cc6034fbb86ea 0x279a7efd00f180f 0x1b82807ca0d1622)) (q (w 0x404e3398e912026 0x40a625c85e30b4d 0xf62815cbc90b4d 0x34344ee43d984f6) (w 0xbe25c802e9a1b 0xa12809c2552025 0x12e40325045858e 0x412e06b855680cb))) (q (q (w 0x413e82e8bb520bd 0x1d3a828cb731395 0xf844ec505da0e6 0x17044e0506b938e) (w 0x26d2839c9cf138a 0x26da83ac9c9062e 0x272283bc9cb062e 0xc22828cbaf20a2)) (q (w 0x103283cce35069e 0x1604821507b828a 0x41fe2e78600a0fb 0x1d3a840c70d0861) (w 0x269a841cc9b1a1a 0x26f2794d00d1e52 0x1cf480689a71672 0x2d360fb8b4ca10b))))) (q (q (q (q (w 0x2ed2843c5731381 0xd6406f50898d7a 0x26ca845c30f0612 0x42364ce89d911e2) (w 0x2632577caef134d 0xc3a847ca150af6 0x1945ce5091a0ae 0x2347c74b9d921e)) (q (w 0x415c79b8bd72127 0x425e398830ca12b 0x26cc84cc6bd1489 0x289a84dc317136e) (w 0x42664e78a1d2132 0x1b742f182af0399 0x6433a825b0b5a 0x42440f281c30382))) (q (q (w 0x1ac0348fb705c2 0x31ba12dc3d508be 0x415c2d789010032 0x19441a9876b207e) (w 0xf547df80dd04b6 0x1944325845f00d2 0x96e096845d0c8a 0x3e841bd83ed20e5)) (q (w 0x70c33a8bd9207a 0x1ac7db909103ca 0x2e1c5228e4886f7 0x40f4812873b1162) (w 0x16b61c58b9d1f4e 0xd4c2d690570615 0x96c22183d506f6 0x1914328864b08be)))) (q (q (q (w 0x2bba12dc12d08ba 0x192c1bdd0992136 0x4b422e86450ca2 0x1cb46d1425b84b6) (w 0x36c58b848d0b5b 0x2406096825b0aae 0x1dac21582790611 0x1b448083531c6a)) (q (w 0x4b42ab80dd01b6 0x31c2480c25b08b2 0x24041bd4aef8b9e 0x415a480c12d0ca2) (w 0x155c4808e4997c2 0x192c724490184b6 0x4b412d85571202 0x3412480c12d0e4a))) (q (q (w 0x240475089331792 0x155c06d806d01a6 0x155c84a825b08b2 0x9fc1854e4984b6) (w 0x2ae2750c731212e 0x289c4f08fa18d7a 0x39247c6503d943a 0x240609686511202)) (q (w 0x21c04480850399 0x41ce5f090629c93 0x41ca480c25b1202 0x4b412d89010c96) (w 0x1d0a12dc12d0e4a 0x4b412d89018e5a 0x19c448786e0825b 0xec46ce8bb884b7)))))) (q (q (q (q (w 0x41ce2be89e89773 0x7327d5cfab0029 0x16a2848cfab03fe 0x42422d4c12f0bca) (w 0x391c0ee86dd0a02 0x3efc04186551c92 0xf542d48e750912 0x391c7144655825a)) (q (w 0x277c1f38cd69c53 0x274c5a289f899af 0x254c52b509193ee 0x335c2b99090a12f) (w 0x3e5415386e299af 0x37c2f18311084a 0xec40d3903f0702 0x1a466b8e330eda))) (q (q (w 0x195422e8fbf1c52 0x3741ea808308be 0x39944cf4311825a 0x287266bca2113b6) (w 0x1d3c66b86c3169e 0x228445985a70b9e 0xe2c1d8861f14c6 0x7240f281c30702)) (q (w 0x193c714831117b2 0xf5404184430caa 0x4b473a845d01ba 0xc46515845f00d6) (w 0x3eac63f829d0e2d 0x2d9c6364655802a 0xf540418e2896cf 0x18c41574cd7825a)))) (q (q (w 0x5410282531c53 0x7c6d688a89ccb 0x178c732887b112a 0x110c1708771207e) (w 0x2ee2454c6490c82 0xec41c080830386 0x36b4043825c9b5b 0x335c45483b10702)) (w 0x3741ea80830b52 0x1ac034812d1cea 0xc4622e831108be 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,15089733908562725355524),(6,1153060607526346949),(7,37783396483965495401381892),(8,11363464596172608692259),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1080970574069645424),(16,1445724207110955067),(21,37782916652445147639250992),(22,270367),(23,1062978719642771663),(24,131404525985950),(25,106663500726279),(30,106663500726409),(31,106663500767381),(32,113261375971486),(33,109414427410578),(35,145140366901257),(37,11275534473),(38,13423018121),(39,13423149193),(46,15089778950057228369924),(47,586854610503392973041473765539),(48,7382745153),(49,197368914526267),(50,129758144454863),(54,13691617436),(62,14942214005766452543494),(63,828750302970847368),(64,7584071727),(65,120410080764051),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,12080996517),(73,107605761446326966176481300),(78,14056711752231344865312),(79,1711436585126027349),(80,563012082405703748),(81,208915598639181),(86,1270064574820999191),(88,126033542186047456325828627),(89,9335169525961855860940),(91,1269911),(100,10182981046451145187346),(110,1062977619862528191),(111,954848893111279762),(112,954862087519248530),(114,1396146674166128665),(119,10201784466),(120,10604445847),(121,10604437650),(124,745534),(126,12961514582984054673821333534338498564),(138,65798368007487139863547262943834980356),(140,15121510078609214046209153087049875460),(142,6936804533563641110676),(150,8707912661913830965434),(153,229254751731771),(177,77380144857966264442429647),(178,123156577083445),(181,76170812948735844625711162),(182,170428060811295),(196,1139513522209980564),(197,11806353092075854364703),(200,195717969240100),(201,1541621599501957116888347532460036),(202,10625756950164884652056),(212,864779649745649816),(213,1008894837821505688),(214,1008911880453079196),(220,5111781308807900498647422900568224),(222,1342132618984276011),(223,126034132481866612198375459),(229,1080962870575276073),(230,76171182108818195604684958),(236,10773132750418941878306),(241,98967523492005),(242,94569275629730),(243,98967322140834),(244,98967590576290),(245,98967590600869),(253,255039224581416696507137130500),(254,10847144907794660253730),(259,95668787273890),(260,126455112851618),(261,126455515512999),(262,126455515504802),(273,1117021365884354671),(274,1080969471201894459),(288,470968576149796767899684002923542193684484),(298,1058459173606678686),(301,8855500134100697202890),(304,1342130966160039973),(305,1459212463790161989),(308,8518921538190855140360151659233284),(325,6107414559),(329,1947341606001797778061369744162820),(345,11363487114170745593876),(349,96718677764131257546375213),(351,11215908654132681343016),(352,11216124826914795126824),(353,11216124835161333678124),(354,11216124835161333661736),(364,864788446912544936),(365,1080961229026328744),(366,594281343638898662748470952072),(367,72544183289042120400044100),(368,1080969475564863656),(392,5030621959832387978418869279146165),(395,131952670105653),(434,74961259993876903796998308),(445,9298240003516503851176),(471,2515206977083842388215272709423108),(486,139101912670389),(487,140754468823221),(489,1135012671898730676),(490,14228742341),(492,9298010295745849467036),(503,7583785007),(509,12886466746),(510,140754468716763),(520,131956428636255),(521,8302034746648737341625),(523,126458870415455),(524,128657088520298),(540,12027736557651680100423),(552,11953868503918762827842),(557,112163609419970),(558,116561655931074),(559,116561924366530),(560,116561924391109),(562,8892407134146174632096),(566,116561118240832),(570,13624737991),(571,126457260597442),(572,126457663258823),(573,126457663250626),(580,128107333345477),(583,4464382312605236477972),(595,12175256455500821782597),(603,7637866384454172639403),(631,1044948926493917320),(640,71939388288306286689861830),(644,2292152470062705267505270049783812),(648,12396644407632502292552),(649,12396716465226540220488),(659,77380107905914827313840288),(660,1080987069898670284),(663,122060489056415),(669,14647124667723489001476),(675,1603328202158407701),(689,8389533799),(712,136354475868312),(724,1013430326239125663),(726,75264229467173293030342808),(777,1612349146650714147),(786,56631493402695),(803,954869236425367636),(810,5192893616968061312465120770941086),(815,3121467),(816,927840490963058740),(823,1080995317645164703),(831,13577312605488443662409),(835,517249969158873018266992701427225173475332),(836,9445602264933326889115),(852,138554573168874),(853,93091900048575593386844185),(878,131957436268774),(879,112161730027669),(886,202317723713553),(888,1139541563380416668),(892,105565599031354),(895,77682376290325531360313508),(897,1085497817425494176),(900,8892380105951139209376),(913,237501088940082),(938,60479448293435),(956,14351864145614343290884),(957,103366643761215),(958,14499438098204019703812),(959,1769969080590188548),(960,14647012050793696116740),(961,14794586003383372529668),(962,14942159955973048942596),(963,14794631044877875544068),(964,15089787958356128956422),(965,4612194985665668808784),(966,3449209),(967,3481897),(968,3547457),(969,229253677752355),(970,193140408490507962174721302534),(972,3252489),(973,14315015698961427202052),(974,3416427),(975,14610163604140780027908),(976,14794640053176776130566),(977,14942204997467551956996),(978,128149162370373057381564435),(979,14351918195407746891782),(980,119860995285076),(981,14610172612439680614406),(982,233103042428978),(983,231453774987314),(984,72844901930781155104465056),(985,235302065684530),(986,3514711),(988,2367765),(989,3252501),(991,3186971),(992,3219739),(998,3514715),(999,3219749),(1000,3252517),(1002,3252519),(1006,3449129),(1007,1711436584052072507),(1008,3547433),(1009,3186987),(1010,3219755),(1012,17614096474918247351157474233877225490),(1018,484580037020678788696915828548167222394884),(1019,3449141),(1020,8744621485983115149468),(1021,3547445),(1022,20871847992),(1024,3449143),(1026,3547447),(1027,3383611),(1028,3416379),(1030,3547451),(1031,122608164495519),(1032,3219773),(1033,104579020214663601210482770),(1034,106663500726277),(1036,7584178267),(1038,70730351788226115544826010),(1039,3383643),(1040,2711877),(1041,3219781),(1042,3252549),(1044,3252551),(1045,3187019),(1046,3219787),(1047,3318091),(1051,208915598319661),(1052,3416405),(1053,3449173),(1054,3383639),(1056,3416411),(1058,229254751731762),(1059,3219805),(1061,106663500726289),(1063,195721459228708),(1066,208915598417965),(1067,3514721),(1068,873800593164091450),(1070,116558433779735),(1071,3449189),(1072,27918278712),(1074,9445818464106941358256),(1076,231454580465705),(1077,77378373754335464955224224),(1080,3383659),(1081,15532428756830967447588),(1082,3481963),(1084,3187055),(1085,873790697559441448),(1091,981901275388715101),(1092,170428463489049),(1093,227055728476219),(1094,1035934577795940454),(1095,873787398353469464),(1096,873797294629208116),(1097,900826588974825544),(1098,1053948976305422442),(1099,1116999371088609400),(1102,563016481458847800),(1103,1008912980031717472),(1107,1135013769598091388),(1110,207266331369532),(1111,954869784503271508),(1116,107605171330657843182632964),(1117,1603340847884378153),(1118,6107439163),(1120,986391685037899923),(1121,1062978720179380399),(1122,130857655943341),(1124,14647174186978827886626),(1126,4612100382032457539620),(1128,1387139475112747028),(1130,1058466322244468931),(1131,70124486727690471777525896),(1132,139103993340097),(1134,7600842277073078861864),(1136,210470662604424519479910858758),(1138,11806479219254303875113),(1140,7382507551),(1142,14462675240287337824262),(1144,1387144423317872681),(1146,138551887888469),(1148,66524480446500),(1150,8670956120073295003800),(1152,139104932954345),(1153,64382089111542030467760264),(1155,11363757331797856657449),(1157,9298240007917838893258),(1159,129758144315567),(1161,37782916629923850497703956),(1163,1603398571909218325),(1165,136354475704372),(1167,16644833432),(1169,76171182144862936817508547),(1171,1008912980031717497),(1173,1071986469458288813),(1175,8855509141296394911912),(1177,1008928925097934994),(1179,119856968712215),(1181,14698496159),(1183,544989435545452580),(1185,11806407135271785529389),(1187,129207516225731),(1189,170428664791065),(1191,16926806333680657260265480),(1193,24025817135),(1195,61662596385283664839377045),(1197,981897980142665818),(1199,195720317820963),(1201,1391646373677826086),(1203,1396146674367512598),(1205,14295834819),(1207,195727364816994),(1209,195727364816999),(1301,16644833492),(1302,105565196853305),(1303,15034024057),(1304,117111143178393),(1305,8560325192478562525320),(1306,544989436484976690),(1307,3121509),(1308,11363739320698083385380),(1309,14462598659850004201478),(1310,1582191371073917402547305542893572),(1311,986402131136774339),(1312,1711436585125814325),(1313,1711436585461358645),(1314,901179),(1315,139104127639708),(1316,3383607),(1317,94905288791508336031121434),(1318,9334926305739763105938),(1319,1724175665335251888982071854546948),(1320,1062978719374139562),(1321,1541621601013594069809542570573828),(1322,14499483139698522718212),(1323,1582216129875072045039775274549252),(1324,1135039062929473620),(1325,1071985916615409820),(1326,1139541013624758459),(1327,18740564065546316900671508),(1328,1396149973103820825),(1329,3481957),(1330,3984938122718229372978),(1331,869298094726176922),(1332,122060489056403),(1333,986391685037809818),(1334,3481959),(1335,2941239),(1336,1541591888941272553707278082113540),(1337,3088741),(1338,139104395993276),(1339,140754468577483),(1340,130306826412186),(1341,130305752391836),(1342,1630371791967707210),(1343,1630365194897940522),(1344,1071985917487964323),(1345,113262516822174),(1346,195720318345252),(1347,1603335349118509092),(1348,3383655),(1349,31133455732196262046629908),(1350,11363757331797856657444),(1351,195718640336932),(1352,9150512897751291936888),(1353,6369414459848860486064506487029797),(1354,3088681),(1355,195719982514212),(1356,1013432526403125411),(1357,1711436584387829820),(1358,36574175502958527894716457),(1359,544996034964029478),(1360,242661940067096226279310377001),(1361,31132348864501445294366740),(1362,4464364296557258113044),(1363,139101912703165),(1364,15975132598552018321428),(1365,9445818456959444656288),(1366,6510305339),(1367,4058747620859293802546),(1368,2548021),(1369,6491123774564741343056225133461536),(1370,1826878),(1371,3416445),(1372,901185),(1373,14295867587),(1374,544996034964373545),(1375,1139515171880214682),(1376,77380144655278989221634208),(1377,7584071759),(1378,1603350194404778020),(1379,8892402629445357707420),(1380,647230),(1381,122608432963758),(1382,563016481458626613),(1383,794689),(1384,3088705),(1385,544992184458739750),(1386,196828621234246),(1387,226506308091940),(1388,2629943),(1389,14295867593),(1390,7584145470),(1391,139104396091548),(1392,3416421),(1393,3416373),(1394,663631),(1395,2629941),(1396,1396151622572638246),(1397,1053962723623739578),(1398,794686),(1399,14966849722),(1400,196820165517350),(1401,196819494158374),(1402,196819964190790),(1403,196820165517382),(1404,139104396083425),(1405,128651249950725),(1406,37782326334113491792052260),(1407,6912983119),(1408,140754468479157),(1409,986392784549527699),(1410,1387139475112755220),(1411,23892639749),(1412,11585118262331840045082),(1413,869297544769216676),(1414,208915598811196),(1415,1711436585461358651),(1416,1612349146651181129),(1417,1612349146919657545),(1418,89464679944441726964629529),(1419,14295670937),(1420,770113),(1421,532503),(1422,62129319952446),(1423,794683),(1424,14228070405),(1425,9445818463007429755055),(1426,1826881),(1427,1957982),(1428,1826875),(1429,8301904120816382165128),(1430,16980517057),(1431,1153045214564720797),(1432,277330609097560008754959876102),(1433,196271215050844),(1434,1053958869426839661),(1435,93090424349585941761245209),(1436,1711436584052072501),(1437,208915598762076),(1438,9445602257235134496829),(1439,1603340847549161545),(1440,1441187618846318624),(1441,623994323983120713868731203652),(1442,7181492289),(1443,1396149973103845398),(1444,1396146674166186009),(1445,13135216819544397938756),(1446,1396172513696243753),(1447,208915598762044),(1448,1612345298024710185),(1449,16980082797),(1450,93095146734081010892685348),(1451,1711436585126076501),(1452,11437274092115052609561),(1453,14351940706808008589316),(1454,1603350193397932105),(1455,196819762864169),(1456,15385070979222629425188),(1457,13577312604388260913200),(1458,1396151622572638230),(1459,1035896640953155644),(1460,901217),(1461,7584178273),(1462,486442641329111076),(1463,195720250826797),(1464,544994935116857380),(1465,7584178270),(1466,869298094323507353),(1467,13577312605488510672937),(1468,140754468872427),(1469,1387139475112796180),(1470,11363464596172608708628),(1471,227055728476210),(1472,227055728476213),(1473,11584848046354197815322),(1474,196819964190755),(1475,3449191),(1476,4058747620859293614121),(1477,1612349146651181097),(1478,195728975347780),(1479,7584145502),(1480,1603340847884443689),(1481,1387144423384981540),(1482,4169446102448839639090),(1483,851282594758877330),(1484,563016480049299512),(1485,563016481123303480),(1486,8855500134100697309386),(1487,6510305345),(1488,1657386792527847503),(1489,206716306726965),(1490,1711436584052023349),(1491,96718677547956825762431021),(1492,1603398575265251426),(1493,14295793685),(1494,1711436585461702748),(1495,770107),(1496,1603343596931948585),(1497,196819964190793),(1498,7382507579),(1499,3481969),(1500,64080189725060445274079378),(1501,7859218298442515480729),(1502,1711436585126076507),(1503,129758144053359),(1504,1657393389933281360),(1505,563009331411722262),(1506,3800470670434114019348),(1507,13577312604387119996969),(1508,1080995317645312223),(1509,11363464597822077575204),(1510,1711436585125814331),(1511,14295736477),(1512,981897982089142466),(1513,1139543212782231701),(1514,495455339551440964),(1515,128656686538949),(1516,15705358435),(1517,8633941019887496151101),(1518,923343489412317364),(1519,901211),(1520,13624737989),(1521,507935),(1522,31),(1523,1153060607526346938),(1524,131957302050973),(1525,172627352576026),(1526,881511234947454604767563907076),(1527,1071985916682657962),(1528,4612194985665668710460),(1529,4612194985665668546608),(1530,196819964190758),(1531,1085498367852257482),(1532,72846562326919315621159088),(1533,119860995194963),(1534,104466155388989),(1535,563012083210747952),(1536,7416419872882147139734),(1537,855787295844130979),(1538,1630397080936497259),(1539,14228324473),(1540,116561655308372),(1541,8301940162808614428822),(1542,1058450378654703791),(1543,1826926),(1544,1058450378654703779),(1545,7181492318),(1546,1013431975708008608),(1547,131957099831405),(1548,1044949476249239623),(1549,116560313409685),(1550,1049461872708362409),(1551,1053958868621434964),(1552,77379554359468630784475293),(1553,1153058407294894249),(1554,1117009268773757081),(1555,140754468479163),(1556,15034122440),(1557,940910601334190783687191593080),(1558,93090719474970923953963037),(1559,6510043167),(1560,794655),(1561,911217564834510601242796245039),(1562,1067482319001313434),(1563,1711436584051974173),(1564,1711436584387518493),(1565,1067481766225600674),(1566,1058450378654703789),(1567,132507057873052),(1568,9445818456959444689056),(1569,112162871140533),(1570,71938096872088344611627174),(1571,7416419872882147139732),(1572,1062978720179642575),(1573,13577312605488510902349),(1574,9445818463007429746864),(1575,9445818460807802511536),(1576,77378373745326615895974041),(1577,74960485181075215703277716),(1578,1153045213625196697),(1579,7382769726),(1580,1121502422638174372),(1581,136905372475561),(1582,129207516225743),(1583,9187383865151929393302),(1584,1153058407294771353),(1585,108207716328602570064748608),(1586,195720318378052),(1587,107603031895715890569510980),(1588,105565599285306),(1589,13135135725056975994943),(1590,1603407919570575428),(1591,1004404981955256466),(1592,12886425694),(1593,126458804101314),(1594,122609439637699),(1595,1058468521871622306),(1596,1085498367852232860),(1597,8892402629444485013660),(1598,136351925076062),(1599,131403384914083),(1600,1008928922883293336),(1601,92369178271801),(1602,959372835851509917),(1603,1071985916682657955),(1604,11806479192865622130736),(1605,1044957722989633672),(1606,9150593986731625611357),(1607,1396149973305196582),(1608,15034171487),(1609,98967321780281),(1610,206720266993785),(1611,864790095776915513),(1612,3858156880637391879129872562009310750438457350),(1613,6308765755),(1614,170980971003954),(1615,126458065084500),(1616,8265069193209423577184),(1617,140754468823233),(1618,208915598368813),(1619,123159530864692),(1620,123159530913850),(1621,138553499222140),(1622,1878054926186668085),(1623,104575551794423932041486355),(1624,1703910586891928834940339568640004),(1625,77380144857966262831554733),(1626,229255355711538),(1627,9445872512797410001002),(1628,6510092347),(1629,206716306628649),(1630,1582216135013560243774555336785924),(1631,14056842373115293614154),(1632,170428262187030),(1633,1153058409375342745),(1634,116559507824680),(1635,123159531028576),(1636,11363487112521276825641),(1637,11363460092572981370921),(1638,96718530190178667869995049),(1639,2089281327771039405301756061679620),(1640,109962438058024),(1641,126038375449184045097173028),(1642,126038375449184045097173033),(1644,569483248557709473859642834972),(1645,13577312604388932198473),(1646,1693459025088544889),(1647,2515296122368746694291070814126084),(1648,1744917),(1649,14351949740946371952644),(1650,1400655222199984169),(1651,881506398395621404264207106084),(1652,11363739317399145783337),(1653,7584178235),(1654,9445872496855834173626),(1655,128657827389637),(1656,11364153649114821074994),(1657,1603340845535633449),(1658,1697916437710413865),(1659,14295851208),(1660,1117024657037156446),(1661,70124486750212318741995656),(1662,9445813953358609318048),(1663,89463204128345290686382105),(1664,123157383282747),(1665,11363577187812761837597),(1666,1071986469458256035),(1667,11843079942089057124372),(1668,12765570287955625025562),(1669,1080992566315180096),(1670,1080990367291924544),(1671,1603340846676647972),(1672,10920972421984172711972),(1673,136355146301539),(1674,1333096278779002897),(1675,15347943297296510533668),(1676,7584145505),(1677,1085491219013312672),(1678,10625756978752388317212),(1679,864790090810351668),(1680,1053965465556934752),(1681,1008905280698359860),(1682,1080992565509873716),(1683,1080990366486618164),(1684,128654940856372),(1685,14124629654013445671652665942165471236),(1686,197368914526258),(1687,11363577187812560371741),(1688,90069069184355891866329122),(1689,544968544220520489),(1690,1603350193733214249),(1691,11364153649114619723812),(1692,196271215050812),(1693,756688304107593768),(1694,1947341606001797778061369811271684),(1695,29621708098817222693388308),(1696,7382720591),(1697,14462598669197799194630),(1698,114859537981652103437107245),(1699,1135012667535900731),(1700,7181492286),(1701,933444572722413705096765423620),(1702,1058467972921122988),(1703,11363613216609780801565),(1704,1153045214564720793),(1705,98966449619093),(1706,10920724722354997215240),(1707,1333096279584350215),(1708,1947304454500553425822304321011718),(1709,138551887888481),(1710,1333096279584350225),(1711,8892344075503913148569),(1712,72544109475046431921832072),(1713,1744965),(1714,131954818023521),(1715,1711436585461309493),(1716,13577366650333440614441),(1717,14056689230934203318292),(1718,7464679435843839488376080238477352),(1719,15532428756830967447572),(1720,10920972421984172711944),(1721,1711436585461358637),(1722,1711436585461309485),(1723,7583703087),(1724,1603343596932210761),(1725,89462576903015238763577379),(1726,6912958543),(1727,13134590733973505613865),(1728,8301904129062719357064),(1729,116561118437440),(1730,63140865368408026115770579546793967620),(1731,131955623403632),(1732,109964048670784),(1733,4169446090902021226537),(1734,1878059875398467634),(1735,413832544966538669154628069132443368849432),(1736,7584178238),(1737,113261375897751),(1738,8560194582591139291289),(1739,11363464596172608577555),(1740,7890624882221308542129837755727878),(1741,900826588974825593),(1742,869297544567750809),(1743,486442641329258546),(1744,1630365194897940554),(1745,9445746390017544257688),(1746,9445872500154368991384),(1747,11363640238757300838436),(1748,959370086870974617),(1749,15532644931812305838116),(1751,563009331411722281),(1752,8744810636617775857818),(1753,1612345298024734761),(1754,4464621033075992297528),(1755,104466155413658),(1756,76169411041232688092774554),(1757,170980635459634),(1758,231454446207044),(1759,209464213651524),(1760,1153054010859135136),(1761,126457663250629),(1762,8892375602350102462600),(1763,1153060606049755323),(1764,18776927656597554358921924727409786884),(1765,29621708139352918277373974),(1766,255037108223340089959562477572),(1767,9187564030580252770440),(1768,138554371817629),(1769,959370087072440473),(1770,1121513417821560985),(1771,815245002385178787),(1772,4612172461069388365874),(1773,130305551278274),(1774,745537),(1775,230905831325756),(1776,1751954682080706564),(1777,1396151622773940262),(1778,544994935116832809),(1779,8892375602350102446216),(1780,762599174861357561160967536676),(1781,927837191354384408),(1782,1396151622371262502),(1783,8043739782374401204373),(1784,544997684500004920),(1785,11363685296194319745077),(1786,138550948364351),(1787,170428060811311),(1788,11363487114170745634861),(1789,58640023424193627449081977),(1790,139103321989308),(1791,71938207566063035659657382),(1792,71939609532131683140452521),(1793,7584096335),(1794,11806208975238511067165),(1795,7583948862),(1796,4169446102448839475241),(1797,869299194237984938),(1798,23891640325),(1799,1541621604640814286542195166150660),(1800,1013431974902620345),(1801,1616823055907340310),(1802,7158066367311622643809),(1803,940939008839930961200228819026),(1804,1711436585125978189),(1805,1711436585461260333),(1806,7018411948854286449054533474811925),(1807,1711436585125912645),(1808,14021128846211247677481),(1809,104576178997238185388007450),(1810,14352066847730554765318),(1811,1121528811856863416),(1812,70428452244094901208563878),(1813,14020088499304699224117),(1814,130305349746844),(1815,792374714829109685930913316909),(1816,1711436583985127484),(1817,1085491218744877216),(1818,112163139592373),(1819,1153054010859307209),(1820,140754468872379),(1821,1878060973500547109),(1822,136901614280841),(1823,7870515798429806254981881165643780),(1824,1067465274222354596),(1825,1035951070872600615),(1826,918837140670292132),(1827,1062978718233223331),(1828,9298240003517040574610),(1829,14020507397294648033377),(1830,1139515171880214698),(1831,77380144857966264442167465),(1832,6912720943),(1833,925743),(1834,562996687028002841),(1835,11437526296993122795542),(1836,1711436583582269469),(1837,1711436583582310429),(1838,1153060609002840245),(1839,11363757335096391540756),(1840,96717496956336108619628573),(1841,117269973957713831009583108),(1842,576949881373984298051516522654),(1843,14021128878653820608619),(1844,6308765727),(1845,11216124833512066236456),(1846,11806407135271382786080),(1847,116561924382917),(1848,1396146674166186003),(1849,1071986469458370723),(1850,139104060137653),(1851,94569476980901),(1852,4612194984563271229481),(1853,1121528813937238169),(1854,170428664815654),(1855,1711436585125765173),(1856,6913007695),(1857,11363577188362316300313),(1858,37782916625420250870333460),(1859,810737553594581141),(1860,170428262187046),(1861,138552693194849),(1862,927847088032825408),(1863,1035941175671111782),(1864,131405465313438),(1865,70125113957525223174881433),(1866,70125113957525223174865049),(1867,8560244123836442230920),(1868,70126183994798782717378696),(1869,1135020367473262716),(1870,138548666662997),(1871,9298023808193998979221),(1872,1121524412468011156),(1873,131956429430987),(1874,1008926177526521949),(1875,195720318345284),(1876,954868679756472379),(1877,1080966173539803194),(1878,837768498012176421),(1879,4612172461069388390450),(1880,12483723315),(1881,495455339551465540),(1882,495455339551563849),(1883,4612181473217183555652),(1884,562165081495519316631958159016609311752198),(1885,586854611093760847591421329563),(1886,1121499673456353444),(1887,563008784206209092),(1888,188021991850015),(1889,855786745148817573),(1890,1004412131129745566),(1891,7382745147),(1892,70126220762172394527023240),(1893,1035926878731247668),(1894,5192893617573520432040601749684385),(1895,864788446912536744),(1896,1080962875004870708),(1897,873787398823288983),(1898,170428262039574),(1899,1657439569421647980),(1900,9187383865151929393300),(1901,101716705083529),(1902,77380144848943669944123561),(1903,109963243364404),(1904,72846562344937564031951017),(1905,72845197051658138817970329),(1906,1053968768722395188),(1907,8080592741425252483229),(1908,14698406047),(1909,119860459299015),(1910,139104932946113),(1911,927843789497942074),(1912,8707921659766498492578),(1913,131954281152575),(1914,1067456477927940244),(1915,103915929772194),(1916,138553095847998),(1917,1085494517682479270),(1918,93091309752765234681323556),(1919,2210970833029067331860461986643972),(1920,855787295844180131),(1921,139104395993275),(1922,1139522868595875996),(1923,139101912670395),(1924,112163139592379),(1925,65893504672012992762839186),(1926,7674750867053080805528),(1927,7584047183),(1928,140754468872373),(1929,1121499673456353443),(1930,105563317805113),(1931,1139539911093215405),(1932,104576695492558151838416922),(1933,1067457577909444781),(1934,8301904129062719373460),(1935,72846562344937562890952873),(1936,1080961229026295973),(1937,14020660531781639405628),(1938,864795043109781656),(1939,37783101322573157069455401),(1940,864793395117137981),(1941,633898146676441610717519790248),(1942,9445818463005819003055),(1943,96718677547956825762471968),(1944,58337459986447837458366600),(1945,14056698240332883968026),(1946,1697919189106729001),(1947,128657558904986),(1948,72846303896839356083912840),(1949,1153045213423902880),(1950,1135019818724311220),(1951,9298194960917522522197),(1952,105565935427742),(1953,72846562340426815028764842),(1954,8892402629446632571036),(1955,421967250374600801396880577554948905107460),(1956,986391134141128853),(1957,1947341606001797800579367948124164),(1958,4237642504136405637113980894198707373828341764),(1959,16644833480),(1960,139104060276923),(1961,15034122392),(1962,131956429455472),(1963,1080992567657218132),(1964,1135039063197188190),(1965,131956428636245),(1966,64080005230591513344573586),(1967,1117015317832958159),(1968,9335169525961855860923),(1969,131956428710000),(1970,2810212437529496081217210708451844636080324676),(1971,1564766),(1972,1827007),(1973,138553498501241),(1974,1135035764393869406),(1975,8486285993711320203427),(1976,136354475212895),(1977,8486434612499023429795),(1978,1080990367828803655),(1979,1080992568865325150),(1980,959372836119945369),(1981,881484038617951225741583335492),(1982,138553498501215),(1983,1080992568865177662),(1984,107603032057855374236033092),(1985,127248076626593098325008452),(1986,116560715472954),(1987,139104060276929),(1988,131955623329875),(1989,108207716346633461786116148),(1990,76171182108828090672513192),(1991,102265185853589),(1992,1080966173539754042),(1993,1080990366889386042),(1994,72846562344933714600403120),(1995,9150666026737168875640),(1996,129758144225455),(1997,131956832206910),(1998,122608030015637),(1999,72544183289037725239132228),(2000,7584145473),(2001,206721072169081),(2002,136349643374677),(2003,138554573144173),(2004,102264782921786),(2005,7600900822769125843102),(2006,860290344910356643),(2007,8301904129063054942344),(2008,136352864862328),(2009,138551888117884),(2010,138551887888505),(2011,1135019818925662394),(2012,5192913425520954092845508001808560),(2013,6369414459848786694579663816376346),(2014,77380144857966262630260912),(2015,128107333427397),(2016,7822320315492702863515),(2017,1053958874460004458),(2018,138552693194873),(2019,1135043461647220856),(2020,837753100084879418),(2021,1711499815500619836),(2022,594281949503887127052358582324),(2023,173179658715186),(2024,9445746390017611653309),(2025,8265096210409544024148),(2026,139104932954305),(2027,116561118437433),(2028,1116998272784212021),(2029,8855491104356890198110),(2030,72543150109230114912059504),(2031,16644735128),(2032,846776247090618516),(2033,1135033558256967787),(2034,1135035764393869423),(2035,70729244834918368939991101),(2036,122060489162949),(2037,76171477274750968008736836),(2038,8634076146023091626146),(2039,74961665961871858824659090),(2040,116558433779785),(2041,116561655562324),(2042,777501304935034428973220593690),(2043,918840439003709588),(2044,9298239979326845288572),(2045,954869784503271545),(2046,614085665180620895000626184313),(2047,8228234248008869593235),(2048,9187491972985677930685),(2049,13893099706),(2050,999919528095203486),(2051,9187555037125228961966),(2052,25233924161),(2053,918840439205175444),(2054,864790092890742843),(2055,108207347366699492606492768),(2056,4169446102448839548969),(2057,39881627104115277281023180606786486418),(2058,102264782405655),(2059,114857103286218826661691484),(2060,594282554151345458040014332077),(2061,11438116331772267429950),(2062,486442641530585138),(2063,8707723493685574607012),(2064,9187564044324349452482),(2065,1121502422705283220),(2066,131957100691567),(2067,131957100691550),(2068,129207717552335),(2069,8855513642150397698250),(2070,77380144857966262831554735),(2071,1135006070465699877),(2072,76170960549684191529828408),(2073,1053947878404079679),(2074,9150639029329465917560),(2075,136354475974837),(2076,1135012671696896063),(2077,7181492283),(2078,1135039062929309820),(2079,9445782428162425692357),(2080,1878054927059009559),(2081,109961364316184),(2082,71333744647248522018898084),(2083,1085491218744877209),(2084,1085491218744877215),(2085,14295474329),(2086,136355079856297),(2087,123158188736622),(2088,131957100331102),(2089,1607853793696243765),(2090,614091105974102074567610114216),(2091,120410080755861),(2092,1062978718233108643),(2093,7600923351763050020958),(2094,131956831895646),(2095,123157785460794),(2096,8781713157804248031390),(2097,120410819084474),(2098,1080969472074637376),(2099,1135039062929309760),(2100,846777897163530409),(2101,1035933479894564927),(2102,11363739317948901638164),(2103,126456320278622),(2104,131953878499422),(2105,126457259958374),(2106,8855491099960051826794),(2107,1080966177231274096),(2108,918840439003750564),(2109,96717496956335008839499805),(2110,13423018105),(2111,140752589160543),(2112,633898146491870578942523408544),(2113,1080990367291785275),(2114,14020390289414376366172),(2115,116560715784250),(2116,62129319714875),(2117,75263454537274165730443410),(2118,93095774477390448622878779),(2119,138553498730620),(2120,1053968770870542420),(2121,113811936993429),(2122,1053962722549907605),(2123,59485042092705778777039635222508912644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473639,get4 s2473639 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473639 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28aa454c1c90c41 0x2adc7e543118622 0x18ac81e886719af 0x40947cf82af03da) (w 0xe041c583b105c2 0x1b7428081cd04a6 0x16a47248e4717b2 0x227a170c0831cea)) (q (w 0x422a6d6c8af0ade 0x2dda84cc3810386 0x288c4f0909b8d6a 0x3f2c4d28a1d144e) (w 0x298c57088b31106 0xec45ec8fa70c36 0x36b472390990716 0x192c328864505c2))) (q (q (w 0x1224034806b0622 0x110c22f845d1f7e 0x3741ea80831cea 0x93472442e1825a) (w 0xc46621806d0702 0x34c06d865308b2 0x22342e78c128913 0x94412688951fda)) (q (w 0x1164621806d0702 0x42662ab80d301b6 0xb341c08305045d 0x77400a825303fe) (w 0x366e6cd8896860b 0x3fa449d85e3060a 0x42645f08659009a 0x155c0698b170912)))) (q (q (q (w 0x225c2c0888e860b 0x310c0368381049a 0x34c06d8b1708b2 0x8047d544898aae) (w 0x24ec2f18d9b03ba 0x12245f0865b1fd2 0x39d4182855701a6 0x122606e812d05c2)) (q (w 0x5438582cf1b45 0x225a447c5e31cca 0x24ec26b888f20fa 0x19045f0845b1fd2) (w 0x39d406e83050912 0x34c06d8b17025a 0x227a182c2e10aae 0xe0412688971c2a))) (q (q (w 0x1642244cc4300da 0x34c182848908b2 0x37458b855701b6 0x276a182c12d05c2) (w 0xec47bc44898d02 0x116432583108b23 0xe041d885ac8623 0x368a2d6c01504a6)) (q (w 0x19343b381e518b2 0x135c2f185ad1c92 0x116c7f4893b00d6 0x4b473a831117c2) (w 0x34c06d80dd162e 0x1c9417083050aae 0x36c18845ad860a 0x21ac16c431181a6))))) (q (q (q (q (w 0x193439687311f72 0x24ec2f3808f09fe 0x36c640845b00d6 0x173c5f08e471686) (w 0x3742ab83111fd2 0xb8473a85ad162e 0x24cc1828443025a 0x39d406e83111fd2)) (q (w 0x34c2d6812d060a 0xc1439282e10aae 0xc1612c838885c3 0x17f2188c3e713b1) (w 0x1a2c67a45ad8eda 0x223e81789a490d7 0x1172110c221055d 0x9340e3489f8c8a))) (q (q (w 0x3eac10280149267 0x173c7ed8f5f1687 0x20c49d85a703d6 0x11741ea806b0c92) (w 0x320609682e108be 0x33d67f685cf1fb5 0xe0413f86331265 0x196c22c806d049a)) (q (w 0x38a26cdcf370252 0x545a18253044e 0x3fa47a782010bc6 0x4c467a8d9b0c92) (w 0x3746408f37025e 0xd0c49f4227825a 0x225443d860b03aa 0x24fe22188971122)))) (q (q (q (w 0xca402280e7129d 0x3206340888e929f 0x2d0c67ac5e31e9d 0x24fc22d806b03d6) (w 0x24ec17086430106 0x89c3208fe917c2 0x2c9c3384227825a 0xd0c435872a927f)) (q (w 0x224400f887b114e 0xe0a435ca69112e 0x944036855702ae 0x19cc26983d50b4a) (w 0x21ac2e78631127e 0x4b417080dd0886 0x18c4338486b844e 0x89c435864917c2))) (q (q (w 0x22461df874890d7 0x19c41e084d300d9 0x21ac31887491e2e 0x21ae113812d01ba) (w 0x225e320864320a9 0x96400a812f0711 0x3124461889710d6 0x89e09680dd044e)) (q (w 0x1b2435c3e713b5 0x169c2d584d30252 0x28845b38a28912f 0x89e1138726927f) (w 0x187a624cf811439 0x2b845ec8f7b111e 0x366e49f8cdd1136 0x19d270acb271f29)))))) (q (q (q (q (q (w 0xe0a714c5af06fa 0x2c9c7a24e658b4a 0x173c810806b00d2 0x3dee113864b1fd2) (w 0x399404187251c91 0x3740968c11044e 0x401c5f04e659ef6 0x399461e8d4c9ef7)) (q (w 0x399609680dd0e92 0x3c242ab81571b71 0xb8426985a507aa 0x4b471480dd025a) (w 0x169611389011cca 0x12e40438f7b0ce5 0x38a45a190129c53 0x134c81084b9025a))) (q (q (w 0x3534097837d04fe 0x169453485a70b56 0x1696113812d1cca 0x20c44a8c131119) (w 0x119c545488d8c7e 0x1d3c36181d513d6 0x304c4cf4a8b97b2 0x3b9475b4a8b9516)) (q (w 0x2a2e54589ab136a 0x218c17183291551 0x26744d98c4903aa 0x5ac2ab80bb1516) (w 0x192c326863f08ba 0x11762e7836d0886 0x22cc4418cdb1e99 0x298c57088930a7a)))) (q (q (q (w 0x39246338645113e 0x229c00f86b70cfa 0x165c44a88151096 0x227e67780830886) (w 0x1174545c725204d 0x3c0444b445d8b9e 0x3743a4845d1fda 0x1694113812d05c2)) (q (w 0x173c446889e88bb 0x1da432a488d99de 0x135c1ed81eb1ee6 0x193431f902100d6) (w 0x16bc1be81291276 0x89c22e888d19de 0x409c2d2812d05c2 0x89c2d287250b9e))) (q (q (w 0x3dba0f5c2271202 0x9fc0478fe90ca2 0x225c5eb837d0e4a 0x7ac2d385ab1fda) (w 0x89c09685a508ba 0x1944878016825b 0x3ef403640659276 0x276a0f5c249054e)) (q (w 0xc4436182279632 0x3c22170c7530e9e 0xe041708e1509ae 0x37432c82cd03d6) (w 0x10f403285af0252 0x3c246cd445d825a 0xb2414285a58716 0x193c03681e70492))))) (q (q (q (q (w 0x178c00b845d08a6 0x4a42e7801d0886 0x10f42d7893b00ca 0x13fc38b445d825a) (w 0x9241c044f189e2 0x3d3a446c0170cab 0x9c41c0445d88ba 0xb24142489f89e2)) (q (w 0x79c44f80170492 0x193c03685a5003a 0x374221845d08a6 0x16bc49d80650252) (w 0x1c5a22ec12d087a 0x310c26b85a5964e 0x5c16681eb0702 0x173c06e865919ea))) (q (q (w 0x9c427880169203 0x1b462183810492 0x37422e890108a6 0x10f42d7893b0252) (w 0x227c00b445d825a 0xb240f582849203 0x9741c04aa99202 0xa6c1c04c49803a)) (q (w 0x135c62486d70e2e 0x740f38aa900da 0x18ce31982ae9553 0x1b5c1be806d04f6) (w 0x3745548cf5002e 0x4a403286410c86 0x4b421e893b0b5e 0x40b41ed4c4988ba)))) (q (q (q (w 0x1b5c624806b09ae 0x3745548cf5002e 0x16bc49d80650252 0x190c320812d087a) (w 0x240412e4aa988ba 0xa6c0f54901803a 0x24061c0890103d7 0x226c55b857d1e45)) (q (w 0xcdc4c94c498e56 0x31266248c678666 0xec46248b1913bd 0x190c55489010716) (w 0x173c06e845d0c82 0x1942d781291276 0x5a22ec12d087a 0x1b437f82491ebe))) (q (q (w 0x19640f3845308aa 0x88414246ff803a 0x1db42f342218492 0x2aa65b38fe29203) (w 0xe8c4ec4cdb8e9e 0x366e77286c3143a 0x3fac7e18cdb0e9e 0x115c480c5cf1202)) (q (w 0x33d400b822100da 0x37422186ff0c9e 0x1962110c70b0dea 0x11547fe46ffa0f2) (w 0x5c2f187730dfe 0x74036824904e6 0x278c75f89f68dff 0x115c7e1857313fe))))))) (q (q (q (q (q (q (w 0xe0422186ff08a6 0x216c43886668dff 0x286c63686810d86 0x110c37f8a291442) (w 0x8841c0823b17b2 0x173c170422181ba 0x115c67a89008dff 0x110c37f8f0908a6)) (q (w 0x3f0c5b38f6c9203 0x2404621845308ae 0x110c110838b127e 0x3fba110c1290b9e) (w 0xa1412480170bc6 0x79c00d806d08c2 0x320430f41e7803a 0x2b847e1860b18ca))) (q (q (w 0x1d3a480cc951136 0xea41d5879b1c4a 0xca43a98aa107ea 0x27f44d182e30c16) (w 0x26e45148a2113de 0x240447b893512da 0x110c0f384c108ae 0x33d400b41e78b9e)) (q (w 0x3ed2480c06d0492 0x2b841138c650d02 0x277a636c72b1136 0x2ad46368c8187ce) (w 0x7941848bb9064a 0xe04480806b08ae 0x6c06e844303ce 0x1c2c09485cf003a)))) (q (q (q (w 0x79e11086430c82 0x1dcc2f18633002d 0x16bc1be893b1e12 0x1db47a74633887a) (w 0x4a4319806b07b6 0x16bc320870b0dea 0x31246404633887a 0xe2c31983b1156a)) (q (w 0x884320864303ce 0x24ec2d780dd08ba 0x79e096843d00ca 0x3bca110c2492089) (w 0x11763a9822716e6 0x2232110c3b30441 0x33e4510463399ea 0x115406e86328deb))) (q (q (w 0x18ce094845700da 0x173c3198f0908b9 0x15cc37a463388ae 0x79c31985cf1eae) (w 0x10f403285af1276 0xe8c55041e7825a 0x79c448806c8c67 0x4b421e85af0252)) (q (w 0x3d7c78185e68e17 0x79c49d870b08ae 0x3c123b9c12d087a 0x265a446c74908ae) (w 0x410a480c9ad03aa 0x8ac116858d0222 0x1d0c2fc8631055e 0x1bd4329865b0406))))) (q (q (q (q (w 0x24ec2f180170b9e 0x3d5c73a801b01c2 0x1d241be85cf111a 0x16bc09484530ee6) (w 0x4b421e80650e16 0x223451581e701ba 0x10f42d7812903ce 0x40c463e4111825a)) (q (w 0xb3c00b41e7864a 0x8ae3b685e3085e 0x173c11581e70371 0x1a457584608373) (w 0x1942d7801b18de 0x79e0968111087a 0x193c0f28f652069 0x110c0dc81e70c82))) (q (q (w 0x2e5c82b85cf003a 0x31bc0a680671276 0x10f403285af0036 0x6e606e812d0222) (w 0x6e40f3c5cf20a1 0x4b421e811100ca 0x8ae5a4897e8373 0x16bc49d8b970e91)) (q (w 0x10f400d81110372 0x1a044e44111825a 0x18c638485fe8373 0x169a329c60b1445) (w 0x446096843d0222 0x82438686f71889 0x7422b860700da 0x196e3b3863f0c9a)))) (q (q (q (w 0x1d9c32d8fbf0c0d 0x4a42f285e3002e 0x169232dc43d0b5e 0x1d9c22b806d0592) (w 0x1d9c16785a48e13 0x27ac5b389f08b4b 0xe041c590910ae2 0x196c2fb87090b4a)) (q (w 0x18fc32585cf0886 0x4a40f580dd121e 0x4443b3843d0b5e 0x4b42f285e3002e) (w 0x15c42ba897c83d7 0x196e21e90628b4b 0x10f432d8fc10b5d 0x4440f585e50c96))) (q (q (w 0x4443b38743025a 0xb54398842a83d7 0x196e03687691e12 0x1d3c1138d9b1551) (w 0x310c396889e844f 0x18fc2e785e7044e 0x7ac06e84430cb6 0x1b4088893b00ca)) (q (w 0x10f42d7812908ae 0x4443258c29025a 0x1d6c3a140dd83d6 0x37608880dd03d7) (w 0x16ba113c68918dd 0x1186230806918de 0x10f403280dd15d5 0x192c00d8461025a)))))) (q (q (q (q (q (w 0x4b421e80dd0222 0x1186167842e81bb 0x18fe1c0829b0855 0x196e6328cf3133d) (w 0x26d2344c5631de5 0x18fa32dc65b18ca 0x2622384c3b106a6 0x2a2a385c9fb0aea)) (q (w 0x37403281110b9e 0x30a206ec12d087a 0x318c4ed41118ca2 0x178c2f280168ee7) (w 0x10f406e85a6913f 0x2d344e840dd825a 0x4b64df899513d2 0xe12545cd5b1429))) (q (q (w 0x14742804aa19e12 0x10ac0d383689553 0x7dc4cb4369885e 0x2e5e621908a9693) (w 0x2ee64ef83a31371 0x4bc2d8493f927e 0x9fc1ed4c45802e 0xe1c152825c9893)) (q (w 0x12d400b4c638706 0x1e9c3f682c2896b 0x11861fb846098db 0x31be25c86d10ce1) (w 0x2a42606cf991819 0x108c2ff4a918026 0x300c4994cdb8bfa 0x12bc0364cf58766)))) (q (q (q (w 0x33e62d585a70252 0x1b826cdc1a70bfd 0x71c25c86730556 0xe0a70ace4704b2) (w 0x29bc6f64e299886 0x39960fb8b5f05c6 0x263a75bc46713e1 0x3afe17189ab1b66)) (q (w 0x3c6a780cfff14d1 0x40943a84f058766 0x3bcc35e83109e37 0x1b2791c7530e9e) (w 0xb941b84f4d8982 0x8ec5df4f578732 0x2efe40583710ea2 0x26aa7afc32d1359))) (q (q (w 0x19e45df4f65865a 0x3c9e1c98f269ee7 0x3dee2e485c70f35 0x272a7d5c5e50b55) (w 0x2ed44e94fb9948a 0x1b0c4e44fbd9382 0xd2c4ba49c9938e 0x148c0364fc18692)) (q (w 0x3f8e2a783029fb7 0x357a7f5c1d5109d 0x209c2284fef8a4a 0x3ff62bc8a0e88a3) (w 0x38da7ffc0dd0aa5 0x5340d450078ec2 0x69c55541a982e2 0x2b8455b8e669557))))) (q (q (q (q (w 0x404e27184a69ccf 0x186a72ec7611cb9 0x3f2810c44f0d2a 0x9cc73b40fd9cb6) (w 0x110c5c680dc9cb7 0x28e2e180a2971b 0x396273bcb8d0aa5 0xadc5d34e598756)) (q (w 0x40b625984dc974f 0x2b8434a8e1f1d4d 0x398439e4e1f956e 0x1e4444d8ab7074e) (w 0x1a74816502f914a 0x40c6128806ca05b 0x862597cb2f00d9 0x26404a903583ee))) (q (q (w 0x4116267861aa087 0x2fd60fa86cb17e9 0x29542e283a70e79 0x175e2ea85d71476) (w 0x40b634e80dd2059 0x1d4414682950429 0x4a481842959a22 0x310c818c3830702)) (q (w 0x41e62b98954a0ab 0x1d4a289c8330a25 0x2de284ccaff197a 0xf343a4509d8ec2) (w 0x237600988dca13f 0x102a7f1cfe30c3d 0x40c2850c0970132 0x54c2ab50a39e12)))) (q (q (q (w 0x155a853c607214b 0x28dc42a50a981b6 0x11ac31450ab9a6a 0x1fdc134446b8d92) (w 0x9a41f480fca15b 0x12cc78440fd9162 0x2e42857ce471822 0x15cc6045053a0a6)) (q (w 0x3b9e773806c9813 0x42c677384b30ce9 0x391a859c3dd0711 0x5543014e478966) (w 0x42de34f8d4ca16b 0x42e61ad81a70865 0x42ee0ed824f0509 0x31bc00a86d320c1))) (q (q (w 0x42fe41b879aa17b 0x41a2860cbe10ab5 0x3fa42a950c38772 0x431e2b889eea18b) (w 0x2c4e73388671625 0x43265b78a37106d 0x3eea816c5232059 0x431c4fe50cb839e)) (q (w 0x347e68f89a6a18f 0x2aca866cc1313d5 0x174c4f34145828a 0x434600c80dea19f) (w 0x2b845718ce71089 0x3c241fb842e99cf 0x328600b8ca0a1a7 0x435635383c90e95)))))))) (q (q (q (q (q (q (q (w 0x3c3286bc87110b5 0x3cdc2ad4f0d834e 0x1d0c56f8bd302a2 0x3b3286cc74716f2) (w 0x296a86dc2cf0da6 0xb945bf50dd84ea 0x43861528382a1bf 0xca45af8ce710cd)) (q (w 0x438e171860903aa 0x42d638090b515bd 0x42c2872c251070d 0x391a858c1e50386) (w 0x2ac06450e78d3a 0x43ae5e98742a1d3 0x43b64fd856313fd 0x273a877c51f0bf9))) (q (q (w 0x43c651389e12112 0x71a879d03f0aa5 0xcb45a350f584b2 0x3cc60ff8f30a1ef) (w 0x154a87cc5811319 0x1caa246c5ff091a 0x158c50850fb865a 0x43fe0f0806ca1fb)) (q (w 0xd5406a81a3188d 0x12ac257847aa203 0x4a461a8ee68957 0xe341728bbe986b) (w 0x291c3a44bbf87c2 0x441655c89bca207 0x2ed44e65107948a 0x71410651098d7a)))) (q (q (q (w 0x94446041c58546 0x14a427986708547 0x354c79b48c19d46 0x1d1a885c5570aa6) (w 0x415c2ad4a5d94ba 0x33b66138ceca0af 0x23820afc15f0329 0x42a403648e18182)) (q (w 0x19625d8064a21b 0x180a806d00d0e75 0x153c30f510f834a 0x26ac29590dea223) (w 0x7544a050df93c6 0x31be61f8c6ea227 0x8aa88ac4db0aa5 0x3e3a115c9f71692))) (q (q (w 0x29bc5a8511782e2 0x27fa537c467169a 0x14ac44551198aea 0x10a2445c9cf13fe) (w 0x5c4246511b85a2 0x4ca246c5ab200a 0xd3c805511d9f12 0x5d40bf810ea017)) (q (w 0xf5a890c07f223f 0x242a1ebca5b04ea 0x67430051238972 0x449e0898376a24b) (w 0x26fa894c1a30bfd 0x7fc6eb512b8afa 0x44b630489b29baf 0x1fa2822c4cb2089))))) (q (q (q (q (w 0x101c204828902ba 0x449e11d91268fd3 0x54613f815100d9 0x44be4ee8b4d1341) (w 0xf7c79951319432 0x3cce1758393179a 0x2382757c5c11d5d 0x34b45a848e1818e)) (q (w 0x26e2899c2eb1a5b 0x148c71a51358652 0x278c5378996a26f 0x5d4302513993a6) (w 0x224c2b888aea277 0x44f600a8013002e 0x278289fc64b1851 0x273c4f889a514de))) (q (q (w 0x450636189f894df 0x27a28a1c6c313d5 0x451e4fb91458ae2 0x14ac2339133133d) (w 0x45048a189c90d86 0x14ac0318b5ea267 0x26544f589e3137e 0x2f64899875080c7)) (q (w 0x45261f689c096bf 0x219c5708c6b089a 0x44cc0318df51622 0x155a031cbd916be) (w 0x2c462d58631222e 0x192c5888063228d 0x414a031c7270c9a 0x27e44cb89ad0d02)))) (q (q (q (w 0x11347c04b5f9382 0x3e060e4884e98d7 0x414e4f885831429 0x1b0c68083531625) (w 0x1c9c326806320be 0x433c8664b138d86 0x1b0c589904ea0bf 0x1c9c325806320be)) (q (w 0x2c4c2bb8a0e9627 0x1c9c325806320be 0x18c393864b1516 0x2c4e2bb89e89517) (w 0x192c0318a8b141a 0x15c44df40638e4e 0x1c9a827c9c11517 0x5fc216505fa27e))) (q (q (w 0x43360d3810f00fe 0x3b527f8c5711fe1 0x14ac17581f71b76 0x25f44ca89e301ce) (w 0xd4c71a90cd1fe2 0x433e3048767009e 0x2a1a88bc1a70c61 0x3fc2543cb7f10b6)) (q (w 0x5fc8404ff1a22e 0x69c087860500fe 0x192c326804f06be 0x253c4bf50818ece) (w 0x265c5a489ad1202 0x2e948888300929f 0x1fcc172839903aa 0x437c4d5885b1156)))))) (q (q (q (q (q (w 0x433c7f8899513c6 0x1c9c325902d0c9a 0x1c9c325904f0c12 0x18242b891389693) (w 0x14ac09987fe9fe3 0x18247f889e3025a 0x18c82f864b1692 0x192c82787270c9a)) (q (w 0xf848564b498e4e 0x26b44e988f10676 0x237c4aa891d132e 0x15fc58f89829fe3) (w 0x437e2bf8974a0bf 0x19346808b1720bd 0x417e3938b491622 0x2712669ccd310cd))) (q (q (w 0x2d24588905f0aee 0x279c58f89bea0bf 0x192c5a48b1120be 0xd644814b498e4e) (w 0x192c829490381b2 0x414e5a489ff0e4e 0x26ec44782e5150d 0x2a1c8678a6e950f)) (q (w 0x1934829902d0a56 0x192c4f889cf00c6 0x2d244ff87270c12 0x2c4458f8a1480c7) (w 0x18e5a489cf00c6 0x29be6cf87af1ee5 0x1c9c031864b228d 0x423419d90ac950f)))) (q (q (q (w 0x26744e389d920d6 0x26cc4b0892911d6 0x2c4420b906e9693 0x3d6a031c063150e) (w 0x27b2543d0ed0ac6 0x18c5434b118ae2 0x27743ff8b4c9eb7 0x27125a6c9a1223a)) (q (w 0x3d6c655502d8ade 0x12e40cf80129eb7 0x10ac2198e49055a 0x9e452886730cea) (w 0xc240ef82730502 0xd4c8778b2f1c6a 0x158c5a64a518ed6 0x3e44829c609169b))) (q (q (w 0x3d6c031865714a2 0x1a2c3c5505f8e4e 0x158c58889fa8f17 0x1c9c82f865120d7) (w 0x6c40e505f80c6 0x69c0cf80df1f1e 0x9e421584332006 0x38d40338ea10612)) (q (w 0x1dac1a990ef165e 0x1c9c32b8b4d103b 0x3e4482f8bd91eb6 0x113416f4b2f80c6) (w 0x3a862b190ed13da 0x18c3938b2f0ca2 0x294481e4b2fa0be 0x3e3e03187270cae))))) (q (q (q (q (w 0x26947c790111445 0x1c9c2b889f10ca2 0x14ac0318a27139e 0x2cbe7ad8b2f13fe) (w 0x39027adc0151fb9 0x116435882810e62 0x195c393855301ba 0x3f765978f8f80c6)) (q (w 0x404639386512189 0x2632597cfdd165e 0x23d44ff4fdda232 0x19be046866ea0bf) (w 0x832837c6bd144d 0x158c7c4508d8552 0x41dc2b18ff8a15b 0x44465978063219f))) (q (q (w 0x417a88bc44d1b3d 0x1e9a835c06320d6 0x32f43cd87590bc2 0x2fd42358d2f1afe) (w 0x2dfc43387fb10b6 0x18242958cad0e46 0x2694447906f05ca 0x24e44b88a2713fe)) (q (w 0x41aa656c9cf11f6 0x34be39391110ca2 0x154c8028be11275 0x15dc5084d7f9a5e) (w 0x41ae2bb89aaa00b 0x3e32888c5771429 0x34bc6bf8651091a 0x2cbe3938063165e)))) (q (q (q (w 0x27dc697c56f1419 0x3e3632891449aff 0x271c1f680631f35 0x39e44ec5119965e) (w 0x1a2c32b899d14a2 0x44647c68a1d1432 0x27dc3938063138e 0x2dac5064a51965e)) (q (w 0x3c9c40e89d89cf3 0x39e433e8657133a 0x28745288a17204a 0x2cbc4e380631432) (w 0x32f43a8481d8e4e 0x1ba40a5839b0a0e 0x220c5b380a10cfe 0xd5c4f48e67089a))) (q (q (w 0x23ac5ec881d0ca2 0x19f44fb89611252 0x28745288a17204a 0x2cbc4e380631432) (w 0x3e3418b439b8e4e 0x2cbc4e380630e4e 0x2cbc4fb839b1366 0xe6c8088f8f0737)) (q (w 0x154c2468fe88cfb 0xc5c3288b12891b 0x1234506867d1366 0x2cbc1cd89c70e4e) (w 0x1d6c788406380c6 0x34341f68c568737 0x3e844eb448da112 0x3e844de448d891a))))))) (q (q (q (q (q (q (w 0x1d747aa848d891a 0x18c1cd83cf1dda 0x15bc4eb467d8e4e 0x20768128fb88cff) (w 0xf32528c75f1601 0x12343ae874721de 0x195c33e881d14a2 0xe6e39380630736)) (q (w 0x1d0c1e684d50b4d 0x35fa33ec75d0e8e 0x1c9c031867d0736 0x18c393867d0222) (w 0x29d485a87428737 0x1c9c32b875b1852 0x3f544ee467d80c6 0x1fcc5c888f10cf2))) (q (q (w 0x18241728b7f10b6 0x272c4db89a11f12 0x18c393867d0c96 0x2dac4e2481d8736) (w 0x29d63728d0120ea 0x2862589cd01138d 0x3bb4246481d903a 0x192c40e8b1314ea)) (q (w 0xe6c03187270cfa 0x169a088c7270222 0x12363a38aa714ee 0x12341e881550c01) (w 0x1d743a387430506 0x1c9c031839b0222 0x2774672912e8223 0x26844e58a19136e)))) (q (q (q (w 0x37452390948737 0x155c2d58553029e 0x1cca031c0630222 0x19f6031848d86a6) (w 0x20767e98d011f91 0x283a53ac0630e65 0x274a53bc9d7168a 0x37a589c9c11972)) (q (w 0x19f206fc0b5029e 0x1da453a467d8ed2 0x241c1f68962965f 0x27144d8899b1c86) (w 0xd741af881d142a 0x19f633e8b2f064a 0x2c4a40ecacf13a5 0x5424b1c67d0ade))) (q (q (w 0x37c185830d1f6e 0xbac7e78bea82a3 0x27d429585ab0226 0x182433e89d70726) (w 0x258c4e28a15141a 0x258e6b782688cfb 0x2a1a589c7af04d1 0x27da597ce8b0cfa)) (q (w 0x2832597cb2f0ade 0x2cbc5b3ca1521fa 0x15d44bd467d8cfa 0x35141498372965f) (w 0x2adc4048b5d0fbe 0xcc453087ff15c2 0x278c304839305d6 0x25544e9897f1d52))))) (q (q (q (q (w 0x25ea149c9f711be 0x7ea5c8c3270656 0x14dc2358af317ca 0x200c4228a6d0a6a) (w 0x29d2401c6090ffe 0xa4a53ac67d0ece 0xd847f842938b2e 0xa4a62bc9c106b2)) (q (w 0x1d9c2f58c571c6e 0x253c4f142939382 0xd741af8eb1129f 0x27dc1498e3706a6) (w 0x1d9c71b42938ece 0x4b262bc5a513c7 0x21143ff89e30ae2 0x315c1ac83611d62))) (q (q (w 0x29d430482930a56 0x3dcc39d4c578cfa 0x200455b884517b2 0x2d2265cc3930ffe) (w 0x29844c2835906c2 0xf7c175852b1972 0xa4c1928c5713b2 0x25e25a4c67d14ea)) (q (w 0x18cc4df4c578aea 0x278c4d38eb11322 0x182462b835906c2 0xc945a489c7137a) (w 0x18ce33e8a750526 0x16925a4c5751309 0xa4c3198e3706be 0xa4e33e876714ea)))) (q (q (q (w 0x39544db463394b2 0x403434589dd1312 0x14ac75887af1162 0x10fc27a847a94eb) (w 0x16aa65cc3d50926 0x18cc1498a7502a2 0x29d41ab8b4c82a3 0x54430486330526)) (q (w 0xcc45ac41518c12 0x22c44008a7585d6 0x261434583930e76 0xa4c0a88a1913b2) (w 0xd841ac90ce82a3 0x54414980630e66 0x317c2fd849c969b 0x16ac1ea80b70092))) (q (q (w 0x2d348298b598b4e 0x54433e829300c6 0xd845ac8732969b 0x22dc3c888e5133a) (w 0x28644ec868b179a 0x19f40318151169a 0x29bc16f41518526 0x27b41c982eb089a)) (q (w 0x158c85689dd044a 0x18240a886330526 0x3e4c3198151228a 0xd741bd41518526) (w 0xa4c031873306a6 0x54633e81510ed6 0x23d2112c76b1985 0x287433e90f113c6)))))) (q (q (q (q (q (w 0x332a149c15113fe 0x26ec65689a50fe6 0xc941a9835d1116 0x18244e78e370e66) (w 0x18c14988f50ed6 0x5444ff8a1d0cfa 0xa4e066830a82a3 0xb7e5c8833112ed)) (q (w 0x1cca1bdc3610e65 0xcac52f463386b2 0x14dc5ad467d818a 0x23962b889d09117) (w 0x25da52fcc571381 0x1d6c1fe4a6f8af6 0xff40a84b4d82a2 0x13d627a849a87fb))) (q (q (w 0x1ab253bc56f14ed 0x29d44bf4b5b89aa 0x3a8c65c4c5793a6 0xff43ae8c290b4e) (w 0x18e0318151169a 0x3eea0a8cbd91089 0x174c60943fd814e 0x25c04c840c969b)) (q (w 0x32e61ad8e94995b 0x129a21ec43d17a1 0x23c25b44a78986 0x2f461798fd8896f) (w 0x4352661c4c32025 0x100c16f4ccb8ec6 0x292e1728a4a85bf 0x3a12672c6232049)))) (q (q (q (w 0xfdc3844d4585ca 0x39e62fc90da8e13 0x17a0e5c2f30395 0x1da471b405f84b2) (w 0x17e62fc8ecc9d0b 0x732745c66d1d75 0xfdc31f41cd802e 0x399619d8e648c7f)) (q (w 0x892636c09918d9 0x17dc7864e95a102 0x22e670688b89d53 0x2fb275dc71f1d7d) (w 0x30d40364bed9c1a 0x361604d8d84986b 0x3d1a3face0d0fe9 0x3afe18e80eb01d2))) (q (q (w 0x3c62672c6e519c9 0xf145ba4ecd8a5a 0x19f6171867c96eb 0x2a726d2c75d1b49) (w 0x35d471f4a9d8692 0x1a1e36386869c7f 0x3c3634781d71509 0x306278cc0631455)) (q (w 0x1a2c512862d0a4a 0x268c024823503da 0x27bc192833b0392 0x152c2b882fd0602) (w 0x2cdc4c5873b0fbe 0x1eb445587f314da 0x14ac50d811116fe 0xe3478c82e513fa))))) (q (q (q (q (w 0x18c4e68a2913be 0x4460318a1b0c12 0x1d842b88e3713dd 0x152c8848a248a97) (w 0x18c4ef89fd1436 0x3f7a088cf190222 0x1db42b889ef1556 0x152439f454b93fa)) (q (w 0x152c512868b0c36 0xe645bf885b1156 0xb944fe852b1452 0x1d946a88fa48a97) (w 0x18c4e689fd0a96 0x1c6a088c1111e32 0x1824088454b884a 0x1c4a088c0631436))) (q (q (w 0x326c4e9473f8c9a 0x2aae26c85288fbf 0x44260cc5cf1935 0x544574aef95de) (w 0x5c00a88929e33 0x5dc62f48938026 0x194464585e70302 0x3c6262fcc290092)) (q (w 0x389a78cc013002e 0x3d4c6148f2786be 0x173c5c789fa9e8f 0x317c6804f559e8e) (w 0x273a62fcf5305e6 0x317c8164f739f22 0x35fc0888aef1eaa 0x1cfe166873e95df)))) (q (q (q (w 0x2c8a62fcc9b13a1 0x2c8e3b3864b0a4a 0x416c33c8c5f2106 0x2dfc4558571201a) (w 0x14ac17282f31a8e 0x1b4c5af47df8fbe 0xb3c3258bf918b6 0x1934027807e96bf)) (q (w 0x8940d3835f18bf 0x27fc8768b5f1fe6 0x152c7134b5f9e32 0x152e3b585251c66) (w 0x254446d89192131 0x20dc2e386790a96 0x22ac5d28e591cfe 0xb94295857116fe))) (q (q (w 0x152c32585a48a97 0xd7c7938c5e8a97 0x28ca46dc225034e 0x149462d8c5f8096) (w 0x2d7c46d854a9a8f 0x42622a5c2f30fbe 0x1a2c49888f312d2 0x396473f88370b8e)) (q (w 0x42b45bf88ab174a 0x1f7c5af854b05ca 0xbcc2f285e30b9e 0x236c3258d468a97) (w 0x41bc6fa87589eab 0x152c2b889f11eaa 0x173c17987df16be 0x44457785e30bca))))))))) (q (q (q (q (q (q (q (q (w 0x274c8a087548a97 0x27448a187548fbf 0x1a6c3ef8dc10ae2 0x1d0c14183d102aa) (w 0x1d563ae874705e6 0x274c4fd83e11639 0xfb458e870a8fbf 0xd8c3994b5f9db2)) (q (w 0xfb458e912e86c7 0xb94391880516be 0x1d5429387df0a56 0x2f741e8815502ae) (w 0x1d0c3a3828305e6 0x45243ac47558eba 0x6c11347dfa282 0x194475485af08f6))) (q (q (w 0x181c800841b0e66 0x7b46ff42278bc6 0x2bc44ca823b07ba 0x224c6c58a7f0eb2) (w 0x29b443a857113d6 0x14ac58887ad19ca 0x136c26c87df044e 0x2cb455386dd16b6)) (q (w 0x1d1c14187551dda 0xb942a5875d0e86 0x2bbc2f185e50b9e 0x3ac43d7441b8222) (w 0x2c8c33c8a411162 0x3e444de89cf05e6 0x34aa2a5ca8b139e 0x186c786846b11d2)))) (q (q (q (w 0x1ba4442885f170e 0x181c4e585030d7a 0x252446989111b82 0x55454586790eba) (w 0x1d1c14183d1026e 0x26f42a5875d0e86 0x152e14389c105e6 0x2a2c4e78f551f21)) (q (w 0x89c4df47559382 0x3ad45ad84db09b2 0x272433c8283154e 0x3bb47ea8b2d1bfa) (w 0x3bbc2a5876b0eaa 0x179420d8f851382 0x106e0888aef0bc6 0x27622a5c64d06f5))) (q (q (w 0x1afc65e47559936 0x396470d8753099e 0x286473f874f0e7a 0x22ac4b088eb1252) (w 0x271c1cc82e516fe 0x1f7c46d8b488fbf 0x27a23efc9f70a56 0x2d6c26d84d9044e)) (q (w 0x28641418aa71af2 0x3f545968dfd142e 0x1dac3ef8a1d1dda 0xb945bf885b0eaa) (w 0x106c4fb89c70a56 0x44457785e50b9e 0x173c3048754844f 0x1d561ae8c228837))))) (q (q (q (q (w 0x45143b58f55062e 0x179420d860913ee 0x18244e3441b8bc6 0x44457782270836) (w 0x18a113c7270223 0x106e2b789d31832 0x106c3efcb1913ad 0x106e65480630b9e)) (q (w 0x12324e4cf271ea5 0x2a1a577d13f0ed2 0x29446558aef14a2 0x106c1138d7f194e) (w 0xa7410642279456 0x18a14ec239046a 0x38f4519441b9652 0x2a1e3b385250e66))) (q (q (w 0x2c940314aef8c96 0x169258ec41b137a 0x236e4d688db1eaa 0x26ac77687551f99) (w 0x26dc2b185711376 0x1dac2f185e511b6 0x18c4d689b3163a 0x207640e89f491b7)) (q (w 0xb8c1f383271625 0x2c963598c869627 0x2d263a9874f07ba 0x24944ae8b1313ad) (w 0x14ac304856f11ce 0x329c655881d1a5e 0x20743ad8e38903b 0x296240ec729044e)))) (q (q (q (w 0x31125afcb670ade 0x1844e94bdd8976 0x27d44fd86bd0ba6 0x3e6a60cc81d13ee) (w 0x306240ec81d07ce 0x102a33fc81d0cfe 0x4a41c4481d8f22 0xf8c15a840a9833)) (q (w 0x308e1cf8508856b 0x310c036812918c5 0x39d43508c34988b 0x406478b46a183c2) (w 0x1a8635081e50502 0xf3c350872f0611 0x12ec5ce46a1877a 0x24ec63a85e6986b))) (q (q (w 0x30d435884db128e 0x29e43584c358976 0x203c2598c4294f3 0x353401785e704b6) (w 0x30d4724813114f2 0x318e394822703c2 0xa0413f90190701 0x89c63181e51cb6)) (q (w 0xbc12d4c638e52 0x39240988a790b62 0x310c1dc84b3186a 0x96e77483fe805f) (w 0x37c1c3838304ae 0xbc184830f06b2 0x89c33f86a118c6 0x4064858402f8e52)))))) (q (q (q (q (q (w 0xe1c0948a472116 0x641de8e4d1e26 0x1acc5b445b184b2 0x42c477384d51502) (w 0x2d9c12c81dd03be 0x89c33f802f0b62 0x2f246a645b18e52 0x3af41dc83bb14b6)) (q (w 0x2fba350c729044e 0x1a8410582a90556 0xbc12c85b1038e 0xbe39482270cfe) (w 0xffc637806920a9 0x1ca4113893b002e 0x16c625d867f005e 0x1a8636982571e85))) (q (q (w 0xbc35085b11b59 0x16c639482270cfe 0x3d4c06680ed0171 0x1a842d881311e02) (w 0x1ca4113867f005e 0xe1c8738c428b63 0x3d0c3688015025e 0x16c461ac2590d42)) (q (w 0x1ca4113867f005e 0x16c61778780805f 0x2c6233fc02f14ed 0x105e33f89d9082e) (w 0x27dc4fa914116d1 0x409a017c02f082e 0x1d7c61344178ba6 0xbc39482270cff)))) (q (q (q (w 0x3d1c017422796be 0x35ac39e402f844e 0x27d652e8742844f 0x21aa52ec28307b5) (w 0x3dfc1888f7f1826 0x2d1e1938b4694ef 0x26a44c990e313b5 0xcbc4c74c6393b2)) (q (w 0x1be43ab4c75864e 0x150417e4757975e 0xc7466086f8994f 0x32ae89889ca9953) (w 0x126c24c84d70a51 0x339634089b48a53 0x27fc4f8844d02d5 0x27a48a18ab882d7))) (q (q (w 0x1c4415082d89a57 0x43841c34d2f8e36 0x8da6bcc1291ad7 0x3bdc1c04d7f841a) (w 0x32e411b80910382 0x259452b4dad8092 0x1ac252bc8ef125a 0x26ea6ffc06900ce)) (q (w 0x17f271ec9b31da2 0x1d1c3a18f0709b2 0x2345ee4ebd8eba 0xc140424bdd8116) (w 0x2f765ee812f14d2 0x2ae2768c12f1f55 0xb42044ed9a04a 0x3bbe83289d89dcf))))) (q (q (q (q (w 0xc42780c9471c91 0x9fc70a46898d12 0x3c0400a805f181a 0x29a42d390291a9a) (w 0x3c363448f1a9c2b 0x14bc52c88f51c2a 0x262270ac02f1d7a 0x3a0a78bc9850ac6)) (q (w 0x136466d4e8385c6 0xbc85190af1822 0x336e53489471c92 0x69c7a1c5751e2d) (w 0x12e454084f30c06 0x336c1fc83f7039a 0x1dac53489471c92 0x3af452c88f51c2a))) (q (q (w 0xd7c78e44f3805e 0x27a4171911699b7 0x2f647d38ea11366 0x1dac6a84ea18a56) (w 0x3a841d890229e3b 0x38542d58f1d01be 0x3af452c88f509e6 0x1d744fa44f3805e)) (q (w 0x13cc2e78f229c2b 0x1dac1af90cc9d43 0x3d561af8fae9e8f 0x1fc32b822d0861) (w 0x1dac112835f034e 0x29641fb88f51e86 0x3a843b58c27039a 0xbc27985e30bca)))) (q (q (q (w 0xb1e16390d2845b 0x2944279cf73138d 0x44458e88db0836 0x8b60178729045a) (w 0x3c646f58e550cc1 0x37aa47ace8d1d36 0x21a72ac8930afe 0x94c1248e9b99f2)) (q (w 0x6a42d5424994d2 0xa7c38c42538c06 0x6140cc8db89d43 0x3dce534819981de) (w 0x27fc4dd867d1319 0x3e16768802e9eff 0x94a7c6ca5d0701 0x3e1447a82538a3a))) (q (q (w 0x1d9c326837b1e06 0x1cca7c2c02f045a 0x19347c28f8f86ae 0x3e16017822d0ece) (w 0xe0411981291891 0x23c1538e910712 0x297432a4e918116 0x16ac7c9c12900da)) (q (w 0x1934748873f10ca 0xdec0268f03059a 0x3e1401787670c9a 0x35343574fa5845a) (w 0x1cfc43282330502 0x3c0c7d280311e82 0x1d9c326837b009a 0x3e14166808b005e))))))) (q (q (q (q (q (q (w 0x29a474d4f41845a 0x8dc11c81ff03c2 0x3e141668f4106ae 0x1d9c326837b009a) (w 0x3c6274dc02f045a 0x95c6e84f198b4a 0x21947c98db90712 0xb343268e910e7e)) (q (w 0x3a4614081e89b73 0x36e678187671b71 0x27fc4d6885d1785 0x1cfc33c85a513a6) (w 0x3c640268db90062 0xdec74d85e30bca 0xbc78187670c9a 0x1d9c3268f8f045a))) (q (q (w 0x225239fc22d005e 0x198461f885d9cca 0x3a3400b80151d1e 0x16ac097812911ba) (w 0x36e679587130a3a 0x3a6e0468bdd0dc5 0x17f278ccab91d19 0x1acc74d8f190a3a)) (q (w 0xe026dcca691b72 0xb6616c827104f6 0x14bc1ff4db99b72 0xbc3b38db90a5f) (w 0x422a6dcc73f045a 0x41543578dd10502 0x3d0643287131886 0x3d0474d82531ca9)))) (q (q (q (w 0x1cfc7818a6905b2 0x8b43b38db90c66 0x44f2129c25b005e 0x274212dc5e30bca) (w 0x6743184d2b9a56 0x94c0978199005e 0xbc781825b14d2 0x11dc5544199845a)) (q (w 0x30ec53d801d002a 0x5c42e8e8e84a7 0xe0223bc8dd1d1a 0x42dc6e88a5d04a6) (w 0xbc12d87670e2e 0x94c28e913c84a7 0x11dc3304253805e 0x2176340886a8c63))) (q (q (w 0x1cfc0cc82d904a5 0x666017822d1e06 0x94e69585712121 0x1acc74d8f190da2) (w 0xbc116825b0332 0x66476883fe8333 0xa045cb4199805e 0x2aa63b385fc90d7)) (q (w 0x41541f38d491129 0x3a3400b80151d1e 0x147476883ff0026 0x66412d8aa90a46) (w 0x21a0ccc02f045a 0x82212dcc8711aa 0x1c4c1578a5d1806 0x16ac094806d0592))))) (q (q (q (q (w 0x148c78187670492 0x1d42164c02f1552 0x318c4588a411dca 0x424446ac44d1f06) (w 0x297633c90b71a56 0xb241ee829f0e26 0x3c0c1b6876702d6 0x66439f822d005e)) (q (w 0x2e5e42f8c6a8593 0x82400e84bf0b4d 0x96c0478249055e 0x2aa438685231f7e) (w 0x1cfc116802f14d2 0xb240cc808f08f2 0xf7452e8f2c8413 0x24b407e89b48493))) (q (q (w 0x31d48508ac911de 0x206c34b86810d2a 0x42445cb88d518c6 0x92438086731a56) (w 0x8241ee82a502d6 0x3c0c1b687670592 0x66439f822d005e 0x5ae60c8c3e81fb)) (q (w 0x19ca104cdd11f19 0x8b4170825702d6 0x5ae07e85cf0332 0x5aa124c25717dd) (w 0x94a07ec0fd1ed2 0x66411680fd0da6 0x4c472d908a81fb 0x5ae1c183810252)))) (q (q (q (w 0x3f40cc86a104a5 0x17947aa40fd845a 0x253c4fb41999d2a 0x6642d289ad05c6) (w 0x8b40178c5b009e 0x1934027419981fa 0x396a129c2251e8e 0x94c06f838718b6)) (q (w 0x31641d883530616 0xbc11680fd0332 0x3f420d904e81fb 0x78c60c8c4881fb) (w 0x78e2f28bdc8333 0xf04783851f1b45 0x11da116c75d0e8e 0x179433080150026))) (q (q (w 0x3af44fa8c610bc6 0x2a6410642538eba 0xdec1b082dd16b2 0x96e01786510092) (w 0x71a164c5e31e01 0xb2460882590332 0x78c0e685e314d2 0x82c81e86891e36)) (q (w 0x3f4017825304b6 0x17940978f7284a7 0x12d4280425b845a 0x3dfa164c51908de) (w 0x17fa16ec9e107ce 0x6a42ff44779e4a 0x178c28c84770706 0x94c116825b039a)))))) (q (q (q (q (q (w 0x29da129c02f01fa 0x1d7475e89f50b9e 0x17ec03f425b805e 0x1241bd83611466) (w 0x31fc643437b8ca2 0x29a44a380870332 0x173c78d82570702 0xdec81e86891e46)) (q (w 0x23c07e802f04b6 0x26da0ccc2530116 0x1a2433e825b9d96 0xb7652c82dd1e2e) (w 0x8b4129825717fa 0x94e01780fd0332 0x94c7a18ed913c1 0x3f40cc822d14b2))) (q (q (w 0x23c1bd4199805e 0x1241b0911f07fe 0x2874837875084a7 0x3bbc1d1825a88ef) (w 0xbc1168fdd05ba 0x173c297422d81fa 0xb7633c8f9884b7 0x2e4c30481d51339)) (q (w 0xe8c45887f70f5e 0x349c6868a4105c6 0x3c8c12d82dd0ea2 0x385452c84770a56) (w 0x664116825307ba 0xf7478d802f01fa 0xdec74e41998332 0x1ccc3ae81e32052)))) (q (q (q (w 0xf9c78d865106ae 0xd5c399875d13c2 0x1a243a9422d8ca2 0x353416ec5cf04b7) (w 0x2964116905500d6 0x19441ab87330eba 0x29641168f0d005e 0x19441ab87330eba)) (q (w 0x8b60cc802f01fa 0x40641ff85e51a99 0x3d0c74e437b9f32 0x2964116825308ef) (w 0x19441ab87330eba 0x8b60cc802f01fa 0x94e5138d911445 0x33e47248b250ea1))) (q (q (w 0x20c344825b0b9e 0x40f4786903d0966 0x5ac1de8c430772 0x19da041c22d0332) (w 0x16a401883ff054a 0xa8c435416b8966 0x5ac62186b100ce 0x5ae0178e1506f6)) (q (w 0x3c6a116c3bd0e8d 0x66404183dd02d6 0x23d436987188107 0x5ae3258c610452) (w 0x6661b181051b81 0x278c2f18a3302d6 0x1ccc781852503c6 0x3f4041864b0ece))))) (q (q (q (q (w 0x3a841ff416b805e 0x278c2f282a38062 0x192c3b3852502d6 0x5ae01780fd0106) (w 0x1c6438d82a70411 0x192c630822911ea 0x178c2f28a330332 0x1ccc781852513c6)) (q (w 0x3f4041864b0ece 0x44ea0b5c16b005e 0x278a0ccc2a30bca 0x6640b58a870bc6) (w 0x20c3b3864b0a4a 0x428a041c02f01fa 0x3f4041876b21de 0x3c5c4c6416b805e))) (q (q (w 0x306c66d84768333 0x95c58180f30712 0x78c0b585e3039a 0x20c017867f14b2) (w 0x392416481cc82d7 0x2440368cf50442 0x16ac1c0812f0252 0x1b7453490ef1e12)) (q (w 0x3f433f816b0d52 0x78e041802f0ed6 0x3c241638d7900d9 0x317a104c51f0bee) (w 0x8a63b58755044a 0x137430384ab1d51 0x374398863f1e12 0x17940e682090452)))) (q (q (q (w 0x5ac35481e30bc6 0x1dac07e87550cfe 0x17f20b5c02f0106 0x7340f1c5e30a32) (w 0x3f40b583f907ee 0xbc041876b184e 0x69c06f838682d7 0x3c84219830b1cb6)) (q (w 0x31641d883530e12 0x1dac07e875502d6 0x3a120b5c02f0106 0x3c9c3258d470bc6) (w 0xbc07e808302d6 0x2bbc20d84f28107 0x2c7446d85e314a2 0x3f4041811100c6))) (q (q (w 0x152a017c02f0e52 0x6a430040638ece 0x19441b08e928107 0x44659789d281fb) (w 0x94a0b5c6b713f1 0x19ca104c9e107ce 0x12a129c2510d3e 0x8943b5849b0eaa)) (q (w 0x5ae0b589fa8547 0xba152c1df0dbd 0xf9c4f042a78e4a 0xd8e4008b468593) (w 0x2d421bdc6db0ced 0x7dc19a80e71c26 0x342a943b988ce 0xc7456c8f2e801b)))))))) (q (q (q (q (q (q (q (w 0x25ec2bd89d68837 0x12ae2bd897888f3 0x334a25ac57f13d1 0x18241718b5103aa) (w 0x140685281ac89bb 0x1fa297cdc30a51 0x80c31e45018a02 0x18fe79b85528b53)) (q (w 0x28a233ec3a3091d 0x123a344ca210d02 0x87c14246a1992e 0x269210fc2d10852) (w 0x1d1a142c9bb1bca 0x2fa43fc46dd9b8e 0x10b41ec84308e7f 0x27ac6d9899e87b3))) (q (q (w 0x78411c47f9942e 0x163c4f8486b85a6 0x7ee1f281fa91ab 0x2112448c6a31121) (w 0x83c1b248db9116 0x1074211807e91df 0x1106238844091eb 0x251e84f83cd1de9)) (q (w 0x20861318821094d 0x289c4db83991395 0x278e1ad8c00929f 0x2976196833912ed) (w 0x28b65e88a2d1371 0x2872534c3670461 0x35744a04a7795ea 0x226c66e4a87928a)))) (q (q (q (w 0x24fe49f8a289533 0x80c554c0490465 0x2bbe3ff896695b3 0x2bd621781010855) (w 0x1c16382829b0ce5 0x1cfe3a3873f0e85 0x3afa2d4c6490b51 0x14dc390833303f6)) (q (w 0x2c0e1c68d3283f7 0x101a58ec38f14a9 0x42846e48a55071e 0x113622689ee871f) (w 0x972592c2430cd1 0xcb44db4b2f84e6 0x7060e0820c96b3 0x3dec71f4b979972))) (q (q (w 0x6cc1ba4bdd9aea 0x335c44d4bfd8242 0x36145e34c018e56 0x30663488e189807) (w 0x317e4c9834d12f5 0x5c00980151129 0x25e474189a6912b 0x31ae2818bc698c7)) (q (w 0x4e60ae81391ab1 0x3d6a63ac1211f75 0xa0c2174c97802e 0x24ac3894cd384fa) (w 0xcc44c5492b8d3e 0x335e58c8d0a8663 0x335c5b9806113b5 0x2c644ee40618b9e))))) (q (q (q (q (w 0x27f2030c5cf00c2 0x358c6f84cd7889a 0x173c5b98ffc99b7 0x1d946764cf99ec6) (w 0x33b45b9841899db 0x33b46c380610b9e 0x173c7ac8cf900c2 0x368237ac5cf0dea)) (q (w 0x35144dc4cf98d6e 0x20041344d0b939a 0xcf41f3894b1a1b 0x36c140806c9a57) (w 0x1d0a6a2c30b1c8a 0x14ec69e4d478eba 0xbd41d588450f3e 0x182c59d8b4f208a))) (q (q (w 0x213c0e78b6f156e 0x2f417f4d5995c2 0x3ca6aec34505d2 0x2194294847b0036) (w 0x11ee106808f0556 0x18ec02085150935 0x434024847b0406 0x1240d3819b0846)) (q (w 0x8740ee830b2016 0xd6c623835b061a 0x8dc20f8c46861b 0xd6c024830b061a) (w 0x38d408e806c861b 0x126c24c81a109ae 0x108e1ad8049188e 0x11ee10182cb046d)))) (q (q (q (w 0x35d671a911b00d9 0x35424d849909ae 0x66c0428c4708e2 0x12476480ed02fe) (w 0x3ca076c64906b6 0x11cc2118d79819a 0x192423d80ed1b26 0xc32076c35b0092)) (q (w 0x1d245af430d9af2 0x1b43d8851f09b2 0x5fc14e81e1060e 0x3b4024808d1466) (w 0x66c62380d51776 0x3a62211c35b061a 0x66c5dd8423003a 0x3b4024830d011a))) (q (q (w 0x7741e38f5c81db 0x194460a8a2a861b 0x3540bf8d750302 0x3b41ad819b188e) (w 0x108c612807e8847 0x3b4328835b0092 0x68462340ed962e 0x1ec61ad80d50847)) (q (w 0x193c28a8aab0e91 0x2aae2298499092a 0x7841688c1d1971 0xf1c5958aab00da) (w 0x3643d8830d149a 0xd6c076810d019a 0x1d7c5154aab8092 0xb2c1e38b2b15ea)))))) (q (q (q (q (q (w 0x29340cd846f002e 0x33406c87b1061a 0x278c024835b021a 0x3f45154af581da) (w 0xb2c5958af51506 0x278c0cd846f002e 0x3643d8830d149a 0x1241ad810d019a)) (q (w 0x5207ecaab01da 0x281a165c1dd1e62 0x2cac515430d8ac6 0x1241ad810d01b2) (w 0x3c4c6bf4aab81da 0x194463088f5084e 0x66c1ad80491556 0x109e04780ed13c6))) (q (q (w 0x1b40f082d11971 0x1924239849b0a2a 0x109e21387b10092 0x784036852116bd) (w 0x10c2388a33053a 0x3f4213819b0596 0x33459587b101b2 0x278c024835b021a)) (q (w 0x3645958c1d01da 0x3b4024835b021a 0x135c435806c81fb 0x307451984990a52) (w 0x11ec00b8e968597 0xd6c08680d90c92 0x3b44f1819b0092 0x3f416580fd084e)))) (q (q (q (w 0x2cac3d880d9084e 0x3b41ad8049021a 0x1245cb823681db 0x8040f440fd86b6) (w 0xb5c1ad8f391972 0x87a165c04901da 0xa04139827f223e 0x32e4020819b0596)) (q (w 0xd6c23d82d71e72 0xb440f440418092 0x179a10fc237046a 0x11642ae42cb8302) (w 0x375406c83cd084f 0x14861d189628a2b 0x282c50a85b313fd 0x2e3c506455d9d4a))) (q (q (w 0x1a2c6d545b39422 0x1a3473147b183aa 0x258e834806c91eb 0x2aae1c68d071681) (w 0x1cf4263813d1dfd 0x11645184af58e72 0x36dc74f83829463 0x2eee837874e972f)) (q (w 0x274a555c2e31555 0x2fea60ec9e10b72 0xf9c4ea4bfb8a56 0x282c3408a04984b) (w 0x1be61f686f89a0f 0x1be26bac6b3220d 0xc26bcc3dd0702 0xc61c3838102f6))))) (q (q (q (q (w 0xe0a6bfc57b1301 0x17445054d8587ba 0xe461c88b1c9b43 0x33ca58ecdab1bbd) (w 0x43a51bc739146e 0x136c5534db38302 0x342427184a89b73 0x2600480a71d9a)) (q (w 0x29c2684c76b0ea9 0xb8c176832103e6 0xf8e3cd8d9907c6 0x17f26ccc4fd0935) (w 0x32226e3ca331916 0x70411c40218042 0x22c519870f1dc6 0x31841b08501011a))) (q (q (w 0x308c20641c18092 0x21120c5c18b056a 0x1bc215ac5350c2a 0x354a280c06704a2) (w 0x1236112876b091a 0xd346f58dfb021d 0x5c009803d1b26 0x37aa30ac325002a)) (q (w 0x364c49385811656 0x5c00a8013007a 0x4c30a887b0e1f 0x3fea30ac015002e) (w 0x19846f5810d01b2 0x1854746833f0696 0x4c01e8d93064a 0xe021a5c015002e)))) (q (q (q (w 0x1d241ff8a471876 0xe2c1c688a710b2 0x2ec06b848f0cfa 0x22bc1a582e30aae) (w 0x5400b80130ae6 0x3a3454885811bd6 0x2b8c05d8b7a8c2b 0x69c44d88dd0212)) (q (w 0x198430a872b0e1e 0x16044578deb162e 0xf46c989270ae6 0xd2c00a8013002e) (w 0x68c084434b9522 0x192c6e2461581ae 0x15c474b88928cfb 0x4c457803d0086))) (q (q (w 0x1f6a387c015002e 0x7dc304821519ce 0x1c3c3228e8f03aa 0x198446e82e3057a) (w 0xd7c1ac83611d1a 0x7c2ba8deb064a 0x32842b888930cfa 0x10c1a588af0ade)) (q (w 0x540098017007a 0xbc6ee895a803f 0x43c0d387251d1a 0x15d46508deb003e) (w 0xf46c988af0ade 0xd2c00a80170026 0x14a43ae81cc803f 0x4c021803d0e66))))))) (q (q (q (q (w 0xd2c3928015002e 0x1c947d08e8e8c8b 0x14cc6c5470f8696 0x256c44a82e310b3) (w 0x29340068ca30cc2 0x3a3446e81cd0ebe 0x1c94322870f0ca2 0x7c00b80150026)) (q (w 0x1802322c6e50696 0x155c6d285e90202 0x1cbc29481cd001a 0x10c01e87250e62) (w 0xd2c00a80170026 0x4063728645003e 0x149a0e6c1d51639 0x3d5478c45279e76))) (q (q (w 0x15dc2bf8ca11bd6 0xf43928e8f0d7a 0xd2c00b80150026 0x1482080c1011126) (w 0x14861f3832705c6 0x43406c80bb0cc2 0xf440a80331b26 0x5c00a80131096)) (q (w 0x19f46504645803e 0xf42bf857b1126 0x5400b834b0086 0x10e0808c970026) (w 0x1d840318b790c61 0x19140a988a7035a 0x1c94087810d01b2 0x54009803d1b26)))) (q (q (w 0x325c1a5801f002e 0x3a340218deb0202 0x9a45bc88a6803f 0x18c40fb831b1002) (w 0xcc3b387251d1e 0x40464b884b102a 0xf9c0098015002e 0xd8446e83251d1a)) (w 0x37ac1ac866105c6 0x7e1a5801f0086 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,57495804322383866304505198210952896531),(5,15089733908562725355524),(6,140754468692181),(7,37783396483965495401381892),(8,11363464596172608692259),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1013423178742349982),(16,4612172442925231702064),(21,37782916652445147639250992),(22,270367),(23,136904634491092),(24,1076465876675813546),(30,106663500726409),(31,106663500767381),(32,596757225156414555084433989785),(33,113261375897625),(35,145140366901257),(37,11275534473),(38,13423018121),(39,13423149193),(46,15089778950057228369924),(47,71637525696214962529476771),(48,131957100634304),(49,1121528813467279513),(50,129758144454851),(54,13691617436),(62,14942214005766452543494),(63,828750302970847368),(64,7584071727),(65,9445746397714125643928),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,12080996517),(73,107605761446326966176481300),(78,14056711752231344865312),(79,1711436585126027349),(80,563012082405703748),(81,208915598680141),(86,1270064574820999191),(88,126033542186047456325828627),(89,9335169525961855860940),(91,1269911),(100,10182981046451145187346),(110,129758010237125),(111,116558635663509),(112,954862087519248530),(114,1396146674166128665),(118,905329640121639065),(119,10201784466),(120,10604445847),(121,10604437650),(124,745534),(126,574473698879504697858763071641),(128,113261375897713),(136,116561118691392),(138,65798368007487139863547262943834980356),(140,15121510078609214046209153087049875460),(142,6936804533563641110676),(150,93700237423233158507462728),(153,229254751731771),(156,237708063293524586463538315270),(162,53175285961242823747539360430483111965),(168,1878129702909657138),(175,10625756950164750401559),(177,77380144857966264442429647),(178,123156577083445),(181,1080992567657357396),(182,170428060811295),(196,1139513522209980564),(197,3568273055513280451850333137354400068165222404),(200,195717969240100),(201,1541621599501957116888347532460036),(202,10625756950164884652056),(204,1135039062928982040),(212,105563922063512),(213,1008894837821505688),(220,1053944575775580218),(222,1342132618984276011),(223,126034132481866612198375459),(224,41377110003993686324848177025838817433),(226,15436439719),(229,131945355190313),(230,4612172440176251281449),(236,10773132750418941878306),(241,1153045214363508937),(242,94569275629730),(243,131957100634298),(244,98967590576290),(245,139104932995308),(253,51510039263268268108678510198705487876),(254,10847144907794660253730),(259,95668787273890),(260,1135039063197745276),(261,126455515512999),(262,126455515504802),(271,574462515688425413388788842632),(272,8707732500335073534116),(273,1117021365884354671),(274,1121523865665151129),(275,37782326334113491792052244),(276,616564265748172723577484288193),(277,767592345413739787173772066866),(278,140754468430005),(288,470968576149796767899684002923542193684484),(292,1071985916682657967),(297,1085498367852109997),(298,1058459173606678686),(301,1080990367292039262),(304,1342130966160039973),(305,1459212463790161989),(308,8518921538190855140360151659233284),(322,76168968220261088685293666),(325,6107414559),(329,846777897163366547),(330,1333096279181697060),(334,70126183868677649702600840),(337,75264192573685146215563457),(338,7527086824326700425365),(339,16711901396),(345,11363487114170745593876),(346,229255355588658),(349,96718677764131257546375213),(351,11215908654132681343016),(352,11216124826914795126824),(353,11216124835161333678124),(354,11216124835161333661736),(355,77378779596215884843425952),(356,138551351017535),(357,123160269275287),(364,7084405511049885106344),(365,1080961229026328744),(366,1080990369372962941),(367,98966247579705),(368,128658297061470),(386,1058450378587398298),(390,1080983765725798490),(392,126456722931775),(395,131952670105653),(408,1116976278525190201),(421,136353267695774),(433,1896051181412065302),(434,74961259993876903796998308),(436,5192910944803511829469484633424040),(445,1058472919582498986),(455,35901702239992659190927823656884683787388370075652),(456,118779765975004035110010884),(461,72544035543945051993604208),(471,2515206977083842388215272709423108),(476,3800470672083180134425),(486,139101912670389),(487,140754468823221),(489,1135012671898730676),(490,14228742341),(491,76171108344352201986490524),(492,5192920838652308857113610638590108),(497,28317464055805627391861276328959411305702026690564),(503,7583785007),(509,12886466746),(510,52178243255081260601996605983754985491),(520,131956428636255),(521,8302034746648737341625),(523,131957100691553),(524,128657088520298),(525,309504657153562302308401020950),(529,60755643707602818621972628),(531,117111747322004),(540,12027736557651680100423),(542,119860593516741),(544,1040442578087477443),(550,1117002666804420677),(552,15052921508301967499330),(557,112163609419970),(558,131957100380254),(559,116561924366530),(560,77380144655277889911382176),(562,8892407134146174632096),(565,196819494387791),(566,116561118240832),(570,13624737991),(571,1135039062928982101),(572,123158188458048),(573,70126220802706440843501704),(580,1053947874310463552),(582,9187523507528918065301),(583,4464382312605236477972),(595,1486237360290619461),(597,102264782725178),(602,126457259802649),(603,932356736383549611),(622,7858776884648553652265),(631,1044948926493917320),(632,9445818463006825767088),(633,1135039062929260602),(634,8560226112736803233928),(640,1139541563380555949),(644,2292152470062705267505270049783812),(648,12396644407632502292552),(649,14315177848892333588552),(650,9335174014715727093913),(656,37781330178388520391983108),(659,77380107905914827045380256),(660,72544109475047531433476232),(663,594281345041031373929825476744),(669,14647124667723489001476),(675,1603328202158407701),(677,1153058409979125913),(686,1135030266031145053),(689,8389533799),(712,959372836052836505),(722,13423018069),(724,8781690621113876734121),(726,1085491220154286273),(728,14647012060140618694660),(729,1080990369439285342),(747,517249968874889566908508635254028519915524),(764,596759038692803510105420464289),(777,1612349146650714147),(778,8301994186211859808392),(786,56631493402695),(793,1153058409375244441),(799,128657559036058),(803,954869236425367636),(809,138554169589859),(810,855787295844196525),(813,13135135721761327120452),(815,3121467),(823,131957436235935),(830,9187564039926101622920),(831,139104932602043),(835,63140865375838991487669998701407944708),(836,1135043461243666541),(848,475423382946119661184352665620),(852,138554573168874),(853,93091900048575593386844185),(878,140754468511931),(879,112161730027669),(886,202317723713553),(888,1139541563380416668),(890,9150666053128334041212),(892,12886425663),(895,128658297315520),(897,1085497817425494176),(898,9482711952254561558703),(900,9445854468161928601775),(901,131955623657584),(913,237501088940082),(927,77380587588830130530107572),(938,1153058407294967977),(939,105565599416414),(953,108207716346633461786214464),(956,14351864145614343290884),(957,103366643761215),(958,14499438098204019703812),(959,1769969080590188548),(960,14647012050793696116740),(961,14794586003383372529668),(962,14942159955973048942596),(963,14794631044877875544068),(964,15089787958356128956422),(965,563012083211010128),(966,3449209),(967,3481897),(968,3547457),(969,229253677752355),(970,193140408490507962174721302534),(972,3252489),(973,14315015698961427202052),(974,3416427),(975,14610163604140780027908),(976,14794640053176776130566),(977,14942204997467551956996),(978,128149162370373057381564435),(979,14351918195407746891782),(980,119860995285076),(981,14610172612439680614406),(982,233103042428978),(983,231453774987314),(984,127244054709397895025958953),(985,235302065684530),(986,3514711),(988,2367765),(989,3252501),(991,3186971),(992,3219739),(998,3514715),(999,3219749),(1000,3252517),(1002,3252519),(1006,3449129),(1007,123158187999326),(1008,3547433),(1009,3186987),(1010,3219755),(1012,29231214808626033813761762493379106538569716686866),(1018,59152836550375828698353982977071194140),(1019,3449141),(1020,108207494967673683939508322),(1021,3547445),(1022,20871847992),(1024,3449143),(1025,11474338723095222812676),(1026,3547447),(1027,3383611),(1028,3416379),(1030,3547451),(1031,122608164495519),(1032,3219773),(1033,104579020214663601210482770),(1036,7584178267),(1038,15975173135896869732384),(1039,3383643),(1040,3320792278522405650501),(1041,3219781),(1042,3252549),(1044,3252551),(1045,3187019),(1046,3219787),(1047,3318091),(1051,208915598319661),(1052,3416405),(1053,3449173),(1054,3383639),(1056,3416411),(1058,229254751731762),(1059,3219805),(1063,195721459228708),(1066,208915598417965),(1067,3514721),(1068,4169446095849823551529),(1070,1053947874310463551),(1071,3449189),(1072,27918278712),(1074,9445818464106941358256),(1076,231454580465705),(1077,72846340749793457857699976),(1080,3383659),(1081,15532428756830967447588),(1082,3481963),(1084,3187055),(1091,981901275388715101),(1092,170428463489049),(1093,1751945887061426180),(1094,76473265913203121821540508),(1095,1135006073419169829),(1096,139103993028781),(1097,927851486079336520),(1099,999919527021469868),(1102,563016481458847800),(1103,1013432526403297454),(1108,195724143591492),(1110,207266331369532),(1116,13135396890949443747880),(1117,1603340847884378153),(1118,6107439163),(1120,8855500134100294574284),(1121,1062978720179380399),(1122,130857655943341),(1124,14647174186978827886626),(1126,4612100382032457539620),(1128,1387139475112747028),(1130,1135017065582633057),(1131,70124486727690471777525896),(1132,139103993340097),(1133,126044868703094691049029636),(1136,25692219556204164505796614),(1138,109964048375872),(1140,7382507551),(1142,14462675240287337824262),(1143,74961259993876903796965417),(1144,1387144423317872681),(1146,14315182367881767813124),(1148,66524480446500),(1150,8670956120073295003800),(1152,954862088324022309),(1153,9187437914945064476808),(1155,11363757331797856657449),(1157,9298240007917838893258),(1159,129758144315567),(1161,37782916629923850497703956),(1163,1603398571909218325),(1165,136354475704372),(1167,16644833432),(1169,76171182144862936817508547),(1173,9445818464107142906029),(1175,8855509141296394911912),(1177,842268249215500451),(1179,119856968712215),(1181,14698496159),(1183,623996741834759925533552607300),(1185,11806407135271785529389),(1187,1139522868058890388),(1189,170428664791065),(1191,9298239979326844829757),(1193,24025817135),(1195,61662596385283664839377045),(1197,981897980142665818),(1199,195720317820963),(1201,7527118359970660556956),(1203,1396146674367512598),(1205,14295834819),(1207,195727364816994),(1209,195727364816999),(1252,9187564039377084031169),(1265,7416460405278793474198),(1274,140754468823227),(1301,16644833492),(1302,136352328220729),(1303,15034024057),(1304,959379434062127257),(1305,8560325192478562525320),(1306,544989436484976690),(1307,4612172457769242632233),(1308,11363739320698083385380),(1309,14462598659850004201478),(1310,1582191371073917402547305542893572),(1311,986402131136774339),(1312,1711436585125814325),(1313,1711436585461358645),(1314,901179),(1315,139104127639708),(1316,3383607),(1317,11585118260682169860122),(1319,1724175665335251888982071854546948),(1320,139104932602037),(1321,1541621601013594069809542570573828),(1322,14499483139698522718212),(1323,579387977797812130688010534940),(1324,1135039062929473620),(1325,1071985916615409820),(1326,98966248038457),(1327,116560716038202),(1328,1396149973103820825),(1329,3481957),(1330,3984938122718229372978),(1331,869298094726176922),(1332,5030612043918923643681661628219544),(1333,986391685037809818),(1334,3481959),(1335,98966247841844),(1336,1541591888941272553707278082113540),(1337,3088741),(1338,170428664864793),(1339,13209003790334295916614),(1340,9298240007367009075354),(1341,130305752391836),(1342,1630371791967707210),(1343,1630365194897940522),(1344,1071985917487964323),(1345,113262516822174),(1346,195720318345252),(1347,1333164457022914577),(1348,3383655),(1349,109963645722682),(1350,11363757331797856657444),(1351,195718640336932),(1353,6369414459848860486064506487029797),(1354,3088681),(1355,195719982514212),(1356,1873603010183364729),(1357,1711436584387829820),(1358,4464621033075992174633),(1359,544996034964029478),(1360,7527140881267734954138),(1361,31132348864501445294366740),(1362,4464364296557258113044),(1363,139101912703165),(1364,70125113921492577663877273),(1365,2398342472750139179028),(1366,6510305339),(1367,4058747620859293802546),(1368,2548021),(1369,6491123774564741343056225133461536),(1370,1826878),(1371,3416445),(1372,901185),(1373,14295867587),(1374,544996034964373545),(1375,1139515171880214682),(1376,77380144655278989221634208),(1377,7584071759),(1378,1603350194404778020),(1379,8892402629445357707420),(1380,647230),(1381,122608432963758),(1382,563016481458626613),(1383,794689),(1384,3088705),(1385,544992184458739750),(1386,196828621234246),(1387,226506308091940),(1388,574474001110883039772300050585),(1389,14295867593),(1390,7584145470),(1391,139104396091548),(1392,3416421),(1393,3416373),(1394,663631),(1395,2629941),(1396,1396151622572638246),(1397,1053962723623739578),(1398,794686),(1399,1873528234868785174),(1400,196820165517350),(1401,196819494158374),(1402,63140865328787597370806052450516205572),(1403,196820165517382),(1404,139104396083425),(1405,128651249950725),(1406,37782326334113491792052260),(1407,6912983119),(1408,140754468479157),(1409,544971292999589929),(1410,1387139475112755220),(1411,23892639749),(1412,11585118262331840045082),(1413,869297544769216676),(1414,208915598811196),(1415,1711436585461358651),(1416,131954818023509),(1417,309514631529484418341838831620),(1418,89464679944441726964629529),(1419,14295670937),(1420,770113),(1421,532503),(1422,4612172440176251281444),(1423,794683),(1424,14228070405),(1425,9187564045975026213039),(1426,60153611234756722313895573175625154594),(1427,1957982),(1428,1826875),(1430,16980517057),(1431,1053937981793280162),(1432,277330609097560008754959876102),(1433,196271215050844),(1434,1053958869426839661),(1435,93090424349585941761245209),(1436,1711436584052072501),(1437,208915598762076),(1438,9445602257235134496829),(1439,1603340847549161545),(1440,1441187618846318624),(1441,8523323606392395554974),(1442,7181492289),(1443,1396151622773940246),(1444,129205166956638),(1445,13135216819544397938756),(1446,7181492321),(1447,208915598762044),(1448,1612345298024710185),(1449,16980082797),(1450,93095146734081010892685348),(1451,1711436585126076501),(1452,1080962874736508985),(1453,1080994218401947820),(1454,1603350193397932105),(1455,1135039062929572052),(1456,15385070979222629425188),(1457,13577312604388260913200),(1458,1396151622572638230),(1459,1135039062929571936),(1460,901217),(1461,7584178273),(1462,486442641329111076),(1463,195720250826797),(1464,544994935116857380),(1465,7584178270),(1466,106115020071065),(1467,13577312605488510672937),(1468,140754468872427),(1470,11363464596172608708628),(1471,227055728476210),(1472,227055728476213),(1473,11584848046354197815322),(1474,196819964190755),(1475,3449191),(1476,4058747620859293614121),(1477,1612349146651181097),(1478,1603409575146987618),(1479,7584145502),(1480,105563317280821),(1481,1387144423384981540),(1482,4169446102448839639090),(1483,76169411041232688092758165),(1484,563016480049299512),(1485,563016481123303480),(1486,8855500134100697309386),(1487,6510305345),(1488,1657386792527847503),(1489,206716306726965),(1490,1711436584052023349),(1491,96718677547956825762406441),(1492,1603398575265251426),(1493,14295793685),(1494,1711436585461702748),(1495,770107),(1496,1603343596931948585),(1497,196819964190793),(1498,7382507579),(1499,3481969),(1500,9150449850652828827709),(1501,1135039055815041118),(1502,1711436585126076507),(1503,15496328000625061617717),(1504,1657393389933281360),(1505,563009331411722262),(1506,3800470670434114019348),(1507,13577312604387119996969),(1508,1080995317645312223),(1509,11363464597822077575204),(1510,1711436585125814331),(1511,14295736477),(1512,136352327213109),(1513,1139543212782231701),(1514,495455339551440964),(1515,128656686538949),(1516,15705358435),(1517,8633941019887496151101),(1518,960756323050513455011801989124),(1519,901211),(1520,13624737989),(1521,507935),(1522,31),(1523,1153060607526346938),(1524,131957302050973),(1525,172627352576026),(1526,107606351922296704683540516),(1527,1071985916682657962),(1528,4612194985665668710460),(1529,4612194985665668546608),(1530,196819493969961),(1531,1085498367852257482),(1532,72846562326919315621159088),(1533,14631469139),(1534,427441509965115563361383630296997228150802),(1535,563012083210747952),(1536,8855491066420986871864),(1537,517290344743213578144359533134091856977924),(1538,1630397080936497259),(1539,14228324473),(1540,14228717689),(1541,8301940162808614428822),(1542,1062978717293699247),(1543,1826926),(1544,1058450378654703779),(1545,7181492318),(1546,1013431975708008608),(1547,131957099831405),(1548,1711436585461522509),(1549,116560313409685),(1550,9298113881829974696000),(1551,1053958868621434964),(1552,77379554359468630784475293),(1554,119859653066815),(1555,140754468479163),(1556,15034122440),(1557,940910601334190783687191593080),(1558,93090719474970923953963037),(1559,6510043167),(1560,794655),(1561,911217564834510601242796245039),(1562,8892389109849510027427),(1563,1711436584051974173),(1564,1711436584387518493),(1566,1058450378654703789),(1567,132507057873052),(1568,9445818456959444689056),(1569,112162871140533),(1570,70730241040197231972810914),(1571,7416419872882147139732),(1572,9298023808193998921884),(1573,13577312605488510902349),(1574,9445818463007429746864),(1575,9445818460807802511536),(1576,77378373745326615895974041),(1577,74960485181075215703277716),(1578,1153045213625196697),(1579,11437936194384242049083),(1580,1121502422638174372),(1581,136905372475561),(1582,129207516225743),(1583,7084306412612870471737),(1584,1153058407294771353),(1585,93094151109853367920721978),(1586,195720318378052),(1587,105564391546937),(1588,105565599285306),(1589,13577744952702005682217),(1590,277322145214811609954594832390),(1591,1085496717511090332),(1592,12886425694),(1593,126458804101314),(1594,28685292827509674815923575552947507181664432521234),(1595,1058468521871622306),(1596,1085498367852232860),(1597,8892402629444485013660),(1598,136351925076062),(1599,131403384914083),(1600,136352327729215),(1601,92369178271801),(1602,959372835851509917),(1603,1071985916682657955),(1605,1044957722989633672),(1606,9150593986731625611357),(1607,1396149973305196582),(1608,15034171487),(1609,98967321780281),(1610,206720266993785),(1611,1080977171944816752),(1612,3858156880637391879129872562009310750438457350),(1613,6308765755),(1614,170980971003954),(1615,126458065084500),(1616,1008919577906888800),(1617,140754468823233),(1618,208915598368813),(1619,93090424430650735255265330),(1620,11437846119086717026326),(1621,93700606493222621519609968),(1622,1441187618913452049),(1623,104575551794423932041486355),(1624,1703910586891928834940339568640004),(1625,77380144857966262831554733),(1626,229255355711538),(1627,9445872512797410001002),(1628,70125113998057619821199513),(1629,206716306628649),(1630,1582216135013560243774555336785924),(1631,14056842373115293614154),(1632,170428262187030),(1633,1486240109874995269),(1634,116559507824680),(1635,123159531028576),(1636,11363487112521276825641),(1637,139104395731117),(1638,96718530190178667869995049),(1639,2089281327771039405301756061679620),(1640,109962438058024),(1641,9445800424966601416864),(1642,126038375449184045097173033),(1643,1117009269243183173),(1644,569483248557709473859642834972),(1645,959333248667574328),(1646,1693459025088544889),(1647,2515296122368746694291070814126084),(1648,1744917),(1649,14351949740946371952644),(1650,1053941277240696884),(1651,126034132639500296744484900),(1652,11363739317399145783337),(1653,7584178235),(1654,1139534415481446593),(1655,128657827389637),(1656,11364153649114821074994),(1657,1603340845535633449),(1658,7121298999197035692195),(1659,14295851208),(1660,199019188805706),(1661,70124486750212318741995656),(1662,9445813953358609318048),(1663,89463204128345290686382105),(1664,123157383282747),(1665,11363577187812761837597),(1666,1071986469458256035),(1667,1135035763588440154),(1668,1121520015763841193),(1669,614074481177551579073395228692),(1670,6308138891392823064149901269057540),(1671,1603340846676647972),(1672,10920972421984172711972),(1673,136355146301539),(1674,1333096278779002897),(1675,15347943297296510533668),(1676,7584145505),(1677,1085491219013312672),(1678,10625756978752388317212),(1679,864793395116884020),(1680,1053965465556934752),(1681,1008905280698359860),(1682,1080992565509873716),(1683,1080990366486618164),(1684,128654940856372),(1685,309504656821493871988420165636),(1686,3800470677032324710441),(1687,633898146602654634422681567400),(1688,90069069184355891866329122),(1689,544968544220520489),(1690,1603350193733214249),(1691,11364153649114619723812),(1692,196271215050812),(1693,756688304107593768),(1694,1947341606001797778061369811271684),(1695,29621708098817222693388308),(1696,7382720591),(1697,14462598669197799194630),(1698,71636714043979869497786549),(1699,139104932954337),(1700,7181492286),(1701,933444572722413705096765423620),(1702,1058467972921122988),(1703,11363613216609780801565),(1704,1153045214564720793),(1705,98966449619093),(1706,10920724722354997215240),(1707,1333096279584350215),(1708,8458074322074875739739718055673860),(1709,138551887888481),(1710,11363739314099469885459),(1711,8892344075503913148569),(1712,72544109475046431921832072),(1713,1744965),(1714,131954818023521),(1715,1711436585461309493),(1716,13577366650333440614441),(1717,103366643802266),(1718,7464679435843839488376080238477352),(1719,15532428756830967447572),(1720,10920972421984172711944),(1721,1711436585461358637),(1722,16040591546),(1723,7583703087),(1724,105565734125631),(1725,89462576903015238763577379),(1726,6912958543),(1727,119856968769626),(1728,8301904129062719357064),(1729,116561118437440),(1730,103366643630143),(1731,131955623403632),(1732,109964048670784),(1734,1878059875398467634),(1735,413832544966538669154628069132443368849432),(1736,7584178238),(1738,8560194582591139291289),(1739,11363464596172608577555),(1740,8818588616709818097800),(1741,1013431975909269657),(1742,869297544567750809),(1743,486442641329258546),(1744,1135026961187086431),(1745,9445746390017544257688),(1747,11363640238757300838436),(1748,959370086870974617),(1749,15532644931812305838116),(1750,38551689119995180340465144009166495897),(1751,563009331411722281),(1752,8744810636617775857818),(1753,8228076607177497976968),(1754,4464621033075992297528),(1755,104466155413658),(1756,1139541011074654397),(1757,170980635459634),(1758,231454446207044),(1759,209464213651524),(1760,1153054010859135136),(1761,126457663250629),(1762,8892375602350102462600),(1763,77379812780538091726774408),(1765,29621708139352918277373974),(1766,255037108223340089959562477572),(1767,9187564030580252770440),(1768,138554371817629),(1769,959370087072440473),(1771,815247751231381667),(1772,4612172461069388365874),(1773,130305551278274),(1774,745537),(1776,1751954682080706564),(1777,1396151622773940262),(1778,544994935116832809),(1779,8892375602350102446216),(1780,762599174861357561160967536676),(1781,927837191354384408),(1782,1396151622371262502),(1783,8043739782374401204373),(1784,544997684500004920),(1785,11363685296194319745077),(1786,138550948364351),(1787,170428060811311),(1788,11363487114170745634861),(1790,139103321989308),(1791,138554573168797),(1792,71939609532131683140452521),(1793,7584096335),(1794,11806208975238511067165),(1795,7583948862),(1796,4169446102448839475241),(1797,869299194237984938),(1798,23891640325),(1799,1541621604640814286542195166150660),(1800,1013431974902620345),(1802,1139547610694820027),(1803,940939008839930961200228819026),(1805,1711436585461260333),(1806,7018411948854286449054533474811925),(1807,229256563843149),(1808,14021128846211247677481),(1809,104576178997238185388007450),(1810,14352066847730554765318),(1811,1121528811856863416),(1812,918838790139060378),(1813,14020088499304699224117),(1814,130305349746844),(1815,792374714829109685930913316909),(1816,1711436583985127484),(1817,1085491218744877216),(1818,112163139592373),(1819,1153054010859307209),(1820,140754468872379),(1821,1878060973500547109),(1822,1135039062929211444),(1824,1067465274222354596),(1825,1035951070872600615),(1826,918837140670292132),(1827,8707921669113622519971),(1829,14020507397294648033377),(1830,1139515171880214698),(1831,77380144857966264442167465),(1832,6912720943),(1833,925743),(1835,11437526296993122795542),(1836,1711436583582212125),(1837,11476992165),(1838,139104395993269),(1839,11363757335096391540756),(1840,96717496956336108619628573),(1842,481941789339983913),(1843,1878102211830980715),(1844,6308765727),(1845,11216124833512066236456),(1846,11806407135271382786080),(1847,116561924382917),(1848,1396146674166186003),(1849,1071986469458370723),(1850,139104060137653),(1851,1603409575147118690),(1852,72846451614928575923609761),(1853,1121528813937238169),(1854,170428664815654),(1855,1711436585125765173),(1856,6913007695),(1857,1387155418501259289),(1858,9187564039927510933697),(1859,810737553594581141),(1860,170428262187046),(1861,71637525768281353465749659),(1862,927847088032825408),(1863,1035941175671111782),(1864,130304208838818),(1873,131956429430987),(1875,195720318345284),(1877,1080966173539803194),(1878,837768498012176421),(1879,4612172461069723934770),(1880,12483723315),(1881,495455339551465540),(1882,495455339551563849),(1883,1135017065582485575),(1884,562165081495519316631958159016609311752198),(1885,13208769575668834689075),(1888,188021991850015),(1889,855786745148817573),(1890,1004412131129745566),(1891,7382745147),(1892,70126220762172394527023240),(1895,864788446912536744),(1896,123709756498079),(1897,873787398823288983),(1898,170428262039574),(1899,1657439569421647980),(1900,131957100691521),(1901,101716705083529),(1902,77380144848943669944123561),(1903,109963243364404),(1904,72846562344937564031951017),(1905,72845197051658138817970329),(1906,1053968768722395188),(1907,11806208975238779568159),(1908,14698406047),(1909,119860459299015),(1910,139104932946113),(1911,1080990367292039232),(1912,8707921659766498492578),(1913,131954281152575),(1915,103915929772194),(1916,138553095847998),(1917,1085494517682479270),(1918,93091309752765234681323556),(1919,2210970833029067331860461986643972),(1921,139104395993275),(1922,1067459227311104173),(1923,139101912670395),(1924,112163139592379),(1925,65893504672012992762839186),(1927,7584047183),(1928,140754468872373),(1929,1121499673456353443),(1930,105563317805113),(1931,1080990364607684632),(1934,1121520017173127321),(1935,72846562344937562890952873),(1936,1080961229026295973),(1937,131956831944798),(1939,1121528811856863385),(1940,864793395117137981),(1941,633898146676441610717519790248),(1942,9445818463005819003055),(1945,563009331411771418),(1946,1697919189106729001),(1947,128657558904986),(1949,1153045213423902880),(1950,1135019818724311220),(1951,9298194960917522522197),(1954,8892402629446632571036),(1956,986391134141128853),(1957,1947341606001797800579367948124164),(1958,11544002637),(1959,16644833480),(1960,139104060276923),(1961,15034122392),(1962,9187491964736991600776),(1963,11585118262331840045098),(1967,954862085169905721),(1968,9335169525961855860923),(1970,900818889641361465),(1971,1564766),(1973,138553498501241),(1974,1135035764393869406),(1975,8486285993711320203427),(1976,136354475212895),(1978,1080990367828803655),(1979,1080992568865325150),(1980,959372836119945369),(1982,138553498501215),(1984,195724143730795),(1987,139104060276929),(1988,131955623329875),(1989,108207716346633461786116148),(1992,1080966173539754042),(1994,72846562344933714600403120),(1995,9150666026737168875640),(1996,129758144225455),(1997,131956832206910),(1998,122608030015637),(1999,72544183289037725239132228),(2000,7584145473),(2001,206721072169081),(2003,138554573144173),(2004,102264782921786),(2006,860290344910356643),(2008,136352864862328),(2009,138551888117884),(2010,138551887888505),(2013,6369414459848786694579663816376346),(2014,954868686601961556),(2016,756688308402659385),(2017,1053958874460004458),(2018,138552693194873),(2019,1135043461647220856),(2021,1711499815500619836),(2024,9445746390017611653309),(2027,116561118437433),(2029,1085491219281576092),(2031,16644735128),(2032,846776247090618516),(2033,7221300419586308522969641509101604),(2034,1135035764393869423),(2035,70729244834918368939991101),(2037,1603350194001715241),(2038,8634076146023091626146),(2039,8892344075503443386521),(2041,116561655562324),(2042,777501304935034428973220593690),(2043,918840439003709588),(2044,9298239979326845288572),(2047,129758010237141),(2049,13893099706),(2050,131956428636233),(2051,1139543211977195721),(2052,25233924161),(2054,14020390286112150356027),(2055,108207347366699492606492768),(2058,102264782405655),(2059,114857103286218826661691484),(2061,11438116331772267429950),(2062,486442641530585138),(2063,8707723493685574607012),(2064,1603350193397997645),(2065,1121502422705283220),(2066,131957100691567),(2067,131957100691550),(2068,129207717552335),(2069,8855513642150397698250),(2071,13909408017268712341533),(2072,8670956115124821655739),(2073,1053947878404079679),(2074,10920936393187220856840),(2075,136354475974837),(2076,1135012671696896063),(2077,7181492283),(2079,9445782428162425692357),(2080,1878054927059009559),(2081,1333122118308929553),(2082,195719647174733),(2083,1085491218744877209),(2084,1085491218744877215),(2085,14295474329),(2086,136355079856297),(2088,131957100331102),(2091,986405429940093114),(2092,1062978718233108643),(2094,131956831895646),(2095,138552693817468),(2096,8781713157804248031390),(2097,120410819084474),(2099,1135039062929309760),(2100,846777897163530409),(2101,109963243167796),(2102,11363739317948901638164),(2103,1135039055815106663),(2104,131953878499422),(2105,126457259958374),(2107,1080966177231274096),(2108,14228070417),(2109,96717496956335008839499805),(2110,13423018105),(2111,140752589160543),(2113,1080990367291785275),(2114,14020390289414376366172),(2115,116560715784250),(2118,126456656355490),(2119,138553498730620),(2120,1053968770870542420),(2121,113811936993429),(2122,1053962722549907605),(2123,59485042092705778777039635222508912644),(2125,111225344855154132972478505),(2126,139104396075233),(2127,139104060276917),(2128,1441187619047669777),(2129,8670956115125022998715),(2130,14295507101),(2131,1153045213960863901),(2132,14295670941),(2133,563006582632587305),(2137,102815746965567),(2140,77379554359467530467483801),(2141,71335294173751263377039523),(2142,8892393622247377756318),(2143,960756323050346804231322861572),(2144,117111613096084),(2145,842274297536159913),(2146,122060489269448),(2147,136353670561912),(2148,68726657818669),(2149,52178243255081260602010120081843200026),(2152,954852741670437013),(2153,77378779596215884910551200),(2155,2974053),(2156,1153060609002791125),(2158,1071985916615434396),(2159,92369177878568),(2162,1058449279075852442),(2164,10182981076687983411221),(2165,1153060609002545301),(2166,1135039061720621140),(2168,9298239982625782464615),(2169,9445782428162425790665),(2170,1058448727910678691),(2171,1396182409099517974),(2172,138548666663033),(2173,25233924149),(2175,918833841128644764),(2176,8301940156211544694937),(2177,139103993036956),(2178,105565599416378),(2179,12886425710),(2181,1053962723623600280),(2182,117111680049324),(2183,9445746397715199697053),(2184,138553498501193),(2185,92362533806097),(2186,15906545869),(2189,58337681405931763935813792),(2190,15385665537940084506683),(2191,860288694569083016),(2192,860288694636191880),(2193,76171182144862937220243660),(2194,1153045214564442265),(2195,11585325479042191155250),(2196,1013431975908974745),(2197,109963646017594),(2198,126455917600820),(2202,1116991671687913513),(2203,8892344068356080902325),(2212,116560715481151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473639 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a3400f8acf1941 0x224c2bb8ca0803f 0xd2c01e8f271eaa 0x325c0098015002e) (w 0x7c0218deb0202 0x561718d2a8027 0x5e32587250381 0x7e16b864f17f1)) (q (w 0xce292864f0935 0x18aa01ec33f04d1 0x1e0466787ab0d96 0x10e38f82e705d2) (w 0x2bfc36484e70c5d 0x51c13783ae8203 0x2ef2086c2ff05f6 0x3c2c72641ad8d16))) (q (q (w 0x214009434b877a 0xe0a042c089010e 0x21e09a8d6b07fe 0x12c433887250dc1) (w 0x214036808d0eb6 0x21c045825d148e 0xc240e182730ebe 0x374c15380cd0696)) (q (w 0xef41ac830b01aa 0x3512043c3bd0e8e 0x8b41de806b0e5e 0x136c36f40899cea) (w 0x291a12ec5530aae 0x44543564273a152 0x8b473a875b04e6 0x1d740438f530112)))) (q (q (q (w 0x23c1ff4089845a 0x27544788998845b 0x25b463089508697 0x26821d7c93d1282) (w 0x139e4f6898918c2 0x18ae1a9876b0e65 0x2b02318c533155d 0xa643a9464586b6)) (q (w 0xe44b346618e9e 0x51c658470f806e 0x73c00388d105f6 0xce02480328e5f) (w 0x29245d7856b1981 0x9c613882da902b 0x2f1a425caa914d1 0x1b3439c887b8992))) (q (q (w 0x295443f86951c3e 0x224e55b8a3b0f12 0x22563b28aa70859 0x4a453c5d91415) (w 0x10ba36bc6d70daa 0x3612457cf0907f2 0x148c38848dd8716 0x4942d749278d3a)) (q (w 0x29362688670824b 0x29a6367869d0e2a 0x3be2548c4db0ab5 0x2aa644d8ab70e72) (w 0x258a557c5d9175d 0x258e1a78c851c6a 0xb5c1184ac1a22a 0x1adc5124b2b8c86))))) (q (q (q (q (w 0x308e19c898896f7 0x30ee3928ac11fbd 0x2c043b280ed1851 0x4a61dcac11876) (w 0x1b6c0094c8587f2 0xfe41c04c898db2 0x328633d8db4992f 0x17fa658c6b7130d)) (q (w 0x41f47d8417382e6 0x95436d82ae999f 0x2622102c013040a 0x115424942af8b02) (w 0x1db48874d2b88e2 0x16d465f8bbc9b0b 0x3642138e349b17 0x364e51584279ef2))) (q (q (w 0x28726d2c259070d 0x3dd45794bbb9776 0x15d44fb4dc98ac6 0x375678483829ba7) (w 0x154c2ab84591aa6 0x34606880849bbf 0x2f7a6f5c7930f01 0x5ec1ff4dfb8d7a)) (q (w 0x27a20bdc3870702 0x384e4f689f10ac6 0xf3270cc2e3136d 0x2f845ce4e3f95b6) (w 0x39560c180129c93 0x19cc33b84d50979 0x19cc27c867489ab 0xbac6dd8c8e9cc7)))) (q (q (q (w 0x1df42238a54991f 0x8b6046822c888f 0x36ee304860f03f9 0x4a65fccbf0e71) (w 0x4a746c6d10da6 0x10f2749c4fb0302 0x1d943a54e9589f2 0x3a662b1899c9d2f)) (q (w 0x10ca74dc681133d 0x330a74ec1a70eda 0x1fac417807d0bba 0x280a271c4e30486) (w 0x2e7c502482f8bb2 0x280a74fc9db141e 0x1b0c4ec8a0d173e 0x324439287591d3e))) (q (q (w 0x318e63189c0973f 0x315a05cc0b90109 0xf2c1c58c630b4a 0x1c8c40287fb15be) (w 0x1c945ec802f17f6 0x3ac43a38bd30aae 0x1a6c3ad8e391e22 0x152e3ad854b03d6)) (q (w 0xbc2a58dc1173d 0x1a6c39286f90aae 0x5545e983cb1c72 0x7ac56f875b0e8e) (w 0x18742b889008a97 0x298c5cf8dc1025a 0x2fec39187ad100a 0x1c945ec86f9005e)))))) (q (q (q (q (q (w 0x1a6c33c85571d62 0x2f4c1e58f111c72 0x2b7c3ad874702aa 0x1e7a096c54b03d6) (w 0x43ac2ab41eb8a76 0xee4501454b8e8e 0x14cc4f289991302 0x13721dcc7210e3a)) (q (w 0x14b44cb44dd8652 0x14b44fb475b9332 0x15dc5004b9f9406 0x315e86f899497a7) (w 0x25da631c5d91331 0x2e444d44e398afe 0x29944be42df85be 0x43c450e4a659302))) (q (q (w 0xe8c3d888b09723 0x276a74fc33b1486 0x82a704c9931c12 0xb8c70442a98552) (w 0x341534e099352 0x4b43928ed89d43 0x4b45b589dc9d4b 0x276c750875d13ae)) (q (w 0x2bae575867f1d4a 0x55c13f830707a1 0xa9c57585529d43 0x3a961f389a895d7) (w 0x1882754c32b1305 0x105c5b34d399a72 0x3af65758725082f 0x2e1c19380490ee5)))) (q (q (q (w 0x9ec45889130472 0xf6c39d82e306c2 0x55c71e8d531892 0xe2c05d8f37091a) (w 0x3742ab87251f4e 0x3af457586a90aa6 0x235c00943db854e 0x115c2f1804d010a)) (q (w 0x430c621889708b2 0xf6c58b8357060e 0x425479b812f016a 0x3af42a980dd0aae) (w 0xc1e57586a9054e 0x425462184591f65 0x2bac2a98557162e 0xb8c6cf43db854e))) (q (q (w 0x38f45b98bd50ad2 0x289c7f28a1d07b6 0x3e9c5ec83071446 0x1c9415385530886) (w 0x15a46cf430795d6 0x3f9450e8b7317aa 0x3e9c5ec8a23144e 0x13b402484f487b7)) (q (w 0x169a27acbe117ae 0xb8c1ed84f505ba 0x110c2ab8e3d1aa6 0x3cdc57587250ed6) (w 0x21216ec2a70aa6 0x41a47898c4508ae 0x425479b80b505ba 0xa9c2ab85530e66))))) (q (q (q (q (w 0x15ec0cc42dd860e 0xf6e5758416860f 0xf6a20bc1db0471 0x442a16ec72505ba) (w 0xb741edc36106ae 0x2bac3548fff054e 0x356443342dd854e 0x2574492900f1362)) (q (w 0xf6c153445791ce 0xb7432687670e66 0x1dce6908a0c87b7 0x155c79b84590dbd) (w 0xb7432b48978aa6 0x244e2088b1891af 0x21ce13483a310e5 0x2f5617181d516d9))) (q (q (w 0x440a439c1d510e5 0x3116575855701ae 0x1ee03c807b0d99 0x116478390831395) (w 0x3e45038553188a 0x1c943ae8ef30822 0x27d47328a1e9893 0x312463084e70736)) (q (w 0x11f43928a1901ea 0x2bca624c2f313ba 0x1ffc433831f0ace 0xe6a690c32705c6) (w 0x34846c68a1f13ea 0xb8c63084e703ee 0x3e242b78a110eba 0x3d41798c4913f6)))) (q (q (q (w 0x277423e87251432 0x1ffc58b911c8737 0x21c4e58c611956 0x21e3928a190c12) (w 0x28442b7851513f5 0xe6c4db80870eba 0x2c5c0174087944e 0xcbc17188728737)) (q (w 0x21ce6868de28a2b 0x155c4db80bb0a41 0x24c4479802f162e 0x21c4ee872512d2) (w 0x312677980f8810f 0x41c2043c087140e 0x325c09a4d0d9b3a 0x396c14983b1070e))) (q (q (w 0xec45ba85971a1a 0x3bb45138baf1f22 0x28644db80ed1eee 0x21c1af85d90e4a) (w 0x1c2479084328527 0x35525bac3b11616 0x204a686c1f70652 0x21247c88dad0842)) (q (w 0x3e43d78baf07ba 0xb8c17986510a66 0x16d41af82930ba2 0x1d7c513876b1422) (w 0x1c9450c8609010e 0x2fd40808c6c9027 0x1ffc433821502da 0x7aa690c1f70fb6))))))) (q (q (q (q (q (q (w 0x21146738e210e5e 0x34845708ab715c6 0x75457e83a90756 0x182440989a10652) (w 0x100c4b4893111e6 0x3d43928a1905c6 0x1dac50885b50526 0x7ae043875f144e)) (q (w 0x2f543fd8efd1a41 0x7542998723108a 0x7ac27383290c12 0x3d4498829305c6) (w 0x100c23e87251432 0x5b43ca41eb810e 0xca46868bf50202 0x219c3ff87db03ee))) (q (q (w 0x924106821e8203 0x41741ee86b31692 0x28442088f9b16d2 0x3424024865105ba) (w 0x24c417981011342 0x11f450c80f512d2 0xd7c39281eb140e 0x2c5c4db82e3010e)) (q (w 0x7ac5038725005e 0x18241948cd48203 0x3d343cf429385c6 0x73c65c878105a2) (w 0x8746d642dd8392 0x87c14e908d129e 0x1e0406481af0602 0x3d449888f30f76)))) (q (q (q (w 0x1e7a0d7c049136e 0x20dc16e81af0146 0x289c61c85350a6e 0x3424328875f1422) (w 0x211414989a109ce 0xb8c0808ab715c6 0x3d44b4893111e6 0x2864304853d08fa)) (q (w 0x412c1af8b17136e 0x7ac5038725005e 0x376c3384087810e 0x21c6b241019246) (w 0x154c8148526835f 0xc646e441eb91ae 0x211441f88670ada 0x281c2ec853301f2))) (q (q (w 0x6bc50881a703d6 0x26dc171872d08ce 0x2864304808713da 0x6be58b8a270e4a) (w 0x2c045038e190c61 0x1d7c651800d204a 0x2864304808713da 0x2f8408041eb8e4a)) (q (w 0x27b411290048203 0x6be0f581af010e 0x1b20f5c04f1205 0x36cc78e421da096) (w 0x87e1af81a71eaa 0x3214ec1af1891 0x2ec2908a270eba 0x25a449888f30aae))))) (q (q (q (q (w 0x2bac5238e4885bb 0x412c2a980870e4a 0x268218cc29d140e 0x21cc39981f706c2) (w 0x23cc18c8a270eea 0x3bcc19389691262 0x277414e8a0705ba 0x286458b89b7035e)) (q (w 0x9a451343198e4a 0x18245c68a4710be 0x3bcc18c80dd11ae 0xc9c14e8a072096) (w 0x26dc2a981af13ba 0x25a449888f3162e 0xa7604387251432 0xa744fd80871621))) (q (q (w 0xa7614f8f20810f 0xa7e1e38c3b0e89 0x1c7439c85430c35 0x1046043870a8633) (w 0xa76219829d0859 0x274a273c4f70879 0x33f2293c9d50a5a 0x21c4c44543834a)) (q (w 0x5540a68da4810f 0x18c66d08bba829b 0x1c2e4cc85b9132d 0x25fc4c08e311319) (w 0x3ce00c80f28e5b 0x4d200cc01901dd 0x6c07040ef8036 0x29605280848037)))) (q (q (q (w 0x21205ac0b50109 0x33404240e18262 0x33e0678084819b 0x212065c0cb0109) (w 0x49c042412b8256 0x2160698084824f 0x1c12069ceed15d5 0xc9c55541318542)) (q (w 0xa8617986a0826b 0x106a00bc063002d 0x14d40fd441b85c6 0x70679381c083f7) (w 0x3d5a350c32710e5 0x3fd232fce7f0cbe 0x111a0b4c16902de 0x1dfc30e861b039e))) (q (q (w 0xba406082fe888f 0x1d161f487508e0b 0xfac5f147958d82 0x21ce70f90969027) (w 0x1e9a46bc5cf1c6d 0x291a275c4eb051e 0x1245f0490382ae 0xf4406e827b0472)) (q (w 0x155c8318a471d42 0xd845758c450aa6 0x2e244c840dda096 0x1d7c5808c611d62) (w 0x272c7c886bd139e 0x2a2c1e8c6091e4e 0x1cca4a7c9c30a5a 0x253c6344a8b8ece)))))) (q (q (q (q (q (w 0x270401789c30bb2 0x1d0a4a7ca5f138e 0x1d742a987471b72 0x55c1418e2c94bf) (w 0x155c2a987470e86 0x1d3a555c94f0eba 0x1af455589c50ba2 0x271c7c889cf1396)) (q (w 0x1af406991049557 0x273c55589c3138e 0x2aae4e389cb1f22 0x192c2f581c10955) (w 0xa4c41b8d208957 0xd4c4d38eb11d5a 0x2b3c6388e27064a 0x1b944e389111162))) (q (q (w 0x26442e9812d139e 0x2aac2bb89bf0956 0xf446384b11929e 0x2bcc2bd856112f2) (w 0x26440fb8b11170e 0x174c2bb89bf0956 0xf4655589c7129e 0x269c758880312cd)) (q (w 0xa8c315901508c6 0x7dc46989491e4e 0x192c39983250a4a 0x235c63844ab8ece) (w 0x27143b389c70956 0x187a255caab07a2 0x269c7568d0d090e 0x21bc0f58ae10fc2)))) (q (q (q (w 0x15fc5a8897910ce 0x182425589bf08ce 0x12ae4e38991129e 0x25e41ab8015134d) (w 0x316c0318733137a 0x27143b384ab0c9a 0x234c4a4891107a2 0xf46555812d139e)) (q (w 0x316c793804f043d 0x15862ef8ac28957 0x37a21e8c72507a1 0x1db432245df8c32) (w 0xbd439d4619834e 0x2b8455b8845158a 0x177473442f58c12 0x234e5aa8cf29007))) (q (q (w 0x1c7c44d8ae115c6 0xf9c01e494f8e56 0xeac6168b9892f3 0x5b24dfc2e3065a) (w 0x123a555c32d05c6 0xf444e68eb1065a 0x75c3104ac3934e 0x269a562c79b11ea)) (q (w 0x273c4de8daf162e 0xfdc7474b119322 0x9dc4ec9031192e 0x40a435885210506) (w 0x154c2ab84db0176 0x25844758929054e 0x3d9c7824b55943a 0x31544c24b89905e))))) (q (q (q (q (w 0x136c26c85531ba6 0x96c3b58b890d62 0x28744d98b55105e 0x2d56340898684b7) (w 0x26325c4ce9b066a 0x2e265c489a5066a 0x3a6c340832f13b5 0x269419789e0971b)) (q (w 0x15f43444b8d971a 0x3c9c0f5905e9777 0x2e247d383370d12 0x26ea5f1c9a5171a) (w 0x2f8e4d28be30652 0x27e25fac68113d5 0xca46724c2d8d02 0x30a261dcbe31d36))) (q (q (w 0x3c9c02781eb043e 0x30ec5c68b891f4e 0x2cd658b8b34971b 0x2e22624c681141d) (w 0x2f8c5c68689166a 0x15f45fa4b359876 0x1a0434b8a569713 0x2e3636b871494af)) (q (w 0x1b5c00982cf0e25 0x58e3b686d702c6 0x126a5f1c681142d 0x15ec6244c3b8a36) (w 0x33562bc8c4898d3 0x18f2673c1810c09 0x2e2267ec6d71506 0x3f0a5c4cc170c82)))) (q (q (q (w 0x33940228b550b22 0x7cc14782e30432 0x6e43638bf51bee 0x37dc1f982eb0ea2) (w 0x2e240b18cd4808b 0xe0a0b1cc170cf2 0x6e478481f38246 0x11459883dd07da)) (q (w 0x228444c878f1492 0x1b449689650e56 0x149429182d50d02 0x1c443898e9b166a) (w 0x15e4624876d1c9e 0x188c60b86e50cf2 0x58c0ad8b890e6a 0x1bf429188ae808b))) (q (q (w 0x173c302819f0eda 0x1acc522874f0372 0x1140cf8c170eda 0x2d52022ccd502c6) (w 0x16046168163962e 0xa5c3508ce50ae6 0x1d442448afb00ee 0x295a03bc04510ba)) (q (w 0x2b2434a80771026 0x1de022885d0912 0x1dc037807114ad 0x11442e86951592) (w 0x1dc817900880ef 0x114244833310ba 0x1143928688808b 0x1de5f180458e6a)))))))) (q (q (q (q (q (q (q (w 0x3b720dcc5bf186d 0x8663b682d70a4a 0x114147c7290e4d 0x1bf62b88bf48d43) (w 0x3a143888c8b0dc5 0x2fd432585251646 0x19e45aa804b0b16 0x30b40228c170ed2)) (q (w 0x162e39a86a10d12 0x30b460b8f270df9 0x1b8e39a86a10d12 0x305c3718c5b0b15) (w 0x162e39a86a10d12 0x161c399835f16a9 0x1a246168c170ed2 0x2fd22c3c7350d42))) (q (q (w 0x31242c3864b0b06 0x1a843448c170b16 0x7aa2c3cc2d0e6a 0x2d520f5ce7b0c9a) (w 0x161c23e81eb0afe 0x305c39a86a10d12 0x162c7138bf48b17 0x1a843448c1706a6)) (q (w 0xa4c3ff458b8e6a 0x1bf60fb86e392ce 0x316c74d8b3501ce 0x305c03b8f2716aa) (w 0x1cd435086890b0e 0x219a4b3c58b19ca 0x2f642338b510526 0x162c6728077008a)))) (q (q (q (w 0x316c74d896717ea 0x1a843448587182e 0x217407c40778e6a 0x173c862458780ee) (w 0x2174022802f0ea6 0x1dc39a85871a0e 0x27439e458788fa 0x1cd42c38bba813b)) (q (w 0x162e1f58ee68b0f 0x1ccc42ecedb1b8d 0x31a432585250e36 0x2fd407a80450cf2) (w 0x1a843448c170b0e 0x1d9c63449678e6a 0x1a843448c1712ce 0x15bc62449678e6a))) (q (q (w 0x33941ac87330ece 0xbc683852d1626 0x192c5ec8afb185a 0x24b42c38bf5182e) (w 0x259c5aa868112ca 0x1cd402286a10d12 0x58a022c0770912 0x3a6a0b1c04512ce)) (q (w 0x58c6728515002e 0x122457d8c1707ce 0x24b42c38bf500ee 0x259c5aa868112ca) (w 0x1cd43508689008a 0x1de570896e808b 0x58e4588c310d0d 0x1226194833512ed))))) (q (q (q (q (w 0x26aa2c3c2eb14c1 0x161c4ba46a18afe 0x1e446558407057a 0xe4c45888b71002) (w 0x22de71c89aa8b0f 0x1b42fe84d70aa5 0x25be2dc80a092cf 0x295e2b18e9f1339)) (q (w 0xff6064800707f9 0xa9c16e891313b9 0x38946a042dd93ba 0xc22489c8030f4e) (w 0x29aa14ec3c7053a 0x13dc0094a61825e 0x29846b585ab0b5e 0x2986367867289ef))) (q (q (w 0x2872535c0d70aa9 0x16d44f04afba0de 0x1c948124b2393aa 0x281c35b8a04966b) (w 0xae43498b6296a3 0x351c26d83cc8d27 0x2d563ae85530e8e 0x297c2a986dd0e7d)) (q (w 0x1c946e346dd8eba 0x14943b3864b0096 0x23c27e8f2a8e7f 0x22c2f44b899b86) (w 0x40c2ab4bbb811e 0x1ccc2928b890cfa 0x1d9c32587250e7e 0x15640818dce9713)))) (q (q (q (w 0x1d9c39985251712 0x181a081c73f0c96 0x1ccc39f8dcf020a 0x15663b385250c96) (w 0x37040828e6f0cf9 0x1cfc32587670e66 0x34ba081c5590206 0x1564081806b09b6)) (q (w 0x40e32587670a4a 0x2f32082c7251465 0xf445c890670b0e 0x2d474580ee8ab3) (w 0xe1c7d688c50116 0x15641c0803102f6 0x9dc141830f1af2 0x1aa435880670502))) (q (q (w 0x34017408b8cf2 0x3be63f86e0801b 0x19cc33a84f90979 0x3604248804e897b) (w 0x9ec03681570c0e 0x69c218842d1e7a 0x4a27cc22506be 0x69c06f8def03c6)) (q (w 0x396c8118387192e 0x316438483b116ea 0x67c457455986a6 0x7541498d168b0f) (w 0x2232384c1f70652 0x155c2a980d7148e 0x28142dc89f88e7f 0x262453a89dc911b)))))) (q (q (q (q (q (w 0x26263928b5e915f 0x158c5014a5194a2 0x1544053877e96bf 0x112425440a18142) (w 0x28ec41680a10986 0x1d4c33086bf02ce 0x1ce4458883b0e9e 0x207c050c59f0d16)) (q (w 0x1ce25baccbf1156 0x2e262b1868b1e7e 0x20bc2ec830d1415 0x15641e88baf061b) (w 0x1dac392802f1602 0x158c505455994a2 0x2946017882f0bb2 0x2760c683a70139))) (q (q (w 0x63634a8b332041 0x272365c6cb0e89 0x1b2c3d3879b1de6 0x17742ed85b9031a) (w 0x28648558609068e 0x26840438a07144e 0x294449888f312d2 0x29642ac9067005e)) (q (w 0x1a2c5ba8b88813b 0x280c47589611252 0x2bec35e8b9f1e7e 0x10443a78a590d6e) (w 0x276392802f013a 0x1b4c339824b1e89 0x9fc0ab806c8497 0xd1e00e84bc84ff)))) (q (q (q (w 0x26644d781cb1385 0x49425d80b8897b 0xbc45bf412582ae 0x179c2d342f18c1e) (w 0x12cc85149619276 0x3eea487c3f7121e 0x4bc5334a51872e 0x2cce461801294cf)) (q (w 0x2e625bad0d30025 0x16fc5cc4b898726 0x22fc3068dea9723 0x22fe172884511fe) (w 0x1f9c09081bd1495 0x14440488bf0f86 0x2adc73f807100de 0xc0245fc2e5108a))) (q (q (w 0x211445f80c10c2e 0x16e455b8e7f15c6 0x2e9429582e50732 0x155c4aa48bf956e) (w 0x393a5cfc8bf11ff 0x15f44a84be38c86 0x305e2cd884497eb 0xb945cf80bb20d9)) (q (w 0x24f25cfcae30732 0x592616c4ab0656 0x359a0b2cc2d18b6 0x30de4b48c2d956e) (w 0x5945468c5b2225 0x2e7c4b68ae3186e 0x155c05d813482cb 0x253445f8955012e))))) (q (q (q (q (w 0x290c043413582ca 0x236a0b2c2fd067a 0xcf630b868b1262 0xe645718ce102c9) (w 0x21a0b2cab705ca 0x59452189fb166e 0x2adc1728ae30732 0x22fe32e804482cb)) (q (w 0xd2c50080630e59 0x2b8c55b83990e6a 0xd2c530802e8697 0x14f47158b371c62) (w 0x2b8c55b839905ca 0xc9c17e434b8806 0xe6417285570176 0x305c4f9472d95c6))) (q (q (w 0x1cb44fb802f0c12 0x594022834b0e4a 0x19e47ab8b090476 0xb9452083e11672) (w 0x25fa0b2c809156e 0x1c2c27c8bcb0682 0xdcc62d83dd1202 0xbcc1b6855d0b36)) (q (w 0x2b8c1cc873505ca 0x2e943b4852d1012 0xd0655b852d13f6 0x2b840ea85470601) (w 0x316c3ad434b95c6 0xd044f98a070696 0x158c30488450a4e 0xd060b2839905ca)))) (q (q (q (w 0xd044fb8e311405 0xa9c3928ab70732 0xd0603c8120854f 0x3d5c5468d9704c2) (w 0x1f145f583ed0656 0x17143d187870fd6 0x284404388f31536 0x133c6b38837169e)) (q (w 0x2adc1cc8e7f0e7a 0xd2e09a880915c6 0x3eec0898b290b55 0x9c0e787a30fd6) (w 0x30e409a880905ca 0x1cf441b865d099e 0x34dc55b8e7f0732 0xe641538ae305ca))) (q (q (w 0x149e55b8e7f008a 0x2f2c180832b07f9 0x2024571839905ca 0x316c4cc45478a7a) (w 0x1fac3de854703aa 0x238c4ea87a30f0e 0x59409a88370a4e 0x30e454d834b054e)) (q (w 0x19741cc873d099e 0x149e55b8e7f008a 0x151e0ea8c5b1335 0x266c3268e7b1d51) (w 0x275c2a38bcb0652 0x2b8c1cc834b0a4e 0x122469d434b82ca 0x12ac678848985e6))))))) (q (q (q (q (q (q (w 0x2b8c1cc82e518b6 0x33c2293c34b054e 0x1c2e179806305be 0x1c2c4c98329120d) (w 0x149c571839905ca 0x149e1a582a702ca 0x59455b8d6713b9 0x3ffc74a41658a4e)) (q (w 0x19e433a86730aa6 0x3d5c11d8e7f1f96 0xe64192873307da 0xa9c2938809156e) (w 0x33c41a581650ed6 0xa9c571839905ca 0x14ec0d98a4a82cb 0x23dc51e42a78b36))) (q (q (w 0x22fc73f434b926a 0x9847ab4527956e 0xb941538e3a8e17 0xe6439e8e7f1012) (w 0xd040de42a7956e 0x4840b38f571612 0xb942a280c1108a 0xe6439e8e7f1012)) (q (w 0x3eec2dc8ab71cb2 0x1f143de87eb07fa 0x20dc3c987870f46 0x9409a880905ca) (w 0x1cf40a48e7f099e 0xe641808ab70732 0x39fc022865d15c6 0x42fa0dec2e5156e)))) (q (q (q (w 0xd1405e89351bc2 0x59409a8845037a 0x39fc26780251796 0xc0455b873d0292) (w 0x6f657182e50732 0x4d43de88370f0d 0xe6439e8e7f099e 0x3fc0644341956e)) (q (w 0x6f42a280ab0682 0x1cf40a480251796 0xb941cc8301156e 0x313c23240ab95c6) (w 0x69c28e8c4d0e32 0x16fc153879e81ff 0x1cf42678027026a 0x2adc73f826d0732))) (q (q (w 0x149c7dd41bd8156 0x34f40de859b000a 0x202457182fd0a8a 0x9b43d187eb0bd6) (w 0x39fc2678617108a 0x9c55b83990e7a 0xd0617281350156 0xe6439e832d1a9e)) (q (w 0x27f2232cae3156e 0x262c17e80c519c2 0xb940b2846515c6 0x11944c5832b0732) (w 0x5a45d740c582ca 0xdb45f580af0242 0x1f140b2880905e6 0x133c13681350f0e))))) (q (q (q (q (w 0x2adc73f83990e7a 0x185c42280ab004e 0x323450985971872 0xe6439e80ab05ca) (w 0x2adc0b280c51cfe 0x1aac2c98d3c82d3 0x4d457182e5068a 0x133c055826d004e)) (q (w 0x2adc73f83990e7a 0x1ef43f583fd08cb 0xbf46a787870f46 0x2b8c172853d065a) (w 0x9b401381351012 0xe6439e84cf0156 0x11432e859702d2 0x25fa1fecab71cfe))) (q (q (w 0x16344c1452788ca 0x1cf41fe85270b82 0x5a455b8399018a 0x11944c043fd8b2e) (w 0x1cd439e855d0a7a 0x6f2232cab70732 0xff42328a9b124a 0x2adc1cc80c502d2)) (q (w 0x1e6c0e7833c818b 0x9c09a82e51872 0x1cf426780ab04da 0x5a655b8e7f0732) (w 0x1fac29b85350f09 0x2d3c30b8fbb108a 0x9b40138809156e 0x4fc52581b3067b)))) (q (q (q (w 0x4d440482e51a7a 0x133c055826d004e 0x2adc73f83990e7a 0x21121fecc2d1262) (w 0xff429e86171f12 0xb9449881bd02d2 0x2adc73f80ab185a 0x48403a8ce282d3)) (q (w 0x6cc057859b1a7a 0x19141ee8f571612 0x185c1a088451926 0xbcc2f5876d034e) (w 0x5a4062880905ca 0x4d43c387c50f36 0xe6439e84cf04da 0x2ac0138ab71cfe))) (q (q (w 0x2a6c5a78c7482d3 0xc03a8005124a 0x1e40b3870a8007 0x2d3c7dd80af0242) (w 0x1e1c3e2880905ca 0x4d401387a30fd6 0x9b41cc873d099e 0x160558ab71cfe)) (q (w 0xdc41ba83f10241 0x6f400280070366 0x5a430b88450006 0x1e1c3d187c50fd6) (w 0x9c09a880905ca 0x1cf426780ab04da 0xe55b8e7f0732 0x1cf4001832d1a9d)))))) (q (q (q (q (q (w 0xe5718ab70732 0x1db40d383dd07b1 0x353c5098373064a 0xdb409b85c5027e) (w 0xe6439a82e505e6 0x30b4512880915c6 0x14422407582ca 0x24d41728617054e)) (q (w 0x9c09a879f02ca 0x1cf426780ab04da 0x6cc55b8e7f0732 0x1cf403a83ed1eae) (w 0x2ac4048ab70732 0x12001c003018a 0x185c42280758b36 0x3d5c58481b3027e))) (q (q (w 0x202417289df07c2 0x39fc1cc873d0156 0x1e655b81650006 0x3d5c58481b300e9) (w 0xe6439e80ab1012 0x1c5fe4075956e 0xf8448a81bd000a 0x1f14422807507e2)) (q (w 0x202417287870c2e 0x2ac1368027026a 0x39fc1cc873d099e 0xcf2002cab70006) (w 0x292c19f81b3122a 0xb94002813f1a9e 0x39fc055880915c6 0x2adc1cc80030e7a)))) (q (q (q (w 0x13b421e400380f2 0x1e4fa8be6800b 0x124067841700d9 0x1d632883612096) (w 0x13da03ccadb00d9 0xb4403640ab8252 0xe9c34a87a2815f 0x1e8a062c73d0e72)) (q (w 0x31606285bf0b7a 0x29e209ac34f1615 0xd4474e4165a1ca 0x6f6042855682d3) (w 0xafa136cfe514ed 0x36449e42a79aee 0xcf62b9858112aa 0x25721a0c75d079d))) (q (q (w 0x15bc4aa43618aee 0x1e441f3840a86eb 0x26404b872b114a 0x1c944b643d98692) (w 0x1cac54a8d1487fb 0x32ec54a8a86882f 0x83c392896d0686 0xf644b6443d928a)) (q (w 0x3fda1ecc94d0e4a 0xcf44aa895115b6 0x105c0e485730afa 0xf64392896d066e) (w 0x410c66c43d9887a 0x1cc028805507b2 0x1f74037807100a6 0xf9c85044179036))))) (q (q (q (q (w 0x105e1978417087b 0x24f2232c3531c4d 0x13c1b0821f0afe 0x2534107846512a2) (w 0x12ac4ae4361882e 0x25442bf8577127a 0x39c37189548a4f 0x149c793893d0aea)) (q (w 0xf6466c832903ee 0x14c039805100aa 0xd844a2806f00e2 0x33621b0c417129a) (w 0x1541ec84178ac6 0x1c4029807300a2 0xd861b0896900de 0x1af437688691109))) (q (q (w 0xd844b8812d12d2 0x14402a83d919b2 0x1bc038805300e6 0x22843c7903486c3) (w 0x336404c80950e56 0x1cc028805507b2 0x25b4037807100a6 0xd844b6833706c2)) (q (w 0x3b41968944812b 0x16042be893d12a2 0x23fa1b0c0951282 0xcfc4a28573067a) (w 0x257219ec361129a 0x1d9461343618af2 0x49e093806c87b3 0x160405b8c0b1279)))) (q (q (q (w 0x3c241c180951282 0xd841f3894d15b6 0x4282293d07917ea 0x106a2a2d00915a2) (w 0x25c44a689451636 0x25547818619162e 0x16042b9895d127a 0x2544a080970af2)) (q (w 0x25c220dc527067a 0x19e4345894d1f0e 0x2edc3c886ef0816 0x2b6c39588a1114a) (w 0x25c04d857312aa 0x25a404bc33d0132 0x106e2938bf50836 0x1512293c35b1dc5))) (q (q (w 0x3bec020894d067a 0x24f4324809712d2 0xa3c2be858112a2 0xf7404bc0951282) (w 0x6046a8441b8836 0xd6c0d38c0b00fe 0xfb404b45458092 0x149a04bc41b1292)) (q (w 0xcf421e441b85ae 0x149e28e8012887b 0x226c55b8b3d0e75 0x253446c83608abb) (w 0x1a2c4b28971087a 0x26404d86ef0cf6 0x22943c888a1176e 0x252204cc33d0e56))))))))) (q (q (q (q (q (q (q (q (w 0x25c0f6833d1d12 0x1c640cf85268137 0x25721b0c76d085e 0x16042bc893d0c32) (w 0x2644b480951282 0x22943c8843d129a 0x24f2293c33d0e56 0x15e4073895d02d2)) (q (w 0xc8417189450762 0x26c29383dd0636 0x253416b88991492 0x25a44528791087a) (w 0x7b419e872b0132 0x25e04b80951282 0xff204cc56f12b9 0x15420b809b812e))) (q (q (w 0x1c4029807300a2 0x158c4b4433d80de 0x105e2ba895487fb 0x2543ae8571075d) (w 0x26404b896d12aa 0x257204cc955082e 0x37ec66c43af8af6 0x1cc02880550136)) (q (w 0x25a4037807100a6 0x25c4b6812d082f 0x1c3ae83ae887b 0x10f44ac809915d6) (w 0x33a293c09712da 0x1d042ab873f1c8e 0xe6c62280dd1e0e 0x2bac0038527127a)))) (q (q (q (w 0x26421e895901a6 0x25c4b680951282 0x2b9c72f40078136 0x25c41d18327195a) (w 0x25c204ccce1000e 0x251206ec007067a 0x253458b80998132 0x250406e896918b6)) (q (w 0xdd404b896d012a 0x18c1fe433d927a 0x250449e833d12ba 0x336404b896d012a) (w 0x1cc02880550136 0x25c4037807100a6 0xdd62ba833d800e 0x2544a0864d082d))) (q (q (w 0x26220bc09712da 0x316c545894d06ae 0x255406e89690133 0x105c04a894106ea) (w 0x250206ec09712da 0x25c4b680950132 0x3741d7409987fa 0xebc19e40dd867a)) (q (w 0xcf62bf833c86eb 0xcf44a886510131 0x3744ac802f06ea 0x26c66c800712e2) (w 0x2544a0809712da 0x154037807100e6 0x2852003c05300a2 0x3a4433940518af6))))) (q (q (q (q (w 0x23944e940538122 0x8e41008ef680ab 0x278a037c421046e 0x393a038c19b1da6) (w 0x1d8c65140738c9e 0x48c258806c812b 0x25e12c82510256 0x12a204cc5d31361)) (q (w 0x26e21a882d0d02 0x241206ec2ed0b61 0x17642b6419b962e 0xa3e311828e867b) (w 0x19341bacd0d1211 0xd41ba43af806a 0xdd62bb8918806b 0x248419ec5330679))) (q (q (w 0x24e43ae800d07fb 0x19441ba89250ac6 0x1f841d78931006a 0x2bcc436886f0f6a) (w 0x188c01c80370076 0xff201ac28f126a 0x158c49c834115d6 0x24d401b8d19124a)) (q (w 0x1ed401a890d051e 0xec01c8af310da 0x1ed401b833c806b 0xec01c8af310da) (w 0xcf473b8920867b 0x192c48c8571123a 0x219c57080351262 0xa3c49a860915e6)))) (q (q (q (w 0x245201ac0390076 0x158c49c428f9632 0x3c9c06989310683 0x15ec48c8905051e) (w 0xa3e49285d30aee 0x78c0a982291b45 0xbc2ab85251b82 0x15fc48c41e38ece)) (q (w 0x397a1bac90503c6 0x243448a870f1562 0xc941ba8b17044a 0x2ec0968a8b1272) (w 0x321bac02f0aae 0x24c41a0800d8eba 0xd4311828f06ea 0x245419f890c851f))) (q (q (w 0x173c4828d5f162e 0x1494569874f0b02 0xe401d857d1232 0x158c498828f126a) (w 0x243465d89088683 0x16044828b170092 0x28cc5798a6d1142 0x188c01c803b0a4a)) (q (w 0x24c41478935006a 0x1b0c49690290ac6 0x15cc48e40358682 0x15f448c80350683) (w 0xd0201ac28f126a 0xd449c876121b2 0x24421a0c28f126a 0x2ed433c890d1cea)))))) (q (q (q (q (q (w 0x110c48a8ea71746 0x2b84450855319da 0x15cc4338a6d123a 0xd0449886bd0c5e) (w 0xd449c80390076 0x249201ac28f126a 0xa3c49a80350af2 0xd419e8920806b)) (q (w 0x1ccc42e8718806b 0xd439289288077 0xd42b98934806b 0x1ff4387428f923a) (w 0xd449a8333067b 0xd0458b890c8683 0x22947d14341851e 0xd449a8403100a))) (q (q (w 0xdd41f38e5686eb 0x24d41a08039006e 0x160449a4037806a 0x15f449a4039806a) (w 0x24d21a0c919006a 0x24d219ec035067a 0x24121bac0350e56 0xcf448680ed0b02)) (q (w 0xdc48a8035126a 0xe40cd40378682 0x355c4868039851e 0x22843c780371212) (w 0xcb4486403786ea 0xdc01a89350072 0x1d94719829c806b 0xde0d380ed06a2)))) (q (q (q (w 0xcdc07684271989 0x207c5b980a08073 0x1a2c65f87391156 0x1c01a85b90a5a) (w 0xe0414d84288143 0xa3e843819b87ee 0xe2c1d88eab0e75 0x226c55b8baf051e)) (q (w 0x173c58b80390e56 0x17940099047034e 0x3f12147c3510bc6 0x411c14786f511b2) (w 0x2b2147cb170e52 0xa761b88377027a 0x1b40dd825f1a62 0x3543e287eb16fe))) (q (q (w 0x42c3d0807d102a 0x5b40ddc0e31592 0x330474483ed148a 0x20242cb908705d6) (w 0x1cac44c8a491136 0xd4471a819b050e 0x305458b8007006a 0x66e1478039034e)) (q (w 0xfb474481bb1489 0xd441758cc11bee 0xd452488090b2e 0x226444d9087000e) (w 0x38d40ad8a670e56 0x4c28c85fe82b7 0x2c5c01c819b02b6 0x56e0d3828f182a))))) (q (q (q (q (w 0x15cc8a480f913e5 0x10a412b82708337 0x223435983dd17de 0x20643a78753113a) (w 0x27fc4fd87a913e6 0x38d41a8819b0ae6 0x69c01c80ed1c66 0xe671a8f7902b6)) (q (w 0xe40ddc51f18a9 0x3d9c214428f806e 0x2c5c1a8819b0762 0x366c2e78bbb05b6) (w 0x1ac28f828f0eda 0x69c0ad80370072 0x1ca46c9403781da 0xa6c1384037806e))) (q (q (w 0x56e84389cc8073 0x27320cdc64f0925 0xec464b427185d6 0x43c37b8ce6851f) (w 0x6743b383590c66 0x4245cb87568537 0x173c0c1818102fa 0x1c9c027821f033a)) (q (w 0x26a45e2899285b7 0xb6c30043378c12 0x4b4359819d0536 0x17a214dc04f0ece) (w 0x3c9c08142db89fe 0x3eb41c0433d80c6 0xa6c746434182f6 0x746ed429b8e4a)))) (q (q (q (w 0xd66448806c803b 0x972055c3c10155 0x2f845ce85af0d46 0xbc0968aeb0aa6) (w 0x12e481543758e4a 0xfdc1fc80132246 0x2d21d7c7252146 0x136c540855b147e)) (q (w 0x2e744b08bc909f6 0x1ac25985af1a9a 0xebe392802f075e 0x1c945b385771c25) (w 0x354c27b43fd86ea 0x26740ea8ee4882f 0x1fe40e48b4d18b2 0x108642f8b870c3a))) (q (q (w 0x38340ea8163133d 0x1c01a80450c3a 0x2d344758162884f 0x109c42d8a890ff2) (w 0xe0472d8c591dca 0x1084458873b0716 0x2f643a9874f07ba 0xd402285d30e4a)) (q (w 0x174c39282e1000e 0xb82210cb1f07a2 0x1c941fe842118b6 0x10861ba8d5b0ba6) (w 0xf9c733835313ad 0x2ecc6a4845710ce 0x28344f38773141e 0x14f45ec8421142a))))))) (q (q (q (q (q (q (w 0xdd61ba8725005e 0x3d140948bcf09ed 0x1086392802f04a6 0x109e3928cf7005d) (w 0x19c482b801d18ed 0x108421389610b4e 0xdd41fe8725005e 0x1b442138960803b)) (q (w 0x761fe8375003a 0x3db21bacbd712c1 0xff657587251efa 0xe2c79484170aad) (w 0x354c2d544178e76 0x217c17085cf1752 0x1145ec84171162 0x105e392802f07fa))) (q (q (w 0x4c28d8d990e31 0x3c2453381ab058e 0x316c0258d0107a2 0x1ac20b82d50ed2) (w 0x1c94017889700ce 0xb1e00e8ebd0c96 0x38438a82811265 0x105e28d846f09fa)) (q (w 0x3841268ec31265 0x36dc20b849308aa 0x146c116820b05b2 0x192c392802f011e) (w 0x82c1ba85528417 0x7047938d011622 0x192c44b8aeb058e 0x741fe80451d7a)))) (q (q (q (w 0xd02105c725005e 0x2d4621824d03be 0x155c79b8455212a 0xbc44b806b0aa6) (w 0x74105822d8e4a 0x7475e820b08ca 0x1acc72d8bee8417 0x41745b483dd18b2)) (q (w 0x82c2e987251f36 0x741a98e2716ce 0x2b6c4b180d30e4a 0x936392802f003a) (w 0x2d9c2e983af20b9 0x34c392820b18b6 0x13dc7938d52858f 0xf447848557075e))) (q (q (w 0x34c12682c71a02 0xbc00e8adb0416 0x3ba45cb40d38e4a 0xf442108e8d025e) (w 0x34c105812d1a02 0x936392802f0aae 0xb1e5b38acf20cd 0x3e6a055c0ab06b1)) (q (w 0xb1c055c0ab0df2 0x7456d820b049a 0x9360698725005e 0x29ba163ca5705b9) (w 0x19444d88e3d0382 0x239c00a898285b3 0x11e401a8007159e 0xb6432881c1211e))))) (q (q (q (q (w 0xbc00e80d3049a 0x318418340158e4a 0x7400a8b670eea 0x5612680d30e4a) (w 0x82c00a812d0155 0x1c94017801d15b6 0x9cc84f401581a6 0xf443598a448157)) (q (w 0x1b461f8c351a0a 0x155c22a80db010a 0x2b6c05587750aa6 0xd5c39980d30416) (w 0xbc00e8651002a 0xc1c5b340d38e4a 0x77c1258f6e8383 0x2140368c3f049e))) (q (q (w 0x154c2ab845501b6 0xe6c05580d30382 0x741058adb002a 0x31e200ac725005e) (w 0x2f84854893b1d1a 0x370c025867d11fa 0x1c9401785532052 0xcf414d8ac6803b)) (q (w 0xbc2a9801d2096 0xd5c47e401d8e4a 0x18c3268a8b03c6 0x76392802f003a) (w 0x2e5c13f80ef0169 0x303448786730966 0x340328b9d1f32 0x4c12b801d0aae)))) (q (q (q (w 0x1c94814802f1da2 0x3a2c156890a8157 0x1b414181652062 0x95c7a480ab09b6) (w 0xc5c1e88ed10026 0x154c2ab800d1c7a 0x743929029005e 0xd4c04540d3802a)) (q (w 0xa0c1408309064a 0x22e39284db00da 0x1b40ef80ef1a09 0x1945ce80850966) (w 0x34c8548b170116 0xbc2a98557001a 0x5400e87252052 0x391407783d68117))) (q (q (w 0x21425981dd1e26 0x3ffc0328b9d0c56 0x748148557001a 0xd5c392802f2152) (w 0x136c87f8e4080cb 0x154c854835700ca 0x4172032c725005e 0x354c2d584f70b9e)) (q (w 0x155c080892300ea 0x9f4141808b00ca 0xbc2a984db0d62 0x5400e8725001a) (w 0xab4818906280eb 0xa0c03a86e10cd6 0x154c00684db0d62 0x743929029005e)))))) (q (q (q (q (q (w 0xe346b74075802a 0x34248338327177e 0x2e740558be107a2 0x19471e82e300ea) (w 0x154c006801d0116 0xbc00a85570176 0x8b44f6401d8e4a 0x3e7c71e85631d66)) (q (w 0x3e9c8338209058e 0x154c221800d07b6 0x2cd4392802f002a 0x1bfc2d3400d803a) (w 0xf6c006810317c2 0x3cdc2ab8fff091a 0xbc00a8553003a 0xfdc170400d8e4a))) (q (q (w 0x3847f6889f0b9e 0x154c1ed82a91266 0xa0c14082770702 0x3cdc84a800d04ba) (w 0x542ab8553003a 0x3902006c725005e 0x1c12040158502 0xd4343401d806a)) (q (w 0x1c3cd402f800e 0x1d60038a5480cb 0x172045c0070f3d 0x1c3d1405d800e) (w 0x34e00387868157 0x1f601a800700f9 0x3be01a80070f41 0x59601a80070f11)))) (q (q (q (w 0x70600380350f4d 0x78e01a80070f55 0x82601a80071475 0x1e02105c0350ef1) (w 0xd43be422d806a 0x92e01a87828483 0x1422005c0350015 0x1c69e424d806a)) (q (w 0x1c01a8cbc84bb 0xd40038d4284e7 0xa6e01a877e84ff 0x23b2154c0071b99) (w 0xd429d42c7806a 0xd40038c9885b3 0xd40038eb885bb 0xc1e0038efe85c3))) (q (q (w 0x45600380350229 0xc9e00380351a95 0x3892007c007001d 0x37821a0c035000e) (w 0xd41344359806a 0x1c08c4269800e 0xd45984119806a 0xd42eb4375800e)) (q (w 0xd4636439b800e 0xf5e0038e0e875f 0xf6e003803511c1 0xff600380351625) (w 0x294a20bc00719bd 0xd44454421800e 0x10f60038bdc884f 0x7ea1c7c035071d))))) (q (q (q (q (w 0x1c53841fb800e 0xd4003813888af 0x436003810c8273 0x119600380351ab1) (w 0x1482237c00715e9 0x293a23cc035000e 0xf8a246c035000e 0x62a1f1c035000e)) (q (w 0xd401e418b806a 0xd4021403d800e 0x1c4494043800e 0x1c3974493806a) (w 0x13fe00388f489ef 0x138a1c8c0070721 0x1452271c035000e 0x21ca284c007006a))) (q (q (w 0x348228ac007006a 0xd42754521806a 0xd422344eb800e 0x1c0b14447800e) (w 0x1c4894163806a 0x1c5624527806a 0x165e0038f4a8a77 0x166e01a800712f1)) (q (w 0xd2a0c9c0070325 0x1c062434b800e 0xd601a80dc800f 0xc82062c467066d) (w 0x154a06ec0e7066a 0x1d541868b270202 0x1dac0068a5f0e4a 0x268474c89a48203)))) (q (q (q (w 0x297c3928101066f 0x154c273903e8203 0x19bc16d90f289cf 0x297c3b584e71216) (w 0x195c56d8725001a 0x83c3b587330e4a 0x297c18690270202 0x8b2080c725001a)) (q (w 0x388417f808b017a 0x7545708ab715c6 0xa8c002867089cf 0x118c35989e90932) (w 0x20fc2b68bdf0afe 0xeac1d4825b09ce 0x2c745ec860f0c1a 0x1a2c0ea853317aa))) (q (q (w 0x23ac50c8a1d1406 0xc3402587310dfa 0xc5c1e882e3001a 0xc941af819901ce) (w 0x297c1a987251c7a 0x1c9419b810106ba 0x406080835d14be 0x1d0c3a389030db9)) (q (w 0x96e2ab875d16aa 0x3c8a151d11500d9 0x96c392800d061a 0x11e44d741018202) (w 0x2c6445385d911c6 0x148c4ab425b825a 0x17f44ea81a7034a 0x173c2ec8e370c02)))))))) (q (q (q (q (q (q (w 0x24dc37e8998861b 0x26bc2558c5b0912 0x343928a0313aa 0xe0c1e843378202) (w 0xc74660838b07ba 0xb8c3fd880505fa 0xd74304872286bb 0x182469f44e785c6)) (q (w 0x139c073897503aa 0x27a2273c48905c6 0x15b42bf84630cfa 0x2614073835d1086) (w 0x14cc392848909ce 0x118c33e44e78096 0x21bc391856d1d76 0x377c35045b19086))) (q (q (w 0xc7c1908eb107ba 0xcd40fb85b1100a 0x44b44bb898f01ce 0x316c02584e71366) (w 0xcdc2998767061a 0x4042a980bb04b6 0x155c6a98725001a 0x39c1ae8722861b)) (q (w 0xb7c4bd82e30c12 0x354c18689d91352 0x2ec12d83370a66 0x1c9400681010aae) (w 0x276406289d085bf 0xb7c03184ab067a 0x4042ab80bb04b6 0x412062c725001a)))) (q (q (q (w 0x149433e8bf909fa 0x7dc4ca41058c96 0x1c8c402831f0afe 0x96e17180e70c12) (w 0x25d423386091a59 0xb8c244825b12fa 0x25ec6ee898084b7 0x37744f242df8afe)) (q (w 0x2c5c00682df13a2 0xb7e0808103018a 0xc3632683571515 0x18ac3258b1718ad) (w 0x404062830d05be 0x2a5c24382168643 0x15b458583130392 0x2b843da87e107a2))) (q (q (w 0x219c436886f05d6 0x17643048af31a5a 0xee4233857f1302 0x7dc1a9800d0e4a) (w 0x107c27885e8842f 0x346c4b382a3033e 0x1d9c0068e350786 0x85a189d0a90202)) (q (w 0xc84315864b162e 0x404062830d05be 0xf443bd80dc842f 0x1f6c3ec81331492) (w 0x37bc1c383d081bb 0x10cc1ee8175191e 0x37410a82b10856 0x25f41dc8609066a))))) (q (q (q (q (w 0xc240e48e5b042e 0xc840fb83132046 0xb7c31583530c96 0x1d9c58b800d0e4a) (w 0x37608080c5061a 0x2614315864b0969 0x40406280dd162e 0x40c25a41338e4a)) (q (w 0xc3406e89850266 0x40439280c5162e 0x3760e08064818b 0x3e44f2857113e5) (w 0xf9c02a4101801a 0x27ca02ac0c50202 0x280a080c9d31bba 0xc44392800d01f2))) (q (q (w 0x82c03241038e4a 0x149419e803a8267 0x1af420887670c96 0x31439287510d66) (w 0x419a01dc10300aa 0x85e2ba897b067a 0x27747048c610221 0x4b43ae80891c2a)) (q (w 0x1be410b83e717f6 0x34392803b07ce 0x4040818055018a 0x27201dc0c5001a) (w 0x1561a98d091c4e 0xec027821f1fe5 0x316c52c4089818a 0xec02a87250112)))) (q (q (q (w 0x15c47094101818a 0xec02a872518b6 0x11ba081c101018a 0x22c42cf859d175e) (w 0x87c01d41119092 0x40c02785a5042f 0xec06280550202 0x389c050841080ab)) (q (w 0x20bc475857113d2 0x15d44c2835f143a 0x3143928a0313ee 0x384a080c00d0076) (w 0x26542ba897d00c6 0x1042031c7250ae2 0x15d44ba8f271d32 0x1c940318d09134a))) (q (q (w 0xf42031c03b018a 0x1ea44cb8647175e 0xec00680c500c6 0x40e79390ec80c7) (w 0xca40818c9d0455 0x1c944d6808905c6 0x3401d80c517f6 0x18c107810100aa)) (q (w 0x13ec21286048113 0x389c33e81050452 0x11dc3b5864b0a4a 0x83c01d87250096) (w 0xe22044c08900c6 0x306c27c84310072 0x3147aa8d81223e 0x18c10780550ed6)))))) (q (q (q (q (w 0x22479381a706be 0x124462a40398076 0x1dac04482250072 0x2fec12d40398076) (w 0x83c0278217018a 0x3408080630072 0xe40278217116e 0xe602a8063041e)) (q (w 0x3e2c78e8e8314c9 0x219c3fd85cf0f52 0x5441f687230eb2 0xe2c33c83d11d62) (w 0x37f46a3867f1602 0x1dac00680c517f6 0x23645ec812d166a 0x156392803b0072))) (q (q (w 0x34242ac83d91d61 0x4b4062803b00aa 0xf641e840638072 0x22601c803b07da) (w 0x1d644178b8b18c5 0x18c3d68a6d0112 0x2cd45ec80551a12 0xec01c812d11b2)) (q (w 0x3439280c517f6 0xe464887588073 0x309c1e8403b801a 0x2cd202ac75f07da) (w 0x1d7c096803b1946 0x1c94791403b80aa 0x15600680391922 0x3244392803b1e45)))) (q (q (w 0xee096800d0072 0x18e01d87251c79 0x18c8358f2714dd 0x30a2031c0391362) (w 0x15dc2bd897d03d6 0x7ac4c140898072 0x2244f3857f198e 0x8b40f140898072)) (w 0x18b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,229256563482677),(2,119860794843333),(3,122417759324477208761040900),(4,57495804322383866304505198210952896531),(5,1842008533760098308),(6,2040027),(7,4612231016109069262852),(8,11363464596172608692259),(9,13825851550),(10,1067465274222354605),(11,75264524561031428564131993),(12,10939990167),(13,954870335467126933),(14,7017978670445036409790575547867140),(15,8892402623947866644649),(16,4612172442925231702064),(21,37782916652445147639250992),(22,270367),(23,940872212884411088938564042756),(24,1076465876675813546),(25,8892344063958369771673),(26,218257487716356),(27,905329640121507961),(28,2040033),(29,2072825),(30,126941823290525783932968964),(31,106663500767381),(32,596757225156414555084433989785),(33,7261357677331879491531564296421380),(34,15704498285),(35,145140366901257),(37,11275534473),(38,13423018121),(39,13423149193),(40,138553498501145),(41,1071985916011389090),(42,16712073408),(46,1842014031989407748),(47,71637525696214962529476771),(48,131957100634304),(49,136902151143476),(50,1747438439814627332),(54,13691617436),(55,5213153742139295092640780224110728),(56,60755680641623363023003801),(57,77380144857966262361792681),(58,1769956437951479812),(59,229262469464162),(60,117111478648988),(61,13503521126143666995231),(62,222656339492894),(63,828750302970847368),(64,7584071727),(65,9445746397714125643928),(66,959373385405841557),(67,136905304703000),(68,1121528811789754549),(69,1783467236833591300),(72,12080996517),(73,107605761446326966176481300),(74,139104396075201),(75,8670884048183659585691),(76,123157382684724),(77,118781573954090989240541253),(78,76171514195250817655021736),(79,1711436585126027349),(80,4612194976868434878468),(81,208915598680141),(82,13020446739),(85,1823999633479925764),(86,1270064574820999191),(87,918840438735315100),(88,126033542186047456325828627),(89,9335169525961855860940),(90,106663500800149),(91,1269911),(92,873787398487720084),(98,23576488659887275137712132),(100,10182981046451145187346),(101,873787398689071253),(102,873797844385079445),(103,959373384130699413),(104,959373384130732181),(105,1805985234970443780),(110,23576857594774246886965252),(111,116558635663509),(112,986394983572717723),(114,1396146674166128665),(118,905329640121639065),(119,220457316237342),(120,10604445847),(121,10940039319),(124,745534),(126,574473698879504697858763071641),(127,633898146455049156085924888729),(134,419248481291501686211864167754744488820740),(136,8518921546956674294852568847122436),(138,980472087971674499862600310788),(140,225328059175747842285173432324),(142,6936804533563641110676),(146,581898014126351560573459841174),(147,7527145383217088184475),(149,873801142920011931),(150,16980582641),(152,1157557611157397679),(153,22972025741072761161400324),(154,869297544567791780),(156,3542126168214151061528),(162,53175285961242823747539360430483111965),(166,1058448727709327517),(173,136353670447162),(175,10625756950164750401559),(177,126941823245512879752257540),(178,224855362748446),(180,72846082535912671397937305),(181,1080992567657357396),(182,170428060811295),(185,1013431975908991127),(189,864794495098929322),(196,1139513522209980564),(197,435580206971835992657511369305957039570948),(198,563003835665784909),(200,195717969240100),(201,188186230407953749620159610884),(202,10625756950164884652056),(204,1135039062928982040),(205,8892267502764704694441),(212,105563922063512),(213,1008894837821505688),(214,1711436585461620827),(215,9187559529728867246192),(220,1711436583984865309),(221,9445746388368881098905),(222,117111008960674),(223,126034132481866612198375459),(224,213860246470686),(226,15436439719),(229,131945355190313),(230,4612172440176251281449),(236,10773132750418941878306),(241,217708537167902),(242,94569275629730),(243,131957100634298),(244,98967590576290),(249,855787295844065437),(253,767559398163382233808547143684),(254,10847144907794660253730),(258,71032915225967506482290846),(259,95668787273890),(260,215509513912350),(261,1751936541212688388),(262,126455515504802),(268,8892393616748611903657),(270,117111679975577),(272,8707732500335073534116),(273,1117021365884354671),(275,37782326334113491792052244),(278,1787965338231652356),(288,1769950939722170372),(292,1071985916682657967),(293,1805979736741134340),(294,279803768318201326599764410372),(297,1085498367852109997),(298,1058459173606678686),(302,237712598388891330329757057028),(304,1342130966160039973),(305,1459212463790161989),(308,126941823038322555130126340),(310,13209003792540432826438),(312,136351925076019),(313,23576857671343687828996100),(319,215509514051643),(322,76168968220261088685293666),(325,6107414559),(327,869297544567799967),(329,1878118149514502185),(330,1333096279181697060),(333,216060678782980),(334,777511577262194832877031866391),(335,9445872503451561664681),(336,58034637992479510613082132),(337,130306423488668),(338,7527086824326700425365),(339,11216129338760961032232),(340,31132459499919444575141892),(343,131951596871792),(345,11363487114170745593876),(346,229255355588658),(349,96718677764131257546375213),(351,11215908654132681343016),(352,11216124826914795126824),(353,11216124835161333678124),(354,11216124835161333661736),(355,1765463286167887918),(356,138551351017535),(357,123160269275287),(364,1787979085415464964),(365,131406606581918),(366,57491017589530227767376192838092308498),(368,8376912496917237589239450678476830),(376,227054654545955),(378,126035128889809657284673589),(386,1058450378587398298),(387,269893900516243570783747801092),(392,126456722931775),(395,131952670105653),(396,14021128846213328314451),(403,13909408043658937589764),(408,1116976278525190201),(416,213862461562910),(419,8707921668563799457955),(421,614054530138126393590352691218),(428,213861655527428),(432,4888650044064751854962995279298734),(433,1896051181412065302),(434,74961259993876903796998308),(436,5192910944803511829469484633424040),(442,4132548110150694977566),(445,1058472919582498986),(455,4382532011717853905142556598740806126390181892),(456,14499483151245609754628),(461,7707625163717412455506751466602500),(471,33852800929542432855785502),(486,139101912670389),(487,140754468823221),(488,16711630906),(489,1135012671898730676),(490,14228742341),(491,188186231035255650212670308356),(492,139103321989307),(493,382843905034723349),(497,421963096496546676633675043716421891833860),(503,7583785007),(509,12886466746),(510,4612127416275209461764),(521,8302034746648737341625),(523,307042983687591149205452980228),(524,128657088520298),(525,8892235973167320187033),(528,188186230592479744849797677060),(529,60755643707602818621972628),(531,213860581916676),(540,12027736557651680100423),(542,117279824591127130738745348),(544,1040442578087477443),(547,973128469260990032959909281796),(550,1117002666804420677),(552,15052921508301967499330),(555,188182603630526434778720468996),(557,112163609419970),(558,131957100380254),(559,116561924366530),(560,77380144655277889911382176),(562,126035128862781461175377924),(565,196819494387791),(566,116561118240832),(570,13624737991),(572,562985691106148356),(573,70126220802706440843501704),(582,25692219515670119061798916),(583,4464382312605236477972),(585,38094489930212815589380882244201589171869211394052),(595,1486237360290619461),(603,932356736383549611),(606,8855419042366013898842),(618,8781708644858772078762),(622,959323350176800809),(625,235231277369251942769885536290),(629,1751961284318208030),(631,1044948926493917320),(633,1135039062929260602),(634,8634121173223272161433),(635,51176981748309780735544665969199874052),(639,1747458785141817348),(640,1139541563380555949),(644,4611978786491584552964),(648,12396644407632502292552),(649,14315177848892333588552),(650,8458651207573607142604139640619012),(656,8437759724820096112090839886667812),(659,1751959085026648110),(660,72544109475047531433476232),(663,594281345041031373929825476744),(669,960749069052707266935260413956),(673,77380107905913727533719709),(674,9445746386169320775833),(675,75264524610566619975295013),(677,140754468872405),(686,933484167994867997496744722540),(688,925775),(689,8389533799),(707,77379554409009875885883551),(709,1441187618913452063),(712,959372836052836505),(715,237712598388891333078536126468),(717,15495828038394260660228),(724,8781690621113876734121),(726,1085491220154286273),(729,1080990369439285342),(751,762600988545306953025147281458),(764,596759038692803510105420464289),(777,1612349146650714147),(778,8301994186211859808392),(780,8892344059559786389657),(786,56631493402695),(792,9298240003518650876001),(799,128657559036058),(803,954869236425367636),(809,138554169589859),(810,855787295844196525),(813,13135135721761327120452),(815,4612172441275964235818),(816,770095),(836,1135043461243666541),(841,111225787599524400567001129),(852,138554573168874),(869,6912745519),(875,132507192058014),(879,112161730027669),(888,1139541563380416668),(892,12886425663),(897,1085497817425494176),(898,11363577186163292930067),(900,959323349035909161),(913,237501088940082),(927,9335110964320541302937),(930,7382507567),(965,563012083211010128),(966,3449209),(967,3481897),(968,3547457),(969,229253677752355),(970,7583834159),(972,3252489),(974,3416427),(978,128149162370373057381564435),(982,233103042428978),(983,231453774987314),(984,127244054709397895025958953),(985,235302065684530),(988,2367765),(989,3252501),(991,3186971),(992,3219739),(998,3514715),(999,3219749),(1000,3252517),(1002,3252519),(1007,123158187999326),(1009,3186987),(1010,3219755),(1012,29231214808626033813761762493379106538569716686866),(1018,59152836550375828698353982977071194140),(1019,3449141),(1021,3547445),(1024,3449143),(1025,6107439135),(1026,3547447),(1027,3383611),(1028,3416379),(1030,3547451),(1031,122608164495519),(1032,3219773),(1033,532511),(1034,227054721654840),(1036,7584178267),(1038,15975173135896869732384),(1039,3383643),(1040,3320792278522405650501),(1041,3219781),(1042,3252549),(1044,3252551),(1045,3187019),(1046,3219787),(1051,208915598319661),(1052,3416405),(1053,3449173),(1054,3383639),(1056,3416411),(1058,229254751731762),(1059,3219805),(1061,5030612046639449477690593302069412),(1063,195721459228708),(1066,208915598417965),(1067,3514721),(1068,4169446095849823551529),(1071,3449189),(1072,27918278712),(1074,9445818464106941358256),(1077,72846340749793457857699976),(1080,3383659),(1082,3481963),(1084,3187055),(1085,111225344855146434646253609),(1091,981901275388715101),(1092,170428463489049),(1095,1135006073419169829),(1098,76472860044298904206246048),(1102,563016481458847800),(1108,195724143591492),(1110,207266331369532),(1111,11438062295173808652347),(1116,13135396890949443747880),(1117,1603340847884378153),(1118,6107439163),(1120,8855500134100294574284),(1121,1062978720179380399),(1122,130857655943341),(1124,14647174186978827886626),(1126,4612100382032457539620),(1128,1387139475112747028),(1129,7221300454343479108604203681259556),(1130,1135017065582633057),(1131,1153054010859135071),(1132,139103993340097),(1134,102814672478269),(1140,7382507551),(1143,74961259993876903796965417),(1144,1387144423317872681),(1148,66524480446500),(1152,954862088324022309),(1155,11363757331797856657449),(1157,9298240007917838893258),(1163,1603398571909218325),(1165,136354475704372),(1167,16644833432),(1171,77380144857965714686615757),(1173,9445818464107142906029),(1175,8855509141296394911912),(1177,842268249215500451),(1179,119856968712215),(1181,14698496159),(1183,623996741834759925533552607300),(1185,11806407135271785529389),(1187,1139522868058890388),(1189,170428664791065),(1191,527399030726557946713817292836),(1193,24025817135),(1197,981897980142665818),(1199,195720317820963),(1200,123160000839882),(1201,959378883769442473),(1205,14295834819),(1207,4612194979067458134084),(1209,195727364816999),(1220,1135044011402985684),(1247,1387177412827455517),(1252,9187564039377084031169),(1265,7416460405278793474198),(1274,140754468823227),(1301,16644833492),(1302,136352328220729),(1303,15034024057),(1304,959379434062127257),(1305,8560325192478562525320),(1306,544989436484976690),(1307,4612172457769242632233),(1308,11363739320698083385380),(1312,1711436585125814325),(1313,1711436585461358645),(1314,901179),(1315,139104127639708),(1316,3383607),(1317,11585118260682169860122),(1318,1071986469458550989),(1320,52178243255080958149180773441946755098),(1324,1135039062929473620),(1325,1071985916615409820),(1326,98966248038457),(1328,1085497268340842666),(1329,3481957),(1332,8892389116999288594608),(1333,117111142981785),(1334,3481959),(1337,3088741),(1338,170428664864793),(1341,130305752391836),(1342,1630371791967707210),(1343,1630365194897940522),(1345,113262516822174),(1346,195720318345252),(1348,3383655),(1351,195718640336932),(1352,130306423758996),(1353,6369414459848860486064506487029797),(1355,195719982514212),(1356,1873603010183364729),(1358,4464621033075992174633),(1359,544996034964029478),(1360,7527140881267734954138),(1361,31132348864501445294366740),(1362,4464364296557258113044),(1363,139101912703165),(1364,13909980058537115222078),(1365,170432422912031),(1366,6510305339),(1367,745531),(1369,6491123774564741343056225133461536),(1370,1826878),(1371,3416445),(1372,901185),(1373,14295867587),(1374,544996034964373545),(1375,1139515171880214682),(1376,1067470222628659369),(1377,837768490764419092),(1380,647230),(1381,122608432963758),(1382,563016481458626613),(1383,794689),(1385,544992184458739750),(1386,196828621234246),(1387,226506308091940),(1388,574474001110883039772300050585),(1389,14295867593),(1390,7584145470),(1391,139104396091548),(1392,3416421),(1393,3416373),(1394,663631),(1396,1396151622572638246),(1398,794686),(1399,1873528234868785174),(1400,196820165517350),(1403,196820165517382),(1404,139104396083425),(1405,1135039062928752751),(1406,37782326334113491792052260),(1407,6912983119),(1409,544971292999589929),(1410,1387139475112755220),(1411,23892639749),(1413,869297544769216676),(1414,208915598811196),(1415,1711436585461358651),(1418,89464679944441726964629529),(1419,14295670937),(1420,770113),(1421,532503),(1422,4612172440176251281444),(1423,794683),(1424,14228070405),(1425,9298140903428007370816),(1426,60153611234756722313895573175625154594),(1427,1957982),(1429,72846303896839356083912868),(1430,16980517057),(1431,1053937981793280162),(1433,8707921675710759395486),(1434,136905305702511),(1436,1711436584052072501),(1437,208915598762076),(1439,1603340847549161545),(1440,1441187618846318624),(1441,8523323606392395554974),(1442,7181492289),(1443,1396151622773940246),(1444,129205166956638),(1445,13135216819544397938756),(1446,7181492321),(1447,208915598762044),(1448,1080992568060010586),(1449,16980082797),(1451,1711436585126076501),(1452,1080962874736508985),(1453,1080994218401947820),(1454,1603350193397932105),(1455,1035947769452175450),(1456,15385070979222629425188),(1457,13577312604388260913200),(1458,1396151622572638230),(1459,1135039062929571936),(1460,901217),(1461,7584178273),(1462,486442641329111076),(1463,195720250826797),(1464,544994935116857380),(1465,7584178270),(1466,633887567320965733768578203806),(1467,13577312605488510672937),(1468,140754468872427),(1469,1117024657037189227),(1470,11363464596172608708628),(1471,227055728476210),(1472,227055728476213),(1473,11584848046354197815322),(1474,196819964190755),(1476,4612231004564197171256),(1478,72846488539946319787458718),(1479,7584145502),(1480,4612231004014105788445),(1481,1387144423384981540),(1482,4169446102448839639090),(1484,563016480049299512),(1485,563016481123303480),(1488,1657386792527847503),(1489,206716306726965),(1491,96718677547956825762406441),(1493,14295793685),(1494,1711436585461702748),(1495,770107),(1496,1603343596931948585),(1497,196819964190793),(1498,7382507579),(1499,3481969),(1500,9150449850652828827709),(1502,1711436585126076507),(1504,1657393389933281360),(1505,563009331411722262),(1507,13577312604387119996969),(1510,1711436585125814331),(1512,136352327213109),(1513,123159932780617),(1514,486442641329135657),(1515,128656686538949),(1516,15705358435),(1517,8633941019887496151101),(1519,901211),(1520,13624737989),(1521,77380144857966264375058601),(1522,31),(1524,131957302050973),(1525,172627352576026),(1526,107606351922296704683540516),(1527,1071985916682657962),(1528,4612194985665668710460),(1529,4612194985665668546608),(1531,1085498367852257482),(1532,72846562326919315621159088),(1533,14631469139),(1535,563012083210747952),(1536,8855491066420986871864),(1537,517290344743213578144359533134091856977924),(1538,1630397080936497259),(1539,14228324473),(1540,14228717689),(1541,8301940162808614428822),(1542,1062978717293699247),(1543,1826926),(1544,1058450378654703779),(1545,7181492318),(1546,1013431975708008608),(1548,1711436585461522509),(1550,9298113881829974696000),(1551,1053958868621434964),(1552,77379554359468630784475293),(1553,1080947481573720121),(1554,119859653066815),(1555,140754468479163),(1556,15034122440),(1557,940910601334190783687191593080),(1558,1878069771674017845),(1559,6510043167),(1560,794655),(1561,911217564834510601242796245039),(1564,1711436584387518493),(1565,8892375592454497812616),(1566,1058450378654703789),(1567,132507057873052),(1568,9445818456959444689056),(1569,112162871140533),(1571,7416419872882147139732),(1573,13577312605488510902349),(1576,77378373745326615895974041),(1577,74960485181075215703277716),(1578,1153045213625196697),(1581,136905372475561),(1582,129207516225743),(1583,7084306412612870471737),(1586,195720318378052),(1587,105564391546937),(1589,13577744952702005682217),(1591,1085496717511090332),(1592,12886425694),(1593,126458804101314),(1596,1085498367852232860),(1597,8892402629444485013660),(1598,136351925076062),(1600,136352327729215),(1601,92369178271801),(1602,927847638929727662),(1603,1071985916682657955),(1604,131407411994782),(1605,1044957722989633672),(1608,15034171487),(1609,98967321780281),(1610,206720266993785),(1613,6308765755),(1615,126458065084500),(1616,4464621033075925188664),(1617,140754468823233),(1618,208915598368813),(1619,93090424430650735255265330),(1620,11437846119086717026326),(1623,104575551794423932041486355),(1624,1053925883272618008),(1625,77380144857966262831554733),(1626,229255355711538),(1627,9445872512797410001002),(1628,70125113998057619821199513),(1629,206716306628649),(1631,37782916783066031587999818),(1632,170428262187030),(1633,1486240109874995269),(1636,11363487112521276825641),(1637,139104395731117),(1638,96718530190178667869995049),(1639,16644636824),(1640,109962438058024),(1641,9445800424966601416864),(1643,1117009269243183173),(1644,569483248557709473859642834972),(1645,959333248667574328),(1646,1693459025088544889),(1648,1744917),(1652,11363739317399145783337),(1653,7584178235),(1655,128657827389637),(1657,1603340845535633449),(1658,7121298999197035692195),(1659,14295851208),(1660,199019188805706),(1661,70124486750212318741995656),(1662,72846340961476385917362334),(1663,89463204128345290686382105),(1664,123157383282747),(1665,11363577187812761837597),(1666,1071986469458256035),(1669,614074481177551579073395228692),(1670,1333122118107602952),(1671,1603340846676647972),(1672,10920972421984172711972),(1673,136355146301539),(1677,1085491219013312672),(1678,10625756978752388317212),(1679,864793395116884020),(1681,1008905280698359860),(1682,1080992565509873716),(1683,1080990366486618164),(1684,128654940856372),(1685,8560329698827103183043),(1689,544968544220520489),(1690,1603350193733214249),(1692,563009331613106212),(1698,71636714043979869497786549),(1703,11363613216609780801565),(1704,1153045214564720793),(1705,98966449619093),(1710,11363739314099469885459),(1712,72544109475046431921832072),(1713,1744965),(1715,1711436585461309493),(1716,13577366650333440614441),(1717,103366643802266),(1718,7464679435843839488376080238477352),(1720,10920972421984172711944),(1721,1711436585461358637),(1722,16040591546),(1723,7583703087),(1725,89462576903015238763577379),(1726,6912958543),(1727,119856968769626),(1729,116561118437440),(1730,8892344075503913148573),(1731,131955623403632),(1732,109964048670784),(1733,37782916796577929981739082),(1735,413832544966538669154628069132443368849432),(1736,7584178238),(1738,8560194582591139291289),(1739,11363464596172608577555),(1743,486442641329258546),(1745,9445746390017544257688),(1746,1058449279075770522),(1747,11363640238757300838436),(1748,959370086870974617),(1749,15532644931812305838116),(1751,563009331411722281),(1752,8744810636617775857818),(1754,4464621033075992297528),(1755,104466155413658),(1757,1324112719359836199),(1758,231454446207044),(1759,209464213651524),(1762,8892375602350102462600),(1765,29621708139352918277373974),(1768,138554371817629),(1770,918840439607877786),(1771,815247751231381667),(1772,4612172461069388365874),(1774,745537),(1778,544994935116832809),(1779,8892375602350102446216),(1782,1396151622371262502),(1784,544997684500004920),(1785,11363685296194319745077),(1786,138550948364351),(1787,170428060811311),(1788,11363487114170745634861),(1789,7584145499),(1790,139103321989308),(1791,138554573168797),(1792,71939609532131683140452521),(1793,7584096335),(1794,11806208975238511067165),(1795,7583948862),(1797,869299194237984938),(1798,23891640325),(1800,1013431974902620345),(1801,1135039062929375304),(1803,940939008839930961200228819026),(1805,1711436585461260333),(1806,7018411948854286449054533474811925),(1807,229256563843149),(1808,14021128846211247677481),(1809,104576178997238185388007450),(1811,1121528811856863416),(1812,918838790139060378),(1815,792374714829109685930913316909),(1817,1085491218744877216),(1818,112163139592373),(1819,1153054010859307209),(1822,1135039062929211444),(1823,1139527817203523765),(1824,1067465274222354596),(1825,1035951070872600615),(1826,918837140670292132),(1829,14020507397294648033377),(1830,1139515171880214698),(1832,6912720943),(1833,925743),(1834,122609372487854),(1836,1711436583582212125),(1837,11476992165),(1838,139104395993269),(1840,96717496956336108619628573),(1841,129758144356522),(1843,1878102211830980715),(1845,11216124833512066236456),(1846,11806407135271382786080),(1848,1396146674166186003),(1849,1071986469458370723),(1850,139104060137653),(1852,72846451614928575923609761),(1854,170428664815654),(1855,1711436585125765173),(1856,6913007695),(1859,810737553594581141),(1860,170428262187046),(1862,132507192090782),(1865,122608902586519),(1867,1139540463197888700),(1870,72846082535912671599263897),(1871,563012080190791721),(1873,131956429430987),(1874,105565196378164),(1875,195720318345284),(1879,4612172461069723934770),(1880,12483723315),(1882,495455339551563849),(1883,1135017065582485575),(1888,188021991850015),(1890,1004412131129745566),(1891,7382745147),(1892,70126220762172394527023240),(1895,864788446912536744),(1897,873787398823288983),(1898,170428262039574),(1899,1657439569421647980),(1903,109963243364404),(1904,72846562344937564031951017),(1906,1053968768722395188),(1909,119860459299015),(1911,1080990367292039232),(1912,8707921659766498492578),(1913,131954281152575),(1915,103915929772194),(1921,139104395993275),(1922,1067459227311104173),(1923,139101912670395),(1924,112163139592379),(1927,7584047183),(1930,105563317805113),(1931,1080990364607684632),(1935,72846562344937562890952873),(1939,1121528811856863385),(1940,864793395117137981),(1942,9445818463005819003055),(1945,563009331411771418),(1946,1697919189106729001),(1949,1153045213423902880),(1950,1135019818724311220),(1959,16644833480),(1960,139104060276923),(1963,11585118262331840045098),(1967,954862085169905721),(1968,9335169525961855860923),(1970,900818889641361465),(1973,138553498501241),(1976,136354475212895),(1980,959372836119945369),(1984,195724143730795),(1987,139104060276929),(1994,72846562344933714600403120),(1995,9150666026737168875640),(1998,122608030015637),(2000,7584145473),(2001,206721072169081),(2003,138554573144173),(2004,102264782921786),(2008,136352864862328),(2010,138551887888505),(2013,6369414459848786694579663816376346),(2014,954868686601961556),(2016,756688308402659385),(2018,138552693194873),(2019,1135043461647220856),(2021,1711499815500619836),(2024,9445746390017611653309),(2027,116561118437433),(2029,1085491219281576092),(2031,16644735128),(2032,846776247090618516),(2033,7221300419586308522969641509101604),(2034,1135035764393869423),(2035,70729244834918368939991101),(2037,1603350194001715241),(2039,8892344075503443386521),(2042,777501304935034428973220593690),(2044,9298239979326845288572),(2049,13893099706),(2051,1139543211977195721),(2052,25233924161),(2054,14020390286112150356027),(2059,114857103286218826661691484),(2061,11438116331772267429950),(2062,486442641530585138),(2063,8707723493685574607012),(2067,131957100691550),(2071,13909408017268712341533),(2073,1053947878404079679),(2075,136354475974837),(2076,1135012671696896063),(2077,7181492283),(2080,1878054927059009559),(2082,195719647174733),(2083,1085491218744877209),(2084,1085491218744877215),(2085,14295474329),(2086,136355079856297),(2088,131957100331102),(2092,1062978718233108643),(2096,8781713157804248031390),(2105,126457259958374),(2107,1080966177231274096),(2109,96717496956335008839499805),(2110,13423018105),(2111,140752589160543),(2114,14020390289414376366172),(2115,116560715784250),(2119,138553498730620),(2120,1053968770870542420),(2121,113811936993429),(2125,111225344855154132972478505),(2126,139104396075233),(2127,139104060276917),(2130,14295507101),(2131,1153045213960863901),(2132,14295670941),(2133,563006582632587305),(2137,102815746965567),(2140,77379554359467530467483801),(2141,71335294173751263377039523),(2142,8892393622247377756318),(2144,117111613096084),(2147,136353670561912),(2148,68726657818669),(2149,52178243255081260602010120081843200026),(2152,954852741670437013),(2155,2974053),(2158,1071985916615434396),(2164,10182981076687983411221),(2170,1058448727910678691),(2171,1396182409099517974),(2172,138548666663033),(2173,25233924149),(2176,8301940156211544694937),(2177,139103993036956),(2179,12886425710),(2182,117111680049324),(2184,138553498501193),(2186,15906545869),(2189,58337681405931763935813792),(2191,860288694569083016),(2192,860288694636191880),(2194,1153045214564442265),(2195,11585325479042191155250),(2196,1013431975908974745),(2197,109963646017594),(2198,126455917600820),(2202,1116991671687913513),(2203,8892344068356080902325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473639 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2261a98e270111 0x4063928b171e2d 0x2624080857b16cd 0xec01c80890e4a) (w 0x3b458b809c8203 0x15dc2bd89f1131a 0xec0448101142a 0x35fa031c0630072)) (q (w 0x280c2b18a071e4e 0x282c01c8a010e4a 0x2f4a044c03b001a 0x3404489e50072) (w 0xe401d89888113 0xe461480391392 0x19c488a890a813b 0x32fc81386b3093e))) (q (q (w 0x3c9c0d7868b0e9e 0x32444c2857713d2 0x274299800d0076 0x1c9450680890b6a) (w 0x1c94506857b0072 0x211457741018072 0x2d9c62d86091c86 0xec01c87250af6)) (q (w 0x404044853305c6 0x40e031832b01ce 0x2d9c5bf854715ad 0x16d42a984430c12) (w 0xb8c01d80390e4a 0x27403180890a66 0x390c18f41058202 0x2d9c4228c5b0ffe)))) (q (q (q (w 0x14cc01d87250c12 0xe408082e30112 0x189c5b4415180c6 0x1ffc41f831f0ada) (w 0x2adc4208e16835f 0x2ab41e881af03d7 0x224299810502a2 0xe4648810105c6)) (q (w 0x7aa0a8c063001a 0x18942b641af8a66 0xe464881af107e 0x385a0d7c533001a) (w 0x1ecc3d787cd1162 0xb8c55683d1035e 0x316c5b341af8a66 0x54419481af1336))) (q (q (w 0x224082803b0e4a 0x41603180390202 0x16cc62d84dd1335 0x3401c8c910e4a) (w 0x343414987da82a3 0x25d20f5c995035f 0x11c0f58f27035e 0x5440438c5b0aee)) (q (w 0x37ec57f81e30f32 0x41407585670cc2 0x4040448103013a 0x18c00680391922) (w 0xe401d805080c7 0x2634793863080a3 0x1c9488889f100a2 0xec0318a15001a))))) (q (q (q (q (w 0x15ec3ef40518072 0x3401c80511922 0x25ec567898280c7 0x18e031803900a2) (w 0x338423c4087962e 0x14841338afc8113 0x75419487090526 0x274437280171326)) (q (w 0x26a4171857700aa 0x1c944ec8063010e 0x14401d8acf1646 0x144567846d001a) (w 0xe464880510fbe 0x2b3c4f0400d801a 0x3401c8a1500a2 0x44d44d1400d8076))) (q (q (w 0x49403640179926 0xe0c6db84b3060a 0x2dec5104039825e 0x146097863e8077) (w 0x60c0c080391275 0xe609785ab00a2 0x26d2028c0450e71 0x97202aca21065a)) (q (w 0x21e13580638296 0x4d204ecc431ad5 0x2cd401d410183ba 0x40e6bb86ea8077) (w 0x2822082c82d0411 0x284c2e785d10b4e 0x54680f8654824b 0x291a0d7c3c71bf9)))) (q (q (q (w 0x1b6433b41eba096 0x4761aa811c842f 0x3b12082c1050951 0x2a9c74b421f8306) (w 0x8a62758064844b 0x4260ce8ed30211 0xaa115c6bf0411 0x4a015c68b057a)) (q (w 0x3e5428e85230b0e 0x179c0bb810e84b7 0x8da0bbcc8b0596 0x245a165c23504f2) (w 0xe8c16fc3031b4e 0x5c40bc810e860b 0x5c60ea8aa4821f 0x1fc20bcc4731875))) (q (q (w 0x29cc310430d8156 0x40dc51543138e56 0x206450743218e52 0x332c1e48a112206) (w 0xca62bc8a0100ce 0x32447838c9b1389 0x1ac2bc86a70e92 0xcdc66d8a10866f)) (q (w 0x246c19f85791456 0x33a19bc7290642 0xd1c2a9855708aa 0x1ac8818a4704ea) (w 0xcdc507433d80ce 0x28bc515891f067a 0x1ca42bc832913ae 0x298437d8a328653)))))) (q (q (q (q (q (w 0x34143a180b318de 0x19c0358a47049e 0x258464585a68167 0x115406780b309ea) (w 0xca482685530aae 0x1ca4515891f0092 0x13d42d340b3945e 0xca602484ef1916)) (q (w 0x12fc5eb843f1b29 0x275a194c32912c2 0x80411982d108f2 0x239c05d80cf03b6) (w 0x41342bc80490aae 0xe41e943378e52 0x76c85d90bd1972 0xb4c34f8557019e))) (q (q (w 0x258425d833716ce 0x3dac190891b0af2 0x1ac82683290166 0x28bc3948a2b123e) (w 0xe46458c5c8073 0x28bc024904d0652 0xe60358729123e 0x416410b8c3f16cd)) (q (w 0x155a10bc067049e 0x13bc22a8217019e 0x155c51542178092 0x18e411943298e52) (w 0x9f46b085290a5e 0x76c82c88c5187e 0xca213ec06700d6 0x2cc10b827d019e)))) (q (q (q (w 0x247c0248a2b0af2 0x28ac4b58a2f0e52 0x126a10bca2f0e52 0x85c7758d95000a) (w 0x1ca448f8a2f0092 0x43ea002c03900d6 0x1a2c17a82179136 0x193c3248a11141a)) (q (w 0x1ca4190891b000a 0x14cc0598f6b145e 0x162bc80391402 0x283c4738465042d) (w 0xc8448d8573000a 0x266c0598f6b0e52 0x1b4c33940058af2 0x87201cc20d038a))) (q (q (w 0x28ac0028a2f08b2 0x28ac2a98729123e 0xd6c21140058e52 0x5c61a181708167) (w 0x1d43f887971b1d 0x2c22841c58156 0x1c7c17382e90c3e 0xc84171891a8017)) (q (w 0x2ec194420d8e52 0x246c002820d02e2 0x261a106c7290642 0x85e1578df10b02) (w 0x186c32d820117b1 0x1cac44d8ae1038e 0x2c5c067828104ee 0x1d8433c82170d5a))))) (q (q (q (q (w 0x136c221820d0e8e 0x95426a427d88aa 0x17fc2d581850a32 0x31c488385cf0d66) (w 0x54c6d283fb0032 0x291c06b80d1029e 0x1d1c3b2845504fa 0x27b200cc553041a)) (q (w 0x358c2be89eb1be2 0x333c06b910315be 0x6639487490032 0x42a059c0d70165) (w 0x1f94104414f882a 0x9f60e0851282a7 0x9f217ac3590c3d 0xd04032427d95ca))) (q (q (w 0x200c33082088643 0x4ae09583828653 0x82213ec27d0be5 0x4ec08f43378f82) (w 0x95c859433d814e 0x10e0c88042868f 0xd4e4018d7d0381 0x31421abc2d72171)) (q (w 0x16dc2ce435d86b6 0x1f43f8435f8942 0xee62ca89e88713 0x17c4206814b0315) (w 0x1c142a782f48317 0x17403288530b9a 0x62e0a484c90316 0xe2c0c58b53178d)))) (q (q (q (w 0x3a7c0b88b93143a 0x2edc3c88cc903aa 0x22844528ae115c6 0x23ac50d8c951136) (w 0xbcc50c82bd041e 0x62e00682e30676 0x1d2217ac00d1435 0x286c6f28bd90d36)) (q (w 0xe2c1d18a1d025a 0x286c0968a1c8787 0x369c6f28daf025b 0x4b21e4c1d50676) (w 0x2b8c44d873b19ba 0xf0c6d588b10792 0xcec10782f30806 0x27da096c18b03aa))) (q (q (w 0x52424684430aaa 0xb9c174861f0176 0x1a5c17d8da70606 0x2b840ea88eb0746) (w 0xcec395889b15c6 0x1d241c582de8787 0xe2c6d38fe285bf 0x161450687610e96)) (q (w 0x287457082df13ee 0xcec39583c31136 0x4b433c818b03aa 0x4b45718a98825b) (w 0xbd410782f30806 0x30b419389ae825b 0xd3467f418b9136 0x7041d2806485bf))))))) (q (q (q (q (q (q (w 0xcee37384e10e76 0x65419d829705bd 0x1e3c44d8ab7057a 0xa5e1a4872b1142) (w 0x16e447185891805 0x2f1c270889b156e 0xaf4203873716ee 0x22845db88a50f22)) (q (w 0xa5a16fc3490e56 0x300c03a87c9005a 0x132427082df11be 0x102c39b8b77178e) (w 0x221c20382bb1c0a 0x2edc44d8ab7057a 0x1cac45287911142 0x35cc03242978692))) (q (q (w 0x226c55b86bf0382 0xa6614c83490e56 0x8e01180270435 0xa6215dc69110f5) (w 0xaf43c7802307ca 0x1cac4508bb70576 0xe9c83d42998692 0x65407a8c0685bf)) (q (w 0x35a403a87c9110e 0x58415d878f0046 0xa645bb8737081a 0x1e444508bb705be) (w 0xd2415e872b114a 0x3f0462f4023852e 0x4c067810882c3 0x1241198ad90402)))) (q (q (q (w 0x1164068806c852f 0x5ca068c5530aae 0x1b3c38a41738302 0x342b98a088533) (w 0x28242f5820c869b 0x92c3e543c3801a 0x6c4074814102be 0x2ba45b28b4114ea)) (q (w 0x1d845bc8a05056a 0x292447183c31402 0x28e445287911132 0xb941c68ae305fa) (w 0x282c0068a09067e 0x57e4e1889b0006 0x28220d8c7ed0581 0x57c125c00d1746))) (q (q (w 0x32820afca0706da 0x34c07785050d72 0xa243f481210f8a 0x2e0c0d9815d014e) (w 0x28e440488e306e2 0x5040af84071c5e 0xb9444d8ae305fa 0x92c45287910812)) (q (w 0xe340068a09067e 0x341068a0881df 0x3be1ef80ee8243 0x186c246904500c5) (w 0x1c7c0da82ef113a 0x2b84135868b11c6 0x34504872b1136 0x57e4af81fc82bb))))) (q (q (q (q (w 0x72410783650045 0x6cc121402388ae 0x1f8c41584a70cd2 0x182c35d84cb00ca) (w 0x1a2c5d6884f18ca 0x257c176831a8367 0x92e46481e2836b 0xccc18d816d0926)) (q (w 0x41141cd815c8513 0x6d4144871f0c3a 0x1e546128b190e72 0x22b41d383a50366) (w 0x3c19984030d16 0x1e7455b8ae111c6 0x29244508bb71136 0x3450490091132))) (q (q (w 0x115c4778e4a801f 0xe2c1d281c902ba 0x187482289af0296 0x1c7c171889d0e76) (w 0xccc201868b11c6 0x402444d8ab715c2 0x8a0aec00d1412 0x138400740238806)) (q (w 0x2edc3458b77178e 0x3450490091142 0x1bac19d86ee8367 0x7f418d840507ca) (w 0x1f4c0118a850366 0x5746198ae100ea 0x22845db88991492 0xe2c199889d0296)))) (q (q (q (w 0x29044d7873b074a 0x402444d8ab70d16 0x8e471800d1412 0x37b2007c6bf001d) (w 0x2b84199895f05da 0x402444c8a491136 0x8a0aec00d1412 0x2f04199889d0992)) (q (w 0x22845db800f02ba 0x34504868b2012 0x3a72011c563001f 0xb2c036415d85ae) (w 0x12432480b3182a 0x15f44f241b3834e 0xad617b873a8513 0xcb44d742c18c3a))) (q (q (w 0x1452176c00d1412 0x10f2177c60908d6 0x260217ec3ef0382 0x38d47bc433b962e) (w 0x6f21cdc1a71a36 0xce419d43c39576 0xd344f9800d1412 0x16544f242ed85da)) (q (w 0x154c26986748677 0x28221e4c06b0546 0x30fa1e9c00d0e56 0x2cfc04343df834a) (w 0xf962c08980810f 0x10160068a09006e 0x2602208c69500e9 0x15f450444158b2a)))))) (q (q (q (q (q (w 0x101620289e5001a 0x1445a78087109d 0x2adc4718a05008a 0x1cac44d8ae116ba) (w 0x182c0068a0905da 0x1a2c3a58a0a810f 0x22845db86ef0cf2 0x345048a070e56)) (q (w 0x236450244238562 0x109628e8a071b22 0x1d2a218c3f71909 0xcdc056443d89b2) (w 0xfbc56490f70276 0x20245248beb02da 0x123c395889b1132 0xe2c5538523140e))) (q (q (w 0xb8c21889c31bfa 0x282420289af084a 0x3f4219bc3dd001a 0x364450244258eca) (w 0x10fe034874b148e 0xcde19b84251bf9 0x109656f81a50c0d 0x180c87b81a7126d)) (q (w 0x226452487530b9e 0xf7420289af0e56 0x2112228c00d1412 0x824074856b0536) (w 0x1b04171816d21ee 0x29243a887531592 0x281c1e9889b1132 0x10144d788e30eda)))) (q (q (q (w 0x11440068a0907ba 0x13b428b890a88a3 0x270c3a8843116a2 0x238c37283d30316) (w 0xcdc50583dd080a 0x1494144433788a2 0x28242288337140e 0x10144d7832d001a)) (q (w 0xcea19bc00d1412 0x11460068a090a3e 0x225421581a5015d 0xda2057c765154e) (w 0xcdc25e83b70846 0x34504832d0eca 0x28121b4c405135e 0xedc4e1867119d6))) (q (q (w 0x2bc21684d909a2 0x1d9419b81a706b6 0xda6372850306d2 0xda44c08451154d) (w 0x26bc19687650846 0x140c0068a09080a 0x2d4465044238dca 0x1d2c351842b940a)) (q (w 0x10f421781a500da 0x28243b285030dca 0x154c4f9443d801a 0x2a9c2c684d708a3) (w 0xda44c08423087a 0x34504832d066e 0xf4a1b4c405135e 0x37fc461442385da))))) (q (q (q (q (w 0x242a0f9c1f30026 0x1b9403481f309da 0x226c55b873b0716 0x62c4e18b5f0d16) (w 0x282c211833711c6 0x29320f9c40506d2 0x30f4036443d89b2 0x1cec1c581f3087a)) (q (w 0x226c55b83370d16 0x238c211818b1386 0x10ac20283691416 0x34504850305da) (w 0xb1c6da418b8dca 0x1d44625810300ea 0x282417688e30e9e 0x2aac0e04103801a))) (q (q (w 0x26bc471806503e7 0xb1e0068a09080a 0x1f43f88e211ad9 0x1b0416384c91556) (w 0x100c39c81030d7e 0x345048405135e 0x49a163cab715c2 0x25c00984ad096e)) (q (w 0xb1a04bc25704a2 0x22645db8a490d16 0x49e211889b1142 0x49a128c3ab1619) (w 0x226c55b82511c36 0x49e20289af0846 0x94609388d91415 0x2dc422183db08a1)))) (q (q (q (w 0x182c33d8df1091e 0xb1e502800d1412 0xe5c26f8273087d 0x32843a7838b072a) (w 0x2bc2608b51058e 0xcdc0068a0911c6 0x49c50587650dca 0x270c1728251140a)) (q (w 0xf92057c405135e 0x3450480af06b6 0x266479a872a815f 0x282420289af015e) (w 0x2be1288a05001a 0x28241a28c551301 0x62c20289af001a 0x2bc0938a0b0eca))) (q (q (w 0x2be0938a0b07b2 0x1db43a58d8515bd 0x62e2918224824f 0x62c56f87071841) (w 0x1c5a093c76d024e 0x148c3528603083e 0x49e3b68127154e 0x94638b841f0c0d)) (q (w 0x1db455385230d4a 0x1d2a163c0af140e 0x2bc503876d084a 0x1c1c2174369858e) (w 0xb1c1b4818b0bee 0x2bc50381270eda 0x1db41284127866e 0x26ba0c5c0af140e)))))))) (q (q (q (q (q (q (q (w 0x282c1768405039a 0xcec4c041cd824e 0x7344cc8619003e 0x281c19b800d1412) (w 0xe2c0c58679015e 0xc44d84228317 0x62c2918f091386 0x2bc5038405135e)) (q (w 0x28220c5c1271416 0x10144d7800d1976 0x11841ef8f94839b 0x31e2128c76d059e) (w 0x4c659806d095a 0x1db40d2819f187e 0xb1e0578a070a4a 0x280a19dc0970ce1))) (q (q (w 0x7de388864103ee 0x1ce438f85df00c5 0x19e45b0861d19e6 0x10bc158821503ee) (w 0x388441b8251058e 0x1e3c7f589c3140a 0x2b8455b8ae30006 0x7540e6889b1142)) (q (w 0x238c292801f1332 0xcdc20289af0bd6 0x49c50582ed0eda 0x7360c580af140e) (w 0x7547108d0f00c5 0x69421782d71332 0x19e461f873b0e72 0x2b843b685eb11c6)))) (q (q (q (w 0x226c55b818b106e 0x282c0e689e50846 0xcdc0578a07024e 0xe0a057c405135e) (w 0xe046088671012e 0xc4e1818b015e 0x282c19b84231136 0x25e20289af024e)) (q (w 0x25c043c0871409 0x282c2f581cd13ca 0xb8c6fb4097824e 0x280c3678086815f) (w 0x1cac4508a6d1766 0x25c35985eb05da 0x892043c00d1412 0x892093c76d1882))) (q (q (w 0x67c0438a0b1a36 0x1d2a0c5c0970dae 0x21c505876d081e 0x49c0c18400839b) (w 0xedc04b82ad039a 0x21c505876d0e96 0x73430c8414839b 0x346a0e6c00d1412)) (q (w 0x894291871b083e 0x21c505876d0e96 0x62c006847d0cb2 0x67c16d4087839a) (w 0x1db404b8e331c6e 0x25a043c08713ca 0x1bcc2fe85cf164e 0x21e04b876d010e))))) (q (q (q (q (w 0x386c39d83ab0205 0x226c4508ab7176e 0x345048b9b0e56 0x1acc20289af05da) (w 0x40e0438a07012e 0x22845db8ed70c05 0x21c50380970d66 0x19e40818a0b0eca)) (q (w 0xa341c482a68317 0x2dbc3758ba102de 0x28145d88b731b22 0x2b845db81a5148e) (w 0x100c44d88a10316 0x25c3598405135e 0x40c5058087140e 0x35444c0418b8cf2))) (q (q (w 0x1d940c583d3068a 0x26bc33c81031416 0x1d0c0068a09080a 0x1a2c081418b8eca) (w 0x21c503818b1416 0x40e29b8844810f 0x25c04385cf164d 0x28145fd8cb4810f)) (q (w 0x29d44c083cf162e 0x282c44d88991492 0xbac19980230e56 0x27544e180ef135e) (w 0x25e0068a09010e 0x3be38985f50e29 0x1d4a0c5c73f019d 0x25ac0de41cd984a)))) (q (q (q (w 0x173c04381cc837b 0x26bc1b1859a839b 0x16042b28981162e 0x21c50489d511c6) (w 0x21c6128753001a 0xe2c852910283ef 0x1e446c88409140a 0x61c39588a5184a)) (q (w 0x282c80385ff140e 0x275419981cd03ee 0x9460068a09010e 0x275419980190aad) (w 0xe2c0068a09010e 0x3c1c0919102851b 0x6140898beb1386 0x6f4029884a8247))) (q (q (w 0x256c10282030db6 0xa3420382b10246 0x147c28c81cd0bf6 0x22943c8889b1012) (w 0x2814311800f1416 0x3094199872b1b22 0x27541288525140e 0x48e0068a09010e)) (q (w 0x281409189f5012d 0x3c5058c251b22 0x9442928a070c46 0x26ba04bc08713aa) (w 0x2d945a389c3157e 0x309404b80e3016e 0x1cac50588991492 0x9442928a07001e)))))) (q (q (q (q (q (w 0x21c4ea83330c46 0x31aa04bc00d1412 0x61c3a485ff0cf2 0x3094666840b0716) (w 0x345048333039a 0x1e4404389d5057a 0x1cac45088a5176e 0xccc0e69007140e)) (q (w 0x34504808713aa 0x132c45483648247 0x2aa439d80630716 0x309457089f30bd6) (w 0x26bc44d8ab710aa 0x1cac3c688e30b36 0x21c4ea83331416 0xf8a0c2c00d1412))) (q (q (w 0x35c4205819501ee 0xdd415887cb1a22 0x1a54340871501a6 0x2b2435981850cf2) (w 0x2f943a88855205e 0x1e3c5248791184a 0x22644528525156e 0x1cac503889b1142)) (q (w 0x26640918a0b0046 0x188c2f588e3012e 0x21c4ea833313e6 0x282a011c00d1412) (w 0x27cc0e6900703ee 0x26bc4448980812f 0x281452390a903d6 0x3c50583dd1b22)))) (q (q (q (w 0x1cac44c8a490c46 0x21c4ea8333140e 0x305207bc00d1412 0x230c78383ff02ea) (w 0xfec6c88a050e92 0x3c50583dd039a 0x3dc04389d50c46 0x27cc0118097140e)) (q (w 0x3c0918a0a8047 0x19043248a071332 0x188c04389d50046 0x8e4b580d0801f) (w 0x25e0438c2515b9 0xe4c4e1814d18f5 0x6f42ff81870812 0x401c505852513aa))) (q (q (w 0x28143598087039a 0xf45a28751135e 0x108c452878d0f22 0x281c8038a0b184a) (w 0x3c5018333012e 0x27540068a0911c6 0x3e4f981cd010e 0x35c2aa873f08b5)) (q (w 0x3c144408780d2 0x4841a6800d1412 0x25e2f68738801f 0x8b2068c3f31ca1) (w 0x3647f040f785d2 0x48e2f68c9a8243 0x40a0a6c4cd082d 0x13fa081c2a905d2))))) (q (q (q (q (w 0x37940b882fb028e 0xcfc6fc417583aa 0x736606817a830b 0x4ca0c5c18b0aad) (w 0x2732099c4a50942 0x12042b641f787a2 0x9466218d44840b 0x90a144c0e90535)) (q (w 0x70c597415382a6 0x90e1758dca8387 0x21fa146c58112f5 0xcec33942a982ca) (w 0xb1e28f8496855b 0x199c4cf8de51369 0x2f64395889b0f3a 0xbb6006893e85b7))) (q (q (w 0x333a19bc00d218d 0xcc44ef433b801a 0x2692198c00d1e2a 0x3451489cf1606) (w 0x26ec2da89b0867f 0xd8e0068a2a869b 0x136119835b0099 0x262a119c00d0e4d)) (q (w 0x344dc4369801a 0xe2600689fc8703 0x28a21cac00d13dd 0x343b743cf801a) (w 0xf4e0068a2487a3 0x28821b3c00d06cd 0x343bb43d9801a 0xf7e00689de87b7)))) (q (q (q (w 0x284a1f1c00d11ed 0x344d143e5801a 0xffe006877087f7 0x32da1b5c00d06d5) (w 0x3448f4401801a 0x103e0068f60880b 0x3e5a20ac00d1e9d 0x341b2441f801a)) (q (w 0x108e006901686cb 0x3ec2212c00d1fbd 0x34615442b801a 0x10fe0068ff4887b) (w 0x2f42228c00d1f8d 0x345dc446d801a 0x11de0068c8088df 0x113223cc00d0d11))) (q (q (w 0x3466b444d801a 0x121e0068d0a8903 0x56a244c00d1a25 0x3463e415b801a) (w 0xd2e006834a891b 0x314a138c00d04e1 0x340924491801a 0x124e0068f70824b)) (q (w 0x28b200bc00d002d 0x3402a4497801a 0x36006822280ab 0xbd2111cc9307f5) (w 0x3d7c1c444a1a0e6 0x129e7b28394894b 0xf7a255cfc5079d 0x2c841f144ad9b06))))))) (q (q (q (q (q (q (w 0x5e63208178896b 0x2b6222bc02708ad 0x192402044b78c92 0x26e266809a8083) (w 0xf3a1afc52d06bd 0x1d842a54285850a 0x12fe0348542897b 0x2207fc76d01fd)) (q (w 0x383422340098b72 0x1be20e806e888f 0x13da057c32d015d 0x12cc00740018002) (w 0x12ce25d800e883b 0x3a25cc4b9001d 0x179400744bb8bc6 0x12be257800e89a3))) (q (q (w 0x3a097c12f001d 0x38400741298252 0x13562d5800e81c3 0x3a26bc5a7001d) (w 0x39cc156400f8b5e 0x13760358946855b 0xb12000c2e70001 0x42436b42a7854e)) (q (w 0xa040ed8715019e 0x149469582d3052e 0x76e01984730092 0x3cc16681e9096d) (w 0x18542ff81811d26 0x11640ed806d0346 0xcc0248b17093a 0x1604292897b03b7)))) (q (q (q (w 0x7a61ef84ad041a 0xd6c21981570215 0xccc19783fa8217 0xb162ca8976852f) (w 0xcbe2c0904712ed 0x10ce52e8619002d 0xf4a239cc1f13f5 0x82225bc3d90cf6)) (q (w 0xdc41bb83910236 0x137e23b875286ef 0x424c26a44e78926 0x3a275ccef17ae) (w 0x154a276c4d71f3a 0x13ae2ab84ed09d6 0x12dc23c8b2d09cd 0xe1c6b581c289df))) (q (q (w 0xe1e24f84d68387 0x54a05cc0e10171 0x8ec70541538522 0xb5c0268b2a8523) (w 0x11e457c84b6809b 0xda223cc4ef0cf2 0x15c41ca432b8656 0x13be1f981c0896f)) (q (w 0x180a278c12f0705 0xcea27ac51d0976 0x67c36b44f798aa 0x126c27e8a32833f) (w 0x13ee07084d489f3 0x88e17983430445 0x106a1a1c129001d 0x10cc7f78033043e))))) (q (q (q (q (w 0x10ce52e8017092e 0x1fa27ec7650c0d 0x124100847100e2 0x15cc2524071834e) (w 0x146c5c680fc89ff 0x23e32782d7011e 0xaac07e86d50081 0xaae20d864f05ae)) (q (w 0x3cea282c58f094d 0x144e2a981a70eca 0x129a28bc6b30ce1 0x120c5e0451b8afa) (w 0x14be2c484a48a53 0x49a2a1c5830949 0x148c8018f2d1caa 0x2a9c1e583b715be))) (q (q (w 0x2eac18041278eda 0x12e425d84d68a8f 0x153e25c86708a97 0xfb42148f0903ed) (w 0xf2c1ae442987ba 0xf2e2f5841486bb 0x156616882832171 0x13f425f84d900d9)) (q (w 0x1d942ac84bf8eca 0x12cc0074567834e 0x4a46d281590196 0x129446c8d228197) (w 0xcb424b8a470166 0x2dca0acc51b002e 0x26619685eb0132 0x156435684d909f9)))) (q (q (q (w 0x26c40d384d98eca 0x125c0ac80550132 0x266196801716b2 0x1bc28f911b0d61) (w 0x60432486010bfe 0x69c605807f223e 0x38f410681598092 0xc94196851b0132)) (q (w 0xb0204cc497002e 0x1272160cae1156e 0x1bbc358850309b6 0x14c11c82b105a2) (w 0x1acc0fb83dd190e 0x220c3a78b1f15da 0xf4c33c83250582 0x1aa41e780490702))) (q (q (w 0x20a421c856c80a7 0x2bb404081e3062a 0x1c7441f85611862 0xbdc4138bec8873) (w 0x2d5c0518c3900ba 0x2b8455b88370e76 0xf8c33c80530872 0xf3c2b1847d0702)) (q (w 0x44c058405387a6 0x192424980528163 0xd8a029c3e508a2 0x2640298a470166) (w 0x138a029c497002e 0x199c67c8d77039e 0x2dcc522861d16de 0x220c42d88750dd6)))))) (q (q (q (q (q (w 0x21145bf87ad1b3e 0x2bc417a443985c6 0x216c32481ed1512 0xa046328239045e) (w 0x154c036844305a2 0x19e4295838915b6 0x2fa424484390092 0xc9402980550076)) (q (w 0xe0433c8017092e 0x1aa2029c09907a6 0x1142117c1a709b2 0x14c11788d902b2) (w 0x5c04c8497064a 0x2f94260810480a7 0x1afc306849f1216 0x376465f86b30d82))) (q (q (w 0x19741e783d30e9e 0x34e2082c5d90a66 0x19423f83a903ae 0x20418a81c10ada) (w 0x20f407c8be50ac2 0x1bba040c5d90a66 0x14a436084210906 0x20dc39d82f70c42)) (q (w 0x20442d88ab1102 0xf8c08285bd0b7e 0x2061e782e307a6 0x1fbc0acc6c1057d) (w 0x18c03a8b6916c6 0xeac3108d0f0896 0x20dc39c873b05ee 0xb4642d88ab1102)))) (q (q (q (w 0x22c43fb83a90a8d 0x108633c83cf0e72 0x7041a580bf00c9 0x1874180860f07c6) (w 0x1cec458885f0fee 0x7041f180650756 0x10842bb85ca817f 0x112c22280bf00ae)) (q (w 0x19e42218481089a 0x70442683cf072a 0x220c28586ee817f 0xeac57082a700ea) (w 0x2fc69c86210752 0xf3c1ca83e30cf2 0x15840e087ed0412 0x1d3410240bf87a6))) (q (q (w 0x1c7414d80e90646 0x14d429b834a840b 0x2edc37782050f5e 0xa9c45888b317e6) (w 0x73c0eb873b03fa 0x1fb43ea80bf05ee 0x394c0e081e30412 0x292441e8be50ac2)) (q (w 0x1aa42b1808105a2 0xf4c1f18679079e 0xf9205fc39505c6 0xf4c00b850f0ace) (w 0x125c04c8053072a 0x68425f8414840b 0xb462448a470d46 0x187437781d7054d))))) (q (q (q (q (w 0x10863d68a63176e 0x99c02b90e90601 0x1fec44186ef054e 0x73c30e886315c2) (w 0x14ac29a85370482 0x1fb410282d10842 0x19e40e082090f6e 0xb8c1e983e301ea)) (q (w 0x83c1c08053017e 0x125c04c8403002e 0xf4c729856117ca 0x3a41a540538132) (w 0x9541bd409981d6 0xad431040bf8026 0xe02075cae1156e 0x8e2102ca5d0656))) (q (q (w 0x1243278cfb0502 0x125c16b84150473 0x8140298325002e 0x2b7c3b1835c84ab) (w 0x29ac03642b585ae 0x1db40d385591a36 0x8e4221848104aa 0x814029849705ae)) (q (w 0x87212ac325002e 0x3bda10ec1a71a36 0x42c541823101e6 0x1b40c1851d0e02) (w 0x69c68d87030c0e 0x3a743b685590c32 0x814029832505ae 0x1d3a079c497002e)))) (q (q (q (w 0x217c4598163012e 0x19e402a8c6514c6 0x9541e7838107c6 0x14c15a80f307ca) (w 0x25e24b8017040a 0x173c2e890c109ad 0x68406b84290ea6 0x8e404b869d187e)) (q (w 0x3cc1f2832505ae 0x125c00b820500a6 0xb5c11c83950a86 0x5c1028053064a) (w 0x25e07983e5092e 0xc9416b82390a09 0x5c24b820500a6 0x87429740f3812e))) (q (q (w 0x3cc4d8876d0ab2 0x8e404b84a7065a 0x125c192805305ae 0x1512029c205002e) (w 0x83c24b80050eca 0x89204bc017040a 0x1d94079c5531e76 0x129c2c789b1034e)) (q (w 0x14c1028497012e 0xaac0394097865a 0x5c107800480e7 0x42c219851a8217) (w 0x58e60785fe8217 0x2fc403f850302e5 0x129c0248c0b0d16 0x125c19281a70afa))))))))) (q (q (q (q (q (q (q (q (w 0x5c19689bb040a 0x42c5ac84ff012e 0x5ce00b820f000a 0x5c69386490a35) (w 0x1b210ec173065a 0x3a7468d904b21ba 0xb5c3598325034e 0x8743218ee5092e)) (q (w 0x8140b98017065a 0x129c2c789b109fe 0xcb400b821d0c9e 0x1514037911a843b) (w 0x6040bf8c1500da 0x2cc112cc0b00fe 0x3b84693851b0092 0x81424b8325034e))) (q (q (w 0x13fc00b832d00a6 0x83410e81730d66 0x87620e806c82e7 0x38f2118c67104a6) (w 0x13fc196810b012e 0x83c2f58004812f 0x7b40d94005802e 0x1fc07181810646)) (q (w 0x15f425380491816 0x5c1f68097064a 0x26c424b81a705d6 0x2004102832d000a) (w 0x1354893867281c7 0x173c07180f91016 0x1d445d786b31a4a 0xbac19683ed00a6)))) (q (q (q (w 0x23404740e38216 0x38c27f408d8082 0x38e0249120811f 0x3b4c24c845509fd) (w 0x24411a820100e2 0x38c03f80b7070a 0x144d881a71816 0x125c19280490c92)) (q (w 0x25c0b9838b040a 0xcb404789a7002e 0x1c610e8670800b 0x153a002c0050a35) (w 0x15dc1ca408f8db2 0x30c4115874e8123 0x1b0411540979ca6 0x4c784812a8217))) (q (q (w 0x12e4259841d0862 0x5ce4618e730ce2 0x246002809107c9 0x141e7878b07a5) (w 0x110c5d584808367 0xea4132853b0602 0x1bac3f882bf00ae 0x1fdc5db807d0382)) (q (w 0x22cc1f983f510be 0x1a2c39c87511162 0x100c0d985070a16 0xf8c00b820f092e) (w 0xe541e9838105c6 0x58a0d9c005079e 0x1e9411641638a06 0x18c0458599062a))))) (q (q (q (q (w 0x1c74307874f0ea2 0xb0468781910896 0x220c5db885f01d6 0xbdc1d483ab110a) (w 0x58c5f886e905f2 0xe0417183e30d16 0x141e7839507a6 0x125c04881a70bd6)) (q (w 0x197a048c1b3040a 0x2040b981f707da 0x83c20186730476 0xf3c1e9868b072a) (w 0x1acc01d86bd05ea 0x14c00b84970122 0x20600283d30702 0x2fa048c4b90861))) (q (q (w 0x3bc400784d702fa 0x1d0a05fc08f083a 0xf9424b80530eca 0x20600280810796) (w 0x3a5c62a851f154d 0x14c3a140eb8eca 0x3ac207848c82c7 0x125c102808100a6)) (q (w 0x14ac5ca417d800a 0x107424a805508c6 0x129426b8ea309a6 0x5f42e785d115b6) (w 0xf4c1c082e305ea 0x20407583e50092 0x1400b820500a6 0x2dcc02a417d892e)))) (q (q (q (w 0xf4c03791030367 0x19240b180690092 0x125c02980eb0926 0x14040801702fa) (w 0x14c24b8f87040a 0x1354087801282c7 0x1232087c5b5011e 0x4143a786b302e6)) (q (w 0x192423d8177021e 0xc941f284510d16 0xe041718053092e 0x81400b80810092) (w 0x140b183cf07a6 0x7dc0828172821f 0x1acc35e82f5175e 0xb8c02984970e9e))) (q (q (w 0x140b183d30702 0x58c1e783d30d16 0x32c0fb4177800a 0x2cc25285b9175e) (w 0x1924037911b00da 0x44942ff851f08a2 0x1fc0bf818102ee 0xc9408781a71816)) (q (w 0x5c0408049092e 0x140b183cf040a 0x302c05b84d4821f 0x5c24b84930bb2) (w 0x173c0028081040a 0x1bc278410f821e 0x38c300843d00fe 0xf942e788b1034e)))))) (q (q (q (q (q (w 0x206475781b30f5e 0xb8c24b83250a56 0xf3c1e980490702 0x43c244847900aa) (w 0x2040b184510c92 0x1be0028205002e 0x192402481a70449 0x2da41f2407f8166)) (q (w 0x1144037838900fe 0x125c192810f0076 0x58c0408205002e 0x30c4104406f800a) (w 0x12cc338408180ea 0x57468d8f08821f 0x2020b1c415034e 0x97c61c80a31d02))) (q (q (w 0x3f467d83e5050e 0x58c024864f0432 0x1bc16b83e3064a 0x125c00b820500a6) (w 0x1ebc4588aaf03ee 0x141c082e30a66 0x3fc21840818c46 0x190c04684150c32)) (q (w 0x1bc16b808105ea 0x125c00b820500a6 0x2060028aaf03ee 0xde42188e630911) (w 0x125c192815d0c32 0x140298205002e 0xe41ec40ff80de 0x3f417a81ff0c22)))) (q (q (q (w 0x1054046864f0836 0x2abc0fb808101fe 0xb5c0028053040a 0x20600b849700de) (w 0x69c0ae81270c31 0xf3c3b18073082a 0x14c10283250102 0x5c24b806f000a)) (q (w 0x3cf427a843080e7 0x41fc3ac40818eda 0x18641ee876d0d66 0x1bc00b8205034e) (w 0x418406740ff892e 0x18041c484d10aaa 0x34087845b0ae2 0x3fc5f182f51766))) (q (q (w 0x14c10c83950eda 0x7dc00188672006 0xf3c1c080811e12 0x69c0398619024e) (w 0xc9400b820502ba 0x1ce002849700de 0x7fc01c8b4d00a9 0x193c20d80fd05ea)) (q (w 0x1cc1f28415011a 0x14c002806f05ae 0x1624b8017040a 0x4a40878c7b01c1) (w 0x10c42788012802f 0xe61d8808f1186 0x2142029c4b909ad 0x33dc26b405581a6))))) (q (q (q (q (w 0x3c53d838480df 0x20622a844080e7 0x154c269812516e5 0x33e59683d30a26) (w 0x440c1db8b1f03ed 0x1a603480cf07b2 0x1202067c1a71a35 0x18446cf84430aa6)) (q (w 0x7da07ec65d08f2 0x134c2a940ff9d8e 0x4962ab8d53001e 0x49e0068bb305e9) (w 0x58e14b8c6707bd 0x1b20bbcb170661 0x2b7c1ed417d8786 0x15ec58b83688303))) (q (q (w 0xf4a0d9ce5d07ca 0xf7c1f381b31b22 0x15ec1b441b387b2 0xc2c0ee836a83ff) (w 0x38fc88180db061e 0x2c5c0d9842b037a 0x1e746028e4c8367 0xe1a102c88307ba)) (q (w 0x1dc44d421d8b9e 0x8962ec845c80ef 0x272a115c8af1395 0x3e464d90331032) (w 0x20644ee42358bb2 0x124211ac23513b6 0xc3c0ef830f03c2 0x99639085a084ab)))) (q (q (q (w 0x6ce0d981770031 0x6063a381810e91 0xaae0078cef09a9 0x272a0d9c1b30aad) (w 0x2b6c19d42b587c2 0x6ce58b81b3079a 0x3c1a0a9c15314fd 0x354c1554125824a)) (q (w 0x6cc11285530aae 0x31c40928d6a8557 0x12e42e784d10026 0x155c6a9800f09aa) (w 0x8a092c2ab0366 0x19e8818da500ce 0x55c1df8e870045 0x55e2ab8d5300ce))) (q (q (w 0xcec0ab86f901f1 0x4960d981250556 0x1d8429290a71b45 0x135a092c33b024a) (w 0x8942a98be100c2 0x55e75280f880c3 0x3c1c0c582590791 0x1ba043c0872206)) (q (w 0x1be463885cf01f2 0x1860308125010e 0x123a043cd9107b1 0x12f4030418b8716) (w 0x349455c89a880c3 0x2b6c78380188557 0x6cc03080050aae 0x6411a84ea8033))))))) (q (q (q (q (q (q (w 0x1e5409c83728033 0x3c1c2048ac31d62 0x2ec06b91030716 0x1e44703855715b6) (w 0x1cac44d88a51012 0x17ac4d489b71d4a 0x6407a81b3000a 0x3d4209cc12500c2)) (q (w 0x440a0f5cadb03d6 0x155c05d80d70316 0x6409c81eb1d62 0x18409281b3000a) (w 0xf4c23b80868033 0x1bc200cc019010f 0x440c03c82751aea 0x4942ab81eb01ae))) (q (q (w 0x2be200cc01900c2 0x149430381a315be 0x49403080190ec2 0x156c5f0800e8033) (w 0x49616289aa80c3 0x3a3209cc5d91a3d 0x3c00bc017025e 0x6420a418b883a)) (q (w 0x3c1c06b81808347 0x8320c0cadb0aae 0x1e4c08141b38032 0x68c0c0840483d7) (w 0x12cc04041818032 0x642498c9a8103 0x6cc1ef818103ee 0x60605d81708033)))) (q (q (q (w 0x22a0d1c46315a9 0xb6408c87e714a2 0xb9c07b411985ca 0x434406f8db081ef) (w 0x2e840b781528367 0x54e5b98d910d6e 0x54a01ac03503c5 0x75c0e7879d176e)) (q (w 0x1cac5b8889b1142 0x307c4d6860b092e 0x8d62e784d682a7 0x4aa13ac2a90d99) (w 0x4a46d2412b84b2 0x12cc783806d09f6 0xdca154c4d7083a 0x45e1c8838f022e))) (q (q (w 0x3022038ca4700e1 0x4bc26a42bf8032 0x1b6c36c82c18026 0xb1428082a8858b) (w 0xbde268801285a3 0x1b6c162c6d9058a 0xf040948d6a85f3 0x12ec28080710026)) (q (w 0xb4616882f909a2 0x2643ea8dbb1da9 0x2924409879503c6 0xbe6306860f03ee) (w 0xc0615f8019066d 0x2ae218ac0191b0d 0x114c163432382d6 0xa0406686df08e2))))) (q (q (q (q (w 0x1241848ec90386 0xb1e32483551fc2 0x89407084db0881 0x70c0ee806d16b6) (w 0xb1c0d9818904aa 0x6265f483bd0032 0x15cc0b58a9d132d 0xc0400c83150312)) (q (w 0x21c00c84ad0cf2 0x15cc19140879cea 0x6ca0b5c019095a 0xa0426e830906aa) (w 0x2f7c11a4189877a 0x2fa40c48b5b204e 0x3644102909a8313 0xfec0c48e748367))) (q (q (w 0xf4c01d82f50366 0x5ac1ef847907b2 0x27e2043c019010e 0x54e6c3857302a6) (w 0xe24295843907a5 0xf6401d84890702 0x11e20a9c36d02a6 0x640a984730ae6)) (q (w 0x2ed40fb4087810e 0x21c0b583df0076 0x203c25d8012810f 0x1a8c09482a91ad6) (w 0x37741de8e752206 0x37741684153810e 0x1af42b9801913ee 0x7aa0b5c315010e)))) (q (q (q (w 0x1d3c3ca81898ad2 0xb4464f89f70c52 0x22845368bdf11d2 0x26b424b872b1136) (w 0x21c00c88df02a6 0x12b42b9816b062a 0x11dc07c41538032 0x1af417a82d102d7)) (q (w 0x6ce0a983d3010e 0x54c0f5cab907bd 0xa2442241538366 0x2924175881516ca) (w 0x12d4395889b1132 0x42c00c89c10666 0x1ac84f41b39026 0x6ca038ca4700e2))) (q (q (w 0x54c00c8d870ae6 0x3ef20d9c019095a 0x54c0d980190ae6 0x9c417c8b7e8367) (w 0x18845a081d8840b 0x164227868d032a 0xa6c404811700b6 0x330412187ff0c1e)) (q (w 0x216c40b85750aca 0x14ac1f185eb040a 0x1f1c3e781f707c2 0x183404c411784e2) (w 0x29241788b7f1952 0x102a102c27103ee 0x4dc10288171a3a 0x83c15e841f00e2)))))) (q (q (q (q (q (w 0xe2429585eb022e 0x42c64d86b30032 0x1f1c0fb83e101f2 0x1afc1ef88130382) (w 0x45e04383d30d82 0x1c41989101052d 0x3e408b846d0702 0xf7c0fb83e10602)) (q (w 0x6cc0a980870d66 0x6cc1ef81f7176a 0x39ac204407182a6 0x134426a40878816) (w 0x3c0c0384117825e 0x2b7c0aa860682a7 0x14943b087470e86 0x6a60d484d482ab))) (q (q (w 0x1c20d9c60b13f1 0xdd20aac2bf02aa 0x46c19042059bee 0x198c00e85a30b76) (w 0x1b143638377047a 0xf8c2ec80ff06be 0x76295827103ee 0x2b411f88c90f85)) (q (w 0x23c45c183710022 0xe345a38e7d1a06 0x7472e8381000a 0x1ffc3f9880d0f9a) (w 0x21145bf87230f66 0x54c13881f70a56 0xe241ef80710c46 0x12241ec84770032)))) (q (q (q (w 0x235c07e401182aa 0x9c43b0852b01fe 0x4417a800d02a6 0xf6400c838900e2) (w 0x46038909d02aa 0x211200ec8bd1381 0x28e2038cae3194e 0x2b6172838d1526)) (q (w 0x46008801906c5 0x940138093119d 0x74c30e40198052 0x6fa013c60b0d0a) (w 0x168a014c1f9048e 0x13b454840fd823e 0x1d1c1418b5b154e 0x1d9461388d90e86))) (q (q (w 0x6bc008411b8022 0x55646c801082a7 0x6be5b9821d19f1 0xa7a0dfc5d920a1) (w 0x6fa0fcc0110eca 0x443b2811b184e 0x14642188cd2837f 0x3a5c0dd8c550d5a)) (q (w 0x441db81a70eca 0x6ec0f386008377 0x6fc6048425034e 0x4446c80110eca) (w 0x69c11780f28377 0x85a079c0110eca 0x236411741bf9ac6 0x186a075c01101d6))))) (q (q (q (q (w 0x14dc12041e78536 0x6ee0dd820c842f 0x29fa029c0530581 0x364435b83dd0522) (w 0x25fc1a289ac843b 0x8be218842e844b 0x3fa11acb2d0021 0x3fe08d85d9184e)) (q (w 0x1d940aa803b084a 0x407211ec1bb0022 0x3cc11fc3890902 0xb8c0aa84790912) (w 0x8f40dd81f90702 0x1054079c23d01d6 0x7e6079836282ab 0x2304165863b0935))) (q (q (w 0x1a40598a4700da 0x7e4202835b0092 0x6ec07983e50022 0xf4a034c1550c92) (w 0xf641f280b396d6 0x1a60dd80f300d2 0x2e3a075c0eb0849 0xf4c00888d90926)) (q (w 0x3ce0dd806905ea 0xe2475a80eb0729 0x1a417a83d90d6a 0x6ec079847907a6) (w 0x1d9407f40eb86c6 0x6ec1e986b50022 0x3fc5b583e481ff 0xbd407983d901d6)))) (q (q (q (w 0x8d40dd83d300d2 0xf6411a80b280d3 0x1d22059c20d07ca 0x53a075c011076e) (w 0x35c0d08c11016e 0x101420a802300ce 0xedc0758a470d46 0x2cc04a8ca3083e)) (q (w 0x8341b180690022 0x187486b821c80cf 0xf1c7bc81fe812b 0xf941b1801100ce) (w 0x2f541fd4067841a 0x11e429580690167 0xe241c084890376 0x19c46c82350376))) (q (q (w 0x2cb40dd40b78022 0x216408d40d78022 0x7dc172823507a6 0x35c1fd83810802) (w 0x1d9403480b7184e 0x19c0a9801100ce 0x361427a82f68023 0x24ac167806d034a)) (q (w 0x19042928bf9124e 0x8ba033c76d0d9e 0x12cc27d4069876a 0x157c3a940b789ae) (w 0x10425683e707fa 0x37944cb804902f2 0x27fc46f81b3008a 0x712020c0111812)))))))) (q (q (q (q (q (q (w 0x20dc71089bf0b36 0x2b8455b8ae30f1e 0x32ec44d88a10f1a 0x237c37289971202) (w 0x4423e89ff135a 0xf545fb845e81af 0x124019849d08e2 0x10436780d701d7)) (q (w 0x3d460486410a4a 0x15cc4d68005084a 0xff482383de8083 0x441e783e30912) (w 0x12b423b850881af 0xf3c1f183fb208e 0x441c48571072a 0x149406b86cf01d6))) (q (q (w 0x14ac2b883950c82 0x1041c48381084a 0x3a340cb855c8083 0x7c33c8c3f0d66) (w 0x35e3b6821905ae 0x12aa075c5490c35 0x87c30c40f38022 0x88c7f780330836)) (q (w 0x30fc00b40ff892e 0x524247411b8252 0x8920a7c3ab1732 0x3b0207fc9ad01fe) (w 0x145416e820b086e 0x17640dc80f900ca 0x20dc70f80031082 0x54e3c98953156e)))) (q (q (q (w 0x1cac44d82e31089 0x1604000842682ab 0x1c840a78065032f 0x2b8c70f883702aa) (w 0x237c395889b156e 0x3fc4fb801113fe 0x15cc4d68041193e 0x75c58e40ff9812)) (q (w 0x31c11341558752 0x632063c3ab0b92 0xd6c11c418d8b8e 0xb8c1c041a185ae) (w 0x6ee82384248367 0x2dfa0d9c0ff0365 0x2a5c551885b0a82 0x8620e2c60903aa))) (q (q (w 0x145c31441f98342 0x1c422f886709b6 0x11bc1ea843b05da 0xcc0fc849d08c6) (w 0x7141fd864f0092 0xe241c083cf084a 0x10407f82f50c12 0x1c600881b30a4a)) (q (w 0xfec00f81a30335 0x2ce417f83df03aa 0x2dfc43388ab0fe6 0x14fc2a68549108a) (w 0xe041e780710886 0x10417a86090712 0x440d9852501fe 0x1407f8389096e))))) (q (q (q (q (w 0x1c636781728083 0x232020c04106c5 0x17742d1408d8342 0x3fe0b884a9014e) (w 0xd6478782091056 0x19438e871f0c1a 0x379414a825d00ea 0x191c4cb89011c42)) (q (w 0x20dc39d89c10756 0x210400184650f1e 0x226c4508ae1156e 0x237c2f5889d0e56) (w 0x26b456689d30d16 0x27ec002801113fe 0x66e1b185730082 0x278c608801b007d))) (q (q (w 0xe540718c470196 0x10942b881a706b6 0x33cc24483fb0712 0xe2c1718549108a) (w 0x1cec04f81f707be 0xc18c8a430e72 0xe241c08ae1156e 0xf3c02083d30d16)) (q (w 0x2f0200dc0110336 0xfe104810b15ca 0x32e41b8c1900e9 0x38e1d481d71b55) (w 0xb8c0b68e53007d 0xf8c72c80cb0343 0x1542065c011079e 0x171c22785310182)))) (q (q (q (w 0x31c01f8075088e 0x38c171816d1ca6 0x32c458885f1076 0x1a2c1c4838107c6) (w 0x66c1e7804107a6 0x4400d88830ffe 0x1c4200dc363000a 0x4a020c5250c82)) (q (w 0x1b5c0bc8bf9059e 0x190482390490096 0x4114135825c8183 0x1fd2063c14b0c3a) (w 0x1884377821b090a 0x226c570826b0572 0x1cac450878f176e 0x1e5440181c08197))) (q (q (w 0x16f406583d700ca 0x52c7878327035a 0x1cac44d8ab70e76 0x3b7a065c89d0d16) (w 0x26dc0cdc34d0182 0x10476f41a38022 0x26dc36786790eda 0x19842c7827c835b)) (q (w 0x174461881430367 0x6b468089b1060e 0x11434a81a31732 0x228c42b88cf1376) (w 0x68e00884030e56 0x26ec0d1819b1735 0x66e0ab8011136e 0x3ac41f6816d0409)))))) (q (q (q (w 0x1a043678173134e 0x26ec3118679008a 0x68e00889b71492 0x152c00981a508c1) (w 0x269c0b984f1187e 0x1b3c1ba83dd07da 0x34a4305816d1bee 0x17ac3b680c70e3e)) (q (w 0x233c311801b0a7a 0x26dc44c8a4915c2 0x2adc39d838b1736 0x444dd872b1136) (w 0xd0c3368384835b 0xf740b98c3f0252 0xa544da83750d9e 0x30c41eb826b004e))) (q (w 0x34044d889a70b86 0x1cec1c5814b035a 0x188c20181a31736 0x2adc57088cf1376) (w 0x2264450878f1136 0x66c4db898f0e56 0x278022 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,229256563482677),(2,1474617),(3,122417759324477208761040900),(4,7018530801072249300242270936801299),(5,7220745815798841815902688892977156),(6,128658296471663),(7,13557252186),(8,253),(9,13825851550),(10,1067465274222354605),(11,8892393622245230207066),(12,1603450804214628357),(13,1736884),(14,954865381691523137),(15,8892402623947866644649),(16,4612172442925231702064),(17,117111478648994),(19,571986635462226630661881921588),(20,567640503917158808429166993360460852789283),(21,37783101119885884734767145),(22,270367),(23,940872212884411088938564042756),(24,1076465876675813546),(25,8892344063958369771673),(26,2877989341114730266628),(27,905329640121507961),(28,71335294367415394142429274),(29,131957099790447),(30,126941823290525783932968964),(31,14463904747178221223966),(32,77380144857966264375320777),(33,487343502165877638322999022790844751265796),(34,15704498285),(35,145140366901257),(37,11275534473),(38,596757225156387529087012618404),(39,13423149193),(40,208922913775708),(41,1058467970773532762),(42,1571798054347177988),(46,1842014031989407748),(47,71637525696214962529476771),(48,959376682128670810),(49,237712598388891330330898038788),(50,1747438439814627332),(51,72846451641951273736478810),(52,77378853383192179748634781),(54,13691617436),(55,122060086509658),(56,72846488553457117663027290),(57,71635865421694332984049754),(58,1769956437951479812),(59,207272236908642),(60,117111478648988),(61,13503521126143666995231),(62,222656339492894),(63,4685793755843930643948049679065241),(64,8671010163268890681434),(65,9445746397714125643928),(66,959373385405841557),(67,6491123774564741352063424522420256),(68,959335444469161988),(69,1783467236833591300),(70,72846303932873101643423897),(71,1062978720179544154),(72,8670884051483536875610),(73,107605761446326966176481300),(74,477901379124454090846539366436),(75,215511863140446),(76,4427569894748198289431),(77,14499703851817747701829),(78,918837140468916378),(79,1711436585126027349),(80,4612194976868434878468),(81,208915598680141),(82,13020446739),(85,1823999633479925764),(86,52178446554564710057097500932836859950),(87,170432422912047),(88,126036235554810600135753747),(89,6198646500101899042869),(90,106663500800149),(91,1058467970773434458),(92,7158178962800133701722),(95,71335294367421991145013338),(96,8892371098750475051176),(98,23576488659887275137712132),(99,7220805243570705087369415689216004),(100,10182981046451145187346),(101,2535600816101477954887779837353988),(102,873797844385079445),(103,1085491219013312665),(104,843823),(105,1805985234970443780),(107,933479636072791643755235319933),(110,23576857594774246886965252),(111,116558635663509),(112,873801142919979098),(113,15532721519394250203181),(114,1396146674166128665),(117,1603340847549227093),(118,905329640121639065),(119,72846562344937564032196784),(120,10604445847),(121,1736828),(123,1787965339506991108),(124,745534),(126,57494830689966074747796259325390061586),(127,258938082877053442994616107238984814720650930626486291),(128,869297544567791779),(129,8458019849992141612055585842511876),(130,623994324019518742278217359410),(132,68009235419694051460546696),(133,215511863255070),(134,419248481291501686211864167754744488820740),(135,1071986469458436186),(136,8518921546956674294852568847122436),(138,980472087971674499862600310788),(139,123707608784986),(140,427412266969547655196163672719884716097540),(141,1085496715363180634),(142,6936791018366443921556),(144,959370086871015577),(145,53332555604027),(146,900818891722137652),(147,1612417324895109193),(148,102814874558554),(149,71031550094847359164178591),(150,8485961692200038735913),(151,102815008776282),(152,1157557611157397679),(153,264946674236677399775751061508),(154,869297544567791780),(156,864793395116859444),(162,53175285961242823747539360430483111965),(166,307042983687591145357162283012),(167,4612230984772182491165),(168,8707709982336936681636),(169,567650477913830332634111452456991984861188),(170,563009330807742509),(171,105565196607540),(172,91882531754807221935243304),(173,14228602938),(174,72846082535912671599206553),(175,107605245117662175701565479),(176,864783497633407033),(177,12886278201),(178,224855362748446),(180,72846082535912671397937305),(181,12885885019),(182,170428060811295),(184,544964695325745172),(185,71939794188746145781997658),(186,64473805077341989827605427143385096196),(187,117110874742841),(188,1085494517682479240),(189,864794495098929322),(190,959366237976281244),(192,671102868488863785),(194,11363739320697680707629),(196,8458019849993027136839766289661956),(197,8892393622246438428762),(198,68726054101069),(200,195717969240100),(201,188186230407953749620159610884),(202,10625756950164884652056),(203,64639958576806339046213948395133173764),(204,1135039062928982040),(205,571982706010379351216336863284),(207,8892407130847639511201),(208,118488308522056520896544821),(209,8377207152943601859512698984136756),(212,999904681198288986),(213,1008894837821505688),(215,199019188805722),(216,14315177831297999798312),(217,7139707795828397092204822193766430),(218,13135477955743474712611),(220,1711436583984865309),(221,1085491219483140289),(222,117111478722722),(223,8855491114801579368504),(224,213860246470686),(225,1053945679448416410),(229,131945355190313),(230,8707921654269074694314),(236,10773132750418941878306),(237,4888635188482049065577928220549273),(241,217708537167902),(242,94569275629730),(243,14500744182781242916868),(244,72846340961473636735459392),(245,12885885038),(249,14352963071756204417070),(251,12483231802),(253,767559398163382233808547143684),(254,10847144907794660253730),(259,95668787273890),(260,215509513912350),(262,1835129),(267,1769960287718621188),(268,8892393616748611903657),(270,13356312006910282702955),(272,8707732500335073534116),(275,37782326334113491792052244),(276,274851403513696068247367155716),(277,11438062295176090681456),(278,1787965338231652356),(280,72846562344939210748952666),(281,230),(287,7822320273156270211122),(288,1769950939722170372),(292,1071985916682657967),(293,30830486299436118354182174),(294,279803768318201326599764410372),(296,8744716069821694279861),(297,1085498367852109997),(301,5192893617573557325512256091717806),(302,237712598388891330329757057028),(304,1342130966160039973),(305,1459212463790161989),(306,12765561280205473341466),(308,126941823038322555130126340),(310,13209003792540432826438),(312,12483231795),(313,23576857671343687828996100),(314,33854018603831621241389086),(319,215509514051643),(322,9297969753449839820898),(325,6107414559),(326,105563317805120),(327,869297544567799967),(329,1878118149514502185),(330,1333096279181697060),(332,72846488553457669969150128),(333,216060678782980),(334,777511577262194832877031866391),(336,58034637992479510613082132),(337,130306423488668),(338,7527086824326700425365),(339,1369129474381414440),(341,1080992566315745332),(342,1071986469458370715),(343,131951596871792),(345,11363487114170745593876),(346,1080966172667027519),(349,111225787599522201812344873),(353,11216124835161333678124),(354,72241988732143958209445978),(356,138551351017535),(364,1787979085415464964),(365,4746653354080422687793224968765482),(366,57491017589530227767376192838092308498),(367,96718677674059264596246557),(368,8376912496917237589239450678476830),(375,1032550196237012571957282177028),(376,227054654545955),(378,15436021862),(379,1013432525530710106),(382,940872212958098975596642287620),(386,881506403118177043266205556772),(387,269893900516243570783747801092),(390,1373639670742876164),(392,126456722931775),(393,544994933103591460),(395,131952670105653),(403,13909408043658937589764),(404,1765462737083285569),(407,72846082571944217128411188),(408,12886147129),(411,14228717688),(413,1638552),(414,1270046982769172501),(415,9297996775047603691573),(416,213862461562910),(417,111063225049178),(419,1058448728514576447),(421,36270652577777240387076114),(422,9298167918428433375284),(425,1751956886003392558),(427,77380144799395826833367193),(428,213861655527428),(432,4888650044064751854962995279298734),(433,1835220),(434,7859177769894965215396),(435,105565532881048),(436,10201530392),(437,105565532782744),(442,4132548110150694977566),(448,12080578612),(452,14228062292),(458,13422755912),(461,8892344070555104092313),(471,33852800929542432855785502),(476,1035937873578999833),(481,117111747158178),(485,1638497),(487,16912449656),(488,141304157569248),(489,16107110512),(491,188186231035255650212670308356),(492,15704457322),(495,12885884992),(497,983045),(498,15033368672),(503,7583785007),(509,11275272232),(511,141304157569216),(514,1835160),(520,14499703851815465615364),(521,8302034746648737341625),(522,1835208),(523,307042983687591149205452980228),(524,128657088520298),(526,129206375243866),(529,14020363264514386231388),(530,1736856),(536,113262651236539),(543,94907539839257717953232922),(547,118790096345335697382801426),(552,138554573111416),(555,22971509232241996432949276),(557,112163609419970),(558,131957100380254),(562,126035128862781461175377924),(565,196819494387791),(570,13624737991),(571,12885884991),(572,15704457325),(576,116561655300165),(579,56221692002962723429613588),(580,15704457315),(582,12483231838),(584,7084364968206871494804),(585,15033368671),(592,15436677222),(598,14228652096),(599,112713566543962),(601,129206240960602),(602,1736709),(603,13422755925),(604,129206509461594),(605,123710025097306),(616,123710024704090),(618,14899429466),(619,14899822682),(623,12885885022),(625,235231277369251942769885536290),(627,15033958520),(631,213860246609950),(632,855787295844065370),(633,1135039062929260602),(634,9445818456958437687386),(635,1153045213625254081),(636,8818588628804513112200),(637,999905782454829146),(648,12396644407632502292552),(650,8458651207573607142604139640619012),(656,8437759724820096112090839886667812),(659,1751959085026648110),(677,129207717453914),(688,925775),(689,8389533799),(709,1441187618913452063),(712,959372836052836505),(715,237712598388891333078536126468),(717,15495828038394260660228),(724,8781690621113876734121),(726,1085491220154286273),(764,596759038692803510105420464289),(777,1612349146650714147),(780,8892344059559786389657),(809,138554169589859),(813,13135135721761327120452),(816,770095),(841,111225787599524400567001129),(852,138554573168874),(869,6912745519),(875,132507192058014),(892,12886425663),(913,237501088940082),(930,7382507567),(966,3449209),(967,3481897),(968,3547457),(970,7583834159),(972,3252489),(974,3416427),(982,233103042428978),(983,231453774987314),(984,127244054709397895025958953),(988,2367765),(989,3252501),(991,3186971),(992,3219739),(998,3514715),(999,3219749),(1000,3252517),(1002,3252519),(1010,3219755),(1018,59152836550375828698353982977071194140),(1019,3449141),(1024,3449143),(1025,6107439135),(1026,3547447),(1027,3383611),(1028,3416379),(1032,3219773),(1033,532511),(1034,227054721654840),(1036,7584178267),(1038,15975173135896869732384),(1039,3383643),(1040,3320792278522405650501),(1041,3219781),(1042,3252549),(1045,3187019),(1046,3219787),(1051,208915598319661),(1052,3416405),(1053,3449173),(1054,3383639),(1056,3416411),(1058,229254751731762),(1059,3219805),(1063,195721459228708),(1066,208915598417965),(1067,3514721),(1071,3449189),(1072,27918278712),(1074,9445818464106941358256),(1077,72846340749793457857699976),(1080,3383659),(1082,3481963),(1084,3187055),(1092,170428463489049),(1095,1135006073419169829),(1102,563016481458847800),(1108,195724143591492),(1116,13135396890949443747880),(1117,1603340847884378153),(1121,1062978720179380399),(1126,4612100382032457539620),(1128,1387139475112747028),(1129,7221300454343479108604203681259556),(1130,1135017065582633057),(1131,1153054010859135071),(1134,102814672478269),(1148,66524480446500),(1155,11363757331797856657449),(1157,9298240007917838893258),(1173,9445818464107142906029),(1175,8855509141296394911912),(1177,842268249215500451),(1185,11806407135271785529389),(1189,170428664791065),(1191,527399030726557946713817292836),(1193,24025817135),(1201,959378883769442473),(1207,4612194979067458134084),(1209,195727364816999),(1247,1387177412827455517),(1304,959379434062127257),(1306,544989436484976690),(1307,4612172457769242632233),(1312,1711436585125814325),(1314,901179),(1316,3383607),(1317,11585118260682169860122),(1324,1135039062929473620),(1325,1071985916615409820),(1329,3481957),(1332,8892389116999288594608),(1334,3481959),(1342,1630371791967707210),(1346,195720318345252),(1351,195718640336932),(1355,195719982514212),(1359,544996034964029478),(1360,7527140881267734954138),(1365,170432422912031),(1367,745531),(1369,6491123774564741343056225133461536),(1370,1826878),(1371,3416445),(1372,901185),(1374,544996034964373545),(1376,1067470222628659369),(1380,647230),(1381,122608432963758),(1382,563016481458626613),(1383,794689),(1385,544992184458739750),(1389,14295867593),(1390,7584145470),(1392,3416421),(1393,3416373),(1394,663631),(1403,196820165517382),(1405,1135039062928752751),(1406,37782326334113491792052260),(1410,1387139475112755220),(1411,23892639749),(1413,869297544769216676),(1415,1711436585461358651),(1418,89464679944441726964629529),(1419,14295670937),(1420,770113),(1421,532503),(1422,4612172440176251281444),(1423,794683),(1426,60153611234756722313895573175625154594),(1433,8707921675710759395486),(1436,1711436584052072501),(1437,208915598762076),(1441,8523323606392395554974),(1444,129205166956638),(1445,13135216819544397938756),(1446,7181492321),(1447,208915598762044),(1458,1396151622572638230),(1461,7584178273),(1462,486442641329111076),(1464,544994935116857380),(1465,7584178270),(1466,633887567320965733768578203806),(1467,13577312605488510672937),(1470,11363464596172608708628),(1471,227055728476210),(1472,227055728476213),(1474,196819964190755),(1476,4612231004564197171256),(1478,72846488539946319787458718),(1480,4612231004014105788445),(1484,563016480049299512),(1485,563016481123303480),(1491,96718677547956825762406441),(1493,14295793685),(1495,770107),(1496,1603343596931948585),(1497,196819964190793),(1498,7382507579),(1499,3481969),(1502,1711436585126076507),(1504,1657393389933281360),(1505,563009331411722262),(1507,13577312604387119996969),(1510,1711436585125814331),(1514,486442641329135657),(1516,15705358435),(1517,8633941019887496151101),(1519,901211),(1520,13624737989),(1521,77380144857966264375058601),(1522,31),(1526,107606351922296704683540516),(1527,1071985916682657962),(1535,563012083210747952),(1536,8855491066420986871864),(1537,517290344743213578144359533134091856977924),(1540,14228717689),(1544,1058450378654703779),(1545,7181492318),(1550,9298113881829974696000),(1552,77379554359468630784475293),(1553,1080947481573720121),(1559,6510043167),(1560,794655),(1561,911217564834510601242796245039),(1564,1711436584387518493),(1566,1058450378654703789),(1567,132507057873052),(1569,112162871140533),(1586,195720318378052),(1587,105564391546937),(1592,12886425694),(1593,126458804101314),(1601,92369178271801),(1603,1071985916682657955),(1604,131407411994782),(1613,6308765755),(1618,208915598368813),(1623,104575551794423932041486355),(1624,1053925883272618008),(1631,37782916783066031587999818),(1632,170428262187030),(1633,1486240109874995269),(1636,11363487112521276825641),(1640,109962438058024),(1644,569483248557709473859642834972),(1652,11363739317399145783337),(1653,7584178235),(1657,1603340845535633449),(1658,7121298999197035692195),(1660,199019188805706),(1662,72846340961476385917362334),(1664,123157383282747),(1671,1603340846676647972),(1672,10920972421984172711972),(1684,128654940856372),(1685,8560329698827103183043),(1689,544968544220520489),(1690,1603350193733214249),(1703,11363613216609780801565),(1710,11363739314099469885459),(1715,1711436585461309493),(1717,103366643802266),(1720,10920972421984172711944),(1723,7583703087),(1725,89462576903015238763577379),(1726,6912958543),(1731,131955623403632),(1732,109964048670784),(1733,37782916796577929981739082),(1739,11363464596172608577555),(1748,959370086870974617),(1754,4464621033075992297528),(1755,104466155413658),(1757,1324112719359836199),(1758,231454446207044),(1759,209464213651524),(1762,8892375602350102462600),(1768,138554371817629),(1770,918840439607877786),(1771,815247751231381667),(1772,4612172461069388365874),(1774,745537),(1778,544994935116832809),(1779,8892375602350102446216),(1785,11363685296194319745077),(1786,138550948364351),(1787,170428060811311),(1791,138554573168797),(1792,71939609532131683140452521),(1793,7584096335),(1797,869299194237984938),(1798,23891640325),(1800,1013431974902620345),(1801,1135039062929375304),(1805,1711436585461260333),(1806,7018411948854286449054533474811925),(1807,229256563843149),(1808,14021128846211247677481),(1809,104576178997238185388007450),(1812,918838790139060378),(1817,1085491218744877216),(1818,112163139592373),(1819,1153054010859307209),(1822,1135039062929211444),(1824,1067465274222354596),(1826,918837140670292132),(1833,925743),(1837,11476992165),(1840,96717496956336108619628573),(1843,1878102211830980715),(1846,11806407135271382786080),(1848,1396146674166186003),(1849,1071986469458370723),(1852,72846451614928575923609761),(1854,170428664815654),(1855,1711436585125765173),(1856,6913007695),(1860,170428262187046),(1862,132507192090782),(1874,105565196378164),(1875,195720318345284),(1880,12483723315),(1883,1135017065582485575),(1888,188021991850015),(1892,70126220762172394527023240),(1895,864788446912536744),(1898,170428262039574),(1903,109963243364404),(1904,72846562344937564031951017),(1906,1053968768722395188),(1911,1080990367292039232),(1913,131954281152575),(1922,1067459227311104173),(1924,112163139592379),(1927,7584047183),(1935,72846562344937562890952873),(1940,864793395117137981),(1945,563009331411771418),(1963,11585118262331840045098),(1973,138553498501241),(1984,195724143730795),(1994,72846562344933714600403120),(2000,7584145473),(2001,206721072169081),(2003,138554573144173),(2004,102264782921786),(2010,138551887888505),(2013,6369414459848786694579663816376346),(2021,1711499815500619836),(2027,116561118437433),(2029,1085491219281576092),(2034,1135035764393869423),(2035,70729244834918368939991101),(2037,1603350194001715241),(2044,9298239979326845288572),(2052,25233924161),(2054,14020390286112150356027),(2061,11438116331772267429950),(2071,13909408017268712341533),(2076,1135012671696896063),(2077,7181492283),(2080,1878054927059009559),(2082,195719647174733),(2083,1085491218744877209),(2084,1085491218744877215),(2107,1080966177231274096),(2110,13423018105),(2114,14020390289414376366172),(2115,116560715784250),(2119,138553498730620),(2120,1053968770870542420),(2132,14295670941),(2133,563006582632587305),(2140,77379554359467530467483801),(2148,68726657818669),(2149,52178243255081260602010120081843200026),(2164,10182981076687983411221),(2170,1058448727910678691),(2171,1396182409099517974),(2172,138548666663033),(2176,8301940156211544694937),(2179,12886425710),(2182,117111680049324),(2196,1013431975908974745),(2197,109963646017594),(2198,126455917600820),(2203,8892344068356080902325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2473639 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c6fb80531d61 0x1a5403288790d9a 0x292431180450d02 0x34a461f82ac835b) (w 0x7142e980c6838b 0x1cec79484d50252 0x173c35981ad1736 0x2c643a88ac9205e)) (q (w 0x9c4d48ea510aa 0x6c29e89b70336 0x2adc57088cf1376 0x4439588991136) (w 0xfb414e8cc0804f 0x172c02d8245075a 0x1f043f28811108e 0x182c307816d007e))) (q (q (w 0x52c34580c70e3e 0x9ac3498bec8337 0x34040f183d7104a 0x17ac2e18e031862) (w 0x2edc4048ae10336 0x22647298a491142 0x1cec0a588cf0196 0x1cac44d8ab70d16)) (q (w 0x444dd889d131e 0x2c642f7859683f3 0x52c0fc8855178e 0x1a2c44e80cb0e76) (w 0x228455b8bb7004e 0x14f44c7872b1136 0x4446789bb0036 0x17cc0a18306804f)))) (q (q (q (w 0x2e644518857175e 0x26c41a685d10e56 0xa6436785031dc2 0x26ec33c80450d2a) (w 0xb5c2018643119e 0x7f20a1c011004e 0x3a246fb81f9836a 0xf5c3e982eb07da)) (q (w 0x292444d8ae100ea 0x1a20fec72b1132 0x1b4034c51d034a 0x26d43678a690e32) (w 0x9ac652884f134e 0x1db439d81fd04be 0x16f42df8ae1156e 0x1cac5cd889b069a))) (q (q (w 0x100c46789bb0c46 0x67c00f41a58022 0x50c0d2419f9c66 0x9c321820f05ae) (w 0x30820a1c9b702ae 0xdd4495806d07ba 0x5b46fb86cf14d2 0x31c38f8d290c16)) (q (w 0x6c29e85eb0eda 0x2b844db88cf0c46 0xe2c39c88991492 0x1cac44d8ab70e76) (w 0x2a820abc0111376 0x4a41a183dd0cda 0x37dc0b9806d06ea 0x26d438f86cf14d2))))) (q (q (q (q (w 0x3294427861d134e 0x30c40fe825f04d6 0x52c0ab89b10b86 0x29240d187390e76) (w 0x226c44c8ae1156e 0x233c4dd86230e56 0x55e0088403136e 0x55a0d1c4e904e9)) (q (w 0x26dc321820f05ae 0x411422b861c82af 0x269c26a8129038a 0x6b45cd81b5201a) (w 0x1d4456485cf0d66 0x2adc52488551632 0x226c44c902f15c2 0x26dc46789bb0e56))) (q (q (w 0x76a0d2c0111352 0x6920d6c5250c86 0x83c0a181571d4a 0x1d346574143804e) (w 0x12a46dd831b063e 0x78c416829b0faa 0x1c7c306816d007e 0x213c5b886eb0e3a)) (q (w 0x2b84345826b04ce 0x22845db889b1082 0x1cac44c8e531492 0xfa0abc89d0b7a) (w 0x55c03a81fd1006 0x22845db8f0f0b7a 0x2adc39d814b1ca6 0x2274345872b1136)))) (q (q (q (w 0x9ac4118bec82af 0x170c61881fd007e 0x2024570819b0b1e 0x394c52488a1176e) (w 0x2adc39d814b1132 0x2274345872b1136 0x17c036419b82ae 0x12cc09480e1055a)) (q (w 0x135c26a8053083a 0x3ca43a885cf0d66 0x100c1f38b190556 0x2adc39d81570336) (w 0x1b94345872b1136 0x233c013820f0286 0x188c00d853d1376 0x1542e640278022))) (q (q (w 0x5240a5830280ab 0x50e3208de68253 0x289c0a4c0c11f69 0x2a3c170419b8022) (w 0x174434184cd099e 0x66c6808a15021a 0x188c44782e31556 0x6444c8a490806)) (q (w 0x1cac44d8ae115c6 0x176c170419b8022 0x7bc39b820905b2 0x75410a88f91556) (w 0x226452488a10f1e 0xb0c04580750d02 0x6e434a80ab0fe2 0x1a5c395889b156e)))))) (q (q (q (q (q (w 0x26840608cd0834b 0x17cc2c98192838b 0x176c0e2899b0b6a 0x694555820915ca) (w 0x1a540dc80af00ea 0x215c00c819b0d2e 0x2b8455b8ae31492 0x1cac44d88991146)) (q (w 0x64e01386230806 0x4447d812900a9 0xd043a2852680ab 0x200c47d841700ca) (w 0x176c062419b8022 0x10242cf843507d2 0x50439082e704ca 0xbec30f80a90276))) (q (q (w 0x66c1d08df316fa 0x2b8c57088fb00aa 0x22943c8889b1082 0x2a6008872b1006) (w 0x16843e180a70459 0x1c74307860d1c3a 0x133c263861f0126 0x250a02cc059099a)) (q (w 0x24e00889e10592 0x63c09485d10365 0x164049819b0152 0x210442b87911006) (w 0x22941b68ae115c6 0x1cac19f889b1146 0x23ec4d2888f13c2 0x64c013801b0a7a)))) (q (q (q (w 0x2bc0d240598022 0x1cac44c8a491326 0xcf439085a28127 0x2a60ea8b7d05f6) (w 0x365c08f85330b45 0x13940548ab3032a 0x16d410485db0e9e 0x9a459c880307d2)) (q (w 0x1f243df80930746 0x2ac03a80650fe2 0xc3c881b90032 0x2b8455b8ae31082) (w 0x1cac44d88a50f1a 0x16434a86970c46 0x6a02cc0270326 0x17642ce40938aaa))) (q (q (w 0x5c405d80928153 0xa14189871f0886 0x16401389a5111e 0x388c3a740938022) (w 0x2c1410480a70bb6 0xa5438e83591556 0x210457181d51bca 0x226452488a10f1e)) (q (w 0x2adc41b806500ea 0x226c5708e0d0b7a 0x29e5cd85bf0e56 0x29c4cd81c51325) (w 0x226c2da8ab71482 0x164049872b1736 0x2eac0b84059804e 0x322049c71f0886))))) (q (q (q (q (w 0x103417481950f72 0x74415b8cc90606 0x234847405780ae 0x67c7da408d8022) (w 0x289a062c011144e 0x285446a8011011a 0x2360088059018a 0x32600882c901f1)) (q (w 0x1b3c770408d811a 0x5063218679008a 0xe2c0cf90b90675 0xb5c3b681410e76) (w 0x1fe1ad807e82e3 0x6c2be89ed055e 0x83444d8ab702e2 0x3f20b8c08d00b2))) (q (q (w 0x1b3429980a509ca 0x19846388b4900f6 0x21f43e285d90e9e 0x11434a80ab01a6) (w 0x29040f440fd8c46 0x6e42928d2b01fa 0x274207ec643106e 0x119407e857d0b36)) (q (w 0x2b8400d853d0032 0xc4208ae3156e 0x3bcc13440fd8bd6 0x8320c7c8f313ba) (w 0x1e340b8818f01fa 0x23402c80271136 0x67c1ab833a80b3 0x2363b6873b0716)))) (q (q (q (w 0x1caa03fc07f0035 0x119444d405980b2 0x52207ec5eb0e56 0x3ac40c041498022) (w 0x5cc5f089910ab6 0x19e402286cf0ce2 0x388466841718036 0x5c439c873b00c6)) (q (w 0x640a48003106e 0x226c5708ab715c6 0x17ac29e80c10e56 0x230c16240198036) (w 0x4a412e414982e6 0x287c0a486790e72 0x2b8c23288371c42 0x75444d8ae1156e))) (q (q (w 0x23cc83b89a10e56 0x17ac013853d144e 0x64008801b00b2 0x661068059004e) (w 0x5c633c81490089 0x1c633c80710089 0x1cac44d8ab70119 0x19da046c0c50282)) (q (w 0x322407081738966 0x13c4608807304ee 0x5241ee8dff0d62 0x188c2328a1f06ea) (w 0x1cec03184c10716 0xc4e581710e72 0x2adc41b85eb11e6 0xb8c6fb8aab0022))))))) (q (q (q (q (q (q (w 0x1cac44d88991492 0x234062801b0a7a 0x2b240da824a80e7 0x832046c3ed1d12) (w 0x6402c802700e6 0x39cc17b84fa8033 0x1b3c047810f1186 0x2c6482090f680e7)) (q (w 0x194c062c2c905c6 0xcfc44d867900e6 0x1cac44c8a49004e 0xa120b8c01113c2) (w 0x26944478171129e 0x5c6008801b004e 0x10438a81311d9d 0x1b3c33986410a4a))) (q (q (w 0x53c012825c8083 0x3ca47588b990542 0x11434b869500e6 0x6c2f5853d0cf2) (w 0x264c7108062804b 0x383452088370e76 0x2e6c44d8ae1156e 0x5c401281318e56)) (q (w 0x17ac013801b0a7a 0x9602c8019041a 0x226c5708ae30609 0x26844ee872b03aa) (w 0x9c00d8025144e 0x2782012c0110032 0xdd2062c011018a 0x204c164860b015e)))) (q (q (q (w 0x444f08623018a 0x1cac44d88991492 0x17fa057c0270032 0x1be455a80c58352) (w 0x1ba0a7c1ad0a4a 0x6c0a786f9156a 0x8dc245855280df 0x80c16685a906ce)) (q (w 0x149406284bb0026 0x45c36b8643035a 0x2c6c5e1414f8036 0x9220b8c0451b12) (w 0x12e423a801319fa 0x5c40398c3f0686 0x1bc08b86d7029e 0x2bc1068643004e))) (q (q (w 0x96012801900b2 0x45c037c08f1665 0x1cec7e589cb0cf2 0x1cac44d8ab70006) (w 0x644ee83a300b2 0x8340088a27004e 0x10d40544019804a 0x1c7c390800b0c3e)) (q (w 0x1a34347810d00aa 0x4447d847d0bd6 0xa140498cf28017 0x6c29e800b004b) (w 0x210457186e5062e 0x2b8401389a5111e 0x4400c872b1136 0xa6c17181748017))))) (q (q (q (q (w 0x8243cc80471aba 0x200c0f1821b0382 0x223c0058795057a 0x11f401388fb134a) (w 0x1e3c44d8ae31e1e 0x4400c872b1142 0x1bbc0ea81588017 0x20942888bed1782)) (q (w 0x1d404587f1106a 0x227470685bd0156 0x2b847878acd0d16 0x386c0dc88a1176e) (w 0x156395889b156e 0x9c00d853d0016 0x2e23e85eb0032 0x44005807f21f1))) (q (q (w 0x14f423e80550192 0x17ac00c80270036 0x702005c0111f6a 0x1c7438f835901fe) (w 0x7546f282950322 0x3834450878f1082 0x20ac395889b15c2 0x14f42be805480b3)) (q (w 0x16f45cd40738bd6 0x1cc00d408f8d22 0x2e0058019004e 0x24e00580111ed5) (w 0x292470d80750341 0x22644738ab7176e 0x16d42df889b1142 0x24c44e872b011e)))) (q (q (q (w 0x2e00c80270016 0x444d280250035 0x45c511806f0cf2 0x9c4d28ff91762) (w 0x1cac44d8ae10dca 0x96008800b0032 0x288c5a5882119f1 0xa8a049c0110dca)) (q (w 0xf740a48f051bfe 0x6c03f901b1bea 0x40e4056407f8022 0x2a600889e1139e) (w 0xb2433c81f91cf9 0x1fac054811700de 0x1e54409807d0fae 0x24c32e807f13c2))) (q (q (w 0x188c29e89f10ac2 0x2b8c57086e5004e 0x292444d879d1012 0x2c00c872b1132) (w 0x44012820f0036 0x960088f6b0afa 0x383403184cb0cb5 0x14f47d38fcb00a2)) (q (w 0x386c57086e50036 0x44395889b156e 0x12e42188f0480ff 0x1acc0a4890b0d62) (w 0x13247108db51322 0x4c439d80630982 0xc5c345889d1c1a 0x2adc70d8ae10dca)))))) (q (q (q (q (q (w 0x442f5872b1136 0x9c29e85eb00fe 0x9400d800b0032 0x7cc3f6407f841a) (w 0x1bbc36086bf054e 0x1cec1d585971782 0x2edc5248e0d1c36 0x228444c8ae1156e)) (q (w 0x1a2c44e872b1136 0x9c00d853d159a 0x1fc10780250032 0x2e106800b0bd6) (w 0x40a00cc3971a65 0x1d3c3a8861302de 0x254c47d8fe504da 0x960088a1d0c12))) (q (q (w 0x23ec00c8ce9082d 0x411c87c40198022 0x3b0402140278022 0x23ec0138eb713e2) (w 0x2874304846b134a 0x100c08680110e42 0x1974372801911f6 0x28744478a97099a)) (q (w 0x6600889bb134a 0xacc02b80fb0435 0x1a641cf82b71cda 0x2784409816510ee) (w 0x17ac29e86e50032 0x182423589531376 0x26944478a97099a 0x66008865d143a)))) (q (q (q (w 0x9400c8afb1579 0x1e3c536883d0f22 0x22644528ae115c6 0x1cac142889b1142) (w 0x18244d289bb0036 0x66008800b143a 0x29f43a8836f09c5 0x1e7475388bb0e76)) (q (w 0x7d40f88ae1156e 0x2a7c3a782db1136 0x26d44c78ee50e56 0x96022800b1366) (w 0x226c4658465133d 0x1145ec872b1bca 0x17ac00d853d004a 0x2ad2012c0190016))) (q (q (w 0x14dc1208e3704fe 0xcbc76f40278a6a 0xf84730825c8087 0x26a48428f290272) (w 0x17ac00d853d0086 0x387c55b88cf1c7a 0x2b8469a88a50f22 0x26cc4c7872b1136)) (q (w 0x441b680190016 0x12ec73c801280af 0x1db408b8e371c66 0x62c6db806c80ff) (w 0x2e641ee85bf002e 0x4dc1d3902f187e 0x10c4d488130a2a 0x226c5708d35119e))))) (q (q (q (q (w 0x2284536846b131e 0x2e4200bc9a70e56 0x10e1a98065074e 0x44b44d98057002d) (w 0x9400c800b1c7a 0x69405340178022 0x15c03f84a080af 0x26744e381d5052a)) (q (w 0x15e20186e50006 0x14cc42282e902a5 0xa4c02b40938c12 0x22843c78ae1160e) (w 0x3342053c72b1136 0x29c4c8809300fe 0xc02b860908d6 0x20f44508a6d0f1e))) (q (q (w 0x226c5708b071132 0x4b459c40578e56 0xb7a03fc9d9133a 0x2ce428a81c10362) (w 0x2adc41b89931026 0x11ac4a986e50526 0x6c02b807f0c12 0x22943c888a114da)) (q (w 0x226c55b8ae1160e 0x15202bc00b0e56 0x9740328f0f00b2 0x22740ea8e210252) (w 0x20dc50c899d0d16 0x158c14989a080ab 0x2b8c583805700aa 0x1cac44d8ae1156e)))) (q (q (q (w 0x64012865d002e 0x6c29e800b0bd6 0x5bc5c28102802f 0x3f94136874f0ea2) (w 0x2284536889b11f6 0x660088a1d0e56 0x3ed400f90491d19 0x5bc0c4401f8022)) (q (w 0x2bec57b8add0e9e 0x226c47d801f144e 0x228453689530032 0x4450e86090e56) (w 0xb8c0fd8844803f 0x226c304810315a6 0x9639588991492 0x2a1430f81470299))) (q (q (w 0x73c468818505f6 0x4430488fb05ce 0x254c409802480ab 0x1cac4508a6d08d6) (w 0x23ec37280550c12 0x226c5718ae11376 0x444f0865d0e56 0x947d08a26804b)) (q (w 0x254c00c801f13c2 0x5c39588a114da 0x2c50e86091376 0x3f450b40198022) (w 0x6c29e88eb1366 0x25ca00fc0190016 0x7c395889b15c2 0x7e00c80450036)))))))) (q (q (q (q (q (q (q (w 0x1db41ab80cf1e11 0x1cac06b83b8804b 0xc4e38025130a 0x2c4d9801f002e) (w 0x10745ba40558032 0x135400785f90976 0x15e08b811b1d1a 0x15639580551135)) (q (w 0x387c28a82730515 0x2adc652860908d6 0x1641ce8b9080b3 0x1cac4508a6d1136) (w 0x1cec135861c80b3 0x94092407f8d2e 0x16439580d7134e 0x29b4235883d0126))) (q (q (w 0x1cac44d88991142 0x35c76f40598c12 0x15c89540a78e56 0x2c1c02c80a70006) (w 0x1cac44d80d715c2 0xb5c3b680190016 0x7e02a801f002e 0x168a02ac5390231)) (q (w 0x1ec08f83290946 0xba407b85db0e9e 0x162c1f4884519b2 0x73c3c8803d05b2) (w 0x1cac18288a50f1a 0x2d3c001884115c2 0x1d457183a31be6 0x1f14003887d0116)))) (q (q (q (w 0x290434a81b901a6 0x6c55b883711d6 0x2c4d989d90dca 0x4dc7468230800f) (w 0x1a54003825d022e 0x2ce44e38a170cf2 0xc5a788371482 0x17ac00d853d156e)) (q (w 0x26cc4ec83a311d6 0x7c00c88610016 0x10c04989a8800f 0x2b8455b807f107a) (w 0x11ac4a9889b1c3e 0x22644508a6d0c12 0x5145cc403d8e56 0xbbc03e83a70fe2))) (q (q (w 0x15e304846b12a6 0xfac817830d010d 0x22943c88057005a 0x18245708ab700fe) (w 0x29b44a9889b1c3e 0x4a016c72b1142 0x173c25d8753068e 0x15e08b811b09aa)) (q (w 0xc23289bd13b6 0x14f401e802d1352 0x226c372820f0bd6 0x226c5708b070e56) (w 0x6c00f80070e56 0x1e00c80170016 0x29200fc0731431 0x12e41ac8431190e))))) (q (q (q (q (w 0xa9c48587ed0966 0x13045e086ef0d66 0x7c12e80c70b2e 0x2274777873b0296) (w 0x286450b8acd0d16 0x20dc4508bb7041e 0x119400184f3156e 0x1cac44d8ae1160e)) (q (w 0x7e008853d0bd6 0x2114760846901ed 0xbbc032808b032e 0x20f44508a6d15c6) (w 0x182455b88371132 0x26fc395889b1c3e 0x226c5708b0715c6 0x38f400f853d0e56))) (q (q (w 0x6c00b8019000e 0x1e10680110016 0x46c6ea869d0315 0x1fac0e780288017) (w 0x182404580ab05b2 0x244007401785c6 0x89a00cc11b0016 0xe6417285c50186)) (q (w 0xa634b8410803f 0x2f40eb885f088d 0x1cec2438b1d1162 0xe641f1801f0052) (w 0x441e7838103ee 0x201c09d90ca803f 0x1714455822715fa 0xb9434b80291872)))) (q (q (q (w 0x4ec874402d8732 0x9843d788071496 0x121c58e88b11156 0x1fac00f802d0e76) (w 0x78c03e82090f76 0x219c2358953185e 0x7dc17280030732 0x18241c083cf07c6)) (q (w 0x444e7401f8022 0xf600886a8805b 0x1aba02cc0110d61 0x444c640738022) (w 0x1f600883ce80f7 0xffa043c01107a1 0x446e840918022 0x29e0088fa68127))) (q (q (w 0x2962054c01108a1 0x4460e40ad8022 0x2f60088e12815f 0x37fa061c0110331) (w 0x4408240c98022 0x33e0f68e888023 0x207c17081670b3d 0x1d442ea84ee81a7)) (q (w 0xbe618802f0e9e 0x7e0fb903b003d 0x3447408be50381 0x1a5c1f18c3900ca) (w 0x2e0206bc07d0d2a 0x1d4c1ee800b0a66 0x182423c80d71156 0x3de5de801881af)))))) (q (q (q (q (q (w 0x16d429982e31bb1 0x3ee3a983dd0016 0x35c07d8b4d07b1 0x14f417a8609003e) (w 0x1cf200fc38100fa 0x1f3445a875311ba 0xab4338849f0b3a 0x1c436785b50a66)) (q (w 0x1c603e867908f2 0x2c2da853301a5 0x3dc455875307ba 0x192005c6e50cba) (w 0x43241f18c39005e 0x188c038800b07b2 0xbe03e80a30702 0x2dfc1048535042d))) (q (q (w 0x73c36282e317ca 0x217c42786610e9e 0x122401788b11156 0x7dc038800b07b2) (w 0x6c00f8623175e 0xf941c0807d07c6 0x1232005c0070926 0x1d404b401f8926)) (q (w 0x20dc1f180a31872 0x3762017c07d07a6 0x414d822d0a6a 0x93407380e90b8a) (w 0x57c377831f0a1a 0xb8c2b1868b054e 0x78c3ea81c10fda 0x362a000c56117ca)))) (q (q (q (w 0x112c1e5808104c6 0x1c7414d8075014a 0x1ec4679861d0756 0x25c411800103aa) (w 0x38c5db86611692 0x22cc42f87f71002 0xf8c29e802f1162 0x1a2c249840307ca)) (q (w 0xf62000c07d07a6 0x2a400f800116d6 0xe0400d800b07a6 0x139a000c00707ca) (w 0x702000c001000e 0x29b4005c0e508d6 0x7e39187ad100a 0x73c3d7880700a9))) (q (q (w 0xb9446688b11156 0x1f41f181f70846 0x219c005402f8702 0x182400f80170ffe) (w 0x2e03280d105c6 0xa42ee8d110411 0x16fc3a987511592 0xc46683ed0fb6)) (q (w 0xfc41a5401783aa 0x10fc29a8537036e 0x1fcc4038b7f1496 0xf8c12e8d4f027e) (w 0xe040fb839905ca 0x2eac113401f80fa 0x3e54291845b003e 0x119c359862d021e))))) (q (q (q (q (w 0xb5c10c83951766 0x1a5c33c85eb0a7a 0x11ac1cc82e50d2a 0xc43389530c12) (w 0x6c000801903ee 0x156003807d0702 0x7c5bf85690c59 0xfb446687f30ea6)) (q (w 0x1541fd81d5120e 0xc433846b12a6 0x14f400c81f705ca 0x42f583810036) (w 0x1f434a86970c12 0x1b24139401f800e 0xbc3a785bf01f2 0x182403e83e303ee))) (q (q (w 0x86419d402f8bb2 0x148202ac001004a 0xfec0ea82e3108a 0x7c299802f00aa) (w 0x1f433c86970d2a 0x1b9432e84030702 0x7e00382f50c12 0x8b43f381151f75)) (q (w 0x14d429b83950896 0x1ebc40380270c36 0x11ac4a981cf10be 0x219c58e88b11156) (w 0xb9400183991cfe 0x1f40aa860907c6 0x30fc09b800a804f 0xf8c012805506d2)))) (q (q (q (w 0x7dc00c807d02aa 0x1db417a801f004e 0x1c00083810cba 0x6429986090166) (w 0xbd400f802703ee 0x41c0865d0eda 0x130c6de400b800e 0x16f439c8cbf1162)) (q (w 0x642ec85330016 0x182400f802703ee 0x1c1c0807d05ea 0x2e000876d0cba) (w 0xfb43f988071ead 0x19cc1fd823b120e 0x1b3c03e86790282 0x190c067804c803f))) (q (q (w 0x2c740e481d507f6 0xc1cc87ff003e 0x1f4033801903ee 0x6600080070702) (w 0x81c31e870d09ed 0x39cc338825b08ea 0xfec00b81f71186 0xf8c33c81410182)) (q (w 0x5e367876d00fa 0x2f8c38c8069187d 0x1b3c3b682d70c86 0x2f940d1856c803f) (w 0x176441e8bdf0cc2 0x1fcc46940278a66 0xd64074802710b6 0xeac0aa83e300ca))))))) (q (q (q (q (q (q (w 0xb8c03e81d5163a 0x28da013c53317aa 0xe5401385bd0896 0x7dc00f83fb0182) (w 0x642ec8017175e 0x6c372800b0c46 0x1c000838100fa 0x5b4046400b8cba)) (q (w 0x22c43ff885f07de 0xb946b380030396 0xf4c345856303ee 0x1c03e83810016) (w 0x4c21882488007 0x5e08b854b1912 0x1d45ef8be50215 0xb8c00885bd0b7e))) (q (q (w 0xf4c345815507c6 0x2a4001801700fa 0x1c00083810016 0x304c46b83948007) (w 0x2e1ec82f5024e 0x22c445588150f5d 0xe0403e82e51cfe 0xf7470083608023)) (q (w 0x1cc4448f0904ee 0x190c5f1836910ca 0x1c1c0802505ae 0xd2a00cc0010eda) (w 0x14d429b83af1af6 0x1b1c3628bd517ca 0x18c26286650cd2 0x298c43888b31676)))) (q (q (q (w 0x7547f58b1d10b6 0x45c36b801907f6 0x100c005801103ee 0x1f6c23c81550912) (w 0xf6423288670ffe 0xe041f185eb00fa 0x1b9400d853d000e 0xb72005c0010eda)) (q (w 0xb9c174881f0266 0x2c745b6885b0756 0x641fd81d51fd6 0x343628baf03ee) (w 0x3e45ef86610d66 0x122400585d90a66 0x11943ff847902aa 0x42f5807d07b2))) (q (q (w 0x14f4003838107c6 0x21c40d7400b8036 0x1fb41538bb110b6 0x1bac2f08d770382) (w 0xec40c8b730ac2 0x1194441800b07a6 0xc23c83d902aa 0x1f41f1801b0a7a)) (q (w 0x1c00085eb0702 0x22403e40018806 0xf7c1c0801b07c6 0x231a000c001000e) (w 0x14000400381ce 0x45c2a580128003 0x1e2c0807a800b 0x2e787808f01b9))))) (q (q (q (q (w 0x2006c3b31879 0x2c5c000401185e6 0x7840ee817c8033 0x3a3438b401b8002) (w 0x101a00fc679008a 0x326c5da858b0452 0x171c55b8791194a 0x2e2444d88a5205e)) (q (w 0x2012c3930e56 0xf848174027837a 0x3e434a825c805f 0x48c55b8ca5179a) (w 0x2e24012889b005e 0x6407940258e56 0x1365608218805f 0x109402ac0010182))) (q (q (w 0x4119820d006e 0x2bc2dc801c80cf 0x71c127910c803b 0x410081dd15b6) (w 0x9dc0774069804e 0x80436b81c705a6 0x9c268801b00f2 0x190458b80c52152)) (q (w 0x4a00dc0010a4a 0x6a038c6d71e3e 0x83403386f901f2 0x30fc020407b8466) (w 0xd92044c0012152 0x2e32046c27b04f2 0xd9472084d104f6 0x77c1b580c508b2)))) (q (q (q (w 0x9c58b855300f2 0x429286412152 0x2348868000812f 0x18d438a408d8002) (w 0x50c6e28459011a 0x149432080190096 0x8cc106806700f6 0x4518806c811b)) (q (w 0xa041418da88147 0x1ca051c0010146 0xdac0a18459002a 0x23404980a30096) (w 0x834119807b0112 0x42200ac00100ce 0x5e42388071019a 0xd5402480331d92))) (q (q (w 0x12e00085250c82 0x541068233084a 0x30fc880842480e3 0x40388015041a) (w 0x127426d807280f7 0x14941aa804910d6 0x1ec21280738002 0x834119864100e2)) (q (w 0x840ad4071802a 0x134436b87150562 0xac4010908680f7 0x17fc0ce86d70e2a) (w 0x8611984ad00f6 0x8200ec01d1735 0x1904022801d008a 0x1c402080150a4a)))))) (q (q (q (q (q (w 0x1094119820d00ce 0x326c843401d802a 0x15945b24021895a 0x845e688b11002) (w 0x19e4010c4ad210e 0x560338015003a 0x2fa00ec0370001 0x18dc0e3406780d6)) (q (w 0x6f412781df0ce6 0x41198067221a 0x3302035c01d084a 0xabc7d483270006) (w 0x5439588991492 0x1ae035801d0007 0x1ac00e8015037d 0x3ea200ec01d084a))) (q (q (w 0x77c0e381ed1d12 0x29240138079049e 0xf43958899006e 0x400e80150192) (w 0x7401b8424803b 0x1a2c157401d8002 0x277415a802480d7 0x544e58015003a)) (q (w 0x1c600e8020804b 0x2d203dc0690465 0xd94185841d054a 0x173c1c584d709aa) (w 0x8ac3458c710e76 0x2adc5248b1706d6 0x1ec395889b1132 0x8cc00a801d0102)))) (q (q (q (w 0x2c5c001407b8002 0x1c4001c00100f6 0x1c4345802480e3 0x8aa001c003096a) (w 0x29247e591071fce 0x3e8c44d8899156e 0x2b847c08da8804b 0x300444d838b17b6)) (q (w 0x7400180250e56 0x1140108001002a 0x258a001c01d0006 0x1a2c706401580ce) (w 0x8600c833a803b 0xe0018c090006 0x41c2d680d51fb5 0x10b4009817f09a2))) (q (q (w 0x69c16782d509ea 0x43b6835102d2 0x19e8548000804b 0x25a005c8030015) (w 0x1594660401b8036 0x2264524802d175e 0x3022001c0030e56 0x834076802d8736)) (q (w 0xdc01640718002 0x1360268000805b 0x109203dc07120f9 0x834038807b009a) (w 0x1c625d82f6809b 0x1c401291370b59 0x320a012c001059e 0xc106804d005a))))) (q (q (q (q (w 0x30fc38b402d8002 0xd244cb404d9d1a 0x173c894407b895a 0x2360bb80008113) (w 0x2360468fd70005 0x2016c003005a 0x60c2d6409392c6 0x38d429188650dae)) (q (w 0xb5c321861902ba 0x1ca04bc0010eda 0x190c880804b187e 0xce4061404b8002) (w 0x4560801480e7 0x28e58b8c08802b 0xb4001801900e5 0x3b42c480bc814b))) (q (q (w 0xb40018073015a 0x32c2039c001014a 0x308c3a880f9002a 0xfb419c8073005a) (w 0xb600180191f52 0x401680ed1811 0x320a016c02d084a 0xb601680030032)) (q (w 0x401680371811 0xc046802d084a 0xdc2c88c088007 0x23ca016c0010006) (w 0x2c5c1b1401d803a 0x107404e40378002 0x1ce08d800f000a 0x22940c382b11039)))) (q (q (q (w 0x1cac2ff83e70e2a 0x3f5c2568c7309f2 0x10ec0258b17005a 0x149424e84db0066) (w 0x124435910100da 0xdc000864f06aa 0xcc05180008067 0x6d43638b248067)) (q (w 0xf9c58c8ab91986 0x2ac1eb88310fd6 0x3194822807f00ba 0x52c001836d1c1a) (w 0xde008860b0e72 0x1145ec80eb2121 0x1202ec00100e6 0x1441c5811b1ad6))) (q (q (w 0x2b8455b805d0e7a 0x319c001872b1136 0x30fc01b841880bb 0x102c39b82b10e2a) (w 0x17fc89481870812 0x2c643a885cf0d66 0x2adc3ce8a490f22 0x226c44c88a515c2)) (q (w 0x12b41f385250e56 0x112036c019005a 0x2e6c039c6790082 0x174320806d00ff) (w 0xcc0168c670032 0xdc4ed405d841a 0x42ac3658042806f 0x237c4cb807b13ee))))))))) (q (q (q (q (q (q (q (w 0x10e2dc80af0b7a 0x15442d0809b0411 0x4440a3813d0bba 0xf5c29680d11afa) (w 0xc1b689d313b2 0x1d42036c01104de 0x26741ba80471ae2 0xa417787970622)) (q (w 0x1a540368803074e 0x9bc420883901ea 0x19740168c671732 0x1e3c5368045160e) (w 0x22843c68b9b15c2 0x319c39580431136 0x37740574029805a 0x11f4372802900fe))) (q (q (w 0x17400c802d18ce 0x3022014c20d0066 0xbc01480338042 0x10e1f389d28053) (w 0x2023c3510001 0xd3c000405d86aa 0x1fe0ee800080db 0x2046c1df0001)) (q (w 0xeec000409b8762 0x28e1858000813b 0x762052c30f0001 0xc2400040a98022) (w 0x2b606c80008157 0x2057c0db0001 0x2c2c00040b3878a 0x2f67228000816b)))) (q (q (q (w 0x205fcc430001 0x3b2400040c19c6a 0x3161b280008187 0x2067c5910001) (w 0x441eb40d19cce 0x356880800081a7 0x206bc2510001 0x3b400040d99c52)) (q (w 0x376560800081b7 0x2066c0cd0001 0xa3c0004085810a 0x39609a800081c7) (w 0x2074c1690001 0x382c00040eb8922 0x3be08e800081db 0x2079c1010001))) (q (q (w 0x48400040f58786 0x3ee6eb800081ef 0x201cc0390001 0x25400040fd843a) (w 0x25600881568003 0x29a008c0110195 0x361a037c67900de 0x6434580a78052)) (q (w 0x3fe2be87f48197 0xa601480191b0d 0x132c3e780a90c41 0x1d4440980630216) (w 0x29240da873b10aa 0x226c44c8ae1156e 0x10c19990091736 0x17ac01689d311be))))) (q (q (q (q (w 0x32c107820d0032 0x18a021c5730052 0x2edc39d88550576 0x2e6c44d88a1156e) (w 0x237c03d89970e56 0x642f5802d13a6 0x15cc0148043041a 0x39c2014c0290d16)) (q (w 0x28d461983591b76 0x2edc57083331172 0xe9444c8a491142 0x402444d8ab70e76) (w 0x2f1c27080fe8087 0x8342f5804316ee 0x22845db8ae10a66 0x22c3ea87d100ca))) (q (q (w 0x226c55b873b074a 0x12d4053808f2012 0x274c1998b9b0b7e 0xb406580190ae6) (w 0x1d4a014c02f0052 0xa32016c5dd07ea 0x1dc395402f8052 0xfdc12b80ec8087)) (q (w 0x19606f80a280c7 0x26c07183f90255 0x1ee34e80d680ef 0x83402ac0550675) (w 0xa421282330052 0xa4034833a8117 0x12c405e40698466 0x39cc07581e5010a)))) (q (q (q (w 0xa41b580030ce2 0xa4034836b00f6 0x8cc36782530116 0x1a601484250006) (w 0x10a03dcacf141d 0xa4198807b0c16 0x2bc03c4043808a 0x8041c580a51266)) (q (w 0x2adc013873b00fe 0xa40018fa31136 0x22c119802920fa 0x31203dc069008a) (w 0x2b842a984431152 0x226c55b873b0716 0xa403d81610e56 0x109403480450116))) (q (q (w 0x107406c40698052 0x4bc029800f1596 0x1bc01c88c300a7 0x37401c406f8cf2) (w 0x5cc04280b880f7 0x3224078825701f6 0xa41068117000a 0x35a042c2330006)) (q (w 0xc40e68677083a 0xa41b580c51cb6 0x5c106408b8006 0x2adc39d838b0116) (w 0x214641872b1136 0x8cc034802900de 0xa4035406f8006 0x3d4049406b80d2)))))) (q (q (q (q (q (w 0x1e54005408581e6 0x1cec157802f074a 0x2b8455b85bf003a 0x3e8c198889b1736) (w 0x1a4014806b010a 0xbe037800b8006 0xa464180110129 0x226c570801d055e)) (q (w 0x188c0148c830e56 0xbc008c0690466 0x1352017c53d00de 0xdc2e780430106) (w 0x1141988c0108ba 0x226c3ce8ab715c2 0xa47d188991492 0x1a400180850122))) (q (q (w 0x1c47084037805e 0x2341108cf5016a 0xcc013806700f2 0x1a401e820d0006) (w 0x15846014003805e 0x276c4cf8b150af6 0x3440e48a1f130e 0x74001836b018a)) (q (w 0x2b8455b8bb70f1e 0x300444d88a10716 0xa401b8c830e56 0xe017804500d2) (w 0x14f400180110016 0x1fc10090f48007 0xa400184248017 0x12001c029000e)))) (q (q (q (w 0x12bc26b400780c6 0xe0c56584d48023 0xc03e401d9ad6 0xbe00183e28053) (w 0xe52019c01906d1 0xde1c485710376 0x1d2021c0190809 0xa401785c70b92)) (q (w 0x6402a8232808b 0x4427d40558086 0x4605f87530b9e 0x11dc00880e10039) (w 0x6c19d40118006 0x15402180190466 0xc02a83df1bba 0x8fa00ec3630037))) (q (q (w 0x134400f804d0912 0x30413885230b5a 0x94074809b0166 0x11c04b9047009e) (w 0x743b6801b0466 0x6c21280290006 0x30fc0448c9a803f 0xf7c02b804103ee)) (q (w 0xc119804b0a4a 0x1b1c0228208804b 0x7ac5648813174e 0x11dc1ef88630f22) (w 0xe2430d80030052 0x36fc02840418006 0xa424483d90082 0x178401a40418006))))) (q (q (q (q (w 0x2c646ec86c70d8a 0x10422485490ea2 0x11dc1c4852b07be 0xa4017848907b2) (w 0x1cc0b180250006 0x7c119804b07f6 0xa4001801b003a 0xc00d8389096e)) (q (w 0xda00fc01b084a 0x6e001801d0036 0xc00d816b003d 0x6c00183d28037) (w 0xe24240896e803b 0x7e0018029003a 0x9600e868b0051 0xbc4588be505f9))) (q (q (w 0x109201ac01d0052 0xde11980db002a 0x2141f2856f0711 0xde0018037000e) (w 0x107406680ef00b1 0x5cc52d86730186 0x12402e80d50cee 0x252c1b883690476)) (q (w 0x1acc2498801100e 0x2ed464d88b11156 0x7dc1388b0f0726 0x6c01b83df0c92) (w 0x7401480030466 0x8cc04080108083 0x2c642e780b68087 0x8cc001800b07be)))) (q (q (q (w 0xc01b84770082 0x5600a8232806f 0x3ccc2e7811309a9 0x9400a83df1936) (w 0x56014800303ee 0xdc00a8003066d 0x2741be8a5a802b 0x10605680f700c2)) (q (w 0x44002825702e5 0x1041b4857b07ca 0xdc00a807b0016 0x14a008c2330006) (w 0x1ec0088c890db6 0xe22008c233002a 0xdc1ca80110ae2 0xfb407c80118006))) (q (q (w 0x7da00ac00303ee 0x2c0134037955e 0x2e00a80210466 0xc06d857506d1) (w 0x44005838902d6 0x16c00440158006 0x1f3c41681e70152 0x7c01f85510c1e)) (q (w 0x541ca84811a1e 0x2edc40f8e53005a 0x22cc455885f1076 0x14b42dc809f1162) (w 0x1974008800b0712 0xbc0148025041e 0x1352004c003003a 0x2ec38e829b0162))))))) (q (q (q (q (q (w 0x155c063810b0b9e 0x1cec5228baf17ca 0x1ffc5708ab70e72 0x39c19a8cc1163e) (w 0x14f4345800907f6 0xc014801d005e 0xc0fb82710066 0x1442005c003006e)) (q (w 0x8443778621089e 0x26476a831d0426 0x1ebc5db82f10c1a 0x22cc455885f1002) (w 0x70417e80351066 0xfbc2958be50ac2 0xfb4004868b07f6 0xa40178003003a))) (q (q (w 0x7dc13883630bd6 0xc23e800b0712 0xc0058389096e 0x19dc1bf800e8017) (w 0x6ac49784b9085e 0x21c0648c890026 0x26c031803900ee 0x6c0058009002e)) (q (w 0x2b6c06b400f8466 0x9641c580310ce6 0x10c23b836b0056 0xda419a800f07be) (w 0x241fd80810032 0x7401480030016 0x1c1b1400f8466 0x3c1b140118016)))) (q (q (q (w 0x2fbc12b80048027 0x2ffc1c584f0800b 0xaf400286b31912 0x74014800907f6) (w 0x162002c0030466 0x19dc070841d00be 0x230c12b8d6b02e6 0x8cc36d82330036)) (q (w 0x5ec12c80b6802b 0xac1c5801500e2 0x141ee801582c6 0x3c00883df0026) (w 0xa4005800907f6 0x8a007c003003a 0x3604d800d1822 0x2c00683dd01f1))) (q (q (w 0xc007816b001e 0x462ec80a0801b 0xc0068389001e 0x3600e802f0052) (w 0x541fd400f882a 0xf7c00283dd0012 0xc00e8029000e 0xcea002c00b001e)) (q (w 0x137c005800d019e 0x1e00180050bb2 0x1400380110711 0xbc0018029003a) (w 0x1400183d8800b 0x2600e8ceb000f 0x33d403885190825 0x1e401381511686))))) (q (q (q (w 0x26c05280af0156 0x101419d8233022e 0xf406780010392 0x1c00481f70912) (w 0x740018025000a 0x1940e1400b8036 0x1b404d80db01ca 0x2c1c484b7000a)) (q (w 0x36001800903ee 0x2cec7e585c901a5 0x1400d8029005e 0x21d407e400f800e) (w 0x40e9800f1166 0xe2400683fb031a 0x7dc24484030016 0x94003801d0012))) (q (w 0x7ac00280030052 0xc002801b0076 0xe80071032 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h43 h44 h50 h52 h58 h59 h61 h63 h64 h107 h110 h114 h123 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473639 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z928,Z4132,Z928,Z928⟩,(R (R Z1586 u91 91) u127 127),(R (R Z2484 u108 108) u110 110)⟩,⟨⟨(R u71 Z302 71),Z3826,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1102 70),(R u44 Z1804 44),(R u50 Z2758 50)⟩,⟨⟨Z565,Z3941,Z565,Z565⟩,(R Z1294 u58 58),Z2005,Z2897⟩,⟨⟨(R u71 Z730 71),Z4023,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1476 u89 89) u125 125),(R u44 (R u43 Z2233 43) 44),Z3321⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨Z981,Z4159,Z981,Z981⟩,Z1628,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3862,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1146 71),Z1860,Z2787⟩,⟨⟨(R Z602 u5 5),Z3961,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u27 Z1347 27) u59 59),Z2049,(R u57 Z2928 57)⟩,⟨⟨Z777,Z4044,Z777,Z777⟩,Z1493,(R Z2301 u61 61),Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1022,(R (R Z1687 u105 105) u113 113),Z2679⟩,⟨⟨Z431,Z3900,Z431,Z431⟩,Z1186,Z1905,(R u63 Z2815 63)⟩,⟨⟨(R u6 Z644 6),Z3981,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,(R u44 Z2121 44),Z3199⟩,⟨⟨(R u65 Z821 65),Z4079,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,Z2341,Z3443⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3780,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1063 6),(R Z1745 u114 114),Z2713⟩,⟨⟨Z472,Z3918,Z472,Z472⟩,Z1215,(R u7 Z1968 7),(R Z2857 u127 127)⟩,⟨⟨(R u7 Z694 7),Z4003,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1421,(R u44 (R u43 Z2172 43) 44),Z3304⟩,⟨⟨Z882,Z4100,Z882,Z882⟩,(R u63 Z1538 63),(R u63 (R u43 Z2401 43) 63),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z948 u91 91),Z4137,(R Z948 u91 91),(R Z948 u91 91)⟩,(R Z1610 u64 64),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u71 Z310 71),Z3830,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1113 7),Z1828,Z2762⟩,⟨⟨(R Z575 u108 108),Z3945,(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R Z1317 u89 89) u122 122),Z2019,Z2902⟩,⟨⟨Z745,Z4028,Z745,Z745⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2237 44),Z3328⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3645,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z994,Z4165,Z994,Z994⟩,Z1634,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u1 Z376 1),Z3868,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1153 71),(R Z1875 u5 5),(R Z2800 u114 114)⟩,⟨⟨Z616,Z3967,Z616,Z616⟩,(R u27 Z1377 27),Z2061,Z3052⟩,⟨⟨Z786,Z4050,Z786,Z786⟩,Z1499,(R (R Z2324 u105 105) u110 110),Z3384⟩⟩,⟨⟨⟨Z187,Z3737,Z187,Z187⟩,Z1032,(R u50 Z1701 50),Z2683⟩,⟨⟨Z443,Z3904,Z443,Z443⟩,Z1193,(R u6 Z1920 6),(R u63 Z2823 63)⟩,⟨⟨(R u6 Z651 6),Z3987,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1393,(R u44 Z2128 44),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z845,Z4085,Z845,Z845⟩,Z1522,Z2348,Z3470⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3787,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),(R u43 Z1760 43),(R Z2725 u61 61)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3924,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u57 Z1226 57),(R u7 Z1977 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4007,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1425 u91 91),(R u43 Z2181 43),Z3308⟩,⟨⟨(R Z896 u114 114),Z4107,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u63 Z1543 63),(R (R Z2434 u107 107) u127 127),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3599,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z953,Z4143,Z953,Z953⟩,Z1618,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3839,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1124 7),Z1844,Z2767⟩,⟨⟨(R Z579 u108 108),Z3951,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1321 u122 122),Z2033,Z2906⟩,⟨⟨Z758,Z4034,Z758,Z758⟩,Z1484,(R u44 Z2241 44),Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3670,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z999,Z1638,(R u123 Z2625 123)⟩,⟨⟨Z391,Z3876,Z391,Z391⟩,Z1163,Z1884,(R Z2805 u114 114)⟩,⟨⟨Z625,Z3971,Z625,Z625⟩,(R u27 Z1381 27),(R u57 Z2074 57),(R u123 Z3087 123)⟩,⟨⟨(R u1 Z795 1),Z4055,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1508,(R (R Z2328 u105 105) u125 125),Z3390⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3746,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1039,Z1715,Z2693⟩,⟨⟨Z454,Z3908,Z454,Z454⟩,Z1200,(R u70 Z1935 70),Z2835⟩,⟨⟨(R u70 Z667 70),Z3991,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1413,(R Z2142 u58 58),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z856,Z4090,Z856,Z856⟩,Z1528,(R u63 Z2385 63),Z3491⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3801,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1086 70),Z1775,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3930,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u57 Z1234 57),(R u71 Z1993 71),Z2887⟩,⟨⟨(R u71 Z714 71),Z4011,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1450 u61 61),(R u44 (R u43 Z2225 43) 44),(R Z3312 u127 127)⟩,⟨⟨Z902,Z4111,Z902,Z902⟩,(R u63 Z1550 63),Z2450,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z976 u52 52),Z4154,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1623,(R u50 Z2551 50)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3858,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1130 7),(R Z1849 u108 108),Z2777⟩,⟨⟨Z590,Z3955,Z590,Z590⟩,(R u27 Z1339 27),Z2042,Z2910⟩,⟨⟨Z769,Z4039,Z769,Z769⟩,Z1488,Z2280,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3708,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1003,(R u1 Z1656 1),Z2639⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3881,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1176,Z1892,Z2809⟩,⟨⟨(R u6 Z635 6),Z3975,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1385 27),(R u57 Z2081 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4060,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1512,Z2335,Z3413⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3763,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1048,Z1730,(R Z2697 u114 114)⟩,⟨⟨Z463,Z3914,Z463,Z463⟩,Z1210,(R u70 Z1947 70),Z2844⟩,⟨⟨(R Z682 u110 110),Z3997,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1417,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨Z866,Z4096,Z866,Z866⟩,Z1532,(R u63 (R u43 Z2394 43) 63),Z3508⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3818,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),(R Z1797 u107 107),Z2753⟩,⟨⟨(R u44 Z534 44),Z3934,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1281,(R u71 Z2000 71),Z2892⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,(R u44 (R u43 Z2229 43) 44),Z3317⟩,⟨⟨(R u27 Z913 27),Z4118,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1563,Z2471,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z931,Z4134,Z931,Z931⟩,Z1587,(R Z2485 u110 110)⟩,⟨⟨(R u71 Z303 71),Z3827,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1103 70),(R u44 Z1810 44),(R u50 Z2759 50)⟩,⟨⟨Z567,Z3942,Z567,Z567⟩,(R Z1295 u58 58),Z2011,Z2899⟩,⟨⟨(R u71 Z732 71),Z4024,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2234 44),Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3633,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z984,Z4160,Z984,Z984⟩,Z1629,Z2594⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3863,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1148 71),Z1863,Z2788⟩,⟨⟨Z609,Z3962,Z609,Z609⟩,(R (R u27 Z1348 27) u59 59),Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z778,Z4045,Z778,Z778⟩,Z1494,(R Z2302 u61 61),Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3724,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1025 u5 5),Z1693,Z2680⟩,⟨⟨Z433,Z3901,Z433,Z433⟩,Z1187,(R u6 Z1912 6),(R u63 Z2817 63)⟩,⟨⟨(R u6 Z647 6),Z3982,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1390,Z2122,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4081,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1518,Z2343,Z3445⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3783,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1067 6),Z1746,Z2716⟩,⟨⟨Z474,Z3921,Z474,Z474⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1973 7),(R Z2858 u127 127)⟩,⟨⟨(R u7 Z695 7),Z4004,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1422 u91 91),(R u44 (R u43 Z2175 43) 44),Z3305⟩,⟨⟨Z892,Z4102,Z892,Z892⟩,(R u27 Z1539 27),Z2410,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3593,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z949 u91 91),Z4138,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1612 u64 64),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 Z311 71),Z3833,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),Z1829,(R u50 Z2764 50)⟩,⟨⟨(R Z576 u108 108),Z3946,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R Z1318 u89 89) u122 122),Z2023,Z2903⟩,⟨⟨Z749,Z4029,Z749,Z749⟩,Z1481,(R u44 Z2238 44),Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3661,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z995,Z1635,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u1 Z377 1),Z3873,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1155 71),Z1880,(R Z2801 u114 114)⟩,⟨⟨Z618,Z3968,Z618,Z618⟩,(R u27 Z1378 27),(R u57 (R u43 Z2067 43) 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z787,Z4051,Z787,Z787⟩,Z1500,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3385⟩⟩,⟨⟨⟨Z188,Z3739,Z188,Z188⟩,Z1034,(R u50 Z1705 50),Z2690⟩,⟨⟨Z448,Z3905,Z448,Z448⟩,Z1194,(R u6 Z1923 6),(R u63 Z2824 63)⟩,⟨⟨(R u6 Z653 6),Z3988,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1394,(R u44 Z2130 44),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z847,Z4086,Z847,Z847⟩,Z1523,Z2351,Z3472⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3789,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),(R u43 Z1763 43),Z2729⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3927,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1978 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4008,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1426 u91 91),(R u43 Z2183 43),Z3309⟩,⟨⟨(R Z897 u114 114),Z4108,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u63 Z1544 63),Z2435,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,Z4144,Z956,Z956⟩,Z1619,(R u57 Z2503 57)⟩,⟨⟨Z315,Z3840,Z315,Z315⟩,(R u7 Z1126 7),(R Z1846 u108 108),Z2768⟩,⟨⟨Z580,Z3952,Z580,Z580⟩,(R u27 Z1325 27),Z2034,Z2907⟩,⟨⟨Z760,Z4035,Z760,Z760⟩,Z1485,(R u44 Z2242 44),Z3341⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,Z1000,Z1639,(R u123 Z2629 123)⟩,⟨⟨(R u65 Z396 65),Z3877,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1168,Z1886,Z2806⟩,⟨⟨(R Z627 u69 69),Z3972,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1382 27),(R u57 (R u43 Z2076 43) 57),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u1 Z798 1),Z4057,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1509,Z2330,Z3403⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3749,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1041,Z1720,(R Z2694 u114 114)⟩,⟨⟨Z457,Z3911,Z457,Z457⟩,Z1202,(R u70 Z1938 70),Z2836⟩,⟨⟨(R u70 Z670 70),Z3992,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1414,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u50 Z858 50),Z4091,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1529,(R u63 (R u43 Z2388 43) 63),Z3500⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3803,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1089 70),Z1778,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3931,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1269,(R u71 Z1994 71),Z2888⟩,⟨⟨(R u71 Z717 71),Z4012,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1451 u61 61),(R u44 (R u43 Z2226 43) 44),(R Z3313 u127 127)⟩,⟨⟨(R u27 Z903 27),Z4114,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u63 (R u27 Z1552 27) 63),(R Z2459 u64 64),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z977 u52 52),Z4155,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1625,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3859,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1139 71),(R Z1850 u108 108),Z2781⟩,⟨⟨Z596,Z3956,Z596,Z596⟩,(R (R u27 Z1344 27) u59 59),Z2043,Z2911⟩,⟨⟨Z771,Z4040,Z771,Z771⟩,Z1490,Z2283,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3710,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1004,(R u65 Z1670 65),(R u123 Z2640 123)⟩,⟨⟨Z421,Z3896,Z421,Z421⟩,Z1178,Z1895,Z2810⟩,⟨⟨(R u6 Z638 6),Z3976,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1386,(R u57 Z2083 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z808 1),Z4061,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1513,Z2336,Z3415⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3775,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1051 u69 69),(R Z1742 u114 114),(R Z2699 u114 114)⟩,⟨⟨Z466,Z3915,Z466,Z466⟩,Z1212,(R u70 Z1950 70),Z2845⟩,⟨⟨Z686,Z3998,Z686,Z686⟩,Z1418,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3301⟩,⟨⟨Z872,Z4097,Z872,Z872⟩,Z1533,(R u63 Z2396 63),Z3509⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3823,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1097 70),(R Z1798 u107 107),(R u50 Z2754 50)⟩,⟨⟨Z538,Z3935,Z538,Z538⟩,(R Z1291 u58 58),(R u71 Z2002 71),Z2893⟩,⟨⟨(R u71 Z726 71),Z4019,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,(R u44 (R u43 Z2230 43) 44),Z3318⟩,⟨⟨(R u27 Z916 27),Z4119,(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R Z1582 u91 91) u127 127),Z2481,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z937,Z4135,Z937,Z937⟩,Z1589,(R Z2486 u108 108)⟩,⟨⟨(R u71 Z308 71),Z3828,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1105,Z1812,(R u50 Z2760 50)⟩,⟨⟨Z570,Z3943,Z570,Z570⟩,Z1307,Z2014,Z2900⟩,⟨⟨Z735,Z4026,Z735,Z735⟩,(R Z1478 u125 125),(R u44 Z2235 44),Z3325⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3635,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z986,Z4162,Z986,Z986⟩,Z1630,Z2606⟩,⟨⟨Z368,Z3864,Z368,Z368⟩,(R u71 Z1150 71),Z1869,Z2793⟩,⟨⟨Z610,Z3963,Z610,Z610⟩,Z1375,Z2054,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z781,Z4046,Z781,Z781⟩,Z1496,Z2317,Z3380⟩⟩,⟨⟨⟨Z161,Z3733,Z161,Z161⟩,(R Z1027 u5 5),(R u50 Z1696 50),Z2681⟩,⟨⟨Z437,Z3902,Z437,Z437⟩,Z1189,(R u6 Z1914 6),(R u63 Z2820 63)⟩,⟨⟨(R u6 Z648 6),Z3983,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1391,Z2124,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4082,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1519,Z2345,Z3446⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3784,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1069 6),Z1749,(R Z2721 u61 61)⟩,⟨⟨(R u27 Z480 27),Z3922,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1223 57),(R u7 Z1974 7),Z2859⟩,⟨⟨(R u7 Z697 7),Z4005,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1423 u91 91),(R u44 (R u43 Z2177 43) 44),Z3306⟩,⟨⟨(R Z894 u114 114),Z4104,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u27 Z1540 27),Z2412,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z950 u91 91),Z4141,(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1613 u64 64),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u71 Z312 71),Z3835,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1118 7),Z1837,(R u50 Z2765 50)⟩,⟨⟨(R Z577 u108 108),Z3947,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R Z1319 u89 89) u122 122),Z2025,Z2904⟩,⟨⟨Z751,Z4030,Z751,Z751⟩,Z1482,(R u44 Z2239 44),Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3663,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z996,Z1636,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u1 Z379 1),Z3874,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),Z1881,(R Z2802 u114 114)⟩,⟨⟨Z619,Z3969,Z619,Z619⟩,(R u27 Z1379 27),(R u57 Z2070 57),(R u123 Z3083 123)⟩,⟨⟨Z789,Z4052,Z789,Z789⟩,Z1502,(R (R Z2326 u110 110) u125 125),Z3386⟩⟩,⟨⟨⟨Z189,Z3742,Z189,Z189⟩,Z1035,(R u50 Z1707 50),Z2691⟩,⟨⟨Z450,Z3906,Z450,Z450⟩,Z1196,(R u6 Z1924 6),Z2829⟩,⟨⟨(R u70 Z661 70),Z3989,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R u44 Z2132 44),(R u63 Z3231 63)⟩,⟨⟨(R u50 Z849 50),Z4087,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1525,Z2355,Z3479⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3791,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1076 6),Z1769,Z2736⟩,⟨⟨Z501,Z3928,Z501,Z501⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1988 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4009,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,(R (R u43 Z2196 43) u59 59),Z3310⟩,⟨⟨Z898,Z4109,Z898,Z898⟩,(R u63 (R u27 Z1547 27) 63),(R u44 Z2436 44),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z973 u52 52),Z4145,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1620,(R u57 Z2505 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3841,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1127 7),(R Z1847 u108 108),(R u50 Z2770 50)⟩,⟨⟨Z583,Z3953,Z583,Z583⟩,(R u27 Z1328 27),Z2038,Z2908⟩,⟨⟨Z761,Z4036,Z761,Z761⟩,Z1486,(R u44 Z2243 44),Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3690,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1001,(R u1 Z1647 1),(R u123 Z2637 123)⟩,⟨⟨(R u65 Z399 65),Z3878,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1172,Z1889,Z2807⟩,⟨⟨(R Z628 u69 69),Z3973,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1383 27),(R u57 (R u43 Z2078 43) 57),Z3158⟩,⟨⟨(R u1 Z800 1),Z4058,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1510,Z2332,Z3407⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3756,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1043,Z1721,(R Z2695 u114 114)⟩,⟨⟨Z459,Z3912,Z459,Z459⟩,Z1204,(R u70 Z1941 70),Z2838⟩,⟨⟨(R u70 Z673 70),Z3993,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1415,(R (R (R Z2165 u105 105) u108 108) u110 110),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u50 Z860 50),Z4093,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1530,(R u63 Z2390 63),Z3501⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3806,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1091 70),(R Z1794 u107 107),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z527,Z3932,Z527,Z527⟩,Z1274,(R u71 Z1997 71),Z2890⟩,⟨⟨(R u71 Z720 71),Z4015,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1453 u61 61),(R u44 (R u43 Z2227 43) 44),(R Z3314 u127 127)⟩,⟨⟨Z905,Z4115,Z905,Z905⟩,(R u63 (R u27 Z1553 27) 63),Z2469,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z978,Z4156,Z978,Z978⟩,Z1626,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3860,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1142 71),(R Z1851 u108 108),Z2782⟩,⟨⟨Z599,Z3957,Z599,Z599⟩,(R (R u27 Z1345 27) u59 59),Z2045,(R u57 Z2926 57)⟩,⟨⟨Z772,Z4042,Z772,Z772⟩,Z1491,(R Z2297 u61 61),Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3716,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1013,(R u65 Z1673 65),(R Z2643 u113 113)⟩,⟨⟨Z424,Z3897,Z424,Z424⟩,Z1181,(R Z1900 u69 69),(R u63 Z2811 63)⟩,⟨⟨(R u6 Z641 6),Z3979,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1387,Z2117,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4077,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1514,Z2337,Z3417⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3776,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1053 u69 69),(R Z1743 u114 114),Z2700⟩,⟨⟨Z468,Z3916,Z468,Z468⟩,Z1213,(R Z1952 u110 110),(R Z2853 u127 127)⟩,⟨⟨(R u7 Z688 7),Z3999,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1419,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3302⟩,⟨⟨Z873,Z4098,Z873,Z873⟩,Z1534,(R u63 Z2398 63),Z3510⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3824,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1099 70),Z1799,Z2755⟩,⟨⟨(R u44 Z540 44),Z3936,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1292 u58 58),(R u71 Z2003 71),Z2895⟩,⟨⟨(R u71 Z727 71),Z4020,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,(R u44 (R u43 Z2231 43) 44),Z3319⟩,⟨⟨Z921,Z4120,Z921,Z921⟩,(R (R Z1583 u91 91) u127 127),(R (R Z2482 u108 108) u110 110),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z945 u91 91),Z4136,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1609 u64 64),(R (R Z2487 u108 108) u110 110)⟩,⟨⟨(R u71 Z309 71),Z3829,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1110,(R u44 Z1814 44),Z2761⟩,⟨⟨Z574,Z3944,Z574,Z574⟩,Z1312,Z2017,Z2901⟩,⟨⟨Z739,Z4027,Z739,Z739⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2236 44),Z3327⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3641,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z990,Z4163,Z990,Z990⟩,Z1633,Z2613⟩,⟨⟨(R u1 Z373 1),Z3866,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1152 71),(R Z1874 u5 5),Z2794⟩,⟨⟨Z612,Z3964,Z612,Z612⟩,(R u27 Z1376 27),Z2060,(R (R u123 (R (R Z3050 u91 91) u107 107) 123) u127 127)⟩,⟨⟨Z784,Z4049,Z784,Z784⟩,Z1497,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3382⟩⟩,⟨⟨⟨Z163,Z3735,Z163,Z163⟩,(R Z1028 u5 5),(R u50 Z1699 50),Z2682⟩,⟨⟨Z440,Z3903,Z440,Z440⟩,Z1191,(R u6 Z1915 6),(R u63 Z2821 63)⟩,⟨⟨(R u6 Z650 6),Z3984,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1392,Z2126,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4084,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1520,Z2346,Z3469⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3786,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),(R u43 Z1754 43),(R Z2722 u61 61)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3923,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u57 Z1225 57),(R u7 Z1976 7),Z2862⟩,⟨⟨(R u7 Z700 7),Z4006,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1424 u91 91),(R u44 (R u43 Z2179 43) 44),Z3307⟩,⟨⟨(R Z895 u114 114),Z4105,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u63 (R u27 Z1541 27) 63),(R (R Z2433 u107 107) u127 127),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3598,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,Z4142,Z951,Z951⟩,Z1616,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 Z313 71),Z3837,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1120 7),Z1841,(R u50 Z2766 50)⟩,⟨⟨(R Z578 u108 108),Z3948,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1320 u89 89) u122 122),Z2028,Z2905⟩,⟨⟨Z755,Z4032,Z755,Z755⟩,Z1483,(R u44 Z2240 44),Z3335⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3668,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z998,Z1637,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u1 Z386 1),Z3875,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1158,Z1883,(R Z2804 u114 114)⟩,⟨⟨Z622,Z3970,Z622,Z622⟩,(R u27 Z1380 27),(R u57 Z2072 57),(R u123 Z3085 123)⟩,⟨⟨Z792,Z4054,Z792,Z792⟩,Z1505,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3388⟩⟩,⟨⟨⟨Z190,Z3743,Z190,Z190⟩,Z1037,(R u50 Z1710 50),Z2692⟩,⟨⟨Z451,Z3907,Z451,Z451⟩,Z1198,(R u6 Z1925 6),Z2833⟩,⟨⟨(R u70 Z664 70),Z3990,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1412,Z2135,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u50 Z854 50),Z4088,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1526,Z2382,Z3489⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3792,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1077 6),Z1773,Z2742⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3929,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1991 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4010,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1430,(R u44 (R u43 Z2224 43) 44),(R Z3311 u127 127)⟩,⟨⟨(R u27 Z900 27),Z4110,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u63 Z1549 63),Z2437,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z975 u52 52),Z4153,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1621,(R u50 Z2548 50)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3854,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1129 7),Z1848,(R u50 Z2771 50)⟩,⟨⟨Z586,Z3954,Z586,Z586⟩,(R u27 Z1330 27),Z2039,Z2909⟩,⟨⟨Z768,Z4037,Z768,Z768⟩,Z1487,Z2276,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,(R u1 Z1653 1),(R u123 Z2638 123)⟩,⟨⟨(R u65 Z405 65),Z3879,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1174,Z1890,(R u63 Z2808 63)⟩,⟨⟨Z633,Z3974,Z633,Z633⟩,(R u27 Z1384 27),(R u57 (R u43 Z2080 43) 57),Z3178⟩,⟨⟨(R u1 Z804 1),Z4059,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1511,Z2334,Z3412⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3762,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1045,Z1724,(R Z2696 u114 114)⟩,⟨⟨Z460,Z3913,Z460,Z460⟩,Z1207,(R u70 Z1944 70),Z2839⟩,⟨⟨(R u70 Z676 70),Z3994,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨(R u50 Z863 50),Z4094,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1531,(R u63 Z2392 63),Z3505⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3817,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1093 70),(R Z1796 u107 107),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z532,Z3933,Z532,Z532⟩,Z1280,(R u71 Z1999 71),Z2891⟩,⟨⟨(R u71 Z721 71),Z4016,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1454 u61 61),(R u44 (R u43 Z2228 43) 44),(R Z3315 u127 127)⟩,⟨⟨(R u27 Z907 27),Z4117,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1562,Z2470,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3620,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z979,Z4158,Z979,Z979⟩,Z1627,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3861,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1144 71),Z1852,Z2783⟩,⟨⟨(R Z601 u5 5),Z3958,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u27 Z1346 27) u59 59),Z2048,(R u57 Z2927 57)⟩,⟨⟨Z775,Z4043,Z775,Z775⟩,Z1492,(R Z2299 u61 61),Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3718,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1019,(R u65 Z1679 65),Z2678⟩,⟨⟨Z427,Z3899,Z427,Z427⟩,Z1184,(R Z1901 u69 69),(R u63 Z2814 63)⟩,⟨⟨(R u6 Z642 6),Z3980,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1388,(R u44 Z2119 44),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z814,Z4078,Z814,Z814⟩,Z1516,Z2339,Z3441⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3778,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1057,(R Z1744 u114 114),Z2707⟩,⟨⟨Z469,Z3917,Z469,Z469⟩,Z1214,(R u7 Z1967 7),(R Z2854 u127 127)⟩,⟨⟨(R u7 Z691 7),Z4000,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1420,(R u44 (R u43 Z2171 43) 44),Z3303⟩,⟨⟨Z876,Z4099,Z876,Z876⟩,(R u27 Z1535 27),(R u63 (R u43 Z2399 43) 63),Z3512⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3825,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1100 70),(R u44 Z1801 44),Z2756⟩,⟨⟨(R u44 Z543 44),Z3939,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1293 u58 58),(R u71 Z2004 71),Z2896⟩,⟨⟨(R u71 Z729 71),Z4021,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R u44 (R u43 Z2232 43) 44),Z3320⟩,⟨⟨Z925,Z4121,Z925,Z925⟩,(R (R Z1585 u91 91) u127 127),(R (R Z2483 u108 108) u110 110),Z3574⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
