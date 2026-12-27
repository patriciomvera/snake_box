import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138555109113976) (lf 286739) (lf 286739)) (lf 11879702695) (lf 7315628109) (lf 139104060407996)) (node (lf 100065759912082) (lf 66524279119913) (lf 5570617367) (lf 3277083)) (node (lf 6375858207) (lf 9298023808194401697964) (lf 139652943790238) (lf 3514795)) (node (lf 819750800968704162) (lf 117111747322053) (lf 1639370194860736556) (lf 116560312827956))) (node (node (lf 1679533) (lf 106114751783081) (lf 6375989323) (lf 2072825)) (node (lf 119307280490633) (lf 136901614280873) (lf 12765570287955624935450) (lf 3522869)) (node (lf 4362346521) (lf 69823216672799) (lf 61029942616135) (lf 3424633)) (node (lf 8560118009301034123428) (lf 127007486173379) (lf 13503516619794991923246) (lf 138550679928886))) (node (node (lf 10403094675) (lf 837769598329962642) (lf 1712209) (lf 3482023)) (node (lf 120407194820755) (lf 12819325099) (lf 6241820749) (lf 3522881)) (node (lf 11476967587) (lf 9371810785588751548590) (lf 66527500509225) (lf 3441023)) (node (lf 129205167022243) (lf 128107668906183) (lf 140203773452463) (lf 128655746220096))) (node (node (lf 99516339658901) (lf 1396149973036613654) (lf 6107586627) (lf 3326223)) (node (lf 12684861595) (lf 68723839311901) (lf 1826911) (lf 3424597)) (node (lf 30239321546787) (lf 5570601027) (lf 59930565173291) (lf 139648178307096)) (node (lf 11879686309) (lf 129206375243971) (lf 25233924200) (lf 138552693194836)))) (node (node (node (lf 1597587) (lf 16040452267) (lf 15906480331) (lf 210015244632126)) (node (lf 13745439023113) (lf 66524816023577) (lf 188021991850006) (lf 3227941)) (node (lf 14966595743) (lf 1564735) (lf 193520355475536) (lf 3391851)) (node (lf 89464347826474012186542088) (lf 116561924391109) (lf 139104127639757) (lf 136351522422836))) (node (node (lf 1433759) (lf 11879686313) (lf 7449862223) (lf 139654890193088)) (node (lf 7969822190145161576596) (lf 136902151184537) (lf 121510733373595) (lf 3506487)) (node (lf 106113677893785) (lf 106115691372719) (lf 128108608413863) (lf 3539321)) (node (lf 8560118009301034107016) (lf 1646665) (lf 16040943791) (lf 116560715481146))) (node (node (lf 1269907) (lf 1387141674337476628) (lf 114912858317001) (lf 3227913)) (node (lf 2214830107) (lf 855787295844155546) (lf 8389369885) (lf 3342661)) (node (lf 1400995) (lf 9371806279240076607646) (lf 136904835915977) (lf 92369177608216)) (node (lf 1053944579064422562) (lf 128107668906181) (lf 16040927409) (lf 116561655005256))) (node (node (lf 810733705035423890) (lf 31339772813337) (lf 1531274456545771588) (lf 3227925)) (node (lf 12684861589) (lf 106115557187765) (lf 1040479) (lf 3424599)) (node (lf 10847144912193109426215) (lf 13356277955) (lf 13355938164155175485482) (lf 105564391079976)) (node (lf 8707709976289488486564) (lf 129207314800843) (lf 206716307046456) (lf 136354072559706)))) (node (node (node (lf 145138219417609) (lf 8781505959783715651750) (lf 14832738501) (lf 17114718399)) (node (lf 10330428900450345598984) (lf 136901614297269) (lf 136903762026649) (lf 3195179)) (node (lf 12819095703) (lf 35738356211743) (lf 7181492323) (lf 3309935)) (node (lf 101716168335525) (lf 56630151028807) (lf 1957999) (lf 105565330604086))) (node (node (lf 1204243) (lf 1532085) (lf 16040730831) (lf 3219847)) (node (lf 1269787) (lf 1531963) (lf 999920078253801626) (lf 3440955)) (node (lf 2617548835) (lf 105015911309487) (lf 1071984270166769830) (lf 3391869)) (node (lf 10994736874783114616866) (lf 12101532530700077023300) (lf 17114718415) (lf 136351925076026))) (node (node (lf 46732801155093) (lf 12148056213) (lf 114912791199944) (lf 3260685)) (node (lf 2214830101) (lf 68723839311931) (lf 139103053766869) (lf 3457353)) (node (lf 1315075283132653602) (lf 35738356228129) (lf 16712016041) (lf 105563317338136)) (node (lf 7315234859) (lf 8560226109437932765320) (lf 1941713) (lf 136352864600136))) (node (node (lf 3691192343) (lf 66524816023607) (lf 119311307415701) (lf 3277079)) (node (lf 1302559) (lf 139100906021037) (lf 8523604059) (lf 3391835)) (node (lf 127004935774371) (lf 1613893) (lf 130857723322570) (lf 126455112319016)) (node (lf 4228259887) (lf 5436448843) (lf 2072701) (lf 1917034)))) (node (node (node (lf 13423149193) (lf 1369129474381430828) (lf 1695823) (lf 2089213)) (node (lf 119307817394327) (lf 136901614297241) (lf 1794139) (lf 3309873)) (node (lf 1318945) (lf 69823216705591) (lf 7181459491) (lf 3424627)) (node (lf 128105521160359) (lf 12027736546106405347394) (lf 69826438324303) (lf 1490998))) (node (node (lf 1812127763) (lf 1499299) (lf 14966972615) (lf 3326211)) (node (lf 102815008792731) (lf 1414163272302936090) (lf 6241869909) (lf 3375425)) (node (lf 6644097059) (lf 140200551866527) (lf 1908841) (lf 3539325)) (node (lf 129204227498147) (lf 128106595147973) (lf 131407411994799) (lf 116561118134336))) (node (node (lf 99516071190675) (lf 34638441930775) (lf 5704933395) (lf 3211535)) (node (lf 6241361941) (lf 68723570860061) (lf 139103053717709) (lf 3178833)) (node (lf 94569275629730) (lf 11806208974138999439392) (lf 1925227) (lf 1245208)) (node (lf 11879686315) (lf 1663051) (lf 1071986469257216176) (lf 1736788))) (node (node (lf 87421443301523) (lf 35737953542185) (lf 120960776315028) (lf 3522841)) (node (lf 6375612447) (lf 139101174472885) (lf 140202699612367) (lf 3375457)) (node (lf 100617059360931) (lf 1459212463857246274) (lf 130857655943338) (lf 100067638165556)) (node (lf 7449468971) (lf 6241787981) (lf 208915598639164) (lf 136354877866086))))) (node (node (node (node (node (lf 548883) (lf 139654620758136) (lf 548883) (lf 548883)) (lf 12819243183) (lf 14027432139) (lf 2089087)) (node (lf 100066162565266) (lf 66524279119897) (lf 6375923735) (lf 3178785)) (node (lf 10805829787) (lf 9298023808194401697948) (lf 139652943691934) (lf 3359079)) (node (lf 1035927981531652258) (lf 112163609419970) (lf 16980484331) (lf 119858847760436))) (node (node (lf 13691617436) (lf 11879702697) (lf 7449731147) (lf 16980582593)) (node (lf 119309428007061) (lf 136901614280857) (lf 12765561280206010400794) (lf 3359031)) (node (lf 10625612834976808796184) (lf 106115691405487) (lf 13208364209916567371846) (lf 3449251)) (node (lf 8560081976655523119240) (lf 113263121064130) (lf 16040943847) (lf 139650191573046))) (node (node (lf 1220755) (lf 1482805) (lf 5436465225) (lf 3514795)) (node (lf 120409073901723) (lf 12819325083) (lf 8389369941) (lf 3547567)) (node (lf 1351843) (lf 9371810785588751548574) (lf 16712016103) (lf 3473791)) (node (lf 837765199746654370) (lf 119311039013061) (lf 9372022478413690945710) (lf 136352327729216))) (node (node (lf 117108525703317) (lf 855785096552431766) (lf 6107586579) (lf 3424531)) (node (lf 14832345243) (lf 68723570810925) (lf 778331) (lf 3490133)) (node (lf 56628540153895) (lf 6644342851) (lf 61030076801099) (lf 98967321215016)) (node (lf 12684992677) (lf 129207314784459) (lf 206716307046456) (lf 139652204838996)))) (node (node (node (lf 1597603) (lf 12819226791) (lf 14027432133) (lf 210015244501054)) (node (lf 31338296188951) (lf 66524279021593) (lf 188022797156374) (lf 3162407)) (node (lf 10671579287) (lf 35738356244535) (lf 193520355475488) (lf 3309933)) (node (lf 89464347826477860678582280) (lf 1630279) (lf 139104127639725) (lf 138550545711156))) (node (node (lf 1695903) (lf 12953460909) (lf 14027448523) (lf 3162371)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 122610245001371) (lf 3178809)) (node (lf 105563922088092) (lf 106115691372703) (lf 131407143297191) (lf 3187075)) (node (lf 58827026554915) (lf 44535120453701) (lf 17114718439) (lf 1523770))) (node (node (lf 1220629) (lf 1387139475112755220) (lf 14027448525) (lf 3178765)) (node (lf 1946378261) (lf 1548349) (lf 68725718556749) (lf 3162439)) (node (lf 1351717) (lf 1581121) (lf 136904835915945) (lf 98966247473176)) (node (lf 1417261) (lf 128106595131529) (lf 1958097) (lf 119860189937736))) (node (node (lf 954862087519248530) (lf 66524279136309) (lf 1531274456545771540) (lf 3277077)) (node (lf 14832345237) (lf 106115557187757) (lf 778271) (lf 3490135)) (node (lf 10847144912193109418018) (lf 13624713411) (lf 131407546245323) (lf 116559507521576)) (node (lf 1433647) (lf 129207314768067) (lf 16712016089) (lf 138553095848026)))) (node (node (node (lf 110512261243017) (lf 1450033) (lf 15906480325) (lf 17114587327)) (node (lf 10330428900450345582600) (lf 106115288719529) (lf 136903761928345) (lf 3260715)) (node (lf 14966579351) (lf 69823350956087) (lf 6913024067) (lf 3482023)) (node (lf 128104447402149) (lf 6912811079) (lf 69826438324327) (lf 109963377180726))) (node (node (lf 1543675923) (lf 1482915) (lf 13893198023) (lf 3227907)) (node (lf 50031738707987) (lf 11584834534455803985946) (lf 120960977551514) (lf 3522875)) (node (lf 2885984291) (lf 105015911309471) (lf 127558852591782) (lf 3416479)) (node (lf 96218878664867) (lf 12101424440460528091144) (lf 17114718383) (lf 138550948364346))) (node (node (lf 10182836931263069331474) (lf 103915996881045) (lf 696403) (lf 3293453)) (node (lf 4093911069) (lf 33539064504365) (lf 121510733455517) (lf 3162443)) (node (lf 99517145063587) (lf 35738222010401) (lf 15638012073) (lf 109961363914776)) (node (lf 7315267629) (lf 8560262138234951729288) (lf 1941681) (lf 138551887888456))) (node (node (lf 3691175955) (lf 31339772715033) (lf 121510330671253) (lf 3375385)) (node (lf 2214846491) (lf 139100906021021) (lf 69825364451359) (lf 3440987)) (node (lf 100617059377319) (lf 46734143692867) (lf 130857723322538) (lf 136350717116456)) (node (lf 7449485359) (lf 6241755211) (lf 68726792364093) (lf 2031736)))) (node (node (node (lf 147339658756124) (lf 97318524526761) (lf 5436465223) (lf 2089209)) (node (lf 119309428007063) (lf 106115288703145) (lf 51133398278171) (lf 3375413)) (node (lf 2214846489) (lf 69823216705583) (lf 1892455) (lf 3252619)) (node (lf 128104447402121) (lf 113812943986883) (lf 69826438324271) (lf 126456051843126))) (node (node (lf 5570224147) (lf 1499283) (lf 16040714439) (lf 3350935)) (node (lf 120407194837147) (lf 12819341499) (lf 8389369947) (lf 3408193)) (node (lf 6644129827) (lf 140200551833775) (lf 66527500755017) (lf 3359103)) (node (lf 129205167038635) (lf 110514274869385) (lf 140203773485263) (lf 119859653066816))) (node (node (lf 117108257235091) (lf 1396149973103861798) (lf 745555) (lf 3244303)) (node (lf 6241624093) (lf 35738221977629) (lf 139103053717661) (lf 3211601)) (node (lf 98967322140834) (lf 106115557105825) (lf 61030211084387) (lf 126454038577176)) (node (lf 11611234469) (lf 12175256455500821782594) (lf 811091) (lf 126458065109076))) (node (node (lf 100615582834835) (lf 35737953542169) (lf 118761551593620) (lf 3162395)) (node (lf 2080595991) (lf 139100905971885) (lf 140202699612319) (lf 3408225)) (node (lf 127005338427555) (lf 112713432342723) (lf 1941613) (lf 102266661453876)) (node (lf 4228243495) (lf 7315529805) (lf 1711436585126035516) (lf 138553901154406))))) (node (node (node (node (node (lf 141841429446674) (lf 139654889193596) (lf 141841429446674) (lf 141841429446674)) (lf 11745452199) (lf 13758980293) (lf 69826438225983)) (node (lf 1253401) (lf 35737953443865) (lf 188022797254726) (lf 3277089)) (node (lf 10805829783) (lf 9298023808194401632412) (lf 6376103969) (lf 3424615)) (node (lf 1384489) (lf 116561655931074) (lf 15906726093) (lf 1474612))) (node (node (lf 647199) (lf 12953460911) (lf 6375989319) (lf 2072769)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 122610379350219) (lf 3408183)) (node (lf 88521357631641) (lf 106115691405471) (lf 13208364209916567371814) (lf 3473785)) (node (lf 8560118005452542083208) (lf 126457663258823) (lf 17114718443) (lf 105565599039546))) (node (node (lf 10403111059) (lf 33538930286629) (lf 5436448841) (lf 3547567)) (node (lf 120409073868947) (lf 105015911211163) (lf 6241820701) (lf 3178821)) (node (lf 11476983971) (lf 9371810785588751483038) (lf 15638257865) (lf 3506559)) (node (lf 1053937981860438178) (lf 128107132035269) (lf 1958125) (lf 138551351017536))) (node (node (lf 117110136316053) (lf 1515577) (lf 1744981) (lf 3178773)) (node (lf 10805813397) (lf 68723570810909) (lf 8523604059) (lf 3359063)) (node (lf 56628540137507) (lf 6644359235) (lf 13355938164705535475754) (lf 100066832859176)) (node (lf 15906218149) (lf 120410416439491) (lf 25233924152) (lf 1785946)))) (node (node (node (lf 13020446866) (lf 16040452263) (lf 14832771277) (lf 1720444884026638398)) (node (lf 18143619751945) (lf 94298575369917379513745432) (lf 136903762026697) (lf 3227943)) (node (lf 12819095707) (lf 35738356244511) (lf 193520355377184) (lf 3342701)) (node (lf 89464347826477860678565896) (lf 4899528771) (lf 16980484269) (lf 139650057355316))) (node (node (lf 1695919) (lf 12953460905) (lf 14027448519) (lf 3187075)) (node (lf 7969822190145161576584) (lf 9150449853405433594024) (lf 122060556427466) (lf 3359035)) (node (lf 105563922088088) (lf 140200686117039) (lf 130857454854342) (lf 3219847)) (node (lf 58827831861283) (lf 57729796874311) (lf 16040911055) (lf 126456320278586))) (node (node (lf 29138736029715) (lf 1387141674136010772) (lf 14027448521) (lf 3195149)) (node (lf 4093878299) (lf 35738222026805) (lf 68725718556701) (lf 3342663)) (node (lf 29139809902627) (lf 35738356260921) (lf 128108608430249) (lf 100065759117336)) (node (lf 3288703019) (lf 8560262142083443769540) (lf 1958065) (lf 1638472))) (node (node (lf 1237015) (lf 35737953558569) (lf 1531270608053633044) (lf 3162391)) (node (lf 14832607389) (lf 106115557187741) (lf 8523604047) (lf 3539287)) (node (lf 96218610196643) (lf 13624729795) (lf 130307900137643) (lf 119858042454056)) (node (lf 3288719403) (lf 981897982156300482) (lf 16711884985) (lf 139652607492186)))) (node (node (node (lf 11275534473) (lf 35737416605737) (lf 15906611405) (lf 140203706269886)) (node (lf 101715094462613) (lf 101717107875993) (lf 136354006204616) (lf 3309867)) (node (lf 14966841503) (lf 69823350956079) (lf 6913024035) (lf 3359091)) (node (lf 101716705222823) (lf 6912794691) (lf 61030076833871) (lf 116560447045686))) (node (node (lf 1812111379) (lf 1482899) (lf 14966972619) (lf 3260675)) (node (lf 10404224882845128286226) (lf 1414164371881812010) (lf 122060489179290) (lf 3277117)) (node (lf 6644080675) (lf 140200551866551) (lf 1071984270166769830) (lf 3441021)) (node (lf 102816082665643) (lf 12101532526851584983048) (lf 140203773485287) (lf 139650460008506))) (node (node (lf 10182981046451145187346) (lf 846777897163456660) (lf 6107603027) (lf 3326221)) (node (lf 6241394717) (lf 68723570860085) (lf 139103053766861) (lf 3195211)) (node (lf 99517413499043) (lf 11806208975238779568176) (lf 136904835670185) (lf 116558433779736)) (node (lf 7315234853) (lf 8560262142083443769480) (lf 1908945) (lf 139651399532616))) (node (node (lf 3691241495) (lf 66524279136297) (lf 120960776315076) (lf 3424537)) (node (lf 2214846487) (lf 106115557138605) (lf 8523604047) (lf 3490139)) (node (lf 127005338443943) (lf 46734412128323) (lf 1071986469458493610) (lf 138549740404776)) (node (lf 3154468903) (lf 7315497035) (lf 208915598770268) (lf 2064508)))) (node (node (node (lf 1417373) (lf 106114751783085) (lf 6376005711) (lf 17114800321)) (node (lf 88520954912905) (lf 106115288703129) (lf 12765570287955625001034) (lf 3391797)) (node (lf 4362346527) (lf 69823216705567) (lf 61029942616163) (lf 3375481)) (node (lf 128104447385737) (lf 127007083520195) (lf 69826438291535) (lf 128655075131446))) (node (node (lf 10109185061857406386195) (lf 1532067) (lf 16040845519) (lf 3416479)) (node (lf 120407060603027) (lf 12685107371) (lf 68725718605909) (lf 3440961)) (node (lf 10699552938607316860963) (lf 140200551833759) (lf 66527500754985) (lf 3383707)) (node (lf 129204361715875) (lf 119311039013063) (lf 140203773485231) (lf 1572928))) (node (node (lf 117108525670547) (lf 1396149973103861782) (lf 680003) (lf 3260687)) (node (lf 10805813403) (lf 68723839311925) (lf 1135028616763637916) (lf 3342673)) (node (lf 98967590576290) (lf 12953460897) (lf 61030211084331) (lf 136349643374616)) (node (lf 12684992683) (lf 120410416455883) (lf 24831082578) (lf 128657088397396))) (node (node (lf 100615985504407) (lf 66524816023605) (lf 120960574849172) (lf 3195163)) (node (lf 4228112407) (lf 139100905971869) (lf 139652943790286) (lf 3440993)) (node (lf 127005875298467) (lf 117111478853827) (lf 68726792478797) (lf 105565196386356)) (node (lf 7449468967) (lf 6241755205) (lf 16980484317) (lf 139653412798566))))) (node (node (node (node (lf 1335443) (lf 12819226795) (lf 14832738507) (lf 210015244632158)) (node (lf 18143619768341) (lf 66524816023593) (lf 188022797254678) (lf 3506467)) (node (lf 12819112095) (lf 9298023808193998979228) (lf 6241787937) (lf 3457383)) (node (lf 26940786663461) (lf 116561924366530) (lf 15906726061) (lf 126455917625396))) (node (node (lf 148439304618014) (lf 106114751766697) (lf 7449731143) (lf 2040001)) (node (lf 7969714099905612644488) (lf 136902151184553) (lf 122610379350171) (lf 3424567)) (node (lf 106113677910169) (lf 140200686117051) (lf 13208337187768711561254) (lf 3506553)) (node (lf 8560118009301034123400) (lf 126457663250626) (lf 16040943823) (lf 109963645616186))) (node (node (lf 1237139) (lf 1387141674337476644) (lf 1513254010252525640) (lf 3383707)) (node (lf 837756402579759250) (lf 12550758555) (lf 8389369933) (lf 3227973)) (node (lf 1368227) (lf 9371810785588483047582) (lf 15638257833) (lf 3539327)) (node (lf 1053944578930204834) (lf 114912455598217) (lf 1958121) (lf 139650862661696))) (node (node (lf 117110136348821) (lf 35737953558581) (lf 51132995624981) (lf 3195157)) (node (lf 14832378013) (lf 95507501207548606221221916) (lf 778319) (lf 3408215)) (node (lf 56628540203047) (lf 6644392003) (lf 13355938164705535279146) (lf 102265856147496)) (node (lf 15906349229) (lf 129206509461699) (lf 206716307046456) (lf 126458467762266)))) (node (node (node (lf 40134926082057) (lf 16040583343) (lf 15906513101) (lf 17114718431)) (node (lf 10330428900450345598996) (lf 106115288719541) (lf 119311307448473) (lf 3457321)) (node (lf 14966579355) (lf 69823350956091) (lf 193520221159456) (lf 3285391)) (node (lf 97318121824421) (lf 56629748359235) (lf 1135037413930401964) (lf 102266795671606))) (node (node (lf 13825851550) (lf 1499317) (lf 14966989007) (lf 3195139)) (node (lf 7969822190145161560200) (lf 9150449853405433594008) (lf 122060556427418) (lf 3391803)) (node (lf 105563922071704) (lf 140200686117023) (lf 130857454854310) (lf 3375485)) (node (lf 10994520702001000833058) (lf 44535120453641) (lf 16040911023) (lf 128655343566906))) (node (node (lf 46732801122323) (lf 12685090997) (lf 14027432137) (lf 3244301)) (node (lf 6241361947) (lf 35738222026797) (lf 121510733455565) (lf 3424585)) (node (lf 29140078370853) (lf 35738356260897) (lf 16712016073) (lf 102264782405656)) (node (lf 3020251173) (lf 7969930299079227113608) (lf 1941737) (lf 126457259802696))) (node (node (lf 2080579607) (lf 35737953558553) (lf 121510599237829) (lf 3227927)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 8523603999) (lf 3359067)) (node (lf 100616656707747) (lf 111063963566275) (lf 131407411765419) (lf 1376296)) (node (lf 3288719399) (lf 1053955576194228418) (lf 136904768684216) (lf 1884262)))) (node (node (node (lf 13423018121) (lf 1369121227842879528) (lf 8707854109071898132676) (lf 17114833145)) (node (lf 119307280507029) (lf 136901614297257) (lf 136354006106264) (lf 3211569)) (node (lf 8191210140627843104918) (lf 69823350956063) (lf 7181459523) (lf 3391859)) (node (lf 101716168335497) (lf 6912860231) (lf 61030076833839) (lf 119858981978166))) (node (node (lf 5570207763) (lf 1532087) (lf 16040714443) (lf 3293443)) (node (lf 10404368998033204142098) (lf 1414164371881811994) (lf 1810525) (lf 3350935)) (node (lf 2886000675) (lf 140200551866543) (lf 130857387475110) (lf 3506557)) (node (lf 129204361732267) (lf 114912455614661) (lf 131407411994831) (lf 109964048269376))) (node (node (lf 10182981059645553180693) (lf 1499191) (lf 5704933443) (lf 3162383)) (node (lf 4093878293) (lf 68723570860077) (lf 139103053766813) (lf 3342667)) (node (lf 99517413531813) (lf 11806208975238779568160) (lf 1117020816129196200) (lf 119856968712216)) (node (lf 7315365933) (lf 8560262142083443753096) (lf 1908913) (lf 119860995244116))) (node (node (lf 10256632915856673923090) (lf 66524279136281) (lf 990910679573102740) (lf 3490073)) (node (lf 4228128799) (lf 106115557138589) (lf 8523603999) (lf 3318163)) (node (lf 127005875314855) (lf 1459208065542299714) (lf 129758144315562) (lf 139649252048936)) (node (lf 4228243499) (lf 5436448837) (lf 208915598770236) (lf 2080894)))) (node (node (node (lf 1679517) (lf 11879702701) (lf 7449747535) (lf 2089153)) (node (lf 119307817394325) (lf 101716973658265) (lf 12765570287955625000986) (lf 3424565)) (node (lf 4362346525) (lf 69823216672815) (lf 57731273482311) (lf 3408249)) (node (lf 6789194545579406164104) (lf 127007486189767) (lf 69826438291503) (lf 136351656640566))) (node (node (lf 10134659219) (lf 1532051) (lf 8781650092566125297862) (lf 3449251)) (node (lf 120409073885339) (lf 12685107355) (lf 68725718605853) (lf 3506497)) (node (lf 11208532131) (lf 7084410014100092207262) (lf 57731273269289) (lf 3408255)) (node (lf 129205167055019) (lf 114912455614601) (lf 140203773452495) (lf 126456722931776))) (node (node (lf 117110136283283) (lf 1396146674501730326) (lf 679955) (lf 3293455)) (node (lf 10537361557) (lf 68723839311917) (lf 1135028616360984732) (lf 3391829)) (node (lf 1368103) (lf 7121298999747529801888) (lf 59930565173323) (lf 138548666662936)) (node (lf 15906218155) (lf 120410282221763) (lf 2039929) (lf 136353669906516))) (node (node (lf 86871620378770) (lf 31339638497305) (lf 6376022039) (lf 3244315)) (node (lf 6375596055) (lf 7084401006900703232156) (lf 122610177917086) (lf 3490145)) (node (lf 127005875364007) (lf 117111747289283) (lf 68726792478765) (lf 109963242962996)) (node (lf 7449600047) (lf 7315497029) (lf 16980353213) (lf 138554169589866))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1df2403c0df0045 0x1de2404c26b04e2 0x202e404879104fa 0x1e42406c2870ec9) (w 0x19423d480f84fa 0x204e0bb85329023 0x2b240ac1710a65 0xdac2b84817852a)) (q (w 0x206e31f87349033 0x1964013481d8bea 0x18bc3968658903f 0x5940b38005004e) (w 0x208e16e85f69043 0x12b2412c3190c11 0x20a61f4882789f2 0x16262c585890045))) (q (q (w 0x162e32b872b0db1 0x1c74415c73d0d45 0xfac2bb482d84b6 0x18ae3158004905f) (w 0x18c600d86310c99 0x16ec01748318cb2 0xf8c01148338b7a 0x20de11f800c906b)) (q (w 0xbc40114839847a 0x8a179c2f31077 0x13e401744d589aa 0xdda41fc4fb107b) (w 0x9c32b862d0d8a 0x210e0b1825a9083 0x12ba422c07104b9 0x4bc08b4847818a)))) (q (q (q (w 0x1c1e38987069093 0x212e03a80731041 0xba426c7330e3d 0xba427c339066e) (w 0x213c30a48518186 0x2156107802e90a7 0xba42bc5a30af1 0x10ec01748598b5a)) (q (w 0x215621d885490b7 0x15da17ac2f50045 0x3b426e8407082a 0x1c0e39e870290bb) (w 0x1a4a42fc2d5048d 0x1a72349c6810e1e 0x1c8c3a0484d909a 0x1ab2431c6e910c3))) (q (q (w 0x219615a86ad8c8e 0x148a346c71b0d19 0x1cf439d43918722 0x17ba434c71d10cf) (w 0x1ccc36f486b8542 0x190e32186e290db 0xba371c8690bc9 0x1c7c2f2486f8b66)) (q (w 0x1b7c31ec63d10e3 0x1a8632286a090e7 0x1a7243ac3eb0969 0x1644297463d8c7a) (w 0x21e6272860a90ef 0x1c7c43dc7330e61 0x12d243fc5f910fb 0x1904347488187d2))))) (q (q (q (q (w 0x1a3e16885f88c83 0x1cee323873b0c15 0x220e24284270c0d 0x196433ec72d0cf9) (w 0x1822442c027016e 0x21aa214c60b0852 0x1c8c35e48878aaa 0x1cac33d48898e42)) (q (w 0x222e31f87208cf7 0x1ae6351873d0d71 0x19da430c8610c11 0x1ccc34e46778e02) (w 0x223620f86068d3b 0x1aea447c4ed0a1a 0x12ec28548918d3a 0x18fe31f86fc9127))) (q (q (w 0x1be244ac20b005d 0x13a4305489790ce 0x226e0bb852e9133 0x181a40dc81b0d3d) (w 0xa442f7489d8b3a 0x1b7c39986fa913f 0x228616a82b68dbf 0x18ee013863b0cc1)) (q (w 0x198614d822d06bd 0x148a20ec41d1119 0x1cf4372488d8726 0x1ba639186e89147) (w 0x2264452c8630909 0x182a453c39309d2 0x22ae27488a98626 0x17d4456c8670e5d)))) (q (q (q (w 0x191c3728484915f 0x22ce436871e9163 0x142a45ac3191131 0x1c4c36848b789c6) (w 0x1d0444585e08da3 0x22e613885e48e27 0x179245dc2270351 0x151429748bd84fa)) (q (w 0x21662d78858917f 0xe1a26ac4d709a9 0x16bc0c044d78822 0x14ba460c52d0a66) (w 0x23162d788c382f6 0xa4c463c177034d 0xc0c00e83009193 0xdac20283868603))) (q (q (w 0x1b4e39586d28607 0x168432f86f70e21 0x14412445a1804e 0x1c4616e85f88cbf) (w 0x190e393864308d5 0x18aa465c3930909 0x144235462b8c5a 0x207640e87208c5b)) (q (w 0x6a466c2830bc9 0xb3412348cf8c96 0xfd41ed48d184fa 0x9a2b4c5690aca) (w 0x1cb431748319062 0x96c43086a68c5f 0x1cf433948618626 0xc2c12e48d38d46)))))) (q (q (q (q (q (w 0x117431548d580e2 0x14962c9852491af 0x48400782850125 0x236627486068127) (w 0x1b0246dc5930a45 0xfbc25a46458c8a 0x5f60be85368d83 0x6c1ed86d30c95)) (q (w 0x192e08d850c87b7 0x1422369c45308d5 0x114c23448dd89c6 0x2386038848691bf) (w 0x142a471c8a30e39 0x1be428548e58242 0x121c323c6e50c8e 0x1c82372c0710242))) (q (q (w 0x1794285863f8c7e 0x239e14481210e43 0x23a637387330e2d 0x1aa637587010d51) (w 0x179a475c2890bc9 0x11aa2f3c0510c86 0x1c8c382464390e6 0x1a9a439c7410e0b)) (q (w 0x23b63a086a78e46 0xc4c45488ef84b6 0xd3e1a7850a91e3 0x1bea479c5110a45) (w 0x23d628585f910f6 0x181a40ec81d0bc5 0x17e247bc5f5115a 0x228c37c48f9915a)))) (q (q (q (w 0x23f616a85f891f7 0x23fe00480c50d81 0x17a237fc7010dfd 0x18fe090850b0c7e) (w 0x9a480c8970a15 0x212c12d465b8cb6 0x22cc234490384ba 0x181a483c5e1120b)) (q (w 0x21a4303490990e6 0xd7a486c5e11217 0x124063490f854a 0x2402286c09223) (w 0x1cd4353825c8d83 0x1b3e39186ce9227 0x244e38882671225 0x181a33ac7230ce9))) (q (q (w 0x1bae37587010e8a 0x20a370c7230dc1 0x245605680af007e 0x1dc32e870f0ce1) (w 0x23a4242465d804e 0x12343e546718bba 0xdac1f747cb8fd2 0x195e395865691d3)) (q (w 0x245e004800b0481 0x142248cc33b005d 0x1c5c2ee491b8756 0x2476185825a8e2f) (w 0x4541a2491f84da 0x136c26c80229243 0x10b421d85d889b3 0x13dc30544db8746))))) (q (q (q (q (w 0x142a492c3211247 0x1bf426485f901a6 0x238c24549278e6a 0x24a629d83930bc2) (w 0xd061a180290681 0x18241a1c30f0f21 0x1cac365492b904a 0x24b622d87d68d97)) (q (w 0x242497c0170351 0x4fc0ae49318ce6 0x24d621e802e9267 0x9a486c4e51219) (w 0x164c303458b8b16 0x1ccc39885f6926f 0x24e625b850a8e63 0x29249dc4bb0be9))) (q (q (w 0x5040ae493d8026 0x122c1c585308283 0x10406f806a8a63 0x16443028530927f) (w 0x181638d86c68a63 0x572317c62f0009 0x21ec37346c782e2 0x250e25d87d69283)) (q (w 0x2516278845b0909 0x194e00d86f70ca5 0x7f60ff81fd04b5 0xb9417184c70035) (w 0x17e24a3c5f70bea 0x91a4a4c4c905ca 0xe4c479494b83aa 0x195e32b802691e7)))) (q (q (q (w 0x25362c285870045 0x253e2d485a7005d 0x6a398c7310e3d 0x19344a3857f0afa) (w 0x166401386590e5a 0x1ccc38440279292 0x1966391869e8c9b 0x2ba34fc6e311b1)) (q (w 0x222c2f247098026 0x17924a8c735128f 0x9a442247318e62 0x25561f4843e92a7) (w 0x6a40d381e51265 0x255e09f81829267 0xc1a4acc0130159 0x256e07684df0042))) (q (q (w 0x2576090827b06ad 0x1c7439e86a304b9 0x23a2351c0710bca 0x76c0a048e9880a) (w 0x179e14185e68283 0x12351c2770d45 0x18d400246338c66 0x18de31b80048c6b)) (q (w 0x6a002c6390009 0x193c00d46398ca2 0x6e32a801a8c9f 0x4f201ec6630079) (w 0x1c542ee413d8d0e 0x177638c85dc8ca3 0x19e232ac7010de9 0x1b0c35946638d86))))))) (q (q (q (q (q (q (w 0x1a1e39e86ee8cf3 0x1aba328c73d0ca1 0x1ccc37846af8e66 0x1b0e39987168d67) (w 0x177201ec7230079 0x1cac33645dd8e46 0x1a2e395868a8cdb 0x1a42333c72d0ccd)) (q (w 0x1cb436a46918e5a 0x192638d86488dab 0x19ba334c71b0cd1 0x1c6c344466f8e36) (w 0x18ce38d86328d13 0x18e231ac70f0c69 0x1bdc31b46398e1e 0x1635b80048c6f))) (q (q (w 0x3200dc6b70035 0xa141ac46b78476 0x77c2bc46ef8242 0xfac1b746f18ae2) (w 0x1bde2a485ee8deb 0x1bc40114701891a 0x1d62387c4a509a6 0x97a38ac7990532)) (q (w 0x1b0c29384818902 0x7c063471782c6 0x1c6e03280a88e33 0x11d2387c4cf0e1d) (w 0x11d2391c47b01d6 0x1e5a395c72309ba 0x1f92396c75700e2 0x9b43a647338976)))) (q (q (q (w 0x9bc3a4473d850a 0x56239ec73d0eca 0x20a4afc2550466 0x44c03f49618226) (w 0x171c2e7857092c7 0x140401584fc92cb 0x1406014850289fb 0x1e3a4b3c3190c15)) (q (w 0x31a4b4c7a51152 0x259c1a1496b821e 0xc643c843438c16 0xd0c4b4496d861e) (w 0x1496288852492d3 0x14b24b7c439074d 0x1bc40e149718a8a 0xb421a89738af2))) (q (q (w 0x25de4a6857092eb 0x25e60e0894d0ae5 0x6324bdc17b0a6d 0x1d224bec28b001e) (w 0x1d324bfc27704ea 0x25fe4bf87650516 0x17624c0c0710915 0xf521e1c3c30792)) (q (w 0x15d24c1c42f0872 0x138c3f64985836e 0x9ac3b2498789d2 0xa043bc49898ec6) (w 0x1ef24c4c98904ea 0xa043be498b861e 0x9f43b1498d8ed2 0x1e123b1c98d050e))))) (q (q (q (q (w 0x48a4c6c76f0502 0x138c3f2498f8d06 0x48c31c86849323 0x2656361873e9327) (w 0xe62337c66f0cb5 0x1b14365862b0a2a 0x32405a46cb86ee 0x1b2a4cbc0f50072)) (q (w 0x11a402783ab07ee 0xd961b2841b08d6 0x161bb80050d91 0x1bfc24283650a11) (w 0xeae14085e486cb 0x1b2e18e831b1061 0x9724ccc43b0745 0x19a433f499b8632))) (q (q (w 0xd407980b700aa 0xadc4ae83570192 0x110c418499d8492 0x26863228746933f) (w 0x1772458c8b10e39 0x1d1437086e906ca 0x14921b2c4530e82 0x4c40b549a382c6)) (q (w 0x91a0b5c18d0316 0x14220a7c2d3029e 0x242c2f1418b888a 0x242e31287bc85a7) (w 0x18ca4d2c5410f99 0xa040a7446388c6 0x13142608630934f 0x13162d1852c8983)))) (q (q (q (w 0x22124d4c43511d1 0xb344ce41f983f2 0x1abc3a08659061e 0x22163a386450e7e) (w 0xada4cec9470fe5 0x5424d5c2490196 0x1c43a449ad8d12 0xb3408e8356935f)) (q (w 0x26ce22984869363 0x9224dac1b90ae5 0x146028895d1122 0x1a4e05b86930361) (w 0x1fca448c41d0a11 0x1a8635087290bca 0xdd622b837508d1 0x1ada4dbc3630d85))) (q (q (w 0xc2c3d149b98472 0xb3402849bb8f8e 0x26f6194802e80a3 0xdd24dfc1450385) (w 0x196c31988cf0982 0x18ba1bac657103e 0x224222bc45708b2 0x13d444144c189da)) (q (w 0x1164027846a89eb 0x11ac0a68456809f 0x219c44c4457849a 0x744432869a88b3) (w 0x19ec467469b829e 0x220e07b850a90cb 0x18e401a8681016d 0x121a448c14f0492)))))) (q (q (q (q (q (w 0x181a4e0c45f0072 0x1a5427681b1004e 0x18c432982b9103e 0x91c0a78891029a) (w 0x252418d831d05aa 0x1d0435888fd098e 0x53e4ce84990d42 0x53e0a7899d0e69)) (q (w 0x1a86329870b0b01 0x14322b0c5610361 0x130420e84c71326 0x9c2c0499389da) (w 0x270e1b4800c933b 0x207a4e2c4430a19 0x121a4c9c6311326 0x26724e3c03308be))) (q (q (w 0x13a432986070e16 0x17dc12384c703aa 0x1a7443388fd1292 0x179438f871d10f6) (w 0x267618d831d05aa 0x122c242803b00ed 0x62e263818a9393 0x272e39b86ff0a15)) (q (w 0xada4e6c59b0b01 0x1cfc32c86af1122 0x1c2c4e686090e82 0x1a6c3188653103e) (w 0xb5447e85f7098e 0x7e24e6c4ed09de 0xadc15a8609009a 0x196435688670492)))) (q (q (q (w 0xb544e687350e5e 0x26aa026c4ed09de 0x1cd439786590d5a 0x3c22341f99292) (w 0x3cc02a850d0122 0x1b6c335802501f6 0x18c431c80351122 0x1abc37f8249056e)) (q (w 0x1cfc3a286750cb2 0x1a6c4e6860b0e82 0xb5447e85f7098e 0x13402a40258932) (w 0x13bc05b867f0cd2 0x92415b860b006a 0x1cbc32c86ad10ce 0x126416a80250e6a))) (q (q (w 0x13616a81f8804b 0x2da0fcc9ad0c9d 0x1a0a34dc0fb0072 0x182a341c1230cae) (w 0x12ec27288fd115a 0x224607380ae8d5b 0x142c32b80d1131d 0x130c4a1498f8982)) (q (w 0x1a1407a81229287 0xb4409083569357 0x27362018450935b 0x14f40b1882d0bc5) (w 0xb5c1fd8830905b 0x17e42fa85090982 0x273e305831b063a 0x26b24e8c05d01dd))))) (q (q (q (q (w 0xc6c40f49d3861e 0x74415a49d5863a 0x324ebc2d70bee 0x53412549d986da) (w 0x276e20086308497 0x1aea4eec5890c01 0x37c23e49df8d5e 0x37c020806893c3)) (q (w 0x182c187890a93c7 0x27960bf85369217 0x1a0a4f3c3eb0019 0x242a4f4c50b0982) (w 0x43c25949eb89d2 0x27ae4f587f493db 0x22124f7c37d0019 0x222c1d5488584f2))) (q (q (w 0xeae3b789eb0e82 0xc3c4f5c2cd12b9 0xeae1d587f293e3 0x134232814f0049) (w 0x23f2012c7e5029e 0x13626185e510fa 0x53e1d5899d1131 0x21ec47e84bb0049)) (q (w 0x1f641d5814f0e7e 0x963b783ab009a 0x94026c2810edd 0x27b425640258fe6) (w 0xda41dc8382829f 0x221644287bc8757 0x1bda4cec30f0c15 0x114c24246f78926)))) (q (q (q (w 0x27ce31087f493db 0x9ec02849f5804a 0x27de313802480a3 0x12124fcc4bb11f9) (w 0x221430549fb88ba 0x13a4232898b0d5a 0x1f62356c9f513ee 0x27de47e88858986)) (q (w 0x197a40dc81b0491 0x13a44c7427f84fe 0x9fc26089d508ae 0x1b8432c88670dfe) (w 0x23f439a872f0e6e 0xc3c31387b90986 0x9fe16a831d0636 0x182c39f887b13ed))) (q (q (w 0x94356827f09d2 0x1a92012c76f13ea 0x1964124427f90f6 0x4ee09d856088af) (w 0x1fda2b0c4d108f1 0xe344fd465f804a 0x1ab64f1847c871b 0xe0a4c7c65f0f09)) (q (w 0x27de1b589f5880a 0x233a4dec32b1379 0x27ee37e89270316 0xde61bc86050c9d) (w 0xb6626482d90bf1 0x17ba302c28513a5 0x176c24249d38a86 0x27fe1c989fd8a46)))))))) (q (q (q (q (q (q (q (w 0x862500c5110d85 0x6260c6818903de 0x22c20c6c6790e71 0x198c37641ef88a6) (w 0x4d40a846638122 0x5461cc8488826b 0x6c609981cf0361 0x127a0e7c84d0491)) (q (w 0x8640b5467988aa 0x1bb62f187f282d7 0x14ba426c45d0c5d 0x4c1e948b18b46) (w 0x5dc14b81a49407 0x9740fd825e940b 0x1094080881e940f 0x6ba212c6310203))) (q (q (w 0x1d820d7c1f5026e 0x139c4c041f580e2 0xe9e1b483a69413 0x8a505c0bf0965) (w 0x163a17dc2fb05fa 0x4aa17ec01f003a 0x10d42594a0d8212 0x2846328872e941f)) (q (w 0xe8a509c5550bdd 0x1b7c2854a158a92 0x2ac082812a8dbf 0x43c1644a17815e) (w 0xc4c12d4a19822a 0x179443e87109437 0x287e0df8572943b 0x7f618f81fd0c11)))) (q (q (q (w 0xca60b9832904c5 0x842510c2d50e61 0x1b4a511c1750442 0x1b4a512c0db01ae) (w 0x28941ab80d501a2 0xfdc1fc88de944b 0x289e18e892287f3 0x1c724d8c30d1361)) (q (w 0x13ec2564a298ca2 0x18e435a82e69457 0x1ad603a848685cf 0x14c2441c4eb1105) (w 0x1222298c25f02be 0x3fc305448991c6 0x195a07fc32104ba 0x60429b4a2d8b32))) (q (q (w 0x28c640d85f6945f 0x17ba519c87d1171 0x4140414a358a96 0x17944448356820b) (w 0xc4403a825c9113 0xb741aa431184ce 0x96c0c3c187146f 0x19643538645048e)) (q (w 0xc4c13387410e8e 0x83c1a34a3985ba 0x28f643d87109477 0x28fe22a84bd08d5) (w 0x91a520c4bd0bf1 0x21ec35d41318262 0x290e2e386148d77 0x3e607b80f90c15))))) (q (q (q (q (w 0x29162dd84f90c29 0x237a502c54b1409 0x138c2434a478986 0x13c42434a4988b6) (w 0x29362c986089497 0xd7a525c45b1495 0x138c2424a4f8bae 0x294e1c98a5188b6)) (q (w 0x1fa52ac5471135 0x16e450f407f8216 0x22ce459846c94af 0x17ea047c071011d) (w 0x13a428445fb85ba 0x38607080c694b3 0x1a252dc48f014d 0x13c43034a5d891e))) (q (q (w 0x2986209838294bf 0x298e07680e30591 0x9740b180710eb5 0x99c12d4a6584b6) (w 0x283e50784ae94cf 0x14b429b85470301 0x8bc118897306da 0x25ce11a8233001a)) (q (w 0x1f143d9891d0f41 0x3e40f9881e94d3 0x320f9c6090852 0x29b61198a6b846a) (w 0x17e4537c5051111 0x34c4184a7192a2 0x62c284850b0886 0x29d60ba852e94e7)))) (q (q (q (w 0x11842314a778a8e 0x1054076802288c3 0x29e632a874488c7 0x1c0e38188a313f9) (w 0x15da4fec54b10d5 0x268c3d741c18382 0x27d253dc78f0f6a 0xe9c1eb49f59032)) (q (w 0x19423c43a787aa 0x29fe0a3818094fb 0x2362540c0c50965 0x125a3a1c7070e86) (w 0xb541244a8380b6 0x2a1e1f584ac950b 0xd52544c3131089 0xb442fb4a8b85be))) (q (q (w 0x228c43384f4951b 0x133626685f889eb 0x121a547c453120d 0xd5a548c60b01fa) (w 0x130c3474a9381aa 0x2a5e27288a8952b 0x143a4e2c4ed1389 0xd62287c40107f6)) (q (w 0x17d254cc1d303ae 0x114c26184851282 0x12444e94a9b89d2 0x2a7e26185f4953b) (w 0x22fa550c00900d1 0x7c410b48bf8b56 0x1c220f8c35706b2 0x85e14f848f00ca)))))) (q (q (q (q (q (w 0x238e2f088e31491 0x2382551c48f08f1 0xc4c53344818902 0x2a9616a85f694cf) (w 0x227240ac3a31029 0xb545184aa789da 0x2aae00480c69553 0x2ab624588631131)) (q (w 0x2abe27284bb0a11 0x1fa558c0f914e5 0x10b41eb407f808a 0x8144df4ab387a6) (w 0x4ee0e8813a937f 0x14da194c2930651 0x16bc53b4ab58b6a 0x236e28888da94ef))) (q (q (w 0x25d24bec54112f9 0xa2431f4975887a 0x2a261378a888c7f 0x69a55bc20d005d) (w 0x4c0d44ab98026 0x246619e89189577 0x18b609086df0c59 0x12b4071841109bd)) (q (w 0x137a55ec303096a 0xc2c4d64abf881a 0x1d2c3bd8ac184de 0x31a561c77d0ef2) (w 0x7426f4ac5808a 0x12b407180c6958f 0x44419f4ac9896a 0x2b3620383ee9597)))) (q (q (q (w 0x12740ff84230b41 0x219c343860b0c0e 0x2b46456899c959f 0x5c40d24ad3951a) (w 0x17d445688a895ab 0x2b6603c800c95af 0x273256dc31904c1 0x154c55c442b8856)) (q (w 0x83c08a802e9573 0x2b160858ac495bb 0x3256fc5c10c29 0x152c2974ae1847a) (w 0x10cc1b683ec95c7 0x58c29f852687db 0x2b9e10381c295cb 0x240e18582711205))) (q (q (w 0x15dc2b882090385 0x2ba626784b28387 0x1c1c3802102b9 0x8c43d94aeb8012) (w 0x38c5624aed8632 0x2bc62c4857295df 0x182c07c81ff0d05 0x252428585e70982)) (q (w 0x13a422984c311b2 0x1c74433871f10f6 0x179e2f087270dfe 0x257e030829d12bd) (w 0x2bce0f381e504a9 0x11e257ac1e302b9 0x2be60328af781ce 0x2bee26984cf0045))))) (q (q (q (q (w 0x15142d6839f0a69 0x114c51485e495fb 0x2bfe0eb82e69453 0x1fba580c4b90fd1) (w 0x2a8a581c76f0a7a 0x58450d4b0580b6 0xbac011416184da 0x6f4017426d85da)) (q (w 0x14bc4cc8532837b 0x164c484852485db 0xa2413b87909213 0x1d44138874c9333) (w 0xa5c2f749999332 0x276a583c555091a 0x1c440e981f301aa 0x1d0451b83571046))) (q (q (w 0x35616e86bd0e6a 0x12bc25680bf1069 0x7ce17b82f483a7 0xbd62eb85cf03d1) (w 0x142a251c4bd0945 0x1bfc2f2889906a2 0x1cbc39b888b10ce 0x20d626184e90e6a)) (q (w 0xd341a989011131 0xd3c44c490189d2 0x1c7439388670dfe 0x20d42fc89010bca) (w 0x17821a7c4e90986 0x28b2244c4530912 0x114c33848358b36 0x2406119800c8ce3)))) (q (q (q (w 0x50e0a381430345 0x276e2d482230bb1 0xe8a19ac3350c29 0x21ec49d442d885a) (w 0x28de1f581c2945b 0x2b72344c6890c9d 0x216429b4add887a 0x2c2e16e83569613)) (q (w 0x67a586c07d04c5 0xe74409419f8442 0x1c8c0344b0f8a9a 0xcf4017406988f6) (w 0x2c4e58185e89623 0x2a940c6c18d056d 0x26943b74b1585aa 0x2c5e343871c934b))) (q (q (w 0x185258cc15704a9 0x54c56a4b1b8b6a 0xf44201836e95ab 0x18f41244b1d86f6) (w 0x12ca31ec47d0096 0x120258fca0f11d2 0x69a240c6e70d4a 0x20a590c22d0a8e)) (q (w 0x25da591c10b008a 0x2bfa4bbc02307c6 0x13a43fb4b2587f6 0x1c4e389860a964f) (w 0x14e4594c7f70fe6 0x2cb627083091657 0xc2429c8b271651 0x1fc428887ee965f))))))) (q (q (q (q (q (q (w 0x2cce27488049663 0x1fca2f3c34f0bcd 0x2cde4458b358bc2 0x17a259cc6090e82) (w 0x164c3f745e98ec6 0x2ce659c8b3b8fe2 0x2cfe1848b3d8fee 0x2ca25a0c9890bc5)) (q (w 0xe4c46d4b4389c2 0x2d163f887ef0f9a 0xc0c2594b478e0a 0x7c06384b29693) (w 0xc0c003800b070e 0x1f6a5a5c23d0056 0x17825a6c7dd0a22 0x51c29b48b39166))) (q (q (w 0x2d3e45087aa828f 0x1fea5a8c3c908f1 0x242640287ff1212 0xe0c00f80c7141d) (w 0xac11e800b000e 0x2d5606f80c696a7 0x11e25abc98f0f55 0xac0038a0f16aa)) (q (w 0x8f45a58b530792 0x45408684b09697 0x31c30984b096a7 0x14e459e4b59800e) (w 0x140a5adc309167b 0x1c06384b116b2 0xe1c1818b53003e 0x1e8a5accb4b0016)))) (q (q (q (w 0x1ddc3fe8803105a 0x1ddc401878d0502 0x83c103857296bb 0x263c5a087b096bf) (w 0x293443989a29683 0x1dbc3f787f10f32 0x15544d1c7f710e7 0xcc44bd8b3d16c3)) (q (w 0x30c017820f066e 0x70418485390962 0xbc19b8b2c96c7 0xcc44bd8b61022a) (w 0x45456e802f066e 0xe140e083b916c6 0x2c18485390606 0xe0a0e0cb591696))) (q (q (w 0x2d5400f833196a2 0x2c0038b1f018e 0x7065af80290382 0x12ba5acc9a10c09) (w 0x2d8e08a8b61821a 0x2d2c5b181c1005d 0x2d2e16e87308383 0x1e120aac15503d1)) (q (w 0x17dc5b2c7bd05ba 0x70611e81c096cf 0xc1600f80210609 0x2da61e2840b0711) (w 0xe141c480090e31 0xc243098b3c8e33 0xa438c85450a9e 0x2d560208b54967b))))) (q (q (q (q (w 0xc0c2598b3d0959 0x2dae0708600967b 0x2db61818827005d 0x15545b7c22f16ad) (w 0x2d2438c84ad1686 0xc2429c8b6d0692 0x1c6659e830316a6 0x182c3a0888b0dd9)) (q (w 0x202440746ed8fee 0x1e7c13387c2901f 0xb0c259480f901e 0x1c6638c8b3d8606) (w 0x12cc5a4c0c50019 0x10141b5833096db 0x2c7c0868b55095a 0x1fda198c6130e32))) (q (q (w 0x17843928707168a 0xda41d147198fe6 0x2dce59b873496e3 0x2dd601688e90959) (w 0x140a5accb591339 0xcc41a28b75005a 0x2d5458f4b7596c6 0x27dc2564b7788f2)) (q (w 0x1fdc59c854516f3 0x2de259cc3090a72 0x2caa59ccb390a9e 0xc2459c84e10c4e) (w 0x1e62198cb750662 0x32595c78504d6 0xa3c5ab403f807e 0x2ce61b5800c851f)))) (q (q (q (w 0xcc619882c3163d 0xada5bac02d067d 0xadc3d84b79859a 0x1eb453d876696f7) (w 0xbc21a8a8094f7 0x211c59c84ac886b 0x83e107857096fb 0x83c01789750959)) (q (w 0x1d624bac30316a6 0xcc25a9c79904ee 0x2d545a84b7f96be 0x2e0625684af13ee) (w 0x2d444fac9f50ae1 0xbc507843d16aa 0xcc44ba8b631702 0xba4bacb7f0382))) (q (q (w 0x15c25c1c4ad07d2 0x2cf44ba4b8595ba 0x2e1e13885e2967b 0x70454388470019) (w 0x2e125c4c9750662 0xcc40e089ef13ee 0x25d45c48b7f086a 0x31a0e0cb3d16c6)) (q (w 0x12d2198c0e3021a 0x10d600483310c26 0x244bac3310969 0x2cf626b830313df) (w 0x153c5a14b638382 0xc2429c843516c6 0x10441c484d70606 0x2a3c3f944358382)))))) (q (q (q (q (q (w 0x244425a4b638fb2 0xb401488e916ff 0x10d60e0843509a6 0xac08688e90969) (w 0x187c4dc833e970b 0x25d221acb85086a 0x70421a800906d6 0xb41a444358c26)) (q (w 0x2e2e11a8b569713 0xe0a597c435165d 0x27be20889f713de 0x2e36597854f0382) (w 0xd12584c3ab1611 0x2cbc281802d0c4e 0xd1621a8b8d022a 0x1dcc3fc88430f3d))) (q (q (w 0x10d6353888b0bc6 0x210e3d5868f0f79 0x1fec400882d0ee9 0x1cd4421882d8f42) (w 0x1cd44214435886a 0x1d8c39e87c2965f 0x29c0068235086a 0x2d7c19f8acb020e)) (q (w 0x154c18485391232 0x26d430f861b0a8a 0x11cc2688afb12aa 0x12dc2d28819070e) (w 0xf2c1e484110756 0x7041a289ef078a 0xb54168877c886b 0x1ade4da86b69233)))) (q (q (q (w 0x169c314832b005d 0x3235bc6b70b52 0x1c725c5c9b51716 0x29b45ae8b4108b2) (w 0x153c2a285530d6e 0x2bec26883090a72 0x27bc59e837d086a 0x20f221ac3450382)) (q (w 0x26e41a446b7822a 0x129410781150d6e 0x1ade1a281c1086a 0x83c35b89351031) (w 0xd1421a8115094a 0x1c43a7420f8382 0x10d60158b88868b 0x1ade00483eb12e9))) (q (q (w 0x23f63d888fd0f11 0x25d616082bb03d1 0x2552489c0711225 0x56a4aac4f90b76) (w 0x20e410749ef847a 0x2d7608a8b84967b 0x10fa5c2c5530705 0xce401784f90b62)) (q (w 0x2da45968b89866e 0x83c59e836b06d2 0xb144178b3e965b 0x2e2429c8b2d096a) (w 0x2cf41b5836916d2 0x10441c48545041e 0x6ec2bb4b2d8382 0x1ef43888784967f))))) (q (q (q (q (w 0x2e262ea8b8896d3 0x2c22594c4e91651 0x8dc31483230302 0x2e2400584110a8e) (w 0x2cf41b5836916ba 0x70459684d1041e 0xda45c48b5a9613 0x2cf4584820f06d6)) (q (w 0x2d6e16184b49613 0x2cb457d8b3f1611 0x2cf41b5820f0382 0x20f619b883c9613) (w 0x2cb61b8853916c5 0x45449a4b89896e 0x2d7c40c82c5096a 0x27ba162c36b0aee))) (q (q (w 0x27be4ba89358462 0x268a5afc83d16b5 0x14e45af8309046e 0x10441c485550a92) (w 0x2d741b58b090382 0x268e1078b3d058a 0x27be2a8820313dd 0x27bc1a3822b12e9)) (q (w 0x8dc1628b5d0c36 0x2bec1078b09167a 0x154449a81c11346 0x2b0a0e0c20f1612) (w 0x83e35886bd169e 0x1e64162c30b0f79 0x13ec48843478f56 0xe1430a801f15d2)))) (q (q (q (w 0x15142d589f70706 0xd1c59b820e8d63 0x2834107c0a50fea 0x5cc30c861f046a) (w 0x88c10881990336 0x1c01781c70b66 0x2c45aa80c7158a 0x2ba44138a2b095a)) (q (w 0x155c00f80210822 0x14e44fb8383070a 0x2a3a1a3c1c10d62 0x1af63f987d9110a) (w 0xac47448278fea 0x210a4bac4ad1702 0xc2c41649a396e6 0x1dd43d087c504ea))) (q (q (w 0x268a416c7b31002 0xdc435e49a3896e 0x268c5bb46bd905a 0x290c27d882d0d7a) (w 0x70430f86b10a72 0xd1c1e489b90aa6 0x1ac626884d6868f 0x1f021a3c619068d)) (q (w 0x2d1235ec7af061e 0x268e2f087250e0e 0xe0c4f7c4110959 0xd1c3144a2b93ee) (w 0x262e4c587aa951f 0x2c2625689750605 0x259c4cd847f0d85 0x219c4158a7b0f32))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c392871d0e0e 0x1fcc598897f0bc2 0x8d408280aa88ff 0x11fc14e8105815e) (w 0x25d423987f716ae 0xf2429c8abd1372 0x15142a98a2b0796 0x11fe1a38a8f1456)) (q (w 0x2a3e3cc83190f55 0x2cec3034b378dda 0x178438e8867167b 0x2a3c3054b458fe6) (w 0x1de25afc71d10ce 0x182a404c809101e 0x1244b54b739316 0xe1400f8ae916ef))) (q (q (w 0x2d025c0c9f70706 0x26e43fb8b5f14da 0xd1c29c8b810aa6 0x2dda1a3c47f09c2) (w 0xe0c23fc4b3003e 0xd1c3588b0913ee 0x2d7e0878b549683 0x11fa5c0cb1f0ac2)) (q (w 0xf245c083870606 0xd1c3588b091682 0xe1e4fb8964868f 0x11fe1a385a513e9) (w 0x324fac1b7005d 0x10c0064b0980ba 0x15cc181814908f2 0xf241a385a512ca)))) (q (q (q (w 0x26d4006447f88fe 0x12944c2802e9683 0x7045214b8189f6 0x135c57d8b81171b) (w 0xe0c1e289550b4a 0xd1c23f84110756 0x155c2d18570878b 0x2d7c259447f93ee)) (q (w 0x2d040114b81895a 0x2e3e033805f1683 0x6f44fa8b090045 0x2e3c5ab49f58ae6) (w 0x2e3e18185709613 0x11e45c083e913e9 0x11fc1e48b8f0702 0x27d61a3894f068e))) (q (q (w 0x18a2584cb0908f1 0x3045a04b91878a 0x6f42b94b418176 0x2e4e16a82b8837b) (w 0x12cc4b580070385 0x7c01084051456 0xd1c4fa8b850aa6 0xc0c1e28b088387)) (q (w 0x27dc1e483e3170a 0x27d61a381c3029e 0x7cc01181550019 0x2d5c23c806700be) (w 0xf244fa85c90ade 0xf8c18189f7170a 0xf141a381c3029e 0x171c5c541559722))))) (q (q (q (q (w 0x104426b8afb170a 0x5561a383c502aa 0x70e3d283130f1d 0x3a417f81dd15e1) (w 0x2e3c1c0856105f6 0x1ac431286010b8e 0xd1c23f83c902aa 0x53c4a7857085ff)) (q (w 0xbfc5c284050607 0x5561a381550d62 0xbfe3768a8f0fed 0x11e21a3c43711d1) (w 0xf164ba8b1f16be 0x1eaa1e4c8850fe9 0x203c3c244059232 0x18541a384ac88ff))) (q (q (w 0x16f40db857289af 0x2ac152812a8ac3 0x9ac12445c994b6 0x2612358c7990f0a) (w 0x2bec252802f0b7a 0x1eb44b3879a92eb 0x1eac412879893eb 0x9ac141874c951f)) (q (w 0x8242bb4af18f0a 0xc2c3dc42098ae2 0x73e0e785e29613 0x2d7e017897b0019) (w 0x1f22584cb090f29 0x2b925c2c7db1196 0xb743d24ae58726 0x15862b080229717)))) (q (q (q (w 0x1f8a10ec21d03d1 0x42c2584b8f88a6 0x200e27488028217 0x1efa085c1130215) (w 0x1ea25c8c7ad061e 0x1ed25cac7b30986 0x164c5c849bb9376 0x1e9235ec60b0d7a)) (q (w 0x17e448c877b0e22 0x247e0b1891e9723 0x1fea568cad10d1d 0x2e663ed8b978986) (w 0x11e25cdc4c30fe9 0xe142088b810bd6 0x2d521c2c9f70706 0x2e0458f88e90056))) (q (q (w 0x1e6418c88728bd7 0x1c163a0870514f6 0x25a253dcb8108f1 0x1402382c70509d2) (w 0x153c1c24501805a 0x16944bb415582aa 0x25de52b802e870b 0x1ef252bc4c30fb9)) (q (w 0x21ca5cec7990626 0x21ce3cc87bd0626 0x2e7e3df83130f35 0x5525d0c1930421) (w 0x9c3fa4ba39072 0xc845d2c59b0f0a 0x1c7c169887b0f32 0x2132169c5e11312)))))) (q (q (q (q (q (w 0x1c62426c81f08be 0x1d0459e4ba78a72 0x22a43ce4b3d968e 0x22142fc479d8f82) (w 0x6d45d081e89753 0x2eb622988ca9757 0x2d163fb84e11689 0x5cc1084baf8a72)) (q (w 0x1a5c1d7816a9763 0x18c4345850d0916 0x27ec07b80fd124a 0x2e94140818b124e) (w 0x1fc43fa87cd0f0a 0x1c7c43d888b0ede 0x1bfc45187250c82 0x219c30381ff0e4e))) (q (q (w 0xd2c3f985e10e3a 0x72c5a187f70c52 0x1fc20b5c4e10046 0x13844c486ed05a6) (w 0xb4e11b87f30fee 0xebe3de88a90f31 0x1a5e38e868b90ce 0x151c29c823105a5)) (q (w 0x2e8c1b58303175e 0x8760da821c85a7 0x8c10d82bf1755 0x16cc1be837f0aae) (w 0x86e1b88539104e 0x8c15f893505e9 0xdac25980bf06fe 0x14dc10288270a8e)))) (q (q (q (w 0xdc429c85b30436 0x13e401783690382 0x12cc05f82d3029e 0x20ea10dcba306d6) (w 0x178215fc60106fe 0x138411b87f30d2e 0x14e430082ef0fee 0x86e10d86190436)) (q (w 0xbfa169c6bd0c0d 0x8b41af82650526 0x2cda177c5390aae 0xa3e3fb8265051e) (w 0x293c29c82ef0a8e 0xbbc2a9828e85df 0x18a42708539149e 0x24070896b01ba))) (q (q (w 0x86c1b5814f0966 0x1eaa147c1c11746 0x1e6412d82c5858a 0x125c052826505ff) (w 0x178438e882b078a 0x2c8c3f980190a72 0x155c29b815f02fe 0x954591820e8c53)) (q (w 0x64c0cc819b02e6 0xe2431482230422 0x64e2d980b10a72 0x187c0c9837d104d) (w 0xda40e083710a72 0x37400f80e11702 0x12cc4b5801d038e 0x2c181821b0012))))) (q (q (q (q (w 0x2e8c1b5814f005e 0x2d0a070c28f09f2 0x2daa0c9c7f71316 0x86c07084b3029e) (w 0x3865d1836b0012 0x666116829306bd 0x12b20cdc98b1651 0x3865d1836b01c2)) (q (w 0x83e30385930f39 0x14e43fb84e11679 0x2e8c1b583030c36 0x38607085430a9e) (w 0x1fdc5a3874105a5 0xa3e26187948437 0x2e8c1b580e10959 0x18a6252896481c3))) (q (q (w 0x151c0b5469781c2 0x104429c8ba70a36 0x134c5d1837d0d2e 0x5ae07084d10462) (w 0x1fcc2f0887f0fe9 0x20fc0da82c90596 0x134425b853902d6 0x70407084a715f6)) (q (w 0x10f41178a2e82d7 0xbbc0848503005a 0x64c2a38b5703e6 0x2c2708539168a) (w 0x1fd20c9c37d06d2 0x1af638f887b1722 0x1d7a376c7f30bc2 0x21ec42187c50c7e)))) (q (q (q (w 0x18fe3f985e10e3e 0x155c0ab8255053e 0x29c31f48278a72 0x14e441385470032) (w 0x93c054863e904f 0x1bb41178961104e 0x14e40c9861f141a 0x138420884b70382)) (q (w 0x134c237837d0012 0x5ac5d18afb08e6 0x5ae34b80e109a2 0x5ae0b58b8901c1) (w 0x8dc3fb862710e5 0x64c313821a8327 0x150c27085390d2e 0x186c0b5854f0aa2))) (q (q (w 0x9b4164416b82d6 0x7760ee85768437 0x7a2127c54f0711 0x8f40ad822b04da) (w 0x259438c422b8376 0x14e45d1836b06fa 0x8f411f8b388c7f 0x5ac5c64697896a)) (q (w 0x21ec421463f8c7e 0x18fc2a783868ddb 0x1fdc5b78704870f 0x14e41c381930c4e) (w 0x704521863f0aa2 0x25b44dd419382d6 0x1f0c16e8788870f 0x3840c98b888c7f))))))) (q (q (q (q (q (q (w 0x1c660b58abc8e0b 0x64c0708411049d 0x13a41d741938e0a 0x178438e8867049f) (w 0x209e51c88aa8e0b 0x20043e1879f0f12 0x10fa382c7050ee6 0x87401785ad0baa)) (q (w 0x8dc0ad870504da 0x151c3fb8a2b0016 0x2bec11885390a8a 0x64c07084110756) (w 0x1c640b584b50186 0x8742548696843b 0xbba10ec0e102d6 0x2d5c0cd81f309d2))) (q (q (w 0x2cb41be87f70a8e 0x31c08184b70a72 0xdac25a80e30012 0x70410e81550822) (w 0x5560c9816b01c2 0x3840aa84d11711 0xbc06184b481c3 0x5ac52180e082ab)) (q (w 0x3860c985430382 0xba0b5c021158d 0x19424b419b87ca 0x2ac20e0c47508fa) (w 0x2bec2fc850b0396 0x182c30381ff096e 0xbbe17185f8843b 0xeae1f485a70ae1)))) (q (q (q (w 0x11d21f2c5a9143d 0x11f22d3c47d14ba 0x22bc304469795f6 0x1c6626187c88e0b) (w 0x1f4a3e4c9410e21 0x2bec25747198e32 0x21ce1f588389077 0x19c34b487f8966)) (q (w 0x38e07184b48d2f 0x204203dc07b0019 0x17c23e48af891e 0x1c7443388d8926b) (w 0x25b62c985e112d7 0x9d450fc22f0f31 0x1fbc29c896c945f 0x111c07c850c92db))) (q (q (w 0x6c31886dd103e 0x25b64b687f09473 0x17d2266c2e50999 0x8545454a4f87fe) (w 0x29761f18416842b 0x21ec1708a930bf1 0x2a2e39486450e3e 0x6ec4da882f0019)) (q (w 0x132417085f89527 0x13bc40f86311563 0x1b642234abd89da 0xfec51c46d98a1a) (w 0x227428481d70b3e 0x1bfc54f85f90c0e 0x222c493887b10ce 0x178438f871d0e4e))))) (q (q (q (q (w 0x14e43ec87f5110a 0x28e627485570752 0x148a17dc2fb0c01 0x8dc4c545238836) (w 0x262e3058625075e 0x2a7e17985830c01 0x178438e88671315 0x1fbc27485391472)) (q (w 0x28e602d800c9317 0x2a4e4238a9303a5 0x2bec563c1bb0ae5 0x138430485911526) (w 0x105a549c96d1316 0xf8c2278381099e 0x279c2b84b298b0a 0x164411e823f13cf))) (q (q (w 0x19c5a84b2d8c0e 0x21fa59bcafb0d2e 0x259c50f4b43817e 0x219c27482310f56) (w 0x2d1629c85e10e3a 0x14142638a991579 0x2a4c4118711062a 0x263c3d587f50f7a)) (q (w 0x1c74433871f10f6 0xa042f187290c8a 0x14e43b78b450f0a 0x2a4e57d81d28a0b) (w 0x2ca427085050456 0x262c4c787ab0aae 0x219c5968b4512da 0xa043d585e30e3a)))) (q (q (q (w 0x14e45a28785131e 0x2d5a115c76f12da 0x8ac26882fb153e 0x155c4b6898b1652) (w 0x2a945a187aa8457 0xa042f1871f10f6 0x1fd457d8b370f0a 0x15ec2c18587129a)) (q (w 0x25b44c5876f0456 0xba115c5570a72 0x192a17dc323064a 0x18c436e881f088e) (w 0x6fc01743238036 0x192e11e89e68a0b 0x7a2115c22b0fe5 0xf940aa496d82ae))) (q (q (w 0x1eda1f2c3eb0756 0x1efa4c5c7a70d1e 0x1bc24f3c7ad0d1e 0x16a40de4a9987d6) (w 0x2af600681bd805e 0x6f251bc00b146d 0x14e42f041bd8756 0x1c744518bac965b)) (q (w 0x1fbc3e687d90bc2 0x8ac2a98539166f 0xa7c3ae4b4389d2 0x2d0e5a187f2968b) (w 0x64c4fb8a0b1299 0xf8c2ea84168327 0x24a25a3c585082f 0x27ec32b80fd81fa)))))) (q (q (q (q (q (w 0xd7c04f847c96a3 0x11d424b82a504da 0x27e2a9822d168e 0x2d1e3bd899d0ef9) (w 0xb7413e894b1045 0x1e1404f87bd16a2 0x1a7444581930462 0x1c9c37f821d113a)) (q (w 0x181c2cf871f10f6 0x219c30583090fde 0x1f345a185e10e3a 0x13a429c822b0aa6) (w 0x1a6c5c9409f8fea 0x3840e089290f0a 0xb5c2fb857b03a2 0x1eac4ea86cb0cfa))) (q (q (w 0x22740c5821d013e 0x219c37f89270c16 0x1c9c445887b0d5e 0x1fd42f0871f0e3a) (w 0x14e424c87ef0f9a 0x2d0c274822b0aa6 0xfac57d8a0a813f 0x192c0068587129a)) (q (w 0x27c3f94193847a 0x154c29c8b3c813f 0x27e04f84e90456 0x201c5a082f116a9) (w 0x2a1c23e83e30b8e 0x134425784ad0c02 0x14e459b858301c2 0x13a404f822b0aa6)))) (q (q (q (w 0x13542528b3e843b 0xb5c20b8a9e85af 0x242a16bc58301c2 0x1eac2f0871d10ce) (w 0x27c29c821d05ae 0x15a204fc7f309d2 0x6be34886d5035e 0x8ac2a985391345)) (q (w 0x261204fc7f3013e 0x1e5210ec94d0b52 0x25340de422b88a6 0xae418680b685af) (w 0x409982f1856a 0x160e2478a7c89ab 0x1b6c223841f0a45 0x131c264850d0c62))) (q (q (w 0x1fda291c8e70242 0x1a3c3af409f813e 0x17d22d4c74f0ea2 0x5b40cf464b898e) (w 0x67e5798afa82db 0x1e1a348c6f11525 0x11d236ac7bf04fa 0x18c551489d891e)) (q (w 0x252e02c800c9217 0x1fd24c2c98b0fa5 0x1c7c43d82311086 0x187c25b85390bc2) (w 0x8a549c09f0c32 0x2a7e0708417882e 0x29aa579c8851085 0x16944da857107d6))))) (q (q (q (q (w 0x2cf627d8b60966f 0x38420b8b37013d 0x1bb438f44179526 0x8c451b8a6c9527) (w 0x1b4a20bc417003a 0x1c644c54b378792 0x173c20b47198fa6 0x1a5e00e8696882f)) (q (w 0x262e04f85a5158d 0x2b1e5218b611705 0x56c17a81b7107e 0x262c18085a5136a) (w 0x27c30c809f02d6 0x290c440884e9687 0x2fc3148881813e 0x7c1c246298046))) (q (q (w 0x15ca314c09f0c52 0x13ec27c85a50a0a 0x2a7c05f809f1102 0x141620b8b430c52) (w 0x17a20a4c1490ae5 0x14141e486298d7a 0x27c30c8539082e 0x20da1e4c09f0c3e)) (q (w 0xce430981bd07ca 0x6fc41f8a4287cb 0x27c2d283e50ae6 0x524573857287cb) (w 0x1e620a4c5a502d6 0x2b0a282c5a9108a 0x14145ca87f510be 0x12540a5819d014e)))) (q (q (q (w 0x2b14011812b03d2 0x12bc404893f017a 0x2b1c00682070676 0x20ac34e8301167a) (w 0x21ec39486450e3a 0x297418485e10e3e 0x52454385d501c2 0x154c1f286190bae)) (q (w 0x184c29c84170792 0x2464124414b813e 0x2cdc3f087810f52 0xe1407788090096) (w 0x26d45a08107067a 0x2974543814b037a 0x3842d286130292 0xf9430c83010baa))) (q (q (w 0x178438f869d10da 0x52629c8417013e 0x1f820a5c3eb0605 0x2e42103c7fb175a) (w 0x290c2708207110a 0x21ec45187190292 0x18642f0871f0e3a 0x154c20b809f0a72)) (q (w 0x1fd20a4c3e50792 0xc0e25b82078dda 0x52604f861f0291 0x52c41484fb1579) (w 0x262c57d81d3047e 0x11ea0e9c149013e 0xfa41e084b50082 0x20b2020c0e112aa)))))))) (q (q (q (q (q (q (q (w 0x104017833d1722 0x21ec2ea86b7001a 0x12dc29c85e90e3e 0x26d40ad82f5036e) (w 0x74c18085530b4a 0x2bec04f8619082e 0x10604f8a430292 0x2d041c2cb5508f9)) (q (w 0x10454384af0783 0x74c070809f0b4a 0x25d2020c1491652 0xbd21e4c4fb09f2) (w 0x123c09642f5836e 0x2f402e847701de 0x2ca400682f50046 0x56c1e4814b005e))) (q (q (w 0x10427c84fb037a 0xc040a480e10aa6 0x27c30c841703a6 0x12dc54985e08083) (w 0x18643fa853903a6 0x29741e043e5813e 0x16941f28a87095e 0x17540a480e1013e)) (q (w 0x6dc5d043c183a6 0x11f217ac5d705ea 0xbd401183e580ba 0x52c52e802f001a) (w 0x13ec30981bd0792 0x1042ab83c109f2 0x18642ea81d30602 0x38420b809f0b4a)))) (q (q (q (w 0x10604f861f0292 0x17840a4c2070e3d 0xbd625b853903a7 0x21ec3bd88230f49) (w 0x24642fb43c18e3e 0x1c7c43d83c10793 0x105e2f087f50783 0x1e12020c5cf0081)) (q (w 0x14165218309169e 0x14122abc10d1485 0x290a282c4af0162 0x1ecc3c58b790612) (w 0x12bc05885050f8a 0x175657987f48a0b 0x1c7c35783030a09 0xc0e04f8619165a))) (q (q (w 0xbd604f861905e9 0x31a282c121011d 0x1a5c25789350aae 0xc0c04f85cf01c2) (w 0x21ec2ea42f585ea 0x2cb42abc71f0607 0xbd604f861905ea 0x18c42ca8597103d)) (q (w 0x26c44a489ff0afe 0x1eac3c287f104fa 0x10043e687ef0f7a 0xf0438388a30c8a) (w 0x1784392871d0e52 0x271c46b45d59086 0x9240a688cf0d86 0xb344688949098e))))) (q (q (q (q (w 0x1ef43d58785134e 0x1c7434e88a30ede 0x154c2f487630e3e 0x210c59885390baa) (w 0x2a342bf85228bab 0x1ef43d587f10eb2 0x1c9c38386ff0fde 0xea445785e10e4a)) (q (w 0x210c25b85d50382 0x173c0708b310a72 0x1fd417a84e10082 0x1864596871f10f6) (w 0x155c2f042f5813e 0x27c29c861905ea 0x148e54687aa85eb 0x26c436181311099))) (q (q (w 0x4c634e827d059a 0x1f622eac4530ca1 0x1fd235ec7ef175a 0x1c7c43d861916d2) (w 0x1e84282875e8ddb 0x8c4376477b8f8a 0x12dc04f82f5165a 0x1ef451e87848ddb)) (q (w 0x131c2bf88ce908b 0x25242cb85950cae 0x223418887111046 0x1fd43de87850f32) (w 0x2cc43f887ef0f9a 0x1c1c38f887b0082 0x178c38e882b0e4a 0xbd42e383351012)))) (q (q (q (w 0xc4604f86190a72 0x1f62404ca570ffd 0x704596871d0baa 0x10459886ed0622) (w 0x1e62188c5cf01c2 0x17563f7876f0e2e 0x1c1c38f87631662 0x17a438e882b0e4a)) (q (w 0x171c0208539066a 0xc442a9809f05ea 0x149a188c2f50462 0x212c29346ed9042) (w 0xe4c1c689290b2a 0x1fbc3e68799111a 0x2cc429c82370fe2 0x1c7445187250e0e))) (q (q (w 0x1d8c11b85d48e2f 0x1c1c41587170aa6 0x2cb438f87250e3a 0xbd40208b310a72) (w 0x1f32020c31109c2 0x1c7445183118d7a 0xbd411880408bab 0x208427589288083)) (q (w 0x1b0c22e845f1096 0x27c30f804085eb 0x27e48f879e8083 0x1fca1d5c94d0755) (w 0xfa434840418082 0xeac07188288d23 0x8fc0c940e387d2 0x12ba0c9c83f0b66)))))) (q (q (q (q (q (w 0x4345aa4385870a 0x12d21d5c4af08fa 0x40c01746bd880e 0x1f6c5cb89e68207) (w 0x27e04f87f88e2f 0xd7a3edc4d31221 0x4440564821844e 0xb443de484b820e)) (q (w 0xfa4378484d8f56 0x217e0ed882e8de3 0x1b0425a8407095d 0x2f44804045808a) (w 0x1e1413e87bc8d83 0x244613e87849103 0xd5c0f680f30d25 0xcec30a40f386aa))) (q (q (w 0xd5e0158b7483db 0x1e943c785050e9d 0x2a34185818c8a0b 0x2bbc25a418d85a2) (w 0x2cec3fb4693895a 0x1ef42748ad09233 0x255609f800c927f 0x19415184910209)) (q (w 0x25d64d089f0820b 0x1f643ac830f00a1 0x1ef43d587850fee 0x14fe29f876e80a3) (w 0x1eac3fa893f0fed 0x262e15585ee927f 0x1fd44428627127d 0x115e22b80d4927f)))) (q (q (q (w 0x24fa4d0c4930bdd 0x9a43a8493f8c36 0x11041e6426984ce 0x9bc46a49a78716) (w 0x26b44d8c6b911ab 0x1ee43ca8755135b 0x1e543dc875504de 0xd5c30a49e79612)) (q (w 0x9a4137874a93ff 0x235e22f88d6947b 0x254a52bc67b016d 0x24fa52ec9eb0d72) (w 0x474285493f8c42 0x4744444a9389d6 0xa9455d411d861a 0x118e0f38462861b))) (q (q (w 0x28f2407c243101d 0xac41c348898696 0x92e140824a870f 0x2a1a41ec1151079) (w 0x7410e46b78d6e 0x242e269890a843b 0x17aa46ec4b911b9 0x13e407145eb88e6)) (q (w 0x257e00e895e81c7 0x11d22e4c48f0b91 0x115425143c5878a 0x257e17b895e8947) (w 0x9a2e4c0130b91 0x24fc3f940278b36 0x24e637f89388b37 0x267249fc6170fe9))))) (q (q (q (q (w 0x4844e54a3d8e7e 0x114c508868e953f 0x1aa446a4abb8986 0xfe400246a991c2) (w 0x2eb44d985090066 0x1ba437f8a470da6 0x17e439a87370dc2 0x145428982d10986)) (q (w 0x2354469808e800b 0x60a469c12104de 0x2af60d481a50402 0x1f8c45588ad0e21) (w 0x1f8e3dc87e10f2a 0x269a456c54f1341 0x14241b8854f0926 0x1bfc5238311090a))) (q (q (w 0x1cd439b86e10dd2 0x221431687110eb2 0x1fdc22987bd09d2 0x1e143fa87d90c36) (w 0xfac2bc43118c42 0x16f62de81bf15c2 0x262a316c3eb02a9 0x20da4c5c4930aaa)) (q (w 0x268601484fb0c5a 0x8fc2de49a7847a 0x269c561c02f0b7b 0x29144d3802e958f) (w 0x130c37249a78b7a 0x8c41884ae788a6 0x1d62188c5df0b36 0x1e643fa84e915ce)))) (q (q (q (w 0x12ca573c7bd0fee 0x189c1884aef87d2 0x206e40d85f88623 0x24da1c4c4130711) (w 0x97244bc50d112e 0x2b342574b2d84ce 0xa5c5094acd896a 0x2cde2e681a69427)) (q (w 0x2cf63d087110ef1 0x83e1078b9f0c15 0x2af25a1c6dd088d 0x130c5b44b5182ba) (w 0xc0e181873e96c3 0x1c5c3fd4b6b92d2 0x2dbe47689688e2f 0x2dd61118173034d))) (q (q (w 0x24225c1c183034d 0x1fec3ba87a102c6 0xa4015862c9213 0x206a5c4c8390c5b) (w 0x1c143fb4b8d84ce 0x1fe03f84ae972f 0x286c12f80710ea1 0x2d9e2bd8b66973f)) (q (w 0x1dba29fc53f0fdd 0x1f343f7879915ca 0x14fe29f87cc95cb 0x14ca5d0c4330799) (w 0x14b25d1c52f0876 0x14b25d2c4370866 0x27b25d3c533156e 0x2eae3ec87f709d2))))))) (q (q (q (q (q (q (w 0x1e024bbcb8912ed 0x2b9c3ec47e38fc6 0x1e141b2824e95cf 0x2182127c7d909d2) (w 0x256c16448619112 0x2adc0e280c30462 0x150c299852d0b5e 0x2e26310816b0622)) (q (w 0x253400680bf10e9 0x2e9a43ac23f12ee 0x12b425780c313b2 0x105420685d892ef) (w 0x2fc29784df0402 0xdb40aa84b50b5e 0x21d400689771712 0x188411f83110a86))) (q (q (w 0x2126040884890eb 0x21d6313823d10e9 0x25de3dc88ab0f29 0x276639a86e91755) (w 0x16b429683a115c1 0x8fc188854310ea 0x225442a852e90eb 0xfac41b4855974e)) (q (w 0x1e841478b3c9713 0x1af447f4b3d8f22 0x10dc219817c8d7b 0x12dc12787f682fb) (w 0xccc0618231095e 0xc442a18855064a 0xe845a4424f90ea 0x16b45d2852d096a)))) (q (q (q (w 0x8f41888543049e 0x31435e8846849f 0x6ec2c385728667 0x1e8c4a987608d7b) (w 0x254c3ac48758f1a 0x2ebe3c288ff8f32 0x16e40df8b890af1 0x21ce43985789713)) (q (w 0x2ece21c843d0a59 0x1f125dac5430a06 0x2ea2533c78b14ce 0x21ec59e8a6716ca) (w 0x181c3a0873f0d4e 0x14cc2c8815f0fee 0x150c11884e10a5a 0xc4412782370c42))) (q (q (w 0x256c0e28a18976f 0x2edc1b6814f02d6 0x2ed4014823f001a 0xc441188621049e) (w 0x256e5c4802e82d7 0x299a115c22b0909 0x1a94373822b1536 0x17d445487c49537)) (q (w 0x2a6e54d887b167a 0x21ec11585f514cd 0x1d0439f86a70dd2 0xc4c3d0422b9536) (w 0x8ac3f14a678f8a 0x12144a085fa8457 0x2e3c3e3878d100a 0x12dc2bd82370456))))) (q (q (q (q (w 0x341f5814f0ae2 0xe2c0af895b047e 0x5ac2d184c50a5e 0x2ecc31084e10462) (w 0x8f4188824f0a86 0x8ae47c860682d7 0x2cb20b5c62702d5 0x118c2ec424f8d4e)) (q (w 0x16fc1d0852c8bf7 0x23e619b8ade8fc7 0x1704006839d0a59 0x2a6e15186f692b7) (w 0xbc1d185c112f5 0x186c0b5497b8016 0x2e941b68ba6965b 0x2e261d18ba6967b))) (q (q (w 0x12d22dcc5b914e9 0x1eaa5c7cbb3174a 0x2ece3ac879911a6 0x1ae612e86b91615) (w 0x32585c9f70af1 0x1e2a5dac6f5126a 0x1f143d0875f14ba 0x26c45604a5d8f66)) (q (w 0x221e24688869363 0x1ae213fc27f11a9 0x12044c046b980e2 0x120639a887b0dd2) (w 0xa8c40880e10bdd 0x194151819f0922 0x11ea0cfc49114fa 0x13e4563481180b6)))) (q (q (q (w 0x268601589a09583 0x2b1e09580e515ed 0x16ee27c85bb0d21 0x8f44d085bd005e) (w 0x268616e8b8c8d23 0x5cc131823b12c5 0x13e427d8613005e 0x66c0be800c84c7)) (q (w 0x2e9a0becac9005e 0x30c424496396e2 0x5d45714af78672 0x16fe2df89fe95c7) (w 0x1ef25c6c3a30a59 0x2ece0258ba79766 0x12d45dbc36d0a59 0x2ee630a810d159a))) (q (q (w 0x1eaa5ddc1210eb1 0x258a0c6c799031a 0x5524b1c4f909f6 0x13ec5c44bbd8fc6) (w 0x7c5624b8989f2 0x2b1634983ef159a 0xb225dfcb1f08e9 0x6d410f84510bf6)) (q (w 0x17ee57d84cf094e 0x1ac25e0c2dd039d 0x1a74358c7f516ca 0x202c2f28bc38e3e) (w 0x11f40258bc58fe6 0x11442ec4bc78382 0x17ec11b8bc69793 0xbc30f86190c26)))))) (q (q (q (q (q (w 0x186c27c84fb0b56 0x243e093890e9797 0x2f3638e882b11fd 0xce401787e31071) (w 0x2f2c47c85ab0c2a 0x2ef24b1c9631797 0x258c47c8a2b13ee 0x2a0c23a49639796)) (q (w 0x14a41638210977b 0x1e125e5c36f0966 0x1fcc16589890c7a 0xdb429b82050592) (w 0x70411b8bcb0956 0x20fc2eb85cf01c2 0x151c2d5861b107a 0x13e44bd883712c6))) (q (q (w 0x14a41b7498989f6 0x87c2e7821101c2 0x16ac41e883f036a 0x262457d84a5106e) (w 0x258c27c84fb12f6 0x258c5ad8a42907b 0x51c0c04989907a 0xbc4c484330a6e)) (q (w 0xce447c82370a8e 0x16ac41e89631486 0x1ecc5bc87c4828f 0x208c58a87a4907b) (w 0x258e43d86af107a 0x29d24c4ca8308f9 0x740e34a838b82 0x14a42598211018e)))) (q (q (q (w 0x1eaa294c00906da 0x57c17f4b158792 0x1d8c29489e50a6e 0x13ec30f85d70c26) (w 0x51c0e085470b56 0x20ac27c84fb12f6 0x14e430d85e10e3a 0x2c7c17e80c685ff)) (q (w 0xbfc3f9452981c2 0x13ec0a380090a52 0xf1217fc61b0c32 0x3430d81471312) (w 0x13e427d897b05fe 0xf1453080e0878b 0x267a17fc83f05fe 0x1424549811f088a))) (q (q (w 0x261442187c50a16 0x1c7c393887b0dfe 0x7ac30f8b35078b 0x12dc57d81cb107e) (w 0x13840a3853905fe 0x29217fc6190c36 0x704156849701ba 0x5fc23b80c71646)) (q (w 0x14bc5c084b306d2 0x640048b3d0a5a 0x298420585d881bb 0x8040bf8bc70706) (w 0x51c06e83a30a6a 0x187c30d86191506 0x13e42d582ff005e 0x9d43cc420189f6))))) (q (q (q (q (w 0x1fcc2f2876f088b 0x184c0ef821102fe 0x87c22883c50bb2 0x12dc57d84cf0396) (w 0x7ac541861f0402 0x13840a382ff005e 0x16ac30d84fb09f2 0xeac30a417f8c32)) (q (w 0x1abc5a7883c8403 0x1fcc3c285e90e3e 0x186425781c10162 0x1fca17fc3090c36) (w 0x12dc30f853903a6 0x187c2e780e105fe 0x186c30c8a430a8e 0x74e29c817f028e))) (q (q (w 0x89c1af819103d1 0xbfe40a800c8323 0x27dc1d585ab0c29 0x14a60bf8147095a) (w 0xcfa2ebcb2b0bc9 0x12419848159506 0x5fc30a8147096a 0xbc21985348663)) (q (w 0x185440a833b02ee 0x26260158bb8902b 0x26240a388150661 0x14d2198c17f03a6) (w 0xcfc2df820b0746 0x1d8c43848158c2a 0x2052438c7f3040e 0x215240ac009045e)))) (q (q (q (w 0x5f24cfc6150b7e 0x21c440a899f0676 0x185430f89890662 0x186c0e9817f028e) (w 0x16ac29484d1096e 0x5fe4cc85e482fb 0x2ad410285cf0ae5 0x16d44b283eb0746)) (q (w 0x74c06e8b8883a7 0x20fc387861f14ee 0x51c30d84f909f6 0x60206ec17d0b6a) (w 0xcf42b9883b0372 0x82c2a385cf021a 0xe8c55a852d112a 0x37458d86b701c6))) (q (q (w 0x3760be85b5028e 0x1e2a060c0c11599 0x2e443d987c513d6 0x1ca443d86450b52) (w 0x5f62f081478e3e 0x6e6166827d0c79 0x74e3c382d50ff5 0x8411e8b5115c9)) (q (w 0x179439287071662 0x7942ec43319016 0x2b94294c2290352 0x1c943838b3110de) (w 0xcc4228880b0bca 0x28411b83310046 0x11d424b80630146 0x10427d84f908fa)))))))))) (q (q (q (q (w 0x28630d81c101ba 0x1762198c37f15c1 0x8c41f821f16ce 0x21bc3fa833108a2) (w 0x202c2f2871f10f6 0x10430c84fb09f2 0x2fc11b80dd0c36 0x26a458f8a810462)) (q (w 0x186c3f9861f0142 0x4c62ca81308143 0x19ac31c857f0fe1 0x11dc24b808500aa) (w 0x1ac402580d9006e 0x1a743618b910802 0x179438f83c110f6 0x70459884651016))) (q (q (w 0x14ec13e8bc08663 0x1fbc3e687bd0f0a 0x15fc33689fa8c7b 0x288408e888b00ee) (w 0x24a413e88bd0066 0x1ef43c287ab16ca 0x2143f887ef0f9a 0x18f40258477092e)) (q (w 0x7043fa833104ae 0x2a342ae82b880ef 0x1c7443d86af0e06 0x14ec16885e10e3e) (w 0x1fc43de87ab0726 0x2c43fa87ef0f9a 0x138406e8077163e 0x187c05086190c36)))) (q (q (w 0x17ea03bc61b0fe6 0x28627c85b3066e 0x175c0bf806504a9 0x1794581826502e6) (w 0x79410883c50bc2 0x1764309846303be 0x7ac2d9821f0142 0x12dc30c84e1107e)) (w 0x133c2288afb0396 0x186c02084f900ee 0x186c3f9861f01ba 0xef))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,37782732338144391738171451),(13,224855228514332),(18,92367500042293),(19,114852638899395477320933406),(30,15532527819528014561299),(31,106663500767381),(32,136355080093915),(34,8634076146023695310995),(38,92367097372725),(39,1531274456545533971),(40,9371900858131054755992),(52,7969952814327376576658),(59,9408893442514921103560),(61,873798943896707223),(63,999920078253392023),(71,10330428913095199105044),(73,10330505479787026522132),(79,767597786244073872459924201513),(96,70730351788226114873450643),(106,126941897095516477280682037),(110,1148544913271070920),(112,129758010237125),(113,140203504918735),(121,29231214808626033813761762493379106538569716686866),(124,210015244001311),(126,4464575988281276620831),(127,14094708658021329199135),(128,1765463285496799278),(129,113261375922331),(130,9187437915495692705928),(133,990912328102043799),(142,4464404832802799288351),(152,4650140955430118774906590155212896360603172903),(154,1315105519970877477),(157,1342132618984276011),(158,15790854302951153106979),(160,12080996517),(161,1044931881915932808),(163,933482959032199941713352687678),(164,1697995610870202460),(165,1062978719441445059),(167,120960977551519),(168,846849518089003829400718295062),(170,8191340770308690239662),(176,11437553318590417281059),(181,1144051209248342203),(182,58337459986447837324140680),(190,5111642645316998657420731444068414),(191,1693459025222631545),(195,6490680577825688097965428208623653),(196,6166585411447797499450269177774088),(197,1585335794620014665),(198,6863008519278859657242),(200,4787126568747871563520468321624224),(201,9408897946114548474043),(204,7121298999747462635680),(205,986399931912011934),(207,1121516718034165913),(215,534984030597854537199767943973984578928679),(216,1342130966160039973),(220,66498779274552056658485301),(222,1062978719373877406),(224,9150575969589370847413),(225,7084387493899240202298),(231,4464580473188065386516),(233,9298194940026801332283),(238,1062978718233239725),(246,1148548761762848943),(247,207264250765382),(248,792373505903281064101879808032),(249,112163139592373),(250,1143997876691984407),(252,2804103279580172009500),(254,14094708658021329199151),(256,631421359313156291690329833658),(259,1878139595965022300),(260,129758144315567),(263,115461049885357061880930398),(266,96718677547956825762406441),(267,7859218298442515480729),(269,7527140881267734954138),(270,129206173687981),(277,4686036005155095937084),(293,11363739314099805511700),(295,15532451278127773425686),(305,77077249234678970093740184),(308,864774695164502069),(310,112163139592379),(319,1715907196115935257),(327,954863184950042678),(351,626468994619286449688080244892),(354,105565599031351),(361,115461049885357062149365854),(363,1058466319895347356),(364,208915598368797),(371,22971952030670855738851356),(374,1044962120566325414),(375,1711436584051974189),(376,6369374840932010755901634736521234),(377,139101912670395),(378,1032478566570521166631907287079),(381,113262651236539),(382,138554371817629),(383,70126220861262033367408786),(384,1135012671898730676),(385,1725017209976651962),(386,1135019818925662394),(390,70125113998057619821199513),(392,16711991508),(401,7139640936789631352590051137781785),(404,869295345141883030),(409,8634076146023695605907),(410,1148548761762881719),(416,1144019871287689398),(417,14094177263506634293307),(418,837753097467387927),(419,131407344656581),(423,572025880273657921),(427,932350688801276086),(434,1724930340504117301),(442,6896229738623997239905925789351954),(444,3099395315892465532956),(450,67103500542409780936261790),(451,1144019870682701883),(452,130306356609221),(454,188022797180995),(456,108202919607636519910236233),(467,70126184012814281074090120),(469,67103500542409780936302778),(471,1720480622986649694),(480,13909709824972119056492),(481,8781713147908308115632),(484,14020390286112150356027),(493,27203708975719462916685852),(498,990909029164490899),(502,119860459299015),(508,186922681638989),(514,864793395117137981),(523,76169411023214437332779112),(526,210015244394575),(530,28714792440736857998065692),(532,210015244378174),(533,14027415752),(534,114912388505794),(538,1144028117624897718),(546,100063678767145),(555,314474551308705532734333165588),(556,27717001278),(560,218259165700130),(561,15906611389),(575,1116998272919437369),(576,14056842353321668034585),(580,544992735221301270),(593,12765709898993914953754),(608,1720568580225597519),(610,129208187412678),(614,1711436583582212125),(618,6369374840932010755901634401034268),(619,77077655076579184211435710),(620,139103053717676),(621,8707908147868977348784),(634,227057674633295),(638,17047478490),(640,17047478447),(642,693304457302162990262806577172),(647,193521361985568),(657,1711470121371664449),(658,13208440772759567261734),(660,71939646493170526301003912),(664,56830784941256283964941296782155374614),(671,126457260343401),(683,1697995612212428986),(688,9408902456310238666908),(692,7343049350197241128486661276581930),(705,990909029500231833),(708,139104127639708),(709,185272944148510),(717,14228603000),(720,4095654622004349616158),(723,66498779297111294199693458),(724,114857250887196314448920600),(732,1058473471284469929),(733,9408897943915122516155),(734,1148547112294113455),(735,77077544396107593316516022),(740,527423211493718783650184741012),(746,1697983517584588894),(750,28253634642),(755,4686036011203080921141),(756,13872816333525359730792),(757,8634062631925674623125),(770,96718751605150747711578137),(788,623979815102172696469522153564),(789,213859441066002),(790,8670969634170376511647),(791,216058464321554),(792,216059135492124),(793,218257487577106),(794,220456510832658),(795,222655534088210),(796,220457182003228),(797,224855362748446),(798,69520614190260754257485844),(799,9150449850652828827709),(800,3481897),(801,4464526443738177142804),(802,3547457),(803,188572553150496),(804,3252489),(805,208915598770253),(806,3416427),(807,217708402933788),(808,27716763730),(809,222656205258780),(810,3514715),(811,213860246470686),(812,3449141),(813,217708537167902),(814,23576045938027306682605586),(815,139649251500085),(816,7121298999747328417952),(817,12654718653737749102600),(819,3219733),(820,3252501),(823,153387106943006),(824,53882378690630),(826,3449113),(827,3514649),(828,12765570287955625025562),(829,3186971),(830,3219739),(833,23576414872910430543773720),(835,3383643),(836,161083554103324),(837,1860092211435135070),(838,3252519),(839,1711436584052072507),(840,1148547112294326459),(841,999919527357005975),(843,986405429537317021),(845,1270064574820999191),(846,3416373),(847,69827109437496),(848,490950638600290332),(849,66524614680601),(851,3449143),(852,3468357216764927860761),(854,8117526766917053014168),(855,3416379),(857,3416411),(858,1540282755110592543),(859,8670969634170376544442),(860,309504657153562303408113975321),(861,3121473),(862,130857655820461),(864,986394983170023579),(865,27985199186),(867,8523206504556082290853),(869,38386272807148185243189276),(871,3449161),(872,3481929),(873,186923151433748),(874,8486367063999016386617),(876,117278791433828172498010144),(879,187473041522720),(880,3449173),(881,25703686200),(882,3468402262107453055001),(884,3449175),(885,188574767890526),(886,59485062437019034739545715265859993618),(887,11806208974138462511129),(888,1071985918628978861),(890,1058466322244468931),(891,1121523314298650777),(895,3514721),(896,1121523315104096440),(897,15237506058024618016838),(898,4686036005156035461182),(899,3481959),(900,65289410679062857581273236),(904,1711436584052072501),(905,572023680109625406),(906,136901613240344),(907,114857251058347396625285222),(908,114857250977276006262849608),(909,65289853400927223680278678),(912,544987238132809760),(913,118761551593629),(917,9298140916629932441796),(918,981884784526180375),(920,563016481123041336),(921,14630756445),(925,227057674731582),(926,819747501359243321),(929,24093122670),(945,864790095776915513),(957,693322591410818138589370974228),(974,115461049714214774791553118),(996,1544803397839364149),(997,8043757814362546061384),(1005,8154447286008487854235),(1009,1148545463832142019),(1025,139654620708959),(1027,112161730027669),(1028,1135035763185762397),(1029,864791196093849657),(1030,6715371514092491055158),(1031,1116998272918429749),(1032,972894630654976147),(1033,1044962120432017577),(1035,65288746528717261354745992),(1036,1071986469458452675),(1037,4612100382582213353492),(1038,4612231013362907709496),(1039,215509513912350),(1040,58337681405931763935813792),(1041,1711436585125814325),(1042,1720444884026351671),(1043,4686035980413466746921),(1044,1148547112361484495),(1045,3383607),(1046,623996741687014832859635843196),(1047,1062978719374139562),(1048,2878034374362090684444),(1049,140203773485214),(1050,1751970081485447198),(1051,13020651682),(1052,1589435),(1053,999919528095088794),(1054,777502514082241996283697340442),(1055,140202699612334),(1056,23576857711881583510011934),(1057,1711473424000327772),(1058,1878106609810382940),(1059,999920078253678739),(1060,4503170358416448182837680119414930),(1061,7969853728537095381128),(1062,105565599539261),(1063,140201558532283),(1064,986401580642582683),(1065,1148548761763037371),(1066,1044962120968954014),(1067,129208120066218),(1068,16040911006),(1069,131404995608734),(1070,9298217480572712231082),(1071,8707921669112951316645),(1072,54407270264874350743576614),(1073,3137879),(1074,155585995964444),(1075,3383679),(1076,3137913),(1077,1121523865061073065),(1078,3416405),(1081,1071985918628815018),(1082,93701122785877303921459262),(1083,127558852329583),(1084,210015244476478),(1085,3416445),(1086,3121529),(1087,1058466873409495194),(1088,105565196853305),(1089,193520221020191),(1090,14228103261),(1091,1121513418693976233),(1092,810731500172943415),(1093,3449209),(1094,13208364209916567371849),(1095,1720568580225490976),(1096,66801121355896757796634760),(1097,1585335794620129312),(1098,113262516822174),(1099,4685954936513512472608),(1100,25636626494),(1101,1071984270166646953),(1102,990909029500354713),(1103,1121523865061089461),(1104,11585118262331840045082),(1105,3383639),(1106,210562785624134),(1107,572013783028408382),(1108,1720444882952658999),(1109,210015244263479),(1110,136902688047257),(1111,959377234703327385),(1112,129208187412646),(1113,4464580486933705687060),(1114,210015244214327),(1115,193520221249568),(1116,206716306726967),(1117,70124818809618394554597512),(1118,206716306726965),(1119,140203236335782),(1120,8560329690579020873890),(1121,1071984270166581411),(1122,127558852403363),(1123,70126220762173494508462216),(1124,70126220802705891154796680),(1125,1540287703718445129),(1126,206716306628633),(1127,213310356422684),(1128,11363739320698083385380),(1129,292766415063293972),(1130,1396151622572630041),(1131,26106028066),(1132,25636626542),(1133,13208440772759567261766),(1134,193520154091600),(1135,186923151433796),(1136,1540282755110592537),(1137,66527433547798),(1138,1585318752055468057),(1139,544987238132883481),(1140,128656686538949),(1141,206716306726937),(1142,3137847),(1143,1724912745901908006),(1144,4685896368825085386790),(1145,13208364211565901963337),(1146,563001636642324512),(1147,4686036005156035477596),(1148,1148544913472184495),(1149,2892119),(1150,114857103286218826661691484),(1151,1396215950244036661),(1152,13020602514),(1153,767559398163359709213340688439),(1154,1697907642758479940),(1155,4464580490782197825604),(1156,5152356031837970888818363579826270),(1157,986405429872664729),(1158,572023680512360539),(1159,58337681405927365620785305),(1160,98964167204921),(1161,37782326356634788598030361),(1162,65288783480752204265234568),(1163,107214867447988),(1164,139653682085999),(1165,12986931216838931570757),(1166,11437274092115052650534),(1167,11437445232199628939305),(1168,9371950397727291424942),(1169,210015244238879),(1170,210015244181535),(1171,230905831211037),(1172,544992186069491734),(1173,14094177263506634424379),(1174,119860995194963),(1175,70125077064037075755761816),(1176,15200369335909667225608),(1177,71637414930178279128506504),(1178,990909029164687507),(1179,1720444883825385566),(1180,235860075986976),(1181,208915598770267),(1182,60755311598650549368701076),(1183,17114800252),(1184,3121495),(1185,119860995530845),(1186,188025011920966),(1187,28253823032),(1188,208915598319645),(1189,873797844385079445),(1190,15906726044),(1191,16040943774),(1192,25569468472),(1193,1396149973036736537),(1194,106663836426386),(1195,1035927981531652261),(1196,65289410679062857581273238),(1197,77077581330124837706023058),(1198,11806208975238779543577),(1199,869294245160394905),(1200,122607761547410),(1201,1032518162175030324116823908378),(1203,1720444882952609847),(1204,14094177265709348806750),(1205,25301082222),(1206,71333560148283137287602345),(1207,126458804101314),(1208,130857387499718),(1209,1071985919434072238),(1210,14130777953352280350745),(1211,14094267341000431099988),(1212,1071985916481134748),(1213,9408879922368914677918),(1214,89464975092337560468619289),(1215,819747501359702073),(1216,1540282754305286169),(1217,8560293671679284551816),(1218,114857250923228412284469320),(1219,17047437407),(1220,631421359755932199252561453215),(1221,136902687924377),(1222,98967321780281),(1223,139650057699387),(1224,1785951),(1225,520009945263184036115979619685583127019544),(1226,25703497810),(1227,1270046982970499095),(1229,11437553315291949621270),(1230,1720444882952659003),(1231,5172603778516096732432629883125918),(1232,4612100385330925314068),(1233,8634112164370051965032),(1234,109962438058089),(1235,1148547112294138043),(1236,128657827389637),(1237,14757683507487614107671),(1238,37781330218942360199815193),(1239,756688303973269527),(1240,562985691509088281),(1241,188022797279254),(1242,1071986469458256035),(1243,229253677883459),(1244,1589431),(1245,9371810782839703584831),(1246,113262651236535),(1247,102266125508775),(1248,188022796804115),(1249,109414628737170),(1250,1585336893124976672),(1251,188022796754963),(1252,103373414390132628451999768),(1253,209463274078240),(1254,114912791191752),(1255,7748821409414953153040499568238620),(1256,66498779238544706291056787),(1257,136904701575352),(1258,1765480878152605755),(1259,14020939695025891532845),(1260,209474012479558),(1261,8707921676260649328809),(1262,1139539913106489500),(1263,2629947),(1264,990909029164490907),(1265,98966449619093),(1266,1071983718196240559),(1267,64080152809038354181685307),(1268,63477776521375401448882715400312422424),(1269,11806208975238712434713),(1270,188022797279302),(1271,999919527558463685),(1272,11806488200064876847129),(1273,2039932),(1274,115460902113240587350884446),(1275,13624737989),(1276,1711436583984914485),(1278,1121523315305259177),(1279,77077802650524625250238646),(1280,229255355883602),(1281,70125667436420724566597785),(1282,9187518980837935972488),(1283,1396146674501804054),(1284,1540274507968077849),(1285,990912328102273181),(1286,122608432717980),(1287,120960977592474),(1288,25569280082),(1289,1121515067961434281),(1290,9187528014427953094850),(1291,65289078637662383513960584),(1292,1004406083547381919),(1293,11437553318590484504614),(1294,4612231004564197146677),(1295,1482806),(1297,71939609532131683140452521),(1298,102770500966292360578662429),(1299,210015244214303),(1300,66527030845496),(1301,999919527222878402),(1302,229256563884123),(1303,99513922953257),(1304,4612172440176251281428),(1305,209465085796407),(1306,1121523315305283753),(1307,8707921669112951423148),(1308,959373384130699413),(1309,9372022455321329320094),(1310,1873567270283255867),(1311,1531292598890307604),(1312,1711436583985127484),(1314,1148547112294277310),(1315,186925366026308),(1316,22951976982),(1317,188025011920918),(1318,1720444883825385534),(1319,1711436584052170821),(1320,22951977030),(1321,188023401308233),(1322,130857387352233),(1323,14351972229807048187922),(1324,193522570068048),(1325,64382716206256697879199880),(1326,623979815102181710267927199806),(1327,210015244632155),(1328,130305551278274),(1329,995399983804268701),(1330,93700237206988899412795433),(1331,9298023804342151118911),(1332,767598993767958985974502326310),(1333,13020602530),(1334,1589429),(1335,36573511343587040984268856),(1336,37783396402900702310400056),(1337,7139717693908360624947816386887710),(1338,1071984270166581417),(1340,3137883),(1341,8117553799512148492474),(1342,990910679572979865),(1343,100067236446375),(1345,1148545463831879849),(1346,11363757331797856657428),(1347,1058467972988494019),(1348,1396185707835744281),(1349,13909408017268712341533),(1350,1711436585125814331),(1351,1720477324451766382),(1352,14094852773211955413023),(1353,193520221036575),(1354,1711436583582310459),(1355,1720444882751332407),(1356,1071985918628880557),(1357,1121523314298626201),(1358,1121523315103957145),(1359,1715923141249212441),(1360,878300893853974677),(1361,990909029500002452),(1362,1711436585125765173),(1363,210015244574799),(1364,4612172439626495467540),(1365,878304192523108507),(1366,572008834420686870),(1367,1585336896212131920),(1368,208915598417949),(1369,8560262141533687939208),(1370,1148547113099509926),(1371,131405465313438),(1372,7416419876731041923225),(1373,563003835195859003),(1374,574473698252265855907775398024),(1375,1135028616361025692),(1376,1148547112562811067),(1377,9408897943914652590238),(1378,70730351788226114873671831),(1379,972894630386606238),(1380,8191340768108593004690),(1381,7084410014100092207255),(1382,8634076146023695663258),(1383,8376949635118416150647697652203550),(1384,4686035996358868475963),(1385,4686036004055584088123),(1386,70126220762172394527023240),(1387,38388006945223346661892151),(1388,873787398823288983),(1389,11437553315291882373142),(1390,16040845503),(1391,1148544913472209071),(1392,13020651666),(1393,1121527164602540201),(1395,9372081013111668523160),(1396,986405430141468826),(1397,954871434978828435),(1398,9297974234509478453303),(1399,1058466873409659034),(1400,819754098429468729),(1401,1711484419519758461),(1402,103915929772194),(1403,42373645602851976665883055063622156434),(1404,7969952806079764340889),(1405,121510733455532),(1406,127007486189734),(1407,32946032777861764011687964),(1408,1117012562409136213),(1409,126455112474729),(1410,990909029500002451),(1411,1121513418693992617),(1412,7822284278442500808763),(1413,1071985917353828522),(1414,7010591510957521100953),(1415,1040442027928903849),(1416,1148531167496429742),(1417,1693479915003781176),(1418,14020390289414376366188),(1419,3088731),(1420,6936804533563641110676),(1421,1148547113099706558),(1422,8560212598639050645640),(1423,1053963273782206618),(1424,8523265057948307865736),(1425,12215083159),(1426,32946217245302501107204124),(1427,2080863),(1428,1058466323251175625),(1429,100067638714425),(1430,136903896236219),(1431,1891617409095147612),(1432,15705358435),(1433,139654889177183),(1435,8818588603513128140936),(1436,111613651992722),(1437,128658296529007),(1439,1062978718233223341),(1440,589330793994154389098380648603),(1441,1837513183423201352),(1442,9150418326008145838104),(1443,115459500160689885913268276),(1444,986394983572717723),(1445,4612231013360290168885),(1446,1053968770869780564),(1449,100065759666233),(1450,102265185853589),(1451,139650460450984),(1452,38388006882157006745313305),(1454,1053962722549948575),(1455,71939609590682877617750162),(1456,1711473423597674581),(1457,1117009262800502852),(1458,105565196886077),(1460,1711473423597674588),(1461,76170148920002286107746398),(1462,8117553791814291906722),(1463,11474739607242592477278),(1464,113263121064133),(1465,1720480623255085150),(1466,8560118013149727498376),(1467,122608030023835),(1469,94909827262544455701856282),(1470,8191345281054807646370),(1471,8191340768108593004700),(1472,990912328102264981),(1473,4706088536082561923127191480320136),(1474,103371644034197779305365586),(1475,1693419987324641335),(1477,7084387462558729584693),(1478,8781695141206715596994),(1479,1044962121841500314),(1480,14020390289414376366172),(1481,11585118260682169860122),(1482,1135023666812919866),(1483,9371508999878261571646),(1484,1135033564162474077),(1485,16912195669),(1486,105565331120191),(1487,93698835254475031614775334),(1488,70125667467950870230540484),(1489,127558852665510),(1490,127558852665547),(1491,864793395251576852),(1492,208921437380668),(1493,188033535737926),(1494,1540287703718469705),(1495,1396215952123822142),(1496,71938096854073946102120617),(1497,864793395251576981),(1498,581898317464840813677416718498),(1499,1071984270166810819),(1500,5172603779120596576276983425122463),(1501,10201079841),(1502,74961518342876125981745299),(1503,8634067138825112166554),(1505,113950556522483145423921172),(1506,9298276011422533451796),(1508,71939794175221603742843056),(1510,1697957125277859893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2862d983370c29 0x17942bd89630e3d 0x80c3c2880b0bb2 0x28430a83090676) (w 0x23a425780b10382 0x1dc256802d139a 0x37430d80410c32 0x2b820e5c61f0b66)) (q (w 0x12b442380c30336 0x66e03b81cb095e 0x1eca0e5c53b0f99 0x6e63e2878b0372) (w 0x66c23e804b0c7a 0x186c30c81c101ba 0xcc641e878a8337 0x1dc25689f70335))) (q (q (w 0x211438f40778c3e 0x8c43fa880b0bca 0x1dc26884b7046e 0x165c098419b8c3e) (w 0x1c1c32288f30a4e 0xe4c38f87250e52 0x1ecc288853b117a 0x1f4c3ff87c50f16)) (q (w 0x9f43bf41318ff6 0x179436a853b0f6e 0x2e4439a888b0bc2 0x37425b861f0262) (w 0x4c603b84d10336 0x165417a822f0f41 0x1c94383888d0a4e 0x14ec1c985e10e3e)))) (q (q (q (w 0x1fec3e987ff0a22 0x37403b84d10262 0xf1625b884285eb 0x72c3df88b90f35) (w 0x55c0d444778bc2 0x8bc23b41a98452 0xbd41e287351116 0x4c406e819b00ee)) (q (w 0x186c3f940778c3e 0x1dca03bc0770263 0x1e7c04f88d5168a 0x2dec4ef895c813f) (w 0x107c376419b8f12 0x1c0c01d80750bb6 0x24a41c688cb0762 0x1c9438386d10726))) (q (q (w 0x14ec2f0871d1146 0x345de847c8077 0x6e41e0857b037a 0x72c2f083a50dea) (w 0x7642ec40758fde 0x253422882f58aea 0x134c57d84cf094a 0x7045618074883f)) (q (w 0x10420f861909f6 0x13e42d280dd0c36 0xf0445e407580ee 0x11de3df87870ff6) (w 0x15ec23b81cb082d 0x135431544178296 0xc40ea88cf0cf6 0x34468838d0316))))) (q (q (q (q (w 0x1a7435788a30dfe 0x1c9c4458927037a 0x22f42bd871f0e3a 0x1fec3d681d308ee) (w 0x12643df87cf0f0e 0x110c044865c8063 0xcc36883b1076a 0xb340e78725023a)) (q (w 0x24a40f588bd04fa 0x1e2c01d853b0726 0x1f4c3e2802f0f66 0x84c3b183588067) (w 0x17644ed85f30a0e 0xe4c1d884411722 0x1c94368871f10f6 0x14ec2f087290c8a))) (q (q (w 0x14ec2f083c10af6 0xec11d87908113 0x15ec0de800d0112 0x169429d85e10782) (w 0x6c405b8b928113 0x194c31c86950d02 0x92426381d5138e 0x1abc451898511a2)) (q (w 0x474493887b0d3a 0x1c7c38e888b0782 0x1e9c45e827d059a 0x7ac04487b70efe) (w 0xcc01785590932 0x138456084170062 0x10420f861909f6 0x13e42d280dd0c36)))) (q (q (q (w 0xc603a837100ee 0x8bc3fa818d0f79 0x52c259857b0162 0x107c560803107d6) (w 0x186427c85a50082 0xce06e80770c36 0x29aa044c0dd0fdd 0x148c08ec57b037a)) (q (w 0xc43fa80331582 0x21ec03b84fb0c32 0x8bc3c8418d8e3e 0x1d41b8818d0076) (w 0xee27080890062 0x1edc3d3811d1519 0xc43fa80331582 0x21ec03b84fb0c32))) (q (q (w 0x72c2f0803b0e3e 0x187c30d87f30112 0xce35684ae8063 0xc42d285bb10a5) (w 0x18643fa403b80ee 0x161c11485d880eb 0x47625a883b139a 0x134c267894d1791)) (q (w 0x1adc1018a2b0756 0x1dc2d280310c2a 0x37430d8041005e 0x187c421418d8076) (w 0x21ec0c68829096e 0x2240e585e10e3e 0x63603a80770076 0xab40be805b0149)))))) (q (q (q (q (q (w 0x161c4da8019001a 0x12bc41d811d096e 0x41c086833d0222 0x186418486b7065e) (w 0x72c0c6802b0062 0x186c020803b0112 0xee03b85a501ba 0xf8c05d894d1681)) (q (w 0x22654384ad095e 0x1694018803b0c29 0x20bc535403b80ee 0x26d422885d903b2) (w 0x134c57d84cf129a 0xec0c6802b0112 0x37430d85a50082 0xc6098803100ee))) (q (q (w 0xee00f83810b4d 0x11f203bc9e50481 0xb1447f40bb8086 0x1e1438e882b0f32) (w 0x12458f40dd82fe 0x5f61ce836e823b 0x6361fe83f70a11 0x1f120d8c36d12dd)) (q (w 0x9bc04741d391ce 0x2274019408f8242 0x90615289588407 0xb16219836d1599) (w 0x1d2c3bc808f0ef9 0x1414542877a811f 0xc2047c80b011e 0x123c40842038406)))) (q (q (q (w 0x341dc88c2859b 0x13e42da8b5f107e 0x4c1d3435989f6 0x1fcc5e1817e8757) (w 0x186c30c82370c3e 0x12c0188475091e 0x88c5d843b188fa 0x17cc0e787848447)) (q (w 0x1c7c43d8207162a 0x88c58187630bd2 0x16cc0dc8ba70676 0x71c03b861f0fe6) (w 0xfbc005836d0762 0x7402580df0966 0x169c01d847d091e 0x1864018861b08ea))) (q (q (w 0x3201dc5b309f2 0x1de0be88bf02f6 0x37e5818bc30bd1 0x5ee0d081410421) (w 0x1fd20dcc8d50eb9 0x9940e7c7851036 0x1a423d80ad0096 0x1042ec83bd077e)) (q (w 0x5f41b782cb08c6 0x6d441c89610592 0xc430d8337046e 0x129c25b85b30c32) (w 0xec57d821f094a 0x1fd45b281ce815b 0x202c247847b0096 0x172415680a8836b))))) (q (q (q (q (w 0x6d625b81b4839f 0xcde14a801316e9 0x3721d8cb030c51 0xefc1b741b5836a) (w 0x77c0d1800d0bb2 0x5cc11181410366 0x16cc1d881b50676 0x1fcc03b821f096e)) (q (w 0x134c30c8a0d015a 0x1dc30d804115f6 0x187c018803b094a 0x4c156403b907e) (w 0x258403bc0a914b6 0x8f453d40ad891e 0xdf400689a9091e 0x1fca0a0c03b0062))) (q (q (w 0x8f411c81b581ba 0xdf4006861b0282 0x50630f803b0062 0x5e619d81790421) (w 0x1ec43e181b90f3d 0x81c352871f02fe 0x187c50680ad0373 0x87c0d98179047a)) (q (w 0x12dc2698afb08e6 0x18642d9800d0282 0xc401d837d0c36 0x8bc5d3403b907e) (w 0xc44578231015b 0x187c01d847d0096 0x16a442181d28283 0x5e60bf871f10f6)))) (q (q (q (w 0x1e7c3ae827f1085 0x5e43d888010f86 0x8c430f822f02f3 0x138430c8141096e) (w 0xec01888af0c36 0xdf4480803a8283 0x2ec01dc0310282 0xb3411d81788177)) (q (w 0x138430c80310c36 0x1c0048837096e 0x2ee30f803b0176 0x2ea0a0c7630bc9) (w 0x178a08ec03b023a 0x1fcc58187f50782 0xab44f285d90af6 0xf2c1dd83c704ca))) (q (q (w 0x87c52d80a90b92 0x1020d9c3810046 0x11c0d941d38a8a 0x11bc01885b30c36) (w 0x2441b80bb08e6 0x1c27c84fb005e 0x134c50686190076 0x138430c8179023a)) (q (w 0x1c0048837096e 0x186c01d811d0476 0x1e01d82350c3e 0x1c050403b8406) (w 0x2ee1d887f28143 0x6e408ec48f1405 0x12dc30f86190176 0x31c162852d03da))))))) (q (q (q (q (q (q (w 0x1c0508ac909a6 0x74c2d9803b0052 0x73a063c61b0062 0x6e40bcc12b091e) (w 0x240228acd16aa 0x134c05081ed018e 0x16cc30f803b096e 0x1c018802d0052)) (q (w 0x2e82022c61b0c32 0x30c01780a1889a 0x2a2063c4ad095e 0x2f14156804b0106) (w 0xbc22683d70026 0x1852095c48f0256 0x186409541b38672 0x123c063823709a6))) (q (q (w 0xc430d81d3008a 0x28425a40c7800e 0xf32050c333018a 0x6cc25a82c50b96) (w 0x123c05080c70186 0x1c30d803103a6 0x1d74489879e8143 0x5fa062c8010f86)) (q (w 0x48435c40c7979a 0x20043e1875d0f3e 0xc243c2880f018e 0x186419a8615018f) (w 0x4ae30d80070142 0x30c0958437005d 0x11400384ad095e 0x16c457b802e839f)))) (q (q (q (w 0x134c11b823f0256 0x11400380a1039e 0x23343ac40a18c3e 0x18fc0cd875c8257) (w 0xcfc30a419b8f86 0x77e0038614839f 0x434101c2c50969 0x2ec08e81df040f)) (q (w 0x74c30c81cf1312 0x28402280070c36 0x476018803b096e 0x2ec00985cb07ad) (w 0x74c30c811d0b56 0xec25b80a10c36 0x2ea08ec031091e 0xf5c1e68013073e))) (q (q (w 0xeac05d41cf889a 0xcf430a85ab0b96 0x186408e81cf005e 0x114003861b03a6) (w 0x123c01d84b70142 0x186c0dc40458062 0x1aec4f5411d8c32 0x20043e1875d11fa)) (q (w 0x1e120e7c7890f62 0x51c0e7812b8256 0x52409541478612 0x28430c861b0fe6) (w 0x187c022803b096e 0x4c06f87f28077 0x123c0bc83d50096 0x1c744158bae808b))))) (q (q (q (q (w 0x31c26b40a182fe 0x2fc2268b23008a 0x23a42198ba50186 0x18640e984ad095e) (w 0xcd4018803b0c36 0x8fc0414045800e 0x3143c440c7866a 0x5e430a83090142)) (q (w 0x134c23981b3018e 0x1c19a8045096e 0xc401d861b0c32 0x16cc2d88154808b) (w 0xec0038045068e 0x1142f58aa2808b 0x6d2050c0310076 0x2844dc861b008a))) (q (q (w 0x28601d803106fa 0x26e41ab8ac502f1 0x1c30d861516ba 0x1142f5803106fa) (w 0x31601d80a109a6 0x12dc06281470c29 0x186c30c80070142 0x4c52d40a1808a)) (q (w 0x3144dc811c818b 0x1a4c08184b70176 0x16cc2d884ad096a 0x17ac05085ab068e) (w 0x1c30c861b008a 0x187c018803b06fa 0x804022c2310077 0x214405640a1800e)))) (q (q (q (w 0x12c05085b30b62 0x160c00384af08fa 0xcfa050c03b0062 0xb402284d7045e) (w 0x12b405088e90056 0x6e2050c03b000e 0xec45780a1096e 0x186c30c80450062)) (q (w 0x2b32022c03b045e 0x1852056c37d0fb6 0x11411880ad16ba 0x1c01d80a10062) (w 0x1c01d823113fe 0x1ec404f87c2815b 0x1cd4353888b1626 0x85c132882d078a))) (q (q (w 0x12d434981030e36 0x16ac1a385b30b62 0x186c30c846f015a 0x28401880450462) (w 0x12dc0dc80070076 0x284118861b0c32 0x187c01d822f0076 0x3201dc193000f)) (q (w 0x6f40a5802307ca 0xc2022c5d3043e 0x8e45d3409f913a 0x2e0402e83eb001a) (w 0x27c01d847d0096 0x2f44e8405d800e 0x5ec58a882c8143 0x15e410482050af6)))))) (q (q (q (q (q (w 0x23c02580ef0956 0x1c9c43d869d0cee 0xabc180812b0e3e 0x11f41118bb2811f) (w 0x6f40db81e902b6 0x27c02e894d0046 0x1c59485a5008a 0xec18084fb0062)) (q (w 0x11641f86130c32 0x2bec252821d107d 0x282022c007008a 0x8c006890b025a) (w 0x2ca42e9821f037a 0x242c16b800c80bb 0x25342b0409f960a 0xc40038b29015b))) (q (q (w 0x3411c808e8177 0x169405d80a106b2 0x174309861b03a6 0x4b430c803b0602) (w 0x1c022837d013e 0x186c3f984fb0062 0x2bec252821c8077 0x1c41f803b008b)) (q (w 0x2e044ad81b08077 0xc423e8935176a 0xf0a02ec2330b7a 0x23e4a68023043e) (w 0x8cc02e837d14d5 0xc430d800703a6 0x20fc00380450076 0x215458d403b8c3e)))) (q (q (q (w 0x372022c029005a 0x187c2de8029013e 0x1c54385a503da 0x66a02ec0310076) (w 0x1f0c3cf830b013e 0x186430d87b11002 0x187c2de80290062 0x1c54385a503da)) (q (w 0x17401d84af0162 0x11e4360808e80bb 0x12bc5aa805d070a 0xa40188b29150e) (w 0xec00385a50b7a 0x17426980ac80bb 0x17601880071652 0xec2d28089005d))) (q (q (w 0x226003882900ba 0xbc22683e905e9 0x169457d84d3129a 0xc40e9805d0112) (w 0x1da047c0070c36 0x2e4202dc48f00b6 0x29740bf871f10f6 0x41c19e8acb00b6)) (q (w 0x73a03bc6150612 0x41c19e8acb00b6 0x3403b86150612 0xc430c8691011e) (w 0x12dc02e803b0c36 0x134c4a689b51532 0x22457d80070b4a 0x25344da8a9914d6))))) (q (q (q (q (w 0x2bec00385a509a6 0x1dba003c61f0112 0x1c3ec403194ea 0xc62e080308077) (w 0x27b202dc5471505 0x1c9c45186ff1236 0x2e1c26189070e3a 0x1f343fa84530a82)) (q (w 0x1fcc3de876f0f32 0x16c00384e10fb2 0x2bca02ec2370c32 0x150403bc5e110fa) (w 0x1fcc3b787cd0fea 0x1864003805b00ba 0x1cd4143894680b7 0x1ef43fa8af30062))) (q (q (w 0x23144ad823f0fe6 0x1c30c805b03a6 0x1ea44f387e08063 0x1760e587ee80b7) (w 0xc427085d50bc2 0xb7c5394089800e 0x21ec37e85f91526 0x130c5d686e70dd2)) (q (w 0x1f0c3fc87d11002 0x7ac270803b0112 0x7c2044c6190062 0x9240a680550242) (w 0x194422f88d7048e 0x194c467866b0d32 0x1a7432289270c72 0x1ca4445857f0afa)))) (q (q (q (w 0x22f4398871f0e3a 0x1e043f082dd04fa 0x23e3ee8b4d0f72 0x106c22380f50b15) (w 0x291c284850b031a 0x27b44d980750986 0x1c9c43688a30dfe 0xea40f5871f0e3a)) (q (w 0xc430c808f0112 0x98a047c00709c2 0x1794132880b066e 0xc4020808f0282) (w 0x2872047c2310112 0x23c3f9409f84fa 0x235c0d682f0811f 0x233c361867b08be))) (q (q (w 0x249c546857f0afa 0x1c7c445887b0d5e 0xcdc3aa40a185a2 0xa1c14487950ed6) (w 0x1f8405085e51172 0x1f745a687b90f52 0x3d404386828143 0x2ee2298a00815b)) (q (w 0x1ffc05ec0051575 0x1c5c05d87c10f5e 0x1dc205dc71f10f6 0xa1c3ad879b066e) (w 0x3163df88eb04e2 0x1dd43af83370f41 0x1d3c19b878e818f 0x9c40638abb0ece)))))))) (q (q (q (q (q (q (q (w 0x1eba06ec5e511d6 0x3740638511000a 0x14f43de88eb04e2 0x2ec2f285e1018a) (w 0x138424c86190142 0x23c2cd80890082 0x187c30d8031000e 0x23e138825a8113)) (q (w 0x1e84050c28f0d1d 0x3ca062c9030177 0xadc12d81371382 0x228c32289d7056a) (w 0x1ca443d86af1056 0x22e4545871f0e3a 0x1e541688b0904e2 0x37e3dc87e10f52))) (q (q (w 0x142431d818d1685 0xe5c1c98a471526 0x1c9c0f7886d0dfe 0x2e543c788b90e3e) (w 0x1e6a079c7ad0f66 0x31a081c7171466 0x9c443d87190142 0x23ac373853b0a7a)) (q (w 0x7bc4f685e10bca 0x21ec41580c48143 0x72a062c71f0e3a 0x178429e851f01ba) (w 0x2841cb8395018a 0x1ef40f580f30206 0x1e1a050c55901be 0x1fec5cc809f045e)))) (q (q (q (w 0x21ec54a87f4818b 0x186401d87ab0e3e 0x372079c0890b7a 0x72c47580c7000a) (w 0x1eac07985e10a7a 0x12640508257018a 0x16f42cd80410076 0xc430c84e10112)) (q (w 0x2b2002c7bd000e 0x26cc284850b0836 0x1bfc49386d313da 0x1c9c445886d1146) (w 0xc6261871f0e3a 0x20fc30d861f0009 0x2261b68ac8800b 0x14da050c2711451))) (q (q (w 0xaca044c0090112 0x2b61678355039a 0x267a062c2711019 0x155c3f985e10a72) (w 0x23e42e0832d0676 0x1864014800515be 0x13ac35a40c7800e 0x1ef4050879881bb)) (q (w 0x187c2de80a19662 0xec00285b303da 0x9c453840c7818e 0x1e6413887bc81e7) (w 0x4ae2ab85e5023b 0x4aa081c1030f7d 0x18642d9861f03da 0x31e00280c7000e))))) (q (q (q (q (w 0x1fca056c69b0159 0x12400640c7818e 0x126014802d12f6 0x2b34024854910a9) (w 0x82c0148b2d0112 0xc442e0800515be 0x1260168007018e 0x1240228a151569)) (q (w 0x2b7c1058089005a 0x31c18885c1165a 0x1160028029000e 0x27b2024c2710f31) (w 0x8bc3c2408989ce 0x2261cb8088818f 0x19ac0298073140d 0xb7c2be86391062))) (q (q (w 0x17e4369809f0bea 0x20ac45184c301ba 0x1c7c38e886d10f6 0x9c445c86a31516) (w 0xbc20c84530612 0x11400286150672 0x1fc43de85ab0f32 0x4ae30c803b0fea)) (q (w 0x155c2f085391771 0x16fc2d58615067e 0x186402280050256 0x28401d412b800e) (w 0x4ae11b80a18256 0x26e203bc53900ed 0x185419e802f0fc6 0x1dc02285ab000a)))) (q (q (q (w 0x4ac050800700ea 0x2cc45088af280ef 0x1dc01d800708a6 0xee3f980750256) (w 0xea03ac0b70571 0x255c186403b8c3e 0x213c4d3803a80ef 0x602050c03b01c6)) (q (w 0xe8c2b98ab5028a 0x16d42a285470b9e 0x1e44347878e81c7 0x20ac534825b0986) (w 0x179438f871d10f6 0x23c05d412b9016 0x1c7c38e887b1056 0x5c44a5893c811f))) (q (q (w 0x17940bf8265018a 0x57c09587ab011e 0x131429783a30f7a 0x2b2c08387d901c6) (w 0xbc184832f0d6e 0x1140028b1b0b6a 0x1c30c80a10076 0x2c2416880f2811f)) (q (w 0x37c3d487950f72 0x2b41ba40c58fc2 0x59440f80730cfa 0x2474512825d02ce) (w 0x2ec04480dd0616 0x1abc41588a30c8a 0x1c74394886d10f6 0x12422985e50e3e)))))) (q (q (q (q (q (w 0x40c3de80c50f56 0x12642ac80a10c3e 0x23c00386190076 0x2c442d28614800f) (w 0x14022803b000e 0x187c1ab8a44800f 0x26e401d80a1000e 0x140038a450d6e)) (q (w 0x163f980a10076 0x21ec3578af30661 0x1630d8004800f 0x212408b80e7095d) (w 0x6b415a403b8102 0x1264268730808b 0x2262be857f0c9d 0x23e3a08271128d))) (q (q (w 0xde2050c0050fed 0x217c51b40ad831a 0x183c30881168177 0x1e3c5528778818b) (w 0x91c0c38a1a81bb 0x1ce432c86a70c8a 0xb74189871101aa 0x261c25d86e481ab)) (q (w 0x2be405740df8fda 0x2be03382a30922 0x1fd2071c1110691 0xa404140f39286) (w 0x4fc11a822f0306 0x4c11681a7061a 0x2c640114103854a 0x4a4205812b83e6)))) (q (q (q (w 0x4c38483d507a6 0x22541af4137854a 0xb40148221034e 0x250c25c87ea8283) (w 0x51e1bd8a6a828b 0x20a0a4c5530205 0x29243f24155846a 0x4c56a814682b7)) (q (w 0x51e0a4854d054a 0xe7c0b2c44907a1 0x5e60c7853282cf 0x444006835f073a) (w 0x9540a0802f00f2 0xa940098ad50132 0x26604b81490a9a 0x1e4006839d1639))) (q (q (w 0x5d411081a68283 0x4c0a3816682f7 0x5520a3c1490a9a 0x9520bfc54d1192) (w 0x51c0f9817f02f2 0x5ec04b802f073e 0x4c15281490a9a 0x2640a081f2812f)) (q (w 0x153456a80970056 0x25e15280130292 0x2660f988210045 0x1841ea83d30816) (w 0x49c0068709073a 0x2b5404b80790222 0x1e62a682a50026 0x164218889b0105))))) (q (q (q (q (w 0xbc1cf813707aa 0x4c2a6817b00f2 0x2af203cc097054a 0x1e4081408384a2) (w 0x292447d88dc8207 0x11aa09bc7df0fd2 0x1f5a0a0c453028a 0x21b445181411492)) (q (w 0x4dc2f0871f0e3a 0x4dc17c8600826f 0x103420784030216 0xfc1bd83cf0882) (w 0x155429c806d0466 0xfe08880990096 0xe2c3ec84890fe5 0x49c3848061007e))) (q (q (w 0x25c03682a50026 0xfe08185550a72 0x178438e88a302b5 0x138c3238a488133) (w 0x26604c87e91602 0x2643ef88e30fad 0xfc48a81190133 0x25c03682a50026)) (q (w 0x40c2aa80410a72 0x49c0aa403f80f2 0xfe117803f042e 0x18403cc1290e11) (w 0x22cc5804097854a 0x40e3ec8b6308a6 0x55c11385530619 0x13fc00285028217)))) (q (q (q (w 0x54c0b6802e826f 0x9040938136828b 0x250c3f04147807e 0x21b437f81410a16) (w 0x40a0a4c71f0e4e 0x155402083cf06e2 0x10e421785390a9a 0x19402581471306)) (q (w 0xfc00982a50156 0x50427186de8207 0x51e3ef87e91602 0x5043eb848314a1) (w 0x1c740a4886d1146 0x2640a385e10e3e 0xe6c00640998a72 0x69c18683d5027e))) (q (q (w 0xa94009822d089a 0x164032804b0132 0x46400982a50156 0x506312803f0482) (w 0x284c1ae82331705 0xa9400981410aaa 0x506016803f0482 0x8c0ab82270619)) (q (w 0x15341cf83d50892 0x8a0a3c0970026 0x340ab839b163a 0x25c0d3830d027e) (w 0x194188804100b2 0xfc00982a50156 0x27bc1eb413f828e 0x89c011844907ba))))))) (q (q (q (q (q (q (w 0x5041888041027e 0xfc0558065012e 0x51c0818013054a 0x12b455f83a6827f) (w 0x20a0a0c3110082 0x341ce802f0652 0x16409f8127028a 0x90400982a50156)) (q (w 0x155404c4083807e 0xe741b681410106 0x1940258097001a 0x4fc0a286250232) (w 0x1640818241024e 0xfc00982a50156 0x102c0d480228107 0x2662a983a707a6))) (q (q (w 0xa942a6817b005d 0xfc12081270026 0x4fc0418099027e 0x20e1528013012e) (w 0x113c1e8837b0019 0x4c0d480230026 0xa940a28097854a 0xf4204cc5530026)) (q (w 0x2adc22785d90826 0x4ac1108553034e 0x4c04c8059005e 0x1dc0d34099854a) (w 0x243a03bc2a50026 0xc3403b82530656 0x2940148553045a 0xfc00982a5024e)))) (q (q (q (w 0x184094893c8207 0x1da09fc03f054a 0xb42a9822d045e 0x26609f81030132) (w 0x1b9c4368b9b08d5 0x187c3ec84531756 0x20c24780990716 0x9541ad830c8133)) (q (w 0x40e01f82a5127a 0x83410581370c29 0x5061178077005a 0x1fd44a189cb0be9) (w 0x15ec20a84ad130e 0x25c22785d906da 0x8bc03b820d0a02 0x46409f812b091e))) (q (q (w 0x49c081818f0282 0xa9404c804b127a 0x5060068083007e 0xdec017839b02c9) (w 0x5040d38221001a 0x4ac009810302a6 0x12c49e8127027e 0x40e01f82a50132)) (q (w 0x5064a189910a15 0x1f843f584b9116d 0x1c9c37f8141028b 0x14e402087f30bc2) (w 0x20c24784930206 0x264025893d0232 0x20e11a803f054a 0x104c2ec40998c4a))))) (q (q (q (q (w 0x40e22781670b5a 0x16404b839d12a9 0x40c0178127014a 0x8c1168b21061a) (w 0x15340bd8ad50216 0x4c01f813f0132 0x1b1c186403f854a 0xfc11682a51642)) (q (w 0x172c4b840598026 0xef4294409787a2 0x1ac57580970a56 0x212c088848f014a) (w 0x7940ed81e30322 0xbc0938059003a 0xfc1168b21061a 0x16600982a502f6))) (q (q (w 0xe62035c6e71755 0x26cc242865d0006 0x25e31d86cd08a6 0x1b0a04cc2dd08ad) (w 0x1602081c5810a32 0x12440fa410b8a2e 0x4fe0388a488223 0x1d343c889f10f1d)) (q (w 0x70c30441418ef2 0x93c3a041479256 0x2bfa0a4c8a90626 0x17d42fc83f5019a) (w 0x12ec22d849f093a 0x55639a86f312ce 0x56e5548b8b1461 0x1eea0b2c4531259)))) (q (q (q (w 0x13c40b3c7970626 0x1fd20b6c6090c0e 0xe1c0e14179947e 0xc0c44c417b9376) (w 0x189c31087f702f6 0x60e0428ae682ff 0x556374874102a9 0x61e31086270305)) (q (w 0x12c3f281790fb1 0x142c0368119014a 0xa8c54d8019090e 0x1ba437080f302ca) (w 0x1d643a286ff0e82 0x1ef43fb87991156 0x2cb44c38621030e 0x1be2052c62702fe))) (q (q (w 0x186c05241798d16 0x1cec090893082ff 0x1eec3b6872d001e 0x61e3e587ed0eae) (w 0x23020c6c3691181 0x9bc0c3418f9386 0x1e5c3ab87bb02ce 0x234c3da41678fda)) (q (w 0x1cec49841878ec2 0x484137800f00e2 0x201459987d315da 0x1d7c3ba87c50f42) (w 0x1cc4e0803c8323 0x19a431988d700ae 0x8541c6864f119e 0x2a243a4875302c2)))))) (q (q (q (q (q (w 0x1d1c35386e90c8a 0xc4c45584e90e82 0x12442328243007b 0x15e26384c9091a) (w 0x13a45ac82310f1d 0x1cf402b87650e9a 0x1a9c4cd40578922 0x8c44b487a50e82)) (q (w 0x1da4139807109d2 0x124402b87510f22 0x235411887b480af 0x244339882b02c3) (w 0x44439e8121001e 0x1e8c3bb87610faa 0x123424880570f8e 0x1884248848d0322))) (q (q (w 0x63a02bc62702fe 0x11e423a823300be 0x12dc0bf80570a86 0x1d043538a8880af) (w 0x2464338a9680bf 0x4fc00780710cc5 0x1e843f587d30242 0x3e3af87750f8a)) (q (w 0x14d202bc61b00ad 0x26040af838b166e 0x1d0435386e915b6 0x1e942748071116a) (w 0x22aa0bfc7510f8e 0x6463ac818f80be 0x1d840c9c9b10f69 0x5c0bf8191100a)))) (q (q (q (w 0x188430d8627110e 0x1aa20cdc5430542 0x114c3af87c51666 0x66c02d8b950986) (w 0x189c02b861b0c42 0x2ccc02f88a880b7 0x8c402d405f900a 0x1244442405b8f32)) (q (w 0x150c02b886b00b6 0x1f4a02bc6210fea 0x1d7c3ba87c50126 0x1dbc30287aa80b7) (w 0x191402d87bd0eb2 0x23643a087470cea 0x15e117805680b7 0x16c3e381870f45))) (q (q (w 0x129401d802e80b7 0x16c025847d0952 0x16bc11782310682 0x186c31385910b5a) (w 0x27dc11a8a9d0c42 0x2e945c6403b8e02 0x150c01d805b976e 0x8bc0c0403b8e02)) (q (w 0x8c45bf40938052 0xe8434b8093026e 0x2c296852f06d2 0x26b2049c2351202) (w 0x20143b087b50e7a 0x61e0bd87c70f46 0x17e3e2805f0f41 0x1cfc43d88430b52))))) (q (q (q (q (w 0x8bc0bd81870c12 0xec04985910462 0x188430d80570c4e 0x238201dca9d0a86) (w 0x1f143a8879102aa 0x4843a6409388b6 0x1bf43a0850b1156 0x181c2c8852c82ab)) (q (w 0x48401e874c830f 0x142c28483f10192 0x1acc37f849d093e 0xe2c0c3873f0e8a) (w 0x3c0aa86e9090a 0x261c22d80930e7a 0x3e4c3846502ce 0x1d843f6845b01bd))) (q (q (w 0x3c3e387a3100a 0x2a74380803b045e 0x15c4e9861b0c42 0x177c2a182430c4e) (w 0xee3138178801f 0x2bfa01ec23112d1 0x2eec3c8817f0562 0x17e42fa80d307f6)) (q (w 0x142401e873f10f6 0x3c121803b0a16 0x2a741178701002e 0x150c31380570c36) (w 0xee02f875e801f 0x142c37e86a702c1 0x1f1c3d187610242 0x15c313803b001e)))) (q (q (q (w 0x8bc54e86210c36 0x1d841188192801f 0x2ccc27487c70f46 0x188430d8627001e) (w 0x2b9a007c22f153a 0x60c3a6403d84ae 0x1884007803d045e 0x210a01ec6270c36)) (q (w 0x17e31380570462 0x34404b83130d05 0x27b452386d31236 0x25da049c8830a16) (w 0x22640ff8093045e 0x219c37f84c111b2 0x1cbc39b86e10dd2 0x21428d805f0e6a))) (q (q (w 0x189c02b800f007a 0x18843fa861b0fee 0x1d6454f8842801f 0x2c9c007403d8f7a) (w 0x1394568400f8c36 0x17e09f875880af 0x1ef43ac818f0f31 0xa8c14886270127)) (q (w 0x143f24097801e 0x1fda06fc7f701a3 0x223204bc61b012e 0x143cb41558e86) (w 0x58627484e30f46 0xffc02781030c55 0x128a027c86d08d2 0x14c01a86c30abe))))))))) (q (q (q (q (q (q (q (q (w 0x1acc1b98581009e 0x21b422a846907fe 0xe00183768207 0x14c027810b0d85) (w 0x1b2438681030006 0x233c31c801b0cd6 0x11a40eb80d707fe 0x21b422a8a410bea)) (q (w 0x52c5b6400390f6 0xdac0ee8022809f 0x14e23180ed0822 0x96c35387411131) (w 0x3c14880a481af 0x3b62a885ee814b 0x1b0a081c2a1001d 0x262085c45d0a2e))) (q (q (w 0x1baa04cc31304ce 0x17d20b3ca4b09e2 0xb8c2fb41798afa 0x104c403417f8afe) (w 0x182a0c1c47508f2 0x1eea0c3c60703fe 0x21e20c9c7c7000a 0x1a20cdc4f1114a)) (q (w 0x1b8c4b341ad8012 0x1fd44c8803c8363 0x1e6c46a875a807b 0x22c20d9c7ad0f7e) (w 0x15c20dac1770a8e 0x168c2c285d90806 0x16e42d18972836f 0x5c45d41b98a8e)))) (q (q (q (w 0x6f6209837d0046 0x14b20e1c56b0a59 0x6a400b839d0b8a 0xa6c095802300ca) (w 0xbf411a8233001a 0x73631285470372 0x11f40328251125d 0x734204841502fa)) (q (w 0x8cc006829b045a 0x6f20bec547046a 0xbf4095806504a2 0x6e4312817d0826) (w 0x8cc11a8547001a 0x8b40d0417d8536 0x116c0cd41a18a8e 0x6e65a985e48337))) (q (q (w 0x6f620483ed0385 0xf320acc1e502b1 0x18220e1c39d06fa 0x23da0e6c59f0636) (w 0x21944cb41cf89ca 0x76e4ca88a883a7 0x1a9c433860d10e9 0xbb20eec7350e5e)) (q (w 0x2bd448741df8016 0x79614a8b0c83c7 0x12720f4c43d026d 0x18444841eb94f2) (w 0x50612d814083db 0x7be01580290b85 0x7c644482690ef9 0x14206ac27901a9))))) (q (q (q (q (w 0x40c188405182d6 0x2401580c083eb 0x7d400280508183 0x231c0f0815c80a3) (w 0x189c02841f5940a 0x204c490820680a3 0x152c002817703ca 0x1fdc18181468403)) (q (w 0x16442d788590402 0xc44002816b0c42 0xbfa0a3c62700a2 0x80601580c1122e) (w 0x1e0bd800700d5 0x1fdc10084e116d5 0x152c0b586210206 0x1ae00283110c4e))) (q (q (w 0x2e3c1c580b1000d 0x51c31080050a5a 0x189c035802f0206 0x140b583110a96) (w 0x152c0a38ae31136 0x14415586f70622 0xaac51a40078622 0x56c3c240518922)) (q (w 0x15ec530847b0096 0xe8400684db047e 0x2dc40d6406b805e 0x1ac01583a3028f) (w 0x14bc2968171032a 0x27f402887f504ca 0x152c51a82a70c42 0x11ea035cae3000e)))) (q (q (q (w 0x21d2021c00d0086 0x1ce435386450282 0x1ed20a0c17b0e6a 0x5041e480dd01ae) (w 0x17642bd823f02f6 0x18843fa8043076e 0x6541ce800d000a 0x14bc296815f02e2)) (q (w 0x27f42a5805100d6 0x28d414b82a704ca 0x7745c84043800e 0x2efc25b883902f6) (w 0x16444fe84e1021e 0x216414b80510fea 0x28d415385cb0386 0x1c0218621000a))) (q (q (w 0xeec0a1406b8a96 0x1ac060800d00d2 0x216402889fd0a66 0x10c2e581c30b9a) (w 0xf52006c54b000e 0x172c00681970a56 0x36021854b146a 0x1a2035c0c30401)) (q (w 0x1ac06084b51672 0x12043d1406982e2 0x1cbc43386070ec2 0x2da425b8bbe80d7) (w 0x1a4270810f00d6 0xbb2034c00502be 0x340348533028e 0x18843fa85ad10b2)))))) (q (q (q (q (q (w 0xa9c13289fd00a2 0x1c2a58a35052e 0x1d2a006c0430b22 0xc4c3c64043831e) (w 0x23b412f40698efa 0x21843a8807111b2 0x1ae3cc80050fee 0x6940ef822902b9)) (q (w 0x9ec3c840c1834e 0x35e0f8874d0ef2 0x37612f8a1b0221 0x1d04087c8ab0fed) (w 0x37600280dd0d4e 0x9c35387411249 0x13a4038848104be 0x3743e387c10ea2))) (q (q (w 0xec06b806b0f32 0x1e32035c0050c42 0x1e64035877d0086 0x1440af8177000a) (w 0x7d2035c00d000e 0x30206ec54b052e 0x216429a40c18a96 0x1ac2f680c08223)) (q (w 0x144006848d002e 0x1ae0818627000e 0xd7a060c065142d 0x12ec0e7414185ee) (w 0x41600c81048287 0x34e06980db0a15 0x1c740188867030d 0x114c48285e48063)))) (q (q (q (w 0x51e22984f481b7 0x1d443b482730f21 0x1244053415b8e7a 0x11c04040a780c6) (w 0x1a60348778808f 0x205a0aeca671009 0xa6c0a0416b8026 0x2600480808283)) (q (w 0x292040cb0f1371 0x2c0c640a58206 0x6362748aac8207 0xe4368003147d) (w 0x65627780f90a15 0x65e2cf83150c11 0x21ec2658a4f01b5 0x249206dc5e50e3e))) (q (q (w 0x67c18841ad90ce 0x70e24885ee833f 0x12ec271864714a5 0x7762488aa0839f) (w 0x77e27983170c15 0x151c116842b0bb1 0x7d62ce839083e3 0xa2c100c6270fe5)) (q (w 0xa143de876f0eb2 0x552102c76f0eb2 0x186c0aac7f71232 0x14fc3e687ef1662) (w 0x1fcc3c2800f115a 0x1dbc3de828704f2 0x802102c20504ca 0x1dbc10287850502))))) (q (q (q (q (w 0x8163138204840f 0x1fca105c4f71521 0x1dbc1038205145e 0x1fc42bf8830840b) (w 0x83611b87aa840f 0x289c19082118f32 0x219c0c3860b040e 0x1fc210ac5e50e3a)) (q (w 0x132410a821d8b32 0x100438e88670c0e 0x85210fc4e90bca 0x249c0c5821f0982) (w 0x1c9c44588670dfe 0x85627485e50e3a 0x235c12281690279 0xb9c190820b0d1a))) (q (q (w 0x81c04488cf0d96 0xd340eb8205030a 0x8c43c2413d8afa 0xb644a487ab02d3) (w 0x1fc42ae855b027a 0x21ec2f085f90396 0x1bec37f86e91116 0x61c10a83a90dfa)) (q (w 0x13a4303821d0c16 0x1ef411685d8827b 0x249c44585e10a72 0x220c2208351040e) (w 0x4f40c585090a16 0x61c3038591043a 0x814274857b0c16 0x22c4d5413d842a)))) (q (q (q (w 0xd4c069848b0c72 0x142428583ad03ae 0x1bfc2f085f90316 0x1d14374888b10f6) (w 0x13a409e87410e7e 0x231c0dc408b842a 0x6ac2b4413d802e 0x81c24285db11ae)) (q (w 0x48c28689c5075a 0x1b5c467838d106a 0x15fc31c86850036 0x5dc13087988247) (w 0x3d41c5853502be 0x110428683b301ee 0x48c07888590bb2 0x8b409e80850022))) (q (q (w 0x614132857b0f7a 0x12ec2008215040a 0x1cfc32686cf0d4e 0x17840e587ef0a72) (w 0xe3426180ad0752 0x224324857f0dd2 0x13a43a286ff0fe2 0x1d04445808b0992)) (q (w 0x9c450f87848023 0x4610a801104fa 0x20d44ea89250421 0x181c46786310b32) (w 0x22c00884c90c16 0x1fc42be857f09d2 0x2b642c85d88113 0x236207ac1530341))))))) (q (q (q (q (q (q (w 0x1f9400287f7106a 0x142428684bb0236 0x294406f40f78fe2 0x3dc223841b083a) (w 0x249c00d88cf0dba 0x6e3f8857d0afe 0x17ba07bc61f0fed 0x189c3de80990e2a)) (q (w 0x29f4070804b0f0a 0x2214248847508f2 0x1fdc3ac857b096e 0x1c5ab4099800a) (w 0x1418880a5165a 0x14e40aa87cc81c3 0x2cc40e188ad0c36 0x293208dca9d0fde))) (q (q (w 0x8143f88b9d11de 0x1fbc3b7879902c6 0x1fda091c7f30c4e 0x1fcc091813d8c36) (w 0xe25e80028247 0xa6408dc11b0621 0x48c155811a82a7 0x1ef208dc5df02a6)) (q (w 0xa4400741238c4e 0x54e5688122801f 0x1d643de897505a5 0xac414b81c30c4e) (w 0x12ec3f2806b0aa2 0x5560a984c30fb2 0x1d0435389530131 0x5543cc831912ce)))) (q (q (q (w 0x13a40a984bb0fca 0x186c32f861b0fee 0x54e08d87588133 0x440aacb3b11b1) (w 0xfc0f141638fee 0x11340b789bd005e 0x58c3e6830d1572 0x1042ec87f30526)) (q (w 0x8b400283290c4e 0x1bfc00d40418af6 0x1c9c44588671146 0x2334063401b8e3a) (w 0x1fdc0b184e90036 0x189c3f980410eb2 0x3e4103401b800a 0x1bfc49381870a16))) (q (q (w 0x1c74393888b10ce 0x14e425d84e50bc2 0x106116857b0bb2 0x5c1448b210f79) (w 0x3e610282650eb2 0x794117832b1101 0x1794102817701f2 0x1ef207cc3a912d6)) (q (w 0x1f2424241638c3e 0x1a7a0d5c45b0976 0x1fcc2c88081040a 0x151429685ab0fee) (w 0x263c10641e3873a 0x14b42d581e3001e 0x2042a289b9073a 0x3e43f941e38f9a))))) (q (q (q (q (w 0x1fdc42c859103c6 0x26410640f98b56 0x3e00787850133 0x61c10340f981f2) (w 0x12ec04f80c68423 0x1f943f9861f0f7a 0x295210ec61b000a 0x10cc25640f981f2)) (q (w 0x15f43f8421f8872 0x3c10a87f28443 0x1fdc0f180f9040a 0x8543e6400f843a) (w 0x1fdc2a382050a8a 0xb643d540f98c3e 0x182c11084ef040e 0x249410841e38852))) (q (q (w 0x9c3f842118442 0x1c7c38e887b035a 0x9ac3fb869f0bca 0x8c43c282158f32) (w 0x88e002800f043b 0x81413b803f0eb1 0x440d887850f9a 0x1e6427488b5042a)) (q (w 0x7f40f140118fee 0x1c7c38e887b1056 0x1e643d583190bca 0x443d541e3801e) (w 0x85600780050446 0x4600786030021 0x222c2f2826b02d1 0x17642208aaf0dfa)))) (q (q (q (w 0x1f940078799044a 0x1fdc00887ab042a 0x21642bd80f90c3e 0x2bf40208a7e8023) (w 0x106404587cd089a 0x187c3fb8011005e 0x216410a87e50976 0x842008c00f0442)) (q (w 0x219c37f89270982 0x12ec38e87271116 0x22c3e6404189ca 0x81413b875900b2) (w 0x1e6425d80410bca 0x4401580f9001e 0x1144206814e8083 0x1d642ec80590856))) (q (q (w 0x15ec1028277045a 0xac07c800f0f32 0x8740f1408b8022 0x22c2f2871d10ce) (w 0x1043f28603001e 0x2243fb404181ee 0x1e12044c0410b56 0xc7c11882071292)) (q (w 0x181c30487ab09da 0x1c7443d8867104a 0x22e07882210e3e 0x9dc3e680590eb1) (w 0x22c2f28089040a 0xac07c800f0f32 0x16ac3fb85910022 0x12ec06f40118082)))))) (q (q (q (q (q (w 0x21ec138884303c6 0x22e438e88670e3e 0x3c3cc80110f7a 0x142c0e9849e8083) (w 0xb84271845b1492 0x1f9425d85f903ae 0x1acc43d8221000a 0x1bfc38e88a30e3e)) (q (w 0x443de88b90e4e 0x104158800f0f32 0x22e438e8867021e 0x443de800f0f32) (w 0x10645c87988023 0x1cba044c0110261 0x3845b087e50122 0x2243fb87d9014a))) (q (q (w 0x189c3de800f0f32 0x1e12045c0110fe6 0x70c3b782a3104e 0x1ef43cc854300a2) (w 0x2243fb800f0c4e 0x64400887f30116 0x2243fb800f0f32 0x443f986270f7a)) (q (w 0x4602e89a2801f 0x1b0a044c00f0fdd 0x2caa045c71f08b6 0x112041c1b90106) (w 0x1eac46b839713aa 0x1b413684870916 0x172c00d89bd0332 0x1134227850d0232)))) (q (q (q (w 0x1bfc35786e90882 0x1d0444580830e8a 0x3c58189190d3e 0x18c446784bb0fca) (w 0x1cfc43d85f90992 0x17c43fb84e9126e 0x1fc42bf82210c3e 0x1fc194401b8112)) (q (w 0x10dc2564045866e 0x7bc0f480450b86 0x12ec3f2801b0bb2 0x14e42bd85f9096e) (w 0x20c39f887b045a 0x1fc449b87411116 0x1fdc48c869f09d2 0x3c58180890c3e))) (q (q (w 0x10644de401b8be2 0x46436d835f088e 0x34c52c850b0c62 0x20c00d82cb0be6) (w 0x1d14132888b0dfe 0x15fc49b869f0e82 0x2c0c11687f11232 0xea4044800f0442)) (q (w 0x17c430f87f709d2 0x1c7443381548037 0x1fdc007801b0bc2 0x28e4055401b8c3e) (w 0x40416c81ae808b 0x24340fd838f084a 0x149446d8937149a 0x2cc411081f51676))))) (q (q (q (q (w 0x193443d8089001e 0x219c39287070e3e 0x1fc42bf85e10e3a 0x6c0e587cd0fee) (w 0x22c3f2407f8112 0x3c598807f000a 0x22400d81cb0bc2 0x1fe007811a8037)) (q (w 0x2c9a00dc01b0401 0x138c06f40838c36 0x264063409189d2 0x1d04454813c8133) (w 0x1ef40488a510dd2 0x1e6404483930036 0x2e7443c40ab8132 0x1fdc0c78152818f))) (q (q (w 0x1e6405587e5000a 0x6c3de800f0132 0x2cc404585e08133 0x3c04c87f300ba) (w 0x2ae00287e50752 0x3c04c80110fe5 0x4605587f70752 0x4c0328af9142d)) (q (w 0x1d643c2848f042e 0x1794132828904fa 0x1f3400785e11606 0x26600d87bd0022) (w 0x1ef404c834f0fb1 0xc5c49140998036 0x2ac55882068157 0x1c7c43d8221154e)))) (q (q (q (w 0x26438e8867032e 0x266044801b0f7a 0x22e2055c29f0181 0x2cc411787990116) (w 0x12ec04f8785001e 0x2643fb80050fca 0xc42045c01b0f7a 0x22c3f9800f08ca)) (q (w 0x87c49c86be8133 0x17643f282130dde 0xe9c1c5843b0356 0x484007857b07aa) (w 0x21400a876f0106 0x123444f878505ba 0x63c3cc8b070a9e 0x186c00d87bd0fee))) (q (q (w 0x443e680990fb2 0x1fc2007c08b0fe6 0x20c0078441112e 0x48430d87f70112) (w 0x6c3de808b0fe6 0x3c03f8758801f 0x9a007c08b0fe6 0x4639a8741124a)) (q (w 0x5639a845b0bb9 0xb2200dc4bf0c9d 0x12ec177407f81d2 0x2261c989808107) (w 0x22e27184e90325 0xa8c24880af0181 0x2be15481c28133 0x13e0278b3f15f5)))))))) (q (q (q (q (q (w 0x11d40318589057d 0x14c1c140c188f2 0x1332029c47908f6 0x26a425940d390f6) (w 0x9d43bb40e196fa 0xd844db40f98f46 0x16042ac800e8203 0x10044eb86530e16)) (q (w 0xc3c45080cf1046 0x48c43d87110d5e 0x1a2409a40cf8142 0x27e43f2410f83aa) (w 0x33e43d80cf0237 0x126c23081331725 0x1443d811a8247 0x48c08786c28237))) (q (q (w 0x12fc55284010d5e 0x43e43d82d50bf2 0xc6c18e813b00e9 0x48e14187f280eb) (w 0x1a5403a8a4100a9 0x18d431b86810cd6 0x1fbc01a85150a26 0x275c3b781b50572)) (q (w 0x1a841408b2b03a2 0x1abc12187f30fee 0x1004123811b019e 0xb5412685f901b2) (w 0x2a9400785590d3a 0x33c09186c310f6 0x1d634e82d5048e 0xae418e849b016d)))) (q (q (q (w 0x18e40e889d70fee 0x1abc332866b0cf6 0x17e455284010236 0x152098c87b05aa) (w 0x119c01b81310246 0x36412380cf00ea 0xb54126887b0bf2 0x43c00d40378d3a)) (q (w 0x75416a85f90802 0x6e01b887b154a 0xb542fc840103f1 0xdc43d8aa503aa) (w 0xae418e80b680eb 0x1d40008133056a 0x1a0401281850036 0xdc0ea86af0c72))) (q (q (w 0x2a9416a85f90802 0xb542fc84c910f6 0x6e08d87f710f6 0x9611e83eb009d) (w 0x11d201bc37d08f5 0x1a82027c9b906fa 0x75c03ac3f5019a 0x24ec2fc849d093e)) (q (w 0xfc3b740b78976 0xde0328036819b 0xda066c4450199 0x190a01bca6d091e) (w 0x27a2067c4550972 0x1a0a06cc187124e 0x13d406781450196 0x3643f587e10cf2))))) (q (q (q (q (w 0x1bfc30581870642 0x1c9c44586b310ce 0x3cc2f2871f0e3a 0xd2c3128165130e) (w 0x33401b87f7010a 0x56405d40cf8f32 0x954118823314da 0x6b427480d88177)) (q (w 0xdda06cc8670fc2 0x296446f836307f2 0x1b1438f886d1452 0x1c9c37f84c10cae) (w 0x219c41581fd01fe 0x364079c5e50e3a 0x1ce039815081ff 0x20ac0fe81011081))) (q (q (w 0x51c43389250e3e 0x11b41fe85e50e3a 0x1c7c43684530752 0x12c05d41018bca) (w 0x2ee1d480f30202 0x36445a82311729 0x219c445834b0176 0x179439386ff0e3a)) (q (w 0x138405884b08177 0x2e5418c81b1056e 0x179438f86af096e 0x7cc17483e301fe) (w 0xd2c1d480bb0596 0x1c9c37f888b0e3a 0xd2c07f40bb8bca 0x1c9c37f871d1116)))) (q (q (w 0x1cc31940d98bca 0x144431d865b0d9a 0x28a40a384530a32 0x20ac0fe89251146) (w 0x1a0c36c407390ce 0x13242638599106a 0x1cc3f084e90d3e 0x202449281fd0216)) (q (w 0x20ac37f80bb01b2 0x1c7c38e872710ce 0xea43fb86250bca 0xfc14e80850696) (w 0xdc0678799019a 0x738c3e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1878069770197835800),(2,2089179),(3,1121524964774281385),(4,107214598766743),(6,9187532518028453019817),(7,15704498285),(8,126941897095541769068011573),(10,25569280091),(13,229256563482677),(18,8707921669114159456443),(19,114852638899395477320933406),(24,13909417057455463637056),(25,67103500542409780936212632),(27,117111478722713),(29,9372081002115880910972),(30,9298140903433980543068),(31,905329640121639065),(32,206720400826433),(33,6641512483502149787700),(34,534854479429344209761427701896),(35,12215058583),(36,7084387462562756526136),(38,92367097372725),(39,990910679573143735),(40,1121523315103834265),(41,71032361855178190779555988),(43,4686035995259289739323),(44,70126220861262583056113817),(45,1071984270166810824),(46,126457259958377),(47,188026689642551),(52,9371810780640545595444),(53,1121524965579645097),(57,7416460412427028340857),(58,4021867630864963567643),(59,4706088541220902511881684694409369),(60,534850852614991881575043637396),(61,873798943896707223),(63,7010605014608973611157),(64,127007083389097),(65,1711436583984865325),(68,12618036868860898369561),(69,12885680192),(71,210564597424183),(72,95),(73,105565331325055),(75,16711999669),(76,9187437920993250844808),(79,563016480049340469),(80,1794174),(82,1144051210053648565),(83,75263491304648328705392776),(85,534854479355543726516199432328),(86,8707908164912011411614),(87,1121523864859844761),(91,114860718573297012453367890),(94,4612149940871758356539),(96,626468692387845065625761702041),(98,9408915925874414665878),(99,1720480622986649691),(104,2089050),(105,1878069769794920477),(106,38388006873149807222235177),(107,864791196094103609),(109,563016479579676728),(110,75264155491030419136331912),(111,1032282),(112,70730278001244871763181722),(113,9371806279240076607639),(118,136903694680233),(122,69822587354719135307448483),(123,1581182),(124,9371765736944067092537),(126,4464575988281276620831),(129,8560329690030137589928),(130,75263491484806059574755481),(136,1044962120431878302),(142,105565331071033),(149,61662338072320388378099860),(155,14966964382),(158,2039934),(159,188022595706905),(160,58337681374402168229200029),(161,572025879535648859),(164,4685896368825018261526),(165,1062978719441445059),(167,120960977551519),(173,864791195288797241),(174,9372081002115880681535),(176,12214591542),(177,2089024),(178,14631469139),(179,69826371084310),(180,1531956),(181,65289410674559257953902742),(182,14094294362598195322990),(188,1711436585058926669),(189,1144019870952112191),(190,8744797139563191902377),(191,1711436585058607149),(193,8744747601617900372123),(195,210015244501039),(196,6166585411447797499450269177774088),(197,1585335794620014665),(198,69823686492182),(202,1720568580225597471),(205,69825095843902),(207,1121522765750771865),(208,8523265057948307865764),(212,8560118012050081652872),(214,227057674412063),(216,4686017981958144327735),(217,93700237387201062685048934),(218,129208119910569),(219,1058473471284715696),(222,8744815164409612288203),(224,9150575969589370847413),(225,1121523864859771033),(229,109959283810407),(230,1720444883556589615),(231,563006584377647136),(237,4685914399168258383927),(238,75263639117312591165358229),(239,1720444882751332383),(242,7010586999661312336025),(245,14130629349410131820618),(246,66801121355909952204644488),(248,71939794170716354579538089),(249,112163139592373),(254,14094708658021329199151),(257,1053964373293850778),(260,129758144315567),(261,1720563082667376671),(262,1499194),(263,115461049885357061880930398),(269,7527140881267734954138),(277,4686036005155095937084),(293,11363739314099805511700),(310,112163139592379),(364,208915598368797),(377,139101912670395),(381,113262651236539),(382,138554371817629),(386,1135019818925662394),(392,16711991508),(401,7139640936789631352590051137781785),(417,14094177263506634293307),(418,837753097467387927),(434,1724930340504117301),(452,130306356609221),(471,1720480622986649694),(493,27203708975719462916685852),(514,864793395117137981),(534,114912388505794),(538,1144028117624897718),(546,100063678767145),(556,27717001278),(560,218259165700130),(575,1116998272919437369),(620,139103053717676),(634,227057674633295),(638,17047478490),(640,17047478447),(647,193521361985568),(664,56830784941256283964941296782155374614),(705,990909029500231833),(708,139104127639708),(720,4095654622004349616158),(732,1058473471284469929),(755,4686036011203080921141),(790,8670969634170376511647),(791,216058464321554),(793,218257487577106),(796,220457182003228),(800,3481897),(805,208915598770253),(806,3416427),(808,27716763730),(809,222656205258780),(810,3514715),(811,213860246470686),(812,3449141),(813,217708537167902),(816,7121298999747328417952),(819,3219733),(823,153387106943006),(824,53882378690630),(830,3219739),(833,23576414872910430543773720),(835,3383643),(846,3416373),(847,69827109437496),(848,490950638600290332),(851,3449143),(855,3416379),(857,3416411),(862,130857655820461),(881,25703686200),(884,3449175),(888,1071985918628978861),(895,3514721),(897,15237506058024618016838),(898,4686036005156035461182),(904,1711436584052072501),(905,572023680109625406),(912,544987238132809760),(913,118761551593629),(917,9298140916629932441796),(920,563016481123041336),(921,14630756445),(974,115461049714214774791553118),(1025,139654620708959),(1036,1071986469458452675),(1037,4612100382582213353492),(1038,4612231013362907709496),(1039,215509513912350),(1041,1711436585125814325),(1045,3383607),(1048,2878034374362090684444),(1049,140203773485214),(1052,1589435),(1053,999919528095088794),(1057,1711473424000327772),(1063,140201558532283),(1067,129208120066218),(1068,16040911006),(1069,131404995608734),(1070,9298217480572712231082),(1073,3137879),(1074,155585995964444),(1075,3383679),(1076,3137913),(1081,1071985918628815018),(1082,93701122785877303921459262),(1083,127558852329583),(1084,210015244476478),(1085,3416445),(1087,1058466873409495194),(1088,105565196853305),(1090,14228103261),(1091,1121513418693976233),(1093,3449209),(1095,1720568580225490976),(1097,1585335794620129312),(1100,25636626494),(1105,3383639),(1107,572013783028408382),(1108,1720444882952658999),(1109,210015244263479),(1110,136902688047257),(1112,129208187412646),(1114,210015244214327),(1118,206716306726965),(1120,8560329690579020873890),(1124,70126220802705891154796680),(1127,213310356422684),(1131,26106028066),(1132,25636626542),(1138,1585318752055468057),(1140,128656686538949),(1142,3137847),(1144,4685896368825085386790),(1146,563001636642324512),(1147,4686036005156035477596),(1156,5152356031837970888818363579826270),(1159,58337681405927365620785305),(1160,98964167204921),(1164,139653682085999),(1167,11437445232199628939305),(1171,230905831211037),(1172,544992186069491734),(1177,71637414930178279128506504),(1181,208915598770267),(1183,17114800252),(1184,3121495),(1186,188025011920966),(1188,208915598319645),(1189,873797844385079445),(1190,15906726044),(1191,16040943774),(1192,25569468472),(1199,869294245160394905),(1204,14094177265709348806750),(1206,71333560148283137287602345),(1212,1071985916481134748),(1214,89464975092337560468619289),(1215,819747501359702073),(1219,17047437407),(1221,136902687924377),(1222,98967321780281),(1223,139650057699387),(1224,1785951),(1225,520009945263184036115979619685583127019544),(1227,1270046982970499095),(1229,11437553315291949621270),(1230,1720444882952659003),(1232,4612100385330925314068),(1234,109962438058089),(1239,756688303973269527),(1240,562985691509088281),(1247,102266125508775),(1252,103373414390132628451999768),(1255,7748821409414953153040499568238620),(1257,136904701575352),(1259,14020939695025891532845),(1260,209474012479558),(1262,1139539913106489500),(1264,990909029164490907),(1265,98966449619093),(1273,2039932),(1274,115460902113240587350884446),(1275,13624737989),(1284,1540274507968077849),(1285,990912328102273181),(1287,120960977592474),(1292,1004406083547381919),(1297,71939609532131683140452521),(1299,210015244214303),(1302,229256563884123),(1309,9372022455321329320094),(1310,1873567270283255867),(1322,130857387352233),(1323,14351972229807048187922),(1327,210015244632155),(1329,995399983804268701),(1330,93700237206988899412795433),(1334,1589429),(1335,36573511343587040984268856),(1340,3137883),(1343,100067236446375),(1351,1720477324451766382),(1356,1071985918628880557),(1360,878300893853974677),(1363,210015244574799),(1365,878304192523108507),(1369,8560262141533687939208),(1379,972894630386606238),(1382,8634076146023695663258),(1383,8376949635118416150647697652203550),(1385,4686036004055584088123),(1387,38388006945223346661892151),(1388,873787398823288983),(1390,16040845503),(1396,986405430141468826),(1399,1058466873409659034),(1400,819754098429468729),(1405,121510733455532),(1409,126455112474729),(1411,1121513418693992617),(1413,1071985917353828522),(1419,3088731),(1426,32946217245302501107204124),(1429,100067638714425),(1430,136903896236219),(1431,1891617409095147612),(1432,15705358435),(1433,139654889177183),(1437,128658296529007),(1439,1062978718233223341),(1443,115459500160689885913268276),(1444,986394983572717723),(1445,4612231013360290168885),(1449,100065759666233),(1451,139650460450984),(1458,105565196886077),(1463,11474739607242592477278),(1465,1720480623255085150),(1467,122608030023835),(1474,103371644034197779305365586),(1480,14020390289414376366172),(1483,9371508999878261571646),(1487,93698835254475031614775334),(1489,127558852665510),(1492,208921437380668),(1495,1396215952123822142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1fd205dc9f50ff9 0x1e643de876f01aa 0x33e25b80cd8f0a 0x22637480890eb1) (w 0x13a410740d58e82 0x3c2fa872f10ce 0x1d6c038816681b3 0x116c3c140718fce)) (q (w 0x3fe52b88ce81e7 0x200c27180050fd1 0x3a413683068203 0x11f450c83df05e6) (w 0xa457d81c5029e 0x3c2fa410b8016 0x2bec0dd821a821f 0x30c1f5814f15d2))) (q (q (w 0x1fd208dc3251072 0x1c7c43d8123821e 0x99431387f30bca 0x86c0ec810906be) (w 0x134457d84cf05d6 0x46c19280c3096e 0x2a84051835e8263 0x9b410d801d03b2)) (q (w 0xf7c23e84750216 0x424098814f01c2 0x8c441c800b0186 0x11ea051c11b064a) (w 0x11c04ac09b012a 0xbac11b811706be 0x46c01584b511d2 0x133c10d883b03b2)))) (q (q (q (w 0xc9406180a3095e 0x200459987208137 0x1794080850a8213 0x1cd439b888b0dfe) (w 0x1fca080c109021e 0x49c313810115e2 0x12dc268809b0232 0x46c0518237095e)) (q (w 0x26e06180050462 0x179438f887b004d 0x181c3ce860b00d2 0x2d2c3e3402788fe) (w 0x11fc37180270f1a 0x21a445e40278fe6 0x5743e288050c16 0x3c01340698f16))) (q (q (w 0x43a013c7f300d2 0x12bc25b806992a2 0x3c401384e11666 0x26c3f9847f0186) (w 0x2862013c237000a 0x2bec0dd8b3f03ce 0x20e431683eb029e 0x2422013c0270147)) (q (w 0x14e44e980d91666 0x124404a81c301da 0x2302004c7f70012 0x1fdc107800d0a86) (w 0x22ac045400d800a 0x219c3fb800d02c2 0x36002810f0e5e 0x4bc08b830908b1))))) (q (q (q (q (w 0x43c397800d0922 0x23a411b80090fea 0x12d410184b709a6 0x20e4005802b095e) (w 0x9c00287f70136 0x2a82004c0c30146 0x23a423e810b003a 0x28c41c802b094a)) (q (w 0x6042a18876801b 0x219c045c06b0c0e 0x43c1b7872f074a 0x340a784b708de) (w 0xac24684910076 0x8dc27087f70136 0xa40048005004e 0x3641c800b0146))) (q (q (w 0x143fb808b041d 0x22e25b81228077 0x21ec04580e108e9 0x8dc006803b0e7e) (w 0xa4013800909c2 0x26c41c800b0186 0x163430040098146 0x3841ef810b05e6)) (q (w 0x24268814f095e 0x28c41c800b0186 0x18c07740098462 0x365a3878c8017) (w 0x9e3be80430ef1 0xa63f2805f0f31 0xee06e8b07002d 0x10e0168a7f1745)))) (q (q (q (w 0x17e27084b1130d 0x1e4c3a989b10f6d 0x2561b788388117 0xea04dc2ab0385) (w 0x11241eb403b8472 0x7840d340a38702 0x1ec02240d9834a 0x2acc1be80d902de)) (q (w 0x4c14a80a30046 0x1ee03e816a808b 0xe041eb840d009d 0xbc0b980d90046) (w 0x1160098295008a 0x4c14f81ed0155 0x18c1528078809f 0xc440da800680f3))) (q (q (w 0x77c0c3881e800f 0x28e072812e80fb 0x139424e8075093d 0x17d40eb86b308aa) (w 0x21ec08785590bf2 0x1d626187f70e7e 0x2ae2328b2d1085 0x21ec05580750fc9)) (q (w 0x1fda03ac4c30e7e 0x2262055c075018e 0x2ac3f28b2d02f6 0x189c3fb846500ea) (w 0xd406580b480eb 0x2ae1068074806b 0x130c397822f1721 0x145431740c780ea)))))) (q (q (q (q (q (w 0x19442b18367159e 0x127c21180b3103e 0x181c0c38a27093a 0xac406388670d0e) (w 0x130c22a84e50156 0x1c4c740ab8fee 0xc4459680a50f56 0x1d423280ab0fca)) (q (w 0xa2003c61b0c4e 0x219c52f40758dd2 0x1f62052c10f0e5e 0x218c4a240ab800e) (w 0x31e26381788167 0x118424f80351035 0xb7403e865b0cfa 0x1a1c3058317030e))) (q (q (w 0x152065c7110e5e 0x32c000824911ca 0x1bfc39a865905ba 0x1f433387110e6e) (w 0x1f62e9835e8003 0x1bfc38e88670329 0x273c59240cb8e4e 0x249c28485f50bf2)) (q (w 0x36637e87350e82 0x20e204dc5510135 0x168c2ec40dd8296 0x219c305887481c3) (w 0x3c639a872f0d4e 0x1ea080c53b0bc1 0x123c03c8045024e 0x123c0278582808b)))) (q (q (q (w 0x10841ed403f807e 0x15942b3851707e6 0x1362027c1ff03ee 0x1e62fe85730376) (w 0xc3c3718a6f1339 0x426287864a80f7 0x11f2085c2db0491 0x1fd208dc47503ba)) (q (w 0xd4430540ab8156 0x167408f88670002 0x1c4411588f50e5e 0x5945c2400185ba) (w 0x265c1f88864823f 0x59c28585090192 0x195424e849f0dfe 0x139422d8a5f0e8a))) (q (q (w 0xee028803a8193 0x21fc57d8a991071 0x2400282371476 0x12d456e86f08247) (w 0xbec57783e915f6 0x20cc51d41238246 0x16442bd8142825f 0xf9c16085790aee)) (q (w 0x1fd417d81230fca 0x20e419387f70c46 0x4ce4d087bc8263 0x9c2c880830191) (w 0x24ec2bd85730976 0xac4248809101e2 0x20e11b87f70fea 0x3cc27881eb10f1))))) (q (q (q (q (w 0x12c1ec87e50266 0x20c23a847b096e 0xdac1f3884f0fee 0x1f9418482370f32) (w 0xb0409882310246 0x1cfa041c7f51072 0x1fdc0b680c9945a 0x1644097857b0672)) (q (w 0x1fd404185790aee 0x4c409187e5046e 0x124409640838582 0x2eba078c107158e) (w 0x1d0435389dd0016 0x185c3fb82370c16 0xf6422d849c81e7 0x3cc25b85fd0aee))) (q (q (w 0x182c39f86b301e2 0x20c30b89870fee 0x8c409187e50612 0x20e16082bb0262) (w 0x3c623e848d1615 0x8a041c2c30105 0x3c423c40f38d7a 0x3c453180f281e3)) (q (w 0x101c2ba40f38106 0x3c40798107882a 0x15cc2c484dc81e3 0x3ce0418a63020e) (w 0x124455089e300fd 0x20e42bc836b08ea 0x3cc07880830462 0xb1c507407f90e6)))) (q (q (q (w 0x6ec0048afb005e 0x101c2b840f1837e 0x3ce23a872b082a 0x1fdc4a289411275) (w 0x41e1c584390c2a 0x186c2e884fd087d 0x1fd42bd87e5020e 0x1fc2b6808301e2)) (q (w 0x2b5c3de41078c42 0x4b624880c08247 0x1cdc097c6ff1125 0x24407781191276) (w 0x13f408b413188e2 0x11e430d80e5026b 0x4c63f280470262 0x2e09881250015))) (q (q (w 0x44c30a81230fed 0x1e6404d8019014e 0x45c30d84fc814f 0x29c091c0470227) (w 0x2c25b80e70122 0xdfc01186210fea 0x6ec11b836f06fa 0xaf441c808301e2)) (q (w 0x15b42bd8627058e 0x1fc0df8107005e 0x124407381228017 0x8dc20a80f30046) (w 0xb1c04180f10376 0x1fc0df8107005e 0x29e41c800b06d2 0x124402380a30225))))))) (q (q (q (q (q (q (w 0x8dc053847d08ea 0x189c163808301e2 0x1fc0df8107005e 0x28e41c800b06d2) (w 0x4b40728047022d 0x1e42c484fd08fa 0x2c1b480a30c2e 0x6fc11b8107005e)) (q (w 0xb1c41c808301e2 0x39423e400b80fe 0x186c27e811701ce 0xbc3918491008e) (w 0x20641f083e70046 0x6ec11b800b0ae2 0x20e404180f1037e 0x60a005c07f058e))) (q (q (w 0x2cfa00ec01d14c6 0x1fda03cc83906d6 0x1b42d2859102ce 0x20ca036c7e50016) (w 0x45c4a7407f818a 0x39c036807f09fa 0x2c2bb80f108f2 0x45c42d406d8106)) (q (w 0x28e23780e7012a 0x464303812f0e89 0x28c30080ef0fea 0x16443fb84fd130e) (w 0x3c43f282bd0412 0x1b424880470aee 0x169411b80830016 0x298c23e406d8016)))) (q (q (q (w 0x20e4036836b0ade 0x4d2036c0830016 0x12341d2802f0b6a 0x2c04a87230876) (w 0x3543e640a38106 0xbc2db860700e2 0x1e643fb84fd022e 0xdf403f80910b22)) (q (w 0x11c0df856f0146 0x18c07282c901ba 0x8dc03680e901d6 0x11e041800b1072) (w 0x17fc26c81bb0591 0x11d2036c0c100c7 0xb242bb885d06d6 0x1fd45b2822a80e3))) (q (q (w 0x171c057407f8fee 0x1e1203fc59100fe 0x12dc03f861d0266 0x6ec011837f08ea) (w 0x1b43fa809100e2 0x1e640258aa10922 0x940238231046e 0x12e041800b1072)) (q (w 0x16d43fb80b30c0d 0x2541c5843b074a 0x164423784dd07c2 0x943f280910016) (w 0x1e4011406d891a 0x18c036407186fe 0x12c038847b08fa 0x17140418839008e))))) (q (q (q (q (w 0x1d43a040478016 0x20cc3fb89870c0e 0x282c00e80b90922 0xb1c2c88083046e) (w 0x2534005856b008e 0x137447b80a0803b 0x16443fa84b70122 0x162420a857b0016)) (q (w 0x11c163801d14c6 0x29e4303401d8106 0x185c3fb89870942 0x2c2c884b709ba) (w 0x8c4058811b0fca 0xdac1f083d9004a 0x11c163801d0aee 0x2c53189e08017))) (q (q (w 0xb1c00e857706d6 0x2e41c80470106 0x19fc01a810b0169 0xe407d83670c66) (w 0x1964359849f093a 0x23c43a0873f0272 0x99c454814903b6 0x188400580aa803b)) (q (w 0x139400e87848017 0x1f9422a82b10972 0x1e643fb8231165a 0x188c3de87d9046e) (w 0x185c3ec80070fea 0x763ec80070fea 0x35c3cc8b9f0fed 0x9639a86a7046e)))) (q (q (q (w 0x3c49d80750e69 0x2c11b87f50fca 0x1ac00e80510c42 0x4fc3a440358016) (w 0x11e39987f48073 0x1fda025c4990c42 0x8dc057861b019a 0x12c2a18035003a)) (q (w 0xa2031c2310c42 0x1cd43748499046e 0x18843fa804b0bea 0x1404566402980c6) (w 0x8f4021802f1692 0x2400585430c36 0x12e11b8035003a 0x12c08180cf08e9))) (q (q (w 0x1fdc31085430bda 0xd411886270c36 0x17d2025c237003a 0xcc0af84b7004a) (w 0x216411881030a5e 0x4dc31087f50386 0x150c31380430096 0xa43f28009006a)) (q (w 0x9600e82370c36 0x4dc0128b491599 0x1f94004823d0086 0xd400e800b0052) (w 0x27ca004c2370a86 0x260058009001e 0x5a200ec6210155 0x9639f887b1046)))))) (q (q (q (q (q (w 0x2400589190c11 0x1e6418980250c06 0x2c0074009846e 0x24fa004c9f30012) (w 0x4f2005c7d9000e 0x2631387bd0012 0x463a0801111b1 0x1e6453289af1335)) (q (w 0x2d5a012c0090f56 0x6c39f40298012 0x22b408283108067 0xd611782a3012e) (w 0x3b40038491023d 0x13944c582a30fea 0x1fdc04b819f0fca 0x25a43a086e90c42))) (q (q (w 0x67c3f284e5045e 0x243fb8097006a 0x14a005c00b006b 0x640ce8255060a) (w 0x12440328617006e 0xd400580990386 0x92005c0090546 0x23b4012401996de)) (q (w 0x5ec0ad8018804b 0x2dca00cc7f70012 0x2240d940358012 0x1a9c11787990116) (w 0x24400580350e82 0x1fd430d87f7012e 0xd631080090f56 0x1d4200cc0910031)))) (q (q (q (w 0x6cc01c813f123e 0x243d586a70dd2 0x1f9425d8b2f0f32 0x243fa8019000a) (w 0x5ec01288988033 0x25c00486170fee 0x2c01a888702b6 0xd400588870032)) (q (w 0x25c188822f012e 0x3c56987bc8017 0x1fdc04886210fea 0x2c00487ab0c36) (w 0x6630d80290017 0x1eac3de801b1479 0x62c07f40258012 0x1bc16c89d7056e))) (q (q (w 0x63443d86af0dfe 0x1cfc3a281cf08be 0xc3c09088a70726 0x1e1c3a5877f001a) (w 0x2c1c04880250efa 0x243fa84050f56 0xd0a006c7f70016 0x1eac04880270066)) (q (w 0x26c006800b0012 0x7430d87f70032 0x1fda006c6210fea 0xec00680510126) (w 0x2262006c00d0016 0x1ee400d830f0e7e 0x1eac005800d0f02 0x18843fa80070012))))) (q (q (q (q (w 0x1eac005898f0fee 0x1e313861b0012 0x1ccc2fa40098fe6 0x1fd4020871f10f6) (w 0x18640b18005046e 0x1f62005c0090af6 0x26443c280bd007e 0x2c0c3f787ab0396)) (q (w 0x222c2f085e504fa 0x1fcc3fa893b0e6a 0x18640b1857b0016 0x3600380050fca) (w 0x1fd41a584bb0079 0x58c00287e5001a 0x215a006c00b0c32 0x173c0de88b1137e))) (q (q (w 0x142c3800b001a 0x3648885e48017 0x8bc24e8b170081 0x1f944c8878508b6) (w 0x11c3fa809f000a 0x142b883d90012 0x2c30c81630b4a 0x68c1528016800b)) (q (w 0x6600384968017 0x70200ec0070929 0x167c3374007800e 0x228c38189c90b3a) (w 0x14ec08083930e3a 0x9e25887e4804b 0x22014c85914a9 0xa6c09540339656)))) (q (q (q (w 0xde2a68058806b 0x7f201cc4bb00ad 0xf8c3f2403b84d6 0xfe1f587e4807b) (w 0x1f92020c3e90fc9 0x2fc3f240438186 0x12e26987e4808f 0x1f92028c4cf0fc9)) (q (w 0x12b43f240539692 0x16625987e480af 0x362018c4e90061 0x2c0d0406389ca) (w 0x2b403b400b845a 0x154c116802d089a 0x106020857080d7 0x4e00985531265))) (q (q (w 0x1b618f83211325 0xae01b802b00d5 0x20e201bc5b70081 0x15c2020c571007e) (w 0x7c42b8406b807e 0x1ac4bc805280df 0x2ddc02b4053808e 0x6423c405780b2)) (q (w 0x14c021894e8033 0xf601e80590087 0x14e1d7808f0f31 0x1c74433899d0419) (w 0x2202038c4e900a6 0x14c03885e5045e 0x243fb87bd09d2 0x14c2038c61900a7)))))))) (q (q (q (q (q (q (w 0x228c41581b1068a 0x29b203ac5e50e3a 0x219c45a406b80d6 0x1e627481b080ef) (w 0x1e62038c62500e1 0x1fe3d5807980f2 0x20e11685471191 0x1c7a044c0710fe9)) (q (w 0x10a001c5e10006 0x1c4a021c047129a 0x4a023c4f701fa 0x102009c22d054a) (w 0x36c350408b8b46 0x43c2fa82e30ab2 0x1c7c43d80d30bf2 0x1e143fa88850bca))) (q (q (w 0x2463ec808f80e2 0x181c290851d0ce1 0x1fd427485e706ca 0x1fbc07b809380e2) (w 0x22143c2804d0102 0x24401988810fea 0x792048c7d900e2 0x5c0bb80290656)) (q (w 0x24c06f40178106 0x5c3f7805d0006 0x22143c2804d0506 0x23c44080330fea) (w 0xe3ec80710122 0x4e04080130055 0x5a001c0030011 0x116c05b40178102)))) (q (q (q (w 0x32c567871c8053 0x116c3fa84bb0bca 0x3c2ac807109e2 0xae03887f50a36) (w 0x1c43fa89511275 0x3a015c7f70056 0x20c2040c57b0116 0x228c433820b09ea)) (q (w 0x223c4be83228107 0x92c02a8189011a 0x20c46b845f029a 0x1a7427481870432) (w 0x219c39286410e3e 0x178c39386ff0e3a 0x19ac3298699119e 0x21ec2fb82e30c72))) (q (q (w 0x207438f84c70992 0x2041a584650bc6 0x122a045c0710fea 0xc8c4478427010e) (w 0x117c335824b00aa 0x20c467863911ae 0x1bfc2fa8187098e 0x21ec34e88671146)) (q (w 0x1c7439382e305ca 0x1a7c2f287310e3e 0x150403887f509d2 0x263c3d580810116) (w 0x1e1423287f50ede 0x15603880030056 0x236444c801300e9 0x384274878f08a2))))) (q (q (q (q (w 0x3c04081b7006e 0x5c11685470af6 0x4e2f2871d10ce 0x131c03684271411) (w 0x17d444c803b0b42 0x1bfc008892705c6 0x219c41588a3035a 0x1c9c445873110f6)) (q (w 0x1794009871f0e3a 0x146c27480790d3e 0x5c3cc87f50696 0xac3c2805500e2) (w 0x1a2008c7f700a6 0x4406887f50976 0x46008800500e2 0x4e02885850079))) (q (q (w 0x5fc277804f1061 0x3c3038609018e 0x193448c87f1021e 0x2a9c38f887b1292) (w 0x1fd43f7871d10ce 0x162015c0710fee 0x20e4011803f0096 0x4c021821b0376)) (q (w 0x1eac30583090052 0x21ec359801b10ce 0x1c7c38e8b3b0b26 0xc27485e50d3e) (w 0x1fdc00887ef0f0a 0x1eaa009c0710fea 0x1ec2bd85910082 0x27c398869f0056)))) (q (q (q (w 0x1fdc0088785001a 0x1fd40098b650f7a 0xe4000400d80e2 0x1ef400684e50976) (w 0x1e1400184650026 0x1fd43fb80110fde 0x3630f800180e2 0x343de80151045)) (q (w 0x3440028b31001e 0x443c287f50002 0x1c43ba400180e2 0x46038858e801b) (w 0x1f4a009c07109bd 0x1c43fd401580e2 0xae03887a08053 0x2cca01bc07105f9))) (q (q (w 0x4004403980e2 0xee2a980448003 0x1e9c012c0470049 0x95c11b803d89d2) (w 0xfc11b87ac807f 0x6e2f0871f0036 0xe401480250029 0x17414182570036)) (q (w 0xec3ac40158fee 0x22040198003002a 0x1e14000804d0506 0x22001c61f0012) (w 0x400180159102 0xcc00b898c8007 0x5400480010006 0xc43ca40018002)))))) (q (q (q (q (q (w 0x5612180008007 0x18a00bc22f0001 0x13a405d401b8976 0x5c03f87f6804b) (w 0x6e00a801a8053 0x122018c61f0051 0xa40028031001e 0xc3d140058112)) (q (w 0xa625b8b968007 0x1ba018c885021d 0xce00085a302fa 0x6201cc06b0001) (w 0x2534033804b12be 0x42d180330072 0xe62d1806e8033 0x257c23e89f700ad))) (q (q (w 0x6a01dc00100ca 0x964494401b9116 0x13a401e87a70e26 0xc644eb403d800a) (w 0x1aac084828d1326 0x73451386570d06 0x1cc02e803d05b2 0x21ec1a58005010a)) (q (w 0x1c9c37f871f0d5e 0x1c744338025154e 0x1200ac001002a 0x542f0402596a6) (w 0x56000807300ba 0x5c0c280250fee 0x25fc2228014804b 0x5c012800501f2)))) (q (q (q (w 0x47400240158112 0x3d200ac015002e 0x1762012c00102e2 0xaa01ec5ad0896) (w 0x2d4a006c00d04ea 0x5c0398005002e 0x102c003402b8002 0x50201fc001081a)) (q (w 0xd42288129086a 0xfe0008065007e 0xc24086802901dd 0x1940f98035121e) (w 0xa6000800f024e 0x142020ca6d0001 0xdfc00384b7014a 0xa43fb80010082))) (q (q (w 0xfc2ec859110b2 0x8b42a3817d0066 0x5c00a802b0112 0x16e407140078002) (w 0x18409481410152 0x8b42a38039129a 0x25b401140298002 0x10d40e486610252)) (q (w 0x8b42ec8451005a 0x1fda011c00103e6 0x45408680270336 0xd2402d838b0612) (w 0x2740ba852d00fa 0x4c0ab81a90016 0x8c01b8011006a 0xa4012854703e6))))) (q (q (q (q (w 0x141328007003a 0x400a80170056 0x9c064860a8017 0xc242168aab00be) (w 0x4dc0ba8a230222 0x2a2008c547005e 0x4e000894b15b2 0xdbc1c589d90061)) (q (w 0x49c00980238112 0x7c044800f0022 0x740148021038e 0x9940128017000e) (w 0xf401581f1000a 0x151c2ec840b081a 0x46005822d002a 0x10241c480230081))) (q (q (w 0x7401487f70022 0x1c0028265002e 0x2e00580150056 0x2a3a008c8850e09) (w 0xb2c5d4872f10ce 0x21640088309121e 0x3c3fb800b0b22 0x994003801d0052)) (q (w 0xac044822d000a 0x5c5a98017002a 0x12dc01d4007800a 0x6c43d8019021e) (w 0xd2c4d285e10e3e 0x1c7403b80028017 0x1782001c0f9001a 0xd2c0058003134a)))) (q (w 0x3e400680150f56 0x5c002897f00e6 0x5c08e8001000e 0x5c08e4003800a) (w 0x1c30f8002800f 0x240008231000a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h58 h59 h61 h64 h89 h107 h112 h114 h120 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u25 := (R u89 Z1216 89)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have u48 := (R (R (R Z4140 u50 50) u112 112) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4165,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1142 71),(R u6 Z1925 6),(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z524 u67 67) u107 107),Z1390,(R u43 Z2185 43),Z3446⟩,⟨(R u7 Z706 7),Z1529,(R (R Z2431 u107 107) u112 112),Z3763⟩,⟨(R Z945 u67 67),Z1730,(R (R Z2776 u50 50) u56 56),Z4052⟩⟩,⟨⟨(R u70 Z279 70),Z1194,(R u7 Z1973 7),(R u128 (R u120 Z3301 120) 128)⟩,⟨Z568,Z1416,(R Z2300 u61 61),Z3570⟩,⟨(R u48 Z758 48),Z1553,Z2600,Z3860⟩,⟨Z999,Z1784,(R Z2829 u56 56),Z4075⟩⟩,⟨⟨(R u65 Z399 65),(R u89 Z1263 89),Z2011,Z3335⟩,⟨Z619,(R u89 Z1465 89),(R u48 Z2340 48),Z3619⟩,⟨(R u65 Z824 65),Z1582,Z2667,Z3883⟩,⟨Z1048,Z1833,Z2850,Z4097⟩⟩,⟨⟨Z459,(R (R Z1348 u25 25) u59 59),(R u57 Z2081 57),Z3390⟩,⟨(R u70 Z667 70),Z1497,Z2382,Z3710⟩,⟨Z900,(R u1 Z1649 1),Z2707,Z4031⟩,⟨(R u70 Z1095 70),Z1884,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4121⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1152 71),(R u70 Z1941 70),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z529,Z1394,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3491⟩,⟨(R u71 Z721 71),Z1534,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3803⟩,⟨Z975,(R (R Z1745 u66 66) u114 114),Z2787,Z4060⟩⟩,⟨⟨(R u71 Z311 71),(R u120 Z1202 120),(R u7 Z1978 7),(R u128 (R Z3313 u112 112) 128)⟩,⟨Z576,Z1420,Z2311,Z3578⟩,⟨Z777,Z1565,Z2630,Z3864⟩,⟨Z1003,Z1799,(R u120 Z2836 120),Z4079⟩⟩,⟨⟨(R u89 (R u65 Z411 65) 89),(R (R Z1292 u25 25) u58 58),Z2038,Z3353⟩,⟨(R u6 Z635 6),(R Z1478 u125 125),(R u48 Z2345 48),Z3641⟩,⟨(R u89 (R u65 Z835 65) 89),Z1586,Z2681,Z4015⟩,⟨(R Z1056 u69 69),Z1839,(R u120 Z2892 120),Z4102⟩⟩,⟨⟨(R Z468 u66 66),Z1378,(R (R Z2138 u44 44) u58 58),Z3415⟩,⟨(R u70 Z676 70),Z1508,(R u48 (R u43 Z2388 43) 48),Z3719⟩,⟨(R Z923 u3 3),(R u65 Z1670 65),(R Z2726 u61 61),Z4035⟩,⟨Z1105,Z1892,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4137⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1158,(R u70 Z1949 70),(R u128 Z3246 128)⟩,⟨(R Z552 u44 44),Z1405,Z2265,Z3519⟩,⟨(R u71 Z729 71),Z1540,(R u57 Z2499 57),Z3824⟩,⟨Z979,Z1752,Z2806,Z4064⟩⟩,⟨⟨Z368,(R u121 (R u89 Z1249 89) 121),(R u71 Z1994 71),Z3320⟩,⟨Z580,Z1428,(R Z2326 u125 125),Z3593⟩,⟨(R u1 Z795 1),Z1571,(R Z2643 u113 113),Z3874⟩,⟨(R Z1027 u5 5),(R Z1820 u44 44),(R u120 Z2840 120),Z4087⟩⟩,⟨⟨Z437,(R u89 Z1303 89),(R (R Z2059 u72 72) u112 112),Z3376⟩,⟨(R u6 Z644 6),Z1485,Z2361,Z3656⟩,⟨(R (R Z868 u2 2) u50 50),Z1593,(R u120 Z2691 120),Z4019⟩,⟨(R u6 Z1067 6),Z1848,(R u128 (R u120 Z2899 120) 128),Z4110⟩⟩,⟨⟨(R u43 Z484 43),Z1382,Z2158,Z3427⟩,⟨Z686,Z1516,(R u43 Z2394 43),Z3735⟩,⟨Z928,Z1693,(R (R Z2747 u113 113) u125 125),Z4042⟩,⟨(R u7 Z1118 7),(R u6 Z1909 6),Z3158,(R (R Z4148 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1187 u8 8) u56 56),Z1958,(R u128 (R u120 Z3292 120) 128)⟩,⟨Z560,Z1411,Z2276,Z3550⟩,⟨Z739,Z1547,(R u57 Z2506 57),Z3837⟩,⟨Z986,(R Z1769 u3 3),Z2820,(R (R Z4070 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z379 1),(R u121 (R u89 Z1257 89) 121),(R u71 Z2002 71),Z3327⟩,⟨Z609,(R (R Z1453 u25 25) u61 61),(R u48 Z2330 48),Z3614⟩,⟨(R u1 Z808 1),Z1576,Z2647,Z3879⟩,⟨Z1037,Z1828,Z2845,Z4091⟩⟩,⟨⟨Z450,Z1328,(R u57 Z2074 57),Z3384⟩,⟨(R u6 Z651 6),Z1491,Z2372,Z3689⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1613 u64 64),Z2700,(R (R Z4025 u50 50) u114 114)⟩,⟨(R u70 Z1086 70),Z1852,(R u120 Z2908 120),(R (R Z4116 u50 50) u114 114)⟩⟩,⟨⟨Z501,Z1386,(R (R Z2166 u105 105) u122 122),Z3439⟩,⟨(R u7 Z695 7),Z1520,Z2422,Z3758⟩,⟨Z935,(R (R Z1718 u2 2) u50 50),(R (R Z2752 u113 113) u125 125),Z4048⟩,⟨(R u7 Z1126 7),(R u6 Z1920 6),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4166,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1144 71),(R u70 Z1935 70),Z3211⟩,⟨(R (R Z526 u67 67) u107 107),Z1391,(R u43 Z2188 43),Z3469⟩,⟨(R u71 Z714 71),Z1530,(R (R Z2433 u107 107) u112 112),Z3784⟩,⟨(R Z950 u67 67),(R (R Z1742 u66 66) u114 114),(R u120 Z2781 120),Z4054⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u120 Z1196 120),(R u7 Z1974 7),(R u128 Z3303 128)⟩,⟨Z569,Z1417,(R Z2301 u61 61),Z3572⟩,⟨(R Z760 u8 8),Z1562,(R Z2615 u59 59),Z3861⟩,⟨Z1000,(R (R Z1794 u67 67) u107 107),(R u120 Z2833 120),Z4076⟩⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z1269,(R u48 Z2016 48),Z3337⟩,⟨Z622,(R u89 Z1466 89),(R u48 Z2341 48),Z3620⟩,⟨(R u89 (R u65 Z826 65) 89),Z1583,(R u120 Z2678 120),Z3884⟩,⟨(R Z1051 u69 69),Z1836,Z2858,Z4099⟩⟩,⟨⟨Z460,(R Z1373 u123 123),(R u57 Z2083 57),Z3405⟩,⟨(R u70 Z668 70),Z1499,(R u48 (R u43 Z2383 43) 48),Z3713⟩,⟨Z907,(R u1 Z1650 1),Z2712,Z4032⟩,⟨(R u70 Z1100 70),Z1886,(R (R (R Z3074 u58 58) u59 59) u64 64),Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1153 71),(R u70 Z1944 70),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z533,Z1395,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3498⟩,⟨(R u71 Z723 71),Z1535,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3816⟩,⟨Z976,Z1746,Z2788,Z4061⟩⟩,⟨⟨(R u71 Z312 71),(R u120 Z1204 120),(R u71 Z1988 71),Z3317⟩,⟨Z577,Z1421,Z2317,Z3581⟩,⟨(R (R Z789 u72 72) u112 112),Z1566,Z2639,Z3866⟩,⟨Z1017,Z1800,(R u120 Z2837 120),(R (R Z4083 u50 50) u114 114)⟩⟩,⟨⟨Z421,(R (R Z1293 u25 25) u58 58),(R u120 Z2040 120),Z3372⟩,⟨(R u6 Z638 6),Z1481,Z2346,Z3642⟩,⟨Z845,Z1587,Z2682,Z4016⟩,⟨Z1057,Z1841,(R u128 (R u120 Z2893 120) 128),Z4104⟩⟩,⟨⟨(R Z472 u66 66),Z1379,(R (R Z2140 u44 44) u58 58),Z3417⟩,⟨(R u70 Z677 70),Z1509,(R u48 (R u43 Z2389 43) 48),Z3722⟩,⟨(R Z924 u3 3),(R u65 Z1673 65),Z2729,Z4037⟩,⟨Z1110,Z1895,(R u128 Z3095 128),Z4138⟩⟩⟩,⟨⟨⟨Z187,Z1163,(R u70 Z1950 70),(R u128 Z3247 128)⟩,⟨(R Z553 u44 44),Z1406,Z2269,Z3522⟩,⟨(R u71 Z730 71),Z1541,(R u57 Z2502 57),Z3830⟩,⟨Z981,(R u43 Z1754 43),Z2817,Z4065⟩⟩,⟨⟨(R u1 Z370 1),(R u121 (R u89 Z1251 89) 121),(R u71 Z1997 71),Z3321⟩,⟨Z599,(R Z1449 u25 25),(R (R Z2327 u105 105) u125 125),Z3596⟩,⟨(R u1 Z798 1),Z1572,(R (R Z2644 u113 113) u123 123),Z3875⟩,⟨Z1031,(R Z1821 u44 44),(R u120 Z2841 120),Z4088⟩⟩,⟨⟨(R Z442 u2 2),Z1312,(R u57 (R u43 Z2067 43) 57),Z3378⟩,⟨(R u6 Z647 6),Z1486,Z2362,Z3661⟩,⟨Z873,Z1599,(R u120 Z2692 120),Z4020⟩,⟨(R u6 Z1073 6),Z1849,(R u128 (R u120 Z2900 120) 128),Z4111⟩⟩,⟨⟨(R u43 Z490 43),Z1383,Z2161,Z3432⟩,⟨(R u7 Z688 7),Z1517,Z2398,Z3737⟩,⟨Z929,Z1695,(R (R Z2748 u113 113) u125 125),Z4045⟩,⟨(R u7 Z1120 7),(R u6 Z1914 6),Z3178,(R (R Z4150 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1190,(R u7 Z1965 7),(R u128 (R u120 Z3295 120) 128)⟩,⟨Z563,Z1412,Z2283,Z3563⟩,⟨(R u48 Z746 48),Z1549,Z2594,Z3854⟩,⟨Z987,Z1773,Z2821,Z4071⟩⟩,⟨⟨(R u1 Z383 1),(R u121 (R u89 Z1258 89) 121),(R u71 Z2003 71),Z3328⟩,⟨Z610,(R u89 Z1455 89),(R u48 Z2332 48),Z3615⟩,⟨(R u1 Z811 1),Z1578,Z2655,Z3880⟩,⟨Z1039,Z1829,Z2846,Z4093⟩⟩,⟨⟨Z451,(R (R Z1344 u25 25) u59 59),(R u57 (R u43 Z2076 43) 57),Z3385⟩,⟨(R u6 Z653 6),Z1493,Z2374,Z3690⟩,⟨(R (R Z895 u66 66) u114 114),Z1627,Z2701,Z4026⟩,⟨(R u70 Z1089 70),(R Z1874 u5 5),(R u57 Z2926 57),Z4117⟩⟩,⟨⟨Z503,Z1387,(R (R Z2167 u105 105) u122 122),Z3441⟩,⟨(R u7 Z697 7),Z1525,Z2424,Z3759⟩,⟨Z937,Z1720,Z2753,Z4049⟩,⟨(R u7 Z1127 7),(R u6 Z1921 6),(R (R Z3184 u58 58) u64 64),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4167,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1148 71),(R u70 Z1938 70),Z3231⟩,⟨Z527,Z1392,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3472⟩,⟨(R u71 Z717 71),Z1531,(R u48 Z2439 48),Z3787⟩,⟨Z951,(R (R Z1743 u66 66) u114 114),(R u120 Z2782 120),(R (R Z4056 u50 50) u114 114)⟩⟩,⟨⟨(R u7 Z296 7),(R u120 Z1198 120),(R u7 Z1976 7),(R u128 (R u120 Z3305 120) 128)⟩,⟨Z574,Z1418,Z2304,Z3574⟩,⟨Z766,Z1563,(R Z2616 u59 59),Z3862⟩,⟨Z1001,(R (R Z1797 u67 67) u107 107),(R u120 Z2834 120),Z4077⟩⟩,⟨⟨(R u65 Z405 65),Z1280,(R u48 Z2022 48),Z3339⟩,⟨Z625,Z1468,(R u48 Z2342 48),Z3632⟩,⟨(R u65 Z830 65),Z1584,(R u120 Z2679 120),Z3885⟩,⟨(R Z1053 u69 69),Z1837,(R u128 (R u120 Z2887 120) 128),Z4100⟩⟩,⟨⟨Z463,Z1375,Z2117,Z3412⟩,⟨(R u70 Z670 70),Z1500,(R u48 Z2385 48),Z3716⟩,⟨Z913,(R u1 Z1656 1),(R Z2722 u61 61),Z4033⟩,⟨(R u70 Z1102 70),Z1889,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R Z4133 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u71 Z1155 71),(R u70 Z1946 70),(R (R Z3237 u59 59) u61 61)⟩,⟨Z538,Z1396,Z2263,Z3501⟩,⟨(R u71 Z726 71),Z1537,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3817⟩,⟨Z977,(R u43 Z1748 43),(R u120 Z2794 120),Z4062⟩⟩,⟨⟨(R u71 Z313 71),(R u120 Z1207 120),(R u71 Z1991 71),Z3318⟩,⟨Z578,Z1423,(R (R Z2323 u105 105) u125 125),Z3589⟩,⟨(R (R Z790 u72 72) u112 112),Z1569,(R (R Z2641 u113 113) u123 123),Z3868⟩,⟨Z1022,Z1805,(R u120 Z2838 120),Z4084⟩⟩,⟨⟨Z424,(R (R Z1294 u25 25) u58 58),(R u120 Z2043 120),Z3373⟩,⟨(R u6 Z641 6),Z1482,Z2348,Z3651⟩,⟨Z847,Z1588,Z2683,Z4017⟩,⟨(R u6 Z1060 6),Z1846,(R u128 (R u120 Z2894 120) 128),(R (R Z4106 u50 50) u114 114)⟩⟩,⟨⟨Z474,Z1380,(R (R Z2141 u44 44) u58 58),Z3422⟩,⟨(R u70 Z679 70),Z1510,(R u48 Z2390 48),Z3724⟩,⟨Z925,(R u65 Z1679 65),Z2736,Z4039⟩,⟨(R u7 Z1113 7),(R Z1900 u69 69),(R u128 Z3097 128),Z4139⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1174,(R u70 Z1951 70),(R (R Z3263 u123 123) u125 125)⟩,⟨Z556,Z1409,(R (R Z2270 u107 107) u112 112),Z3524⟩,⟨(R u71 Z732 71),Z1543,(R u57 Z2503 57),Z3833⟩,⟨Z982,(R u43 Z1760 43),Z2818,Z4066⟩⟩,⟨⟨(R u1 Z373 1),(R u121 (R u89 Z1252 89) 121),(R u71 Z1999 71),Z3323⟩,⟨(R Z601 u5 5),(R (R Z1450 u25 25) u61 61),(R (R Z2328 u105 105) u125 125),Z3602⟩,⟨(R u1 Z802 1),Z1573,(R Z2645 u123 123),Z3876⟩,⟨Z1032,(R Z1823 u44 44),Z2843,Z4089⟩⟩,⟨⟨(R Z443 u2 2),(R Z1321 u122 122),(R u57 Z2070 57),Z3380⟩,⟨(R u6 Z648 6),Z1488,Z2363,Z3663⟩,⟨Z876,(R Z1609 u64 64),Z2693,Z4021⟩,⟨(R u6 Z1076 6),Z1850,(R u128 (R u120 Z2902 120) 128),Z4112⟩⟩,⟨⟨(R u43 Z493 43),Z1384,(R (R Z2164 u105 105) u122 122),Z3434⟩,⟨(R u7 Z691 7),Z1518,(R u43 Z2399 43),Z3739⟩,⟨Z931,Z1698,(R Z2750 u125 125),Z4046⟩,⟨(R u7 Z1122 7),(R u6 Z1915 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z4151 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1191,(R u7 Z1967 7),(R u128 Z3297 128)⟩,⟨Z564,Z1413,(R Z2297 u61 61),Z3564⟩,⟨(R u48 Z749 48),Z1550,Z2595,Z3858⟩,⟨Z993,Z1775,Z2823,Z4072⟩⟩,⟨⟨(R Z391 u25 25),(R u121 (R u89 Z1260 89) 121),(R u71 Z2004 71),Z3331⟩,⟨Z613,(R u89 Z1459 89),Z2335,Z3616⟩,⟨(R Z814 u25 25),Z1579,Z2656,Z3881⟩,⟨Z1043,Z1830,Z2847,(R (R Z4095 u50 50) u114 114)⟩⟩,⟨⟨Z454,(R (R Z1345 u25 25) u59 59),(R u57 (R u43 Z2078 43) 57),Z3386⟩,⟨(R u70 Z661 70),Z1494,(R Z2379 u112 112),Z3696⟩,⟨(R (R Z896 u66 66) u114 114),(R u128 Z1633 128),Z2704,Z4029⟩,⟨(R u70 Z1091 70),Z1880,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z4118⟩⟩,⟨⟨Z506,Z1388,(R (R Z2168 u105 105) u122 122),Z3443⟩,⟨(R u7 Z703 7),Z1526,(R (R Z2429 u107 107) u112 112),Z3760⟩,⟨Z939,Z1721,Z2761,Z4050⟩,⟨(R u7 Z1129 7),(R u6 Z1923 6),(R u128 Z3198 128),Z4157⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1150 71),(R u70 Z1940 70),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z528,Z1393,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3485⟩,⟨(R u71 Z720 71),Z1533,(R u48 Z2450 48),Z3789⟩,⟨Z952,(R (R Z1744 u66 66) u114 114),(R u120 Z2783 120),Z4057⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1200,(R u7 Z1977 7),(R u128 (R u120 Z3308 120) 128)⟩,⟨Z575,Z1419,Z2306,Z3575⟩,⟨Z771,Z1564,(R Z2618 u59 59),Z3863⟩,⟨Z1002,(R (R Z1798 u67 67) u107 107),(R u120 Z2835 120),Z4078⟩⟩,⟨⟨(R u89 (R u65 Z408 65) 89),(R (R Z1291 u25 25) u58 58),(R (R Z2034 u8 8) u56 56),Z3341⟩,⟨(R Z627 u69 69),(R u89 Z1471 89),(R u48 Z2343 48),Z3635⟩,⟨(R u89 (R u65 Z832 65) 89),Z1585,(R u120 Z2680 120),Z3886⟩,⟨(R Z1055 u69 69),Z1838,(R u128 (R u120 Z2890 120) 128),Z4101⟩⟩,⟨⟨Z466,Z1376,Z2124,Z3413⟩,⟨(R u70 Z674 70),Z1502,(R u48 (R u43 Z2387 43) 48),Z3718⟩,⟨Z916,(R u1 Z1659 1),(R Z2724 u61 61),Z4034⟩,⟨(R u70 Z1103 70),Z1890,(R (R (R Z3076 u44 44) u58 58) u59 59),Z4134⟩⟩⟩,⟨⟨⟨Z161,(R u71 Z1156 71),(R u70 Z1947 70),(R u128 Z3245 128)⟩,⟨(R Z550 u44 44),Z1402,Z2264,Z3512⟩,⟨(R u71 Z727 71),Z1538,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3823⟩,⟨Z978,Z1749,(R Z2804 u114 114),Z4063⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 (R u89 Z1246 89) 121),(R u71 Z1993 71),Z3319⟩,⟨Z579,Z1424,(R (R Z2325 u105 105) u125 125),Z3591⟩,⟨(R (R Z791 u72 72) u112 112),Z1570,(R (R Z2642 u113 113) u123 123),Z3873⟩,⟨(R Z1025 u5 5),Z1806,(R u120 Z2839 120),Z4085⟩⟩,⟨⟨Z431,(R u89 Z1296 89),(R u120 Z2049 120),Z3375⟩,⟨(R u6 Z642 6),Z1483,Z2360,Z3654⟩,⟨Z856,Z1590,(R u120 Z2690 120),Z4018⟩,⟨(R u6 Z1063 6),Z1847,(R u128 (R u120 Z2896 120) 128),Z4107⟩⟩,⟨⟨(R u43 Z481 43),Z1381,Z2154,Z3425⟩,⟨Z682,Z1511,(R u48 Z2392 48),Z3733⟩,⟨Z926,(R (R Z1687 u105 105) u113 113),Z2742,(R (R Z4041 u50 50) u114 114)⟩,⟨(R u7 Z1116 7),(R Z1901 u69 69),(R (R Z3102 u122 122) u123 123),(R (R Z4147 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1186 u8 8) u56 56),Z1952,(R u128 Z3291 128)⟩,⟨Z557,Z1410,(R (R Z2274 u107 107) u112 112),Z3546⟩,⟨Z735,Z1544,(R u57 Z2505 57),Z3835⟩,⟨Z985,(R u43 Z1763 43),Z2819,Z4068⟩⟩,⟨⟨(R u1 Z377 1),(R u121 (R u89 Z1255 89) 121),(R u71 Z2000 71),Z3325⟩,⟨(R Z602 u5 5),(R (R Z1451 u25 25) u61 61),Z2329,Z3613⟩,⟨(R u1 Z804 1),Z1575,(R (R Z2646 u113 113) u123 123),Z3878⟩,⟨Z1034,Z1826,Z2844,Z4090⟩⟩,⟨⟨(R Z447 u2 2),Z1322,(R u57 Z2072 57),Z3382⟩,⟨(R u6 Z650 6),Z1490,Z2365,Z3670⟩,⟨Z882,(R Z1610 u64 64),(R Z2697 u114 114),Z4023⟩,⟨(R u6 Z1077 6),Z1851,(R u128 (R u120 Z2903 120) 128),Z4114⟩⟩,⟨⟨(R Z495 u3 3),Z1385,(R Z2165 u105 105),Z3437⟩,⟨(R u7 Z694 7),Z1519,(R u43 Z2401 43),Z3756⟩,⟨Z933,(R (R Z1716 u2 2) u50 50),(R (R Z2751 u113 113) u125 125),Z4047⟩,⟨(R u7 Z1124 7),(R u6 Z1918 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z4152 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z1193 120),(R u7 Z1968 7),(R u128 (R u120 Z3299 120) 128)⟩,⟨Z566,Z1415,(R Z2299 u61 61),Z3566⟩,⟨(R u48 Z755 48),Z1552,Z2597,Z3859⟩,⟨Z998,Z1778,Z2824,Z4074⟩⟩,⟨⟨(R u65 Z396 65),(R u121 (R u89 Z1261 89) 121),Z2005,Z3333⟩,⟨Z616,(R u89 Z1460 89),Z2339,Z3618⟩,⟨(R u65 Z821 65),Z1581,Z2657,Z3882⟩,⟨Z1045,Z1832,Z2849,Z4096⟩⟩,⟨⟨Z457,(R (R Z1346 u25 25) u59 59),(R u57 (R u43 Z2080 43) 57),Z3388⟩,⟨(R u70 Z664 70),Z1496,(R Z2381 u112 112),Z3708⟩,⟨Z898,Z1634,Z2706,Z4030⟩,⟨(R u70 Z1093 70),Z1883,Z3052,Z4120⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1389,(R u43 Z2183 43),Z3445⟩,⟨(R u7 Z704 7),Z1528,(R (R Z2430 u107 107) u112 112),Z3762⟩,⟨Z942,Z1724,Z2762,Z4051⟩,⟨(R u7 Z1130 7),(R u6 Z1924 6),(R u128 Z3200 128),Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
