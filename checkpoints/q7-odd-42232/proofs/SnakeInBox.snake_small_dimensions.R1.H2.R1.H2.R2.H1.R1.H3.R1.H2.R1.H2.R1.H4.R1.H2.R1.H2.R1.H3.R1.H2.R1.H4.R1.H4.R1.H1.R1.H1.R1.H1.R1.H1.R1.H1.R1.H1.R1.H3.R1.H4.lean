import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (lf 8560081976655523119240) (lf 292766964886405152) (lf 123709890928797)) (node (node (lf 810733705035423890) (lf 123157382692916) (lf 810733705035423890) (lf 810733705035423890)) (lf 35737416605737) (lf 468418346611163144) (lf 128108608643239)) (node (node (lf 6241394717) (lf 1917034) (lf 6241394717) (lf 6241394717)) (lf 66524816023605) (lf 6375989319) (lf 1135037413930401964)) (node (lf 3422871587) (lf 68723570810909) (lf 6375923735) (lf 8523595838))) (node (node (node (lf 630813) (lf 3342667) (lf 630813) (lf 630813)) (lf 129205167055019) (lf 6644392003) (lf 69825364451407)) (node (node (lf 100065759912082) (lf 136351656640566) (lf 100065759912082) (lf 100065759912082)) (lf 3959873587) (lf 8560226109437932765320) (lf 57731273269289)) (node (lf 2214846491) (lf 101717107875993) (lf 53331750395977) (lf 16040911023)) (node (lf 99517413531813) (lf 7084401006900703232156) (lf 1117015867454554264) (lf 2040033))) (node (node (node (lf 3422724115) (lf 92369177608216) (lf 3422724115) (lf 3422724115)) (lf 11611234469) (lf 1459208065542299714) (lf 53332690051105)) (node (node (lf 101715094446217) (lf 119859653066816) (lf 101715094446217) (lf 101715094446217)) (lf 101167217803412) (lf 129207314800843) (lf 61030211084363)) (node (lf 14966579355) (lf 34638710399019) (lf 745555) (lf 1958065)) (node (lf 127004935774371) (lf 69823216705583) (lf 122610245001371) (lf 3195149))) (node (node (node (lf 46732801122323) (lf 100066832859176) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 6912860231) (lf 7181459491)) (node (node (lf 102814874558611) (lf 123159530176596) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168982) (lf 13758980293) (lf 1071986469458690250)) (node (lf 123705863954589) (lf 104466155389082) (lf 121510330785989) (lf 136904835801273)) (node (lf 3837174995301750325256) (lf 140200551866551) (lf 53332555767837) (lf 3211543)))) (node (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 12953575585) (lf 9298167940976408625308)) (node (node (lf 1677910035) (lf 136351522422836) (lf 1677910035) (lf 1677910035)) (lf 106114751783081) (lf 110514274869385) (lf 131407143526567)) (node (node (lf 10805813403) (lf 138553901154406) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 14027448519) (lf 61030076833839)) (node (lf 15235063971) (lf 106115557187741) (lf 6308806678) (lf 17114833145))) (node (node (node (lf 1679517) (lf 3195229) (lf 1679517) (lf 1679517)) (lf 1053944578930204834) (lf 14161584323) (lf 123710025195727)) (node (node (lf 18143619768341) (lf 109963645616186) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 1663051) (lf 15638257865)) (node (lf 2080595991) (lf 106115288703129) (lf 14027448525) (lf 131407411994831)) (node (lf 98967590600869) (lf 9298023808193998979228) (lf 52233044189259) (lf 1144052860462039232))) (node (node (node (lf 5570224147) (lf 105563317338136) (lf 5570224147) (lf 5570224147)) (lf 12685025453) (lf 117111747289283) (lf 53332622835744)) (node (node (lf 7969714099905612644488) (lf 128655746220096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638441930775) (lf 1053962173398221003) (lf 61030076801099)) (node (lf 8191210140627843104918) (lf 279256166205636650) (lf 6107586579) (lf 1908913)) (node (lf 100617059360931) (lf 96111964126363120197550110) (lf 999920078253801626) (lf 3326221))) (node (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 127007486189767) (lf 15772442819)) (node (node (lf 120407194820755) (lf 138552693194836) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 14832771277) (lf 1071985919098699946)) (node (lf 123705863938201) (lf 35738222026781) (lf 121510599237781) (lf 8389492828)) (node (lf 92919941079177) (lf 140200551833759) (lf 68725718556701) (lf 3195163)))) (node (node (node (node (lf 40134926082057) (lf 3178821) (lf 40134926082057) (lf 40134926082057)) (lf 96218878664867) (lf 12953460897) (lf 6510338127)) (node (node (lf 3691175955) (lf 105565330604086) (lf 3691175955) (lf 3691175955)) (lf 11879686313) (lf 119311039013061) (lf 1071984270166999206)) (node (node (lf 10805813397) (lf 139654620758136) (lf 10805813397) (lf 10805813397)) (lf 94298575369917379513745432) (lf 14966972619) (lf 69826438291503)) (node (lf 1017906985415508131) (lf 139100906021045) (lf 136903762026697) (lf 17114800353))) (node (node (node (lf 148439304618014) (lf 3195245) (lf 148439304618014) (lf 148439304618014)) (lf 4094009387) (lf 15235342531) (lf 140202699612367)) (node (node (lf 252219172996694036) (lf 1523770) (lf 252219172996694036) (lf 252219172996694036)) (lf 252230719546621972) (lf 12175328519692063703115) (lf 128108608430249)) (node (lf 6375596055) (lf 136901614280857) (lf 15101206733) (lf 140203773452495)) (node (lf 56628540153895) (lf 35738356244511) (lf 414381199000682522) (lf 3219847))) (node (node (node (lf 14161191059) (lf 123155503644696) (lf 14161191059) (lf 14161191059)) (lf 8707709976289488486564) (lf 116561655931074) (lf 15101321425)) (node (node (lf 7969822190145161560200) (lf 116561655005256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253966913945622) (lf 7315497035) (lf 495454789460115498)) (node (lf 53330676293663) (lf 105016045559979) (lf 14698569923) (lf 679987)) (node (lf 819750800968704162) (lf 140200686117051) (lf 53332555817045) (lf 3260687))) (node (node (node (lf 117108257235091) (lf 138549740404776) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 126457663258823) (lf 61029808365639)) (node (node (lf 981871590655615122) (lf 138553095848026) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558569) (lf 15906611405) (lf 1639370194860736556)) (node (lf 1008911880453079196) (lf 68723570860085) (lf 8117540287063797563540) (lf 16980484317)) (node (lf 101716168335497) (lf 9371810785588751483038) (lf 123709890977949) (lf 3277089)))) (node (node (node (node (lf 11275534473) (lf 3227975) (lf 11275534473) (lf 11275534473)) (lf 129204227498147) (lf 5033730115) (lf 69825498701855)) (node (node (lf 100615582834835) (lf 123157516910646) (lf 100615582834835) (lf 100615582834835)) (lf 3691421747) (lf 119310502109321) (lf 1071983720075411622)) (node (lf 14832345237) (lf 136901614297269) (lf 16040845519) (lf 16040943823)) (node (lf 1315075283132653602) (lf 106115557138589) (lf 136904298930329) (lf 2072825))) (node (node (node (lf 13825851550) (lf 3309935) (lf 13825851550) (lf 13825851550)) (lf 4094009381) (lf 1613893) (lf 1144037465621479582)) (node (node (lf 101715094462613) (lf 138550948364346) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447573) (lf 129206375243971) (lf 136904835670185)) (node (lf 12819112095) (lf 9150449853405433594024) (lf 696403) (lf 1958121)) (node (lf 10847144907794660253730) (lf 69823350956087) (lf 122610379350171) (lf 3326211))) (node (node (node (lf 945840594210685075) (lf 136349643374616) (lf 945840594210685075) (lf 945840594210685075)) (lf 4228259887) (lf 4899528771) (lf 7181492323)) (node (node (lf 10404368998033204142098) (lf 128656283091016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091735) (lf 6241755205) (lf 131407411962059)) (node (lf 10625612834976808796184) (lf 104466222637226) (lf 51132995510293) (lf 2039929)) (node (lf 1384489) (lf 140200686117039) (lf 68725718605901) (lf 3195157))) (node (node (node (lf 99516339658901) (lf 105565196386356) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 57729796874311) (lf 468430992672604198)) (node (node (lf 4093878299) (lf 128657893703776) (lf 4093878299) (lf 4093878299)) (lf 66524279136297) (lf 6376005711) (lf 139104127639757)) (node (lf 2617548835) (lf 68723839311925) (lf 990910679573102740) (lf 2089087)) (node (lf 128104447385737) (lf 35738356260897) (lf 139103053766861) (lf 3309863))))) (node (node (node (node (node (lf 548883) (lf 3309873) (lf 548883) (lf 548883)) (lf 8560118005452542083208) (lf 12953575613) (lf 139103053717709)) (node (node (lf 954848893111279762) (lf 1474612) (lf 954848893111279762) (lf 954848893111279762)) (lf 1369121227842879528) (lf 468418346611146760) (lf 131407277777063)) (node (node (lf 4093878293) (lf 2031736) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 7449731143) (lf 1957999)) (node (lf 6644129827) (lf 95507501207548606221221916) (lf 6308905030) (lf 17114718431))) (node (node (node (lf 630829) (lf 3178833) (lf 630829) (lf 630829)) (lf 129205167022243) (lf 3615931174303144902723) (lf 69825364451359)) (node (node (lf 100066162573463) (lf 138550679928886) (lf 100066162573463) (lf 100066162573463)) (lf 3691405347) (lf 8560262138234951729288) (lf 66527500509225)) (node (lf 2214846487) (lf 136901614297257) (lf 1513254010252525640) (lf 17114718415)) (node (lf 94569275629730) (lf 9298023808194401697964) (lf 1117012018828214424) (lf 2040001))) (node (node (node (lf 5570207763) (lf 98966247473176) (lf 5570207763) (lf 5570207763)) (lf 12684992683) (lf 1459212463857246274) (lf 53332555735073)) (node (node (lf 119307280490633) (lf 123158187999296) (lf 119307280490633) (lf 119307280490633)) (lf 103366241058964) (lf 129207314768067) (lf 61030211084331)) (node (lf 12819095703) (lf 33539064487963) (lf 680003) (lf 1941737)) (node (lf 100617059377319) (lf 69823216705567) (lf 120410684874907) (lf 3244301))) (node (node (node (lf 29139004497941) (lf 102265856147496) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 12027736546106405347394) (lf 15772475619)) (node (node (lf 120407060603027) (lf 1736788) (lf 120407060603027) (lf 120407060603027)) (lf 101167352037526) (lf 14832738507) (lf 1071986469458690218)) (node (lf 106113677910169) (lf 1548349) (lf 121510330785941) (lf 136904768684216)) (node (lf 3837174995301750308872) (lf 140200551866543) (lf 68725987057741) (lf 3227927)))) (node (node (node (node (lf 1597603) (lf 3277119) (lf 1597603) (lf 1597603)) (lf 58827831894059) (lf 12953559225) (lf 1826911)) (node (node (lf 30238650343447) (lf 138550545711156) (lf 30238650343447) (lf 30238650343447)) (lf 11879702697) (lf 119311039013063) (lf 127008828350631)) (node (node (lf 10537361557) (lf 139653412798566) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 14966989007) (lf 69826438324303)) (node (lf 11476983971) (lf 139101174472891) (lf 123709622493385) (lf 2089213))) (node (node (node (lf 1679533) (lf 3277149) (lf 1679533) (lf 1679533)) (lf 1417261) (lf 15235326147) (lf 140202833862875)) (node (node (lf 13745439023113) (lf 116560715481146) (lf 13745439023113) (lf 13745439023113)) (lf 33538661834773) (lf 58829979639883) (lf 15638257833)) (node (lf 4228112411) (lf 136902151184565) (lf 123709085573321) (lf 131407411994799)) (node (lf 1368103) (lf 1564735) (lf 51133398278171) (lf 3162371))) (node (node (node (lf 3025491222364862709779) (lf 109961363914776) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12684992677) (lf 117111747322053) (lf 53332488618016)) (node (node (lf 7969822190145161576596) (lf 136352327729216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307680279) (lf 1679437) (lf 495455339820105802)) (node (lf 1318945) (lf 279256166205636634) (lf 14698586323) (lf 1071986469257216176)) (node (lf 127005338427555) (lf 106115691405495) (lf 990912328639266970) (lf 3162383))) (node (node (node (lf 10182836931263069331474) (lf 119858042454056) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12819243183) (lf 127007486173379) (lf 15772442787)) (node (node (lf 120409073901723) (lf 139652204838996) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558581) (lf 15906513101) (lf 1941613)) (node (lf 123708011454617) (lf 68723839311931) (lf 119311307415701) (lf 8389492796)) (node (lf 128104447402149) (lf 7084410014100092207262) (lf 105180088500219139439820828) (lf 3277083)))) (node (node (node (node (lf 145138219417609) (lf 3195205) (lf 145138219417609) (lf 145138219417609)) (lf 102816082665643) (lf 7121298999747529801888) (lf 8523620447)) (node (node (lf 3691241495) (lf 109963377180726) (lf 3691241495) (lf 3691241495)) (lf 12953460909) (lf 128107132035269) (lf 8781695141208057757862)) (node (node (lf 12684894365) (lf 139654889193596) (lf 12684894365) (lf 12684894365)) (lf 106115288719541) (lf 16040714443) (lf 13503516619794991923246)) (node (lf 1351717) (lf 139100906021037) (lf 119311307448473) (lf 2089185))) (node (node (node (lf 1433759) (lf 3309933) (lf 1433759) (lf 1433759)) (lf 7315234859) (lf 14161633475) (lf 140202699612319)) (node (node (lf 252215324504653832) (lf 126456320278586) (lf 252215324504653832) (lf 252215324504653832)) (lf 270245118056103956) (lf 120410416455883) (lf 16712016073)) (node (lf 6375858207) (lf 106115288604825) (lf 15101206729) (lf 140203773452463)) (node (lf 56628540137507) (lf 69823350956091) (lf 423388398255423514) (lf 3227907))) (node (node (node (lf 10403111059) (lf 1245208) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 116561924366530) (lf 15101304993)) (node (node (lf 1269787) (lf 123158724870216) (lf 1269787) (lf 1269787)) (lf 252231819058266134) (lf 5436448837) (lf 130307900334283)) (node (lf 35736342732825) (lf 105016045559963) (lf 14698569875) (lf 6577340466)) (node (lf 1035923583082487970) (lf 106115691372719) (lf 68725987057755) (lf 3293455))) (node (node (node (lf 99516339626131) (lf 139649252048936) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 126457663250626) (lf 56631493189671)) (node (node (lf 981886983818403986) (lf 139652607492186) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558553) (lf 8707854109071898132676) (lf 16980484331)) (node (lf 1008911880453079192) (lf 68723570860077) (lf 990910679573217428) (lf 16980484285)) (node (lf 128105521160359) (lf 9371810785588483047582) (lf 121510733455565) (lf 3293473)))) (node (node (node (node (lf 13423018121) (lf 3342663) (lf 13423018121) (lf 13423018121)) (lf 129205167038635) (lf 5570601027) (lf 6376087631)) (node (node (lf 100615985504407) (lf 1490998) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 128106595131529) (lf 1908841)) (node (lf 14832607389) (lf 106115288719529) (lf 8781650092566125297862) (lf 16040943791)) (node (lf 95119098552483) (lf 139101174472885) (lf 136903761928345) (lf 16980582625))) (node (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 46734143692867) (lf 1144037465621381278)) (node (node (lf 119307280507029) (lf 139650460008506) (lf 119307280507029) (lf 119307280507029)) (lf 103915996881045) (lf 129207314784459) (lf 1117020816129196200)) (node (lf 14966595743) (lf 9150449853405433495704) (lf 6107603027) (lf 16040927441)) (node (lf 10847144912193109418018) (lf 69823350956079) (lf 121510733439179) (lf 3350935))) (node (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 5302198343) (lf 6913024067)) (node (node (lf 10404369013426501156891) (lf 138551887888456) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101717107859607) (lf 7315497029) (lf 131407411962027)) (node (lf 10625756950164884652056) (lf 104466222637210) (lf 50583239802948) (lf 16712016089)) (node (lf 26940786647049) (lf 140200686117023) (lf 68725718605853) (lf 3227925))) (node (node (node (lf 117108525703317) (lf 109963242962996) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 44535120453641) (lf 495453140528185382)) (node (node (lf 6241361947) (lf 138553498501216) (lf 6241361947) (lf 6241361947)) (lf 66524279136281) (lf 7449747535) (lf 139104127639725)) (node (lf 2885984291) (lf 68723839311917) (lf 6376022087) (lf 69826438225983)) (node (lf 128105521225897) (lf 292768064666533936) (lf 139103053766813) (lf 3162411))))) (node (node (node (node (node (lf 141841429446674) (lf 3178809) (lf 141841429446674) (lf 141841429446674)) (lf 8560118009301034123400) (lf 12953575609) (lf 139103053717661)) (node (node (lf 954862087519248530) (lf 126455917625396) (lf 954862087519248530) (lf 954862087519248530)) (lf 1369129474381430828) (lf 119310502125765) (lf 128108608413863)) (node (node (lf 6241361941) (lf 2064508) (lf 6241361941) (lf 6241361941)) (lf 66524279119913) (lf 7449862223) (lf 69826438324327)) (node (lf 11208532131) (lf 106115557187765) (lf 6308904982) (lf 17114587327))) (node (node (node (lf 147339658756124) (lf 3211601) (lf 147339658756124) (lf 147339658756124)) (lf 837765199746654370) (lf 13356277955) (lf 8523604047)) (node (node (lf 100066162565266) (lf 139650191573046) (lf 100066162565266) (lf 100066162565266)) (lf 3691405331) (lf 8560262142083443769480) (lf 1621353597059530792)) (node (lf 4228128799) (lf 136901614297241) (lf 1513262256791076940) (lf 17114718383)) (node (lf 98967322140834) (lf 9298023808194401697948) (lf 1117015867454455960) (lf 16711950529))) (node (node (node (lf 1812127763) (lf 100065759117336) (lf 1812127763) (lf 1812127763)) (lf 15906218155) (lf 112713432342723) (lf 53332622934096)) (node (node (lf 119309428007061) (lf 1572928) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163456660) (lf 981897982156300482) (lf 59930565173323)) (node (lf 14966579351) (lf 34638576115739) (lf 679955) (lf 1941681)) (node (lf 127005338443943) (lf 69823216672815) (lf 999920078253867210) (lf 3260685))) (node (node (node (lf 46731190542357) (lf 105564391079976) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 113812943986883) (lf 15504007363)) (node (node (lf 120409073885339) (lf 126458065109076) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552431766) (lf 15906480331) (lf 1071986469458493610)) (node (lf 123705863954585) (lf 35738222026805) (lf 117112149942421) (lf 2072701)) (node (lf 97318121824421) (lf 140200551866527) (lf 68725987057693) (lf 3277079)))) (node (node (node (node (lf 13020446866) (lf 3309887) (lf 13020446866) (lf 13020446866)) (lf 10994520702001000833058) (lf 12953559217) (lf 6510338139)) (node (node (lf 2080579607) (lf 139650057355316) (lf 2080579607) (lf 2080579607)) (lf 12953460911) (lf 114912455614601) (lf 131407143297191)) (node (node (lf 12684861595) (lf 138554169589866) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 16040730831) (lf 69826438324271)) (node (lf 15235080355) (lf 103916399665325) (lf 136904298930389) (lf 17114833121))) (node (node (node (lf 13691617436) (lf 3318163) (lf 13691617436) (lf 13691617436)) (lf 3288703019) (lf 13624729795) (lf 123710025195679)) (node (node (lf 31337759301641) (lf 119859250413626) (lf 31337759301641) (lf 31337759301641)) (lf 270246767524986916) (lf 12175256455500821782594) (lf 136904835915977)) (node (lf 6375596059) (lf 101716973658265) (lf 14027448521) (lf 140203773485263)) (node (lf 56627600613411) (lf 35738356244535) (lf 423388948615282762) (lf 3187075))) (node (node (node (lf 10134659219) (lf 116558433779736) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 954875284611965122) (lf 15101321437)) (node (node (lf 7969822186296669536392) (lf 138551351017536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 30239992635415) (lf 5167996997) (lf 495455339820105770)) (node (lf 35736342749209) (lf 270248416591036442) (lf 14295916739) (lf 811091)) (node (lf 127005875298467) (lf 106115691405487) (lf 999919527894007962) (lf 3211535))) (node (node (node (lf 10182981046451145187346) (lf 123156577386536) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040468655) (lf 113263121064130) (lf 1053968771877191842)) (node (node (lf 120409073868947) (lf 123159932829786) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813337) (lf 14832738501) (lf 68726792478797)) (node (lf 864779649745649816) (lf 33539064504365) (lf 121510330671253) (lf 8389361724)) (node (lf 101716705222823) (lf 9371810785588751548590) (lf 123709890978005) (lf 3178785)))) (node (node (node (node (lf 145140366901257) (lf 3227973) (lf 145140366901257) (lf 145140366901257)) (lf 129204361732267) (lf 1597507) (lf 6510338079)) (node (node (lf 10256632915856673923090) (lf 116560447045686) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12953460905) (lf 114912455598217) (lf 1044962122311188646)) (node (lf 14832378013) (lf 101717107974313) (lf 14966972615) (lf 16040943847)) (node (lf 29139809902627) (lf 139100906021021) (lf 136903762026649) (lf 2089153))) (node (node (node (lf 1695903) (lf 3342701) (lf 1695903) (lf 1695903)) (lf 4094042157) (lf 15235375299) (lf 1144037465621479630)) (node (node (lf 252219172996677640) (lf 128655343566906) (lf 252219172996677640) (lf 252219172996677640)) (lf 270246767524872212) (lf 129206509478091) (lf 16712016041)) (node (lf 10805829787) (lf 136902151184553) (lf 1008921229322191048) (lf 9372022478413690945710)) (node (lf 56628540203047) (lf 35738356211759) (lf 122610379350227) (lf 3260675))) (node (node (node (lf 14161207443) (lf 126454038577176) (lf 14161207443) (lf 14161207443)) (lf 3288719403) (lf 116561924391109) (lf 8302034753247350751392)) (node (node (lf 50031738707987) (lf 1638472) (lf 50031738707987) (lf 50031738707987)) (lf 279253966913847318) (lf 6241787981) (lf 130307900334251)) (node (lf 53330676293661) (lf 103916399583387) (lf 1744981) (lf 1859795)) (node (lf 1035927981128999074) (lf 106115691372703) (lf 68725718605909) (lf 3326223))) (node (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 1646665) (lf 495453140528414790)) (node (node (lf 2214830107) (lf 1835104) (lf 2214830107) (lf 2214830107)) (lf 66524816023607) (lf 1695823) (lf 15906726093)) (node (lf 1008911880453062808) (lf 68723570860061) (lf 972894631594852500) (lf 16980353213)) (node (lf 128104984289445) (lf 9371806279240076607646) (lf 139103053766869) (lf 3227941)))) (node (node (node (node (lf 13423149193) (lf 3162443) (lf 13423149193) (lf 13423149193)) (lf 102816082649251) (lf 6644342851) (lf 8523604059)) (node (node (lf 100615985488019) (lf 126456051843126) (lf 100615985488019) (lf 100615985488019)) (lf 3557187619) (lf 8560262142083443769540) (lf 66527500755017)) (node (lf 8117414157133615939732) (lf 106115288719513) (lf 1712209) (lf 17114718439)) (node (lf 99517145063587) (lf 139100905971885) (lf 1117015867454554312) (lf 2072801))) (node (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 46734412128323) (lf 1144036915530023070)) (node (node (lf 119307817394327) (lf 109964048269376) (lf 119307817394327) (lf 119307817394327)) (lf 103366442524836) (lf 120410416439491) (lf 1925227)) (node (lf 10671579287) (lf 9150449853405299277976) (lf 5704933443) (lf 16040927409)) (node (lf 96218610196643) (lf 69823350956063) (lf 121510733373595) (lf 3178761))) (node (node (node (lf 29138736029715) (lf 139648178307096) (lf 29138736029715) (lf 29138736029715)) (lf 3154468903) (lf 6912811079) (lf 6913024035)) (node (node (lf 102815008792731) (lf 139651399532616) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 7315628109) (lf 131407411765419)) (node (lf 10625756967207516225564) (lf 855787295844155546) (lf 50583239802900) (lf 16712016057)) (node (lf 3837174995301750325284) (lf 105015911309487) (lf 53332555767885) (lf 3277077))) (node (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 468418346611163204) (lf 495452590436827174)) (node (node (lf 2214830101) (lf 139653010145376) (lf 2214830101) (lf 2214830101)) (lf 35737953542185) (lf 6375989323) (lf 16980484301)) (node (lf 6644080675) (lf 68723839311901) (lf 6376022039) (lf 8523726942)) (node (lf 6789194545579406164104) (lf 292768064666533920) (lf 123709890928845) (lf 3260715))))) (node (node (node (node (node (lf 1335443) (lf 3309881) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 12953575601) (lf 9298167940976811278492)) (node (node (lf 1237015) (lf 128654940913716) (lf 1237015) (lf 1237015)) (lf 11879702701) (lf 128106595147973) (lf 131407143526599)) (node (node (lf 6241624093) (lf 2080894) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 14027448523) (lf 61030076833871)) (node (lf 11476967587) (lf 106115557187757) (lf 5503500310) (lf 140203706269886))) (node (node (node (lf 1417373) (lf 3342673) (lf 1417373) (lf 1417373)) (lf 1053937981860438178) (lf 13624713411) (lf 8523603999)) (node (node (lf 1253401) (lf 105565599039546) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 8560262142083443753096) (lf 16712016103)) (node (lf 6375612447) (lf 106115288703145) (lf 114912858317001) (lf 140203773485287)) (node (lf 98967590576290) (lf 9298023808194401632412) (lf 1794139) (lf 1843393))) (node (node (node (lf 3422740499) (lf 102264782405656) (lf 3422740499) (lf 3422740499)) (lf 11879686309) (lf 117111478853827) (lf 53332622934048)) (node (node (lf 6789122479188201341064) (lf 126456722931776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 1053955576194228418) (lf 59930565173291)) (node (lf 14966841503) (lf 2287666513556575436826) (lf 6107586627) (lf 1908945)) (node (lf 127005875314855) (lf 69823216672799) (lf 999920078253867162) (lf 3293453))) (node (node (node (lf 46732801155093) (lf 109962437656616) (lf 46732801155093) (lf 46732801155093)) (lf 11879702699) (lf 127007083520195) (lf 15504007331)) (node (node (lf 102815008776339) (lf 128657088397396) (lf 102815008776339) (lf 102815008776339)) (lf 104465886920854) (lf 14027432133) (lf 1062978719843958954)) (node (lf 106113677893785) (lf 35738222026797) (lf 121510599237829) (lf 68726792364093)) (node (lf 101716168335525) (lf 140200551833775) (lf 68725718556749) (lf 3162395)))) (node (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 12953526449) (lf 69825498701915)) (node (node (lf 3691192343) (lf 102266795671606) (lf 3691192343) (lf 3691192343)) (lf 106114751766697) (lf 128107668906183) (lf 1071984270166999238)) (node (node (lf 14832345243) (lf 138555109113976) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 13893198023) (lf 69826438291535)) (node (lf 15235113123) (lf 103916399665309) (lf 123709622493337) (lf 2089209))) (node (node (node (lf 647199) (lf 3342697) (lf 647199) (lf 647199)) (lf 3020251173) (lf 14161600707) (lf 140202833862815)) (node (node (lf 18143619751945) (lf 123157785346106) (lf 18143619751945) (lf 18143619751945)) (lf 270246767524986900) (lf 12175328513094859710530) (lf 136904835915945)) (node (lf 4228112407) (lf 136901614280873) (lf 14027432137) (lf 140203773485231)) (node (lf 56628003282983) (lf 35738356244527) (lf 423388948615282714) (lf 3195139))) (node (node (node (lf 10403094675) (lf 119856968712216) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 112163609419970) (lf 15101321433)) (node (node (lf 7969822190145161576584) (lf 139650862661696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253966913945638) (lf 6241755211) (lf 495455339819909162)) (node (lf 53328528793625) (lf 279255615845777434) (lf 14295916691) (lf 811059)) (node (lf 127005875364007) (lf 106115691405471) (lf 1810525) (lf 3244303))) (node (node (node (lf 99516071190675) (lf 1376296) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 126457260597442) (lf 1892455)) (node (node (lf 837756402579759250) (lf 1785946) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136309) (lf 15906480325) (lf 68726792478765)) (node (lf 1008894837821505688) (lf 33539064504349) (lf 990910679573217476) (lf 68726725247036)) (node (lf 97318121824393) (lf 9371810785588751548574) (lf 123709890977997) (lf 3211553)))) (node (node (node (node (lf 110512261243017) (lf 3342661) (lf 110512261243017) (lf 110512261243017)) (lf 102815948431523) (lf 4765294659) (lf 69825498701903)) (node (node (lf 87421443301523) (lf 119858981978166) (lf 87421443301523) (lf 87421443301523)) (lf 864788446912544936) (lf 128107668906181) (lf 1071984270166769830)) (node (lf 12684861589) (lf 101717107974297) (lf 16040714439) (lf 17114718443)) (node (lf 29140078370853) (lf 106115557138605) (lf 123709622395033) (lf 17114603713))) (node (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (lf 7315267629) (lf 8338874188302428700867) (lf 1008928926708908190)) (node (node (lf 88520954929301) (lf 136351925076026) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447589) (lf 120410282221763) (lf 15638012073)) (node (lf 10805829783) (lf 136901614182553) (lf 1728595) (lf 1958125)) (node (lf 10846928735012546469922) (lf 35738356211743) (lf 122610379350219) (lf 3293443))) (node (node (node (lf 14161240211) (lf 128653061865496) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 1630279) (lf 1859683)) (node (node (lf 10404224882845128286226) (lf 126457259802696) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091751) (lf 7315529805) (lf 130307900137643)) (node (lf 53330676293657) (lf 105015911211163) (lf 51132995624981) (lf 1851602)) (node (lf 1035927981531652258) (lf 140200686117047) (lf 51133398294557) (lf 3178773))) (node (node (node (lf 117110136283283) (lf 102266661453876) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 44535120453701) (lf 495453140528414758)) (node (node (lf 1946378261) (lf 126458870415456) (lf 1946378261) (lf 1946378261)) (lf 31339772715033) (lf 5436465223) (lf 15906726061)) (node (lf 1335331) (lf 35738221977645) (lf 990909030104334484) (lf 139104060407996)) (node (lf 128105521160357) (lf 1581121) (lf 121510733455517) (lf 3227943)))) (node (node (node (node (lf 368669) (lf 3195211) (lf 368669) (lf 368669)) (lf 129204361715875) (lf 5033746499) (lf 6376087583)) (node (node (lf 86871620378770) (lf 128655075131446) (lf 86871620378770) (lf 86871620378770)) (lf 3557187603) (lf 7969930299079227113608) (lf 66527500754985)) (node (lf 1302559) (lf 136902151184567) (lf 53331750412361) (lf 16040911055)) (node (lf 99517413499043) (lf 139100905971869) (lf 1008925627771322520) (lf 2072769))) (node (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (lf 11879686315) (lf 46734412161093) (lf 1843297)) (node (node (lf 119307817394325) (lf 116561118134336) (lf 119307817394325) (lf 119307817394325)) (lf 103366442524820) (lf 129206509461699) (lf 61030211084387)) (node (lf 12819095707) (lf 1531963) (lf 5704933395) (lf 1958097)) (node (lf 100616656707747) (lf 69823216705591) (lf 122610245066907) (lf 3178765))) (node (node (node (lf 46730922074131) (lf 98967321215016) (lf 46730922074131) (lf 46730922074131)) (lf 4228243499) (lf 6912794691) (lf 7181459523)) (node (node (lf 120407194837147) (lf 119860995244116) (lf 120407194837147) (lf 120407194837147)) (lf 104465954168998) (lf 14027432139) (lf 129207851638955)) (node (lf 88521357631641) (lf 103366643761306) (lf 46734747664404) (lf 16711884985)) (node (lf 3837174991453258285064) (lf 105015911309471) (lf 68725987057749) (lf 3162391))) (node (node (node (lf 117110136348821) (lf 119858847760436) (lf 117110136348821) (lf 117110136348821)) (lf 35737416622121) (lf 468414498119122952) (lf 128108608643271)) (node (node (lf 4093911069) (lf 1884262) (lf 4093911069) (lf 4093911069)) (lf 35737953542169) (lf 7449731147) (lf 16980484269)) (node (lf 2886000675) (lf 68723570810925) (lf 5570617367) (lf 8523726910)) (node (lf 8560118009301034123428) (lf 292768064398032928) (lf 139103322218709) (lf 3309867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21e248ac10b0059 0x21d248bc2ef05ea 0x246648b88910602 0x15d248dc3011121) (w 0x674160491d80fa 0xc84067491f801a 0x10ac21386e09243 0x24963e680309247)) (q (w 0xc43d7883f0f99 0x6cc0da8927800a 0x24ae25e84369253 0x1dfa496c3790ed5) (w 0xe141ad492f877e 0x130431885c49263 0x1bec37c802c9267 0x24de41e87aa926b))) (q (q (w 0x943d5883d0f7d 0x32034c069000a 0x24ee33489398cd6 0x24f633484c30dcd) (w 0x1f023d5c7ab0009 0x1f343d8c0250f62 0x1f0441f87ee927f 0xe23f7c02502b6)) (q (w 0xb24a0c72f0e5a 0x139401649438976 0x251637186e9049e 0xe544a3c3930059) (w 0x252e2fc802c9293 0x25362a985510019 0x198c3ab494f8b96 0x254e318803892a3)))) (q (q (q (w 0x204422049558c66 0x255e01887cb0f5a 0xd6a4acc08f05a1 0x3b42e3495b879e) (w 0xd6c0a385c692bb 0x258608d835a92bf 0x15724b1c1750291 0x25342e6496580b6)) (q (w 0x24c048892892cf 0x25ae1f1803892d3 0x3ac01c496d87ca 0x25c6111800c92df) (w 0xe24b9c2130071 0x1c54374497584f2 0x25e638f803892ef 0x25d24bdc2230dd1))) (q (q (w 0xe5c01649758a2e 0xa6c1b882ac92fb 0x1fac41b87fc92ff 0x260618c82e28ffb) (w 0x150430d84610b05 0x206641d88189307 0x11842c185050ce9 0x1fde41d87f6930b)) (q (w 0x1d8a4c3c5d30ed9 0x1c9401c4989865e 0x152c2f685c69317 0x263e18982e0931b) (w 0x24c24c8c60f0f01 0x11242b7499387a2 0x265e1b5876c932b 0x157a4ccc31905c1))))) (q (q (q (q (w 0xe441ad499b8a72 0x160c281877c933b 0x1fa641f87e8933f 0x26863c085050efd) (w 0x1f9a4d1c14707e5 0x112c2b747e7907a 0x269e382867c934b 0x1df24d4c6ff0059)) (q (w 0x185c32489ab89f6 0x26be13a8038935b 0xd6a4d8c6130f01 0x71c34849b387c2) (w 0x26de1e582e0936b 0x1df24d4c6fd1351 0x3b41b049b98e1e 0x150430685ae9377))) (q (q (w 0x26fe1b8834a937b 0x1eee01887bb0fa9 0x1f5619382950825 0x26aa4e0c3850579) (w 0x117433a44f989f2 0x1f4441b880a9357 0x1e02405c0310792 0x271630989c38772)) (q (w 0x1dfa4e3c1ab05c5 0xefc4d849c98772 0x273630686469397 0x1a424e7c1ab0d31) (w 0x1c844bc49d18d52 0x274e234868e92f3 0x33a4eac39b057d 0x252a0b5c33302d6)))) (q (q (q (w 0x4405a494b8bf6 0x2766276845293af 0x1a3c34a872103a1 0x1136276844c93b7) (w 0x1a424eec31b05bd 0x8124efc7210396 0x26a24f0c31b038e 0x152c2e349e38c0a)) (q (w 0xe9401383a293cb 0x109c27084528747 0x207641e881c874b 0x1c4c3e9882d1071) (w 0x19c15747138062 0x279e1bc876c9073 0x1eaa4f4c45d0b05 0x19c2ae47ab8f5a))) (q (q (w 0x924f5c5390f5b 0xd9415649ed8f7e 0x27c618089ef8536 0x27224f9c0671335) (w 0x24fc01849f58e0a 0x1ebe41f87ae927f 0x18e0a980630161 0xb420a9c3b9059d)) (q (w 0x1eaa4fbc08f075a 0x1c1433b49f98a86 0x27f615082d093f7 0x19d24ffc6130ef9) (w 0x19b43ab4a018e0a 0x281626385cc9407 0x1a62503c1cd0d29 0x20743df4a09839a)))))) (q (q (q (q (q (w 0x19223dfc025095a 0x14e42ae481d829e 0x283630686449417 0x1612507c5390ab5) (w 0xd8c3b64a11811e 0x28560ab86469427 0x285e00380090cd9 0x19da50cc6630dc1)) (q (w 0x1b6c1b04a1b8362 0x287e50b8756943b 0x288619c807d0675 0xb0a1fcc3f90c8d) (w 0x196433a4a2380ee 0x1449b87ec944b 0x289e1b8876c926f 0x2812514c5411421))) (q (q (w 0x161a502c00901da 0x1f3c0184a2b88ba 0x28b61d9877e8f9f 0x1a42517c7030efd) (w 0xccc2094a318382 0x28d636f83609467 0x173251bc077057d 0x16ec3ab4a398dbe)) (q (w 0x34402680a48b77 0xa6c1564a3b819e 0x1f4441b87e4947b 0x131a51fc031012a) (w 0x20f43e54a41884e 0x172421984c68f97 0xa6444744338b8e 0xf9c01c4a438536)))) (q (q (q (w 0x291e12483a0948b 0x1912524c9af0d2d 0xeb4167447788ee 0x293617882a11497) (w 0x293e45a836b1191 0x29461ea809b05c1 0xb0415e81170105 0x29560a383f094a7)) (q (w 0x295e014802b0741 0x102e205840305bd 0x184432484f70b05 0x17443078a1494b3) (w 0x1814301802c94b7 0x142428b874a94bb 0x444694a5f88da 0x2cc058815710da))) (q (q (w 0x281e3338a0694c3 0xf1c531c6270f01 0x1db407f864694cb 0x11742c44a678bca) (w 0xfbc01983ec94d3 0xfbe0e682e687db 0x1dfc535c3b31121 0x71c16f4a6d925e)) (q (w 0x29c602b8a1e94df 0xd841ac810d1289 0x29d62a088de94e7 0x5ba53bc1450071) (w 0x69a53cc1350212 0x146401c4a7b830a 0x29fe111835894fb 0xd62540c7050ef9))))) (q (q (q (q (w 0x23c4264a838482 0x2a1e2e98768950b 0x31a544c18b06b1 0x61c0d34a8b802e) (w 0x162422b8692951b 0x13c0858084951f 0x1c0c3bd8a8e9523 0x204e41f8812951f)) (q (w 0x2052549c22106b1 0x1ebc00248159076 0x2a560e081a68f5f 0x3254bc5d311bd) (w 0xd6c11180e781ce 0x2a6e2a085829533 0x20b43e34a9d8c3a 0x39c1ad47c7804a))) (q (q (w 0x2a86216846c953f 0x1e02551c105055d 0x2a9e1e38aa58c32 0x2aa61328263059d) (w 0xe041bf85e30049 0x1db2555c76b0ed2 0x2abe2f28aad8702 0x120424184170885)) (q (w 0x120e11d82ac8887 0x89a512c45d1449 0x12d43704ab1848a 0x1f2e3e580309567) (w 0xd6255ac1050ed9 0x1bdc0164ab78436 0x1c6401c4ab98dea 0xd6a55ec71b1577)))) (q (q (q (w 0x1bb40124abf8282 0x20fc3e08aab0dde 0x2abc38580310f9a 0x1f3600b80d08f83) (w 0x146a555c2ed12b1 0x5c2524ac18982 0x2b1626086e09587 0x81c102824d14f5)) (q (w 0x2b260c281d6958f 0x33a565c4c10dcd 0xac1d44acd802e 0x2b4608d8609159f) (w 0x2b4e0ab82ff07f9 0x2702520c4e11481 0x9045464ad58656 0x25de3318976951b))) (q (q (w 0x29424efc66713bd 0x19644d34ad7863a 0x18e17f8062934f 0x25ea502c5531409) (w 0x1ecc002497b8cd6 0x1ed63da80048f67 0x123dbc7b70009 0x1f1401240058f72)) (q (w 0x1f0e3e180248f73 0xc2012c7c90049 0x1f4c01847c58fa2 0x1f2641e87de8063) (w 0x1f623e8c83d0ff5 0x20fc40f47d3907e 0x1f7e41f88288fb3 0x1f6a3fdc83f1061))))))) (q (q (q (q (q (q (w 0x20ec3f147db9076 0x1fd641d87f48fc7 0x1ed23d9c83b0f65 0x20dc3dc47b5906e) (w 0x1f1641b87c48f73 0x1eda3f9c82d0fe5 0x20b401847b7905a 0x1640780048063)) (q (w 0x1002012c80f0049 0x1ba2407c1570612 0x10da40fc6e1048a 0x1ab43b148298986) (w 0x68a418c591105b 0x20de16082bf0496 0x207c016483b80ee 0xb4a41ec5b70bee))) (q (q (w 0x1d4c33c857f8afe 0xa4077483f8362 0x20ee003883a95b3 0x1d5a41ec5f31079) (w 0x4642b74adb8a9e 0x181c2b74add8aea 0x174c4774adf95ba 0x2112571c8f515c3)) (q (w 0x2102178c30905e2 0xbc6178886105e6 0x292572c6650d1d 0x51404f4ae7828a) (w 0x1534334875695d3 0x1ce43a186e095d7 0x18e401a863495db 0x18e633587568c6b)))) (q (q (q (w 0x1e02577c0330c75 0x270c4474af1877e 0x19940064af3914e 0x5040774af58cce) (w 0x1e045788a6a95ef 0xecc1df889094d7 0x29ae5358af295f3 0x11ca4fdc65913f5)) (q (w 0x5140514af38a2a 0x2bf6354868e95f7 0x1444374881f0449 0x2ae43704aff806e) (w 0x88c55c86e29603 0x2c160e586989607 0x2c1e47e85d311e5 0x2c26187801103c5))) (q (q (w 0x2c2e17d82f91081 0x2c2c430830f1089 0x2c2e047858890c3 0x2c3603f8399057d) (w 0x2c3e24884970e95 0x1292539c22314e5 0x1b92588c50b0a2a 0xa841674b13842a)) (q (w 0x23f430688f2962b 0x184c30e88ec962f 0xecc4624b17962e 0x219418288789633) (w 0xc2c180885e9637 0x15042c2485f9636 0x24943ec84ae9637 0x21bc1828882963b))))) (q (q (q (q (w 0x2c863f48924963f 0x2c8e477860d11e9 0x1fc243fc60d10fd 0x1f3a592c1590f72) (w 0x3d406b47e38fc6 0x35a07ac123008a 0x1440b4b219642 0x1f6c3e140058882)) (q (w 0xf0c1e0893e8fb7 0x2ca628b846c964f 0x24fa595c3bf05a1 0x6c44fd4b2d8a3e) (w 0x7840bc81ba965f 0x65c15641bb83c6 0x19121b6c36d1663 0x6b44934b338a42))) (q (q (w 0x1e7c4624b35835e 0x2ce635188d4966f 0x1eca59dc3b30f01 0x14fc3d545498a92) (w 0xa6c1b64b3d8a7a 0x17743d8436d860a 0x1c543474b3f8bc2 0x2d0e2888a409683)) (q (w 0x2d1636684d10da1 0xff25a3c7f50331 0x2d2e1b28b4982a2 0x1b8a5a6c5390b09) (w 0x83a5a7c66b0432 0x19123fec0d90ffa 0x10f42ad4b5189f2 0x1842ae443d8a7a)))) (q (q (q (w 0x10f43d98b538a7e 0x1f3c49289ed167e 0x10743a94b558f96 0x96c13181dc96af) (w 0x233c1d688a496b3 0x2b4e1b28ad296b7 0x8925aec3d30071 0x2cfc21e4b5f8316)) (q (w 0x24943e787b313da 0x14fc3d74b618f96 0x1c1447c453d8a7a 0x2d963098b4c96c7) (w 0x2d9e4f6843d0f5d 0x15725b4c06500be 0x249459f8b690a7a 0x2d9c4924b3f8f96))) (q (q (w 0x185c5a84b678f96 0x2da631289b896a3 0x267a5b5c5030b05 0x1f9c4f6499f8c4a) (w 0x2dbe092864696db 0x2dc62a280450b09 0x2dce3e388330de1 0x19225bac6c7041d)) (q (w 0x2d4427c85e3164a 0x1f043784b258c2e 0x1ec4592892496ef 0xf42a28584964b) (w 0x1df44198b7696f3 0x178c11d86130f8e 0x289c557876b147a 0x2dde1e083c306e2)))))) (q (q (q (q (q (w 0x16242c180490129 0x2cce2f18b3296f7 0x20aa5a3cb470f85 0x3625bec5eb0f72) (w 0x1fb2094c129008a 0x289a5bfc1590f96 0x4540684b818ba6 0x2a5e2ef8a96822b)) (q (w 0xdac5c1c15707f9 0x2e1e26f8534970b 0x24fa5c4c1b1059d 0x19145a8837309ae) (w 0xf041e1876d0ed2 0x3a40064b8b8f02 0x2e3e03a811c971b 0x2caa5c8c3b31709))) (q (q (w 0xf044924b2b8542 0x8cc1a44b938786 0xac25cac3730ed6 0x13743d84b97832a) (w 0xa6c1b78aa29733 0x2a8e49a877686df 0xefc5cdc1b11629 0x2e7e071800c973b)) (q (w 0x2e86085804f0101 0x2cde3c083b3166d 0x1a625d1c1c905bd 0x130c0064ba5839e) (w 0x191c5a88b7e974f 0x2eae3098b369753 0x172a5d6c54b0ead 0x50402c4baf8282)))) (q (q (q (w 0x2eae5d589049763 0x325d9c6631759 0x7340064bb5888e 0x2ee631c800c976f) (w 0x25625d5cbab11e9 0x154c3ab4bbb877e 0x2eac5bb89b0977b 0x2eae182886e96ef)) (q (w 0x2dde48188f516ee 0x113a5d7cbaf0b89 0x172a5dfc425090e 0x153c0064bc195ee) (w 0x20b62cd882c9787 0x24125e2c5390b05 0x1e8c5bb4bc78f32 0x2f262a1858296ef))) (q (q (w 0x2c5a5e5cb190f01 0x184c5e54bcd8a96 0xc0c41c4b7796ee 0x2dde5bb88f48607) (w 0x15ca0c1c18316e9 0x7825bac54b0bea 0x2ddc4834bcb84b2 0x116622c8bc8979f)) (q (w 0x11f25e8c53b0ab5 0x2f3c4414bd388ba 0x2f56270844e979f 0x2f662b78bd7884e) (w 0x6b632e81ad0ced 0xffa5edc3d516b9 0x8ec3b54bdd82ae 0x96c13181e097bf))))) (q (q (q (q (w 0x299c59989ec97c3 0x17941ba876c97c7 0x2f9e353876297cb 0x2fa633a874d0b05) (w 0x19643a94beb88ba 0x77c12b828497db 0x1174468425783c6 0x10b4287846c97df)) (q (w 0x152c2f6857297e3 0x5f60be819897e7 0x83a0ccc4630b0d 0x202107c17b045e) (w 0x14ec2d7422f809a 0x2fde30e88ee97eb 0x1df20ddc2850375 0x1e9c5e74bf98c42))) (q (q (w 0x1eba5fdc3b3118a 0x1c543484bfd8a86 0x30063d388c497ff 0x25f2310c6211371) (w 0x9841694c03961a 0x4cc4924c0585a2 0xdc41574c078a02 0x302e3d88c069813)) (q (w 0x2d02606c31905bd 0xf841ac4b418cc6 0x30463a782ac981f 0x83612e817f0419) (w 0x9761ad824306c1 0x2c2a609c08f10b9 0x10942394c158c22 0x306629984a4982f)))) (q (q (q (w 0xb260dc0e50b95 0x249a60ec39d073e 0x11ca60fc45f08c2 0x1c02610c42f0a12) (w 0xafa611c029004e 0x2443d94c2580fa 0x6c432d82d3184f 0x30ae09d81709853)) (q (w 0x5c2616c5110b95 0x30be06880cd026e 0x2d32618c295040d 0x5041ae4c338c16) (w 0x8843714c35828e 0xf14554877e986f 0xde403082ae9553 0x30ee1b8876a9873))) (q (q (w 0x30f608381031415 0xff408080fd1415 0x135450740fd987a 0xf0c5524c3f89a6) (w 0x2d2e1d88b4a9883 0x1712621c38506b1 0x20241c14c458c66 0x24c2c243838f72)) (q (w 0x2dbe30a8b6e9013 0xd6a623c4190959 0x31262d783ab01a6 0x2a3a625c54b0aed) (w 0x35a547c2d30356 0x4c43c04c4d807e 0x1f2a627c3c705a2 0xde441c4c518e16)))))))) (q (q (q (q (q (q (q (w 0x314e35787629073 0x160a62ac1370149 0xb4262bc62508b6 0xa6417583b70126) (w 0x3166113835e876f 0xd8262dc37907f5 0xfca62ec22107c6 0x140433a4c5f84f2)) (q (w 0x318e110836098c3 0x2cc2025c0610095 0x17542ae437786ee 0x17543b64b318a76) (w 0xa9429f875298cb 0x6040bc82ac8a7f 0x319e14f8752855b 0x74a634c1ab05cd))) (q (q (w 0x1ce43c34c6b84ea 0x494093878098db 0x1cb43188786824b 0x171428c86e0824f) (w 0x31c62ef8a0e98df 0x31ce2a0860d0b09 0x24fa63ac61d0f01 0x1ef40094c77877a)) (q (w 0x31e638186e28027 0x161263dc4f90a49 0x21c4e34c7d8c3a 0x31fe13e874a938f) (w 0x1c143bf4c818a3a 0x31f62a08c7c9907 0x32161be85db0ed9 0x160a643c08705cd)))) (q (q (q (w 0x1174644c5410c1a 0x323635589b49917 0x30da647c13d013d 0x2c2648c6630e56) (w 0xf2c5374c93811e 0x2d6433b4c958636 0x1aa42504b59835e 0x12c42114c978a66)) (q (w 0x1a4a211c98508be 0x1dba258c6630e2a 0x184c322469386f2 0x326633186988edf) (w 0xafc161832f0345 0x327612082249937 0x2e0a64fc10d01dd 0x13842624b83861a))) (q (q (w 0x328e2c980c89943 0x1df2652c5930101 0x13bc2274ca78c3a 0x46c087835c9953) (w 0x2f2620b8bc89957 0x32b6160805114a5 0x128a226c4970899 0x191a610c4a71842)) (q (w 0x27922f0c1550bc2 0x273a616c54b185a 0xefc49782cf0e06 0x32be26d8b72939f) (w 0x32c629f82a30f65 0x1a443478467176d 0x49412d8924976f 0xff2659c77f1342))))) (q (q (q (q (w 0x32de3b68cb58c82 0x191c28f80ff127d 0x1a4265ccb330c8a 0x32f63558cbb838a) (w 0x16b409580fb1641 0x151c2a44b218b66 0x13c408d802c8a8f 0x262635789888a93)) (q (w 0x1df42c1850308c5 0x93c0164cbf8c26 0xe341c7802c9983 0x3302662c2bd1987) (w 0x330616082bd022e 0xb82663c2230dcd 0x22d2664c2e318d6 0x332e44788bb165e))) (q (q (w 0x15fa5eac92317a9 0xe441ac457f8ea2 0x333e1b5888e999b 0x4240d181e50825) (w 0xb7c1ac835b0316 0x9c1e58313058a 0x3344085893099a3 0x1fe40db4cd18796)) (q (w 0x305c25341b78062 0x1f42b94c17894a 0x2e5e14e8b9699a7 0x32a266aca8903a1) (w 0x10ac2274cd78856 0x336e0eb820099b3 0x114a66ec0ed0b95 0x1c42d24cdf8856)))) (q (q (q (w 0x16b4360877c99c3 0x338e18d82e08d83 0x2ad61c08ab50569 0xfea672c0ed06bd) (w 0x130c2e24ce7846e 0x33ae1dc895899d3 0x1daa676c37b07f5 0x154c4ae4cef86d6)) (q (w 0x2dae2828b6a92bb 0xad2678c31b14dd 0xf143bf4cf380ce 0x33de2a8875699eb) (w 0x33e625486eb0dc1 0x156a67dc3e105c1 0x100267ec5e7087e 0x33fe1bd876b046e))) (q (q (w 0xdf4680c5e90ed9 0x341609785849a07 0x4145be4d078f02 0x342e07689e49a13) (w 0x34362a0861d13d1 0x265a687c10107f9 0x183c4e14d118bbe 0x81c53d82049a27)) (q (w 0x34560c281a294f7 0x192a68bc1a90321 0x100268cc4dd09ae 0x2f9a68dc237047a) (w 0x177c3b44be78b2a 0x347e00480809a3b 0x2742555c2991555 0xa6416949d18e3a)))))) (q (q (q (q (q (w 0x100412c82829a43 0x1f43e6428387fa 0x27f2691c32d0b26 0x6fc16f4d25875a) (w 0x34a603e82c29a4f 0x15ca695c2230dc5 0xe443bb4d2d8b26 0x34c60c381a29a5f)) (q (w 0x8d611c823503b9 0x1f411cc32d0581 0x34d630b89b89a67 0xb7a69bc0070101) (w 0xa7c0364d3987c2 0x183c2e986449a77 0x32e60928cb89a7b 0x2c5269fc05b057d))) (q (q (w 0x1c402c4d41877e 0x323e0298c8e9a87 0x129a4e9c9d30071 0x32726a2c4a30a12) (w 0x9bc5af4c9d830e 0x60e119818296bf 0x331a64cc7271931 0x199c5824cc78cd6)) (q (w 0x32f63908cbc960b 0x2c22500c6591401 0x146457f4b098d46 0xdde17e837695ff) (w 0x2fea41cc2ff1071 0x1d3c6584bfb83b2 0x33ae1798cea9963 0x273a5fdc2a917f5)))) (q (q (q (w 0x9dc01c49cf8542 0x352600b82049a8f 0x29126a5c017040d 0x50c4ba4a4587d2) (w 0x129427384529a9b 0x35462398d4f8946 0xb7a6a9c1170751 0x13b43044d558386)) (q (w 0xe942e685c5021e 0x356627486089aaf 0x2a5c47085d511d9 0xbcc1d68b84952f) (w 0x21d442188771ab7 0x14c0774d5d90f2 0x358601386089abf 0x17342e2810f01dd))) (q (q (w 0x35960a183ea9ac7 0x21d26b3c4e3098d 0x1c4a6b4c8770542 0x1df42d6826509fe) (w 0x73c3484d6b8f02 0x35be0e082029adb 0xa5a4eec1c313b9 0x25c0064d71847e)) (q (w 0x35d62838b869ae7 0x1626bbc1cb0071 0x4b46264d798286 0x3522096c5b10b5a) (w 0x1c144434c4d8d6e 0x9e40a38038910f 0x35ee135874a9a93 0x1ec26bec0e506bd))))) (q (q (q (q (w 0x17543b44d7f8206 0x360e088816c9b03 0x1e1a6afc13d1abd 0x2404f4d858e66) (w 0x1a426c4c46d1b0f 0x12fc1134d8b8d5e 0x10b426244bf8016 0x5145d84d8d8a1e)) (q (w 0x1a8433c4bb18eaa 0x9c41124d8f8362 0x1b84372866b1b23 0x1b8413982249b27) (w 0x28544294d958dce 0x36662f985ca9b2f 0x366e2fe86010059 0x15cc2bb858b089d))) (q (q (w 0x2afe0a38abe9b3b 0xb8c34a8d4d0d21 0x1e419482be9a9b 0x93c12682c49b3f) (w 0x92c08d83a69b43 0x30941608c031b47 0x13bc27885769b4b 0x18cc01c4da78eaa)) (q (w 0x36ae12682c29b53 0x369618b807d1b49 0x326d6c1131849 0x153c48f4daf833a) (w 0x17cc016491f8a9a 0x31d44894db18bee 0x11a434b4db391e2 0x36de354871f1b6b)))) (q (q (q (w 0xb26dcc4db0f85 0xd6c10d8dbb81ca 0x14e43a94dbd86b2 0x370611e83829b7f) (w 0x370e437869f11fd 0x2aea6e2c0711a59 0x24ec37086e704e6 0x2aee38d80389277)) (q (w 0xd626e3c3571b21 0xb409f8393042e 0x8f46734dc981e2 0x1dfc4d0871299cf) (w 0xaf451082c29b97 0xb9c1908ae89b9b 0x373e1f08d390f0e 0xe261c483870059))) (q (q (w 0x3c26e8c07f0585 0xb0a6e9c35f027e 0xe26eac19f073a 0x1c8c01c421f843e) (w 0x1a4459486949baf 0x37660ce82bc9653 0x22426edc3e71b09 0x21126eec30d05f6)) (q (w 0x37766ee884905ea 0x1ae42c883230ec5 0x377e1c98ab68d73 0x378619283230031) (w 0x2d7a6f1c5530019 0x37963aa86e9103e 0x8dc65981011731 0x316c1fe892d13ce))))))) (q (q (q (q (q (q (w 0x3944a1423786f2 0x152c4f289438b8a 0x250e4a185c69733 0x9424bec39912f9) (w 0x16c2659c7490e86 0xfe44d84de78baa 0xfe630985df0eda 0x161a6f4c1c705c5)) (q (w 0x1c346284deb8a72 0x1b840c7822498a3 0xa2c3a54ded8dca 0x1e1a6f8c71b1bdf) (w 0x68c1624df387c2 0x163c6cd85729beb 0x1426284846c9bef 0x37e634881cf13a5))) (q (q (w 0x77e187801103bd 0x37ee18780110165 0x375a6fec3151aa9 0xc546f44dd78e4a) (w 0x380618a8a6e9bff 0x261a701c4c31b29 0x1fd43e14e0586c6 0x352628c8d488feb)) (q (w 0xd6a678cd4d19e1 0x25e434c4e078796 0x55c47e4e098cce 0x38361ef80389c17) (w 0x130c3704e0f87ba 0x384e04d82e49c23 0xb9a6dac7311b69 0x7f270ac3e9013a)))) (q (q (q (w 0x2ec2b74e178512 0x2b740404e198aee 0xfa401c40818aea 0x386e0e182e695bb) (w 0x35a141c8030505 0x2ce44374e1d8fce 0xfa431787869673 0x387e04c833c8c5f)) (q (w 0x1e1a710c1a10589 0x6746b74e238e4e 0x128426f84369adf 0x16c1574e25888a) (w 0x29042e54e278aee 0x38ae2a58c2d1c53 0x38b614a86ab0409 0x38be0d787090ced))) (q (q (w 0x292674c55119d1 0xfca718c13d00a6 0x4f41b04e3384ea 0x330c6be4e358286) (w 0x1b8c37a8ab91afb 0xb425d8b009c6f 0x38ee11e893e9c73 0x195271ec4d71b81)) (q (w 0x14cc3d38bf31b06 0xb26c1c5ed0b16 0x121c28d4e3f872a 0x152c229845109ce) (w 0x177c4614e418b8a 0x391614c8b889c87 0x23d2723c6671759 0x1e044834e498bbe))))) (q (q (q (q (w 0xb0c19680829c97 0x184c47a4e4d857a 0x1d5a728c9071c9f 0xeac7254e538cce) (w 0x392a72bc60b1cab 0x396e1d58e599ca2 0x3976480865911fd 0x23ea72fc61311ed)) (q (w 0xaf2730c9130c26 0x1c8c7204e63865e 0x1dfc4834e658c62 0x3904734c7031ccf) (w 0x2c1d28e650756 0x2c1d28e651cae 0x39ae35984509c83 0x28ec5d0819f1989))) (q (q (w 0xf440b885731442 0x1adc3c983e1005a 0x12cc22784970936 0x152c01a800b1cca) (w 0x23fa510cc2d01ca 0x1dfc736c9010e0a 0xeac738c9071cdf 0x130422786a91ce7)) (q (w 0x152c00585c50966 0x309273ace411442 0x182c7254e778652 0xeac5108e751cf3) (w 0x11745004a219c82 0x39d648088ff11aa 0x39942a58e570b89 0x2884359844f09c2)))) (q (q (q (w 0x1722510ce410016 0x39244714e7b8c62 0x39f629c88aa9c93 0x25f473fc3130579) (w 0x3a0e32c86769d03 0x22c44dfc29b137d 0x3a1e24b85729d0b 0x113c01480ef1859)) (q (w 0x2884720800b000e 0x42c0774e89806a 0x1fc0cf802c9d17 0x2f3c4584e819d02) (w 0x3a3e5bb88b09d1b 0x1c6168e8b0ae5 0x3a2424b80350a96 0x1722510ca211c82))) (q (q (w 0x1142720c147027e 0x1e142e44e898016 0x233a748c00701de 0x2c147394e9399de) (w 0xe413c86e11d22 0x114c1d28e410052 0x288474484870016 0x242c5c488a49ce7)) (q (w 0x2444446830510e6 0x9c4371491190e6 0x2f042e24b8984f2 0x1d5422983a50052) (w 0x2f0600580071ce6 0x9e41f18b051ce1 0xeac2e480eb0072 0xf8c72b4e73998e)))))) (q (q (q (q (q (w 0x39cc0a38e898072 0x2c1d28451090e 0x6425e0cbc11442 0x3a1c2274e73843a) (w 0x3bc74580291d23 0x152c00580071c56 0x2e2274ac0331782 0x3a5674a8e978cd6)) (q (w 0x3a660a3813f13c9 0x2f0474c8e950071 0x3a647444e959442 0x152c5108a410b8a) (w 0x942744ce951782 0xde44414e95833e 0x3a5c7444e9b918a 0x28845e08e990072))) (q (q (w 0x121c21284509443 0xa401583a6890f 0x124c27384549783 0x11540048ad89d13) (w 0x1e147384ad988a2 0xcc56c86a90756 0x3a5e215875695b3 0x13c7454e9d801a)) (q (w 0x172c56c85c49d3f 0x2b661d28a21129a 0x1712750c313106d 0xe4751c631129a) (w 0x39e42e24ea5874a 0x39041d58ea5129a 0x2b665108ad9074a 0x232a48dc9171235)))) (q (q (q (w 0x246e48d88a105d6 0x25342e580ed1d39 0x2b64752c3a51442 0x3a9e076800c95b3) (w 0x942754c94d0b96 0xe8c1284eab834a 0x1d2435b8795034a 0x13842138e909d5b)) (q (w 0x4fc74f854b0b8a 0xafa748cad91c56 0x113c5e08eaf865a 0x3a463c28e909d63) (w 0x241a3adc75b0f51 0x14c04f4eb39cea 0x3ade212846c9d6b 0x3275cc0370c75))) (q (q (w 0x3af62b98ebb80ee 0x152c3548bd70b89 0x39e41d589071cde 0x3a467488ad90756) (w 0x3afe44182ef1135 0x2212760c04d0019 0x109c0064887910e 0x3b42a58e9c9d87)) (q (w 0x2b647488a211c56 0x3a4601b83ea95b3 0x3a764648c83118d 0x3b1606482d901a1) (w 0x3b1e14d83650695 0x39f673e8a11108d 0x22dc444829b0695 0x3b2e4be82c29d93))))) (q (q (q (q (w 0x22ec45282a11221 0x22cc66588629223 0xc4c60182bc9997 0x3b364be8a229807) (w 0x144466ec55319b9 0x3b0c2e24ecf8072 0x2c4c6c94ed192ba 0xac6c94ed384f2)) (q (w 0x2bfc28c8cdf1dab 0x3b4c01c894d0b8a 0x214a720c3a51c82 0x395276bc89b05f6) (w 0x3a7c4f2860b0f0a 0x3b4c5ea84970ae6 0x390474c854b04f2 0x3a1a72aca2115b2))) (q (q (w 0x17142e38bd71d3e 0x3b542274ed98a96 0x33646ca4bd597aa 0x172c0778029004e) (w 0x3a642a58bb517ae 0x3b565108ad91c82 0x146474f8e8717a9 0x3b540048039185a)) (q (w 0x390474c854b1db2 0x2f5672a8a2115b2 0x1714720c4c10071 0x2bfe57f80389cab) (w 0x4fc00685530b8d 0x39562a98e549dab 0x1b943aa83570b95 0x35266a48edb8dc2)))) (q (q (q (w 0x32752cea517a9 0x3b7e6748edd92ba 0x3b865ea8ad91442 0x2f541d583e31c95) (w 0x3522771cee10c16 0x2b645108bb517ae 0x2f547708ee31d9e 0xb0a510cea51d32)) (q (w 0x4fc0774ad99986 0x1e142e64bb5821e 0x2f560048bb50aa2 0x245dacbb50b99) (w 0x27642a883a51a93 0x2f5473c8a211d33 0x28844ec83a50756 0x3a9650788e297ab))) (q (q (w 0x173407786a914e1 0x152c01b80331482 0x3b865108bd50bee 0xd409f8a410b99) (w 0x23345c1885a9dc7 0x240c772c76d11f6 0x6243a4825106c6 0x3b14354866d031e)) (q (w 0xeac1f581710eae 0x3ba762c7950b9e 0x1acc7624ee794e2 0x13b4227849b1dc2) (w 0x159c2b685f70bda 0x3b8c5108db10bea 0x2ed2762cbd50a96 0x28847628009084e))))))))) (q (q (q (q (q (q (q (q (w 0x3b163c28bd50a96 0x396a770c83b1d19 0x3b145108bd50bda 0x3b1618982be97ab) (w 0x113a774c0590019 0x35262a58bd71a92 0x1d5a775c97d057d 0x352422a4eed99b2)) (q (w 0x265c4624d4989da 0x2e6c4384eef9162 0x2e6e45c88a31212 0x20ec1748ef19dde) (w 0x2e24335800d1d5a 0x1adc35483ab04e2 0x217c17888ca9de7 0x3441d8ef105e3))) (q (q (w 0x359409c80c90676 0xeac5228ef307d6 0x1e543c786a90d6e 0x17d46d88ac1169e) (w 0x1c5c49184530ada 0x125c2768bbf0b9e 0x2f546a484930936 0xdac43c4ef19442)) (q (w 0x2b6c5dc4ef386e2 0x50c09f8ee89deb 0x3be656d800c9def 0x2d3c77b8b5d0f51) (w 0xf5401c4b5d9582 0x2d7438d87190f52 0x1014770800c96bb 0xfb42f68db1169e)))) (q (q (q (w 0x24444d888ae9dc3 0x1b6477a4911979e 0x1c6c1fa813f0b9a 0x1acc35b8b5d1dc2) (w 0x36c42fa85ed0a96 0xe43358aca96bb 0x3bc45ae4acb8432 0x124c74c856d088e)) (q (w 0x28842768bbf1a92 0x2c57f4b5d97aa 0x2bfe27689d919be 0x3a324a9c14712a5) (w 0xb6416e8ecd03fa 0x1b9402c8c9d047e 0xfd41f8800d0a32 0x113c24d89530c76))) (q (q (w 0x17b42dc85b509da 0x2bfc6d88acb0ada 0x2d742db8ed3028e 0x248a4a9cbd51442) (w 0x16dc769895314fa 0x28845ea8b5d028e 0x29f618b82c092a7 0x3257fc3170579)) (q (w 0x2f4c47b4b5d8322 0x23c4234bd391a6 0x352618a82c097ab 0x3a6608c811b0585) (w 0x22ea766c5f10059 0x130c5da4ed3979e 0x22225dac5510012 0x113245bc8b7144e))))) (q (q (q (q (w 0x2764510444d8ace 0x21bc72288829dc3 0x344178889b11fe 0xbc635486b70672) (w 0x2b02722cea706bd 0xe4560c6310e5a 0xeac56c82f09de3 0x328a77ac3e107a2)) (q (w 0xafc1af833b1c62 0x92c12086b705e2 0xeac227849b1dea 0x36c42b6844d09da) (w 0x17dc1f2817107c2 0x3b842f6895307a2 0x67c72242f19442 0x330c226cad90482))) (q (q (w 0x2af426086e49c8b 0x17b43d44ef58072 0x28841788ee10bea 0x86c5658eaa9df7) (w 0xe1c149844d1ce2 0x1aa477d83cd079e 0x254c27683ab089e 0x3b841788db10ada)) (q (w 0x320c72f42f19442 0x254e0a38ee2889b 0xbc4565c6b7089d 0xe2178ca2109da) (w 0x86c3734ee18a36 0x3bee4f388829dc7 0x154474b4efd918a 0x3162178c2f11d2f)))) (q (q (q (w 0x9ac1284c5987ba 0x1acc2274eff84e2 0x288427682f11e03 0x2886314851a85e3) (w 0xafa178ce9705e1 0x3574440432b8656 0x3c0e1d688c49abb 0x1d5a782c8b11136)) (q (w 0xe4114827b0d02 0x18cc31880ef000e 0xa40158d990e92 0x2f5c22784510f0e) (w 0x283a783c6a90e3a 0x3c2648288e31c92 0x220c14d8ef30699 0x1d2413d4f0b9162))) (q (q (w 0x63c01c818d0e4a 0x18c43ab8f0d8cda 0xbc47838c6d0c66 0x3c3e01a8a409e0f) (w 0x2e6a788c5c51db2 0x228c46682f9075a 0x3c4e45c890f10e2 0x276278ac5ed13b1)) (q (w 0x1e2c7844f178bea 0x3c1c2a58c6d0c56 0x2322783c2f10872 0x171278cc8b50766) (w 0x3c6e5eb844f09da 0x360a78ecf070f51 0x360e66985c51e1e 0xe9258ccb191161)))))) (q (q (q (q (q (w 0x3c54787c5c51e22 0x15f43a94f1d9e3a 0x226c1508af11656 0xafa2bec8611996) (w 0x25f41898f110ada 0x3c6c6ab844b1d1a 0x240c72e857c9657 0x20ec62a80cc8afb)) (q (w 0x3a342be832901a2 0x2cac788856d120e 0x126c24b869b1aae 0x1aa435b87a71e36) (w 0x2cae7838f1d1e36 0x392c44d83bf1161 0x39b43be4c55920e 0x245c48d88749997))) (q (q (w 0x246e58c8780922f 0x1aec173868115b5 0x1aac6654d5798aa 0x366457b8d5f1aae) (w 0x113c22889070052 0x241a6abc60b17ae 0x1aa478ec60b1996 0x2cac78382f11aae)) (q (w 0x355e0e782e69657 0x3c7e3ab868105cd 0xc546a481eb05c9 0x241a78fcf1f0d76) (w 0x13c78f8f2194d6 0x1e7c57b8d5f14ae 0x113c2e580290eee 0x182c78382f117ae)))) (q (q (q (w 0x3c8e5958f171e1e 0x2dd4792c1411d3d 0x1aa450f4f279c56 0xe942e5802915ee) (w 0x3c8c24b8f2708a6 0x287e5958f171e1e 0x263c2be8329019d 0x195448387a91d1a)) (q (w 0x17240778d5f026a 0x340e480388afb 0x3c742be4b2b85be 0x2c64738457d8052) (w 0x15f43cf8e71920e 0x125c24d86a90d6e 0x114c2288e89074a 0x287c2a5855313b2))) (q (q (w 0x126e178869b1e0e 0x1aa43318bd715d9 0x287e5218d688afb 0x3bcc46683ad1145) (w 0x287c458834d069e 0x24244f488da869f 0x2f04757834e9487 0xb9c2b987950b4a)) (q (w 0x2d7c0698d5f1d3e 0xa4015862b0412 0x1aec37285cb188a 0x2f5c22784511e36) (w 0xbc424d857d0e2e 0x1d419e8b2a869f 0x114c2b9807b00fe 0x357c1734c458052))))) (q (q (q (q (w 0xe437285cb04de 0x1b7c7564d69874a 0xb474f85cb1d76 0x31146b4844b0ae6) (w 0x1adc49987570cd6 0x1c5c3ca834f092e 0xbc424d8c6d0c66 0x3c1e10a80389ad3)) (q (w 0x15cc787c0750019 0xb0a791c02908a6 0x172c0d18f279d3e 0x114c1d2802b1782) (w 0x34c7854f299d7a 0xe9437285cb0412 0x3ab436f85ca9e17 0x112c2b9802d1d3e))) (q (q (w 0x19ac7918f291e16 0x35a424b8f130eae 0x1c5c1a786b70afa 0xbc424d8c6d0c66) (w 0x15f65a7800c869f 0x35a62e38915009e 0xe21a7c795069d 0x3ab631985b71626)) (q (w 0x31b2785c71718da 0x36c47568f2985e2 0x124c560871713b2 0xd3c2768bbf089e) (w 0x2d7c173434f8936 0x5046af8abd0dca 0xa401585c50b96 0x28625dfc453074a)))) (q (q (q (w 0x3ab65eb86bb0e2a 0x3cae2e28f250b95 0x1dc2bec57d0059 0x3c3c0164f2d80fe) (w 0x1b8c10f8f071e5f 0x694659802c9e0f 0xe8c33586df188a 0x112c55d8f2d1e0e)) (q (w 0x2efc2b98f2b0982 0x126c756849705e2 0x18b47968e8c9577 0x27fc4614c459ad2) (w 0x1ce46224f2d919e 0x2efc22585731576 0x126c756849705e2 0x182c7904abb869e))) (q (q (w 0x9ea5dfc3a50b8a 0xe40ea802d050e 0x3c1c33586df1e46 0x112c2b98f2b0982) (w 0x2aec24b82f1177e 0x126c75686a9069e 0x1ea20eac49b157a 0x2aee1d285c50c5a)) (q (w 0x112c5dfcc450ae5 0x3ab424b834f1576 0x1d5a55dc1d50936 0x75455d8baf0db2) (w 0x387c00641d58936 0x3236cc2e705be 0x4f407482e70316 0x37c074857c9577))))))) (q (q (q (q (q (q (w 0x15cc327875a8afb 0x13842288f1b1e56 0xd3c0ea8acb0d6e 0x75478a87a883ab) (w 0x1e9c31d41d5869e 0x19ac11280370eb7 0xac2e286e10dca 0x1b8a622c453074a)) (q (w 0x1d6a70fc66b043e 0x3b642b98f2b0982 0x125c0ea834f188a 0x126c55e849b1d5a) (w 0x31161b8834c8eb7 0x2bdc0298ce318a9 0x138478d85cb0c16 0x1d6c56586b70052))) (q (q (w 0x1d6e0ea834f05e2 0x2b2c1d2834f177d 0x2ebc5eb84970976 0x325dfc49b0eb6) (w 0x1dc4be802d1d2a 0x1e9c746857300fe 0x125c5df873d0dba 0x12ec1d28bd71596)) (q (w 0xd3c24d875b175e 0x2e7443746dd83aa 0x241c72f88b11136 0x20ec75082e918aa) (w 0x1ce47468b4f001a 0x3c542278acb0d52 0x13b44ec856d1b62 0x126c1a781d50dba)))) (q (q (q (w 0x152c1d28aec83ab 0x126c0ea834f8eaa 0x1b7675c8dec83ab 0xe9401585c5175e) (w 0x223a39ecf1708a6 0x24443adc8a70772 0x74c1738907179e 0x2d3c31d8033028a)) (q (w 0x35a408b83a10982 0x112c5ba8c1d1e56 0x1ddc39c879d0e7a 0x75478b878b0f3e) (w 0x3ab4354849705e2 0x193c36e473d8936 0x3cac5d78b75157a 0xac27084511e36))) (q (q (w 0xd3c39e8acb0d6e 0x126c0ea8f170f16 0x126e12182c283ab 0x15ca36ec5131481) (w 0x1cf67888e2b1e4a 0x22c2488ce491209 0x68415e4acb9de6 0x1e1c36e85c496eb)) (q (w 0xb9c1908eb4973b 0x2efe01c81c305be 0x315639782150dc5 0x328c066833302e1) (w 0x22e4536891299c7 0x220c17782ae9ad3 0x1cbc5894e959136 0x3ab66d885b70072))))) (q (q (q (q (w 0x3ad64598af11139 0x226a75ccb3b1161 0x3b6648388b1125e 0x3c1e37082730dcd) (w 0x20da788c5df11ed 0xeb445f4f178676 0x39f673e888e9e43 0x229442e85391421)) (q (w 0x2c140064f2391d6 0x3c8444a4f318072 0x3cce033855e9e43 0x227279ac1c905cd) (w 0x363a79bc89313d2 0xce40634d8f88ba 0x215650888549e73 0x171c2e586311481))) (q (q (w 0x1b8c6a38b5c9e77 0x130431485c496bb 0x3cfe18a82bc9e7b 0xecc7a0c613115d) (w 0x3d160a285c89e87 0x31ba7a3c21f16b9 0x3d141734c6f8982 0x1ce42be4abb9576)) (q (w 0x22ba7a2c62d13ca 0x3d267968a2d13fe 0x17227a5c53911d5 0x231a7a6c145027a) (w 0x22aa7a7c8b30766 0x3d4645c88af0bbe 0x325adcb5b1175 0x1c147a74f5380a6)))) (q (q (q (w 0x334a78cc7811e32 0x2e41734f4f8b1e 0x26c01c40b985be 0x21dc4f388a69eab) (w 0x29327abc76d1de6 0x3c444844a4d8362 0x39ae73581d49e23 0x20da7acc6391d75)) (q (w 0xc6416087570312 0x3d763c781d49eb7 0x29047afc0351d3d 0x3d862a58f2b1c56) (w 0x152c3598bd71e55 0x39ac2c68bf31e2a 0x73c16f4f1583aa 0x152c79585729ec7))) (q (q (w 0x89611286e49ecb 0x892577c03715dd 0x1c53880370e32 0x172c5d78af70c76) (w 0xa401584ed0b8a 0x3d743598f0117ae 0x3c540ea8e6b0a96 0x2bde7a6809e844b)) (q (w 0x15ac3b08e53106d 0x13b4357854b1eca 0x3a343568bd7089e 0x39ac78a82250d5e) (w 0x38e20eacf5d03aa 0x39cc01c42258e2e 0x39ae78380388d5b 0x17224cdc99b11c5)))))) (q (q (q (q (q (w 0x2802739c0eb0c5a 0x189c0208e2f183e 0x39b40bb877d1b7e 0x241c00689011336) (w 0x397447f88e310de 0x24ec3c98cdd0d36 0x337473984510d6e 0x3c2421c81d5074a)) (q (w 0x24ee0ea84391a5e 0x3c5601c81c90d59 0x8741b085bf0ead 0x18a400686670072) (w 0x1144354893a9ebb 0x3d9e2ef88e69277 0x3249dc9d91275 0xb41ac8f69842e))) (q (q (w 0x1fc2258f6b9986 0x152c2b98f6d80ee 0xd6415c81fc9edf 0xe410e81bd0516) (w 0x18a40068f71833a 0x1aec00d8f1b175e 0x1dc6698f6f17ae 0x3d727b7c54b0ae6)) (q (w 0x1aa45eb8f1b175e 0x1dc0ea82f11ede 0x3d7649d854b0ae6 0x1ea27b7c3850f51) (w 0x3dc47328f6f0faa 0x112c00d86bb175e 0x3dac2708d9914f2 0x15cc03f80771eba)))) (q (q (q (w 0x152c1788d2f19a6 0x1dc00681d51276 0x366649d854b0ae6 0x32732c3b91189) (w 0x366403b8f5d9ca6 0x366649d854b0ae6 0x226a7b5caf50ead 0x392e7258f6f9cca)) (q (w 0x241c315860b0f4e 0x3d3c57b8f1f0c56 0x3c6c5eb8cdd05e2 0x366424b81d50ad6) (w 0x169278fc93b0a96 0x1aec6d786bb0472 0x3dc61c28e769b5f 0x3c7c6d78e470019))) (q (q (w 0x125c2b58bd719ba 0x36660ea893b1b32 0x1d5c0068cc71e19 0x2ebc2b980770c62) (w 0xee47374daf8a96 0x2b54723c89b118a 0x266448387570312 0x36bc663807715ee)) (q (w 0x15cc7b68f1b17ae 0x24ec2a58cd305e2 0x1dc0068d9903aa 0x3d7449d854b0ae6) (w 0x24ec2a5857300ee 0x33740c4800c95ab 0x1d845eb82c10eae 0x366456a84970ad6))))) (q (q (q (q (w 0x1d8649d854b03aa 0x2a0e6618a8315b1 0x1d84276856d1b62 0x1d860ea82f11276) (w 0x161249dc22306c1 0x1ce45104ad58c16 0x39cc3aa8a890d5a 0x231c1dc889c9443)) (q (w 0x152c354845095ef 0x36be14c889a9b33 0x3c2451087a70751 0xe9474484391bc6) (w 0x1adc0d48029090e 0x114c015876108a2 0x288617881d50a96 0x391a737c1eb04f5))) (q (q (w 0x391a78ac7551e2a 0x62c56a808705ce 0x3c5428d85bf06c2 0x391a2dfc9070a6e) (w 0x3ac1b0818b1576 0x6a4483800d0b7e 0x1e2c1a786b70e72 0x366451087770716)) (q (w 0x3a241d284870056 0x1d84178845308a2 0xd3e2a9854b03aa 0x199c35686831e61) (w 0x1ab22dfc631001a 0x241a341c6671aee 0x2824544838b1c96 0x18a428c8f090d32)))) (q (q (q (w 0x3434186670c16 0x2ebc2e281a90b7e 0x121c01586b119ba 0x10e42298451074a) (w 0xd3c0ea876105e2 0x11460768f6a8717 0xd3c0ea838b1c56 0x24942a28bfc8717)) (q (w 0x198c1a78756890f 0x3ac1b0438b8716 0x13846dd45bf8072 0x3aa2510c5c50b8e) (w 0x7541a78ed11686 0xd3c1788b9c9577 0x9ec0c6875695ab 0xd643ca83a9050e))) (q (q (w 0x3944aa8725043a 0xbc456a878b1e76 0x7541a78abb0ec2 0x15cc0c680b88ec3) (w 0x19540b68e470eae 0xe4c1c389070f52 0x3ac072821706b2 0x288424b8493074a)) (q (w 0xbc478d85c50b8e 0x1d840ea8abb069e 0xe2c78e44938716 0x124e3b084930717) (w 0x2d7224bc7170f0d 0x3ac4ae824b1272 0x130410d83590436 0xbc42e285c71286)))))))) (q (q (q (q (q (q (q (w 0x1d86249834f03aa 0x18cc0768c5d1d9d 0x2aee0a280589273 0x2b562e583550dcd) (w 0x45c0068abb1d9d 0xd8410d8221005a 0x2aee56a85c11276 0x28d25aec5c106b5)) (q (w 0x2ff67548a358b82 0x35de66385c11275 0xbc40ea8b5d0ec1 0x124c3b08d771d52) (w 0x2aea6ccc2f103aa 0x36645fe8ad509c2 0x75417887611aee 0x3aa2249c493069e))) (q (q (w 0xbc40ea8a7f16ba 0x7541788a7f1dba 0xd3c51a87568ec3 0x35dc75482f103aa) (w 0x3d1a55dc2f103aa 0x92c260800d0cd6 0x17142e3894301d6 0x7543b08abb12ba)) (q (w 0x1c2449f4761869e 0xe2e3b0838a9577 0x1d8644d8a1b10dd 0xe2e249878f0715) (w 0xe2c2e284e11e01 0x39aa1a7c493069e 0xe2e2a88baf18de 0x124e46489c3113d)))) (q (q (q (w 0x27a250dce490ed9 0x70c13d4ad58a72 0x23144e1889a96bb 0xd3e74b834e97fb) (w 0x1dda637c21306b1 0x11244a34d778726 0x3c643be49478eee 0x36ee78188b09b33)) (q (w 0xb82725c89b059e 0x1d1c32a4e6b867a 0x3a5e64f8f269d13 0x124e3be87050925) (w 0x225276ecf6711f1 0xe2781c8990bbe 0x85c1b04f158c5a 0x16e412e8db09e33))) (q (q (w 0x75427684531e3f 0x2412793c34f05e2 0x3d5c4824f318eda 0x10ac2da87569e77) (w 0x22f22dac34f1e4e 0x219c46b8893149a 0xe2412848679152 0x16f412e4a4d8526)) (q (w 0x2932793cdb10dce 0xe2410d8a7f034a 0xd640768f689e8f 0xbc40ea838906b6) (w 0x3d761a78db109da 0x10ac2238aed1d65 0x3d7634d8f5d084e 0x3c9c3358ea704b9))))) (q (q (q (q (w 0x332a793cdb10436 0x3da64838f679c9e 0x17b417881d51e4e 0x3d2448941d5869e) (w 0xdac45d42f19eae 0x3d24796876d1e4f 0x9041788d491ad2 0x248c49e8ee30e06)) (q (w 0x1aec759842b084e 0x1a6c7ae81d5088e 0x17b46d8856d0b9e 0x3ca20eac34f0bea) (w 0x2eb20eac1d50b6a 0xd3c27686b319b2 0x7479c41d583aa 0x16d657c8b5a85e3))) (q (q (w 0x222646583791111 0x114c2a88cdf0ead 0x754491c34f09da 0x2be67278bfc83ab) (w 0xd3c27686a91dd9 0xd3e491854b03aa 0x248e01c80eb0b99 0x92c1d44d698aa2)) (q (w 0x3ca611b890c9ddb 0x3ca464182371211 0x3a7674e877f110e 0xd6c1af8271044d) (w 0x3a7642f8e9c9e5b 0xe26b0c02b1ac1 0x12f40064f39897a 0x15dc03e85a49e93)))) (q (q (q (w 0x8ac65c4f5d8ade 0x173c6d8876d0c8e 0x32e63c0877d04ca 0x1b827b6c5ed0add) (w 0x3b327b9c4c10e32 0x2e245494ecd8bde 0x2e2638d8c369527 0x28ba61bc703169d)) (q (w 0x14e45154f758756 0x46c27186089457 0xd6c2e68db11d9a 0x3dde076895d04ba) (w 0x171407284b70059 0x15da7bcc5510b8e 0x9ec4b74f7b9b62 0x16e46364f7d86c2))) (q (q (w 0x3d247514f7f86b6 0x3b3e767895c9e93 0x234646885df11a5 0x33727c0c0e50751) (w 0x234446d4f83898e 0x3e166d889e491a3 0xd627c3cdb11859 0x1b5c1af4f89848a)) (q (w 0xd7a7c6c5c91f17 0x172c2a8897192e2 0xe247c5cf8b19ba 0x3e461c48e069f1f) (w 0xdd41a08b45164d 0x17b47a7434186e6 0x134c2924f938a96 0x2f2a292c47f0902)))))) (q (q (q (q (q (w 0xc3c4214bcb835e 0xa6c1a44f95860a 0x19740db4f9786e2 0x26ac33d83c10786) (w 0x31e27ccc45d0efe 0x31e61a4877f0412 0x14963dd88270a49 0x3dea7cdc0e30b8d)) (q (w 0x25343ab4f7b80fe 0x3dee2a58f7a9f3b 0xdc461d86eb18f1 0x3e7e08785cc98f3) (w 0x19d248ec54b1239 0x1e41624fa18cb6 0x3e9604c800c9f47 0x312a48ec5931239))) (q (q (w 0xc344204fa780ee 0x2f6c17048418616 0x220c14f8c1e9f53 0x4cc2bd87530302) (w 0x27ec500877d04c2 0xad22bdc8ff0e0a 0x39742bd4fab8ab2 0x15ee34d89011d3a)) (q (w 0x23fc72e87050ec1 0x280422f8b349d3b 0xa7c4cf862713f6 0x238c6df85390efa) (w 0x27ee382886f1106 0x14040998bfb1015 0x1df45008e2f1906 0x3974382886f1106)))) (q (q (q (w 0x240447f8e9d058e 0x15ee2bd83f70d36 0x1b424fdce5d13f5 0x164c5d0420d841a) (w 0x1d0c1a7856f1896 0x27ec2a585f50b8e 0x1aec34d877d0c16 0x5b22bdc7050af6)) (q (w 0x23fa4fdc1350212 0x14f4633457b8af6 0x14040998c07166a 0x19d433b877d0efe) (w 0x15ec4804b35835a 0x319e2f384408af7 0xc0208a0b1336 0x1d4c60f88e3120a))) (q (q (w 0x301c09988130a7a 0x280471781ad1906 0x238c3828e5d0efa 0x360c2b74e9d88ea) (w 0x182c727858b0bda 0x1a6c74e854b0efa 0x21bc382857b0d76 0x2d1420f84ac9b07)) (q (w 0x1f6466682090da2 0x14041d58c071632 0x332c5008e2f1906 0x169c4378d830f3e) (w 0x1c142bd8e5d0d36 0x30f43b644ad91fe 0x24943d885018bd2 0x340c63b457b8c4e))))) (q (q (q (q (w 0x2d161208d309403 0x31de2a5858b1ed9 0x249429181250c91 0x360e01287b1104e) (w 0x2cd2256c4ad1201 0x19dc33a81af08be 0x179c5b34b358ef6 0x86313857b0042)) (q (w 0x65c2118fab0ed9 0x843d9802306fe 0x1eec14e829f1042 0x189c29c8dbf0f9e) (w 0x2cd43bf89a10e22 0x238c18286bd0b4e 0x1ecc61c83c88043 0xc43e7880d1852))) (q (q (w 0x196c3a78bfb0266 0x8dc60043c98cba 0xe046804423860a 0x1eac06d804a901b) (w 0x179c4f5404b8fce 0x12c3de89ed002a 0x19ec0ee81970b02 0xf240d782591796)) (q (w 0x1dec5fd813316d2 0xc1423a85a70846 0x197432d874f0e9a 0x36e200ac69b101a) (w 0x1db42ad87b306fe 0x23d47248d1d16a6 0x196c32e880d002a 0x1a6c44180210e9a)))) (q (q (q (w 0x157a00ac90511c6 0x1d4c0208a0b18ce 0x204c29e8c1f08be 0x19dc33a81af180e) (w 0x863bd8133035a 0x3a94025c4db0ed1 0x36e471857b0bce 0x13ca0d6c28119d9)) (q (w 0x6b460041dd8976 0x1dfc38889a101b6 0x1a6c23a88e30042 0x841858c008043) (w 0xc2c67f40219c9e 0x17c0ad87a7118a 0x7c01184410abe 0x36c40a87b30fe2))) (q (q (w 0x238c23a87cf0f8a 0x3dcc01c40238c7e 0x24c466880eb1572 0x22c4462889b070a) (w 0xeac1e083bb078a 0x17e12987110efe 0x1d343138b690045 0x195c02f865d0cb6)) (q (w 0x8f426d8d7e8047 0x1db42ad855d124a 0x392430b86191a3a 0x1d3402f802311ea) (w 0x5447180210cae 0x1e747274015920a 0x23fc43780150043 0x1db200ac4ad0d76))))))) (q (q (q (q (q (q (w 0x13ca011c37d1a1e 0x17e37a84bb0bde 0x2d3c06dc93d0019 0xdf43b642598436) (w 0x24943d885e50793 0x20a2211c6170c32 0x148c325457b8cd2 0x1bd41a7805e8f7b)) (q (w 0x204e13386e48fe3 0x205632488230a45 0x2f9459348298f96 0xad4033815a93d7) (w 0x179c37881971a36 0x330c3b5876d1106 0x1fec3f68dbd06c6 0xeac1de89250f96))) (q (q (w 0x1c3c3888d030f02 0xc2c59d877d1162 0x14cc3f88c010d7a 0x360a3f8c86f0c7e) (w 0x191411e871109ae 0x34743b6877d1372 0x1fc447a8e4914ce 0x1aec23a88e3120a)) (q (w 0x1dda26bc015095a 0x377c71f47f1983a 0x14bc2794b359b7a 0x17e42794bcb8976) (w 0x300637984bb0a5e 0x19d2603c5bd06bd 0x2cd458c4c2989ee 0x2cd63c0879f0756)))) (q (q (q (w 0x252461cc6f30eed 0xd3c6008b3498cf 0x12b435d84d70de6 0x3200ac8ff002a) (w 0x387c2b884d780e2 0x42409a834f02da 0x33a43a187390f4e 0x17b44c68e891e7a)) (q (w 0x1b920b6c54b0b16 0x2cd66d8821b180e 0x96668582591731 0x30063058cc3166a) (w 0x2cd41b1876d1cc1 0x1aec305816d0b9e 0x182c3bf870304b2 0x3a2a0b6c4ad002a))) (q (q (w 0x33a47d38c4b0afa 0xe2459a425993ca 0x86c5a78eaa966b 0x300459a8b990526) (w 0x13ca149c3890c16 0x12ec297844b0be6 0x31dc35d4b358dea 0x330c6de4c01869e)) (q (w 0x2cd41c48dbc980f 0x3a1a63bc7810756 0x36c42a58f7b00fe 0x33b60728f8e99a3) (w 0x301c1d5816d0f01 0x2cd44628b911162 0x214c18788f5120a 0xd3c35d891d10de))))) (q (q (q (q (w 0x2e4625680151802 0x300c740822b0345 0x178c44d8c4b13d6 0x22c45c58af10b9e) (w 0x26e43c083ab180e 0x2cd45c88e4f14ce 0x24141a788ff0d76 0x12b400a8c0111ea)) (q (w 0x178c68d842293d7 0x24b44f383bb0c82 0x23d448288c502da 0x546008bcf1162) (w 0x21bc4f58883060a 0x19066d88b9882db 0x1c0c3bf83ab1e8e 0x2cd4305816d0526))) (q (q (w 0x30045e788b10d76 0x5b64f584ad002a 0xddc15a880f1a75 0x178c37881970502) (w 0xde44f387d30ff6 0x23141de8925125a 0x31dc4dc87810e22 0x22c4557816d0efa)) (q (w 0x27ac4418bcf060a 0x1aec4828c0111ea 0x542aa84ad0d7a 0x3a320b6c86f11fe) (w 0x17d43ce87f118ce 0x12b400a8b3502da 0x33b4458416d8d76 0x220c4968c3b118a)))) (q (q (q (w 0x2ae44828db119a2 0x5b437586f30dee 0x1aec2568015166a 0xf341e78038802b) (w 0x2494291881c82db 0xa4e01287b1104e 0x8dc256c3bb1401 0x27ae3358a72903b)) (q (w 0x3842500c2210071 0x29ce4f5800d0cd2 0xe4075825d1f09 0x2e666618f8a9723) (w 0x94200ac0151205 0x25c2600c21b0342 0x3b340728ce912ba 0x25c66618c01005a))) (q (q (w 0x30061c682911801 0x25c40fa81fb1989 0x17e298805e83eb 0xe20fac34f03ea) (w 0x1b8a0fdc66b1712 0x1d54111893b1eea 0x300e6be802c92e3 0x130c7b98b891ad1)) (q (w 0x12ec3734b898cd2 0x35e401c4c779806 0xeac1b04ced9eee 0x1b9c38185c30efe) (w 0xb267fc7550dc6 0x7d47274d018232 0x66c00641f58c16 0x23141b18a4d19ca)))))) (q (q (q (q (q (w 0x7ea526c9e70eda 0x171c79e800d01d6 0x33fc52685cf12ba 0x320fdcb890436) (w 0x25744a180e512e2 0x17c0fd8ecd005a 0x331a0fdc9051712 0x7ec72749718976)) (q (w 0x182c1a781f51106 0xd8c7c641f5802a 0x1bac3b4876b0b9e 0x7d455c80e5120a) (w 0x13c16141f58c16 0x22a44cb88bc83f7 0x22cc4cb88c6949b 0x19a4261881e99ff))) (q (q (w 0x7cc1f6827a9a17 0x2af410a82c11a92 0x3cf402780e90072 0x68414885530b8e) (w 0x3d1474f8d9c83e7 0xac2f6898d19d2 0x289c4404d0f8a96 0x1e9c7774d3b915e)) (q (w 0x30dc0064d798b9e 0x1e9c46281f3145a 0x7ce4588d7919d2 0x30ec40685e716e5) (w 0x238c0f98883144e 0x22c411586bd1a1e 0x182c00a89051c9e 0x1c6c70f41f383ea)))) (q (q (q (w 0x343e0068c378072 0x35e62d180790471 0x380a6bec5531f35 0xafa6bfc00b0cd2) (w 0x7de08c8e9903ee 0x30de3358f73186d 0x30dc0b08d791d11 0x320b0c6b7033a)) (q (w 0x3b3401681611afa 0x3202fc34f00be 0xb406f80e3186e 0x393a0b0c5c50976) (w 0x35fc305801500be 0x3e6202fc1f503e6 0x195c63c877b077e 0xa6c31285390ea6))) (q (q (w 0x1a6c471805f1106 0x1adc46a88ff03b2 0x7d44588905002a 0x36c40b08f8480bf) (w 0x7cc6bf805f0a96 0x17e3a181f50c16 0x39d20b0c38d16e9 0x5435b869b00be)) (q (w 0x7ce37b8c0080bf 0x2df401881010505 0x238a0fac9e7077a 0x23fc46a828395aa) (w 0x17c00a86b71803 0x3dec5cc81d498f3 0x301c601802d06ae 0x152c2b74b999b62))))) (q (q (q (q (w 0x7d61bc81f49af3 0x2ae25ccc1f31731 0x7560ea8bd71836 0x33746becaeb0019) (w 0x36c437a84bb198e 0x31e400a81f31732 0x12ec3a384f29733 0x7d26cec6f51b07)) (q (w 0x29a20fac8c30602 0x2f8c3e58db9825e 0x2fc62541f583ea 0x169419983890826) (w 0x1adc14a8d9d1af2 0x2ae43278258817f 0x152c2b78c4b00fe 0xc54441464f8bda))) (q (q (w 0x2ac05682e50562 0x25a40bc8b7b1136 0x19e43d987e50356 0x1d442a287c50f9e) (w 0xeac09785250e9a 0x26e44f484590e22 0x29a40438be90f02 0x235447f863f08ba)) (q (w 0xc04241892c815b 0x23140fa875106f2 0x2e6444180bf13d2 0x15540ec85a703aa) (w 0x32e459989b90a96 0xeac47f877d0e22 0x31e405688f50f02 0x1a6c00a86b711aa)))) (q (q (q (w 0x311205fc90500be 0x29a444187510252 0x8cc1a78f5d13d2 0x1fa41b9876b0dd6) (w 0x2fc4588b93164e 0x1e044dc8b331972 0x241405688f514ce 0x1a6c2d388ff11aa)) (q (w 0x152c02f80150d6e 0x36c460d40ad98f2 0x3437b8ab90986 0x2fe4f5854b14e6) (w 0x332a056c0ad1205 0x3a7a02fc0ad00be 0x1ce448a857d0726 0x1ddc6748c4b0976))) (q (q (w 0x152c2fa89e50b8a 0x3b1a056c6f3069e 0x8402f417981a6 0x7d60ab806a83ab) (w 0x5435b80ad1801 0xd7a056c1d500be 0x16e41c984838436 0x19a471c47c59296)) (q (w 0x3374663873b001a 0xa401584bb03ba 0x1bcc1a787c518ce 0x1cec59b88b08e77) (w 0x17e0ea805f015a 0x5435b869b1ce9 0x1c6c589401580be 0x38ac625405f9572)))))))))) (q (q (q (q (q (w 0x756138835a815b 0x30da39dc16d06b5 0xec406c47c59572 0xa9c0bd8349069a) (w 0x5443de42a78002 0x27b43d887cb104a 0x1f963a187768f7b 0x68c0c4818718ed)) (q (w 0x29ce37a8970922b 0x30a2589c59319a5 0x1ec4412852309f6 0x55c2f185e50c92) (w 0xf2c1724825942a 0x544834b378636 0x21244cb885a802b 0x44c15f4b93908e))) (q (q (w 0x19ac0c84b998222 0x30a62f187689837 0x1902633c1bd1c2d 0x5a43e64c77903e) (w 0x31e62cb832d00f2 0x34b265cc4bb1291 0x164c2b74cd38a96 0x35e610d8ce49a5b)) (q (w 0x36a6cececf0019 0x334a06dc21b1af2 0x1e4c00a4d7980f6 0x1e146e385cc9c07) (w 0x17340438c329b8f 0x3403780ed00b2 0x1d5433586690976 0x3a646b082250c12)))) (q (q (q (w 0x380c35b8d61122a 0x1bc0064915802a 0x19ac0d182c31867 0x35846bf8225074e) (w 0x19ac0d18e989c23 0x1b8c69882c29c2f 0x384408c811b1c2e 0x22ba708cd610e2e)) (q (w 0x384270fc8c3132e 0x1adc7018015122a 0x38462d0849e922b 0x1b946e38c6d15e6) (w 0x1d5433586690976 0x5438b82250c12 0x1adc00c8d61069e 0x29146364e398e8e))) (q (q (w 0x16dc1628a458676 0x3dcc37186e11a62 0x38e408c811b1c2e 0x5438b86b7122a) (w 0x31b248ace031ac2 0x8846e381271b52 0x1d5433584bb0dca 0x358438b82250c12)) (q (w 0x36a408d81f69b53 0x36a652688da83ef 0x7dc70bceef1209 0x173c00a89150d76) (w 0x1e2c3ca88e31c06 0x2d3c06d41f7802a 0x2f2c01680db9986 0xd3c00a87170d76))))) (q (q (q (w 0x360c016491583ee 0x245271cc34f1b07 0x24560fb8e3903e6 0x3b6c1118ecf174d) (w 0x301c6018c5d07ca 0x2454014802701ca 0x24560fb80150e2e 0x2e6c5d3ce491ddd)) (q (w 0x301e5d38f129737 0x340378837062e 0x54701878b0cd2 0xe431985c69c7f) (w 0x130c006855303f6 0x3154121824103f7 0x3a067b986e30dc2 0xb45a789151c7e))) (q (q (w 0xd3c0fb86bb1796 0xb025e5c0150e2e 0x38fe19686691866 0x1b8462a824303f5) (w 0x68471f8f730dc6 0x3aba0fdc717169e 0xe9c3aa84bb1e56 0x2f2c0fd8225005a)) (w 0x24540fb80150f16 0x3f7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2804229396314603143186),(9,213307940339721),(10,1144050660432199899),(16,16979583071),(17,562985691710423069),(18,224855228514332),(24,222656339492894),(37,68725651382341),(47,1058456974851940508),(49,292763114783580182),(52,210472778704296257388619669522),(64,65289853518029061671288978),(86,8634067138824910356628),(92,855784545655660693),(95,71939757223190508518989970),(109,589330793994154389097911066797),(115,873801142920011931),(122,1270046982970499095),(126,382841706615603229),(138,66801121355896757796634760),(146,8523096095),(147,1148547112294277310),(148,1270064574820999191),(150,698225990808482368784529850389),(169,4685765759488022167590),(176,842274297536159913),(181,68010047216050380687458440),(182,113262651236539),(188,698093680531562549),(190,1315105519970877477),(193,1342132618984276011),(204,98531217803721369717325846),(214,4611978786491785912361),(219,23576045938032805247467550),(221,413832209414329425122460071603082866532360),(234,846779546028302490),(238,71335294317890093301997764),(239,36573843294895179458445337),(249,1058448728917385385),(250,683372220534966501408489250834),(251,5030621960437146085675908399268021),(253,337599324978389817211683066330447976038553),(262,737845512822170671365331714087),(263,1342130966160039973),(271,1058459173606678686),(274,9408897947763815579804),(279,810733705035440277),(282,3837197517698202148902),(283,4686035980413936533557),(284,815244452293714068),(299,752698978318256654703172812808),(300,323988030301525040969969259140754234097845),(302,104466155413658),(321,116555145527369),(329,1967626487858455394483502059847705),(339,698225385386242782197497225244),(342,270246767524896803),(376,41210124826677110246065858751696650388),(385,3136216737648679919641),(405,1121502422705283220),(416,2576175537922991572939750506995771),(423,129758010237125),(438,544967994061987881),(439,418867204697006109),(443,292763116193030185),(449,22971952030670855738851356),(452,112163139592379),(453,71335294344912241560207555),(465,1135012671898730676),(466,14228742341),(475,35737819324447),(484,68725651283997),(502,1144019871287689398),(503,1040435979809480854),(508,572025878663045185),(517,106115557154982),(529,314474552489445781036144640044),(537,70730351792736862132076698),(542,50583239761987),(545,97926828689898649003040776),(550,8486511150049094524990),(552,1040451924540219547),(556,6308831299),(571,3579091739247060246597),(577,1058449279075852442),(579,373841653112520734),(585,8633941017688607088734),(587,140203504943294),(589,815246651786821780),(598,314474552046647362073450242092),(600,1058473471284658342),(607,7637866384454172639403),(619,959373384130699413),(636,8523489359),(640,8389304349),(644,114912388505794),(658,257520545269050725036693110792),(670,216059739791394),(671,53881774465043),(675,218259165700130),(676,130306960498860),(701,8670956118423893475523),(702,589330793994154389098380648603),(703,373837805493084198),(730,9371810782839703068731),(733,124259646791883),(735,8080601750274177351850),(752,436900846606229533),(784,69825901322319),(791,1148548761964175519),(794,139653010940122),(796,15772303523),(800,8670969634171584471212),(807,4827795385497719676234708226097333),(833,8523323606392395554974),(841,563009333223759925),(854,68311909709049317496742046),(860,1121513418693992617),(864,38387416644909388329082962),(876,5030517960476306921193488325591202),(878,131407344656581),(905,4095654622004349616158),(925,927847638728401050),(926,4746660793811798592015280780124346),(941,7084387493899240202298),(944,6715371508047794724962),(951,69825498677328),(981,213859441066002),(982,414377900465627161),(983,216058464321554),(984,216059135492124),(985,218257487577106),(986,220456510832658),(987,222655534088210),(988,220457182003228),(989,224855362748446),(990,1967621536098298252972847958163484),(991,27203708975719462916685852),(992,314474553006008669839607316510),(993,217708402933788),(994,1058466319895347356),(995,222656205258780),(996,3186967),(997,213860246470686),(998,65289410679062857581273236),(999,217708537167902),(1000,3186987),(1001,3219733),(1002,7121298999747328417952),(1004,3219787),(1005,152287461081116),(1007,3219805),(1009,153387106943006),(1010,139103859081404),(1011,3186971),(1012,3219739),(1015,29017023774026831604449304),(1016,1139540462862434485),(1017,3318049),(1018,161083554103324),(1019,3252519),(1021,3219821),(1022,17614096474918247351157474233877225490),(1028,51682549882911),(1029,23576414949485369715179550),(1030,68725181423645),(1031,3578961117264002490393),(1033,8781713157803979710639),(1034,117269383594350580626685984),(1036,3252551),(1038,2576175530366135190105703913529388),(1039,1071985919098699949),(1042,20771297059783360642306699126420897817),(1044,240188780256159105771911774238),(1046,1121523314298650777),(1048,1121523315104096440),(1051,828761848514101396),(1052,4612068860133399478297),(1053,959367887847751827),(1054,71939757254721205549359317),(1055,31435871780643096209276969),(1056,756688308402659385),(1066,8486186877131155980343),(1071,864790095776915513),(1072,819747501359702073),(1075,69520614190264056617959496),(1087,981883681323606068),(1091,8634112153374935605300),(1092,9150449850652828827709),(1115,9150422829055064604764),(1128,9298167936027800084552),(1160,138553499222109),(1162,5030621960437146085674808417673397),(1163,9150449851756031451193),(1164,864791196093849657),(1165,105565599555678),(1166,8080633281519486935193),(1167,7859263336088862007444),(1168,65288746528717261354745992),(1169,67103463608385388982788270),(1170,215509513912350),(1171,2877989338365145890834),(1172,31132717844420014532444178),(1173,68312389428000567644946627),(1174,68726725025845),(1175,69826370822199),(1176,869299194237984922),(1177,9408897944465281007823),(1178,139104127639708),(1179,158883859677202),(1180,77077691974570931257827475),(1181,1058450378587398298),(1182,1062978719374139562),(1183,2878034374362090684444),(1184,140203773485214),(1185,71032583247640519694049452),(1186,8781708649255677542556),(1187,626468994619286449688080244892),(1188,139101912670395),(1189,139103053766828),(1190,14698569890),(1191,990912328102068378),(1192,15772475602),(1193,8634062630276407222431),(1194,140202699612334),(1195,23576857711881583510011934),(1196,279253966913945625),(1197,869298094726176922),(1198,999920078253678739),(1199,66499000698568177783922842),(1200,995399983804162202),(1201,4543809454630866704214562509619350),(1202,81919790981202),(1203,999919527356809370),(1204,3800380596242677555223),(1205,1148531167496462494),(1206,140201558532283),(1207,986401580642582683),(1208,8707921669113622519971),(1209,927844339186753694),(1210,131404995747998),(1211,129208120066218),(1212,16040911006),(1213,1071985917487964323),(1214,112163139592373),(1215,562982392772861988),(1216,1121496924677259414),(1217,6912958543),(1218,468430992672702543),(1219,68725987041340),(1220,1121523315305259177),(1221,140203773247646),(1222,1013431976647631002),(1223,869299193969549462),(1224,69825498669118),(1225,1148524020402397338),(1226,8117540287063797637315),(1227,68725651284027),(1228,1121500773102297238),(1229,14227636244),(1230,1139515171880214682),(1231,8523497551),(1232,8523472958),(1233,9371950397727291392174),(1234,8117540287063797637321),(1235,572015983460925478),(1236,16980484252),(1237,495453140528414793),(1238,69825498570784),(1239,113262516822174),(1240,8523620414),(1241,1148521271623344282),(1242,8781695141208057634985),(1243,869297544769233046),(1244,69825901346895),(1245,986392784549527699),(1246,53332488708122),(1247,562984042241630234),(1248,869297544769216676),(1249,69825297129527),(1250,69825498456119),(1251,101167350997015),(1252,69826370871351),(1253,69825498406967),(1254,53332488708128),(1255,69823804902848700724215863),(1256,1148544913740734630),(1257,71939646596776409353797790),(1258,1139516820946329748),(1259,2693476858882863341588),(1260,121510263562434),(1261,70126220951332925597876386),(1262,869299193969500329),(1263,127558852403363),(1264,70126220802705891154796680),(1265,139104127525077),(1266,999920078253891738),(1267,68725651284021),(1268,56631157735497),(1269,1071985916682657955),(1270,213310356422684),(1271,292766415130632228),(1272,544971292999589924),(1273,46733808017433),(1274,572015983460884535),(1275,2398342472750273544217),(1276,213860581916690),(1277,105563922063512),(1278,279255616248537110),(1279,8523726945),(1280,1058459174680486046),(1281,1053968770736341154),(1282,70730351788226115544768659),(1283,1044962120432017571),(1284,8781690634857772146851),(1285,6174711828),(1286,53332488708176),(1287,6174711876),(1288,51682549882905),(1289,12684599388),(1290,436900847075991577),(1291,128658297348243),(1292,1071986469458731210),(1293,123159530414140),(1294,8818602137952919707802),(1295,102266796671027),(1296,67103500542408131735937196),(1297,959370086870974611),(1298,495454789863006281),(1299,68725651234869),(1300,51683153862681),(1301,56630553681942),(1302,69826370871355),(1303,16040058942),(1304,8781695141208057520291),(1305,58337681405927365620793497),(1306,71032767728592055201939643),(1307,959370087072440467),(1308,71032767724088456044175514),(1309,65288783480752204265234568),(1310,270248416993779748),(1311,23576045938027306682605586),(1312,128656686538949),(1313,9298194951023394275410),(1314,5172628537618781781490864282206360),(1315,7084401006900703273116),(1316,71939646596765414036332702),(1317,2398342472750273544230),(1318,7379562422875246526536),(1319,8633941019887496151101),(1320,869295895434485913),(1321,7822248249101095469202),(1322,9371950397727291424942),(1323,923343489412317364),(1324,53331817521184),(1325,4685909893919564898329),(1326,139103053717676),(1327,8707908147868977348784),(1328,554657590089229868143734865940),(1329,8523333663),(1330,8523276319),(1331,68725987065885),(1332,56631157661718),(1333,864793395251372126),(1334,864791192536989755),(1335,1040435979876753577),(1336,128658296758419),(1337,1058466322714157219),(1338,119860995194963),(1339,122609372348567),(1340,123156108107928),(1341,70124486750212318741995656),(1342,824258248618221716),(1343,1058450378654703779),(1344,69826169856094),(1345,7527127368819182772372),(1346,954846689523851287),(1347,68726725288027),(1348,855787295844130979),(1349,60755311598650549368701076),(1350,12080996517),(1351,38552297673968289097303927223939907606),(1352,116560313409685),(1353,8707921672960772366511),(1354,8523206504556082290853),(1355,1008926177526521949),(1356,71031550094847359164178591),(1357,6308978758),(1358,8523571270),(1359,7158192487895150117023),(1360,113263322398919),(1361,1139539913106489500),(1362,69825498431519),(1363,69825498374175),(1364,571987942693027887),(1365,34088551882777),(1366,68725651185693),(1367,68725986730013),(1368,1067481766225600674),(1369,8781713157805590569165),(1370,562980743303954461),(1371,1058450378654703789),(1372,15906726044),(1373,274855031287409714097526390812),(1374,16040943774),(1375,122608164495519),(1376,9408897943914786971846),(1377,70125667467947571359850649),(1378,8781713157805590667471),(1379,71637414930178279128506504),(1380,1035927981531652261),(1381,864793395117137981),(1382,65289410679062857581273238),(1383,9298082356639026282652),(1384,76170591772478738653487284),(1385,3578961118364252413977),(1386,56631157760073),(1387,106115154305177),(1388,918837140468826260),(1389,15168348307),(1390,1148531167496429742),(1391,623989487689483388551901577412),(1392,119855156830301),(1393,123159933067357),(1394,1071984270166769859),(1395,122607761547410),(1396,122605748281490),(1397,15772328131),(1398,129208254480586),(1399,139653010940079),(1400,69825297080375),(1401,126458804101314),(1402,15504007314),(1403,8486367065098930667583),(1404,123158188703871),(1405,122607761555607),(1406,1071983720075436230),(1407,846777347407642777),(1408,1071985919098699932),(1409,8781708649255543267484),(1410,1071983718196175011),(1411,9371954915616207380573),(1412,4464440855001540362265),(1413,51681744576537),(1414,959372835851509917),(1415,8781713147908308115632),(1416,8560293671679284551816),(1417,8117526774615043907737),(1418,279255616248537126),(1419,139653010899039),(1420,105565599555647),(1421,6308978710),(1422,32039412254177979615526942),(1423,98967321780281),(1424,1906771832616264286537480967405586),(1425,15034171487),(1426,21104029974469335514477812982061695000),(1427,38386272807148185243189276),(1428,8560329705973391835302),(1429,62266837902639098355761298),(1430,240184851173444856839588266012),(1431,4685954937063872061481),(1432,68725584338964),(1433,563003286044123209),(1434,1058466323251175625),(1435,7121285486198861906070),(1436,109962438058089),(1437,69825297129531),(1438,213860716535842),(1439,240186060172929849473479458841),(1440,129208187412678),(1441,128657827389637),(1442,11476992165),(1443,2804103279580172009500),(1444,3578961118364319547423),(1445,3578961116714783645727),(1446,6308929558),(1447,1071986469458256035),(1448,69825498677327),(1449,50583239565331),(1450,1967604204936899590316472741904412),(1451,45084607799346),(1452,31435871780643095672332324),(1453,9371810782839703584831),(1454,71938096854073946102120617),(1455,102266125508775),(1456,1967604204936641326886743726850066),(1457,8634085102639039438944),(1458,69825498619926),(1459,1866192156918382974767007470419986),(1460,8523669583),(1461,7449755727),(1462,155585995964444),(1463,53332488478751),(1464,6308454419),(1465,490950638600290332),(1466,846777897163530409),(1467,1008898684031033397),(1468,6308405267),(1469,10256813081834014621720),(1470,29017651170518961221894172),(1471,23576414872910430543773720),(1472,563003285842649141),(1473,4464548950739855573017),(1474,37782510824075525962006553),(1475,1008921229322182856),(1476,8707921670763829551291),(1477,38388006895683750760767516),(1478,986394981894971547),(1479,66498779238544706291056787),(1480,67103463621896187059593390),(1481,9298023806542851833880),(1482,562984042241605677),(1483,252230718942634004),(1484,101167217778845),(1485,41875347376094907633344862669685375032),(1486,631420150387336677060953809086),(1487,986394981894955163),(1488,98966449619093),(1489,855785096552505507),(1490,8781690634857772146863),(1491,1008922877649961085),(1492,2576106208444534757723646439161880),(1493,92367097372725),(1494,15168397525),(1495,990912328639266975),(1496,1022439721631121555),(1497,129208120205525),(1498,71032583252144118314819770),(1499,71939646596776409353871506),(1500,129206710714514),(1501,4685738737890257944601),(1502,15168397459),(1503,7600914342914192294043),(1504,1135019818925662394),(1505,117112149917858),(1506,6308929606),(1507,2039932),(1508,6308798531),(1510,1144037464950333535),(1511,1144037462735388731),(1512,50583642480708),(1513,69521499669963305946579012),(1514,837753097467387927),(1515,13624737989),(1516,8117540287063797620936),(1517,113262651236535),(1518,3578961118364051046425),(1519,68723503636517),(1520,4095645589514247020552),(1521,14315236404484656144428),(1522,68725986779165),(1523,1121523315103957145),(1524,495453140528382022),(1525,495453140528382025),(1526,58830784970802),(1527,954873079078223943),(1528,13624737991),(1529,1013430327178862740),(1530,423388948615307290),(1531,14630772831),(1532,69826371084367),(1533,9371517981235704406057),(1534,105565331120222),(1535,1058473471284887718),(1536,126458065911902),(1537,8080592741425252499626),(1538,252231819058339862),(1539,5111781307901206219505943316971688),(1540,4611951761595285520404),(1541,28714792440736857998065692),(1542,1121500773102297254),(1543,1148521271623344298),(1544,445889352217042980),(1545,1143997876691984407),(1546,436892599262306329),(1547,70126184012814281074090120),(1548,8560302678878136615048),(1549,1058439382061842595),(1550,139101912670389),(1551,3800349060048760324114),(1552,70126184012815930005946504),(1553,138554371817629),(1554,959370087072440473),(1555,1787965339641069591),(1556,68726725288013),(1557,1008928924963709084),(1558,990912328840634522),(1559,554662426678488025538321612936),(1560,8560158546095726952584),(1561,873797844385079445),(1562,1004406083547381919),(1563,1062978719373877406),(1564,139103993299132),(1565,68726724976693),(1566,5704753181),(1567,5704917069),(1568,69825498406943),(1569,869299194237984938),(1570,4611951759945816686618),(1571,12175256455500821782597),(1572,56826413027560087198777407),(1573,990912328840544404),(1574,7416419876731041923225),(1575,571987942693027871),(1576,1751970081485447198),(1577,1121523315305283753),(1579,69824491937865),(1580,579413671530262612657850040474),(1581,4611978786491785977904),(1582,1148547110146531482),(1583,9372022455321329320094),(1584,4058752127208774164559),(1585,1058450378587496602),(1586,68725584339004),(1587,58337459986447837324140680),(1588,104465886789671),(1589,1035932928931324066),(1590,140203370725566),(1591,855787295844196525),(1592,68725986992196),(1593,6510305302),(1594,8523571262),(1595,589330491430671611160809783483),(1596,8301940156211544694937),(1597,1513279300227965004),(1598,8523571222),(1599,1071986469257216049),(1600,1071986469256175665),(1601,69826169856062),(1602,68725584175133),(1603,104465886920727),(1604,6510305350),(1605,56631359135817),(1606,1071983720075288745),(1607,10403119255),(1608,1062978720179380399),(1609,252231817850200084),(1610,1040437629345521833),(1611,8523409182484178960520),(1612,1148547113099509926),(1613,9187325324954648723604),(1614,102266259726501),(1615,851282594758877330),(1616,981897982089142466),(1617,64382716206256697879199880),(1618,65592084932391524614971538),(1619,8523726939),(1620,130305551278274),(1621,995399983804268701),(1622,7822369847941442863256),(1623,490950638130528284),(1624,1787975785739903027),(1625,1049442078881562788),(1626,29319956425899265936031800),(1627,37782510959185164251922488),(1628,9335110967619613073595),(1629,8781695141208057569449),(1630,127008761045161),(1631,98532140231007493773918274),(1632,1067465274222354596),(1633,112162871140533),(1634,918837140670292132),(1635,1062978718233223331),(1636,8486331036854419472534),(1637,128658296528990),(1638,1139515171880214698),(1639,6863008519275973943350),(1640,70428009625833667906863261),(1641,8117553797862075342996),(1642,57430913249739798144680103),(1643,130307363242181),(1644,124808261599429),(1645,4706088535477877643381044008992904),(1646,990912328102273171),(1647,124808798503109),(1648,74961665934850261261656211),(1649,304928894237698004548296326711805285138568),(1650,986391685037899923),(1651,490928097672495149),(1652,1058467972988494019),(1653,571992890495352857),(1654,41875185104438074080731194292605976723),(1655,68726725025851),(1656,574474002033296809600184819878),(1657,3136216739298148646937),(1658,69826370789423),(1659,15168397507),(1660,1071985919097937995),(1661,1148520721666203798),(1662,562996688169050185),(1663,8486367067297819705436),(1664,121509726486677),(1665,68725181521949),(1666,51682549948447),(1667,69825297268767),(1668,29017651170518961221894165),(1669,1071985918628880557),(1670,69825901322313),(1671,8707921661966058504338),(1672,563003285440045115),(1673,572010485097439287),(1674,94569275646117),(1675,68310950410805689481216163),(1676,59929893904416),(1677,490928097269751840),(1678,68726725288021),(1679,878300893853974677),(1680,252231819259592726),(1681,7859218298442515480729),(1682,292766415130648598),(1683,855785096552456355),(1684,959370086870974617),(1685,8781713157805590405283),(1686,8117526774615044030617),(1687,1139540462862295221),(1688,94569476980901),(1689,959366237774971033),(1690,69825901371471),(1691,810737553594581141),(1692,1148520721666203814),(1693,8264979113517005930588),(1694,572025878663094352),(1695,103366442524693),(1696,571989592027619366),(1697,7859258815994681016467),(1698,8560262141533687939208),(1699,131405465313438),(1700,824258248953856148),(1701,70125113957525223174865049),(1702,70126220951329077441519782),(1703,70125667485961969869537416),(1704,574473699432992604957456220296),(1705,9298023808193998979221),(1706,855785096552505513),(1707,1040435979809579158),(1708,9298167940976408666268),(1709,4612122903329330618393),(1710,554655172902200414873576251444),(1711,102265051635863),(1712,1135030266232471725),(1713,67103463608383188885553298),(1714,7084410014100092207255),(1715,1053963822665654466),(1716,67103463590368790980288686),(1717,314468810276265557482871078942),(1718,8781695141208057634991),(1719,70126220762172394527023240),(1720,864788446912536744),(1721,873787398823288983),(1722,123159329726664),(1723,1139540462862295213),(1724,8117553797862075375769),(1725,8781713156155115036847),(1726,129206911778962),(1727,8707921669112951423148),(1728,68726725238869),(1729,584378731531775499892751171740),(1730,1148544913472209071),(1731,107212988154007),(1732,7600959387705820774551),(1733,9187550532427431878822),(1734,119860459299015),(1735,463924642588319785),(1736,860289794953273506),(1737,71939794188730202729169068),(1738,71335294344902343740719266),(1739,684600475983249473),(1740,8634112159975964926046),(1741,123709890928812),(1742,66499000626510033117790366),(1743,869298094323507353),(1744,1067454278904684692),(1745,9298154414233064259749),(1746,623988580810597178802177482905),(1747,1067477920552427668),(1748,9298059838640687382600),(1749,1067456477927940244),(1750,7859141737248313286809),(1751,12214247475),(1752,121510733455532),(1753,1144052858447953982),(1754,9408884439712907468966),(1755,127007486189734),(1756,463922443565129759),(1757,105565599031351),(1758,8670956115124821655739),(1759,6577365042),(1760,32946032777861764011687964),(1761,126455112474729),(1762,8117526774615043678355),(1763,631415616472710184243513614498),(1764,626463553862685261213461602450),(1765,4685950432361981526046),(1766,614082641869839596455638401188),(1767,77077802492885442609070226),(1768,959370086870974621),(1769,65893504672012992762839186),(1770,1139510223138218132),(1771,17114718366),(1772,846777897163497635),(1773,1148544913472151727),(1774,864791194214801465),(1775,1139539911093215405),(1776,136901614297225),(1777,120410684801186),(1778,8781708641010212880551),(1779,4612095892728226332698),(1780,1040432681274646678),(1781,5704826902),(1782,71939794188730202393526444),(1783,8781713156155114905769),(1784,8707921676260649328809),(1785,1148548761762881719),(1786,56826302738952798155849876),(1787,8301994215350193037460),(1788,71939646596776409353871518),(1789,4464440851152175808532),(1790,855784546662473897),(1791,1040432131384615062),(1792,1040435979809628329),(1793,1117020816129401051),(1794,103912238227547),(1795,869298094726373530),(1796,1040440376715141278),(1797,9371954865034578108441),(1798,927846539149631662),(1799,113262516986039),(1800,5030592242923957305944472466686088),(1801,7010591510957521100953),(1802,1148518521434792083),(1803,138551351525468),(1804,8117526774614708134039),(1805,855784546259771542),(1806,14351828114618972332050),(1807,8265006138413305036892),(1808,6936804533563641110676),(1809,1148547113099706558),(1810,574472490285780533497394913416),(1811,544758000333977049433251422258),(1812,70730278001252019864117402),(1813,8634067138824910708890),(1814,8523265057948307865736),(1815,3948071662766516461609),(1816,12215083159),(1817,9371810785588482990238),(1818,102815747006615),(1819,71939757254719004244091050),(1820,71335294376437438951555228),(1821,32946106618881253572853788),(1822,32946217245302501107204124),(1823,71032767539413380444209305),(1824,1058466322579832990),(1825,8265006104876052815936),(1826,66196215769284165007417492),(1827,1053968769528283263),(1828,123159530414173),(1829,7084387493894475366438),(1830,64080005230591513344573586),(1831,15033426015),(1832,17047486559),(1833,15503868067),(1834,71032583247640517277892755),(1835,17047478463),(1836,17047486526),(1837,17047486655),(1838,15705358435),(1839,1035951068121186399),(1840,1144052858850607199),(1841,1121499673456353444),(1842,105561639608375),(1843,17046552638),(1844,17047609406),(1845,614076294935477124259111960726),(1846,128658296529007),(1847,589329885639389040764133908645),(1848,1144042963649167546),(1849,8302025745497400500383),(1850,1053968770064703592),(1851,959372836119945369),(1852,17047478334),(1853,9408830389920309264538),(1854,7822257256849300242490),(1855,869298094457921700),(1856,42373970163508593819890832352052879522),(1857,495454789863006246),(1858,837738254328832026),(1862,1144037463138140328),(1863,1008908582387703861),(1864,7637816842660053696670),(1865,9371810749850529398843),(1866,6715425557287683899412),(1867,6863004037123065208978),(1868,121508182917277),(1869,105565196886077),(1871,102265185853589),(1872,7121267470700773654676),(1873,9408830389920309264546),(1875,986394983572717723),(1876,8117553791814291906722),(1878,5172598827662338803228568406573214),(1879,846776247090618516),(1880,41874738836952595795633343026619949204),(1881,1144042963649233000),(1882,8486340043501166444638),(1883,113263121064133),(1884,102263104979009),(1885,959373385405841557),(1886,66498890031626629506572450),(1887,100067638714425),(1888,106663500767381),(1889,111613651992722),(1890,869298094457921684),(1891,292768064599400474),(1892,74960263815616336570581018),(1893,918840439003709588),(1894,123709890977964),(1895,8117553783566612283539),(1896,67103500542408131735937186),(1897,9371954898027645567102),(1898,67103500542399335240056991),(1899,100065759666233),(1900,139650460467310),(1902,8634085149369223168093),(1903,8670969634721742938274),(1904,71939277558298949392384158),(1905,8707921672961711890605),(1906,623989486729964415757398294588),(1907,8634112156675551232155),(1908,7748506298356499398804),(1909,918840439205175444),(1910,9298023808193998921884),(1911,105565599539292),(1912,77077691956549934269186206),(1913,864790092890742843),(1914,8707921669111542005918),(1915,7748506314299954946196),(1916,124259109716130),(1917,98964435861569),(1918,105565196886108),(1919,8707723493685574607012),(1920,1121524414011711682),(1921,8265096208206829166646),(1922,105565600006207),(1923,1062978719843958959),(1924,138553499222084),(1925,5172598827662707738110042127712429),(1926,5172593875297977033331635819888798),(1927,959373384130732181),(1928,9298194964216057405525),(1929,623996741687014832859635843196),(1930,1013432526403387566),(1931,614076294640320205283031974036),(1932,855786745148760218),(1933,8191340772507579359426),(1934,139653682086111),(1935,8228243272802927886523),(1936,7822284278442500808763),(1937,9371900852631214473310),(1938,122608030015637),(1939,9371783728252764823613),(1940,623992506646229526376895414325),(1941,8117553796212875280533),(1942,8633923006041897058458),(1943,7859231816388424515733),(1944,16912187452),(1945,382851052867067929),(1946,855784546259722390),(1947,8486403093893734875190),(1948,986399931912011934),(1949,1135012671697354844),(1951,846777347407683748),(1952,1008908579635978298),(1953,8264979084377934274623),(1956,9408830389920308936850),(1957,139652204838995),(1958,990912328102043799),(1959,8302025742199402438809),(1960,9298167936026860560442),(1961,106663500800151),(1962,927842140230459543),(1963,864793395117138012),(1964,8670929096825860694165),(1965,9187424405246566531220),(1966,614085967448973810198726082741),(1967,113811936993429),(1968,70730278001253668527489173),(1969,1040435979876753583),(1970,8117553799512148492474),(1971,128658297323647),(1972,139653682086112),(1973,15503868050),(1975,105565331120191),(1976,959372836052836505),(1977,1062978719844098255),(1979,76170517976494144914677907),(1980,8191345281054673428652),(1981,8080633278769701159069),(1982,589325654989379256912983703718),(1983,77077618178586885462917307),(1984,623987975572856566946932818075),(1985,579422437386238531228627591315),(1986,999919528095088794),(1987,986405430275440794),(1988,1067457577909444781),(1992,918840439406518426),(1993,1013430326977274009),(1994,810731503931039785),(1995,562984042241630250),(1998,15168397474),(1999,8191349784655307554973),(2000,495453140528185411),(2001,6936804533563037032601),(2002,873798943896707223),(2003,8117553797861740028051),(2004,927847638459932822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38421d3c6331da9 0x546368af30e8e 0xf9c4308b9a9797 0x2f2c1d383ab0072) (w 0xd3c3aa86691266 0x1e2c701891503ee 0x6400a8717169e 0x2d3c7404b9b8d76)) (q (w 0x6cc59f4c558e2e 0x1414451885b11f6 0x2b5472486790262 0x234422e8a2b1356) (w 0x2132098ce171e22 0x4c447088bf1706 0x94c1f38eff06c6 0x8ac1d583a70072))) (q (q (w 0xd8c50d89048263 0x18cc01c821504a2 0x684148813118da 0x19a45cd89330d6e) (w 0x2d3c62a86570eaa 0x7ec48a81f70e2e 0x1a6c00a878b1c06 0x4c60fb834f1b06)) (q (w 0x182c0438b4d11c5 0x3408685c700b2 0x9c0d180790586 0x1cc1f38f1683f7) (w 0x2f2c1d3800d0072 0x5435d81fb0032 0x7ac71f80a283f7 0xa2c3c2827b1bfa)))) (q (q (q (w 0x16431986df0072 0x1cc07185c70b96 0x19ac49981fb001a 0x380c00a87170eaa) (w 0x9c6bf81f7069e 0x3c4a0f5c9150262 0x29f460341fb9dde 0x2454701878b00f2)) (q (w 0x1c5c0f586e31a62 0x14160988027002a 0x1aec0138d911795 0x29145294b3f8032) (w 0x2cfc0038c370c66 0xd3c7018d310a0a 0x245409880271afe 0x1c5c0f586e31ee6))) (q (q (w 0x2fbc47241eb802a 0x182c0438b4d0b12 0x344a685c700b2 0x67411c4505973e) (w 0x9c6bf80790a0a 0x340398504948b 0x2cfe4888a0a8a0b 0x2cfc70b85591e11)) (q (w 0x22ac5c2884c8ab3 0x156447488e1117e 0x294c63682e90756 0x1c0ce8c370c66) (w 0x7ac35b8a450a0a 0x245409880271afe 0x7dc70180150f16 0x7ae2a8857a8263))))) (q (q (q (q (w 0x4c600a87950261 0x7de46d88d11499 0x3bc2098c7430261 0x15d470a83e7091e) (w 0x3441d80770676 0x543c28c6b176a 0x141635d891d0a96 0xd3c28281271e15)) (q (w 0x1d1c00a8717169e 0x18cc2618d0e8a0b 0x24cc7d382591e56 0x2cd42a587170aee) (w 0x2cd438b80db0a0a 0x5409886bb069e 0x966668802c81b7 0x2cd412c879501b5))) (q (q (w 0x36e09880150d76 0xb0c282c0771af9 0x22e22acc1a1169e 0x37743b688a313fa) (w 0x8e46a480870756 0x16f403b8059092e 0x24f4372800d0b6e 0x173c2ac83630486)) (q (w 0x1c5c5a7854b0f16 0x193c7ae81a103e6 0x152c38b802d03e6 0xac2f98e388473) (w 0x1adc1a780150472 0x15660138f7a8473 0x36c2ac87950471 0x1d0c00a8131069e)))) (q (q (q (w 0x25b451a8c6c81b7 0x86c37186e50982 0x8e600a81318e2e 0x31b40068ed51ca9) (w 0x8544aa857b99d2 0x1c5c5a781a51966 0x1e4c6b082390746 0x193e00a878b002a)) (q (w 0x31b44b684c112cd 0x1e146de48d1802a 0x23441f28c36922b 0xb4072891518da) (w 0x371c7bf4915802a 0x25c411286e50eaa 0x1c5c48a80290976 0x24567668ad1002a))) (q (q (w 0x259e61b83e51275 0x18c43c28a0106c1 0x544b388d10c66 0x193c48a8e3901ca) (w 0x193e00a878b01b6 0x16ee33585bb0dc1 0x193c3c989111e75 0x543c5801501b6)) (q (w 0x3392327c0150f2a 0x23463aa80ed1472 0x2b4400685530eae 0x1e1461b8b891b3a) (w 0x24563c983e307ca 0x259e110895518d9 0xd824b8cad106b2 0x25c471c80e512ce)))))) (q (q (q (q (q (w 0x543c98131122a 0x1e5400a878b01b6 0xb4444d4131802a 0x3bd41f38917143e) (w 0x46402c80870286 0x154c25d85bd005a 0x2ed40068d931b22 0xeac38b8d610b76)) (q (w 0x2e4c4ac889a8b77 0x24144bf8d5c922b 0x7e406489151ea2 0x5c4128859d0326) (w 0x2a440718d5f005a 0xf9c2e38917143e 0x15ec006894d04e2 0x7741d583a3074e))) (q (q (w 0x16ec6748747069e 0x4c43c587930e92 0x1e1406d864f0d6e 0x3bcc15741f9802a) (w 0x2cfc474887d1156 0x47448b8a1f00b6 0x15f409c83e9044a 0x7e461b866b169e)) (q (w 0x1e142dd81dd19d2 0xe8c3a3834f0e2e 0x543c981310f16 0x130c1c541f981b6) (w 0x2b5447442258cd2 0x39247ab438b9212 0x7e4636860b0716 0x543c5879303ee)))) (q (q (q (w 0x4c432786b701b6 0x7de2e78e168263 0x4c600a87950261 0x89449986331a1d) (w 0x8e46d889431272 0x7e6098854b002a 0x123c2e6804f0ae9 0x152c1a78ac10982)) (q (w 0xfa47ab8f128473 0x2ed400682390072 0x32cc10a85cf0e8e 0x1adc38b8b4f034a) (w 0x1e2c06d81f90746 0x31b40988db1002a 0x3a7c6254239802a 0x171c1d3c57d0717))) (q (q (w 0x5438b823919d2 0x2cd40fc854b069e 0x18c475642398262 0x854659448f8c66) (w 0x4742c981728af7 0xb407180750ae2 0x2cd42a5800d0af6 0x69424782250072)) (q (w 0x8e43188633186e 0x1e4c098834f0d6e 0x1e2c06d81f90746 0x173c7774239802a) (w 0x1e2c48281f90b77 0x7741d3464f802a 0x1c5c3278ce90b8e 0x4c42a5834f002a))))) (q (q (q (q (w 0x39ba1d3c1f90e8e 0x15ee3a4857b042a 0x15ec01680751895 0x8940ee8039001a) (w 0x18cc3c28c37091e 0x8e435d83a70c62 0x1e2c3a381f90746 0xd3c06d80150e2e)) (q (w 0x36e00a87950262 0x4c643b892d114d 0x4c60988ef30ed5 0x27ac00641f9920a) (w 0x1d0c06d423987c6 0xeac742888281b7 0x4fc63643a798da 0x279406983a6891f))) (q (q (w 0x3b1c1d58c6c874f 0xe9c46688b91116 0x24121d3c9e501a6 0x7dc1d3857b974e) (w 0xe9e00a878b0f26 0x54327c78b03ed 0x24560ab8c9290ef 0x27947d3848f01dd)) (q (w 0x543a1834f0ab2 0x1e4c2bd8877074e 0x24921d3c0150f16 0x1bbc3d887070e12) (w 0xc045a58aaf17d6 0x22c447a88831202 0x137446a88ff118a 0x27e2247ceef0262)))) (q (q (q (w 0x6544f6875316f2 0x2abc2f1829b055e 0x220c1b6836513e2 0x21bc46288b111ea) (w 0x1a6c24786b710be 0x20921b6ceef1cba 0x24044298cef0dde 0x23fc46288b111ea)) (q (w 0xdb47ae8475123a 0x397434d8eef0b9e 0x36c3a1834f0f26 0x152c00a83a70c16) (w 0x15ec00a878b120a 0xdb600a878b0f26 0x23141d3ccef1161 0x121a43bc6eb091f))) (q (q (w 0xd945a58753055a 0x23fa156c29b0602 0x3bf448242838506 0x216a48bc78b090f) (w 0x233447d88a3122a 0x226c48a885292b3 0x16c4b3c8c511ea 0x3cfc174832d12e3)) (q (w 0x684661816115b2 0xdb46d885f3122e 0x173c35d80150f26 0x1da411e8aba922f) (w 0x10fc4d586150c22 0x3c24141876d1a06 0x241447188c511ea 0x245c48088ff11aa))))))) (q (q (q (q (q (q (w 0x36c72e869b0b9e 0xa0e00a878b0f26 0x1f2c2f186ef13d9 0x24b455787090e0e) (w 0x226c4d583b713ce 0x241446288f51106 0x397448088ff11aa 0x1ce46f9879301b6)) (q (w 0x543c5869b06da 0x10fe76e890c876f 0x1d4a48bc54b1eb9 0x14e45158679059a) (w 0x2354471889b08ba 0xa0c1db891711fe 0x1e4c06d8e5d0d36 0x1ce46f98743069e))) (q (q (w 0x20fa141c01506da 0x21bc441889b0532 0x217c72e82cd91fe 0x1ce406d869b1be6) (w 0xa0c35b801506da 0xb040cf8db0876f 0x21844b88c4b106e 0xd3c3c9891d0676)) (q (w 0x1adc39c8df30e86 0x340c37687bc907f 0x1db43b48b6b046a 0xc2c71781b10a72) (w 0x23d472487611136 0x21bc48288e3118a 0xedc41f890111fe 0x37cc14184750d6e)))) (q (q (q (w 0xdb406d8e5d0d36 0x543c587390f26 0x373c00484c68507 0xea413785cb0052) (w 0xd6c1b080391b62 0xede2a58bbf04ba 0x19e23b0c9290cf1 0x1164534870712d2)) (q (w 0x235444d89ab08ba 0x1aec1db890111fe 0xede72e80150d36 0xa7c33c845f0f65) (w 0x2e45cb82af0356 0x214c2c9857100b6 0x1bb42e787c3104a 0x24b44f38a670dde))) (q (q (w 0x231447a888306f2 0x182c47f886f120a 0xb3442f84750a96 0xedc35b885f1202) (w 0xdb406d8e5d0d36 0x1d0c1a787390f26 0x18cc318860b0f16 0xb3600a82830f0a)) (q (w 0xede4828e49090d 0x543c58793059a 0x9646618c6e859b 0xe478f8f5d09e6) (w 0x152c3ab8f0d086a 0x1d0c1a787470f26 0x543c286330c62 0x134c11e87bc84b3))))) (q (q (q (q (w 0x19143b68769130a 0x392471785391a06 0x238c46288f51e12 0x240448288ff10de) (w 0x96460084750d6e 0x1e4c141860b059a 0x397400a869b0f16 0x29a206dc36d01b6)) (q (w 0x15144b489290c2a 0x96615087530a86 0x5600a879501b5 0x240a06dcab91ee5) (w 0x130463b4015802a 0x36c7cf89328507 0x3c7c49c42cd8982 0x255439283e3017e))) (q (q (w 0xdb61c589e4817f 0x2794625813f1d3d 0x1aee27185cc8717 0x20964728f1119fd) (w 0x3441fc5531eed 0xa3c209491787ca 0x25a61938eea9273 0x25c609c8143019d)) (q (w 0x3cfa4bfc72d1589 0xc0446249fd8342 0x4843fe4a019106 0x4861fd83fd04aa) (w 0x3a423fec3e70f0d 0x24544234a39806a 0x245645788a7111e 0x215e47c815710ad)))) (q (q (q (w 0x241a522c513098d 0x221c4464a4d9cda 0x2d60ab80b4910f 0x1d5c66486691d81) (w 0x2a4618c86391eb6 0xb0a560c1850019 0x20da562c2470492 0x16342b74ad59d82)) (q (w 0x2ee259fc54b0bda 0x288c0064b4b9446 0x214c1d98ad296d7 0x22c4441890711ea) (w 0x29142e64b85918a 0x21ba522c0090aa6 0x259415f46a18d42 0x42c04149658ea2))) (q (q (w 0x1e8c70b4083809e 0x1d8a5c4c9051c92 0xbb4424459b8b36 0x1e845c442ed85d6) (w 0xa8417989f69713 0x47409c817293ef 0x3c1c64e86e6823b 0xbb417988429737)) (q (w 0x27e62a289f8977f 0x2e225e5c7e701b1 0x215444e4b898f32 0x22763098a8090ab) (w 0x2fae38481b51d05 0x2fbe30a81510c8d 0x352a1d8c3b11691 0x93c2a44b498666)))))) (q (q (q (q (q (w 0x109e2138ca08a93 0x12fa266c4cd188d 0x145423644bf806e 0x2efe1fb8bbe9803) (w 0x2c0a2dac33f0b69 0xc145cb4b038cd6 0x301e2a78d42972f 0x3712504c6671411)) (q (w 0x2ed46744c478a9e 0x311614d8c44976b 0x17a11cc72f0471 0x17dc6bc405f804e) (w 0x31ae32c8e2e98ab 0x3d8263bc1471da9 0xac5414ca18ada 0xb3631882cc9507))) (q (q (w 0x3ca5fdc77917f5 0x164c67140f39b92 0x338e0768cec99a3 0x379a39ec73d0add) (w 0xe646cf4ced8a76 0x343e31f8b7699ff 0x3ca0efc6a303bd 0x5c66840f3800e)) (q (w 0x1cf62a5873c99a3 0x2b0a3e0c70d0f81 0x240a561c5970a66 0x37f45484b899712) (w 0x33bc72187689a63 0x1d4c50989649a87 0x80c13481d69a93 0x1acc2cd4d4b840e)))) (q (q (q (w 0x35763348cf68b37 0xbae1dc82eb046d 0x1df41d5870313d5 0xc8c0e94d798f02) (w 0x326bec2e105ce 0x130438c8d5d12f6 0xede3cc83b69aff 0x1ba26c1c3570dc9)) (q (w 0x88411c86690986 0x130c6b442398e5e 0xcc31989170e5f 0x31726c8c0eb1276) (w 0xe411cc23901da 0xe41f28d9098bb 0x285e50b8bbc9b3b 0x89a6cfc45f1f41))) (q (q (w 0x364401c4dc584ba 0xd726c8c239024e 0x35740064dc78b7a 0x1d5c6ae8de29b93) (w 0x12ec68082be9b9f 0x250c41f85cd06a2 0x330a4a1c0ed0aa6 0x88471b4d018976)) (q (w 0x25c02c471b8e36 0x2bec6714de380de 0x338e076855300b2 0xaec6728abf1285) (w 0x154c01a8de319c6 0x271444a494381da 0x2afe47088bf11d6 0x379e1ef809d1331))))) (q (q (q (q (w 0x1d2c1a881e51819 0x2af435a85491dea 0x13042e6850b1d9e 0x37f66f3803901da) (w 0x3b043a581e51301 0x37f467282bf0daa 0x2af435a832f0cd2 0x1d5426085cd0a16)) (q (w 0x1b566f3803901da 0x3b0437283511331 0x1b5473182c10a92 0x19a401c8ecf0982) (w 0x1b566f38abd065e 0x3436a83dd1a61 0x19a43aa87591712 0x23ac4e188948dab))) (q (q (w 0x173c3058a0b117e 0x1bd425d81dd0b9a 0x331402d852f0932 0x250c671859f1a96) (w 0x7cc3aa80351bc6 0x3b419786b50ec6 0x1e646e786d51b92 0x7763ac8b89076e)) (q (w 0xaec02c80871699 0x16c50544998eaa 0x2afc24c82c10b3f 0x20fc1ad85cf0c16) (w 0xcbc0ee83f31d9e 0x373c36a8dc901da 0x1d645c483b70f32 0x173425d8c0283bb)))) (q (q (q (w 0x3b40ee8aef0442 0x1d645c481f31b92 0x7766e78755076e 0x1d544688d010b99) (w 0x282c55f449981da 0x28d402d8cdd0b9e 0x1b5624c81471762 0x2afc3ae859f106d)) (q (w 0x173c2a482970e96 0x3b3c12e835b0a16 0x126407683f30072 0x2a446e486d5157a) (w 0xedc6e7875503ba 0x126457787591712 0x1d645c48dcf1b92 0x29cc66141dd876e))) (q (q (w 0x1c6401c80eb06be 0x19ac111871b1c6e 0x12643c781dc8933 0x7763ac8b89076e) (w 0x3da21dbcf790019 0x253a0eec78f03ba 0x1e8c0ee44998982 0x167e6e38ee283bb)) (q (w 0x1dd44a484bb19b9 0x1c6e12783a88dab 0x1d763bb84f31291 0x353a3bac3dd1aa9) (w 0x171a4a1c4a30856 0x20e24a7c5cd1ace 0x205c22048398532 0x2bdc3c04981804a)))))))) (q (q (q (q (q (q (q (w 0x20e444144938926 0x352a41cc89b10a6 0x177c4f34a73834e 0x7560ea835e957f) (w 0x812412c8251211 0x2e261458af78386 0x1cbe01980350e5d 0x257410e8213076d)) (q (w 0x91438d835e876f 0x338e12681a69807 0xa5c11f824906b1 0x1a8635088fe9a03) (w 0x23fc44d8d8f10dd 0x1a8446a4d3191aa 0x355632c86cc8d43 0x7726b3c24519c9))) (q (q (w 0x9247c04d8f8f42 0x371e7be835906c2 0x372655e8ab90dc9 0x1dd26e7c50f0939) (w 0x378e01c87758646 0x379e34885170d29 0x37f6289850f0d1d 0x380e34a8d470d1d)) (q (w 0x238c4838e4f1789 0x38561918a6e9c23 0x17ec49a821b0b3d 0x167e2fc89491296) (w 0x1a440e5818b0b7d 0x16fe6d788828397 0x32495c46b1255 0x252e3cc883f19ee)))) (q (q (q (w 0x258a529c59b14a5 0x294c19880a18142 0x10ca4b1c3a9181a 0x11b44b180290236) (w 0xd840c3818b0d2a 0x1c54075825d06b6 0x2c4ef81cb0072 0x20fc6c786a71296)) (q (w 0x160a4a5c7a30f32 0x1d5c29b8a1b1cc2 0x34544836308ae 0x1c7c6f3868f08d6) (w 0x363c3538af51296 0x1a424a5c799107e 0x258e70189af12ea 0xd7a35dc6bb1409))) (q (q (w 0x143c5044975842e 0x393c3c04a058a26 0x252e72d894a94a7 0x10cc567c029159d) (w 0x1aec4ae4cf795a2 0x1bdc37146bb81da 0x2aac4294daf8436 0x38be4418aab9136)) (q (w 0x1a424a5c7a11295 0xd8271bc26f04e6 0x38e60a38dc59b8a 0x38fe28a85190d1d) (w 0x72c381877d120d 0x3e744ef8039028e 0x182c6c786a71c7e 0x277c01c4e439296))))) (q (q (q (q (w 0x396e0198dc49cab 0x3712731c9bb0019 0x2b447c14e6f87e6 0x2bbc7374ad1959e) (w 0x199c4a58af501da 0x1e846c78e430cc6 0x73c34b4e818f46 0x3a162a4874a9d07)) (q (w 0x35840e3829718b2 0x3b476786971b8a 0x3428a850b0a32 0x19944a5863b15de) (w 0x1a9c72186630cce 0x1e8474087991b1e 0x51c72d4c598f46 0x199c3318c5901d6))) (q (q (w 0x252e6c7894b1c86 0x3166398846b0d1d 0x2312721c3e31b09 0x119c57248399072) (w 0x1d5a740c733001a 0x3a260068e878cca 0xe44b687330395 0x1ccc58241cb8cce)) (q (w 0x2c16005803908da 0x396a745c78f1295 0x3a760758e9187ca 0x380a752c72b0dd1) (w 0x29ba755cdfd085a 0x3ab60e383231a9a 0x32ea76ac46d1c05 0x27dc458472b8e56)))) (q (q (q (w 0x1ba265dc8531136 0x3276dcbd719ae 0x1b92775c1eb1f4e 0x222a76dcbd71db6) (w 0x1c42ba4ad395a6 0x3a9a779c00d1de3 0x130414185cd0cd2 0xa0e2a586310e5a)) (q (w 0x2fb455789f913d9 0x203e407886e9deb 0x3aa2783c3e71aad 0x2bd2784ccd90be6) (w 0x3c363ab8f0b9076 0x2861f280eb0141 0x28c4ae856900b1 0x152c00480ed122e))) (q (q (w 0x3c463c28f1e922f 0x2312789c66508d9 0x55c4294cbb9976 0xe34120835e9e7b) (w 0x1dc57a4f4595b2 0x1a5a7adc7571e8f 0x152c7ad4f61838a 0x3dae0388f6a9eb7)) (q (w 0x3db63328c591ad1 0x3b5631886331da9 0x15bc2d280711d11 0xd72744c54b1896) (w 0x84c14385351d0a 0x3a166d885f30b72 0x3a527b9c379055d 0x1d2a74ac9051d36)))))) (q (q (q (q (q (w 0x3a147444f758a6a 0x72c38e80390f0a 0x1e3c31886330c56 0x28ce0b18a328397) (w 0x3d227bbc0eb04b9 0x2e427bccdfd0cce 0x390c6f983e10e62 0x2e463328c588e63)) (q (w 0xa443a5824f1acd 0x141c287869703a2 0x394c00680ed0b9a 0x316601c854b1b62) (w 0x31642e2895d1ef1 0x1e1c1f280391722 0x72c72187310e3a 0x2f5c7b641cb8a96))) (q (q (w 0x3c22398ce431e36 0x3adc38e8e0315ca 0x1cc431886331caa 0x72e2a581cb17ae) (w 0x15ba398c54b1d0d 0x3d745674b9199c2 0x33741a781d5098e 0x343ca874301da)) (q (w 0x25543c5878f0a96 0x2c1431581cb0e62 0x3c7a398c6330c62 0x3c443984c5987c6) (w 0xb45608cb28e63 0x3428784b31c12 0xd4c1ab8f390072 0x17142e3895d01ca)))) (q (q (q (w 0x24ac01c4cb38a96 0x1d1c770492b8cca 0x1dc7a2467f8cfe 0x19fc2de800d090e) (w 0x17cc4958bad0cce 0xd3c65985cf1b62 0x1e2c1f283d10e86 0x1c743988e4318da)) (q (w 0x72e5d9854b0396 0x19fe45c8ec71199 0x19fc4968c3b114d 0x1d1e6708c4a8e63) (w 0x1a445d9cf130d2d 0x8a2399c733038a 0x172c13d80ef004e 0x8a6004842d0d0a))) (q (q (w 0x1a6450f81ab1c95 0x1e1442f8229174a 0x18cc2a587950e92 0x3d7433286ab0e3a) (w 0x18cc58281cb0a96 0x8a63c7862b0c62 0xd3c7158c2301dd 0x1a1411489028d0b)) (q (w 0x1e2c31981cb0012 0x1d1c39e42298f1e 0x343c7862b0396 0x18c43198b050452) (w 0x1a14654834e8d0b 0x2cb2114c9550452 0x19145f781550a42 0x3bbc47d88cd0c8e))))) (q (q (q (q (w 0x94c3ca86859b52 0x173c6d8822b12aa 0x18ac30581cb0452 0x42406342298f16) (w 0x38c47ae83390b4a 0x10940e7857101de 0x2b943488f2b0b96 0x152c00486651d56)) (q (w 0x139c3a540ef803a 0x9a4744844f1952 0x72c077846d0d2e 0x1e3c3158733160a) (w 0x1c7411480390f2a 0x226a114c6330c62 0x8ac342426985f2 0x1e5411485cf1b62))) (q (q (w 0x182c0e5803904a6 0x1e2c31586330c62 0x1cf61c587868453 0x9423a3c7951c2d) (w 0x1d26147841303ce 0x2f5c1c5871d0f0d 0x8a40e5854b0b8a 0x173c0e587468453)) (q (w 0x2bb2114c2290bea 0x1d0c3714aed8cc6 0x130c2368c9904de 0x2bb6393866315da) (w 0x32f457680ef1da9 0x18cc4aa883d0f2a 0x198c0e5878f0c62 0x742077c2290e4e)))) (q (q (q (w 0xfa43718f850432 0x9d43558743027e 0x11b464c868f135e 0x3bc7118bb5059a) (w 0x1c9c33181cb0a96 0x26bc64c40ef8452 0x33a4711813f08da 0x17b4315898d1266)) (q (w 0x3be2a5822901de 0x23320e5c0e9129d 0x3d5c47d88b915a6 0x1dac48242299726) (w 0xd941808e26907b 0xdc44844ad38536 0x25b41ac4aed910a 0x34c2596c039043a))) (q (q (w 0xac5678b2d14e6 0x9343a54a739cba 0x34c4636c291040e 0x29cc29a8e5d1316) (w 0x30c67d8a73005a 0x169470c807b018a 0x18cc3188c4b0ade 0x3d7407780150f16)) (q (w 0x262e315878f0a96 0x1d2c3c2871b1f11 0x2cb40064a73850e 0xb2659c449159e) (w 0x1e0c659853514e6 0x18ac31986310072 0x3bc3c780150f16 0x3974698478381ca))))))) (q (q (q (q (q (q (w 0xb9c18b8ae894e7 0x1d2c1458a731656 0x63439283e309ce 0x336466b842b0cda) (w 0x152c3c1875712aa 0x1e3c00a86330c62 0x2d0c7158cdd01de 0xab23c1c7951316)) (q (w 0x1bbc48042ad8e0e 0x29c03687dd0f72 0x41402185710b4a 0x3d5c26e8e9500b6) (w 0x155450f81310ea6 0x3dca4c5cf5d1cba 0x220c458829b0602 0x1f245f14b2b918a))) (q (q (w 0x30ec1d880950dde 0x3a6c5348301007a 0x23d446288831162 0x29c48088ff11aa) (w 0x2cac02d85710b4a 0x3d74482898b058e 0x1b0c3a8834c8f93 0xdac5f48cef13d2)) (q (w 0x2314458845d0d3a 0x241447f88d51202 0x152c3e48e2b01a6 0x1e3c315860b01de) (w 0x240c3ca87830f16 0xf8c74246c38f1e 0x1a1431586310e4a 0x1e2c305895504a6)))) (q (q (q (w 0x1b0c6d8822b0b9e 0x3bc3c780150c56 0xf8c3c346858f2a 0x1bac39846c38e4a) (w 0xeac13588830e96 0x34c7ae86c30f0e 0xdc5c38a410b8e 0x1e2c2a586850b8a)) (q (w 0x1c94077878f002a 0x30c10047838f2a 0x15bc3ab8ba1031a 0x23523e4c54b1896) (w 0x66c3e4498b8d3a 0x3d240168a730522 0x375c6f980390966 0x3944ae80ef002a))) (q (q (w 0x17143c185c701d6 0x1e3c2a58f5d0d0a 0x152c34285c517ae 0x222c56988b88337) (w 0x16c5958783919a 0x152c7ae819b1896 0x222a0cdc78f0f16 0xfec453467f8cfe)) (q (w 0x1cc639889bf0ece 0x1a142e28bd70335 0x74063419b8a96 0x66e3ca819a8f93) (w 0x974392872312dd 0x336c6e64a739be6 0x90411f82170036 0x2a0c1ac807d0426))))) (q (q (q (q (w 0x1a1453984871986 0x85e077878f002a 0x2fbc51284f51575 0x235447a80390dda) (w 0x23143b6876906fa 0x241447f898b1202 0x85c1f183e50456 0x17cc6d885cf01de)) (q (w 0x339210bc19b0bea 0x141c3a5823f0492 0x3b435d8a450b9a 0x85e3ca8216948b) (w 0x289433c87090559 0x22e432c869d08ba 0x236c48688cd1116 0x1e547ab890911f6))) (q (q (w 0x17d410b80ef0b9e 0x14844f642ad8336 0x55c772864b06d2 0x36943c38b930756) (w 0x1c1c12c87cb1146 0x19e45f787030e12 0x233447d85cf1356 0x196434e845d1172)) (q (w 0x8ac48488db121a 0x17d410b8685055a 0x3bc0cd8db10be6 0xa440d0820684b3) (w 0x66c2dd8258855b 0x29ca0cdc795042e 0x1e3c481421787c2 0x66e3c9819b04b3)))) (q (q (q (w 0x23fc46a869d1355 0x14860d0820086d3 0x1d82325c23912a9 0x124049874d09f6) (w 0x11644f4847d17d2 0x13ee34e845d14d2 0x3ac2342c31705c1 0x2e44625476180fa)) (q (w 0x1bac61b800d0a96 0x7ac2a587830262 0x8fc3a5447188e2 0x2ae429a87838dca) (w 0x17dc6d885f30b6e 0x3d7462e8470921b 0x24343c586330a96 0x1c5c077878f002a))) (q (q (w 0x11c60cd86310c56 0x7e2512c1311211 0x29ce11281f98dd6 0x27b43f382a70f55) (w 0x1164599803b0476 0x299c61b800d13e2 0x22cc5768a250dd6 0x235c47b88851212)) (q (w 0x28fa01dc5a7118e 0x11f423f851f0156 0xa6c15783b1007a 0x29a4129830106ca) (w 0x222c27d869d08ba 0x236c46680391172 0x8ec5be403d91f6 0x27c418084d506de)))))) (q (q (q (q (q (w 0x22bc4408d3b17a6 0x9f442f84008157 0x1d2c6f887670c86 0x117423e851d1eae) (w 0x4c405586eb0d3a 0xf9c63440ab8d3a 0x21c3a688910cf2 0x117453489e909f6)) (q (w 0x169c34e80ab054f 0x36462240ab8e2e 0x1ee43ff87eb041e 0x178c11d8b790f8e) (w 0x299c6d489f1055e 0xd9414d81310762 0x234c43d88a90602 0x169c12980ab117a))) (q (q (w 0xec01e80390d7a 0x182c2aa864b14e6 0x54486878b0c66 0x18ac38b80ef0f1e) (w 0x11c421c819b0c62 0xf6575819a8077 0x2ae1f380990d09 0x204a107c0ef11fd)) (q (w 0x147402c874b0b82 0x1174534847d010e 0x30dc00680770c16 0x5432583a70dd6) (w 0x83c482803d0e2e 0x1e2c23884390076 0x152c0cd863301de 0x11c421c82a70f1e)))) (q (q (q (w 0x219a153c60b041e 0x15cc2d287610156 0x1bac61b800d00ee 0x192c45e88a919de) (w 0xf438b8015121a 0x1e2c238803b120a 0x18cc3c780ef0c56 0xee2a5819b0c62)) (q (w 0x83c01d869d054d 0x240c31886330072 0x35da01dc7950f1e 0x312a01ec5f50df6) (w 0x2ae2a585c71742 0x1cb4260897b0505 0x83c01e8d9c841f 0x66c01ec6410472))) (q (q (w 0x1e2c482420f8076 0x1bdc148874a8507 0x152c2e68f85170e 0x17cc55c8f74854f) (w 0x9ac78d838b0bee 0xdb21d3c54b176a 0x1e1a238cce91e36 0x66c38b803b074e)) (q (w 0x3bc3c780150072 0x1e5477743a7841e 0x152c1d389330b9e 0xe9e141819b041e) (w 0xce41148071018d 0x1bdc5a7801d001a 0x171c7c282a70b9e 0x4e409f83e90286))))) (q (q (q (q (w 0x152c1d58bb507b6 0xe9c01a803b0f16 0x3bc3c78015041e 0x15f2153c19b0e2e) (w 0x171c25d80df1572 0x1e1a23ecce90b8a 0x66c38b803b054e 0x11fe64e849a854f)) (q (w 0x924123893d16d5 0x2d3c29a874b047e 0x17dc6d885f31572 0xe9c2a5803508fa) (w 0x1e3c38b8015054e 0x3be01d819b01de 0x17b410784710335 0x83e01d80ef0a96))) (q (q (w 0x263410780e91771 0x3bc2f6803b19d2 0x224201dc54b0336 0x2d644c8845016a) (w 0x259a077c6b103fd 0x3294625419b9bba 0x15c2107c54b0ade 0x83a153c0710b26)) (q (w 0x2aaa1d3c0290896 0x11c6441889b1b76 0x23ea24dc467086d 0x134c32244d58c8a) (w 0x10b457944fb89b2 0x15c621a800c8a3f 0x1d5a2e0c4350ead 0x330c596462b831e)))) (q (q (q (w 0x192e50a88cc8c87 0x1bee0ab82f31925 0x245a3a6c3e51eed 0x1d8601d8593000e) (w 0x2aa409c3e318dd 0x2b32433c54b1a5a 0x10b44a7487b8666 0x101415f488b8a1e)) (q (w 0x2e744a983eb12fa 0x21d437d887887d7 0x256237dc8811086 0x246437d89151812) (w 0xf9c70d46fb943e 0x2436433803a9087 0x245601a84c11ac5 0x36aa48bc5931de1))) (q (q (w 0x5c60b49198a92 0x93c1268a22927b 0x288e1458b5c92a7 0x42c2e585c1098d) (w 0x152c10783a71896 0x3a52085c6310076 0x210c735420f8b7e 0x170662c810a874f)) (q (w 0x210e66883390195 0x2e22243c5cf090d 0x3cea512c321002e 0x1e2c2e08a738b9e) (w 0x42e4aa87950216 0x1d2c19c84951475 0xd3c14381c9037a 0x1c6c1d48c2b1b8e))))))))) (q (q (q (q (q (q (q (q (w 0xf8c59680e5043a 0x18cc318878b0f1e 0x6f601d85930e4a 0x32c65180170671) (w 0x164c0de8f648b83 0xec223800d1686 0x3bd20dec10b1c56 0x23d444185bf09ba)) (q (w 0x240441e88ff1dfa 0x1a0c11581c9120a 0xd8c77683a91b8e 0xf8c59680e5043a) (w 0x1c9431986310f16 0x3cd210ece2b02ee 0x87423883a987ce 0x111c00681bd15d2))) (q (q (w 0x6f63ca810b0076 0x7261f381c904f5 0x16e43a383e31e31 0x340de85cf1b62) (w 0xec08584470f16 0x66c481410b92aa 0xae413783588337 0xf8c0cd82e105ce)) (q (w 0xea42b8419b80b6 0x66c7958cbb0eae 0x2474574878f0a96 0x1e540858c4b0076) (w 0x3bbc32588fa8337 0x3bbc26a41bd9726 0x1e540de421d8a3a 0x1e2c0cd85cf18b2)))) (q (q (q (w 0x42c01d891d0c16 0x1c7435486968337 0x18c40cd803889ab 0x1e5419d419b8c66) (w 0x327c74b82bf033a 0x38ac5898ae90752 0x190c650878f0a96 0xec2258447001a)) (q (w 0x6f22b8c6310c66 0x30ac57384951946 0x3b2c0e4834f0e96 0xa1c0cf82111232) (w 0x15c42e785f71b62 0x1c9400686431942 0x18cc318860b0f16 0x66c22584470216))) (q (q (w 0x2b3a085c9550076 0xf8c1ad84c70f2a 0x243c580ed19ba 0x32ec7838a168337) (w 0x18cc01c8c4b009a 0xec08582a70c62 0x122c3a541c98a96 0xa9e1f383a68423)) (q (w 0x18cc01c819b0391 0x7263ca86310216 0xec2a589170379 0x31642e7860b0f16) (w 0x18cc08580390392 0x13520e4c7950c62 0x285c35481cf0422 0x16448c828715f6))))) (q (q (q (q (w 0x24746d885b90aea 0x152c0e48fa700ee 0x42c01c87250076 0x2c3a0e4c6310c66) (w 0x2d0c3928f6503f2 0xb4143819b0f16 0x7242258e2b01c6 0x18cc08580390076)) (q (w 0x1aa400a419b8c62 0x66e3ca819a83f3 0x18cc01c8c5903ed 0x1e540cd878b0c62) (w 0x246410e874a8337 0x173c6d88c59050e 0x182c0fc854b1626 0x18c431980390e4a))) (q (q (w 0x1dc3c7878b0076 0x2c3a108c10b0336 0x38c016828712a6 0x112c7158cdd1eca) (w 0x1e2c10881bc843b 0x87462c85cf0c16 0x7243928b430336 0x42c31886330072)) (q (w 0x2434085c7950076 0x6f608586c28337 0x1e540e4c78b1e75 0x6f60cd81bd0b9e) (w 0x8460b885931085 0xe410ec52d1b9d 0x152c2e285c701d6 0x83e1078902874f)))) (q (q (q (w 0xce402d80a50195 0x14b42538017041e 0x12562c981710072 0x1252263c3e50f0d) (w 0x36c410b85f70f16 0x7e40de8593074e 0xe9e085803b0f1e 0x1aec076821d0b99)) (q (w 0x222c39f849c843b 0xe9c07584c70b9a 0x7e42a58593043a 0xe9e085878f0076) (w 0x1e1c24ac3ab1c5d 0x42c1d38df309ab 0x15c428980388ae3 0x152c2e285c701d6))) (q (q (w 0x8722dcc1bd0216 0x1e2c01d854b0ec2 0x1c8c0508038843b 0x36c410b821d0ae2) (w 0x7e41d385b90bee 0x6f4085878f0076 0x222476440a18f2a 0x87644585cc837b)) (q (w 0x66c2e780a10391 0x66e0e38db48143 0xe21d3c8b7121d 0x1e5405045718396) (w 0x84402d820e8143 0x12542a58b9c841f 0x3ac0728e31041e 0x1e3c3c5854b0b8e)))))) (q (q (q (q (q (w 0x42c6f9803b0142 0x2946018a44841f 0x37cc3c5854b1c62 0x125410884d4892b) (w 0x17dc6d8856d098e 0x42c0fc8df3041e 0xec050844b0f1e 0x1c943918922841f)) (q (w 0x42c2a5820f0dba 0x3284669420f8142 0x84601d80a1041e 0x21e2238c20f08e1) (w 0x2c3c13e873107f6 0x8a409886eb0ece 0x66e0cd857310be 0xb8c17487311105))) (q (q (w 0x3413e8297037e 0x9c61180e30e96 0x6f40cd82291dce 0x11c45ce83ab0cfe) (w 0xdc2968211191e 0x171c52080d3006a 0x42c0fc854b0b8a 0x1e2c01d84470f1e)) (q (w 0x66e050820f1942 0x66c2e7820f0391 0x1b7453985c48337 0x1e2c2a5820f0336) (w 0x2863ca80a10216 0x171c075896b0f0d 0xba44b3419b8a96 0x330c00c8b75037b)))) (q (q (q (w 0x12cc28784a1005a 0x1e3c0fc819b0a5a 0xec2ac8b130b8a 0x284625805b0a96) (w 0x42c39e810b1be6 0x10d40c6866c8337 0xe2c65d875705ce 0x1c74392872312de)) (q (w 0x171c2e28c8f0336 0x28401d8b130216 0x16c0de419b8a96 0x330c0cf82c3057a) (w 0x112c7688a211be6 0x42c2e2819b0dba 0x152c050803b1626 0x2e7416b8836837b))) (q (q (w 0xfac5048dff1b6a 0x143c01b86dd0896 0x2c4c2e28a41191e 0x32842a585c70076) (w 0x1d5c0c482c28393 0x7245388ec3193e 0x290401a81bd1942 0x152c2e285c70336)) (q (w 0x42c3c7803b03f2 0x1da44ac419b8142 0xa44174874b0dd6 0x15a4253801916ea) (w 0x1d2a0dec5cf00b6 0x6f456c8919048e 0x330c40980390a5a 0x1d3440980390e46))))) (q (q (q (q (w 0x7e43c58cc3042e 0x17cc6d8810b0f1e 0xec050891d0336 0x42c0fb819a8217) (w 0x3914327410b8f16 0xec08584470ada 0x2840cd8db10be6 0x2fe05f80a18f2a)) (q (w 0xb400680750aed 0x1d141438c37044a 0x152c696410b8a96 0x130c5dc419b8076) (w 0x152c2bb8f2b00ea 0x2e3a03ac0a1017e 0x288c65d41bd81c6 0x30dc10a8251034a))) (q (q (w 0x66c03a8ab9005a 0x28459a87170216 0x2fc1d186330076 0x1d64aa87850f16) (w 0x36c42db805f12a9 0x6f203ac0a100ea 0xb40068c5502e6 0x2cd43a28287186e)) (q (w 0x31543e2800c8217 0xa9c65d419b988e 0x2c3c0068573009a 0x1c5c2a58ab9186e) (w 0x1d4223819b017e 0x1e3c01d80a10c66 0x1340de8bb8809b 0x2fc1d1810b0a96)))) (q (q (q (w 0x111c0cd81730f16 0x18cc01d80a100ea 0x1d1413386e2809b 0x36c42db805e80eb) (w 0x2844aa804d017f 0x3cac740851e809b 0xec2bb8fa71dd6 0x42e2a586390472)) (q (w 0x2ae40168287161d 0x214c40788c48337 0x37c4587827d11ea 0x38c1b185cb0da6) (w 0x15cc248819b037a 0x111c006807715b6 0x2cd438b86390216 0x5cc3c780a103f2))) (q (q (w 0x152c026803b1626 0x255405080bf0c66 0x198c4b1404d8f2a 0x2fe01980371c46) (w 0x15cc0cd80e31771 0x33a42e38e9f06da 0xcc01d8b350a96 0x13405087170472)) (q (w 0x16402d86fa8217 0x223a0b9c3a70146 0xb444518875144e 0x1f3404382e9143e) (w 0x5cc2c98071180e 0x5ce1d18251034a 0x1640518d2303f5 0x1e1c1d5817300ee))))))) (q (q (q (q (q (q (w 0xa1c61b85bd001a 0x5c4685805f042a 0x173c2fb8db11572 0x1e543fe80bf0216) (w 0x1e2c2a580330472 0xec0fc80a10e2e 0xe205fc04d0f1e 0x2fc026871708fa)) (q (w 0x42e2a580a11266 0x1e0a0b9c66313a5 0x2ae401c852d0982 0x42c38b8db10bee) (w 0x1e3c01d81f9017e 0x1c42e0419b8142 0xfa46b282290b26 0x343c383ab0272))) (q (q (w 0xec3c5803d0336 0x173c05f804d0f1e 0x17dc55c8b4f1a16 0x42c6d880a10e2e) (w 0x1640a18786807b 0x66c006857d00ee 0xec59a854b007a 0x2ae45a78d0b009a)) (q (w 0x36c405087170bee 0xee3c987950216 0x238a01ec6b11ec1 0x1aac399404d8076) (w 0x424089835a80b3 0x742ce8a3b02e2 0x1c441c890480e3 0x1b62038c8e30672)))) (q (q (q (w 0x1c40e787570cca 0x15ea038c3e30f16 0x16403880a18f16 0x18cc3188b05129a) (w 0x2b440ea40598076 0x2401d80ed0f16 0x7e44ef8e810142 0x166318803b00b2)) (q (w 0x177c2ad84771789 0x23d446a89050a72 0x1e2c01d860b11c6 0x15242728cdc80e3) (w 0x99c661852f0e96 0xf8c07689bb06b6 0x277c740857b0e4a 0x1643c5807103f2))) (q (q (w 0x262c47f40598076 0x13ec1bd893e80e3 0x340c638876d17de 0x28646288f51c92) (w 0x2f1448288ff08c2 0x16430588e304a6 0x2dfa02cc03b0f16 0x16205fc1230152)) (q (w 0x2c5202cc7950f1e 0x33bc455410b85ea 0x228c78189968337 0x5fc5b88120834b) (w 0x2e541a4834b162a 0x3c8417a82a10046 0x23a4455889506d6 0x34444824121917e))))) (q (q (q (q (w 0x1e2c02688b111ea 0x16646280590472 0x191432384f7017d 0x299c5058bc5169a) (w 0x1e5402c40bf8bbe 0x134c1bd87da80b3 0x1db45bc864500d6 0x279c2ae8a6718e2)) (q (w 0x25520bfc539142a 0x8b41a3405980b2 0x15ea0dec36707f6 0x1646c28e4307b2) (w 0x20220e4c03b0f16 0x1bb449f41f78c2a 0x18543b6876906f6 0x28468188f50bbe))) (q (q (w 0x1e54129803b120a 0x8e472e88ff130a 0x24043ca88c50a72 0xdec3de40a18472) (w 0x1ebc3b68d03087a 0x185415282a3124a 0x5fe0bf8dbf0c22 0x241447a8e491136)) (q (w 0x28447f869d118a 0x8e4129803b1cba 0x16439287fd0f2a 0x2860e4878b009a) (w 0x23120e4c2f5196d 0x7ee44d81f985ea 0xec3c587950af5 0x4a40de40a18142)))) (q (q (q (w 0x1e3c05089028253 0x199c0e08de68143 0x83e17a889a837b 0x1a12108c6111789) (w 0xa646df42158136 0x8a635f8dbe842f 0x32c2108c4610421 0x8e633e82cf08be)) (q (w 0xffa128c241044d 0x8a412d82a503ea 0x9545ee41f585ea 0x8a629f86d100d6) (w 0x197c3308c271809 0x13340fa82290e9e 0x1f0c49f88210fba 0xbd427a80250f72))) (q (q (w 0x226c4b6837b0dda 0x282c5f7876913ce 0x177c6388d030eda 0xeac2d388f5120a) (w 0x13402c871d0f0e 0x15ec3c58901118a 0x8e20fac03b0f16 0x1f0c0da83b50e12)) (q (w 0xdec5b342298dda 0x1db429f8d030546 0x24042ef8bed17d6 0x14e44c288f503ee) (w 0x1da41bd82288473 0x39243b6817f1a06 0x8e434e890111ea 0x397401d82f5120a)))))) (q (q (q (q (q (w 0x134462889b11fe 0xd6a026c1f50f16 0xda20bfc0eb07ca 0x397418a80191a9e) (w 0x62c10a8d390b42 0x2c1b08cf708e6 0xe474e80eb02fe 0x1c0c39c871d0e46)) (q (w 0x28402c8df307c2 0x136026803b0f16 0x21ba0bfc667106d 0x2e9a0fac8c50616) (w 0x240c02682830076 0x8a629b8752809b 0x13211cc0d90699 0x2b245a4404d8f2a))) (q (q (w 0x17343b88d8284ab 0x13044bd894d1d46 0x28426387870072 0x23442cf425b80b2) (w 0x24ec006895d0daa 0x25b401c872f01d6 0x28402c825b0e5a 0x99e10d86e484b7)) (q (w 0x13212dc25b0099 0x96e4b6825b1b22 0x25342e680ed1afd 0x96c39684c112f6) (w 0x39ea076c04d00b2 0x62c0e8425b9d2e 0x11b43718c990507 0x1c9c35486ab0e86)))) (q (q (q (w 0x42c0d242a78cc6 0xb3e6198a8a8217 0x23140d5810b1161 0xf6c5da82a70d22) (w 0x1c9c33180390756 0x13405080591c46 0x42e01d878b01da 0x22fc790836b0391)) (q (w 0x23a409088ab112a 0x4a45b0412191c2 0x6cc49280910fd2 0x292c07e82d1036a) (w 0x8440fb82a1075a 0x22c41078539034a 0x209447a88c50242 0x169c35e80ed0f2a))) (q (q (w 0x42c01d878b009a 0x3f456e849681fb 0x3f602c80a1009a 0x3f43ca8a39024d) (w 0x96a085c04d01da 0x36c64e85531d32 0x1cb401a86e9059a 0x2ae46c940db8982)) (q (w 0x24cc2e68d6101c6 0x1304396803b122a 0x22ac61d887c81c7 0x4846a188b08243) (w 0x25fc06d86eb120a 0x42c1eb80e30eaa 0x1643c580fd024e 0x3b4026803b0142))))) (q (q (q (q (w 0x3ac4a7403b9206 0x1e4c3c7803a809b 0x1663cb88c48077 0x286432830f1091) (w 0x36e37686ef0f85 0x241a071c2f310b1 0x6ac34b40ed8076 0x42e39b877681fb)) (q (w 0x4864798f5b1295 0x331403f824d0059 0x36b40684127857e 0x4a603f83310b2a) (w 0xac20d2c54d1785 0x176183829f00ba 0x24120d9c14307e9 0x2405241b5952e))) (q (q (w 0x6fc10141c988e6 0x83e05281f7833a 0xcc0e44211801a 0x8420e4c1d7006e) (w 0x2640e1803908ca 0x2d240c281c915ae 0xccc00b8295040a 0x25f4710802c84b7)) (q (w 0x128c0b384e7054f 0xccc00b87cd094a 0x8144d78412859b 0xcc601b80330512) (w 0x81420982dd03ad 0x174447843398662 0x9dc0eb4347952e 0x13bc14a874b040a)))) (q (q (q (w 0x14bc12d819d0942 0xccc00b80990d6e 0x14bc12d84a084ef 0x3422280170d6e) (w 0xce44be819d04ee 0x1adc6268b49030a 0x2f41998017052a 0x9de54b876c84b7)) (q (w 0xd9e4778c7311e9 0x172c13bc2771209 0x275415f83a506c6 0x13b4006805500a6) (w 0x35bc2c98597088a 0x96c3588333002e 0x149c25040538176 0x79434a436988d2))) (q (q (w 0x3457a841308ce 0xcc401c80970286 0x5c6b780bd058a 0x2ec12d86b10666) (w 0x38942a88276817b 0x25c0068af508ce 0x714144820483cb 0x5c029836884ef)) (q (w 0xe44b4825b0d62 0x96c35882770176 0x25f2029c0170666 0x2f41b1839b03ca) (w 0x1ac46b78053006a 0x5c2cb859304b6 0x24e401640538666 0x129425184e712fa)))))))) (q (q (q (q (q (q (w 0x343e6846700f2 0x14c04b814302c6 0x1ac419980171ade 0x250c4da80a4812f) (w 0x129403e806f0a1a 0x25c01c8469059a 0xccc00b86b104ee 0xa3c19c409780a6)) (q (w 0x3b04222897d005a 0x2941448af68177 0x2ec25184650072 0x1e405b820f1d82) (w 0x14c199801700de 0x70c0e440b7812e 0xa245a48205033a 0xb3404b8333002e))) (q (q (w 0x104410240bb80a6 0x844003809903ae 0xb3405d803908ca 0xccc00b80b70f9a) (w 0x1f5205bc09700a6 0x5c0a18d4b0576 0x58c3e680970136 0x2ee0298333016e)) (q (w 0x348c05d800b1aa1 0x5c05b803502c6 0x3932029c09700a6 0x157204bc19d0736) (w 0x14a05bc539068e 0x59c3e640538d6e 0x2f619980790177 0x72622286b70945)))) (q (q (q (w 0x68414786b71691 0x340e4802d03cb 0x1bc03e80bd012e 0x5c1998053019a) (w 0x83e21787568393 0x2f404b800d0862 0xccc066806f00fa 0x25e0e48053002e)) (q (w 0x72631b803b0c75 0x319c01c421188ca 0x5ac0e4425b833a 0x14c43d8163002e) (w 0x191c54b88e8859b 0x10e44cd4331816e 0xb3428a850b093e 0xccc066807d00b6))) (q (q (w 0x3222166c053002e 0xcc405b88df0b02 0x3205bc36711ea 0x2d24252818508ca) (w 0x5c14a852d040a 0x5ac05b43318666 0xccc066807d00b6 0x14c43d814b002e)) (q (w 0xa3c5a44339812e 0x1294293802d0342 0x2f400b86b108d2 0x77400a8330851f) (w 0x1bc03e816b0672 0x5c1998053019a 0x356460b428f851e 0x2dc0ee80150b8a))))) (q (q (q (q (w 0x34233842f085a 0x1f402d80bd02d6 0xa3c12d80970296 0x1bc166887b02c6) (w 0x14c00b8333019a 0x139c156802c812f 0x2de35b8c170946 0xccc35882770071)) (q (w 0x14c43d8163002e 0xa3c04b80b7051e 0x25e1998017017a 0x14bc25084450019) (w 0x5c156802d002e 0xccc12d80b78666 0x128205ec6b7002e 0x351c297874b09de))) (q (q (w 0xa9c14486b7040a 0x5c05e806f0072 0x95410240bd8666 0x28ca0b5c333002e) (w 0x2d240b582bb07aa 0x31c01986b7052a 0x14c00b833302c6 0x1e40b38a8a83bb)) (q (w 0x263a12ac0530666 0x1adc14a816b0812 0xdc02983331516 0x2f612a81dd017a) (w 0x8145a48185016d 0xccc00b86b7052a 0x2f605e806f04aa 0x2f422b87951c21)))) (q (q (q (w 0x25e04b85930b2e 0x23a447885d11399 0x1c7c277874a817b 0x2b020eec52f06d2) (w 0x31c03780b708ce 0x2d240ee803902c6 0x79401682951c5a 0x25c35882771ade)) (q (w 0xccc00b805304aa 0x38b454a8b4880a7 0x5c02982950666 0x15c458b878080df) (w 0x51c1d58b41120e 0x122c63640978012 0x21402880970d1a 0xf6c3d38593018e))) (q (q (w 0x92c3a489710286 0x1bc013824d0482 0x38b45a4803902c6 0xccc13b8053052a) (w 0x5140e4406f802e 0x25e74988ba810b 0xa7437886610ea5 0x77632f86f0816f)) (q (w 0x30820f2c5951825 0x1d542a7873f176e 0x31ca12ac575094e 0x2dd4016425b811e) (w 0xa3e1dc889a84ef 0xa9e536875b0efd 0x5c6089813502e1 0xb3612e8d5306b5)))))) (q (q (q (q (w 0x26c0af8079018d 0x23342ea88be82bf 0xce629c8a748663 0xd1e44b83b91181) (w 0xb521b3c5d511c5 0xb521b4c895150a 0x1d6a1b5cb1517aa 0xd641b6cb5b0b6a)) (q (w 0x4fc62f438b8756 0x228a1cdc35f06b2 0xce21d1c891199e 0x26c21d3cf4b0076) (w 0x241c47a83d986da 0xf8e29c88e087b7 0x226a1f5c7a111e9 0x231448383f5938a))) (q (q (w 0x1e3c3d088f50f46 0x104621289da8813 0x1d5a216cf27119d 0x10d6332842f8a9a) (w 0x22ea208c6650821 0x2884625443d9ab6 0x4860d2812111e6 0x2bd47d38bd719b9)) (q (w 0x228a230c54b0eae 0x70459444719e06 0x1d542a88553001a 0x25340e68b2888e7) (w 0x244223bc7550aa2 0x2c1a23ec7990f42 0x3b3c58b8db30f02 0xeac0a18af507e2)))) (q (w 0x38047568de91712 0x1e3c2e787a10f46 0x20c400d86a70f32 0x102418c847d17ce) (w 0x917 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2804229396314603143186),(9,213307940339721),(10,136355080093915),(16,16979583071),(17,562985691710423069),(18,224855228514332),(24,222656339492894),(29,2089179),(30,8781690621113876734121),(37,68725651382341),(38,579423041849166354041236054175),(41,905329640121639065),(44,17114603584),(46,544964694386090003),(47,129206173687981),(49,292763114783580182),(52,210472778704296257388619669522),(55,70126220861262583056113817),(56,126457259958377),(58,1071985919098495151),(64,65289853518029061671288978),(65,116558635663509),(66,123160269275287),(75,9371810782835945480300),(80,7084306412612870471737),(85,67103500542409780936212632),(86,8634067138824910356628),(90,554655172754491286118780272648),(91,110016271344476278023880739),(92,855784545655660693),(93,534850852614991881575043637396),(94,9298140914424935620640),(95,4612122919273994125358),(109,1783494179231195164),(113,9150269673678358126647),(115,873801142920011931),(118,1794174),(119,69822882502621565881204900),(121,9335034398176925941915),(122,1270046982970499095),(126,1071984270166769703),(133,139104261734588),(138,66801121355896757796634760),(142,4543804502870746586786549281783956),(144,2832533599836804011664101728026218735745351770),(146,8523096095),(147,71636714043979869497786549),(148,9187437914944326279304),(150,698225990808482368784529850389),(152,864793395117138028),(169,4685765759488022167590),(175,55617340025842873998188680),(176,842274297536159913),(181,4706088541220902511881684694409369),(182,113262651236539),(184,1008911882332151963),(185,71939757281747200017547422),(188,698093680531562549),(190,1315105519970877477),(191,8523418180336443785364),(193,1342132618984276011),(204,98531217803721369717325846),(205,7822257225510265978945),(210,14295916706),(214,4611978786491785912361),(217,9371806279240076607639),(218,1135030266031145053),(219,23576045938032805247467550),(221,413832209414329425122460071603082866532360),(222,1044962121035882659),(228,123160269275294),(229,579423041849166354041235824787),(234,103366643802266),(238,13429720632450863357996),(239,4464440851153048338457),(242,76775977001475885534470167),(245,1058466322244468931),(249,1058448728917385385),(250,105564391546937),(251,70124486763725866201800840),(252,105561236906039),(253,105565331071033),(262,737845512822170671365331714087),(263,15168233667),(264,8265145758253057597598),(266,855784546662342809),(267,53881774465077),(270,8634076146023964139674),(271,1058459173606678686),(274,1062978719441445059),(276,14160773170),(279,810733705035440277),(282,3837197517698202148902),(283,4686035980413936533557),(284,5719862355572906663225815178903570),(296,1053937981793280162),(298,574469468081893944218419888264),(299,752698978318256654703172812808),(300,2089080),(301,53332421304345),(302,104466155413658),(307,8781713157803979792557),(308,100063678767145),(315,7527118359970660556956),(321,819750801170038951),(327,100064081485887),(329,1967626487858455394483502059847705),(339,864793395251372142),(342,8560118012050081652872),(358,76169411041232688092758165),(359,4077244706686494667585091468992662),(373,572025876515315765),(374,864774695164502069),(376,41210124826677110246065858751696650388),(385,3136216737648679919641),(405,1121502422705283220),(408,9298113881829974696000),(412,14631469139),(416,2576175537922991572939750506995771),(419,8043645207329901330495),(423,129758010237125),(435,116556621914203),(436,64079783739011503546105894),(437,6862873376651932524582),(438,1144019870952112191),(439,418867204697006109),(443,292763116193030185),(449,22971952030670855738851356),(452,112163139592379),(453,9371810783939215573055),(461,76775607953990680858509482),(465,9298023806544864845878),(466,14228742341),(467,14228111443),(468,1148518522038804630),(472,3578961117264740810783),(475,8191345281054136459435),(484,68725651283997),(492,9371810782839703593057),(493,1144037463540842678),(497,123159530176595),(501,2039904),(502,1144019871287689398),(503,1040435979809480854),(506,100064081748033),(508,572025878663045185),(516,2039990),(517,106115557154982),(520,70126220820726887136690338),(529,314474552489445781036144640044),(531,119860593516741),(534,9371810782835945480253),(535,15168348355),(537,70730351792736862132076698),(538,15503892675),(542,628929759656727769764283736089),(543,9298212978621948969053),(545,97926828689898649003040776),(550,8486511150049094524990),(552,1040451924540219547),(556,6308831299),(560,69823583636542696847794357),(568,9298167936026592124982),(569,8560329702125839384745),(571,8560329702125839384759),(574,16711843933),(575,6863004042621630111892),(577,1058449279075852442),(579,138553297731764),(581,1121523312956350557),(583,105565599539308),(585,8634112159975696490590),(588,8670960626971926872218),(589,69823804956933137469309123),(598,314474552046647362073450242092),(600,1058473471284658342),(607,932356736383549611),(619,959373384130699413),(636,8523489359),(637,53332622811205),(640,8389304349),(642,1058463022568456341),(644,114912388505794),(656,70124376051731828506411144),(658,257520545269050725036693110792),(670,216059739791394),(675,218259165700130),(676,15906611389),(703,373837805493084198),(717,136902688047257),(733,121508921294973),(752,436900846606229533),(784,69825901322319),(789,14094262435),(791,1148548761964175519),(794,139653010940122),(796,15772303523),(800,8670969634171584471212),(833,8523323606392395554974),(841,563009333223759925),(848,126457260343401),(854,68311909709049317496742046),(860,1121513418693992617),(861,70730351788228314702241939),(864,38387416644909388329082962),(878,131407344656581),(905,4095654622004349616158),(909,9298226471827102138524),(917,8671014676765800259753),(919,8670969634170376511647),(925,927847638728401050),(942,76473265944734366996922555),(951,69825498677328),(954,1121499123834806441),(981,213859441066002),(982,414377900465627161),(983,216058464321554),(984,216059135492124),(985,218257487577106),(986,220456510832658),(987,222655534088210),(988,220457182003228),(989,224855362748446),(991,27203708975719462916685852),(992,38388006958741292705030174),(993,217708402933788),(995,222656205258780),(996,60453080139243292447654036),(997,213860246470686),(998,65289410679062857581273236),(999,217708537167902),(1000,3186987),(1001,3219733),(1002,7121298999747328417952),(1004,3219787),(1007,3219805),(1009,153387106943006),(1010,139103859081404),(1011,3186971),(1012,3219739),(1015,29017023774026831604449304),(1016,1139540462862434485),(1017,3318049),(1018,161083554103324),(1019,3252519),(1021,3219821),(1029,23576414949485369715179550),(1030,68725181423645),(1034,117269383594350580626685984),(1036,3252551),(1038,2576175530366135190105703913529388),(1039,1071985919098699949),(1044,240188780256159105771911774238),(1046,1121523314298650777),(1048,1121523315104096440),(1051,828761848514101396),(1053,959367887847751827),(1055,9298158932676165722259),(1056,756688308402659385),(1066,8486322012608304758866),(1067,8634085116382598930465),(1071,864790095776915513),(1072,819747501359702073),(1075,67103500542409781271888052),(1083,130305014317181),(1087,981883681323606068),(1091,9371999958213174616116),(1102,69826169856097),(1164,1067474619869798548),(1165,105565599555678),(1167,7859263336088862007444),(1168,65288746528717261354745992),(1170,215509513912350),(1171,2877989338365145890834),(1172,31132717844420014532444178),(1173,69823546702512806597869726),(1174,68726725025845),(1175,69826370822199),(1176,869299194237984922),(1178,139104127639708),(1179,158883859677202),(1181,1058450378587398298),(1182,574473699432974590558946533529),(1183,2878034374362090684444),(1184,140203773485214),(1186,8781708649255677542556),(1187,626468994619286449688080244892),(1188,139101912670395),(1189,1144051209248342203),(1190,14698569890),(1191,70730351788228314702299290),(1192,15772475602),(1195,23576857711881583510011934),(1197,869298094726176922),(1199,66499000698568177783922842),(1200,995399983804162202),(1201,8560329705973794463902),(1202,6936804533558204604467),(1203,8265006136216093392916),(1204,918840439003750548),(1206,140201558532283),(1209,927844339186753694),(1210,846779545894019226),(1211,129208120066218),(1212,16040911006),(1213,1071985917487964323),(1214,112163139592373),(1216,2804229396314603225116),(1217,6912958543),(1219,68725987041340),(1220,1121523315305259177),(1222,1013431976647631002),(1223,869299193969549462),(1224,69825498669118),(1225,1148524020402397338),(1226,8117540287063797637315),(1227,68725651284027),(1228,1121500773102297238),(1229,14227636244),(1230,1139515171880214682),(1231,8523497551),(1232,8523472958),(1233,9371950397727291392174),(1234,8117540287063797637321),(1235,572015983460925478),(1236,16980484252),(1237,495453140528414793),(1238,69825498570784),(1239,113262516822174),(1240,8523620414),(1241,1148521271623344282),(1242,8781695141208057634985),(1243,869297544769233046),(1244,69825901346895),(1246,53332488708122),(1247,562984042241630234),(1248,869297544769216676),(1249,69825297129527),(1250,69825498456119),(1251,101167350997015),(1252,69826370871351),(1253,69825498406967),(1254,53332488708128),(1255,69823804902848700724215863),(1256,1148544913740734630),(1257,71939646596776409353797790),(1258,1139516820946329748),(1259,2693476858882863341588),(1260,121510263562434),(1262,869299193969500329),(1263,127558852403363),(1264,70126220802705891154796680),(1265,139104127525077),(1266,999920078253891738),(1267,68725651284021),(1268,56631157735497),(1269,1071985916682657955),(1270,213310356422684),(1271,292766415130632228),(1272,544971292999589924),(1273,46733808017433),(1274,572015983460884535),(1275,35738087776281),(1276,26106028066),(1277,105563922063512),(1278,846777347407716521),(1279,8523726945),(1280,105565196853305),(1281,1053968770736341154),(1282,1040445327000658083),(1283,1044962120432017571),(1284,1071983718196240547),(1285,6174711828),(1286,53332488708176),(1287,6174711876),(1288,51682549882905),(1289,12684599388),(1290,436900847075991577),(1292,1071986469458731210),(1293,123159530414140),(1294,8818602137952919707802),(1295,102266796671027),(1298,8560194574343392796825),(1300,51683153862681),(1301,56630553681942),(1302,69826370871355),(1303,16040058942),(1304,8781695141208057520291),(1306,71032767728592055201939643),(1307,959370087072440467),(1310,270248416993779748),(1311,23576045938027306682605586),(1312,128656686538949),(1313,9298194951023394275410),(1315,7084401006900703273116),(1316,71939646596765414036332702),(1318,139653682085999),(1319,8633941019887496151101),(1320,869295895434485913),(1321,15033425982),(1322,9371950397727291424942),(1323,923343489412317364),(1324,53331817521184),(1325,4685909893919564898329),(1326,139103053717676),(1327,8707908147868977348784),(1328,554657590089229868143734865940),(1329,8523333663),(1330,8523276319),(1331,68725987065885),(1332,56631157661718),(1333,864793395251372126),(1335,1040435979876753577),(1339,122609372348567),(1340,123156108107928),(1341,70124486750212318741995656),(1342,824258248618221716),(1343,1058450378654703779),(1344,69826169856094),(1345,855786745685713044),(1347,68726725288027),(1348,855787295844130979),(1350,12080996517),(1351,38552297673968289097303927223939907606),(1352,75264303276668684913254568),(1353,8707921672960772366511),(1356,71031550094847359164178591),(1357,6308978758),(1358,8523571270),(1359,7158192487895150117023),(1360,113263322398919),(1361,1139539913106489500),(1362,69825498431519),(1363,69825498374175),(1364,571987942693027887),(1366,68725651185693),(1367,68725986730013),(1368,1067481766225600674),(1369,8781713157805590569165),(1370,562980743303954461),(1371,1058450378654703789),(1372,15906726044),(1374,16040943774),(1375,563003285440045109),(1377,8560302670631597842585),(1378,99517682000020),(1379,71637414930178279128506504),(1381,864793395117137981),(1383,1135019818925662388),(1386,7158165462447820128407),(1387,106115154305177),(1388,918837140468826260),(1391,623989487689483388551901577412),(1392,119855156830301),(1393,123159933067357),(1394,1071984270166769859),(1397,15772328131),(1399,139653010940079),(1400,69825297080375),(1402,15504007314),(1404,123158188703871),(1405,122607761555607),(1406,1071983720075436230),(1407,846777347407642777),(1408,1071985919098699932),(1409,1071985916481134748),(1412,4464440855001540362265),(1413,51681744576537),(1414,959372835851509917),(1415,8781713147908308115632),(1416,8560293671679284551816),(1417,8117526774615043907737),(1419,139653010899039),(1420,105565599555647),(1421,6308978710),(1422,32039412254177979615526942),(1423,98967321780281),(1424,1906771832616264286537480967405586),(1425,15034171487),(1426,21104029974469335514477812982061695000),(1427,38386272807148185243189276),(1428,8560329705973391835302),(1431,4685954937063872061481),(1432,68725584338964),(1433,563003286044123209),(1435,7121285486198861906070),(1436,109962438058089),(1437,69825297129531),(1438,213860716535842),(1439,1121520016971964612),(1440,129208187412678),(1441,128657827389637),(1442,11476992165),(1443,2804103279580172009500),(1445,71032251161197451276624036),(1446,6308929558),(1448,69825498677327),(1449,50583239565331),(1450,1967604204936899590316472741904412),(1451,45084607799346),(1452,31435871780643095672332324),(1455,102266125508775),(1457,8634085102639039438944),(1458,69825498619926),(1460,8523669583),(1462,155585995964444),(1463,53332488478751),(1465,490950638600290332),(1467,1008898684031033397),(1469,10256813081834014621720),(1470,29017651170518961221894172),(1471,23576414872910430543773720),(1472,563003285842649141),(1473,4464548950739855573017),(1474,9371954901326583201944),(1476,8560118013149727498376),(1477,38388006895683750760767516),(1478,986394981894971547),(1482,562984042241605677),(1483,544964694721716244),(1484,101167217778845),(1485,8707921672961711882405),(1487,986394981894955163),(1488,98966449619093),(1489,855785096552505507),(1490,8781690634857772146863),(1491,1008922877649961085),(1492,2576106208444534757723646439161880),(1493,92367097372725),(1494,15168397525),(1495,990912328639266975),(1496,1022439721631121555),(1497,71939646596776959445368998),(1500,129206710714514),(1501,4685738737890257944601),(1502,15168397459),(1503,810731500172943415),(1504,1135019818925662394),(1506,6308929606),(1507,2039932),(1508,6308798531),(1509,14351972229807048187922),(1510,1144037464950333535),(1511,1144037462735388731),(1512,50583642480708),(1514,837753097467387927),(1515,13624737989),(1516,8117540287063797620936),(1517,113262651236535),(1519,68723503636517),(1520,4095645589514247020552),(1522,68725986779165),(1523,1121523315103957145),(1524,495453140528382022),(1525,481942341645951023),(1528,13624737991),(1529,1013430327178862740),(1530,423388948615307290),(1531,14630772831),(1532,69826371084367),(1533,571991791252185129),(1534,105565331120222),(1535,1058473471284887718),(1536,122608969900226),(1541,28714792440736857998065692),(1542,1121500773102297254),(1543,1148521271623344298),(1544,445889352217042980),(1546,436892599262306329),(1547,70126184012814281074090120),(1548,8560302678878136615048),(1549,1058439382061842595),(1550,139101912670389),(1551,3800349060048760324114),(1553,138554371817629),(1554,959370087072440473),(1556,68726725288013),(1558,990912328840634522),(1559,554662426678488025538321612936),(1560,8560158546095726952584),(1561,873797844385079445),(1562,1004406083547381919),(1564,139103993299132),(1565,68726724976693),(1566,5704753181),(1567,5704917069),(1568,69825498406943),(1569,869299194237984938),(1570,562982392571445274),(1572,56826413027560087198777407),(1574,7416419876731041923225),(1575,571987942693027871),(1576,1751970081485447198),(1577,1121523315305283753),(1579,69824491937865),(1581,4611978786491785977904),(1583,9372022455321329320094),(1584,4058752127208774164559),(1585,1058450378587496602),(1586,68725584339004),(1589,481942341645885481),(1590,71939646493170526301003912),(1591,855787295844196525),(1593,6510305302),(1594,8523571262),(1595,8117553787416043864223),(1596,8301940156211544694937),(1597,1513279300227965004),(1598,8523571222),(1599,1071986469257216049),(1600,1071986469256175665),(1601,69826169856062),(1602,68725584175133),(1603,104465886920727),(1604,6510305350),(1605,56631359135817),(1606,1071983720075288745),(1607,10403119255),(1608,1062978720179380399),(1610,1040437629345521833),(1611,8523409182484178960520),(1612,1148547113099509926),(1613,9187325324954648723604),(1616,8634062631925674623125),(1619,8523726939),(1620,130305551278274),(1621,995399983804268701),(1622,7822369847941442863256),(1623,490950638130528284),(1626,29319956425899265936031800),(1628,9335110967619613073595),(1631,98532140231007493773918274),(1632,1067465274222354596),(1633,112162871140533),(1634,918837140670292132),(1635,1062978718233223331),(1636,8486331036854419472534),(1637,128658296528990),(1638,1139515171880214698),(1642,57430913249739798144680103),(1643,130307363242181),(1644,124808261599429),(1646,990912328102273171),(1647,124808798503109),(1649,130304208838818),(1651,490928097672495149),(1653,571992890495352857),(1654,562999986905235482),(1655,68726725025851),(1656,574474002033296809600184819878),(1657,3136216739298148646937),(1658,69826370789423),(1660,1071985919097937995),(1662,562996688169050185),(1663,106115020071065),(1664,7084405511049885106344),(1665,68725181521949),(1666,51682549948447),(1667,69825297268767),(1668,29017651170518961221894165),(1670,69825901322313),(1671,756674562896650293),(1673,572010485097439287),(1674,94569275646117),(1675,68310950410805689481216163),(1676,59929893904416),(1677,490928097269751840),(1678,68726725288021),(1679,878300893853974677),(1680,252231819259592726),(1682,292766415130648598),(1683,855785096552456355),(1684,959370086870974617),(1685,8781713157805590405283),(1687,1139540462862295221),(1689,959366237774971033),(1690,69825901371471),(1691,810737553594581141),(1694,572025878663094352),(1695,103366442524693),(1696,571989592027619366),(1698,8560262141533687939208),(1700,55617265986631460559954002),(1702,70126220951329077441519782),(1706,495455339820146730),(1707,1040435979809579158),(1710,15772377283),(1711,102265051635863),(1716,67103463590368790980288686),(1717,314468810276265557482871078942),(1718,8781695141208057634991),(1719,70126220762172394527023240),(1720,864788446912536744),(1721,873787398823288983),(1722,123159329726664),(1724,1058448727709048926),(1725,8781713156155115036847),(1726,75264118629069118711808150),(1728,68726725238869),(1731,107212988154007),(1732,7600959387705820774551),(1733,9187550532427431878822),(1734,119860459299015),(1735,136904634491092),(1738,71335294344902343740719266),(1739,684600475983249473),(1740,8634112159975964926046),(1741,123709890928812),(1743,60480119693379),(1744,1067454278904684692),(1745,9298154414233064259749),(1747,1067477920552427668),(1751,1071985919098577069),(1752,121510733455532),(1755,127007486189734),(1756,463922443565129759),(1758,8670956115124821655739),(1759,6577365042),(1760,32946032777861764011687964),(1761,126455112474729),(1762,8633932013241286017178),(1764,1058456974516273308),(1765,4685950432361981526046),(1766,614082641869839596455638401188),(1768,959370086870974621),(1769,65893504672012992762839186),(1770,1139510223138218132),(1772,846777897163497635),(1773,1148544913472151727),(1774,864791194214801465),(1775,1139539911093215405),(1776,136901614297225),(1777,9187406393047214530718),(1778,8781708641010212880551),(1779,1044962122311262374),(1780,1040432681274646678),(1781,5704826902),(1782,71939794188730202393526444),(1783,8781713156155114905769),(1785,1148548761762881719),(1786,56826302738952798155849876),(1787,8301994215350193037460),(1788,71939646596776409353871518),(1789,4464440851152175808532),(1790,1044962122311262411),(1791,1040432131384615062),(1792,1040435979809628329),(1793,8560329705973794521246),(1794,103912238227547),(1795,869298094726373530),(1797,9371954865034578108441),(1798,927846539149631662),(1799,113262516986039),(1800,139653010849862),(1801,7010591510957521100953),(1802,1121523313560445097),(1803,138551351525468),(1806,14351828114618972332050),(1807,8265006138413305036892),(1810,574472490285780533497394913416),(1811,544758000333977049433251422258),(1812,70730278001252019864117402),(1814,8523265057948307865736),(1816,12215083159),(1817,9371810785588482990238),(1818,102815747006615),(1819,1044962122311000235),(1820,70730388537581479883169946),(1821,32946106618881253572853788),(1822,32946217245302501107204124),(1823,1044962122311393487),(1824,1058466322579832990),(1827,1053968769528283263),(1828,123159530414173),(1831,15033426015),(1832,17047486559),(1833,15503868067),(1834,1044962120968724638),(1835,17047478463),(1836,17047486526),(1837,8633932013240480686234),(1838,15705358435),(1839,1035951068121186399),(1840,1144052858850607199),(1841,8080547707078648873122),(1842,105561639608375),(1843,17046552638),(1844,17047609406),(1846,128658296529007),(1847,5152311453301249089187822940962970),(1848,1144042963649167546),(1849,8302025745497400500383),(1850,1053968770064703592),(1851,959372836119945369),(1852,17047478334),(1854,7822257256849300242490),(1855,869298094457921700),(1857,8781695141206178586799),(1861,136903896236219),(1862,1144037463138140328),(1863,1008908582387703861),(1864,9408893422719886155930),(1869,105565196886077),(1872,7121267470700773654676),(1874,8671010170415783207082),(1875,986394983572717723),(1876,8117553791814291906722),(1878,9187523510829667770537),(1879,846776247090618516),(1881,1144042963649233000),(1882,8486340043501166444638),(1883,113263121064133),(1884,102263104979009),(1885,959373385405841557),(1886,66498890031626629506572450),(1887,100067638714425),(1888,106663500767381),(1890,869298094457921684),(1893,918840439003709588),(1894,123709890977964),(1897,9371954898027645567102),(1899,100065759666233),(1900,139650460467310),(1901,1071985917353828522),(1902,8634085149369223168093),(1903,8670969634721742938274),(1904,71939277558298949392384158),(1905,8707921672961711890605),(1908,7748506298356499398804),(1911,105565599539292),(1913,65289853518029062610895001),(1915,7748506314299954946196),(1916,124259109716130),(1917,98964435861569),(1919,8707723493685574607012),(1920,1121524414011711682),(1922,105565600006207),(1925,8523418196279563821224),(1926,8523355144235513192616),(1927,959373384130732181),(1930,1013432526403387566),(1931,614076294640320205283031974036),(1934,139653682086111),(1935,8228243272802927886523),(1937,9371900852631214473310),(1938,122608030015637),(1940,623992506646229526376895414325),(1942,8633923006041897058458),(1943,7859231816388424515733),(1944,16912187452),(1945,382851052867067929),(1947,8486403093893734875190),(1950,83569393803297),(1951,846777347407683748),(1952,1008908579635978298),(1953,8264979084377934274623),(1954,7527113854721228750996),(1955,1040456322788008085),(1958,990912328102043799),(1959,8302025742199402438809),(1960,9298167936026860560442),(1961,106663500800151),(1962,927842140230459543),(1963,864793395117138012),(1964,8670929096825860694165),(1966,614085967448973810198726082741),(1967,113811936993429),(1969,1040435979876753583),(1970,8117553799512148492474),(1971,128658297323647),(1972,139653682086112),(1973,1040448626005057685),(1975,105565331120191),(1976,959372836052836505),(1977,4611978783193049743380),(1986,999919528095088794),(1987,986405430275440794),(1992,918840439406518426),(1993,1013430326977274009),(1994,810731503931039785),(1995,562984042241630250),(2001,6936804533563037032601),(2002,873798943896707223),(2004,927847638459932822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ac248c30914c1 0x214224ac84f1182 0x125e461886d0922 0x216c43884911199) (w 0x16c24a84970ba6 0x26640e68087106e 0x32248c319181a 0x12446a681cd085e)) (q (w 0x2f9c3cc87a10f46 0x20ec57a86a71062 0x102418c847d0916 0x122c41d8af5175a) (w 0x10be204831908fa 0x22ba23ec54b1e19 0x230c44c885113ee 0x212450888908917))) (q (q (w 0x55c42244918a82 0x11f458b8d96892b 0x1e84217878f17ce 0x1e8447a87a3118a) (w 0x87458b858888fb 0x1d0434b84571802 0x19941028087191e 0x71c6f487550cc6)) (q (w 0x1a9c3c787a11d5a 0x11f45f388310036 0x12446898494892f 0xd1c6d884608923) (w 0x191c53589b10922 0x20c400d847d055a 0x1e8c2178be7092e 0x285442e43478d4e)))) (q (q (q (w 0x10bc3d18347119e 0x10f21a3cbe70f1e 0x233c452885d0242 0x169c6d8860b0c26) (w 0x1e8c1a38b171cc2 0xab43cc878f0f42 0x6c353847d1ade 0x23d424b8be71062)) (q (w 0x353416f41218f42 0xe21a3c667039a 0x282c471443d9b6e 0x1db41b182bf00b6) (w 0x1e64482842f0242 0x10be42b88c88243 0x181a230caeb1df1 0xfd4462447d804e))) (q (q (w 0xc643d183eb07eb 0xec47744918242 0x241a24bc907092b 0x127e3c784918922) (w 0x12ba263c58d17e5 0x33b45fa84cd89fa 0x1eaa269c003007e 0x156c26d8b53016e)) (q (w 0x1d4c3628cec816f 0x2dc0358041007e 0x156c26d843b0de2 0xc22040418a76) (w 0x2dc0ee875289ab 0x10426a806b0556 0x943ee8817106a 0x40c26d89ed0f72))))) (q (q (q (q (w 0x31943b4855b047a 0xc9c0b040418a76 0x12ac38386ca816f 0x3bdc333819083bb) (w 0xd24157820900b6 0x27c41b2829b0326 0x244a104c2d70756 0x482155c8eb0bbe)) (q (w 0x197c3a94365865e 0x17fc2b944ab8a86 0x12c635584b089ab 0x143629986b70949) (w 0x12ba28fc301046d 0x18745908583083e 0x162c60c453f8a82 0x156600885248aa3))) (q (q (w 0x1da227dc4fb0ab5 0x15ee2f385718dda 0x15f6377837f0ed5 0x33322c0c60f1675) (w 0xfca2cfc3911ba6 0x158c6ea45b5806e 0x9943c0456394ba 0x1b142d645b78efa)) (q (w 0x14f420b855e8b73 0xec460453d8f5e 0x36c458945bd919e 0x1f42c784d48b7f) (w 0x17060c281d089ab 0x1432040c0090101 0x2c02286c597002e 0x198c5ff46118cc6)))) (q (q (q (w 0x18c67478ed28c2b 0x1852319c46915f9 0x80231bc1c70d56 0x37c2e5463b951a) (w 0x1d2c26f86e081bf 0x190e38a86630dea 0x692325c5a50af1 0x13bc2bb464f833a)) (q (w 0xc9c15f89690a92 0x2c344be82768cdb 0x31d44774277864e 0x67421a800c8cfb) (w 0xc9c15f82bd00ee 0x19fe5ed8e00886b 0xaec00d86ab1861 0x153424d866d00fa))) (q (q (w 0x1394193800d0cca 0x10d621a827709de 0x153603b854f0aed 0x674355829503fd) (w 0x153419384350382 0x10d613b84ef09e2 0x6422a6c3cf06b1 0x9340d1454f8382)) (q (w 0x1fc30085728cdb 0x1a5609b86548d0b 0x1afe23384470939 0x1b0e38883c10efd) (w 0x5ba362c22306bd 0x17dc6c7416f9732 0x3d65b680f48da3 0xd7c1ac813f07e5)))))) (q (q (q (q (q (w 0xd401b83f08da7 0x1b661ee8c628dab 0x33ca37dc31b136d 0x1394262470786f2) (w 0x1b9a272c6e30dd2 0x1c263aa86e30a26 0xb9a2dac0350b69 0x1d8a09cc139026e)) (q (w 0x199c59447258d66 0xc84709472d8016 0x1234671874a8e63 0xe41458b8901de) (w 0x71c35586971b6e 0x31b40d3820281df 0x26407785090036 0x25e457a86670d2e))) (q (q (w 0x29bc6f481431a9a 0x822077c1c70d56 0x82614d82e90452 0x2f9a114c51514ed) (w 0x14640e44509866e 0x1ce039800c8a33 0x223208ac0790229 0x1cce43f86130076)) (q (w 0x2cea39ec32d1f45 0x60433c473f8c3a 0x1d2a0c0c65d0ea6 0xcbc15f440d881a) (w 0x27604e800c865f 0xe23a3cbb115e9 0x2a84752474994a2 0x9c63318271174a)))) (q (q (q (w 0xbb65df82ed10f1 0x363a3a6c92b0019 0xd40e5475b86ca 0x2e120e5c5530012) (w 0x1d6c01d894b0f42 0x26c6f445538f46 0xa9c483475b866e 0x252c38189790eb6)) (q (w 0x1e8c2a98d8f0076 0xcdc2cc8c528ec3 0x363c2a987a307b6 0x362a1edc03b1296) (w 0x166601b81c51766 0xfc453747838d5e 0x1d843c183db0eb6 0xcdc6c7803b1296))) (q (q (w 0xcdc41687a30aa6 0x4c219bcd8f0aa6 0x3452f883f0dd6 0xe47198e3f08d6) (w 0x3adc04041318076 0x7b4098803508da 0x152c348868f0382 0x4c62e78f568103)) (q (w 0x1d1c6e28ca10ade 0x152c07481cb028e 0x314c19a89051312 0x3a657a86670f32) (w 0x173c5d082cd1ead 0x3d920e5c56f0aea 0x2f5c22785f319ba 0x2bd407483f30396))))) (q (q (q (q (w 0xec48280810cca 0x1e644c485090a96 0x1abc6298323066a 0x2063578599066e) (w 0x2cfc2f68ba11c51 0x18ea1edc54b098e 0xfb40e5827b0912 0x2414577828b0d76)) (q (w 0xf46c58af507b6 0x1e6401d8037038a 0xcd44c485090a96 0xcdc3578c530646) (w 0x3a401c41cb8102 0x9ee29684a481d3 0x7c6234869703e2 0x72c0f880e91759))) (q (q (w 0xcdc62986af0102 0x72e5d683368103 0x72c390871f01d1 0x2202040c3370102) (w 0xa440d340e9938a 0x69e10282030e5a 0x211443a82ff1121 0x54c0f241cb85da)) (q (w 0x54e01d82991a42 0x54c424808f1a41 0x22320a9c1cb1136 0x226c0a9887901d2) (w 0x6ac0e3858d0076 0x3a604083370a12 0x1a5a0a9c6af034d 0x1d7c0a941a792f2)))) (q (q (q (w 0x2042c8801b01d2 0x1df2040c3370a12 0x1e8c04040e98f82 0x54e51b8af48103) (w 0x1e02040c3650101 0x2d8c47e41cb9cca 0x164439241e591ee 0xbb603e8c2e83e3)) (q (w 0x104a19ac14712c5 0x21c63e43998732 0xfb603e8a7c87b7 0x3fe07f81070c8d) (w 0x26604d80990e99 0x157a05fc5b7017d 0x9042cf44898882 0x46452e85f500ee))) (q (q (w 0xe439489d280ef 0x142629c899e898f 0x212a2a9cbbd1771 0x3cdc2c289e9011e) (w 0x14ec45f459990aa 0x424362459f9182 0x183447d41098226 0x5c490411391e2)) (q (w 0xe6619383988c77 0x27a052c0070149 0x1c078409f800e 0x2600480f0800f) (w 0x3202ac0550019 0x144006404f809e 0x15e02b800c80a3 0x2862006c0e10019))))))) (q (q (q (q (q (q (w 0x152c2df40e18e4e 0x16fe38a861081e3 0x1d2308c0e71cb5 0x1c9c0b9407584da) (w 0x77632c81dc82e7 0x2eea136c2ff0e0d 0x2c20842ff8542 0x2664a680988823)) (q (w 0x3b02357c1a50ead 0x6e235dc6650cce 0x18415841b98ff2 0x10459842b1853e) (w 0x186409286468083 0x1c961dd877e8e0f 0x1c923a3c3bd14c5 0x31443bf474d8e22))) (q (q (w 0x15ec4f684ad0eb7 0x12c507457b9a06 0x1942ae404b8bce 0x12ba3b0c5e900cb) (w 0x16b426980d7005e 0xb9a017c53b0b5e 0x19cc16944af838e 0x16543b142d38e9e)) (q (w 0x27e0a1809e89a7 0x20b22a9c6630aa5 0xef43c04673864a 0x1e9c6ba46238c46) (w 0x1d3e35582950e96 0x1e0e4dc870f18c1 0x1e167a9813d0011 0x1e163c2813d000d)))) (q (q (q (w 0xc3c3dec7a31205 0xc24462886f10a6 0x30ba184c86f10a6 0x1f42ca81290f42) (w 0x1e3c52689aa8253 0x1a8446a88ff1cba 0x240c44181210b36 0x21bc462830b05fa)) (q (w 0x1ef217ec30905d2 0x21bc17e8883060a 0x1f163d182fc8f7b 0x39d23edc6271a0d) (w 0x1fe63b685cf1626 0x152c17183db11dd 0xd8c1cb87f91a2a 0xbe444d83ed184a))) (q (q (w 0xc2417e87bd10de 0x240c6e1890705d2 0x286a1edc9050f8a 0xd0464147f98f4e) (w 0x240447f8a4d1b82 0x1d9c61e8a0f09b6 0xf6c47185090ff2 0xaa417e83f7120e)) (q (w 0x1e544828e5d0f7a 0x1e9c529434185fa 0x226c1eb89070756 0x21bc3e2890305f2) (w 0xd3c04c43db85fa 0x1e544838c7d11de 0x7347d2846b15ca 0x3d8c16f80870072))))) (q (q (q (q (w 0x2b5c4bc83db131e 0x240c17c889b0682 0xbf443787bd0f8a 0x26637582e90612) (w 0x24fa17ec5d311e9 0x21ba184c9010dde 0x32543fb88010376 0x22c437780db0f62)) (q (w 0x11e448088c511fe 0x226c2c48a6908f6 0x1d1c1e3812f0c92 0x1e041848c41024a) (w 0x1c2c48040db8b6e 0x1df42f280db0377 0x36a1a0ce4f09ba 0x299c599834116a2))) (q (q (w 0x1d2a06dce4f11ea 0x299c1844341852a 0x1df40dd8b3316de 0x393c47a87810b6e) (w 0xd3e4bc874a8377 0xc0a020c5d50081 0xc0e43783710536 0x27fa1edcc8f131d)) (q (w 0x23bc01d890718a2 0x191432485d3029e 0x322424b414f9202 0x53c29184f709f2) (w 0x299c01289ed104e 0x53e48086ed0dde 0x11e630980ed1645 0x36c23dc795120d)))) (q (q (q (w 0x3a3227bc8f5029e 0x363c2488e8b066e 0x24047b78c82866f 0x148e3c789068923) (w 0x22c23dec7a31189 0xbfc48343038606 0x102616384088f8b 0x2f3a090c3190241)) (q (w 0x102444d81210f1e 0x39b44ff44098f42 0x191c09283088fef 0x174c3078a670b6e) (w 0x2c623fcc7a711ea 0x168c32a47fd8f4e 0x10cc04d813709be 0x263476683ef1ce6))) (q (q (w 0x1ff4075825d1b8a 0xeac3058bf71c9e 0x11d43ac877f0efa 0xf4246874a8867) (w 0xe44bc826b1712 0x1aa45378de90286 0x376a01ec1c71b6e 0x1d2c29987a90392)) (q (w 0x1aa401c89790516 0xc6c19181c71b6e 0x824458428b807a 0x199404e82e707be) (w 0x71c64686570cce 0xc5444183231206 0xa2c01e831b118a 0x18a104c7650dd6)))))) (q (q (q (q (q (w 0x18942578309010e 0x1dfc3be83ab0776 0xc8442989e709ba 0xc6c46283151106) (w 0x1bac145811f007a 0x1c743b289070e06 0x101c3a540638412 0x1e9c3ca86308413)) (q (w 0x30b457089e68517 0x337c2a8856711ea 0xa2c46282970056 0x14b425084a50e96) (w 0xe400c8dc51106 0xb747d28f5302fe 0x2b9435d81cf05b6 0x1bac4bc8afd0d2e))) (q (q (w 0xa2e3548a0700c6 0x241c16dce4f0ef9 0x173c7a688ee880f 0xe9421c8a0f18fa) (w 0x101c2a88c9711c6 0x1c7448380870d52 0x27400c8ae50e06 0x1aa4503828b0136)) (q (w 0x3b045f9428b80c6 0x17b432a81371caa 0x150447188ef0b16 0x393c29986a90a72) (w 0x162401d860b120e 0x21c2c3854111de 0x3a2c2a5894e874b 0x11a423383a4880f)))) (q (q (q (w 0x1dfa145c28b08ae 0x1a3448382e70756 0xe9614587030e3a 0xfec05487670ab9) (w 0x12c18483bb07fe 0x2f143b0808d0c4a 0x1952246c5390b0e 0xffc477814b0bda)) (q (w 0x2b1414b44af98ea 0xb9c19e81cf1d76 0x12bc1d583ef05c2 0x241c24688e30b16) (w 0x1e9c3c9827d118a 0x1bac3d083a50e96 0xa2c3b280990d52 0x14cc031885308ae))) (q (q (w 0x23bc0e78f14874b 0x160c1d5854105ce 0xa2c3c989070f02 0xe961d2860b08ae) (w 0x53a246c7951189 0x23bc01d89071c9e 0x214c1d288f51912 0x2e5a0a7c45711aa)) (q (w 0x1f4c3d7888300da 0x150c17087e1062e 0xeac024812f012a 0x2f1453385890b06) (w 0xec4838e4f1362 0xb1c4818c8911de 0x21bc33988f5014e 0x1952024c28b00c6))))) (q (q (q (q (w 0xcd40b283df0b76 0xb8c5ed868b135e 0x14cc14586a905c2 0x25622b80490b2e) (w 0x5940a381310ca9 0x25e46bd8038825f 0x4c41ef812e8263 0x165c29986a90dd6)) (q (w 0x231458c8236825f 0x4c4073835c8263 0xa5c483823f0492 0x1a3401c874b0f26) (w 0x4bc1f782e7039e 0x25418b831d1106 0x115c0a780490a66 0x18c04c86a90dd6))) (q (q (w 0x12646a828b0eca 0x25616b83df034d 0xb9c0e786110071 0x2563548a07012a) (w 0x25604a8e0f05c1 0x3a32098c9791491 0x2f6c097813107d2 0x3ba2097c0630d52)) (q (w 0x23bc26b81a5171a 0x23d44f385d3174e 0x694471414f918a 0x5044778ee918ca) (w 0x385c2e786550c5a 0x12940608acb0eca 0x53c299859702ca 0xb9c18e81cf0072)))) (q (q (q (w 0x281c441812f05c2 0x25614580950d52 0x2546198317106d 0x2563548a0700c6) (w 0x31d4477894d129d 0x51c1f4813f120e 0x281c14582e10756 0x28bc34b40c18d52)) (q (w 0xeac1f482d7120e 0xfec13f8308825f 0xecc3128023029f 0x1d9c46288b11676) (w 0x23d216bceef09ba 0x1c7447789870c5e 0x1d9c16b89070076 0x18c04c886f1dde))) (q (q (w 0x18441aec11f0eca 0x281c0608313025e 0xf7c30840c18d52 0xe963548a07025f) (w 0xd7447a847909ed 0x12be3b280630132 0x12bc2a8830311c5 0x1aa40608883074a)) (q (w 0x18c04a801910a6 0x25e47418038812b 0x23543548049012a 0xd744c788828093) (w 0x29044718d6913e6 0x182c64b85510872 0x1dfc3be88f50756 0x329c00c88ef13fe)))))))) (q (q (q (q (q (q (q (w 0x380c1458063014e 0x241c39087030cca 0x119c3548ae50e3a 0x3063d3835c812b) (w 0x173c2ea8e7311dd 0x10e452088e3141e 0x165c060849d0d7e 0x214c4ff88f50a66)) (q (w 0x1c0c3328e03012a 0x1aa4572871d120e 0x12646a804908ce 0x2afc252859111c5) (w 0x220c47a88c50032 0x4843d087a30ce6 0x14b423480630d52 0xb8204ac04911aa))) (q (q (w 0x26c43d483ab081e 0x3bba060c7650ef2 0x174c11f8249181e 0xec3ca88ef052e) (w 0x30647a80c1120e 0xd7c1d58ea70cf9 0xa5c124823f1a02 0x21bc3a3824985ae)) (q (w 0x1d9448388c50132 0x25406087a70f26 0x14b45048ae50e96 0x12401b871f08d2) (w 0x235435480630516 0x3e946ff40498dd6 0x323442988830cca 0x2641868301037a)))) (q (q (q (w 0x316a031c71f0eca 0x37fc17388830756 0x8744774095838e 0x2540438f5318fa) (w 0x1c7c0e386970a2a 0x25633286670eaa 0x199404a824910dd 0x18c13e80370cce)) (q (w 0x23ba04ac8c51206 0x11ac12440c1953a 0x379c347886f039a 0x241c3a38095191a) (w 0x240c031871f006e 0x10cc4814063918a 0x1c8438f87030092 0x1e8438e890712f2))) (q (q (w 0x241c38182da812b 0xc2204ac0950e3a 0x71c34b41bd8b6e 0x13740a7421d8d56) (w 0x231477780230ece 0x92604a8786829f 0xa2e170808718e5 0x279c4298883062e)) (q (w 0x1e4c47a85d3142a 0xec4778795118a 0xff2124c2490c16 0x161477781230ece) (w 0x21bc04c814f0c3e 0x53e46285410eca 0x115c3c98c8911e9 0xe427a814f043a))))) (q (q (q (q (w 0xf5c1f483e707c2 0xec47782490756 0xc8c077414f812a 0x297c23680630242) (w 0x1aac646821d0cca 0x25402484750dd6 0x11442e64063829e 0x2a6c45888ef08ee)) (q (w 0x143c3d08e4f179e 0x12423a84570a2a 0x1a9c031814f120e 0x173c4f342498242) (w 0x220c7458ea7185a 0x174c4f342d78242 0xb5c47783eb05b7 0x282457284091162))) (q (q (w 0x18c46280950492 0x92609088830d4e 0x73c458812f0071 0x11b450486970812) (w 0x83c572412f8d4e 0x11d4031812f0cca 0x92435380950092 0x1dfc3868308825f)) (q (w 0x1d940118f291342 0xc22107c9e709ba 0x13742a085db133e 0x10040ed84428493) (w 0x340c55a810118f6 0x1f2c18488111046 0x279c26e86a306f2 0x3dcc1bb8d0883b7)))) (q (q (q (w 0x76c2848c570ea2 0x137410783bb0492 0x1d1c06d863f13ce 0x447c9885283b7) (w 0x142427c848111c6 0x214a107c6a308b6 0x4144718f9313ae 0x83c1848d030202)) (q (w 0x36c26e824911de 0x1bb448042498e8e 0x116c10780c085af 0x9241e483088183) (w 0x36c060874705ae 0x78400887ee8183 0x8c3bf81ad04c6 0x30413f83bb07fe))) (q (q (w 0x18fc3a381db1106 0x4bc48186a301b6 0x2314031886f0132 0x53c483804905ae) (w 0x199452f40638eca 0x1aac6468295043a 0x36e3d380da8183 0x30404c814f120e)) (q (w 0x12423a809500c6 0x2352024c7650dd6 0x1aac04c86a901b6 0x18e3ca89070eca) (w 0x18641848be51161 0x2564d0878105ae 0x36e16b8aa70379 0x23d2097c70d1201)))))) (q (q (q (q (q (w 0x3ac498414f8f4e 0x1d2c274802c835b 0x7241468213076e 0x179406d41bd8072) (w 0x241c72788f50376 0x14b41a08cd48377 0x13d40dd88d51b6e 0xd6407281bd006e)) (q (w 0x12444d83851262 0x1bac03187a712f2 0x1f0448041bd8076 0x241c47a89ff14ca) (w 0x6f40edc8831136 0x6f601d87a70092 0x6ec46a852d0411 0x6f41e6803909ea))) (q (q (w 0x1e9c4bc80491136 0x6ee01d86eb00c6 0x6f647a89cb1135 0x2aa404a41e1920e) (w 0x22c415083bf11ea 0x22c204ac0491136 0x12401d81bb03c2 0x1e9c0de41bb8f4e)) (q (w 0x1d2c28e8d3c83c3 0x241c0dd88ef051a 0x18c3d388f50f2a 0x1fe2104c9790dd6) (w 0x241c104803909ea 0xb5c0dd88ef0f2a 0x299c5a880da8377 0x226c06dc60f0ba6)))) (q (q (q (w 0x11cc5d742098092 0x1bc6ba853509d2 0xbec14a88530e96 0x12444d86eb0132) (w 0x6ec01a80630eca 0xf3c0d681da80c7 0x6ec0248063012a 0x82447787790c7e)) (q (w 0x220a031c14f08f6 0xf140d68309155e 0x1dfc45886170756 0x36c477892f0efa) (w 0x12444d811f05ae 0x1c7448387030376 0x18e3d388f500c6 0x3bbc04a85d3092d))) (q (q (w 0x18c462863f05ea 0x16ba04ac0491136 0x1504639864701ea 0x1db411e837d0c1a) (w 0xb5c01d88ef0ba6 0x25419f8063118a 0x2544e28906812b 0x18c46280491136)) (q (w 0xb5c3a38308812b 0x18c4628f6f1342 0x3dbc3bf812f0092 0x23ba06dc0630092) (w 0x8c06d40f59f26 0x12444d82f51ede 0x23d2031c063118a 0x18c48380db8f26))))) (q (q (q (q (w 0x25612c8063812a 0x241c02487a307e9 0x240c3d088f5012a 0x1c473a404980c6) (w 0x25602488fe80c7 0x240208fc5db1559 0x25416b830918d6 0x27b41a18e1c825f)) (q (w 0x1d4c2d78123008e 0x15042c280ff0c8e 0x18342e9876d047a 0x254540890081ff) (w 0x1e9c3ca89071c9e 0x6b602487f68247 0x241a0ddc4d70199 0x18fc3c784791502))) (q (q (w 0x76e1f580951202 0x48c104cf6f18e9 0x84e18b8c24841f 0x92633c82630ce9) (w 0x12472e82d701fd 0x36c01d88ef04b3 0x76c031890281b7 0x36c48384750092)) (q (w 0xcb41568df681b7 0x145c39a427f80fa 0xb47b78c6d144a 0x1243e681691906) (w 0x14cc3bc8123012a 0x36c46a8ac3002e 0x2314175889a851b 0x3132175c1231106)))) (q (q (q (w 0x135c01681bf0522 0xbac190828d00f6 0x129c223844b04fe 0x23542998901002e) (w 0x3e94066427f81b6 0x2b0c25384251866 0x5c0fb85330b2e 0x263413f89fa83ef)) (q (w 0x162c32a88ef0a96 0x1db447185cf0bb6 0x14cc305837d1a06 0x1d34540842311ea) (w 0xb5c04a89010dde 0x36c46a8123118a 0x13f410689a684ff 0x27b41848c0b0fa2))) (q (q (w 0x2a0451683bd04fe 0x240473686ef1906 0x1d340248e5d05ae 0x83604a8123118a) (w 0x127213fc3bd1549 0x182c22b85c50dba 0x1d2c381877d0cea 0x23bc2a5840104fa)) (q (w 0x173c2ed81010b16 0xdf4681876d11c6 0x231404a8e5d0dd6 0x6b447a85330246) (w 0x1d9404c80db11aa 0x406024820d1b86 0x1dfc1ff870318fd 0x1e0c09783bd024a))))))) (q (q (q (q (q (q (w 0x21bc04c8dc30202 0x39743758765041a 0x48c46280950092 0x23540d688f50a66) (w 0x3214097410181b6 0x1e0c477886f0c46 0x40434d80150d6e 0x235404a80491cba)) (q (w 0x48c462875901b6 0x12619682ec802b 0x25600a8793120d 0x23bc04a825911e9) (w 0x5600a89070076 0x150430f808d0b09 0x540ed8902812b 0x2212080c92d01b7))) (q (q (w 0x1d8c34d88871356 0x26aa092c595064a 0x231c46488cf0e0a 0x4a446a81250202) (w 0x397434d86b5003a 0x2f9c3b1859b0f1e 0x226c2ca83250f46 0x4a655387c0824b)) (q (w 0x383c01c8e3507dd 0x6946638223140a 0x4be33187571922 0x1f0a0d6c0571405) (w 0x271c0ef41db8bb6 0x35c43a541df9bf6 0x184c2de420d9c6e 0x2e8416642598c1a)))) (q (q (q (w 0x1f2c6288bf884fb 0x2f7c608428d8c46 0x3ac4af42d786fe 0x172c288803885d7) (w 0xbae17581d50b8e 0x28d2039c0731dd1 0x172c616803918ee 0x18e476f8ea70db2)) (q (w 0xbb66ae854b0eae 0xbee2a082990ea5 0xc0e4db8c8f1c0d 0x134a184cebb057d) (w 0x2244934341864a 0x383c1ac408d811a 0x1b4c13a86908687 0xd0a13ac3590736))) (q (q (w 0x144c262435d959e 0x1b121bbc6e30dce 0xe6e2308223128a 0xd721d2c13f000d) (w 0x69411183770e12 0x15ca1aec75715d6 0x115c25143b789ae 0xb3436c8e0c8793)) (q (w 0x9542538ba10a5a 0x172c65c82ea84ab 0xb21ebc94d1d4e 0xdda1f3c24b022e) (w 0x27921f4c00b0cd6 0xfae2f680eb0c5a 0xfd67b18f5505c1 0x45c06f84c31dd1))))) (q (q (q (q (w 0x256a06fc94d0236 0xbe443943ff81d6 0x106c5ab4409914a 0x18fc2d585ea881f) (w 0x137414d8b770ea6 0xecc4df80fb125a 0x1af406d441b93ce 0x2e543e388330de2)) (q (w 0x3ec49684dd0536 0x1ef44f383b3137e 0xcd671f83348847 0x3b2219c423120d) (w 0x1fd40be40ed8846 0x2e04477417d8476 0x3b43c8842391ea 0x5ec62240ed8866))) (q (q (w 0x108a219c5ab0a8e 0x214a211c7930076 0x5f43a944438b1e 0x30ec26e829b0866) (w 0x10ce1b8876d0bb6 0xf041e181830471 0x8e618389028307 0x1ffc0c18c6500d9)) (q (w 0x1ed43db87eb0fba 0x23fc01f865d0cb6 0x2e544378637069a 0x2dcc1828ebf0466) (w 0x3b41548903120e 0x41426e8a3d0846 0x1af41b882b30eda 0xa6c3a98c3b01b6)))) (q (q (q (w 0xdc451e80ed0472 0xf0c2d580d88307 0x8cc5ca8907069a 0x1f5c3ee87e70f72) (w 0x30ec26e84230536 0x1b2119c3710eda 0x155c02182330472 0x41451e80ed0306)) (q (w 0xa6c1b882b30eda 0x41604e80388087 0x1d4c5fd86c71f2d 0x2df20c1cc3b0536) (w 0x165c00e42338b56 0x76a11cc0c70196 0xdc43b684dd0866 0x76e0218c3b0476))) (q (q (w 0x2dcc0c185570465 0xc144df82af06de 0x1db426e829b17f6 0x10c61d823b06e2) (w 0x155c0ed8b7c8307 0x1d4c11d863f055e 0x1db461d84dd02fa 0xdbc14d804306e2)) (q (w 0x1db426e8b4682fb 0x10c61d823b06e2 0xd341e180d88467 0x8cc000817b0692) (w 0x2ddc0ec80d983b6 0xa6c3dc87eb0f4e 0x1db426e80430476 0x53a0edcc3b06e2)))))) (q (q (q (q (q (w 0xdc43b681db0bca 0x8ec36386f083b7 0x8cc0ec841a855f 0x20ac1578753167a) (w 0x1f1c3dc89ed1066 0x3e5c4df817b01f6 0x8ec14d88cb0766 0xdc43b684dd0086)) (q (w 0x3b607681db1876 0xa6c3dc87eb01b1 0x1db426e80430476 0xd2a021cc3b06e2) (w 0x76402180fb1632 0x76c3b6829b067e 0x60c0be404386e2 0xaa4687885f16ee))) (q (q (w 0x3b41b881db0eda 0x10e21189070086 0x3660168d9b1349 0x3ba2076c3271381) (w 0x111c2b740fb9f4a 0x34cc0d08df682f7 0x193c699417d80fa 0x76e38f867e8307)) (q (w 0xb20bec18302f9 0xd0c3694233801a 0xb2157c033006a 0x86c07380dd0972) (w 0x1ccc44040dd8446 0x353435d82be8567 0x71c70083151bfe 0xfc413c8270860b)))) (q (q (q (w 0x3e45b942718daa 0x16b42d7823d09a2 0x3e62e98a870eda 0x2b5c13cc9791bf1) (w 0x5600a8a86869b 0xdbe134805310dd 0xfc629d85d10ab9 0x1daa20dcc3d1b81)) (q (w 0x2bc445688b9041e 0x13c42718b9b120e 0x112c2ba85790eaa 0xb044ea836312fa) (w 0x164c03e8f711cee 0x2ea2107c89b0652 0x23b2211c5b714ce 0x10ce21188e10082))) (q (q (w 0xfc405e80f716fd 0x23a447d8bf5133e 0x16dc1e3843311e2 0xce458b81b50f02) (w 0x241c05383f70f3e 0x1e9c44d8b17041e 0x29943098422817b 0x1102107c8e111d2)) (q (w 0x1dbc507841d187e 0x2d443e588111b7e 0x38ea19ccaa9189e 0x12c3b687690a02) (w 0x2aa419c88fb0a12 0xfc64b28339989e 0x66220ec5cf041e 0x103c4ab40918122))))) (q (q (q (q (w 0x6662848a651552 0xa8c492853d1c21 0x25ec76f440f854a 0x1dfc30584c10e06) (w 0x94c1e285b70072 0xa847a883ff081e 0x11d42af84d90332 0x34fc2848a650a72)) (q (w 0x11d41fb841d07e2 0x84422281ea8333 0x36f41ad8edf1d4e 0x3d441d583ff1af2) (w 0x83c30989cb0f02 0x11d420e819911c2 0x34c2e4419987ee 0xefc578834b0c16))) (q (q (w 0x7ae2e78f510542 0x1db419c82a11171 0xe1425d81eb041e 0x11d40cc836312fa) (w 0x1db445c419987ee 0x1da20f5c363070a 0xeac3c08e610246 0xb144588b4506b2)) (q (w 0xa842ae805b03d6 0xfdc10783390ea2 0x1f5c035840e8247 0xaa43bf870d18a2) (w 0x14f20f5c2a5014e 0x24942c387d700d6 0x7ac1e282cb0f96 0x299405382a90bd2)))) (q (q (q (w 0x1ae15282a30ea2 0x184c4d882cb0b09 0x1ac47d41eb8ea2 0x1d444cf81eb11c2) (w 0x2443d9406b887e 0x19643dd87cf1036 0x36fc28485390cc2 0x2052048caa914ca)) (q (w 0x178c3858c5116fe 0x23a430989ff0bca 0x2aa4255809111c2 0x48c21f8a6500d6) (w 0x11d4483879f0332 0x14c19480a707ee 0x2f43d3889b06de 0x3c41cb8e7680d7))) (q (q (w 0x1ae3ca80bd00d6 0x246374851109c9 0x242a05ec6b70939 0x27c16f40f19d6a) (w 0x138c1f4409f85c6 0xe142a64123998e 0x7ae12c88c28333 0xb52107c24d1981)) (q (w 0xb2108c08f05ee 0x2f2c4f642198432 0xbaa0a8c15502a2 0x88c60d42538a96) (w 0x24ec06f802c84b3 0x3ac1ad825d0976 0xd84315861081bf 0xd4026814701d6))))))))) (q (q (q (q (q (q (q (q (w 0x37c5d7404d8a96 0x152c0a381451e3e 0x2be4483404d809a 0x9741e7803b07be) (w 0x13406fc3eb1f0a 0x36c3b4404d81d6 0x30d2165c5cf028f 0x36c410d8ee3049e)) (q (w 0x1cbc2618669175e 0x37a175c04d0a96 0x3ac0198e3901d6 0x136175804d0016) (w 0x2ce206fc08f1bf5 0x752175c69b0a42 0x67407642f79986 0xdbe33586e68673))) (q (q (w 0xc2c429818310dd 0x164c2bc4397861a 0xfc66cb88f487d7 0x1cb21ffc53109e5) (w 0x199424d440f8382 0xcb448f8b12883b 0xec591442380fa 0x10fe77f8c6e8867)) (q (w 0x110633187290dd1 0x692222c02b08f9 0x88c35744518ac6 0x5946b980c888e7) (w 0xdc01981c88193 0x11e61118d1688ef 0x129a0fbc6b703ed 0x81223dc44b0a4e)))) (q (q (q (w 0x6ea101c203048e 0x111c10181bf1f4a 0xc8423d802d1a8a 0x26c31d41bb802e) (w 0x9ac05c8c2e88f7 0xe40e182050512 0x2e600b83210376 0x1220ddc46904f5)) (q (w 0x12600b832d022a 0x4561908fa505c5 0x129a05dc3330175 0x15ca0e1c6b70a5e) (w 0x3cc4ba42058eaa 0x180c52e85f51292 0xc6c0e38cf081e7 0x2ee03d80ba84d7))) (q (q (w 0x17d455180e504a5 0x9ee68688d484a7 0x1a2144c4331ca1 0x4343c2406180c2) (w 0x10ce0c281d280d3 0x1b92141c26f0505 0x1b64720447d898a 0x2ae410d8ea70dca)) (q (w 0x125e0df82588903 0x126e31185b71249 0x2c9a24ec11102e9 0x183c5fe44a386ea) (w 0x3a2c1ec44ab920e 0x241c2aa84ab11de 0x35a1ecc7a311ea 0x202a01fc03f01ee))))) (q (q (q (q (w 0x16b42d7812b09fe 0x177c3c0877d0b6e 0x183c29d83d9058e 0x1eba06bc8f5120e) (w 0x1b242108d6b0cba 0x3541a289250ea6 0x31042d685af09fe 0x35c3c0877d0b6e)) (q (w 0x241c2ef853b0c1e 0xcdc47740d591ea 0xcda06ac55501aa 0x2afc44140d78aaa) (w 0x33e206ac8f501aa 0x1da40a385ad0cae 0x183c29d85df1a92 0xc64307877d0e06))) (q (q (w 0x23d406b88ef01aa 0x3563c783d9120e 0x231206bccff1601 0x1e8406a40f79e7a) (w 0x59404d80ce81ab 0x1994619817e819f 0x37f4550412b8cce 0x214c17f889a82ff)) (q (w 0xd161dc8894866f 0xfa206ac0d511c5 0xf661118a7f159e 0x2bac36884811b61) (w 0x152c31c8abd05da 0x178c2b842ed809a 0x181c08789608843 0x35e4249448189da)))) (q (q (q (w 0x15cc24085748957 0x4946c7448184fa 0x12be3a28412824b 0xbd41dc8cb51385) (w 0x134611e8cae85eb 0x28226cc0031301 0x2e2c71e40a19082 0x299c32287690eda)) (q (w 0x94c3b9822489e7 0x16e407f42258bea 0xf5a07fc5d3150e 0x202a112c5f5044a) (w 0x3af2129c70716a2 0x112c79743d7834a 0x13de0d2856f0ae6 0x1d2a27cc1450d29))) (q (q (w 0xb746a644ff8e2a 0x2c5c6d888668a27 0xf9c1af45158c16 0x302c5a643e79742) (w 0x2034168804b0b0e 0xa64554875305ae 0x267c025893e85a3 0x283c26d86928a43)) (q (w 0x1a41ac45278bce 0x40e08183828a63 0x2ec05c816308f5 0x12421140b98b26) (w 0x2ee02980498b26 0x58e0d2899507ad 0xb040b18185013d 0x5bc09b8fa88583)))))) (q (q (q (q (q (w 0x4de1898bdb0826 0x197c26784fd0f7d 0x8ca0b7c6cd0d9e 0x37401c84b5097e) (w 0x5ba06ec2210436 0x1df43bf823384be 0x97e3ed8c51124a 0x320c54081331015)) (q (w 0x31ac32c8783165e 0xa6455444138d3e 0x108e2a287528533 0xd0c034c06906c1) (w 0x12fe328874a88f7 0xf5e0d2817b07ad 0x5ee0d2817b09ed 0x11743e580130a49))) (q (q (w 0x53404580b08027 0x2c60a08e908117 0x5040a6c10d000d 0x3ca267ca7f1276) (w 0x21c1f740f38c0a 0x8ce132823289ef 0x68a27ec31305bd 0xe1416182bf064e)) (q (w 0x986130880a8a4b 0x14f607486171249 0x2972169c2d30b0d 0x389a2a1c3590436) (w 0x3aba2a3c77706c6 0x1140a8455780fa 0xd2c1fe83fb045a 0xa841d68d250692)))) (q (q (q (w 0xecc65a8b3a808b 0x8b668c8c2882a3 0xd2660f829f0845 0x14f21a5c66b1a55) (w 0x8dc3d8827f0776 0x1dac2f285e30dde 0xc061bc830113ce 0x5ea1d6cb45181d)) (q (w 0x31d4483417b94ba 0x35606a890487f7 0xfea211c6210935 0xeac63a449b8756) (w 0x157e559802c8a7b 0x36a2b1c79901a9 0x4be2b186eb025e 0x1dac44083791185))) (q (q (w 0x4bc0908379950e 0x4863d188ef0f42 0x1c24707847b1331 0x4be2b1875708e6) (w 0xd4e4cc83531dd1 0x12d4239c5290a35 0xd4c04e8de3157a 0xcbc31a846f1986)) (q (w 0x1d543358f591522 0x158c57581210f42 0x49e6618126865f 0x7c4197812f0dea) (w 0xde2097c5630632 0x4bc3d088ef0dd6 0x36341338296865f 0xe429684a50e96))))) (q (q (q (q (w 0x12041ef83dd157a 0x1ae42c883411bc2 0x1e842278f0103e2 0xcbc1ae875515d6) (w 0x99e2b1812f0eca 0x1acc1928de104a9 0x9562b181f10b22 0xd4e2b1875f15bd)) (q (w 0xa4435a83e7040d 0x3b040168cc90436 0xf9e2b18aeb1e1e 0x43c08d853d06b5) (w 0x6c1f385770c0e 0x95456f83530b2a 0x241c09088ef04ce 0xd7433587550f42))) (q (q (w 0x158c0978765065e 0x99e55e8ee08237 0xd4e647809d0db2 0x29ec1ab87410dc9) (w 0x1d7c66482e10d6a 0x138c2b483531dd2 0x16540158aeb09d2 0x1b6c23943538ac6)) (q (w 0xd7c1ef80390dbe 0x15dc5d0827d0db2 0x18d4237801b06a6 0x1d5457581210b2a) (w 0x158c197835d0cd6 0x4bc12a811b159e 0x99a1a9c7650f42 0xf7c1ee863508de)))) (q (q (q (w 0x15bc24084e909c6 0x1e8412a83531de6 0x19ac3aa8aeb0242 0x4bc3b2832f06ba) (w 0x99a12ac11b0ac6 0x35f2133c3df07ba 0xd641ad82211ea6 0x139c31a846f04ce)) (q (w 0x2b3c12a844b17ae 0xcbc1ae866b0236 0x1d942b18aeb025e 0x2a1a08dc1210f42) (w 0x23d4477812181b6 0x46e3d187a10236 0xeda097c66b08f1 0x2f1a12ac1a50b2a))) (q (q (w 0x1a4544411b8236 0x1e3c08d40698316 0x99e38d83d88237 0xb846e28125191d) (w 0x24141638e151a4e 0x1dd4191811b0f32 0x323c1018f86824b 0x37a47b3420385ba)) (q (w 0x378c1a0801b0406 0x163401d8907009a 0xc8c08d86b50ec6 0x49609285630d72) (w 0xec09286a11d65 0x3d8c6e241258236 0xb761658c2c8407 0x3a9c10183dd0072))))))) (q (q (q (q (q (q (w 0x13409286670cca 0x24142b1854b0eae 0x158c0f8811b0f32 0x1e6416e8904824b) (w 0xb2c3af857283e3 0xf7401c81f11742 0xc942b1854b009a 0xc6408d8799120a)) (q (w 0x1d7c2ba41f1824a 0xb9c0c68ea70856 0xc640f8827d191e 0x1d5c092831f064a) (w 0x46c3cc85630a96 0x9746d880ac8407 0xc940f8827d0406 0x1e640928319063e))) (q (q (w 0xbb2056c11b0ac6 0x152c0568aeb0aa6 0x752056c5630236 0x89448285cf1426) (w 0x72208dc54b0c72 0x46c4f287a1009a 0xec05685b507e6 0xe24241411b809a)) (q (w 0x5b424c85f31b62 0x46e2a586390236 0x330c27184e10aed 0x317a092c6df06be) (w 0x369c66141f19282 0x326a101c35f0dca 0x7c4101821b06a2 0x3d647748143024a)))) (q (q (q (w 0x2bac05686390eae 0x80e2c68654824b 0x1c0c0f883e51ccd 0x694362838f0736) (w 0xeac05681250eaa 0x1b140288f58824b 0x2bac09283850656 0x49617d888280a3)) (q (w 0x1443ab865711de 0x2b444d811b034a 0x88c2a48122844b 0x16d439b84e48247) (w 0x19ac00580ad0f22 0x976112811b0446 0xeac12e878f1cb1 0x97611286c50806))) (q (q (w 0x1c240b68799159d 0x88c362825d07d2 0x46c02882250c72 0x13943c785b480a3) (w 0x19ac09f80ad03e2 0xd5c31c854b15d6 0x2c5c2d9411b80a2 0x24425485070406)) (q (w 0x2bac1ab80d312f6 0x42447785370cd6 0x1441d2816d021e 0x18e408d83d10a96) (w 0xe9401483770e6e 0xd5c31c866b0a96 0xfea048c05115d6 0x3a9c47783ab07a2))))) (q (q (q (q (w 0x46e028809115d6 0x131421384e30aed 0x1e8458b81ca8407 0x3a9c44d896d120e) (w 0x2b40288aeb0122 0x164476d41cb8236 0x97610282258aee 0x181c25a8da70dc9)) (q (w 0x3a9c0e585b50f22 0x46c0f8825d001a 0x13c35780ad027e 0xd5c04881a515d6) (w 0x16d423e41cb80a2 0x72c3c489350c06 0x3408d81f104ba 0x694753804f0d5e))) (q (q (w 0xd5c09f8aeb0122 0x181a028c0ad00a2 0x6946ef825d0f42 0x1d5c028802d13d6) (w 0x24602889eb034a 0x27ac0d282250ae5 0x32ac048411b80a2 0x1b92048c0510236)) (q (w 0x46c04884f109c6 0x2bac02783608123 0x24602889eb0122 0x27ac0488aeb1cc5) (w 0x3574754409180a2 0x19046d880390a22 0x46e110821b009a 0xa2409fc5410b31)))) (q (q (q (w 0x954102858d0b22 0x13c048811b11de 0x1abc33180ad15d6 0x4fa0e5c05113d6) (w 0xa242ba85910b2a 0xb40e58d9b09da 0x23bc10d800d009e 0x198c0d28aeb0236)) (q (w 0x2b402889eb0d5e 0x173c509400d8122 0x2974482800d06b6 0x13e02880910436) (w 0x14444d89310249 0x822092c0ad11de 0x1e1c0928907015a 0x3432b80a3028a))) (q (q (w 0x2b4575804f04aa 0x24408d88ef0d5e 0xb32027c05113d6 0x13c7748f59024a) (w 0x2bac0068657034a 0x27ac048811b0d5e 0x1d5a006c79900a2 0x13e0068051143a)) (q (w 0x13c00680e71579 0x99a006c63915d6 0x13e49d8a7f021a 0x330c27584df198d) (w 0x1e6c32a87a5009e 0x4d409184cf0b1a 0x152c53f810d000e 0x14400681a51276)))))) (q (q (q (q (q (w 0x331c25485b2800f 0x23bc49d80d30a6e 0x69400382890a96 0x43455c8051001a) (w 0x340d28a7f1276 0x1744461400780a2 0x1c06a400d917e 0x36c1bc40078f32)) (q (w 0x241400388ef009f 0x1e8400380810f32 0x2122028c3650f46 0x1e84571408184b6) (w 0x1da42d38799120a 0x39ba048c799120a 0xdc3ab86651d4e 0x3a9c57784068147))) (q (q (w 0x152c72980a30072 0x158c02680070f1e 0x15ba06ac0ad0f46 0x1d7c06a8411090e) (w 0x1e8c2a587990d4e 0x158c028849f0f42 0x173c3b440d5815a 0x134c24f84110156)) (q (w 0x3540e48799120a 0x152c72987a30146 0x1e8400380510d4e 0x1e3c04888ef009a) (w 0x101a028c563015a 0x28c0e480511d4e 0x152c0268e530f46 0x158c003809111de)))) (q (q (q (w 0x136056878f0f42 0x1c02680db178d 0x1c526877e809b 0x226c1dc8779009a) (w 0x942003c523015a 0x1c462404d830e 0x4a44ff40078f46 0x2463348d9480a3)) (q (w 0x1e8414480071235 0x22c2003c78f120e 0x1e8c00340a38086 0x1c2ab8dcc800f) (w 0x1b8c06e86e08157 0xd640a68360815b 0x1e1206ece3501ab 0x46e6e28227004e))) (q (q (w 0x24058871d1be5 0xfbc01d80270163 0x1c481412387c2 0xd6408680b0824b) (w 0x371402b8123044e 0x15e1f0803b07de 0x19dc484801511ed 0x1c0c4818e5d1b86)) (q (w 0xd840a087931be6 0x15c0e9818b01aa 0xb9c0d5803b11de 0x1d2a00ac00707c2) (w 0x142c058c7951a02 0x1a243088df30072 0x6340e986810cca 0xf8417380150eae))))) (q (q (q (q (w 0xe9c0da85ae802b 0x182c15c8cc31b4e 0xd643ab8df30e36 0x34c02b871d0f2a) (w 0x1de46e281d31562 0xb84173803b11de 0x543c98c2307c2 0x50439b8df280af)) (q (w 0x15c0c580d506c2 0xf84173803b002a 0x23bc0278904802b 0xf8417083150076) (w 0x5600a86fb0f26 0x13e6e2811b0a61 0x241402bc0db0ed5 0x182c58d40d586c6))) (q (q (w 0x4f435687231be6 0x63c0c3808711de 0x54027806901ba 0xd6a00ac03b07c2) (w 0x561f0801501aa 0x9cc6f9879308ed 0xec01b83e108f6 0x434004404f802a)) (q (w 0x73c1ac8361035a 0x13c17383a904de 0xf8401d80150066 0x23d45438904802b) (w 0x167c4cb88e8809f 0x6d445885ad0a76 0x387a034c03b11de 0x27a446940d58c1a)))) (q (q (q (w 0x150452185d311ee 0x232a06ec03b11de 0x1c6ee88a101c6 0x226c0fc812481c7) (w 0x5c2cb8c168237 0x1adc49e41238d6e 0x4d623b8dec8253 0x1da209ec0871635)) (q (w 0x1e2c01d890515c6 0x5363c986eb027f 0x198c4e88bf11931 0x44a0c3c14d01c2) (w 0x11840da806901aa 0xec47781870316 0x1e2c3c9848d07ee 0x12a438b86630dc6))) (q (q (w 0x1a3a034c14d01c2 0x2b8c3b6411382fe 0x32640e889b306c6 0xec08986ab17e2) (w 0x198c0568c9101c2 0x53438b80690696 0xb3c2d0417f8f26 0x7bc0f684610386)) (q (w 0x137c05882290276 0x2a7c3c38643159e 0x119c4b684271b1a 0x27443548afd02e6) (w 0x1e2c3c9803b0c66 0x384331848d07ee 0x1a464887170696 0x2412034c007029a)))))))) (q (q (q (q (q (q (q (w 0x1a6034878b02fe 0x285442d8997108d 0x15dc589844e8163 0x68c25a844501c3) (w 0x1b943aa866b0406 0x84c0558b450dc6 0x35405840ab80fa 0xb0a058c3f71c3e)) (q (w 0xd2c75d8f17075a 0x1db41b180ab0162 0x1c1fb803b11de 0x2b8c48240ab920a) (w 0x2ae01d80ab0163 0x365a06ac1550c8d 0xb5209dc8f50c1a 0x117c60f8929076a))) (q (q (w 0x1234058813a82ab 0xec47787930f16 0xec59180dc8163 0x2ec2ab83631e62) (w 0x53438b80ab0162 0x1e4c3c5848d00d2 0x241401d8ae280d3 0x2ac77d89048157)) (q (w 0x1e2c3c9848d00d2 0x2854020406995d6 0x241447188f51646 0x1a401d81b511de) (w 0xee3c9878b091a 0x1ea2034c0070b49 0x1c2d040ab800e 0x2ee003833c8163)))) (q (q (q (w 0x167206ec0070675 0x1c6e6413b800e 0x5ce0038f5c829b 0x3c5a0bfc00705e1) (w 0x1c3254187800e 0x19246408400800f 0x3ba0c5c157061a 0x1aac10e89b50862)) (q (w 0x1c3c38887e2831b 0x1a7422e8be916f6 0x6b62e688ee831f 0x6d63588b890879) (w 0x6d20e1c5c911dd 0x6320dac1c7002e 0x33c0da418d92f2 0x492067c0170b2e))) (q (q (w 0xec48341b59d7e 0x72e3318ea48393 0x18ca0e8c6630e55 0xc4c7d441d38e3e) (w 0x7be358826a83db 0x27720ddc6a90375 0xac7a241f187a6 0x1be358806e83f3)) (q (w 0x7da101c663098d 0x153415741f7862e 0x22e179808a844b 0x362113c30f13ad) (w 0xc743a440d98b16 0x946354834c8453 0x2d212ac3730945 0xbbc14c40b581c6))))) (q (q (q (q (w 0xbe2ea802e84b7 0x23ba12ec54b11dd 0x12ec4774267929a 0x9be26188ee84d7) (w 0x23ba139c4b311dd 0x17b4477427d8982 0xa662f788ee8513 0x23ba157c5f111dd)) (q (w 0x18b447742b98c52 0xb562fc88ee859f 0x23ba16ec4b711dd 0x170c47742ed8bea) (w 0x3ae07588ee85df 0x23ba072c0e511dd 0x17dc47742f18bf6 0xbee2f988ee85e7))) (q (q (w 0x23ba18cc4bd11dd 0x3a9c477431d973e 0xc8e5c688ee863f 0x23ba192c5c711dd) (w 0x172c477432b8b8a 0xcee2d38634865f 0x132219ec5a70989 0x169c00443418b4e)) (q (w 0xd362d3863c8013 0x144a0afc31702bd 0xd2c05642d985b2 0x2fe30980be815b) (w 0x195206ac5e501a9 0xc121a8c169055e 0x36840168701073e 0xd4e18a8637007a)))) (q (q (q (w 0xf41a986fd1781 0xe456a82bf07ba 0xb640a186650d76 0xd1c17182df1b6e) (w 0x1bb4543403d8d52 0xe207fc54101fe 0x37a409542d99ae6 0x199c33283171f4a)) (q (w 0x27c02a82e28257 0xd4e1c8821280ab 0xd5e6e284770649 0x291a1aec5931349) (w 0xc943f88b0f021a 0x2d0c2708bd70dba 0x29047af832486c3 0x3c9419743659686))) (q (q (w 0xc545a243778656 0x267404182bf0586 0x892041c391199a 0x1321bcc033009a) (w 0xcaa1cdc35f03aa 0x183c27943a58952 0xea618f832e874f 0x1b4a1d6c4ad1905)) (q (w 0x305a11fc23f050e 0xb2143c4a50a2e 0xc92157c299055e 0x39419743b5863e) (w 0x14b41a7816a876f 0x5ae35b8295006e 0x9f41a7c2b90655 0xf66157826707a7)))))) (q (q (q (q (q (w 0x207c13382af0655 0x1b821eec113081e 0x87c0e543e184fa 0x1adc56341cb8072) (w 0xf1c592421f802e 0x9ac01643c5878a 0x5aa1e3c6e11b5e 0xcaa01ac06f006a)) (q (w 0x1ca41f0406f8c16 0xe2454f416b8cc6 0x9bc135816d0072 0x198c1a586e104fa) (w 0x5040e543e19922 0x9ac6ca832f0656 0x199c51841cb82d6 0x9bc33486e087cb))) (q (q (w 0xfa63a786e087cf 0xc7a200c74f1431 0x100e07283e71606 0x1b9a203c0ad1261) (w 0x37640d2440f84d6 0x19ac33483088823 0x109e6ec8eba8613 0x7f40ff86b70035)) (q (w 0x25ec014833c83fb 0xcaa014c00b1606 0x111c20e41ff84fa 0x10f60e6809e8857) (w 0x27a099c1331a09 0x6940c1809f837e 0x111603f89a88307 0x1fc01681a10141)))) (q (q (q (w 0x307410982bf057a 0xaf6092811b05d2 0xc36462830d10a5 0xe5c462445f824a) (w 0xe5e092845f09aa 0xb7a1f5c44b07d5 0x21ca22fc25d0936 0x2cea239c8cf0616)) (q (w 0xc2c43688630c26 0x1e2c23988c508f3 0x4941cb811b06a6 0x31c0f4811486a7) (w 0x11247d28ee902e2 0xd4c0c1819d0aee 0xba41f6807d0426 0xaf430183970236))) (q (q (w 0x217208ac125061a 0x2b9208dc8511322 0x1f42bb8ca9084a 0xd4e5758b4a857b) (w 0x3721cbc26b06ed 0xb0c23dc2bf033a 0x15cc2148ca888fb 0x58c0164007800e)) (q (w 0xfae03e83ea8903 0x121e1db860f0925 0xdb44c881e5054d 0x23d41b68990891b) (w 0x1e03480068933 0x121c246806f1b31 0x5cc15e8bd711ea 0x1fc00387370e86))))) (q (q (q (q (w 0x391a037c7771352 0x6946e881850e5a 0x1ddc4d4874300de 0xd3a037c79d120e) (w 0x111400342bd8632 0x1ddc03782130f3a 0xd3e58c8c7480df 0x1d5a037c78b00dd)) (q (w 0x30e4037444599ae 0x235464588fe80df 0x23f2246c8f5090f 0x285446244998932) (w 0xdb424c860d0236 0x7944e488988237 0x23f20f2c8fd1186 0x3dc47a44998f02))) (q (q (w 0x17fc2e788f5139a 0x23f224dc06f05da 0x34c1d58c75137a 0xfea24fc1f91506) (w 0x1f4109849f06da 0xbb42ff85cf0936 0x1be3c5806f14ba 0x9741bb83650add)) (q (w 0x126e4d48d2e86cb 0x1afc215852d0681 0x230c4fa88f68683 0x2d450688f911fa) (w 0x10ae4d88906816b 0x10aa24fc9a90eed 0x1fc24d848b06da 0x2f428e80b48857)))) (q (q (q (w 0x1d5c1008431001e 0x53435b834103ae 0x1dc11f843f1d76 0x173c02d806f01e6) (w 0x15b4228860314ba 0x10ac17689e30ad2 0x173c176811b0f3a 0x7aa007c79d0856)) (q (w 0x1de6cc8c751e86 0x312205ac07f093d 0x2f62a08c750c3a 0x173c17680f3920e) (w 0xf2454e411b816a 0x241c08d80770d52 0x15b42b489fd0032 0x3c05a82ed14ba))) (q (q (w 0xc92007c06f0f3a 0x39c205ac32f1686 0x39418e81850d2e 0x111c24282c3016a) (w 0x15cc2bb87430e6e 0x3c12e8777093e 0x11ec6e8411b80de 0x1a5c50141d7834a)) (q (w 0xafc06e819d03ce 0x15dc22384850586 0x332a0ebc1d70ae6 0x1a4447a89070c1a) (w 0xc543368d150312 0x1bfc0eb82c3057e 0x1ddc24f810b0fca 0x1bc007879d0236))))))) (q (w 0x31d405e8b18801f 0x3c17685cf120e 0x241c1c58c74801f 0x2d141098b1304ba) (w 0x3c0378d290aae 0xdf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2804229396314603143186),(3,71637119944420829913350292),(4,878288799226093659),(6,8265096213702239805504),(7,628950013149099403726489559192),(9,2109625643444964204041806486421528),(10,1148556459149582519),(16,16979583071),(17,562985691710423069),(18,224855228514332),(20,8781708638260426989659),(23,3680006817038777239257711377067613293386104853),(24,222656339492894),(26,71335146658354815309258905),(29,2089195),(30,69822882538654761886326950),(31,1270046982769172501),(32,68725584338968),(33,8389091381),(34,240187571256502968655800631351),(36,67707705116723724418359449),(37,8389304397),(38,128654538793125),(39,138553498370139),(40,4686036003506029518901),(41,905329640121639065),(42,7785399798600492695704),(43,15704498236),(44,17114603584),(46,544964694386090003),(47,129206173687981),(48,25692477869176789232009237),(49,1053968770064703609),(50,414377900465430553),(52,123159866572952),(53,7416460412427028340857),(55,628950013149130940469021737141),(56,126457259958377),(57,63475763681709234511364246),(58,129207784317103),(59,70730646958641595244601435),(64,7084234324780249514039),(65,76472380365899293970047128),(66,123160269275287),(69,292764214429425684),(70,2877989338365145849879),(72,71335294236812104393130146),(74,6107160601),(75,9371810782835945480300),(76,1135035760232996921),(78,873798943896756375),(79,828762948092846232),(80,864783497633407033),(81,12483272757),(82,100066498166935),(85,139654889996480),(86,8781713157805590405275),(88,123159866671256),(90,8634067133876034289754),(91,869297544567824553),(92,574471885933533171827502031001),(93,864792845361676440),(94,846779542806429787),(95,572025878663045184),(96,71939794170714704842252457),(100,557138306830746684840423358600),(103,69823768022902696591040665),(106,563003286044024861),(107,71939757254709658797908121),(108,8301994215352139350172),(109,15704498285),(110,864792845495894168),(111,4464440858849830969364),(112,544758000334013151905938874516),(113,105565331324985),(114,102814874558554),(115,873801142920011931),(116,38388006940721396436082718),(117,102815008776282),(118,869297544567791780),(119,8523269561548874875049),(120,9371981919625543467102),(121,1144017671995228251),(122,1013427026294677594),(123,105563317608481),(124,4612163453320512102482),(125,63475763690716433564770452),(126,1071984270166769703),(127,563008783803727963),(128,128651249590325),(129,22971952030670855738851349),(130,7600932357313037353111),(132,1058448727709327517),(137,8781695141208057798856),(138,1139527816599478329),(142,4543804502870746586786549281783956),(143,68725584076829),(144,128651249852507),(145,69521536599536332524822681),(146,120),(147,8744716069821694279861),(148,69521204558143005752893593),(149,1040456320774742169),(150,698225990808482368784529850389),(151,71031291795385533588619427),(152,8560329694978141315230),(153,5503442975),(154,589330793994176917542415057068),(155,554659404400850506356599685272),(156,100616455331999),(157,123159866671304),(158,10134208603),(159,17114595436),(163,15704498268),(166,64382384290980105672786084),(167,1581152),(168,38386973859985279450308664),(169,8523418196279832281269),(170,17115392649487009383305373475160637458),(175,6752323569931961704584),(176,842274297536159913),(177,8117540287063461896354),(181,1062978720179544154),(182,113262651236539),(183,2231332483792440363723157412331548),(184,1008911882332151963),(185,67707963425193848760467637),(188,698093680531562549),(189,9335025395928023793826),(190,1013427026294808729),(191,4056957344718186047839883005968532),(192,468430991598862371),(193,7859263336088996323497),(195,58035154771588933066358932),(197,4827797863489802347004373301166105),(198,8523224525002643939486),(199,314473343784982590041851412504),(204,869297544567799967),(205,7822257225510265978945),(210,14295916706),(211,1044962120431878302),(214,999914579554418778),(217,9371806279240076607639),(218,12215287865),(219,23576045938032805247467550),(220,14905428604010761609250),(221,1040450275071565960),(222,123157517164603),(225,999920077112557658),(228,1925246),(229,39216992813908486969379110500464689242),(232,1058473471284469929),(233,127008761307337),(234,103366643802266),(237,8818584104862242742441),(238,486447590541058127),(239,455617247277708161600534552596),(240,106115086934075),(242,76775423657706521147916384),(245,123158187991104),(246,927847638392807574),(247,8523413686083470680233),(248,106115154436265),(249,1058448728917385385),(250,105564391546937),(251,8301940157311861727385),(252,842272647731691668),(253,105565331071033),(254,6789194545579406164120),(255,8670969634721139122266),(257,8671014676764122529950),(258,1022438076189417620),(260,105565331120219),(262,4827797863493861211727622019834024),(263,1067465274222354605),(264,279253416218509337),(265,959370087005331609),(266,855784546662342809),(267,53881774465077),(268,1058458074095050908),(270,1071983718196240553),(271,71636271232045709136306329),(274,1144017671995867295),(275,4464440851152645595156),(276,927847638392750233),(278,68725986926624),(279,810733705035440277),(281,2190765185078207192768888661442588),(282,3837197517698202148902),(283,4686035980413936533557),(284,68008866511834724789567636),(292,468430992672604207),(296,8523413686083470680217),(297,314466089824101419159082418222),(298,38388006810105460289937467),(299,752698978318256654703172812808),(300,1058448727910678691),(301,572023676820955183),(302,14295916634),(303,533627387619459999299336292510089886400540),(304,23576414949485369715122206),(307,14161297498),(308,100063678767145),(309,129206375243866),(310,4612068860133399363609),(311,129206240960602),(312,5152313940968834061582267374297246),(313,113813212455002),(314,5152306513329557579990801675894954),(315,959378883769442473),(316,8560329705973458854046),(317,109959686447195),(318,129206509461594),(319,69825498456095),(321,100067035119783),(323,72241878047170969931948168),(324,123709890928730),(325,855785096551866459),(326,14352138905328686735406),(327,100064081485887),(329,1967626487858455394483502059847705),(332,123709890863194),(339,864793395251372142),(341,9372081013107238641757),(342,8560118012050081652872),(343,123709890592858),(344,382836758209134611),(345,123157382684724),(348,123710025097306),(350,8302025740549933785178),(352,4462664967283202665859325071917204),(357,15705284733),(358,76169411041232688092758165),(359,123710024704090),(360,314474552046665365476172275734),(361,3800475180631012597782),(362,139103053652058),(363,563004383005417517),(364,7600932352364429648023),(365,563003285842698293),(366,112713566543962),(373,495230726101522799879695310953),(374,139103053717594),(375,116012101099610),(376,139103053258842),(377,121510330343514),(378,38387859321730609516609591),(379,918837140468916378),(381,121510330736730),(382,123153691680859),(383,571989592027619353),(384,38388007003777288978833461),(385,7121289991998519304344),(386,8560329685081529950377),(388,8670992148869508694197),(390,105563317805113),(396,113813078171738),(399,873801142919979098),(401,873787398823305306),(402,999920077649428570),(405,999920077649821786),(407,990907380299677786),(408,9298113881829974696000),(410,1044962122311393471),(411,819738703588450360),(412,869297544567791779),(413,139653010939995),(414,927853687049044059),(417,927844889882189994),(418,7822239212209657356351),(419,1044962119492493475),(420,31133455736699862009528350),(421,1071986469458370723),(422,1144036914724323419),(423,105565599555675),(424,68010268680583497376800858),(425,8670929096825458040996),(427,4746638510890759296669118639587418),(430,8117526774615312507033),(432,2821365533052878737464823582699274184544436314),(434,70730277987742868906877018),(435,116556621914203),(436,64079783739011503546105894),(437,6862873376651932524582),(438,1144019870952112191),(439,1062978718233084067),(443,8117513259417108389978),(444,9371999935123900637343),(449,22971952030670855738851356),(452,112163139592379),(459,71032509415620530389819482),(460,58337681374402168229200029),(461,1053945679448416410),(465,9298023806544864845878),(466,999920077648904267),(467,38388006895682651182071860),(468,66498668621149352527937626),(470,2576175537016149575729394666184748),(472,3578961117264740810783),(474,67103500501866938325287002),(475,8117513259417175564378),(482,21104029974469335514554380223980470296),(483,71939794188743396600021082),(489,8670983145520021233754),(491,8117540287063193460898),(492,8670983138370645147738),(493,7121298996998549233816),(494,39549299815332107394878833327514919002),(496,71939794188746145781997658),(497,123159530176595),(498,1071984270166532259),(499,1071986469458436186),(500,589330793994208444388939931817),(501,8117526771866264838297),(502,959367338091905177),(503,1040435979809480854),(504,1008889885723689025),(506,8523323608043005337753),(508,572025878663045185),(509,17046396990),(511,8707876633667104751812),(512,71939794188746146251808937),(513,8781713157802972897370),(515,589330793994185908248190083253),(516,9371765736944067092537),(517,106115557154982),(518,8781713156155115053245),(519,8707921672961913077850),(520,7859263338288086687913),(521,38387859366772103281328169),(525,32946364873299935780880436),(526,8523341629039725543619),(528,68726658179149),(529,14462819367572122329153),(531,64382458077957500022628501),(534,9371810782835945480253),(535,8634085138375918829601),(537,1035923583082487973),(538,8744797139563191902377),(542,1040432681274597528),(544,1058472919918264490),(545,123709622493208),(546,130306222391493),(550,8486511150049094524990),(552,1139532216055521461),(556,6308831299),(559,9371905372175908397222),(560,129207784612002),(568,9298167936026592124982),(569,9371810772940340797497),(571,15034212527),(572,67706708843889218244059193),(574,58035376137028564101038228),(575,6863004042621630111892),(576,66498890031610685111419036),(577,1058449279075852442),(579,126457259761755),(580,97926127704614449493590036),(581,8265006138417130700896),(582,126458871218267),(583,105565599539308),(584,1053947878135816295),(585,8634112159975696490590),(586,2089050),(587,8670811988390464225443),(588,1144037457097637950),(590,1008911880453030037),(591,139102986403996),(597,69520319019838678829621342),(599,8744625990132632584352),(600,1058472919314014374),(607,8781713156156256149680),(614,12175328522440708546626),(616,490950638130667548),(619,959373384130699413),(620,2804229396313126699027),(633,38388006895683750760808500),(635,1040435979809480727),(636,8302025743848535482519),(637,3579091739247865643085),(638,869299193969549478),(639,8707921676262193103024),(640,8389304349),(642,1058463022568456341),(644,8523522127),(646,1013420430365892761),(650,628941247662089905572129636447),(652,131406673731742),(655,4686036011200463487029),(656,314474552046665359977875750940),(658,7121285485099551572116),(659,562996687833407541),(671,54833230954618237788357117338695614482),(673,76473229055752567178887355),(675,5132034003921194654392089485680690),(679,8523413669039429681315),(680,8560302677228869173384),(683,959370086871015577),(684,2109608306844063539500590701985817),(687,71939794188743397942329500),(701,314474552858335627613573578782),(702,68726657818669),(703,373837805493084198),(704,572010485097439291),(730,1144028117692047542),(731,8523595823),(735,129208120066204),(736,819750800968704165),(752,436900846606229533),(776,8633950029289935356063),(778,129208187412646),(784,69825901322319),(785,69825095802911),(795,129208119910569),(796,15772303523),(801,1058473471284715696),(831,8523323609692205654185),(833,8523323606392395554974),(834,8302007727800892956829),(863,70126220906305177406480579),(864,38387416644909388329082962),(865,69825901060143),(866,1058449279075770522),(873,76773873942032803559751850),(874,1144028117692047546),(876,1058448729051619482),(899,69825498677279),(905,4095654622004349616158),(914,69826370871343),(920,7010586999661312336025),(925,927847638728401050),(926,6936791016167085154457),(927,69825095802939),(931,8523358239),(934,69825901109295),(941,1751970081216643102),(942,76473265944734366996922555),(944,562996688168656921),(961,572014334193713231),(981,213859441066002),(982,414377900465627161),(983,216058464321554),(984,216059135492124),(988,220457182003228),(994,1143946744703672345),(995,222656205258780),(996,60453080139243292447654036),(997,213860246470686),(999,217708537167902),(1002,7121298999747328417952),(1004,3219787),(1005,8523497503),(1007,3219805),(1012,3219739),(1017,3318049),(1021,3219821),(1030,68725181423645),(1036,3252551),(1038,2576175530366135190105703913529388),(1044,240188780256159105771911774238),(1051,828761848514101396),(1072,819747501359702073),(1083,130305014317181),(1102,69826169856097),(1164,1067474619869798548),(1165,105565599555678),(1170,215509513912350),(1174,68726725025845),(1176,869299194237984922),(1179,158883859677202),(1183,2878034374362090684444),(1186,8781708649255677542556),(1187,626468994619286449688080244892),(1188,139101912670395),(1192,15772475602),(1203,8265006136216093392916),(1209,927844339186753694),(1211,129208120066218),(1212,16040911006),(1213,1071985917487964323),(1214,112163139592373),(1217,6912958543),(1223,869299193969549462),(1224,69825498669118),(1225,1148524020402397338),(1229,14227636244),(1231,8523497551),(1232,8523472958),(1233,9371950397727291392174),(1236,16980484252),(1238,69825498570784),(1240,8523620414),(1253,69825498406967),(1255,69823804902848700724215863),(1260,121510263562434),(1263,127558852403363),(1264,70126220802705891154796680),(1267,68725651284021),(1269,1071985916682657955),(1270,213310356422684),(1271,292766415130632228),(1273,46733808017433),(1275,35738087776281),(1276,26106028066),(1277,105563922063512),(1279,8523726945),(1280,105565196853305),(1282,1040445327000658083),(1284,1071983718196240547),(1287,6174711876),(1288,51682549882905),(1293,123159530414140),(1295,102266796671027),(1300,51683153862681),(1301,56630553681942),(1303,16040058942),(1311,23576045938027306682605586),(1315,7084401006900703273116),(1318,139653682085999),(1319,8633941019887496151101),(1321,15033425982),(1322,9371950397727291424942),(1323,923343489412317364),(1324,53331817521184),(1325,4685909893919564898329),(1326,139103053717676),(1330,8523276319),(1331,68725987065885),(1332,56631157661718),(1333,864793395251372126),(1335,1040435979876753577),(1340,123156108107928),(1343,1058450378654703779),(1344,69826169856094),(1347,68726725288027),(1351,38552297673968289097303927223939907606),(1353,8707921672960772366511),(1356,71031550094847359164178591),(1358,8523571270),(1361,1139539913106489500),(1364,571987942693027887),(1367,68725986730013),(1371,1058450378654703789),(1372,15906726044),(1374,16040943774),(1378,99517682000020),(1387,106115154305177),(1388,918837140468826260),(1397,15772328131),(1400,69825297080375),(1405,122607761555607),(1406,1071983720075436230),(1407,846777347407642777),(1408,1071985919098699932),(1412,4464440855001540362265),(1413,51681744576537),(1414,959372835851509917),(1416,8560293671679284551816),(1417,8117526774615043907737),(1420,105565599555647),(1421,6308978710),(1422,32039412254177979615526942),(1423,98967321780281),(1424,1906771832616264286537480967405586),(1426,21104029974469335514477812982061695000),(1427,38386272807148185243189276),(1432,68725584338964),(1435,7121285486198861906070),(1436,109962438058089),(1437,69825297129531),(1440,129208187412678),(1442,11476992165),(1446,6308929558),(1448,69825498677327),(1450,1967604204936899590316472741904412),(1452,31435871780643095672332324),(1455,102266125508775),(1458,69825498619926),(1460,8523669583),(1465,490950638600290332),(1470,29017651170518961221894172),(1471,23576414872910430543773720),(1473,4464548950739855573017),(1482,562984042241605677),(1483,544964694721716244),(1488,98966449619093),(1489,855785096552505507),(1491,1008922877649961085),(1493,92367097372725),(1504,1135019818925662394),(1506,6308929606),(1508,6308798531),(1510,1144037464950333535),(1511,1144037462735388731),(1512,50583642480708),(1514,837753097467387927),(1515,13624737989),(1516,8117540287063797620936),(1517,113262651236535),(1520,4095645589514247020552),(1522,68725986779165),(1525,481942341645951023),(1528,13624737991),(1530,423388948615307290),(1534,105565331120222),(1536,122608969900226),(1546,436892599262306329),(1550,139101912670389),(1553,138554371817629),(1554,959370087072440473),(1561,873797844385079445),(1564,139103993299132),(1568,69825498406943),(1569,869299194237984938),(1575,571987942693027871),(1576,1751970081485447198),(1579,69824491937865),(1586,68725584339004),(1593,6510305302),(1594,8523571262),(1596,8301940156211544694937),(1598,8523571222),(1601,69826169856062),(1603,104465886920727),(1604,6510305350),(1605,56631359135817),(1606,1071983720075288745),(1607,10403119255),(1608,1062978720179380399),(1610,1040437629345521833),(1619,8523726939),(1620,130305551278274),(1622,7822369847941442863256),(1623,490950638130528284),(1631,98532140231007493773918274),(1633,112162871140533),(1634,918837140670292132),(1635,1062978718233223331),(1637,128658296528990),(1638,1139515171880214698),(1644,124808261599429),(1651,490928097672495149),(1653,571992890495352857),(1655,68726725025851),(1658,69826370789423),(1662,562996688169050185),(1663,106115020071065),(1665,68725181521949),(1670,69825901322313),(1677,490928097269751840),(1678,68726725288021),(1679,878300893853974677),(1684,959370086870974617),(1690,69825901371471),(1691,810737553594581141),(1696,571989592027619366),(1702,70126220951329077441519782),(1706,495455339820146730),(1707,1040435979809579158),(1711,102265051635863),(1717,314468810276265557482871078942),(1718,8781695141208057634991),(1719,70126220762172394527023240),(1720,864788446912536744),(1721,873787398823288983),(1724,1058448727709048926),(1728,68726725238869),(1731,107212988154007),(1732,7600959387705820774551),(1740,8634112159975964926046),(1741,123709890928812),(1743,60480119693379),(1745,9298154414233064259749),(1751,1071985919098577069),(1755,127007486189734),(1756,463922443565129759),(1761,126455112474729),(1762,8633932013241286017178),(1764,1058456974516273308),(1765,4685950432361981526046),(1778,8781708641010212880551),(1781,5704826902),(1782,71939794188730202393526444),(1783,8781713156155114905769),(1786,56826302738952798155849876),(1787,8301994215350193037460),(1791,1040432131384615062),(1792,1040435979809628329),(1794,103912238227547),(1795,869298094726373530),(1797,9371954865034578108441),(1800,139653010849862),(1810,574472490285780533497394913416),(1814,8523265057948307865736),(1816,12215083159),(1827,1053968769528283263),(1828,123159530414173),(1831,15033426015),(1833,15503868067),(1834,1044962120968724638),(1835,17047478463),(1838,15705358435),(1839,1035951068121186399),(1840,1144052858850607199),(1844,17047609406),(1846,128658296529007),(1850,1053968770064703592),(1851,959372836119945369),(1852,17047478334),(1854,7822257256849300242490),(1855,869298094457921700),(1862,1144037463138140328),(1869,105565196886077),(1872,7121267470700773654676),(1881,1144042963649233000),(1884,102263104979009),(1885,959373385405841557),(1890,869298094457921684),(1893,918840439003709588),(1899,100065759666233),(1900,139650460467310),(1901,1071985917353828522),(1902,8634085149369223168093),(1904,71939277558298949392384158),(1908,7748506298356499398804),(1911,105565599539292),(1922,105565600006207),(1925,8523418196279563821224),(1934,139653682086111),(1937,9371900852631214473310),(1942,8633923006041897058458),(1945,382851052867067929),(1951,846777347407683748),(1952,1008908579635978298),(1955,1040456322788008085),(1959,8302025742199402438809),(1960,9298167936026860560442),(1964,8670929096825860694165),(1969,1040435979876753583),(1972,139653682086112),(1973,1040448626005057685),(1976,959372836052836505),(1992,918840439406518426),(1994,810731503931039785),(2002,873798943896707223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfec1d58ccd06d9 0x34a45a2806f05da 0x3e00782130aae 0x3a037c47d0349) (w 0x2814220400f8f16 0x14ac58886548217 0x3a084c1090686 0x9041a9411b9872)) (q (w 0x16b438184a90dca 0x241c2a0861d194e 0x29743b882ed0b9e 0x1e2c08d800f08a2) (w 0x46e4fb88ba801f 0x62612e83650ae5 0x26c44678b8310b9 0xd8c092879d0916))) (q (q (w 0x75e007839106da 0x233c42e811b1149 0x79e3c681d68237 0x2242100c0f707f9) (w 0x125447a82010102 0xe441b181151e0a 0x2060f381d7001e 0x1f6463e80890a7d)) (q (w 0xef41dd83b3124a 0x211c39f885c83af 0x6241cb857283cf 0xff2100c60304ba) (w 0x8fe0f38c751c16 0x1dc3bd813d07dd 0x23209ec3ab194e 0x3224639845908b6)))) (q (q (q (w 0x237447e83af0c1a 0x79c09e82419176 0x13da09ec177047e 0x31d403b8c730756) (w 0x4f609e88cf1186 0x329c0eb85031539 0x8fc0f3824103af 0x267c22c808c8483)) (q (w 0x31d41e0854118e6 0x212446188a703d6 0x1af412088bd119e 0x58c0bb8201027a) (w 0xe441b1811500d2 0x3c60e86030996 0x2172040c79d0102 0x11346cc413d9c16))) (q (q (w 0x4f61fe842f027a 0x241c1d98f411b31 0x2274463413d827a 0x4f446788c91186) (w 0x9ac16e8ebb1ca6 0x45412e857706ee 0x112c301839106c6 0x1e740078c1d0102)) (q (w 0x22bc37e818a827b 0xecc381877b0d52 0x1de4838ca700ee 0x18340ab8a591051) (w 0x23f41d783b10a82 0x1dc35e81d71176 0x49408a823f03ce 0x11d4265839106c6))))) (q (q (q (q (w 0x1e740078c1d0102 0x1de3c588c5027a 0x29ac45280451175 0xcac305836d0932) (w 0x8042bb86fd06c2 0xe441b1811504ba 0x1dc3ce807d0996 0xfec0078c1d0c06)) (q (w 0x116007839106da 0x11dc0a08abd1bd9 0x974135832b065e 0xfec040c6f90c06) (w 0xe741c8836d008a 0x1160078c1d0f3a 0x31c17281e90039 0x5c46af847714aa))) (q (q (w 0x1bf41b080b50656 0xe4412e82010aee 0x180c1f5807d073e 0xfb43ce800f183a) (w 0x4f603b8045062e 0xa2c47e83b3115d 0x4f41fd81418756 0x1e7402283170722)) (q (w 0x1f2209ec00f00ee 0x31cc48580870c6e 0x237447e814b1916 0x2040a08c7507fa) (w 0x1e740228317027a 0xe741c88363022a 0x180c03b83eb00fa 0x1e2c462800f183a)))) (q (q (q (w 0x11605a8576801f 0x2a8c362802702f5 0xe4c69b817a804f 0x9e5d08027022e) (w 0x15cc0d2861d1af1 0x2f641954027804e 0x3364373407784ba 0xf7c0a4408197ae)) (q (w 0x1d7425a8039022b 0x2e842b5822f0db2 0x4f63bb83951292 0x4342bb8bd7065d) (w 0x1ec034410d822e 0x39405a85770ade 0x2e8405a856e822f 0x70434b414180d2))) (q (q (w 0x55e7b580628297 0x5063ce800f0282 0x124c0a5c6ab0295 0x18a0b1ce3102fe) (w 0x182c28c81631412 0x5c4075831f1802 0x2f5c05a89470656 0x5042b9857700d2)) (q (w 0x1e7408b89a9093e 0x28044b34063801e 0x37146ab848c816b 0xd6c1ca8d37045e) (w 0x31d41d58ba1016a 0x16c3ce800f00c6 0x1a2c77040b582ae 0x18447d282e7039e)))))) (q (q (q (q (q (w 0x139c24687570cce 0x11143bb89490892 0x15dc0348bd70412 0x1c0c1d580b50ae6) (w 0x18c19d8ca718ea 0x18e09289070f3a 0x2d620180eb1579 0x3b8208bc26b065e)) (q (w 0x3b6c2df822108de 0x15bc0a48bd709ce 0x12745d08d1f045e 0x12e4370414180d2) (w 0x135c0a041578cd2 0x146c16c414193d6 0x8841aa846f1dd2 0x2f5c2738edb0b7e))) (q (q (w 0x5042b9857700d2 0xeac38189eb02ae 0x50608b8c75194e 0x237464589511215) (w 0x45c19d814111fa 0x1bcc3bb8949072a 0x18e3ce800f00c6 0x29741c985cf0179)) (q (w 0x18e483806305da 0xe4c63a83ab0a85 0x151a05ec2ed14ba 0xbb41598f410536) (w 0x5047b58d988283 0x6242b5807b1352 0x3c3ce8a0105da 0xcac305891a8283)))) (q (q (q (w 0x1a40a0857717ae 0x1e7403182ed0312 0x81c7464141824a 0x135c33589450e72) (w 0x1a413780c3018a 0x2042bb856f06ee 0xe8452382430496 0x1bcc3bb8a57021a)) (q (w 0xbb4031879d001e 0x2040a089068103 0x204031834e8103 0x2f5c1bb4063920e) (w 0x2ff450484868103 0x2a7422b8ca70e06 0x6945e6825d11ea 0x18e483879d00c6))) (q (q (w 0xe4c4a4844b0a29 0x182c19280e5093e 0x2522061c2ed001e 0xbb43798777022e) (w 0x127c072835a818b 0x34dc1ab414185da 0x112c1ae85771742 0x3c0a08949072a)) (q (w 0x127a062c0c505da 0xd742b9894900f6 0xeac3c0407b8b26 0x1e7403180c3018a) (w 0xc20f8b208187 0x32fc3378e6c8007 0x267c3e788190006 0x1dec2a08a9d0266))))) (q (q (q (q (w 0x15da062c33f04ca 0x112c2978175027a 0x1bcc3bb8949072a 0x31405e807b004e) (w 0x31d465388f50412 0x1e7403184750676 0x9e48380c3001e 0x11c23186710ea5)) (q (w 0x1f3c00187af1032 0x1f6c54e8b1b124a 0x267c2db87810efa 0x9740d281770a6e) (w 0xcfc03184750007 0x241c013879d179a 0xc941d98178804f 0x182c15981eb1e82))) (q (q (w 0x1e7401382ed1236 0x11e013834f001e 0x2c6c1d581bf190d 0xc5e7878114d6) (w 0x11c12e8bcd034a 0x18c23a800f0f3a 0xe3c58907004e 0xed2007cbf112f5)) (q (w 0xc471402784ce 0x18e2eb8064808f 0x19631380931699 0xe203dc6271d71) (w 0x1b6401c4093859e 0x20c5a28afe817b 0x982041cccd1c02 0x14e43bf87db042e)))) (q (q (q (w 0x3ac16783248187 0x4ce4fd8324818b 0x20a09ec79d11e9 0x87405d40838722) (w 0x2f14043845705c2 0x65c5aa414196ca 0x87400082b110de 0x2d940538457147e)) (q (w 0x178416381411c22 0x1c2c04188831402 0x9fc45883ab0e06 0x2cec3c0877d0b6e) (w 0x11c4808bfd0006 0x23143ce8021027a 0x40108cca8003 0x157401f8bf48003))) (q (q (w 0x49400089068043 0x1fa429d80208003 0x174430784230c46 0xfe2ee84fa8043) (w 0xa3c023c79d14a5 0xeda041c907118a 0xe4016827d05e2 0xd7c13383df0436)) (q (w 0x1b644a486c506b6 0x45c6638266827b 0x2d409e82d504d6 0x2c64023413d8de6) (w 0x241c0008083027a 0x1c1c0108d6a808f 0x862e8860f0a76 0x16dc31084191639))))))) (q (q (q (q (q (q (w 0x35ac01f855b0b5a 0xfe307853b0e0e 0x1af42c0802111c5 0x22fc006803e8043) (w 0x435e88f50042 0x241c001879d008e 0x22449b40018f16 0x4411380b302ba)) (q (w 0x182c5f8832a8007 0x21ba006caf1139e 0x2f5454740219f2a 0x2bec774404795e2) (w 0x2ce7a08e7c8107 0x7fc19280eb0071 0x50613781ac827b 0x57644c8a2910a1))) (q (q (w 0x3420b1cbdb07e9 0x346194816700f2 0x129a0b8c4d90009 0x1e7c00041758b16) (w 0x5de6a0889a8003 0x5e614a86ab13c1 0xa0bdc0011209 0x14e43ed8b970876)) (q (w 0x214c46a806713e6 0x84482880d10de 0x40448240038002 0x220c010c001118a) (w 0xf7c28f88a68203 0x80c04e82e10756 0x18546b68467039a 0x1c5433186a915fa)))) (q (q (q (w 0x149c0cb8b7282ff 0x21bc429892d04da 0x2ec35e817f0006 0x18dc0bd880d0086) (w 0x238c0808883120e 0xe31f87a7024a 0x226c29c808f05a1 0x5ec48381b510a6)) (q (w 0xe001888311c6 0x2ee0d481cd04b1 0x33a001c7930005 0x97c0a340cf8642) (w 0x10428487b113da 0x12c3b5837f0702 0x29c48089070a72 0x5ec06d88830006))) (q (q (w 0x5fe3d38a008203 0x11b4504826712a1 0x99a0c4c16b07ce 0x25446d780410176) (w 0x29c31b80431162 0x40438a86630006 0x24fa001c17b1106 0x142428082d704b6)) (q (w 0x226c025821700ca 0x5fc0bd8003120e 0x162001c8e31106 0x220c24a85d513ce) (w 0x494471800302f6 0x8ac0ec812e8007 0x24fc0d581b7004e 0x92433c860b1cda))))) (q (q (q (q (w 0x105420b8bc91b3e 0x12c59885cf000a 0x2da403387ad1e66 0x10c458880d11fe) (w 0xa7c14e82170fb6 0x429c89050ea6 0xd2451f8dea80b3 0x1d4c14f829d042e)) (q (w 0x30c33b40bb8a72 0x16405d874d0e22 0x1f6c02188ff16d2 0x1660008539120a) (w 0x1222061c2d702e1 0xb5c0128061102e 0x196c32e817f0096 0x23fc29c880d00b2))) (q (q (w 0x1660008475120a 0x231424b819304d9 0x9c0df8b370042 0x2f242c3860b010e) (w 0xa7c0028415082e 0x85c3a9889b053a 0x15742ea85cf0096 0x214c4f9853900ce)) (q (w 0x448280431162 0x196c32e80c2800b 0x1d8402589f3000a 0x14e44828853060e) (w 0x2d445840058002 0x10401081c309de 0x1e9c4ec84530086 0x129c2878b1108ca)))) (q (q (q (w 0x165c00b850d0252 0x241447f8005014e 0x370c34d853308ea 0xc441890700b2) (w 0xb5c12440058002 0x10ec3d5808d13da 0x20341838f330112 0x14e467e8a2b08ba)) (q (w 0x18612480ba80b3 0x231450082d71039 0x60402c80610f4e 0x11745b487db19fa) (w 0x241446a88ff0a72 0x2d202cc00100e2 0x162030c0e51572 0xc4418907000a))) (q (q (w 0x1606d8d808007 0xc24a803b120a 0x36e43c040038002 0xc47140598c4e) (w 0xa54199821e8007 0xe001812480cf 0x2dca043c71507c1 0x1da41bf86bd0096)) (q (w 0x3924406876d028e 0x40018883120a 0x1994077400391c6 0xf54398408983de) (w 0x5e400d81c7031a 0x22618d8088811b 0xd604480670069 0x1c4a033c31b0119)))))) (q (q (q (q (q (w 0x329c3ed8c5704ca 0x19a046c54118ea 0x1aa410640678112 0x14cc0ba40898a66) (w 0x314439240b58d52 0x3e205dc623051a 0x23d430780c38a82 0x241406d86bd0f4e)) (q (w 0x2bc22140ef8002 0x78c15a8bd70af2 0x65c1408089059a 0xeac47a8b731a36) (w 0x8dc2e785d30bb2 0x3bc4628e9b13ce 0x2b408f86e30dc2 0x21bc00180431162))) (q (q (w 0x1c5433186bd0dd6 0x226000890501b6 0x23d42e987071ad5 0x430e8541120a) (w 0x40608f8b7281df 0xa5c4f78c911161 0x2314437822b032e 0x13744f3411f89fe)) (q (w 0x14cc462811f0202 0x1a6c59c80ef0f4e 0x1bac06d86bd0112 0x22600089050cde) (w 0x24143d38a8711e9 0x3a6c3b541018002 0x241448380890202 0x1c4a044c0011106)))) (q (q (q (w 0x329c4cf87db0b6e 0x3ba080c5410c3a 0x23d4307890501fe 0x241c33787a70002) (w 0x8431b8bfc81df 0x22448380ef0c3a 0x21c06d40899106 0x267c49f40ef8dd6)) (q (w 0x2c2414940ff8fb6 0x1b412b80af135a 0x27e42a28195172e 0x393c2db828501fe) (w 0x1f1c40189ed11ea 0x1dac1bf87b90fba 0x15543b485e30bca 0x241407788f507ee))) (q (q (w 0x2a42c440af8002 0x1b414989ad0a06 0x27e42a287dd172e 0x178c07f89ed0f72) (w 0xdfc1c087690b6e 0x241472789ff0ed6 0x2bc351800111ea 0x1e9c5e788b101de)) (q (w 0x220c2aa890510de 0x1b600080030112 0x27fc4d88035008d 0x3d0450f888f0a6a) (w 0x190c0b584ff115e 0x1bac06d80ef0cc6 0xd603382950d56 0x178c1e285031829))))) (q (q (q (q (w 0x1da44d8825b0e26 0x29940288a6706fe 0x6f44ff80350ed6 0x24141fb866f1c9e) (w 0x1e9c47a80671136 0x224441806d0002 0xd2c0498026806b 0x1c540b583e71922)) (q (w 0x1d2c03a8d70804f 0x11e37186a90a66 0x28a028c6630e2a 0x36c3758289004e) (w 0x40558001120a 0xc4828e9b0ed6 0x401a80891106 0x19945f883a8804f))) (q (q (w 0x1aac646821d07ca 0x9740998654806b 0x25e401a406d8512 0x9c4834035818a) (w 0x220c3cb8020804f 0x1d6013803b004e 0x1d4044c12111e9 0x40138495120a)) (q (w 0xf44056835a8147 0xdc474d86eb1162 0x220c3b6876906c6 0x241403a88f50ba6) (w 0x28c3938663092a 0x6b2013c001004e 0x182c0d6407584fa 0xbec37a81168147)))) (q (q (q (w 0x2a40308f908153 0x1864119893e815b 0x1df43bf84210afa 0x2934480814701b6) (w 0x241447f8d35155e 0xd6a057c001120e 0x30c05480610712 0x1e046bc83ab034a)) (q (w 0x39b438280431162 0x220c0018e4f13fe 0x2414483802711fe 0x3ea061c00111ea) (w 0xf9c03080f700b6 0x226c68d82b50696 0x2dcc11d87031162 0x178c0a882f50dd6))) (q (q (w 0x1dac06a89ff015e 0x974727830113ce 0x241c01388830006 0x30c74d88c511ea) (w 0x231416d8001120a 0x241444188f50186 0x30e3d380af8002 0x1df43b485a90d95)) (q (w 0x56c02e853e81ab 0x7c68d823b0bd6 0x1f7c3fd87ed0de2 0x1d3449287cb0fb2) (w 0x10c28f8b690e8e 0x15544f3892d09ba 0x9c47f88830006 0x2bc31f8905120e)))))))) (q (q (q (q (q (q (q (w 0x435e80c3118a 0x7e44180c30042 0x7a010c001009d 0x24b446240278f2a) (w 0x7c01d80db004e 0x7e0008883120a 0x21c2013c0011171 0x4380404f8002)) (q (w 0x2be000860880bb 0x2422061c00111b5 0x446640f78002 0x3fe00088a281f7) (w 0x308a055c0010155 0x45e041178002 0x4860008f50823f 0x11c2094c0011cc1))) (q (q (w 0x4155412f8002 0x54600083a28267 0x368a0adc0010661 0x404c41718002) (w 0x600080148133 0x566288cf50f95 0x492056c25d0159 0xf2c1ac401f803e)) (q (w 0x1841e980bc82eb 0x36bc2af40bd818a 0x26442db82528303 0x320a0c5c60f0ba6) (w 0x2fc013418d964e 0x9f439d40279156 0x13ca0cac061035a 0x1c1c5a8871301d2)))) (q (q (q (w 0x174c307877d0b6e 0x21a420988e681d3 0x48e2998122832f 0xb3c0b2809b0229) (w 0xe9208ac6d90072 0x6a63b486cb0b9e 0x440d78be10cf5 0x1adc05c40118ab2)) (q (w 0x16602c818e8173 0x234a0c7cf411152 0x63c056818b1a1a 0x2b20c5c3f7058e) (w 0x62c45988d7011a 0x30a021c6bd0086 0x16609480f700b2 0xb1c02c80431ce9))) (q (q (w 0x10e4838071060e 0xc02180b910a5 0x2eac1838a01036a 0xe0928883003e) (w 0x494001817f003d 0x280409240038f2a 0xe00f80030087 0xc0da8067163d)) (q (w 0x7c0218125003e 0x189c1e187808007 0x3141e98038803f 0x16610d82ae8087) (w 0x2382033c0bf1129 0x23654387690baa 0x6a2017c4cd005d 0xe1c55b40ad8c16))))) (q (q (q (q (w 0x30e15480028173 0x18e45758ebb1d41 0x218c20988b5018b 0xc45388b31176) (w 0x316062800281ef 0xdcc3c185e30319 0x241c47a890106ea 0x39740a3876b11fe)) (q (w 0x3dc6e180c501b6 0x3de2e983a6818b 0x30c483812991ea 0x6746cd848082ff) (w 0x2cc20c5c0030342 0x40e0618c650206 0x2f6c3c0860b03fd 0x4d4195418d8756))) (q (q (w 0x24fc115802d04d6 0x13cc00f85cf0bc6 0x1c447368ab914ce 0x393c4ff87030e1e) (w 0x22c448388ff11ea 0xfdc12e87a70186 0x4d60018313161a 0xfdc3d380c30251)) (q (w 0x53a09ac135120e 0x241c09a88e3017e 0x397c078413587ee 0xc2c583d681e3) (w 0x241c0f088b08353 0x8a09ac17b026a 0x13745b940238766 0x3bbc6778c8319ce)))) (q (q (q (w 0x2c6445888c50046 0x5ec483813511fe 0x3de06180f68047 0x123a09ac7950045) (w 0x33bc0ad41af81b6 0xec09a81ae836b 0x25400840238046 0x5ea008c45d1306)) (q (w 0x10a422740238046 0x84c7a78579023e 0x4d6001858f00fa 0x9420dbc2d30ea5) (w 0x4da0dec0030256 0x39fc0e981a3048e 0xc4c1a3830502a6 0x4de00181bd0d52))) (q (q (w 0x1bac06d87150819 0xd8c4be876b0a5e 0x73e00186a9026e 0x1c0c22b80fd0afd) (w 0x223c3be8a111616 0x3f645d88471e82 0x217442889cb1089 0x8c0e7889a83af)) (q (w 0x1ac07e81d70f8a 0xc01186a9039e 0x119c04e81ec839f 0x198c5a081d304f2) (w 0xc3548313068e 0x78e182800283c3 0x7b464780850649 0xd8c0f180190376)))))) (q (q (q (q (q (w 0x173c046876b04ce 0xc4c1a3814701b6 0x7840de80b10d52 0x19c44c40858006) (w 0x23648382ff00cf 0x75a033c0671149 0x21403580fd011a 0x8c35483f7039e)) (q (w 0xd1c41b40858006 0x2aa046c07d062e 0x36c09f4085810a 0x21604280b18076) (w 0x33c04640fd8f4e 0xf2046c0030d52 0x33e00181c7062a 0x13e432a833507dd))) (q (q (w 0x199c0e68e550272 0x162c29986a90352 0x1d5c343874a8273 0x15842b68ac51232) (w 0x15440dd81391b36 0x162c0468019016a 0xc06785330d52 0x3ba408c8ab8811b)) (q (w 0xb3c1918051064a 0x119c04e80cf04ce 0x73433182791682 0x11a08cc6a90c2a) (w 0x4641b387690dd6 0x23406786630e2a 0x466284857a808f 0x16dc386820b02dd)))) (q (q (q (w 0x22fc00f85390a42 0x41c4588cef06e6 0x293c04b801f8ed6 0x36c777876b06ce) (w 0x2140468047027f 0x22aa023c0fd0046 0x56c2ea88eb0e7e 0xa4412284be811b)) (q (w 0x3640e089790322 0x6a41678f470316 0xa2403685730d0a 0x1aa42c5817d04ba) (w 0xe2036c0030a66 0x6a20b7c9791bde 0x3aea0c5c6a907ca 0x91448c8f470a9e))) (q (q (w 0x366c0d082910e96 0x11c76c87030316 0x14cc354858b0d7e 0x62e0018023010a) (w 0x9743428ab900a1 0x37920c8c0030b16 0x1a1430a81d3067a 0x162c35f86f51572)) (q (w 0x1c5433185330d52 0x6460c880510006 0x366c14b89df0351 0xc03e86a9158a) (w 0x73c734874a839f 0x1daa0ebc5330d52 0x159403781e186c6 0x37405a8f0b0eae))))) (q (q (q (q (w 0x36c1b681d70032 0x3f4023818b0322 0x1be0018023010a 0xc6cd83eb0059) (w 0x9341278d2883cf 0x1720f4c00303ce 0x37405a844b041e 0x1bc08b81e90032)) (q (w 0x214011818b0322 0x1be001804701fa 0x198c3718b5f0c29 0x1aa427f82910e2a) (w 0x45e04285330046 0x119c0b78c330191 0x5c2868d6f0376 0x14cc3548597065a))) (q (q (w 0x7c08d40c98006 0x46e07e806f008e 0x46c0ad85d50335 0x56e3b58a4f1dde) (w 0x8c08b80db0192 0x45e03780fd010a 0xdac1318a651b95 0x31e43b582a702a2)) (q (w 0x19bc35e81c91572 0x11c1b680850046 0xc08b86eb01fa 0x129c277805c82df) (w 0x165c1968017055a 0x56c02ec0030a66 0x1aa408b86eb02de 0x1bc07e80850046)))) (q (q (q (w 0x1da400f842c822f 0xd3200fc76b149e 0x7a0adc0370066 0x1bc09f401f81b6) (w 0x21407e811700a2 0x6d477741178046 0x25a09fc0db1162 0x1bac1a8860b14d6)) (q (w 0xd9c3b440979572 0x165c00f86eb012e 0x3f4023806f022e 0x1da200fc0850a66) (w 0x1bc07e801f011a 0x185200fc1170dd6 0xdb4354836b0356 0x7c023876b02a2))) (q (q (w 0x3f408b86eb0046 0x293c09f811a808f 0x7c3b58769008e 0x3f403781170dd6) (w 0x50200fc0850f26 0xe4133809d028a 0x13f47b18c8f039a 0xc4c0b58bdb03da)) (q (w 0xbec0e540478006 0x1be12e86630056 0xc133819d1959 0x2367248146810b) (w 0x51a04bc1771161 0x5ac0b1409d86ce 0x11e0018313008e 0xefc5548c4f1b95))))))) (q (q (q (q (q (q (w 0x10d41f440fd8542 0x45e00187150cc6 0x3b2c03f82191d75 0x1bc37183e7168a) (w 0x1a037c0030cc6 0x1fc1798cff0f4e 0x1c5408b806f1572 0x1c5420040078006)) (q (w 0x484133800c80df 0x1cf43d3819d00ce 0x7c1fb84950046 0x25da006c0030b9e) (w 0x6c7168b5f0226 0x2ae437b8769001a 0x190c4be806f0dd6 0x18dc35582950392))) (q (q (w 0x1c38a8663064e 0x36001801f0046 0x2fc4089c2830d31 0x198c37086e3008e) (w 0x7c011800d0e2a 0x63408884ae808f 0x173c21e82671bea 0x4ec483876901a2)) (q (w 0x7424a83130f4e 0x25f437b8ab90dd6 0x292068c0030dea 0x31c2578df50286) (w 0xc194816700f2 0x19c07e80b2814b 0xfdc3d380230cde 0x25f406880a5120e)))) (q (q (q (w 0x11c37a8ab90dee 0x8c003800d003a 0xc24a86bd003e 0x71423f8b5e801b) (w 0x2fc40a584b11d76 0x198c37086e307ce 0x12c2023c0030e2a 0x32a476d842516be)) (q (w 0x1bdc03f82f30aee 0x1c5412e80471572 0x182c1ee40478006 0x7240238ba714d6) (w 0x198c00f86370d56 0x11e00680230e2a 0x8c38a801f0311 0x1b843718bf10226))) (q (q (w 0x11c00f87150cc6 0x3600688770046 0x1af4011866f0201 0x3601d8907001a) (w 0x38b40d58097120d 0x6c011832702f2 0x214a011c003003e 0x16c46a886f03be)) (q (w 0xc4c73f8ec50326 0x76c06040478006 0x39dc01140978006 0x3406d876b06c6) (w 0x84c02340238006 0x39dc00140478006 0x29419b8906814b 0x1dac4588363008e))))) (q (q (q (q (w 0x8c00f800d01b6 0x51c3d38e48803f 0x6ba00fc01f001a 0x7e00f800d801a) (w 0x7a011c2770005 0x3c8a006c00d0f2a 0x1d6a00fc3ab0f02 0xfa023c9ed164e)) (q (w 0x14ec30785d10d82 0x296386877e807f 0x11a006c00d02f5 0x3b742f183731882) (w 0x2f940a3876b0266 0x43c580404781b6 0x2262059c1ad0656 0x263a060c86d05f2))) (q (q (w 0x36c224818d1f4a 0x67417d876b02e6 0x84c1f6827706c6 0x14e00180530306) (w 0x26b43e586c311fd 0x9c6208be502b2 0x201440387f300a6 0x3417480a70622)) (q (w 0x30c0ec82c707ee 0x31e16e837680a7 0xbec2258577084e 0x346001818304ee) (w 0x7f40df80c71d75 0x112c2bb80d10576 0x9dc17d8183052a 0x20416040c78006)))) (q (q (q (w 0xbec063806902e6 0x206001818304ee 0xc0c683db065d 0x43c05184f2818f) (w 0x28e06185cf015e 0x2392057c3f7018e 0x36c0238d1d1a6a 0x27c08281ec808f)) (q (w 0x9f4063c00303e2 0x24406340d184de 0x3440574091813e 0x1c646f6409f810a) (w 0x1bd413581f10122 0x22c4023809f0056 0x3417480530102 0x312029c8f5120e))) (q (q (w 0x10ca040c3f704ba 0xcac16284fd08ee 0xfdc0518377031a 0x35a048c00312fa) (w 0x2b5c55e80910eaa 0x2e8c7d240918006 0xc5ed822903da 0x244137827d013f)) (q (w 0x37b401b809e8123 0xac56b8abd02ae 0x11c048826b0dea 0xfdc00682e9004e) (w 0x9e47a80530102 0xae429830f10dd 0x241c0068053004e 0x9c1fb8128804f)))))) (q (q (q (q (q (w 0x29a2013c9070186 0x63c45487810592 0x2e52023c00d1e82 0xc4459282a1077e) (w 0x1f2c5bf8805045a 0x11c5f286c31882 0xfdc00680a700d6 0xc06180f11a6a)) (q (w 0x14e76b800c808f 0x241c023c04711e9 0x14e01381d900a6 0x10244308269008d) (w 0x1e9c0138053001a 0x11e15c8092804f 0xb2013c02702f5 0x47c0b881a1021a))) (q (q (w 0x60c024821307da 0xc34001800d05d2 0x32024c027001a 0x9c5d34053861a) (w 0x84a024c0490103 0xc02988f51c0a 0x20402480270123 0x2c070404982f6)) (q (w 0xba4048883704ba 0xfb40b8811f00fa 0xc00680a10426 0x230c05f88be8103) (w 0x24e00684790123 0x219443683f910d1 0x11cc0408092813f 0x20600680270092)))) (q (q (q (w 0x24e07d830b009d 0x9c00680490102 0x36414881fc8093 0xf5c34281bf033a) (w 0xc0c1817d0b16 0x340be830c8103 0x28e0018049004e 0x142431f807b0025)) (q (w 0x23143a688e311aa 0x7dc03888ff120e 0x7640248027014e 0x9c02980030146) (w 0x19540ad8a548027 0x9740b4853305be 0x6146fb802d026a 0x20dc08f824b02e2))) (q (q (w 0x1f410983ed0b1e 0x7d400640498006 0x32009c0270026 0x4e013801303f6) (w 0x36dc0018435012d 0x9e00181c70cfe 0x28146e480990ed5 0xfb47508363168a)) (q (w 0x58c56b807d0426 0xc01382e9161a 0x340bd80270056 0x102c0f140278026) (w 0x286a029c6ab038e 0x115426588b104aa 0x11ac27a8319086e 0x25e07b88e080f7))))) (q (q (q (q (w 0x99c03d40a38082 0x13f44c781cd1f4a 0xba40b1812b0756 0x28c5298003001a) (w 0x4c1fb80a7037a 0x14c006802b004e 0x9e483817b0026 0x9a015c04111c5)) (q (w 0x4ac6c440278f4e 0x1b546a681430262 0x33c0e38e011bfe 0x2312029c0030d56) (w 0x5ca03dc09f0616 0x73401e845f089e 0x20dc08f81710016 0x1ec03e821307da))) (q (q (w 0x14c04984730142 0x3401382e90026 0x28bc347400b8006 0xeac0658c3308ce) (w 0xd1c1fa81650136 0x1aa42cb81d304f2 0xf6001812b05d2 0x9f416f8de50165)) (q (w 0x30ca03dc6d50572 0x8e455c81cd07ce 0x59404d815f05c6 0x1c5403d83f504e2) (w 0xf400e802b035e 0x24c09580a708e6 0x14c00580a10092 0x3401382e90026)))) (q (q (q (w 0x14a43a5400b8006 0xbe407f401d8e3e 0x1cc0014027809e 0x340058ed6807b) (w 0x126001800b00d6 0x13e00181e11ced 0x1240bd811701b6 0x7440d940538026)) (q (w 0x1e40b383990196 0xa54355806f1572 0x2340bd406f8006 0x2c029813b00de) (w 0x4c024800d05d2 0x14e1b18a1a8093 0x3400580491dad 0x26402740498f4e))) (q (q (w 0xfdc00680f7000e 0x9c4e58066800f 0x30400380c10812 0x9c00988b107ee) (w 0x34430806b0812 0x1e9c00180490016 0x1e006800b03f6 0x31e40648ab900b9)) (q (w 0x70a005c0030d56 0x3614c82b904e6 0x5ea009c795000d 0x4c003803b035e) (w 0x1e043058194800f 0x1b1448383ab04ce 0x1c1c280611262 0x28c47540138006))))))))) (q (q (q (q (q (q (q (q (w 0xfdc04680130082 0x39240778768804f 0x1e9c3ca80268093 0xc00380a71ee2) (w 0x182c03a402782f6 0xeac1ef87810072 0x13e003806106b6 0x103a02ec0270155)) (q (w 0x1b143358cc30dea 0xf41e3406b8446 0xf636f826f0dae 0x18436c8053009d) (w 0x67424b406f800e 0x4ac6a640738006 0x1c403aca6f038e 0x1e6001832d0d36))) (q (q (w 0x6b40a187030079 0xeac4d183f30efe 0x14c1af81d506b6 0xf6003806104ce) (w 0x14e001806100d5 0x18403983d90229 0x1d2035c00303e6 0x3acc001832d0d56)) (q (w 0x1740fb807900d6 0x266a035c003000e 0x14cc253843902fa 0xc35b80170b2e) (w 0x3471880cd00b6 0x31e4156802d0246 0x5c35b800b0b2e 0xc035805d065a)))) (q (q (q (w 0x10c13582f68017 0xabc006c267065e 0xc0f9806100a6 0x14e462b857a802f) (w 0x240446a874706f6 0x52039c8e3118a 0x224c46c8a650a12 0x14e462b801480eb)) (q (w 0x2ff4480889b0c4e 0x238c2f389ed00ea 0x1dac1be837b028e 0x36c0be8027118a) (w 0x241c0018007002e 0x5ec02e806b0016 0x56053802a8017 0x30941b182fd0ed9))) (q (q (w 0x3472015c003065a 0xac47a88e3007e 0x52015c9070016 0x2c015800302fa) (w 0xc7c0fc400b82f6 0x111c0168ad9033e 0x2c4c2ba82f305f6 0xc03e825d0b26)) (q (w 0x9e41ef82148057 0x1c029803c807f 0x36c68e81e480d7 0xfa035c8e300d6) (w 0x15a01fc6a90256 0x84c41b836300a6 0xc03e8007062e 0x14c13380bc80eb))))) (q (q (q (q (w 0x16602c835e80f3 0x3201fc03f0005 0x391c006c06100a6 0xeb203dc0030b9e) (w 0x23fc480837b0f06 0x179c049ce5d118a 0x1e406d876b11c6 0x2666e180070b9e)) (q (w 0x14c36c8267009d 0x1db40a3836300c2 0x2660038099009f 0x2c013803f120e) (w 0xfe003802b00ba 0x1a006c00d0005 0x164006407b80f6 0x51c1b1805980c2))) (q (q (w 0x1c03d809b8eda 0x14243a3857a80f7 0x462051c89f013f 0x226c480837b00ca) (w 0x1dac01388e3118a 0x1c2e7800d01b6 0x51c375805080cb 0xac03d80650ed2)) (q (w 0xfc4838027000e 0x79a015c05d0016 0xfb4109824b071e 0x17400380150006) (w 0x1874255403f8056 0xcf2028c0070352 0xd7c2da805f0012 0x86c1ac86d3044a)))) (q (q (q (w 0x18042fe8147071a 0x1c02885cf1b36 0x2d1413a40518006 0xfac1028cc315b2) (w 0x17e001807d0b2e 0x39c6b983ab0291 0x25e4329864d03ae 0x246456c874b033e)) (q (w 0x1afc02f8d9b0bfa 0x165c00386a9039e 0x9c01f805d0a66 0x17e001807d0016) (w 0x17402f8051120d 0x54013803f0056 0x13c003402b8056 0x36c039876a807f))) (q (q (w 0x1c01f85cf00f2 0x1740138075120e 0x15a01fc00b0056 0x15e45eb84ef06de) (w 0x92c1b18cc31b36 0xfb41098837168a 0xc5c003807d0b1e 0x2c01f80150006)) (q (w 0xa005c02b00ba 0x9c104402b81ea 0x2c02e89070056 0x1c032809a804f) (w 0x9c005805d002a 0x32005c17b120e 0xd1445f4015855e 0x5ec058800a804f)))))) (q (q (q (q (q (w 0xa005c00b0f26 0xc9c001402b862a 0x13e0ce8002807f 0xa028c19f0005) (w 0xe140014057856e 0x17e1c6800280bb 0xa032c2bf0005 0x24c400140738586)) (q (w 0x1e603f800280eb 0xa03ec3130005 0x20dc001407f8faa 0x29e58680028137) (w 0xa057ccc50005 0x380400140b19986 0x2f66ff80028167 0xa05fc14d0005))) (q (q (w 0x58400140c19e7e 0x31e0f98002818b 0xa064c0c30705 0x49c00140cb83f2) (w 0x2de05b8002819b 0xa068c4350005 0x3aec00140d782a6 0x39e4c9800281c3)) (q (w 0xa077c1990005 0x3b400140f19cfe 0x30e061841a81db 0xa07ac1870005) (w 0x3d1c00140f79886 0x3f6175800281f7 0xa07fc3390005 0x3d6400141058a4a)))) (q (q (q (w 0x43e1eb8002821b 0xa088c5050005 0x109c00141138306 0x45e1848002822b) (w 0xa08cc4070005 0x1044001411b86a6 0x47e10489068007 0xd6c03c82f30239)) (q (w 0x1840588023005a 0x2c00b80c70152 0x36c08ec25d000e 0x48e53c807e8243) (w 0x31c07f81110209 0x49e06d8111800e 0x23d4040cd9b0101 0x187468680f911aa))) (q (q (w 0x1af4483802b0a82 0x48406d8007018e 0x4a6080890a81f3 0x161c15182a502a9) (w 0x150430d861f036e 0x229442e8a29011e 0x4a407c88c50412 0x36c35e800b024e)) (q (w 0x49c186408f8242 0x412047c00b011e 0xec04740f9816e 0x39b406a408f81b6) (w 0x35672e89071202 0xbec16e8f1d0655 0x8406c8eb28243 0x2dc011808f0242))))) (q (q (q (q (w 0x3e408a8003014e 0x1c02e803f01fe 0xcc02640038222 0x39c1e8800901ee) (w 0x4540888003092a 0x3fc07680a701f2 0xe003805d007e 0xb422484b907fd)) (q (w 0x19403c81151572 0x846cd876b06c6 0x1c063808f0056 0xc08e811f023a) (w 0x3da40408eb28043 0x84003802b018a 0x23fc24889068067 0xc0108033009b))) (q (q (w 0x226a019c03b0043 0x260c1bd893f17d6 0x23fc4628901012a 0x17642ed876b10a6) (w 0x1c01980010ed2 0x1254001808f0016 0x136c08140038042 0xcfc3b6855b047a)) (q (w 0x8629d85d5000e 0xce1e6822101ed 0x241c4808e6d1aa9 0x23e064823111fe) (w 0x381c03a860b003d 0x1740428061032a 0x7e003800b007e 0x862ea80210ed1)))) (q (q (q (w 0xc47183f7003e 0x17a42f3808e803f 0x1c19f876b028e 0x238c00f808f81b6) (w 0x241a00fc00307ee 0x1bc483403d807a 0x2c0038085002e 0x1da2042c02b0006)) (q (w 0x340c1bd855b195e 0x23142a085d518ca 0x14c042803c812b 0x1c4718095002e) (w 0x5e00f80030d7a 0x238c2f38093120d 0x7c001876b028e 0x238a00bc01701b6))) (q (q (w 0x1064017401f8006 0x1ee441087eb025a 0x2cc43b484db004a 0x1db42ad837d06f6) (w 0x1754003833f0042 0x1af400f80218a76 0x125200fc017092a 0xc00b801f013a)) (q (w 0x5d45a280f08007 0x434041401780ba 0x9740308053032a 0x1c575805d0016) (w 0x57430e88fc803f 0xf3c54c402f8016 0xba01ec05d01de 0x5c00f85d30f4e))))))) (q (q (q (q (q (q (w 0x101405c401f800e 0xd2c070809b020a 0x2af400f87690dd6 0xc0038aeb007a) (w 0x1b4c5a280be803f 0x1bac1b181171526 0x37400387690eda 0x46a01ec0030016)) (q (w 0x184058835f168a 0x3ca041c25d0152 0x1c17e876d06c6 0xd2c39c8286810b) (w 0x24e2c58533021e 0x21cc42e801111b9 0x422008c27b0016 0x1bd455c80b10e86))) (q (q (w 0x162c08780930446 0x18fc00c85cf0022 0x2c0508129010a 0x7c00180830d7a) (w 0x15042d84095800e 0x1c6406986e50952 0x366c10d834306be 0x1bac1b180110126)) (q (w 0x6404a87690eda 0x28409480850c7e 0xc04186bd0016 0x33204ac007003e) (w 0x44049809b8dea 0x25406e803d0b9e 0x20c09480850c7e 0xc00c801f0142)))) (q (q (q (w 0x4600386bd0016 0x7e010809711d5 0x1aa01ec02111c5 0x1ae483801100de) (w 0x842037c05f0905 0x21cc485885d0362 0x11c1d5878100ce 0x65470380750c16)) (q (w 0xc1fb805d0066 0x99c030800b0022 0x1aa023c00700a6 0x11c003805304ce) (w 0x3403782ae808f 0xf40038061008e 0x2a02006c6bd0022 0x241c4808e6d015a))) (q (q (w 0x4672e80db11fe 0x2392023c00d04ba 0x1c19f88eb032e 0x3402383f7011e) (w 0x3404640538006 0x18404c807a80c3 0x241c0298003008e 0x3406d80d4808f)) (q (w 0x6c411a400d808e 0x32443788ff1136 0x1da42ed85d9067e 0x4430876b092a) (w 0xc0058007001a 0x22c492404781b6 0x226c02d8b5903ba 0x214c43788ff1202))))) (q (q (q (q (w 0x2fc3d880650326 0x11c1fb837b01ba 0x1da42ed85d91cba 0x21843b58363092a) (w 0xc00580070002 0x274006803b01b6 0x600684950076 0x5b408280790301)) (q (w 0xe6d781190696 0x1e4082840514fd 0xc37a8ab9019a 0x433187151b5e) (w 0xd6a001c00700ba 0x740b687a70246 0x1aac011829501a2 0x36003805d0016))) (q (q (w 0x69c3418467063d 0x7607586a91b6e 0x214c43780df11a9 0x1cc02d801d1136) (w 0x1d407b8b450506 0x3400b800b00ba 0x1ca00ec0070002 0x11a42e084a10ad6)) (q (w 0x1aa46db81bb0a5a 0x1a473c8076808f 0xeac0b683cd008e 0x1c02e8017003a) (w 0x2c0a385cf0032 0x5fc0018001001a 0x4a001c7a707ee 0x1af400183f7003e)))) (q (q (q (w 0x8408088ea8027 0x1c546d78013002a 0x19bc00386bd0cc6 0xc04680010006) (w 0x47404140038f4e 0x8240e44013800e 0x4c0008637002f 0x6ec014401d8006)) (q (w 0x36bc6cd858b0352 0x282200fc6630e2a 0x3e3318461001e 0x68c07084b9015d) (w 0x1c370834b01ea 0x37404d800b01ba 0x64055801f001e 0xc0058013003a))) (q (q (w 0x433187151b5e 0x54055400f800e 0x198c38a8daf0006 0x3c01e8001000e) (w 0xaf401c400f8d7a 0x40200ec31f038a 0xdec4f689070176 0x199418f80448043)) (q (w 0x9743ab8e5301f6 0x36c3b485cf0053 0x60038001001e 0xdec4f680bb1201) (w 0x1dac0838907118a 0xc3b480010bb2 0x2402000c00f01b6 0x36c3b5837b013e)))))) (q (q (q (q (q (w 0x238c00188c5120e 0xd0a000c00f0002 0x10f4085825900ae 0x2c2308223039a) (w 0x2c2001c0070cc6 0xa43ab80d705f6 0x3da007c25d0056 0x28444284039968a)) (q (w 0x10c1f1860b025e 0x1da42e785df027a 0x2c01980870dd6 0x1f41814033800e) (w 0xf6003805d0016 0x29fc177844102d9 0x17413382230d8a 0xec3c980888087))) (q (q (w 0x5ec0008045892a 0x5402f80588003 0x14e1dd80a4802b 0xcaa02bc53b00c5) (w 0x1fc72b82fb05ba 0x3cb41bc8a790012 0x41407080ed00ba 0x3643ca800b0046)) (q (w 0x29c05b80ff034a 0x4440038071007e 0x2aa011c0011b86 0x1c063802b0102) (w 0x46e180710046 0xfc011811e807f 0x24008403f8026 0x384089839b06f2)))) (q (q (q (w 0x19403c80c1009e 0xfc06d876b06c6 0x40038dc30056 0x114011803f009a) (w 0x1da426d80c28013 0x1e9c7248a0f0eda 0x244718007067e 0x2dca008c3f702f6)) (q (w 0x1af411e804b0a02 0x39240a3876d0ed2 0x8e0bd800911c6 0x31946c0805709a1) (w 0x542ea804117a2 0x15ea01fc0070d7a 0x1f6c48088c506f6 0x1063b585390a12))) (q (q (w 0x241c011803f01b6 0x440bd800911c6 0x125401d80048023 0x5ec00488e30022) (w 0xc92004c00d000b 0x360ea835b1346 0x24002806d0155 0x8e00480aa8023)) (q (w 0xa4407e81c10039 0x18fc5be84cb005a 0x3407580e50046 0x1dac1b1810706f6) (w 0x173c008801b118a 0x36c12e85550002 0x1c0028013001e 0x4c0a380090016))))) (q (q (q (q (w 0x140018016801b 0x843b5400f8012 0x1764462800f01b6 0x24002866f0bb6) (w 0x2c4294009801a 0x2400781468023 0xcc0024009801a 0x1e9c0048048801b)) (q (w 0xba007c007000a 0x5e002866f01d2 0x3c2ea81470392 0x2447183f70f4e) (w 0x3e0038005192a 0x3c00380150155 0xc415181b8802b 0x1d1c67583691342))) (q (q (w 0x239c013889500a6 0x19bc42688bf11d6 0x6e00580e3000a 0x1a9200ec74718a1) (w 0x23141bd8025105e 0x1dac083801b0bce 0x423a80cf028e 0x1400481d90cde)) (q (w 0x6e00a80db001e 0xd40a18d8700a9 0x2f401580b3038e 0x8600380050016) (w 0xee43bf801d1201 0x27b401089070146 0x39242f385e906f6 0x238c0a3876b0b9e)))) (q (q (q (w 0x5406d801b118a 0x23d200ac00f0012 0x238c0088a5b007e 0x3c00481c9118a) (w 0x2400a809d002a 0xfdc0554009808a 0xc009801f002e 0x241c0058019000e)) (q (w 0x240008b39000a 0x5c021800c8007 0x241c1fb803d007e 0xc4718005000e) (w 0x392472783f0801b 0x238c006803f0122 0xe483800b0006 0x1d407b80eb12e5))) (q (q (w 0x389418c802d02da 0x15ac070841d08ce 0x434d80fb00f2 0x3612e8007000a) (w 0x15dc0658447063d 0x1c087800d020a 0x11c0b6400d84ba 0x2c00c807503aa)) (q (w 0x2ce400287a7026e 0x3e000800700ba 0x1c0b680390d05 0xdc0234011800a) (w 0x3400780eb0022 0x4dc0a380170b9e 0x1c1fb805d0f4e 0x2ce40058019000a)))))))) (q (q (q (w 0xc0048001120e 0xa400182ca801b 0x2140018005000e 0x6ec1658138801f) (w 0x64002800f0b16 0x2c00180011672 0x14406c40118012 0x19403c856501c2)) (q (w 0x1afc22580b1015e 0x3c2c58533016a 0x1c006801101ba 0x2c00c80050d36) (w 0x600480011672 0xc06d8d1d029d 0x238c020800111c6 0x241c00180db0002))) (w 0x92817b008a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h58 h59 h61 h64 h89 h107 h114 h120 h122 h123 h125 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1000,(R (R Z1613 u64 64) u160 160),Z2368⟩,⟨⟨(R Z468 u66 66),Z4055,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1174,(R (R Z1824 u44 44) u164 164),Z2624⟩,⟨⟨(R u6 Z648 6),(R (R Z4148 u50 50) u114 114),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1388,(R u7 Z1976 7),(R Z2804 u114 114)⟩,⟨(R u1 Z806 1),Z1500,(R u43 Z2188 43),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3670,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1045,(R u1 Z1659 1),Z2396⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4074,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u57 Z1229 57),Z1848,Z2657⟩,⟨(R u7 Z688 7),Z1409,Z2022,(R u120 Z2839 120)⟩,⟨Z882,Z1528,(R Z2272 u107 107),(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4015,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1089 70),(R (R Z1716 u2 2) u50 50),Z2439⟩,⟨⟨Z567,Z4093,Z567,Z567⟩,(R (R Z1319 u89 89) u122 122),Z1892,Z2703⟩,⟨(R u71 Z727 71),Z1430,(R u57 (R u43 Z2076 43) 57),(R u128 (R u120 Z2894 120) 128)⟩,⟨Z928,Z1549,Z2317,Z3373⟩⟩,⟨⟨⟨Z431,Z4033,Z431,Z431⟩,(R u7 Z1127 7),(R u43 Z1763 43),(R u57 Z2506 57)⟩,⟨⟨Z612,Z4115,Z612,Z612⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1938 70),(R Z2747 u125 125)⟩,⟨Z769,(R (R Z1480 u89 89) u125 125),Z2148,Z3098⟩,⟨(R Z976 u148 148),Z1573,Z2342,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,(R u128 Z1623 128),Z2381⟩,⟨⟨(R u43 Z478 43),Z4060,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1194,Z1829,Z2633⟩,⟨⟨(R u70 Z661 70),Z4156,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,(R u71 Z1991 71),Z2819⟩,⟨(R u65 Z828 65),Z1510,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3743,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1055 u69 69),(R u65 Z1675 65),Z2410⟩,⟨⟨Z528,Z4078,Z528,Z528⟩,Z1269,Z1852,(R u120 Z2679 120)⟩,⟨(R u7 Z697 7),Z1413,(R u120 Z2040 120),Z2844⟩,⟨(R (R Z897 u66 66) u114 114),Z1533,Z2278,(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4019,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1097 70),Z1724,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z575,Z4097,Z575,Z575⟩,Z1328,(R Z1902 u69 69),Z2712⟩,⟨Z735,(R (R Z1450 u61 61) u157 157),(R u57 Z2083 57),(R u128 (R u120 Z2903 120) 128)⟩,⟨Z935,Z1555,(R Z2326 u125 125),Z3380⟩⟩,⟨⟨⟨Z440,Z4037,Z440,Z440⟩,(R u71 Z1142 71),Z1778,(R u121 Z2531 121)⟩,⟨⟨Z619,Z4121,Z619,Z619⟩,Z1375,(R u70 Z1946 70),(R Z2752 u125 125)⟩,⟨Z778,Z1484,Z2156,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z980,Z1579,Z2348,Z3443⟩⟩⟩,⟨⟨⟨⟨Z161,Z3632,Z161,Z161⟩,Z1031,(R u128 Z1633 128),(R u43 Z2387 43)⟩,⟨⟨(R u43 Z490 43),Z4064,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u120 Z1202 120),Z1836,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z670 70),Z4166,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1396,(R u71 Z1999 71),Z2824⟩,⟨(R Z840 u89 89),Z1514,Z2263,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3811,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1065 6),(R u65 Z1682 65),Z2422⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R (R Z4083 u50 50) u114 114),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1293 u58 58) u154 154),(R Z1876 u5 5),Z2683⟩,⟨(R u7 Z704 7),Z1417,(R u120 Z2051 120),Z2849⟩,⟨Z907,Z1537,(R (R Z2301 u61 61) u173 173),Z3320⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4024,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1105,(R (R Z1743 u66 66) u114 114),(R u128 Z2469 128)⟩,⟨⟨Z579,Z4102,Z579,Z579⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1915 6),(R (R Z2726 u61 61) u181 181)⟩,⟨Z749,Z1456,(R u121 Z2107 121),(R u57 Z2928 57)⟩,⟨(R Z945 u67 67),Z1564,Z2330,Z3386⟩⟩,⟨⟨⟨Z451,Z4046,Z451,Z451⟩,(R u71 Z1150 71),(R (R Z1797 u67 67) u107 107),Z2606⟩,⟨⟨(R Z628 u69 69),Z4138,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1380,(R u70 Z1951 70),(R (R Z2776 u50 50) u56 56)⟩,⟨(R Z789 u72 72),Z1488,Z2165,(R u128 Z3198 128)⟩,⟨Z985,Z1584,Z2359,Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3645,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1037,(R u1 Z1647 1),Z2392⟩,⟨⟨Z503,Z4069,Z503,Z503⟩,(R u57 Z1220 57),Z1840,(R Z2646 u123 123)⟩,⟨(R u70 Z677 70),Z1405,(R u71 Z2004 71),(R u120 Z2835 120)⟩,⟨(R (R Z868 u2 2) u50 50),Z1519,Z2268,(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3824,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1074 6),Z1693,(R Z2431 u107 107)⟩,⟨⟨Z556,Z4088,Z556,Z556⟩,Z1307,Z1884,Z2693⟩,⟨(R u71 Z720 71),Z1423,(R u57 (R u43 Z2067 43) 57),(R u128 (R u120 Z2890 120) 128)⟩,⟨(R Z921 u3 3),Z1541,Z2306,Z3327⟩⟩,⟨⟨⟨(R Z417 u89 89),Z4029,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u7 Z1118 7),(R u43 Z1748 43),(R u57 Z2499 57)⟩,⟨⟨(R Z602 u5 5),Z4108,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1354,(R u6 Z1923 6),Z2738⟩,⟨(R Z760 u8 8),(R (R Z1476 u89 89) u125 125),Z2135,Z3052⟩,⟨Z951,Z1569,Z2337,Z3413⟩⟩,⟨⟨⟨Z459,Z4050,Z459,Z459⟩,(R u71 Z1156 71),Z1805,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),Z4142,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1384,(R u7 Z1967 7),Z2787⟩,⟨(R u1 Z795 1),Z1494,(R Z2169 u122 122),Z3211⟩,⟨Z993,Z1590,Z2363,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1001,(R u128 Z1617 128),Z2372⟩,⟨⟨(R Z469 u66 66),(R (R Z4056 u50 50) u114 114),(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1186 u8 8) u56 56),(R (R Z1825 u44 44) u164 164),Z2627⟩,⟨⟨(R u6 Z650 6),(R (R Z4150 u50 50) u114 114),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,(R u7 Z1977 7),Z2806⟩,⟨(R u1 Z811 1),Z1502,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3689,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1048,(R Z1661 u161 161),Z2398⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4075,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u57 Z1231 57),Z1849,Z2667⟩,⟨(R u7 Z691 7),Z1410,(R (R Z2034 u8 8) u56 56),(R u120 Z2840 120)⟩,⟨(R (R Z894 u66 66) u114 114),Z1529,(R Z2273 u107 107),(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4016,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1091 70),(R (R Z1718 u2 2) u50 50),Z2450⟩,⟨⟨Z568,Z4094,Z568,Z568⟩,(R (R Z1320 u89 89) u122 122),Z1895,Z2704⟩,⟨(R u71 Z729 71),Z1434,(R u57 (R u43 Z2078 43) 57),(R u128 (R u120 Z2896 120) 128)⟩,⟨Z929,Z1550,Z2320,Z3375⟩⟩,⟨⟨⟨Z433,Z4034,Z433,Z433⟩,(R u7 Z1129 7),(R Z1769 u3 3),(R u121 Z2525 121)⟩,⟨⟨Z613,(R (R Z4116 u50 50) u114 114),Z613,Z613⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1940 70),(R Z2748 u125 125)⟩,⟨Z771,Z1481,Z2150,(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z977 u148 148),Z1575,Z2343,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3610,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1019,(R u128 Z1626 128),Z2382⟩,⟨⟨Z480,Z4061,Z480,Z480⟩,(R u120 Z1196 120),Z1830,Z2636⟩,⟨⟨(R u70 Z664 70),Z4157,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,(R u71 Z1993 71),Z2820⟩,⟨(R u65 Z830 65),Z1511,Z2260,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3746,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1057,(R u65 Z1676 65),Z2411⟩,⟨⟨Z529,Z4079,Z529,Z529⟩,Z1275,Z1866,(R u120 Z2680 120)⟩,⟨(R u7 Z700 7),Z1414,Z2042,Z2845⟩,⟨Z898,Z1534,Z2283,Z3317⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4020,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1100 70),Z1730,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z576,Z4099,Z576,Z576⟩,Z1334,Z1905,(R (R Z2721 u61 61) u181 181)⟩,⟨Z739,(R (R Z1451 u61 61) u157 157),(R u121 Z2096 121),(R u120 Z2908 120)⟩,⟨Z937,Z1561,(R Z2327 u125 125),Z3382⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4039,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1144 71),Z1784,(R u121 Z2532 121)⟩,⟨⟨Z622,Z4122,Z622,Z622⟩,Z1376,(R u70 Z1947 70),Z2753⟩,⟨Z784,Z1485,Z2158,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z981,Z1581,Z2351,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3633,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1032,Z1634,(R u43 Z2388 43)⟩,⟨⟨(R u43 Z493 43),Z4065,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u120 Z1204 120),Z1837,Z2643⟩,⟨⟨(R u70 Z673 70),Z4167,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1402,(R u71 Z2000 71),(R Z2829 u56 56)⟩,⟨Z845,Z1516,Z2264,(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3816,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1067 6),(R u65 Z1684 65),Z2424⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4084,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1294 u58 58) u154 154),Z1880,(R u120 Z2690 120)⟩,⟨(R u7 Z706 7),Z1418,(R u120 Z2054 120),Z2850⟩,⟨Z913,Z1538,(R (R Z2302 u61 61) u173 173),Z3321⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4025 u50 50) u114 114),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,(R (R Z1744 u66 66) u114 114),(R u128 Z2477 128)⟩,⟨⟨Z580,Z4105,Z580,Z580⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1918 6),Z2732⟩,⟨Z751,Z1457,(R u121 Z2109 121),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z947 u67 67),Z1565,Z2332,Z3388⟩⟩,⟨⟨⟨Z453,Z4047,Z453,Z453⟩,(R u71 Z1152 71),(R (R Z1798 u67 67) u107 107),Z2610⟩,⟨⟨(R Z631 u69 69),Z4139,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1381,Z1952,(R u120 Z2781 120)⟩,⟨(R Z790 u72 72),Z1490,(R Z2166 u122 122),(R u128 Z3199 128)⟩,⟨Z986,Z1585,Z2360,Z3473⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3651,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1039,(R u1 Z1649 1),(R u43 Z2393 43)⟩,⟨⟨Z506,(R (R Z4070 u50 50) u114 114),Z506,Z506⟩,(R u57 Z1223 57),Z1841,Z2647⟩,⟨(R u70 Z679 70),Z1406,Z2005,(R u120 Z2836 120)⟩,⟨Z872,Z1520,Z2269,(R u128 Z3302 128)⟩⟩,⟨⟨⟨Z368,Z3854,Z368,Z368⟩,(R u6 Z1076 6),Z1695,(R Z2433 u107 107)⟩,⟨⟨Z557,Z4089,Z557,Z557⟩,Z1312,Z1886,(R Z2697 u114 114)⟩,⟨(R u71 Z721 71),Z1426,(R u57 Z2070 57),(R u120 Z2891 120)⟩,⟨(R Z924 u3 3),Z1543,Z2307,Z3328⟩⟩,⟨⟨⟨Z421,Z4030,Z421,Z421⟩,(R u7 Z1120 7),(R u43 Z1751 43),(R u57 Z2502 57)⟩,⟨⟨(R Z604 u5 5),Z4111,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1356,(R u6 Z1924 6),Z2739⟩,⟨(R Z761 u8 8),(R (R Z1477 u89 89) u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 Z3095 128)⟩,⟨Z963,Z1570,Z2339,Z3415⟩⟩,⟨⟨⟨Z460,Z4051,Z460,Z460⟩,Z1158,Z1806,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u6 Z642 6),Z4145,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1385,(R u7 Z1968 7),Z2788⟩,⟨(R u1 Z798 1),Z1496,(R u43 Z2181 43),Z3231⟩,⟨Z995,(R (R Z1609 u64 64) u160 160),Z2365,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3581,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1002,(R u128 Z1620 128),Z2374⟩,⟨⟨(R Z472 u66 66),Z4057,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1187 u8 8) u56 56),Z1827,Z2630⟩,⟨⟨(R u6 Z651 6),(R (R Z4151 u50 50) u114 114),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1390,(R u7 Z1978 7),Z2817⟩,⟨(R u65 Z821 65),Z1508,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3690,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1051 u69 69),(R u65 Z1670 65),(R u43 Z2399 43)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4076,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u57 Z1232 57),Z1850,(R (R Z2670 u50 50) u56 56)⟩,⟨(R u7 Z694 7),Z1411,(R (R Z2035 u8 8) u56 56),(R u120 Z2841 120)⟩,⟨(R (R Z895 u66 66) u114 114),Z1530,(R Z2274 u107 107),(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4017,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1093 70),Z1720,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z569,(R (R Z4095 u50 50) u114 114),Z569,Z569⟩,(R Z1321 u122 122),(R Z1900 u69 69),Z2706⟩,⟨(R u71 Z730 71),Z1440,(R u57 (R u43 Z2080 43) 57),(R u128 (R u120 Z2900 120) 128)⟩,⟨Z931,Z1552,(R Z2323 u125 125),Z3376⟩⟩,⟨⟨⟨Z434,Z4035,Z434,Z434⟩,(R u7 Z1130 7),Z1773,(R u121 Z2528 121)⟩,⟨⟨Z616,Z4117,Z616,Z616⟩,(R Z1373 u123 123),(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨Z772,Z1482,Z2152,Z3158⟩,⟨Z978,Z1576,Z2345,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3611,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1025 u5 5),(R u128 Z1628 128),(R u43 Z2383 43)⟩,⟨⟨(R u43 Z481 43),Z4062,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u120 Z1198 120),Z1832,Z2639⟩,⟨⟨(R u70 Z667 70),Z4160,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,(R u71 Z1994 71),Z2821⟩,⟨(R u65 Z834 65),Z1512,Z2261,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3756,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1060 6),(R u65 Z1679 65),Z2412⟩,⟨⟨Z535,Z4081,Z535,Z535⟩,(R (R Z1291 u58 58) u154 154),(R Z1874 u5 5),Z2681⟩,⟨(R u7 Z701 7),Z1415,(R u120 Z2043 120),Z2846⟩,⟨Z902,Z1535,(R (R Z2297 u61 61) u173 173),Z3318⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4021,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1102 70),(R Z1741 u66 66),(R u128 Z2464 128)⟩,⟨⟨Z577,Z4100,Z577,Z577⟩,Z1336,(R u6 Z1912 6),(R (R Z2722 u61 61) u181 181)⟩,⟨Z745,(R (R Z1453 u61 61) u157 157),(R u121 Z2098 121),(R u57 Z2926 57)⟩,⟨Z939,Z1562,(R Z2328 u125 125),Z3384⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4040,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1146 71),(R (R Z1794 u67 67) u107 107),(R Z2537 u114 114)⟩,⟨⟨Z625,Z4132,Z625,Z625⟩,Z1378,(R u70 Z1949 70),Z2761⟩,⟨(R Z786 u72 72),Z1486,Z2161,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z982,Z1582,Z2356,Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3635,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1034,Z1640,(R u43 Z2389 43)⟩,⟨⟨(R Z495 u3 3),Z4066,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u120 Z1207 120),Z1838,(R Z2644 u123 123)⟩,⟨(R u70 Z674 70),Z1403,(R u71 Z2002 71),(R u120 Z2833 120)⟩,⟨Z847,Z1517,Z2265,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3817,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1071 6),(R u65 Z1685 65),(R Z2429 u107 107)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4085,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1295 u58 58) u154 154),Z1881,(R u120 Z2691 120)⟩,⟨(R u71 Z714 71),Z1419,(R Z2059 u72 72),Z2858⟩,⟨Z916,Z1539,Z2303,Z3323⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4026,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1113 7),(R (R Z1745 u66 66) u114 114),Z2483⟩,⟨⟨Z599,(R (R Z4106 u50 50) u114 114),Z599,Z599⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1920 6),Z2733⟩,⟨Z755,Z1462,Z2117,(R u121 Z2942 121)⟩,⟨(R Z948 u67 67),Z1566,Z2335,Z3390⟩⟩,⟨⟨⟨Z454,Z4048,Z454,Z454⟩,(R u71 Z1153 71),Z1799,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u6 Z635 6),(R (R Z4140 u50 50) u114 114),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1382,Z1958,(R u120 Z2782 120)⟩,⟨(R Z791 u72 72),Z1491,(R Z2167 u122 122),(R u128 Z3200 128)⟩,⟨Z990,Z1586,Z2361,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3661,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1041,(R u1 Z1650 1),(R u43 Z2394 43)⟩,⟨⟨Z512,Z4071,Z512,Z512⟩,(R u57 Z1225 57),Z1846,Z2655⟩,⟨Z682,Z1407,Z2011,(R u120 Z2837 120)⟩,⟨Z873,Z1525,(R Z2270 u107 107),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3866,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),Z1698,(R Z2434 u107 107)⟩,⟨⟨Z560,Z4090,Z560,Z560⟩,(R (R Z1317 u89 89) u122 122),Z1889,Z2700⟩,⟨(R u71 Z723 71),Z1427,(R u57 Z2072 57),(R u120 Z2892 120)⟩,⟨Z925,Z1544,Z2311,Z3351⟩⟩,⟨⟨⟨Z424,Z4031,Z424,Z424⟩,(R u7 Z1122 7),(R u43 Z1754 43),(R u57 Z2503 57)⟩,⟨⟨Z609,Z4112,Z609,Z609⟩,Z1365,(R u6 Z1925 6),Z2742⟩,⟨(R Z763 u8 8),(R Z1478 u125 125),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u128 Z3096 128)⟩,⟨(R Z973 u148 148),Z1571,Z2340,Z3417⟩⟩,⟨⟨⟨Z463,Z4052,Z463,Z463⟩,Z1163,(R (R Z1820 u44 44) u164 164),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z4146,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1386,(R u7 Z1973 7),(R u120 Z2793 120)⟩,⟨(R u1 Z802 1),Z1497,(R u43 Z2183 43),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z998,(R (R Z1610 u64 64) u160 160),Z2366,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3586,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,(R u128 Z1622 128),Z2379⟩,⟨⟨Z474,Z4058,Z474,Z474⟩,(R u120 Z1193 120),Z1828,Z2632⟩,⟨⟨(R u6 Z653 6),(R (R Z4152 u50 50) u114 114),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,(R u71 Z1988 71),Z2818⟩,⟨(R u65 Z824 65),Z1509,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3696,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1053 u69 69),(R u65 Z1673 65),(R u43 Z2401 43)⟩,⟨⟨Z527,Z4077,Z527,Z527⟩,(R u57 Z1234 57),Z1851,(R u120 Z2678 120)⟩,⟨(R u7 Z695 7),Z1412,Z2038,Z2843⟩,⟨(R (R Z896 u66 66) u114 114),Z1531,Z2276,(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4018,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1095 70),Z1721,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z574,Z4096,Z574,Z574⟩,Z1322,(R Z1901 u69 69),Z2707⟩,⟨(R u71 Z732 71),(R Z1449 u157 157),(R u57 Z2081 57),(R u128 (R u120 Z2902 120) 128)⟩,⟨Z933,Z1553,(R Z2325 u125 125),Z3378⟩⟩,⟨⟨⟨Z437,Z4036,Z437,Z437⟩,(R u71 Z1139 71),Z1775,(R u121 Z2529 121)⟩,⟨⟨Z618,Z4118,Z618,Z618⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1944 70),(R Z2751 u125 125)⟩,⟨Z777,Z1483,Z2154,Z3178⟩,⟨Z979,Z1578,Z2346,Z3441⟩⟩⟩,⟨⟨⟨⟨Z141,Z3613,Z141,Z141⟩,(R Z1027 u5 5),(R u128 Z1631 128),Z2385⟩,⟨⟨(R u43 Z484 43),Z4063,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1200,Z1833,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z668 70),Z4165,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R u71 Z1997 71),Z2823⟩,⟨(R u65 Z837 65),Z1513,Z2262,(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3800,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1063 6),(R u65 Z1681 65),Z2418⟩,⟨⟨Z538,Z4082,Z538,Z538⟩,(R (R Z1292 u58 58) u154 154),(R Z1875 u5 5),Z2682⟩,⟨(R u7 Z703 7),Z1416,(R u120 Z2049 120),Z2847⟩,⟨Z905,Z1536,(R (R Z2299 u61 61) u173 173),Z3319⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4023,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1103 70),(R (R Z1742 u66 66) u114 114),(R u128 Z2467 128)⟩,⟨⟨Z578,Z4101,Z578,Z578⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1914 6),(R (R Z2724 u61 61) u181 181)⟩,⟨Z746,(R (R Z1454 u61 61) u157 157),(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨Z942,Z1563,Z2329,Z3385⟩⟩,⟨⟨⟨Z450,(R (R Z4041 u50 50) u114 114),Z450,Z450⟩,(R u71 Z1148 71),(R (R Z1796 u67 67) u107 107),Z2594⟩,⟨⟨(R Z627 u69 69),(R (R Z4133 u50 50) u114 114),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1379,(R u70 Z1950 70),Z2762⟩,⟨(R Z787 u72 72),Z1487,(R Z2164 u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z983,Z1583,Z2357,Z3470⟩⟩⟩,⟨⟨⟨⟨Z187,Z3641,Z187,Z187⟩,Z1035,(R u1 Z1644 1),Z2390⟩,⟨⟨Z501,Z4068,Z501,Z501⟩,(R Z1210 u72 72),Z1839,(R Z2645 u123 123)⟩,⟨(R u70 Z676 70),Z1404,(R u71 Z2003 71),(R u120 Z2834 120)⟩,⟨Z856,Z1518,Z2267,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3823,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1073 6),Z1687,(R Z2430 u107 107)⟩,⟨⟨Z554,Z4087,Z554,Z554⟩,Z1306,Z1883,(R u120 Z2692 120)⟩,⟨(R u71 Z717 71),Z1421,Z2064,(R u128 (R u120 Z2887 120) 128)⟩,⟨(R Z919 u3 3),Z1540,Z2304,Z3325⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4027,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1116 7),Z1746,Z2488⟩,⟨⟨(R Z601 u5 5),Z4107,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1353,(R u6 Z1921 6),Z2736⟩,⟨Z758,Z1468,Z2124,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨(R Z950 u67 67),Z1567,Z2336,Z3412⟩⟩,⟨⟨⟨Z457,Z4049,Z457,Z457⟩,(R u71 Z1155 71),Z1800,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z4141,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1383,(R u7 Z1965 7),(R u120 Z2783 120)⟩,⟨Z792,Z1492,(R Z2168 u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨Z992,Z1587,Z2362,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3663,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1043,(R u1 Z1653 1),(R u43 Z2395 43)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4072,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u57 Z1226 57),Z1847,Z2656⟩,⟨Z686,Z1408,Z2016,(R u120 Z2838 120)⟩,⟨Z876,Z1526,(R Z2271 u107 107),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3868,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1086 70),Z1704,Z2435⟩,⟨⟨Z566,Z4091,Z566,Z566⟩,(R (R Z1318 u89 89) u122 122),Z1890,Z2701⟩,⟨(R u71 Z726 71),Z1428,(R u57 Z2074 57),(R u128 (R u120 Z2893 120) 128)⟩,⟨Z926,Z1547,Z2315,Z3372⟩⟩,⟨⟨⟨Z425,Z4032,Z425,Z425⟩,(R u7 Z1124 7),(R u43 Z1760 43),(R u57 Z2505 57)⟩,⟨⟨Z610,Z4114,Z610,Z610⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1935 70),Z2745⟩,⟨Z766,(R (R Z1479 u89 89) u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 Z3097 128)⟩,⟨(R Z975 u148 148),Z1572,Z2341,Z3422⟩⟩,⟨⟨⟨Z466,Z4054,Z466,Z466⟩,Z1168,(R (R Z1823 u44 44) u164 164),Z2623⟩,⟨⟨(R u6 Z647 6),(R (R Z4147 u50 50) u114 114),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1387,(R u7 Z1974 7),(R u120 Z2794 120)⟩,⟨(R u1 Z804 1),Z1499,(R u43 Z2185 43),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z999,(R (R Z1612 u64 64) u160 160),Z2367,Z3524⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
