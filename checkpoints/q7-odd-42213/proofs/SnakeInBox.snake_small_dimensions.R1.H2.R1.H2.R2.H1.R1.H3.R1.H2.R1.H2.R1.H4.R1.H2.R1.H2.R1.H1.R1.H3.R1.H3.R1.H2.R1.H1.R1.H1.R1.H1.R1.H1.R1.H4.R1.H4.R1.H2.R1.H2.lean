import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2612074 : Store4 := (node (node (node (node (node (lf 57349) (lf 103366442524820) (lf 139103053717661) (lf 109963242962996)) (node (lf 6493974569610265067656) (lf 1581121) (lf 1958123) (lf 15033221216)) (node (lf 4362346525) (lf 8560262142083443769480) (lf 3260709) (lf 4362346525)) (node (lf 876589) (lf 123709085524113) (lf 15771762704) (lf 876589))) (node (node (lf 2483101701) (lf 12819341499) (lf 69825364418639) (lf 12885737536)) (node (lf 1946329093) (lf 869298094524989600) (lf 130857723297968) (lf 1925246)) (node (lf 106113677893777) (lf 1925339) (lf 3309875) (lf 106113677893777)) (node (lf 12685025453) (lf 120960776315028) (lf 10469965852) (lf 12685025453))) (node (node (lf 2617434119) (lf 68723570810925) (lf 1013431976446263456) (lf 1925187)) (node (lf 810733704834072708) (lf 117111478853765) (lf 8523833403) (lf 810733704834072708)) (node (lf 10773132750418740527108) (lf 6375989319) (lf 3342667) (lf 10773132750418740527108)) (node (lf 16040468655) (lf 4501428942933745877018) (lf 14228414548) (lf 16040468655))) (node (node (lf 2751602697) (lf 139101174472861) (lf 495453140528185382) (lf 13422805064)) (node (lf 120409073885339) (lf 1646665) (lf 69827176415294) (lf 120409073885339)) (node (lf 11745419399) (lf 44535523123217) (lf 3187075) (lf 11745419399)) (node (lf 106114751766673) (lf 105180088500219139439820828) (lf 1335422) (lf 106114751766673)))) (node (node (node (lf 1106053) (lf 1368215) (lf 53332690034775) (lf 12080431156)) (node (lf 7674638256168252833928) (lf 35738289045536) (lf 1941709) (lf 138553498501216)) (node (lf 794657) (lf 876621) (lf 3227943) (lf 794657)) (node (lf 10994736881380318609442) (lf 6107603027) (lf 10940022812) (lf 10994736881380318609442))) (node (node (lf 4630814725) (lf 35738222026781) (lf 14967062734) (lf 138551351017536)) (node (lf 5704425477) (lf 680003) (lf 129757943038128) (lf 5704425477)) (node (lf 123156108116112) (lf 7315529805) (lf 3211583) (lf 123156108116112)) (node (lf 15906218149) (lf 52232641372183) (lf 11275624488) (lf 15906218149))) (node (node (lf 10134560903) (lf 95509714830349899919622172) (lf 15839592644) (lf 16912449603)) (node (lf 188423) (lf 7822338331541218279556) (lf 68726792364093) (lf 188423)) (node (lf 12148088997) (lf 7449731087) (lf 3178845) (lf 12148088997)) (node (lf 35737416622121) (lf 68725987057755) (lf 15033720928) (lf 35737416622121))) (node (node (lf 79791760605864921497911300) (lf 139100905906333) (lf 57731273269289) (lf 14227955796)) (node (lf 103914654638229) (lf 44535120453641) (lf 3195139) (lf 103914654638229)) (node (lf 468396903785332744) (lf 53331750395921) (lf 85771570872336) (lf 468396903785332744)) (node (lf 11879653521) (lf 139103322218715) (lf 13087604776) (lf 11879653521)))) (node (node (node (lf 1204359) (lf 12953526441) (lf 69825498701911) (lf 138550545711156)) (node (lf 5570224147) (lf 106115691323553) (lf 69826438291535) (lf 983142)) (node (lf 4362346525) (lf 1695949) (lf 3244331) (lf 4362346525)) (node (lf 1053944579064430754) (lf 102157552558725185994768402) (lf 13087506460) (lf 1053944579064430754))) (node (node (lf 11074117765) (lf 68723570860061) (lf 53332622934096) (lf 14227767363)) (node (lf 83418980840616371454885892) (lf 1613893) (lf 811091) (lf 83418980840616371454885892)) (node (lf 417827) (lf 14832771277) (lf 3342661) (lf 417827)) (node (lf 3288719399) (lf 51682885550102) (lf 12886237248) (lf 3288719399))) (node (node (lf 13356032135) (lf 103916399665309) (lf 15839297700) (lf 116561655005256)) (node (lf 2214780949) (lf 56630687899719) (lf 68726725247036) (lf 2214780949)) (node (lf 1368103) (lf 14027448463) (lf 3228003) (lf 1368103)) (node (lf 11215841098488869093392) (lf 68725987057749) (lf 1925155) (lf 11215841098488869093392))) (node (node (lf 110512261177481) (lf 4362592303) (lf 15638012073) (lf 14228111444)) (node (lf 4228128791) (lf 468414498119122952) (lf 3293443) (lf 4228128791)) (node (lf 6789194545579406164104) (lf 123709085573321) (lf 98965710602256) (lf 6789194545579406164104)) (node (lf 11289668610479358230546) (lf 123709890928845) (lf 123156577386536) (lf 11289668610479358230546)))) (node (node (node (lf 1597587) (lf 4228358203) (lf 8523620447) (lf 109964048269376)) (node (lf 1946329107) (lf 869299194305118384) (lf 16040714415) (lf 1925240)) (node (lf 53330676293661) (lf 1695939) (lf 3178801) (lf 53330676293661)) (node (lf 4094009381) (lf 50583239802900) (lf 123155772080156) (lf 4094009381))) (node (node (lf 13221798021) (lf 35738221912093) (lf 1013431976714764496) (lf 15033172035)) (node (lf 99516339626117) (lf 11953868503918561476612) (lf 8523849851) (lf 99516339626117)) (node (lf 1351717) (lf 1695823) (lf 3195211) (lf 1351717)) (node (lf 7449468967) (lf 15034163400) (lf 1597603) (lf 7449468967))) (node (node (lf 4899020807) (lf 106115557138589) (lf 61029808136231) (lf 13422649416)) (node (lf 2147663892) (lf 56630687883271) (lf 139104060407996) (lf 2147663892)) (node (lf 10847144907794593103878) (lf 14966972559) (lf 3244399) (lf 10847144907794593103878)) (node (lf 106114751783057) (lf 68725987057693) (lf 1335416) (lf 106114751783057))) (node (node (lf 9961593105863934074886) (lf 8523341871) (lf 909419) (lf 1925206)) (node (lf 279240770828025870) (lf 8560262142083443769540) (lf 3244303) (lf 279240770828025870)) (node (lf 8560118009301034123400) (lf 123709085556937) (lf 116557896908816) (lf 8560118009301034123400)) (node (lf 29140413874196) (lf 123709890863261) (lf 11275272232) (lf 29140413874196))))) (node (node (node (node (lf 155653) (lf 101167217803412) (lf 9298167940976811344076) (lf 116560312827956)) (node (lf 7674566190327676371080) (lf 35738221944865) (lf 1941613) (lf 15033262176)) (node (lf 6509830173) (lf 8560262142083443753096) (lf 3309861) (lf 6509830173)) (node (lf 876591) (lf 14027399313) (lf 138548129792016) (lf 876591))) (node (node (lf 4630585349) (lf 104466222637210) (lf 6376054863) (lf 12885778496)) (node (lf 3557007381) (lf 1597507) (lf 1071986469257216176) (lf 16912449656)) (node (lf 123705863938193) (lf 1053962173398220994) (lf 3178813) (lf 123705863938193)) (node (lf 11879686285) (lf 118761551593620) (lf 138548935098396) (lf 11879686285))) (node (node (lf 4764917767) (lf 68723570810909) (lf 1013430876934635680) (lf 1597547)) (node (lf 1237015) (lf 13490495621) (lf 114248139091603012690067514) (lf 1237015)) (node (lf 99517413531813) (lf 7449731143) (lf 3178833) (lf 99517413531813)) (node (lf 16040452239) (lf 14832853147) (lf 704547) (lf 16040452239))) (node (node (lf 4899086345) (lf 103915996946589) (lf 1908841) (lf 14227783764)) (node (lf 119859250946194) (lf 57729259987013) (lf 69826371108926) (lf 119859250946194)) (node (lf 783718705347707014) (lf 53331750412305) (lf 3219847) (lf 783718705347707014)) (node (lf 12953460909) (lf 105181121531399715726917660) (lf 98967321215016) (lf 12953460909)))) (node (node (node (lf 1204357) (lf 104465954029718) (lf 69825498701915) (lf 12080472116)) (node (lf 1543675923) (lf 35738154827808) (lf 1941677) (lf 15033417824)) (node (lf 6509830161) (lf 647235) (lf 3326247) (lf 6509830161)) (node (lf 1433773) (lf 5704933395) (lf 92369446043676) (lf 1433773))) (node (node (lf 10000343173) (lf 68723839311931) (lf 1843297) (lf 12885934144)) (node (lf 5704687637) (lf 811075) (lf 1007715) (lf 5704687637)) (node (lf 1335331) (lf 6241755205) (lf 3350935) (lf 1335331)) (node (lf 12684992653) (lf 51682885648454) (lf 12080021539) (lf 12684992653))) (node (node (lf 11208302727) (lf 106115557187765) (lf 15839592612) (lf 16913031292)) (node (lf 712727) (lf 1630279) (lf 68727664902236) (lf 712727)) (node (lf 11342749829) (lf 4058707078566841466894) (lf 3277149) (lf 11342749829)) (node (lf 35737416605737) (lf 53332555816989) (lf 835619) (lf 35737416605737))) (node (node (lf 110512261111943) (lf 1564735) (lf 66527500509225) (lf 15772319828)) (node (lf 6936696433977169445004) (lf 57729259986953) (lf 3227907) (lf 6936696433977169445004)) (node (lf 468400752277372936) (lf 53331750363153) (lf 9663963152) (lf 468400752277372936)) (node (lf 12953460881) (lf 123709890977949) (lf 109962437656616) (lf 12953460881)))) (node (node (node (lf 1335431) (lf 106115288703145) (lf 6510338135) (lf 12080627764)) (node (lf 10134659219) (lf 106115557171377) (lf 69826438291503) (lf 16912449638)) (node (lf 6509830173) (lf 1679555) (lf 3260715) (lf 6509830173)) (node (lf 3288703013) (lf 1744981) (lf 109961632350236) (lf 3288703013))) (node (node (lf 13221601413) (lf 35738221977645) (lf 53332622934048) (lf 14228676692)) (node (lf 99516339626131) (lf 46734412161093) (lf 811059) (lf 99516339626131)) (node (lf 811043) (lf 14832738501) (lf 3227975) (lf 811043)) (node (lf 4228259887) (lf 123709622493385) (lf 548899) (lf 4228259887))) (node (node (lf 1122313) (lf 139100906021045) (lf 61029942616135) (lf 13422477384)) (node (lf 1543675913) (lf 47833655336967) (lf 16980476124) (lf 1543675913)) (node (lf 56628003282983) (lf 14966972615) (lf 3178861) (lf 56628003282983)) (node (lf 11215908654132681342992) (lf 53332555767837) (lf 1335403) (lf 11215908654132681342992))) (node (node (lf 756683911430455428) (lf 69823350956079) (lf 15638012073) (lf 15033172054)) (node (lf 6375612439) (lf 468418346611163144) (lf 3326211) (lf 6375612439)) (node (lf 8560118009301034123428) (lf 14027448521) (lf 105562780467216) (lf 8560118009301034123428)) (node (lf 1482805) (lf 139103322218709) (lf 11275124776) (lf 1482805)))) (node (node (node (lf 873787397950718084) (lf 4094124083) (lf 69825364451415) (lf 116561118134336)) (node (lf 3556941843) (lf 869299194305118368) (lf 131407344681134) (lf 16912449643)) (node (lf 4362346513) (lf 1794255) (lf 3211569) (lf 4362346513)) (node (lf 7315234853) (lf 46734747664404) (lf 10469818396) (lf 7315234853))) (node (node (lf 1105927) (lf 68723839311917) (lf 8302034753247350751392) (lf 15033983072)) (node (lf 117108525670533) (lf 13758963909) (lf 8389615707) (lf 117108525670533)) (node (lf 29140078370853) (lf 5436465223) (lf 3244363) (lf 29140078370853)) (node (lf 7449600047) (lf 1794139) (lf 13422362659) (lf 7449600047))) (node (node (lf 40134925950983) (lf 139101174472885) (lf 495453140528414790) (lf 15772221512)) (node (lf 1476558856) (lf 98531217785703672605851654) (lf 139104060407996) (lf 1476558856)) (node (lf 11745435815) (lf 16040714383) (lf 3285391) (lf 11745435815)) (node (lf 12953460911) (lf 68725718556749) (lf 16912449571) (lf 12953460911))) (node (node (lf 113811198713999) (lf 11732696719620923932718) (lf 876643) (lf 983126)) (node (lf 423372451980951566) (lf 7969930299079227113608) (lf 3227925) (lf 423372451980951566)) (node (lf 8560118009301034107016) (lf 14027432137) (lf 9664380944) (lf 8560118009301034107016)) (node (lf 32988905898004) (lf 139103322218653) (lf 138549740404776) (lf 32988905898004))))) (node (node (node (node (lf 548871) (lf 103366241058964) (lf 9298167940976811278492) (lf 12080300084)) (node (lf 7674638256168252850316) (lf 35738289143856) (lf 1639370194860736556) (lf 15772418144)) (node (lf 270353) (lf 647245) (lf 3326245) (lf 270353)) (node (lf 483363) (lf 15101206673) (lf 9664708624) (lf 483363))) (node (node (lf 2483200005) (lf 1548349) (lf 8523604055) (lf 15772155968)) (node (lf 5704491029) (lf 565315) (lf 130857723101360) (lf 1032312)) (node (lf 123708011454621) (lf 5436448837) (lf 3277117) (lf 123708011454621)) (node (lf 12684992677) (lf 120960574849172) (lf 10470015004) (lf 12684992677))) (node (node (lf 4765048839) (lf 68723570745373) (lf 13060772241828601151522) (lf 983107)) (node (lf 188435) (lf 14295867589) (lf 2072701) (lf 188435)) (node (lf 11611218085) (lf 5302181903) (lf 3293521) (lf 11611218085)) (node (lf 8781505959783715618958) (lf 1810525) (lf 1335382) (lf 8781505959783715618958))) (node (node (lf 40134926016521) (lf 139100905971885) (lf 66527500755017) (lf 123159530176596)) (node (lf 1286173) (lf 40136939708425) (lf 3162371) (lf 1286173)) (node (lf 1384489) (lf 53331750395977) (lf 3309947) (lf 1384489)) (node (lf 106114751733905) (lf 105181121517887267174711324) (lf 105564391079976) (lf 106114751733905)))) (node (node (node (lf 1335429) (lf 12953526453) (lf 6510338139) (lf 15772057652)) (node (lf 3422724115) (lf 106115691421873) (lf 16980484269) (lf 876646)) (node (lf 6510092321) (lf 745551) (lf 3162411) (lf 6510092321)) (node (lf 1532077) (lf 6107619411) (lf 98966515908636) (lf 1532077))) (node (node (lf 11074084997) (lf 33539064504349) (lf 53332690051105) (lf 13422362691)) (node (lf 46732801187861) (lf 1614019) (lf 1007699) (lf 46732801187861)) (node (lf 303139) (lf 7315497029) (lf 3178821) (lf 303139)) (node (lf 15906349229) (lf 51682885648406) (lf 12080930868) (lf 15906349229))) (node (node (lf 13355786375) (lf 106115557187741) (lf 129757942939812) (lf 1032259)) (node (lf 5838659591) (lf 47834058006599) (lf 68727664902204) (lf 5838659591)) (node (lf 12148056197) (lf 14966989007) (lf 3293533) (lf 12148056197)) (node (lf 26941055115281) (lf 68725718605909) (lf 1335398) (lf 26941055115281))) (node (node (lf 110510650499205) (lf 4362592315) (lf 1908937) (lf 14228062292)) (node (lf 8117414157133615890572) (lf 57729259970569) (lf 3252619) (lf 8117414157133615890572)) (node (lf 468400752277356552) (lf 12396576851988690042896) (lf 10939924496) (lf 468400752277356552)) (node (lf 3959857203) (lf 139103053766869) (lf 116559507521576) (lf 3959857203)))) (node (node (node (lf 1597575) (lf 105565532881064) (lf 69825498701903) (lf 12885450816)) (node (lf 10403111059) (lf 106115288670369) (lf 13503516619794991923246) (lf 1032294)) (node (lf 35736342732817) (lf 1794253) (lf 3309867) (lf 35736342732817)) (node (lf 4094042157) (lf 51132995510293) (lf 116558702215196) (lf 4094042157))) (node (node (lf 11074183301) (lf 35738221977629) (lf 53332622835744) (lf 704579)) (node (lf 117108525670547) (lf 46734143692805) (lf 679987) (lf 117108525670547)) (node (lf 1351843) (lf 13758931085) (lf 3342663) (lf 1351843)) (node (lf 7449485359) (lf 15034163412) (lf 1597475) (lf 7449485359))) (node (node (lf 1140924423) (lf 139100906021021) (lf 61029808365639) (lf 123158724870216)) (node (lf 2214780937) (lf 56629748359175) (lf 16980476092) (lf 2214780937)) (node (lf 56627600613383) (lf 16040714439) (lf 3309933) (lf 56627600613383)) (node (lf 106114751783081) (lf 68725987057741) (lf 1925283) (lf 106114751783081))) (node (node (lf 918828891648401540) (lf 8523358271) (lf 1925227) (lf 835670)) (node (lf 6375858209) (lf 468418346611146760) (lf 3350935) (lf 6375858209)) (node (lf 8560081976655523119240) (lf 15101206735) (lf 13087408144) (lf 8560081976655523119240)) (node (lf 32988906012708) (lf 123709890928797) (lf 11275165736) (lf 32988906012708)))) (node (node (node (lf 1089541) (lf 4094124059) (lf 6376087639) (lf 12885606464)) (node (lf 5704425491) (lf 869299194305052832) (lf 15906513073) (lf 16913358972)) (node (lf 6509830161) (lf 1925327) (lf 3227955) (lf 6509830161)) (node (lf 7315365933) (lf 50583239688212) (lf 10469859356) (lf 7315365933))) (node (node (lf 1543577607) (lf 68723839311901) (lf 1013431976714764448) (lf 835651)) (node (lf 117110136348821) (lf 112713432342661) (lf 8389615675) (lf 117110136348821)) (node (lf 29139809902597) (lf 6376005711) (lf 3260747) (lf 29139809902597)) (node (lf 11879702695) (lf 6376104027) (lf 13423108168) (lf 11879702695))) (node (node (lf 2751537157) (lf 106115557073053) (lf 495453140528414758) (lf 13422755912)) (node (lf 2147663880) (lf 113812943986823) (lf 69827176546398) (lf 2147663880)) (node (lf 96218610196615) (lf 1712209) (lf 3342703) (lf 96218610196615)) (node (lf 106114751766697) (lf 51132995575837) (lf 16912769148) (lf 106114751766697))) (node (node (lf 113261375774854) (lf 12953575611) (lf 1007723) (lf 16912449622)) (node (lf 1318945) (lf 8560226109437932765320) (lf 3277077) (lf 1318945)) (node (lf 368675) (lf 15101206733) (lf 123154966773776) (lf 368675)) (node (lf 101716973625493) (lf 139103053717709) (lf 11275321384) (lf 101716973625493))))) (node (node (node (node (lf 9518817198302440767492) (lf 1564823) (lf 1826911) (lf 123157382692916)) (node (lf 7674638256168252850312) (lf 35738289143840) (lf 2072813) (lf 15033368672)) (node (lf 532513) (lf 745549) (lf 3211559) (lf 532513)) (node (lf 876603) (lf 5839167571) (lf 10469269532) (lf 876603))) (node (node (lf 4630683653) (lf 35738222026805) (lf 8523604047) (lf 12885884992)) (node (lf 3556941829) (lf 581699) (lf 130857454665904) (lf 16912466044)) (node (lf 123708011454609) (lf 6241787981) (lf 3309885) (lf 123708011454609)) (node (lf 11611185293) (lf 990910679573102740) (lf 11274616867) (lf 11611185293))) (node (node (lf 9597689991) (lf 95507501207548606221221916) (lf 15906414757) (lf 1597560)) (node (lf 5838659603) (lf 14295801989) (lf 68727731888189) (lf 5838659603)) (node (lf 99517145063557) (lf 7449862223) (lf 3277139) (lf 99517145063557)) (node (lf 1450033) (lf 53332555817045) (lf 15033172003) (lf 1450033))) (node (node (lf 4899282953) (lf 139100905971869) (lf 66527500754985) (lf 14227914836)) (node (lf 51131384602653) (lf 57729796874311) (lf 3187075) (lf 51131384602653)) (node (lf 468400752277372964) (lf 44535388905489) (lf 3342715) (lf 468400752277372964)) (node (lf 12953460905) (lf 123709890978005) (lf 11274838056) (lf 12953460905)))) (node (node (node (lf 1597573) (lf 12416622761) (lf 53332690001999) (lf 12080578612)) (node (lf 3422740499) (lf 106115691421857) (lf 1957999) (lf 1925222)) (node (lf 2214830097) (lf 12175328519692063703106) (lf 3195179) (lf 2214830097)) (node (lf 1925293) (lf 5839151123) (lf 105563585773596) (lf 1925293))) (node (node (lf 13221568645) (lf 68723570860085) (lf 53332555735073) (lf 13423370312)) (node (lf 46732801122309) (lf 1630403) (lf 1007667) (lf 46732801122309)) (node (lf 319523) (lf 7315628109) (lf 3293509) (lf 319523)) (node (lf 1433647) (lf 47834259308566) (lf 12885426211) (lf 1433647))) (node (node (lf 10134610055) (lf 139101174472891) (lf 15570862244) (lf 1597566)) (node (lf 10134634630) (lf 56630151028807) (lf 68727664771132) (lf 10134634630)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 3318163) (lf 6641602578041397330052)) (node (lf 35737416572945) (lf 53332555767885) (lf 876579) (lf 35737416572945))) (node (node (lf 110512261111941) (lf 69823350956091) (lf 1908905) (lf 138552693194836)) (node (lf 4228128795) (lf 468418346611163204) (lf 3260675) (lf 4228128795)) (node (lf 97318121808009) (lf 12396644407632502292496) (lf 92368640737296) (lf 97318121808009)) (node (lf 3557187603) (lf 121510733455517) (lf 11274993704) (lf 3557187603)))) (node (node (node (lf 1335443) (lf 1531963) (lf 6510338127) (lf 13087801408)) (node (lf 1220629) (lf 7121298999747529801888) (lf 13503584176538449985582) (lf 983147)) (node (lf 53328528777233) (lf 1925325) (lf 3326251) (lf 53328528777233)) (node (lf 7315267629) (lf 50583239802948) (lf 10469687324) (lf 7315267629))) (node (node (lf 13221666949) (lf 68723839311925) (lf 53332488618016) (lf 1597526)) (node (lf 117110136283283) (lf 11953832472922519257092) (lf 67076786634802) (lf 117110136283283)) (node (lf 1368227) (lf 8707854109071898083468) (lf 3162443) (lf 1368227)) (node (lf 4228243495) (lf 14564360392) (lf 1335363) (lf 4228243495))) (node (node (lf 2751537159) (lf 106115557138605) (lf 56631493189671) (lf 13422608456)) (node (lf 2214764553) (lf 56630687948871) (lf 16980345020) (lf 2214764553)) (node (lf 10846892702916925472774) (lf 16040845519) (lf 3211631) (lf 10846892702916925472774)) (node (lf 11879702697) (lf 53332555702301) (lf 983075) (lf 11879702697))) (node (node (lf 918828892453707908) (lf 8523341883) (lf 893035) (lf 876630)) (node (lf 6375858199) (lf 119311039013001) (lf 3178761) (lf 6375858199)) (node (lf 8560118005452542083208) (lf 123709085573265) (lf 109960827043856) (lf 8560118005452542083208)) (node (lf 32988906012692) (lf 139103322218701) (lf 15771959336) (lf 32988906012692)))) (node (node (node (lf 1409359877) (lf 4228341811) (lf 8523604059) (lf 123158187999296)) (node (lf 46732801122323) (lf 869299194036617376) (lf 130857723298000) (lf 1032299)) (node (lf 6510092321) (lf 1794243) (lf 3277107) (lf 6510092321)) (node (lf 11879686309) (lf 120960776315076) (lf 15771861020) (lf 11879686309))) (node (node (lf 4764803079) (lf 33538661785629) (lf 1013431976714698912) (lf 1597542)) (node (lf 117110136283269) (lf 14295834821) (lf 8523833435) (lf 117110136283269)) (node (lf 10773096719422698307588) (lf 7449747535) (lf 3293515) (lf 10773096719422698307588)) (node (lf 12819243183) (lf 6376087635) (lf 14227767331) (lf 12819243183))) (node (node (lf 4899020805) (lf 139101174472877) (lf 468430992672604198) (lf 138551887888456)) (node (lf 2147647496) (lf 113263053914246) (lf 69827176546366) (lf 2147647496)) (node (lf 11342766215) (lf 53331750412361) (lf 3252619) (lf 11342766215)) (node (lf 11879686313) (lf 68725718556701) (lf 1032227) (lf 11879686313))) (node (node (lf 44531361898505) (lf 12953575599) (lf 1941739) (lf 1032278)) (node (lf 270365) (lf 8560262138234951729288) (lf 3178789) (lf 270365)) (node (lf 483373) (lf 15101206729) (lf 9664552976) (lf 483373)) (node (lf 103366442524836) (lf 121510330736797) (lf 105565196386356) (lf 103366442524836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeaa261c47d0985 0x2ac06c46a985a2 0x1ab625c84e08d57 0x3aa357c3870759) (w 0x1382358c1a5034e 0xcd403a46b3895a 0xcd620983b080eb 0x81235ac0ab03ed)) (q (w 0x121c26946b78292 0x1aee03180dc8d73 0xe6235ec4b50759 0x12e426746bf870e) (w 0x1b0e05181f68d83 0x5da19ac0cb0669 0x158c29c46c58292 0x1b2625684dc8d8f))) (q (q (w 0x7740c846cb8756 0x1b3624384da83bb 0xc3c28a854f0a7d 0x2dc10046cf8312) (w 0xd141a486ca8da3 0xd2612d84d6868b 0x145e0c484f50a2d 0x6a365c26709ad)) (q (w 0x802323c5d90c8e 0x56c10546d384ce 0x1b5e1c3839a8dab 0xe6a36cc4bf09c1) (w 0x14540c446db896a 0x11cc0f381788a2b 0x1b7e12184ce8dbb 0xc0a370c2bf0745)))) (q (q (q (w 0x113a371c35d00a6 0x12d40fb46e5857e 0x1ba620883aa8dcf 0x10ca375c4130755) (w 0x1b1c2ab46ed821a 0xa22363c495061e 0x157c27546ef84ea 0x1bce00385110de3)) (q (w 0x14dc273852d0571 0x9940c846f5861e 0x1bde1e283a484cb 0x14ea132c25304c9) (w 0x1bc618780070de2 0x10d237cc4830999 0x9a40c846fb8832 0x524225425584aa))) (q (q (w 0x13ce27a84f284d3 0x13d6273852d056d 0x132a296c30f0a6e 0x2b41cc46fd8972) (w 0x9f414d46ff87a6 0x42406580dc8e03 0x2942c6470380ce 0x1c1e24184ca8e0b)) (q (w 0x13ae27684eb000d 0x13b60fc84b50731 0x1212384c32d0995 0xc3c29b84e70aa6) (w 0x7960f282968e17 0x622379c6f30311 0x12b426545118a22 0x19c178470d8732))))) (q (q (q (q (w 0x14ee29d830e8e1f 0x642388c24b0321 0x133a128c26304a2 0x1c4e1cb8263895a) (w 0x7e238ac4870895 0x69410047178db6 0x1c6e05581f88e33 0x10d2382c0ab0e09)) (q (w 0x42437d471d8212 0x19c031856e8df7 0x1c86158839a8e3f 0x1c8e08f81130b1d) (w 0x139e27384e5000d 0x1392392c0ab01bd 0x10ca272c00709ea 0x44c21944f587a6))) (q (q (w 0x4b4098871a8e4f 0x1cae04b80d88e53 0x37a396c0cb01b1 0x9d4143472f80be) (w 0x1cce209867e8e63 0x10d237cc2370df1 0x12bc26747358826 0x1ba239cc1f70e6f)) (q (w 0xafc181473b896a 0x1cfe15f839e8e7b 0x1ab23a0c0c301b1 0x104c37647438832) (w 0x1d160e7828a8ddb 0x80a388c2570e21 0x41c06e4747829a 0x8f4088828a8e93)))) (q (q (q (w 0x109413a84e08e97 0x1d3e1ef86be8e9b 0x1d4616884250761 0x1d4e1d784b108b5) (w 0xe623a7c0a50e9d 0x24067475587be 0x24c100400b8016 0x19c03085768eaf)) (q (w 0x96c34e87108eb3 0x93412e81908eb7 0x9761588450849b 0x1d7624884930d9d) (w 0xa7c150827f0499 0x64412687008ebf 0x1c063af81e303b6 0x1d861cb83c509ad))) (q (q (w 0x9f413f81e30321 0xec23b1c29b0542 0x11b4253476585a2 0x1da61ef86c08ecf) (w 0x6423b3c37f0ecd 0x119c32b476b84fa 0x121c26a476d88d6 0x1dc621286ac8edf)) (q (w 0x1a3b9c4250d5d 0x76c38844f389e6 0xa7c13f87108eeb 0x11b425447778542) (w 0x12923bdc37f0ef3 0x1c64101477d8906 0x1dfe25c874c8e33 0x1e0612f824f0321)))))) (q (q (q (q (q (w 0x137a3c1c0ad0ea9 0x1dd43b147858972 0xcc03a47638eee 0x1d6240849a8067) (w 0xb2216fc2af05bd 0x4dc0b142c9855a 0x53e09a814e82c7 0x55a242c4770909)) (q (w 0x4bc0ac4157825e 0x7c609881f082b3 0xae21c8c2a90721 0xa9415b42b9854a) (w 0xb6e15382da856f 0x125224bc479092d 0x11ec222449588f2 0x4fe096813e888b))) (q (q (w 0x1d420a0c12d0281 0x10841a2449b8196 0x1d461ec8726868b 0x1a3aec4790eb9) (w 0x13a400344f189e2 0x1e277800689d3 0x622277c50d0311 0x144c0c4450d8a1e)) (q (w 0x143e28e81f08313 0x7c2289c51f03e1 0x14dc18741f18a42 0x147e29c830e8a3b) (w 0xc3a290c53d061d 0x150418745378a7e 0xe462a38390861f 0x130a222c5510889)))) (q (q (q (w 0x159426145398ace 0x13be2b084ee8987 0x13a228ec5610a39 0x158c28644e98ac6) (w 0x147e2b1851e8a1b 0x142227dc55f09f5 0x157c29945098abe 0x143e2af850e8a67)) (q (w 0x1402222c55f0889 0x156c00345018ab6 0x6262ad8188800f 0x14ba290c55b0a41) (w 0x153c2a2452f8a9e 0x14fe2a7854c8a7b 0x14da278c54f09e1 0x14ac28245378a9e))) (q (q (w 0x142e295850a8a0b 0x6a18cc3190035 0x16d400d42ad855a 0x1506321801a8a57) (w 0x6a151c2a30035 0xc4c00d42af855e 0xc7e18f801a8627 0x6a2a2c5e90035)) (q (w 0x18cc00d45478c5e 0x153e30b801a8a9b 0x6a2a8c64b0035 0x18dc00d455b8c9e) (w 0x158631f801a8abf 0x6a2b1c63b0035 0x164400d45658aea 0x6600c83228037))))) (q (q (q (q (w 0xc8a2b3c5b90645 0x54191400f801e 0xc8e2ea8566802b 0x1502295c12b0a55) (w 0x16dc15145418ba6 0x111609984448547 0x151a2a2c5a90a89 0x17042a645478b7a)) (q (w 0x153e2d8854e8a9b 0x156a2a8c5dd0aa1 0x17142af455b8bc2 0x15862e685608abf) (w 0x15922b1c5c90ac5 0x162400d45658ada 0x7bc0f686f28037 0x7ec0fb813d0acf))) (q (q (w 0xdfc236873c8adb 0x180416886088aeb 0xe3c16984ea8b23 0x14da2dac3ad0762) (w 0x80a2dbc423083a 0x7843b545b9828e 0x786150829b03b2 0x7642e9c27f053d)) (q (w 0x7fa2eac1e10f02 0xe2437845e9806a 0x29406f46178716 0x18ce36d81f68c5f) (w 0x18de0a981550de5 0x37a31dc40b0db1 0x1034219463f8142 0x4bc0968166881b)))) (q (q (q (w 0x192e20584328c87 0xf1c206464f878e 0x27406280d88db3 0x1bc610681fe8db7) (w 0x192a27ec00709f9 0x264278464b8796 0x3c00a855a8de7 0xf141cc476b8d42)) (q (w 0x1dde13b84e08eeb 0x1e1e02b80c901b9 0x91a37bc0970ded 0x12f426742478a46) (w 0x137a3c4c2310a47 0x138a3c5c1b3036a 0x14623c6c1b3036a 0x150a28cc1d309de))) (q (q (w 0xdb61b685438a3a 0x5a23c7c20d0401 0x13423c8c12f025a 0x8ac2914793832a) (w 0x13f627e80b08f2b 0x37a3cbc04308bd 0x116a3ccc05d0152 0x1e3a3cdc341068e)) (q (w 0x1043cb479d84b6 0x1e7e1af853a8f2f 0x1e86106825b03fd 0x152c04e809907c9) (w 0x1e8e29d852109d6 0x1e9623e847909b9 0x1e9e13784c109c1 0xbca3d4c38305f9))))))) (q (q (q (q (q (q (w 0xcfc26e47ab80ce 0xa1a3d6c415086a 0x22c27e47af84de 0x1ece01c82ac8f63) (w 0xa1a3dac06701bd 0xbd23dbc22b04da 0x940b447b986d6 0x1e4e0cb87928f77)) (q (w 0x1d6a3dec0bf0aa1 0x1eca3adc25b0bba 0x156424a47b3826a 0x1f0626084de8f7f) (w 0x1eba3e1c55d0929 0x72c28a47af8456 0x542af47c58392 0x1f1e33c8019001e))) (q (q (w 0xe5a3d3c7a70d9d 0x2f43c747c98712 0xf5c1b647cb84b2 0x106435343cb8796) (w 0x1b6c3cc84ea8f9b 0x102c29b47878f0e 0x643b547cf882a 0xf14219476b8d42)) (q (w 0x1f4e07b80dc8fa3 0x6421b4c369086d 0x6a3eac1e303b6 0xa823ebc0bd017e) (w 0x2dc3eb47d983d6 0xc0401782f88faf 0xc0605b83a2805f 0x13721d1c5e90401)))) (q (q (q (w 0xce43e345e98972 0x1ee603187b88fb7 0x15523cdc79b0869 0x1f7624282b70a5e) (w 0x1f7e1cc819d004e 0x1f8619f833b08b5 0x105c21a479b8f36 0x1f9611b84cc8fc7)) (q (w 0x1f9e08e836b0869 0x82a3f4c11909e9 0x13c03e47eb8186 0x1fbe1a982de8fdb) (w 0x11323f8c3c50d81 0x122425447f38906 0x1fde20c87508feb 0x17ce2f584650be5))) (q (q (w 0x1cd23fcc35d05f9 0x2fc3a34735821a 0x1ff615f83a68ff7 0xe623ffc1510415) (w 0x33427948018156 0x14ec18785b5018e 0xd161a2834a9007 0x1d1a067c04f019d)) (q (w 0xecc39f40b98172 0x1d1e1d987fc8697 0x58a3b9c0cb0ee5 0x12a20b1c20b037a) (w 0x49c2ea41bd86fe 0xf2420484328bab 0x8ec3c9828a8ffb 0xef41df83988f27))))) (q (q (q (q (w 0xaa4055839a900b 0x12e425b4807854a 0x18be089862e9013 0x1fa2405c0a301b1) (w 0x104c39347e98822 0xaa415386e88e4f 0xaa415383ae901b 0x20462098432901f)) (q (w 0xa9c409c46b05e1 0x98426d4815854a 0x20560338814902f 0x37240cc40109b1) (w 0x424219481b80fe 0x207e0838288903b 0x129a410c125087d 0xfd43a3482383d2))) (q (q (w 0x209608382868e8f 0xbc2413c1e70951 0x7d2414c2a5054e 0x2054316482b846e) (w 0x20be0868286905b 0x1bae15482a70dd5 0x116a418c1a7029d 0x32c1d7483388ca)) (q (w 0x20d615482a70c6a 0x20de10781490405 0x153241cc2670409 0x19ac00a800f0032) (w 0x20f60a481fe9077 0xeba0eec1d503b9 0x13416f483f870e 0x210617c830306aa)))) (q (q (q (w 0x210e19783bd061d 0x55a422c039029d 0x211e22d845f0372 0x212604f80af09e5) (w 0x52389c3d10e25 0x202a425c37106f2 0x159c0fb484d81fe 0x213e12084ce8acf)) (q (w 0xe1c428c0cb0759 0x7d40cd84d090a7 0xcec16d48558482 0x9d435983ac90af) (w 0x20dc2d34859884a 0xb4422f485b88ce 0x1e46033879090bb 0x2176099812f10b9))) (q (q (w 0x169a3f8c7f10749 0x11b42dd879108de 0x2fc2dc485f88c6 0x218608080d88b73) (w 0x5a2431c2250e61 0x15ac096812f00c2 0x17562e8812b0baa 0x5da432c05301bd)) (q (w 0x1b12433c1470056 0x824433852b0092 0x1b16107885f0126 0x7fc388827f0da9) (w 0x83c2e8812b0292 0x14c0bd48678d8a 0x44414580df038e 0x174409582510b0e)))))) (q (q (q (q (q (w 0x219c2d7809710be 0x219e10781ff044a 0x56c10581bf02e5 0x1b14107885f10ce) (w 0x216606588588d8b 0x1b1641b81490d89 0xf14433c2bf0749 0x1e4436085bb10d3)) (q (w 0x161c3b485bf0b4e 0x1b143ce82590bb6 0x216c10082250bbe 0x16ba3b4c5d70b96) (w 0x177c3b4885b90b2 0x33c0e247698b86 0x190c22e81c7091e 0x4cc09782070126))) (q (q (w 0x169c2e584670ed2 0x216a067c5d70d8a 0x177c067820b04fe 0x1ea42b540cf8b86) (w 0x1842dd82b10596 0x1e441cd845f00a6 0x4b4097838702d2 0x14aa3d4c4670266)) (q (w 0x1ea42df80bf016e 0x172c2e180cf02c2 0x217c2eb8769012e 0x129a067c6c50b4e) (w 0x14ae247856b0706 0x11740e381cf0b76 0x4cc09786430f22 0x217c2eb84670b5e)))) (q (q (q (w 0x172c36285a7041a 0x73c29540cf819e 0x4bc321845d038e 0xf14383452b8266) (w 0x119c2e547078892 0x1da62eb86c50b4e 0xeb23d4c10901b1 0xecc39e46c98d92)) (q (w 0x176a39ec3870b7e 0xe0c25448099012 0x16ec32181c710be 0x5a4030856b0f22) (w 0x169c3b4812d025e 0x1754404485b8d8a 0x4cc09883810e7a 0x10cc1e585868bab))) (q (q (w 0x4842e5879b086a 0x1384135829701fa 0x71c2e785b30266 0x1842b587910c86) (w 0x1da4096812f02d2 0x1c4410686c50b4e 0x177c09580cf0ba2 0x111c3fc84348797)) (q (w 0xeb437882cb01aa 0x10441e584ad0dd2 0x1c442ef85d50b8e 0x217c2e8812b041a) (w 0x1e442dd8053019e 0x4bc0b480610ad6 0x1b142d38769025a 0x14ac2e540cf90b6))))) (q (q (q (q (w 0x16ec42f80cf0b5e 0x1b142d387690f22 0x18406f40cf8b86 0x4ae12d876e81ab) (w 0x1372097c32d05dd 0x20f21e5c4b90822 0x37a223c2130496 0x119442e452b821e)) (q (w 0xafc38383a48ad7 0x172c2b585bb10be 0x4b42eb81f9012e 0x4c406785ab0b7e) (w 0x161e08488108ad7 0x15ae2b584b90bbd 0x21022d3c14b02f5 0x1ca42d545af857e))) (q (q (w 0x15ae2b585bb819e 0x7e22e5c46d05f9 0x33c2d5812d0262 0x175620086cc8ba3) (w 0x10ca1a6c34d0885 0x12fc25b45d78822 0x4ce0998131071a 0x110a1f2c32707c9)) (q (w 0x1b32321c37f0766 0x4b409881f5044a 0x16fc1f980cf0b56 0x16fe2b585db0b76) (w 0x171c2edc4111039 0xf9438e46c58b7e 0x5f412485270a7e 0x10442dd856b030a)))) (q (q (q (w 0x5f606785ab0146 0x1eb419d84ad0dd1 0xf9419385490a3a 0x7d40be811f086a) (w 0x10442e880a30266 0x173c2d9812d0262 0x33c2d585bb0ad6 0x16fc2e340cf8d8a)) (q (w 0xb22067c5df019e 0x33c2e140398072 0x4b61558444819f 0x210a098c3b30ae9) (w 0x8343b1413388ee 0xf1c1e7830e82fb 0x33c05086f2830b 0x149e3b685f2888b))) (q (q (w 0x15ae0aa805702d1 0x110a272c0cf09c9 0x31c1d745758702 0x116a2d5c2d1071e) (w 0xecc21c445b85a2 0x31c1d645b386fe 0xfd409284428b77 0xeba2dfc37f0766)) (q (w 0x1c241cb45c385a2 0x64c0a045c787b6 0x174620c87328b9f 0x42e081810b0ad1) (w 0x5400780190ac9 0xd3421e45df8b02 0xdf41fc843e869b 0xe461df839086fb)))))))) (q (q (q (q (q (q (q (w 0xefe25f841b09b9 0x10f606584250d91 0x1076065841d0759 0x1ad22f9c53505b5) (w 0x32c3a446b583da 0x10d419384328d8b 0x1c1e067875c8de7 0x18da2b6c0cf0ad9)) (q (w 0x33c2734637819e 0x1e067800689cf 0x185a274c0cf09d1 0x33c2794617819e) (w 0x13ae06784ea89e7 0x1452278c0cf09e1 0x33c28b4515819e 0x144606785108a2f))) (q (q (w 0x1432277c0cf09dd 0x33c0c4450d819e 0x16d606785b48313 0x1b3a38ec0cf0f4d) (w 0x33c3e246cf819e 0x146606785188e53 0x1e8a399c0cf0f0d 0x33c27e473d819e)) (q (w 0x1d2606787b089fb 0x159a3aec0cf1005 0x33c4244567819e 0x1d8e13a8824819f) (w 0xf961f285210a95 0x160a3b4c4f10a29 0x128a1b5c65f06d6 0x13da3c3c1a9033e)))) (q (q (q (w 0x55a034c06909ce 0x158a27bc5110a12 0x1a1400c800f002a 0x1e6e279830e8f23) (w 0x12823d1c1210539 0x121c25447a788de 0x28c2ca47ad86fe 0x14742a483e08f63)) (q (w 0x1526083872c8a3b 0x7fa3e2c0c909d5 0x102429d47f9841e 0x2b439c4803881e) (w 0xacc3cd40ad87be 0xe9c01582fa8567 0x83c2dc48098582 0x20f605f83a48b73))) (q (q (w 0x17da420c42510a1 0xdfc24f484383ce 0x1352424c47f0902 0xe422544d588fe) (w 0xe623f83170892 0x1a72428c3d10731 0x11fc1e283d109b6 0x14ec29982da90b7)) (q (w 0x4b6096853a85b7 0x210a299c06502d9 0x41406f484388ce 0x9ac3b887c690bb) (w 0x1a7418b831d0642 0xa3614686a109aa 0x1a7623f82bf0891 0x71c299c5330cb5))))) (q (q (q (q (w 0xc8418e81eb0bbe 0x11fc2258139062e 0x45c1e9843690bf 0xc5c18e87910b3e) (w 0x10da08bc66b0642 0x96442d83d3823a 0x1a743c8866b022e 0x21141ae885f1092)) (q (w 0x63c224844b093e 0x177c2fb847f0902 0xc5c190831d03d6 0xbd409c825c8b3f) (w 0x37212ec47f02da 0x82c061869d820a 0x196c032816b02a2 0xa340e3859f08da))) (q (q (w 0xc740f585df0bee 0x1a6442183170642 0x45c20180ec851b 0x21140fe835d1092) (w 0x63c225849f0072 0x11fc19083170902 0x2ac306403989aa 0x55430b878f0736)) (q (w 0x9741b0836702d6 0xb24032801d006e 0xcc01c846d0cb6 0x190423a818f0562) (w 0xc8418e85df0bee 0x14ca00ec66b062e 0x1124228846d0272 0x17dc23f801d006f)))) (q (q (q (w 0xc5c190831d0bbe 0x11fc0e38036803b 0xc8418e81eb0bbe 0xb443e34037862e) (w 0xc8418e831705e2 0xac415f865b00ca 0xa54149801d006e 0x177c2fb81c7051a)) (q (w 0xc5c190831d03d6 0x760f386991086 0x1a3a01bc1270885 0x13cc2f9401d803a) (w 0x112c42284488073 0x63e13a8284822f 0x10fa12ec1070ddd 0x2ac1ce428d87ea))) (q (q (w 0xc760558548862f 0x132a190c1990515 0x1b121b0c4bb079a 0xfcc35c436780ce) (w 0x110e033816c8807 0x7431281c7103d 0x1a8400e862504ea 0x11d613587ea803b)) (q (w 0x133226ac0ab0c65 0x12043d345338972 0x19e22cfc01d08fe 0x160408e84350822) (w 0x1204252835d0706 0x1d0a2efc01d08fe 0xb4433c45f384d6 0x167c2fb87ab0c1b)))))) (q (q (q (q (q (w 0x1a8434285df0cb6 0x12941ae84a108c6 0x1a3c00e847f0902 0x18c30682f28b3f) (w 0xdfc1c2865b0b02 0x118c1ae868f0b3e 0x11fc24084a1094a 0x26c3cd401d803a)) (q (w 0x105424884dc88ff 0x160601387488903 0xdba2cfc4ef0aa5 0x1ccc28845438a86) (w 0x17de03382f48bbf 0x183606380cd09e5 0x133230bc05d09d5 0x13aa312c4bd045e))) (q (q (w 0xf3c21b464185a6 0x9cc13785148cb7 0x171e1c385c68cd7 0x117233cc3850949) (w 0xcfc36744ab8956 0xda61ea83688d0b 0x11760db81bb08b9 0x36a347c46d0dc9)) (q (w 0x5aa34cc057019a 0x502350c03f008a 0x5ac0b380d70642 0x13cc16c83ae8643) (w 0x86c14246ef8c1a 0x12da0f8c1f1043e 0x86e23e81870a26 0xeac289c3430bd1)))) (q (q (q (w 0x152c1f147438842 0xc341f145218a42 0xf8e42b83aa861b 0x183427986a1075d) (w 0x86e23d821a8a97 0x1a861e684bb099d 0x5a40b681b102b1 0x364306818482b3)) (q (w 0xe1c1cc842d081e 0xebc02281688e93 0x1332022c0cd00ae 0xcf418744bd897a) (w 0x1c272821b0f56 0xea406382a50c1a 0x15fc1c085ca8f4f 0x10b429686590d06))) (q (q (w 0x14c033805d00c2 0x36c06c82cb0682 0xa9419580cb075e 0xe641cd88050562) (w 0x10da2bfc853070e 0x172e0c28397064a 0x152c27985cf0089 0x50402245058a0a)) (q (w 0x60410d8501000e 0xa1c10e80f88283 0x724394807904da 0x115c26184b680f3) (w 0xa2419081f10432 0xe428180790516 0x15c03084f909e2 0x18ac08386c50e66))))) (q (q (q (q (w 0xc3c1ed83270bee 0x203c28283af0282 0xe1c0f980a9013a 0xd041de8425072a) (w 0x15fc0658853075e 0x1e4c29c40f9870e 0x86422b8637096e 0xa2c144832103e2)) (q (w 0x13e4030841d00f2 0xadc18481070e66 0x140c2828531072e 0xebc02b803909e2) (w 0x203c04e80a9070e 0x18ac362806703e6 0xd042bf80f9084a 0x214c1c380cb075e))) (q (q (w 0x3e621d868280f3 0x16940a0c2590f1d 0x1e40528097084a 0x139203cc8530afe) (w 0x14b20c0c02305ca 0x36c1a0802305ca 0x8c06f41f1875e 0xe643a4842d0437)) (q (w 0x7c210ec3870736 0xe6c19586af100a 0x32c172c3870732 0xc862fa85e70613) (w 0x21642fe439580f2 0x10b603c83978bca 0x162a261c5cb061d 0xe5404b80a50282)))) (q (q (q (w 0x188a03cc079085a 0x50623b847d0fca 0x62612481890a49 0x1a6430587a703e1) (w 0x7bc25b41f1854a 0xb940c0847d08f6 0xc3a124c3af01b6 0xd7419e80fd01f2)) (q (w 0x19c3d583b701be 0xea430684e505c2 0xa9434c8407018e 0x1a641c981f10492) (w 0xcac15283c5100a 0x1e41c383990736 0x109430940f990a6 0x3e403c88530156))) (q (q (w 0x7c613084d681f3 0x3cc06d424987f6 0x3e4054805d0f32 0x104c42940f990a6) (w 0x2ac19040f981f2 0x1e603c80f90bc6 0x1de2190c455096d 0x7c3dd4395890e)) (q (w 0x11f423d84b6885b 0x4ec11981fa88ab 0x1406260877689f3 0x14161bf846d05f1) (w 0x1496260821909c1 0x14e6243846d0899 0x9b613682710a21 0xa2a138c3050619))))))) (q (q (q (q (q (q (w 0x1392182c1cb0472 0xc361cc839b0656 0x7ea2a5c0311061 0x5b22bfc13b047e) (w 0x740c845cb8336 0x95600e82548323 0x1c42128c01d04a1 0x7412645cf803a)) (q (w 0x1c4600e875e849b 0x1e020bec01d02f9 0x741324733803a 0x3e00e800e84cb) (w 0x520f0c01d03c1 0x7400c4015803a 0x1d2600e87d48033 0x772380c01d0e01))) (q (q (w 0x7442541dd803a 0x1d7e3ff8168803b 0x91a07cc16501f1 0x642a8416589de) (w 0xde41b8801d001e 0x91e4008612803b 0x11321b8c15b0b9d 0x51623781450916)) (q (w 0x151600780190a89 0x77235fc0970d7d 0xa6e150829b04fa 0x93c39981dd0ba5) (w 0x1e5c42342a18536 0x13cc01f83ae8ba7 0x27430680dd0eef 0x7d23bcc387023e)))) (q (q (q (w 0x83c03c4781895e 0x32c3bb86c480f3 0x14523bbc387013a 0x162a3d3c2270466) (w 0x1e0426747bb847a 0x1afe35f88368fab 0x17f23f5c1af04c9 0x6f235fc6bf01f2)) (q (w 0x1afc12347ff88e6 0x2a43bc4247870e 0x1de60a487f88d7f 0x5e23fcc0ff01b1) (w 0x1dda400c1e908e6 0x15223bbc5490152 0x1afc10e4805812e 0x20c602a80dc8d7f))) (q (q (w 0x91c1de8777061d 0x2132421c4230eef 0x32c3fc48478196 0x169412c87788ff3) (w 0x17f4309824707be 0x210c315484981f2 0x91c1ed864d1092 0x193405583089087)) (q (w 0xd2430943099086 0x210e31586a7078a 0x84409282610535 0x21243fc85a49093) (w 0x210c055821d0d16 0x3e42fe82470c56 0xc2435385e10c9a 0x103c35f8184843b))))) (q (q (q (q (w 0x1484195839a830b 0x3943698423012e 0x193412383bd070e 0x1e603c83090d4e) (w 0x11840ab87eb0ef1 0x8c27486950a0e 0xd041a380cd018e 0x1ddc1cd80d901be)) (q (w 0x16941ee80a50222 0x3e42fe838700f2 0x61418486a70bc2 0x1e6123864d043a) (w 0x87403c831d0c25 0x3e6014830c80f3 0x3c00c80150035 0x61641b860682af))) (q (q (w 0x129a10ec4bb0781 0x214a123c37f08e6 0x3e40fd407980f2 0xc2600a854481f3) (w 0x169218ec27d0321 0x109403c43bd8e9e 0x183419d830e80f3 0x2a421a864f0de6)) (q (w 0xf06153841101a2 0xc7203cc07910a5 0xad4159431d84fe 0x27405484f28567) (w 0x1a4c369859a856b 0x141e152852c8977 0xa12296c19b03e9 0x66409f45458f16)))) (q (q (q (w 0xc9c177419983ee 0x193e112877885df 0x11e423e842509b9 0x2342a4447d80f2) (w 0x1e423e869e8d7f 0x11f6092870080f3 0xa6c38881d50499 0xa6e05285a083ab)) (q (w 0xe1c35783c10755 0x6ec0ce81648783 0x1486195852082cb 0x1b52369c3d10bad) (w 0xb7c17e4701863a 0x1fae03888008eef 0x112a252c4990949 0x752400c48708de))) (q (q (w 0xaec2264843824a 0x9cc2a248498912 0xbfc16583aa8a8b 0x213601486329097) (w 0x9b22cfc59f0909 0xf8c218426d89d6 0x210e108884287c7 0x1e6a429c48b0951)) (q (w 0xe623cdc2d905ae 0x18ca290c39b0a42 0x840fd40f981f2 0x215e09a88008c67) (w 0x3523d4c0cb0f51 0xa94159485b823a 0x217e05287f88567 0x15b23d4c0ab0f51)))))) (q (q (q (q (q (w 0x534227457f8afe 0x33c29a414d8586 0x33e1c3839907c6 0xb0e23181350e29) (w 0x17c21f1c0970e41 0x1fe229ac5eb0f5a 0x96c13085a10e0a 0x1eb61bf83948e43)) (q (w 0x1d02390c7210edd 0x21ae15086d501fa 0xc3640381ef0619 0x1e423387730d29) (w 0x1b5c10d84e490db 0x86c1ee83988437 0x36406680c7070e 0x17f210dc6d7054a))) (q (q (w 0x84414c43dd90da 0x1d2429a486f83ce 0xe1c2f1858b0dfe 0x1ae229ac07908c6) (w 0x21aa37fc3870eea 0x1ccc29a8211063a 0x984382824f04be 0x215c2d4425b84b6)) (q (w 0x1c843b7886d04b6 0x14d60d7857e84b7 0x1a522bfc7730d49 0x1e412d877308ca) (w 0x119c310425b8afe 0x1dce05586fe8e43 0x17923bac25b0bfe 0x118c243872104d2)))) (q (q (q (w 0x1dd412d862700f2 0x45c0cf844a84b7 0x3e606380f884d3 0x3721b1c3630869) (w 0x95426b472180ae 0x1dd613a84e284ab 0x7d212ac3fb04a9 0x16c0b5486b8276)) (q (w 0x2126236884880b7 0x139220ec38d0839 0xa9c01c44e5854a 0x60615381808073) (w 0xa820eac21103a9 0xa9c16d42a18422 0x1e6e153879a85b7 0x2b20c0c03f0301))) (q (q (w 0xb7417e40ad8486 0x46c03180de90db 0x13661e284d890e3 0x127c0e082650edd) (w 0x21ce09e81f88383 0x1bfa0e0c1c10f59 0x1a9420886970782 0x14c17e48758d0e)) (q (w 0x2942c4487781ba 0xfec365860e90f3 0x21d437f829b0156 0x1bfe23386948d97) (w 0xf7436548758bfa 0xe1c26c839887bb 0x17c4233868089b3 0x10443d283c090f7))))) (q (q (q (q (w 0x99c24384d910f6 0x166a1e0c6cb00f2 0x21ec3f4858b08ce 0x96c14082150782) (w 0xf061ee86cb00f2 0x121c293837f0381 0x85403c84630586 0xf04365825b0502)) (q (w 0xf3c1e382da8383 0xe1c1d68043019e 0x1e41a184530c12 0x6943b040cf854e) (w 0x112422581170562 0xe1c03c8463090e 0x121c2318448842b 0x119c2c542c380f2))) (q (q (w 0x1d8404b82670976 0x131416182b10dae 0x1e443d87e90382 0x1b2c1c3825b07ba) (w 0x71c0c741c1842a 0x1dbc11285270f5a 0x1e412d81c107ba 0xbb407c418f8d96)) (q (w 0x37c06c8225007a 0x2ac08f86d709b2 0x96c4038079070e 0x86a07cc68b090e) (w 0x184a0e0c58d0e0a 0xb9c06740f981f2 0x1e9413a873509c6 0x1e41c384110dd2)))) (q (q (q (w 0x114c1d540cf84b6 0x9d421284e3042b 0x1e41c380cf0d02 0x702067c0f904b6) (w 0x15c412a858d022a 0x18043d681e903ae 0x33c3b9860908ca 0x1b2c12d807910ae)) (q (w 0x52440040cf831e 0xdb2067c0cf031e 0xba421a40f98676 0x63e06380d8822b) (w 0x205a0e0c0cd0759 0x484388421b8802 0x96e1d9857484ab 0xb0e1f483f71075))) (q (q (w 0x189a0dfc1bf0321 0xff40ab42e78a92 0xf0620082e987da 0xf761f983fb0b29) (w 0x8a611482390a29 0x8e6116823f0a29 0xa2a11fc1ed03ed 0xfa611981fb0326)) (q (w 0xc8c00a80190559 0x187a162c2c7058a 0x34c40742c790b2 0x16d41a187be87ef) (w 0xe21a1c3b10d92 0x9842ea43fd807e 0x136606b82f48977 0x1c822bac32505e1))))))))) (q (q (q (q (q (q (q (q (w 0x6ec359458d819a 0xd0e1a186c9075a 0xa2c143826f0e51 0xebc20783fc84df) (w 0xe341d643fd875a 0x192c3cf45b58836 0x1f0a2eac6f3086a 0x12c41d546b38a2e)) (q (w 0x79c10982988d93 0x84c0a181fe8d97 0x86c423859883ff 0x129210dc607090e) (w 0x93e12787330e92 0x10e2252c10f0d75 0x134a1bcc3b306f2 0x79c25483750586))) (q (q (w 0x10da161c48708de 0xa221ebc36507ae 0xb0441e44398392 0x9ce139843889a7) (w 0x10e635c83c51021 0x1ae420081030b49 0x44c17444398872 0x1622127c401049e)) (q (w 0x1dbc200824f0206 0xd742008723090e 0x1ae41e284330862 0x86a081c4390822) (w 0x218a10dc1030256 0x10042cc861f0202 0x40c345821b0d72 0x17430641038ede)))) (q (q (q (w 0x93e02e863e8437 0x1252174c7a50d3d 0xb6a200c4dd0376 0xb6e1d583ad0086) (w 0xea616583a910ed 0x13ca1d6c27909c5 0xbf221cc0a70136 0x1c60388471057e)) (q (w 0xefa162c2c50891 0x19821dfc38d042a 0x1802271c69508ca 0x37a2c4c60908ca) (w 0xb4438746338c66 0x40e20181028c7f 0xae435dc60d0a61 0x1c3e088824f01ba))) (q (q (w 0x894390c1070515 0x96e093825a8ec3 0x1dce181804d05f1 0x1e7e1b9837b001d) (w 0x1eb606682d90761 0x3722ddc38f0b75 0x88a3dfc0cb01fe 0x1cbc278422384fa)) (q (w 0x1ed213ec515088a 0x4243da472f81fe 0xbe236802e8f87 0x11ee23d84791065) (w 0x197a373c6e70731 0x1fa6344866f0262 0x1b263f0833d0d91 0x1f8630d81030c39))))) (q (q (q (q (w 0x14aa408c2110da9 0x97c26d483380c2 0x33c3024857891a 0x211c2ca48638c06) (w 0x40c067854c90ef 0x4c43fc5c510fb 0x180a440c017001a 0x211c1ee48838206)) (q (w 0x98443b43dd9106 0x100c44183dd09ae 0x12ec2cb43dd8256 0xf7433144d78146) (w 0x3fc0f8859690ef 0x181426b83f301be 0x15ec12d865283e3 0x17bc0f8806100ce))) (q (q (w 0xf74095887707e6 0x7c420182c283e3 0xa3c36a873283e3 0x1dbc3a0825b8422) (w 0xa842cb80fd014a 0x7c406785c51086 0x2ac3ce8604851f 0xe52161c0cf012e)) (q (w 0x19c329838103d6 0xb0c06f80610af6 0x7c4067828f0bde 0xa3c07f8596851f) (w 0x7c612481f1019e 0x1a72124c1050af5 0x33c41d428f80c2 0x7c06c42c38f8e)))) (q (q (q (w 0x8ec145401f81ba 0x49c04343958396 0x135e120886a87bb 0xcd439a86f301f1) (w 0x1d1207cc413083a 0x106c354469d8236 0x1be42264735871a 0x7ec0fb8139095e)) (q (w 0x40c33246f9846e 0x40c4314745819e 0xcac177479d8c0a 0x20ee197851c85df) (w 0x112a431c3c509a1 0x1334241886b826a 0x121c22848778972 0xe2c1cc4451826a))) (q (q (w 0xbca04fc09f0717 0x4d4347488388ca 0xe641128262910b 0x4c3eb820284c7) (w 0x1f5c1024887826a 0x20e42d647d78b5a 0x4d404b80ab10f2 0x8dc11e87d68b5b)) (q (w 0x1f5e09a8013044a 0x70241cc4830df9 0xf84278838d0836 0x29c05580a30136) (w 0x8dc3b141c18a7e 0x27405484f087c3 0x22263df801a90f3 0x5c6107815f02e1)))))) (q (q (q (q (q (w 0x133201bc385006d 0x73612281cd0b96 0x1cb2274c09b09d1 0x161c33f45cb8156) (w 0xd941ea84369117 0x2241a88080911b 0x76412643518242 0x6740cb828a83b3)) (q (w 0x1b440af855a911f 0x1a2c2e884328da3 0x1b8443383b3078a 0x1efc04b80670cc2) (w 0x1f2c2d280ff0ff2 0x19fc0a488918bfa 0x161c34548938ce2 0x225e10886dc912b))) (q (q (w 0x256049809501d5 0x3ae051824303f5 0x69c04083510fd9 0x792040c18b033e) (w 0x20418e814f0422 0x14c00581050b0a 0x178406c80db01fa 0x184c07585a50186)) (q (w 0x4e433f81030d4e 0xc740f382968103 0x1e6c19a418b8422 0x484345858506d2) (w 0x1a540c580fd024a 0x169434f85e1029e 0x4e408186a701d6 0x14ea0c5c613083a)))) (q (q (q (w 0xcd427584350676 0x161402a85d106d2 0x49409080dd0d16 0x1074326869f01fa) (w 0xf0c07141e58cfe 0x794358809501da 0x30c0c5818d034e 0x40c35380eb0b4a)) (q (w 0x26c04b81390cfe 0x2c3098081014e 0x1f5409984cc8103 0x29c1d786ef0682) (w 0x12bc25a81ef0d7a 0x89434a81f503f6 0x30c44986130102 0x40c35381390c9a))) (q (q (w 0x3ea040c6710cfe 0x161406584351036 0x95407e85d104d6 0x79c33f81d50532) (w 0x8442f0847d0d16 0x1a9c30980eb0b4a 0x25609c867f0206 0x2540d287010499)) (q (w 0x3ac2d285e10422 0x19fc08186a70c26 0x211437b40958272 0x8940d287d503f6) (w 0x4e408186a70c26 0x62e065828e81c7 0x22520c6c1210b0a 0x69607683c507ea))))) (q (q (q (q (w 0x69e2a5814f006a 0x3ac2d2818d0349 0x69609c81030d4e 0x7962fe806110b9) (w 0x1a2c04483810cc1 0x36c2e8805300ce 0x7942c280cb0d7a 0x67c0d2809703f2)) (q (w 0x152c071818d034e 0x3ac2d280950bfa 0x40c35381390c26 0x224433f40958cfe) (w 0x173c36840e3812a 0x51c18e86d50416 0x25410680e30286 0x20633885e10102))) (q (q (w 0x256433822510c5 0x146c066883103a1 0x6cc28a850d09e2 0x13c2071c28b050e) (w 0x87c0db85150d7e 0x5b40b3805d103e 0x4e4326869f008a 0x87c4124045896a)) (q (w 0x12142a984ef0456 0x19c408186a70d3e 0x51e040862b0cfe 0x31c2dd83a9075d) (w 0x143c15f838308da 0x144411b82830cc2 0xca43ca84cf0bee 0x16140a3832f065a)))) (q (q (q (w 0x1a7c02281cf0392 0x18ac33f81030d4e 0x1bfc25a84af0102 0x1a2a0a3c6710d4a) (w 0x47c33080530262 0x72c447844302da 0x19c409c86ff028e 0x51e35280810c56)) (q (w 0x13c406685b70d79 0xa2c14381b30a2a 0x29c1978107111e 0x7bc0f681fb0faa) (w 0x17f40a48613046e 0x4e4326869f028e 0x19fc33881030d4e 0x3620a3c0810c56))) (q (q (w 0x144428780c7011a 0x112046c1c90506 0x1adc2fe808d10ea 0x8f430985a5017a) (w 0x1f94112823b0456 0x1a7c2578147099a 0x19fc33881030d4e 0x11635280810c56)) (q (w 0x21d422188670cc1 0x169405e86b70bfa 0x20ac3098225047a 0xf1408186a70272) (w 0x40c35380450996 0x1a9433f80810c56 0x1d1c345408d8ce2 0x110c33086ed028f))))))) (q (q (q (q (q (q (w 0x131c43a85fd0272 0x169405e86b7011a 0x20ac3098225047a 0x40c3538139008a) (w 0x1a9433f80810c56 0x20431587210ce2 0x20143b086b6811b 0x636235844282cf)) (q (w 0x1bb20a3c11f028d 0x1d1c145868b0992 0x17f40c68661028e 0x40c35381670272) (w 0x40c353874b0b4a 0x1d2c2d280bd0cfe 0x1144158613011a 0x19c408186a70272))) (q (q (w 0x1a9433f80810c56 0x48c1d9843a811b 0xe0c345840707ea 0x13f433080f90b76) (w 0x152402b806700ba 0x73c2c286c5020e 0x20ac326869f0bfa 0x40c3538139008a)) (q (w 0x19fc040862b0ce2 0x184c0a480e5011a 0x1a9c09c80451056 0x20431586710206) (w 0x111439440f98cfe 0x15240a485fd00ae 0x193434f86c50f6e 0x3e42d286a70222)))) (q (q (q (w 0x1144158613011a 0x1a9c09c80810c56 0x116338867f0206 0xae202bc2d70755) (w 0x8f434e4081864a 0x118c15886f8811b 0x3e605580790dae 0x48e10981e702e5)) (q (w 0x51e0ca819303f5 0x59e244846f0951 0x67e188831b0809 0x18ba03ec1c300f9) (w 0x2406041a580ce 0x15c40328882834f 0x49c0c5857080cb 0x18042c880648317))) (q (q (w 0x18241ae837f070a 0x70e13484a880cb 0x190c0e7c49b0c01 0x70c24186fd078a) (w 0x1e4301818b00ca 0x184430485e308ce 0x17a2032c60f0f3a 0x79c123818b891e)) (q (w 0x109406587650c02 0x1e74308860900ca 0x70e16a82f080cb 0x161a0e8c0f30d59) (w 0x7640f041e587a2 0xdec3fa41d98e22 0x3dc2f441e188da 0x47406f40f78f0a))))) (q (q (q (q (w 0x1f61ad807c843f 0x8ae02f805909d5 0x13d212ac4190ee9 0x106440e42698832) (w 0xe0c2398822852f 0xcb60f587a28637 0x10c21a8c40109c1 0x17a21adc41506be)) (q (w 0x1b0410c84cb02ca 0x219a0b2c4b90d5a 0x7ac33c4219816a 0x47c089816486d3) (w 0x440d341658866 0x69e12d82988023 0x206179808105e1 0x14ea12dc35f0fc5))) (q (q (w 0x29c27443818456 0xebe19d86c88753 0x68611081a1037d 0x9b20dfc0a30b2d) (w 0x72c110c0c50192 0x41c143828b01ba 0xf0e06287c484db 0x100632481030c61)) (q (w 0x19ea20ac0671025 0xcda263c66d019e 0xf3410e43378a96 0xfc4184421d8712) (w 0x28c295430987ce 0x93c2c684ea89c3 0x121c236844a89d3 0x65c2664135826a)))) (q (q (q (w 0x4ba0cbc23b050a 0x4be17786fd0652 0x1ab4142c1bb0bd1 0x13d613f881085df) (w 0xde20ffc25703fd 0x11a431f437987e2 0x13f623c86b288d3 0x9b2193c32707c9)) (q (w 0xa94387426d80ce 0x197c232869287cb 0x36c0c0883e8a1b 0x1b5c1c383990656) (w 0xc1a085068303 0xe41f81810d5e 0x5ca0c0c0ab0c21 0x2122283c1e70422))) (q (q (w 0x214a19bc489066e 0x384111450f83c6 0x217c2d140e1849a 0xb6e17482da8447) (w 0x1f7c3e442e9884a 0xc1c1e686a106c2 0x1d0c1744307870e 0xe1c34a84b90b8e)) (q (w 0x1132174c3bb05c2 0xd860a4883707c6 0xd8411284830a65 0x8542f443618ef2) (w 0x1e41f1c425042b 0xa174c2e9070e 0x25c1cc839b07b6 0x18ac07c8613106e)))))) (q (q (q (q (q (w 0x32c35784071042 0xe1c3a785a507d6 0x21d41dd837f05c2 0xe174869f00f2) (w 0x177431488430445 0x8c2724223819e 0x37c06380cd0656 0x44443083990736)) (q (w 0x88a174c387014a 0x1a4c23385fb10b2 0x1e406780030d4e 0xefe20d83be8007) (w 0x60604b88370301 0x604290842100ad 0x1a9c11182e9077e 0x1a6c17083870856))) (q (q (w 0x1a4c23385fb0c92 0x184a02bc0cf00f2 0x46c07c828b0c9e 0x71c0f385850c56) (w 0x60602b82470636 0x184c3bc82510779 0x169207cc5e101f2 0x111c42186130f06)) (q (w 0xe1c0c880f90c56 0x1daa07cc5e100ae 0x88e0eb849903c2 0x6f624581df0379) (w 0x6f407c82230301 0x119c00184630bfa 0xb6a001c0790d2a 0x171c3a18425042a)))) (q (q (q (w 0x1e400184b9060e 0xe02b82e1070e 0x15e22a812d096d 0x20fc02b808f0565) (w 0x1b5c1cc82e3079a 0xa9403c85c7070e 0xe1c3a184b90dae 0x162405582e5019a)) (q (w 0x1194346863d06c2 0x14342938463070e 0xc03c84e3019e 0x15c1f1865680af) (w 0xe1c00184e30a1a 0x196a02bc079019e 0x15c30e408f86ca 0x1b0a07cc6270c36))) (q (q (w 0x40c333412d8486 0x144a0c0c675019e 0xcf42f441bd8682 0x40c2d141df867e) (w 0x40c2f642158b2a 0x6ec23042238bf6 0xf9c1a541b7836e 0x111c0ee817284a3)) (q (w 0x202a152c2130292 0x11bc15242b38226 0xb8e02b86a285b7 0x13ac32f88031095) (w 0x14c1768023079e 0x37c1cc80c7019a 0x1a6c36b82b101b2 0xed423183870c92))))) (q (q (q (q (w 0xb8c34480790726 0xcec1e3873c818f 0x10d435784330086 0x192434d83ab0de6) (w 0x2a41718689070e 0x20fc17583fc8087 0xe1c30686ef01ba 0x103c20484c300f2)) (q (w 0x31c054809d0086 0x1a241c386490d36 0xb8c344810905c6 0x17ec23386928087) (w 0x31e1f78866813b 0x5c2066c75b0de1 0x5c627a85510092 0x86e06c821b01bd))) (q (q (w 0xcd2171c41105dd 0x15d417942e585a2 0x155c2ac851f0456 0x9cc2ef42e9892e) (w 0xbb61af843485d7 0xad2183c46b0f55 0x8ac06f80dd0192 0x96c36d830f0a76)) (q (w 0x1812047c6d9011e 0x184c3ce86110efe 0x6c40da8460856b 0x1d9218dc1b70512) (w 0x32c1d8433d8196 0xd0600f879a867f 0xf5421883290995 0x32c2dd83408697)))) (q (q (q (w 0xd062098109066a 0x182c2c383d50792 0xd7e3ce86110c12 0x23a038c38300e1) (w 0xd7c302408f8212 0xd8603785a686bf 0x184c032846d039d 0x181c15a85ff0c12)) (q (w 0x5b2032c60506be 0x1a120e7c0230052 0x14043798435032a 0x1cc412a878d0c76) (w 0x43613a810d0512 0x19212ac5cf00c9 0xcac38442b58256 0x33405b817086bf))) (q (q (w 0x111c0ee88370b72 0x33608181490bba 0x117c25886e90fd1 0x94400e82fa82e3) (w 0x25c3fc401d8766 0x168c2ee85cf0f1e 0x1fe42d141dd8f96 0xf1414b43ab8f96)) (q (w 0x197c3f48867076b 0xe4c06e805300ce 0x30c1d5809701fe 0x168c106820b0d4e) (w 0xf142eb43ab8f96 0xb2c00e83a50d12 0x197c15f86a702e2 0x5a4029806701ae)))))))) (q (q (q (q (q (q (q (w 0xe4c04b82030272 0x83434983ab02a2 0x7742fd809d04fe 0x27605b87bc803b) (w 0x1f2c2d1801d0ff1 0x19ba00ec67d0d46 0x148a06bc67d0086 0xb7417c4151845e)) (q (w 0x7761b882a482e3 0x4b412183d90e6d 0xfc1a0803884ff 0xcd421a86f30676) (w 0x7c06e84130ffa 0x42413440398212 0x4f41af87dc807f 0x215426584ed073a))) (q (q (w 0x21441e884b5095a 0xa96106806484d3 0x8440f3847306c1 0x19438287b08677) (w 0x13b407585948683 0xcdc1e281f30682 0xaf409c81f306fe 0xfe419b43719092)) (q (w 0xaf41bf821106e2 0xeae0f981f101ae 0x24239806f0eed 0xdc2037c2bd0622) (w 0x1bc00683ab08fa 0xaf60f880d706fe 0x32c2f6828f0af1 0x29406a437180ae)))) (q (q (q (w 0x198c2f785970af6 0xeae093837101ab 0x8340be847d01fa 0x1bc00682bd00ca) (w 0x10a41bc406f86fe 0xc4418a806f057b 0xf9c16f880880df 0xecc004837f001e)) (q (w 0xa4414a8162801f 0xd54220800b0ece 0xcec004837f0fde 0xecc01783b3001e) (w 0x4941d5400b86fe 0x2ac276400f81fa 0x21c03e8766805f 0xdfc09381eb00da))) (q (q (w 0x15c33840098012 0x123c21e406d8cfe 0xdc40f3824702c7 0x18439280648523) (w 0x198c00785ef02fa 0xa442bd8295820a 0xcec036800d0012 0x1712004c06f0016)) (q (w 0x1652001c5c10006 0x198a005c59700ae 0x1941a080ad0ff2 0x1ffc1ef883880df) (w 0x3c14881e70cc6 0x2c037817d024e 0x7c406b806d0006 0x1bf4241877a80df))))) (q (q (q (q (w 0xcee24787668523 0xf1421f84070bd2 0xa542bd81eb0522 0x7c406b806d06fe) (w 0xc03781251086 0x7ac19d843c8523 0x1bc421829106e2 0x1efa001c00300da)) (q (w 0xab415782fb00a6 0xc8c00a801902ae 0x55e1d985bf06fe 0x1412148c17d00c9) (w 0x11041a982bf0766 0x82a14ac3b306fe 0x1ca17dc04b0092 0xafc09882f905ba))) (q (q (w 0x11b4039c3b306fe 0x16bc12342dd824e 0xdfc23682dd03ce 0x55c14a81570766) (w 0x55e00182510006 0x5f41e286df00c9 0x16fc2cb85c50c86 0x7c433e867f0972)) (q (w 0x16cc1e286fc852b 0x91c3ff83570906 0x7c433e807303ce 0x11b414a81270cfe) (w 0xc0ab82510f8e 0x15c33340038012 0xdf403740098cea 0xc4415e400f801e)))) (q (q (q (w 0xa3c2bd406f862a 0xf72039c3710bde 0x7ac0f0415783d6 0x79c0b3407380e6) (w 0x1bc061837f00e6 0x13d403a824680df 0x3a039c31103ce 0x1cc18a83110852)) (q (w 0xc4418a82bd00de 0x1d6406e40038006 0xc74365400f8bd6 0x211c03281ff0b9e) (w 0xb6a037c5bd09ea 0x192039c5bd0412 0x3c03780731016 0x49409385930196))) (q (q (w 0x5aa007c65301fa 0x135c28c85110c2e 0x116442185eb051e 0x1eb41d8859308a6) (w 0x10f417785bb0d7a 0x32c21288470a02 0x196431685bd0502 0x198432b81f10cbe)) (q (w 0x3c0be80650ca6 0x1c2a007c0030b7a 0xe641ce835f0712 0x12e438684cf033a) (w 0x1ce3e5806480df 0x136a03ac5f30cc1 0x197c246825f0fa2 0x1984084841900ea)))))) (q (q (q (q (q (w 0x195203ac5bd063a 0x164a0b3c661052e 0x89413087330a6a 0x18b42de85eb0d9a) (w 0x69c150417d8cb2 0xf40be821103ce 0x16f406c80df0186 0x164a0bec0750212)) (q (w 0x2ac05186510976 0xf141a4806502fa 0xd8a0bec65502ce 0x3741e1853b082e) (w 0x3f409085770eb2 0xf241ea86590c5a 0x69e2f583d90b26 0x78c01983b9074d))) (q (q (w 0x69c14e80ed03d6 0x19441e28097014e 0x197c1ec859307a2 0x195403a886f02fa) (w 0xcb442d85768067 0x1d443785eb0066 0x5f432f83d90b26 0x1d6406f40338caa)) (q (w 0x17ac3a084f480eb 0x164c2de824d00ea 0x4740be865f07b2 0xe8203ac6550aee) (w 0x1d404b80ed8772 0xcc1e88651078a 0x1d632a817d0cbe 0xf4432883c501d9)))) (q (q (q (w 0x3c32a817d0cbe 0x4ec01d876881db 0x151c0f781ed027a 0x2d405d81f703f6) (w 0x7542f580ed012e 0x9340d780750242 0x18b42de8033044a 0x164c1e886510cb2)) (q (w 0x19540be865f07b2 0x66c0fd4033801e 0x1d612085330077 0x59a076c0ab04d1) (w 0xa5a019c033001e 0x1f2c328866107a2 0x1fdc33041678caa 0xcc03281670b26))) (q (q (w 0x3c32a817d0cbe 0x59e0ee87788067 0x424065872b0f1d 0x5f63e582590cc6) (w 0x32c084818f0071 0x16542cb8867012e 0xf441ec817d0b3a 0x1940198297078a)) (q (w 0x35c066801c82fb 0x1940be801d8cfa 0x5f61068756819b 0x1fe433287cb0b31) (w 0x12436e887b00f2 0xe8c0be80970ac6 0x19cc104820d0402 0x13c0c581c48093))))) (q (q (q (q (w 0x5f643486c0809f 0x109402785630126 0x17242e7824b0e92 0x9642cc874f0cca) (w 0x1fc2027c22500ca 0x199402782c1017e 0x89412c85990e9e 0x81c10486730092)) (q (w 0x2dc2b1404980ca 0x19941e284d302fa 0x19cc0b08079099e 0xc7427a820b10f6) (w 0x83411282570b9e 0x1662027c4b90b92 0x25c33987cb0ff2 0x21ea049c20d0402))) (q (q (w 0x199403c846302ce 0x13c2e486730126 0x3c06686890092 0x19fa024c0650066) (w 0x1a9c2d283d90e4e 0x1bc2027c68b04b2 0x59c43a4093808a 0x19fa05fc4630bc2)) (q (w 0x13c04980bf00f2 0x4ac0328049001e 0x1d14339404980ca 0x11b42438116809f) (w 0x97c02481f30066 0x1fac09440938ede 0x24c10882a102b6 0x3c3b782610e66)))) (q (q (q (w 0xce01981350066 0x1ad2049c0a708fd 0x1e9c13740bf844e 0x2dc10240cd84e6) (w 0x17943dd85fa822f 0x187411e85968253 0x20c0d180768257 0x14b42664077810e)) (q (w 0x32c01c41618482 0x29c06d40398b76 0x111428a416780be 0xe00185f882fb) (w 0x88a0cdc0330bf5 0xb842fa85ef0072 0x17f400185f10832 0x77c10e86ce8347))) (q (q (w 0xd2c0ce827901de 0x1ab426784330862 0x14041e884b90dfa 0x68c0cd80ef8832) (w 0x17c417085f50bce 0xe2fe85f90006 0x4320cdc35d0df5 0x104c01c410d8832)) (q (w 0x2f605e80648073 0x17ba0d1c0970e59 0x1c7c08280dd0196 0x19a20d3c0370ade) (w 0xfa20d7c69b0206 0x1e020e2c1110146 0x223c14587e50326 0x7f40bc41938466))))))) (q (q (q (q (q (q (w 0x50c032417982ea 0x77610180648287 0x3020f0c20500c9 0x2cc03240c183e6) (w 0x2de05b80648167 0x1920f1c21300c9 0x94c03241eb841e 0x5260a4806483df)) (q (w 0x1920a7c1f3029d 0x1c6403241fd84ce 0x80e13280648403 0x192102c7a100c9) (w 0x2e403242078f1e 0x82641e80648173 0x192106c77900c9 0x1b2c032414d829a))) (q (q (w 0x7fe0ff8064841f 0x192109c88700c9 0xc0403241238246 0x91e0f98336843b) (w 0x192008c1f30021 0x7403241f38ff6 0x45e08b8064803b 0x19204ec09d00c9)) (q (w 0x5e4032424b85b6 0x8c010871680cb 0x15ec08780d48047 0xf7c052826281ab) (w 0x35c092800b0cc6 0x83406a40a583e2 0x2c33180ad024e 0x2940f880d7024a)))) (q (q (q (w 0x77c0de82f2814b 0x2bc42681fa81ab 0x3c607881d0815f 0x1ba01bc0370491) (w 0xf141fc83eb0fb6 0xedc2f787b5006e 0x19dc00782e103aa 0x2c05286350b8a)) (q (w 0x2ac0f880d7015a 0x294148806d0cc6 0x1df429940378b8a 0xdf2036c2250526) (w 0x49418883150852 0x125422c808080df 0x145c19c85310aba 0x38409e813b0f8e))) (q (q (w 0x76c221816b042e 0x1b414e81c70e92 0x17a413581bb091e 0x19dc41084070d5a) (w 0xfd40f8867d0726 0x4940ea85ef00ce 0x171423e806f0cfe 0x1c2a036c037001e)) (q (w 0xeec28e86fd109e 0x17dc3e381bd06be 0x1b41ae8375060e 0x17bc33f84b900de) (w 0x10ac072812503aa 0xe4c31a85c50cee 0x7c433e8037001e 0x1be03184e080db))))) (q (q (q (q (w 0x19fa052c3850af6 0x120c20383690316 0xf142668127087e 0x1bc39c84af0af6) (w 0x90c05281bf025a 0x1b40f8867d0b2e 0x119433a406d801e 0x1b6007806d014b)) (q (w 0xc7409c80c30ebd 0x25c10081dd094a 0x18e03182a50f6a 0x83c12a815b0495) (w 0x18c2f781ff063a 0x165c07e81270af6 0x29403680730522 0x18e01b85c5001e))) (q (q (w 0x63a036c0a710e5 0x191427440a58132 0x1bcc29d40a5814a 0x2b605380d109d6) (w 0x1682021c0cf0085 0x11b4224400b8016 0x53a070c2bb0912 0xcbc242410f8352)) (q (w 0x11c40a4844c82f3 0x11b43cf83028317 0x4060808596831f 0x1de188837700ed) (w 0x5e60bf81790c49 0x74633e827f0b2d 0x10da0eac4af0999 0x121c16241db8216)))) (q (q (q (w 0xf4c2b441ff880a 0x83e27085828403 0x85e2cc84e10af9 0x804029827f041d) (w 0xdcc0ff83ed042e 0xd74198837f0706 0xafc17f82f900a6 0xb7a100c3c508da)) (q (w 0x804081820f833e 0x1b8c06f42178856 0x165c0898249886e 0x11b415f8217037e) (w 0xfcc02741bf878a 0x85c1078200842f 0xd5425341bf837e 0x3040a7801902de))) (q (q (w 0x1124370802d0352 0xdfc23682bf089e 0x6fc09883f104a2 0xac37040198402) (w 0x30607585a08057 0xe7c00c80110dc1 0xdcc0b84011857e 0x4741244015802a)) (q (w 0x158c17c83830aca 0x1b8404b80b5055e 0x541fa83c5110a 0x4439f83ff07de) (w 0x63a00cc2bf08da 0x1cfc1f780190056 0x1b82008c2bf0022 0x7fa00cc011017a)))))) (q (q (q (q (q (w 0xc6417c839f06fe 0x11b444282af0626 0x6415f8011043a 0x541bd87728057) (w 0x440a682bf0056 0x20cc2f8401588da 0xd740ed85990afa 0x1b8404b82510032)) (q (w 0xc7c3b98383078a 0x874442846d029a 0x5415f8011073e 0x62c24e80648057) (w 0x1dcc02680510056 0x874442814d063e 0x11b400880150dc2 0x42c2be402b857e))) (q (q (w 0xbfc02980df020a 0x25c12880190056 0xc7c3b983830dc2 0x874442814d002a) (w 0x4615f846d0022 0x112200ac0bd018d 0x121c2244019821e 0x1f5404b88688057)) (q (w 0x14611b86f9009b 0x1961c9819b0089 0x7ea028c2bf00a1 0x194227404d809a) (w 0xaa032c2bf08da 0x158a063c46d057e 0x79c36e836102be 0x43e23686f90c3e)))) (q (q (q (w 0x28c43383ef0b31 0x84430f411d812e 0xafc08e86f9021e 0x1a243c882f708da) (w 0xdec1b98065009e 0x5ea098c0110766 0x5240c5849d03d6 0xbdc23682bf0262)) (q (w 0x12430f41318022 0x542cc408d811a 0x15f43c882e1011a 0x17c402786890706) (w 0xecc1bd837300ca 0x47442e40158022 0x1e442f88061002a 0xdcc03283830afa))) (q (q (w 0x5600883b306f6 0x5ea046c3ef0431 0x79c07581390422 0xafc08e86f90c3e) (w 0x53600883b308da 0x2dc08b84830129 0xafc0a681490316 0x166417b804f0d12)) (q (w 0x1e4400a8131011a 0xecc1bd837300ca 0x84408740158022 0x219c05d856300d6) (w 0x1be430f83ef011a 0x13c344846d023a 0x19600883b3057e 0x12bc09c87f30999))))) (q (q (q (q (w 0x1664121812d01d6 0x1a2423682bf00ca 0x19600883b3009e 0x11b403281490dc9) (w 0xecc05e818480cb 0x1ac436408d8022 0x82405b8319012b 0x1e44046819f10ce)) (q (w 0xafc44281491092 0xecc027801508da 0x128a046c0650022 0xf1437e848302c6) (w 0x16640f380b510ce 0x1a2c02880eb0c3e 0x23402786890ce6 0xc6409c80110766))) (q (q (w 0xafc2368015012a 0x256347814b110a 0x187a026c2370099 0x1e44244804d104e) (w 0x2343478139012a 0x1a2400a846d00ca 0x19600883b3009e 0x219c1e286fd0d15)) (q (w 0x120c245814f006a 0xecc027868900ca 0xd5424f408d8022 0x11b415f802d05fa) (w 0x123c21e868a805b 0x234016814f0f0e 0x19cc032801508da 0x1662016c0110766)))) (q (q (q (w 0xafc12383ff01d6 0x1940278689002a 0x53a046c0110766 0xfbc43380bb0a1e) (w 0x5423680eb0b32 0x1a24032804d0c3e 0x4e40468791009e 0x113c01680110766)) (q (w 0xb1a016c46d057e 0xb433982e10092 0xb600883b30d16 0x222a026c5870cf9) (w 0xf1402683c50dfa 0xafc29c844d0906 0x112026c02d08da 0xb41c9804d076a))) (w 0x19610f8564809b 0xb2c046c73b03f1 0x9583a2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,110513871978536),(3,1805979735667294212),(4,123709286195302),(5,123709286481948),(7,123708011126856),(8,14497259721),(10,117112015757433),(12,8560172048098247344181),(13,702641815212294172),(14,138551418126388),(15,2147663877),(17,382835106726879237),(21,16980443332),(22,117111478231136),(23,50583239565348),(25,139101173915720),(27,1013426477343907926),(28,563008234047856712),(29,490925348289355796),(31,69825498619933),(33,8322211925),(34,11073994836),(36,106110992842804),(38,121510330703993),(39,16980377696),(40,70125556755916141342662692),(43,123703179010133),(45,3837251556495415623687),(49,123708011126870),(50,44131105681782117572444168),(52,178283314408939000453610389508),(54,29140413915141),(55,40135731421201),(56,959377234837446801),(57,117110941655092),(58,572025875709927444),(59,557135585493246925617446846596),(60,6980034645),(62,16040190086),(64,97926828689894800309157892),(70,38386973832966429995204628),(71,477434892520071234),(73,262470492037476332792856092678),(74,623981929615313647830527410196),(78,9298118361792853803060),(79,50583239565331),(82,14647255274312175976477),(86,144295842370696156140246871918623695454214),(87,46733271146501),(89,86321663205428),(91,117107988783156),(92,101165606936628),(94,117108525670452),(95,46733606740021),(96,702630269400031268),(99,16980287689),(102,122106193731489567057715232),(103,16979255381),(106,4686036001855554265096),(107,16913170556),(112,1679561),(113,144294180267732053650733324581469654499332),(118,4612122914325319295017),(119,4686036002956273950786),(120,69827377242135),(123,69827377872919),(124,123709286776896),(128,85767678861345),(129,16980287575),(133,85771571437601),(134,572015433302425665),(138,3579091728801565245449),(145,8560158537849188417588),(148,9298023796647515365416),(149,864776898751414333),(151,4686036001855420047430),(153,15053034108739421585474),(154,16980189347),(159,1315075283132653572),(160,105561505751093),(161,95119098552372),(162,13154754729),(163,29140346839060),(164,11342749748),(167,774711505958502453),(168,68725651234869),(171,8301971688004395319432),(172,88859885123832280323784710),(176,563017027187785773),(178,38388006936217796809031732),(179,40135731363845),(188,1639378990081204277),(190,262463237744553761984366157830),(192,2072678),(196,307041168638452088749129302044),(198,544975690307805220),(200,102266259734690),(201,562985691106353184),(203,563017027993190445),(204,88253540411941717050294276),(208,105016045478050),(209,9999933472),(210,436895897998401565),(211,68010194893598956938928168),(215,68176902283348),(219,468430990793498671),(222,69827377619015),(224,8214690355266556165292224770646037),(225,3837386678229943779335),(226,35737685041181),(230,309521885895968766771362668552),(231,468412297619251205),(234,68726724984883),(236,7121271963854503649425),(238,101166076821556),(239,69827377635407),(240,103365100077108),(241,106115288604724),(242,68725987008597),(245,12416524340),(247,139100906020916),(248,16980385985),(249,117110337478708),(254,139100905775156),(257,1139514621251829812),(258,139101174267956),(259,106115489759284),(262,12617850932),(265,959367886638841884),(266,702629717429878812),(269,15089828501748629897236),(272,32038969482774016138862596),(273,756672912958324776),(276,14905446628856040898589),(277,1787969188669833225),(284,14905446626656480772125),(287,32989308690452),(295,22542136090629),(298,869298643609600052),(301,53331616145440),(302,8523358256),(310,32039227741695748285472772),(312,12839492374438441771036),(313,571992889958408224),(318,17613751723476818195269630866791481350),(322,572025878461538351),(326,8302034749398522790045),(328,106113745027124),(331,8523620444),(333,85769960726549),(337,80273342496835),(338,12953526324),(342,887298196832829572),(343,896305396087570564),(345,53329870954518),(346,16980123700),(347,1459208065542299652),(348,1459212463857246212),(353,1139530566720929996),(356,954875284611965060),(369,572025878663061551),(370,56631359103049),(371,105561170042900),(372,171520758116787438012234728710075478032402),(373,2576128488644199574254043720392736),(374,436900846203641888),(375,69827377741871),(381,104465953792135),(386,292758717542432797),(387,544979540276461609),(388,8302030245798761267240),(390,210474592314386612064247398404),(391,15053020595190753755202),(393,923326993851793540),(395,50583239688245),(396,932334193106534532),(397,3837386676580475330592),(398,106115691282594),(399,986377388634980484),(400,4501505510174121058354),(403,2515281262251981731508037960089628),(410,6510272582),(414,56631157776457),(415,6308945990),(417,314467601055266502029913276420),(418,38387453479846891496267846),(421,563017030140936269),(422,1013430876934627488),(424,13503588686185123004494),(429,572010485164662857),(431,68727664648261),(435,47833655287849),(436,1071986468787331217),(437,9298059812248247607377),(438,262470492148165809933201719312),(448,262470492037476336642019180553),(453,50583239294995),(456,14757823148216879308818),(458,562985690569449504),(459,105564391268392),(468,1769950940997263366),(470,69826371108911),(471,468430991934496847),(480,1139532216055480348),(481,218257487486980),(485,572025879535558743),(491,436891499951816733),(496,69827377504309),(498,215426957082083958360136458248),(500,292763115857379348),(507,47833252274185),(512,68175560081475),(513,16980386005),(518,53332488708128),(522,544975691784421417),(526,745559),(534,468396903785209861),(540,1842008535035191302),(542,8523726935),(545,468414496642506788),(552,16980148387),(557,4058752127208774099017),(558,468430992672546863),(564,463918595274473513),(570,101166210342935),(573,544994385696727110),(574,1013416031379800221),(576,572024229798355023),(578,200118431744044),(587,1648386740299874350),(589,69825901289545),(594,40134120751121),(597,554003234286264358),(606,68726724984891),(611,16980279416),(618,46733808074805),(619,562979093835259945),(620,3837283095438514462741),(624,29139004432392),(627,1751936540138848260),(629,1787965337157812228),(631,1751958533056086060),(632,1823994134176776196),(633,1842008532686258180),(635,32038674249289998237229062),(636,292763115857453076),(637,3252501),(638,4095636594410358423596),(640,8523595835),(643,1044941227764793508),(644,3252519),(645,3350823),(646,1135017065582633065),(648,1783483730447679532),(650,1819512527466643500),(651,1842030525603495980),(652,32038895664264827462058000),(658,69825297096763),(663,3318085),(665,69827377856572),(667,14942340130748496445506),(669,14610298737421724516418),(670,3318097),(671,3318109),(672,80273342496875),(673,262472305868950137102397882384),(674,572024227247915055),(675,900800198816596040),(676,5839003668),(678,954843394345042004),(679,864771401797632064),(680,1134987379439861884),(685,80273342496894),(687,80273342496854),(688,80273342496870),(689,1008886589873487968),(690,657604719426961424),(691,2150098844208105591415719610859524),(693,468430988847120391),(694,2150098844208105591415721020260358),(703,8053776469),(704,207994783005536658841307095046),(707,6510313559),(710,47831507533831),(719,4021867631414518071340),(725,56630687899667),(726,139099160354837),(730,69825095983126),(733,6308945939),(735,1013427027637182621),(737,463918595878494230),(741,47834460495904),(745,88859885128367218314510359),(746,8032148671856153285989410246230045),(749,69825498677335),(756,69827377872990),(763,468418346611146793),(786,68726724976693),(793,270245116848013317),(795,2150190453584585897409895756611588),(797,69825498669118),(800,119989097659022580941733892),(803,80273342496888),(805,572010485097168925),(821,14905541226988472623148),(844,47831507435527),(852,463922444504809545),(853,46732801212438),(854,69827377741886),(858,46733271195701),(860,2072796),(861,1463717712080592900),(862,51682885394454),(864,69827377725500),(867,274854729019115366590001463342),(871,262470492037476332793191841836),(873,4686035998007800537120),(880,118761551634580),(882,127557644656804),(883,414377898989232148),(885,6510272579),(886,53332488675393),(889,53332622811168),(890,262470492258846274375257702404),(893,8523620432),(894,69827377856604),(897,53332153016361),(899,314470321470415540720478142508),(901,32947139699609123953328172),(905,563003285440069692),(906,16980443300),(907,382843355278901268),(909,46732801359908),(910,21103644601263457654040081686669410348),(913,105563586043937),(919,40134926114836),(920,69823350931488),(921,1139516821281816738),(922,572013783632502857),(924,563000534983155732),(929,572025877991931983),(930,139103254085719),(931,1013427027636887700),(933,68723839205405),(934,69827176357953),(936,68725987065885),(937,4058752127208035762198),(938,562996688168656916),(942,2150168177918503742550628840783876),(945,8523358268),(946,463922444504735766),(948,262463237744553761983627837444),(950,109959283810345),(951,2072764),(952,69827377684542),(959,69827377684545),(962,69827377872958),(964,68725651234845),(965,69827176046639),(969,563000535318634528),(971,468430992672219143),(972,46731995906053),(978,8523702366),(979,14905446628856040955950),(980,53332153114677),(983,572025876515348512),(985,108312969494662),(986,40134926139412),(987,68723839295520),(988,468427692459982865),(991,5838708744),(992,69826370846779),(993,53331213230100),(998,138546787393631),(999,122408425186410819356295234),(1001,52231030439944),(1003,959356339216719933),(1004,869298094524858513),(1008,139101106503744),(1010,563017030878896181),(1011,53332622778385),(1020,5838708756),(1024,16979927204),(1027,5704802357),(1030,69825498636355),(1031,5839020054),(1034,66525352976425),(1035,1139540462862344349),(1036,1139540462392541341),(1044,57179504140296),(1046,109959283499049),(1047,53330676531260),(1050,67),(1053,2211045119104011747347490360803356),(1056,8523538514),(1059,5838905373),(1063,563017029805056045),(1067,139102986444973),(1068,8523538497),(1071,5839167517),(1074,9194176532),(1075,120960574890132),(1077,15839592611),(1080,40136536653841),(1083,1044924732271468604),(1084,1824004582758588422),(1086,1139490979067232343),(1087,1139500325721391236),(1088,2072739),(1090,14295834787),(1092,5756041750219114340360),(1094,563003284903239712),(1099,905329639316308104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612074,get4 s2612074 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612074 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1c4029810b01bd 0x5405a809505fa 0x1142438139012e 0x122c0a7802d0726) (w 0x1b9401a82bf0892 0x14c032409588da 0x25415782fd00e2 0xb404b8015110a)) (q (w 0xafc224848b029e 0x19623686e5006a 0x19f402888970c39 0x1ac17e82cb011a) (w 0x122c0a7806502be 0x4e401a8045090e 0xafc1c986e50892 0x25c016801508da))) (q (q (w 0x219a00ac04d10ce 0x2164353404d809a 0xb84024867d0c52 0x8ec38e4051802a) (w 0x163c17184110902 0xf54095859d0b36 0x1bf429983c907b2 0x112402284830972)) (q (w 0x2f415f846d0726 0x1240168835009a 0x31c02882e1002a 0x5623682bf089e) (w 0x168435284110ea1 0x189a022c3ef005b 0x11420280730dda 0x19ec1d98687078a)))) (q (q (q (w 0x1bb433d4045898a 0x441d980150d0e 0x168405e8866809b 0xecc343804d07b2) (w 0x4400a80e1008a 0x189c039802c808b 0x19ec1d98687008a 0x1a8a016c011002a)) (q (w 0x11b415f802d0056 0x176c352402b802a 0x19ec1d98687078a 0x219a016c011002a) (w 0x47c016867b0346 0x5431383b30d0e 0x3a406040118022 0xc741088299053e))) (q (q (w 0x1a8c09c888510ce 0xac00a802d0d72 0x440f382bf028a 0xafc23680188023) (w 0x219a008c0110056 0x1b940168011006a 0x163421c401188da 0x10c11140158436)) (q (w 0x140417784fc8033 0x109424d843d00ea 0xc2fe80bd0bd6 0x15243fc85e50b16) (w 0x17bc19c80970032 0xb61fa83a08057 0x7743a582a50bc9 0x21c03b8031038e))))) (q (q (q (q (w 0xc62c583770106 0x1794094879301c5 0x162c3c485e70bea 0xd412a8206806b) (w 0xd6403d843b078a 0xc61bb85a90062 0x14c0188127072d 0x1efc07f80a10132)) (q (w 0x162c08187f9108e 0x17bc00c802b005a 0x17ac06584a48057 0x17bc1cb856f0006) (w 0xd32015c02b0b16 0xae01583f5024a 0xac2fe877f0bc9 0x17aa015c5ef0032))) (q (q (w 0xac1848003034e 0xac3a685e48057 0x17f42f780190972 0xb61cb85ee8057) (w 0xc612280ff04f9 0x1cc12081670ed1 0xcfc16980310b16 0x109413c8277071e)) (q (w 0x17d43b880cb1082 0xac1d985eb0bce 0xb42fe85ef0032 0xcfc16686c6805b) (w 0x126c21e842504f2 0x133c1978771083a 0x17f425c802d0a66 0x6401583b30bd6)))) (q (q (q (w 0xae2f385f50bde 0x17ac168841d0d8d 0xf2c2f385f50006 0x104425c834b05c6) (w 0xac2f88019037a 0x6442c85e48033 0x17f401585f1066a 0xae09984bc8033)) (q (w 0x18ea00cc0190bdd 0x1c2c27787cf050a 0x12141ad85530aaa 0x1064280402d8992) (w 0x179c2fa810c8063 0x89c11f40358bfa 0x107c213830e808b 0x1e2c0d884aa809b))) (q (q (w 0x17e402b85ee80a3 0x23a032c0190bda 0x1942f885e70bea 0x1962f580190bda) (w 0x19401a80030bc9 0x17b402b85f88007 0x17bc00185f10032 0x6604b81e08007)) (q (w 0x114201ac46b00b5 0xd1202dc00d0592 0x1960ef84910842 0x19fa035c20d0005) (w 0xa038c671019e 0xfec08040778292 0x7c4398861c80f7 0x1ae2041c2250cfe)))))) (q (q (q (q (q (w 0x7c430e808300f6 0x5ec001407b8ede 0x21e008866c8107 0xa046c46700f1) (w 0x6cc2b3409582ee 0xa2c01e8287038a 0x28c11a80df01b2 0x1ed4050826c816b)) (q (w 0x158416884148143 0xac423786470006 0x105416885cc8177 0xab415880030c8e) (w 0x4dc3d985070abe 0x157c2a380bb055a 0x21da060c2ad110a 0x21f42a887d70176))) (q (q (w 0xab444285470b62 0xab42f080c10abe 0x153402b85d88177 0x2ee156855f0176) (w 0x104c20e801f0eb9 0x153a060c1090196 0xc29987d70a0e 0x1c542a8813708d6)) (q (w 0x120c44285470f66 0x176423182ad10d6 0x120c22540c7855a 0x31c2a683d10dfa) (w 0x1c542a880bb0ac6 0xab42f087b308c6 0xe741128018818f 0xf4418b83d10e26)))) (q (q (q (w 0x47c40b854e8033 0x16b40d287b50036 0x16c2a380030666 0x177409a8801090e) (w 0xab405d85630f66 0xac42a680190a9a 0x6605d85630f66 0x29c11581c309e5)) (q (w 0xc3c29d81e10136 0x14cc1ea83c9044a 0x25c25c84810dfa 0x151c2b084830bc2) (w 0x158c0638019110a 0xa8c15887b30176 0x157a02dc2ad0a82 0x11bc067c00308d2))) (q (q (w 0xac42b0805b10d6 0xab400c88850a8e 0x11bc2fb800280b7 0x120c016886b0652) (w 0x904117855b0dfa 0x151c15185410e72 0x31c1568019110a 0xb605d85630562)) (q (w 0x3862fb842f0f69 0x14c06f842f05e9 0xc23781e902ea 0x4dc3d9802d01c2) (w 0x22142a387b90aca 0xac406382ad0032 0x2192016c0bb0ac6 0x7a42d88175023e))))) (q (q (q (q (w 0x84c00181e308de 0x38609b83d901c2 0x16c424187d709a1 0x4dc23781230896) (w 0x158401680e1019e 0x1ecc15887b90aca 0x644428547018e 0x16c05d8563055a)) (q (w 0x6444085dc8033 0x21fc2a84019855a 0x157c0818550805b 0x2ee239800280b7) (w 0x6ba063c0430801 0x5c01640cf8086 0x3860218214805b 0x55a074c6d30085))) (q (q (w 0x4840ec40eb870a 0x40623b859e81ff 0x1c2a085c4790d8d 0x6d4028410f88ee) (w 0x45e25c854480a3 0x8a032c2d700c9 0x50c00140238152 0x4760f380028153)) (q (w 0xa090c46f0005 0x7a400141238422 0x4a60eb8002824b 0xa095c1eb0005) (w 0x574001412d82b6 0x4ce0af80028263 0x292001c1730005 0x11e417440a5823e)))) (q (q (q (w 0xc6418f82c2826b 0x1544016831300b6 0x16e1e4840c805b 0x137a09bc077089d) (w 0x151a0a1c49308ba 0x4da0a2c46b0022 0xfd41cf41378242 0x211c2af41498032)) (q (w 0x157a0a4c1490036 0x484253414b8a92 0x4741c280eb00fa 0x41402980670aca) (w 0x153c06580d901b6 0xecc2a3855f0296 0x641d240eb8292 0x156a075c0eb012e))) (q (q (w 0xfd400d82430d82 0x6e01680eb078a 0x6c2b185870abd 0x304084825a81d7) (w 0xa8c07583d50072 0x158c2af802d0a82 0x1ea42b1401b8036 0x6c2a6855f00ae)) (q (w 0x119c2b0401b8c8e 0x1e400d8019026e 0x372016c55f0c8e 0xf942c687b50b02) (w 0x2222060c067020e 0xc94060854f00e6 0x1584168846905e6 0x442a380670546))))))) (q (q (q (q (q (q (w 0x4dc016854d028a 0x191c2af80190036 0x6e008865e8033 0x29c06d802103f1) (w 0xb625a830c8043 0xe6c060c32b056d 0x8d431980b481d7 0x13c205ac1110146)) (q (w 0x128a088c8790716 0xcf433d41378242 0x3c30c41458cba 0x22402380848293) (w 0xe34036875c808f 0x52e08186508113 0x150a0a6c0110cc9 0x1dc0ee414f864a))) (q (q (w 0x56e117823e82af 0x20a0aec5ab0455 0x2a4041415f8242 0x12e098804b0322) (w 0x186a054c0110a19 0x12c001413183e2 0x1aa425a80888097 0x194c04786628113)) (q (w 0x6e427b408f8c6a 0xc6c211813482c7 0x41c19f841d0ea6 0x16ac16884650196) (w 0xd60aa803482df 0x5561cd83cf056d 0x5c6267819d0995 0x17c27887a70acd)))) (q (q (q (w 0x36406f80c9018a 0x4c00c417387d2 0x168a006c017001a 0x8ac17840138566) (w 0x5fc0878624802f 0x28611e80a082eb 0x37404d80c90159 0x1ad2056c10901be)) (q (w 0x4b439941778a4a 0x1c1c1d686ce82f7 0x40626b810082ff 0x24a09bc487026d) (w 0xae2049c2cf05aa 0x48c07f41858052 0x48c23e40ff801a 0x5ec14c418b801a))) (q (q (w 0x5ee00681230416 0x9520c7c51902d5 0x341014191801a 0x676006831c8337) (w 0xa420cfc00d08f9 0x340d041a3801a 0x36006804a8343 0x11c042807d06d1)) (q (w 0xa7c0ce81ab035a 0x11e1c281270fb2 0x12e0a9805102d5 0x1f633d828105cd) (w 0x1a42042c85f0cf5 0x51633d8413028a 0x19ec08485cb010d 0x126c32e4145828a))))) (q (q (q (q (w 0x69634886a50cf6 0x2160d28085010d 0x16842df857f0cd9 0x514343867b010a) (w 0x1752042c1a50c4e 0x13320a2c0df0456 0x69e25c86c11076 0x21a03ec07d0109)) (q (w 0x1f60d2807d0156 0x117a042c1170ad9 0x3141c040878372 0x44c159864b01be) (w 0x60434941138146 0x6960f8861c8303 0x19ba0d4c8070c61 0xb5404041318262))) (q (q (w 0x19f20d6c4f10357 0x190417841a5834a 0x20a20d7c6f50a76 0x1aec04041b187ee) (w 0x6d60ea81f68367 0x36a069c0d30365 0x7042aa40f181e2 0x5e63128179065e)) (q (w 0x5ca078c0f101bd 0x6dc3c2417380a2 0x4bc03a87070d9e 0xb4423280650e6a) (w 0x6ba0d9c07d02b6 0x6cc29d80a702ba 0x11940328735025e 0x19603e85ab05a2)))) (q (q (q (w 0x168c023806f0b05 0x11e08e818b0246 0x42a097c1670685 0x1ab41e481df0376) (w 0xa5c37d834b0bd2 0x42e31e84b90832 0x18720aec1810d02 0x59e03e806380c6)) (q (w 0x5760c083e102ba 0x4be0658425025d 0x62e23c83cb0d05 0x57442082a9025d) (w 0x5764068638825f 0x372097c12f0d29 0xcd42098109022a 0xf0435c41158196))) (q (q (w 0x121c25084a9069e 0x6740bd41af8242 0x30e08480d90186 0x47406180a3035d) (w 0x30e14b83c510ae 0x168c06280a30289 0x192420c81090026 0x1bec061836b01fe)) (q (w 0x4e1708677011e 0x1bcc12d86770225 0x4da061c1090832 0xc9c25f84dd091e) (w 0x18542b981250186 0x23c1c980130c52 0x1bec12d87e706ba 0xb840848419052e)))))) (q (q (q (q (q (w 0x19fc0b386730cee 0x16c446817e8027 0x12e424081090832 0x1d40ad8677011f) (w 0x13da061c013025e 0x14155845f0286 0x56c03a80c3054e 0x19dc25c807d08ca)) (q (w 0x1362061c12f0026 0x3161b2888d06be 0x3fe0a883c902e9 0x24c29d86f5002d) (w 0x2ac240884f0792 0x12e4062809b014e 0x3fc047807d08ca 0x12e406284810cee))) (q (q (w 0x30c31a807d08ca 0x1e12009c12f0026 0x19ca00bc49304f2 0x4e33f81670026) (w 0x1194083817304b9 0x4bc009867700fa 0x8ac0d5408f8c6a 0x24e288852f09e2)) (q (w 0x1452061c52f0359 0xa22049c4650126 0x1194049805104f2 0x41c3b1822700fa) (w 0x26c05380ab0cee 0x144119876280a3 0x18d40978013011e 0x1d1434440138cfe)))) (q (q (q (w 0x40c023862880a3 0x202023c0510262 0x140c273852f00b2 0x1040b1405989fe) (w 0x12d422d845f0b86 0x119409f81f90966 0x10603e82d108f6 0x1f42328079008d)) (q (w 0x116c0b1845e808f 0x7ec0fc82410966 0x402f82f10052 0x56c168847b08ca) (w 0xec0da402980fa 0x164020803b8482 0x1e4168815b0052 0xa603e85ab08ca))) (q (q (w 0xa4172816f008d 0x4d2014c49b00fa 0x12c41c68347010e 0x11943b285c30ea6) (w 0x10603e85ab05a2 0x126c01480a701a6 0x1f4232807905a2 0x157403a84968053)) (q (w 0x56c0dc850b09ee 0x6c422d845f0ba6 0x1415580c7101e 0xb4423d80290616) (w 0x1f409784650026 0x4e0a38188800b 0xa609d81470885 0x11e0c480f30a49))))) (q (q (q (q (w 0x15b406d87b50e5e 0x19c025802905aa 0x1194170882d0cee 0x1663da810700fa) (w 0x15b40fb84b30f2d 0x73c088818480bf 0x1464297818d006a 0x1bc116823901ce)) (q (w 0x36c014805f0f6a 0x1194170882d00ce 0x1f420a8307064a 0x12c02f87b5008e) (w 0x19c06d80290cee 0x16423282e1105a 0x9c404f404780fa 0x73c275808106de))) (q (q (w 0x14bc29e853f006a 0x1143d382830a22 0xc9402380b510e2 0x1ed402c8307082a) (w 0x19dc025805f0f86 0x20b403380db0052 0x3c403e846505c2 0x14097867f00ce)) (q (w 0x12c01880928053 0xb84416867700ce 0x63a01ac07d08ca 0xe4425b40458c6e) (w 0x5ac22c845709ba 0xea4003851b03a6 0x13040f680ab05aa 0x26c0258677008a)))) (q (q (q (w 0xb844168067014e 0xd2022c07d08ca 0xd604d80a70156 0x14043e083910641) (w 0x7b416a800704ee 0x10e402640078982 0x105419280c90a02 0x3740498007060e)) (q (w 0x12c04d80a70156 0xb84416867700ce 0x1452003c07d08ca 0x1f441684650186) (w 0x29c055806705c2 0x53c20a40478136 0x11420f8427060e 0xd400381050a02))) (q (q (w 0xb844168677008e 0x1f423280670096 0x137407a87d2800f 0x12bc040845909be) (w 0x65421c81f50a62 0x4ec221856b02d2 0x20b405380ab000e 0x1f4232806705c2)) (q (w 0xd61138762800f 0x11c09d81cb0885 0x12c33b8007006a 0x19fc033807d08ca) (w 0x1e002812f0052 0x46c098828d01c1 0x5402884e101fa 0x104418780650a86)))))))) (q (q (q (q (q (q (q (w 0xd7403c80670e6a 0x11a41928089080e 0xc1c1d782e1105a 0x1f4168847b08ca) (w 0x540658040802b 0x1c170807d105a 0x14da002c12f000a 0xf5c32587cf05da)) (q (w 0xf406f40078232 0x694339401581b2 0xd6019861c8053 0x19ca019c0330c35) (w 0x3c314404180f6 0x11e0488154808b 0x13e4026c10705d5 0xd403e4051817e))) (q (q (w 0x40c0194035800a 0x1f400280350086 0xd606786768067 0x432021c1a90219) (w 0xcc02181030c6a 0x40c33f4033806a 0xce019804380e2 0x2ac01681990e35)) (q (w 0x44404880ea80b3 0x13fc28184e70a5e 0x4c202cc0ab00b2 0x13c01480570206) (w 0x5b40f680128053 0x4f403680af0096 0x1f4055846700ba 0x135429780c08027)))) (q (q (q (w 0x2ac0c485150dce 0x15ac016871a80bb 0xb603e80ab08ce 0x162014c02900f9) (w 0x36406f8023007a 0x166083803d8156 0x1ea02fc14b0ca5 0xcc014804f10b2)) (q (w 0x1400d40298086 0xf200dc0290cde 0x192400d80050212 0x12ac26e40338052) (w 0x17201ec49302a6 0x5dc01e802d0276 0x119c01f80130f9a 0x13c2009c07d0d36))) (q (q (w 0x542978111008e 0x47c3558799019a 0x6c05580330026 0x1a6c3248181000a) (w 0x211c33e40138052 0x542df85a2802b 0x2164344865f0c52 0x4c002866f0cfa)) (q (w 0x11434440158052 0x6e324805900fa 0x6c028804500f9 0x4c34480150156) (w 0xa434d8649000a 0x42c009c0290d4e 0x6e0c58038802b 0xe200ac0150d29))))) (q (q (q (q (w 0x10e2014c2810282 0xc3c1b6807500aa 0x16c1ea817f015a 0xa5c20c86fb0062) (w 0x19dc316802d8212 0x5400884b90902 0xb2018c0050026 0x12e424080310352)) (q (w 0x1400980150cee 0x10ac00d402d8cfe 0x8635e80208037 0x1fc294827b01f5) (w 0x16ec21a80690752 0x37400f80d905b2 0x1bac20981870306 0xe40658109066a))) (q (q (w 0x4c00a802d0036 0x140168029000a 0x4433840158026 0x7e007861a8037) (w 0x52432a40298022 0xa602b8028805b 0x14340800f0c41 0x1952018c01500fa)) (q (w 0xf6c15b4033829a 0x20c09c802f0e2e 0x3c405580530046 0xec0ad85170a62) (w 0x47409180330156 0x195430f80170176 0x8e0a4807c802f 0xc400b800f0c39)))) (q (q (q (w 0x54009807d000a 0x18ac0078672802f 0x5403e8005002e 0xb641a840178cee) (w 0x14540de855d09e2 0xcfc01081610a2e 0xe3c13b82790f4a 0x1dc421284b50552)) (q (w 0x8606584b91082 0x1f434580290059 0x4c00280170042 0x203c0714017802a) (w 0x41c3db80cb0326 0x29c1408141046e 0x4c00b85490136 0x16943a386708043))) (q (q (w 0xf8400940298ca6 0x14014802f802e 0x28c05580970042 0x5601080150ce6) (w 0xec0578221050d 0x19c4083823701b2 0x18d432980298022 0x8400a802f0cee)) (q (w 0x560098005002e 0x4c00883e10045 0xdc30e4017800a 0x5c009807d07c2) (w 0xdb403080ac802f 0x1bec1ea83c903be 0x19cc010c2970832 0x1400881a90cee)))))) (q (q (q (q (q (w 0x8e0098017002a 0x18b4017c0210ca9 0x1400b80230cb2 0x21200bc0150026) (w 0x8e34c803b046e 0x12d42da8743034d 0x5e4066810101a2 0x2d419780230382)) (q (w 0x8dc36087e5022e 0x6a421584b9003e 0x4403e80570cd2 0x7c42c802c803f) (w 0x5400980050856 0x53200fc07d002e 0x62c4208021070e 0x62c0ae802f02ba))) (q (q (w 0x4c0028017003e 0x19dc0144017802a 0x3c315401f8c6a 0x7e03e8653003e) (w 0x4c00f80ab0035 0x7e00280170ca6 0x194c00880ed0ce1 0x4c002801f0ce6)) (q (w 0x6a00ac017002a 0x14330807d00ae 0x1a2a00dc017002a 0x195200fc6710f52) (w 0x1400886590072 0x5400d801f0026 0x7f440c4005802e 0x19240864013800a)))) (q (q (q (w 0x11d200ac6a70d36 0x27414380d90266 0x1ac0ab8225012e 0x5e00281070256) (w 0xb4406e802701a5 0x6e03384690f6a 0x32c06c80970dc1 0x5c00d865f0766)) (q (w 0x19f408381810152 0x19241c980150d12 0x5400e8628802b 0x11d406c4015800a) (w 0x25c083812d050e 0x55c3f082250336 0x1dc102812b00d6 0x5e00280150726))) (q (q (w 0xc14114866b105d 0x9cc170882d000e 0x4c2cb4007823e 0x1f82003c103000e) (w 0xd400b8007056a 0x541c9805f090e 0x40c33f80050022 0x540818041002a)) (q (w 0x4a40068646800f 0x7cc0cd81ef016e 0x4ac03581570242 0x1c351800500ee) (w 0x104405285d4801b 0x1a9408f86450d2e 0x197424380130b42 0x189c351867b0022))))) (q (q (q (q (w 0x1a1a006c00d000e 0x1c351800d0806 0x4e00282b4801b 0x1e00386a3001a) (w 0x3600280b703b9 0x43c194835f0bed 0x11ac25c86fd02e2 0x1405e8746802b)) (q (w 0x5942058014802f 0x14235806701aa 0x2540d082fa802b 0x14099812b0006) (w 0x3400c8121003b 0x1dc035812b03e6 0x44329400d800a 0x56422c80f6803f))) (q (q (w 0x9c012842d082a 0x13ec28480b10002 0x1ebc06e85110116 0x41c3da839504e6) (w 0x600280670cee 0x39400383930c3a 0x1400f800d00e6 0x42d240218cfe)) (q (w 0x20b433b81070142 0x5433f400185c2 0x56170882d07b2 0x14043c482310055) (w 0x2640e6851109e6 0x93c2bd83c30192 0x3f409387b501ba 0x12c25c80d50346)))) (q (q (q (w 0x19d433f86730c3a 0x20b40338007002a 0x42cb800505c2 0xe4c33b8021003e) (w 0x1982000c00d000e 0x56000801110b2 0x188c00b80390c3d 0x403980150c32)) (q (w 0x5f200ac005000e 0x1d2c0e485490f6e 0x4431685930cb2 0x41c00383950b1a) (w 0x12430c4007801a 0x5400380050022 0x408a80078002 0xfd415883a4802b))) (q (q (w 0x2f4310861f08d2 0x68a00bc00500e6 0x166c2c7801b01fa 0xe4c3df8005102a) (w 0xd9c00a801700ce 0x60068001000e 0x3400080110ed9 0x32003c67b0003)) (q (w 0x4432e800706ce 0x1efc2d040158002 0x1c00a862700e6 0x4432e800d00ce) (w 0xa92000c0050002 0x140c84007800a 0x4600280b8801b 0x2ca00ac0050091))))))) (q (q (q (q (w 0x1403b4017800a 0x7e002812a8037 0x55a010c00500d5 0x1edc0264005800a) (w 0x12e413a8107032e 0x9626380d68047 0x94005829b0ea9 0x57a005c67b070e)) (q (w 0xa2c0e380df00a6 0x25c01082250036 0x9e083801f000a 0x62014c1e50d0d) (w 0x7c0028011002e 0x340968002800b 0x186c0908003823a 0x8400f801b0002))) (q (q (w 0x7c001400d804e 0x1c8c074862a8007 0x187400e8005001a 0x8409080030c3e) (w 0x3e2002c0270036 0x6c00081210006 0xe00280270042 0xc34a808d0d49)) (q (w 0x19ca002c0010ce2 0x216431a807b021a 0x3600080d7006a 0x4600186770045) (w 0x4200bc8590cc5 0x1dfc00080170c6a 0x1433f400d801a 0x198a006c00d000b)))) (q (q (q (w 0x4c06b40118002 0x4e00680010c3a 0x4c31a80ef0ce5 0x18a008c0110cee) (w 0x46008867b001a 0x186c33287030029 0x4e001800d0002 0x119c23580150c41)) (q (w 0x34001801300f2 0x19b401480248007 0xe00880010006 0x10940658765001d) (w 0x2a004c0010012 0x1c004866d033e 0x4008800301f2 0x5001a))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h64 h76 h91 h114 h120 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2612074 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1337 u89 89) u122 122),Z2374,Z4038⟩,⟨Z400,Z1606,(R u101 (R u85 Z2742 85) 101),(R Z4134 u115 115)⟩,⟨(R u15 Z780 15),Z1869,Z3493,(R u15 Z780 15)⟩,⟨(R u21 Z1048 21),Z2055,Z3913,(R u21 Z1048 21)⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1475 85),Z2399,(R Z4072 u115 115)⟩,⟨(R u12 Z470 12),(R Z1658 u128 128),(R (R u120 Z2907 120) u128 128),(R Z4161 u127 127)⟩,⟨Z817,(R u101 Z1901 101),Z3560,Z817⟩,⟨(R u85 Z1104 85),(R (R Z2166 u105 105) u122 122),(R Z3958 u124 124),(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1518,(R Z2486 u128 128),Z4092⟩,⟨(R Z506 u76 76),Z1753,(R u57 Z3118 57),(R Z506 u76 76)⟩,⟨(R Z908 u50 50),(R u37 Z1969 37),Z3670,(R Z908 u50 50)⟩,⟨(R u85 Z1159 85),(R Z2299 u173 173),Z3996,(R u85 Z1159 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1542,(R (R Z2619 u59 59) u179 179),(R Z4113 u127 127)⟩,⟨Z654,Z1818,(R (R (R Z3234 u59 59) u64 64) u191 191),Z654⟩,⟨(R u91 Z979 91),Z2018,Z3866,(R u91 Z979 91)⟩,⟨Z1222,Z2351,(R Z4016 u127 127),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u123 (R u91 Z1387 91) 123),Z2383,(R Z4043 u115 115)⟩,⟨Z405,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 (R u114 Z2791 114) 120),Z4139⟩,⟨(R u15 (R u12 Z784 12) 15),(R u37 Z1876 37),Z3501,(R u15 (R u12 Z784 12) 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2070 57),Z3942,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1503,(R (R (R Z2434 u79 79) u107 107) u127 127),Z4077⟩,⟨(R u12 Z474 12),(R u37 (R u1 Z1677 1) 37),(R (R u120 Z2911 120) u128 128),(R u12 Z474 12)⟩,⟨(R (R Z825 u76 76) u79 79),(R u37 Z1908 37),Z3608,(R (R Z825 u76 76) u79 79)⟩,⟨(R u85 Z1109 85),Z2188,Z3982,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1524,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z4099⟩,⟨(R u15 (R u12 Z517 12) 15),Z1760,Z3178,(R u15 (R u12 Z517 12) 15)⟩,⟨(R u114 Z924 114),(R u37 Z1974 37),Z3742,(R u114 Z924 114)⟩,⟨Z1187,Z2332,Z4000,Z1187⟩⟩,⟨⟨Z164,Z1546,Z2657,Z4118⟩,⟨Z709,Z1825,Z3319,Z709⟩,⟨(R (R Z1013 u28 28) u148 148),Z2026,Z3896,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1227 120),Z2358,Z4021,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1425 91),Z2388,Z4048⟩,⟨(R u1 Z421 1),Z1640,Z2823,(R (R Z4151 u115 115) u124 124)⟩,⟨(R u12 Z789 12),(R u101 Z1889 101),Z3521,(R u12 Z789 12)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2086,Z3948,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1510,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4081⟩,⟨Z484,Z1712,(R u57 Z2926 57),Z484⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),Z3641,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1130 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3988,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1532,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z4103⟩,⟨(R u12 Z566 12),Z1773,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u12 Z566 12)⟩,⟨Z936,(R u101 Z1988 101),Z3769,Z936⟩,⟨(R Z1205 u56 56),Z2341,Z4006,(R Z1205 u56 56)⟩⟩,⟨⟨Z186,(R u15 Z1561 15),(R u114 Z2689 114),(R Z4123 u127 127)⟩,⟨(R u15 Z730 15),(R (R Z1842 u44 44) u164 164),Z3325,(R u15 Z730 15)⟩,⟨Z1036,Z2042,Z3901,Z1036⟩,⟨(R Z1256 u27 27),Z2366,Z4025,(R Z1256 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1449 21),(R u15 Z2392 15),Z4067⟩,⟨(R u12 Z460 12),(R Z1654 u128 128),(R u120 Z2842 120),(R Z4157 u124 124)⟩,⟨Z793,(R u101 Z1894 101),Z3545,Z793⟩,⟨(R u21 Z1081 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3952,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1514,(R Z2482 u128 128),Z4085⟩,⟨Z502,(R Z1737 u50 50),(R u57 Z3106 57),Z502⟩,⟨Z883,Z1958,Z3663,Z883⟩,⟨(R u21 Z1142 21),(R (R (R Z2274 u76 76) u107 107) u124 124),Z3992,(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z150 12),Z1538,Z2613,Z4108⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1785,(R (R Z3209 u122 122) u125 125),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R Z962 u27 27),(R u101 Z1999 101),Z3821,(R Z962 u27 27)⟩,⟨Z1216,Z2345,(R Z4012 u124 124),Z1216⟩⟩,⟨⟨(R Z323 u5 5),(R u15 Z1573 15),(R u37 (R u21 Z2716 21) 37),(R Z4128 u107 107)⟩,⟨(R (R u15 Z745 15) u143 143),Z1865,Z3385,(R (R u15 Z745 15) u143 143)⟩,⟨Z1040,Z2048,Z3907,Z1040⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2370,(R Z4031 u124 124),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1338 u89 89) u122 122),Z2376,Z4039⟩,⟨Z401,Z1620,Z2753,Z4135⟩,⟨(R u15 Z781 15),Z1870,Z3495,(R u15 Z781 15)⟩,⟨(R u21 Z1052 21),(R u120 Z2056 120),Z3916,(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1496 u89 89) u125 125),(R u15 Z2400 15),Z4073⟩,⟨(R u12 Z471 12),Z1659,(R u120 Z2908 120),(R Z4165 u124 124)⟩,⟨Z818,(R u101 (R Z1904 u69 69) 101),Z3598,Z818⟩,⟨(R u85 Z1105 85),(R (R Z2167 u105 105) u122 122),Z3959,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1519,(R Z2487 u128 128),Z4093⟩,⟨Z512,(R u114 Z1754 114),Z3129,Z512⟩,⟨Z920,(R u37 Z1970 37),Z3689,Z920⟩,⟨(R u85 Z1171 85),(R u101 Z2311 101),(R Z3997 u107 107),(R u85 Z1171 85)⟩⟩,⟨⟨(R u12 Z159 12),Z1543,Z2647,(R Z4114 u107 107)⟩,⟨(R (R Z670 u69 69) u79 79),Z1821,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z670 u69 69) u79 79)⟩,⟨(R Z985 u115 115),Z2020,Z3868,(R Z985 u115 115)⟩,⟨(R u120 Z1223 120),Z2353,Z4017,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 (R Z1388 u89 89) 91),Z2385,Z4044⟩,⟨(R u1 Z408 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 (R u114 Z2792 114) 120),(R Z4140 u127 127)⟩,⟨(R u15 Z786 15),(R u37 Z1878 37),Z3506,(R u15 Z786 15)⟩,⟨(R u85 Z1060 85),(R u57 Z2074 57),Z3943,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z63 65),Z1504,Z2435,(R Z4078 u127 127)⟩,⟨(R u12 Z475 12),(R u37 (R u1 Z1678 1) 37),(R u57 Z2923 57),(R u12 Z475 12)⟩,⟨Z830,(R u37 Z1910 37),Z3613,Z830⟩,⟨(R u85 Z1110 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3983,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1527,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z4100⟩,⟨(R u15 (R u12 Z519 12) 15),Z1765,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u114 Z925 114),(R Z1983 u167 167),Z3746,(R u114 Z925 114)⟩,⟨Z1193,Z2333,(R Z4003 u115 115),Z1193⟩⟩,⟨⟨Z177,Z1553,Z2667,Z4119⟩,⟨Z718,Z1828,Z3321,Z718⟩,⟨(R (R Z1014 u28 28) u148 148),Z2029,Z3898,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1228 120),Z2359,Z4022,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1431,(R u15 Z2389 15),(R Z4049 u127 127)⟩,⟨(R u65 Z434 65),Z1643,Z2824,(R Z4152 u115 115)⟩,⟨(R u12 Z790 12),(R u101 Z1890 101),Z3522,(R u12 Z790 12)⟩,⟨(R u21 Z1077 21),Z2117,Z3949,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1511,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4082⟩,⟨Z491,Z1723,(R u57 Z2927 57),Z491⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1936 101),Z3645,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1131 21),Z2260,Z3989,(R u21 Z1131 21)⟩⟩,⟨⟨Z141,Z1533,Z2600,(R Z4104 u107 107)⟩,⟨(R u12 Z567 12),Z1774,(R (R (R Z3205 u122 122) u125 125) u128 128),(R u12 Z567 12)⟩,⟨Z943,(R u101 Z1995 101),Z3810,Z943⟩,⟨(R Z1206 u56 56),Z2342,Z4007,(R Z1206 u56 56)⟩⟩,⟨⟨(R Z188 u76 76),Z1562,(R u120 Z2692 120),(R Z4124 u107 107)⟩,⟨(R u15 Z731 15),(R (R Z1843 u44 44) u164 164),Z3327,(R u15 Z731 15)⟩,⟨Z1037,(R u120 Z2043 120),Z3903,Z1037⟩,⟨Z1288,Z2367,(R Z4027 u115 115),Z1288⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1452 21),Z2394,Z4068⟩,⟨(R u12 Z462 12),(R Z1655 u128 128),(R (R Z2858 u115 115) u127 127),Z4158⟩,⟨(R u12 Z794 12),(R u101 Z1895 101),Z3546,(R u12 Z794 12)⟩,⟨(R u21 Z1083 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3954 u115 115),(R u21 Z1083 21)⟩⟩,⟨⟨Z88,Z1515,Z2483,Z4086⟩,⟨Z503,(R u114 Z1750 114),(R u57 Z3111 57),Z503⟩,⟨Z894,(R u37 Z1959 37),Z3665,Z894⟩,⟨(R u21 Z1144 21),Z2276,Z3993,(R u21 Z1144 21)⟩⟩,⟨⟨Z151,Z1539,(R (R Z2615 u59 59) u179 179),Z4109⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1788,(R (R Z3210 u122 122) u128 128),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z967 91),(R u101 Z2000 101),Z3823,(R u91 Z967 91)⟩,⟨(R u120 Z1217 120),Z2346,Z4013,(R u120 Z1217 120)⟩⟩,⟨⟨Z336,(R Z1575 u27 27),(R u37 (R u21 Z2719 21) 37),(R (R Z4130 u107 107) u124 124)⟩,⟨(R (R u15 Z749 15) u143 143),Z1866,Z3415,(R (R u15 Z749 15) u143 143)⟩,⟨Z1041,(R u120 Z2049 120),(R Z3908 u107 107),Z1041⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2371,Z4032,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1339 u89 89) u122 122),Z2379,(R Z4040 u107 107)⟩,⟨Z403,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2776 u50 50) u56 56),Z4136⟩,⟨(R u15 (R u12 Z782 12) 15),(R u37 Z1873 37),Z3496,(R u15 (R u12 Z782 12) 15)⟩,⟨(R u21 Z1053 21),(R u120 Z2057 120),(R Z3917 u127 127),(R u21 Z1053 21)⟩⟩,⟨⟨(R u1 Z43 1),Z1500,(R u15 Z2401 15),Z4074⟩,⟨(R u12 Z472 12),(R u37 (R u1 Z1666 1) 37),(R (R u120 Z2909 120) u128 128),(R (R Z4166 u124 124) u127 127)⟩,⟨Z819,(R u37 Z1906 37),Z3602,Z819⟩,⟨(R u85 Z1107 85),(R (R Z2168 u105 105) u122 122),(R Z3960 u127 127),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1520,(R Z2511 u50 50),(R Z4097 u124 124)⟩,⟨(R u15 (R u12 Z513 12) 15),(R u114 Z1755 114),Z3158,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u114 Z922 114),(R u37 Z1971 37),Z3694,(R u114 Z922 114)⟩,⟨Z1180,Z2329,(R Z3998 u107 107),Z1180⟩⟩,⟨⟨Z160,Z1544,Z2655,Z4115⟩,⟨Z671,Z1822,Z3317,Z671⟩,⟨Z989,Z2022,Z3871,Z989⟩,⟨Z1225,Z2354,Z4019,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1421 91),(R u15 Z2386 15),Z4045⟩,⟨(R u1 Z414 1),Z1634,(R u120 Z2794 120),(R Z4148 u115 115)⟩,⟨(R u15 Z787 15),(R u37 Z1879 37),Z3517,(R u15 Z787 15)⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),Z3944,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1506,Z2439,Z4079⟩,⟨Z478,(R u101 (R u65 Z1692 65) 101),(R u57 Z2924 57),Z478⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),Z3632,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1111 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3984,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1529,(R u114 (R Z2590 u113 113) 114),(R Z4101 u127 127)⟩,⟨(R u12 Z521 12),Z1770,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u12 Z521 12)⟩,⟨(R u114 Z929 114),(R u101 Z1986 101),Z3747,(R u114 Z929 114)⟩,⟨Z1194,Z2335,(R Z4004 u115 115),Z1194⟩⟩,⟨⟨Z180,(R u15 Z1556 15),(R u120 (R u114 Z2685 114) 120),(R Z4121 u124 124)⟩,⟨Z723,Z1834,Z3322,Z723⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z2034 u56 56),Z3899,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u57 Z1242 57),Z2361,Z4023,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1446 u76 76) u124 124),Z2390,Z4065⟩,⟨(R u65 Z443 65),Z1649,(R Z2829 u56 56),(R (R Z4153 u115 115) u127 127)⟩,⟨Z791,(R u101 Z1891 101),Z3524,Z791⟩,⟨(R u21 Z1078 21),Z2135,Z3950,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1512,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4083 u107 107)⟩,⟨Z492,Z1727,(R u57 Z2928 57),Z492⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1938 101),Z3651,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1133 21),(R (R (R Z2272 u76 76) u107 107) u124 124),Z3990,(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z146 12),Z1536,Z2606,Z4105⟩,⟨(R u12 Z570 12),Z1775,(R (R (R Z3206 u122 122) u125 125) u128 128),(R u12 Z570 12)⟩,⟨Z946,(R u101 Z1996 101),Z3816,Z946⟩,⟨Z1213,Z2343,Z4008,Z1213⟩⟩,⟨⟨(R Z296 u69 69),(R u15 Z1563 15),Z2700,(R (R Z4126 u107 107) u115 115)⟩,⟨(R u15 Z734 15),(R (R Z1844 u44 44) u164 164),Z3328,(R u15 Z734 15)⟩,⟨Z1038,(R u120 Z2045 120),Z3905,Z1038⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2368,Z4028,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1455 21),(R u15 Z2395 15),(R Z4069 u107 107)⟩,⟨(R u12 Z463 12),(R Z1656 u128 128),(R u120 Z2901 120),Z4159⟩,⟨(R u12 Z795 12),(R u101 Z1896 101),Z3557,(R u12 Z795 12)⟩,⟨(R u21 Z1085 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3955,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1516,(R Z2484 u128 128),(R Z4089 u115 115)⟩,⟨Z504,Z1751,(R u57 Z3112 57),Z504⟩,⟨Z897,(R u37 Z1960 37),Z3666,Z897⟩,⟨(R u85 Z1156 85),(R u37 Z2278 37),Z3994,(R u85 Z1156 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1540,(R (R Z2616 u59 59) u179 179),(R Z4111 u124 124)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1798,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z968,Z2011,Z3825,Z968⟩,⟨Z1219,Z2347,Z4014,Z1219⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u91 Z1580 91),(R u37 (R u21 Z2720 21) 37),(R Z4131 u107 107)⟩,⟨Z777,Z1867,Z3417,Z777⟩,⟨(R u21 Z1045 21),(R u120 Z2051 120),Z3909,(R u21 Z1045 21)⟩,⟨Z1328,Z2372,(R Z4033 u127 127),Z1328⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u123 (R u91 Z1386 91) 123),Z2382,Z4041⟩,⟨Z404,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 (R u114 Z2790 114) 120),(R Z4138 u124 124)⟩,⟨(R u15 (R u12 Z783 12) 15),(R u37 Z1875 37),Z3500,(R u15 (R u12 Z783 12) 15)⟩,⟨(R u21 Z1057 21),(R u57 Z2067 57),Z3941,(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z44 1),Z1501,(R u15 Z2402 15),(R Z4076 u124 124)⟩,⟨(R u12 Z473 12),(R u37 (R u1 Z1672 1) 37),(R (R u120 Z2910 120) u128 128),(R Z4167 u127 127)⟩,⟨Z823,(R u37 Z1907 37),Z3603,Z823⟩,⟨(R u85 Z1108 85),(R Z2169 u122 122),Z3981,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1521,(R u114 Z2586 114),(R Z4098 u124 124)⟩,⟨(R u12 Z516 12),(R u114 Z1758 114),Z3168,(R u12 Z516 12)⟩,⟨Z923,(R u37 Z1972 37),Z3703,Z923⟩,⟨Z1182,Z2330,Z3999,Z1182⟩⟩,⟨⟨(R u12 Z161 12),Z1545,Z2656,(R Z4117 u115 115)⟩,⟨Z687,Z1824,Z3318,Z687⟩,⟨(R (R Z1011 u28 28) u148 148),Z2024,Z3872,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1226 120),Z2356,Z4020,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1422 91),Z2387,(R Z4047 u124 124)⟩,⟨(R u1 Z420 1),Z1635,Z2806,(R Z4149 u115 115)⟩,⟨(R u12 Z788 12),(R u37 (R Z1888 u5 5) 37),Z3519,(R u12 Z788 12)⟩,⟨(R u85 Z1064 85),(R u57 Z2080 57),Z3946,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1507,Z2450,Z4080⟩,⟨Z479,(R u101 (R u65 Z1698 65) 101),(R u57 Z2925 57),Z479⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),Z3639,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1129,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3987,Z1129⟩⟩,⟨⟨(R u65 Z125 65),Z1530,(R (R u114 (R Z2591 u113 113) 114) u122 122),(R Z4102 u127 127)⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z1771,(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R Z560 u76 76) u79 79) u107 107)⟩,⟨Z930,(R u101 Z1987 101),Z3756,Z930⟩,⟨Z1199,Z2340,Z4005,Z1199⟩⟩,⟨⟨Z183,Z1557,(R u120 (R u114 Z2686 114) 120),Z4122⟩,⟨(R u15 Z727 15),(R (R Z1839 u44 44) u164 164),Z3323,(R u15 Z727 15)⟩,⟨Z1027,(R Z2035 u56 56),Z3900,Z1027⟩,⟨(R u57 Z1245 57),Z2362,(R Z4024 u107 107),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1447,(R u15 Z2391 15),Z4066⟩,⟨Z459,Z1653,(R Z2830 u56 56),(R Z4156 u124 124)⟩,⟨Z792,(R u101 Z1892 101),Z3525,Z792⟩,⟨(R u21 Z1080 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3951 u107 107),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1513,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4084 u107 107)⟩,⟨Z495,(R Z1735 u50 50),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z495⟩,⟨(R u85 (R u65 Z868 65) 85),Z1957,Z3661,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1140 21),(R (R (R Z2273 u76 76) u107 107) u124 124),Z3991,(R u21 Z1140 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1537,Z2610,(R Z4107 u115 115)⟩,⟨(R u12 Z576 12),Z1782,(R (R (R Z3207 u122 122) u125 125) u128 128),(R u12 Z576 12)⟩,⟨(R Z957 u27 27),(R u101 Z1998 101),Z3820,(R Z957 u27 27)⟩,⟨(R u120 Z1215 120),Z2344,(R Z4011 u124 124),(R u120 Z1215 120)⟩⟩,⟨⟨(R Z298 u69 69),(R u15 Z1569 15),(R u37 (R u21 Z2710 21) 37),(R Z4127 u107 107)⟩,⟨(R u15 Z743 15),Z1862,Z3351,(R u15 Z743 15)⟩,⟨Z1039,Z2046,Z3906,Z1039⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2369,Z4029,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1458 21),(R u15 Z2398 15),Z4070⟩,⟨Z469,(R Z1657 u128 128),(R (R u120 Z2906 120) u128 128),(R Z4160 u127 127)⟩,⟨(R u12 Z796 12),(R u101 Z1898 101),Z3559,(R u12 Z796 12)⟩,⟨(R u85 Z1103 85),(R (R Z2164 u105 105) u122 122),Z3956,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1517,(R Z2485 u128 128),(R Z4090 u115 115)⟩,⟨Z505,(R u114 Z1752 114),(R u57 Z3117 57),Z505⟩,⟨(R Z906 u50 50),(R u37 Z1961 37),Z3668,(R Z906 u50 50)⟩,⟨(R u85 Z1157 85),(R u37 Z2287 37),Z3995,(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z156 12),Z1541,(R (R Z2618 u59 59) u179 179),Z4112⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R Z1817 u107 107) u115 115),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z970 91),Z2016,Z3854,(R u91 Z970 91)⟩,⟨(R u120 Z1221 120),Z2348,(R Z4015 u127 127),(R u120 Z1221 120)⟩⟩,⟨⟨Z360,(R u91 Z1584 91),(R u101 (R u85 Z2736 85) 101),(R (R Z4132 u107 107) u127 127)⟩,⟨(R u15 (R u12 Z778 12) 15),Z1868,Z3488,(R u15 (R u12 Z778 12) 15)⟩,⟨(R u21 Z1046 21),(R u120 Z2054 120),Z3912,(R u21 Z1046 21)⟩,⟨(R (R Z1336 u89 89) u122 122),Z2373,Z4035,(R (R Z1336 u89 89) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
