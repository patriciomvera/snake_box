import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2508842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458199326806) (lf 57349) (lf 57349)) (lf 100616656707719) (lf 876635) (lf 140203773452495)) (node (lf 9731907717) (lf 4228243495) (lf 101553901283135817486237712) (lf 3326211)) (node (lf 47832446984199) (lf 3557064724) (lf 1810525) (lf 3277139)) (node (lf 999903581216882830) (lf 4362469408) (lf 59930162274341) (lf 100066832859176))) (node (node (node (lf 2483101701) (lf 15435915366) (lf 2483101701) (lf 2483101701)) (lf 26391030841352) (lf 6241755205) (lf 8892402629997261095088)) (node (lf 112711552966797) (lf 35737416622121) (lf 132505178546321) (lf 3211553)) (node (lf 14429642887) (lf 12953526455) (lf 1826911) (lf 3252619)) (node (lf 15100813457) (lf 42336097181701) (lf 130857454854310) (lf 14362001460))) (node (node (lf 1105927) (lf 483373) (lf 6375989319) (lf 8255283293)) (node (lf 97316510998665) (lf 91880723694654925561987088) (lf 52232641470487) (lf 3244331)) (node (lf 10537361555) (lf 1564735) (lf 140202833862863) (lf 131951059927056)) (node (lf 1351843) (lf 56630687883271) (lf 909419) (lf 15772074038))) (node (node (lf 13356032135) (lf 7315234853) (lf 8781650092566125265038) (lf 140203706269886)) (node (lf 10403094675) (lf 132504104607913) (lf 123709622509769) (lf 3293509)) (node (lf 8117288054694580748428) (lf 140200686117047) (lf 53332622934096) (lf 11275624488)) (node (lf 774711505958748292) (lf 44535120453641) (lf 1957999) (lf 1597540)))) (node (node (node (node (lf 1106053) (lf 139652339056726) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 1794253) (lf 62129856946225)) (node (lf 110512261111941) (lf 7449600047) (lf 114912858284177) (lf 3293449)) (node (lf 12282159251) (lf 34088551858214) (lf 6510321741) (lf 3293535)) (node (lf 53330676293661) (lf 106115691323553) (lf 59380406452260) (lf 117659019165736))) (node (node (node (lf 4630683653) (lf 16107044971) (lf 4630683653) (lf 4630683653)) (lf 97318121824393) (lf 14027432133) (lf 1007715)) (node (lf 113809185431687) (lf 62126769446959) (lf 8855378520966094717072) (lf 3195173)) (node (lf 14563860617) (lf 1531963) (lf 69825498701911) (lf 10939924496)) (node (lf 15100813469) (lf 13758963909) (lf 130857387475110) (lf 876596))) (node (node (lf 2617434119) (lf 1433773) (lf 7449731087) (lf 884828)) (node (lf 7674566190327676371080) (lf 97318524493969) (lf 47834259308566) (lf 3178801)) (node (lf 14698111123) (lf 69823350956087) (lf 14967070935) (lf 10469408796)) (node (lf 55528357437477) (lf 127007486189767) (lf 1958123) (lf 109964048269376))) (node (node (lf 40134925950983) (lf 11879686285) (lf 62128917192783) (lf 141303419248833)) (node (lf 29139004465171) (lf 8855301943827497320616) (lf 1843417) (lf 3293511)) (node (lf 8117414157133615890572) (lf 12819325111) (lf 123710025179345) (lf 12886237248)) (node (lf 30239724216359) (lf 40136872591368) (lf 69826572574799) (lf 16107724912)))) (node (node (node (node (lf 1204359) (lf 15772418144) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 1925327) (lf 62129789829168)) (node (lf 13490266249) (lf 16040468655) (lf 123709085556937) (lf 3277077)) (node (lf 1761431) (lf 279253416822489110) (lf 12839366271999406604316) (lf 3178861)) (node (lf 1319069) (lf 9445602264933595545760) (lf 61029808136231) (lf 11275165736))) (node (node (node (lf 11074084997) (lf 139654083887216) (lf 11074084997) (lf 11074084997)) (lf 128105521225897) (lf 13758931085) (lf 811059)) (node (lf 13892706439) (lf 62125695672361) (lf 5839151123) (lf 3326245)) (node (lf 828750302433935496) (lf 12819325083) (lf 12913153249393756520526) (lf 105562780467216)) (node (lf 12953329809) (lf 1630279) (lf 132506789159081) (lf 105565330604086))) (node (node (lf 10134560903) (lf 1532079) (lf 16040730831) (lf 69827176546398)) (node (lf 1204243) (lf 132503030849681) (lf 122060287959238) (lf 3211583)) (node (lf 51129505521685) (lf 11732417495893935570990) (lf 17114587351) (lf 109961632350236)) (node (lf 29140078338053) (lf 127008023109831) (lf 7584194605) (lf 126456722931776))) (node (node (lf 9740061023700435124228) (lf 15906218149) (lf 44535388905489) (lf 141303352131776)) (node (lf 1220755) (lf 3959857203) (lf 6376104027) (lf 3244363)) (node (lf 14966841505) (lf 140200551833775) (lf 9445746397716005191840) (lf 15033720928)) (node (lf 56627600613383) (lf 114912455598217) (lf 110620845065368920025317422) (lf 13422592072)))) (node (node (node (node (lf 1597587) (lf 876644) (lf 1597587) (lf 1597587)) (lf 26940786663433) (lf 1679437) (lf 141303419314353)) (node (lf 112709673787525) (lf 16040583343) (lf 123709085556881) (lf 3277079)) (node (lf 12282159251) (lf 104465954168982) (lf 15101305037) (lf 3244399)) (node (lf 1319057) (lf 1614019) (lf 60480052314150) (lf 12214255668))) (node (node (lf 11074183301) (lf 8560081976655523119240) (lf 1695823) (lf 1007707)) (node (lf 44533509398541) (lf 35737416572945) (lf 1810629) (lf 3309863)) (node (lf 972878685320429704) (lf 105565801365676) (lf 15101321435) (lf 123154966773776)) (node (lf 303139) (lf 56630687899719) (lf 1080992019110232232) (lf 123157516910646))) (node (node (lf 11208351879) (lf 1053944579064430754) (lf 13893165199) (lf 140754603065566)) (node (lf 1812127763) (lf 106114751766673) (lf 122060220711062) (lf 3178821)) (node (lf 103914386186381) (lf 12953575611) (lf 53332690051153) (lf 126454307012636)) (node (lf 88255274378863047984037892) (lf 8486430125394151096454) (lf 7315497005) (lf 139650862661696))) (node (node (lf 110510650499207) (lf 1433647) (lf 53331750363153) (lf 3227907)) (node (lf 1220741) (lf 29140480991253) (lf 14967087323) (lf 3178833)) (node (lf 999887088542466190) (lf 35738356162593) (lf 6913040483) (lf 1925283)) (node (lf 88859811084653856798556166) (lf 8560262142083443769480) (lf 132507192058063) (lf 131954818023496))))) (node (node (node (node (node (lf 155653) (lf 14362173526) (lf 155653) (lf 155653)) (lf 127005875314855) (lf 1486246157188972620) (lf 140203773452463)) (node (lf 110510650499205) (lf 3154436111) (lf 101553901350691461298487312) (lf 3350935)) (node (lf 1252030384766599174) (lf 1499191) (lf 6510321755) (lf 3293523)) (node (lf 1318945) (lf 141300197744829) (lf 59380406698052) (lf 105564391079976))) (node (node (node (lf 4630585349) (lf 15772467302) (lf 4630585349) (lf 4630585349)) (lf 26391030824968) (lf 7315497029) (lf 9445818464107209818288)) (node (lf 918828891648401540) (lf 26941189333009) (lf 132506252353681) (lf 3244321)) (node (lf 14429905047) (lf 12416639145) (lf 53332690034775) (lf 3187075)) (node (lf 15101075617) (lf 55530236715013) (lf 1071984270166769830) (lf 15033172020))) (node (node (lf 1543577607) (lf 483375) (lf 7449731143) (lf 8188166236)) (node (lf 114908697043081) (lf 91882494582086001678942224) (lf 52232641372183) (lf 3260715)) (node (lf 12550643867) (lf 35738356244535) (lf 15101321423) (lf 139647641436176)) (node (lf 1368227) (lf 12027664488512367419398) (lf 876643) (lf 131953610063926))) (node (node (lf 7305658333200028598407) (lf 7315234829) (lf 1712209) (lf 141304358904033)) (node (lf 10403111059) (lf 132503030800529) (lf 15101272279) (lf 3342661)) (node (lf 8117414157133615939732) (lf 12953575599) (lf 53332622934048) (lf 426019)) (node (lf 92370051022980) (lf 44535120437257) (lf 69826572574823) (lf 15436636262)))) (node (node (node (node (lf 1204357) (lf 15033204832) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 1925325) (lf 62129856716849)) (node (lf 11342585993) (lf 4058562945784431820814) (lf 132506252353743) (lf 3326221)) (node (lf 14429642899) (lf 34088551858198) (lf 53332555702301) (lf 3318163)) (node (lf 53330676293649) (lf 141300197695665) (lf 1892455) (lf 123156577386536))) (node (node (node (lf 4630814725) (lf 16108052592) (lf 4630814725) (lf 4630814725)) (lf 128104984289447) (lf 14832771277) (lf 1007699)) (node (lf 11745239183) (lf 62125695688721) (lf 8855446076609906933904) (lf 3227941)) (node (lf 12416458889) (lf 549473243359494170) (lf 69825498701903) (lf 92368640737296)) (node (lf 106113677893777) (lf 13490495621) (lf 132506789404873) (lf 1925172))) (node (node (lf 4764917767) (lf 1417379) (lf 4058707078566841466894) (lf 2089087)) (node (lf 7674638256168252850316) (lf 132503030849705) (lf 51682885550102) (lf 3211569)) (node (lf 981886983818403986) (lf 69823350956079) (lf 17114587355) (lf 100066027552796)) (node (lf 29139809902597) (lf 127008023060679) (lf 1941613) (lf 117660629778496))) (node (node (lf 40133315338245) (lf 15906250925) (lf 53331750412305) (lf 141304291786976)) (node (lf 29139004465157) (lf 8855234388183685070992) (lf 1777865) (lf 3342663)) (node (lf 12819112091) (lf 140200551866551) (lf 141302345474257) (lf 1597603)) (node (lf 56628003282983) (lf 43985364631560) (lf 69826572574767) (lf 17047249022)))) (node (node (node (node (lf 1335431) (lf 131956428636256) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 1794243) (lf 62129789599792)) (node (lf 7379454313395251101828) (lf 12819226791) (lf 132505178579145) (lf 3293461)) (node (lf 12282159239) (lf 105015642742935) (lf 15101305051) (lf 3309933)) (node (lf 10805813393) (lf 9445602264933595480224) (lf 60480052543558) (lf 15771959336))) (node (node (lf 13221568645) (lf 128105521160329) (lf 15906611405) (lf 679987)) (node (lf 13892968591) (lf 35737416605713) (lf 1522266157846519826) (lf 3211559)) (node (lf 972865490509791368) (lf 104466222637210) (lf 12913288357932669026382) (lf 13087408144)) (node (lf 15100813457) (lf 47834058006599) (lf 131957033582792) (lf 13087719478))) (node (node (lf 11208302727) (lf 1925295) (lf 14027448463) (lf 69827176546366)) (node (lf 1543675923) (lf 106114751766697) (lf 999917878962077846) (lf 3244351)) (node (lf 414348759850500108) (lf 11732696719620923932718) (lf 17114587343) (lf 117658213859356)) (node (lf 55528894341157) (lf 118211393151111) (lf 62129722466349) (lf 12885778496))) (node (node (lf 9740205138888510980100) (lf 12684992653) (lf 62128917192781) (lf 3162371)) (node (lf 10537312403) (lf 3557187603) (lf 6241869907) (lf 3260747)) (node (lf 14966546575) (lf 17114325175) (lf 9445746397716005126304) (lf 1335396)) (node (lf 56628540203047) (lf 8560262142083443769540) (lf 110621361578709332567638062) (lf 126457259802696)))) (node (node (node (node (lf 873787397950718084) (lf 1925220) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786647049) (lf 5436448837) (lf 132506789224625)) (node (lf 95118293082253) (lf 16040452239) (lf 132505178579089) (lf 3326231)) (node (lf 14429642899) (lf 101167352037526) (lf 15101304989) (lf 3285391)) (node (lf 1581217) (lf 1630403) (lf 128108608413863) (lf 12885426228))) (node (node (lf 13221666949) (lf 8560118005452542083208) (lf 5436465223) (lf 1007675)) (node (lf 26940249612297) (lf 62126769446953) (lf 14832672917) (lf 3326247)) (node (lf 972878685320413320) (lf 105565801365660) (lf 123710025162959) (lf 9664495632)) (node (lf 319523) (lf 47833655336967) (lf 131957033337000) (lf 12214632502))) (node (node (lf 13355835527) (lf 1417261) (lf 16040845519) (lf 140754603065534)) (node (lf 3422740499) (lf 132504104607917) (lf 15101272279) (lf 3195205)) (node (lf 121506572230797) (lf 140200686117051) (lf 53332690051105) (lf 15771861020)) (node (lf 88255274414894044026257412) (lf 8486466157489704943750) (lf 110016382146554406048989228) (lf 13423370312))) (node (node (lf 11342520455) (lf 3288719399) (lf 62127843385361) (lf 3252619)) (node (lf 10537312389) (lf 3557179428) (lf 14832853147) (lf 3211601)) (node (lf 999903581619568790) (lf 4362584112) (lf 13060772241828668530722) (lf 16107462768)) (node (lf 88859811120685952352403462) (lf 8560262142083443753096) (lf 132507192058031) (lf 139651399532616))))) (node (node (node (node (node (lf 155655) (lf 15772336214) (lf 155655) (lf 155655)) (lf 127004935774343) (lf 1695949) (lf 8855513644349823500462)) (node (lf 11342520453) (lf 7449468967) (lf 123709085573321) (lf 3178761)) (node (lf 1252047976952643590) (lf 34638307680295) (lf 53332555816989) (lf 3178845)) (node (lf 35736342732817) (lf 106115691389105) (lf 59380406698020) (lf 13087604776))) (node (node (node (lf 2483134469) (lf 131956831289446) (lf 2483134469) (lf 2483134469)) (lf 92919941079177) (lf 7315628109) (lf 9445818464106941382832)) (node (lf 918828892453707908) (lf 62125695688745) (lf 8855446076609906966728) (lf 3293473)) (node (lf 118209782145159) (lf 12953526441) (lf 69825498701915) (lf 3219847)) (node (lf 10805813393) (lf 1459208065542299652) (lf 127558852591782) (lf 819252))) (node (node (lf 2617319431) (lf 876591) (lf 5302181903) (lf 999532)) (node (lf 114909770817673) (lf 91882494649641645491191824) (lf 51682885648454) (lf 3309867)) (node (lf 14698127515) (lf 69823350956091) (lf 17114603743) (lf 10940022812)) (node (lf 1351717) (lf 12027736546106405347334) (lf 1007723) (lf 139650191573046))) (node (node (lf 1122313) (lf 11879686309) (lf 53331750412361) (lf 141304358904001)) (node (lf 84672462880915) (lf 132504104607889) (lf 14564384969) (lf 3211591)) (node (lf 8117414157133615939724) (lf 140200686117039) (lf 53332622835744) (lf 1335348)) (node (lf 94569074278532) (lf 43985364631620) (lf 62129856897103) (lf 1597547)))) (node (node (node (node (lf 1335429) (lf 126458870415456) (lf 1335429) (lf 1335429)) (lf 8486322024707362447522) (lf 1695939) (lf 62129722499121)) (node (lf 13490069641) (lf 11879702695) (lf 123709085573265) (lf 3178773)) (node (lf 1237127) (lf 30239925518358) (lf 6510321693) (lf 3228003)) (node (lf 1297071879269613584) (lf 7121298999747529801888) (lf 61029808365607) (lf 11275108392))) (node (node (node (lf 9463472261) (lf 17046683755) (lf 9463472261) (lf 9463472261)) (lf 101716168335497) (lf 15906513101) (lf 1007667)) (node (lf 13892722831) (lf 35737416605737) (lf 8855446076609772716176) (lf 3260709)) (node (lf 14563942537) (lf 12819341499) (lf 69825364451415) (lf 9664102416)) (node (lf 123705863938193) (lf 13758931077) (lf 132506789404841) (lf 16107044916))) (node (node (lf 4765048839) (lf 1532077) (lf 14027448519) (lf 69827243663455)) (node (lf 7674638256168252850312) (lf 106114751783057) (lf 122610110881991) (lf 3244337)) (node (lf 1286173) (lf 69823216705591) (lf 140202699579599) (lf 105563585773596)) (node (lf 55528894308389) (lf 118210990497927) (lf 7584194661) (lf 123158187999296))) (node (node (lf 40134925950981) (lf 12684992677) (lf 53331750395977) (lf 141304291786944)) (node (lf 1243008891726479364) (lf 8855301943827497320592) (lf 15101272265) (lf 3162443)) (node (lf 14966595739) (lf 17114325179) (lf 9445746397716005191888) (lf 13423108168)) (node (lf 30239321546759) (lf 43985364615176) (lf 69826438291535) (lf 117661166649416)))) (node (node (node (node (lf 1597575) (lf 139653010145376) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 1925339) (lf 62129655382064)) (node (lf 9887797121270329483268) (lf 11745419407) (lf 114912724066449) (lf 3326229)) (node (lf 14429642887) (lf 855785096552431766) (lf 123709890977949) (lf 3342701)) (node (lf 12953329821) (lf 9445602264933327044768) (lf 60480052543526) (lf 131952670539816))) (node (node (lf 11074117765) (lf 6789194545579406164104) (lf 14832738445) (lf 67076786634802)) (node (lf 927837190414786694) (lf 62126769446957) (lf 14832836805) (lf 3227943)) (node (lf 972878685320429716) (lf 106115557187741) (lf 123710025195735) (lf 109960827043856)) (node (lf 15101075617) (lf 56630151028807) (lf 131957033582760) (lf 109963377180726))) (node (node (lf 13355786375) (lf 1532067) (lf 14966972615) (lf 69827176415294)) (node (lf 1812111379) (lf 97318390276241) (lf 122060287959190) (lf 3277119)) (node (lf 414347110381682700) (lf 11732696719070832541742) (lf 9371954918371161194702) (lf 123155772080156)) (node (lf 55528894275589) (lf 127008023044231) (lf 7315693645) (lf 15772155968))) (node (node (lf 9731907719) (lf 15906349229) (lf 53331750395921) (lf 3187075)) (node (lf 10537312389) (lf 3959873587) (lf 8255168603) (lf 3293515)) (node (lf 14966841499) (lf 17114325167) (lf 9445746397715736690848) (lf 15436374118)) (node (lf 56628540137479) (lf 7969930299079227113608) (lf 110621361574202983892762670) (lf 13422649416)))) (node (node (node (node (lf 1089541) (lf 16107044964) (lf 1089541) (lf 1089541)) (lf 26391030841380) (lf 6241787981) (lf 9445818464107210014928)) (node (lf 112710479126669) (lf 8781505959783715618958) (lf 132506252353737) (lf 3326235)) (node (lf 118209782145171) (lf 104465886920854) (lf 14832738461) (lf 3309935)) (node (lf 1843361) (lf 1613893) (lf 131407143297191) (lf 1597492))) (node (node (lf 13221798021) (lf 8560118009301034123400) (lf 6376005711) (lf 8523833435)) (node (lf 114908697059469) (lf 62125695639569) (lf 120960776175764) (lf 3162411)) (node (lf 1269787) (lf 103916332482716) (lf 140202833862871) (lf 126453501706256)) (node (lf 417827) (lf 56630687948871) (lf 1925227) (lf 126456051843126))) (node (node (lf 11208417415) (lf 3288703013) (lf 14966972559) (lf 140754602934462)) (node (lf 3025491222364862709779) (lf 132503030833297) (lf 14564384969) (lf 3227973)) (node (lf 103914386137229) (lf 106115691372719) (lf 53332689952801) (lf 131951865233436)) (node (lf 95119098552453) (lf 1646665) (lf 132507057627309) (lf 14362894422))) (node (node (lf 13490004103) (lf 4228259887) (lf 62128917192721) (lf 3260675)) (node (lf 1237015) (lf 3557179412) (lf 14967070875) (lf 3293521)) (node (lf 999903581619568782) (lf 4362584096) (lf 59930162520101) (lf 17046986878)) (node (lf 100617059377319) (lf 647245) (lf 140203907735759) (lf 123159664394326))))) (node (node (node (node (node (lf 1161947396767268868) (lf 131955757547606) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 100617059360903) (lf 1679555) (lf 1974385)) (node (lf 13490004101) (lf 4228243471) (lf 132505178595529) (lf 3211529)) (node (lf 1237139) (lf 34638307581975) (lf 6241869853) (lf 3211615)) (node (lf 53328528777233) (lf 141300197744825) (lf 55531914428452) (lf 109962437656616))) (node (node (node (lf 2483200005) (lf 139653412798566) (lf 2483200005) (lf 2483200005)) (lf 101716705222823) (lf 7315496973) (lf 9445818463007429755056)) (node (lf 9731956871) (lf 35737416622097) (lf 8265082710607389065360) (lf 3178789)) (node (lf 10134659209) (lf 105565532897448) (lf 53332690001999) (lf 85771570872336)) (node (lf 12953329821) (lf 1459221259950268420) (lf 1071984270166769830) (lf 15435874356))) (node (node (lf 4764803079) (lf 10994736881380318609442) (lf 7449862223) (lf 999516)) (node (lf 6493974569610265067656) (lf 106114751783081) (lf 51682885648406) (lf 3326251)) (node (lf 12550627475) (lf 35738356211759) (lf 140202699612375) (lf 92369446043676)) (node (lf 29140078370853) (lf 118211393167559) (lf 1941739) (lf 13087801408))) (node (node (lf 40133315338247) (lf 12685025453) (lf 62127843434569) (lf 141304358772929)) (node (lf 1220629) (lf 7084346957107568115856) (lf 15101272265) (lf 3227975)) (node (lf 8117414155484147122316) (lf 17114341567) (lf 53332488618016) (lf 12215148598)) (node (lf 1368103) (lf 360328107062231048) (lf 62129856897071) (lf 1925315)))) (node (node (node (node (lf 1597573) (lf 15033262176) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 1794255) (lf 62129789829200)) (node (lf 110512261177481) (lf 12819243183) (lf 132505178595473) (lf 3227925)) (node (lf 1499287) (lf 34088551759894) (lf 6241755165) (lf 3309923)) (node (lf 1297089471455658000) (lf 9445602264933595545776) (lf 56631493189671) (lf 126455112319016))) (node (node (node (lf 10000343173) (lf 17047576702) (lf 10000343173) (lf 10000343173)) (lf 101716168319113) (lf 14832738501) (lf 811091)) (node (lf 11745222791) (lf 26941055115281) (lf 6107619411) (lf 3309861)) (node (lf 14564139145) (lf 12685107355) (lf 69825364418639) (lf 100065222246416)) (node (lf 123708011454621) (lf 918844288368394372) (lf 128108608430249) (lf 17046683700))) (node (node (lf 9597689991) (lf 1925293) (lf 14966989007) (lf 69826438225983)) (node (lf 7674638256168252833928) (lf 132504104607919) (lf 122609976533143) (lf 3309873)) (node (lf 51129237069845) (lf 69823216672815) (lf 14967038159) (lf 13087506460)) (node (lf 55528088969221) (lf 127007083520135) (lf 7584194637) (lf 12885721152))) (node (node (lf 40134926016521) (lf 11611185293) (lf 62127843418185) (lf 141304291655872)) (node (lf 10537312403) (lf 3691421747) (lf 1794139) (lf 3195211)) (node (lf 12819112079) (lf 12819292335) (lf 8302034753247350751392) (lf 14362632278)) (node (lf 56628540153895) (lf 114912455614661) (lf 69826438291503) (lf 123158724870216)))) (node (node (node (node (lf 1335443) (lf 15435874404) (lf 1335443) (lf 1335443)) (lf 22542605918217) (lf 1053962173398220994) (lf 132507191877809)) (node (lf 86321394720901) (lf 12819226767) (lf 132506252353741) (lf 3211543)) (node (lf 14429905047) (lf 104465954168998) (lf 14832853149) (lf 3211631)) (node (lf 15100813469) (lf 9445602263833815416992) (lf 56631426072614) (lf 139649252048936))) (node (node (lf 13221601413) (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 1040507)) (node (lf 1187857) (lf 62125695672337) (lf 1810649) (lf 3260711)) (node (lf 972878684649324680) (lf 106115557073053) (lf 140202833862875) (lf 117657408552976)) (node (lf 123708011454609) (lf 43435608825863) (lf 128108541313192) (lf 117659958689846))) (node (node (lf 10134610055) (lf 1925307) (lf 16040714439) (lf 69826371108926)) (node (lf 5570207763) (lf 132503030833321) (lf 118761685827734) (lf 3350935)) (node (lf 414348759850450956) (lf 106115691405495) (lf 1843297) (lf 10469802012)) (node (lf 88253503491431971867082756) (lf 7896134315035445444742) (lf 7315693613) (lf 131954281152576))) (node (node (lf 92918464454791) (lf 8707709976289488437388) (lf 62128917192777) (lf 3195139)) (node (lf 1286293) (lf 3691405331) (lf 6376087579) (lf 3342667)) (node (lf 855771900466610318) (lf 1581121) (lf 9445746396616225063072) (lf 1335403)) (node (lf 88858040197222780681601030) (lf 8560262138234951729288) (lf 140203907735783) (lf 15772221512)))) (node (node (node (node (lf 1409359877) (lf 17046683748) (lf 1409359877) (lf 1409359877)) (lf 22542538801160) (lf 7315529805) (lf 9445818464107210014896)) (node (lf 112710479093893) (lf 1450033) (lf 123709085524113) (lf 3178785)) (node (lf 12282159239) (lf 106115288719529) (lf 1008927827197264028) (lf 3342703)) (node (lf 12953329809) (lf 55530505183301) (lf 130857454854342) (lf 13422362676))) (node (node (lf 7231862348606289805445) (lf 8560118009301034107016) (lf 7449747535) (lf 8523833403)) (node (lf 114908697059465) (lf 62126769446929) (lf 1761367) (lf 3195179)) (node (lf 1270064576834265106) (lf 105565801250972) (lf 15101321431) (lf 15771762704)) (node (lf 811043) (lf 56630151012359) (lf 893035) (lf 12214689846))) (node (node (lf 13355901063) (lf 7315267629) (lf 16040714383) (lf 1153061708313116862)) (node (lf 10134659219) (lf 106114751733905) (lf 1777879) (lf 3260741)) (node (lf 6936696433977169445004) (lf 12953575607) (lf 53332555735073) (lf 139648446742556)) (node (lf 94569275629730) (lf 44535120453701) (lf 130307833036972) (lf 15033983072))) (node (node (lf 110512261111943) (lf 7449485359) (lf 101553310987325458780586000) (lf 3293443)) (node (lf 47832446984211) (lf 29140413874196) (lf 122060556427418) (lf 3162451)) (node (lf 999903581619536014) (lf 35738289045536) (lf 55531981545509) (lf 11274715176)) (node (lf 127005338443943) (lf 745549) (lf 140203907735727) (lf 14362116182))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1312419c3b90989 0x195241ac3bd0a4e 0xd9412c48378c6e 0x18ac32a435b86b6) (w 0x20ee33385769073 0x132a41ec4310145 0x7a4184483f8772 0x1b040ec8247069e)) (q (w 0x19e433a867b0d4e 0x194a420c0070ce6 0x14e420b48438bc6 0x18cc26348458a86) (w 0x2126177830a908f 0x6a425c11109a9 0x134a426c107021a 0x1ada427c53b078e))) (q (q (w 0x67409c46b78e36 0xd641b1825890a3 0x214e0cd813886b3 0x214a42ac5790b25) (w 0x13ac3cf4857864a 0x216e39286ee90b3 0x15c242ec4e90f15 0x68c2a2885f8cce)) (q (w 0x13a427587ee90c3 0x1ebc2a884d490c7 0x215c3e648658f42 0x215e09c819d0f16) (w 0x5da433c3730629 0xdcc18c486986e6 0x21b627587c890d7 0x21be3c183230f61)))) (q (q (q (w 0x21bc19083250f01 0x21c61e584d690df 0x1942439c53f09a9 0x21de26288758c56) (w 0x1d3243cc3490ca9 0x1a5c081487b8322 0x21fe0c8817690fb 0x962440c6970209)) (q (w 0xa0c184488385a6 0xea425e4283850e 0x22160c88178850f 0xbfa443c49d0aed) (w 0xc943bf488985de 0x1bd2446c79b1117 0x91c20186c50e16 0x2246100831a911f))) (q (q (w 0x1116222844910ed 0xc62224c3cd0035 0xd9c1ca48778682 0x1a0c36348938336) (w 0x18c42c346c7848e 0x225e1a0837e912b 0x4ca44cc5511095 0x3dc3a4489b8322)) (q (w 0x227e1918798913b 0x1a0c34d48a18efe 0x962451c1030d37 0xf3426b48a584ca) (w 0x22a61b58258914f 0x22ae3d181b50f35 0x1f2a224c39b0891 0x8ea456c7fd036a))))) (q (q (q (q (w 0x4ca457c1c10386 0x18f432a48b18352 0x22d607081769167 0x15d2362c6c5048d) (w 0x8f245bc19d0a8a 0x105a45cc5af040a 0x15dc22a84f9085e 0x1f74426442f8aea)) (q (w 0x1d9a426c1110ede 0x6a45dc1c30636 0x8f245ec1130212 0x1f1245fc5b105c2) (w 0x1fb245ec7eb117a 0x191a460c3d10792 0x15443fd48c38a1a 0x231e2e68648918b))) (q (q (w 0x4ca464c51d050d 0x23409c48cb811a 0x233e1a48308919b 0x1552468c0f50275) (w 0x5dc22a88d389fa 0x216c38b48d582fe 0x23662f888d78806 0x1c36087210cf1)) (q (w 0x237617782fa91b7 0x161246fc7210de1 0x14a426248e18c52 0x23961a4837e91c7) (w 0x161a473c2ef0611 0x1a0c34048e9839a 0x1a0e04183fa8d03 0x239a475c1cd0439)))) (q (q (q (w 0x18dc32348ed8692 0x23c61ab839091df 0x23ce3dd85cd0f85 0x187c22685dd082d) (w 0x187247ac39b0c4a 0x18742ef862504d6 0x23e62e8864491ef 0xd6247dc6090c89)) (q (w 0x6541cb8395066e 0x23fe23e856491fb 0x19e633d8679000d 0x187c312842d0bbd) (w 0x19ee0a1817a8bbf 0x190a480c6c70e3d 0x7fc12c49038846 0x241e23b83ea920b))) (q (q (w 0xf9246dc8db048d 0x1b04123490988ee 0x242e31883088d83 0x100a486c6290b05) (w 0x51427f46f18de2 0xaec475490f8a96 0x244e0b980c69223 0x1cd248ac62d10f1)) (q (w 0x195248bc47708fa 0x19cc00349198c5a 0xd8432d46738cea 0x246e07e84ca8ceb) (w 0xa242f883451201 0xc32480c6510caa 0x18cc186491d85de 0x18cc264491f8992)))))) (q (q (q (q (q (w 0x248e1b986609243 0x58a492c1cd043d 0x26c06549278282 0x24ae31686469253) (w 0x3f4186492d85fa 0x24c616e80ca925f 0x24ce3c485290f2d 0x3cc49ac14101c9)) (q (w 0x24e61b68660926f 0x24ee3d882030f05 0x32249ec62d05f9 0x3f4098493f8102) (w 0x250e0a281629283 0x1c1a4a2c5cd0c85 0x24fa42dc40310b6 0xcbc19c493f812e))) (q (q (w 0x252614a80b4928f 0x13124a5c2b90701 0x43c435494d8c56 0xcec126833e929f) (w 0xcfe1ce84bc8677 0x187a4a8c10f0631 0x164a216c625085a 0x255626489538c5e)) (q (w 0x19424abc0b302f9 0x12742da49598bc6 0x256e27083f507ee 0xbaa4aec60304b1) (w 0xe541c8829104ce 0xe540d7833c8523 0x257e29a84d085d7 0x9624b0c11d09ad)))) (q (q (q (w 0x19724b1c335066e 0x15e42ca49658a8a 0x1b6e39286da92cf 0x25a602f80610635) (w 0x25ae2f685ef111d 0x4e24b6c62f0b2d 0xd744b1496f80a6 0x23c24b8c395072e)) (q (w 0xb6c167825912c6 0x18a42c942cf92e2 0x25ce248857691e3 0x19424bac5210ae9) (w 0x1eac42249778c6e 0x122c2ba48458f3a 0x25ee29f857492f3 0x83a45dc1171175))) (q (q (w 0xc640e1828d0226 0x21c468497d862e 0x26062e6864492ff 0x260e26b859b0635) (w 0x261609c802f0269 0x12f24c3c5010979 0x2ac14e49898066 0x26361d885a49317)) (q (w 0x9624c7c96d0991 0x50c199499186ae 0x264e1b083168667 0x22924cac4db09a9) (w 0x11ec1f648a5851e 0x1a063408006932f 0x5fa4ccc06f07d9 0xdc4454499b8156))))) (q (q (q (q (w 0x22a62e5862286e3 0x26760f383410629 0x19824cfc5e30c21 0xae43a049a18bc2) (w 0xa3418a49a38576 0x269e23d8614934b 0xee44d4c5790b2d 0x12742d583f89357)) (q (w 0x1fe415e8734935b 0x207415e873a935f 0x22ee18188ba9363 0x26961ae89a50729) (w 0x194a4d9c35f0629 0xf3c4d649b58c6e 0xc2c1a0865c936f 0x237c36e49b98c5a))) (q (q (w 0xdb432e48df8806 0x9bc0f049bb84b2 0xdc41e426f806a 0x16602c8948907b) (w 0x832137c1c104dd 0xe6c1ed420d8386 0x18162e4860487b7 0xf5a1ecc39b07b1)) (q (w 0xe641d743d78736 0x213e270884e875f 0x83a108c1c30421 0x7040f0420f8386) (w 0x78e0e081e283c3 0x77a0f2c1c103c9 0x70445241df8382 0x176e2df85da914b)))) (q (q (q (w 0x7ea0fbc1bb03ed 0x6ec0fc41fb8376 0x75e0dc81d68377 0x17d20fcc5c10be5) (w 0x17042f845f38b82 0x15ee2e1857a8be3 0x76a0ecc1b903b1 0x1fc45c41db8372)) (q (w 0x22e63be88bc8beb 0x10ba45ec1a5127d 0x93c47a442f8732 0x1116297844491eb) (w 0x210249fc5c112d5 0x19fc00348418372 0x19de33b80068cff 0x91a003c67d000d))) (q (q (w 0x1afc123467d8d7a 0x91e36182468d7b 0x100a35fc6ed0805 0x1bcc20146c38dde) (w 0x1bbe37a84028ddb 0x12ca201c6f70805 0x1c0425946f38e06 0x12ce37f84b28deb)) (q (w 0x15ea37bc70d0af5 0x1c8c33e457b8e1e 0x1afe39186be8cfb 0x1aa2259c7230965) (w 0x1c9433b46a98e4a 0x1af639286bc8cef 0x1a3a361c7250d85 0x1c84355468f8e42))))))) (q (q (q (q (q (q (w 0x1ad639086b48d57 0x1b9a36ec7210db9 0x1c8437b46e78e42 0x1ab638d86ac8def) (w 0x1a36fc71b0dbd 0x1c6c12340078e36 0x1bb638d86ec848f 0x1a4a344c70b0d11)) (q (w 0x1c2c35246938e16 0x1b8638586e08d4b 0x1bf2374c70b0dd1 0x1c2c38446fd8e16) (w 0x19fe385867e8dff 0x1bca377c70b0ddd 0x1b5c35846f38e16 0x1a7636b869c8d63))) (q (q (w 0x1a5235dc6d70d75 0x1b5c34546958dae 0x1b5e3f3801a8d17 0x6a206c40d0035) (w 0x1f9400d43998732 0xe6e1cd801a8e03 0x6a203c4070035 0x1e1400d44138826)) (q (w 0x1c263f0801a8e07 0x6a385c7db0035 0x1fac00d470d8f8e 0x1c6e3f4801a8e1f) (w 0x6a390c7dd0035 0x1f8c00d47238f66 0x1e163ef801a8e4b 0x6a3cec79d0035)))) (q (q (q (w 0x1d3c00d47338e66 0x6600c84168037 0x105a3a7c76b082d 0x5420b400f801e) (w 0x105e3bc874e802b 0x1c0236bc7790dad 0x6fc2bd47018eee 0x6fe0df86f68af7)) (q (w 0x1c2237bc7610e05 0x1db438547038ee6 0x1c2e3b4870c8e13 0x1c6a386c77d0e1d) (w 0x1dbc390470f8ef6 0x1c863b387228e37 0x1e12391c7750e49 0x1d943ce47258ee2))) (q (q (w 0x1ca639487328e9f 0x1c2a00dc7450035 0xbea399c1130212 0x26da3b3c1cd112a) (w 0xbc446d476b80fa 0xbf40e5878585e6 0x4241cc479d8602 0x80c2d247b38226)) (q (w 0x14dc2a080148f8f 0x8ec13281e48fb7 0x17d610285af0bea 0xc623eec2ef05f9) (w 0x3e437b47df86e2 0x17344d347e181e2 0xfe23f2c2bf0fc7 0x1e9a3f3c49d0b62))))) (q (q (q (q (w 0x19e23f4c79f0772 0x131c26584b10776 0x1eb42f187a68fd7 0x1ecc1cd83f69293) (w 0x15b24b5c1090226 0x22924dec5410916 0x8f411d831706d6 0x1d3a452c2030b5a)) (q (w 0x270608989bf8212 0x17dc4e1c2030b41 0x271e0e682fa938b 0x26424e4c3650729) (w 0xe5c1c882cd05b2 0x260431689c69323 0x161431486429397 0x273e23b83ec939b))) (q (q (w 0x27460f581f111b5 0xb6616c82cd04b1 0x100a459c5251165 0x259a4e9c46908e6) (w 0xaec1c049d583de 0x276608d80e493af 0x158a4edc2f70615 0xd9c3e249dd8a4a)) (q (w 0x18cc18549df86be 0x277628289dc93c3 0x278e2bc85e30b25 0x3c00a80190e15) (w 0x279e0f6830c93cb 0x20bc00780150e19 0xe4e1b3839293d3 0x27ae053809b018d)))) (q (q (q (w 0x27b62df85c10c1d 0x19124f7c5cd0b05 0x26024f8c5bf0b8a 0x18e44e949f38c6e) (w 0x27d61b0866093a7 0x191a4fbc5c50c85 0xd9c33049f98c76 0x9f413f865293f7)) (q (w 0xe4e332839293fb 0xb16162867d0d91 0x1204364c6bf0df1 0x28061e584d093ff) (w 0xa41d286810dc5 0x281626e84d49407 0x16124c5c36f1315 0x18c42cb4a078b86))) (q (q (w 0x9f413d830e9413 0x283613e83089417 0xe4a4fbc5bf13ed 0x24343214a0f833e) (w 0x18d2508c5d50836 0x6541c9457d8afa 0x284e02585968727 0x285613f827b12cd)) (q (w 0x164a50bc5790b09 0x1245094a19888e 0x286e01485869427 0x189250ec41b0749) (w 0x15e42c14a1f8bee 0x13cc06b84b29443 0x288e091831c8967 0x28962e285c10ca1)))))) (q (q (q (q (q (w 0x1952513c6290ca1 0x284a514c3450c7e 0x15443304a2b8af2 0x159421f8650945b) (w 0x16fc5034a2f8a56 0x28c62eb8644940f 0x15f2519c34506f9 0x24343224a358c82)) (q (w 0x28de23283ea921b 0x28e62eb88e11461 0x1c0a51dc027043d 0x28f60078019002a) (w 0x19c251fc25f0c91 0x290632e86610bee 0x169a521c4dd10e1 0x148426945a78bee))) (q (q (w 0x27963ea89e4948b 0x2912523c6650cb9 0x291a522c0fd0762 0x18fc3294a4786ce) (w 0x292e09087029493 0xe6a526c1e70639 0x1c4c2ed4a4f8032 0x1c7c2f84a518dde)) (q (w 0x198418984d894a7 0x29561ad865a8627 0x168252bc6390c8d 0x296e2d58a598bee) (w 0x297615082ad0d89 0x297e2fd82090b41 0x6400780150e35 0x1b541aa4a61900a)))) (q (q (q (w 0x29962fb859e94c7 0xf34533c12509ad 0x29ae514888e94d3 0x295248ac9150615) (w 0xfa252ac66505b6 0x110c2cb4a6d8746 0x29be0f7857913aa 0x29542d585f70859)) (q (w 0x2802538c6650bee 0x64c0644a0189ba 0x103c056848f0a3e 0x29d61ce83e894e7) (w 0x29de29585250ddd 0x27a6417801913d1 0x27962a4854f13c9 0x185253cc5f30c21))) (q (q (w 0x115c3304a7b8b9a 0x29fe22684a494fb 0x158a23ac4750acd 0xf345274a818a1a) (w 0x543874a4f878e 0x190a541c82b0032 0x153c2684a858c72 0x2452544c3c7150f)) (q (w 0x20c1fc49158692 0x12841fc40838942 0x1441fa4a8b80f2 0x2a3e21083a4951b) (w 0x16144b382150c21 0x2a4e090870c9523 0x23da54ac265018d 0x2740b44a978bfa))))) (q (q (q (q (w 0xb4405580ca9533 0x2a7605380c69537 0x2a462bc85e31521 0x28620ebc6b103ad) (w 0x17542c146b1876a 0x1b843894a19873e 0x2a860328238953f 0x2a8e1a381f30611)) (q (w 0x164a552c1f50619 0x7e2553c43f0876 0x7d42cb4aa98e2e 0x151c26843bf877e) (w 0x2ab608d87029557 0x191a4e2c5ad1389 0x133c1eb4aaf8c56 0x176a267c05f08aa))) (q (q (w 0x40a558c67d0e22 0x12142ba4ab38d32 0x2d255bc543156b 0x14e40bd8179052e) (w 0x3c409a4ab9881e 0x2af622a83da9577 0x1bda25dc4bb07e9 0x243255fc107021a)) (q (w 0x17dc52a4ac18b9a 0x2b0e02a83d894ab 0x2b16271811110e5 0x1592563c11709a9) (w 0x2ac0bb4ac988ee 0x2b3608b84d69597 0xf62567c47d0c29 0x2b4626b84d508aa)))) (q (q (q (w 0x664569c10d0271 0xed42c94ad580ea 0x178c32b4ad78bca 0x4d4028813a95b3) (w 0x2b76332889295b7 0x79c56fc96d1065 0x20fc1a080fd062a 0x26aa570c3b9106e)) (q (w 0x116c3024ae383ce 0x2b9e231862295cb 0xecc222c4450895 0x15e44f7444b8bd2) (w 0x2bae35586f095d3 0x67e0cf82d90719 0x140c576c5230ac5 0x2bc651f838095df))) (q (q (w 0x194a579c49d0ae9 0xa6c0bf48fb91f6 0xeac25e4af58cbe 0x6842b74af781f6) (w 0x2bee1e4859e95f3 0x17dc32c4afd8c02 0x226626f889895ff 0x4ca580c4630add)) (q (w 0xfa2581c4bd0066 0x150432f4b0580ca 0x198c45b4b078bfa 0x2c2e58281329613) (w 0x224a586c45302fd 0x66c09a4b0f85c2 0x4da589c3251623 0x151432f4b158122)))))))) (q (q (q (q (q (q (q (w 0x17f42a9865e962f 0x5a401681328bfb 0x115426b402d81ea 0x6644654b1989aa) (w 0x2c6e04581309197 0xae41bf4b1d8332 0x2c862f08592963f 0x15ba591c63710f1)) (q (w 0x1352592c4630a02 0x135a593c4d100be 0x65c2b84b2980ba 0x2cb62948b229657) (w 0x15ca597c0e705f9 0x6141c04b318a8a 0x2cd62a185749667 0xdea59bc5430add))) (q (q (w 0x114432f4b398692 0x6d42ba4b3b889e 0x2cfe0cb856e967b 0x2d0617783490615) (w 0x33a5a1c2bb0c25 0x2d1e24d8b45813a 0xe025a4c0e70fb9 0x6241be4b4b8312)) (q (w 0x2d3e1ec84d0969b 0x2d4604884eb0275 0x4da5a9c3410639 0x12741fd4b5581f2) (w 0x44c03e813896af 0x2d6e1b9831c96b3 0xc525aec34106f5 0x2441fd4b5f86c2)))) (q (q (q (w 0x2d8e101831a96c3 0xdea5b2c19d0269 0x24409c4b67853e 0x2d6a5b5c4ed16d3) (w 0x8ea5b6c59703ce 0x2a5a5b7c5af0112 0x2a5e33184050916 0x236a5b8c8470619)) (q (w 0x2a8c186834301a6 0xb1c44148db8612 0x109427884029107 0xd341a7888e96e7) (w 0x165c14281f696eb 0x10841f24b778b26 0x2de62e7846f0c86 0x52198c3310295))) (q (q (w 0xc2a5bdc4850922 0xcb412c4b7d908e 0x20ac0078a8296ff 0x9c3408b729507) (w 0xbec32382fd0c8a 0x2e06087831496e7 0xbf25c1c0590642 0x43444d47858f0a)) (q (w 0xcc61988178970b 0x2ac25c3c6371185 0x19142128a3504c2 0x279c0ec4ab18c8e) (w 0x1b0433f86ab0202 0x9843244b898d8a 0xa6c22f86049717 0x18165c582fa88bf))))) (q (q (q (q (w 0x2e2e12482510671 0x404186804d0991 0x2e3e21d83c4971b 0x6e60dc81bd05f5) (w 0x23ba0dec3b10995 0x4944484b918a02 0x804089831a9123 0x27362e689cc9727)) (q (w 0x131a5cac1171485 0x108c1f2487590ea 0x18dc2948650972f 0x2e6e26f84d09733) (w 0x177a5cec4790acd 0x1d8a2efc6650bee 0x115c1eb41b98372 0x178430744578b42))) (q (q (w 0x221e27688868ec7 0x4ca19fc0e7067d 0x113c2bb4b9f8122 0x10ec31588e29743) (w 0x21409d4ba3945e 0x42c4384ba5864a 0x6cc2518574974f 0x2e9e2728ba69753)) (q (w 0x26f23b5c4ed0ed5 0xb9450749bd8cc6 0x2a5e2088a96941f 0x28e22fac0090be9) (w 0x10145394a3984ba 0x112e297844a94e7 0x12ae25684050955 0x29c2256c07f0be9)))) (q (q (q (w 0x107450845f58816 0x112e233844a9423 0x23a2538c1cd1111 0x73446e48e98af2) (w 0x1bc436e83a49757 0xbfe0ea82fe874b 0xfaa37ec6fd0e25 0x242c2ca4bad88c6)) (q (w 0x164a485c27f04fa 0x2ec62bc8baf8772 0x15b251ec81b1479 0x7da5d9c49d09ce) (w 0x80411d4bb5808a 0x1c1c2994bb780f6 0xee42644bb98d86 0x6040c8814a9777))) (q (q (w 0xbdc1864bbd82fe 0xabc2414bbf81fe 0x6d409d42af8562 0x61c2b34bc189d2) (w 0x2f1628684791787 0x19825e3c50d0c91 0x4340984bc98c06 0x173447089809797)) (q (w 0x4340838724979b 0x2f460cd8b50979f 0x25762d485c912b9 0x2f4e23e84790ff1) (w 0x5400780190e51 0x2e842b84bd58e7e 0xd7c18f83149743 0x9ec142861297af)))))) (q (q (q (q (q (w 0x25961b3896497b3 0x2dfa4abc37512ad 0x5840b1829704e6 0x412139c17b110a) (w 0xa5e18583090092 0x1942442c3cb12bd 0x223a31ec63d0a5a 0x2dfe0dc852d0a5e)) (q (w 0x2f6e2b2841d0ac5 0x24fa480c1b91201 0x6e43ce493f8372 0x27460dc89d08f3b) (w 0x1a339c1b90ce5 0x6e433b40078372 0x1a060dc86808cef 0x19fa33cc1b90cf1))) (q (q (w 0x6e4362467f8372 0x1b1e0dc86c68d8b 0x19f2360c1b90d81 0x6e435e467d8372) (w 0x91e0dc82468d7b 0x29aa3f5c1b90fd5 0x6e44474a6b8372 0x29760dc8a5c911f)) (q (w 0x280a162c1b90589 0x6e446d4a038372 0x2dd60dc8b7491b7 0x2dca3c2c1b90f09) (w 0x6e45584b738372 0x6e60dc8b889563 0x6ea5c4c465111d 0x1b125eec67f0d72)))) (q (q (q (w 0x1ae40fb4bdf8cfe 0x2f860698a130cfe 0x223a38cc6790e31 0x7925f1c9ff0566) (w 0x79c11a4be58492 0x1a16339868497cf 0x2fa60ec867f0d5d 0x7de36086b503ed)) (q (w 0x1c925f5c4770c25 0x204400c800f002a 0x2fbe340840297db 0x2fc623283b307c9) (w 0x16525f9c1891501 0x239a5fac30d0c62 0x13525fbc1f3069e 0x5b40b44bf9823a))) (q (q (w 0x1754447416782ce 0x191c324863b0c72 0x24160e1890482db 0x144635f87050a21) (w 0xbec17e802717d1 0x18dc17e87ae8e0b 0x13125f4c6470c5a 0x2ff62978bfb8766)) (q (w 0x298a43ec67710f9 0x74c17d4a63848e 0x149c29186f097ff 0x300e13f85f09803) (w 0xeac07c84eb0979 0x12f401783f4980b 0x80c2d44c078756 0x302e0f385a89813))))) (q (q (q (q (w 0x20da606c361105d 0xd9c4178c0f8a52 0x1541eb4c118682 0x30560e6881a9827) (w 0x168460bc1e7043a 0x173440d4c198b92 0x20146088bec9837 0x104420584df09d2)) (q (w 0x7341114c1d882a 0x1684030859e983f 0x25a42d44c218b92 0xf12611c5c90416) (w 0xc6a373c6f10dce 0x30544444c25822e 0x1f02613cadb01ce 0x1f02613cc2706be))) (q (q (w 0x3f40898c299092 0x309c3c9807b0272 0x1eac1c483850682 0x3f45978134984f) (w 0x2aea615c2ef0616 0xd0461587c10212 0x1b5c3d58389070a 0x37c09d4abb984e)) (q (w 0x44c36b4c278272 0xd7c6144c2b8212 0xd0455d898501fa 0xe163d58389070a) (w 0xe121c4c1ef11cd 0x18dc4214385983a 0x7bc18b87c09577 0x17444474c1d83ce)))) (q (q (q (w 0x30be07886d6985b 0x882618c1cd0f55 0x307410e4c3383de 0xe1414f87ab039a) (w 0x88a60ec81b0f26 0x7bc4754c359862 0x307419087c10f56 0x30763c9881b053e)) (q (w 0x2c5a61bc0f91781 0x185423e88110cce 0x2f5414f85c90b9a 0x102c20a841105be) (w 0xe1460e82e11056 0x30ee2e48a2c9873 0xf9261ccc391035 0x306c4cf4c3d8772))) (q (q (w 0xb844158c39105e 0xc5a4cfc29f183a 0x23ac3d54c1d83ce 0x30fe31b86429873) (w 0x173c5294c418a02 0xec448d4c438d8e 0x79c61c491b863a 0x10546188a3c9873)) (q (w 0x1842622c4110816 0x1bc60f4c478b9a 0x102c2d587f7147a 0x1682624c4150822) (w 0x305c4cf88230b92 0x312e1708793053e 0x2f54626c7e30fed 0x20ac51e829f05be))))))) (q (q (q (q (q (q (w 0x104420584151896 0x79401c8bd09897 0x244192824f0476 0x52c07a86d6989f) (w 0x66c0bb813101c2 0x1f04177830d01fa 0x2d462781e70406 0xc946258091095a)) (q (w 0xe1412b825305be 0x104420a899f1046 0x168460b879281c3 0x208c2e4829f01c2) (w 0x272c3c940e1933e 0x305e2588634870b 0x2f521c2c3851035 0xe1441582e51892))) (q (q (w 0x1054208840b053e 0x1e4c070899f1046 0x312660a82fa870b 0x131a625cc2b0631) (w 0x16bc6264c4f81fe 0x20ac14f82df17aa 0x3841c28a3d05c2 0x208c208840b082a)) (q (w 0x1bc11040e1933e 0x38607087aa870b 0xba24b7c05d12dd 0x94c12785ab0b5e) (w 0x3c409b499f81c2 0x127c1764bd58216 0x14844914c4d87f2 0x30643d54c518b92)))) (q (q (q (w 0x87260cc793053e 0x1872629c29f188a 0x3156250861d8cde 0x4cc07a80ef0735) (w 0xa7c1c04c57834a 0x316e07087d518b3 0x624408853f1751 0x306430c82e718b6)) (q (w 0x1f54129824f05d2 0x19461a4c5b81c2 0x45c62d875b18ae 0xb9c3c9829f0ef2) (w 0x384129824f1036 0x314a62bc4df07aa 0x172462b85a903ce 0x30d43c94c538f26))) (q (q (w 0x21f42644c359036 0x1eac17d863305e6 0x30d40368c310606 0x10441d883d70082) (w 0x206c3fb8793053e 0x30e42d44c31900a 0xa7c2e48c531862 0x306440d899f0f26)) (q (w 0x212e26f884a9833 0x30c62908529100a 0x30643e08bab0f55 0x20ba60cc7931036) (w 0xf5c402895d0a52 0x8c4098810d0222 0x1de4127899f0456 0x30d660c841104ae))))) (q (q (q (q (w 0x30841138b5107ad 0x20bc2cf88990b42 0x22c07b8c351862 0x62c0c4873f0eb6) (w 0x1f5420885c90306 0xdfa618cc1901c2 0xd0407087d5053e 0x204461885c90cc2)) (q (w 0x20ac23b8a7a986b 0xa7c2d68c399036 0x1f02629c8111832 0x314c2d0820311ca) (w 0x14a44028a010fee 0x17246188c35105e 0x306407087d5053e 0x30e43fb48e59022))) (q (q (w 0x306414f899f0b5a 0x17244e14c319022 0x172461885a09387 0x30e648c8308986b) (w 0x20bc1a48c3503ce 0x30644e187c111ca 0x239607087d51862 0x79c61ac8e70f55)) (q (w 0x239433085a10682 0x172461889c30f82 0x2d9c3ea48e59832 0x19844174c3181c2) (w 0x314e2e483410692 0x315e07087d51862 0x265462b81230f81 0x308c1eb48e591ca)))) (q (q (q (w 0x16a44cf823111ca 0x315c3e082031386 0x239660c84110b92 0x322611cb631831) (w 0x66425280f7014a 0x21e44178545163a 0x13143158c230f82 0x93c2d6823105da)) (q (w 0x1f54208840b04a6 0xec42908c1901c2 0x15400488e5099e 0x16841ea880500b6) (w 0x2ce2611c5c900c2 0x315e07087d5053e 0x239462b8551105d 0x270c118898298b7))) (q (q (w 0xf5c2668c5b0f82 0x306420884cf1846 0x1724604423191ca 0x257462b882e899b) (w 0x1f0412b8779049e 0x167a4c1cc19099a 0x30642e489830456 0x4dc07c8c2e9307)) (q (w 0x14845b880fd09d6 0x79c1138229100a 0x1f0447283cb079e 0x260c118899f1386) (w 0x8c44cf85a11832 0x2142118c5c91306 0x1f9c62648e5821e 0x267e1918b809307)))))) (q (q (q (q (q (w 0x13d4299855b02d9 0x13242638635077a 0xc340fa86790962 0x1af438386c10af2) (w 0xc1c46d44f58b7a 0x74c0ea84f50202 0xe0417d82fd0686 0x2a8c14f85bd06f6)) (q (w 0x1f54118882305de 0xd1c44744f581c2 0xd24516882e9813 0x17244cf87c11833) (w 0x1f5414f837b0682 0x267c3e04c2381c2 0x3843ea8349189b 0x15143304c578682))) (q (q (w 0x315c27a8c4c98b7 0x308c4028c310682 0xd0460c44f59036 0x13d43d54c198b92) (w 0x308e1b9899e89eb 0x274617882f313a1 0x2d3a626c4e91021 0x8c4208853f164e)) (q (w 0x1eac0e582fa969f 0x18bc2588a1310fa 0x132c59184c50c66 0x3843ea82311046) (w 0x31765c8856e98af 0xba42518c570a42 0x38417387930332 0x20141dc8253049e)))) (q (q (q (w 0x31341188823169e 0x2d3e27a88110fee 0x28260f78a09119d 0x110c1e186810dd5) (w 0x10c01082f70986 0x282410e830f0ca6 0xd245918c33119e 0xe621e1c63703de)) (q (w 0xfcc04189611516 0x1bae29f8bf88107 0x1a0c1e683ab0dad 0x20c1e686eb0dae) (w 0xf0c3e0877909c2 0xb9c2518b4f07ba 0x2044129824f05d2 0x8c441184f50f26))) (q (q (w 0x20e14f80e10faa 0xe7440d88e90f55 0x1a0e11888230787 0xf6c34184e707e5) (w 0x2d5a341c2310822 0x1a0c03c84e70786 0x20442518b4f0106 0x94c12782e905ce)) (q (w 0x8c441184f50f26 0x3154173408381c2 0x171c129824f05d2 0x13d42ab864b0b92) (w 0xdea341c0e10106 0xa7c08886eb96a6 0x22024b0c0e10faa 0x1a403682f70cee))))) (q (q (q (q (w 0xd24619830f119e 0x12fc4b087c103de 0x208c3c986830fee 0x3843ea84f50462) (w 0x72c11148cf853e 0x284c43e806d0f56 0x132c504862f0962 0x201429483b91066)) (q (w 0x20c34187f7119e 0x208c07087d5053e 0x20e27a87930462 0x1a0e1b9810f0639) (w 0x2202467c083105e 0xbdc2cb86770772 0xd0418783090c62 0x22063e082311046))) (q (q (w 0x20124b0c3b915bd 0x198429089610aa2 0x884034806d1102 0x172446787c103de) (w 0x8c44118793053e 0x220627a8083105e 0x3843ea8c191869 0x1ce3428072919f)) (q (w 0x263e1e08101131d 0x233c4028bbf00e6 0x841188823016e 0x282634187c0919f) (w 0xa7c10e8221119e 0x20c41787931102 0x94c12784f505ce 0x7bc504488181c2)))) (q (q (q (w 0x1e4c11888231102 0x20e27a8083105e 0x30c227ac3730cb5 0x172432d88818682) (w 0x3bc0838b1c919f 0x18642ab86709413 0x233e0708083119e 0x2872545c6ab0d81)) (q (w 0x2a9c23f86fb0db6 0x160c30a802b0836 0x208c2bc829f0b0a 0xf7440d85cd0462) (w 0x20ac17685b3016e 0x384129824f0c32 0x20e46780830462 0xbb62e48341162d))) (q (q (w 0x2d9a30cc6330989 0x20c07087d505da 0x4ca041c8cf1022 0xc7236dc4d71586) (w 0x30c237dc10f1102 0x20bc37d87c10692 0x20e07087d50106 0x8a60298229041d)) (q (w 0x83c106806114cd 0x1bee0308b28841b 0x8441ec85510625 0x104412985c90df6) (w 0xc4e26f82310106 0x20c0f389ab1035 0x201411888231103 0x1fda189c7f70626))))))))) (q (q (q (q (q (q (q (q (w 0x220611888231102 0xf64467c53f09a1 0x136c10684110402 0x287612982310106) (w 0x136c50e86fb0421 0x2014118808304a6 0x129c30e46fb9102 0x259c2f1882b05c6)) (q (w 0x102c2e4822b1036 0x20c0f385c70822 0x8c441180e10df6 0x832189c313105e) (w 0x2204402831309be 0x836041823104a6 0x128411483c307e9 0x18412782e905ce))) (q (q (w 0x20c129820d041e 0x8c4411879301c2 0x260a107c20d09d6 0x93c27389a90762) (w 0x94c11481e701c2 0x208c041822b041a 0xb9e107881b0462 0xba60fc86c70e3d)) (q (w 0x1cfc189c18b0701 0x1f541738811053e 0x13ac10640e181c2 0xfdc1ce89ee85cf) (w 0x94c114820d05ce 0x79c11589a90762 0x384171882b0106 0x208c107881b0af2)))) (q (q (q (w 0x1841ec40838462 0x8360e282fa81c3 0x1912107c5e7111d 0x140c49f422b8c6e) (w 0x93c175838e8463 0x1582129c08304ae 0xbae23b82e78a52 0x4d21c7c6331065)) (q (w 0xd045c043c381ee 0x1bee1ce89868c3b 0x196a02dc05b07b1 0x260e332888186ce) (w 0x2b8250ec5030ac1 0xbcc17e4ac38a52 0x140c49f865095bf 0xbea570c6370ab2))) (q (q (w 0x17b43284b2985e2 0xd043304b4f8a56 0x12bc29684c49703 0x19f43884bf98772) (w 0x97c2ed89fd0e23 0x23bc3228381084a 0x30c651986370b7a 0x88a61ac67f14b9)) (q (w 0x120a62ac1c9055a 0x140c32344838d92 0x46608c89368d93 0x7c60f883c11351) (w 0x292262bc6770d95 0x139c2b74c5f868a 0x259c10a8a1698c3 0x319624f856e98c7))))) (q (q (q (q (w 0x19e2633c2810441 0x316a634c6c103da 0x13c43214c5b86e6 0x306c3224c6b8c72) (w 0x31b631d86449837 0x14244474c6f911e 0x208c1d884cc98e3 0x31d62f586c098e7)) (q (w 0x31de091853f1329 0xf5a62dc5c918b5 0x13342d7831500be 0x133620889c30406) (w 0x30324e1c63712b1 0xad41bd4c0d906e 0x20bc2e484f498f3 0x31ee1dd867889eb))) (q (q (w 0x31462948c51105d 0x1aca63ec2a9111d 0x10743074c7f8d7a 0xf92640c5cf0c86) (w 0x320e1ce843d0882 0x1b1263fcc7f0375 0xdf2642c34b068a 0x208a643c73f030a)) (q (w 0x2f62644c3eb0772 0x28c0b44c8b88f6 0x3dc01680b7191b 0x141c3ad818f09d2) (w 0x1a9432885e90806 0xd146428b7f0d8e 0x93c1c0837b0696 0x140431b85bd0816)))) (q (q (q (w 0x2dfa016c811033a 0x18243288653068a 0x16f447c802d0552 0x18dc32288ef084a) (w 0xd045268220805b 0x302c2db418f86f6 0x20dc1bc8c31124a 0xf5c310856f0a42)) (q (w 0xae439f88cb0946 0x3c40998065031e 0x171c20885c90dae 0x12fc47785010106) (w 0x20ac3d5819d021e 0x71c3ce418f8f26 0x30c62de86a58602 0x4cc3ad80751919))) (q (q (w 0xd2c61880e702a2 0x102c127838106f6 0x4ca646c0410a02 0x1e7439f80e700ea) (w 0x323415689fd0572 0x18dc2de818f0082 0x1eac0ce810f11de 0x1e76191879309d2)) (q (w 0x13a43ce80f91605 0x67408788ef0a02 0x32344fe8c308f3b 0x4d40c780e70082) (w 0x18dc3c98c4d130a 0xb43ce819d11de 0x95c19c87ab021e 0x63e40887d5049e)))))) (q (q (q (q (q (w 0x261409a807b185d 0x1e740c78c4d0272 0x1f54087819d005a 0x204412782570672) (w 0xb45628804805b 0x544288402d9022 0x194c1be844709e2 0x1f041a48b230fba)) (q (w 0x19144778425005a 0x1eac2de87d50c6e 0x4d44b78c2e805b 0x20aa0c7c315130a) (w 0xd7c12986691836 0x1b5a129c3210c6e 0x2b6c09d8107010a 0x30543c983251626))) (q (q (w 0x1f7417d80e709d2 0x1f043d582ef036a 0x1d45c2425384a6 0xdc41e86d70f3b) (w 0x12f40b181690282 0x2c0e127851b01ee 0xb640882530059 0x1cfc33184a30c45)) (q (w 0x172415d82b91056 0xdea129c0830b8e 0x1f543c9825318a6 0x2c9430a42538f82) (w 0x2c96130860504ba 0x1c14360863b1301 0x19e417d85bd164a 0x239c185827b0092)))) (q (q (q (w 0xbec013819d06f6 0x17245c087dd05de 0xbb46434b258a8a 0x20ac33186230946) (w 0x2c0c3ad80e9164a 0x6742a282530426 0x316c3e083390fba 0x95c2e4824f0faa)) (q (w 0x20bc40880830b8e 0x94e62687ab005a 0x199c2e48367162d 0xb4417881104a6) (w 0x15940c5873e805b 0x94e01684630942 0x17a463842ed8c42 0x2e64477850311f2))) (q (q (w 0xaec1bd834b0c6e 0x20bc2948a290b7a 0x5a2408c793005a 0x129c0bf80f7017a) (w 0xd04280875b04a6 0x20dc4778bf30c46 0x204441583390cde 0x95c2e4824f021e)) (q (w 0x155404185c70816 0x12fc20a84110aae 0xddc016882f0a52 0x6644a5873e817b) (w 0x2c8c3e0440b8306 0x14a43c9840b017a 0x165205ec02d105e 0x178c4ac840b8c52))))) (q (q (q (q (w 0x13340f38823082b 0xb429484bf133e 0x31cc47144a78646 0x129c1a0883915b2) (w 0xbb2253c02d0a52 0x20c2e385c90b62 0x79c4b0882285db 0xc8c25f899f099a)) (q (w 0x238c4198c72899b 0x1fdc26683411072 0x14a4253882b05da 0x74417d44a7805a) (w 0x6ec35986bd0cee 0x195c47182850b22 0xd2407f81011072 0x16f4177891511da))) (q (q (w 0x188e01685291452 0x84c31184a70f81 0x2f63d5882f017a 0x129e190835f12a1) (w 0xfaa311c2ef1891 0x7bc4b0481180de 0x1f0431187aa91db 0x2f43ea84a7122b)) (q (w 0x30ac0c744a78f26 0x23bc28084eb180a 0xd7c26687f70642 0x63e0cd802d0a52) (w 0x13363ee80e716a1 0xc94041866b0729 0x2f43ea84a70336 0x3044303802d0aae)))) (q (q (q (w 0x254601680bd0faa 0x12c4360868f01d9 0x2e1c3228ab104c2 0x1f7417d80270c6e) (w 0xb42de834d069e 0x1f044a8883705de 0xb44178529031e 0x2f43ea84a70f56)) (q (w 0x63e5a5802c817b 0xbcc423802910f9 0x73447482fb0602 0x16ac411881b03e2) (w 0x171c2e482530c42 0xb462883030106 0x211c1dd887c84a7 0xbec1d182f30c32))) (q (q (w 0x314418181cd0ece 0x30841eb44a7805a 0x129c40d45c78b3e 0x1eac33882530fee) (w 0xb42ab864b09ea 0x94e05e87d50f26 0x1fdc4b081e71845 0x19c44e282ed1046)) (q (w 0x13d462887d504a6 0xb42ab80bd0c96 0x129e190894e84a7 0x2572129c0bd04a6) (w 0x93c0f38307037a 0x58a0dec2570ef2 0x142423a44f58a02 0x1866144861288eb))))))) (q (q (q (q (q (q (w 0x1eac12986230f81 0x267e291840292a3 0x19e24a8c9510f25 0x2efc5b889c58202) (w 0xb428680ec9563 0x15844e986469607 0x19cc340868d1606 0x16f45df8b710202)) (q (w 0xd0c36049d3805a 0x206c0e986c49607 0x208c25883c10cfe 0xc1c0de84c70996) (w 0xbec01380bd0b7a 0x94c3e082ef05fa 0x63c07641bd8f56 0x1b0433982b50d1a))) (q (q (w 0x2efc5b88ab10202 0x16f41a18347037a 0xbbc17e82fb004e 0x63e3d582530f82) (w 0x19cc0dec68d01d9 0x62408080ff1563 0x63c58bc37d0616 0xb417e82fb004e)) (q (w 0x1eac12987c105de 0x17242d685c6831f 0x62c16145c78822 0xdec1be86cb04ba) (w 0x20fc07f83070cee 0x208c551896103ea 0x20ac17687f70b8e 0xbf417d8027031e)))) (q (q (q (w 0x94c3e082ef097e 0xb44a882130f56 0x257423e8c88831f 0x244609873f0fee) (w 0x79c11a80650116 0x95c3bc824f13a6 0x2f425f80830822 0x25440c787d5064a)) (q (w 0xbf417d8027038a 0x94c3e082ef005a 0x20c449424f8f56 0x1994127882a84af) (w 0x63c3ea832504ae 0x263a0c7c951017a 0x19c432f424f83ea 0x2f42ab85c90682))) (q (q (w 0x2c5c016818f0a42 0xbf417d80270faa 0x94c3e082ef005a 0x5b40ec42578f56) (w 0x223c36085090d56 0xe020b6c02d0b7a 0x5b412e86050ab6 0xb41778343068e)) (q (w 0x3fc62b82c282db 0x9ec12e818b0202 0xdec1be88e70616 0x9c12b860702da) (w 0x1f0417782fd05f6 0x254410987ab04a6 0x1f540c785230a4e 0xa242ca416d805a))))) (q (q (q (q (w 0x27ec0b642538502 0x172405e818f0a42 0x79c488881a817b 0x2f44028117063a) (w 0x8720b6c7ab0682 0xc8c18c418f949a 0x45c0b6879304af 0x20ac1a080bd100a)) (q (w 0xbb6622879282db 0x15945ed8ae11201 0xde41568a2f0ac6 0xbb417d818f0c5a) (w 0x45c2de882f1452 0x181c1a080bd100a 0x1f543d5802d02da 0x20142e48a2d0f26))) (q (q (w 0x45c12b8341017a 0x5b61a080bd100a 0x63e41789191891 0x5b405e88051876) (w 0x63a12bc7930f56 0x5b43d5825706e6 0x224436b418f8f26 0x1cfc58e8a0901ea)) (q (w 0xdf40c4818b0eb6 0x2f44028117005a 0x1f540b6818f0646 0x239c10a82fa82db) (w 0x1c34c418f86f6 0x34c0138257852e 0x212447382fb0092 0x1eac14bc2ef0fba)))) (q (q (q (w 0x1f0405e88051832 0x4d20b6c7d502da 0xc8418c42ed89be 0x5b405e8805022e) (w 0x171e0328a748b7b 0x1e4c1a085bd1229 0xd0408b83188b93 0x172419280bd100a)) (q (w 0x60c176469982da 0x139458a475b81ce 0x1cfc0d88b1a8ef3 0x15943bc87f708f2) (w 0x39c192802d0eb6 0x79c0428234805b 0x454085830d0dae 0x714016808301fa))) (q (q (w 0x1f0417787dd05f6 0xc9405e88050d32 0xb63d5816d0b92 0x135a041c3b11351) (w 0x16f22e4c0e109be 0x5b431187c1181a 0x16f63d58793005a 0xd7c19280f91895)) (q (w 0xc5410185c88c47 0xd7c19287790822 0xa5c3e044118c46 0xb405e88050822) (w 0x5b60b685bd0f56 0x5b407e81171851 0x1eac01680bd100a 0x5b62728b68805b)))))) (q (q (q (q (q (w 0x2c7a14bc1a70785 0x137c26a43c38316 0x148405e88050823 0x13945cf402d805a) (w 0x2014088802c8b7b 0x724362402d817a 0x13411040bd8dde 0x184a2e4c3c5008e)) (q (w 0x1a02311c447087a 0x110c4bb46998202 0x1cfe29784c50daf 0x87a3adcb8f0989) (w 0x1b441a94779809a 0x1eae30788288f27 0xc023e0c2bf0c29 0x74c18047d5839a))) (q (q (w 0x16ac24e83f28fef 0x206e1908b5e900b 0x208e19083610631 0x20ae20a899d15b1) (w 0x962417c20b0b49 0xc6c1ab835d0386 0x28ea448c02d0632 0x9c1114911803e)) (q (w 0x170c31a4915803e 0x16ac2d349518b8a 0x10ec221860e931f 0x274e0e38300933b) (w 0x2102504c25f0445 0x21060e682ef038e 0x15ea516c0a700c5 0xecc1dc8a2f8dde)))) (q (q (q (w 0x15ee2bd86349477 0x1b0253ac3210269 0x7ea56cc2b1054a 0xecc1dc84030d76) (w 0x1de6023877883f7 0x87a570c0a102d1 0x1de426480490086 0x2c5e03282208ef3)) (q (w 0x132206ec0ff01b9 0x17dc32d4b1b81fe 0x2c8e1b0865c963f 0x2c961dd806907d1) (w 0x264a5a5c1ef0b31 0x178c2bd4b5f8642 0x3fc4ed457b8c9a 0x276e0a8837c8c9b))) (q (q (w 0x9621adc02d06b5 0xb42174259805a 0xd660168358885f 0x258a47ec02d11f9) (w 0xb447b4963805a 0x25c6016897091ef 0x26ea1b8c02d06e1 0xb43ef49bb805a)) (q (w 0x229601688a48fbf 0x2642007c02d001d 0xb416c4991805a 0x56016801485b3) (w 0x1f6a00cc02d0031 0xb452a47db805a 0xb3e01682ce94ab 0x67a527c02d149d))))) (q (q (q (q (w 0xb4441419f805a 0x2da60168b7a9107 0x177a139c02d04e5 0xb448245df805a) (w 0x241617a8634805b 0x2dee3e2810f0261 0x24125c0c0d310f9 0x3f45dd49058c76)) (q (w 0x2e3e007874e970b 0x1b12606c2bb0c29 0x2d7c3904c11868e 0xa1414089b496bf) (w 0x30665ba8bb8982b 0x306e00780190e41 0x3c00c80150e45 0x199c33288129843))) (q (q (w 0x30a61778b8c9847 0x258a587cb0f0f59 0xb8432f83930bfe 0x2e3a1c9c3670cca) (w 0xd6a615c019002a 0xd6e1c8839705a6 0x632617c06707d5 0x10c1f54c318556)) (q (w 0x4c0e18b5e9877 0x1b025afc017001a 0x14ca618c6a31862 0xe321ffc3fd07fe) (w 0x1bda622c3591106 0x962624c00f0032 0xcc40bf4c4b86ea 0x2dda198c10d0162)))) (q (q (q (w 0x18b417d4c4d9426 0x2e7e2768b9e98a3 0xbec382825d06f5 0x315e628864698a7) (w 0x1f9e27680910fcd 0x161a62dc3bb0991 0x117c0bf4c718af2 0x2bd61ba8af498e7)) (q (w 0x197a1bac3751791 0x2bd44dd4bc98bc2 0x2bd60808c5a9377 0x316e0c8819d0ea9) (w 0x321e0c881990e4d 0x1bda644c1910e8d 0x4cc5b48c8d810e 0x16225b4c4ed0ade))) (q (q (w 0x3d43924c8f8b9a 0x50c12c4c9181de 0x325650a888e9927 0x3192353c6a703b1) (w 0xda412c4c6589da 0x15e45bb436986de 0x6400a801a96ef 0x5041394c97801e)) (q (w 0x225e14f88969933 0x1ec64dc1410e9d 0x1d940988273010a 0xdd61ba825884e7) (w 0x306a624c0151891 0xd5c12c4c1b802a 0x327614081ba86af 0x311264fcbbf0c9a)))))))) (q (q (q (q (q (q (q (w 0xe3416981630286 0x2f2e03d8bca988b 0xd5a64cc1071931 0x17ac329435786ba) (w 0x326600b8c9886bb 0xbea421c6291085 0x300c1bd4ca184c2 0x19ec12c4c038ca6)) (q (w 0x27f41bd4ca386d2 0x107620e83e4994b 0x16925b2c10f16c9 0x14844d0445788ae) (w 0x117e22f817c994f 0x2e72654c5cd0f49 0x52455c4b9d8316 0x32ae20f83e49573))) (q (q (w 0xe324f5c07713d5 0x41c3904cad8356 0x32c603d870c995f 0x1ce2659c1070e05) (w 0xb544f54cb5830a 0x32de0f9859493d7 0x173c6164cb98bce 0x32ee083874e985b)) (q (w 0x161a65ec5d716fd 0xd2c65242f985f2 0xfec22683da994b 0x17842d14cbf87ee) (w 0x278e1dc89e29983 0x32ba661c60107ad 0x41c3864caf821a 0x25a41cd4cc5821a)))) (q (q (q (w 0x30261a18c0892d3 0x176a663c45907e9 0xdb433d47118e22 0x1d6e3ad85608cf7) (w 0x15da1b7c36f0639 0x15145954cc9892e 0x332e0a281609657 0xe5a1adc96306b5)) (q (w 0xd6a666c1a712c6 0x1ad4600435b834e 0xe52668cc4d199f 0xd6e1ad8365058e) (w 0x2c8c33a81fd15c9 0x70c11b41fd9326 0x69c1ad46758382 0xf041de8bee86b7))) (q (q (w 0x2b960fa8bde8783 0x332660c3b11981 0xb2412c4cd3815a 0x2a2c0ec42c985aa) (w 0x33561eb85a89517 0xfaa608c3431821 0x62c47f4cd788f2 0x152c2a98c1a91ff)) (q (w 0x21060e5884099b3 0x20ae26380fd1055 0x266266dc06f132d 0x7342c2499988f2) (w 0x337e037890699bb 0x8f2670c5f90b45 0x22ba671c8af1106 0x338a457c76d0122))))) (q (q (q (q (w 0xb61928091005a 0x6400780150e11 0x33861e48ce099c7 0x33022fcc5f915f5) (w 0x79c4924afb83ce 0xdb61b68c4a9983 0xc62625c10f0265 0x43c09c4ce586d2)) (q (w 0x33a62a58c4899cf 0x223a675c6ef1909 0x8241b74ced85e2 0x83e2f2820e8413) (w 0xdcc0878c731245 0x31ce0e382fa86df 0x3352677c0690441 0x2ce05980af0536))) (q (q (w 0x2212114c28d0451 0x137c563429b89c2 0x32be0878cae910b 0x280a670c5ab19c1) (w 0xc8c5db4cf18842 0x255e2a98956976f 0x2f524b2c66712c9 0x6cc6324bd589be)) (q (w 0x17e62d585f898cb 0x2ae206ec2f701b9 0xc941ad4ab98022 0xb62d7802c86b7) (w 0x7f2198c0110661 0x16fc61641fd863e 0x83e2e0820e985b 0x242a059c2950165)))) (q (q (q (w 0xc94587429583e6 0x2c3e0028c9e9217 0x31120fdc3bb03f5 0x28944804c45832a) (w 0x2da65cf8b689203 0x372139c19104e5 0x64c4f540dd8962 0x28ee2e18a3a93d7)) (q (w 0x3262198c40f0661 0x1b45f74b9f81de 0x32bc09c4bef88de 0x266c6514c998322) (w 0x2fbc1f4499b86d2 0x5140bd4bef87ca 0x12ee25d813a993f 0x30aa651c0810265))) (q (q (w 0x645c74cf38aa6 0x15045c7c5370fb6 0xad415486c699eb 0x30e457d865699ef) (w 0x2cda32bc52911c6 0xc8c3ef4b37890a 0x26364c688e29873 0x29660e18a590ef9)) (q (w 0x80c67cc371062d 0x32ee0868cba99f7 0x1e1267ec5371505 0x1e163fb830103aa) (w 0x28b23fbc48d0add 0xe425e4cff80f2 0x2e8e5d185649a03 0x33fe10583cf19fd)))))) (q (q (q (q (q (w 0x5fa681c34b06b9 0x341e2a18d05815a 0x2b40bf844f0199 0x98412e86149a13) (w 0x343614782589a17 0x343e2a9854b1855 0xd042f0891b0b45 0x263431588390ca2)) (q (w 0xe6c3e3491b8a52 0xbfc1d188948f8f 0x10a41d7489583aa 0x1de03b8a2c931b) (w 0x16a2688c2f105f9 0x132c43a83b10bc2 0x21d657d88749a27 0xe02493c0f3124d))) (q (q (w 0x5f257dc30104ba 0x1144227829d1926 0x334e0478cd29927 0x195e29488390cad) (w 0x404186804d0995 0x345622885a89073 0x195a68bc6d9074d 0x71c0dc46578692)) (q (w 0xd1452e41b9839a 0xdf268cc38106fa 0xbbc0dc4d1b8682 0x34762f089228373) (w 0xde01b80330191 0x131a617c47b185d 0x34862968d1f895e 0x185430985d318e9)))) (q (q (q (w 0x174e3788ad908de 0x2b66558802705f5 0x131a627c4b1189d 0x31d65588b810962) (w 0x348e1a781e911cd 0x1caa625c0331895 0x2d8a692c2bb057e 0x19fa693c3230212)) (q (w 0xc8409c4d2981d2 0x3c407c87249a57 0x34be05380c89a5b 0x15ea4f3c10113cd) (w 0x292418586550982 0x210433f834d0c7e 0xc022bdc2ef13ce 0x294a19fc767067e))) (q (q (w 0x3ac17f48418d8e 0xc041798a029493 0x294e08788669407 0x2552698c0f10e1d) (w 0x7bc1864d339792 0x22fa69bc2ef1a6b 0x131245fc3250122 0x234c0bf4d398c5e)) (q (w 0x234e0558d0902ee 0x26aa69dc53715fd 0xe8c2c34d3d83de 0xd9c2fe4d3f839e) (w 0x13a40da8ba08bfb 0x25541a08bc89a83 0x350e14f8b169793 0x1b1259ac48b1669))))) (q (q (q (q (w 0x1de433f4d45869a 0xbc4179802914ba 0x271c3b383010c66 0x159a503c1cd140e) (w 0x351e236850b8a16 0x9626a4ccaf0639 0x313c55842d185a2 0x6c419083949a97)) (q (w 0x26ce08789b29a9b 0x20ae4ac862b1055 0x353e4ac862b1065 0x2fd220ac1ef0829) (w 0xa245314bf583de 0x1aac01081da9aa3 0x7bc61986c1043a 0xad460841db8bce))) (q (q (w 0x142a6a9c38106fa 0x17845d8450b88e6 0x355e0a883009aab 0x7344e38a030ecd) (w 0x1a6662786989407 0x35662f283bd10a9 0xe026adc4b10991 0xa242f842ad855a)) (q (w 0x12c37345f18ca2 0x12f2373c4c5098e 0xd7c18c4d5d81ee 0x1b626b0c3211abf) (w 0x14142b14d638ce6 0x82c03145058a46 0x359e04087089acb 0x35a60e188bf0ed9)))) (q (q (q (w 0x22526b5c1510fb9 0x3e43a7489581d6 0x34c607c8d309adb 0x354a56ccad90fb9) (w 0x1ecc09b4d538dde 0x13ac58a4d6f897a 0x271607f89c4962b 0x35c62e08bb11041)) (q (w 0x1eae2df85c10f55 0x26ac36182851551 0xe9a554cd711762 0x35c61f583e50046) (w 0x30026b9c3430d79 0x356a6bacd710dba 0xe7c6008679138a 0xee412783e50746))) (q (q (w 0x2c6e2588b1a9ab7 0x35de1dc824f1562 0x1c43438b1b0ced 0x93c1f283eb0046) (w 0x142c6a946878772 0x2b661778ad88a17 0x1c3258dc6e90d71 0x8c2c44d79814e)) (q (w 0x13ac6ae4d7b8042 0x21f6258887c9afb 0xc726bfc1a30f05 0x68c4434d81823e) (w 0x27864f08bba9b07 0x20fa305c60b0d0d 0x27145524d858a42 0xd0c60886c10cfe))))))) (q (q (q (q (q (q (w 0x32c60788cb09b0f 0x121e2438493001d 0x4ec09c80f91171 0xc8c274808b0366) (w 0xc1c2cc4d898f8a 0x79c5eb4d8b92aa 0x178c4218bae9b1b 0x33f62a08cfc9087)) (q (w 0x167c2d0806107ad 0x36460c1856e9b1f 0x2a726c0c20b1b01 0x34c5584a9d80ea) (w 0x1e5c1a487809b27 0x18fc1a686549b2b 0x2f740ea82fa9b2f 0x239c326830b0202))) (q (q (w 0x13842684d9985de 0x199458f4d9b8a7a 0x337440c4d9d86c2 0x20a423b87aa99bb) (w 0x367e07083148f57 0x13425aac08716a9 0x17042ca4da189b6 0x30b43224da38b86)) (q (w 0x31a60f48c689b4b 0x19e437885071561 0x14e4289856e9b4f 0x1fde2a187f69b53) (w 0x2c362a18b0d0add 0x2526d5c0271515 0x108c2ed4427884e 0x2a9c21e8d389b5b)))) (q (q (q (w 0x36be0c585649a73 0x36c626b854f07b1 0x21fc22e804f0169 0xc72027c12902f6) (w 0x14dc591406180c2 0x13841e384d08253 0x293c4024db38a76 0x3c5418c210732)) (q (w 0x308627080150032 0x36d6226801507b1 0x1c12487c517121d 0x1b026dbc5d10b9a) (w 0x2343cf4db993f2 0x41c3944dbb8e5a 0x359a6dec08d010e 0x2b6c6de8735020e))) (q (q (w 0x2a026b3c13b026a 0x352c63a4dbd830e 0x352e281840298eb 0x27fe15382a913fd) (w 0xdfa6dfc11d01c9 0x2eb42b7437f9416 0x191c1bd85010432 0x370644c870c975b)) (q (w 0x252c3944dc391de 0x371e31c8c2c9b8b 0x14346e4c9f90c8e 0x371e31d8dc69b97) (w 0x223a6e6c9630721 0x2143e34dcf9432 0xc8c101823b176e 0x70c2d247c79a4e))))) (q (q (q (q (w 0x30aa5dbc76f0796 0x19d22a3c54d0a8e 0x97c10e454d85c2 0x22ea33ac1c9142e) (w 0xd246e048bb8646 0x349e1a08a230e42 0x70c009800d002e 0xc2c17787649ba3)) (q (w 0x265444280fd0e42 0x4c00680170a7a 0xa7c55087609ba7 0x11dc5f58b4307d6) (w 0x1dc2550c1c30382 0x343848aa11ba6 0x29643bd80170026 0x17846e889b50e1a))) (q (q (w 0x70c2d285a10762 0x1dd400b8013001a 0x70c00984569543 0x343ba870b1542) (w 0x317222bc0170026 0x67427485a9089a 0x20dc29085290ee2 0x28643b94aa18386)) (q (w 0x1c84184827b111e 0xd041bd825f1246 0x18b431486390cc2 0x1ddc4fc86470c92) (w 0x3400980170e1a 0x12bc27884c49ba3 0x1076210841c9ba7 0x1c0c3bd8a3918f9)))) (q (q (q (w 0x5c52e87610b5a 0x1ddc3778013001a 0x17343068d7098fb 0x1bdc50387649bab) (w 0x375438787730b5a 0x1b741bd8c7d18da 0xec46e9841d0de2 0x4c0e187750b52)) (q (w 0x281e3bb800d002e 0x5c1a186830e41 0x1a0e0e18013001a 0x3f4265855b1771) (w 0x1ddc12a8017177a 0x31f41c08439081e 0x107450383410d06 0x115422c8dd11ba6))) (q (q (w 0x70c38685a90762 0x3400b80130eea 0x35243904a078872 0x2a845dec3410692) (w 0x1c243ba81c3140e 0x3400b870b08ae 0x70c3b78cd50026 0x1442503c0130eea)) (q (w 0x213426a4aa1884a 0x137c25f88370a42 0x5c0068dc1001a 0x1c2c0e18d270026) (w 0x3356009800d002e 0x281a298c85b0a61 0x17343b9485b99aa 0x10ac20b4a078c1e)))))) (q (q (q (q (q (w 0x31f266ac5750ae2 0x26043088c6d0c72 0x11bc23387030b9a 0x5c2fb877b140e) (w 0x31f62f08013001a 0x31f43be8bbd1369 0x1c2422b885b0bc2 0x3400b870b0386)) (q (w 0x311a22bc7750026 0x1c0c3bd86f70576 0x3400b85ab0b5e 0x2d843b0485b8026) (w 0x183c1ce82bb08c6 0x2ef62e6890d0c22 0xd2c32284251979 0x18dc4778977068a))) (q (q (w 0x2ef43878a59136a 0x216c5db84eb0e06 0x1ddc009800d002e 0x4c00680170e16) (w 0x216e2f084570eea 0x296625e85010c91 0x1bdc5dec9cb0ec9 0x16ac2d787030ef6)) (q (w 0x1dd422b885b0b42 0x4c00680170386 0x1d842d8870e88af 0x18b438181cd1302) (w 0x39c3a782fd0602 0x216e009800d002e 0x16c437b81cd0ec9 0x15e44c085870e1e)))) (q (q (q (w 0x140425e8703073a 0x4c00680170c8e 0x1bec3244c7d89d6 0x1dec65ec5cd1582) (w 0x1c0c4e387610b62 0x216c63e862d0e9e 0x3400b845709d6 0x271c3a7485b8026)) (q (w 0x140437b86470c5a 0x12fc65f84bd0122 0x115c2c5870309d6 0x31f600680170026) (w 0x1d143b8851b02d1 0x20f40c181850316 0xa7c17183810e52 0x271c3b080910472))) (q (q (w 0x70c125874f0672 0x28842e6870f04aa 0x115c3858c7d073a 0x3400b81c10e06) (w 0xc8c4574d278026 0x73417787610e42 0x22be009800d002e 0xe742c38d270eca)) (q (w 0x115c381857918fa 0xf74009800d002e 0x22bc1804c7d90b6 0x39c3a7870305fa) (w 0x3400b885b18fa 0xb0a42dc3dd0026 0x60c2748185175a 0x1b3c3b8851106f6))))) (q (q (q (q (w 0x1484294864f06fa 0x17bc2f68a6b0dde 0x2ec44f189ab0bae 0x19146e984250e06) (w 0xee43bb863711de 0x1b3e00680170026 0x19410c82390ec1 0xa7c310846307d6)) (q (w 0x20fa10cc1c30382 0xd543588621860e 0x1af438f86d103f2 0x8641bd86830d8e) (w 0x172c2e685d70e1e 0x1b3c38683b90eee 0x26ac14285e10af2 0x3400b80131762))) (q (q (w 0x7244e28c4c8433 0x1bbc44786f10d72 0x18e45dd84c5088e 0x31b42c283a30c56) (w 0xa1410c8a210c8a 0x15e45d889ab1432 0x8663b983b90eee 0x32142748d9106f9)) (q (w 0x175c3778aa90ee2 0x19142808dd30ab2 0x28642c587770c8e 0xee469c84630af2) (w 0x18e455443558a42 0x2aa2341c58b0c6e 0xd546e985d714d6 0x34e434186470c8a)))) (q (q (q (w 0x28641dc858b0eee 0x2ec44d582850af2 0x1b3e63686c486ab 0x3a42c081d30cfe) (w 0xf940118d7711ba 0xfac022874f0f0a 0x162c2d9860706aa 0xa143bb83b90432)) (q (w 0x1c243b98bb11356 0x5c385845710b6 0x19da457c013001a 0x2f8435984c90962) (w 0x1d3c3c288af176a 0xfac1f28023008a 0xa14109860706aa 0x2ec44d585b70b66))) (q (q (w 0xee410c87730af2 0x1c2c3bb885b0e12 0x162c009800d002e 0x36c4442421988ae) (w 0x29621aac4df022e 0x1bb22d9c39d0b02 0x35c37a8007077e 0x15e43bb8a3509e6)) (q (w 0x2a9c1da83e4800f 0x17540038dc2877f 0x23740ea85b3121a 0x3438d84df05de) (w 0x2742003c013002e 0x271c51c89a90052 0x1bdc1bd83b111d2 0x45c45d834109ae)))))))))) (q (q (q (q (q (w 0x70c00387211446 0x3438d84df0eee 0x1d82003c013002e 0xc0439081cd1176) (w 0x4c00680170fba 0x13cc073800689e7 0x4c00b800d0e36 0x5c006870b08ae)) (q (w 0x1e3b287730026 0xc32279c441111d 0x19e40ec81f51456 0x16de3bb86c10d56) (w 0xc9a37ac6cd0585 0x1a2dec1350b7a 0x5b456840078432 0x1c0c5d58761064a))) (q (q (w 0x1c2c584df0336 0x21340098017001a 0x4c00680170e36 0x1c5978b1282db) (w 0x27e407485b68433 0x14343ee88dd0c0a 0x335a2dbc2ef1492 0x4c4394885b80ca)) (q (w 0x16dc3a280f7163a 0x1c241dc89ab03e6 0x86427484eb0ee2 0x5c5d58761064a) (w 0x66c1778013001a 0x2dca10cc773000e 0x2eec265862b0962 0x1d845a887090772)))) (q (q (q (w 0xc34597824f03de 0x1ddc009800d002e 0x5b410c80fd05de 0x1bda3a2c0070336) (w 0x5c3a283251a6a 0x3f41778013001a 0x5b6003816d0432 0x32e43b885b70035)) (q (w 0x2d443bd8bc1034e 0x1d841928d690122 0x1db438185791756 0x1c009800d002e) (w 0xf622dbc2ef165e 0x121420b4745889a 0x15c42ba85130a32 0x22ee28c8972915f))) (q (q (w 0x22bc2a08537082e 0x32bc44848af8cce 0x1c8400383210496 0x25ce00680170026) (w 0xc841af8caf0629 0x3400b816d0e42 0x1d9400381c30026 0x14ac2f6897682db)) (q (w 0x16dc3b249e382da 0x5c4f1870d16be 0x16de003800d0026 0xb843bd85e50c25) (w 0x70c0e08235053e 0x1994172839493c7 0xd042f281b10e1e 0x1bc1c48b4b0e52))))) (q (q (q (q (w 0xfac03289e30dee 0x1194009800d002e 0x2d7c0b685b7076a 0x2d3a4f1c765000e) (w 0x16dc1da85930c52 0x5b44f1877d0bda 0x1c6c42684d28b6f 0x3400b85210a5e)) (q (w 0x110451349e38026 0x17b40f78b4b0b2a 0x1c0c6ac884c9447 0x1d846b48b6b0ef6) (w 0x6d40b689731446 0x1db400385b70ee2 0x25ce0098017001a 0x13b44b988af0e19))) (q (q (w 0x16dc3b881b50eda 0x4c00b800d000e 0x14f45558cd492e7 0x15146994a2389c6) (w 0x1d3c10c80fd06ce 0x2d7c3338a230ede 0x1c2db8771036a 0xf6400b800d076a)) (q (w 0x5b421c897307ba 0x25da10cc58b0026 0x278c4bb4a238a5e 0x17b4511871b09c6) (w 0xf741ec82190efa 0x5c2db877112e6 0x10e42c58013001a 0x29bc3b9421982da)))) (q (q (w 0x1c8419286f702da 0x5c00382190642 0x1a0b6c00d0026 0x1d8c2d4421986ee) (w 0x2ec10982c087b3 0x1b2c2d083eb0b76 0x223c35e87750886 0x9fc2f08c6d041e)) (q (w 0x173430a860f1472 0x70c30385090a06 0x86423b83dd0eee 0x4c00680170e06) (w 0xb0623b8ac90ac2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1573027),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,8523301091694270054569),(27,7674732831760427630725),(39,537323407446474334105320423561),(44,113260906021007),(45,1035941177416278159),(48,896320791733518471),(57,2656412220204165152772),(59,7305671852795540676743),(65,109408320004134),(89,1040449175089963151),(94,2150185509078721687464053985058853),(110,391843405895991315),(112,1035941177416278183),(140,12282208403),(148,9445881507354026451127),(179,8228238752157111845004),(182,1335399),(199,2398355982999265624105),(207,58337681405932864185581713),(220,17614035657403322253988199937570127876),(221,10847144907794660253702),(222,1747412049991974916),(223,218259904036963),(235,15089670863666976956420),(236,10773348923201055662084),(237,153826075036896165053637276562008182194217),(239,11544101029),(240,94569275629700),(241,11275640964),(242,11544076420),(248,463926292795170823),(251,262460819745340580137078677510),(252,13503584177088541343790),(253,2150158273491089243907087965470759),(254,77380661375804226412142761),(260,127005875363990),(262,11073396786),(263,34156250045217882449068076),(264,1035927981531652230),(268,1335361),(276,126455716831369),(277,1040492),(280,314470321470447075264389660716),(291,1806001728584532012),(295,56630687752199),(297,56631426015279),(299,25994192765705135744663556),(300,102266259734690),(311,11275640973),(313,549711875151950660443690926132),(321,30239925592079),(323,990910679036272788),(328,5192891141994123632034088530215056),(330,56628540219439),(331,972883634733424790),(333,1040455223679312073),(342,35737148137504),(343,831924723608170158329017245737),(352,734148868178690121),(354,277330607695589446404865884176),(356,837766848812695697),(359,633898145016018457555637633181),(360,8892168410377017901201),(364,869296994543485073),(371,572010485164728400),(372,311994743918519647700338982956),(373,4685981954812607651913),(374,968375085693059220),(380,3726683693039764267029),(383,454892702778163205),(393,53330676416529),(408,999912927468421255),(409,104466222637213),(413,12886450332),(415,8117540225480609046564),(426,1035946125218472070),(427,869299743725289634),(428,106115691282594),(429,9445881489758484709533),(430,572024230469156911),(436,105015642783906),(438,140200551743650),(439,9408920467961177104544),(440,1148522920622260386),(442,9408879931164068249762),(447,2398355982998862823446),(450,328789163828887569),(452,463904850171043881),(455,463922444504735795),(457,77077913330981369382453405),(460,887298196832829572),(461,896305396087570564),(466,32039854985043498058162180),(471,112163609419908),(479,463924642991120452),(480,262474421489161483201370275844),(481,436884902143926289),(491,963883583378350214),(492,8523287566047081496656),(493,1035945575865442438),(511,1576329145255452749),(513,1837526928123871308),(515,923326993851793540),(517,67627347927078),(518,932334193106534532),(520,14899929238),(521,986377388634980484),(522,4685981958111276490793),(523,119860593524899),(526,51132458672198),(531,9887945740058032709636),(534,9445818464106941358256),(535,77379554463061318557016224),(546,38387453479846891496267846),(548,7933005284632488460420),(549,572019280922140745),(555,12886237286),(559,72544367756494956485935258),(570,53331481591825),(577,277330608876325199904686833680),(579,1085487370991116421),(595,17114341559),(597,1080987069898621072),(598,1040442027190591623),(601,1751951388109856789),(605,547234787033148138533122474120),(614,7416419872882146336821),(615,122608969900183),(633,262472003637472711597468532780),(634,6936696433977169444957),(642,436899197472735261),(645,2292174757820739149428851969622045),(648,32040076413534073967443996),(664,32040076422541273759072332),(675,1148540514956050484),(678,8892375584756775329955),(701,172882219891460233667199165023068495167492),(702,4501496501875354517541),(723,9408924972660920205478),(729,972858890151043109),(734,534855084150544473900553781396),(739,108311089848390),(740,98531217785703672605704233),(745,8032148673972105493696688813457449),(749,13429734148748914294828),(751,77077913376038257987813548),(760,906210496653181138927253831743),(761,13503584176538181550126),(762,77077913371520365246292130),(764,132506654990537),(766,1153061708514320577),(770,50581092057133),(773,2292187139034410029665606368034832),(780,508950742586228783),(782,101167352037439),(784,31133308234815862628343847),(785,62128782958640),(798,69826371084375),(806,47832917008403),(811,70126220505421030774808631),(825,213856219611140),(826,463926289976598566),(827,216055242866692),(828,218254266122244),(829,9408839379524223475862),(830,1751958533056086060),(831,222652312633348),(832,224851335888900),(833,304567103387636947822599307337),(834,145686498689028),(835,31133049948873632766033936),(836,3318025),(837,3350797),(839,3252501),(841,3318037),(842,3350805),(844,15089860038491833032708),(845,3350807),(846,3350811),(850,3910948459698194644998),(851,14315123785353289572356),(852,3219749),(853,3252517),(854,3285285),(856,463924644064911433),(858,3252519),(859,3285287),(861,3350823),(862,1769972931565568044),(863,1751958535203831884),(864,1783483730447679532),(865,1769972933713313868),(866,1819512527466643500),(867,1842030525603495980),(868,8188076123),(871,1819513630199496748),(875,69825297244231),(877,569517707998561919609278218388),(878,3252549),(879,3285317),(880,3318085),(883,2150187986168168849249794175631432),(884,3318087),(885,824250001340768304),(886,1806001730732277836),(887,1824016129241759820),(888,1783483732595425356),(889,1824007332880343058),(890,119687788433222472697184272),(891,756685010740740136),(893,118757188673605),(894,2990417),(895,3318111),(896,80273342496875),(897,80273342496868),(898,30225101070441715888963590),(900,900800198816596040),(901,864771401797632064),(902,1143994578694602878),(903,1080944183911415920),(904,277331515939669825596911108140),(908,201761591705604),(909,963850593599782998),(912,819735405523927094),(913,1035908187637710950),(914,1008886589873487968),(916,657604719426961424),(921,864791743903596608),(927,69824827506767),(930,1035942826683719814),(935,80273342496820),(941,6612318099878378303702498200322054),(947,55529901039657),(949,1085494518890438791),(956,391858250309730311),(962,3911164636328934670342),(969,14462814842529937571886),(974,972863841108107399),(981,131948576776265),(985,887309742778802308),(992,508966136890007569),(995,8560329682331811217570),(1002,55528894308372),(1005,1148541615004549255),(1006,3691421716),(1007,9408668240540165488790),(1008,92368977051688),(1009,508962288129409041),(1010,508962288129548305),(1011,1085491218744918185),(1012,1035937871297044532),(1013,14647138180724011745284),(1019,8302025743848468381841),(1026,72846304040972138493558980),(1032,360328107062009873),(1037,1148524020133838998),(1041,140200686051478),(1045,55617339782623201728381015),(1047,1044962120432017543),(1049,463922444504809545),(1050,463924093772251215),(1051,8523595838),(1052,423386197420032007),(1053,77077323026176458423279776),(1054,108313439240333),(1055,463922444504735766),(1056,277332120402588641210264829996),(1057,4685981958110806876222),(1058,123710025072692),(1059,51682885394454),(1060,34088551882774),(1061,1818839),(1062,10134519894),(1063,1013428127551529110),(1064,1013428675763421320),(1065,972883634733367432),(1066,60480052568134),(1067,65288783336623817888366632),(1068,14563213364),(1069,617046480163225617),(1070,119308286689320),(1071,77077323035185857238147232),(1072,1148541614803321025),(1073,14563409992),(1074,972859991340531764),(1075,1148519072331514006),(1076,9408663724294946341006),(1077,140200082071702),(1078,119309897105472),(1079,101709120978984),(1080,1040450275608436886),(1081,123709555400854),(1082,574473998380395573308752715798),(1083,101167351906367),(1084,572024229194113079),(1085,105563921317916),(1086,3210107297282891235332),(1087,855770251199168654),(1088,140754603065537),(1089,869296994543542434),(1090,14899929271),(1091,9445818456959310438560),(1092,30240126828564),(1093,106115287646248),(1094,101709120962600),(1095,32039854985043497118449708),(1096,869295895434592406),(1097,1153061705292906672),(1098,454903698095841285),(1099,105015239254048),(1100,2089175),(1101,972863841242349704),(1102,9999646748),(1103,101716167409716),(1104,101708449873960),(1105,1842001935952134150),(1106,77077913371508819166044296),(1107,972895730502123655),(1108,9445818464105330507885),(1109,88517129011252),(1110,963858837386477632),(1111,77077323008153812569710752),(1112,8302007697010540576904),(1113,69825498669118),(1114,7010483406423381401742),(1115,1153061707440652496),(1116,1143997327339405366),(1117,9445746394416463552672),(1118,936835043887792261),(1119,1085478024068276390),(1120,1040445326731427912),(1121,8188076061),(1122,1004420927826411592),(1123,7584129116),(1124,972890232944042132),(1125,972888030498160785),(1126,7969898764533436170385),(1127,123709555400902),(1128,7969822190145429897349),(1129,42207532655818064223487422742362464392),(1130,628941247698974383220416757902),(1131,1652879343401680972),(1132,277332120402588647808677019694),(1133,17614360193288141120020833650325110788),(1134,3691421732),(1135,1463728159052120140),(1136,67627213692964),(1137,572010484829143110),(1138,1013428675763691656),(1139,34088551882790),(1140,463926291520200745),(1141,454892702644117542),(1142,3800452665382795665449),(1143,1040476),(1144,67627347927110),(1145,131953610039350),(1146,633898146676441616215547707565),(1147,9445818464106941382860),(1148,8188207149),(1149,572024230469156913),(1150,9445602261634255175837),(1151,508960090515578897),(1152,314473646348514927369418973228),(1153,67076383940677),(1154,53881573171255),(1155,508960089106333704),(1156,508960089106333764),(1157,9445881489758484299828),(1158,7248584772),(1159,17114554525),(1160,22542538678277),(1161,67404108418090684514402440),(1162,26391030702085),(1163,900799097895395409),(1164,69825297104947),(1165,70126220757660545743331415),(1166,30240126844950),(1167,391851654179504150),(1168,47833453846550),(1169,140203706269879),(1170,454892702174330888),(1171,990895282853224595),(1172,62870636653085369849487502),(1173,753715),(1174,6174449684),(1175,83016819294246),(1176,72845455256526777146785932),(1177,9371909852130196578344),(1178,86321730322579),(1179,10537320595),(1180,140203706269883),(1181,8523260544995784310824),(1182,8254824468),(1183,38387490413869084560539692),(1184,828750302299619351),(1185,8117553784115428565140),(1186,67077793423452),(1187,105565801250971),(1188,1080990362929848372),(1189,35736879628305),(1190,67626274054214),(1191,17114267831),(1192,7181320242),(1193,60480052420678),(1194,495452589698629654),(1195,1148531716178313370),(1196,572024230469492830),(1197,569520428081633533429688893576),(1198,77077544288009656045191330),(1199,1013430327178879174),(1200,463922444504735782),(1201,869298643609600157),(1202,17114603713),(1203,60480052568102),(1204,7342632904284024488068),(1205,574469467639091002962252726404),(1206,56630419439654),(1207,972878685790273671),(1208,633883637574137181230851162269),(1210,9445746394416664543327),(1211,8523726942),(1212,77380144799411771631329440),(1213,9445746394417134698656),(1214,8486358059002946265256),(1215,7969898764533436227717),(1216,8188207205),(1217,140203907727553),(1218,972878685320429701),(1219,118760410349661),(1220,990910675210543237),(1221,8781474434586324025489),(1222,114912388489348),(1223,9408924972109151125670),(1224,633883637721715641268445642897),(1225,1148524020201087142),(1226,123709958054038),(1227,508946894630821896),(1228,436889300593090577),(1229,549700692145365843807141281937),(1230,62129655373895),(1231,123314344747337198741340236),(1232,140202632265839),(1233,1080943079768596521),(1234,77378373727311667563593878),(1235,508966136420106257),(1236,56631627399206),(1237,463926292795432998),(1238,72846304040972138493558920),(1239,8855337954475728314409),(1240,1080943082117406761),(1241,106115221610662),(1242,8523726910),(1243,72846304040972138493051015),(1244,9445881505698315427862),(1245,77380661294707545201705110),(1246,9408924968811891458255),(1247,824241753930367028),(1248,100615448461364),(1249,69826572509278),(1250,1787976884513071108),(1251,55528894382121),(1252,77380661164109754017374368),(1253,62129185398825),(1254,62129185718308),(1255,508960089106317320),(1256,262474420123940274566078980100),(1257,29140078370836),(1258,495452590638030889),(1259,62126769381408),(1260,118207835963539),(1261,418870503634346005),(1262,572010485097168925),(1263,106115690905654),(1264,3800421132488084480022),(1266,1004420928095387712),(1267,391843407506776071),(1268,1144034165945630846),(1269,779215654804922503),(1270,7584178256),(1271,62129185767492),(1272,107),(1273,8523751525),(1274,1148548761762930871),(1275,876636),(1276,753723),(1277,140203706269889),(1278,69827176046639),(1279,2150158271677774314972788417765423),(1280,127008492937417),(1281,3726584616046985289734),(1282,122060220735638),(1283,89617781866576),(1284,490917101146767368),(1285,30239858483222),(1286,247725470584791078),(1287,1148550409084174481),(1288,6778658893),(1289,56631425687559),(1290,56631627227183),(1291,59380540940324),(1292,55531914502217),(1293,454917440850272261),(1294,53332622925904),(1295,77380661380308928101482672),(1296,59380540940356),(1297,69826371051599),(1298,8523702366),(1300,69825297129531),(1302,7305658333200229924999),(1303,32040297805993104481304652),(1304,8188108845),(1305,69823350923296),(1306,4021845122763840700453),(1307,436892599463755784),(1308,6778396717),(1309,30226798351064124178899015),(1310,119860593524836),(1311,6174416941),(1312,9408879932265995960510),(1313,127008023060630),(1314,972895723387936791),(1315,140203907596481),(1316,454892702778236933),(1317,968356942811529316),(1318,104465886789671),(1319,65894390187793823386845316),(1320,277331515939669833294834925612),(1321,140200082071718),(1322,9408924972108614082722),(1323,753755),(1325,1148550411634417830),(1326,14905446628855839596585),(1327,1085495069048758447),(1328,981902380337037398),(1329,38085074311363111413989420),(1330,1148550411701772486),(1331,972895730301067399),(1332,972895730502393991),(1333,2576128491365168170659189591752748),(1334,454903699236519941),(1335,463926292258414633),(1336,454893802491289620),(1337,72846045768535756489457800),(1338,7969862735186661392532),(1339,14942434715138039472204),(1340,906210194089666827543604756526),(1341,62129185620016),(1342,1148539964663324862),(1343,8855446076609772716231),(1344,53332622442525),(1345,1080983771162443888),(1346,7248511067),(1347,118761685901510),(1348,118761685901513),(1349,262473513614020486333089488900),(1350,65289669010057028514799751),(1351,1459217411391135748),(1352,4685981960860659916841),(1353,9371914346387263750270),(1354,52292129844532700460974216),(1355,1148550411701723343),(1356,66498484090639526938181777),(1357,8892267488468502978700),(1358,792721505079361671),(1359,2990405),(1360,32947139726638968994381852),(1361,463906499438460975),(1362,463901001544548359),(1364,38217860739756093822885803305158148169),(1366,968356942006222948),(1367,753747),(1368,126112335646474244),(1369,1801469539305799686),(1370,77379554490087314904653984),(1371,9445746394416597770400),(1372,8302021209458690121872),(1373,69826572509246),(1374,1035950524204638342),(1375,92369111253032),(1376,7584129092),(1377,55617339782617703767531593),(1378,1843415),(1379,122060287959223),(1380,508960090515644448),(1381,7010550965915685666961),(1382,118761685827767),(1383,508966138030718993),(1384,8486475169636828758150),(1385,972878685320315015),(1386,118759605018759),(1387,508963389319012425),(1388,247727118442708998),(1389,972878685320413319),(1390,1148550409084141744),(1391,3556933651),(1392,66498484090646673965162644),(1393,752157769398411337),(1394,2150190451166623586725043672072196),(1395,9445818464107209556049),(1396,62129320009796),(1397,1319612970976264268),(1398,436899747497435168),(1399,53332421566496),(1400,50581897322528),(1401,77380144799411771631280288),(1402,391858252457369607),(1403,990910678767476869),(1404,8302034753247350751377),(1405,292763115857379348),(1406,1148545463832142025),(1407,1153061708514517214),(1408,8302034753247350358097),(1409,119687567144360528807575596),(1410,75321446023236),(1411,9445881516150522241214),(1412,1148550411231887568),(1413,65287897892914875356201028),(1414,68010194893606654997430422),(1415,10847144930335655264275),(1416,972883634733367444),(1417,972883633726734484),(1418,905324691513852052),(1419,75319768064038),(1420,118761685901462),(1421,2679079),(1422,828755250236260497),(1423,1153061708514517182),(1424,131398552535110),(1425,1153061707239137463),(1426,391853304319385607),(1427,122060287959175),(1428,3959857188),(1429,9445881507354093748381),(1430,572010484829003831),(1431,9999654962),(1432,9445881507354093682848),(1433,35737349365777),(1434,9445818456959042052256),(1435,8302025743848468717728),(1436,69823350890544),(1437,1153061706366836926),(1438,9445746397715736690881),(1439,8302034753247350751389),(1440,571992890495377430),(1441,508967236401635369),(1442,62871706577752443885592712),(1443,72845344589573134576918664),(1444,9999671349),(1445,495452588557656105),(1446,53330676531229),(1447,572024229798355023),(1448,905324691513933972),(1449,100616455241791),(1450,972888032779878533),(1451,72846340934460285912645768),(1452,7969898764534979756167),(1453,140200014823574),(1454,12818325552),(1456,8560262142083443753129),(1457,1040432681274646678),(1458,1013428675763691668),(1459,11878801470),(1460,37389040621142280755301784150730752040),(1462,9408663718793965224006),(1463,69822882502617717389164677),(1464,423386197419933718),(1465,302089409625085258664679456774),(1466,314468809833471633321831620652),(1467,88859848225856477404135430),(1468,549501282114150470),(1469,76773578668005391076409398),(1470,423386197889835030),(1471,314468810017979606455237853228),(1472,243207025671061508),(1473,7600927857562304512143),(1474,680100174420918345),(1475,8523620381),(1476,2150175605558518084894544191930412),(1477,12886450351),(1478,391858251249369095),(1479,9408852910117402279988),(1480,1810559),(1481,101167352062087),(1482,127008023060663),(1483,490936345016475718),(1484,69826371133527),(1485,14899929286),(1486,436899746289295377),(1487,999920074294010003),(1488,9445746396616225054880),(1489,4685909895568966672416),(1490,7969862727490079981701),(1491,127008023060627),(1492,9445818456959444779153),(1493,55529028624425),(1495,495452590436966473),(1496,495452590638293065),(1497,9445818456959444811977),(1498,10846928735012546469897),(1499,1044962120633180246),(1500,38085074460002242498510924),(1501,463918595878494230),(1502,89617781792809),(1503,47832447107091),(1504,1013416031379685512),(1505,436899746758762513),(1506,53331213131793),(1507,7248551965),(1508,633902377325933420680353144854),(1509,828755250907349127),(1510,7584129060),(1511,123155436830816),(1512,905329640322965652),(1513,1080973868241920017),(1514,118209849221256),(1515,869295344739205270),(1516,62127776063527),(1517,53332622811168),(1518,30829305680793252013326340),(1519,32038674249289996760563716),(1521,152464114477142015958780081212151097073710),(1522,11745403012),(1523,6789194545579271716903),(1524,17046405140),(1525,508967237542551600),(1526,1008926177124515936),(1527,18777495598732707600222072007502741510),(1528,436896997912944708),(1529,53332622712861),(1530,495452587550908438),(1531,572013781216305199),(1532,572013783632502857),(1533,423386199232208969),(1534,572004986935435337),(1535,55528894382125),(1536,14610298741271156154444),(1537,906210496653181138926179983422),(1538,14765596805),(1539,8117540284314414530693),(1540,262470492037476332243771645996),(1541,130857387474983),(1542,508966136890007593),(1543,69825498636350),(1544,14905446628856175190060),(1545,963883583378350217),(1546,8523210791),(1547,549493036447842323),(1548,2150173131189928839054456491794476),(1549,981897982156128310),(1550,104465954168871),(1551,454892702644117512),(1552,4564081967666118052877509807964262),(1553,1157565304919687264),(1554,118209849516198),(1555,972878685320405128),(1556,391858251249393671),(1557,119860593524788),(1558,4169455102501000265774),(1559,508946894765039623),(1560,8032114009533835648090066039087132),(1561,463901001410486280),(1562,262462935513112367475948830724),(1563,1013416031379587205),(1564,9408663730893022838934),(1565,360328107061862407),(1566,463918595744276548),(1567,8523710556),(1568,14832099436),(1569,2251617368974197336859888805330988),(1570,4462608015089444886276357976465556),(1571,62129789771824),(1572,981897982156013608),(1573,7969880749585170858117),(1574,88859848212345678522023959),(1575,51682885427219),(1576,8254824484),(1577,247607655189279776114624053254),(1578,454899299512557576),(1579,6174449700),(1580,11878801440),(1581,10805313564),(1582,8302034751047790231679),(1583,69826370871355),(1584,8302034753246813823136),(1585,4058770141607484596265),(1586,1013431976714641553),(1587,283753167957860360),(1588,262460819782225059435908317188),(1589,7248535643),(1590,884795),(1591,32644908244705466659487788),(1592,56631627382820),(1593,29140413947945),(1594,3468379714419549061124),(1595,15101255863),(1596,62126769553453),(1597,14647106647829904506884),(1599,262474118076930293647676858374),(1600,67077793497165),(1601,108308271325257),(1602,14905541226988472623148),(1603,10804756496),(1604,92369781587996),(1605,508946893221715985),(1606,7416347802642181832744),(1607,62129185521700),(1608,1008892638194090080),(1609,34730280319139297086324912641604296846),(1610,2150190464163867563800248505999404),(1611,981897982155915292),(1612,7969822188494753136694),(1613,707150362641989684),(1614,10847144917140509089798),(1615,8191340761509778399382),(1616,59926940893229),(1617,7969714098256210960517),(1618,69827176177711),(1619,140200484135007),(1620,7584194612),(1621,490934695480574020),(1622,58337681405931764137042065),(1623,10134519862),(1624,9371707179704289099902),(1625,83022121566308),(1626,8264789916149140955165),(1627,495452590436704303),(1629,10134519860),(1630,118757188837477),(1631,574473699433001609407595872390),(1632,752156666665181192),(1633,77077839584549018143350918),(1634,139648111247486),(1635,65289669037080275546398856),(1636,77380144799410672119685280),(1637,8117553768722064375948),(1638,77378373727307819205804189),(1639,10884056438381826728012),(1640,144296839372839969541017827015458459811863),(1641,62871780477327526306513041),(1643,436889300727111688),(1644,1148540514217672758),(1645,508946894631018513),(1646,486447590205202473),(1647,4169401049959085973521),(1648,1085494517682479270),(1649,981897982156275784),(1650,828762948294164630),(1651,972878686864015496),(1652,9408843893572164190248),(1653,314468809833471633321965903916),(1654,262470492037476325645896499244),(1655,328789163828887559),(1656,3431418694817707868166),(1657,1148540515157377076),(1658,1148541615004549172),(1659,15089945617330784911409),(1660,9408668240540165521570),(1661,77077544224957611994587298),(1662,9408920465212465315952),(1663,8523301086194295775367),(1664,990910678431998085),(1665,572024230469181487),(1666,8191286718314249896081),(1667,8301967182756507205777),(1668,62568921720526574835605640),(1669,62127776047141),(1670,860289795288826018),(1671,140202699489332),(1672,3959857172),(1673,8523143429417253658646),(1674,1040446426780844198),(1675,1747451636101980164),(1676,14905541226988472442912),(1677,12818325536),(1678,140202632208495),(1679,51683154124822),(1680,69825095983126),(1681,571987392802971689),(1682,756683909819277361),(1684,14942101406429315383300),(1685,7969862735186661392520),(1686,123155302629472),(1687,7674566190327542120583),(1688,131951395651696),(1691,463901001746030614),(1692,463918595811434566),(1693,9445881516150925041883),(1694,3800484190580187258921),(1695,454917443333464069),(1696,1153045214430617793),(1697,97315973308454),(1698,122106193731488467680346156),(1699,436891499951816733),(1701,15053020599040051101772),(1702,9445602264933259935889),(1703,4685981958111276752969),(1704,38085258972461381534007340),(1705,279806488733480985624790360096),(1706,1076416942569087049),(1707,418863904819781661),(1708,508963389520404559),(1709,2150190464164125894784522895564855),(1710,120960776175773),(1711,106115221610646),(1712,12953510038),(1713,178671847522308),(1714,69822771817639228533178503),(1715,7969822190144825393168),(1717,418865005472260125),(1718,81923415261236),(1719,544758906069052577858347663492),(1720,11953940563712092479558),(1721,118780872779649556926545964),(1722,2150183035314890539879303909810246),(1724,9371603594714238976126),(1725,59380405968901),(1726,120959769542813),(1727,1013402285940146216),(1728,127006345191559),(1729,9445818456959310438593),(1730,1004359347591520278),(1731,144296839149654226065747922369909220327428),(1732,9371959392279074947126),(1733,4058747614811174461495),(1734,869295344739074087),(1735,8781695141207252517064),(1737,126113435359428612),(1738,9371765736939972976680),(1739,69825297080375),(1740,252570296601175567708568535080),(1741,1148541614467653830),(1742,1148550411634352311),(1743,569514685130579030131716055190),(1744,123709958054086),(1745,7181492262),(1746,4501514510226281676846),(1747,262471398731841019023376564228),(1748,1013430327178821792),(1749,262473513614020486333089488917),(1750,13429734148748914237484),(1751,436900846270685201),(1753,123709488226505),(1754,8486484173537817460935),(1755,34156176033039613593534470),(1756,1783483732729380908),(1757,75321378766864),(1758,53332622417937),(1759,968374535534575763),(1762,44131105681782115425132576),(1763,554004883889045550),(1764,508966687451234350),(1765,4169455106349290864669),(1766,633883637795502612615481524381),(1767,2150185511497016057566527761006636),(1770,97927160843879767234625585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508842,get4 s2508842 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508842 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148410c89fb0ed1 0x11dc30782c10bc2 0x142463742198b9a 0x17346358777187e) (w 0x4c00680170e06 0x16dc10c877c8b6f 0x183c51c844704fe 0x5c38185cd0c2a)) (q (w 0xb0423b8013001a 0x1bdc5de87028433 0x1c0b68775005a 0x8643b682550496) (w 0xb60098017001a 0x12f210cc5031509 0x68c4bd424b8a36 0xb06268874504ab))) (q (q (w 0x15c2268c51b1655 0xe7456045b78a26 0xd2447d8b388b77 0x26043b946cb8c6e) (w 0x22ba3a2c77d0c6e 0x144c20b476389ce 0x68c59847698a32 0x12dc2ba476d8cce)) (q (w 0x199c3b687690a82 0x113468a476d8346 0x178450347778386 0x118c3bb83d70b52) (w 0x1d8c0b687750eda 0xb43b881c30346 0x1d140038013097e 0x1d8e0d187628edb)))) (q (q (q (w 0xb06333853d0581 0xb041e8876910c1 0x14f46d084db0ec6 0x5c006876d0e36) (w 0xb43b880070026 0xb064c08702805b 0x233a016c02d0e89 0x1404323474589c6)) (q (w 0xe6c08884d68ec7 0x13623b6c4df005a 0x136625f839b109a 0x223a3bbc0e7130d) (w 0x22be28485030a4e 0x18542b3856504fe 0x74c62848cf8c1e 0x13ac67148fb91f2))) (q (q (w 0xb4203840d0826 0x39c49e898092e7 0x7f633381fc92f7 0x1c0c4b9897b0979) (w 0x2d424b9c02d0732 0x1c0a4bdc325034e 0x25cc2808987918e 0x31ac26249738e9e)) (q (w 0x13a46ae49e3895e 0x140c2838bed192e 0x148c2b04a078a02 0x251451e4a2788ee) (w 0x10341cc8639140e 0x28ae0168413080e 0x2fea125c4e90495 0x9fc467888f0ab6))))) (q (q (q (q (w 0x1614307861503a6 0x2fb438184770a12 0x28ac38084bd09d2 0x190431d862b0c52) (w 0x261c280874f0582 0x10343b68a6112e6 0xb41cc8413080e 0xb04316874f165e)) (q (w 0x19061918b928583 0xcc62a1819d0661 0x2c9a29dc53b164d 0x6d442f48cf8a6a) (w 0x261e3318afe90bf 0x25da515c62b0991 0x1c6a311c6230bd2 0x1c6a52cc1090226))) (q (q (w 0x1342542c07b010a 0x34ba268c66309d2 0x24ac4e3407980f2 0x2aae0c5894a954f) (w 0x2c9e246849913d1 0x158c23a85270805 0x18ec15982a70d8e 0x1d0c32383810c72)) (q (w 0x60c0cd81990fb2 0x1e5a595c50d105a 0x2a9c27587d91626 0x2e42ed87fb0702) (w 0x43c213847d08f2 0x30a409f87c502a6 0x1c4c33c869d0d16 0x107c3778c010806)))) (q (q (q (w 0x18ac4fc882d0ace 0x315c13086470c72 0x2fa407480eb0c92 0x1e5a05cc5270a1a) (w 0x2c745bd81e7162e 0x277c0878321062a 0x300433c8c290f8a 0x207a589c7d9105a)) (q (w 0x18ac5958b130baa 0x3a407586490c8e 0x61c3a1850d17d2 0x325205cc0b90312) (w 0x209c41a881f0baa 0x18e431589f9105a 0x192462b82610c8e 0x73440f48358a1a))) (q (q (w 0x2e42624b138f2e 0x20d440f85d50782 0x18e4315882d104e 0x3ac07486490c8e) (w 0x2e62868be901ce 0x30043728bf10eb5 0x2e3433c86770de2 0x20c42d687c70f8a)) (q (w 0x1df42e685810baa 0x207c2c581c5105a 0x3ac0748b130172 0x2fa4316862b0c72) (w 0x14343238c570c92 0x9f41a188ae8173 0xe041be85670aca 0x2c3c6678c4e8783)))))) (q (q (q (q (q (w 0x1d6e66281348dcb 0x1df623685090acd 0x315a3e3c1a3156d 0xf468048358a02) (w 0xb361668962915f 0x4cc06380f11af1 0x152426a4b138332 0x2c7615d837a962f)) (q (w 0x331409c8cb10269 0x3e4018813a9657 0x2a4a595c19d1656 0x2f3440f4a938236) (w 0x20d44574b319062 0x36d259cc4e9038a 0x15c42ba85130a32 0x147428b800e96bf))) (q (q (w 0x20d641a87ae96d7 0x137c4574b93838a 0x209a5c9c1e31726 0x207c0e2887118e2) (w 0x22c5894871873a 0x59c3af8dbd0e86 0x794290826504da 0xebc25c843109aa)) (q (w 0xf4439881510e2 0xf626f803d1526 0x7143d780e70601 0xf65c9803d02cf) (w 0x165c42a828505d1 0x20d425e42e98af2 0xf601e81c502ce 0xf225cc5191991)))) (q (q (q (w 0x23743d7403d89be 0x21c612f8380906b 0x2122439c5030ac5 0x267c2b14a938682) (w 0x1c6638c81f8933f 0x298a589c5d10c91 0x13a45954b9384fa 0x5040b04bad902a)) (q (w 0x2e7e0c88b9e977b 0xbc41be8a311725 0xbec46e83810c5a 0x71441687af103e) (w 0x22e419181309727 0xce245cc8350f8a 0x5840b4832f04da 0x2f825f4c26f17c3))) (q (q (w 0xd407b818306ee 0x2f642918c2c97c3 0x118c10e8561181a 0x2b441880c90576) (w 0x62c21c874314e6 0x145c4fc881513d2 0x2f84280851b0a3a 0x60c0e28031006a)) (q (w 0xf440481e30f2e 0xc40f14be19726 0x99401a80a497f7 0x2c9c05680cd0192) (w 0x2c9e28c851313d2 0x9bc0f080a71529 0x331409980f10e1a 0x13a45fd8b27115e))))) (q (q (q (q (w 0x6140c48743102a 0x2e4c0c18be10ebe 0x205441a8d8883c3 0x1d7c0c281890e86) (w 0x71445c426f838a 0x20d613780f70306 0x251e0b0894702d1 0xddc41a803503ba)) (q (w 0x20d613780f70306 0x1d0c01a8a731661 0x20544f4818b1172 0x20d428d851d0a2e) (w 0x9bc07b8183038a 0x1d0c0c58bac806b 0x78401a822f0116 0xe45d240359726))) (q (q (w 0x13a41928b2a8073 0x1f120f0c0350fb2 0x714087822f91ba 0x2f5c117426f8f5e) (w 0x9bc0988225038a 0x2e43af80f7034e 0xc940f088150f5e 0xd43ec803d1012)) (q (w 0x8bc3d741e183c6 0x78401881310642 0x78601a87d9038a 0x1ebc07b80b90ebd) (w 0x2dea01ec03d1012 0xc446e87c50642 0xd43ec81c5198a 0xf40f087af007a)))) (q (q (q (w 0xd43ec819b102a 0x1d6c190822e8063 0x2ce40da84e9038a 0x1f6401887af02ce) (w 0x369c52b4031806a 0x24bc09940358de2 0xe9a01ec065042e 0xf2c40240b98836)) (q (w 0x78607b824a82cf 0x2354469828d1459 0x146c6304225814e 0x92e1a4837c845f) (w 0x135a137c07d0e9d 0x103c28f428d8216 0x295c378441b880a 0x35843cc475b8a1a))) (q (q (w 0x2fcc07e81010f36 0x25241ac3bb0996 0x4fc0a9864904c6 0x1574201869d0d16) (w 0x2f1433c88350a46 0x11943ad850d13f2 0x4fc0aa40958f52 0x100c01380250d3a)) (q (w 0x961d18bf10b0e 0x1a0c3328aff0f4d 0x62429085270f36 0x143430385670ac2) (w 0x1ea401280948b0f 0x55c06a8152804b 0x3645c08154812b 0x2542ae87eb189e))))))) (q (q (q (q (q (q (w 0x940018005084e 0x11943ad84030d16 0x175c2e687ad0b0e 0x192431486390baa) (w 0x2f143d789f90c8e 0x14343d287a911de 0x2562948562804b 0x35652783c7001d)) (q (w 0x13e4227842b1855 0x5562898c2a81b3 0x55e24c848d1855 0x196a1e3c0f50265) (w 0x146461542918522 0x454085874e8b0f 0x122466388bc8d07 0x123c615475b810e))) (q (q (w 0x20d62148c2a8fd7 0x22e624584971855 0x1fa42f0849d11ed 0x1e943d389a912ce) (w 0x1e7c2908af291a7 0x1cb246acbaf12ee 0x1274251879f1022 0x17842c888f708c6)) (q (w 0x1dfc25c88d311aa 0x13a43d387a50af2 0x234e2e68a909023 0x1dfc3d288110f5a) (w 0x1912408c1a30f4e 0xb8431b86270b96 0x25bc3a746279022 0x13a4613823d01f2)))) (q (q (q (w 0xfac032888d1782 0x118c24e879f0fd2 0xb8410983770c4e 0x114c05a46279022) (w 0x14840be817b00ae 0xb7c441832f12ee 0x1d941ca8391058e 0xcbe109888a80af)) (q (w 0x25da441cb910ae5 0xcbc02b88830a42 0x189c4a489b50682 0x1e9202bc1a31022) (w 0x19a431b87ad1302 0xf54533405780ae 0x1f40788972865f 0x1e7c09c8985026a))) (q (q (w 0x20466e486488c4f 0x15d2441c96304f2 0x2724666488b9676 0x150461548d5834e) (w 0x30aa497c4f90a32 0xac430a496f8936 0x25c4166899092e7 0x26465998748859b)) (q (w 0x1a0a4e4c89d0261 0xfc41d74683980a 0x1fa21f8c4bd0852 0x8cc11683eb0b46) (w 0x1214226879f0126 0x118c0ab8c2b08a2 0x144c03280110016 0x4d409983f10856))))) (q (q (q (q (w 0x3c4005819d1976 0x5240a0851e8017 0x1d43a78cbb02f2 0x36405f8081018a) (w 0x62c3cd40bf8856 0x8b60c58566818b 0x158429489fb0f5d 0x1cb42b3818b0f36)) (q (w 0x114424284890f46 0x10ac28084631856 0x8ce06c8a010f42 0x19842f08ca90c1d) (w 0x158429487af06ce 0x1d242b381890f36 0x8cc28985170f46 0x14042318a010f42))) (q (q (w 0x552119c7ad01b2 0xadc6e741558856 0x18a431c863b0556 0x1e942e689450c2a) (w 0x1cb421c84630f52 0x1eb42808155091a 0x5e20aac2330f3e 0x69404b815b1976)) (q (w 0xb6433886588557 0x1ebc49c82ab018e 0x1e7c280876505d6 0x2fc22984510f46) (w 0x129420d84ab034a 0x364215823302aa 0x2e6c3d042b78f5a 0x3640aa8a7f056e)))) (q (q (q (w 0x22e20aac2330856 0xade0aa82338a26 0x212a45cc66515fd 0x6243cd484b81b2) (w 0x22e628b87491172 0x123c52380c50e59 0x14a43d788b91856 0x212c3d085670ac2)) (q (w 0x10ac06c850108c6 0x31615b87a302aa 0x1eba0aac45f0cc1 0x24ac18642b791de) (w 0x25fa22fc88d03de 0x117c0cf84ab09d6 0x1e6c3b287991976 0x50c49180fd0306))) (q (q (w 0x220c1b3817f02fa 0x10e422884530306 0x145c3d18c2b0ace 0x140423187650a36) (w 0x1e9c303842b01b2 0xdba0cfc79b018a 0x181c28085670306 0x30ac1b38b3a88bf)) (q (w 0x1e6c215856b0a26 0x60c1b381548957 0x1e8c28f856709f6 0x118c3cd819f0956) (w 0x31421580d90a02 0x76c5a141558c0e 0x31e43438d5b053e 0xaac1a0879f018e)))))) (q (q (q (q (q (w 0x30ac2298b3b0912 0x1cb43a4890f017e 0x8b433881830312 0x1ea42ab85670ac2) (w 0x1e8421580d908c6 0x27e41bb86071096 0x1e6428080c50f4e 0xafc4c840bf82aa)) (q (w 0x146c28981570e5a 0x2fe0aa80bf0f46 0x144c61584510cb1 0x55621580d90ad6) (w 0x2fc0aa845f0f45 0x2fe06280d908c6 0x1cb43a4890f0fd5 0x118c2b3818b0312))) (q (q (w 0x2fc3d6842b0a02 0x3f45fa888c82ab 0xe54591817b0f32 0x30ac2f0861709f6) (w 0xd9c3328b3b0cbe 0x159c0aa81830f36 0x2fc3d682330f46 0x10ac06c850108c6)) (q (w 0x140415b80c50f4e 0x3161a48652817f 0x35c206cc5cd1819 0x32a432441558dba) (w 0x127c3e0872c833f 0x8b6636820e83b7 0x1e9439685cd0f81 0x75a119c463093e)))) (q (q (q (w 0x18540158403056a 0x288450c8ad701b2 0x1e942bc85cd142e 0x13bc23187a901b3) (w 0x1e920ebc2330f3e 0x1d246be839d15d2 0x75c3d184a50a1a 0x102420780bf033e)) (q (w 0xe74486419f8c0e 0x38c20980f9097a 0x129426d8995119e 0x1e9427f8a010b9a) (w 0x103c05f87650a8e 0x1c20ebc6070812 0xf941f580230d0a 0x81403b83b10557))) (q (q (w 0x1e6419382bb01ba 0xd041b980e706f6 0x2b54053817f0266 0x13a40d98075021a) (w 0x10405b813d06ee 0x129405f84ff08c6 0x1024303840f0952 0x1de0eb87a10f3e)) (q (w 0x3e425e85bb0f49 0x1dc274800b0826 0x10242078765094a 0x1e9c30381d70f42) (w 0xe02005c0bf033e 0x143432485670c1a 0x16c45b040778312 0x4f65098aa481bb))))) (q (q (q (q (w 0x1d3a0cfc1111195 0x2b461541d781e2 0xade2f88654840b 0x1194328844307c9) (w 0x22745e544438a56 0x11463a48325034e 0x1e8222fc89d16a1 0x11462288025804a)) (q (w 0x2164252ccbb0271 0x1ec192800908a2 0x45426f813888a3 0x15d405f85708957) (w 0x1e8c27484a489b7 0xc9400484ab08a2 0x20da228c19b00f6 0xf5426b44a58682))) (q (q (w 0x47608e831a87ab 0x281407284fd01a9 0xea43b28683051a 0x229a06ac4dd097a) (w 0xa363cf812109ba 0x2192255c0f91311 0x137c25f81111722 0x147e15c899089fb)) (q (w 0x1d3c07884fd01a9 0x3563cf828d010e 0xe7426b83b107d1 0x15426b428d897a) (w 0xa34078874f0a57 0x137c06a84fd0956 0x136a06ac11100ca 0x12ae29e828d8cce)))) (q (q (q (w 0x137c25f864b10c9 0x3dc45844fd8222 0x1d2444e889a8a8f 0x44406a8b870b77) (w 0x35627e87af09be 0x35606a8ac50f45 0x12f227ec14713b1 0x94c32945f19722)) (q (w 0x1a0e33484b88c1b 0xfa342c9f30f59 0x145c66547c183ba 0x1d3c3e082588fd7) (w 0x31c21480a70156 0x5840a182c9019e 0x31e04e87650326 0xe04164c25f0455))) (q (q (w 0x6b60d6856e8f83 0xf0a2c3c5130b0d 0xf3c6b243c38692 0x10ec69c484b80fa) (w 0x220e2948ba290cb 0x226e19682671a19 0x229e25784b117dd 0x22c647c862d18e5)) (q (w 0x5da03cc49500f1 0x12560a1831d00b2 0x16046d68a9f0171 0x2aa245cc02b04c2) (w 0x18bc62649238b16 0x29f2495c4cb098a 0x10da1ebc3d708aa 0x20ba04cc3ad0132)))))))) (q (q (q (q (q (q (q (w 0xb043874455879e 0xb6016877a8e1f 0x23623bdc2a114c5 0x9fc304844709e2) (w 0x27c41bd86550ca6 0x23bc31b8645084a 0x3c40a480e48c13 0xeac1d483991892)) (q (w 0x3c407c840c8cab 0x144c28c8c48905f 0x191c31d8a629273 0xacc49c878b012a) (w 0x614599837d054e 0x12f446585010e56 0x25627587910606 0x1d1c09989371919))) (q (q (w 0xa9e3f084eb1912 0xa9c3f086550129 0x1cac6928b32812b 0x13ac3f082a71196) (w 0x2c442542a78f2a 0x1e3232acce1054e 0x1e544c4c39d1582 0x118c53d878c932b)) (q (w 0x34944ca83f513b3 0x1e5a4cac4eb0f2a 0x1dac4c7878b1236 0x33fc03e89950b56) (w 0x2545218789079e 0x1c52187890caa 0xc8c5b143cf86ee 0x263e15c8b328cab)))) (q (q (q (w 0x212c5ac816f0629 0x21a42aa416f8416 0x2d40a5880502f2 0x1c3c1cd84130732) (w 0x3c407b882f011a 0x290c09a8139130a 0x93412484eb02de 0x5ac18c414b99ca)) (q (w 0x2d520b5c0f101ca 0x6646e2424d89d6 0x1556126814b0306 0x13ac078816b0269) (w 0x5ac0b7855482d7 0x268c375416b89d6 0x82c67f84550b56 0x11560ce8da882df))) (q (q (w 0x4cc46580870e51 0x155627580f7126e 0x1c941cc88050e1d 0x4cc0c580870736) (w 0x13ac07b89370aaa 0x307c3a446eb8306 0x212e15c81850eae 0xde455389db0fa9)) (q (w 0x36ec39381cd0446 0x194046884b0e76 0x26b45f6437987ba 0x101c209870f0312) (w 0x3e4417801b0736 0x1bac1bc813301e2 0xfda1bcc4eb0306 0xe6c1cc870f0b56))))) (q (q (q (q (w 0x2d468d81808dd7 0x121c27c84fb14be 0x232c1d585ab07f6 0x3014275810f01f2) (w 0x6064d18380816b 0x43c07c88cb016a 0x67420d80b589d6 0x13ac07c8c050266)) (q (w 0x124c1fd441b821e 0x17e400c84fb8752 0x232c0a481810b56 0x106c37580f101ca) (w 0xddc003810f09d6 0x1c1bc83808837 0x9dc14f810f06ee 0xea425e84350866))) (q (q (w 0x21c10981e300fa 0x24dc19d84eb0266 0x824072814704b2 0x51e1bb8007021e) (w 0x4ac0a385f90031 0x5ac1bc841b0302 0x39449b88cb0292 0x43c275801101e2)) (q (w 0xfda008c377000e 0xeac04380b50792 0x13ac0c085ab1b8a 0x43c0b783790022) (w 0x106a008c377000e 0x2dc04681990aaa 0x43c0b783790022 0xa9a008c377000e)))) (q (q (q (w 0x1e2410580950bf2 0x290c0088655079e 0x461bb8007021e 0x25613e841f111d) (w 0x27e41c0837d0c92 0x11448f40b595e2 0x2c6c64e4047808e 0x27bc3d6412b878a)) (q (w 0x109446b41478f4a 0x18dc47786451806 0x111c31b864709e2 0xfb20a4c9b5106e) (w 0xf620b5c3a31af6 0x18bc26483b107be 0x28c20b7c5890b0a 0x140c5c441818c56))) (q (q (w 0x78e5ed85630aca 0x9de1858c9d0619 0xa9e3148b210cc1 0xd243d486cb0291) (w 0xe84655433b8f32 0x1b1420e867f187e 0x19121bcc5ef127e 0xc2212fc37b04be)) (q (w 0x130417a89050b1a 0x19344f0852d06f2 0x93c1dc85c1106e 0x20cc25783788613) (w 0xc241a6864f189e 0xc262e083b9049e 0x176c1d0c3a307c9 0x1704377844b087e)))))) (q (q (q (q (q (w 0xf141fe8c42878b 0x170436387150d8a 0x10fc0b58d70879f 0xf3c61f841d0dde) (w 0xd3c36286e10cfe 0x4042608379106e 0x2e5a0b5c4b10b82 0xde620e8c3f083e)) (q (w 0xf1421f8c3b0cf1 0x131425784b1111e 0x2dfc38a89770996 0xf1636286c70d82) (w 0xf3e41b828912ed 0x34aa1ecc14302f9 0x19942fe43df821e 0x98e13184268837))) (q (q (w 0x2962213c54d0059 0x6846834433822e 0x15360918d5e886b 0x151a0b3c4e102cd) (w 0x66c1ef454789d2 0x4ae026812a87bf 0x26ea2aac5c11081 0x64c4cd402d805a)) (q (w 0x17e620b8c208b13 0x27fa1bfc34706fd 0x148426c45fd848a 0x195658c86da89b3) (w 0x324a01dc03b1895 0x13942de445388a6 0x17f62fe8be28b7b 0x2d2285c1890a15)))) (q (q (q (w 0x20f44a340b593ee 0x1b6e3318d3a8d97 0xdc23eac2e319a5 0x1c3a1b8c367000e) (w 0x28bc31a483d801e 0x98446e484192a2 0x18dc6d2484b8456 0xe6c566872090d3)) (q (w 0x8ac6818c2c91af 0x247e31b852f0a5a 0x24de31c84f10c8d 0x10de05085dd086d) (w 0x251c0b4826d007d 0x872136c42b0852 0x27403c45dd941a 0x15bc245866c80f3))) (q (q (w 0x97c63449519742 0xbdc17a862d060a 0x1b5e22086d6932b 0x25da4cdc15111dd) (w 0x16624d1c43f087a 0xfa24ddc2810512 0x327a4fdc3eb0172 0x28062a589ff8322)) (q (w 0x15d22dbc5390b6d 0xf1a506c5710856 0x10bc5ab43c7810e 0x51428a84fe885f) (w 0x25761eb895c8a2b 0xe520cfc4e5033d 0x361a516c2e1064a 0xd841484a2f9546))))) (q (q (q (q (w 0x293e2a5865c8523 0xf6a52bc1cb0d01 0x10c0234a598b56 0x287e3328a1e808f) (w 0x89252fc3411699 0xd0452042258aa6 0x10f429180b494cf 0x3262539c5630ace)) (q (w 0x43c42c8091049a 0x1dfc3cc879f0646 0x30aa53ec50d0e92 0x64c06787d5013a) (w 0xacc396808f0942 0xdf46088381053e 0x29f43a4879f0f52 0x1bbc48783930f36))) (q (q (w 0x1d94290855b0a4e 0x1424281877f0f52 0x3543d0850d0e92 0x32ec2dd408f8f5a) (w 0x14042868c050fab 0x37253ec77f0122 0x243c65d83ab090e 0x37604887490b76)) (q (w 0x2bc42b3843d0129 0xe04324893706fa 0x27e406e818917e6 0x25653e877f0f52) (w 0xab41be877b0701 0x43c3d485bb0312 0x2aac6dd44878f32 0x21644fc84870ef7)))) (q (q (q (w 0x52c1148892890f 0xc840cd88531036 0x2c220a5c10f0cca 0x4641374a7f893a) (w 0x143460287490b76 0x1e6c04a84870a02 0x1d943cc810f0296 0x216453f87a30c96)) (q (w 0x664396414b8f3e 0x1dec2dd8139131e 0x60c539448790b2 0x21c602813b0a02) (w 0xc9c2438cbb01f2 0x1e8c1bb80950426 0x1e843cf885914fe 0x2560a5830301aa))) (q (q (w 0x2fc1fd8a5907e9 0x32ec1d58087180a 0x1e92243c0d5021a 0x1dee1fa83b11352) (w 0x296a4c7c0bf07e1 0x30cc11087a703ce 0x73c38c4a5980ca 0x87c0f889d514de)) (q (w 0x16ac50f41f183de 0xa8c3cd81f10f4e 0x3543d0829f0572 0x52c52c864b0c0e) (w 0x34407887a5131e 0x1f46dd877f0e9e 0x21640328091010e 0x3dc09d41f18f3e))))))) (q (q (q (q (q (q (w 0x263e04a879a8e33 0x287e26d86831089 0x23ba52cc5d70455 0x14a41e74a5b8a06) (w 0x29ce06a87a094df 0x184a153c2a70c8d 0x51a548c561194e 0x1b9c6be862f073a)) (q (w 0x140428685030e92 0x1e7c23484730f52 0x1b9a0a3c7ad08ee 0x51c321862b0c72) (w 0x185423b847308d2 0x2aca0a3c7ad0f52 0xde42f688790dda 0x12c4257862b0772))) (q (q (w 0x12e467a84da88e7 0x6743d146ed8cc6 0x252e4a5877e90f3 0x18e42e7820f175d) (w 0x2a5632386490c52 0x1e8c3cd88ab0519 0x18045ae8660851b 0x2a546e387a70552)) (q (w 0x2c4c4fc86470c92 0xa241bd46018872 0x1be44c8847f0c26 0x173c6e386bf0552) (w 0x1ea432386490c72 0x161c21c860108ff 0x3543d0814d0a02 0x13a426d86630f5a)))) (q (q (q (w 0x198c5d949918f46 0x1cb415f8380952b 0x136c2b68183093e 0xafc599456d89ce) (w 0x1cb424f8af8953f 0x1e7c24fc4e7153e 0x23360d888cc954b 0x18e414480bd0b09)) (q (w 0x31b44c0837b0c52 0x284415d8c47087e 0x2f63d485cd181a 0x1eba554c9f30f5d) (w 0x13a4146856f1882 0x231a559c7a31156 0x17342908ab30ab2 0x2aa2559c0bd08c6))) (q (q (w 0x13a446385011076 0x2acc0a387a31156 0x1734303861508c6 0x2ace53980bd0f36) (w 0x86c4ce890710b1 0x160c2c2888f0b66 0xa943d486290c76 0x173410c8ab30562)) (q (w 0x231c286889d0a12 0x14dc0ab42199302 0x6c60d8883b10be 0x8643d184e91552) (w 0xaf439688c70a02 0x86605e879b1566 0x241a0d8c4e90361 0x1e7c1dc89ab042e))))) (q (q (q (q (w 0x1d2406a8d7d0f42 0x14040d887a30a1a 0x234c3d78a21073a 0x6c610c85cd142e) (w 0x86e2e68c63188d 0x36ec10a808307ed 0xe7c30a879f10b2 0x18e431d820f1422)) (q (w 0x16d405b81b1128a 0xe74303858b0426 0x173450b81c91442 0x2af2041c2190436) (w 0xfec45584ab00aa 0x13a43cf828d07e6 0x18543d1846308f6 0x20c39682bd159e))) (q (q (w 0x2884469839d0f5e 0x181c10983770b6a 0x20e10c858b0b9a 0x20e04180bd0f35) (w 0x2de2f381eb0b29 0x17842fb8bb10f4d 0xe7c50883ec817b 0x7261d98a368363)) (q (w 0x73e0e78c0b043d 0x12f2107c9210615 0x81c12c4219875a 0x47c1b4831d092a) (w 0x86e16e82d0840f 0x360a146c1dd16dd 0x26c49842b18cd2 0x23bc550822a857b)))) (q (q (q (w 0x3c4105874e85a3 0xd7c5b28985062a 0xfce19084e9021e 0xcc39681e10a3d) (w 0x125607c81330102 0xecc2b785211201 0xebc1f48519092e 0x4cc03285f1073a)) (q (w 0x82c5a943af8c6e 0xebc078874f0292 0x28c4008879f092a 0x43c0ce83f30f36) (w 0x162c3d480d50f42 0x20c3d684e90c6e 0xebe3d787a30f4a 0x1e842948877106d))) (q (q (w 0xc843d780d5075e 0xf1411543f3821e 0x28c42aa83fd0dae 0x2e6431b87a90106) (w 0x1e942948a2914de 0xfcc3cd80110f3e 0x162c1d780d50f42 0x22845b143af8f5e)) (q (w 0x43c1d7877f0606 0xfce1018867075f 0xa7c16a87e30e59 0x80c45282350f5a) (w 0x26fa16ac3af0f4a 0x1e7c16a8051010a 0x1444df42d587e6 0x1e842e6816e87fb)))))) (q (q (q (q (q (w 0x474092876c82df 0x22943d680fd02de 0xb540e281dd07fa 0xfcc3cf87a50406) (w 0xebc3b28cfb075e 0x33ec14689be824b 0x1d941f98125095a 0xc0c44f8203075e)) (q (w 0x5be0368a6c824b 0x13a4146c8790dd9 0xec40e742d58f46 0xfa0b7c16f00da) (w 0x25c68480cf106a 0x644487874f0102 0x43c3a4889d0232 0x33c05f8be8839f))) (q (q (w 0x227409283af039e 0x1d3c04b80810322 0xfa0e7c7490232 0xb740ef8947096a) (w 0x20404b85bb039e 0x64444e810f024a 0x73e3a481190e9e 0x73c39682b90709)) (q (w 0x1dfc1bb81e70416 0x21f426241cf824a 0xec429080410996 0x73c2d4866107ae) (w 0x443cf816f004a 0x17dc16a87a10606 0x4943bf80830f5a 0x36743cd41cf875e)))) (q (q (q (w 0xebc04187ad039e 0x4a2092c1250efe 0x4943d241cf8cce 0x4961d7837301aa) (w 0x328a0efc4650ac9 0xd1442140f581ea 0x15b2105cd4f123e 0x1e84105879f1722)) (q (w 0x14844ac420b81aa 0x1eb431b87a70416 0x82e1bb864b0cda 0x1e8a16ac9491731) (w 0x3543d082d50416 0x1e9452689668417 0x4943d386530682 0x284c23942dd8c6e))) (q (q (w 0x1ea441f88330c5e 0x26ac0378bb4870b 0x128c6b883eb0e5a 0x13a40ce856f08c6) (w 0x23bc35c86d90a02 0x148429686ef0d7e 0x1e7c3f48379070a 0x3543d083030f52)) (q (w 0x4943d385ed0bde 0x6742738c5c870b 0x1e921d7c8370a42 0x141c2878a6b1462) (w 0x18dc3d4874911de 0x1e421b820687af 0x2c343a788450752 0x4640cb8af7045e))))) (q (q (q (q (w 0xd0432783d70a36 0xe14273849d075e 0x1d9416e85ef0bda 0x1e6092820b0f4e) (w 0x13ac2dd83c704dd 0x11ca103c7490322 0x20fc4b088e30092 0x464103879f0fd2)) (q (w 0x1d243d481250f4e 0x3543d0852917e6 0x3543d0852912ee 0x82c03c87a28417) (w 0x4641034079821e 0x1dc3d6420b8e92 0x2bb423280b480ef 0x62403b814b0ace))) (q (q (w 0x3543d083030a1a 0x124258810280ef 0x100c4b088330d36 0x1e92081c46d0aba) (w 0x4943d38b5b15c6 0x1ebc03b820b0f3e 0x43c06a87a100f2 0x2d605a856680ef)) (q (w 0x1dc3d1422f8a1a 0xd044d08bb080ef 0x3543d0837d0f4a 0x1e9c29080790f5e) (w 0x118c06c426f824a 0x1ea4376856f0f5a 0x13c4137818309d2 0x1dc03c87af0a02)))) (q (q (q (w 0x36609287a70a42 0xdcc3d083b9054d 0x1dc03c87af18ee 0x36429081250f4e) (w 0x9ec13f859881b3 0x60c376836e84df 0x1e9468e8854854f 0x1e9c03c87af0a42)) (q (w 0x2441fa42dd824a 0x27bc119877f073a 0x1e943d685790106 0x1eb2119c4e7152a) (w 0x9f432e8dc70cc6 0xa9c1c0837d0682 0x8cc28086470c92 0x139c16e83b10882))) (q (q (w 0x4943d380d90f3e 0x1e43d780770a42 0x2a5c2d8894a81b3 0x2a540c1872d0b0e) (w 0x1e7c33186ed1752 0x3c4320874e8467 0x20c3bf88a1162a 0xc0c60289c10f4a)) (q (w 0x11fa153c7ad0f3e 0x14042c3851b0872 0x1dc2ab87ad054e 0x3f43178b6c854f) (w 0xa9c0f883f485bb 0x1fa41dc83a90922 0x1ebc09287a70762 0x1e8403b84e900f2))))))))) (q (q (q (q (q (q (q (q (w 0x155c146438581aa 0x1734116428d89d2 0x12bc518828d0f5a 0xe1426288550c56) (w 0x150461584190f4a 0x1ebc09287a70a6e 0x1e8403b80d900f2 0xb7441f422d81aa)) (q (w 0xa9c16ec3b91066 0x1e8406c80790f5e 0xa9e06a81250f4e 0x8b415382dd0465) (w 0x1e43d781250f4e 0x1e8403b84e901b2 0x2fc1fa407781aa 0x190a03ccc050756))) (q (q (w 0x3662848561083e 0x75e58a824d03ad 0x13ac60289c1052d 0x1eba116c0770f36) (w 0x20fc56180fd1046 0x14343a4822d0f3e 0x1e6c09287a70a02 0x66c3cd422d80ee)) (q (w 0xa145da423380ee 0x1eb40418bb11356 0x1ad436e8a471ae2 0x14a460083eb0f5e) (w 0xc0c3d485210ab2 0x1fa420e80770f36 0xa9e09287a707ba 0xa9c116c3210459)))) (q (q (q (w 0x35403b879b0f42 0x14a425387ae854f 0x29cc16ec0770f36 0x40a153c2a70ac6) (w 0x20cc41f8865095e 0x1e9c18187a90ac2 0x3543d082a7024a 0x40e06a87a105ba)) (q (w 0x156c06a822d0f41 0x1dc3cd82a70206 0x1434087820a8207 0x1eba105c1030f3e) (w 0xc0c10588ef0296 0x1e920a5c7ad0206 0x13ac313420b8106 0x52c081879f0466))) (q (q (w 0x43c03b879b0642 0xe5411483148207 0xc84274810f10a2 0x52e33481a306be) (w 0x1dc3cd81030f46 0x2c8c3cd4229824a 0x36342dc422d80ee 0x255402b859901fa)) (q (w 0x3544a487a10fd2 0x1e8c09287a70452 0x15e03b879b0206 0x1ebc2a286670459) (w 0x1e6c08187a300ae 0x32041d2405780ee 0x1ebc31b89490c7a 0x285c6ac81fd0056))))) (q (q (q (q (w 0x1e841ee87a913de 0x4943d3857901aa 0x1dfc03b879b0b9a 0x1e8c02b87a50106) (w 0x15e11487ad0206 0x19f203bca7712ed 0x17444b94103868e 0x1b46278d62824b)) (q (w 0x7242938d71008e 0x293c61541fd8766 0x106c33287650bea 0x7c43bd422986ce) (w 0x30ac24983a910b2 0x27542f0865f0a96 0xd9c11487a703de 0x15c3cc83dd0836))) (q (q (w 0x7c604187ad0cca 0x7c43cf80bd1305 0x1e843d280830f5a 0x7c63d7877f01aa) (w 0x2df426381811821 0x8a628189f88303 0x7240d88c690de2 0x3f4098806518aa)) (q (w 0x313c33c867f0302 0x1940d8418183da 0x3f44e281311802 0x7b4533830a83db) (w 0x5bc4ca81810a42 0x18c45188dce8303 0xc341a183470c5a 0x149c29181ed061e)))) (q (q (q (w 0x100c1148a5c83db 0x1940e481b10442 0x40434c81310cfe 0x2efc0f68b7101fa) (w 0x5bc0c8889d0302 0x2f401287a70e92 0xc9c3d787a91a7a 0x1e6c3cf80d50f42)) (q (w 0x1e643bf87a303e2 0x1eb2012c7a500ae 0x963bf80250416 0x1e94041898f0f59) (w 0x1ebc0f8802507ba 0x7bc33a40258efe 0x81a05ecb7511b2 0x14343a4889d126a))) (q (q (w 0x10e421f848705ce 0x20c3d68859017a 0x20dc5cc8a6f0f52 0x3543d0852901b2) (w 0xf7431b80570f32 0x20e3bf8a5b0f4a 0x11dc2f4812516e9 0x5ac52c81fc817b)) (q (w 0x2ff41d984650996 0x1e7c05e88ed11b2 0x20dc6cb80d90106 0x14a45378b9914b6) (w 0x9406a86370f42 0x1dfc3d187990f52 0xe465d402580ae 0x2440cd8853047e)))))) (q (q (q (q (q (w 0xf74012832510b2 0x15c3cc86570f36 0xe63d180d50f42 0x1e6432b879b05c2) (w 0x1e8c06a87a100ae 0x2f92041c0250b62 0x8fc65f82110756 0xb841928451117e)) (q (w 0xf7442c85b100ae 0x1e6c01280830122 0x1e8c06a87a1165a 0x51a041c0570f32) (w 0xe414f87a50b9a 0x16bc2c587ad0a52 0x1e843d1808305aa 0x25ba01cc02501aa))) (q (q (w 0x112c4344083891e 0x20dc52d834d069e 0x1e64294879f0f5a 0x18844b040bd80ae) (w 0x60c28689c8828f 0x724032856505ce 0x3f40128213111a 0x51c46c83b30996)) (q (w 0x2cb452d80bd0c0e 0xd3c5cc863701b2 0xe43cf87a9106e 0x1e8429480570f32) (w 0x236423287a301aa 0xd3c06c8b99028e 0x1e7c3d4883714b6 0x15c3cc86370a52)))) (q (q (q (w 0x3543d080bd0c0e 0x28b201cc7a30072 0x199448540bd8cca 0xe43d7860702d7) (w 0x149c2b0416f804a 0x1e8c3d6818188d2 0x4c403281c883db 0x7c61d984cb01fa)) (q (w 0x22740d38b510f3e 0x5bc0f6850d0e92 0x1e8c2938025064a 0x2745de80c683fb) (w 0x243c3968c2b0116 0x14042b2889d0316 0x943d681ed08d2 0x64421c80390f5e))) (q (q (w 0x1e8c2938bf30e92 0x2d12063c1fd0f36 0x1cb4171808b0106 0x119461585650316) (w 0x943d18095121e 0x64421c80390f5e 0x1e6c5f98749018e 0x31e3d1852703fa)) (q (w 0x1a042588bbb0dc9 0x362c4f041ed938a 0x7f602b87990772 0x18b43d28a311821) (w 0x7f40dd8277061e 0x84c3d4837f03f2 0x1ae40638039004a 0x15c3cc86070e3a))))) (q (q (q (q (w 0x130c1d08d708377 0x100c37781ed0376 0x142435f86d90de2 0x156406385030f52) (w 0x1ebc0128213011e 0x15c3cc86070072 0x11c1f541bb8f46 0x1e6c0dd81fd8776)) (q (w 0x14842ac808f0726 0x84c02b87990eca 0x1d2401c87af004a 0x23e30387a30a1a) (w 0x33c066809d0409 0x6ee0c882e30116 0x943cf885901b9 0x1cb206ec0390f5e))) (q (q (w 0x1e8c23184790376 0x23c06e8565004a 0x1d2401c87af121e 0xd6a047c7a30a1a) (w 0x14246a940dd8cca 0x7f40f642058a06 0x28ac4c08d7083fb 0x81c1ba87e8840f)) (q (w 0x9cc19b833501fa 0x2b242908367188a 0x69c22f879f08ee 0x1eb4102879b111a) (w 0x15c3cc8765011e 0xe43d780250426 0x143444e87490a02 0x1ea428486bf0db2)))) (q (q (q (w 0x23e06387a30a06 0x94109884704ed 0x15c3cc86ef0d72 0x140c284808f0ab6) (w 0x81606387a90f46 0x258c19a81ff12b9 0x11441b38c45066e 0x84c3b2879b111a)) (q (w 0x22743a48501004a 0x1ebc25f87a30a1a 0x27467942078072 0x582105c947005a) (w 0x82c04d89eb1936 0xddc0c586710e5a 0x9407e890f040e 0x1d2428080390f5e))) (q (q (w 0x60c3d1850d113a 0x1a0400e8205011e 0x100c3f483bb0772 0x1ea406385030a12) (w 0x15c3cc8c4f07ba 0x8163d1808f0ab6 0xf941f580230d31 0x15c3cc82050996)) (q (w 0x1ea428185090806 0x23c2af855b018e 0x216453e42058f46 0x1e8c01282130f3e) (w 0x243c04181ba840f 0x1e6c0c5872d0107 0x23c103820501ba 0x1e8c3b2850d0e92))))))) (q (q (q (q (q (q (w 0x23e01c87af004a 0xe43d780830049 0x2fcc291822e8107 0x1cb404187490312) (w 0x23c06387a3173a 0x1eba041c16f0f36 0x20e0418039012a 0x94041816b0f35)) (q (w 0x20e30380390f5e 0xc2c32183471859 0x27e4319862b095e 0x142c03c87d4812b) (w 0x131c26485230762 0x15c3cc87a9012a 0x142a03cc3dd10b2 0x3f42dd86470c72))) (q (q (w 0x1e643d4885900f2 0x9404883dd00ae 0x20c3d6808f018e 0x26e432340798f46) (w 0x3fc26182aa812b 0x158429080950202 0x1e43cf8477173a 0x15c3cc83770ce2)) (q (w 0xe43d780250426 0x20c3d6808f0f46 0x4c40788d6c80f3 0x158426183eb00ca) (w 0x3f43d6879f08ee 0x1e8c07e819b03ae 0x84c4468083011e 0x9403c879b08a2)))) (q (q (q (w 0x84c44681d6812b 0x9403c879b08a2 0x32ec07c8b5081bb 0x22343cd819b01ba) (w 0x96012821300f2 0x2a445ec827d0621 0x191c324862d1b8e 0x1e6423b809506ce)) (q (w 0x1e8c01c87af00ae 0x20c3d6808f018e 0x1e7a01cc0790f36 0x965398039004a) (w 0x13a40124039851a 0x9424e83ae80f3 0x20e02b87990692 0x20c3cf83090675))) (q (q (w 0x1e8431b825f018a 0xe43d7834901aa 0xe602b879b0f32 0x287a02bc545130d) (w 0xddc455866900f2 0xe601285570072 0x199c42f8d41171d 0x76c0054079804a)) (q (w 0xe43d687a50b9a 0x12f42148d0f08c6 0x269a041c025017e 0x1cb43cf82bf1952) (w 0x20c6158157090a 0x12f421480790f36 0x2fc01c87ad004a 0x23e19880248107))))) (q (q (q (q (w 0x23c615849f0015 0x1eb403c8d0f0f36 0x227407b80bf0072 0x20c07c80f10e9e) (w 0x21843cd400b804a 0x12643968a9f00f3 0x94041889d0016 0x2e05f80390f5a)) (q (w 0x161a041c51b0359 0x6842b785010c02 0x2c01287a10f5a 0x942a280390f3e) (w 0x136c497883a811f 0x2560128667036e 0x264205fc5450049 0x20c3a48aa50342))) (q (q (w 0x1e6c04783dd017e 0x1eb40128557012a 0x2cfa041c00b0072 0x2a7c3a4851b0a8a) (w 0x2c01c87ad004a 0x1e4041c0830e5a 0x150459e4079804a 0x1e6c33380790b0e)) (q (w 0x13a4012800b0106 0x2e06a87af004a 0x1e9400580390d09 0x9622c805a8017) (w 0x25e201cc1e90bb9 0x25f41ca405b8a82 0x108448140798642 0x14dc2a08a608107)))) (q (q (q (w 0x144c2458a60811f 0x25625c85710aea 0x2fe467853b0029 0x18fc17a834d0655) (w 0x4d40458326818f 0xd1c58140d58266 0x1aac34980ed0c9a 0x37601381d90d5e)) (q (w 0x32ca0abc83918e9 0x894381416b821a 0x5140a08259147a 0x1dcc43f817f0286) (w 0x27404d816b0326 0x29c072870282df 0x47c38141a182ee 0x154c51e411f8232))) (q (q (w 0x5ac0d041ad921e 0x5640c9809702ba 0x14e42a18a3c82bb 0x6ee0908aac8343) (w 0x75e2a785491479 0xd64196809b0671 0x57604d877302ba 0x18c061c0c308c1)) (q (w 0x5fc1e982930532 0x1c0c0a28121002a 0x25c0c9892702c6 0x2740eb80ab02ba) (w 0x56c0dd81788243 0x2740c981d70242 0x1eea090c0ab012e 0x47c40f81bb965a)))))) (q (q (q (q (q (w 0x28f4405817912ae 0x56e28b851b02b6 0x30a0edc09702d5 0x113406640c380aa) (w 0xa6414780c300c6 0x540ed817f0526 0x249c0b18703028a 0x25c04e819302b6)) (q (w 0x4843ff80ab02ba 0x25c147816e80c7 0x145c4a140c38156 0x14c4c581ba82b7) (w 0x30c06640c18182 0x4843ff80ab0182 0x68440581ad103e 0x56c51e844f08b6))) (q (q (w 0x18c04e819302ba 0x1c0c08c81ba8157 0x68440f880b0156 0x4843ff8063035a) (w 0x5f2031c097013a 0x292a055c36d0aa6 0x1eec59687ff09fa 0x1dcc1ec817906d2)) (q (w 0xda40dd40c18286 0x47c0dd40c38ee6 0x75c3ff80c302ee 0x202c055881f0182) (w 0x9640a181630a36 0x25c04d877300c6 0x5740ad8a3d015a 0x5da031c09d0326)))) (q (q (q (w 0x14c381814102d6 0x96416c80cd053a 0x25c22d844f0666 0x5740ad8a3d015a) (w 0x1f3c1ac809d0326 0x2ae3b9809b00c6 0x14402e84530199 0x5fc16c81410e06)) (q (w 0xd6405583d902fa 0x28f405680630f9e 0x26c0c9877302b6 0x3dc0ae8097013a) (w 0x564565896280bb 0xaa452840638326 0x243c51e4097911e 0x1404477881f0a3a))) (q (q (w 0x64c05680f302c2 0x28f204dc14100ba 0x13e4065842b089e 0x1dcc0af81611136) (w 0x64c04d817901e6 0x258a04dc14100ba 0x5ac04d40ab86c6 0x13e428e8a3c8137)) (q (w 0x5040bb80ad02f6 0x3cc0b040c18326 0x1740c9816b0182 0x86204dc09b0282) (w 0x4541ea40c18a32 0x47e03e8ad28187 0x48667e8ab51505 0x2dd20acc5390a29))))) (q (q (q (q (w 0x18dc425883701b2 0xd4c28489f882bb 0x58e0138c7482bf 0x2a9c3ca832517a1) (w 0x1e544bd875c82d7 0x20740b589c70a1a 0xbbc3fc82fd01ce 0xc341408ae482d7)) (q (w 0x12f20b7c2ef1092 0x36a41f781799692 0x2cda0bec4ed0a26 0x6860da84ed0ec6) (w 0x2a0c28c83a902f1 0x20c431b817d0342 0x217a0bcc4ed036a 0x22ec67e81210a26))) (q (q (w 0x13b40da81791846 0x43438741799026 0xfc409984ff01c6 0x6d42b78c051692) (w 0x5f629c84ed0a26 0x204c61188bb0241 0x68631b81a08243 0xfd425e807d1a61)) (q (w 0x2a0c24885190752 0x5f409088310342 0x204c0da84ed02f2 0xa1a090c7f902d6) (w 0x46c427416b8a32 0x486090800a8237 0x13ac5ac8d3114e9 0x5e63e1819b021e)))) (q (q (q (w 0x5f60bd845d02ed 0x1f0c3fc832102f1 0xbcc60b41218242 0x1274334825482f3) (w 0x146415841a189c2 0xbc2d58b56835b 0x144c60384bd07b6 0x139c004849d001e)) (q (w 0x19a427387c70756 0xbe09081a1035a 0xe641cd88050295 0x139c20b80150032) (w 0x139c3348ab68297 0x14c02883148343 0x52c0d181a080a7 0x52c28982b08297))) (q (q (w 0x2eda017c02f0242 0x139c0b5414b8b56 0x4840d6802e82d7 0x68c27484b8805f) (w 0x6b609081a18cd2 0x19a40948b0719c5 0x2244267859e8377 0x15c430b861b00f2)) (q (w 0x28b42ab88630aee 0x19a4190839505b6 0x6ec3fd86370ec6 0x4840d681a306be) (w 0x1b441a8402f805e 0x6b613083008347 0x1bf42ed41bb8456 0x8c20ebc41f0902)))))))) (q (q (q (q (q (q (w 0x1af40d141db8a12 0x306a102c8370347 0x152c64f4207966e 0x84631686448417) (w 0x1e12112c197128d 0x84417e42298082 0x8b64e587568423 0x2a9a118c1cd067d)) (q (w 0x10ba119c2310a02 0xecc1e24255893a 0x8ba139c90104c3 0x148c68f422f926e) (w 0x3c5b58218850f 0xa366cc80dc8433 0xa3e08083bb0995 0x27e42e685cf012d))) (q (q (w 0x3b204bc2b50c92 0x9ec6cc4293961e 0x404013867e8533 0xbec17e8bff1822) (w 0xbbc473830d177e 0xaae47c8c6e854f 0xcaa0c7c2ef031d 0x111c2aa88d909ee)) (q (w 0xad65c3874c8563 0x1c3a16ac3d1150d 0xd240c7409b8136 0xb6e470864485b3) (w 0x223a16ec50d1561 0x9a405242f59166 0x20f2052c0cd0192 0x100a064c019002a)))) (q (q (q (w 0x2f4c3a0426988e2 0xc462f48c2c861f 0x345a195c4910191 0x14dc06443318d7e) (w 0x6dc2bb85710932 0xcce6508644836f 0x92c477815105f9 0xd0c081433585de)) (q (w 0xcee1d58cbe8207 0x16dc3418b351891 0x35c219fc3771afe 0x1e5a1adc5cd0b9e) (w 0x2a4c00543638aa2 0xda626a80fd0cba 0x19943ca88c70f19 0x1e5c286836306d2))) (q (q (w 0x1c142ea86f086c7 0x3a40758b8d0cf2 0x1f74324862b0c72 0xda617786050c8e) (w 0x1e443ca800b0302 0xd9c32e86650a1a 0x191c21d894c86eb 0x1584005837f86d2)) (q (w 0x1e241ba8521070b 0x1e5c3c8850d06c6 0xdd60888b1086c7 0xe1628687910709) (w 0xe1429383690015 0x137c3c887890a1a 0x3dc464436386c6 0xe4e44c8796870b))))) (q (q (q (q (w 0x106c62483a91af9 0x36dc00543a1921e 0x191c28083a10f2a 0xef413b43a598da) (w 0x1b4436a86c30d6e 0x18ac06c83a506a6 0x211c263804d0502 0x1e4414384cb16e2)) (q (w 0xe4c3c48c4f06ee 0xe963cb83630e8e 0x312437b814102f9 0x4cc46483c700fa) (w 0x82c1d7c0f709d6 0xe94185420b81fa 0x6541b3820b108e 0x1d1c3cb83930f12))) (q (q (w 0x212400543a586c6 0x184420d879487a3 0x14242ec8a3f1892 0x1b4436186bd0832) (w 0xa0409583530b22 0x18b431d8a2b061a 0x148c48783d106ee 0x1e441ee83a50a4e)) (q (w 0x1d1c3cb83930f12 0x282c30c412b86c6 0xe962c7890486a7 0x1e521e9c9810f19) (w 0x191c28083d30742 0x4ac3cb83630e8e 0x1e5c0ca83670416 0x2862095c3630e8e)))) (q (q (q (w 0xbbc30281d90afe 0x22344448c010d5e 0x4c455889c50cfe 0xfac07b80650046) (w 0x40407f84c307ca 0x1d1c1bb879101fa 0xf441a988108417 0x6543ca84770416)) (q (w 0x4ac3c383630e8e 0x291c1c987890a4e 0x22a2105c7970a42 0xb944b186490bfe) (w 0x1e543958665141e 0x1584231847708f2 0xd8c3a387610416 0x82e09587870f2e))) (q (q (w 0xbbc3ee816305f5 0xe4c3c4828f0016 0x58e1b1812b0f0e 0x31220fec00103f9) (w 0x2c44b1825915c2 0x2afc0bf867b015e 0x7f40f6801d0dee 0x300420180f7173e)) (q (w 0x58c29085270ab2 0x14042818509121e 0x65409587870416 0x1d1c1c9878906ce) (w 0x1e5c3b0879106c6 0x2be2538780803b 0xbb2058c9890979 0x154c674412b81ee)))))) (q (q (q (q (w 0x7b62a98d0482c7 0x763cb801d015d 0x2be2ba84b70ae5 0x743c585450f2d) (w 0x1e2c3cb8667015e 0x150449c40af803a 0x1e320fec5750aee 0x1784307820b8b9a)) (q (w 0x118c3cb86670cbe 0x743c580af0ad2 0x2182147c79706ce 0x199c1b38b3b1272) (w 0xa3c057801d0f16 0x1e2c1bb8d7f0f2e 0x17dc44040af803a 0xbb600e885c851f))) (q (q (w 0x24e462485370ae1 0x7f625c81fd0916 0x1e2c33382ed067d 0x2bc3ca8797003a) (w 0x19a4273833e803b 0x1d1c55f83ae815f 0x23bc280850d180a 0x2a2449988370682)) (q (w 0x1e2c32584eb0336 0xbb6207801d015e 0x1bda1a9c8ef0039 0x312403e814501ca) (w 0x3dc55f83a90266 0x3962758c051afa 0x56c3f583370145 0x392051c409032a)))) (q (q (q (w 0x14042868747032a 0xbb4057878b06a6 0x5164f9878c815f 0x2be0578795003a) (w 0x32120a2c1450f29 0x21c45bf42ed8f82 0x14bc28881851466 0x9845354337884a)) (q (w 0x27fc3a3818510e2 0x28a41a08d95021e 0x23bc2128337106e 0x13bc31b8645194a) (w 0x1e1c39587830f2e 0x128c33486631892 0x15bc2b88497093a 0x67449c885d0f22))) (w 0x2618f16 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1573027),(5,52),(7,119860593524869),(8,127007083388993),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,106114147401768),(18,126457260597391),(22,77380661375799826956157078),(23,1013416031312281672),(24,17047003262),(26,980480550526275326009686409220),(27,7674732831760427630725),(28,247725470450524196),(29,972885833689596037),(30,534838459464552835211485028361),(35,47832446869511),(39,537323407446474334105320423561),(41,855785096552194183),(43,140203907670241),(44,113260906021007),(45,77380661380305078804144288),(46,86321394720868),(48,896320791733518471),(49,477902286114187410320435323021),(57,2656412220204165152772),(59,14942434717337666723916),(60,77379738826909367544381600),(65,8187912261),(71,9408852910117939150934),(74,633898146196781233204320534614),(75,34156065528237549586751537),(76,8707854109071897665669),(77,8855144300245668626532),(81,8080543185334462185604),(82,515044717463179285298995593348),(85,869299744127860893),(87,110513871978536),(88,8117540262320624508968),(89,1040449175089963151),(90,3579082730948629372960),(91,508963389318750249),(92,1459221260285812740),(94,9408924951217691762848),(95,1013428677844238471),(96,1013428677172691077),(97,127008090284167),(98,572024230267854903),(99,69822948237338),(100,131956026753228),(106,65289078628657383081148561),(108,67076719624269),(110,17614299400531714392582772314750550037),(112,1035941177416278183),(114,66498521042678867761012776),(122,7969714102104635875461),(129,14352044306644888641580),(140,12282208403),(141,1013428127551529107),(142,968375087236694163),(143,972888032779960455),(144,131954348261448),(146,62127776047145),(148,9445881507354026451127),(149,968375085693116566),(158,463924641380319239),(162,131952670662696),(163,3800452665382795730999),(164,4685977456161453514814),(165,1085494517279514710),(170,14647165198473687015494),(171,28412966742138080242868228),(172,15101288605),(173,986391683225854100),(174,314468810091798115645391298613),(175,96114251675761093544239150),(177,1148540514217558056),(179,8892371098751414640836),(181,123708817088660),(182,1335399),(183,2150190451166623618250239922814980),(188,549493036447866899),(190,932349587209011350),(192,508960090381541455),(199,292768064330965033),(207,118210990080145),(208,132506252320961),(209,32038895686787773938122796),(214,59926940852244),(216,55530505183240),(219,5192928280498714375092293766488209),(220,17614035657403322253988199937570127876),(221,69822545502228),(222,1747412049991974916),(223,218259904036963),(228,436896997912944648),(231,1148541614736023735),(235,277331515718223329419927584784),(236,10773348923201055662084),(237,38387490413872933992087596),(239,436900846203641888),(240,15101100189),(241,262472608247942953555219284000),(242,11544076420),(246,9408771827179080302737),(248,455610296950477672994633801801),(251,262460819745340580137078677510),(252,13503584177088541343790),(253,2150158273491089243907087965470759),(254,633902378027459205560932761640),(258,314468809980982525620516143148),(259,4564086920333338493991056819093558),(260,127005875363990),(261,92366560927784),(262,11073396786),(263,391851654649405462),(264,7248191508),(268,8043753306917111496837),(269,1085469776657268881),(274,68010194785501020272361612),(276,4981098336990974558228),(277,1040492),(278,702623667833872412),(279,3579096235149569032221),(280,990910672055738409),(281,118754034229289),(291,1806001728584532012),(293,69823350890528),(294,110513267851397),(295,56630687752199),(297,56631426015279),(298,5192893615759762727192692924874888),(299,25994192765705135744663556),(300,102266259734690),(303,67074571878445),(304,72845971913984023475183656),(305,1207024624592855044),(308,123314344715804304164331537),(310,4239531220613649131269986356101253),(311,56629546852399),(313,95043827664779391332060113444195416145974478036647980),(315,88859811125191751070040070),(321,30239925592079),(323,53332421566486),(326,9683585803751421818477552915788353534240120602645),(327,1153061708514517185),(328,5192928280497533621323845277581456),(329,5963711797206095015914077228802052),(330,56628540219439),(331,972883634733424790),(332,2069055869756830250668593640701991),(333,1040455223679312073),(339,32040260853939467859697702),(341,302091525725011051314594545710),(342,35737148137504),(343,831924723608170158329017245737),(344,166076406500968899117125003256678985351212),(346,864776898885722176),(347,110621398517234025747955790),(350,72845455256526777952116878),(352,80273342496881),(354,277330607695589446404865884176),(356,8523227181),(358,633883637574137173534135525521),(359,633898145016018457555637633181),(360,4685950429065325953052),(362,127008090284239),(364,571992890495377449),(365,7248584740),(366,3579087196611078569988),(371,572010485164728400),(372,2555860940669245102572236379209772),(373,4685981954812607651913),(374,14905541226988472623136),(378,2576128492271419804497496137646124),(380,3726683693039764267029),(383,454892702778163205),(388,38387490413867435091746860),(391,8855337954478413062225),(392,38387564236884622717698094),(393,53330676416529),(405,8855450585157538005193),(407,1040450275608289415),(408,32040223973969267557703684),(409,67073766473773),(410,571992890495377437),(413,574473699433001609403569324165),(415,77380144799408471552622632),(426,1035946125218472070),(427,869299743725289634),(428,106115691282594),(429,11953999126450435334214),(430,572024230469156911),(436,262471096832436534586156318749),(438,140200551743650),(439,9408920467961177104544),(440,140200551833772),(442,972895729965531284),(444,69824156344390),(447,2150168178522966665857196095766557),(450,118761014763677),(452,463904850171043881),(455,463922444504735795),(460,887298196832829572),(461,896305396087570564),(466,3800398613390234673191),(471,539802612661380875690542546984),(479,463924642991120452),(480,262472607989720065569571831840),(481,4685909879623900274705),(482,21103705478201922783735284258954395692),(483,7969898751339095310469),(487,8523595823),(495,118760209309832),(511,1576329145255452749),(513,1837526928123871308),(515,923326993851793540),(517,67627347927078),(518,932334193106534532),(520,14899929238),(521,986377388634980484),(522,4685981958111276490793),(525,140203907473601),(526,51132458672198),(531,1044941228771451043),(534,9445818464106941358256),(537,100615448461398),(538,1013423728363749521),(545,4686022487208381456452),(546,38387453479846891496267846),(548,7933005284632488460420),(549,572019280922140745),(554,123709756735696),(555,12886237286),(570,53331481591825),(577,277330608876325199904686833680),(594,12818833502),(595,17114341559),(601,1751951388109856789),(604,9445818456959042035872),(605,547234787033148138533122474120),(614,7416419872882146336821),(616,140203907621021),(620,7932829615108083712095),(633,262472003637472711597468532780),(634,6936696433977169444957),(637,8892375597402568597640),(638,118210050556051),(642,436899197472735261),(648,32040076413534073967443996),(661,972895727079465095),(664,32040076422541273759072332),(675,123705595445384),(678,118210453504183),(682,33854018585804027250196524),(701,172882219891460233667199165023068495167492),(702,4501496501875354517541),(708,67102135271651103778979985),(723,9408924972660920205478),(729,972858890151043109),(731,1153045214363582624),(734,64987179260195144132116628),(739,108311089848390),(740,98531217785703672605704233),(745,8032148673972105493696688813457449),(749,13429734148748914294828),(751,77077913376038257987813548),(761,13503584176538181550126),(764,557138912068617926376648736870),(766,18611342099260499994968271632342663217),(770,50581092057133),(772,69825834000446),(773,2292187139034410029665606368034832),(774,4686022494356817854511),(782,101167352037439),(785,69826572312624),(806,47832917008403),(810,69521204589664901857984660),(825,213856219611140),(827,216055242866692),(828,218254266122244),(829,9408839379524223475862),(830,1751958533056086060),(831,222652312633348),(832,224851335888900),(833,8892344072205176938656),(835,31133049948873632766033936),(836,3318025),(837,3350797),(839,3252501),(841,3318037),(842,3350805),(846,3350811),(850,3910948459698194644998),(851,14315123785353289572356),(852,3219749),(854,3285285),(856,463924644064911433),(858,3252519),(861,3350823),(862,1769972931565568044),(863,1751958535203831884),(864,1783483730447679532),(865,1769972933713313868),(866,1819512527466643500),(867,1842030525603495980),(868,8188076123),(869,544753163966507772854312009872),(871,1819513630199496748),(875,8523472967),(877,1148550411634614491),(878,3252549),(879,3285317),(880,3318085),(883,2150187986168168849249794175631432),(884,3318087),(885,571993587560425658023180025988),(887,1824016129241759820),(888,1783483732595425356),(889,1824007332880343058),(890,119687788433222472697184272),(891,756685010740740136),(893,118757188673605),(895,3318111),(896,80273342496875),(897,80273342496868),(898,30225101070441715888963590),(900,900800198816596040),(901,864771401797632064),(902,1143994578694602878),(903,131951194325124),(904,277331515939669825596911108140),(908,972878685320487048),(909,963850593599782998),(912,819735405523927094),(913,1035908187637710950),(914,1008886589873487968),(916,657604719426961424),(921,864791743903596608),(927,69824827506767),(930,15101255878),(941,65289632116567778966773893),(947,55529901039657),(948,123709890871459),(949,1085494518890438791),(955,118760409899029),(956,391858250309730311),(958,53331481927712),(962,3911164636328934670342),(969,14462814842529937571886),(974,972863841108107399),(981,131948576776265),(985,887309742778802308),(1005,1148541615004549255),(1006,3691421716),(1007,9408668240540165488790),(1008,92368977051688),(1010,508962288129548305),(1011,1085491218744918185),(1013,986376289861664908),(1019,8302025743848468381841),(1037,1148524020133838998),(1041,140200686051478),(1045,55617339782623201728381015),(1047,113810326331526),(1049,463922444504809545),(1051,8523595838),(1055,463922444504735766),(1056,302088200883787143912926838834),(1059,51682885394454),(1060,34088551882774),(1061,69822679785517),(1062,10134519894),(1064,1013428675763421320),(1065,972883634733367432),(1066,60480052568134),(1067,65288783336623817888366632),(1069,617046480163225617),(1070,119308286689320),(1071,9408852909568586088641),(1072,1148541614803321025),(1073,14563409992),(1074,56630687965263),(1075,1148519072331514006),(1076,4685981950963377193006),(1077,140200082071702),(1078,119309897105472),(1079,101709120978984),(1080,59927746158624),(1081,53332622925856),(1082,574473998380395573308752715798),(1085,105563921317916),(1087,855770251199168654),(1089,572010484829118496),(1090,14899929271),(1091,9445818456959310438560),(1092,30240126828564),(1093,633902377437149884405962490016),(1095,32039854985043497118449708),(1097,1153061705292906672),(1098,454903698095841285),(1099,105015239254048),(1100,2089175),(1101,105016045478050),(1105,1842001935952134150),(1107,18777495591306578706265261281877762054),(1110,963858837386477632),(1111,120960775921797),(1112,62125964107817),(1113,69825498669118),(1114,7010483406423381401742),(1115,1153061707440652496),(1116,504463087085592613),(1117,9445746394416463552672),(1118,936835043887792261),(1120,1040445326731427912),(1121,8188076061),(1122,1004420927826411592),(1125,972888030498160785),(1126,7969898769482849108113),(1128,7969822190145429897349),(1130,77380661164109754017267869),(1131,65289927088805083517845558),(1132,277332120402588647808677019694),(1133,17614360193288141120020833650325110788),(1134,3691421732),(1135,1463728159052120140),(1137,572010484829143110),(1138,1013428675763691656),(1139,34088551882790),(1140,463926291520200745),(1141,454892702644117542),(1143,1040476),(1144,67627347927110),(1145,131953610039350),(1146,633898146676441616215547707565),(1147,9445818464106941382860),(1148,8188207149),(1149,62129185398829),(1150,9445602261634255175837),(1151,508960090515578897),(1154,53881573171255),(1156,508960089106333764),(1158,7248584772),(1159,17114554525),(1160,22542538678277),(1161,67404108418090684514402440),(1162,26391030702085),(1163,900799097895395409),(1164,69825297104947),(1165,70126220757660545743331415),(1166,30240126844950),(1169,2555860939762476901350322098241609),(1170,454892702174330888),(1171,990895282853224595),(1172,62870636653085369849487502),(1173,88859848194340626935234600),(1174,6174449684),(1177,9371909852130196578344),(1178,86321730322579),(1179,778331),(1180,1013431426019033128),(1181,8523260544995784310824),(1182,8254824468),(1183,38387490413869084560539692),(1184,828750302299619351),(1187,66498004403236016451911820),(1191,17114267831),(1192,628941550225671781946043662496),(1193,60480052420678),(1194,495452589698629654),(1197,569520428081633533429688893576),(1199,1013430327178879174),(1201,869298643609600157),(1202,17114603713),(1203,60480052568102),(1204,7342632904284024488068),(1205,574469467639091002962252726404),(1206,56630419439654),(1208,633883637574137181230851162269),(1210,9445746394416664543327),(1211,8523726942),(1215,7969898764533436227717),(1216,8188207205),(1218,972878685320429701),(1222,114912388489348),(1225,1148524020201087142),(1227,508946894630821896),(1228,436889300593090577),(1229,69821203193877),(1231,1010191112170172821290177101856),(1233,8523489359),(1234,77378373727311667563593878),(1236,56631627399206),(1237,463926292795432998),(1238,72846304040972138493558920),(1239,8855337954475728314409),(1240,1080943082117406761),(1241,106115221610662),(1242,8523726910),(1243,72846304040972138493051015),(1245,56629546967087),(1246,9408924968811891458255),(1249,69826572509278),(1250,1787976884513071108),(1251,55528894382121),(1253,62129185398825),(1254,62129185718308),(1255,508960089106317320),(1256,262474420123940274566078980100),(1257,29140078370836),(1259,62126769381408),(1260,941344688680861736),(1261,418870503634346005),(1262,572010485097168925),(1263,106115690905654),(1265,59379735519302),(1266,1004420928095387712),(1267,391843407506776071),(1268,1144034165945630846),(1270,7584178256),(1272,107),(1273,8523751525),(1274,1148548761762930871),(1275,876636),(1276,753723),(1277,11953940559863398596612),(1278,69827176046639),(1280,1148538314254688406),(1281,3726584616046985289734),(1282,122060220735638),(1283,8043708269823942959195),(1284,490917101146767368),(1286,9445746397715736666272),(1289,56631425687559),(1290,56631627227183),(1291,59380540940324),(1292,55531914502217),(1293,454917440850272261),(1294,53332622925904),(1297,69826371051599),(1298,8523702366),(1299,4169401060405856100425),(1300,69825297129531),(1301,67625804152854),(1302,9445818439365110866080),(1303,17614360247760525642791494429786128388),(1304,8188108845),(1305,69823350923296),(1306,4021845122763840700453),(1308,6778396717),(1309,30226798351064124178899015),(1311,6174416941),(1312,9408879932265995960510),(1313,127008023060630),(1314,972895723387936791),(1316,454892702778236933),(1320,277331515939669833294834925612),(1321,140200082071718),(1322,9408924972108614082722),(1323,15089675365617135403014),(1324,8523653165),(1326,14905446628855839596585),(1327,105009870544925),(1328,981902380337037398),(1329,38085074311363111413989420),(1330,1148550411701772486),(1331,9408879932265995960383),(1332,972895730502393991),(1333,2576128491365168170659189591752748),(1335,69825498636335),(1336,454893802491289620),(1338,7969862735186661392532),(1339,14942434715138039472204),(1340,906210194089666827543604756526),(1341,62129185620016),(1343,1148550411231887561),(1344,53332622442525),(1346,963863238788849750),(1348,118761685901513),(1349,262473513614020486333089488900),(1350,65289669010057028514799751),(1351,1459217411391135748),(1352,77076031272140709898616880),(1354,9408924968812025708745),(1355,1148550411701723343),(1356,66498484090639526938181777),(1357,8892267488468502978700),(1358,792721505079361671),(1359,62126769283089),(1360,32947139726638968994381852),(1361,463906499438460975),(1363,55531511652393),(1365,53330676359185),(1367,753747),(1368,126112335646474244),(1372,8302021209458690121872),(1373,69826572509246),(1374,1035950524204638342),(1375,92369111253032),(1376,7584129092),(1377,55617339782617703767531593),(1378,1843415),(1379,122060287959223),(1380,508960090515644448),(1383,508966138030718993),(1384,8486475169636828758150),(1388,247727118442708998),(1389,972878685320413319),(1390,1148550409084141744),(1391,3556933651),(1395,9445818464107209556049),(1397,1319612970976264268),(1399,53332421566496),(1402,391858252457369607),(1403,990910678767476869),(1405,292763115857379348),(1406,1148545463832142025),(1407,1153061708514517214),(1408,8302034753247350358097),(1410,75321446023236),(1411,9445881516150522241214),(1412,1148550411231887568),(1413,65287897892914875356201028),(1414,68010194893606654997430422),(1415,10847144930335655264275),(1419,120411020517526),(1420,118761685901462),(1422,62126769553449),(1423,1153061708514517182),(1426,391853304319385607),(1428,3959857188),(1430,572010484829003831),(1431,9999654962),(1433,35737349365777),(1435,8302025743848468717728),(1437,1153061706366836926),(1438,9445746397715736690881),(1440,571992890495377430),(1441,508967236401635369),(1443,72845344589573134576918664),(1444,9999671349),(1445,495452588557656105),(1447,572024229798355023),(1449,100616455241791),(1451,72846340934460285912645768),(1452,7969898764534979756167),(1453,140200014823574),(1455,633894821650777292973150888096),(1458,1013428675763691668),(1459,11878801470),(1460,37389040621142280755301784150730752040),(1461,121509860581509),(1464,423386197419933718),(1465,302089409625085258664679456774),(1466,314468809833471633321831620652),(1467,88859848225856477404135430),(1468,549501282114150470),(1471,314468810017979606455237853228),(1472,243207025671061508),(1473,7600927857562304512143),(1474,680100174420918345),(1475,8523620381),(1477,12886450351),(1478,391858251249369095),(1480,1810559),(1482,127008023060663),(1484,69826371133527),(1488,9445746396616225054880),(1491,127008023060627),(1493,55529028624425),(1495,495452590436966473),(1496,495452590638293065),(1497,9445818456959444811977),(1500,38085074460002242498510924),(1501,463918595878494230),(1503,47832447107091),(1504,1013416031379685512),(1505,436899746758762513),(1506,53331213131793),(1507,7248551965),(1508,633902377325933420680353144854),(1510,7584129060),(1511,123155436830816),(1514,118209849221256),(1516,62127776063527),(1518,30829305680793252013326340),(1519,32038674249289996760563716),(1523,6789194545579271716903),(1524,66498004385224366922899604),(1525,508967237542551600),(1529,53332622712861),(1531,572013781216305199),(1532,572013783632502857),(1534,572004986935435337),(1535,55528894382125),(1536,14610298741271156154444),(1538,14765596805),(1539,8117540284314414530693),(1540,262470492037476332243771645996),(1542,508966136890007593),(1543,69825498636350),(1544,14905446628856175190060),(1545,963883583378350217),(1546,8523210791),(1548,2150173131189928839054456491794476),(1550,104465954168871),(1551,454892702644117512),(1553,1157565304919687264),(1554,118209849516198),(1555,972878685320405128),(1556,391858251249393671),(1558,4169455102501000265774),(1559,508946894765039623),(1560,8032114009533835648090066039087132),(1561,463901001410486280),(1562,262462935513112367475948830724),(1563,1013416031379587205),(1564,9408663730893022838934),(1566,463918595744276548),(1567,8523710556),(1571,62129789771824),(1572,981897982156013608),(1575,51682885427219),(1576,8254824484),(1577,247607655189279776114624053254),(1579,6174449700),(1580,11878801440),(1581,10805313564),(1583,69826370871355),(1586,1013431976714641553),(1587,283753167957860360),(1588,262460819782225059435908317188),(1590,884795),(1593,29140413947945),(1594,3468379714419549061124),(1595,15101255863),(1596,62126769553453),(1597,14647106647829904506884),(1599,262474118076930293647676858374),(1600,67077793497165),(1601,108308271325257),(1602,14905541226988472623148),(1603,10804756496),(1604,92369781587996),(1605,508946893221715985),(1607,62129185521700),(1608,1008892638194090080),(1617,7969714098256210960517),(1618,69827176177711),(1622,58337681405931764137042065),(1623,10134519862),(1626,8264789916149140955165),(1627,495452590436704303),(1630,118757188837477),(1632,752156666665181192),(1633,77077839584549018143350918),(1640,144296839372839969541017827015458459811863),(1643,436889300727111688),(1644,1148540514217672758),(1645,508946894631018513),(1646,486447590205202473),(1647,4169401049959085973521),(1651,972878686864015496),(1653,314468809833471633321965903916),(1654,262470492037476325645896499244),(1655,328789163828887559),(1656,3431418694817707868166),(1659,15089945617330784911409),(1660,9408668240540165521570),(1669,62127776047141),(1672,3959857172),(1673,8523143429417253658646),(1676,14905541226988472442912),(1680,69825095983126),(1681,571987392802971689),(1682,756683909819277361),(1684,14942101406429315383300),(1686,123155302629472),(1687,7674566190327542120583),(1691,463901001746030614),(1695,454917443333464069),(1697,97315973308454),(1698,122106193731488467680346156),(1699,436891499951816733),(1701,15053020599040051101772),(1702,9445602264933259935889),(1703,4685981958111276752969),(1704,38085258972461381534007340),(1706,1076416942569087049),(1707,418863904819781661),(1708,508963389520404559),(1715,7969822190144825393168),(1717,418865005472260125),(1719,544758906069052577858347663492),(1720,11953940563712092479558),(1721,118780872779649556926545964),(1722,2150183035314890539879303909810246),(1728,127006345191559),(1730,1004359347591520278),(1733,4058747614811174461495),(1735,8781695141207252517064),(1737,126113435359428612),(1738,9371765736939972976680),(1739,69825297080375),(1741,1148541614467653830),(1742,1148550411634352311),(1743,569514685130579030131716055190),(1745,7181492262),(1747,262471398731841019023376564228),(1749,262473513614020486333089488917),(1751,436900846270685201),(1753,123709488226505),(1755,34156176033039613593534470),(1756,1783483732729380908),(1758,53332622417937),(1759,968374535534575763),(1763,554004883889045550),(1765,4169455106349290864669),(1766,633883637795502612615481524381),(1770,97927160843879767234625585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508842 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18cc1e283330015 0xcde31b8bfd0dae 0x236435983b91255 0x10c411243538d86) (w 0x15540f080f704b6 0x12bc28388330e8e 0x1064303879106a6 0xcde19b822a86c7)) (q (w 0x1e4419b836311dd 0xd141a583490832 0x25dc41b86830f06 0x8a43c64337833a) (w 0x5ac00580e70fc2 0x1e0c1a583370f0e 0x1e5c62488370d06 0x98429085450a72))) (q (q (w 0x67449c885d0f22 0x6740fe42298f16 0x98629381de83fb 0xbf219bc1991945) (w 0xe0413e8afb19da 0x25c3ca436386fa 0xe4e3198332812f 0x24a404c80a70ded)) (q (w 0x258c19c826704ea 0x5840b481410286 0x5da04cc09d0ec2 0x86c0a181651136) (w 0x29c69780cb00a2 0x26407d80f30dee 0x32e04e87611536 0x30627480f90181)))) (q (q (q (w 0x5962f589fd0c25 0xe04322825d18a1 0x11bc1f6417790e2 0x36c26440838106) (w 0x19e44dd88a71082 0x320462383e107c6 0x27f41ae81650ba6 0x112c31b82450bd6)) (q (w 0x112c434806d00d2 0x30342e681be848b 0x1b5406d83510c6a 0x1b04123867f138a) (w 0x131c1f081250d8a 0x131441b8d4f079e 0x91420084af0a5a 0x36e03680690c6e))) (q (q (w 0x6f2122c1151485 0x221a0dec4b301ae 0x6d424e86690976 0x20dc223853084eb) (w 0xfaa19cc6370ca6 0x4c21a8c9a30dae 0x37321d0c3951a86 0x8c43ff43cf934a)) (q (w 0x20dc1a08a2d0f12 0x6d427480950a42 0x298409488090a26 0x2022118c6690916) (w 0x15dc047850111de 0x19a40da84e9012a 0x2c40381a10462 0x2564f987fe811f))))) (q (q (q (q (w 0x68628b851d0191 0x15041b086671115 0x1ff404a808e8463 0x10cc61c8290812b) (w 0x32428c80c1036e 0xe441ca812904ce 0xc841b086670462 0x254404412989d2)) (q (w 0x22b404786070252 0x23e3b787fd06ee 0x39c2748cbd0ffd 0x155c04787b70fba) (w 0x14341b440958016 0x149c1bf85608253 0x143432385c50252 0x6de242832a8253))) (q (q (w 0x6da148c53d1529 0xcae2708c0712be 0x3221b4c00711ad 0x1f421bfc5f90c0e) (w 0x209c33481830496 0x12741488bb30ade 0xa6c3de853509c2 0x754547424b98ee)) (q (w 0x173417d8ac10c92 0x31b414086c50dc2 0x1734424830d11f6 0x3f4177824b104a) (w 0x13841ee84d50016 0x1ef429a88171042 0x2a125cc770536 0x31dc3de816b1692)))) (q (q (q (w 0x36cc125837e8523 0x1c3a148c2910497 0xcac06f83f500a2 0xa440b38a430796) (w 0x92c24883a902d6 0x2a3426b40df89c2 0x5b41cd4167879a 0x101a125cc0501e2)) (q (w 0x59c60280f102da 0x5ac27084910752 0x49c4ad416781be 0x1c3c1cc84d70fce) (w 0x162c27080bf0496 0x5b40788c0502ce 0x5b41cc412781be 0x2fc25e83ab01be))) (q (q (w 0x2fe2708167024e 0x14d426a80e309fd 0x59c6d980bf0032 0x46c00c40bf89c2) (w 0x37e05f85190a26 0x27a2071c1210fad 0x3c1cd8d9b11de 0x37c6d980150ed2)) (q (w 0x2fc28085130a32 0x8ac49b8aa0817f 0x21d426540df91de 0x2dd44da411b96e2) (w 0x71c164821c824f 0x61e0c3847482cf 0x176a0e3c1c71411 0x40c353421d884a)))))) (q (q (q (q (q (w 0xa462e687fe8497 0x2543fe850d0c92 0x2563b789630ea6 0xa6e142828911cd) (w 0x1cdc4038291159d 0x199c14f82df0ffa 0x201c04a8391071a 0x2564048367017a)) (q (w 0x2a2a148c4cd0015 0x1814324863b0b9a 0x2f9c48e42c98c8e 0xcae06880d3150a) (w 0x19f431d898103b1 0xdfc0e98d7086ff 0x1afc35686df076e 0x2b64076868d0d22))) (q (q (w 0xb2428185090656 0xbec0a681c5004e 0x200c177833d0fba 0x1fb43fe84770426) (w 0xe34333800b0522 0x94413c82c7072a 0x2f440380950492 0x184a04ac80906ce)) (q (w 0x1ffa124c2a50536 0x2543c482519396 0x247407e83a084f3 0x20043ee81ef01ce) (w 0x1dbc332839514aa 0x201a148c78906ce 0x254404829104f2 0x213449a40958016)))) (q (q (q (w 0x101424680a484f3 0x31b40e6821c8523 0x1ffa10ec2411652 0x2f43c4832b9756) (w 0xdfe0cd800b06ce 0xdfc3db8d9d00f1 0x19940cd8367017a 0x8ba03cc7cb100e)) (q (w 0x1e2c3a385630a4e 0x143449640bd8f12 0xdfe23e8bc2845f 0x131202fc05f00c1) (w 0x149c2f283bd12a6 0x1d1c0c480bc80c3 0x534286878b0f06 0x198c32e40bd8aae))) (q (q (w 0x2f43c5854506e6 0x26321d0c64b003a 0x31942b784bd066e 0x10d405389390fc2) (w 0x21743ca8a9f0e56 0x43c0ce817f0aae 0x192c00e878306e6 0xe8663b83a10a8a)) (q (w 0x2da42b7803b1319 0x217408781e101ee 0x146c08c890f032e 0x155c2a283a10e8e) (w 0x19846aa878e8077 0x1e1c325801d1482 0x1d1c48783af0f1a 0x2f4644810f06e6))))) (q (q (q (q (w 0x226401d878b0f12 0xc621d0c64b003a 0x27c10c803f025e 0x1e3a01fc0f7075a) (w 0xc746c081e71356 0x2fa401f86f706e6 0xe8407b81630aa6 0x243c08c878d06e6)) (q (w 0xec3c580bd0e8e 0xee325801d097e 0xcfa01fc2ed06f9 0x27e3c184e90cd2) (w 0x7404f8b870f15 0x8a204fc7470f06 0x1404087819d161a 0x20dc4778d950682))) (q (q (w 0xbb642e878b0c96 0xbb43cb866303f9 0x27c5f9878b10ba 0x2a4052409f8e8e) (w 0x6cc07b80f900ea 0x12342028761105e 0x175c2ea8c1880eb 0xdec3c68639098e)) (q (w 0x1e0c3238aaf0c92 0x43c2ba87810716 0x10e42ab87910a86 0x6cc2468ac50f12) (w 0x12f4280829f01fa 0x33409d803700ea 0x1d424681330522 0x2c2404b40378366)))) (q (q (q (w 0xdec32387970c72 0xd041c3878311de 0x1fdc21a85750a02 0x20455f81350a86) (w 0x123421c8791006e 0xde05681b300ea 0x6cc01b851b0fed 0x1d63318b06806f)) (q (w 0x23bc287850719d5 0xacc1a080750f2e 0x614599837d0f2a 0x10e43c88783153e) (w 0x25d404f40758e8e 0x2b143c4848b0cd2 0x1d400e81b5028a 0x31fa03ac0370e56))) (q (q (w 0x247447c8849069a 0x2f0400580fd10de 0x265c03280670a8e 0x3dc0f0839d187a) (w 0x59423d863706ee 0x2e84334879508f6 0x740d787870c6e 0x2b143c48791015e)) (q (w 0x1d428d80370e56 0x150c0cb895080cf 0x27642b740978c96 0x26f43ca8d250352) (w 0x1e0c04b87970a82 0xdc03a851b00ce 0x1e242ab8228806f 0x842033c037158a))))))) (q (q (q (q (q (q (w 0x2c4073800b0416 0x19c01b87951272 0x19e31b8272806f 0x36ba01bc4e9006d) (w 0x2714143407588f2 0x9c23586c10dde 0x1f741e083431822 0xe0413e847511ba)) (q (w 0x1e1a04bc18b06fa 0x27e41d785010076 0x25c3c08a63021e 0xe041be827d0682) (w 0x1e2c3c8818b02ee 0x1e0c4878191006e 0xee005864b003a 0x25e28e849b0195))) (q (q (w 0x19ec1b6821b1251 0x123c45e8abf03da 0x25c6248163015a 0x6443b0803b0e56) (w 0x2d9c494403b921e 0x2afc0f6802d0682 0x743c18191117a 0x2372016c0ad0c96)) (q (w 0x1a1c3ee82a9051a 0x1e1c63c837b0f02 0x2cec244834106e6 0x3240b1802d08c6) (w 0x743c187470f22 0xb639587950c96 0x27e04e808104d9 0x26404f8a9d0ded)))) (q (q (q (w 0x251c5c582670282 0x147404e816902c2 0x3dc005872b005a 0xec338890f0322) (w 0xdc325801d0e8e 0xb415f8312805b 0x743c1803b0f2a 0x1d1c01b878b0c96)) (q (w 0xe042fe8564805b 0x62c03a85031106 0x3644778a2911fe 0x43c1e7403b8c6e) (w 0x19ac0ae878110de 0x1d843c886070896 0x24cc41b83410322 0x1e0c3cb878b097e))) (q (q (w 0x23640a383528133 0x19fc6cb86c4813f 0x7c4021806b10de 0x12c426583330392) (w 0x27c5fe83b30c66 0x11e417385030132 0xec3c180af0f0e 0x64407b800b0f22)) (q (w 0x36441b8a6f1732 0x12fc49987970c6e 0x18a01dc0370f16 0x132c0ad87eb01fa) (w 0x1d8421c83b31892 0x2bc3c3819101ee 0x1ac364809e80d7 0x6443c88795012e))))) (q (q (q (q (w 0x18dc06c8a6f1732 0xdc3c588370682 0x262035c0af0f0e 0x1e1c03582eb0a06) (w 0x1e5c0058783015e 0xdc3c584bf1266 0x1e3201dc03b0e56 0x3643c88a6b1462)) (q (w 0x29bc31b88ef0a06 0x19a035c0370f16 0x39431987870666 0x1ac21c8b4f0e7e) (w 0x191428085030622 0x36401d88ef1452 0x24cc5cc863714de 0x1e440c8802d0f2e))) (q (q (w 0x2c01b878b097e 0x2e1c00e402d8e8e 0x1e2c25f802d017a 0x22643c4401d806e) (w 0x21ca016c797003a 0xa6c329403b8a4a 0x6f451a878c80d7 0x2ca432382fd004e)) (q (w 0x7431b8c6d05e2 0xdc3c5802d170e 0x7540de8a34812f 0x18c417c409985f6) (w 0x1e3425e839d0132 0x137c3a380f70a02 0x1e1a04cc01d0f12 0x1e3c46c8b950886)))) (q (q (q (w 0x25dc41b893f0512 0x1f743c08ac70a42 0x8ac4f985d70132 0x142404b86370f22) (w 0x1e3425e839d0a06 0x2e1c3a380f70a02 0x137c01b878b005a 0x18dc323801d0f12)) (q (w 0x102a00ec00b005a 0x26d2016c9fd04f6 0x321436280378bde 0x239c0248848812f) (w 0x26631686048093 0x72038c07500e1 0x1245ee409f864a 0x1acc1a38d72814b))) (q (q (w 0x1406982771092 0x12c45dd40a985de 0x2c65178307015f 0x1b340c2860b0585) (w 0xdec32689c51562 0x2ec4058820f06fa 0x2f6551824f0772 0x2dfa035c34f00d5)) (q (w 0x270c6408c5f0696 0x18dc47c85e31576 0x1bc424181548197 0x17b4297844481cb) (w 0x36ac62b41459346 0x18220a3c9f9125a 0x212c6a241558692 0xd1c0a3415b869e)))))) (q (q (q (q (q (w 0x51e177860511ce 0x58e2d08cc30b49 0x21fa0b2c25b0449 0x1660c8817d00b2) (w 0xfa0b4c4ed14fd 0x62c23a803b0dde 0xfe11f801c8077 0x1fec3a18bc50ebd)) (q (w 0x6be0b6877482fb 0x52e375814b0e1d 0x372a0d9c917061d 0x6f628686490302) (w 0x47a0f8c5cd1015 0x1ec00e411f8336 0x7f611d801c80f7 0x139425f8ba70295))) (q (q (w 0x279c2588ad88297 0x371c53c420b85de 0x1c7c10a86350c6e 0x1b043638bbf037e) (w 0x7340e582ef0372 0x173c2788a3a844b 0x24143ee864718ea 0xbbc4f3863b18da)) (q (w 0xa941f082208453 0x8a4112824903d2 0x82c1778c730772 0xa3a112c1cd0396) (w 0xa6447342298cca 0x196c44b842c8477 0x9b60e682da847f 0x364a13dc4470aa9)))) (q (q (q (w 0xa3e024828d804e 0x1ecc0f042919092 0xa6608481130036 0x194c41b85ed01bd) (w 0x6d42db40df8c6e 0xee403342a989d2 0x109a033ca29078a 0x6bc00385ad064a)) (q (w 0x1d943b3801c8567 0xe641ce870f0566 0x16c400e42b38e06 0x6de24e81b6857f) (w 0x3d2161c4e51511 0x3ec10c40f5834a 0x86627388ba81f7 0x1c420d5c1ab0599))) (q (q (w 0x16fc52842cd8b7e 0x18e055806285b7 0xc42016c27f0059 0x4b402740ab8bd6) (w 0x4b62778a06809f 0x51213fc6371949 0x72c0dc4145877a 0xb9e2e78dd48373)) (q (w 0x72169c2d30039 0x77400e42d785ae 0xb1e163801c83bb 0x7216fc2df0039) (w 0x16b400e42e185c2 0xbb62d7801c85d7 0x7217cc31f0039 0xb2c00e42e385c6))))) (q (q (q (q (w 0x89e113801c8597 0x72045c08b0039 0x21400e40918122 0x1fe03f801c810b) (w 0x72187c3230039 0x80c00e41ff83fe 0x226044801c8407 0x72100c2010039)) (q (w 0x8d400e4237846e 0x8f611e801c846b 0x24a00ec2390039 0x84c19340938426) (w 0x8e62e082b08427 0x8f20e3c1c70455 0x2441fb42b185c2 0xe6c3a2431189ca))) (q (q (w 0xc7e2f7860c8627 0xc8e04882bf07ed 0x6bc04f82eb046d 0x7040e1816d08ae) (w 0x6be46e800a82db 0x1c0c00582330645 0xe6c159870f09d6 0x26ac4e882fa8383)) (q (w 0x1c842eb83550e36 0x73469f8bab142e 0x15e42c587090e02 0x26ac0f38a528387) (w 0x162c1aa830f0e36 0x70e0e087090386 0x34c28686791b71 0x1f740ea81d3051a)))) (q (q (q (w 0x27c46a432591ba 0x223c2d983be864f 0x241438d863909be 0x28643808bbb0c6a) (w 0xb74557433f8af2 0xc9419f434f81ae 0xd3c07381d30e02 0x4f43ee88dd03aa)) (q (w 0x32da192c57905de 0x1c84192833f8536 0x1c940e087090386 0xcf20e0c00b0af2) (w 0x19a41cb8395065a 0x1c8a0e1c1e1036a 0xe6c38781c114ca 0x194426c871a865b))) (q (q (w 0xe6c2cf85e11732 0xd5438d433d8c6e 0xc94390830f1586 0x7043868637063e) (w 0xf742ab87230af2 0xcf438641c18e06 0x1c3c0e082eb065a 0x5b20e0c5570e06)) (q (w 0xc8a003c00705c2 0x2ccc394416d89d6 0xa7c17082e30e16 0x70439281e10036) (w 0x1c1cd816d0e12 0x1c8a18fc2b30e1e 0x151433180bd15fe 0x1f7415389e917fe)))))))) (q (q (q (q (q (q (q (w 0x1c3c380833505de 0x1c344d183628647 0x1ca443583ed030a 0x22c2ea8581025a) (w 0xc04108892d00ca 0x2d9408780e710a2 0xc8c390830f0e02 0x6c44a83130e36)) (q (w 0x70439284e903c2 0xacc1cd816d0e12 0x1c2038413081a 0x8e2096c7030e1e) (w 0x26d4035850f0612 0xbbc31b88ef106e 0xd7c1b387210e1a 0x1c6a11cc3410582))) (q (q (w 0xe5412d82390e8a 0x27c0da86690386 0x6c18f812d0e16 0x1c240e0872503c2) (w 0x1c3c003839b02da 0x137c11980078566 0x1c9200dc7030e36 0x13a4014877905ba)) (q (w 0x2a9c180863305e6 0x7344e382330ece 0x1e00d80070e06 0x2a00dc0691869) (w 0x18cc3bc4007800e 0x2d2096c2fb1406 0x5b62b3843d126e 0xc3c042811d000d)))) (q (q (q (w 0x70617c82b0823b 0x7f418b81dd06ad 0xc3c61241c385f2 0xb5c165825883bb) (w 0x249400d88ea8473 0x4cc10980908037 0x13ac19d42b1826a 0xbe44c940098012)) (q (w 0x141c61642b38406 0xb760788a748583 0x1a17cc085186d 0xc4e61381390226) (w 0x1a16ec10905b9 0xa62029c31300a6 0x3dc14b813b0066 0x13a419081b503c2))) (q (q (w 0xee44b68bba852f 0x344c07e831a8533 0x1ec003431f8406 0x9c0ec43138626) (w 0xbc459482fd03b3 0x367a191c6a90d7a 0xe22192c4d71632 0x2dac57b432d8692)) (q (w 0x202c56088128677 0x4340838006867b 0xb3e19082ce821b 0x2a192c1170649) (w 0x32f44c080e7127a 0xd56084896886a7 0x34b414f82010479 0x244b581370702))))) (q (q (q (q (w 0xd5e18780910ee2 0xe1e08982011035 0x1f741c5c0e71979 0xe541ef87b8872b) (w 0x202c00580911026 0xe661708892872f 0x215a1cdc09f0cca 0x5fa1d0c07b013e)) (q (w 0x27a012c4d3004a 0x2c405813b1756 0xb4c0e181e48753 0xbb4101823d03fa) (w 0x7f416981e48387 0x4da0f2c009047a 0xeb64b582011a5a 0x472028c0510a55))) (q (q (w 0x1ec696411d8406 0x32421d7c1350272 0xef609a813900f6 0xefe4fc821d0015) (w 0x191c0728b330a21 0xefc04b8a5d1462 0x2fe41bc86ef0e26 0x32c0a286370772)) (q (w 0x8cc0054097901e 0x25e04b88631016 0xafc1d7818306ad 0x43c18787ef10c6) (w 0xfac11c8ae686af 0x178449f80450652 0x26ac5d88a3116ee 0x172c40583b90c6e)))) (q (q (q (w 0xddc33787710456 0x100c35d83030c96 0xee41bc814517f2 0x32c409809706ae) (w 0xca625f858b101e 0x37c2508cb506f9 0x24415f84fb11ee 0x178418487ef10c6)) (q (w 0x1ee41a480c504be 0x19bc40980970652 0x192c40783770196 0x34b41d440978c6e) (w 0x1fbc4318091023e 0x26d2062c19b013e 0x3141dc83091b16 0x1f3400587b91096))) (q (q (w 0x26a440540c5812e 0xd7c087831503ce 0x25c3e6809f0772 0x241d640cb818a) (w 0x2441ef40df847a 0x31406587ef10c6 0x202a062c0970f9a 0x314065c8630466)) (q (w 0x26a44fd425f8016 0x4c418a806503ce 0xc840cd835f021e 0x1bc436e80970f9a) (w 0x97c1dc837917f2 0x223a04bc80f028a 0xfac11181eb055e 0x72c0368b29043e)))))) (q (q (q (q (q (w 0x88e40786bf0df2 0x34b40208adf0d01 0x100c111809701ce 0x97c1dc8bf906f2) (w 0x2c0628145101e 0x88e5d5880a812f 0x31404b825f8f72 0x187430440978016)) (q (w 0x3164068203061e 0x2034101830f1365 0x31604b80c50f9a 0xd04304835f0f99) (w 0xabe04b810f0632 0x28c45bf80670259 0x191421281cd1396 0x9fc40586370c8e))) (q (q (w 0xc843e68609068a 0x203c062800b055e 0x2dfc15b4067812e 0x1c7c31b85d50b9a) (w 0x202c407822b0d8e 0x25c31b806b1096 0x286a04bc0670f72 0x132c4e282ff03aa)) (q (w 0x1cfc29786d70c5e 0x202c40786c1012e 0x18dc03582ef1096 0x2dca04bc0670f72) (w 0xd34297864d0092 0x203c17780971b2e 0x2c03387b90c6e 0x2a8c11d8c5280cf)))) (q (q (q (w 0x63c024837b0c9a 0x8f204bc34705de 0x202a062c20305d6 0xc3c4a7423b92ce) (w 0xa04475880a855f 0x1ee415782a106f6 0x20543e6800b012e 0x7c430842af80ce)) (q (w 0x19c40a82291026 0x7c6144827d055e 0xa040f8823b1019 0x13ac1cb41f18512) (w 0x311c14288ea8513 0x8a4409880b054a 0xabc03388150016 0x179c611865a85ff))) (q (q (w 0xd8411d83198bc2 0x20340f588e70f72 0x2c033881505fe 0x8ea17fc1f1055e) (w 0x205404f8319183a 0x203417f82af00ce 0x2c0f988e68633 0xd8418c4329901a)) (q (w 0x19c40a83290f72 0x25aa18cc1f1055e 0xa2409b82bf0012 0x27c3b8809109d6) (w 0x4c2194c3871a5a 0x322c39c43579692 0xd5c048808b0fde 0x239c424819b01fa))))) (q (q (q (q (w 0x8a440982b30f72 0x7c417f809f0632 0x19c40a82af0016 0xac014888883e3) (w 0x17cc6db860e855f 0xeec15786770e2e 0x265c06883eb0766 0x1fbc392873908f6)) (q (w 0x1ec04880850116 0x204c2c581f100ca 0x19c40a82ef0452 0x66c1ab42ff8016) (w 0xbfc04f800b01fa 0xc6635e879285ff 0xd5e2e688fb18da 0x204c1bb880f1016))) (q (q (w 0xc2c00588150452 0x19c17781f105fe 0x53c4fc42298016 0x2c1118228829f) (w 0x132422084c68453 0x8a425387b885ff 0x100a114c067102a 0x30b42e78b2914ae)) (q (w 0x2c9436e83a6870f 0x173c1c386f10002 0x208c40a43878b9a 0x2c07e825f00ce) (w 0x2c14c80ca872f 0x30741cb8229101a 0x34dc3dc832106c2 0x2c0338815072e)))) (q (q (q (w 0x1982065c229101a 0x17844aa43979b0a 0x3f43f783b9072e 0x12fc1b0881b0652) (w 0x8a44068067102a 0xafc0f243a98196 0x79604f80910512 0x308c1998b791831)) (q (w 0x178429084470cbe 0x362c2658a2b095e 0x203c18583411776 0x2c1778067102a) (w 0xeb6114880d0772 0x286438386050645 0x18e45dc8533083a 0x19c40784c10c6a))) (q (q (w 0xee4065800b03e2 0xaaa191c229101a 0x18ac2578b791b6e 0x203c2f283231066) (w 0xee4065800b03e2 0xe62155c229101a 0xc8e04f88131846 0x7d4177858d0555)) (q (w 0xc8c07f800b101a 0x8a40f287ef075a 0x79c1d487b9097e 0xaae03388150196) (w 0x164c31483330e09 0xeb407f82ab10aa 0x7d40f287ef0772 0x12fc1d487b905de))))))) (q (q (q (q (q (q (w 0x32c114880d0016 0xbbc10641e583ce 0xb8415f87b9007e 0x1fbc04882890652) (w 0x2c0338815097e 0x7d6065809f0452 0xc8a106c1091045 0x32c03388150c0e)) (q (w 0x2efc57a87048513 0x23e431889a90196 0x165c317800b0c52 0x20340fa81e50772) (w 0x27d43dc40cb8452 0x18bc41985210196 0x205411d85970bc2 0x7d41dc81e500ce))) (q (q (w 0x204a065c229101a 0x202a065c0cb0512 0x80c0f2c80d1356 0xc6a0fac30f0636) (w 0x219c40a42298406 0x7d211dc0fd00ce 0xc3c07e823b03ce 0x80c14c880c83eb)) (q (w 0x10744fc428983ce 0x1c5c12d86c30d7a 0x111c1cb81f906e2 0x2eec41f85e1095e) (w 0xd520fcc3b912aa 0x31411485a7010a 0xa240fc880d05d6 0x7c4407877103ea)))) (q (q (q (w 0xc3c03388150c0e 0xafc06280de83eb 0x7d43f788630122 0x37e18784bf0ee2) (w 0xfa437185b30171 0x93c1dc868107d6 0x1c0688163101a 0x244042812f0fde)) (q (w 0x205400e806500f6 0x7141778b2f00ce 0x2c46e87dd004e 0x2e625f80df0f72) (w 0x20341538bff0179 0xafc17587ef1016 0x23743ee80270172 0x1ee4407800b05de))) (q (q (w 0x2e606587cd01be 0x219445c89e31245 0x8d403283eb07d2 0x2c2097c3b9038a) (w 0x4bc0d740b1860a 0x202c40685791432 0x19c15f82eb0fde 0x2e406f87b90c0e)) (q (w 0x8dc0e281ae825f 0x37c3dc80b9025e 0xbac0f287ee8173 0x544146412f857e) (w 0x404382814702ee 0x23743ee891d054e 0x79c5df800b05de 0x203c06f87b90172))))) (q (q (q (q (w 0x16205cc0cb0f9a 0x50c1b6891d01fa 0x1dc459987550016 0x32c3e68067102a) (w 0x1f7a02cc1e70e72 0x89c02c87b9021e 0xa7c03388150ee2 0x13c5e7813480b3)) (q (w 0x2f2027c191010a 0x1fbc405880d03a6 0x203c15f82eb025e 0x23743ee802705de) (w 0x37e06587cd0016 0x37c1b6804f03f9 0x23743ee81c501ce 0x2ccc3aa800b0286))) (q (q (w 0x19c40a8cf90f72 0x1ce414f80cb0f9a 0x8e417182cb00b2 0x13e05c82d70ee2) (w 0x24dc1ff82ff1831 0x1bfc0338c4f0962 0x32c3e6880f1822 0x3044183869301da)) (q (w 0x9c40781d3054e 0x202c06587cd11ba 0x61417782fd06f6 0x2c18783810f72) (w 0xa7c1718739009e 0x13e06587cd0172 0x2f7a02ccc831771 0x2ca417983a30bae)))) (q (q (q (w 0x1d9c13688630ef2 0x203c11981cd138e 0x19e027880b03e2 0x19c31989c71015) (w 0x31fa027c7a3009e 0x1e1415388fb017a 0x218c5c6800b1396 0xd4c316862b0056)) (q (w 0x203c4c08bcd067a 0x202c2e68c6d03e2 0x32c3e6804f1026 0x2034101823a8057) (w 0x18e44478d5905fe 0x23ec18784210c56 0x272c56086490c8a 0x31b40f8880f0f46))) (q (q (w 0x13c409880b0b9a 0xda015c02b0f72 0x94c27940378696 0x24fc329885512ee) (w 0x1612027c6370af2 0x702033c5d703a6 0x2e603f82bf0402 0x32205ec2b91865)) (q (w 0x83411880530182 0xd842748321036a 0x5400340c1839e 0x16c007c00f0032) (w 0x6625c82a9002b 0x32628985370ae5 0x3a065c4e91679 0x12e42b8848b0a26)))))) (q (q (q (q (q (w 0x32e27481b50196 0xb7419082f90625 0x3a06fc4e9036a 0x12e4097c5b70a86) (w 0x32e0da84e90196 0x6da059c0b30539 0x139c2ba85710a26 0x150429b800e828f)) (q (w 0x1a0b1c219028e 0xfa03dc07b010a 0x1fd20d7c26b04e2 0xac3fe41b78f56) (w 0x73e67b84028383 0xdba0f2c08b007d 0x3a0f8c19d0a8a 0x4c00340ad815a))) (q (q (w 0x2222006c017001a 0xabc4e78021003e 0x5e0d388d08027 0x842010c0fd02dd) (w 0x3a0facd11059a 0x7b60cc8a0103da 0x7e60bb855b0c09 0x55a100c5d50c91)) (q (w 0x9c17780dd03f2 0x14120fcc7dd11ba 0xb7c656420d8312 0x8c62e68bc6844f) (w 0x13b40da825504e9 0x8de15f8091013e 0xdac03d82390189 0xc3c18d83170212)))) (q (q (q (w 0x41c03d42398406 0x8f2129c13b0477 0x95617582cb03fe 0x3b414881030d19) (w 0x9ae0548103804e 0xeec61741d383a6 0x1df46008ac884e3 0x4a463a87dc84eb)) (q (w 0x2c3c07687dc8513 0x250214cc68f0d6a 0xaa60f3891d01ee 0x31b43158c2918fd) (w 0x173447d8981054e 0xaae17782fb0496 0xfaa15cc1a51531 0xb2e2338069076e))) (q (q (w 0x14a16bc111066d 0x148c50e4053930a 0x11dc5ec81fb05bf 0x279c55887dc860b) (w 0x72c039431385de 0x1ce03982208637 0xc32191c3611a99 0x31ca17bc2f701a6)) (q (w 0x204003430d85de 0x86c0538141019e 0x16240bd80a10936 0x43c0f6867b02fe) (w 0x43c0f640818326 0x29e0e6812c8143 0x33e3ee829111b9 0x4b626f830f0649))))) (q (q (q (q (w 0x93426b8bd50891 0x137418781170122 0x2fcc286816c82ff 0x23cc5e3874a82db) (w 0x5b60c4816c83db 0x86e479890d0f75 0x23740b6826b0fb9 0x90416d8c6c849b)) (q (w 0xc965d587ce84d7 0x3a436282cb0cfd 0x8bc5e389f91b96 0x29ec3f842cb8a1a) (w 0x1b8a194c1b3135e 0x8cc3dd43378d2a 0xae607b82b8867b 0x13ea07cc0f9000d))) (q (q (w 0x7721a5c2bf0122 0x1141f441dd8406 0x2d1c05680cc86ab 0x123c00740ad8326) (w 0x2b61718b47015a 0x3360bd814100f5 0x5ee0d3809f0719 0xb8e5a18d511639)) (q (w 0x23c21b5cb531231 0xdb65a785ed076a 0xdc663989c70599 0xb6c37083a70885) (w 0x2ca44e387130396 0x9041788c6d043a 0x87628185090c6e 0x2b2120c20310cd)))) (q (q (q (w 0x3dc3ac40ad8326 0xb6e07b87568327 0xe5e0c881110779 0xe662468499001d) (w 0x504493806302c1 0x18e006819501e6 0x3ce28e8517001d 0x29a4544833b000d)) (q (w 0xfea0a0c4dd0232 0x3412c43a98ad6 0xd66006835884b3 0x258a1d6c00d11f9) (w 0x344b843af801a 0xede006896a8767 0x6aa1dec00d1add 0x3411c41ab801a))) (q (q (w 0xa5e00682968473 0xb3a193c00d064d 0x340e142cf801a 0xefe0068cf88387) (w 0x5fa040c00d0101 0x564007400d801a 0x5fe078807a82b3 0xdd6088885306ea)) (q (w 0x95a114c30f0451 0x95e17780e901d6 0x1ea1acc3590721 0x3be09c813501de) (w 0xd62193c665064d 0x6561d6819505a6 0xb60f5802d0441 0x223a1acc519001d))))))))) (q (q (q (q (q (q (q (q (w 0x31dc40543c18846 0xf362f48a22878b 0x26ca1e7c2031235 0xb1c1d743d18406) (w 0x237a0cac3ad032a 0x1854309835b0bca 0xc9e170832686b7 0xeb60d384eb0e31)) (q (w 0x17dc2ef81af0c3d 0xc8a0d7c66505c2 0x1ec09842e585ca 0xc8e252838c8263) (w 0xc7a0d0c1a10571 0x3c407c42b9861e 0x64408c813081f3 0x4c607b830f021e))) (q (q (w 0x5844a382671225 0x64407b851d0342 0x22c056409d813a 0x4ea0d0c90f015b) (w 0x2714360426781f2 0xe8407c8134871b 0x58e33381628743 0x339a066c0cd0265)) (q (w 0xc3c0ce8b6502fe 0x42403d43d389d2 0x43c12081f087ab 0x19a411b41f1861e) (w 0x90618788e4846f 0x14a0b9c1730579 0xd7c53a8b83116a 0x12a215ec10f0642)))) (q (q (q (w 0x43c02943998732 0x64412980ee80a7 0x22403f800684a7 0x22607b825280ff) (w 0x83a129c5591ae9 0xa1c604420f9792 0x149c49143d78616 0xde453b43d98a46)) (q (w 0xa6c14a8bea87b7 0xa94633835c87bf 0x34443bb89f886bb 0xfbe2578bb887c7) (w 0x18142e78c310c29 0xa242ad8c0113f2 0xa64351818d04e2 0x11dc17780130252))) (q (q (w 0x132411288dc84e3 0xc4c10580ff05fe 0x49400982490596 0x140c513412588ee) (w 0xb9c51c86ce8417 0xd6c19886dd142a 0xfac01186f10dde 0x89634381f68047)) (q (w 0xcc43788c7b07d1 0x20dc13d89b48513 0x26ec4da427b8346 0xde40dd893f111e) (w 0x34441dc814517f2 0xb2e10183168377 0x12c407f8d211081 0x23742e781cb0af6))))) (q (q (q (q (w 0x272c31b82ef0456 0x2dfc10242e78896 0x23e406d808306ba 0xfbc26540838c6e) (w 0x33bc1f08b810992 0x119c23782810442 0x2c7445882e314c6 0xe1a06dc2bb122a)) (q (w 0x8ac4aa89bb01a6 0x2fe40dd85e31576 0x2002102c3b90896 0x202217fc8271132) (w 0x22643e2407980f2 0x170c66e43178f6e 0x305411043318b7e 0x27e21adc63713fa))) (q (q (w 0x2e64407421d843a 0x22643e5435d8b82 0x226440a43e18fb2 0x8cc3ff43ef8ffa) (w 0x200c44c882c87e3 0x6b60d6821087e7 0x277453b81df0ddd 0x7c1f341df9a8e)) (q (w 0x271436b89a3055e 0x365c08d82b70d82 0x9ca08dc63700d6 0x1da139c63716fe) (w 0xfb448e859108da 0xabc00f810507d2 0xf6c4bb40038006 0x35c31a858d0b1e)))) (q (q (q (w 0x7e177863705ee 0x7c07680010005 0x2fdc12386c50d22 0xa3c1854003970e) (w 0x7e177834d1652 0x7c35e86970005 0x2372001cb870fba 0x2d0419a87dd051e)) (q (w 0x156c51940778692 0x2d3c2818a6b111e 0x15e403341058c6e 0x5141848126848f) (w 0x49e5fc83b906f2 0x369c5d784471065 0x74420e86290c56 0x237407f86050666))) (q (q (w 0xee4177824f0fba 0x19e40c286f481ff 0x19341be837b15b2 0x237401388db0162) (w 0xbbc1278aa30fba 0x32144ed82d0830b 0xdc0dd86ef020a 0x5141bc8bf911de)) (q (w 0x107412940378772 0xee441f8bbb155e 0x746129838e820b 0xa3e1dc892d05fa) (w 0xa3438281d118ad 0x41414780d30772 0xf942118648856f 0x196a17bc46d0a12)))))) (q (q (q (q (q (w 0xe4c47143358bc2 0x266c168437b8c6e 0x6ee0a28bf90376 0xbbc07f8a2b0665) (w 0xd6c33e40ff8772 0x2ac407680690d1a 0xc043b382f30052 0xa60e68b2905f6)) (q (w 0x18dc4fe8c1511d5 0x1a84037818c80d3 0x78c2aa86bd0392 0x2e1c2948b99043a) (w 0x109413941c994de 0x8ac477827f068a 0x87436241498292 0xb444741e394de))) (q (q (w 0xde4072826b00de 0x734594804e805b 0xde437781e3005a 0xb61dc8bf9028a) (w 0x71c1bd806f01c9 0x5141bc802d048e 0x1f72016c3b917f2 0x239a027c8dd03b2)) (q (w 0x15f417d40a5814a 0x207c44c87fe81cb 0x201c44c8830838f 0x7ac205865083b3) (w 0x86409741e38bde 0x1fea097c4e7028e 0x1d4a0a3c7ed1132 0x3a0f5c75f1132)))) (q (q (q (w 0x352a10ccafd121e 0x91e4cf821d8a12 0x56204cc0990c8d 0x146c273816b166e) (w 0x15c3fc4159832e 0x1d720cbc7f30ff6 0x144c54a427382b2 0x1d7c54b8545001e)) (q (w 0x5ac13982bf02b2 0x2a5c289835882d7 0x68a139c2bf152a 0x73403488371652) (w 0x50450287570a42 0x48e26e833d0246 0x23a450b88b30781 0x2ca413d81a3169e))) (q (q (w 0x18dc0e6806914b2 0x5064e587f080d3 0x1d5a0d6c1ad03e9 0x109405341f582b2) (w 0x1a053c26d154e 0x1fc5ab89b70756 0x84203fc4e7057e 0x2d2a108c5cd0716)) (q (w 0x9ee20a8d37148a 0xb46460848507f1 0x45403d8017000d 0x90200bc0ef0216) (w 0x3a077c4ed0122 0x55440486db0696 0xb443e580ef0f6e 0xf74048823709da))))) (q (q (q (q (w 0x8a2077c80105d6 0x9064008115821e 0x20242fb8a971b1d 0xbac12087b702aa) (w 0x3be40380ef1002 0x1f2c065c6690195 0x3be0e0880701de 0x124177825705f9)) (q (w 0x2b1407740498692 0x1ee40aa83ee8483 0x56a12bc80d03ba 0x39405285070de6) (w 0x292411580e911de 0x1ac177880f0fba 0xe5a052c3ef0c6e 0x1ee4052875509be))) (q (q (w 0x1f3404f880d03ba 0x3bc120880b04ae 0x3961e981c0814b 0x1ffc077c4e90421) (w 0x56e56280a50382 0x5a120c9f30f9d 0x27cc0524017813e 0x2960ad83ef1016)) (q (w 0x3c0adc4e908a9 0x12744d6834b0792 0xb2a12bc4e90122 0x29640a442cb861e) (w 0xd0416587bb0f6a 0xac4f882570c12 0xf4c3e14257814a 0x95e052802b04ae)))) (q (q (q (w 0x2140fe8b91115d 0x80c11480df0e66 0xbac01584e910de 0xb2c06587b08597) (w 0x37c3eb42cb8056 0x95c01582cb0f86 0x41c1584257814a 0x1fe0ce84e900fe)) (q (w 0x41e3b5823701f2 0xde402384c304ed 0x1c5c08d8b7f0362 0x1ac17786bd0d66) (w 0x11e42587dd0c6e 0x11c063814f003d 0x1f3c3e987c90fba 0x32c0838257014a))) (q (q (w 0xc0c01582eb02aa 0x4d2023c0a504ae 0x1f740738bc10476 0x6740aa87d7013e) (w 0x29401584e9008e 0xf4c479404784ae 0x181c052802b0456 0x32bc1d0406b82aa)) (q (w 0xf4c3d881b505f2 0xac063c86f09d2 0x173c2838aea820f 0x8ac477804f079a) (w 0x212c1ca88190eae 0x13a4120809f0112 0x41c03580a50056 0x11e02380a500d6))))))) (q (q (q (q (q (q (w 0xc4084807b03f9 0xc3c10182390452 0x60c11f404f85d6 0x17dc54b800f0972) (w 0x13c3e286db0cc6 0x1f0a035c4e905d6 0x1ae035883103e2 0x2f740cb83bb06a9)) (q (w 0x2a401385b300fe 0x25c15388dd01ce 0x15c40f8bff0fba 0x27c4177830309d2) (w 0x294015804700d6 0xeac1d4407f86ee 0x4ca044c4e9180a 0x4bc044810d1692))) (q (q (w 0xac274819d020f 0x46e1768091014a 0x11408d83e90ff1 0x9c2d98bdd009a) (w 0xa9c5ff88dd0152 0x20743ee80e7012e 0x1ac177807f1052 0x294015804709d2)) (q (w 0x1ae10887ba808b 0x13a404882ed020d 0xaac629407f833a 0xf9468583bb0152) (w 0x12f42b7839d08c6 0x9c2a282c90a02 0x23743f8881f01ce 0x13a41ca87dd012e)))) (q (q (q (w 0xac0ce89f105de 0xf4c035807f014a 0xac02384e9008a 0xac0638045814a) (w 0x32c3ec407f814a 0xe54418405780ae 0x41e01584e9103e 0x46e27483950f9d)) (q (w 0x46a0a7c9650fad 0x15c083814f12ca 0xac023804500fe 0x5fc09c4045814a) (w 0x15e0868047826a 0x1fe3ee80e70561 0x41e05283d30055 0x13a40ce810d00fd))) (q (q (w 0xafc00487bd06ee 0x29401584bf008a 0xe54412407f8122 0x13a408387bd00fe) (w 0x11440b80a50056 0xac1e987bc80ff 0xd52083c045014a 0x16cc0548bdd009a)) (q (w 0xa9c04b8bff03aa 0xbbc5a488dd0fba 0x205c03f87f3020e 0x11401584e91042) (w 0xbe402b404d814a 0x1f440da809f00af 0xac02284e9009a 0x4543db402b814a))))) (q (q (q (q (w 0xc441d5814a808b 0xbb404883cb048a 0x4da03fc045009b 0x25e1878117023a) (w 0x1cbc052c19901a9 0x44426a852100ea 0x30c07c80970f6a 0x1fc1bb804509be)) (q (w 0x3362022c58b0056 0x22c32c8439013a 0x108439781cf0bc2 0x31b432486150c1e) (w 0x86c23b87e50416 0x155c3e188f30ce2 0x1d2c3dd837713e2 0x1484533407f82da))) (q (q (w 0x1cbc0c5807506fa 0x155c487807f015a 0x5b43a587b506ee 0x1f142c5802b008a) (w 0xc5452f875e80ff 0xc3c087813114a6 0x162c015807f0406 0x29644f9814880ff)) (q (w 0x14a415c87bb0f6a 0x162c01589f100fe 0xbb410c407f808a 0x5b43e1874b0696) (w 0x162c01587c500d6 0x3162045c07f09d6 0x80c673823d0306 0x244275808b061e)))) (q (q (q (w 0xac2045c07f05da 0x25e07b8191195e 0x2e1c280874b180a 0xbb404583cf11de) (w 0xac022807f09d6 0x7e2022c3770b16 0x4a43ee81d30252 0x27c403fc02b11ba)) (q (w 0xaa045c0450b16 0xfcc0e38bff049a 0x114177858b0116 0xbec14682fc8117) (w 0xd242c58608813b 0x5f2022c0450116 0x226417582e103ca 0x71c2e6807903b2))) (q (q (w 0x14345e38c57038a 0x1141f0809f029a 0x5a045c58b0056 0x27c0d3809509be) (w 0x71c1ca8078802f 0x7ac04584eb009a 0x5e02283e1002e 0x4a4138829904e9)) (q (w 0x1ad4149408b8056 0x40404e40a98d1e 0x9c0ab40ad85de 0x40617782fd05f6) (w 0xa04080815f1801 0x1b4c0568849123a 0xbf44f880270152 0xac09482ef05f6)))))) (q (q (q (q (q (w 0xac009808a8153 0x162c05480168117 0xc401f4017808a 0x1ec2018c2e1035e) (w 0x21bc3ec893b14a6 0x1f1201fc045002e 0x2a42054c04f064e 0x9643e1814309ea)) (q (w 0xb4c33581b30566 0xe44113829f058e 0xac2ab89df02f6 0x3dc05481a70b16) (w 0xfc022801710de 0x1d2c159875e820f 0x7fc1b280b2822b 0x2ce25f8603058e))) (q (q (w 0x2cc3e2866b0765 0x2a408383af058e 0x162c0158557034e 0xfc022801710de) (w 0xb8456e87c48153 0x23cc5e3404f809e 0x13c1e8858b0056 0x21bc01f80a9022a)) (q (w 0xefa01fc045002e 0x1ec411e81fd04ca 0x24443787d91276 0xc40f6404f85da) (w 0xbb402781c3075a 0x5c437803f0122 0xc62c5802b008a 0xf8415981dd1011)))) (q (q (q (w 0x11400b8031062e 0x14a40948100802f 0x99a01fc02b0063 0xfc00b404f823e) (w 0xc7c3d8403f8b16 0x162c01580170a52 0x2a6022803f10de 0xac00b85290645)) (q (w 0xb84022886f0b16 0x2ce05481a7007e 0x113414e83830c49 0x7fc2d18c1308b2) (w 0x2cc1d782550bf6 0xfc43784bf0e96 0x2a417082eb008a 0x8a41ea80c48167))) (q (q (w 0xfc43782e10166 0x1d2a059c0a9008a 0x2cc335831f032a 0x5c294864b0aae) (w 0xfc437858b0056 0x5c5c380a9008a 0x359a059c58b0056 0x2a040c1811f01f2)) (q (w 0x70c1d6874b1b7a 0x2cc1ee84eb0122 0x162c01580170a52 0x2a4022803f10de) (w 0xec442d8730807f 0x44426b80d50266 0x3e4461874d0322 0x137c02680c30f92))))) (q (q (q (q (w 0x1142c5802b0f96 0x5c31b8303007e 0x21413c807a809b 0x8f2042c0f7007e) (w 0xbac04f80850552 0xdd2042c04d05c2 0x2ce3a980a989be 0x27c01f819b010a)) (q (w 0x27c0ca4085809a 0x155c042866b0166 0x5c325858b0056 0x230c026809f007e) (w 0x5c31b858b0056 0x13ac0cd804e802f 0x1ec2027c091009b 0x1eda042c7cb03ba))) (q (q (w 0x5c042886f07a2 0x21bc0548045007e 0x11401f8017010a 0x5c03f87d0802f) (w 0x1bbc10e8200807f 0x304429385230d8e 0x2ffc06781010686 0x4a41778aa303f2)) (q (w 0x11e417b8d74808b 0x181c0d082e90e62 0x114094874d0fb2 0x27c401f83b901fe) (w 0xe3410740858a4e 0x1f5c338801307be 0x1143ec8557010a 0x27c401f83b901fe)))) (q (q (q (w 0x28d412940138a42 0x27e417b8027069e 0x4c6368b291a22 0xfc1dc824f05de) (w 0x1143e4810113e2 0x4e4f8803f0252 0xa5414d89bb0515 0xfe17781f30506)) (q (w 0x19fc07e82af1615 0xc64362830b0c9a 0x109402c408585de 0x31b44fc83e3126e) (w 0x27c4274819d010a 0x27c407f824f1692 0xf8a02cc3b9007e 0x67404281330b8e))) (q (q (w 0xfc02c883f01fa 0x1f2412780ff0772 0xfe4f884e91692 0xb2405889db01b9) (w 0x93c0c288db072a 0x9c1778aa301fe 0x37202cc8dd0fba 0xe54685870501d2)) (q (w 0x15c423186630ff2 0x1f7427482ef0ade 0x1b12042c545033a 0x2644fc87511a52) (w 0x93c04285010a36 0x1f7401382ef1546 0x1fec274805911ba 0x13a4015803f00b2)))))))) (q (q (q (q (q (q (w 0x4e00981c113e2 0x22c3ac83271049 0x208441387f30252 0x2b6201fc377002e) (w 0xfc12780ad015e 0xe9418c40598252 0x247425882810992 0xddc0568ad91092)) (q (w 0x164094824f0fea 0x1564685403f807e 0xfc302810111ba 0x1fec3a883270ff2) (w 0x4c177812900b2 0x6d42748056807f 0x27c01f80578382 0x1c41f540138026))) (q (q (w 0x223c1da84650d62 0x15e450c86350c72 0x92c344800501ae 0xbbc55186c50206) (w 0xd0c3ee88dd004e 0x762002c16d019e 0x157c39b8d0b0342 0x1430281770316)) (q (w 0xbbc0b688dd03d6 0xbfc0a388031012 0x71a002c0170026 0x202426881d901de) (w 0x16c5068a60807f 0x2a7c55c81d90cc6 0x354099873700f6 0x15140ce87cb0606)))) (q (q (q (w 0x35ac1c040599012 0xd0c0b7860504ba 0x3a402c80fd1092 0x2374013803f0ea6) (w 0x1ff42748b490fba 0x200c17787cb000a 0x1600b801305fe 0x1404f819b0129)) (q (w 0x208403f40058026 0xc62009c0170fa2 0x43442483ab07c6 0xc0c0c882b101fa) (w 0xcfc0338b4909d6 0x27c43e7874d0af2 0x4c09489f1008a 0x5a41ca87d6807f))) (q (q (w 0x1163e787d909d6 0x13ac0b5835303e9 0x2644fc802080b3 0xc0c0c18d6b0562) (w 0x28ba010c7dd01d2 0x841c0837d04ba 0x27c4013805901d2 0xbbc5a487dd11ba)) (q (w 0x704009804509d6 0x132009c005007e 0x2440098021813e 0x21341584013800a) (w 0x7414f83810306 0xafc46d800903ce 0x23740ec81c5004e 0xc0c5a482110fba))))) (q (q (q (q (w 0x4f4401809109d6 0xbbc3e58bff0af2 0x4c17f8005038e 0x140488021002e) (w 0x2eec3148cd0800b 0xbdc55786471066 0x1f4c098874d0a1a 0x5c3e883b90f62)) (q (w 0x339c1ea80468027 0x16cc5828234803b 0xbf417d80e7038a 0x4c06381c0804f) (w 0x1d62009c0050f92 0xac0b6803f8262 0xf62022c0170f7a 0xee441f8a2b1302))) (q (q (w 0x27417881f6809b 0x2864142804d1426 0x15e40338bb11356 0x1660988750809b) (w 0x5b402680678f6a 0x27ec19b80ec809b 0x606980010086 0xadc04e81d10131)) (q (w 0x41417b828f0002 0x13403380018772 0x4c02289f102da 0x12e400a4043800a) (w 0x198c274819d0b6e 0x1363e287c3002b 0x9c18a86331709 0xe041be829f0682)))) (q (q (q (w 0x134187801d0306 0x13a41a989ab03ce 0x9e1e987bb0772 0x70401383d30f69) (w 0x1400980450086 0x1ec4437894e8027 0x1d2a013c0050fb2 0x10e275816d012e)) (q (w 0x12743ed8abd07f1 0x2402181c104e6 0x1ac3e182bf0696 0x13ac00280170f8a) (w 0x10e01380130122 0x30141b180e70779 0x13ac05a85010a12 0x15942358c86809b))) (q (q (w 0x2bbc4f8804d0a4e 0x740c1809102da 0x394026c30f09d6 0x4e0218013004e) (w 0x892013c0f9026d 0x2ec13785971426 0x185451f86291456 0x14243be8b7918da)) (q (w 0x242401183eb0846 0x1f0c105847700c2 0x1ef41dc87bf0736 0x140442f4043802e) (w 0x20fc5dd8521155e 0x6d4274804701fa 0x1f143da80430382 0x27c00280170f7a)))))) (q (q (q (q (w 0xf6440f40438026 0x143417b8aaf1066 0x1fec1dc86070ebe 0xe6c0988017104e) (w 0x4c02180df0382 0x242417b802280cf 0xee4105847700c2 0x129c41387fb1062)) (q (w 0x70400b8067036e 0x13c009804301be 0x7aa009c013013e 0x143db816d0262) (w 0xf4c3fe40238026 0x143db80230087 0x8e00987cb0026 0x4c00281310f6d))) (q (q (w 0x1d4c11881c680c3 0x143db808f00c2 0x4c011837700f2 0x1f244258308800b) (w 0x4e5cc87d10f62 0x5142eb8bf9111d 0x191451487b50002 0x3640098b2d008a)) (q (w 0x14a446189f114de 0x60028637002e 0x1ec43e480ff024d 0x35ac28840138fa6) (w 0x16fc212852f0a5a 0x8ac477883706fa 0x8e01580130692 0x8ac01b81bb10e1)))) (q (q (w 0x4c01187bf0f6a 0x600280010056 0x24ac3598bf90d85 0x25dc1dc85ed06f2) (w 0xc43de87bf0f6a 0x1402b80170a52 0x402000c001013e 0x76c47740138a52)) (w 0x1ec43dd8a2914b2 0x230c5cc80130f7a 0x4e31b80170a52 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7896107283534559223848),(1,21103644623548494276495640568260837420),(2,117656200323112),(3,9798992004),(4,8560325195776761331845),(5,52),(6,118210990366760),(7,14631420108),(8,127007083388993),(9,58035154528355515491590184),(10,17114734817),(11,15502581800),(12,77380661380305078804029600),(13,17614319648278997054983545953552842756),(14,972878686864015400),(15,4685738737340367732757),(16,110513871716392),(18,569519521424225362099119063190),(19,972878684649226374),(20,314468810239277472299646001180),(22,314470623812609461662968619049),(23,1013416031312281672),(26,980480550526275326009686409220),(28,247725470450524196),(29,4685950429614276354065),(30,534838459464552835211485028361),(31,1035928526454587420),(33,963870932014383144),(34,459402899744006184),(35,972878685320429608),(36,4685860340027999297565),(38,60755274380863090698133544),(39,110513872109608),(40,118761685328007),(41,7969849224939078680722),(44,900820535620206620),(45,77380661380305078804144288),(46,86321394720868),(47,109414159147143),(49,8117436673482015531153),(52,2576143350272822967997792627630121),(53,972877582653898805),(57,178277874279734295862272114692),(58,436900845800923153),(59,69823350890549),(60,963839597006733376),(64,77077913330979721054494865),(65,2576145826152384921837887769985065),(68,9482671412708807606405),(71,963876435411075158),(72,13490004008),(73,7379346223155702169641),(76,6174449709),(77,8855144300245668626532),(79,12953526312),(80,9408758316381741752465),(81,8080543185334462185604),(82,7969858231036607103121),(83,454911395952500777),(84,118210453504040),(85,4685981962510329921594),(86,391843407707996183),(91,508963389318750249),(92,8892235973168259457064),(94,3800322043399268081672),(95,15101255881),(96,1148549861475885239),(97,127008090284167),(100,9445881507354026573984),(101,16175079617),(102,549710666447451442302384504872),(103,34088551882780),(106,65289078628657383081148561),(108,67076719624269),(109,1405100772751495792997953703037651284832624661),(111,123708011634728),(112,1035941177416278183),(113,131948912115776),(114,117660025880616),(121,14832746653),(122,972863841242325125),(124,1220742),(125,981903479848280197),(128,423386197420056604),(134,1237124),(140,12282208403),(144,131954348261448),(145,35727079465518756944177870594761891868),(146,279806488991775933403431870505),(147,38387305946426697996230700),(149,968375085693116566),(150,8486470657790193360936),(151,140752589496480),(152,12282208296),(160,900782052713340969),(164,314470623812604958063341346860),(170,69825834000439),(172,123708548292756),(173,15101288656),(174,314468810091798115645391298613),(177,1148541613528064160),(178,68010194785492773331107885),(179,571986292754423846),(182,6510092317),(185,596754504224621553448043896977),(188,549493036447866899),(192,508960090381541455),(195,53331481567249),(199,292768064330965033),(201,126453837250588),(207,118210990080145),(209,32038895686787773938122796),(213,9445602261634724896913),(214,4132521074258675613716),(220,2150150837085366486082543937691666),(222,508960090045661213),(223,218259904036963),(224,15034138720),(227,8456536150),(228,172882053737965715336367424310213909774377),(235,277331515718223329419927584784),(239,122408425186410817879539741),(240,15101100189),(241,572013783833501737),(245,85770363387932),(250,1013420427009884188),(253,2150158273491089243907087965470759),(258,314470926044064365320262295593),(259,4564086920333338493991056819093558),(260,127005875363990),(262,436899197473005597),(265,105565532897321),(270,1837526928593756238),(273,1008859096780546089),(277,1040492),(278,702623667833872412),(279,53329870954516),(280,62129185759261),(281,118754034229289),(291,123314344747332800090832928),(292,4169324478868675223593),(296,963832448436052009),(300,12483674284),(303,1008906378532003881),(304,436896997912944672),(305,1207024624592855044),(308,123314344715804304164331537),(309,4132521081956934975547),(310,59380406329385),(317,4381532826993217757468535107788841),(319,8523358255),(323,53332421566486),(324,17614299407966004568997295143988035588),(326,166648580919173126),(328,2287643992259031171093),(331,1013416031312650268),(342,35737148137504),(343,37936842579973),(344,65289410715098801425793172),(346,864776898885722176),(350,7969921287480918933648),(351,132506789158952),(352,34156176213198993059332125),(353,14430101705),(354,277330607695589446404865884176),(358,33853944789819433645621292),(359,9445818439364641030301),(362,127008090284239),(363,972895726945312901),(364,571992890495377449),(365,10000039964),(366,972883634666340499),(367,53332421566544),(369,2555863416548474960964812762611753),(370,9445881516148374560913),(371,2576145826152938387215441440710697),(378,2576128492271419804497496137646124),(379,53331481927750),(380,1013416031379562536),(386,2292174757820628459961609578004519),(390,30240126902313),(391,12416639016),(393,26296165957179614718738436),(395,100064014549046),(396,38085074315869460088864812),(397,178279385437004310549113151494),(402,864726316518645801),(404,72542928523087709561487401),(405,963817602948702249),(406,4685936901221664596009),(407,1040450275608289415),(408,7181082665),(410,140754602672239),(412,38387305914903150744666174),(413,972890782699856005),(414,972877578694467625),(421,1085486271211053096),(423,436894794996826116),(424,69824290562056),(427,311995045965484584926154498094),(430,123153826013271),(433,262470492037476332243100368916),(436,65289927223913072338960438),(437,6752256010987735072819),(438,572013784035090505),(439,9408920467961177104544),(440,277331514832676017345067860009),(445,4685909891719534911533),(447,508960090381066257),(450,118761014763677),(451,153825742729865028455376667803842213388306),(452,463904850171043881),(460,72543851193610551338565832),(470,905329640322867336),(475,70125667436412475209220228),(481,4685909879623900274705),(482,118209781727328),(483,7969898751339095310469),(486,69826572378191),(491,17614238553306833221343082953000189974),(496,105561572687936),(503,123153758814294),(504,972895173027995689),(513,1837526928123871308),(520,14899929238),(525,140203907473601),(537,100615448461398),(595,17114341559),(604,9445818456959042035872),(638,118210050556051),(678,118210453504183),(701,172882219891460233667199165023068495167492),(731,1153045214363582624),(734,64987179260195144132116628),(740,98531217785703672605704233),(749,13429734148748914294828),(785,69826572312624),(806,47832917008403),(810,69521204589664901857984660),(825,213856219611140),(828,218254266122244),(832,224851335888900),(837,3350797),(846,3350811),(850,3910948459698194644998),(864,1783483730447679532),(867,1842030525603495980),(869,544753163966507772854312009872),(875,8523472967),(878,3252549),(883,2150187986168168849249794175631432),(884,3318087),(888,1783483732595425356),(893,118757188673605),(897,80273342496868),(921,864791743903596608),(927,69824827506767),(930,15101255878),(941,65289632116567778966773893),(947,55529901039657),(956,391858250309730311),(958,53331481927712),(974,972863841108107399),(1006,3691421716),(1045,55617339782623201728381015),(1051,8523595838),(1056,302088200883787143912926838834),(1059,51682885394454),(1061,69822679785517),(1062,10134519894),(1064,1013428675763421320),(1072,1148541614803321025),(1074,56630687965263),(1078,119309897105472),(1085,105563921317916),(1090,14899929271),(1095,32039854985043497118449708),(1100,2089175),(1105,1842001935952134150),(1110,963858837386477632),(1112,62125964107817),(1115,1153061707440652496),(1121,8188076061),(1122,1004420927826411592),(1125,972888030498160785),(1126,7969898769482849108113),(1134,3691421732),(1137,572010484829143110),(1139,34088551882790),(1143,1040476),(1146,633898146676441616215547707565),(1159,17114554525),(1160,22542538678277),(1162,26391030702085),(1166,30240126844950),(1170,454892702174330888),(1174,6174449684),(1187,66498004403236016451911820),(1215,7969898764533436227717),(1228,436889300593090577),(1236,56631627399206),(1240,1080943082117406761),(1241,106115221610662),(1251,55528894382121),(1253,62129185398825),(1254,62129185718308),(1257,29140078370836),(1259,62126769381408),(1266,1004420928095387712),(1267,391843407506776071),(1270,7584178256),(1272,107),(1275,876636),(1276,753723),(1298,8523702366),(1300,69825297129531),(1305,69823350923296),(1313,127008023060630),(1324,8523653165),(1329,38085074311363111413989420),(1332,972895730502393991),(1335,69825498636335),(1336,454893802491289620),(1344,53332622442525),(1352,77076031272140709898616880),(1363,55531511652393),(1365,53330676359185),(1367,753747),(1368,126112335646474244),(1373,69826572509246),(1377,55617339782617703767531593),(1378,1843415),(1383,508966138030718993),(1384,8486475169636828758150),(1388,247727118442708998),(1389,972878685320413319),(1408,8302034753247350358097),(1419,120411020517526),(1420,118761685901462),(1422,62126769553449),(1423,1153061708514517182),(1426,391853304319385607),(1428,3959857188),(1431,9999654962),(1437,1153061706366836926),(1444,9999671349),(1447,572024229798355023),(1452,7969898764534979756167),(1453,140200014823574),(1455,633894821650777292973150888096),(1475,8523620381),(1484,69826371133527),(1491,127008023060627),(1493,55529028624425),(1503,47832447107091),(1506,53331213131793),(1507,7248551965),(1516,62127776063527),(1525,508967237542551600),(1531,572013781216305199),(1543,69825498636350),(1544,14905446628856175190060),(1551,454892702644117512),(1567,8523710556),(1575,51682885427219),(1581,10805313564),(1588,262460819782225059435908317188),(1595,15101255863),(1603,10804756496),(1607,62129185521700),(1632,752156666665181192),(1643,436889300727111688),(1645,508946894631018513),(1647,4169401049959085973521),(1651,972878686864015496),(1655,328789163828887559),(1656,3431418694817707868166),(1672,3959857172),(1676,14905541226988472442912),(1681,571987392802971689),(1691,463901001746030614),(1699,436891499951816733),(1707,418863904819781661),(1745,7181492262),(1758,53332622417937),(1759,968374535534575763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2508842 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x43433682bf0111 0x6745a482b1025e 0x70404884eb0c96 0x8e00280010026) (w 0x14040ce815b040d 0x1f0c477834b093a 0x4c0e0802300d6 0x8400084eb000a)) (q (w 0x1f42000c0010122 0x41818017008a 0x1f240b680588027 0x4c072830f1586) (w 0x21ea009c001000a 0x60c02685291502 0x39418784eb003a 0x4e00080050026))) (q (q (w 0x8600b8b87007d 0x845618b8700b1 0xedc0134021861e 0x48415f80b90012) (w 0x60c54087591056 0x13ac04883ad003a 0x704294802107ba 0x1400b801301be)) (q (w 0xce2000c001061e 0x20dc21284f10ab6 0x200c1be822b11de 0x4c43a940098692) (w 0x243db816d0027 0x1edc0218001000a 0x2600080050012 0x212c5fb88030005)))) (q (q (q (w 0x440087ed000a 0x21340234003802e 0x1ff445684e905f2 0x243e5809f0006) (w 0x1f2c04f804f0002 0x4a001c0010012 0x1edc0478005170e 0x400487cb0006)) (q (w 0x1ef40aa87d08003 0x231403a87428007 0x3342de80d50a42 0xa441a081110322) (w 0x39c46e816d03d6 0x137c1f088990fba 0x1600084bf062e 0x12fc0028ac507dd))) (q (q (w 0x16f432a40058002 0x2e1c3a681910222 0x426f80171692 0x1cba004c7b1000a) (w 0x4440c880f701aa 0x5b45a7874b0076 0x137c31b80770006 0x1400b800913e2)) (q (w 0x2b143e640038002 0x1dc56287b88013 0x400180090002 0x2a40004003800a) (w 0x34001c003013e 0x5c444240058002 0x5c26f8047025a 0x40018117061e))))) (q (q (q (q (w 0xcb43ac4001800a 0xe000874b0e9a 0x4dc07380f7045e 0xc5a002c0010426) (w 0x39c25f80050fba 0x290c0008213026e 0x6442de40058222 0xa004c10b01e2)) (q (w 0x2e9c0048003970e 0x14043807d000e 0xf8405e87428013 0x2e9c0048827062e) (w 0x234043807d000e 0x226425f800500ca 0x290c40640058002 0xfbc3e6832d0222))) (q (q (w 0x425f80050f72 0xc0c8812a800b 0xe00082130222 0x41e18049190d) (w 0x77c6434009897e 0x346400487b500ea 0x104409a85210306 0x44f880c301f2)) (q (w 0x1bec1f440098222 0xec403281830ac6 0x135c09b81350a42 0x44406180f90822) (w 0x410980090f92 0x292001c0050006 0x2aac07387430222 0xc18b83e10fba)))) (q (q (q (w 0xe0008899097e 0x1ee41f782d90f99 0xa002c001097e 0x1cea001c00509be) (w 0x3e40cf8aab0466 0x17a002c00114d2 0x135c442865502e2 0x2cbc004c11715a2)) (q (w 0x2c6426b80e106d6 0x144428521022e 0x46407d8368800b 0x2e1c643400d8606) (w 0xaec47a881c8027 0x87c11081cd053e 0xc740f3859b0b3a 0x13f46df825902ea))) (q (q (w 0x5e08b82090002 0xda416b8b870e4d 0x4c0998065002e 0x2c5c337800d1556) (w 0x2264002832f01f2 0x135c44280010606 0x1600181171632 0x26a40f3836b05f5)) (q (w 0x290c3e787d1039a 0xec444285210002 0x4e001811709ae 0x274c68881a305e9) (w 0x2794004841901ce 0x27c43e881e306da 0x221429080010606 0x1400987c90006)))))) (q (q (q (q (q (w 0x2c5c00682b48013 0x2c640028009065e 0xf12002c003022e 0x2c6400640098466) (w 0x6440998b1700a2 0x24000400d822e 0xa002c0050006 0x14845404009801a)) (q (w 0x240f58189110a 0x12fc1f08899102a 0x1a92001c003000a 0x1041be838104fa) (w 0x39c4f8800101f2 0xc07b81eb0312 0x12fc00283e1102a 0x3e2001c4df1132))) (q (q (w 0x84c428813500aa 0x674088874509c6 0xc63b80010006 0x178c13d80008007) (w 0x3c46580a2800b 0x261c2833b01ee 0x245c38bab0ead 0x44427280030002)) (q (w 0x296409140098586 0xddc00487bb170e 0x97c00083310006 0x2eac0e340098002) (w 0x12fc0048317001b 0xaf2004c0bf0002 0xb0c0048321119a 0xc27281110336)))) (q (q (q (w 0x30fc20c82cc8013 0x153c2a4821d001e 0xd041a680250d8e 0xe245d58b4f1b46) (w 0x348c186800903de 0x66c08886370002 0x64c32a40138006 0x4440048b870026)) (q (w 0x202a009c0030336 0x2eac1a080250a7e 0x44400080090712 0x1400980030336) (w 0x41198816800b 0x12fc00684df000a 0x3dc32a40058002 0x22643e28b870e96))) (q (q (w 0x66c0888009000a 0x2aec3e140138006 0x2d7c01286690682 0x4c3dc87450a7e) (w 0x1ef444c87c50012 0xc0cd8111000a 0x18c049400589be 0x4e07d80f3000e)) (q (w 0x2e1c00bc2330ead 0x4c00684df0002 0x66c58b8b190266 0x2400184bf0222) (w 0x1406180f90002 0x2b14111400d89be 0x2006c001001a 0x1ee400684e3067a))))) (q (q (q (q (w 0x3dc0098132803b 0x1d2c58b82d50186 0x40048b8709be 0x226400687c5000a) (w 0x74001819b0222 0xc842a64005801a 0xe62001c0050006 0x22dc2db85191676)) (q (w 0x58c43080cb06ce 0xc19540058cce 0x108c1f640098002 0x1324324841f0b92) (w 0x8741eb8215042e 0x149c69b891d069e 0xa340e586c70dd2 0xd1c1a18c110202))) (q (q (w 0x63c3ee82fb02da 0x417789e7061a 0x44f88009064a 0x12c451821c801b) (w 0xbcc42388e30e7e 0x140c05583710c66 0x23bc11580d9068a 0x18dc6078b990a52)) (q (w 0x1eea009c00114de 0xc3db8001014e 0xe8c3bc8ab0803b 0x1d9c180863305e6) (w 0x8600081cd138e 0x1ec40b6801d0f76 0x36001800d0f6e 0x13a4000800307e1)))) (q (q (q (w 0xcc0f08756803b 0x316c56d813b000e 0x23740dc80d101d2 0x2d2411983470686) (w 0x13a4000818f0fba 0x1f3a011c0030382 0x84c00e80230466 0x704274800113e2)) (q (w 0x13a419e8003001a 0x4001800d0382 0x7600f8d10801b 0xa1c26586d702b9) (w 0x1f7433c8911060e 0xd7400e8c4f0d82 0x348c5c38c0f0a52 0xbbc4f38557061a))) (q (q (w 0xe14007401f8002 0x1fc420d890f09d6 0x45d5881f0eae 0x1ca011c009003e) (w 0x239c2ed827d030e 0x6e43408c690e2a 0x237407480eb13f2 0x2eac3ee850d178e)) (q (w 0x279c18681210046 0x8e00082ef0012 0x149c4fc850904d5 0x33c08082870632) (w 0x7c000830d015a 0x1df41308246804b 0x1a7c110806f031a 0x72c340867304fa))))))) (q (q (q (q (q (q (w 0x7a401c8bbf11ce 0x417789e7004a 0x9e5d58000804b 0x107c17b84c30ac1) (w 0x31a438a891d0bb6 0x3a407589f90d02 0x943ee850d178e 0x279c1868023004e)) (q (w 0xddc004800105de 0x27e428488408047 0xc6425885270c76 0x2b640808d37050e) (w 0x279c18680ad019e 0x2400f800105de 0x2efc18d402586ee 0x7a401c822108fa))) (q (q (w 0xbbc4f382a50492 0x193467840278002 0x29c464789cd06ae 0x9c0de8025039a) (w 0x279c1bb8023024a 0x2400f800105de 0xfc2004c0010662 0x400481c109d2)) (q (w 0x32c090401f8006 0xfb413482c48047 0xabc036891506a2 0x18d43ee8313095e) (w 0x1b0436381bf02f2 0x18dc69182ef003a 0x76000830d024e 0x141c28783510511)))) (q (q (q (w 0x3a407588ef007a 0x743ee88dd01ce 0x8c5d5800105de 0x70427481b506ee) (w 0x7c00080030012 0x740658828803b 0x7600180090382 0x1fc4011c2db03e9)) (q (w 0x3a4075857a804b 0x9e00087dd11ba 0x9c012812705cd 0x13a40008233061a) (w 0x2c02012c0030382 0x28944f685010a42 0x6d400e802513ee 0xc00481c109d2))) (q (q (w 0x1440f401d803e 0xd2002c4e9036a 0x74002401f8cf2 0x70427480010466) (w 0x16001800d0012 0x59c323850303f5 0x401681c906f6 0x1eea004ca6f0c6e)) (q (w 0xddc00081c100d2 0xc00287bf001a 0x143e1800d0196 0x9600287ba803b) (w 0x143db80a70001 0x2a9a013c0250006 0x9401380210a1a 0xc3db80010382))))) (q (q (q (q (w 0x13a400c4027800a 0x1f143328027036a 0x1400687c3003a 0x144e58024800b) (w 0x2aac00040058002 0xeac3ad833a801b 0x23409984330033 0x760d280f709d6)) (q (w 0xa40f38b5b1011 0xe8c17985d70036 0x1d9c4e3826d1652 0x1fb408787ff039a) (w 0x40068737003a 0xc3a98803000a 0xc0c03487fe801b 0x3400280791006))) (q (q (w 0xc0e080010006 0xc1288000801b 0x8cc000400d801a 0x3400dc4e90ffe) (w 0x760b6800d8006 0xc00e801b0381 0x345c380788037 0xc00287cb011e)) (q (w 0xc000801b04a2 0xf74053873a801b 0x6e000800d1556 0x6c39a80210e75) (w 0x3400181c11556 0x64381401b8002 0x23409981090226 0x405387f109d6)))) (q (q (q (w 0x69407b800d000a 0x251c0b98160803b 0x284040851d0936 0x207c40e837300ba) (w 0x3dc0d2801d0042 0xc0c00181c10026 0x341bb89f1000a 0x8405340258036)) (q (w 0x1d5a013c00d0002 0x2faa012c027004a 0x1d5c00e881f066a 0xaec58e86710682) (w 0x6c01380250c0e 0xc0c00181c10026 0x41bb89f1000a 0x3240074013801a))) (q (q (w 0x3e331805b0972 0x5440f802d0291 0x1b2c12d80230fe2 0x207416d837713e2) (w 0x1d5c28d81e10352 0x400684e90466 0x1740b2401b8026 0x9fc5148425059a)) (q (w 0x207c290822b11de 0x6c251800f0ade 0xb6c40e81a90a36 0x13a411983770eae) (w 0x1fc2007c0010026 0x13a4119802319b6 0x400781e1073a 0x3d404d401b8026)))))) (q (q (q (q (q (w 0x6c39d810f0f3a 0x13a4119800501ee 0x400786070026 0x3e000800f045a) (w 0x18dc29480d90011 0x2600680050606 0xb7456d897f000d 0x69c19080f709d6)) (q (w 0x4cc03e80068027 0x21b40878119078e 0x6e0c880f70f92 0x19943f880690ff5) (w 0x64400d82cf0026 0xcc4002830301c6 0xa8c0fd401d8002 0xb7c60f892519ae))) (q (q (w 0x266423c806f073e 0x1418187310f9e 0x8e000800d0662 0x963328021103d) (w 0x9e002800d059e 0x1d040378cc11365 0x8c1908027103a 0x1400e80090322)) (q (w 0x760008331001e 0x23409980190e65 0x69407b87c910da 0x4c05387f08033) (w 0x3400280010032 0x3401087ce8047 0x70400e8023004f 0x32014c00f0006)))) (q (q (q (w 0x1419081ab004a 0x94010881c804b 0x7401180290012 0xcc400181c1001e) (w 0x12004c001001a 0x4c194401b8036 0x1430380010036 0x6400981408037)) (q (w 0x4e00080050036 0x1bc2e783050441 0x1cec4d88acf19be 0x181c19880050606) (w 0x44e58001001a 0x200cc0030382 0x129c335401b9396 0x6c3e783210356))) (q (q (w 0x2430380130032 0xc0e0800f000a 0x2d6404380068013 0x13ac19082dd19ce) (w 0x1d3400287510336 0x1d5a003c00f0012 0x3400480070042 0x3dc0ac87c8800f)) (q (w 0x3c0038005052e 0x1c0028297004e 0x1c2748017001e 0x260b680078002) (w 0x158439e886503ad 0x197458f85211b7a 0x1f3c332836105ca 0x2e1c0538099103e))))) (q (q (q (q (w 0x14071850d178e 0x2400680070002 0x4fc1318152801f 0x1b9c34e868b0aba) (w 0x2dc20183611522 0x207c3148639054a 0x2abc07580e90b9e 0x27c40c089f906fe)) (q (w 0x2e1c46181bd0f9e 0x8c4286822f178e 0x40028009001e 0x3400181c1000e) (w 0x271c1d38b248013 0x3ac07482f10d02 0x1bc41b1888f0dba 0xab413082a10806))) (q (q (w 0x6244f883811a8e 0x7040038001041a 0x3e004800d0006 0x7042868aa70f9d) (w 0x3c00080070006 0xa94677801e801f 0x6f40c085cf17b2 0x2f1439d401388ee)) (q (w 0x7042868aa70012 0x5e00380010006 0x5c40f866505c9 0x2a9c5c3800f000a) (w 0x70400080070a1a 0x1434553881d0006 0x1c00080030382 0x27c407580e90026)))) (q (q (q (w 0x24286822f178e 0x3400080030382 0x28cc1664003800e 0x143c0d68151055a) (w 0x411588ef04fe 0x2400a881e8013 0x13a4119802f0f9e 0x1400080070006)) (q (w 0x13a40008233103a 0xd14160400f8006 0x8ac477827f0c46 0x4e00082bb163a) (w 0x15141b780110fe1 0x275c0c18013103e 0x13a41198607000a 0x4003800f0006))) (q (q (w 0xb741af8052801f 0x3c3e78321036a 0x13a400080050466 0x2440f400f8006) (w 0x400184e90466 0x260018015000e 0x13a411980cb0f9d 0x207400480010006)) (q (w 0x400184e90466 0x24b44fc80da8013 0xc2ab80050606 0x3c006800113e2) (w 0x4600380090026 0xa043788cef0cf1 0xb8c53182f308ce 0x5440e58d1105fa)))))))) (q (q (w 0x44283850f1aae 0x2c7415d89d70026 0x22c400780050606 0x400389f10012) (w 0x90c0bc83868023 0x141c3788083037e 0x23bc1e682050b9e 0x1418186370456)) (q (w 0x13a41198009001e 0x400389f10006 0x207a003c011001a 0x4400387cf0182) (w 0x13a400486070466 0x2c00080050006 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h33 h44 h52 h58 h59 h62 h64 h76 h79 h106 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4126,(R u1 Z3 1),(R u1 Z3 1)⟩,Z970,(R u37 Z1885 37),Z2849⟩,⟨(R u76 Z178 76),(R u21 Z1140 21),Z2034,Z3327⟩,⟨Z532,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2329,Z3703⟩,⟨(R u79 Z776 79),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2560,Z4018⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4148,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1910 37),Z2908⟩,⟨Z293,Z1187,Z2056,Z3470⟩,⟨(R u79 Z556 79),(R u76 Z1426 76),Z2382,Z3854⟩,⟨(R u79 Z812 79),Z1725,(R (R Z2642 u113 113) u123 123),(R Z4040 u90 90)⟩⟩,⟨⟨Z88,(R u21 Z1046 21),(R u37 Z1969 37),(R u62 Z3166 62)⟩,⟨Z391,Z1203,Z2183,Z3521⟩,⟨(R u79 Z645 79),Z1553,Z2416,Z3914⟩,⟨(R u85 (R u65 Z862 65) 85),Z1785,(R u37 (R u21 Z2716 21) 37),Z4060⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1083 21),Z2009,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z437 65),Z1226,Z2254,Z3639⟩,⟨Z719,Z1586,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3982⟩,⟨(R Z932 u114 114),Z1825,Z2806,(R Z4088 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4132,(R u65 Z19 65),(R u65 Z19 65)⟩,Z980,(R u101 Z1891 101),Z2863⟩,⟨Z183,(R u21 Z1144 21),Z2044,Z3357⟩,⟨(R u76 Z541 76),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u62 Z2343 62),Z3755⟩,⟨Z793,Z1640,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4024⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4154,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1021,(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨Z333,Z1191,Z2060,Z3489⟩,⟨(R u76 Z600 76),Z1447,Z2388,Z3899⟩,⟨(R u76 Z816 76),(R u106 Z1749 106),(R (R Z2646 u113 113) u123 123),(R Z4044 u90 90)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1060 85),(R u37 Z1974 37),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z401,Z1214,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3545⟩,⟨(R u79 Z657 79),Z1560,(R u79 Z2421 79),(R Z3944 u90 90)⟩,⟨Z896,Z1797,(R u101 (R u85 Z2742 85) 101),Z4067⟩⟩,⟨⟨Z151,(R u85 Z1105 85),Z2019,Z3310⟩,⟨Z465,Z1230,(R u106 (R u76 Z2262 76) 106),Z3649⟩,⟨Z723,(R u79 Z1591 79),Z2466,Z3988⟩,⟨Z941,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2814,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,(R u101 Z1896 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u76 Z187 76),(R u85 Z1159 85),Z2048,Z3417⟩,⟨(R u79 (R u76 Z545 76) 79),(R (R Z1367 u59 59) u155 155),(R Z2351 u42 42),Z3810⟩,⟨(R u79 (R u76 Z804 76) 79),Z1655,Z2613,Z4028⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4164,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1033,(R u101 Z1938 101),(R u57 Z2927 57)⟩,⟨(R u79 Z344 79),Z1195,(R u57 Z2080 57),Z3496⟩,⟨(R u76 Z612 76),(R u85 Z1487 85),(R Z2404 u15 15),Z3903⟩,⟨(R u76 Z820 76),Z1765,Z2692,Z4050⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1066 85),(R u101 Z1987 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z406,Z1218,(R (R Z2217 u105 105) u123 123),Z3608⟩,⟨Z684,(R Z1574 u15 15),(R u79 Z2427 79),Z3949⟩,⟨Z900,Z1808,(R u62 Z2768 62),Z4072⟩⟩,⟨⟨(R Z162 u12 12),(R u85 Z1109 85),Z2024,(R (R Z3316 u124 124) u126 126)⟩,⟨(R u106 (R u76 Z489 76) 106),(R u57 Z1242 57),(R u37 Z2278 37),Z3665⟩,⟨(R u79 Z760 79),Z1597,Z2484,Z4000⟩,⟨Z946,Z1857,Z2829,(R Z4106 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4142 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,Z995,Z1905,Z2903⟩,⟨Z286,(R u85 Z1170 85),Z2052,Z3427⟩,⟨(R u79 Z550 79),(R (R Z1390 u89 89) u123 123),(R u106 Z2366 106),Z3821⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4034 u90 90)⟩⟩,⟨⟨(R u65 Z69 65),Z1038,Z1958,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z369,Z1199,(R u122 (R u106 Z2160 106) 122),Z3505⟩,⟨(R u76 Z616 76),(R (R Z1548 u90 90) u126 126),(R u79 Z2412 79),Z3909⟩,⟨(R u21 (R u1 Z836 1) 21),Z1773,(R Z2698 u124 124),Z4056⟩⟩,⟨⟨(R u65 Z126 65),(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u1 Z417 1),Z1222,(R (R Z2222 u105 105) u123 123),Z3632⟩,⟨Z705,(R u79 Z1582 79),Z2437,Z3954⟩,⟨Z906,Z1814,(R u62 Z2773 62),Z4078⟩⟩,⟨⟨Z174,Z1129,Z2029,Z3321⟩,⟨(R u106 (R u76 Z500 76) 106),Z1296,(R u101 Z2304 101),Z3689⟩,⟨(R u79 Z772 79),Z1614,(R u57 Z2490 57),Z4008⟩,⟨Z959,Z1869,Z2838,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4127,(R u1 Z5 1),(R u1 Z5 1)⟩,Z971,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2850⟩,⟨Z180,(R u21 Z1141 21),Z2035,Z3328⟩,⟨(R (R Z533 u12 12) u15 15),Z1341,(R u62 Z2332 62),Z3704⟩,⟨Z777,Z1636,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4019⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4149,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1911 37),Z2909⟩,⟨(R Z296 u69 69),Z1188,Z2057,Z3471⟩,⟨(R u79 Z557 79),(R u76 Z1428 76),Z2383,Z3866⟩,⟨(R u79 Z813 79),Z1728,(R Z2643 u113 113),(R Z4041 u90 90)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1050 21),(R u37 Z1970 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z392,Z1205,Z2188,Z3522⟩,⟨(R u79 Z647 79),Z1554,(R u79 Z2417 79),Z3917⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1787 u33 33),(R u37 (R u21 Z2719 21) 37),Z4061⟩⟩,⟨⟨Z139,(R u21 Z1086 21),Z2011,Z3298⟩,⟨(R u65 Z443 65),Z1227,(R u76 Z2256 76),Z3641⟩,⟨Z720,(R u79 Z1587 79),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3983 u90 90)⟩,⟨(R (R Z933 u90 90) u114 114),Z1831,Z2811,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4133 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u101 Z1892 101),Z2869⟩,⟨(R u76 Z184 76),(R Z1154 u151 151),Z2045,Z3380⟩,⟨(R u76 Z542 76),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2344,Z3756⟩,⟨Z797,Z1650,Z2594,Z4025⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4155,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1022,(R u101 Z1933 101),(R u57 Z2924 57)⟩,⟨(R u79 Z334 79),Z1192,Z2062,Z3491⟩,⟨(R u76 Z608 76),(R (R Z1470 u30 30) u157 157),Z2390,Z3900⟩,⟨Z817,(R u106 Z1753 106),Z2679,(R Z4045 u90 90)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1061 85),(R Z1983 u167 167),Z3211⟩,⟨Z403,Z1215,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3546⟩,⟨(R Z669 u69 69),Z1562,(R u79 Z2424 79),Z3945⟩,⟨Z897,Z1799,Z2753,Z4069⟩⟩,⟨⟨Z154,(R u85 Z1106 85),Z2020,(R (R Z3311 u124 124) u126 126)⟩,⟨Z476,Z1231,(R u106 (R u76 Z2264 76) 106),Z3651⟩,⟨(R u79 Z753 79),Z1592,Z2475,Z3992⟩,⟨Z943,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2815,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4137,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,(R u101 Z1898 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z190,(R u85 Z1166 85),Z2049,Z3418⟩,⟨(R u76 Z546 76),Z1384,(R u106 Z2356 106),Z3816⟩,⟨(R u79 Z805 79),Z1656,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4029⟩⟩,⟨⟨(R u65 Z65 65),Z1035,(R u101 Z1939 101),(R u57 Z2928 57)⟩,⟨(R u79 Z346 79),Z1196,(R (R Z2086 u33 33) u42 42),Z3500⟩,⟨(R u76 Z613 76),(R (R Z1496 u89 89) u125 125),(R Z2406 u15 15),Z3905⟩,⟨(R u76 Z821 76),Z1770,(R (R Z2694 u114 114) u124 124),Z4052⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1068 85),(R u101 Z1988 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),Z1219,(R Z2218 u105 105),Z3609⟩,⟨(R (R Z695 u30 30) u142 142),(R Z1577 u15 15),(R u79 Z2428 79),Z3951⟩,⟨Z901,Z1809,Z2769,Z4073⟩⟩,⟨⟨(R Z163 u12 12),(R u85 Z1110 85),Z2025,Z3317⟩,⟨(R u106 Z492 106),(R u57 Z1245 57),(R u37 Z2281 37),Z3666⟩,⟨(R u79 Z765 79),(R u79 Z1598 79),Z2485,(R Z4002 u114 114)⟩,⟨Z954,Z1865,Z2830,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4143 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1001,(R u37 Z1906 37),Z2904⟩,⟨Z287,(R u85 Z1171 85),Z2053,Z3430⟩,⟨(R u79 Z551 79),(R (R Z1391 u89 89) u123 123),(R u106 Z2368 106),Z3823⟩,⟨(R u79 (R u76 Z809 76) 79),(R u101 (R u65 Z1698 65) 101),Z2630,(R Z4035 u90 90)⟩⟩,⟨⟨(R u65 Z70 65),Z1039,(R u37 Z1959 37),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z370,Z1200,(R u106 Z2161 106),Z3506⟩,⟨(R u76 Z617 76),(R (R Z1549 u90 90) u126 126),Z2413,(R Z3910 u114 114)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1774,(R (R Z2699 u114 114) u124 124),(R Z4057 u114 114)⟩⟩,⟨⟨(R u65 Z127 65),Z1076,(R u101 Z1998 101),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u1 Z420 1),Z1223,(R u106 Z2250 106),Z3633⟩,⟨Z706,Z1583,Z2439,Z3956⟩,⟨Z908,Z1817,Z2776,Z4080⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1130 21),Z2030,Z3322⟩,⟨(R u106 Z503 106),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u101 Z2311 101),Z3690⟩,⟨(R u79 Z773 79),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2511 u33 33),Z4010⟩,⟨Z962,Z1870,Z2839,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4128,(R u1 Z9 1),(R u1 Z9 1)⟩,Z972,(R u101 Z1889 101),Z2855⟩,⟨(R u76 Z181 76),(R u21 Z1142 21),Z2042,Z3351⟩,⟨(R (R Z534 u12 12) u15 15),Z1352,Z2333,Z3742⟩,⟨Z791,Z1637,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4021⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4150,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1018,(R u37 Z1913 37),Z2910⟩,⟨(R Z298 u69 69),Z1189,Z2058,Z3473⟩,⟨Z558,(R u76 Z1437 76),Z2385,Z3868⟩,⟨(R u76 Z814 76),(R (R Z1734 u33 33) u42 42),(R (R Z2644 u113 113) u123 123),(R (R Z4042 u90 90) u114 114)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1052 21),(R u37 Z1971 37),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z397,Z1206,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3524⟩,⟨(R u79 Z648 79),Z1557,(R u79 Z2418 79),Z3942⟩,⟨Z883,(R Z1788 u33 33),(R u37 (R u21 Z2720 21) 37),Z4064⟩⟩,⟨⟨Z141,(R u85 Z1103 85),Z2016,Z3299⟩,⟨(R (R Z455 u89 89) u105 105),Z1228,(R u76 Z2258 76),Z3644⟩,⟨Z721,Z1588,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3984 u90 90)⟩,⟨(R (R Z934 u90 90) u114 114),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2812,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,Z984,(R u101 Z1894 101),Z2875⟩,⟨(R u76 Z185 76),(R u85 Z1156 85),Z2046,Z3412⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u62 Z2345 62),Z3769⟩,⟨(R (R Z798 u12 12) u15 15),Z1653,Z2607,(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4160,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1023,(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨(R u79 Z335 79),Z1193,Z2063,Z3493⟩,⟨(R u76 Z609 76),(R u85 Z1475 85),Z2394,(R Z3901 u90 90)⟩,⟨Z818,(R u106 Z1756 106),Z2680,(R Z4046 u90 90)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1062 85),(R u101 Z1985 101),Z3225⟩,⟨Z404,Z1216,Z2201,Z3547⟩,⟨Z671,Z1566,Z2425,Z3946⟩,⟨Z898,Z1800,(R u62 Z2764 62),Z4070⟩⟩,⟨⟨Z157,(R u85 Z1107 85),Z2022,(R (R Z3312 u124 124) u126 126)⟩,⟨(R (R Z481 u12 12) u42 42),Z1232,(R u76 Z2267 76),Z3661⟩,⟨(R u79 Z754 79),(R u79 Z1595 79),Z2482,Z3994⟩,⟨Z944,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2823,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4140,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,(R u101 Z1901 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z270 u5 5),(R u85 Z1167 85),Z2050,Z3420⟩,⟨(R u76 Z547 76),(R Z1388 u89 89),Z2359,Z3817⟩,⟨(R u79 Z806 79),Z1657,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4030⟩⟩,⟨⟨(R u65 Z67 65),Z1036,(R u101 Z1940 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z349 u69 69),Z1197,(R u106 Z2154 106),Z3501⟩,⟨(R u76 Z614 76),Z1529,Z2409,Z3906⟩,⟨(R u76 Z822 76),Z1771,(R (R Z2695 u114 114) u124 124),Z4053⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1069 85),(R u101 Z1995 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z411 1),Z1220,(R (R Z2219 u105 105) u123 123),Z3610⟩,⟨(R (R Z696 u30 30) u142 142),(R Z1579 u15 15),Z2429,Z3952⟩,⟨Z903,Z1811,(R u62 Z2770 62),Z4074⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1111 85),Z2026,Z3318⟩,⟨(R u76 Z496 76),(R u57 Z1248 57),(R u37 Z2290 37),Z3668⟩,⟨(R u79 Z766 79),(R u79 Z1599 79),Z2486,Z4004⟩,⟨Z956,Z1866,Z2832,Z4108⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4144 u114 114),Z35,Z35⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1907 37),Z2906⟩,⟨Z288,Z1180,Z2054,Z3449⟩,⟨Z554,(R (R Z1393 u89 89) u123 123),(R u106 Z2373 106),Z3824⟩,⟨(R u79 (R u76 Z810 76) 79),Z1712,Z2639,(R Z4037 u90 90)⟩⟩,⟨⟨(R u65 Z71 65),Z1040,(R u37 Z1960 37),(R u57 Z3117 57)⟩,⟨Z383,Z1201,(R u106 (R Z2165 u105 105) 106),Z3517⟩,⟨Z618,(R (R Z1551 u90 90) u126 126),Z2414,Z3911⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,Z2700,Z4058⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1077 21),(R u101 Z1999 101),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z429 u137 137),Z1224,(R u106 Z2251 106),Z3635⟩,⟨Z714,Z1584,Z2444,Z3957⟩,⟨Z921,Z1818,Z2795,Z4084⟩⟩,⟨⟨(R u76 Z176 76),(R u21 Z1131 21),Z2031,Z3323⟩,⟨Z512,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u101 Z2317 101),Z3694⟩,⟨(R u79 Z774 79),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2548,Z4016⟩,⟨Z967,(R u37 Z1873 37),Z2840,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4129,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z979,(R u101 Z1890 101),Z2859⟩,⟨(R u76 Z182 76),(R u21 Z1143 21),Z2043,Z3352⟩,⟨(R u79 (R u76 Z539 76) 79),Z1358,(R u62 Z2339 62),Z3752⟩,⟨Z792,Z1639,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4022⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4153,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1020,(R u37 Z1915 37),Z2911⟩,⟨(R u79 Z331 79),Z1190,Z2059,Z3488⟩,⟨(R u76 Z593 76),(R (R Z1442 u90 90) u124 124),Z2387,Z3896⟩,⟨(R u76 Z815 76),(R (R Z1737 u33 33) u42 42),(R Z2645 u123 123),(R Z4043 u90 90)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z400,Z1213,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3525⟩,⟨(R u79 Z656 79),Z1558,Z2420,Z3943⟩,⟨Z894,Z1796,(R u101 (R u85 Z2736 85) 101),Z4066⟩⟩,⟨⟨Z148,(R u85 Z1104 85),Z2017,Z3300⟩,⟨Z459,Z1229,(R u106 Z2260 106),Z3645⟩,⟨Z722,(R u79 Z1589 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3986⟩,⟨Z936,(R (R Z1840 u44 44) u164 164),Z2813,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u101 Z1895 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z186,(R u85 Z1157 85),Z2047,Z3415⟩,⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u62 Z2349 62),Z3773⟩,⟨(R (R Z799 u12 12) u15 15),Z1654,Z2610,Z4027⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4161,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1029,(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨(R u79 Z343 79),Z1194,(R u57 Z2076 57),Z3495⟩,⟨(R u76 Z611 76),(R u85 Z1481 85),Z2399,Z3902⟩,⟨Z819,(R Z1761 u114 114),Z2683,(R Z4049 u90 90)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1064 85),(R u101 Z1986 101),Z3231⟩,⟨Z405,Z1217,Z2214,Z3550⟩,⟨Z678,Z1571,(R u79 Z2426 79),Z3948⟩,⟨Z899,Z1801,(R u62 Z2767 62),(R Z4071 u114 114)⟩⟩,⟨⟨Z160,(R u85 Z1108 85),Z2023,(R (R Z3313 u124 124) u126 126)⟩,⟨(R u76 Z486 76),(R u57 Z1239 57),Z2276,Z3663⟩,⟨(R u79 Z758 79),(R u79 Z1596 79),Z2483,Z3998⟩,⟨Z945,Z1845,Z2824,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4141 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,(R u101 (R Z1904 u69 69) 101),Z2895⟩,⟨Z284,(R u85 Z1169 85),Z2051,Z3424⟩,⟨(R u76 Z548 76),(R (R Z1389 u89 89) u123 123),(R u106 Z2362 106),Z3820⟩,⟨(R u79 Z807 79),Z1658,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4033⟩⟩,⟨⟨(R u65 Z68 65),Z1037,Z1957,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z353,Z1198,(R u122 (R u106 Z2155 106) 122),Z3503⟩,⟨(R u76 Z615 76),Z1540,Z2411,Z3908⟩,⟨Z823,Z1772,(R (R Z2697 u114 114) u124 124),Z4055⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1073 85),(R u101 Z1996 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z415 1),Z1221,(R (R Z2220 u105 105) u123 123),Z3613⟩,⟨(R (R Z697 u30 30) u142 142),Z1580,Z2435,(R Z3953 u114 114)⟩,⟨Z904,Z1813,(R u62 Z2771 62),Z4075⟩⟩,⟨⟨Z173,Z1128,Z2028,Z3319⟩,⟨(R u106 (R u76 Z498 76) 106),(R u57 Z1251 57),(R u37 Z2291 37),Z3670⟩,⟨(R u79 Z771 79),Z1606,Z2487,Z4007⟩,⟨Z957,Z1868,Z2837,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4147 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1908 37),Z2907⟩,⟨Z291,Z1182,Z2055,Z3469⟩,⟨(R u79 Z555 79),Z1425,(R Z2379 u126 126),Z3825⟩,⟨(R u79 Z811 79),Z1724,(R (R Z2641 u113 113) u123 123),(R Z4038 u90 90)⟩⟩,⟨⟨Z87,Z1041,(R u37 Z1961 37),(R u57 Z3118 57)⟩,⟨Z386,Z1202,Z2170,Z3519⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1552 u90 90) u126 126),(R u79 Z2415 79),Z3913⟩,⟨(R u21 (R u1 Z849 1) 21),Z1784,(R u37 (R u21 Z2710 21) 37),Z4059⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1080 21),(R u101 Z2000 101),(R Z3261 u125 125)⟩,⟨(R u65 Z434 65),Z1225,(R u106 (R u76 Z2253 76) 106),Z3637⟩,⟨Z718,(R u79 Z1585 79),Z2450,Z3960⟩,⟨(R (R Z931 u90 90) u114 114),Z1819,(R (R Z2804 u114 114) u126 126),Z4086⟩⟩,⟨⟨Z177,(R u21 Z1133 21),Z2033,Z3325⟩,⟨Z528,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),Z3697⟩,⟨(R u79 Z775 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2551,(R Z4017 u90 90)⟩,⟨Z969,(R u37 Z1875 37),Z2841,(R Z4125 u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
