import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2693846 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (lf 53328528777233) (lf 125908377247941) (lf 61029808365639)) (node (node (lf 11342520453) (lf 117657408552976) (lf 11342520453) (lf 11342520453)) (lf 22542605918217) (lf 14966989007) (lf 141303419363537)) (node (node (lf 46732801187861) (lf 15301640227) (lf 46732801187861) (lf 46732801187861)) (lf 11215841098488869093392) (lf 12617996332616565440534) (lf 139104664527069)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 53332690034775) (lf 3490079))) (node (node (node (lf 4630585349) (lf 3424613) (lf 4630585349) (lf 4630585349)) (lf 123705863938201) (lf 127008023044231) (lf 893035)) (node (node (lf 918828892453707908) (lf 123155503644696) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532077) (lf 15101206735) (lf 2007219)) (node (node (lf 6641530511650192507012) (lf 116559507521576) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 434227) (lf 14832853147) (lf 141304224751841)) (node (node (lf 85837127663781805736230924) (lf 126459138850916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12685058205) (lf 123710025195735) (lf 3260715))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 29140078370853) (lf 1695949) (lf 139104396091621)) (node (node (lf 82209907429036952849072136) (lf 117658213859356) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992677) (lf 1728595) (lf 16980549861)) (node (node (lf 87421443301523) (lf 126455917625396) (lf 87421443301523) (lf 87421443301523)) (lf 11363464594523139899412) (lf 68725987057741) (lf 3293443)) (node (node (lf 8117414157133615939732) (lf 16644964464) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819226783) (lf 12986944728738600452128) (lf 3506487))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (lf 8412490009117514285188) (lf 14832771277) (lf 7449927727)) (node (node (lf 10403111059) (lf 125354929586206) (lf 10403111059) (lf 10403111059)) (lf 7449468943) (lf 1531274456545771540) (lf 1007707)) (node (node (lf 1261025489527685140) (lf 1925187) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1384601) (lf 139103322218709) (lf 3522833)) (node (lf 122608365592719) (lf 680003) (lf 8634112179769926238370) (lf 3260747)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (lf 88521357631641) (lf 1630279) (lf 131407143297191)) (node (node (lf 6198790635083801870468) (lf 16644177936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920688686960707141640) (lf 16040714439) (lf 1085498367919390896)) (node (node (lf 117108257235091) (lf 1925155) (lf 117108257235091) (lf 117108257235091)) (lf 16174686383) (lf 1108007568553951382) (lf 9445872513900345000124)) (node (node (lf 120409073901723) (lf 14362173526) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810925) (lf 6510338135) (lf 3293473))) (node (node (node (lf 78582687194285503361908741) (lf 3228009) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10805780625) (lf 14027382921) (lf 1941739)) (node (node (lf 9961593105864873598982) (lf 15771828248) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1532067) (lf 123709085573265) (lf 2023603)) (node (node (lf 17044108140563) (lf 126455112319016) (lf 17044108140563) (lf 17044108140563)) (lf 417811) (lf 14698569883) (lf 17249050849)) (node (node (lf 86322065875085) (lf 16644866148) (lf 86322065875085) (lf 86322065875085)) (lf 16980091037) (lf 123710025097375) (lf 3211569))) (node (node (node (lf 4764803079) (lf 3424627) (lf 4764803079) (lf 4764803079)) (lf 55528088969221) (lf 1794255) (lf 139104396091565)) (node (node (lf 7674638247921714299016) (lf 10469859356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906349229) (lf 6107619411) (lf 16443547829)) (node (node (lf 118207768879239) (lf 16644472884) (lf 118207768879239) (lf 118207768879239)) (lf 12148056213) (lf 51132995575837) (lf 3449251)) (node (lf 1302559) (lf 1548465) (lf 1585320401323032608) (lf 3309885))) (node (node (node (lf 22541666164743) (lf 3408255) (lf 22541666164743) (lf 22541666164743)) (lf 3154452519) (lf 13758931085) (lf 132507192058031)) (node (node (lf 1220629) (lf 138549069316126) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 121510330671253) (lf 16846119099)) (node (node (lf 84122774184073) (lf 2031683) (lf 84122774184073) (lf 84122774184073)) (lf 136351522816152) (lf 139103322218653) (lf 3424537)) (node (lf 8191210140627843104910) (lf 1728707) (lf 7315693637) (lf 3277139)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (lf 88521357598865) (lf 14430101703) (lf 1108012517094375590)) (node (node (lf 9887797121270329483268) (lf 10200834072) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318121808009) (lf 8781650092566125265038) (lf 1007699)) (node (node (lf 86321931657349) (lf 16107462768) (lf 86321931657349) (lf 86321931657349)) (lf 11879686289) (lf 1794139) (lf 8255168575)) (node (node (lf 981886983818403986) (lf 138552827412566) (lf 981886983818403986) (lf 981886983818403986)) (lf 11658900734477227884572) (lf 6510338079) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (lf 319523) (lf 114362498449544) (lf 68727060930661)) (node (node (lf 113810124972175) (lf 86871887822876) (lf 113810124972175) (lf 113810124972175)) (lf 4094009381) (lf 14027432081) (lf 1859795)) (node (node (lf 2080579607) (lf 16644374568) (lf 2080579607) (lf 2080579607)) (lf 837768498751226002) (lf 53332555817045) (lf 17248952545)) (node (node (lf 88521223348365) (lf 131956831289446) (lf 88521223348365) (lf 88521223348365)) (lf 139100905906333) (lf 1008928926708973726) (lf 3424565))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (lf 88255274414894044026257412) (lf 5436448837) (lf 8855504637150434525356)) (node (node (lf 1204243) (lf 10940039198) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 14698586323) (lf 16577781975)) (node (node (lf 963857191877664914) (lf 14362001475) (lf 963857191877664914) (lf 963857191877664914)) (lf 170428463464470) (lf 105181121517887267174711324) (lf 3383707)) (node (lf 88521357615255) (lf 17248526497) (lf 1153045214564941984) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 85771570872336) (lf 84122371432583) (lf 84122371432583)) (lf 6912532487) (lf 8707854109071898083468) (lf 1080995317913600174)) (node (node (lf 46732801122323) (lf 12080930868) (lf 46732801122323) (lf 46732801122323)) (lf 12819226767) (lf 1098995421161226388) (lf 1711436586065690684)) (node (node (lf 720660063086346376) (lf 117661971955796) (lf 720660063086346376) (lf 720660063086346376)) (lf 8254873627) (lf 139103053652125) (lf 3244315)) (node (lf 18144022470681) (lf 55531042021381) (lf 1099008066820260004) (lf 3490133)))) (node (node (node (node (lf 1089541) (lf 3228003) (lf 1089541) (lf 1089541)) (lf 123705863954577) (lf 14430036103) (lf 6913040425)) (node (node (lf 112711552868493) (lf 10201096216) (lf 112711552868493) (lf 112711552868493)) (lf 483373) (lf 62128917192781) (lf 2023669)) (node (node (lf 99516339626117) (lf 16912769148) (lf 99516339626117) (lf 99516339626117)) (lf 132503030800529) (lf 8255135771) (lf 210014908956734)) (node (node (lf 51131384569883) (lf 15772418144) (lf 51131384569883) (lf 51131384569883)) (lf 103916399665309) (lf 6376054863) (lf 3522857))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (lf 1368227) (lf 647245) (lf 68727060930605)) (node (node (lf 927837190414786694) (lf 98966515908636) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686309) (lf 15101206673) (lf 16980582645)) (node (node (lf 5838675991) (lf 116560312827956) (lf 5838675991) (lf 5838675991)) (lf 11363464594523139899412) (lf 68725718605853) (lf 3195139)) (node (node (lf 121508719730837) (lf 16108052592) (lf 121508719730837) (lf 121508719730837)) (lf 4228243487) (lf 1843297) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (lf 125905424130181) (lf 6241755205) (lf 7584211047)) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (lf 3154436111) (lf 14698569875) (lf 2056315)) (node (node (lf 18143619768341) (lf 15301640259) (lf 18143619768341) (lf 18143619768341)) (lf 1482905) (lf 139103053766869) (lf 3326221)) (node (lf 122606218076311) (lf 1153025970829394080) (lf 1859683) (lf 3342663))) (node (node (node (lf 11342520455) (lf 98965710602256) (lf 11342520455) (lf 11342520455)) (lf 127005338427527) (lf 7449747535) (lf 7584211025)) (node (node (lf 29138736029701) (lf 14228414548) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 1540282755446358086) (lf 1711436585126035516)) (node (node (lf 50029859676187) (lf 14227955796) (lf 50029859676187) (lf 50029859676187)) (lf 16845873339) (lf 9298167940976811278492) (lf 3440925)) (node (lf 53328528793625) (lf 13758931077) (lf 1099008066820014244) (lf 3424599))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528744465) (lf 117111747289221) (lf 61029808136231)) (node (node (lf 10268844169) (lf 125353990062096) (lf 10268844169) (lf 10268844169)) (lf 2751782949) (lf 16040730831) (lf 141303419347153)) (node (node (lf 46732801122309) (lf 15302156388) (lf 46732801122309) (lf 46732801122309)) (lf 11879702697) (lf 135804653068439) (lf 139104127525053)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504349) (lf 6510338139) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3539301) (lf 2483134469) (lf 2483134469)) (lf 10805813393) (lf 8486466157489704943750) (lf 909419)) (node (node (lf 17043571204103) (lf 125354526933016) (lf 17043571204103) (lf 17043571204103)) (lf 1925293) (lf 16174948559) (lf 2056439)) (node (node (lf 7822122132367603810436) (lf 117659019165736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959857203) (lf 14967070931) (lf 17249050873)) (node (node (lf 88521223397525) (lf 15301697636) (lf 88521223397525) (lf 88521223397525)) (lf 16980091061) (lf 123710025195679) (lf 3309867))) (node (node (node (lf 1006706695) (lf 3539313) (lf 1006706695) (lf 1006706695)) (lf 55528357437477) (lf 1679555) (lf 132507057823949)) (node (node (lf 82209907429036952849055752) (lf 123155772080156) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11611185293) (lf 5839167571) (lf 16980549845)) (node (node (lf 118207768879251) (lf 12080472116) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136010772) (lf 53332555702301) (lf 3326211)) (node (node (lf 8117414157133615939724) (lf 138554572243056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1564861) (lf 1585320401457348640) (lf 3522871))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8412526037914533249156) (lf 15906513101) (lf 7449731119)) (node (node (lf 12013723795) (lf 126454441230366) (lf 12013723795) (lf 12013723795)) (lf 91277957943850287122137102) (lf 1531270608053633044) (lf 1007675)) (node (node (lf 1261021641035644936) (lf 1597547) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 2039977) (lf 123709890928797) (lf 3277077)) (node (lf 7010483411371519295630) (lf 811075) (lf 1876069) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (lf 88521357631633) (lf 56630687948871) (lf 1108016365720846534)) (node (node (lf 1155085) (lf 138548129792016) (lf 1155085) (lf 1155085)) (lf 11879653543) (lf 16040845519) (lf 9445818464107209818288)) (node (node (lf 99516339626131) (lf 1335403) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849681) (lf 1108003719927611542) (lf 9445872513899808129212)) (node (node (lf 837756402579759250) (lf 15772336214) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810909) (lf 53332690001951) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (lf 15100813465) (lf 14027366537) (lf 1958123)) (node (node (lf 87420906365063) (lf 131951596797976) (lf 87420906365063) (lf 87420906365063)) (lf 1053944579064430754) (lf 132505178595473) (lf 2056419)) (node (node (lf 1677910035) (lf 11275165736) (lf 1677910035) (lf 1677910035)) (lf 12550840499) (lf 16846119067) (lf 141303956250849)) (node (node (lf 121506572230805) (lf 138553766936676) (lf 121506572230805) (lf 121506572230805)) (lf 103915996946589) (lf 122610245099679) (lf 3244337))) (node (node (node (lf 4764917767) (lf 3506547) (lf 4764917767) (lf 4764917767)) (lf 55528894341157) (lf 1794243) (lf 132507057627309)) (node (node (lf 7674638256168252850316) (lf 131951865233436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218125) (lf 5839151123) (lf 16443416757)) (node (node (lf 118208171532435) (lf 138550545711156) (lf 118208171532435) (lf 118208171532435)) (lf 9002857884217955877012) (lf 68725718556701) (lf 3457285)) (node (lf 52231030448159) (lf 1548449) (lf 123710025212065) (lf 3350935))) (node (node (node (lf 22541666164741) (lf 3441023) (lf 22541666164741) (lf 22541666164741)) (lf 2751782919) (lf 15906611405) (lf 132507191861423)) (node (node (lf 15944596496403) (lf 11274616867) (lf 15944596496403) (lf 15944596496403)) (lf 12819226791) (lf 1098999269653364932) (lf 1135045110511911098)) (node (node (lf 10268893333) (lf 2031811) (lf 10268893333) (lf 10268893333)) (lf 1531963) (lf 139103053717709) (lf 3473689)) (node (lf 8191210140627843072142) (lf 1859779) (lf 6778560549) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (lf 10805829785) (lf 15503843527) (lf 1108016365720617126)) (node (node (lf 86321394720901) (lf 10939990040) (lf 86321394720901) (lf 86321394720901)) (lf 11342749833) (lf 1712209) (lf 1007667)) (node (node (lf 117108525703317) (lf 2031651) (lf 117108525703317) (lf 117108525703317)) (lf 16174686381) (lf 6376104027) (lf 7449862207)) (node (node (lf 981886983952621714) (lf 125359358771296) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107381) (lf 6376087639) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3342701) (lf 10000375941) (lf 10000375941)) (lf 417827) (lf 13289160840) (lf 62129722662989)) (node (node (lf 96217938911367) (lf 10469269532) (lf 96217938911367) (lf 96217938911367)) (lf 3020201997) (lf 132506252353741) (lf 1859763)) (node (node (lf 47830836387863) (lf 138549740404776) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 68725987057755) (lf 1157563659344281824)) (node (node (lf 121506840682645) (lf 16644882534) (lf 121506840682645) (lf 121506840682645)) (lf 1564735) (lf 1008928926708908190) (lf 3473717))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (lf 95119098552453) (lf 6241787981) (lf 9298240007368015970476)) (node (node (lf 5570207763) (lf 92369580261406) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 14295916691) (lf 17249018103)) (node (node (lf 963853893275631750) (lf 14362894422) (lf 963853893275631750) (lf 963853893275631750)) (lf 170427658059798) (lf 123709890978005) (lf 3178761)) (node (lf 122606352326811) (lf 1450145) (lf 9445746397716005126304) (lf 3293509))) (node (node (node (lf 92918464454791) (lf 86871082516496) (lf 92918464454791) (lf 92918464454791)) (lf 88859811084653856798556166) (lf 1695823) (lf 1076488969238724782)) (node (node (lf 15944596496389) (lf 1335363) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 9003002017000365523092) (lf 1711436586065559612)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 12819341499) (lf 9298167940976811344076) (lf 3277083)) (node (lf 18144022470673) (lf 11953940561512599404548) (lf 1062975421309026468) (lf 3539285)))) (node (node (node (node (lf 872488965) (lf 3309923) (lf 872488965) (lf 872488965)) (lf 15100813471) (lf 15503777927) (lf 7584145449)) (node (node (lf 112710479093893) (lf 13087473688) (lf 112710479093893) (lf 112710479093893)) (lf 10994736881380318609442) (lf 53331750395921) (lf 2056437)) (node (node (lf 117108525670533) (lf 98967321215016) (lf 117108525670533) (lf 117108525670533)) (lf 16174686353) (lf 104576584825608357357961242) (lf 210014103650366)) (node (node (lf 51129237020685) (lf 131956428636256) (lf 51129237020685) (lf 51129237020685)) (lf 139100906021045) (lf 52232641437727) (lf 3162411))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (lf 1466531) (lf 745549) (lf 68726792429645)) (node (node (lf 1187857) (lf 10469531676) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 16174948497) (lf 16712114405)) (node (node (lf 5838659603) (lf 117659824472116) (lf 5838659603) (lf 5838659603)) (lf 1387141674136125476) (lf 53332555767885) (lf 3227907)) (node (node (lf 121508719730829) (lf 2031723) (lf 121508719730829) (lf 121508719730829)) (lf 516143) (lf 53332690051153) (lf 3408183))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (lf 125906229502117) (lf 7315497029) (lf 7584211023)) (node (node (lf 10403094675) (lf 116558836432926) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 1744981) (lf 1024123)) (node (node (lf 18143619751945) (lf 15302418532) (lf 18143619751945) (lf 18143619751945)) (lf 2039989) (lf 121510733455517) (lf 3211535)) (node (lf 122606218076303) (lf 1597507) (lf 6913040483) (lf 3162443))) (node (node (node (lf 92918464454789) (lf 9664225296) (lf 92918464454789) (lf 92918464454789)) (lf 783718705347707014) (lf 6375989319) (lf 13577312605488510795824)) (node (node (lf 46730922074117) (lf 14362001443) (lf 46730922074117) (lf 46730922074117)) (lf 26941055115281) (lf 1540282755446358038) (lf 139105067180253)) (node (node (lf 10404369013426366930962) (lf 15772319828) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819325083) (lf 9298154428528259072156) (lf 3490077)) (node (lf 53328528793617) (lf 15369674949) (lf 1892455) (lf 3473751))))) (node (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (lf 10625473221738958618640) (lf 125908377182341) (lf 13208364209366475784230)) (node (node (lf 11342585993) (lf 126453501706256) (lf 11342585993) (lf 11342585993)) (lf 2751782921) (lf 14027448463) (lf 1153054011731837136)) (node (node (lf 83418980840616371454885892) (lf 15435874339) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030849705) (lf 1108007568553951430) (lf 9445872513900345131228)) (node (node (lf 102815008776339) (lf 125358687682646) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860085) (lf 53332690034719) (lf 3211553))) (node (node (node (lf 4630683653) (lf 3408231) (lf 4630683653) (lf 4630683653)) (lf 123705863938193) (lf 14027382981) (lf 876643)) (node (node (lf 25840603766799) (lf 126454038577176) (lf 25840603766799) (lf 25840603766799)) (lf 1532079) (lf 14027448465) (lf 2023651)) (node (node (lf 7822230220957683957892) (lf 123156577386536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 16846151899) (lf 141304224686305)) (node (node (lf 103914654638235) (lf 15772450916) (lf 103914654638235) (lf 103914654638235)) (lf 12684992669) (lf 123710025162959) (lf 3326251))) (node (node (node (lf 1543577607) (lf 3359091) (lf 1543577607) (lf 1543577607)) (lf 29139809902597) (lf 1794253) (lf 132507057823917)) (node (node (lf 6493974569610265067656) (lf 125354795368476) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218149) (lf 6107603027) (lf 16980549813)) (node (node (lf 87421443301511) (lf 15772057652) (lf 87421443301511) (lf 87421443301511)) (lf 12148170917) (lf 68725987057693) (lf 3350935)) (node (node (lf 8117414155484147122316) (lf 16913465468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1564849) (lf 12986944728738600452128) (lf 3178813))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (lf 8412526040113556504708) (lf 14832738501) (lf 110620845065368920025317422)) (node (node (lf 14161240211) (lf 131951999451166) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 12544200348022960848916) (lf 16980599003)) (node (node (lf 1261025489527685128) (lf 16107044931) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 2039961) (lf 139103322218701) (lf 3375385)) (node (lf 8191075032088930599054) (lf 1614019) (lf 7315693667) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (lf 10805829789) (lf 56630687883271) (lf 1108016365720846502)) (node (node (lf 24740152582149) (lf 85772107743256) (lf 24740152582149) (lf 24740152582149)) (lf 11342766217) (lf 14966972559) (lf 1153054011731607728)) (node (node (lf 117108525670547) (lf 1925283) (lf 117108525670547) (lf 117108525670547)) (lf 11879686313) (lf 1108007568553853078) (lf 9335178535360133824700)) (node (node (lf 981871590655615122) (lf 131955757547606) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570745373) (lf 6510338127) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (lf 15100813457) (lf 13960265924) (lf 1925347)) (node (node (lf 113809185431687) (lf 16644243480) (lf 113809185431687) (lf 113809185431687)) (lf 1417261) (lf 15101206733) (lf 2056403)) (node (node (lf 47830433718291) (lf 15771959336) (lf 47830433718291) (lf 47830433718291)) (lf 12148170899) (lf 9224371956933029675162) (lf 17249018097)) (node (node (lf 103914386186381) (lf 15435915366) (lf 103914386186381) (lf 103914386186381)) (lf 139100905971885) (lf 122609976598687) (lf 3375413))) (node (node (node (lf 4765048839) (lf 3539315) (lf 4765048839) (lf 4765048839)) (lf 55528894275589) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 7674638256168252850312) (lf 16644276252) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8707709976289488437388) (lf 102157552558725185994768402) (lf 16712130791)) (node (node (lf 118208171532423) (lf 14227767363) (lf 118208171532423) (lf 118208171532423)) (lf 4228276263) (lf 105180088500219139439820828) (lf 3514795)) (node (lf 86441664369572614550798358) (lf 2105533) (lf 1153045214564942032) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (lf 6912548903) (lf 14832738445) (lf 131407143362735)) (node (node (lf 29138736029715) (lf 11275624488) (lf 29138736029715) (lf 29138736029715)) (lf 11745419407) (lf 990909030104334484) (lf 2072701)) (node (node (lf 10805780629) (lf 16912449603) (lf 10805780629) (lf 10805780629)) (lf 4228358203) (lf 121510330736797) (lf 3490073)) (node (lf 8191210140077751713934) (lf 1613893) (lf 13134568224772871192612) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (lf 123705863954585) (lf 13893165191) (lf 9076870067985174806694)) (node (node (lf 95118293082253) (lf 92369177608216) (lf 95118293082253) (lf 95118293082253)) (lf 792726454291169416) (lf 62128917192783) (lf 679987)) (node (node (lf 117108257235077) (lf 2031779) (lf 117108257235077) (lf 117108257235077)) (lf 11879653521) (lf 6376087635) (lf 210014909087838)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 12685107357) (lf 52232909938719) (lf 3375401))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (lf 811043) (lf 13960265864) (lf 62129722662957)) (node (node (lf 113810124955783) (lf 10940022812) (lf 113810124955783) (lf 113810124955783)) (lf 7315234853) (lf 132505178579089) (lf 1728691)) (node (node (lf 1677910023) (lf 12080144436) (lf 1677910023) (lf 1677910023)) (lf 33538661834773) (lf 53332555816989) (lf 3162371)) (node (node (lf 103914386137229) (lf 138553901154406) (lf 103914386137229) (lf 103914386137229)) (lf 4228341791) (lf 1008928926440472734) (lf 3506485))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (lf 125905692598437) (lf 7315529805) (lf 9298226494919463764140)) (node (node (lf 1812127763) (lf 98966650126366) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 14698602707) (lf 17249018101)) (node (node (lf 963857191877664902) (lf 15033172035) (lf 963857191877664902) (lf 963857191877664902)) (lf 170428463366166) (lf 139103322218715) (lf 3178765)) (node (lf 88521357582479) (lf 2105521) (lf 1153045214564843680) (lf 3227975))) (node (node (node (lf 9731907719) (lf 10939924496) (lf 9731907719) (lf 9731907719)) (lf 127005338443943) (lf 5436465223) (lf 1974385)) (node (node (lf 29139004497941) (lf 1597603) (lf 29139004497941) (lf 29139004497941)) (lf 16040452239) (lf 1098999269653250196) (lf 14020088513050138345532)) (node (node (lf 17044376608787) (lf 125358553464916) (lf 17044376608787) (lf 17044376608787)) (lf 12685107379) (lf 8265136760400524181660) (lf 3326235)) (node (lf 53328528793629) (lf 14295867589) (lf 1099004218327990436) (lf 3359063)))) (node (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (lf 88521223381137) (lf 127008023109831) (lf 7584129065)) (node (node (lf 112711552966797) (lf 116558433779736) (lf 112711552966797) (lf 112711552966797)) (lf 1433773) (lf 62128917192721) (lf 2007267)) (node (node (lf 117110136348821) (lf 11274838056) (lf 117110136348821) (lf 117110136348821)) (lf 8855234388183685070992) (lf 14967087323) (lf 1720442135247568958)) (node (node (lf 85837127537679366701088780) (lf 16644833376) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 139100906021021) (lf 6376054815) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (lf 1859747) (lf 745551) (lf 68726792429613)) (node (node (lf 44531361882121) (lf 13087506460) (lf 44531361882121) (lf 44531361882121)) (lf 11879686285) (lf 132506252353681) (lf 16712114389)) (node (node (lf 5838725143) (lf 123157382692916) (lf 5838725143) (lf 5838725143)) (lf 1387141674136125460) (lf 68725987057749) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 2031851) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 516127) (lf 53332690051105) (lf 3424567))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (lf 125906229436549) (lf 5167947789) (lf 7584210991)) (node (node (lf 12013707411) (lf 117658348077086) (lf 12013707411) (lf 12013707411)) (lf 4228243471) (lf 1531274456545771588) (lf 8389615707)) (node (node (lf 10330320810210796666888) (lf 15435874371) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711590057) (lf 139103053766813) (lf 3440913)) (node (lf 105014031999119) (lf 565315) (lf 106993846205060452603936802) (lf 3195211))) (node (node (node (lf 9731907717) (lf 13087408144) (lf 9731907717) (lf 9731907717)) (lf 1035923583015338118) (lf 7449731143) (lf 132507192107217)) (node (node (lf 46732801155093) (lf 14362632278) (lf 46732801155093) (lf 46732801155093)) (lf 62125695672361) (lf 1540278906820018198) (lf 141304224653533)) (node (node (lf 10404369013426501148690) (lf 131955623329876) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16845856923) (lf 9298167940976408625308) (lf 3522845)) (node (lf 18143888220177) (lf 14295801989) (lf 6913024039) (lf 3490135))))) (node (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (lf 10625756950164884652048) (lf 8412670172895966150788) (lf 127008828350631)) (node (node (lf 11342651529) (lf 131951059927056) (lf 11342651529) (lf 11342651529)) (lf 2751766537) (lf 14966972615) (lf 1153054011731837104)) (node (node (lf 86321931657363) (lf 15436374118) (lf 86321931657363) (lf 86321931657363)) (lf 11879702673) (lf 999917328870719638) (lf 9445872513900345131196)) (node (node (lf 120407194820755) (lf 126458199326806) (lf 120407194820755) (lf 120407194820755)) (lf 33538661785629) (lf 53332690001999) (lf 3244321))) (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (lf 15100813469) (lf 13356277897) (lf 1007723)) (node (node (lf 43432789811215) (lf 10201423896) (lf 43432789811215) (lf 43432789811215)) (lf 1925295) (lf 132506252353743) (lf 2023635)) (node (node (lf 1237015) (lf 125355600674856) (lf 1237015) (lf 1237015)) (lf 483379) (lf 14967070875) (lf 17249050865)) (node (node (lf 121506840682651) (lf 131956697071716) (lf 121506840682651) (lf 121506840682651)) (lf 16980091053) (lf 123710025162911) (lf 3457327))) (node (node (node (lf 2617319431) (lf 3391859) (lf 2617319431) (lf 2617319431)) (lf 55528894308389) (lf 1695939) (lf 139104396091597)) (node (node (lf 7674566190327676371080) (lf 126454307012636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992653) (lf 5704933395) (lf 16443547861)) (node (node (lf 118208171548823) (lf 131953475846196) (lf 118208171548823) (lf 118208171548823)) (lf 12148170901) (lf 68725718556749) (lf 3416479)) (node (lf 8117414157133615890572) (lf 2105535) (lf 1585320401457250336) (lf 3277117))) (node (node (node (lf 13745036271623) (lf 3383707) (lf 13745036271623) (lf 13745036271623)) (lf 1368103) (lf 15906480325) (lf 132507192058063)) (node (node (lf 7748434236364146507923) (lf 16644292638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 1531274456545656852) (lf 16980598971)) (node (node (lf 1261025489527668744) (lf 16107724912) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16711491737) (lf 123709890863261) (lf 3408153)) (node (lf 8191210140627843104918) (lf 1630403) (lf 59930162520133) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (lf 123705863954589) (lf 12027736546106338197510) (lf 1071983720075411622)) (node (node (lf 24740957921293) (lf 86871619387416) (lf 24740957921293) (lf 24740957921293)) (lf 11879653541) (lf 16040714383) (lf 1153054011597390000)) (node (node (lf 117110136283283) (lf 16107044899) (lf 117110136283283) (lf 117110136283283)) (lf 97318390276241) (lf 9076798001593970114710) (lf 9445872510601273245884)) (node (node (lf 981886983952629915) (lf 16644751446) (lf 981886983952629915) (lf 981886983952629915)) (lf 11658617006051033448476) (lf 53332689936415) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (lf 303139) (lf 114362498449544) (lf 1941613)) (node (node (lf 96217938927759) (lf 138548666662936) (lf 96217938927759) (lf 96217938927759)) (lf 4094042157) (lf 16174948557) (lf 2056371)) (node (node (lf 17044108140551) (lf 131952670539816) (lf 17044108140551) (lf 17044108140551)) (lf 12550824083) (lf 1810525) (lf 17249018081)) (node (node (lf 121506572230797) (lf 15772467302) (lf 121506572230797) (lf 121506572230797)) (lf 139100905971869) (lf 1008928926708973774) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (lf 88255274378863047984037892) (lf 1679437) (lf 139104127590573)) (node (node (lf 7674638256168252833928) (lf 138548935098396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 14430150867) (lf 16712130775)) (node (node (lf 711652314142883974) (lf 14228676692) (lf 711652314142883974) (lf 711652314142883974)) (lf 170428463464486) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 86441664369572614550765582) (lf 17248526513) (lf 1013431976714698912) (lf 3178821))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 6912598055) (lf 15906480269) (lf 1080995317913796814)) (node (node (lf 46730922074131) (lf 12080021539) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 1098999269653364884) (lf 1711436586065690716)) (node (node (lf 10268876937) (lf 16913031292) (lf 10268876937) (lf 10268876937)) (lf 8254890043) (lf 139103053717661) (lf 3522841)) (node (lf 1318945) (lf 55531042086981) (lf 1099008066820260036) (lf 3424597)))) (node (node (node (node (lf 873787397950718084) (lf 3539297) (lf 873787397950718084) (lf 873787397950718084)) (lf 10805829777) (lf 15503909063) (lf 7584145509)) (node (node (lf 112710479126669) (lf 98966247473176) (lf 112710479126669) (lf 112710479126669)) (lf 385069) (lf 53331750412305) (lf 1666398938913718322)) (node (node (lf 117110136316053) (lf 16912449571) (lf 117110136316053) (lf 117110136316053)) (lf 16174686377) (lf 6376087579) (lf 210014909087806)) (node (node (lf 33537051025429) (lf 15033262176) (lf 33537051025429) (lf 33537051025429)) (lf 16980091067) (lf 6376087583) (lf 3457321))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (lf 1351843) (lf 13960249480) (lf 68727060930637)) (node (node (lf 113811198828687) (lf 92369446043676) (lf 113811198828687) (lf 113811198828687)) (lf 7315365933) (lf 16175079633) (lf 9224480056518695862450)) (node (node (lf 47830433718279) (lf 13087703092) (lf 47830433718279) (lf 47830433718279)) (lf 33538661720085) (lf 68725718605909) (lf 3187075)) (node (node (lf 121506572181645) (lf 16107044971) (lf 121506572181645) (lf 121506572181645)) (lf 516155) (lf 1004422578034032798) (lf 3522869))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (lf 125906229469349) (lf 5436448781) (lf 1957999)) (node (node (lf 5570224147) (lf 10603749406) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 14430134419) (lf 140754200477940)) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (lf 1482921) (lf 123709890977949) (lf 3244301)) (node (lf 122606352326807) (lf 2105505) (lf 1153045214430625952) (lf 3293511))) (node (node (node (lf 10268778631) (lf 92368640737296) (lf 10268778631) (lf 10268778631)) (lf 127004935774343) (lf 6376005711) (lf 62129856946257)) (node (node (lf 46731190542357) (lf 14227767331) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715618958) (lf 1761367) (lf 14020088513050138345532)) (node (node (lf 32437673631771) (lf 126458065109076) (lf 32437673631771) (lf 32437673631771)) (lf 12685107355) (lf 9298167940976811344028) (lf 3375389)) (node (lf 18144022437905) (lf 15369609413) (lf 9003074083391570215076) (lf 3408215)))) (node (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (lf 10805813401) (lf 118211393151111) (lf 197918938923048)) (node (node (lf 918828891648401540) (lf 117657945423896) (lf 918828891648401540) (lf 918828891648401540)) (lf 1417379) (lf 12396716465226540220432) (lf 2007251)) (node (node (lf 117110136283269) (lf 13087604776) (lf 117110136283269) (lf 117110136283269)) (lf 1466419) (lf 16846135515) (lf 141304224751857)) (node (node (lf 85837127663781805736280084) (lf 138553498501216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685058221) (lf 6375989279) (lf 3244331))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 12175328519692063703106) (lf 110016382146554406048989228)) (node (node (lf 82208726765350394861289480) (lf 116558702215196) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 15906250925) (lf 8855446076609906966672) (lf 16712114357)) (node (node (lf 5838659591) (lf 125356405981236) (lf 5838659591) (lf 5838659591)) (lf 1387137825643986964) (lf 53332555767837) (lf 3260675)) (node (node (lf 8117288054694580748428) (lf 16912449643) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819325087) (lf 1585320401457348688) (lf 3473719))) (node (node (node (lf 13355901063) (lf 3473789) (lf 13355901063) (lf 13355901063)) (lf 6641602578041397330052) (lf 14027432133) (lf 7449927759)) (node (node (lf 14161191059) (lf 123155906297886) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 12544200348022960848916) (lf 8389615675)) (node (node (lf 10330320810210796666888) (lf 15436636262) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711590041) (lf 123709890928845) (lf 3457297)) (node (lf 122606218043535) (lf 581699) (lf 15504023779) (lf 3244363))) (node (node (node (lf 10268778629) (lf 116557896908816) (lf 10268778629) (lf 10268778629)) (lf 1384489) (lf 14027448519) (lf 132507192107185)) (node (node (lf 29139004465157) (lf 15033720928) (lf 29139004465157) (lf 29139004465157)) (lf 62125695639569) (lf 1540282755446259734) (lf 141304224522429)) (node (node (lf 87421711769747) (lf 16644735060) (lf 87421711769747) (lf 87421711769747)) (lf 9224227824150620029082) (lf 1826911) (lf 3440927)) (node (lf 53328528777241) (lf 15369543813) (lf 6912794663) (lf 3539287))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x271e3b48851101d 0x14f40b089c98b86 0x1b6c38c49cb81fa 0x13ea4e7c3bd139b) (w 0x1a4438c49d18986 0x207e42d881e93a7 0x1d943a887f509fd 0x162c4ebc16513ab)) (q (w 0x1c3c34d870a93b3 0xc8407e833c8e17 0x276e43387f48e1f 0x1d944eec8670f71) (w 0xc840b0835113bf 0x273a4f1c0fd13c3 0x216c42c49e58b22 0x1bbc4f4c80d13cf))) (q (q (w 0x15044f6c5c313d7 0x1a742fc49ef8c76 0x9a41a745f38be6 0x1e7c127829b0776) (w 0x1cec39b873d0f16 0x2e22fcc0030e6a 0x4e40b049f185ea 0x27d632c871693e7)) (q (w 0x68e0d180db0315 0x6fc0e383770325 0x27e64ed876493ef 0x1a4c1a849fb89f6) (w 0x21ac3e089fd8e32 0x1fe43fe87490e9a 0x16a42d1844c93ff 0x280e34a84fa9403)))) (q (q (q (w 0x13bc01d810d002d 0x1a7c2764a0589d6 0x1ab427744ed89ea 0x281e361870509eb) (w 0x4f4504c32106a1 0x283626184e09417 0x215c507c86710c9 0xd2a508c6f30e32)) (q (w 0x42c0de4a138526 0x4f427e4a1582fe 0x27fc27d4a178986 0x2866261813d0b3a) (w 0x141e28386a70a19 0x13c2286c5a50822 0x287608f8a1b87fa 0x24fa50fc0f50679))) (q (q (w 0x28864a3894b0c82 0x288e35f86c51389 0x2896391872f133d 0xaaa513c6a30e09) (w 0x1faa514c3bf0782 0x239a515c7f510ce 0x1de2516c99d0436 0x684517c7b110a2)) (q (w 0x21543ee43398672 0xd941b089309463 0x28d625b85cc9467 0x219451bc8671015) (w 0x1a5a51cc5c710cb 0x1b5a422c751108a 0x1af436b4a3b8d72 0x28fe42887b0947b))))) (q (q (q (q (w 0x1eb2520c80d0b89 0x216c3f64a4393ba 0x1fd2523c80d148b 0x292627c8a37946e) (w 0x5f2409c8151025 0xcfa1b8c51906e2 0x142a28cc7470f5e 0xd8c4564a4b882e)) (q (w 0x1c52526ca33112a 0x21843794a4f8db6 0x294e42887ee94a3 0x29560d084e50ef2) (w 0x1fc43a687b5067d 0x29662d3850894af 0x1f1252dc6910e29 0x20342e44a5d90a6))) (q (q (w 0x13aa52fc7ed0e8e 0x1b6c38b4a6187ea 0x137e26184de94c7 0x10d2532c4190a0d) (w 0x8240f14a67896e 0xc3618682aa94d3 0xb6616e82d9069d 0x175a535c3f509d9)) (q (w 0xc8419f4a6d896e 0x1afc35c894a94df 0x29ce320870a94e3 0x25fa3bdc74d0ef5) (w 0x1f8a53ac6b90d86 0xa6c21f87a31012 0x1b1435c894894ef 0x29ee20c801694f3)))) (q (q (q (w 0x1b1453ec3a30e11 0xa6c3a287a494ff 0x2a0634f850a8f4b 0x1c22541c4cf09dd) (w 0xaaa542c3af0d8a 0x16242e34a878dce 0x171443289ce9513 0x2a3632c871a9517)) (q (w 0x2a3e2b786c309dd 0x2a462ad856d0899 0x2a4e219845f0869 0x5a54ac85b0f5d) (w 0x1c224b5c91512d6 0x191c3854a978d3e 0x20543da4a998ae2 0x295c2714a9b8fe2))) (q (q (w 0x2a7e20c850a953b 0xfd42b6810d09d9 0x297e52f84e69543 0x29ea551c8150fe1) (w 0x1b8438c4a7b87ce 0x2a9e3498718954b 0x138a554c6e50a59 0x1e8c14d4aab8d2a)) (q (w 0x2ab62b48a848f47 0x1132557c4670d09 0x175c243851d08ca 0x195c38d4ab18baa) (w 0x12dc18b868c9567 0x2ade4e984fa956b 0x234646888d9002d 0xcf446cca3f10b9)))))) (q (q (q (q (q (w 0x3d42a2838b0de6 0x28165488a049573 0xc84548c6db1571 0x2af646c86f29577) (w 0x264255fc5450de5 0x1ada560c38b0e46 0x46c276451f8a3e 0x113400b856d07ea)) (q (w 0x281650284d109a6 0x5c2561c56d14d5 0x1b6c3794ac58106 0x2b2610085c4958f) (w 0xa9c15285250dd5 0x284636d8a108dd7 0x121c565c5270b5d 0x1ffa566c1eb03c6))) (q (q (w 0x2b3e3e185010e9e 0x228c568c3fb0be9 0x1ada569c23f048e 0x2af419d4ad58dd2) (w 0x2b5e36d838b0a8a 0x225c19086bd15a6 0x1c8c4574ad3949a 0x162427c4ad395a6)) (q (w 0x2b6e3a887f515b3 0x2b4e35e8ad30dad 0x2b4a56ec6950679 0x104c502888d06b6) (w 0x18411c86cd07ce 0x2b4e35e88a90c0e 0x199421f8a31106d 0x28c642887f8906f)))) (q (q (q (w 0x2b8627c8adf90d6 0x21ac3dec8510f79 0x2b9638c834f15c7 0x1e7c573c84f0e75) (w 0xb143294ae98006 0xaaa575c5ef0bea 0x1f7a1cdc39b075a 0xeb621f800315ce)) (q (w 0x15044f5c9eb0b7d 0x27a43794ae78c6e 0x2baa576c5c913d3 0xc8419d4aef880a) (w 0x2bce42787de95e3 0x14b256dcadb0fd5 0x17ba57ac1830aba 0xc841a74af78c9a))) (q (q (w 0xe741d882aa95f3 0x2bee4328718873b 0x16fa3a1c7450e85 0x17ba3a2c86d1026) (w 0x2bfe26e8afd87da 0x1c52580c9db10ad 0x21ac2df86ef0cee 0x1d443a4880b10ae)) (q (w 0x14f427c87f50ff2 0x1c8c45785890db6 0x20543fe4b038986 0x228a583c7c1160b) (w 0x2c0c4554b098c3a 0x2b4c44e8417113e 0x227a581c72d0812 0x1b6c3774b0b882e))))) (q (q (q (q (w 0x14fc08084e0961b 0x2c46106888e961f 0x2c0c589c6cd0dad 0xcd42f386969607) (w 0x1bcc37784e109ba 0x22bc451853d0db6 0x1fac58186b90d76 0x211c3fa875110ae)) (q (w 0x162427c87f70e8e 0x2b4c44e84c30812 0x2b4c1ad889695a7 0x16441de8ae495a7) (w 0x2b4c5854b038db6 0x292652485c295a7 0x1b5a585ca470b85 0xe041ec4b158d76))) (q (q (w 0x2c6626184f8962f 0x1a1258dc9e90b85 0x170a58ec68d057e 0x2c7432a4b1f946e) (w 0xa2c13d4b218d0a 0x2c1c1a9428b85ca 0x4e419084ff1647 0x2762593c589164b)) (q (w 0x1d3c3b749d98266 0x18c4343897c8edf 0x1d2442e86f10c5e 0xf641c0833b0f62) (w 0x2ae446d88bf041a 0xbac17283211606 0x1b6c133823904f6 0x25d41b18921048e)))) (q (q (q (w 0x1afc35e86bb1272 0x2b4c30480611626 0x2cae24e85c69653 0x2172596c0f71171) (w 0x1bbc2738b2f94a6 0x17d431783ed1663 0x1a442704b338be2 0x21743f88b358de6)) (q (w 0x1ec43da87490e9a 0x1cf439d8002966f 0x1cf61c0870e8e77 0x138259cc6bb1665) (w 0x217434a87490fde 0x2cee59b86f3067a 0x9ea59ec6bb0bdd 0x18411c868705ca))) (q (q (w 0x17cc56c8984967f 0xcfc3178631047e 0x1fd442e87b50dde 0x1fc43a887490e9a) (w 0x14f427087eb0fde 0x2cf44c247ef8db6 0x26125a0c62f0c62 0x2ce611f82471672)) (q (w 0x21743a487b1067e 0x1fbc2618b410dde 0x13823f7c6db0a7a 0x263256dc4c315b6) (w 0x18bc1f68b3f0fde 0x21743f886ef09ce 0x1ec43da87490e9a 0x105c1908b39067e))))))) (q (q (q (q (q (q (w 0x102456d86070c12 0x1382304c53d0db6 0x1ebc3f6833f0d2a 0xbac17283d88e9b) (w 0x3f41b186088f63 0x248a304cb2915a6 0x3f456d8609082e 0x2ca41b1853d0812)) (q (w 0x118c32a460995a6 0x79a3f7c6870d1a 0x17a437747f18302 0x1fac42b8b3f89ba) (w 0x130c56c87f50ea2 0x24fc20b86db1276 0x14f420486bf0d76 0x2d0e03681649683))) (q (q (w 0x2d162c4859111b9 0x2ca43048b410dad 0x1e9441d46098d9a 0x2d0622d86ee9653) (w 0x1f0a3ccc74f0f31 0x3f453747c38e9e 0x1d3e3a787b694df 0x1d323dbcae90535)) (q (w 0xfb42fa474d81fa 0x1fb43a684e7047e 0x2cdc19e4ae981fa 0xa6a5a4c693168f) (w 0x2cbc270479f8f3e 0x1a443774b4b8dde 0x1fac42b84e1169b 0x1f7e3ef843e969f)))) (q (q (q (w 0x1bca1c9c3930555 0x216426e8b518d22 0x20fa5a9c7470fda 0x60c296483f9082) (w 0x1ebc42d876696ab 0x2d6607e833e96af 0x2d6e09883bd13c5 0x2d6a596c0fd1659)) (q (w 0x24c0e34b5d83f2 0x1d1c3f684e696bf 0x2d8e32785f096c3 0x138a574c85b15d1) (w 0xd525b2c5f507da 0x29143b34b678262 0x1cdc39a800296d3 0x1cde5ae88e88e6b))) (q (q (w 0x2d9a5b5c17f03cd 0x91c4d54b6d877a 0x13825b7c6bb14e2 0x2b6a3f6c7470fda) (w 0x276c3d64b718a7e 0x4e453784fd16e7 0x21043cb4b758986 0x2dd62048b748f2f)) (q (w 0x2dde4f989f909f9 0x1fda5bcc4c30272 0x13f42de89ab15d2 0x4e45928b79048e) (w 0x10245ba83631266 0x2644261860704ce 0xd6c4a580fd082e 0x130c56c4ae995a6))))) (q (q (q (q (w 0x2dee0ff85c296eb 0xc845becb2309f9 0x2ba45388b7f8272 0x99c20489910986) (w 0x2b6a574c41715a6 0x5825c0c53d01fa 0x20d25c1c4e116d2 0x19dc332838f14ba)) (q (w 0xdb431082df08f2 0x1bbc4e68715056e 0x215c43585bf0de6 0x1fe43a887491016) (w 0x2b6c56c80f70fea 0x17ec20486db0b12 0x2d623a4c4c30a7a 0x1d2241ac22f0466))) (q (q (w 0xd4a3a4c4091702 0x1d3409387470f76 0xbb41758b39159a 0x99c11c827b1246) (w 0xc8436d80fd00c2 0x2c0c46e820d06c6 0x2cec56088c10642 0x99c2dc80fd0db6)) (q (w 0x18243a4853d0c0e 0x24ea175cad3082e 0x2ba43a482eb06b6 0x1372175cad3082e) (w 0x4d40b2460787da 0x1d2639182ea8c13 0x1da23a6c1f913b1 0x1624524476990a2)))) (q (q (q (w 0xa2e11c828a93b3 0xbac35c87490dad 0xc841a942eb8d9a 0x297635c8b128e93) (w 0x2972560c41712e1 0x1940b24a5d8e46 0x2ce630e89a495d3 0x2e0627e869506a5)) (q (w 0x13f25c2c4050be9 0x1fd45c04b878d2a 0x16242e14b818f72 0x2e2e30e89749713) (w 0x2b4c1338409164d 0x2e36175835b1272 0x1d463a887b906a5 0xbae1758b8d1581))) (q (q (w 0x28123dccb271321 0x1af4030823907ce 0x702560c98b140b 0x104c5604b8d82fe) (w 0xc845938ab91182 0x105c3dc86db05d6 0x10241338ad314ba 0x2b0604a80ca8f73)) (q (w 0x2c9e19e86930de5 0x1d1e3a387af10b2 0x1ebe27f8a370b8d 0x248a42cc40509d9) (w 0x202c5c44a378b12 0x219c0ff85451713 0x4e45028b811172 0x1ee449d894b128a)))))) (q (q (q (q (q (w 0x2974569840904ce 0xbac20b841306b6 0x1bd636d86f485d7 0x1ee643087b5164d) (w 0x2dc2175c36505d5 0x15bc2774a058202 0x28661de8a1895a7 0x2d1a5b8c1830381)) (q (w 0x7925a3c38b0202 0x18c43774b8181b6 0x199411a8b28971f 0xcd423c82df0d2e) (w 0x188415b8677070a 0x1bcc2df8715139a 0x202c435884b0dde 0x219c428881510ae))) (q (q (w 0x2b6c3fa87f90ffa 0x14f436d84c316ea 0x1fe62678508866b 0x1bc219ac5890669) (w 0x1ada3fec6390712 0xbb405c46eb8dd6 0x2ca658384fc95b7 0xcf21c9c39f0725)) (q (w 0x277c0b0439f9486 0x2e4e2d385ce9723 0x17d45cac4670be1 0x2e660178436972f) (w 0xb325a3c54b168d 0x152c59d4b9b8c5e 0x2cbc3794b9d8716 0x3dc2a58a0c973f)))) (q (q (q (w 0x2e7e5cf84e09743 0x1c525d1c0af0199 0x152c2704ba58cb2 0x5dc0bc8a76974f) (w 0x1b342ef861082f3 0x2eae2d285049753 0x2eb626a85a10a09 0x28b25d7c4d70a15)) (q (w 0x28ac2704bb18b3a 0x1fac2704a2b93a2 0x2cb43fa854b10ce 0x1af449c84c313a2) (w 0xe9415547f59172 0x1dbc0af4867872a 0x2ece244867082bf 0x29da5dac2c3038d))) (q (q (w 0x273a32fc65f0cc2 0x12b42eb4bb78b3a 0x1bda5ddc5651773 0x21444104b2f965e) (w 0x251450088d49043 0x21044134945926e 0x28062d385d4904f 0x2ef625385a50ba9)) (q (w 0x17425dfc5670bad 0x5e25e0c5a10aae 0x2943db4bc3814a 0x73c0bb81750146) (w 0x1bc2051c1f3039a 0x2a6c27241778c62 0x99c2048610978b 0x2f260c0837e978f))))) (q (q (q (q (w 0x10d256fcadf13a1 0x6040e04bcb8112 0x2f3e3208706979b 0x4f42ce8adf176d) (w 0x2f4602a861095bf 0x1a3208bc11709e1 0x1d0c0014bd3896e 0x68404781788e87)) (q (w 0x141a047c1f3033e 0xe340474bd58b42 0x73405380a502f2 0x7cc3bc877f039e) (w 0x177c3688610811f 0x2f5e05580cc8eff 0x71a5ecc41b0869 0x340a84bdb806a))) (q (q (w 0x14091415182aa 0x15842774155801a 0x190c1fb85ee97bb 0xe9c1cb82aa97bf) (w 0x2f8e0808ba697c3 0x182a5f2c61b1365 0x130c5154be78bbe 0x1e0e3e687829457)) (q (w 0x1f425f4c41b14cd 0x2bce1f9843f15e6 0x9825f5c6ab0bed 0x27c25f6c0350586) (w 0x16456d49f1891e 0x2fb611b8bec95b7 0x19ca11dc23b0661 0x18ac33743318c56)))) (q (q (q (w 0x108e1f384228cdf 0x101a2f0c3eb0bc1 0x8e413d440787ca 0x8e611c827c84f7) (w 0x194213ec62b0ce1 0x18a432946518c52 0x195631486548ca7 0x97a130c23704c1)) (q (w 0x8dc131425f846e 0x99611b826484c7 0x2dba338c6cf1479 0x18ac5d946738d72) (w 0x18fe310863e96df 0x1332139c23104e5 0xf741f944cd87c2 0x103e1ef840e87e7))) (q (q (w 0x1772332c6230cc9 0x8bc12745dd8c4a 0x9461178250849f 0x2d8a568c6c715a1) (w 0x1b1c5c24b638d82 0x45e3658116970b 0x2e72558c3e51561 0x1b1c5774b9d8202)) (q (w 0x197e311865e95df 0x17e23fac6bf0fe9 0x1d0400145f9845e 0x1ce639c80028e83) (w 0xa2001c73f0005 0x1e6c14d40298e96 0x1d2e3ce829a8e7f 0xb8a14dc7a10535)))))))) (q (q (q (q (q (q (q (w 0x1f6c21f42e38f4e 0x1e763ee843e8f37 0x10fa3d0c7e1087d 0x1f9421f47a78fc6) (w 0x13363f484cc887f 0x177228dc8010a35 0x20742ee47db9032 0x177640d85dc8fbb)) (q (w 0x1a5a3f0c8470d2d 0x213434b47e39092 0x1a5e42586968fcb 0x1f8228dc85b0a35) (w 0x21043af47e190b6 0xa642080288ebf 0x1f8a171c84105c5 0x20543b647e390a2))) (q (q (w 0x1e0640a87808edb 0x1d823bec7cd0ef9 0x214c39f47618f9a 0x1e6e429879a8e7f) (w 0x1d2a39cc8550e71 0x21543ce474b90aa 0x1e36427878c8f3b 0x1f523e6c84f0fa1)) (q (w 0x213c41447d1909e 0x1f6e42787da8fab 0xa6a001c8390005 0x20e43d0429b9072) (w 0x1e2640487888f43 0x1f5a3e9c8090fa5 0x20243a047d79012 0x1e9e40487a68e83)))) (q (q (q (w 0x1d623bac7cb0ee9 0x111c00b47598f96 0xfa61f48016888f 0x5a1f2c3e5002d) (w 0xf6c00b47cb92c6 0xf9e1f3801687b7 0x5a1f5c3eb002d 0x112c00b44438886)) (q (w 0x1fa648f80168897 0x5a400c95b002d 0x25bc00b4809929e 0x20664b38016902b) (w 0x5a40dc953002d 0x226c00b481d92be 0x20e64ab80169053 0x5a420c937002d))) (q (q (w 0x22f400b484790fa 0x5600a844c802f 0x1132424c8f50899 0x44226400b8016) (w 0x113648688488023 0x1f2a2f0c23d0bc1 0x23cc1ed47cb9216 0xfae11e83ea87b7)) (q (w 0x17723eec2350fb9 0x8d43ed45dd846a 0x1fa647687e88fb7 0x2022400c9031001) (w 0x246440a480991f2 0x20664888818902b 0x207240dc8fd1035 0x224c414481d920e))))) (q (q (q (q (w 0x20e647f88389053 0x211a420c8f11081 0x22d400b484790ea 0x1fd63fa8a70802f) (w 0x1eda424c07717d1 0xcf412283250646 0xfec21b47b78686 0x25aa426c4b71097)) (q (w 0x26f40058011002a 0x12dc1ff8436909f 0x214e3e1835090a3 0xef45db885590de) (w 0x1c2242dc13d0642 0x1ab443ac6510592 0x1b0c27784ed08ce 0x282a43ec561140e))) (q (q (w 0x16543d3489b877a 0x21d438248b58b36 0x7345e181ce90eb 0x282a053c1cf014e) (w 0x274245ec321073e 0x14bc2e148f393fe 0x131c26283ac91eb 0x14fc07b8a5e875b)) (q (w 0x242e5b484e691ff 0x14fc07b890d82ce 0x2914555833c9233 0xafc543491f952a) (w 0x2cea49bc70b0e12 0xc1c155494f9692 0x4ac39d49538622 0x256e2c18aa492af)))) (q (q (q (w 0x257e24a8499087d 0xd2c32886af0e19 0x71c5f68095012e 0x259e356850a92c7) (w 0x170a4b7c0f302cd 0xcac5e445858b0a 0x281e1ec89530dce 0x297e1de813113f9)) (q (w 0x1b942d584d515e9 0x135c0a580e6950f 0x42c0bf832d154b 0x2bd603a896a9557) (w 0x24544de89531111 0x3bc09a87429677 0x2d260b3816501f6 0x2ece09580ef02c1))) (q (q (w 0x2d2403580690e85 0x21942e14b499766 0x14c42c1895b176f 0x4ac19483509787) (w 0x2fbe30e89a897d3 0x2fc629885830b85 0x5822c2c5310b09 0x1942094c0ef0252)) (q (w 0xd425f9c70708d6 0x29144ee84e10d2a 0x4c40b087670eca 0x1d8e001876297eb) (w 0x5825fbc11d09dd 0x1c6a5fcc12b01d6 0x10ba5fdc3bd0b22 0x15ac5304bfd882a)))))) (q (q (q (q (q (w 0x300608f84ee97ff 0x300e2d685ab109d 0x213c1f385591801 0x142420c84110296) (w 0x2ffc60189150a0a 0xd3a600c6c5099e 0x9ac1a94c058d26 0x24c03e80ce980f)) (q (w 0x2f5e03a8bd69813 0x2c605c4a5019d 0x312606c09300fa 0x30460558c0f812a) (w 0xa2609c4990b91 0x92403580fb07e2 0x1a409781648053 0x92609a8956825f))) (q (q (w 0x29924abc13106a1 0x283c3b24a65829a 0x1f0c50789fc982b 0x171460bc8171016) (w 0x306629e85c88b8b 0xe3a60dc6db02ed 0xdbc39f8c1d8f8a 0x1be637c86ef0c4e)) (q (w 0x2a7a60fc6270ddd 0x16b42834a9f829a 0x30245eb896a9843 0x28763658a1c9847) (w 0x25aa586c6311619 0x1c5a612c14b029a 0x137216ac2d305aa 0xb52613c3e107ba)))) (q (q (q (w 0xb4616982d1180a 0xb4e24f879b0fcd 0xb5636884170a09 0x41224fc621183d) (w 0x3ec0b341058ec6 0xfbc1d6476380d6 0x1f9e61384e109ce 0x201407780eb0aa1)) (q (w 0x30163ef87a10e76 0x1c2260fc6491451 0x1b141d1834b0d5e 0x189c31187149853) (w 0x30b637187189857 0x13ca617c4170c15 0x11e438a4c31899e 0x2fda619c58d0b8e))) (q (q (w 0xf925fbc6cb099e 0x1a43044c35807a 0x3bc06b84e08c13 0x54008880081af) (w 0x133c5254c378016 0x30ee14083529873 0x64a61ec76d02c1 0x8dc61a4c3f841a)) (q (w 0x31062c68718986b 0xd4a621c6e30e2d 0x11942bc4c458262 0x6bc0654c4789e2) (w 0x2c425580ca835f 0x312600a83e68957 0x312e3d388310c7d 0x1a3a626c83b0cc9))))) (q (q (q (q (w 0x592627c6ef0c5e 0x49c2e18c51938e 0x133c282850b0afe 0xf6460f868e98a7) (w 0x2c008881a983f 0x308a4c5c98b002a 0x315e5558c558416 0x233262cc63b087d)) (q (w 0x14f42a2897f17ee 0x21bc38c4c5b8a5e 0x15c42ae884e98bb 0x3186373870c98bf) (w 0x141a631c781039d 0x3162632cc251806 0x279c5fc86ef0e86 0x2fe640b880d0ede))) (q (q (w 0x26438386e5109d 0x1c9c1ec8a290c92 0x26f448a89c51446 0x17b204cc2170636) (w 0x184442e85d91042 0x114437786d1082e 0xa1c16984551366 0x316c5fc85c90c32)) (q (w 0x9ec1c980990db6 0x233405580af0162 0x85c62b80cf019a 0x1b4444831b0976) (w 0x9fc032806b00d2 0x26f44dd8913122a 0x2664e089a912d2 0x1fe421f8b4912fd)))) (q (q (q (w 0x59437781270c76 0x205c406876f13ce 0xb4e4b489bb1226 0x25fc1f880fb1219) (w 0x4ac09a87f90e76 0x24364b48913024e 0x2dc20884a30921 0x1b94155884f0cd6)) (q (w 0x1c2432386490dce 0x2fe64de89150e16 0x316618d821707b1 0x288c1d1872717f1) (w 0x2fe62978c5b138a 0xe3c34a83b706a1 0x18f42f4891909ba 0x279c4ee86f30dde))) (q (q (w 0x2d243b38765148a 0x1e6c21f890d0f8a 0x25a44dd89130fbe 0x1b44629897f0db6) (w 0xe3e30c89b3082e 0x2224466831b18ad 0xe3c1f7849b1232 0xb4c4bf85c90926)) (q (w 0x1b4419986db18a6 0x2fe430c89b3082e 0x1f8404683ac85a7 0x184405485d9017e) (w 0xa24133826b069a 0xeec3d182fb0486 0xa205fc3b70e22 0x1cec19387a3011a))))))) (q (q (q (q (q (q (w 0x2fa41a8826904d6 0x1e5c3af80bf06aa 0x12ec10b8c1e8053 0xa2046c7270636) (w 0x1d9c3b2876b13ba 0x1e9c486875b1692 0x244c3ef879d087e 0x1b442bf89691376)) (q (w 0x1641454029882e 0x199c34686130922 0x2334543884f0946 0xa422783ef1232) (w 0x30044bf808d1112 0xb4c4e283a30e4e 0x26cc368841717f2 0x164447380990c32))) (q (q (w 0x24542bf858d0b06 0x27044c789a9137a 0x133c16a402997de 0xedc1dd87a28133) (w 0x1bbc38c87410c7a 0x279c5078bb3017f 0x205c406880b0ede 0x271436d8c5b0b86)) (q (w 0x25a44dd89130e4e 0xb4e32b87148487 0x75406442fb8d1a 0x143c0a781d5819e) (w 0x13540038005006e 0x199c233884f080e 0x25fc121868d0d1e 0x1b4420b80990862)))) (q (q (q (w 0xc6c25d86191366 0x1ac034806d1112 0x27044d4815700ca 0xe3e5f7898f0052) (w 0x1c9c2e18c5b1389 0x243662d85c28bd3 0x24660b289df16d9 0x1dbc30487630485)) (q (w 0x2fa121c5e9102e 0x283c3048bb30ec6 0x2034405876f13ce 0x1b6c62d890d102e) (w 0x2fe4b489bb1226 0x184430582ef0555 0x1c2432486ab0dce 0x199c42745e98e16))) (q (q (w 0x1ac426a85710c16 0x49c07b850f119a 0x2436368816502ce 0xecc5148bf511cd) (w 0xcac466837f01ee 0x213c155855d0a42 0x191c37d86670cd2 0x2454347868d0c92)) (q (w 0x277e29783a3137a 0x9ea48cc1311231 0x213c309849100b2 0x1c1c29086470cfe) (w 0xf14373832b06fe 0x277c18983090556 0x1da440785c10926 0xe8c2f4852f121a))))) (q (q (q (q (w 0x90c05f89c51446 0x1b4420b809912fe 0x9fc1c786191366 0x263c4d489bd122a) (w 0xe3e0148bef1382 0x26cc407c4170869 0x1b444484bb0c32 0x2fbc4e089a900ca)) (q (w 0x195c38e490d931e 0x99c1a886130d26 0xef448c89dd141e 0x30940b288e70eca) (w 0x133c50e850b024e 0x213a5a4c4170da2 0x24625d9c4a3095e 0x300c30988e704ce))) (q (q (w 0x1b9c38386470cfe 0x277c18983090556 0xe8c2f4851d1766 0x90c05f89c51446) (w 0x1b4420b8b4912fe 0x26ca05fc9bd122a 0x243405f82438c32 0x2704014838f1352)) (q (w 0x2792014c98f17de 0xe3e5b680bf95c6 0x2aac18d84bb1845 0x80c46688e71112) (w 0xa40f781ff03f2 0xa65f7898f1382 0x2cfa486c6e70e0d 0x273248cca4513ce)))) (q (q (q (w 0x1d8c39d49df976e 0x2c6a094c12f0252 0x4461a412f8db6 0x2cfe355860a9447) (w 0x2d262c685830f4d 0x2ede2c685830fbd 0x2fe633384130c25 0x1f04600c76d02b9)) (q (w 0x308e29e85c2983f 0xaaa61ac49b0b91 0x171a629c3130612 0x1ac43084c57938e) (w 0x1b6c4f54c5b8a1e 0x104420c8c4898cf 0xd2c5f681bc9893 0x31ae30c89b498d3))) (q (q (w 0x26e400a80111031 0x31be08783e698db 0x26c2638c4cf1439 0x60c0de4c738c32) (w 0x10442d6850498eb 0x2a4c203843298ef 0x182c177827a98f3 0x291c2734c7b8c22)) (q (w 0x178631685e098fb 0xc621a80310859 0x25da63fc4070859 0x320e4ba8c818c32) (w 0x13c2642c61d18e5 0x291c2704c87821e 0x1442174c898b86 0x323626b83e89917)))))) (q (q (q (q (q (w 0x170c432c8650e29 0x324636d8659191f 0x32a014c35b0051 0x261a649c30b015e) (w 0xcb41a54c958c32 0x4c446e4bed97da 0x3266241827c992f 0x25325d3c0f7174d)) (q (w 0x1f4c4184c9b984e 0xd4a64ec63f07e6 0x1e7c3a0824904e2 0xac0654c9f8f46) (w 0x163c2e34ca1819a 0xfc407d84e68b1f 0x15f422285769947 0x33401580a08aef))) (q (q (w 0x12842ea457d8196 0x2e2653c5a9194b 0x2e60f381e505e2 0x282178c4490b46) (w 0xaf4019846d036e 0x108a654c0c7019a 0x1af42784cab890e 0x32be2b084ec995b)) (q (w 0x2f42658c6410e09 0x190c3474bd180a6 0x202c4ed84fa9967 0xe2c5084cb58b86) (w 0x1a4458d4a118a8a 0x20345228be30716 0x78a65bc53d0b86 0x1d644af4cb9815e)))) (q (q (q (w 0x32ee02a87e88eb3 0x32d265ec07707d1 0x330658d8cbf8d22 0x1f3e39a87cf07e5) (w 0x17c2661c64f0e19 0x332662c64504b6 0x1832663c0af0926 0x17c2175c60b05d6)) (q (w 0x177c59e4cc98bbe 0x3336267850a9997 0xbaa57dcafb0b85 0x1382667c6cd0bbe) (w 0x196c38a4cd181fa 0x335620b842c99a7 0x67a66bc4cf09d5 0xfec2754cd982e6))) (q (q (w 0x337625b868e99b7 0x160466fc4c91969 0x12dc2ea4ce18a66 0x144c28a84e099c7) (w 0x339609c84fc8a27 0x1ed2673c3210679 0x33a619e8c3d987a 0x1422675c6db0fc1)) (q (w 0x1b3c293852901c2 0x255451285d099db 0x58438781ff0716 0x138c3f9876f0e9e) (w 0x33be07a83dd07c2 0x13ba678c72f0ba1 0x1af4679c4eb0076 0x22ec677894d19eb))))) (q (q (q (q (w 0x49c0a781d10306 0x226467683db0a12 0x1484293852906ca 0x186c4b24ced8d9e) (w 0x33de1ad893499df 0x242c0b04ced99da 0x33e61158cf09217 0x73267dca4509b9)) (q (w 0x16444378783077a 0x14f4613478393ca 0xe04387893499fb 0x340607a816099ff) (w 0x33c2681c32119d5 0x14846784d0583de 0x27fc2804cf18a4e 0x3dc5bc4d078b3a))) (q (q (w 0x28f445d894d1a13 0x3414678872f044e 0x33c6290852707be 0x341607b853f09cd) (w 0x33d427780db07b5 0x342e29085290d7a 0x1c8c3848a8519fd 0x34144b688bb0d72)) (q (w 0x2914685894d19fa 0x33943ff87f70e9e 0xf841ef8cf112aa 0x2544290852b07ba) (w 0x33fe1b2889899e3 0x333a678cced19e2 0xf7c6724d0d8cae 0x3dc2714d0f87c2)))) (q (q (q (w 0x33da688c3dd07c2 0x60c46b83bd1416 0x1f0c5228d111176 0x344668787ff0fee) (w 0x29f2613c54b184d 0x281445d4a7d8e46 0x1c2453e83a9126a 0x291467e896d0e46)) (q (w 0x33e44aa8ad90fee 0x342c4a68d111132 0x33b44a88cf10d32 0x149c29583e107be) (w 0x2a6c19e452b8a42 0x46c1fe84ec94fb 0x14ae295896899db 0x182a678c4b90b9d))) (q (q (w 0x12842e74cf98826 0x1b446174d0b8b4a 0x341a688c5df185f 0x341e09e83e107be) (w 0x344e00a800b07b5 0x2f1419e4d15894e 0x345e1fd84f0978b 0x142a68cc6db1089)) (q (w 0xb1412f4d1b8da2 0x347e1d4870a9a3b 0x292a690c3bd11ad 0xea43844a4b8da2) (w 0x34562598d149a47 0x3496361856f0e19 0x31fa693c9db19c9 0xe9c3834c7f8062))))))))) (q (q (q (q (q (q (q (q (w 0x34ae08d83da9a53 0x214c3ff4d2d81b6 0x34be2ef8ad090a7 0x1c32698c3fb0be5) (w 0x11fc00584610c9a 0x34ce35c84370866 0xf8c1f086d91089 0x71c01581709a6b)) (q (w 0x1fac2714d378222 0xf741f080fd1a6a 0xdc2794d358642 0x253269ccd2d038e) (w 0x83469c8d3b9a6a 0x1c2435686e70326 0xea439183db0d72 0x1b5a69cc3651132))) (q (q (w 0x34fe4a88d3d8d9e 0x35063f589db1a1e 0x15bc4a680fd09c6 0x24d41b288991a72) (w 0x14ac1ee83e106b6 0x34e64b487230d72 0xc74254c4a90ba9 0x247412389590c82)) (q (w 0xf643a78363067e 0x139410d85a90fe6 0xf8426d81010aea 0x14bc45d872307ba) (w 0x208a6a1c32108d6 0x91c2f6833f0e9e 0x13c2411c3e307ba 0x34cc01686d70d4e)))) (q (q (q (w 0x34ce4b084050d72 0x2474699882312b1 0x1ae4383862f06c6 0x27e40b048238e46) (w 0xc8407a88229a67 0x2c6a1894d19fe 0x1c24383893508d6 0xddc1be837b06b6)) (q (w 0x6440c682a1054a 0xf6c3918d391176 0x25a435c852b12c2 0x1424243850a831b) (w 0xdf64a886cf06f7 0x2dda411c6cf0a11 0x2dde1f083df03fe 0x25346878b610fed))) (q (q (w 0x3d45bb89550ac2 0x2d8609c852f07ba 0x25340fc80fd16f1 0x15a42b788d712aa) (w 0xf7c5b088bb02fe 0x22641ad893506fa 0x1c1c235801506ca 0x1ae44b087230e12)) (q (w 0x2b121bec0e101ca 0x28bc0cf42118422 0x1eb419e4ac5867a 0x1c8436b4b61908a) (w 0x34cc2804d398d72 0x24d409c81ff01ea 0xf7c1b2835b1132 0x34ea699c58907c2))))) (q (q (q (q (w 0x25541b2889917ba 0x1ae41ad89351a66 0x34ee2b58a829a67 0x226400a8d35129a) (w 0x258428483650b5a 0x34cc4a886a30d72 0x38407288bb031e 0x36c373835b126a)) (q (w 0x255e19089569a67 0x22644ab87e10f75 0xc841f183e106ca 0x350e3e18a0a9a6b) (w 0x5fc46b83bd1a69 0x1b641ad89351a66 0x4045e2437d86fa 0x34ea5e2c3dd07c2))) (q (q (w 0x4e45bb4d338d72 0x2f7635c8bdc96ef 0x2534687891f0fed 0xf745bb895517ba) (w 0x14fc5e2491f81ea 0x34cc2d6801496ef 0x25545bb894d1046 0x247c4a886cf14b2)) (q (w 0x22ec0c789350642 0xd9444c83a90746 0x3841be838106ee 0x25840c680db01ca) (w 0x2b12072c9690a56 0x636190838b01ea 0x63e277846509e1 0x33da1becc4709dd)))) (q (q (q (w 0x15140b9818d831a 0x22ec4aa81ff12da 0xd944b4491f99fe 0xc8467587f694b3) (w 0x25441ad893519ca 0xf841ef84f1099e 0x25b41fe86bd07c6 0x296444c83db1a5a)) (q (w 0xf6e4b480e5123e 0x33fc09881f90f05 0xf6c0bf88d702e6 0x3944b68969123e) (w 0xc8467b43db92aa 0xf8c1f086db108a 0x255467e87eb12da 0x2a4a3c1c94d12da))) (q (q (w 0x1e0c4b4491f882e 0x34521edc0e507b6 0xc843f0478392c2 0x14bc0c688ba958b) (w 0x17542e681ef034e 0x14020c6c72b02e6 0x1b3458a41a78272 0x18744ae895916ef)) (q (w 0xf7c0d34bdd8c36 0xef44ab41a787c2 0x25442d388d7188f 0x1f9458287c3034e) (w 0xf8c1f083210d2e 0x33dc3f2c57f0db6 0x33f611385d299d7 0xf8c1f083210d2d)))))) (q (q (q (q (q (w 0x1e0c0c646978db6 0x2c1434b8cf6831b 0x34b62af84ec9a2b 0x63448e8bdd12c9) (w 0x14ac675872f06c6 0xf6c072896d12d2 0xcfa072ca591132 0x17c284418d8e9e)) (q (w 0x107c28343db8a0a 0x14ae35c8d3c883f 0x296636784cf07b5 0x1a5a5eec6971269) (w 0xf8407e84e31546 0x1e043e04ceb87ba 0x1aec30c89589a67 0x1b5c3968cee9a6b))) (q (q (w 0x1b3c1b1891d1a6a 0x351630d891c9a77 0x182c13c848b04f9 0x12040084d478c22) (w 0x247403c84351526 0x351c2ef89590c3a 0x108436789610a4e 0x1ac41ed4d4992ca)) (q (w 0x1742834d4b8d9e 0x35266a48d4b0c22 0x1b5c21086cf0e3e 0x35226a5c6cf0d72) (w 0x426a4c4210d9e 0x142c283848109aa 0x17436784351526 0x10844b08d4d80a6)))) (q (q (q (w 0x35460a6850e9a9f 0x279438a88d70afe 0xf8429e891910d2 0x1cac36b49198db6) (w 0x7642d94d538d9e 0x1b3c52c850b0a4e 0x76448c894c83b3 0x195c3338d5312aa)) (q (w 0x184c34e86b112b2 0x35246a786111752 0x10843678d4b12da 0x246632085f083b3) (w 0x39469d81d912b9 0x76602e850a81cb 0x1c8c1ad8bdd12d9 0xf841ef8ad9160a))) (q (q (w 0x34ee30e895897bb 0x2f765ee872f12a9 0x1af435d8bd118f1 0x1420d86d70d3a) (w 0x83c2e84c798d9a 0x22ec297857f11ae 0x309c26e8b19142e 0x1a5c4aa8aa3160a)) (q (w 0x24d44a6896d066a 0x1b5c35f86bd0d72 0xf741f083df17ba 0x1b342fd80e512a2) (w 0x285e36c87e08d2f 0xf841ef8d1519c9 0x24741368b7e984f 0xd941b189351132))))) (q (q (q (q (w 0x2dfe1f083df06b6 0x1a5c4ae80e512a2 0x1a5e3638d1681cb 0x133c5ffc6c317fd) (w 0x345e1018b2a9a2b 0x133c361811315a5 0x35261c5833c95a7 0x2a5a6a5c4a3086d)) (q (w 0x19fc1ec4a978d5a 0x14a429084ee8cff 0x353e0fc85c28a53 0x32c26aac41b0865) (w 0x1ca42e84cb18d82 0x86c2e84d578456 0x356e05a81ea9ab3 0x34ce0e68d3306a1))) (q (q (w 0x35226aec5a714c9 0xd640924d498642 0x12b42e7412582e2 0x39607289689abf) (w 0x358611383a10381 0x1e0a6b1c3fb09d9 0x8ac2eb47838022 0x359e26984ee9acb)) (q (w 0x2432689c0111a25 0x25843c1490d8c82 0x25846894783894e 0x107e0a4841e9a27) (w 0x194a428c07f10a1 0x134c34b4d698596 0x35b62ef85f49ad7 0x2aa26b7c5a90b9d)))) (q (q (q (w 0x1b045e74aa98b42 0x16842d28d12979f 0x22ec1c58bc49ae3 0x15942b3896d178b) (w 0x2b3c44d4d738a5e 0x1ab4382489b827a 0x1b4420b8612959f 0x24d41908d729aeb)) (q (w 0xd7e2af894d06be 0x35926bbc22b0ba9 0x307a1afc35f0e5e 0xd8c48e895700da) (w 0x22ec07a83bd0262 0x86c113887b11ae 0x15942eb81ef045a 0x25a4397835f1132))) (q (q (w 0x1f963f2896c9af3 0x35ce2af8d731299 0x35e46b987e50b99 0xd7c44c83210e5e) (w 0x157c64d47e592d2 0x1b448e4c9b8a5e 0x22ec112887b06ba 0x4e41ef8d0913ae)) (q (w 0x3a45354d0983de 0x7bc684894d02c2 0x1dbc5228c9b0bae 0x69c09c87ff0fee) (w 0x1afc69f835f1132 0x25a20d3c72f0afe 0x35042724c9b8e5e 0x159c4a688bb01ee))))))) (q (q (q (q (q (q (w 0x326c2e6852f0abe 0x1f9449a86bf034e 0xf741f0835f1132 0xd8c48e41a792d2) (w 0x1964302826d06bf 0xf8c1ef86cd12ba 0x14bc2ab8bc48c0b 0x256430e835e8fcb)) (q (w 0x1b3436b835f8d76 0x20943024bc592d2 0xf8c1f086db0fc2 0xd8c6a248258642) (w 0x2f165e2895d12d2 0x15fc2d18d210e39 0x1f8c43587e50b9a 0x195c3338d130db6))) (q (q (w 0x25344b68b210642 0x1af435c86bb126a 0x258436686d70d7e 0x235a3f1c3e307c2) (w 0xf7c2d1889b9136 0x226a64dc57f07c2 0xf7c64d8d130b52 0x35c44a8857f07c2)) (q (w 0x4c460f489b99ee 0x235c07a806d188a 0x8b410d88bb10f6 0x7bc48e822704da) (w 0xd8c44c89350642 0xd6c4b4836512d2 0x1f8c4ae889b0baa 0x25a40d38bc512ca)))) (q (q (q (w 0x1f8e1648652834f 0x69e4b4872f034d 0x21ee4b4872f0dad 0x33ba44dc4a11a25) (w 0x25a4366895d096e 0xc843f24bc5834e 0x1af42968935129a 0x21ec34d869f0d7e)) (q (w 0x25a4072889b178a 0x34e44b6487b834e 0x226a5e2c96910f6 0x226a677c0e50a5a) (w 0x1a8c3538cef0aaa 0x69c43d896d178a 0x235c1de8d0690f7 0x12044a88d130b46))) (q (q (w 0x21ee0d3887b1ae2 0x2f161ae8c9b1269 0x25b264dcd7112a2 0x1ae4296894d0fca) (w 0x1b5c34d869f0d7a 0x3941ae89350642 0x21ec48e89691936 0x69c44d89690e5e)) (q (w 0x14b42aa896c8fcb 0x128449a8d13104a 0x24740d380e506ba 0x1f9435386a310f6) (w 0x1b6c5ce482592d2 0x253445d89351137 0x154c2ab835d12da 0x25943c1852d0aaa))))) (q (q (q (q (w 0x24740d380e5104a 0x1f9435386a310f6 0x2f1468940e592d2 0x1b3c4a880e50902) (w 0x25a443d891d0fca 0x3960d384ad034e 0x343c3fd88270c09 0xd9c44c41a78dae)) (q (w 0x186c4ae41a7834e 0x69c48e86d70d9a 0x19ea0d3c35f1a7e 0x2f740d3435d907e) (w 0x1a5c0868d2a86bf 0x279446b8a9f1a76 0x253445d8869099e 0xc846758ab90fc2))) (q (q (w 0x226448e89350db6 0xf841b2836306b6 0x1b3c072895507c6 0x69a072c35f12a2) (w 0x396072896d0e46 0x18420d3c4d71495 0x105c3678c7b1a9a 0xd9e51c871a86bf)) (q (w 0xd7a302c12706a1 0x1cb436b471b8bbe 0x1f9607289650f07 0x24741af8d3512b9) (w 0x25843f2869d06c6 0x1b344ae47e58d9e 0x1f944a886d716fe 0x3944b2871f0d72)))) (q (q (q (w 0x309c4a840e592da 0x39667f80e50fca 0x12d625a8097019d 0x1f9633584a30d19) (w 0x1fee34784830d0d 0x10b2412c5df0bdd 0x1044251882787f6 0x21ee2098434907f)) (q (w 0x1dc44cc481085d 0x170a45dc1490a0e 0xfec66b48d78b16 0x3960728968926b) (w 0x17ba4a6c4d50a11 0x34742f749518d62 0x255634f86b10bea 0x35aa4b0c4b7086d))) (q (q (w 0x14742d94b7f8212 0x12dc0438436973b 0x158436184ea978b 0x309e22285b297bb) (w 0xdfa161c2c304bd 0x1f42174c9b830a 0xc4233840699d7 0x3f44f94467885a)) (q (w 0x33de501835299df 0x4400580151011 0x1084646497b92f6 0x323636885070a12) (w 0xc3267fc2e904f9 0x154211430d8606 0x341e21684370912 0x342601d84e9080d)))))) (q (q (q (q (q (w 0x14fc58781f51615 0x30e63688c389a1f 0x344e1db83bb14ed 0x348629e86db13d9) (w 0x323a695c03d04bd 0x1c2a69ac53d0db6 0x318269dc3a90e4e 0x1d0a630c2ab073a)) (q (w 0x2d4a69fc0f10206 0x544144b538a7a 0x22a6454800b0022 0x2aa25c0c0d91701) (w 0x42554c55509aa 0xd426a0c4a1095a 0x276c4ee81391406 0x26e40058c6c9a8b))) (q (q (w 0x3741a3823a98db 0x35360f88d00868f 0x35c62b6855b18d9 0x2afa49ac6c71269) (w 0x1bca55fc6db0716 0x2f241864d738712 0x1acc355820d07b2 0x29862af8a60861b)) (q (w 0x1e3409f8c07049d 0x35e63d1879f0e82 0x2ada6bdc475081d 0x18644824d7d8b12) (w 0x36063b681669aff 0x32606681b10191 0x13ea0d8c4170efd 0x1b40b3477f94b6)))) (q (q (q (w 0x360e09c835294b7 0x13ea6c2c7c306a5 0x96c5b14b239646 0x361e267869696c7) (w 0x13326c4c6b115a1 0x2b8c38b44cd8f42 0x36363fb8ce49b17 0x8c611982311b05)) (q (w 0x360e36d85890e29 0x244a6c7c53d1419 0x49c2874d9186b6 0x36561b289129b27) (w 0x13ca6cbc6571b05 0x2c4a6ccc6c707f6 0x243c4828d9b8e5a 0x1a5c480861d0c32))) (q (q (w 0x244a6cec9130d7a 0x3a46ce88eb06c6 0x8cc3f084c1067e 0x36444778235045e) (w 0x235a6ceca9511ee 0x1b6c6ce48d783f2 0x36743dd82309b3b 0x36746ca88909b3b)) (q (w 0x367e23185ee9b3b 0x8bc5378a430461 0x20d26d0cd9111de 0x34646c888ef0f5a) (w 0x224426182350466 0x181a11acd9d1b2a 0xb2c32846078a5e 0x14ec609483588de))))) (q (q (q (q (w 0x34662c485be9827 0x244c6d083651121 0x1c242b788b29b2b 0xcec19f838101ea) (w 0x23bc11782330d46 0x365447b86c31b22 0x2a5436b8235122e 0xd9444882310f76)) (q (w 0x1c8c6ca88f70d86 0x8be4898235122e 0x1542118c4810bad 0x1a4456c423388a6) (w 0x171a11acc3308ea 0x2a6c27048918926 0x24041af8d7e9167 0x242436b869d0d76))) (q (q (w 0x1cb411788fb0d9e 0x2412477c36311d6 0x187430d89010e36 0x8bc47d890904fe) (w 0x23aa117c8ef121e 0x253a117c22f06c6 0x50c0d348eb8a7a 0x1a3c2418330834f)) (q (w 0x19b430548ef8d0e 0x23de1d48a988cdb 0x244a47dc7510f59 0xf8c2ee422f845e) (w 0x1f6e1f187da8bbb 0x35a21f1c3e30fb9 0x119468447dd88de 0x241635e8a829203)))) (q (q (q (w 0x23da411c4cf1045 0x1b3417548f78e4e 0x24263638cda85d7 0x23fa486c6c11219) (w 0x8f418648ff83fe 0x243e1068a06861b 0x16c62d884490b69 0x16d630786a50c25)) (q (w 0x243a186c62d0619 0x214444460f8752 0x1e44b546139262 0x3645d7490f9262) (w 0x14c429d843e9227 0x281e00a8a22922f 0x288e3858835038d 0xcfa54cc3e31089))) (q (q (w 0x8bc3e74baf849a 0x342654d83428f9f 0x2a126b4c26d06a5 0x28ea542c6e50aba) (w 0x276c67b4d7f8e3e 0x4b427e4d9193ba 0x12dc2e94d958996 0x5844fc89d09b3b)) (q (w 0x30de4d28c3693f3 0x175a6d0c12d09f5 0x1cc425b8563044e 0x31be08f8c6e9b47) (w 0x7ac0f682090321 0x10fc29b84dc8323 0x369611787430f9e 0x369e09d832906a5)))))))) (q (q (q (q (q (q (q (w 0x29142a38b4109b9 0x16244c74da993ce 0x36b62a288cc9b57 0x36be43982011161) (w 0x36bc0fa81fb10e1 0x8c611885d09b5f 0x36c625985670ba5 0x2e92669c69119a5)) (q (w 0x1542834a399472 0x105c5d64db380a2 0x4f41aa4db58da2 0xff46754db7877a) (w 0x1b842c9871499d7 0x36e63ec840e8dc3 0x8bc2c9859914ed 0x1a7435884f29b77))) (q (q (w 0x171c22985c29b7b 0x35fe3678d7e9b7f 0x5e2051c22f0145 0x8bc0474179845e) (w 0x197e117865e811f 0x1cd23dbc22f0f6d 0x8bc0014735845e 0x1ce611787388007)) (q (w 0x1d0a1d6c22f0759 0x8bc39d4743845e 0x1d0611787408e77 0x29a3d1c22f0f45) (w 0x8bc3d240a7845e 0x1e7e117879e8f4b 0x1d2a39fc22f0e7d 0x8bc14d474b845e)))) (q (q (q (w 0x1f9e11787e68537 0x29da37cc22f0df1 0x8bc0944a77845e 0x30161178c048253) (w 0x922082c22f0209 0x8bc64f4249845e 0x344e1178d12993f 0x35e269fc22f1a7d)) (q (w 0x4444b5422f845e 0x1e4c1394d79820e 0x1e8440247938e82 0x1e8a119c2331b83) (w 0x91c4914dc38e82 0xcc43444dc5930a 0xb1415c86889b8f 0x1bc39a87529b93))) (q (q (w 0x373609c89f89b97 0x5400580111071 0x362c57c48399332 0x362e13786610776) (w 0x12dc6e7c6410d1d 0x7140e981c69ba3 0x1c2c372857483a7 0x91c19f4dd38e0e)) (q (w 0x22fa6ebc3211bab 0x376e07e8dd981ea 0xb2616582c9038d 0x1e6e3cd88030a99) (w 0x1f7a401c13313f1 0x2c9a6eec5870b02 0x279c54a854b0202 0xff408a84ec964f))))) (q (q (q (q (w 0x13b4016842e9bbf 0x1acc1bf4de187fa 0x4e41a84de38d56 0x4cc27d4de58642) (w 0x1843054de78b3a 0x18b43158de98c1a 0x1f7c3e8840e9bd7 0x37be2108d509bdb)) (q (w 0x2d9a6f8c26d15f1 0x1b6c4fa4b6784da 0x27342cb865e93eb 0xd6c6954df38e2e) (w 0xa8c35d8b3d0be2 0x5926fac62d0c52 0x37d44de4df783ee 0x37e63b781629beb))) (q (q (w 0x29da4d2cdf51349 0x18644d24df58c72 0xd8c4de49a5925a 0xa2c30649a5934a) (w 0x1b34316862b18f2 0x175a6fdc9a5135e 0x1cbc6fd4dfd845a 0x18b431582eb1332)) (q (w 0x26664de89a5135e 0x13fa4d2c1391b21 0x1d0c6dc4dfb8272 0x17c469585ee9b73) (w 0x18b431482a31bff 0x18346f5827a8547 0x38063ed87e09bd7 0xf9a701c13b09f5)))) (q (q (q (w 0x29da702c03b01b6 0xcc0e04e0785be 0x2ebc64f4e098386 0x3836136834e9c17) (w 0x762707c1470a0d 0x1aec15141d980c2 0x26bc3668dea8547 0xa9c1b1892d0c36)) (q (w 0x266434389b90c5a 0x2ce2153c6290c56 0xd6c1b1892d0546 0xa8e153872d1372) (w 0x29da153c1bb0195 0x2152314c6350c66 0x18b64ff862b9406 0xcea319cae11749))) (q (q (w 0x2b8c4fa4635848e 0x24b6124879e90ab 0x37ea4ccc03904bd 0xc8c19d49af8b12) (w 0x280e2b18b929373 0x2a0a416c73f1059 0x9240b04a838d86 0x11d466984f895c3)) (q (w 0x1e7c135873a9673 0x171c299895e9bd7 0x4dc3a14dfb8b86 0xe143784e11825a) (w 0x125453b46df8dbe 0x385636d8ba49c27 0x174a5bdc54516f5 0x1d2c3c84e178972)))))) (q (q (q (q (q (w 0xa8c4de427384e6 0x1e462618da88547 0x26f639485691a3d 0x71a42cc11b10b1) (w 0x150461a4d1f806e 0x386609f873a986b 0xe443e283bb0e7d 0x386e02d81e48f8b)) (q (w 0x58a70ec1030e75 0x1d0a70fc069026e 0x20142a74e21827e 0x1a40b1454f8f42) (w 0x15a46ce8a228f43 0x1c52402c2270e52 0x89c46f4e238db2 0x845794e25841a))) (q (q (w 0x389e27e816308f6 0x389a714c18103c5 0x138c22c89d10a26 0x1f1a289c4c309c2) (w 0x201214dc3910536 0x2c04f47c78752 0x193437284a10972 0x1c242e981c70596)) (q (w 0x15a44de83a90d82 0x201615182270e52 0x16d2713c4b70859 0x1f5c2ee4ab39566) (w 0x29ca3ebc40f108a 0xdbc4224e2b8e4e 0x189c312884486df 0x30b61db8c2c9c5b)))) (q (q (q (w 0x91c19082410bf1 0x38c605580629c5f 0x38ce371836d0e31 0x1f7a71ac22114d9) (w 0x17ca71bc5470a6e 0xe144dc4e398c82 0x138c22c87ce9373 0xb740544e3b89c2)) (q (w 0x38f621c87ce85bb 0xb0a71ac5691c69 0xe1c1a142c3806a 0x1c4454c4e3f8482) (w 0x2a661a9835104da 0x97a720c6ab0bdd 0x9b42074e438c9e 0xaae15182aa9c8b))) (q (q (w 0x28a2558c2a31561 0xa8c5774a298546 0x1fbe15187ee95df 0x2baa1cec2a30739) (w 0xa8c1c94aeb8546 0x219e15188668727 0x2f82590c2a31641 0xa8c1cd4be18546)) (q (w 0x2e151800a8737 0x24da307c2a30c1d 0xa8c4a949378546 0x46151801092a7) (w 0x23200ac2a30029 0xa8c2f4408d8546 0x30361518c0c8bd3 0x3122629c2a318a5))))) (q (q (q (q (w 0xa8c1af4c498546 0x1c6e151871a86bf 0x31826a0c2a31a81 0xa8c5034c618546) (w 0xdbe193836e8547 0x344a503c2b70c7d 0x1cfc60e4e47856e 0x205600a8814983b)) (q (w 0x12b42508d410016 0x54008881c9c93 0x8344654e4b8016 0x85c10688709c9b) (w 0x393e10688c490e3 0x3894461821b1161 0x2c00a87e89187 0x3946349833a9c4b))) (q (q (w 0x205600580111029 0x2cb44468101112d 0x24fc07e88a29ca7 0x395e03381649cab) (w 0x16fa72cc1810555 0x1a845e44e5b893a 0x397e24e82049cbb 0x146a730c4630861)) (q (w 0x44712451b8dba 0x384423a843e8dbb 0x3ec2e38bf11b7e 0x5661ef858902b2) (w 0x2f4a23ac05703cd 0x1d0a683c3171a0e 0x1c5a712c0ef01f6 0xad419d4e638cba)))) (q (q (q (w 0x399e25183309ccb 0x1f1a734c2b1049d 0x314c1ec47c7900a 0x152c1c58b2e900b) (w 0x3dc4564b2f97c6 0x1f7401f4e6b919a 0x27440ac84f89cdb 0x5662618b051026)) (q (w 0x39be45880f7111d 0x153a738c2b71839 0x34344a0454f88b2 0x25aa5d2cba50e2a) (w 0x213a686c141028a 0x2da44f94e738aae 0x213a5b4c4c309c6 0x80c4444e758b52))) (q (q (w 0x39e606688889cef 0x29143b68b050a25 0x304273dc7bb0f82 0x5044704c1180e6) (w 0xba42da4e7d9002 0x37e66fc87fe9cff 0x10c2740c06502c5 0xc3c6084e83880e)) (q (w 0x125420587ae9823 0x14f45c14e858b0e 0x3a260fc8cb49d0f 0x37d2745c17f03d1) (w 0x159c00a4df58c6e 0x162c7444e8d8aae 0x386e02f8e1a9d13 0x26ca747c2db0e2d))))))) (q (q (q (q (q (q (w 0x159c7394e918b6a 0x190c1fb85f29ce7 0x3a5628e85749d27 0x73274bc1fd1705) (w 0x1246f641cd82e6 0x58c4e884fd0b32 0x12626187670fee 0x108a74cc76d1d01)) (q (w 0x3a6e219843708fe 0x379274ec6570b69 0x17ca74fc1391cf6 0x213a750c25907fe) (w 0x39b47504ea3895a 0x144a736c25907fe 0x1ed44ed876d1546 0x3a8638785138f5a))) (q (q (w 0x3a82752c6b115d5 0x1a942fa4ea18272 0x2c044e84ea78d32 0x2b1e29e8589158e) (w 0x29da580ccfb10d1 0x18fa67dc5470a6e 0x19dc5a5482d905a 0x14f426186db1b06)) (q (w 0x2914507880d0b7e 0x14f426184e10fd6 0x12742e44ea98b12 0x7fc5854eab8406) (w 0x16fa585cb0f0a7e 0x175a523c4e1148e 0x7dc4444ead8966 0x3ac6257868e9d5f)))) (q (q (q (w 0x2e0c3f981cb1a85 0x3f426184e11456 0x159c45441cb8266 0x3ace0c181be9a87) (w 0x28aa750c0fd1d41 0x3ade09c8eb58b12 0x274275cc54b1119 0x102474e4ebb8afe)) (q (w 0x38ec01384e29d3b 0x3af654a8a45067e 0x274275fc0b10199 0x9346e1485390a6) (w 0x1ca42c4899c9d83 0x38cc15887c49d87 0x21b475089ff14de 0x27443ff8b050e9e))) (q (q (w 0x130c58589690dda 0x329c2aa884e8f8b 0x2df2719cbbb0ba2 0x2672762c271081a) (w 0x168c4274ec79776 0x8547194ec9994e 0x3b22719c99d115a 0x22b410a8e331d8e)) (q (w 0xc0c49b4e33933a 0x16542cd854e9d8f 0x16563e683f28a9f 0x19341fb8e410e09) (w 0x1a7c296459b8d82 0x1b941d481830e12 0x39061c3870e8f9b 0x116423d8a951a26))))) (q (q (q (q (w 0x2de44f18b830ece 0x23340fe8cef16d2 0x128442785110f9a 0x385c2e98889095a) (w 0x4e407e89690986 0x1f364ce821b0afe 0x1c3c18a83b3162d 0x1f0c3a788891bca)) (q (w 0x138446687f303fa 0x1f3429785691706 0x267407e84c30436 0x3abc5b447cd8272) (w 0x654113854f1c2e 0x14bc2bf899d12d2 0x2a5472087a28a9f 0x1d9c45a83b50772))) (q (q (w 0x7c46a6854913c6 0x239c0e5854f119a 0x3f44b486ed0f9a 0xac414d41cb8272) (w 0x2e0a2a4c36d0537 0xf8a2a7c53f03fe 0x1d940b047cd8e86 0x8dc48c8910916b)) (q (w 0x16242618b0a9233 0x1c2432f8e22962f 0x1c3c53783810562 0x1ffc582874f10da) (w 0xedc29785310a76 0x16244298a2b09f6 0x197e19080fd0986 0x1ffc384874f0e79)))) (q (q (q (w 0x130c51584fb0a5e 0xb4c175473d81fa 0x2da61228e2e85a7 0x2da25bcc13f1d89) (w 0x1fcc3f587c306de 0xcf414d833e86df 0x91c52b84e08537 0x9143e6836e96d3)) (q (w 0x1fcc3a7833d067e 0x28a40f3436f8642 0x99c2048b7c8f9b 0x6f2677c60d0c16) (w 0x295c5874d4d806a 0x80c5a14a578202 0x4cc0fc89f89687 0x1b9c5f989369c2f))) (q (q (w 0xf644a983070622 0xea44a983d897e7 0xecc4638885120e 0x7bc101865f0dce) (w 0x39439e88f30a9e 0x162426181391b9a 0x80c52d465f81fa 0x80c59589c714b7)) (q (w 0x388e51483d89657 0x2a8c02483ef09c5 0x12653787b5152a 0x39ec54a824714dd) (w 0x3f409c8de50f76 0x130c12380489c5f 0x58a024c13901fa 0x1ffc537876f0502)))))) (q (q (q (q (q (w 0xc844e885131646 0x390607e84c30272 0x1d926fccdf913a1 0xa043d281631532) (w 0xeec1a98a6f0482 0x38bc73d8513076e 0x3f426181390642 0x155436e45139c82)) (q (w 0x4cc2ce8df89533 0x17c41d38d2a9c5f 0x1904720cbcf167a 0x16740f889f89d5f) (w 0xef44294ec58266 0x162c70b4ec98b3a 0x1d3c71f87b69c2f 0x30123dbc1370fe6))) (q (q (w 0x304c5f88069092a 0x130c0b28cb50b8e 0x202c3ff876f01f6 0x38fe2c489d113b6) (w 0x1eec0b18c3b14dd 0x38b43f087650f5a 0x189c1b1892b0642 0x16d2312c0fd0c4a)) (q (w 0x1b5a313c4130cce 0x38b635c8c3b8e46 0x291453785eb09c5 0x27443ff87f70e9e) (w 0x17ae07e84c30272 0x1262f585930091 0x1b34765c3651149 0x3b061258ec09d9b)))) (q (q (q (w 0x38b476686191499 0x186c75788aa9d9f 0xd8c1b28a4d1146 0x1a9435186b906b6) (w 0x3b3c7168ecd0e46 0x250402489289d5f 0x394366835b06c6 0x234a024ceaf1c5a)) (q (w 0x24946718ecd8436 0x17ac32f857f0b3a 0xd6c1b1891b125e 0x185c39186cd0d72) (w 0x3abc71680490c32 0x250428989288093 0x394366835b06c6 0x251c5108e408cbf))) (q (q (w 0x1bb430d8513127e 0x39435286a30d72 0xd8c1ad865f0e46 0x17f45628d8c8a27) (w 0x37941a987110bfe 0x3f4190873d1cf6 0xd8c289891b0272 0x1a8c35c84c306b6)) (q (w 0x12432f872301ca 0x97a024ce2d1d5e 0x4e431245138582 0x229c261835b1286) (w 0x1a32024c04906ca 0x2ecc62985ff8cce 0x245437286e7109e 0x34ec1d9867e8c4b))))) (q (q (q (q (w 0x213c2c4855d10a6 0xea42618cef0cce 0x199c342465f91ee 0x1574380884f1766) (w 0x1c065e48c528cff 0x1924514871187b2 0x4f4473867f1a76 0xea410f88f70cbe)) (q (w 0x24542618a57119a 0x1a6c1ac89490642 0x31ea32fc6a10d3a 0x2124671884f090e) (w 0x8ac53685650aaa 0x197e34e865f133a 0x120c00280771d05 0x213c209860b18f6))) (q (q (w 0x396a33fc55d0ae2 0x1e144ed82051016 0x36e439c8b191492 0x1cf62c480e50986) (w 0x1e1608188b3175d 0x22ce078826b0e79 0x1cf609f813b0e79 0x130c59188b31455)) (q (w 0x11cc39ec73d0642 0x15742b88785109e 0xc8452b88cd0a5e 0x1e1602484c3048e) (w 0x34fc07289170e79 0xaaa39ec0e50206 0x110c0c880b38166 0x213c2d7809d0136)))) (q (q (q (w 0x71c0c0817f0306 0x34a204dc9150382 0x17c41fb8d2b0c4a 0x177c36086410bde) (w 0x12c09d836e8323 0x2c3c29f8a051456 0x1bf40e348b38202 0x245e2fa85ef006a)) (q (w 0x1b04686816b07fe 0x1cf4239809a82d7 0x26e45684f701d2 0x3b22459c4c31165) (w 0x1c043464a05827a 0x19245d986671452 0x26cc48a87851382 0xea42c48a0511ce))) (q (q (w 0x23342b8855d109e 0x130c123832114ae 0x9ac59147018092 0xc845024785827e) (w 0x29261fb8dd29443 0x1b041ff8111122d 0x1aa4359867e922f 0x136c38387090e02)) (q (w 0x233447b86250752 0x6444d4824714ae 0xc84526833306c2 0x1244d984c3115a) (w 0x19fc34c865e8cff 0x26cc0c889a9048e 0x12445683610666 0x12542df4191949a)))))))))) (q (q (q (q (q (w 0x28ac4ed873d1016 0xc843c28a2113a2 0x1cf232fc4c30b12 0x3af426e81031c7a) (w 0xc843c28a21148a 0x22cc32f813b0986 0x37b232fc0e50b12 0x126459c86790dc2)) (q (w 0x20344348ad90b7e 0x1e14072865f0fee 0x187426185890642 0xaac209866c8cbf) (w 0x1a8c37286e7109e 0x166c38587090c9e 0x23341d4865f0a5e 0x187436085df1166))) (q (q (w 0x3940c889c117de 0x29342c489b3122a 0x16e404d41918092 0x130c2c483210f0a) (w 0x26e4668a2111ce 0x2c8c3ff82830319 0x63619084c313a2 0x19b62f78e430be9)) (q (w 0x4ec1b784e307da 0x5ac48b809b031a 0x177c459852f119a 0x2fbc30e865f0d82) (w 0x1c9c1e383cd1382 0x1e1447382130322 0xd8452683211442 0x26cc45680e50986)))) (q (q (q (w 0x26e2c480490666 0x239a0b5c6c10cd9 0x26743948e331442 0x25aa04dc0490136) (w 0x9742fa418d80ee 0x174308419187fe 0x26c1ac894886c3 0x24da04dc049115a)) (q (w 0xa3c1818d6d0c0e 0xa8a147c6c107b2 0x1b9462983f70ff6 0x243435585f10bde) (w 0xa8e32086c1179e 0x14bc37e8a4515fd 0x20342df43038fee 0x1244dd809a86df))) (q (q (w 0x270415189a88137 0x181e48a861b0c32 0x197e024809b149a 0x2704336c61b1499) (w 0x26c024865f0e4e 0x4f471988e68cbf 0x27745518353161e 0xc8419e87ad0f6a)) (q (w 0x293408084c304da 0xea446683810136 0x12432f83a31292 0x16fc0418cc68137) (w 0x2914100880d1112 0x14fc58788e71912 0xf3c1e8899d1a1e 0x40404d87291d86))))) (q (q (w 0x2454466894917c2 0xea402484c3115a 0xda2041c65f0746 0xf3e13f809b8666) (w 0xf46024808302ae 0x72e4dd85890395 0x1fdc1d98a45051d 0x274442989a903de)) (q (w 0xc840e585eb1b9a 0x3f448a84c30272 0xf4449880830092 0x119a147c0491366) (w 0x189442787070826 0xf4654288f71766 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(20,8412530502476195242009),(24,13960265861),(36,139104931733589),(65,139094060081176),(70,9335137972172195356817),(71,38365811920806453636391324482660539411576364630033),(76,127008492937429),(77,136350717378613),(81,389300641935207681905832873525591345864708),(83,3189150858733424164177580376726053472253952017),(89,6862963503626974257287),(92,549707643026093256057979797638),(95,170982447521823),(100,62870636581021727692275848),(107,12544200348019135275027),(114,67),(130,207993875794555023565875363844),(139,959382182505652377),(146,524934939445859105937755799684),(148,983009019136208714960300400665),(151,4612122919274463854624),(168,117658348617879),(170,954848893111279751),(172,1062184593820167800035664404501),(175,15975024496765919461384),(181,76473007717332334281031812),(187,14020088513050473963580),(188,2150128559605231334346751075393563),(198,1116976830026424452),(199,1098995421161300116),(200,1099004218327867525),(209,837758051981418645),(211,127008022667411),(215,547232368000732618430704918670),(216,127008962699430),(229,5192923331154342274443317006999577),(230,86443915016481287933517846),(233,67405731857672160349945996),(234,62870636590030026458628232),(236,1108003719927357575),(264,716156463458975889),(279,3456759802112935745219127364654724322785640452),(280,1153045214430617760),(281,20605184100368234344513846969725632540),(282,945892588104166460805685567520),(284,126455515504774),(285,102266662445202),(289,136354877710377),(292,1787965337627713540),(295,10773348923201055662084),(296,10773348927599370608644),(303,810742502202318980),(304,1026915284316102788),(305,1026919682362613892),(306,1026919682631049348),(313,262474118076930293647676858374),(317,95668787273862),(318,131957436039342),(325,11879637126),(327,77380587354570375092150325),(333,6247289199093131545702422945169428),(337,9445872508951535780002),(339,547232368480420023590592848014),(341,102266259734690),(353,98967322140813),(356,8744747577974843482260),(360,210027525054511),(361,115461603292201560465743966),(362,127008492937426),(364,170427658133519),(366,9961593115210722435078),(369,128452426897000134244352014),(373,1121527164602957921),(376,557139212270719285252192338054),(381,115461861591644696692605022),(385,6957502871706276774057045215846482),(390,77379628132933025953734813),(408,131407076245678),(410,37782695435645196773670965),(412,1866130252360779871084523250941964),(419,12483715221),(430,15680241429891399680048),(431,1121523315976626344),(432,9076838540037124710535),(435,4058720597062372016160),(439,1873550777609060432),(440,1270082716897075218),(445,1108003719927685270),(446,623995532539951397781544075412),(455,563003282285649945),(457,103915996954786),(461,1139514621721690274),(462,1139514621251829917),(463,1400652473018236948),(470,262468981064678267941168398340),(487,136349642825769),(488,348491185593049453842065766102218585841821),(493,1108007568553951367),(497,224307217989731),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,124804368744580),(505,1459221259950268420),(515,1026937276964839556),(519,1468229558850871302),(527,999917328669024391),(529,1035945575865442438),(543,15053020595190753755202),(545,923326993851793540),(547,932334193106534532),(549,986377388634980484),(550,119860593524899),(563,1067478470241157318),(570,67102393472023290715431047),(591,208915598762076),(596,9445746397715132317841),(597,72845418376549429549342860),(602,72845344589573134576918664),(614,2150158273189152981948456065581074),(623,12544200349122673803284),(630,120960574849172),(634,1130537661654278292),(643,122060220711062),(646,123709488226454),(649,851279296895164548),(652,1878030185027371028),(653,126035128804232467466305562),(655,74357940935342691024781490),(660,1098998719897100436),(661,140754468937943),(676,37480611401557445557133340),(679,29319587441458402151284756),(699,1135030266232471708),(702,515044718053547161499015979150),(706,12986944727088862855199),(711,12986944721041146249247),(714,1787984032748314628),(717,1153060608197492941),(728,123160269340830),(730,130857387475110),(738,29319919527915765226536982),(750,222108194734179),(752,15436906723),(756,42540427923887284501313768215067197602),(757,3726665689088762748953),(761,129757741613220),(764,421967749281312230811522458248172875595780),(767,9445818460257040064688),(770,170434436251698),(771,9445872512797074317353),(772,1261030437799796743),(775,633901771682783314656948887697),(777,136348636086288),(787,132506654990502),(788,2292182188181463838263381710028846),(789,14131746243216962732054),(790,1724930340168384534),(793,36876406926329292692013126),(794,11363649245956354228265),(799,13429734148748914294828),(808,1080994217999302828),(809,1135039063399170220),(810,1135037413527748780),(818,13503521126143398363182),(822,7584145432),(823,131957436235982),(824,140754200223957),(825,1121531005711491109),(843,125908377288852),(878,981897982156013608),(879,1711436585125765173),(880,210014103625815),(885,623996137740767002339090776239),(890,1711436585126035516),(892,940872212773663045762414903324),(901,1153060608667254972),(903,1387155418501259289),(904,42540367064262750699290301648612876445),(909,1121523316177952936),(922,1751936540138848260),(923,76168156365348616037376025),(924,1769950938648330244),(925,1787965337157812228),(927,1751958533056086060),(928,1823994134176776196),(929,1842008532686258180),(930,1724931989905834064),(931,15385147558008749203476),(932,170427859386390),(933,1769972931565568044),(934,3579060201952221798408),(935,3547445),(936,227052506890262),(940,81304430810679363213336642),(943,3481873),(944,3547409),(945,10330559509787811454981),(948,3449113),(950,3514649),(951,3547417),(954,3350811),(957,3514653),(958,3547421),(959,14094852763866106617878),(960,3514655),(961,136905708437745),(962,3468379744108309454855),(964,3318049),(966,3252517),(968,15385147574503235821645),(969,252559716987521837668862312452),(971,3481897),(972,3547433),(973,2150173130585465956269840052797468),(974,14499618272979467206722),(975,1783483730447679532),(976,10330361342607443001351),(977,1819512527466643500),(978,1842030525603495980),(979,14942340130748496445506),(983,29319919505397767626555414),(984,1153024870445277344),(987,3802421350529738965303974243037624140682158100),(988,15790975927630359339028),(990,3449143),(993,3547447),(994,344406963542042092731848767133721846554646),(995,1139534415682314388),(997,80273342496875),(998,67101729398244386517762198),(999,30225949706249592599789572),(1000,3252551),(1001,3318085),(1002,3252585),(1003,8376937254509023636203131195768838),(1005,218259904036963),(1006,138554573168781),(1007,14610298737421724516418),(1008,1878068121400131634),(1009,1135039063399170237),(1010,1153054009650970799),(1011,6896281739058667973788143892611076),(1012,756685010740740136),(1014,1878051627853299732),(1015,77380550699847784177467564),(1016,67102393593621030745907350),(1018,616568192026378310131313221654),(1020,1108007568553975958),(1022,14020088513050473570349),(1024,1026900988382969956),(1025,28412966877236173660692500),(1026,77380144641767090962055328),(1028,954843394345042004),(1031,127008023117960),(1033,3514721),(1034,1135026966690889852),(1036,1080944183911415920),(1037,963850593599782998),(1038,1035908187637710950),(1039,3416421),(1040,3449189),(1041,1121518367436087446),(1042,1099008066954502340),(1043,125908377272518),(1044,684627416702812184),(1046,277331515939669825596911108140),(1050,131957302001805),(1051,2271904730338006202848682145497134),(1052,1008926177124515936),(1055,1085493418707820751),(1056,810728206269186100),(1058,1860053722890649650),(1059,657604719426961424),(1060,1085494518890045575),(1061,125908377272456),(1062,1085493419378909320),(1063,136354073264332),(1064,1085493419378417797),(1066,1400688211173105726),(1068,1031445275242373253),(1069,68725315641375),(1074,194071990485086),(1075,103915527094429),(1080,88521356574736),(1082,633901773896676373164203933900),(1085,127007553347720),(1086,77380587588826834210037908),(1096,1585381974309847072),(1100,1004416529646256264),(1101,68725181423645),(1108,981897982155882520),(1114,1855500640340590612),(1117,7933032305682778628231),(1118,3210012724991264808980),(1121,88517128732700),(1128,711649014467035166),(1131,12986944727638752878617),(1132,3121461),(1141,4612122914324513988628),(1143,9445818463007295275182),(1145,423386199433396246),(1146,1585388571379613728),(1147,139104395829405),(1149,169877902245910),(1151,3579051200253008257049),(1152,125359158239381),(1154,1121517267924459668),(1156,125908847075538),(1157,27808430103891370167156756),(1158,9445872508951535780027),(1159,1116972981131706408),(1161,1108003719121903763),(1164,9335151505515360837744),(1167,127008023093384),(1174,262463237744553761984097738756),(1178,125908847091925),(1179,633901773675207329297907171490),(1186,8302039248048467902494),(1190,1108007568822427798),(1191,4612100396326377136148),(1192,1099008066820137156),(1193,102266460979345),(1194,8449559153044570308740),(1195,1396149972902338585),(1197,210013231210558),(1199,123314603042287727034376258),(1200,132506252247176),(1201,2821376423085703471032160860644998836533756049),(1203,1130538760830238870),(1205,136349240836228),(1207,10330320812410021150725),(1213,981901280825409620),(1221,981902380337037398),(1228,810742502202318997),(1234,1860038328989302809),(1239,1540284404713701401),(1244,1387177408666705956),(1246,139104060448925),(1251,2892057),(1252,1265564827914043424),(1253,309514329740841444447195701270),(1254,210015110283326),(1255,210015110283295),(1256,1540282755446382614),(1257,210013029818430),(1258,1265563178176659478),(1259,28412966809682178847457288),(1260,3579082729299630407712),(1261,3383639),(1262,3383607),(1263,4612122919274463871008),(1264,2287634973514098982932),(1265,3136225744846726570006),(1266,210015110307871),(1267,3416445),(1268,1589839396126556220),(1269,37783433354953239219109968),(1270,37783433354953239219109920),(1271,37783433323428041827393568),(1272,131401304367238),(1273,1261055726567235604),(1274,1720443784716410942),(1275,544759509646406076895413289100),(1276,28412966877236173258014740),(1277,1265563178176757782),(1278,1720545488266575894),(1279,188572552904726),(1280,9445746393866908729503),(1281,68010010412655666762342557),(1282,47834460471327),(1283,13429734148748914294845),(1284,170428463489046),(1285,1396163717401845791),(1286,1531274456680013844),(1287,3383679),(1288,4612122919272450531357),(1289,73751411787513494880026761),(1290,56826191963905616159858828),(1291,1878139039900123186),(1292,5839167519),(1293,1098995421160833157),(1294,117112082702469),(1295,11363464594523139842073),(1296,47834460495903),(1297,5192923328738667914020240177209492),(1298,141303955292256),(1299,9445872512251077689564),(1300,105014904504479),(1301,3468402264857574031380),(1302,136350247157790),(1303,2531613),(1304,3449175),(1305,1253416),(1306,1153054010859307228),(1307,963862685744357416),(1308,36876406926330942429200416),(1309,140754468937974),(1310,140754200477909),(1311,3449141),(1312,15348127970173423058976),(1313,2548021),(1314,3416405),(1315,29319919527918515348176916),(1316,42540427918933106049779630492586836124),(1317,127008023134358),(1318,327704),(1319,210015110414430),(1320,1927609368179343420),(1321,3449173),(1322,1866192158128120523177374324523020),(1324,1121518367436087431),(1325,10330613552982870097937),(1326,16980582631),(1327,1720545488266321945),(1328,1099002018432434381),(1329,210015110414398),(1330,122060220391559),(1331,132506252263560),(1332,57429843203460139597349006),(1333,120960574922900),(1334,1153054010859290784),(1335,1387155418031357977),(1336,136905640345652),(1337,9445872508951536042172),(1338,16980549716),(1339,262470492037476332793191841836),(1340,16980549684),(1341,968383332164452484),(1342,1535760461839351828),(1343,1153060609606779061),(1344,1108020212937572502),(1345,1139531666433941652),(1346,1153060607526084765),(1347,1139531116677685405),(1348,1585320400987488288),(1349,37782510954696409239257119),(1350,1720437186975481918),(1351,1139527817807241364),(1352,4612122896731656658969),(1353,13758939272),(1354,3416373),(1355,1153060607593439420),(1356,76472860120867245636517928),(1357,2793781),(1358,25692699239112873404039188),(1359,1108003719927292039),(1360,117111746961555),(1361,3514709),(1362,7932901679850289528979),(1363,210013029646387),(1364,1139534415481462938),(1365,968373436358566035),(1366,9445872513899069612189),(1367,9445818464105330745541),(1368,9445746390018014355616),(1369,14094352912690812010558),(1370,1153054011731746985),(1371,14094852755069543628822),(1372,37783433305389451108917273),(1373,563003283292266521),(1374,1391681012522254396),(1375,1711436584387518493),(1376,62870636653085369849487502),(1377,117111746961556),(1378,1878068121400131637),(1379,4612122915425703395350),(1380,106389051217826614903808017),(1381,1008928926440472731),(1382,554661822473859659052858130574),(1383,9445872510601273245907),(1384,125909249728676),(1385,1139528917520195737),(1386,74357940935341590908985522),(1387,4612122896731656716317),(1388,1540284404713799750),(1389,113260906021007),(1390,1387154318989631508),(1391,68725315903519),(1392,119996218070688392208875524),(1393,3137847),(1394,549490835746865190),(1395,37783433377471237355864141),(1396,1261083214357930006),(1397,76171329727819428086251716),(1398,37783433305410893599178784),(1399,76171182104325592368906373),(1400,169328817643556),(1401,262473514794756239832709087236),(1402,1116972981668618372),(1403,9335151505515361181892),(1404,170428463489062),(1405,4501442454832206561312),(1406,1099008066820259909),(1408,1724929240522702916),(1409,563003283091013663),(1410,3514711),(1411,2810167),(1412,1026904285507821592),(1413,29319919496391666742566937),(1414,1711436585461653596),(1415,12544222866021097578525),(1416,725165861870223384),(1417,140754200461543),(1418,140754200477925),(1419,3579060210200035434521),(1421,37783433305411993916112928),(1422,1153054011731607725),(1423,1544788004811014176),(1424,77380550699847784177729740),(1425,3468379744108309430294),(1426,3468379737511440990233),(1427,15385147554160458506269),(1428,1400667318371532822),(1429,34155733495824480477544465),(1430,810733700538114069),(1431,37783433354946641343717405),(1432,37783433354950489835864084),(1433,4949474988139360190908788021829652),(1434,114860497212360430753120276),(1435,11400650838089163833364),(1437,136351925542928),(1438,1121526064957112516),(1439,1130538762374013126),(1440,14020088513049064480837),(1441,10330613552982870114321),(1442,117658348167263),(1443,562996686222671901),(1444,14942340134597927993410),(1445,37783433354950489835978772),(1446,1711436585126035539),(1447,15200680126069894455316),(1448,1711436584052219964),(1449,15385147560759206117436),(1450,75566055071195379098968221),(1451,2531609),(1452,11363577184513824161817),(1453,382835107532365849),(1454,436895896656142361),(1455,66497856775238581375606917),(1456,36875853429412795251048468),(1457,1139536614974202029),(1458,841872979638681768751480324116),(1459,11437445230549153341465),(1460,250091696365813768841123405844),(1461,67102393472023290916814995),(1462,170426852696089),(1463,131957435981998),(1464,66499000599473590939918484),(1465,2810165),(1466,1540284404713824326),(1467,140754200355045),(1468,463918595878305799),(1469,12987070831177568067609),(1470,3210102802481169088534),(1471,125908376821907),(1472,8191075032088595030158),(1473,27808430166941764950343700),(1474,1031448573777313925),(1475,1540278906014556182),(1476,1855536378965319712),(1477,1026937270857007145),(1478,66497856775239681491239059),(1479,14020088513050473963612),(1480,1400637077976170516),(1481,8302025743298779676831),(1482,9003042556543501901988),(1483,1099004218328064164),(1484,114362363977861),(1485,6936768500367971418221),(1486,1008928926910234782),(1487,37783433282889047305846804),(1488,12544348967910376710169),(1489,62870636662092569238446216),(1490,7748497031952146771630088902131764),(1491,12544348966810663755801),(1492,1121523316177813670),(1493,9076811512392852299974),(1494,1108009218089869510),(1495,11363649242107861958661),(1496,1116981224717148247),(1497,136355616866513),(1498,66497856833789775383339156),(1499,14610298741271156064322),(1500,1153045214430601376),(1501,1153060607928934560),(1502,9445818456958974943392),(1503,9445746390018416705693),(1504,9445746396066401747101),(1505,436899197338763296),(1506,1085491218409136281),(1507,1108012517093335079),(1508,75564874335441879278280861),(1509,62871448287302216013889668),(1510,66497856896837421320347796),(1511,9445872513900143747260),(1512,1108012517093875847),(1513,1153054011731746992),(1514,1013430327111630998),(1515,7674638256169192398983),(1516,127007552766087),(1517,66497856797758229383905413),(1518,1139534415078768836),(1519,1099010815599329485),(1520,139100905914530),(1521,12544348966810663952413),(1522,136354877808681),(1523,1108016365720871110),(1524,170428463259667),(1525,9261364533069014925476),(1526,604183654879774623629986390157),(1527,136354743590953),(1528,1585320401255964704),(1529,42540427918934314938552621390523269265),(1530,27808430076869772805611540),(1531,990910129817165981),(1532,1108018014988132518),(1533,210014103674911),(1534,936862535100989575),(1535,139102516822221),(1536,15827450544176243048456),(1537,1117015317564457119),(1538,168797668150216573936684183442075429158916),(1539,1396143375027191815),(1540,7674638256169058181253),(1541,7637744768020833730696),(1542,65893984233300869403254917),(1543,53199119357155448965939336),(1544,52292277418492987725455495),(1545,12987016787981436035104),(1546,3137817),(1547,194070111043606),(1548,12987070831176964505632),(1549,1711436585461653564),(1550,32038784983802034472189980),(1551,11474018942780788867080),(1552,968387732626989206),(1553,12987070831177568526368),(1554,1117010915759415428),(1555,1008928925903593630),(1556,9445872497403442266260),(1557,25636462686),(1558,25636356155),(1559,130857387704535),(1560,9003002018100078477460),(1561,14094897806459651350560),(1562,12987070831176427241489),(1563,1026940575633997924),(1564,127008023158934),(1565,139104933036276),(1566,1391629878721429524),(1567,8043618174189278814354),(1568,1720442134375030846),(1569,210014103388219),(1570,1396143374825938969),(1571,170427859329049),(1572,8043748802220791185540),(1573,2271899778577775274351287710793772),(1574,15053047628335000698926),(1575,940911810001611834206425399388),(1576,1589788262325731336),(1577,132503634845858),(1578,74961075454362628134158481),(1579,1265564827913945120),(1580,9445818437715709124753),(1581,74357461301979076122427542),(1582,237502699651134),(1583,1139547059999326365),(1584,626471413061253001856599474333),(1585,129660762420795607546511374),(1586,9150553446643297149060),(1587,4612172460519766851664),(1588,40546078726349731936860903593536077972),(1589,1135033558256885801),(1590,1080983771162443888),(1591,7859209291242790887558),(1592,118211795656837),(1593,1080990361923133481),(1594,66195625320336024197562508),(1595,1108003719927685279),(1596,140754200354951),(1597,9076838540037124849798),(1598,1589821251701473300),(1599,1026937277233332422),(1600,1035944469306441769),(1601,1035953272848547881),(1602,131956831199273),(1603,9002970490152766840979),(1604,29319919527918515347783700),(1605,936857587298787463),(1606,8523395679379461947524),(1607,4501501003276764282912),(1608,37783101291041914310328352),(1609,72845455265533977341075596),(1610,1035945568818085929),(1611,963857187447447575),(1612,131957436063918),(1613,75564874335441879278280851),(1614,33853944789819434383802372),(1615,421967749342159459622477478531062644752388),(1616,7674638256168252850309),(1617,12544240884268098854917),(1618,1153045214564835488),(1619,1153045213557817503),(1620,66800826099900788803485832),(1621,1035950524204638342),(1622,1121513419298078868),(1623,1139534415078654100),(1624,9445872513900143747292),(1625,9445818459157528420528),(1626,29319919527919614859411478),(1627,37782510954692559136620573),(1628,57430433512784046031290513),(1629,7342560826347343609896),(1630,7785255666367503343748),(1631,37178048044889095121666070),(1632,309514329740872988338164072470),(1633,76473782561666368001245357),(1634,9003096601389706944685),(1636,1099008066954502308),(1637,1121526065091354820),(1638,1108003720128938134),(1639,1121527164602982497),(1640,12544200348022960726041),(1641,1720437186371412047),(1642,127008023118020),(1643,1098999269787607236),(1644,85839452097665674579779604),(1645,1099004217925476562),(1646,1153054011597529264),(1647,29319919527921814218211350),(1648,4612122917624860639254),(1649,1153054010859307168),(1650,1540278906820018201),(1651,169328817643540),(1652,18135842874288826065534996),(1653,959381083127947397),(1654,120960574529669),(1655,609138438938087789090121859094),(1656,1013431976714305681),(1657,1098999269653364869),(1658,1121517267790217349),(1659,12618969113984703447062),(1660,1108016365720846543),(1661,2535563671855448907461402672087084),(1662,9445746397716005126301),(1663,131957436039345),(1664,10330415389651731947542),(1665,1878069770667573301),(1666,12544222866020157857817),(1667,633898146381262183640384176297),(1668,1535760461839237140),(1669,1013430876867518624),(1670,1116980129031184516),(1672,130857387729111),(1673,32039854985043497655459884),(1674,139102651064525),(1675,12987016787982039588881),(1676,1585320401323090000),(1677,1040449725517054102),(1678,1067452079008948356),(1679,66498188942734347585355909),(1680,4612172460519766794272),(1681,9445872513900345000093),(1682,9335178530960543547549),(1683,1860034480363323417),(1686,1013427027905642644),(1687,127008962683044),(1688,129757741752484),(1689,28412044382406501225152534),(1690,4612181467719021535264),(1691,66497856775238581711192197),(1692,139104933036257),(1693,1139543212715376797),(1694,140754200461527),(1695,15089819494550180372486),(1696,123709689569415),(1697,68010231796101449700802584),(1698,1860038328989499417),(1699,74357793383910848532627591),(1700,1387177408263856148),(1701,132505044287624),(1702,56825601668094157741260933),(1703,12986944728738600050713),(1704,74357129229057803179778183),(1705,1121530463808921815),(1706,127006747459719),(1707,1139534415682830489),(1708,1153045214564941983),(1709,67103020796430335752716423),(1710,123709487833223),(1711,1013431976714674336),(1712,8302025724603659403412),(1713,125908847075476),(1714,1153045214430625945),(1715,1098999269652856979),(1716,1396172512689463318),(1717,125908376780947),(1718,1099005318040944804),(1719,8302025739450421870751),(1720,8855432568010047725680),(1721,14020088513049064284205),(1722,130857387614374),(1723,1153045214564843673),(1724,1116979029519540358),(1725,1468229559052197894),(1726,14094852756718811070486),(1727,139104932995287),(1728,1932061834005872648),(1729,1720443784515035223),(1730,238047623168022),(1731,125908511531156),(1732,125908377297060),(1733,67077121941551),(1735,12544348973408069525524),(1736,1860038328989302806),(1737,9076798001593970114583),(1738,1540278906014343187),(1739,1720506457684451415),(1740,1031445275242807444),(1741,136905574195431),(1742,9445818456959444811936),(1743,9003042556543770403012),(1744,12617996332616565071891),(1745,132506252386461),(1746,3791296842547965798877896812522907600360095748),(1747,170430141087763),(1748,15385147574503101579341),(1749,136353803935839),(1750,1116978477884252253),(1751,711654512695975969),(1752,77380144799411770892746909),(1753,122060220211335),(1754,127008694296791),(1755,170430141087775),(1756,30830486412040401280090116),(1757,262472003526792244406432153644),(1758,1022438075987951764),(1759,1585320401457225760),(1760,12876304794493026664514),(1761,262463237744553761983627837444),(1762,8412679160296561352741),(1763,72846488530926476014780590),(1764,1085498366040055973),(1765,19948751844240868136501252),(1766,3468379745756368805908),(1767,9445872508951535943856),(1768,9445872508951536083120),(1770,11363649242107862130708),(1771,1387164214124421140),(1772,7822122094977765023765),(1773,954848886466486293),(1774,119687567288493311217205314),(1775,120960574496901),(1776,990909029970133125),(1777,1022421581635739802),(1778,1396163717401845785),(1779,1540278906819698713),(1780,1108016365720846471),(1781,2150098843603384418182525842767876),(1782,262474119257666047147430658054),(1783,74357461301979076927676551),(1784,1396172513494868009),(1785,63473172402018691619650015179443634207),(1786,2535581007852476998544656895000622),(1787,10330316306611169271816),(1788,28412966877232324765974536),(1789,8276094665860639745236720700375072),(1790,1153045214430625937),(1791,73753182891143742128226472),(1792,126045163959114853190877234),(1793,1540282755446358035),(1794,7342691439533838475398),(1795,2251609936497372893390938420232236),(1796,8117414157133615939717),(1797,231997674965759239698600960165566782870690562478080018),(1798,1396172513494843433),(1799,999917328065093785),(1800,15089828501747556081668),(1801,18777495616067495222851165422361100332),(1802,1720443784716410974),(1803,3579060210198559006740),(1804,14647106643978392584196),(1805,8191250673024489439367),(1806,119989023840511190087385094),(1807,10330568516986596392967),(1808,15089828501747421822980),(1809,77378189223836085262745759),(1810,15089819494548301324294),(1811,132506252263620),(1812,57430876234641815261855886),(1813,1139543212245614780),(1815,3210116291837896589320),(1816,59847953106111429574983815),(1818,9445872508951267090585),(1819,119688268305299409180672066),(1820,1139543212245418148),(1821,6896266878942124250284575321800708),(1823,1382800027552985452269648450711185615348744213),(1826,12027628455864977121286),(1827,269902968419197943425664540733),(1828,1135030815786934396),(1829,1035947774888738918),(1830,1080952431926181916),(1831,1026909236397637660),(1832,1387176309222187044),(1833,810733705034899477),(1834,8412526029114077519893),(1835,10330320810210796642311),(1836,6420241645857945133211),(1838,75566903486297736943493277),(1839,713087618361816311629506379800),(1840,1067465824917815432),(1841,1720442135448633391),(1842,11363685274753373192237),(1843,1085498917272559790),(1844,10773348932546904498180),(1845,1116978479696093205),(1846,76171182104294251924881541),(1847,5829873772402676318229),(1848,32947139568993738032529436),(1849,1117016417478754461),(1850,9150598493086273863839),(1851,1116971878934913049),(1852,74961075454363176883257360),(1853,6308091860250353609142682482032660),(1854,68914417101837637952241694),(1855,1040440377453437094),(1856,1261083213888143380),(1858,34155954870289456265691158),(1859,309514329408786528776199782420),(1860,29319845718422569682673686),(1861,67102393472023290916790414),(1862,1013431426018943123),(1863,1720442132025958439),(1864,1117023562760503398),(1865,132506520756388),(1866,8265145769249046364316),(1867,227806659927573427674333478929),(1868,1932119558366347284),(1869,1035945575193837702),(1870,127004733988935),(1871,2150183032292206961375767458684948),(1872,262473514684107295089681145881),(1873,1117016417277452494),(1874,76171329727819427079618756),(1875,135805055565988),(1876,4612194978517433884692),(1877,12987016787981905371153),(1878,9445818456959310471328),(1880,1153054011597365424),(1881,66499000473372251483439244),(1882,3579082729299831341076),(1883,3579082729299831365652),(1884,5756068766866458976280),(1885,1540353673946374166),(1887,62871780364728738858016904),(1888,2150185501824428796423941451300870),(1889,1157564209098907735),(1890,3210116291838165065748),(1891,633901773675207329297907130530),(1893,136904633532440),(1894,1013402285939949598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693846,get4 s2693846 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693846 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22244ce82031c7d 0x1bb45118bf30ad2 0x3a448a89691376 0x18964e081571cd6) (w 0x7bc1138e3f1339 0x55c73589691376 0x19e62c488f28cbf 0x18942b483b3133a)) (q (w 0xf444e0865f1446 0x1bb426d80e91cd6 0x3672312c13902ae 0x37e45c1857f0a5e) (w 0x234444806d03fa 0x153c473899d145a 0x136c1e888cd1d8a 0x189409c89150986))) (q (q (w 0xf4602480830bc6 0x7bc6e685891761 0x80c30788888c4b 0x1bb450c8e3f11ce) (w 0x4e448a89691376 0x27a33fc1571cd6 0x1b9c32681c712a6 0x267455689bd0ad2)) (q (w 0x3a448a83d90cfe 0x4e432f81571cd6 0x3463d465f8dda 0x1b9c2db81930826) (w 0x15a43e38d610d46 0x28a433c899d155a 0x39ac542865f0766 0x9fc0ab84f701d2)))) (q (q (q (w 0x245415189c10272 0x23320c9c5df16c6 0x239c0ff88890c1e 0x162470b8dcd1656) (w 0x104c2da460f922a 0x24dc42787b105d2 0x2a144de85690c9a 0x2c406342e9922a)) (q (w 0x15542b2884f0142 0x222418384b9126e 0x37346fc81fd00ca 0x15a64668139122a) (w 0x2bd232fc7b11cfd 0x7ac0f480c701c2 0x128432f831d0162 0x159442780a10826))) (q (q (w 0x213a18ec3d90aaa 0x166c2e986e50942 0x15a42bf831d14fe 0xba44668ec511ce) (w 0x9fc1ec860f133a 0x2d8c48a82a31382 0xba62ef81910326 0x1ac03487eb1c75)) (q (w 0x28147178d450652 0xecc51488e70b3a 0x2d8c0c9862505d2 0x130c4d485df0322) (w 0x12448a89690106 0xf445f789c08327 0x29e44d981930bc6 0x64e024828f1292))))) (q (q (q (q (w 0x25240c983571261 0xda20c9c049051e 0x55c1d1828f84fe 0xba604180490326) (w 0x25a40e585eb1d41 0xba4498831d9376 0x64c1c083a31292 0xa3a0c9c0490106)) (q (w 0x32a147c04902ae 0x124c0588c5517da 0x15742b885bf109e 0xba636289630a5e) (w 0x25c42784a518a9 0x7040e3818302fe 0xba42ef830307a3 0x9fc0ab80e91cd6))) (q (q (w 0x22244ed880b0d8a 0x13ec3ff876f1686 0x194438643038986 0x213c06286e5012a) (w 0x14bc25284b10156 0x42c5158c5512d6 0x202c36282e90232 0xba626184fb13b6)) (q (w 0x14bc37e8afd09bd 0xf441a48b6489bf 0x233417485df09be 0x37346fc81ff00ca) (w 0x29145a188890606 0x239c3ff87f70ede 0x1b1409c8a1909f6 0x130c1ea83d7051e)))) (q (q (q (w 0x1c9c76189b30106 0x64c0248729133a 0x17ac3e2428f84fe 0x26741ab89490272) (w 0xba649889bb0e52 0xc0e0248ec30106 0xe8c4668b171291 0x2674181828f0752)) (q (w 0x12404181930e52 0xa3e02486068327 0x17f43608a170e11 0x2c8c4d4852f0fee) (w 0xc842f58a2b13a2 0x12407e84c30272 0x12404181cb0106 0x72c1ab89488397))) (q (q (w 0x72e024828f1262 0x26a2147c61b1381 0x186c17443038c2e 0x1c9c4e08ec30106) (w 0x72e02481930396 0x130c2a787b7161d 0x26a46298dd085d3 0x245430d86191382)) (q (w 0x2f8416782e9133a 0x2cb44668949122a 0x25a41c083a30752 0x72c1cb80831376) (w 0xc720c9c0490326 0xe8c4a480830702 0x72c0c989310092 0x2c2c4ce41938092)))))) (q (q (q (q (q (w 0x25240c987291d86 0x72c1d483a3119a 0x12604180490986 0xf62041ca291009) (w 0x39a438741939d8e 0xba63c581cb94de 0xc76343866917c1 0x2bda1e8c90d18a5)) (q (w 0x128c2ff44df87ee 0x213c20985e88a9f 0x1a8c48a86e50df6 0xaaa2b4c70b0e12) (w 0xc2c5d1459b8c92 0x60c04e884e8617 0x63204ec1c1038e 0x199c67c418d80fe))) (q (q (w 0x17ae30c88a28bd3 0x186445245fd914a 0x264c30c89948bff 0x183e30c89408c0f) (w 0x1a3a312c2431351 0xb042f842b98572 0x1a8c3528bcf1bfe 0x197e38f86410d82)) (q (w 0xae66ff82b90be1 0x19e6372855d0e19 0x2a6233fc2671d39 0x18744c946c59776) (w 0x1bf630d89a08df7 0x186c4ca4701934e 0x1aac36c82d28e7b 0x1c06642870085a7)))) (q (q (q (w 0x249a3d8c61d1189 0x125c2e347b78c2e 0x19342b887048f8b 0x1fee30d88a48f8f) (w 0x214e6f88ae31519 0x31ea459c5df1bfd 0x2c1c27d490d8812 0x24de0348164922f)) (q (w 0x11c24b1c61b1281 0xfdc2b884b1012e 0x90419d44718c9a 0x285e0888b5e937b) (w 0x280a52bc7251c69 0x8f448c4a03841e 0x2a163958ce29233 0x1f1a0c8c6c90321))) (q (q (w 0xf841d647c78d82 0x1f3e1ee87ce875b 0x36e2546c6d118b5 0x2047364a9987be) (w 0xf761ee8af2955b 0x37d2579c3df1bd9 0x18843144af58c42 0x29e0f980a68c53)) (q (w 0x24620f9c3ad1b49 0x82c60849198d82 0x2bf61c58b2695ef 0x2c4a57fc1331d11) (w 0x329a583c6b90e42 0x1b9c2cd4b0b842a 0xe742cdc7090e16 0x2c5e5718a0a873b))))) (q (q (q (q (w 0x10d258cc5a31ce9 0x196454c4b2780ee 0x12840054b398cb6 0x1d443b24b5f895a) (w 0x2d960c181e696c7 0x24925d1c245067d 0x1942184bb18df6 0x9b44d84bed82ca)) (q (w 0x225407b88b697e7 0x316e30c88c69823 0x167409e89171b6d 0x321610785d2922f) (w 0x35ba50cca1911cd 0x6242964cc78942 0x5400583ea8313 0x1a743844cf98022))) (q (q (w 0x27ec0b04d0f8d56 0x4b461e833e93f7 0x4b44fd4325864a 0x27540b0412d8996) (w 0x27ee30e893e93ab 0x2a3a694c6e510e9 0x2a22695c10d09a6 0x2a260b3876f102e)) (q (w 0x35863668a750dad 0x171c6b7c9c702c1 0x13b26c6c58b0266 0x10145c28da58072) (w 0x2eec58c85d09b73 0x26743948a2d11ce 0x7dc25c88889b9b 0x1ca42b08dcd0bae)))) (q (q (q (w 0x257a6e8c1ef133a 0xc241ec4dd38e86 0x171a1cec3a9073a 0x11f47034235846a) (w 0x37d62648a769bdb 0x381e049811b038d 0x2c40f584810199 0x15642b5884e9c2f)) (q (w 0x38be17382aa9c5b 0x1ab43728bff109d 0xe0c1c387a29c67 0xc8e191833c9c6b) (w 0x1dfa71dc4cb0f25 0x26bc6c8867f8cfe 0x2e360868b8c9c7b 0x38ea71fc10d12d5))) (q (q (w 0x35146c884fb0776 0x38ee09c80e513b6 0x4e44ed8a0f1c79 0x1f0c62e4e3d8b12) (w 0x16741de8d4498bb 0x37440b08dcd0eca 0x16e41b1897f0ac2 0x7a2720c0490272)) (q (w 0x120417b8e439cb2 0x1f543d54e5b8906 0xb3c15783010c3e 0x195c13e867b0686) (w 0x178c3d6883d047e 0x194471e82950b6a 0x4433c841b0c5e 0x124c39389c11cb6))))))) (q (q (q (q (q (q (w 0x3140668193012e 0x9dc57b80ab1452 0x381c5c6831512d6 0x222447383a90ade) (w 0x7fc10181f9119a 0x58c0b0806503de 0x9fc53a81390bf6 0x2674024897f122a)) (q (w 0x38f43b241939c82 0xd8c720899d0326 0x64c1b189488327 0x1246b0419386d2) (w 0x13fa0c9c1930e46 0x64c4564679809a 0x1c8c3618b128f57 0x12444e87ab0fab))) (q (q (w 0x1ab448441938326 0x541f247ab8ac2 0x1014200844d0022 0xf7c1f084f8907b) (w 0x1c243d58a2287bf 0x4dc49b43e1844e 0x91c120822e89f3 0xea439483e0845f)) (q (w 0x1344d743e18ade 0x4e44ed8d911c76 0x21bc6be404d8b12 0x4e46f289ff0f86) (w 0x381c73b47ab8b12 0x104023896b02ca 0x10459c47938f26 0x1c54279803712d6)))) (q (q (q (w 0x1f0c34884c110de 0x1e4c1a98b251646 0x239c1068b8d038e 0x1d943d583bb077a) (w 0xc840728139009a 0x9fc1f0899d0b12 0xea44e08a750bf6 0xda4024897f0ade)) (q (w 0x3e407a80e9119a 0x15a201bc19301da 0x23341d4856f11ee 0xdc3938a7512fe) (w 0xde0c9804901ea 0x4e46c886791c75 0xdc4a4404d93b6 0xc84117403794ba))) (q (q (w 0x1294248419381ca 0x592117c0b10826 0x1a8c59f43e198ae 0x15a626484fa8923) (w 0x132c70146798b26 0x1f5401b88ac8f27 0x1eae01b8049113a 0x1f561dd826915f1)) (q (w 0x4249bc0ab018d 0x301a22fc45f0906 0x15845364a23827e 0x1e9462647258e4a) (w 0x1b9c324808295ef 0x18d2041c7090e16 0x2a546ea4b3f8642 0x65e69987bb032e))))) (q (q (q (q (w 0x1a5a13cc2790b69 0x1b0c32083fb12a2 0x301e07f8bae92a3 0x1b0c2ac84d109d5) (w 0x35861368d90989b 0x2d5e0b08b5719cd 0x4e40ff80f519d1 0x18644d44d7d8642)) (q (w 0x15bc10680829c07 0x4f46b040838d86 0x78c56581ea9ac3 0x2d0a565c0af1c2e) (w 0x4842794e178272 0x54005801107d2 0x1b0c326883d089a 0x13cc06e823a9c77))) (q (q (w 0x30f46ea4e418d6e 0x348a61ec0f503fe 0x22d2691c6c30ade 0xf2c53648b59b22) (w 0x158436186a30e12 0x39b635684ea9cd3 0x10d273ac48b0d15 0x2f842cd4e7f80a6)) (q (w 0x3a0e11582308b37 0x3a262e6821b0b6d 0x48274ec4a10b99 0x12b42e64ea181b2) (w 0xe7e1cf8de49d5f 0x2f720e2cc3f0389 0x1b0c41e8e3b159e 0x11341f44acf8ac2)))) (q (q (q (w 0x1ab43e38011187f 0x2b3c5ee8d2b10b2 0x20a3e3c561107a 0x150c2e440838752) (w 0x5c42698cbc8a87 0xf92567cddf09de 0x2b3c27681450282 0x18ac55b4acf9bbe)) (q (w 0x18ae1de813d13fe 0xb1e06582c70af9 0x1c224f9c1ff13e5 0x10ca4ffc6c31cda) (w 0x16743154d2b882a 0x150e24c85428c57 0x82c6048bd70fd1 0x15466e085509c77))) (q (q (w 0x38826e0c06b1c21 0x25ba1efc3df0f26 0x276c11a496f80d6 0xb7c3324235941e) (w 0x1a444e986658e2a 0x12c425286dc9c43 0x3af635885f69cdb 0x171c2e1853512bd)) (q (w 0x3b1632c86e09d87 0x340270cc13b1c31 0x3b43a14d018272 0x129475f4ec781f2) (w 0x3b261fd84309d7f 0x2de33580b705ed 0x13ba335c7ab1149 0xfa2767c4d3021e)))))) (q (q (q (q (q (w 0x8f45684ed18016 0x8642e94ed3846e 0x10dc02a842c8433 0x3b5e076812c9dab) (w 0x3b6625184af0015 0x4de09b840d09fd 0x33c26d0c4cb1b41 0xa4c21b4cf1844a)) (q (w 0x3b7636c8e629db7 0x246a76fc3490529 0x3b8e49f8ee18c32 0x2a3a772c4cf0a09) (w 0x199c5f34ee7899e 0x33f63988cfc97cf 0x1382774c69f0a09 0x3f40b04eeb95ba))) (q (q (w 0x15141c58b1a9ddb 0x12bc1988dc89637 0x37aa777c29d0882 0x21344d54deb84d2) (w 0x18fa778c99f1302 0x9241a94ef388b6 0xc8407680f91bd6 0x397634d8e5c9deb)) (q (w 0x1834305806104f5 0x1a8c3548bc89def 0xcf446c86f69df3 0x3bee1c581010a96) (w 0x29f60808a7d17c5 0x3841bb81a50315 0x68c01f41a583a2 0xf9c15082cb058a)))) (q (q (q (w 0xf6c32884250852 0x1c2c34c86c10a0a 0x3840e881a50e12 0x6962aa8d588347) (w 0x1c220c5c2a90315 0xdde35c82a98796 0x25246238a430e1d 0x1a64384838114fe)) (q (w 0x135455481a30a12 0x245445688e7131e 0x1b9422284b706ee 0x6942aa85cd0ba2) (w 0x68e2aa8d570092 0xaa20d2cc951245 0x15542e886e50aaa 0x62a0d1c1a314ea))) (q (q (w 0x16840d1418b8026 0x19241d3870a8347 0x24e4024893a86ef 0x263c0248a74874f) (w 0x19462438de08aab 0x1412554c61b12ed 0x169474e4be38822 0x26cc30b89c0992b)) (q (w 0x12243454d579352 0x2f8e2d28be29ab3 0x70c0e08033013d 0x32962d28ca48067) (w 0x389a6fbc06d1bed 0x2c63683e51892 0x141277ec011002a 0x16942544eff8d62))))) (q (q (q (q (w 0x289e34c8a268953 0x213a774c6991dd1 0x68c6528bbb06ca 0x53a780c22b0e52) (w 0x1b3c282850b0b4e 0x31247808447109e 0x10d2781c7290346 0x442d28f059b66)) (q (w 0x31247818f079a82 0x53a781c7290346 0x1134652850d0436 0x3c1c1f44f09801e) (w 0x3c047848c491e06 0x2a4a781c7290346 0x259a549c41900a2 0x2a0438249678d46))) (q (q (w 0x119a382c967144e 0x15943828d150c9a 0x2a4c20c84ad0e52 0x1c3c15880a68e0b) (w 0x1f0454a878116b2 0x21041908c470f76 0x8dc09883bd1852 0x20244688847002e)) (q (w 0x1c1422188290f96 0x8b4113857f0246 0x2eec25685cd0436 0x3c0c22785651a2a) (w 0x5e78080e50e52 0x1ca40d180150016 0x1736002814e814f 0x141c28585230b65)))) (q (q (q (w 0x59c01084e68e0b 0x291440b876f01f6 0x740b047cb901a 0x1143f3480982ca) (w 0x20a6651816102ce 0xe5e37383971935 0x2106368841317cd 0xeb2423c3891379)) (q (w 0x139c27080450042 0x1412468c16102ce 0x14124b3c6a90d6a 0xe7a4dec3e707d2) (w 0x130c5c1439f8642 0x347459e4a818a96 0x17da549c6bb0bea 0x8f411b86c10c82))) (q (q (w 0x30a62b38d5e97cf 0x138264dc0f11c39 0x14bc5c74d1d898e 0x2ee62af8bb89abf) (w 0x4c4b583651125 0x2e5a70ec00f0012 0x17c4329823d046e 0xa7e11e8237053e)) (q (w 0x310a5cbcc7d0b7d 0xeec57a4c43876e 0xa7e35d829e98fb 0x23e40248d3d1035) (w 0x3c004801315a2 0x1c8c35c823d046e 0xd8c4764237853e 0x2dcc672429f8c3a)))))))) (q (q (q (q (q (q (q (w 0x4c14f88009037 0x370a14fc00f0012 0x280269ec0f901da 0xef44294a018436) (w 0x19d411b829e90a7 0xa7e2a985d0846f 0x4c004823712d5 0x158c5fb4237801e)) (q (w 0x3bc07d874097ef 0x3c1e57a86ee9e07 0x184430582ef04f9 0x111c1b1884e9e13) (w 0x3c2e11b84430896 0x2baa786c6cb09d5 0x92c7284f0f8d76 0x3c22728c7fd0712))) (q (q (w 0x3c4e40e8f118d9a 0x213a78ac6cd18f5 0x3c2c3f4861b1e26 0xf9c22583eb0cea) (w 0x3c2e11b8443088e 0xb242fb82c11769 0x17de2d283da8583 0x2baa5dac5a107b5)) (q (w 0x3c4e2168d9f9b3e 0x118c12f802f0861 0x3c5e57585ef058a 0x37f278cc65b149d) (w 0x13c26fec731097a 0x1d449b4f1b822a 0x130c40d870e926f 0x3c7e2098c7e9e3b)))) (q (q (q (w 0xd043498695173d 0xe2c53e4341966e 0x2cde2a085c894fb 0x1d225cfc3fb04c5) (w 0x33cc5cf474984da 0xf46d24b9f89d6 0x36961fd8954807b 0xf413186bd173e)) (q (w 0x2e7e1118c0a807b 0x2532605cda50d2d 0xe40b54da58b56 0x226644c85069e43) (w 0x2a1b0c36118f5 0x2eaa791c56d0ab6 0x321a5d5c6d1083a 0x157c7564c878d96))) (q (q (w 0x36407081bc9d5b 0x3d41c583429e4b 0x321e2698c868687 0x35b2793c5a11299) (w 0x105c7134d6d8d76 0x3c6e1fe8f1a9c4f 0x38c2794c55b09dd 0x2ac5668acb05ca)) (q (w 0x3cb62b185ce9e57 0x2cba767c6cb1d9d 0x3bea349c6930d2a 0x1a4c597ca7d0d22) (w 0x1a422e87ce8d27 0x59c0d084e701ae 0x1dec551816112de 0x26d206bc0f70eda))))) (q (q (q (q (w 0x192c758496f8c36 0x110422485788c97 0x3cbe413893e9d63 0x323a097c589025d) (w 0x10440054cbf997e 0x120c78f4c499892 0x3c7e3058f090882 0x276c4d28bc709fd)) (q (w 0x279c6af4bc78272 0x34b62008d2c9abf 0x3c3a798c61b128d 0x1a9435d8a6107f6) (w 0xffc5754f338d4e 0x3cde08881709e6b 0x251a79cc65b19f5 0x23d42774f3b8c3a))) (q (q (w 0x22d46c880e91016 0x24f42c488b903fe 0x1a8c3538e691a46 0xd8c48d826d0dae) (w 0x4e427b83a70e3e 0x1b3c5388c3a874f 0xe9c4a348f59296 0x1c8c58989410c36)) (q (w 0x24ec4a5891b14e2 0xd8c1b2889711ea 0x5340a589bc874f 0x1409048f5991a) (w 0x1b3c3978b14937b 0x24fc1b18ee094e3 0x29c64a08a711877 0x30ee4a086bb1875)))) (q (q (q (w 0x2b4434b8b1d1331 0x274438e89390cae 0x1f043e18b0510de 0x4e41de859d16da) (w 0x2a145ef89449333 0x12dc4cc88d50436 0xd9444b83a70db6 0x1cbc58a86a70d4a)) (q (w 0x246c61d826d1e62 0xd8c538893b1282 0x25164a083631dc6 0x266634283090661) (w 0x283c5c78ba5127d 0x1b6c406880b13ce 0x2e3c7974a71874e 0x1b6c53885bf0926))) (q (q (w 0x130c6444a71874e 0x27a42df4b1d8a7a 0x127462b49e98a7a 0xf6261dc2031686) (w 0x2c5449f4c5790ce 0xc9c6f54e698c3a 0x3b8e35e8b129dc3 0x2d8a5cdc23f1735)) (q (w 0x1a54304813504d6 0x1f0c5188cf69e5f 0x195c6c1886f10d6 0x21e418d84bb0d1a) (w 0x26944a387651686 0x2c4c4a0826d0c36 0x16241b1891b074e 0x25241b288970272)))))) (q (q (q (q (q (w 0x99c5d489fa90f3 0x25044d78cf70812 0x33de09c85890c36 0x2c144368ba513f5) (w 0x27ee2c483a70db6 0x13bc57980e91c3d 0x21bc297854119a6 0x132420487c314e2)) (q (w 0x26bc67b89390982 0x1d944fd89d109f6 0x186c4a08e3d10ae 0x250c43c872d128e) (w 0x16241b1891b074e 0x25241b288970272 0x1bcc31e8c1c90f3 0xedc1dd88610dde))) (q (q (w 0x14f451588f302b2 0x1fd449f8939032a 0x4e443c86bb0d7a 0xe9c36d89430b12) (w 0x1fd64a48365112e 0x21e61db83bb1839 0x183a4a0c9990d1d 0x1cb436b869d06be)) (q (w 0x24ec36783631236 0x246c79d89490fea 0x258a307c94906c6 0x1aec3c189470e36) (w 0xd8c48d860f127e 0x25243fa893b0d9e 0xe9433487ee8c1f 0x18b44e647ef90ce)))) (q (q (q (w 0x1fd60c181e88c5b 0x258e2c481390c59 0x1bcc07b863d10f1 0x215c51588f30dde) (w 0x24fc34e8bc70272 0x1b6c4a18b151626 0xe9c4a286cd0e5e 0x183c49e8365112e)) (q (w 0x195c52749439292 0x5dc3f789469333 0x1b6c37688f10bc6 0x24f44a2872f074e) (w 0x5de1c089490c1e 0x5dc49f86bb1165 0xf241d286f10c5e 0x25141d386db0702))) (q (q (w 0x25241b1860f127a 0x1834030828a82ef 0x1a74589428b8c16 0x183c49e872f128a) (w 0x5dc1ec828b1292 0x279c4368a4f0cae 0x23cc3fb8b050766 0x22e4113813913a2)) (q (w 0x1cbc1d389430a96 0x25143668365112e 0x5de4a4860f127a 0x1cbc0bb8a3d1271) (w 0x183c49e89450d9a 0x1a741af41779292 0xd8c44bcb130517 0x24f44a288b38e5e))))) (q (q (q (q (w 0x246a45cc9490c1e 0x1cbc4a383631cd2 0x24f44a489450d9a 0x235410d8a850c1e) (w 0x24ec0bb857f0b3a 0x2524307893d1172 0x183e2578cb282ef 0xf461848be107a1)) (q (w 0x1ada45cc32f01cd 0x36406e85090a4a 0x2356321882481bb 0x13b2478cd6f0b91) (w 0x1644545442b8856 0x246e3678ee491e7 0x1a5c1fd86b11e1d 0x11fc48d85729273))) (q (q (w 0xfca49ec4610892 0x127456443f38fa6 0xf4639383d08fa7 0xb1a49fc02507b9) (w 0xb1e1838217015e 0x250e2c881f90b8d 0x105c2ef82ef0c21 0x19be337827d0da2)) (q (w 0x309a4a2c07f1979 0x199438c49478882 0x145406984cc8ccb 0x13362108d1a81a7) (w 0x145603c84151d91 0xfec269810d09e5 0x3641f344f38d8e 0x252648d8a591046)))) (q (q (q (w 0x353a0c2c1851549 0x1cc475649fb8b22 0x29c62ad8b5494b3 0x14b24dec00d1379) (w 0x3aca545c4eb1c0a 0x1a6c2964ac98ab6 0x1b1c2028c3096ab 0x307635e84ea974b)) (q (w 0x133c67a89491209 0x2c6e36d8b1a984f 0x40456ecadd161d 0x203452288170e9e) (w 0x32f6179827c9967 0x38ba11ac5890469 0x53a15dc3730576 0x12c449b437389ae))) (q (q (w 0x254c1df8e28926f 0x3d44604cf78416 0x270a49dc93b113e 0x136428f4d1b9de2) (w 0x2b5626c8ad49a9f 0xf92662c6c91989 0x2062702c5f5170a 0x381412e88199e16)) (q (w 0x8dc4884e058d92 0x42c08c88189223 0x2274024889e9c3f 0x248402489229c53) (w 0x39a641e85ee9c5f 0x24844998b47116d 0x3b962618a7c9d67 0x25f44e188cb131a))))))) (q (q (q (q (q (q (w 0x39a63638e689de3 0x3c3e4bf8049131d 0x13c4275855b1379 0x12bc21b4f3189a2) (w 0x39c279ec3f51e77 0x8b42544e7186da 0x3cfe3958b768953 0x293a11bc2371231)) (q (w 0x138a48cc9cd05be 0x157c4274d099a12 0x2ca41aa4f418aa6 0x7a2594c4c30272) (w 0x2f9c4884f438302 0x155635c855497cf 0x285a0c2c32f0309 0x1b0426f421d843a))) (q (q (w 0x285e366860a89bf 0x2ed21cbc3bf072d 0x1aec3c14bb589aa 0x29c62688a708f07) (w 0x166a151c7270545 0x1c9c041459b8e4e 0x23d636888f48107 0x39c249ec4811279)) (q (w 0x188c57b4e718c42 0x3bf62268efc95ef 0xc926c6c1f91b19 0x1c9c1ce432581da) (w 0x22d609c88b4873b 0x396a119c4530465 0x3dc5404453890a 0x2a063668f1e890b)))) (q (q (q (w 0x396e45780fd1295 0xd4a78fc10119cd 0x338a7a2c3211cf6 0x24fa671c7310456) (w 0x127e26e84e1093e 0x24fe32b831b17a5 0x3bda46ac3f711a9 0x1836344860d05ca)) (q (w 0x8ac671851d14d9 0x168c6424f478e62 0x1e4424f4c858aae 0x2abe5578b20893f) (w 0x5fc7a4c00b1031 0xfdc77e4f4b8306 0x19d471388411b6a 0x3d3e31885ec9e9b))) (q (q (w 0x17d250fc38b143d 0x25c49b4f5187fe 0x3d4e04a81c2926f 0x3d561e08a2910ce) (w 0x18326b3c10d1acd 0x1b443058257084a 0x1b244128cc90bbe 0x1ac07d81628c17)) (q (w 0x11e423b8a4e80d7 0x10146de85f488ef 0x2d9223cc6c704b2 0x168c14f42098412) (w 0x183660087b4853f 0x2b42412c3631265 0x31ac4d54b658526 0x332603f8f3698d7))))) (q (q (q (q (w 0x3cde216846518fd 0x3d5e58a86191355 0x20942dc8a250d9e 0xe9e1ad83a69eb3) (w 0x20942dc8a251ead 0xd4c19083a69eaf 0x39ea7adc82504da 0x19d479989811cb6)) (q (w 0x3d644c8896d137e 0x3d6c30c89ab1eae 0x20941b288af06b6 0x396c34b89809ebb) (w 0xb45494f5f81d2 0x260468d869707f6 0x3d747af8e7b1356 0x3d6c1ad86191356))) (q (q (w 0x26447ab86a50d4e 0x16e44b689bf1eb2 0xd94457882504fe 0x3c9c7248a009a37) (w 0x4c44c888e90d9e 0x22bc68d81270272 0x346e2dc8a2506ca 0x26443d684c31a4d)) (q (w 0x3c541af8a6f0812 0xe9c34e86731302 0x9fc5898ee318f2 0x28941b288af104a) (w 0x19ce68d89b50b72 0x33b2412cab112c1 0x30a46244a258ac6 0x60c2ab852c9a37)))) (q (q (q (w 0x13442a989089a4f 0x3d5e301877e9c93 0x70c0f2851d0ae5 0x1dbc40b82349eb3) (w 0x19cc4e242358eca 0x4e41368f449eb7 0x27445b98dd49e8b 0x252c72d81390642)) (q (w 0x16241b2835b115e 0x27144998f5b133e 0x27141b28e5a96e7 0x2dcc5bb89aa9ebb) (w 0x22ba7afc9c50e5a 0x3d7c4da8f4506ca 0x24cc4e2896d137e 0x270c7ae894b16e6))) (q (q (w 0x27124b6c9c506b6 0xa140b149bf86b6 0x4e45e38b230eca 0x1b3426188af1cb6) (w 0xd944a58321138a 0x26ac4da85df137e 0x16244b6861d0c36 0x24cc4e28f5b133e)) (q (w 0x276c1ef89d0850b 0x375454e87ad07e2 0xc8426187851a7e 0xa0453743df848e) (w 0x1ffc3b7874f02c6 0x4e407e89d11646 0x200a4a5c3210986 0xd8c4e2480381fa)))))) (q (q (q (q (q (w 0x11b40654285850a 0xfdc73085ee88db 0x1d0c6ee8ec292db 0x3832082c1050e76) (w 0xef44fe49bf8d2a 0x5846e0816693fb 0x10fc4af8b3696e7 0x161e6fd85870b02)) (q (w 0x1956165846f0ca9 0xd4248cc5891231 0x2cde4ee89db170e 0x2efa201c40309d9) (w 0x1aec6a94b87841e 0x11042248572977f 0x307401e8d888ae7 0x25540178ad0807b))) (q (q (w 0x86c5364bc78d62 0x4a43ef4d3f8e62 0x330e3608cc28253 0x21447778bc504bd) (w 0x1bba428ce9307ee 0x2f162a085bf08aa 0x2f5a402c7271009 0x31225ebc31b0976)) (q (w 0x186c4c34d89889a 0x377635e84ee9b83 0x5da6a4c1011a91 0x12dc68343938726) (w 0xe8e1d181769a0f 0x10ca22cc4591681 0x17dc008406180c2 0x177c66245f7976a)))) (q (q (q (w 0x7240a28e7c9683 0xaac7958800976b 0x240c534818102fe 0x29a604a8bb50416) (w 0x2004268837501cd 0x2bc0558c370556 0xdd648181e30162 0x30dc53883790555)) (q (w 0x240c05881df015e 0x26920efc097012a 0xe544a982f704ce 0x29da1bcc90310ce) (w 0x1bc45e284c9056a 0xcec36d8b23185a 0x5dc4d582670642 0xe544a982cf05ee))) (q (q (w 0x268c43383a10752 0x215c1c089591206 0xad61bc880b0f5a 0x13ec2608ddd1351) (w 0x122c15a433b9462 0x37742688c3708e6 0x6ec19d886b1352 0x15fc5da88a3024e)) (q (w 0x6d41ba81df03d2 0x6b410580950126 0x16a461b41bb812e 0x52c40042b58b46) (w 0x264c0dd8985029a 0xdd40ef81e9056a 0x24c04b80950416 0x30da0dac1ad036a))))) (q (q (q (q (w 0x6d20ddc5ad0b56 0x6d604a89031452 0x26820efc55b16e1 0x249c13d861b0c2a) (w 0xcee18d8315134e 0x2684396861b134d 0x9ec634861506d2 0xf640668085124e)) (q (w 0xa94400832f0676 0x186c493433b9bc6 0xc6c18a89a1134e 0x14402e80cd0c2a) (w 0x378c0f18bb50676 0x82c0c08e5d1df2 0x12646fa8b228677 0x5dc4d383211ae6))) (q (q (w 0x16fc4d4835b0e5a 0x18b442b880b076e 0x26ac45186db134a 0x14bc2b78127176a) (w 0x20040bf8b8d03c6 0x33417b826700a6 0xaac4a982cf07b2 0x121c4c989850676)) (q (w 0xad40dd848b0902 0x24c4ac89a30afe 0x77c61b80b108e6 0x28a404b820b036a) (w 0x33219dc903012a 0x2004028805d08a6 0x7ac4a9817f06eb 0x28a419d8f4303d2)))) (q (q (q (w 0x240c0ef8c370162 0x24c04b80950416 0xa0419f433b836a 0x1dbc3a7835302c6) (w 0xd8c43789270f86 0x34944d587331b2e 0x264c1908681106a 0x14940dd8985056a)) (q (w 0x1cca140c481186e 0x186c630892706c6 0xde648189a7106a 0xde4396829506d1) (w 0x3be46f186151342 0xa0417b82ab1cba 0x6d448180c907b2 0x25413281b701d2))) (q (q (w 0x228c02e805f00a2 0x4740bb82b50226 0x2ac0f481e3024e 0x82c049810d1002) (w 0x32604b833b0352 0x249c30d8d471341 0xc5477c8de3134e 0x17c06489530636)) (q (w 0x82c48181e903c6 0x200405581a9036a 0x28a4049833b021a 0x26a2064c0951206) (w 0x4e45158e5506b6 0x55c02489ab0a7a 0x6b465c88668353 0x15fc0d441ad8416))))))))) (q (q (q (q (q (q (q (q (w 0xad44c981bb130a 0x3260648975012e 0x29a40bf80711001 0x6ec15a820b03c6) (w 0x3244518bb5012e 0x41c45c40718126 0x30dc15588010a46 0x2c405780ab03b6)) (q (w 0x2ed404b80951206 0x32604980c91146 0x240c0648a2900e1 0xdd461b4071812a) (w 0x7ac0c1817f12a6 0x25c10581e91e86 0x25451480710126 0xcbc5e440719206))) (q (q (w 0xaac43388010dd2 0x2c405780ab186e 0x2544818a2900e2 0x28a2038c093012e) (w 0x2e6c53740c99206 0x1eec4ee8a95169e 0xb6c22c8a768353 0x218c38b8c4109ce)) (q (w 0x1ed43a78a0f1546 0x2cc20dac6db0f5a 0x17e416680270c5e 0x4d40da8a6f047e) (w 0xe140d4835115f2 0xc4436d8321129e 0x3a340dc89ab1326 0x25644d1852f0aba)))) (q (q (q (w 0x3a41d980d100e2 0x42c0bb81071146 0xab4288810d12ea 0x240c61b80c91eaa) (w 0x326058817f0416 0x33c166808504c5 0x219c4a9846108d6 0x240c51483bf1eaa)) (q (w 0x324068c0710416 0x326057817f0216 0x2bc06488670379 0x5fc038820b1206) (w 0x11842408c368193 0x6fc15d851d0196 0x26120dac903037a 0xad40dd8f590092))) (q (q (w 0x25d410581e500e2 0x32c17380d0836f 0x6d40dc81b708c2 0x3d54105807103ca) (w 0x7940da810d0216 0x1c410589030192 0xf0443340c982fe 0x240c0648f2501a3)) (q (w 0x30da064c0710416 0x12040df851d08c2 0x7a40f180cb01b2 0x240c43380af060e) (w 0x3240bf80710416 0x269c66a86fc836b 0x6de1b1872d124e 0x26a20dcc4770b7d))))) (q (q (q (q (w 0x6de1ec85af036e 0x6ee4e98cd31a25 0x204c3ea8e130b7d 0x6ec437886d0f86) (w 0xe244ac89a3098a 0x33544d041bb929e 0x13843f58a0f1c2a 0x269c49385af0376)) (q (w 0x254c18d831506d6 0x15c44c989ab036e 0x25d4746844f08c2 0x24042bf80b1186e) (w 0x14740bb80e9021a 0x6f40f381e30a5e 0x6d479281c3142a 0x82c481817f0192))) (q (q (w 0x19dc1b7407180e2 0x14f42708b4b148a 0xc445148f428193 0x52426641b592a6) (w 0x6ee1948ee0836f 0xe2c587869115d9 0x14f42e4880d148a 0x2644142898083b7)) (q (w 0x99656f888e84c7 0x1bbc37989191ce1 0x564430886d0c5a 0x26ba0acc5891456) (w 0xd6c0bb42b58c06 0x1a9c1fd8bdc8577 0x287c58a897d0ce6 0x186454a89a71e8a)))) (q (q (q (w 0x26dc13683530f76 0x4e419080f512ca 0x3b8c01b8ef085cf 0xccc19082e71362) (w 0xb9e46584f71156 0x24bc39783650576 0x155c636431186c6 0x15fc65385d11852)) (q (w 0xc84502894b11ca 0xda630c89a68677 0x8c42568c6d1c92 0x3b8c2b189b10bae) (w 0xaec188833b12fa 0x24bc39783651156 0x2c541b4431186c6 0x1cbc1b1892f0d9e))) (q (q (w 0x105c34e8c7a8677 0x26c21b4cc791626 0xc444c688b30676 0xcee30c892e8623) (w 0xd8c19d83691361 0xcee3678b15134e 0x1a5c5688f211e25 0x2744204897d07f6)) (q (w 0x1a943538589135e 0x2c144d386bb162a 0x9b41a987c10c32 0x4e4190892f0666) (w 0x130c29e8b6886d3 0x25f44d389c301fa 0x26c47718b77006e 0xccc497832106d2)))))) (q (q (q (q (q (w 0xd8c455833b131a 0x364442b433b9336 0x14bc317826d0dde 0x34bc01e85f31362) (w 0xcfc4d3823f07f6 0xc8449783331baa 0x38f45f989a4807b 0x103471043698b12)) (q (w 0x1e14592886f08e6 0x1cec6f587c318da 0x3bd441d81df1586 0x1e9407480ed01f2) (w 0x1eb4423803d0f3e 0x25f41dd83b706d2 0x4e44a5862d11ca 0x25944db85890c56))) (q (q (w 0xc8455c88cb125e 0x2e3440c403d8db6 0x31dc54f8d7119e6 0x18fc5a74369899e) (w 0x14f442b880b178a 0xdac124875086d7 0x3f45ac8dd5048a 0x1e94419836912fa)) (q (w 0x23941dd83b70f3e 0x25944db838f15ca 0x211c36d8ab91196 0x34f21b5c92f0642) (w 0x269c1238dd51372 0x9ac13489b10e36 0x211c4b289b704da 0x139a1bac92f0642)))) (q (q (q (w 0x1eec52289e708b2 0x14240938a7706a6 0x253c1c28b330d62 0xdac2bf85830b1a) (w 0x14f44238965136e 0x37544d38b59047e 0x23941b4897d01fa 0x1b6c55c88cb071e)) (q (w 0x26c46c58321125e 0x3f46ea89a70e36 0xe3c472836912fa 0x2ae4465892f06ea) (w 0xf44c686db0642 0x29dc5a481b886d7 0xe1422c84c50f46 0x253c2738d7309c2))) (q (q (w 0xda44be80fd0a7a 0x218c62387d511ca 0x27745078aa31026 0xdac3d687b50e9e) (w 0x2ae4465803d131a 0xf3436986d50642 0x270c36d8965136e 0x138201ec92f0e46)) (q (w 0x43440c41b98a7a 0x46c50d43698236 0x266c01e88aa86d7 0xaec1b283110676) (w 0x3f4475403d86c6 0x3f429e8eb68623 0x2d3c77984e68677 0xd4c3dd89dd148a))))) (q (q (q (q (w 0x1e7c3d282491066 0x177c4c3826d1b16 0x91435d86db1666 0x211c1c2823f1b8a) (w 0x3f46738a6f1baa 0xd8c49189890a7a 0x12ec62743758642 0x22041bcc6910636)) (q (w 0x2a8c4318a5b09c2 0xdd43da874f0eda 0x1cb429e833b1246 0xdd607e80e506c6) (w 0x296c46e808d1101 0x1ed44ee876d188e 0xa8c6e28a6f0f5a 0xe5602488fd01fa))) (q (q (w 0x23740328acb1101 0x2d6c0b38a5b024e 0x1ed40ff876d1dda 0x2f841d4833d1182) (w 0xe541c083c90786 0x124717832111fa 0x16e407e837504c6 0x9b44bb437586c6)) (q (w 0x162409c8d911c7a 0x211c31a882c8787 0x1eb440586f1178a 0x18b41db83c310ae) (w 0x219c13182cf0db6 0xe046be88bf0752 0x4e419088f912f2 0x21fa229c9710b12)))) (q (q (q (w 0x236c3b28c591686 0x18b431583c30766 0x320a1e1c5890272 0xf0c13180370546) (w 0x25c447c833308a6 0x1cb41ba892108a7 0x12ec17d437586c6 0xbee2c488830636)) (q (w 0x1a5c549802d0865 0x365c557447787f6 0x2a3c27884bb136a 0x18640748885118e) (w 0x11dc17d8dd5187a 0x26bc27d84090d22 0x1db4582886f1686 0x1eec3e087c3152a))) (q (q (w 0x1a9477186bd0666 0x16243968a3d0d4e 0x324a17dc1390642 0x316434788670caa) (w 0x2bca23bc31b0976 0x27bc67089d7046a 0x2214101806d1c2e 0x348c4da86db08ee)) (q (w 0x16242f18c3d118e 0x26b448381390642 0x2b4401c8a9288ef 0x35a2266c3fb0d2e) (w 0x148e09c832105f6 0x1a9c2668ee31342 0xccc3968a3d0d4a 0x21bc7ab84fe8a4b))))))) (q (q (q (q (q (q (w 0x148c1ba45718ffe 0xaec01e836306ca 0xecc23b88e28a47 0xbec5118de5188e) (w 0x1a8c29285230642 0xdd43968ee3147a 0xaec01e836306ca 0x22dc77c8c5285f7)) (q (w 0xcfc1c080f507b2 0x11de19088ed15e2 0x4b40b1820300dd 0x1cfc64f875301da) (w 0x1d3c23b824b049a 0xedc46985710ede 0x311c1a983b30776 0xc8449585891bca))) (q (q (w 0x3b0423b406f8272 0x2adc61683b30776 0x2a54582886f1b42 0x1bc3dd87c10f86) (w 0x234c09c892b0b12 0x9c4592406f8c56 0x249c494806f081a 0x3b8c072858905f6)) (q (w 0x28f435286a7099a 0xd8c1b283750e5a 0x1be15d8333007a 0x133403781a51309) (w 0x3b8c51e86a50d4e 0xd8c396833306ea 0x1be1b282bb007a 0x4b6350869b0e21)))) (q (q (q (w 0x6a419882cb0d0d 0xf1451483c115f2 0xe0463b812d0766 0xe3c4a788c511c2) (w 0x26ac07e853d1136 0x9b430c89751206 0xbcc73341a58d3e 0x6a61e286870d1e)) (q (w 0x1e0c3388d7f0349 0x1cb436b869d06be 0x22120d2c3630d9e 0x218c52d81b906f2) (w 0x1ed43a7876d1546 0x3f4190853d1baa 0x6944bb89a1136a 0xd7c3c186711afe))) (q (q (w 0x1b3c39686d70d3a 0xe2464f41a586c6 0x1d9454a89dd0e1e 0xed426383f10ece) (w 0x2e0c4858eed0772 0xc840fc813117ea 0x382a165c53d01fa 0x218c26389dd0e9e)) (q (w 0xc843778b4b169e 0x4b40d4862f01fa 0x3acc1c08389070a 0x234c36d8d8b0622) (w 0x24cc190853d0596 0x24ac49089271252 0x1a741af81a511da 0x35fc33886d70f06))))) (q (q (q (q (w 0xd8c072806f0d9e 0x1be01e872d0576 0x28a41e0864511dd 0xf243f741a5878a) (w 0x25dc1af897085f7 0x261a198c69d0d7a 0x2c4c1bac6d70d9e 0x19c449143318662)) (q (w 0x3b8c2ff43799242 0xed61b188950e5a 0xee642388d91ae5 0x2a4c1f682451539) (w 0x1e7c70c80190206 0x362c59183b70772 0x1624261853d15ca 0x227c131826d0db6))) (q (q (w 0x1a94367865f114a 0x1cb4199878316ee 0xc8444a88a701ca 0x1d3c5d1447789b6) (w 0x363c51587f31c32 0x130c3c2853d1936 0x115431f45238642 0x15c629e8a471696)) (q (w 0x18fc3c8845506dd 0x294c0f9436f8a7a 0x81442e84970936 0xdbc69086ef13d6) (w 0x20bc2b880f10206 0xee43c285230f0e 0x39436d85891442 0x14f419084c314fa)))) (q (q (q (w 0xaec23b88a286df 0xf41b2806f06c6 0x1a9435384cc88ab 0x228c22a889d0f06) (w 0x1bc1b182bb0666 0x227222ac03d06ca 0x1b342ff4477876a 0xcd463c890c8a47)) (q (w 0x22bc34e8619114a 0x15c644a86d70d72 0x15c444f835f0bfd 0x148c36b869d112a) (w 0x11dc1b188950e5a 0x11f44328d1888ef 0x186419a840f1af6 0xc841ef87850fb2))) (q (q (w 0x1b6c29e84c301ca 0x11dc22a43358b12 0xf415d836500de 0x3bec2f28b6080df) (w 0x159c4468e530716 0x178c79b84871152 0x12dc2eb851d0666 0xa221efc89d0642)) (q (w 0x1e5c27286f7066e 0x1eec3df8a4513ce 0x36dc17c806507da 0x223c5e98435085a) (w 0x22a4653848b090e 0x9b415c862f0c86 0x1aec58a88a50d4a 0x1b6c1ef88a31e7e)))))) (q (q (q (q (q (w 0x227471484c30ce6 0x147429788950666 0x227c54284b70bae 0x1a9c26688a28573) (w 0xccc51e83b50d4a 0x11ac4a042f98e5a 0xae465288b31152 0x1cb425b85d70a3a)) (q (w 0x22841b182f9150a 0x32ac02a89608573 0x3d1217cc4b71562 0x1864725433781fa) (w 0x2abc24586dd186e 0x158417c842d104e 0x12dc2eb851d1dc6 0x3f451543b5950a))) (q (q (w 0x7dc0e6837e87bf 0x21fc35186a90f02 0xf246298b150f82 0xef462383c50636) (w 0x122c46d868d1642 0xf7c47c897b194e 0x175c28e852f0afe 0x4e4542872d096e)) (q (w 0xbe432f8c7e839b 0x7342aa8b070dae 0xd8c3968333076a 0x287a0e6ca85096e) (w 0x22fc07a81fd0c1a 0x19418d83df10fe 0x11ac33989610d1e 0x2eec2af856708ca)))) (q (q (q (w 0x15fc1908139039a 0x12dc2eb852f150a 0x33641bf41cd8e5a 0x1a6c350877b03fa) (w 0x314c58987b51102 0x287c1e2831b0792 0x24ec34789410716 0x159c23586731182)) (q (w 0x14bc19984411776 0x23f439684b70bae 0xdfe0fb815c85f3 0x1943e088810eda) (w 0x3f40988c470636 0x25c446e868d086a 0xed4653848b090e 0xd8c0e682f91316))) (q (q (w 0x12dc2eb851d0642 0x36220e6ca850e5a 0x19c479b894108d6 0x7346528bbf1166) (w 0x12dc54285d70a3a 0xd7c4ca41cd8e5a 0x1b5c4c9869d0c32 0x249439686cf0f06)) (q (w 0x133419b897285f3 0x264c3c186a50d4e 0x24944cb83330c32 0x102440d8dd4866f) (w 0x264c63d80fd0986 0x2ddc63c89730d3a 0x265477186cd1626 0x1cb417c8983066e))))) (q (q (q (q (w 0xbe6492832101ca 0x1bc15c8363039a 0xf61b282bb007a 0x311a037c57f0e39) (w 0x290c62340bf817e 0xae64ee8c46839b 0x73619081cd143d 0x260a15cc2b90ec9)) (q (w 0x261c58383cb072a 0x12471789850c32 0x320219bcd7f09b6 0x24844b88975006e) (w 0x4e461e43958666 0xbe430c8987118e 0x26121dacd7f0642 0x3b8c1da89930a4a))) (q (q (w 0x28f43518d231afe 0x272468043b58e5a 0x24941bc8a37116e 0x348c2978561076a) (w 0x28f41e586a30e12 0x1cb40f78337072a 0xa8a19bc6b91afe 0xcde19b82370796)) (q (w 0x2494491833b1241 0xed619d83c2872b 0x37ac1068c4511b9 0xe1412288c1098e) (w 0x29bc50f884709c2 0x2a5452289dd19ce 0xc844c487670eca 0x296c43843c381fa)))) (q (q (q (w 0x2c0c1e18b4711ba 0xf0e07e83210a7a 0x2304207c62f1df5 0xf0c4c1822719ba) (w 0x261c19086db04da 0x1b3c072872d12e2 0x167446143c38d9a 0x130c4fc8b830a96)) (q (w 0x115609c81ef01fa 0x3d41c583bd073d 0x89c10d88bf11b6 0xed422ac45512e6) (w 0xe521dac72d0786 0xed44908b5b1d9a 0x1a9c36784cd04c6 0xf4c1e587830d4a))) (q (q (w 0x114a1dac33303de 0xf41b284550676 0xcdc1da43c38e5a 0x260a1dac365007a) (w 0x83410d88c1157e 0x27744318c4711ba 0xc845ac87ad0e9e 0x98c1e18dc512e2)) (q (w 0xf41da8365066e 0x23840ed8e4e8787 0x7bc347849311e6 0x114e29e83d30e5a) (w 0x2d6c77d8e4f11c1 0x18bc19081ef0db6 0x114e30c897508a6 0x4c4442821711c5)))))))) (q (q (q (q (q (q (w 0x1ed43b68eed14b6 0xcc44d080fd1baa 0xd7c27b81ef08a6 0x1cb436786d70d3a) (w 0x1b460044538642 0x238c44287b50262 0x3f410d822d1baa 0x7bc19889a1132a)) (q (w 0x290c62244658642 0x86c46288e1143e 0x9b430c8993044e 0xd7c27b845308ca) (w 0x1cb436786d70d3a 0x1a741af8c6b0642 0x1cb41e186cf0dae 0xed41b2803d066e))) (q (q (w 0x234c1068eb28787 0x24cc490892b0596 0x18bc59742cb8642 0x24941138cdd116e) (w 0x248439683d30596 0x22da165c3211266 0x130c1ca8a7d044e 0x114e19089211246)) (q (w 0xb2c36b828b1251 0x249c49984530d9e 0xcdc39680e50786 0xa2e1da8365007a) (w 0x3a1c3b386950a31 0x231a165c0fd1dda 0x18641e1c8e3041a 0x1cb477185250c56)))) (q (q (q (w 0x18ac10688d288cb 0x22da232c465116e 0xcc223bc8c518b6 0x119449189850c32) (w 0xe2c23b822705f2 0x1cb43388ee309b6 0x148e63589328663 0x238c55f821b05f1)) (q (w 0x27744318c470786 0x186431a87ad0e9e 0x2a5450f43c38642 0xd4c11387bb118a) (w 0x2684292826d05f2 0xc841e189850272 0xcc439686711dc6 0x119411382f88787))) (q (q (w 0x19c44918ee308ee 0xbe2232c72d0786 0xef43b68ecd13e6 0x3d450f839f0f6a) (w 0xf0c491832108ca 0x3b8c33885230662 0xd9419b83b50516 0x2c72145c72d007a)) (q (w 0xd8c14542f98b12 0xb7c0258dc28517 0x40c57d8389070a 0x4bc69a8cb501e2) (w 0x162417c89d90db6 0x228216fc53d0986 0x2232198c8a706de 0xcde1138cdd081e))))) (q (q (q (q (w 0xcdc45083350661 0x1b6c19088950e5a 0xf4145836307a6 0x13342f5433186ca) (w 0x28f445286a50d4e 0x1cb4198889d1dc6 0xa2c1b188950666 0xa8c2f5433186ca)) (q (w 0xccc19888af0cd6 0xd8c1e588951126 0xcc61b2828b007a 0x9b44468b031621) (w 0xd7c45088a515ae 0x1a7436d8337048e 0x1b5c457889d1146 0x1b3c6bf86710f06))) (q (q (w 0xf4c1908331113e 0xd941458363112a 0xa2e15d872d007a 0xd8c497822705cd) (w 0x9b401b89b085cf 0x277450f83531386 0x34043b38765152a 0x22ac09c81770642)) (q (w 0x358477189b08663 0x385c401876512fa 0x88c47288870b16 0x266c19888cb1c9a) (w 0x24bc0f783d705ce 0x22ac1ad817706c6 0xb9e145803d06ca 0xcc636783d71629)))) (q (q (q (w 0xd7c34e83d71625 0x263419889a718e6 0xa2c1b1892f05ce 0x168c693403d807a) (w 0x1fe43548aa485cf 0xcc60a5810d02fe 0x33b434c8c771e45 0x2994198881906d6)) (q (w 0xb441714331899e 0xeec16c866104de 0x311c57189ce85a3 0xb8e01e89c085b3) (w 0x1a5a19ac45b1939 0x1dc40c43379d4a 0x29aa1b7ccc902e2 0xd640bb439f8abe))) (q (q (w 0xed620a842c86b3 0x78a1abc35702ed 0xc21e1c1e7091a 0x2cb46ec440f882e) (w 0xc4c325445b82ee 0xfe403f896088cb 0x175428e85d687f3 0x13363638c3088ef)) (q (w 0xc2462988671799 0x151445f4309841a 0x128c73a45238a7a 0x155601684468a4b) (w 0x9f22b8ca0f1b05 0x100432945af8e5a 0x177c35d8d6d0be2 0x123c560440184be)))))) (q (q (q (q (q (w 0x179614e8c9904fa 0x332a2f5cad50029 0x36e4577840508d6 0x194c6ff44058bbe) (w 0x180e5808d828bff 0x68a306c0fd1b1d 0x19cc4cf41a38e42 0x18fe58f84fe8c2b)) (q (w 0x192e7038b8d1e15 0x197e6768d671e15 0x161a330c7b1116d 0x161a335c7431026) (w 0x18744c246778e86 0x1b565c589208da7 0x2ce2014c02902ed 0x2dd46c189d10096))) (q (q (w 0x80458d404b8b12 0x1fac06485708403 0x1624261860d01fa 0x130c5a540c98db6) (w 0x1bf63588a4a8c1b 0x175a388c4b71049 0x16d2390c4771a86 0x3262396c667083a)) (q (w 0xbbc02984350d02 0x14e2ef8ba91e2a 0x1cfe0248d8f0509 0x1d46196810f0695) (w 0x335a2b4c5810ad1 0x3c8c20147538d7a 0x117c21a44038016 0x12a22fc4330b6a)))) (q (q (q (w 0x294c3c984dd004a 0x215c42e89db141e 0x162475484c30a7a 0x13761b2889e8097) (w 0x22823bdc27f1499 0x22823c1c3651166 0xb9c132479386ca 0x89c39084ad1152)) (q (w 0xc842618a7d111a 0x31ec209869f0d36 0x2c4c34e86cd18f2 0x227c0bb877b0e5e) (w 0x1e4c3c1836506b6 0xd9451e889c84cb 0x1b3413287930e5e 0xd9458388a084cb))) (q (q (w 0x14a132c2650c2a 0x177c3668ef716de 0x6ec1aa405396ee 0x30820ddc0e506a2) (w 0x7d457d4721828e 0x319a3c1c591077a 0x12c58647938b12 0x1b4c49147978a7a)) (q (w 0x7160e281c68f63 0x180a38dc71b1611 0x333c665865707da 0x1e5c37788a30c5e) (w 0x1b6c01e84c30096 0xd9452e88af0a7a 0x1c6c44f404b84ca 0xf43bd88950096))))) (q (q (q (q (w 0xb14200404b86ca 0xfec69784051996 0x22741ad861d1146 0xf433a8a5d0096) (w 0x12e3bd8365112a 0x2062132c4d11e51 0x2e546b6407180e2 0x10165e88bd88803)) (q (w 0xd7a301c61d11a5 0x177c26f46fd8dfa 0x1dee5af80308e37 0x1e5e2a580f71695) (w 0x3b423dfc139192d 0x1f6625684a11a82 0x1fbe20d8bd10865 0x18fa400c00b187d))) (q (q (w 0x38f45c448038b12 0x14402e845e9037 0x31c15e80a088bf 0x447a440a1819a) (w 0x159c7468557057b 0xaf600a82bc904b 0xd9a1b0c3610a0d 0x20be5db87df0cb6)) (q (w 0x10021b0ceff06c1 0x4440044018bbe 0x160429a8cde9003 0x35e06b8a508a6b) (w 0x21b43778c7d0e2d 0x160636d80e510c2 0x18243b18e2515c1 0x310c2c0483381ca)))) (q (q (q (w 0x21963f58a0f1546 0x15ae2ac856b0579 0x16441de8c171285 0x1f0c62348718262) (w 0x2e6412f487f90de 0x37fc1fb840108c6 0xd8c029829d0bfe 0x1aec52e82bb0666)) (q (w 0xcbc2f540538bbe 0x1aec6cd8052853b 0x10066cd8f1080a7 0x23722f5c10d04c9) (w 0x1f0c5188c47135e 0x2d14169886f10d6 0xd1c06d81e30d6e 0xaec02586cd01b2))) (q (q (w 0x264416c88dc85a7 0x7a46d78b451036 0x13bc294852f0a3a 0xbd406685eb05a6) (w 0xb8c5d882eb16de 0xd8c1e383d507ae 0x102420b8425084e 0xaec2038d9b0802)) (w 0x2c4c0298a5d0096 0x1364366829d000e 0x2d3802a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1139534415212462212),(20,8412152194057900466201),(24,13960265861),(25,544755279439118145865691381904),(27,9335092931777203462169),(30,2039920),(36,16979255381),(37,16711999512),(38,124825354434387695450136580),(41,16711999717),(48,107763347816583),(53,10330559509787341668357),(55,1720497661390209086),(56,594280133495472326119259144292),(65,9335137985916090704029),(70,9335137972172195356817),(71,38365811920806453636391324482660539411576364630033),(76,127008492937429),(77,136350717378613),(78,5030582337589516297595698359279764),(80,515044717463179285298995593348),(81,389300641935207681905832873525591345864708),(83,1139534415212953804),(89,6862963503626974257287),(91,72845418439608621499465887),(92,549707643026093256057979797638),(95,563003283292282905),(100,37783101264014818383667225),(104,860291443549528221),(105,2150170652589545835751205056823317),(107,20771662135726772305057629382782459929),(110,609140252142318315476731732115),(114,67),(130,263407994123709836569747424195309331632810708187529220),(139,959382182505652377),(146,524934939445859105937755799684),(148,381133865048022566926482073413704879431705),(150,5192903521998868706160415431975069),(151,4612122918174616682528),(155,12618036868861837647879),(168,117658348617879),(170,954848893111279751),(172,170161456337580557861951482925146435690518),(175,15975024496765919461384),(181,76473007717332334281031812),(187,1474612),(188,2150128559605231334346751075393563),(194,968376734893375635),(196,75566055071195379099197599),(197,89620802142363),(198,136349710696585),(199,1098995421161300116),(200,125909249466501),(201,51509734987502575367690101888523583492),(203,3467903368067434568560936209709600260613185558),(209,1139547610023682263),(210,77380144821933616380788895),(211,127008022667411),(212,1153054011597570239),(214,470474342650882534234549002381),(215,547232368000732618430704918670),(216,127008962699430),(218,549698878387692532640177594510),(219,1040449725516685447),(220,12544348973407935283220),(221,93695662009124756369096708),(226,544759510679549845812714553484),(229,762659319474357767117593583620),(230,562979092560060441),(233,67405731857672160349945996),(234,62870636590030026458628232),(236,1108003719927357575),(237,37782510914157413711216669),(239,66196547783641049131622548),(249,462804790350093481308189430282135533568004),(256,4612122919271846354961),(260,67103463518287554891948182),(264,716156463458975889),(268,77379554490089513994674321),(270,8117414155484079988869),(279,8781690632659352674449),(280,1153045214430617760),(281,2515281262251981731508037960089628),(282,1265564827444174880),(283,16980418723),(284,126455515504774),(285,102266662445202),(289,136354877710377),(292,1787965337627713540),(295,10773348923201055662084),(296,10773348927599370608644),(303,810742502202318980),(304,1026915284316102788),(305,138552828133500),(306,1098998719897116820),(313,262474118076930293647676858374),(316,1071983718196174983),(317,95668787273862),(318,131957436039342),(320,12907186404322310630039429754105382698648663984225337976471572),(322,138546787311701),(325,16712081520),(327,136355548815401),(333,6247289199093131545702422945169428),(334,74357940935334443680751763),(335,9445746396066267529375),(337,1139543212245352610),(339,547232368480420023590592848014),(340,9445872513900345000097),(341,102266259734690),(346,103367253218159251729735705),(348,154484940726297),(349,2039860),(350,131956026753228),(352,4949474988141426546028659145416852),(353,98967322140813),(355,62871669742819338093822097),(356,8744747577974843482260),(357,309514329408655926586499080214),(360,15681453008141989330991),(361,5050924175872242221122747819925651),(362,127008492937426),(364,563001634024841241),(366,9961593115210722435078),(367,309517049934625066598818816032),(369,1966192),(371,9224385467181551575197),(372,960734561463297069618152284164),(373,1121527164602957921),(376,557139212270719285252192338054),(380,4612122915425703165972),(381,633901471333121522785295024285),(385,136354743591015),(388,72845897996400045136781460),(389,72845455265533977341075592),(390,77379628132933025953734813),(392,4612122914324513988633),(398,633901773564598946089993109666),(401,1387141674538803220),(402,3209972179399069605907),(408,8855437072709656502429),(410,4132561619850535206916),(411,623995533130296747735748477076),(412,1866130252360779871084523250941964),(413,4612122915425703338009),(416,37782326446705681499455508),(417,11363757328497979400217),(419,12483715221),(427,1384500),(428,1253428),(430,15680241429891399680048),(431,1121523315976626344),(432,9076838537839242690728),(435,4058720597062372016160),(436,1080981019094589574),(437,1098995421160906885),(439,72541452842130601743122578),(440,1270082716897075218),(441,7933050298088102748294),(442,9445854496202360143958),(443,1153060609002799277),(444,9445854454411254464552),(445,1108003719927685270),(446,623995532539951397781544075412),(447,84625951183758698876117000),(455,563003282285649945),(457,103915527094324),(458,554661822953375906528936394777),(459,1139513522008613011),(461,1139514621721690274),(462,626471413245720451389116907677),(463,123709353992340),(465,16980090932),(467,16711122996),(470,32039670540121858879045636),(474,114363102429319),(476,37783433282871452972195881),(481,7637807818416556556438),(487,136349642825769),(488,1139543212245262498),(493,1108007568553951367),(494,32040223973969267557703684),(495,28413151353713248545480726),(496,29319919473846178935914504),(497,224307217989731),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,124804368744580),(505,1824012829767278596),(508,1085491219012984965),(513,8043739796118229385349),(514,1108012517094457479),(515,1026937276964839556),(519,127008023117957),(527,999917328669024391),(529,1035945575865442438),(533,990909030036832393),(543,15053020595190753755202),(545,923326993851793540),(547,932334193106534532),(549,986377388634980484),(550,119860593524899),(553,529902416081413490032534421529),(554,64079008854169816553398297),(556,1711436586065436741),(557,954862087518232597),(559,1040451373978804359),(562,140753663271085),(563,1067478470241157318),(566,66800826302577616448790670),(568,1139536613564719249),(570,67102393472023290715431047),(571,1153045214363517088),(572,8449599694786327117957),(578,37782141979249549630447638),(584,138004683088070),(591,4650222659586080175621638772194707298239266894),(596,1153045214095073425),(597,72845418376549429549342860),(602,72845344589573134576918664),(614,8449599695888791928980),(622,136903559659544),(623,139103590695117),(630,120960574849172),(633,1031445275242373267),(634,1130537661654278292),(636,10330568516987066195975),(643,122060220711062),(646,123709488226454),(649,851279296895164548),(650,8449568166842706763911),(652,1878030185027371028),(653,126035128804232467466305562),(655,74357940935342691024781490),(657,954848891298914397),(658,9445818463006825767088),(660,1098998719897100436),(661,140754468937943),(666,3579078225696647258134),(673,12987016787980898795549),(676,37480611401557445557133340),(679,1153054011261837488),(680,2515281262251981731506388558430236),(682,7637681711578803675270),(692,1540284404982276118),(693,1139542661952872654),(696,1860055372963520599),(697,1135030266232471759),(699,1135030266232471708),(702,515044718053547161499015979150),(704,1059714456729608079676304638010),(706,12986944727088862855199),(707,8276094665860639745236720230613024),(711,12986944721041146249247),(714,1787984032748314628),(717,9335151512112028041378),(727,1157562009472581806),(728,123160269340830),(730,130857387475110),(738,29319919527915765226536982),(742,711652314142883973),(750,222108194734179),(752,15436906723),(754,72544367513273636559757457),(756,1108018014988288207),(761,129757741613220),(763,9076811512392852275335),(764,421967749281312230811522458248172875595780),(766,1035953268821663768),(769,756691606400966686),(770,170434436251698),(771,1035953273653952553),(772,1261030437799796743),(773,72846562344937014544752821),(774,37783433354950489970221076),(775,1153054011127603376),(777,136348636086288),(778,138555176222816),(786,136354878750761),(787,132506654990502),(788,279807395833728110513388732462),(789,712735),(790,563001636306796566),(793,36876406926329292692013126),(794,11363649245956354228265),(799,29319919527919614054105110),(805,4462657532085520261415322724122737),(808,8228238765904430227589),(809,1135039063399170220),(810,138554371768461),(815,9003002016996808245361),(816,1026913084487114780),(818,115465919339359775612452942),(821,583945313115939300434293363241300890009604),(822,7584145432),(823,1080995317578129614),(824,140754200223957),(825,138555177050236),(827,479138344104290253687573984152316280881156),(828,188022595969046),(831,945889561694426729069674815510),(841,563009332753899549),(843,125908377288852),(866,633901772974235567991572135976),(873,1026938370368651305),(874,1026937274548232276),(878,981897982156013608),(879,1711436585125765173),(880,210014103625815),(885,623996137740767002339090776239),(890,1711436585126035516),(892,940872212773663045762414903324),(893,1026943867926872105),(894,1121523315238043798),(896,131956832239657),(898,74357203016031898994720918),(901,1153060608667254972),(903,1387155418501259289),(904,9445818456957900816520),(909,139103724937421),(912,968387732626989209),(914,1139543211977121952),(918,1085494518219399334),(922,1751936540138848260),(923,76168156365348616037376025),(924,1769950938648330244),(925,1787965337157812228),(926,1035951067181613097),(927,1531277205459083284),(928,1823994134176776196),(929,1842008532686258180),(930,1724931989905834064),(931,15385147558008749203476),(932,1396172512890789910),(933,1769972931565568044),(934,3579060201952221798408),(935,3547445),(936,9002970478057132163219),(937,1121517267924459716),(940,81304430810679363213336642),(943,3481873),(944,3547409),(945,10330559509787811454981),(948,3449113),(950,3514649),(951,3547417),(954,3350811),(957,123709689479301),(958,3547421),(959,14094852763866106617878),(960,3514655),(961,549492487027417117),(962,3468379744108309454855),(964,3318049),(966,3252517),(968,15385147574503235821645),(969,4612172460519632592976),(971,37783433354946641343520793),(972,3547433),(973,2150173130585465956269840052797468),(974,14499618272979467206722),(975,1783483730447679532),(976,10330361342607443001351),(977,1819512527466643500),(978,1842030525603495980),(979,14942340130748496445506),(981,1139537711398584407),(983,29319919505397767626555414),(984,1026938374059860054),(987,1026913081601351720),(988,15790975927630359339028),(990,3449143),(991,117658347577367),(993,3547447),(994,12986944728737727643665),(995,5192923325414011220622115417260184),(997,13023815693936053395461),(998,67101729398244386517762198),(999,3689691126247949647876),(1000,3252551),(1001,106389641527148872808505361),(1002,170427859460137),(1003,8376937254509023636203131195768838),(1004,8302016733900568805522),(1005,218259904036963),(1006,138554573168781),(1007,14610298737421724516418),(1008,1878068121400131634),(1009,1135039063399170237),(1010,1153054009650970799),(1011,6896281739058667973788143892611076),(1012,756685010740740136),(1014,1878051627853299732),(1015,1108012517094359175),(1016,67102393593621030745907350),(1018,67103463518288104782012558),(1020,1108007568553975958),(1021,1035911484762562584),(1022,14020088513050473570349),(1024,981900731069595794),(1025,3579082729298824790038),(1026,76473450277056119081025696),(1028,1261025489527685125),(1031,127008023117960),(1033,3514721),(1034,1135026966690889852),(1036,131951194325124),(1038,1035908187637710950),(1039,3416421),(1040,3449189),(1041,1121518367436087446),(1042,1080987620459790493),(1043,125908377272518),(1044,56497869158021764166160151371535556628),(1046,277331515939669825596911108140),(1047,65799077966111156447896891583153815584),(1049,123627313031444986157334553),(1050,131957302001805),(1051,2271904730338006202848682145497134),(1052,1008926177124515936),(1054,1031444175731146949),(1055,1085493418707820751),(1056,1085494519158989007),(1058,1860053722890649650),(1059,11363757328498919055401),(1060,1085494518890045575),(1061,125908377272456),(1062,1085493419378909320),(1063,136354073264332),(1064,72846267165503337654550681),(1065,4169428083100581437471),(1066,1400688211173105726),(1068,1031445275242373253),(1069,68725315641375),(1074,103065538317132801738752078),(1075,103915527094429),(1080,53331682910233),(1082,633901773896676373164203933900),(1084,3910993503941543952412),(1085,127007553347720),(1086,77380587588826834210037908),(1087,210560033742873),(1096,1585381974309847072),(1099,1153058409308414120),(1100,7933032305682778603656),(1101,68725181423645),(1113,136904701649111),(1114,3468379719917845553172),(1117,7933032305682778628231),(1118,3210012724991264808980),(1128,56497869158019043824780075127055523860),(1130,1099010815733571789),(1131,12986944727638752878617),(1132,3121461),(1143,9445818463007295275182),(1144,29319845686869884097708052),(1146,8523395679379462021252),(1147,139104395829405),(1149,169877902245910),(1151,3579051200253008257049),(1152,125359158239381),(1154,1121517267924459668),(1156,125908847075538),(1157,27808430103891370167156756),(1159,1116972981131706408),(1160,1966243),(1161,1108003719121903763),(1163,47834259046431),(1164,1720443783642538031),(1165,1121518367436087494),(1167,127008023093384),(1174,262463237744553761984097738756),(1178,125908847091925),(1179,7563885733583007129735),(1180,76171514195260164309352596),(1182,76171514123198172359172303),(1183,1153054010858676335),(1186,950348592085876873),(1187,123160269267102),(1188,75263823593770421912248452),(1189,3468379745757778223129),(1190,1108007568822427798),(1191,4612100396326377136148),(1192,1139543212245557396),(1193,102266460979345),(1194,8449559153044570308740),(1195,1396149972902338585),(1197,210013231210558),(1199,123314603042287727034376258),(1201,563003285574238233),(1203,122060220711091),(1205,136349240836228),(1206,9003042556543501910152),(1207,1135033558256984105),(1213,981901280825409620),(1228,210022760947806),(1234,1860038328989302809),(1239,1540284404713701401),(1246,810733705035423879),(1247,1396172514904227881),(1251,2892057),(1253,309514329740841444447195701270),(1254,210015110283326),(1256,1540282755446382614),(1257,210013029818430),(1258,28412966809682178847457300),(1261,3383639),(1262,3383607),(1263,4612122919274463871008),(1264,2287634973514098982932),(1265,3136225744846726570006),(1266,210015110307871),(1267,3416445),(1268,37783433305411993446514748),(1270,37783433354953239219109920),(1271,37783433323428041827393568),(1272,131401304367238),(1273,10330613578271906013204),(1274,1720443784716410942),(1275,544759509646406076895413289100),(1277,1585320401322631193),(1278,1720545488266321942),(1279,9445872497405590012092),(1280,1153045214095081631),(1281,8302003224201131188381),(1283,13429734148748914294845),(1284,170428463489046),(1285,1396163717401845791),(1286,1531274456680013844),(1287,3383679),(1288,4612122919272450531357),(1289,73751411787513494880026761),(1290,56826191963905616159858828),(1291,1121527164602958022),(1292,136350045757525),(1293,1098995421160833157),(1294,117112082702469),(1295,11363757328498918924313),(1298,123709353599109),(1299,1153060609405583580),(1300,105014904504479),(1301,3468402264857574031380),(1302,136350247157790),(1303,2531613),(1304,3449175),(1305,1253416),(1306,1153054010859307228),(1307,963862685744357416),(1308,36876406926330942429200416),(1309,140754468937974),(1310,140754200477909),(1311,3449141),(1312,15348127970173423058976),(1313,2548021),(1314,3416405),(1315,29319919527918515348176916),(1316,42540427918933106049779630492586836124),(1317,127008023134358),(1318,327704),(1319,210015110414430),(1321,3449173),(1322,1866192158128120523177374324523020),(1323,1139543211976663193),(1324,1085491219550281888),(1325,10330613552982870097937),(1326,16980582631),(1327,1720545488266321945),(1328,1099002018432434381),(1329,210015110414398),(1331,132506252263560),(1334,1153054010859290784),(1335,1387155418031357977),(1336,9224371956382870790301),(1337,9445872508951536042172),(1338,16980549716),(1339,262470492037476332793191841836),(1340,16980549684),(1341,968383332164452484),(1343,1153060609606779061),(1344,75264487748622920126726342),(1345,1139531666433941652),(1347,1139531116677685405),(1348,29319661219429147002175496),(1349,340322912878049595222002457726033773895814),(1350,8523395679381877997718),(1352,4612122896731656658969),(1353,75264081897717705106325636),(1354,3416373),(1355,1153060607593439420),(1356,3763487110841554223108),(1357,2793781),(1359,1108003719927292039),(1360,117111746961555),(1361,3514709),(1362,7932901679850289528979),(1363,210013029646387),(1364,1035944470111748137),(1365,968373436358566035),(1366,9298240002965606924421),(1369,14094352912690812010558),(1370,1153054011731746985),(1372,37783433305389451108917273),(1373,563003283292266521),(1374,1391681012522254396),(1375,1711436584387518493),(1376,62870636653085369849487502),(1377,117111746961556),(1378,1878068121400131637),(1379,4612122915425703395350),(1380,66196547657539709675143308),(1382,554661822473859659052858130574),(1383,604181237950387025266886254740),(1384,125909249728676),(1385,1139528917520195737),(1388,1540284404713799750),(1389,113260906021007),(1390,841892317581220102634742194196),(1391,68725315903519),(1393,3137847),(1394,549490835746865190),(1395,37783433377471237355864141),(1396,1261083214357930006),(1397,76171329727819428086251716),(1400,169328817643556),(1401,32040297760945562395926534),(1402,309519165997544756919495245870),(1403,33854018585804027250196524),(1404,170428463489062),(1406,1878069769794920477),(1407,3579082729299630088217),(1409,563003283091013663),(1410,3514711),(1413,1153045213557809305),(1414,1711436585461653596),(1415,12544222866021097578525),(1417,140754200461543),(1418,140754200477925),(1419,1724926490199891999),(1420,1117016417612955807),(1424,77380550699847784177729740),(1425,3468379744108309430294),(1427,114362498097287),(1428,3210116313280856506393),(1429,34155733495824480477544465),(1433,4949474988139360190908788021829652),(1434,114860497212360430753120276),(1435,1860034479557951510),(1437,136351925542928),(1438,1121526064957112516),(1439,1387164214594281513),(1440,1085494519158710445),(1441,10330613552982870114321),(1442,117658348167263),(1444,14942340134597927993410),(1445,37783433354950489835978772),(1446,1711436585126035539),(1447,15200680126069894455316),(1448,1711436584052219964),(1449,15385147560759206117436),(1450,9039904516195934159002),(1451,2213847997219260776468),(1453,382835107532365849),(1454,436895896656142361),(1456,36875853429412795251048468),(1457,154484739457046),(1458,1031448573777354889),(1459,11437445230549153341465),(1461,67102393472023290916814995),(1462,170426852696089),(1465,1012719580152844817852717539348),(1467,140754200355045),(1468,463918595878305799),(1469,12987070831177568067609),(1470,3210102802481169088534),(1471,125908376821907),(1472,8191075032088595030158),(1473,27808430166941764950343700),(1474,1031448573777313925),(1475,9445746390018416697501),(1477,1026937270857007145),(1478,66498779238544706425299091),(1479,14020088513050473963612),(1480,1400637077976170516),(1481,8302025743298779676831),(1483,29319919527918515213860884),(1486,1008928926910234782),(1487,7637744766371566289032),(1488,12544348967910376710169),(1489,11363433067675876753413),(1490,8449599695888791535749),(1491,12544348966810663755801),(1493,1040455223410835663),(1494,1108009218089869510),(1495,11363649242107861958661),(1496,1026943871617998944),(1497,136355616866513),(1499,14610298741271156064322),(1500,1153045213960839328),(1501,1153060607928934560),(1502,9445818456958974943392),(1503,1121528813736173783),(1504,9445746396066401747101),(1505,436899197338763296),(1506,114860939934234693262360653),(1507,69218862436280206116585609),(1508,75564874335441879278280861),(1509,62871448287302216013889668),(1511,9445872513900143747260),(1514,1013430327111630998),(1515,1085455481798008967),(1517,66497856797758229383905413),(1518,1139534415078768836),(1519,1099010815599329485),(1520,139100905914530),(1521,1108009217821393103),(1522,136354877808681),(1523,139103590449315),(1524,170428463259667),(1525,9261364533069014925476),(1526,84632482110379185909473302),(1527,136354743590953),(1528,1585320401255964704),(1531,1013428127954018461),(1532,1108018014988132518),(1533,210014103674911),(1534,936862535100989575),(1535,139102516822221),(1537,1117015317564457119),(1538,168797668150216573936684183442075429158916),(1539,11363649242107862032389),(1540,7674638256169058181253),(1541,8449568151446926557316),(1542,65893984233300869403254917),(1543,53199119357155448965939336),(1544,6198808653876867432469),(1545,12987016787981436035104),(1546,3137817),(1547,194070111043606),(1548,12987070831176964505632),(1549,1711436585461653564),(1550,1121517267790217412),(1551,11474018942780788867080),(1553,12987070831177568526368),(1554,1117010915759415428),(1555,9187478468785342161058),(1556,1013431975707672733),(1557,25636462686),(1558,25636356155),(1559,130857387704535),(1560,9003002018100078477460),(1561,14094897806459651350560),(1562,12987070831176427241489),(1564,127008023158934),(1565,34155733495824480477560849),(1566,250093206342352544623625445398),(1568,1720442134375030846),(1569,25636487227),(1571,170427859329049),(1572,981902929958592674),(1573,2271899778577775274351287710793772),(1574,139102919499972),(1576,1589788262325731336),(1577,132503634845858),(1578,74961075454362628134158481),(1579,77378263010813479612579997),(1580,9445818437715709124753),(1582,170982246170686),(1583,1139547059999326365),(1585,129660762420795607546511374),(1586,9150553446643297149060),(1591,7859209291242790887558),(1592,118211795656837),(1594,66195625320336024197562508),(1595,1108003719927685279),(1596,140754200354951),(1597,9076838540037124849798),(1599,1026937277233332422),(1602,9445746396065931976861),(1603,117111143178387),(1604,29319919527918515347783700),(1605,936857587298787463),(1606,8523395679379461947524),(1607,4501501003276764282912),(1608,37783101291041914310328352),(1610,1153045214430683343),(1612,131957436063918),(1613,14647097636781151133702),(1615,421967749342159459622477478531062644752388),(1616,7674638256168252850309),(1617,12544240884268098854917),(1618,1153045214095073440),(1619,1153045213557817503),(1620,66800826099900788803485832),(1621,1035950524204638342),(1622,1121513419298078868),(1623,1139534415078654100),(1624,9445872513900143747292),(1625,13023838211936069525533),(1626,29319919527919614859411478),(1627,37782510954692559136620573),(1628,57430433512784046031290513),(1629,7342560826347343609896),(1630,131957436039359),(1631,33249039131141550303870998),(1632,309514329740872988338164072470),(1633,9335178527112722612397),(1635,1013430876330262687),(1636,720662262310944901),(1638,1108003720128938134),(1640,12544200348022960726041),(1642,127008023118020),(1645,1099004217925476562),(1646,1153054011597529264),(1648,4612122917624860639254),(1649,132506252460185),(1650,1540278906820018201),(1651,169328817643540),(1652,18135842874288826065534996),(1653,959381083127947397),(1654,120960574529669),(1655,609138438938087789090121859094),(1656,1013431976714281105),(1657,1098999269653364869),(1658,1121517267790217349),(1659,53500944979185885357678734),(1660,124809201172684),(1661,2535563671855448907461402672087084),(1662,8892344075504718577821),(1663,131957436039345),(1664,10330568523584135995417),(1665,1878069770667573301),(1666,12544222866020157857817),(1667,77380144821931418901315753),(1668,25692699239116721896062996),(1669,1013430876867518624),(1670,1116980129031184516),(1671,1153060608063275196),(1672,130857387729111),(1673,32039854985043497655459884),(1674,139102651064525),(1675,12987016787982039588881),(1676,1585320401323090000),(1677,557140121105158535093331165341),(1678,1531274456545263635),(1679,66498188942734347585355909),(1681,1153060609606721693),(1684,633901773675297423283573186764),(1685,113812607926407),(1686,1031448024021835924),(1687,127008962683044),(1688,129757741752484),(1689,28412044382406501225152534),(1690,4612181467719021535264),(1691,66497856775238581711192197),(1692,139104933036257),(1693,1139543212715376797),(1695,132506252443807),(1696,123709689569415),(1698,1860038328989499417),(1700,1387177410411536413),(1701,132505044287624),(1702,56825601668094157741260933),(1703,74357940935342691024519315),(1704,74357129229057803179778183),(1705,1121530463808921815),(1706,127006747459719),(1707,136355549855972),(1708,77380144848943670346965168),(1709,67103020796430335752716423),(1710,123709487833223),(1711,15385579921719079870565),(1713,125908847075476),(1714,1153045214430625945),(1715,1098999269652930707),(1717,125908376780947),(1719,1589788262325731348),(1722,130857387614374),(1723,1153045214564843673),(1724,1116979029519540358),(1726,3579060196456140087321),(1727,139104932995287),(1728,1932061834005872648),(1729,1720443784515035223),(1730,238047623168022),(1731,125908511531156),(1732,981902930092851399),(1733,67077121941551),(1734,3579060207449779937300),(1736,1860038328989302806),(1737,9076798001593970114583),(1738,1540278906014343187),(1740,1031445275242807444),(1741,136905574195431),(1742,9445818456959444811936),(1743,76171329727819428086292676),(1745,132506252386461),(1746,1108005919286091926),(1747,170430141087763),(1748,15385147574503101579341),(1749,136353803935839),(1750,1116978477884252253),(1752,77380144799411770892746909),(1753,122060220211335),(1754,127008694296791),(1756,1031448574247477381),(1757,262472003526792244406432153644),(1758,1022438075987951764),(1759,1585320401457225760),(1760,1035945569623392297),(1762,8412679160296561352741),(1763,72846488530926476014780590),(1764,1085498366040055973),(1765,19948751844240868136501252),(1766,1139547059931316254),(1767,9445872508951535943856),(1768,9335169511109052080153),(1769,2292174757820739162940198124306436),(1770,11363649242107862130708),(1771,1387164214124421140),(1773,954848886466486293),(1775,120960574496901),(1776,990909029970133125),(1778,1396163717401845785),(1779,1540278906819698713),(1780,1108016365720846471),(1782,2251609936497299083896645445173292),(1783,74357461301979076927676551),(1784,1396172513494868009),(1785,63473172402018691619650015179443634207),(1787,10330361345906179227665),(1788,28412966877232324765974536),(1790,132506252443793),(1792,126045163959114853190877234),(1793,136354743509033),(1794,594280438199043157025853948038),(1795,66498779238544706290983045),(1796,8117414157133615939717),(1799,999917328065093785),(1800,15089828501747556081668),(1802,1720443784716410974),(1803,10330613578272711319569),(1804,1787976885251268612),(1805,8191250673024489439367),(1806,1335320),(1807,1080963426908545158),(1809,77378189223836085262745759),(1810,15089819494548301324294),(1811,1085494518890553540),(1813,1139543212245614780),(1814,1139547059999383758),(1815,1139528367697362984),(1816,59847953106111429574983815),(1817,1139548711078764750),(1818,14905446626656480772125),(1819,119688268305299409180672066),(1820,1139543212245418148),(1821,515036255277603405470345863208),(1822,1860113646207295513),(1823,9150544413602230616196),(1824,41543364945224170936768836971429052596),(1825,4503165401820218841489587874013326),(1826,12027628455864977121286),(1827,269902968419197943425664540733),(1828,125909182669013),(1832,114859316620751259287593005),(1835,10330320810210796642311),(1836,6420241645857945133211),(1838,9039760383413524357277),(1839,713087618361816311629506379800),(1841,1720442135448633391),(1842,11363685274753373192237),(1844,8707894651365021622478),(1845,1116978479696093205),(1846,981899629007347752),(1847,5829873772402676318229),(1849,1117016417478754461),(1851,1116971878934913049),(1852,74961075454363176883257360),(1853,6308091860250353609142682482032660),(1855,114362498211975),(1856,1261083213888143380),(1857,1153045214430617753),(1858,34155954870289456265691158),(1860,633893310309017318452102807713),(1861,67102393472023290916790414),(1863,1720442132025958439),(1864,1117023562760503398),(1865,132506520756388),(1866,8265145769249046364316),(1867,227806659927573427674333478929),(1868,1932119558366347284),(1869,1035945575193837702),(1870,1153045214564942031),(1871,2150183032292206961375767458684948),(1872,6641530511650326749316),(1873,1117016417277452494),(1874,76171329727819427079618756),(1875,135805055565988),(1876,4612194978517433884692),(1877,12987016787981905371153),(1878,9445818456958840709280),(1879,1153045214564942029),(1880,1135030266232430748),(1882,3579082729299831341076),(1884,5756068766866458976280),(1885,1540353673946374166),(1886,9003074083390563582116),(1887,7637744768021773295752),(1889,8276094662233603991441753449431069),(1890,1720437186975457367),(1891,15089733919008555704326),(1892,1031441426616467592),(1893,136904633532440),(1895,120960574726291),(1897,15369674915),(1898,13960249479),(1899,3468379728164182761491),(1900,132505782591621),(1901,114362364010661),(1902,1720513053948624943),(1903,6678514081137148731528),(1905,140754200355029),(1906,4612077878327770497053),(1907,1139528917520195732),(1908,134705074331846),(1909,102770058275970783923052564),(1910,10330559516384881221654),(1911,1085493967792218277),(1916,9113547359708362563741),(1917,37783433354946639397535773),(1918,8302016736099391078512),(1920,139103322169497),(1921,14942245541958624911366),(1922,999917328736501895),(1923,63140865403075485556377005533702864942),(1924,9076879075184429613254),(1925,80273342496881),(1926,990909030104334517),(1927,139104865665236),(1929,76171329727819428086202564),(1931,41875631369448579203028976807133380773),(1932,1720443784716337231),(1933,1098995421160874117),(1934,3210116313280722411545),(1935,1387155418501259293),(1939,1108009218089869462),(1942,8302034749398522790045),(1943,373821311207809031),(1944,73752555629771149290963079),(1945,76171514226791410088812757),(1946,76171329727819428086251653),(1947,1026942225304125638),(1948,20771479621279251839931340023090495532),(1949,132504910069896),(1950,132505447014536),(1952,1117016417478811854),(1953,67102393593621030745907342),(1955,132506252435609),(1957,72543150154257864512987270),(1958,1085494519159070935),(1959,107599010140682713744048164),(1960,1099004218327728261),(1961,66497856833787026402918545),(1963,945889556972060246200029601814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693846 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x307427883471a9d 0x23821a3c4d90d9a 0x2d1416c83d58c06 0x7a407186ea8803) (w 0xbd42008187159a 0x12c36682eb0b5e 0x297413184d90576 0xb8c540835f1762)) (q (w 0x366c1b183c707ae 0x5414e82d3068e 0x38e58986cd00a6 0x33d20c3c0531761) (w 0x98a14ec4d10a3e 0x8ec566829d0802 0xbac2d782a505ea 0x106c1f38153030e))) (q (q (w 0x244415e8f0906be 0xd8c1e383d705c6 0xccc02581571b36 0x1b340298a5d0576) (w 0x31ea071c0e31626 0x285c1b18483080a 0x38e36680e30826 0x16bc1b18c7918f5)) (q (w 0x285c366861105de 0x1af450b8c7f0906 0x9ca0a9c05301c6 0x58c6ea82d7008e) (w 0x1f0c3b7874f1412 0x2df41c483850ffe 0x3f42618f1d09fa 0x265c4c989730272)))) (q (q (q (w 0xe52023c3211306 0xf430e818786c6 0x11c19d89750477 0x102420b8a5d04c6) (w 0x17ec02582bb00a6 0x8ee11d8984808f 0x54c20b8263008e 0x12c15d80e30d7a)) (q (w 0xaea023c05314ba 0x2974131804b0476 0x1bec19d8b8a81c7 0x54e02582bb007a) (w 0x98c15d81870095 0x2974131815314ba 0x237a071c05301c6 0x185441c85ab05b2))) (q (q (w 0x15fc52e82bb0096 0x16ac16c88da82a7 0xaec025898112f6 0x10ca0c3c57f14ba) (w 0x205c1f6876f1d02 0x1cda11dc5bf172e 0x8ec29e88150b56 0x12040a9818701fa)) (q (w 0x31fc093857f0926 0x38c20b8a4b0a0a 0x297402582bb0d9a 0x54e02386b100a6) (w 0x1f0c0ec886f1565 0x311c1de80d907ca 0x23a4482875319e6 0xaec02585ab0a3a))))) (q (q (q (q (w 0x1b34282857f14ba 0x76630e803c830f 0x10d4146829d9266 0x205424584810b6a) (w 0x292c52e89ab030e 0x61e36684170a0a 0x13bc3dd8d5f0079 0x99c48988e106a6)) (q (w 0x16d40a786db05b2 0x112463b848b08be 0x12c15d832102ae 0x14142bf8a4b024e) (w 0xf2152c6cd082e 0xb6447083630c06 0x61c1528cf90b56 0x1b3420b85050afe))) (q (q (w 0x1ac411e804b0576 0x24ac13941878d3a 0xd4c7288dd50dbe 0x1f0c3a789e70c62) (w 0x31443788690502 0x293c167803d079a 0x326425f836319fe 0x10d42da86810cae)) (q (w 0x14402e805703ae 0xc842fd812702a2 0x10402981871626 0x484074857f0836) (w 0x1ac467c851d09de 0x14023869d02a6 0xccc006804b02ae 0xbd40f141d78576)))) (q (q (q (w 0x16d41e383d70b5e 0xf5c0f142738836 0x99c02c8ae50766 0xc8436d85b104e6) (w 0x149c0eb857f0576 0x54c0c3869d1626 0x75e0238cf900a6 0x78e4c28f4f1319)) (q (w 0xb644398c3b11a5 0x7ac03a87bf168a 0x16d413e82f500c6 0x7ac1ea40638836) (w 0x18c1338059071e 0xf41e383d71762 0x61c5898d9b06c6 0xaec0a9804b00a6))) (q (q (w 0x1660eb80470d3a 0x14a465e83d703d1 0x10d42da81210d02 0x14402e805714e2) (w 0x106c0eb805902a2 0xccc0ab800d000a 0x2c4c355804b0576 0x14c0a981870d3a)) (q (w 0x198202cc04719f2 0x12c15d83211572 0xd8c5d880638db6 0x197a0a8c053007a) (w 0x16401e81510ab6 0x11c0a9869d19f2 0x20846e281e280b3 0x54642b885d1c7a)))))) (q (q (q (q (q (w 0x27ec441807111c1 0x38f42c4880b1a2e 0x2ec40a88b0d130a 0x176402582bb06c6) (w 0x14bc33a8053030e 0x43465683ed0cbe 0x8f434e836b088e 0x11c358815300b2)) (q (w 0x237c2ce82d880e3 0xaec02584011306 0x14c0238153030e 0x120473f85b482a3) (w 0x54405a81eb0916 0x117c1b183c707ae 0x11c34e8b1300e2 0x1c602c84130892))) (q (q (w 0xf1c1eb83c302a1 0x48406c80db06c6 0x1c4758837d19e6 0x55c02c8449007a) (w 0x297415d83330096 0x11c34e8b130d62 0xd8c14e404782a6 0x297402389ab14ba)) (q (w 0x49c74c404780a6 0x29bc37e891f0f6a 0xaec4c0826301fa 0x335202cca5d0096) (w 0x1c61fa875308c2 0x222c49b856d0cbd 0x30f461d88e9119e 0x264409c85890c56)))) (q (q (q (w 0x1af477183d700e2 0xc84499824700b2 0x297430a804b0576 0x29744d58363007a) (w 0x1fba02cc04700a6 0x15b4275865f0d62 0x764492415187ea 0x54e1b180531326)) (q (w 0x38c35e815100c5 0xd8c02380530d9a 0x14e02c8153007a 0x116c45f85230475) (w 0xac249846103a6 0x2ae42218031005a 0x15fc2d986db0296 0x1c41e6812700a2))) (q (q (w 0x225c37e891f06c2 0x19d44888053082e 0xc8419986cd007a 0x1114220804b0576) (w 0x54c1b18059008e 0x114c22a86d28057 0x32f41ec40478b72 0x3c74677838119fe)) (q (w 0x14e09c83210986 0x1b5202cc4ad0579 0xaec02387b100a6 0x22cc52e86730096) (w 0xf433a8ee316ee 0x31e463d84130812 0x2c4c34e86cd06c6 0x344a015c02b0e5e))))) (q (q (q (q (w 0xae40b040478cb6 0x14e6b78c188097 0x18e52d89c71d55 0x31d2038c1f716b5) (w 0x236467340e3841a 0x3d41c581518de2 0xe2473286f082a7 0x74e60d89a0830f)) (q (w 0x75e4848bff10e9 0x359a0ecc6750079 0x2af450f41e38ac6 0x215211dc54b0716) (w 0x1f6211ecc47077a 0x3924484843709a6 0x3b6c749427387f6 0x265213ec4af07ee))) (q (q (w 0x1241ba42818c2e 0xac4da89770d72 0x1b0c54584ee853b 0x622152c6e50ab2) (w 0x5da0c4c4d50b56 0xd9444a42b98742 0x5dc1908ab885a7 0x1b3c58a87b685d7)) (q (w 0x24bc397802b1252 0x386c21142ef83b2 0x22545228ba6868f 0x13c4fa812510d2) (w 0x24a40f381e50766 0x22dc0ec892f0056 0x1400689210986 0x22546088e96824b)))) (q (q (q (w 0x22dc0928127028a 0x3a5a092c9210986 0x29340a2c4c301ee 0x248c09282f1024e) (w 0x22dc43b852105de 0x209425c86dd1266 0x175429784610d8a 0x86c65381d90ba2)) (q (w 0xaea092c9210e5e 0x2e1c43488b715fa 0x1b7449984ad1c2a 0x15fc2d385a31c5e) (w 0xac4948921024a 0x86c65381d9125e 0x2ee436e41258e5e 0x86c6538125053e))) (q (q (w 0x133c5f141258e5e 0x111469442f18d9e 0x1cbc315837886bf 0xd8626d812511a6) (w 0x12a443b81f702c1 0x1b640378eae83ef 0x7dc36e85650e12 0x1db4437870f0702)) (q (w 0x1eec3e087c3152a 0xe9c098895701fa 0x3c040d18895077a 0x1cbc49986b91c5e) (w 0xd84490812511a6 0x24bc01589290cb2 0x2b7c469406f83b2 0x1bc1b08921024a))))))) (q (q (q (q (q (q (w 0x3852037c2ef1246 0x257c1ae41258e8a 0x2d2c37784c510be 0x13140dc41a38a7a) (w 0x494434895f148a 0x68c31b8b491c2a 0x1e8c3a587a90602 0x196436d8d8b0f4a)) (q (w 0xac494892b123a 0xe141c480fd0a7a 0x24940ec892f0622 0xefc5e441a380de) (w 0xaea0fbc3a10656 0x1bc49282030346 0x204c60941a3949a 0x16342c18a770b02))) (q (q (w 0x196436d8c8f1b16 0xc441c483850a7a 0x68c526835b02ee 0xac494892b123a) (w 0x764497806f124a 0x7a40da81ae8347 0x7a615383d8835f 0xf244a98ef90dad)) (q (w 0x23b443b80b103d2 0x156c2b686dd0d7a 0xb4a0f4c1a31242 0xa9e03789250406) (w 0xbbe45b81ff1499 0x7bc037892503d2 0x7e416941e9854e 0x28da180c06f124a)))) (q (q (q (w 0x24a424981250ce2 0x14bc492892f0056 0x2b0405886dc86bb 0xb4a1b0c56d0ab6) (w 0x254c1b088b703fe 0xd740f483bf1452 0xa9c43b830111a6 0x764037892511da)) (q (w 0xf1c0f781a31242 0x46c65d8ca883d3 0x249c49c8827021a 0x21a424989e7171e) (w 0x248c51b8d83024a 0xac49486590dda 0x15b429786db125e 0x24f42d681ae8603))) (q (q (w 0x1b7443b80b10602 0x23b42b6855b054e 0x1bb4037892503b2 0x7a40f781a31242) (w 0x6be037892505de 0x6bc46981f91499 0x1eda0d7c06f124a 0x24a43768ac31272)) (q (w 0x1eda0f4c92f0056 0x24a40d1892107f6 0xa9e0ec892f0056 0x102403a8e6d085d) (w 0x248c51b84c10c66 0xa9c3a98f3109d6 0x7a408d811d0fd2 0x29340ab820310ee))))) (q (q (q (q (w 0x249401589291ace 0x1af40ec892f00de 0x6bc36d81a31242 0x6be037892505de) (w 0x22547858c7105d5 0xf6c46981470296 0x164441186cf099e 0x1514647857f146e)) (q (w 0x24a432c8925116e 0x246a153c6db0056 0x323c2bf8a371892 0x23b4297856d0ab6) (w 0xac4948659124a 0x24840d782a70db6 0x764497806f0346 0x248c2b8876485d7))) (q (q (w 0xbbe093814d02c2 0x21dc0558cf71c75 0x28dc51c8493093a 0x24bc015892911da) (w 0xc06037892503b2 0xc0436784cf153d 0xac494865905de 0x44c44a80e90db6)) (q (w 0x24940f4811b0fd2 0x6bc15382eb1ace 0x1af40ec892f00de 0x234a175c1a31242) (w 0x22540bb82eb017e 0xa9c0f48113023a 0x24940d18921035e 0x68e0ec892f00de)))) (q (q (q (w 0x2fea0d7c55906bd 0x1c8c29541e990fe 0xbae0d18933054f 0x1ae462683fb06bd) (w 0x22dc6be8a4c85df 0xfd44ff83810752 0x7642b582ef0dba 0xd6c0bb806f124a)) (q (w 0xbac71789230e46 0x24ca177c1a31266 0x336c43a43019476 0x1ae418086a30d4e) (w 0x1a4464743019266 0x4e40ff8cbe86b7 0x305c3e9435d8b12 0xb4a1b0c3bd06bf))) (q (q (w 0x14bc2b788b706ba 0x76449786590602 0x24a4391806f124a 0xbac4918e2f0056) (w 0xbbc22081a31266 0x68e0898ac280df 0x1c82169c17f0785 0x344c4e642eb8822)) (q (w 0xc0635080e685df 0x77c56483a5013d 0x24c21aec445041a 0x104445d436b80de) (w 0xde66da877a86eb 0x5da1bec0fd11a1 0x4740bb438f97ee 0x1dbc09c8164823b)))))) (q (q (q (q (q (w 0xcb40bb4165902e 0xe5634d8bea865b 0x30e21bbc72706ed 0x218c59a43a18292) (w 0x1df40d043bf8fe6 0x5da1eac54b077e 0xd2c0bb43ab8756 0xf5e50a81768697)) (q (w 0x5da090c3330241 0x42c0bb41198232 0x43e08781768217 0x5da08fc11f02ed) (w 0x1afc0bb43498692 0x109636581768803 0x5da213c6c902ed 0xd140bb44459426))) (q (q (w 0xcae1958176868b 0x5da1ccc39902ed 0x96c0bb425784ae 0x97612e817684b7) (w 0x5da12fc33304bd 0x45c0bb43af875e 0xe6e1cd8176822f 0x5da229caab02ed)) (q (w 0x29fc0bb4455943a 0x12fe199895488b7 0x5da26ccc7102ed 0xccc0b5451f98de) (w 0x6460c8817682d7 0x390201bc333006d 0xccc3e345238666 0x14ae1998a928a53)))) (q (q (q (w 0x3a822b8c3330f55 0x3b3c0bb45818666 0x16be1998f168b47 0x144a2d8cf0d02ed) (w 0x321c0bb45138666 0xb0e19982c28b67 0x3cc22ecce0502ed 0x387c0bb45eb8666)) (q (w 0x180e19989bc8bff 0x5da308c33310a1 0xccc5e3460b8c16 0x1a063a881768cc3) (w 0x5da199c3331815 0x7dc0bb469d9682 0x5de76f817683ef 0x1ade4bf802b12ed))) (q (q (w 0x1e8235dca19131d 0x177c7a846bf826a 0x1b2615681ba8d8b 0x1b2e2ad856d0579) (w 0xc841a987d51259 0x261c30d803c8d9b 0x1b4e1b189230056 0x2e8a36ac0f9193d)) (q (w 0xedc36646dd81f2 0x906122824115f2 0x1b3635b8049130d 0x1b7e03a8ceb12d5) (w 0xd2a02cc4a100b1 0x1bae37b823f0702 0xe6619583990695 0x2332107c20f1d15))))) (q (q (q (q (w 0x3a8c2eb46fb844e 0x1bf66528e731782 0x177c216841b0bb1 0x1ac434b47218b66) (w 0x10dc02a851f0bb2 0x3af228fc5b3085a 0xfc27887378fba 0x16cc4b5825d023e)) (q (w 0xb1e1638392807f 0x1d16249849d1cf1 0x12743a28cf71111 0x1f923a5c20d122a) (w 0x11141cd86ff060a 0x245421a890f065a 0xd7c30943059262 0xa418289c1086a))) (q (q (w 0xc1609883bd0a5e 0xe1c02180a31b95 0x301c19e815d039e 0x2a543b687811baa) (w 0x34cc3dd87c102ea 0xc1419080f5188e 0x120453a84f107fa 0xef409885791892)) (q (w 0x26ec4738947173a 0x133c26d891512d2 0x7fc2dc851d0afe 0x263c6c389a9119a) (w 0x271455d84248087 0x10c6018d15031e 0x10e466898f099e 0x13644b584190859)))) (q (q (q (w 0x11844e28abb021e 0x5d6274898f1a2a 0x26cc3b289dd16cd 0x243c0288c3902ba) (w 0x1940988915088e 0x43c60f8c46831f 0x4c4032802d031e 0x239c240842f077a)) (q (w 0x5d4601884f1892 0x263c48a80e909d2 0x10c087c1ff0a3a 0x11844274043919a) (w 0x33b471f41758a3a 0x180c01683e6831f 0x358c26987d9085a 0x392448483fb04e6))) (q (q (w 0xc163988a3484e7 0xd7e676810d0885 0xe6e6f08bad00b1 0x354a222c6171365) (w 0x20644b586ff8d7a 0x3bf433a82bc8ea3 0x241c61389b28f43 0x20723d4cdb50b42)) (q (w 0x1a6427780d91e0a 0x2eac5f184111bc2 0x133c28684a10b4a 0x1eac3d487a08f57) (w 0xfd460e89b28f53 0x20623d5c4cf0f52 0xe6c06c842f00a2 0x1eac7138c39082e)))))))) (q (q (q (q (q (q (q (w 0xfd41cf8a610d32 0xe6e26787a9095a 0x1ea620c8c8b1999 0x24d43d5c3031381) (w 0xfd42678c1d0736 0x42470e83e68f63 0x110a3dbc1571bbe 0x55c6ef81091c3a)) (q (w 0x311c69f88e68f7f 0xc8450f87ad13ba 0x2714456818f119a 0x1ec42d88c1d1a2a) (w 0x298434c87a90f7e 0xe7c25683f5099e 0x33cc5aa800a8f53 0x2f8c3fc858103a2))) (q (q (w 0x520e8c7a9099e 0x143428380131516 0x1a8c67985810242 0x1ec63d484cf0d32) (w 0x53c7938d890a15 0x14b2285cbe30bee 0x14340c5844d0b42 0x142c351814f07ca)) (q (w 0x14345ea80108317 0xc143d5444d8832 0x13ac0c5844d0a06 0x142c34c86cf19e6) (w 0x1ea41cd8935099e 0x16843d8894c8317 0x168c06c850d002a 0x25aa182c7a9001a)))) (q (q (q (w 0x133c34c86cf19e6 0x140e182818b1aba 0x13666ae84d90ea1 0x33d42e784b70f55) (w 0x140c26c812103a2 0x133c182818b0b4e 0x10ca0c5c39b126a 0x1edc1f28ccd02d2)) (q (w 0x377c3d484cf0bee 0x5a60ab8e1d0212 0x13ac1f281490899 0x42470e81690d32) (w 0x1ea426781571bbe 0x8f400b89c482d3 0x43467689c111ce 0xe3c3678d5d115a))) (q (q (w 0x299c1cd81690316 0x1ea420c844d00a2 0x43467686cf12d6 0x280a0e8c1690316) (w 0x17dc2858819096e 0x62c676810d03a2 0x5a63d484cf02d2 0x13b41fe890512d5)) (q (w 0x5a427786990bee 0x14b20c5c7a9099e 0x542d0894d01c2 0x1a6434d8be30316) (w 0x133c3d4816909de 0x239c0e689c481c3 0x5e20b4c8ad119a 0x34cc0e7871d05c2))))) (q (q (q (q (w 0x1b6c31e863b01a6 0x1bac2f640d3877a 0x1f820c5c9e7103e 0x37ca069c6db01a6) (w 0x2e4406983270db6 0x1f043e1878110de 0x1434093847309ee 0xef40f885db1376)) (q (w 0x146a069c63b0c7a 0x9bc0bc8a770b2e 0xd445b68695064e 0x62c31e863b01a6) (w 0x259c23980e509b6 0x3ba427883ed02d2 0x31242d284cf024e 0x50c45689bb0a5e))) (q (q (w 0x26a42ed8563119a 0x271436d80d91b0e 0x52c47383bd0ac2 0x154c00a82f10a1a) (w 0x34e00980e10abe 0x34c3b38ae914cd 0x23340f881271892 0x239c0a188ad0ac6)) (q (w 0x54178850d0296 0x4c070855f0aa6 0x545d582f11366 0x133c070855f0aa6) (w 0x2eac06c8d871aae 0x133c00a82f10a1a 0x34e070855f0aa6 0x185c4d483fb1e25)))) (q (q (q (w 0x15520b4cee91382 0x62e274842f1b66 0x2f8c35281691365 0x312417885a51756) (w 0x15842678911057a 0x5a6070855f0aa6 0x34c0a780510869 0x10442868169096e)) (q (w 0x62c50d8446829f 0x62e2088ee9099e 0x3840a78d5d122a 0x5a437f84b701a6) (w 0x38740c5414f8b4a 0x16940a78157083e 0x5a425b80d301c2 0x3842a9855f0f42))) (q (q (w 0x236c73784e681a7 0x12dc3988a0081c3 0x364433f84fe829f 0x25fa0b4ca0f13b6) (w 0x10046a9418b86ca 0x73e1d182a2839b 0x34420e8c0490509 0x2cec607426f8cde)) (q (w 0x3baa142c2a11112 0x8c2150ca95148a 0xb8622084490af6 0xbc603b814902e1) (w 0x97a01ac035013d 0x2cf46568039058a 0xc1635286a71d4e 0x17ca193c415104d)))))) (q (q (q (q (q (w 0x3b6421b438f84ae 0x263c0ab84dc8737 0x55c01e809a87cb 0xff608986968137) (w 0x2dfc76989451095 0x107e23085788803 0x11361c585450e8d 0x10cc231847f1001)) (q (w 0x1ac41fd86c70bde 0x2dfc769894509a2 0x2ff415e44018802 0xfec724855f1a82) (w 0x2dfc40c80771212 0x118e36384011e36 0x10bc2b5851d083d 0x52420c83750a0e))) (q (q (w 0x162c520437580ee 0x2714473844d03ea 0xd9426cc99d119a 0xf94074816d03ca) (w 0x15ac15e851d0a42 0x45c23f805f00b6 0x118c1ba852f0d2e 0x1b1c78d8b7f1032)) (q (w 0x118424983fb07fa 0x1dc21984011212 0x1b1c78d8b7f1032 0x1dc21b83fb0802) (w 0x3c6c1fd8b7f1032 0xf9a02fc4010d8e 0xdd621b842d00ee 0xfac21980870a55)))) (q (q (q (w 0x2dfc76983e712d6 0x100478d83fb022e 0x76402f44dd8d8e 0x5b41a384d889d3) (w 0x106427483e501d2 0x10cc28e85210ab2 0x137403b80111aaa 0x14bc34b83fd022e)) (q (w 0x12dc48484610926 0x100478d83750946 0x3b4c1fd8b7f0d8e 0x1904734405f80be) (w 0x80208bc57919f2 0x271446688890b12 0x5b625d8683147a 0x5b60b682931a61))) (q (q (w 0x2672100c6d3131d 0x19d4100816d0516 0x141c5b286a5096e 0x1a5c01680890b02) (w 0x45c268851d0ab2 0x118425b84bb0946 0x17c1fd8433085a 0x3454626811682db)) (q (w 0x341a145c83f07f6 0xb404443478e62 0x1754330822d0d2e 0x17c1fd8cab068e) (w 0xd1e398884d096e 0x20401686610d2d 0xa4412f437587f6 0x54e36d81528523))))) (q (q (q (q (w 0x19c445689c5119a 0x10dc2f9862f0d06 0x17c1fd802d0072 0x2aec46643fd9b0e) (w 0x22b44e2899d0803 0x17c76983fd1292 0x97a1fec0d31b0e 0xbc7498eef04fa)) (q (w 0x15e420f8e93086e 0x105c14583fd0a3a 0x9f60b683fb01a6 0xa2e21183471d61) (w 0x4ba1a3c27d02da 0x104c7a0899d03fe 0x14bc4e2838b068e 0x233402f88ad02da))) (q (q (w 0x1a221a3c27d131e 0x122474d8dc90522 0x38b401b8bb30072 0xd1c62689510c82) (w 0x17c456816d07f6 0xa2a01cc27d131e 0xfec01c8d2f1c72 0x28f201cc27d02da)) (q (w 0xfec1b1872b060a 0x190438f86848517 0x10a4244828b1d62 0xe40158e9b0846) (w 0xe61fd816d04fa 0x1e45ef884d0af1 0x1a5c4a883330d62 0xe400286030bd6)))) (q (q (q (w 0xe602f83fb0d8e 0x1ac42698db90241 0x1b1c01c84eb09da 0x4201cc05f07f6) (w 0xfa45ef80791a96 0x359c35884d1097e 0x1b1c76984eb10b2 0x14520b6c03907f6)) (q (w 0x200425f83e90946 0x9f61fd8ed309a6 0xa2e00884a30769 0x2b4425d82930111) (w 0xf9c1f58433085a 0x3b4c13e8697021a 0x15b42ad828b00be 0x2261fd803902da))) (q (q (w 0x156c04483750735 0xe61fd803902da 0x20041458191088d 0x2b0c34b82650d62) (w 0x16cc3638ed3023a 0x45a044c3fb0072 0xfa421685b1096e 0x3b4c1f38443088e)) (q (w 0x2241fd80390b66 0xa2c2578ed48113 0x6443588454822f 0xfec08b808882db) (w 0x17ca044c03902da 0xe434b81178692 0x99604484d107f6 0x8044e287931339))))))) (q (q (q (q (q (q (w 0x313472482650c5e 0xf6c76a84930a5e 0x3b4c0b6844b0d4a 0xe42d8851d0b66) (w 0x99604484d107f6 0x7fc2e489c713e5 0x80446688ad133a 0x1a0c08b420180be)) (q (w 0x3b5435282650dae 0x16cc769816d0896 0xe404484d10d2e 0x10ca08bc6c707f6) (w 0x2b420b6c4191b66 0x134434b81170692 0x200201cc0390112 0x2d5a044c4d309a2))) (q (q (w 0x3d5c02641178272 0x162409c89a5135e 0x27b2132ca0f13b6 0x2fb213ec6db0b12) (w 0x18fc40b84090ede 0x9b4748428b8b86 0x3d408b429184ce 0x6a2149c1ff0716)) (q (w 0x18ac47341a9878e 0xcce00f8e10860b 0x78c1a3ced512d5 0x1641fd86c7144a) (w 0x78e01c899d1c92 0xd5c4d9861b1261 0x3b4c090872106eb 0x1644e0805f07f6)))) (q (q (q (w 0x134c6dc80391c92 0x1b1c27584ed0d62 0xe6e0f1899d07f6 0xc5434b82c30e6d) (w 0x328401f8ca9018e 0xfec363800500fa 0x392402c8dd103de 0xe6c7a080b10072)) (q (w 0x239c0fe8889133a 0x22b40f188cd03e2 0x2e046b540c780be 0x31c05080751032) (w 0x157c7a08b190162 0x7f447388890736 0x1640f188cd03e2 0x22b401c899d1c92))) (q (q (w 0x35aa050c1ef00be 0x1b7c21740c7821a 0x2c462a81b5090e 0x24dc04441b5894a) (w 0x6d436584eb0cbe 0xfec3638ed3018e 0x22240f780391382 0x23340fc88e70406)) (q (w 0x17c45680a103fe 0x276c507877e8143 0x162c099828a836b 0x7f62ef8be483c7) (w 0x13cc2b6856f15d6 0x1f403a86131032 0x27041fd86c70176 0x78c4c740bb8072))))) (q (q (q (q (w 0x22b41fd810d1b0e 0x267429780a100be 0x314446b41e38ac6 0x22b46c3898f0266) (w 0x267429780a100be 0x18c487428b8ac6 0x78c14580e90236 0x27042978563133a)) (q (w 0x19402f88ad0072 0x12746c641e39112 0xfec08d83468587 0xd1e05d81e309e6) (w 0x27dc160803515a1 0x78c27983471b7a 0x110405d83fb0d8e 0x13b201ac8e70892))) (q (q (w 0x263a0f1c3fb0516 0x25ac0b6828b8586 0x31c0f180e90236 0xd402c8481133a) (w 0xe44e083fb11ce 0x2224032805f115a 0x13aa01ac4490176 0x12040f284bf0356)) (q (w 0x46c08e83fb0d8e 0x46c193896a8177 0x1274544416d821a 0x14405d816c83c7) (w 0x243c4b5827f016a 0xd601a810d0236 0x13b434b856f1d49 0xfec3638441006a)))) (q (q (q (w 0x144c15c40358072 0x11bc4b581c700f2 0x22456885ef005e 0xfec3638d991b7a) (w 0xe401a86cb09e6 0x137c2d78ad0805f 0x15401c83fb0d8e 0x13cc08d896b00f2)) (q (w 0x47401c80350d96 0x5ac5754051805e 0x4741fd86c700a2 0xbc08d896b00f2) (w 0xe401a86cb09e6 0xbc3588908805f 0xbe01c80350d96 0x263c099858b07c1))) (q (q (w 0x28402f88ad1b0e 0x270424e88e700ca 0x267411188890072 0xd6017820d044e) (w 0x3a40d989350515 0x26744738889006a 0xbc113820d0446 0x17c45680391382)) (q (w 0x271401b8be4805f 0x1940b38767089a 0x184a01ac8ad01ea 0x194050803503c6) (w 0x270401788cd01ea 0xd602f88ad0072 0x146061819b1d55 0xb1c18380af08d9)))))) (q (q (q (q (q (w 0x16ca02ac2170726 0x14205dc03507f6 0x1f4444849d05fe 0x1dac3af80bb1032) (w 0x150c082804109f2 0x2844dd896909b6 0xd401c89c100ca 0xbc46680f301d6)) (q (w 0x2840b2805f115a 0x14602f88ad00ca 0x1d9430d8e3d1365 0x22b4032805102ce) (w 0xe44e080a100be 0x1f61ab836a80a3 0x271201ac03500a2 0x104471680519522))) (q (q (w 0x263c190810f0a0e 0x22b41fd85b301b2 0x24d401788cd00be 0x2ee01a898f1b0e) (w 0x2ec40c80431b65 0x263c6c38935005a 0x17c4568039006a 0x48428f4035805e)) (q (w 0x17c1fd8ed3005a 0xe47248059005e 0xcda016c035133a 0x1b1c0168d2d195e) (w 0xd44ce803907f6 0x2846c087b8805b 0x17c45680f500ca 0xe2c36384eb0a5e)))) (q (q (q (w 0x23342698bdd138a 0xfec01685b3005e 0xfa016c035133a 0x1b1c2b08f41082a) (w 0xe47248059085e 0x25aa017c02d07f6 0x1a040bb811f00c2 0x194c3f182bf0696)) (q (w 0x34ac4b5403588d6 0x38b41a58681023e 0x1acc01a803f8e06 0x1b1c12b838f15a2) (w 0xd6016803907f6 0x147c20c84930401 0x47408f896b0866 0x1f8c1a5868101d2))) (q (q (w 0xfec3638ed3007e 0xbc297802d0072 0x1dbc70b403f88d6 0x12942e48889102e) (w 0x24c429780a10926 0x267402f88ad006a 0x104c5f2402f805e 0x263c01784310087)) (q (w 0xd243298d871c5a 0x27041fd803f04b6 0xd4498802d0072 0xd14568402f88d6) (w 0x7f42f7403f8d66 0xfec363803f005e 0xd449880391382 0xd62c48c90805f))))) (q (q (q (q (w 0x27041a48d2f06e9 0x2f944e0403f8072 0x2ee498803900c3 0x10c44b684830111) (w 0x3b4c2ec841b1bd2 0x1a9c01c83fb0d8e 0x95c568408989a6 0x36646de80890176)) (q (w 0xbc01683fb007e 0x392402c8436805f 0xb401c83fb133a 0x2dcc27c8ec6807f) (w 0x36620884328113 0x177c4d98035131e 0x27041fd86c715d6 0x271401f802d0142))) (q (q (w 0x15b401c86cb0a5e 0xbc02f88ad0802 0x271201ac9c5007e 0x1a46e940eb84fa) (w 0x4cc2c5874d0f5e 0x202c044858680d3 0x2b643ff89db0ede 0x11e46cc89310982)) (q (w 0x233427988190236 0x102420d80eb0a8a 0x2bac2f7896d0c5e 0x25a41fd86c70bbe) (w 0x270401680a11376 0x263c01789c50072 0x22b401f8035126a 0x2ee05d808980be)))) (q (q (q (w 0xe041d987330619 0x233409c811713c2 0xe42dc80a1089a 0x22b401f802f138a) (w 0x2ec49a898f00be 0xd41fd8dbd01d2 0x58419985868177 0x2ec3b3880d02ce)) (q (w 0x271405089bb12d2 0x24d44c780391382 0x3a402f88ad007e 0xfec11f8ad11b7a) (w 0x3e433540bb806a 0xc9457881170f6a 0x204c404867681d7 0xb5c36a40f38eda))) (q (q (w 0x1ed45048353067e 0xe141c480f30f82 0x4e4190832501d6 0x1eec074851881d7) (w 0x9c426083531b32 0xc8409c80eb16f2 0x25a401c89c10176 0xbc4e280a11376)) (q (w 0x26cc02f88ad007e 0xd449a898f0112 0x46c55689308177 0x4206896b00d2) (w 0x26cc4dd89690082 0x2ec473813319c2 0xfc01c89c1138a 0x263c044805f115a))))))))) (q (q (q (q (q (q (q (q (w 0xd427980a1126a 0x1ebc00e8dd280d3 0x162c099874d13aa 0x18dc5a68afe803b) (w 0x4dc07940eb8a82 0x36b431f40f3960a 0x2714050840d00d2 0x22b409980891366)) (q (w 0x2ec473858b00be 0xd449a898f007e 0x36342498ec880d3 0x7439d840901f2) (w 0x218407587df00d2 0xb44dd896901e6 0x3a14670858b005e 0x28405d88e70266))) (q (q (w 0x263c01c89c1138a 0x22b401f8035126a 0x3b5c04489b300be 0x17c456802f0142) (w 0xfc05d88e70b16 0x7601a8935131e 0xd602f81391159 0x102440b88911d91)) (q (w 0xd440489d50ede 0xbc07c802d0142 0xd601f805f115a 0xd2034c7a51d85) (w 0x226201ac03f0b12 0x38b42b784110b02 0xd44c78d87126a 0xb402f83fb0032)))) (q (q (q (w 0x38b201ac01d005e 0xb41fd893501b2 0x10244014089803a 0x2ec0168ec88177) (w 0xfc044898f0a5e 0x19643bf40bb8142 0x3664ed8a0f0b12 0x2ec24985c91016)) (q (w 0x270401f80a10a5e 0x263c01b89b30072 0x22b400e802f0112 0x16243bf40bb80be) (w 0x1d92075ca0f13b6 0xfc050816101b2 0xdc4d980391382 0x740178089131e))) (q (q (w 0x366093805f115a 0x36fc43686e10aa1 0x13ec65a880b160a 0x3a142c48659036a) (w 0x3d46cc84c101e7 0x49c05d80d901d2 0x2844dd896909b6 0xe44e0803f0dda)) (q (w 0x7401780371366 0x2244c7805f115a 0x36625282bc8177 0x16247618e1102c1) (w 0x2844dd896901ea 0x17c4568035005e 0x270401f8089131e 0xd640587650072))))) (q (q (q (q (w 0x4cc056874b11cd 0xaf470380f31032 0x11c411185110992 0x171c44484950466) (w 0xea42c485c31a2e 0xd4466856f09e6 0x26ec4b484db1016 0xfc376802d0142)) (q (w 0xdc4d980391382 0x17c456801d005e 0xb605d8089131e 0x162432c81390369) (w 0x26cc01c89c1007e 0x22b400e802f006e 0xb4044898f00be 0xbe12d834a805b))) (q (q (w 0x1ff201ac14d1ab5 0x12f410c403790c6 0x29144f3849e807f 0x34e2044c1d10986) (w 0x1b9c0fb40a18d9e 0x96c1ca87068177 0x2f9c5148a790c9e 0x6bc15e40f38746)) (q (w 0x158402f8e830e4a 0x17e394822b1776 0x62c082c04907c9 0x17e0828a7500be) (w 0xd8c03787fb0079 0x17c082c8ad0056 0xd8c30d806e80bf 0x3c0417188ad021f)))) (q (q (q (w 0x172c282411f80be 0x1c1c38586a30d5a 0x47c6bf88ac8267 0x22b208fc05f1e02) (w 0x3c0408f88a50056 0x105c233405f80be 0x47e32684ad01a6 0xd8c0b2c4451351)) (q (w 0x47c32382e30c9a 0x186c14e8bee823f 0x1934171811f06d6 0x34c39486ed0c8e) (w 0x5ae00385cc823f 0x29144ee8c4701c1 0x1940ae87670eca 0x376c216843507da))) (q (q (w 0x345e5815706ae 0x89c297816b002e 0x12a4500812703de 0x12842868ca5192a) (w 0x1ca408f80a70822 0x36069805f02ae 0x329477483cb0265 0x3439484110b4a)) (q (w 0x2eec1e5870a802f 0x3400b80a70aca 0x186c35b400d8e52 0xd8c0378049002f) (w 0x1b4c0068f0f007a 0x57a024c00d1e1e 0x1c64444886f00da 0x8c42ce83bd045a)))))) (q (q (q (q (q (w 0x213c6e68dd10272 0x3402f85b9131e 0x27fc1fa86e50db2 0x3a437683a70746) (w 0x1ca422d86ad09de 0xdac02486c30ac2 0x12440b2406f86ae 0x21d4171848706c6)) (q (w 0x110474e848b156a 0x1242b087290d86 0x89c55a891104e6 0x1ca474e82310916) (w 0x1242b0805f02ae 0x392429440a780de 0x16474485d681c3 0x1b0c2b08729035e))) (q (q (w 0x16dc37282a8823f 0x47c51a8d3f14da 0x55c39480a701c2 0x1b0c2b0800d00be) (w 0x26a053c06f0092 0x29c037805f0cea 0x37843018bca8137 0x8c42438227045a)) (q (w 0x47c43e8e9d0942 0x17c0ab87290136 0x1bc0248561001a 0x1944090400d814e) (w 0x134c3ec8e9d1a46 0x39246b180e10d5a 0x1bc0068ed31212 0x17c0ab80490ac2)))) (q (q (q (w 0x1c94787400d8e52 0x17e41a81c28093 0x12e0fc81310095 0x27745078e8f15f1) (w 0x201c2a6406f8776 0x4d439a409b8f4a 0x1d3c17440a78256 0x17240298817014e)) (q (w 0xdaa029c0fd01ca 0x11242ba40e186c6 0xd6c644411f8882 0x57e07e8ce88267) (w 0x50e0a1814912d5 0x1e0a0a4c6bb12fd 0x1b6c47388cd0a8a 0x5ae015873c82cb))) (q (q (w 0x26820b6c02d1351 0x12cc6b241778c3a 0x151437a418b8ace 0x1914345419b8716) (w 0x6ce08c834a835f 0x133c68a82a51891 0x318c3e041b58832 0x78e2c58a0b027a)) (q (w 0x7f67168e330e11 0x2822100c3bb1cc5 0xac4c3421998ba 0x5fc08581c08463) (w 0x3c2c01e896a8467 0x16625b805884af 0x1a02138c32f072d 0x1ba40c44273884a))))) (q (q (q (q (w 0x9f65d081d08313 0xa8a0bac48102e9 0x85c5eb4237846e 0xa7617c81d08517) (w 0x33c208dc11b0805 0x1e440e842a38ac6 0xaa601c8f32854b 0x74215fc0391271)) (q (w 0x188441640c98192 0x37606f80dc8583 0x312a06fc623106d 0x82c32542c38c42) (w 0x6b606881ac858f 0x74202ac2b900a9 0xb7c0e842f9890a 0x4b6106812c85bf))) (q (q (w 0x3a7a0c9c2450325 0xf3417d424581fa 0xc1e187836a85f7 0xdaa129c25306d5) (w 0xc5c1b5430d862a 0xc5618c836a861f 0xdaa042c08506d5 0x1ec1b54087810e)) (q (w 0x1ce039836a80f7 0xdaa03cc07906d5 0x9dc1b5427584ea 0x95612a836a84ef) (w 0xdaa12cc25906d5 0xa341b540818102 0xa5614a836a851b 0x98213dc27f04f5)))) (q (q (q (w 0x9fc12f426184fe 0x9fe61582ee84bf 0x97a177ca290259 0xb162fa85ef058a) (w 0x3e40b1801f067d 0xc6625b880e862f 0xc967818d1d0e81 0x5f421e87e70f9d)) (q (w 0x35402280030ee6 0x170424b80908007 0xeb40018bb70532 0x2a8c6828b0f08ba) (w 0x1cec38787550f6a 0x1d9c0b380450e6a 0x35407e8cb30542 0x684517870e8007))) (q (q (w 0x2952001c0fd0006 0x8400d83390d2a 0x28fc56e401b803e 0xc0cf877914a6) (w 0xa843b381670036 0x163438e400381fa 0x2be40e582db1052 0x283c5298a3f0faa)) (q (w 0x3f43bb877913ba 0x99c14a401b8776 0x1163ea8af9061e 0x1d0471a83bb0f7a) (w 0x198c38e40d5847e 0x341422e837d176e 0x1fcc3e180448343 0x8fc06a886b0342))))))) (q (q (q (q (q (q (w 0x1cec07e816700ca 0x1163a08e350776 0x1ed45078aa30341 0x117441740d58f5a) (w 0x1144e0895f11fe 0xeec06a833f0e86 0x3f439d87411c6a 0x291443781a0808b)) (q (w 0x11206ac7bb0f86 0x3543ea80e11786 0xe1c3cf83bb0642 0xb6c38e40458706) (w 0x1fac3e18a0f15f2 0x10ec28b837d0fe6 0x1140ce817d087a 0xeec3b880fd0036))) (q (q (w 0x6e1c183870f3e 0x2edc04880bd0b81 0x115c2e440458eae 0x1df4406819d008a) (w 0xdc427087f3148a 0x3f40b3801b0d22 0x1c7200dc771070e 0xfbc34882db176e)) (q (w 0x34145878af90bf2 0x29144ee8a0f067e 0x6c3b38765152a 0x29c3cf878b0776) (w 0x4ac09a83210492 0x6e1c3838301fa 0xc846038a9b1945 0x7fc00d8002808b)))) (q (q (q (w 0x205c61940038262 0xe1c6898691141e 0x2e0c1f787650ede 0x242c776815f13c6) (w 0x3dc19080450006 0xac765401b83fe 0x33c02780ca817b 0x10140188256809f)) (q (w 0x34442ef866f0906 0x2e12065c4170da2 0x160206ac5df04b2 0xb9413d40f799e6) (w 0x5f6777825e8257 0x32a0cec3f71e75 0x1a6427541a1834e 0xa8635882c4847f))) (q (q (w 0x5fc0c080b304ad 0x2672059c1e703d6 0xe1419142db86ca 0x13f423d84fa85cb) (w 0xfec1508c1c8647 0x2f8438342a18d7a 0x3562193c67d0cd2 0x94c14a432f88fe)) (q (w 0x190418e823684a7 0x89c6d8431d87a2 0xcde1138c568667 0x54008800b04ad) (w 0x174425385530017 0x461158d771d5a 0x5614f85a90015 0x2ef45e0818b0015))))) (q (q (q (q (w 0x154c02c418b8456 0x2a14fc5d50ba2 0x329423b85d708d6 0x5424585b68673) (w 0x29642ea84771642 0x25418382cc868b 0x9542f8434784aa 0xaf21abc6c10c9e)) (q (w 0x13c0668097015a 0x2b6058800a809f 0x4c004800f04ad 0x3e24a858e8013) (w 0xd1a009c0591725 0x155c68d42bd8c9e 0x2146788225086a 0x6e2112c0090972))) (q (q (w 0x14f452289e716a2 0x302402782568373 0x12c406c4347861a 0x1c4453340d9868e) (w 0x2282043c0870456 0xc1c06742db85b6 0x38c2067c20b012a 0x108413b8073029a)) (q (w 0x3c2c2812880e7 0x29ec6a8400f9826 0x2f6c1a541299032 0x24094414d8232) (w 0x109c1d5802e8253 0xca42638844805f 0x1bd4012833484ef 0x14f44f381b916a6)))) (q (q (q (w 0xc1e1908846804b 0x160219ac83d0999 0x204230842b06be 0x30e4219842d08be) (w 0xd1e00483f5082e 0x82c25a80ad0199 0xfcc27140ad862a 0x211c31a82c0862b)) (q (w 0xcf42a4833e86b7 0x184c0568888867f 0x2ebc12440ad9766 0xc843b7874f1dda) (w 0x6d4632435f81fa 0xd8e68a8cf31806 0x5b21b5cc4918c9 0xdd64d983718c2e))) (q (q (w 0x133c08481b704ad 0x2c2f080dc86fb 0xaf61d882bc81bb 0xdec49a83f501b9) (w 0x33d435e85810242 0xac2678753120a 0x34c4bf40dd8d9e 0x3c9c35182e68243)) (q (w 0x152c090438f89aa 0x13ba1c9c9c50243 0x28a41ce40f781ee 0xe560048377041a) (w 0x5da1cbc52f1269 0xe5c380439b8c36 0xe5e07081d90056 0xe764e1853d12f9)))))) (q (q (q (q (q (w 0xe9e4da853d12ed 0x21b43b78813001d 0x186c1d3400f90de 0x1d3c19f43a78056) (w 0x171c1b388170776 0xe2453b43678642 0xb9667382e50757 0xe761ce83a701c1)) (q (w 0xe9e4cd816b01c1 0x7641538397073a 0x4c41de8218872f 0x30e21cec8e70b22) (w 0xb45f740f781ee 0xf621dac9c10763 0xe721e0c20d0782 0x2469186d90106))) (q (q (w 0xf2e02588e6873b 0x2a0c32f80e9153e 0x348c35186c3099e 0xe76297839d1382) (w 0x95a1edc65906cd 0x2ca1f0c369174a 0xfa651483e79806 0xda412b8d1f1861)) (q (w 0x1468a836a87d7 0x8345438b8d07d6 0x241d486c30a5e 0x2a54371829a800b) (w 0x7a43dd82190cba 0xc846238131077a 0x239c2c88a8301d2 0x1bb44dd852f000a)))) (q (q (q (w 0xe7439389c1032a 0x9c41554005933a 0x133c1b1429b815e 0xcf21b1c0090d86) (w 0x1eec6998a950332 0xc846238131077a 0xd8c473859101ea 0x1446681ff0a5e)) (q (w 0x161cb899d115a 0x7ac0938b631dd9 0xbb6190826705da 0xe440b38c151885) (w 0x29bc0e582b1003e 0x1f243c780fd0e1e 0x6451480b2803f 0x1e8c0938249055a))) (q (q (w 0x1db41688c431dda 0x1ecc3da89dd141e 0xc8432c801f0f5a 0x187c00fc009041a) (w 0x15fc5a48bb71056 0x233429d89691376 0x239c2f189c10a7e 0x11c460142d196ba)) (q (w 0x1e9c3ef8889003e 0x26ec1ed8495093a 0x233407e86ed12d2 0x2d7447385e31382) (w 0x9d45148e42803f 0x19bc24783571806 0x34442ef871b0362 0xb4219ec009041a))))) (q (q (q (q (w 0x52c1f342d18b7a 0x3642388c0d1452 0x222430982bd061a 0x26cc168801f0406) (w 0x239c1068a87067a 0x14c445686ed16ba 0x25fc29f88cd0a76 0x241cb899d000a)) (q (w 0x278c3588d92803f 0x15fc32b8713185e 0x57a15ec4170da2 0x2a3433d8127055e) (w 0xb3c13a87a30c52 0x397402f870c82bf 0x342202fc6e70302 0x924348824d07e2))) (q (q (w 0x344c1c889e30e2e 0xaaa126cc4301fa 0x9341568a2900be 0x105c15e8c4302be) (w 0x210c43786171366 0x2d245db87c906be 0x15fc2dd85bd0b1a 0x1bb44b489bb0a5e)) (q (w 0x27041d4853b0a62 0x239c10683211352 0x2429f88cd16ba 0x205c1af87de80bf) (w 0x3f41b385c70cb6 0x1d14067829a82bf 0x2224309830d18aa 0x241068493093a)))) (q (q (q (w 0x25c04a83e8849b 0x1c0a5817f0386 0x80c444861301b2 0x2a1c02f824d02be) (w 0x14bc5ae88e7041a 0x14c437689691376 0x14fc46683a90a76 0x244d4899d1382)) (q (w 0x14456801f12fe 0x1e1cb83cf072e 0xe5200fcb5d11cd 0x241bb83a905de) (w 0x1c393801f00bf 0x14fc46688ad0a5e 0xe5c4ce800512fe 0x2e3406881e6800b))) (q (q (w 0xf84612800782fe 0x1b446f7820d01aa 0x239a00fc009099e 0x14f44bf85910662) (w 0x25e2bf8545119a 0x1ff452780471399 0x203440589e7141e 0xda419a40478db6)) (q (w 0x7c03985ad0b56 0x14f44bf852f06ea 0x2fc4738545119a 0x14cc0238d171112) (w 0x27044dd89690a82 0xbdc5078998803f 0x306c057827510ae 0xb1c1c0886701a2)))))))) (q (q (q (q (q (w 0x1114004830d00e6 0x345c444801f1352 0x14bc05f88e7008e 0x14cc2a089691376) (w 0x1514466853d12fe 0x7e4e280971382 0x24106814b000d 0x1ce1d8897e800f)) (q (w 0x7c4e089c50a7a 0xe5c4ce88ad000a 0x25e1c48d12803f 0x33b40038a7b0a0d) (w 0x243c79e40d18012 0x30940688c031542 0x6b40df40d199da 0x834086817f171a))) (q (q (w 0x34447340d58012 0x88c7a9415f817e 0x57c4bf41ad874a 0x233429789c5133a) (w 0x26744e2853d0a8a 0x90c3688dee82bf 0x26a42678ced04ae 0x25fc2a288cd005a)) (q (w 0x46a0e1c52f0a7a 0x2a7a08dc5ab0b5a 0x46c12b83f5047e 0x57c26781c31806) (w 0x25fc2a288cd003e 0x22b400289c50a7a 0x7e1cb852f133a 0x1acc60184690a45)))) (q (q (q (w 0x6fc35486af0d42 0x5fc0c280e7000e 0x83400f810d0296 0x133c2a288cd0a5e) (w 0x144e2853d12fe 0x239a003c397133a 0x2714003801f817e 0xe5c4ce88ad000a)) (q (w 0x271409088cc800b 0x72a003c005001a 0x3cd4612410d8f1a 0xb9c1c7869b0d56) (w 0x46e614801309aa 0x2a544378e6305c9 0xef42cf87bb0f86 0x48636d82d9188e))) (q (q (w 0x34297811b11cd 0x4840028007044e 0x3f44e089691376 0x34c4bf85470a6e) (w 0x1400689c5115a 0x38241c081508237 0x4c7a5838f184a 0x239c6ae8d0b1852)) (q (w 0x3f411386db0a5e 0x27144d4863112fe 0x46c09089c1001a 0x3f44e089691376) (w 0x34c4bf85470a6e 0x344e288ad000e 0x4844734007800a 0x14dc2a380070b4e))))) (q (q (q (q (w 0x26ec069897f01fa 0x27144e088ad12d2 0x3ce2003c005001a 0x34445f240138cba) (w 0x152c37d411b8cde 0x34c25b897f0bae 0x1cc400689c50a5e 0x236a003c005000e)) (q (w 0x25f20afc8b10a96 0x4820dfc6b7047a 0x14dc2a388cb1192 0x3946ed81bf0a96) (w 0x6fe75c889c8243 0x86c090c12102bd 0x3740df872f0ba2 0x1c29780a10ce6))) (q (q (w 0x169c090415f800a 0x19cc06e81bf02be 0x14003852f0142 0x175c5e080588143) (w 0x1c39780a1044e 0x1c0ec80050a5e 0x2702003ca33000b 0x164442940a186ea)) (q (w 0x33cc1be80a081bb 0x25fc53a84cf09de 0x4864e280050a5e 0x300a0afc28f000d) (w 0x26cc69b88f50e36 0xea4297814702be 0x48429f88cd043e 0x244e28005133a)))) (q (q (q (w 0x3740d089b28243 0x1c4e0812111ce 0x1c5f78005133a 0x50c1bd40dd9382) (w 0x25fc67984eb107a 0x1ab437288cd0a7e 0x190465883a9144e 0x1c9c29786c11c56)) (q (w 0x33cc1be82428243 0x25fc53a84cf09de 0x213a0afc0050a5e 0x6fe1bd85090a4e) (w 0x34cc10e81fb1111 0x5cc0df81270286 0x2a5c0db8d790382 0xc8430c89b30da2))) (q (q (w 0x17c47383bd0b22 0x23341d488f7043e 0x4844d4815f0a7e 0x271406e87271466) (w 0x17e4ce80050a5e 0x26cc6ef81431871 0x1b1c4d480070c32 0x2334267811309de)) (w 0x17c29e854512fe 0x17e002852f133a 0x17c0028f010725 0x1bb)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17614238565688348865392272337998635012),(2,118207701295157),(3,118203741544488),(4,163),(5,14631420108),(6,2072801),(7,63639082472960667969897694734584111129),(8,9445818456959444754585),(9,2535581008456939921866618655162412),(10,77379554494589265062920351),(11,116555816534057),(13,17614319707708280370699947546029301785),(14,138555109974229),(15,9150296698027048869913),(18,1032479775828391192233274474540),(20,8412152194057900466201),(21,2040039),(22,16644874453),(23,8449410521610939695156),(24,13960265861),(25,544755279439118145865691381904),(26,67103316020913201512439943),(27,15938549896716266938413),(28,16175112405),(30,2039920),(31,77380144799411771899371665),(33,1117006520396947497),(34,30528771529014056549818373),(35,7160000109254926541966853192302645),(36,9335169526510873395360),(37,436878302993653780),(38,124825354434387695450136580),(39,4868318109604165922084120947654791),(40,76171476657660502212845593),(41,170157800778038081394164526973038545281028),(42,66800826230512325762359348),(44,15101280465),(47,1117015867319361589),(48,136355549855785),(49,34155733486817281222803473),(52,479136350120297425260026634645980542402589),(53,10330559509787341668357),(55,227057338851375),(56,382835107465207825),(57,136347025834025),(60,9195020328),(61,79723788017704),(62,426024),(64,9195003944),(65,9335137985916090704029),(66,9731907624),(67,1153054010858741800),(68,1032478868691268590847188967502),(70,9335137972172195356817),(71,38365811920806453636391324482660539411576364630033),(75,2535563670948496279326199938261045),(76,127008492937429),(77,17614218285756137113753512616315420700),(78,5030582337589516297595698359279764),(80,136355549855957),(81,389300641935207681905832873525591345864708),(83,1751936540608749572),(86,74962293128622677313257488),(89,4503165401215386987793049950797956),(91,72845418439608621499465887),(92,549707643026093256057979797638),(93,1139513520733528116),(94,16710942744),(95,563003283292282905),(99,125908376854675),(100,4169401057656674099225),(101,1080990919531618450),(103,62870525909568882736169000),(104,614091105383716181218488983592),(105,15101255893),(106,66498779107938667360051345),(107,20771662135726772305057629382782459929),(108,594277111217816778244235526184),(110,1117010911329427485),(111,277332120254960645426268094510),(112,2039848),(113,8080520668436440973452),(114,67),(117,1860047125753815062),(121,77380587539269643840774196),(123,4949479938088010567268612246274101),(130,1245208),(133,86321663205428),(134,983017482170433914566336520196),(135,16711032935),(139,3210003713942310035476),(140,86321663090740),(141,74962256284704915409739817),(142,117108525670452),(143,1008927826794635420),(146,37783101291041914310328400),(148,609139043068906731107169484932),(149,97317987336233),(150,633899355712752527607472578717),(151,4612122918174616682528),(153,33249039131141550169653268),(155,12618036868861837647879),(162,27808503967427209403219985),(164,136353804877982),(166,604181237028121879175312220212),(167,132506252402847),(168,4612235516959581970452),(169,563009330606219289),(170,954848893111279751),(172,170161456337580557861951482925146435690518),(178,1116979579476484193),(180,1860113646005968918),(181,1121519460101652521),(182,16644743268),(186,136354408931537),(187,1035953266204917801),(188,2150128559605231334346751075393563),(190,72846267057383956348837929),(194,968376734893375635),(195,114859316620756203868667949),(196,990912328974688415),(197,9445818456958974533785),(198,136349710696585),(199,9150575969586484781190),(200,125909249073204),(201,6287809446716622969688733140688914),(203,3467903368067434568560936209709600260613185558),(205,14020088505352818434077),(206,132506520756360),(208,1080990919531618457),(209,117111746961561),(210,77380144821933616380788895),(211,127008022667411),(212,132506990723263),(214,990887036314665105),(215,77380144857962414540718253),(216,127008962699430),(217,73751411773994998611091508),(218,9335052418626105172130),(220,15385147560759206051860),(221,93695662009124756369096708),(226,544759510679549845812714553484),(230,1121528813467656244),(231,1139543212245139508),(232,8322211925),(233,114856439392553120092176444),(234,62870636590030026458628232),(235,633901773896676373163667005650),(236,2040049),(237,37782510914157413711216669),(239,66196547783641049131622548),(241,29319661138375899051450382),(244,495449288881725465),(249,462804790350093481308189430282135533568004),(251,1126002721851416628),(254,77380587624864426516660412),(256,210014909112367),(260,67103463518287554891948182),(263,68010268563462969030238350),(264,716156463458975889),(268,549490835746889750),(274,8302034750494611742760),(279,8781690632659352674449),(280,136903559790678),(281,66497856775239681491230772),(282,1265564827444174880),(283,139104396026044),(284,126455515504774),(285,37783433251346255580471321),(286,4612194981813686624281),(288,767554863326364489163036991513),(289,136354877710377),(290,262473514684107295089815363609),(292,1787965337627713540),(294,626472619145990268817840414760),(295,10773348923201055662084),(296,10773348927599370608644),(297,6494033127949890265128),(298,125905692565544),(299,9798992004),(300,125905155432488),(301,125905692565556),(302,125905155432500),(303,774709854475821097),(304,1026915284114505769),(305,138552828133500),(306,15237447501879384940548),(311,1080990919531618510),(312,139100771573907),(313,959370085729984564),(315,1860053722890674195),(316,1071983718196174983),(317,95668719894569),(318,1531271707766267929),(319,945823972414286739894553821228),(320,1035951067181654112),(322,74959784110218773909274640),(325,132501822644359),(326,11208302632),(327,136355548815401),(328,1117023562759479335),(329,4612122915423555657753),(330,792724804889280552),(334,436896998315261972),(335,1153045214564884640),(336,75264081870705449968771113),(337,1013431976244519057),(338,1878068120661958733),(339,16980582615),(340,9298280545261885071573),(341,102266259734690),(346,103367253218159251729735705),(348,12684861492),(349,2039860),(350,571993282008255046382457716761),(351,9298280535365206507668),(352,33853944789819433645621292),(353,277331515718263861816842534956),(354,73752924623199415415775273),(356,8744747577974843482260),(357,309514329408655926586499080214),(361,62568921648468431511666835),(362,127008492937426),(364,563001634024841241),(365,15033171992),(366,9961593115210722435078),(367,32040113279997874037760032),(368,77380550627775895078961308),(369,1966192),(370,51177813401390209603075898020060315668),(371,9224385467181551575197),(372,960734561463297069618152284164),(373,118211392823449),(374,36889930974185601596987425543871004697),(376,968361891083747463),(380,3210116292387920879638),(381,76171219006822036943421597),(384,9039850436711890976915),(385,136354743591015),(386,16644292695),(387,1387177408263987241),(388,72845897996400045136781460),(389,72845455265533977341075592),(390,11879456808),(391,16174686248),(392,4612122914324513988633),(394,1002834194205556931943454638084),(395,93097618525725993520513029),(396,1085494518890553480),(398,9445872508951670333602),(401,1540278906820091926),(402,1002834193910409017964586123268),(403,5192923331761572853470806306070690),(405,12550823988),(406,12013690932),(407,9445818463005751959728),(409,9445818456959444689053),(411,77379554345950134381330589),(412,9445800442560465469600),(413,4612122915425703338009),(415,6247289199093316013143160040685588),(416,37782326446705681499455508),(417,11363757328497979400217),(418,5192920853160820820695643017838752),(419,571994192540074015419296817192),(420,11074183220),(421,9002857882567748780084),(428,1253428),(429,419248647505930095806747381927993737068585),(430,66196547653035009932132484),(432,279803768798023830952179056657),(433,9335169514965330206879),(435,20605265262195205961730119634878955540),(439,72541452842130601743122578),(440,136353736958055),(441,7933050298088102748294),(442,136354878627953),(444,1040455223410737285),(447,84625951183758698876117000),(455,8302021239695863947414),(460,9002853371271070253108),(461,126459138940969),(463,123709353992340),(464,1040449725718012039),(465,16980090932),(467,136905305620576),(469,20771337592410081520240228794521526318),(470,32039670540121858879045636),(471,139100905775156),(474,136355549716521),(476,37783433282871452972195881),(479,15938549880221713530900),(480,9445579739238004678813),(481,7637807818416556556438),(485,9150296682630933061652),(487,136349642825769),(488,1139543212245262498),(490,37782068079683264107937804),(491,56825417196149820548546612),(494,32040223973969267557703684),(495,28413151353713248545480726),(497,224307217989731),(498,14362550358),(508,1085491219012984965),(515,1026937276964839556),(519,127008023117957),(531,16443547700),(543,15053020595190753755202),(553,968361341596360756),(556,1711436586065436741),(561,1080989819751538841),(562,140753663271085),(570,67102393472023290715431047),(597,72845418376549429549342860),(634,1130537661654278292),(646,123709488226454),(658,9445818463006825767088),(666,3579078225696647258134),(679,1153054011261837488),(692,1540284404982276118),(693,1139542661952872654),(696,1139537709519003701),(697,1135030266232471759),(699,1135030266232471708),(702,515044718053547161499015979150),(714,1787984032748314628),(717,9335151512112028041378),(730,130857387475110),(738,29319919527915765226536982),(750,222108194734179),(754,72544367513273636559757457),(756,1108018014988288207),(766,1035953268821663768),(767,1080950232232017972),(770,170434436251698),(771,1035953273653952553),(772,1261030437799796743),(773,72846562344937014544752692),(774,37783433354950489970221076),(775,1153054011127603376),(776,72846267165503337654329397),(777,136348636086288),(778,138555176222816),(786,136354878750761),(787,132506654990502),(789,712735),(790,563001636306796566),(793,36876406926329292692013126),(799,29319919527919614054105110),(810,138554371768461),(815,9003002016996808245361),(818,115465919339359775612452942),(822,7584145432),(828,188022595969046),(841,563009332753899549),(846,1085494519158644788),(859,14227914836),(863,1261030437329993735),(866,1099005318040682629),(868,93698134070998912657965060),(869,1080985420899664029),(870,1139537163924963430),(873,16711860310),(878,11363433067675876794373),(892,940872212773663045762414903324),(894,9445849982156366151837),(898,74357203016031898994720918),(903,1387155418501259289),(904,9445818456957900816520),(918,1085494518219399334),(924,1769950938648330244),(925,1787965337157812228),(927,1531277205459083284),(928,1823994134176776196),(932,1396172512890789910),(935,3547445),(940,81304430810679363213336642),(943,3481873),(944,3547409),(945,10330559509787811454981),(948,3449113),(950,3514649),(951,3547417),(954,3350811),(957,123709689479301),(958,3547421),(960,3514655),(962,3468379744108309454855),(964,3318049),(966,3252517),(971,37783433354946641343520793),(972,3547433),(973,2150173130585465956269840052797468),(974,14499618272979467206722),(975,1783483730447679532),(977,1819512527466643500),(978,1842030525603495980),(993,3547447),(994,12986944728737727643665),(997,13023815693936053395461),(998,67101729398244386517762198),(1000,3252551),(1002,170427859460137),(1003,8376937254509023636203131195768838),(1005,218259904036963),(1006,138554573168781),(1007,14610298737421724516418),(1008,1878068121400131634),(1010,1153054009650970799),(1011,6896281739058667973788143892611076),(1014,1878051627853299732),(1016,67102393593621030745907350),(1018,67103463518288104782012558),(1021,1035911484762562584),(1026,76473450277056119081025696),(1031,127008023117960),(1042,1080987620459790493),(1049,123627313031444986157334553),(1056,1085494519158989007),(1058,1860053722890649650),(1060,1085494518890045575),(1063,136354073264332),(1069,68725315641375),(1074,103065538317132801738752078),(1075,103915527094429),(1080,53331682910233),(1084,3910993503941543952412),(1085,127007553347720),(1101,68725181423645),(1114,3468379719917845553172),(1118,3210012724991264808980),(1130,1099010815733571789),(1143,9445818463007295275182),(1144,29319845686869884097708052),(1147,139104395829405),(1149,169877902245910),(1152,125359158239381),(1154,1121517267924459668),(1157,27808430103891370167156756),(1163,47834259046431),(1164,1720443783642538031),(1178,125908847091925),(1183,1153054010858676335),(1186,950348592085876873),(1189,3468379745757778223129),(1191,4612100396326377136148),(1193,102266460979345),(1197,210013231210558),(1199,123314603042287727034376258),(1201,563003285574238233),(1205,136349240836228),(1207,1135033558256984105),(1247,1396172514904227881),(1253,309514329740841444447195701270),(1256,1540282755446382614),(1257,210013029818430),(1261,3383639),(1262,3383607),(1263,4612122919274463871008),(1264,2287634973514098982932),(1266,210015110307871),(1267,3416445),(1268,37783433305411993446514748),(1270,37783433354953239219109920),(1271,37783433323428041827393568),(1272,131401304367238),(1273,10330613578271906013204),(1274,1720443784716410942),(1277,1585320401322631193),(1278,1720545488266321942),(1283,13429734148748914294845),(1285,1396163717401845791),(1286,1531274456680013844),(1287,3383679),(1288,4612122919272450531357),(1295,11363757328498918924313),(1298,123709353599109),(1300,105014904504479),(1301,3468402264857574031380),(1302,136350247157790),(1304,3449175),(1305,1253416),(1308,36876406926330942429200416),(1310,140754200477909),(1313,2548021),(1314,3416405),(1315,29319919527918515348176916),(1316,42540427918933106049779630492586836124),(1317,127008023134358),(1319,210015110414430),(1321,3449173),(1323,1139543211976663193),(1324,1085491219550281888),(1325,10330613552982870097937),(1327,1720545488266321945),(1329,210015110414398),(1334,1153054010859290784),(1335,1387155418031357977),(1337,9445872508951536042172),(1338,16980549716),(1339,262470492037476332793191841836),(1341,968383332164452484),(1347,1139531116677685405),(1352,4612122896731656658969),(1354,3416373),(1356,3763487110841554223108),(1359,1108003719927292039),(1361,3514709),(1362,7932901679850289528979),(1363,210013029646387),(1364,1035944470111748137),(1374,1391681012522254396),(1375,1711436584387518493),(1376,62870636653085369849487502),(1378,1878068121400131637),(1379,4612122915425703395350),(1383,604181237950387025266886254740),(1385,1139528917520195737),(1389,113260906021007),(1393,3137847),(1395,37783433377471237355864141),(1400,169328817643556),(1401,32040297760945562395926534),(1402,309519165997544756919495245870),(1403,33854018585804027250196524),(1409,563003283091013663),(1410,3514711),(1413,1153045213557809305),(1414,1711436585461653596),(1418,140754200477925),(1419,1724926490199891999),(1420,1117016417612955807),(1424,77380550699847784177729740),(1425,3468379744108309430294),(1427,114362498097287),(1428,3210116313280856506393),(1429,34155733495824480477544465),(1433,4949474988139360190908788021829652),(1435,1860034479557951510),(1439,1387164214594281513),(1441,10330613552982870114321),(1444,14942340134597927993410),(1445,37783433354950489835978772),(1447,15200680126069894455316),(1454,436895896656142361),(1456,36875853429412795251048468),(1461,67102393472023290916814995),(1462,170426852696089),(1469,12987070831177568067609),(1473,27808430166941764950343700),(1475,9445746390018416697501),(1478,66498779238544706425299091),(1479,14020088513050473963612),(1487,7637744766371566289032),(1495,11363649242107861958661),(1497,136355616866513),(1499,14610298741271156064322),(1500,1153045213960839328),(1502,9445818456958974943392),(1503,1121528813736173783),(1505,436899197338763296),(1506,114860939934234693262360653),(1511,9445872513900143747260),(1519,1099010815599329485),(1521,1108009217821393103),(1522,136354877808681),(1524,170428463259667),(1527,136354743590953),(1528,1585320401255964704),(1532,1108018014988132518),(1537,1117015317564457119),(1538,168797668150216573936684183442075429158916),(1540,7674638256169058181253),(1545,12987016787981436035104),(1548,12987070831176964505632),(1549,1711436585461653564),(1550,1121517267790217412),(1553,12987070831177568526368),(1554,1117010915759415428),(1556,1013431975707672733),(1557,25636462686),(1558,25636356155),(1559,130857387704535),(1562,12987070831176427241489),(1564,127008023158934),(1568,1720442134375030846),(1572,981902929958592674),(1577,132503634845858),(1578,74961075454362628134158481),(1580,9445818437715709124753),(1583,1139547059999326365),(1586,9150553446643297149060),(1595,1108003719927685279),(1599,1026937277233332422),(1602,9445746396065931976861),(1604,29319919527918515347783700),(1606,8523395679379461947524),(1607,4501501003276764282912),(1613,14647097636781151133702),(1615,421967749342159459622477478531062644752388),(1624,9445872513900143747292),(1627,37782510954692559136620573),(1628,57430433512784046031290513),(1632,309514329740872988338164072470),(1633,9335178527112722612397),(1635,1013430876330262687),(1636,720662262310944901),(1640,12544200348022960726041),(1646,1153054011597529264),(1648,4612122917624860639254),(1649,132506252460185),(1650,1540278906820018201),(1651,169328817643540),(1654,120960574529669),(1659,53500944979185885357678734),(1661,2535563671855448907461402672087084),(1662,8892344075504718577821),(1664,10330568523584135995417),(1665,1878069770667573301),(1670,1116980129031184516),(1671,1153060608063275196),(1672,130857387729111),(1673,32039854985043497655459884),(1674,139102651064525),(1675,12987016787982039588881),(1676,1585320401323090000),(1681,1153060609606721693),(1689,28412044382406501225152534),(1690,4612181467719021535264),(1693,1139543212715376797),(1698,1860038328989499417),(1700,1387177410411536413),(1702,56825601668094157741260933),(1706,127006747459719),(1722,130857387614374),(1724,1116979029519540358),(1726,3579060196456140087321),(1729,1720443784515035223),(1730,238047623168022),(1731,125908511531156),(1733,67077121941551),(1736,1860038328989302806),(1738,1540278906014343187),(1742,9445818456959444811936),(1743,76171329727819428086292676),(1745,132506252386461),(1746,1108005919286091926),(1747,170430141087763),(1748,15385147574503101579341),(1749,136353803935839),(1753,122060220211335),(1754,127008694296791),(1757,262472003526792244406432153644),(1760,1035945569623392297),(1763,72846488530926476014780590),(1766,1139547059931316254),(1767,9445872508951535943856),(1771,1387164214124421140),(1775,120960574496901),(1778,1396163717401845785),(1779,1540278906819698713),(1782,2251609936497299083896645445173292),(1783,74357461301979076927676551),(1784,1396172513494868009),(1787,10330361345906179227665),(1788,28412966877232324765974536),(1790,132506252443793),(1792,126045163959114853190877234),(1793,136354743509033),(1799,999917328065093785),(1803,10330613578272711319569),(1804,1787976885251268612),(1809,77378189223836085262745759),(1810,15089819494548301324294),(1811,1085494518890553540),(1813,1139543212245614780),(1814,1139547059999383758),(1819,119688268305299409180672066),(1822,1860113646207295513),(1826,12027628455864977121286),(1827,269902968419197943425664540733),(1832,114859316620751259287593005),(1835,10330320810210796642311),(1836,6420241645857945133211),(1839,713087618361816311629506379800),(1845,1116978479696093205),(1849,1117016417478754461),(1851,1116971878934913049),(1853,6308091860250353609142682482032660),(1865,132506520756388),(1866,8265145769249046364316),(1869,1035945575193837702),(1876,4612194978517433884692),(1877,12987016787981905371153),(1882,3579082729299831341076),(1885,1540353673946374166),(1887,7637744768021773295752),(1890,1720437186975457367),(1898,13960249479),(1902,1720513053948624943),(1906,4612077878327770497053),(1907,1139528917520195732),(1917,37783433354946639397535773),(1921,14942245541958624911366),(1923,63140865403075485556377005533702864942),(1924,9076879075184429613254),(1927,139104865665236),(1932,1720443784716337231),(1933,1098995421160874117),(1935,1387155418501259293),(1942,8302034749398522790045),(1943,373821311207809031),(1947,1026942225304125638),(1952,1117016417478811854),(1953,67102393593621030745907342),(1955,132506252435609),(1958,1085494519159070935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693846 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a090c7310315 0x233409089c117ca 0x684002805f01ba 0x17c06e88cd0242) (w 0x4844e08bef000a 0x17c00380dd119a 0x160028365000a 0x25fc53a84cf01ed)) (q (w 0x1dbc0018160800f 0x2e0a02fc8170f96 0x11400d8003098a 0x17a001c0f503fe) (w 0x203a00dc0f503fe 0x17244448493010a 0x14003801b1d56 0x7fc4e089691376))) (q (q (w 0x1e456899d119a 0x18c4022c9351351 0x1d3c4bf88630336 0x27141c58a1f0622) (w 0x26744e08321000e 0x25fa003c8ad119a 0x3764e0805f86ea 0xaac07bc27104ad)) (q (w 0x8e414a825504b2 0xc3406680af0156 0x22243098493042e 0x239c75585c91352) (w 0x145ae801b0006 0x240ff89691376 0x267445689c101ba 0x37600380cd919a)))) (q (q (q (w 0x26cc4bf86170089 0x145c3ac40459382 0xacc011819f0122 0xd043be8499093a) (w 0xefc0ed83d5196e 0x3744e2838b008a 0x25a44dd8005000e 0x3d44ce81ff1382)) (q (w 0x184a003c8ad119a 0x49c21a88e706c2 0x30e463b857f02ea 0x133c36880050132) (w 0x8e4e0856b083a 0x14001826f1351 0x25fc08f89691376 0x23344ce80cd0046))) (q (q (w 0x5b2011c007115a 0x1d3c431819b0c62 0x27141c580f519ce 0x233400380230aee) (w 0x1e4e0899d115a 0x1742da865703d1 0x30e420b865f11ce 0x1b0c4e080a106c6)) (q (w 0x2e7a011c99d0ade 0x7ac612809300f6 0x116186820d0162 0x1d3c52287e705d1) (w 0x1f2c2c68135014e 0xd9c4788817101a 0x32e202ec0fd0b92 0x9c40d682ab1452))))) (q (q (q (q (w 0x184c06c814b02fe 0x93402e82031112 0x1964473820d150e 0x25a44dd800516ba) (w 0x2437681951382 0x1c011897f133a 0xa1203dc9b3115a 0x2c40228a29010a)) (q (w 0x16b402e82031112 0x1964473820d049a 0x25a44dd800516ba 0x25fc37681951382) (w 0x26cc456899d0046 0x24003807b18be 0x283c19f89d280f7 0x205c405806f0e9e))) (q (q (w 0xc8452385bf0d22 0x24415e805c8123 0x52c287405d81fa 0x184c06c84d7014f) (w 0x105c02e82031112 0x239c10686d112d2 0x3f4048857f16ba 0x93400289bb032a)) (q (w 0x27045ae88e7150e 0x8c4bf899d0dda 0x8e03d88ad000e 0x257c60987cb00a5) (w 0x1b6c64785831692 0xb343178b4e80bb 0x27d412a8095141e 0xc341ec83b31452)))) (q (q (q (w 0x1e8c02e82031112 0xe141c489a90f4a 0x3f418886170702 0x19646c580a112fe) (w 0x25a44dd80051366 0x239c10686db1382 0xd1a02ec009017e 0x1ee04c8c030b56)) (q (w 0x24645680bf11ce 0x1f2c4f38b0d00a5 0x388a029cc19101a 0x2224309830d019e) (w 0x8340298493093a 0xc441c080bf11ce 0x77428740538012 0x30bc06286b103c2))) (q (q (w 0x179404a84170c26 0x222418683d91452 0xc441c080530406 0x174368809112fe) (w 0x2fc39988e7041a 0x8c4e28007000a 0x24456899d1382 0x2ecc0188c64800f)) (q (w 0x300c2ac81b50047 0x12c4738d1506c6 0xc600488cd01ea 0x17244d484931b9d) (w 0x25a400d81ff0006 0xc44bf80051376 0x14439388cd061e 0x22b44ce8321119a)))))) (q (q (q (q (q (w 0x153c4774003800e 0xf644278a290c92 0xc3c1068a870782 0x1c47b87270752) (w 0x25fa00dc0090006 0xc607480fd1dce 0xc018801b0795 0x339a00dc8ad133a)) (q (w 0x156c0054031957a 0x3124011404b8ada 0x24068856d0ab6 0x14617680b68047) (w 0xce0048e590065 0x95a029c08104a5 0x8e40298c2505a6 0x15cc0288033006a))) (q (q (w 0x2d2201acc0312fe 0x272c00c824f07de 0x49c61282cb1216 0x664b489bb000a) (w 0x60c42780450069 0x8341878c0303ce 0x1f2c12440358046 0x33a022c9cb0b86)) (q (w 0x30d424988890c26 0x278412487cb1832 0x113c01a83b31452 0x25a400c80451692) (w 0x1e7c3c687a30702 0xe144d98d8b0712 0x144ce86db0062 0x8c4bf89bb138a)))) (q (q (q (w 0x52c3e640358012 0x31542d58183019e 0x222405686130976 0x267445680350406) (w 0x83400d8007061e 0x101a01ac0090006 0x1a2421882c90076 0x21043338033051a)) (q (w 0x15cc2518bf900a2 0x35d2019c4170da2 0x1fd46f78adb13e2 0xc3c019800b09aa) (w 0x1fb2019c6d1041a 0x1c5c28788690982 0x277c4f082bd024e 0xee20b86d10db6))) (q (q (w 0x302406780190165 0x1e8c25d80850f1a 0xecc1dd80330f3e 0xc3c4dd8c030076) (w 0xe241c28381041a 0x144ce86db0062 0x66004897f138a 0x1e7c3d18b490089)) (q (w 0x277c2bf803a8067 0x6422780330776 0xe241c289691376 0x144ce86db0062) (w 0x29a00cc97f138a 0x12ec62a84d50b56 0x641018889015a 0xd4368807b082e))))) (q (q (q (q (w 0x1c187899d115a 0x1e7a00cc01b0006 0x25fa019c3850712 0x22b400c80fd0046) (w 0x22b400f8003000e 0xf3c00d89c5133a 0x11442c682c28007 0x1bbc61185c917e2)) (q (w 0x29144f3881709ce 0x1e36d87670ede 0x1ab419785250a09 0x29cc5e78c5f0d46) (w 0x241d4864107a2 0xcc01385948033 0x29bc2738b0d08b2 0x2a5452289e700de))) (q (q (w 0x253c36d87670eca 0x19c103401b81fa 0xcc3d1873b0f12 0x8416a89b31b16) (w 0x138427384c1098e 0x1b6c2dc89691376 0x253c1c483851136 0x25fc00288ad01fa)) (q (w 0x72400689c501a6 0x43200fc0030b4e 0x218418b8033161a 0x1fac551874f00de) (w 0x58c0b0801f0fe6 0xc8407e894f0db6 0x2704069897f0036 0x22b4001800d138a)))) (q (q (q (w 0x213a00fc0051376 0x49c010c50d071e 0x89c2d38c29003e 0x34c4bf889b119a) (w 0x7e001800d138a 0x1c42bf82251111 0x22b400f88e705b2 0x34c4bf889b119a)) (q (w 0x7e001800d138a 0x28a2011c0090555 0x2443340278012 0xee0048952806b) (w 0x314a022c0090119 0x2464640518012 0x176004859a80a7 0x20a033c009159d))) (q (q (w 0x2467b40718012 0x20e004894480f7 0x2012042c00907a1 0x240d2408d8012) (w 0x25600483088123 0x4b204cc00905f5 0x240e740a18012 0x1560048054814f)) (q (w 0x2ca05bc00914f5 0x2419340b38012 0x3360048336818b 0x8ea004c0090639) (w 0x344e288ad0db6 0x26ca067c3210006 0x840a5861b0196 0x135c06540219382))))))) (q (q (q (q (q (q (w 0x239c11e89b305aa 0x89c5f78c290042 0x34c4bf80cf119a 0x344e289c1115a) (w 0xb6447340218006 0x22b4010857f0b4e 0x86001800d138a 0x7a067c06d06fd)) (q (w 0x1a4c4e2401f8042 0x18bc069897f001a 0x337419c8227119a 0x7c25b8731061e) (w 0x290c3a440218006 0x3d344d981311a92 0x34c4bf814f11ce 0x22b400689c50042))) (q (q (w 0x175a068c01f0006 0x105c79b8cdd07a6 0x1bdc31786191366 0x34c39880050db6) (w 0x2714466838b096e 0x1d3c43189a9001a 0x3444d482470686 0x8400689c5119a)) (q (w 0x864568003003e 0x84068c2270df9 0xe001801f0e62 0xc200fc41706f1) (w 0x28cc00140218db6 0x239a06ec06101b3 0x4362bf85911c1e 0x3644e081a117dd)))) (q (q (q (w 0x380a08fc00301ba 0x239a096c11f0072 0x1d241de812703da 0x27742908e951be2) (w 0x3c7c37287ad1962 0xe045d982f505e6 0x1a3c34388ef0c1e 0x26a40428641046e)) (q (w 0x1c9c096897f0c32 0x3644d9811f119a 0xe478f897e810b 0x186443189a90e9e) (w 0x2144e2838b157e 0x3644d9811f119a 0x1fc0be4085933a 0x203a096c19d1d26))) (q (q (w 0x36945258bb30106 0x20e0d386d1028e 0x133c3618f1b12d5 0x1c1209ac1a70742) (w 0xd4413381270e5a 0x375c3d689dd069e 0x25fc00481011352 0x28444e28727026a)) (q (w 0x1b444668321077a 0x105c086808311ce 0x47c0428a33133a 0x184470140858006) (w 0x1cc45de884f010e 0xc08f822b1e8e 0x25aa043c9b3010a 0x21c0d38849081e))))) (q (q (q (q (w 0xc08f8085096e 0x1c9c00c8e02810b 0x6606c8085138a 0x1864632812d1351) (w 0x51c6648107016e 0x37400c8b0311ce 0x3641368321133a 0xc042821f1366)) (q (w 0x300c5ef8e02810f 0x2a9405c86a10d66 0x844178896b02fe 0x51c1758cc9010e) (w 0x267400c8b0311ce 0x9b4190821f01ba 0x26cc00180d9010a 0x364090828e8033))) (q (q (w 0xc04280191366 0x21e2c885c48033 0x34ec687867d185d 0x2463f8bb30aba) (w 0x2b4c39383a911ee 0x18143824009882e 0x99c43786270f86 0x105c3688b0313ca)) (q (w 0x244e240b7877a 0x239c0428321016e 0xc00c811f0106 0x1dec4b54009933a) (w 0x47c0048db51092 0xc00c81a7082e 0x261de80868007 0x185c45180bf11c1)))) (q (q (q (w 0x20e07080028033 0xb8c01582a712dd 0x197a042c0830006 0x238c63b8a9f0d96) (w 0xc8454880bf118e 0x1af430d8087899e 0x1faa05bc6cf0056 0x394192873b04ee)) (q (w 0x218c2628f068173 0x1b743d6874f108a 0xcc3d187db0172 0xee4072865b0cba) (w 0x2e61c283210db6 0x1e8c27384591691 0x1bc5518863149e 0x1eb43da874f141e))) (q (q (w 0x80206cc6db01ca 0x9243e1803310de 0xa1c14181630482 0x2e406c8a6f0dba) (w 0x1b6c1dc80e50bc6 0x1afc18883850642 0x5dc01589ad0036 0x2dc30d802b12ee)) (q (w 0x31dc365401b85c6 0x21c30e88c50032 0x133c35e8d87120a 0x3d455486cf0056) (w 0x1400d80e901fa 0x20c17180030056 0xc01587fb010a 0x5da002c08305c6)))))) (q (q (q (q (q (w 0xac4ca872f162a 0x1417186cf0c36 0xc1b280830006 0x132001c00303b2) (w 0x306c0a8885701f2 0x18b41d983d90702 0x1631881390db6 0x27142b883751e1d)) (q (w 0x6e001898f0033 0xc4c780c900bd 0x22241868004809b 0x11c4738d17041a) (w 0x26a402685fb017e 0x1ccc4bf88cd005a 0x162429985410a8a 0x26ec4b485b90192))) (q (q (w 0x27043768003131e 0x344c3a78036800b 0x1b6c6c5824505ca 0x178c4dd896901fa) (w 0x14dc2a38003131e 0xde376801d12fe 0x13620585990c65 0x744bf84c3006e)) (q (w 0x1b6c3768003131e 0x25c5b040378606 0x3f436d8321048a 0x25a43ef87db0986) (w 0x25fc2f1805f9376 0xc4c786ed003a 0x28c409c83228107 0x196c2cc8a4f10d6)))) (q (q (q (w 0x25fc26185470106 0x1bb4001898f003a 0x18c40a940839382 0x106c78440859352) (w 0xb9c0c786a30d56 0x16425084d106ba 0x167479682a311ce 0x21e51282270afe)) (q (w 0x60c3fa8475031d 0x2c6442782a306ba 0x86447383b3198e 0xc4c7813905b2) (w 0x25e51282270db6 0x1e6c2278087810e 0x263c4dd896912fe 0x23344ce852f0006))) (q (q (w 0x37945718a62816f 0xe240098d130173 0x3f436d8151070a 0x26ec4b480b70a8e) (w 0x26a43188003131e 0x274404d40139382 0x1d3c4f38a311ca2 0x21a443583bb076e)) (q (w 0x1664527821910de 0x4e400984390cb6 0x26ec04189a9010a 0x26cc36d8003131e) (w 0x270400d8005006e 0x3b540c74013915a 0x25fc04b83f5073e 0x164c29b8059119a))))) (q (q (q (q (w 0x267400985110a72 0x22b4001898f000a 0x164e0801b0a5e 0x263c2f185fb00bd) (w 0x25fc29b85470006 0x252a009c6ed003a 0x744bf80130b32 0x2fbc3768003131e)) (q (w 0x22b400d800500c2 0x644e040059382 0x2832009c003131e 0x2e200cc97f01fa) (w 0x16646dd8d130cba 0x25a00dc389070a 0x92c1cf85631b76 0x2bc4074899d076e))) (q (q (w 0xc40378e3d1bca 0xc4c789bb12d2 0x1bb400e89a90db6 0x215c4568085119a) (w 0x2e3c431874f0f86 0x1b6c376801d1352 0x6c78c827e8063 0x283c018801b8712)) (q (w 0x744d48b8f10ae 0x263c45689bb12d2 0xc636d86ed0006 0x283c430801b0de5) (w 0x130c27087eb1546 0x25a4018897f01fa 0xc4c788ad1376 0x4c36d89c1000a)))) (q (q (q (w 0x158c04340319366 0x2144668e3d133a 0x27044568003131e 0x113c00986ed003a) (w 0x270431b86ef10ae 0x26cc00980050db6 0x3f430640378062 0xc431b803712fe)) (q (w 0x144568003131e 0xc600986db1382 0x215c4ed81390cf1 0xca01bc003131e) (w 0x19e41dd87f71c02 0x1b6c19081390432 0x25fa019c4c90b26 0xdc5c7405f99a2))) (q (q (w 0x1b6c376801d1352 0x25fc09c83de806f 0x22b40188593006e 0x4c0028003131e) (w 0xdc400c40319382 0xc4c7885d14a6 0x1fac507801a8033 0x25fc07e84c309c2)) (q (w 0x1bbc4d48637003a 0x25a400c8b0d0de6 0x1b6c37688ad1376 0x263c00280130062) (w 0x17a00cc9c10006 0x279c58689a9003a 0x13247628869148a 0x263c45680310032)))))))) (q (q (q (q (q (q (q (w 0x4c37680050006 0x1a6c27a40059382 0x2a545d782648027 0x3d44f987670eca) (w 0x66001898f0642 0x45c67089ef0755 0x112423980ad0406 0x4e400289bb12d2)) (q (w 0x6e001898f115a 0x27bc1c4823514ed 0x4e408b816119c2 0xedc1dd85890db6) (w 0x35462a403192c6 0xc410188890976 0x26ec4b4801b0096 0x1b6c01c89a9061e))) (q (q (w 0x258c1db83bb0b12 0x263c0028071138a 0x4da01bc8ad0006 0x327c3a087c1160a) (w 0x215c3d681870f46 0xc8407c80ed04ca 0xedc1dd85890db6 0x19546e3405f92c6)) (q (w 0x184c25d81d50616 0xc401b82031112 0xeec1db805f0036 0x25a436d89630b12) (w 0x22b4001898f1376 0xe44d4830f1366 0x1403889c5041a 0xe44d48019119a)))) (q (q (q (w 0x74200cc005115a 0x380c00c40378676 0x1401b897f0072 0x26cc001898f115a) (w 0x12dc01c83448033 0x276c75d405f8e62 0x1c3c73987ad1b3a 0xf6406683810fca)) (q (w 0x233418787310272 0x17c4bf83211dca 0x22b4001898f000a 0x1eea030c00d138a) (w 0x9146f285db1a06 0x25fc26180610766 0x263c4dd896900be 0x27140018005115a))) (q (q (w 0x267451683cf001a 0x660e489b30032 0x22245c684bb18a9 0x6c1c082030096) (w 0x26ec4b48ce70062 0xe44d48293119a 0x1b6c002803712fe 0x258c1db83bb0b12)) (q (w 0x6e4568003131e 0xd2018c2031cad 0x184c25d81df0616 0x1d040188889015a) (w 0x1e8c00d80e901da 0x1d943d68317030e 0xeec1db8e3d10ae 0x25a418786db12c6))))) (q (q (q (q (w 0x25fc09c83211376 0x23341068005006e 0x22b42b889c50526 0x6e1e78003131e) (w 0x213c0668465004d 0xc3c346854f0cd2 0x3b944668c85079e 0x12dc398805f12fe)) (q (w 0x271400d899d145a 0x263c19080190ae2 0x160e480050006 0x199c334809d0045) (w 0x2ecc0c086550d12 0xe40ef81c1038e 0xc315898e8033 0x3d02002c00511ce))) (q (q (w 0x28cc002401b891a 0x27141da8f0e8063 0x95a01ac0310006 0x42417b829100b6) (w 0x377c03383c90cd2 0x84c71681fd00ba 0xecc13388e70c4e 0x283c1a8835313fa)) (q (w 0x18643d689b313ba 0x26a40028321167e 0x16240018f0f0072 0x1c9c0188003131e) (w 0x27140e88a75006a 0x1ca01bc003131e 0xc4c789c1158e 0xd6a02dc031006e)))) (q (q (q (w 0x1eb440586f1178a 0x15041dc405f90ae 0x13fc23e80df15ee 0x17c4ed80eb0ad2) (w 0x1b6c31683bb076e 0xc6d5405f8642 0x9401c897e80c3 0x2a5459f83071352)) (q (w 0x26cc33a87490f76 0x942fd805e804b 0x19d4001898f12d2 0xdc018805b00c2) (w 0x1740628278804b 0x10cc5d989010dca 0x45412b841b164e 0xde01681710212))) (q (q (w 0x9c471680510a9d 0x1dc0b7896b00ce 0x90c109803700fe 0xb44d480350e4e) (w 0x27140e88f0f14ea 0x4f44738031024e 0xc4c78025000a 0xb7c72f89e8806f)) (q (w 0x326c3c385890db6 0x25fc29e889b129e 0x270430e89a9003a 0xc40ab89bb12d2) (w 0x263c012813d027e 0xdc37680050006 0x26cc04c8018803b 0x44c04a89a90c32)))))) (q (q (q (q (q (w 0x15144bf88cd005a 0x14109852f0a7a 0x30b40c940398dda 0x1d3c507806f15e2) (w 0x1bcc43188570f86 0x26ec2c486db0072 0xdc00e8003131e 0x263c09e813b11ce)) (q (w 0x7601880250006 0x9648c8ae30fa9 0x326a01bc0270165 0xc842618ea90f0a) (w 0x28cc012879f00e6 0x263c4e089bb12d2 0xe1400280610006 0xd600e80350712))) (q (q (w 0xef400481991a65 0x5e2004c321027a 0x34cc0f1849b014a 0x4f41de83870012) (w 0x8a447388cd1112 0x25a40f78213043e 0x1c9c0fe84731376 0x741c08005006a)) (q (w 0x7444e28a751e1e 0xc84001898f0b12 0x186443d89b28013 0x140468271031a) (w 0x7f425182371352 0x90a01cc0031e1e 0x7f401c83c50a9e 0x8dc4d480031e1e)))) (q (q (q (w 0x7d40cb83508073 0xe4473813d077a 0x26a40e8872714ea 0x741c089c5046e) (w 0xc4c78589006a 0x2600480310642 0x15bc08980131a45 0x4c00488cc8027)) (q (w 0xc78780350e4e 0x3612004c005138a 0x1994313886f04ce 0xc8433a86191366) (w 0x17a40d4401388e6 0xf0c35486b30caa 0x5fc26980e7037a 0x4c0938171031a))) (q (q (w 0x68c4d481df109e 0x1410f802d0226 0xb043a78bae8027 0x2d2c70c87f30936) (w 0x326c75a873f148e 0x14f416f8785040a 0x724009897f0986 0xe04002815712d2)) (q (w 0x233437680350cea 0xc8436d85890716 0x1e243d2883b0f3e 0x263c01880250f46) (w 0xe144dd83890006 0x2792009c01d0012 0x4c47383bd162e 0x260048003131e))))) (q (q (q (q (w 0x792009c0ab00f5 0x15f200ec1ab016a 0x12f46fe81af0036 0x26a444486570636) (w 0x2cfc18380a30e3a 0x3fc54a878110de 0x22f43dd87c10f86 0x239c09e83bd1416)) (q (w 0x1b6c1c5857f1632 0x1cc452c89c50022 0x26ec4b4822b001a 0x26740188003131e) (w 0x4646680050012 0x6e02883c50fe1 0x3c3a00ec01d1af1 0x118c4bf40358ac2))) (q (q (w 0x1430e889b1352 0x2704004899d0062 0xe46e689c48073 0x16e46680090392) (w 0x216c02ec00d1389 0x244ce805b11ce 0x271202dc003131e 0x233402d80350072)) (q (w 0xd6004899d0006 0x44468683c70411 0xe41e681c08073 0x17442e780590306) (w 0x343400e40398442 0xf1c5b5401d8222 0xffc5f7405b86de 0x34340c68043085e)))) (q (q (q (w 0x128400e805b0282 0xc401c88251616 0x244ce82211382 0x1744ce401d800a) (w 0x35544d940398012 0x18744d483f70c36 0x35e400280770062 0x1a7c1804043800a)) (q (w 0x63468682c502fe 0xc42ef843700fe 0xc41fb8be5000a 0x10c004899d095a) (w 0x239c00e8b1917de 0x263c018803910b6 0x244ce89c10006 0x119412f401d806a))) (q (q (w 0x13942f389a91d26 0x3bec5b087b51546 0x14bc26181011a92 0x2c64536897f07f2) (w 0xc8467187310022 0x23341c5898f0062 0x85402489c50db6 0x14004899d003a)) (q (w 0x344ce40358006 0x4417040398012 0x8ac7a387310b6e 0x1401a8ce30072) (w 0x740018009133a 0x24671899c8023 0x1cc45c34035800a 0x4425b80351632))))))) (q (q (q (q (q (q (w 0xd600e8009133a 0x2124313812b0a9d 0x140438e86011366 0x1f0c5628b0510de) (w 0x282c26187bb0f82 0x16dc4bf813d077a 0x338c7a387311b46 0x1b6c01a88e70b3a)) (q (w 0x740088a57138a 0x244ce8031000a 0x1b4a002c003131e 0x1a2004c0050006) (w 0xb5c50788171856 0x22d44f087650ede 0x4e46808383070e 0x75a008c0f51afa))) (q (q (w 0x1ae451e86a30d4e 0x460728010803b 0x229a018c0bd0009 0x19b4018403586ca) (w 0xb8c00485890022 0x2f433682e28023 0x46002801103fe 0x2272018c3651145)) (q (w 0x186c463403986ca 0x1446580e10056 0x141d380110087 0x1261f2889e8023) (w 0x142dc800d0c29 0x186c366405b8022 0x17e070800480bb 0x74c030c2a91629)))) (q (q (q (w 0x339c397874f10c6 0x3d41c586ed0056 0x339c09c88fa80cf 0x19c034c32104da) (w 0xc2033c38b01ea 0x1bb4397861d00c2 0xc84772406180ce 0xe2c07a806912ee)) (q (w 0x19e17180610056 0x184033889b0071 0xb8c002805f0012 0xac0018dc080c3) (w 0x185c0184067800a 0x16c03080108063 0x1c8c00e40118086 0x4401589b50ade))) (q (q (w 0x7602f861b000a 0x744c0802b00b9 0x1436981d100be 0x2a00ec2e30006) (w 0x1ac46cf4043894a 0x1af41fd8437183a 0x17667682a080b7 0x95a030c3651155)) (q (w 0x1b2a034c08100f2 0x16c2198e9b082a 0xac1fd80c700d2 0xafc074802080b7) (w 0x268402e852f0ada 0x86376802b0c3a 0x14bc57380471a31 0x2684019805d12be))))) (q (q (q (q (w 0x1b6c01287a50c3a 0x257401083850712 0x186c2c4802b135a 0x74008800500ce) (w 0x17c002816b00be 0xc405e402185c6 0x74376805b0042 0x9600180050022)) (q (w 0x94018c61b0179 0x8403080050042 0x1741cd4021800a 0x158c002802b00be) (w 0x8617180110042 0x17c064802b1551 0x960048021000a 0xac012810f1329))) (q (q (w 0x2c340f94025800a 0x12642068a4513ce 0x40c092863310d2 0x16240268d8301e2) (w 0x130c36d86591d52 0xe401a80bd0a7a 0x39400180490042 0x9416d8005003a)) (q (w 0x186c02f400385c6 0x84002802b12ee 0x17542ab8058803b 0x1cbc4a5857f0ba2) (w 0x17c00e8011044e 0xc40048003000a 0xe171800500be 0x276c07582b51b21)))) (q (q (q (w 0x76400140098b12 0x1c4421a4003800a 0x460208256800b 0x7aa00ec4b10085) (w 0x3444137848f0b5a 0xbfc24e80c28043 0x95a012c06d0406 0x2ee400a40319812)) (q (w 0xa2c0184015853e 0x13a018c2170636 0xec604825700ea 0x12ec018401d803a) (w 0x32c26b8be28063 0x1f2019c6d104de 0xc8c72240358006 0x1cec2658da71b2a))) (q (q (w 0xe609c80e50fa2 0xb600182bb0059 0x22b2021c00306b1 0x1f12023c00306b2) (w 0x296c1248c05176e 0x2ea024c6091686 0x1d8c024404d8006 0x12629d85310406)) (q (w 0x114c543804d0039 0x2712027c003041a 0x25fc297853d1c56 0x281c3794059805a) (w 0x20cc3b389e70dde 0x2edc5a4843f1062 0x114c0188889186a 0x2fc42c4858d131e)))))) (q (q (q (q (q (w 0x1b6c4e089bb0b86 0x16e00189fb11ce 0x1b6c4dd813902b1 0xc473b405d8006) (w 0x27ec47389c100b6 0x239c02e898f08a6 0xd40ca85e313f6 0x27144e082b900b2)) (q (w 0x16e001802d12fe 0x182c6d489bf1365 0x298c62086570586 0x18bc15b887912b6) (w 0x17437786f3131e 0x6544dd85e30db6 0x27144e082b900b2 0x205c3e1802d12fe))) (q (q (w 0x202c507880d13ce 0x394023803500b6 0xae411b40598006 0x1664e080590006) (w 0x6e202dc003014d 0x14fc3b38007071a 0x624011400783fe 0x371c32186450016)) (q (w 0x3afc185827b0362 0xc6c10b828b0976 0x59c52d80651112 0x39ac02d857703fe) (w 0x11c466815712fe 0xb42dc80591382 0x27140b28035000e 0x3944e085e300b6)))) (q (q (q (w 0x23340ff829d131e 0x11c0ab80591cd6 0xbe2003c02d12fe 0x4a2005c98f0272) (w 0x1a9435986b10366 0x1660018453084e 0x3c3b289dd14bd 0x4c40fc859102c2)) (q (w 0x2a416e8edc80b7 0x309401b80411986 0x22c0e281190bfe 0x1d7c3ad80c30182) (w 0x15fc2c6879d141e 0x14c429d87650ed6 0x18c52d8b2b0a5e 0x80c03682ff093a))) (q (q (w 0x114c026804f1112 0x16c473820d150e 0x19d44dd802d12fe 0x34ca02fc003075e) (w 0x30b4553877502f6 0x16440078bc312be 0x4c40fc83bd10e2 0x1da44088048801f)) (q (w 0x22c012875d0ebe 0xa22012c52f038a 0x2a414b826904a2 0x1d6c0e28c5f08e6) (w 0x3c0c39c808b0f1e 0x1d8430480c30182 0x3aac40b876f0f32 0x1b417f849d004a))))) (q (q (q (q (w 0x13402788890406 0x3c4738a8708a6 0x17c07480fb01de 0x7444e2898f075e) (w 0xb44bf80e50bc6 0xd400386751376 0x960018195008e 0x95c612801307b1)) (q (w 0xae412d825d004e 0x4e001820b08a6 0x1640fb85ab0039 0x82c22982b90d56) (w 0x4c59980498006 0x18c473898f1112 0x394213805b1d52 0x25fc29e80471376))) (q (q (w 0x1bb439986db005a 0x942dc80070cea 0x4a2026c003006a 0x17d40c883f71806) (w 0x1ad4027c003084e 0x109c1a586a90d66 0xc22982b90cea 0x26cc2bf8a3880b3)) (q (w 0x222401080b3093a 0x9740098027184a 0x1ccc36d805904b6 0x8342dc86750dda) (w 0x1f742f840598006 0x1241cc801d01c6 0x16410188890026 0x3c4738453041a)))) (q (q (q (w 0x17407480ef131e 0x14f439982b9009a 0x39421380250dda 0x26ec016897f0b72) (w 0x11c01a80070cea 0x25fa007c003032a 0x4e4dd802d00b6 0x1acc35a832d009d)) (q (w 0x7600186750d52 0xc21386c517c9 0x193c52480f2804b 0xb42138027078e) (w 0x4ca024c0030746 0x79c4d9857f0cb2 0x95c06d80490042 0xd2c0aa8025184a))) (q (q (w 0x19d42dc8427003a 0x222410b83a303fe 0x4c473898f00c6 0x25fc73588cd0a7e) (w 0x1260018157005a 0x2bc05580f70045 0x1964099857f03d6 0x9c61280211366)) (q (w 0x85c024825b04ba 0x19d40e889c5131e 0x239c031888903fe 0x39ac466853f0026) (w 0x55c016897f001e 0x3940238007006a 0x2c408d40218006 0xeb2011c67503ca))))))))) (q (q (q (q (q (q (w 0x113c3e5865b1e5e 0x300c5bd8d351912 0x7fc29f89bb0afe 0x48c06d80228093) (w 0x74012834b184a 0x239c0318889084e 0x39ac466853f0026 0xc0ab802d12fe)) (q (w 0x2ac0c28256803b 0x30941ec81eb0076 0x96c12e8349004e 0x18c4448217003a) (w 0x233429f801311ce 0x55c016897f1cd6 0xe0406b401d8006 0x1b6c3998049003a))) (q (q (w 0x239c0ff86750b72 0x39ac376853f0026 0xb44bf88cd02ae 0x3c07280210bc6) (w 0x2c0038047006a 0x11c00788cd03fe 0xaea003c02d12fe 0xb400b400b8006)) (q (w 0x4e0e886d2801f 0xd2a003c00b000d 0xc1eb40178006 0x86001811c803b) (w 0xcaa011c003084d 0xc1d140258006 0xa600180288077 0x1be2024c0030321)))) (q (q (q (w 0xc139404d8006 0x166001869c809f 0x7da02dc0030215 0xc15c405f8006) (w 0x18e00185fe80c3 0x152033c0030231 0xc0e640558006 0x1be001823280d3)) (q (w 0x532017c003005d 0x10c08240038006 0x1c005899c80e3 0x19e033825680e7) (w 0x12f462c8055007d 0x1941168004807f 0x7c4067815d1112 0x1db406888cd1cd6))) (q (q (w 0x9b40988b6d0f82 0x12dc0a789b311ce 0xb44bf81571e9a 0x1c401a8731177e) (w 0x1cc401f400580e6 0x3d0c02b8256807f 0x27c58c801d006e 0x17c355804917be)) (q (w 0xf6462c80510626 0xde398802300c2 0x28ac444857f007d 0x2334735854b028a) (w 0x239c5168091006e 0x25fc09c84c3122e 0x1cc40ab803d131e 0x9b4016800d04c6))))) (q (q (q (q (w 0x1400385fb006a 0x222202ac07100e6 0x21b46fb871d127e 0x379c6a28b050eca) (w 0x4e439883bd0b3a 0x14bc0a2888880bf 0xdc2e9803f119a 0x239c51680271632)) (q (w 0x16446a803500be 0x263c4d981390986 0x1cc401184b7007a 0x1adc00682630db6) (w 0x140038055005a 0x16171807100e6 0x26ca003c6151389 0x186c01a40238016))) (q (q (w 0xcc0114037800a 0x1cc0028675006e 0x38dc31c86ee8067 0xde3a0873b0f46) (w 0x4e13180131e1d 0xa4202ac231131d 0xd5453184090cae 0x1664ee8a0f166e)) (q (w 0x38dc31b82990099 0x13639d81f3006e 0x4e40778e7b17d1 0x9ac134804c80bf) (w 0x1d60378256809b 0x2a6404480410a5e 0x1341aa8b290f76 0x13609c819500c2)))) (q (q (q (w 0x17c026827d1199 0x215c3b287eb00d6 0x18b42c9859900b2 0x26ec36d80e50bc6) (w 0x22b40a4821b0272 0x3c009898f0086 0x1cc0198005006a 0xd343eb404d805a)) (q (w 0x1bc008405984d6 0x2184297806b006e 0x1fcc55188650ede 0x151c27040118db6) (w 0x600080fb15e6 0x20942b380b1013d 0x1bc00e820f005e 0x2a64020825700c6))) (q (q (w 0xd4c18f80110002 0x233403080591b4e 0x15fc3898af50f2e 0x5a4191867919ca) (w 0x3942f189dd13b6 0x130c4dd86db0cea 0x22b40a4821b0272 0x3c009898f0086)) (q (w 0x1cc0198005006a 0xedc1d989b3005a 0xc52000c04d0776 0x1f841f185dd1c4a) (w 0x1bba008c4c3054a 0xc8c33c8af51c6e 0x443dd87f70072 0x130c36d826b069a)))))) (q (q (q (q (q (w 0x461dd83b70272 0x159c04f85a9045d 0x1bc00e802f104a 0xdc020825700c6) (w 0x21b438a86570cb6 0x2c8c582831f0652 0x1cc33a80e513a2 0x4e426180050db6)) (q (w 0xa2200ec5df0092 0xbf441984e302b6 0x33ec158843f07ba 0x1bbc37885471c6e) (w 0x742c9859915ea 0x9f446680610022 0x1d943ca87eb00d6 0xedc1dd800110ae))) (q (q (w 0x26cc2ef8049009a 0x4e40a4821b0c36 0x26ec2618043115a 0x1b6c07285e3131e) (w 0xd4007802d0026 0x2c00280730066 0x1602d80668003 0x22b44ce80290069)) (q (w 0x384007c0010086 0xa401585fc8023 0x3a009c00f0022 0x181c000801306ca) (w 0x4008800f0056 0x460008624801f 0xec47380451111 0x5a43b28e17138a)))) (q (q (q (w 0x162409c862b0022 0xb8c01a8043115a 0xe346f64011801e 0x277c647863f06da) (w 0x151429a8cc113de 0x4e36d858903fe 0x33840978e4713d9 0x39436d858913de)) (q (w 0x385c0048764803b 0xc400c88891366 0x83409c806f012a 0x982004c02100c2) (w 0x12ac0278ac10126 0x222418d80310162 0x12c239801d0406 0x1bb45d980090a5e))) (q (q (w 0x8340ef85890c5a 0x8431588e700c2 0x26ec4d48013119a 0x270400080e50272) (w 0xd4008800f008e 0x4c29e805c8013 0x3944dd89a912fe 0x4402380010272)) (q (w 0x2601e800f0012 0xd4004800117dd 0xac1cd8034801f 0x260008009001e) (w 0x382007cd4d04c1 0x244ce40118c32 0xac1404013807a 0x4c0048993133a))))) (q (q (q (q (w 0xf44d440098002 0x3400340138002 0xdca003c0090b72 0x6616a80531b66) (w 0x15fc4448769011d 0x762278dfd02ba 0x86004873101a1 0x64735854b0039)) (q (w 0x25fc2038f3700ca 0x7c20b83191c4e 0x186401180d3096e 0x2409883bd006a) (w 0x7c44b489bb02ae 0x53c00088cd11ce 0x1c03880090042 0x1e00480690026))) (q (q (w 0x1c4c7801100a9 0x444d840078026 0x4c00389c10056 0x9a008c305000f) (w 0x6601f83b30d92 0x4410d87310029 0x106c03a40158012 0x2841488e730006)) (q (w 0x195c4d980270c4e 0xc7c133826d055a 0xd441aa81bb0e3a 0x2c1403587c310da) (w 0x35144e887650ffe 0x1b6c39881391376 0x2410d800d138a 0x199c590400380c2)))) (q (q (q (w 0xccc73986191366 0x1c001857f19fa 0x343988047006a 0x544bf80110026) (w 0xe0008009096e 0x3e000800f002d 0x15fc00d80571e85 0x3c07480051bf2)) (q (w 0xc4c03680250302 0x31641ec888900a2 0x18410d87310142 0x141d98002800b) (w 0x240088139006a 0x11c003801512fe 0x15fc03580188007 0x28ac3e1876f1112))) (q (q (w 0x9f42a587f3028a 0x25fc00188cd1cd6 0x344e28011002a 0xd400380090272) (w 0xf402381571376 0x2fbc01a400385c6 0x580010006 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h32 h44 h52 h58 h59 h60 h63 h64 h92 h96 h100 h108
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693846 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,Z792,Z1755,Z2606⟩,⟨⟨(R u100 Z183 100),Z3908,(R u100 Z183 100),(R u100 Z183 100)⟩,Z992,(R u101 Z1986 101),Z2893⟩,⟨⟨Z478,Z4001,Z478,Z478⟩,(R Z1203 u32 32),(R Z2196 u59 59),Z3201⟩,⟨⟨Z647,Z4122,Z647,Z647⟩,Z1500,Z2383,Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,(R u1 Z39 1),(R u1 Z39 1)⟩,Z816,Z1811,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3931,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1062 85),(R u100 Z2042 100),(R u121 Z2934 121)⟩,⟨⟨Z506,Z4023,Z506,Z506⟩,(R u57 (R u27 Z1239 27) 57),(R u101 Z2311 101),Z3302⟩,⟨⟨Z697,Z4141,Z697,Z697⟩,(R u96 Z1538 96),Z2409,Z3522⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z894,(R u101 Z1889 101),Z2790⟩,⟨⟨Z378,Z3951,Z378,Z378⟩,(R u85 Z1107 85),Z2064,(R u121 Z2977 121)⟩,⟨⟨Z539,Z4043,Z539,Z539⟩,(R Z1313 u58 58),Z2343,Z3325⟩,⟨⟨Z720,(R Z4162 u60 60),Z720,Z720⟩,(R u96 Z1587 96),(R Z2457 u44 44),Z3578⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,Z932,(R u101 Z1933 101),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z443 65),Z3973,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1145 21),(R (R Z2140 u44 44) u58 58),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4092,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u96 (R u92 Z1437 92) 96),Z2367,Z3399⟩,⟨Z770,(R u37 (R u1 Z1677 1) 37),Z2537,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,Z804,Z1765,Z2639⟩,⟨⟨Z188,(R Z3915 u60 60),Z188,Z188⟩,(R Z1010 u28 28),(R u101 Z1996 101),(R Z2908 u116 116)⟩,⟨⟨Z489,Z4006,Z489,Z489⟩,(R u96 Z1217 96),(R Z2219 u108 108),Z3207⟩,⟨⟨Z660,Z4127,Z660,Z660⟩,Z1518,(R u63 Z2388 63),Z3473⟩⟩,⟨⟨⟨Z61,Z3795,Z61,Z61⟩,(R u96 Z820 96),(R u100 Z1851 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z326 u5 5),Z3935,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1069 85),Z2046,(R u121 Z2938 121)⟩,⟨⟨Z513,Z4027,Z513,Z513⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2320 101),(R u96 Z3306 96)⟩,⟨⟨Z702,(R Z4145 u60 60),Z702,Z702⟩,(R u96 Z1542 96),Z2417,Z3546⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3837,(R u1 Z92 1),(R u1 Z92 1)⟩,Z899,(R u101 Z1895 101),Z2794⟩,⟨⟨Z402,Z3955,Z402,Z402⟩,(R u85 Z1111 85),(R u57 Z2076 57),(R u121 Z2981 121)⟩,⟨⟨Z547,(R Z4047 u60 60),Z547,Z547⟩,(R u92 Z1328 92),Z2347,Z3333⟩,⟨Z724,(R u96 (R u92 Z1643 92) 96),(R (R Z2461 u44 44) u64 64),Z3603⟩⟩,⟨⟨⟨Z149,Z3882,Z149,Z149⟩,(R u27 Z941 27),(R u101 Z1938 101),Z2839⟩,⟨⟨Z459,Z3979,Z459,Z459⟩,(R u85 Z1159 85),Z2161,(R u121 Z3150 121)⟩,⟨⟨Z593,(R Z4097 u60 60),Z593,Z593⟩,(R u92 (R Z1444 u91 91) 92),Z2371,Z3434⟩,⟨Z774,(R u101 (R u65 Z1703 65) 101),(R u52 Z2553 52),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,Z808,(R u100 Z1796 100),(R Z2644 u116 116)⟩,⟨⟨(R Z270 u5 5),Z3920,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1027,Z2009,(R u57 Z2924 57)⟩,⟨⟨Z496,Z4010,Z496,Z496⟩,(R u96 Z1222 96),Z2276,(R u63 Z3227 63)⟩,⟨⟨(R Z669 u69 69),Z4131,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1524 u32 32),(R u63 Z2392 63),Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R u1 Z842 1) 21),(R (R u100 Z1867 100) u116 116),Z2764⟩,⟨⟨Z335,Z3940,Z335,Z335⟩,(R u21 Z1081 21),(R u100 Z2050 100),(R u121 Z2942 121)⟩,⟨⟨(R u27 Z518 27),(R Z4031 u60 60),(R u27 Z518 27),(R u27 Z518 27)⟩,(R Z1282 u91 91),Z2330,(R u96 Z3310 96)⟩,⟨⟨Z708,Z4150,Z708,Z708⟩,Z1546,(R Z2431 u127 127),Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,Z908,(R u37 Z1906 37),Z2802⟩,⟨⟨Z406,Z3962,Z406,Z406⟩,(R u21 Z1130 21),(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨⟨(R Z561 u91 91),Z4083,(R Z561 u91 91),(R Z561 u91 91)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2354,Z3341⟩,⟨Z751,(R u96 Z1648 96),(R Z2484 u108 108),Z3635⟩⟩,⟨⟨⟨Z172,Z3896,Z172,Z172⟩,(R u27 Z956 27),Z1957,(R Z2856 u127 127)⟩,⟨⟨Z469,Z3984,Z469,Z469⟩,(R u85 Z1169 85),(R Z2167 u108 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z613 u108 108),Z4114,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u21 Z1467 21),Z2375,Z3445⟩,⟨Z778,Z1732,(R Z2589 u116 116),Z3713⟩⟩⟩,⟨⟨⟨⟨Z35,Z3769,Z35,Z35⟩,Z812,(R u100 Z1800 100),(R u52 Z2651 52)⟩,⟨⟨Z289,Z3926,Z289,Z289⟩,(R u21 Z1046 21),Z2025,(R u121 Z2930 121)⟩,⟨⟨Z502,Z4014,Z502,Z502⟩,Z1227,(R u37 Z2296 37),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z681,Z4136,Z681,Z681⟩,Z1532,(R u63 Z2399 63),Z3515⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R u65 Z868 65) 85),(R u37 Z1873 37),Z2768⟩,⟨⟨(R Z349 u69 69),Z3944,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1103 85),(R u100 Z2055 100),(R u121 Z2973 121)⟩,⟨⟨(R u27 Z522 27),Z4039,(R u27 Z522 27),(R u27 Z522 27)⟩,(R Z1309 u28 28),Z2339,Z3319⟩,⟨⟨Z716,Z4155,Z716,Z716⟩,(R u27 Z1570 27),Z2435,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,Z925,(R u37 Z1910 37),(R u63 Z2811 63)⟩,⟨⟨(R u65 Z434 65),Z3968,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1141 21),(R u121 Z2109 121),Z3105⟩,⟨⟨Z566,Z4087,Z566,Z566⟩,(R u96 (R u92 Z1432 92) 96),Z2361,Z3380⟩,⟨Z763,(R u96 Z1656 96),Z2488,Z3651⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3901,(R u100 Z177 100),(R u100 Z177 100)⟩,Z981,(R u37 Z1961 37),(R u52 Z2865 52)⟩,⟨⟨Z473,Z3996,Z473,Z473⟩,Z1182,(R (R Z2191 u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z622,Z4118,Z622,Z622⟩,(R u85 Z1482 85),Z2379,Z3454⟩,⟨Z784,(R u100 Z1751 100),(R Z2593 u116 116),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3742,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z795,Z1756,Z2613⟩,⟨⟨(R u100 Z185 100),Z3910,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u52 Z993 52),(R u101 Z1987 101),Z2899⟩,⟨⟨Z479,Z4002,Z479,Z479⟩,(R u96 Z1213 96),Z2215,Z3204⟩,⟨⟨Z648,Z4124,Z648,Z648⟩,Z1506,(R u63 Z2385 63),Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u96 Z817 96),Z1817,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z305,Z3932,Z305,Z305⟩,(R u85 Z1064 85),(R u100 Z2043 100),(R u121 Z2935 121)⟩,⟨⟨Z507,Z4024,Z507,Z507⟩,(R u57 Z1242 57),(R u101 Z2313 101),(R u96 Z3303 96)⟩,⟨⟨Z698,Z4142,Z698,Z698⟩,(R u96 Z1539 96),Z2412,Z3524⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3832,(R u1 Z89 1),(R u1 Z89 1)⟩,Z896,(R u101 Z1890 101),Z2791⟩,⟨⟨Z379,Z3952,Z379,Z379⟩,(R u85 Z1108 85),(R u57 Z2067 57),(R u121 Z2978 121)⟩,⟨⟨Z542,Z4044,Z542,Z542⟩,(R (R Z1314 u28 28) u58 58),Z2344,Z3327⟩,⟨⟨Z721,Z4163,Z721,Z721⟩,(R u96 (R u92 Z1633 92) 96),(R (R Z2458 u44 44) u64 64),Z3579⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,Z933,(R u101 Z1934 101),(R u63 Z2826 63)⟩,⟨⟨(R u65 Z446 65),Z3974,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1154,(R (R Z2141 u44 44) u58 58),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4093,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u96 (R u92 Z1438 92) 96),Z2368,Z3417⟩,⟨Z771,(R u37 (R u1 Z1678 1) 37),Z2541,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,Z805,Z1782,(R Z2641 u116 116)⟩,⟨⟨Z247,Z3916,Z247,Z247⟩,(R u92 Z1020 92),(R u101 Z1998 101),Z2909⟩,⟨⟨Z491,Z4007,Z491,Z491⟩,Z1218,(R Z2220 u108 108),Z3208⟩,⟨⟨(R Z665 u69 69),Z4128,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1519,Z2389,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z822 96),(R u100 Z1857 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z331,Z3936,Z331,Z331⟩,(R u85 (R Z1075 u69 69) 85),Z2047,(R u121 Z2939 121)⟩,⟨⟨(R u27 Z515 27),Z4028,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u121 Z1268 121),(R u101 Z2322 101),Z3307⟩,⟨⟨Z704,Z4146,Z704,Z704⟩,Z1543,Z2421,Z3547⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3840,(R u1 Z103 1),(R u1 Z103 1)⟩,Z901,(R u101 Z1898 101),Z2795⟩,⟨⟨Z403,Z3957,Z403,Z403⟩,(R u85 Z1112 85),(R u57 Z2080 57),(R u121 Z2982 121)⟩,⟨⟨Z551,Z4048,Z551,Z551⟩,Z1339,Z2348,Z3334⟩,⟨Z734,(R u96 (R u92 Z1644 92) 96),Z2465,Z3613⟩⟩,⟨⟨⟨Z155,Z3883,Z155,Z155⟩,(R u27 Z944 27),(R u101 Z1939 101),Z2842⟩,⟨⟨Z460,Z3981,Z460,Z460⟩,(R u85 Z1166 85),(R Z2164 u108 108),(R Z3155 u127 127)⟩,⟨⟨(R u92 Z594 92),(R Z4098 u60 60),(R u92 Z594 92),(R u92 Z594 92)⟩,Z1447,Z2372,Z3436⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),(R u52 Z2557 52),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z809 96),(R u100 Z1797 100),(R Z2645 u116 116)⟩,⟨⟨Z284,Z3921,Z284,Z284⟩,(R u92 Z1029 92),Z2011,(R u57 Z2925 57)⟩,⟨⟨Z498,(R Z4011 u60 60),Z498,Z498⟩,(R u96 Z1223 96),(R u37 Z2278 37),(R u63 Z3231 63)⟩,⟨⟨(R Z670 u69 69),Z4133,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1527 96),(R u63 Z2394 63),Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 (R u1 Z847 1) 21),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2765⟩,⟨⟨Z343,Z3941,Z343,Z343⟩,(R u21 Z1082 21),Z2051,(R u121 Z2943 121)⟩,⟨⟨Z519,Z4032,Z519,Z519⟩,Z1288,Z2332,(R Z3311 u127 127)⟩,⟨⟨Z710,(R Z4151 u60 60),Z710,Z710⟩,Z1553,(R Z2432 u127 127),Z3568⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,Z921,(R u37 Z1907 37),Z2803⟩,⟨⟨(R u1 Z415 1),Z3963,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1131 21),(R u121 Z2100 121),(R u92 Z3085 92)⟩,⟨⟨(R Z562 u91 91),Z4084,(R Z562 u91 91),(R Z562 u91 91)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2356,Z3351⟩,⟨Z754,(R u96 (R u92 Z1649 92) 96),Z2485,Z3639⟩⟩,⟨⟨⟨Z173,Z3897,Z173,Z173⟩,Z959,Z1958,(R Z2858 u127 127)⟩,⟨⟨Z470,Z3991,Z470,Z470⟩,(R u85 Z1170 85),Z2168,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z618,Z4115,Z618,Z618⟩,(R u85 Z1475 85),Z2376,Z3446⟩,⟨Z779,(R Z1735 u36 36),(R Z2590 u116 116),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3773,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z813 96),(R u100 Z1801 100),(R u52 Z2654 52)⟩,⟨⟨Z291,Z3927,Z291,Z291⟩,(R u21 (R Z1059 u5 5) 21),Z2026,(R u121 Z2931 121)⟩,⟨⟨Z503,Z4017,Z503,Z503⟩,(R u96 Z1228 96),Z2299,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z689,Z4137,Z689,Z689⟩,Z1533,Z2400,Z3517⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R u65 Z873 65) 85),(R u37 Z1875 37),Z2770⟩,⟨⟨Z353,Z3947,Z353,Z353⟩,(R u85 Z1104 85),(R u100 Z2056 100),(R u121 Z2974 121)⟩,⟨⟨(R u27 Z528 27),Z4040,(R u27 Z528 27),(R u27 Z528 27)⟩,(R (R Z1310 u28 28) u58 58),Z2340,Z3321⟩,⟨⟨Z717,(R Z4156 u60 60),Z717,Z717⟩,(R u63 (R u27 Z1571 27) 63),Z2437,Z3574⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,Z927,(R u37 Z1911 37),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z437 65),Z3970,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1142 21),Z2117,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z576,Z4088,Z576,Z576⟩,(R u96 (R u92 Z1433 92) 96),Z2362,Z3384⟩,⟨Z765,Z1659,(R u57 Z2490 57),Z3661⟩⟩,⟨⟨⟨Z179,Z3904,Z179,Z179⟩,(R Z983 u91 91),(R u37 Z1969 37),(R Z2883 u64 64)⟩,⟨⟨Z474,Z3997,Z474,Z474⟩,Z1194,(R (R Z2193 u44 44) u59 59),Z3192⟩,⟨⟨(R Z643 u5 5),Z4119,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1487 85),Z2380,Z3456⟩,⟨Z786,(R u100 Z1752 100),Z2594,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z798 u32 32),Z1758,(R Z2620 u59 59)⟩,⟨⟨(R u100 Z186 100),Z3911,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u52 Z999 52),(R u101 Z1988 101),(R Z2906 u116 116)⟩,⟨⟨Z484,Z4003,Z484,Z484⟩,Z1215,(R Z2217 u108 108),Z3205⟩,⟨⟨Z656,Z4125,Z656,Z656⟩,Z1507,Z2386,Z3470⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,(R u1 Z44 1),(R u1 Z44 1)⟩,Z818,(R u100 Z1845 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z308,Z3933,Z308,Z308⟩,(R u85 Z1066 85),(R u100 Z2044 100),(R u121 Z2936 121)⟩,⟨⟨Z510,Z4025,Z510,Z510⟩,(R u57 Z1245 57),(R u101 Z2316 101),Z3304⟩,⟨⟨Z700,Z4143,Z700,Z700⟩,(R u96 Z1540 96),Z2413,Z3525⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3833,(R u1 Z90 1),(R u1 Z90 1)⟩,Z897,(R u101 Z1891 101),Z2792⟩,⟨⟨Z400,Z3953,Z400,Z400⟩,(R u85 Z1109 85),(R u57 Z2070 57),(R u121 Z2979 121)⟩,⟨⟨Z543,Z4045,Z543,Z543⟩,(R u92 Z1316 92),Z2345,Z3328⟩,⟨⟨Z722,(R Z4165 u60 60),Z722,Z722⟩,(R u96 (R u92 Z1637 92) 96),(R Z2459 u64 64),Z3598⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,Z934,(R u101 Z1936 101),Z2829⟩,⟨⟨(R u65 Z450 65),Z3977,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1156 85),(R Z2142 u58 58),(R u121 Z3137 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4095,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u96 (R u92 Z1439 92) 96),Z2369,Z3432⟩,⟨Z772,(R u101 (R u65 Z1692 65) 101),(R u52 Z2542 52),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z806 96),Z1785,(R Z2642 u116 116)⟩,⟨⟨Z259,Z3918,Z259,Z259⟩,(R u92 Z1023 92),(R u101 Z1999 101),(R Z2910 u116 116)⟩,⟨⟨Z492,Z4008,Z492,Z492⟩,(R u96 Z1219 96),(R Z2221 u108 108),Z3209⟩,⟨⟨(R Z666 u69 69),Z4129,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1520,(R u63 Z2390 63),Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z823 96),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z333,(R Z3937 u60 60),Z333,Z333⟩,Z1076,(R u100 Z2048 100),(R u121 Z2940 121)⟩,⟨⟨Z516,Z4029,Z516,Z516⟩,(R u121 Z1271 121),Z2325,(R u96 Z3308 96)⟩,⟨⟨Z705,Z4148,Z705,Z705⟩,Z1544,Z2426,Z3563⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3841,(R u1 Z104 1),(R u1 Z104 1)⟩,Z903,(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨Z404,(R Z3958 u60 60),Z404,Z404⟩,Z1128,Z2086,(R u121 Z3027 121)⟩,⟨⟨Z556,Z4081,Z556,Z556⟩,(R u27 Z1352 27),Z2351,Z3337⟩,⟨Z747,(R u96 (R u92 Z1645 92) 96),(R Z2482 u108 108),Z3620⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,(R u27 Z945 27),(R u101 Z1940 101),Z2851⟩,⟨⟨Z462,Z3982,Z462,Z462⟩,(R u85 Z1167 85),(R Z2165 u108 108),Z3158⟩,⟨⟨(R u92 Z603 92),Z4099,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u21 Z1449 21),Z2373,Z3437⟩,⟨Z776,Z1712,(R Z2566 u58 58),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,Z810,(R u100 Z1798 100),Z2646⟩,⟨⟨Z287,Z3922,Z287,Z287⟩,(R Z1038 u116 116),Z2019,(R u57 Z2928 57)⟩,⟨⟨Z500,(R Z4012 u60 60),Z500,Z500⟩,(R u96 Z1225 96),(R u37 Z2287 37),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,(R u96 Z1529 96),Z2395,Z3508⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R u1 Z849 1) 21),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2766⟩,⟨⟨Z344,Z3942,Z344,Z344⟩,(R u21 Z1083 21),Z2053,(R u121 Z2944 121)⟩,⟨⟨(R u27 Z520 27),Z4036,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1294,Z2333,Z3317⟩,⟨⟨Z714,Z4152,Z714,Z714⟩,(R u27 Z1565 27),(R Z2433 u127 127),Z3569⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,Z922,(R u37 Z1908 37),Z2804⟩,⟨⟨(R u1 Z417 1),Z3964,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1133 21),(R u121 Z2102 121),(R u92 Z3091 92)⟩,⟨⟨(R Z563 u91 91),Z4085,(R Z563 u91 91),(R Z563 u91 91)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2358,Z3372⟩,⟨Z755,(R u96 (R u92 Z1650 92) 96),(R Z2486 u108 108),Z3645⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3899,(R u100 Z174 100),(R u100 Z174 100)⟩,Z969,(R u37 Z1959 37),Z2859⟩,⟨⟨Z471,Z3992,Z471,Z471⟩,(R u85 Z1171 85),(R Z2169 u108 108),(R Z3182 u64 64)⟩,⟨⟨Z619,Z4116,Z619,Z619⟩,(R u85 Z1478 85),Z2377,Z3449⟩,⟨Z781,(R u100 Z1749 100),(R Z2591 u116 116),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,Z814,Z1808,(R u52 Z2660 52)⟩,⟨⟨Z293,Z3929,Z293,Z293⟩,(R u85 Z1060 85),Z2031,(R u121 Z2932 121)⟩,⟨⟨Z504,Z4020,Z504,Z504⟩,Z1231,(R u101 Z2304 101),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z693,(R Z4138 u60 60),Z693,Z693⟩,Z1536,(R u63 Z2401 63),Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R u65 Z875 65) 85),(R u37 Z1879 37),Z2771⟩,⟨⟨Z366,Z3948,Z366,Z366⟩,(R u85 Z1105 85),Z2057,(R u121 Z2975 121)⟩,⟨⟨(R u27 Z531 27),Z4041,(R u27 Z531 27),(R u27 Z531 27)⟩,(R (R Z1311 u28 28) u58 58),Z2341,Z3322⟩,⟨⟨Z718,(R Z4157 u60 60),Z718,Z718⟩,(R u63 (R u27 Z1572 27) 63),Z2439,Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,Z929,(R u37 Z1912 37),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z440 65),Z3971,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1143 21),(R (R Z2138 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨(R Z586 u28 28),Z4089,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u92 Z1435 92),Z2365,Z3394⟩,⟨Z767,(R u37 (R u1 Z1666 1) 37),Z2511,Z3663⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3905,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z988 u91 91),(R u37 Z1970 37),Z2888⟩,⟨⟨Z475,Z3998,Z475,Z475⟩,Z1195,(R (R Z2194 u44 44) u59 59),Z3198⟩,⟨⟨(R Z644 u5 5),Z4120,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1493 85),Z2381,Z3458⟩,⟨Z788,(R u100 Z1753 100),(R u52 Z2598 52),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z801 u32 32),Z1763,Z2636⟩,⟨⟨(R u100 Z187 100),Z3914,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u52 Z1005 52),(R u101 Z1995 101),(R Z2907 u116 116)⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,(R u96 Z1216 96),(R Z2218 u108 108),Z3206⟩,⟨⟨Z657,Z4126,Z657,Z657⟩,Z1517,Z2387,Z3471⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z819 96),(R u100 Z1848 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z309,Z3934,Z309,Z309⟩,(R u85 Z1068 85),Z2045,(R u121 Z2937 121)⟩,⟨⟨Z512,Z4026,Z512,Z512⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2317 101),(R u96 Z3305 96)⟩,⟨⟨Z701,Z4144,Z701,Z701⟩,(R u96 Z1541 96),Z2415,Z3540⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3835,(R u1 Z91 1),(R u1 Z91 1)⟩,Z898,(R u101 Z1894 101),Z2793⟩,⟨⟨Z401,Z3954,Z401,Z401⟩,(R u85 Z1110 85),(R u57 Z2074 57),(R u121 Z2980 121)⟩,⟨⟨Z545,Z4046,Z545,Z545⟩,(R u92 Z1317 92),Z2346,Z3331⟩,⟨Z723,(R u96 (R u92 Z1639 92) 96),(R (R Z2460 u44 44) u64 64),Z3602⟩⟩,⟨⟨⟨Z146,Z3881,Z146,Z146⟩,Z936,(R u101 Z1937 101),Z2838⟩,⟨⟨Z455,(R Z3978 u60 60),Z455,Z455⟩,(R u85 Z1157 85),(R (R Z2143 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4096,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u92 Z1440 92),Z2370,Z3433⟩,⟨Z773,(R u101 (R u65 Z1698 65) 101),Z2547,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,Z807,(R Z1788 u36 36),(R Z2643 u116 116)⟩,⟨⟨Z261,Z3919,Z261,Z261⟩,(R u92 Z1026 92),(R u101 Z2000 101),(R Z2911 u116 116)⟩,⟨⟨Z495,Z4009,Z495,Z495⟩,Z1220,Z2222,Z3210⟩,⟨⟨(R Z668 u69 69),(R Z4130 u60 60),(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1521 u32 32),Z2391,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R u1 Z836 1) 21),(R (R u100 Z1866 100) u108 108),Z2753⟩,⟨⟨Z334,Z3938,Z334,Z334⟩,(R u21 Z1078 21),(R u100 Z2049 100),(R u121 Z2941 121)⟩,⟨⟨Z517,Z4030,Z517,Z517⟩,(R u121 Z1280 121),Z2329,(R u96 Z3309 96)⟩,⟨⟨Z706,Z4149,Z706,Z706⟩,Z1545,(R Z2429 u127 127),Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,Z906,Z1905,Z2797⟩,⟨⟨Z405,Z3959,Z405,Z405⟩,Z1129,(R u121 Z2093 121),(R u121 Z3028 121)⟩,⟨⟨(R Z559 u91 91),Z4082,(R Z559 u91 91),(R Z559 u91 91)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2353,Z3339⟩,⟨Z749,(R u96 Z1647 96),(R Z2483 u108 108),Z3632⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3886,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u27 Z954 27),(R u101 Z1941 101),(R Z2853 u127 127)⟩,⟨⟨Z463,Z3983,Z463,Z463⟩,(R u85 Z1168 85),(R Z2166 u108 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u92 Z605 92),Z4100,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u21 Z1456 21),Z2374,Z3439⟩,⟨Z777,Z1729,(R Z2588 u116 116),Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3764,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u96 Z811 96),(R u100 Z1799 100),(R u52 Z2648 52)⟩,⟨⟨Z288,Z3923,Z288,Z288⟩,(R u21 Z1044 21),Z2020,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z501,Z4013,Z501,Z501⟩,(R u96 Z1226 96),(R u37 Z2291 37),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z677,Z4135,Z677,Z677⟩,(R u96 Z1530 96),(R u63 Z2398 63),Z3512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R u65 Z862 65) 85),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2767⟩,⟨⟨Z346,Z3943,Z346,Z346⟩,(R u21 Z1085 21),(R u100 Z2054 100),(R u121 Z2945 121)⟩,⟨⟨Z521,Z4037,Z521,Z521⟩,Z1305,Z2335,Z3318⟩,⟨⟨Z715,Z4154,Z715,Z715⟩,(R u63 (R u27 Z1566 27) 63),(R Z2434 u127 127),Z3570⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,Z924,(R u37 Z1909 37),Z2806⟩,⟨⟨(R u1 Z421 1),Z3967,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1140 21),(R u121 Z2106 121),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z565,Z4086,Z565,Z565⟩,(R u96 (R u92 Z1431 92) 96),Z2359,Z3375⟩,⟨Z757,(R u96 (R u92 Z1651 92) 96),(R Z2487 u108 108),Z3649⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3900,(R u100 Z176 100),(R u100 Z176 100)⟩,Z972,(R u37 Z1960 37),Z2862⟩,⟨⟨Z472,Z3995,Z472,Z472⟩,Z1180,Z2170,(R Z3183 u58 58)⟩,⟨⟨Z621,Z4117,Z621,Z621⟩,(R u85 Z1481 85),Z2378,Z3451⟩,⟨Z782,(R u100 Z1750 100),Z2592,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z815 96),Z1809,(R (R u52 (R Z2671 u36 36) 52) u60 60)⟩,⟨⟨(R Z296 u69 69),Z3930,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1061 85),(R Z2034 u36 36),(R u121 Z2933 121)⟩,⟨⟨Z505,Z4021,Z505,Z505⟩,Z1235,(R u101 Z2310 101),Z3301⟩,⟨⟨Z694,Z4139,Z694,Z694⟩,(R u96 Z1537 96),(R u63 Z2402 63),Z3521⟩⟩,⟨⟨⟨Z87,Z3829,Z87,Z87⟩,Z883,(R u37 (R Z1888 u5 5) 37),Z2776⟩,⟨⟨Z374,Z3950,Z374,Z374⟩,(R u85 Z1106 85),Z2061,(R u121 Z2976 121)⟩,⟨⟨(R u27 Z532 27),Z4042,(R u27 Z532 27),(R u27 Z532 27)⟩,(R (R Z1312 u28 28) u58 58),Z2342,Z3323⟩,⟨⟨Z719,Z4158,Z719,Z719⟩,(R u96 Z1582 96),(R (R Z2456 u44 44) u64 64),Z3577⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R u65 Z129 65),(R u65 Z129 65)⟩,Z930,(R u101 Z1932 101),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z441 65),Z3972,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1144 21),(R Z2139 u44 44),(R u57 Z3112 57)⟩,⟨⟨(R Z587 u44 44),Z4090,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u92 Z1436 92),Z2366,Z3395⟩,⟨Z768,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3665⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3907,(R u100 Z182 100),(R u100 Z182 100)⟩,Z989,(R u101 Z1985 101),Z2889⟩,⟨⟨Z476,Z4000,Z476,Z476⟩,Z1201,(R (R Z2195 u44 44) u59 59),Z3200⟩,⟨⟨Z645,(R Z4121 u60 60),Z645,Z645⟩,Z1496,Z2382,Z3463⟩,⟨Z790,(R u100 Z1754 100),(R u52 Z2604 52),Z3724⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
