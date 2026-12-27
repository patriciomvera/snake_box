import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2705605 : Store4 := (node (node (node (node (node (lf 57349) (lf 1450033) (lf 6241869907) (lf 3342697)) (node (lf 112709673787525) (lf 139100906021045) (lf 9445746397715736690848) (lf 126455917625396)) (node (lf 13745439023113) (lf 47833655336967) (lf 140203907735727) (lf 13745439023113)) (node (lf 96218610196615) (lf 1712209) (lf 141304224555201) (lf 96218610196615))) (node (node (lf 13221568645) (lf 132504104607913) (lf 8389402717) (lf 123154966773776)) (node (lf 84672462880915) (lf 106115691405495) (lf 15973802150) (lf 117660629778496)) (node (lf 14631002258) (lf 4899528773) (lf 1153054011731837136) (lf 14631002258)) (node (lf 216195324652584968) (lf 132506252353741) (lf 3211543) (lf 216195324652584968))) (node (node (lf 13355786375) (lf 1499191) (lf 53332690001999) (lf 138548666662936)) (node (lf 99516071190675) (lf 106115691421857) (lf 925737) (lf 123159530176596)) (node (lf 53330676293649) (lf 1695949) (lf 1876149) (lf 53330676293649)) (node (lf 4094042157) (lf 50583239802900) (lf 3162431) (lf 4094042157))) (node (node (lf 84122371432581) (lf 1548349) (lf 1843297) (lf 100066832859176)) (node (lf 47832446984199) (lf 46734143692805) (lf 132507057627309) (lf 139653010145376)) (node (lf 95119098552453) (lf 15906611405) (lf 69827176546366) (lf 95119098552453)) (node (lf 4228259887) (lf 122060287959190) (lf 3342667) (lf 4228259887)))) (node (node (node (lf 1204357) (lf 35737416605737) (lf 14832853147) (lf 3342701)) (node (lf 1771031555610981269512) (lf 139100905971885) (lf 55531981545509) (lf 105565330604086)) (node (lf 17593863929864) (lf 118211393167559) (lf 140203773255855) (lf 17593863929864)) (node (lf 127004935774343) (lf 62128917192781) (lf 1157563658807279808) (lf 127004935774343))) (node (node (lf 13221666949) (lf 3959857203) (lf 8389369933) (lf 1245208)) (node (lf 3556941843) (lf 140200686117039) (lf 843877) (lf 131954281152576)) (node (lf 6241394709) (lf 114912455614601) (lf 1153054011597390000) (lf 6241394709)) (node (lf 96768366002340) (lf 132506252353681) (lf 3227941) (lf 96768366002340))) (node (node (lf 13356032135) (lf 30239925518358) (lf 69825364418639) (lf 1490998)) (node (lf 117110136316053) (lf 106115557105825) (lf 1941613) (lf 138552693194836)) (node (lf 123708011454609) (lf 5436448837) (lf 8389615675) (lf 123708011454609)) (node (lf 7315365933) (lf 14832804037) (lf 3309887) (lf 7315365933))) (node (node (lf 110511187370117) (lf 68723570860085) (lf 53332622934048) (lf 117659019165736)) (node (lf 100615582834835) (lf 11953940561512800755716) (lf 1135039063399170220) (lf 139653278580836)) (node (lf 125905424130181) (lf 6376005711) (lf 140754603065534) (lf 125905424130181)) (node (lf 7449468967) (lf 119311441764553) (lf 3227987) (lf 7449468967)))) (node (node (node (lf 2483101701) (lf 132503030849705) (lf 53332555817045) (lf 3252619)) (node (lf 7674638256168252833928) (lf 69823350956091) (lf 486444291670442020) (lf 123157516910646)) (node (lf 720660063086346376) (lf 127007083520135) (lf 1144045712428351662) (lf 720660063086346376)) (node (lf 1035923583082487942) (lf 62128917192721) (lf 3227907) (lf 1035923583082487942))) (node (node (lf 1543577607) (lf 33538661720085) (lf 139103322218709) (lf 105563317338136)) (node (lf 5704458261) (lf 1581121) (lf 843849) (lf 117661166649416)) (node (lf 2214797329) (lf 936859236700815496) (lf 811091) (lf 2214797329)) (node (lf 385069) (lf 6107603027) (lf 3211559) (lf 385069))) (node (node (lf 22541666230281) (lf 12752183446) (lf 123710025195735) (lf 1753174)) (node (lf 954862087250813060) (lf 1153027620231151792) (lf 68726792429645) (lf 126458199326806)) (node (lf 1351717) (lf 7315497029) (lf 68726792364093) (lf 1351717)) (node (lf 12684992677) (lf 51682885648454) (lf 3227973) (lf 12684992677))) (node (node (lf 110512261177481) (lf 68723839311925) (lf 123710025179297) (lf 131952670539816)) (node (lf 118209782161559) (lf 125908377215173) (lf 69826572574767) (lf 138554572243056)) (node (lf 1026919682631049348) (lf 7449862223) (lf 141304359002353) (lf 1026919682631049348)) (node (lf 11879702695) (lf 119311441666201) (lf 3318163) (lf 11879702695)))) (node (node (node (lf 4630814725) (lf 132503030833321) (lf 53332555767885) (lf 1179664)) (node (lf 5570224147) (lf 69823216705591) (lf 6912794663) (lf 138550679928886)) (node (lf 972865490711134344) (lf 963883583378350214) (lf 62129856946225) (lf 972865490711134344)) (node (lf 22542605918217) (lf 132506252353743) (lf 3326211) (lf 22542605918217))) (node (node (lf 4764917767) (lf 270245118056103956) (lf 1135028616763703500) (lf 123155503644696)) (node (lf 3556941829) (lf 35738289143840) (lf 7584129097) (lf 131954818023496)) (node (lf 6509830161) (lf 647245) (lf 2072805) (lf 6509830161)) (node (lf 1532077) (lf 12470404365078758055954) (lf 3244331) (lf 1532077))) (node (node (lf 84122371432583) (lf 12819341499) (lf 140202833862863) (lf 1966192)) (node (lf 30238247673863) (lf 1153027620096835744) (lf 132507057823949) (lf 125359358771296)) (node (lf 55528894275589) (lf 15906513101) (lf 68726725247036) (lf 55528894275589)) (node (lf 15906218125) (lf 122610110881943) (lf 3342663) (lf 15906218125))) (node (node (lf 7379454313395251101828) (lf 8389107765) (lf 9445746397716005191888) (lf 105565196386356)) (node (lf 963853893275631750) (lf 1026937276964839556) (lf 140203907735783) (lf 963853893275631750)) (node (lf 56628540203047) (lf 14027448463) (lf 141304358904001) (lf 56628540203047)) (node (lf 12819226791) (lf 123709622395033) (lf 3309923) (lf 12819226791))))) (node (node (node (node (lf 155653) (lf 35737416622121) (lf 6376087635) (lf 3178861)) (node (lf 112161729937549) (lf 106115557138605) (lf 9445746396616225063072) (lf 131953475846196)) (node (lf 144128933447761928) (lf 56630687948871) (lf 140203773452495) (lf 144128933447761928)) (node (lf 127005338443943) (lf 53331750412361) (lf 141303419248833) (lf 127005338443943))) (node (node (lf 10000375941) (lf 132503030800529) (lf 68725718556749) (lf 126453501706256)) (node (lf 1220629) (lf 140200686117051) (lf 130857387475110) (lf 123158187999296)) (node (lf 14631256219) (lf 40136939708425) (lf 1153054011731837104) (lf 14631256219)) (node (lf 97318121824421) (lf 132506252353737) (lf 3277079) (lf 97318121824421))) (node (node (lf 11208351879) (lf 34638307680279) (lf 69825498701911) (lf 139648178307096)) (node (lf 117108257235091) (lf 141300197744829) (lf 7583899689) (lf 125358553464916)) (node (lf 106113677861009) (lf 1794253) (lf 1745077) (lf 106113677861009)) (node (lf 7315267629) (lf 46734747664404) (lf 3211583) (lf 7315267629))) (node (node (lf 92918464454789) (lf 35738222026805) (lf 53332690051105) (lf 105564391079976)) (node (lf 10256632912558071889926) (lf 55531042086981) (lf 139104127590605) (lf 126459138850916)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 69827176415294) (lf 125905692598437)) (node (lf 7449485359) (lf 118761685827734) (lf 3211601) (lf 7449485359)))) (node (node (node (lf 1204359) (lf 35737416605713) (lf 14967070875) (lf 3211631)) (node (lf 6493974569610265067656) (lf 1135011022429913260) (lf 7315693637) (lf 109963377180726)) (node (lf 88520954929301) (lf 127007486189767) (lf 1144046262788341966) (lf 88520954929301)) (node (lf 127005875364007) (lf 53331750395921) (lf 3162371) (lf 127005875364007))) (node (node (lf 13221798021) (lf 3557187603) (lf 123709890978005) (lf 92369177608216)) (node (lf 5704425491) (lf 140200551866551) (lf 925799) (lf 138551351017536)) (node (lf 6241624097) (lf 119310502109321) (lf 1007715) (lf 6241624097)) (node (lf 92919873962120) (lf 8265082710607389065360) (lf 3309861) (lf 92919873962120))) (node (node (lf 1122313) (lf 105015642742935) (lf 12913153249393756520526) (lf 1572928)) (node (lf 954846693886673028) (lf 141300197728433) (lf 68727060930661) (lf 139652204838996)) (node (lf 105563922038928) (lf 6241787981) (lf 8523833435) (lf 105563922038928)) (node (lf 11879686309) (lf 14295802005) (lf 3350935) (lf 11879686309))) (node (node (lf 110512261111941) (lf 8389107771) (lf 53332622835744) (lf 123156577386536)) (node (lf 118207768879251) (lf 117111747322053) (lf 1135037413527748780) (lf 131956831289446)) (node (lf 99517413499013) (lf 7449747535) (lf 140754602934462) (lf 99517413499013)) (node (lf 4228243471) (lf 119311441764505) (lf 3277139) (lf 4228243471)))) (node (node (node (lf 4630585349) (lf 106114751783057) (lf 68725987057755) (lf 3187075)) (node (lf 1204243) (lf 35738356211759) (lf 129757741613220) (lf 125356540198966)) (node (lf 7969714099905612644488) (lf 127008023109831) (lf 1974385) (lf 7969714099905612644488)) (node (lf 1035927981531652230) (lf 101553901283135817486237712) (lf 3252619) (lf 1035927981531652230))) (node (node (lf 2617319431) (lf 32988906012708) (lf 139103322218701) (lf 109961363914776)) (node (lf 29138736029701) (lf 35738356260897) (lf 843817) (lf 123158724870216)) (node (lf 4362346521) (lf 972888033719779464) (lf 811059) (lf 4362346521)) (node (lf 483373) (lf 5704933395) (lf 3309863) (lf 483373))) (node (node (lf 40133852274697) (lf 12282282134) (lf 140202833862875) (lf 1835104)) (node (lf 1237015) (lf 1153027620231151776) (lf 68726792429613) (lf 131955757547606)) (node (lf 29140078370853) (lf 7315628109) (lf 68727664902236) (lf 29140078370853)) (node (lf 11611185293) (lf 51682885648406) (lf 3293509) (lf 11611185293))) (node (node (lf 110512261243017) (lf 68723839311917) (lf 141302345490593) (lf 138549740404776)) (node (lf 118209782145171) (lf 117111478853765) (lf 69826438291535) (lf 139654083887216)) (node (lf 1368103) (lf 14027448519) (lf 141304359002337) (lf 1368103)) (node (lf 12819243183) (lf 123709622493385) (lf 3162467) (lf 12819243183)))) (node (node (node (lf 9463472261) (lf 106114751766673) (lf 68725987057749) (lf 92368640737296)) (node (lf 10134659219) (lf 69823216672815) (lf 56631493189671) (lf 139650191573046)) (node (lf 972865490711117960) (lf 1035941177416278150) (lf 132507192107217) (lf 972865490711117960)) (node (lf 2751782949) (lf 123709085556937) (lf 3350935) (lf 2751782949))) (node (node (lf 4765048839) (lf 32988905898004) (lf 1826911) (lf 125354526933016)) (node (lf 5704425477) (lf 35738289045536) (lf 827465) (lf 138551887888456)) (node (lf 6510092321) (lf 745549) (lf 2072789) (lf 6510092321)) (node (lf 1532079) (lf 1744981) (lf 3260715) (lf 1532079))) (node (node (lf 92919001325703) (lf 12685107355) (lf 140202699612375) (lf 2064508)) (node (lf 47830433718279) (lf 1613893) (lf 132507057823917) (lf 126458870415456)) (node (lf 10773348923201055662084) (lf 14832738501) (lf 1153060608667254972) (lf 10773348923201055662084)) (node (lf 8707709976289488437388) (lf 122609976533143) (lf 3195211) (lf 8707709976289488437388))) (node (node (lf 7379454317793767399558) (lf 8389107757) (lf 8302034753247350751392) (lf 109963242962996)) (node (lf 963870385950048390) (lf 1630279) (lf 132507192058063) (lf 963870385950048390)) (node (lf 56628540137479) (lf 14966972615) (lf 141304358772929) (lf 56628540137479)) (node (lf 11745419407) (lf 1008925627905638552) (lf 3342691) (lf 11745419407))))) (node (node (node (node (lf 141838207991812) (lf 35737416622097) (lf 4501428942933745877018) (lf 3244397)) (node (lf 112161729912964) (lf 139101174472885) (lf 194620404039779) (lf 138550545711156)) (node (lf 17593863946260) (lf 56630687883271) (lf 140203773452463) (lf 17593863946260)) (node (lf 100616656707719) (lf 62128917192783) (lf 1157564759124345056) (lf 100616656707719))) (node (node (lf 11074117765) (lf 132504104607889) (lf 6241820749) (lf 131951059927056)) (node (lf 29138736029715) (lf 106115691372719) (lf 15503769766) (lf 125357211287616)) (node (lf 4093911067) (lf 114912455614661) (lf 9445818464107209818288) (lf 4093911067)) (node (lf 97318121808009) (lf 123709085524113) (lf 3178789) (lf 97318121808009))) (node (node (lf 11208417415) (lf 34088551858214) (lf 69825498701903) (lf 1376296)) (node (lf 99516071190661) (lf 106115691323553) (lf 598057) (lf 126458065109076)) (node (lf 123705863905425) (lf 1794255) (lf 8523849851) (lf 123705863905425)) (node (lf 4094009381) (lf 414377900465750036) (lf 3244351) (lf 4094009381))) (node (node (lf 110510650499205) (lf 68723839311931) (lf 53332555735073) (lf 109962437656616)) (node (lf 10256777027746147745798) (lf 46734412128261) (lf 139104127393965) (lf 131956697071716)) (node (lf 99517145063557) (lf 1695823) (lf 69826371108926) (lf 99517145063557)) (node (lf 4228243495) (lf 122060220711062) (lf 3293521) (lf 4228243495)))) (node (node (node (lf 9798992004) (lf 35737416572945) (lf 122060556427418) (lf 3285391)) (node (lf 7674566190327676371080) (lf 1564735) (lf 6778560549) (lf 116560447045686)) (node (lf 119307817394327) (lf 127008023060679) (lf 1080995317645164718) (lf 119307817394327)) (node (lf 127005875298439) (lf 62128917192777) (lf 3187075) (lf 127005875298439))) (node (node (lf 7231862348606289805445) (lf 3691405331) (lf 139103322218715) (lf 98966247473176)) (node (lf 46732801122323) (lf 140200551833775) (lf 7584145481) (lf 139650862661696)) (node (lf 4093812749) (lf 972891882211819716) (lf 1007699) (lf 4093812749)) (node (lf 96768366002312) (lf 8855378520966094717072) (lf 3326245) (lf 96768366002312))) (node (node (lf 22541666164743) (lf 104465886920854) (lf 12913288357932669026382) (lf 1638472)) (node (lf 954862087250813074) (lf 141300197728417) (lf 68727060930637) (lf 123159664394326)) (node (lf 123156108083344) (lf 7315529805) (lf 8523833403) (lf 123156108083344)) (node (lf 12685025453) (lf 990910679573102740) (lf 3178821) (lf 12685025453))) (node (node (lf 92919001391241) (lf 35738221977645) (lf 53332488618016) (lf 125355600674856)) (node (lf 100615582834823) (lf 125907840344261) (lf 1957999) (lf 138553901154406)) (node (lf 810742502202318980) (lf 6375989319) (lf 1153061708313116862) (lf 810742502202318980)) (node (lf 7449600047) (lf 123709622509769) (lf 3211615) (lf 7449600047)))) (node (node (node (lf 2483200005) (lf 132504104607919) (lf 68725718605909) (lf 3219847)) (node (lf 1543675923) (lf 69823350956087) (lf 1892455) (lf 126456051843126)) (node (lf 972865490711134356) (lf 118211393151111) (lf 7584211053) (lf 972865490711134356)) (node (lf 1384489) (lf 123709085573321) (lf 3260675) (lf 1384489))) (node (node (lf 4764803079) (lf 32988906012692) (lf 1008927827197329612) (lf 116558433779736)) (node (lf 46730922074117) (lf 35738221944865) (lf 6912811049) (lf 125357748158536)) (node (lf 6509830169) (lf 972891882211819656) (lf 679987) (lf 6509830169)) (node (lf 163831125229612) (lf 6107619411) (lf 3162411) (lf 163831125229612))) (node (node (lf 40134926082057) (lf 104465886920854) (lf 123710025162959) (lf 1867876)) (node (lf 30238247673875) (lf 9445602264933595480224) (lf 13429734148748914294828) (lf 138552827412566)) (node (lf 29139809902597) (lf 14027432133) (lf 68727664902204) (lf 29139809902597)) (node (lf 15906218149) (lf 47834259308566) (lf 3227975) (lf 15906218149))) (node (node (lf 6198790635083801870468) (lf 8389140541) (lf 123709890961569) (lf 139649252048936)) (node (lf 118209782145159) (lf 125907571875973) (lf 69826438291503) (lf 139654889193596)) (node (lf 30239724216359) (lf 14966989007) (lf 141304359002305) (lf 30239724216359)) (node (lf 11879702671) (lf 123709622493337) (lf 3195235) (lf 11879702671)))) (node (node (node (lf 10000343173) (lf 132504104607917) (lf 6510321749) (lf 109960827043856)) (node (lf 10403094675) (lf 11732417495893935570990) (lf 131407143297191) (lf 109964048269376)) (node (lf 120409073868947) (lf 1035945575865442438) (lf 132507192107185) (lf 120409073868947)) (node (lf 3288670247) (lf 132505178579145) (lf 3326217) (lf 3288670247))) (node (node (lf 10134560903) (lf 103915996881045) (lf 53332690034775) (lf 126454038577176)) (node (lf 5704687637) (lf 35738154827808) (lf 827433) (lf 139651399532616)) (node (lf 35736342700049) (lf 745551) (lf 2072757) (lf 35736342700049)) (node (lf 12483674284) (lf 51132995510293) (lf 3309867) (lf 12483674284))) (node (node (lf 110511187370119) (lf 12819325083) (lf 140202699579599) (lf 2080894)) (node (lf 47832447000599) (lf 46734412161093) (lf 139104396091597) (lf 131956428636256)) (node (lf 10773348927599370608644) (lf 15906480325) (lf 2089087) (lf 10773348927599370608644)) (node (lf 1433647) (lf 122060287959238) (lf 3244363) (lf 1433647))) (node (node (lf 7379454317793767399556) (lf 106115557187765) (lf 9445746397716005191840) (lf 123157382692916)) (node (lf 1253401) (lf 47834058006599) (lf 132507192058031) (lf 1253401)) (node (lf 10847144907794660253702) (lf 16040714439) (lf 141304224686305) (lf 10847144907794660253702)) (node (lf 16040452263) (lf 1794139) (lf 3211625) (lf 16040452263))))) (node (node (node (node (lf 1106053) (lf 62126769446959) (lf 14967087323) (lf 3309933)) (node (lf 113261375774854) (lf 139101174472877) (lf 1876069) (lf 139650057355316)) (node (lf 13745371906056) (lf 12027736546106405347334) (lf 131407143362735) (lf 13745371906056)) (node (lf 127005875314855) (lf 53331750395977) (lf 1157564759124345024) (lf 127005875314855))) (node (node (lf 11074183301) (lf 3691421747) (lf 8389369941) (lf 139647641436176)) (node (lf 46730922074131) (lf 140200686117047) (lf 7584145509) (lf 126456722931776)) (node (lf 4093911061) (lf 110514274869385) (lf 1153054011731607728) (lf 4093911061)) (node (lf 792726454291169416) (lf 132505178546321) (lf 3195173) (lf 792726454291169416))) (node (node (lf 13355901063) (lf 34088551858198) (lf 69825364451415) (lf 1474612)) (node (lf 117108257235077) (lf 141300197744801) (lf 13282160192310947151912) (lf 131955623329876)) (node (lf 123708011454617) (lf 14631420108) (lf 8389615707) (lf 123708011454617)) (node (lf 7315234853) (lf 50583239688212) (lf 3277119) (lf 7315234853))) (node (node (lf 92919001325701) (lf 4094124085) (lf 53332622934096) (lf 116559507521576)) (node (lf 10256777044238822162438) (lf 55531042021381) (lf 1080994217999302828) (lf 138553766936676)) (node (lf 125906229469349) (lf 5436465223) (lf 140754603065566) (lf 125906229469349)) (node (lf 3154436111) (lf 123709622509781) (lf 3162451) (lf 3154436111)))) (node (node (node (lf 1409359877) (lf 106114751783081) (lf 1810525) (lf 3342703)) (node (lf 7674638247921714299016) (lf 35738356244535) (lf 59930162274341) (lf 117659958689846)) (node (lf 119307817394313) (lf 118210990497927) (lf 1144046262788145326) (lf 119307817394313)) (node (lf 819750800968704134) (lf 53331750363153) (lf 3195139) (lf 819750800968704134))) (node (node (lf 1105927) (lf 1482805) (lf 123709890928845) (lf 100065759117336)) (node (lf 3556974613) (lf 1144019321196298414) (lf 7584145449) (lf 116561655005256)) (node (lf 1318945) (lf 7969930299079227113608) (lf 1007667) (lf 1318945)) (node (lf 96768365985928) (lf 5839167571) (lf 3162407) (lf 96768365985928))) (node (node (lf 40133852209159) (lf 12752183462) (lf 12913288357382577635406) (lf 1736788)) (node (lf 954862087049461892) (lf 869299194305052832) (lf 68727060930605) (lf 125358687682646)) (node (lf 123158188531856) (lf 6241755205) (lf 2072701) (lf 123158188531856)) (node (lf 15906250925) (lf 1761367) (lf 3195205) (lf 15906250925))) (node (node (lf 110511187435657) (lf 4362575925) (lf 123710025212065) (lf 126455112319016)) (node (lf 118207768879239) (lf 112713432342661) (lf 69826572574799) (lf 139653412798566)) (node (lf 1026919682631073957) (lf 7449731143) (lf 140203706269886) (lf 1026919682631073957)) (node (lf 4058562945784431820814) (lf 123709622509721) (lf 3293535) (lf 4058562945784431820814)))) (node (node (node (lf 4630683653) (lf 106114751766697) (lf 8389369947) (lf 83572547584016)) (node (lf 3422740499) (lf 69823350956079) (lf 7449927751) (lf 131953610063926)) (node (lf 972861642219094152) (lf 127008023044231) (lf 62129856946257) (lf 972861642219094152)) (node (lf 26940786663461) (lf 132505178595529) (lf 3293443) (lf 26940786663461))) (node (node (lf 2617434119) (lf 29140413874196) (lf 1135030266232520908) (lf 117657945423896)) (node (lf 46732801155093) (lf 35738289143856) (lf 925797) (lf 126457259802696)) (node (lf 4362346513) (lf 972891882211803272) (lf 67076786634802) (lf 4362346513)) (node (lf 1433773) (lf 5839151123) (lf 3195179) (lf 1433773))) (node (node (lf 79791760605864921497911300) (lf 4228358203) (lf 140202833862871) (lf 1884262)) (node (lf 47830433718291) (lf 1153027620231053472) (lf 139104396091621) (lf 139652339056726)) (node (lf 55528894308389) (lf 14832771277) (lf 68727664771132) (lf 55528894308389)) (node (lf 15906349229) (lf 51682885550102) (lf 3260743) (lf 15906349229))) (node (node (lf 7379382255801213173892) (lf 68723570810925) (lf 123709890896033) (lf 100067638165556)) (node (lf 819738705199775878) (lf 1026937276964864197) (lf 13503521126143398363182) (lf 819738705199775878)) (node (lf 30239321546759) (lf 16040730831) (lf 141304358904033) (lf 30239321546759)) (node (lf 16040468655) (lf 119311307448473) (lf 3228003) (lf 16040468655)))) (node (node (node (lf 11074084997) (lf 106114751733905) (lf 68725987057741) (lf 117657408552976)) (node (lf 10403111059) (lf 11732696719620923932718) (lf 15973802182) (lf 116561118134336)) (node (lf 12483518610) (lf 1646665) (lf 132507057660081) (lf 12483518610)) (node (lf 2751766537) (lf 114912724066449) (lf 3162391) (lf 2751766537))) (node (node (lf 11208302727) (lf 103366241058964) (lf 69825498701915) (lf 131951596797976)) (node (lf 46732801122309) (lf 106115691421873) (lf 925769) (lf 117661971955796)) (node (lf 53330676293657) (lf 181425459019852) (lf 1876181) (lf 53330676293657)) (node (lf 3288703013) (lf 50583239802948) (lf 3326251) (lf 3288703013))) (node (node (lf 110512261111943) (lf 104466222637210) (lf 1144036915530088654) (lf 98967321215016)) (node (lf 47832446984211) (lf 55531042054213) (lf 139104396091565) (lf 138553498501216)) (node (lf 99517413531813) (lf 13758931085) (lf 69827176546398) (lf 99517413531813)) (node (lf 3288719399) (lf 999917878962077846) (lf 3293515) (lf 3288719399))) (node (node (lf 95117487743109) (lf 139101174472891) (lf 9445746397716005126304) (lf 125356405981236)) (node (lf 18143619768341) (lf 56630687899719) (lf 140203907735759) (lf 18143619768341)) (node (lf 100617059377319) (lf 16040845519) (lf 141304224686273) (lf 100617059377319)) (node (lf 16040583343) (lf 6376104027) (lf 3228009) (lf 16040583343))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bde181844107a1 0x1be634a84ab0d2d 0x158a37dc0b70209 0xebc1e946fd8a8a) (w 0x154c29683be8dff 0xa8c15481bc8e03 0x1c1629685628e07 0x89c383c0b70469)) (q (w 0x1c2e22e83dc8e13 0x6d414d81750489 0x164c2d285b902b6 0x142c585910b1a) (w 0x1c3e06e81048e1b 0x91a04ec09d023d 0xebc1e04711844e 0x1c562a285568e27))) (q (q (w 0x1c5e22a830907bd 0x176a38cc0af0469 0x51c329471b8c2a 0x11f238fc1190e3b) (w 0xfc436647218af6 0xfe435847238d66 0x1a8a391c72307de 0x51c325471f8e3e)) (q (w 0x15a238fc1190e3e 0x61c252472589f2 0x1a9c344830d0e4f 0x1ca635086630d3a) (w 0x157a395c30d07c5 0x89c11b472d8a8a 0x1cc6296855e8e5f 0x194a399c41d078d)))) (q (q (q (w 0x158239ac64d07f2 0xc3c1ef47378a8a 0x1cee14a85628e73 0x6f239ec5a101c9) (w 0x79c122473f842e 0xbac1e641e783d6 0x1d0e1d184828e83 0x177a3a2c28d0575)) (q (w 0x6d419f85bd0be2 0x1d260c282528e8f 0x323a5c22105a1 0x166c2df474d861e) (w 0x1240d545bf836a 0x1d461d783c28e9f 0xd5619983550669 0x1d4e31f84b70c75))) (q (q (w 0x9323aac2950575 0xaac0de475782fe 0x1d6e11081ae8eb3 0x158a39cc4510e71) (w 0x14d41e1475d8a96 0x16f62de81b48ebf 0x1d8612c81f9055d 0x94a3b1c37d0a21)) (q (w 0xd6c1a34765830e 0x1204241837b080e 0x85c0af81ae8ecf 0x3bc075800c8ed3) (w 0x3b4074800c8ed7 0x1dbe11081ac8edb 0x1dc621082790aad 0x4623b9c1570475))))) (q (q (q (q (w 0xa54122477580de 0x34c05181168eef 0xcfc38d860a8ef3 0x16423bec4f70ef7) (w 0x142dc877f8c22 0x73c0ea81ae8f03 0xa240de44e989d2 0x1dfc2ee42818502)) (q (w 0x8ca144c33f000a 0x18442ee477f844e 0x1e1622183d08f07 0x912031c063035d) (w 0x166c2cc4787844e 0x166e1d783d08b33 0x1e1a3c4c5450aa5 0x2f41e0478b852a))) (q (q (w 0x132c34b478d883a 0x73c290478f8d26 0x148427581cf8a4e 0x1e4e06e83d68f23) (w 0xf023cac2df077d 0x164400247978a5a 0x7c416845918b26 0x14d41e0459383f2)) (q (w 0xd642754799846e 0x155a3cdc5230a4e 0x34c082479d84e2 0x1a4c16f868a8f3f) (w 0x1e8e1a885528f43 0x15823d2c1830379 0x2dc39747a7851a 0x1e063c081b48f53)))) (q (q (q (w 0x9c43d5c52f0469 0x1eb605b879d8f3a 0x154a2dcc5b90369 0x1a2a3d7c3c10a5a) (w 0xcfa3d8c665030e 0x9f40de45dd8bba 0x1ed629685568f67 0x2dc11b47b7877e)) (q (w 0xe341c8861c8f73 0x154029861a8f77 0x1ef629785628c37 0x162e2c6858b0009) (w 0x11a22c6c41d0781 0x4d423447bf883a 0x1f0e221859a8f83 0x11a23e2c0d307ad))) (q (q (w 0xb6c1df47c78876 0x1f2e11382488f93 0x4223e6c4cb0aa5 0x14bc2ab47cf8166) (w 0x198a3e9c2350fa3 0x1c4a3eac689030e 0x1f6605e87d7883a 0x17b23edc0bd0469)) (q (w 0x113c38dc33f0e36 0x1f7e039811a8fbb 0x19523f0c52d07a1 0xa0c3d947e38996) (w 0x1f9621387128f67 0x1f9e29383590a45 0x1eca0fdc1fb010d 0x1fa616b82d30426)))))) (q (q (q (q (q (w 0xb4c16c821b0e05 0x1fb621383c08fd7 0x1fbe15082a50379 0x1fc6004800701f1) (w 0xf723f9c45507b9 0x3cc1f147f588a2 0xb640e5823e8fef 0x1fee22b856a8ff3)) (q (w 0x11c41f147fd854e 0x18542e7447187ca 0x151421385568b9f 0x11c02482528fff) (w 0x200e1be850e9003 0x201627984f50e8d 0x642403c40f08f1 0xfc08c480983f2))) (q (q (w 0x94440088089017 0x202607883e304a6 0x120a406c21505ad 0x2046219880f8736) (w 0x204e1cc84550901 0x155240ac2790ffd 0x34c12948178996 0x46400e81149033)) (q (w 0x20760f882d69037 0xa84152821d0379 0x93a40fc2d305b2 0x103c38a48218316) (w 0x209615081bc9047 0x8fa413c2a7049d 0x127a414c01d003e 0x15ec3fe482b89da)))) (q (q (q (w 0x20b603a83348ffb 0x20be26284b30d6d 0x120a418c0410949 0xe8c293435986b2) (w 0x16662cc80049067 0x1b9241ac2150f65 0x1eca41bc4c1097a 0x20e616c82d7054a)) (q (w 0x94a156c2ad0eb1 0xf423acc25103f2 0xc4419a483b85f6 0x2400380fa907b) (w 0x1ffe13a87fe81f7 0x94241fc1f10499 0xe8c19a4841854e 0xa1c13f81bc9087))) (q (q (w 0x20ae17d882a908b 0xa2a423c0bd0fd9 0x15a2145c1b70376 0xb5a424c84503ee) (w 0x210a41fc2a5107e 0x1e0c2e8484b8622 0x1ae23c1c2e9067e 0x207a426c4c50982)) (q (w 0xb6241ac839106a 0x1bc241cc283043a 0x10c0fd484f8fda 0x7ee1f687168087) (w 0x1238bc2cb1091 0x163c00245978b2e 0x162ca80048b1f 0x6d22cac5b50369))))) (q (q (q (q (w 0x16ec0da45b58b6e 0x16de2ed833e836b 0xcfa2ddc5df067d 0x17a41dc433f8bc2) (w 0x177e2f583b88bb7 0x12121dcc5e70771 0x17ec24245e18bee 0x17a62fa84848bcf)) (q (w 0x12122f5c5f90909 0x184c2e044858be6 0x167e309859e8b83 0x16522d7c6130b5d) (w 0x184c1dc45958c26 0x121630984848773 0x163a2d3c6150b4d 0x18542da458f8c2a))) (q (q (w 0x16de30a85b68b6b 0x16a22f4c6150bd1 0x18442e845a98c22 0x175630885d48ba3) (w 0x176a2f9c6110bfd 0x18442f045db8c22 0x175e30685d68bc3 0x6d2002c60d0009)) (q (w 0x17c42e941b58c1a 0x17962f885e48ba7 0x165a2f7c5f10bdd 0x17c42dd45978be2) (w 0x16b62e585ac8b77 0x1c5a2cec5cb0b39 0x11641a345cb857e 0x17d602e884a8be3)))) (q (q (q (w 0x1ad22fbc2f30019 0x1e022fcc4c5097a 0x5542fdc22b0452 0xcda2ffc23b046a) (w 0xaf2306c3a305ea 0x114c2f8461184de 0x184e11382348be3 0x3230ac2ad04a1)) (q (w 0x21260618717818e 0x19fa428c0ed0019 0x1bca429c683096e 0x1a5a42ac6e9096e) (w 0x1ba242bc693096e 0x193242cc6bd0976 0x217632a885b8976 0x217e25b84bf0d69))) (q (q (w 0x218634984bb0d15 0x218e37384b70de1 0x219625484b70dd5 0x219e33d84bb0cfd) (w 0x13e4434c1870941 0x172c15482d690d7 0x86c41245cb908a 0x209616c82d30426)) (q (w 0x84c436c2a505ad 0xb4a437c825108a 0xec414445cb8b96 0x2c408448718766) (w 0x21d63af823490e7 0x84e10d82130379 0xb3a43bc0d50b21 0x10fc3ae4879851a))))))) (q (q (q (q (q (q (w 0xe141c4833e8ebb 0x10162a5840490f7 0x21f600285a301cd 0xf1a43fc0050b45) (w 0x8b4123488186a2 0x1e7e097879e9107 0x11a2442c411077d 0x1972443c411087e)) (q (w 0x912444c649054e 0x5dc124488b8a5e 0x223e2ba856a911b 0x92443bc0d910ed) (w 0x224e20d846c9123 0x171a44ac545102d 0x95c44bc29f036a 0x226e2a485569133))) (q (q (w 0x165c2d5489d84d6 0x7840f18560913f 0x178e2db85e29143 0xe4a451c4df0e05) (w 0x14443945e38bc6 0x77c44588a090e7 0xc341ee41df83c2 0x229618483469117)) (q (w 0x15aa453c5710acd 0x22ae2bc88a9854e 0x22b607a80f30019 0x226a0e0c1c10ab1) (w 0x13e4293489b84ca 0x1a242bf8696915f 0x15342b148b18d32 0x15c42ba86a89167)))) (q (q (q (w 0x1ab42bf86f2916b 0x15e437a48b5916a 0x22d645a86f10d56 0x13e445bc30d093d) (w 0x22ee13082b89173 0x1114235836b0abd 0x22fe14882b8917b 0x952460c02b0019)) (q (w 0x70c0e048c38316 0x15bc27c85888383 0xfa439545898ad6 0x231e10a81bc918b) (w 0xf92464c28d0ac5 0x1582465c2550092 0xd34380454d8a9a 0x181c26a48cd8692))) (q (q (w 0x183c27b48cf8b76 0x234625e86548c1f 0x155a469c41b08d1 0x13e425048d58a8e) (w 0x22fe13288be91af 0x128246cc2970575 0x3d41f148db8316 0xec41df48dd861e)) (q (w 0x2386381856a91bf 0x1c0c2b448e38af2 0x154a472c579043a 0x13e43f348e789a2) (w 0x23a62bc84f911ca 0xcd2475c3e91115 0x108423448ed861a 0x111421f85ba91df))))) (q (q (q (q (w 0x22161d8888491e3 0x11b2479c4ed0ac9 0x874463438b8716 0x23d620d8698918f) (w 0x154a47bc2ef066d 0x9cc15e48f98a8e 0x23f618683de91f7 0x23fe1aa82f90665)) (q (w 0x129424f81fd031d 0xcd4010832c9203 0x240e17c832c8043 0x15ac2b381ff0a19) (w 0xc3c07a83de920b 0x242627f8790920f 0x181a485c3770a1d 0x243626a82e90ba6))) (q (q (w 0x243e1e081c9002e 0x244626882e30e01 0x244e14981790489 0x21dc48ac17b0491) (w 0x245e2de85b90b2e 0xf7248cc17f049d 0x9c42aa491b88b6 0x10bc2158346923b)) (q (w 0x165430184d4923f 0x142d180e29243 0x38e09d87be800b 0x12022d1c2950571) (w 0xdec18e4923872a 0x3ee07d80ce924b 0x249e03480c50235 0x15ec38182830ff1)))) (q (q (q (w 0x33c00580788ff3 0xa9c2e540798232 0x2114463886c8b97 0x2392494c81f04fe) (w 0x10418d48e589f2 0x24ae1f083e308aa 0x14a201fc03f1061 0x3c41f0483189b2)) (q (w 0x19b425b8670925b 0x172e2ba85ca925f 0x1240fe849d0321 0x24c62ba8568893b) (w 0xb4a494c57f1251 0x24d641c89338e06 0x46a49bc12f0f8d 0xba249cc115007a))) (q (q (w 0x1c5249dc58b0b9a 0x106c38a493d84c2 0x250625f8670927f 0x6424a1c18b104d) (w 0x13bc2af4945808a 0x35c06d8598928f 0x252e0f881909293 0xe8c294494d849a)) (q (w 0x21be0a4886e929f 0xaf24a8c2df078d 0x12024a9c2730382 0x255e1f689558746) (w 0x25661ff84030781 0x4124adc0dd07a9 0x257e09a895d815e 0x14da399c0b10e65)))))) (q (q (q (q (q (w 0xfb423c4961844e 0xc2c24f49638746 0x159a4b3c50312cb 0xe641a3496989f2) (w 0x13fc22c856c92d7 0x25be137823492db 0x25ce1138971817a 0x8fa4bac073022d)) (q (w 0x84481497782ce 0xe8c1f684dd1207 0x9e411a4979929e 0xbc4249497b815e) (w 0xf841bd83e285e3 0x1cee2a2873a86f7 0x25f61ee804707c1 0x1cea4bfc2710e11))) (q (q (w 0x89c4b7473b8886 0xd661ac855a9303 0x260e1cd82ed065d 0x2824c2c0510211) (w 0xd1a4c3c0eb0182 0xaf239cc1fb0e72 0x1a43064989826e 0xc3c4c187389317)) (q (w 0x10324c1c05d01de 0xa5415b498d88a2 0xdd41bb856c931f 0x89c14a82468adb) (w 0x264e13882329323 0x1c624cac3970a4d 0x5442494719844e 0x266618d83dc932f)))) (q (q (q (w 0xcda4cdc41b077d 0x17408c499d8746 0x9324d0c0ed133f 0x74c0b649a3854e) (w 0x74e13882b882db 0xcb4010835d05f1 0xd041cc8908934b 0x31400643998aee)) (q (w 0x7dc28749098182 0x1cfe107873e934f 0xc724d4c3af07a9 0xcb419b837d0082) (w 0xd4c1ff833e9357 0xa6414d8746935b 0x26c60a08618935f 0x26ce05680bf0b31))) (q (q (w 0x26324dac41b0f6d 0xe6c1a3498d885a 0x12fc37549b7872a 0x6c0d349b98962) (w 0x740d3401b804a 0x17ec11a49bb804e 0x1dc62a287708bf7 0x12924dec2770aad)) (q (w 0x22340ad49bf861a 0x16e42cb85a901c2 0x71c2ac49c18b7a 0xf524e1c2770466) (w 0xee07082490076 0x24624e2c367060d 0x3d43a449c7854a 0x272609d88ee8e93))))) (q (q (q (q (w 0x1f924e5c04b035d 0x27c07c49cd8162 0x1cc41e949cf830a 0x27460af81a88e63) (w 0x1c0a4e9c14705ad 0x106c38949d58506 0x275e09881088e27 0x20e43d987031019)) (q (w 0xdf418c480d926a 0x265241cc7270942 0x5840d7493589fe 0x1f2620787c8932b) (w 0x1f7a3a1c3f90e85 0x140442247df87f2 0xdd61ba848293b3 0x120a4edc44308d1))) (q (q (w 0x46a4eec3a307e6 0x3ac39549df80ce 0x14a41bb851093c3 0xe8429449e38a46) (w 0xfc439549e589ba 0xd66219835893cf 0x27a60a283a90901 0x27824f5c5710e49)) (q (w 0xfe42fa49e187e2 0x262e1fc898a8beb 0x260a488c4231221 0xd2c473498387e2) (w 0x20362bc880c91cf 0x25e2437c58110dd 0x1c03e49798afa 0x24068407b80f6)))) (q (q (q (w 0x108c466407d819a 0xccc01488fe819b 0x12cc25e86e281a3 0x27b604d83e2919b) (w 0x14da4f7c1570e5d 0x37c12185990bce 0xf4c37e830105fe 0xebc16f82e107a2)) (q (w 0x8da121c3af077e 0x15cc2b3415982b2 0x179e1ae855a85ff 0xd1a4f8c0dd020d) (w 0x11e24f9c42d0866 0x27a24fac3a307e6 0xf4a4fbc45707de 0x6140d549f981ae))) (q (q (w 0x12f433a49fb80b6 0xc0e181828893fb 0x11362db85ed0899 0x17b606f822d0491) (w 0x1e8e21187a3077d 0x27fe07580c10229 0x28061fa81470235 0x10841c7813908d9)) (q (w 0x28160fe81a69407 0x281e32884430cb9 0x217c37284bb0d71 0x282e38a865c9413) (w 0xb3a506c8ef0cb5 0x281c23448c99192 0x284609c8618941f 0xe3e1c8838f0d71)))))))) (q (q (q (q (q (q (q (w 0x119a1bac37508f9 0x251a1c8c4010806 0x100c2ef44018a5a 0x91401b80e48807) (w 0xc343fa40e5848e 0x152c223855e8bbf 0x251e2ec83068a97 0x284e22384490e8d)) (q (w 0x11a2383c2290e0d 0x5f21a5c46b0696 0x56a2d9c5970b66 0x11242b2489f913e) (w 0x5e414d8786942b 0x286607983e0942f 0x286e1d184d70a51 0x24c21adc35b0bcd))) (q (q (w 0x7c0d445e793b2 0xfbc2414931835a 0x5444f49d9828e 0x22a50ec233046a) (w 0x22e030821300fe 0x84e22482fd07a1 0xbf6220843d0bb9 0x1f4a50fc1e309ed)) (q (w 0x15ba510c427017a 0xb741444a23855a 0x31c1fb83cc944b 0x741974a2785e6) (w 0x91a514c2f3079a 0xf02515c22701ba 0x10418c4a2d8836 0x17742ea8306945f)))) (q (q (q (w 0x28c607882528bab 0x90e2a284430485 0x28ce08c809b0235 0x41a51ac8050ac1) (w 0x133c3a34a37816e 0x93c4a28250899f 0x28060638a00928b 0x120a063c0c70235)) (q (w 0x16644a34a398292 0x95417d87c4928f 0x92429a895a8f8b 0x28f61db85369477) (w 0x3251fc0df07a5 0x1144054a418186 0x3ac06181169017 0x291607881189487))) (q (q (w 0x912144c3690511 0x103c1df47bd8f7a 0x29260378334948f 0x29224ccc97d1331) (w 0x163c39e4a4987e2 0xa3406982548e7b 0x29362bb85209497 0x293e2a384150aa5)) (q (w 0xc6a002c0ad0009 0x106c3d64a518092 0x29562a2855494a7 0xe361c6844308cd) (w 0xf0a52bc0b710e9 0x21dc2dc4a5985be 0x1e4e221879294b7 0x1c3252ec0990a6d))))) (q (q (q (q (w 0x8a4119470d81aa 0x1114279855e94bf 0x2dc16f887494c3 0x299620a88de94c7) (w 0x112419f4a6785be 0x11ee1f6847a94d3 0x5de2dc81770b21 0xc62535c0dd0dfd)) (q (w 0x1d9418d4a6d808e 0x29c616d875094df 0x37401a80331475 0x5f42da85b094e7) (w 0xa5c14885bc8b63 0x1e8e1d787a294eb 0x234a193c3270925 0x107c1c54a77825e))) (q (q (w 0x29e607085908717 0xadc3c381970465 0x21fc0724197844e 0x25d61f8897490ff) (w 0x1e3253dc381065d 0x1e1a53ec9710a6a 0x29bc1f24a7f82e6 0x2a0605f859094df)) (q (w 0x41a541c1510e5d 0xf52542c04d01b6 0xdbc3964a87860a 0xfea544c44907a2) (w 0xfee19983310746 0xfec02581330211 0xfee07e83cf05f6 0x2352545c9c507a1)))) (q (q (q (w 0x13408348d5882a 0x16740988056809b 0xb7c1738a73067e 0x1c3c4f88959069e) (w 0x256c1b683c10786 0x15e06e86ff075e 0x4c600983231275 0xdb400983230f05)) (q (w 0x42216fc3d5020e 0x256416f43238026 0xf041e1834f0dfe 0x2dc323459d875e) (w 0x2a36408834692b3 0xd1a547c3a30659 0x23cc2514a9188a6 0xb644ea82d691e7))) (q (q (w 0x2a561b785d49527 0x94254bc18d0949 0x2fc0024a998fde 0x2a6e1fc8a8e800b) (w 0x127a459c2991165 0x16ec2f54a9d89f2 0x108c20a85dc953f 0x297e1348a5e9543)) (q (w 0xf041e1834f1275 0x2fc0aa872e9547 0x2a9e2978552954b 0x25524e2c9c508cd) (w 0x281c370495587f2 0x96012816c9553 0x29a20b6c2a7111d 0x174c2d5488f888e)))))) (q (q (q (q (q (w 0x37c4414a6985d2 0x2aae29e86469107 0x18a2556c4270cb5 0x160c41a4aaf8e3a) (w 0x2ace14985bc9563 0x156255ac52f0aa9 0x15e436e4ab7884e 0x89c01d4ab98af6)) (q (w 0x1af255ec9b31577 0x1ecc4994abf8f2a 0x24ce549820f042e 0x1902549c0731339) (w 0x25643144ac18162 0xb6410b87029587 0xab42b54ac585a6 0x1c0c39f82d6958f))) (q (q (w 0x15d4562828704fe 0xb4c150873e958b 0x1cfc4364ac985b2 0x21b6564827f108a) (w 0x2b2e33b80b70c5d 0x6f412f89cf049d 0xebc55e49cf8c2a 0x2b361388558957b)) (q (w 0xada567c52f0465 0x2b461198a1d037e 0x2b4e131826d0b79 0x2b5631c80b70cf9) (w 0x123c567cacf0aad 0xfe4039884295af 0xc0618083d495b3 0x1a0a549c3f91525)))) (q (q (q (w 0x18ea56dc63f016e 0x2b7e33f8add816e 0x6b2180c0e10601 0xfe408b4ae18446) (w 0x3742ce4ae380e6 0x16940ad405780ae 0x19840b686628b3b 0x85c4e7416d8ce6)) (q (w 0x273e15382d1041e 0x1d120e7c1cf0559 0x214434c47458402 0x2b9e39386da95cb) (w 0x34c325888904a1 0x1605b800495d3 0x81c15d4aeb8072 0x7940be42078526))) (q (q (w 0x25241b3833e82fb 0x2d423588870696 0x93a07fc44301fe 0x16c0d3434b830e) (w 0xfe44d041818302 0x28961708a249343 0x1582576c1bf0579 0x19c00644f189e2)) (q (w 0x1c9c401886895df 0x158450f82b695e3 0x160c2be86aa943f 0x2bd645082b695e7) (w 0xa762da85c30539 0x2bde49881710351 0x56a57cc3970a21 0x2bf611a8afb838a))))) (q (q (q (q (w 0xf42401c8030941 0x3fe1d786ff01fe 0x32a4e3c9c70f65 0x32e04d800701da) (w 0xcc257fca2f0359 0x1c45704b01863a 0x2c0e27e84a095c3 0x1d3e039874f15b1)) (q (w 0x90a582c31101a1 0x269c24f42438836 0xbe617c8330960f 0x124a198c4cd099d) (w 0x10d2267c4d905da 0x14043cd4435880e 0xa5e14b8af48f37 0x128a027c04f020d))) (q (q (w 0x140c18c4af589da 0x5a417a84928a07 0x2c2e00c88749613 0xbf617e89c50b35) (w 0x64a2cdc8010019 0x6bc0d5880183e2 0x122624483c2938b 0x226243cc26110f1)) (q (w 0x1d9c5494b0d83ca 0x119a587c3a315b2 0xe742944a8b9516 0x2c4e4d2894e9623) (w 0x214608c8a3310a1 0x1e02181c3050605 0xbec57a417b82f6 0x2a8c00c83c295eb)))) (q (q (q (w 0x10643c14b15846e 0xf0c1e08003162f 0x9b40ad4b19962a 0x2c5a58dc235046e) (w 0xa3c5594b178002 0x2c76008823a9567 0x88426f87ef05a1 0x2a1e0708a86963f)) (q (w 0x164e12785931289 0x1c3a590c48d0785 0xa34169870f825e 0x89c11a8a2b04c2) (w 0x13ec2934b23816e 0x27ac4518522964b 0xb42451c8e509f2 0x26cc2ec4b27841e))) (q (q (w 0x2a2e1d783c11516 0x4bc16a851d093d 0xd9c50a846b051a 0x10442ad85d506de) (w 0xe4545840f0832 0x110c3c286ff05f6 0x12f4322451d875e 0x2cae29c8b298caa)) (q (w 0xa340978b0705a9 0xdbc1b38a1508d6 0x106420885d506ca 0x1bfc17d80391516) (w 0x15741d784430f0a 0x24be41b892e85ab 0x1912583c84d0cc9 0x2cbe32c8b2d8982))))))) (q (q (q (q (q (q (w 0x88416c851d155d 0x148c26b81709663 0x1e9427e81a91262 0x2cc4143827f108a) (w 0x3ea598c22f0442 0x1cd438f87df1466 0xeec56480730ca6 0x1934557822f079e)) (q (w 0x18a45958b3105aa 0xb5639f81ac81f7 0x1e9416a80730c99 0x2cac07d828704fe) (w 0x1e3436d40fb8c52 0x1cd629c88cc8e3f 0x51c38f478d8cde 0x3ee07d86568e3f))) (q (q (w 0x14e445189fd0dd1 0x27f429c892e93fb 0x2cc6451865c9593 0x2cce36e84b70db1) (w 0x2b140a387d98fb2 0x2b24598853910aa 0x19bc38f8ac49663 0x3ec59886ef0e6a)) (q (w 0x18ea07dc3af0c52 0x130432f471f897a 0x3ec55547358d06 0x2b1625b865481f7) (w 0x2b243c64b318cb2 0x2cd629c88529593 0x217259bc5390cd9 0x14e442c4b398a72)))) (q (q (q (w 0xc7c59c48599146 0x1fbc07482509677 0x3ee59d80fa967b 0x16042bf85390fb1) (w 0x1e9416a47d98c8e 0x3ec29e87d88f4b 0x1e9603987a481f7 0x12a43ecc5390ca9)) (q (w 0x1f6a07dc0fb167f 0x7dc46d47db844e 0x200e40184a483ef 0x236e436879f0ead) (w 0x1a4a5a0c22b1545 0x2a542af4b438a72 0x14bc3c282e50822 0x1d4458a8aa30782))) (q (q (w 0x14e436c42e5875e 0x2a8e25e87d8952b 0x14743c68b1f0d29 0x2cdc58f8b428a3b) (w 0x156c32c851d0952 0xf0437f840f01ba 0x3fe07f8647075e 0x192458f894f0ca5)) (q (w 0x1da28eca6b0442 0x1d940d68931007a 0x1ec443086b310de 0x121c535851d0d6e) (w 0x2cfc3ec822101fa 0x3fc32c8aa31656 0x37432440779546 0x1da28ec6ff01ff))))) (q (q (q (q (w 0xa9459340778a7a 0x2dc565868115e2 0xc8c49d47b181fa 0x10941e043238ea2) (w 0x36c06b83af0646 0x21b409786ff0647 0x157459b87b10a3a 0x29ac25b84ab0a26)) (q (w 0x147629c8856884b 0x2a8c03b853d0849 0x27f4254878c80ef 0x228c34a4425966e) (w 0x2224168478d8d36 0x1ba2444c22114d6 0x222421249fd8a72 0x273c5358696884b))) (q (q (w 0xf3c21286710de6 0x2bec384442581fa 0x1e7c3b248898f52 0x273c43686ef0f62) (w 0xf3c5648a6b0a3a 0x1094255851301fa 0x1ec629c8854884b 0x2a8c03b853d0849)) (q (w 0x1cbc246875080ef 0x2b264ac8647084b 0x156c29484770ca5 0x8843248b1f103e) (w 0x110c5518ac90c8a 0x19643ec853d00ee 0x4bc19181048fb3 0x15c322864910da)))) (q (q (q (w 0x1f6425b8aa312b2 0x2c8c0b643238a7a 0x2a8c2a786750cbe 0x3ec19180770876) (w 0x197e05b805682db 0x1f6607d8aa30c8e 0x207e37989cf10ad 0x2c7c35e894f1551)) (q (w 0x207c110878d139e 0x121c25484b70fb2 0xc8c03b80fd079e 0x27f203bc16d01f6) (w 0x1dc3ec8b43139e 0x3ec19180fd079e 0x8ea03bc53d02da 0x5b63238751091a))) (q (q (w 0x5b2191c17f15ed 0xc8c349416d8162 0x1fbc46d43238a72 0x1cfc02b83228f1b) (w 0x984422816d166e 0xa14058827f050e 0x1de07d80771546 0x1bfc54280d705c9)) (q (w 0x1cd436e8adb0886 0x65425e84c10966 0x121c59b416d81fa 0x196213fc16d125e) (w 0x110c56a4323896e 0x1cd607e805714d6 0x207e07e853915bd 0x125c1728ae70d21)))))) (q (q (q (q (q (w 0xbec58a852f0abe 0x1bfc1e880db01ae 0x1d9436d40d7875e 0x1b7416f84ab01a6) (w 0x35c22184470d22 0xebc3a883c1069e 0x1cd413f881f166a 0x15fc07d832302da)) (q (w 0x35e29e80770b02 0x5b637284ab0dc5 0x1dc2ba857f0f61 0x131432f407781ae) (w 0x9fe29c886681af 0x34c3b285390dc5 0x2d0c436812f020a 0x12ec2628b370962))) (q (q (w 0x3ec13f80b701ae 0x2bfa06bc077063e 0x21a40c381f70a0e 0x19c4458872715e2) (w 0x131425f89b90e6a 0xf3c06b857f0b02 0x1dc18f80fb0a9e 0x1bba06bc53d0aba)) (q (w 0xb7e42c8b43139e 0xb7c28e89cf0de5 0x3ec07e83cf0fb2 0x22d425d8b370962) (w 0x12fc262854f01ae 0x2d0a16fc077063e 0xa1c42287090f1a 0x9fc05b82df04c2)))) (q (q (q (w 0x22d425d8b3701f6 0x12fc262854f01ae 0x192c29e8077063e 0x35e1cb8b2480ef) (w 0x3ee006805f1609 0x148a13fc4fb12c9 0x2bd20f8c1fd03e2 0xa4440242df82e6)) (q (w 0xaf2172c5630abe 0x165c56943238276 0xf0458b83c28a0f 0x54c119451d9632) (w 0x15d61f685de8467 0x27da2efc45b07c9 0x15f44f2465f8aee 0x1cd61f58a428dcb))) (q (q (w 0x2c3a3c6c57d1435 0x15e445147b187f2 0x207e2bf8b1e8fb3 0x2ba23c6c78d12f1) (w 0xd409848598482 0x22e0a1808a806b 0x2162098c2791441 0x4ac1e348598aba)) (q (w 0x130c25a86ea9147 0x1d941be8a6c896b 0x8da458c8690e4e 0x2f434348b582aa) (w 0x2566058863c91b7 0x1992272c4e5068d 0x12a433749658bf2 0x1b6a4bcc8cd0cda))))) (q (q (q (q (w 0x19b24e7c66b0966 0x19b62fc89650976 0x19d633a84b30ddd 0x21364268941160d) (w 0x159400282b30f55 0xd9c1b7846b0abe 0x110c1e987850072 0x10442ea436f875e)) (q (w 0xf4c01c8a8b0832 0x110c3c2836f075e 0xb7c2b24411875e 0xb7e22187850f7a) (w 0x157c29780050a39 0x1bfc01c84970a96 0xebc221878506de 0x10ec41d849e800b))) (q (q (w 0x11ae14a82de86df 0x104228ec4c50cc1 0x25a2208c3af08d6 0x19742b884f906de) (w 0x12a4377436f875e 0x12a434046618dd2 0x12a432b467f8cfe 0xdbc3dec6550f57)) (q (w 0xf444a4888e86df 0xd3c17383fb1352 0x2dc3a883c105b6 0x12921fdc3af0776) (w 0x19f441dc78505f6 0x1b62447c187075e 0x26b424849419076 0xcfc29582e3077e)))) (q (q (q (w 0x159450a85610462 0x77c0f4898f0a96 0x220c05f89b30b66 0xa543c584251576) (w 0x12541d784110d22 0x11ac33e44258976 0x11ac34944918cee 0xebc24884250db2)) (q (w 0x12542088652884b 0x223c21244118976 0x1dc595836f032a 0x11ac208894088d7) (w 0x6541d78425030e 0x104603b836f1656 0xf441df843b100d 0x2b6454982fb05b6))) (q (q (w 0xe8c1fd862907f2 0x191c1fdc85d075e 0x15f403b836f1656 0x1e2a208c6550822) (w 0x12c400287850932 0x1eac1d786e30db2 0x1dc1b784110cfe 0x1dc1fd8b2a800b)) (q (w 0x19fc00286550afa 0x1629c836f0822 0x1203bc49707a1 0x12a431e40058a7a) (w 0x12a435b436f8c76 0x12c437143fb8976 0x5b21fdc3fb0d6a 0x14598416d90ca))))))))) (q (q (q (q (q (q (q (q (w 0x1046156824e800b 0x1a02212c1ff15e1 0x12235c6830956 0x12ac32c40058a72) (w 0x1ae425586b68923 0x14ae11582368933 0x193a2a5c0270799 0x193a2d9c53b000a)) (q (w 0x80c46c467d8a76 0x191402886188cff 0x7cc0de40518212 0x1e160c3883883e7) (w 0x1eae110881f0a51 0xa3427687c50945 0x20ec29687050abe 0x109443447c58886))) (q (q (w 0x111c1da8404884b 0x19340298618880b 0x8a411a48078212 0xf5c57a87309073) (w 0x71412b85b08e63 0x27c430981e514e6 0x89c3978a2b0492 0x2bb411d483b81ba)) (q (w 0x1c1416f486584da 0x54c4e042df8886 0xf4a441c22702ae 0xedc51f43b5876a) (w 0xa6c0ba8786911f 0x252607487649283 0x24a2070c0e11119 0x16fc307488d828e)))) (q (q (q (w 0x25961ba83468c1f 0x5323b7c0730edd 0xa1432349ad844a 0xa1c38185e6850b) (w 0x19140ab86548bcf 0x12664dc84989383 0x11e24dcc39508f1 0x1ada4f2c3f30736)) (q (w 0x12be25a86b9095e 0x19c433284ad0cdd 0x51c3d844ad895e 0x12d60698250895f) (w 0x13da064c0c90c8d 0x1c14338c55f03da 0xe42ea46b98a5a 0x193201cc3d107a6))) (q (q (w 0x4a430945d5898a 0x150c32347b18256 0x27f606f8a7893ef 0x285605980a50b31) (w 0x1a2a50dc4bf0d79 0x1932510c697097e 0x290e32c8a3f897e 0x29b631e84ab0c7d)) (q (w 0x1932248c4910cad 0x286c3794a738962 0x1bbc25886bc9437 0x1a04258867a94f3) (w 0x2a8e58e81089517 0xb5616a82a1049d 0x2aa635484b70d49 0x16e42cb89fd1229))))) (q (q (q (q (w 0xf5a48ac28f1566 0x27e2182c0db060a 0x14f434143b7876e 0x27e60b386468d07) (w 0xc62559c2a104bd 0x2b2624f84a10092 0xf724f3c0f113cd 0x1c92565c45707da)) (q (w 0x2b6e1538ad38af2 0xf7256fc41b0aad 0x840064ae787ce 0x5de0ba817695d3) (w 0x1772576c4c91239 0x1352578c591082e 0x5dc4484af786a2 0x224611380a50166))) (q (q (w 0x241240ec1f91039 0x96c08f4afb8ae6 0x274016425b813e 0x340dc81d903aa) (w 0x25f427383250652 0x96c2ad853907ba 0x194204ec3e1013e 0xe8c04e41d9800a)) (q (w 0xd0c0ec898d08f2 0x1f2c433409d885a 0x146c250817310c2 0x96c078855b0a7a) (w 0x26344cc83e101a6 0x11f40a283ad0a72 0xd0c216834508f2 0xc960028651013a)))) (q (q (q (w 0xea4192814b08f9 0xb42194c42d08f2 0x47c2ad82a10a3e 0x25f404f825b01ee) (w 0x10b423c898d07c2 0x1b3c25d86b081ef 0x14e419480f710cf 0x27604e8325000a)) (q (w 0x156c0dc853909cd 0xf8404f825b023e 0xd0c04e81d9131a 0x1d5a04ec67d085a) (w 0x3de160884504b6 0x6e408f809f14dd 0x207c29c874909ce 0x232a07bc0f70ab6))) (q (q (w 0x5bc016800d01ea 0x974041853905ee 0xb61a1811f0372 0x20e3f788c30379) (w 0x19920b7c61b0211 0x5be0b7861d130a 0x18cc31f84c30c55 0x137c33e8ac302de)) (q (w 0xc6c04182870ab6 0x2c04f811d07ca 0x1f407b807b005a 0xd0c1a2812f0292) (w 0xfbc4c6842d0a7a 0x114404e83ed07ce 0xa1c2ad40f78b02 0xf9418d808309be)))))) (q (q (q (q (q (w 0xb4005809f023a 0xd0c1a283ad00f6 0x2634437853d00fa 0x2741f683e707de) (w 0x21b4228842d08fe 0x22a2016c0f70b02 0xb4328407b88a6 0x12f4367402d8b66)) (q (w 0xc241ee40838cd2 0x47622a89b881ef 0x5be16089191089 0x94405082a10245) (w 0x13942ad425b81e6 0xfb40fd83e108de 0x4240ea89ca850f 0x11541f084750ab6))) (q (q (w 0xb4143847114a2 0x1604058886d025e 0x2a6412982c1058a 0x1604436876504a2) (w 0xb4412f873e850f 0x69c025810285ef 0x6c0ed410383aa 0x40a00dc00d02c2)) (q (w 0x1604058886d025e 0x1fbc162824b0036 0x96c090886d05ee 0x3d4069802d0b02) (w 0x14f403e816f050e 0x19f41dd858110da 0x1cfc164825e8037 0x61c5364103858a)))) (q (q (q (w 0xdf4292416f9262 0x11d423b834707be 0x207c2ad843308de 0x1f412d81210206) (w 0xb433e83bb0a7a 0x92c0b7858110da 0x48408182d11262 0x1d24006858110da)) (q (w 0xeec29e807d04b6 0x6e016801b0cfa 0x6c422817f1261 0x160443681210206) (w 0x1f412d8749001a 0xb433e83bb0a7a 0x1f60ec867c8037 0xfb407b401b8036))) (q (q (w 0xb242ad40f788aa 0x241c50c8ae88207 0x11541f683950612 0x76e0ab879882df) (w 0x92e29c801b0cd9 0x96e1f684551245 0x40c3724287868e 0x204429c892f09ba)) (q (w 0x16040b783470866 0x92c1f6801b005a 0x51c143401b80fa 0x223426086c68207) (w 0x1b4a125c01b0cce 0x6c33484c1111a 0x92c0028103050f 0x51c2c08811005a))))) (q (q (q (q (w 0x21b4218801b07f2 0x259400d81470b02 0xb42c083f91022 0x117a081c01b028e) (w 0xd64422883f01e2 0x11f41ba8483075a 0x51c2e5802d0b02 0x6c437888d0206)) (q (w 0x1b4c25f8722805b 0xb41f7864f000a 0x92e00d8461111a 0x6c12583f50059) (w 0x21b40028286805b 0x1afc00d81470b02 0x92e01684310b66 0x3c408a881b00f1))) (q (q (w 0x21bc29e824b07de 0x40c016843110da 0x6e2c0801b028e 0x16044f988130959) (w 0xf72016c3ef028e 0xb44f984550626 0x130c363402d87de 0x1abc1a386670742)) (q (w 0x11f4228837513b2 0x1e62c0814707de 0xd1a081c2610fb5 0x16041ba810306b2) (w 0x51c1f7847d08a2 0x1a2a081c0790b02 0x191c00d81030a3a 0x40e1dd802d805a)))) (q (q (q (w 0x1e2016c4310059 0x14f4081802d0a76 0x28cc250892a805b 0x14f429d80cf01d6) (w 0xb5c0ff881d07de 0x51c0168581041e 0x1e43b5811480f3 0x277a03cc14707de)) (q (w 0x83c40e80791376 0xb41f781470b02 0x33e228809c80f3 0x16041f7884506b1) (w 0x33c03c8347028e 0x288203cc3ef0b02 0xa341ef80d30e22 0x19ec25f86828207))) (q (q (w 0xb4c29e801b0206 0x51c24083731026 0x16041f7807908aa 0x20740d34103908a) (w 0x19c4ef8027041e 0x3bc075800d0206 0x1154240837307be 0xfbc0a3802d00f2)) (q (w 0x33c54640278b02 0x51c013825b07de 0x33c1a340278b02 0x1e6408825b005b) (w 0x33e12d879f03f5 0xb61f685810059 0xf42081c2790e31 0x16e20fdc72d15ea))))))) (q (q (q (q (q (q (w 0x235a125c9531136 0x8ca12dca9d0092 0x4e4477423384ee 0xc400988708273) (w 0x41408483c70782 0x155c2a38330850f 0x124a17bc421113a 0x8d40a8852f15da)) (q (w 0x2bba189c2710476 0x25240c381ab13f6 0x1429d86c0864b 0xcc61f784808653) (w 0xbfa1acc71b0895 0x4ec2d142ff88ae 0xe56138893e86eb 0x21fa1f3c4f306b1))) (q (q (w 0x10c611380ad017e 0xf02225c0ad1501 0x10bc407446f8766 0x11d63da83c088e3) (w 0xcc62bd84570661 0x23e223bc2990a99 0x106c3d744ad8826 0x11d605884748987)) (q (w 0x29e05380b50b2d 0x1f4a272c5450f99 0x25f2273c279015e 0x11444be44f388aa) (w 0x15360a387208a3b 0x2722e5c57712d1 0xea451c409d8ae6 0x114413461b8b06)))) (q (q (q (w 0x1f4411c461d9082 0x18ae20d86f48473 0xe1e1c3841f08d9 0x6dc0e581d513c5) (w 0x152e015854a8ccb 0x264a336c52f102d 0x113c233467b844e 0x7240e182bc889f)) (q (w 0x2bc13c823a8cfb 0x11a41b483928d07 0x9d44c4439388da 0x1c6e22883e08dcb) (w 0x8ec189848d0dd1 0x9c405b875105b6 0x1d5e11081a88e43 0x13a23b2c30d151d))) (q (q (w 0xbd458483370736 0x168e13a85a289d3 0x11b23cfc577115d 0x2c423e6c41b019a) (w 0x3ac1f144e189c2 0xd041a284368fb7 0xabe12c82ae886f 0xaea0ffc1ff0379)) (q (w 0x7fa2b2c56508c6 0x964294852703ae 0x148410a851083ff 0x18e10f8062901f) (w 0xf42407c80f0a51 0x11a2408c72d1056 0xe7441848139422 0x206e1f8892c902f))))) (q (q (q (q (w 0x207654e825b0631 0x92240fc575068d 0x20ae29a83b302ee 0x1c2a418c57912d1) (w 0x5c3c1437386e6 0x1292385c3bf0782 0x142c287830d03fa 0x142e460833283fb)) (q (w 0x229a41fc45715f5 0x158a27fc4ff08ba 0xe0c23346718ce2 0xc5c1f1486f888a) (w 0x2236079825290e3 0x2312042c085011d 0x142a44ec2f3115a 0x142e1f889e1061a))) (q (q (w 0x73612c81cd03e5 0x1cba0f9c45707b9 0x9663e780b30022 0x1d1a3e7c311152d) (w 0xc5c54b48a78f9a 0x230e446800c9153 0x193a23ac42708e9 0x284432941d983b2)) (q (w 0x23e609d86529197 0x193a012c02506c5 0x2b0c4274919816e 0x61c0fd484f8d8e) (w 0xf4439684970c7a 0xffc3be4497875e 0x15840f1851906e2 0x24741a982b70ac6)))) (q (q (q (w 0x78e13887150a8a 0xcda28cc20d0dc9 0x1d1a1cec2eb073a 0xae42ac81e1069a) (w 0x158e4a9889b057a 0x1dea372c0af13ad 0x1c542aa8a1f06a6 0x15142ab83ff0a8a)) (q (w 0x155639b86fd06e2 0x5f6123817d0491 0x1bf43bdc1ed0e59 0x276229809c8efb) (w 0x2792045c1b90115 0x160c2574923885e 0xcc60a38330895f 0x1d9208ec3ed0239))) (q (q (w 0x7340ff476587da 0x7fe052852a839b 0x13a2295c57f0f55 0x7d404344e980d6) (w 0x1bb2046c091011a 0xcda0fac6bb0962 0x12a437347ab85da 0x1cfc4e8492f8dda)) (q (w 0x61c1a582a10fde 0x1a2c25886949263 0x11c5388332927f 0x214a4b2c0a3001a) (w 0x25942748863108e 0x1cc08c8a330236 0x51c1fc83af000a 0x3ec0b644e9965e)))))) (q (q (q (q (q (w 0x1cc3ef85411466 0x51c2748927165e 0x2cc207dc3bb07f2 0x12ac37644e98a82) (w 0x41c01a89a88fbf 0x1d441d783c1069e 0x15c34c403581fe 0x3ec3f280050c82)) (q (w 0x2dc3424057832a 0x2b0c02b40ff8c82 0x93a02bc4e901f6 0x1bb2212c187084a) (w 0x11ac42784ab108e 0x11ae1d780050776 0x11ac0c388270849 0x15e07d84e900ae))) (q (q (w 0x924397819b1075 0x3ee06e80b7044e 0xc4a02bc057165d 0xd4449d419b94e2) (w 0x109c1df8559084b 0x265a235c2750176 0xef45668acf0992 0x2a421dec27105b6)) (q (w 0x1f7c37844e992ce 0x1a640a883248fbf 0x9bc05e86130476 0x34c571484f8d56) (w 0xb6c19982fb07aa 0x1f9421380a3077e 0x2cbc03983f9075e 0x213c2a086848fcb)))) (q (q (q (w 0x15c3f288630fbe 0x196a02bcb2f000a 0x213e4e687e5800a 0x15e42780570c51) (w 0x196a429cabd0ea1 0xefc1e884491542 0x2b6454982fb05b6 0x218e02b83af000a)) (q (w 0x18bc316854512c1 0xebc00288630c82 0x16de22485b692c3 0xd1c24b87a307fa) (w 0x1c9c320830b0a8a 0x17cc0028961064a 0x65426385fd0bd2 0x150424a84870a26))) (q (q (w 0x259602b84cf063e 0x190c274c4e90b95 0x25f622985ca92cf 0x25f434388530d35) (w 0xc9418582db068e 0x25944b38ad91526 0x6542638601099e 0x125424380570a26)) (q (w 0x1ab2192c31f0a82 0x1a1c37a869b0cf6 0x14257894910c6 0x1e8c2db44af80ae) (w 0x190c2a28961092e 0x32429c0050c82 0x1f3c4b045f58bea 0x15c2fa8643001a))))) (q (q (q (q (w 0x258422384968beb 0x12bc320864310a6 0x235a24bc0050bea 0x125c0d1c79f0346) (w 0xe8c192815102d2 0x131c2fe85e90be6 0xc7c02b8513032a 0xc962a08495090e)) (q (w 0x3ee34380fb0d35 0xd605b84870069 0x29ac3d184470b6d 0x1434286770a8a) (w 0xd4049800c892f 0x6240c380fb092e 0x144c0ca84c70bfa 0x150424a831f090e))) (q (q (w 0xe8c0d18169064a 0x11240fd403580ae 0x1ea434c87991542 0xebc0028497016e) (w 0x95429787a6895f 0x26a406980db162a 0xd2a06dc0b7075e 0x36c32342558fde)) (q (w 0xbec00684ed0126 0x12bc39388690f9e 0x65426385f30bfa 0x125418f84870a26) (w 0x1c8412a86ac8127 0x24c34386f501f6 0x58c0b481a3006a 0x15c1d1800502a2)))) (q (q (q (w 0xd61928541092a 0x1bd439087570d59 0x1443581870d0e 0x24c27480fa8127) (w 0x133c1928541092a 0x1a6201ac057006a 0x150424b80050262 0x131c2fe8325006a)) (q (w 0x121c02b8513032a 0x2dc41d8495063e 0x17f42a08035092e 0x15c2898195098e) (w 0xc9424a831f090e 0x1cdc52589a88127 0xbec27687e501b7 0x1c9c0c380fb90d2))) (q (q (w 0x133a01ac0350126 0x2552012c4d9004a 0x1c2a049c583028e 0x111c22481a3884e) (w 0xc961d7881084ab 0xc940d1c4470345 0x15143d18487063e 0x68a192c3af1512)) (q (w 0xc9432d41a3875e 0x243c46f4325800a 0xcec20a88d5149e 0x236c1e0433b875e) (w 0xd2c27c8a4c8697 0xbb426c8025081e 0xebc2a0827f068e 0xc9401a80570746)))))))) (q (q (q (q (q (q (q (w 0x24c2038742804b 0x25f432e4035828e 0xc9402b802504ff 0xb6c55683be804b) (w 0x15c1d780051526 0x1e8c544870a864b 0x125e25986568697 0x9431483250c8a)) (q (w 0x1e8c22481a2895f 0x19243f2854514d6 0x121c18f865d095e 0x150442386788893) (w 0x211c2a0862c895f 0x11aa26cc4530126 0xebc3f680ab150e 0x2712235c31f0157))) (q (q (w 0x11ac31e80730e9e 0x1364257848702ce 0x15c0128449139a 0x2ac3374167875e) (w 0x1464311446b863e 0x12cc31e83f913d2 0x180455e819a89d3 0x2ac24384c70d02)) (q (w 0x12bc274846b02ce 0xc7c1d789cd09b2 0x15dc01284870a26 0x2ae224845300ae) (w 0xfe454987c908f1 0x11fa0b3c3a3075e 0x2b041e0840f0e1e 0x12cc33981670c82)))) (q (q (q (w 0xebc00280ab0dda 0x15c2bb80250746 0x2ae324844908a6 0xaec0978a4708fd) (w 0x1a9c259866282cf 0x72c24982db02ce 0x136c4a782010432 0x114c2b5828d055a)) (q (w 0xe20b3c57700f6 0x15143d18a890346 0x121c18f83af0dde 0x9520cdc3fd004a) (w 0xc7c24385450f46 0x1dc39641a3875e 0x66c1d781a300ef 0x59c002865b0cba))) (q (q (w 0x15c1d183af0156 0x213c31440ab804a 0xbec16d8a9a82cf 0x10ec20783d1077e) (w 0x160c0a380930e86 0x109c3f2419b875e 0xb6c54986448347 0x15c1d781a3077e)) (q (w 0x59a12ac4b302ce 0x15141a543fd864a 0x68c27485770cea 0x59c07e83af0876) (w 0x9412a83fd0cde 0x15c28984870676 0xe20d1c7e5063e 0xefc1a3842306ca))))) (q (q (q (q (w 0xbec54d82db05da 0xebc19d81a307a2 0x121c02b8513063e 0x9540b387e50156) (w 0x2ac0cd86a68157 0x15c012816704aa 0xcec24588de804b 0x18a202bc415149e)) (q (w 0x9459440ab864a 0x23943cf40258156 0x196c4e680248157 0x29cc32b4167800a) (w 0x195c0b38a728337 0x59c1e78459103a 0x14423865a8347 0x15045454255875e))) (q (q (w 0x68c2e583fb04aa 0x12fc37841a382ce 0x59c32643258d76 0x12fc0d186588677) (w 0x12fc32c41a38676 0xd2e54f85368677 0x21a417d84ed01b5 0x26cc3a840db8e4e)) (q (w 0x36c345833f144a 0x7ec3d18a89088e 0x1f94115852f075e 0x1a6a017c189005e) (w 0x1c9a06dc3cf1162 0x111c2dd40fb81f6 0x17ac10981fb07fb 0x1a642a287a30a6e)))) (q (q (q (w 0x36c01780fb0d16 0x121c24a83af000a 0x2a241fe402f8312 0x1e8c29b85eb03f6) (w 0x1f9424a83af0a8a 0xbc1138189090e 0x68c32e81670346 0x1752017c5410c8e)) (q (w 0x2174017864502ce 0x59c42e402f82ce 0x1e244de84d481b7 0x2b44d98af10c12) (w 0x289207dc545017e 0x10544d4834b012e 0xebc3a883c10642 0x192204bc4bb0f46))) (q (q (w 0xbc0b383cf0f0a 0xebc18084c50c8a 0x25a017c1670c9a 0x25e1d78a890a8a) (w 0x191a0d1c1a30cb9 0x144c2a0809701f6 0xebc5448487092a 0x36c01785450f46)) (q (w 0x19340d181671486 0x195c002865b02ce 0xbe0b3864d0962 0x9dc52a81c70efd) (w 0x151c1ff8556812f 0x6ec2868a2281b7 0xbc35040fb8372 0xdac30741678d3e)))))) (q (q (q (q (q (w 0x119c40281ed0a2e 0x320d1c6fd0e5a 0x31411f41b981de 0x1429d86c48377) (w 0x110c46941fb8da2 0xc063b3899c8427 0x2652190c3f111f9 0x5a40d7434b80d6)) (q (w 0xff6489891486d7 0xffe34c80e915c9 0x292220ac579115d 0x26dc0104449861a) (w 0x166a22cc57508a7 0x267a235c0c50182 0x3223fc0ef07e2 0xfc4493847f13fe))) (q (q (w 0x24a40978a0e8917 0xb560c382d4895f 0x1c52104c20911f5 0x104c2028469024a) (w 0x110c3be41258886 0x13662bb89f4880b 0xf82274c1430ee9 0x4fc44945178ed6)) (q (w 0x132c256887a8a33 0x172e03588f68b6f 0x182419f84d5149d 0x17a633e8a548bab) (w 0x11b2172ca1305c9 0x108413a85638ac6 0x119c1a685528bd7 0x1ac1b5434d883e)))) (q (q (q (w 0x17ce149859486d7 0x17d61c2844108cd 0x13a2f5c13b0bd5 0xd14482404f81b2) (w 0x18b650386fc8bfb 0x184a31ec80d0c8d 0x1ecc323466384f2 0x19ce4f586d08cdf)) (q (w 0x2aa33bc4b70d9d 0x150432340ab8746 0x19f629d865a8cf3 0x13ce28e84f3068d) (w 0x1476210841d0d91 0xdc43a384f1119d 0x26ba278c6fd0ac2 0xcca200c7050802))) (q (q (w 0x3bc4384681913a 0x110c54480388d0b 0x1a1e05b87128073 0x148a382caf7078d) (w 0x21da291c52915f2 0x77c0f7470b84b2 0xa6c0f384f502f2 0x14ec00286c682f3)) (q (w 0x7be1a8890c83cf 0x270c5678559091e 0x1f4c29680bf077e 0x13d6113841b15be) (w 0xf1c00c848f1219 0x5ea247c72f0f5e 0x89c388824903ca 0x79622d83e082f7))))) (q (q (q (q (w 0xa22387c42f0e81 0xec4009834901b2 0x41423681090766 0x2c42c687330f7e) (w 0xe4a144c135083a 0x3ac4ba43b18f9a 0x18c0a643b38182 0x10843e8406382ca)) (q (w 0x4522c6c97b04f2 0x79c37847139092 0x1c861158a3c83cf 0xdac2e5834b09d5) (w 0x160c00d8221129e 0x115c563434b8746 0xa2e145894486d7 0xfb41d183db0041))) (q (q (w 0xd8427545cb9532 0x160c164894e86c3 0x8618680208e4f 0xe8c0b785110a4d) (w 0x47457384388e67 0x1d8c1a0834508aa 0xafc0eb85250a22 0x160c00d87ef054a)) (q (w 0x8544a2411d8746 0x160c39382d6857f 0xd842e589628873 0x75e00d858303ae) (w 0x47608e82bf0871 0x4740eb85410515 0x843fe801b0b26 0x160c1f6834b0746)))) (q (q (q (w 0xa944638732823b 0x160c3fe811d0542 0x861d183ed0042 0x1eba08ec27914a9) (w 0x2bc32341d78992 0xafe10e84e08517 0x1a0a1b0c02f0c9d 0x9e43b9443982a2)) (q (w 0xa2c01786670d86 0x4c435f428b845e 0xa2c21c84ce88ab 0xb54580428b88aa) (w 0xbbc1a0800700d6 0x196c1d1828b08ab 0x18da145c01b0042 0x2672012c635004a))) (q (q (w 0xbbe17783f900d2 0x1afc33488730c3d 0x2ac4097814906c2 0x1154012828b0c8e) (w 0x9601082ef0746 0x28a422f88e90639 0x941f98923085e 0xe8c2c183410686)) (q (w 0xd1a012c021000e 0x160c153807b12da 0xf3400e899c80f7 0xbcc1f983470856) (w 0xbbe1858a8e8517 0x1fc429382c51299 0x24941be80930902 0xd2c00383a30b06))))))) (q (q (q (q (q (q (w 0xfcc179828b05de 0xa2e41486468127 0x196c38a826104f2 0xcbc207801b0cba) (w 0xfcc17980931452 0x120a049c07b0746 0x1e62162c481080e 0xbc36542ef816e)) (q (w 0xd84328434b8dae 0x840128093080f 0xb6c4cb40218cb2 0x9e450540258992) (w 0x115641a86468127 0x6c32d85830126 0x24e2c189dd081e 0x150c32380af00a1))) (q (q (w 0x27d2028c149025e 0x35c1bf89ab0792 0x160c02882211066 0x24c1a383f30746) (w 0x2aba028c40700f6 0x984169409388c2 0x151437e828d0aae 0xffc4d0871281af)) (q (w 0x103c21d80d70c82 0x197404989dd0902 0xe8c2c1801b0482 0x101c03d805107e6) (w 0x14440c3875680a3 0x253c27581b703aa 0x160c00d82211066 0x63424e882c8127)))) (q (q (q (w 0x190408e864281af 0xf2c05080d312ba 0x3403a8647133a 0x132425283110a86) (w 0x27d420582c5025e 0x24c00d879101ae 0x10ac30d83450a7e 0xe8c1f98583006a)) (q (w 0xb2455988c6806b 0xb1403d8035129e 0x27d420583a307e6 0x13aa01ac5830856) (w 0xd4288880f036e 0xe8c2c1801b0f22 0x14429f834500f6 0xd60108659080e))) (q (q (w 0x3cc3fb871b1149 0x3d439c405187da 0x144006407587da 0xd6010803500ea) (w 0x22b42c182bf1531 0x1ee1f9870e80eb 0x24e368802f0d89 0x26c22f861d01f1)) (q (w 0x248c238807b028e 0xd0c1a0858307e6 0x210422f409b880e 0x1d404d84071246) (w 0x8401a83410686 0x8632686590b06 0x295401ac1c70475 0x12a4367409b84ee))))) (q (q (q (q (w 0xb3a050c4430da2 0x944079800d00c6 0xa3451a40638e92 0x18c473827b04d6) (w 0x195c32a846d0e2a 0x24c42a080a1127a 0x4d42a280fd0442 0x15044684063887e)) (q (w 0x19643e080630c8a 0x196c21086470042 0x1e241a681a280c7 0x1c5413d826b024a) (w 0x642050c4210a8a 0x2424006897513c2 0x3ce0b581ba81af 0xfc406b830f07c5))) (q (q (w 0x3cc07882530eb2 0x3c43ac8a990f66 0x1bf443c871481af 0x11a40978a11044a) (w 0x35c2ae8a070842 0x196432686470c52 0x3e650388ee81af 0x2842092c4210e29)) (q (w 0x35c32d416b844a 0x18e010865300c6 0xb443a588e51295 0x271c4a189ce81af) (w 0x187441380d70f66 0x63637082a71572 0x22ac21d812f1419 0x20840bf8675101a)))) (q (q (q (w 0xa0c0c687b30fde 0x634413865c831b 0x187406b8826831b 0x63432e82a70af2) (w 0x191c010865900c6 0x1e62031c6470a7a 0x202206bc22f15aa 0x55c06b83f113ce)) (q (w 0x19ac36c86c10d9a 0x206c25740d78652 0x1e620c6c40f086a 0x193c31480b71382) (w 0x14e401080d7031a 0xa8446387ef09c2 0x103c32c864d0afe 0x137c2ad853b00c6))) (q (q (w 0x35e32c857f0fde 0xe9c16a80730299 0x35c436852b0a46 0x843f788c709be) (w 0xa8432c857f0c9a 0x35e1528845054a 0x41a0c6c3290d99 0x107435f40e781ce)) (q (w 0x240c17d83d7095e 0x289c2ad8a070a3e 0x1db41a18409031a 0x48406980f1021a) (w 0x231c59e82511566 0x14e449482d1043a 0x26b416841a38afe 0x68e0d1857f1252)))))) (q (q (q (q (q (w 0x68a0ddc3a70299 0x196432680d70042 0x128c186808281af 0x25e427e818b0b66) (w 0x3c41284083908a 0x35c041864c8317 0x532041c5390cb2 0x21b40bf876f15c2)) (q (w 0x8406b88450106 0x20e32c857f0c9a 0x247206bc2630e0d 0x9cc2df414d8a5e) (w 0x5360a682348347 0xed2112c3a30601 0xdc218426b887a 0x26443c5823704e7))) (q (q (w 0x91213dc227052a 0x916113824704e6 0x91e4c880d307c9 0x9ce3f589d50fd1) (w 0x1a8201fc03f1079 0x1435042a184ea 0xe3c31242c58d3e 0x16c40ee880285a7)) (q (w 0x16e216ac49502e6 0x4a411a43019122 0x9d411385a30e2a 0xc461d7899a8253) (w 0x1772194c28f0be5 0xec2c88a1d09a2 0x14b42a380a90172 0x270c2ab86130ab2)))) (q (q (q (w 0x1f821a1c22704f2 0x9e41a1855706ce 0x14c424487b8868b 0x29d21b3c0b70a66) (w 0x104c234437f8bd2 0x4cc0578864871f 0xdce1b98330876b 0x191a0afc15f0c8d)) (q (w 0xa0c323427d84fa 0x8fe11f86468507 0x191a060c0c10c8d 0x59432340c5818a) (w 0x5c6117817082cb 0x191a11ec23d0c8d 0xa0432343c98ed2 0xf2e3f486468503))) (q (q (w 0x191a1ebc7f90c8d 0x261c32343ff92ee 0x102e48486468813 0x191a21ac9ff0c8d) (w 0x8bc07f443d9266 0x8be235864681ff 0x191a22fc48b0c8d 0xecc32340f381e6)) (q (w 0x9ce13986468767 0x566173875f02b1 0x441e185350f71 0x36402642e78026) (w 0x1bf41b88358809b 0x41a235c5450ac2 0x2c2c11d448990ee 0x14c372448b817e))))) (q (q (q (q (w 0x9244a08a5a80a7 0x2cc45a449d844e 0x1e1c14c849c8947 0xd0a24ec15502a6) (w 0xd1423343438842 0xd0e21083430882 0xfb441f837d03e5 0xfb447641f385fe)) (q (w 0x26dc2ba85fc85ff 0xd1622b848112ae 0x5b20d1c2650345 0xc34004853f00ea) (w 0x1d603d83ed13da 0x1ba4321866d12f5 0x289c4fb82790ffa 0x14fc18f8021001a))) (q (q (w 0x1bd2220c3ed11ba 0x110600d84410ffa 0xfb451487f5136d 0xc3425386ec895f) (w 0x343738021095e 0xfb446e853f063e 0x1f8c08e44a78036 0xc7c01089f7095f)) (q (w 0x110625384410a7e 0x146220807500a1 0xfb43fb830d0f79 0x13240a640758a7e) (w 0x28c006802306c6 0x19f417589f704e2 0xe6c03d80510c96 0x8e1f688dd00ea)))) (q (q (q (w 0x3ec0a5858708f9 0x47c19b83a3074a 0xf34228840d003a 0x289c179853b068e) (w 0x1d402880f707da 0xfb446e800d0046 0x3dc011881f00ea 0x1924331865a803b)) (q (w 0x28c4fb853b003a 0xf8a011c07b003b 0xf32028c71b114a 0x8c00e84f30bee) (w 0x27c206401d87da 0x741a3845107c2 0x761f6802301ee 0xd1c1f688a50fe5))) (q (q (w 0x7600e842f0856 0x8e21684331149 0x1cdc37e841707cd 0x10a438a40758e2a) (w 0x1cda03ac27500ea 0x50c31e407b935e 0x3ee22d8566813f 0x47e193832b07b9)) (q (w 0x123a193c67911a1 0x1532195c7af1102 0xd5e22b833106ae 0x155c48e835309a9) (w 0x22f43a3436384e2 0x15e410a82d0874b 0xf36194859c842b 0xf7605f82450efe)))))))))) (q (q (q (q (q (w 0x1e7413883bd1369 0x7b43c343bd8836 0x284423643e183d2 0x15e4381874a87cf) (w 0x10b63c4865c881b 0x1972217c58d0cb5 0x110c05044418c5a 0x114629f89788143)) (q (w 0xe921bfc37f0571 0x107c20981c3117e 0x247409f8297057a 0x70e2a282710e2a) (w 0x1d721c7c43f071d 0x233c2ca88f10ef6 0x135443786030c0e 0xf842b043a58aa2))) (q (q (w 0x17ac1b489c887c3 0x10842ab854708da 0x11e64db8478883f 0xd3412b81c90749) (w 0x1bf456f841b0f12 0x6fc3bf43a58a8a 0x129e1b485d4891f 0x912267c3ef1259)) (q (w 0xdc3884245816e 0x270c1ee40378f0e 0xf76138879d044e 0xa1a26fc52f1385) (w 0x26d2143c3c70692 0x106c1388acd15ae 0x56605f81588693 0xf161e2853512e1)))) (q (q (q (w 0x115c2b9809d08f1 0xfb403c409d87da 0x253c164835a80f3 0xd6e2c0876509ba) (w 0x118403e8aaf00f1 0xc3419640798b02 0xcb61f6835d0736 0xcb426e84e302d9)) (q (w 0xcb407b802c865b 0x98438c8284865b 0x3dc01684330ab6 0x76403c8581065a) (w 0x193a03ccb390a76 0x59411f40f78192 0xe6e14d83e0865b 0x78a121c2430fc9))) (q (q (w 0x3642c543e1852a 0xcc0be443381aa 0x16bc21987cb146e 0x1a320bec8890b4a) (w 0x1436b447991ea 0x140c25244e18d96 0xbc34744e38942 0x2b2a275c6910d1a)) (q (w 0x89c0be44f3861a 0x1e400d868e82fb 0xf1605e83c489fb 0xdfc0d188a111b1) (w 0xe2c1c785bb067e 0x19120d1c5450282 0xf5c2b5437f835e 0x282a1c5c4570af6))))) (q (q (q (q (w 0xe2c1458261084e 0xfbc08d865b0c9e 0x31432981471556 0x32145c9f70ca2) (w 0x194c1f78147086a 0x20ba145c6510516 0x1914020880b094a 0x11fc077811900b6)) (q (w 0xa2c329814707de 0x280c32640418ca2 0x19e42fc428b8c32 0xe3e4f0800c8717) (w 0xe3c1ebc67912f1 0x19141c5806900ba 0x8bc47f405d8ca2 0x45c33c80c50192))) (q (q (w 0x8be32883f101e2 0x3ca1efc7c707bd 0x1c5437440f38506 0xf5c1868900886b) (w 0x194402e822f01de 0xf5e3a683de845f 0x284406280c10842 0xfc411784e9022e)) (q (w 0x17602e80410ca2 0x17602e838b0c89 0xb4a117c9f70c9d 0x12ec32a42d38f76) (w 0xf7e555865a8717 0x28142b7405d80ba 0x1c0c1ec866f0596 0x59403389df065a)))) (q (q (q (w 0x3ac077800d01e6 0x142418d43d9887a 0x11fe2b783e50a0a 0x11fc274c43b1025) (w 0xb0e22f866f0586 0x57c0d28703059d 0x16c03682c3047e 0x196c21083d90222)) (q (w 0x482088c43d1556 0xc5c286412188b6 0x4842b783e5062a 0xb3c39f820f04be) (w 0x6961e487028243 0x19bc11e82cb0301 0x3bc02d81a50242 0x44406280c1001a))) (q (q (w 0xb4c2364111887a 0xf5a0c0c12f0243 0x3cc11f81a58216 0x4bc38182c102be) (w 0x50c0c083f10766 0x2aac32d84210222 0x4bc06281a4841f 0x15a20d2c3f10766)) (q (w 0x19bc16682c9140a 0x3bc0068165065a 0x1cc10781a512ea 0x4440a181810766) (w 0x446555865b0842 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16979255381),(13,139103321989303),(14,123709488275657),(16,1013416031312281672),(17,9335065932723656401095),(18,125901396811813),(19,1139534415212847257),(22,76472860093845647872565441),(23,15100207189),(26,490925348289355796),(27,34088551882759),(28,2576175535504770962805170025103432),(29,391858251249369095),(31,1040450275138674823),(32,869278847165186100),(33,13825794191),(38,247720521171632135),(39,328793011045695495),(40,8302007728900002095254),(41,40135731388433),(43,4612190471619271630920),(46,869287097327599668),(49,869295340913229876),(58,38388006922706447634014270),(59,4686036001306805198930),(60,139103321989175),(61,314474552969038610054706028588),(62,2072790),(65,9372085506265330876488),(66,515044718053547153251739172996),(69,7121222419309793493125),(70,62871743399174749788635270),(73,1035951623716372582),(75,572025875844210733),(77,572025875709927444),(78,9408979012007419896009),(79,9408924951215208538164),(80,69827377766487),(83,1824004580007124998),(85,9408924972110761763009),(96,84122639949876),(98,84122639835188),(99,7969952794534355206277),(100,117108257234996),(101,954863736451145863),(102,68725181653069),(103,77379554458557169306640404),(104,68916741666347340694462600),(107,382841706414252057),(109,68725852823612),(112,391843407506776071),(113,53332622876737),(114,84023517582450822507331602),(115,688320655740154108318809391110),(121,869289846107054132),(123,84122639433780),(124,1144031961485680672),(125,1153061708313092311),(127,9297843628468399939605),(129,68723168157721),(136,631421963517690057291226423348),(142,69827377856565),(143,584376917737195180433704517769),(144,8855337954477406388256),(146,69827377766460),(148,572025876515315765),(152,8389304373),(156,68725987065873),(166,4612172442925298786324),(172,55531041890309),(175,95119098552372),(178,92919806599220),(179,1013427578131185728),(181,1085473624947433505),(182,16108011748),(183,1013428127551529143),(184,1026915284114505781),(187,17531453724441157293981700),(188,572013781216280623),(189,255033179546553311831286497284),(190,252569994295902161458660843524),(197,118210252169369),(198,139103255052384),(203,2398355985748178935849),(205,1884360),(209,4686035998007196393489),(210,4361215767763958283461648695656500),(218,220455974060076),(220,968358042658816132),(221,8892339564756990173336),(224,68725651152941),(225,4686035998006323879961),(230,1153054009718202557),(231,77380661380312225092722871),(233,562985691710398496),(235,1067421837338255380),(236,16980295892),(237,3726656680787848798228),(239,69822679752751),(241,4686036000755103023157),(242,1148538315999994006),(243,131949717749847),(247,33853944789817235360546820),(248,1153054011597119655),(249,77078356133924276428005577),(250,138553901777020),(251,127005875380399),(253,139103657705574),(254,9372026984761090752713),(255,29139474259987),(259,508942495712141344),(260,562985690569449504),(265,4686035998007800537120),(266,9408924951217691918511),(274,633898146196754203359212470408),(279,688180),(281,562979093835259945),(284,4612100382582011887636),(287,103365100077108),(289,4685909891720541708343),(290,3173222820734921252885),(291,67103315980346163873636405),(293,14610384306913283522592),(298,5839167541),(300,247727118711201797),(301,140203907670151),(309,53332421566486),(313,9445881489757880590388),(317,314462765019847561098163421208),(318,106115557187636),(319,1085494518890586238),(320,139100905914420),(321,106115557072948),(322,139101174472756),(323,27808430162463454560198676),(324,53332018651161),(325,109960827478113),(331,572024227247915055),(334,2361467000100808409132),(336,963875881762865213),(342,140200551833772),(343,1144019321397625006),(351,9445818445962919026861),(354,1139528367697559616),(361,1080973871396167761),(362,628946084028807052423378296838),(367,8522967772538641825847),(370,21103969142100037119945102567420575788),(371,3136185197056112009221),(375,414377898519330841),(376,1062975420436652196),(379,37783101318063511000547374),(380,564564738657337360201624387716),(382,65803398109453214013232656589188038662),(383,8523409190181431484552),(384,143617669242685874627529613333),(385,31133160660864922755940356),(386,463922444504342535),(392,563003285574426692),(393,8449491560009778503700),(400,8523395679382079217814),(401,53330676514864),(402,138554572865660),(403,426025),(404,1751935993403334700),(405,2535578526833688850093398754164756),(406,846769648611401780),(408,9408852905719489896601),(413,1966153),(415,224306412503116),(417,4612122915423690072104),(418,77380661308242536896733344),(420,4612140935321771057205),(421,1144038014773264510),(422,563017030140936269),(426,972890232944377992),(427,77077323008161509956657305),(428,3542202753600629358668),(429,5132046386646576256515793407713441),(432,15101231191),(433,901258132033129809411611992108),(435,454917993894682649),(437,9445881507353757933740),(439,126459139260440),(441,77077323008161510090875033),(442,572010483352567863),(445,118761685901462),(447,96768030212136),(451,563003284903239712),(453,1867849),(454,4685981954812607651913),(455,8523364146484884848772),(456,53332421533776),(457,831929559901807477600748306448),(458,4686035998007666155573),(460,9408974517204422500559),(461,572024226576769071),(462,8892303538159263228040),(466,314474553042870632792386609225),(472,6815199145690284639452817552310288),(473,7933005268139210072116),(474,35737685041177),(475,51682885181459),(476,14351972260597132320786),(478,8449171789044414685237),(482,414377899526201397),(485,9445602264931716177972),(486,247607655226182268162763169796),(494,20771215902906637951035321897233743896),(495,1015860),(496,4686036000755102965813),(499,79171347513424),(509,15436906696),(510,2089303610390326816050881071562756),(511,1031427680103465012),(512,314470925601283958557255327788),(513,14757823148216879308818),(514,572025878663061551),(515,15101247700),(516,968358592548855860),(517,84122639843380),(518,9408924951217557569705),(520,140200014872742),(522,9408924972109620846768),(527,563003284097826848),(530,32946918257610494450909188),(534,139646366220380),(535,138544975093785),(536,212951378718396210410770571270),(537,1751930493294796804),(538,9371972878885681070140),(539,138553499295951),(540,90718098333721),(542,9445881489758484693044),(544,1144031961485680702),(548,8523364150336396927121),(549,1787975784867209222),(550,4649011904371877331020),(551,866596112242166784197556568142),(552,15436783784),(553,8302016736648811298949),(554,9445818439364641030196),(556,69823768090473734640025733),(559,968384431541919796),(565,38388006891177951707627582),(567,50583239294995),(568,77379554463064067738771616),(570,68725181480985),(571,69826370822199),(572,9298113876332685008950),(573,68010268698601747599925408),(578,213861857525859),(580,14646962506250126950404),(581,46733271146501),(583,270246217769164845),(584,1966310),(587,1884201),(588,16108011720),(590,38385424153325907137044505),(593,238718270792998917),(595,8275532637153315603952261388664876),(598,68726725288027),(599,1026890542418370613),(602,12752183319),(609,563009333559468052),(615,1013431976378949785),(620,77077913344508114606137545),(623,563017579560869933),(624,1144053407936053374),(625,9408879926766961213574),(626,572025879736918108),(627,68725651185689),(628,122605210968156),(629,963886880704430134),(632,21104030036376312445122396702735024172),(633,1148544913673740489),(634,309518863323345474196097916981),(638,1139534415145738326),(639,1148557009375387855),(643,19647295310230786880356356),(645,69823399088010775026008198),(651,999917878961709188),(652,4612122914325856264217),(654,138552692973661),(657,633902075796053849198336278702),(677,990910679572848773),(682,38388006963242141405921340),(689,309514329667076999896604573728),(690,38387453493360987906490416),(694,1153061706366836926),(698,1040455223679312073),(708,77078319199900433626169534),(709,213856219611140),(710,68725986730009),(711,216055242866692),(712,218254266122244),(714,213858904293420),(715,222652312633348),(716,224851335888900),(717,109413689081988),(719,3186967),(723,3219749),(724,3252517),(726,3350821),(728,30829748429675369062522886),(729,2072663),(730,216057927548972),(731,15053106176229601189969),(732,217707194990636),(734,222105241501740),(735,224854020571180),(736,3187007),(743,3219781),(744,3252549),(745,3318085),(746,1010196855121254340687550840876),(747,3285319),(749,14647120165776485146642),(750,217709342736460),(751,1148538315932745878),(752,218259904036963),(753,33853243727977340482420752),(754,3318097),(755,1148557009375207613),(758,47832447107091),(759,3318111),(760,140202833862860),(762,508960090381541455),(763,959377234770149510),(764,15302459433),(765,18135842856281024290144260),(767,18135842856281025699545094),(774,72846230253995843654844549),(775,33854018585804027250196524),(776,35737685065760),(777,32989040254996),(778,140200014872726),(789,9372080965826292457557),(798,1148550409083945012),(815,9408924968811555397777),(816,139653413634174),(817,68723168157716),(818,9445877012551230136485),(823,106115557081140),(824,110621398517234025747955790),(825,77078356138419077612617814),(827,125358687789142),(828,1876020),(829,562985691240636452),(830,1745020),(831,571992889958408224),(832,571993588077164205908774281352),(833,68723033800729),(834,1040450275608043655),(835,4612122915425703338009),(860,110621398472192531379150926),(891,463924093772251215),(892,131956831862838),(893,382835107532316694),(894,69827377741886),(895,51682885672982),(896,563009333223923780),(897,140200686117036),(898,901254202544546668358113001492),(900,382838957366747161),(901,14646962521644095184919),(902,172880058922299996417120099891054009958404),(906,69827377725500),(907,959350843269857414),(908,32989040255001),(909,1013430327178879126),(910,106113677860960),(911,125354526449688),(912,549493036447866899),(913,977365238222078024),(914,1153061708514517182),(916,58032202864642391802298408),(917,1040450275608436886),(918,69827377872990),(919,30240126828564),(920,8523143429417253658646),(922,968391028141875336),(923,69827377872958),(925,4686035998007800373303),(926,3172948079714691497988),(930,105015239254048),(931,3320765255823988736044),(934,968384434159108228),(937,131956697399320),(938,571992890495336480),(940,12282355862),(941,1085473624411111560),(944,1144019321397624999),(945,1144045712428294318),(950,100615582834820),(952,69827377766453),(955,571992890495352870),(956,972861641278545941),(958,69827377741871),(959,32989040255012),(960,2140029502323630850052),(961,30226466255621554296102916),(963,34088551882790),(964,69827377856604),(965,571992890495377446),(966,626470505961037424157638836400),(967,8855464076159572877366),(969,4685909891719534927897),(970,454914145604223049),(971,67626139820052),(973,633902378433359639374187585708),(974,563000535318700052),(976,8412616117598292582454),(977,563017029469773901),(978,69822882543159460287029401),(980,382836208453320729),(981,8449581677641454919816),(982,4612100396326712680473),(984,51130982113313),(986,68725651431484),(987,563000536661000252),(988,382835108740366361),(990,1884388),(991,53332622876704),(993,572010484829167686),(994,8523220012053610373207),(997,30240126844950),(998,563003285440143392),(1001,563000534983155732),(1002,8523260544995784310824),(1003,53332153114644),(1004,1148557009375518913),(1005,972895730300821651),(1006,4649007398023202455628),(1007,138554573111420),(1010,8322211925),(1011,1153054011731583152),(1014,68725181661204),(1019,972895730301067411),(1021,1153061707440644286),(1023,69827377668161),(1024,1035927981732978822),(1025,1144046262251012262),(1027,900799092458987540),(1031,633902075796053849198806286529),(1034,69827377668149),(1035,9445818459157327061168),(1036,12282282007),(1038,9408924972110023606472),(1040,127006345191599),(1041,121504558719036),(1042,9445602263833748177041),(1043,140200686051494),(1045,210474894029341685010047090692),(1047,15436677161),(1048,1148550411634589889),(1049,9445818464106471563440),(1051,16107995177),(1052,32989308690452),(1053,30830818381368988665061396),(1055,77078356133924276428005582),(1056,140200686051478),(1057,8892344072204908544136),(1060,117108257235078),(1061,72846304040972138493051015),(1062,16107765928),(1064,7969817686545534091396),(1066,139654084722814),(1067,131956697645110),(1068,140200013987863),(1069,1638501),(1070,1867976),(1071,15302459505),(1072,125357748830262),(1075,125358688501846),(1082,382843355748802580),(1083,1787959290313760772),(1086,3173083187703512612868),(1087,212944427136656475319624056836),(1089,1764713253186938012756388855562244),(1090,53332421550148),(1091,572010485097603104),(1092,722987209224346665920328048644),(1093,1040453574210543817),(1094,118209782268051),(1095,51682885427219),(1097,563003285440167968),(1098,572025879736918076),(1099,4648867771589467684908),(1100,4648867771589669011500),(1101,68725651284027),(1103,30224768984008543076139012),(1105,382843355815747604),(1107,2535541388028047405901083754987552),(1108,127008022913159),(1109,1148550411030372535),(1110,118209782145156),(1113,69825297080375),(1115,130857387614409),(1116,1148550411634532553),(1117,103908211408928),(1118,572024229395554336),(1120,108312969494662),(1121,968374536339767428),(1122,1040449725718405270),(1123,132504104681649),(1124,58337607564899076342235230),(1125,15033565217),(1126,15436906537),(1128,1867817),(1129,563003286044188704),(1131,140203907670182),(1136,1153061707239137452),(1137,1148550411030372524),(1141,1040453574143418569),(1143,68725987065888),(1145,8523287566048020906046),(1148,15032918049),(1151,68916741666347340694356100),(1153,68916741666351189388239046),(1155,8191327264457543311495),(1157,1144046262788169902),(1160,68726255427661),(1163,2089231806845254059076751080964100),(1164,116551789518869),(1165,1148538315999994054),(1167,123709890928846),(1168,33853944789819433645621292),(1173,69521536635570077278847113),(1175,138553902006396),(1178,9445881516149314232496),(1179,122606351818844),(1180,972865490711117959),(1181,30225949719762040749342724),(1183,126457260458038),(1184,571987392802971689),(1187,30830486416546749686530052),(1191,9445818463006959935664),(1192,454914145604149268),(1193,563000535318634528),(1196,1035911484024725525),(1197,391858252256043033),(1199,53329870921750),(1201,77380144799411771899830473),(1204,1153061708514517214),(1205,1085491219885859020),(1207,35737685082132),(1209,46733606707253),(1210,7933005268139210096788),(1213,68723033915417),(1214,1148550411634614491),(1215,4612068860133533720601),(1216,35737819324436),(1217,8449622213886123122823),(1221,8892362091551219982469),(1223,571992890830938160),(1224,571992890495377430),(1230,8892344072204908527752),(1233,1148524020133838998),(1234,71637267500358471861739718),(1235,1144046262788145329),(1236,47834460635158),(1240,79171347292193),(1242,563003285440069692),(1243,123709689569481),(1246,563017029805056045),(1247,127008023060646),(1249,563000534513369133),(1257,9445746381771072995481),(1261,572010485164728352),(1264,1040449724912705683),(1267,1040449724912951449),(1269,1148557009375518910),(1271,454893802491289620),(1272,391843405828882440),(1273,139103322218702),(1275,1744948),(1276,125905424130100),(1278,1787976884513071108),(1280,8301994206003068993669),(1283,139652338819167),(1284,16107995336),(1285,139646366089276),(1288,9664471073),(1290,1842001386330562566),(1291,572013781216305199),(1292,999917878961954963),(1293,139654084493438),(1296,131954818596918),(1299,990909029500002437),(1301,391847256133115929),(1302,563003285440184340),(1303,963883583378350217),(1304,118209782268057),(1307,382835107062530056),(1309,3210048751038498021398),(1311,1638513),(1312,959350843269759108),(1313,1966280),(1314,7969961814378463568008),(1319,68726725238869),(1321,4612122914324849532953),(1322,69827377856572),(1323,382843355748802585),(1324,454910297112125460),(1326,549493033964593171),(1327,68723436593188),(1328,572024229798355023),(1329,3726625148993857298457),(1330,68725584339012),(1331,563005484866117705),(1332,10810242428942808555524),(1334,131956831617048),(1337,1638503),(1339,725148265993715797),(1340,139653413404798),(1341,7969898772232433369169),(1342,53332018733109),(1343,91813382119477),(1345,90713400713236),(1346,391835709247488007),(1348,572025877991931983),(1354,139103254118496),(1356,106115154411670),(1358,140203907670214),(1361,2213847997219260760069),(1362,382836208453361669),(1363,68726725247027),(1364,131956697727040),(1365,2072628),(1370,68726724984883),(1371,68726725189692),(1373,391858251249393671),(1374,15089828512194930057237),(1375,76774168810667520975085650),(1378,1867889),(1380,1071983719270170824),(1381,1148541614467653830),(1382,563009333223759925),(1383,563000534983155748),(1384,2028401911310838193864330094723078),(1385,1148550411634352318),(1389,1148550411634352311),(1390,8412399899736201928725),(1391,563017030140862524),(1396,7969930299079226704006),(1397,3136266277794537988117),(1401,1157557610485874752),(1403,13429734148748914237484),(1406,722987208043732520057752944644),(1409,132506654728358),(1414,4648867771589668995111),(1416,9445818463005617758384),(1417,42540184490400455946929042787837460656),(1421,722987208486467894123423760388),(1424,454910297111830548),(1430,1376369),(1432,1966308),(1433,131956697989216),(1436,2072776),(1437,2072649),(1440,2028451434957481429006789376000004),(1441,139100435546166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2705605,get4 s2705605 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2705605 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e40b2874d11fd 0xecc1f880730eb6 0x238c21084e88303 0x196c0af820f813e) (w 0x4443ad81111556 0x8f6020805d0ca2 0x48c18d82a30e49 0x43c3ed81e506f6)) (q (w 0x3407584090c7a 0x6042bc823d00b6 0x17402089f70222 0x3cc107410f8ca2) (w 0x444555865b021e 0x3ce020805d0ca2 0x1ed43748abf0d95 0x27e442e410f8e2a))) (q (q (w 0x19440c08221035e 0x196a088c05d13ee 0x27dc0c08aab0516 0x174020865100da) (w 0x107432741118222 0x6e44ba412393ee 0x50c0904181865a 0x48c1f34121825e)) (q (w 0x6be10f82d3043e 0x282a090c12105b1 0x48c0d7812104c2 0x2aac32d84610b0a) (w 0x98425b84348243 0x19e40d286590302 0x196c09083b308be 0x3cc08881231556)))) (q (q (q (w 0x106020865100ba 0x68202ec0f10eb1 0xc443f240f3802a 0x19140af840c8223) (w 0x2b1432a84bd0cb2 0x2cb2090c679047e 0x48e32c8b3107fe 0x6064fb83610081)) (q (w 0x1ba435a82430d25 0x19e442e41a58db2 0x84c0b588c8835f 0x8bc2a2804114ee) (w 0x4840918653140e 0x48432e8041079e 0x2822090c18107be 0xa0c14286790f36))) (q (q (w 0x10f4164866f0242 0x15b41d541238242 0x231c28087e70a4e 0x1c0c337884d013e) (w 0x48413e82830246 0x1e940b6409f8302 0x2cb413e82830cf2 0x14042b441238cb2)) (q (w 0x48c14187030cde 0xbda04fc121013e 0x48e21085590bea 0xf2c329828d0881) (w 0xa1432d8041079e 0x50c04f81810242 0x3e61e780f882d7 0x1020dcc42113b5))))) (q (q (q (q (w 0x194c142865b01f2 0x6040b588cb013e 0x604329409f8242 0x984091865881f3) (w 0x10407c82850cb6 0x27c2bc866f03ba 0x49432e409f8242 0x196c13080f9013e)) (q (w 0x1fb204fc121050a 0xebc3f2809f0146 0x16c32240418082 0x27c02080f680b7) (w 0x2441bc80868083 0x50c0db821b0116 0x166c324408780c2 0x1cd400680ef07c6))) (q (q (w 0x2460d586448117 0x11440b68a830eb5 0x14fc08b80a30082 0x22e045868501de) (w 0x128417d81731475 0x1f9a04fc0dd093e 0xd1a07bc5690e8a 0xfbc1b940f986aa)) (q (w 0x48e1b8860e8243 0xae41da81e10bf5 0x42408282bd0062 0x1862092c0af04de) (w 0x4cc314416b826e 0x6ae4d886528303 0x6de1fa83ef080d 0x3409b80610c31)))) (q (q (q (w 0x45449c811b01d2 0x1640b54061825e 0x32420580cb0232 0x23e409781b700c2) (w 0x185c09f862080b3 0x4f40a0863880c3 0x16602c81808193 0x18a2065c01d0c9d)) (q (w 0x32403041378082 0x32634387e480c3 0x222a09ec3f308e1 0xfb41a2414188ba) (w 0x6061f7835682d7 0x1f920dbc2a90429 0x1e8c3f241e591a6 0x84e2bb836a841f))) (q (q (w 0x1e32043c007010d 0x15c3f24215803a 0x536138814c80af 0x220a10dc545052d) (w 0x2d4173421f82aa 0x8f605b8430845f 0x191210bc2170c89 0x58432242198432)) (q (w 0x57e0af864482c3 0x1912110c2210c89 0x84432242238446 0x1b603686448423) (w 0x1912038c0710c89 0x19c322407380e6 0x17e02f864480cf 0x19120b2c1650c89)))))) (q (q (q (q (q (w 0x60c322417f82fe 0x6260c486448307 0x19120c3c1870c89 0x5a4322416382c6) (w 0x1ae035864482d3 0x19120c2c1850c89 0x69c32241a98352 0x6b60d68644834f)) (q (w 0x6420c7c195031d 0x8840d64191832a 0x97e0c384a4832b 0xfc413ec0730665) (w 0xa2e0c2800c850b 0x9320c7c1f9031d 0x26c14e41f9830e 0xda406d8562849b))) (q (q (w 0x1e243ee40db88da 0x4411b4297895a 0x230a11bc0b3020e 0x19c461401f803e) (w 0xaa629a8b408547 0xb061e1834f05d1 0x267408d8223029d 0x65417983f7035a)) (q (w 0xb2603980908587 0x422165c3a305fd 0x584048406180c2 0x11ba156c06b055a) (w 0x10cc2c581050256 0x2a8c09242cd809e 0x49609980af04de 0x29e053846f0b2d)))) (q (q (q (w 0x4ce10c82110379 0xcd2167c41b1599 0x61c41342d380e6 0x256c24d87ca85cf) (w 0x45217bc53101ba 0x19c50043118186 0xc460748310862b 0xc5e0c388190e61)) (q (w 0xc6e428805b0019 0x297c11a801502b5 0x169c2da82690452 0x22e02d808a865b) (w 0x7f41bb803f15d1 0x3e201fc30d116e 0x28c207cc1411236 0x241c0c84141830e))) (q (q (w 0x10c1af808e866b 0xd0411181ad066e 0x6144d1408f873e 0xc34340434181da) (w 0x476265811c868b 0x6aa045c0070115 0x31c428434f8446 0x3140b2823e818f)) (q (w 0xa8e0c382a286af 0xd7e1bf88010121 0x21a1b4c1870359 0x5c397407f80fe) (w 0x9a410f40878032 0x20e210fc72f0c26 0xdb41e9436b84d2 0x3a4420436d87aa))))) (q (q (q (q (w 0xdce0c2825286e3 0x642182c4430609 0x8742088a99008a 0xa9c16881b70442) (w 0x6460af8702808b 0x238c01e84db05f1 0x1d341a3845b0bbe 0x1e28d800b000e)) (q (w 0x652005c2e1113d 0x5c201ec05f030a 0x64411f417183a2 0x43430a421d85a2) (w 0xbe60c18b02821b 0x2c4429082110a21 0xdde00d86948423 0xde603c801b0d15))) (q (q (w 0x1a7c03c801b0d19 0x2740118aca86f7 0x136c10c85288047 0x262c4c1800c813b) (w 0x9ce0a482728433 0x145c1d6807f11c1 0x4841f783310302 0x51c16c407f88ae)) (q (w 0x10543f3896a8243 0x60627c897d0442 0x51c18883150635 0x73416b431187ea) (w 0x5260a483a9104a 0xc440d4876113a5 0x26da0e6c2210242 0xfcc240847d0856)))) (q (q (q (w 0x6a209ec13d0be2 0xafc0ea80070326 0x253c055845711c6 0x8842938501126a) (w 0x19c00640078746 0x584145405b80b6 0x3d412940ab84a6 0x106c1ee40f5830a)) (q (w 0xb342d241618692 0xa2431841859112 0x2d41748a6483ab 0x11a413a80da816b) (w 0x16a4302428b8836 0x941e342bf82b6 0x106c05b82ef0986 0x115c2678698804b))) (q (q (w 0xbbe0178650859b 0xd8a18dc1250c81 0xa2432942bf857e 0xd8e25886b28663) (w 0x2ae30a80ab06fd 0x190431785e70089 0x61438443a98af2 0xeae3d883c6830b)) (q (w 0x1a4a1d4c1310751 0xcaa1d6c349077a 0x5ea195c2271386 0x29a458d417b81a6) (w 0x194c53e864a8767 0x106400c83b2876b 0x4121d9c3c10786 0x4c416643c98e16))))))) (q (q (q (q (q (q (w 0x66c1da89730046 0xb3627f89f28047 0x20fc17a83130fbd 0x241c50c816f001a) (w 0xc4e0b683ed08ae 0x7cc37c897f0fbd 0x66c53680b70626 0x258c166831a83e7)) (q (w 0x84a166c4570aee 0x1eb4317836f013a 0x258c20783a3059a 0x7cc4b984570aee) (w 0x192c0cd83b50046 0x24840a640238c9e 0xef43f241f386d6 0x1bb2109c6dd0da6))) (q (q (w 0x12ac36d81fb077a 0x36a109c16d0426 0x36e3f281e50836 0xb3c37b83510f05) (w 0x1f941d780570222 0xb3624585130ca2 0xc4e32d85390d9d 0xb3218dc2710fca)) (q (w 0xb36254831b063e 0x1bb41a483bd0dc5 0x84c32982cd03f6 0x8c17780230336) (w 0xa2a011c64f0c96 0x9d423a421380b2 0xb3614486288517 0x1ef2150c2a1156d)))) (q (q (q (w 0x28b2011c0230cf2 0xd7a1dac41b0f6a 0x412024c0910092 0x47c249435f896a) (w 0x238c0b184db06fe 0x24d440b834708b6 0x92208fc5790442 0x5440b9872f0ef2)) (q (w 0x1cc1f8837f035a 0x88408f836f044e 0x8c248819b0c92 0x47c12a8650823f) (w 0x6a402f8192823f 0x64e11081b706fe 0x47c0dbc3310c91 0xdc407880aa823f))) (q (q (w 0x90411083a900e6 0x744086827c8157 0x1cc1b8837f1182 0x15e415382d7007a) (w 0x274471410d8442 0x794449843b0702 0x4341b786390af2 0x2ac328831d0cb6)) (q (w 0x179c0cd803d126a 0xa9c16b812f008a 0x47c24882210af2 0x2dc1af403d8046) (w 0xa9c16b812f007a 0x12442bc8221023e 0x84003403d8046 0x66c18f803d05de))))) (q (q (q (q (w 0x8c24885790a26 0x89442140078c9e 0xf603983f9028e 0x88416881910325) (w 0xc7c28980630af2 0x149c41981ba808b 0x15e431e866f0a02 0x1c11080450082)) (q (w 0x1e0cd80230922 0xef4011c7e50ca1 0x27625c86a4808b 0xc3414282f5071d) (w 0x3e2055c9bf0312 0x3e6186807307e2 0x1c4030410d8c52 0xf242dc40618096))) (q (q (w 0x5cc3c382930566 0x7140a880610122 0x35c32487090e5e 0x18607c810d016e) (w 0x182038cb210765 0x290c325830d04be 0x1143294061800e 0x2fc212404580c2)) (q (w 0x4441678abb015a 0x1b3c3f283af0fae 0xd240f386d281af 0x11442b80d7096e) (w 0x184521831f0ca6 0x6b40e5841081af 0x4360c380730592 0x35c08680450ea5)))) (q (q (q (w 0x1b4a06bc0071486 0x2ccc52987e50cee 0x11603080d7008a 0x18c408683430d11) (w 0x1a8455486ab004a 0x18402286a3058a 0x1942012c0071486 0xbc0038a4309e6)) (q (w 0x194a012c025008b 0x18629c865b077a 0xd1c3f3834f01ed 0x196c27f857101f6) (w 0x3de00380d789f2 0x1a443d084790f6d 0x12ec36c40fb8a9e 0x18a208fc1610d66))) (q (q (w 0x9c408f80fb0282 0x1c012806101ee 0x294c3294061879e 0x1c012806101ae) (w 0x1c01288b90c96 0x14e425d86ce80c3 0x35e3f2865b0d62 0xaac02d813306d1)) (q (w 0x61c129824f01d2 0x18cc25d8adc81ef 0x1e741de80fb01ee 0x9c40038a530836) (w 0x270c1e640fb81ae 0xebc01d84bb15a2 0x19ec27a80ad017e 0x3ec3ce811f044e)))))) (q (q (q (q (q (w 0x194c529841b077a 0x9428980d704e2 0x61c46b403b80c2 0x35c4b9868e81af) (w 0x2b7206bc0070fca 0x1e741d6810d0692 0x194c27a841b077a 0xec18f80d704e2)) (q (w 0x1840128513000e 0x270c2cc85d48077 0x26a417082dd01be 0xd941138abb077e) (w 0x235c40e82fb0faa 0x144c34e84bb153a 0x18c206bc6a1075e 0x1a84344810d0192))) (q (q (w 0x1aac351841b01ae 0x94030803b058a 0xb8c17e40c9800e 0x112c2ec8601098e) (w 0x2aec1df832b157a 0x106c06b831f0192 0xb1435086ab075e 0x1254030803b0d46)) (q (w 0xee0128513000e 0x1862bb845712d1 0x1c012803b05de 0x941738648804b) (w 0x3e4166803b800e 0x8c32980071486 0x10ec41840c98262 0xe0432d841b08ce)))) (q (q (q (w 0x88432984150fb2 0x32601280070192 0x15ec0c080f900fd 0x1aec25c86e680ff) (w 0x641d5825881af 0x1aec06b8487030a 0x190407f872f0de2 0x60401d80790262)) (q (w 0xbbc03f84f30af6 0x9600380250192 0x19e4430403b87be 0x1a72064c14100ff) (w 0x1a8a04ec213013a 0xa2c35440d78516 0x19e431480d7013a 0x9400380c90c92))) (q (q (w 0xa5c469409d8076 0x1e3c23683850712 0x18bc09f84790cf2 0x153c34b86890d22) (w 0x93c156800c8193 0x3240c3888d01ea 0x1c01d809d01f2 0x128204ec3cf004a)) (q (w 0x22e403f40c9830e 0x1c04e84f90192 0x1ac006407f804a 0x16dc05a405f80be) (w 0x16fc14387470ba2 0x1f344a983850496 0x1d4c09f8519040e 0x3e432c841b1136))))) (q (q (q (q (w 0x1c33c8a09063e 0x19e4352406b804a 0x3e40ea409d8972 0x1ac354809d0d3a) (w 0xec03f8025000e 0x22e40d7403b8ca6 0xee003803b004a 0x9d406d40238046)) (q (w 0x76432d406b8276 0xec035865080ff 0x8e329864b0046 0xb9c3248289026d) (w 0x194c00380250046 0xa8201dc0450047 0xe8429084c9005e 0x19e41cc83470aee))) (q (q (w 0x25f40308aab0cb6 0x94003803b09f2 0x12e4319403b8046 0x4bc403863f0c76) (w 0xa0c10e82d90146 0x15ac33c8703042e 0x604139845709e6 0xec020857b05de)) (q (w 0x193c00380250046 0x138c02382528047 0x1952012c187094a 0x1304011403b877a) (w 0x2b423740458cb2 0x195c2598022808f 0x2760cc872e80d7 0x2b6134854915bd)))) (q (q (q (w 0xaea05ac0410c95 0x19cc32d40d780b2 0x20bc4f586ba81b7 0x37e01184c5008a) (w 0x11446689eb0dcd 0x1bb207cc023097a 0x3e445c80fb8a72 0x11401184b301be)) (q (w 0x3e629c865a81bf 0x1aca07fc02311a2 0x13140f7410d9172 0x2b3c1a482cf02a6) (w 0x1f4c05f87b5077e 0xb3a08fc2710836 0x47a099c9c303de 0x3fc01180450a26))) (q (q (w 0x22e434a411f8ca6 0xc9c01141378d16 0x1a7208fc11f02a7 0x11520b0cadb1172) (w 0x1142bc88ab126e 0x61609880fe8303 0x192a0b0c1610cad 0x47c0c286490302)) (q (w 0x194c07fc0ff0836 0x60614680de823f 0x106c4da8af70ab1 0x11a4253846c830b) (w 0x180c0c282b30f9a 0xa4c14783290b7e 0x9d419141898836 0x4ec4a941818302)))))))) (q (q (q (q (q (q (q (w 0x36a0c4c4bd0312 0xa3402287e50966 0x62206dc1810046 0x11428980db0836) (w 0x194206dc11f0046 0x37e14687e501be 0x1cf405b80550655 0x1560238aa50062)) (q (w 0x131427a82310655 0x5dc3e580550342 0x89c05680470466 0x130a02ac41b154a) (w 0x922056c41b0e0a 0x113a04ac22d012a 0x5de1748339019a 0x26d42ac801703dd))) (q (q (w 0xec20c0c41b076a 0x2b409681270112 0x16ac2d685e50c12 0x131420d819f02ba) (w 0x7bc1e34089897a 0x1cf2093c41b0986 0x2a9a080c0310202 0x20ac12483bf03de)) (q (w 0x68409380950202 0x2c3444b81eb0112 0x60412b80550836 0x2b202ac4c5097a) (w 0x2262ca86030176 0x4e00c80130341 0x4c1e3800f01e5 0x95c02a808902ea)))) (q (q (q (w 0x12f4262841b0302 0x17342e0829e801f 0x26d42ac835105d2 0x12f4262841b0aba) (w 0x17bc0bb40138046 0xa7c2e185c90b9e 0x4c0e48a4f0e02 0x13141e7841b0aba)) (q (w 0x6c40d98023097a 0xed400b89b48027 0x130c00b87008033 0x3c00980190392) (w 0x114289855d079e 0x106c06d811f0046 0x20c42c4400f81be 0x334233843b0cae))) (q (q (w 0x17b455380e11276 0x15740c08b0d03de 0x106c14680450a26 0x12f426284b30a9e) (w 0x8c3eb8111002e 0xc1c29780e08027 0xba41b683d5041e 0x17142e785d713fa)) (q (w 0x6c414f85c30b8e 0x12f400b80130366 0x1f5c08884b3098a 0x37c0078651075e) (w 0x47c011855d01b6 0x15dc392400f8ca6 0x1142bb87fa8027 0x5c0098092802f))))) (q (q (q (q (w 0x4e02280230966 0x63a007c28d001e 0xea00bc8d704b6 0x14e435d4019897a) (w 0x22e42fc403b9172 0x8c26280450076 0xec00c83268077 0x1314022806b021a)) (q (w 0xc6c15b40198046 0x15601184bd001e 0x6402a80d70c91 0x58409b4019801e) (w 0x8c26284b3008a 0x1a9c098806280ab 0x8c26284b30d2a 0x144c02a86510fca))) (q (q (w 0x2b4c3444089808a 0xf4421d8588812b 0x25456d8a9d05f6 0x192a04ac005075e) (w 0x8c04a801715b6 0x22402280550ca2 0x5cc25040198032 0x13e400c800f0f0e)) (q (w 0x1952007c04500d6 0x8c25e800f0cf2 0x52c032860c801f 0x241c50c8219001a) (w 0x115c1f6816b0042 0x24c466882f0d2a 0x8c26284b30a26 0x6600780450aee)))) (q (q (q (w 0x5c35889b7039d 0x6427c806112fa 0x1142bb8023098a 0x66007802f0026) (w 0x64120801700d5 0x114011800f0026 0xe4c1c185d4801f 0x61415a87cd08da)) (q (w 0x16542df85e50c06 0x80c20d889b0b7a 0x4e20d81c1041a 0xc4a00bc4890b71) (w 0x1f9401184bd0076 0xe9c224401980d6 0x1e1c0f088988077 0x704009818102a6))) (q (q (w 0x157400c841b01fe 0x12f426280450a26 0x194c011800f033a 0x15626d894e8027) (w 0x253c4ac840f03ad 0x188c35b865f12c6 0x115c25984c500c2 0x4c02285770402)) (q (w 0x3c011820d0032 0x194200cc01305de 0x4c017804500c2 0x1a9c02a88e280c3) (w 0x18425988cd105e 0x15dc00c865108ae 0x3c1008013005e 0x3e32780450046)))))) (q (q (q (q (q (w 0x194a009c275083d 0x19f400740198b1a 0x1160b4837e8047 0x1f2a009c13b0025) (w 0x14fc3de405590ee 0x14fc1fd4061801e 0x1ae29f885c80cb 0x186030800f11d6)) (q (w 0x22639a87170235 0x18422b80130ca5 0x222049c0230c96 0xfac0978a1100da) (w 0x18a41f5808b11de 0x8c030843b001e 0x115c32940898126 0x1634044408b80c2))) (q (q (w 0x3c4fb80230116 0x18421d88ee8113 0x22626280888117 0x1932049c0730739) (w 0x22c01140898112 0x44c0408a408047 0xcbc18783db011a 0xbac508806f073e)) (q (w 0xd1c00783eb0112 0x4bc030845d08b6 0x14ec21780230c52 0x194c00789f7001e) (w 0x1974011c06108ae 0xf1c043858e80c3 0xdc07282450b42 0x2a037c047044e)))) (q (q (q (w 0x2e02383c712a2 0x195a040c16306fd 0x193425886490282 0x1dc407c885c8113) (w 0xdc283408b80c2 0x2364a08295032e 0x18a204ac36b0499 0xb8415f40ad81e2)) (q (w 0x1a8c20d86aa8177 0x18ac36540cd8d3e 0x454075805a81af 0x9dc2dc40db8236) (w 0x128c0f740df84d2 0xf041e385530a6a 0x39605b8797016e 0x522028c3ed00a1))) (q (q (w 0xc3422c40f38b06 0x30e061805a81ff 0x89c05480b910fd 0xe5c18482d28173) (w 0x9bc1ba410187e2 0x200c1528820821b 0x1df414e4113830e 0x245a08dc4470dfa)) (q (w 0x71c05d411f8e42 0x53443a8a630476 0x61c12940bb84e2 0x1edc1a48132824f) (w 0x106c3ce80bf04e2 0x4ce2bd813c825b 0x16a09bc4270789 0x160c01e40e981d2))))) (q (q (q (q (w 0x51403680c6807b 0x8dc135830280db 0xedc11380dd0f26 0x86c2ff413b8886) (w 0x16e42d88054827b 0x51601b85b080ab 0xa543c5875503be 0xe441dc4149827e)) (q (w 0x56c2d284850a6e 0x13bc222855e8297 0x2bc4518a56829b 0x5760fd86ec82a7) (w 0x2320b0c4fd0d41 0x152046c99101aa 0x58e309804f04ee 0x1b2200bc36b002d))) (q (q (w 0x58436a416986f6 0x1e400d869a82c3 0x5d62d9865a82d7 0x1a4a029c0530c45) (w 0x2ad411a41778a7e 0x6162968a588303 0xa7437e81230e6d 0x2ee05b80ba8247)) (q (w 0x62636d808b0da1 0x63e360808b0d7d 0x7a0c8c0610ca1 0x8840ca81a91152) (w 0x64e325801f830e 0x65e37780230da1 0x196a0cdca950dbd 0x8c36a419d9676)))) (q (q (q (w 0x61c3e2419f8dea 0x13dc21f807a8343 0x15141c388bd0ce2 0x294232814a80f7) (w 0x184c3bf87150166 0x52e04b82270a8a 0x176c201833d0d71 0xc0528162835f)) (q (w 0x6d42f08537035e 0x1ec0a5826901be 0x25c113832d0c16 0x12ec1dd85450736) (w 0x106c027800a8007 0xc0c780b70f52 0x6743298097063e 0x2952001c33b0a26))) (q (q (w 0x1922005c27709a6 0x64c32840038006 0xc32981c30cae 0xe262819d0676) (w 0x13e32481030339 0x88400f80f300a5 0xc19d86510c96 0xc7c0354003809e)) (q (w 0x1ee2a280ba80d7 0x144c03d806b0c9d 0x13140ce833b0006 0x26c1b581228007) (w 0x194c0d0865680d7 0x6a2001c04f0006 0x3cc02981870872 0x13c001864b0442))))))) (q (q (q (q (q (q (w 0x494262833b033a 0x1ab401186a08007 0x14e0018190809f 0x27a001c0030cb9) (w 0x324324407b89f2 0x195c00184f900f6 0xe26280530676 0x602029c2631071)) (q (w 0xa01ac277006a 0x1cba001c6290962 0x263a03dc613038a 0x248204dc26d091e) (w 0x86c14883530976 0x27e2aa8a550e2a 0x1a2c34a88b70d1d 0x400880e6814b))) (q (q (w 0x8ec11a815b0456 0x99c11a4001815e 0x6c32940bb8452 0x39e0b086cc8037) (w 0x1b82079c1690d81 0x67c073802302d6 0xa540a2878a8247 0x15d44db82fe828b)) (q (w 0x29606480a48297 0x58634e801f0d15 0x192a0b1c0d312bd 0x1a420b5c6490106) (w 0x194a00fc6a3003e 0x8c3794193803a 0x118c200419d8da6 0x22141e183c70832)))) (q (q (q (w 0x2dc0be808704b2 0x6a603c8376833f 0x6be0d3829b14fd 0x8ac0ff809900e1) (w 0x1c6018822f10fa 0x193a0d8c1631189 0x67e0d884b7033e 0x6ce186825f0c91)) (q (w 0x1aea0cfc64d033e 0x8840d741b59672 0x1a7c0a8804b00aa 0x1cbc12c810901b2) (w 0x4d405d895f0512 0x20c34641af815e 0x11c43e41bb8d3e 0x424018841d045e))) (q (q (w 0x706057813512be 0x8c0d881af0376 0x67c0da865b0cb2 0x1c620cfc6570006) (w 0x4220a4c14904c6 0x4fc05b86fb00e2 0x67c0a4867d0c9e 0x228c12c40718006)) (q (w 0x2dc384817d010e 0xfa09fc19301e6 0x741f486910fee 0x33a01fc30d0046) (w 0x97c39486910b02 0x3cc05b88b703fa 0x144c25b813f007e 0xfe326830d0046))))) (q (q (q (q (w 0x1e60cd80790d49 0x4ac08280d900a9 0xf1c296839b0176 0x1e40ac848d0786) (w 0x14e405b87090f52 0x192a03cc19301e6 0x1e400f82150442 0x1934186803f0cb2)) (q (w 0x28dc069872a807f 0x3cc4db82ff0096 0x1b7c1f6801d0aea 0x23ca01fc64d007e) (w 0x1e2c12381730876 0x49401f4079852a 0x644001865700e2 0x193201fc1750ca2))) (q (q (w 0x2bc03d40718006 0x192201fc03f027f 0xfa4083804b068a 0x195a025c8c501a6) (w 0x1f401f80710366 0x4d436d403f8cb6 0x1a9c0cc81a90212 0x1cbc0aa808d093a)) (q (w 0x5261e78197015e 0x23611384a30119 0x55646281630325 0x128c05d870d12bd) (w 0x1cbc02689ef044e 0x26fc0b9849c809b 0x55448c804c82b3 0x3cc0ac87a8809b)))) (q (q (q (w 0xfc0a48155009a 0x64401f808d00e2 0x6ea026c13f079e 0x8c1e781c10982) (w 0x2dc0ed8b42811b 0x236001808c827f 0x120c29c835b106d 0x103c06789b7005a)) (q (w 0x4fc1f685810aea 0xb605b86890d22 0x3cc016801b0c95 0xfc0928155011a) (w 0x6e026865700e2 0xb634980830d49 0x196c03e801b0cb5 0x1f2c04e89f08037))) (q (q (w 0x9643c0403f81ba 0x2ec03d80d901aa 0x5e4057895f026a 0x6a026c191044e) (w 0x134011816b0956 0x16cc32880030036 0x1f94357404d824a 0x3c27040718d62)) (q (w 0x1a741bc86b280fb 0x245a04ec193011b 0x54c0958087008e 0x16e438482270792) (w 0x1ec0bc80b70176 0x27407980b7044e 0xaa457e87b880f7 0x14e40164087816e)))))) (q (q (q (q (q (w 0xb02016c4a90956 0x162c2e980a70132 0x2dc04385a50b56 0x157403d802c810f) (w 0xbc29d8168805b 0xb403dc18d01ce 0xb4091804e805b 0x134092807b079e)) (q (w 0x21a00dc01b0006 0x414084822f0062 0x6c32d402d816e 0x21dc01987ca8037) (w 0x37c1b58055002e 0x12c32840338c26 0x1362c6801a8097 0x1c52027c00f0d95))) (q (q (w 0x164419f80df0826 0x4ec04a80b3142a 0x70c1db86fd069a 0xc1453084050886) (w 0x137c4de40558a8a 0xce1cd803280f7 0xc32b804b0c99 0x151412c80328097)) (q (w 0x8ac52e4033806a 0xb4117836710fa 0xc4019804b0c9e 0x6c2a281050212) (w 0x195a016c0030322 0x7741b2850f014a 0x1cdc396809506b2 0x1c5428a84cd082e)))) (q (q (q (w 0x157413c810314aa 0x13400d85130322 0x16b400040318006 0x135430186090b3e) (w 0x1ac40b086b68003 0x7c1d1847a8067 0x7b4396843b0066 0xd4c207841708d6)) (q (w 0x40c52a871500d6 0x196432b819104f2 0xb409780310ca2 0x7e001804d0036) (w 0x193432980cb0ca1 0x7c05b804d0006 0x10a42548000803f 0x9e4331871514aa))) (q (q (w 0x2bc0c884ab006a 0x1b8a000c01b003e 0x7e0bb82f103f2 0x7c36281f909d5) (w 0x56c008810701a6 0x13c42ee828d0b52 0x2a2426481510a8a 0x295444a85350852)) (q (w 0x9e44bd86830e2a 0xdac41d811b079e 0x194c51f802f006a 0x1b8417386908023) (w 0x1a2a00fc6db0d46 0x1adc34e86bd05ce 0x1b8c17386e8805b 0x132426582f102ee))))) (q (q (q (q (w 0x9e4341818102a2 0xbc027802d0c96 0x4641d8011003e 0x7e32580210c91) (w 0x4441d802d8ca6 0x13400d8003015e 0x8dc08f40118002 0xbdc50b80970532)) (q (w 0x15141138a2b01ba 0xc4255802c8063 0xdb422683d2805b 0x14d420b842910b2) (w 0x1b84348897b09ce 0xb408184ab003e 0x6c00180010022 0xc345894001809a))) (q (q (w 0x609280008023 0x247a016c01d0ca1 0xc629f84d90732 0x1932019c00f0cb9) (w 0x7ca016c003005a 0x8ec10d81570982 0x2dc3ce8423006a 0x7a025c64f04e2)) (q (w 0xb402584c10006 0x127200fc01b0002 0xe6c3d480170332 0x2dc01a801f154a) (w 0x401685450c9e 0x14fc46840178036 0x106c01a80e4803f 0x130425e864f016e)))) (q (q (q (w 0xc000801f0ca6 0x4f200bc0170036 0x84352402d84e2 0x12f4092853f0d26) (w 0xa6418040218982 0x28ac01f8941012e 0xd401640218042 0x841b0402d950a)) (q (w 0xc00d8001002e 0x101402a806a8007 0x2bc01f802d0ca6 0x6c00b80030982) (w 0x5e0c880038002 0x1952010c1570d05 0xbc02780210a7e 0x6c0008003002e))) (q (q (w 0x6314801b0032 0x17c4ce884b0bed 0xebc03b400387e6 0x1db408582c2802f) (w 0x279c06382530da6 0x219a00cc18700e6 0x6200dc0010282 0x66000801b07ee)) (q (w 0x1b6c368801d07f5 0xac4ce40198032 0x94c32986d30eda 0x1cc4f382c90e46) (w 0x40c3801b063e 0x1ca416d81368037 0xf418f8073133a 0x1b141fd86eb07f2))))))))) (q (q (q (q (q (q (q (w 0x400c801b0db6 0x262c18c40218482 0x1b4c093876d01da 0x97c0a0837d0ca6) (w 0x195c016c0010192 0x137410840218042 0x5bc2be83a300a2 0x1b6c1fd86eb01e2)) (q (w 0x6c007815d0dda 0x3ea00cc0010032 0x660108019005a 0x217c0b689e70d9d) (w 0x6e25b85130002 0x1cc00789a70359 0x5041be86b10a7e 0x40c380c904be))) (q (q (w 0x1444db87aa8043 0x126407880730e36 0x6c01086db0da2 0x6428984bf0e46) (w 0xb2c32940198002 0x6e00080730ca2 0x15d400e845311fd 0x6c36986dd061a)) (q (w 0x418f80730e46 0x194200dc65710ba 0x2010c0010156 0xabc090402d8112) (w 0xd6110858313a6 0xbe401a83e10c95 0xb432e80010046 0x63a016ca430046)))) (q (q (q (w 0x84016853f0262 0x8600c86510036 0x1aac34c89730d91 0xbe429f80350a72) (w 0x11da016c0010046 0x5cc16a84a109da 0xa5404d878b006e 0x1a5c37880270d52)) (q (w 0x8c000802d033a 0xb429c86de805b 0x6c00c86510042 0x1cc0a5401b8cae) (w 0x442f8b330d9e 0x2882010c4b70a26 0x144c29f86af12e6 0xb625f80010156))) (q (q (w 0xb404688150649 0x2ac50d853f0d5e 0x6401086510046 0x400d84bf0a26) (w 0x5c40e640198cae 0x8842c183150242 0x8603982ca8037 0x407e80b912dd)) (q (w 0xb614a8037044e 0x1924000876d024d 0x93a001c0030012 0x2c04f4009830e) (w 0xa3400486930d16 0x194c138800303c6 0x193c32c853b0cb6 0xe00c8653005e))))) (q (q (q (q (w 0x2442a582791045 0xc443b686ab00ce 0xfd429d8187024e 0x1a22004c0010ca6) (w 0x157432980090036 0xc4435440098002 0x432980090d2e 0x49c07481948013)) (q (w 0x13ac0b381870017 0xf3c00180090d8e 0x640008653005e 0x14ec1f0865a8007) (w 0x401e864a8013 0xc329800910ba 0x194c017864f0cb2 0xc4432540038032))) (q (q (w 0x47432d40098002 0x193c001853b0caa 0xe00c8653005e 0x6e00080f70cb9) (w 0x24c185827f068d 0x13c1fa80731086 0x2b2201ac001005e 0xd432e84f90732)) (q (w 0xc027853b079e 0x196400c8653005e 0xd605189808007 0x4ca001cac50005) (w 0x21545048aa9028e 0x194c017804f0002 0x28bc0fb81ac807f 0x32412f880306fa)))) (q (q (q (w 0x462012c025030e 0x12e00081150186 0xbc327853f0005 0xc2001c0190ca6) (w 0xc61fa80930be2 0x45a001c0030cad 0x212432480f10546 0x432883eb0d0a)) (q (w 0x192400d8024809b 0x192200dc04d079e 0x1254001801b0342 0x804308401b809a) (w 0x61c06381ad025e 0x403983f70c92 0xd0c001401b8036 0x14ec026c65b004b))) (q (q (w 0x13e0c8801b092a 0x6c24a810d0005 0x64200dc64b009e 0x13e33e8495004a) (w 0x6c32482e70cb9 0xd0c32d401b809e 0xc3b8801a809f 0x1a7200dc67d092a)) (q (w 0x15639d869f0486 0xebc1de87950349 0x1b2c06b86ad0d7a 0x904007846100aa) (w 0x125400186510a9e 0x61436740558036 0x14c0a285390736 0xb7c01b818f047a)))))) (q (q (q (q (q (w 0xb1427082950136 0x3c02a865b00e2 0x6c24a800308c2 0x1b2c09686ac806f) (w 0xe202ac227001e 0x1a841d78057041e 0x1542a283e10d3e 0x1ab41de88548073)) (q (w 0x251a02ac00f0d96 0x1f5c0238abb017e 0x33435083af0f86 0x15141f0814d0d3e) (w 0x153c01c851300aa 0x7a42b2403988c2 0x14c0d381450402 0x9ec122806f02a2))) (q (q (w 0x1ddc16f81730d7e 0xb1427082950136 0xc7c03980390cb6 0xc00080fd006e) (w 0x89c00d800f092a 0x192a01cc061006f 0xdc045830d00f2 0xde01c84950006)) (q (w 0x1942019c01b0065 0x6c03f8495004a 0x88448588b68073 0xac048837f0306) (w 0xd54481828511fe 0xfc40558073061a 0x401b80390116 0x6c00784950006)))) (q (q (q (w 0x1a241ca868c8057 0x110c00d802b062e 0xcc32d84950006 0xce00d81d90ca2) (w 0x3240ca84fb145d 0xde0c38a1b04be 0x1cc01cc1950225 0x3c34d8187006e)) (q (w 0x4019802b0036 0xe3424383a4806f 0x1a34430868b08f2 0xdc221802b062e) (w 0x6c32d84950006 0x28fc00586c6808f 0xac00d868d030e 0x11a005c0010066))) (q (q (w 0xe2002c00b000a 0x1cc00d800f030e 0x2bac37f400b8002 0xe63e184430fae) (w 0x1400580478d1a 0xac00d84950006 0x1632880370066 0x1404589e70c91)) (q (w 0x424a80030056 0x141a181f4800b 0x29cc001400b8a76 0x2e328800b0037) (w 0x45403d889b02f5 0x2a4000812f0f62 0xff2015c2710c26 0xac15e81d3037e))))) (q (q (q (q (w 0x184c3bf80150152 0x41fb8227006a 0x14ec026864b04e2 0x5629d865b0016) (w 0x14fc329803d007d 0x5415880010016 0x2e328853b009e 0x406380e90095)) (q (w 0xae0028656802b 0x1922019c00500c9 0xc40b640358016 0x1400986530cc2) (w 0x4019853f0a76 0x32009c67d0c96 0xd041b8805b008a 0xfec24c8a790442))) (q (q (w 0x40098005006a 0x11b418e8a7a8063 0xbcc513840f086e 0x141a08371001a) (w 0x4bc188865300e6 0xce00083f7002a 0xcc50381390c4d 0xfdc00a81430a76)) (q (w 0xc432483110ca6 0x196c00080130016 0xd0c49f400b8a76 0x14ec32d801b000a) (w 0x2c094864a8027 0xd0c324401b8c92 0xf425786588063 0x2c00d80310ca6)))) (q (q (q (w 0x196c00080130a7e 0x29cc01540138a76 0x5409781b88037 0x194a015c00107ee) (w 0x6c005802b0012 0x105c17240098026 0x814105829109a2 0xaf415c8a550e2a)) (q (w 0x2430c86550a8a 0xc329806d04f2 0x14fc00a812f0056 0x4c005801b07ee) (w 0x194429d865b0002 0xc003865c8007 0x9434a4009800a 0x5c346400b800a))) (q (q (w 0xc221800b0686 0xd8432940098012 0x1fc00180090017 0x9e411c40098006) (w 0x8841bf8151017a 0x1bcc06b83bd0d5a 0x12ac32980730cc2 0xd2c3778a790fca)) (q (w 0xc00386cb00fa 0x1b12009c001000a 0x5c34f40158072 0x2b7c32740178886) (w 0x1400a801704e2 0x151400482410006 0x1fc001800b0026 0x1dc400940158006))))))) (q (q (q (q (q (q (w 0x20a005c0030016 0x196c0ae84ab0962 0x1c00480150016 0xe32880050006) (w 0xb4325400780c2 0x192400183cf000e 0x148c0f881ac800f 0x124426b82210afe)) (q (w 0x14039865b0f7a 0x22c00080030046 0x1843b880070006 0x9c32940098006) (w 0x2e00180010cb6 0x36a009c3ef0ca5 0x1c7400186630146 0x400580130002))) (q (q (w 0x192400380090006 0x260458002800f 0x1c07880051255 0x212005c0030002) (w 0xe9c04780450102 0x10c0a787bd0446 0x94c52280050202 0xc00080f100e6)) (q (w 0x242488013800e 0x4c36e4015800a 0x6425884ab0d66 0x4e00183cf002a) (w 0x3429084731431 0xbb4014835d02da 0xd5419b817f0ec6 0x26dc5228253022e)))) (q (q (q (w 0x14039805106e6 0x4078871b0046 0x4c0448003000e 0xc00080070482) (w 0x62400483628027 0x1400083ef07e2 0x260098003079e 0x2a6412882c70cc9)) (q (w 0x1cc522822106fe 0x1cc005401381e2 0xc0008147148a 0x202005c009000e) (w 0x4c0b68a99042e 0x8c00283f100e6 0xc000800701e2 0x22c1b140078012))) (q (q (w 0xf3c00280070312 0xfbc00540058006 0xe0008003000a 0x1619982f50ca9) (w 0xa003c069071d 0x3bc1f14009892e 0x12005c30d07e2 0xc34005800d000e)) (q (w 0x41f8800913c2 0x13143268003097a 0x1632880018006 0xa003c00100fd) (w 0x1e0038009803e 0x87c2dc844b0c9d 0x89c070888f1166 0x11c04b89410886))))) (q (q (q (q (w 0x1c00280090006 0x1e004800f0cba 0x400384070ca5 0x2432740078012) (w 0x2fc0f7842c8027 0x106c3eb811100f6 0x130426280050026 0x240078003097a)) (q (w 0xd84002401381f2 0x1600480130ca6 0x1ba401780390ca5 0x90400286c30d9e) (w 0x12f4004800f000e 0x27dc000c0030002 0x1600086788007 0x2d2003c2750aa9))) (q (q (w 0xc32740098002 0x56000823e8027 0x31200bc0010181 0x455540198002) (w 0x7e00082808037 0x102a011c0010811 0x403140258002 0xa60008040804f)) (q (w 0x592015c00107bd 0x402c402d8002 0xce000815e8063 0x203a000c00106ad) (w 0x1e2405884c9019e 0xd61d18583084e 0x5201bc08d0d75 0x142c06881ab1176)))) (q (q (q (w 0x1cc005830d0076 0x21743de84bd07e2 0x1431486590caa 0x192400983bb052a) (w 0x643a680d08017 0xfc40398117002e 0x24442354019800a 0x14562403994ce)) (q (w 0x192c00981b70016 0x1cc01281168017 0x9607a80f107e2 0x5412e80330379) (w 0x400680170046 0x196c28e810e8003 0x940008261003e 0x3d4314818b00ba))) (q (q (w 0x600283bb0aba 0x94a00ac0050ca9 0x1741f88321066a 0x2b4071843b0e3e) (w 0x9944534017800a 0xeec20d8209021e 0x38c222802b000a 0x433f8887002e)) (q (w 0x1efa000c0310aba 0x12ec2f140178062 0x14643e681a309ca 0x111401586550836) (w 0x140188887002e 0x194c00580130002 0x32000c6510c96 0xa4166400b805a)))))) (q (q (q (q (w 0x1922006c0130002 0x139432d4017804e 0x147400b80050caa 0x141c540178776) (w 0x4c006801b002e 0x2342000c6530002 0x284000400d800a 0x5c0ba8000802f)) (q (w 0x22b41f140018ca6 0x5e1f6830d01fe 0xc3c02480eb0015 0xe8c16980730032) (w 0x1d2005c3ef003a 0x1c14a800108c2 0x1e14a801b0cb6 0x52005c0210015))) (q (q (w 0x4120800b10b6 0x193414680388017 0x2b4327802504a2 0x2c00084610c92) (w 0x19440158003002a 0x2c3ff86c68017 0x18a4006802b0006 0x1ef2004c6290012)) (q (w 0x1c0008649002e 0x1e002885d000a 0x1400080cb10b9 0x24bc11080108017) (w 0xfb41d1801b0c96 0x142308af3006e 0x26941868034801b 0x192c2c18221129e)))) (q (q (w 0x42ae83ed0746 0x3432680050776 0x12ec25e800b0776 0x1c00480150002) (w 0x4a003c6590ca2 0x2b140038001005e 0x3a000c65d000a 0x10006)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h60 h64 h79 h92 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2705605 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1182,(R u37 Z2281 37),Z3800⟩,⟨Z286,Z1533,Z2486,Z4043⟩,⟨Z567,Z1774,Z2841,Z567⟩,⟨Z968,Z2011,Z3306,Z968⟩⟩,⟨⟨(R u65 Z65 65),Z1226,(R u14 Z2345 14),Z3909⟩,⟨(R (R Z455 u89 89) u105 105),Z1580,(R (R (R Z2642 u113 113) u116 116) u123 123),Z4069⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R u52 Z1821 52),(R Z2906 u116 116),(R (R (R Z666 u69 69) u78 78) u79 79)⟩,⟨(R (R Z1010 u28 28) u148 148),Z2051,Z3424,(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),Z1341,Z2387,Z3938⟩,⟨Z488,Z1635,(R u60 (R u52 Z2665 52) 60),Z4115⟩,⟨Z797,(R u101 Z1889 101),(R u122 (R u121 Z2981 121) 122),Z797⟩,⟨(R u21 Z1078 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3606,(R u21 Z1078 21)⟩⟩,⟨⟨Z178,Z1500,Z2435,Z4018⟩,⟨Z532,Z1727,Z2795,Z4140⟩,⟨Z921,(R u101 Z1939 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z921⟩,⟨(R u21 Z1131 21),(R (R Z2219 u105 105) u123 123),Z3670,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1193,(R u101 Z2311 101),Z3817⟩,⟨(R Z374 u136 136),Z1544,Z2551,Z4050⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1796,Z2852,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z972,Z2025,(R Z3316 u124 124),Z972⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1242 57),(R u14 Z2349 14),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u14 Z465 14),Z1588,(R u60 (R u52 Z2649 52) 60),Z4075⟩,⟨(R u14 Z684 14),Z1851,(R Z2911 u116 116),(R u14 Z684 14)⟩,⟨(R (R Z1037 u92 92) u116 116),Z2057,Z3491,(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2399,(R (R Z3965 u15 15) u79 79)⟩,⟨Z501,Z1646,Z2753,Z4122⟩,⟨Z823,(R u37 Z1906 37),(R u57 Z3112 57),Z823⟩,⟨(R u21 Z1085 21),(R u122 Z2160 122),Z3611,(R u21 Z1085 21)⟩⟩,⟨⟨Z182,Z1507,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4024⟩,⟨Z541,(R Z1735 u33 33),(R Z2803 u117 117),Z4147⟩,⟨Z925,(R u37 Z1960 37),(R (R Z3259 u123 123) u125 125),Z925⟩,⟨(R u21 Z1142 21),Z2251,Z3701,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1215,Z2330,Z3854⟩,⟨Z405,Z1557,(R (R Z2566 u58 58) u178 178),Z4056⟩,⟨(R Z612 u92 92),Z1801,(R Z2858 u117 117),(R Z612 u92 92)⟩,⟨(R Z985 u81 81),Z2031,Z3321,(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),Z1305,Z2367,Z3925⟩,⟨(R u14 Z472 14),Z1606,(R u60 (R u52 Z2655 52) 60),Z4104⟩,⟨(R u14 Z788 14),(R Z1867 u116 116),(R u57 Z2926 57),(R u14 Z788 14)⟩,⟨(R u21 Z1044 21),(R u57 Z2070 57),Z3500,(R u21 Z1044 21)⟩⟩,⟨⟨Z158,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2409,(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z511 u78 78),(R Z1654 u92 92),Z2770,Z4126⟩,⟨Z883,(R u37 Z1911 37),Z3178,Z883⟩,⟨(R u85 Z1107 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3635,(R u85 Z1107 85)⟩⟩,⟨⟨Z186,Z1513,Z2468,Z4030⟩,⟨Z548,Z1752,Z2815,Z4163⟩,⟨(R Z934 u81 81),(R u37 Z1972 37),Z3292,(R Z934 u81 81)⟩,⟨(R u85 Z1156 85),Z2258,Z3756,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1221,Z2340,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u1 Z421 1),Z1566,(R u52 Z2604 52),Z4063⟩,⟨(R Z616 u92 92),(R Z1813 u97 97),Z2863,(R Z616 u92 92)⟩,⟨Z992,Z2045,Z3327,Z992⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1313 u58 58) u154 154),(R Z2380 u78 78),Z3931⟩,⟨(R u14 Z476 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u52 Z2659 52),Z4110⟩,⟨(R u14 Z792 14),(R u37 Z1873 37),(R u122 (R u121 Z2977 121) 122),(R u14 Z792 14)⟩,⟨(R u85 Z1062 85),(R Z2086 u33 33),Z3521,(R u85 Z1062 85)⟩⟩,⟨⟨Z172,(R u85 Z1475 85),Z2416,(R (R Z3977 u15 15) u79 79)⟩,⟨Z520,(R Z1658 u92 92),Z2791,Z4133⟩,⟨Z903,(R u101 Z1934 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z903⟩,⟨(R u85 Z1112 85),Z2203,Z3651,(R u85 Z1112 85)⟩⟩,⟨⟨Z190,(R u14 Z1519 14),Z2482,Z4035⟩,⟨(R Z560 u79 79),(R Z1763 u97 97),Z2837,(R Z560 u79 79)⟩,⟨Z954,(R u101 Z1988 101),Z3299,Z954⟩,⟨(R u85 Z1166 85),Z2267,Z3773,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1187,(R u37 Z2287 37),Z3810⟩,⟨(R (R Z297 u69 69) u78 78),Z1537,Z2487,Z4046⟩,⟨(R (R Z587 u44 44) u140 140),Z1782,Z2849,(R (R Z587 u44 44) u140 140)⟩,⟨Z969,Z2016,Z3310,Z969⟩⟩,⟨⟨(R u65 Z66 65),Z1227,Z2346,Z3911⟩,⟨Z459,Z1583,(R (R Z2643 u113 113) u116 116),Z4070⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1822,(R Z2907 u116 116),(R (R (R Z668 u69 69) u78 78) u79 79)⟩,⟨Z1016,Z2054,Z3427,Z1016⟩⟩,⟨⟨(R u65 Z126 65),Z1353,Z2388,Z3939⟩,⟨Z489,Z1636,(R u52 Z2666 52),Z4116⟩,⟨Z820,(R u101 Z1891 101),(R u122 (R u121 Z2982 121) 122),Z820⟩,⟨(R u21 Z1080 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3608,(R u21 Z1080 21)⟩⟩,⟨⟨Z179,Z1501,Z2439,Z4019⟩,⟨(R Z533 u15 15),Z1729,Z2796,Z4141⟩,⟨Z922,Z1957,(R (R (R Z3234 u59 59) u64 64) u191 191),Z922⟩,⟨(R u21 Z1133 21),(R (R Z2220 u105 105) u123 123),Z3690,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1196,(R u101 Z2317 101),Z3820⟩,⟨Z400,(R Z1551 u78 78),(R u52 Z2553 52),Z4053⟩,⟨Z592,Z1797,(R Z2853 u117 117),Z592⟩,⟨Z980,Z2026,Z3317,Z980⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),Z2356,Z3922⟩,⟨(R u14 Z466 14),Z1592,(R u60 (R u52 Z2652 52) 60),Z4077⟩,⟨(R u14 Z687 14),Z1859,(R u57 Z2923 57),(R u14 Z687 14)⟩,⟨(R (R Z1039 u92 92) u116 116),Z2059,Z3495,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨Z141,Z1384,(R Z2404 u15 15),(R (R Z3966 u15 15) u79 79)⟩,⟨(R Z507 u78 78),Z1647,Z2764,Z4123⟩,⟨(R (R Z824 u78 78) u79 79),(R u37 Z1907 37),(R u57 Z3117 57),(R (R Z824 u78 78) u79 79)⟩,⟨(R u85 Z1103 85),(R u122 Z2163 122),Z3613,(R u85 Z1103 85)⟩⟩,⟨⟨Z183,(R u14 Z1510 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4025⟩,⟨Z542,Z1749,(R Z2804 u117 117),Z4150⟩,⟨Z926,(R u37 Z1961 37),(R (R Z3260 u123 123) u125 125),Z926⟩,⟨(R u21 Z1143 21),Z2253,Z3703,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1216,Z2332,Z3866⟩,⟨Z406,Z1558,(R (R Z2590 u113 113) u116 116),Z4057⟩,⟨Z613,Z1808,Z2859,Z613⟩,⟨(R Z988 u81 81),Z2034,Z3322,(R Z988 u81 81)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2369,Z3928⟩,⟨Z473,Z1609,(R u60 (R u52 Z2656 52) 60),Z4105⟩,⟨(R u14 Z789 14),(R Z1868 u116 116),(R u57 Z2927 57),(R u14 Z789 14)⟩,⟨(R u21 Z1046 21),(R u57 Z2074 57),Z3505,(R u21 Z1046 21)⟩⟩,⟨⟨Z159,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2411,(R (R Z3972 u15 15) u79 79)⟩,⟨Z512,(R Z1655 u92 92),Z2771,Z4129⟩,⟨Z894,(R u37 Z1913 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z894⟩,⟨(R u85 Z1108 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3639,(R u85 Z1108 85)⟩⟩,⟨⟨Z187,Z1515,Z2471,Z4032⟩,⟨Z554,Z1753,Z2823,Z4164⟩,⟨Z936,(R u101 Z1985 101),Z3293,Z936⟩,⟨(R u85 Z1157 85),Z2260,Z3765,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1222,Z2341,Z3900⟩,⟨(R u65 Z434 65),Z1571,Z2610,Z4064⟩,⟨(R Z617 u92 92),(R Z1814 u97 97),Z2888,(R Z617 u92 92)⟩,⟨(R u52 Z993 52),Z2048,Z3328,(R u52 Z993 52)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2382,Z3932⟩,⟨(R u14 Z477 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 (R u52 Z2661 52) 60),Z4112⟩,⟨(R u14 Z793 14),(R u37 Z1875 37),(R u122 (R u121 Z2978 121) 122),(R u14 Z793 14)⟩,⟨(R u85 Z1066 85),Z2117,Z3522,(R u85 Z1066 85)⟩⟩,⟨⟨Z175,(R u85 Z1481 85),Z2420,(R (R Z3979 u15 15) u79 79)⟩,⟨Z521,Z1712,Z2792,Z4134⟩,⟨(R Z906 u17 17),(R u101 Z1936 101),(R Z3208 u125 125),(R Z906 u17 17)⟩,⟨Z1128,Z2214,Z3663,Z1128⟩⟩,⟨⟨Z192,(R u14 Z1520 14),Z2483,Z4038⟩,⟨(R Z564 u79 79),Z1765,Z2838,(R Z564 u79 79)⟩,⟨Z956,(R u101 Z1995 101),Z3300,Z956⟩,⟨(R u85 Z1167 85),(R Z2272 u124 124),Z3774,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1190,(R Z2299 u173 173),Z3813⟩,⟨(R (R Z298 u69 69) u78 78),Z1539,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4048⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1785,Z2850,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z970,Z2019,(R Z3311 u124 124),Z970⟩⟩,⟨⟨(R u65 Z67 65),Z1228,(R u14 Z2347 14),Z3914⟩,⟨Z462,Z1584,(R (R (R Z2644 u113 113) u116 116) u123 123),Z4071⟩,⟨(R u14 Z674 14),Z1845,Z2909,(R u14 Z674 14)⟩,⟨Z1027,Z2055,Z3488,Z1027⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2390,(R (R Z3963 u15 15) u79 79)⟩,⟨Z499,Z1640,(R u60 (R u52 Z2667 52) 60),Z4117⟩,⟨Z821,(R u101 Z1895 101),(R u57 Z3106 57),Z821⟩,⟨(R u21 Z1081 21),(R (R Z2142 u58 58) u170 170),Z3609,(R u21 Z1081 21)⟩⟩,⟨⟨Z180,Z1504,Z2450,Z4022⟩,⟨(R Z534 u15 15),Z1730,Z2799,Z4144⟩,⟨Z923,Z1958,(R (R (R Z3236 u59 59) u64 64) u191 191),Z923⟩,⟨(R u21 Z1140 21),(R (R Z2222 u105 105) u123 123),Z3694,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1199,(R (R Z2325 u105 105) u125 125),Z3823⟩,⟨Z401,Z1553,(R u52 Z2557 52),Z4054⟩,⟨Z598,Z1799,(R Z2855 u117 117),Z598⟩,⟨Z982,Z2028,Z3318,Z982⟩⟩,⟨⟨Z87,(R u57 Z1251 57),Z2358,Z3923⟩,⟨Z469,Z1597,(R u52 Z2653 52),Z4078⟩,⟨(R u14 Z688 14),(R Z1865 u116 116),(R u57 Z2924 57),(R u14 Z688 14)⟩,⟨(R (R Z1040 u92 92) u116 116),Z2060,Z3496,(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨Z149,(R (R Z1388 u89 89) u92 92),(R Z2406 u15 15),(R (R Z3969 u15 15) u79 79)⟩,⟨(R Z508 u78 78),Z1648,Z2767,Z4124⟩,⟨(R (R Z825 u78 78) u79 79),(R u37 Z1908 37),(R u57 Z3118 57),(R (R Z825 u78 78) u79 79)⟩,⟨(R u85 Z1104 85),(R Z2165 u105 105),Z3632,(R u85 Z1104 85)⟩⟩,⟨⟨Z184,Z1511,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4026⟩,⟨Z546,Z1750,Z2806,Z4152⟩,⟨(R Z930 u81 81),(R u37 Z1969 37),(R Z3261 u125 125),(R Z930 u81 81)⟩,⟨(R u21 Z1144 21),Z2254,Z3752,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1217,Z2335,Z3868⟩,⟨(R u1 Z408 1),Z1560,Z2594,Z4058⟩,⟨(R Z614 u92 92),Z1809,(R u52 Z2860 52),(R Z614 u92 92)⟩,⟨Z989,Z2042,Z3323,Z989⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2377 u78 78),Z3929⟩,⟨Z474,Z1620,(R u52 Z2657 52),Z4106⟩,⟨(R u14 Z790 14),(R Z1869 u116 116),(R u57 Z2928 57),(R u14 Z790 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2076 57),Z3517,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z161,(R (R Z1393 u89 89) u123 123),Z2413,(R (R Z3973 u15 15) u79 79)⟩,⟨Z515,Z1656,(R Z2776 u53 53),Z4131⟩,⟨Z897,(R u101 Z1932 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z897⟩,⟨(R u85 Z1109 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3645,(R u85 Z1109 85)⟩⟩,⟨⟨Z188,(R u14 Z1516 14),Z2474,Z4033⟩,⟨Z558,Z1754,Z2824,Z4167⟩,⟨Z941,(R u101 Z1986 101),Z3294,Z941⟩,⟨(R u85 Z1158 85),Z2262,Z3767,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1223,(R u14 Z2342 14),Z3906⟩,⟨(R u65 Z437 65),(R Z1574 u15 15),Z2639,Z4067⟩,⟨Z663,(R Z1817 u97 97),Z2889,Z663⟩,⟨(R u52 Z996 52),Z2049,Z3359,(R u52 Z996 52)⟩⟩,⟨⟨(R u65 Z116 65),Z1331,Z2383,Z3933⟩,⟨(R u14 Z478 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 (R u52 Z2662 52) 60),Z4113⟩,⟨Z794,(R u37 Z1879 37),(R u122 (R u121 Z2979 121) 122),Z794⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2135,Z3524,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z176,(R u85 Z1487 85),Z2425,(R (R Z3980 u15 15) u79 79)⟩,⟨Z522,Z1723,Z2793,Z4137⟩,⟨(R Z908 u17 17),(R u101 Z1937 101),Z3211,(R Z908 u17 17)⟩,⟨Z1129,(R (R Z2217 u105 105) u123 123),Z3665,Z1129⟩⟩,⟨⟨Z193,Z1527,Z2484,Z4041⟩,⟨Z565,Z1770,Z2839,Z565⟩,⟨(R Z959 u17 17),(R u101 Z1996 101),Z3304,(R Z959 u17 17)⟩,⟨(R u85 Z1168 85),Z2276,Z3794,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1191,(R u101 Z2304 101),Z3816⟩,⟨(R (R Z352 u69 69) u79 79),Z1541,Z2541,Z4049⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1788 u33 33),Z2851,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z971,Z2022,(R Z3312 u124 124),Z971⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1239 57),(R u14 Z2348 14),Z3917⟩,⟨Z463,Z1586,(R u52 Z2648 52),Z4072⟩,⟨(R u14 Z683 14),Z1848,(R Z2910 u116 116),(R u14 Z683 14)⟩,⟨(R Z1036 u92 92),Z2056,Z3489,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2394,(R (R Z3964 u15 15) u79 79)⟩,⟨Z500,Z1642,(R u52 Z2670 52),Z4120⟩,⟨Z822,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3111 57),Z822⟩,⟨(R u21 Z1083 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3610,(R u21 Z1083 21)⟩⟩,⟨⟨Z181,(R u14 Z1506 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4023⟩,⟨(R Z538 u15 15),Z1732,(R Z2802 u117 117),Z4146⟩,⟨Z924,(R u37 Z1959 37),(R (R Z3258 u123 123) u125 125),Z924⟩,⟨(R u21 Z1141 21),Z2250,Z3697,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1213,Z2329,Z3825⟩,⟨Z402,Z1554,Z2560,Z4055⟩,⟨Z609,Z1800,(R Z2856 u117 117),Z609⟩,⟨(R Z983 u81 81),Z2029,Z3319,(R Z983 u81 81)⟩⟩,⟨⟨Z88,Z1288,Z2366,Z3924⟩,⟨(R u14 Z471 14),(R Z1605 u79 79),(R u52 Z2654 52),Z4103⟩,⟨Z777,Z1866,(R u57 Z2925 57),Z777⟩,⟨(R (R Z1041 u92 92) u116 116),(R u57 Z2067 57),Z3498,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨Z150,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2408 u15 15),(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z510 u78 78),(R Z1653 u92 92),Z2768,Z4125⟩,⟨(R (R Z827 u78 78) u79 79),(R u37 Z1910 37),Z3158,(R (R Z827 u78 78) u79 79)⟩,⟨(R u85 Z1106 85),Z2170,Z3633,(R u85 Z1106 85)⟩⟩,⟨⟨Z185,(R u14 Z1512 14),Z2465,Z4027⟩,⟨Z547,Z1751,Z2814,Z4153⟩,⟨(R Z931 u81 81),(R u37 Z1970 37),(R (R Z3263 u123 123) u125 125),(R Z931 u81 81)⟩,⟨(R Z1154 u151 151),Z2256,Z3755,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1219,(R u14 Z2339 14),Z3895⟩,⟨(R u1 Z420 1),Z1562,(R u52 Z2600 52),Z4061⟩,⟨(R Z615 u92 92),Z1811,Z2862,(R Z615 u92 92)⟩,⟨Z990,Z2043,Z3325,Z990⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2379 u78 78),Z3930⟩,⟨Z475,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 (R u52 Z2658 52) 60),Z4107⟩,⟨(R u14 Z791 14),(R Z1870 u116 116),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u14 Z791 14)⟩,⟨(R u85 Z1060 85),(R u57 Z2080 57),Z3519,(R u85 Z1060 85)⟩⟩,⟨⟨Z164,(R u21 Z1449 21),Z2414,(R (R Z3974 u15 15) u79 79)⟩,⟨Z516,(R Z1657 u92 92),Z2790,Z4132⟩,⟨Z898,(R u101 Z1933 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z898⟩,⟨(R u85 Z1111 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3647,(R u85 Z1111 85)⟩⟩,⟨⟨Z189,Z1518,Z2476,Z4034⟩,⟨(R Z559 u79 79),(R Z1759 u97 97),(R Z2829 u53 53),(R Z559 u79 79)⟩,⟨Z944,(R u101 Z1987 101),Z3298,Z944⟩,⟨(R u85 Z1159 85),Z2264,Z3769,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1225,Z2343,Z3908⟩,⟨(R u65 Z443 65),(R Z1577 u15 15),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4068⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1818,Z2901,(R (R (R Z665 u69 69) u78 78) u79 79)⟩,⟨(R u52 Z1005 52),Z2050,Z3422,(R u52 Z1005 52)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1335 u89 89) u92 92),Z2385,Z3936⟩,⟨Z479,Z1634,(R u60 (R u52 Z2664 52) 60),Z4114⟩,⟨Z796,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u122 (R u121 Z2980 121) 122),Z796⟩,⟨(R u21 Z1077 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3525,(R u21 Z1077 21)⟩⟩,⟨⟨Z177,(R (R Z1496 u89 89) u125 125),(R Z2434 u79 79),Z4017⟩,⟨Z528,Z1726,Z2794,Z4139⟩,⟨Z920,(R u101 Z1938 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z920⟩,⟨(R u21 Z1130 21),(R Z2218 u105 105),Z3668,(R u21 Z1130 21)⟩⟩,⟨⟨Z285,Z1530,Z2485,Z4042⟩,⟨Z566,Z1773,Z2840,Z566⟩,⟨Z967,(R u101 Z1998 101),Z3305,Z967⟩,⟨(R u85 Z1170 85),(R u37 Z2278 37),Z3795,(R u85 Z1170 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
