import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2626589 : Store4 := (node (node (node (node (node (lf 286739) (lf 34638307680279) (lf 15101321431) (lf 3195179)) (node (lf 3691175955) (lf 17181425848) (lf 131407143297191) (lf 15436218470)) (node (lf 125906229502117) (lf 6376005711) (lf 8855513644349823500462) (lf 16107724912)) (node (lf 3288719399) (lf 51682885648406) (lf 68727732019293) (lf 3288719399))) (node (node (lf 11208351879) (lf 9076653868811560468630) (lf 53332555735073) (lf 3309887)) (node (lf 2147663892) (lf 5839118407) (lf 1941739) (lf 15033720928)) (node (lf 127005875364007) (lf 14966972559) (lf 1007699) (lf 15772450916)) (node (lf 8781505959783715618958) (lf 6376104027) (lf 69826438225983) (lf 8781505959783715618958))) (node (node (lf 113811198713999) (lf 1126004372998078618) (lf 1153045214430691536) (lf 3162451)) (node (lf 120956615032972) (lf 647245) (lf 139104396091621) (lf 14362673238)) (node (lf 1044936280432255140) (lf 132505178579089) (lf 2056403) (lf 1044936280432255140)) (node (lf 11879653521) (lf 15101305051) (lf 17249067233) (lf 11879653521))) (node (node (lf 10403094675) (lf 1564847) (lf 130307766132933) (lf 3211631)) (node (lf 417827) (lf 7315529805) (lf 69826572574767) (lf 138550545711156)) (node (lf 1925307) (lf 14430134419) (lf 16577781943) (lf 1925307)) (node (lf 6863008549520194945170) (lf 1826911) (lf 3178773) (lf 6863008549520194945170)))) (node (node (node (lf 1335429) (lf 34088551858198) (lf 140202699612375) (lf 3326251)) (node (lf 12282159251) (lf 1614019) (lf 8781695141208057757862) (lf 17046831230)) (node (lf 8412526037914533249156) (lf 5302181903) (lf 62129789829200) (lf 125358687682646)) (node (lf 3154436111) (lf 135804653084887) (lf 68727664902204) (lf 3154436111))) (node (node (lf 13356032135) (lf 12416622761) (lf 53332488618016) (lf 3227973)) (node (lf 1269907) (lf 1468229559387799623) (lf 1941613) (lf 15436374118)) (node (lf 8486285992611741450374) (lf 6510223439) (lf 679987) (lf 15772467302)) (node (lf 11879702697) (lf 6376087635) (lf 69826371108926) (lf 11879702697))) (node (node (lf 927837190414786694) (lf 1423205656064114732) (lf 15504023779) (lf 3178845)) (node (lf 12819062927) (lf 1695949) (lf 139104396091565) (lf 1925288)) (node (lf 385059) (lf 1080978823360118928) (lf 1728691) (lf 385059)) (node (lf 1466419) (lf 1810651) (lf 17248952545) (lf 1466419))) (node (node (lf 7748434236364146507923) (lf 140200551866551) (lf 9003074085041039229092) (lf 3342703)) (node (lf 1466531) (lf 14027432133) (lf 13503521126143398363182) (lf 123157516910646)) (node (lf 4094042157) (lf 14564237461) (lf 8389615707) (lf 4094042157)) (node (lf 32988906012708) (lf 69825498701911) (lf 3211553) (lf 32988906012708)))) (node (node (node (lf 1335443) (lf 100617327796375) (lf 14967038159) (lf 3309873)) (node (lf 14429642887) (lf 1613893) (lf 132506789404901) (lf 12080930868)) (node (lf 1324087980348203042) (lf 14027448519) (lf 132507057856721) (lf 138552827412566)) (node (lf 4058562945784431820814) (lf 8191327264458147414166) (lf 9445872513900345131228) (lf 4058562945784431820814))) (node (node (lf 13758505101) (lf 4094124083) (lf 141302345474265) (lf 3227975)) (node (lf 14698373275) (lf 127008023044231) (lf 68727060930637) (lf 16107462768)) (node (lf 101716705222821) (lf 7583965261) (lf 2007267) (lf 16108052592)) (node (lf 16174686383) (lf 16846151899) (lf 9445881521099197104318) (lf 16174686383))) (node (node (lf 114361021636750) (lf 1432179320012849198) (lf 55531981545509) (lf 3277151)) (node (lf 122056126677134) (lf 1695939) (lf 8855504637150434525356) (lf 100067638165556)) (node (lf 1433773) (lf 6107619411) (lf 16980549813) (lf 1433773)) (node (lf 3959873587) (lf 1843421) (lf 3195139) (lf 3959873587))) (node (node (lf 12147925139) (lf 17114325175) (lf 9003074085041038983332) (lf 1179683)) (node (lf 1315079681447600162) (lf 14832738501) (lf 132507192058063) (lf 131953610063926)) (node (lf 7315365933) (lf 1098999269854691476) (lf 17114833147) (lf 7315365933)) (node (lf 828761849185206420) (lf 12913153249393756520526) (lf 3227941) (lf 828761849185206420)))) (node (node (node (lf 13221601413) (lf 9076653869361651925158) (lf 1843297) (lf 3326269)) (node (lf 2214780949) (lf 13758931077) (lf 131957033582820) (lf 1597603)) (node (lf 127005338443943) (lf 14966972615) (lf 9445818464107209818288) (lf 15772418144)) (node (lf 11745419407) (lf 9076798001593970114710) (lf 1139548161054703836) (lf 11745419407))) (node (node (lf 9731956871) (lf 4501284810151336230938) (lf 1013431976714764496) (lf 3244363)) (node (lf 10335977612) (lf 581701) (lf 68726792429613) (lf 17046986878)) (node (lf 8560118009301034123428) (lf 123709085573265) (lf 2023651) (lf 139654083887216)) (node (lf 132503030833321) (lf 68725987057755) (lf 141304359002337) (lf 132503030833321))) (node (node (lf 3422740499) (lf 17114325179) (lf 55531914428452) (lf 3228003)) (node (lf 19328139297) (lf 1925339) (lf 69826572574823) (lf 125356405981236)) (node (lf 1433763) (lf 1761491) (lf 17114783975) (lf 1433763)) (node (lf 12148170899) (lf 16980353229) (lf 3293443) (lf 12148170899))) (node (node (lf 1220741) (lf 17248542897) (lf 60480052543558) (lf 12214992950)) (node (lf 125905692598437) (lf 14832738445) (lf 132507191861423) (lf 15033983072)) (node (lf 15906218149) (lf 1761367) (lf 17114816699) (lf 15906218149)) (node (lf 1098977826827436180) (lf 140202833862875) (lf 3227943) (lf 1098977826827436180))))) (node (node (node (node (lf 17314365458) (lf 30239992635415) (lf 140202833862863) (lf 3244331)) (node (lf 5838659603) (lf 17181425840) (lf 135805189808295) (lf 1925264)) (node (lf 125906229436549) (lf 7449747535) (lf 9372026984762365821102) (lf 16913031292)) (node (lf 4228259887) (lf 47834259308566) (lf 68727732019261) (lf 4228259887))) (node (node (lf 13355835527) (lf 12416639157) (lf 53332622934096) (lf 3326271)) (node (lf 1269787) (lf 6912860231) (lf 1958123) (lf 15301640227)) (node (lf 127005338427527) (lf 16040714383) (lf 1007667) (lf 131956697071716)) (node (lf 1450033) (lf 6241869907) (lf 69827176546398) (lf 1450033))) (node (node (lf 11745222791) (lf 68723570860085) (lf 1859683) (lf 3227987)) (node (lf 14765162636) (lf 745549) (lf 132507057823949) (lf 15033761888)) (node (lf 385069) (lf 132506252353681) (lf 2056371) (lf 385069)) (node (lf 16174686377) (lf 139103322218715) (lf 141304224686305) (lf 16174686377))) (node (node (lf 12013707411) (lf 17114325167) (lf 128108474179749) (lf 3244399)) (node (lf 811043) (lf 6241755205) (lf 69826438291535) (lf 139650057355316)) (node (lf 1053944579064430754) (lf 14698569875) (lf 16577650871) (lf 1053944579064430754)) (node (lf 1482805) (lf 53332690034775) (lf 3195163) (lf 1482805)))) (node (node (node (lf 1597573) (lf 30239925518358) (lf 14967070935) (lf 3178801)) (node (lf 14429642899) (lf 1630403) (lf 9076843046387410583718) (lf 1376291)) (node (lf 8412526040113556504708) (lf 7449862223) (lf 62129789829168) (lf 126458199326806)) (node (lf 7449468967) (lf 119311441649815) (lf 68727664771132) (lf 7449468967))) (node (node (lf 891803995751956615) (lf 101717040857256) (lf 123710025212121) (lf 3342661)) (node (lf 1532059) (lf 127008023109831) (lf 68727060930661) (lf 1925155)) (node (lf 97318121824421) (lf 7583965263) (lf 67076786634802) (lf 131956831289446)) (node (lf 97318524493969) (lf 6376087579) (lf 9445881521099734106334) (lf 97318524493969))) (node (node (lf 96766755192972) (lf 1564735) (lf 8634112179769926238370) (lf 3293533)) (node (lf 14966546575) (lf 1679555) (lf 139104127590605) (lf 16107503728)) (node (lf 483375) (lf 1080987069898670224) (lf 9224480056518695862450) (lf 483375)) (node (lf 3691421747) (lf 16980353243) (lf 1157564759124345056) (lf 3691421747))) (node (node (lf 1220629) (lf 17114325179) (lf 8707908163813707907236) (lf 3252619)) (node (lf 1859747) (lf 14832771277) (lf 13503584177088541343790) (lf 125356540198966)) (node (lf 7315267629) (lf 16443482309) (lf 8389615675) (lf 7315267629)) (node (lf 32988906012692) (lf 69825498701903) (lf 3293473) (lf 32988906012692)))) (node (node (node (lf 1597587) (lf 105015642742935) (lf 17114587351) (lf 3326257)) (node (lf 14429905047) (lf 6778626117) (lf 128108608659625) (lf 12214255651)) (node (lf 1324114368627269666) (lf 14966989007) (lf 141303419314385) (lf 139652339056726)) (node (lf 12819243183) (lf 9076798002144061571222) (lf 1153060609606975724) (lf 12819243183))) (node (node (lf 13758472325) (lf 4094124059) (lf 141302345474257) (lf 3342663)) (node (lf 12550627475) (lf 963883583311200390) (lf 68727060930605) (lf 16912449571)) (node (lf 128104984289445) (lf 62128917192781) (lf 2007251) (lf 16913358972)) (node (lf 132503030849681) (lf 14967070875) (lf 9445881518900173848766) (lf 132503030849681))) (node (node (lf 114361021636748) (lf 1432213954964701230) (lf 59930162274341) (lf 3293535)) (node (lf 122058542629014) (lf 1794255) (lf 9298240007368015970476) (lf 13087703092)) (node (lf 1417379) (lf 5839151123) (lf 2007269) (lf 1417379)) (node (lf 3691405331) (lf 139103322218701) (lf 3227907) (lf 3691405331))) (node (node (lf 1220755) (lf 17114325167) (lf 1892455) (lf 1335440)) (node (lf 1315106069726666786) (lf 15906480325) (lf 132507192058031) (lf 138550679928886)) (node (lf 11879686309) (lf 1098997070428668052) (lf 16980599003) (lf 11879686309)) (node (lf 1098979476296319140) (lf 12913288357932669026382) (lf 3309861) (lf 1098979476296319140)))) (node (node (node (lf 11074183301) (lf 9076653869361651925142) (lf 53332690051153) (lf 3162431)) (node (lf 188437) (lf 15369543813) (lf 128108541542568) (lf 14362001443)) (node (lf 100616656707719) (lf 16040714439) (lf 9445818464106941382832) (lf 131956428636256)) (node (lf 16040452263) (lf 15101272279) (lf 1153060609204256988) (lf 16040452263))) (node (node (lf 113809185431687) (lf 12819325083) (lf 1153045214564942040) (lf 3260747)) (node (lf 120956615032972) (lf 663623) (lf 13429734148748914294828) (lf 12080971828)) (node (lf 1044931881915957412) (lf 132505178595473) (lf 2023635) (lf 139654889193596)) (node (lf 11879686289) (lf 68725987057741) (lf 17249067261) (lf 11879686289))) (node (node (lf 5570224147) (lf 12819292335) (lf 486444291670442020) (lf 3178861)) (node (lf 1335331) (lf 1053962173398220994) (lf 62129856897103) (lf 126455917625396)) (node (lf 1532079) (lf 1794259) (lf 17114783959) (lf 1532079)) (node (lf 12550856883) (lf 1810637) (lf 3326211) (lf 12550856883))) (node (node (lf 1482901) (lf 17248493745) (lf 60480052543526) (lf 1597584)) (node (lf 99517145063557) (lf 15906480269) (lf 140203773452495) (lf 15302418532)) (node (lf 15906218125) (lf 52232641470535) (lf 16846119099) (lf 15906218125)) (node (lf 1098979476296204436) (lf 15101321435) (lf 3260711) (lf 1098979476296204436))))) (node (node (node (node (lf 1106053) (lf 34638307581975) (lf 15101321423) (lf 3260715)) (node (lf 5838921751) (lf 140750240546992) (lf 9076870068535266394310) (lf 16107307120)) (node (lf 6641602578041397330052) (lf 6375989319) (lf 9372022478413690945710) (lf 17047249022)) (node (lf 7449485359) (lf 51682885550102) (lf 68726792364093) (lf 7449485359))) (node (node (lf 11208417415) (lf 101717107974313) (lf 53332622934048) (lf 3350935)) (node (lf 155037179535378) (lf 6912925767) (lf 1925347) (lf 15302156388)) (node (lf 127005875298439) (lf 8781650092566125265038) (lf 811091) (lf 138553766936676)) (node (lf 167129056133164) (lf 8255152219) (lf 69827176546366) (lf 167129056133164))) (node (node (lf 13892706439) (lf 68723570810925) (lf 6913040483) (lf 3277139)) (node (lf 10403111055) (lf 745551) (lf 132507057823917) (lf 15302197348)) (node (lf 368675) (lf 1080987069898670284) (lf 1859795) (lf 368675)) (node (lf 132503030800529) (lf 15101305051) (lf 17249050865) (lf 132503030800529))) (node (node (lf 12013723795) (lf 2089151) (lf 130307497435301) (lf 3285391)) (node (lf 1351843) (lf 7315497029) (lf 69826438291503) (lf 13087719478)) (node (lf 1417261) (lf 14832836805) (lf 2056315) (lf 1417261)) (node (lf 33538661834789) (lf 69825498701915) (lf 3244315) (lf 33538661834789)))) (node (node (node (lf 1335431) (lf 34088551759894) (lf 17114587355) (lf 3211569)) (node (lf 118209782145171) (lf 1728707) (lf 9076870068535266164902) (lf 1376419)) (node (lf 1368103) (lf 7449731087) (lf 62129789599792) (lf 15772336214)) (node (lf 4228243471) (lf 135804250415255) (lf 68726725247036) (lf 4228243471))) (node (node (lf 9731940485) (lf 1531963) (lf 123710025179345) (lf 3162439)) (node (lf 1794203) (lf 118211393151111) (lf 62129722662989) (lf 1925283)) (node (lf 128104984289447) (lf 62128917192783) (lf 2023669) (lf 138553901154406)) (node (lf 132503030849705) (lf 14967087323) (lf 9445881521099734106302) (lf 132503030849705))) (node (node (lf 114358941237388) (lf 69823216705591) (lf 1876069) (lf 3211615)) (node (lf 14966841499) (lf 1794253) (lf 139104127590573) (lf 16912810108)) (node (lf 483363) (lf 1080987069898653840) (lf 16980549861) (lf 483363)) (node (lf 3959857203) (lf 15101305037) (lf 3162371) (lf 3959857203))) (node (node (lf 3556941843) (lf 12819292335) (lf 9003056068993060733092) (lf 3187075)) (node (lf 1351717) (lf 15906513101) (lf 13503584176538181550126) (lf 126456051843126)) (node (lf 4094009381) (lf 1098999269854691524) (lf 8523833435) (lf 4094009381)) (node (lf 29140413874196) (lf 69825364451415) (lf 3178789) (lf 29140413874196)))) (node (node (node (lf 873787397950718084) (lf 135801968320663) (lf 17114587343) (lf 3178813)) (node (lf 118209782145159) (lf 178127595208773) (lf 132506789404841) (lf 12215148598)) (node (lf 100617059377319) (lf 16040730831) (lf 9445818464107210014896) (lf 125359358771296)) (node (lf 11879702671) (lf 9076770979996205891734) (lf 1153060609606975708) (lf 11879702671))) (node (node (lf 918828891648401540) (lf 8254890043) (lf 141302345441489) (lf 3162443)) (node (lf 14832328845) (lf 1035941177349128326) (lf 62129722466349) (lf 16912769148)) (node (lf 128105521225897) (lf 7584096337) (lf 2007219) (lf 17047576702)) (node (lf 11879686313) (lf 9224371956933029675162) (lf 9408965512754617893054) (lf 11879686313))) (node (node (lf 1204243) (lf 12819325111) (lf 59380406698052) (lf 3318163)) (node (lf 122058542629006) (lf 1925327) (lf 9298226494919463764140) (lf 117659824472116)) (node (lf 1532077) (lf 6107586579) (lf 16443547829) (lf 1532077)) (node (lf 12282405043) (lf 15101305037) (lf 3252619) (lf 12282405043))) (node (node (lf 12147925139) (lf 12819308721) (lf 56631493189671) (lf 1376400)) (node (lf 99517413531813) (lf 13758931085) (lf 140203907735759) (lf 139650191573046)) (node (lf 15906250925) (lf 1098999269451923604) (lf 16980598971) (lf 15906250925)) (node (lf 1098979476296319124) (lf 12913288357382577635406) (lf 3326245) (lf 1098979476296319124)))) (node (node (node (lf 13221666949) (lf 9076626847213796245654) (lf 53332690051105) (lf 3211583)) (node (lf 270359) (lf 1026932878448541828) (lf 131957033582760) (lf 14362632278)) (node (lf 127005875314855) (lf 13893165199) (lf 9445818463007429755056) (lf 138553498501216)) (node (lf 16040583343) (lf 15034163414) (lf 2089087) (lf 16040583343))) (node (node (lf 11745239183) (lf 12550824091) (lf 1153045214564942032) (lf 3293515)) (node (lf 14765211796) (lf 663621) (lf 13429788193594314162220) (lf 12215189558)) (node (lf 1044936279962468516) (lf 132506252353741) (lf 2023603) (lf 1044936279962468516)) (node (lf 16174686381) (lf 1567305453124927564) (lf 141304358904033) (lf 16174686381))) (node (node (lf 3025491222364862709779) (lf 1564855) (lf 59380406452260) (lf 3244397)) (node (lf 303139) (lf 1679437) (lf 62129856897071) (lf 15772057652)) (node (lf 1925295) (lf 1728659) (lf 17114783927) (lf 1925295)) (node (lf 12282388627) (lf 2072797) (lf 3350935) (lf 12282388627))) (node (node (lf 12147925125) (lf 12752191664) (lf 56631426072614) (lf 14362476630)) (node (lf 125906229469349) (lf 1695823) (lf 140203773452463) (lf 15436636262)) (node (lf 1062946280693858444) (lf 52232641470487) (lf 9372081034554964132026) (lf 1062946280693858444)) (node (lf 1499191) (lf 123710025162959) (lf 3309863) (lf 1499191))))) (node (node (node (node (lf 1204357) (lf 34088551858214) (lf 17114603743) (lf 3309867)) (node (lf 47832446984211) (lf 17181376688) (lf 9076870068535266394278) (lf 16912613500)) (node (lf 8412490009117514285188) (lf 7449731143) (lf 1974385) (lf 123159664394326)) (node (lf 4228243495) (lf 122610110881991) (lf 68727664902236) (lf 4228243495))) (node (node (lf 13355901063) (lf 12416639145) (lf 53332622835744) (lf 3178821)) (node (lf 155037179789339) (lf 56630687948871) (lf 2056427) (lf 15435874339)) (node (lf 6715398561535624495238) (lf 1712209) (lf 811059) (lf 139653278580836)) (node (lf 167133284016172) (lf 6241869851) (lf 69827176415294) (lf 167133284016172))) (node (node (lf 13892968591) (lf 1423171021246464044) (lf 1594330349893869602) (lf 3342675)) (node (lf 12819062935) (lf 181425459019852) (lf 139104396091597) (lf 15436415078)) (node (lf 483373) (lf 1008921229322190992) (lf 1859763) (lf 483373)) (node (lf 16174686353) (lf 16980353243) (lf 17249050849) (lf 16174686353))) (node (node (lf 12013756563) (lf 12819325111) (lf 9003074085041039229124) (lf 3309935)) (node (lf 1368227) (lf 7315628109) (lf 13503584177088541540430) (lf 117659958689846)) (node (lf 3288703013) (lf 14832836757) (lf 8523849851) (lf 3288703013)) (node (lf 33538661720085) (lf 53332690001999) (lf 3293467) (lf 33538661720085)))) (node (node (node (lf 1597575) (lf 101717107957927) (lf 140202699579599) (lf 3244337)) (node (lf 12282159239) (lf 1859779) (lf 9076870067985174806694) (lf 12080021539)) (node (lf 56628540203047) (lf 4058707078566841466894) (lf 62129655382064) (lf 131955757547606)) (node (lf 7449600047) (lf 9076798002144061571270) (lf 141304224768237) (lf 7449600047))) (node (node (lf 11611021453) (lf 4228358203) (lf 123709890961617) (lf 3211591)) (node (lf 14698111123) (lf 127007486173319) (lf 62129722662957) (lf 16107044899)) (node (lf 128105521160359) (lf 6510223437) (lf 2056437) (lf 139653412798566)) (node (lf 11879702673) (lf 16846135515) (lf 9445881521099733975230) (lf 11879702673))) (node (node (lf 936845489248256140) (lf 69823216672815) (lf 59930162520101) (lf 3244383)) (node (lf 104463940632718) (lf 1925325) (lf 139104127393965) (lf 17047027838)) (node (lf 1342104577880981538) (lf 1728595) (lf 2072821) (lf 1342104577880981538)) (node (lf 3557187603) (lf 16980386013) (lf 3187075) (lf 3557187603))) (node (node (lf 151736094466066) (lf 140200551833775) (lf 9003074083391570215076) (lf 3219847)) (node (lf 55528894341157) (lf 14027432077) (lf 140203907735783) (lf 15772074038)) (node (lf 7315234853) (lf 990910679371776148) (lf 8523833403) (lf 7315234853)) (node (lf 32988905898004) (lf 69825364418639) (lf 3195173) (lf 32988905898004)))) (node (node (node (lf 11074117765) (lf 7010591510958326464662) (lf 9371954918371161194702) (lf 3309885)) (node (lf 963870385950048390) (lf 15369609413) (lf 132506789388457) (lf 1597475)) (node (lf 96218610196615) (lf 14027448463) (lf 8892402629997261095088) (lf 126458870415456)) (node (lf 16040468655) (lf 9076798002144061472918) (lf 1153060609606910172) (lf 16040468655))) (node (node (lf 18120032271) (lf 4228341811) (lf 9445746397716005191888) (lf 3195211)) (node (lf 14832279693) (lf 5436399685) (lf 68726792429645) (lf 17046683683)) (node (lf 828759099802173604) (lf 132506252353743) (lf 2056439) (lf 138554572243056)) (node (lf 97318390276241) (lf 1810525) (lf 141304359002353) (lf 97318390276241))) (node (node (lf 5570207763) (lf 1564859) (lf 59380406698020) (lf 3162467)) (node (lf 122058542596238) (lf 1794243) (lf 1957999) (lf 123157382692916)) (node (lf 1925293) (lf 1522266157846519826) (lf 2007221) (lf 1925293)) (node (lf 12550840499) (lf 16980386013) (lf 3260675) (lf 12550840499))) (node (node (lf 12147925125) (lf 17248542905) (lf 61029808136231) (lf 12080775220)) (node (lf 95119098552453) (lf 15906611405) (lf 140203907735727) (lf 14362894422)) (node (lf 11611185293) (lf 1098999269854576788) (lf 17114816731) (lf 11611185293)) (node (lf 9002839869819446395028) (lf 123710025195735) (lf 3211559) (lf 9002839869819446395028)))) (node (node (node (lf 13221798021) (lf 9076653869361651826838) (lf 53332689952801) (lf 3277119)) (node (lf 270357) (lf 1630279) (lf 131957033566376) (lf 15033172003)) (node (lf 127004935774343) (lf 16040845519) (lf 1007715) (lf 139653010145376)) (node (lf 16040452239) (lf 1794139) (lf 69827243532351) (lf 16040452239))) (node (node (lf 13892722831) (lf 16845856923) (lf 1153045214564909264) (lf 3342667)) (node (lf 14765211788) (lf 5369282628) (lf 13429788191944442740780) (lf 1597608)) (node (lf 1044936280432255142) (lf 123709085556881) (lf 2056419) (lf 1044936280432255142)) (node (lf 132503030833297) (lf 1567320846287716428) (lf 17249067249) (lf 132503030833297))) (node (node (lf 10134659219) (lf 17114325175) (lf 125909316706469) (lf 3309933)) (node (lf 319523) (lf 6241787981) (lf 69826572574799) (lf 131953475846196)) (node (lf 1532067) (lf 14698602707) (lf 16577781975) (lf 1532067)) (node (lf 12550824083) (lf 16980353229) (lf 3244303) (lf 12550824083))) (node (node (lf 1237015) (lf 140750240546992) (lf 60480052314150) (lf 15033565280)) (node (lf 125905424130181) (lf 5436465223) (lf 131407143362735) (lf 1925315)) (node (lf 1433647) (lf 51682885648454) (lf 2072701) (lf 1433647)) (node (lf 34638307680295) (lf 140202833862871) (lf 3162411) (lf 34638307680295))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x87a39ec2a506fd 0x7ea10bc2170a7a 0x86a0f8c1f10a6a 0x3ec0f841fb83aa) (w 0x159c2d3421f80ee 0x1d060bb80b88e7f 0x98e12c826302c5 0x11023a1c5210b4d)) (q (w 0xbd401a47458b82 0x166c29785968e8f 0x156c207838e8b2f 0x1d2615283848b37) (w 0x11ae235853108e1 0x11c629e8547090d 0x16aa3a5c0850141 0x8223a6c53b0a82))) (q (q (w 0xfec16d474f8a46 0x14a41c04751880a 0xddc299836e8ea7 0xdde0e5820886df) (w 0x1d562a785710b21 0xe5a3abc5670b15 0x17ea1c8c3910a76 0x130436c43978cca)) (q (w 0x58a2fdc6df0dc2 0x11e23acc25704c2 0x16ec2ca475b888a 0x19bc31b475d8ae2) (w 0x1d862b885948ebf 0x1d8e20385c10875 0x85a3b0c5b90ec1 0x9c410d476584e2)))) (q (q (q (w 0x158c10d47678aba 0x1dae2b385a28ed3 0xe4a3b6c1cb03d9 0x14842d1476f8802) (w 0x16923b9c37f0ee3 0x15c42c947758ace 0x3f439081628eef 0xaa3bcc0e501ea)) (q (w 0x19bc2f1477b823e 0x1df60da81628bc7 0x6260c68189040d 0x165a0c6c1c3050d) (w 0x195431e477f8982 0x1e060a782c70c0e 0x7d23c1c11b0439 0x1dca3c2c07503b2))) (q (q (w 0x7c2184c309061a 0x15442ca430d81ea 0x53c2ee86088ee7 0x1e1e2ae821a8c13) (w 0x1e2612e811b042d 0x58a3c5c26501ad 0x153c1b8478d8aea 0x5cc0b1478f87ba)) (q (w 0xf7c26385968f23 0x1e5605480148f27 0x85a3cbc0a900d1 0x7540fa4799822a) (w 0x1e762a7807b0f37 0x86a134c26902c5 0x111422c479f84ba 0x70c2e282868f43))))) (q (q (q (q (w 0x1e962b685a68f47 0x1e9e29d85490439 0x1d82303c607029d 0x16a23b0c54f079e) (w 0xf5c3b947a989b2 0x1eb605680d08f57 0xed2282c31b0a09 0x11e21b1c363015e)) (q (w 0x1e2a3d7c44509b2 0x1d0c1c0478b880e 0x1a542b1821c8f63 0x105a3d9c0e701d2) (w 0x35c06783190766 0x1ed62bd854a882f 0x13a4163875f0cc1 0x1ee614882be8f6f))) (q (q (w 0x174a3ddc5710b55 0x1ef600186030cd6 0x119c236817909a5 0x1f060e581e88f7f) (w 0xdfa3e1c51f08ad 0xf2c1da47c587d2 0x72c10347c7815a 0x176e2ee85da8f93)) (q (w 0x161a2eec1db02c5 0x15cc2a547cb8ace 0x1f3e12a82808f9b 0x58a3e8c3350851) (w 0x2141c247d38af2 0x17542e980028fab 0x175605580d28ba7 0x161a3dac35f0f69)))) (q (q (q (w 0xc9c28b47d785ca 0x4842ee821a8fb3 0x7540f945dd81ce 0x1f7608c81628fb7) (w 0x9f23efc0ab017d 0x1ef40a747e18382 0x15e40ef854a8f7b 0x180e301814e8fc7)) (q (w 0x11523f2c527040d 0x18e416347e78a3e 0x1fa62a181f88c73 0x10343f5c0ad0769) (w 0x19c0f047ed8aee 0x1fbe266846880cf 0xa3f8c5230b4d 0x34a2e6c5cf0b9a))) (q (q (w 0x97413e45cf8152 0x1fd60d1827c8fe7 0xe123fbc25f0b59 0x129c3e947f980fe) (w 0x1fee2b885ac8fa7 0xdc23fec1cb0415 0x11b23ffc06b076e 0x12ac2c348018536)) (q (w 0x201613885b49007 0x13a403c0a90179 0xb43ca4809805e 0xda41b280c3017a) (w 0x202e14d836e8f2b 0x203636083e90d9d 0x16d23cbc0730f2d 0xc41a2480f84d6)))))) (q (q (q (q (q (w 0xdc2408c04b00a2 0x2b405e481387ba 0x205e1ac8392902b 0x8fe11f823d0a95) (w 0x206625982450b11 0x1d7e163875f0c99 0x15e4407481b87ea 0x20760cc8048901f)) (q (w 0x10e240fc29106dd 0x149c22b48218622 0x149423c482383da 0x7ca413c383104b) (w 0x5d42c9854302e6 0x20ae26c85a29053 0xe3a416c4fd02c5 0xfdc1c7482f87fa))) (q (q (w 0xd841ca483186be 0x16ba419c563011a 0x111423d4835880e 0x20e618d8502906f) (w 0x20ee27184e50f01 0x11ea41ec52508f9 0x1f3c0b1483f89b2 0x1f3e14381bd0362)) (q (w 0x1d42420c51f08f1 0x1d623a8c6d30dba 0x210e1408287037a 0x10fa422c401087d) (w 0x1622423c33707fa 0xa7c24748498956 0x6ec3ac484b89ae 0x11f2426c281050e)))) (q (q (q (w 0x2146222884f854a 0x168a429c4d708f1 0x2ac120485589ae 0x157412f821890af) (w 0x205e1cd881690b3 0xdfa42dc0ab0179 0x2176152883d907a 0x1eaa42fc2a50705)) (q (w 0x64c3c847ab8b8e 0x218626c876a8f23 0xa431c2ed0881 0x156424345db8bb6) (w 0x219e152847e90cb 0x9a2434c03d01ad 0x40c0fb426984de 0x15840fd41038aaa))) (q (q (w 0x434125821683f7 0x21b626c850a90d7 0x11f2437c4d70b69 0x15942cc4871888a) (w 0x1f4c2d648738952 0x21de010804a90eb 0x21e615284d908fd 0x121243dc3cf06e1)) (q (w 0x13dc3e9487d8892 0x16ba27bc5b30b5e 0x148c2b282090496 0x16c429b85b290ff) (w 0x5c0bb81068b63 0x16ce00c8746820f 0x41a3a3c0211039 0x3a40f0410781ca))))) (q (q (q (q (w 0x15f6253857c83c3 0xad2280c4a30a01 0xa3c22542b58516 0xace14582b28897) (w 0x49a14ec2890539 0x39c094412781ce 0x140e25185028253 0x134a268c4a109a1)) (q (w 0x128426a44d38942 0x416072810489ab 0x42a084c0e50211 0x128c282410b81ca) (w 0x19e11e80668a0b 0x20e211ec0e50f21 0x37c08847918946 0x44e06f81128223))) (q (q (w 0x3ca078c0dd01e1 0x23c3c440f381ba 0x1fbe2a687ee8f13 0x1772400c5531001) (w 0xfbc18445dd8ac2 0x1e5614487948613 0xa40ec6ef0eb1 0x174400145d98bb2)) (q (w 0xe2eb80028ba3 0x53a2ebc5ff029d 0x18140a745ff8c02 0x180631a82c6829f) (w 0xb1a302c637058d 0x18f416346358c76 0xb1e31f82c68c6f 0xd5a31dc64306ad)))) (q (q (q (w 0x191c1ab463d8c8a 0xd5e32083568c7f 0x111a320c659088d 0x19b430d44478cae) (w 0x18b6336862c8c37 0x18022ebc66d0bad 0x19b41ab46018cda 0x111e336844686af)) (q (w 0x17422f7c66f0bdd 0x19bc2ff45d18cde 0x181633786048bff 0x17e22f8c66b0be1) (w 0x19ac31445f98cd6 0x18c633586308c53 0x190231dc66b0c75 0x199400146418cd6))) (q (q (w 0x53e332814e8007 0x179a31ac6650c69 0x19542f545e78caa 0x190e32a864a8bd7) (w 0x1762322c6550ca5 0x195431b45d98caa 0x188e31286228c6f 0x18622fac6250be9)) (q (w 0x189430946198c4a 0x189637f80148c27 0x52168c2d10029 0xa2400a428d851a) (w 0x191e34b80148513 0x52145c28b0029 0xb2c00a428f851e 0xb5e16b80148597))))))) (q (q (q (q (q (q (w 0x52325c6bf0029 0x1c0c00a46538df6 0x195e38280148cab 0x5232cc7010029) (w 0x1b9400a46658dee 0x19b637e80148cd7 0x52337c6f90029 0x19ec00a46978da6)) (q (w 0x4e00982da802b 0xb6a33dc69905b5 0x3c16d400b8016 0xb6e356867a801f) (w 0x112a312c6ad0c49 0x3a4033444b81d6 0x191e06d864680cf 0x1e22147c0eb051d))) (q (q (w 0x38c223467b844e 0x19060718640888f 0x194a325c68d0c95 0x1ad432a46538d4a) (w 0x195e35c86568cab 0x199232cc6b10cb1 0x1a5433546658d3a 0x19b6354866c8cd7)) (q (w 0x1a5a337c6a10cdd 0x19cc00a46978d22 0x19ce2a88828802b 0x20722eec5dd042d) (w 0x12a423746998d2a 0xedc2a2858d0d7f 0x15162a9836f06e6 0x474369c5610915)))) (q (q (q (w 0x1bde0e581ea8dcb 0x174a37cc2a50db5 0x1b6a37dc38106a6 0x7da37ec6df09b2) (w 0x99414041f781f6 0x123c26b85a48dff 0x822380c53f0aca 0x147c2c347038392)) (q (w 0x3b422c470588ae 0x16540ba878c8f13 0x148c0f5478d8b2e 0x15c42d748298b16) (w 0x6ec0d781629073 0x220e04085d29103 0x1e92442c24b04f9 0xccc16347a587ca))) (q (q (w 0x12b4284432d865a 0x22260eb8856910f 0xd7c3e3488b8aea 0x1a23e3c5730816) (w 0x2a40ec83610116 0x197c25f488d80e2 0x74c10444bf8c6e 0x1e7a448c081111f)) (q (w 0x158c0ea82230126 0x224e2ad88388f3f 0x225612e82650de9 0x134244bc2230fb5) (w 0x82244cc59305ee 0x104c2da489b8a52 0x227e2ba8594913b 0x224a450c03901ad))))) (q (q (q (q (w 0x224e2dd841304ca 0x228e3008649077d 0xf742cc48a58742 0xf7403d8370914f) (w 0x21cc2d148a98aa2 0x148c10348738a12 0x2c00786569157 0x16ec41c48ad8e6a)) (q (w 0x22c62548508915f 0x2282459c2650505 0xbc02548b58122 0x1a8a45cc039116f) (w 0x22ee06e80e308ae 0x142245ec1d90a95 0x12ac22a48bf89b2 0x230e12e82849183))) (q (q (w 0x91a462c5671091 0x8d42eb88c78c2a 0x172a464c58d0b0e 0x232e143827d04be) (w 0x187a466c601118d 0x233e1178253029e 0xa0a468c3350a19 0x6414e48d38496)) (q (w 0x30c1ba88d585ea 0x14aa46bc55700f6 0x15ac2c548d983a2 0x23762ad85b491b7) (w 0x41c0fc854911ad 0x169246fc07b0186 0x16a2470c183030a 0x22ca471c183030a)))) (q (q (q (w 0x22ac47048e58b7e 0x7d2455c1830302 0x1ba473c1d50446 0x20e2037c5cd0bc2) (w 0x184c16345e184e2 0x60c0c0820c91d3 0x23b60b4858c91d7 0x11e2477c44508ad)) (q (w 0x146a478c3050616 0x111422a48f389de 0x88c2a887da91eb 0x1bcc2e286f08fb7) (w 0x158c049822091ef 0x7e42a1859491f3 0x15bc2d348fb8aa2 0x16ec2e2873891fb))) (q (q (w 0x1cdc2df873a91ff 0xb9c22a48ff91fe 0x240e27785b09203 0x168a482c35906e9) (w 0x241e1f584270606 0x242625c81690b11 0x113e2c0844f0a55 0xa222c0c7e70b11)) (q (w 0x1f0c48447e7803e 0x3c32949098972 0x23b2485c00b0026 0x1ec1ba48ed82d6) (w 0x169a487c359121b 0x3943f349118496 0x244e1f083908fcf 0x244a48ac5bf0b5d)))))) (q (q (q (q (q (w 0x198c2744913853e 0x1a240e38738922f 0x246e13289149233 0x1eea48ec56f0b49) (w 0xcec027491f89ea 0xaac1924921807e 0x104401f833b09e2 0x13dc0de82829247)) (q (w 0x12ea27bc5bf04ca 0x13a2492c6370cbe 0x3c33249278cd2 0x24a638680130016) (w 0x239e2ab807b11cd 0x1662495c3590731 0x98c43a492d8aea 0x21d62df81bd0362))) (q (q (w 0x13a497c1c70505 0xbc414e4931805a 0x1f9a499c37106e6 0x2c14e4935801e) (w 0xfac1f28636926f 0xfac1f286389273 0x1cd400988ac9277 0x24f60498766915b)) (q (w 0x16d249fc4ab0a1d 0xc441a249418636 0x6f40d881629287 0x3a407281f2837b) (w 0x251e100852a928b 0xe3a4a4c0750515 0x1f3416d494b8822 0x1f36147828b01d2)))) (q (q (q (w 0xa32225c4a50895 0xc4061436186c2 0x6cc01e804e929b 0x254601c804a929f) (w 0x109a4a9c3150a05 0x255619482bf060a 0x255e06f80e10415 0x11524acc07b03f1)) (q (w 0xa724adc293096e 0x23c4213495d85e6 0xc0c17f847891e3 0x5bc07842ff91e2) (w 0x23c618d82b481e3 0x1324afc07f042d 0x13042c84961816e 0x1564277887492c7))) (q (q (w 0x259619a842690eb 0x259e26d82a308f1 0x1b1a4b4c2a5057d 0x43441e487990f2) (w 0x1d24125807f042e 0x25ae152873f107b 0x25b6262810108d1 0x11a24b7c3350845)) (q (w 0xd3c1c049718892 0x224047864a92e7 0x25de1ac839492eb 0xe024bcc3dd0eb9) (w 0x137c2d1497b810a 0x1bec04185da92fb 0xc3a4bfc639058e 0x137c15083098612))))) (q (q (q (q (w 0x23a647481a4861f 0x165a4c0c88104f9 0x2544bb4983879e 0x37c0708206930b) (w 0x26260428382930f 0x262e26b824b0ee9 0x8f24c6c2290319 0x8ee14382810476)) (q (w 0x761b6801d06e1 0x7c40fa81d90fcd 0x263e03d81d986ea 0x16aa4c8c3430879) (w 0x23624c9c55909de 0xc9c21c4235846a 0x20861fe8820932b 0x13d627a84030b61))) (q (q (w 0x7c24cbc55f0729 0xdd24ccc0fd0452 0x101c2d8499b88ca 0x267e20a85b0933b) (w 0x1dda453c54f114d 0x21ea4d0c4cd0a9a 0x1fc3b749a38a9e 0xdc417883728edf)) (q (w 0x269e4408282934b 0x26a61c780270725 0xe524d5c0910731 0x43410649ad804a) (w 0x26c61568398935f 0x121a4d9c75904f9 0x15344b149b5823e 0x14dc2a089a892c7)))) (q (q (q (w 0x218e4318596936f 0x10f24dcc4d90ee9 0x70c28e49bb880e 0x26fe0bd84d2937b) (w 0x25e24e0c44908d9 0xc402949c38a9e 0x14524e3c341138b 0xf741b649c9862a)) (q (w 0x13e627c85149397 0x121a4e6c2b5071d 0x158c11049cf824e 0x13042db859093a3) (w 0x13aa4e9c54d0ae2 0x157440249d58316 0xf3c2a7836c900b 0xf3c2dc875493af))) (q (q (w 0x27661ff85aa8eab 0x902201c403123d 0x1d4c10540b38166 0x9ae1358888923f) (w 0xe441c982b106c1 0xe43bd43618abe 0x75c0f9477b8562 0x6a43be488981fa)) (q (w 0x276e2b082188efb 0x121c244855f0565 0xb9c1d082c693bb 0x13bc2ac848c93bf) (w 0x934127878093c3 0x279600f810493c7 0x11f44f3c18b0221 0x112437249e988f2)))))))) (q (q (q (q (q (q (q (w 0x27ae04e84268dcb 0x822496c92d02c5 0x277a4f6c0850ea6 0x27be2c585890bb6) (w 0xe624f8c2450b15 0x12602482ab0642 0x1b92190c2b70845 0x215c3be46e58926)) (q (w 0x27ce2a3853f0506 0x14024fac16f0b19 0x7a24fbc19f0646 0xa024fac24513ea) (w 0x8624fcc25f0b82 0x191a4fdc6a7023a 0x37c427407780ee 0x15a4295484f81c6))) (q (q (w 0x1a8c25588ba93fb 0x1abc41f86a693ff 0x37c3458493092e 0x1f40fb4a0181c6) (w 0x1d40fa41f78aae 0x280e112855703aa 0x191c3c1c0950f05 0x1a6c2b181f71406)) (q (w 0x89424a86a7109e 0x22ec255868b0d5e 0x7de0ea8a010d46 0x8723cdc2250f35) (w 0x1d4323811b011e 0x15740ea82250f36 0x1a2c2ab81f70d6e 0x1f43cd868a80eb)))) (q (q (q (w 0x1e7203ac55700ea 0x1d435981f7844a 0x1c403b40758d16 0x8940ea821d0236) (w 0x1e7607d813c80e3 0x1e763ce808f0c8d 0x17c11280750426 0x280625587048427)) (q (w 0x84c10c802500ed 0x8940ea807100be 0x17c10a879c804b 0x1c6012822500ea) (w 0x754012852d03e5 0x9b410b4075844a 0x1843234077822a 0x99c10b82410236))) (q (q (w 0x6c07a807702c6 0x9429b807100ea 0x8940ea86ab01b6 0x7542ab81f4804b) (w 0xe02012c025044a 0x1a9a038c5b507c2 0x1dc41c04075909e 0x96012868a80ef)) (q (w 0x4561e984d10b25 0x2c00780130c8d 0x856042820a8427 0xa0a120c08512ad) (w 0x15643fd47718346 0x8a4345479d89de 0x255e17282be8ff7 0x1df231ac6350c79))))) (q (q (q (q (w 0x1aac06d827d1116 0x1fec4c3824b0d16 0x16c23fdc0250d26 0xe62445c4d707c2) (w 0x84a501c5b50a82 0x2816355840b0822 0x20fe07180df107d 0x281e2b383e90b45)) (q (w 0x9f2504c5590b5d 0x1fc1cc4a0b8386 0x1fec4ff86b2941b 0x283e44289868ff7) (w 0x2222508c9ff0d5d 0x1a4a444c2290aaa 0x1df41148025141e 0x1a2c35580db1112))) (q (q (w 0x1a2c1148a0a941f 0x1fec35789870496 0x9650780250d26 0x84a3fdc4d70a11) (w 0x282e35583db0792 0x4fc11d8279042d 0xacc05e8027027a 0x112437284870636)) (q (w 0x70c09f423b823a 0x1aac11d89ff0d5e 0x124c508423b823a 0x14c42434a0f892a) (w 0x1abc14884f106e6 0x37435189ff08b2 0xc6c2434a1381c6 0xe7450984490dca)))) (q (q (q (w 0x283c11d83d11416 0x213c34586a7023a 0x38c295834f06f2 0x37407081ed00d6) (w 0x1d211dc0250d1e 0x1a2a03ac23b0ac2 0x1a4a03ac075044e 0x38406f8075042a)) (q (w 0x856505881e80eb 0x11ec35386e50d15 0xe0c038829f09ae 0x97c2ae80e301be) (w 0x22ec12086930136 0x3840f681e90b06 0x1594012868f01ba 0x1d42b386b70a42))) (q (q (w 0x1d60ed821880e3 0x134211dc5790ef9 0x7b240fc2fb02f6 0x9434780dd01c2) (w 0x165250ac06b109f 0x15041ba4a1787ba 0x286e18984409433 0x3841a8856d0a55)) (q (w 0xb7c1df4a1d81c6 0x287e41f86a6877f 0x9741ba89a70b65 0x2ac349854102f6) (w 0x2f412085950b2e 0x36c427806b0186 0xf3c2e3854f0d56 0x1d0a4d3c0710d66)))))) (q (q (q (q (q (w 0x18541c0861b04a2 0x7a421282490132 0x1a7c1f4884f0482 0x51406e80e1134e) (w 0x1a3c038814d0292 0x9443d84a21804a 0x190c1df84270132 0x92430a86170c36)) (q (w 0x1c40a68149028a 0x287412081e907d2 0x1a3c06e80e1109e 0x1a7a0a4ca21004a) (w 0x1ada0a4c149134e 0x1acc2a7814912f2 0x212c03b407180e2 0x86403f8547070a))) (q (q (w 0x5261f48561042e 0x24ea120c06b1025 0x1aac10943bf8c52 0x190e12587708427) (w 0x84c15584ff0909 0x165c26684cb02c6 0x15cc35b883f0d4e 0x14dc29f85710aea)) (q (w 0x1c434d86ab01b6 0x16541ee877f0d5e 0x116a3d8c3dd0a9a 0xd642a783750522) (w 0x38c06e884f00d6 0x165c25480710d36 0x116e1ee87b10d46 0x1ec6263833d0a39)))) (q (q (q (w 0x1a2c22c84930d45 0xf742a789050522 0x38c06e884f00d6 0x25e622d80710d36) (w 0xbdc204840f0425 0x135c2ca87770b56 0x156c07180df08f6 0x1adc2b880710d36)) (q (w 0x1abc4bc86a7107e 0x84c2a684988427 0x218a109c97908b6 0xe6c43d43d387a6) (w 0x22ea22dc3590a9e 0xf742cb877f0952 0xa72109c6b30426 0x154c46a449985ea))) (q (q (w 0x16ae1b880c306de 0x92c11389870d25 0x1a2c0e18283050e 0x241419a87b890f7) (w 0x1b9414f82ab1416 0x23562a980710d36 0x97c13f823b0b59 0x11ec41f84d70d6e)) (q (w 0x158c11388d50d4e 0x38c35580db01be 0x1ac34580710d36 0x21ec35789ff109e) (w 0xbdc269423b8426 0x4c40558469017a 0xa0c09a877d036a 0x261c12589f30502))))) (q (q (q (q (w 0x27fc2a9823b0d26 0x36c427806b0d16 0x21ec357857f0d56 0xd642d541318426) (w 0x213c035821387a2 0x4c434f80710d36 0x1a6c098869f0736 0x8ee2e2813180e2)) (q (w 0x21ee113811d027d 0x2356056857d0a95 0x28124bcc23f00ce 0x34c05c80bd05f2) (w 0x82c125807f12f2 0x21ec2248693130e 0x9407080df0aa6 0x1c434d855f06b2))) (q (q (w 0xf9431d893a90f7 0x1f624c3c0710002 0x261c2d1842309ae 0x22ec4ad84a90b0a) (w 0x7a4507887b0d46 0x1a7c06e81ed00d6 0x1c434d839b0386 0x38435985670a56)) (q (w 0x94347868b01c6 0x161419047d98d6e 0x256c4778459130e 0x10a2190c0e301ba) (w 0x12a428b8327013e 0x18d243dc5670b0e 0x125c43d83bb0772 0xc1c26b83210d46)))) (q (q (q (w 0x1f64353847d08f6 0x1acc2b381c30a56 0x7a4071800101be 0x1a7c06e80e103da) (w 0x94347868b0736 0x8ec35b80710d36 0x232a000c1310b7e 0x26c1058693044e)) (q (w 0x38434581ed01be 0x8ee012868f01ba 0x19c23ecc22704f9 0x16ec345823b0382) (w 0x2554154423b8262 0x185415f862d013e 0xf7448282490522 0x172c41f857f0a9e))) (q (q (w 0x1abc19a823b0d6e 0x1ac1cd869f0002 0x37407081e903da 0x1c434d814d028a) (w 0x609880250d1e 0x1134509821508b1 0xd6400080e301ba 0x282a0a2c0710d36)) (q (w 0x154c37283710556 0x408e81450d46 0x1c434d83590ac6 0x154c1db801c828b) (w 0x2614351887b0c8e 0xa7c19084d71066 0x514353847d08f6 0x1ac295835903d2))))))) (q (q (q (q (q (q (w 0x37c2e4869f109e 0x4c407180dd01c2 0x1c434d85630002 0x5162b380250d1e) (w 0xf440a6c55306e1 0x51435785cb13fe 0xd642ce80010d66 0x213c03580710d36)) (q (w 0x213c035878f0262 0x4038869b06b2 0xd640008812828b 0x28542a780710d36) (w 0x7a4190847c842b 0x125c35386a30a56 0x37c20c85cb092a 0x1a3c07180dd01c2))) (q (q (w 0x159c2ce8131004a 0x2842190c2150d66 0x287a323c1310b92 0x85435986470926) (w 0xc8434f85c90d5e 0x20fc4fd42158262 0x9e43be86af03b6 0x89c10a81450386)) (q (w 0x1a6c35580db0ac6 0x82a06dc13100e2 0x407080df0ede 0x516038869b06b2) (w 0x172c427854f0481 0x40988359028a 0x20fc353855f0b3a 0x516038869b0d5e)))) (q (q (q (w 0x36c34981310b92 0x1a4c06e876c842b 0x96012868f01b6 0x1094214832f130d) (w 0x159c29585ab076e 0x2642e283590d66 0x38406f820b028a 0x4c4038869b01c6)) (q (w 0x1a7c06d86930002 0x6012806b042a 0x8ea012c5c10261 0x435b81310b7e) (w 0x1a2c00086b7004a 0x9617d89be8003 0x1e72038c5bb1341 0x17143c940db8b6e))) (q (q (w 0x37e2ab890e81bb 0x2612070c1c711c9 0x158c3c140e38ac6 0x516048877a8263) (w 0x76210ac2230f9d 0x155c4c741d98aae 0x1262af80488477 0x2422120c5370e01)) (q (w 0xfbc187432182ce 0xd34164834a861f 0x122429c848c8697 0xc3e195830e869b) (w 0x165c47d85411335 0x122603d83dd0b2a 0x2572246c0131269 0x165c2a08375003e))))) (q (q (q (q (w 0xf7403d877311f6 0x207c06146478a9e 0x2642345c5970ce3 0x6fc28e468f8b7a) (w 0xbcc2cb46938992 0xd4c041838285e7 0x1ef234fc2a50d37 0x82c104810f045e)) (q (w 0x15742f046a38002 0x8bc11882068bc3 0x60c3f2847a8d4f 0x118c14e46ab830a) (w 0x11e2357c9a5003e 0x1ade22286b3854a 0x1c062b885bb1411 0x152a3bdc7211215))) (q (q (w 0x13242cb47838aba 0x1e7604183808f27 0x1f96302864d07e5 0x149414984ad08a9) (w 0x207e03e89489027 0x20ce04381d30415 0x247a41fc18b09d9 0x12ac477484f810a)) (q (w 0x12ac3e1884890f7 0x123c251882c8f87 0x4c00a482d8ab2 0x22ee341800f0016) (w 0x10f247dca1b0875 0x85a484c33d07aa 0x108a485c25d044e 0x1432487c3a30752)))) (q (q (q (w 0x25f249ac1810316 0xe6c4eb49498a42 0x20d6132883492ab 0x25f6113811d10b1) (w 0x1424286816b097d 0x261e1d4863c930b 0x1c200808b06c1 0xc843c0498f8022)) (q (w 0xcd41dc83bb0a1e 0x168a4cdc0010956 0x16924d0c56d07da 0xfbc3c049a78e9e) (w 0x2a4dfc00107da 0x17824f9c33f0672 0xb7c21245e18b72 0x441d49fb884e))) (q (q (w 0x173600085cc9077 0x1742001c0010005 0x42ed45d18002 0x174e00085d28bb7) (w 0x181a2ecc0010bb1 0x430446078002 0x180e00086028c13 0x17fa2ebc0010bad)) (q (w 0x40a745ff8002 0x1bee00086fa829f 0x1e02464c0011191 0x403747818002) (w 0x233e00088ce80df 0x1ef2441c0011105 0x44bf47bd8002 0x278e00089e292ff)))))) (q (q (q (q (q (w 0x192a000c00113dd 0x17f408949ef80e6 0x124c24349ff8bb2 0x17ca502c449023a) (w 0x282e0798a098bb2 0x283e30185f90221 0x4c005800f0cdd 0x176c1634a118e32)) (q (w 0xca415082be9427 0x82c293847a942b 0x43c12787c89437 0xbc617882f2943b) (w 0x1f72179c17b0185 0x19241de47dd81ce 0xe9e1d38a1f8c02 0x1422505ca0b03d1))) (q (q (w 0x288626f85a30602 0x122a511c0ef03d1 0x28962af811f0562 0x289e1f383e30c71) (w 0x822134c2690b69 0x123a514c1cb010a 0x97c39a4a2b823a 0x28be1f4873e945b)) (q (w 0x1284253854f0b25 0xb540e088ba8b27 0xb3e36482cf05b2 0xb6624380290909) (w 0x123a45dc2b11355 0x12cc3c049ab8566 0x28ce25089829463 0x1d2251ac5a10419)))) (q (q (q (w 0x90c37b4a37810a 0x28ee2ad889c9473 0x152a51ec4a3094e 0x129425383590ac6) (w 0x16b251fc55703aa 0xa7c1a64a418ab2 0x1c341f4884e9487 0xd34242810d0abe)) (q (w 0x1fe2522c4a50946 0x123c3fcc221053e 0x14a44c44a478ac2 0x292e0428a498416) (w 0x279623489e508cd 0xe02526c59f0a55 0x155c2a54a4f810e 0x273e15889ce94a3))) (q (q (w 0x11a2529c3d10879 0x5840ae87210ef2 0x81a3bcc4a50942 0x226c4c447f18fe2) (w 0xd644aa489b810a 0x153c1ac801c92ab 0x15845154a55879e 0x16d252bc4a50946)) (q (w 0x296625184a707fe 0x1de252dc4070b69 0xdfa3bcc7210aaa 0x5c422b4a5d86a2) (w 0x156c4ec4a5f82da 0x85a4ecc4a3094e 0x14d410c4a618126 0x29962a9846894c7))))) (q (q (q (q (w 0x7ca533c5f10c05 0x257a534c52d0a7a 0xa44d6495f8496 0x29ae3048668935b) (w 0x13743c04a6d89d6 0x29c62b3858894df 0xcd415289eb0709 0x29d62ec85fc94e7)) (q (w 0xee441d4a7793d2 0x298612e8a6094f3 0x108a53dc22f0f01 0x29fe19a8a7d87d2) (w 0x2a0625784ad0f01 0x2902541c0230569 0x128c2df84a704ca 0x2a1e1678286950b))) (q (q (w 0x128c253855d0fed 0xf8451b870c8fef 0x9942d685b10ab6 0x2a1439484a3094e) (w 0x1fde2df87f70dde 0x128c28a84950d91 0x2a1616784a10e62 0x24ea543c229150d)) (q (w 0x72c3a182091106 0x2a2e03687bc9513 0x256c29588d31511 0x72c2c987330ace) (w 0x1c842228a870dba 0x1c643fb8735092e 0x128425185150e52 0x164e39886c9059e)))) (q (q (q (w 0xa0a461c2271185 0xb3c2c986ef04ba 0x14641a186828b27 0x164c16784a10946) (w 0x22f22c9c731150a 0x3ec159862506b2 0x4fc0a084830052 0xb5425382290aae)) (q (w 0x1f52241c2cf094a 0x5b430147d587d2 0x26c441876d03d6 0x93c12688bd8396) (w 0x277408687c90416 0x120c36e81cb144a 0x273c25282d50946 0xa7c3ea870d0abe))) (q (q (w 0x128c252815d148a 0x5763fb873503fa 0x108a241c3e9146d 0x24ec31c89cf8772) (w 0xae43c4814093bb 0x4fa0a0c445059e 0x1de40a08871021a 0x57439482cf0452)) (q (w 0x1de61228a228283 0x1e2604d8a391179 0x1a8e03682450d45 0x4ec076876d03d2) (w 0x28743c4820b021a 0xb3c0a086dd0396 0x57439487f70e6a 0xfa44b541418d92))))))))) (q (q (q (q (q (q (q (q (w 0x97416787d882bb 0x50437787d98d92 0x171439985c90e32 0xb3c13e41418e62) (w 0x89c377825d117b 0x176c31f496b8dde 0x1d5c03683b90c7f 0x92c4484a238dee)) (q (w 0x288c121827d0f7a 0x1de450e8483059e 0x11142b381cb0a56 0x1cfc12687bc9447) (w 0x22c05480d307c2 0xb401c862500aa 0x288c13b805300a2 0x287438687790d06))) (q (q (w 0xb3c4b584830396 0x1c323bcc7290e6a 0x11520aec15d147e 0x17c415c845901e2) (w 0x11144ad82a313ba 0x15401c862481e3 0x277407d85d300a2 0x43427181370d06)) (q (w 0xb3c078887108f2 0x1b74114844512b6 0x74452f878081e3 0x18ec20d852b0b16) (w 0x1e9439f84e50c72 0x9f412588910eea 0x1bbc24180f10652 0x1de436e822902ba)))) (q (q (q (w 0x1ca4390844512b6 0x159c1678495092e 0x1cd42e287330a26 0x3c62e487190fee) (w 0x7a20aec06d1425 0x3c436442b9839a 0x168a078c7310282 0x164a0a0c3eb09c6)) (q (w 0xe6c21c40f181e2 0x120e1e884558802 0xdfa289c3ed1425 0x164e152835107da) (w 0xd740ee80890f2d 0xa4c48084288d07 0x171c5194731865e 0x128425388a68ef3))) (q (q (w 0x234c3ba44a18e66 0x1fde1388a5a8f2f 0x2962480c5c113b1 0x17042d8496b8ab6) (w 0x15a41d0858693b3 0x288e04185da93bb 0x1b7244ec25f1139 0x99451e4a3394a2)) (q (w 0x156c13285b4946f 0x162251ec70d1473 0x1c6251fc56b0486 0x9fa399c7330ef2) (w 0x171c141427f844e 0x29160b487808ef3 0x157425184a70fed 0x85c01382b28fef))))) (q (q (q (q (w 0xb5616a811d14ae 0x1ca443087f70e69 0x1c64364822705aa 0x1fde1bc80f10e66) (w 0x124c30288130e41 0x1ca4089834d0bee 0x3c4251882b1292 0x2526290810d0d92)) (q (w 0x1cd441687490e51 0x61c14f83511292 0x247c1c28381021a 0x1fdc3778949810a) (w 0x58435681570496 0x1cfc5164a51894a 0x1fde52887330fee 0x29443fb89ed0ddd))) (q (q (w 0xf4403c85aa8fef 0xe6c4c789a90c4a 0x1ca42af840106b2 0x1c3438c85671056) (w 0x1cd439980f10fee 0x1c3438c824b12d6 0x72c51946258fee 0x205c03f82090392)) (q (w 0x25ae25284a706b2 0x1cfc480c9010e69 0x1fdc38687330e32 0xcd44f546258c4a) (w 0x1b2452b829f070a 0x242a399c0f10c4a 0x28b603f87f7821a 0x136428f807708f6)))) (q (q (q (w 0x1b2439987291056 0x5ac2844a3381e2 0x8bc4cd4a518a1a 0x1c8425588490b0e) (w 0x138426f855f140a 0x28cc2d187290e1a 0x1b24251856710c2 0x266e07886250942)) (q (w 0xb54519ca730e51 0x3c412582270e1a 0x16d420986c90c4a 0x92c4cd87350aba) (w 0x28ca16ac4a3094e 0x3c4312870d0e66 0x1cfc39a855d113a 0x128425184a705aa))) (q (q (w 0x55c4a489ec85ab 0x1bbc25281610d5a 0x172c141415785aa 0x106428382cf0b3a) (w 0x3c431284a10afe 0x28ec39a41618496 0x128c253824b02c2 0x1cd20b0c1570e1a)) (q (w 0x1c340b0873f146e 0xafa0abc4a102ae 0xe743c741618526 0x12961db87d085ab) (w 0x17da312c79b0d91 0xb3c44246ad8bfe 0x7d412587028e67 0x1ec312470384fa)))))) (q (q (q (q (q (w 0x1ec38146258aae 0x8a40428557059e 0x1b7431286ef0d92 0xb7c28446258e1a) (w 0x278a381c4b10b0e 0xfb42d087031032 0x12840ab856707de 0x1cd23cdca2901e2)) (q (w 0x28a4125879b13b2 0xf8425187d90dde 0x1894386871902ae 0x1e6e18282be8c4b) (w 0x26e44b5855f0e51 0x55c1f087330e53 0x1e7c37786c90452 0x3c425087190c4a))) (q (q (w 0x1cce31287191202 0x205a3cdc3010f35 0x1ab408947d98126 0xedc035814c8d5b) (w 0x21242c581eb0e42 0x1f620a6c0f10942 0x55c1f087218ac6 0x182c0d247d98e32)) (q (w 0x93c2d085d70a1a 0x1ca419380f102ae 0x53412183d10872 0x20643ec86ef0396) (w 0xf842b3839b06b2 0x1c6407884a102ae 0x240439986dd0c4a 0xa1a0a6c7190c4a)))) (q (q (q (w 0xb3c2ce85cb0452 0x10642bf86c90a0e 0x182e07884a1029a 0x99436482291179) (w 0x1bba305c60b0e6a 0x206438189e304fe 0xf941f585a10b96 0x141c167859d0ace)) (q (w 0x12842bf81570d92 0x9fe125841901e2 0x233c37b806d0001 0x82c0c383e71032) (w 0x156c38680850396 0x92c2da855d0dde 0x128c253815707c2 0x182c36e827f0e6a))) (q (q (w 0x18960a680f10942 0x18142ff83bb13e9 0x18942b582530c3a 0xf9c1f1820b030e) (w 0x1bbc38681cb010a 0x1cd42da855d0ab6 0x128c253824b04fe 0x12840a6815707c2)) (q (w 0x82213fc60b0dba 0x230c37781cb0f12 0x159c2d285cb09c2 0x1b2428382cf0b3a) (w 0x1b7413f84190afe 0x53407884a10c16 0x128c253880481e3 0x1bbc5148a3c829b))))) (q (q (q (q (w 0x9fc0788735029a 0x128c253860b0dba 0x260a078c15707c2 0x1e4405414d8b8e) (w 0x9fe086847e82af 0x1cfa167c3430a31 0x1d0c39e44a1910a 0x129e28f847a8947)) (q (w 0x922305c4d91056 0x10a2312c5d70c2a 0x1432364c3bb065e 0x63c23d46dd831e) (w 0x5c428746ef830e 0xc2c180850c8e1b 0x178620385e08e33 0x14aa394c16d0c0d))) (q (q (w 0xc1c3b543a5874a 0x1a3e203868e8e67 0x1c0239ac27101b5 0x15942d1470184ca) (w 0x15ac2c447898b32 0x1fee3fd85b48fb3 0x33a405c1690a1d 0x50c129489d8156)) (q (w 0x176430e8617048e 0x157439748bd8ba2 0x942480c21d0ac2 0x1dac39f822f031e) (w 0x25ae07086769293 0x1ea24cdc5c7050d 0x58a435c60b10d6 0x87412a825b01ce)))) (q (q (q (w 0xb1a4ecc0f10436 0x93447e4a338ada 0x28de01c802a91fb 0x28ee2b7822f0b4d) (w 0x180a15cc2430571 0x74410082030322 0x26ee2e089ba8407 0x143a010c0210251)) (q (w 0x4a619682c705ca 0xcb62ae825f115d 0x86251ec5c70e3d 0x28f252bc0e901ce) (w 0x21c02e4a3d8b76 0x29062778a4094b3 0x296e2ae825f0b5d 0x1c7437487db0dad))) (q (q (w 0x2a1629f84668fb7 0x223a543c49108cd 0x1124543488f810e 0x17ec36f854d150f) (w 0x98a2fdc6d90db6 0x3c40b1426381e2 0x1d66078875882c7 0x1efa2eec0f10bb9)) (q (w 0x3c442147bf81e2 0x85607882149087 0x213211ec0f10479 0x3c4005484d81e2) (w 0x1e36078878c8017 0x3a440c0f11101 0x3c4009400f81e2 0x24de07889368027))))))) (q (q (q (q (q (q (w 0x21d20dec0f10379 0x3c43e7487581e2 0x260607889808f9f 0x24b23bec0f10ef9) (w 0x3c44f9492d81e2 0x26ce07889b293e7 0x9a2246c0f10919 0x3c43ee426981e2)) (q (w 0xb7e16f82be81e3 0x1424287818509d9 0x1b8c38086da8fbb 0x7fe0ff852a8e03) (w 0x210a46cc56b11b1 0x2c34b4a898b92 0x2a3e0478216951b 0x1f92463c5d7118d))) (q (q (w 0x148c2c447e593c6 0x2c009866a9523 0x230e0e188c29527 0x2a3254ac1c311c9) (w 0x2a5e0098a8d801e 0x2a6607c84c508d1 0x1df413e4a9b892e 0x192a54fc759153b)) (q (w 0x452550c00b0026 0x1df43c688890aea 0x266c4c681a90ce6 0x9543be41158aa2) (w 0x7a212ac2870502 0x124c4e046738a46 0x266e2298a0a931b 0x16c24e0c6730b15)))) (q (q (q (w 0x3f44c64aa389ae 0x1fc3b34aa58aaa 0x2a9e01e804a8ecf 0x6b60d681b902c5) (w 0xbc554c0ab02c5 0x1af2555c0c3017a 0x58a2f0c6cd0bc2 0x952133c26d04ce)) (q (w 0x2ac54e4255844e 0x45c021802a84db 0x45e0078aa08057 0x58a549c00f1525) (w 0x61c0894a9d90b6 0x2ab6419888f1543 0x2a7a136c26d0179 0x2abe05e8a9f8156))) (q (q (w 0x9f417c81c10069 0x2a7c3ac8aaf0172 0x4562e3811485f3 0x1d6254fc5c704a9) (w 0x251408a4aaf836a 0x13842d24ab18aa2 0x1b943c88a049567 0x5bc0f446e58ac2)) (q (w 0x170c19b843c940b 0x1f3e2e487ce956b 0x175613385d502c5 0x142a0c6c5c90319) (w 0x15345424ab789c2 0x2a164b184970982 0x942461c5c91185 0x18e255cc5ff0c3a))))) (q (q (q (q (w 0x5b40794abb8bf2 0xa0a55ec1ed03d6 0x5c44634abf837a 0x21ba561c18f1583) (w 0x3e43f7486f87c2 0x87c18682f88fdf 0xbe62798486843f 0x9ae0b187d304d5)) (q (w 0x258a186c4051569 0x136442044f38b86 0x130424b84689083 0x2b1e2668162958b) (w 0x27fa55bc8e1156d 0x172564c5a509c2 0x3d40b14acb814e 0x2b360fa81f103ae))) (q (q (w 0x11ea567c1b71171 0x28c2568c4dd021e 0xf540094a318962 0x24d44ff43d5878a) (w 0x2b5609a805095a7 0x29a256bc3d70875 0xf545464ad981fa 0x135c1a643d5878a)) (q (w 0x1ebe15287ae951b 0x2f256dc4fb0565 0x233a063c26d018e 0x2b76105826d830e) (w 0x9e403a4adf9452 0xcf422040758efa 0x2b8605680ba84f3 0x233a571c5f9144d)))) (q (q (q (w 0x5b44674ae5848a 0x2ba61538a1295cf 0x142546c29f1519 0x299c0794aeb807e) (w 0x2bb60e087f294cf 0x1892577c1a90f19 0x2bce1178af182da 0x2bd620684151525)) (q (w 0x2b160728ac50d61 0x2abe1438aaf0501 0x10f20c9c1930f19 0xaca57bc3190622) (w 0x1fc4354af98046 0x1c41314afb8702 0x16b418f883880e3 0x22643c645ad8ae2))) (q (q (w 0x22040d781bb0aea 0x1d6414148398506 0x2bf60cd82169133 0x1d6257fc0a90e81) (w 0x13f42434b018992 0x1df407881389607 0x112444480fd0fde 0x2bbe5778282960b)) (q (w 0x295a583ca9f0e29 0x2a7c3684a5784ba 0x1a5411388589613 0x58c0788b029617) (w 0x131c28e4b038ab2 0x2c3e1e58594961b 0xed2264c4c902c5 0xf2c2cc40b18162)))))) (q (q (q (q (q (w 0x43454643cb8ae6 0x25c62488970951b 0x2b1a588c17b0171 0xf7c2c84ac78aea) (w 0x14fc4f243df8996 0x2b1c2cb45918b22 0x133c2cb49e58b2a 0x165a563c163099f)) (q (w 0x136c5374b13899a 0x10c0cf89aa94df 0xe6c52a4043808e 0x100e2dc8402808f) (w 0x20d2244c5550911 0x170c3d845b98b82 0x20d60758ac48f63 0x9a21efc54d07bd))) (q (q (w 0x15fc2fd42698aba 0x26ae0e98a588bf7 0x2ac208ac2290229 0x25145664a558452) (w 0x27962a689e4928b 0x1d210fc229043d 0x124c582407584f6 0x29663528b0684f7)) (q (w 0x1aaa021c1990085 0x8bc45e4199821e 0x764002895c8d57 0x16642a4837508ca) (w 0x15441ee81f50a86 0x191a0ecc07b03e2 0x153441a44898912 0x20d61a989aa8c8f)))) (q (q (q (w 0x9ea45ec5c7155d 0x15d4264427b8452 0x882264c5950b2e 0x142a4aec5370a86) (w 0x21a42ea49ab82e2 0x1764394486984ce 0x2ac605680d28e53 0x16a2562c5b30185)) (q (w 0x151c26b82210496 0xa7c03f848b069a 0xfa42b087c50702 0x170c2608982959b) (w 0x2c1e0478656960b 0x227e2a8889f02c5 0x3ac35c84ef10c9 0x14c42ca486581ce))) (q (q (w 0x73c0f64b158a7e 0x2c662b98594962f 0x2c6e1e383d9022d 0xd76039835d0f1d) (w 0x1c061f083e90e01 0x2c761f0832d1019 0xdba58fc3dd0b2d 0x6bc3c64b218036)) (q (w 0xd443e241af8506 0x1e3619482bb12fe 0xa0a591c84d0cf1 0x2c9e2648b258362) (w 0x153c12e83dd035d 0x2c8a594c68d0cea 0x2c8e59486950456 0x2ca607480e70439))))) (q (q (q (q (w 0x171458e89650d95 0x2cae35e8b2306f2 0x1384394c22f0e51 0xd4c3a181ed03d6) (w 0x2741c0875300ee 0x17142dd86cb0d9e 0x2c8c1bc86bb163a 0x1c7a58ec6bd1656)) (q (w 0x30a2dbc5c30b6e 0x35a591c02d00f2 0xc4c0284b2b807e 0x11ba596c03f01ae) (w 0x2cbe2a784cb052e 0x19d2598cb1d0d85 0x171c1e7854f035e 0x59c2874b338d1a))) (q (q (w 0x9745994b3582de 0xa1a598cb311667 0x171c0c9c2810326 0x153c59cc3cf166f) (w 0x2cc434a822b0dd2 0xcc42844b1d963a 0x166400c8a189663 0xf3c03c86710186)) (q (w 0x112407f88009677 0xd3423887f8967b 0x1d0c2d1824b09ae 0x15841f48acd0a42) (w 0x904157800e8ff3 0x9062ca8ac70ae6 0x268416384ad1661 0xd444098638958f)))) (q (q (q (w 0xc3c566c3810df6 0xba414e4b3187d2 0x95403a87f2967f 0x4742b08b41844e) (w 0x2c742b0822714ae 0x1cc120866a9687 0x1a2c125826104ae 0x1bd42e38b3b0506)) (q (w 0x1a542a783cf0eba 0x1a5445e812f026a 0x1bd2120c493092a 0x27aa45ecb311386) (w 0x2bd2598c33507d2 0x15643ae88af07b2 0x2cc459dc6f5112a 0x1bac12086e9117a))) (q (q (w 0x153c24a84930de2 0x109c4fd878c8483 0x135c4da866a8f1b 0x19c403c85a500e6) (w 0x165c12585370aca 0x171c41c8b150b2a 0x153c1e7875d0dea 0x207414148398d2a)) (q (w 0x70441c84490fde 0x1a542e382410cf2 0x1ec458c8a92903b 0xf3c40e81c3061a) (w 0x906120854f0b8e 0x7ac0f6818f0e51 0x1d4c03b83530e86 0x270c37a83e90702)))))))) (q (q (q (q (q (q (q (w 0xc3612086e9013a 0x2c9a394c54f1675 0xf7440ecb1f1602 0xfa4186878c9073) (w 0x1b4412086e90e52 0x29a120cb1d1686 0x29e1c083ab0bc6 0x276a186c1cd03d5)) (q (w 0x135c125848f0a8e 0xe1403b8743053e 0x2b221d5c5610702 0x2143a7820d111e) (w 0x135c521889a8bc7 0x2144d78085134e 0x178c36f84950e53 0x20d405385f68bc7))) (q (q (w 0x8bc4ff811306a6 0x28a410586f7030e 0x6ba053c0850396 0x178a3c6c5c70d22) (w 0x1e322f1c473014e 0xd4c4ff478d879e 0x1c0448f8381106b 0x92c127878d0dae)) (q (w 0x153c04286770bc6 0x178e2398241014e 0x178c380c9c30dc5 0x178e1208473014e) (w 0x247c3c6ca8d00ed 0x1cc34b48bd8faa 0x178c05386ba935f 0x201a120c24108e6)))) (q (q (q (w 0x93c41a45e380e6 0x2144f6891f0702 0xfa404288bc900f 0x68455480d4906b) (w 0x164245ec3150626 0x153c50b45919626 0x39c08c84c8936b 0x340d687b0942f)) (q (w 0xdd427882b3126e 0x15d42b984870916 0x153c29b853f0a82 0xaca521c495079e) (w 0x122c243831b001e 0x15cc1ba80f1052e 0x153c29b85410aea 0x291a546c4930892))) (q (q (w 0x14fc2a1856510aa 0x2a3242ac5651222 0xce408b4911879e 0x133421e80c3006a) (w 0xdd24c1c3cf1306 0x153c2a08573126e 0x3c0098288948f 0xa6c14b8a8d85b6)) (q (w 0x4c14683749527 0xb6c007800b126e 0x39c09084c8926f 0x1bec18389168243) (w 0x95248bc38500ee 0x2b262b0822714ae 0x165434584cd1221 0x1ba41ee8911829a))))) (q (q (q (q (w 0x2c062a783791592 0x260c18c831f0909 0x1a2c549829b08c2 0xdd43c782f1073a) (w 0x165458a85410ae6 0x153c1bc83dd163e 0x64a230c5611602 0x260e34a822b07ba)) (q (w 0x9040358b0108c2 0x285c52144618a9e 0x1ba41ee8b050b2a 0x285e2a783791592) (w 0x1e3c1f08ab50739 0x1654523854110aa 0xf7409080dd0efe 0x1ac230854f06f2))) (q (q (w 0x118450b89830482 0x4862a7824100d6 0xf742ca854105a9 0x10642a7806b06f2) (w 0x6ba090c2410242 0x30c17985b304ce 0x89c063890a85ab 0xf7436186a1023a)) (q (w 0x171c120806b0dd2 0xbcc13340c78242 0x215452b8149114e 0xf741f4811d044e) (w 0x27c4b241498ac2 0xfa4230c6cb05e7 0x5262e2806b0292 0x25943c7809912e5)))) (q (q (q (w 0x1bc40358379073a 0xfa42e285c70292 0x31e0908241018e 0x5342ca82d51431) (w 0x1d0a090c3dd0b8e 0x245c03b8381031e 0x15cc1ad87ea8293 0x27fc105414d87ba)) (q (w 0x93c0e5808505ab 0xfa4403477f9452 0x1dfe036877e90ab 0x24461ee85c71221) (w 0x90406384730efd 0x1ac1bc8910922f 0x11cc42a49738a9e 0x290a42ac9730dae))) (q (q (w 0x132458285950232 0x1b5c4b9c3cf0b8a 0xde442a8495106a 0x1aec2a7869100d6) (w 0x31e12080c7122e 0x9d613a88090eb1 0x1bd2404c261035d 0x270c38f86b90242)) (q (w 0x904063806b0a9e 0x245e1158b3690ab 0xf7438f86b91222 0x21540fe854f1386) (w 0x904063806b06f2 0x24462b889b490ab 0x1ae40908973122d 0xf742a7806b06f2)))))) (q (q (q (q (q (w 0x486063824110aa 0x274c26383f9126d 0x15643aa89930806 0x16dc03581210ae2) (w 0x90442a83dd0a9e 0x244438f4121818e 0x31c42a85b70242 0x19844ef87dc8243)) (q (w 0x17442ed83810fa2 0xa4450a809b013e 0xe743c7836f069e 0x1b40358379066a) (w 0x11cc39c83dd0832 0x270c0908241018e 0xfe60c389fe8243 0xf742e28895164d))) (q (q (w 0x48406387350d72 0x82a201c1fd0a9e 0x72c2dbca2907f2 0x31c23986f5010a) (w 0x906201824100da 0x484120826501b5 0x48645e834481b7 0x31e06d80c70e01)) (q (w 0x293a06dc3510701 0x212c1bf424186a6 0x249a201c7430b52 0x153c41c47018c12) (w 0x1d562e286a10e6b 0x1a2a3eec29d13ad 0x152410c468b87ba 0xcbc0b048398a76)))) (q (q (q (w 0xb6c1ad854a82c3 0x1cf2425c0e901d6 0x15cc54948558a52 0x2c9a45ec963150a) (w 0x153c11584c904b6 0x45a488c68d079e 0x15041b64917867a 0x153c3468192924f)) (q (w 0xb6c40e4963879e 0xf1c1ec8a1092e7 0x13e40b143d9917a 0x14fc2ba87ef035a) (w 0x20720d6c4970982 0x28a227cc54f079e 0x14dc4da47ef91a6 0x7ca40ec22714ae))) (q (q (w 0x234e07280e90452 0xf3c2a7801d0fb9 0x6b60d688bc8fbb 0x1ef245ec9c30e3d) (w 0x1494359498383a2 0x135c4cf49938e7a 0x222e4458826933f 0x123a4e9c22915b1)) (q (w 0x48e27f8123055e 0x2c2a157ca9f0de1 0x1b8a27fc0e901ce 0x2a7c37a4a1594aa) (w 0x3f42a181f2942f 0x2a8a0f9c2290ee6 0x21444d88270496 0x150443187dc9487))))) (q (q (q (q (w 0x218e1e7854f0b2a 0xf7c00782db0519 0x275c1ae81570a82 0x10fa0abc3cf1526) (w 0x227a1efc337080a 0xf841c2489f8f26 0x181a4ebc0851486 0x8143a14a43849a)) (q (w 0x203442e87490e7a 0x291e36183790d9e 0x293e06386a90e69 0x1812523ca4703c6) (w 0x138c2fb89eb065e 0x1cf435b89e906a2 0x1b3c40682a50e92 0x78c527844506f2))) (q (q (w 0x27a64e18a470d86 0x27a64f486a50e69 0xece06783b301ad 0x1cd2523c18b0f01) (w 0x27a42448a4f8d22 0x27a42608b1e93d3 0x6ce0d9816293d3 0xbdc26881751165)) (q (w 0x5d62a787770eba 0x20ac3638489018d 0x1b2c2a785950aca 0xde40ba880d0d9e) (w 0x142a0bac9e907ba 0x2c6c45981a3133e 0x1c43bb875d0952 0x153c34686cb0d9e)))) (q (q (q (w 0x2bea17bc17513d2 0x1cf2268c82b0a42 0x27923aec82b0a42 0x1ac434283dd1012) (w 0x190c2d347778a9e 0x165425485650a1e 0xcd453f83b70b2e 0x27a43bb854f07d2)) (q (w 0x213a0bac2f702ea 0x5d436142f7946a 0x41c3f488a682eb 0x41e03d80c30ce2) (w 0x229a3bbc5c502e9 0x41a338c3dd0ce2 0xe0a083c3dd0a9e 0x63c27447e986a6))) (q (q (w 0x14843a188098b46 0x22ce1a7897a8e87 0x10640ba85c50d95 0x22a445986bc92f7) (w 0x29cc36380c711ce 0x16ec4bd8379101a 0x10641bc839d02ea 0x25ee1508acc9167)) (q (w 0x174a4cfc5c51379 0xa5415f4087810e 0x26f43148a26937b 0x10a415f82e3146b) (w 0x174c04387e894af 0xa9415f8293144e 0x1fa629f848e8527 0x176a542c2a513ad))))))) (q (q (q (q (q (q (w 0xa944ff4aa380da 0xa941498a56956b 0x1cd62e2873494af 0x1ae4371807b043d) (w 0xe140c38ab49593 0x2144f6891f0482 0x17141778120956b 0x4340d780510096)) (q (w 0x82c1258acf0072 0x2c8c0e58a290cae 0x2b241ee85e30382 0x2ad41f486b90d12) (w 0x22cc20c854f010a 0xdec23c41219386 0x89c3f04ab58a4a 0x11f2566c8950d12))) (q (q (w 0x11fa56ccab513aa 0x8a40ec4afb853e 0x2c1e0448b069603 0x31c37684d910e5) (w 0x2bbc193822911ee 0xe43ac805104fa 0x1bd433583e9159e 0x270c59185e30382)) (q (w 0x15fc34a867907ba 0x23de09088b30a9e 0x1e8c1138aed0d09 0x1e8e47b88b3044e) (w 0x134434488950fc1 0x22cc4e187a3044e 0x2b323d1c8f70242 0xcb61f083e9065a)))) (q (q (q (w 0x1e8c340822715d9 0x48445980c7065a 0x22cc47b81f711ee 0x17144b189e88243) (w 0xcdc4b941f78456 0x1ec4141819d0a36 0x153c3b981b10ae6 0xf3c0fb889f079e)) (q (w 0x12220d8c5c513d2 0x1a340d841f78b86 0x6c63bb8b050936 0x170c34689110f9d) (w 0x1ddc0fb81b10eee 0xcb609086c28363 0x1b144e187af0d9d 0x275c2f0449b8d96))) (q (q (w 0x16422e1c5c70afe 0xf8421e83271162 0x170c367875d09b2 0x1b2c15285c70936) (w 0x6c424e854f0d8e 0x171c244832d079e 0xd6c3f641b1865a 0x1c543d788bc8937)) (q (w 0x1d522c8c1210e36 0x1ae457745c38242 0x28a412587610bc3 0x285a3aac3cf0a9e) (w 0x70c3f747778d72 0x13e440e86948f47 0x1be44eb46958f46 0x1ec646986908f47))))) (q (q (q (q (w 0x153c0d8869509f2 0x1d5227cc5c50b86 0x16843a445c38b8e 0x21451485c30d6e) (w 0x2a7c3d786f08b87 0x1ebc35c4695942e 0x170c34a47558d62 0x1ebc36f45c38eaa)) (q (w 0x270c3aa8a15022a 0x4562c889c30b86 0x29643758085104d 0x1c8c39384d9054a) (w 0x45609089c3022a 0x7fa2c8c37b1499 0x6c20ffc9a70b3e 0x21b208ac4f9022a))) (q (q (w 0xd4c3ce44f982ce 0xa9434f8a768b3f 0xf3c0d684f28b87 0x22f20d6c5070c8e) (w 0x81423f44f38242 0x28b423f4647904e 0x6b62e281ac8d2b 0xf620f9c5c703e5)) (q (w 0x17140e1899f1392 0x16421ecc4970982 0x1364323807708ea 0x72c10589c30e3e) (w 0x130609080851452 0x2ad4152869510bd 0x89c27984d909a2 0xf6438d84c10dd2)))) (q (q (q (w 0x43409b43d98242 0x1f6c3be82a51496 0x1b5c07e88890452 0x484350857f07b2) (w 0x275c12585e087b3 0x270c3bb44c19452 0x4842a78a3d0982 0x209a260c3d9079e)) (q (w 0x28a4268c7490b42 0xaba279c2a5010a 0x29d408842af8d62 0x11fc28f85a5030e) (w 0x13cc15784d90d66 0x6b4152869f0982 0x7cc37141ad87b2 0xf641e7854f1386))) (q (q (w 0xabe0d88115035a 0x130604284d11135 0x13043d881f31611 0xf641e7854f054a) (w 0x6c408a82af035a 0x19441cb8110822b 0x14941a8847d07e6 0x6b6152874910be)) (q (w 0xc2c1f985d10c99 0x2624413838506a2 0x7ce34f82a5010a 0x209c26e84db0359) (w 0x1d8438b41ad854a 0x29a157c121022a 0x2a7c37643978efe 0x1b6a1cbc6a9072e)))))) (q (q (q (q (q (w 0xabc397839714aa 0x45409087170362 0x19c42a088d6822b 0x171408380c68363) (w 0x31a083c11502ea 0x41e08a81071602 0x4520bac97b0709 0x7dc08342af818e)) (q (w 0xf3c0d841f7855e 0x1ec0fb82af020e 0x9ec0634107855e 0x4843508107022a) (w 0x12241574107865a 0x1402083c1070b8e 0x1f408141158636 0x40e1cd838e80fb))) (q (q (w 0x13c443e412186b2 0x7de2e4843c8363 0x10e213dc533071d 0x12ea157c3fb0782) (w 0x6fc0b1432d85ca 0x14dc29e8856872f 0x14b429c87be87b3 0xf0e1e1843a87e7)) (q (w 0x134607480eb0a95 0x298a014c0290441 0x41c34e44dd8a5a 0x5361fd814c89e3) (w 0xf3c17888fb05b5 0x171c34e839b12aa 0x14061cd886289e7 0x41c0a684f3153d)))) (q (q (q (w 0xc6c0d044f39666 0xc4400782b48a67 0xb6c14489548a73 0xcfc4f9800f0026) (w 0xf0e1fb83c28b23 0x16a213dc52d04f5 0x126a2f0c3eb09be 0x234144449b8792)) (q (w 0x12ac5054647812a 0x9743b4464d8966 0x2ce2ba80b28ca3 0x1a5654983cd06d9) (w 0xe8c32089470701 0x137c0c78a310c06 0x1dac39f882b11fa 0x8223aac4b30ace))) (q (q (w 0x181c0e888d906fa 0x18dc55989b90c82 0xfbc1d089e30c72 0x12cc17385670eaa) (w 0xa2c146838e86fb 0x1d861f78a1e8eab 0x221a3b4c3b701bd 0xfa43ae43338666)) (q (w 0x15ac2b48a308ebb 0x1dfe53785088eef 0x1e7607380eb0915 0x10262078409152d) (w 0x13423e7c1070da9 0x10e23edc3590a9e 0xf441b647ed87a2 0xd441d0837e8fdf))))) (q (q (q (q (w 0xb7e17182de903b 0xfc23edc5710fb5 0x15dc425475f8ebe 0xdbc1db858c9097) (w 0x3ac0728a6490c7 0x816102874890fb 0x218e148845310c5 0x1f6a443c2a3057d)) (q (w 0xd7c16d47db8ab6 0x227e18287809113 0x156c18e83231405 0xc4415a432381ae) (w 0x26e44af88269167 0x22243e648bd89b2 0x24008848f0556 0x1f3607580e7001a))) (q (q (w 0x222607380e911f1 0x192a458c8b108dd 0x4400488d3844e 0x1d7435c48f7801a) (w 0x444ed88590cda 0x39c006800901d2 0x97447b88890d3a 0x222615083848ebb)) (q (w 0x24008875d0cd5 0x1bec31c475d801a 0xe1421182a10776 0x23de19a838106a2) (w 0x21447b81070d69 0x9342eb48f78eba 0x8242f68187119e 0x5b404e80f30416)))) (q (q (q (w 0x72c22686f70eda 0x256434845d78eba 0x259404f85d711f3 0x175e07280e90aa6) (w 0x1ee614f87b908dd 0x24462ff860d0349 0x14241908185147e 0x1ad434b84ab0a1e)) (q (w 0x194c19a854f0aae 0x251e00680090022 0x143c28481851221 0x18924afc4ab0486) (w 0x1ae447e887309c2 0x3bc4af86b50fb6 0x1a42439c6f70eda 0x251c04f887311ae))) (q (q (w 0x259421183b706b2 0x1d7419a85d70ca6 0x4400488f70cca 0xeec40145d7801a) (w 0x19842da86050aca 0x1aa427682650ab2 0x27741f0875d0526 0x6142eb830b09ae)) (q (w 0x12ac19a850f0a12 0xeec47442938b3a 0x147c4ad881a89db 0x167414984ed1006) (w 0x175c185832113ba 0xcd42878509030a 0x13b43e542938956 0xc844ee82930d72)))))))))) (q (q (q (q (q (w 0x14240c285d70616 0x194c25583350a1e 0x1ad400680090022 0x1e0451f88f88527) (w 0x39407485870776 0x21ce258881a89db 0x21cc2c4880b09d9 0x13442b285d7066a)) (q (w 0x44004866506b2 0x1ad41498553001a 0xc2c54988b089db 0x154c07580e505fa) (w 0x22444c182089163 0x162c25988cf013a 0x13b41dc89dd0852 0x1d7445885650b3a))) (q (q (w 0x156c1ac84d10aee 0x3400880090cca 0x175c35a82930aa6 0x74c35544ed866a) (w 0x274105820d0396 0x16741dc84290b16 0x156c1ac84d10aca 0x61428446ab8aa6)) (q (w 0x24d435588730a1e 0x1d7419a88b109da 0x15dc2ce86b50bae 0x19942ad835909a2) (w 0x154c00680110012 0x2a4c23744ed8526 0x54254803f08df 0x4420e80d70b0e)))) (q (q (q (w 0x3ac072800d0012 0x1d2a355c55307c2 0x15dc35584290ffe 0x1ffe2a984d10aca) (w 0x142427d84a908dd 0x217c26b86a908df 0x15041a7835b0b6a 0xe7404b80850ffe)) (q (w 0x3ac072800d0022 0xf840fe83350832 0x9941bc82930aa6 0x1ad43ae84ed0bae) (w 0xb4c166884a869f 0x39426b846e8fff 0x1aaa237c55301d6 0x262404b85210936))) (q (q (w 0x156433682a514ae 0x340048011069e 0xa4c35a81fd066a 0x13b4132875d06f2) (w 0x28c428440978bae 0x13643ba824d049e 0x3400480110cda 0x123a1a7c6b90d6a)) (q (w 0xb3428184d30f72 0x157c268857d05a6 0xfac3328359069e 0x25c35c83e507d2) (w 0x54c28382930aa6 0x39400680090022 0x57c0ac80eb01ce 0x25e2eb875d066a))))) (q (q (w 0x1e740a9c4930c95 0x141c2af87cd0f22 0x394597854f02b2 0xfa4332809701d6) (w 0x4400485d70d72 0x8bc2ff415f801a 0x1ec437b89a70c1a 0x127404f809d034a)) (q (w 0x12d425487d110fa 0x2614284819905ce 0x1d7419a85070a1a 0x113404b854f0afe) (w 0x13642eb83eb07ca 0x24008815f0cda 0xafc6b9001a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4612235509813964406802),(1,3285010),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,80274013601924),(14,1098999269854691461),(16,1035923583082487951),(18,138554573168781),(20,74356280566225577106915463),(21,891808944829415559),(33,9076838540038198648975),(35,139103322169477),(36,571993285661066193087746924678),(51,100067639189659),(55,3489832978),(56,1148557008569884834),(58,77682560532580239504883874),(59,572017632124526614),(62,1031425481885761669),(67,218258897035287),(75,138549404770401),(83,459414994439020564),(88,9224371956933029675195),(89,1139515171880190099),(99,139103724535895),(109,51683154124822),(110,16980517069),(111,120960709066933),(112,17114734737),(113,972895730301067399),(120,1040433780048076967),(121,160535408902181),(129,9076811516241478566086),(130,810742502202318980),(131,2072663),(132,1026919682362613892),(133,1026919682631049348),(136,161631833538599),(137,161635054764071),(138,1080995317645107374),(139,119860593524904),(144,1108009218291196102),(145,9076838540037728886919),(147,819750800968704134),(148,123314603001751481291939888),(152,7932928714643804070023),(160,572024229798355023),(162,1040449722765156487),(164,4685977453961893568534),(166,16980386011),(167,220455974060076),(169,8597223195766454009988),(171,77380587539285588571783374),(174,405366852517535765),(175,1144040210373156961),(176,55531847393350),(177,102266259734690),(186,508962289539014678),(196,30239925592079),(198,132506252148905),(201,9445872510600199209122),(204,56628540219439),(214,38085332745945021378117654),(215,77380587606836832323780753),(216,74357830281905344760897734),(217,8892168410377017901201),(222,132503634845858),(236,16980050101),(240,837769598330101906),(248,101167217803412),(249,567510184340676663),(251,1085491220154384592),(253,8523251547150365401238),(255,314470019054515717622022332438),(257,980481758603432138102689423374),(258,3800452665382124576807),(265,123709555400852),(266,1153054008040399010),(267,855785096552431766),(271,99517145038996),(282,441397847553171511),(285,990907379091939462),(286,105015844151461),(287,9076897086833086128283),(288,51682885427219),(298,140749770662050),(305,140200551743650),(307,105015642783906),(308,77078245444448234050519202),(309,1148517422460141730),(310,567488191758958631),(314,7674705823907699630222),(316,9445818456959310561485),(317,1103503968993730758),(319,91816603738182),(324,887298196832829572),(325,896305396087570564),(326,950348591616016516),(327,124804368744580),(334,125358017388676),(343,123709756735696),(345,117661570228358),(346,126457663250566),(348,68723436593188),(355,224306412503116),(357,923326993851793540),(359,77380144857966263972266129),(360,932334193106534532),(362,3763383516507131789330),(363,986377388634980484),(364,9076870068535266394247),(365,119860593524899),(367,6241755206),(376,140754468577477),(377,62128917299221),(379,4685972942113311342614),(380,74357830281905344559308966),(383,463924644199129120),(388,38387453479846891496267846),(390,32989308690452),(391,69826572378191),(400,68726255132717),(401,9408839394920540651670),(406,13429734148748914237484),(409,508967237811183693),(421,131956429430928),(422,1071984270166769830),(427,1751949738842415122),(430,16980312211),(432,69823657410009289765077124),(433,1126021967399051411),(439,120960776175764),(443,34088551882774),(446,314474553079804654985652396087),(456,999917878962077846),(459,8892168410377152118929),(466,441403896880578610),(467,432396696753373211),(469,571983915489803958286568579094),(473,120409275154574),(479,1463739704394113100),(481,9445872500154771898583),(485,139104597410011),(489,1153060607929024717),(490,8302030241950336450612),(492,16577446075),(495,1153054010859258063),(505,76171440408285519812329668),(508,56079321194514),(513,609136323133165828765366542398),(516,9408843898519966613556),(523,76775054650753708889129102),(547,213861857525859),(549,15436906723),(551,37782953708079925550268453),(554,123709823836368),(557,139103322169492),(560,1080956276055982101),(565,1062977070777794724),(567,631421661876693120517929836624),(568,1071984270166614182),(577,15101255888),(580,17181941941),(582,981897982156251301),(588,125357547167876),(589,2089179),(592,828759096983265374),(593,572013783833829438),(594,121503618965536),(595,67627347927078),(607,37480722248671019093557292),(608,572013783363928119),(612,77380587606848379209236642),(615,1153060607593390253),(616,1126035163149123747),(617,1135039063399170220),(618,1135037413527748780),(622,1103486374659940518),(632,16980295843),(633,16980385975),(634,9445881516150522241214),(635,1148553161084747938),(636,4685981960860659458085),(639,140199075274806),(640,1153060608130425047),(641,1144046262788145326),(642,1144045712428294318),(649,4685900884520817229842),(665,62569253824979094161637518),(668,1035947775090065607),(674,69218973049173059629457468),(704,563009333827764284),(712,76472860107361394892587153),(713,69825901322327),(715,140754468831452),(717,9408812373322977894598),(719,6308945939),(725,120960776290452),(726,9445881522749001294014),(728,1153061708313116862),(729,108313439240333),(731,30830818381368989336125458),(732,140204511772897),(737,56631426211894),(742,3186706),(743,122058542596243),(744,3219474),(745,3252242),(746,8191178623127905386646),(747,89617781760094),(748,3317778),(749,3350546),(750,8523251547150365327510),(752,572019281593229374),(753,1802387),(755,3318043),(757,3318049),(759,3219749),(760,3252517),(762,3350821),(764,3252519),(765,76471790025011701868167220),(767,216057927548972),(768,213861052039244),(769,217707194990636),(770,216060075294796),(771,222105241501740),(772,224854020571180),(773,572019281996005414),(777,3350833),(780,3350845),(781,3187007),(785,3350847),(786,558479892791279660),(788,3252549),(790,3187015),(792,3252551),(794,3320801288470640820242),(795,222657145061452),(796,217709342736460),(797,1787978535861379090),(798,1801489334743490578),(799,49483795292178),(800,218259904036963),(801,17180385329),(802,3318111),(803,7932987261437885997188),(805,92368775725188),(806,37783101318043168357629970),(808,968375087236792470),(809,1026900988382969956),(810,1134987379439861884),(811,1143994578694602878),(812,1080944183911415920),(818,963850593599782998),(821,819735405523927094),(822,1035908187637710950),(823,1008886589873487968),(824,1139548160786202772),(825,67623992074276),(829,12282306695),(833,1499283),(837,1153060608935755924),(839,1148550411231920273),(841,77380587593332631719485585),(842,604183958476455248320439894221),(843,810728206269186100),(844,105015575674934),(845,5839044627),(847,6912925715),(849,309516141911950649538514173973),(851,33539064520742),(854,459399050916364327),(855,73753072152123709762871444),(857,60480052543575),(859,60480052568151),(863,9003042556542897651821),(868,68725986926624),(873,8560329705973257527462),(878,508950742586228783),(882,76775645023141753464930473),(887,56631426015279),(891,32989040254996),(892,1035926876180766772),(893,218259367059478),(894,8855473082259450224692),(895,17181958328),(896,33854018585804027250196524),(897,563017031214809165),(898,563009333827960868),(902,508950742452011053),(908,62128782958640),(912,123709958054071),(916,8560329651539981877303),(920,454917444944371744),(921,572025878461669447),(922,16980517026),(926,56631157776466),(927,69827377741886),(928,95118830026900),(929,110621398472192531379150926),(930,1148541614803321040),(931,113260906021007),(932,56631157776406),(933,47832447057940),(934,1153061708313116883),(935,67624126308374),(936,1013432525396541492),(937,51682885394454),(938,609133602681357510002217107588),(939,69827377725500),(940,12819202210),(941,60480052568134),(942,89617781760054),(943,3542202753600629358668),(944,38386936975519726462230604),(945,140202833838296),(946,1148519072331514006),(947,1148519072331612183),(948,118210654806109),(949,69827377872990),(950,30240126828564),(951,9076811512942943682583),(952,17181425713),(953,1153060609606779061),(954,69827377872958),(955,4612240023311276949550),(956,139103321964720),(957,1026940575633997924),(958,102266461036706),(959,279807093676060184251115978796),(960,3320765255823988736044),(961,77078245471472032650027186),(962,134152768102547),(963,9408695262688423854230),(964,76473561164703732423573598),(965,140202833264782),(966,574473998380395573308752715798),(967,139102718148756),(968,1144046262788087982),(969,1153060609002799277),(970,977389431907557510),(971,1153018270153941102),(972,7010591510958125162646),(973,6375989316),(975,14429905077),(976,56631627382820),(977,633902377621428111828247306292),(978,69825498669118),(979,950360688727212182),(980,572019281996005438),(981,139104999973045),(982,122060488753294),(983,572019281996062807),(984,134151761322036),(985,968375085894385718),(986,74357940935341591244529842),(987,33854018585810625662386222),(989,9445881522749001547998),(990,31888924573714),(991,623995533130310267332200071364),(992,32989040255012),(993,563012082606768164),(994,572010484829143110),(995,16980336855),(996,34088551882790),(997,69827377856604),(998,626472017819391810482799739043),(999,139102583685172),(1000,62128917282848),(1001,1148555905367113890),(1002,572010484829044791),(1003,563017029805252677),(1004,68726724984891),(1005,140204712845475),(1006,9335079445721628950732),(1007,14765482124),(1008,104465954054289),(1009,77078097897519442973646995),(1010,237713202851774116047855476780),(1011,108312969494662),(1012,9261373541367915528358),(1013,1126021967399051474),(1014,123709958062288),(1015,1099002018633760964),(1016,572008833883758630),(1017,12349530288),(1018,12752191537),(1019,100616656568359),(1020,70126220757660545743331415),(1021,631424986976067842365536960592),(1022,30240126844950),(1023,1148553161286049955),(1024,1044961022799282309),(1025,563017031214735452),(1026,1148555359906676919),(1027,572013234078015543),(1028,906210496653181138927253831743),(1029,508966136889974829),(1030,1144031964371361887),(1031,1148553160883421371),(1032,8855446074958625775758),(1033,62129185644621),(1034,14765744276),(1035,1108009218291196054),(1036,563017031214342189),(1037,4649007398023202455628),(1038,51133398310982),(1039,896315842521899142),(1040,8302025743849005637831),(1041,486444288650280980),(1042,60480052420678),(1043,495452589698629654),(1044,563000534983155732),(1045,572024230469492830),(1046,631419243840446821342454792354),(1047,74357239914028594649227462),(1048,9076811514592278274246),(1049,47832447107091),(1050,8560329651540653170743),(1051,60480052568102),(1052,950363987329343654),(1053,38387490413869084560539692),(1054,55617339674526364237086783),(1055,13503584176538181550119),(1056,572024780225306694),(1057,140753663099042),(1058,1153045214162247888),(1059,9445818456959042117839),(1060,563017031214735420),(1062,140749837713553),(1063,51682885427238),(1064,56631627538470),(1065,131398552535110),(1066,56631157776435),(1067,137451705688242),(1068,1148519072331612326),(1069,14765482132),(1070,56631157776422),(1071,56630687973398),(1072,572025879736934494),(1073,65287455058441276850929701),(1074,1085495069048594558),(1075,60480052453414),(1076,8191178622027722571921),(1077,55617339886213690410459230),(1078,572019282331623472),(1079,9408965512751395758175),(1080,56631627399206),(1082,1148550411634221218),(1083,792725353370058887),(1084,8486258948470364364838),(1085,563012082741321764),(1086,129757943210147),(1087,77380661402821421431185430),(1088,102266460979345),(1089,26642669591),(1090,12349472831),(1091,56630218186820),(1092,51682885623830),(1093,633902376145341804362129260566),(1094,14429888659),(1095,47832917008403),(1096,4161200147),(1097,17114833111),(1098,12818825270),(1099,134152700993700),(1100,140749300924578),(1101,47833453936695),(1102,104466155225230),(1103,28715308972093318854197292),(1104,999903580948406407),(1105,558497487125069900),(1106,558498586838024268),(1107,16980590828),(1108,139102718148789),(1109,69822679752751),(1110,1144034165945630846),(1111,1148557009710989502),(1113,126457864577158),(1114,999917327528108167),(1115,96768634265742),(1116,96768634265735),(1117,9076838537839242788999),(1118,3732416503301393357200823033716806),(1119,572019282331623504),(1120,563012082607079492),(1121,132506252140713),(1122,572025879736918076),(1123,274751466596843564),(1124,4612172457768168833068),(1125,9298240000217834774704),(1126,27203708975711765798486060),(1127,567488191758975020),(1128,62129789739056),(1129,833266546176475268),(1130,5152356035465265054677792481231003),(1132,563003834994483255),(1133,68725651243067),(1134,9408965508355497582782),(1135,1099003668169400488),(1136,69827176046639),(1137,69825296998447),(1138,17114734768),(1139,1499317),(1141,30239858483222),(1142,68725651152941),(1143,59380540940324),(1144,131407076188294),(1145,77380661380308928101482672),(1146,59380540940356),(1149,1153045214430691535),(1150,69825297080375),(1151,141295700902000),(1152,55617340012335922936791142),(1153,9445881516150925017278),(1154,1098999269787467924),(1155,572024229395554336),(1156,1153054010859307213),(1157,100616656699542),(1158,1098999269451923637),(1159,53332421533776),(1160,31889125916716),(1161,972895727079120967),(1162,9408965512754819219646),(1163,8892344073304957108392),(1164,139649856028784),(1165,1148555360443703518),(1166,69826370846779),(1167,423386197419933718),(1168,1085481321462112396),(1169,1085494518219399313),(1170,33853944789827131569438764),(1171,1130537661654302916),(1172,981902380337037398),(1173,1108007568553853078),(1174,76473561164703735578198178),(1175,140753663148177),(1176,936845489248256133),(1177,9003038047446651535492),(1178,62127776063527),(1179,73752887702701769827647636),(1180,1824027674583752780),(1181,1783495277937418316),(1182,1148536114828992690),(1183,563012082606932016),(1184,77078245480477032680317118),(1185,1080987069898653895),(1186,9002839869819178000532),(1188,11732701256757736349750),(1189,9076770979996205965510),(1190,120960037585041),(1191,1085481871150817420),(1192,96766755176583),(1193,1144046262788169902),(1194,139103322169540),(1195,59928753053766),(1196,134152566751396),(1197,68726255534157),(1198,1130507972356915350),(1199,37783101282025366991839276),(1200,995409876858577038),(1202,62128917299232),(1203,62129319985231),(1204,56630687957060),(1205,140203907252276),(1206,73753367372096930460377261),(1207,62128917299292),(1208,9003096605238333579428),(1210,100616589467780),(1211,1108004270018969750),(1212,5152356035465265054677792212811931),(1214,1148544910854865065),(1215,423387848835186764),(1216,855786196131135633),(1218,307043285955912527111399260236),(1219,1801492083522560018),(1220,47834259308599),(1221,131404458352765),(1222,9003051565391419875492),(1223,1040455223477985427),(1224,9445818456959444811921),(1225,60480052510807),(1226,1013431976714764369),(1227,8523368657784919343254),(1228,125906229469332),(1229,269891784748449259397413380114),(1230,1153061708313141438),(1232,69826371084375),(1233,1139534415280095380),(1234,1098997070428741780),(1235,572017629976780822),(1236,9076798002144061571207),(1237,508967235126427693),(1238,9076770979996205637767),(1239,810729855536627764),(1240,74357129229057803783684231),(1241,101166882324642),(1242,17181942010),(1243,1130525566757953671),(1244,572025879736934462),(1245,140202833838288),(1246,1459221260218761286),(1247,38386900045993434027507756),(1248,563000534983155748),(1249,2089213),(1250,114362968047761),(1251,132504909906065),(1253,1139544860640559300),(1254,609136020754362200886062203014),(1255,563003286044237904),(1256,7932955736241568268438),(1257,135805055443113),(1258,13503584177088541343783),(1259,9445881440274957778999),(1260,9076626847213796294806),(1261,8523251547150365376678),(1262,68726725271643),(1263,1837528577726980174),(1264,9408924972660920205478),(1265,38386715538020300621275180),(1266,9445872502353861918882),(1267,161635658809383),(1269,53332622835735),(1270,51682885484599),(1271,92368977051780),(1272,563017029805056045),(1274,563000534513369133),(1275,131957436235919),(1276,140202833543351),(1277,53332622811168),(1278,563003835598651442),(1279,56078180343826),(1280,563012082607030308),(1282,490925348289396781),(1283,572025879535558743),(1284,2400274),(1285,3689619059859966492690),(1286,9076798001593970114583),(1287,261238468288806951),(1288,1008926177124515936),(1289,49483258363922),(1292,1130537661654139028),(1293,495452587550883862),(1294,572013781216305199),(1295,432396697558696012),(1296,572024230469533775),(1297,27448238103),(1298,8560329705974398263431),(1299,1783478785128718412),(1300,47832917008437),(1301,74357719596934552016576681),(1303,572025878663061566),(1304,37783101318059662709833774),(1305,1837538475210555468),(1306,30226724586605827746005062),(1307,891803995751981191),(1308,1148555359906676951),(1309,69825297096763),(1311,68726724976693),(1312,9445881521099398504638),(1313,14905541203348301398060),(1314,27203708975711765798461486),(1315,33551012259561783586816039),(1316,391851654179504150),(1319,1153060609002471476),(1320,62129789599789),(1321,140752589668560),(1322,139103321890985),(1325,1153061709118423223),(1326,51683154124870),(1327,55531914371117),(1328,118209849516198),(1331,450391851661623333),(1332,135802035544228),(1333,201764276387884),(1334,38085295888475773427105836),(1335,34156250045217882449068076),(1336,69827377856572),(1337,508963389252026455),(1340,2576175538225075449395465706487852),(1341,27203708975712865511391276),(1342,572010485164728400),(1343,572019281593335895),(1344,34156176249234388490338350),(1345,126457663250575),(1346,1153061699252314167),(1347,9003096605238333579460),(1348,132506252148898),(1349,261237918532993045),(1350,981897982156251268),(1351,855785096552431751),(1352,68726724984883),(1353,125908712800453),(1354,17114734761),(1355,981897982156111924),(1356,73753367372096930460311721),(1357,9003096601389706879145),(1358,990887587077177492),(1360,161635054903335),(1361,27447959573),(1362,1040457421158785193),(1363,96768768483468),(1364,95669055668379),(1365,990887586405974161),(1366,1324114371378864147),(1367,140749837770914),(1368,122060489080982),(1369,572024230469156911),(1370,495452590235639891),(1371,572024230469533743),(1372,283758665985802284),(1373,162184005533772),(1374,1315106070330753044),(1375,1153054008510202018),(1376,490925898380771374),(1377,4095668111361614233652),(1378,990900231460782224),(1379,123315119582654135857242190),(1380,139649319157812),(1381,698225386013423068555558158355),(1383,95119098388615),(1384,508963389318815791),(1385,508962838354911250),(1386,8597119588787312271502),(1387,1153060607929073880),(1388,60814736668099663551592576886139109446),(1389,9408915964910768808070),(1390,38083487882363923601915926),(1391,311987186287242951571613777942),(1392,120960977109132),(1393,1328615222764298316),(1394,4649142491166938669102),(1395,567488191758975013),(1396,3800434650984487641106),(1397,114363102265489),(1400,558479892791279653),(1401,558480992504234021),(1402,1148540514217672758),(1403,1153045214430617799),(1404,117661570228367),(1405,109408789782566),(1406,8818399452329718177942),(1407,95118829977747),(1409,631419546256495266526410383522),(1411,1144014920800567422),(1414,77380587593332631719747760),(1415,1153060609606975707),(1416,130303738986644),(1419,29139474219027),(1421,139103053660328),(1423,17181941996),(1424,990910678431998085),(1425,14765138053),(1426,140753663148207),(1428,1107986675685154966),(1429,999912929481638033),(1430,932349588282720401),(1434,62127776047141),(1436,1139544861244326050),(1438,1044962122512277637),(1439,125358352932996),(1440,1107986124989841570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2626589,get4 s2626589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2626589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2472149c7db09e1 0x142454082d3849a 0x19b422284d915a2 0xfac1f2875d066a) (w 0xa4c0af86530d72 0x2400885d7012e 0x93c540434f801a 0x12d62d28509049a)) (q (w 0x1ec42fe81130f91 0x121c16e849f1272 0x135c27085a10f9a 0xcd407580e7096a) (w 0x194c1f583e50eba 0x13442b2847302be 0x19941ac834f0abe 0x141c14986b907d2))) (q (q (w 0x3400880090bae 0x1a5a04bc0970a9e 0x22cc422415f86ee 0xbac21d4293871e) (w 0x12d61e0843a869f 0x394074855712b1 0x13b603685d889a3 0x56428386e50c95)) (q (w 0x3400880090cd6 0xa9411388bc82b3 0x19ac0ac866d093a 0x1a94254887d06fa) (w 0x141c424858b0b12 0x1ad435c856701ce 0x340088009020e 0x97446989da82b3)))) (q (q (q (w 0x4400480e701d2 0x168438140e9801a 0x28a41278807137e 0x1ae42b380e90cd6) (w 0x1a5c0ac8243048a 0x3408386b509a2 0x3a635480090022 0x1c0c4df818710cd)) (q (w 0x13c626c89b910c2 0x564122824301d2 0x134434b86b90ace 0x4400481070d6a) (w 0x13fc32540e9801a 0x4400682a513ae 0x1a8407485c10012 0x2bdc1594159812e))) (q (q (w 0x154c3ff846e89ff 0x1ad428484ab0d4a 0x13fc24784d7020e 0x15641bc85c107a2) (w 0x25c35081590d52 0x39c07580e9001a 0xc9c2038a5281d7 0x1a8407485c101d6)) (q (w 0xf0416d40e9812e 0x156c14940eb879a 0x1d8a0acc5c107fe 0xe6c0ac82ab01d6) (w 0x156c1ff812106b2 0x4400480e90cca 0x3ae04b86a1001a 0x48454985370fd5))))) (q (q (q (q (w 0xafc00a829f0672 0x10042a9836d0522 0xc9c1e883590736 0x2407486650906) (w 0x25c350800d0022 0x194c4af884882b3 0xc9c2b3881902b2 0x1ae404b86a10906)) (q (w 0x3a433284d10d2e 0x3ac00680110012 0xa4e226850081d7 0x171c14981590d49) (w 0x25c35080eb0d6a 0x4400480e90cca 0x9741104097801a 0x1eca074c5630126))) (q (q (w 0x28403f868d044e 0x4400680090cd6 0x566049886881d7 0x1364086848f0cd9) (w 0x19ac4d3820d09ae 0xa3c1cc807f0126 0xa4e04b828d0516 0xa4c4dc855f0cd9)) (q (w 0x1346258858688df 0x16a433684d71455 0x25c145828f0f52 0x5ae0b5891089ff) (w 0x140619a88d10a12 0x175e336857d89b2 0x158c335824f049a 0xe6c50846a18abe)))) (q (q (q (w 0xb2c16b82d10d42 0x1fbc50846a1812e 0xb4414682890bae 0x93429682cb05ae) (w 0x158c335855f049e 0x4822ebc0970d42 0x15f4350ca110802 0xb2c16b82d10516)) (q (w 0x93c12685d7012e 0xb4414586a08d4b 0x175c04b82cb05ae 0x12140cd85028d43) (w 0x46424f419b8916 0x16742eb819b02a6 0xa3c04b828b05a2 0x4b413e46a98a0e))) (q (q (w 0x66c1258127025e 0xa2c168859d0bae 0x1aa4283828f012e 0x66c0a9849e824f) (w 0xa2c168859d0bae 0x4b6283828f012e 0x1e62093c127023a 0x92c09682270126)) (q (w 0xa2c093848f0a06 0xb442ce828f0bae 0x1a82096c507012e 0x140c0bf84d70a02) (w 0x175c1268127091e 0x25c14582d10b3a 0x4b43358507051e 0x4b6352866a824f)))))) (q (q (q (q (q (w 0xe6404981270cda 0x25c2eb828d0516 0x24c485864a825f 0xf84305810d025a) (w 0x49e093866d025e 0xa4a096c6bf0ef5 0x11ba097c66d0abe 0x49c32a873f07c2)) (q (w 0x169c1f0829282a7 0x1eac09385370aca 0x1364097446f82a6 0x49c2d385a507c2) (w 0x3b454088ee825f 0x8a44e98a690ca6 0x81c336810f0c96 0x1e7c149866b0abe))) (q (q (w 0x49c3d285e107c2 0x2844097856f0a46 0xb5c16882cb08de 0x1fc4335446f812e) (w 0x123c2a5810d03aa 0x16a433684d70abe 0x4bc2b2846f0f52 0x49c146828b051e)) (q (w 0x4be04b81530aa2 0x24741cd857d1421 0x1fc1c8851f15a2 0x19ac2d285230412) (w 0x1ea41f0828b0ac6 0xb5c16882cb09b2 0x49c2af866d012e 0x11be26688a682a7)))) (q (q (q (w 0x97410785dd093e 0x1f2433584ff0126 0x152c242848f021a 0x1a5c2b2866d09ae) (w 0x4bc2d387a90b52 0xf8439f86550a9e 0xa34145828f0a0e 0xa4c04b812702a6)) (q (w 0x195a093c12702a6 0xdd2097c1270826 0xa341448553094a 0x1fc050806b012e) (w 0xa34145812f0732 0x49c32b855b012e 0x1ec10f864a82a7 0x2b9c37b420f812e))) (q (q (w 0x82c0c3809f0eda 0x83c34b81cb06ee 0x1fc0a980930cd6 0xa34145812f0732) (w 0x49c32b855b012e 0x170409a828282a7 0x170437f82650c96 0xb4416581531422)) (q (w 0x49c32b809705ae 0x4d444987be826b 0x54c50885b90a5e 0xb44144828f0a0e) (w 0x156c04b82cb05ae 0x40a09ac1270cae 0x25c146828b025e 0x40e09386570ab6))))) (q (q (q (q (w 0x21243b488cf02bd 0x16d433585651006 0x61419082650126 0xcd4284850f09ae) (w 0x40c508807f0512 0xe6444986550956 0x4bc2ad828d0516 0xb5c16881270cae)) (q (w 0x4d432980970596 0x91407786728207 0xedc48641279032 0x4d60ea8782825f) (w 0x5402981c10c95 0xe741b68373016e 0xa341448507068a 0x25c16582d10206))) (q (q (w 0x19ac54280a6816f 0x54e32585c104aa 0x21242c480ed0259 0x1364359412d83de) (w 0x140c12d827c82bf 0x4742b0848f00ea 0x29c3358255044e 0xa2c14785070cda)) (q (w 0x40c49481530c96 0x25c16b82cb05a2 0x2064096824309e2 0x1ac0a986570ace) (w 0xa2414783d106ea 0x24a40838655051a 0xb5c16582d10206 0x85a096c0b7012e)))) (q (q (q (w 0x434125866b044a 0x11fc4dc84c100fe 0x13644158ab510be 0x41c32a8567054a) (w 0xb2c16881031252 0x200a0a9c09705ae 0x2a94329812f825e 0xa242b381530cda)) (q (w 0x24a40838655051a 0xb5c16582d10206 0xa340974153812e 0x40c49481070caa) (w 0x194c16b82cb05a2 0x4be04b8289154a 0x61c1508abb0225 0x2143a789890416))) (q (q (w 0x15a409a895b0cd6 0x148c2b2851f0a42 0x19b45528653025e 0x19541468289051e) (w 0xb440818929020e 0x195c04b82d70596 0x7ca097c64b02a6 0x1d9c0d641358832)) (q (w 0xb2c16881031252 0x19ac32b809705ae 0x4d433581d5044a 0x4b434b8153025e) (w 0xb4408189290c96 0x106404b82d70596 0x1a7c3de40b7816e 0x61c30185f90226))))))) (q (q (q (q (q (q (w 0x2140e58a290416 0x194c2558a3f024e 0x2dc2ab86970aa6 0x40c49481070caa) (w 0x25c16b82cb05a2 0x4be22285c2825b 0x123c242811d093d 0x54e08e864a826b)) (q (w 0x6b61a889dd06fd 0x141c0bf897d0a05 0x54c245849f1222 0x19b409a84d70a16) (w 0x28fc096866b025e 0x1a5c32984ab024e 0x14b429a85570aa6 0xa2c1478507016e))) (q (q (w 0x40c49481070caa 0x25c16b82cb05a2 0x23b40c288c8816f 0x40e2c185090a1e) (w 0x26a2096c3fd1351 0x14841c1413587ee 0x83e03685d082a7 0x8964478a2900dd)) (q (w 0x96e19c833f1159 0xa4e5568ae30481 0xdca0d8c2ab0361 0x7c59042cb8d5e) (w 0x14c18b804a894b 0x13fe1f3838489e3 0x2b3c32b807315fd 0x154603689fe8a03)))) (q (q (q (w 0x160e04580910cad 0x16a64ec81db02c5 0x27422dcc0730cad 0x5cc0bb8877112a) (w 0x1bd404a801b020a 0x1b8c03580ed0eda 0x4141138130820b 0x3b43b686f50d12)) (q (w 0x6c32b86e300d6 0x1ac37181ed0392 0x41603d807301da 0xe541d683191525) (w 0x4c62af835906c2 0x157c242831f071d 0xdcc00f858282e7 0x175e2a9810506b2))) (q (q (w 0x177628389190a2d 0x19ce18d831f0721 0x1a86344833b0bb9 0x1a9615f89130845) (w 0x177433983c90919 0x1a9419383350e72 0xedc2328291134a 0xdcc1b885d70596)) (q (w 0xb2e2a9810506b2 0xdc416583d10e3d 0xb2e082855306b2 0xcbc1cf80551425) (w 0xafc24686570652 0xe6414f82ab0562 0x175e00f82910abe 0x1774282819f00a1))))) (q (q (q (q (w 0xcd43678739038a 0x1a2414f82bf064e 0x26c351419f8e3e 0x1b8c0e5876d0f82) (w 0x1cbc07686cf01fa 0x67c1cc85630dea 0x175c23282910e76 0xb2c1cd871f052e)) (q (w 0x14cc1cc419f86b2 0x14dc54980410356 0x92c08683cb125a 0x26c1bb820b114e) (w 0xd6435c81cb0eda 0xe7c55d40418aa6 0x11fc246817f0222 0x145c26b831b0a0a))) (q (q (w 0xcd41978739038a 0xa7c15f83270652 0xa4437a85630732 0x1b8c02086cf0e5e) (w 0x67c36780fd01f2 0x1a241b2846501da 0xe6c38f82970bae 0x2a4a020c3590596)) (q (w 0x154c2cc85730822 0x446165836508ca 0x1a820cfc1c50d9d 0x102c24643cb863e) (w 0x9544bc43cb8796 0x172c36780bd1332 0x119422f86b90796 0xd6402083890222)))) (q (q (q (w 0xa5c1cd81050aa6 0x1a2020c2cb06ca 0x1a61b180af0a86 0x1d640e38b2d1159) (w 0x2be35c86890792 0x2ba088c06d0ba5 0x154c48286cf01f2 0x24141ed8041020a)) (q (w 0x2be02081050aa6 0xfc188827501ad 0xfcc456884d0732 0xf741ed83c90b96) (w 0xcd4211868907c2 0x24141db80af0e72 0x154c1ac86b90082 0xb2c1cd871f020a))) (q (q (w 0x1d6407c86ce8083 0x22b4208803f01ae 0x1ae434483db0792 0x154c0208463120a) (w 0x3fc3674041820a 0x2a020c0410b06 0x2be1ed83c909e2 0x9d61ed83c90015)) (q (w 0xb2e2af82ab105d 0x12941e683c10015 0xe263d0872e86c7 0xa741b582f50185) (w 0xdae00f83591266 0xcd439c819f00a5 0x67e344829f057e 0x14c09981c50335)))))) (q (q (q (q (q (w 0x1a24397855f033e 0x3b422c8443088a 0xbd4174871f0522 0xdac1cd829d0592) (w 0x1c9a099c01f0e4e 0xac42dc419b8712 0x3b40cd855f072a 0xda400f829106b2)) (q (w 0x160c02086cf0266 0x280439d401f803e 0xdcc1db854f0267 0x1cea0cfc73906de) (w 0x272a1b5c73910f6 0xf7409943898a9e 0x3b41b683b70e72 0x1ac411413386b2))) (q (q (w 0x1b8c39d84ab033e 0x1ce409985570a9e 0x29b2099c35901da 0x111423e875b0316) (w 0xbf414f82ab0e5e 0x67c208827a833f 0x90c1ed83c9115a 0x1c1437184b91382)) (q (w 0xdbc1b983b70aae 0x141c1ac80ed020a 0x104393801f0266 0x4ce1e68278820b) (w 0xd6408283890e75 0xee425e4105803e 0x1404085419f92ca 0x9e656481e30d12)))) (q (q (q (w 0x99c0ed879902c5 0x1ae413c80f713b2 0x1b3c04982270ac6 0xe8c21242798082) (w 0x67c2124389930e 0x277c15e8428833f 0x174c2ed8639033e 0x1b4564419f85fe)) (q (w 0x67c04080a10797 0x1114477819b0e62 0xe6c38f80ed08e6 0x1043678727020a) (w 0x66e32f82790dea 0x1f020cfc38913f9 0x153c371873b0b0a 0x10a41db89050aae))) (q (q (w 0xe2622b8459057a 0x82c0c383cb13fd 0x1ac1c48527088a 0x7b456443cb8142) (w 0xf2c10080ed0136 0xe6c38f80ed0e4e 0x7c08282790dea 0x67a100c0410d9e)) (q (w 0x69c27384bd0406 0xca419a8639006e 0x198c32e860f0bbe 0x51440f86e2806f) (w 0xf84344876d0732 0xdc213809b0712 0xde407686b908ae 0x1fc1cd871f06b2))))) (q (q (q (q (w 0x1cbc2af80031106 0x80444885d90336 0x7c08282790dea 0xde02087270d9e) (w 0x4fc3b682290dc5 0x1ce424a81c30136 0x27fc0c0818b11a2 0xdc2938207021a)) (q (w 0x1cbc1cd871f01da 0x80444885d90336 0x1b3c08282790dea 0xb0c1fa89fa806f) (w 0x220c32780370582 0x4141cd871f06f2 0xe2201bc2790dea 0x824050852700d6))) (q (q (w 0x1c7c0768201006e 0x7c39381050736 0xde13c86f50082 0x1b4371822904f9) (w 0x824105824b13fe 0x1a2429384450382 0x516050806b0712 0x1db437182290fc1)) (q (w 0x5143ac809b0d12 0x1ae40b280ed0286 0x1cec1ee80c2828b 0x1f040858245002e) (w 0x3b435c8ac9043e 0x51401b418182ca 0x1c9c082839b0e3e 0x1bd402086cf003e)))) (q (q (q (w 0x604136401f84f2 0x1ac04c82090416 0x2b243b681cb0f82 0x10436780ed003e) (w 0xdda00fc2790dea 0x46c32b40378496 0x112436940418f0a 0x3de07b86ce820b)) (q (w 0x181c055817f02c6 0x5c00d85d90172 0x9140e681cf0d72 0x41c39d81ed03de) (w 0x2c1c38986e301da 0xf445628374828b 0x70c03a85cb0a76 0x95413e81c10256))) (q (q (w 0x1ef203ac22704ce 0x90c07b816302fe 0xedc05589c1048a 0x2c1c00b80c30172) (w 0x1ae40a2806b00da 0x1c4c083873b01da 0x3de00f88e70dc6 0x7f40e1889504f9)) (q (w 0x172c557412b844e 0x51611386b90832 0x5dc085855300e9 0x1c9a00bc0c3002e) (w 0x240413380f906d6 0x195c0e4811b042e 0x1ac00d807303da 0x51438f83d1002e)))))))) (q (q (q (q (q (q (q (w 0x41c37186b90256 0x1b3c11380ed0e26 0x99c0208216802f 0x88c36780f501f6) (w 0x1ae407b80170aae 0x6a44a24017803e 0x8a42ab827d00f6 0x10607a86b90eb2)) (q (w 0x82c3e0818715c9 0x10437181cb1452 0x214083873b01da 0x5c37a801f0e26) (w 0x2b7410440178d9e 0x1062058a92803f 0x7ba03ac3c906e1 0x23ca07bc16902ce))) (q (q (w 0xbac54b40fb8b7a 0x2a5a085c3ad0626 0x2c32095c33f0672 0x22c3aa41458682) (w 0x1e5a0bbc3610122 0x1b8428d818189ae 0x1aec0e183790f9e 0x67e1a186768337)) (q (w 0x26e436d419b8336 0x69e1bc87cf0dc2 0x286c1bd847503fd 0x1b4404284c100ee) (w 0x92c14081ff844e 0x66c36f86fd034e 0x22f20cdc6bb0db6 0x19da0d3c47f021a)))) (q (q (q (w 0x7fc2d2824b0fc2 0x1f3c37085670db6 0x66c2e486fd06f2 0xc74541419b8d76) (w 0x21b40b388ee83ff 0xac40714167895e 0x80e20984f68403 0x87e126824f118d)) (q (w 0x35213cc3350a11 0x2b454b42c1815a 0x8fe11f88d48587 0xc4e2a98695152d) (w 0x18c1c983b10a95 0x1942a5405f80be 0xdc41b983af0262 0x157c2a9835900be))) (q (q (w 0x157c0d8405f8892 0x2a4c2618a8680c7 0x6c61e48a968263 0xd94549840b00d1) (w 0xdd2034c35906d2 0x159c2c383b700e6 0x17ec23386e10952 0x1f8c58143618aa6)) (q (w 0x1e003805e86d3 0x152c281815b03c1 0xec4204848f01c6 0xd644d689a90562) (w 0x72071c2cd0abe 0x1c07186970792 0x11242a983590d22 0x2a4c1ed836c800f))))) (q (q (q (q (w 0x154c1ac8007152e 0x1c155894a800f 0x140a003c55f06b2 0x121408c831f0826) (w 0x11242af83870916 0x1ed454b40e38926 0x3c44de81df05ba 0x135c2e684870c4e)) (q (w 0x1b7c19a844d0a12 0x263407c829f00aa 0xaac03484670952 0x22c1ac855f0732) (w 0x1a5c1cd86d701c6 0x11240038a25167a 0x1e35d84930aa6 0x11341b0808b00d1))) (q (q (w 0x1b8c031850708e6 0x1a5c1ac855f06d2 0x124454c8a25167a 0x1a4422480070aa6) (w 0x17c549836080d3 0x141c239844d00d2 0x157c1b486e300c6 0x289459e869706b2)) (q (w 0x1c2a984911532 0x1e35d86910892 0x17e04985630731 0x13c2034c09301a5) (w 0xb440e080e3805a 0xe64048808b0d76 0xd144a1834b06b2 0x157c175810b0d22)))) (q (q (q (w 0xd6416583d481e3 0x3c617580f1085e 0x35444080b509e1 0x156418fc265101e) (w 0x29fc18a83170dc6 0xf4436b83450696 0xedc34880f10daa 0x3c636f82eb0216)) (q (w 0x19da1b0c8810095 0xbac0d880f10676 0x19dc19d81b081e3 0x1d342cd41b185d6) (w 0x26e4321850c86d3 0xc541b486e30dfa 0x10cc1e28a970a72 0x1b7c175810b064e))) (q (q (w 0x1b8407886db0362 0x5c410f436987ba 0x22fc4dc86d106d7 0xe3c37185630eae) (w 0xd144a183590b36 0x42c1db832706d2 0x1b6c0d886df05d6 0xda61ee86e101e2)) (q (w 0x1d5c45f836b1371 0x1b8c2ad831e86d7 0xd6402f86d106d6 0xd144a18315062e) (w 0x1b7c1b4842f0696 0xedc19386910362 0xf7437082eb0216 0x19da078c0f10db6)))))) (q (q (q (q (q (w 0x2ac05a869106c2 0x2a5c18b826501aa 0x42e175810b0792 0x1b8c53e83d10dad) (w 0xc9c07886d50216 0x111446040f1876e 0x102c2088a968217 0xbae04586968363)) (q (w 0x16ec2ad80710b59 0x1524108839880e3 0xc5e0e882388423 0x18a18fc4e10c0d) (w 0x20242d340638922 0x168c18382be86c3 0xafa183c3eb0652 0xca421143698552))) (q (q (w 0x2b0c3b5436b87d6 0x1cfc3ab822f0b0e 0x3c421d43878ace 0x15c31a4389887e) (w 0x171452740578752 0xccc16987808753 0x1364222816715a2 0x24413288a0875b)) (q (w 0x265a1d7c6770826 0xd0402843b18562 0x43430586df0382 0x1b6c33b8039146e) (w 0xe441d883e10362 0xf2e35d83590122 0xd0454b81b10f59 0xab40e1867700a2)))) (q (q (q (w 0x15f21eac0270046 0x1b4423f82d3126a 0x1b7c37e83350cf6 0xac436d829f07aa) (w 0x23410e43d58d76 0xb3a0eec56303ba 0xe22167c1c70b92 0x14a1c4c3ff0b82)) (q (w 0x1e44d743f3838e 0xffe1ed81b087eb 0x1b7a175c09105d5 0x14c35d8335038a) (w 0xe5414f82bf0813 0xbd414c867705d6 0xdbc148852d05d2 0x6c41ac83710dae))) (q (q (w 0x1b821cac3ff0802 0xf5415a43ff87ba 0x145c17586730722 0x10be36b81c5092e) (w 0x12c41f2818314f5 0x1bf443088d11372 0x12a40b8842f0dbe 0x19dc1ff87570f96)) (q (w 0xa6c36d836b0d76 0x1b5c07883b7000e 0x19dc00c83f2800f 0x159c40186df053a) (w 0x3c400383ff0db2 0x1022003c395076e 0x6415f8677064e 0x9ec1c9829f05d6))))) (q (q (q (q (w 0xa4400383710a5a 0x1e1ca86d706b2 0x82410681d1148d 0xe1c1f289e30eea) (w 0x24c368838707d6 0x1f2c03f8171096e 0xe4c37086d90eae 0x14b42a78553076e)) (q (w 0x1b5c003837306de 0x1692003c39506b2 0xf4400343738dde 0xa7c4ca82be87e7) (w 0xdc41b7827b0522 0xe541ac800707e6 0xdbc14c82ea800f 0x26941ca852d0726))) (q (q (w 0x1c1ed8359000e 0xfd41ea83ca800f 0x18844a44395800e 0xe5436b43cb8c6e) (w 0x25541748482872b 0x172409943d5872a 0x259c1d0875e8267 0x4cc36f88611006)) (q (w 0x111420c82dd06f2 0x159c36c83b10db6 0xe5418983d50dc2 0xfd416683590592) (w 0x2441fa42cd800e 0x1faa166c007059a 0xab454b83138792 0x6c40488391136e)))) (q (q (q (w 0xb34003835907ea 0xa7c0488390800f 0x2aa406842cd857e 0x24401c8acf0056) (w 0x14b43ca89048057 0xd6400386910732 0x314025439187ea 0xbac01680bb0382)) (q (w 0x1a4401583f50722 0x2a5c0e08aea8057 0x19dc01580f10792 0x31635d82bf053e) (w 0xaa1c8c3c915c1 0xfc02680f10622 0xe5633b8391152e 0x2d434b82ad0055))) (q (q (w 0xbac01f80d10152 0xed205ac677005a 0xf2405689050a5e 0xd641ca80b5152e) (w 0x34205ac0c50522 0x24401c82ad0586 0x2d41b383f50056 0xae35d80070cee)) (q (w 0x6f43ac802f1241 0xe3406880d70156 0xb402640b5807e 0x253c1cb404d85d6) (w 0xd9e0168931018b 0x2a405582ad0d2e 0x2d402680d10732 0x1c1ac8691007e))))))) (q (q (q (q (q (q (w 0x13602680d0816b 0xfd40b1802f0721 0x15ec0268039007a 0x2d454b80ad0626) (w 0x1b7c19383590d22 0x1b5c0158677066a 0xb0a015c0070736 0x13606b80d3007e)) (q (w 0x30c06480f1009d 0x1d64440802f0172 0x2d6348804d04ae 0x32601883db0185) (w 0xac15882c387ea 0x34405588808627 0xc4c15a80230096 0xb2400386910716))) (q (q (w 0x2612189c02b0062 0xcd44dc85e1075a 0x1e9436d86df0dfa 0xd04062804e871b) (w 0x35c055824b071a 0x1a44048803901a2 0x2532062c03105ba 0x1b44062838d87ea)) (q (w 0xe6c36b835900be 0xc4c01583db000e 0xe6404882c2818b 0xd6418980c50abe) (w 0x13a015c6770056 0xc41c680c58072 0x6c433b83b7038e 0xcd436f83270056)))) (q (q (q (w 0xb0e003839b0dae 0xb0c1c380dd0dc1 0xe6c36b83350dbe 0xac0d883e1000e) (w 0x32c1fa80bc8587 0x1f7c44040cb8072 0xc4c065804a8627 0x108c1db80310d22)) (q (w 0xf8433b81b10586 0x1c1cd86d70056 0xebc1fa80c2800f 0x2d2015c0070dc6) (w 0xac018802d05d6 0x1b8c1d783f50826 0x1fea015c677000e 0xa6c48240b584ca))) (q (q (w 0x16fc48140cb8aa6 0xa6e04889b08363 0x15742da85430431 0x220412b889c8587) (w 0x8843a380ce8627 0x2502067c1db0156 0x25b218cc2b30632 0x2dc32c438d8aaa)) (q (w 0x25e04b86b0872b 0x15541338101112d 0x154c549846684cf 0xf041e68116872f) (w 0x8f60ed823c875b 0xebe2c5822f1581 0xf5643889d50eb5 0x82a112c2250e95))))) (q (q (q (q (w 0x16d21f9c2091542 0xfd62b2851f10a6 0xb7c3e582e112ad 0x1cfc0c7876a87ff) (w 0x35605580d48813 0x1c82217c865012d 0x24c32844338802 0x2ce12b80b2887f)) (q (w 0x132209ac35f0269 0x105419142578b8a 0x116619c85908647 0x5da0b9c2ab02e5) (w 0x97403441778abe 0x117e15084fe80d3 0x3ea231c06d162d 0x2c1ca40fb90ea))) (q (q (w 0x123605680a908cb 0x19a416383ed06c1 0x5bc3e044a59466 0x1f2a257c24514e2) (w 0x18043248a31077a 0x132650f87ca897b 0x139e2b483a10b15 0x13fe118822f0411)) (q (w 0x14063ac802f017d 0xd3e200834f1089 0x10e2281c5630dd9 0x1c2a282c33907fa) (w 0x26dc4e64517820e 0x14ce2a085370592 0x171c56b84010a2d 0x1cca2bec5170736)))) (q (q (q (w 0xb8c2684305860a 0xc0c180876a89a3 0x76c54d81628603 0x12c446645838a8e) (w 0x162c2c384ff02e2 0x166e08386cc8b23 0x169e0c3818f08fd 0x12d22d6c40d1561)) (q (w 0xf141da44b587f6 0x11dc03b43c5815a 0x16e63a4814880ef 0x6741598027082d) (w 0x10e3c8831b0086 0x6762bb840d0b5d 0xa941f4883d0945 0x10361dd85868567))) (q (q (w 0x1b622ebc3dd01bd 0xbec26a45dd90e2 0x297c538417b82f6 0xee41c342fb8972) (w 0xfa4204438787d2 0x111441d83728973 0x354440893089ab 0x2a5c026803f05d6)) (q (w 0xf2433b841304ca 0x1a4401580f107b6 0x2492015c0070dc6 0x13631b866707aa) (w 0xbae211886f0a19 0x20122efc52515b1 0x21c2c386d10aca 0xeec19782bf05ca)))))) (q (q (q (q (q (w 0xf8433086630c0a 0xfa437183e307ce 0x35c54d80208bc3 0x9c440287d312ba) (w 0xcb4206402180fe 0x1b44043865d144e 0xa9434882bf0042 0xfa437183e10db6)) (q (w 0x161a010c6d90dbe 0x84197841b009a 0x11f428f84430043 0x13ac0bf81430316) (w 0xa9426b85e107aa 0x1b6c1f183e707d2 0x1f3c01086e0809b 0xf8c1f383e906f2))) (q (q (w 0x50c0bf82a508e6 0x8622284430a3e 0x1f3c370804d0d65 0x8623983790042) (w 0x1b4408785530bb9 0xf84010852f100a 0x217c15283e90dc6 0x1aec2a985828043)) (q (w 0x1adc08686d90442 0x5fc01084d708fe 0x157415286df0d22 0x2452010c3e90dc6) (w 0x135c23f810d12ba 0x9c442f807f07c2 0xa944c486d10aba 0x2572026c3e90dc6)))) (q (q (q (w 0x178440284eb04fe 0x1fc1388021009a 0x1b7c4c4885f0da2 0xa941bc87cf0dc2) (w 0xfa437183e707c2 0x1362e986628043 0xfa41f380210bbe 0x170a010c69f054a)) (q (w 0x1cf41c28525010a 0x13aa010c2a50042 0xac3e7404d809a 0x6b450942218dc2) (w 0x9fe14c836e835b 0x1f2a0d9c1bf0365 0x25c2196c567075e 0x1a445a0432f8aa6))) (q (q (w 0xebe35d811d0ac2 0x1c021eac3430871 0x10361b587571476 0x12061cc84810b69) (w 0x1b52275c5350b31 0x160e14f86f90242 0x161a2ccc2910215 0xb861dd842305c2)) (q (w 0x21422eec5c5157d 0x18a44de86b713ce 0x7f420d8a270bf2 0xebc36d86f905be) (w 0x177c4b280208bbf 0xac1d786db0daa 0xebc01086da8bbf 0x17e601586d48bc3))))) (q (q (q (q (w 0x177c21483350bc2 0x108c19a80208bbf 0xac36a83af0db6 0x200c2688a348bf7) (w 0xafc371855d07ea 0xf8420f83e90bc2 0x1f3c37c86e10bf6 0x1b6c12e802b0daa)) (q (w 0x1b6a1fac5df075e 0xfd420e83af14e6 0x1b521fac5f90bbe 0x1b6c1fa802b0042) (w 0x230c36b4021875e 0x1aea1fac6bb0042 0x11fc0868859044e 0x296c2c184d70a86))) (q (q (w 0x1b6c2ae825f0b62 0x107e01086d7075e 0x11fc03f87f70939 0x1b5437c88270336) (w 0x1b6c1fa80070dfa 0x66e01086d7075e 0x1b8c20385c1083d 0x8601086d70336)) (q (w 0x66e2b7824d062d 0x1eda081c1030b19 0x20d43684317860a 0xf9451843af8042) (w 0x278c4058a7087eb 0x93c18782e11462 0xcd439f8387049a 0x1b442b383e90dbe)))) (q (q (q (w 0x81442e43878042 0x1b6c24a83ae840b 0x1cfc1c382050d76 0x1f3c37080210da2) (w 0x1b5c00386d507d2 0xf9c0428888840b 0xe1e36b80210da2 0x14841a882e11425)) (q (w 0x2141c382410702 0x1b8401086d10dae 0x14aa120c3790f9e 0x11d40c385090eee) (w 0x20cc0e9869b08ee 0x17f40378353155a 0x106c31b82250142 0x2141c383bb083a))) (q (q (w 0x1f3c37080210da2 0x1b5c12083e306f2 0x61c3bb810280df 0x1644291874f0416) (w 0x843688085070e 0xf8c1bc87cf0dc2 0xcd403786d70482 0x25ac371406f8dae)) (q (w 0x1bc36f82050207 0xd4c42f829280df 0x17e2043c0870bb6 0x1e8c368406f80de) (w 0x1ba0e9c6db0042 0x816037840103ee 0x102416e8351062d 0xe041c2876b0e92))))))))) (q (q (q (q (q (q (q (q (w 0x1b8421e83e10ea2 0x81436a87cf010a 0x1b4403785c90a0e 0x1bc0cf81030042) (w 0x70c0c08518833f 0x210c3e5822b0952 0x172434883a90dc2 0xedc081802100de)) (q (w 0x1ba081c19f01e2 0x1d12078c0f10ec6 0x3c6078806f07a2 0x1bc218842b14a5) (w 0x1b8c03789bb01e2 0x4ae09586768303 0x27b412585af0aee 0x67e01086d100de))) (q (q (w 0x58c38181650fc9 0x16c42bc84d709fa 0x1b44348824b0b5e 0x1b7c03784190042) (w 0x29aa102c5590206 0x1424287883f02d2 0x24d40e88a310b12 0xc9c102820d0412)) (q (w 0x15640cf808510fe 0x1b4436f81d308e6 0x60421a842d0042 0x1b84078806f0206) (w 0x74637186d50f9e 0x1a6c475852905a9 0x21415087190706 0x7441cf812a840b)))) (q (q (q (w 0x11cc2ac819f040a 0x60421a842d03a6 0x8436886d501e2 0x1b8c08186df00de) (w 0xe24037839b01e3 0x3c6371806f01e2 0x4ae284816b0a19 0x1aea0b5c08505ed)) (q (w 0x5ac086834d0926 0x1b4401586d509ae 0x26220c0c0f10042 0x1494287845d056e) (w 0x231c17d832102da 0x12ac462808509fe 0x1b4408186df01e2 0x8840c086d90042))) (q (q (w 0x40c36f80f109c2 0x13220c0c02b0daa 0x26fc4d083ef0966 0x1dac0cfc0070daa) (w 0x1dd4381824d049e 0x106401086d10302 0x159c08186df00de 0x67a0c0c0f10442)) (q (w 0x1c0c0cfc06f0832 0x1dd4127824d0ace 0x40c37e86df0ed6 0x60401086d101e2) (w 0x226c36a41818442 0x843688181053e 0x297436a402b8056 0x10641ff84bd000e))))) (q (q (q (q (w 0x13840c0829f00de 0x40c36f80f109be 0x1b4401585a1049a 0x1daa003c0f10042) (w 0x3c408186df033e 0x1dd4381824d049e 0x843688567000e 0x88408186df01e2)) (q (w 0xf3c1308256800f 0x1b040e182830a9e 0xb8c3eb40218d3a 0x4d4096800e8057) (w 0x1124248838c80df 0x40e1e4881481e3 0x352096c02b0f01 0x4d644081bb0eb2))) (q (q (w 0x20aa0c0c3b10729 0xf3413f419f9082 0x1e403983948377 0x74e1fd83c483a3) (w 0x139408781990321 0x642102c24f0312 0xb8457441919156 0x167c1c2852106a2)) (q (w 0x236a106c0850702 0xf4421d42218486 0x13fc0c38af08483 0x16d213fc20b0412) (w 0x61c3de42938fd2 0xade0e583770416 0x1a16ac1070e6d 0x2341ca42dd8446)))) (q (q (q (w 0x854003408d812a 0x33e1ec80ce812b 0x1e0210ac8e7000d 0x154c48242e3947e) (w 0xbee0b781ee85ef 0x6f218bc24514e2 0x41c383432190b6 0xe0e083870886a7)) (q (w 0x134a1c3c3bb14f1 0x2c442344389852e 0x1b4505438d8e82 0xc541a243a983d6) (w 0x2c8c2f180b6875f 0xbbe17783ae878b 0x6021d7c0910761 0x4943d34181811a))) (q (q (w 0x2a3a05bc181016e 0xc3c4bf412584ba 0xb8e40c82e28303 0x1f0a03ac35b00e9) (w 0xd6e255858110c6 0x11921d8c8a5084d 0xd2220dc013001e 0x1424680bb005a)) (q (w 0x2ee2b6875e800b 0x10e2458043090d 0x11021a4c4df1461 0x23f220fc459079e) (w 0x184144442b9276 0x1861b6801d076a 0x278c1dac88306ed 0x9145028588885b)))))) (q (q (q (q (q (w 0x10d619b81168863 0x2c221dc031022d 0x45a058c35f0816 0x4ce25a813307be) (w 0x26f21efca9306d9 0x1b12220c4ab0962 0x71c4e244598b32 0x104c04585ce88bb)) (q (w 0xf6c591446584ca 0x1b3c232848d8c96 0x8c495449d8cea 0x994209809101ae) (w 0x1276367855b093a 0xfc016813509e1 0x192c207868d0cea 0x994191809108ca))) (q (q (w 0x1b3c24e849b022e 0x164407086ca881f 0xf9c112841d0cea 0x1b341bb874f07c6) (w 0x6c436542259386 0x286c0e586c70b22 0x233c0c3818f0416 0x9942c5858702e2)) (q (w 0x23ac36e41b18d9e 0x143c47688ce893b 0x12740d887770b1a 0x1b2c19a8085044a) (w 0xf8436789c30d9a 0x103c36083e307ce 0x215c0de88e48363 0x6c427b85370a7a)))) (q (q (q (w 0x1b3c132868d07c2 0x89607086748363 0x6c421183350d96 0xa8455d41b18d9e) (w 0x29cc1c2875307e6 0x1b0411286cb010a 0x6c41dd83b9081e 0x89636789c30d9a)) (q (w 0xf9c5138087058d 0x6c41dc83bb044a 0x270c366840f0d82 0x105421d40878d9e) (w 0xe406b8313009e 0x97c34683c5011e 0xc402541b18936 0x35c1898415022e))) (q (q (w 0x1a341e2808f0072 0x384365849b04be 0x38633a86bd076e 0x45c33a80390919) (w 0x119406b83230b5a 0x1af412f84130126 0xfce4e186cc844b 0xf6c01888770789)) (q (w 0x10ee20a8b2a881f 0x13262df892f0ce9 0x22820d8c3db0361 0xdbc03c864b12ea) (w 0xf840d882e9073a 0x10641ed83350846 0x12a0d8c68304be 0x10ec09a8975005a))))) (q (q (q (q (w 0x6c408b8415007e 0x126c26486cb0cea 0x1af412f80e1044a 0x21e367868d010e) (w 0x16c426b87710a19 0x1b0c20385c104ca 0x294a070c6cf010e 0x170420380e1064e)) (q (w 0x38636780870d86 0x14a09ac52f1431 0x3ec167849102f6 0x71c1a1810709de) (w 0x1b3c07086cb0cea 0x1b0c1cd86c10d1a 0xeb434740fb810e 0x275c35e825f09ea))) (q (q (w 0x19d407d86c7054a 0x1b0c2e0839b0d82 0x38436586cf010e 0x21c36185c10266) (w 0x21e07086cb0d9e 0x12e41708a3b0f01 0x5c42ce86c1101a 0x21c2b385870b16)) (q (w 0x1cfc4f183ca81c3 0x21c4dc86c681f7 0x93c25e41338d96 0x1dd4169870307de) (w 0x5ee2b389a10ed6 0x6c627088e30a19 0x135c26c82d90d8d 0x229c3c485370a7e)))) (q (q (q (w 0x153c0438675078a 0x89619a8423076e 0x114406f81ed000d 0xa7c15f89bd0522) (w 0x159c295835900be 0xcd421483b71146 0x18a41f283eb07c2 0x1af42e9805900b6)) (q (w 0x2034050893b1106 0x1e41c840598b3a 0xd0401c81170c96 0x6fc49080530096) (w 0x56401780590d96 0x19d444180550d7a 0xf8434680a10ba6 0x12e49d859d101a))) (q (q (w 0x564325815506cd 0xc7433a868d0d06 0x104402f82ad0622 0x7fc45b405586b2) (w 0x7fc459805080b3 0x14e43ac83b280b7 0x16c01380510682 0x7fc33a81c700b2)) (q (w 0x9c02d40598d1a 0x23440ff81a301ae 0x92c0cf83e10cea 0xa7c23c851f0b4a) (w 0x1b1c02c86cb09b2 0x63c2064059810e 0x16e1f287a50ed6 0x2b4341848d022d))))))) (q (q (q (q (q (q (w 0x278c35e809301a6 0x2c8a0aac0870496 0x1af4341864b04ea 0x52c0c582470f92) (w 0xac40aa87750f6e 0xf8416386190cea 0x5c4239805b01f6 0xdac1ff87cb0eae)) (q (w 0xaac02c829f010e 0xdac239805b01c2 0x1f2c3ab817100b2 0xefc211405b810e) (w 0x1f2c02d83350882 0x16e043829f07fe 0x95c0ad82610bb9 0x2c6c1e280e18d96))) (q (q (w 0x153c36082ab0562 0x1a3402d86cd0b36 0x38202dc0590cea 0x1b342a783b70d1a) (w 0x166c36082b1078a 0x16c1db80590cea 0x55615883c481c3 0x554360880d0301)) (q (w 0xb7c1db86750b3a 0xee402c8087053e 0x27aa0aac05b01c2 0x12e41c287b70602) (w 0x1674360880d140e 0x2c8c2f1864a82b3 0x5540ac82b102b7 0xedc16f80e10772)))) (q (q (q (w 0x164239867500b6 0x24da02cc29f010e 0x241406582990722 0x27ba02dc275005a) (w 0x1a6c0d640e180f2 0x1ec00341558576 0x56634f8a1280f7 0x10920c0c411022d)) (q (w 0x1f7c0d9419f8772 0x1cc3258039009e 0xc4346894d00f2 0x4c62a9813080e7) (w 0x1fc12e83fb1561 0x7dc4848434835b 0xf842dc41b38b92 0xf4404386cb0366))) (q (q (w 0x2b1c121831e837f 0x7de2b388191092 0x13841f68703058d 0x3cc15c86070812) (w 0x288c2ec85f303ee 0x20e2b388190106 0x21e20fbc5e901b1 0x88c10b81fb021a)) (q (w 0x20c00341fb810e 0x21435e825d03f6 0x20e043830f00fe 0xffc1c2869b0a25) (w 0x1384470850c8447 0x73446283a8848f 0x9d62b388190486 0xdec0e7806d1595))))) (q (q (q (q (w 0x1bec2e985e707da 0x91c13a86030c0e 0x159c40c82230576 0x17143c94223861e) (w 0xb3e15284c08533 0x1a16cc16f10d9 0x78c0f040f581ea 0x7d60fa800683c3)) (q (w 0x1a0fcc1f9000d 0x155c00341f183e2 0xd0e2aa8006863f 0x1a114c229000d) (w 0x75c00341d583aa 0x3f607e800683af 0x8aa080c101000d 0x78c084422b83c6))) (q (q (w 0x19e0f180668213 0x1a1b3c8a9000d 0x37c003437b911a 0xe463b9800681bf) (w 0x1a11dc23b000d 0x9ac00343b38912 0xefe52a800684d7 0x1a0ecc1d9000d)) (q (w 0x78c063440d91be 0x78e1338006818f 0x1a03ec07d000d 0x3c400342678bae) (w 0x1e0fd800681e3 0x169439f830b0ebd 0x22433241fb8ace 0x9543604089811e)))) (q (q (q (w 0x95638785c90d3a 0xfc20c6c18d0e1d 0x24a4303839f0c8a 0x294c00083370486) (w 0x62c1f0830b1212 0x5942b387750e7e 0x1c4c01087590e22 0x92c1328891040e)) (q (w 0x1c3c2e4869d0832 0x1b9c0c682290396 0x70c2e4828304aa 0x106a000c6c10e1e) (w 0x2912010c3c907b6 0x142c4ee822f11c2 0x1dac3ba8a711442 0x106a0c6c5670e06))) (q (q (w 0x9562e383d311f6 0xe6c1ac855307bd 0x247c3c6838487a7 0xfc6503817a87bf) (w 0x18e220ac9e30ee9 0x10d604c85d313f6 0x1c7438884330de5 0x23ec1788a8c8877)) (q (w 0xf3c02385c70786 0x13cc373839b12aa 0x89c3f0867e808f 0x10ec02386e90d86) (w 0x89c3f08686808f 0x11c08386f30b36 0x11462a184ea808f 0x11e125824f008d)))))) (q (q (q (q (q (w 0xdac211824707e9 0xcd43ab82430f96 0x63c3e443f58ace 0x12ac53344238316) (w 0x162c4fa858d0ad6 0x53c30f82528913 0x12360eb882c84a7 0x13063608a950e1d)) (q (w 0x19f2264c76d0de5 0xa2268c687020e 0x10b449d4029804e 0x1dc403442d87d6) (w 0xfa4042884f0faa 0xa9c412837e80ef 0x1b2a1bfc3e709b6 0x1f45448975000e))) (q (q (w 0x1a340ea82dd03c6 0xfbc27387e4800f 0x1b2c24883df0e52 0x214167837d0d8e) (w 0x162c17380070d7a 0x166c0438a710ace 0x19d2003c6c30d8a 0x10da03ec3f707aa)) (q (w 0x75619e839b0b92 0x45a0f1c3370905 0x10040f183ad03aa 0x7541e0807c83ab) (w 0xa44166407d8736 0x14b429b836d00c2 0x26a4070406186b2 0xc9c19f841b00c2)))) (q (q (q (w 0xd64346867508aa 0x1f420083ad0736 0xe6c1ac83ad0b56 0xdbc2a9845880c3) (w 0x268c36683d106e2 0xb2c363807d0d96 0x1f61ac839b00c2 0x141419c803f12c1)) (q (w 0x1f4030839b0cea 0x1f62de84f480c3 0x12cc287833102a9 0x13840b586ad02d2) (w 0x13fc167830f02f6 0x3c444c40e1810a 0xf4403d840d0642 0x210c115831f0b92))) (q (q (w 0x1a3407086cb0b92 0xb3c363859b0832 0x21c03086c10d7a 0x21c11181be81c3) (w 0x25d406940f18b36 0xfec08180ad00f2 0x101406781bc81a7 0x17240d9892f0506)) (q (w 0x3c403f80830d96 0x1a341e8821501a6 0x97403086c10b36 0x21412840cf81c2) (w 0x12941a886230702 0x36c25e40d38f6e 0x21c3b580d30106 0x20e15282a10b36))))) (q (q (q (q (w 0x20c06dc4e7143d 0x29c42b3858b05ce 0x10642cd8087019e 0x20e03086c10542) (w 0x162c173841901b5 0x7aa070c0870ace 0x172404a866709da 0x21c34686cb06c2)) (q (w 0x9d44628006812b 0x8dc35e80e1012a 0x29c42b38147049a 0x10642cd8087019e) (w 0x18436082a50542 0x20c06d8408800f 0x162c17382a1000e 0x21c0678a710ace))) (q (q (w 0x106403086c10b36 0x21c20c8760800f 0x94430d86488107 0x10241c28085077a) (w 0x106453882e70106 0x33c2c58007103a 0x1b042cd80870ace 0xc3c50f409580c2)) (q (w 0x207453882e70832 0x21c2b380cf0b16 0x36e03086c10b36 0x6b417e89170a31) (w 0x135c35e8a1f037a 0x1dac47e8385045a 0x1b2c2e48083012a 0x1a34003881d01b6)))) (q (q (q (w 0x159c2c582e70952 0x166c04380cf14e2 0x1e20c80610d82 0x1c39f84e70105) (w 0x33c538858b05ce 0x1b042cd80870ace 0xee44bf400780c2 0xfa42b382e114fe)) (q (w 0x1862cd80070d86 0x34c19682430b15 0xa9403087b70772 0xb8439f84b9140e) (w 0x166c18283e90ace 0x7aa030c0070d86 0x27aa041c3cb086a 0xd4410a80830652))) (q (q (w 0x1f141c286bd0a52 0x167c17080610faa 0x1b0c2cd856707d2 0x4040fc4061800e) (w 0x18603080868107 0x1ce1ed834100e5 0x8c0ff802f0091 0x175403580d70186)) (q (w 0x24c1f0804b0732 0x63c35e876b0ac6 0xeec1db824b13c6 0x8e346817f0772) (w 0x10b435e805900bd 0x8e011873f07c2 0x241c1dd82c70c12 0xc5a024c3b90ace)))))))) (q (q (q (q (q (w 0xee416380491546 0x1b041ac858b0776 0x1b0c2b3890700c2 0x1b02024c087000e) (w 0x9142b389070046 0x1cc49181168047 0x19d403581030d8e 0x1b2c25d804b09aa)) (q (w 0x8c3e887cb084a 0xd6430087810cb6 0x159c48380610d82 0x8e12280070d86) (w 0x8a025c3e5033d 0x21c024804b0d92 0xdda011c0070d86 0x27435e822b110a))) (q (q (w 0x1b2c0e3805900be 0xb841dd83e107ea 0x159c03086c106b2 0x1c3618675010e) (w 0x35c20581168093 0x24401c824b05fa 0x10740ad873f01f6 0x1c36183b70772)) (q (w 0x45a025c0610d82 0x12841cf822b00aa 0x91403086c101f6 0x1b0c1b58675038e) (w 0x108c2d24095800e 0x1e0435e89e3019f 0x2541f083e500be 0xd64039804b06d6)))) (q (q (q (w 0x19d42b380610d82 0x1c3618059048a 0x161451087808097 0xfd419a82470772) (w 0x1c361804b0d96 0x21c02482450ace 0x102c0c040498046 0xcec02c83248097)) (q (w 0x1c3618117007e 0x25603086c10096 0x1a4069c22b04f9 0x71c0258095015a) (w 0x63c1a486cb00e6 0x1dac39f84d70496 0x29c42c583b9083a 0x1b0401186750092))) (q (q (w 0x1b0c043856700c2 0x14040694023800e 0x15435e404980d2 0x28c056819b022e) (w 0x1b04039804b0092 0x1a3411681bd00c2 0x7340f5867508c2 0x1c36180870486)) (q (w 0x17c422780f28093 0x1241f5893b00ae 0x162c0f583b70776 0x90c3ec81cd0572) (w 0x1c3618023028e 0x8e043856700c2 0x164402c855f1419 0x32404a86cb0266))))) (q (q (q (q (w 0x1cfc26b83e10cea 0x5c410f87750f4a 0xd643e5858b06d6 0x40c2b380610d82) (w 0x1ec04382150d7a 0x12601180070d86 0x35c29e80830eb1 0x24415680450732)) (q (w 0xbd4549864b0096 0x30c06f840d0032 0xdec0818049076e 0x1b041ac868d00f6) (w 0x8e011831f00c2 0xf74591404587e6 0x12601186cd0cea 0xa5c3ca804b1169))) (q (q (w 0x76413b840d0cea 0x1a341b383b304ce 0x1b041ee854f06b2 0x15601186cd00c2) (w 0xe643ac853708dd 0x260202bc35901ae 0x2ac06680e90456 0x103c26580bf08a2)) (q (w 0xc4c02b804b0062 0x1641ee868d0072 0x8c36680070d86 0x15e03086c10122) (w 0x5f436384a9117d 0xe643ac855f005e 0x1a6346831301ae 0xc411282ed009d)))) (q (q (q (w 0x127c03483e10096 0xe402b83130212 0x178c32580910cea 0x1a34283833500b2) (w 0xf7400386c306b2 0x1b3402480610d82 0x15402286cf0046 0x1c39a86ca800f)) (q (w 0x1e01186cd0d1a 0x129a011c62f06d1 0x11626c8247126a 0xe3c21b85330a71) (w 0x181401140498a82 0x12e18386388047 0x23ea027c1070e25 0x15f202ac5c7079e))) (q (q (w 0xc4408684d9091e 0x10f43e485a512a6 0x1de4202824b04c2 0x2ce4283822b0efa) (w 0x41c34e80010e26 0xe6c0fe83cf0a9e 0x14fc29b89c300aa 0x171c4da85750aca)) (w 0x1f742e3834e80ab 0xd641cd83c302ae 0x171c28381070002 0x5780aa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123709420339286),(1,3285010),(2,72543666685635768194596997),(3,168),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,80274013601924),(11,17047003262),(14,1098999269854691461),(15,4648854256392002174998),(16,16107937998),(17,30830929201459865328386116),(18,138554573168781),(20,9076694405056833142919),(21,68727664648261),(27,105007051874326),(32,1031446924644434117),(33,5152341178370962201361577680748710),(34,572019281995890735),(35,572025328839942191),(36,42540387359063845367267926364443574487),(37,119688342164335497415589956),(38,4649083970761202712594),(39,139654957023358),(42,1139534414674845749),(43,1139543211975827509),(45,9002979495149776806021),(47,999917328870719671),(49,1085494519158989007),(51,100067571884085),(55,74357239914028594649202823),(56,9408979014206107541666),(58,134155117199508),(59,69825498636343),(61,1220660),(62,1148550411231813822),(68,963870935705747542),(70,1080982120351064196),(75,1966243),(83,459414994439020564),(87,995392284404056197),(88,1126020867820282043),(89,139100771729555),(90,77078245480477026371338320),(91,39881525645021003246296769028114382961),(93,38387933104204405648506956),(98,936845489248239751),(99,139103723774005),(101,1031445275376517253),(103,4686022467965317193775),(106,122058542899342),(110,16980517069),(113,113811265822853),(117,968363533706461204),(121,160535408902181),(122,95119098552372),(123,29140346839060),(126,125905424130100),(129,1794196),(130,8560329707622524969126),(131,2072663),(133,563012082741321796),(136,26642653205),(137,161635054764071),(138,1080995317645107374),(144,1108009218291196102),(145,9076838540037728886919),(146,101167352037511),(147,563012082606710829),(148,123314603001751481291939888),(149,508967236401578030),(150,309521885379608566890307633196),(151,56631627538486),(152,8892371100950639263949),(154,138003474841748),(160,572024229798355023),(162,77380587593332631518183569),(164,4685977453961893568534),(166,16980386011),(167,220455974060076),(169,67625804152854),(172,463920245481521228),(174,405366852517535765),(175,572019281996038231),(176,55531847393350),(177,102266259734690),(179,572019281996062765),(185,70126220951342823417462991),(186,508962289539014678),(187,8523395679932774629508),(196,30239925592079),(198,572025879736991852),(200,38387453335714109019439118),(201,9445872510600199209122),(204,56628540219439),(205,571990141984759834),(206,1153061708849963198),(207,563003286044237856),(211,3732416491514292774937048946237510),(215,77380587606836832323780753),(216,572019281391910959),(221,1013428677172691077),(232,16107348102),(233,137454054760658),(235,12550823988),(238,968375087236694163),(240,837769598262722613),(248,101166076821556),(249,567510184340676663),(250,1098979476094746676),(251,26307461153),(253,38388006891177951707627582),(255,15436669071),(256,1040450275608289415),(257,1148553161084690594),(258,572013781216280623),(262,4612149942521629958199),(263,26374217749),(264,74357129229051205103542439),(265,123709555400852),(267,855785096552431766),(272,68725651234869),(276,12416524340),(277,101717040758837),(282,441397847553171511),(285,990907379091554356),(286,860288146155643045),(287,628949711360505988119847649435),(288,140752589668568),(291,572024230469304367),(297,567488191557648428),(298,9335133488917425897688),(299,9335151512112028041378),(301,9371959419221404950654),(305,140200551743650),(308,77078245444448234050519202),(309,1148513574035144756),(310,567488191758958631),(314,572025879736574005),(316,62129789829217),(317,1103503968993730758),(319,4575067280097163911190),(324,887298196832829572),(325,896305396087570564),(326,950348591616016516),(327,124804368744580),(329,631423777755140872551546732710),(332,139104395952301),(333,9076798001593970188423),(334,125358017388676),(343,123709756735696),(345,6789226047682825166935),(346,126457663250566),(347,2140070039669824471058),(348,68723436593188),(352,122060489080974),(353,77077802650515278864507046),(355,224306412503116),(357,8523409190731657134287),(359,69825901289527),(360,932334193106534532),(361,69826370822199),(362,131949717749847),(363,986377388634980484),(364,4685981958108189401125),(365,119860593524899),(367,6241755206),(369,2535603291982183741980529763196974),(373,5172633493306766826251792895574064),(375,1080995317242536077),(376,140754468577477),(377,62128917299221),(379,1031445275376910484),(380,74357830281905344559308966),(381,490925348289355796),(383,463924644199129120),(384,69827377635407),(388,38387453479846891496267846),(390,32989308690452),(391,69826572378191),(395,572025875709927444),(396,77078245480472634096861318),(399,2007092),(401,1148536116372553878),(407,1085497268072390820),(409,508967237811183693),(417,16443547700),(421,131956429430928),(422,1071984270166769830),(423,1153045214162247885),(425,139103255052384),(427,1751949738842415122),(429,7969660041314437996604),(430,16980312211),(432,110621398517234025747955790),(433,1013428677239939205),(436,12027736550504988786756),(439,120960776175764),(441,4686022494356817854511),(443,34088551882774),(447,508963389251969103),(449,139103523487844),(451,314474553005990655443782287404),(452,9298240007367680368812),(454,73753035317191151981904020),(456,1153060609606778932),(458,131951194325124),(459,8707908163813708087502),(466,441403896880578610),(467,432396696753373211),(468,450392951643062316),(469,571983915489803958286568579094),(471,1040450275608510599),(472,37480279495282555114586144),(474,218257219313717),(479,139103321792564),(481,9445872500154771898583),(482,120956010938481),(485,314474552378742799696000426038),(489,8449622216636043550926),(492,16577446075),(504,4686036006805437079607),(508,56079321194514),(511,69827377602630),(513,609136323133165828765366542398),(516,69827377741871),(522,314474552969038610054706028588),(523,76775054650753708889129102),(525,131956026753228),(527,77380587521267341637378193),(529,61026586763311),(533,14610393316862055637047),(535,127558852305022),(536,563017027187785773),(537,15101255863),(538,29319919518907463842832402),(541,1134975282261442614),(543,118209849516210),(544,11954053171846933250118),(547,213861857525859),(549,15436906723),(551,37782953708079925550268453),(554,123709823836368),(557,139103322169492),(558,132505111470225),(559,53332153065494),(561,3557064723),(562,17114521747),(565,1062977070777794724),(568,1071984270166614182),(576,42374213577181429352227435052864430230),(577,15101255888),(580,309519165370220336679580188709),(582,5172586445540940328912192267370548),(588,125357547167876),(589,2089179),(590,4169324483266855952406),(593,572013783833829438),(595,67627347927078),(599,572025875844210733),(602,140752589643992),(607,37480722248671019093557292),(608,140202094755926),(612,9297978736455073431572),(615,1153060607593390253),(616,14362476668),(622,1103486374659940518),(627,68725852823612),(632,113811265822860),(633,16980385975),(636,4685981960860659458085),(639,33539064520726),(641,1112515566226948150),(651,139103657705574),(674,69218973049173059629457468),(680,459396302137253909),(713,69825901322327),(715,140754468831452),(723,56629546967087),(724,74355727132373220223893654),(725,120960776290452),(728,1153061708313116862),(729,108313439240333),(731,30830818381368989336125458),(737,56631426211894),(742,3186706),(744,3219474),(745,3252242),(748,3317778),(749,3350546),(753,1802387),(757,3318049),(759,3219749),(760,3252517),(762,3350821),(767,216057927548972),(769,217707194990636),(771,222105241501740),(777,3350833),(786,558479892791279660),(788,3252549),(790,3187015),(792,3252551),(794,3320801288470640820242),(795,222657145061452),(796,217709342736460),(797,1787978535861379090),(798,1801489334743490578),(799,49483795292178),(800,218259904036963),(803,7932987261437885997188),(806,37783101318043168357629970),(809,1026900988382969956),(810,1134987379439861884),(811,1143994578694602878),(818,963850593599782998),(821,819735405523927094),(822,1035908187637710950),(823,1008886589873487968),(824,1139548160786202772),(833,1499283),(837,1153060608935755924),(841,77380587593332631719485585),(844,105015575674934),(847,6912925715),(851,33539064520742),(854,459399050916364327),(857,60480052543575),(868,68725986926624),(887,56631426015279),(891,32989040254996),(896,33854018585804027250196524),(897,563017031214809165),(898,563009333827960868),(902,508950742452011053),(920,454917444944371744),(922,16980517026),(927,69827377741886),(929,110621398472192531379150926),(932,56631157776406),(933,47832447057940),(938,609133602681357510002217107588),(939,69827377725500),(940,12819202210),(941,60480052568134),(946,1148519072331514006),(949,69827377872990),(950,30240126828564),(951,9076811512942943682583),(954,69827377872958),(958,102266461036706),(959,279807093676060184251115978796),(960,3320765255823988736044),(963,9408695262688423854230),(965,140202833264782),(967,139102718148756),(973,6375989316),(978,69825498669118),(980,572019281996005438),(983,572019281996062807),(989,9445881522749001547998),(990,31888924573714),(992,32989040255012),(994,572010484829143110),(995,16980336855),(996,34088551882790),(997,69827377856604),(1000,62128917282848),(1001,1148555905367113890),(1010,237713202851774116047855476780),(1011,108312969494662),(1014,123709958062288),(1017,12349530288),(1018,12752191537),(1020,70126220757660545743331415),(1022,30240126844950),(1024,1044961022799282309),(1027,572013234078015543),(1032,8855446074958625775758),(1033,62129185644621),(1035,1108009218291196054),(1036,563017031214342189),(1037,4649007398023202455628),(1040,8302025743849005637831),(1043,495452589698629654),(1044,563000534983155732),(1045,572024230469492830),(1048,9076811514592278274246),(1051,60480052568102),(1052,950363987329343654),(1053,38387490413869084560539692),(1059,9445818456959042117839),(1066,56631157776435),(1068,1148519072331612326),(1070,56631157776422),(1071,56630687973398),(1072,572025879736934494),(1077,55617339886213690410459230),(1089,26642669591),(1091,56630218186820),(1093,633902376145341804362129260566),(1096,4161200147),(1098,12818825270),(1100,140749300924578),(1101,47833453936695),(1103,28715308972093318854197292),(1109,69822679752751),(1111,1148557009710989502),(1116,96768634265735),(1117,9076838537839242788999),(1119,572019282331623504),(1121,132506252140713),(1122,572025879736918076),(1125,9298240000217834774704),(1127,567488191758975020),(1128,62129789739056),(1132,563003834994483255),(1134,9408965508355497582782),(1138,17114734768),(1143,59380540940324),(1144,131407076188294),(1146,59380540940356),(1150,69825297080375),(1151,141295700902000),(1154,1098999269787467924),(1155,572024229395554336),(1156,1153054010859307213),(1159,53332421533776),(1160,31889125916716),(1165,1148555360443703518),(1166,69826370846779),(1169,1085494518219399313),(1170,33853944789827131569438764),(1171,1130537661654302916),(1172,981902380337037398),(1175,140753663148177),(1178,62127776063527),(1180,1824027674583752780),(1181,1783495277937418316),(1182,1148536114828992690),(1183,563012082606932016),(1192,96766755176583),(1194,139103322169540),(1197,68726255534157),(1202,62128917299232),(1203,62129319985231),(1204,56630687957060),(1207,62128917299292),(1211,1108004270018969750),(1215,423387848835186764),(1216,855786196131135633),(1219,1801492083522560018),(1220,47834259308599),(1221,131404458352765),(1223,1040455223477985427),(1224,9445818456959444811921),(1225,60480052510807),(1229,269891784748449259397413380114),(1230,1153061708313141438),(1237,508967235126427693),(1241,101166882324642),(1242,17181942010),(1243,1130525566757953671),(1244,572025879736934462),(1246,1459221260218761286),(1248,563000534983155748),(1249,2089213),(1251,132504909906065),(1255,563003286044237904),(1261,8523251547150365376678),(1264,9408924972660920205478),(1266,9445872502353861918882),(1272,563017029805056045),(1274,563000534513369133),(1275,131957436235919),(1276,140202833543351),(1279,56078180343826),(1283,572025879535558743),(1284,2400274),(1285,3689619059859966492690),(1287,261238468288806951),(1289,49483258363922),(1294,572013781216305199),(1299,1783478785128718412),(1300,47832917008437),(1303,572025878663061566),(1304,37783101318059662709833774),(1307,891803995751981191),(1308,1148555359906676951),(1311,68726724976693),(1312,9445881521099398504638),(1313,14905541203348301398060),(1316,391851654179504150),(1320,62129789599789),(1327,55531914371117),(1328,118209849516198),(1331,450391851661623333),(1335,34156250045217882449068076),(1336,69827377856572),(1337,508963389252026455),(1343,572019281593335895),(1346,1153061699252314167),(1349,261237918532993045),(1352,68726724984883),(1353,125908712800453),(1358,990887587077177492),(1361,27447959573),(1363,96768768483468),(1365,990887586405974161),(1369,572024230469156911),(1371,572024230469533743),(1372,283758665985802284),(1374,1315106070330753044),(1385,508962838354911250),(1386,8597119588787312271502),(1389,9408915964910768808070),(1391,311987186287242951571613777942),(1400,558479892791279653),(1401,558480992504234021),(1402,1148540514217672758),(1404,117661570228367),(1405,109408789782566),(1406,8818399452329718177942),(1415,1153060609606975707),(1423,17181941996),(1425,14765138053),(1426,140753663148207),(1428,1107986675685154966),(1430,932349588282720401),(1434,62127776047141),(1439,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2626589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c1e182f10835 0x15c02a85c712aa 0x1df4267889880b3 0x5342ba822b1252) (w 0x41c02c85950326 0x25c02a85c703fa 0x1562a783cf00ae 0x15e02a83bf000d)) (q (w 0x14dc1fe82cb0091 0x10043aa40498a82 0x1bc005801305b6 0x15040248255098e) (w 0x1541c885970a6e 0x1261eb85c70786 0x33a02ac5410f1d 0x1e402d4059849e))) (q (q (w 0x138c1f7830880b7 0xffc49c40618602 0x1be3e982ea80d3 0x290a039c0810b99) (w 0x122a041c24f095e 0x1b9a043c48715b6 0x7d204ac05709e6 0x1a04bc5310a8e)) (q (w 0x150c0fa40a381fa 0xa940d340ab8a5e 0x4f400340c989b2 0xa7c0868a48819b) (w 0x33e0428485090e 0xa0a069c22f1239 0x1c0206dc5bf04c6 0x11c55940df8616)))) (q (q (q (w 0x3a625888be81c3 0x3c625b802b11e9 0x1cba02fc28b00bd 0x1cec39c87270216) (w 0x3f608386e681f7 0x1a080c497000d 0x4041ca41099186 0x45e0e1813a8217)) (q (w 0xa2407387e7000e 0x1a099c10b072a 0x11741ca413d892a 0x556273819e829b) (w 0x5414e8b3f0299 0x8a400341338266 0x3940738116829b 0xfc56a40e7872a))) (q (q (w 0xa1c2b9851105b6 0x171406e89b5163e 0xe5407380150386 0xe5439a80070caa) (w 0x77c05940dd8caa 0x2c62bd80b08167 0x842044c0930111 0xb2409840e78a7a)) (q (w 0x4c659485a8822f 0x107a016c02d015d 0x156404340af8786 0x55e2ac8480810f) (w 0x182046c08d016d 0x6d40034061854e 0x56e0db8006816f 0x1a0b5c1b9000d))))) (q (q (q (q (w 0x6a400340f581ea 0x6060e0800682f7 0x1a0c7c1c3000d 0x89c00341938926) (w 0x69e0e28006833f 0x1a0d4c1ab000d 0x47c00341198232 0x47608e8006823f)) (q (w 0x1a07cc0f9000d 0x46c00340ff81fe 0x4e609c80068237 0x1a09bc137000d) (w 0x4ec003413f827e 0x4ee2a9846c800f 0x28e1a180a308d9 0x12a43e580db0cad))) (q (q (w 0x374236846701f2 0xe540c7828f0266 0x2240cf821a81b7 0x7b433581c90ac6) (w 0xedc1ba806b0eda 0xde4146875901b6 0x154c23680ed02f2 0xa3c1cb81330146)) (q (w 0x22608582d705a2 0xdca051c18f027d 0xd543de40db89ca 0x1d5c12181e50a56) (w 0x159c06d86370772 0x4ee080813a8217 0xe540a6818f1365 0x12120bcc0e501ea)))) (q (q (q (w 0xe54277842f0516 0x246a0d5c657051e 0x241409a86570a5a 0x109c1db83e107d6) (w 0x55431c83290852 0x1ac03681e70ba6 0x6b606e8133072a 0xfac0d9c8e50cad)) (q (w 0xe540c78329084e 0x19ac075805e836b 0x24ec0d9405f8102 0x63c1f0805f0ba6) (w 0x157c0d5405f872a 0x20433683cb027a 0x161415e8a1311ea 0x17c21284270772))) (q (q (w 0x17e06e80a1072a 0x7ac0aa81cf1425 0xd640d681b500be 0x161422b40eb81ba) (w 0x5560f681ef0a4e 0x174c49d891b0cad 0x1b448281350a5a 0xedc1f0815500d6)) (q (w 0x4cc1ca8429084e 0x6b606e86c901d6 0x3ac1dc815d02a9 0x6b419480dd0d92) (w 0xe541f281b282ab 0x6cc0ae805e8367 0xca40aa84251382 0xd6436480eb035a)))))) (q (q (q (q (q (w 0x17e1ca818f01ba 0x194c09d80e50111 0x4cc1ca805f0113 0x2241ca405f851e) (w 0x10fa044c28f0266 0x7b433581c9033e 0x67c3f940e58eda 0x11140a0810a81d7)) (q (w 0x181c2b386ad01e2 0x1bdc0c3826d0486 0x3ac33583770ffa 0xe5400a81c7013a) (w 0x17c06e80e501de 0x10743b540e58112 0x6ac243875709ae 0xe5406e813d0abe))) (q (q (w 0xe8c31e40f1851e 0x15ac46c80030b16 0x3c43368445056e 0x1b41bc87c101de) (w 0x3ac33587fd021a 0x2641ca8015038e 0x374044805f01ca 0x91412182b68007)) (q (w 0x264075866b0006 0x540e380e500da 0xe06e839500be 0xe6c2e484010481) (w 0xe54001866f002b 0x17e0cf82848007 0x28a43354089831e 0xc332824b04ba)))) (q (q (q (w 0x3c60c7828281cb 0x3c2085c0e5072a 0x3961ca85c901ca 0x42a099c3f90ff9) (w 0x9f2085c3950b7e 0x63c03b866b033e 0xfa439f824b072a 0xc332810b0cae)) (q (w 0xe072866f01ba 0x1ec0bc814d03e1 0x1ec0f840038006 0x1a085c14d01cb) (w 0x28a003c16b01f2 0x67c3b240a3833e 0x15cc5874155823a 0x4740cf885882f3))) (q (q (w 0x130c14b846a8357 0x18ac19589bc835b 0x6ce2e985db0c72 0x2144c484750ff9) (w 0x31c28b41b58a4a 0x151c20141b786f2 0x1fc10b821d0496 0x6e62b0811d0756)) (q (w 0x17bc2ff80f30571 0x17e12f805e837b 0x64c22480ff1001 0x6fe0ff80d681ff) (w 0x4fa0e0c1070e39 0x4fe10b821d047a 0x94a0e1c18104f9 0x7162558127147e))))) (q (q (q (q (w 0x161a0e3c2430619 0x7563f284b105be 0x3320ecc15b1171 0x1a7c2e940cd827e) (w 0x1dac377889e827f 0x111441d85a50eb6 0x156c10141df8ace 0x4f408c82f883c7)) (q (w 0x13140b5851c83cb 0x2dc0b1416b8202 0x16c4141857909fa 0x2c00141f18b5e) (w 0x211c005c013001e 0x3e1cd834f096a 0x4e07c84c5065d 0x153426680f908d1))) (q (q (w 0x80e01784f083f3 0xe3a108c1690e19 0x16c42a089b711e2 0xe9210ac55b0b5e) (w 0xec20d421f8746 0xee06280510062 0xec19f83390835 0x1f40ce800a818b)) (q (w 0xfc005407d8b7a 0x6760c58a0e807f 0x68c05b817b00dd 0x9940df406f84fa) (w 0x2dc0bd826a8347 0x6fe0a6826504fa 0x1dfa111c19f13f1 0x8961dc83bb0b0a)))) (q (q (q (w 0xdfc4b4802b02b1 0x220c050402b866a 0x29bc0cc850a844f 0x7a412285850f7a) (w 0x8a60e584630572 0x1db40e3824514cd 0x22443de422b8dee 0x8de25581c5147e)) (q (w 0x13c40be82ed0689 0x2b4a029c02f00a6 0x24451b423d866a 0x80a120c2b1023e) (w 0x6140d2420382b6 0x12ac49f81270a12 0x18c43088369052a 0xcd431c86370c52))) (q (q (w 0x1b245138964824f 0x4ce0368132830b 0x41404380270199 0x4742ac84490326) (w 0xf40d481a0810f 0x33627e811904e6 0x5441378afd04d1 0x237408a80e6820b)) (q (w 0x150c08282170f0e 0x45610888ce820b 0x150c3b2854902ad 0x1f208cc93d0126) (w 0x9c4379407d9212 0x16f4138807c82af 0x1fc01b407d8aba 0xd642ad82150726))))))) (q (q (q (q (q (q (w 0xc60188950806f 0x16e02d800b0006 0x44004800d0005 0x1bdc0e382248013) (w 0xad401381a2801b 0x19e404883c48023 0xcc06140278042 0xce1ca841b00f2)) (q (w 0x8404580910936 0x156c1ac80110732 0xe6403281e08023 0x112c12c831b0a96) (w 0x153c2dd88af0f76 0xd642ad857100e2 0x60407140658012 0x119406e868700e3))) (q (q (w 0x1941ac855b0536 0x1c433c40658022 0x156c14d8465072a 0xee450940dd86b2) (w 0x1b424483bb01c7 0x71408a822b0f82 0x72c2ce8377093a 0x1fc19141a3866a)) (q (w 0x68e13282fd0346 0x174c11089f50c05 0x8ac065806d076e 0x1ff40c381c50e2a) (w 0xe5403f807906ee 0xa6c0d184650646 0x19406e81cb04ca 0x441ac855b0b3a)))) (q (q (q (w 0xe54038868480cb 0x156c03284650536 0x2252008c01106b2 0xe6c2e08215006e) (w 0x86a008c59d0022 0x24c004855b020a 0x6fc008825f033e 0x8f43e440118012)) (q (w 0xf1433c40379122 0x9c01083990562 0xd642ad86f101ba 0x108c48840278022) (w 0x12ac49f8a3f0a12 0x4341494065866a 0x1fc1bb87fd0496 0x156c27d82ab0732))) (q (q (w 0x4541d4407186b2 0x12ac26b850d0306 0x167405a85b50966 0xdc12583350396) (w 0x126c2328032816b 0x9c03888bb0042 0x9e00883590ab6 0x462019c3b10851)) (q (w 0x9c008825f033e 0x47c158848c804f 0x8ec07a81f5012e 0xd64072807b0042) (w 0x1c6004814d063e 0x1c405584fb1471 0x9c0a6801100f6 0x1ff2008c00903c6))))) (q (q (q (q (w 0x249451f40279106 0x12741294071828e 0x462098010812f 0x2782055ca9305ed) (w 0x2bc437b40dd823a 0xfc02840e58eda 0xcec0054051938e 0x69c4e38051020b)) (q (w 0x5ec049813080a3 0x158c12e827d016e 0x4c626c80368233 0x4c20d1c2d3049a) (w 0x22ac09541318b42 0x4ae0d181310a1a 0x1892098c11d14c1 0x2bcc0f641a781a6))) (q (q (w 0x104402041bf83d6 0xc00d80528083 0x2aac05f89510152 0x24017815b02a2) (w 0x14e0d48aa68037 0x104406b838b0649 0x2c0ca81970696 0x9842658283035e)) (q (w 0x240bc89e50b2e 0x2fe151815c8153 0x32e0e880cb0005 0x6c3ac8b2d00b5) (w 0x178c3e3854f0302 0x3fc001401b8012 0x16e1ac855f1176 0x6b418a802f068d)))) (q (q (q (w 0x3e40b5851502fa 0x546080818f098a 0x56e1fb83fd07a5 0x74002882104f5) (w 0xe6c21c835900f2 0x3440ff8398803b 0xd7c0e980ad0a6e 0x2b60cf813080f3)) (q (w 0x93c0c489350321 0x4660cf811881a3 0x2a098c5e30005 0x180a0b5c3db0792) (w 0x5f20bcc243048a 0x240b140f981f2 0x5f6004875882c7 0x26020c4c0090fa5))) (q (q (w 0x2454e41918012 0x65e0048256832b 0x191a0d7c0090e69 0x240bb41c58012) (w 0x74e004826282ef 0x7c2037c00900dd 0xca444340098012 0x78e0be828083c3)) (q (w 0x78a0f8c2431461 0x2a0f1c287016e 0x10cc3764215879a 0x19c11f42258e2e) (w 0x1cfc2048ab88477 0x5743a5423f87da 0x576042841d08be 0x262ac85c10011)))))) (q (q (q (q (q (w 0x1bdc551845f058d 0x72c56f4255810a 0x9661228257810a 0x70e12f819f0385) (w 0x1c12043c19f010d 0x1724141426183ce 0x67c08e813884c7 0x105c18e8af884cf)) (q (w 0x143c270891084d3 0x9ae07784530a12 0x189205bc0b702c5 0x5f4592426d8422) (w 0x19c20cbc299032e 0x30c07f8019026a 0x1f6203807c826b 0x14c01d82ef0341))) (q (q (w 0x74c06a81630352 0x1bda01dc1d90072 0xf941f582e303e2 0x159c50e833501d2) (w 0x18a4220405390c2 0xf9449d80bf117e 0x14c430833501d2 0xc08d812480a7)) (q (w 0xb459140038d06 0x2c8c001402d8302 0xe016800281d3 0x22543c589f71339) (w 0x144343402d8dea 0x4960c5847c8237 0x2a61ee85530151 0x11b4234838d0711)))) (q (q (q (w 0x157c0c984490476 0x7f42a980a90e5a 0x1a2c39240a986b2 0xe7403580a90317) (w 0x1f0407681cb03d6 0x6861ac878e8153 0x68439b809f0fa1 0x1ac1ac8371076e)) (q (w 0x1544da41a18aa6 0x1c7202ac06b0e22 0x154c0d0837107ba 0x1541ac806b0316) (w 0x1560e581eb0152 0x2a619a812b05e5 0x2f2095c72b0e5e 0x11a42c7854b00ce))) (q (q (w 0x4ac2af81930892 0x153c03581fd07ba 0x16a033c3590b96 0x11b40c5c0410bc6) (w 0x1c5c0c9844907ba 0x19e2e5854f00ce 0x1c8c39380a90e29 0x3b40e581eb00ce)) (q (w 0x47c02140678f82 0xd743c786650a76 0xe0c0c980ff0892 0x172c033839d0e16) (w 0x10e0e581eb00d6 0x19e0e5812b03d5 0x11a41b280250181 0x64c224823b08da))))) (q (q (q (q (w 0x962a983590abe 0x7f401280670e2d 0x7ac03587c101da 0x961ce857f0396) (w 0x12bc054c24f14cd 0x1c9c38a81a3006e 0x1f0401280c18e46 0x64c2248172804b)) (q (w 0x19e1ac80670257 0x19c38984af0751 0xd6409540678396 0x2a4c03387070e2e) (w 0x1ac2a9854500ea 0x3b401281cb03d6 0x30402180550f82 0x963e0804300aa))) (q (q (w 0x113401280850b6d 0x10e0e581eb00da 0x9439380770e29 0x93c3de40258086) (w 0x1cec02ac1a3006e 0x126406140678e6e 0xf7403ac375026a 0x153c035872b0183)) (q (w 0x154060872e8257 0x7ac036806b0256 0x1c4a060c54f0396 0x12a09ac70f00aa) (w 0xee422784530c76 0x1d5c53885670776 0x1ce2025c7c10396 0x3bc025817380ca)))) (q (q (q (w 0x30403341a18f82 0x1b409a83590342 0x1f0407781cb03d6 0x1dc0b980668183) (w 0x7ac03680c1036e 0x9407780430396 0xd6403a40678f82 0x1d62a7835307ba)) (q (w 0x1c7c38b88c50e3a 0x10c01280670e36 0x960e581eb00d6 0x10e01b81a30151) (w 0xf606b803d02c5 0x16c342808b0166 0x11b40fc804102fa 0x1cac38781930892))) (q (q (w 0x5b407685530086 0x152033c1cb03da 0x15603683350422 0x1c3c1ee818b05ed) (w 0x19c02a806b0e56 0x84402181ec80cf 0x1cdc021c33500aa 0x143a033c1cb00ce)) (q (w 0x11a408a84a90306 0xcd401b81930892 0x22e39c872f002e 0x2a2c2b380590455) (w 0x12bc2b3824300b2 0x154c045807700ce 0x1c8c021872680cf 0x178a021c1cb00ce)))))))) (q (q (q (q (q (q (q (w 0x10402d817706ca 0x7b438380ed08da 0x3fc0c981cb014e 0x19e2a987170892) (w 0x178c05581230195 0x64c0fc83dd032a 0x22e2af81030892 0xd4054c1810505)) (q (w 0x2f405c817d07b6 0x22c2e5823b071a 0x3fc0c983590abe 0xfc201ac5530892) (w 0x28a4403871d0b42 0x1ac01a870706a6 0x1c7c38b871500ce 0xd60fe80430e36))) (q (q (w 0x17dc0a581130d4d 0x20430a85d10492 0x10e0b6827f00e6 0x5e4013c6ad004d) (w 0x19e2b3824300b2 0x72c0f6816d0086 0x1ce2e981788087 0x4ac39b856700b2)) (q (w 0x1b402a870f06b2 0xd422680770086 0x108c0c188d080ab 0x1ce419a8037022a) (w 0x9c301405580aa 0x19a045c059004f 0x1ac03a871d095e 0x15438f87170086)))) (q (q (q (w 0x34201ac035089a 0x9202ac1cb0846 0x29443de4025806a 0x81419a81a309b2) (w 0xd60e581eb00da 0xddc05288830bc9 0x23f4126823907ca 0x72c0f5806d0ade)) (q (w 0x32c048801a80cf 0x30c17b85e30b66 0x1cdc39183dd00eb 0x1ef40b284af01de) (w 0x1b401a870f00ce 0x8143e081eb00d6 0x9b201ac2cf0396 0x81402983350346))) (q (q (w 0x11dc03440538396 0x92c3e4873f0eea 0x172c34281810506 0x8143038af10afe) (w 0x1a60e581ed006a 0x1fc1ee801b0d09 0x1a412184ff0e6e 0xd402982cf0e1e)) (q (w 0x1ef404d84fe80d3 0x72c102806900da 0x1d43914069806a 0x39447783dd00d6) (w 0x12bc0b681710e6e 0x1c3c0348165028e 0xb3c0e5820500a6 0x11345054035806a))))) (q (q (q (q (w 0x241417a8019053a 0x153c1ee87130186 0x7ac036806b020e 0x193451f40198396) (w 0x1b43de80190e76 0x234200cc1cb03d6 0x62029c4230332 0x14c19a87c1166a)) (q (w 0xf7400d86888033 0x220c38981790e76 0x84400f825700fe 0x1ce419a80530032) (w 0x13e200cc1cb006a 0x7ac03687bd02de 0x89a00dc1cb0f82 0x181c2f5860301b2))) (q (q (w 0x81426c82d3006b 0x81430181110396 0x1a626c82d30396 0x1a403ac1691355) (w 0x136410282d30036 0x72c00c871b0e3e 0x73c2e94019804a 0x694094401b83d6)) (q (w 0x180c088801a804b 0x114c0d2850e8037 0x183419a809186d2 0x6e2052c5d10c5e) (w 0xfa4379872d033e 0x2941d440ab836e 0x2ce0f5806d03d2 0x111c295890f06ad)))) (q (q (q (w 0x2ca05cc0f30bda 0x168a059c01b039a 0x25fa05ec4df07d6 0x29fc05589cf0776) (w 0x15bc05e80b307d2 0xb1a059c3350036 0x1b42ed83a90666 0xfac29180bd83d6)) (q (w 0x13840d8824707ca 0x1f42059c3350166 0x1e94163809f05be 0x187431782510552) (w 0x206405585d10bb6 0x118c0f481ef0a46 0x50c52884df166a 0x2ce19a80b3028e))) (q (q (w 0x18b4307802506d1 0x3cc2f685f50be2 0x7b426f84e1066a 0x6943098632804b) (w 0x12b40b0850f0552 0x137c27083350066 0x184431880908183 0x17440986370c72)) (q (w 0xcd405280c1013a 0x940f684df09c2 0x8bc11882330f4a 0x2cc10880ab0c4a) (w 0xda2012c4e1066a 0x18c43d28a2f025a 0x159c12181791572 0x84427084df004a)))))) (q (q (q (q (q (w 0xda2012c3350166 0x3cc17285ed0c5a 0x114c011405d897e 0x148c0f6805d0666) (w 0x6c412383e507d6 0xcd410880ab0c4a 0x2ae2011c0d304f2 0x1762b38775048e)) (q (w 0x84401280d30046 0x692011c3350166 0xb9c2e9850f0c1e 0x27c19a87d10066) (w 0x8c03683350422 0x1cc26f84e10166 0x8c03680b309c2 0x18b417283688047))) (q (q (w 0x185430b83eb1272 0x2ac31282490362 0x34c02e83350422 0x2cc108802304f2) (w 0x172c0f14023866a 0x67c02ec57f004b 0x7b4076813680e7 0x2ac056870e8123)) (q (w 0x8c39586f100e6 0x2b438940238032 0x67c02e873b018e 0x8c00c86f50e5e) (w 0x5041f280bc8047 0x6c2b781cd1056 0xcd426c8a51008a 0x189455c89b88037)))) (q (q (q (w 0x114528801b01a6 0x1c3a00dc33509b2 0x1bc40cf82b30232 0x464027401b8036) (w 0x1bd40cf805d0e76 0x6e00c80230036 0x60410e81c90121 0x1584050867f00fe)) (q (w 0xd4a011c19f023a 0x1c5c0cf8025015a 0x9600d80190dd2 0xf840868afb01cd) (w 0x10fc049886b042e 0xd4c027c4d904ba 0x1c1a02ec19f0e36 0x1c72027c0c9009e))) (q (q (w 0x1c6c0cf804f00ba 0x6c374871f004a 0x8f410540198032 0x72c053808500da) (w 0x444e186f30e22 0x6c0e184d08037 0x249a00dc0190022 0x1e6c05a82910a5e)) (q (w 0x1c2c373881b0ab2 0xf8436480110b3a 0x1f441dc83b712ca 0x2594364815c804b) (w 0xea027c7d10772 0x19e401dc3c5023e 0x9402786ed0936 0x64008801b073a))))) (q (q (q (q (w 0x1f441db896507c2 0x1c2425480f8804b 0x6240328587005e 0x107405a89f50aca) (w 0x72c385855907c2 0x13e008867d0302 0x49c01c82fd1021 0xedc1dd83b9078a)) (q (w 0x3340c0804f12de 0x4438586e70cfa 0x2144fa8096809f 0x88419a81cb006e) (w 0xee24d803a806f 0x13ec2da82030311 0x1564066803b0042 0xdc376867904ca))) (q (q (w 0x13c2ce83e1083a 0x8600c801b004a 0xee41dd825904a9 0xc457a403792de) (w 0x19e40c0803b078a 0x25bc1db80370dda 0x6c2ce804f0042 0x3a200dc0250032)) (q (w 0xdc2010c681033e 0x23c29a854903a2 0x84012c1550356 0x6c00c8011073a) (w 0xa010c7d1076e 0xc63408003833e 0x9c42ae819f00dd 0xedc0124037883a)))) (q (q (q (w 0xe74018803712de 0x6c19a80190022 0x4cc514401b8042 0x960538021810a) (w 0x9437881c30d09 0x64008801b0e1e 0xde28b872c8037 0xee00889c30e21)) (q (w 0xa941bf82df0065 0x6401d87d1066a 0x27c0df40338036 0x1bcc44d85a70396) (w 0xc01d8107054a 0x64008803309a2 0xb5438740338036 0xce00c80110066))) (q (q (w 0x27d430182530769 0xea201dc1cb0442 0x2cd4006823703ce 0xec1dd83b90452) (w 0xc37381cb00a6 0x3638783350cfa 0xac0c2809d02a5 0xa9453983e3027e)) (q (w 0x1bbc1f3804c8057 0x28a410681b5104e 0x1a1400186f1010a 0x34152869f0056) (w 0x64008859d0066 0xedc130400d8036 0x1ac1b884ab06b6 0x8c26e88390e2a))))))) (q (q (q (q (q (q (w 0x1c740cf808704be 0x1ba408e801106a6 0x1c6c0088707004a 0x27c053401b8e2e) (w 0x135c3fa850a8047 0x12ac0ba83e10586 0x97c10b871500fe 0x1c74383819f010e)) (q (w 0x1ba408e801106a6 0x1c6c1ce801b0046 0x1c5c00c80110e0e 0x20640ea401b801a) (w 0x1d240a9896706a2 0x21451481b51312 0x67c4654023854a 0x8c374867f0302))) (q (q (w 0x4438383530e3a 0x222c3a4402b8e36 0xac00d4033854a 0x1ff2006c00d0032) (w 0x205c03f80a10aa2 0x1cb402a855f0802 0x661cd80490e76 0x1bca00dc55f0a05)) (q (w 0xdbc22d81bb038a 0x2c05083cd00d6 0x4844bb83fd00fe 0x4da015c39b1062) (w 0x6040ee808d06c6 0x1a1c165811d033e 0xa444aa872d0de6 0x6c015829f057e)))) (q (q (q (w 0x661ac839b0032 0xb2c22a82af0429 0xd641cd80490e5a 0x1ac1e885aa8057) (w 0xee1ac839b0142 0x171c27980af0cf1 0x1dbc01d404f8736 0xc9c015801b8036)) (q (w 0x661ac839b0032 0x93404f826b0ed9 0x1fc14f82bf0412 0x16c40b81210e4a) (w 0x1cb42af898f0802 0xe6c0e580490e76 0x1064027843a8077 0xec193802a8093))) (q (q (w 0x3400c800d0092 0xae04a87108033 0x9a00cc00d0032 0x159c40c805904ea) (w 0xc9c1f087ec8077 0x159c27082470ed6 0xe6c01d801a8093 0x6ec002401b86b2)) (q (w 0x120c0bb81d1000b 0xb2c1e88401075e 0xe6c00d804f8e5e 0x71c013401b86b2) (w 0x14e2b38059095e 0x1b404c89ff0ff9 0x13c2b3805900a6 0x362027c3590736))))) (q (q (q (q (w 0x14e20c86070bd6 0x90c46281bd03ed 0x159c40c804900a6 0x1261cd84190036) (w 0x89402480ad0de9 0x6e00d8419009e 0x12637b8245004d 0xec37380030cf9)) (q (w 0x1bb200dc01b0e26 0x6c006403b8232 0x2ec3d440198032 0x11c070832b0662) (w 0xb640f7401b808a 0x56c3f6404781ee 0x1ac22d872507a2 0x59c03a8327008e))) (q (q (w 0x13e1cd84d914a2 0x148c0e68ab90b49 0x136403481a703d6 0x10ea00dc4190036) (w 0x1ac20c806908b6 0x34015804f0036 0x1d4023401b8032 0x15c27986f48057)) (q (w 0x6e006801b0e76 0x2ae402282bb0b4d 0x26e40e38069008b 0x6ca023c5671032) (w 0x12ac2b38703017e 0x13e03684d9031a 0x13c27382430089 0x21844dc804700d2)))) (q (q (q (w 0x120a022c5671032 0x1a2403f807904b6 0x11e38984010142 0xba42a9801d0539) (w 0x120c1e8836f06e2 0x11c035839b06b2 0x3ea00ec7130802 0xdbc1b882910aa6)) (q (w 0x1ac1cd835907a2 0x1064022801c808f 0x27400f401d88e6 0x13e0e586f7048a) (w 0x85c10d81ff01cd 0x158c0cf809301ae 0x11cc02786f5112a 0x11cc2bf80470802))) (q (q (w 0x6c0228713003a 0x6600c800d0832 0x2200dc4d90055 0x19f2004c40704ca) (w 0x442e082650152 0x1a1a00cc019001a 0x9744ed81db0322 0x29c379811d033e)) (q (w 0x640db8379006e 0x15c167873a803b 0x116083873a8057 0x3842d280d31571) (w 0x6c293851f03d6 0xac02284d902be 0x640068419003a 0x29c01886ec8037)))))) (q (q (q (q (q (w 0xfec34c82c0803b 0xe44a880c5005e 0xf4433c8181078a 0x76c0bd80b68057) (w 0x67c12e821904fa 0xac017c561023a 0xc601786f48057 0x76053802b0039)) (q (w 0x26e418b85a71571 0xc344402b838e 0x8c152802b0dea 0x3400d8419003a) (w 0xc343401b8032 0x640db80250de6 0x136404d8826803b 0x64022801d054a))) (q (q (w 0x9d411f402b8036 0x2ada01cc5671032 0x9d431c86030962 0xe42b388190ba6) (w 0xe6036830f004a 0xe439780250061 0xc600d80190056 0x1ebc2c983ff0365)) (q (w 0xc37a4039854a 0xe434484190046 0x6c036802b0062 0x1bca001c019001a) (w 0x41c2e08a850446 0x64001800d003a 0x88c00486ec8037 0x7654881ea8013)))) (q (q (q (w 0xc00680250011 0x88c33c40098032 0xb403f80328057 0x8c239859d04ca) (w 0x106400c801b0012 0x17c00680030b82 0xc2e0802b0302 0x3420c801b0046)) (q (w 0x1bc2001c0190012 0x1cdc004c05709e6 0x1ce200cc003001a 0x16aa00dc0110116) (w 0xd641e8820103a2 0x6a011c6f10736 0x8c2578567038e 0x6e00887390e56))) (q (q (w 0x120c165800502ed 0x1ac1cd835907a2 0x6439584010036 0x1dd2002c003001a) (w 0x6655c873f01be 0x6e035839b0425 0x29c011c02f0de1 0x1cac01180210e56)) (q (w 0x1600180050e1e 0x10640e582050069 0x2439b8317038e 0x1bc2004c0110e72) (w 0x1c3c00d80090232 0x260028003001a 0x20ec3c085a70ee9 0x1842c983ff062e))))) (q (q (q (q (w 0x1bc200dc1c7054a 0x862e08a850446 0x1842c983ff02b1 0x8439c4023854a) (w 0x2408387370046 0xe0028003001a 0x1a1a002c1af0e59 0x4143494009835e)) (q (w 0x24bc0cb817d078e 0x17140a285c50a9e 0x4c2006c18f027a 0x9040b580219646) (w 0x34388802b9246 0x1600180050012 0x141c2e4800f0001 0x1cbc008870a8013))) (q (q (w 0x3e2608712801b 0xb637380110de9 0x58c05881170015 0x112400981e502d6) (w 0x44388401380c6 0x4743fc402f8e76 0xde401b80770de6 0x172412580f08063)) (q (w 0xc438e86f31452 0x4241bc8037027a 0x4f40db80310e3a 0x140018379006e) (w 0x14fc47f8a408063 0x141c51480cf0496 0xdc2778559027a 0xa418c403386f2)))) (q (q (q (w 0x121c238853f02ae 0xcc379811d01ba 0x4f439d855909de 0x6dc0188379006e) (w 0x1052002c003000a 0x241c1b084e907ca 0x2e2014c5670d92 0x1f043ab806d0842)) (q (w 0x12bc0e585670dee 0x5440be892e8063 0x261c16287428067 0x1b402440358c76) (w 0x53c320852b006a 0xa4018824302f2 0x12bc0e581bd0cc2 0x89a018c56700b2))) (q (q (w 0xa43308663041e 0xa62b38059095e 0x20404c80430095 0xddc1268026806b) (w 0x1640188029006a 0x1c5c3768029895e 0x159c01440318ace 0x4e2af80128053)) (q (w 0x23f425b83a103f5 0x9c51f8221049a 0x12bc01880130e2a 0xa4383856700b2) (w 0x4e00180050a0e 0x19e2013c635089d 0xc400986e70056 0x4e00280030a0e))))))))) (q (q (q (q (q (q (w 0x28a014c03b0e15 0x7f4014811d027a 0x54009c0030026 0x141c00040298006) (w 0x4c01480018006 0x146c4c582628027 0x176404140298b92 0xc60538a2900da)) (q (w 0x47c02883c90041 0x92c03f8269069a 0x1cfc0a484d70cf2 0x1ba409e83e9140e) (w 0xc28380310dda 0x4c1bc859d000a 0xc5c0e380188043 0xcf4081800a8033))) (q (q (w 0x4f40358029066e 0x264433c400b831e 0x6420483e107a2 0xc437685c90016) (w 0x1400185070042 0x63c07540058026 0x1a22002c0050006 0x63c47287130056)) (q (w 0x2e002800d0006 0x9437a801704cd 0x1cbc09e818f0e5e 0xc0c788e4801b) (w 0x2c0028003001a 0x394113842a800b 0x24ec10f84248017 0x1b455185d3058e)))) (q (q (q (w 0x81417f87310016 0x8d2005c1cb088a 0x7ac44887a50c7e 0x360e580e5037e) (w 0x1c09c82770079 0xf8403f810d0066 0x23f410482070d0e 0x3940df80ed045a)) (q (w 0x72c10281fd0992 0x4040d7818f000a 0x40c08d40078006 0xc003806b035e) (w 0x3bc52f87c0800f 0x2641bb824d0f7a 0x1114005800d00da 0x1c92005c1cb040a))) (q (q (w 0x2c00181af000e 0x6bc38e4007800a 0x1bca003c003000e 0xc0d787110232) (w 0x4243794007800e 0x1c00480028017 0x1c0d7802e800f 0x90c03340078006)) (q (w 0x14ac1aa81de8013 0xadc115844512b6 0x81425785671516 0x3630188830396) (w 0x2425781cb040a 0x8140e3800c8013 0xe9a006c4af0396 0xb4c0cd82e709c6))))) (q (q (q (q (w 0x2a2c1218a3f0442 0x8142578009001a 0x12dc07940098396 0x1cfc1c389390f96) (w 0x180c55c85f10eea 0x3618b81c70c0e 0xedc058803f01a9 0x12a426287cb02c6)) (q (w 0x4042a981ad08d2 0x111412583e10dd6 0x36c3ba876b0886 0x3b4006817f09ca) (w 0x1ef2009c6790ace 0x118c0f6852701b6 0x67c00986e6802f 0x13943ba824b04fa))) (q (q (w 0x63c2b38017001a 0xc5c0e380030012 0x1b22006c007000a 0xf9405f4013813e) (w 0x13943ba876b0b4e 0x9c03840178026 0xae451f82210772 0x38c4f84019839a)) (q (w 0x159c009806d0282 0x50400b80190f7a 0x342b3801300da 0xc2838005000e) (w 0x1c1c08c86e8801b 0x1c0028009001a 0x2400a80008013 0x71c3de40018006)))) (q (q (q (w 0x2637b876d02da 0x1040b183d90731 0x154c234813b098a 0xa7c39384430202) (w 0x11fc41b847b0496 0x5fc08784230f92 0x7c03f80810012 0x3c00881cb06b2)) (q (w 0x1db40b680ed0a0e 0x464016400d8dee 0x141c007800d0027 0x12ec1dc8586801b) (w 0x20dc364865d017e 0x26444184a708fe 0x1ef415b810f0846 0x266c0f0401780da))) (q (q (w 0x28fc11082e70032 0x1b400b82430572 0xc0c4de40178396 0x2a8c23c862b058e) (w 0x15a41dd80ef017e 0x10c44fa87c10a3e 0x4c0e58017048a 0x4400680150e3e)) (q (w 0x141c0038001001e 0x6fa000c0050006 0x21742518529030e 0xa9400d83e90f8a) (w 0x704083800a800f 0xb3c00d80070017 0x1d242718434800f 0x164c34f83e91326)))))) (q (q (q (q (w 0x34011800a801b 0x1bca003c2cf000e 0x17cc55e400b81fa 0x170c2ec8527088a) (w 0x1bda006c69f0e96 0x72c042876d04fe 0x2c44a8088801f 0xde428388ff001e)) (q (w 0x28a42d38008801f 0x2152004c2a50d3e 0x4641481eb083a 0x149c359819d08f9) (w 0x4e15280f303da 0x4bc0088a09048a 0x1a7c00781c70012 0x72006c00d000e))) (q (q (w 0x2824009824505f6 0x1a7c0e38009025e 0x11403e800a8013 0x2400681c103e6) (w 0x132004c00706f2 0x209c292830b024a 0x1a7c152874910be 0x141c00380090136)) (q (w 0x600280030002 0x5ec13e40038216 0x7d2002c17d02c6 0x403d40078002) (w 0x2e000831e8013 0x532006c00103ad 0x407a400f8002 0x1c00680048003)))) (w 0x3c00480030002 0x16 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h4 h12 h14 h15 h28 h33 h36 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h94 h96 h100 h106 h188
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u3 := (R u36 (R u12 (R u4 Z150 4) 12) 36)
  have u2 := (R u36 (R u12 (R u4 Z156 4) 12) 36)
  have u8 := (R u36 (R u12 (R u4 Z159 4) 12) 36)
  have u20 := (R u36 (R u12 (R u4 Z161 4) 12) 36)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2626589 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1353,(R u79 Z2415 79),Z3519⟩,⟨(R u12 Z515 12),(R u96 (R (R Z1655 u80 80) u94 94) 96),Z2639,(R Z3911 u8 8)⟩,⟨Z927,(R u37 Z1960 37),Z2855,Z4096⟩,⟨(R u21 Z1130 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3166,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1393,Z2450,Z3611⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u36 Z1770 36),(R u101 (R u85 Z2736 85) 101),Z4000⟩,⟨Z980,(R u101 Z1999 101),(R u57 Z2924 57),Z4143⟩,⟨Z1180,(R u37 Z2278 37),Z3231,Z1180⟩⟩,⟨⟨Z336,(R Z1496 u94 94),(R Z2487 u80 80),Z3697⟩,⟨(R (R u78 Z722 78) u94 94),(R u37 Z1873 37),Z2790,(R Z4024 u20 20)⟩,⟨(R Z1041 u68 68),Z2053,(R u121 Z2940 121),(R Z1041 u68 68)⟩,⟨(R u96 Z1225 96),(R u106 Z2356 106),(R u96 Z3300 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z437 65),(R u96 (R u79 Z1587 79) 96),Z2579,Z3820⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1908 37),Z2815,Z4048⟩,⟨(R u85 Z1073 85),(R u121 Z2106 121),(R u121 Z3040 121),(R u85 Z1073 85)⟩,⟨Z1282,Z2382,Z3412,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2420,Z3525⟩,⟨(R u79 Z550 79),(R u101 (R u65 Z1692 65) 101),Z2643,(R Z3917 u8 8)⟩,⟨Z933,(R u37 Z1971 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4125⟩,⟨(R u21 Z1141 21),Z2202,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1431 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1791 u3 3) u33 33),Z2753,Z4004⟩,⟨Z985,(R u36 Z2016 36),(R u57 Z2928 57),Z4149⟩,⟨(R u96 Z1213 96),(R u37 Z2287 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u96 Z1213 96)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1524 u14 14) u32 32),(R u121 Z2516 121),Z3742⟩,⟨(R u79 Z764 79),(R u101 Z1889 101),Z2794,(R Z4029 u20 20)⟩,⟨(R u21 Z1049 21),(R Z2060 u100 100),(R u121 Z2944 121),(R u21 Z1049 21)⟩,⟨Z1235,(R u106 (R u78 Z2362 78) 106),(R u96 Z3310 96),Z1235⟩⟩,⟨⟨Z455,Z1592,Z2589,Z3825⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1932 101),(R Z2829 u53 53),Z4056⟩,⟨(R u21 Z1078 21),(R u106 Z2158 106),(R u57 Z3111 57),(R u21 Z1078 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2388,Z3470,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1381,(R u79 Z2426 79),Z3550⟩,⟨(R u79 Z556 79),Z1712,Z2674,Z3984⟩,⟨(R (R Z957 u3 3) u20 20),(R u101 Z1985 101),Z2897,Z4131⟩,⟨(R Z1154 u151 151),Z2218,Z3205,(R Z1154 u151 151)⟩⟩,⟨⟨(R u78 Z288 78),(R u21 Z1452 21),Z2473,Z3645⟩,⟨(R u78 Z654 78),Z1811,Z2767,Z4010⟩,⟨Z1026,(R u36 Z2023 36),(R u121 Z2932 121),Z4155⟩,⟨(R u96 Z1217 96),(R u101 Z2316 101),Z3261,(R u96 Z1217 96)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R (R Z1574 u15 15) u32 32),Z2551,Z3754⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1894 101),Z2802,Z4034⟩,⟨(R u85 Z1060 85),(R u57 Z2076 57),(R u121 Z2979 121),(R u85 Z1060 85)⟩,⟨(R u57 Z1248 57),(R u106 (R u78 Z2368 78) 106),Z3319,(R u57 Z1248 57)⟩⟩,⟨⟨(R u78 Z491 78),(R u79 Z1598 79),Z2593,(R Z3898 u8 8)⟩,⟨(R (R Z904 u2 2) u20 20),(R u101 Z1936 101),Z2838,Z4061⟩,⟨(R u21 Z1085 21),(R u106 Z2166 106),(R u121 Z3132 121),(R u21 Z1085 21)⟩,⟨(R Z1335 u94 94),(R Z2404 u15 15),Z3491,(R Z1335 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1389,Z2435,Z3604⟩,⟨(R u12 Z566 12),(R u106 Z1756 106),(R (R Z2694 u100 100) u124 124),Z3992⟩,⟨Z969,(R u101 Z1995 101),Z2909,Z4136⟩,⟨(R u85 Z1167 85),Z2222,(R Z3209 u94 94),(R u85 Z1167 85)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1470 u157 157),(R Z2483 u80 80),Z3665⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u36 (R u4 Z1822 4) 36),Z2771,Z4016⟩,⟨Z1037,Z2046,(R u121 Z2936 121),Z4164⟩,⟨Z1221,Z2332,Z3293,Z1221⟩⟩,⟨⟨(R u1 Z420 1),(R u96 Z1583 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3769⟩,⟨(R (R (R (R Z801 u8 8) u14 14) u15 15) u32 32),(R u101 Z1901 101),Z2811,Z4042⟩,⟨(R u85 Z1065 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z3036 121),(R u85 Z1065 85)⟩,⟨(R u121 Z1271 121),(R u106 Z2372 106),Z3325,(R u121 Z1271 121)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R u96 Z1641 96),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3902 u8 8)⟩,⟨Z922,(R u101 Z1940 101),Z2842,Z4086⟩,⟨(R u85 Z1109 85),Z2170,(R u121 Z3144 121),(R u85 Z1109 85)⟩,⟨(R Z1339 u94 94),Z2411,Z3501,(R Z1339 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z1355,Z2416,Z3521⟩,⟨(R u12 Z516 12),(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2640,(R Z3913 u8 8)⟩,⟨Z929,(R u37 Z1961 37),Z2856,Z4100⟩,⟨(R u21 Z1131 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3167,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1421 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3612⟩,⟨Z618,(R u36 Z1771 36),(R u101 (R u85 Z2742 85) 101),Z4001⟩,⟨Z981,(R u101 Z2000 101),(R u57 Z2925 57),Z4144⟩,⟨Z1182,(R u37 Z2281 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1182⟩⟩,⟨⟨(R u79 Z343 79),Z1507,Z2488,Z3701⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u37 Z1875 37),Z2791,(R Z4025 u20 20)⟩,⟨(R u21 Z1044 21),Z2057,(R u121 Z2941 121),(R u21 Z1044 21)⟩,⟨(R u96 Z1226 96),Z2358,Z3304,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z440 65),(R u96 Z1588 96),Z2583,Z3821⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1910 37),Z2823,Z4049⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2109 121),(R u121 Z3041 121),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1288,Z2383,Z3443,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3545⟩,⟨(R u79 Z551 79),(R u101 (R u65 Z1698 65) 101),Z2644,(R Z3981 u20 20)⟩,⟨Z934,(R u37 Z1972 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4126⟩,⟨(R u21 Z1142 21),Z2205,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1142 21)⟩⟩,⟨⟨(R Z139 u68 68),(R (R Z1444 u76 76) u124 124),Z2462,Z3641⟩,⟨(R u79 (R u78 Z647 78) 79),Z1808,Z2764,Z4006⟩,⟨Z1016,(R u36 Z2017 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4150⟩,⟨Z1214,(R u37 Z2291 37),Z3258,Z1214⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z1553,Z2537,Z3747⟩,⟨(R u79 Z765 79),(R u101 Z1890 101),Z2796,(R Z4030 u20 20)⟩,⟨(R u21 Z1050 21),(R Z2062 u100 100),(R u121 Z2945 121),(R u21 Z1050 21)⟩,⟨(R u57 Z1239 57),(R u78 Z2365 78),(R Z3311 u124 124),(R u57 Z1239 57)⟩⟩,⟨⟨Z459,(R u79 Z1595 79),Z2590,Z3854⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1933 101),(R Z2830 u53 53),Z4057⟩,⟨(R u21 Z1080 21),(R u106 Z2160 106),(R u57 Z3112 57),(R u21 Z1080 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2390,Z3473,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1384,(R u79 Z2427 79),Z3551⟩,⟨(R u79 Z557 79),(R u36 Z1724 36),Z2677,Z3985⟩,⟨(R (R Z959 u3 3) u20 20),(R u101 Z1986 101),Z2902,Z4132⟩,⟨(R u85 Z1157 85),Z2219,(R Z3206 u94 94),(R u85 Z1157 85)⟩⟩,⟨⟨(R u78 Z291 78),(R u21 Z1455 21),Z2475,Z3651⟩,⟨(R u79 Z656 79),(R Z1813 u100 100),Z2768,Z4013⟩,⟨Z1028,Z2025,(R u121 Z2933 121),Z4159⟩,⟨Z1218,(R u101 Z2317 101),Z3262,Z1218⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R (R Z1577 u15 15) u32 32),Z2560,Z3755⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1895 101),Z2803,Z4037⟩,⟨(R u85 Z1061 85),(R u57 Z2080 57),(R u121 (R u106 Z2980 106) 121),(R u85 Z1061 85)⟩,⟨(R u57 Z1251 57),Z2369,Z3321,(R u57 Z1251 57)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R u79 Z1599 79),Z2594,(R Z3899 u8 8)⟩,⟨(R (R Z906 u2 2) u20 20),(R u101 Z1937 101),Z2839,Z4063⟩,⟨(R u85 Z1103 85),(R u106 Z2167 106),(R u121 Z3137 121),(R u85 Z1103 85)⟩,⟨(R Z1336 u94 94),(R Z2406 u15 15),Z3495,(R Z1336 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1390,Z2437,Z3606⟩,⟨(R u12 (R u4 Z567 4) 12),(R u106 Z1758 106),(R (R Z2697 u100 100) u124 124),Z3997⟩,⟨Z970,(R u101 Z1996 101),Z2910,Z4137⟩,⟨(R u85 Z1168 85),(R u106 Z2250 106),(R Z3210 u94 94),(R u85 Z1168 85)⟩⟩,⟨⟨Z333,(R u85 Z1487 85),(R Z2484 u80 80),Z3666⟩,⟨(R (R u78 Z719 78) u80 80),(R u36 (R u4 Z1825 4) 36),(R Z2776 u53 53),(R Z4017 u20 20)⟩,⟨(R Z1038 u68 68),Z2047,(R u121 Z2937 121),Z4167⟩,⟨(R u96 Z1222 96),Z2343,(R u96 Z3294 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z421 1),(R u96 Z1584 96),(R (R Z2566 u58 58) u178 178),Z3810⟩,⟨Z830,(R u101 (R Z1904 u69 69) 101),Z2812,Z4043⟩,⟨(R u85 Z1066 85),(R u121 (R u106 Z2096 106) 121),(R u121 Z3037 121),(R u85 Z1066 85)⟩,⟨(R u121 Z1274 121),(R u106 (R u78 Z2373 78) 106),Z3327,(R u121 Z1274 121)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R u96 Z1650 96),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3905 u8 8)⟩,⟨Z923,(R u101 Z1941 101),Z2849,Z4088⟩,⟨(R u85 Z1112 85),Z2181,(R u121 Z3150 121),(R u85 Z1112 85)⟩,⟨(R Z1340 u94 94),(R u79 Z2412 79),Z3503,(R Z1340 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1358,(R u79 Z2417 79),Z3522⟩,⟨(R u12 Z522 12),(R u96 (R Z1657 u80 80) 96),Z2641,(R Z3914 u8 8)⟩,⟨Z930,(R u37 Z1969 37),Z2858,Z4102⟩,⟨(R u21 Z1133 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3178,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1422,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3613⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1773 36),(R u101 (R u85 Z2745 85) 101),Z4002⟩,⟨Z982,Z2009,(R u57 Z2926 57),Z4146⟩,⟨(R (R (R Z1203 u8 8) u20 20) u32 32),(R u37 Z2284 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R Z1203 u8 8) u20 20) u32 32)⟩⟩,⟨⟨(R u79 Z344 79),Z1518,(R u57 Z2490 57),Z3703⟩,⟨(R u79 Z761 79),(R u37 Z1879 37),Z2792,(R Z4026 u20 20)⟩,⟨(R u21 Z1045 21),(R Z2058 u100 100),(R u121 Z2942 121),(R u21 Z1045 21)⟩,⟨Z1227,(R u78 Z2359 78),(R u96 Z3305 96),Z1227⟩⟩,⟨⟨(R u65 Z446 65),(R u96 (R u79 Z1589 79) 96),Z2586,Z3823⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1911 37),Z2824,Z4052⟩,⟨Z1076,(R u106 Z2154 106),Z3105,Z1076⟩,⟨Z1293,Z2385,Z3445,Z1293⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3546⟩,⟨Z554,(R u101 (R u65 Z1703 65) 101),Z2645,(R Z3982 u20 20)⟩,⟨Z936,(R u37 Z1974 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4128⟩,⟨(R u21 Z1143 21),Z2206,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1143 21)⟩⟩,⟨⟨(R u78 Z284 78),Z1447,Z2466,Z3642⟩,⟨(R u79 (R u78 Z648 78) 79),Z1809,Z2765,Z4008⟩,⟨Z1022,Z2019,(R u121 Z2930 121),Z4152⟩,⟨Z1215,(R u101 Z2304 101),Z3259,Z1215⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z1566,Z2541,Z3752⟩,⟨(R u79 Z766 79),(R u101 Z1891 101),Z2797,(R Z4032 u20 20)⟩,⟨(R u21 Z1053 21),(R Z2063 u100 100),(R u121 Z2977 121),(R u21 Z1053 21)⟩,⟨(R u57 Z1242 57),(R u106 Z2366 106),Z3317,(R u57 Z1242 57)⟩⟩,⟨⟨(R u12 Z462 12),(R u79 Z1596 79),Z2591,Z3866⟩,⟨Z883,(R u101 Z1934 101),(R Z2832 u53 53),Z4058⟩,⟨(R u21 Z1081 21),(R u106 Z2164 106),(R u57 Z3117 57),(R u21 Z1081 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2394,Z3488,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1387,(R u79 Z2428 79),Z3598⟩,⟨Z558,(R (R (R Z1737 u2 2) u33 33) u42 42),Z2680,Z3986⟩,⟨Z967,(R u101 Z1987 101),Z2907,Z4133⟩,⟨(R u85 Z1158 85),Z2220,(R Z3207 u94 94),(R u85 Z1158 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1456 21),Z2478,Z3661⟩,⟨(R u78 Z706 78),(R Z1814 u100 100),Z2769,Z4014⟩,⟨Z1033,(R u36 Z2028 36),(R u121 Z2934 121),Z4161⟩,⟨(R u96 Z1219 96),Z2325,Z3263,(R u96 Z1219 96)⟩⟩,⟨⟨Z406,(R u96 Z1580 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3756⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1896 101),Z2804,Z4040⟩,⟨(R u85 Z1062 85),(R u57 Z2083 57),(R u121 Z2981 121),(R u85 Z1062 85)⟩,⟨(R u121 Z1265 121),(R u78 Z2370 78),Z3322,(R u121 Z1265 121)⟩⟩,⟨⟨(R u106 Z495 106),(R u96 Z1637 96),Z2610,(R (R Z3900 u8 8) u20 20)⟩,⟨Z920,(R u101 Z1938 101),Z2840,Z4064⟩,⟨(R u85 Z1106 85),(R u106 Z2168 106),(R u121 Z3138 121),(R u85 Z1106 85)⟩,⟨(R Z1337 u94 94),(R Z2408 u15 15),Z3496,(R Z1337 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1391,Z2439,Z3608⟩,⟨(R u12 (R u4 Z570 4) 12),(R Z1761 u100 100),(R (R Z2698 u100 100) u124 124),Z3998⟩,⟨Z971,(R u101 Z1997 101),Z2911,Z4139⟩,⟨(R u85 Z1170 85),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3211,(R u85 Z1170 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1490 85),(R Z2485 u80 80),Z3668⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u36 (R u4 Z1831 4) 36),(R Z2777 u53 53),(R Z4018 u20 20)⟩,⟨(R Z1039 u68 68),Z2051,(R u121 Z2938 121),(R Z1039 u68 68)⟩,⟨(R u96 Z1223 96),(R (R Z2351 u14 14) u42 42),Z3298,(R u96 Z1223 96)⟩⟩,⟨⟨(R Z429 u137 137),(R u96 (R u79 Z1585 79) 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3813⟩,⟨(R u21 (R u1 Z836 1) 21),Z1905,Z2813,Z4045⟩,⟨(R u85 Z1068 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z3038 121),(R u85 Z1068 85)⟩,⟨(R u121 Z1277 121),(R u106 (R u78 Z2374 78) 106),Z3328,(R u121 Z1277 121)⟩⟩,⟨⟨(R u106 Z505 106),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3908 u8 8)⟩,⟨Z924,Z1958,Z2850,Z4090⟩,⟨(R Z1128 u94 94),Z2183,Z3155,(R Z1128 u94 94)⟩,⟨Z1341,Z2413,Z3505,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2418 79),Z3524⟩,⟨Z528,(R u96 (R (R Z1658 u80 80) u94 94) 96),Z2642,(R Z3916 u8 8)⟩,⟨Z932,(R u37 Z1970 37),Z2859,Z4124⟩,⟨(R u21 Z1140 21),Z2201,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1425 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1782,(R u101 (R u85 Z2746 85) 101),Z4003⟩,⟨Z983,Z2011,(R u57 Z2927 57),Z4147⟩,⟨(R (R (R Z1208 u8 8) u20 20) u32 32),(R u37 Z2285 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R Z1208 u8 8) u20 20) u32 32)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1521 u14 14) u32 32),(R (R Z2511 u33 33) u53 53),Z3706⟩,⟨(R u79 Z762 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2793,(R Z4027 u20 20)⟩,⟨(R u21 Z1046 21),(R Z2059 u100 100),(R u121 Z2943 121),(R u21 Z1046 21)⟩,⟨(R u96 Z1228 96),(R u106 Z2361 106),(R u96 Z3306 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z449 65),(R u79 Z1591 79),Z2588,Z3824⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1913 37),(R Z2827 u53 53),Z4055⟩,⟨(R u21 Z1077 21),(R u106 Z2156 106),(R u57 Z3106 57),(R u21 Z1077 21)⟩,⟨Z1305,Z2387,Z3447,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1369,Z2425,Z3547⟩,⟨(R u79 Z555 79),(R u101 (R u65 Z1704 65) 101),Z2646,Z3983⟩,⟨Z954,(R Z1983 u167 167),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4129⟩,⟨(R u21 Z1144 21),Z2217,Z3186,(R u21 Z1144 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u21 Z1449 21),Z2472,Z3644⟩,⟨(R u78 Z651 78),Z1810,Z2766,Z4009⟩,⟨Z1024,(R u36 Z2022 36),(R u121 Z2931 121),Z4153⟩,⟨(R u96 Z1216 96),(R u101 Z2310 101),Z3260,(R u96 Z1216 96)⟩⟩,⟨⟨(R Z403 u80 80),Z1571,Z2548,Z3753⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1892 101),Z2799,(R Z4033 u20 20)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2064,(R u121 (R u106 Z2978 106) 121),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩,⟨(R u57 Z1245 57),(R u106 Z2367 106),Z3318,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u14 14) u42 42),Z1597,Z2592,Z3868⟩,⟨Z901,(R u101 Z1935 101),Z2837,Z4060⟩,⟨(R u21 Z1083 21),(R u106 Z2165 106),(R u57 Z3118 57),(R u21 Z1083 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2399,Z3489,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1388,Z2429,Z3603⟩,⟨(R Z562 u76 76),(R u106 Z1755 106),Z2686,Z3990⟩,⟨Z968,(R u101 Z1988 101),Z2908,Z4134⟩,⟨(R u85 Z1159 85),Z2221,(R Z3208 u94 94),(R u85 Z1159 85)⟩⟩,⟨⟨(R (R (R (R Z322 u3 3) u5 5) u8 8) u15 15),(R u21 Z1458 21),Z2482,Z3663⟩,⟨(R u78 Z715 78),(R u36 Z1819 36),Z2770,Z4015⟩,⟨(R Z1036 u68 68),Z2045,(R u121 Z2935 121),Z4163⟩,⟨Z1220,Z2329,Z3292,Z1220⟩⟩,⟨⟨(R u1 Z415 1),(R u96 (R u79 Z1582 79) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3765⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1898 101),Z2806,Z4041⟩,⟨(R u85 Z1064 85),(R (R Z2086 u33 33) u42 42),(R u121 (R u106 Z2982 106) 121),(R u85 Z1064 85)⟩,⟨(R u121 Z1268 121),(R u78 Z2371 78),Z3323,(R u121 Z1268 121)⟩⟩,⟨⟨(R u78 Z502 78),(R u96 Z1639 96),Z2613,(R Z3901 u8 8)⟩,⟨Z921,(R u101 Z1939 101),Z2841,Z4084⟩,⟨(R u85 Z1108 85),(R u106 Z2169 106),(R u121 Z3143 121),(R u85 Z1108 85)⟩,⟨Z1338,Z2409,Z3500,Z1338⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1392,Z2444,Z3610⟩,⟨(R u12 (R u4 Z576 4) 12),Z1765,(R (R Z2699 u100 100) u124 124),Z3999⟩,⟨Z972,(R u101 Z1998 101),(R u57 Z2923 57),Z4140⟩,⟨(R u85 Z1171 85),Z2276,Z3227,(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1493 85),(R Z2486 u80 80),Z3670⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2778 u53 53),(R Z4021 u20 20)⟩,⟨(R Z1040 u68 68),Z2052,(R u121 Z2939 121),(R Z1040 u68 68)⟩,⟨Z1224,(R (R Z2354 u14 14) u42 42),(R u96 Z3299 96),Z1224⟩⟩,⟨⟨(R u65 Z434 65),(R u96 Z1586 96),Z2577,Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1907 37),Z2814,Z4046⟩,⟨(R u85 Z1069 85),(R u121 Z2102 121),(R u121 Z3039 121),(R u85 Z1069 85)⟩,⟨(R u121 Z1280 121),(R u78 Z2375 78),Z3385,(R u121 Z1280 121)⟩⟩,⟨⟨Z512,(R u96 (R Z1654 u94 94) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3909 u8 8)⟩,⟨Z925,(R u37 Z1959 37),Z2851,Z4094⟩,⟨Z1129,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158,Z1129⟩,⟨Z1352,Z2414,Z3517,Z1352⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
