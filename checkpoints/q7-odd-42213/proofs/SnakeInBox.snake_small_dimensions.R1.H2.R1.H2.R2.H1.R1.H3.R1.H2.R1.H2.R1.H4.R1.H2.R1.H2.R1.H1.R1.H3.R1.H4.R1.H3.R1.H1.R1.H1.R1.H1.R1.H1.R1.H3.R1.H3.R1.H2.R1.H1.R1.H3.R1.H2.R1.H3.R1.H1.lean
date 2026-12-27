import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2715734 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458870415456) (lf 57349) (lf 57349)) (lf 401455) (lf 68725718605909) (lf 3293443)) (node (lf 112711552966797) (lf 8389107771) (lf 141302345474257) (lf 3162443)) (node (lf 103914386186381) (lf 12027736550504854511622) (lf 2056427) (lf 3408249)) (node (lf 128104447402149) (lf 16040714383) (lf 140754200232120) (lf 15302156388))) (node (node (node (lf 303109) (lf 139653412798566) (lf 303109) (lf 303109)) (lf 1466515) (lf 105181121517887267174711324) (lf 3473689)) (node (lf 10035389090457605734408) (lf 139100905971885) (lf 8634112179769926238370) (lf 3473751)) (node (lf 12819062935) (lf 876635) (lf 1957999) (lf 3383707)) (node (lf 876603) (lf 1728595) (lf 68727732019261) (lf 1376342))) (node (node (lf 4764917767) (lf 12819308695) (lf 9298167940976811344076) (lf 3260715)) (node (lf 434195) (lf 17114325167) (lf 1062977070777794724) (lf 3440993)) (node (lf 417827) (lf 7315497029) (lf 7449976881) (lf 9664552976)) (node (lf 4094009381) (lf 118761551708356) (lf 69827243663455) (lf 15772057652))) (node (node (lf 92918464454791) (lf 4094124083) (lf 17114587343) (lf 3440961)) (node (lf 1237127) (lf 55531042086981) (lf 1071983720075411622) (lf 3457383)) (node (lf 99517413499013) (lf 7449747535) (lf 2056403) (lf 136349911810076)) (node (lf 4228259887) (lf 6241869907) (lf 1153061708313116862) (lf 125358553464916)))) (node (node (node (node (lf 1204357) (lf 138553498501216) (lf 1204357) (lf 1204357)) (lf 97318524493969) (lf 68725987057749) (lf 3449251)) (node (lf 9731956871) (lf 4094074909) (lf 123709622460577) (lf 3293515)) (node (lf 990879889489084556) (lf 5436399685) (lf 7315693613) (lf 3506553)) (node (lf 128105521160329) (lf 663631) (lf 8389615707) (lf 1925155))) (node (node (node (lf 11074084997) (lf 16913358972) (lf 11074084997) (lf 11074084997)) (lf 3557187621) (lf 139103053766869) (lf 3178789)) (node (lf 114908697043081) (lf 1135011022429913260) (lf 1603340847750594628) (lf 3391835)) (node (lf 999887088542466190) (lf 1794253) (lf 8523735119) (lf 3506559)) (node (lf 1532077) (lf 5839151123) (lf 1711436586065559612) (lf 1376363))) (node (node (lf 13355786375) (lf 104465954128038) (lf 69825498701915) (lf 3277107)) (node (lf 434205) (lf 21475344432) (lf 1612349146651181094) (lf 3539297)) (node (lf 1466531) (lf 14832771277) (lf 202317522370608) (lf 10469269532)) (node (lf 11879686309) (lf 52232641470487) (lf 1720444884832075838) (lf 14228676692))) (node (node (lf 92368641532038) (lf 3959840795) (lf 1585320401457348688) (lf 3547567)) (node (lf 1270046982634954770) (lf 125907840311429) (lf 136904835899561) (lf 3211631)) (node (lf 6641602578041397330052) (lf 7449862223) (lf 1728691) (lf 1376419)) (node (lf 4228243471) (lf 14967087323) (lf 141304358969569) (lf 136353669906516)))) (node (node (node (node (lf 1335431) (lf 15772450916) (lf 1335431) (lf 1335431)) (lf 97318323159184) (lf 68725987057693) (lf 3178765)) (node (lf 13892722831) (lf 8389107741) (lf 9445746397716005191840) (lf 3457359)) (node (lf 990895282853224588) (lf 1477224662940811272) (lf 68726792429645) (lf 3375485)) (node (lf 8560118005452542083208) (lf 6510223437) (lf 17114833147) (lf 16644333688))) (node (node (node (lf 13221798021) (lf 139654620758136) (lf 13221798021) (lf 13221798021)) (lf 846777897163571364) (lf 139103322218709) (lf 3211559)) (node (lf 7674638256168252850316) (lf 8523341871) (lf 130307766132933) (lf 3293533)) (node (lf 999903581216882830) (lf 1925327) (lf 110621361574202983892762670) (lf 11275468816)) (node (lf 1925295) (lf 981901281160872082) (lf 141304224653501) (lf 17047027838))) (node (node (lf 13355901063) (lf 104465551376534) (lf 69825364451415) (lf 3473717)) (node (lf 696373) (lf 1728707) (lf 131407277777063) (lf 3391845)) (node (lf 10773132750418740527108) (lf 15906480325) (lf 1007715) (lf 13087506460)) (node (lf 11611185293) (lf 1540278906820018198) (lf 141304358985951) (lf 15436636262))) (node (node (lf 9887797121271134789636) (lf 16845873339) (lf 123710025212121) (lf 3342661)) (node (lf 120407060603027) (lf 1630279) (lf 1925227) (lf 3441009)) (node (lf 11745435815) (lf 14966989007) (lf 3080313) (lf 1597603)) (node (lf 16040468655) (lf 14967070875) (lf 141304291852512) (lf 15301640278)))) (node (node (node (node (lf 873787397950718084) (lf 15435915366) (lf 873787397950718084) (lf 873787397950718084)) (lf 1482931) (lf 68725718491165) (lf 3522833)) (node (lf 13892968591) (lf 103916399665309) (lf 1859683) (lf 3490133)) (node (lf 12819112087) (lf 647245) (lf 130307497500845) (lf 3473789)) (node (lf 483373) (lf 123709085573265) (lf 17114816699) (lf 17046986878))) (node (node (lf 2617319431) (lf 103366442524836) (lf 139103053717709) (lf 3326247)) (node (lf 14161207443) (lf 17114325179) (lf 1062977070778040516) (lf 3318163)) (node (lf 123705863938193) (lf 5436448837) (lf 140203773255855) (lf 9664380944)) (node (lf 1417261) (lf 119311307530437) (lf 1153060609606779068) (lf 123157382692916))) (node (node (lf 1140924423) (lf 136901614280873) (lf 15101321435) (lf 3326271)) (node (lf 1237015) (lf 6778626117) (lf 1071984270166999238) (lf 3539301)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 811059) (lf 125354795368476)) (node (lf 15906218125) (lf 16644776148) (lf 140204578824383) (lf 16913031292))) (node (node (lf 112710479126669) (lf 9224227824150620029082) (lf 141302345490641) (lf 3424585)) (node (lf 6241624093) (lf 5839052807) (lf 1007723) (lf 3359091)) (node (lf 11745419399) (lf 16040714439) (lf 141303956185305) (lf 1335382)) (node (lf 16040583343) (lf 1810525) (lf 3195139) (lf 16643981398))))) (node (node (node (node (node (lf 155655) (lf 15033262176) (lf 155655) (lf 155655)) (lf 3288702993) (lf 51133398294557) (lf 3326211)) (node (lf 918828891648401540) (lf 68723570860085) (lf 123709890896033) (lf 3195211)) (node (lf 121506572230797) (lf 127007486173319) (lf 1941613) (lf 3424633)) (node (lf 128105521160359) (lf 8781650092566125265038) (lf 136904768684216) (lf 15435874339))) (node (node (node (lf 565253) (lf 16643981419) (lf 565253) (lf 565253)) (lf 12550824083) (lf 123709890978005) (lf 3522841)) (node (lf 114908697059469) (lf 139100905971869) (lf 1876069) (lf 3490135)) (node (lf 14966546583) (lf 1486246157188972620) (lf 8523735143) (lf 3408255)) (node (lf 10994736881380318609442) (lf 5839167571) (lf 68726792364093) (lf 15033761888))) (node (node (lf 4765048839) (lf 12416508055) (lf 9298167940976811278492) (lf 3309867)) (node (lf 696339) (lf 4228358193) (lf 1892455) (lf 3473761)) (node (lf 811043) (lf 7315628109) (lf 7449747505) (lf 136349106503696)) (node (lf 7315234853) (lf 120960574963908) (lf 69827243532351) (lf 136351522422836))) (node (node (lf 92918464454789) (lf 4228341811) (lf 1144037465621479630) (lf 3473729)) (node (lf 188425) (lf 11953940565911115702276) (lf 136904835916005) (lf 3506535)) (node (lf 125906229502117) (lf 6375989319) (lf 2056371) (lf 138548935098396)) (node (lf 7449485359) (lf 8255152219) (lf 1148555359906676926) (lf 126458065109076)))) (node (node (node (node (lf 1335429) (lf 139653010145376) (lf 1335429) (lf 1335429)) (lf 97318390276241) (lf 53332555767837) (lf 3514795)) (node (lf 96216999387271) (lf 8389107765) (lf 141302345441441) (lf 3342667)) (node (lf 990895282853224602) (lf 5436399625) (lf 8389501005) (lf 3539321)) (node (lf 6789194545579406164104) (lf 6510223439) (lf 8389615675) (lf 1335403))) (node (node (node (lf 13221568645) (lf 17046683755) (lf 13221568645) (lf 13221568645)) (lf 4094074917) (lf 121510733455517) (lf 3227941)) (node (lf 6493974569610265067656) (lf 1135011022429847708) (lf 1603340847750594596) (lf 3178845)) (node (lf 999903581619568790) (lf 1925325) (lf 8523735087) (lf 85771570872336)) (node (lf 1925293) (lf 14698586323) (lf 1711436585126035516) (lf 1925288))) (node (node (lf 11208351879) (lf 104465954128022) (lf 53332690001999) (lf 3309875)) (node (lf 696349) (lf 21475328048) (lf 1612345298024710182) (lf 3309923)) (node (lf 1859747) (lf 15906513101) (lf 1657385143260282928) (lf 10940022812)) (node (lf 12685025453) (lf 52232641372183) (lf 1720444884831944766) (lf 1597526))) (node (node (lf 92368641532036) (lf 12819341499) (lf 193520556818524) (lf 3178821)) (node (lf 10537361555) (lf 125908377182341) (lf 128108541542568) (lf 3285391)) (node (lf 8412490009117514285188) (lf 7449731087) (lf 137454121795762) (lf 12080021539)) (node (lf 7449600047) (lf 16846135515) (lf 141304224751841) (lf 138552693194836)))) (node (node (node (node (lf 1597575) (lf 136354743648356) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 68725718556749) (lf 3326221)) (node (lf 113811198713999) (lf 68723570810925) (lf 9445746397716005126304) (lf 3391829)) (node (lf 10805797015) (lf 180324605132808) (lf 110016824868412175078228012) (lf 3391869)) (node (lf 8560118009301034123400) (lf 794705) (lf 16980599003) (lf 16912449571))) (node (node (node (lf 882795696314450053) (lf 139654889193596) (lf 882795696314450053) (lf 882795696314450053)) (lf 103366442524850) (lf 123709890928797) (lf 3227943)) (node (lf 7674638256168252850312) (lf 1432213954964701230) (lf 130307766132901) (lf 3342685)) (node (lf 10805813393) (lf 1794243) (lf 140203773452495) (lf 98965710602256)) (node (lf 1532067) (lf 1744981) (lf 139104127525053) (lf 13087703092))) (node (node (lf 13356032135) (lf 12416622761) (lf 69825364418639) (lf 3522869)) (node (lf 5704491013) (lf 1859779) (lf 128108608413863) (lf 3424613)) (node (lf 10773348923200854310916) (lf 13758931085) (lf 1007699) (lf 116558702215196)) (node (lf 15906218149) (lf 1540282755446259734) (lf 141304358985919) (lf 1597547))) (node (node (lf 86321394720901) (lf 16845889723) (lf 123710025179345) (lf 3293511)) (node (lf 981886983818403986) (lf 5839118407) (lf 893035) (lf 3457393)) (node (lf 127005338443943) (lf 16040730831) (lf 3080313) (lf 14227767331)) (node (lf 12819226791) (lf 14698569883) (lf 141304157634784) (lf 15435874390)))) (node (node (node (node (lf 1089541) (lf 15772467302) (lf 1089541) (lf 1089541)) (lf 12550840499) (lf 105181121531399715726983244) (lf 3277077)) (node (lf 1187857) (lf 139100906021045) (lf 6913040483) (lf 3359063)) (node (lf 14966595735) (lf 745549) (lf 139104127393965) (lf 3506557)) (node (lf 385059) (lf 123709085556881) (lf 16846119099) (lf 12080971828))) (node (node (lf 4764803079) (lf 12819308723) (lf 121510330736797) (lf 3162411)) (node (lf 14161240211) (lf 1564847) (lf 1062977070778040484) (lf 3342687)) (node (lf 1335331) (lf 6241787981) (lf 1076488969238724782) (lf 123154966773776)) (node (lf 3288703013) (lf 121510599237829) (lf 1139548160517701820) (lf 125356405981236))) (node (node (lf 73735) (lf 136351858458792) (lf 15101321423) (lf 3350935)) (node (lf 5838659603) (lf 6778691653) (lf 1071984270166999206) (lf 3359079)) (node (lf 99517145063557) (lf 1695823) (lf 679987) (lf 126454307012636)) (node (lf 8707709976289488437388) (lf 16644833497) (lf 1153061709118554334) (lf 17047249022))) (node (node (lf 112711552868493) (lf 1548349) (lf 141302345490593) (lf 3457353)) (node (lf 10478164998020038606860) (lf 6912794631) (lf 1941739) (lf 3391859)) (node (lf 15503581351) (lf 13893165199) (lf 141303956054201) (lf 15033172003)) (node (lf 16040452239) (lf 53332555817045) (lf 3227907) (lf 16912449622))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15772418144) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 401453) (lf 68725718605853) (lf 3350935)) (node (lf 1171471) (lf 68723570860061) (lf 141302345474209) (lf 3244363)) (node (lf 121508719730829) (lf 126457663250626) (lf 8389501029) (lf 3449251)) (node (lf 101716705222821) (lf 1712209) (lf 2056315) (lf 15436374118))) (node (node (node (lf 4630814725) (lf 16644923512) (lf 4630814725) (lf 4630814725)) (lf 1482805) (lf 139103322218715) (lf 3244315)) (node (lf 114910844559503) (lf 139100905906333) (lf 55531981545509) (lf 3539287)) (node (lf 14966841499) (lf 1695949) (lf 7449927759) (lf 3441023)) (node (lf 1433773) (lf 6107603027) (lf 1711436586065690716) (lf 15302197348))) (node (node (lf 10134560903) (lf 12013854871) (lf 1826911) (lf 3326251)) (node (lf 5704491027) (lf 175926021685296) (lf 61029808365607) (lf 3490145)) (node (lf 1351843) (lf 100344827939109294114897932) (lf 7315529777) (lf 138548129792016)) (node (lf 4094009357) (lf 120960776315076) (lf 69826438225983) (lf 138550545711156))) (node (node (lf 79174032212100) (lf 4228341787) (lf 1843297) (lf 3506497)) (node (lf 18790662152) (lf 125908377247941) (lf 128108608659625) (lf 3539303)) (node (lf 125905692565637) (lf 7449731143) (lf 1859795) (lf 139648446742556)) (node (lf 4228243495) (lf 8255168603) (lf 141304359002361) (lf 14227955796)))) (node (node (node (node (lf 1597573) (lf 126459138850916) (lf 1597573) (lf 1597573)) (lf 97318457409704) (lf 68725987057741) (lf 3547567)) (node (lf 113809185431687) (lf 4094009373) (lf 9445746397716005191888) (lf 3490125)) (node (lf 8117414157133615939724) (lf 5436383241) (lf 8389500973) (lf 3187075)) (node (lf 8560118009301034123428) (lf 6510223437) (lf 8523833435) (lf 1925283))) (node (node (node (lf 11074117765) (lf 17047576702) (lf 11074117765) (lf 11074117765)) (lf 1387141674136125476) (lf 139103053766813) (lf 3309861)) (node (lf 7674566190327676371080) (lf 1564735) (lf 1603336999258325028) (lf 3244381)) (node (lf 999903581619568782) (lf 1695939) (lf 69826438291535) (lf 9663963152)) (node (lf 1433763) (lf 14295916691) (lf 139105067180221) (lf 16644374648))) (node (node (lf 13355835527) (lf 101167016493206) (lf 69825498701911) (lf 3375413)) (node (lf 434181) (lf 1614019) (lf 1612349146650951718) (lf 3342691)) (node (lf 1351717) (lf 14027432077) (lf 202317522141232) (lf 11275567132)) (node (lf 15906250925) (lf 1540282755446358086) (lf 1720444884026638398) (lf 15033983072))) (node (node (lf 1155085) (lf 12685107379) (lf 193520556818512) (lf 3227973)) (node (lf 12550643867) (lf 954875284410613892) (lf 136355080093864) (lf 3375473)) (node (lf 1368103) (lf 100949364644900102929432590) (lf 2039929) (lf 12080930868)) (node (lf 11879702695) (lf 14832853147) (lf 141304291885304) (lf 139652204838996)))) (node (node (node (node (lf 1335443) (lf 138553766936676) (lf 1335443) (lf 1335443)) (lf 3959857203) (lf 51132995575837) (lf 3211535)) (node (lf 11745222791) (lf 68723570810909) (lf 9445746397715736690848) (lf 3424597)) (node (lf 14966595739) (lf 180325276237832) (lf 139104127590605) (lf 3416479)) (node (lf 8560118009301034107016) (lf 663569) (lf 16980598971) (lf 16912769148))) (node (node (lf 1105927) (lf 101167217918116) (lf 123709890863261) (lf 3260711)) (node (lf 7674638256168252833928) (lf 1564859) (lf 128108474179749) (lf 3211615)) (node (lf 15100813469) (lf 1053962173398220994) (lf 140203773452463) (lf 13087408144)) (node (lf 1925307) (lf 6241820741) (lf 1153060609606910172) (lf 116560312827956))) (node (node (lf 7305658333200028598407) (lf 16711622837) (lf 12913288357932669026382) (lf 3211583)) (node (lf 5704687621) (lf 1613893) (lf 127008828350631) (lf 3457381)) (node (lf 99517413531813) (lf 15906611405) (lf 1007667) (lf 10469687324)) (node (lf 12684992653) (lf 136904298930389) (lf 141304358887647) (lf 1925315))) (node (node (lf 95117487743109) (lf 12550824091) (lf 141302345490649) (lf 3375433)) (node (lf 1286173) (lf 6912860231) (lf 909419) (lf 3482023)) (node (lf 11342766215) (lf 14027448463) (lf 3080313) (lf 14228414548)) (node (lf 11745419407) (lf 16846119067) (lf 3162371) (lf 876630)))) (node (node (node (node (lf 73733) (lf 136354877866086) (lf 73733) (lf 73733)) (lf 12148170899) (lf 105180088500219139439820828) (lf 3375385)) (node (lf 10035244958226898321416) (lf 139100906021021) (lf 13060772241828668530722) (lf 3408215)) (node (lf 14966595727) (lf 876621) (lf 1067481769849749676) (lf 3539325)) (node (lf 483375) (lf 123159329751244) (lf 9372081034554964132026) (lf 1597608))) (node (node (lf 1543626759) (lf 12416606375) (lf 139103053717661) (lf 3195179)) (node (lf 945853788618670227) (lf 17114325167) (lf 1044961022799544484) (lf 3375457)) (node (lf 303139) (lf 7315529805) (lf 1144045712696787118) (lf 125353990062096)) (node (lf 4094042157) (lf 990910679573217476) (lf 1153060608667254972) (lf 126455917625396))) (node (node (lf 73733) (lf 1531963) (lf 17114603743) (lf 3375425)) (node (lf 5838659591) (lf 5704818693) (lf 1044962122311188646) (lf 3408231)) (node (lf 125906229469349) (lf 5436465223) (lf 1666398938913718322) (lf 10469859356)) (node (lf 1433647) (lf 1794139) (lf 1153061709118554302) (lf 14227783764))) (node (node (lf 95118293049477) (lf 4094124085) (lf 123709890961617) (lf 3490121)) (node (lf 103914654638235) (lf 56630687948871) (lf 1958123) (lf 3252619)) (node (lf 15503515783) (lf 16040845519) (lf 140754200363224) (lf 15033720928)) (node (lf 8781505959783715618958) (lf 68725987057755) (lf 3252619) (lf 17046683734))))) (node (node (node (node (node (lf 1106053) (lf 136354475212896) (lf 1106053) (lf 1106053)) (lf 401425) (lf 53332555767885) (lf 3416479)) (node (lf 1216014783430647814) (lf 4094074925) (lf 141302345441489) (lf 3260747)) (node (lf 846764701413228684) (lf 113263053914246) (lf 7315693645) (lf 3473785)) (node (lf 128105521225897) (lf 6510223439) (lf 8523849851) (lf 876579))) (node (node (node (lf 9463472261) (lf 16912449643) (lf 9463472261) (lf 9463472261)) (lf 33538661834789) (lf 123709890977949) (lf 3522845)) (node (lf 97316510998665) (lf 851282596235411612) (lf 59930162274341) (lf 3359067)) (node (lf 855771900466610318) (lf 1679555) (lf 7449927727) (lf 3473791)) (node (lf 1417379) (lf 6107619411) (lf 1711436586065690684) (lf 15436415078))) (node (node (lf 11208302727) (lf 12819161239) (lf 53332690034775) (lf 3195187)) (node (lf 237573) (lf 21475344444) (lf 1612349146651181126) (lf 3514795)) (node (lf 1368227) (lf 14027432133) (lf 202317522370640) (lf 139647641436176)) (node (lf 7315365933) (lf 52232641470535) (lf 1720444884832075870) (lf 139650057355316))) (node (node (lf 92368171745412) (lf 8254906427) (lf 53332690051153) (lf 3522881)) (node (lf 1269787) (lf 117111747289221) (lf 136904835915945) (lf 3309933)) (node (lf 125906229436549) (lf 5302181903) (lf 1859763) (lf 1376291)) (node (lf 7449468967) (lf 104576584825608357357961242) (lf 141304359002337) (lf 15772319828)))) (node (node (node (node (lf 1204359) (lf 15301697636) (lf 1204359) (lf 1204359)) (lf 97318457376912) (lf 53332555702301) (lf 3383707)) (node (lf 11745239183) (lf 8389107757) (lf 8302034753247350751392) (lf 3359055)) (node (lf 990895282651873420) (lf 180325276237892) (lf 7315497005) (lf 3219847)) (node (lf 8560081976655523119240) (lf 663629) (lf 8523833403) (lf 16643981347))) (node (node (node (lf 13221601413) (lf 138555109113976) (lf 13221601413) (lf 13221601413)) (lf 103916265447589) (lf 123709890928845) (lf 3326245)) (node (lf 7674638247921714299016) (lf 8523341883) (lf 1603340847750348836) (lf 3277149)) (node (lf 999903581619536014) (lf 1794255) (lf 69826438291503) (lf 10939924496)) (node (lf 1532079) (lf 14698569875) (lf 141304224653533) (lf 16912810108))) (node (node (lf 11208417415) (lf 104465954029718) (lf 69825498701903) (lf 3391797)) (node (lf 696325) (lf 1630403) (lf 131407277777095) (lf 3375461)) (node (lf 55528894341157) (lf 14832738501) (lf 202317387923504) (lf 98966515908636)) (node (lf 12684992677) (lf 1540282755446358038) (lf 141304358985967) (lf 15302418532))) (node (node (lf 9887797121270329483268) (lf 12685107355) (lf 193520556802128) (lf 3293509)) (node (lf 14698127515) (lf 1026932878448541828) (lf 136355080077480) (lf 3408241)) (node (lf 1324083581831888902) (lf 14027448519) (lf 3080313) (lf 1597475)) (node (lf 12819243183) (lf 16846151899) (lf 141304291885280) (lf 15033172054)))) (node (node (node (node (lf 1597587) (lf 139653278580836) (lf 1597587) (lf 1597587)) (lf 11289668610479358230546) (lf 68725718556701) (lf 3457297)) (node (lf 13892706439) (lf 68723570745373) (lf 9445746396616225063072) (lf 3473749)) (node (lf 10805764239) (lf 180325276221448) (lf 139104127590573) (lf 3441021)) (node (lf 385069) (lf 6510223377) (lf 17114816731) (lf 17046683683))) (node (node (lf 1543577607) (lf 103366241173668) (lf 139103322218653) (lf 3309863)) (node (lf 188435) (lf 17114325179) (lf 130307497435301) (lf 3277151)) (node (lf 15100813457) (lf 1679437) (lf 131407143362735) (lf 116557896908816)) (node (lf 1053944579064430754) (lf 1531274456545771588) (lf 1153060609606910140) (lf 12080300084))) (node (node (lf 1122313) (lf 16711622825) (lf 12913288357382577635406) (lf 3277119)) (node (lf 10182981059645553131524) (lf 5704884293) (lf 131407143297191) (lf 3506533)) (node (lf 95119098552453) (lf 15906480269) (lf 811091) (lf 123155772080156)) (node (lf 15906349229) (lf 15034163412) (lf 141304358887615) (lf 16644595832))) (node (node (lf 95118293082253) (lf 16845856923) (lf 123710025179297) (lf 3408201)) (node (lf 4093878285) (lf 6912925767) (lf 876643) (lf 3539313)) (node (lf 15503532199) (lf 14966972615) (lf 3080313) (lf 704547)) (node (lf 16040452263) (lf 9224371956933029675162) (lf 3187075) (lf 1925206)))) (node (node (node (node (lf 4630585349) (lf 138553901154406) (lf 4630585349) (lf 4630585349)) (lf 1532083) (lf 105181121531399715726917660) (lf 3424537)) (node (lf 10035389090457605750792) (lf 103915996946589) (lf 15504023779) (lf 3424599)) (node (lf 10403111055) (lf 745551) (lf 1135037413930401964) (lf 3359103)) (node (lf 483363) (lf 114912791199888) (lf 2072701) (lf 14228455508))) (node (node (lf 2617434119) (lf 12819308711) (lf 139103053652125) (lf 3244331)) (node (lf 237587) (lf 2089151) (lf 1062975421309026468) (lf 3408225)) (node (lf 319523) (lf 6241755205) (lf 7449976913) (lf 126453501706256)) (node (lf 7315267629) (lf 120960776315090) (lf 2089087) (lf 12080472116))) (node (node (lf 139273) (lf 4228358203) (lf 17114587355) (lf 3408193)) (node (lf 1237139) (lf 6778560517) (lf 1071984270166769830) (lf 3424615)) (node (lf 125905424130181) (lf 6376005711) (lf 2056419) (lf 15771861020)) (node (lf 3288719399) (lf 6376104027) (lf 1153061709118423230) (lf 123159530176596))) (node (node (lf 112710479093893) (lf 4094124061) (lf 141302345474265) (lf 3539273)) (node (lf 121506840682651) (lf 56630687883271) (lf 1925347) (lf 3375481)) (node (lf 8486285992611741450374) (lf 14966972559) (lf 140754200363192) (lf 15301640227)) (node (lf 1450033) (lf 53332555816989) (lf 3260675) (lf 125359358771296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf3241ac2f70799 0x92a41bc2fd0896 0x56c11c48398432 0x20f62c385ca9077) (w 0x41a41fc3a3079d 0xeda420c1cf03a2 0x172a421c5a50aa6 0x1c5436848458aa6)) (q (w 0xf4a424c6ef108f 0x39430e860f0d36 0x2136390869a9097 0x1afc427c7150e25) (w 0x214e23585a510a3 0x172242ac56709b5 0x213430e48578a46 0x216602f80e5079e))) (q (q (w 0x216e22d84590669 0x16d442ec561077d 0x21862c885b490bf 0x1c44431c7210e3d) (w 0x219e42786ee90cb 0x3ca434c5470b4a 0x18d2435c221043e 0x179443046358dd6)) (q (w 0x1f0c3e287c710db 0x21c624d84c690df 0x21ce38f87210dfd 0x1c5432f48758ae6) (w 0x21e6387868290ef 0x1af243dc5910b71 0x11b438f887d8e42 0x183c37c855c90ff)))) (q (q (q (w 0x164415085b88df3 0x1bd435048818bce 0xafc12748838dc2 0x221e15f824a910b) (w 0x15ca444c7150d25 0x1a6a445c6090e06 0x1b1c362487d90fa 0x11b4332c665111b)) (q (w 0x224643b864e911f 0x171a34ac7050d29 0x22561e688938aa6 0x221a44bc5910b6d) (w 0x20440db48998432 0x226e0a2815502ba 0x1c4244ec5e710f5 0x5540db489f8e42))) (q (q (w 0xfe428185ba9143 0x229639086ec9147 0x21242a748a78db6 0x15cc30587089153) (w 0x1af4236460b8d8a 0x190c35c86888d8b 0x8ca455c1a30646 0xdac44a48ad843a)) (q (w 0x55411c436786ce 0x68c302864486d7 0x193c38a87008c8b 0xa8c2dc48af8ae6) (w 0x22ce15682c89163 0x8ca45ac43d077d 0x7240db48b78432 0x193e38a864e9173))))) (q (q (q (q (w 0x1f5e3c887d70031 0x22ee36a86f50d2d 0x8ca45ec17709bd 0x5c412748bf8546) (w 0xade15b81b69183 0x1a62461c5690785 0x9642bf46998d8e 0x5140a38190918b)) (q (w 0x23263828702918f 0x23362b888cb8cc2 0x1c8436d48cf8592 0x172a469c6cf11a3) (w 0x15a412648d58b1a 0x190e32181a291af 0x22962e488a50e3d 0x3c61d780f107ed))) (q (q (w 0xebe0a381490499 0x1c5a45fc219117d 0x1cc05548d98e0a 0x237643285a691b7) (w 0x147a43bc8770e25 0xfc423148df86a2 0x4bc093837707e3 0x1a7e382869e91c3)) (q (w 0x19e2471c3cd0e4a 0x239e36088e58e0a 0x176a474c46d062a 0x1bf42fd48eb8b22) (w 0x23be002863f11db 0x12e425e81d30a3d 0x23ce15081b691e3 0x23ca47ac3f90785)))) (q (q (q (w 0x23de11988f38536 0xc8c00288ed0d09 0x4c4099886a91db 0x16a2435c24b025e) (w 0x16a247cc6070e26 0x23f623788fb90a2 0x23c2450c8a10469 0x37c00c48ff85d6)) (q (w 0x240e37e86849203 0x8d2482c5510955 0x11341e649078432 0x242e28a84ba9213) (w 0x6da486c27b0465 0x180a487c29d054a 0x87405e46038c0a 0x12f40e688de8c0b))) (q (q (w 0x9640ae84bb032a 0xedc2ab84a8832b 0x1b4630386930da2 0x8cc15a81cf036d) (w 0x237e10c8839046a 0x1c42488c21f0ad5 0x1b1c3514913909a 0x245610f81b68d47)) (q (w 0x183c48bc6bd08d5 0x246e1e689198d36 0x11b248ec5870b49 0x2144237491f8726) (w 0x11ac33282c69243 0x24961c9846e9247 0x249e38986070d7e 0x178247dc8fb08d5)))))) (q (q (q (q (q (w 0x15fc1838377047e 0x134c26b8053059e 0x24ae1bb83069253 0x169a496c599036d) (w 0xa2c165892f90ee 0x24ce0bb87a09263 0xa2c49ac50d0b4d 0x9dc1bd8130926f)) (q (w 0xf341d0856b0b3a 0xddc35e860f0d36 0xc1c236832f0662 0x167c17882cf0726) (w 0x8fc121823d089a 0x24e649984d500a6 0x1ec249dc6c70cf9 0x188a49cc1771272))) (q (q (w 0x5dc3cf46238c1a 0x24e64948938927b 0x11b249fc0d901c9 0x24e42bf4941872e) (w 0xb6c1db493989a6 0x2516065874e9287 0x124a3c6950e2d 0x16924a4c5fd0bf6)) (q (w 0x1414254494b8a0a 0x253e076812a929b 0x1eea4a8c27b0b51 0xd042d2495385b6) (w 0x5ec48a824a92ab 0x19e41874957828e 0x11bc4acc6c10c12 0x257610c823092b7)))) (q (q (q (w 0x255c10f82730ad5 0x257e0bd8147036e 0x6da4b0c21d0031 0xe4c18a496382e6) (w 0x194e306865292cb 0x2572477c8ef0345 0x954483496782c6 0x239e473846e92d3)) (q (w 0x1e6a4b5c2d50979 0xe4c187496d81a2 0x25c631f81a292df 0xc8a4b9c5510951) (w 0xa640db46858d0a 0x56c4b04975853e 0x22824b0c2390466 0x2286280856304e2))) (q (q (w 0x1c4c1db85530b51 0x1bca349c6070d26 0x25de36186f38dea 0xe4c473c8e712c9) (w 0x254c1c9895a92cb 0x25ee07783f692f3 0x1ec24bec59708be 0x211c33b497f82ee)) (q (w 0x260e09980b49303 0x199c2a7860d0ded 0x261601480668c1b 0x8ca4c3c0cb0e99) (w 0x1bd433d4989839e 0x25124c5c6210cf7 0x9544ae494581a2 0x263e33082c8931b))))) (q (q (q (q (w 0x1cc24c8c0ed04f1 0x95441c499380be 0x265e28b84ba932b 0x124ccc407076d) (w 0xb2a2fac5f70bea 0x25d411945f78cbe 0x267610c82551337 0x160a4cfc0b90ad5)) (q (w 0x1eba4d0c25507ae 0x102c23549a382ee 0x269e06c83d2934b 0x11144d4c2bf0bc5) (w 0x86412a82329357 0x3641568994935b 0x24b6280892c935f 0x8ca4d8c0cb0ec9))) (q (q (w 0x5ec4ce495192a2 0x3bc19a499d828e 0x187e382861e9367 0x24224dac1770f35) (w 0x268248cc44d1232 0x26d41d984d308ca 0x16442ee49a181a2 0x26de1678306936b)) (q (w 0x124dcc6bd123d 0x18fc2fe85fb019a 0x6e43b3879b0346 0x14042ca84f5036e) (w 0x15ac2e382af0562 0x154c1d4884501ba 0x1c7c1e683d30742 0x11344dc860f0d36)))) (q (q (q (w 0x8f412a84d505e2 0x1ec4269857f028e 0x15fc0bd823f136a 0x24cc0bb84d709a6) (w 0x17f64d0893c8bf7 0x24241e989af1089 0x18fe226869b0e3e 0xc4249ec44d1265)) (q (w 0x1cc402f83c305aa 0xab43a6886b087a 0x21141d080c901b2 0x1c7c33c890907a6) (w 0x1b0430786090d36 0xe4c3cd846d0d7a 0xdec197817705e2 0x14c167830706ee))) (q (q (w 0x1dc09981108623 0x15ec18887a08c13 0x5dc2fd85fd127a 0xe8445a874c8623) (w 0x183c34d89090192 0x1e6c1c9846d0d7a 0x2564236460f85e2 0x183c499471f8726)) (q (w 0xc440bb85fd127a 0xc462fd85e512fe 0x5cc12c88f312c1 0x179441687b1028e) (w 0x23da307c2cf00a6 0x18fa499c1470432 0x113423686bd0e42 0x5dc17883930f42))))))) (q (q (q (q (q (q (w 0xc462fd83110c1e 0x178c1d089190f61 0x6dc138826b0ad6 0x8cc3a681cf0822) (w 0xbc410c899d12d2 0x1eac26a84d7028e 0x1e84183837702f6 0x5dc3d782cf00a6)) (q (w 0x12f2183c2550622 0x3f409845fb85d6 0x75c13882aa81fb 0x18fe2df85ee8c1f) (w 0x42a48cc28b0b4d 0x14c4db493d81d6 0x258628287a492b3 0x26761e9887d08d9))) (q (q (w 0x92a4c5c98b01c9 0xbac1e249a18426 0x268e18889a2935f 0xddc2e883ef08c5) (w 0x6a42e9859c87df 0x1584280895f0496 0xbac48044638ac6 0x15841e18961059e)) (q (w 0x16142d485a707f2 0x174e16a896e8ba3 0xf0c480c3f91249 0x181c33b86bf0ba6) (w 0xa2c17885d10e26 0x3fc09745d18ac2 0x8fc1df84430262 0xdec2e884630af6)))) (q (q (q (w 0xfbc4ac8325065e 0x14c0a384650ac2 0x5dc2fe831109aa 0x26a42f740ff9346) (w 0xc4426b80ff08ca 0x11343d840ff86ee 0x8842b543ef8f42 0x3ac05e4443875a)) (q (w 0x13561d6822108c7 0x5dc18380ff0f35 0x15fc12b87ae81ff 0xc4426980ff1272) (w 0x267207fc053136e 0x3bc08543078726 0x9dc13a856a8623 0x9de167892a84eb))) (q (q (w 0x1ad226bc87d08d1 0x174622b832310f2 0xaaa2e9c26f0551 0x11742ed45fd839e) (w 0x1c4e12a857e8c0f 0xf5443cc0d10fd9 0x202c38987c70afa 0x24a607f84d31252)) (q (w 0x4bc095837b1365 0x12ea495c2cf10b6 0xf1249cc4bd06a2 0x140c2a4495985aa) (w 0x258614882ca92bf 0x25fc2f481770f45 0x1b3a494c0ff1252 0x22942a4497f8e42))))) (q (q (q (q (w 0x268e2ab84c6914b 0xf542c049b387a2 0x26f61ca83149377 0x171a4dfc08f0165) (w 0x127c26e49c18a46 0x4424e2c4e31387 0x14d40db49c780ee 0x272e46c86d29393)) (q (w 0x1b8a4e6c4af0b4e 0x11742ef49cf8d8e 0x169c44f86da93a3 0x1b6e24d85050992) (w 0x133444fc88307a1 0x19f64e7867c93a7 0x273e02880530499 0x14f24eac14d0471))) (q (q (w 0x260418949d786f2 0x276e0e8811093b3 0x14b6296852f1155 0x136a4eec5570995) (w 0x1c1437849df893e 0x278e376854c93c3 0x27962c385230db5 0x131a4f3c8490a91)) (q (w 0x1c1436949e98aa2 0x22ee45d84a88da7 0x216e3d987c110b5 0x169a370c6f50dc1) (w 0xbc427049eb8a0a 0x27324f7c52113db 0x1b524e6c2db0a0a 0xfe41e246d58dea)))) (q (q (q (w 0x27ce271858293e3 0x8d4119826b0bf9 0x19e64f086788bfb 0x8ca4fac08f03f9) (w 0x9224fbc5b90ac6 0x236438149f982f6 0x27ee2b785a911b3 0x213437f49fd8b0e)) (q (w 0xbdc2b783d313ff 0x15bc4ff83ce9403 0x12b2502c3a31407 0x3b40854a0785aa) (w 0x282e29187e29413 0xf44256897f0d35 0x1a6e24d82f705b6 0x137245cc1ef1171))) (q (q (w 0x1114097497f8092 0x1694433854e941b 0x180e3018004941f 0x1332508c587141d) (w 0x23c0974a1385ee 0xade15e82b6942b 0x8d250bc1af0555 0x7dc1244a1982ce)) (q (w 0x164415e85dd1437 0x20e40f9824c943b 0x19e418a4a1f8432 0x28861ca85230a9a) (w 0x8d2511c49b0991 0x278438149899312 0x2786156824e8e07 0x148c2a44a2582da)))))) (q (q (q (q (q (w 0x199e3348666944f 0x4ba514c2ad0491 0x28ae15d824f03ea 0x20e2516c3950a9d) (w 0x126c2654a2f856e 0x16142dd4a3185ee 0x7241064a338a06 0x237e50f88de946b)) (q (w 0x23ca51bc5870b51 0x2ba50ec219143a 0x13c1244a3983a2 0x1b7e38286de9477) (w 0x1362382c431077d 0x161c4e64a3d893e 0x237646e883c947f 0x19b2520c5870b91))) (q (q (w 0x177a481c3231206 0x290e49681b70572 0x5aa522c2db1029 0x291e0a2802d03a2) (w 0x14ea2cec5010b39 0xb3c182453b89fa 0x128616984a0860b 0xbb21d8c2d10761)) (q (w 0xb3417742ed859a 0x5fe0a3817e85df 0x147229ec4fd0a79 0x13ec28f451d89f6) (w 0x5ae0a2816a8a3f 0x183a0b4c14502d1 0x51445c460f8b5a 0x275e27e89d69173)))) (q (q (q (w 0x5ba289c4f30a25 0x50410b416f827e 0x54609e8150842f 0x1272298c4f50a61) (w 0x4f40a9449d89ee 0x29262f589ba82a7 0xd9a495c1351255 0x13d4296436788a6)) (q (w 0x180630080048a5b 0x122fcc5f90009 0x18ec0d140058bfe 0x18ee31e81a28bff) (w 0x85a0d1c6410345 0x191c10b463d8c92 0x85e32582168c83 0xc8a323c6810645))) (q (q (w 0x1a1c19146498d06 0x1a0634483228c97 0xd12191c68b0645 0x1a3c1b643458d1a) (w 0xdb6348836c8d07 0xf9a343c6a707cd 0x1b3424e43e78d52 0x1276365849c8d13)) (q (w 0x1a0a2aec6fb0ab9 0x1c8434346838e42 0xf9e38a83e68d0f 0x185a2aec7150ab9) (w 0x1bd41b646178dea 0xd16363834486db 0x1862313c6690c4d 0x1c342ff46198cd2))))) (q (q (q (q (w 0x191e38686468bff 0x18ea2fcc70f0bf1 0x1c3c320463b8e1e 0x192638786488c83) (w 0x18ca315c6fd0c55 0x1bf433646338dfa 0x1637580048cd3 0x192a0d1c6eb0345)) (q (w 0x1ae4337464b8dd6 0x19be35c86728cdb 0x1802339c6b90d61 0x1ae434046018d72) (w 0x196632d86588d03 0x18e2317c65b0c5d 0x196c30946398cb6 0x196e3ea80188c27))) (q (q (w 0x62196c32d0031 0xb3400c42d185a2 0x1a2e3b78018859b 0x62346c7d30031) (w 0xb4c00c42cf859e 0xc9e193801885a7 0x62199c3330031 0x1f3c00c468f8f3a)) (q (w 0x1a9e3e480188d23 0x62354c7d90031 0x1f2c00c46b18fb6 0x1b1e3e880188d73) (w 0x62365c7cd0031 0x1cd400c46cd8f66 0x663a880188dd7 0xcd200bc0170669)))) (q (q (q (w 0x3419a46f58ee2 0x4e0098334801b 0x196a19ac78d0de9 0x52c250465b8f1a) (w 0x1a2e09d868a8943 0xb4a346c78b0d19 0x50c34442d38296 0x12760a1849c8d13)) (q (w 0x1a42347c7690d1d 0x1dd435346918f02 0x1aa63ca86a88d4f 0x1ae2358c7990d61) (w 0x1e1436346b98ef2 0x1b2e3be86ca8d8f 0x1baa366c76d0d99 0x1d2c00c46eb8e5e))) (q (q (w 0x1bd64ab824e8033 0xb2a0cac4e90329 0xa40b546fb919a 0x1f5a37ec2351312) (w 0x20940068013002e 0x1c3e0bb84dc8e1b 0x16e238ac5fd0491 0x1cbe28e872183ae)) (q (w 0xf1439ac3510ac2 0x1d46218885f077e 0x16644c482ab0465 0xadc125476f8ac6) (w 0x15cc46582c68ee3 0x81c2828a2c8f3b 0x1f2617b87bc8f67 0xf4c1d482f91291)))))))) (q (q (q (q (q (q (q (w 0x148c3de47cb879e 0x1f3e16d88168f9b 0x8d23e8c207119d 0x1f5610c87d382b6) (w 0x1f6614582910e9d 0x1f6e46b817505a1 0x1722397c72f0b69 0x157c2c284e10a42)) (q (w 0x233652381109197 0x15442d249578472 0x28b6423884f0956 0x16aa525c393062d) (w 0x74c28e4927924e 0x293e2c885de949b 0xc8a46ac44911a9 0x151a528c38b0722))) (q (q (w 0x228c2a74a538a0e 0x86c4c848a388de 0x148422285da94ab 0x13cc27a854894af) (w 0x1a04373851294b3 0xfec224846a8a27 0x296e1aa851c8dcf 0x186a52ec5950b71)) (q (w 0xc4177461b800a 0xd542dc4a5f86a2 0x298e33c831694c3 0x131a532c0bf0c01) (w 0x2d2533c49b0a46 0x4c3584a6980e6 0x2aa535c82d001a 0xe442374a6d80ee)))) (q (q (q (w 0x13cc27a854694df 0x50c255877e94e3 0xda42a34a73827a 0x13e42d3882694eb) (w 0x161c4f54a7789e6 0xd4c01782ee94f3 0x169253dc1110786 0x162c2d44a7d89f2)) (q (w 0x7840f185c894ff 0x2a0e10c82369503 0x293a4fac2bb13e9 0x13dc2554a85857e) (w 0x29f62798a7c950f 0x1b420dec1bd0b55 0x29fa544c51105c2 0x25cc2d24a8b8502))) (q (q (w 0x2a3e2888339151b 0x132a06bc61b01ad 0x77c511461b8082 0x1b543834a9183c6) (w 0x186e01f861a9527 0x12a254ac6230e15 0xd0c2574a978936 0x2fc2104a99867e)) (q (w 0x192c4a486af0186 0x158c2dc4a9b8d0a 0x13d42e34a9d846e 0x163c2e54a9f89f2) (w 0xd0c2544aa1855e 0x2a9624d861a9547 0x113c23683610b8d 0x2a1e2798a86954f))))) (q (q (q (q (w 0x169a554c2af058d 0xe1c18a497392e6 0x2ab601882cc9557 0x1d62557c17b04a1) (w 0x4c3484ab18196 0x6f2559c00d002e 0xce41db41bd837e 0x2ade2f985de956b)) (q (w 0x15dc18b893b0e11 0x2aee0be82509573 0x172a466c8cd1505 0x5145564abd855a) (w 0xce419e86d0955b 0x13cc27b84a88da3 0x2b062c785c8957f 0x2b0e2ba86e10e0d))) (q (q (w 0x210e19c833d1085 0x2aa2477c28f11dd 0x4c35c4aa98502 0x2b163fb8017001a) (w 0xeda563c6570565 0x16542dd43a5874a 0x188433d83169593 0x2b2e16f83128c43)) (q (w 0x171a566c2d90645 0xd3c1774acf8a42 0x2b4600483bf0782 0x23ea569c2d50625) (w 0x341774ad58b0e 0x24be49782c695af 0x112622784490d01 0x29aa22bc3df08ad)))) (q (q (q (w 0x2afa535c82d002e 0x179444b4ad9908e 0x2b6e2f28a4e912f 0xe7256ec3790bc5) (w 0x10242354adf86de 0x5240a2823095c3 0x2b9642384a895c7 0x263a573c5890b49)) (q (w 0x13fc250498f8c3e 0x2ba643185c88943 0x225a575c1f90a75 0xfac2ce4a6194c2) (w 0x2bbe2c385c695db 0x2bc612a8a1d1359 0x1d52579c2bb13f1 0x2240554af58196))) (q (q (w 0x2bc62f28af095ef 0x2be65238569046d 0x54257dc2530f49 0x16c0724afd8c5e) (w 0x2c06305846a95ff 0xb22305c60b08dd 0x14442544a919522 0xd441774b0385b2)) (q (w 0xc3c02d8300960b 0xd742634301862e 0x9c058436186c2 0x80c1654b078166) (w 0x2c260b882488407 0x15ca585c1c302a1 0x154c4fd4b0d8e02 0x136449484da961f)))))) (q (q (q (q (q (w 0x14413b49298b7e 0x2c4605c83b084ef 0x93a589c88d0e11 0x161c4344b1581b2) (w 0x213c4f548698a46 0x2c662f48580962f 0x229628285871149 0x151a58dc4310789)) (q (w 0xbdc3d34b1d8de6 0xe5453187b2963f 0x2c86282897294c7 0x25fa510c2f71441) (w 0xa2c590497f808e 0x11ac43e83ce9643 0x15bc589846c9647 0x213441a4b138726))) (q (q (w 0x149417a84c6964b 0x2ca629185cc964f 0x2cae2a6897708dd 0x131a596c9cb0b55) (w 0x2cbe17b883514ae 0x5aa490c9210b55 0x20d20b5c2351312 0x3fc26d4b3193ba)) (q (w 0x21341e740ff89b2 0x138c24f84b89667 0x286e0fc8a1a966b 0x2cde06f80e10d1d) (w 0x265259cc17d1389 0x16e251dc2191476 0x2cee2c885e5143a 0x2cf6271849f01fd)))) (q (q (q (w 0x171a59fc4e30afd 0x3743014b418a52 0x1a1419187cb01b6 0xbcc1b386829687) (w 0xd9e431884d0a52 0xf4c341c883098d 0x253624d894c968b 0x5b41e988830995)) (q (w 0x2d1e125824901b2 0x17842ef8a1b1259 0x17c5104b49856e 0x213446889b29697) (w 0x2d360f6817e9367 0x26f25a7c4310b79 0xa7c4b34b5180be 0x2d4e070824c92cf))) (q (q (w 0x4225aac49b0955 0x2c8a08dc11b0246 0x48e1fe8447074e 0x249e206850b124d) (w 0x6f614781bd0595 0x21d62c388750b91 0x2ab24ffc9ff0ae5 0xf0c11c8233043a)) (q (w 0x2d5e2908b3c843b 0x4ba4d2c44d1349 0x2d6e2f08b5983f6 0x2b962b98ae50e01) (w 0x123a5aec15d046d 0x27fc1e84b5f826e 0x2d860e9816893ff 0xf0a5b1c53309c1))))) (q (q (q (q (w 0x11742f04b65896e 0x2da621e85ba96cf 0xd3e1df834f0781 0x15f25b5c521098d) (w 0x199c1644b6d89c6 0x2dc621783c496df 0x151a5b9c5e90af9 0x5a2424c4a91092)) (q (w 0x4d42484b758a32 0x2c6c258857c96ef 0x17c0724b7990be 0x176c57585de96f7) (w 0xab4042812e95d7 0xfcc1f683be96fb 0x2dfe2818b6887db 0x147a5c0c3ad077d))) (q (q (w 0x127c25e4b8383b2 0xdc41b985e0970b 0xef42b085b4970f 0x24d25c4c3470696) (w 0x4d42474935851e 0x15325c6c4351717 0x147a5c7c207072a 0x10943974b9183ae)) (q (w 0x2e5627385829727 0x16aa5cbc8e50cc1 0xa2c1164b998516 0x2e7613d879c9737) (w 0x9425cfc1770321 0xe142494ba1857e 0x17942c04ba3888a 0x2e9e21883bc974b)))) (q (q (q (w 0x10c45d4c5e710c1 0x2eb60bb824c9757 0x8ca0e8c1d102d1 0x5744834baf84a6) (w 0xa8c11b4bb184a6 0x2ed614582c69767 0x4c00680170d4d 0xae452a4bb78fce)) (q (w 0x10d403c81088573 0x2ee60f8853c94ab 0xc8a4ffc3a313fd 0x15f25ddc34307be) (w 0x161c429457d87aa 0xc40b448538812 0x132c0f3816e977b 0x127c38741e7898e))) (q (q (w 0x2b962828ae4977f 0xe3c2d2833f061d 0x243c5644bc18a16 0x10243494ac9836e) (w 0x2f0e1d686048d27 0x2f162b085e713a1 0x6da5e3c2b71369 0x16e42da81d704d6)) (q (w 0x55c105818e9793 0x146425f4bcb80c6 0x2efe2728bbe979b 0x14ea5e7c1c30b55) (w 0x8b25e8c1fb0702 0x213c3278293179e 0x4f40a08b9a979f 0x1e2409d88de9737))))))) (q (q (q (q (q (q (w 0x1a6e1d1869a97a7 0x95407280d917a5 0x104414888fa97a7 0x2f5e0bb824897ab) (w 0x172c4e082ad0f06 0xe4c23686bd10c6 0x113412a82190ece 0x3645d6878297b3)) (q (w 0x1af442683cf106a 0x1d9c2a9839308da 0x113412a821917b2 0x9240b888f697b3) (w 0x95410c87890276 0x2f76070868a97b7 0x4ec3c482bb11ed 0x1d9a47bc2550432))) (q (q (w 0x1d9a47bc8f717b6 0x272c5394bdb9762 0x2f6c3bf850513d6 0x1e4c2f487970b0e) (w 0x864119827b11ee 0x139c3b349cb84aa 0xbdc44f84ca97b7 0x1dcc1d18bdb0f06)) (q (w 0x272c38989bb0eee 0x227e12a8143027e 0xadc5a48445168d 0x1ddc5ec82f70f2e) (w 0x26240a187890276 0x95410c889f0ef6 0x2f6c3c149cb81b2 0x272e38989cb168f)))) (q (q (q (w 0x60412482b70bdd 0x2f663b387890276 0x64c30f805717a5 0x9ac16388b90cc2) (w 0x8643c48249055a 0x267a45cc27b04aa 0x5dc34588a10942 0x56c45c804f02e2)) (q (w 0x2f6409d87671762 0x2624119889f1396 0x95447b80d912d2 0x25d42fe404f8432) (w 0x287c47b87890276 0x13c4ca82550432 0x13e12a82190466 0x50c09f82f70995))) (q (q (w 0x15bc43989c0913f 0x22e629184c89143 0x4fc3b384e50f06 0x23de37f88d10286) (w 0x93a4e5c2910f39 0x2f660b88bd38576 0x1dcc503ca070785 0x15741fc84170742)) (q (w 0x1e4c3a48587146e 0x4ec0a088f312ea 0x211c0a1813d0f12 0x2f725edc27b109e) (w 0x5c415d824f01be 0x8cc11a815b17b6 0x94c10c85730e02 0x13c3c78bb10efe))))) (q (q (q (q (w 0x3843ea868a809f 0x13c3cb888701be 0x280a027c2530432 0x277a501c5e3088a) (w 0x224c1e749df82f6 0x13e02787669127 0x8d2561cac3113d 0x59c1764bdb8ad2)) (q (w 0x2f7e274857e97bb 0x16ea5f0c163132d 0x1bec1fc850304f6 0x81c1cb846f0a9e) (w 0x2f961a0830e97c7 0xbb25f3c3930a99 0x17a42bf4be986a2 0x27045ab878297d7))) (q (q (w 0x4fc45c4bed8b8e 0x11342e348b98286 0xde44db4bef8b0e 0x2e6a5f9c4db17e3) (w 0x2e6e027876b0c9e 0x1c3a5fac5210a8d 0x95c3b34bf797e6 0x1c042b9878f17f3)) (q (w 0x2e6c5864bfb9736 0x22e645c8782961b 0xf542bf859f0c7d 0x2c343c78bfb0b06) (w 0x1964191463f8ee6 0x249c1fe82b30896 0xa2c49282c708da 0xf543bd83930c7e)))) (q (q (q (w 0x1e1c0cf819b0b06 0x1afc32f804f0ed6 0x2c343c7877317f6 0x227c5a3419b9736) (w 0x1e3c5cd86dd0336 0x95c2c1419b961a 0x13c068876a833f 0x8b20cdc19b0c7f)) (q (w 0x76428e46598ca6 0x17ac2be4b0d86ae 0x1e4c31f87730afb 0x2fe42bf4b478336) (w 0x2fe62b083c29737 0xa243a4843d16d2 0x2fee16a850304f6 0x50425684ab045a))) (q (q (w 0x13c3b58143027a 0x1afc42386c90ca6 0x154c178890897fb 0x2ff43bf8bed177e) (w 0x18fc3b9889f0f06 0x2e6c2f28797089a 0x2d1c3bd819b0f26 0x1af443188d1109a)) (q (w 0x11341c9846d0ece 0x1e4c5cd85e50f2e 0x227e5a3877b0336 0x2b6a5a3c44d123d) (w 0x2fec2564b9b857e 0x194c423822d14e6 0x1e0c51886e50dba 0x4fc27484e70efe)))))) (q (q (q (q (q (w 0x1dac0a1813d0282 0x1e4c31f8773009e 0x4fe3b3889f0336 0x26fa372c8af0459) (w 0x1134235477f8412 0x26fe2c6855c913f 0x2fb60a18141074e 0x28f25fdc33b0841)) (q (w 0x23dc07087831256 0xd4c177868b1586 0xf0c1568521005e 0x154c1d088450b8e) (w 0x218c09f878f0f12 0x18fc3b9843d0dfe 0x22e247bc19b0f26 0x76428e8767177e))) (q (q (w 0x16141788b6906ae 0x50c47b855d079a 0x1bfc468884d0e02 0x4d408580eb0222) (w 0x1e4c31f8773087a 0x194c116827b0336 0x50409e85730e16 0x13c3b580c90e92)) (q (w 0x4ba45cc13f0f1e 0x1cc047868b01c2 0x6dc10382bb0e5a 0x170c5b488cf03b2) (w 0x4443c4813b0b0a 0x4d408580ed01d6 0x194c116827b087a 0x13c3b585730e16)))) (q (q (q (w 0x170e2228141027a 0x1e0c3b38303177d 0xbbc3458ac30026 0xe841e1802f06a6) (w 0x50c3c485c30df2 0x3bc07581110dfe 0x1dcc21e81350216 0x9ec0cd87930c7e)) (q (w 0x15cc3858653045a 0x3243a48141027a 0x4fc3c7804f0ed6 0xaec09741439172) (w 0x50e0a1877a8b87 0x15cc384888d113e 0x2422345c13f0f1e 0x1cb6553835d0aa6))) (q (q (w 0x2fec19d86ab0c8e 0x2134431888d08da 0x1c0437f870917da 0x1e1c22685730192) (w 0x13c3b5863f0336 0x1a2e345813f0f1e 0x1dee1a1833b0a9d 0x1e3a0a1c68b0285)) (q (w 0x2642345c13f115e 0x14d40db8787843e 0x127c0bb84e509b6 0x4ee3c4813b056e) (w 0x145c09d8ac30f05 0x1c04423876714e6 0x1d245b485030ae6 0x1a2c11680c904f6))))) (q (q (q (q (w 0x5040a187970b22 0x1e4c31f8773027a 0x1dac09f878f0336 0x15fa027c777009e) (w 0xc4176413b84ae 0x4fe1ab8b82827b 0x1f520a0c2551475 0xd245c4414384a6)) (q (w 0x18fe09c8a548337 0x1dba345c4f31775 0x104c54447498b22 0x1dae2c88a608ecf) (w 0x2cea289c4f30a25 0x114c1b3476f84aa 0x1a4003806a86cf 0x83c0d2821080d3))) (q (q (w 0x83e1d68ad080d7 0x1b42108c5e50ed5 0xcec54746d18676 0x1dce20988428ed7) (w 0xc8a1b3c38906cd 0x2992203c3fb080e 0x2d923bbc04f018e 0x16e42de8a9d0ac2)) (q (w 0xf0a3c1c2a3087a 0x2a742de856114be 0x1e2621e82a31162 0x16f43c7cb0d0221) (w 0x1e5e2f388ea8f27 0xf423eac2550b01 0xbdc421c3a901b6 0x22c61ec8490915f)))) (q (q (q (w 0x63245cc2bf0bbd 0x141449048f789d2 0xbdc2634a3b8726 0x2aca52ac49b147b) (w 0x16442b54a5f9022 0xe601c816e94c3 0x1afa532c0db079d 0x29ce2828925145a)) (q (w 0xf3406d82fd11d9 0x1152476c04f107e 0x20ac544c6490d6a 0x2a7617b83d0951f) (w 0x155c16c85070951 0x104c4aa83b69567 0x23ba4aac84f1112 0x22241db85a90046))) (q (q (w 0xc52477c04f109e 0x14d42f14ac386be 0x241648289ea95a3 0x2cb45aa4b0d8a0a) (w 0x138427e89c8965b 0x2cee2f288ea9393 0x2d025c1c4370b75 0x6fc2894b418aa6)) (q (w 0x27025c4c5470a9a 0x8645d7487f90fe 0xd0428488aa975f 0x2eee02784ad0956) (w 0x2fb62c684510b8d 0x22aa5fdc1370251 0x2ff6027845108a6 0x2ffe1cd83990019))))))))) (q (q (q (q (q (q (q (q (w 0xf0a600c5e71509 0xcec2354c038aca 0x13c2964c0588da 0x17d602785f48a5b) (w 0x17e2002c04f0009 0x13c30145f9809e 0x252602789488c07 0x190a300c04f0c01)) (q (w 0x13c3224643809e 0x25c602789708c8b 0x18ea2ffc04f0bfd 0x13c0d1463b809e) (w 0x1f2e02787ca8347 0x2a6a455c04f1155 0x13c06b4a9b809e 0x13e0278b4281af))) (q (q (w 0x67a5a1c3871155 0xb642544c0789d2 0x192c3574c099156 0x2246448822c9817) (w 0x5ba606c6010c85 0x67a607c6010c6e 0x21541264c1189ce 0x5dc27284da9827)) (q (w 0x18043164c15893e 0x18cc0b7462d82a6 0x114c2e64c1792e2 0x3400986ca9833) (w 0xc8a60dc805002e 0xbcc1874c1d8c06 0x4540884c1f870e 0xa40c64115821e)))) (q (q (q (w 0x158c2da4c218326 0x309606487529847 0x7660ec81d70221 0x137c4b1c14712c5) (w 0x27664ec84a8984f 0x30a632386ab0839 0x18b611680210c59 0x151a0b2c1650981)) (q (w 0x218c29485c706be 0x30ae38386f30dfe 0x30b622982f30799 0x30be0d281af054d) (w 0x2572563c1a3158d 0x111c3424c3184a6 0x5c448a4c338896 0x245612b824f0496))) (q (q (w 0x307261ac2b70bc5 0x94c3e94c3785ae 0x30e60bb84e08fa7 0x30ee27d85010b6d) (w 0xcac25c813d0975 0x20f209ec4ff09f6 0x1244db432b889a 0x136c02984d8987b)) (q (w 0x215a029c4ff09fa 0x148c4524c3f8b0e 0x310628688aa914b 0xc3a621c5591479) (w 0xb543fb8c4585ee 0x13fc27d84e90972 0x94417889a6988f 0x12e2624c4e1134f))))) (q (q (q (q (w 0x6ac5dec4bb177a 0x26aa0d5c4ff09f6 0x124a4d5c4fd0a02 0x226c25d4c4b8866) (w 0x13ec0da81b11022 0x178c41641b189fe 0x13fc27e8c38836b 0x215c2a88a3c9137)) (q (w 0x313615888569873 0x922627c45d0bc5 0x38432d4c518432 0x7040e384aa8cb7) (w 0x1996332891e98a7 0x2cc262ac28f1155 0x14144144b3185ee 0x315e27485e51022))) (q (q (w 0x2d9a62cc28b0df5 0x1bda5b3c4fd055a 0x250a5b7cbe716de 0x316e21887e70746) (w 0x2a7262ec21904b5 0x15dc37f8c5f909a 0x318e222883498c3 0x2cc258ac2ad1629)) (q (w 0x8b2598c84d11a2 0x149c4554c65829a 0x13fc27d84ba98cf 0x31ae4db84d898d3) (w 0x95c3d54c6d82fa 0xab4491880498df 0x181a238c44508e2 0x169a303c4fd0a02)))) (q (q (q (w 0x31bc2bf49238b0e 0x15444688a3c98e3 0xe4c236887f0d7a 0x206c639c44d0a46) (w 0x20b427f84fd01fe 0x31c42f588050bca 0x3644ce4c758fee 0x1f6c4d5839305ee)) (q (w 0x1e343e984430fee 0x201427e89291036 0x8642b58c710bd2 0x2b823c6c4ff0a02) (w 0x16ac38d888d1356 0x1eac3c687e70812 0x201463a88290a0a 0x1eaa3c6cc710bd2))) (q (q (w 0x26b20d8c78d0362 0x13a0d8c1b104f6 0x17442688d1164e 0x26ac23688e90d7a) (w 0x13c424d8a3b07fa 0x24a440d82f70726 0x201449384ff09fa 0x31c463a88290bd2)) (q (w 0x19fc10986588f1b 0xee4623814d0ad6 0x204425c81ab18d2 0x1f9c3fb83930f1a) (w 0x6c43e0828b01a2 0x31d441484fb0a02 0x13fc27e89291036 0x160c63885e9100a)))))) (q (q (q (q (q (w 0x79c30086368357 0x31c41ea85ee8363 0x14c63543b998ea 0x14e27f833109fa) (w 0x126c52a88d30951 0xb6c029881b0a46 0xee43f387f70a0a 0x6ac4168c751052)) (q (w 0xee409e40538b06 0x160c0d580531022 0xff4296405398de 0x20d42ab8a3c827b) (w 0x6ae392869f0dbe 0x2bac2ee84711749 0x14c273833109fa 0x16d41fc8c3b04f6))) (q (q (w 0x20121dcc50109f6 0x2224446889f18b6 0xfe452a86dd0dc6 0xee441687f70a46) (w 0x206c27d85010b6a 0x14c274881109ce 0x2cbc1d3804e8773 0x151c16f85250fee)) (q (w 0x23443798b030952 0x1af43618847109a 0x13c41c9846d0d7e 0x20a4282881b0936) (w 0x111427488110772 0x14c273850115d6 0x181c40243318662 0xb0c42b43318662)))) (q (q (q (w 0x1bb439389eb0a92 0x1b7446886e1109e 0x11c62c385230a0a 0x181e2388a550fed) (w 0x20a4198882d0a46 0x206c27488110772 0x28f2198c05309ce 0x1f021dcc547114e)) (q (w 0x9ec145814d12ba 0x19661c9892114e6 0x23a435e80391661 0x1a0431b89ab08da) (w 0x13c432c83fd081a 0xee4293852505ee 0xee6408849b0726 0x18de2548981061d))) (q (q (w 0x201441483b90fed 0x206c2f48ba518ae 0xcc42bc84e909ce 0x1fda1dcc0530f56) (w 0x20b42f5880518e6 0x139c40d83310772 0x20a2198c0530f56 0x20b429183310c0e)) (q (w 0x13a440d88110772 0x14e02987ab09ce 0xcc62d289471285 0x299a1dcc8e31381) (w 0x1b7c51e460788e2 0x27041dc87250aae 0x14a1dcc2f70a46 0x3192029c7ab04ae))))) (q (q (q (q (w 0x2c2c25446598426 0x30460e46df895a 0x1f6e10a822c8f1b 0xe9616d84010749) (w 0xbdc1d384510799 0x2a941e581e691a7 0x37c23148e38936 0x11ba231c3ad0442)) (q (w 0x251e1c68317067e 0xe3416c8aa308dd 0x29ce1578ac09303 0x2a8e1ae8b410799) (w 0x13ec28082a31705 0x22ac1428c28954b 0x1d7c55287c0850b 0x140415f8c4e8ebf))) (q (q (w 0x14046274aa589fa 0x2c2e41682ad09fa 0x2cbe2c483df0b49 0x11ac23683fd14a1) (w 0x36c06e86029877 0x162c14185a6988f 0x206c178889a989f 0xe9c4e08c57879a)) (q (w 0x218c42687ab0b1a 0x141c60a881098b7 0x148c29488ab1036 0x13f42a7854d038e) (w 0x1d7a632c7ab09e2 0x22aa634c287051a 0x31945518c69071e 0x218c3798c5b0596)))) (q (q (q (w 0x1bfc3838667109a 0x201427885770e16 0xabc1588053104a 0x2d9e2f38b669547) (w 0x2a8e4028aa3105a 0x1734422852318ad 0x15cc37f884d10c6 0x319602988250f56)) (q (w 0x3194552caa51059 0x1fdc41488051546 0x110c32d88389547 0x132227fc4ff0a02) (w 0x224c2a880dd182e 0x22aa32dc5231382 0x20441e683671566 0x206c44d8c1505e2))) (q (q (w 0x13f41578c5b0cb6 0x2134380884709e2 0x15cc37f886311a2 0x206e02988250f56) (w 0x315a44dcb67105a 0x13c455088450cb6 0x1bfc43188d1109a 0x14c41287ab0ae6)) (q (w 0x814100889b154a 0xb6431b465b9052 0x2a8c32d87f69137 0x24d440d465b900a) (w 0x1c0442785870562 0x2c2c02988250ae6 0x2a9240dc8050cb6 0x1bfc431881b107a))))))) (q (q (q (q (q (q (w 0x209432d88050ae6 0x1444db465b80a6 0x2a8e2c389c09037 0x2b9232dc65b0fed) (w 0xb12552c49b05b6 0x196a585c28f040a 0x196e02988251626 0x2d9e2a681bf0a8d)) (q (w 0x1d7e06880cb0ebd 0x13f428085e70bb5 0x20a43af88048bb7 0xcec1a185468ebf) (w 0xabc165820517fa 0x199c27885c50562 0x15dc38386f30e16 0x315e32d8053104a))) (q (q (w 0x2bfa62dc2f91291 0x334060894901ba 0x8643e984fe98cb 0x25c463287c104a6) (w 0xac415782cb040a 0x199c3d584f1055a 0x20942bb870b0c46 0x11142ed882d00a6)) (q (w 0x13ec2dd827b0cb6 0x9ec16385010862 0x1d7c3f384310b76 0x201441484fb0a02) (w 0x20942bb870b0cce 0x20b2278c7f700a6 0x13c432d844d1356 0x53458644f18fee)))) (q (q (q (w 0x2ec411a827b1022 0x1eac1298219175e 0x1c04427884709e2 0x1f0402988250aee) (w 0x169419d854689f7 0x1bcc380884f0a16 0x315c4fe44ff8e0e 0x6d4029882509e2)) (q (w 0x140414582c7055a 0x199c32d844509fa 0x13c43fb85770e16 0x14e27d8053104a) (w 0x17820dac5050a8d 0xabc32144f18be6 0x13f622484fb8562 0x2552280c9e910ad))) (q (q (w 0x278442b45db8746 0x5b4266465b82da 0x1544264475f849e 0x22aa3d5c5231382) (w 0xff45a147c187fa 0x1f9e2068a6e8fa7 0x1fde0f281eb0991 0x20161b4835f0a99)) (q (w 0x3ac2cd82b504f1 0x1a3c4ba81b7002e 0x864044808f0122 0x3002408c0530ed2) (w 0xbfc1e8482588ba 0x153a414cc470c06 0x5fa3b9c7730a16 0xafc097804b03ea))))) (q (q (q (q (w 0x1a1a416c1351742 0x18f437c426984d2 0xb1a31ec4f90342 0x162c14086f904c6) (w 0x33c1d186010c86 0x117441649558186 0x26ae1b28aee905b 0x107a4f0c453079a)) (q (w 0x1d1a325c64b0d5e 0x107a357c74109f6 0x13dc31e431f863e 0x25c42008a8a8c7b) (w 0xfec34249e98d0a 0xf34602846b06ba 0x182a1fdc3a308da 0x112c61984070da2))) (q (q (w 0x2524002863d07f6 0x21341d180dd188e 0x6744f487ae8c7b 0x10dc466419d8332) (w 0x10d408846d18546 0x3bc3478073001a 0x4bc095809101d6 0x1ec404e845d0e62)) (q (w 0x1c427d817d03d2 0x97c14782510c86 0x233c37d82ad04f6 0x14c3a681350f52) (w 0x2761d2832280e3 0x22241d183cd05e6 0x1ea437f884d0e02 0x2b0c3d4809c83d3)))) (q (q (q (w 0x1ebc3b381e90796 0x38c62381350da2 0x24ec38088890946 0x32c3a685750e12) (w 0x4d436841e9819e 0x276301809c874b 0xe943d7876705f2 0x7a441f83d106c6)) (q (w 0x222425183a30f46 0x15d437f884d0e02 0x1d343d480c3019e 0xb841db41e98196) (w 0x111c30184070646 0x20fc1e8803b0896 0x1ea40f4863d01ca 0x8941d180cf0186))) (q (q (w 0x1c04444870b0c46 0x1c2444686ff109a 0x9a410b41e98aea 0x98c10b42698aaa) (w 0x1b462c585a68c7b 0x170a3b3c2d70645 0x3b403c81b71022 0x8dc085811102c6)) (q (w 0x170e02982190ed2 0x16343d788250f61 0xc8c13486f90b12 0xbdc16b82f30d12) (w 0x18043d48225076a 0x1bfc42683a3079a 0x18f437c42698aea 0x11741f187b10b96)))))) (q (q (q (q (q (w 0xe1419d848f0646 0xbcc18b83d90d12 0x9a41db83f905ee 0xe8c1d9856d079a) (w 0x1c0444487a9044a 0x24ec37f8863109a 0x4d430085750e12 0x20a134c74d0f46)) (q (w 0x4440b381630b86 0x1ebc21b82a3046e 0xcdc1a08455123a 0x4d410c83190636) (w 0x1c21f1c4450f46 0x2a2c477882d0402 0xf9422887af0f62 0xd7c2478323086e))) (q (q (w 0xf8c18a83d9070a 0xe8c1d9856d076a 0x1c2c30c87a50f52 0x1c2449d8701109e) (w 0x86435d86010aea 0x1e8c09a85f50c22 0xf2c18984450e9a 0x15d4384893b04d2)) (q (w 0x2ad4237407181b2 0xfec2258c33080e 0x38c623894900e2 0x7a43d483a301ba) (w 0x1bfc42687011112 0x33c2ba8709111a 0x672038c0cb0186 0x1be43d88217104a)))) (q (q (q (w 0x127419183e508a2 0xbe430086031292 0xd8c3d483a305ee 0x20fc16b884f044a) (w 0x1e8c1d1884d07a2 0x9a6103854e833b 0x33c38081e90339 0x15d437f80710186)) (q (w 0xc8c17c8602833b 0xf441b187a907c7 0xe0a1fdc3df109a 0x148404a80130732) (w 0x20c2a3868f036e 0x44407780eb01da 0x59c0b181350216 0xd0c3d782a31506))) (q (q (w 0xfec19b84130676 0x1e8c0ce83b707f2 0x22240f487a50ed2 0x33c38386f30e02) (w 0x1114065874d0186 0x1c41e882f1107e 0xe8c2ba86ff109a 0xce4305408380a6)) (q (w 0x180c1918407076e 0x20c22380e50076 0x222438586230f52 0xd8c06180cf0e02) (w 0x1c441f83a307a2 0x1c62ba86ff109a 0x2462041c8870f8d 0x1f1a0cec4f309f2))))) (q (q (q (q (w 0x7a63e287b9104a 0x22c210bc601042d 0x170e1d983fb826a 0x114c2c385db0645) (w 0x1c44b6463d88a2 0x14d416089b480e3 0x20b614f89569023 0x3072458c2810da1)) (q (w 0x2ca2466c2dd05e6 0x92a3d5c7ab144a 0x30724abc585157a 0x100e0698403082a) (w 0x27a627c84f70df1 0x28961ae83650a8d 0x172a537c08900a9 0x205a2c7c58f04be))) (q (q (w 0x209a55ac7ff104a 0x1a12561ca770516 0x1f6a586c4130802 0xc6418f47db8506) (w 0x16ce2d984be863f 0x23323b3c767076d 0x153a466c2d705f2 0x1dec3254b438682)) (q (w 0x74601681d08c97 0x192e40283df0c95 0x1dee5288b430645 0x2d0e0a481470491) (w 0x107e54c83df083d 0x1e5a600c0c50805 0xd7c18747978a6a 0x6de02981b698af)))) (q (q (q (w 0x1bd247fc05311fd 0x14c46f46f580a6 0x656029819491bf 0x25d2487c053121d) (w 0x14c478497580a6 0x24ae029892a91e3 0xada499c0531265 0x14c47942b780a6)) (q (w 0x290e0298a4291e7 0x28ba50ec0531439 0x14c3b84a2f80a6 0x36029800c8ee3) (w 0x5a009c0530025 0x14c56b401780a6 0x266e029899a95af 0x1dba578c05315e1))) (q (q (w 0x14c5a4476f80a6 0x2f260298bc89693 0x2b225e3c053178d 0x14c5ff4ac980a6) (w 0x2456029891497ff 0x309a61ac0531869 0x14c4b14c2780a6 0x153c0f1853080a7)) (q (w 0x3436645318a8e 0x3196070824e92c7 0x15bc38088891285 0x286c61a4c698746) (w 0xd5c0ec851c98d7 0x164415181110b76 0x5c00986c698df 0xbc41e84c71801a)))))))) (q (q (q (q (q (q (q (w 0x31de11585aa98eb 0x315a63cc0d10f8d 0xe4c3054c5786c6 0x5c009896298f7) (w 0x5240a2823492c7 0xc6418d845498fb 0x3400b868e8633 0x1ef406188288637)) (q (w 0x186c0f34c7f8746 0x320603980328c37 0x394301803b07a1 0x320e1d180c3188e) (w 0x1c2642c5550459 0xce41914c8784a6 0x1c2c311860b1906 0xedc01186ff109a))) (q (q (w 0xe8c2b787011112 0xc52644c44b088e 0xd8c1af83d101c6 0x24ec37f884d1512) (w 0x32241d1856f0e12 0x2e162728b849917 0x323613e82870c85 0x30d2647c0d10f89)) (q (w 0x9ec11c815517ea 0x31f440b85ab0b0a 0xb8419c83410bb6 0x11140388bb11916) (w 0xedc38386f3109e 0xe8c2b787011112 0xa443a64c91990e 0x325606f86909927)))) (q (q (q (w 0x321c64883e512a1 0x15bc380884f0432 0x324606887b892a3 0x2a241af83690369) (w 0x1c1c3798c8905c2 0x15bc3808889076e 0x1aec18c42e18746 0xbc45df8c7f0633)) (q (w 0xf4462383188d77 0xd045cc87bb0d76 0x213464482e11916 0xedc011884f0dfe) (w 0xe8c2b787011112 0x254a170c07112a2 0x22241a0c3b70946 0x15bc38080d10746))) (q (q (w 0x2a743de46bb92a2 0xe8c17883cb177e 0x7942664c7f8f76 0x80429f849d119e) (w 0x85c47783150aba 0xf4407180dd0c02 0x30c06886bb18fe 0x1c417083e5165e)) (q (w 0x24ec37f88d1109a 0x8c4278a8b0e12 0x15bc3808889076e 0x16a2170c9510746) (w 0x25d441d43e5990a 0x38406f81710d52 0xafc4438b430492 0x2ec440a453f8432))))) (q (q (q (q (w 0x323c17087af18d2 0x179c5a442e185c2 0x26243ab8765028a 0x322406588bf046a) (w 0xb842228219190e 0x20ee1608b5a8d77 0x124a477c59118d5 0x16d4397834b026a)) (q (w 0x10dc2f383fa92a3 0x2514222856d0766 0x1aec63c8c891922 0xb0456842e185c2) (w 0x1aee487887a87f7 0x188c568c0cf1905 0x15bc37f884d0e16 0x2d6e170844b080e))) (q (q (w 0x31f44c488ef11e5 0x1c1a477c219175e 0x1e7258ec56f163a 0x14142574c698502) (w 0x31fe0ae8b8498d7 0x5b40bb89d31001 0xd8c1b4824901b2 0x320e54482bf110e)) (q (w 0xb841ef83a30826 0x2d6c3d18c870432 0x1d5c20a8c829913 0xe8c6448809117e) (w 0x321c10c82e107be 0x20b220acb5b0f46 0xd8c4ff482d92ce 0xf7c44380d91512)))) (q (q (q (w 0x86464382e10826 0x320e15b8b0893ff 0xaf415b897506d5 0x27fe5ad89fe86d7) (w 0x227229fc8bf0a7d 0x1d8c3a585e7143a 0x322e06c88869913 0x321c29f80cb1911)) (q (w 0xfe420a89ff00e2 0x824055441585c2 0x424088811f121e 0x23c055453f80e6) (w 0x1aee2f386ba93ff 0x392644c3df1511 0x3224170405980b2 0x18c5ff8a68991f))) (q (q (w 0x3ac07780890d9a 0xafc399812b025e 0xf440ff820701b2 0x1bcc6478363100a) (w 0x15bc37f8707109a 0x1e6c22283a3026a 0x1d3c2098b5b0f72 0x29a620a82e1082e)) (q (w 0x323e1788bbf0f91 0x10545ad8a6903d1 0x29a62098c88882b 0x6da20ac0d10829) (w 0x42c03b8b5b81da 0x30c2648c90f0222 0xad40db4c9782ba 0x93c4b38c998576)))))) (q (q (q (q (q (w 0x1334438816d102e 0xf4406c8bad1042 0x8643cc836306d2 0x327624d81e69937) (w 0x21344688c9b151d 0x1f1c643856f0dfe 0x104c3d883df0746 0xb8420b87650812)) (q (w 0x20ca170c0d1082a 0x321c20a82e1117e 0x105463c84151362 0x11b41ae840685c3) (w 0x213444683cd15a2 0x1c2c37f87090c46 0xb841d18b010ade 0x10560ec85ba880f))) (q (q (w 0x3400b80130031 0x2c060e785bc95a3 0x226263cc56313a1 0x22661708a0501b2) (w 0x1274286820112a9 0xd940da85470a9a 0x1804476832306ba 0x1c2c33380cf188e)) (q (w 0xf3402087070de6 0xe8c2b786ff109a 0x1f220daca0501b6 0x21341e6888502ee) (w 0x15d450286ff01b2 0x1c417083a31132 0xf9e2c483e6893b 0x1bcc10087730369)))) (q (q (q (w 0x199c0de89710e0e 0x189407483e70e16 0xf3402080cf1292 0x213c54586ff109a) (w 0x281406d88890196 0x3a61d185750e02 0x3a420984010369 0xb8424e8c8703d2)) (q (w 0x7fc45940e9880e 0x117c2308c1a836b 0x1b8c35183cc87cf 0xa1c0a7822c880f) (w 0x189622f8c1a893b 0x3a23b9c521171d 0x4c18d40e981a2 0x2eb417b88208637))) (q (q (w 0x3643e38c870432 0x21341d183cd0f62 0xb8450285750dfe 0x2eb2074c0d101d2) (w 0x2c9436742e18432 0x243c50481b69133 0x311c1ae83229167 0x33c23686e7180a)) (q (w 0x311c31e46e7889a 0x25562b3824891db 0x6da504c17518c9 0x32644604b2584f2) (w 0x180c3b34c6591e6 0x31606980c51802 0x1b2a069c2dd186d 0x31943b3c0df01c2))))) (q (q (q (q (w 0x1df40a18baf1312 0x33c3014c018432 0x18f417c8c378186 0xe8c37f884d07a2) (w 0x3196074856f0e02 0x326e40f88bf0eb5 0x22fc3ac4c9f85c2 0x6ec37d4ca1902a)) (q (w 0x18a454c81510382 0x30dc2fa83b70646 0x32c17c88cd1942 0x22241d180c3019e) (w 0x11442b78701108e 0x3a46438bb108a6 0xe8c1e88c6500e2 0x7062b786ff109a))) (q (q (w 0x15bc38080cf11d9 0x1902476c1c101d2 0x170437c82c704c2 0x21c424d86310b8a) (w 0x32c6508c9b11c6 0x234438586670746 0x321c1e5856f0dfe 0x2ec417088ed01b6)) (q (w 0x1c40e080d9190e 0xcec18741c181d2 0x170629585c884c3 0xbe41e880370625) (w 0x1c2449d86ff109a 0x30c40aa8c988c83 0x33c62348e391e6 0x161c2ed84010646)))) (q (q (q (w 0x1c0444483a3076e 0x23b60748a050ade 0x23b406c8c87193d 0x1041db80b70806) (w 0x2814380888905ee 0x21341d18c2d079a 0x100e074856f0dfe 0x311c10b8689137d)) (q (w 0x36c16e82db119a 0x1c438082f70806 0xf3402088631542 0x15bc37f884d0746) (w 0x1c607481c1140a 0x218c577836511d9 0x1bfc42683a3079a 0x23ca0e0c0e90ade))) (q (q (w 0x54420f44039182 0x192c5df82050f76 0x18a418782f10f92 0x17d4359863d070a) (w 0x30c0678c37091e 0x3143a7813507b2 0x211c2b683b30c82 0x1c1c37987091276)) (q (w 0x114c22884450f36 0xfe4038844d0f72 0x15bc3808889076e 0x3052062c3a301d2) (w 0xf4220fcbbf13ae 0x254c1918c8f188e 0x3141d182dd05ae 0x21343cd845108a6))))))) (q (q (q (q (q (q (w 0x1c4074856f0dfe 0x148424c84e0818b 0x13c2c68bed0df2 0xc5c3e4833b02ee) (w 0x21341e682f110c6 0x30dc10b86b3063e 0x1b9c06780cb01c6 0x22241db81c1016e)) (q (w 0x1c24446893b0e02 0x218c55080710f36 0x21341d183cd0082 0x314502856f0dfe) (w 0x323c4a9404181d2 0xe8c06283cd0082 0x1e6c2b786ff109a 0xb12020c0d100e2))) (q (q (w 0x24dc27d85c90a82 0x1c62c3828b0b4e 0x2de64c894f036d 0xb12062c2ad0ebd) (w 0x14ac2a440e99502 0x326448784148383 0x157c2b382510576 0x275c15d8b58842f)) (q (w 0x203a16ec70f09b6 0x9ec1da8abf16ba 0x1efc27985a70b4a 0x84c42788470f52) (w 0x13e42ba87010aba 0xc7e02084f70746 0x5340ae8a87101d 0x8dc151875c876b)))) (q (q (q (w 0x84c18f88270196 0x13dc1d184f90aba 0x15d43808847076a 0x34402087a90f7e) (w 0xc7e4ba8bae8083 0x1e421dac2190e29 0x10560a2876d12d2 0x26244ba8c991611)) (q (w 0x1f5a27cc2190466 0xd022c6c0e101be 0x23dc38b87bb0d2a 0xfe413d81cb146e) (w 0x210403e8109020e 0x1b341248c990242 0x28c21a0c0e101be 0x274a325ca9d1106))) (q (q (w 0x1a263de8c8f0f9a 0x1ef4344864b0f75 0xd040b681770d13 0x4d420a83a301b2) (w 0x19da1a0c0410f86 0x311c06983130c7a 0x1a24069c0dd01c6 0x114c22883a305ee)) (q (w 0x1a563de80cf0186 0xd045d6824d02da 0x1ace020841509f2 0x139c373cbf309b9) (w 0x57c4b583128df3 0x180c3dd805b09d2 0x157431e867b0936 0x1f2454e869d0d42))))) (q (q (q (q (w 0x161c1d186f90f7a 0x38436680410f86 0x275c26d463d81b2 0x172238ac4e709ba) (w 0x1a8c2ae8729098a 0x1ef43448a9d0d3a 0xab438a87c901a6 0xe8c31e8a2b049e)) (q (w 0x114c22885bf088a 0x1f0c06780c30b0e 0x5dc34a40d38082 0x159c11080d302da) (w 0x4d427c86b30426 0x1d82069c041082a 0x192c363463d8196 0x37c0b681770d22))) (q (q (w 0xed40ad80d901c2 0x2ec431e896911be 0x167c20a80d3128a 0x1d5a069c3a30082) (w 0x34c3dc84f90196 0x34e2268041082a 0x254c187867d14cd 0xe143de87c90f76)) (q (w 0x4ec24984e709d2 0x1f0c3e285eb086e 0x10420a813509f2 0x1ee460088088cfb) (w 0x32c00c467d8cfa 0x282431e899501be 0x262411a8c9902b6 0x19f420a89450432)))) (q (q (q (w 0x1114020844d01a6 0x1ef43e489d281a7 0x92427380d902da 0x158c2908beb0106) (w 0x17a415f85df0bc2 0x105427c87c30f8e 0x9240b8831e8cfb 0xc7e10c883106d6)) (q (w 0x15c1b5c50513b1 0x309c0c9849905e2 0x1a6c41084e709b6 0xaf40f787cf102e) (w 0x287c50d824901b2 0x5344ba829902e2 0xc7c4b482331312 0xc7e02082191762))) (q (q (w 0x19f61d180410cf9 0xf5c3dd84e90b05 0xcbc29d46958c96 0x1a6e2b585e30762) (w 0x1ace260813f0065 0x5b40bb86950f79 0xecc041824901b2 0x1f0c3e382bf0746)) (q (w 0x26ca041c67d0082 0x1be435e87bd0f92 0x159c06c8245124a 0xe5c59546958a42) (w 0xcbc4358733040e 0x23040bb853b17a2 0x178c2908695110a 0x1f1420480830ac6)))))) (q (q (q (q (q (w 0x1ee415f8adb1412 0x19f427c87c30f8e 0x20e2228041082a 0x5dc250899f0d35) (w 0xadc61a83b51436 0x26c43a488ef145e 0xecc10c8bb11312 0x34c0418945088a)) (q (w 0x13e2041c041082a 0x18f4069c041082a 0x37c00c43b58082 0x17f420b84f98282) (w 0x25a40ad859f146e 0x237c10c823304f6 0x29142564695882a 0xca45c9469b902a))) (q (q (w 0x139c250856b1622 0x154434d85eb0e26 0x1a6e10c83b30b0a 0x172c15680cb09f1) (w 0x5345d886950d36 0x34c427896902b6 0x1a7442386a30e52 0x105446f80d9107e)) (q (w 0x10243ab44f98082 0x202220bca37082e 0x92234ac763134a 0x1a5447981710576) (w 0x1af406984f9082e 0x20fc34e884d109e 0x8cc46f827b01b2 0x10420a8219076a)))) (q (q (q (w 0x131434440d38106 0x9142ae86f90f7a 0xd0457782130ace 0x1a74351872901c2) (w 0x1f0c1d180d9107e 0x1802122c5870082 0x190c344834181ba 0x93c0dc816d02ee)) (q (w 0xab415882af122a 0xbcc04e87ba876b 0x20fc1e680dd191e 0x1c9444485db0d3e) (w 0x33c1da883d0e46 0xe8c2c382450186 0x34c3e18083082a 0x220c533409d8082))) (q (q (w 0x1ef43e487bb079a 0x17ac09d84e709d2 0x20c1d1809d0f8a 0x20e02080d30f86) (w 0x27600e80231495 0x31cc2c184e70f79 0xecc04187b907ae 0x251402080d30f86)) (q (w 0xc7c419408381a6 0x25d40b88249057a 0x33e10c88bf0466 0x12842b580b905a1) (w 0xadc0a0824902ee 0x56c4d88749145e 0x33c31e89691312 0x33e02082191762))))) (q (q (q (q (w 0x34e3e3845d0cf9 0x13a420487c912f1 0x2e942c187c509ce 0x34c3dc83b307ae) (w 0x20c06787c30f8e 0x33c4a28041082a 0x20e02084150106 0x33e16d805f14c5)) (q (w 0x21ea069cbd10259 0x7e44eb42458bca 0x93c27388550e1e 0x15fa18fc24d0ace) (w 0x2d5c3de43b589ce 0x265a20ac9c10b8e 0x94c3e1441782b2 0x20e020808304ae))) (q (q (w 0x1d0a262c86713d5 0xe6c38644f980be 0x24b415c45db8732 0x116c38642b9836e) (w 0x16d41a584928cfb 0x16442f3845d0e5e 0x1a5628b81b68d13 0x2a3215cc9750571)) (q (w 0x1a5c34c86d50e36 0x12ea34bc9430a0a 0x30ca34cc4bd17d2 0x199c37b469b9292) (w 0x1ca629084da8e2b 0x24923afc5050c6d 0x2a040e0483f90fa 0x219e158883c9083)))) (q (q (q (w 0x8e410d8155036d 0xbf44ce421b8466 0x3102435c44b0716 0x10d400b487b8a16) (w 0x22ec1db487d884e 0x1a5e16d86969107 0x17c103898f01c9 0x6240c380b29177)) (q (w 0x23b610082c8919b 0x39229cc5390bc5 0xbb447846218c42 0x23de21b8b7691df) (w 0x220a462c4e91189 0xac4074488385b6 0x250e068808281d3 0xc7a0e0c2010381))) (q (q (w 0xbdc533494f82ee 0x114c17e8b4492d7 0x263e29989b692f3 0x24524cfc1770df1) (w 0x175c42a49a59932 0x26c60bb8bad049e 0x26c24dfc9cf059d 0x38435449b189ce)) (q (w 0x13945cf49d381be 0xe4c26b883493b3 0x20d42a8868289af 0x1134341c3b905ee) (w 0xaec1284a058a46 0x267e070899e945f 0x2dda522c4e90275 0x95c1da4a6388ba)))))))))) (q (q (w 0x2a36238896a94cf 0x30ca584c1571931 0xbf460e4b2b8c66 0x157c20b4b5785fe) (w 0x16ec28a870c96b3 0x2dde33c854696bb 0x6da5c9c6f30a9d 0x26a25f4c20b0412)) (q (w 0x30065c48bf38a42 0x201a613c9b709c1 0x10dc35d4c2d904a 0x30d613d81108d77) (w 0x125a47bc3d911ed 0x95c4a74c3787b2 0x28861038a20929f 0x341c5230d05))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(28,161631296610313),(32,8120885333),(39,846783026873813153361980653572),(41,1040433780048076967),(44,153933104422919),(52,11275468937),(53,11879645328),(56,1000371018179327176932072439861),(65,761166616981053492),(78,22012502021),(91,67101803230257777208434838),(98,108205649932928860409086015),(103,68726255427601),(105,8818579617206003564698),(107,3099287206958198734852),(116,14094753694022032130095),(120,9224371956933029240979),(126,67102393602628779622187150),(127,9187550532977523703905),(138,1004423675800428684),(141,1004423673720004748),(145,563003285842878486),(157,140754200363177),(158,2576175538225075449395465706487852),(159,16913375373),(160,136901949825159),(161,12148088965),(168,1315079681447600132),(169,1315106069726666756),(178,8707908163811694452869),(180,810742502202318980),(181,8412544059460740776068),(183,161631296610310),(191,1035923583082487942),(202,76171514145718916993065096),(205,9445872495206566863053),(206,208915598762037),(207,136904768684201),(209,1806001728584532012),(213,1724939137335410775),(216,108202661326179742901125124),(218,21476401329),(219,102266259734690),(222,1711543788650594349),(224,202318663221295),(232,98967322140813),(236,1067474069577007261),(243,13209192871697911955462),(244,810717210481524788),(257,175925887344657),(263,125358822826131),(264,1148557009912176828),(267,626466274535980628346148200598),(269,6936804533563708219554),(270,66498779337639293068157062),(290,1148557009912299708),(304,1477231810236170308),(308,202317387923473),(314,124258908332187),(315,14966907031),(322,170158797678754987868801066245596287189036),(347,140200551743650),(348,9408654724793481052317),(358,887298196832829572),(359,896305396087570564),(360,950348591616016516),(361,124804368744580),(366,5152306513329557715088343727079574),(368,1040432681140428950),(374,116561924366468),(375,125358017388676),(384,99143944944950097314693188),(386,15436726471),(387,436900846740488214),(392,990912327162527901),(396,1837537923642941517),(397,119860593524904),(399,76775977064510340285644950),(401,1837526928123871308),(403,923326993851793540),(405,14093884498192760496190),(406,932334193106534532),(408,37783433354955438108090450),(409,986377388634980484),(410,119860593524899),(416,1824005679384510468),(418,129661279064764051601522700),(423,118761551708365),(432,1612345298024800335),(435,227057674674255),(437,4612140935870520262664),(438,128452427041132916653998094),(466,9335079445719279796381),(471,12349366422),(472,119860996235410),(474,1153058409308160169),(476,572024229798330455),(497,262470492369526738817648836612),(498,114859316620739711664037924),(499,1148541065248735328),(502,120411020501147),(503,139649251811423),(504,1144037465621381275),(509,1148555359436914863),(513,626455090828532135695547121814),(515,1616843949111656518),(522,7748497031952146794153034841309236),(523,9335097462319832473769),(527,1144041314314469545),(545,137454121820307),(548,14942434715138039472204),(555,12913288357382778961998),(561,14295474323),(568,1616862093603823717),(590,1387164214124494893),(592,15436906723),(610,1661896990164557884),(618,117108525678739),(619,3800466180031243804754),(632,77078319276469324007325886),(636,136349106503689),(637,1819524075560099884),(638,38387305919409498479910956),(639,1697925787183595597),(640,115465624213971494951764030),(649,37480722248671019093557292),(654,130307430383788),(655,138554371571884),(662,38387490413869084560539692),(664,111234678988720772987093070),(668,9408965499558397722799),(669,131407076245678),(670,139654017433774),(671,42041297915283468525894343825541890181),(686,1878068121400131634),(702,1139547610493493461),(710,136349576364152),(711,1720444882952626235),(718,1144052860663316666),(729,76473007717346079250292900),(736,1720444884831682607),(737,77380403053828803833077845),(744,38085074455495893823635532),(745,1135011022027194523),(749,9150598490336890331256),(762,213856219611140),(763,27917778992),(764,216055242866692),(765,8560320698775009263749),(766,9298019301845659697308),(767,1751958533056086060),(768,222652312633348),(769,224851335888900),(770,945855437886111891),(771,572025879065829446),(772,990895283725639825),(773,66526963794000),(774,176478864670768),(775,138004615635100),(777,3350797),(779,3481873),(780,3547409),(781,13209192871697911955479),(783,3449113),(784,43985028694024),(785,3547417),(786,9408848406517774909536),(787,3547421),(789,3252517),(790,762601289559132622183368638470),(791,3350821),(793,3252519),(794,3285287),(795,3984951637365066612804),(796,3350823),(797,1769972931565568044),(798,136349911810133),(799,1013422626637562001),(800,1697904893777969159),(801,1819512527466643500),(802,1842030525603495980),(803,1751958535203831884),(804,1769972933713313868),(805,3800484190580791099414),(807,3416373),(809,3547445),(812,1387207102594252853),(813,115459204850625982581497895),(818,21542740062),(819,3547457),(820,3252549),(822,3318085),(823,3318087),(825,3318109),(828,3023177),(829,3481929),(830,9150598493086273863800),(832,1824016129241759820),(833,572013783833829458),(834,1783483732595425356),(835,124826092304153396034289690),(836,9408979013657022922912),(837,1837528577726980174),(838,80273342496875),(839,92368775725188),(840,1026900988382969956),(841,15385147560759206117436),(842,9335119980315284979874),(843,563005484933226578),(844,8560320698774942154884),(845,262472608284899501991146864644),(847,3449175),(849,3514711),(851,954843394345042004),(852,1134987379439861884),(855,14906113205031735230480),(856,1143994578694602878),(857,76170886956403917052772485),(860,80273342496854),(861,9408979012004332454045),(866,226505905651792),(867,1035908187637710950),(869,1008886589873487968),(870,810728206269186100),(872,1711436585125773371),(873,3449189),(874,3481957),(877,37783433363963737478234150),(879,107605171299158485925003268),(880,3481959),(882,544968543817842724),(883,1044962122310926470),(885,657604719426961424),(889,3481969),(890,1040435979876663446),(892,9187519004477435986054),(893,8120664112),(894,8412544059460740776073),(897,3088753),(898,1139534415280120018),(902,1117012568181407864),(903,1044962122311188649),(905,140754200363189),(906,3023169),(911,53332622753860),(912,9445872513899875238061),(916,1044962122310926447),(918,945892588104301574292467490895),(919,9445872513899271258316),(922,77380587575316034992365765),(932,1148555906038276252),(936,9445872501804441993429),(943,4612140935871191367748),(947,123155436830816),(949,14021128846212858519629),(951,9408979025201559150754),(952,9408668237791386419350),(953,24698019857),(955,27179327494),(957,1010270297143421492475296522288),(959,7674633757517434462344),(961,9445872502353392214173),(963,1126004373065261213),(964,9445872501803636400285),(966,32039854985043496782577668),(967,8744783632612264771741),(969,77380587534779238151618717),(971,9408979015306290380975),(974,8120680508),(981,115465624470698665555320926),(985,202318528946193),(992,2535563673064669874986708757757996),(996,1035926876180766772),(997,14648255077280829849604),(998,1035926878865449012),(999,1144039658134085701),(1000,8120680465),(1001,2535563673064669888497507639869484),(1002,140754200232117),(1003,1116972980930379896),(1004,98966516506685),(1005,1387177408666705956),(1011,193522435891277),(1019,1612345298024652847),(1026,202316515500080),(1032,1153061709319823535),(1037,13826056343),(1042,17114833121),(1044,123625283092460846325055492),(1046,66497709295870381309296797),(1050,1540287703718486098),(1051,12618036870511105556559),(1052,104465954152598),(1053,9445881505701805949078),(1054,1720444885033271358),(1055,23019135068),(1056,14094969866804146307119),(1057,188022327394323),(1058,1720444882952806462),(1059,3416421),(1060,4058770140507771895876),(1061,423386198426435592),(1062,3383639),(1063,3416445),(1064,3121505),(1065,4686036004055785652309),(1066,1071984270166614182),(1067,1720444884832018494),(1068,423386199231741969),(1069,1013432525396541492),(1070,138003475005653),(1071,9445872506202152960213),(1072,1153061709319864540),(1073,3383679),(1074,3137917),(1075,1720444885033271343),(1076,4686036004056188289104),(1077,463924093772226582),(1078,1148557009912430812),(1079,71334740735372763992096820),(1080,1612349146651205702),(1081,3137913),(1082,572025880273862718),(1083,3121473),(1084,139652204838965),(1085,37782953730596274151309358),(1086,1013431426018943123),(1087,4686022490508124471376),(1088,9408979012007419617453),(1089,3984951637365872042066),(1090,140200081932438),(1091,140200082030742),(1092,3416405),(1093,3448953),(1094,3514721),(1095,176478126587984),(1096,1445688469291941924),(1097,115465033918161135642271766),(1098,115465033918161135642271814),(1099,1148557009912430780),(1100,1607841698129043538),(1101,3984951637365066670150),(1102,1148557008301686972),(1103,1585336894333091927),(1104,572024231006363742),(1105,911230263721344474257608540208),(1106,4686036001307274756144),(1107,3023207),(1108,196270073970736),(1109,32039854985043497118449708),(1110,103366442524819),(1111,188023401275411),(1112,208915598770235),(1113,76472675441738631538278557),(1114,1139529467276443805),(1115,12617973941),(1116,140754603163870),(1117,4160929809),(1118,1071984270166769833),(1119,139100570427549),(1120,855785096015585430),(1121,120960574849203),(1122,1153058409173917865),(1123,1044936279962443912),(1124,3449209),(1125,115461677079162465094197310),(1126,70427603671345663134802062),(1127,8120680496),(1128,3383655),(1129,1540300898462031959),(1130,1720444883154198590),(1131,116010826121366),(1132,3121529),(1133,53198639728292136364343429),(1134,38388007008281438160666684),(1135,101167217787030),(1136,76775054583194764662980750),(1137,9334912788343341523106),(1138,3449161),(1139,436899746759098376),(1140,436900846270726152),(1141,1153061709319880926),(1142,21475344431),(1143,76170886956420412948971652),(1144,9298203974172413624516),(1145,1139514621721690274),(1146,117112082825309),(1147,77380587624853981760225437),(1148,1878069772278267964),(1149,4612235510914550038588),(1150,4612235510914415722556),(1151,76170886956420413016080517),(1152,23624130657),(1153,1463728159052120140),(1154,114861087508179586625536036),(1155,12349513892),(1156,12618144956902162448454),(1157,9335097462319832735908),(1158,101167217918013),(1159,1139514621251829917),(1160,137454121795771),(1161,3121495),(1162,9187334327205899813014),(1163,226505905651804),(1164,1711436586065690677),(1165,3579091739247999860806),(1166,1711437685778645084),(1167,23623114846),(1168,4612172460519632535612),(1169,1711437685778645052),(1170,23623114844),(1171,68725986926652),(1172,9408961004756541432034),(1173,8301953676907440742550),(1174,1148555905367113890),(1175,563017030878871612),(1176,563017030878797872),(1177,1139511872942620839),(1178,208915598884909),(1179,1711436586065240109),(1180,1044961022799618212),(1181,3514697),(1182,990895282853224595),(1183,18791718920),(1184,193520556818449),(1185,92915846799445),(1186,12080873557),(1187,1585447395251560456),(1188,218254266122244),(1189,1711436586065633372),(1190,1603350193733673028),(1191,1144051210053296278),(1192,633901773896604307323426144413),(1193,1026919676791791668),(1194,124807321944230),(1195,115461676867482286417764446),(1196,120960776314949),(1197,436899746759098436),(1198,103366442524836),(1199,202326045212720),(1200,175930249445405),(1201,981897982156111924),(1202,53332488536072),(1203,1031425481885720733),(1204,16711590052),(1205,1612358492500041815),(1206,12080971861),(1207,180326417088580),(1208,1783483730447679532),(1209,114861087508179586625601596),(1210,851279847053607069),(1211,3023201),(1212,38387453520385335926317078),(1213,9224371956933029675165),(1214,1148538865957093533),(1215,1044962122310688903),(1216,13135667103081949831245),(1217,7674638254518985392264),(1218,92370050818182),(1219,11275567189),(1220,101167217918125),(1221,22078996488),(1222,136901815607460),(1223,1148549312122773638),(1224,9224227824150620029085),(1225,11275468809),(1226,136901949825174),(1227,9335097462319832473764),(1228,12544222866021097775172),(1229,6789217068525882196125),(1230,3579091736498750930966),(1231,1121523315976249495),(1232,104465953898547),(1233,1612349146651058246),(1234,1121490876557967510),(1235,103370500236973927715029079),(1236,140204511707358),(1237,14093884498192559104071),(1238,16711647413),(1239,1031445275444158597),(1240,77682892871240829503873174),(1241,15237506057473788264470),(1242,1153061709319880894),(1243,13826056326),(1244,27649646686),(1245,1153058408905744568),(1246,180324604715016),(1247,7342632901535245418628),(1248,1720444884832018526),(1249,1044962122512515238),(1250,1121523316177813670),(1251,8117414164280642871441),(1252,631419243840446821342454792354),(1253,68727597416477),(1254,4612235513112969052196),(1255,109413756452999),(1256,1153061709118447806),(1257,138548599619708),(1258,103366442524709),(1259,139654017376430),(1260,8523427187534893187208),(1261,8117414164280978440349),(1262,1612345297018077222),(1263,1071984270167023791),(1264,115465033918169381509677135),(1265,226506777952304),(1266,4686036001307274739750),(1267,196270208417840),(1268,227056332455986),(1269,1711436586065633340),(1270,1071983720075149383),(1271,1040455769877504071),(1272,118761551593565),(1273,1121523316177961144),(1274,1071953480082833553),(1275,9445872497403912192181),(1276,1040435979876712623),(1277,563017031751532604),(1278,572025880273715260),(1279,6494042131851214160008),(1280,544992186069606422),(1281,631424986680775784063212077078),(1282,572013784035156050),(1283,107602515472476604881190948),(1284,104465954054279),(1285,1035944471051493460),(1286,855771900198109279),(1287,4612235516961729675312),(1288,4686036004055449993264),(1289,1612349146651090982),(1290,8191210148874247389329),(1291,1135011021691650204),(1292,1031425481885761669),(1293,131403989008559),(1294,77380661434328480975593634),(1295,101167217893526),(1296,572013783363493896),(1297,1612349146651205670),(1298,202317387915335),(1299,1657394489109307440),(1300,101167016493119),(1301,999900284091367574),(1302,15385147566807594008612),(1303,97868280283286),(1304,1612345298226176038),(1305,1139531664621265005),(1306,97318457376933),(1307,1711437685778513980),(1308,62870636653088117823225992),(1309,563005485268828220),(1310,1612349146651181143),(1311,4686036000206689370148),(1312,1720444885033402430),(1313,9445881505701738938530),(1314,140754200338601),(1315,125355601207437),(1316,1139547610023633080),(1317,180326417072136),(1318,130307430383781),(1319,1153061709319749822),(1320,1837526928593731665),(1321,1657385142790520909),(1322,1612349146651205719),(1323,1153061709117513823),(1324,24696938544),(1325,130307430523052),(1326,1153060607593251003),(1327,1026940575633997924),(1328,1148557008368713906),(1329,9445881507354093748381),(1330,1540282755446358035),(1331,140754200354985),(1332,311998672742920927859985522766),(1333,1144034165945630846),(1334,53199119357155448965939336),(1335,7305658333200229924999),(1336,24696938576),(1337,210015244632123),(1338,1657384042876239951),(1339,208924121587772),(1340,1711437685778587708),(1341,68916889244808477129572509),(1342,208915598762076),(1343,1711436584052031547),(1344,1720444884831576111),(1345,12617949348),(1346,140754603188446),(1347,195720251220004),(1348,38085074460002242498510924),(1349,208915598639163),(1350,572025879065829463),(1351,76771438557433324471173196),(1352,13209309965288424849455),(1353,3088741),(1354,3088665),(1355,1603340847884836932),(1356,1603336998922854436),(1357,307041169708493860410606272516),(1358,1540287703248683030),(1359,210015244607582),(1360,210015244501051),(1361,1720444885033345118),(1362,563016480787832917),(1363,14094897809210108289103),(1364,175930384293947),(1365,1477234009393643528),(1366,108312969494662),(1367,1040435979474034838),(1368,125354795368533),(1369,195719848419405),(1370,1139536058506838112),(1371,77078319285482020820205758),(1372,66525822746632),(1373,1040435979473830023),(1374,1720480069539807326),(1375,195720251220036),(1376,1720444884026376251),(1377,208924121587765),(1378,119860593524822),(1379,4649056922773817245740),(1380,76473265944715673285705885),(1381,1477236207812411397),(1382,15053020601238873030725),(1383,1720506457818873950),(1384,981897982155915292),(1385,180333127974920),(1386,4686035998008270356540),(1387,1026940575633998021),(1388,229255355867204),(1389,1148557009912316094),(1390,9408965499558397796542),(1391,123159329734855),(1392,1585335794821480533),(1393,103366442524835),(1394,563016480653590596),(1395,1711436585126035547),(1396,1860056473280561214),(1397,9445881521098660233422),(1398,1144052860663341242),(1399,1720444885033402462),(1400,1148557009911980194),(1401,127005942497455),(1402,10469687381),(1403,6493974569610130817159),(1404,8412665660499171803277),(1405,125356742189156),(1406,1842000837849948164),(1407,18790662151),(1408,9445872506202152607909),(1409,1603350193599430733),(1410,130307430326404),(1411,7674638256168252850309),(1412,860280448634601605),(1413,175930249560109),(1414,14610384314611744284750),(1415,563016480049487932),(1416,119860996235415),(1417,8120967262),(1418,101166210342935),(1419,1878069772278341692),(1420,1148554809278398648),(1421,1139534415280120004),(1422,66527836340304),(1423,126455112196167),(1424,14021128846212858413109),(1425,3579091739247999860758),(1426,619027450555899340452879679642),(1427,196819494387791),(1428,1720444883556876350),(1429,10884056438381826728012),(1430,37782916823603376103587876),(1431,1711436585126060123),(1432,1860043277261791270),(1433,1860038328989663254),(1434,1121526065091354820),(1435,11275526276),(1436,1121523316177813639),(1437,1148557009912447198),(1438,1121527164602982497),(1439,1153058409308528824),(1440,1720444882952806479),(1441,12752191651),(1442,33249260510085932839911446),(1443,193522570109015),(1444,77380661294714143345311906),(1445,572013783363747857),(1446,1035925232349929606),(1447,9445872506202488479932),(1448,22012280849),(1449,101167016493191),(1450,1603340847884836900),(1451,262474421489161483201370275844),(1452,9335183032362221281449),(1453,783720904035377307),(1454,5132068674705365723200650558799992),(1455,8302034753247350751377),(1456,1067452079008948356),(1457,9408879933364501004454),(1458,8744788136213570273445),(1459,202317522141229),(1460,9335178530960543547549),(1461,1612420065151172678),(1462,1153058409308528856),(1463,60479649595440),(1464,1013428677710028996),(1465,1148554809748234456),(1466,71637304344289428509073540),(1467,180877045629008),(1468,633901773859715322775500161237),(1469,18790662161),(1470,999887088273317903),(1471,9335178518314481852525),(1472,120960776315027),(1473,9335178530961348853917),(1474,1040457421158686884),(1475,1153061706366836926),(1476,911161349673182041492402323532),(1477,8302034753247350751389),(1478,8302034751047790600349),(1479,24696963089),(1480,138554371571901),(1481,233653469315120),(1482,1121523315305283753),(1483,2695489),(1484,1711436585126035509),(1485,140204713124062),(1486,12684566590),(1487,8560329682881567031432),(1488,140199679279254),(1489,9445746396612466040913),(1490,1148557009912266936),(1491,9335065929974743187652),(1492,1148557009039925468),(1493,1148557009039925461),(1494,1040432680939102358),(1495,12617949353),(1496,15369412777),(1497,1139510223473770653),(1498,175930249560117),(1499,981901280825409620),(1500,139654017433777),(1501,7220800292717316084018185115123748),(1502,71335183677961894102401192),(1503,127008962560169),(1504,14021002745424701399110),(1505,959366236768223379),(1506,1148557008301613246),(1507,9445881522748464136354),(1508,77380587633858430155210914),(1509,8560068465856640852101),(1510,8449626711987856973988),(1511,15385147558008279416877),(1512,16040902799),(1513,101166815166614),(1514,563017030140936221),(1515,1040435979876712617),(1516,101166815191190),(1517,116010826244260),(1518,8449563661043385147557),(1519,1153058409173942441),(1520,9335097462319832539309),(1521,111234163051921928396480529),(1522,1477240606530576454),(1523,202317522280496),(1524,837766848812695697),(1525,1148554809748234424),(1526,1720444884026613847),(1527,14093884498193632993367),(1528,16040648838),(1529,140204511576175),(1530,202326179414096),(1531,8560329705971311231110),(1532,138003474981060),(1533,8302034716959037333646),(1534,314468810017979606455237853228),(1535,1013429776952729733),(1536,61149660439592180930454920416830537804),(1537,124809335447748),(1538,193520556818509),(1539,136904567357609),(1540,59152836575139768046038293449271525420),(1541,1571814550109012044),(1542,32038674249289996760563716),(1543,207187024543793156),(1544,136904701575337),(1545,8781695141205238923414),(1546,130857387729065),(1547,3910970977696532979718),(1548,14093884489945752133694),(1549,1008926177124515936),(1550,32039854985043494433767428),(1551,1477234009930588228),(1552,8560118009301034123397),(1553,1153060608667254963),(1554,116558702215221),(1555,8781690634858308878470),(1556,262472305979671137239970709532),(1557,1697926886695206991),(1558,1148557009844371552),(1559,103915929854108),(1560,103366241099940),(1561,14610298741271156154444),(1562,990879889488969789),(1563,77380403053827703784997024),(1564,115465624213971494951903294),(1565,15054128499942419603550),(1566,13826056329),(1567,1720444885033345086),(1569,1612349146651090995),(1570,1477237308465479748),(1571,224855966539780),(1572,6937173413731375992848760355668055),(1573,77379554490085665703985309),(1574,1720444884832018479),(1575,1711436585125765173),(1576,104465954152614),(1577,1603336999258267693),(1578,309517049676330112222100930606),(1579,180326282944580),(1580,68727597342768),(1581,1787976885586771972),(1582,136351858450600),(1583,1860043276791988246),(1584,544992185599803414),(1585,1540353675020132434),(1587,274854729056008854737420501036),(1588,68727597416507),(1589,1603350193599184932),(1590,8781695141208057823399),(1591,77078356079875580388180125),(1592,1035947774888738918),(1593,69825901371479),(1594,1540340479806816278),(1595,14020088505352482889765),(1596,1153061707440439475),(1597,8120967260),(1598,12349513891),(1599,1040457421158785193),(1600,7231862353554427674757),(1601,77075810203988687486001314),(1602,1387176309222187044),(1604,38085074460002242699837516),(1605,140200082030615),(1606,1819512527668027438),(1607,8449419526606472929332),(1608,76472675441733133845897361),(1609,92369446740029),(1610,1026903737162039396),(1611,125906699329705),(1612,12819202210),(1614,13209192871698113282054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715734,get4 s2715734 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715734 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5c2c0c2570b01 0x319648785b89883 0x25de2a3897708d9 0x1eaa643c04d136d) (w 0x234443183cf01b2 0xdf452747ab909a 0x43a64dc5910bba 0x2382087c1110226)) (q (w 0x14d426d411383f6 0x32860f889de993f 0x21540db811309b9 0x327a089c21f047a) (w 0x16e264fc1b700a6 0x1e1c0db4ca3885a 0x171c157852c8f0f 0x10dc44e452d8b96))) (q (q (w 0x329e64c8aae994b 0x26d2654c535178d 0x279c5aa4cab8a76 0x32b62228a8493cf) (w 0x44a37acc990de9 0x44e37a8c990ace 0x2a1234ac5950d29 0x32643c343e787ce)) (q (w 0x16d23c3c5bb0a2e 0xc6a657c515087e 0x2cf43dd4cb188be 0xd2c3974cb38a42) (w 0x16e434a85bc996b 0x326c65545bd921e 0x32ae13582a68d2b 0x28ba65accb50b69)))) (q (q (q (w 0x31b426d4a2f82f6 0x145c580899698db 0x2c065ff8b06932f 0xe241b3852913c5) (w 0x32de1008c8c93c7 0x277a65cc4370b79 0x14cc4d44cbb8a6a 0x319e2928c66997b)) (q (w 0x329a65fc88f0595 0x127c4cb85bd0226 0x32645578ac88227 0x2ec1f983b08b7b) (w 0x87c48882790177 0xfce2228bf284f3 0x26404a81fb184d 0xb8612982e08133))) (q (q (w 0x86a4d8c2571361 0x20941f3421b95c6 0x2abe63e88de87cf 0x319a43dc4f310f5) (w 0x7d404c4ae389ea 0x255e2b189568133 0x2eea29fc00b0a7d 0x1c5824bbb950e)) (q (w 0x15a41e184b7043a 0x10f411985630b76 0x1e2210ec2a30472 0x243c3c344b78f06) (w 0x1dee52c877a8f07 0x14fa10bc14b042d 0x5f45a9453f8266 0x1e2657988f28f0f))))) (q (q (q (q (w 0x1e5e52787971791 0x27da52cc1631931 0x23ca582c2a3086e 0xdbc26c4b53828e) (w 0x319e3df8082984f 0x2062653c82b1285 0x5dc16e4cc1940a 0x330e2b1825085bb)) (q (w 0x1c3a33ec4590cf9 0xde440d4c7598ea 0x326450a80b6998b 0x33261c78bfc998f) (w 0x22744408ca911e5 0x95445f89869103 0x1d2a665c7ad12da 0xb0429c4ccd8196))) (q (q (w 0x14cc494453988c2 0x124a667c49f09c6 0x19f42494cd18732 0x319c6654cd3826a) (w 0x87c5f44c6781a2 0x200a66ac2490326 0x2e540418ca71982 0xe8c1d983d7174a)) (q (w 0x332c6338259044a 0xb6c56c86dc994f 0x13d440c880f14aa 0x17ac46283b51286) (w 0x332c6338259194e 0x8141008644876b 0x86e479821a918b 0x332a56cc537136d)))) (q (q (q (w 0x1041da88231286 0x319e2b3824a876b 0x148412882ad0b99 0x36426e84df0ace) (w 0x218c48483cf05e2 0x1ac2484c44d109a 0x29740db4ca781c2 0x157c2dc4a5d91e6)) (q (w 0x159c10f8c9e9983 0x5dc15b82491997 0x33660fc841e99af 0x6660cc827d0c59) (w 0x1ffa66dc0dd079d 0x337640987e10afa 0x1eb43cf857d0f45 0x338606f86cc99bf))) (q (q (w 0x1bd440dc81b09b9 0x265c0bd89df0a6e 0x2bca671c49f1972 0xbac1e188b30ad2) (w 0x33963c886f50b1a 0xc6a673c399091d 0x22d2674c4290872 0x11344ab4ceb875a)) (q (w 0x1644390886092af 0x21860bd81b68e43 0x32de1638cb70591 0xac42e04ced89f6) (w 0x33c6579890e99df 0x442679c3af0de9 0x2ffc0564cf580e6 0x42467bc0ef023e)))))) (q (q (q (q (q (w 0x33ee048812e99f3 0xdc40594cfd88b6 0x12fa67fc091025e 0xc7a680c51505ca) (w 0xc7e0bb82571362 0x1c32681c201158d 0x6da682c4290872 0x9241358d0783de)) (q (w 0x267c0e585670296 0x139c12b831f031a 0x17ac5334d0982ee 0x1c3c51789d69a17) (w 0x16e4660856309b6 0x5dc5fb4cc182ee 0x10c409a879297ef 0x343e1c785469a1b))) (q (q (w 0x4442dd802f17f1 0x344621881350f1e 0x13ea689c45f12c5 0x11345894d15840a) (w 0x14fe031853e9a2f 0x346624f815f0bf5 0x148426f8855134d 0x154c42285c7055a)) (q (w 0x218c426844d1212 0x10c421b87529213 0xb4c167870e886f 0x32640ab8b9e934f) (w 0x38406f89a70482 0x336666c8c149a37 0x34765df8cc51829 0x1c3c49583510785)))) (q (q (q (w 0x28bc2b385691846 0x10c4152890f1932 0x1aec3908ca89257 0x33da35dc4310bce) (w 0x190a67bc073026a 0xb2a13fc27f051a 0xd1268ac2c71a2a 0xd1628382d9071e)) (q (w 0x2fb419185071a1d 0xe9c55986849a1f 0xd9c3e5c3cf0f96 0x1e5a68fc84d089a) (w 0x1e5e2c885e708ba 0x33b468a81971919 0x29ba676c601032f 0x87c1284d2180c2))) (q (q (w 0x25542704d23856e 0x21141788521055a 0x218c1e783d31126 0xe645db4955909a) (w 0x1e443cb88309a4b 0x7f45ad812c9a4f 0x31925adc37306e2 0x34343b04c65887a)) (q (w 0x12bc115879c9a53 0x34a42b88701108e 0x128c0648b4f0a06 0x1e743b0422b85aa) (w 0xe7c5ff82ee9a57 0x232c5ffc34706de 0xa9409a80530926 0xf0c115827b1a56))))) (q (q (q (q (w 0x3242b085950b26 0x34aa115c4a30862 0x9ec1a58493026a 0x8ac2dc85b50e5e) (w 0x8ae25184310192 0x211c2a38abf1991 0x15c444587010de2 0x128c5a785031a52)) (q (w 0x1bcc687488b85aa 0x1d742b886450e0e 0x191468748cb8ec2 0x1c1c42386f3157e) (w 0x2d6a5a7c5710e02 0x124c5fb800d030e 0x264070858d066e 0x330c5fe8ac9026a))) (q (q (w 0x2d3c41187910492 0x222c2d682a500a6 0x16542c983c305aa 0x11142af85610ac6) (w 0x254422988cb0862 0xac42e282af1196 0x1114064822b055a 0x1274251843108a6)) (q (w 0x15c45498bba893b 0xdcc270488b8ec2 0xd1c5ff805315ae 0x232e3c98493054a) (w 0x1114158888b026a 0x8ac251845308a2 0x15842ca85930786 0x10c422280c90abe)))) (q (q (q (w 0xac409a888a9527 0x2a4c65a84930456 0x114c22884450192 0x85411484a30862) (w 0xf0a115c49d0ab2 0x157c2b085931196 0x124c3c98cb5053a 0x222e09a849d8862)) (q (w 0x23242b988cb8ec2 0x1114064822b0e4a 0x222c3ac422b8946 0x2d3e00989b69527) (w 0x14c17284dd06de 0x15842ca85930786 0x107a5adc4e5093e 0x16344954bbb985e))) (q (q (w 0x2ffe3c884e51a32 0x2efc5fb805105b9 0x151a16ec4e5093e 0x15cc38386f30e52) (w 0x2eec14e805317fe 0x2d6c2dc85b50a06 0x265c2df8493070a 0x1ca62728431093e)) (q (w 0x137426d8379169d 0x164c1e1805305ca 0x139424f85610b2a 0x16e409a8bba969f) (w 0x13944cb8729169e 0x10c42df8a93093e 0x8ac394c4450192 0xf1439a885e8457))))))) (q (q (q (q (q (q (w 0xf6c39ac43d116a 0x330407e811290bf 0x107c66c876703f6 0x217c2728d19182a) (w 0x8ac3be8757087a 0x3f606485bf088a 0x158c2c28acf1891 0x87c62441138abe)) (q (w 0xd44153853d1806 0x1cbc0eb8c2f064a 0x16fc08985b90b6a 0x172c2c28bc88457) (w 0x218c11582ad0576 0x5dc2b986ff109a 0x44a549c7610e96 0x16144268863157a))) (q (q (w 0x16f4173858c8227 0x1bfc2b987910cfa 0xf0c2b184310226 0xa9421885610b5a) (w 0x15a409282508b5b 0xd5c1e1811b0212 0x16b42da872f06a2 0x1e4c152829d00a6)) (q (w 0x1d44218888b08ee 0x3942b984f8824b 0x2a4a14ec61d0dfe 0x10c406484a3024a) (w 0x32409287588b5b 0x2eec5a785b8824b 0x1394218849f132e 0xbc429088949117)))) (q (q (q (w 0x218c44acbbf182a 0x2ffc2b986ff109a 0x127c4cb8b4f0b72 0x49444584e50862) (w 0x2d3a092c5bf0b5a 0xeac5b245ad8862 0x7c44bf8013031e 0x305420f8bf706f2)) (q (w 0x7c6272849f177e 0x2134431889510bd 0x201c3ab85730dfe 0x232a092c0c9024a) (w 0x32439485730946 0x15cc4034729888a 0x3f432787010e52 0x3243a640fd824a))) (q (q (w 0x34343b48cf0824b 0x10c44a887298ac6 0x1da45798cb89117 0x232a4a8c5631197) (w 0x5246714a938ad2 0x2a4c1e184b11196 0x222c21889510b6a 0x12c612d8445024a)) (q (w 0x33cc0bd80d912a9 0x232e1528769121e 0x1cbc1ab811b19e5 0x1e4c15287290b6a) (w 0x222c218875108ee 0x232c37f4729824a 0x222e21889510b72 0xcd400980170599))))) (q (q (q (q (w 0x15ca465c2eb05ca 0x4d4672488b9116 0x1e4465c81a50862 0x1ca609287291116) (w 0x2b5c00b82d10785 0x222e19a8013001a 0x1e8c12d84b10e51 0x46c51740fd81fa)) (q (w 0x30dc1a5834d1846 0x2edc6578793121e 0x111422d84590226 0xed409a877511ee) (w 0x10dc37f879f02ee 0x1fa43ef87530ae6 0x3f606483b501fa 0x5dc48484e510bd))) (q (q (w 0x345c3b089b908ca 0x5dc48444b1889a 0x3f406484b08e53 0x217e68b87ac8963) (w 0xefa47bc2ad1739 0x12c442f495187b6 0x345c3f444b181fa 0x3f61da80fd0962)) (q (w 0xb541788c030e1d 0x300a258c317062a 0xbe45fb831305aa 0xe3c1918603006a) (w 0x37467644b18962 0xf8a42fc0c1019a 0xf8e18b831505b2 0x65c072805b0c01)))) (q (q (q (w 0x3343ae885f1527 0x188c33380c90182 0x2fe255ec5730e16 0x4440408b8305de) (w 0x243c4598d110f1e 0x37c4d34081826a 0x2afc1868546959f 0x65c27984f5101e)) (q (w 0x2a1a186c05b0c02 0x217c4f4880f0452 0x33418680e50792 0x188c33386ff0182) (w 0x1bcc38088470e16 0x4ba114c5730e0e 0x39406c82170132 0x111416e822893d3))) (q (q (w 0x2af4114c5bf026a 0x199c18680e4957b 0x1c04423870b0c46 0x217c2b987070de6) (w 0x1c2c33380c1019a 0xec1e9430d8ae6 0x33442f860101ca 0x65c42686230182)) (q (w 0x218c54f870b0cce 0x1c1255fc5730dfe 0x2642b4812f08ea 0x2af455f4b4f945e) (w 0x2afe02d8cec957b 0x2a4e06080cd1525 0x3f42df8abd0be1 0x16340778b00957b)))))) (q (q (q (q (q (w 0x23c1048cc7025a 0xaec0d281350f22 0x188c42f80e49603 0x17c1f1867f0cce) (w 0x2045808743072a 0x114c09a82dd1026 0x3342df844508a2 0x208c1da84370182)) (q (w 0x2d6e06487610f22 0x19f405883530789 0x824580847908ea 0x13a23cc135011e) (w 0x188442683a705b2 0xa7602f829d10b2 0x185430b8087013d 0x37442f85f90cc6))) (q (q (w 0xe5402f89e3053a 0x77423c8743040e 0x30406688130102 0x1e4441183b5086e) (w 0xf12043c0c90ec2 0xc0c23a84591196 0x13945df82dd17ee 0x16fc09a8087093e)) (q (w 0x3243b083b5086e 0x211c3e5408796b6 0xa7632e865f109a 0x11e602d82f91095) (w 0x16fc2f88abd010d 0x2b6426e408781fa 0x159c42a80e10c2b 0x185e0bd8af31456)))) (q (q (q (w 0x25c0be80e100a9 0x232c16680690606 0x24f41e1807d00ee 0x22cc2b085930222) (w 0xb32034c783121e 0x88407083c305d6 0x1a45798a2b0ad2 0x13bc30b808080d3)) (q (w 0x202034c13500d2 0xf142b488cb15e6 0x11d422d8459116a 0x1da4092806980d2) (w 0x17c41da80c9086e 0x21c07e825b0b7e 0x3241148752810f 0x22543e587e0812f))) (q (q (w 0x211c0668367012e 0x1bfc431884d0e02 0x15cc385866710be 0x1e7c1da87e50fd2) (w 0x16fc1da85f1010e 0x19ac171408781fa 0x3dc1a287ba812f 0x345434282dd01f2)) (q (w 0x1ccc3bb8949026e 0x1efc2df805f00b6 0xc4a07ec0c7017e 0xf2c62387bb159a) (w 0x3f425880e509ca 0x2fc3df844508a2 0x326207ec93b018e 0x1cbc2da822b0a36))))) (q (q (q (q (w 0xd9c07e8113112a 0x199c311884d10c6 0x15bc38586ff0e12 0x1ed4218876d02ee) (w 0x1f0c3cd874f076a 0xb7424e4229810e 0x15a4517422b826a 0xd441ab83c30236)) (q (w 0x225408980810b6a 0x218c115844510b6 0x5dc2b786ff109a 0x1ed4218876d0b7e) (w 0x21c3e1879b076a 0x345c3e141138452 0x44e04381130f72 0x343c68a852b04fd))) (q (q (w 0x37462387770453 0x3f444a87bb0f96 0x213443183670de6 0x1c1c3338623108e) (w 0x1c2c38086ff0e12 0x1ed421887bf0ade 0x3f63cd80c7076a 0xe6c0778ad71635)) (q (w 0x1dfc09684870732 0x15c02f8733011e 0x20415d89e9026a 0x5dc09a843105ba) (w 0x46c2de42dd8eda 0xd4c1a88569034a 0x225458d87050102 0xb74222847510b6)))) (q (q (q (w 0x1bfc311884d10c6 0x1db42df856f0e16 0x1d3c1da87b50862 0x96c03442dd81fa) (w 0x10c407e874f05ba 0xed43da85bf0be2 0x44c04387c30eda 0x21e06e847880d3)) (q (w 0x10f42c983ab12f5 0x44e394875681fb 0x300c124802b1a35 0x1d9c07086f90ace) (w 0x4ec18f825702ee 0xb76273857d0efa 0xa7614e82f919d9 0xb76273872905b9))) (q (q (w 0xc7e273831f0275 0x11d642f844d0cc9 0x140c0a68d0916d1 0x337416a84a9095a) (w 0x157c24c849f1806 0x1d5c09d831f133e 0x2d1c273857d0ada 0xed416e86bd0d9e)) (q (w 0x245a16ec0690192 0x10f43ab8113089a 0x3242be82dd07f2 0x3352089c06909ce) (w 0x15c39b8193036a 0x187435e80e51282 0x242406c844d0cba 0x342c0bb831f0fbe)))))))) (q (q (q (q (q (q (q (w 0xed4089877504ae 0x1d42089c06909ce 0x6d62f583d516da 0xb7608980690f46) (w 0x334226829d0f49 0x224c1b28a9f0182 0x213422683d310c6 0x11344498521167a)) (q (w 0x11d214ec863109a 0xa742268863153e 0xa7422689b8853b 0xa7616e811300d2) (w 0x44c14e83b50f3d 0xa766518bb68227 0xbe41d4809d01ad 0x1af4426899d079e))) (q (q (w 0xe4c23686c111ca 0xc7c3cd409d889a 0x1ee404e82dd81b2 0x2761da87b5036a) (w 0x1efc68f8cb31125 0xb74431884d089a 0x11b435f86bd108e 0x274063844d0726)) (q (w 0xed43da81b50f72 0x1d5a034c11300d2 0x1e6204ec765104a 0x16c6064113904a) (w 0x39412e82050402 0x188c13d82a70596 0x1c2c2dc81d70cce 0x16445d584310bce)))) (q (q (q (w 0x1d943ae87570ae6 0x68434242dd8ec2 0xacc1d38ab305e6 0x213432b83cf07a6) (w 0x144a48201108e 0x1bec3ce87010dfe 0x11146938ab50ae6 0x10f43c9849d04f6)) (q (w 0x32921b2c4e50343 0x1d1c3a18a4f11ee 0xd9423ac13908ee 0x7c21b2c4e50e6a) (w 0x2fdc2da80110d76 0x127c20b85ad195e 0x6820f8c177087a 0xd940f8873508ea))) (q (q (w 0x20c20d0c05f00b6 0x1ec20f8c7910d76 0x3940d087690d76 0x7c42b7870b0c46) (w 0x1cd41d588ca8343 0xadc64d88b5078a 0x1df440583db0e42 0xf120d0c43d0342)) (q (w 0x121c1cd807305de 0x824047877f0156 0xd9609c843d0102 0x2b241d6808b05a1) (w 0x1cc177851d0786 0x233405a807900ee 0xd92177c43d030e 0x19621b2c5e70f32))))) (q (q (q (q (w 0x774128818f191a 0x336468e83791772 0x13945df8c15083e 0x1d1c300817706ca) (w 0x15c02f805b0f62 0x1c2c311865301ca 0x179c0f8882b0ade 0x151c4878b7e86cb)) (q (w 0x5dc27085210a6a 0x394178830b0f46 0x188c42686f307a2 0x1bfc38383a10aca) (w 0x16442b788b50e16 0x17c4403877d07b6 0x1a416e81a106ca 0x68606080cd0192))) (q (q (w 0x814357818905dd 0x1bec3ce86f5040e 0x11cc13d82a51256 0x4d421e87350f26) (w 0x105c2d68cae85bb 0x116453582dd09ca 0x5dc115821708b6 0x8ae09a8799087a)) (q (w 0x20216ec2bb169d 0x8ac10b82dd083e 0x1e6409a87b102ee 0x209404e81f1087a) (w 0x5dc12d40818c02 0x15a40f8c24b1742 0x202c1ed88b5057e 0x36406e809d0102)))) (q (q (q (w 0x33406480690342 0x10c43cb40818182 0x179c21b8a628343 0x1fb43a987df07b2) (w 0x32403483b50102 0x85e0f5895e8103 0x10f43908ca918c9 0x1a2c298422b8b22)) (q (w 0xf3c49282dd8dd2 0x190407185f90c06 0xe8416a8a4b183e 0xe4c1ed88b5078a) (w 0x10f423280c1019a 0x223449d86ff109a 0x15cc38386f30e12 0x20c4064876505df))) (q (q (w 0xd9604080690986 0x19042fc860305b9 0xf141df82d50742 0x249458983db0896) (w 0x1c2444684650726 0x130c16ec7070de6 0x1d842b980c1019a 0x11844d444178192)) (q (w 0x10a421c8ad10a66 0x105e2c880c9082e 0xd9420b84c305dd 0x222a21bc0690102) (w 0x26bc173811b197a 0x7c41e2858d005e 0x15a42c88437057e 0x11941ed88b50756)))))) (q (q (q (q (q (w 0x2041b28417087a 0xb040fe41f180d2 0x14d40b98209011e 0x232a1b2c1331922) (w 0x17c31044178a66 0x26a43b98736886f 0x2c4c1fc844506ca 0x1e7c2c88775124a)) (q (w 0x1c2444683b50fda 0x1d4c2b987070de6 0x7c43f480c9076a 0x2060408069076a) (w 0x300c018802b173d 0x37c4cf80e10d62 0x1ec42738257063e 0x2040648765087a))) (q (q (w 0x1da411541f180d2 0x8ae2f28a67024a 0x11d629984611675 0x7c6040822b03e1) (w 0x11d448782110539 0x17942c887751022 0xed40f887ed0ea6 0x20604080c900d2)) (q (w 0x2fc26182dd0add 0x1f1c0d087b9018e 0xed43da876d00d2 0x31ea0f8c0810f86) (w 0x6843dc81f107f2 0x1ed43b680690f8e 0x7c604087c3076a 0x1cca115c43912c5)))) (q (q (q (w 0x1bcc5f1879b06ca 0x15bc3848707111a 0x1db40d087b90b22 0x7c43a787c3087a) (w 0x1a43e383b50f6a 0x14844bb41a18102 0x290c4da844503e3 0x21bc3908bc90a06)) (q (w 0x1f1c2c8876d0b3e 0x10a4115429d8726 0x11d4408829d0457 0x1ee43e385e50ada) (w 0x2043da81a1036a 0x1362034c3b500d2 0x60e2af84e10306 0x68622883a7079d))) (q (q (w 0xf3214ec1331921 0x81c39842dd93de 0x211416e85cc86cb 0x11de1d583be85bb) (w 0x281a23cc5690491 0x4ba24ec3a10aae 0x23c67f812707e2 0x12b61d5856a87e3)) (q (w 0x12c62c882c11791 0x130228dc98b0629 0x29342db43bb8776 0x287228ec2390ac6) (w 0x14ec2f0453184a6 0x29722b2cc2f1956 0x10c45bc457d9022 0xcd416845ad87aa))))) (q (q (q (q (w 0x212c5d1851a8b7b 0x185e2908a548b9b 0x18861c6840f08dd 0x330a320ca850ec9) (w 0x11142ef465982da 0xab43d88b130b22 0x15dc3858667058e 0x2fb4340466584f6)) (q (w 0x1cb41658d150a86 0x1c2c333846d180a 0x2a7c4268709111a 0x15dc37f8863089a) (w 0x2a122a1c27b0cca 0x16e4674866588c2 0xfbc58946af8b22 0x7ac2a446af8d5e))) (q (q (w 0x150e2a186ae8d77 0x1eaa106c1cb0419 0x1a0a357c9c10aa6 0x2b1a1dcc3b90aa6) (w 0x150c3d1468383d6 0x1ba61a3839c8a87 0x9ec13f82170b75 0x228a10bc6fb0592)) (q (w 0x85c13d86810722 0x3d409242178df6 0xec24e83d08deb 0x311c0a880e51536) (w 0x30cc191862b018e 0x111c2258623081e 0x3ec063806e82a3 0x22ac309806f84ca)))) (q (q (q (w 0x544237839114a2 0x199c3d482c70dea 0x1c04423870b0c4e 0x1c2444686ff109a) (w 0x9fc223844b0ae6 0x167c10b8201040a 0x1bcc5f1870b0cce 0x188422586810e0e)) (q (w 0x2c4c2238709111a 0x15cc2b685f10b22 0x3ee3d484650a86 0x288c4d485330f4d) (w 0xb2413f81eb03ca 0x1c2c33387a90df6 0x5462b986ff11a2 0x22ac13f806f058d))) (q (q (w 0x33a40a88201040a 0xc8c30980fb07f2 0x111422584470d02 0x16445f186211626) (w 0x11942a1856d0be2 0x1c2c31386670f52 0x1c1c3798709111a 0x26a207dc7a50ae6)) (q (w 0x23442b682ef0c2e 0x15cc2c885bf0dfe 0x85e21e8c6e82a3 0x150c2b681510be1) (w 0x4cc10b879b08ca 0x2f8c3988b13088a 0x3ec3a685f10b22 0x1c24383888d0de6))))))) (q (q (q (q (q (q (w 0x150c2b687a50ae6 0x2be408840fb88ca 0x302c210415194f6 0x10f43c78b68842f) (w 0x149417e887084cb 0x103e54f882a85df 0x19aa210c38708d9 0x186c1e9449d8bea)) (q (w 0x184e41a82f70aae 0xffe22383ff08d5 0xa3413f85130d75 0xf4c01d8a9a851b) (w 0x29440638c4701ca 0x1c2c311859f0f52 0x1bfc426862107fe 0x2234236838b08d6))) (q (q (w 0x3002289c5770e12 0x164438386f30b3e 0x15dc384888d0c42 0x22ac037879c8c2f) (w 0x189c100820504fe 0x191c30886810e16 0x15dc384888d0c42 0x1bec14682c880df)) (q (w 0x1a0430b846700de 0x1c2c333859f0f52 0x22342c88be30c42 0x15dc38386f30e12) (w 0x17c4289844b088a 0x11942a1856d07fe 0x1c2444680fb0946 0xfec459406f8aee)))) (q (q (q (w 0xbdc05587a700ee 0x15c2a7830f03fe 0x2244a38343067e 0x31ec1c9868f042e) (w 0x4cc1ed8ceb135e 0x164421e8be30e62 0x1da43d483ef0e9a 0x11942b683b50b3e)) (q (w 0x1c24446893b01f6 0x1bc2bb87070de6 0x2c4c223844b088a 0x3ee00982d080df) (w 0x1f2a146c52317d9 0x7c17143fb85e6 0xe21ffc315061e 0x149c18a89811656))) (q (q (w 0xbdc52a8a310936 0x19a461945138726 0x182c187833f07fe 0x150e2b787091276) (w 0x137a308c06d0221 0x185e1ce8adf06e6 0x85a313c2890f39 0xd0c10b462b874e)) (q (w 0x30430146bb8a8e 0xc2c1e946f5819a 0x25243108c3308da 0x29c2185c01d017e) (w 0x1aec23746218726 0x1c1c3798709111a 0xa8464188f28d77 0x150a37cc21904a6))))) (q (q (q (q (w 0x144e1c982f70a26 0xf1e2ab83c7098d 0x234449d888d0a25 0x1c0437f8709108e) (w 0x218c35745438aee 0xc2c1d480d68d5f 0xf3c1e9801d0076 0x150c58940d781ca)) (q (w 0x13dc51e430b876a 0x1bfc468830b09ea 0x32435d430b8aee 0x178c29083930aea) (w 0x1ef441082bf0b22 0x112c223830b1032 0x1a45898445089a 0x35a2a1c3b50b3e))) (q (q (w 0x1c2c37f8623109a 0x2d4c12740d78aee 0x9ec3ce82ad1182 0xab45a146bb84a6) (w 0x94c13d86f90f3a 0x37c6534705975e 0x20844ab85b88e53 0x35c06c82e10d76)) (q (w 0xfe438285f1081e 0x1c24431888d08d6 0x15b41da85770dfe 0x94c185822508ca) (w 0xb8206bc06f0a86 0x113438288210e52 0x150c037814301ae 0x1abc37f406f8616)))) (q (q (q (w 0xd2c1a384b881af 0x3252185c39d05c3 0x5c410d440f9412 0x384168454384a6) (w 0x1aee300827e8d5f 0x1e8a382c1370e61 0x1c845e3472d80de 0x25ac52a87b10a42)) (q (w 0x234421887690f4a 0x1cd639685710dfe 0x13342a880d90cb5 0x1ec42918a3d1366) (w 0x1bfc43188d1104a 0x15dc2b6825b05ee 0x285452e465b8e5a 0x4dc42b8997055a))) (q (q (w 0x1cc42a8849901b2 0x2e3c51e89b3088a 0x20943d885230772 0x234417b84310ed2) (w 0x1c1c37986ff10c6 0x13b439a865b0aee 0x1922276c72d0ada 0x18c4513854d067a)) (q (w 0xac460b816f040a 0x154401f8857055e 0x28f44d984cd17da 0x1ea43d883670a46) (w 0x1bcc43188d105ee 0x179c2bb86ff0e0e 0x13b63d3872d09da 0x196e2f384b11789)))))) (q (q (q (q (q (w 0x189239ac3ab12f9 0x16443be87830a72 0x1dce07082508c4b 0x1cbc09a83250ac9) (w 0x2274390868908ba 0x159621885910bce 0x1d9c344c8c10435 0x1dfe3be82530286)) (q (w 0x1dfc3c7c2bb11c5 0x174565477f8efa 0x8e01183128f27 0x37431880cd0bf1) (w 0x22bc4688a010c26 0x184e2bb86ff109a 0x1e5e1d480db1405 0x288c43882ff181d))) (q (q (w 0x99c131855c8f57 0x195c34282b3074e 0xf4a002c0051292 0x12131c0dd05fe) (w 0x117c3cb8c1b066e 0xab440185d508c2 0xea453240059016 0x1e5e5f987aa84cf)) (q (w 0x126c3fb880b000a 0x1c041318267019a 0x1bfc42688d105de 0x3343d540058aee) (w 0x204624d87f70182 0x26d42f184450009 0x1bfc46888110a42 0xab440585910aee)))) (q (q (q (w 0x9240ba86ca800b 0x94c10c81430886 0x164415680050f72 0x1e72002c06f1016) (w 0x21341338601191a 0x204640185770dfe 0x6c617b88af0361 0x204422280c10f2d)) (q (w 0x16442bb86ff11a2 0x1eaa3cbc0cd1016 0xc000826307e6 0x1bfc468884d0f2e) (w 0x640585910aee 0x149c4878b7f0a91 0x1d5c00081dd0402 0x15dc38386f30c4e))) (q (q (w 0x1bc40585910efa 0xfce3bf87b88003 0x603780050002 0x6c2002c2250ac9) (w 0x2acc54746278936 0xbfc13183d1074e 0x189a3cbc06f01ba 0xbbc0028797019a)) (q (w 0x23444268701108e 0x128400085770dfe 0x1be40f4400589da 0x1bc218889d0b3e) (w 0x1ca434446278226 0x189c3e382530286 0x41568113000a 0x2272313c4ed0942))))) (q (q (q (q (w 0x2eba344c431173a 0x1a243e3879d04f6 0x13b40008627000a 0x1bc55a40018942) (w 0x23444b540018002 0x284a002c5770dfe 0x234437d8205182e 0x148c2bb880f0dfe)) (q (w 0x189e13d82b1055e 0x5d40708cc304c9 0x189c688893d0d22 0x3243ac81350862) (w 0x13b400080050ffe 0x26ca313c2ad00de 0x30e217fc0dd05fe 0xbfc43188d10c4e))) (q (q (w 0x15dc37f80010a46 0x1e3c207824e8c4f 0x1eec57d81430a86 0x400287810c4e) (w 0x35c2b7400189da 0x19242878a26800b 0x5bc60b8631040a 0xd9c4d984cd007e)) (q (w 0x148c5f688d105ee 0x1c0c15882af10c6 0x234451e84f70ade 0x218c61c403f8a46) (w 0x283206bc52311a2 0x20d40448133057e 0x2e3c06c85570e76 0x234442689b3147a)))) (q (q (q (w 0x614485416f85ee 0x7f43128567030e 0x25444289a904a2 0x148415f87830ece) (w 0x26bc365817502de 0x1df42b683db19d6 0x15dc38386f30dfe 0x3243ab843d0b22)) (q (w 0xfc06b409580de 0x1bc04a880b007f 0x1bc1f985770dfe 0x155c6318cc6812b) (w 0x26cc51e874701b2 0xbdc468884d171e 0x8540cc416f8f32 0x1dc15281da8333))) (q (q (w 0x1d1c0ac85170416 0xe20b7cb8f02de 0xe3c35b83150c6a 0xe9c2658a8908aa) (w 0xbdc5008a9d0aae 0x17c1ca809e8073 0x4bc3a38085040e 0x2163cc8c99198e)) (q (w 0x252425f805d15a5 0x145c3c189710abe 0x2140d281b902b2 0x3740cc8613088a) (w 0x149c292803901b2 0x20ac3cc813502de 0xbdc457809d104a 0x194c04a843100de))))))))) (q (q (q (q (q (q (q (q (w 0x2344426870b0c32 0x1bcc384893b0dfe 0x128c06485770e0e 0x1bfa042c00109da) (w 0x2160428577007e 0x13d429385250071 0xbdc468884d1366 0xab408984028073)) (q (w 0x325c129827b058e 0x167c0f4803901b2 0x1c2c333809500de 0x15dc384893b0dfe) (w 0x15dc37f8085007e 0x2002000c4ed0002 0x89403780010aca 0x1ef201fc0011042))) (q (q (w 0x227401f80858a62 0x1e1427688210bce 0x403788010862 0xfc40c830c807f) (w 0x3dc1a240958002 0x114468a868501f2 0x16c3e586011292 0x276072801d017e)) (q (w 0x4d4132856114f5 0xd9c04e875b0546 0x213440684311032 0x94c5ec821a817f) (w 0x1ef405f878501b2 0x188c423803f012a 0x1c0437f87090cce 0x2004276856f0e16)))) (q (q (q (w 0x31c201fc06f0002 0x25f42f0849306e6 0x196c22e84b1026a 0x3243ad85e70f0a) (w 0x10c401f8bab0a2a 0x21403780011002 0x1e1441085e7113a 0x13b403788010862)) (q (w 0x206454940858002 0x188c333881910be 0x404285770e16 0x2145d887bc810b) (w 0x600084ed007e 0x201fc3fb07a5 0x1dfc396408580d2 0x8da037c08500de))) (q (q (w 0x28ba04ac5bb149a 0x179c44040bf966e 0x407bc7690f62 0x3e603780850862) (w 0x345413f82b111d9 0x1d3404e80dd0eee 0x1ea43d28367074a 0x1bfc04280f9109a)) (q (w 0x1c2c31186670e12 0x1bc2bb8701108e 0x3e60be8772813b 0xa6c029825318a1) (w 0xab43ce40538542 0x45d7827b00a6 0x12fa029c09d010a 0xbe42e6409d85d6))))) (q (q (q (q (w 0x1ddc09b80dd00b6 0x3dc1658d1506ca 0x1c2c33387a90e9a 0x9ec00084310aee) (w 0x1be03780850546 0x2fa04ec1670139 0x16c404e80bf8432 0x21424f88f300de)) (q (w 0xb42037c00100a6 0x244459b84431576 0x8640db8595056a 0x4029849f017e) (w 0x1bc541816302ce 0x63b48053010a 0x14c0008bb10109 0xfbc1dc87b08003))) (q (q (w 0x6c2029c7a30f4e 0x1af4037c84d11a2 0x11b4042c05b00ba 0x32b405fc2f711d2) (w 0x1e9c3d2849b0726 0x14a07bc0530f46 0x3dc00087ad0bca 0xed42328cde80a7)) (q (w 0x14e02984eb0002 0x237a07bc0010f59 0x11b43648623127e 0x5be03480528227) (w 0x1a20ccc4b700d1 0x11d467441e9844a 0x994390857c84cb 0x3dc03487690f62)))) (q (q (q (w 0x180c114426580a6 0x44c02d805d0c02 0xd9c379826704aa 0x1b0c333884d10c6) (w 0xe4c23686c90d7a 0x1ea43d287690e9a 0x10e428e4229889a 0x8a213fc9f70466)) (q (w 0x9940b780530332 0x1e2413f416f81ee 0x1df403482550432 0x5be02980f702de) (w 0x864124817b1265 0x2520ccc06904aa 0x15842b48b6906a2 0xa8c2bd88b5078a))) (q (q (w 0x66204ac43d043a 0x1aea0ccc053055a 0xb2416382670402 0x1b2435e8667109a) (w 0x44c236805b00ba 0x1da43a683ef0726 0x2540cc82550f52 0x1e8c2f2805300d2)) (q (w 0x14a04ac0f702de 0x3dc029c095036a 0x95c4d8857e812b 0x23642b840f789ce) (w 0x5be20489fa8227 0x66638c86f30c41 0x225c10884b31499 0x6d63898a1d131a)))))) (q (q (q (q (q (w 0x87627b84f5098d 0x23ea114c50510a5 0x123a132c411052a 0x339a13fc4590846) (w 0x155c1e642b588b6 0x28ea186c36106be 0x53c571435f8822 0x211c3708b5514aa)) (q (w 0x16241e8869d0d42 0x14142d386d10aa6 0x1c443678b0305ee 0xca4197839e874b) (w 0x10942488137091a 0xfee38a854a87e7 0x15aa201c2070595 0x1eda207c1490296))) (q (q (w 0x1a9a212c7b5076a 0x2a5a23ac001076a 0x51c43044b185b6 0x1cd225bc49f09c2) (w 0x141431644ed8856 0x7407244f78a1a 0x8642c68250803b 0xa3c1408bfc8a1f)) (q (w 0x6f454589708a3b 0xe8c44c84b08a63 0xd3e2b4834e8a87 0xc8a137c26f0555) (w 0x113444f8c0507fa 0x19541598587154e 0x294a2a5c6450c76 0x138c25e43918722)))) (q (q (q (w 0x162c2c4887a8acb 0xb1614582c48afb 0xe92183c2f7060d 0xa2c4d983a58936) (w 0x20942f087eb0a42 0xbdc2f482bf08ba 0x1b6c13d895c8b63 0x1614290816d0302)) (q (w 0x11744e885e10492 0x13ac3f58219057e 0x1ed412a8713036a 0x17a43f087750b62) (w 0x295c1e944eb8986 0x1e7a2d8c84d1366 0x27442b1824b04ae 0x17a427580d9057e))) (q (q (w 0x1f8c533879e89d7 0x1e7a275c5e909d6 0x17361eb87e31822 0x16c0f3c8d103cd) (w 0x126c145851b074a 0x9ec58b461385ee 0x192c4ae86dd0aa6 0x160c0b681811462)) (q (w 0x184c3da82190492 0xc8c31982bf188e 0x95c22584471866 0x1e7c05f82df05b2) (w 0x1fac28283930c6e 0xbdc24d87e50bca 0x604620879e8303 0xf5c3f087df0b9a))))) (q (q (q (q (w 0x139c5cf418189d6 0x2bfc30144eb84ae 0x22bc54e8ab30646 0x114430e86cf0d46) (w 0x2d144bc89b30dc6 0x1f9400d8a0b12d6 0x1f8c17b849b01b2 0x173407086a68b9b)) (q (w 0x17360c087ed0fc2 0x38468d80630d4d 0x92415688bb0e6e 0x139c0bb899f0ace) (w 0x95c3ba80d90b9a 0x16c30145cd8f3e 0x2acc19180e500ba 0x1b3c35188af153a))) (q (q (w 0x26cc37184510c3a 0x282c4b58b4512f2 0x1f8c17b849b0fca 0x18762298d0e8c27) (w 0x1c9c3c983b90c06 0x2344370893b0dda 0x374505896b0dc6 0x1f8c17b861301b6)) (q (w 0x1f843f285cd129e 0x17363cf81810fda 0x1f945058c191a1d 0x234437086ed0e4e) (w 0x934156816d1462 0x88412b80df0496 0x6043f687e10986 0x253a312c5cd0f3e)))) (q (q (q (w 0x24ec3c9462781be 0x25ac62386358dc6 0x184e3f182f70c26 0x189232ac6350c35) (w 0x173431387e30c26 0x1f840c087ed0f3e 0xed400087de8303 0x184e14586e48b9b)) (q (w 0x18963db80010849 0x2e32313c5e50d29 0x44373465b8736 0x982344c14b028e) (w 0x15141ff4261867e 0xd0c61445458a0a 0x52c0a284ba8d6f 0xd8417a830e8d77))) (q (q (w 0x1b2e28a84be86c3 0x148c61f8b151365 0x51449c46db90c6 0x144c22b46e58296) (w 0x19245c486b50812 0x1394363853b06b6 0x1bcc2a387690686 0x211c468893b111a)) (q (w 0x1c0437f87090e0e 0x31ec589856f07be 0x6b4008800b002a 0xe4c25185210f16) (w 0x115e274868e835b 0x2c00a81ad0f22 0x1b9428f41ad8022 0x14145c945138976))))))) (q (q (q (q (q (q (w 0x13a416486910cc6 0x15c0c588c703fe 0x95c1d780d90a36 0x440058147028a) (w 0x16442f143af802a 0x17143cc85e10be6 0x1b9615684450a42 0x2c37cc4750d71)) (q (w 0x13f2381c011002a 0x6b435d44fd8f16 0x17cc28285e10f02 0x13f43cc87030f2a) (w 0x151c10285030686 0x119415686e517ce 0x31ec58984450726 0x1f5c2bb87070de6))) (q (q (w 0x6b600880150016 0x10342d18a751155 0xf7c3ce878b18d2 0x80410287070de6) (w 0x15dc38586670592 0x13f437c879489fb 0x2c00a8b1318f6 0x1e6227ec3930022)) (q (w 0x1aee222844d1736 0x2c00a84e70d1d 0x1aec35c46e58022 0x1e44008800b002a) (w 0x1b9434446bb89fa 0xe8441a86b88dcb 0x2ca43cc8591081e 0x213443186e50d8e)))) (q (q (q (w 0x5435d846d0d7a 0x1e441c980110016 0xebc3b4440f89fa 0x13f43c8839305ee) (w 0x2c35c840f0f2a 0x1e121d7c011002a 0x13f43c883af0dca 0x1da412b8b42875f)) (q (w 0x6b61d781ad055a 0x52c0a281a70a25 0x33345d9876c8297 0x5160a2814901a2) (w 0x275a1d7c3fd15cd 0x138c4e284db16e6 0x5160a28774881f 0x89412a8c7d0ed9))) (q (q (w 0x161c262854889fb 0x12c2262c5050a46 0x2b02258c7170da6 0x2d0c60b8863055a) (w 0x814021871104ae 0x131443889eb03be 0x11c4291858713ca 0xa2c37286c70f16)) (q (w 0x4400580150ed2 0x1de44a18774898b 0x95c2f4878b1376 0x1e643b481ad0efa) (w 0x1e5427e86cd098a 0x1316008800b002a 0x6227ec0d10d99 0x115c0a540198192))))) (q (q (q (q (w 0x2c00a84c50f02 0x16b43a8414b8022 0x16b222bc3d50bd6 0x6b43be814b0bd6) (w 0xf540a585eb0ea2 0x52c0a281ad0efa 0x31f4129868e828b 0x52e008800b002a)) (q (w 0x233434480390d8d 0x47c27683350732 0x2d0c128825b01b2 0x1c2449d86ff0292) (w 0x44403c810b0b7e 0x3243a584330272 0xa2c20186eb028e 0x6cc0d382a90cce))) (q (q (w 0x15cc38581ad0efa 0x11d43ca814b0d9a 0x5400581450fae 0xafc06886a70022) (w 0x54005814b0d9a 0x114466d411f8022 0x30420e8601074e 0x19cc06680d10192)) (q (w 0x1c42c385a70a16 0x28dc3c5866710c6 0x47c3cc8701109e 0xa2c0d686ff109a) (w 0x11d43ca85730e16 0x5143eb814b0d9a 0x1ae400880150016 0x2e00880150016)))) (q (q (q (w 0x269a008c50b0b49 0x2c9c455411f89ce 0x13640fb853c828b 0x53c642414989ba) (w 0x30c20a5c9370526 0x28b42d5814d04f6 0x15aa0d3c84f0a0a 0x17a453141ad8432)) (q (w 0x7de005811e8367 0x297a154c4e911e1 0x1afc02b81a7032a 0x23d41c9892511ce) (w 0x31cc3588a610d52 0x7dc36382f705a6 0x89434680830d4e 0xcb456282cd05a2))) (q (q (w 0x8640058333064e 0x69e1ea83c0832b 0x20c35381951836 0x2b1416882cd0d1a) (w 0x2c1998327065a 0x2d22041c68f044a 0x26240cac21908ba 0x12fc0e789da866b)) (q (w 0x20c27e41cf83b2 0x131624d875e8783 0x15745aa82270b4d 0x25ac36e8847109e) (w 0x89e24d85050b0e 0x101a1d2cc5f0749 0x14ec2f18a31088a 0x22145ec856302da)))))) (q (q (q (q (q (w 0xbdc15f8257110e 0x1b1c1d280d90d8e 0xccc1968ac503ee 0xc9c2cf82a90d22) (w 0xa2c169800b059a 0x1b1a1d2c0830d9a 0xe94358822703ee 0xb4c2cf82a90d22)) (q (w 0xc9c1968ac5059a 0x20c366800b0666 0x1cbc1fc84d683ef 0x17945758bdf088a) (w 0x306c50286b10b22 0x1a9c03486c71492 0xcb456280830782 0x95c0058333064e))) (q (q (w 0x2e9a0fbc1f70d52 0x2fa113cc1b07aa 0x239a1d2c5570792 0x180c1e1805b07f2) (w 0xb7c1d2886b0646 0x155c346863705b2 0xbdc28283a70752 0x69c60d8393158a)) (q (w 0x1aa416982a90d22 0xb441e086a703ee 0xccc193832d059a 0x47c36341a78016) (w 0xc1a08fc00b034e 0x17945758445074a 0xe4c63986b10b22 0x47c03486c703ee)))) (q (q (q (w 0xc9c1968ac50106 0x47c113800b0666 0xc9c19682cd0666 0xf04353800b05a2) (w 0x24041de40838d1e 0xb441668c1b07b6 0x1c2444680410d4e 0xc9c1968ac50ade)) (q (w 0x20c3eb800b0666 0x662198018823f 0xf0a0d3c5231479 0x1a9c16882cd0032) (w 0xc9c1968ac50082 0x20c3eb800b0666 0x94c1274019823e 0x30fc06c816d055a))) (q (q (w 0x27041e38a9d099a 0x234442682f70a46 0x161c2b786ff10c6 0x20c3eb84750d52) (w 0xccc193832d158a 0x23d44a541f78016 0x1b1c63f8691044f 0xb44166858703ee)) (q (w 0x1c0442780410d4e 0x2b1423a86a90ade 0x2c1998327065a 0x89a0fbc0830fae) (w 0x213c02086a705a2 0x11d4354856f0e02 0xccc193832d158a 0x31fc34880830fae))))) (q (q (q (q (w 0x6b2113c00b059a 0xb4c36382270b0a 0x6b6347800b05a2 0x24ec37f8c8b0071) (w 0xcb4562856f0e12 0x1f5c0058333064e 0x86412986b10106 0x6436681f7035a)) (q (w 0x6608f84650d1e 0x138426c817709dd 0xe9c59783cc8073 0x47e2a983d08107) (w 0x59c04e8b911505 0x183c25f41ad893e 0xeac5ae41f7845e 0x8bc68283c30ac2))) (q (q (w 0x89e1da80690fd2 0xaa65e183ad04e9 0x12dc29b88cb044d 0x1e442ca8593036e) (w 0x14cc21885f085a7 0x12cc11385bb0b6e 0x5f427084dd096a 0x127c16984430fae)) (q (w 0x89e117816302ce 0xb4e3c88c990a1d 0xcce0b387d702fa 0x169a1dec5970959) (w 0xa5e322887b052e 0x16942a985511105 0xf1e06085f88783 0xf2624d87f71521)))) (q (q (q (w 0x194c1f2c84f07c9 0xf92203c6c90d7e 0x37403743e58c9e 0xbdc18a851b0cea) (w 0x1a14283889a88eb 0x21ac1838949088e 0xbdc23a80e300b6 0x20406688210936)) (q (w 0x20ac3fe83930182 0x12b63e385eb1016 0x234449d87930361 0x126c36786d7109a) (w 0x1ca412641b185ee 0x17402d806e8967 0x1e6439489a480df 0x1f1c0ad815509df))) (q (q (w 0x103423744fd9062 0x13f627e87b08a1f 0x2aa018c0310789 0x2492289c0b506ea) (w 0x2c241244407880e 0x1a12259c7990966 0x252435e86cf1302 0x33423a805b00de)) (q (w 0x2fc223844b0182 0x202c3fe849b0726 0x29144dd8821102e 0x11d6415825714ce) (w 0x157622583871339 0x1c64116855513d5 0x2d5436c86d50ca6 0x301c40b45ad8a0a)))))))) (q (q (q (q (q (q (w 0xf545ca88210b5a 0x20cc12b828b1016 0x11d40a6880b0bd6 0x2d542a08a548be3) (w 0x234411280691042 0x183e32886d50c9a 0x197c0a682cb0ffa 0x17c423285ef0c9e)) (q (w 0x20c427e87b108ea 0x1fdc56346518fda 0x183c41082c90936 0x9f414387fd00d2) (w 0x53441585ef0ca2 0x17c42328475044a 0x205c3f688310f62 0x197c32688d109fa))) (q (q (w 0x84c25945f18c9e 0xa2c358822d02ea 0x12b43b2883309aa 0x8940a682570192) (w 0x43a256c8170e52 0xa244198765087a 0x2082087c27b0516 0x9240b681770c96)) (q (w 0x43c11682130ab6 0x95c64c891501b2 0x1ff4256802d02ae 0x5343cc88170be2) (w 0x20c427e87b108ea 0x564277410f8fda 0x1ec4418810f02be 0x10ec215800c821f)))) (q (q (q (w 0x10bc211800c8513 0x6fc37d44758062 0x1a2a0e3c1c7037f 0x141441944ad8c8a) (w 0x43c3fe87ed0002 0xb2c68182c68967 0x1f1c1458215038e 0x12cc40b87b102ba)) (q (w 0x15cc38586671056 0x1ff43f680011066 0x2ebc3d844b3821e 0x169c48c827b0f8e) (w 0x1c0442785550966 0x1fb400088330ae6 0x2f62259c10f0ffa 0x94c0ad899b0e52))) (q (q (w 0x1f1c3d882190f32 0x20cc0a684b30c26 0x43c3fe87ed0002 0x2ebc1378bc289ab) (w 0x56c50487290d62 0xab43d8825302aa 0x13543b28291058e 0x199c25986130f8e)) (q (w 0x20cc0a685730e16 0x43c3f687fd0002 0x4242e98110821f 0xce619c82e284df) (w 0xefa259c49f0ac9 0xbac64044d58856 0xfc40f68a6e89df 0x20220f6c08911c2))))) (q (q (q (q (w 0x2b521f8cba51632 0xd244b144fd889a 0x2dc22b2c3e906e2 0xe644b145d385ca) (w 0x155c19845f18736 0x252c38b86d30952 0x2fd427044a98b0e 0x184e03487bc8c1f)) (q (w 0x126c5a280d91229 0x14c03487bd0f92 0x1114290822b0e42 0x1db456d89b51936) (w 0x1eec3db87c50bca 0x19941154053857e 0x326c689422b8bca 0x1c8428a82b715b6))) (q (q (w 0x15b4029822b10de 0x1f142f285bf0eda 0x184a029c7c5084a 0x1f1402987c718e6) (w 0x81c5a5422b8f6e 0x192e2f887330c27 0xee422283f3091a 0x1edc21283d50862)) (q (w 0x1f142f580530f8e 0x1eda029c22b0f72 0x1f1402987bd00d2 0x289c0dd8b5480a7) (w 0x10543dd422b8a12 0x1af442788631296 0x14c2c3889f0d7e 0xb7c02e8316884b)))) (q (q (q (w 0x239420a804f0f76 0x1b04426886306ce 0xe4c2c387bf0d7a 0x14c21283fd081a) (w 0x10961c98546882b 0x2472327c0ef0259 0x16c4a446518226 0xab43e8466580ba)) (q (w 0x1ccc5bd80d9025e 0x108c4b185f106ea 0x1ed41a485650906 0x15bc38586230082) (w 0x24943dc43758f6e 0x15bc384888d06ea 0x34c2f1437587f2 0x1eec2828a0e81a7))) (q (q (w 0x81c5a587bd16da 0xfe41c285f10e66 0x14c2c3847d0902 0x1ed223ec3750f86) (w 0x11f42118427128a 0xfac45c447d8f6e 0x11f43e384810aca 0xafc5c343eb8f72)) (q (w 0x12041a483eb12c6 0xfae3dc847d0f8e 0xe7223ec9430f35 0x15962328483865e) (w 0x1f2424d806f0629 0x291453387bb0f7a 0x1af436088e50f36 0xfe41c287b708de)))))) (q (q (q (w 0x17c61ba87c307d6 0x19ac2d2850b05c5 0x1bc2fa85510936 0x239c187805b00ba) (w 0x1b0447286bf109e 0x11bc35e884d115e 0x19ae3de87c905c7 0xfac23283d70766)) (q (w 0xfe41ba87c300a6 0x5dc30b468d870a 0x11941a4879b0d1a 0xdd43e1857907d6) (w 0x2e5433545798be2 0xe7419784410766 0xe142bc879b04ae 0x11942cf834907f2))) (w 0xdd43e1805307d6 0x3758f6e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(2,6788973842805157511255),(5,163),(6,119860593524869),(8,1711436586065559629),(9,119860593524871),(11,119860593524883),(12,9798992004),(14,18790662149),(17,180324604641285),(24,990910679572848773),(28,9150657044280147460294),(31,881516675039932465394288345092),(32,8120885333),(39,846783026873813153361980653572),(41,136901278269492),(44,153933104422919),(52,139103724535895),(53,11879645328),(55,1860043277530226697),(56,1000371018179327176932072439861),(64,1139537711398051893),(65,114860570999345522087223366),(66,1589827299887996937),(67,6308945927),(74,1139536064345866327),(75,14315123807345938309124),(76,127008761045135),(78,8707894651364685815941),(91,67101803230257777208434838),(93,14228807835),(95,3800470685280272834640),(98,108205649932928860409086015),(103,68726255427601),(105,77078245408419437501218970),(107,1860056472005304382),(116,14094753694022032130095),(120,9224371956933029240979),(123,1148554809680666774),(124,127006345150599),(125,65894242622850079749456004),(126,1139532766214004893),(127,9187550532977523703905),(135,139649050722388),(137,3121273),(138,1004423675800428684),(141,1004423673720004748),(143,1540298698364862486),(145,563003285842878486),(146,11275567157),(157,140754200363177),(158,2576175538225075449395465706487852),(159,16913375373),(160,136901949825159),(161,12148088965),(162,7261365112529082334672294693421100),(164,9371990951566763475142),(165,14020912673430744506413),(168,564567156693371961605902041245),(169,1315106069726666756),(178,8707908163811694452869),(180,810742502202318980),(181,8412544059460740776068),(183,4612235524108890841148),(191,1035923583082487942),(192,1121521665768611924),(193,9261337508720391168169),(202,77380661308224942428749986),(203,1819630179841818677),(204,25569353825),(205,9445872495206566863053),(206,208915598762037),(207,136904768684201),(208,1540300897656692758),(209,1806001728584532012),(211,1612358492500017239),(213,1724939137335410775),(214,76170850062925118167228549),(216,1607841698598805510),(217,9408960997608910422173),(218,77380661434361466324426914),(219,102266259734690),(222,1711543788650594349),(223,66527768838189),(224,202318663221295),(227,8121065517),(231,69219342092158518741434525),(232,98967322140813),(236,1067474069577007261),(243,15238334719805962633222),(244,139103723774005),(246,5152286693895557650824854259171463),(248,1076419691079778384),(251,621515119063244966279559684252),(257,175925887344657),(262,103915728519336),(263,125358822826131),(264,1148557009912176828),(267,307041169708493863709275947036),(269,9334881263145949929634),(270,196819762864198),(275,344406966077662716781129331235177441984599),(276,4686036000207494955093),(277,13578406989543475290157),(290,1148557009912299708),(304,180326148710470),(305,1540287703718486023),(306,4612235510914549719069),(307,188022797295635),(308,202317387923473),(311,76170444013856571874582668),(314,124258908332187),(315,14966907031),(316,9224389966931546308795),(319,8302021240249244057760),(322,170158797678754987868801066245596287189036),(324,995412629462950021),(326,1720444883556851799),(331,67964488909675097606926661304665358365),(334,9335043388883439165585),(340,8338887690853832376467),(346,8302025743848468381841),(347,140200551743650),(348,9408654724793481052317),(354,1441220604396478512),(358,887298196832829572),(359,896305396087570564),(360,950348591616016516),(361,9150400306661632802936),(366,7748727289405614060789395989651518),(368,1044961022799651021),(369,309516143240282874725794447430),(374,116561924366468),(375,1612345298226176079),(383,1860047126156468231),(384,99143944944950097314693188),(386,15436726471),(387,463924094242054166),(389,8560320698775747829966),(390,108211478892374324280942662),(392,990912327162527901),(396,1837537923642941517),(397,119860593524904),(399,136904701190294),(401,1837526928123871308),(403,923326993851793540),(405,14093884498192760496190),(406,932334193106534532),(408,37783433354955438108090450),(409,614088083401055393045407744120),(410,77380661308224942428799138),(412,11953940565911451246596),(416,1824005679384510468),(418,1932099771653791756),(423,118761551667379),(431,563005485268566045),(432,13209345994085242626116),(434,11275468849),(435,227057674674255),(437,4612140935870520262664),(438,128452427041132916653998094),(442,121510062096436),(456,1657385142790660173),(466,3800466176182349070359),(471,1711436585126076507),(472,119860996235410),(474,16979255381),(476,69825901346903),(477,71335183677959147806695588),(478,1148542164492001458),(480,14020088505353087189077),(483,216057591676932),(484,1612464595372122159),(497,54500498012690629842802972243997556740),(498,15385147558008749203492),(499,1153061709319602272),(502,120411020501147),(503,139649251811423),(504,9408960992658691424352),(505,9445872500154973249752),(509,1445715960773869616),(511,99143871148965503710101574),(513,21475328017),(515,4612122918172804685860),(519,616563963479828844718918582438),(522,874060930009149361765644689460),(523,77077839584557265688633541),(527,1144041314314469545),(528,193520556818511),(530,202317522370657),(539,43985028694033),(545,137454121820307),(548,14942434715138039472204),(555,139104932864213),(561,14295474323),(568,1616862093603823717),(570,8302007727800624390277),(571,120960977666261),(572,116011228922022),(574,810706212882128948),(577,123160000864460),(590,178671847522308),(592,15436906723),(596,38388006945227194952753220),(598,269902968603732939256145231916),(600,1715930838569099349),(601,1121523316177797284),(603,8781690636507039613100),(610,4612149944719713550404),(618,986407079945846941),(619,3800466180031243804754),(629,1121523312151003272),(630,140202431127709),(631,69218862224589580804358277),(632,77078319276469324007325886),(635,762608847153317659686308298758),(636,136349106503689),(637,1819524075560099884),(638,4686035998008136097852),(639,1697925787183595597),(640,115465624213971494951764030),(647,1585335794821365837),(649,7637744768020833730696),(653,43985162911752),(654,314474552821487180410968842286),(655,138554371571884),(662,945824577910272770929064509484),(664,119697677108564914904727598),(668,140204511453359),(669,131407076245678),(670,139654017433774),(671,76472675419212386325897349),(673,3984960646214528458837),(674,812186593374775202268337193009),(677,63477776516427268253771071064493113388),(686,436896997912920086),(690,120410550665313),(702,563017580701925422),(704,140754200232105),(710,136349576364152),(711,1720444882952626235),(718,1144052860663316666),(726,4612149944718371233828),(728,1022615853111144877463259627542),(729,76473007717346079250292900),(734,65894242622850078675615876),(736,1720444884831682607),(737,77380403053828803833077845),(742,1139533859148005463),(744,38085074455495893823635532),(745,1031448024223228109),(749,9150598490336890331256),(762,213856219611140),(763,27917778992),(764,216055242866692),(765,8560320698775009263749),(766,9298019301845659697308),(767,1751958533056086060),(768,222652312633348),(769,224851335888900),(770,945855437886111891),(771,572025879065829446),(772,990895283725639825),(773,66526963794000),(774,176478864670768),(775,111229698818230316463652944),(776,990895282853224461),(777,69825901289489),(778,72241878051680064902578310),(780,3547409),(781,13209192871697911955479),(782,8276169015705756936495347660480599),(783,3449113),(784,24696938593),(785,3547417),(786,139100301500468),(787,9408979025202230313134),(789,2515281262251871051044695214489628),(790,762601289559132622183368638470),(791,3350821),(793,3252519),(794,197369115754501),(795,3984951637365066612804),(796,3350823),(797,1769972931565568044),(798,136349911810133),(799,1013422626637562001),(800,9445872498501275861020),(801,1819512527466643500),(802,1842030525603495980),(803,1751958535203831884),(804,1769972933713313868),(805,557138911847139861564047941684),(807,8191340761509778399374),(808,572025880273846364),(809,3547445),(810,88859848225871871640526853),(812,138001461198887),(813,8302034751047588880529),(818,26642366473),(819,3547457),(820,3252549),(822,3318085),(823,3318087),(825,3318109),(828,3023177),(829,3481929),(830,1117016417612955768),(832,1824016129241759820),(833,4649079464411789738028),(834,1783483732595425356),(835,124826092304153396034289690),(836,15571148963),(837,1837528577726980174),(839,92368775725188),(840,1026900988382969956),(841,15385147560759206117436),(842,9445881522747927412910),(843,563005484933226578),(844,8560320698774942154884),(845,262472608284899501991146864644),(847,3449175),(849,3514711),(851,954843394345042004),(852,1134987379439861884),(855,950348591951659140),(857,76170886956403917052772485),(859,269902968640626434002379194396),(860,80273342496854),(866,226505905651792),(869,9335083949870273822884),(870,810728206269186100),(872,1711436585125773371),(873,3449189),(877,1022594089162317438359349944390),(879,107605171299158485925003268),(880,3481959),(883,1044962122310926470),(884,123159329751237),(889,3481969),(890,27447959558),(893,8120664112),(894,8412544059460740776073),(898,123706333732880),(902,1117012568181407864),(903,1044962122311188649),(911,53332622753860),(912,1153061709319733421),(916,139648111247486),(932,1148555906038276252),(947,123155436830816),(949,14021128846212858519629),(951,9408979025201559150754),(952,9408668237791386419350),(957,123324010841229073163264048),(963,127005942497415),(964,76473081337668845903954082),(966,32039854985043496782577668),(969,180326685523973),(974,8120680508),(985,202318528946193),(992,2535563673064669874986708757757996),(996,1035926876180766772),(998,1035926878865449012),(999,1144039658134085701),(1000,8120680465),(1001,2535563673064669888497507639869484),(1002,140754200232117),(1003,1116972980930379896),(1004,98966516506685),(1005,1387177408666705956),(1011,193522435891277),(1019,1612345298024652847),(1026,202316515500080),(1037,8560329705973794259095),(1042,17114833121),(1044,123625283092460846325055492),(1046,66497709295870381309296797),(1050,1540287703718486098),(1051,12618036870511105556559),(1052,104465954152598),(1053,9445881505701805949078),(1054,1720444885033271358),(1055,23019135068),(1056,14094969866804146307119),(1057,188022327394323),(1059,3416421),(1060,4058770140507771895876),(1061,423386198426435592),(1062,3383639),(1063,3416445),(1064,3121505),(1066,1071984270166614182),(1070,138003475005653),(1071,11806488222606744264727),(1073,3383679),(1074,3137917),(1075,1720444885033271343),(1076,4686036004056188289104),(1078,1148557009912430812),(1080,1612349146651205702),(1081,3137913),(1082,572025880273862718),(1083,3121473),(1084,139652204838965),(1085,4612176960270029504558),(1086,1013431426018943123),(1087,4686022490508124471376),(1090,140200081932438),(1091,140200082030742),(1092,3416405),(1094,3514721),(1095,176478126587984),(1096,1445688469291941924),(1104,572024231006363742),(1106,4686036001307274756144),(1107,3023207),(1108,196270073970736),(1109,32039854985043497118449708),(1110,103366442524819),(1111,188023401275411),(1112,208915598770235),(1115,12617973941),(1117,4160929809),(1118,1071984270166769833),(1119,139100570427549),(1121,120960574849203),(1122,224857241894961),(1124,3449209),(1125,1031444175731146949),(1127,8120680496),(1128,3383655),(1129,1540300898462031959),(1130,1720444883154198590),(1131,116010826121366),(1133,53198639728292136364343429),(1134,38388007008281438160666684),(1136,76775054583194764662980750),(1138,3449161),(1139,436899746759098376),(1140,436900846270726152),(1141,1153061709319880926),(1143,76170886956420412948971652),(1144,9298203974172413624516),(1145,1139514621721690274),(1148,1878069772278267964),(1149,4612235510914550038588),(1150,4612235510914415722556),(1151,76170886956420413016080517),(1152,23624130657),(1153,1463728159052120140),(1154,114861087508179586625536036),(1155,12349513892),(1158,101167217918013),(1159,1139514621251829917),(1160,137454121795771),(1161,3121495),(1164,1711436586065690677),(1165,3579091739247999860806),(1166,1711437685778645084),(1167,23623114846),(1168,4612172460519632535612),(1169,1711437685778645052),(1170,23623114844),(1171,68725986926652),(1172,9408961004756541432034),(1174,1148555905367113890),(1175,563017030878871612),(1176,563017030878797872),(1178,208915598884909),(1179,1711436586065240109),(1181,3514697),(1182,990895282853224595),(1185,92915846799445),(1186,12080873557),(1188,218254266122244),(1189,1711436586065633372),(1190,1603350193733673028),(1192,1117015867655889106),(1193,1026919676791791668),(1194,1022608294704956338390071697430),(1196,120960776314949),(1197,436899746759098436),(1200,175930249445405),(1201,981897982156111924),(1202,53332488536072),(1203,1031425481885720733),(1204,16711590052),(1205,1612358492500041815),(1206,12080971861),(1207,180326417088580),(1208,1783483730447679532),(1209,114861087508179586625601596),(1210,851279847053607069),(1211,495455339148984400),(1213,9224371956933029675165),(1215,1044962122310688903),(1216,13135667103081949831245),(1217,7674638254518985392264),(1218,92370050818182),(1219,11275567189),(1220,101167217918125),(1222,136901815607460),(1223,1148549312122773638),(1224,9224227824150620029085),(1225,11275468809),(1226,136901949825174),(1228,12544222866021097775172),(1229,6789217068525882196125),(1231,1121523315976249495),(1232,104465953898547),(1233,1612349146651058246),(1234,1121490876557967510),(1236,140204511707358),(1237,14093884498192559104071),(1238,16711647413),(1239,1031445275444158597),(1241,15237506057473788264470),(1242,1153061709319880894),(1243,13826056326),(1245,1153058408905744568),(1246,180324604715016),(1247,7342632901535245418628),(1248,1720444884832018526),(1249,1044962122512515238),(1250,1121523316177813670),(1251,8117414164280642871441),(1252,631419243840446821342454792354),(1253,68727597416477),(1254,4612235513112969052196),(1255,109413756452999),(1256,1153061709118447806),(1257,138548599619708),(1258,103366442524709),(1259,139654017376430),(1260,8523427187534893187208),(1262,1612345297018077222),(1263,1071984270167023791),(1264,115465033918169381509677135),(1266,4686036001307274739750),(1267,4058770141607484588068),(1269,1711436586065633340),(1270,1071983720075149383),(1272,118761551593565),(1273,1121523316177961144),(1274,1071953480082833553),(1276,1040435979876712623),(1277,563017031751532604),(1278,572025880273715260),(1279,6494042131851214160008),(1280,544992186069606422),(1284,104465954054279),(1288,4686036004055449993264),(1289,1612349146651090982),(1291,1135011021691650204),(1292,1031425481885761669),(1293,131403989008559),(1294,77380661434328480975593634),(1295,101167217893526),(1296,572013783363493896),(1297,1612349146651205670),(1298,202317387915335),(1300,101167016493119),(1301,999900284091367574),(1302,15385147566807594008612),(1305,1139531664621265005),(1306,97318457376933),(1307,1711437685778513980),(1308,62870636653088117823225992),(1309,563005485268828220),(1310,1612349146651181143),(1311,4686036000206689370148),(1312,1720444885033402430),(1315,125355601207437),(1316,1139547610023633080),(1320,1837526928593731665),(1322,1612349146651205719),(1324,1031429330176352418),(1325,130307430523052),(1327,1026940575633997924),(1328,1148557008368713906),(1332,311998672742920927859985522766),(1334,53199119357155448965939336),(1335,7305658333200229924999),(1336,24696938576),(1337,210015244632123),(1339,208924121587772),(1340,1711437685778587708),(1342,208915598762076),(1343,1711436584052031547),(1344,1720444884831576111),(1345,12617949348),(1347,195720251220004),(1348,38085074460002242498510924),(1349,208915598639163),(1350,572025879065829463),(1354,3088665),(1355,1603340847884836932),(1356,1603336998922854436),(1357,307041169708493860410606272516),(1358,1540287703248683030),(1359,210015244607582),(1360,210015244501051),(1361,1720444885033345118),(1362,563016480787832917),(1363,14094897809210108289103),(1364,175930384293947),(1365,1477234009393643528),(1366,108312969494662),(1367,12349513878),(1368,125354795368533),(1371,77078319285482020820205758),(1372,66525822746632),(1375,96718751519575754970046468),(1377,208924121587765),(1378,119860593524822),(1379,4649056922773817245740),(1383,70126220694607953547804804),(1387,1026940575633998021),(1389,1148557009912316094),(1390,9408965499558397796542),(1392,1585335794821480533),(1393,4095641104608263618604),(1394,563016480653590596),(1396,1860056473280561214),(1398,1144052860663341242),(1399,1720444885033402462),(1400,1148557009911980194),(1401,127005942497455),(1402,10469687381),(1403,6493974569610130817159),(1405,125356742189156),(1406,1842000837849948164),(1409,1603350193599430733),(1410,9445872500152422801565),(1411,7674638256168252850309),(1413,175930249560109),(1414,14610384314611744284750),(1415,563016480049487932),(1416,119860996235415),(1417,8120967262),(1420,1148554809278398648),(1422,66527836340304),(1423,126455112196167),(1424,14021128846212858413109),(1425,3579091739247999860758),(1426,619027450555899340452879679642),(1427,196819494387791),(1430,37782916823603376103587876),(1431,1711436585126060123),(1432,1860043277261791270),(1433,1860038328989663254),(1434,1121526065091354820),(1435,11275526276),(1436,1121523316177813639),(1437,1148557009912447198),(1439,1153058409308528824),(1440,1720444882952806479),(1445,572013783363747857),(1446,1035925232349929606),(1448,22012280849),(1450,1603340847884836900),(1451,262474421489161483201370275844),(1452,9335183032362221281449),(1455,8302034753247350751377),(1456,1067452079008948356),(1457,9408879933364501004454),(1459,202317522141229),(1461,1612420065151172678),(1462,1153058409308528856),(1463,60479649595440),(1466,71637304344289428509073540),(1467,180877045629008),(1469,18790662161),(1470,999887088273317903),(1472,120960776315027),(1474,1040457421158686884),(1477,8302034753247350751389),(1479,24696963089),(1480,138554371571901),(1482,1121523315305283753),(1483,2695489),(1484,1711436585126035509),(1485,140204713124062),(1488,140199679279254),(1492,1148557009039925468),(1493,1148557009039925461),(1494,1040432680939102358),(1498,175930249560117),(1500,139654017433777),(1502,71335183677961894102401192),(1503,127008962560169),(1504,14021002745424701399110),(1505,959366236768223379),(1508,77380587633858430155210914),(1509,8560068465856640852101),(1510,8449626711987856973988),(1511,15385147558008279416877),(1512,16040902799),(1513,101166815166614),(1514,563017030140936221),(1515,1040435979876712617),(1516,101166815191190),(1517,116010826244260),(1518,8449563661043385147557),(1520,9335097462319832539309),(1521,111234163051921928396480529),(1522,1477240606530576454),(1524,837766848812695697),(1525,1148554809748234424),(1526,1720444884026613847),(1527,14093884498193632993367),(1528,16040648838),(1531,1044962122310951046),(1533,8302034716959037333646),(1534,314468810017979606455237853228),(1537,124809335447748),(1538,193520556818509),(1539,136904567357609),(1540,59152836575139768046038293449271525420),(1541,1571814550109012044),(1544,136904701575337),(1545,8781695141205238923414),(1546,130857387729065),(1547,3910970977696532979718),(1550,32039854985043494433767428),(1552,8560118009301034123397),(1554,116558702215221),(1555,8781695141208057848015),(1556,262472305979671137239970709532),(1557,1697926886695206991),(1558,1148557009844371552),(1559,103915929854108),(1561,14610298741271156154444),(1562,990879889488969789),(1565,15054128499942419603550),(1566,13826056329),(1567,1720444885033345086),(1569,1612349146651090995),(1570,1477237308465479748),(1571,224855966539780),(1573,77379554490085665703985309),(1574,1720444884832018479),(1575,1711436585125765173),(1577,1603336999258267693),(1578,309517049676330112222100930606),(1579,180326282944580),(1580,68727597342768),(1581,1787976885586771972),(1582,136351858450600),(1584,544992185599803414),(1587,124807321944214),(1589,1603350193599184932),(1590,1071984270166999246),(1593,69825901371479),(1594,846821113092151425007304196118),(1595,14020088505352482889765),(1596,1153061707440439475),(1597,8120967260),(1602,1387176309222187044),(1603,13826056335),(1604,38085074460002242699837516),(1607,8449419526606472929332),(1609,92369446740029),(1611,125906699329705),(1612,12819202210),(1613,1153061709319626942),(1614,13209192871698113282054),(1615,631419546256495266526410383522),(1616,1044962122512343215),(1623,9445872513899338244253),(1624,1148540514352070824),(1627,1819630178432172085),(1629,1148545463832322223),(1631,436900846270644272),(1633,138001461330070),(1634,16040648855),(1635,67101729398244386383511697),(1637,77077581330112742876848290),(1639,1148554809681158351),(1640,77379554490089513927573649),(1641,633900261816956547207403905144),(1643,77077581330115491655917730),(1648,810730955048255540),(1653,1139529467276009619),(1655,210015244730415),(1657,127005942448278),(1658,8117414157133615865989),(1659,68007870329103000978653317),(1660,4564086902801737155056666663780485),(1661,8191286718314249896081),(1662,8301967182756507205777),(1664,9335083949870810767524),(1665,4649056922773817270316),(1667,860289795288826018),(1671,8276169015705756936495347660415054),(1674,1819630179841818684),(1675,69827109331031),(1677,70126220793690994378989704),(1680,7305671852795540676743),(1681,9408681745291330994326),(1682,68010121088617062100770900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715734 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffa1f5c3290ac9 0x153410089710cd2 0x24ec3798a8b15c6 0x1c043848707109e) (w 0xf741c287bf0ae2 0x1106282850b0a1a 0x11043e183d5077d 0xeac1ba83eb0f72)) (q (w 0x1f243db43eb8f6a 0xfae26183eb0883 0x804286cc170995 0xa3c2a8811f006e) (w 0x2a2c2d283150a9e 0x234449d86f30b56 0x1c24383884f109a 0x1efc2b787010dfe))) (q (q (w 0xe1426184410f6e 0xf5423b43eb87d6 0x1f0c1ce837586ea 0x1ed4194832f07d6) (w 0xdd4194848287d7 0xc8c1028afc86eb 0x2c0c593854f004a 0x23443798b55152e)) (q (w 0x1c0437f8707108e 0x15c4012c49b0a0a 0xf741c287bf0f76 0x7c02d849c88ef) (w 0x3114130831507fe 0x24ec3db87c9115e 0x15c437f8709109a 0x130c1c284770946)))) (q (q (q (w 0x1ed41f583750f86 0x2344431850086eb 0x18943e143eb8a46 0xdd61ba87c500a6) (w 0x191216bc2d71331 0x161c4a544778562 0x7ac2c78c548907 0x14062c385cb15de)) (q (w 0x2c22b2c42b12f5 0x148458e45798112 0x7e4475458f8bc6 0x172e2c885df1792) (w 0x9922f8c6650d09 0x213c4b942658b0e 0x7e429e4617908e 0xbc1a982ec8cd7))) (q (q (w 0x13ec1a18680805f 0x17242d385a908a6 0x218c38e8bed15de 0xbb62c3864d0ca6) (w 0xc321e3c0cd078d 0x72c683430d86ba 0x3243aa435d84d6 0xa12346c7b70c9b)) (q (w 0x213c48e89230106 0xa1637f884d0e02 0xf4c1e685570c35 0x2b7230dc8d1109a) (w 0x18121bbc9b706ee 0x181610c82330486 0x277c358c1f904a1 0x2fc426e46bb82f6))))) (q (q (q (q (w 0x8ca363c00f093e 0x9ae10c826b047e 0x9e441c822f0d31 0xeb42b08009093e) (w 0x1b1c26d40b98172 0x2e624f80b904d6 0x181424f800f0dcd 0x2e42b5827504e2)) (q (w 0x1d4a05cc219093e 0x75c11b426b8522 0x1aea13ac1630976 0x2e413a81b701be) (w 0x5610c849f002a 0x14418186bb0a79 0x8640be84dd09b6 0xed435c40b9893e))) (q (q (w 0x2e600a80b90d4e 0x9e62b9887317dd 0x277a302c0410fbd 0x8dc479817b0c2a) (w 0x127c05c800702ce 0xa6c0db40b98432 0xba413a82370a3e 0xb3c0b384bd0976)) (q (w 0x13644ef814702fa 0x5410c849f09b6 0x2ec4798b24828f 0x29842c88535056e) (w 0x86424f8be10172 0x2f7425d40b9828e 0xec4194851f11e2 0x86424f892d0ad6)))) (q (q (q (w 0x9d230ac0b9002a 0x137234cc219093e 0x51c24f817d13ae 0xb3c19681488d4f) (w 0x185400a849f0d4e 0xba428f46158d32 0x18540b384bd0976 0x2e634c80b9093e)) (q (w 0x5ec29b881b0d75 0x51c10c849f0172 0x17ec16640b98016 0x59c00c4615897a) (w 0xada30ac6150d33 0x1aec12889d704ea 0x18540be84dd00a2 0x1a2400a8219093e))) (q (q (w 0x1b2a00ac1470172 0x2e60b3800d05d2 0x1e7a0a3cb91097d 0x2bd213ac01509ca) (w 0xadc2ce88bf076a 0x9cc00582191312 0x26dc1978b110ad6 0x127c12489cf049a)) (q (w 0x185600a84d30432 0x1a2631e804115e9 0xbc01581370159 0x178425f806b0be6) (w 0x25d42ce8b9103fa 0x8dc13886890546 0x9dc00582cf02ce 0xdbc1bd832f064a)))))) (q (q (q (q (q (w 0x51a017c051136e 0xba056c22f0546 0xcbc588856b01be 0x127c1208051136e) (w 0x133c27284e30432 0x9d430a801509a6 0x3bc22c8bfa805f 0x8dc14f8c98828f)) (q (w 0x9d400584e30d12 0x54269802f04a2 0xbc1288a590432 0x5400584d30432) (w 0x90606f82ce805f 0x58c64c825100a2 0xf6a13ac21902ce 0x3cc1e2812d026e))) (q (q (w 0xbac0d680ad0b66 0x7f403580df059e 0x26dc192832f06f6 0x944117827700a2) (w 0x127c0d782bb0492 0x133c27284e30432 0x5400584d3005e 0xc940d6824080d7)) (q (w 0x8641288051136e 0x1ac47984d3005e 0x1d32017c0150016 0xab43d687af1396) (w 0x1ac4ba88f3005e 0x5400584e509c6 0x86413a8236805f 0xbc00a800b09a6)))) (q (q (q (w 0x58c1508236805f 0x12dc0bd86b080d7 0xbc0058219036e 0x1eb41b286fa815b) (w 0x120424280f3816a 0x122c07942758be6 0x17cc13a8b81090e 0xafc29984610bc2)) (q (w 0x75403384bf1196 0x167413d81d70396 0x2b40b1806b046e 0x8645e182a907ea) (w 0x2400a84e509c6 0x19e24f8443001e 0x9c40db8a1b096d 0x19e06f806681e7))) (q (q (w 0x14f20e5c5991391 0x105a0eac59d065e 0x5f427081d50b2e 0x75c0fb809d059a) (w 0x6a40b18237053e 0x2c10c849f034a 0xb320fbc067005e 0xca41e181ad01c2)) (q (w 0x2c056859d15da 0x127c10c856b00ce 0x59c070832c84eb 0x9cc29e823704a2) (w 0x72c13a81af04e2 0x19c017800b09c2 0x9ce24f82190ad6 0x12dc1388699046d))))) (q (q (q (q (w 0x7dc13984d102fa 0x15ac033802f002a 0xf0a139c49f0432 0x14dc4658ac50872) (w 0x1ac00084b7036e 0x2c13985930b2a 0x127c10c856b005e 0x340429b870c84e7)) (q (w 0x1ac11384b7036e 0x86424f85930b2a 0x138c3fc802f0016 0x6b4169406b802a) (w 0x134429a859d0652 0xbc00584b7036e 0x8da113c01509c6 0x7dc11382710666))) (q (q (w 0x54271827300d6 0x127c10c856b00ce 0x2624079823280d7 0x86424f856b00d6) (w 0x312a035c02f0016 0xf141ed811b026a 0x2e4409f843b0696 0x3ea079c2ab0bda)) (q (w 0x12fc07980b91a02 0xeac465800b045e 0x8dc0b386ae8173 0x14d450d85370172) (w 0x127c25b80ad036e 0x5400584e30432 0x2b60358067005e 0x138c05cc4e50f59)))) (q (q (q (w 0x81456340f3802a 0x1d344b089cb0402 0x140c3d7892314ee 0x8dc25f827b0532) (w 0x199c172825d093e 0x15dc380884f0e16 0x13940b387a10002 0x19c10c80f905a2)) (q (w 0x1ae00a800b00d6 0x1aa07dc1631799 0x2c05680f31932 0x1ae24f82e501f6) (w 0x3ce00983bd0cd5 0x3ee3d888750f5d 0x1eb407d80010f41 0x86415680f30a66))) (q (q (w 0x1384290806b09ca 0x138c017849f02fa 0xbe10c80f9002a 0x3ce29983bd0025) (w 0x8dc28b829b0159 0x640b3809d035a 0x86424f806b005e 0x1043d0402f80ce)) (q (w 0x1e7c00a84e500cf 0x2e400a84e5005e 0x1fe200ac01509c6 0x1e82017c7e9076a) (w 0x2ba035c79f076a 0x31e204ec0910732 0xd642438ba1057e 0x5f44e283db085e))))))) (q (q (q (q (q (q (w 0x5424f84bf03a2 0x176412840ad977e 0x232c05640b98ad6 0xf6400c80e10026) (w 0x2b600c817d138a 0xadc10f825b0491 0x14d40568519036e 0x127c5df89c509c2)) (q (w 0x64009817d002a 0x232c25c40ad8016 0x56469181b681f3 0x3ee2728b851976) (w 0x232c07d825b1109 0x5f4028801507b2 0x158c11d89d08237 0x24a41d88b3f0172))) (q (q (w 0x46c1ea85e909c6 0x144005817d093e 0x2cd208dc019015a 0xc7c46584b316c2) (w 0x5408d83db07ae 0x2b600c80ad00a2 0x46e3e180410f6d 0x25b43cf41ad8f6a)) (q (w 0x1f7406887b683a3 0x89e00a81d083ef 0xadc12d85191669 0x232c1a78251137e) (w 0x5f40058015044e 0x6402880ad0026 0x8ee46580fa845f 0x87c25d8159193d)))) (q (q (q (w 0x127c07d80b906a2 0x8ec1d88c1509ca 0x5f40058051045e 0x2d8a05cc0190026) (w 0x12ca07dc17d0606 0x127c46580f916ea 0xd4c59a422f89c6 0x17a43ea423b86ae)) (q (w 0x94462e824e84e3 0x108c217831a84e7 0x78419e88aa84eb 0x2a2c16582c70b56) (w 0x2b943e24299837a 0x166464f429b8f76 0x6043ee42a38abe 0xbc4184860e8553))) (q (q (w 0x12ac2ab849907a2 0x21343808847095e 0xb3638386f30dfe 0x301423587d308d9) (w 0xb462f385ca859f 0x16142a88b6b0bc5 0xcb624c89ec85a7 0xcce27a83670d01)) (q (w 0x98448e833d17c9 0x1c2449d8701109e 0xe9c199434b8ade 0x190c5fe8aef079a) (w 0x1c32199c863109a 0x33f21abc423085e 0xeac2b243bd826e 0x6d62f281b487eb))))) (q (q (q (q (w 0x331a0e5c55f0395 0x127c20744178266 0x108e179855c881f 0x1402240ca7d0a61) (w 0x29f414c4485953e 0x4fc0ec826e8533 0x80e147820283b3 0x2e2243c00b056d)) (q (w 0x2efc5fb800f000e 0x12be1948325093e 0x3ac25bc00d0031 0x69450b44b981de) (w 0x248c677887a89a3 0x213c2c3845308a2 0x134e37f88630e02 0x13862c483df0b51))) (q (q (w 0x6ce21983d50365 0x1f8a086c0770219 0x26aa27ac3b50002 0xcfc008436386c6) (w 0x140660184bc8023 0x1e7a298c15f05d6 0x133229bc7af0002 0xc4a0f2c1e503d6)) (q (w 0x26a219cc3150672 0x132e29084cb0cb2 0x15763d788271285 0x250c3f545658fd6) (w 0x209c0cf83d50b27 0x18722cac7fb0f5e 0x1c9c3c983b9188e 0x2344370893b0dda)))) (q (q (q (w 0x20cc4b585230dc6 0x15743f583d507e2 0xbdc40a8465104e 0x165427384e9103e) (w 0x1fea2cac7fb0f5e 0x11dc2e445658aca 0x1c9c08f8d0f14e6 0x295437186e10d46)) (q (w 0x67c0dc84e9102a 0x1bb41dc8453134a 0x1e5441382f71366 0xfc441985230ff6) (w 0x15941ea8b95103e 0xfc62ca87af08ca 0x1ebc2b283d50b01 0x10cc0398cf888ef))) (q (q (w 0x18c3e280c90ec6 0x1d1435481370286 0x1bb45c780e101be 0x207c29182f71366) (w 0x3643d783d5172a 0x11dc2f4883307e2 0x1ebc41385930ff6 0x50e3d782570ff6)) (q (w 0x2aba1f8c0cb0ec5 0x26dc0a4447784aa 0x3bc21383f68b27 0xdde1bb89c887ef) (w 0x7e44db805111c1 0x2664eb83790132 0x34e2cb80ef01a5 0x2f5a1bccc73103d)))))) (q (q (q (q (q (w 0x5345964595857e 0x1414119823504f6 0x16ce3408d148b33 0x143e1918a510a1d) (w 0x176661d844b088e 0x25822f0c44d10cd 0x13ec2e0460f840e 0x218c4278935052e)) (q (w 0xc8c68a865d0cbe 0x106414885870d02 0xc241e64297880a 0xe3c4548b028613) (w 0x104c19845c18a0a 0x1dac55c43318a22 0xbcc555461585b2 0x196617383c48c3b))) (q (q (w 0x1ef43e486070f75 0x14c0cf8c1109d2 0x1e6a344c3d50f36 0x1a243e385e90b02) (w 0x11f43da458187aa 0x11f63db87bf0b02 0xb8a1e0c4b10781 0x254c3da839313e2)) (q (w 0x304460387bd0f92 0x1edc02982d50f36 0x1312258c47d0f72 0x30443dd87bd0f92) (w 0x12c43db8053180e 0x1e6c23e87b90726 0xd7e148835e8963 0x131635f855311f1)))) (q (q (q (w 0x1e6c3e3899f01ed 0x105448f40f78b7e 0x105623e87b9089a 0x1edc07b85818f8e) (w 0x1f1c12b859481ef 0x159c3cd87b7082a 0xbd44ad40f781ee 0x1b0c4924415870e)) (q (w 0x6c436f45958cf6 0x1654189879300b6 0x6c623e87b90936 0xe361c685110c6d) (w 0x144622383a71235 0xe34191862f0361 0x144424d87bf082a 0x6c623e87b900a6))) (q (q (w 0xe1c235808511cd 0x25921c6c49b0896 0x1a1441f88af0cca 0x14440d882d9071a) (w 0x6c623e87b90f7e 0x21c1c6c4670a35 0x105662386030cca 0x22bc35086e11939)) (q (w 0x18e434284150006 0xff43df840d0646 0x14c23e87b90362 0x17416f836a8007) (w 0xe029849b0006 0xc2258387017d 0x11f43dc87b70f92 0x3dc3de87bb0936))))) (q (q (q (q (w 0x6c6318861a8007 0x1d3c23185310d99 0x13a450483f90822 0xecc029879b05c6) (w 0xafc23e87b90726 0xf5c2c0879b04ae 0x1ef423e84b10f92 0xe3db800301ee)) (q (w 0xff424281c71245 0x20f42358c050a96 0x223455485e1154e 0x1c24333884f10c6) (w 0x15cc38587010dfe 0x1f143df844d0b0e 0x1f1c00187c300d2 0x3de3ec82c680a7))) (q (q (w 0x3484178834b0509 0x118c67a86cd01c2 0x1f640e08733026a 0x14143d983f904f6) (w 0x1ed43df848313d6 0x1bfc1b387b90082 0x213c49a87070de6 0xc3e1856f0e02)) (q (w 0x29cc45542858b0e 0x14840ee834b17da 0x1eec60a841f191e 0x1efc0bb8935050a) (w 0x218c380884f0b0e 0x1f142b786ff06ce 0x1f0c3e3805300d2 0x14e3db879b0006)))) (q (q (q (w 0x1784384888d059d 0x15cc37f88631542 0x22140294285889a 0xac0b242cf82ee) (w 0x276410581cd00ca 0x14466b8159031a 0x1960bb8bbf09ca 0x5962b78a9516f5)) (q (w 0x1cca0c6c0030f86 0xc3e1806302ca 0x1cca0b2c2cf01b2 0x5dc0c5820b031a) (w 0x33820c6c2cf01b2 0xb3c0c6804502ca 0xb3428287c482cb 0xc3e187b70c4a))) (q (q (w 0x1f0c06c856f031b 0x5dc0b2814d0006 0x14c16780650f76 0x9dc2f140658eda) (w 0x87c0db89c90a6a 0xadc5eb85630ace 0x5dc029876d00ca 0x37c5d04065859e)) (q (w 0x97c0e28ac682cb 0x100c05082c903d6 0xe5402f8207171e 0x1bcc38586190cce) (w 0x63a0e2c56f0e0e 0x332c3998be902b2 0x25fc0798b8f043e 0x13942578bf70a42)))))))) (q (q (q (q (q (q (q (w 0x6b43b6849f182a 0x5dc2ba87070de6 0x3ce00187c300a6 0x151c0c783851471) (w 0x1c3c290897f009a 0x5dc2b3885517ee 0x1445d041ad8416 0x1ccc0d68bf70e1e)) (q (w 0x14143df85bf038a 0x1c1c37980f30f76 0x1f0c31287c50aea 0x73602981770006) (w 0x63c03081650d99 0x73424c84ab029a 0x211c5e5820b035a 0x15d438386f30e02))) (q (q (w 0x5dc31287c50a0a 0x3cc3dd81c50e66 0xc3e180530b7e 0xe2454441658f7e) (w 0x2cbc55b858f08ca 0xa6c16f803f088a 0x1f0c2df87bf1606 0x1f143dd85050006)) (q (w 0x155c24c8c74835b 0x332c12880d9035a 0x1db40b282a3056e 0x213c42387b70c4a) (w 0x15d437f884d0e02 0xc3e1805302ee 0x1194614416581e6 0x72c2908ab709fe)))) (q (q (q (w 0x111462b82f10072 0xf3c1e883df0522 0x155c252894b13d6 0x2134380884f0aa2) (w 0xadc384893b0dfe 0x7f404989b6839b 0x72c49684cf00a2 0x6b424c81cc8127)) (q (w 0x94406c818d0126 0x18943e287b70082 0x2134380884f108e 0x1ccc0bb85750dfe) (w 0x16fc07987bb038a 0x61c3df80030f86 0x1db415b806502ca 0x14d40fe409380a6))) (q (q (w 0x87c1bb81b70116 0xadc04985630ace 0x71439981770eda 0xc3e180530b7e) (w 0x1940b281870f7e 0x3dc03d89828117 0x195c1ee82b312c6 0xe3c10081a31156)) (q (w 0x151c2a483850712 0x16fc3df85210a66 0x11742f9407b8372 0x22c03d85e30bba) (w 0x22c40b281870312 0x7143998701109e 0x1eec28287bf0b7e 0x199c38386f301e6))))) (q (q (q (q (w 0x18943e285750e16 0x14c03280030f86 0xdbc1bd80ae8127 0x1443ec89b700ee) (w 0x1614661818313d6 0x624045807b0126 0x213c4588165030e 0x16fc0e287330e02)) (q (w 0x3cc3dd85050f7e 0x1c2c33387070de6 0x1f0c31287c50aea 0x14c03281770006) (w 0x2442029c053057e 0x1e6a032c1b7125a 0xc08d405380a6 0x124c1ba864a80f7))) (q (q (w 0x1ed43db8433026a 0x134c15780d68117 0x1f642b783b90dfe 0x18943e287b70116) (w 0x2282045c0030f86 0x161c3de808b088a 0x1f0c31285ed0f8a 0x1f0a045c5bf0006)) (q (w 0x24e3e6800304f2 0x1edc049808b0f71 0xc3e186250f8a 0x11ba045c05300f6) (w 0x24e20882910532 0x35e0018b130f85 0x3ce18a86651865 0x1f144928393081a)))) (q (q (q (w 0x1edc00082f7115e 0x213449d888d01ae 0x1ee42bb86ff0e12 0x1ef400187c30f7e) (w 0x35e03d87b500a6 0x17402d849d07fd 0x24ec3df8315004a 0x22bc644830d0e12)) (q (w 0x35c232808b0f7e 0xf7c37f88d1109a 0xbdc13086250f8a 0x1c2449d807b0f6e) (w 0x1ef400187c30aee 0x10c4168402580a6 0x1544593857c81ef 0xb2c2d485ab0402))) (q (q (w 0x22ac32283188237 0xe3c57141658402 0x2c9c0b2854f0a92 0x5962a885890b42) (w 0x7920c1c7bf158d 0x1bfc46881830882 0x3dc3e281bd1516 0x22c3e380d7088a)) (q (w 0x199c3b6807b0f6a 0x15dc380884f0e16 0xc3e180530f7a 0x19a42404183804a) (w 0x60c46782010a8a 0x46c0b285a50a16 0x1bfc46884650f7e 0x1c1c37987091276)))))) (q (q (q (q (q (w 0x3dc3e281bd1516 0x213c38586670eda 0x1f0c3de85770e02 0x111422080250006) (w 0x1ed404587c701ae 0x1332012c05300f6 0x79446781df03c6 0x1ee2bb86ff11a2)) (q (w 0x36415f84cb1479 0xbdc41a8a010aae 0xc3e180530f7a 0x3de26584c680a7) (w 0x9404580530f8d 0x1bfc468884d0f6e 0xe00187c30ae6 0x961e9801d16ad))) (q (q (w 0x22c3e3845d0005 0xcf42d2400381ae 0x16ea029c40d08d2 0x102463d408b96b2) (w 0x46e0ff8b0681af 0x1faa0b2c5970bbd 0x1043f041838816 0x9ec30841898002)) (q (w 0x199c30c84030142 0x81c2b7805f0e16 0xeac13680bc8143 0x22452f81b70d22) (w 0x1e040938091011e 0x6360708690817b 0x15cc40941a388c6 0x13b42308a5e835b)))) (q (q (q (w 0x1cc0d180bc837b 0x1e4080813300ee 0x116422d8a5e817b 0x1e0464c80bc8203) (w 0x2a41c140bd80ee 0x40c0d181288153 0x72e03981a2838b 0x2ca054c0490151)) (q (w 0x7bc054805506de 0x72c09781f303f2 0x42c34880ef0026 0x1e409981c5127a) (w 0x15604780bd00e6 0x4cc0f781a303d9 0x10ac18840a980e6 0x29c02389f481df))) (q (q (w 0x11c05480b2808f 0xdf408081bd011e 0x2f40778a5f06e2 0x11e02a80790266) (w 0x1cc02384630d21 0x1563c08c98808f 0x3b402a81a3024d 0x1dc3c08047036e)) (q (w 0x3bc52f809100e6 0x11e03c8133017a 0x2c8c06c89950359 0x2b8400186c11192) (w 0x1dc3c08c9901a2 0x205420483a3088a 0x4043ff87f1076a 0x11e02387e100f2))))) (q (q (q (q (w 0x3c411181051321 0x297c0db86910b36 0x1e04048808f0112 0x11c039807900ee) (w 0x4bc075818c80ab 0x1cc0998055025a 0x1e0403b8c99008e 0x218c19587f0808f)) (q (w 0x1561568a370e22 0x10ec053c0d10fc1 0x297c27680a68153 0x1ffc02a88170152) (w 0xfe443e8003102a 0x42413d8975121e 0x1e04048808f020e 0x15607580470266))) (q (q (w 0x2c41a4837114bd 0x41c084835d07d2 0x4cc02a81290f02 0x15606f80eb008e) (w 0x4ac1f480a914bd 0x23c4ba80030122 0x1e0409980eb024e 0x11c09980df0212)) (q (w 0x3ac083805501d6 0xa02ac0470266 0x161c46e40a78e92 0x2c622c83f68153) (w 0x2f60bf8b4d13fd 0x3be095837f024d 0xa54078c1131245 0xc4a28c248203)))) (q (q (q (w 0x1ff402087ec820b 0x1fcc02087e28227 0x10242088752824f 0x63630287ee8253) (w 0x1fba0d1c4f50fe5 0x6243f841ad8b9a 0x4f6206813c8313 0x12cc25d82e50a3d)) (q (w 0x6f60b484e3093e 0x71616288771231 0xb2a0e5c051025d 0x3343c641cd87f6) (w 0x78e175879e83bf 0x23fc17583551669 0x796271849f135e 0xc0688c070f3e))) (q (q (w 0x30431641eb802a 0x2e41f6813083db 0x6459c804d00a2 0x301c0f582270886) (w 0x3fc2e785d70baa 0x17bc66784e3093e 0x620f5c46516da 0x7be24f844303ca)) (q (w 0x5a0f9c99f063d 0x7542cb8ccf045e 0x6a40d2849f0886 0x592111c015037a) (w 0xafc442845f0af6 0xc0c02889d7015a 0x88c00c817d1672 0x7cc1eb81bd034a))))))) (q (q (q (q (q (q (w 0x127c07f8465002a 0x2ef2056c1eb09c6 0x15ec2ef40ff8a3e 0x155444841658496) (w 0x1ebc14589310596 0x57c0a6850306ca 0x2cd400a80030966 0x5920dec0ad05d2)) (q (w 0x2d40578117023a 0xadc51a8569037a 0x5240bd8065125a 0x57c01489b709ba) (w 0xc2c59a84b30a32 0x127c192823b05d2 0x7ac005846509c6 0xe7208bc0ad000e))) (q (q (w 0x3440f1411d86e6 0x23c4556802b09d6 0x24271849f022e 0x5400180ad000e) (w 0x2b665d80648057 0x1e8408bc49f03e5 0xae00a802b00d2 0x5a419280070b25)) (q (w 0x2cd425988f103a6 0x4c20b2c4e3093e 0xe040f7856b0176 0x2ce411e823f06fa) (w 0x275c207853d03aa 0x3fc05dc1a50352 0x138c4f9849f0bd6 0x17ba098cb6d002a)))) (q (q (q (w 0x4c20dec7ef00d2 0x2ec5de413186a2 0x127c0de85eb0262 0x5427189f316da) (w 0x2ec2f487a28177 0x33144e240bb96da 0x2ee4f980bb0486 0xca41d880ad02c9)) (q (w 0x138c24f88f103ca 0x74c0b480090016 0x2b62598015166a 0x4c603485eb0fdd) (w 0x7bc1d8800911dd 0x3fc0d4859d0ad6 0x8f44db8325065e 0x136c26c892902fa))) (q (q (w 0x27cc09880ad0176 0x54271849f16da 0x2b60a188088013 0x243d183d503a1) (w 0x1f72004c0150056 0xed43f7402b81a2 0x3fe09a826e8177 0x7ca004c1170011)) (q (w 0x175c08bc2490ace 0x139c09d817704ae 0x5dc12b81168263 0x86c5b781bc822f) (w 0x5960ff800b0bde 0xd7411881c91931 0x275c38785670016 0x95c08b813103f2))))) (q (q (q (q (w 0x42c4a2416989ce 0x95c2b38bad0242 0x122c08b800b06ba 0x139c09d819f08fe) (w 0x139c0cf83d50302 0x14142c381c48303 0x45c15681810ffa 0x4ec2f5814303fe)) (q (w 0x1cf20c0c00309ce 0x1d640908c99021a 0x6043f080cb1176 0x159c5d680d9055a) (w 0x45c005835d04ae 0x4ec23f848b07aa 0x5a4086c4e7033e 0xab409d825702ca))) (q (q (w 0x7e44eb870f0a42 0x139c0048131022e 0x64c0228ace82cb 0x5dc00581651842) (w 0x275c3878567175a 0x139c098811703f2 0x1a4346413184ae 0x2624083810d0bde)) (q (w 0x346c64c89bf004e 0xd7406f81210232 0x95c08b813b0016 0x3084120402789ce) (w 0x5dc12b800b004e 0x215415f805109ce 0x4c445e84db1826 0x2412b8177022e)))) (q (q (q (w 0x24f400c402789ce 0xa2c51d410799ea 0x30462d8414821b 0x11240cb4117819a) (w 0x4761a6811c8233 0x2b5a090c28f0c89 0x13ea098c3990736 0x111441e83cf0682)) (q (w 0x31ac0a78131091e 0x218c42682d50f52 0x1cc438b86d30e22 0x29e438e86670806) (w 0x6cc3d881350516 0xf143d083a10756 0x10cc06680c1077e 0x1e94068879f07aa))) (q (q (w 0x5aa098c0270012 0xf544b484330062 0x28fa09dc21904aa 0x25a4119814d04f6) (w 0x1e943d8821904aa 0x20b20b2c13b0f3e 0xe8c34b819507f2 0x4e40b285e90f42)) (q (w 0x1e943cf80cf0e62 0xc09d82550016 0x33e01380090262 0x4c610c82550f0d) (w 0x258209dc0cb0f3d 0x834333809d06ca 0x1c74523847509a2 0x169c4b482330dfa)))))) (q (q (q (q (q (w 0x4c42c3868f0522 0xf5410782710f62 0x1e943a685050276 0x9c00482550432) (w 0x492098c0cf0b3e 0x4c400180cf004e 0x50c03481f6819f 0xed43aa4069819e)) (q (w 0x95458281258ea6 0x33c0a185eb00d2 0x8643c489ac80d3 0x3d4082413184aa) (w 0x50c00580690262 0x33c0a18457019e 0x33e15e89f880d3 0x340a082c61d07c5))) (q (q (w 0x2ed43ed8a790296 0x199c329884f0596 0x304082867f0cee 0xff4066828b0726) (w 0x313c6814131821a 0x213c1658bb514f2 0xa2c33f86770cce 0x304082413b8a0a)) (q (w 0xe4c098814f0276 0x41608683fd019a 0x38c33284230d09 0xff408281318182) (w 0x416145810d124e 0x1e943d080810f5e 0xc01380090f52 0xd7c3a6408184aa)))) (q (q (q (w 0x52e55780028277 0x5963d0809500d5 0x1ec4236885114f1 0x4120b4c39307de) (w 0x5943d787a10f52 0x41601380090f4a 0x5a20b2c22512d9 0x1e9404a87af121a)) (q (w 0x8a43d741698f42 0x1ec40b4806b0f3e 0x4ea0b4c7a507de 0x2bc406787af1336) (w 0x2c3d2821902d2 0x2404081050006 0x213c4824009804e 0x1d5a040c505108e))) (q (q (w 0x243d140cf8192 0x442004c02700d2 0x1384049402792ea 0x34144865880d3) (w 0x4160488a6c8127 0x1f7a088c207197d 0xb6c30b40bb8176 0x314c604413b8a0a)) (q (w 0x6061d584d482d3 0x85a0c9c2db0f3d 0x172a0cac46d07be 0x342de419f8bca) (w 0x6a664987ae801b 0xc61df803117b5 0x109c0dec013096d 0x6f20e2c43510fa))))) (q (q (q (q (w 0x14142544017802e 0xe24512830e837b 0xe7a0e4c6ef0cee 0x1c25c810900e6) (w 0x31ac13d89d4800f 0x42616d88470276 0x26626e809909b5 0x1afa09dc2db0379)) (q (w 0x4c00641bd8102 0x4e294887a801b 0x8442dc83e9002d 0xc020e8c5910bca) (w 0x10fc00b41d3867e 0x10e400b41d5885a 0x199407241e38852 0x7ae1798c2883cb))) (q (q (w 0xa04bc647012d 0x219453c41ef84b2 0x7de2c3893083e7 0x2e020fcc5eb07e5) (w 0x53c4f3420d8866 0xcd210dc2050a12 0x34400182550432 0x922111c7690bd2)) (q (w 0x32644c28073017a 0x2abc4c480e1166e 0x864004876912d2 0x93415d817e817b) (w 0x2cdc34782210496 0x2f609980bc844f 0x8a6282850b07fd 0xa117c4611961)))) (q (q (q (w 0x118467d42318466 0x8ee02085368467 0x2f211ec2f70c35 0x36423b423f84aa) (w 0x213413380248483 0x247c36486bd0c46 0xcdc12081230f52 0x1e8400487a70006)) (q (w 0x90e0048b1e804b 0x178c29d84d1116d 0x6a43a482c7055a 0x2f44c942598012) (w 0xc9412c83930a36 0x11141f782430482 0x1e8400187af004a 0x17c2012c00304aa))) (q (q (w 0x48c0728423115e 0x1984426861f0482 0x1ea400180250cba 0x1e9c3d083370f5e) (w 0x19941c640258012 0xf4c08f86850b52 0xbdc19b87a90846 0x33462340bd915e)) (q (w 0xcdc3d481238646 0x20dc1c383a48487 0x1e9c14580bd0486 0xff428840bd8012) (w 0x97e225842084b3 0x97c342812303c9 0x1c7438d8623111a 0xcdc3d488af017a))))))))) (q (q (q (q (q (q (q (q (w 0x243d382f704b2 0x90c09880e4817b 0x213431186bd04be 0xbdc12c80bd0d4a) (w 0x243d383370f52 0x963d087af004a 0x2f6c2c184b502d5 0xefc2b483c50062)) (q (w 0x16241fe88fa8063 0xc8c08b8684817b 0xd6c3d4840d07fa 0x10243cf84ed0636) (w 0x1e9a08bc4110e9a 0x1ec4091c00918e6 0x264a08bc7a1022e 0xbdc1f7884b047e))) (q (q (w 0x4c63d080090f4e 0x8cc0558073166d 0xb1c16582ad03fe 0x199445786a50cce) (w 0x24400487a700ae 0x243d382f70a36 0xbdc4c9851a82d7 0x7963d080090f4e)) (q (w 0x119c0f2813302d5 0x4c4276831b060e 0xc12084230d0a 0x243d387a9022e) (w 0x10341fe87a1004a 0x10243cf84110e9a 0x18240f240258f5e 0x77418382b908ce)))) (q (q (q (w 0x90409884231156 0xa2c14782810006 0x1da43d4802504f6 0xfe43d080090f4e) (w 0x10443a6840d07fa 0x28643d240258f5e 0x8640a08599044e 0xafc00487a704aa)) (q (w 0x90459183ef12da 0x943d083a312da 0xe4c17141178f5e 0x45c00487a705ee) (w 0x963d087af004a 0x12e208bc9ad0005 0x4ac097865b0112 0x2a042a64131877a))) (q (q (w 0x43f2416b8a56 0x3344a441e5904e 0x24640dd8c84847f 0x6ee14381c70596) (w 0x62120c39b1a49 0xe3c18b4243800e 0xa7c001426d8022 0x5860b0800284e3)) (q (w 0xa0aac1550005 0x20e40014235846a 0x95612a800284ef 0xa11bc2370005) (w 0x56c00142398472 0x94e129800282b7 0xa9a10cc2190005 0x5740014279844a))))) (q (q (q (q (w 0x58e0b1800282bb 0x96a0b3c1670005 0xa84001425b844a 0xa664c680028513) (w 0xa14dc9750005 0x17f4001429f92d2 0xa8e47980028543 0xa153ca1d0005)) (q (w 0x286400142b3943e 0xb365418002858b 0xa167c99b0005 0x1dbc00141418282) (w 0xb7e57d800285a3 0xa171c9670005 0x89461742e9920e 0xae615c80028603))) (q (q (w 0xa185c8ad0005 0x544001430d992e 0x6d60da800282a3 0xa137c22504dd) (w 0x8940ec4015802a 0xc465ed800283b3 0xa07fc22501fd 0xc400141098212)) (q (w 0xe01380028063 0x9e07080df0d71 0x896215843b002d 0x1bdc16c86670231) (w 0xc5e1c985471092 0xae218cc09111b5 0xc9a18fc29b138e 0x4ac386808901d6)))) (q (q (q (w 0x16340698233025e 0x482119c00b057e 0x2df416441218502 0x53c2d6409f813e) (w 0x138435b414f8526 0x1c0442789fd01e2 0xed42ae42938ae2 0x7ce0f98c3e8593)) (q (w 0xc9e28284090781 0x243a195c5050781 0x16d42db81d50a72 0x1a20eac5030b22) (w 0x6a43a6846b0896 0x32034c7a10f46 0x1212006c3ad0756 0x4f45f7405380a6))) (q (q (w 0x23444d183cc827b 0x112c29282fd109a 0x213c446806885fb 0x1c2c38087090cce) (w 0x1ebc01287ad0ae6 0x9540da40698f46 0x84413c82d0865f 0x8bc0d281af0872)) (q (w 0x14dc3d68adb0c4e 0x1da42cf83b500d6 0x1a2108c7a1057e 0x119407a87af0822) (w 0x1eb4004821080d3 0x1e842cf83b50a6e 0x22bc24e85448423 0x543d382ff05ee)))))) (q (q (q (q (q (w 0x27ac2a080c70f4a 0x2a2c2c586d10832 0x213449d82c7158e 0x1bfc3848667109e) (w 0x814100870b0e02 0x1ea412d86fb0ae6 0xa443d687a10766 0x9dc1628b3685a3)) (q (w 0x27ac06487a50432 0x213c1638ac70b16 0x80438587010cce 0xb4437d8573040a) (w 0x16fc15f87a90522 0xb463d688250f5e 0x3fc63080150f4d 0xf0c03981cf0742))) (q (q (w 0x2dec17587311806 0x4d421980d9166e 0x1e842b9870b0c46 0xbac24f81ce866b) (w 0x12c05b801902fe 0xcd4139812f03ea 0x20943d682bf0ed2 0x4d4231843308ba)) (q (w 0x230a0bfc2d10e9a 0x96c590824b05aa 0x2dc00c807d0006 0x9cc09781f50096) (w 0x47a001c463057e 0x27ac2d582d903d6 0x2cbc67a827b0c2e 0xb44282803f0e9a)))) (q (q (q (w 0xecc3d48b7b0e62 0x211c385862308ca 0x1bfc4268701109e 0x1e8441287af0ae6) (w 0x6c06c87a50f5a 0x2dec382403f966e 0x15cc3858623007e 0x1e9400180d90f5a)) (q (w 0x4d4219845d0ed2 0x213c42382d10e9a 0x20943d785730e02 0xb32001c17f0f5a) (w 0x221c12d829b02c2 0x2adc496868f0ac6 0x118c3b4817b02fa 0x1e8400080690e9a))) (q (q (w 0x9cc00187a30f5a 0x1484278403f857e 0x401f87a71446 0x1e842b986ff11a2) (w 0x9cc0b680030f5a 0x2cc43d3403f857e 0x111415f827302da 0x1eb43d085730dfe)) (q (w 0x75c12d8cf28097 0xb9c08a83590536 0x5ec0be868f00fe 0x10ec23683850096) (w 0x1c243a6888d08c6 0x1e84000857300d2 0x1eb43b48445045e 0xc3d182bf04e6))))) (q (q (q (q (w 0x6ec4d081ec8097 0x1f63d6825b0516 0x6e410184170e61 0x4f427e407f8ed2) (w 0x20ec18f40b79552 0xfe41b285f30266 0x2dc3d88ac71516 0x1a416381e10e9a)) (q (w 0x15b43b487a90df6 0x213c38586670002 0x15cc37f88630e02 0x1e9c23283b30a6e) (w 0x14b205bc7a5002a 0x213c4918343037e 0x218c2c389fb0e02 0x6c208ac5730dfe))) (q (q (w 0x6dc0ee851d0c76 0x10cc09a810b01da 0xbdc1a582850f46 0x15cc37f87690f52) (w 0xa3c140859f0352 0xa2c13d82cd02c6 0x295414987a50476 0x114c46887a901ea)) (q (w 0x2fbc020879f15de 0x8ec2b986ff10c6 0x248c0e384ac81db 0x167c3d481a913f6) (w 0x15cc380884f0b0e 0x114c07682af0562 0x15cc37f886315de 0xa3c28640ed8476)))) (q (q (q (w 0xf342ab83a7022a 0x3b42e282f704c6 0x21343d482b1055e 0x8ec2b986ff11a2) (w 0xa4c1a5851c81db 0x114c29780411396 0x20f443a82f7089a 0x1bfc43187a901da)) (q (w 0x2d7a076c23b0ae6 0xefa085c731070a 0x4561e28347001a 0xd9c4fe82af052d) (w 0x15b43d480030f62 0x1c2c33382c70dfe 0x6a43d0823b0ae6 0x4be3d080010e9a))) (q (q (w 0x9ec145801502a1 0xbe411f413d8f4e 0x2a8400a833312e2 0xa4c3d2834304ce) (w 0x3a453c89fd01e2 0x3b449a87a7027a 0x1ea43d8858706ce 0x213c33384650766)) (q (w 0x1bfc431884d0e02 0x4bc09a843301ea 0x1e8411d85730e16 0x542b68002802b) (w 0xc68b87a28007 0x1c24446825e802b 0x3b600187a30ae6 0x4be11b81630571))))))) (q (q (q (q (q (q (w 0x1e940bc82190536 0xfc347827300fa 0x6c15f84630096 0x1da406c80dd188e) (w 0x39401d86028097 0xc8c02583d3003a 0x99c2358c0507fa 0x199c11d856d0f52)) (q (w 0x213c38586530c46 0x223437f884d0e02 0x1d343d885730e12 0xc3d1801500d2) (w 0x20201dc0ed0002 0x8ec3d485d90242 0x15cc384888d0e02 0x7740a681670f4a))) (q (q (w 0x1d343d887690572 0x1e8c000801500d2 0xfe44a8407d8006 0x2adc2b085850b52) (w 0x15b403e823704f6 0x15cc380884f0476 0xec15f84450002 0x86400a87b10006)) (q (w 0x9c40b0823680fb 0x1e8c034874d00fa 0x1f610c80010006 0x2dc0bc827b025d) (w 0x1fc01f82730f4a 0x86403e8b370d1e 0x199c11d856d0ed2 0xafc2b9870b088a)))) (q (q (q (w 0x1d3401d84630f62 0xc3d1801500d2 0x1a2c368403f8002 0x25243018ac70902) (w 0x6ec62c80c103c2 0x1ea401f8bb50516 0x213c32986670476 0x7401d80ed0e02)) (q (w 0x1c2c31180e500b6 0x143a00ec0150ae6 0xec223801d0096 0x1ec4034874d01da) (w 0x8ec2b687a9002a 0x1c2c32986670002 0x1c244468701109e 0x1e8400187a30ae6))) (q (q (w 0xbb438e89368007 0xc200ac5870ca6 0x46c59b401d84aa 0x2441cc83bd0a92) (w 0x1cc4156887b026e 0x3a453985c9051a 0x199c43186f30c1e 0x1d3438e87110e32)) (q (w 0x9d421985a906b6 0x148c2c387a107f2 0xc3d680090f4e 0x100c08585468063) (w 0x1c7438c86670de6 0x114c158887b0b4e 0x270453985c9051a 0x148c2c383d50f42))))) (q (q (q (q (w 0xc3d680090f4e 0x454247403b8062 0x2e3c3988137056a 0xc401d87270de6) (w 0xf5400487a70a46 0x72018c0030f5a 0xc40d4828b0866 0x167c00187ad07aa)) (q (w 0x17c5cb8314803b 0xe14398860f05ee 0x1e9c248848d026e 0xf542f487a10012) (w 0x743d881b30e9a 0x2d42018c0030f5a 0x183c33088e505ee 0xc3d680090f4e))) (q (q (w 0x4dc01dc7310f42 0x1eb43d881b30e9a 0xe6401d403f8006 0xc413a803f092a) (w 0x1ec42f481b30e9a 0xc3d683d5003a 0xdcc59d87b0803b 0xd94398831b1696)) (q (w 0x124424681370336 0x50c2f5843103f2 0x1e8400487a7003a 0x7600187ad07aa) (w 0x743d18b9b0049 0x1e82018c0030f5a 0x1ec400187ad0246 0x7600e87a30062)))) (q (q (q (w 0x17941088caf045d 0x1e9c1dc87b10b22 0x111400187ad0012 0xc63d08095003a) (w 0x1e9c55185230355 0x7422287a10012 0xc3d680310f5e 0x1e8c00e845d0f62)) (q (w 0xc3d68031004a 0x8b40e185488007 0x305a00ec287040a 0x261c3cf40318086) (w 0xe54050403b8006 0x10e1c48546807f 0x1eb2025c7f70289 0xc033c79f00ce))) (q (q (w 0x5041718c9880d3 0x1e7c0b2876904aa 0xb14113407d8006 0x240b2821904aa) (w 0x1a4001879f00fa 0x804402403b8076 0x17fc323838708d2 0x1bcc16b81530c52)) (q (w 0x162c44483e5111a 0x1c2438385530b12 0x128c2b9816f0e02 0x2f3a034c0d50516) (w 0x5bc03487010aaa 0xf92034c28b0ae6 0xa2c5cc8693094e 0xa7203ec84f0812)))))) (q (q (q (q (q (w 0x1994586407f834a 0xedc18983610186 0x1a84444867b0dc2 0x126c1d182c90d3a) (w 0x1954414408185ee 0x114c19883230c72 0x88c3d8858708a2 0x2041e68a9d1086)) (q (w 0xb243d4819305ee 0x243d3849b0746 0xc3cf80410f5a 0xee01d87a50f42) (w 0xec3d1802500cd 0x3342001c00300d6 0xdcc613402588b6 0x1a5418085b88077))) (q (q (w 0x296c2dc40678b22 0x804018406b8b6e 0xa040c4c9098e 0x28613d8095861a) (w 0x2de09481830ec5 0x30e3f683b50ff9 0x35626d898f09b9 0x1fbc06884570fb9)) (q (w 0x9e40ea897681cb 0x1de44e887ef0726 0x177429081af034a 0x111400486270b22) (w 0x179464d8adb03a2 0x7bc0da40ed857e 0x3b6001877901da 0xaca085c0df0031)))) (q (q (q (w 0xa7c0ad81ef004e 0xc3bc81170546 0xb5421b8738822b 0x1f7421e83c30a7e) (w 0x364013839301a2 0x5c415d8bd908f2 0x3243aa890f04ae 0x45e08a80030ef2)) (q (w 0x1fbc12b8a490055 0x45e08a8003022e 0x14c2045c5170115 0x2694013864d087a) (w 0x45406887dd0ef2 0x22a08dc00309d2 0x46c28b81590776 0x1f7408b84e9180e))) (q (q (w 0x22e001811501a2 0x148c4bb8a3310fd 0x197427d8ae88237 0x16ec08c84490b0a) (w 0x46c18b85030a0e 0x148c10d849b0726 0x46c21e864c8237 0x3443ee808b0fe2)) (q (w 0x1fcc07687fd0fea 0x39408a81170012 0xe54134408b822a 0x3b60ae800281cb) (w 0x23f208ac1910005 0x12c61f41178822 0x23444318c4f126e 0xff437786ed109e))))) (q (q (q (q (w 0x126c4348547081a 0x148c1c985870a0a 0x46e00487f28097 0x30a091ca490249) (w 0x2aa45fe40c38002 0x4be27080bc8253 0x189a09ec2c903c9 0x4dc15a41458012)) (q (w 0x9609b802482a3 0x41a01cc0090071 0x14ac00941078266 0x34e22f80d28027) (w 0x442074c58701d1 0x142c2a24111872e 0x586105800282bb 0xa0abc1570005))) (q (q (w 0x13a4001415582aa 0x596272800282c7 0xa0b3c2570005 0x61c001416f8412) (w 0x18e031800282f3 0xa030c0610005 0x94c001415b82b6 0x5c60b8800282f7)) (q (w 0xa0b9c1730005 0x564001417782ee 0x57e0af800282b3 0xa0bec1850005) (w 0x62c001417582ea 0xe0c7800282ff 0x13720c1c0ed0979 0x15439e418582ee)))) (q (q (q (w 0xe6c12140558eb2 0x2ac04e80b50112 0x56400140898866 0x58403180b48007) (w 0x2440c409d80ea 0x5ac45541879046 0x161c206844f08ce 0x1d0c27c89bc82d7)) (q (w 0xa601485008317 0x100a0c7c6710671 0x6463a1818b172e 0xa2c064876100f2) (w 0x12fa0c9c2f701da 0x1fe440e81931806 0xf54417842f05ca 0x199c30c809e8327))) (q (q (w 0x81c28d867f01b2 0x176c3a184f90316 0x27e1c2848908e6 0x1d0c03c80c70ec1) (w 0x36c62386651442 0x114c22883230d0a 0x66e1dc83371046 0x197468a81970141)) (q (w 0x1144340819b1366 0x20c429183b908a6 0xcdc1ac81931752 0x207417b809f1046) (w 0xf5421782e50ff2 0x4a41dc409f8652 0xaac06480948143 0x8040508ac704ba)))))))) (q (q (q (q (q (q (w 0x199c4b082c7040a 0x1d8414888230e3a 0xaac04a40a1905e 0x4a6417825d189e) (w 0x19b42a3867907fd 0x22ac3218ae30712 0x258410282010252 0x20bc3b088230946)) (q (w 0x10e29280428253 0x19a433280c70671 0x1bcc45780430d0a 0x1984331884d11ca) (w 0x208c25181290cba 0x16ac202876105ee 0x20bc3b082910142 0xf0c0bd83108143))) (q (q (w 0x31e2c4891901da 0x4a622280d9082d 0x239441a8a9d0316 0x31c3888717109a) (w 0x1fe417b8791074e 0x8c19c40c787aa 0x10c34286690cca 0x213447286f3115e)) (q (w 0xbdc38887170e32 0x19c41c483fe8047 0x16c33286030d0a 0x30d42d5419380ba) (w 0xc541c48c290337 0x11940c581390326 0x62e07a88230766 0x1d0c61481390335)))) (q (q (q (w 0xecc23280e50086 0x62a0cdc0f51046 0x1bc442688e5115e 0x31c011819b0dda) (w 0x208c25183b30142 0xf5441787f905ee 0x20d40948a9c8047 0x146401140a18f22)) (q (w 0x27c2818515027e 0xb941ea881d066e 0x81c0fb4023885e 0x2bc05c87431062) (w 0x26dc024804d001e 0x127c1948325030a 0x235c032404982ca 0x144650817d1772))) (q (q (w 0x6140248c6d136e 0x14640af882f02ee 0x12f42818515027e 0x59407c82e10306) (w 0xca424f8791064a 0x8e17283d50046 0x13d2024c9dd18c1 0x159c16e404d83d2)) (q (w 0x364127824d055a 0x218c426817712aa 0x86010815280a3 0x59424f815f0bf5) (w 0x93c0b881b6813f 0x2be3b882b7043e 0x221411081750031 0x3141f540c7910e))))) (q (q (q (q (w 0xba2062c52311a2 0x5944e140ed81da 0xadc0a0412982ee 0x4fe0ad81550032) (w 0x5543b38c9904ed 0x50614f877d02b6 0xb9c0b884790785 0xafc1f381450872)) (q (w 0x47c62641458bca 0x343c5398c470c8a 0x1b8435186ed0e4e 0x25ac10d86e311a2) (w 0xee4229852305ee 0x13042d78c0282a7 0x58c2fd82eb0afe 0x5160a280ba82fb))) (q (q (w 0x54c3ff815f02f9 0x200c00d81451016 0x50405d80091002 0x4cc515829c828b) (w 0x2e3c39d80cf087a 0x11143b380c50dda 0x2ec3be85230772 0x1d9c06340bb85ee)) (q (w 0x18457b40c5828a 0x105c00c816100ee 0x202a0bec13308c6 0x5040a280c50176) (w 0x290205dc0091002 0x2ea062c2b10a5e 0x22bc33240bb82ce 0x516066804e8283)))) (q (q (q (w 0x7fc059811d0155 0x2ae2908bd10a9a 0x56403b816103b5 0x145c0ac84ba823b) (w 0x60e0aa823882b3 0xbdc2238261042d 0xbf458989250192 0x1bfc2cf802b076a)) (q (w 0x15dc384888d1276 0x6b40c2c1a30c42 0x17cc2bb87070de6 0xa240c1418b8ada) (w 0xa8c118418382f6 0x60c243824902e2 0x17cc0c5817b0432 0x32da0c5c00b0ada))) (q (q (w 0x1a43f8419b855a 0x1c04020840900fa 0x25403540698ade 0x612035c2a70306) (w 0x1f62bb87070de6 0x3ca034c0690fb9 0x247c4578393124e 0x1a402087e305ee)) (q (w 0x188403e85650516 0x223449d86ff109a 0x15dc38386f30e12 0x16440354069831a) (w 0xc8a035c17b0016 0x5b4024407d918a 0x92406c82f70093 0xafc44387e30fba)))))) (q (q (w 0x15bc37f88d101ae 0x8640358565031a 0x1a60c5806902f6 0x1594035c5e700d5) (w 0x5a06bc0d100d2 0x15e40598079011a 0xe6c1cc8016811b 0x3b2046c08d0167)) (w 0x2a943f880ed82f6 0x34406b81270082 0x1af 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,8560320671284534231176),(2,6788973842805157511255),(3,66498631745681099364475013),(4,2040039),(5,163),(6,117112150016204),(8,1711436586065436741),(9,4686036005705858367546),(10,765085332285319247030309584949),(11,14631420108),(12,9798992004),(14,13578190807412156809261),(16,160535408902181),(17,8449622214986440482936),(18,1153045214430617745),(19,10134519894),(20,70126147137343280271925381),(21,14227783733),(23,139104865648760),(24,3911029531088892821543),(28,1071983720209858758),(29,1044962122311278799),(31,990879889488814097),(32,8120885333),(33,202317388111951),(35,1026907036435193956),(36,108205022613022115726147606),(37,38388006936221095813718069),(38,1139477233024032821),(39,846783026873813153361980653572),(40,15238051037561605570647),(41,520014602124716410714799112222355755745341),(42,1026901535856230416),(44,153933104422919),(48,9731907719),(49,9731907717),(50,9408857406568056324258),(51,633902378470203583528598470709),(52,1148544363850793081),(53,140204712927284),(55,1860043277530226697),(56,1000371018179327176932072439861),(61,66527366266927),(62,3911115110478942519345),(63,9335043388333683351697),(64,886398317499545347398083944492),(65,114860570999345522087223366),(66,1589827299887996937),(67,6308945927),(68,4564069576477001145677924887789704),(69,16980582486),(70,557138910629564697202163515527),(73,8043753310768690602117),(74,15369470004),(75,262473514794783262530454724612),(76,76775349875234927596060832),(78,936843840987472005),(79,127008962683013),(80,6937198154697960007762432796319826),(83,1148555906038071348),(84,4686036004055584063548),(85,911196110718273024612530978896),(86,138555176222816),(87,1148519071593283734),(88,1126023616599310493),(89,123709689569425),(91,1135023664799686749),(92,631419243951217368774187565188),(93,1139547609955565655),(94,563003286044237884),(95,3800470685280272834640),(97,1144053402029727831),(98,1720444885033345071),(99,140200081801348),(103,123155772080181),(105,9408875425915441774749),(106,9408884439714182250630),(107,1148544363044741205),(114,24696946705),(116,14094753694022233456687),(118,1876020),(119,932349587209011350),(120,572025880273846332),(123,886442145340542844564186873926),(124,71335183677961896652873934),(125,1148544913740783751),(126,1139532766214004893),(127,76170628661441293863452725),(128,4686036011203349094429),(130,62568405198181712555810952),(131,990895282651799686),(132,15385413288531457646644),(133,10134536324),(134,563005485268828213),(135,139649050722388),(136,53332622671889),(137,139652204839033),(138,1044936279761125512),(139,4612235510913610252317),(140,96718751519599949393788981),(141,16710942806),(142,8707894630471280337041),(143,1540298698364862486),(144,1842040974185308206),(145,9335174021311655804956),(146,139102449270812),(148,15504023750),(151,1711436584387829820),(152,557140121031258947366996328593),(157,572025878931538005),(158,68177841971287),(159,9408960964619668701236),(160,1788117075467362313),(161,138555177050236),(162,846783026873813153361980653621),(163,8302021207809422663822),(164,9371990951566763475142),(165,12349259828),(167,563006585048571949),(168,1013430876934627473),(169,38387305946434395517132804),(170,11611185204),(171,11611185285),(172,1139538264443338925),(173,11074052148),(174,99143871261569238558097457),(175,15369281669),(176,11879686289),(177,16712016101),(178,15638257893),(179,2039993),(180,59152836575139768046038293449472950318),(181,520012603719175615015886780221611131224108),(183,11879702673),(184,1433767),(185,15503581351),(186,1368199),(187,1892519),(188,15637881009),(189,1515572),(190,67103242031256780829499524),(191,828759099600830600),(192,120411020501149),(193,16979959860),(195,8053940326),(196,139103522725988),(199,123322535115210676208992260),(200,1116971880478720060),(201,6652892823512542682316128961839113),(202,58488547095799759425999097211971534876),(203,1819630179841818677),(204,25569353825),(205,1819630184136785973),(206,208915598762037),(207,9408979025201693687970),(208,1540300897656692758),(209,139103656943718),(211,1612358492500017239),(214,139103254290528),(217,1148554809278374045),(219,102266259734690),(221,114859760166774358537576493),(222,1589839394717007908),(224,202318663221295),(226,123709890871453),(228,228705666981956),(229,8191250689517230866567),(230,495455338007855152),(231,69219342092158518741434525),(233,812187196989062725698027372621),(236,9298226487218318581813),(239,3911115110478942478342),(241,139103053717710),(243,15238334719805962633222),(244,139103723774005),(246,93090977729386306418868230),(248,1076419691079778384),(249,4686036001307274756156),(262,1013428677709635731),(263,125358822826131),(267,307041169708493863709275947036),(268,1466420),(270,196819762864198),(274,121510330744989),(276,99143871261569238558179398),(277,13578406989543475290157),(280,103366442500148),(281,5172628536712087209595065403998328),(282,101167016476724),(283,103366039732276),(284,103366442385460),(286,1860148281226281047),(288,8302016734450324480084),(290,1148557009912299708),(300,563003285842878534),(303,193520556761167),(304,180326148710470),(306,4686035998008270037021),(307,188022797295635),(309,954848891298807869),(310,14021002745424701399048),(311,76170443977821177584386101),(315,104465953898548),(319,8302021240249244057760),(332,136901815468084),(333,851275997957562420),(334,9335043388883439165585),(335,16711450676),(336,9298019301845458190388),(337,1139514621251829812),(340,136904500215892),(356,8322211925),(359,6789203555527171481652),(361,108208269694890482143649862),(367,125356741525556),(368,1044961022799651021),(375,1612345298226176079),(382,1860043277463117903),(383,1860047126156468231),(386,15436726471),(387,463924094242054166),(388,12617996332616565530693),(389,103366442246196),(396,62568405139633267327172741),(401,1837526928123871308),(403,563006585048932437),(405,563006585048891477),(406,1071983716048068679),(407,1148557009911824436),(408,4612235513112969232461),(418,1932099771653791756),(421,572025880273592390),(423,118761551667379),(427,9150598491986426708088),(430,105016045478050),(433,1720444885033148487),(435,227057674674255),(438,128452427041132916653998094),(444,9298194910891219886167),(456,1657385142790660173),(471,1711436585126076507),(476,69825901346903),(483,26374217734),(484,1612464595372122159),(497,54500498012690629842802972243997556740),(504,138548935098453),(506,1126021967331893405),(513,21475328017),(515,4612122918172804685860),(523,8191129076933927813265),(529,53332153065494),(530,202317522370657),(545,137454121820307),(561,14295474323),(568,1616862093603823717),(577,1711437685778587740),(579,17114325164),(592,15436906723),(610,1589839394113216572),(619,3800466180031243804754),(624,1711436584253612092),(630,140202431127709),(631,69218862224589580804358277),(635,762608847153317659686308298758),(636,136349106503689),(639,1697925787183595597),(648,436899747497435206),(649,7637744768020833730696),(653,43985162911752),(654,314474552821487180410968842286),(670,139654017433774),(673,3984960646214528458837),(690,16913170556),(710,136349576364152),(728,1022615853111144877463259627542),(729,96718751519596099962241084),(736,563005485335814192),(737,77380403053828803833077845),(742,1139533859148005463),(744,38085074455495893823635532),(745,1031448024223228109),(748,15054128499942419603543),(749,9150598490336890331256),(762,213856219611140),(763,27917778992),(764,216055242866692),(768,222652312633348),(769,224851335888900),(771,572025879065829446),(773,66526963794000),(774,176478864670768),(777,69825901289489),(778,114861087508186733451255816),(779,15385147566807593812028),(783,3449113),(784,24696938593),(789,2515281262251871051044695214489628),(791,3350821),(793,3252519),(794,197369115754501),(795,3984951637365066612804),(798,136349911810133),(799,1013422626637562001),(800,9445872498501275861020),(802,1842030525603495980),(804,1769972933713313868),(806,10469687349),(807,8191340761509778399374),(808,572025880273846364),(809,3547445),(813,8302034751047588880529),(818,26642366473),(819,3547457),(821,139654017433791),(822,3318085),(823,3318087),(825,3318109),(830,1117016417612955768),(832,1824016129241759820),(833,4649079464411789738028),(834,1783483732595425356),(835,124826092304153396034289690),(837,1837528577726980174),(845,262472608284899501991146864644),(847,3449175),(857,76170886956403917052772485),(859,269902968640626434002379194396),(860,80273342496854),(866,226505905651792),(877,1022594089162317438359349944390),(880,3481959),(884,123159329751237),(889,3481969),(890,27447959558),(893,8120664112),(902,1117012568181407864),(911,53332622753860),(912,1153061709319733421),(916,139648111247486),(947,123155436830816),(957,123324010841229073163264048),(974,8120680508),(992,2535563673064669874986708757757996),(999,1144039658134085701),(1000,8120680465),(1003,1116972980930379896),(1005,1387177408666705956),(1011,193522435891277),(1026,202316515500080),(1042,17114833121),(1050,1540287703718486098),(1054,1720444885033271358),(1056,14094969866804146307119),(1059,3416421),(1061,423386198426435592),(1062,3383639),(1063,3416445),(1070,138003475005653),(1071,11806488222606744264727),(1073,3383679),(1078,1148557009912430812),(1080,1612349146651205702),(1084,139652204838965),(1091,140200082030742),(1094,3514721),(1095,176478126587984),(1106,4686036001307274756144),(1107,3023207),(1111,188023401275411),(1112,208915598770235),(1128,3383655),(1129,1540300898462031959),(1130,1720444883154198590),(1138,3449161),(1139,436899746759098376),(1140,436900846270726152),(1152,23624130657),(1153,1463728159052120140),(1161,3121495),(1164,1711436586065690677),(1166,1711437685778645084),(1168,4612172460519632535612),(1170,23623114844),(1171,68725986926652),(1175,563017030878871612),(1176,563017030878797872),(1178,208915598884909),(1179,1711436586065240109),(1181,3514697),(1190,1603350193733673028),(1196,120960776314949),(1200,175930249445405),(1202,53332488536072),(1205,1612358492500041815),(1207,180326417088580),(1216,13135667103081949831245),(1236,140204511707358),(1241,15237506057473788264470),(1242,1153061709319880894),(1243,13826056326),(1245,1153058408905744568),(1249,1044962122512515238),(1254,4612235513112969052196),(1257,138548599619708),(1264,115465033918169381509677135),(1266,4686036001307274739750),(1269,1711436586065633340),(1272,118761551593565),(1277,563017031751532604),(1278,572025880273715260),(1279,6494042131851214160008),(1280,544992186069606422),(1288,4686036004055449993264),(1289,1612349146651090982),(1297,1612349146651205670),(1300,101167016493119),(1302,15385147566807594008612),(1307,1711437685778513980),(1309,563005485268828220),(1312,1720444885033402430),(1316,1139547610023633080),(1322,1612349146651205719),(1332,311998672742920927859985522766),(1335,7305658333200229924999),(1336,24696938576),(1337,210015244632123),(1339,208924121587772),(1340,1711437685778587708),(1342,208915598762076),(1343,1711436584052031547),(1347,195720251220004),(1348,38085074460002242498510924),(1350,572025879065829463),(1356,1603336998922854436),(1357,307041169708493860410606272516),(1358,1540287703248683030),(1361,1720444885033345118),(1364,175930384293947),(1368,125354795368533),(1375,96718751519575754970046468),(1377,208924121587765),(1379,4649056922773817245740),(1399,1720444885033402462),(1401,127005942497455),(1409,1603350193599430733),(1413,175930249560109),(1414,14610384314611744284750),(1415,563016480049487932),(1417,8120967262),(1420,1148554809278398648),(1424,14021128846212858413109),(1427,196819494387791),(1433,1860038328989663254),(1440,1720444882952806479),(1448,22012280849),(1450,1603340847884836900),(1459,202317522141229),(1467,180877045629008),(1477,8302034753247350751389),(1479,24696963089),(1484,1711436585126035509),(1488,140199679279254),(1493,1148557009039925461),(1498,175930249560117),(1504,14021002745424701399110),(1513,101166815166614),(1514,563017030140936221),(1521,111234163051921928396480529),(1525,1148554809748234424),(1526,1720444884026613847),(1541,1571814550109012044),(1547,3910970977696532979718),(1550,32039854985043494433767428),(1556,262472305979671137239970709532),(1557,1697926886695206991),(1558,1148557009844371552),(1561,14610298741271156154444),(1566,13826056329),(1567,1720444885033345086),(1569,1612349146651090995),(1570,1477237308465479748),(1571,224855966539780),(1573,77379554490085665703985309),(1575,1711436585125765173),(1580,68727597342768),(1581,1787976885586771972),(1584,544992185599803414),(1587,124807321944214),(1589,1603350193599184932),(1590,1071984270166999246),(1593,69825901371479),(1595,14020088505352482889765),(1597,8120967260),(1603,13826056335),(1612,12819202210),(1627,1819630178432172085),(1629,1148545463832322223),(1633,138001461330070),(1641,633900261816956547207403905144),(1653,1139529467276009619),(1659,68007870329103000978653317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715734 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d4c24780d30481 0xb4c4fd80c907f2 0x1fac22e82bf026e 0x100c1ec8737104a) (w 0x1f8c3ee82f70ada 0x1bfc468870b0cce 0x20943f540d38ade 0x122069c0d30516)) (q (w 0xab413b824901b2 0xbdc0bd82190f3a 0x1262ba86ff11a2 0x1f8a079c16d1425) (w 0x1f7403480d30092 0x20c0b4404981ae 0xbbc24d85050a4e 0x1f82093c2f714aa))) (q (q (w 0xa0413d8127012a 0x213c42688d10092 0x15d438086ff108e 0x1f74069806b0fd6) (w 0x1a406b87e50fc6 0x1a628b811c8093 0x5fa035c54105fd 0x2d204ac24706ba)) (q (w 0x1de099807702c2 0x922069c4870491 0x5ec06bc177057e 0x34408ec0490432) (w 0x2604290832c824f 0x4120b4c39104c2 0x130c026410582c2 0x12609387dd0092)))) (q (q (q (w 0x22c43ed85050041 0x6ec100862f0c8a 0x194c33386fb0bb2 0x2234380884f0e16) (w 0x8614585730e12 0x1f943ee80490aca 0x2c4a0bfc1270fbe 0x123a0c2c7e71866)) (q (w 0x4b404881c5000e 0x37c00c806319ee 0xf6432d813101c2 0x100c39b81390ada) (w 0x199c06487530516 0x5fc22e85730e16 0x49c02487eb057e 0x5bc0fe4007823a))) (q (q (w 0x14d40b982c1011e 0x23e222804e8093 0x213441a82fd0c55 0x47613e868281bf) (w 0x62093c28314fd 0xc64031c06100c6 0x5ce0af84ee8263 0x1c2444681950c15)) (q (w 0x20142e8417f8aee 0x10941a181188317 0x1840ba8a6e831b 0x656064876080c3) (w 0x12ea0d2c4f7189d 0x58c2bf41a982ca 0x92a0d7c1670357 0x2c64c81b7043e))))) (q (q (q (q (w 0x6d606887e88363 0x6e60b181670b05 0x1fa034c2a500d1 0x5c40d8407f8016) (w 0x566633824f02b2 0x144c04680730031 0x5a046c0630272 0x176c04680b500f2)) (q (w 0x94203cc0630272 0x5bc4ff408d82ee 0xbd417d81de816b 0x6c600581b682df) (w 0xa8a0dbc00b0535 0x2c16741bf8016 0x7160058c988387 0xa720e3c00b082d))) (q (q (w 0x2c19741d18016 0x196005806483ab 0x5f20cfc00b033d 0x2c09f417d8016) (w 0x2560058094827f 0x45a005c00b015d 0x4ec3f140af852a 0x26da09dc821101a)) (q (w 0x19ac29e81fb0396 0xee01d8c6d0292 0x125c24882e10cf9 0x1c34075863e8293) (w 0x3cc36d40eb80f2 0x3ce17b852311a2 0xd0c19d8b7704c1 0x114c605841a8397)))) (q (q (q (w 0xbdc1dc81cb07be 0x1fe4164882318e6 0x20bc0f4881d0a46 0x30a20ebc8310ff2) (w 0xf7c06487610b86 0xee440381cb088a 0x20742918c7305ee 0x76e3fc83f91046)) (q (w 0xe20eec0c91851 0x151c187852105e2 0x2c42af803b02ca 0x1d0c01285db001a) (w 0x199c47286f30806 0x1c5c38c813519a6 0xcec48c87610e3a 0xcdc1a1833f0832))) (q (q (w 0xf7c226880703ba 0x161c1fc8823088a 0x20c4145859f0bda 0x65a006c7e90ff2) (w 0x1a040ee8393111e 0x29405180888163 0xab42ed80630c9e 0x218c201883d0e86)) (q (w 0x4d42318cd30cce 0x1d8438e87110cfa 0x103420c8919100e 0x161c1fc83370686) (w 0x8c38640a38516 0x270c3eb81490606 0x5dc24f809f02ca 0x3ac0bc84de814b)))))) (q (q (q (q (q (w 0x1d0c1788521004a 0x14420183cd15de 0x1c44333884d10c6 0x2944098a790e3a) (w 0x4d42cf85ed02ee 0x9ba052c83108c6 0xbac25f81cf005a 0x1d82016c01903b2)) (q (w 0x10141f08807014a 0x28c05883dd07fa 0xfe441187e9001a 0x17b40ed87f90516) (w 0x34441881d70b3e 0xf42ad81ec801b 0xe241b683d3079a 0x24d44f587f905e6))) (q (q (w 0x1c94393884f0d3e 0x114c00a8aef0e46 0xa2c2c3800d0a52 0x1fe4418882303ae) (w 0x18c0b9858c801b 0x1a40e3401588c6 0x11140648761002a 0x184c3a183b9005e)) (q (w 0x204c3fc81e9103a 0x54a00ac831105e 0xbdc00a8a550c6a 0x7a440e85231046) (w 0x5641887f9105e 0x1c441b388230b65 0xa2c51b871d0cce 0x222017c8310ff2)))) (q (q (q (w 0x204c0ff834500da 0x157c01d81651422 0x312c03180b307ea 0x17b4064876108c6) (w 0x201c09b81b50b3e 0x1d0c38d888d124a 0x28dc38e86670806 0xe3c28588310516)) (q (w 0xcdc0a2402f805e 0x208c01784450cfa 0x201c3888367109a 0x28dc38d888d124a) (w 0xbe41887f90516 0x8c01c85670119 0x3bc33e8357092e 0x36415682f10256))) (q (q (w 0x20f41e6852101ce 0x2fb434381a10bb6 0xbc1ee8451074e 0x6d44928807026e) (w 0x21342cf85ed0b0e 0x1c6c446871110c6 0x1c7433384030e86 0x1fe4418828b146e)) (q (w 0x156400e8c16805f 0x69c53982ff1426 0x208c017881d0a46 0x1c6437988d10ca6) (w 0x199c388886301d2 0xa2c0068a370e3a 0x363fc8831002a 0x2e8200ac0230ba5))))) (q (q (q (q (w 0x21742ef401d869e 0x77a011c445057e 0x2b1a017c0870846 0x7841028213034a) (w 0x213c5da82cb1742 0x36406d86670ca6 0x11b401786c90d7e 0xff40bb8023010e)) (q (w 0x1fe42df882307f2 0x249c1c980d10fd2 0x127c0d440238516 0x204c0a685030073) (w 0x8c08684071242 0x17cc00683db0726 0x7a4417828b08ca 0x72a011c81d0ff2))) (q (q (w 0x112c4d482170a42 0x37a01dc445088e 0x11b438f86bd067e 0xecc41180c90076) (w 0x16443fc82f70726 0x10f403f403b905e 0x3242ab87610142 0x1af427c884d00de)) (q (w 0x20bc01d892511ce 0xee3fc82f70726 0x146c191805b0de9 0xf617b82590846) (w 0xbdc12c844b03bd 0x1a407188e880d3 0xa2c493803d01ba 0x208c1c982f70076)))) (q (q (q (w 0xe4434d403b8ff2 0x148446886ed019a 0x11141e589a901ee 0x36c06e80d90936) (w 0xe2c362406d857e 0xec0da408985fa 0x2a72011c00d0046 0xee1d384e11226)) (q (w 0x23600680231859 0x5401680fb0e19 0x1e200ac433093e 0x146c0e684f903fe) (w 0xb6179838906d2 0x7fc10380790e85 0x16242e08a8880f3 0xb403c89310aa2))) (q (q (w 0x13b400a88130a0a 0x3243b08463026a 0x201c2df87f91046 0x1972016c82f0516) (w 0x24c416585531666 0x54409850500f2 0x1d84231813509da 0x343fc802d0192)) (q (w 0x20bc1458023100e 0x59426d402d811a 0x2072050c49f02ee 0x13b400a402d805a) (w 0x3243b08463026a 0x2340118807001a 0x185c03c85f6802b 0xf0c3b082d509da))))))) (q (q (q (q (q (q (w 0x26a429983570192 0x94466185690442 0x54409850502ee 0xb406c82bf08ba) (w 0xa2c0118807001a 0x5640e808d105e 0x2cc039809d04dd 0x117421984ed0466)) (q (w 0xbdc0c88195026e 0x1fe4046882f0516 0x201c00680150986 0x1834165400d8046) (w 0x3600681b4802b 0x161c51b86b70b4d 0x11a426284d68047 0x10f40e8402d8726))) (q (q (w 0xcc173839c80f3 0x27403a81570a26 0x2d40d8403382c2 0x20ca03ac03300e6) (w 0x243fd881f18e6 0x1d6c6398764811b 0x1d1c639873a813b 0x1d52051c7390e7e)) (q (w 0x2082052c7fd04ca 0xa542088265005a 0x3400480a5013a 0x1d541c980ae805b) (w 0x1fec052844d0b0e 0xb41bc40a58ffa 0x2940068009089a 0x22c064809c805b)))) (q (q (q (w 0x2be067800d0012 0x24944b285510109 0x104417b8393022e 0xb40468821052a) (w 0x2405780a5013a 0x19a016c0cf001a 0x67a033c46103c6 0x16c422286bd1202)) (q (w 0xbdc2c885e5060e 0x190415f8066810b 0x2409285e50b7e 0x19e01680c9001a) (w 0x1a400d80891839 0x36406d80dd018e 0xa2c4938167007a 0xbdc1c9875d04b2))) (q (q (w 0x343aa80090eb6 0x19c01680c90ec6 0x2924154402d819e 0x17ac0b381ab00cf) (w 0x2b40b381228113 0x324016800d08ca 0x1d643038764813b 0x1d6c0b381b91632)) (q (w 0x1d5417b83d50012 0x29600680090eb6 0x27405280d10ea5 0x1fea016c0c9005a) (w 0x334300408b8116 0x199c426819704ce 0x21c23686c90d7a 0x26d204ec393089a))))) (q (q (q (q (w 0x199c16382ad03e2 0x1114281846d0d92 0x9140cf886d04f6 0xe4c04e88210bca) (w 0x207c21e80091032 0x2ea052c0091002 0x2a6a057c0a518e6 0x1af436789251302)) (q (w 0x146c02d805d00de 0x1be24d839305ee 0xf1c33a863103cd 0x71a058c05f062a) (w 0x37405880a300fe 0x111c225806f01b2 0x2424d80bf088a 0x3404582f7005a))) (q (q (w 0x5c40e8406f8726 0x15c02f81150146 0x199c0cd407f887a 0x37433f860102b2) (w 0xc5406680c101b2 0x205c0b1807f0a36 0x24415810f00de 0x59c057843d0592)) (q (w 0xb404580a505ee 0x2a037c393001a 0x1794390808501b2 0xb421e80a500de) (w 0x2ec00681670116 0x5f2037c00d0116 0xcc137407f93a6 0x1d14099807f00e6)))) (q (q (q (w 0x146c222805700be 0x22c05282f7060e 0x1bc0568393005a 0x1b440a407f801a) (w 0xf0c16a82eb0e3e 0x31c44385630ad2 0x209c0b3807f01b2 0x294639883305ee)) (q (w 0x34056802d0116 0x40c289406d80de 0x4cc15681ff025a 0x32dc3bd84610122) (w 0x22bc4b786010c06 0x213447286f30e8a 0x16c02e805f0cce 0x1af436086c300ae))) (q (q (w 0x2594288835b0d92 0x1b41fc8225124a 0x2b417b8c731066 0xb4052806f104e) (w 0x17e202ec00d0116 0x18c462283a9003e 0x213411e88e5106a 0x11b401b86bd0d82)) (q (w 0x7e1c982f711d2 0xde1eb81b90551 0x3404582c900ba 0x174044814280bb) (w 0x176006808b0592 0x57c17580290d65 0x8a400889028053 0x148c2c38c450a8e)))))) (q (q (q (q (q (w 0xee4229845105ee 0x4637686750e22 0x1fc200fc01f060d 0x16fc02585ef035e) (w 0x1fcc3fa805d0b3e 0x62a025c00d0012 0x198c42786f3025e 0x17e10384030cbe)) (q (w 0x432036c027018d 0x1fc4037c26f07f2 0x1b403981730066 0x17c39c813300c6) (w 0x249c3fa859f08c6 0x12c0b387fd0516 0x17e006802d00ba 0x1b4031825d00e9))) (q (q (w 0x8140b38463158e 0x4cc5da82cb03c2 0x11b439c86c90cce 0x12c3fe805f0222) (w 0xb400687f50726 0x162025c05d0516 0x1bd43308c470c3e 0x6202cc403019a)) (q (w 0x1b6063805f81c2 0x5cc019806f1019 0x4cc031806d00e6 0x59c23180590e7e) (w 0x206441089270646 0x167c016800d0012 0x112c223805d0516 0x1a202cc04b089a)))) (q (q (q (w 0x67201ec03d01ba 0xe4c493803d0332 0x12c02c805d0516 0x4cc0318032807b) (w 0x59c231800b018e 0xbc04e80d91042 0x3400488190e7e 0x444493804b005a)) (q (w 0x174145803d017a 0x2e025803d003e 0x114c07987110045 0x894014401f88a2) (w 0x2a24231835b00da 0x12f2014c80b1006 0x3640af82eb18ce 0x118c15f803b00da))) (q (q (w 0x202c2cf81630052 0x200c3f78167003e 0xa2c00680091002 0xb407a805d0766) (w 0x229c02140298016 0x234407b402f85de 0x24bc06c8711055a 0x2a242c4803b09c2)) (q (w 0x1ffc24d8505005e 0x202c22282f70052 0x200c3f78167003e 0xa2c00680091002) (w 0xb407a805d0766 0x4c403640298016 0x13b42318133002e 0x540ff82070e76))))) (q (q (q (q (w 0x5619b838f0a16 0x59c00f880b0052 0xa2c1d9802d01ea 0x20043f7880300ba) (w 0xa600680090016 0x319c02b80d91095 0x57c17584bd0d66 0x2e62019c16702c6)) (q (w 0xbc614804f1226 0x6c01987ff0a0a 0x3d423182bf00da 0x200c1d9859f005a) (w 0xa40b383b91016 0x1fbc004880105ee 0x6e006800b00ba 0x24dc2a08c4303d9))) (q (q (w 0x1b84165891913d6 0x1a843338653109e 0xe9c41a86a50d3a 0xbe043828b0b12) (w 0x59c01780150035 0xee4405828b005a 0x3400488010052 0x2e00587ef00ba)) (q (w 0xc200ac40d0f81 0x7cc4f282b1055e 0x1fc43fe814f0c0e 0x1fcc0b381b91632) (w 0xa2c00680090fea 0xa603b80fe8037 0xf14059801706a6 0x1cfc0a880630302)))) (q (q (q (w 0x29e438e86670806 0x6e458c880d1042 0x10cc2cf800902ce 0xbe14583d5041a) (w 0x3145398b67182d 0x218c17f86f3099a 0x8c008871911a2 0x114c228852305ee)) (q (w 0x6e440740118772 0x111424783850022 0x3d41dc8607026a 0x205a008c2f708ca) (w 0x59c58c40238372 0x256431b40238046 0x2e2a019c3d5070a 0xe54058403d8866))) (q (q (w 0x1ca401a80610e8e 0x116c18280930032 0x126c106800904fe 0x26ec23d83d50046) (w 0xcc01e800d02ce 0x8c282849b05ee 0xa2c00d802f0022 0xf5401683b30866)) (q (w 0x6cc02e800d0016 0x2e006802d0016 0x2c00680d1006d 0x6e63b8a2c8023) (w 0x31c070810b018d 0xbe005802a8047 0x2fac3f6801f0771 0x1f94154816702c6)))))))) (q (q (q (q (q (q (q (w 0x3d400680090fc6 0x44232800b005a 0x344017805d0516 0x14a422785c68017) (w 0x113c33781d2801b 0x27458981970232 0x1c2c333839318f6 0x2c2b987091276)) (q (w 0x15cc38386f30c42 0x7a43fe40118016 0x843fe401f9066 0x44410882b003e) (w 0x16c18a40118016 0x634589401f85f6 0x1c2c333852318f6 0x2c2b787070de6))) (q (q (w 0x15bc38386f30c42 0x30c3fe402d8016 0x572017c00b1066 0x1bd40b788b10ce2) (w 0x316449381e1158e 0xa2c0dd80d1176a 0x31ec58983df005e 0x18840168393003e)) (q (w 0x194c427893b0de6 0x1c0438487070cce 0x2c008856f0e16 0xb60d6800a8023) (w 0x4cc0b2849f0131 0x100c53c873b0ffe 0x202c01688090516 0x3243ab8701109e)))) (q (q (q (w 0x15bc38581770cce 0x4440080110016 0x13fc068841c805f 0x28dc2c38aa309c2) (w 0x19cc01688090516 0x199c40180c9032e 0x218c380884f0e16 0x148c005856f0dfe)) (q (w 0x46008880b005e 0x1d5439c804900f1 0x40d180c917c6 0x1bcc384888d0b22) (w 0x2c003856f0e0e 0xbc40948814805b 0x3240bf826102d2 0x211c1c9892504be))) (q (q (w 0x1c24446893b0e02 0x2c2b787070de6 0xb440f87fb02ee 0x188400880070766) (w 0x2c2b787070de6 0x5c013801c805b 0x5dc276835b0126 0x16fc3f987550ba2)) (q (w 0x441ed80070042 0x1c1c37986210ada 0xff458987e70192 0x15bc384888d124a) (w 0x207a00bc02d0016 0x43aa401d8346 0x27c409340218ec6 0x5fa016c701109e))))) (q (q (q (q (w 0xbdc17e80c904c2 0x24941c9893b0dfe 0x2c2b78709111a 0x26a409980aa805f) (w 0x1ce467580630986 0x16440648be30042 0x2c4c222802f0ff6 0x441ed80070766)) (q (w 0x1bcc310888d0ada 0x15bc38483930e0e 0x7b2017c00b002e 0x2d9c43885590b46) (w 0xbd42928b270086 0x2c4c49283fd0ba2 0x234438586530fce 0x1bcc310888d0dfe))) (q (q (w 0x24ec1c9801f0e0e 0x7e005856f0e12 0xe4c18a81410309 0x223449d86ff109a) (w 0xbdc005856f0e12 0x442df802f003e 0x15bc38386f30c42 0x1ba200bc00b002e)) (q (w 0xb40d88077020a 0x118c099806304ba 0x78439d8ac70092 0x6ec20182c70eae) (w 0x16fc14580c918b2 0x6b44048803000e 0x213c38586530cce 0x2004005856f0e02)))) (q (q (q (w 0x2c008856d07b6 0x1ac27b401f802e 0xb1c56382151162 0xa2c62c81bb00f6) (w 0x6b440488030b7e 0x213c38586530cce 0x1bfc42688af0e02 0x2c2b787ef05ee)) (q (w 0xbe0308018805b 0x5c008802d003d 0xd403986b88023 0x3040e88601016a) (w 0x1ce42318063019a 0x3243aa8135007e 0x15bc3858667032e 0xac3fd84310016))) (q (q (w 0x5e3fa80110ffa 0x19141b1868b15dd 0x27f4336815d0a82 0x246462c8aa901d2) (w 0x1c2c333828b00e2 0x1c2449d86ff10c6 0x1c044278587126e 0xecc00fc00b0ade)) (q (w 0x34400f402b8ffa 0x5c0158879002e 0x213c00b859f1586 0x5e005856f0e02) (w 0xae26380310991 0x9a016c1710491 0x1dc0e3826f00e6 0x1ce4059846300c6)))))) (q (q (q (q (q (w 0x2cc6254031807e 0x4e42f3845d01fa 0x2eac28180e50e72 0x15bc38386f30ff6) (w 0x10cc01840338016 0x13b422e80330b3e 0x193409a800b000e 0x20ca00bc011002e)) (q (w 0x1072018c1130002 0xc844158a7d0202 0xce00584f3063a 0x274c07c8c87028d) (w 0x27c24f81650252 0x23c62540378aca 0x2afa01ec385071e 0x2c2b7870b0cce))) (q (q (w 0xf8a021c0c1019a 0xdc40a403d807a 0x10c42f81a1007a 0x17b40ec8745004a) (w 0x1d8c2198135007e 0x15b4026801d0aca 0x24ec426870b0cce 0x30406480cd0e12)) (q (w 0x15bc37f8367027a 0x2c00b80110062 0xf6071818e806f 0x25ac17f89b30dea) (w 0xc401b82f70a46 0x1c2449d86ff11a2 0x2c00b80410ade 0x316c1894031819a)))) (q (q (q (w 0x10413680970d0a 0x10400f40378016 0xd42fa401f8016 0x9ec3558741020e) (w 0xcc3ae839507f2 0x7c5388a7d14ee 0x1c1c3798701109e 0x32406680410ade)) (q (w 0x7e005859f0182 0xc5200dc84f0035 0x185461482f30712 0x199435640338082) (w 0x2e642c4841d0066 0x2c8428289eb05b2 0x24ec380884f108e 0x2c020856f0e12))) (q (q (w 0xe440b40338516 0x1d1c09c81d90066 0x1d94219828b0806 0x20ac089810f1042) (w 0x199c0088465003e 0x324020856f0e16 0x5c018859f0182 0x64c01b401f8016)) (q (w 0xd9c4b588d30696 0x2134380884f0b0e 0x87402087091276 0x15bc37f88d105ee) (w 0x1ca401740358016 0x18c0128173060a 0x205c21984630bda 0x44c261859f0ada))))) (q (q (q (q (w 0xbdc5a880350e8e 0x2c2b787091276 0x6c0418c28804b 0x126c28282ef1606) (w 0x874020884f108e 0x1d94012800b05ee 0x304018801f006a 0x4423280cd0192)) (q (w 0x1bfc468884d0e02 0x6e00580170ade 0x2e3c3e882870239 0x1bcc38586670806) (w 0x7e005856f0e0e 0x71c137807313a5 0x118c059806300ee 0x4e4219845d09da))) (q (q (w 0x42df801f0e8a 0x1c0648021027a 0x6c00b80110016 0x5cc02f81c68043) (w 0x118c059806300ee 0x96406845d09da 0xeac03281610005 0x14cc61e800f0172)) (q (w 0x28409480d51976 0x5dc24f809f02ca 0xa2c201872a8007 0xbe00f873e801f) (w 0x59400c80fb01f1 0x13b4231849f013e 0xcc09a873d03b2 0x3c219802f003e)))) (q (q (q (w 0x1c000870b0cce 0x15bc380884f033a 0x3e23285bf0016 0x1d6c00180330eb1) (w 0x1c04427819d000e 0x9200fc00b0ade 0x213c0ce80070066 0x7c005856f0e02)) (q (w 0x2cc014402588ca 0x154276804700c6 0x10cc01280030066 0x674007809b003e) (w 0x4423280c90182 0x42b78701109e 0x2c00b801b000e 0x2f0461440038042))) (q (q (w 0x47c01d8b0f0a4a 0x21345008c611366 0x234417b821d0082 0x33401e400f8016) (w 0x3c06e80330dea 0x1c04427828b0192 0x22bc02087091276 0x234417b821d109a)) (q (w 0x1194005856f0dfe 0xc01080170022 0x2e2e688088007 0x2354009816b0ca1) (w 0x1bfc4318a41107a 0x3e2b987070de6 0x2782008c0070fd9 0x3b2009c4531682))))))) (q (q (q (q (q (q (w 0x106448e40178006 0x5b4514401b8a16 0x86164808a803f 0x8c2012c0030469) (w 0xc11b40298006 0xc60018238805f 0xa62019c0030431 0xc0a540358006)) (q (w 0xe600181b6806f 0xa8201dc003053d 0xc0df403d8006 0x10e00180a6807f) (w 0xb7a024c0030385 0xc13b404b8006 0x13e001830a809b 0x42202bc00303a9))) (q (q (w 0xc0ad40598006 0x176001817a80b7 0x60a030c00302a9 0xc09f40658006) (w 0x1a6056882e8007 0x1fa2035c11b0ff1 0x53401a40118022 0x9ec014406d84f6)) (q (w 0x1c602d802480df 0x93c0b8803f0051 0x1740198065038a 0x2c2c458800e80e7) (w 0xac400a400f8a0a 0x120c49a8aa9001a 0x1cc3fd8587001e 0x218c02e8071004e)))) (q (q (q (w 0x1c0437f8667109e 0x1fc43f785710e16 0x5c01987f50ff2 0x6402d8030801b) (w 0x9c01b400f809e 0x560b3803300e2 0x32013c3f10fd5 0x5c45e9400d802a)) (q (w 0xfc007401580ba 0x3e02e817102ea 0x3c03281c50491 0x1ce2b9882e807f) (w 0x5c40981891029 0x1bfc028801c80eb 0x1744178073000a 0xcc226805d007e))) (q (q (w 0xebc0294051801a 0x213c431888d14f2 0x1c0437f87091856 0x2bcc40640538aee) (w 0xcc00287590092 0x1134409804b17aa 0x14a002c0170b0e 0x14e2828587089a)) (q (w 0xa413d8a290151 0x1743b0804902e2 0x14140298bd50066 0x161c006844d000a) (w 0x31cc406400580a2 0xfa028c0170012 0x16fc04681670066 0x9ec0de403f800a))))) (q (q (q (q (w 0xe4c014814d08da 0x59c02880330076 0x14006803f089a 0x201c05d8808800b) (w 0x2e002800d0016 0xa4416382ad0099 0x1d9c00a80490eae 0x199c019805d00e2)) (q (w 0x1400585730e16 0x288c00f8c3e801b 0x148c00588d110c6 0xcc3ff80091002) (w 0x14006880702ce 0x1b45aa401f802e 0x7c38886cf14f2 0x3440380091002))) (q (q (w 0x143ff800b0a0a 0x17c00a4005802e 0xcc038804908c6 0x17a005c0170096) (w 0xf540388037041e 0x360b38033000a 0xf241158a730055 0x1c0442385230936)) (q (w 0x1bcc37f886311a2 0x1e7200ac5710e0e 0x5dc12482ad00de 0x199c00a87f3003f) (w 0x22c3fc85710e16 0x17401987f50fe2 0x1bc0784029802e 0xa4282805d0066)))) (q (q (q (w 0x202015c0170fe2 0x24bc4528281051e 0x288c0b68249055a 0x1ac291849b08e2) (w 0xa42c385050056 0xcc3fa87f100ba 0x199c00a4029802e 0x1d409e85710e16)) (q (w 0x7a00ac0290ada 0x5400e803300ba 0x28dc202807c802b 0x4c14889610036) (w 0x213443187591552 0x1bfc0058667109e 0x1f842b9870b0e02 0x540148041101e))) (q (q (w 0xc242a7400b802e 0x155c28e883d0586 0x31ac54384ab1532 0x5428285871082) (w 0x53401840138052 0x213443186f30026 0x1bfc383827b108e 0x19442b880f10e02)) (q (w 0x5402e800b0a0a 0x4e54680288017 0xcc038858d006d 0x1a200ac05d0016) (w 0x1423282c900ce 0x540b3800b0052 0x4e009801b802e 0x3600b800d0029)))))) (q (q (q (q (q (w 0x11c03180b50091 0x184c09a80550e7a 0xcc00280130eb2 0x3415480cb02ce) (w 0x1600b8029002a 0x4844e6814d0075 0x72437783230382 0xb6c02c83310802)) (q (w 0x61c406813b0a0a 0x2400585bf000a 0xe8c00d858702ce 0xa400a800d0552) (w 0x10c2214005802e 0x3c069400b8032 0xcc3fd87fd00ca 0xda006c00500ba))) (q (q (w 0x3400089d300ba 0x6019805d00e2 0x17401982bd0059 0xcc0878024801b) (w 0x141d9800f80ba 0x5d401e82488027 0x4c00680490016 0x128403880010b3e)) (q (w 0x5c02e80330986 0x1c02087fc8003 0x600280010022 0x121c03080950061) (w 0x5d41268249008a 0xcc03880490016 0xc2005c00d00ba 0x17401140138072)))) (q (q (q (w 0x5600280011062 0x5402d80130c79 0x20c4006800b0022 0x130c250805d0002) (w 0x1a000c017000a 0x1425088210016 0x143fe4007802e 0x43c13d802e8023)) (q (w 0xab400880410f3a 0x17401981770492 0x460028001000e 0x4424380610049) (w 0x400381770492 0x2072003c05d0066 0x174003883101ae 0x600280010066))) (q (q (w 0xe401a804f0005 0xe006800102ce 0x28ea003c005001d 0x1fac3f0826b016e) (w 0x1c02b800b0006 0x5c00080090942 0x205c1938020801b 0x3400080091042)) (q (w 0x2ac2007c017000a 0xe4c23786bf00b2 0x15c00180b7004e 0x59c00683b3001e) (w 0xaa2006c0170002 0x2425080070016 0x2003c0170002 0x8f2005c0070042))))) (q (q (q (w 0x18cc3fe86b508aa 0x10042098b0d0c92 0x16419586cf0392 0x1f3c0058505129a) (w 0x244158821102e 0x1c006800102ce 0x2ac2005c017000a 0x29a42a1400f802e)) (q (w 0x1d6c3ae87550656 0xb6c06580590392 0xc034800f0a0a 0x34003800b00ae) (w 0x4004856d02ce 0xa 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h10 h12 h16 h20 h27 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h107 h122 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715734 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4134,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u56 (R u32 Z1191 32) 56),Z2335,Z3325⟩,⟨Z293,(R u32 Z1504 32),Z2475,Z3661⟩,⟨Z705,(R Z1791 u33 33),(R u101 (R u85 Z2746 85) 101),Z3859⟩,⟨Z1019,(R u101 Z2000 101),(R (R Z3101 u122 122) u123 123),Z4002⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4153,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u121 (R u91 Z1277 91) 121),Z2354,Z3436⟩,⟨(R Z379 u16 16),Z1544,Z2537,Z3721⟩,⟨(R u79 Z762 79),(R u37 Z1885 37),Z2806,Z3881⟩,⟨(R u21 Z1057 21),Z2064,Z3167,(R (R Z4024 u20 20) u107 107)⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1373 91),Z2376,Z3522⟩,⟨(R u12 (R u10 Z462 10) 12),(R u79 Z1599 79),(R Z2593 u122 122),Z3760⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),(R u56 Z2863 56),Z3912⟩,⟨(R u21 Z1081 21),(R (R Z2167 u74 74) u122 122),Z3225,Z4045⟩⟩,⟨⟨Z173,(R u21 Z1452 21),(R u79 Z2428 79),Z3616⟩,⟨(R u91 (R u79 Z555 79) 91),Z1729,(R Z2646 u123 123),Z3789⟩,⟨Z926,(R u37 Z1961 37),(R u121 Z2940 121),Z3958⟩,⟨(R u21 Z1131 21),(R u37 Z2281 37),(R Z3262 u123 123),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4139,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1214,Z2341,Z3333⟩,⟨(R u79 Z331 79),(R u32 Z1512 32),Z2479,Z3668⟩,⟨(R Z719 u74 74),(R u36 Z1819 36),(R u56 Z2766 56),Z3863⟩,⟨Z1035,(R u56 (R u36 Z2017 36) 56),(R u57 Z3111 57),Z4006⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4159,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u10 Z1296 10),Z2361,Z3488⟩,⟨Z392,(R Z1548 u96 96),(R (R Z2562 u52 52) u58 58),Z3735⟩,⟨(R u79 Z772 79),(R u101 Z1891 101),(R u56 Z2814 56),Z3885⟩,⟨(R u85 Z1062 85),(R u57 Z2080 57),(R (R Z3181 u58 58) u64 64),(R Z4028 u20 20)⟩⟩,⟨⟨(R u65 Z118 65),(R (R u91 Z1389 91) u123 123),Z2385,Z3559⟩,⟨(R u12 (R u10 Z471 10) 12),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2616 u52 52) u59 59),Z3764⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1933 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3941⟩,⟨(R u85 Z1103 85),Z2183,(R (R Z3233 u59 59) u64 64),Z4082⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u21 Z1464 21),(R (R Z2456 u44 44) u64 64),Z3620⟩,⟨(R (R Z639 u5 5) u15 15),Z1757,Z2688,Z3820⟩,⟨Z930,(R u37 Z1972 37),(R u121 Z2944 121),(R Z3982 u20 20)⟩,⟨(R u21 Z1143 21),(R u101 Z2304 101),Z3296,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1234 u96 96) u120 120),Z2345,Z3372⟩,⟨(R u79 Z335 79),(R u32 Z1516 32),Z2484,Z3684⟩,⟨(R Z723 u74 74),(R (R u36 Z1840 36) u44 44),Z2770,Z3873⟩,⟨Z1039,(R u56 Z2025 56),(R u121 Z3132 121),Z4012⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4166,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1336 u122 122),Z2367,Z3500⟩,⟨Z403,(R u32 Z1562 32),Z2579,Z3747⟩,⟨(R u79 Z776 79),(R u101 Z1896 101),Z2832,(R Z3900 u20 20)⟩,⟨(R u85 Z1068 85),(R Z2112 u107 107),Z3199,(R Z4033 u20 20)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u91 Z1393 91) u123 123),Z2394,Z3568⟩,⟨(R u12 (R u10 Z475 10) 12),(R u101 (R u65 Z1703 65) 101),Z2627,Z3776⟩,⟨(R Z904 u20 20),(R u101 Z1937 101),(R u57 Z2923 57),Z3948⟩,⟨(R u85 Z1108 85),(R (R Z2194 u44 44) u59 59),Z3240,Z4090⟩⟩,⟨⟨(R Z272 u5 5),(R u85 Z1482 85),Z2462,Z3641⟩,⟨Z651,Z1765,Z2700,Z3828⟩,⟨(R u91 Z967 91),(R u101 Z1986 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3992⟩,⟨(R u85 Z1159 85),(R u101 Z2317 101),(R (R Z3315 u96 96) u120 120),(R Z4125 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4148,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 (R u91 Z1265 91) 121),Z2349,Z3399⟩,⟨(R u79 Z346 79),Z1532,Z2488,Z3713⟩,⟨(R u79 Z756 79),(R u37 Z1873 37),Z2798,Z3877⟩,⟨(R u21 Z1046 21),Z2046,(R u121 Z3144 121),Z4016⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1340 u74 74) u122 122),Z2372,Z3506⟩,⟨(R u65 Z447 65),(R u79 Z1595 79),(R Z2588 u122 122),Z3756⟩,⟨Z818,(R u37 Z1906 37),Z2852,(R Z3908 u107 107)⟩,⟨Z1076,Z2145,(R Z3207 u122 122),Z4041⟩⟩,⟨⟨(R u12 Z146 12),Z1435,(R u79 Z2412 79),Z3612⟩,⟨Z512,(R u36 Z1724 36),(R Z2641 u123 123),Z3783⟩,⟨Z922,Z1957,(R u57 Z2927 57),Z3953⟩,⟨(R u85 Z1112 85),(R (R (R Z2273 u76 76) u100 100) u107 107),Z3252,Z4100⟩⟩,⟨⟨Z288,Z1496,Z2469,Z3654⟩,⟨(R u10 Z690 10),(R u36 Z1774 36),(R u37 (R u21 Z2720 21) 37),Z3833⟩,⟨(R u91 Z979 91),(R u101 Z1996 101),Z3095,(R Z3998 u107 107)⟩,⟨(R u85 Z1170 85),Z2329,Z3319,(R Z4130 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4135,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1196 32),Z2336,Z3327⟩,⟨(R Z296 u69 69),Z1507,Z2476,Z3663⟩,⟨Z706,Z1810,Z2753,Z3860⟩,⟨Z1024,Z2009,(R (R Z3102 u122 122) u123 123),Z4003⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4156,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u121 Z1280 121),Z2356,Z3439⟩,⟨Z383,Z1545,Z2541,Z3722⟩,⟨(R u79 Z763 79),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2811 56),Z3882⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2067 57),Z3178,(R Z4025 u20 20)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1375 91),Z2379,Z3524⟩,⟨(R u12 (R u10 Z463 10) 12),(R u32 Z1608 32),Z2594,Z3761⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1913 37),(R u56 Z2869 56),Z3915⟩,⟨(R u21 Z1083 21),(R (R Z2168 u74 74) u122 122),Z3227,Z4047⟩⟩,⟨⟨Z179,(R u21 Z1458 21),(R Z2429 u107 107),Z3617⟩,⟨(R u12 (R u10 Z567 10) 12),(R Z1737 u33 33),Z2675,Z3791⟩,⟨Z927,(R u37 Z1969 37),(R u121 Z2941 121),Z3959⟩,⟨(R u21 Z1133 21),(R u37 Z2284 37),(R Z3263 u123 123),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4140,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1220,Z2342,Z3337⟩,⟨Z332,(R u32 Z1513 32),Z2480,Z3670⟩,⟨(R Z720 u74 74),(R u36 Z1825 36),(R u56 Z2767 56),Z3864⟩,⟨Z1036,(R u56 Z2019 56),(R u57 Z3112 57),Z4007⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4160,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u10 Z1305 10),Z2362,Z3491⟩,⟨Z400,(R Z1550 u96 96),(R (R Z2563 u52 52) u58 58),Z3742⟩,⟨(R u79 Z773 79),(R u101 Z1892 101),(R u56 Z2815 56),Z3896⟩,⟨(R u85 Z1064 85),(R u121 Z2096 121),(R (R Z3184 u58 58) u64 64),(R Z4029 u20 20)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u91 Z1390 91) u123 123),Z2387,Z3560⟩,⟨(R u12 (R u10 Z472 10) 12),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2618 u52 52) u59 59),Z3773⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1934 101),(R (R u56 Z2883 56) u64 64),Z3942⟩,⟨(R u85 Z1104 85),Z2188,(R (R Z3234 u59 59) u64 64),(R Z4084 u107 107)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u85 Z1475 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3632⟩,⟨(R u79 Z645 79),Z1758,(R (R Z2696 u100 100) u120 120),Z3823⟩,⟨Z932,(R u37 Z1974 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3983⟩,⟨(R u21 Z1144 21),(R u101 Z2310 101),Z3302,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4145,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1235,Z2346,Z3380⟩,⟨Z336,Z1518,Z2485,Z3708⟩,⟨(R u79 Z751 79),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2778,Z3874⟩,⟨Z1040,(R u56 (R u36 Z2028 36) 56),(R u121 Z3137 121),Z4013⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4167,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R Z1337 u74 74) u122 122),Z2368,Z3501⟩,⟨Z404,(R (R Z1579 u15 15) u27 27),Z2580,Z3749⟩,⟨(R u79 Z805 79),(R u101 Z1898 101),Z2849,Z3901⟩,⟨(R u85 Z1069 85),Z2117,Z3204,Z4037⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1422 91),Z2399,Z3570⟩,⟨(R u10 Z477 10),(R u101 (R u65 Z1704 65) 101),Z2630,Z3778⟩,⟨(R Z906 u20 20),(R u101 Z1938 101),(R u57 Z2924 57),Z3950⟩,⟨(R u85 Z1109 85),(R (R Z2195 u44 44) u59 59),Z3241,Z4093⟩⟩,⟨⟨Z284,(R u85 Z1488 85),Z2466,Z3649⟩,⟨(R Z669 u69 69),(R u36 Z1770 36),(R u37 (R u21 Z2710 21) 37),Z3829⟩,⟨Z969,(R u101 Z1987 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3995⟩,⟨(R u85 Z1166 85),(R u101 Z2320 101),(R (R Z3316 u96 96) u120 120),(R Z4126 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4149,Z35,Z35⟩,(R u121 Z1268 121),Z2350,Z3417⟩,⟨Z353,Z1533,(R u57 Z2490 57),Z3716⟩,⟨(R u79 Z757 79),(R u37 Z1875 37),Z2799,Z3878⟩,⟨(R u21 Z1049 21),Z2052,(R u121 Z3150 121),(R Z4017 u20 20)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1368 91),Z2373,Z3517⟩,⟨(R u65 Z450 65),(R u91 (R u79 Z1596 79) 91),(R Z2589 u122 122),Z3757⟩,⟨Z830,(R u37 Z1907 37),(R Z2855 u120 120),Z3909⟩,⟨(R u21 Z1077 21),Z2154,(R Z3209 u122 122),Z4042⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z1446 u76 76) u96 96),(R u79 Z2417 79),Z3613⟩,⟨(R u12 Z516 12),(R u36 Z1726 36),(R Z2642 u123 123),Z3784⟩,⟨Z923,Z1958,(R u57 Z2928 57),Z3954⟩,⟨Z1128,(R (R (R Z2274 u76 76) u100 100) u107 107),(R Z3258 u123 123),Z4102⟩⟩,⟨⟨Z289,Z1500,Z2471,Z3656⟩,⟨(R Z695 u16 16),(R u36 Z1775 36),(R u101 (R u85 Z2736 85) 101),Z3835⟩,⟨(R u91 Z980 91),(R u101 Z1997 101),Z3097,Z3999⟩,⟨(R u85 Z1171 85),Z2330,Z3321,(R Z4131 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4136,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u56 (R u32 Z1197 32) 56),Z2339,Z3328⟩,⟨Z300,Z1510,Z2477,Z3665⟩,⟨Z717,(R (R Z1812 u100 100) u107 107),(R u56 Z2764 56),Z3861⟩,⟨Z1026,Z2011,Z3105,Z4004⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4157,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1288,Z2358,Z3445⟩,⟨Z389,Z1546,Z2551,Z3724⟩,⟨(R u79 Z766 79),(R u101 Z1889 101),(R u56 Z2812 56),Z3883⟩,⟨(R u85 Z1060 85),(R u57 Z2070 57),(R (R Z3179 u58 58) u64 64),(R Z4026 u20 20)⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1381 91),Z2382,Z3525⟩,⟨(R u10 Z466 10),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2607,Z3762⟩,⟨(R u85 (R u65 Z862 65) 85),Z1931,(R u56 Z2875 56),Z3916⟩,⟨(R u21 Z1084 21),(R (R Z2169 u74 74) u122 122),Z3231,Z4048⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u21 Z1461 21),Z2435,Z3618⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1755,Z2677,Z3792⟩,⟨Z928,(R u37 Z1970 37),(R u121 Z2942 121),Z3960⟩,⟨(R u21 Z1140 21),(R u37 Z2290 37),Z3291,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4141,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1230 u96 96) u120 120),Z2343,Z3339⟩,⟨Z333,(R u32 Z1514 32),Z2482,Z3677⟩,⟨Z721,(R u36 Z1831 36),(R u56 Z2768 56),Z3866⟩,⟨Z1037,(R u36 Z2022 36),(R u57 Z3117 57),Z4008⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4161,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1310 u28 28) u58 58),Z2365,Z3495⟩,⟨Z401,Z1553,(R (R Z2565 u52 52) u58 58),Z3745⟩,⟨(R u79 Z774 79),(R u101 Z1894 101),Z2823,Z3898⟩,⟨(R u85 Z1065 85),(R u121 Z2100 121),Z3193,(R Z4031 u20 20)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u91 Z1391 91) u123 123),Z2388,Z3563⟩,⟨(R u12 (R u10 Z473 10) 12),(R u101 (R u65 Z1692 65) 101),(R (R Z2619 u52 52) u59 59),Z3774⟩,⟨Z883,(R u101 Z1935 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3943 u20 20)⟩,⟨(R u85 Z1106 85),(R (R Z2191 u44 44) u59 59),(R (R Z3236 u59 59) u64 64),Z4086⟩⟩,⟨⟨Z247,(R u85 Z1478 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3635⟩,⟨(R u79 Z647 79),(R Z1760 u100 100),(R (R Z2698 u100 100) u120 120),Z3826⟩,⟨Z936,Z1983,Z3052,Z3984⟩,⟨(R u85 Z1156 85),(R u101 Z2311 101),(R (R Z3312 u96 96) u120 120),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1242 57),Z2347,Z3384⟩,⟨(R u79 Z343 79),Z1519,Z2486,Z3710⟩,⟨(R u79 Z754 79),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2796,Z3875⟩,⟨Z1041,(R u56 (R u36 Z2030 36) 56),(R u121 Z3138 121),Z4014⟩⟩,⟨⟨Z88,(R (R Z1338 u74 74) u122 122),Z2370,Z3503⟩,⟨Z405,(R u91 (R u79 Z1591 79) 91),Z2583,Z3752⟩,⟨(R u79 Z807 79),(R u101 (R Z1904 u69 69) 101),Z2850,Z3905⟩,⟨(R u85 Z1073 85),(R u10 Z2135 10),(R Z3205 u122 122),Z4039⟩⟩,⟨⟨Z139,(R u91 Z1424 91),(R Z2406 u15 15),Z3608⟩,⟨(R u10 Z479 10),Z1712,Z2636,Z3780⟩,⟨Z920,(R u101 Z1939 101),(R u57 Z2925 57),(R Z3951 u107 107)⟩,⟨(R u85 Z1110 85),Z2261,Z3245,Z4094⟩⟩,⟨⟨Z285,(R u85 Z1490 85),Z2467,Z3652⟩,⟨Z671,(R u36 Z1771 36),(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨(R u91 Z970 91),(R u101 Z1988 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3996⟩,⟨(R u85 Z1167 85),(R u101 Z2322 101),Z3317,(R Z4127 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4151,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u121 Z1271 121),Z2351,Z3432⟩,⟨(R Z374 u16 16),Z1536,(R Z2511 u33 33),Z3718⟩,⟨(R u79 Z759 79),(R u37 Z1876 37),(R Z2802 u120 120),Z3879⟩,⟨(R u21 Z1050 21),(R (R Z2058 u100 100) u120 120),Z3155,(R Z4021 u20 20)⟩⟩,⟨⟨(R u1 Z99 1),(R u91 Z1369 91),Z2374,Z3519⟩,⟨(R Z455 u74 74),(R u91 Z1597 91),(R Z2591 u122 122),Z3758⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),(R Z2856 u120 120),Z3910⟩,⟨(R u21 Z1078 21),(R Z2164 u122 122),(R Z3210 u122 122),Z4043⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1447,(R u79 Z2418 79),Z3614⟩,⟨(R u12 Z521 12),(R u36 Z1727 36),(R Z2644 u123 123),Z3786⟩,⟨Z924,(R u37 Z1959 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3955⟩,⟨Z1129,Z2276,(R Z3259 u123 123),(R Z4114 u107 107)⟩⟩,⟨⟨Z290,(R u32 Z1501 32),Z2472,Z3658⟩,⟨Z700,Z1782,(R u101 (R u85 Z2742 85) 101),Z3854⟩,⟨(R u91 Z982 91),(R u101 Z1998 101),(R (R Z3099 u122 122) u123 123),Z4000⟩,⟨Z1180,Z2332,Z3322,(R Z4132 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4138,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2340,Z3331⟩,⟨(R (R Z326 u5 5) u15 15),(R u32 Z1511 32),Z2478,Z3666⟩,⟨(R Z718 u74 74),(R (R Z1813 u100 100) u107 107),(R u56 Z2765 56),Z3862⟩,⟨Z1033,(R u36 Z2016 36),(R u57 Z3106 57),Z4005⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4158,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1293,Z2359,Z3458⟩,⟨Z391,(R Z1547 u96 96),Z2560,Z3733⟩,⟨(R u79 Z771 79),(R u101 Z1890 101),(R u56 Z2813 56),Z3884⟩,⟨(R u85 Z1061 85),(R u57 Z2076 57),(R (R Z3180 u58 58) u64 64),(R Z4027 u20 20)⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1384 91),Z2383,Z3555⟩,⟨(R u12 (R u10 Z470 10) 12),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R Z2615 u52 52) u59 59),Z3763⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1932 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3917⟩,⟨(R u21 Z1085 21),Z2181,(R (R Z3232 u59 59) u64 64),Z4049⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u21 Z1462 21),Z2437,Z3619⟩,⟨Z618,Z1756,Z2682,Z3816⟩,⟨Z929,(R u37 Z1971 37),(R u121 Z2943 121),(R Z3981 u20 20)⟩,⟨(R u21 Z1142 21),Z2299,Z3293,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1233 u96 96) u120 120),Z2344,Z3341⟩,⟨(R u79 Z334 79),(R u32 Z1515 32),Z2483,Z3680⟩,⟨(R Z722 u74 74),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u56 Z2769 56),Z3868⟩,⟨Z1038,(R u56 (R u36 Z2023 36) 56),(R u57 Z3118 57),Z4011⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4165,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1325,Z2366,Z3496⟩,⟨Z402,(R u32 Z1557 32),(R (R Z2567 u52 52) u58 58),Z3746⟩,⟨(R u79 Z775 79),(R u101 Z1895 101),Z2824,Z3899⟩,⟨(R u85 Z1066 85),(R u121 Z2109 121),Z3198,(R Z4032 u20 20)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u91 Z1392 91) u123 123),Z2390,Z3564⟩,⟨(R u12 (R u10 Z474 10) 12),(R u101 (R u65 Z1698 65) 101),Z2626,Z3775⟩,⟨Z901,(R u101 Z1936 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3944⟩,⟨(R u85 Z1107 85),(R (R Z2193 u44 44) u59 59),Z3239,Z4088⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1481 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3639⟩,⟨(R u79 Z648 79),(R Z1761 u100 100),(R (R Z2699 u100 100) u120 120),Z3827⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1985 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3990⟩,⟨(R u85 Z1157 85),(R u101 Z2316 101),(R (R Z3314 u96 96) u120 120),(R Z4124 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4147,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1256 u27 27),Z2348,Z3395⟩,⟨(R u79 Z344 79),Z1520,Z2487,Z3712⟩,⟨(R u79 Z755 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2797,Z3876⟩,⟨(R u21 Z1044 21),(R u56 Z2031 56),(R u121 Z3143 121),Z4015⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1339 u74 74) u122 122),Z2371,Z3505⟩,⟨(R u10 (R u1 Z408 1) 10),(R u91 Z1592 91),Z2586,Z3754⟩,⟨(R u79 Z812 79),Z1905,Z2851,Z3907⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2138 u44 44) u58 58),(R Z3206 u122 122),(R Z4040 u107 107)⟩⟩,⟨⟨Z141,(R u91 Z1429 91),(R Z2408 u15 15),Z3610⟩,⟨(R u10 Z484 10),(R u36 Z1723 36),Z2639,Z3782⟩,⟨Z921,(R u101 Z1941 101),(R u57 Z2926 57),Z3952⟩,⟨(R u85 Z1111 85),(R (R (R Z2271 u76 76) u100 100) u107 107),Z3246,Z4098⟩⟩,⟨⟨Z287,(R u85 Z1493 85),Z2468,Z3653⟩,⟨(R u10 Z688 10),(R u36 Z1773 36),(R u37 (R u21 Z2719 21) 37),Z3832⟩,⟨(R u91 Z971 91),(R u101 Z1995 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3997 u107 107)⟩,⟨(R u85 Z1168 85),Z2325,Z3318,(R Z4128 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4152,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2353,Z3434⟩,⟨(R Z378 u16 16),Z1543,(R u121 Z2516 121),Z3719⟩,⟨(R u79 Z761 79),(R u37 Z1879 37),(R Z2803 u120 120),Z3880⟩,⟨(R u21 Z1053 21),(R (R Z2060 u100 100) u120 120),Z3158,(R Z4023 u20 20)⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1372 91),Z2375,Z3521⟩,⟨(R u12 (R u10 Z460 10) 12),(R u91 (R u79 Z1598 79) 91),(R Z2592 u122 122),Z3759⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),(R u56 Z2862 56),Z3911⟩,⟨(R u21 Z1080 21),(R (R Z2166 u74 74) u122 122),Z3211,Z4044⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u21 Z1449 21),(R u79 Z2424 79),Z3615⟩,⟨(R u91 (R u79 Z550 79) 91),(R u36 Z1728 36),(R Z2645 u123 123),Z3787⟩,⟨Z925,(R u37 Z1960 37),(R u121 Z2939 121),Z3956⟩,⟨(R u21 Z1130 21),(R u37 Z2278 37),(R Z3260 u123 123),Z4115⟩⟩,⟨⟨Z291,(R u32 Z1503 32),Z2473,Z3660⟩,⟨Z701,Z1785,(R u101 (R u85 Z2745 85) 101),Z3858⟩,⟨Z985,(R u101 Z1999 101),(R (R Z3100 u122 122) u123 123),Z4001⟩,⟨Z1182,Z2333,Z3323,Z4133⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
